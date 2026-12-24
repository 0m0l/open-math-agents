import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H4.R1.H1`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` blue, the next red cell at `p = 115` and all cells strictly between blue,
plus `100` red and `102, 106, 104` blue, has two red cells `217 - 2d`, `217 - d`. We add a red cell `217` and refute
the resulting colouring of `{0, ..., 217}` by a branching certificate.

The checker (lane-parallel unit propagation on `Nat` bitmasks, `step` / `advance` /
`splitLanes` / `reject3`, with its soundness proof) is copied verbatim from the merged proof of
`Green14.W_3_15.R1.H1.R1.H1.R1.H1` by Michael Siebert, and the generalized `closed_to` bridge
lemma is copied verbatim from the merged sibling proofs `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H4.R1.{H2,H3}` (targeting the
merged parent reduction `reductions/Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H4.R1.lean`); the branching certificate below for `H1`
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

def rootR115 : Nat := 0x2000000000000000000000000080010000000000000000000000000
def rootB115 : Nat := 0x7f540000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([100] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([102, 106, 104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 126
(br 122
(br 94
(br 81
(br 128
(br 71
(k 5 9 0x3062ecb296599a699a4a5329620596a7102b5102284c1349528b)
(k 7 13 0x37a1ecb0c23dc7f23483659371d64fe47434d88d133555f964a7a0e94878d2cc74a62e1725fd3d072be6622f5559c3aecebf9b94b45e5e52d07099b3afca79f9ac31e1642ca55c8d32533f759765654b0ea63cfd371f2a2136651cceb9b8611b5073ad7234ceb10b5fa3f4b9490b63a841866a9392750d3b47c3a8c33f4be5227e995c83dea7510aa1ce4f0906d67bc487953679ee2e63e4a5539798502b3))
(br 83
(br 159
(k 5 10 0x14f47d151365c95d4a5155062e2dd527fc2c5f9d286a3f1b1191291545d5e1ec8b5f952fb)
(k 7 11 0x20f3b43d2f08f8c8fb8a9ff331ef0b22a4ed2fbdc6c4ce0e87a3e2fe1643d0950537584aca9f299185fdec57b0637351ee97a968fa162ed0f2df4122a94d2e4641c8b8dc3421ef15849ade4c223345494292f1c6cd4ea32cf713278de6824ccaaa7692a5e99a6f418a86523c99bc473176a12e48c93b599f68a9e28da06a258c5dc8cb796327a3f4b217334bca4c6e5317))
(br 103
(k 7 12 0x13710b9b8d345e3e839d6ad27e455d629699a4ef14a616bf04ca4aaf116874090b7892f3c4409e24d48acc918419164ca04aa10fa8a7f252471743499145b091fa8c24c25848f24a479c5229b1154d64e8e884a048f92a328691942525117354364629f2349d07948e91353aa04711850d06ba8ca484aa2914562ecb)
(br 93
(k 6 9 0x833c439a34a50e69113e1c4f14692e1bd223fb2c8b82ce87518791b7f96111badbc4834263e9b21e7f89b3886f4198e4b91f26cfea1)
(br 123
(k 7 10 0xc10a610ec78f91ead18e3ece2a109150835a449a50439beceb2331b38afc1dd514090d4bc85ca4ffa4acc47c8f3692e75881122617d89112975a467d90e6159ae448917479167f87321e8112e8a87360a3cff3a884b04fe435392731d26e2192e59ca4c2cb)
(k 7 13 0x2f299b4d1b1a60a169a6c533747c2ea8250afc9c9414cde23891ecb11f568eb5c8ad41a2e45d1e54a86205362527114a91a1a6111e45bc57e1027754c5ca7d962849fa6cb316638a3d1f1362dd6645a2e4b90f45d964251747d9c309f645a2e47ba4b08ad24682236911848b9488f26c4da2d1f78afceb0b))))))
(br 123
(br 89
(k 7 14 0x8114186a447b0974087b23d35488e6979827fd248ba3a4fc8fcae323ac75a5691a2e72256812570d23d27476820d64ba444b92b4cd26525f08b97d2e3051e7fb2c47a3e45e4685a9e5052995a9c9c9174b83ad2299698990914ca055eb90ea13281a98b525e97464bb2be522bd7301)
(k 7 11 0xcf142578af18e2a52953531415794e5fc8c2b55e4f8ee49c35c8d2946d435fa3eeb2823b88b16d4fbed015091f4ac7d9cd4ebb2363148f398bf0a562a3d525693314939b054e2a475a3647973334bb2c87863c06d6264bb176778f95318a42d8f372462e52e53d01524a32b4792b23a95a9596d3))
(br 116
(k 7 10 0x54453a5c2648939abc6793514c4487353a0c9b57839a32cf63bec48d4e24652c2d6a26ea513f0b11799a9d8262b2c8b8a7858a75a881252fb252116f16793f539130b5791712e7522582b30a99c50e418513151631c95a328dd44c14492b1f6434c295d05324a44c97ca898325076a713642d667d94e8b18e7f91639a0d42bb)
(br 95
(k 6 10 0x13ecf22af1504c51425991b39ca4399233ccfe809150e2fb4590b4d499ca50975aa479845bacf309b228f1459d6163c49b1d6798fb5990691628fb538b3152eb4ccf380abc8087b85901799f6c7)
(br 151
(br 89
(k 6 10 0x13952c57a4aac929a0983150864a4d63acfba889734e828fb143cea25456a60a9c9ca521e6af34ea2cf10e359094b87b5791701)
(k 7 10 0xc146c45951304e6af49ca919e80a2a83a3e18a7d972af31d0660483a134312233cd645ca75322a2be03234dbaca089753915314a8a2a79579193059e80835c048f33d8ef3252a893349541322494b5a898226e61a0a262a2649ba2c21b41308a15ca5c99abd8a1e2b92b4a89e29b3059ed3))
(br 67
(br 165
(k 6 8 0x54d36eb24e41d4e404cf4bb2c529234d8ff6586321a8fc8d4ebb14e4052e4fdd6405826790d1e248d14c15dacc9493383941959410bf0133cbb1ff1591892ca636d3)
(k 7 10 0x5d8cf29e7efb094ace2e4ec84d0e3eeb1122d5962bccb759154651747d773324ad343c4551f29e7614ef19a89b2eccb34c8f176a794c6c2b5d61e28da1a976588b53887decaba1e8b59835c044593647b3c4c94a4db15a60d67146cc121aa7a868fbc57723))
(k 6 9 0x45460b1c217413055a5c87721a60ab4b9c8a5c9c897a8875b14893be824558278acc46d964588154945609e22d566a7)))))))
(br 84
(br 88
(br 148
(k 7 11 0xcb14e2ec9722d3f4d9c4911663acaf38996338710e240b2d6a30c711668b29ceac50b72cc7da3f0a054539150214665c1ceb25c6194e849ee2facc9a196c32cc5f22caf2ca347d8eb26847bac379c57e0e20d5162d628491863dc73b0a024d59a1423c7f29d966182bc869b29c29e3699b2c8f838bf26c5f91e45b2cb77587713b459d67badc758eb3dd0277a3c4891667215667d)
(br 140
(k 6 11 0x594408813aacb2345c998addd6e33b44499cbc45ee32d1960b4856296514e41468eb48c2cec3113ed142693f628b722a8f32caaa9d1a3cd1b5287328ea2c8c5fccca54dcfb59)
(br 136
(k 7 12 0x14e42b14479968d08b609d622f274bd667d26646cef2461f471c0cac48c4e577023bec2999d706514a9a3d0d2bd3f0a54d9962354e4298a47c6e2eafcf4938a58d94f196fb424a7af8cb2b6b329c7889fa0ceb3991b479f62f35)
(k 7 12 0x1668d22a54e4654e56b2cf4b89872d31c4ee162cc96dc61e1cc41e168f31e2e8fcd42162ce470f49ee21239ed661a1641651b458a8c326c56e2eb332e5a186cb20ea719685294528735f8bb435665386341c2f98259c3d333ad967d9abc4b8a1a4343ad0d8b8711767d26e3640d667a2ccbc822b2d8232d23599f485a2827ae2a511b429344129c759574d8a2c5d1b43c7548d716583f3dd01599f66b09))))
(br 123
(br 101
(k 6 9 0xff216b32e32b11146ebf35474a9a033b1f68a8b53ed668498699ca48c9118690f8d8b4d3e524452d4651d4d51b4a51f17)
(br 89
(k 7 12 0x13510b40a23392724e6222165210b4092b7fa1b394d6b65f286ad9179189a89e168689fce5354f49ca532f7d8fb2334f95a0c9f8ad979292532f23df64e494a4e7da2e5adc6166082d6525195d244bdf64fe468fa6aa781d95a9c8f95b978a5ca6464a4b9e265701)
(br 83
(k 5 7 0x21a94c2c4362a4a6469fbec8a9fe86aec8d8b7cfcc17da66c3)
(k 7 12 0x10ac331cbb176c51864098e0e3291159cb1d0d4d5422058a53085619460e20f6a38fb0d5a4358a9b9dc95893435f67588d639462bc53e56bb22c91b0c0debb39a1a287394fca363bed422bc9cc34ff2573762a0c6390a106eb16e9322ca35698a8f0be1230b09afb12c8b5190b2b71b525295d9112533531c997587f1ec8322c51c6d0d40586bf))))
(br 95
(br 128
(k 6 9 0x868b30c789176598694a7f3312f4d5298b94f8fbccae856ca66a4fca58b98e59c2c9f8f39a8af28c9b22ceb9497723)
(br 98
(k 6 11 0x8ba7e8da445254746c8b176ef488ef10a4d976539d645e5543291333ae7e77a1a30cb32ee2ef11235d95757a663ccfb42c53a6685a2e7e0c33ccf73f292a50a756df699c8e3711)
(k 7 13 0x11727e46e7a63c45290f31ce7e8bd250d0312230d4c9071ec99c6e528b9354b4994cc1f69e29231435234c9f660e67111f645841abc5f569178dca4eb0b136455e62c648d5e51cfdf66585191729116733c66622ca313f4690ec326c4d9ce36a72122ca5951588d15499391921278c5e662443eb1b1122ef19a91b1238ba3e99c448dbc67a194a1117389de508be8523646e0e759f652bb)))
(br 81
(br 83
(k 6 11 0x14b26a86c8c99c1d0f122b31ae48c65c5e9687873599e46586559a2c65b049a93d47c56cd6f61b4279d4a14ee2f1b1ae388812ccfb20c8584b8d9f63d9951a21c99c6c46e3e94b0d5b3f)
(k 7 11 0xad32c32cd53f0e6b331c59d8e20d49405664253d65c2c5b9861867d9174a636d72862a8590b4d5967f0fb0438ab5d5a2b51e21e8091f170ff2965a4c86a5a8d91b22278a0230a94ff4d880a35422d4a2a530959982bb))
(br 67
(br 93
(k 6 9 0x1f471454ff2228511638a36435e280b143e932389332b7234ae36a71e25141d47b3dae95dacaccc1)
(br 83
(k 5 10 0x60acc16e1ec33ec259334acf6458b616df6af04f5790d48c7b47d071cca1305871b)
(k 7 12 0x1f6ad08561a6c47d86509ae28491a6caf35c458579185739acceb0121a7d98e6b8851167da36839d680ab58652ca59168098f2b3ec9491f9cbad66931f645dd614c408a6fb3bd5e27248e8a8114241d2e9991741d1f75917290974448b9fc3483a4645a2a2f9d6f12ae4f52f566b6594b2b5e931b618f1256af1cc8aa328bbac2b90278a2d66c5)))
(br 128
(k 6 8 0xf308face5345186759e74948cb098645463c769230cb322f799a93f48c4d986eb25e8f885c8ace5296d2c22c61e2c659fcfa479176b93b14f615a44694e3eca5673d)
(k 7 12 0xc529d0b2672f4f4968999e93d8aa7622c61c5d8b59038916c362a164cd261873d6592f27b1b53ca44fe72a4a5a8e8c524c61a9c3f89b23cd725d8a11eb34fd4e81948f10751867194b14af8af94a763aa9e7b6122a53b0457dae6589915e75858b313643d974b0e22ccea45cf526246cb1ae57bec1c4fa46b0cb33cd4f11)))))))
(br 134
(br 90
(br 148
(br 70
(k 6 8 0x32ca71466792e15aa312e8abdee28114e579a65d9437ba4434c35accc72f96e25d17110a35388b4d8cf41d96b1)
(br 190
(k 7 11 0x1a68915b449eeb331ccb044986931109ab12864eeb24bc97d2d573dd15a09621cc9732ec2810b33c93214b30d262211679132a3564e93884d9e5621eeb34892f15a5997265bdc96a7e5999e93a2aa322462ac50245)
(k 7 12 0x1f54114144a0eb10fa58907519ee812644e62222488a64e9389621cc9b264af2ccf21dc9cba4b13dd220af0ecf457986b127e59bdc2593b5c98639a8d023dc59cee790b12fa24b328c3b93f88a6424c0eaecb334cee9127a4bd5e938e64b93f12659997937b87f51a041e622a08328752211f154e56149c971cd022b4af26ca728cb138a2f5a45)))
(br 160
(k 7 10 0x8af313f85859c2d3b32c164f53b276629ee0b87cb4b98939790b3cd627490e1f46995d879167a24c4cacccb7bcacca862bccbba38b118a5de54a58b13ea967a13617232961c45fc8b7d7998626c5772a52a9c43cdc52b2e4715)
(k 7 10 0xbcc25611439188b4ec8dba6c2584bb0c238ba48f93b4088b1873f2d29dc6d1af1accf4bc846ee32778d2451ec210b51c7d154ace949ee3392ce97832def2713f7dcbe921248d914959a6296467717642ece5ba7c91acc52eee9f93f8d91b979711e58191a2e7b11)))
(br 93
(br 82
(k 7 12 0x25c20c8d39acc39b1c871fc4c94f419de53a2c2b7119e8f12227128e6a58451bc5095253d2665a2b28728c2644ef79c92d2764c90f2b46438997233be826117d29f6196971524e99aaba04ef72e2e99c8adc8d3b1ef2b45e829117e1e33b9ca925c66a9e834c8b35cf4f728e220cb7b90f2b45d1908b3fc8e826d)
(br 70
(k 7 11 0x10e519845f93e77946272f752cbf0832959a4422b29425ee31d4648d7e77a841ac95d6c4fc8d1f9e8ff47dee116b35fc448a8c323e95a366b9e8b351bc41de0e0ef45a6d2e2ae9b67861122a359912b1)
(k 7 11 0x22e78a7c30a6c4588b7b97ea1116444bf2a8bf22cf713d3de82b330a644c96514b4ca3eb37b8a0a5a995fa4412622125e2848a48f6b3116e914959a0e4fafd221dc27d4eadba469acc9d9062cd4e38bdcbf3bd4220cef1c4b309f13f232cccf3087348b2d627d)))
(br 81
(br 82
(k 6 9 0x59889d478c5424e7522e22283157892d0e265d05627917e44962910ad2c44597e299b87d936ad35ce25253d24f392968a9ef416588bbc57261)
(br 70
(k 7 11 0x1b41c5426b13e45b5c40942369868f0c215f1730d0245a6c22de67d9ee2048b85a0c48a2a88afc4590b33c789622c5221133b30d6c9a4248b3ed0b1f6b124506b316633c67ac4bf43e2e61b2c9c9e246c21ac4a14e62a4bd3514facc8d3f07613d6e45a172915a588b11dcec679128a9e294c5d026243da04f125c6b42c4b8d69da4566a7)
(br 58
(k 6 9 0x768b19e5994c4184122e22104d721d0230de26d2121de2220d42a099e8a9665510247894b5d164b906678cb2dea70767f23c53b3d3661)
(k 7 11 0x8908b2cc545098e45845c44a144a2a551418a9ee448553c54e67a223c465d0562791e2a08712728124ca19493b10f412862a679b49d9418b89345c838daa72263e25c1fcedee4e45884b40d962a2c4379263d9c461a84891365c87761a06522ccd342ccb43d9e61))))
(br 105
(br 83
(k 7 13 0x1291e250ba479444409420d6819791f1032346dd23cd2f48d1b3c93b07926d02ad13b4f966a512dbc658a5568651b4492829499e8aab430ae502204a53891f19e9ec8de35915e15e8d2948b389965b88dba4f756a4c8388b979ee91246204a2ba4f38f99e4391f4adee06146a3ccb15e712de7a7d)
(k 6 11 0x91c2c56b3cf7123529424648acbd5a45495a530b14af724ccfa7a2c59849ba52f568714554a4887bcb497926ad2dd161d29d9e70b3ed048f93d679ef0923e296e9498af07f9794a6b6290e1edeec3))
(br 87
(br 125
(k 6 9 0x4f4f733c7b96248cbc8da468599e3cc9ea5f6f9f9cc5867a30b2b7b8b32db3f97ce49e8bf9492f4d5297b92958c9c28652ac8b7c8e825056315)
(br 133
(k 6 11 0x9927b4127c4687141c5c53881141249e22d8b8ea4f5329314140bcc3dc39c9cfa1d2431cd5b8b9171d33f538e928291d14d7087274cacc4c94e20cbf247374d93f22e74ab3570ea8f5989fac5e68b)
(k 7 11 0xc5252629421ad4f2b08124ac412562628a78ac6cf72f64beb653a2a20f29314b914278a9c8b95ba0a52f795acca18b1cf4b191a2a9c84f542a0974792b6b1979194e49cca5419597e222a7212b145636f3)))
(k 7 10 0x53b2c8a93f91a3e4fd3d11ab185acc50656c315b1628161c6c61966858a11eeb712678a167bacd1a1844dd0c2b65f85acc8599ef31eec356859c54569665057f0b33c1ed66f730d4a2fcb1bec28506458fa52bcc2965623d2e8db0c45d09468a139846a0cef45841ab4ef3cacd62c7))))))
(br 99
(br 89
(br 133
(k 7 10 0x50c8bcac42ac44b8f14d8750bab13dcbf5b1464d51f58a567b9295aae484856ca50fa088949c738b92d4d6565ac048f8f3102cf1d517305461d57e2e28d58c94b386733c7bad982283253ec46c5d4645c937b88f2357f49)
(br 143
(k 6 9 0x4448890997d7497a53174d44947da5b4cafa229ca6a4bd515153994963286f723aa2d2d2d8bcac8b94528c9b94a3a45e6a58beca5a5e25f51304f14497622f19425633b)
(br 123
(k 5 9 0x22eeb28a20c8f9abec50d0ca09411f7194550e5051594a6a2863a17d0f4bc52a3e2f2b)
(k 7 13 0x4d442afd3b26b0f29643dd32b2322fe2e7f850974a3112ad146851f48f589193ac42a57173bd27290862bb2f79986939d61174f0d6892ecadb0ceb24e2e29456d2717a245faedf657d2f18258a5f171e694a2e9395c54ada52a18a5d0de656c84bce5e1ac2fcd75b2ee2e22d0f07b87d2c59e3287a2f2f16a8f95c04569624944469651c9c9293b84a2b2f799a6cf))))
(br 77
(k 7 12 0x57bac698b5758b9146fb3c5131f1355291256e569d9f645dd6bb252499175f89724a4b9d47d9418ba25465ac2c0b5619774b9592b575357594650c4494aa32d6170112f2feba47d2b42cd3928af28cbf8b846a24bb2fca57d88b87f97cad863c55d062870f11c549a8ba56b150ca20e3e4254b6986152e165d88722ee92bdf6cf)
(br 95
(k 6 10 0x30bdc3055e529d4bb1497ba4c3dd2914b15519095dc6c529634588527e8d1eea551bec4fc97a960294a360d6a38590b46d760d71729329293258abcc459ee24af324e735292f24e8b508bb20d3eeb)
(br 80
(br 125
(k 6 10 0x5d85d9b62ae9115446a249d171f6823ac45906819482aa266ab142c22eeb3995f5d91f2bd864dd2b4ed290cf3f2fe8fa6e61c5506f71068f91e1073f1069bc54da3dd82a3)
(k 7 11 0xd33ac8da1642dd622f1b3cc589470b1179795d7bbae6e8f1627b86d2352610e61698b11ccd345894a8eb14046d618f33acbb176f742cee22f0124c8a9153090ab13a4505d65da2af741cac97a4a849465da2e43945495170617ba5e83759154fc49b4c7b90eeb28d1b61c7c8f879cbe0212ef35889aa9576ef))
(br 86
(k 7 12 0x8733cf723e6308f7b884a7e3e832863ad1533c8ca221c63e938af8aa7d06fb1de1acfb458ef4b822cd70121288906cf116b142d1ef32165ce3e45423cd71f978c143dd2060cee5675a128f7bb4c468e90fe8f8454d72f95c040d63fcacfb47d1b18ac53947b0c42c8a99e5dd15859a7374793946c8da172545cc38f885ac44653f8fa5257a248ba5245e76f70834dd127ba729dc55f6a3)
(k 7 13 0x2d4a322e2c63ec32a667bec3dc8a20c8bbad3e1e44988f61a5d6245c23d864d4eb49ac4ae8c320e7e4ba8d0a06b57a4c0d6eb30e5e74a5d6a1e66b2025dbbc8588b914b5498849ada661c7c5a8f7137979ee737590b518f61d71f3dda64051f61a3c30a2258bed4ab9))))))
(br 119
(br 93
(k 7 11 0x3fd2b2af110a72be525cc5d1f1294ede20a462d6e2260c6c19f170789ce2f07999e630478ccca1ca48b8d966bf10a9ea324ad33789197f9111e3338d88d966521971743d272972b47c999e252a1248c6cc12ce6ab1)
(br 105
(k 7 13 0x4cc9298b1b43c1861f010ad9499e23d2380878a6cb329e3e629114a45390791c053333d0f4b14e94a6e11e456644d88f53d753f9192b0995996a1e54e52c8e0e54d3b48c54e027987a125dc4ae22798f91f314b50369d62221de2a78dcf450825d66898f91d4451b628b326d113c59e20f29514a5c449c94b88bc4608731d53b36c6d4f2f)
(k 7 12 0x49c2ce7acb26613701316468393349c67cdcb97989b47c9733c6b0ff3c6468b59845c9c8b81d43a5d0f24e87ac596494c50b788bce36b50a553822e8f58a2d5a50858d146bc6de64d422de239c043c61f1f59847a945694b010ce4cc4d43aa5458feb165b04ad9363593f2d620529adccc5dd4e14ef1215632b6188b1165bcf245e533d28a95a5220536b12fde61633d3144fd5b27ca636af)))
(br 89
(br 154
(br 120
(k 7 12 0x23e49963250cf9189f2bc73859d68fc5c95b0c8b14e8088b13e4d922bb5897e7d0a5a463b1a6579f69e42d1628ca894b6995f07146a5c3e4a48d861e44ba14a5891919d6a315e51ba62e8d22e59ca38f8a36794f112b95054929e160f6bb28e02a5)
(br 148
(k 7 13 0x6707b5da84515ee1ad7e9123e29c40c1cf74fc7bc7da633c7b5d88120e7b2b68bba55e1cca1404494a74087358a02550827494e7927215cafb98bf3592e53a4437883494ae4794e43985468d29e22479185463dc3a4a32725d5ead25622c51c9cc34194f3dd274ad5e83a961726d0f70725691abd273dccb298af12332e871730cfb06d5c9974fa29170a12c44e831465f94fa29b43a50250a2280abeb685)
(br 92
(k 6 10 0xae946791b4399d629d2e29c9cb3d5e21d7658a34518873a5764e63e204adb4d9e2128bcf4874bca38088ba12bb0a641c9aa35898685)
(k 7 11 0x214970f7a7a568311b4908aa72862362f0121e49e167b8a380848c942cc24fb67a3e3dc5c4e985a13650ada0a12b12b653917958a38fc068a8115aa28a4ab4a215e75224544f27ba350213652a8c8fa764bea6d3308a31025fc2d1f0faf729d2211a20d0aa3589433ac39947450a7532c252d5ad380815ac44493b8f85f859617bab5828f))))
(br 164
(br 148
(br 72
(k 7 13 0x146a72bc4c8bb2fd1a2ecaf5a8c4a58af5a92f28c53946459264307e9b328e93ad4b34c74aec45bdc8ba8cae07e4516a5da64a329ce634c7d47dcc4c8f38b852d1af7174a322a5c29d1a3cceb49e5e25c47bacd3a580fe2ecf518859967590c93a2e5465e3ad2dee81)
(br 90
(k 6 13 0xb2798094422479888c44482a946891695a3dc79478ba15c47d4c8893d1a438fa6106b28d1a43bc48594b4393d49cf224f0b4545529d3f51849d2b13dc5ee41cbaa4a8e98480a0e9749e5e81)
(k 7 11 0x12f15e79097abd124c881102793c52ec52a20a322d45028085928de21ee22546813c4bb2a85d22a78a8ca7a4ad330cc39e28b91640a76973c88590b9f9f693a8c5150e5faecf713b92a5ed330a34256895794b698977b91732d0b3dd46ad)))
(br 120
(k 5 8 0x10f1ff3b1156594185c9c3a61e8a85dd2e2285cad2d1714962a1130b96a225451508f87d2e5717)
(br 127
(k 5 7 0x12f69cec2ee7a505ef2b25693a4a6092b2e327444ea28e770b)
(br 92
(k 6 9 0xa525e890f223aaf34c996290b5aa0487a168b8f7233518ea4a910c3e2e7a9c91d16a979387bbecd33ae5f11)
(k 7 11 0x4043ca221b5227d0822ed2288a34514da33c4695369904f25152f4aca22a628d97271d72f1a634ea72b808f72e23ac97b0ea6b512e2955a7ba8c95a5ed33082bc7da28fca2a5d2224c5a9f49110b189ee1a6453e9d48960a3c9289ec5d1993a0e4e495c55191ee2357d80c5e8a3ecf714195c3c93a0249d2b7bc5d071d64b61e4e64a4e64f0b29e42e4a45e56a0c56a63063a81)))))
(br 149
(br 64
(k 7 12 0xb145c5f65e8e8f722ea99e285cf424ac6e3012a230d626095e50cb2d15ef191f63dea242ca99ff3d52c21616f7b8ce43ac789ff5b29d8a52ca2a5cd32be021d258c3d2734e1646480c3caf1a64055f4525aff475ef4113fa0a4a17c35a3e42bdca0bad6a4bc5886f47cf245bace90faf74b8f72034153da64fc85515154e483a1678cf45c926e93dd5f29)
(br 54
(k 7 12 0xaf1ee5b732ad2ca8c9827482e8757b9d2a1244c139d148c917272f7466e234caf14e5de2e2274a3ab91417b8511f5115d9823dd4eff2828ea2a4551747541a58852343ea02999ebc4116a8a5dd63a57629da628a9c885407332f17649ba55e2b44bae4a722f0113f42d05ef29)
(br 174
(k 7 10 0x9e90b014649fd04a093b42e022bc3c8c17b962ada9a3c748c5062f71d6b18c843d0b3d4651d8084bc8ab516a6995e8588ae4444ea6294e588a894576545417bbfc4550e24d0b455d254485d05622643c9827d3167af1)
(k 7 11 0x111297290a9a36023ec979ef01162f194d148c87ba3cf13fcb9be92f888f110ead16a32d2e5da34a111ea59ee8594d44969a660915314bb16a16b3f4694a6b9e875235d223446aed622648f2e4ff4648b96a23d0b297b95f47d4b21688cfcff129498af1725548a8260ba48f8853ad2e2149f1f4975d8ad60ac48ca162a2b95162e286ffa08eb2d4af11e23e828594bdc8b71))))
(br 159
(br 64
(br 148
(k 7 10 0x29f0b132589eeeb12f759164b9eeb529e7fa468fa5e83b4c1ae7a749450f33d85a0e314cf50d0129e5eaf0ada6cc2438732dc20ce66f2bc9746815ac4cf06291c04f742834e025b3dd6a2168d3ed4ea3)
(k 7 13 0x8fd849dd4515494b0923929272c31f9ca5f6523e47cb3a8cb13a676405e67f93d2732723e8bcb61651430d8485ce4e945458a3f1913d1ec06477127654e1278a028c884c2e5a18a7bc65014565e2e5451731922af122e78c0647593229c95fa8c749693b24b233ee2a41d5b4be02464fb7b87548d275561741))
(br 54
(k 7 12 0xa10fb090a3509228525e42c69d6cbe24c48a8c48e9ea1a167341865142af34d4e4f4a5a16759a65780ca44b52985a46a1bfc2958a448978099e1e49753bc44c843a15a6244891aca75793b0f7a2c2d2e5281fbdc8929546b9)
(br 174
(k 6 11 0x4bd0b2836d29d1949493c04476169dbfc6991d4658a45d1d12f22c456a11157b3c75932f707b91506b123292c04c52771d42ae49d9179285abacd38f8a59e45a9333d2c646f1)
(k 7 15 0x132852c2ff21288ab2b90c256c25cf2572e51a24a615a8fa444a11730142ca428b0b94a4a91bc46286111634cc2571cc7d1aeb5216522835b495fe26430d1a855c88711a42b3cc524cb1788b121280a346b8bf578bf4895a4b90a699ee09b1cd1a610571cee6912154729162539ee56cb529e16ff2168fa463ad7e33ca77488524562f10671ed220aa8d4c94a518809e26b3a49128c51a4ab142ae48b71))))
(br 64
(k 7 13 0x85c3c45a165c64eb516a9d9968f8adc9e16970b6859964b5011f7295abdc5399e808a2c952d858b92527dcbc53a164da3c8ea469ec3cb88672523f91c7c07cae378cecfa59154a55b1ae47b3d01938852530b28afb48deea31362ce8b1469b919270857bd05f628c39d0ca2a4a56e4f3d4b616af1194567624b15a2a7a18b1925a93cf55b11f254be82eb)
(br 54
(k 6 11 0x24420a028d15e5b4a732cc12468a306028f2764465e28ceb177014267a8ea5ab91768ea4e476825665aa1bc435a16399727d89178856a4efb50d015786f2bc519e66b5d88fd154b4f5d729)
(br 174
(k 6 11 0xc12c475922450315096280a144f501a0a3a9287bd045acf48a3ac92a82ada985d12e45214438a0916c2ad3168a8f045a28eb97a764064a203711ee97c467ab91454767648e82f1)
(k 7 13 0x5864b4b544a8cb51515145697290f2115154283cc551a628fb45077309422c4a53e89327ab94295124b431063c57657d14519ee45cf44bcb51a0ca2bd2e39ca44050a308e660a3cea23420ac4911d67b9464064e29ca7bdd2e8f1622167a929d2b928a8f91f9693b3ae4af111e2d4734c9233e84bac46f24c51264b9428e90995d95e51d144595f3d4b51a28c42bdc496837348ca48b71))))))))
(br 139
(br 64
(br 81
(k 7 12 0x24630a3c7f20e4b93629d9e29d96b11454d9121151e3a4fb3c54eaf0ee3ad1e5083191e6ba843fa029b578f70a647b0c7bb2c9b40572850d65792909e1ae028f6b8589828f0e2cf4750f6597332c579ac9491b8a99ed706afb47d4eb5151428c284a96185124051f42ccb3dc30cc227a5278a9cda14e65ccc93c2caf3dc4f609d63ac84d2c8549ce9679331135107dd472b2926e6555e61d049b5262aad)
(br 87
(k 7 12 0x1415c446cf444a6ab1256f7016456562d52629c60ab72b41bcc998b13160e2929ec55071ad1e2569e8ec2e92c6b539eec30c335897cdd0620c4f6527b97278cac458b549cdd1e266419272f6bbac458ad1592f6293f30c933dccf429491829311260a4683938d7284f72365aa9ce61d2515ee58ca4629e7418abec22a5d7988f0fa4921662a2a49a02859e88aa348f1f5621cc7892b39c2dd29b)
(k 7 12 0x4698ac3062a6d624bc0ba8f20d86b14bbac5399e504876588a8c49329d860cf4cd0b459ee4b986a70a745ab4fac10eb4989f6b8612e42b50e3fa4c2e4ee9735c628a4b147f5692e22e0225d628f618872524f51ab1133458937ba9c30c937ba5d96b5)))
(br 69
(br 120
(k 6 10 0x7547abc14ac36288f56a6b2b0cf5190f1d2af95a6c1ad46a712f8a8af137a89494de2a94a8dd62371561a02d715e61976bf)
(br 71
(k 7 12 0xf321e7bb2c91a66cf23699b0c163152ef3346d8635de646ca7b03157d94f29efb91abc588284b31533d0a568af368b099e9bac4af2b4c352a8c4555e538d7295460cf15a943ea9d961fc99ac586c11462c441a672f5792f619964a4949f6b14dd9eeb)
(br 141
(k 6 10 0x5f0a8d6d492fbec48df73709787b2c4f897abc9f8a81d9fd46d716a4fcc11ccf36b9764bcf31cd232e24ba925d9463557a9c51857cf537918214caaf06d46a8d378a89e9f582bf)
(k 7 11 0x59c3b9367da840fd7660afccb182a73ac678d79f95e4fc2796aa316aeb26633d1575abccb3709726d6a264799f55e4bd5a5f897a7eb5186a307335d6acf19ebf1864cd46af15e5f996bb358cb33cbb06d3cd4256957418a34bd36af17651afd0b29))))
(k 7 16 0xbf49b04498939b8935c8cf2c4933dce6af19e33c8d09b2a8d68d95a9326e5c9e283579ee4b97f0b1724f55e1cdae7bbac3ad1e5cb2c9b8e9478a9bad1b6b9450127bc6c23c970b5f90b1f6af5c88d86b46d4a46a3c8090152ae596a31966095f2571111a4d8cf4cd235fd14e647c9b266bf2c4a3789592243f90e3c51228cdaa5244466a28894219e022026d9ea3572bb)))
(br 154
(br 103
(k 6 11 0x2fc5fc8c5191d20f33918f187b2c91a1ed3222849ae3063eeb0bf47dd6578b95d8bb22dd27b853ba5a614abf2b4cb51c2c919455d9eefb)
(k 7 11 0x47c92b2cfb3dc7bb4c788a55f972bb1f68fa0e87858973013de461d2bb47c69a9cf78d8af32cd31e25ca66bb142c1af98c608d79e9931d289404b9518612bac15388fab5ee28d2758874c6c23596f10c251ae5773b056b2cbf808eb0fea35895e2b5ee698d353841ce71b031528fa65bc4a32e57687))
(k 7 11 0x91b4c48da6c547ca4a822a678a82d39dc2c0fb4539a36224a5265e24e4a55c982bb062b5d6a3accb60839bec35c2c935797121737514f146da625a88ae4b88873ebfd1b0893e97146bc5773d127b29012ef39919018e8a994ed32ee767f95316e53b4caf2ecffa0bdc6593b5d88f11e8dc4465865aec628717db4a833bae87d1d68f1962ee76ff14ab91762ed96f146ee22bc75ced02b1)))))))))
(br 98
(br 117
(br 144
(br 101
(k 6 7 0x13741c7715283d7c549254db3c41d7a21d6654986ff0ae295f214abb266975e917236c35486f24c8ba5d671f)
(br 92
(k 7 11 0xaf0ce970c33b96e0eeb726cfe1dd9e7f87b0577da2e41a055f030ce4cd1733c9b8c9176bbe440d3a4ad0707b69c7d2e1ec29bed5e2bd0120e275f64c97536bd0de2455e4a419e3f174b86f5288523215cf73ba4413e0e8f9ee7fa5d32b3)
(br 128
(k 7 10 0x8aacc97a0f6d1f45088b13681578af15d5f9662ec7553370854b897589524cd4af10fb4d8975895d2bb1d5084b9a6b322d325cc4c9e4a4a2caf54ca4528ac93692cbd7641cd70fefb26d6e40c934cd255792b0bf0761841af4870c243a2cc325e7ba657e9d)
(br 146
(k 7 11 0x17aaf0bb44932b30812aa843e9361d4ff5091b06b9c9068122cf1578af1518ca3eff133373c5669117e23e67788bd8d91f17a772cdfea502eaec7dabcd733d022dc5d2fcee2fd4a0775fadd162dc30a068916e579765d214489cd7a9d)
(br 155
(k 7 9 0x871dc3391b3fb5c18c8dc8d5249b3c9993240d222748cbdd1b548a9152d745afc1acb2a143e9167b8c8499bc7d838c788b19c0c33a0c33a4df6af28248df64ca661ac9b2463b458fb49adc5786b4d916498af24cce45d0734c8b2a6b287b97cee5f8df194c96eb3)
(k 7 13 0x4bcaad4d61286584bd2a67e7fa5f071a645d665d92961c7c4c854c6c764ac9397e9d0f635d171b45cb3166ff8c8a9244498894897626552284e69fca44d9762067b57a7622d7e40c8e97d6e9d116578459ed531b7d8a50eec334c5d9529b2fc4b932b38fd245f8bf4adfe45dae2ecaf2328bd845fd2fa48afa1a7f297d8a522e9d4a461aa4b31da61bfe3e83))))))
(br 124
(br 140
(k 7 11 0x9b12e45a949e8bf61a74598894b87ba3c7b12ecb5490a4f4bb2945496e52afd3b41123a88af2a45d9665695f594384daec54abcd32cc578af4e95a5cd465e15e9d11e9b906566c2a92b4b97ba04438a5a0836d2454d065e292a29732b22f1f4ddee2a49d1cc8b494bb5fa84308b90db51578204c2b94b8fa174cb08222d028f4fd52b1)
(k 6 10 0x2d51b1154f62e4cc2e94157c5d032fe4ad71497b97e1ef618b88ead4c34cd3727a45d0e30dee5fd262a0794d89fcdd523c52e4bd7661c5e721e29d46e4b1f))
(br 94
(br 95
(k 6 10 0x16e9d23a711256ba0e48c732cdf6910738d9531164da571b7d8572760e41d041763ef1045c7529548830de30a149916e2471d34a2d3b01)
(k 7 10 0x3fadc29907b9a5c92a2e7d915197178f92d494bb2ce0e49457c5c69a7e2bd665dc1c4a4f14cccb8bc7eb28722a506562a254e2e8dca5f64e49d8b99cd444385da4bc63e284f122eb6ce48b9674183915136474e62be466b095a764a5d80cbc2e566455f64bc9bc7602f7))
(br 84
(br 128
(k 6 9 0x95a5f450a99f4baa9682aa93b4fe8b19045ac4fa4fc76a7f1f4668b290b34c99e136618fccf27e599865d978819743d9cd2333d7e4ec59cfdef1d)
(br 140
(k 7 11 0x579664ba6661d042f92b5088b2533f46e825c49bd067a4dc26e825d16673aca1c97a528e88327f5d46d2230610eb72b0ae4cce73f2ee82bf1228e95932aa19e9172a6ac88f8ea5e811fe8b91eb2a4692214264beb32fc1853242a2e8332c8b9968f46e82f70e620c9124caf429960faaf2cc2eb2c20ca545cad1eb1)
(k 7 13 0x4ac9995e2bcb37d88d97efb41e3b4125e45c8192f4f4f78ba04734fdf645440aa6af4fe0e3dc4fe2f37163458fce42fe368ba7a21c15e815762f2f50ccb4fc4f67e958b08f73f5fc6df613630ccb95c6c514f29fc5e3e56d3708b9c6eb61091978af589035faa76d32c3acf60f29)))
(br 89
(br 164
(k 7 13 0x55175772f22eaf2fcf732c4de965f90e25d2997c04ff12f21d0212e813683fdee971fe5c9ee79cbcbf30c64568f31e2a50872aa65764bcb08fa8f2e4f15a8813fc94aa28717245cff40bdc5c902809e4f14bc7c2bcbf7d84c8f343cbc24a8f188e6bf186265f68bbde324bca59e478d648c91d4cbdc4cafe3e91)
(br 64
(k 7 13 0xaf151476db2f25e454b0cb52f8b84be2e9fdb53d9494b8ec1c4895e41e5f253dca2ab24fcafa5e25e76176969fc5e721e4566da992c452e2e9794c7c9787734e7e297295048fa5f1d95c044d82e85d8bd650e60434d722aa3b5115e45d0e919789327223e5697588d322e8f12b4dd32911395065645e5e977ba0719)
(br 174
(k 6 10 0x27248962fb16221c4b91eb19c91725cb578c7c265729b92b32d37a081157297589172be8fa7e9bac4a18739fafc4feb65457292cbd23190b147e528aa3b01)
(k 7 11 0x2b3194551d0d3589e2808314cca49294580a821f6328b93d2c4999485ca647f9d44592e7d0f12a8fa252975c94a791620f3173de3e7d8cb11ef72fe321ce4a9122dc430e56244978f85d657414bc4bac632273850972c4af2923244aa248ae4465228f0871636d8fbc62e6d))))
(br 139
(br 64
(k 7 12 0x61bdcd30f24bda665a6c8e9164991f0d69b32d3aad08741d86658cb4bad44b869a0c79a6c938f85f11e14d2e49922c326e0e7d88f19e9165ac4838de4f4fe14c9b09b20d3a87106f78faec959419e9952e44f51e20e5f3706b97b5e3210a61cbd032571b48df64e43599549ac463e732f26c5d85da0a72accf60eaf)
(k 5 10 0xa5962fb46478907979dc9e8f157897a3c1751e67cdcd73de322522c636af7d858a3d968b))
(k 6 10 0x20e7dadccf09b292770814e8b72ecaf94bee3a1159bca5430db8583cbc8085c9f6af8c86b8399eb11194182653a56a0cee4bc1fd6e9d3c516bf)))))))
(br 87
(br 125
(br 89
(br 64
(k 6 11 0x514a2919ac89193a1c8391d49d3b3385119e5d3dc8456e9ea2a1642d039d9764544f9ee4e8eba424c579f8bb29c938185f2464f2f1453da5ef7)
(k 7 11 0x50443c05114bca2a42978c0d05114852f32cdc858ae202a91c516449212b4224e2476426549ca4498514f7013c98122c933893e4d87144c343893642893ba48ec8526b9087428ce10a40cce931e68728a9793674a4257948490ae7b868e923a79206909ecae90a873dd7291))
(br 69
(k 7 13 0x51486c8d2107e66c9380c868a79da8a6d9f937529191524da159e516472f1234185320d0324d12b70ef25253918a9284bf0872ca9cf73990d4989dc852f33e067b0d78b93f4f4a5a293b079858fe49cfe1af308540cf3ac891cfc4467f3d07b9fa2ebf3a4f726688cdc88a932fa29192c69fd0477ca64e4bc24e5e99a575f24291cde3b1b)
(br 64
(br 77
(k 6 8 0x16f2769f107b1cac7994591c5c948372467b90929153459e96274cfca2a2a919432872f8e87f1ae7703)
(k 7 13 0xa122e0967f81923399e653aec3dc8e8bb39a84be1230345c873589d17d4e93b0c4f97a7982eac4ad3684897c6b28b430d67b9ed2f14ef3918671ec5dadc2f2b2f38a86d0fa9d0ce91679031542aa8433a7512832062f9070e65145c4ae7e8ad3d8620c39a06429adae45c94cf435cbce9a28b117d8bc5413c67418bf3f939211463a93))
(br 94
(k 6 10 0x9b0664bd4117e5c8d7214da141bc189ad36911e48713f7492f3a4e228843ae5228a89d224850f69126e4283)
(br 84
(k 6 11 0x1869126c930da3894214a831d49124c344293e1d4819ecf34d87b1e5061e526650f3618ad41885499363cc90944f73da74175763dd06798851ec7d33c9f4d962528249c5261c461a850e73)
(k 7 11 0xfec30b95093a56a0c6b91b8b8a2a44ad225272c6523aa4c4288ea42894994e4e90d21b2740c2ea7488a3a909cd4a56c2865291a830d162a0c6c5167b11222216461ed4b2136bbc959159086b3a4b110b5292150e467b90d2d6738aa0e76243030859091541dd253d629348c9ba0e2e3dce913a24d0b212445cac59e53c5c82d164aa4ea0d0e9f))))))
(br 89
(br 157
(k 7 12 0x5db4c398b1a9c965d91635c8c61e0e5861a2882f0de5d94e45a1c6b408a7a830d3bd2578cf4958d66141728114c66a20e269c3437cad07a085aa04506567326e53c348f80cbc76a3214e8b0de2ca94b9082890fa9b0d6913d8bb2826b42d0b210a229c8f26cf2388485e2a526c8f1c5125c8f123a9f23d0a22c42a7c428bb2aa6cb929d0214c40cd6b52b6ed2948b29d22e9)
(br 149
(k 7 13 0x10d4851125a3dcfa37a5285d044b91e48a9cc32e29ea425fc945f842a45d224a8ba5ae922f2f435112a2929f3215cd3c3fd0ba9896a729eba5194062e88885ba501a0c9c2fd1653a82af9952e52f8b915293574fc81c86531d1024f5e220682979251722f522f78c8bd17a8b1274130dd24a487d04a7475171f452bde0345)
(br 133
(k 6 10 0x1274dc459459e9ee90845a3e4f0d08ba7f294867a23e4a5152128a7fc968624f292931d4966ee927a8ea4307)
(k 7 10 0xe95ec8ba4ebb22c8ea4e9fdac8383d87d3645901435075dcbc90945a7a7ed313d13da2aee2e819292830d17f019794f1267baee4ef326e2fe8a8e8f755d2f29cb18a77c9de7b22e45d1e8082d869e28bad91941c3d9458ca0f8b25e3cd6d014d8a71173d26c3e85f4587d22ca73dc6421d73074057723))))
(br 121
(br 119
(k 6 9 0x4a51b49c4989d2e5021f281113411171143cf4539179592711e1d904534ad164f5298dac47ca2291986bf)
(br 149
(k 7 12 0x514b90bb2f4f4a2a9e21481c045151661c356230e7a0ac8b13b869cdee8328a434b97ba7a8d8b14664e8f1193694a24b0d7c8b4c352946e5e40480d14b97b9459ea22a70a93d836c65012028a9f2a9a2afc1425d9784b53d7e88a4ed7)
(k 7 12 0x22e979e4bf40c539221529d93b22e9ea735c91afdf21729b2ee2e29c88afe0719162136bf8188b28a9b8bc048b93b28a514f218c8b33d634f4d850647452473b24681d0c94a2e4ec78cf646819452d34197d3d4e4a42a5e25049b2368b244f32f6b9174fd2f1072346d7f0d)))
(br 97
(br 149
(k 7 11 0x23a6b03b439224992346d1686afc1edf29f85daa48b9192f8ba0c20d421646d1027b4e875484bf07ba2a1d524356252922a704bac50225ca529e58a4e818b92727a695b4a51d28bd151d7ca3c8890fbaa0e1ed172d7831ff075f90774878c3d074467a0f67f40c5329642ef)
(k 7 10 0x45c7b8bb8b90d918a912f869d35b8da06a722a1535b91842c6636a1a06bf2662a50d22e22f33409aeb6247214bc97c0ce921d760773f4352140c29c93acc5e370724e4f483c850f4766627a1e4d64597eb1d6e46ef))
(br 105
(br 119
(k 6 12 0x8f45d1b21a3da5687a2e436765d925282ff5153b8dcf4516568e8912831d8da0e126b94ee2ee917258676819334dd5512f3d41e361f65691c848ba1a90a46838530a695d1431cee36b1)
(k 7 11 0x1031713f2325f0307b7c97a3fd1722f0b418ed233172c5373723656d1b0e28d98df214f8ba06e9232569370d48502a70fa3a53e0fc92c0c9e96b8ac5d063e481ab54e204e947cac8b9173e4d61e453c6c49937179790b46c49636819ee42d714f14f5ca3a637c94110ef940ccf206a70824f5af174092b28317266959bd7b07))
(br 93
(br 131
(k 6 10 0x51c7488dca6d31d2064bc8753a4a3ea2f3b1df330a95393e77835bbcf945d0d9dcf41f64243840bb54f4cdd2b9)
(k 7 11 0x1ec5d16337cbc45a2ef72ff3d2fe819f2e912b1db2345c95c0cd640cada2a7ccad4374a6c4385325c9121e1a56c464b26317a4064297a7b2b0509ae43033d9213e42e69f0374a9c48c7fc6552295238192b48df224e8b86a2ebf1538d86b20694cac9ec6d3345e4221480c744b9278ecad031694b94a9dc6c95be5d224c29cea8ba957eef))
(br 129
(k 7 13 0x45c8d8f6a7236ef29f0735c1f27d4194e8ea0e6bcaca1a36bf15a748b13a69e4bcb1958ad14e1ac4b95cbc49e6eb7418a52dc13e531b2b5de34e7b2ddae4043f2164952653c6d7e8b07f0f90d22cd62ea46173011757a14e95d1cb1cdd4912f43171338f697d3c5b82ec66ea86cee4251421cec5499d622f45ea157e53c45cec90a2a8393f41e523edc5d29b)
(k 6 10 0x10727a35e1b2924e5067a49dd29095753e0f172fca09235f9624fe4224e2e484484df0d27a2ec5d0219c8305139ceccf4f89fadcb9a2a9f9d27348c42b3d161ac41afc788a739ba57a9b))))))))
(br 105
(br 107
(br 144
(k 6 9 0x1ec8da7c2a8894c92222e4c9549150af43e586574c317a3da752eb90a7a5dde4cc534ad7a1fd36264bd4586f1ed3ea51025291747d96a7)
(k 7 12 0x9f87f9d84fb2e671724a77a6e8cc6c4ae1a4960e4fcef3fe3632d3f41c29c929872b154a62e21a9b1074d8ef4352ead24a2752ea524c4b94ab913786a2e295de9fa9cf34b2225688141e2e4a48d9061a4f87d7c8c325c8c94e35be57244488bbc9f10d2748f30a2ca152cf44b85696a5cc340ba4353c5d024fc53d72972568da9dde12b8ac5c3ce2aadc3452be4974589d2843fe3283a568fa5d7b2f))
(br 127
(br 119
(k 6 11 0xc0a82187699496688cbc2ee82949e25994b88cf40a6b94b9668727c6592e8889f8dac46583d8c6b94b87d1427f20c914ec9f5d93b5998721)
(k 7 10 0x23c9687b4a69e68c48cd65dd3e329b176276b10bd85a3721928f91632586b2c8ca924a61a17aa590c7c5a8ad0e36fa085ca5c5da1c21cee9b7c955495335ec1c85a4216f3c92325136b5868b125e8525c979211ee7665aecf78c89eaa24bc8e0e52485c863eb3))
(br 97
(k 7 12 0x11925f0d25e3ce2e99a1e8182ed163bc8c9ec3c4392e458ef174dd3c14d3652c8aa7e91a061b1f27a46c8fc5d020bf2308fa7ccd1d7c91d1dc6b25e9fa6e070721a8f86f25c8683e37a053621a79a7a90a04f95393f25d233b92f8391d10ea7c351f2b17243d11368852b43da64a72c5179182767b1748c7b7c853a675b266bb2432b83841a9ca0a22909b4479e68ba2d4aef)
(br 142
(k 7 11 0x141544a4c7c59840c5cb34dc044d88113641f226b5091522f0714e5992335c66a21ae232f0b38ba7e17b2b17299c5e32132b323e02f709177853a453e5c83dae445e92915985cbbc80a56a0acc6054e46c53d5d3656417e0f615cc5d0214e42ae5f2e91298d865a9eb9808ef46d0126e6e2ccafb2c809015ca64bd9592b4fd4126ccf4a49c93a94d3d2f0a13fcde0f21)
(br 92
(br 167
(br 89
(k 6 10 0x1b5768703144861428b54896240a6c22ee94891ea710e4ed4e0a61f0de5890a488f45855194a5a712530d8ba5c42a324a5224a49dc650748d1fa885d8f50b2964299)
(k 7 11 0x1bc678cb3b94a9320e3e5768723c96899c1d03908cb4ad038c87b8f9734ac298ee6b20c508f952b2e2e1ae1a971e6102718692b495214be0648d2122e83ca5de4789711f19205217ca9c2f88f1ee1a175f24292e9489905f79c5d0d3e5022425d24a872657a9b))
(br 157
(k 7 10 0x274658ee77aec95880c7d1999858bbccb8ba5c1761a2425d5e92b47ccf3e62e81a6c379173c88522e2a9e491205360ee3797647ba4aea2e874c95d25e8fc5d2eb30712568f868978194a12c2998c9196cbb7793d46525485f23bce90de9947c8f1e566a7)
(k 6 12 0x3e4529f4598b33e4de3ec945d820497772fe95a1d2e4e9424992b2566f4dc5c4de2e52d114bd1f42d6681a6477a3e8ca1a3691f466fa1f26d2cd4a10e71404b12849926c74a02869f28ca04baa7)))
(k 7 12 0x4d92e3f97465a1ca9a3c7925610ef953a6e8f91e6d0cf1e70d19d3643d960770d32d213a54e25b0d4651e8b31640d064d858c351923e9e2b4a3ba4f71ee8f9590d232873a4912c5964848d9fc7b19cf71d28f8fa7c8c8cb2071939822cf26f29c38a1e1a1bc6727c7d1ec877888747acc4f541918cf8f878c6d0d236f95a64a5951f4dd3d4352b90a5aef))))))
(br 93
(br 127
(br 89
(k 6 12 0x4bca2a82bf2568192b9d88ccad0325ebf21d44a49414950747e468585f90e3f10e8125d071ec6b9590f232839ac8ca1a90a1e772d2b68fa1629319484a7085b890e3ed0656f7)
(br 119
(k 5 9 0x506c644586a9cac4854b030b94f6427ca3a41ccc7c94e4ce4297ab64ce0e267071ec979e97f1b)
(br 129
(k 5 5 0x1192ae97a6c359478691b1f28374cac48e325161abf)
(k 7 13 0x23f5325f1924a53d3b8c899c563e21ca70e653e469f2f60f210c64654525f251da18d4e65cf64614f190cf259d8633a4a994f1f99be44ea427b88aa0e162d450cbca0cf496a9f212fe470d24632c8326d7a54c6b26d3e61858c9f29c1cad9ac7c951919869b1f2999ee831512e90ea7c292332c5c563a5a8f073e87b1f24ca469f5f8992324ea36a726c4fb2cc321a4853a575ee65a0d532b))))
(br 92
(br 123
(k 6 10 0xf32b625ca78ba0452895c5d061bccb30d2e20c814ad4ef911729d020d66122e91a5ca743819a1c5f48d0b43c734cacc3e6568f8389f743918fb50c8b8e693cac8719d669f)
(br 67
(k 7 10 0x1bc5d16596844a6ca725e2e8112b9d94f13b1713b0d5751b29f2191a7c9d89b27cce27d072569b29e3648433c6485494775153af9074cae7607c9087b0fc8c9da2e83a3f2b968f30b1bee9f174ed0728a909f29dc7cceb3)
(br 116
(k 6 9 0x29f231399dc1c9904ccae4653d3b8394a9f12fad921529394851d83bbc4b53e3189719d025290a43c91cb4674cacc9d84098e42f9)
(k 7 13 0x22f19434ef28b1b09781829a5dde4ac8dbbdf20de5519d6620283c0c508a13bc3446d2eef0818ea22929e6f914e4ba021dc9733accbb2f12e7c92d524fb8e9033e481cb441e6667a788095f8ca5e868df3b2871d20695a3699bbcfb22e3e53a2643da760627c59c5ccf4f35853e06929f6287034ce0e8f99c26cfe5393e3dc6c3b86b2148381a74bb21))))
(br 97
(k 7 12 0x43d2f25e81a2e87d3c90a2e21d173e63243c79cbd03869d2a7074d165e22e91cbe9e1368787cac9592f918be3dc9d46d4afb25e2b691a062e456425649693a873dd1b29521868a106943a751b7cc7c1de4645d0d485338f8fb137032671797a5687c1c90917434f32644ca754a16e4b4ef334ae0eef)
(br 142
(k 7 11 0x97d25173e491c843589b9097f031229186f525d217e427797f6117e4bd7a185f20a57baf4a92fce612f012565eba49588ca3eb348dee77a45034520e4497a2149959815566e92072f408b30ee41e426b29277ba48aa0ebf48ca47ca4a40c97c85f61f6bf29e56152bf8385fd6c21a95df1b)
(br 82
(br 157
(k 7 13 0x4052521f191175050e4848bcbc9f3bccb43d162665a0ee8fa0cf37bc34bf84d9969fa193d8389f8f93d77c6c8f8738388b206674d90f0869f1f5176592b24686984911d3033e51724681c854e22e4669e6f17c54a431f4192f25f2177a745a5de2e9014347991786867929765e23e9b41d2b1231eacc834389b22d2546d1f3bdd2f1)
(k 6 11 0x4ad493e4bf44501116ef0bf9689921d161ed434bdef0d11221cf33b85d7786f174e94bcef4f5061f2875f8a29d0be778a1265174957f1b))
(k 6 10 0x17acd232564f9668f8cc4c89f65a3e0994097c7315d66871965262aadba4ef0658d8e659859a661a20d3abf))))))
(br 84
(br 97
(br 123
(k 5 8 0x23e29d3a7f9ecacc6ca991f8b9fe8db2c4c8810f69d4397e53a3a56636fb)
(br 141
(k 7 10 0x9b0725625c9a9b12e25cf21175943a42d721a19df65660e4bca1d6d3656d298f9165f03dd24e62d8be1ec2b8ff5b4d84ed6cd745afc7c9214bb2c9f8878792f41c498f643cfcbf3984ec8c97a7b0d47c3d9f32b244fe45c790f7212c52ea7)
(br 69
(k 6 9 0x53ccb2cd5b246bf14981a6665c642ea4653de665c34b59297995b32e4648cf999bbc378fe4bc7f3ba1e6b9035f9453e5297790f1fd972b)
(k 7 10 0x7b32cef3fc454a54997e3d8bf25643bbcb332ce7272465987195814526796592314b959fc674dc3c1394ca9ce63ecfe09d539e4f6338f312b809f67f1f68099d074dc0c3395b296a71dcf614e7b4d9214bc87877219c48f8874da0e1045d538ee7b9594b12d94a2f2143d9697))))
(br 107
(k 7 11 0x3cc299033ca4c6787117d7e538794991b13f2115a8dafe0625e4bd9e7ca9de68b0fb4589fa5e5fbcc464a7679cc978da1e2051b1fe27c7f2ec848ba36bf81a6c8683792759949619ca5a594a09a4839f4a59e81f53e49ccc3c483a0666459269726c1cd2e22d9e52c6e42cb)
(br 127
(k 5 10 0x60caead897539214a61683a3e2824893d0b7bacc5a88f4661e0f2638d90629c86a3deecb)
(br 142
(k 6 9 0x4d9e4459372113f4d8b0a034b3c84dca642b30c3a0e9127b2c65941809f64ac8f9217dcdd1b48bdc4187bacd030bf1b4881fc0c34c6d36bf)
(k 7 13 0x9f29e7da6c27d0f4d9192668d9e52e2668b4790647c80a3deecb078a1a8ccfd1633e1e8facc33c3dbed7e0ceb121c9723c7b2fca481a9d61a7da328b0ea465163d9f6f7598cf13e679661f516b121a167194551ea0bdd963cc7b88f0a94128a86a4213ae93b2c2ada2d3d77acc25e029e87727c1dd1639a3d6220c45a2e8f7b93322c7d45ccf90b2d4b27)))))
(br 90
(br 89
(k 7 13 0xf32863a69e4ed214bd0d4ad724be3a27695ae490c7490a5eff9fa5c1cc5392b2192f3b5c895ba5fe1e63a45c3c858cf1d30b39865cb46199d0b4b8934749145c9c5c840973014465e22c4f89e7b186a7a768e9fe9990878b0c4de42ff0774c8f6b974c0c9690b86a424863a47d0d25d864ac91a16215f69929c49d1d95a16975c8a0cad0b32dfef7)
(br 97
(k 7 12 0xf92b47c95a4ad327f05f9192777a0e3b8697ca1c8387741c6b4090f77a4c8087f7791f2c5f286a3c2d8ee9b13a35d2b0227ca1acb23d024ac83be458c34918e99fc0c1ee3ef73ba5c81917358974350f3e5964cd0346dae43c9f92ed70867c9dc7ca1a35a3e5643458be5de8b)
(k 7 11 0xd71124863a0be9f1ec2261a4354ef319e5b92990c0c3da5dae8b1f63ca4e25c3583d81c752767a4c8d90b243038e93f25c41c9f90c0dae9b23a5c9ae474909eeff7c89d46cf749c9b2469724e1a0ee409231cd0e9708193a3a937789d113271153c90e4b93390b5d16cb)))
(br 120
(br 78
(k 7 10 0x2f51724c5b9fe137174a4a733daf0311b4d96e4ad7e266d753bcc1fd0e4846b9856e2dd2513e27c8a7d5c9215385cc9d7acb25645d0d2fcda2b46b45d0235c90cac97c1c49afe066586b24a52b5c2ccac56afccb45911087a5c3cbf21b0345d07295dec3)
(k 6 10 0xb91af0310e49c4f52199ae53e4d94ecb28295a0645c4adda8bcfc95a77035c895c5c8b9f64eb323650e1a8189b11f1b3fe0e59996126b322e43ae4748e945a9446dd28391b86ac656c3))
(k 5 10 0xa717efb21a8b9fe5c82c9e6a5474b945cff5eb2c868a78f8b722e7da36a732d0246d16c3))))))))
(br 116
(br 82
(br 94
(br 93
(k 7 12 0x185515350cf250b338865509e365094505965088d9bd0d2cb25286a722e762a2b515133983254cca77f9d42d6764d495a671d78c044d8b21a459539064ca748d833c85fe06a49642ff428ef0ba1cc853a89)
(br 81
(k 7 10 0x2b4908713f88b9fc8bb3ccb496a2391820ace230438accbf85917196307133b679d49ca3a2e45fa0c9b908776088bb2cb29d065a3f3521a4ec849fa07259d83acd52126b495064e504a5cd40cd25214fe3b01)
(k 7 11 0x15e53b5c6090122453a0d5efb0ea406062e5e29b09b43c8b1cd27202973dd6a1ee4ec4ec9ce68f27c32a02232cf15a2c4793a9760b2c3590d1ccf18088b539277b85399f5125685a24479e286c055eb3)))
(br 89
(br 93
(k 7 11 0x3528499194539f64c9c469a442665621c8b33c9993871116285012a9cc28924919dc3485a4653d2149459e032b9da0ef106f4c8809b47143926405252646f42ae4858874f442afe5629c9ebdcc2a2e461190e7854594676ff)
(br 105
(k 6 12 0x51ae4116ef9da9c0f144dbc860a186ced4e2b8d68ec548ebdc53895a24929d4b19d82993f3b13ed743d1d8bc2c8ba8a21b4f4950b11586a6f179da3acf)
(br 87
(k 6 11 0x21e8193723a9dcad125393724df71522e1128745e56f70737d82d0891a95c8f9581ce566b29e770114539b3ca4a568ea423c4a4c9cd740e2e3c4518f6338e6890e6a723e764049abc5254859f0b)
(k 7 11 0x359e289122a725e2925b22e06478891169393c04ff0809e6063393f3fd1647c2c13e1a8088f8abdc9da467d88f0e686a42893c62a3c53f40c9f43c438091d092a7d1258cec3997e378ad478af171217fa4e479d6161d485c5c9911efb7b9374ec53e4e479e292aa290c2cb09279b83f78a8a86c8d9ea3))))
(br 69
(br 103
(k 6 12 0x8346ccb23b233ec519e22764e276d32760ad1e29e369bb2cfb6095f1724649e2e8e89da32c18dbbc1a6c15393648c8ca36c165c843c5a65d91b24abb659af0d)
(br 139
(k 7 11 0x14e778a79bcec8191e42d0324d537d9deaf22a4cd822149ea4d33589ee13c8d9ad5b49c69bdd339d91b8eb2c2671b5193315a53a6715699265793719d1b8189babcd385b5c4065e9fa9e5792f77899895a14c19eac49992b4cd1d28c051ec3)
(br 157
(k 7 10 0x101266a342c419625193d4d9ded309ba0e06779377d91eaf24e28cd62d4a3998b57b93ecb1829990d1cd0b455a67d81da1c868fd1b81a9c378513b8674041f92f53e032b4d9214054e246ff53c95c3d9649c92a74ff434f146ddebb)
(k 7 12 0x8f35c57a3665977350032bbfc5d9ee2b62b1d14695a2a97a368589a87d86b2e4e25e95a470d46c7891b58a2a8f6190d3dc37aec91a9d0b7f9d41cd01508819f6af5393648c3e927276591b203034adae871033ecef579a65192b3bd861bc7da1a77a857699))))
(br 79
(br 139
(k 6 11 0xa10d785a36237273dd037da4c808b3afc5385833f02d7302bf8d8b97da8c4b90b0ce8f4342ca74891625fc6d46cb26c5683f96244ab495a6cf7256cb1629b93aa79d8f146d2b26c8dc2ccb24daed3)
(k 7 12 0x49490a4c3e996475a65d8af0fabb7dcd45182c542fb578fb24ac1658c10532245b0b3dc4950643596b10fe418791f4711b45aa7698cb06f26c5b250feb52e45a8b1404892745a7d13a1f48916a9d773b07f69a3e0bf91996bb34cfa40c38aecd35a85c86d918e6bb136d3538bb2bc91c6d037da1c2ee46658c10f1519271b48cd31e2699f64a0c19db4d4e5144de431d4edf6cf))
(br 59
(k 7 11 0x13f2fc49c2c24e9777886a5c92a1b0f42d6a435177bb2cfb24e7ca0624e7f40cf75a8f114ef94352ec30ea232f743d962027bb2c65c2e1a35c5fc044cc2cb1819f6a304ed0e7610699a0f3b1d499b3dde154c32769d08790a16b9818b5246c31728720229d014e9ef3b33e1abb)
(br 54
(k 7 11 0x7d07afb30c4cc42c05f6af3c4918b186a3290a8225d41305219ea3ad30f18e93b90901a091f4066a4d47fd049d9eaec2bda64ac1d682bb0eacb3783f90ebb0ea43b4c93538a2cf450c34bf2b5861ae53b4c28cc1caa2acb0d3869158db0e2ef909d20293578d7519727d90d454b16190d20cfb12e43906b95d89790d4ea36930998a97b8086b3aa8c3790d4c9063ea2abb5f8c34ec6989d5da02b92354f03)
(k 6 10 0xe620d3acb09313a971cd96b52022c48ec05f645cb161abc338679635d27860a9ce653d41304b14b90a81b4c588a2679254e9326050f47e0225d8215eff46c9d2d21bd3a57cee42bb)))))))
(br 90
(br 92
(br 89
(k 7 11 0x8d1224392f294f449e062bd0f95881d3e169318e13c9a10d0e13e771ec1ea1d22264714850a33aec5d90b4ae524a57186a7a4ac3bc2e42f72ba2528d3897108b292ab2d20e57cd522ed14e49822845486a6614c91749d354a5214286330ced29d3b1ad1b01)
(br 124
(k 5 9 0x3b9a618d0b2d1599691b12e4d93f2da8ae292a449989598cb09373b8da0e5462f21)
(k 7 11 0x27c39a6cd330c808ed289030a281b4c4eb2c4ae06bb3b8d31a69907f388bb9084e8f34f809e29b6387f1f6275e2435214caed3f231e2389224b44ad8f291c4f12c8cb30c164be8bc0d0b9a92927a85bc49e8619ac061a2ec9f3bccb0c69fa2e7790a5c8187f5d86bc0d0b29c94aed3b3b93b29e5466a86a42bb35d3f07)))
(br 107
(br 89
(k 6 10 0x2452b2da0df034489fd2d3b35c043986b4ad0794bb4ff2865ae069da7aa712e939370aa48ca52b49d5e14e73879532db037f93f0b)
(k 7 11 0xee4f97a7313229cd2a30a75e9de4cd2113353af4ef60887a36bd0e6ef1dd2e0d2a34ce2acb22e8aa36c32529f93b09e1a62b170eb0b4592f21a8dd6c0b31b53b05de0d31515ac14ad3ed30c15387726c56a9e520ee7d11651a24c321a4a60e4ba6a9b8094908929d16c1858692449088d48a2e2b03))
(br 127
(k 7 12 0x1deb710757a8c48b0c8385b8ec7d44922bb077a46364b486a7b0f41d1b91895a2cf931cef6193f21a714961653c95d1ced4a6069b10b5e88b9089b28e1a47c48c6d2b7cb2c9693b42e4221b6f06a9cd0c225772d0993a97649448c76a1ca52d44db4aa48443aeca73dc9484d28c2d22b3)
(br 97
(k 7 12 0x770ee9728c7c98e459dead27e978b13e5de1467715180b1cef8f91740c45a7f0d117292464b95b133012f90177b1e9e9b0860eb171632b4581f63691c7c9cbec60cad8e133237791522a99c5c48c6df283a3c9192b48dda18195c5caca9f0341d2645d2f48deeb3)
(k 7 11 0x3bc2253a8b0334e9f68f2562f2752261625c932262a21a9794acc7d90b28d1e154871ec6f216154f63ca4d663ec168f969a3c46df22f54628d0346d16a741c54e2a3bda68d8bd2a62c53e73858694550b29c5b89d3d92983dc44b60eef81a6c1e6025bc2648221c8d2a92381448890828f53ace76af)))))
(br 66
(br 92
(br 146
(k 7 10 0x1212f481c043f93a5e91713253e0258b1cbd2fc8c7d901408d346c91a2e8da429b63b3c4cee25a56267a06f923a26c7a31c31a8d6212280abd263ec35abc91a16d36781debf0f42c1e95187a429947576b3)
(br 154
(k 7 11 0x1072ecc71270307cac4af5d88dbbda6659071f283985473317a3bcb35d92329e9fc04cf63867c6d0142d5efb05748e0e4fcf98d8cb8fa3ac310248c972cc519fe0223c83a8c9718e51acca7b4ccb588beab3071290155eb34987d89ca1b1c9731ed34ed9f17)
(br 162
(k 6 12 0x4cc67c050f48c4c88eb3df687a4626d86c721e94c0d0b25623a998592b87acc4c93f7b99e4b93abd18187a3af9)
(k 7 12 0xb309ed662f2d17d8bce44ca022ce168b987210bd3096919e18617214e8fb26669bbd174fcb3809f31d09999e30d767dc8e0e4cc99be6368593b19e91bbc26636c719e85acc205f6132a330af65256499d84a13e417a614c9f7018e8cb23a91a169da644ad075d9964dd1f51ccc26d073bd768fb0c41d3fa7a76fb13b5dace4365))))
(br 87
(br 89
(k 7 12 0x9b24cf71ac2664f0b2ec93894c9df6a19fe24e278590b224678d75f9d95524c89406565513219440a8576285013592612550932bb1f69333c5d9322f64a76c2c5b4528a4d69e978939b9639d9a624c49c0449a82f72ee5657476d848bd053f28a47c048b8bd1cbc52185c74858fb268871a6631ed76204619952654cada64096811ebb4c3358653ed1291)
(br 125
(k 6 11 0xef22f35146c72f450a3699922a293609d4585cfc2ab174091d5e93f07145475425b64247450d444e86b00c84b11487127d231514531d1b48536cf)
(br 97
(k 5 10 0x56d2618d17455632b50cbb40c2c50253cbb7cc1c41e665d88cac656ef)
(br 129
(k 6 8 0x14494bc48122a2373f77a0ea113a8589d22e2ad70bb4ae8a22d1b9fa0ebf2164a501495151387d9593f3e5152668a9b)
(k 7 12 0x92916bf0cf92b5d0722a07e8b47a0e8b9ae67cdc3e5421f2ef2fc13c1e362029f20e41e7693a3aa2bbc29be41aaf656bb1366b90711e9323651a6e47a2e2e099399269b28d3e2fd0723c9a95b92a7ea2a569b2ed7b0b2564d88db5c419372b4f88ba9e9b6391e1c49d9371746d077c89fcec29a4a4ccac4bc5c9d8eda2a529ec6c80c1dded3)))))
(br 97
(k 7 12 0x1032064a5de7891e26d2b28226d02ed3dd8e31d46ad09b7692b4994278acc1dd420a11dd96f940d07519454b9660ee7da8496a368f3bc7d94595acd8eb103bc0c2f8eef93bc4bc5f47e4647df24ad1f8ab1d42bb)
(br 107
(k 5 9 0x9f40c3d89d45afc8e90356bc42262e77a06adb4d0b02aa3ad380877cdc69a8dda53e164999eb3)
(br 127
(k 7 12 0x9b10b48646a312381b1c588ed11f7caf546cb1461aca37683989192a8e1642cc77bacc4ad3631cbdad92109fa7a6c56e3295a4abf0ed4fb2d1f9193b2568ea6c4d9424fa82cb7c91d1423ed960e50481db491a5620c998ca174512b39c747695192a4566bb)
(k 7 12 0x9f33c92962cb25a19e9f8da067caec8a9e2328a38b93f42cbb7da4ab31ee1614fc6d295d87bca4969ee9fa8cf122e92932d359901454f10f642d1b494fb5e95aa307b9d8818b8a24993e67b4c9298e7da5624aed405a6b31a64589aa84992f4f9a28772f4cf4e8b19272b12b4c93a92c8d8e27d2b2f45ec94998daed371d))))))
(br 58
(br 97
(k 7 11 0xbf3bca29b481a36c12cc4d85dbe4ef508c141d1546d4e41d66910a38684db4ca3348fa2858230493c558e55566304125a6a728cbf1eeb348a341b68a26cef3c923455168388b0a791c349194e83c0c53be54645c47946b13b48194f91c0456d1f28e8a23e9e45c558e3fd1f464c088f7cc54812464069f351f628e3e77d1582ad)
(br 107
(k 7 12 0x5ba745b853d4f034588b9f2a76584bdb49159b0487a2e13a8a94e9fa2e364ec35c9452d8244a0e9accc8391b0146c4de9e86a529ac5606a31162069d2856e4948122c45add4e12e9abbc53c35152055a29ca9a1eed42d66d3)
(br 127
(k 7 11 0x2757e1dac74dc0c4dd075e88b5f82798ebf8d8859224d9dabf81a8c4e94953925236f92470d5196ecb15a7695515a76a4b6d2a8c1256ed196f71da60c2e8a55481c9442ced51a3522b31361553228476a6c8b25d3318348c7644a9d7a20ca710625c5f1be5a33a6c53834b051651a0ebf4e9071372d06d5fa752228460881539363060e65a74fabb)
(k 5 8 0x1531469d21ab723c494715187728cad949149de8b4eafc5d83b97ec12aab18bb2c39982b3))))
(br 138
(br 78
(k 7 11 0x13e58a3c8b87dc5d294851646df2bf0fb639f228e2e25253c844857f1714ef948c749b8d3838f94797625f0342d7e29e204df250a340e77174d8632664363685a041a90d9dc0d4e4742ec0c6bd4681b1c9f7dabc6049f8b90d05a9385917659254a44ec509755e5691665c5c87698934945682ca8e764da9c4da2c83a6ea793656c5e06d7)
(br 70
(br 142
(k 7 13 0x12b15e65554958af9b9e25694f142538fb44936af3043c982ad40c5cac856b4cfb32e6e4d835d83498da7c679a6f913624cf7958a31ee9127695a1632abe6e4fd35565e2b31424d8a17d8c12932b47d86c7)
(br 72
(k 6 9 0x9722ea346c116a35f9062fc8b6588cb3c9359c9c26d0225d66c3049acc58946a7051c5e769b408a109b81966d72b8a120c9b19eb330ccaaf)
(br 172
(k 7 11 0x204b30b336a8c4f91b4eda665bc4789178d8f15995ac11464ede29b1931a65198d0217c9b2fd1659891acc8da3c8326d8ec32365a52931d1b0435107de054eb13693b3ecb3236459664115a696093613b40a9cc71024ede29cacc9291253a6caaaf)
(k 7 10 0xfb15a4790d21b0322cc7a7b0c69a02a89e260b5c5c43f5b9824d8508a353c8467ce463d44f123d5f3b23e978a322cfb32e4e34c9b1421f6891a8ca4dabe765252951d550579e32ba4a6f2715a6088326eb319e205129b21aa757cecab81))))
(k 7 13 0xa313e40b4c3093234b1c819667892914e4593f1b519da1951b23cf14344d6b21b63a76a05a6d718213563a1a8b9f289194aa404f151cf93c8c0c7421c04da0ca0a5f6c112b13747a2ada790a7194826d14260c7502af1f2474da23c1aa2ed31f2a32b65b9f250abd024d56d15e7895460a031d4586b20c285f623e561fe3e8107b30a658ec3)))
(br 146
(br 78
(br 124
(k 6 9 0x52c892fc5be364ee2ed31fe8fa665151d2e51f49c43afe36bb27635e42504b946c19e9e9b515db03)
(k 7 12 0xaf45c93af4a0b1c4a5418189b6997a7d831e36a3136d32dc76821abcb994a67033dcfc7898e40ca2af4bf435763ecd332c4c90643aec7885c48a7731e1a5e9ed724fc9cbbd418ec8c95a2e76a4245e3a25251afc28d7a90b2c6596f538875faecc77f88dc5c41bbd2b16e4654f030d21cd96bd6bb045e90d081399e33b4d8cb2764fbc5510ab215c856636a342dae1de5f8c6bb1225fa8e4e46e3acf))
(br 94
(k 6 10 0x730ed5c912fb10240450bfc8716629f232cccab930a8c264870b3a8941282809963a9b30aec2ce02408811f6893cabca28bb0d5424488d1163a33ca76b8a3176a75155ec1)
(br 70
(br 96
(k 6 11 0x284b31422cd62c317e5088dc5d0351966d72e20d45a5267dca88da8c518bf2cce64fabcc3ac8cf196b13b5232714251966ff0ed07ea38b8af638ee3e447996454f91722493405671d)
(k 7 12 0x1ec893e4cf19eaca3ab30a7618ed0cb592031d599622c43fa7e679dc3fbe48b917272551e6529ea1680acd72d3166808b37f88eacdae439861ec9492767accf92c4c348a8c7d8d31e25ca3a639227b9f8ed2670309158c6df28587dbb48ba4e81a4c7da06a7092284aa24d2293c2d6626c4d966d30810f5360e62f59c2c9f96690bed9eaf))
(k 6 8 0x30cb1162c70d39f8fb679f254ca7be606af172244a126646bb061ac52646caf3fc94aed4e1fc1cd86578d542c1))))
(br 154
(br 86
(k 7 11 0x11d0c29b202c30a18e97222f2361b4c61972202c335cda26f1d26c4dae4c2a32b23b436c067e599ee67abc858af30eb2c1136235861849b22e45b0cb9698409868e906611a6b95188e99e80a043fa026d5784fb4c8da8cb340c24e1681abc4588f22cfa40b0d8245060912d36b87f25286a8c8db05862026546c8908993c3443912a1579010ed81abc8090e519363fb0d8e28c34d2e3e91b0112e3eac57255)
(br 94
(k 6 9 0x3c4af136a32422bde2a70af29cb94b8872e54625ca329cbb1daaf4da048e87f5c98e5da84309664f85dd154244831d02a35c82d6b88db3c599da8123a892ed5e65)
(br 70
(br 92
(k 6 10 0x26c3cb3cb111749a023f99e21a09e7922a465353b4c4087b29f076989b41df67c84da9c934050b3b6061f685c5c8ebb49490b40c8aa759abc49869a16532f99ea89f26399697)
(br 142
(k 6 12 0x57c0457c6c35d661cc7d9668929d393c55e63cec6391b56d33404f125d5e4058620444915822249b98eed0f11ac04f759c5c26d7e26d5e244af5998ecf)
(br 97
(k 6 9 0x3041a5820b55e20e7d588af598910634b946579554f4f17e5089359c9c46d0d2a863c6cc61df0747c579470d948bf136b12bc4d95eb30820930d46cf12aa9e2f59)
(k 7 11 0x2c424ccabf1ee58acc5fa3625717858a17d817e2f595999e1943ec8b2aa842a83c8bd0b448713ed1b67a6c8b89167acc435028d8812530d4851b22a9e76af23612946e2e81a8d8227703434655131b4ac499824a6064bc2ccf578af1824121628c8265049ca62e67a4566d7))))
(k 6 9 0x29c399860c69f5d8fb1f7074dd5e91033aed3e41d0b40d5eb90b9368c32e5224d840a1caf49c48ae4c72aac48188b5d945609a6a1))))
(br 162
(br 42
(br 94
(k 6 10 0x464458873c8ff408e23c4af4cd94328bb43840acc60ab55e8f8cf25d722645dbec194dca43896d2bd294095a60bb45b976658a18e95e08281284fb50536185729d)
(k 7 12 0x9fabca73e4c12c44ba4622c78a5c36abcc17786d15e992ca79598cf26c9721c311064590ef748cb1638451422bc9733cb3808c330d961aad087ca572579023b4fb33d362666323691b4ccb3ec94b048e8b98db3dde4dcfb53c5455e5fcfe061029707b57d052333e1a4646993b5da842ee7643a6ccf2e5f29d))
(k 7 13 0x19e60aecc71deaf0fe31dda2bced1367f1326120236a8e7e26d66498b92bd9e31cb327d82ad04399659bdccf518408b3c2ca55e6088f95f297688b14f7fa844590e57906995daf4938af2e60618463c9c57c0cda1b4769842ecda911163fc9b30af64647551678d323a77aecbf7c8ef0ef94bfd829d))
(br 78
(k 7 10 0x1272829ebc539304788bb939710d321434bd6b855107337fe040ef379b63286a9242c5fbfe42910ed8b8fb1372333d7d90a36b913f3c4ac9e385368ed41ccfa4ac2a090b4cd2315e5da16cf908fb14721284613c4cb0894daed7b1d)
(k 7 13 0x93c2ced30c46c04f12ecc115d236ed7f89b2255e608af166ed405213e4c10a36bb3d1a41c57c650d56e04217179c8a319e8d90ae42055a2f4b0bb58e2e47f1fe80a34ad08156bb54624244c2c46c04ed41d5e46c44bfcaf5dc744082d242cf268f92bb1d1471976a1a91))))))))))
(br 128
(br 82
(br 99
(br 95
(k 7 13 0x8745c1ed2691cac8489923b1749e56b3051a2523435254c9095e84994c054d6a38bc2c86a6a21c43d04de29e6b8b8a324ebb26d330324a8b89308a24e9f255c92f42cbb84bcc438b32db414c92347e122b4859aca147c44a6ab392bac8e8c8c7d239a857acd2340cf39596b2ce399e67b28aa34567e5047b1cc448333aa8d031fe4efb)
(br 89
(br 149
(k 6 9 0xa0a1c9aa82b123e30d41978de92a42eb15a1e449bde2e4bd214cc749fa962151e1171d4950d47e5e5791d2bc931adef45)
(k 7 11 0x4d479cbc1a90b96a6e5c64a3ee3e52c26edb0397d144c8357da6a92a7ea08890a66b2b4f78bc7490887504ee5ecbb3ee325055347d363dd5b091573e847919a488f21eae39232439ec91a17411a8c1c2e3e60c37c2c3dc7c5733d5b272429fa4e59c79c64771127ba123cab65e25e394d63eeb))
(br 77
(k 6 11 0xfb40d174544d572918b94d5253ed1d434f34b24612f4310aa147d7245cc350d230b939cfdf72117211db4ae60660d171ad868499e2f509246ad75cbc48cea6783f206bd26572a3)
(k 7 11 0x3ac35946145861ecc326493959dc4c85f79986ef1454d57614d46fb25e3cd0b499467d97a3d92575a3c61861499764384589961cac93bcc8748d0977823dd673216a9a468b3ccc37da8423c2991e7b758af1acfb15e779f635a2de61e42fac4608c28f47cf7618a5c2d430ef1f10ba2a9692a3e9f8298d51f93bed46ad))))
(br 134
(br 81
(br 157
(k 6 8 0x45c819f6af0cf26e061dcaf7db5cbb17a458bd478569b4834f887d6ceecb0e24555a1bcaf3598747c44cfcc220c871bcaf10f15504aab3)
(k 7 12 0x3ee061c5664bc7d9ed73450d64b4ee54996478cb45a3ec32f48b93f7d92545de652ca5cb53f18ba5a7f3515a5fd064709296979252cf174dde652d37819968fb5cb588b9a8b32fe461d4ad05eb33d91748d032ed0b22cad99e45b2cca1044591ecb2e492afd7b27))
(br 93
(k 7 11 0x56545495494b45c94e59cec1fdde599162f48722cc2195521ac59972871fc8b36a649d89d954f74249f53969424f7508af24f2f4242bbdcb1599c447c4cbbd7240d1f4eca7c8c9dcad4e3bc6b154af3dd0959895a64f34257e7b09d8b857848b12fc879389d21e7319e830c2879da46cb)
(br 87
(k 7 12 0x49c1cd279192723c8b4bd0649952fb13b3ee5eac9626b97f032563edde51552276a73ec53cacd745bcc7d8bf7787b54916c30e20d671369521f49d9c493a06ad3c87905e991ec9790e5642a71504aab3)
(k 7 11 0xbd29c7d9e6bf14e4ad8642cc322d3af1043a429b8199e0aa154f2359cc2abdc8b598b13dd8643cf70ee7ba5c918654f64e95a2d96b51864bc90b0dae264873dc8f0e67b9c5661667921227c8f93ac4938d29dbdd96187273dd7ea9))))
(br 92
(br 94
(k 5 8 0x3c4908cb109418febf2653aeb27692a122a8370b226d0647afd3a1bc3bafcc259c929acfea3)
(br 89
(k 7 10 0x565114b4308cf42dc4338679e9ee969b49d9250733b359de45e7b2122e45cce3da13352462069fc941ae7b712c9591cc8e90ebb0ab2727a95bde420fa672152b3ac7b9aad41dc723d8f24f9250ab73448de4380ea266aa3)
(k 7 15 0x196174b2b50f6498e63e8c34cc35a3f3b43cee1ec969fcdabb09dc85762fc929452d70a5913b5d9863d81f4ce4290ebba18976b9432125e43cbf2ca8c428873d86b1ed47353b8f33ac9d859a887b9aa8abb1f630986a336c0c84875afc95b2d3a24d6a13a7d24c8724e99933819f640cfb91a3e48d0314c938b99c0ad0e7b5d865cd42d4fb1fc84659f6870d66b909185276586d4d53f7dc5d469f)))
(br 120
(k 7 12 0x43e067d47c0995d9ae3a25c8787d819b586a70da53d1623abd57ab44fa4a3bc8ec0c4daf49097aeb3584fbacf32ee3ebf2b64544553f8ba2de626645cd5d6778a32fc266a3a7c750f2e32522e2fe66a1a772181b5c8a8518d4a8c966a2d58517db3c964245c87112af2a4c32d41bc672bcd6a32a325388710daa35695922eb10ef5d8f24585157c84fab3)
(br 78
(br 95
(k 7 12 0x1351962eca32aa7c798fb4daf4ef1f6184f3264289824c9b6061960fd471708d39906874f851c0c8f13665967759cd7a0628323d526510e48c735d81d5188b9e64ca0c9b23d522a42aa8c9b10e4d94642506eb5e8851f6af7786f09f99bad2747517264fb30c759f6339864cd160659)
(br 101
(k 7 11 0xe68f0ee2a93641a1e59224a99e6919860a33de2e2b4793b87a2c7b87d4b87935e3e25d45878f747aa43b90e106c12ecca514fa448f224e830d2770c28951a7c2c516398d6242775d90e21c439652eef)
(k 7 13 0x13b206c31e61649d88310639cecb23eb0421cd60d5123e9ec3697a995d8c10b3036191ea70485069f7585e95e837d8b52bde614e26e968709f41926458b54dc86062c28b2df036188921e47a2c3ed0644a7d46d7)))
(br 71
(k 7 12 0x6d0d7519ac65a5c99865ccd2b28b0c0da39bac43cad17608d72fd170cacb51a7c5182ca8c9dabe6e10a60cc2a356986b321e3990e1cc65ccd0f5a8564da8710ab15792eef1514dd0a4bc0f596f725d6a52443b2d82858fe4d8cb03f25cb275059659ac3a8f33eca2ad1f6711fd46bd28e779171168ba8c3ea568bac46124d963dc7bcdc58a1eef5997ea9)
(br 57
(k 7 11 0x8745815506fb50abc928a375afc2c99e40d6a3ed0b33d464ac8cc0c7d22e48e327d9210eb3b819523557837cbcbf75acca994e1bd961dca1276a7818bb29c9b1335dafca34f93d06d7dafc579864cd2765b047da5633ca19792f4ad335faedde146588c38ba5677b2c5d8329d4cf7dafd521e495a5e6b05ef72fc8e8ef93a6a8789ddcc229565685aec358551acb2a31625cd764399e85aa56745)
(k 6 8 0x3cd7ea92d4a71032a4eb6ba2c117277d9d654435c85592fe06af08357854c7c6b27d275f867a2c8ba7c5faa5aea3))))))))
(br 92
(br 90
(br 64
(br 81
(k 6 11 0xac4493b3b9545d15a2c84318cee7b0aa156422bd0725d3d8b8496da5581a1a9aa9c448771eeb33090a35b4c499121fd3e3ecd73ae0665)
(k 7 12 0xc734ccf3acf70d64786121da61ac2ea1d767592f11ef721cbb08a6b598f69915a579a633cb31fdee4a47d184429950e1ec6b23cf2930f64846b3dd6633d03498fe40c4c8ce6b14cf75da7ca58ad166f7308553d89f3cce63f976a710a18446063908fb2b1ec79a9cba19659a3b2b7ba6a97))
(br 89
(k 7 12 0x15423c822c974c281ac9a871ec5530823e4143c84592ea642e90e0e52e1ed464d9262b6992bc8fa6c4be772b474d68511a9aa422c8ba2349f24c288ba874b9f47b93d3dca31888728e1a1843081d33a1ca31566a21c7b0de672767d1a64da3a518f6610734c8f65590a2444842a25364f99e1874b2155d15f27499033cca323d4e79)
(k 7 11 0x1072424b46a8d0f29326432e46679265d95e484874b98c49d96224cf41d1d6986b5d8c334ca70d67b35c5da8e0619ed330cbb32c9913a47cd33588f985467b869dc7d9762ed321ad263bc779ad2e434a5b4cfb132c325d0b0d67bbad1e34c319ec990654e8f218d124ba7e873ad36c70f640d2640c81a741f646671f64da0e995d849a06793ddd61ac4e9d6d723d469f)))
(br 66
(br 94
(k 7 12 0x212eb12340d5e595d66b19e4b93a2dc4958e9b2ccaf35c846389b2134b6995e870fb4d9e21ac1864a4c9f69d758359f69b246aabad5ebf1a67dbdc554b21d6298774c9648f3f8972cc99909b2adc4fcf7ad87b3b0b2425d617e273dc94d632c75afcbc87f2fe46659654317efb17f1f2cc659f659bdcc2a3)
(br 89
(k 7 13 0xd6bb17637a8c4991235abc28c22c66aa11daec6477a2877112979ef65948870b2a3928f30baa33ae7a2e35529625e7e9e8979dd94af909614f4af109519ee6a391170aaa125c9321c9963847c87514b5762b66b57893a647da2f457bcac47d23ae92b47d3f43e4a4d61210e9926e95c5c6794644c947ad3)
(br 99
(k 7 12 0x103256d33cc4d8a14391f51a16758eb7b86d1ed7e17481a3e5da176590a6434e3e4fd455f91e4d491994d34dc5c11dadcd5121365da3e5f91f4f918ad26d9e908832652b23c4cafcd375c94a1aa242e422849fcac7b948eb9289b28e3a52cbf176f728e8a4847b21c3d912a32c66afb)
(k 7 11 0x26ca312f2b1964d99e839aed323c20cda34c58aec3da8cee358870f630a8dae2dc30942814d89fa8c5185726d5e817d92b146995fc0c275960f2f31235fbecb15788eb3c971ecaf28458c1d7622e9729e4255e56cf48386b4b94229ac49b265a6ef))))
(br 146
(br 78
(k 7 12 0x35d46fb246cb1351ed4690c0cba97e47e0ebb06b3d8839d932eb06bc28538b385818accd50d1ecb117427dd7212a895bac789770d1235d9d63c8d703229dc53e6a1ec7d8d3449867e1a63ddbca7c0c438f6bb9192f484bf265d6c71467589fabc32bacd3b78c726ca31361954615cbf759a76f308f30a38fbae4e1ec164ca166e63f15e4bcf675a426b1fe06bd)
(k 7 9 0x19927b712046118e7907b5190d11257a7caa22875a7c9923c408892aa8d8ead2423c879868a759840d0223d66792c55e2c4659dc9a8bf24a7c7b132b35da342355e284fe13e3f942c7035a647f32a8cc2bd))
(br 154
(br 78
(br 50
(k 7 9 0x186758c49f41c46844d850e1ad3e4999c49d7a2fd274f89f43986cb15e7d9865387731c5da7c7da5e9fc0cd63eccb34cbb1de91b0d0e7b0c210e15368cb2768321d7a53c41c8d8e4492740c3fc8ceb41d3ea3)
(k 7 10 0xad26c7717a569ac7592333878af596bf29c8fa4653c89909ec20c9f224f66997aa31a625dde3ac91d5d3e20c638c2819ac3ad06bf568973ac25e56c714b3cb4d1e1d68f20cce20c8f34cc329c9b1a6579234f897639d627c90c8d3f819acf645))
(k 7 11 0x1143c9629f24c87284a723c1a8fe4254e28d42142c72bc40a8ccabd022a6ca73c8126353acf2451621e4f655578b114e1ed5e75966791964ac539ecf230d62554b8671b4338aa6b20648d42bf0ce4921d768d0893c875a7c30a6d8e0fb031e55e27c4d9e44eca744955460926b1d607da59e5a6579961a679519552ead))
(br 162
(k 7 11 0x4db1c819f6af2ec79846a0c9326cbf579036991d15a7b51cfc9790b4660695bac588b3b889b18e9924c2296586a5ca35684bdc431cfe14506819323e9b48f8b4cfcbb0d4e85f8d340c5c33d7612eb169bbceb27e52d2e6797e8cc0c52d2f4b95e3dd76b327e52cf22cd699799e5fc351a55)
(k 6 10 0x2bcc70da2edde81a34b88639df231db3f40cda75a749d93b93885a06bf2669fa8cd38eaf41cd5e17e6d5d89910e44abca35e9173cc5ec2c40e9e31e3a84a2f2317a27d6bacbad3b21))))))
(br 107
(br 90
(br 81
(k 7 11 0x19486acc7727c52c43c5d0245887a4329818f30759fc0cfb8693f6d11747936598ee1cc8aa1e2723c8745d124343c91a44a2c2b9e239acc538a74492e196a76788f2762a75a0483590cb40825cb2811cccf5993e0fe38ca48123c4099e65548fb25e1b09069c7d66908b332cfb26c894ce2e0fe9b2521fd02891de071d)
(br 67
(k 7 10 0x44d2c59c84598a0c352da58812068925e436d0a7328eb4d9151975f44835996a7112b327681a2a59a6c5990245a5c8359266799967d8b347dd623e714bc24458d32cccb538ef1d6b322d3634ceb4f8b3166eb5488b1e70d2052e7d)
(k 7 12 0x27eeb13ac311f75acca71092a47d27d161e27d29d2e102a74e93241cb34fc9fa5d3721045858b34fe2e7d8893bc9f999d63cc8ba7e83a2ad33ec8386f449324bcce4213d4bbcc39bacc39788b26c9f25caf41e066b1863bd3a116b730d523bc579ec7d9a6196068aa2d4e23cd34f93d0a6a72049f1dc3da25664fd0d22d1527c7b0e6b32a4eb2da94a3a1ed0790c0d3679)))
(br 78
(br 138
(k 6 11 0x41cf334ca3136435a651cfc998bd7d8f179a2cb7865cce3e4cc8ea8df683a7c2054626ca322de6658af2f5a6266a928d87172962fceb3ecc399a7e9294f32b419d851c961a2249ae066f03)
(br 154
(k 6 8 0x27d034fc508837594ebd186a90eb908bd4fc43c0d4e3ad033ed5e6b14e1871740d8283a8c9f8a979832b05078190310939aa483a7ca375986bf)
(k 7 11 0x484909550928c2bcd67d1599e8bd2df2f28e328f8eb2069fafca38ea1a3032f0ba1057a5bd645f97a9fa0f1d5c64265032c84a95b875d057e17f1d12134a3a895ea142c90241c8ea048752e065f83d95eeb41c52ce61df3b81b06424a61a206c1242d33cc5095e4f92113e6b51d535fbad7b25)))
(br 66
(k 7 10 0x2bca33ac84a6a90a4a34ceb47d4c21d664fcb327e1ce6aeb45503548ef485031ac81afd5e1a7172cd0319e84aa54737081a8d5e495665442fe071d5053d1d64b946acc853228cadafc2c8ca691f552f1)
(br 94
(k 6 10 0x103291364b850a5c9f26642d31425386b21ce6112a725e5247b047d89990abc4cafc8a96d1d6752e9033ac8ea2d095f996a9)
(k 7 13 0x1252bc598814953242c38aaaeb549d4409810a386c9d1934e7a2fe3a27b372930d252164fa0869356654ca613653a8a718254a1c50927ab8f686afc598d24a4c0c34aa0da40c5c9f1ccacc0c7588b60aa4caa39a89e8a73cacc4fa1a6792f06b1d56566a310b59a0e679d629e06af0b32b21954631ae8bf28c659ab064a224f34cd2f2a53d3ac34a3a305f69ecdc4f4d22bccb12545e76d330d03acc362a8d)))))
(br 117
(br 89
(br 90
(k 7 10 0x95abc9f2129388f24c9fa59e4a593b84a2a9388f88a1c9d9034566e93894a067ea316f938af95a7ef71815b53b0a71d4269623cb18415ea1c7924eb231c69cd52b27e2f68695ca5ef1f12b478f747d159b91d41c1cc7cb687d8ecae5249484a2aad4ad112fe3bc7d8f2f)
(br 66
(k 7 11 0x7b976bf1ad0b1772f1355da7c92a5234d1526e8a8b6b24fd2f47e124fc95d945794637cde3a17ca0cbc95c7c9dabe4ca7c359357babe8a8124292a8a49e1628cbf8e8a2a7eed4963ef11f617e16af87dbdd5e2073749d2b5f8ed1ee5fa64931112e9ee878f9294aced3dc8cd065ec70b13deba1ee6124c890fab19a8b10f2933de568f)
(br 58
(k 6 9 0x2836545447d8e94954339294b91625d5e3058e27ef7175527d17a4950242c1fcbce64798f0907d95a1640caea3c368f73e9cd1a28d2f2bc54b1c30a3cbf10247bdd5b45)
(k 7 14 0x4c95454d332515d3e8b23dc354091f28c4451d49eae95a3e979166a27c5dafcaf0e63c879518d43065e3c93e579465f9564a303534dc81a5745277254f62a8d1ee47d025049ab1caa081359164a30c408fc8d18eac86b4ed2fa289422499639562aad23e8e9378488147c7bcde2a27e2648b292064abd))))
(br 95
(br 94
(k 7 12 0x81bec8eaa47d830a3e654d8e6a3146116a32bc35c25253291d0dea3399133723a42cd68fbc4215525691d40d0b47d3e22c6942542c714620c929942226b330be993b491c24b20c69b22c731363b916a37d85063b551758ec95420d2207338e99490a1419d3e3b50951cd443841398849950a243594753f55e072528e28e5e8f955c0a3a7dc54d69d)
(br 99
(k 6 10 0x991f623d522a4579651f4c9410e7452471d50a1421936318b3aee061551f1ad062bde67d91e9d092a3e4610e9d10e8f1d4994192323d16ad)
(br 84
(k 7 11 0x234ad23c5151a0b441106619153b1511e33c95d153d4d495ca51a1bc8fa0c8b23cfb186994e994117819a8fb13a990ed9bb3d298e91d0734ea2ced47c990734e95efba29415849acdd454a51f23e1285155938352870240c30e06859649fa5697beced1369fc7e8a75)
(k 7 11 0x51cdc24f333ee2a9d4a41951a2b2af515322bd363c55a474429cd421b54531220c8b2a987551675182aa6495b0cda07ea355d166b10e224da5554545a4aa1146448fe2ecee1fd3345bed3b0310e5189a9cd1a5150a107732befb0caa3c848a8d28e91da2cac7da568f92322a63b89075cd33afcd53a9f))))
(br 101
(k 7 11 0x15f88a128ea0e8f8a98fa7f22c7733e4257ca5c7d213de56a910a51d3b4e8a1c8c8ec9d072b22b4e31f9a878ac4a09168757d3b4752595a7c518a1af9276791d41c919acf14f9491f65aa4b611357696af108726cc7294263ebd)
(br 86
(br 99
(k 7 11 0x264979ee0d72f3de568326e21e4685a6c5664648de6858a5a5e58c8c61c9d0ba191528b2f2baf795a3c939274384f91f415893723b2b7bbec52d0e33c91a1c6ba195152c479ef432be6b3d89b23cf76992326ab12932f418a12a4368f297a3d871f)
(k 7 11 0x26b232d4cf08db2857cd6465a935479e43b90661bdca31364184ebed1f9a863246af2aed395a7c438fb5b94650c4dcd7671e29ba8a7dcbd5e4f91967c0c518425a6a324aaf10e48cfb519ee819b857c55e2bd))
(k 6 10 0x1030c128ccab710a3990348652bb26e484a2c0d02af27e2ee5e58915909152dd529d12f928815baf48f16e1f51d4292323b418a88fa56f7a2a4ac7)))))
(br 97
(br 90
(k 7 13 0x2c663a0697a9723079639de3bd1613a8728c3ba2c438a91dcf62fa6c638fb3c9468f0518ba066b9183c91759081639f71d1d62a0d6812a60ead24e28c7b91f23e2e9740927147234cc9194786c3d16838733c43fc8d07778ad8fa20a5d0747552cb057438c7136972b647e429ec9cea49c81184638ee49d1e79498c709b8ec0cd615e3ba6497a4c91a5deeb3)
(br 86
(br 138
(k 6 12 0x1466d1428113a3c4f73ed0223c8b11f7b36c5c3aa3e0caa113b1fa2aa4a295eb315243d2b4bca92bcf74f68a2a4af9393529e8b2ceb30d03abed461b5627b8d69793548e3e53cb2a974547656c7)
(k 7 15 0x50c4398e609f42bc54b04fb4f1e243463bc453c0d1d918b6abd6649c918f118d7583251164355211f0947c5c612a78274c27bacca457952639363f91e5188d026b3170192b66d2ce4e29e065bca354a1e464cc51aa503838a72ccef47c5490e651528191635a748f91695b1c3c91695a3d833510e3c962358794d5524346b3dd5e11ec722ca3002d3d8e6594653d172708a8ebc43f9160c50e4eaa58345))
(br 78
(br 95
(k 5 7 0x1031461b4f7459de0bf5554c8c5164e579ee147173dd1653c8b26cfb4ae0715)
(k 7 11 0x6716f2324a22c87609254d60e31c5dcd4b6a3aa2a7b1512647b05f6a12564adde304a391a0e2568f8a92e1f41e61e970ea8a9ee329fd52cb133318a7c562e1e4f79a8b492f8ad16562844d86b95c34579463589932cbe3fc5d022bca5bec57cad0f06541d321b5820d6651f4f64d8209b5474f819354bd2b29e1f576a28fe87b04ac925a5c8ddea7))
(k 7 15 0x4a4af28c53a8a84aa4a28af9494f41d2358829cb3439d5527d0cb20675b491715e4787d424a9b29d4ac88b40cf7250f11a88f3c4a34262e29c778db0d23c772a50e1f4bf14b2054f5926e53359185dbbc53c0cbf32c5daa55523d2b838a30baef0f154a42cb6086d152cb1528191726c97869a7cae1aa714240ca986afc4354e8f8a90f097788e67bb0426843a8b0d3aa2aa91e23a926435ee39abd668d))))
(br 87
(br 89
(br 162
(k 7 13 0x2a4bf399d44b97e154bf418779473d464bb42d2b0e6bf1a9271332b4bdee8d27a388bf594733a84fa1d766789793273358fa49d430e61e4ab2b1adee8507928c9f6788521a874984524e95a5f7b10b3c90e5fc34ea3c4abc5c0c65eb3c0cd62ba15e2f2b18e42bedeead)
(br 132
(k 6 9 0x10d2f43590d3b4ad1ae6a4513d86886cf491ab64e204c75555211b2317afb42ce6750d61a83e9acf74b93b0f23593ad40de732b62f67e97db6521d4679263542e6e85)
(br 142
(k 7 11 0x51a34bd0da234f12a839cdcf13b4bd08aad1acd422cfb9b8adafcf795a5e81c543c83998e6b978730e66b225464dc4ca24733ed235f91e247517ba14264aa07cfa2064acd729978857b929155464dd2f11e91bdc4ae6e78c846ab5)
(br 157
(k 7 12 0x17b2912b78a1ab510d979499090712b5250d94cbc40e522261b21b6954938898a8155e3154957a11478c54435124d95a78976554689bcf4ad24210e35c092e8926caf89b90646859ad6a33c389122d1ad0b590de6783b3c4bb4346343881cbc56cf485484d67d)
(k 6 10 0x4696b4926e97d5444889418459f7354951a2257a24ca09414545ba9428fb206225f6858d56b592b6859162b83b0ae8b1eccf10cbb4395b292fb4adee7d)))))
(br 95
(k 7 13 0x50d1460a0f3313b234340b2a393845a8d8231c45a4e7e8692b31c5da2e4683c2c5d90a13a77964c2c368af31558597627495cfcc1455238e879cac9797715a2c0c8b9336084664e3ad053d45c474998d63aa2cc7b0d3e46978868a62a274b0a14930ea1ed27279f8930a914c542a463952299f9ec2a55a45cef46b068afb)
(br 83
(br 162
(k 6 8 0x8d07956cac4b89acae2a811f6569e625c85b3c799f71540c5cb4982ef02cbee7a5ec32cf4f258aa4958cfbd86d3588d43962234cf28ebd9b54703)
(br 132
(k 5 9 0x14327e9328c9190ba1bccd33bc458549ce7efb41c41ccabb)
(k 7 12 0x1291e32f25ebb16a455ee97bed0b34c2a2bd859167da2aa322a90a4669859703154d47d102328fb2181856c0c7320e00cd45760610e495ec941f4fb8192e1f402b5948731ee8328cf334d1e455033bc9f9254562e1ac44bee0695d053a55c90c0c1d5462bab590a1e1e6ae5d953231620f30351a4297cfca498150521348ca8a448c534facc561b3b)))
(br 86
(k 7 13 0x13b276ef28b2b40c13a830fe95a3c3f99e9b7988b8188ac35a67921a27e16474a2a469b22e066b10d17a8f95bdc69967819234543dc0ccf4d88bc2cf34790b16781ced0983a8c4f961498a91de8b1b4930a9419e63692345489459e46b9e9339786b276531279195258e2a67a0c67a4dee516064fcbd31c45a1a9f9356397b270763f92335c0c4093a8695114c5546fb)
(k 7 10 0x13b2766b0d33c8d391cf434d03152fb9da8ab10622151283a564d93b1160ed0ef32ee422b6a8abb250a8c8d3fbdcd4476469f95b5448ea536514a140f73d4be7f451124ad45276a2e54154d71d14c55f6a1)))))
(br 132
(br 77
(br 89
(k 6 11 0xad1772508d2b5a6518bb5e98e5522e1e64611e204625d61a6127e735192f63955549d48e91d24a9fc8c9f40835b4ca339a429aa1412f0d439461e4e61f420a5cae63838a1d761764bc347331cd6b5)
(k 7 13 0xbf18f0b3cc698bf31d463ec1d4855ea8cd32aa2f66abb2c48697ab528c8c5394b43c879773b658bd26aef69c1c45c8bc2c5ea173f5191f878214f251ab5a6146bd2347d34d0f5d8d363b3c53845d7aa307751ad596798b526abd3bd7633ca2cec8391f2307558a431f6998e97))
(br 57
(br 89
(k 7 10 0x4d43b907182699166a0ab2342e4a8d11a92af45488d1db0b9e8a14de325548d83a5e751415890e5f9ee17a590a64d1c46b518a127ccf3dda61bca2c7442e7a9941d768524e2ec870fa6b3b9291a71743d2f49e7a48c1acee0eb5)
(k 7 11 0x5d60aec518c15dbec518f36787516252d9eb56993a8384eb044ec1d762d5f6a70ef6089aa750d9193f0a67b1424eaede6246a919e8d0dabd1e655646495829d31df6bf22e5ea4208f4e94f50af48b2fc4397eef60851c5c4097386c9d0f679212a6ef13a94c5e0ecb))
(br 67
(br 101
(k 6 10 0xa7284ef1de5a90a2857a570a38388fa8d9e21442a8cbb2d5661d48bad44ee3eb34ba042f5a616b27185468f0755e92349c974f53b5ac3427e4e247275190a2f5071447b5d9ee27cef2f52e9d)
(k 7 13 0xc725ca329c0f651c9d8efb12341d4ed308b116c13ed3a5481553ac122e43d3b0753aec638430574d5172326ed3ad845cbc45c9c850f622e1b2326ed341c8fa583b05ea0cea42a048f2d5079d846954869753bad5072157623c2ba2c1de5e2ba3e4bc859fa8c5ab1c5ea4e8faedf6b3))
(k 7 11 0x60a0ebb17660bec4b8fb678a7bdc7bbcd8e52c9722cef31da6ad0f63ed9e2048f0f26125da621a97305075da9c1d51d4f56a304cfa294523c23d624a5eea92469f9a8a925ca9a53077784eda44ec8ca5c1e422b42d67693a5ca59632386b2c569455894543ccf7b88f1847baa4bb2145a9524798e514b51d52e42ddc9622c509528123c979d8a92b4850cf7bad4bb31e4eb3))))
(br 62
(k 7 15 0x22d5ac72dc17542bb176cb14b639765a8e6b312e9fa9c8bb4c2a4bb7795a5a8b75988b53997630b52e9493c93f4a6436d10b5688b5996e2ed4e45da665d6440cbb77881b1cd3568f16589753d3c639a65d92f5994e5b9974516e12b2ecbccb29d760d6b510239aed662b5a73b)
(br 57
(br 162
(k 4 6 0x54bbccb19e4eafc35acca7)
(br 157
(k 4 7 0xbd51b2cd32dc3588552d2fb6acc51aaaa7)
(k 7 12 0x63a14bd2fc9fa5e5fadc659de9f8bf286067da7490a7e978a14192f3ecbf4e8ef13a51afcb709daaa9cb3c09545d8bd7d8a93ecbb494a35f851af54e6924248e5ea5a066789fa757e274538fb35af467afc7790a5392333d7f9534d3c5b92324622c957a16667d2c599f72f28e9fafd0a1dc2e8f2591c459a8c895adb45564228d96274a35f9250d644a14448d6b534d6626451a754f59)))
(br 52
(k 6 9 0x10318e5d8b72edf6a10929619aaf54654b2c2a58e509762a4cb2ed3a2067daf546bf15245d0b146fb63863a8da665ab42ed02789522ec44a8c9734d3aa7)
(br 162
(k 6 10 0x1de53aecbf146b334c5d966ed0fb5099619ea32ed7e2a454502a11c4d359a148a9426585f5f92e9d14642d8e2a4a35988f22ea36988aad)
(br 157
(k 7 13 0x129253034fc5e8a92ce2e9fa469a9f681d2c074518f50a50d6a329f7210a36996e275760fe3ba8c9f2a5960b78a91ea334d662072f5396f176679674b28721b690308559aeccb34ca129cbe2d20633cd35682757aa32a59626f1511235ad5664a494cbd21539048f99e5b8815d84ea8d9647c81cbd2153929214b516af134d6655)
(br 42
(br 167
(k 6 9 0xa5a0663cbc5b96b211763ed8ebf09d5e92e818fb40d8ea3132658a35f92332d3a42cfb34d5a5544ea3e4153d64908a34853a94a5e246fb40d8f6d)
(br 172
(k 6 8 0x10323ecb06b4e88927546bf11f1ad8e659a6ad22a4d4d3468bb15ac734c89428ad1e4895aacc4ea3e9fa862045baf48b3ec82a7)
(k 7 11 0x1a6b307713a6b5d8b363cbcaa8fb2cd8e69c847d97a4eafc105024bd4b47e520b250af53a2f4fb0cebf63a8c5a8bb789a6146bb34cca0a342afcb52b4545f645a858e112bf112cb17aaaa9ca12b53a47cfb3bc4e9467da2abf26a2250a5aacc48d46a7b1e04638fb518bd2757e4965219e81b1cabca65e52497d54fb16743286436d)))
(br 172
(br 47
(k 5 8 0xc71f6bb246ad10a6395ab332ca70791ad665694e65ad48fa42d3)
(k 7 13 0x46914518495e9949a9238aab44b976146ad2fd2f638a38185996e7e47c9fa8da68517e69a465da5e28e069d2866988f599297d89aaf5219192927606b50d6454d346816d4e69a34ca2a2a3494a5b4d5a1a6819153a2f44f96ebf18e5eab4a898eb308151b4d0a14491b2ca722a35ab4a88c73c91669acd6a2d0d61e51a26453a34ca4bd354955a61483c9515176454e9231a6ad29c5eb2c45acd6a41))
(br 182
(k 6 9 0xbb4ec941453a548f10f69d92a2a6528222e7e4ad171e33f506964ad034a4fb9792b1673f50e42850b36390315329979174a497cfe42274909672923d46b5)
(k 7 13 0xb32348bab52f40d5522a32cbd2dd3a2055a452aa3597e2b4bd0f4a94fd4618ccf3c85d2fca32464fd465f912bd4a53a6513581966a18b3a8a7e3ec9f8fb8ba5669c7c9d32d35a5987152bb1f651966c722f3f1e22f53b035f9232072f45cfb4ac51cdd3f50e428511e4958e2ec91accfb9789d133559083ba74a4c7d3f2dd46b5))))))))))))))))
(br 134
(br 82
(br 88
(br 101
(k 7 12 0x23c165161663624e4e7ba0eb50ee4787d23c8339871232837b8831dccf0ae46d9e7b9f516a9037a2cc23c87f9dc6f23c8733cb223cf726d7224c9f0c25aa3c56a1ce2a307721e2e1bc36a1dfe33c8b116871de4e2341b68a8719e7ba0c284da3fd068b9d8c88a4b9166712849f84aec4593b2cc95a2cde464ada46ff4395f15d4190e45ced3ed3)
(br 86
(k 6 9 0x1843ea1214c2fa1cf2b310b5983579a2c5988aacc59a2cc220cda5ca8c9718e4f90649437906795984fa0c93368971feb329d16d3)
(k 7 13 0x4ec5fa0c4d9067d27a9ca84890c79dacc4d9665398e29cc34bae45f82e5875f639165a936548cf3dc22de2c75982ca9ca157a3c698bb2162b166d33ed722cd36a318e57a122ec46d7625e61698f281a6dde4ec3092e81bbd4e2723ca12930c2a3030cf5f28c8c7849369cb4c778fe0a677c1c77308614e4fb36aed7226c4d86d438ee37aec15ce624c77368f2c717616c6135a8cc30f74792643aa56671)))
(br 123
(br 101
(k 7 11 0x24450c2487d0511091369174ed2b49cee3fd3b33d1647cc349c3bbfccfad89c4b9224d6225089ec564246d2ba09a484a4e1d4615464ed0dff192565f98645c8f2457a1849dd047fc4420a44c33b94323ebb33d663fc5da451130ca12b51745)
(k 7 14 0x3cc5da9d37236a324e49e168306588871112af176c7508af5f8af4ed4efb30249e224ae82176a12a51124450a33370a21d4ca5686b2bd435b34cbe10997a4efb50c49e8b0b12750a42a0cad060a1a2abcff0c28f30c895389ad14c33fc8b94e61be4979f709122516567dc640a64e61c447d84cbfe5661d04e2b30f930861092bb9e85d9398bbcd0b49c63c6cfb88909126599769906659a8e42b9))
(br 158
(br 80
(k 5 7 0xb92cc22c25538fb1fcbf36abc29c9d9cd664f8b31968b2fc99308b31a7211a632d166b2fcdabb)
(br 136
(k 6 8 0x216d32baaf28c85aa49f9235d9f685d3c539a659cc0b4d1b1e5720f2b33bca92fd5f452baa5a86698458cc9fa6616ff)
(k 7 12 0xaf09b5dbe4ca8f98fc251b14b6995e6061625f3b8a9155489f04935bbc358dab35d8bf1465697f1529cb343c0f28b568ad7787122f0b59b4c34d4e4ac96ced09599461ad9648d7ebb30d0432c3bd3d27919e61772317e53bfc3e88b4c9e70b29eb9b291b166834dcef1762ec613da9c3eb2e8252c224a928f85b2b3c5c8af539772313e292a9a0c567721)))
(br 138
(br 144
(k 6 15 0x82af159574822a41daed0ba4926b3352a4afc9da9c618af1167b28dae1d443906995f9645d8ff0614c96a3b20c6f22ca734d667d89328dae891863cd5e2ed7ea117620e4e5f9414ecb234d42cb)
(k 7 12 0x7c86b56cbc2bcbb7cafc24e921678111728e9771226728c821d9653994439ae89236579454e53532dc6b211e5199679be57e910ad34c5aa4af330dae66c47e76872765a4934b598af2929aa16652257ef10d332e767f9f64ec9ac6d2332c6ba3634d96919f74b4389f0e2fb125acacc5654b92a36d711e878e27fa6ecb518618bd69b5c3fd7628e7649ace5e4bc4d9772324651c2c92becaca4b1b32d7f41))
(br 133
(k 7 10 0x15ad72e51127e4eda693acc16759b09592b4cba087dab62278819a76f15ca8c5157224c999392728e79d152d8883ee8aaf24a52d03cabfe82bf276257275f93b49ca7a7703598af15e2ccea5e97e7b17e5994e41912996b8f333c47d4f4fcd7aca643ce76a7a7f655c8d749cc2ced9721)
(br 143
(k 7 11 0xc70d69c8f649a22d30b8a23455d8973c4598652cd2278aeeb28718e4e49ca74c0c2477c6d2d5d84e4d78129e5ebc4a2c45a72f0a146c50c24f13cd76bf0933a869acc5d926cb3084f9175d887599ae652c28948967296b530d1b8889ac6d25276d378a8c5c9598d94b95a4ea1a7e5dc9fb5de61769b29cb91ae565a73f10e4257663ace7721)
(k 7 13 0x3ecb9183a0a225d13a20f037785d9d9972127626572a30fe7da36938b4a432715f233a90979afca387927261ac87117625d0334d1b5c9af2f11b6ba8c46ecabf788d70bb819a72f45d1b07db28bf2ee5f27888d7106458f34da6420daea31254eb2c97a06116d78da4e49d09918af2e4aeacc12a9c2bd665d93654a6440e9e6ba8c4e976cb9dd9642cf)))))))
(br 90
(br 92
(br 144
(k 7 12 0x9923e7b1364ca34359592b33b46939055469763f937590f38fdf5322044507f1f51a24b382664683e5448e768db8cf4575094b8790549da7440881a9c9726e768d1f4f62344997681206619dc30893224aab34c8185122d05b7d0973b97d598cd4729)
(k 7 12 0x4a440a1c4b5f2f70a75990714f29438a7d25ee34c2361f3d1a62ec61438ad2bcf22a8a709929accad7b82d14f231ee972164b5770751ca50371097ce5358f879858791dd9e15d1e696519dc3594b2face5253c8dd25ee1a63fcee4fd9e7b110ee11a9d4fd0e27677224b3518af46cbb30cf342c51923accee7af1))
(br 107
(br 81
(k 6 11 0x112551174fcd2204b322652a71664ee0e2051b44c7c78917a093d3c490a369dd072ab68ad0f31c65e8da4b4114944a072129647e3693a1ef1acc54ad9294b527819964849ed64b0c2636cf)
(k 7 14 0x7892f3f1e31b2bc4ea2ad31f612e53a2de626566659862b253a05a73d09f966a7a584890b59a0f4bb893d42c89044cbeb3151f682889e41364bca53a0fe9b30c4bacccb8a87b2cc34d0359ca40e269a092295a3678a7b1547d4e3cd1b32d0367a1c4f9364ba2a4543bb2c5ea7ea70eab33284593a7b0b4fa3cc9b29c275a681adc33cb3aca651321))
(br 101
(k 7 13 0xf7455212c43d9667ba2a49cb13e4970534b9f2f70cb15acb0c5d9153c869a74bb29e420fa5f4542cbe55f1a7075885b4af1522af94a42aacc21e969dc1d4650cf9505eeff0b1439591553a93b4b0e2b14863e25d4317647d662052e879625757c2050e58b3c9daa7079484b71a7512f29274b133dee29c9308a9aa1e9707d9ab3c2ea75948b19ac1e7b09)
(br 89
(k 7 13 0x7921c932247d90b47bdc819377ba2a67929444914861656cac9ac908a33ac2c28d0228ce2908fa9ea9c204aa209e2585129e8facf9dabc57a5e1ac979174f798af2532b40d26c30914551f9787d47ca9c2d15909a923e759e95350c4cd043ec2d5b7bbfc58491c7cea0aa810f63dcca9194961092a79e9612eaa590e5a65f2908b4eec33d1223cee2a0bdce309)
(k 6 10 0xc44a54639a0456516949c4912364f67ea59770927a1e73d51d1f3ee127f897a46b1186655fe2ec97849333d21291c7d36ef13940a0e77a4e1a7077f894c1cef6187525283a7a67a0612ad)))))
(br 78
(br 138
(br 107
(k 6 10 0x43464ad2b20aaa32c95a146ad2fcc34117e1867da76a332cb2504fb29d132115a137c0a8e366593517e97c6d4b619214d440d652579bc47d8c3186a34593e16ea32f51291)
(k 7 12 0x1815642825154e811398b9e6a1244b1578a088bdc5214a69e93a847ba9d86fb1467d97628cfb0a350d155e297712964dc0c48532bb7f9e640c81db443a9c57a0c51a452520695a2d86bf0ea3ecca0a28b29dfe0ca415143c61e2fefe7fa2d86cb))
(br 146
(k 7 13 0x13b1a628e5228c9796151ca4f73f0fe9f891a5972206bf52e822fcb09ee1253de32321642e72788d70b165d2d0f1028fc6d0b519391af4b3c5a647c65d6d76162accee07071715fa5e20e95b0cbb15e5ca56f35882e636a32e2bb8fbe440d1b5f8b0946592e2ad1f502177092e24786ab9588b2cbd0b1ae65cec2779f2a93ba3ae642cf)
(br 154
(br 101
(k 5 8 0xcf13683a471729d41146939eec321e4f52e1fe46104abac59f09)
(br 81
(k 6 9 0x424579865d863a0d5afb1061433784986bf3024fe5267b5ca28c2204d245c83a043e57ea18485f9b436a848948a2278a9c41894e057148a2229c69ac511224177173b8c67ca448ab9)
(k 7 10 0x7797ef31168399efb34c578a769962b90d62c5727da0e5fb0c1e55e2a477abd4e5d8f914e791e6555c9ee7b1ee2fe8a3ee4e0ea816b8bf1a6b15c91b48c40bce125044f4bf94cfcf917ef741c3191e1b4ef3aac586ad)))
(br 162
(k 7 13 0x2ec518ad9f8f767bec3dd712861261b2c509092230b47cb7918a11f5f2bf2462c4b723dde1e6b1247115f9411ee97659230f6ef11f84a22a0952cb1227cafcfa29ca09b430d96971de5399661a1323146f9508af1fe7dc4539424c306d85d055a750f77d850a8365368a127a85c44418bf5dd064623679986bf7c89b679948c9f22ec5dbe52247c20d9f2f27e67bdc8b85f9187d67afe22b9)
(br 58
(k 7 12 0x244ff0efad8ef49d212fd9e24f191f677c86477117e9093f4868e0beaf302919f49bc267b411fe3bca7afd8665840c63213223fe42a10b2949072fe8293e04aa2fccb1de61a852248d0f52d3f40c9e9f73b0d37797e659075da06ff14248d7e1edf665c9c778a7485a654b5cfa19ef32b6bb30c0daa141df691a0c2edde33df691946a72aa2c652679ee204a19eb2e1365)
(k 5 9 0xa1849174463e85a833f1967d93b5d9a661a07071224f6824f64288a13231ae3bc79c2642cf))))))
(br 86
(br 138
(k 7 11 0xa722ca297f4149c1e432b4eb21e4acaa43c81a98479ac8612aa8e820fe27a8d16d65e2d707f2cd8e1e3451a44e54e6d116555187f08234d04a154b0ca3939369171272f147594f40d6312095232aa73c8ea81a089d8d38103bb8a8345508bf24e53d645fd15e2af)
(br 58
(k 7 10 0x1550a385d0493b0ccf09ea9eaa1c49b1670c35588b5c9e9627bb0f2a6909730cd76984bbfd8e4a4f733c4189ee54e2789255e0b7acecaf71fe45986bf549f44590b69946658b32a4a74d8b147cf7618cf25685ce42cd9e7b86d85c445fbc54157d1446e6a02a2866a93948659a6938f854be5716798e47c938cb40cd5ee26c6d16667840a1cdaa303bb4d36971e56309)
(br 146
(k 5 9 0x8b4bc4499ec715d4e652af185408fb504a12a9293fc40c24c25ca8c6991263bc4389092e4c2b1)
(k 7 13 0x232f73c44d90b6399e6123e0ff4d986a3308a928359272425528d9e85fa167b14657a17232cc9e83ccf46159bdc84a22cf5068a652822bdee2bcd35043e913113685654151b5c49b0c9dae4c22a47924e445533d07d19e6050936dc5024254288ca45187d6b99e7b93d3de12613287bc4449e22611815791f5cab28929630d5e2cc43a851151ca5412a8a31469b0a734d46b91f56335))))
(br 70
(br 138
(k 7 12 0x3e453e04692472705d0c64258a8a22428cd2a29b4a9508a71f6a10ca1554278d142a81969f3b9081e9c5e359598f31f2a125f214a57eaf1365144d99721204b2051956734524269509e2c30da2a8d63c97127b8122e194c38dd65e2d70a7599763dcfb35d5e2b2232a36ba9c54b2c45d465492628c9b1c55eb33294f16e2cd47270b38babcff509492363fcae751465c642296ff49d4f4fe528d9957e91)
(br 146
(k 7 13 0x9984afd210a5acc89698cb21e8da7e61a9c89519711665197f093c469c85771f0b92ca9dace430b2121132f788a335cc229c9b2c30915e3fae642cf1ae21271438931ae4e50940d65469797e0f72320657977070321a657d652f538bf4bd7649acd225cca434cfa51c7d9255e9398615e4518e2ccc7229e5722cc7c9c40271adc4e24911e618486b16e451075b996599f522b1)
(br 58
(br 162
(k 6 11 0x50a2248a9ca38799e99e1c48b9a69b58bbc48dfe61936cb29621257a85119e9398591942491445ee6787d44527246b8c24c358acc5d8b348d0b7f93d42cf957986bf)
(br 132
(k 6 10 0x2a4bb12136a84186424896234c912bd3647cbb50bbcb0b5c5c63e9e8711224d87158ca452ee297c851925e2a67679cf6ca322a11f6b129ef733e6ab3)
(k 7 14 0x1fea70ffaea2e6196457986a11f23e72a2fd2119e4452153e06aa6908bca9762ec5d85994f212c72b657fa4e6b9e215c5f90b909043bcb320924f15794f3dc50abc184f6ff32cd7549f4939f22ec5d94ea33de52589215e4b123629cc3d09631f2f30baa849a467b25ca70ff619af071b4ae9214dcef1c4f72c69e28ca5b5d4e242a961aceca91)))
(br 154
(k 7 14 0x54bdc51aec4789e9ee67ace9e7d8a342c53e52a72ecf79d8f7a2abc4397e0e257a9d1f2b2cf51952d72ca948d312245de2792fc8ab91763dd3f888659c8af0d6932ec87a0ea316665bde52c319e595ee2ec3c8a751a0581286526067b0928a3888f3e8af0da3c98e619c4cb34d722e612b1)
(k 7 11 0x13311172f110ea110229cfa47d422f9e267984979197b91f0e3613c493859a8cf78c9e219f2384d94c222c5087baccc2a31f264612bb0f950a22a93c4508bf2233733c922fd52af9e8a309a910c3110c0a8d2f8c8ff42643651464e6225f8af90a2429d164447c8d7599854613ca29b55e5c521424f95d884a848bc452154cf6aa65)))))
(br 138
(k 6 10 0x494c0accbf49c154e214129caa81225665fabc4f9215783496552d70519d64e2b215d5eb335ce23fc93abc90b5d1291)
(br 58
(k 7 10 0x1031772508751a9c972a5271f67ba425fabc979524bb5cc88ca9092f136679f6a319645c538cf30a6caf51995022cc3bc8fb2d36bb09759bdd43091de50912484fb859ae6597e28c1dd667da84892fdee91)
(k 7 13 0x161061b2a0428c7f489147b94214f09245411f2a0a84c20a74d972a32bcf722c5da44176a384a866a551463c854976a724a4d612a2a8ca0a520cf84a8cc29b409592822ec61acd5545425325152714e3de6a47e8b095099448426aed2227f212288b184ca89))))))))
(br 140
(br 82
(br 88
(br 92
(k 7 11 0xc727499844c9472550aa429a421d664f8a13b984154611f53e5742aaed664b9a6176bf3ed39639144947d1c838c5c9d21ea231c428b46394669a1c9730be43792e2fcb30a2bb34d060466f0e2611de7d2f6fb4391a6d)
(br 101
(k 6 9 0xff4ec759a6b31425987147c5c4eda627aff5dbbc378afa76ff46d1321037cece60cca89227524a8729dfe34ec12451ef910a4f92645c8dbbd1ea9)
(k 7 13 0xc312175a065dacc57a063ad66548a12da7127659e8f2563bec3ac7d3991b12b59bfcf945d76488f30fb0357841a7d034e87346c7f93a418713991e7d5488bd6c48ce2bb212eb46c8bbccfb17679c958ebf15e1d5032cc9e9164bb4c4493ebb7f879a1c932241e6a1a3a2d8e998854e8b3116c730caf25d1eef)))
(br 123
(k 7 11 0xc7071638834597aa10e21c51e17d8eb31665057a90a36a713e27e425eae4a912328e2e958f30715dc5cc37c9232421ee56ff23c57cdd6645c992467b1f6a324c51656f36387b0e31b3ed7a0f73713a831f61eca38d9867154afca08a0acca89fea0af4f395875bfe421ff3747c7591653cad1d1724751e61ccdf22f465672a1a829ea3cb6a7a3093950f0ab90a1a8d6623d337c9824e847d449d5ed162ecb)
(br 95
(br 93
(k 7 11 0xf91df1b1234cbfc42b1c7ca6695a4e3ac7cc8c9f40dfe615254f5098d8611ff5142515639c4165214f9de7ca3602d4cacdfe03a9945d410c32563a2424951154853894228642243250e29f1dc7b30830d44a136ae48ba469593d48dfe0929f1b5724258e484c727ca94e93356d214acc740e367d)
(k 7 10 0x3e4c70fb45d462cc91a8d8e890e663830a8cfb46c92a8290b1d131523627a6d2f55ea719632d1b609212a5d646c2aa36819c48951b3c758a390a22454a3147033e46131cbd44903182a93bc9f31cfa9d))
(br 81
(k 7 13 0x236cf1d65d8c722a897dacc20c44b3cca479fe1164fa0caf30d3ad71fe2451267828a757a47c890e67faedf224c308614f4a932912cf0eebb13e5e9129d2b62e17a45a74b326ecf1f24ec8bcdd668990b2c819210c290a7c44be4c78f8cb1f644acd03077225967da7cc75d97ab9)
(br 144
(k 7 12 0x9da742e94ea10ca276bb0f76146cff5393b2bc51d776550bbc29ceb7f844b3d1f778f37dacc548cf6095e27a6992ea78d9fe272c30b2c12fa3ec69a9d823bc7b579266509f57a253ad714e3fdd627a656090a54822cd643cec3786f3594f438d38fa8eff5d82c9f6bb18250d7613ebb2f63e654e92ecb19625d9e5390331c27dd66994e614e9512149e8923bd3a410fa448771ec7d358cb1a6b34398576b9)
(br 151
(k 6 11 0x153029d82d32bdaef91822bdf635da65daf44d90ea914e14ec12e4a115b41699524cd1b4f5415dbbc69847b4e3e2bd9e1ac43ae5768aacc4e99ec7)
(k 7 13 0x20e8fd246588b5793a2e49d5dc5c79a3629e823cc3eb5ccb2ed82ef1a65793a0eaff0c2b927576509071d71f60be433ce253c65854ced66cf182a72e429e361b57263aecc2236bb1665da44c74490306535d82ef2e4bb23e77916cb4e848bec59b2c60b5e2a32c539765ca7c45d5e2e576b32222bcd30dacb60bbc5789db4ceb6087fa3ecb5dbe459aa67a87)))))))
(br 66
(br 88
(br 92
(k 6 10 0x41ceb17e7dc0c12935a5c93698b2a5d76ef1765f8897d929758fb36b1cb2a761ad332ecaf45dde2ec57cc643a8d96f92ba24d9628c9fbeebe47c92aee0e28b173dcb2becdab3)
(k 7 11 0xc73bc75903839dec30c730c31e427d425f63ec79a2c45b1c84b4c83aec7fa5283a8ac377a844587d699225d80a954639f491425f648caaa6eeb30e0eb31520faa91f65dc9d5e46cf32ce12243230d70317654acdfe22a54abcb36189d2cc2b4a11f4c2c711620d3e4dd43212442448b3eaa5d6bf1de518717c9523e5212a5865144e9ef2b3e5590f716aa521758b31d60ea71286ab173be1223d22cb))
(br 123
(br 101
(k 6 8 0x595151223fd672b1fe3ac54a84b9b2c84505fe3aca1a82ff476ca2e4b3a2be44091f758a37c97a2850f12e8f17d6717)
(k 7 10 0x12b0da38d15152da6188b8ba7e3ac95a47654553f63a84949414aeca2049faba6124e8a97acc4e58e5e8eb123639b438926b32f68ab9137958a0bfd1d424c39192b31d3f2f48ba565eacc9da284d26e95abc59bfcf3166c38a8a126f412866068a574a9a0cac63cfc9b850d053db2c85d6bf))
(br 95
(k 7 13 0x3128c48c54c72e459a4a3ac63a8c5189b2e58f558f8a1071578b4949665ea462a890ff51875c84ef45d5e10eb3282eb63bb4aa8a92883ac8b713088b246849363eaa5425543ec8d071322ab4199bac138ab1590a74a89421f5091035c922849de59916e22b2912e4ef1de5ca84da15eb927cef1fe3eacd15062a1ae84d1158d966710de84a853d548a0c1c7fc8d2728299972eb45642bb)
(br 144
(k 7 11 0xb2a74c723e1254eabcc72ed42ef0fa26ea322a99bac6b5b97a3b4998897da74f346d5ed726e8f9371ae7fc55123acfb76863becef5dacc508bd5195f3fd1f7586b1d647dfe35994a15db2c6b9f6778cb22eeb2babba0e75d963e25c6f19677966579ac919f259a769ea1d76b9)
(br 81
(k 7 11 0x15d0bb174bca920649489ae9525eab440a7ea298e3995eb32a254a2e5e8a950854dd6ed2ed670724a5563e1277c8818bc95da274ff46e2ad7032515098b8ed2ec84af48f9515d8614e9db17acb2c2deaa24af94e8d732cfb40d264cc8fa1f1740d76b9)
(k 7 13 0x32c24e0e659af171f2b927e2ed1b88a82ef07d2e512498ef5dacc35d425991523e5caccef31d121ae54a84b94e856c5cb90f941da6bd2ec284b95dbbc54dd63b5a65dacc50b1cd72f08aab55e2053d59461966715495d5c9a6639962847d1455695e7ccf5592e46132d3a41c6bbec549dec334ccb22e6993d57a5663a12b37689b2cb072522bb597da7ab311a2f4b32e49dacb2d7687))))))
(br 138
(br 86
(k 7 11 0x3ac63b0ca926c619620945fac68254cf949c4990760abc4fe36d7276b22d09d7c99532b715497a639626913a5d4b89febf2c6061da651aeff524bf59ab23fc5fb04b1564509629d7c88b3fca8abd7a3fc50a82eb3cc1b5462257e7b96261bed8e55)
(br 94
(k 6 8 0x3dc7ba2c2eeb290bec388a37dafc5642aa9df628a715fabc2a2a19da0e2851b32d7eff25615e9d3fe421ed7e538548d49798290a26b2d7)
(br 78
(k 7 12 0x2a49095e30d215488328c9b21d2163a840aaacd7cf390aa2608873cd225040b8ea411453081fa09547985145a4542bf1521fe5f99e8b1129f90b2c4ecfb4ad3e4ccd33cdf216f2be76a0c84608328ed4ea3112a0afe0648552d7)
(k 7 12 0x29cba9aef9122979ee90acc4854150aa4bf12175894c9c7b929328e2af30c34865a2a7a4895b123255247aa10ca2a49fced5ea77d93b3fd2b0b19d975564f747dd6f90e648ca4aa24fcedff21658ff2922bef94a54345183591253a9e653839be4ff2cce2915f94724a2069194a3ea31363fdf32f4f414653c0e5254d65ae8d))))
(br 146
(br 78
(br 93
(k 6 11 0x7d12f8ea4e75bec60884c843b8c353b04d619d62ef1752053e5e9de424b922eeb90962cb19e6155b33d07132eb31e921fe893ad0790a460ce6b27aa1305f2bf)
(br 129
(k 6 10 0x17128614e5cc84b128e768ed94276fb51ab2102a36ba8a146450a322d257f29142485de568835c8651579dc849d91622df267a8dae304eb4757f33)
(k 7 11 0x32c7d8fb51d9c2259f211ff3d27a3ee424f451c84bd31c9e45c7c9831b1627c972d319e4853eeb1d628df6c7308830cb40c5c26ca37d9965faf48d9d6f92426097eef39dbc51ab6292fb609331aef37c897c8451a425057eed758ad3cc4597a77b2d9f27)))
(br 93
(k 7 13 0x1f290a445c90718562488eb909f41f64228527514c133df63e48b962cf25645bfd0f1d67f9729f6598e1093fc9f212127c95eb125ec17792f1fe9798e5c9ac83996608e287136b10aa7f9d684a8d66142551135d2b226c75dc4e22e291304fa245724528e4f5fe5c9228dbe4a998e12573215fa34389422cccb1fea160884a84ff3bd22bd)
(br 88
(k 5 8 0x31cd303508b799555e285461f4af60a346588113655184893e516196ff112b9424c73e546ad)
(br 118
(k 6 10 0x938fb2fce6c7032a65279082048d3ec8432a84ad24abc31c814695a5c844d248ba045f8b38ea347530a8c2be5e153b7bac7dabd279083ad9c1947f902755997b6f49d4691)
(k 7 13 0x304519850317e51a0663a34484e632d5a182fb3cc5cce45c95994c0c73578810c3031078191d9fa2e909f28d2f473519a6a71ae4c912182992485cabc47a8d220b37db1c1225d1879dc85f6af2fc48865659176ba0648d0359a8d1a2048387543abc2a8c2184816b91ea331d5acf)))))
(br 58
(br 162
(k 7 11 0x1f2874447c8f95089b2ec2baa51a25c61b055ab114e9997645c57cfcebb38a15949f93f57c467a23ead0af56accbd22e95a7ea77bbec22c812a62e7c88d13a2a623173bc75be67a13aa115d8b966ad5888d18647dd647c5c84922bd22ef97bb2c3047fbe51a26c5dbbca91527c895df4f9aa86a8d2f54219ca1be475b048f122445522bca960a34fa3fc94abc99c0c8d9fe33dd6a92f55abf)
(br 178
(br 132
(k 5 6 0xa119e23454a75f64cc50bed07210a15889da76424cc4ec6e5eef)
(k 7 10 0xc12844d9429d1663e5464b57e32dee35d27484ffaa853a84539392bab42cf0356a76da55242778bf5086520ea132c2b8bb33cf732acd1a35c3fce28b5ea442b503485f62741cd3af910630ceb37aa43b8893ae5267c0d7e27441aa53d4bc2fce7216b857b3c949fef72c49ba92246428d59899ca49ea433b252305224855e498cf5dc9c468734eb5c9189d6994e49d768d8b181bfdde7d))
(br 127
(k 6 10 0x568694267ab1186938b369c7c7c9de504eb9797e3aca8be4a746d3f51a56ed0c0a35f22fccb5997a46d3b77aed03)
(k 7 12 0xb1122a31173e533759a65e86d578ed938569ac56996a3136b124f2f4850353292425217d8484774915e5e9528327e81ac2a76b8c30e6eb2ec49d4f99c0d7e182d74ec799865dc9c90c25de24e69245093ad969d20e25697aa521758ad35cef4f6762b677afca4b5ccb938a9127a0bbe131b))))
(br 50
(br 170
(br 81
(k 7 12 0x11d17581a2ea71ae65b3c1ff878392f6b8b333c8b11e5dc5d9623d1b3e4ff237034854e63a347d8cb26972bd13f11f1731cc2292b33e51b32d1a564209557aed22e59d0323f212f5f62a26d19e45c85ae2de939225c8b990a7c9caf5969d)
(br 144
(k 6 10 0x47ca7a4ecf2eca911f509663fd962a2bb2bd7242491bfd4e8d28211799c25277786099efb34c41c0ceb6b867becd32ed0306b7dbad7233d233fc16d770917654bad969d)
(k 7 10 0xa1234544c146aec445de9d076bbcb9579175d9a63053a46c46d771f2063bd5e759a63ed77331722bee25e8bb59c9eb28717a1668d488a733d823b4a9972b3182bd57869bbc4d982bd4e8cf3b58e2cc59982ef5d86ba747da9d532f)))
(k 7 11 0x1de9d0a146aecaf222444c146860bbd3a204c1166912a2251766117a585de9daca1c678c12ccba95b75a4f1730d1a5d48b4e9515e93f2b22cd1abb24648cb39f982a71963ae066097a9d7da8c4a62e4ac519165d94f171465dbe51a4e9092e57a30c2aabc30cc2c72225e62e48a529392b292c732ca7c3a344f89f5c9969d0e65990e848a35caf5f6f7))
(k 7 11 0x12904a32edaf71ee2fc545763550857a04fa8d18233d462ba615f860ca4c75444b8cbae985eead0f747ccf8b817ccea132c36942a32b5f6779031065eae48b8da5ea8461be43393231d827c9f57e9d0ce508b29f4a15f917658b915e284f95f99c358b33e542cb304a34689322c6094645d755ab1)))))))
(br 146
(br 107
(br 81
(br 86
(k 6 12 0x1c59f095045299e4a428c54a5458ed11b94b048ebad1f272cf2731540c5c848d33fddab320e274b5949958a99f0323e33c4fa72ed13f15759e652ccf4560633ca9bac40ccd96f9)
(k 7 13 0x1f224e3a3e52284a3447a2a85266242c1458a740a121d48130df29d20e294b529ccf0cf31c6cbf30e2e24ca729453902cf8183abaca7078d9e06cf59883a44798b33fcd640a34a57c9c43d8eb1079aa2e9d40d3e2ca4fa75f240966b9))
(br 144
(k 7 12 0xef2bc5b5a63ac354894ebd0871171b329fe49a9457a1481182212af409033b88f9a69b29cbf5e91b136bd45a742d4c12ce163c4c108b609e619566b55393f11b48bacf9768c1294cb16e41d5e81182773acbf1828586093d6e5fa2c7ca16839d665a7d3a7d2a233c85a4d0a528b32bc3da7d6a1acd31eccb29c85926770731edd649a7d3ab9)
(br 95
(k 6 9 0x142bd0e69f2cc234ad819d60c49359b0440d1615b293c56614f859c57aaf0730fa50a2e0640df20e641bacc14f8910624cce6a15e95e9d)
(br 151
(k 6 8 0x13317a45d1693bec4a62a84bcca08931e6af8b8cf274b95ebac9494e305de45df2122ed5e972d3137a59297590f1e74f4990f34d4b5399eb3)
(br 158
(k 7 12 0x454932cc20ad43acd284a7499a5615375a04d38b885abcd3598c122eeb7c9ac282594f9de18275c5c9f4089b3cccb7c9667914a599f22747589d579ad023acf9126b37890908143c5cf114e1cd3af942c53acd27609f410a7914eb54091b789f2b911527d8259902a1)
(k 7 13 0x2444a636819d68aa82b522e99a0ea0a2ad3236ae8cf4a606399338ab04a88712a3495043b55abd3e4b96993f17a8bd448ad056a253510b73ed053a2ba7cab4b9126b3205e22943fa7c5290327d5aa76086b2f44993e1027d2e5e29d1d61dcf14ed9e8fa2a1eceb206b394a82b50b37694e2f45297a718ab4c40d17788cf455f21868229ec32065ea9cb394b050f4b))))))
(br 101
(br 144
(br 92
(k 6 10 0x17b1f2d45e966d31f285859a156247cff49d1275a8c678b11fe8da148dad4a57c8499845f9228d4f917085588a530a7b7159aec5191f7597133c184d23fbad3e9d)
(k 7 11 0xeb0cb094548da449b8eb1d69dbfd228d15f848bb48a1429da675917276ff5da942462a83899a2e12619024545f8febd75a743ed1f4e89f07a33c67a749f34ced4a24e9f20e93afc5dc5c5db3cb32b2a3a36584419dc7dd651c5ebac5b45a97a418aced2b28e54e771b7fa245d89f8d87f618a9c6d0742e1242c8ba1769938d31163e68e9ec6d2742dfe2ec8dc7d173b5d67d))
(br 81
(br 124
(k 6 11 0x11d19f0926f152767599e5cc5c6361213ca145e6e4793b585728a9e31f123b79732cf3b47d3775a86ff10a5884f99f3b3acbf3fd12214428b12cd555a52c2f5236f2fd4230d0914b3b3fe3f1b)
(k 7 12 0x4248109d8e91b7594a891e258ae47590e52941489295c9272950f3c4eb05a5a94ab99aacc529d64d88ac9c0fe3e4fbac9b09fa0c75123ac8e9da8aa2d422c42c54a2149159ce572182c304f4492d9ca82eb11e87842d44ed9cae50317212758eb21ca5329fe41c8733c76bad021448ebfc8722a516928bbac60887306a70905323cbf3aa45420ca3cbb428a748529572bd))
(br 88
(k 7 11 0x21e7f8934266abb2764ed099ab4c91a76859fe49c1f5e2b919f093066a9f1a62d51b618910af390ded35c8bb11e85a2b4193c5caca661a6a1c6dfe3064e26b3d5289d0c13fc8fb8827a75299a9027d26aa184bbc126ad296361093fe367d5a844bfd0914a41d1b46ae57622eb94248aa0e8dbfda6f9)
(br 95
(k 6 9 0x1290eb788cf282c123af19a91d8ba7c1294eb3d764258252bbc7588b8eaa12e57656be45097254c731231522d272153abd)
(br 67
(k 7 11 0x3c4cf47c788ef24ec184ccc5c909282f92f56a455272529398695d2c4fcf5831b0f1236ad295f22757a3c422d5ac14f88f296609e31f42566eb08dced4a286127f972d32e2609024e43053aeb29495bfd1213a46de29f20572bb)
(k 6 9 0xa8c248494975acc4f91f275d661c5c2d4a53ebbc455a6234b91fea55dbe44e941528f193a1227cbd13eb37584ea7c4facd7252444d044ea047d13a5cbc4f914a4fb067a79))))))
(br 119
(br 93
(k 7 12 0x1070e2a51f27fa0e84a6cb326694a821f5e23c438b047ca0e9b2cc94a129998283a84d72f2068d9077f830a941ad8218755839e6a70d37facd273e851e129da745293384c6d272669da36a0ad2ff50c84529fe2d419e0e5999e7d08d7f8924096a714d846d36f925e4a72b0722419dfea550ac4476562ce0699a0e54cb2c74af49e36798c72871b30a8394f67cce12bf)
(br 105
(k 7 12 0x3b48da94b52722bde2849f4891e25a94a8f97a67a6c9191748e7aa59e2b31822954e4493a59ab49488eca50997a843054e20689598b33b5432115e9d8c712645b0cff568af4253b274ff13a7fa2d42424ff598ad2cc8d91b9d9844687556bc536b1)
(br 87
(k 6 10 0x21c46a84bf12b87a36256c3212fb46cf399a9c5688b3ecca113033ecc12cd7e43d0946cc19eca4449333ee7a142fb5f93b3ed1b90bb48490949de622cfb41d8626c9da24a7c1cc129606b1)
(k 7 9 0xa7266ad23a30e6667c0c4254e3fd6e47c78a6d86212cf47d66b517e17e67a528b818a749d09598ed206b31273c61e81ab448cfe4a606a761b04798b147460c26520ad87b0d1d768a52b49b67867bed2352e3ec7))))
(br 131
(br 89
(br 93
(k 6 9 0x28c57a3e5fbacab8a34be3a75a13290c69192b9daaeff29e958af19e762c65e2a3355252f3e52ba592b10e42a0642b9)
(k 7 10 0x52c9d91d60c0c8e9725bc8ed2d0991884d2d3f7d8b985a8c9d93d9585cbb4a8ca6064f616af2f6818cf19f09476967f8519634f3fd2185a56d30ea3c5824bd534fd465c87121d2f1f5224ad4b1824fcaf6f2b24bd3bc1c54909939dc7d124ed3d23f4b2fc3ac861645d3f47c4a49f2f23c4dd2b9ea5e90abd26eb))
(br 94
(k 6 10 0x21c53e069b2063b55e28440cc69b09135a0d7eeb0f223f215cb4c3ad421fe91282505d6715f842d044eceb01b04a14255a4a475bb44ca9c9127247e421ed429d5ca8c8d9d6bb)
(br 79
(k 7 8 0x5a93957bec678b157c0cff13a90878cf521578892757eeb2121fc83579773ad7e3b4eb42d035ca8c286361f451de2eb26b0901f95bfd7e3ad0921210d02870fe3e95f33ac41de3e7da8c4cd028d899a3c8572bb)
(br 124
(k 6 10 0x33c8f8af5698c51a463c65621442a0636c318651936097a055eed33d5a5fc0c539622c4cf3bb4c2253a10e85234a52761de6661c7c9d93d8ba8572bb)
(k 7 9 0x474eb28c9c91d56652fb1465da42678bb4e529484fa267214ed42b906b9d9861daa37592f15aeb5644ea531d7d841936af14ea3284468fb429465aaed720c6a32071d1468db0c4e55eeb0adac8c38ea96504a4a85d6fb16a758eb484a32c55e146eb47491d3d3b5dae62e81)))))
(br 144
(k 7 11 0x47c529032bceb59cec146554e8c159c9c639094fa3618309538af0eb8f97653c5d0924f0b599f48f8914ea6e42ca318e26e0699abe7613b414eca5aa7151665792f5d947171db1b759531673542d4b84a848492f7592f5d859a771746e3e4bcb0a2eeb2ca4d93b3b2fd9e45c59c9e16b9)
(br 132
(k 6 10 0x56d445cafca12c4978cf13d579d651ca67eb319e19e91122af17ea35c8bf3ad42608eb5daf42fd3a2fd766795d4fd62c7)
(br 160
(k 7 11 0x63c6ca5ae22ccb3a8c8d9155eafd0b4bd5f4517a28d66225374fcb7a7f1742d5f3b1862bd829f8bd15f1531d0b5091531cbd42d7e15f0b28b1559c9c598c32cca5519675794b0c14ed24adaf57f1d252818a38a85792f5da2b1746d4231c514af4097b15568448bd93c557eeb)
(br 148
(k 7 13 0x31d032cd150ad40891a8d8e598bd2cc638c75d92381d457246c8aa46b7ace59c5c9e88ab1cb32f57f3f4bd5f452ce9f9725c4b181cec22f5b44949207512c24bea34b598a30fa5ea9ca109da4afcad60c745da964be068d818d4643c5cbd2a232281574bd8bcbd422fe874bcc128cae95ebb159a5c7d662568daf43bc0cb347d7eeb)
(k 6 10 0x61d5122aeb0eb5162e0ada8a2b17aca1c42d6626e54d1eeb49e2f3d2969393f75a762ee6a48c56c56062475928b152958e2a2893b4af29c9dcfcbb59a8c818c74fd039d9172ce4eb1)))))))))
(br 92
(br 131
(br 154
(br 158
(k 6 8 0x10f3c47cd449190b69a67210f191a168dd64b88f159a52eb2465d8b59495155d3346de33b196999d69d90f35d5b2863709)
(br 176
(k 7 13 0x3b491a751f2664ea3e85294789f222e3dbb4bb167755a8f912d5d913594288da729f0bb9d986f94e8b3c5ca70caed3ed7aa30de3f9031e4772283b9343c8e215e79269151a59c598d54a12269d3ceb11e45d667dd650a15e8129e4ee729f0675dacc8dbe4fab11e2578bd75976bf19ea1a8e15f291df3333d1fac881ca4c9cccc345dd6267232470b326fb19f0319648d86afaee9f21)
(k 6 10 0xeda5d3c3e91b32d65291333290f9794f19669ce696791e28e942bf29e3b51f3ad1baf91b9d91b206b7a1699ce62e277032ce520c3392457aa3)))
(br 90
(br 144
(k 7 10 0x1651f74f06a4a42cb3ecb1d1764ce2e4b5174759ea384999e5dacc8ec0e536132a0ce3a4b4a7c8d1d42eca7c8d31030b4cccf13e40aeea20cacb42c3992e5dacc103438ec0e536d2ce5c5de3fd3e2ecd7d95673d)
(k 7 12 0x7cc752d2062062f6712b40859968f940e3b4b097a131da888b9e45191f4ac60561d2c5dda819c951195066b3a8d9c4e45d92b2ed675140cbe536d03f09f8fa576da5a5e0765a21f75087976b3a8cbe527c87903527d463cd463b491862cced29294d84e210f94a46b33bc147519ca129dc5d02115e33d))
(br 82
(k 7 13 0xbd2da1d7171326562f6d585e284cb47d8bb1b4b8e162e13a7ddb6062ca95a2ebb599a625c9d28d7b392660b35da3f654c88ee159e28d7a8b8ff3bca8c5c4eaf459b3ec252477a24093958bac437a164c8fa6b9f61de6d61a74f922e1546351b6c8445d3e7793a2c44ea1c4ec5aa37c97111f22f5196be450e2e91c85773d)
(k 6 10 0x257392e24ad6677a0729474958c34760646dde5f89d4e5095e9f3610b177899c7df33d2568489b2f4b37d9336189fc24678eb95ccc579295e966fb10e40e52a3b0ec24acb342e7b21))))
(br 125
(br 144
(br 170
(k 7 11 0x14f23b2f0a79b4892f4a79189ac0c5fa7dd73317e6388bb1e7e59c7c4f97a53c6b9fa2f0b0f63ac9d2fc9b2a82fa34c717e2e9969d2ecca0cb5107332a7459a24815a82ba6457a749313a6395e9b2fd0acf)
(br 164
(k 6 9 0x11f42c85a8cb1a36bb19e4be6685a748589d2167b2267e27c931ed036793b2bcf72ed274743dc0d66b5)
(k 7 14 0x44484c7c599d72b13a9f89d2cc522759f4f14f4fcf624cbb3dd66204932759eb51764acc74ea9481946564eb9ba729d93315e7f35e7e102cf112650859ed5e638655d94e58a345f88157962509232254659a1428c7ba78a7b1e7e45c9f758a1c6cef67a766a2047b18e5d9ef2314e5da3e7bacc4f8f653d2665b3d6a146b30bb21cc233d3a58a7cbd09f28cb37b98b8fb1d4b61)))
(br 136
(k 7 13 0x4a4ed14a513a2d6522d6a2450ef4acda15463ca4b28310c7a7e150394a14518f74cee29da286394bb8a754b6d025a2822cbe7215f2f10aa3368b331d624ed542767e1b48e93f33cefa2a74ca19ec73bc95bac9f94b978aea8d2f3dc8ab35a8bb59c4f83db3a254b490cfa4867aedde28c5da3eeb1625fb3d3e42d1f09eb12eccf6383ae934b2c52f47d6735)
(br 148
(k 7 11 0xfb272ccbd2c6a8a7f17256acc6d031035fa962f54650d247797a31cb32f4aa81840ea2cf18eeb2cc196a25d0369955e3bd3a5ea4693450ba4bca140962166912baa10eb97a0503a29510e2bd1767594659a068116615f598ba068dcd6c285018a1c5253671a89172c27125e43a067ba456621c19a8c8b94b958a663d2445d0e7b881acc53c5d4663d8502b5)
(k 7 12 0x3dc576e32346d2f3bc7bc7452e362fe4693cd4578b52bcf75989b26aa33dd8e2cab331ca54d61257ccf81844a8c4d50e4fd4697c7c52d0e15aeb48ca5cfd4697bb440b0a4be6a2ec1765eeb4fccfaad4452857d9caab1e6ab1195b68ed27481a2bde2f39))))
(br 119
(br 158
(br 90
(k 5 8 0x10f21f391670929e6797684c44658b36793625c8d9ac5d445765392721)
(k 7 13 0x45d963d9e661a2284a744b8b357971444b13c5a61250f5da34ad1e61b5a622f2109369c453a47c7d26a9d3c4995d9943d9625989d7890924c99584b3a04f915e1f26b4bac4f16989723e97c24276133b17c4cc448b8229ae12f943d768512e4bdf247d1b077234ae2225c8f964b39086b22eb10622cdf287a3f1113b8ba128dc8576a5))
(br 164
(k 7 14 0x47d114749993f948599772916667c44cb451e208a8d2b5a60453c90ed332d3a7689d5d95e32cbb3b432c0d7f351174ec84619210633347d11225a633d8e4cc7ca232f2d267a668fc8576a523e13378cd49ca3e88a374b438f11a71146e5e2ec8dcfd692ccc294fb291f35cb344b3e42b5)
(br 170
(k 7 10 0xb4bc47c99f110ed9ca6a50e3a53ca5c7e226b23e47c76cb5f22cd1f9c93384856d0d1f88a1c7ca368ba4688afc47e225648b95b30cab112664e4ab09a2869a131b19eadc5d239aac451cce13cbb4d6ca18e5dd94a7a1257ac50a52c99cad1b5a9474cd230bb5a91f19b3d3b21)
(br 176
(k 7 10 0x3c49acdc7cc7d2927296891ce484c7d1113b2943d2c6395e658cf4acf95dafc8b88fa1672948a1a6695c5d0323e50c9a56c6e6ab12562ee6635c81cccc322f1f9a83cb4c8b8618faecc75285dd1c0ba9da19af331334fcce428cf65c7d6b21)
(k 6 10 0x78cb44cd1f84d1433d1f2ee8b1111225e9da28b8a056a424114fa409174450b4558ab33925ea7a662c484a474305da15631fa2ca42ed9e5647cad5658fa5321)))))
(br 107
(k 7 12 0x24478a7475a8c84867cf5f25e8eb0f944a8cd32f49daaa14908a35997a4b53d7c8f928cbd2cecaa51114bd1b3584ebad1b9097e1d69f2ccf951cd4758898b8a34ecf342c42d12d310244512eb59ad434e7e59939759f22bc551d6bf13e7ca766a3ac69869a25671f2430b42878a429d29d032cd0b528810f29f12e438f345d4e3adda2872185acd6b2b)
(br 124
(k 6 10 0x484bb1fe4ee124cc21cff09476aa8517a5d96111b3dcaa94ed161645218d9773507f4091e4d8814b50e1fd114b5ee29e97112a31129b33e42b5)
(k 7 12 0x4daecd315aa308948d4667ad45192322eeb3287d1e3232228bbae6a22e9716221a46bb0ad2262ea352a7c5f91b424f74e9173dd2e12ef7485a622e76c8c56a943de2eeb51af49692e7b94b0f7a2a6abb28a9ea567bbac37b4e2e294414f612245861d6654d5da11243a043d91e43a9443a7a4a5ee84a5d6ab3))))))
(br 86
(br 119
(br 88
(k 6 9 0x94b4d032232707f4450f609074451f4a5a647d8ec311b47da64e449d968db0459a364d92ed3aac243fe221168f2228db4e7aa5)
(br 95
(k 5 8 0x3fb2cb320632ca7224fa8b1161169d54b0c9311222d033c54e20d3a22cb33eddaaf)
(br 67
(k 7 11 0x49c9ac248d89d45893a759614993a758657ccc8d89d3ec4b5394eb0cb3a5917424f1acc7c619619c91ba0893b2c01c6e12ed24e2169643c3aa2461b2e932920e8d90946c4296a2ce1281b09291524296a81a083110aa91f648d1b94abcff888af13ecb1dab324e4a55253b0d8235c53a0e88b0de33d)
(k 6 10 0x3c469c452923e30e8a52a829695949cff35c8fa96934b0c127f1133cf13a91133d0a4243aabc9d9a8b0ce5414456a34c8933d4b3d))))
(br 125
(br 176
(br 132
(k 5 8 0xa28a0c8d022a6364f53a4f6533f0a385a5210745475eec7)
(k 7 14 0x81ced172f417b2785a2e2a5474cca531f3d8dcd4a58c70cf7babcd785857186b3224cf1da7ba6a53abc9e847926b540952578457ba6aeb1062c66aa58bce47b94f2b7174de4e31c2c56660c5d8681854cd48bad5ae206b58eca49e88ba8caf31eba2cc53abcc74a49d2c879116611eec714a599d61ef4530d8e8540e6a3ac20dd67d23e53a1667d146793b1d4a55311))
(br 170
(k 7 11 0x8ab1d5122e1af0b9a90331e3a0a9ac8af9ea5f358d98231cd730c5664631e4e998c78edee2b411ae3ac9ea2e2e28d664549d81861a3a591c552106eb4758f11081a289d548a088733d3f1b49e6a1470b0a33aac58f09)
(k 7 12 0xeb213371374399e57c6c889d72b1d69ba8a9d9598d9712d45a95e2bdd693ce4619598ad050246d3949cf314e60a2ad726c9b996eb28251622a545c5c888c36093f11ea526d462052949d4113c4bd3f8893993ded5eb3071a2915509690fa713043a8753eadaa19487526e454a78dcd529a089d0ca5393a7d1d6194a79fd16222850733c88cfe12a9)))
(br 131
(br 164
(k 7 12 0x4baccc3272eb2768ec0c9a89cc7d29599394b62e7ccf49a894ad440c54f1b686199459c56b21d669d2e3a34cc13c54a7915e266cb6b96353c33d65867f92d1db1f2969e9871575a1c859862be06658a92364d62b4175afcaa87111f5abc6722d65240d173ae2a1f3550d3353ac155664f97b15c09414b46bca432d525e93e8bc56b22f499c7c504c31533cc3528eb17b0b40ccf5448ac6d3b1965aca63aa3)
(br 170
(k 7 12 0x1515645c5ff2d2da6043ea165af115e9fa2e2f70217b1b10b239ad045991747dd6818eb1d72f4f49d5048ad64d64ec7fc7d032b29b95978c5d4645c7cb0cd358ce4b499e8196722a54afe831d0ff8f9332c499cd6466982c6835307f698b375cde2e27b6f051b2e6a9f17e3b53d2854151aa4679599aa82538a358be63709)
(k 7 11 0x5c48d98657d05292825056b0926a9591b1d6cb20ea69b9fe78a7c3ad379ca8235e527f91f4a61254cb7ca5159aacc9c9418aa52236b28488dd6432dd6a7d04949758dc266aa915e7f8af28d664dcff659e2f9)))
(br 107
(br 149
(k 7 12 0x46d6d0f98aa366b26a2cd6a52d248da2a133b6c5d031670f295154392913b1d1da8aa53493cd2c2d8fe3b5d6252b33e55e2069d3b43dc2c888f1a4c5516bf10e4e5114572a15f153b6da3c4af22eeb32cc134c790b240966b53e88f304eb0d6d346d4b3d)
(k 7 12 0x2b33f1e213aa31028ea534b5ac5cb2be48dcd4a993946eb2166eb1667c9ae5e1ec9d5f8a918653be4566728ea2234de3174d51b51d54699663c4eb1d74b46d0e4444ebad1b9791b2757e45c45c5a52bc4ff1f29d2528e90f9a87cd662a8151d242231b25265cd552304a309b51aa484a062e21ecb3aca4bc4970db09294ff5989b0a9ccca55192ecb26e84badf33d))
(k 7 11 0x1bcff3ac87a2a4d9d7351fe4450e529119aa7c30e52525024b8b578851d25feb30a3b0a52608a2bac9b78af4298d33dc305464ba1c9b848a3618d352832d14087b0d15024ec251175c5c9e88e87faac248e9d627a60d5612659b93b13baccd52b4b6364549f4249dbdc2ab0930d465abad1b7f915474acad5e2f9)))))
(br 80
(br 158
(br 125
(k 7 13 0x2bc9d2a493e044a53746c24c2852d23c0ae3179485796675a362227613450af4e830873a293584a35662044a4e68d107338f69d21246c20e7f094ed941744ea362d94a2284d15527506534911a2890e549193f2be234546c545492b25f813033915d54c445a20c9a9351ed5e8b2cc8d8eb3f8494eaa4fa5043dc9d54cfd071625dace128aa144853e2c48ba428b0f739acc8f5780d66d39d1576a5)
(br 131
(k 6 9 0x4e9f27560432c46acc5faa4813a8cb26b291d65998721429f48ba422ec76b2cd39a96526646e6aed274ea4fc4ec84548cb90a2e5de5d2f42c24579a63acff23d3e29c42b4c91aed66a5)
(k 7 10 0x2cd1526c45c97549f2c310a48666555454a62e76bac769559087d2c6857cc243ad822cd768d92ea51f23285714660995154691b4250a30c65986a945d154e8ff5287d10f351523049d3eada7510f15216768a94ea146995e8d869a36a745a9656d7)))
(br 164
(br 82
(k 6 8 0x47c69c54889f63be663051b31e3f2f23e4ed7629c598afb6c566e1671f4cc4ed335dbbdfe0658abec5dc7d8f2111e3990b455822ccef578eb42d8e2251b47cef41c8fbfd76bf)
(br 138
(br 125
(k 7 13 0x2527b8734898e4d8aa4381a9cc908af166a32fcab1d26818929bdd1459a42578b361a44244822453790c74ca8d1ae1cdd63ad2124e5d9d72948a8abd5b4b698e5d44fe522adb4c297a910de45d5e9b9263fc764219475af48b31c638cac37b91d0ba1cc8953cdb031126190ec722c83936bd518551d48eaa4b686f21cca8b146c72f57e9d)
(k 6 9 0x48a3a8b9868d1febd17a9d17a4457e40845a52bf48656d71464ecbd2a86b9fe8d06f75af5225045ed2c2ce1675a0695c845e88d32afe3b07))
(br 58
(k 7 10 0x8bc7c2451b111339583ed060e275de88c848f8eb4a53a3bcf905585af6da2f44ec7c9ca5261c1c8f97e889071829d90bbd236503293a91618ef22ebf3ee4e3049d1da32d3a8713aa36bcd4758bd59a22768bf13aaf0b3618b3578af608c714b95c5d1175ca5397d8c31fe61cbc4fcc194afddf45)
(k 7 14 0x3ad7b291d64a51a0eeeb3053a5fbecb289d12b60cbe52ef3e48e9ee3bc7c982290e7071f481468af32cd71f283afc7d8a0c760ea34ecd42a966609864893a2fc4e9db4575917908bd17ec34ec9d84ec8702504a8a17218ed560e4749b98eb3276a5c1c8f87bc74af545667687b4e9110faaf6097a07794a748baf5d7457d8c323e888c1948ed1a6bb8ecbc3042ed8259d16523e5298eafc8b96546c85de65))))
(br 119
(k 6 11 0x2bf1142425711608ff83a12bb0c39c8a2a829ac5c5fc6e128e8bb0bb7fa6e8d0cb2ee86154cb83a568ea76433308bce65e30cc7425624acd70ef0926e431f123a09170cb5f99612ed)
(br 131
(k 7 10 0x2bc5dc74978d725e54a462a12c4ea8e3a58d049790b1231547dae1871f455ff391764285fc5cf9a08cb23f179c89d2ec5fc6e6b09216176ff5991d048c549abf9b89f1ccff30c7facd4e17f1d3fc8490e8b986850c38ba743293a53af59721)
(k 6 10 0x30495a6b111d645d47390ea4e9f3091d657dfe8d85384c849d9397591725f39a587f3ac9d5fa362749b1174ebad0b13b1b9082be2b2f13abf42c4ea363ce6e444eb8ac84ed3fe56d7)))))
(br 107
(k 7 12 0xb30b734d4502889e23c5828d0da28c7d0f62bd46459a935565413eca711b57c5cbf8aa7428ab23c457c84bf4ea141f669519a628c26ca734c843e91142e432b4588d12e4d07ea759921169504fb1b43c25ca73ec455977ad4598b3a08af2d4ef1a6b3256ff888a714e2bcb322cef9b99469946ff20e7c9177784f45a7642a5)
(k 7 11 0x3eaccf949c11eb32062e4e8815abac8d8f24e87f94d66a50ed758f923e2ee2eeb0ff2753ea52d596234a49f4909652d4faff252428752927d5aa42eb26a4bca4a42ff35a956707117539295989f26a28d1630451a74854fb2c168cb3eacdd658451a43374449d46d4afb0b187a4229e362b31b176b393875166659764cad5fe1a65dd0483a3693c84a5a3669c454aef))))))))))))
(br 122
(br 120
(br 94
(br 101
(br 138
(k 7 12 0x53a54bca354121a2551649c45a12950cf1fd2ab5c497422e8248d2b22d4e54ca9a567ba4f895aa362a4b522e667106f22ce229cf249c8da16734ab043f9674d909438be21c97539330de43946184714dcbd16ad1099da4685a820fed349d0b958b72ec9b216cf29c699ee871d64388e488be34d3642d1b1472f2c9fea699)
(br 132
(k 6 11 0x4045dc6c9794129cbb9199e939ef5327667a470d236598eb2cc85936cfa9ca44a90191a4e2e67335)
(br 134
(k 5 7 0x790c2f723abb21621f233def2a71473a8ad6287b411768599e2cca2b3deeb5)
(k 7 14 0x41c38c3c4bc97cae1e2ef2b898b3d2c519170f2c333576473d2669a869d14b096b272c3338590b49c9e8795d99e918c599a1680caca794e254a338cd61e2a35d20f3314e2d6cb0b4d637310a39c8792a2a329f27035d3d66f70e650def3334e1625c5394669acd074cceb8985fc1e372927a42d2a5f95146c7d2a21b67b0f15260c066a42ce944d010a74796674bde571d))))
(br 93
(br 116
(k 6 9 0x1f441932b32521a4be1f4a522ce241a6ca3a3e47e660fb0b4d4c52de46266a526636a718d3a8a707a751655ad466229e3a46c5194e59c2e5295)
(br 131
(k 7 10 0x2cc46a9c6990191a6a99982294999c44da64c1aca1c4b87d4c891a1c5790e992dd4e1ac91ad5373d26a45d1b4d8609a49b46d4ea3098c8d1fb29594cc9fd965246cb34fd2b34e2a23671166c19a9412370928d3328659946b54d67a95)
(k 6 9 0x256469b1ee4750f47d0d51ce44c9318b8f723a992467ba1e85d5d4e2628bd5c47616a19de9959b045293e0b54aa643fa2ea34d84c98c35a56733dc8a89bada8d235398b1b)))
(br 105
(k 7 12 0x4ac425eeb33bca088f1064db3e127f91d15a51d6c63cdd1f4ae164342e61a3ebdcc589ce48484551ead7b99e5748fb3d366291589cbc44e6654e131b0da0ff011d689a566fa091f0db3d2829fc55394c854e2a7f252cf4e535848b915a8a8a562a5e6707)
(br 89
(k 7 12 0x1ac7ba644358a42c85bdc954b8f7519d6ad0d625d8a44d6e3dd1f2127bc8c91a1e93a3f0b4ed4675ce442ceb4b9225050b0a72948d35578579ac4db3c3c97d57c2d470721e435ee22c8bb3cc591850d1a93bdc93b162611a491274fcda22e1e971278b894c5dee4d54ea311a7bad616e92468ea2a9a897264b7246959adee20445adcef10f289358ba023ec2d4ec1)
(br 117
(k 6 11 0x2165bc24283014558e1fc8ec055e42d46ad0b70af89a466b8088da86af31e164be3e9b2924c51f8089b2653328c8b8593ebf08b9164ccbd36cf1364bc9b56845d056ec5)
(br 81
(k 7 13 0xad1ac9c9824bbdc4bcd69b15f5792322cc15ba9c849174d8b922abf7b93d22a98cbc5bca53747498c5d234cc60cd54f1b10767823a955a31c995c85c90774c5cb5478c722c8a99f174d84ca948b21223e2f4317d4d54a5262b1b22a1fe3658e67075f898a0ebf40415ee9678da4d5831725d4f0b)
(k 6 9 0x46c97043a08839ace95386b80abc9122ac715e16ab74a97e1ce3648c52b1cb741d158984fd9e97252474e689abdd30b)))))))
(br 134
(br 133
(br 139
(k 6 9 0x515312962972d4c8b14d55e4b8ab8bf2be972d51c1c4c97e0e6a1a65765688b2c6a1afd471b2aa49e92a08af0f4551b66ae9)
(br 76
(k 7 11 0x4987359bdc5b9435f9fc5c9263dc6d245669725a5149e9fcf24c483a367d5f9d229c5bd145396c3d8e66d27c4f511ae92d4fe827f4aaec459661f68a26c933fabc5c9365788b8989f2268b7494344ccb7b8bb236734aad453823112955c93b2cd4a286cf53ce645851566495788b55d36a3)
(k 7 13 0x1d2d341c6993f5d92d15aa331c639a6255465d8fcdf412562dc63ab4a39c89b8da2c3b8553991b5191689a7e2b4e959ad49c9762bc3fab4c72728fa7e34e0eab9d26fa08a0ab44dae31116e5dba4ef2fc9bc6d1628d2b1768d95e51c8d130952b4cb6995e48d16519ee54cef22e3771539d47489b97c9fa5ca2abd4e1662c68ae9458fe55c5fa2d466394522d3f4e56acf)))
(br 141
(br 139
(k 4 5 0x4d6b6a1bdc9895f5669315)
(br 97
(k 6 9 0x17b2b658a2b5f22a38a1d1125e4754e4d9769921e5895b48cb5629462662a2a6a72fdee811325691e17d365f8b7a1d8a8b)
(k 7 11 0xbf1debb22a3bd76455461eebf15a8ab2c48d3ba193b77aed335d12e1324c6bea96587316f235d95f0eb1547ca9a2297cf5a654d1516e69cf51f4e54634c36a8e6aa7098cbd359e93b2773d8ac244b94712e53cf44ee62f7123b793d97c559650c8ec3d3f47c9f11d9ebbd765253b24ea194f3d47c5b927a4c5546b5)))
(br 101
(k 7 10 0x2a45be4687aec89a4648d624d4a1c3cef5da4f3d246a58a91533d6996a14e7944e1e93b1413f079d931878a724e5dd5cabc3e4652c5bc3ca349ca797c543bc4da657648d4684891c9d095ab3c9ca8622d2bad88b15a5acad27988a94ac4ac99acacaa0cbe2a2af7f2bf0f59893a76b54259ef7)
(br 105
(k 7 15 0x30d0714b97a56ad27a8fc4456adc889272231fa58bcc1e5614683c7c47d1e56cad2709583a2256c8d15b898c9587b2af073a4a39e861ba5078aa1c9e911898bd907a596e5da7f414d63e93a2a49d1f45462c4c4f51f539098a9ef5f978ad424538b8a9e3ee927aa2c444f54e8acbd57919d47b91114ee991b3cad845ab5ee26c455ee8f936ad9788923f3f48d1533dd33b)
(br 137
(k 6 11 0x23e93a5c2b55b8f92d8ab1c4467a25f5b16693c44b76295b3a62aaf1270ad93c451d4ad412dd66f7256a2861bdd279c8c374a5e8b25a2c612448a79e88b23e969528ba4f5b7b88b1369dcbe2aa3)
(k 7 12 0x33c96a7a8893d31682a3a6a53c1c4a8a516295a1ba48f92b47ca5d0d1728e222829b31451e96a714b4d94f092d60e294a722cb5053c7e829b74c8c5895752ca399e9ec3e0e50d6e47c5ee7a51a2cb7889152c446b3ca7748c993d9f95e45c444ecaca7a995d95e1774187c1cf70c7679698a943117357bba656b31458a8a72c69f977079ea8e2bc57ac52f28c74c543da0e51aee46c3))))))
(br 139
(br 86
(br 117
(k 6 11 0x222c71262c48d59889639531f0af1870f9587f27e0e8f8af12fa0a4a9da6ea36b9272c4a959c545652f8aa26c511f146af83a370b)
(br 97
(k 7 13 0x36a8cb331c9196644d8e21cbf3bcb324ca74bcb74b2a252c51cce222275b97a4a8b10f91a6c2967f4cd8e21e8f45913287294bccdc555e83cac1fc9ba88a8ca515314f74095b14f2b3dd4326d074dd531b)
(k 7 12 0x6b0c594a02af28a2f64727c3a56aa2abd270b20e546667b8710c6af10727b5e2a06b1c49b52982c7202af8980496d4a95763a949692d24abd2926e16a3296968c70d645d2ca394a76286c78f9274a5437b857d2c2055e6b2871f08f22e96f743e4652c639115795c548e91ad5e45a4d1f29260929a1bde5628c15f5794a3a9888951ba45a94531e96294af51d0c4b546a5c1e16b3)))
(br 142
(k 7 12 0x47c4ac050f14344d2b619d72f0bf4dd466190f216995dc6c538a75da361515fc6e16a1a267586306a52ca3256af0b2ed1f454a959b0450c9b89a1e27c538a51cabcc1254b9113a5a4e4c61ea18f79face16e9)
(br 150
(k 7 11 0x3ac3acbbabb044c6171b4941ce3656c94a442ec2d5e998fe23458a7c8f88f4b95e60accc3759511334b21630666bf2c4b197e5987326ce24556150532955dc1c95a2a25ca5a6e26634579ef571eec74d566e917e4de12136bb12a59bad3b1873310a57d3e4552a548b14dc6e0e10ab12971f4cc93bde26262bf0fe47906358bb2fd365c8895255759c1e16a3)
(br 70
(k 7 14 0xb30f785a67292764ed8d10b099a9371773f4d4e94ce53070b39589b31c59bacbb949ee2dec33ae662972b3ae6b1128628c639d713a2a765469652e6b25152252af12a89a664a2e2b34ad334fc9aa8aeb4554988845b0d492ee36216af4cd1b12a2d4e2bb25e54a6a2ed2aeb8395b4a4f70d64c4af8aa6b0b22a63b0d13748c3216459029b24a22636d71358da1667a26a726241e6a888eb92acd477d)
(k 6 11 0x8aa644ac6ca1880a5612c118a42eb243ca8a6ab331662e9172305123acc33f8d72cd5277c44988cf92a82978b342c87c951e4fcf729688b0c9591b5f94e4053377aec2ce1250e630b3ad82629d27d)))))
(br 119
(br 137
(k 7 11 0x1330ada5d6e14935a9c48d1eb142d5e56d8e9b1821ec4a58b4b57925879474a58ec30ce929094b89cb150b11a92a0f294755e07d94a4a890d694a22b16393d0b794a5ac710f2743d16b318e9988d1114bd1b9e9f48dc7497a3a94ab54e4b496ce51b2be1be5307141569459ec458ad3)
(br 133
(br 95
(k 4 6 0x4449fd0d334b488c7483a671b)
(k 7 14 0xa920e4c936bb24694acc9d859cfd2e6087d264b557a66176a927ccf29c8b24c9499eb310ac10c15d891c3d66993ccf416a9b5b91d27660c3cab8c12d67b1b6593116b432530733d1f25250e7b11067a94fa53b04ae91b8e88324c3f9265f2568da86739e8aec6c8ed0d1f96a657625c8faec41d76a5ca453e528b59a549189dc6e121f4bb27a95b3e22568b716649c450732d1b4ce52b1))
(br 141
(k 7 11 0x2b4c515a55e221acc12646d2567aa715a574b5628213079ead4c12b52958b2c1e6965889da667dae8acc1e5a8e9311ec972f254dfe8393f849fc4edff330a7a9a868e98b0f14e2e45f4c9b425e7617d3283ad67abb)
(br 101
(k 6 9 0x12f3fc6984393d80ccd2e13e95aecd392c1ca992e48e4e315a7110b52b66650c80ccc9db3c9393c24a18b309f95aecf249d23445251874ab04ad58a3b0f)
(k 7 11 0x444af49c3155e83d2c578f625d638fc3c4a6561629e8a791c455e25e7f9998e15e60cf41164dcf50e58c8c60a7283cce1ec3052c963e9591f4951d879414d49e96d4f498cb66725838794a4254fa62a865acf4b188aec918b3a58ff8e8cf25e33e771f848cf4a51f0a78f91d6798b2f21c133579f957a597b14f4591cf6222834b0cf2bc3ea9cada5c944f52d358f615a7f4d987230d6316a792cce0ed3)))))
(br 99
(br 137
(k 7 15 0x4bd09494ad95195ca53323e4ae4a2a674acc8f3ad3994db4456e21d41831547ee3534ad01a08b785901978e90b326e2b539d8b3283750b3518b374d4e532d1864b52fa49412225265f83438a923e49d6280d0511b883edc61625697c54b494944c96762bc85a5c23dd259e5f150b8d251e518d64388d1625f4a8b54dace52ad25f1d)
(k 7 13 0x4445aba41f4b574846c44f71153dd1a4dab4c12a5672b26e22a9b25e58bfe56c312f4acb37b8494c23ed2c56dee7fced2b8fb4c8aa8654c56c760227692d744ad5a4d64b011664255a5c8b32b56b118fbac9b8b31668eadc505664a54675ab68615a5c966a3252f79c85fa568f9d45989b56ca45ac76230b))
(br 89
(br 154
(k 7 11 0x918c1afa771d0b1608cf92a7293c2456d2b8fc44429d648ca752ca3c96da424959472548c6d47e7a29f292571f96c1c4c69e848a344474845a347d88a0e9cd3e521767b06d45ba485424cb27249d1653a8d9f0b14647cafa76cb4e50a40450cc67d5b49dc758267aba4f4cb28267cacc342e22545471834b146498a398d773d47c1399695b3e4b0f)
(br 149
(br 142
(k 6 10 0x1273ac29cf765837c2d133dd8267d5c48ceb80a272515f9fa2a75a4e899531111a93867b4cbb49cda4fd2d48a86e9)
(br 136
(k 6 9 0x24aa0df4698c5a596218d293ad252651b6d1366994b8fa175d1a69f853b4cbb2beae2344caec46abca927e8b5a92957d1f5055d758174275d11ea0a5cc354e1f3d)
(k 7 14 0x2b494c7c1bcc19ec3c9492d0e62657675c54f74c453d1a56ca5964b454c553160d5c2255a3de5a116994a53b8593d87ce4be8acdf4a0cb5278986d2d4515333d0df5d235278590b24c8591a5767b3187ba44e6da4ec5adb62a4fca88c32d6536d468fa4553b2470f3ac2ee1f414a67a564c32ce1bdd74196c1c17675cf54b544b18388a91aaf05153b4e267fa4e1265da6cb8a361f25)))
(br 159
(k 7 11 0x47d074ec94a1e43c33c9422687118f9414a494c952d83bac2ec88c7cf64954fab8970ff459aca7314f75b8af0d67b99f4b11192aba8e982bba1c8c4560e8e8ad475d227a6b2b4848f72bd5b4328a2352aa1922e916a53c1d39948aea2c5787daec459e272f730aaec44a90da29d013e96ac12daa1a3e1f4a72e67a80d14888a93acce6989b20c2f9ed7659d4341ce633d3d45a55330b)
(k 7 14 0x699d72716a92c1c4a52daba4a5b4f74f55d18b4f1a6cf49e2228c872af2933e0e9dc8c19ecb939719283eaecaeb3c57696a7496470f1ee406825c5011d315918a32c48a96f469633d928b8c8c528eb8083edc4c531d065a1165aba4a586b468fb110d655e82619ee0faaf3dd275aab44695e69c96531322a2baa7c8ca7c9d9e2d448ba49eaf3110fa49cf75aab6530b))))
(br 84
(br 154
(k 7 11 0x4a90938ac2aec6caf93b4a616262858499d1868587b2cb08fa30d099e8c3277334a50996c1c5f8c30d780c24da35c8b8ea3e2d6aea3a6d5387f0fe3f08b43d626307ba5d964c57e619d48720243d719ea3aa73eb041965d897619b67a162cb29c9547d1a18e3a15d588f769d7d7142c9fabe4acebb8cf4a49719eca4fb11)
(br 149
(br 136
(k 6 8 0x1515f4116925255b6d075a885db05635d09538c74266ae14e659f6ba46c4ad76662548d5a843b149b2c43ea9d873d)
(k 7 11 0xb549cb5dc434d0b9e98a4f4acc2d0746c4f4f787cbefb312b221499be93127707179becbe7aae8cb12346d655a8dc5442d96a18bb4ccc383a372d0992562a1af07b6846b2d070eb618995ac6e7a34d1329699b2d1b2daf756ca434eae44e5e7b97611f132ee362af0b0d322d4f132ae34e6299bdd971d))
(k 7 10 0x5f96c1c8323e3acc383ab43e8af20e937582b58b1b61b5c3e98a4ce164f899c449ec1c99c6d7622c3fc550761afc2d63a3ea5aae8b511b5d8bb859341d5767d405321fc43a46c334d5a9b12256c4f622bb999119191f0838f9d5570e32922a948e7078584569294ab51f07361a1669cc44c8d34a98a5ecd33e96b3d1ae9897eaac7636a7)))
(br 149
(br 74
(br 93
(k 7 10 0x11f11a1f43ea6cb538c1c5893e46c8dad66218e868891b2530b27a1c6630f19e9ec44facb05d3e95d1349a9f51d53b043e8afa9e9632c5ca7cb217d1b8f9431ff2513f9ec444c65a5ac1c4f6a71b4da645a86d22e3a222445635d3e899c1e5ae9)
(k 7 13 0x27c87ad45a92645b3c379ee4541f4c6051499f4fe2aac451e6a85a26a7609225c8510859bd2e890a6cf23a468faa7133398c6919fc8790f2791142d0733cfe935ab2c265014d8a0a2a4563a9aa9ca9c058224a4ca7c83a6c971ee85a2c8ea168388f899078fa9d5ad3))
(k 7 10 0x1622d622d72e4ad19f0b15f26501315371326a314b890ead4b8759ae43ab582cb27a4b4e952885ac4a716a24c3a9b264fa21c4da6498b2d1a41d111165aba58abb17662a3642d96478873051144d4e42d150c521a1657e67133dd5ad3))
(k 7 10 0x14122d090afa9d827490a1ae5f94ea519685a22951ec74202a56090b46d7e6288dafccb41d7621c8fa36bb212d341d0b539b422d255d95e849ae7490120ecb53a3435d5e5397e1cc4f4e30722283ba441e464f6362673d87a1674b2d767d)))))))))
(br 96
(br 99
(br 89
(br 118
(k 5 9 0x4242930f3fda73b1a62dca987cacef3ec549469c93147d253a9314962f0b)
(br 123
(k 5 10 0x2722b78397bac9cbec3ec4c43cad0b12b9a92b2af0b28cfbaec5c75a568591f3eebf1d)
(k 7 13 0x77a12ad21f2d4ac5692d4ee1e2a5d669c7caba4e5752724b1f44dd625b2b878f344e128ea2f011f69d9272dcd32a4adaa695a2e9d9a6952d65a2567d8f72706b79a77192a55b15135a3a969fa4e9582aa55133bc3ea92b19d86732239ac475a2a96a26898b8bf18b4a9f49ca265f8f64b9468492a45ab4a4b0614725b386b2127d22e265fcb4eb0b)))
(br 86
(br 81
(k 6 10 0x6191e3dd06d33ccbf149479159b97f1b0b60a9349867642484984adb0cd611535c04b145c4c9d8af898695f86d20218517899a4af47c2c8c91f8d95d0d22a8c727464a98a91d266a9465eefb)
(br 97
(k 6 9 0x891ee4d4d61c4a93bc7f4aa1c84a1e44e2a8ba368b3ec4293343c18c6d623bdda1a74b8095f1fc58c5c6344e2a8f)
(br 105
(k 6 9 0x23e89a0c418f214e264a9d246c84c4cd69710b4062677a2c758cf9790b216cf4a9da3e9d253c8cbac8a9073b7b8459d50106631a245acbe3e94a31b3e268f)
(k 7 11 0x25438c4c6322a3a64e2a48eabdee45a0c5f893afcfb9984f9c49a98e2623c33c874794c10d3e4a9270fe532a46347cccf640458c9c445eefb1253b47d808a927e131f23e959f71717b4793e1d5531341bac9d93b8a9f620ccf2bcf620cfb44d0b2bd0f2121f56280bbd16f3))))
(br 95
(k 6 9 0x46c85a36f73cc79c04849134054622684ac5d645d1b50cf385cb43f9271d11622d6242d261d4937b9f424e16ed)
(k 7 12 0x20d6288bccd333c4b8b7699465e89f17aa37d8d321f1f2c4fb1465ebdc8992d51c552ae921224e3e59e160eaeb34cc324dee51854a56023dc498fb7b984890e70b1ef013e95f45c16ef741bec7bb4c3eb0c4a8fa8ba4ca3045b4d4a7db3e3a0964788da5c29a3cd6d311579913425a60add6831d669935899f609f44c4e168b23e1ac8b89a360d639a3e16122f77da8d7aa1))))
(br 141
(br 94
(br 83
(k 7 11 0x6b98c7312e5bd2b3ed1345bcc4251325e6a266878c8692629a9e4f754a162a53525e99c650b39b2c3a41b4fa57d4cc63a4950d67494e6604b4abbde630a7498d0e0fa9521cf73a43a632fb39aec57a629ea922066a2a67f25f192dc45a6a8f96f6f1d8a895e39c64658ad578e7354fcb7ac88b04d454d28f27e87548478e6cb26a872bc7f2862ea3)
(k 7 11 0x890e645adc1ad166b91eaf07f3587f6b82b513334244c542ed4b86ba24ed4fb4c284b72bcd67d876ab47b8eaaf47a8c3f8a51fca327e7a27c9794628d1e7f42e2a1cc7796a971314d4e215c9147a8c1a51248a7dda1471945deecb0fb35946489ee0fb0724a27e7aef21cfb4a88712e951f48b1fca922596bb))
(br 119
(k 7 11 0x1cc4aa3c9f07f2468b9e95ab10fe4ad2eed06953a3e2bcae9774c67aa745bcc2d4ad7691357484a7298bb4732ba98a4a84a773d53b4ca597e174c694385d2cb1266bfae8a776879a649f1524fb2c88a7639a9c9d9170a739a670b43d099886d88a567abb)
(br 124
(br 118
(k 6 10 0x28cd310e41d769796e698a908eb728c9f89a843f90e45a2626b1341c3abed5ead15a4988b479a64b8b12b53e8bb2c8a8ad1f4a35496e9283ac551d4e52569830cfb593a41f553132ee6aa7)
(k 7 13 0x7561ab52d26617f2d1e8a9c65272fd5a32c65934269971d23a2fcc315d9bbeea293ab4ff1509132e8e8f8950c6548fe8b8facb2fd1f968fb4543f87f47926c311649afd5ab12ba658714754a5255124a5fcb52abb0e99c92e55474d462a4dc56aa45aadce91f6999e6a2a6f1934d35ae89554469aa254627331a645ea3152de3aa7))
(br 139
(br 84
(k 7 12 0x473dc4c4f753df45d9437b9110a3c1c2e622c61213716e562b5d12a07352a3d9628d7e5854e29c3899653cc509368fb12a55d7e53aec22d6253a165db2cfb3d0f709ebb09ea7a88c328e2b1d1865d8a343c4fc2d972d14eed)
(br 133
(k 5 9 0x126af2eca326e51976a70811fc8e12dee7989892c8b51976bf047a549f5185f499ae54ce6cb)
(k 7 12 0x3b44a9773d4744787ba3c9f659d26b9090d74a9093ecf4f73a54e0cb5d884a554f3d2b52d08f27d96ed196f738cd4455ae4c48aa8d7e15c54e2a9308f84bb44452af76583eafd7727115569535795d5444a9162b48393ea3156b849df69304a93e2aa35f93d0abcf51d4aafd76768811e6519da4f20e20e95518bb7d81b51d27a558679d454e7f)))
(br 84
(k 7 13 0x27ad715a7524cbb2c442cfa1f6739e95a8aa3a4ec399d546bf3b4516664573a2cb3142519454fbae8d344497a22959e91f4f5da1bd3d8ea9c8c88b8e85f32c8f2fcda24cf75688f2eccb25c659768b3e8bdaa621d099e9b4889314267a8e9f45f979999317ba3ead53844d1e2b47d53c25db350c3588bb3dd4222a992bf3330d961f7153dd5a1ef9d25e989627ba6b5d2233d2bf1d539db2b)
(k 7 12 0x89ac42c4fe37a4c9734c8f8eb465624bc6bc451d3fb0c6b2621fd42b72324655a51e7a69831cc63aa71322af5d888510b798a663a87a5abb2a21fe2251dda6993d0e942d7e3a22c42eba42c8493b52cf54e449b4748e94f5133de771d13b698c632ca314ed340ab4284c656bb66a9f))))))
(br 127
(br 138
(br 94
(k 7 10 0x44c2dcd622516d31f64e54ebb14b5d9ee1fe4e699134fb2c0ed014c5a61be32166167da4eb308b1a5a641c8f44d4244d1f538218df3b42d664c5f60833b52d372629189f85a4f490fe69a4685a3293d4d96a3)
(k 6 10 0x61a9d071aefb27228c37c752a21c91a7685a8d5a488a31473b1ee53d470b49d113ee7eb32461ac7f6596a61a6634ca72a45050aa149cbf768a4c45398e8a930cc1b2c4ee325491343a8d5af9))
(k 7 12 0x17a89146ed2ec51a32768a32cf3f85a3e42cef89cb457880a667b15a8b6190169a162f49528d7628d0149c9797691be44594e14e165dcad962c44e5db5b20265a56431daa70e995a46bb1165d46f5187511ebd7493b58c2d670f2722648ca54bb958b51527d0ea1432d9f63250e228fd74ed2169c89fa1e7da4c756618495c0442cd3a4ce4599394c95328cbb53c657af7))
(br 71
(br 117
(br 139
(k 6 11 0x32d0b49c40b3c3e551588b3859450a9659f5ee8fd748c849a56a31d0fe4c64e102b3858998b398a6a888b4b0a951d54cf45bd6249c7f679614ad137b96124b1314c934de16ad15a59a6a2cd52ed)
(br 124
(k 6 9 0x32c84a233d0e31f23a0f61e8fa4e54927296631fca956c045fa5e476022875387865ccd4549e26ed113569424f8ed425465a9a6cf)
(k 7 14 0x101226ed4748ea5ef74eca1898d4cea9da4f0b2663f9ee85845d75628f85f90ead7688514a459b51d3b4548bf44ccf20c5f504c245ab53e2a484c04a0bdd3b286496770b47c89a1e50e3e97bb56661cd42b4a9808afa5aaec0450626ed13333226f7232cfa98bfa5e67c4d1f23e7b9da92c3e8b2b)))
(br 105
(br 149
(k 7 10 0x1d30b21680cb485bdd1112a204f92f56a99c547b87f272f749e1627a769f25ead62a83876a5a7497a8108acec8696ab4c387d4c9693580880acca72a4fa29c54e168adc449cbe3eb3d5a10b0f4052733c4f90a54c55da0570f25f1544d7b45)
(br 119
(k 5 7 0x4bc6599e8fc9c9ec3d0714e76a5a33c84bb68b13)
(br 124
(k 5 9 0x3b4618bd21d96a5a771517a9daa70f1095399e358bd8a83ad14658cb4ee5f0943d2776c4d07)
(k 7 11 0x12d2471549c5a996f714e0da7d2553225a6d244a34eceb0b12e22c87539ee499965751d4b47ba141cd4e950da3dcb63d91687ab53e4050943d2714bb8bdd1f24e8f947b08a7a2d279dc2d673526e899197b8cb44c51cde1242e1e2cd0b16127e1667c9c85a8b151670f41e921664594641c2c399ac5b25e4564628cf785b2ea6bd))))
(br 123
(br 89
(k 7 9 0x514a2891cd4b74b1275862e97893cd51d89b2c23b2f49e92263615162efb2268aa02568aec5ced0b639af4b5a9cac1527da493d08ead26aed1f4ea4d4a1945b0cc448c762e4e52b0e629c8f3549d7b0b)
(k 7 11 0xc220c56a63438b88e95f1749c2c8ca3a245062b4b0d753d52d154762e5ebec8ea2a18c33e1631cf51d0935a8ed51a32818b89dd4c3e93731cd4988529347db0c5d520f654d352dc4c54ce24ae16731fca916a4ad4e630de49d3b31919204978ba8d7acb))
(br 135
(k 7 13 0x22e51c2c458a710b9123e53cec8b89845c76a04b69347e565254353c938be25a2c48a8c3bcceaf85acc59895162af22e56c308ba4e1629c5e941c889e9daa79dc4c4b9268fcac5e8913a4ea3a486499da45c7d5889151c2d663bc2b8fe8b0fa3e4fe769172b6193d12a54854ac4a724e7a7d0ea51d1353af59745)
(br 138
(k 7 12 0x48c8597193d4c3f8b35792e3b5114764f2b1f632d521db5393a3a4942d5660970753d4665d4d3747617170fba589bc66664b89d8fb9bab51d5191324afb93be457a4e2bc44c9d661c4256a727658fe52c54e268bb2cfb26e548baa276fa99258bc2d46bd)
(k 7 12 0x28d1f146c30ed59946152a33bd3526b01a5c4c808bd4f49790191d5d46cb027875a5acd5e2cf3545ca958c2bd7a8bd2d470b3ec4047b898a1bb498c053d3bc7f658cb2aea9cd4a7a7b17859f72710a5491313d28e17535e935152fb0e291b2df252cabc2cc3127388a754a329a97acb8b87b22c4ed6243b2ddf33))))))
(br 64
(br 169
(br 138
(k 7 10 0x1f68522e34ca976a9c5181fc9a69a9e7a9508751af42bdf6465464382daa48b1fd8628ca727da6ad12634c879352a42d6a0b64d254d328e5a16a2f95f0b146d376833abca312651a1c9f56885a32af21cb734c539bd7ab3)
(br 132
(k 7 11 0x2164a87d58946d70a933d2669841abcd335d46126ed3dd86ad12a45c7f4988b9bc929fd2715a5eb3ca951851c2c9ea6a77ac4ed4fb2c5192a4985eabc9f4f51f4c5ee43c42a7ca3588a326aaf3bc8ba7ddab32663be969d91f69857accd345854a8cd324e162f48b1fdf61fc91a1654a2ea334c97bdd96a7)
(k 7 10 0x51cb4999450a367be62e4d60e4b4ed26a93b3e262bc5eb5cbf22e9295e8cace16eb0fe33c95c9c93aa2a2c5e16515171518b9a72571728e175d0735390e51af632f713e2269334ca322d5a0fa56a4ca322dae28cc3232d3538ed1627693d2f49985c9454ada5ec649e92b42d628f8b128ce976cb5670f)))
(br 162
(br 138
(k 6 9 0x3cc53be5494e4e922e34c389d54e2d4749470b59906ed0d642cb20e69553af44593b49d663eca92af0b34d2f9f8a72bcc32cc97a4e5649cabc2e2ead)
(br 132
(k 7 11 0x871e67d53996bd2fa2fb17bc9799aab421c25598250922e9f54e3dc27a9cb74a8a922685a87174d4ef569d447ece47e7e585f242c93152a78bcf44c67a22e93244953bc2daa4fa2f26133ca356ac454937107173bd5a30c54a46d342d4e44c8bc2ca9226d325a8fa5eef598ae9319ac8c4ba16a1c5d96ed)
(k 7 10 0x24c59cb43a4cf96c4c3f8cf8c8cf1f2ed4f53947e2622e33d3ead1325193e4a926b385bac9789cc9c95c5e164d5171666d15a7d0fb3aaf632f71351a67756895779191a68c9f48cba4619a73153851cb44a94ebd1b48c8b130e62ad14e4592e779527d6589125c5f0ad8cbdc369ee9ea4c85ada12f319ea9c5bcfa27d5ab126a92a9274bb5670f)))
(k 7 11 0xe90e989cb42f6168c9f232c39cb54b8bbac2565ed749fce616f725a4b535ac853d7467cb47b92d12e34ea21642d972d282939f277ab56227d1345d2d2a5274e5da095b0a66f923eef4fc28d9675a17179ec248b845b5c2f54e1fd5aaf2ddf6266af3dd86186ad0b595a9da65f93b1d493ab4bf10ea9116545f71715e7daf54715)))
(br 57
(br 155
(k 7 13 0x46427e17270752c6662c6162544ad7451af60245c99b2cb4c2cfb0b17c9df279e90b32ddb090e94f8c37c996549464490b1f6a349c5be2ecb20ed34a8abc2cfb5e97f1519634d3e29c53bec9db2d521528cb2d7af716230d4245ced659ee196a36789520276a66a95fa16eb)
(br 94
(k 6 10 0x4c459bac37bdca710b2fe954956622e9577879c5d2548c8cbec95538ef4952f65c24548e210641598a92128c9054e14f4f4acfb5089f0fe98b2c85a4eb306f92bed2b15)
(k 7 11 0x10b42517142189f24047dc5ca8a627dc5477c245f9df114acf44f6168891133d012fd0b7584cacc88888c0475aea55ee464809654052b5d11788cf6126d2322570b938cb2fc9eacc9342dd64944961697d753d266406ba3bd0b50e7b17848125014cd748ba222fc3aaccb1aea55ee7d0e2538853ecbf32ca98a895a4692ace167794342cfb3ac849eeb33bca1a1677b2e2eed)))
(k 7 13 0x26b1313e419970b19e1ad4e27d2734cc33f95e35c9e92369a9cc32bc952fd1622e1b5533d19e21d4ebd2c547091a634ca318651cd55210ea35ea56f70d37c93e5f834cfe41a5485a8c8513b49cb77ca16699767b150a528df22033d4a95e40498a12bf32cb1548870d6d732d7aeb)))))))
(br 132
(br 99
(br 86
(br 88
(k 6 8 0x35a8cfb0c6b33acc30875193e4a94f4b9543f91529546575162e447906a34b889a2c971164be7683495665143fcbd3311797a3735455d661)
(br 48
(k 7 12 0x2671f49c9b50c4d92550d664e63f0b46cfb1118f88aa66d346c5063eeb7691526aeb808a8cec2848f9db4c47bac9b67cbc85841bacfe42ddabf14a7592e8a92f0d735809514cc7995197a4b6f4540e30d69a166366a88aa33949d9f1326e26f2f42e8a1139dc7d199c8fb50cb342e524e51316675d0e6af7)
(br 103
(k 6 9 0x47cf32663ee22f707b26e7612f3b798d325dd72f23e2cc9b8592779a8ca2a22a8a021b4a11427526b5126e72938f325e6d2d62b13)
(k 7 11 0x12f75c7d2745d0b1df1b1024c49d8bd21cdaf79c8eb4b9134bd358089515485a5e9dbdd013cd138a9ac7d9a62169512a3ae3f15ac93b0838fbac75b0d431def3978f307dc55e67b22d7e15269906eb30c61bedee7f1da8588ac2d1f4a8a91521e5023ae62ed15b799d7019792702b939524bc2d158982166d88c544c4a136ce5430a37d8eb1ed06898a13ed0b59aa5ee75))))
(br 121
(k 7 13 0x5da94a94a4b11de24e264a9015197612225eda86a3562b906b26ecf24e5e5d5294a9f68a88099f375196d11a615888d4a5014550d17a51926cf89a8423a720a926a945eeea5c64a9596889abb393e96709c9d617134fccf13b67cbc30a4a47ac51a0f69333c4aac61ab311522aa5284fe254b32a4a55891506b1b15f0b4982e9f48a93b85a361ee668d43576bf)
(br 81
(k 7 12 0x12932ec249d485c45251722cd0b26e5a4bc59a44712c61a88a948d89b216b346ceaed0915d95e44d9e2a430858bee2a8fbe45db3c7b8afb69b54256485a4b3944457d0d2f1117b9620d73967c4d6642c16c6cfb24a4462e9daed7e8d11f97a665d6165d92f0f63aa6ca18d835c04f727220ca9cbd42cf899f65f8bb17644d9e611e64abd)
(k 7 12 0x8da169517e8fa5e998bf2a6fa8d0fb4a859ca5174549b30c47d13759364a6177d468b32c43be764eccf2c6167ccb49496254cc29a99e8d0a16993680af64a142951862a49b8f9de99cbc49afc86c4c61a1ab18da3c5796242cbb3acfb50858bec7bc2d3b599362d30d252b4939758a126e2a30a34b53e485af626244a1093549ec859f6899b4619a689a5c619f689bacae8974453b24a4a37acd2ab7))))
(br 134
(br 93
(br 131
(k 7 12 0x12d0f24ad043ca5ab11622c5963d9425b9521dea1cc5321d44d94aa9389fc548a950d4a26d7a28471468b72a49b4aa8c4a93d28a82588c327c4c90ea904f94a829538ad44c57e286bfb08ef2534353eea1e7679c8c2a5b411db314d69691)
(k 7 10 0x4c52327aa5c9c6992993a3f39012b6d4dc8d6e277273dc2c5319ec3d97431411635b968a0cf4a18b3a5ca5358b9670959fbec8795eb30fe87a9ccb15e4a8fe255329f942bf91bcc8b88e4fdf625d15658fb45d3f5389b8f85acc44cbb51f778a70f6953bd7f1b))
(br 105
(br 86
(k 7 12 0x40dc4adcd54113b26a9ca4e87d6d9e7ba8261226227414b8cb0eb2f9191b9889ca632f67bb42d6760b397d65429893b3cc9d850dec9e196f3459672fa0c549196fa0a2656ccf9caa61463fa3e9b9d87f3cc6d22a98cbe9729)
(br 156
(k 6 10 0x141252ada9cb8942cf03b6bf418fa5289d2c1431597a1ef311f538a3769132d477bcd9e57cb929def3b029e5ef94ed59769534ee2b1b)
(k 7 13 0xbd4c4a10fe53ceccf028cbf0214eb728c919881867aa1514978a79dcc4937511f2b69192767a8cadbccef9792d14f4b83854e5eed47e367b84faf42cd4e4bd237694a49dee4965d843aa529d99e246ed454b96592714f57053ceca23aa532f5b93d4a60e0cfb0ca483cf497c550f79897a2b4522b3111597cf63671)))
(br 87
(k 7 11 0x50c26ca75065e56acc52c59bb541568f707bad99f299c92308b87a4f5b1529b97c4c4fcb333d4314e3fc1e5291824cf636ca4a98a959bdc4a4739fb3e5efb25e4d4549375716641cb99fa4e520e29b2dca94662a28491d5cb0cfd9e0c2a5a0489a2cef2a562f305c50250a8d1376854e735f2731949e2a25e973e535295631b)
(br 90
(k 7 13 0x48ccf1f7151468a93b7bb2c7b9439499e16699769447b8494e4a9128cb27e59a0e93246cf0a95196679a9e5213b30d1aad2ce2a1868d2a4ef49c9c9de5564ecb76a0424ca75996e7b84ba4e3fbb43b532f745596910c39485f5965b9fe2a46cf332d4e22ca3679130fe8db0c4b946459ee4edde48e4e67b2dda7119625d2a4d8ca1e6a30954dadc23d2e83b0ccf0a38398952a2a67b2ce2b1)
(k 6 10 0x16e912f6c344c59539488fe8aa1e58b2c59ab633e72618aea732f49d294ed157d93924f2f0e24bd2e54a1e3192f43d674314a45eb64d59e8aced96a3)))))
(br 94
(br 93
(k 7 11 0xb709b4abccb088790662cb146a8943250b329e7213253ce72342c51c7e4a77898922cf3bc956593f10f333ac27e5551a7a5a9960f292468394a28c914d883d2c4d9df314a81ce7a1cca354c83315384888d53a8c2aa55431b)
(br 105
(br 169
(k 7 15 0x2cc9b2548b1234d848d0e37cbd25405661ae0e4f88aa6e36990a135877122514a9667badc9ba0e75a361871dc1d363dc57a5e8fca47699e80a0566a30d72727585891cbd1b769377ba0e42c8b26d9e1ad07809528f035922ed4051e7792f25f2342d073f88f454b37b93ecb)
(k 7 11 0x122cb2731b0c31513947a0ecf13d46eba204a108f67ae51b9c8ed152a10da7b99e812e465a0e59a27011365ca366127d5b3524a839312b4cb11e9894256c6dda44c59c9489ab5073cc8992e39a6d9eef))
(br 117
(br 103
(k 6 8 0x89abc57e5e991355ca6ef32fc5093f495355f8b3c4d1f1cc166ce50a3f374da8c2b66a2449ba8d36cb)
(k 7 15 0xdb0f0ad898b351abd1f0af49546548929845ca5239a8c40ad49735c041394c6a69b2fd3206b4d8f2af17ea95688993583a72b32fc89d0ca91671f46d462b4218a32ba6d964a4a194689c6d6eed1295994389a6e2dd7e2a5968fbdc25d362b4a19469b35d5e28d6e4d50b47c85c95073cc279531b237155f84d65f230a376c6d0f3dd967f))
(br 87
(k 7 13 0x1294d47995a1f7618d97351144478a745883a46a7454cf7987699e44c923fa1e614d9ee14f3f41c5691e7d9b42cb3c546f28ca367dc554622c4798ca995a47a3494bbc44dda9b25218430ab6727986b28e4b0b59a049786b13951a0e79a0476a3d665f8859da8123d1b27e33e2645d463f97e4d4d90b1f68304bc4dda67a6c42dda359eeb35ca449fa6a45e264d525859520c251ae5e701)
(k 7 12 0x11525efb1662055a0e6fb97867c4c42e46b39c88cd85415141b5154790b678ff531199ccd596a307d35cf34588d11a4aadd46264f31da1ce02b74d853a5d0b08223502a33dc51a7292c9d6622a914944d99e4c54ea08d71725e6794e42d273dca94790e4d831a465133cff5309ec6d277689925d9e25e8f80bbd96b5)))))
(br 124
(br 93
(k 6 11 0x4c4778ed65c5d23444a7c94fb1621672d5860e889e64b64a8f8871d4a9a0e5063e859eae4a2942929365fa6a2149ac1ca1b2c4292aef29ddb1b)
(br 105
(k 6 8 0x32cbec6c5488126f1b8a84ee272f0a530c967aa70e65a91128d66509274952d5cb3c23d2f91867a044bd6acb89a4e4bc97a77134c636ed)
(br 117
(k 7 13 0xa935cb3117979534dd175793e8f8cb54d1b47c9192f8da4b373fc5422b452268fdf51a2e53747e5a234a922e45f2298a14263534cd1e5cc451f9e84f25d5ab11422d49bce5025c93510f9ea8689a3f2f4e5465c56e4cca1a5f2326317658a998c9a92f2866eaf30c4d6869b98398b2e36ed0b0cbc508a142ac5462a68ba6d5e21428c9e8aa055a5a8569372f3cd252fd72cf)
(k 7 12 0x59c7c98872a8b3cb6a5a65ac4204ba316b346d1a96c544389b29e46455418993144d236581fd96812c51f25e77cc63693bb48a8a720f2361846ac4a73b45894e5159e4d94b1372f76a046789b76ae62626d5b3bc592cc4f54f61136a5962b97994b0819fcf440c54358ad4d64a91a2b3349df65149cab457df62fd2f9b8ad89c549b8a16194551bb636af))))
(br 119
(br 93
(k 7 11 0x4aa167b2cc1e53d3e94b29ca107f79a66a1afd1a0e67b0e6b341d334a9db2916a5292a5893d8884d27a33e5293a35e645d3d22e96cd60e8fae40f2972961628b71123352851a28483d2cb17693f1524bac421e7b9f94b112d2295528796a9acc67b1b)
(br 105
(k 7 11 0x17256ca444d1e568b34c65e7993d4a60e252ad0a588a633d8da9c4ed664b9e64dd2983c044e6b654cad59a6265bb4369e68386d8892f47d0709197a23135992744d115a89b10294c4ca5ac2794055acf)
(k 7 11 0x24d9ef344c52a0ec32269f89b878e6b349c9d88f19e28aed24d2f17998b38797112eed2c64ecb1e623c4bc2d962c455d969776c6c4f60e92824e52b31619695b94a6707898b526680d1493ae42267bad84fa596329798f3287690f34f6533f2952521e4c90f96a328b849a352d0eaad94ace1625c29e7a4dc2cad8a72c52e9fbce36af)))
(br 139
(br 93
(k 7 12 0x48cb3a66a1b2c48cae25cbf06b46acde660cac9514accd3d53d23267438389e9f4ed255972927a235662549acf52d65894a836d3133d4d60e5b4254f242cf622b92762fc27d4e5fcf6b62a49abb499cf60e41c54cf6871b)
(br 117
(br 101
(k 6 9 0x16a45ac49791eed116cf1da488855c94a33d5a59cd47b881569662b4b176c649e9152a26d4996d1164faba7d5895aa9)
(k 7 10 0x135027ab5032f1722d4a949850ac5159b8ad1a72d65e81142a98fb0c9e89b9788f4bc9ebcd3789823d368aa04a983abc4688f26d377688f2a49f2b6418819ba8d620e28f46d2915397cdd5e574b6d4c8f25e679273756b5c5167a1ce528f847c7c5aca5264a5350a95a8d739a332f7685cd6c2a6a29ac45ee44e16b3))
(br 87
(k 7 10 0x1010d7070f7a195b4dd4341e66c308f888a315a56d6663358b31672f459434bc888678399f4b4dc4c5488f59c2c4097e6b847a0c9fa043a9515aace164f42ea5cb34d823cea49c4c91a5297a9cd74cd16f320e2fcd726a9bad8a3115859da359b89aa8c28c6b372ba544da54cf54f1b)
(k 7 12 0xb342c5b52236b2c0e5666188b88a5e1b46795a812a4b907e67acc67842bb5664c4da135528aa3d96a325e498ed06d34c54359154d94ef342dae1ee6b11b6b9727f2c44791b3f92687a6d8647d6d0e649d0c67c9c3788b4994ef32524052779c2d6623c970b320497479318788167c2cc28974aa6c76a2a4b6e2408ed9ec9c11f3d0dead4999526ea558aa596b5))))
(br 154
(br 84
(k 7 11 0x43d574bc1b67b1b3cc579964ed718d9e78925e405e654458b2cf39b93d2aef341e52a99292526d23475bb44ee7a3addb898da141b440cb6528d86d41ca1c6d2f76ce4989319ba8a2c45fd753d8d99129d6d2ca83a261b6373d94c44286a2988bf1fc9ca4680abe5234c3da4c20bb52f05f9ed5e41da7010daa7143369d665966f740889a4c40942ed15e9dbdcb6923759ee69c04519074ecda3da9d1ead)
(br 79
(k 7 9 0x44c46a26211622fd462947d5d9c41367a4691f253dc1b67a3dcfa2ed1a67c44445ee2fd5375a0e284d726d5e5d876abcbfa7abb2fe368519650ccf0c26784f40972eb51836c4c30a055e10131a3c51b3da6ad)
(k 7 11 0x1ef391a6ad41d250a12b59eaf10b5190129ecf6995e8f1da19697a8c40bcd0a2362244c23c04b1002c4d5e7ba728156d1480867a1685369390bb8388757a1511468cb28ddab90bb468fa2e46114676a4479a85119c81eeda559287ba8c379d6478f75f9e683113759a70727a1b50103259468fa76abd0a1512c882508da5b602af11141d5e2ab4d5b29)))
(br 84
(br 141
(k 6 9 0x7116aa37687158b5c5d932578c3568fa135629b17d22238ac5d6134715dafc578c38390f2bd325b8ed11abb51861a055aa7)
(k 7 12 0x12327b111e67dcbc3dca79c89b3ed2397a0e08391d0cacbce8a810eb9c8af2e2bf858654f623372624c56188a0e2dcf326475c1eda1ef1141c2cb119786d518b583bec1f473889470b9e828ec3392c2a7a6ef341e5a48c83badda266af22af742c5b28c9b14b918af85a5e8395d5b29))
(k 7 14 0x2872f07d91c4491c944c9275a94f2d4eb495468392342ca75784dbcd4342e8a8116a2b28d214ad092d151a569da5a90a45b8888c2d272dcda49d0b1365161691a0eaf3dc3e91aeb3b502126539dab520e85bac4ca4a88aed2b292322029b49d0b12ab72c65a44493bcc4aa230b9ea4a1327727c42932b510eaf1eebb4682665f1942c3aadddab9)))))))))
(br 138
(br 99
(br 86
(br 48
(br 137
(k 6 12 0x112cec643ee7215efb30e5292a668ea844ed2945ac497c044ee9226e74bec5a9872bced4454e7292a5f41)
(k 7 13 0x11aa33acc314630c7bd252595825a8c2be5e2f9d2d32228db0e6e8f15345852c2d4642de6bf1273cd162dca1618579c461a4f374947b4ed46fb139a88e92f8f34e4479632ba483aafc2055ea32c64a1e72f49602b322e4ecf769986404f77587991669cbc8b88b86ba4459d6f7958a9ce44a6a2e90bb11494b17da0c808eb43480a04ba216b319f3747d015194920d173edd29b))
(br 84
(k 5 9 0x7ba047b8284a6f77d887378a31f6717693940494cbd867517e3dd062229b3dd867f)
(br 90
(k 6 11 0x7dadc2fa2c89a7c971d289887a2680a22d32f828902469ac409f67f6190e8f25e16c44a3d0288a02b30628091f1fce29b)
(br 54
(k 7 12 0x2cd0b26644d465f879c2d666f079a54713d88916ef7254874188714c75518d6fb02ba055e204be3797a3ec89c2cd318cf32dc873585f92b0b44d0134cea2bc75a0c999e6fb2fcfe8b25e88a3679895050c4d1e45a256e444953f90ec3)
(k 7 12 0xf30af7da0c3de32b30877da8c99a724fc2c599d68da1689a6ca391392b4c519362cca326e4a204b128d1b768b11eca3142830873aa6df629099bed0626ef944d462bc81598ed25681699bc3785f128812b8552bc5929512092b12245096417c9281358f926c43a26591c418a0cea8b09b4086710e5176823e3231588b2508b1142592551226efb2cd134e5eec3)))))
(br 116
(br 90
(k 6 8 0x619ac619e6fb086abde62dc89d44af6191110e9f69a3c4bc915792ab31534c51b768769c51a86a269b)
(br 74
(k 6 10 0x2044edf659ac4ae8b3a89772d474a14443f91d2b28d1d542389b47d841bcced26d6e26c999457608f4f494ed3ec95c5d6691)
(k 7 11 0xb32ba6c28d1e0ad6623c3b632b34742bdda8ea269b489512325d1a71d50a1446d461861b4c293579f64f8af2268b4351715e4dd062bc9389a3ec30da409f29cbed4230c76bed362bc46e2ef306151bec9b5f94b21e2262e93bcc929e67b90d3dc838bcac1d95b28cf723e2efb0c29c88b97a3a4889196c4d668d)))
(br 95
(k 7 10 0x26df622e911d616898930fefb3ac8b8af48a670b4051f251f649c8f498938988b0bb251f25ce63173ed471b10b0c33325257e66fb2551b112164bd1342e4a99a225491b10e57d6c4451b4f434838b97543445d1b9493f99a628d2f5f6f3)
(br 89
(br 136
(k 5 7 0xa949d2b1532f34c2c6562565e25494a5f4512331bea347da571d)
(k 7 12 0x20ca109146c4c11f7594826a1489ce4eb2f23e7d88b898469361647c9dc4e5ea3282988939791910b2ea5448a5680a26852a4aca5eb59686d17498ce61a1268b45cc31518ca525d15b7c975948fb98a144b6262d65e51ce51af32a242c4ac04b1428a09d45a93442c45a26825d48845a848108a5648142a8cc88a3ac9849f88342922b152495468a32c41351a0ad2a8512a2556e4fd469134ddb25))
(br 80
(br 94
(k 5 8 0x1e7173ecb75048093144e3644de7750a3998f73cd173922644de65d843518b722685a8cc325)
(k 7 11 0x174a51ee5065e8522e45e564c5f71108f2dd2a444b71864d9471b2571342c7417de65042edd52b0d2623e65e26223e564a6271b0fb419518992af3ba88b1e615f0d51a3afb106518b8c3626c39c9174cc99becf34e44392b2b1623dee25c5f2988fb5492b7d476223e467976565628528a3e5715655e5b984c31f244cb130ca342db64a8d))
(k 7 9 0xfb0fe8fc6c6191b47a2269d2c618b51128d8896e2d4c3446372f1f62ec9316ac35b8c388a545a8b505d5796b254788d2551d1d4225223eca89acc2bd4356f132223b49795c61cde3622457b3cc34062622d1f23f1b4fc44abdf6a3))))))
(br 105
(br 134
(br 160
(k 7 10 0x499852f65e16b3b48c5e96af3c49c4539692f68f82bc8d1fb3a8d4b798f31163506b3693f22cf2a330a5eca726d025984f05a4d9e77b459865ead2f22b4bd3890f2b56921e2f52db890e50a8cc21e4c894e89a04115025e9c56b39)
(k 7 11 0x11b4a4124129c5460ff1073b4a546ad30ce446ba4799818c825f5953986769b5d264c9fdd476987c8cbe5229c46b0e72a10a3175862555a42c94bcd3b539da25f4f08b56bb4528816298d5145125f0f5a55aa73c89cd3c46ad2a2a1e4aa9c8d9e6c35490b0a39cced593124e421ab6b32f4a56b31))
(br 124
(br 141
(k 6 9 0x1da1256b2b2f656474ad533496568f11a26ddab886d515254ed3950c4c5d8e94456acb26e4e52f4ad37a8895b886d509e6a7)
(k 7 11 0x87a8cb72729794f74a2253d968f1e6658e9202f3958a73b49ec054112b42952a112fb3c451e4f446bcca8bb53940d1465881286722bcb8cf44f5425ece447cbe46938af20476d45d20d73d30e23371da388ed8c8b3a08bd32c61a8cb54ce724f438d042c8b742a84bd92843d2e22ff))
(br 94
(k 7 13 0xa30ad5198489c6cf341cb507197856aa72f94832c9b38ad495a929ba36ed9c9e61e4566726192d44062993691b2a72f147259482b27f92a9e9998672a125e45946625da264cb11e65ab465a7c209d6b30ed56966a33c8229164bd0ec55482060eb308b7f91e518fecb0ce87a0e254a29b5acc44dea611f539285d5033f26659e522d51e4ad4e0e979e7412664766e4c5497f847a6ca32642773d7f9864b01)
(br 149
(br 84
(k 6 10 0x10f21f53102ed41c43c7ba66a6a2cbcbfbcd1d0ad899138395154c7596a8d97ca4948ceca51d89c6c46c49a3e969e85927a851c48f3150f11)
(k 7 11 0xeb1daa109974a045b94b1d35115b01478b71ef2f41ce940a235316a7b85b54b7bcbc30c9507acca41ef454de722845ba053774a221e42050a5a8f33908b36a1e4c56ae915b114797115a9ec46369f16e5a92946c8f2b48da0e81a888fba5293cc39a523fa15424bcf316a74840cbe0e3cd4c2d65e76ca4b5c6e622b37f1329d9e72541e0295))
(k 7 10 0xc52722b60e831da5692a49b5c2649a27d6a3155a9b14626e5e52e0e1e5111328747e36a716a4a5324a4a995320cc5d22d44ccb47fc8d1d9c8ed25aa3d464a5b55d4f493bfd1d52e2242d6729e216a32b73941ea6810a988a0f2927a4ecb7c95462cf414c65e2660e88bfe7eb3)))))
(br 93
(br 134
(br 116
(k 5 7 0x1647114a0c6529ea72a124e2fe32256925c4ed9c981968ed2d65291)
(k 7 16 0x2a41263294a4445e57310f23165a5fd04a38919fb3a4c81329f2fd4f52ec70b2dc3894b4ccfd0f9881e54b988a35a65b0ba0c1c48858974969c5f21f650dd4719488593c87a7eb718b1f466824ec5fc1c658f30f3ec85c5c599373f98bcc93838a44b18c96332c659179dafd5b4acfb98a3f1b25a6583c96a51ceca288b3c93f51c2c6298785aa6624ec8fd9c62a834b19653bdd225ec54bdc53a8d4339))
(br 141
(br 94
(k 5 9 0x7fc7d2b32c94bec1f7533189b32ce6798ff22e659074d9c547311ee91053a65ee4a89147d46a1)
(br 124
(k 6 11 0x5444aa4a8ca84c55249283fd7d3f45e569b13f46985748a1aca9c7692d7fb2ca495b96a76bf27e36a671f)
(k 7 11 0x3ec41c9a9b262a5a7a41d1f5191976a9c98a7a8eafc4c9318ea221e45390e7123a9b2c4a15488ee3d3f137112922d526a998699a5b5f16b1f4acac23afe293314fd3d7d93f0e69f949afcc60e54461cfc1fd467b895a59e75f5389120e731328b0ca26aa41373152a545089121c83aa673989b57f17)))
(br 127
(k 6 9 0x53a8c3ed4f111479e9da8ec1c51a2248ca965a76838a7133254445492d1ee17079facc92933282fb5194b23f338897f1193b6af2343d2565be4999019294716798a4b3b48d967d828e173f4ce0ebd)
(br 148
(k 7 11 0x32c21c44f31b485a4a7981d8883ee173f4ce0e2dc2dddae912667a7f07444b195a542152a41c83962579691d146a12c44190792a7279a443c8732bedb114692b10750a349b76acc45d961b459c2de645d2b131ac8a15197f3f2c60e142166fa5788aa445d964fe4a5b89142c42d47073dcaebd)
(k 7 10 0x791435d3e44595142a54889427c92a548cb3a48599711316ba6d262958f94ad36548f9152f35f85fa4f11133255988b2a4951ac37acd968d16e28e4a2cd963e4a1245d2ed16e26c9192892cc491658a726c95245e6bd)))))
(br 117
(br 124
(br 141
(k 6 10 0x1390955b838ac55e16aaf97cac45d5f370bd978c6244af9e64da0457e5e8f57c4c4ed1e1953e4645ecae5e9bb2c2b5162864a7dafd1f)
(k 7 11 0x2a65ecb2dd2528cbf08d79879929da9ca042c67a32d257692a0e3892ab114cd394951a8f196518a8ab4b713b5997e89cbc5fc95022b51316689a732f11735986cb0d691a5e93c4448e322b64e9e96f2547d4c44cb7545411f6a0a8e720ada8bb4b187126d4665c5c51a2e5ed065e504bf24f2d2ce8babe4b37))
(br 139
(k 7 11 0x40c941124795ab3929975320e97cdc2ce5e79ab6928a9147251972f13e58d1f07a98a39b8c515151b5c7b98acb4be37311f655d9632e5e798af25f415460e244b54bcaf92ca4a2a363f8d70b546cba9b28a32c6d8daa67a30c4aea31b4a4a89424c51f495664dd151a2bc59d14a4c6d5b11)
(br 149
(k 7 14 0xcf061a8647394948f95ef32da928b1df4ed98a732f2021ef391db0716e232871bd664d99e57cbd0216a932462a65ef71fc59abd3333d1f5324a57a0e44d3997cdc26d1a4bdda23cbccbd5257caf8ed8994b7ba4a88cbd6608123c5759a355e6787badccb25f074957b2912612a939793e2229f0a9498e72f5b9ae8f8ad20e9561899ca49ec455f1b)
(k 7 12 0x2bb272ae83828cc25aa049192a23531e683a7693ca446c5f92ab74590f0aabf46c8d8b7408e2af4d8a141c18d5e22d9e9b2829786192a36bf5193e5044acc501202578671ce1725599551528d95c7b9cd9641cd6c9499a4a73226599ae2830b54527929254a44dcdd3383a04f32623ed7e26c89ce55f1b27e92bd))))
(br 123
(br 81
(k 7 11 0x444bf3ec2862623e3655c45d4d1b659f6bd1524b52932e262772915a53ce44ab2e16619297d9312633b2b70b8dc349795b2b657ea71b5f8c35145fa7b1b7d929092436e6b3a9f3b3ec9395747a5e9dc6d968fc5ca0a529395b9192948d277d8a9a6255e52e91fe49e931129f3985a5eb3)
(br 101
(k 7 10 0x10ee946c9392618a6330d171713259e26bd0955886324e8b98913a0c344ad1a4ad8a85a22b313255ede273514049ba367dd257a25e8f1231b2e24c5392b69f299598649ca4ca44b491a9a17314062e0b5ab9278da169ccc61aa9)
(k 7 11 0x1d49957c349ccad170e90d28b5b89127244d1641add5215b2b2564a5171b22ee94455efb0f61fdf62531346d2f868a92624b6b71b4be2ec3094aa4af1298ca64b7958a590aad10d3a9314c889b0ced3ed5a56cff42aa67222648a628f4349490b4a6928b989252265028595abdd24c51f16aa2c8c5494994c2e22b3)))
(k 7 13 0xc5459464e616b3226a70a892b2b61a1651ca724d2b47c4a9d30b59a3c1272b478a917a8bbcd4e1f25ea3d3622f0b4ac5258a76a562bd25859268f0f34e51a105525f58a50616815989d97a7ccac98967171162225d9e83caccf9468735e9228f65d148989b4ed664fe162771365bfc4c9d26192f918b115f97d0626162f94e4458c55992a53d04ad79822d8b412c53149d970d))))))
(br 90
(br 123
(br 136
(k 7 14 0x1945167a8e857516527f8ad4f4b08626faad4f6968ea3c8e93da2ae692b32ca255662a459d4480a5230d155a26f498eb1c8f9335c9438d8b949c8f31c50cbb3d0ae0851e27eb923d6663a368b1711e286fb3f9311971b5488fb4c34e928f0618baa5667f8eb23cfb2a449acd0b63d74a49a69f9f6858fb42c54a4ecb9880bd0d370179388f8d98e8bcc4a194b1670b98ca6d24f48b91f9e98958a368b0d)
(br 116
(k 6 11 0x50442c9159d44959fe31e264792b2269118a8ba274159cb42e263a765da372b878a30fefb8b92945e173125a525625a43fd0c44b4d0ba0a530d)
(br 101
(br 134
(k 6 11 0x912c2a1cb45a4e255d615983b967434bd0445d2dc4abea58a0a772b2bb173b686858978c6a925d2b2ec54a2e36948ff45c266bb2f4a64f31)
(k 7 12 0x161a8c4ca8a028790b12d516531359d248792f809512670b949fe8d85f19e7fc3d1d42e632b25e5c8a9a5e8d2a6a949e7a314b0c7543a081ad0ca8baca29274795197a16b311329671a1a4e1f616cf9495155c50ea63149742d3349e8a516c28102fa9e1e43c6c46d3354ea2858a8cf4c3d74eda184fb0a3e6317))
(k 7 10 0x7713b86b4ceb0a2c05d72b126515318bbec518ad9495b879fe3ed2b5061a085a2cad2380acc3ed4613eb7628515f68598f2919e8b98f315683d9d69915343454c2e624ad0d42e52ad59d0c50e2e958a347c8f3ee631b))))
(br 117
(br 136
(k 7 11 0x2544795249e4b691174a889ac5f34522651463a263e141a8d944fcd7458091712b3db1cf967ab4267012eebe34d9f1d2c2398ad63854a3cb92a6895190b25652e3e9327e51aec1ed8e892a2cf4a8698c754c7e5e2548b136a927d635d12a1768da88b12e4479725dd45399584da4ca2c044ad72bb203291e70b598d71968f4a44d96643a4c94aed533d)
(br 128
(k 7 12 0x4a51d2b412f13968f34be4e4bd53879074948fca5274bd1d9facc8790f83a5e8f89ec3d1f3ce8a5a4a9a5f0f928d38e93f2c64be274594cac5b93d79a5e83996bd02dcada19970f96899a3e3a898cf92be48589b4bd2742d5a5b9e628679cb626c7)
(br 148
(k 7 11 0x26cb347d39494d711f1264dcfd524fd514e5664f4baaed7b071395e82aacc59d4545314cfa48a918a91504a8ce65658c4c9695fab848a832d9788b1273165b1379847a5efb8d83165b7d0c9a065a5f8391d12d97c1c93a67132362a49995313659e65893f1ae95204b383dd6a2544b6aa25ed164b17)
(br 152
(k 6 10 0x15d4f447c7c3e58a9ea3e4f59f4524e514a2be50f978f90ed47d7c7ca1e55e675149d960abbe596ed09765b1637171663b6a613662c5e369bc1c26d7a8b976678cf4791f638ad2a6a341d670b)
(k 7 12 0x2b489bb63663d44b88b12b6a23b423597512b51f8bcb467c94a8879c4d2b1975308f6141c858bb42d66769f2b9216c79693d1025998e5ea8b0b2c2a2c7e4b4124a8e8ed103532e4c52ed458792524ab324ac7858bd2927cb3d1f3162739)))))
(br 135
(br 156
(br 134
(k 6 9 0x2f453a8c8fa4450e3a296c54f6b6a3cc513113628af984699d2a5a26893163f4112b34c87206e20f269cae82ed)
(br 99
(k 5 8 0x4953124a2b45da6ced3cd2c76cbc3e4b396a62e923f13)
(k 7 12 0x2b4a315185a832510e4adda85a768997a8f0615e92314e8fa3e222172b25e5c67ac598d14499365d9962232b4f92d2e28d146ed1149dc7566b90a94accb2ce162cdda899f21d2a732ca324644656b35dbfc9893d41caea9cd7314ed15f27a878898b2b548388f388cf5713b5de22c8ea6c51a9c74c7c8eb14ed44df210e74dc43cc7474912224a4a6d761e4a353cc57b1b)))
(br 168
(br 136
(k 6 8 0x1674ad5b0a28d97349062cbe8b7d296524f9478cf3e57247ccf63ab49798e1f333afc749790b59842acc59986b954d1b95897b2d1b4ae2f3d)
(br 146
(k 6 9 0x51af9414399f2b1012eebe679e6c712a2beb24685daba5952a62a48cb8ec5c4c6161e6e932cb3448b328cf3538a51d29b28cb35d99ebd)
(k 7 11 0x2a52b4fc206a7072a64ee56638c510f2b31cf3a090732c8399dac962852b2ad16750d9683cbdf22ec63a2f5b13b3b48d3fcc2b31464d92b76a3e46c2ba6cb331c37922b95dbe5d32d196133978cf65ae4ad276ada271b7cc749692f2ccbb95a3a2af1708733e572fa28a1ab459ba58e29caca5f5f0a74f91f9f98f3b11232d764cca353af45389b1cd966b8c3286bb17660d4e62962cb34c5e3731)))
(br 150
(br 128
(k 5 9 0x3fd2b3bc618b35693d282f965a2663d0c3987958a7a51c947c92a5c67b072929faa72f)
(br 152
(k 6 10 0x7fa369528c638389e5461771baca2412b43658bb83895aa5578dcf4e927a8db148389ea6e36748b70c667d14ff11a1e4e30d65a169298eb1)
(k 7 11 0x2dd492e2143a3a3e9b1d2a196ecb58be4bd93d9592b21a63a6d1245d3d28cf3858a312f07226e9769170f2b31333d126ada571304c886b330ba50b628e93130d21acb41cc75890d1e62e60e7913243943434cb51a4a6124486ac4449473c95d0da7cae4106870d30ba57741)))
(br 174
(br 152
(k 7 10 0x80d0cc515b6299e8facc5b92b31e2231dd2bb2765e96544525a28ad4458f0b0a0e1e561f4b1dbe8a18b5b86b2c598cb2233d4be8a4bce963a1ad31523be3e24454a224d2c6164cd8a4440a6224caa67b1b)
(k 7 13 0xb929291076a045d98a99a08891e665ac49174c35252462645c9759613d95a86b312acf079a997299c8d3f92c0442e9267859c7c47c2c4a946bb3a44a8c5c6e92a0936ca504a4a374b1f259ba4c74bcc23a4cf42c34e831f46d1207b8f9476724b4b808a9292f95889b12a7f8d38da172b11b9fab621c3c9fc8dac64644bbccf24614f2347953336d35c9437facc9587980917a4aa67b11))
(k 7 9 0x141055748bd1d2eda0c34a189515e8d59a7e32d2f4967b0118a25e6697a3e59d1711f4931d5a30eef29647f0e92acd3325e14f5391c5e7b111a68d92b97a2e2977d22e95c055a48c8dcfc91a5f2b2ceafc5e7a51e1a32d7b31)))))
(br 105
(br 141
(k 7 11 0x9e947391da1f30d74a449fa0e25f39869de0c553c35f3611fe31d4a9f92b838871db137cd4462a3a5a65226c65af4f931c4c8874498a2a6795dbbca37f8bd31e1632c5ea773d42c2493db4853cbca34f672ed86cc48fa7a262e910db8cf53e2bb1f6388f10ea728d0d31552574bb23ac5435f311)
(br 150
(k 7 11 0x11f272ff132678f9504ff928808d6ef1fef991a3e94c1c91a0e79923628255e7418f9316789c87730d0479a0e65a049194c346795e4ad253cccb20e47acd2a49d3f20f0d47cf3495470b0998588176854cbd393a49f41d8a41e023bd0d4059f13)
(k 7 10 0xf94049fc7c4064a32cb39e91f32d462deb374c2c629f25d9524ad2f28d5a5263a4051f0b38fa247faec77a56cfaec443b596216a332e723150b47e22444ed4a5d30d0ad88951948948be1a9283dc452f67a3f13)))
(k 6 11 0x3cc44d6221a8f8f952c33bc858c347a4c888b97d9debb0637684c6be94a24389717fbb58613161bfd0d47d113bd761ee1647e269b)))))
(br 84
(br 123
(br 156
(br 101
(k 6 9 0x16110b21bfd674914f859fe8d91b87cac3f91e5e92b8791194cd49495b11d48acca51fec24f43ed329dc76621b4a34bc8f1fe230d)
(br 89
(k 6 11 0x89d244c53253889ab52f28c4d6330f40d4cb5957ad84590e9295a1e5dbfcaf9fe898ea3ee2285b1ca391121e88e550e26afbaf91d123610a3114cc34215f6a58a1959d614e164d62729)
(k 7 11 0x89c6c1867b869a647c4430e2243461cdd2b419354362622d1e5945b9b48d4753f4349fa8df6a11461ec98a0d131313d9168f6995b20d13619134dc95a3dd615375abc40b0c3a888a0dd6c77dab45198642cbb3fd11368c346c8f28d2e4ad1323cb0bed1b43d119195d3fca9cfc3ed3b8e91a3ac3662a7)))
(br 136
(k 7 13 0x45967291f675a3c7d93575966c70aa1f73f29eada6f35be8c746549b6a3421e3618b1b8bcf4538c77dc748e90b5987dacd3534d3314b8ba92eb4750b4785f32c8f29c1d57e6588b5391f358d91d0ff270a23fccb29d463faae69cc51f868ad08375c5c3f90d3a96230a92fb4758f5d)
(br 141
(k 7 10 0x1131968e91aeb171528ad2b62f646812c6ba2947dbaea31921642cbf8b9862b53330cfb10a475f6478972fd9632c8d5389330c53a8d5b17a881bd971731c5f9464353565d8445d7e17f17658ea62a145b8953aca365814a547d53a645388b1d6936590d6182d21d4663ab6bb31)
(br 101
(k 6 11 0x47459bfd53166a9c5cb0a6a2929926b1730d331ce5a2b675d4cff4dea31914f599612d271214ada8ca450e1625f2b8792b048a3e176150d578b93b0ea2cb434caea1d6c258d761b31)
(k 7 12 0x56c41a1ed30ff95a964a54ba8a5ab30c780bac998c6c36624a45996e51c66a2fb2623ed464fcfb0859e8ed4c529a8a844b5da546524cacd6e2fd13149aeaa22651798a0294acc99a26c30c78c87b98bec26b0142d0faebad5b43)))))
(br 117
(br 156
(k 6 9 0x4cc4c8c38f83ca268d949132368756a4c474f24a54665aec4c61e30e0e42c83b0cfb3c9354752989b141c423df7194388dc1ca9c3d467ca16ed)
(br 162
(k 7 14 0x1631318a2c59615c6195a4cb142aaed1f8792713f5fa6f1b859f73123665a1616e42bb51706299126cb89ca4264fa2c4a89637d4689321689b155b1910b47de665a2642d1f4bd13568cb4a5324acafa3f2f76c044f52a2fccb10a65ccc4a526fb16254597172651a4cd010e6bb11659a528ba3eb144cfb3e88f31c63c055b11)
(br 168
(br 136
(k 5 6 0x15b333ec938932b6668f15a22e1610e46cf5631b050cfc65c5efb29)
(k 7 15 0xa32c426cf4bd17a1551aed2264f5963b43ed3545efa76a3a8d314bd2a91d254bdae811e8d8bcc462847c6ddb1911e8dc74498b1284cb44c954697a11c839cddb29ba92446cda02d2dd269531ac52ee3a42cfb5e8b722f0743c8f16e4d91f1b769c444d02103139a85993347cd6024cc97d4c5190e4aa3c7d8f976a3e85c6c3890ec78c95321f6527ccb117013ee62ad))
(k 7 11 0x4749b8fb6289fafe162848bd851b7697646d5558c64859274593717f0b47e7e698246755fc2c5e90ec522f3d0a632d0ab18dcc48f91f9a9434fe324fe3a9ec04569494f4d34793d07b5fc2c3a87311ecb1969b3eac63711))))
(br 105
(br 150
(k 6 9 0x272a8b14b312920f714058a412a280a5211f1b76a6643d1b4351321f0762a1c35d5a2cc80cf4ea10b9cacddaa320298a0e65a1a12f769c43895b01264ea41ccb2dd7695)
(br 141
(k 7 12 0x9543461ca50b13630d0e4aaec87a260fb3d17a9ec4c9e9de89a1e6625caea1a8761b144a9755144a66288e755a32cafcac9f1f228e7f398e90e4e494cac21e2294cfd359e91f21c4fe3e85d1488cf61a0fa8f2c23166252e227912ea3256baa726a15a53a8e724fea294a260efb0c352b11e6290da2c4df2ed)
(k 7 11 0x1592bb3d0c247ecef3038d14996284eea31976cbd0728a29d4697c444ca224f57614f1115d4367b313c8a7232ed435463e4c589ce488996979330994ce234b2733d4bcea4bd39434871359ca53134458a32c9c96f3d5d86bcbddb27)))
(br 99
(k 6 10 0xc344c618c3202ed569625dd0c2157658bcc42d4679a5e89ce4998bb61c44508ef4a93923ea342c2b8c312ea37cbb536588a31115190a3d8e2bb5fa271b)
(k 7 12 0x7cd0c659def32cc7cce4589239ec44ed16627b2b8893948ca365bfc7988394341d329ccf54b9894258c34ad94209dcc4fe957789e9c47d3b4289314b4e2791321fe22952c47ca8d362a26f0a54d92b5d0e733659512a3310a39c8f328e634b05148e2213279254a398cf54f1b)))))
(br 150
(br 72
(br 99
(k 7 11 0x10f1f2bb2ce79c2c8f8adafe3646dd22cde628c98c6cf3236e922c5c46c8f226a32ed72174933dceb5f9bc2e882146411c51a2ecb10737b99e1132585976b34aa2c7491b3a4f3578e92556e24c2f96e4ac2ccf2ecf759847c3d1b166eb589f4428955b90f23eb951962256bb34dd2139496570f27252cea8bc2d66ed)
(br 105
(k 7 12 0x779367312b749464aadc41e2623df28693eaf28244dde86857aedf2b921a506265d98a858892167bb2c89c1cfa1546299f0f3fd1f41c42a83292323dd13a0abb0b4c85cb3c10e930b47e4a3a4929d35325e91bfc65c2c26b6147a527fc4ddab3)
(br 117
(k 7 12 0x119236506262fc5fa3cb99aa7c4785d4081f536812549b88594aa6cb46d625d8a3136853149511ea098acb46d731724e2651785a3e272929413b626494b8ce61681a9858682214c3172729299683bb48588d9ca82995c93f0839f6934120e49e5f1794acc518b98d8a9a8cf346c76a66a8b2e2ef9)
(k 7 12 0x2ce951dc3e8cb4a966869cc65877518534aae4172b376a3a0ae5cbb4cb2cdf2e93bc2fd0d2dd460e65ccacbf5d84c61a7328229467afcbb2e62ea36584cc4c87a1a52c7b22c9a91aa389ba52f1fe23d2721b4351b2cb712e33c8f28276ce5465bc2d66f7))))
(br 66
(br 99
(br 128
(k 5 7 0xf744c8996637ab44cdd72f1a675a6685c9446513495d6f3)
(k 7 12 0x7985ab4a79364f95a953e4262c32a29345e3e30c0ad370f45d764ac52c4d1b45ceb7b86f2632507556d046d11e79c5c7d858b72fdda71059c3e3e26c46916930535c9d61622c36a8cc315b45986b37b9f22b52545ce96782b2fc748b35197e8d76a043fe3647c61cac50e56b38797e2fc92d0c798eba1cccaf85852abc8dccc8312fa0baccf2ce26b1))
(br 105
(k 7 11 0x4e440ba49c8e947a3635ca299e8dab4bb24a4cae52b2b28a9f8ad17253e7e57e6a94d04c221f2541c3fe4b3f4d602056b16826f21674a0e4bd0b41e7e991d24bd2a80bb502b312a3b48ea276140862c4c59c1ced2ee82102b398843cf4b3a5602ef20e20e8720ee9116955d91b0b74abfdda21ecb17251a67073ce02f9)
(br 117
(k 7 12 0x1452029711b15b2b408ad47a7c80961404f341e825ca521cc4f20e92a3f419f8495034515eb91ee8f47e56b30af4084f5888b11327a0432cc2b18c839196972ed57988899664f9968f176730f730ae49a87359986628b9162a365a0683171628d9728f865a7ab1162bb33d4147e2e23d4550487ae602f9)
(k 7 9 0x74a6ccb1314d9de26c65a54ef1d2b3a29cc254cb95874cad66ff0b228cee21c4c9d292985664aae4a8852a3d2b4f857c4c4c4a533d46cb8b867b2cff2823a5027fa0285abc87843a04b98989945e167fa8d66f7))))
(br 99
(k 7 11 0x3e5311d659a1725139137af8785da6cb925636a30a38d8b121e8d5991b216b34abcc8daa25c89b2cd2ae912e3d9662cca324f0b25c43a2eeb26ca623c9b166b13e89723679c2c25dd7014e52926af74590113d86ad)
(br 117
(k 6 9 0xd7a5ca0a725690746cad95a7c278c395a6a9490b2527d1e647932c529682b318a589662c4d7a5cbb98899166479f4a515e8fab683170cb197afa285d967458ba6e92a3e2be36f9)
(k 7 11 0xef21a7994674a6c5293e7f962cb28a7f9d2b30cb989d2a893680a5428e8258a02b925627d96434952b88d9e69b28ab33a458b2cc53992545cc35cebc255d24c4a52559630c1850b56a5eb3578ad2822fd330d0d650485cc4e965a3f1730c89874c4d238b8954cacd46f7)))))
(br 72
(br 156
(br 123
(k 7 11 0x11ab92324fe3aa108dcd63a31495a9dda9f1f68c8eb888b90daa79f74931c23d9f358e93f42c40c7474a173576acc359d61aceb5098a5d9131daa2c647fc75355991315312c644cc741bd4a51cd596bd1d223cb95185bcad762bcc728df62dc528fabb3154e2f45dcc47da95960a22524c1d622659f485a268fa56a728252e168998a991a665a8634e56ed13224d5e51bed670d)
(br 117
(k 6 10 0x2272924ac72ea33e5f5d16644d8e62c7413592c1c51adf0f27f0b5998e7cbb4519721da814a60e28e3656c839252e5474b859f22eab92a667ca51f46e26bd)
(br 105
(k 7 12 0xc718e33d1147e5f5d23e5d93329ca22e4a79d93243d9e1e4e962a531d18e43df214ea318ee959bb47495b2e2a78f9112369362a82948b8ba4cb1d2b72cc5ba8ddb0d24a768ed1da599970f978cf20c93a368599d464948942d2931626bd)
(k 7 12 0xf348c509435e96686dd44aeea4951d5c91d3b6367f8a1bb54747e1b4b11936a3a4752b7687d3b61ae914644e3e494bd679e62e4b326c8b3bd764bcbb24b0b7695b14657542fb1728f0768eda5d0d4615eed7492697a6cef44e36c7))))
(br 123
(k 7 11 0x3db1d1733ccb2922932f988ff44e529a9714d5314a4a4a271788acc67a5e0e7174d445a2ec788db46593589a36167172370b98bb4266ca9aa8233c5d9135bd0d2f17191c6e52bd14f888d332d2bad8e9444fb9f85ca2e8c9d32727f2f47c5bcad662cc9b92aa317e45e22bb34c635762eeca6296276b2e630d)
(br 105
(k 6 9 0x21431cf9bea3459a2644475314e9ae9f492a325d8cf2ee1e264bb8daf442d16878e9316370d17624b132eb0d93885a1b314a51316e98a1a74be636ed)
(k 7 11 0x659631914b658858d963312ce3e6ea28d330d3b4bea8276c941c6fa36865ac4fa5cc447697186a62e911a959365e9432e32511b1185a1a2dcf32cc5d167110c2e9435764ace9768bf17a1ed7f0b2c4f91f25f8e91d26dae97a42e1abb11f518e9262a34dbb636c7))))
(br 99
(k 7 12 0x1512a3250a344def290b975c442ecf7508f72948c946173110a3197ba84db5d2de85a267b9f62224cd4674aec30d372cd425cbdebe42e52444b922289946a167c74879258d913759f61353cd2c75c4e1644c1a78d89bac2d9370f6789fdb44aeda6d2268147487861106458893785d74459064a441b3e2695ab68ccd5eead16e5455e43c49a05660fb28e36ff25646525a8c3ceb1463ac2d5aed)
(br 117
(k 6 10 0x2b4ed2ec468d32c2812255b35111949452265162335478a144451a7b3f4d57228285c652547446a3b290cb83a1e85bb502b311b6299e5d9daf9)
(k 7 12 0xac9d250cac32e7a76be44adfe475115cacc5cbbc44cb65195b2b7531722868b2b2a73544e1e4f44f68b0f26b1b4dc5166b133fd3e19f1327a88a271b262226270f7791b0797fa36bb33c87bb5f2d30b7698a119ead9a8c55d95729e5c8bf0b3ec89885ca519a28a9c661f2b081a9a8a44d1194cd566f7)))))))))))
(br 118
(br 96
(br 116
(br 127
(k 7 13 0x5149ca36f90af196ef31e36879662452d57607291f215a3dd675f42c745092b21765598ea11b5d875519863ba8463afc43ceaa71ee5bace8a1dc85a245ba1680a9d6b2114f4ad665d921638ef28abb17a4f976cb0e6a78d8911dc359465da16bf2864687585a56b316e53dde8597ea8a9e0725)
(br 97
(k 7 12 0x8f15b1b3ec579452bd66f72526382b47547b1df62d4af2ccb728ca712b4dcc6ad7cc547ca4225b1f63c044d6370720e499151cc1b6272926b1b50857bbcb725644e528d5984891490c9497a9e495de752b54f03)
(br 87
(k 7 11 0x4547c89aa8e0f1b1ee1ecc6778ad1298aa968da352751c4c4a5217b8aac4d1d51636808486762ccc7206be8d1f28b88f63c9cb78abec46d374563a07eb33bc8ea2a90966819d9454948f5ec2c499160827b24c63468b37796e06a7da9c85a84a318e1e9164cd7e8d2de761f483252ad2765da16bf2d64f03)
(k 7 12 0x7704eb1df685a3c8a9deaaaec8a89f85b2c2167d9a8a18a8aa15cc7598f91ee69a1eb342c7483a760e31b08525e6af76588f2571543d66778658192b46c4ed1e8da8cb11de4091eb329ea76987533c6996e8f1ee6988b81902a706523df24fa16cb20e699292533529e47c551d7b86525f2981acd2240c5bb4ccb0bd7ba0634e3687a9cfb13))))
(br 128
(br 146
(k 7 9 0x4bc51b4c2cbc4698e65dc851d22e879e25d85fc9c1ce433b81abc8f8ad484c72ce1e3ec5794eef16246ace06c31f29089aa42a36597119f3510abd5688d11f3534c7893583a167f9ac449214697a56a8d6642c9389f31e172123ef913e5691a5b4694ecd57eeb)
(br 90
(k 7 9 0x1e2af424d3045a8d5e2bcc719e9f759a61170331c47bbd3d61ab44791722e8b1864bbbe1244de22748f75b2c27a9f28dd61d44491ea3135789ad5e057216594c9ac44a8ca73990327e48e0650e1e5b4ff90a5a8921e8f91e4f8d6539c50eb3)
(br 154
(br 117
(k 6 9 0xf910ebd17647d077891e9f16211e8d51847965524bc8399451a4f574eafc4489313e714688708ec72ba8f1cd0a5e8fab320640cca47d3e27d1f638899144f9f28526f2707b22aa51ead)
(k 7 13 0x12d34c599a6871629789d538a3659de2ec98c0c4e91b3b5f81957f0326e91a7689acc4bd7e59aecd30a11428549e5250c7f3bd3aa2b2d0e14ed3142bb0d623e46b315a25dde5991ecb3ec2429e162857626ea72b4a18181f5e33b15a5f9469ec254511f1359abc568793787941c7e43c64e1f5721f0732cc62cc4eab44ea9c8792f8198e65439132970f2067796695d5c818b389cbd0732ceac3))
(br 162
(br 50
(k 5 8 0x3c62e7cc4d1f1df0f25228cd311669b2e2e63c24ab8bb5f89d538eb22ebb49d9721)
(br 86
(k 6 7 0x3c442a4f4324e2749f0e92f1a61d3ad246596222e752537189a5e450fa61913878c730e121e4a36990912642c75d6a9)
(k 7 12 0x2c4b6afc598f10bab32fd5207359a64a185d5997ea92c93d2ccd34accb166eb22e45c5e732fd427516227d7e0da872a473599850ee4f50e89a42b31664bdd665a4ebf2c9210b33997459a1c5d8459532f75afd42851526992b34caa0baa9176855083a9ac898ff9092f8792f75975662c44ba160ab6169acd967d)))
(k 7 12 0x53ca47594f3124e77a8665c2478875afc899967d96ada3c48fbae6222c9fa7a63accef32e127524e5856649d0f9e8ff2af2740e622cc978bf9fbc48f3fc55d7ec78e8ff2062fdfe4c58f2f32e422b431e57591fe5465ea19963ec84ab92b1532f41d432b4cb8eca4c291216657c749a25ca93ecb4a98f975895a42eb49cd343e521acad17ea978cf6ea85)))))
(br 86
(br 119
(k 6 9 0xafb0c44e362c47fd0607250af8d8ff13544c4e072911b438d38997e47d1bae93347c9392ecb46cd32828da5313aa8bd25285acc42b4c54b0e7b09)
(br 125
(k 6 10 0x11722e81c4cff10361cc43ae560faf716aeb49e2e4e489a15f21c438a16071d08d51a266189cd4489c9dd607db89f28d2672781c9463847b1ca93e5862050b49c1754689d555f15)
(br 131
(k 6 10 0xbf206af2364548d1fc5ec2d5ea32565193b8195e2be16b326a1f2a38d87f07f8da6687849e2cb0717ca0695966c316654a2e22f3d4753122e23e364e93f358488d2a6a0a733517a59c2e4aeb)
(k 7 12 0x424f71270b1260bb571f5170308d24ef942d0357a8c4266aa28f93c64aeb0598b32050f29475ee28c8aacc9f7f9867587d1ee69c5c102d327b2742e2e2f432a7d559ac4e122131f23aff078c951a18d094ce6a495558ac4df2cb))))
(br 80
(br 119
(k 7 10 0x10f20e46cbad560687ca452cbf44e8a53c94afe6a3e4a7cd4838d38da1c49d1332afeab09081a8a732cb1b17e46e8aff98c8440d0f43842899a2541bac0c69c6e264c57e3e4618c34ea370316132b4f57d4981bfe4325)
(br 125
(k 7 10 0x47418e429ed945997a4844ae5f1722f1d75845c84909378bcf63745226262a383c54a5a7a8985ec1c31c4cb345dd652c57afcbd8a9432dd272bd5127c94afe062bc81bac35c4d0b06b7c97a45966ff22ac3117469035bc6e4325)
(k 7 12 0x10322681a566195f293fc418ca92bac5dc3c8e89bc0e127f91d495d6274849317bacc81a2c0f68d57a8c2cd033e4ca4ebae26bf12148850e9247d67137b88a97b4924b2b11b42cd39288b42a4f217f8bd146b383890c4d2524aff11d2274592c6c8da4b157c9271955527cbf215152c20fa59d167aaac7c8d97a4fc1e12cb)))
(br 146
(br 101
(k 6 8 0x44c5ec9c7584ecd5470724f0b08d5193e4e8d32cd7a53bfc46e2e34d6634dde5e9f20c669c6d4e7d)
(br 95
(k 6 10 0x1a4838bb46a7c438ff46c0d1524cf11277da16778518b377c0cc77f90e1572ce270309f9ac1cff42dd68909d1325b4ccaf093899fe59c84c7819e22dc5ba75d67d)
(k 7 11 0x48457c6c48512129b4c4d2117645bfcfb031fe474ff2d31330e360fab723690bbe06fb057b1e2a7595f81a7e3fd0b16e9106b28d6e28e6a43bae0e2441d64248c0d0f77891207133ec43bac75a2a10e8d42c45d1a3abae0ea33892f2c469848d3c57a168981a1e58bbc4be068792f216af75c1cfab3)))
(k 7 11 0x6587d879d67dca449d964dcb29f5f677c844856a41c78a15671d12b3bc4252307065aa90917e42c4e8a9959859b2c8fc85621227510389a3612f0946e0f350658d8bb84a26699e34553822e2ab716e4747fc567210e54d231510394a5aeb83acc1f535899134d55d485d6bf25a2d47dca62e4f97a3ed0b146ff90842d1e911a659bfcc322e2acb1660b581acca790bbd1331))))))
(br 116
(br 90
(br 138
(br 152
(k 6 7 0x13f3718642d36bb16623d2261bdc61c1c839294da2613e9b8dc0c58966478919394f2a28dbed36c7)
(k 7 12 0x9f11644d1eaf3026591ec313ed751444d2ba4a6aa2886a2e729b061ac52a4d9f2598c756a0e22661a54498c34795934d66659ae4acc74d9845b5121a89863db453cec4d90f86c4d2735cd22cc8190f8998e9ba2c844489d224a7458fb63a064f89f29e89c0cc74da0e0f747c4cd731c4da16af598af92cfb2524a5363fb0c999865dc9d2a91))
(br 144
(br 77
(k 7 10 0x11321e8589790d9dabe06196262570f257037faccb690d878c73bd86257454b53d405fe89c8c405fe57a3e15eff15e9d89be43992f16e732369691b77adaff8188fc5c3d943969658d9a63cc0c8f92a449177dc058f31)
(k 7 11 0x244c313e7f8f9659dc2ecfb32dfe27dae53c869dc3fca234a5d8657c2dcf69d0ee3dd869748a549894f8793d57a2627abb44d037fa9c8990b7f881a9d5e2544bc0d8625d966b8f914e52e7ed744cc3698618a9ade06ff35e6230d8e890958184cd1410e0686cec86c2d5e0e685b4dae224819ee8795e658993744d0f4044598e7ba342772f81bbccb101879ee57c2dfeb3))
(br 128
(k 7 11 0x44c3b93589a2e9191398a3f2711a0995ccad2735d0bae8ff0995d9414ee56b99687ca6cd33bd0b25e3fe565ca16b3a2c3c8b859a1e2628b0d619294b47c96632d155e1373124e8bd741ed3a4c967451760d566358ee2bb0f44d363fcb57303)
(br 134
(k 7 10 0x25691c0c30eb31b44cf71031d92659d14818f2a29c49f941449f227429da681a267226e8a91ac493897acd3f24e8da561364119702f9103c0d868a2dd279484dc6c3e63693b4cb318194a4f0332e7291)
(k 7 13 0x16141c2369123647bdea2a09731347c59a2e8385532d075882e6570f47d1741d223fcb941e832d1a631e0623d6549c50def458984392e5dbdcc734c4a99653a447d91ec3061bfd8e316069b8da0f3124e2543aa6dfe4c410e8f2bd67133fdee28c575feb38795183945286b9584879668993b83a445ca2622e51aecc60729)))))
(br 105
(br 138
(k 7 10 0x9529c9f26e19e8ab3097ac4ad898ad1b54e8fb0c7c89d3693b14f039b88ca1a186433b5987b11e6327c46acc418d7032b626af22645d1d9b86186859cec5393746d3e46d5f1748616d71254c69e8d8371630f2bd21899512d21a4c2a12c48b96289a75f29b)
(br 144
(k 7 11 0x30c5d87337dd4539664055f35226c52644fc329f543450895796e2ed323bc7792946d1aa762865b1440aecb74352a7912e14e5bcc44de2657ace0616653a570307da2a371345df235c93d15138595d0a73ad152986a44b68cb938f924b135b8a726c67d155e9d)
(k 7 11 0x4d46bc2cf71318ba3af909ac75ee167254c60646c128eb137c82abe49724e4d6c2758684de2e95c2c92be44fd5e98a4f0325643d664b9353e8a73ac36729124e819f22bd0d40c49e4af99c857c0c4ecf62852e49e462059f0d2265d95e58be493a268ec068a9d0b18791d2be0289a0613645d62f922657c0c4d9ae2ce3a2c440ace268fc050a13559c4c4a89b23ab32be2ef92369596689c0d232d)))
(br 99
(br 138
(k 7 12 0x2ec99a3cf91335b94f4ad671d091166449228d27459a0cad7da36af2567d8911063ed0eb128d2a24457bed1e47c40a3c9556b0c9194f31653e76af1662650b318186746c95a431d092c0e76af16640d1b42cc5f69b)
(br 144
(k 7 11 0x3fc2bd46fb10ebb1035b9031f677bfd763ed86952722ae80c8d1b43d76618bd2dcaf2ec8ba868fc6c53d77237d8a3276f909ddc64aaf0bb51897a456e5ecc6069b22e1ff253284dc94a2bbcea46498c0d0f4352a11798a6caf5150f21e809f71d2769187b2069b236567dbfd0ab3)
(k 7 11 0x4ae4b0f17254c4949eb98dc0c5d9713ac344c63228c17dfe9b8d8b34961e247254c6062bc9a92b92a1ab90fb172ff436363e491c948581a6c958fb7b89ac352581acd23391728f8632863b9df0f3dd761fe5c91d515371b7d9450a8ae64a26e1a80c8e069d0b3061d0d36275de95c6dfe246bb23a95accef8789b2ce0216695c3d1b28650d254061e8ba629b2fe072d)))
(br 93
(br 138
(k 7 11 0xa114e65a44b311d659035fa0e61906216af598a1133290389953e45c6c2625f4c942814da1498a522b2fb9390e0befb23651c1c7f6190b20e81ca427e631b43536950fb21e4e24ebf41d5e4ac2e91b7cabd369d)
(br 144
(br 78
(k 5 10 0x43c215f2af09f85a323de7e40cbf7c92e54c33c0d36ff33c8d8bf4adef1d)
(k 7 12 0x40c4c8f730d1b5099677d1457b147b8fa61a3a9508718a7d21e9b2bd32256ff0a37f91d87a6d2a790fb508a788198c0d3626c59bdc50a53033bd1b5788332cef29e43a325f93d57acc9703598a5624b2b53c9587a6dfe8523a207434c5254ac15e9b81a1f534096114381a6d194ae36949232561a40c51a544ad8a4aacc28e9e8ca9c59b2c59bbdfe91))
(br 78
(k 6 11 0x12b1972786d152d464938a2ae5de83a3a7f8a1be5070c72b14f7fa3b234dc3c958775ca4e7d82e4a73be1b451de93c952d9f92512b0f7c84dae60f03)
(k 7 11 0x28caf1f2b115e49440abe1e9b04db5f1b818b91de264b94debe1e464958bd4ad3677c3ca1a562be1e83c0d0b2d166858ff8c8a99d5398690b0ff5992b2b216ef169594ff4a8b9a2a72f902e70275a2c361e4d44c49b8dca411d23b89f32527f0d13641e521ec42accf99293f41e1b39286839665665243e4a41cb60691))))
(br 123
(br 78
(k 6 8 0x2bd1319e65d945187d246429514640d7228d035b95e6791365d1411665add222fc18e2653a8d5f15)
(br 81
(k 7 11 0xb2a55350ea21d7a224ff4a8c3237350a13ad14af36c842de5a2ceca1c50d2dd6147e8a106b12cccf514af9aa44899f21f685acc5997acb30e7244d1b254599fecb40e5a2f4b5996246167daccbf90a14515669d93b46d032cc9490d9a93e59a4296c4d5e44c3ca9ccb22c5ba558620c4651aa732c8f1535162698a1ab308ccd5665ba552315)
(k 6 9 0x3e44ba067dcd4909f2c511381ab667a14628a79ec47b152217d0b45d0f1fe9491f1342acc40a164d5f69da2e7c87dcdd131b49153e064748c8b5a366a56c4d2f42d6715)))
(br 138
(k 7 11 0x1843715a5fa145685fa74ada89fc8d9294855146e262e2410bf519675f9d88129e6548a347dadc28e9f0b236a386310d46984852743c8850f641908c2810824ea46764a4791674c9228d942850bf40a768a9b)
(k 7 9 0x2364ee6a26cb32761a45c48acd3f92ce47d9221364958a915992e237257cd14358b34497e173353151b8398b43c7f2274524a77a45372d18aa798608d3db1451491629b41a6be3fc73216a1dde8a85599352da9ad143ea8a3eea6a5c944298a5fcdc6184ed153659d3df321)))))))
(br 146
(br 120
(br 89
(br 105
(k 6 9 0x14b2b62e3ac6b936858fc04588ad47e9690c3457c0c8a8b1485969ea02ff2763fd1621a8d255464c8a394735be50a1f2cb22f0d31435a552313)
(k 7 11 0x2648710e4fa548f1324d8545368522d212de02c725627e7312a9119cbf3888d05b4ac050d4c875c1d1565aec22d123889b0639a8cf4899ca18b7428932d4a8670869b56856c4c428d248cb4659ae75a2d1aa30909f4154fb1321a51ab53629e83d2d2120281a0e48a8c4c95a439368390d5190b134692308783bac819033ad0f56840a6c8547c4d8aaf))
(br 101
(k 7 12 0x11f29e105d70705fbae0e8991b0b93160eeb4acac282958aa364c603211721fc46cea5690a9b0c68d51862ae48398aff455764544a8a727d625bc4d1d3ada6f91728d93b1fd274e97541c43a6b230ad26df28399f1b5151515b275188fb5cafc754528297a771349da70d)
(br 98
(k 6 11 0x8b2468b9f2908515f290c4d076194f3e44da770733e0635c47971819078ba048ba068b75abc958b18d90307998c355ad32763e5312467cbfcc34ec9b3ae0ebb)
(br 107
(k 6 10 0x7ca2c9993145cab91650cb7a5a76f989898c3483cd636a31354a90f22e9f3e57243c9f13149e2ea35696e20f173e51357bac8a91780889adc0bf17988faad2c61a758244c6b72c5f2d3)
(br 95
(k 6 8 0x45c2e6624c61a679352a33183c0c7c8632069b57893b0c938f6b92bc3184345886d2d034aa6d47131274e96e49ca3819352ab2726c8f2de021772b0ada8a6b032de0eeb)
(k 7 10 0x11b1f244cfaaf274950a34e8ff207075d907579164c4c3699174349f88798c0c87b0d071369592a63bad5b01135819d65d8eb15495aec9d4a85197695c0cc312a819865dc6e1a2744dbacc30fa2449f389324d49b4aaec2de628f8bb46e1aa3838569dc9d1033ad3a27453c0cafbe546b724e1ac9b4fabe26b9))))))
(br 138
(br 72
(k 6 9 0x10d16644bec1425f7d84cabd667faec2748f5b95e2567caddae3fc7f9f2b70fe7f936bd659070cb532a6af27c8ba3c8caa2ff59bac7fa164a8a32dc672248f11932abdf6c7)
(br 99
(k 6 8 0x42c57a8a564a3cc4af42951297410c258d653156bec568a38693f7d959938568e3457f8990f9acc65d651e62bf)
(br 105
(k 6 9 0x564ad0a175936868952c450be428e62bd11a4e92b212cdfecb16628d2a5e84ac34a5c5d2b85886d65f2d7)
(k 7 14 0x15f2ccb688559a24515f65fa850b016d15514094259d13a0ab414530d455a909195454225e8392b030a9d460e65a171710a4a9414c55abd464a28bda0be4464fb7fa63215187cd045f9af212054528a4594528d7a4a907243455fa853aeb12a839074e90a40e622b25f095758f97f95ebf11a5192100590cc50aa17d8851f6eb17a49e427cbfd9617eeb132af1f68cbfd66bb))))
(br 144
(br 117
(k 7 11 0xf47fa8c4ab1caf0fa4bd6e4fcaf4286528c5d88157a36851361fd6e57a7542fb13209120a64855789959887c2d1346d6ed71365143788748acd321cc4dbfcb35bb14818ff5196e0a12175351a0444a327db1ca390b4c96eff4287d1714d8fb458e6b71478989f8585ea86063edfea34eafc8f8a32ee2e515372268ba751b7d951123197f8ff0bf4ec7e02cb)
(k 7 12 0x10b29cef31446d367f88dbedf2122ff5989d10244c79628895f94ef91362144dd1532b357c0c7791b6b87f90d4db2ca32645b90b12d5dbfd969198853adc9c91b44cf2cb7c85bc350317681bfd6667b4c3edfe57a160854fcc5322742158630d3b4dadcaf7789b2bc7f90d3a9942a95e7d146952162ec3aa770b40dfe3ed8628a9957a1566c7))
(br 78
(br 117
(k 7 11 0x1712048585caf60f413e45e90329693af52b3e573010b78182f5f6a19497109b2dd42fb7ca160bf85b1c15b9940c0c50be603450de1771727e0e8597a638c72849513f8bdbc8bc9d4b7d8872e29520f35132c70ea87af6022ecb72561660e7da26b920e4d49580ab489907a09835c4bd80afe0751)
(k 7 10 0x4360eb920eef1727797621a224ad52cb1babee36c725a4b53f6b90d77829d1eef7c89548c893e602d32462ee0e778b0cbc7d87ba0c8c77b3c24450a8df645e0242be68a102a718626d4683ab451851abe0eb99c91d48c18eb991c051314223a81578b94ac1ea303))
(br 72
(br 156
(k 6 10 0x172c7206af29cd332c5c996eb21a2be0e5c99632cbd20ec5aca1c10ad331cbb3156e46cff6591eb11a675841f427cacce21d6fb32d1221eb3868eb5e90305ea6ab37598e43507819d572a3)
(k 7 9 0x3ca6e36c71fe2cd7a42ca5d061a2142fb2df2d325e28c9b7d9234c4cf5c87b6293144c69c34c559850972fb7cc0cb39de35d1313f59bfda612ac51318bc2c39a2e95c1dd62bd8e28c5789b5cc1c5c862aee0e7798f3181869b2cd741df32d))
(br 66
(k 7 11 0x514ef1867f88928b0157c0c89a624c4b17f8ef8187fa5459ac4a352e0235d017cb4c5f91b3168245d0b44d07988abbfc9ea635358487d1602eb059cc5de654b3cc54580b1c62907599962b440a1c792255e2970b3e503698438569e5f74b6387c8af45dd6ad15e4dc0c3890356c1c3edd67cb2c45d7975b5d461ae7f966d3166c72ed6339)
(k 5 8 0x89404c51364c91e254f920f0340546eb1de8791b0e251ae60ebb12a25572c7)))))))
(br 131
(br 120
(br 98
(k 7 13 0x11759499a1e8195e4da626199747dd735256579618d865c6c4cd964da0659a5c46d2a468f2bb98be47585f95f1381a669c8af1525ec1cd527d8dcaca18a975cfd319e859e74879d68ddd5399aca4818f221d0b40e7e4bc3ca2eb95d85da6cd715943b0e3652d3d1599dc6d1757c344d98626acb40c38b0c9dacd2e42cc344c4e56148c0d5e48c7fcad0345d762dcbd22612a978f976b32068babdd72d)
(br 154
(br 92
(k 6 10 0x80bac3a92aa3065cb51b4a9461e4bd0f64ad7675a54750ea35d2a87a8eea4911e1565a1eca317b1b86ac3391754f8652dab5438915197e71)
(k 7 13 0xb30a30f228e5aeb3888dca4a9c267a952722cd8625446d6a599c6124252b1964ac6daf0d14b8488509b8bc26062ccaf5d86bc8d862cd968fa16958baca44fa5a5f9471f75c049f84feb29eacd2e29cb32fc4ad8576097a97094fd1bc49c4438b34aa7a855a9234554b46cbd22a2cb5146f3a855854731))
(br 138
(k 7 11 0x2cc2f5d689894bac4ea8eea2a4bb152eb12d4cdd689e24e22a62ee56cb256eb17e65a8c425464ba5625b2b42d1775ace629511b9fa2e9584dc3d3313b95bacc30b3aca8c9dabe924ac44d2a5e86b59a5c8da9285a8e62ad2162de36959870d)
(br 134
(k 6 9 0x47c4e95a57c6c21d3d8da5e959d40c566659494f44edd57248d3d849631371b98a542a95e81826e72a0ae67630ccb46dae172a096265c6cb0c8e12286bb40ca32871b2de62b5)
(br 150
(k 6 9 0x89136a90bf256549477580a141729d658cb4d8975985cb2c32d7ab726242d1f4bacdd642c85accbf25659a2eb92dd762cb2317b131665cc0d1b42c3ae925cc5d4695)
(k 7 11 0x2aa7e95b0a03411437c92f4ee0650d5140e468f93b09b4ad66369fa173113f8f8759c87113b8491399c0455d463f95ead0b5899471b948a746c2de2657d0b26d2a970e67c84ca54daa303aec6b32ed2a9123646d6e55d4b5444fc6d3644e16b598d54424ea46c002b980a1227f014244b754a8898ad1cc24a946c8dcfc598434a6eb2b22659662f94293f067209729fc0429d2a255299fc256b3d))))))
(br 117
(br 138
(k 7 12 0x4dd392f48b8175528d17f0345d5394953a0a845d6a24a54223d3726a9bd055b4919613494d8d665f909674855091b16a5e96ecb35c26c36956a24dd534d612969feb31295192942afd2a23c4bd6a4bd4c5e93f1b2fcff56cc49ca6e35d532be5be6eb327e6b19)
(br 132
(k 7 11 0x2631b10b2923612b1d47c5dc656612b5523a8da533d54cfcb784ad56522832d17f2989c0c9eaa223d292a69ca5285ba95f1729b2a56a27e9ca96d732c9ba32b3aac5c10ebad449b9b142cc52a2deb335cbf8c93a46459d4caca7489ca49f808abaa3172db3925a8da33755c91712a89d4c4c62e8cae4bd88f5a9865f9973717a20552555314fc6d5b35)
(br 150
(k 7 11 0x1614f9351969159a93192f49584eaf5039a96a4a4ff2829b9fe8559c048ca02404ea47d172c30311359c056ab910e5895e1025fca606253131029b9fe851965c86b9b93789a96915984d913488f3295eb1412eb34893a3fd762cc0b362ad6c242a04b0a328ba7e9194848c5c9b92b7fa371d9892b07340e3a25c735cad4586562e6069d17a9b9fe98a160295)
(k 7 10 0x9da360fe831d27e98a7a5cca4227358081963aa194a321770f12a59a2f1d1134a89fcbd8b295a847c4c998999a67b1929244d8b2913b2ab292652a5691b095b0ca58b1d54d444c56a1e58a9a8b516ab91554881c6aaa997854a067ac59495322e9113f62aaaa913b2be91b088ba04b957a7e8dcd63339))))
(br 132
(br 93
(br 92
(k 6 10 0x506ca491652a93a5d0fe991e53d13a7525a3e6625987f45cf9a1879255de4f54123677ce61ab52be244ea5a91a50428eb70d9c8252da551e52d26213cb343ad4e335)
(k 7 12 0x8ec05552fc8c8b507799c652b611964cc9d5f9152fd2f988a0a87034d50f4fe029eca455646ff0a5cd53e2449a96319307312622f56b3d77c6c4a851afe52988a1ca5154d65e2967f28ea09611c499a5a1eb39193d27a954ec9b8d897ab73b1fe979df4b659870d))
(br 90
(k 7 12 0xa72e4818cf5689f0812a55a45d2b1b6b83fb5d72a321a2a67e434f635a06c31528b8ad898a346d861df0d254b981a6c244818e67126e40e1a6ba5828e26cf29c9515a28d4e4b10e5195e6b9d8b923e972bc6b0d62ba8c734dacc4ee6a0e28102991c344d8feb90b99aa2e86a8e964d43abbe66262f912a40c35170e6a593d4bbbe36cb)
(k 7 11 0x5184a9cd66618fa7b1669b2fc5c8853587b07f358ad17f010eab99da8e0614e434878197b28cb9899ec48cc644dde6b5993540c7c9de28677cccf75b618cf08e54e962e5224a61f1314e5850d554b93f8a12e523034d89b1aea120629d8645c9ac4ca751ab4ba8bac353d3aae636af)))
(br 129
(br 90
(k 7 10 0x4b4a0a1b3b18b132d3010b6b155594897947398689b18b2d80c74525018ea1a1ed495c47130a4a4f6518e262d865a5c426aa3b0c74505470d9cae452e3a8b95725e792533f52d13b493f8a8b144e3617677ae65b31)
(k 7 10 0x7dc744063a98cb53903cb15230d09d4353648c543a824a74b0a1a58ce66a62ae41b5421471d569722ab292aa25f3b94c3448a1a62c76722f49b1613aae42450a9c962c596894aaaad2729dc362aaf1555698a4b6021f61a4b5152924e61a62d6586103012925b549a8ca45096d94c56262ab4113aa113b0128e2e8e64053a8da541fc9194b1462c363aa9))
(k 7 10 0x11d17f5550a33290b39fbfc2556627f2b11d95d8d33948cf26a9fa2efb8dcc42fec65983ccc52f7f95e29d870d2469588eb16363161a4e8750ba9d1292770d9ace4995c889a3b790715989d56d253d2829e91d2eaf9a892f9cae4959718dc34a0895a6ab9a8c056b0f)))))
(br 101
(br 117
(br 128
(k 7 12 0x1632b23eb33e489af47912da291f2c250d13a2aa2639a97a9d08f899618f862d252b968a1d1467c751f7c97a93ad41679ad863e7f9455244ea3b354f8a326c9727c9a92f96c7d7af10cf8995f296abc8e6b092c2093610fa22cca99a291f5858a47c95a2cb328e54e6aa591347e8a62d845e946a298a59d0d0b21)
(br 132
(k 7 15 0x4bd3525e4fc8c978954da6b1725e4bc574d847abe67cc5331732f28234e5f3d455f24dc42cf642515554c49712997b4e2e4dc1ed0c56a7a5ccbe6b1312a28cfe2145ecc64fa86f90bd898a348edb174d89e95a9bc5da71f1664bd421173b50d3d4a88b2cc9f9a8a123c3ad54abcd45ca7a4bd3da995d9ba562f19)
(br 124
(k 7 11 0x47ca198c242fb98c6c9684c47248a35f65863f1711faac544b88f9889ba29724889ed0d619087d266a8a369788d2e68b310892b4c71d7884895b558ac4c5884a90aff488b30ba6d15fa99fe9ba16422c4a112f599629116228682858a95b19)
(k 7 13 0x26a4dd3597a37192564f423d6695ad5452765245d518c88f233578a8a1c7c42afe43130a2af6524f4c54c449d6a4f672a2ca62e28c8ba445c967518c82b6631b4662a46c8da449d24e9a92a4dd8b1712222e3610a954ec651590bec9c896a44a1a74489435aa731f9597a46d494f4c522b1f09fa993b8a88fced3d4a95362c6642ff))))
(br 105
(br 132
(br 86
(k 5 11 0x86a7c1fc9f24e1a7b1e280a2e1463ecbc7747c9f86a6a970f2ef07616cb522ea36b889a5cfab3)
(br 134
(k 6 10 0x175272584ca0bbb0a44aa7d12325d222ae91599d46d454369414f49ee74e20aa8cced3527693a373dba969093411222a8ff3b2df314f6c2950ee16695b08730da93cc523388a73e6728a8989c536b5)
(k 7 12 0x44d1f1974bd662cdde8f859c4d433d1354f458c5d0a58485077a2a6b1309b42932ef3e91f3bc77d4d1313377a27572be4c8979ec6c2a90a5d9669e87b082b35a9e3614acc4429755e843acd6a45c9f16aef11e328fa50af427d139eaceaf0126a13f35166ef428750ca855e8a31227faec6d2dc3291e215fe438e6b34552b19)))
(br 127
(k 7 12 0x44c4e8b39689692319406a6bd25e516368ebbc5a8a5cc64f0d059a3af116b1b98a7296a1a24632f92320db197c931a496f262a0a96a2cbe1b1507d2c646586624c8589f4869968a1e49f244996290109b80c8c4c91b4498a80cc50d5a865132c510e27d22954e46b90e3ba72b55991913128cbe2b21)
(br 137
(k 7 11 0x4350b1662cd31b0bdc8c8954c5ee526032d1663dcabc349d4ba4f2115759896acca2cc49126e564044fa54bab164248c506475746c586bf31131a2a4f2f4ee1af10bd97c54868855a91b2c34b90898b14bd28c91214b72c5e24dc2f6aaa8cbe2af9)
(k 7 11 0x4ac86c2c9891f8593b0bb45282484b39da476127651ce61b1d1e23bc90c34ba51840bbc2d539778bb7895b0d22f01456629b0652062e131a9c851517a8bc6e164c5212425a966ef27627d1f91abef13e415af18da7315868b5133213c48521a2ce1678d5e02d7))))
(br 123
(br 134
(br 90
(k 7 10 0x3e44abc4a185392f89a2895cc4b333de28a9c4598775c943426e242642a4859d0c379575ccf48d8b3a1cae6299122254912cc87248a2cc45dc2448986973899f6109aa4f3150cf143893cc4f125d7222d152cd86ad)
(k 7 11 0xee89ab4c323eb312fa1a3a315157f972585390932f94ea18ff4256629cef2f48aec2652a51438c24899dd2e424b0a5e8fbc448ce5f225e8fd153512a97a27095999e44d2730e2aa328ab48a2c24b96792744cc32fe2a9d))
(br 140
(k 6 11 0x11511639a1661656ff132b94241d46785d96a55394885992e9533e1216159a3d293e446df290bfcbf4291317b1b8aa8c49d0967845c844aaf62a9d)
(k 7 12 0x4c42ce3a263295cc5d152721fe959891d3fd097ca2a3fc95a86b559c7caf859adec2292b3131a2c5c46a8b212125151af926248a133525a98c5546585154e91d2424d6c27ccc44799e31a87a49433fd1b4ac3892b5bd866295117204f9439fead1f25399e4792ec51295991d7ca2eb0ae56b13)))
(br 120
(br 134
(k 7 10 0x8495a4dc8ca1937132be585438fa5e9ad2c9726247467a6c28cb998a3b2f26b0991aec2a9234e9134acabcf4774b8c7c8c5fc549727ccf5193117b2345c9ca99274593e14e8b0875a97c55e7a6d9892f504c4aeb358a89f26c37873478fe8fad426d619a863a1a8df23153517a4ad6a5c8fa5311654ebe8fa6c519164f95f439263eab52e13e4da5c93a75430a61950e4a882a1ad49a9616b95f4da8d9f1b)
(k 7 11 0x286256128acc485890bfe36172a34f49784a662c256c245c8b59898b1b4cdf259c7c26c91c2c49d2e26d0942d47535e957958911362d636ff90817cc545c6c4d8b7998b2c6d8a97109af97a2ccad4693106b4b4da8df313043ccc28e464b99f574f85ca8c7fa4f0b2ca136859ac24a5a4e314b598c4d7a213234852b16b1347d6701))
(br 132
(br 90
(br 134
(k 6 9 0x1234bcef2da12f579a93116673a1a8c329364be2e7faec53935919611fdf25688f8a8872e3356784da2d172a649bbd2f1b2b24ed3125e7a48cee25c51b3d5b27)
(k 7 11 0x13144d61262b33e424d323693d4b9f259bbc4ba3e1c4408e2979e94b165939774311345e7a4dd5c7793258e7b1b2467c89b4b84b9c62e0e69777d86629526a47df24b8cf25ddead0b225d2733c918b9678e6818b88121c39936995e8399333590e9733dde10ebb296a32b56701))
(k 7 9 0x4d44fa2e85252bd0e2b32749390b172f9a189510ab39e8b7c5d2709b4a8fa50c6e62ef17a8d8b7c5cef16f97a369548898c5c4bbbe662f49d2863fe628590c647c9294851526b179d91928a9aa332f087b7d0e4654d432a633d26919472f8d92f2ea7b25ca9b3d394564f0d))
(k 5 7 0x6f122f9263212cdff192624ecbf1164657f574e5ff0d))))))
(br 141
(br 119
(br 105
(k 7 11 0x227312529ca429915b8c91d9e890ad66258942ff2269885aa6cb0b151942be4254cf8c89529cb1989f22bc8550c242a68a585315a9272bca9848a91529ead4af9cc340eaa916a57ce61a4f513949398c85d142588e24aa5e12ad)
(k 7 10 0x12b13986a2690856a4c31ad29b276f984abc4e509678b9224ad44d5e244b0a62c542449ab51640c58c252121af9039a249781cc536b52423fd5a40d2615b03085c0d6e18c4cc0d6b314db1c8487d5b848adc24662855092109195c0d8a2c285242ff16e9e9330933d2a4250d2650305f488953c8b54c84a92f0940d0b314d87312b819ac2fa5572bb))
(br 107
(br 105
(k 7 12 0xc615b1954cd425456a333584a7ebd12a25e269bc84b793729e1317089ada7628c5ba777b2470931897247714eea62dcaba1c47af53e4ee7e8b89f04aaf4753d92f0909b9fe76424ea4c62ef156c352b)
(k 7 13 0x4ac5388b2e5175185ba552123c5cc94cf52a4c55a0e2655848a952ad86a8c8a89998a6d6b0915a408ad54a424ad0f4d88bcc45692a8a8895b884cf5310cb3993961254b916156d1f5a9c66b0d51bc490af226b294648bce48bc544a96e51c85f6475218593d22e13f51c5d21a896ea1a6b3124228c8b23c9f9ac4c5193e90c6612eb))
(br 125
(br 117
(k 6 10 0x810a96189ba4d5e50536851165eadcb08a313742c867a2875d4f6329891317b318aa8449c8598935273178e8c0ab2898faa98ca8a4c430c9b5b2549ac4d474de2aad2262f53931e520f94ed4632b9)
(k 7 11 0x172932428aadc33e1a8a9538c972af10a2a4c6c31360be8a9fd3f618ad2e59e4d451a844850ac509b51ae4a09159b97226e26ad578ad2dc5ba8e630322e3e6060d62556e912bcff26d4223b0d153194f4959864dcc4ff53886a649c936515394cc0d72bb14628c51c0d0da28a326cf94653a3fd6a56d3f2b2f93fc4e95319141619fe58a3b1533c7c89b1f3595a9ee51cc55ac7))
(br 98
(k 7 11 0x3dcf91437fa169b15269a9c2c5e21e33769899126af2e490b0c56bc54e15b0334c2dc8f4de629dbc4cf4dc341f2eb2a5863c4ff485a71f05f2870f61826d524c4a2aa50af969890abc9a898a3cb75a88590be5d633cbcd45210995a89b56cc6064c4a9cb4568adb2be475c844d931479591873156c35e313)
(k 7 9 0xf128b091d73528a33cb0abe124d5275a8b716f3116f1d78be45b89a935aabe55e2d59f0308fa09359c92b0ea819ef39488ad1f2369d4ba936c72ee122069b30cbb1124aa3ea3788408a749abc84a26c333cbb12a4258e7ca6d6b0d)))))
(br 151
(br 86
(br 120
(k 7 12 0xd613174ad0f3148e8972cb3148e06103516569fc750f75c0445895cfc95cc60660e462a498a6c91a2ed769c342764e57d521f298a2cc381898c0c1e55e7cc3d3628654a4e8ab5c45abcb926d4630c9b2b284a2ed7699094ac8aa3af92c24063a98c0ca2c5dd713)
(br 132
(k 7 12 0x5197e31d1d808c72d4990d6cf86c8c434b3a29012a49b9a9578a87b2ccf9455315ac4cb08b589897142cf28ab34c4c7809233bc57a5d150ea518d650c6b5aa2a9aacc898a39db3e1b0327620461899153892a589352c2948955ec3437c5dae4d42bacc2eb3cb177b4c48e2a5853516a8fa468acc5ae13a5cc0cf91af1727aa8a6335898951a154a3b032264dd135ecd602eb)
(br 138
(k 5 6 0x4ecd7159759af191f2a28c0bfc2a96703a087bad6630d)
(br 90
(k 7 10 0x2d3615043aec247cef9cc747b91381ca47f8f723b037d91d899af311725a52381889a5303b08c0b0cd3166349865c90e9ac0e630d172276b3a2931594949371d11667a629f8812cd5f458193526a23caf33e8b131025153254a6a31d9f1d23a9ac7dd701)
(k 7 11 0x1ee1031d4655efb35cd33bcc721e30dee33c9a98f013bd134360640d1d4648e8bdcd68b0175a74166ff698b323afb7b843be45462677ca42763a47440b3d3fa2c049a844ceb412d22bd9e9fc068b0d818d710faf93926b518ebe4204717c89aa05417d9ff190c78ea6a26c2393b2e9471d2f62ec4c9d98f1fa2c05d6a9)))))
(br 76
(br 125
(k 7 12 0x11d272a296a908b998c5c5aa8a4753190c344ad1da285fd145496ab34fe523150d9c85a98b1d03f579539199f4590848936bb17259ad663031661fe5620647517aad445488180a57459485cd16629fa72062956a2a98c82ba5440d944c542176034507f4d97e153455d9225bb1642eb)
(br 117
(k 7 11 0xbd3c51f16a5458a9892d7882d68a54ec2b984c4cff4544292d485fe54e2a5c8b324690bfd8a6bc648ea625c9ae464958b3639e24ec76a222681d961226c5c89b3dc0c7faccc0a125f8555c98abd968bf2124d8329ad7f0316a95a1e8facc26d9e54c89caca35991d5faa68a152bf0dab3161ba9192cd1fb2ada851d4959851f4bb450a2a6d5254c735996e5fb164301)
(br 129
(br 128
(k 6 8 0x1668710e53d4e21d662ecb35fc242ee1231cbb788b34acbb5aae49194553a260d56635abcc0983426462a2b2bc52198a8a9b)
(k 7 11 0x2923fe631d1fea495d2c76598c845a8b9122c52d652788d33c6628ac4c20cef5d8770eef15c9425195e2d477ce4a18ef5acc41ecef7f94357c843a92a5a8b53b87b06b4332c2566424f111648d768724245abca32e41f4f15dcc57e16b090af3dda45a98e2a6b53c70e84cc490af677c8c5bc55370d))
(k 7 12 0x2155e2bcb926de2a325626e2652d0f4544d9ff2b63842a2b570754c6022d4a5d0ca9868c78cc8e120a97f9732b7baccb0a66485fe48dee45453d45598571fd7f093c459859bfc62ae5ee2fde32b8689b0ff59c3c29de28794f4fd0d84a4f234ce0219f3377aec96a3e87a264b51315398c25ae2471d2431912a2566244e7b09779e2d3))))
(br 81
(br 125
(k 7 10 0x11f190da4c48953c34a791d57acc48ae494836c84a9a289d4a53f48e024a6621ec5ec8d392264dace1a5849fa743f936b52fd7303145988c08b949c5e522d45aa55458e8a8c74bd4d6022547fd447fce49d8c86a52b492c2438ea5ec047fc6642eb)
(br 128
(k 7 12 0x2a45162661c3c5e8750ea42b3cbd59a662cc9a8b3aba6693ad62661c24439364345fc5e2661bc428667a1cc3092af5394b4ecbb33d7e226872bd6624698d3c98d0d1317644d525aacd37032262dd7a5144ac8467c0c1ed9e948eaa926a93a3e90af57e22c9fa6aa919ef96b81552b0928aa90e21c61e89a3eb513f84a425b4baa868a4257a854d566eb)
(br 134
(k 7 12 0x10f0e29dbc45ab0c3891727484ad50229d16455521d5294ed174ab4c8797b1ff3b1418ac4d3952da65d8ff2bc8b26e064c42456546d849aa84409652437524a5451552a18d345d1a4a53b45d2a8986d152a5a47615056a7184acc7f92384826f125d1762855361818a940de2bf28a2ec94dd44c56a7184a727b8c4c4cc4c8de2b9)
(k 7 10 0xbb13b2cd217f90aeb1662050975867bae067f8b2cc481a25e228aeb1670912a7c8954d8e2f10831ddd69d8d616e3dbad3b29d37035cc4c8aa7e879e245d232a24753d78c4c4662e49e269ca2aeb7c89509575a473110a22e957ca6b1315e759665cc6612d7))))
(br 94
(k 6 10 0x12b26d0f18b130ca40513459f640486a27314dc0d150d644d1650a56d312e42acc484d72fcb3809377d881cb4a990b091364f58a5fbc4b545626eb)
(br 58
(k 7 14 0x2a50316b2b0b4c0cf194875c0e5a69a631347c7b842acdd7191f657662576322cd2d0a1a2bae03211033ac63ace0240d1377c2425e265d85a94595cfe064fda67d845ad484a6c9728495988a2a44819a67baa42a68b0959c342a52250a62484f14c5ae2a57f15)
(br 22
(br 148
(k 7 14 0x9d2a41ad2a2d436a5515ba9242a4c72cccec552a71091629733926231d663c49562a144056a2446d62a2a2029d2123ad528a9c52a1d687b15192fc1f71f01429bc779367d9a61cd0344dd651515598fb1aeeb1debb2067baccd32267d8832ec9b81a2a40cf7599a7591767587326e062a56669903434fb44d3145463accd3ac84bc0ceb18eb32ecd3afcec1240cfb2ed3f2ccd32067da122ce26eb456a65d)
(br 157
(k 7 13 0x12f031debb3ed1523280bac63952b31d62a5664d9766998a8a898c0d133ec39bac54accd3454131d1e280a324061256d318690d8ad64909313c4d386a3284a020a745c0c8caecfb34c84acc629f680baefa0ef4c5167dc0c90aec39bad1534c969a663a2ab3229a41cd165d9367d8a9599a64ac77c0d133ec75accd30784bc0ceb18eb32ecd3af878c3531465014251523280897848c5868b38a826b25d)
(k 6 9 0x119759f681945424f1899a68a97480a623ee323be124ad133ee1a8a90142475c653112a5a98b0d456d645)))
(br 148
(k 6 14 0x13a650da48b14449216bad4a92aa34ceb16a90c0c9ec26c213a7890337a1313484ef464f724212f0944ed2adc36ea950fb40606459665498e425de852122857f15)
(k 7 12 0x43cf1095809df094e454c75d86027d837aa76598c842ee4242566549f663c64406567da266984ab4ca959c347586b6bc54628a2d84b380921879014c6268f8809217d98a9cbacf78c93334d031725fbae1249d2b16afb27e59c0c1752ad38691322661b5e2b5f))))))))
(br 156
(br 86
(br 125
(k 6 10 0x94c351d3e4cf4c428d5e618aaa8cb14c58f1508a93a811dc51aa4b3618c70a99196644a2a8157bdc28dfe26f1d8b9351627baa6858c9554c62aeb)
(k 7 10 0x22e851630f1e27bc7c61a563fc8bc256a578b313f0b43c9ea3f09698a906b8cc2c8fa6b09163151558ba1ef175b5c8789b7888abdc57966f1858f1618a91434d9ee51ae454a869ba5658ace063c48598a791fef71367f88acedaea32760cb554d5ae62ac5a70d109408f940d0e22cb30b384b4d62ef))
(br 91
(k 7 11 0xc7122fb21642e622067bcc5f610ac777a24486160c37b9d6b37d89ec250f77c647b9211370377887b4c44c2dae1d43dcca3e83aa45a654d144c8c37ba12589531559c3447c6b3a83dcab0d3ee8ab908fbc4f72ce167c92907b4892e4d95f0d819f61731940dd6c5)
(k 7 14 0x19486bdc57c0c5a8c79887b90ac73ae320a7819a6b52b67fc549d91516afb34e9ead8f18fa862bcff4549b859943288b4d90b3ed1f7f94316aa5b4e127186acc7f838d4cff3ee321123888aa34b59db4e1ad7131848b30af789ef0b30e1a1d493a3b033ddf6b9)))
(br 86
(br 120
(k 7 10 0x3ac28e131f10994a3a17eb34c60640d0f3acaac25312d5f3131d681a7e8b9231370b40c2563aeb6392323e85b1d0343c4fe3a8fbac84a3ab2a7a62abd67010c3226a92d8c33f90b2ccc36389dc7421f134dc8d5e1d48facc1955e2ce132316a3ccc5470d)
(br 132
(k 7 12 0x18e818d451826e1aaf898f92a5864048fb0d8e778af819ec435521d4419133a8a2c4d019aa32611ae48e0277a3285578ef434b38c3012c53163843b1caf15e4fd52a31ac518b7033dd6ab313b9a831e464fcd5452f60248dae2fcf98fa063e45995f3540e26eb)
(k 7 11 0x1032baaa8c28ebac7d84f98eeb80d145160212b1d18a10db4c4e03458183fcc38cd75ee3e4a89459a82a9e49528e3b012564e98e2a69ae0451c7559506bb1975aa45165230cb3988b919e7ccd51d186a0c361e2631d256938aed663e578cf26c3db1cb328e3b01758cf474f90af3ae9625259abd46102cf5a6270111d8090d4a6967b8a389cc606b5)))
(br 117
(k 7 11 0x314a9d7450a431d21ed705ca8b2d87850c0d3f4acf93163a146d73147314551acc9f90c043998a28c5f966a92ed2a404bf3ecc5484c742c643b8634eabe8784d98d5e2fd524760626293ae53e4794b17ef12a56713)
(k 7 11 0x12d21ef121e0db1d819fe24d1d424bf859af3f17e44e067f84ac35ee31480a6cfb3bd6a28a78ae58e23a77a4477c249b31d7731186899f61471340cbb3ed2b1134ad86818c5435767ddc4c640c3d937133ed7af90e67f8950ff89a1e8fa8de207b89a3ea37b90f2430b40c81a4284bbc4adee84c358eb3)))))))))))
(br 120
(br 134
(br 98
(br 97
(br 121
(k 7 12 0xbf23e367325615e3615d3d9fa2c4bd165494e58922d308783936bb2b62fd1346d5b2b88f1ed4e5d906af08ad2e2e2bca3cfd03958bf0ba9e90f598d8a508b8aa7eadd649591b5497731979fc4be2a22e268ba370f08b968b34d4bf8ba068788332e5e2b6a72fe36f7)
(br 139
(k 5 10 0x454a2abc8aa2cf725e7b97f1b275070a7a8a93abe5644d0f459364b8b51162ed6e368f)
(k 7 11 0x1311fc95a37471965b8935695b52ccb46ecb2f25a95a0e8188f8794325687c9489b2c879a707056c4e829a9ef1baf98c7b90f4ae8e44e3627b2b296879ef132c63f8adc4ebf1ba090746e6a2bd3f13645cc4a50f765a5d070da5167e226b59888f529764c60f83978af41ccb2b646752261a5459e89090f38cf60e4ac7334d1b478acabc7f07b89a2cf721e5bcfe5ac6d5a15b1b25c4bbdd9687)))
(br 90
(k 7 12 0xd72b4cf22245e1693080a2e2611a3aa2c9f1ed5e6ba6ca2a4e5c8f7478a5abe0e139ac861a2abc9b56acc9d87710f075caec3dd6641cb326d7226c3d9258aa2dae15a930ea3d9728f0934083da1d1658a9c44d169b35d0708d22ef7a2846a732b89a76b357bcc2292a4391326a49a27272ed3a0636bc3c43c9d1614c9b08f6786343a7645b5c2552e4dae49311521d17138d84787143c4c21d2eb92b5eecb)
(br 69
(br 121
(k 7 12 0xbb1533119eb384565f4512b979fc914f50f98a6c4196629c24cbcf74f50b59c3dd063888147a9626af76254f2ba2abc5392b4bda68196e9f99e52d2f57b5c7b9252d28aa469114f40891a4a81a5d155e9794b283474f53153e1f13)
(k 7 14 0x2466babc6990f130af599136992b8da3c4e48bcc5a615929cf3451367f25e6d0deb3528b4b4dae4391b14b0f1fc85a46505179c8b39294b97d155ead1034dd13579312630b0435792f1340d366b966b712e5d8cf879a64bc49c3dae4e487cbc979478d9ee9cd052589a4ecb))
(br 83
(br 137
(k 6 8 0x27459bdc35d969740c4555a42d2623d66081a29ec9b46de6af13eafa5e14d2f4451b4782dc8d3125c529b55ad3)
(k 7 13 0x91a17112c221d2f3288d2448795a7a5897e4dbcc5e8f243902ad0bb3c92e2bc871ac973884baccd34796e0469dce2f307b79abc9707779b4e8ab90953895a3cc36a94ad23cf21e42487b0ee8779a94234f29b5d91714a8f2b44ab2d2e1ec24b2d5242c69a3cb717612a3baed4a4dbcc1d52acb48cc43d86352ca9c6d962751b2563dabde6237231571d646cb0f9456569e936f345c58a7a1e6628bab5a6d7))
(br 139
(k 7 10 0x14b12ed312ab324c4c57653cd720d5e2743fb4c4688727572bb10b4191243abcbaf317e17a44d029b20d5e7b87b9251e6ae10261a290eaf43d668f1660b896eb3570974d9261044b9e47120567451fd5e44c4b9134fa9457a269b35da6ad)
(k 7 11 0x2bc5bc4c0b6af5696eb34bc899139792b83b4cbb176256d72571369b2c28a9b698b35d85d0fea29232b43d5ef320640c6332cc20f248b2c4843ccde954dae44dab458837944873cacda63cc51ca61fc37bce76a520e3b89b2749f308deb95d8ad15a9f2b6d328a9daed0333c4787b4895a1e447c4c92b32265f8692448312f4d9bd02276bf0c31359bcd5f25))))))
(br 90
(br 101
(br 123
(k 6 10 0x4c48a9666523a2ce4f2b24e43e26599dc8e8b39388d1f28f47c9e91eb38999e7d11a2c3354ee4e8708d4b837a5ccf3b94349d0b599f2b907f8da4e25c7797966c3)
(br 141
(k 7 12 0x25683ac42f8bd2a7235396243e0e41d2377a4f3d15341e1254e2693c7ca98979dc2c9a84da2c2667a1c4adac9d27fb787149d358f85ba4e56a2d2b4d65f15095399161948b51a0e4395b564bea3a9acf4b184a5614c9ea5d72cf)
(k 7 13 0x24e87c045c8ab881a5c8d075192e27626daf231ccc333d1387a2a3a47799e6519e4bcac4bab4519de4e9d25e9199e48ca1c7e964948ac8c9d8632ce871f5d93b50c4d53b51963012b698cf4cf8789326b234551f0879db3e4f0909b136f35d8749470109b469469ac54cf11544d23979d33d8789a9621d3012c4fe67c8d2b44e4e8b)))
(br 89
(br 123
(k 5 10 0x3e49ea868595293a6b1126a2033593a2e45c8f85ba49e85f90913516562bc1bcac899abcd31)
(br 133
(k 6 8 0x992541de76e92b48b92b22693df4924f5393cd2128256e02e99dabc9e899889137993b28b3f49dd28b)
(k 7 11 0xe944c45bcd1d28d0918e52c87cfd1251c7c14b9a9c51f79844a364a45d2344d274edd3152264fcd6518a0a3a9ad2c57a8e4a11692a249326aaf9ad1f7992326a46a2ca0a6b3f49c7983595a2693abdd30112b9ea0e256c743d03242af79845a12f3113032232750d46cf1234f53252e0e21c47d0f594f5217989b3bcb97490343d46bb)))
(br 77
(br 133
(k 5 9 0x13b5cba43fa8cf32624751b77adc56a26c713b29cb92b4d64fc8bc1d4f748974547b89946af)
(k 7 13 0x31c459d297c8c8789dba4a32de46bb1432dc45a8e4a504b6a7e77c8dd22dc992a6bd4d55f4ee5f0315e4edd25165f1316d8ba429590935caf91a26f32462dc80abe261ae8b79851b5c6b88b79a9e361c4e90eeb91268e8639dbbd773d15e10ead619012deaba7ed72bde629e265d848d868b274af1596bc6d1374c549791d4256e3a45ca74ac8e979cfc5cc25766b83195979b5cb93bc9344e371f))
(br 107
(k 7 13 0x5bc044a8954b8cf2a45a4cf5395e9fcd4b745bcc46d1e1fd253a62a116e93ce02c3212234bd88f29c899a96e81799092744aade2652d3b20267d1e065492f14f1340c79b3d1622454854ded4f3d1131f23e8b8899a9525bc549b92a22e7a928894f4a9a566a1649554b3e36a3)
(k 7 11 0x41cb724e08b7988951abc2265614b012571545a36c347ba4638ef09985b1c839e6cf498959df016187b2864d5d27713e8593f274ef0722297a363889974bbd7641d0b0ef1f51ae4478a1a16f316e8591e77a4d5e1028f41d4608f45cc48b90e35c8cf30b780c5498bdd0761ab48b877abc39ade063a49322c5cb3cb77984690285a0e44abd46087889ecb709d5ca8c97972f3087a7ba576a7)))))
(br 82
(br 86
(br 105
(k 7 13 0x13e7d22cbd3cc418b159a0f1722636916a731a25c1c484ac4927f4a85894e4b1ec6b3697a598b163859906b124c8951c7c8b9957492d979e688a3a0dab114e23d72752ce8af7116514aca928b7496692a0e47cf34ed1b50424c952f519250f253a547995974a2d0954cbd3f98f15)
(k 7 11 0xf30fe185660c301a187f092b3938c377893126458ea47d14f385abca18891128d49cb1599de3bc77c04f76192f2471f455361e47b22c23e2e4cace16c70491e5628091224c44927271722ce028fd0ce230c93c550147cf33f915405362bc3c8fe3086145492074eab3c5c46a2e16a3))
(br 116
(br 78
(k 6 10 0xf313e2fcfe46a8c5e9de24cbb3b8519a536449bc34d1e4d9f43ccf6a723a1474185a4e92a641a56228d1e539128b)
(br 105
(k 6 11 0x18d2c4a71225d8bb3e94e952428b96292acc2cd123a8915891e8b0bb3a8b323e4f9665328ca741d626d30c598b39295949d13459492cd698b824a6d8715)
(k 7 13 0x5c9e6cf1167bb0c2fe168998627c3fafc6f2f5253c8bf2f4c38d87b99e8d1fc46c2d16a312640d16235e65e97e6194508b90a8a9c95446a165562e53a838109a4959abc4ed2a4fcee474c34ee6a23a9d98655203451b4a29724a9669dcd4e24543f92a44a2a59954514f38099e4c8ea8a9e479a2d364aca08554cae42984a97d32519171d4551b1164fe8233c8baecee1626b0b46c9f93f8dced2f30ddebb)))
(br 81
(k 7 12 0x23e8ac5c6786545abc4792f22e02c321634d0b208c7448d71767142cee2ec9a8ff470a70b838c70c7309328dc7d0b1bcc34dae4368849ef65248cf3dc1959e53dee4d924c247d071e6126b2cf3de2a3ce0242c438de7ba1265589172c41a6859162e459e434e4a459849944acc4c91746d766784cc0cc31868883aa2a9524c6d253f82563689c548dc7d014d824c6c8dc5c4451ba185326295aea6616bf)
(br 76
(br 77
(k 6 10 0x45b3c0fb1b5f9fc155724846f0928fa1d662169520f2119f2f778188f2952ca8aaa5011857ebb0b367a3e77a265fa062e51385a2ac7)
(k 7 12 0x1d63688912bb18658498a5e92912ef5da9c498cf4ba161b44abbcc75dae493b5c2486395f0b49cef46d262a5062a5861b42fa543c87f3698f0b20e24e068da96ef0fe3d83544506a95dafc47cbb3dc929f4e222c92aedde4882f9f43093b5d94557924454928b246161341dc8b67926f344552b3))
(br 121
(k 7 14 0x1b576714844792e4e46d698f76185b4ba1e4e27720e539b57644c7ba3cd342d8eb91164fd2e186b154867a2d5e495a6d72c233dee8787b9748f061225ee80a2a711627baa42ea2c22e2f0b6395b4ec9b20e37cfccf12a45dee58a174f29e9dc7d7611b4722f014555b2c31329e9aa56f728a8ba430b57acc42c6a2a4858d51e3dc8baec95b1caf274ba42c8b9864eaa62212a639fe4abf)
(k 7 11 0x5dc7c5d8a75c9ae750a5acda62cd5e4b89d90f4b0ea52d66951433b9df2f5d98628695a46bb1aed324255ca73ac2d0330cf7070bf859273dcaf11657c950759895ac4c4c551b6192f18e5ea771f24a8db3d0b3dda68f))))))
(br 74
(br 132
(br 93
(k 6 10 0x993cc8fae4878a392accb7136ef092978f381a369aafc59e2a1fe364ee1e5ce460a29b25d4521cb31f33d8fb2c48e8292a7648d2d4d49ac968e0d39ac6e7a4ecb71673534e2b07)
(br 101
(k 7 13 0x9743d4512e83b4c4e923a1966a2a76a349c3e4459a72f46e268ea6a46d6234d1b8fa4f3d2da17e5bdee364b8719a8b115aa7191588595e96e7f698ad4f4bf24e4f152a611f3189a1e93a2a0e73d2b65e4f63a1266af7)
(k 7 10 0x2450f31c7b863a6cbf80c0c98a462fc3dab449f12b918e4054e9b8990724b1f13645daf158da8c12e7badd7246c8aa6ca36b8ad25d4e2965b46c419fc519ec46e2a9b5fbcc505ae1fc8f8ff25809152b5261ac83adc125724dab56203aa5d36ad539eed318e4584d9e7013dcd63cc51c948b53845adc4dab562b3)))
(br 107
(k 7 11 0x1fcfacb19f03099659018187f14e67b2e36a90799666fa08afab54e970a75693657c9fadde68188aaa5668b24e47d322cc878fe5fc551615c45e36bf6788921e3fadc4dab54ea30fa2e4b32de0245c8b8f3459ac8b9fe2a2e4b3276a7a4a838b7799bc369e717276a38f845adc9ba629aa7e9e9949b22a8ea628bab54ed3)
(br 92
(k 7 11 0x13a79aec4eb4c589354e9ee639a625f4527e4b8d34e966e93121e4aa3aab4df411e64454633c8ec2c2025369967357490b075699474556c5c599361bc59c7ccf0534d9627f6986f0d329c05461465c5a6899bc7d1a6cf17ecb4e8839a67d0923c9016994d7725112062734d9260aa9b27a224aa7f10b4f9b4755d94f2ccbf41d3d0620ef671ea254699)
(br 77
(br 137
(k 6 10 0x4ea5d03079809124553aa323e4965a42d32c7162455252ce3ed31666391543cc72b8c785a2c32d163e4b722aa5aae4eafd4646d2e818cb0ea8bab5a6a7)
(br 152
(k 7 12 0xcb132799976519632d1b22ecaa311b519a6282cb0998dbbd7628b2b14b3c9a7234fc9ac6d4f3d0f23bcf332d763bd2e81916147372eb174fe3663c2c3b923166ada18a316e51c0e4a28cb7494d32ede70104769a161fc41d665694e2e2b51b32d162b54b17f1b43e4a1cc79a2c0b516a322e858a38dcb5321d54f15)
(k 6 10 0xd321e9d2244feca0aa994493b45d3b0b2be46d5f538549123d4ccf453966698b3246d356845a5cbb5b9320ff232cd470112b4c8bb7493a45a1e514d35189d6591728ca749636cf)))
(k 7 9 0xd3206bf3bc8b8e94948b58acccb1762edd228d7e49566658e90c67bd7d4e54c745f8a907e8b59996166a73dda6196b129cbf0f320accfa31c45adcb0a4acb3bc2a5f28aafc1f48b34d6235acc5f8b75188aadcb14591f69a9d2313)))))
(br 86
(br 138
(br 132
(k 6 11 0x1134ecaf0c34e93614151b5ccdb0c30e367bb2cb354dec6189fb5cbf09b97a76af79a375f054c4c65cb6b32724a32e763cc65a2e9dcbeb2262791c501102a724c6d25e205ae52e0e809d682d3)
(k 7 14 0x25f272ae51897d061e4bda663a4a2a4a30fe9da2ed343cc798a6c44e822029945c8b234930ca959fc97a9d07ac8808c459bcce909b79cbe8aaf25a4be820f345e47952468d24d2b49c3fa2c698654587134e2e41ac8f31fd1b14e8ba76d324e62d726e6ba4e2f72d4bd2b1e63128110ea92e92f4698e41ac8d31e689996639a72f2e325a294112653a363dd1b3f98ea920ea31e68b8d797b4e62c3))
(br 146
(k 6 9 0x30c49cfe9d28693a8c20d865c45c8c53a40d4b2fd5e131a59e5a61ec23e46755185559c0423c3da6cf235c4d9a68e9fd3a16279638b324ed713a48cf93aae48093a3e5453aa6d471f)
(br 162
(k 7 11 0x282af276d31b45792654acd310f38f8d350e5693a3a659695065e9723e42c49a16af21d16196b926c7babd3224d86202d32e4c327e91abd4f6518e2c453b4ca921d093e8b331c58a02d34d8c728ca90db01618a1a5f012561ae16b348d5e6522655d2f49d0bb2898a6c97abcc39f85f08f26da64595ea714e749962e5470b918ef25a50469c2e267d19615b89d05178093185a6c8994377abd2e75)
(k 7 11 0xa30c23e67aa727f0b0fab12ca5190b23e85dee7e9d24e848d32d23f9f5099e9091726d0d734e12a331e3e18e25e275b41e1644ca09872d07f3dc91b4d3a226a757836b0d8e074808fec323669a9d46b91964b4a3116c349e025ad1b538a385cc6ca75))))
(br 78
(br 146
(k 7 10 0x2dc519651171323e67c7536e90f647d018e89b84a26a7202454f3202b730ece28c830353b99e9b1367d58b5c518a3a3879c0ca3679868084dbccbb46e2abf2764497e95a264d85ba8cbb4f8cf16e478f6d351c7c869c7c8aa314634cf6bb3bae4a3a3e227434d61e7787f205478392716e87a4e8b8a8bf2ecb923b0f1465cc9d9ecb)
(br 138
(k 6 11 0x84b2c57927424b2bf22461a36226ea14932c6cbb44cbabcd7e29235e8265658b25d0b135d1617f3b17e4d8bf96d662e2bd4ee9)
(k 7 12 0xe929c88932469d29105d9e93241c8f8f39ed84b30914f4f440d21a7c454e8499661883bbc8194665a4e774cae45c532196992c8cf12f2774a728894949d394845b9413a4f64ccfd7235c485162ec53adcda29cf73f14645dae6189ec6e1307051a429b8e95e1333d84b3ccb5513653c3cce5726b88db4c88b0d2314e5cbcd0f478c31f23e622bf21630e22b940509518d730d1149c8dc259735)))
(br 138
(k 5 6 0x424992bc8582aafd5e939648984d55ef35985da6489a9d9671)
(k 7 12 0xa794eb9059ae532425965f984236af748e2489724247bbcc40ba603350bb4c94115ecf8088ba8c4088174a6c8b32c47546a74e5099a84c90f57996f71963cc9b28d66bb0a359a5e2659674b3c32d762bc9b5196e54a9e8a6514623e1228d722457e5d9d220f0b33c5bbbc85b2c4bba437ae42c2cf6592d8097289c25362a44c6cb131529ac2426d0965d14e92e54e75))))))))
(br 98
(br 146
(br 78
(br 137
(k 6 9 0x35c34e0e9514e9093e69cac799d71708b61a0eef0ca92b298394b031864cd16204b8b0c9b5788569a0615a1ee8eaf2ddd6f9)
(br 117
(k 5 8 0x15183c5c9aa5e5457e90c0c5f9032ddaef932c5a9076591f32d764856e95)
(k 7 11 0x95ccc83b4c8b19e45d870f0f22dd2a90c0c908d77c9de34c45bccbb8b85abcd331f277b4e0e1cc52dde45b0e1e585210e987d4461ccccf81d3c48515809238b93312a99aee0e5846bca4cf4853381cec8aa1e3ccf92fcfa19f33818cf3cd972708999a565fa0e91831a1f2b27b21455963bc636190746c83c849b2b5a6177330e99fca606ff)))
(br 86
(k 7 10 0x29c3f88f599e48b97188a2c9f2144d9173584117440a62311d6f94387d19659a2e670b22cd021256d1f5f28b89ad41ecc65751320289c0d3d4589b4f9451d63be7b7121f49126879d6818a50b27d21479b8c4d662d48b9fd0316d0a90f308927d1de0d6498b5664a60745408f356c79cf5152da0592daceae4e56b1322a51cb89f4a589badf2af)
(br 70
(br 87
(k 7 11 0x29c819ecd32ec8f21e49de675cf444d1648dde4f90143d668d94c1c4819ee224547cb5c40c4de60a49c4a6b33bdd245cb30eb40966932951f2b1024f84996c7b2d56675a24798a79fee95983dacd23819d68d9f20e940accf927d1724e269b07b2ecc628e637c84d87f20db4309f491409134f8499e4498f71317489c856707)
(k 7 11 0x204b31662cc9b1264d90c59bae7e1969b30cce2547ca6c9f8d8a733ccb3e4b33ac758be818f3599f29b45ad46b98624d4a40c8b4d87b0cf42a6c8f245661d2854f94506b3891e7922c9107d899ae48b2d4ed31de4548b9671f7991f5b90f3acb329c909d646df229d66ff6584a9fc8710eb307e438ce9b27a52972619228ba9c20439a56761c50e8ba7e0ebb))
(br 62
(br 87
(k 6 13 0x2b707405032832108152cbf83a1e74a265c62223d1117e89d1df24d6436d0ef879e67c8f681d747784862247be62627c47ace1e8d8931769f1355a9d690ace0f3d)
(k 7 11 0x759363cc9b30c93166eb9f89b0954dd749f8d88f2cca735ccf3ad2745ad42548b4d9112554a1fcadb2d3e23c42a6c9f29503598d720e8f1c445c4d4ed30eb0f6a74a8952cd3627aff04ac1d722446723e83cedfe631125c8fe874f8f341c799d24392a3d20e791854abb))
(k 7 10 0x89112695142cedeb90cdc853e2bc815994510ab97c96a9b0925c91b5d867172b33ad1b5aa544d96240cb12548a94783a22b34883b8734aa44af1c5215282bc57a7caa3aa2422c8a485361153e911660526f10a37acda613e9b3acb95da5424a662cc598ff83a22bb2bcf62fd5d5249547a947b2d)))))
(br 150
(br 139
(k 7 12 0xeb171859ee98c4c338ad7bc452f1ae08f5fbdc569852a62293abceb89bcd1b29e4adee818d3122b30b3adabc9b89ba4bb09f819034b8a53f90b2269b24cad89b859862ccd6911d3211fd5e2629730c61a4c2e52229f51aba429b42da60fe48c774ce7643972619c5764bc6193656b4cd709538aec8f11e47e72b3085aa33946abdd707)
(br 97
(k 6 9 0x1111968d93f2433d1de0e35c9f9c622a90f7445d21e6af112f789875abc9783acc4a622102af2fb2b266bb83bbc898b19d53583a468893741c4dc4d1b94874c45e703)
(br 69
(k 6 12 0x5054f79c0474c0c9bc2c9ea4e6bc44445ee91ab61965993e57bdd0b0b395bcceb4be822932f4466713)
(br 153
(k 6 11 0x29427dae930835f8775b91e56bac14a54c1c899dead1ef113a52e4ac77c6d3ed31d63bc7d2dd3a44d5a888b9173074453e27a6f2231354b2c2de02658ef27cb917227a9f21cbf389f60e4edd2bb)
(br 160
(k 7 12 0x3cc4b8d32cc31bcd4380a2a75c7d2125655da612eb3485d70721655d07579ee2cd2b41d21699072f5d71312e91a8675966798b0b2cf34e4eb859270bb77a56ff8d8ad16679abc79bdd1b1d24f69277b4c2f602eb486263dd5f3ce220d346d1377879abc8fb4cb34d73e9110b44dde9fd5c888b9749972122659d3d44d2159bae0e7d)
(k 5 7 0x56477ac2911a6406072112290935486031f12e565a67ba07130f7899e69a90781a5711))))))
(br 158
(br 136
(br 97
(k 6 9 0x1071e695abc95a2c4e8fa4842be43134ad0e79be434891a1e262744d9f60ea908d908af43c8b2750e296af34cbb22e52ef)
(k 7 12 0x878bb94bbc9f8b57783ec84f93cc51c978fa4657acc4b9965dbbe9eb9152256ef41d762ed1b659432d690a1f2b599a612b839f2bb99bfc9588b0cf331527fc6d9620e459e67d69b5c25eaea28f94855e5ac838b34bd5c8fa42f7242d312f1b3e869be4632a66632caf11f7ba42b35a853d14b53dd2f2573319659c851713))
(br 138
(k 6 10 0x12b2564af02b6a631313153931a0c1c2fa2d3881be826196a852563ae827c974d39d16db887f44cababceb30cd7ac855d7a4ccf316d65f2ad26a27c9daccf357986e9)
(br 144
(br 131
(k 7 10 0xa90e97fa9c36b0caf1feb50b36186d538878eb655acc4579d6698e924d4e3a49d214959989f1d4b35a8bb10af92cd86b916bba88d2f6722e8b9a0875584bace4f60ea5caecd330dd2256af3aca92d54f4cc5492e57b0d0a7d)
(k 7 12 0x44c54b0c5c8af30dde6b975126599f25ece51b3ae26b71de224618a0b5e87751af392a61e46c98c7e1612eb921e3dd2e8d9a67593a45dd4878bd7cce626cb2822ee4616ab9658cb0cb77bfe3661c9494e5ea66ff2daa2abc598ea5eae616e9))
(br 148
(k 7 12 0x55cab8becacef98c6c32d4346cb57fa264e4569e6abc4c5997a3be8ae95791b75c2c2e87d3ce3e29c2be3655d972b196b319cf3898499665dce4cb77859bfca28fa79abc9d2d5d30f2622b5392a6ab95f54cef2ee1f413e82be1f133fc6d5391b3ac9592e54c3d86085baaa49facd6b07)
(k 6 10 0x133175659e70f0cb27323998972ec83b0c3c8a714f2330d2e5db2cf3878793dd7522c5061e6166675a5cbab4e2731)))))
(br 154
(br 94
(k 6 9 0x14e5997e57c0490c6c94a027591f8ab2c438d326e42585159d8a90d34da156198921203411973375c1c988718093629c85ae4cb4b8a703981c5c2e64293c2cf346d5ee9)
(br 78
(k 6 9 0x7cc857d0ce908439876d2e60e7bce4be903a7897a42b98f845edab983c44408c37788b56421ed27c9f5521dc90bbcf930d7285)
(br 70
(br 116
(k 6 9 0x9b8bacc9f2424c572a7126538774db0c48d4e16669d3d722ce4e22c81caccb46d86970cb5c88b2c58622d034dad495921257159d9015264e286f3243031024dd66779170ba796d30c8bcee0eaf)
(k 7 11 0x1150a52faaf3890b0143c35d1e1a50b1b11f2629587a164549f484b1809eecb0779f5726b98647c4b9a6d72bcc3bec44446c2544baa9cc345d6198877aeceb43c1c57659899c858653cfc4d99630dd61f51730d76792425894f30ca72f9f2d3115a58815888590abedb07))
(k 7 12 0x46c87db414e0214c95c554a405036197ee9117808f732ec23be724ac61c5d2115f0b2428bc0ca57485863f01095908a92e4f30f216564f780bcc1dc9da949b858d38b90b17252c85298195ee922e90871214909864a5d7753c92930cf3242eb23e1de5290aee7e2a48fa17213e5a645c58c8c94c84c357c1c8f9174ad864a43bc7e8a22caf34dae7bc46da7d))))
(br 94
(k 6 9 0x3fc52bcc5fd553113632ceb97897a6c5da94af79c04515e653cad4bc79a2e824bd1b99856abc9753c4cb88a7d565226e1bd96eb44e82136532264d9d648933cb9bc4da9e6307)
(br 86
(k 7 11 0x13b42d111593dd9d9589b30c8b2265a9872b2eaa487857ba45269f1345913102a961a0e8f846ba4566931347cf741d115aacc948d72e88215f0127707ac897b0cafa289b3a480b0cbf3de621166d1a74952c5c205e628313c68889492edb4aa20845abd4af9)
(k 7 14 0x8fb2cb71ee2ec2ec973130d4ae91077481a56b515154f1d22cc4dbca675930e5629e8dcc461a365d9a6799d7515162e7c92b29d3330d29131bea52545f2f34449da262529b98ba4539512eb59959370b54acc62e4c64307b688f9744055e2ccb59893161ba6ba8d196839868b897c0461c1ccb52513ba90730c8b1527cdf50a5b6224852744dd29d)))))))
(br 94
(br 116
(br 142
(k 7 11 0xf732c9d2569992abb27a12a9b3bd7619e9b65c3c4586b4d6564fc4dcd45292a4ccac53ccd7649d5510b3565c0415e6b8089b4ea3e9998e7bc4c4c92e33c85294b194339abc5794e52a75134d83fdee53a5c33e8a87abd6626429a9ccb1f43ea54539dc418b1a053253d16254553e8fe9b5d8af26c7f87959852a657e8993653c841955e29e4ad8d3615b0117e9d52c5d470b)
(k 7 11 0x33c90a3f0127640e02b920eaf49c83aca9996b8dbfd4516e8f86f1368b16e35b1cb30d6af1f60248c214d6b37bc4c19ca34d972578b32ec9b819171f43aad44da8aaf0aa5a83cd954a4ed5e659171f573218584299e3ec5c2ecfa99a94a587f9092122d0320690aecc74dcc410d0a32d2e26d5e63ae45987d5c8cf52c9e0335))
(br 128
(br 138
(br 86
(k 5 7 0xb313659c1c4d95389cbc9386122dd64db2c1fe828bb4c9389528d364add61d55ef3)
(k 7 11 0xa32668493397bac548e24c8995792a5b97b4c51f4ad36f325e41d46246266572f263075d860cc5134ade6a7113476563ac1055f2b2fc256eb359769b798a32bc95aecaf90935bac899d6d383acc2cd325196a5491e184a916a67612851d641ea6992c88b29e5abfc4f9321a546eb388a9a6442a56590ea4288b5a9c536cb))
(br 154
(br 96
(k 6 7 0x52c2443ce22ee3a40d0b1e6a1aee12a714628c8710e65848f729ca93eb2c474d67b94e16a4a9f48584a4eb3)
(k 7 12 0x155212bb17eeb14643d4b4fc30cce763133f1a685988d32ec1ff2e97a16124a49fc7d33485d70714a255464d95e1aca342483abceb49c84bdd660fb094c54e0b999c7c98c5c2bc3b0929d7ef30358b9439367d586ea474babac47536b53890921cb91f49b2d4599acb19d64d94325ed8964b984a8d0acb))
(br 150
(br 74
(k 6 10 0x9935acc4d8ad4b8fe1fe531d66f5193a5dd0c4592147dd65d8971726b276272f099569361bccf599764ebcc2cd2e90a66758bf4e8995049b424fe3ad7634c5da654707)
(k 7 15 0x47e824f613650d64d84d90727ab30bacb3be13652c865c242fe0637a8d3326c9784bd4cef659a68192f4da5648e0e995c9212cc838759accf5987722d37753e81166ba08eb0c250ea6a33be137556a14758a3389073e93b28d66798638bf759ec8b13284a6cb31273093638a8d5aa5))
(k 6 10 0x146ad16b9595ab30d612ab55989b2cceb5b83f8c74d96775568b710aad51d0c44cbf14e5fa2c56a465ba6e0613f35a644c96e9598252a9d76425d72f0f728eea2fc4cccb21aa86b3dc9b28d6acb))))
(br 92
(k 7 13 0x3dc978a385a8b2d4d49193d10f4e89585a5d9613d8db3da68194e59bbc578f28d923266a52553a32c42d4665967617b863ab499a8ccb16e0a765296728d996f72363ad6e34d3265a765b133cc34d9e29ca1a753d908599314db4c3f95e2bc9769917519670b23e33cc244ceb28cde859854ca765b07)
(br 86
(k 6 11 0x3bc5159677a9c5954a4a9960c3073bccb424ea14b137bcb4538871fe849fcf708d53c4d962dc9b2bc5649975a124acb7988bed32821acc30b13657a9e0f15)
(br 74
(br 119
(k 5 8 0x29c26d324d31a94cd483cb4678b516a9d65897599a626c7fcb42665e8da1ea1c75773d)
(k 7 11 0x1151ee7527a9d3acc70d653e5a47484a767a988f91f33108b4d90f155381bd231513585a1e8491b4262b310997f9134387d75961848974b46734d09275373d8fb2c519d63acb38a85fbae6a538a30b32d6533504d9fd462d5352567f1d59634c1b96a4c9a6bb598a31fd4f15988b525b130fa5abfc65baca9a5a214b39ac267b07))
(k 5 9 0x19eb30874bd365f96660bbd131de2150b969211de60c266acb))))))
(br 86
(br 146
(br 119
(k 7 13 0x12b21f1334c69884c4d168790f658659fc87966c11457fa12d39eac44a90f539131867f22644cfa84c3d1d4e903256818c189a9c932cd5e08a4adb50924d1d2cda64258f290a784a0e304d7818bf10f0743d964accb13a7b47523294f931c3a92f4e96994a468b61ccc4087d8184521f2341ca5618856992a137034ed2359c046b85b6390146d0f2cd961ed091669b295a71f)
(br 128
(k 7 12 0x45d1f186819162156665ac53d0d3819667598e5791d27c475164f8bf98c0c2a85544acc635d1278b92f23ca32b63ea8a98c5d8625e5fb1dd609b9e9ac5b55e792fc4da8cb15999623aa18854d91a6b13a7d2dc978a3ae97f3115e51ace068122e50ca593731818a518e9b0d6a35991f28c31e3e5984998a6da62fcb89e68eb1c95a768eacdd695)
(br 101
(k 5 10 0xc11fea334c5b52a599d68a95f4a4c32e61e8ecacaf88d9985ca12b129d3351a2a5b9d6f9)
(br 107
(k 7 10 0x3acd31d62a70f949313ccd38ac5c4562e9f0a36992b2bd26b32969d916758c11825a946a70514d8f6459469d1624ac8e9394c0c49cb61629d2bcfe20645a76668f91f16f15758f329c9dd0c799624ec9ceb11775a6d46f9)
(k 7 13 0x45cb318657c0d3318626e067c8b159a8c5791a455365bbac758eb59a0684a56d31a68b8eb16ea721e578fa5fca60611a5bac58e17eb129d332dcc73ac8b26d157c8a528eb116a93116579d651afd6713)))))
(br 138
(br 116
(k 7 13 0x43c57c2d2330c49d0b43d162556b4909d902af5992a15e4d91a87acca289552b4d1615d57accd75aa6661cac5788b2a895b5c4ad1ac349d1fac879222d349d0b1a608bbddc67659a4f515285d0ba34d366b836a2d8649d666247ca5a770115f0b43e3b170b2939374ad271fcd3578f713179a3c23e03136192f1fd36c7)
(br 128
(k 7 13 0x838f34a95223f2f8ecac8388b2b298b0c9b7986b12a9b69c5c256c33ae5e5444794b2b44d2779a3ec71a67591795907282872652b1329fcec8ec5eae52463d1d412a52345c9b4fd0929424d1a54abde6b3)
(br 131
(k 7 11 0x136c334d0b2169da1e43ca32dab54ee92b314e6b8d7699665796a759552cd872b07f28dae75a161466f9d8ea5a8b122235eb2618a90973fb4e125d13e171699fc974aa96aa42c5f8a5699d67f24cc329e6317)
(k 7 10 0x54986f922cc742c618acc3e563cd2f4f5f21d72b11b4d9d62235584be63ecb0fe3fd8647c7fc4d6626617637318b88b2a49e8c3aba230f95814dd7110de53bcc5562255d273ad3379a5f2b282848a730c51b2cebab88d30ca779c4df2d7))))
(br 150
(k 6 9 0x1ff2b1263e63ed713a7ba2e17ef74a6071322e32cd38fa522553b4a51785bbc4d92b45deee925e30a810fea9428c75293b1663f91f69a069b28ca1bad2b01)
(br 128
(k 7 10 0x1030a9a0929206be4c62f751d250c75995020e43a48a18956ba50ccb0fa55215534521644d96206a315313a189922f9922651aa65eb50a3c2a94498a359877a2ed35c8b3226c71fc63c0c8fa7e4cb4d3657c95cbc1fd329dd0dd695)
(br 116
(k 5 8 0x7bacca29452ccaf8598f2b1362761e2bc9fca53b85bbc529a634cababcad912a58598717)
(k 7 10 0x1434eca5a16a2cac818f940d4e18224e530332d11958eb14ef925f178fb5c3ad3a286d7949ee32c94c0d0b1828dbde56262f713a235ee5549b2666353d7df22873314f0317f0b3de2f130d34aa26226c313acb34e664cc9d9669544d398584ea5e5229c7cd54498f25fa16850a927596599a6951368998659ad67aef))))))
(br 90
(br 142
(br 128
(k 7 12 0x9526ceb0898190b5393f4d50b2bb2b45d66147032169fa2e95accc7a1b042ec3692ab94c9825391740cb95189948cc34ad134d9d72f2462065e2cc26e6a409670351895bbc95acc1adae28d3659c0c4f8ff59bad2b2523e95867a8c1fcba7bcad522da7d262586468b2cccf9089348c5da4e679664e975decb)
(br 119
(k 7 11 0x11b19e85a364dc846785d1b488c85134c91e46c4ea6667c8596b91f24ae272516e0836125e33e3643d97312264dc95129521e898b732cc609b85b2c5caee7624c5b9670b2742f89b44966bb30caf4c91b4259f3d)
(k 7 10 0x274a742cf72261fca244d3149676678cf3e45ca7b1f9a90b14798bdd154ce4244c5da3693bfd0b1312e626f795b2c43e3e15740d4e67a5487a4246ca381a2e8998911143908cf9acc5132bf2b9e92b21eb30954e99f0345e4ad7)))
(br 146
(br 78
(k 7 10 0x13f091173b89b83a26b9090a069b5d90389a4ee927a7983ec0d1627c5ba54811dd46295862c48aa2c0bb2981946954db5c879fe1ae7f2fb2726c43dae93a267fa77214ab2c899134d86ba2c9b818ff2557640491c3c9b41c8092a67c2596ef)
(br 70
(br 158
(k 6 9 0xe9226182cb95a546ba7c7589b33d2ab9424578ff5d89b65bbcbe9fe1c68a44430c1ccb304fa404219cd721ac9544e12b3)
(br 182
(k 7 13 0xcf0830157465be47d2528ba2a81a12176499ce0e3ad0922ad7546969515e848a39c5ae4d481a6b4b809967ca8c8199626c956bac465a2a3fc43946b32e4cb80a3f211171d6934a8ef588e232c672bd13132423cc91ace022ccf332e1e22e35e6b0113f4dca606e9)
(k 7 13 0x8facc9b1fe4a4eb4a9127c9212cd72cb0f33ea065c9d651b5c9a84aca68a2554b988a8d2d722de43011723cc61c069e26b03988a330d032cdfee90952528aace0e21c84a8c26a547726d132c5ae2cc4ad2a8b46cff2268f99ef96590312a65ccc4ee371f778cb1829891259ca51574844a94a991760cc44acc11892157d14b92e29ac26037d)))
(k 7 12 0x44bbcbe9a44a89aa55670909b4f85da6d6677a12256cb404ef35d1346d094a9744a9967c8a535c4a9d29891f3ae02639a8d71e70123ee94d931236ff22f0140dde202659fc839ae50483c84b132e0240dd33520241d6624d965dbbc21c8b8513bba4f380881cd45892695949f29bb68a1cacb31212cd3667df46593e4add661a123cd0109538c1c94c2567351d46b986498935994e5d8bb67bbe7a7d)))
(br 116
(k 7 13 0x22444b5c59a946ba622629da16b3268c312b9a88798acc2166227f311ae16fa27c42e7661a464a626b331c448b30e28b0ea6eda22459c4c89a369b4aa3448a4e518d74ad164f9769d186659ae26d3e1e66326c710f720a628594e49a35673d)
(k 7 12 0xc423446b2d13599a40e260c1d664d460a3597311fe8489b3ad099e8eb1824acd33d1363ac9b95a6b31424f92459657459935c48db310b3167316088d88a133d6ba548b9d621471798b711a71539351336d4f45b5454d549469279ebcc5144d48230d5c25a570722d1ac15989b1821c51a4293284acc4d4e24caa59701))))
(br 82
(br 142
(br 116
(k 7 12 0x99a56bb1dec32ccd31161f48b255762ed6692913266bb3dcd31fcec4d84acfebb4a85dc852b49cd359857c2c888dabb47dde9914f9592b7b8770a699a545da7ca70ce47a2ca385a1e0a344af30b26e95c550159b3c9084acae2a15ec328e028788f14ed313a49afcef26cc08c09a55e113313026b51ace1717)
(k 7 11 0x19e25606d70d3999ab445769da062cd9eef3e44d89b4484d19e26a2a9519e896b833d2a58e5e9946d0b77cc48f99e48445e16a327447be6264cc67c0c8490b242bb4ca8261c444cda626d771b77ae47592a5154e40c5da9c51a065d8d63fafeae4cd0330c5dc5c818d71090ea76bf8ba8c5c86d818bf17ebb3ad2a0d64dc0cc37791647c75b5c7d54a665e2fcc10e2bb23c46a8c2976767a2e9dcd64b01))
(k 7 13 0x49c9542ca9049a67314aceb4a9520a7b68859a73196a541cd362e3514c53b46c95670729230428cfe498d72d1a64d9666f06560a2ca74a92d1a73144b5c4a8899e6c72fa2ed073ce5aa95f82a5e7174fd21494956b879a4b6d1e695a0e51a6b2d59c042baa334e2e5d85320c8f44d2b13a9b45853aec698becad828d4a93b1eed32161e546699ee9390f9289b122654594e61a3566e9))
(br 116
(k 5 7 0x7b136b12165da7c4d8a722c5386f45a6d6e42d7f210f36b8a326d5e53a3a4049526ca7475a717)
(k 7 10 0xb714e2447fa2e42cb2561d69f6590710af96bcf448a2653a6a2c656a489ac249ab2c9291684c4d7e41c37974549165389ab06133d136a48aea46428ba57256ba542c9074ad13608ff928994d5e6117330a999aed1312a30e5e22e4a84baca8a6a0970954bcd7e2a49aa424fa1479b052520e4bd8628c5f9ac9b79a77176b8ff4bd352763ae569aa126ba7c79a125393261936a0aa59701))))))))
(br 116
(br 138
(br 99
(br 86
(br 97
(k 7 13 0x53c565630d26a47849d0a632dd19449593fbe459c0c11a7b22d668f8871429a95e8b52e268dbdc9b0af939a65b86f17d16518f30ea30adc918d68fb4d1e48ca5c7c5b8ea4ccacfe14445e6a614dc043586b26a6f519664196e0f635a248357846cce578bd1f23246b051e4d96f2569ca8a9ba628f11e98a553f26cfefb)
(k 7 12 0x28cb51624e8f335a2c339294dd273191afb2661ec93a8a832fde68e88f69903132f724f01598890c2a320c448b77ba2e263cc4dd1ab311aa34648ca564ad199d9358e82f1fe4e832a69a90693c4df6af2263088b2d51310289984998082371342b3c9d1358e87598c05f69b))
(br 78
(k 7 10 0x25441a8c8dad4fb16e106f914631bee4e22c5896e6724e26911a6096f34186728df644c80b4c8d87f1ec80b4e56f310651bed1e236a3266f349c37bed7eaf1f22561ae4b03578b516af9406261ad1d16f13405f69b)
(k 7 11 0xb75094558b0c96913799357ba449a88d7d8f30d638a1c91899012bc4ed0d5794789bccfb26e2b32b7991f24f0d4b6022bdf6c347896c9c49e5a71202d330c618af7b8933ec6b1ed128d598f90731c46144a344895e9da3646c3536b5)))
(br 78
(br 129
(br 107
(k 7 11 0x2bd1715ea722e8b13645ad43ccde8b8952b49b5a8d315e9bc5c5b936b54cf2a4b1261a516419360a7ac9b5214948b699842768326c7b5455e608bf4589b5aa34469253094e49487a9c5ba2d176096a29c612d536a3)
(k 7 12 0x2ec5d8a336afcfb26c928810da994cd7e18b4f4dd191ed4e5744ae4a814d83798a2fd03297d8a310729d466b4acd31259ba0e95a0c5295110f1951beca28a324251d3d074ac4898416bed029b9dabc4593b4394a28c9b5b8b516a9328c80a9c4ed4649bec18ca740a6d5f13))
(br 124
(k 7 12 0x44c44ca77babc4594ed714e29c4957ec18d8b58988b6ba8c5f94afb1e69b26618aaf7d92711b93bec8b5f96e28aaf4754e14eaf0c71d4daec5285656aaf95917418f30b73b5383b22c43ad533112a789823ca7b796c449ac8ca2c7b4acb76b897abcb7aa6a7a8a8b2551d46c45c4d36d3)
(br 134
(k 6 11 0x26c5c453d7e9193a265bbdcb588b52aec115e653c5fa9d177b93eaf35c52895cec4689390962d779895838606933b4943ad153d27a4d95e89d6602d3)
(k 7 12 0x1453dc80b4c9d8bb8ebec798f33dd161371335d6a7da54475a65d8a77b88ea8cbb49caf7da0e28ca726c83aec26e266bad52a32d2b44c6ba3a5f51d89977010299392729582fb18a19d765b97ef745c84146fb6096a3063a33ccb42cf71ac60a2d4a46c4a916f36b82fcfb51a04b5578d74d8f716f8093660c745791d146818394b16a5793f6f80b5da717))))
(br 90
(br 134
(k 7 13 0x42c9d8b314ed730ee2691374508248d3bb8a952725411689578891b54a619ae4f86194f44e067ca8a8b27d074d8438b4694aac422e9e5f53589844b5cf70b344abc4c9539a89b10cf730caf22d1a41ac826f2a451d4b693661cd68a26a7127a8d17659865875169b52c04658af4d81e90f4794e4b1368d49d1615e9b4fa0e30d270af7d4d4bb4a8f712647a6c9f8f357c2d2727693cd56691)
(br 71
(k 7 11 0xb735c969a6c31ae1370169a7c7b8f3578fb61937170673de6269907202d34d93b0da306a759203455790161826a173d02da9a354a256f748acc9d935898898b48998220260a348353ac90152857935224468af9)
(br 141
(k 6 9 0xc12ecd312232d1634e0f170c57ba0e6ba7c6b92b13e9b0d74d9314adf51a4ed1313f31968ca9a49a8d724cc55b0315d61a4e8995af9)
(k 7 10 0xb32545293f7d9e73d20624d4a14ab39e85b86b3fb0c608b340e8aaf35d5a3e459a0e539f2c1166112b35794a254a36b94f0339cdcae8fb8b898b0c9111a79b5d2a51483cc42c52a53b5c48a6ca2ab606898ae88d6090b2b68a2d18241dae4dcc449caf2ba5a9144d6729))))
(br 86
(br 96
(k 7 11 0xa38b917698fb29d3e45a943f86113f1b83824a2c43a9e0644df2d70f3458a723df223c6559a06159474c3171031aa9c9dbed4522d02af1175190e3ec4aa06029d5023dd035985191e637c8d73e5010928f4590114e255f7171f649d1d9bbe4fec3)
(br 105
(k 7 10 0x4ac6196635d1627c81abc3fb0cd79b9948b8a7819174fc6c2953e26d668f20e03536cc60645d0f14f012623fc0d3640c79a031757817e0f171713794e579373fc0d868105a22c2bd866d50883d64a28c322d4a3cdae949b562276af199a293530b0e030d)
(k 7 10 0x8925701049d16224dd4222d0d80994369371a97121a79184d20624118a79214a10639ac068a811063e49ac0cda4348690d899066521a8f458551430d06d50a226528a3ee2280a3d6643c7f2724e49c906e26d135a2945809e43f8c5a2985021e4551033790f45a942cdf644c9ba266523d162349cc2d1918502af22e818a3a6ea7c0df6202bf45b0d46f7)))
(br 82
(br 134
(k 7 14 0x14f494c3264a7c2ca710622d4e8b91b619194d450c2d6642c59a6493c5c2fcdac351bdc488f38584d6d60e64b48a9d2157479c949b1353cc0676465860da832fc958de85accc393aec1f92627aa7a9d171065391ec341c18b025751753d3dac981a4ac449c84dad3)
(br 141
(k 6 10 0x1ee7d8ba9f17e2455e1fc7b82d33d263fa7ca490730efa99a55828d1ee19efb4f8aa8c093d2a45b062e34df31d1f622c262bb7da0f354f8a713d51bde2e0ca8cd751d7c8c329c29d7e6bd76066d)
(br 71
(k 5 8 0xb30af7c9666d15e22c28e6a6d2456611aa38bbdc7b9f622e45c8b996a68d4a82d7c916c1)
(k 7 13 0x2452b4045f93b7d8f90ae9f2d32ef365fa0279216c19e9746192b2ccc527c7f27a8ca9c7bafd762cc80966bb40c5998b2b206bf57845d3c79cac539f2cb699b45f8bf1e84cacc46c0d5e27c4aa3582162599b49f079599828b698c31f6265664ec8d81abc11a9565a0661b045994e4ec9dc5df21b606254b383b4ce737))))
(br 98
(k 7 11 0x21c973e44ac4c46a6c2563a3691b1029b21d1aa708f4690141d36b310a1f7454a63a26440add8627c8dcb44a656aea431d48aec27cda0d33594e419b5024d4ac974168f7938b33ee7679a266d1117bc751226f2123c485026d25a308f940cfb26c5b59272479332ce6e8d9a49bc751a45c1126d81ca41f66d8189bcd48dae91b8e99453e6a53d762c65a4b42dc7bb88f741c0d1a2ee3a8123d22af)
(k 5 9 0xb714ec31162cdae162d7018d756251a42c336b4c928a2c7ca741c4fc9e8f8fe93a4586bb)))))))
(br 90
(br 134
(br 123
(br 89
(k 6 10 0x169256949d50f2069ba52445213fe868d071071a0a031396891a2cd49591e53d4b89b4c57abaa2c2c3a889ba92b25c8f2bc5d92a4891e448b6c25643d91f49203454bd3d4a6964b45849f694066b27)
(k 7 10 0x122bb17631c79b0cd71f0c32f9274d430d2b457c8952e52e52c4c9d9463e4c72de26256f9295a68f15b8da3e7f94b8986b9489fa7642a7043c9d1611f273ba422c3132e48ba267742d2e4ed354b44bcadf2cb))
(br 129
(br 128
(k 7 11 0x2bf2f06b2b26a26c7b5791109baeca4a7495af3f25a176699df4f4d5720f64dda44dcb5356ba4f23226495ae958d71874548536a5252ac972528b0e04b924f59087294f238d146a1c42088d38a6c94a4a96a5e9aa26dab3)
(k 7 11 0x12b32f2d12a24448ac4aea9dae9ba873f0e24ed761ed2749acc9586b2c2a79dc1c618d64e45bcb4a34d849acd234ac275af07949071de58e0eb9276a71222464e7faccb69de1c5721c6763bdfe9b5dd1c7f8af779431734f2bd4e1c4ff12eb71deaf4da4e14a91a369b112af27cb76b89f4ed27485292221bcf21bd3745bfc3da4250d2544abd670b))
(br 135
(k 7 11 0x77a6c52b2c79a86486761de4e8daec919e67f8ff1ae41cef5dcb6823cd0712377a0ea790cf41df399da8a7992d3cd45172a2aed2290943226ef3e43bd72f31392edde79b4e831f12e91976598cb26cb3798b31aed383a4f2925a5165626cbacb449eb2a0d162628c4d94723116a52cc4b6867328689a8a9765927123a0adb2d15b9dd755925693d15a64ec7fcacd325b234fcbd30290a957701)
(k 7 13 0xf309cb0df31f136778b6d3d2728f135160230e3f210c24e67657436d149f9ea16898ef176255e72914f3b95f779e71f0e60615cc8e9e53e76a295e2ce27019685dd2332e7aef141a7c1d0b24642e0f2925653e4661a8b0144e4211f1f1963d847c8cae2dc9f2be164d63e5d927011de89be64ed3))))
(br 150
(br 129
(br 77
(k 6 12 0x4eca4c1c9190708990a22c746c9d3fd765251158a53470af2228395e5225c7b1deaf4e898add2f50d8e8985b4f646d3d2b0bba7a774344c98875a7c1d7301)
(k 7 12 0x31cb724e27d72bb3dc13f317b8c78091b6293a2b6531329e34d3a53c6995f5da76775ca530712b1ae222267fa772199873274a59769dae602ef222247214e8359cc3d94645a741fd46b980b5c31d727f8912e4f94852b7b8b90c1bfe2347628bb18b2141e524bc9d873a2abcd744c3d8352f8ee4f90e77ae602b3))
(br 123
(k 6 11 0x40434d7248c7cb0cef1f0af799468f0958892b7f9012e52b7cb2c5c9434c44797327888cb4c47ccae1e4ad437facc11e958b859a3e6a34c95a1caf2f4ff166b927469b1e023144bae49d31e4313)
(br 135
(k 7 12 0x1ed130d78da8c98a76127019593b899166bb4c11695c048640495c4d26b311b2ce0e7fa2644de67795b2bcd751463cc4ada56b328a4850a53d2f1380a6c89931242d712e24d66b9809312cc4acadfe26c50dff0147df2cb073246c74d94f4844d89b4a87763885255660f33b77a430103be54de254a21a65d4384da44eaf95c92b05fa78b795a6c1fe46cb7f9e6bb)
(k 6 11 0x18665a52ff151137137f9e64c44dc4e02176f90ef5dbfd138db1c9592724e4dbe62231cc148cd727d3115d93a571113e252856396690c4e024dc5d923778994aa2eb94a51b44c2e6025dace0ed3))))
(br 146
(br 129
(br 94
(k 5 6 0x29ed711235e165dacc458b72bd1344a9c908af808614e6529b)
(k 7 12 0xb11fea71668d80ee433b265fea48b32bd730b2ba34c9b29c9f1fcaf5cc04b889dce6fa2e480acc4ab0459d363bcc6bb2918252a7e7c8ef1164994e2e576770ff53a244c58e2faff8593194a6eda1dd2b304d7162a515e8d94f7f972a71ae948c780a6eba7d08b858ff1113dca44a6bb019f96d9192124253d3baeab3017c8b2a543fceea7225829d))
(br 135
(k 7 10 0x404f30694edc4b788d45f0a3fe575118211677cf5e7492fa276da46a54809e622f0b3cefa2030b146ff49cf39ec844ae7e0b2f33fd4a22f013be62287014acf308d5c94a4adff3d59d746ba624852779885a6c90b2cb324259aedfe32c94b5caeaa2ff242a8cc602bd)
(k 6 10 0x4ec7d2b44c8fa269b13105cd767717808af53e1689911262609129e895a3567011de236268bbe64ed315e49c89936c77d89ca6c4d9debb266225865194ec17f97d574bd18689c7c4eaedf31b)))
(k 7 11 0x23d170ca196a3130d7aec0c528c18d8d7236898197629d014d85da270120289a558e83c844fa9e292efa28b907d2228bacd72f70b9a7c1c4d8cb59bfcfb908c3124651696591345d668f1ee3bc95838c32bc9b242b98092746d07445f2d32ba2175d808b94dc9489b5cdb425d312ceba8590a224c50156c0e6ac5))))
(br 96
(br 94
(br 142
(k 6 10 0x9d0cb2ce1699bfd071f6539275d8cb41e169a9af1b31d0107dacd5e224fa1cc29c9d99a26cb11ea31fd4af7)
(k 7 13 0x22c99bfc81b5cbb0ea7d176af08f898bb28aa75748b8d8af14ed7818579171f626f7227070a77ba1694977039083dbdc4594659c0ca523ccb2ee03351f629451c4c29c2c4594632ecb29d1f3bd335dbfcd78d8af1af011962ce1648ca75dbfe1e28cb3404892bc7faec44c8dbfd123ee3251a9e0725))
(k 6 11 0x9527d3d20e7da023dd011fcec485f683a02cf04d7b8d37c8fb0294fbde7a80c5c7c93b10b17226c73e4a590b8bacc9522e44e52c37b8fb42c5198652c5c8b3e63630c6192b96c1d0f22da6ad))
(br 78
(br 134
(br 105
(k 7 13 0xfb4f45c48a2eb11734114faa891b291f162b92d313a09d47c8b6ae5274ee0325122276f3236f940e4a27c4fac54b391724587b8971422e69e7b3ad94fa244808fa7553aba6794129c65a2d4a5a4cf92c841ee0290836ae4af47443a9682176779367b27b23075a0a5c939ee58be47791ea51ee88b3cfa16e85c4c9133c9e976a5458b9102971df23232f92423ea947ca42cf2767cc054f45)
(br 123
(k 7 12 0x29cb919689cb4678b9b296912f7529e42951fe28653aec3ac0cf33685caecaf44c5cb2d2e49c5cbcdf2132b91971367d151715e1dc46b2d6250418a64911068b216a7a28af2e424d034cafcae92fb4b2e42a5)
(k 7 10 0xcb29d193ccb941c49890ae5e6ef16d7f92f52a3a3e49194af333d01a2a6c939363e480a428d99e9b8992b46c2ea6cef5d8b91decf2431322d012ede6c713642c5290b26e8a94cfd075794f25694bfd272824a65a15495c2d47a2cfc4cc1c2fe164edde808779165d4da957703)))
(br 142
(k 7 10 0x91c1c48d4ef9242ef2265053651451bfc33e42fb1767dc057ac719e515462264aa8ccb5e893af451c5c8b3e5195285ba2cad94a8b99ecb1214ae4641aecf962bdc10ac79693f25b2b628a728a5cab453a2ea57b87b48c91b15de22f2d0ef968ef2547b90b14a58384d9610c701a289cc5c7b90b15f2d3)
(br 146
(k 6 10 0x294ef266063717c94a14b2316588a52becfc90be5770309181a022bdde9099e899111722ec85f2d31237f92152887d647d9f3451f27f9e680ae58e5b523224968af80be50b07fbb87f80a9606bd)
(k 7 11 0x40c24c646389b2e50a2e47ba052aa2c844cc6a2828b4aaab010f9889197b8f9698cf13f3ece641a4649d453fccb87aec45dee55df2d3908f341cb9246484cf659e68bbdc236028b877c4e0ed325653d174448b9f93b22f1383c0e5ac5))))
(br 144
(br 98
(br 105
(k 7 12 0x16d13d4d47d57a244687d57825ca73d53ae54525418ada0a27309718ae51b9ea942d3035c9453e8a5a068d1720fa6781a368fa175d9a91711759bdcef16620663079e82054e59a3483a64459dea52164b92a4d84ae360eb98e9e4858b3117838f781db66a2e45c87b265670314f5782ba656707968a528a9bbde3a91)
(br 93
(k 7 12 0x42af48d9313ec0c4c6bab68572e4989694c4db5d14e4daf607350977f91b1e54a4298642d722f43de36a512e4f9264cae49b41c32e4632d6695bfe1f3d2762530346d5e20e598754dc0d721f525112c325249522994cdff2d1329d96b1072b4c61691a362e52346df628ab3197232174341e1f1d)
(k 6 10 0x2271b13e29516fb22e5162647656103452e5f6b3122224fa1f4795e88541c409727d11a18df28ba52a1d74458fb338b342af66a53ca79675f4a545136bd4ee5b03)))
(br 94
(br 99
(k 6 10 0x3ea54b90632fd465d88d96d4953ebb226475f6cf0fa172fb22c7d9a881cc64a33c9aa96fb8ec053685)
(k 7 12 0x16514a8925a1f2b942c04208bf41cf2a70a54589929535041196ef45598578997facc3aa8aa732c3ca54a112a4750ab90821e4ca4aa9546f70fa28c4cace5a21459c0e4a32c93bde3a1e44ca155e0ee539258787bc75254d453c6c730b20e539fd4a4c52553c52bfc42d1b7f834bfd459696d8ec3d36bb))
(br 134
(br 74
(k 6 11 0x49c85cfccf202538fa1eec32cca52e47d368b73dca748b4c598929eeb31f52333cf2c70fa40dfe22d4a47d2b41d864044c901a29233ebfc3eae4b29a580a4aa53c90723a4a58692db522bb)
(k 7 10 0x13b0f30110b59836acca7458830eeb932c3aacc8951bdc448b33a89fa6c1c891d16070b49c5053b87bbcf247d0b2e21fcef87cf4aac04dabb10b289073bc59bdc53e8aaea7679cf4f241c3e91b24dde839e661cf4dad3))
(k 5 8 0x14541d432e44593759a563eccb2e44499eb3518cf12a395dbdc41cf22e5073e467a365c9e67ad3))))
(br 150
(br 98
(k 7 10 0x214122ff4cacc4c90124aff959de2e4a0996ff41cf359c3c93911495fe9489b618851f57299c0c2cde61727d838c315a44e2e61acdee2e52923280a0e1f46188a1494a0e1148b2533588a4a9181abc5249f45dee163172ce0e102af24ab315eb9818af1622a71759bdc23d3e7795e1734121e99495670109b8b88eabdde43d1d2456707162255865997630d25578972cc9b5cc0d0ad3)
(k 7 11 0x950a34abdc67867c45ee8093133c186766798e45c05a6850b7b29033dc8b9a8459365cb1cea16626e070144488a4e5caec59972f70b720e8fb4d620b3bac5c53d8e51b0dee09b3ed3c81a3e7b9dec349576914ac3444935474a29724ad05517b9254742aabd7643c4491367b1c40445bfc93ae51d519130551c5168bacd5ef710243898a071949cef20dfe4947c92380aa6929e70f119a8a03034daed0abd))
(br 72
(k 7 10 0x16146c2147b166af8182fc0cfb2510f6988bacdee7dc7436828e6af718ad38e850d774713b81c2c22855458895382d1b586f786a9434cb6cd4fa22cff27e14432a656667bdc4c9eea58e8c323ed308b59a7e7cbdc1f47922d7630da62ccf9187195a52b7b9d44ecba2991e3287b9323dd16bb2162c516d33aa961b45)
(k 7 10 0x31c57a362f67a2060644df2c51f21368d8190b3fd311314d90b3155f0323e87a06c75ec942b492a8241d8a52aee1e45cf942da67d8b3143172ba9aa167d90b26b132062ead15a4fb149a845acccba0af5ef1d))))))))
(br 128
(br 138
(br 86
(br 99
(br 121
(k 7 11 0x4bc9798675d6c98841d155e4bc92a0c67abe97a3d337589d2cc4e9628f4bc6161cac1072b5783f9ee1220c92cad2375afc21d2784847c9d2b6192728b3352c7f57bec9384c986a7cad0da392b9192b49e5e25e871868325c389ee8b1ac8f53e6b13)
(br 151
(k 7 9 0x9592b43a4e7facca988347e5691a06c310d619325199f132564cc7e54c8f4ad164ad86154c319e40f56254187526a3f59bac8f94116a30cad6616b2b20dd651484a8b374c6064341fe0cbdb3c0dcea99276269b)
(k 7 12 0x11ec3123579feb3146958d713137579fea7823e3f4b61869c7d3648c93ad6606671f758af2be41966eb40c9b30cd39596d26a5463eeb23e9bd14679864dc74ff08b3dcc1a3cc5f711246818a324e84a1ca57d9a61fcd324e98a9f7528299a57596193747c9ba67191535f9664ac9cb734dd62daa2a634b1d695d65033fd3725)))
(br 134
(k 7 11 0x4acbf19e4c6ca146c3a0cbc5190940cc3978a90a9978fe8fb0de6f722632e12818fe44cf724e59c25034387ba3ef32d29a861accbd86b5141a5946ac8a3256b330d6528aa0a77039794f2975b26cadc8cc4a5e81cec4b613132aea2cacfb79abc4ae621fd8657a3e5e54b0ff51acf7159413f1f48d0f4d89d61d664ad3)
(br 127
(k 6 9 0x41ca31824eda62835724f114ee92b3125699f64c434ed2aea7b71a98cb1a675c1e92bd246293234cd13609412d4c33ec5a67aa0abb25525d6f9)
(br 155
(k 7 13 0x6194b3fb042ccb745853916c32229b3ed520ca8b60c0c439114bd86f71135988f529360c68bb04459367dc0cf761a8c47ace3e460c5d864253b2468159936183117d89d297252d2a5c1cb3ad32f81abc4f54b45d5e2134b44d3622e4da54bd929031629b2ce22d3256186a95f9655796a4244d6de8f5993b32b2b54c57be54b9294515fced04a998560446de6bf35282f913584af65eeb)
(br 162
(br 64
(k 7 11 0x40d3b504eb1ee5aa2e3ac5aa3f172ccba4ad03167170d240c75cad8653cb53dd5e4da36e2494d33ae8252c5ac24d326c5fbad1329e899d695a3ef79abcca7909899653de562cc628bf54b0c596ceaf1663fa6e0628367067ad627350b3a3d6a92cadd72f)
(k 7 11 0x17117ef313688a4a304d38ba2c23eeb88a4a9f25e30ceb34e3e3acc17da54658eb2db03888bf17f1f799793ac53c0e5ea9092cbdd6608c3698fb15e8b8b8eb1d6d34f8791d49d90a3aa4a69d74428f295020b4e224d463799b56621c79abcd31357995f5065e7dbad528f))
(br 169
(k 7 11 0xaca12c320e2fcc354c0cf721e2d443accbf9786327cbf1fd0983bac1fd3643dd6d310e2be8b256b561889c3d3620e9b699f61a634d2b2b0b59283acd65e7baccaca4a43d1661be49da225b65ea975a3c8790e1164ab04f734c9a89ba7c0d0922283a5ea96191113e83cacf91873532c5bcbdd69d)
(k 6 12 0x21c3ae2211eaf2fc8b26ccb0bf45b0d533510f619f61ecc322dd6f923e698c34d88b30d967dc5c6191d3ae0e30cb3bad1d5f94b15f4f4da5e4be26445f703)))))))
(br 78
(br 101
(br 94
(k 7 11 0xc135cff2264d6668baba7f89a9a6d726c42baf2a692ae182b527dae21d3626439cbc9793b92a929ea6b6f75d6426859548aa9285f20e6b20c8f62845bacb54da6aa511992aa241d17436822b299a2e4d9e8b7b066b0927b1d)
(k 7 14 0xbb1fceb2424bd335308f849063cd8688936630a50e68f4c94e285872b12e6194e4d926479af1725e2168a28b713ce6a59d47246878fe5c5fe6ba3b570f72653b4aefa8ea9f2f0a7b7bce4230c891864bea65f1370f35c10d36629528f2124dafe2e28ab8cacc4cf4879fe97a6c4dafc34cd61a8b06b528651ad0e44921106a53fc6317631a26518fe8760890c95a622c49e4b2117f2b425d69f))
(br 95
(br 121
(k 6 10 0x14b212bb2bc4cd5e6094628c7328248e4a4ca1263758b38d73b52cc326692936eb81dbc2be4a2144d97657b1502368819ccbb2bc9b4355242442bad2b450fe8494b899761524ca0dd6c7)
(br 131
(k 5 9 0x44c4daa69da3b030bd484c62133781a564f8a317a56682999bc99a984cc0d86eb)
(br 136
(k 6 9 0xff0af99a2efb48c1175f8ec0c26606c31232dca37d8fb9982ac8d2b4749a91f334588761841b1c2cc0d32eb)
(k 7 11 0x19c2948b81a8c22dfebb18910a999cdd640cbb4ec26e829abad4616c54c0c2a8af54a1a62aec44aa661a56a0bad323fc8ec0d1360cbcb694a49d8e576124cc9b295092bd76424d70fb84a645448957951529aea3212b7818a318d860eb712433b2ba514a57ca3c3fe42655f25c53b81adc1fd022eca340d3e62a644d9322954684af5d725))))
(br 107
(k 7 10 0xbd1a62973381a7e4fc579ae2f6f1462f5168bcbc818ba53ca0ab297975891035b8815187957a16def30bd8484dada692ce5bcf38bd65076993b15e4dbe5d648ca7ab3412321fd36136af51cee07251067d8a75e883b4c13a2ef340cfb4a8819f6a30f6d34f93327afb40c4cd8613f6f81d5c89cbc49e7a1ac8337bcd16c1)
(br 83
(k 7 14 0xaf34c95b0ca4aed35176618bd07b28d7661e24ba0f695b0c529fea2a065661abb4ccbc30c3dc0cf9578a2ccc53d464cb0caf424a541d7648ca32dd0769c9418a8faee663ddf69184d8a3a7b0cb7c760695c445b90e48cfb7f94a898fb4ac3d8fe43aa4998bbaf85595a2e9561b044eeb2a094b928999e8699a9030f73b424fb44ede1464965f4f22f1f44c6188f69cae8af3)
(k 7 11 0xa0a26c72bca8ada2ecc12be8a54e1325186b6895db4aa18e652bc9ba28958ec448c895addf618675cad1e8f8acadd3612b41a644aa3c5e96d92a6e5e20640c834f25e9b4ae22092a3e8b2b16f1328a2d545ac9d689a6cfb798952f45aabca092557a2ed315257e068b93247b0c9f2ee0ec5)))))
(br 94
(br 99
(k 5 6 0x29430c944c891a64c244ceb1ee5e424eb295e6bf)
(br 127
(k 7 13 0x2cb2318313176a9a129ea26a5a9e7bb2c4c8b54d97e84bac919ae212b344e5e5742951db5aba306629ea649ec24529534da7ab565d5c658c54cda64cd762cd332d50975c1c7d9235a9513ed82998c14bc52c8d3114f335d9271365c56b512fcaf315d628cb89a45188990cc5a725)
(br 134
(k 6 10 0x89c3c89bdd092fc849272a493ad484aed3243d093dd962128995f3d2fc9d8a984a6d472f2625fa26276f734cc2135209c56a29f41177314f53584bcc5f9275184a9a759243311594dc256b25)
(k 7 11 0xaf166d32d44ca125abac59a3c44c8b848b3102af81859a8c8e84d84a05d72f1d6146eb2bce6478af967b8c0e13251ae59897a2c81a56b31aefb34ce6c11662fdd67d9a621cb528cbf0b3849034d8b524a5fd650975cbc848c52fd0975a270740913226a311925ef7529192273d84b2c59a6c1972584b4cbf3ed1f53))))
(br 98
(br 134
(k 6 10 0x7faec44d32b504daecb56580a89b5ad65412a5332f0f24c5495054554856586995a94f30da6514abe255ef315e2629b196a511aaf11a4ab4cf22542c86b4ac3e4f29b20a356b25)
(k 7 13 0x23cff26af316e2fa3de624c482b520ed34781c6624bd11c4a4a4cabb7d9b834db413697e0482990f93c8795a93b69885184479e55f2512f39881b0efb11a2834d0e9d8af29ed392be5fe8d20649676979029a8b6977254d447c46a62949dacdff2d2561d6cb1521668d5d92b137373fdd69997875a649096969cde0e1527bd145a932ff34e231d))
(br 90
(br 101
(k 7 11 0x21c549c4aaa6c75acc4d552475f2598711949b0da8534e563ac9aa2c38a4e28c7346a1269acc5287fab90997aa6a68f27692a5e0f92ce768d2e33d0ff1d90bfc3f88b06545e2cae16f3d14a9b27a2a5367b8a9529a7893893d212978cb272dca986545a6d330d)
(br 89
(br 131
(k 5 9 0x44c4fbac519d610f31295099e9a68f02ba3caf759a68ecdcff)
(k 7 12 0x4f421d1f2b31cff1821fec11fe39a651a44c84a653b9e839cd4b6a7a4348f46a665623cff4353b15e3991e2636d8692a63a65372f11e96959939459e9452944c45a894f51a2baaf9e44692d52a8a6114a28cb27125537251360d33dd1f530dac71f6ff98895a28eb2564da64cf8e89b4c52b474eb4d67b110e208146cac7b9033da292b2db35176564bb38a6e1af3))
(k 7 12 0x49425582889a6928b781cdc427126265e1a68f2b24aa6e4b0d41cc48a314b1113784a26529ae7f9767a34caf020c955e811f288bfca546989304d340c34ebe95c463a3cd03136d34aca5057a6e12529c61aa7)))
(br 82
(br 134
(k 6 10 0x13d4ad2745c54bdc4ece22cd170ba32e1389518952cc63a6c81841aecb24ec9dd05660a337aed96a94ccbc3c92b54853c27120eabf2069b4cbcc848658954c9e57661d8f25)
(br 99
(k 5 9 0x99d4a6e5eb3051a665e60afc21622928755198244d317991226430d414ccbc95c4442c95672d)
(br 127
(k 6 10 0x1d7112772510e5186d45b2c2fd767d986c112512546ced96838bb22d321968d60c8420d21659112af215f91ea915b7b8fb242991212a5973b57d764f5274dd3b4bc1e4af7cc95d6b3)
(k 7 12 0x27d7ea3265112963ee7ac115e30d821ad4628dd606d84abcf70d6eb445660cb549943c9827115e4ac4abecf360df42e8eb4acf35f8a3444f32a5f62324da2c38aa59624f2b3acfb1f71159cf4888c15f8995986097f1733d967dc768a730da44418566a37b895acc3688b7c966a325dd64a8a307f7da548b60865cbd0744419f53659aec13cd528f))))
(k 6 10 0x31cbb2dc9b0bf61a566b8bb4daa4619174ad1f53b4c598b313630d46505325bc0d5228c9891336a12b36383cc933549cb75dcbc5b9765f8f92ecf325)))))))
(br 134
(br 132
(br 146
(br 93
(k 6 11 0x20c4fceeb0a9c97bbd5b0eecb246bf1965ab3c518991363b9c47d5a88fa6d2ab313620dde0ca79164715194b2072716556537434c8ef265e6a5)
(k 7 11 0x2ba9a9844a4a39f92fa5beca583093b4b97bccc312357a1e50cfb3cc27f2f7d8f391d2ce6564a196656bed3b33e4eb514348ede1667ddbce64d45fd1e4ec70b39d93b574e633e4e2d4579ed1f23eb349e96d30aa1fd5a27490a649f93ba2ab4cf2dd5e3ec9b275236387126c4a9534da643cadc67ab56a35c5694e53d3f4d9067b15e41a944dacc5ab3d4703))
(br 121
(br 145
(k 6 11 0x5843f89b32d541b55250d765d5a69525a1fcafa1a946986553972659664b8af15e712648f4d96e282a925d592dd5ab52b6a5863e2432ad4e240c69d2c7f2dea5d044fede34e965ad655b35)
(k 7 12 0x16757c2ecdd47157b28b5ac8ef27e57d4b65a2a872f18e3bca1a6b3f33e0650c5d8d44c89faa4a31ad949f8addb54359ad4cf97ca42a69619eb527454a8c8b7b88b16a9aacca54bccf579352a58f132965b67e779430ef5aa8a9ea5ca52833f978ad1464b94b578fe1c57663d6c4d89726d5b3f9a9a612abb34e6317))
(br 101
(br 90
(k 7 11 0x589343b88b4d9f4650bb9e8770fa8b5493d0da871d5461dccea1d4a104a98539d87d899873d4b83aa5c7b2953671048cfe5654597dccee49cbacbc566b698d0e7a48ca34da64ab8c30f5ee2a5a6264a526d763f94b34ca955e462cc1dd578bd0c4b51f3893713297234b92f12f3fcef4324639cec4b8e33d93d84598f754843c8cb324c51b3e4e4d8549f4873bd2ead)
(k 6 9 0xa1a6c4b85d12f57699d44eda607f91b4e6aad1615da744ec9396671518710a397a8677194bf548ef277270cf5493b77a6b2f13b97a1e1ddde4fd0d76a5))
(br 161
(k 7 13 0x4927e48cea9d0b351976818a34da54919f6b51030f6bb4a93a4fd235a93f12d137752eae42ee629f89b91a9c2553609a75b092338a76b35192312a1dc9b207b151a1e5792363d947dd1458652a0ab2b54ccbc6386b51a9616cc71361adee1858e4d4b55155eb31362ce969da8e2631ca32bc579529394515eb5a5c4d861d5454d44f56a9aa8a7b0ea63a95f64d42d6967dca51d4ee06ad)
(br 86
(k 6 7 0x93a6ab315f4b961548b7a2e4f130c24fd520f6b517b352964efb129c291d2c2b5ba94a0fc9db3e8a57e6b03)
(k 7 12 0x152bd2065d8bd9193a9520629e464bad4b68a15489701fd96f6a94aa8a2cc0b36d4d9244b8a95999e711b56a276bf5285dacc3ecb3529294ed2b651661c4655a92328f314f52b759385cd4f91af4cf166719aa8c246c70a73d87559aa45994f91aed2a40c9692d77aec972bc9d2464852344cfbb29652fe8aa9528fb25477ae4919272ee7a2a4eeb3206918732ed0359a6d6a99))))))
(br 144
(br 146
(k 6 11 0x5dcac5c94a146b35796d14a6b9669925e4c676a32eab75a93b03131978794c60656452a62a19e49d85b1cb490b2167998a7e7999ed3)
(br 76
(k 7 13 0x2bcf740cb92cc9184dd5d6a1bca2d849592b67d0deecb04ad6af76593161a46145566576b5d862aed27262a97d8972923bcb5aca8a7dac2cf1617da572326ca785298a40d9552369675acc6072f1134a94a2e56a152a527523187599dea2936b5152528db3181859aa49d2e4b53bd8ef3)
(k 7 10 0x1030c7b0a947da5429e06b512929e06918af7d9235a889a540d4bb4a9e41d4fa5392361a7461ad686b71a635cbaa76ba47d2f2072b52d864c5457d9132ccd75abcc2e9752a49d13a5486aa57b85d11d62d75a6cb)))
(br 150
(br 90
(br 129
(k 6 9 0x89b148982c98532b928ca787b8894f79b5cb08528d5322bde627689a253751acc8894f519621734f5b4b797a269b0c3778a28d56612f1aacd310f6cf8985ccbca344d36ad)
(k 7 12 0x30c8b4d626ad2ec2242dab62633c89d15e6b30a9c9d1fa1a7633c47a6b45898b94ed13286ff95b2cad8b32835b22e26256ad2dd1309b56a8e86167239293d2c6abc8c598598ff415767a77d0c9aa8292caca1941abc4d970f13d6b95a28cbaac256c8cb8cc4b93e59659c612fa1868298d2e4a2ccabc8d4507bab697274ac52e4e54c4e22d3))
(br 84
(k 7 12 0x1164bd86a0ab4d732c21ca0a74a7b3d5b450e26588b1967d4e8a32824da622eb2f61c0cb08459f459b0ecaf70f72eb4d5a750a1c0e26798a1c0d364bc9887b59a570311659bdcbb619ae4c5a6951e6444f344ccb35d161a67b32c2bd66f361830e8b0310f98bdd32c52065f83895b7bd05967994f0b23e9e7038891327acb2fc8981ad06225fc0cb694165c3d32a5)
(k 7 12 0xa1a94a78ad798b32fc3db144d9164ecbbd1682ae98a48cb32964aad81abc4d90f4c8ff2e52a28ccb1665f9de993cd4abb1133fd66495725f8473dc959464dc0d5a22c43d041d55a5fa644ad5f81c954ac715a49d8649492b2d7615af32fc5697ec32b61dd4acb7b85058f4f13253d414ad5f3f09988a4aa0a94d744e0628b4129647d86f31de51682ae98b11169a7ada93a7603db6d0696a2c95a69d)))
(br 90
(br 123
(br 101
(k 6 9 0x27459098b0d272e65e505ff4b12b5c986475314ee9647c98bfccf93d7453913988a1cbc62cacc226487222a55d898c4ca52e51f14a265732b4b87733c3b9176f2e4d34ee4f45)
(k 7 12 0x16f2b07b93bec4d5f612ead2de5661d14539662bc3da8c00a26b33fc9394589b0d3b56d0c59a3e4dd4f819294c43e63a8fa6252e4e2cca74596f45899312629796f455753f4d5f7112768f8b944ed256d2f1671f15e539032e48f5992e5bcae8af3))
(br 129
(br 86
(k 6 11 0x30caea8a34c7b50e622e469966798ed2c5990b57a8cb749c26e628e88b23467c75414d49da2cbc05f45cbd432bed23ed9f13)
(k 7 12 0x246d724a2946b4506a5155e29492ae54e225ae4bd3652c9fd144a8ca14ab33151d35ed235889ec4389b2ccf21843587724ae489b149ba2a640e2514caaf2e54e2940d6d289598656b8a75147da5ea19fc249bc22566af43d36a30c56189dc8dae9f95e125aec8ca194550eeb31125589464acef97cfd36b7))
(k 7 11 0xad95a77d2c9895fa2c4d2b2c485885a3e9642d4643a5658c942c2775491e4e926cb29626d465884912359ab42a8a31727f3c962cba18c1917acd0d3f34ca1b6331928adced1318644e6a30e26e2e7c9e49d65d0ca18f926559959862cc21b2ca3266272f1715665669c968b0f)))
(br 162
(k 7 12 0x2b4c3075958a5276a0a6576315a70f0fb9fa626795e13695519135b8c32941ed8aaf7984da644c5364c586950b33d8cdafd3257a96224bc1ed5f3f1e65bceab30998985f61cc4978f357b3d5b0315a3be4a5759622f2526489b1cd38782ede67d9b45693588a5e2e59661a5c89a5e2d2776583bb15e661a94ba8a5b4e2229d2f79be5ee24a993cc799279794129f278896192cfe069d)
(k 4 7 0x9d314a18c565a5679a3af71ee5b87bb15970f))))))
(br 142
(br 90
(br 123
(k 7 13 0x1855a8f18e34d1eb312b56877819465c9176184a8af81a56ad15e51a9c95946b97d95117b5b1094cc8c7588f579865cbed03117568a52bd332b59cbc23ca331c8b89863c4dd661976206ad2e5f634d4e15ac72e4759735f33d6711102205667c91f3ac53a425ea74195521a73b45cbd3e89daa54a8fb091325eeb25e90b0e5225eaea42b31462352ef95c8afbe40ee99b0cadfecb)
(br 129
(br 81
(k 6 9 0xaf2cca79cc4d889578a1c5d5a1fc7da65ae9d0af838ee1954e50c9dc1dae3ec40d0d5a27f250972f2b5372915a27cc62ccaf4d8d73ec9b1f66ba74feb9)
(br 151
(k 7 12 0x30c2656e28a9941d866788157b14949451fd8613a6b5799e63ab41fc7731d261ac7f5d95eb92521ed16498e65b982a70eb4085729c1ddd6992561ce77072b65212a4c92e355c8a963acc2bcf64853b4284aa74c75697a60462bad32224bd2656e9b)
(k 7 12 0xd71d63ca1277966950a7966793ee960be4d8eb2cccf3cd2c758cf3ae5b13a1ab41f8eb3d9860c4cf0f631d665c94e79a587cd7ccf89c446189f6b867b5cad0e6af9487b0deb363b043c8eb3bc32b5c9b31d2a287454a4c789adc3793f5d99e3f969166950f29da581b65a9d33e2645c991ec9596e4ca7426d2ba1ca64307)))
(br 117
(br 74
(k 6 11 0x5b9ac69a74892ec4f8d327c59a4cc52887fadcd712662a3cc75f083cfd66638b7182b395ca447893638b9accd741e7e11e3bb1424cde4f91eb395a645b93e20e6f27d66bd15a2b51e639f6cf)
(k 7 12 0x2b4b31af3f23c6091e319352a55a6b83186b6395267ab4af8ad4c95f47a52b3a59e42bca2678cb12ecf548d75e9862658e498ad0a22b6929fa6a391f72b27eff20ebd59cbc60932629ae6589ba1497a5ccf4a65a292b318b2b27431be4c715a4fb3e8b1319e28b353e59615f3b56884a8a810d72925a8f3fd66a3))
(br 132
(k 7 12 0x25ebb2d33341c4bdf69d93d9999f7b12e56e5e1470b6097514b9e9ac8595223e4e67a8d966993b83c5c4f6662dcc1858c14bd666bcfc146da25d5a13a956099642839cdd45519234eccb83cd4146fba78fb2eb2fa184ea54459a6a70931aacd821753b08b2cb04cf1947fc8d960cb2ed3267c8e0f21)
(k 7 11 0x2e686ef22e2163560acc314b335e9635c9f9f26099f254a892b5cb95199615b3f11e26cb3838bd2ccf951d2c55c61358b96793b139687fb5c26d326084cc8cc12beb3b0b2cb093261d524ad76274bd33c3fea299a5c1e42d3)))))
(br 96
(br 82
(k 7 12 0xc328abb1458ba56fb1753e535486c2a2b2c29cbd32e6a4bc9aa16a72fc4e9fecb41e4212ecb2ecc38bc249a8c3958aba7c4ea42958fe7617e9517e95aa53226a8f6789f152cb35d7aeb17f0312a3f8c31fc7b1eea35691711349a657ec7)
(k 7 12 0x2848d14e9d27e59a0609a3d2069d1ac943b8d3275ae65847acdee850be398fa4247d17639bad662ec2a9cd4e27459c249e8d6d306f4e8e6eb6ba54818af2ae2a6129393f452a8c30cf6997e92a3c5188b3e986c79a8d3196499663fd8e7d11e63abd0a45c4e98ea913b034a91f2fc9295e59a3c18d8e42423cd65f9166a22c63a7cb324d0a34cc723d2b5f0f617f254251ecf10a4aaf5d6ad))
(br 132
(br 86
(k 7 12 0x3ec42a6acb051a2f43859357d9ee26a429acf759abc9a8accd64a12b4b83b4c4c8a35e95257d454dd2f12a5e4cabd9abac5e90b9393f30d33978c312ea3246fb3ae86c72462e60e3ecafa7ea7881a2abcd3266a7b1e4a28c2bdf6eb41cb3a19ef03)
(br 82
(k 7 11 0x3acc72ae9f8bf819d69917a2f66a8198ea318e45c9d97a8b96781afc7599e81acd4656cc33eca7c0ca1a7e81c8c3dd665fbad332f1355da760feb9818ff2765eafdd7072762a545246ff42e425149097abb8b82ea74b93fddecb)
(k 7 11 0x5912e5383da0e75ca5766393a554d44f5d67da4628e069a8eb2ca759372fa18ada43292e4ef3fcbf658bb196599ac3ae06bf0b2599965ca8e0e850bb22907137032ccb73bcc7979231f62dc8575a757e40cbb0b775a752a0ebae9942bc7391a0e1f6bf75a743ad7e598b99a8b99fa154725)))
(br 144
(br 131
(k 6 9 0xd454a644a5520f4951fd3a8ba6ec51322157a629232a3174ac1ad2b62a653a45e530327e34e6e3153a57c276869bb1586eb)
(br 101
(k 6 12 0xc6a91febd132a2a942c85962a744bd0a4bd8a30c57d2f54b168a1dcaaaf42cd52c57f81fc555f64cafd7b611437d8bf99cbcc31f6ff4ebac51a6a6246b9fe53cef4ed858ad3)
(k 7 13 0x2be1fd32eb062bac9b29d3a254a32ed0abd0934e9033ac2754375bed7a45ccf1666110a1248530af5461772b0bb62bec54862a157253cfb4ec0c1724dbbcbf06ab352b1c48d7e509660e67faccd72747f2fd4a1675dbed3725ccf35c37accbf62bad332f)))
(br 84
(br 123
(k 5 8 0x9f8a5a8a64cf57440d663fcb5a2eb329cfba8cbc3ad7a3ae6a2ba8f30c95bfd8a27696d854acb)
(k 7 12 0x95ab4c5899472d25e314d72fc9b4e89519ead2fd8e2fcad254628c54c8c326d5a1fc6d83a76a22fd1104ca7622c512e26d6667ab68b0310a518bf26a67a555a628ad1755697a4d4bdb0a74598cf5697ac73fc1fe81a5699978998392765a26c5a896113a39a64cf13b0ba5985d95a7e9997b147da66a1a26505330fe65bee761665d32c2acbd3226efb67ab68aeb))
(br 78
(br 117
(k 7 13 0x31d2d2a2a298b2f1f24597f1141ccb0c740e8a3ec5798e5fcd6228399650d036298c5b8ad978a565a0e2ba56c0cf992cec20725a2ca43f84586d3dc8b452055a22c2eafcbb5758a6b99699112a19968385db14894c8c51fe5f862beec2490e625695206bf5b97951c94978a332cc55fa66a2bd)
(k 7 15 0x2b45e9470744488997270f988923978bb28cc38385125e62a6461adc5edf2ad11756b1c4c85c9372f4fcf92957a56a22a307f6295e295769dc1ea22ec991f244c9588b1451a86ada2c0c4de2265a562b4818d322703afc4452b2e8af7))
(k 7 10 0x710b3638e677a644b8957ba0625497d7c75a64cf63ab45b8b3265d62bdeec52465859641c8895b4507d5d86151936b92663e8bd4cb1e064cc992547f98ea50ff998ff4598ead28628e6e5ad337f834ab58ebd7585ebdca3147571ee22d5b111321b62651c1da685)))))))
(br 146
(br 90
(br 129
(br 86
(k 6 12 0x4b41ad264598659a05351f25b446a0535358b926aaf22cc30b91ecf9aea6c40accf2109539f7353bcc726263a6cb343d2c57961538af4da0e3b966a31d641c9b9883cb0ccf34ca341d725a61295)
(br 78
(k 6 9 0x83b0c444ca958d383ae47da0ec514a3d9612e5468396e60a9c5744391665a78a32dcee1eca34ee0ed70de3f861b4cd72bcc73d8afa55212c56e50c3fb5c6f2bd469b)
(br 94
(k 5 10 0x95a044ca1329045a048d8494aa73bc2136132a0ed721e83821848eb4b4a9c866e9b212c7)
(k 7 12 0x3044d9d6851ec4f844ac5364a98eb71358489f83883ac56e51442ae64260db4b69d622ceba28b4a6e624d451db61225238acc04a42c535c7598222c9b35efa95398a32bad70f283912af20e59907b6c25021cc2ccf24d8d64a8fe7b09bb6a14486fa995ca3428a9b41ce6424af16e63a6dde1ec7989939d14908cfa5b1d666b897a424a9ec1892a234f7110419094341cba990fe4da8d732d))))
(br 132
(br 94
(k 7 14 0xf3254b33acd30b24ca6c539964bd1e5993f0826b4d8a72cd2a1e6a732cd328c950fa4aacc4794665a6e96731ae25e3114536598a595b5996546136599ad2a850a39e865274a51f5966b92b2712a294b314f29274b212a539cc7d40aecc7)
(k 7 11 0x9b27a40d95712b52712a2cc95a9b1c658acbcd9e1acad5993a1332f1673d2c92d132b341cf34abbc4c69697883accef083d2e628db6843e972927cef9e98e2cca99668549d5a3bc951de83e753b3513a59460cf52a25451a7d7219e1e67d274e74b1e683aed4e24ca29537fa2d9647c4c9e6a541d363fc7fcb4409724ca0e8d1a665881799f56721))
(br 117
(k 7 12 0xfb23ed741c8786997667ae4aca53454acaca587d8892f0af49a04acd74428e6958794b129ae9770f17247d2b110bb29675b6a77079f92915e9fa3f5d5466ab325a4bc4ea5572265355c47999e9556b1c2b933438a5d0d2796961196a54c41265ab91724dd1622f913f4d95e4b50f6593f1fe296a70f153bec2c9fc1d66bd)
(br 135
(br 93
(k 6 8 0x2ccc71dec30b363a949d1962653f2573d59a6299bfc9088541d2a639175189528c9691a9941d66b9)
(k 7 11 0x22c8b9de39c8c918e693cac6b8aea6e627f82ba8757d144798e5cc9caebfe56b311626253e7a216b29b91839a8b5d49e56d31165794e2e49549852c853d1ae98d2d3629d466787b2bb3d1832108f5c9ae7fa549395e7fa8d670b1720e6799588b146b92625994b458b95d275de5e8b89cc26566b93fcbd27642cb))
(k 7 13 0x4cae49b25a95acc838bd6b92ba294b42d07988c21773317b0b7f8bd9d8c31179bb5d3141cc7166264cb8b89583a3eb9196308d72e4f933c5ccc62e132ff2be1695d74a289941d721673b7faee4223e3eab461b142423557acccb18a1f53ad711e1271f33d2a4b52b4f5667cae64ed3)))))
(br 78
(br 94
(br 132
(k 7 10 0x1030e6fb0c21f6a325e9b57897abcc726cf72314626acb3bd7663972a5051d2e061ac2ca3ea72857707103458999cc8ca1d7663839a9d4618c93a8d3343d96c120e2ddf622c41a7caf6b9761fc1aea6b7658852bca9b5ca1aa6cb4d8412b2a5c848fa4685d744bcd685c0c2cea341ccb359f7352857eeb)
(k 7 12 0x5cbec4d8a365c3c654d2ac8aea964db5d079089528d271328fa9683cb49394b7cc8572d312d242af9d8bf1469b41c90a9cfb5c8b7242af0d6c16bc0cae9424a8952cebf09985a3e8392ab932c5f92ac59691f056978d64aae4c53eccb26a4d63ebfa89532fc15e4e690a31cd7e6598aa5171148fb47eba40d3532cb73582fcc251dc4f9a3ae417e419ba5651e1e18b2f4d60e49cbb112618fd6642eb))
(br 86
(k 7 10 0x31c7a7fb04a88452565a182c7254ef93b4c4398613e63cd4953da0f0910f619f608a6121430985849a6a5cd53e5f443a1420d7f2752c20d7e8f9f684d758e2143ec9df2eb26a5b58646457d0c979f4c5968939a4b3ae4359f645932eba884a979beae2a0bae8a18532bac63a6a7b186c129e1303)
(k 6 9 0x48ca517e83a421e6f9121a7c1d235dc0c438bb4aa0e12b073e642d30baa8a5a52d2f4d451656bf81847d05597c89d8ffca8bab790996eb)))
(br 96
(br 86
(k 7 13 0x5796d61c3c5793f5990e21d964d457d7546639a661c2433d1e11eb317ec70ff51af4c212a2ce6a7ca3c97bfc9692343a965eb1d0aeb1f6759f24ec255d661cd4aeaeaf945cbd2bd1e32c84bbd3f3ad2b3e5fe0f695b0c45c2c67a5e4cd7eeb3ed8f270af918872a35320c574d6eb9b87b27c4aa0c4490643a8d8f03)
(k 7 12 0x32c6ba844c8eab30cb84a06a71ae0ca8b166d32bc538ff50aec69b1e121f6a12bc4bdfe42acdd628439acca7819ac3fcb769a0640d4e0b690c24ff43c895994a0e4872424be12ff5d8b70e67f8fab31fcc775a5421d4e5751a29f2907aff23d424dcff3ad2a6394aa3))
(br 132
(br 86
(k 7 12 0xcb4d418459d4d7a9fa145f5355f967030349854617a650c28f2e66a26ccf7783d99606d328a5e8bfb895d08f370c2db50234859a8c6b30af49f9a8fb1e43cacdde53c5fa96610ca4dcb3ced47711f65766f352472981abc3d8a50c8ae9eccf2a88725e4a9fcb88b39a94a798187b29479a066b19e8195975cbc8f96652a8cc2c7)
(k 7 13 0x2844c9427f04d19e654c91a52abc50832a64d61950e2654a46aec286ea3589b438a15fb1ca983aca69b34cc29feba10e5c943751a8d30fe5f5a663d747594e65a04ea0354a34d1aa313265d0e114229fd2a9a883a6c872fc8f578ef20e2cd32529ac87255762ba6519e83875d4cb2cb25e9ba522bd1e4aacc9a84d55e5fde5d659a7e528cb0b230abcd33a8a9abaeb34ca53fae54685))
(br 150
(k 7 12 0x1453bc439364a8ff2053279aec5ca8a25493be5d614a3d222266167cc0d8ead11a4ad535e8b90a33985f89951af572a2abe061729b0993fecabb08a2e50223c44acd0351ab4167534089e936bb0b265a8cbf7f8610b2358c43597eaf5caf5d652c59962950d65952a51ab43e93d28d1e1f4b4cf5fe2549ea6c0893f30a8d72bd698bf0994d946b92162ce062f4956995d52cbf75ab58e85)
(k 6 8 0x2e4a9aec4490b0d64d947035cabc7d9e6518af1f69b294a353d72c70b36984db4d1a2ecd326487a0e5b9328db690b2070726243dfea29075caed0ac5))))))
(br 150
(br 90
(br 86
(br 129
(k 6 10 0xfa8397c7742441d5e699aca18633ea6c87a12838afacc2bd67432db074c6268115e358552874b4d9ee84a4e50d2f89b1c0d713888eb0d67ca6e8634c9b839deb9)
(br 132
(k 6 8 0x25c9b3ac4f61675cfc4392a839e65065eef19648eb69ba0e204c727e2613e972a4cba19530f6a0d0ca0a535b4dd6735)
(br 117
(k 7 10 0xff23cd330ccf0af33e268f8cf23cd344d0795a7c9899649ccf32e2233e3e9b9e6f91434be4e4c50a44c43ea6a2d0488b4c31cad1e3e487bdd2f2550b7facc4a94b4bcb38892f8f9ee13542e04a0c9e26c7)
(k 7 10 0x12332c91997114acb2a5263a225b4b6acc5531e6b13049a2ca2cad66166a38591324e3fcad864ac23e7ab34bc4bd355998f134d89b28ac313695bfcb93bd970f1663fdee49cb94a833e22a0cac83cd626d3))))
(br 101
(br 119
(k 5 6 0x9b13a9ec451f13b909079792f0f33d93c244e972274a29e6430f)
(br 89
(k 7 10 0x3ebac3ec2421f45899358496d2c295d155375a04979495161e959cc33d1a3dd326987721d4647c46c3d094bae434e2691a1695a3e172a344d3d24e1e4f4894ad137ba3c2ecf23ad0e899434adee6156150d3d41d46ff)
(k 7 11 0x1530fb092470f0e648d76ff1464a64652961678778390910f91a62839f452dfe699de42294b0a3c8130cff95aa47b88f516221374353ca309726cfb4587a0e41c67a5ca510e9b18d72f90b221c9b35c439367f8e641b692154e6213aeb1ff0f4854a13613761c2d4e122521dd1ea92124cceb48d0744e520830947a5c878d34385389a6cfabd)))
(br 92
(br 131
(k 7 12 0x15eb32669aaec9593b4ad664ed234a4b35dc3c4389d7c89b28d664fcef4852b4aa26d305da54aba9689cd5661869595bac499d65d936282bb2bcd30e643acd0a12ab324c972bc9f17c7f12a59a6cf615c6b9fd4703)
(k 7 12 0x4ec7f1292065d59a6c26d8e30ddec2a2642467c4e0640d2390a649396753cd74f4ef0b39ecae1e4f43da74a3265a6898b31ae7753d130b3a59133dcac4a8a79ed3a9b81851b5c47b1c9f3e44d4c6469a6b308fa593f59a269b0f33d2261dd2a254cf1e51e4ccadd711))
(br 89
(br 131
(k 6 9 0x44c8fbac359134246b371861d6a348513b693b206eb42cbb3e87123e9b2aabb23e132910b6990b75a56ff)
(br 136
(k 6 9 0x1ee8f4a487a074544c2254a89b1c9b0a9c2e1e7bbfca28711f68252d1369a7a574c79589e92b430e285d9dfeeb)
(k 7 11 0x49c3e8e68925293a1f3d2272b096759093ad7a11b6d3d823b1e567fd0c5be76a2a4e4d4a99ff0f758add25531414798eeb40e261345195250ca7614f5350ea9a8c740cbd4ca6cef84cbc4fe7a4bcaf3ad364483eca447dd681d143bd3f9ec25025844ae26f72c2eb4792124f6122675cad8ef3)))
(br 107
(k 6 11 0x44d0b2f49084b9f48f7992151857bcd37091094fa42425e6889524d8bd10ea983b4c838979cc4da757aeb2961ac9b4450708979a22839ce524845b937431e6699865190f4dc1d3b03)
(k 7 11 0x1071a6262d388cf4a29ff2131c61a132f47c42cd3848993cd1140cb741d862dcff425075d9231ff07212f34da5491a064da427b90320675a665e3ad03798a93bd0344c47a267fcae222743fc8f548bb77b4ceb352276269d9d698c0e0ec5))))))
(br 94
(br 132
(br 74
(k 6 14 0x965fa8c9b1721eeb751935699ac949febb0b7638ad699460d2ad3cc3dd2eb741cd3358b70ce7facd7655246838d79aa74698249cc15d614f492839d5665d93a529466395ac1)
(br 86
(k 6 8 0xd61f573030d628e86979835307b23c8540cd25c475ae4c2a518e40ca78d297184ea5c50720f13316bcd3c59923579d648ceb63d0eeb35)
(k 7 13 0x13d2da5518e3ae7aa532e27aeb0ba69a6c8f8391f1a6519dc8323d96358b3206af2866156e9abae5e852169e8b90d4528ba609d45fa323fc810e8a98dc5497251883ae4cbc2874ba34ceb44e7a85b280d4d6859a9645498221c54d73410b7598af4d9532942961184b930418502528cb548cb4d9d48387726c9f659ae0995bb2c39ace5233d1e2a6eb20ed35ca14c7b289b10ea9a6e851ae59b066a7d)))
(br 96
(k 6 9 0x349bcad22627dae658ad59a2c991a634d5265966023654a5327d10e42ce6458398fe993ea54116c7568ff6591ea5)
(br 66
(br 62
(k 6 10 0x8b32c20eb957c0c97aec659337f8919967ba0e975c8e6eb21e89965132b910e8f839e6d30ef5b825569e6c7)
(k 7 11 0xcb0cb4e94a4fbac7ba26d3276899fe52a8cbb1078993179894c1da62e45cb4d965d92f2430747dd643d132b489b1c954a4226cb6993d75ae6826f1ee1761e43d031d713978d72333744de68b0c57fa266b8d7486da242813fd0f31e623fcc70f79e9654a2cca3197518a9d5da644d5375b2c4b88712b6369c1c26e0650489d95d665cbd7299))
(k 7 11 0x5d04299314554c55c8c55290f2c3131723ad6e518a53ade733378c518af332d162fccb2ec1a6759ac7720cc25fb15329d18e659ae2ab3322c9a88b7b9e6639f4ea08f7bb2c2cafc8b35d4a1ec4bd76872fcf332c79841659fe5fbdd8aa9))))
(br 117
(k 6 8 0x2dc429323cd0795a54a18af1ca565ad3383c0c262bb095d075e972b4f20b7aea64459724cd050ab3)
(k 7 13 0xb91672f20e32d074cc842e60e22e224d9e65295a4fd0717ef34e83d88399abcd72cc7987b8895a26e0ec354885264b72c22e69f073cd770325e44e065d8a92ed6647a5618659aa4b0abcbb798a513a30e624454a295fea92e596f71669190b3dc8724313ab90f15ba0a673f40d2b15a81c4cef88854ac4ef7985992a850ff4a90e9a9ae4da1ea926e30e6a53e06a0c4c254924cc860ed3))))
(br 98
(br 144
(k 5 7 0x30c5e94f4ceea491761ecbb2d60675a142e5a65d95d2f5d6276c226cf715245bad0acb)
(br 90
(k 7 11 0x950eb24a744e88d275d611e1061e7b8f746db49d6581090f172d346df623451d621d0a585ee2068512a3dc92eb79d745989d21e962ce261e5a616d899533cd16064ac5650f1f1311532fa294179c4d077588b079bac7b47accd332c4eb0deead)
(k 7 11 0x4295a65bad0f1533cdd698a4e8bbdc758eba99615743fa6623dd681a1ead3494b511a63ac43cf375db4fa0f289a041870f978af8997eeb1e6d356d1412e30d5b437b91f7992a5f94b0ad83a224462652c0c5da270f0926555956996eba891327e3e62256c0c88c3c7c8972ee222067b6195a65bdc2152b47d137991365bae8a9d)))
(br 96
(br 132
(k 7 11 0x1433cca33ac458d3518a3539945d8ad579de284d70cacb12a30acc3e8a332ab6ae32c3ebac5195e6583ca4073859d5661d46b69851d5c48e5e89d4d9683a3c3cd43538a76b89e9d421eda0dc6a5917d4fa5e5751e879de6565a7447933899dec7)
(k 6 11 0x8f7bb2cc71460fb2923e76af1ee29c7bdd6524e9a65992f2c218e1e69dd51e50d8f1309d2ae9f698651a72927479a2e0647b5c90a0627ca1a74cb9987332d6aeb))
(br 132
(br 86
(k 6 9 0x3ed464a596f70a379891a8e0e4a9eed30ea3686b27ea3429594bd43147579b94f1665b5474394abc28d722a4af9b89bc8ccb2fcf727e26eb0af5197e184f744e8617b4dc4d03226eb9792ac7)
(k 7 12 0x650da2265ca5c9b3e88150b2c28c3eca50250c1cf320e4bcf32aa5411e595981af16af5c8650ca8c92f91a27531025f881a1ca497ae5961ac6bcdc5195eb91525c875a0c574e92a4d91e59afde60d6af2d44786b59a8ccb0fa599724a97eeb252bb34e0e85))
(k 7 10 0x35c6ba14188eb24b2c2b5ee47c872fdd6a91132760691a1e21ca9bacd343cb96590f56835d3b032c2eb44c8b8a55abdde7511e67598e2fc53c1c79a0e75a8d3a50c75b2c7598ef322653a9f072546b92a0c2b91a90754d84922cceb172639f63eceb5f9eef31ae5a9d7071f68787dbadee5cb2d0b21)))))))))
(br 98
(br 90
(br 134
(k 6 10 0xf71110e2e4af30c9b478633dc6c65a8e1975b112811844da8ab19c93908badcc55b0f2b25650258c54798c323679dd47fb2c925851b11a1dd2b45888cb13ac33cd5af7)
(br 142
(k 7 15 0x4dd252a31b22643e42cb41c89865908fb1971341cf72588f226cb12e3ad1ec309b4295a9f0add453189a3e65a4a83881d86427b288f76c498ab47dd848ace5252967da0640d2189a4b1131d7c55d31569518da4246cb0a3eeb4851543d9683c5c838eb0bab9989072e6429291334c7b9ec3592a9332e22cf)
(k 7 12 0x444ae93b1b48447a3e46d451695693b4189bac90a26226fb31b0799c0cb0a4223f0fae91b2622e498926fb1349487931bec1d1a49d45172a2a635f8889ca4b1340c8f936a29451a4f7bec45214e84f167414c454ea288c3c88c0c98bdd5b3508116d89e2465ce4b8a432530311468bcdf56d485114e8eb56489a1f414455b15)))
(br 84
(br 134
(k 6 9 0x18927b3941c5894526c3db0eb71b49ca08b19cc54a288b27279272f341c9587850bce2abb166226ad61845a948dabc47e7298b0de6504aec5c37a3ec33fd96f7)
(br 138
(k 7 14 0x464bd474506328f1f68c8a55148cd5c47941759ae8b917529866d9e88525e8dd463a35cff46d195eb2c959f638a261414edd63258bcc8f91d1febb7da3679c448991f0eb168eb8ea06a2b8903889fe30c8dd6682ad)
(br 142
(k 7 11 0xef44c8c91e25e267fbaca2a430f15d3fec290bdc4e606227370f69d75a1e7fab41ccbb9084dd8607072ba3ec6114e839c6a2284699c6aa09efb10390c1ec230c89b3e631b236879ee1ec45c0d0f46cb0a36fb34ebf11)
(k 7 12 0x445395843ed7481a265b60e9088728b6d88a7475a0683a263ad138dab48c99651498937899ff21071a28a190c4432c50bfe43076991318611f574e62687b2c17469a8a43117b88fc5d0f2331326e7d84659e37a051f2669ca3e2e515fe87b2dd73d))))
(br 78
(br 117
(k 7 9 0x45444d0f909612f63b43113429371437d2f62a8ec6c5166a4ad1f44e2a50bcc0b66a30cfb8a893d463aad0309a6e24091b23cacadc31afcada081e62741584a09715b9e6bfa28af23240d135eade4325)
(br 105
(k 7 9 0xf788d148ca8b3d13686c5450c948aa4a4844e72313889512731b1863ea3b21839ec9e8a8c65e68d87b2a261c6e2643d334f49ece60e8522a79a0e43e3a16c878ee821fc6d508fa464ef44c8e8faa7496228f)
(k 7 12 0x8890b1341cbf3cc48ea29ca3283c7443e268cc54a2a2b2516e888b7928c38394e41c847991b445078ea4a444a2a3ab723a5c89ba2a72858784918628536b714e5f8bf7da3e93bcc618953cdf7118a92527a8517a40df677c743dae4a590aec4acada0c4193957c4ca52e5e629cb715ef32fd7629c4f626851332875f31adc10245a1e72ad2669b935113398987b8fbcd86f7)))
(br 138
(br 93
(k 5 8 0x1e614ef3464e7451964ce2232c7da164aff15e5f86d8c9554ce3e92a3b1b09dbcd42294f30d)
(k 7 13 0x14acb2b423d968fc6cff24a1d61b4a8cde7292a055a888f72a2817988b2325064a8bbad1e574539b4852b5330f22b5d6fb08d7988d819413ed2575c4d118d91b25e53e56f386abc44cc3256a7478b12766ba9d1d26645af51711758a830d659452e21c562a08c30e2a757c35e64be2223759196a511a8f1623fd4a7902d5897a851564ad3))
(k 7 12 0x43c44d45476067babc1857a9a865c3e7a46c9eabc7d30e3ad30cb92a3e5891781a1e8d88da5c92abe26eb08d658ebae8af1d6bb20e266d388a727b142574b9698baae4ff3ad76cb9e85ea7ad30bd0e6ae92f3d6990f3fd76cb125578512f576b73c81eeb965cf4476368c849d7289c7525819ee3fe7aaf1fe1367da4b459e93521e7ba233d5c89b206fb8eaed0b21)))))
(br 134
(br 138
(br 86
(k 6 11 0x59a2ca7152c3274798a0e055949d39295f659b1cb514e4d88dabce22cc79e441d4daaf26a9cb02a08fec750ae232c43b1d6309)
(br 101
(k 6 10 0x14a25682a9152a0a3257491505fe4d4a5a7a9da6a952f612bb0fea08ff162a0c252a43c4da7b4110e56539979174fa1eb152b4c2838b5253644e72b5)
(k 7 11 0x5d11363bec588bf2cd2330d8e69c945e94e4644a9757e1125097471276ad9af419788908989acc63bee722c4c2c4c538bb2f542a0becd7176a09712f49550afe4aa31ae31c84a54c61469135d7a5f96ab715e2ec9ca4ac750897a26f7232af09ac712292ad56613a5d13646d8f255f8408950ff2b58b4daef3)))
(br 123
(br 101
(k 7 12 0x2944a986445170bfbaa22952f4c3a2869a96729112e244a327ab0b4d2a2ec0e22f9eb4c3bcd54a25d5b090968c356d94ea2c4aeac288994309174991e4b9c54a504c31312eac28e95a9ac252aa90ca95858d1535476c22c51712fb9d2c9ac6d2d88861aa55ab5)
(k 7 11 0x44ca18c30a461923452a5138da8c5195e2ea9115e61a768a5755245e12f32ea4a97544461927ba91324f1b88a57454e8b73ce1211289c456ab922263456d47392de2618e564c4889315da729114657c252b0f6619162632d4aaa5e61476111e3d913115aacc618a7bcc79b0e5a9ca2649c98a6af34e61230c9891144acd6aad))
(br 132
(br 158
(k 6 10 0x44c54a769514b659e64ed524b48bb2cf352ac43cb3c2b6264b5e67da96af28a29cf34e8b113196a8a71474a149d4a21e528a21cca53cb2cfb04f8bbcd2abb)
(br 143
(k 6 8 0xb12ab1324b1b1813a939a09224e562b505fd060e9785fa8e4a9c9612c73b0e3414e5432c29cad596bb)
(k 7 11 0x2a7311e689a7428e8a46e4a44c92962f34e87b24e8f28d6a2845aa6a7526ab149d5b5b1e63cd2743e2644cb58d89d146af2d42e58efb24a528bf126a5639255abccb313a9aab56225eb927e26e5efb246bf1623ed2a246952fcf62c72346d254d5470735a2857ab71662ccb92bc15c7b4aafe462fca3143352969dbbcb750e4a8dbcd7747)))
(k 7 12 0x1f6bf17e56ac444df65ab3cc89765192d61c7c5688b59856b0e3e6791b17a4c52a4ebcc98adc2a44ac5e8a1d682aeb2d0714e25aa56593b395d97119f310614794e3cccf598a3ac411747589f5973911244e62ad5ac3c5e8cb5894e938952622bacb28d4ab19692d4e5114e9073cca34944c51e51ad59ed3))))
(br 138
(br 86
(br 125
(br 99
(k 5 9 0x1352831b1064266e99a7619e58e4489296728ed54b88bf8494b4d96e8ca4ea08849833b4e6b325)
(k 7 11 0x5b44cca360909475d73d464a593a2be84cf672102af2d4c192d4c999862a6aa23d5e3070944ceb051aa551608b15457175cf6724cc2ba6cb715f272e2a0bae4b3712792a322bc93c9492cf6121c4b8cf4b8c94afc45d6ff28e426baaca821c440909a8abc75a3aa92c4b51525455ec1aa8a0b048fa4eeb4ce331b))
(k 7 12 0x9d8a999b0489bdc9799e8ca4aeb2a25492f226c18c91330c5abaca92a3098fa3b1b0fe9296e11ac12a632ff11b518f33046398349554eb16f9ec262649ceb31e4a3ac2be4a4589d758a961954518daa58cafc618a0bae4a46626116658cb0a7aba671345d46c12669ca224264b030a99c828c379ec7e124bd164254192bae6e14b192a5fed7))
(br 140
(br 78
(k 7 12 0x13b46c3598e1231351636504beaba9192a843ec7995d8d9f65dba8c73ac155121cc752248150a8c5252263a3cb79292721c378917da5582bf1333ad4622c51a864a0ba910915390665608d34cd0315f253ede6d7)
(k 7 12 0x6d32a283451033de827d97691ce9c4798ff659f6851963fcbb2265fb1d23251275d892bfd962a54e6bb041ac8f5f9251c48929c1bd1a96aed967d925112bf14ec106d304a99e848982951c65acb3ecea16660976cb0bb60d9653cbc2bcc73088d4887160c94999822c57e5655d7d94f1b438fb0de5da4acb29c379f65654ec15e860afca8a3c125255fc6c9d8897db1de6a5))
(br 146
(br 101
(k 5 9 0x7faec3fc7f9777b5eadc9ba3613e89285fe479e625490a356a1cd1b0c250bfd7ad3)
(k 7 13 0x15f136a528a3ae4eaf9825ba745389b4a85d974938478b6764448f2fd1b4394517ec779a354a1d67fdec4498263a135f2362cd77275e9452422dd2226c5bbacc14aafc63947518f615e2f212bf44c891463fd8e9baf8f328c8f2bc51afd09938513ccc73acbf24e44af56ea14ebec1acaf9b8950c34acf469a3c2347f69bfd4a34c40d5e8122c654acb78fb6093d69a553ad7))
(br 158
(k 7 11 0x75cbcf312a508a313669a3cff0e2a908f6092e549771f52b2c6991f79844a1444da73925e2f672c1183119b8a17fb5c4d8a31febb4d537889e60a750aec28c895d8c32da5496ea175c445fbcd3a5e88d2f4a28d730cb750a7582fb)
(k 7 11 0x46d7a26cbd65c4c234bd9bb5c32c32bec489836d468cb8e8a0893a46ea60c6d395157a1a6d711d2e82edb672256bf4d4b188bed3a304798bd2d51165c7c758cb609a71328a2fc53db53a57d356341c5d660af63679bed2b49)))))
(br 146
(br 90
(br 143
(k 6 9 0x2271b196c10fbae88d96a4eeb41c4d8ad51877b2c9b3f9d663851d7d43102236b6955d9611f6ad2ce4f09)
(br 153
(k 6 11 0xc12062eda6584d35a52189ae44e9465791e839352c283c254e27475a13114c4c149d5afb1a679842b4c27612bb30d1d4a8c15691263bbc8d92f12abd31aad476125c9d6cb)
(k 7 11 0x44ceb0fa898cb2e66b092cc4eb4c4ec9c438ad32c81a26639a91d20f13698ad4ae4e29d27474ad77d947da4225e5ca56128d92146c4e89d5cc260e242b91a6af3ad2707d2e6124d63677a4293c4d9e027db612ef0fa3fd1b69b2d6347)))
(br 86
(k 7 13 0xcf2623cbacc70a3998678b123a9d8dbed8e49c96c7dd739135758812e55e19eaf3ac998ef578ef63a8477842a6d9e8fa053a53827bbc064f24ebed0358c242fdfe938cf1473989899d64ff44d868e89fa4e1aea30757db1d1ba3ac430d8e2c44ec9d471f0f60fed731ccb588d710eef4e94f332be155464dd96cf84849d3b1f22e4e62684b3dd63aca31f6232d730d3a9b95e28d8e7fcce06c1)
(br 94
(br 78
(k 6 11 0x745c881a12b9254bbb8a448fa6626d1f89a0e172b726dae5f94e5dc8497846a8cb77d85ca8cbf26c7daed8e44d21698c781837bed1f2fdd6a12126984894628ce6a11fe75a55f640ceb34daec1)
(k 7 11 0xff65bac8d98e908ef236af28d0a1371b0b94dbac89898ae60ed309b5c9dec74887da8484b2cd760b3c3c91b2bb193bd82a70ff1831b14e0a339a3430a6c30add43097d8398c14ac2444c6dde45c9e93d84bfc30479246ca44c6d96bb))
(k 1 1 0xc1))))
(br 142
(br 94
(k 7 11 0x2244aad45d8699ef755c92452879544a598ce5191ee285529c845b2cfb5d94e712a233d120729527a895d98e245ee4e8b728caf20ed3226f75ca149692d9888554942ad11f2a28f9ee95a481653a39a567a15ecf3dd5a33ca72caf727632c1)
(br 82
(k 7 12 0x46483aed1f3dc3054e41d768f9ee5d20e29e669ea3e7b8a747cbb41d1b0d35388dc1d768f80cf72e91f172f7196bb13d5da3e4653a2fdee0337dac41d768f8cb7ba361eecb4e45dc1d1b18265a0e8d8f78fd641ec32263054e46cc11728db2d7632e3e568a2c65ee4b)
(br 86
(k 7 13 0x1828193b84ccc318a8ce52d43d12539831f0c18c8eb8f8eb9e875a0681226759517d8a8d86068d94427a63bee6630d098f98ebe25453b04a18ba742a6268d8b58b881997139dbdc1e5f6222af2a51b818255af172621948f24d524e92afb759ee147552144ddd73d8488514624dd69d46c23d0afb32cc76095123c88a74c7126b93bd6acf)
(k 7 10 0x11388982cb236fb2747b8a78d88d9fe879517bb2d07236ef44cc47d88f33c51bec42bbe364252133c8911a69bdd96061b0a42bb0f612a7b6990acf838d30fe699eccb224518635d8638f8cb34d9e7bd7e22b9))))
(k 7 10 0x2a7315248dae446cff2ce62212cf569031267f12a4eb4c9b2a22cc48cc5212ea22bb5cc1c1a6952692144a22a48d312a4c50abb47d7233d1156bbc28e1e2e6127f85cb3c5ba75ae46c84b3c9d10921e8dcc52abb2b5de4cc4ea929519e7fcc4262cf69ae4ad8388ba546066234c8faec65bdd222453b89262ad12a7f9ae3eb0632bd))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [100] [102, 106, 104] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3) h3 h15
