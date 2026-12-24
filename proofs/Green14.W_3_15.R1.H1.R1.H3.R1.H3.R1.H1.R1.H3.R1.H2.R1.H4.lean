import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H2.R1.H4`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` blue, the next red cell at `p = 111` and all cells strictly between blue,
plus `116` red and `104, 94, 100, 88` blue, has two red cells `217 - 2d`, `217 - d`. We add a red cell `217` and refute
the resulting colouring of `{0, ..., 217}` by a branching certificate.

The checker (lane-parallel unit propagation on `Nat` bitmasks, `step` / `advance` /
`splitLanes` / `reject3`, with its soundness proof) is copied verbatim from the merged proof of
`Green14.W_3_15.R1.H1.R1.H1.R1.H1` by Michael Siebert, and the generalized `closed_to` bridge
lemma is copied verbatim from the merged sibling proofs `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H2.R1.{H1,H2,H3}` (targeting the
merged parent reduction `reductions/Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H2.R1.lean`); the branching certificate below for `H4`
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

def rootR111 : Nat := 0x2000000000000000000000000108000000000000000000000000000
def rootB111 : Nat := 0x7110410000000000000000000000

lemma r_bits111 : ∀ x : Fin 218, Bit rootR111 x.val → x.val = 111 ∨ x.val = 217 ∨ x.val ∈ ([116] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits111 : ∀ x : Fin 218, Bit rootB111 x.val → (108 ≤ x.val ∧ x.val < 111) ∨ x.val ∈ ([104, 94, 100, 88] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed111 : ClosedState 218 (rootR111, rootB111) :=
(br 112
(br 98
(br 144
(br 127
(br 89
(k 7 12 0x40c9ebac5b8cd4fcac8c88cd1e3640dd64da5c4ae7a27b712ecda634b295f556691b2bcc14253b5689327c9903daaa5e5afb28e5697628e5da56572567b4c860a54991d4ad3352d4fad489a6e9e96b3accb20e89a6e96a5efb25b23aa84f66f0316a12e358cc6ceba398d5555d1eb851f6eb1ee9b8afa398f2d95a342bcc14f976489859586d2649593e57a349325e5ae7)
(br 79
(k 7 11 0x20d1318283a270b2fe29e9e496163048d4b46d25ae789a6c4b4a5a0e2683a8ca796abb1063061e28e930a5a8c4dcecb0fa9a91a3d535b6839bd55a1b449a7f25a68a541c971773f2b51b9e9692364bd465afb)
(k 7 13 0x1368d1d644d4629a830815bc4d3643d1921e43e9e775391914b0f65c0c8c90665839df68332c41d3466a36aa46c49946758937da3689c9453946ed8785a906b71963ae4aaf95a542354f28221d1a73c4d3640d467599611a65d547a9970f53b1c39d6e2470f5196a20d4ebb)))
(br 99
(k 7 10 0x2d42257651c3c738794d65a39d2d1e4c18e92d1ceb324d1b1317e46dda1672d75859bb647091465997e5a93f070b35a92e8792d2d50f4990f2d487a5e4ba6ceb5b896a6cb3738609ce9b0935aa324b64673acc87a9d1a29ecb29cb514e3056a9b41d3f03)
(br 92
(br 90
(k 5 10 0x9909b8192ac32ec4193d4caccaf29c5989b3a8ce2550687a343d8619bc38c451a1dd1141cfa9f)
(k 7 11 0x40c3dd0b1d07aa0aaaa68a540d070f2d2a6867a163a408fa32bec05952d0465368b320461a163ae7065c0d061031d14b033d5ce282295ea6d1f467c75f60a53ec54f54761e790874591d43d023ea063ec819131f5f66d4f8974ccb40cd3e8792311565c3d2d4589b25c17bed5e3ed0f21ea51f62cd2d8e8f519e9b87a5c3ecb233abcf23ec4aacca511d7da0696a7c96a6d823ec75a9c2e9ce7da6d0a8d))
(br 141
(br 89
(k 7 10 0x11726f070a59786d4f92b1a58ea5a6567bec3187b618f74d51151d3e45c2bd1d26b513797a768b93991a224f491bdd178e881c64bf27b23a3a344691d26e83a1347498931034466f4720f1d44d5b6193f232c32bccd44d3e97)
(k 7 10 0xc325432c4aa4d8221ce75da06a5116216bf4993646445afd86ad1f633d0b116e739911319072960632c2b902912558640cef2fc9cbec408a1bed4b39d16a8c1d26af15a26ccb5791332d2e2b52f445f65d849936af0cb28aedce2ecef3ed0744d6a9f))
(br 148
(br 64
(k 6 11 0x8ea2caf2ec36a6a3d448c774a769e4568e7474a72b60e39e0616f1d7d9eb550b383a064ad0b5f8f54acad918aec75f629e1e8d05bc750f7d8af11aad819772d)
(k 7 12 0x122234f31312d25a578992d8ebec33df67593707286968ca88923768651872315ee783a1e12eb715e42a4ca721c3aab448885cf4f2a51264e51129e7a96a1e8ea35f68b12b61a4614332afd238593d17746a3a911b485305f64ee5aef1225a99155459a1e4da244dad4ad5b841a249114f0f083244aeb52b5261ec76c3c2a73d3c982fb42d4a30ca302c95cf26095a48acc959f673a5a41abcaea9d1b03))
(br 155
(br 64
(k 6 11 0x444ad25644deeb332d0f3ac4b92d5794e26a969dab329c73abcae3ace75295b031eaae9559aa8a223338e91143cad4765afb)
(br 57
(k 6 10 0x7b99b0c838af59cac8fbaccb43c9d88ec1d2a48ce723a56932cf5993b24d35594e7097a9c453efb0fb97aa69a9d64996e146fb2a2eb918a72cc5aadc52a7ca3b9e7703)
(k 7 13 0x1d6af32c1de932955e15efb3ad6f030af08957a0df63ec7da06af65a7cbf19a47476a94970c266a7d125a8611e440e5a76ad5324247112e669844fb043ed3e2c9b51a27c40e7688a473d55476d95151457dc74e70932ba3a3b53e73cd522b3)))
(br 162
(k 7 11 0x51c88a16bf206859770f39c56857c2cfb8ed544f92341e6ab2a17191ce8790f56df688cb4a1a5e2b49fc66163bd5b9191f28f192065d89f5bc3c59a5677c8d064ec7bc8d0724651b0d7e3d43b68291c2d0f133035a92b4450f20ea1a570315323a9383c2dce1773f4ed1f1662cd9e4393d1032d4fdac54e3ea1a5f352865ae7673a4c27f4166a7aa5141aa8e74b6a681a763d52dadc8df673)
(k 6 10 0x116b320e9740c889238395585afc99913ae99a2bca7819965db9c39e262764ed36a7819d65dc3cae89f43d0b928af41caebde3a4749999b559abec87845adcaf2b5f60db137b89f5554732e072d))))))))
(br 154
(br 90
(br 79
(k 7 11 0x22b073fc96bdc809eebb22a96b0c83867306725462a26ce77b937176c72e45d966ff3065b1320e3dd36273174b4c11fe3fceb19a589bc5d1307da7a0f1528e9bc667644c8aabc4dcb459b06570325a2d2a8cb6228ca4a7bbec50c83c4d3627e6d41c976186d7d9de0e26d4552d5d8c10f6992fa9d99a951dc9ea0688a45671b)
(br 97
(k 6 9 0x4044dcac2b65a7383cc4e0249ceb15f1b83888c6deeb32662be562bc96c148bc1dd6ef2d22b4862445690e7e2cc772ea9b3c848bac7b579ee1b54728e56cdc958d83aa643ba0e9b2be5703)
(k 7 12 0x23c968f69b0f6bf1037fa8c20dfebb1ee40cde256831dc917f8f212326cb4f6b30834a8ff202eb1fe89a2273a6c976394687034a32ff22f074051f758690d33b10159b9cff899073fd4715a24f538292725dfe88acce7256360ca7f8798dacdf610669060ab4c734dd4489068fa2e8d95c44cf260a2a8db9e0693)))
(br 115
(k 7 13 0x2ccada6c4091b3c857966794ac548e91d2524fd02ad96a148189b20ec329d2a2055acd12b1728ba269f29d962b41b6267fa7d66839190b6a709356acd3331e06c10a712780b22b491346e0a7a9433fd13117034ce326dae8bb0a2a730c4ae2a7a9f680ace3a09381a9d9a294368cf8bb0c54e7220719a2accbb21d5a91)
(br 95
(k 6 10 0x127599ed1718e122b31de59c8cf68b93b51a6475a1c41cc78d91d1b477becbb9da2e9310a4255e424a38b8792b4579118da4566c3)
(br 125
(k 7 11 0x79212a72b48490eaf23a818ada3a4cbb3fccf246678da0a30e96940cb4f2102930e2a56683c87f31a947b8673c9ec7aa768899a8e8798db3c92a1249ca3c6eee51e3a9348acc5794512e51a6438a143792b389b6124e437d7488cf41674532a371d1f5229f)
(br 130
(k 7 11 0x9695a9915e16695349b425d4e20c59a94db1513d52880accaf8a83d96986089cb566995d9e4438b33d91548c8993959a067925ea640cbb2067aace5e0dab32ed3e25c8dabcad47d8691106369030eab34888325e4d9b54a5d89720641a953e0d2b340c8ca269f46d5ac1)
(k 7 11 0x4bd171d663c2457a265dbdc2b65a132b327e12ff28e21491bb8ad595323fd474fc0c8f9965995507bcea94c3818c17a88b10975a9c4cc0c8ea8c30d224aacc668b3819964de269f09959a06ad8c81d6123ca64809fe818f50c340c043ea7cdab90e644d0360ab65a97))))))
(br 74
(br 142
(k 7 11 0x1d70548ce7126518eb599371d6af32d022be3627cb723675acd3a5cc5c458937599647ccb919091d6af32c8b0eb5ba760a2344e96e770e64ea25f6ef0b61ee838c93313e5babc918e70946d117d842e8afb405070a2aac55cf2b1da1971984a1e2673b182cb2dd1f82a0244dcec7)
(br 130
(br 78
(k 6 11 0x4dadc26d6e0de9332d0342e72670c722e2f499135bc0426c269ece75ba445788149a0c2988340912488da28c3793f3dad4d29f)
(k 7 11 0x2053b0da76c0ca08ed168af12536acce64652527d1f091019fa7298836d848ca0f3746ce61e5025bc54818579668fae840d34ba1cc8ba94409d68d9feaf46b048c8eb11ab3a889f2449bc0c83bbce611aaec5c24dd685bbc4fc0d1eb523e1ce9b899d61e54e24cae8ab092456620c49acd8224c27c9dce537130794dc0d2327646bad6ac7))
(br 138
(k 7 11 0x9dc5d1106f07566445865bcac8f8b344903166b595c8c4f8839598e29d4d0de46d1b3b123232de071925675a166593b4bc9f4c45bcac8941d1981c3c7b88bacc4d967073dd0b959136389b41c830ba0b6fa35184a896b11123a8a3606e7)
(br 146
(k 7 11 0xf72ba84bfc6096e2dd070f083103737795342c84ced1195bec36867bed9ae71752166dcc8b320d012222cdfe52cac44b1d0f6681454a9f0837dabc65a2e9b2367ba12b324cc760a347da36858b3a78cd576323dc1b57317226c74d863a6c4fbec1b69a22eff3dd1b46acc8bb0d0b48e56b5)
(k 7 11 0x40cfb2470743c257397d859a456b010919f8b527673bfe56122b521691a0c9195ee781c645061242511879234dd3111b81a3e6192642d1fa08611c45388a792655198c056a4443feab1731d1b2ba84cae32ed)))))
(br 64
(br 150
(br 129
(k 7 10 0x454609ce45a6c4588b1e53222d011dd3a3dc608f37527536b70fb2691a4d8e727cda6682f0de6727c8d05f63a0d234eacc1848924915092839990131a25ce780eb4da9c94747d17405d6af23275a1e4688b20c853bf32ad)
(br 89
(k 7 12 0x46c89bdc8994791c14aa95b8995388bec465f67fa0a8084bd5e26465d73f2261eea3bed1544e3a91a2251457a03697fcaca39593fc7bd76ae131a3c15d7171671053a4e4bb2271d1d60a26c972648d7f8b09ce9d4ae02c7)
(k 6 11 0x5bc4cbb3dc9f98267bec39c9d4d8ff1fe1ea739b62675a6d721e435895bfd069d5db1c5693b57875a644b893339769d2b56e1124b982fb4f8f761bbc9595a9c89bc15d6266af65959226f76197f17)))
(br 138
(br 129
(k 6 10 0x3d49b5b9264fc3c3e93347d37a6abb0520a9da4653a1661c64838b74da6e2754e46494a8a8ca7566e7059d75228791f14f1943d3716723a688cca5234dc50d6657caeaa80875c8c91aa69bdc6728d)
(k 7 11 0x2dce72ec33d4e20d6e54dd6227055d97e91b1c738af39e162de6e75a1e91c5c2beaa42e1e22eeb15f0b8298691bbc235ea2569dcdd235f823626f58c9171318bced11828f744c3388d475ee4760e2a68d276032b415ceb3))
(br 102
(k 6 9 0x2cd3943c5f89314b94afcfb8089b29440d226588d147b8af8b8932bc4995efb779273dd231defb5998f1d16e26dce5f98e919f624d1111a3ca72fb48d6725)
(br 96
(k 7 12 0xff14a328f253539167454bc9593989a075d8cbd47fa325fa1e0a29f7d89b1ff172167fa7d0f3bcc746c9445dee85a1e2351783839ec29f7dc744cc81da431e5e99d74bb4de3215e42e2e27d8f5d92827c4e9d22ead07777a07699887da7ce731a4ddd685a2614a4d9b4eb4cd971722e85a4689bbc9ba323ae468da27031362353a33d4e4fb1e7305)
(br 156
(k 7 13 0x465232530321e839f631d671d041b48933eccb42c9748c6f77857c6d238193342c4bb2d0f8b8cb0ce4189325acc98a26bb63c1446903768808b37da1e8d1f4ed9289f92e59a0eef20f178e8adcfc59cad0742c76c5d038c89b2ec89c5c2b5d691bbcfb1de4dd433ad5e57c8d2365b9da460cf89a373f7a91373acc9ba3691c0e0a91)
(k 6 9 0x43d1d12341aba1ee838ec6436888acc45c3dda2fced92830d7e91bbc3bcf75f9117da46b38e92531c27cda8ecad0b2b42bc0e3291))))))
(br 54
(br 129
(br 174
(k 7 12 0x4c602ed11b093d4336530f13e27e564ad3d26d13405ce136b787c547f93e3d47aa2b3b4a4c33fe9a27c61ad50f7684268e9f43d394ac73a8e94c051b2d08aa5b3d4f91b02293724a7eb32da3a664f42f89f65c6c8bc4e7287c149c9754188328c50d069ba56af26e95acd1a3dc41c2c66d1d054f92922e94a0ca5cdd6f19)
(br 194
(br 150
(k 7 11 0x14740482ab420cfa28c9b4495a272672b53a5cadc73a1e8094654ca3a0d391d56a105ba9a55a930b5768972de2a80913405ce7b9728b8b1aa731465814e460da4b9a3a7cc088394929a68b1dd4b5acf4d9c9012df5322295d1ed2454b3c052b45ec28d)
(k 7 11 0x12f48c4e865c2e730528e4a6734d3b4cd4248d89166982959058485a637059ca533d073cc6da32a416fa9d9c9592a639edb394699a0afa98b38dc1451c8c41b9e7b1523e7da12244fb43ed2212fb43d1539cca2b4b91c56a16f7f32e3345))
(k 6 10 0x5d44ec5491a6ea99237a89d44d3782ce448d1f829398ca222333747c5296f238aa034d26245523b090513e65c553a7f861c14a5c64b1a5629597159b9733d212256e748cfb329151c56b45)))
(br 119
(br 174
(k 6 10 0x11a94bb42d6962530b7da1f2525e1d73b7da1e8b9db091099bc544fa2a89a2e1f68d30e1213f3b45cb787cb44261e27c87bad0b44d1e51d0f2dc9ec5d0b44d3a44d8f05)
(br 204
(k 7 12 0x94afdda5ad14be89b9297da475946a9aa2849a354d5ac944466e14d5cb2e1e5fc549b8793066292a1224f7d22656d3523496730516e49905618f62dcfb2129323c2d5269d34875534ed45c5688f44c153e445093ec8aa127da47391470f28e9dc0475cad1b2d)
(k 7 10 0x1ee9188a03451272a6fb9ec253919642e47152824f531a993b9c88fcf4b7997394e91f4ed8f0513a15b235189728c3aaccaf46891a3d862243ba74975b92b43c88bec2ce231b16e88c4d3e15b134eca9a1e8fa26eb46c4f90f9dbed272d)))
(br 99
(br 79
(k 5 9 0xe72b16e24449982b52e5360d2b55da231311222a9d5c982cb)
(k 7 17 0x12251c9146acc59897947214f57fa02769ce88ad50e4145d8c10f26989a0e8087973ad5261eb2b1feeb1263d4d3132256e65892c3c7f90f22e739ff8589ad4494ea959ce89acd1a9b0625b834ad5264ac91405d62359639d051ea82a4456e0a4adfe8312782c0566114a6906ff22af521e54d962a6872de27055da742ee321a4404f2bb8783ca1cb72460a3d97e32cff44d1aa3))
(br 139
(br 89
(k 7 10 0x1fe495828ddd4257197f8c31723cad60216b1b82d7482c242364a4dceb10951b2cbecece782ce45f93d11b3b7393d919d650c65cf4915760b1527251c7544812c8a34a7d3a2b7054a5133dd5a146751478da7c4166f3944c7b8ebaea82b0cad1b2d)
(k 6 10 0xff15f0b0abce5094b626a312d46d6a8291ec323243e5a9ca2a4953d4e4b3abca382b2c829055795a5fa5a42c9cc1e522b448a951e2dccb4e8aec3c7bcb5728b))
(br 89
(br 159
(k 7 11 0xe715a48b0c275ce8992e5cadc8292f17e773d51128ae74891ea52d42ecde738737da363ec89a252e9f0ae0eeb94d8690ee73a6c973a87dabcf539c28c4522222712e43ee3288c95152224ae5b1328e88c6d3e49d114951513baec6e028d)
(k 7 11 0x109495194442bc9f8ca0c84afcc31154fad424f099e8ff4047fc25113de4a7a89f48e2a8d127aea7a41c7bcf55d8ab9c2dd361ceb74e94744d0110709455114f9da3b49dbece73dc5a63289a2284ac2ff48d1b2d))
(k 6 10 0x444e67713b130b589a02295729b1828c8c187b2c23572808469cec14e52d4fe4afb23284a5a888cf3fd364dcff65a0c7aa0ec3))))))
(br 174
(br 99
(br 34
(k 7 10 0x41444e0a6916e235d62d482a75764042da34b75984cc4d472d10e4f96af522a5b8ff5d8ff105469331359b9c4650f418b3738de3343cc151acb09b4e89d28d225343c96b2d4c8a34f89bc152913e73c551b03)
(k 6 11 0x9728cb3166e72fc2fc9a27c5f934e728a44b913e3054e85226758bb4f8851827d1e52659ad4828cd475221192aa0c53a5c8dafe129912d8ca523ac75ad60a2268da56b38489129aa8c54ed4a6068d))
(br 89
(br 44
(k 7 11 0x24c4b8aa2eb044192e4fb34a0a9441841d456a991c43fd260fe5d4494a7922e2d6067d8fb40d053b4e641476a3a93296364a4669db19495fe912121ee7f5a8371fcf223701424959d68dbfd034889144d150f23f88ba4ced415231b25a4b5058b8fb84a2606a4f4ee911ee32ff248125da45cff929038aad5728d)
(br 34
(k 7 11 0x28ccd3040fe9f26d828d2e4175364c899518fb529727911240c3adf669379012251a106a355cf22347973a742065d4c8e228e7fa64f2404710e7179e51ab520a81a36739f65b9054dce77f8b73fd1b3b48d4953615c1a64e4b294b7a59592070513d5296efb0f6bf24e8cbfe1291)
(k 6 10 0x27c459034996a6f23252c6f5a841c243bad4d29911d20d3a84a565f88f5a9c439d4a4c8a53885a9541fe838cab49d34a444c96a14e4cad4ba2447da06b72028e89948976934e8cd1769d39d4a79)))
(br 119
(br 44
(k 6 11 0x1968d13e9da4c3ed4e5695e2be06618b52fcbb8d95c49d1b84a0630e2a858a3bac76a9515879014556a2d4b7829cc5aa2a42982b9)
(k 7 11 0x28cbb29ccb11a28e6e21c6f2dd3b05216518a511ac14f91d4252d5bbec2965222e36bf1178288198e2a89a168dad4518578594732d0b439052e4ad618992b4968f282a74b55b86f12231ad45abecbf1e45ba3656a5d264950507d5a90b1516e42a5d3e4a43b452711f41de1e7d9e49d11e4ec154a31))
(br 129
(k 7 12 0x15b19414a512efb43c57b9c7d9ce24e3282a9c8992b41913465f682adc4d96a23c99b2e2e85a567d9ce5b895ca43360331878b71d73732c73a164ddfea78c9dc4f465c6e0a0c6628089d30418982b59685aa7446d6a5c9f48525a9b91b2ca362a1070b45c9fa9aff10653d1e329f)
(k 6 11 0x2fca51965720a4c9868f15a2dc629d10187ae425d193fd3739e268d91939c60c150f6587310b1314a87b2c7fa025caeca290960a324e8cf41a5afb30c5785b964f644d0b8aad6569f)))))
(br 44
(br 194
(br 99
(k 6 9 0x4e5290fa5449982d343fe32264b58ab349196a82a322fd4184bb4668b9a28a2b2d1f84a269cc747a8b727e122ed0a5c89327d6a206cd2d485405332d1759c99a2471332ceb40d1b8a9132d65a8d)
(br 129
(k 6 10 0x7ace54d0758ca2a76d143d60e8fa572911991a5e5a9114adfe4444896a718d891949155ccf445926569090c2b34c9722aab3083599733d468ff2fe5ccf53f2d)
(k 7 11 0xaf2b48aca432e1eb922646d9683889a6cbb106fb2e4c31065797661ad6569f27a51d014763694972475059c865bfc4fc6e5a17699224b516e769298ea447919a22b1b3fd223ad2315f1b44d6a8d9f841a24990cd5f9f673a44792524659a8d2b4809224a48dae5011fd1a56ad656b3)))
(br 99
(k 6 10 0x5ad45391124c88313291304793ed34919668195350612ed1038aa4a65a2273b348ba1e5f9ce4e60b1d0f541672668e73ad1348d038a888acceb24ca8c0e128d)
(k 7 14 0x8332c16eaf7d8af61bbc2d5867d91565a7c27d125291a4c8992dc9f39d052349348a2e40c2ec556ab312314a48cad664accb3ed23445de4ad194ec3d9872339e0639c9189973acc5293b4ad7e55646474cd7dbbc918a5456ab030cd8aad68a732568c884cad193353e1f65ab34c151476a8b0959bfc8e96ab9)))
(br 99
(k 6 10 0x40ca6dd48f91976ada46c244153653b0427c9fa0b1d489822fca746c54419114697e73b34819da414eb4693eb510f2d46939e2a2dc8889f81d360a9d)
(br 89
(k 7 11 0x91b3515424e711d2aa2a608831e59b612126099a124a31e51a4c96d23a5517e4251b151ee7db35233719a3b6123cbfc73ae4919ea27c991e632808911ef3d888730ba8f8aad49191348d03829038c869414e70df238aa122033b32d1139e3a9d)
(k 7 10 0x2b44c94a4ea3c4eae42bd96519864196a4751522a9d334c317661ad6569f2c229d2b4e9724653113782ce4cd1054ea7220b394456b3d3b91145441e6f1913a2656b314fc0c3d89f6199648c75adc7da7ce62344e5226095b0527288a2ab5478ed5c93d0f73916a5d99657c55090ba28ccb4393e194795bc153aef))))))))))
(br 102
(br 90
(br 73
(br 124
(k 7 11 0x10f22e28f2d2cb378dbdc2ca9529cbfa2c2c81a1e2ac8cc6e6a23c5694754e1f655465a85c7c878ab46d0b5696640c751370f3c8d32fc9b46cad42d23290b396a1e4a48dd1d0b07953a373b8c8e72ac9143e3e2649f0af4fa54699d6832448dafe6f152a245cb2c6cf21d45993691a291b2667518e2dc9f1dcc74d9665f9e65b01)
(br 144
(k 5 9 0x47cfb43c7d9033eccb371154a966ab4a45696689bfcc72067fa269b9de5f9f71b)
(br 154
(k 6 11 0x3ac8d95659bdc76c4c2531b59894ace26ff282295223bc7bacc9b29d3e1569bd1c9f41aaa0f759c655a89c0c7e883888b38c9fefb)
(k 7 12 0x11b22280c0d2912905b013cacc8d8f27f861c04ff44ceb42e2e237013ec39c2dde1333147c988579bc549eca6066d28a47dfa2cc81d163242cc745e4a194be9d6599e6023ac34b1f0331c3ca6f178aa5402b1b808eb46c8da27533bd8e2373109dace032d8191f0bbc6d6698c0459937254b62ea9))))
(br 83
(k 7 12 0x42cb31de1d6915b87cd14eb438f64a84334d374f9cc3ad0e52966206b3206d34fa3c07b9faa49540caf519354449ac0dd64447b27e81a3475a7d66ff13641c7fa35d6c71ce8f898c8d19454489a687c852a50d3534d3e464ff27687a232363894c1c8c9f654e47115989ea7c952b44aa1e419c427857699337ba4418d06253074653d4889ac553e4ed29809e606ab)
(br 118
(br 89
(k 7 10 0x444e28f284164f6912064e454c047ba36638b8a93dcf61650120c9da5b2b7fa344fe0e2349b81a264789b11f033de36c30953de22234419c446cae63a4606ab11b468f70ae83a03034886b1fe6d46d429f)
(k 7 11 0x1030f61ef4747a7cb72fc9488f4a97ea30838da5495d4241c81a0e3dcdc14e0f1b42d2a03b81c6cef10e2b6434fcad1ec30f62464d5488f083819951942c11e438a9113d8a32b14f88a3298a029c90321657074aaac69a1634c61996369488d0ee77b0d3b479211ee2550b2b13e4460e5b94b03558446031b07b077073c93196c0d8e9b))
(br 123
(k 7 10 0x4cf68f4f96ed308327cca15e4f9863677b0c3683798445489a3e7561926362767cb4d1747a6c4889118cfe1ec2d8f6ff2bd1a1fc509ec832358644481a3c3aa0689bfc6b1374891a968f647c6d3eb3101548834f82949a73aa4454c241cf69f4795a1449f41c6f11a8f2ee48c868309a465017c93e51d1947d238193548e566b4a92b20e4a8e241a03032064d4c23f90691c4566ab)
(br 128
(br 58
(k 6 8 0x1953e7911e454e2454aaa5a71c29642e3039e9b481a2a18e7fcb4f2f923640ca35684bc6d66638c320640e8a3e65a88c6d36a9)
(k 7 10 0x51c2ca5b0cfb0a14465689accf913d25263957633cc0c166ab27cf2206f90f2b325d5250cb44693e45d2a215f250b4c3ba160bf85b4d0e45494c2c43c45172358625b1b1673b28e81c5c548c7a58c346d139bc450b4f90722a4560f3b4a483ab2f931c598b35492b40d2a85c45561cc4ab1cab4a56e6b))
(k 6 12 0x206ef1dca927cff09b55a52485fe1872b44d0b24622e83a64a142ea29690c738655993e85883accf9559e45993e4a48f255372ae0623ca79e4697cb4e2a7f))))))
(br 86
(br 154
(k 7 12 0xfb3fce727cd306921582ab1fe8191940d13998fd40ceb2acfb8f834acc349ce9bc0cef3f439e06f994a4c24c49bed5e5f84653ec1699194b435bfc819f696a4d66464ad9cc56e5a50a0444dcf1b618c11828122c48902b30a29555bdc8d8f72570769889cec8dabdf691826a04408813045355144fb73a3e11b4f9d49924430cea30a54b38c88dbe4ff424b315efb9695b4f4528119ec25194a542cf)
(br 82
(k 7 14 0x2bd1f3bd0b40c33e1e4a60e4a6062242bc9328b0449afe172108a3dc7784550e161249d2347df24250747c29da655c0d23129a0aaa7f8cb0b90cf427e5681a3e859f28b8575136590a7a2fc28a2682202b35092b40d0f48d4142e52fd27a94881ca4cf48d0147d0b39ca230494a4d01328391d48589328b042a9ce2fc2a29da689a08930ff59957011a6cf42d430d)
(br 74
(br 142
(k 6 10 0x7525cfb26422587230d3579664347ca1ae73bd8647d566f0af47da6558f747dce8121a4093a44d364591f5596675adc7e9f2779d65990f5545b9d6ef217217d95693)
(k 7 11 0x32dd4a88c33ad54a08b72364ae3f398088796583b3c5788724df64ba1f0b40e421870314e81cec81bfc33e56e71062bd47908d395a06739570b8cd1448d0baa8f942d758c8ab2330b39d1f2063ae3f23a290b23e9716e49b4c990a2ab39e830d))
(br 162
(br 58
(k 6 12 0x27d1f2a442ddf1d0a223b2d24d1f40d0227c8b25c9318629549130112d4b9076997e33d0b47df7210eb48e5a429268191f858a733dcf0d1de8589f1870b33e422072339cff42e1b19)
(k 7 11 0x509ee6f2024b6ca87121318da93242ab33c86a3256c8ec64a18590d80a7c868933bd01289014b52950a044aca924cbe20e4d90881a4430c347ba5249a04a9275063f467c344bc8459a06939b88725285a4cf7778509b46187f24dde4b606811166791d61926a923a2ae1669c360265))
(br 170
(k 7 10 0x1dc69a7c155125093e558e418d264f95627cab679447e8bf4990d3e51d96942811667f90d81923156bf12240a4e164cca9142549753a4347ca44434fea927c7fa842be424b65248a059e6521a2dce716e49903869ff3d539032ccc3166f91665225cd34ec978c17c902fb08f3e586e767886afe1675)
(br 178
(br 58
(k 7 11 0x11308169c8485a1f2913b42e4248481c6e82b4cf440877a4c9fbe88119f3b1f29347ccb1d1d68da161670341da6878126534133d0b73c343dd0220cff0fb8ea3e8d89f87a06022fccf23ec339cff7c8fb44c94c0cbf9093f3e4b33fc12d2e2fdd669c047fb3e1b2d)
(k 6 10 0x42c7dc843044defa51286521bcab24c97a7cff44e830d262484ef27c60a050d28c74808c17c93e619fe404f93acff86a262530d21a55be5211f280b3d032d))
(k 5 7 0x117282ef0fb418f9205de3e60289cb460803a193fac9292b27596aa30d)))))))
(br 89
(br 128
(br 74
(k 6 10 0x1db034ec95a7626288c1e064541fd45a598e41cad433720e256af8b93746e765b92b2de06d32268d8cf24d1b40d124251d44656fb)
(br 82
(k 6 11 0x12b46c223078192640c436132b22f1b3acab252a2a728150cdc2352641d17959d6bf1039ea8a5052524f2f848a10a997cf5258da26fb)
(br 58
(k 6 8 0x11346ca2bec408d2d30935f8148b5a69125e8d91d515557d8811028eadda6236c35faa45489d8aaca8d)
(k 7 13 0x7d9642225946a442459e4dcc0becc32fcda10c57244a71fd1aa10ff469265544fe228d9268d488548312b9065d2963b4ff24e368898ea6a126d508d44691d7d88d5f92d0fe52e2e8d2568db0c7fa2e93509549d97e1f2d30f91aaad174bd3a34c9b9b44987b97c349c88bce54d9b84ac8b6996a054315))))
(br 138
(br 80
(k 7 12 0x44c4ceb247031d7070fe67cac259356791b2732325683b3d1727293a98f7256cf97a0641c4dd273910667cad8667186558f74d8c326f0763869057679ec9ba0e81aac7ba4e6a9125681a2e8d92b0db354be320af409965a40c97a364310397a2e6f1172d8fe4e54d36c243c891232792052a1ccb4a047936cd66e9f)
(br 70
(k 6 12 0x1266184f9070332d1124d5737075818b4cad3d8ba268db4c579079d99657c4f9273b4a6071911d20c814ecb41f33b34917888c745d960de2545e0723)
(k 7 14 0x3e484c442574f51e0648c274a5186b0a46068e99466e072b0f2276a3a4495819b188c1e6eab276889075295ebf2121379dc5d1b0369853f0341d2a4ac7bc4476b2d1b44d07256224654f9563d907035283fc0d174eb4c868eb20677a041a52e48d5695be53b2d24281a1a41c3b53ecb106af1064f8df0326a934a895be52f28e97a769f4e91b32c4989f1749555c0d2319)))
(br 123
(br 149
(k 6 9 0xcf4649f3fc2ae46323458cc0c2d909246a53d9351ec5cca28319d9e495193fd561fb2544cff4653ea11454e94246a4b2d)
(k 7 13 0x10726a69c4ca0a4b1b45c41935699458d9569293f25ea89859ea9b1127a9bca430e068ba367dcd44de227fa372548d8c8ba0e446464dc2ae8b1945c41a972381855c0c9326a2455649c45f61f71146428522a2cd52d8dd1c7d92744d1746d1950892d5e5b3925a4de463e6364452d899651134996948cd5f71d))
(br 103
(k 7 11 0x7fa0f371437f83fc244252d95a0c919ba842ac4951b2b7f93b838adbfe27191fe3b4d254c8dc1c838ed41c254251623232428b92b8992b46df27e8952948d212a1122596571183b4c579134949dc85194b6724e51b48925222b727a7fa2337236a2c1e561432f1a48d4b4f9a3890994ab029c86ca950fe9d2463afb)
(br 118
(k 7 12 0xcb4ad2313b69943131a69189f9584deaa9f25a9ba6b2b898972ad234dc93464a18dc248992e55a361a431d2146b2ca191846d23254d4959255551a958cbfc4a827e6b094a5424de230724284a5a19c6f11152aaa1166b374b54258d1713b2b28a32d4745e6e8da7d236993f244831712cb2132cdc20e470720e15d0752a6a445214acad5703)
(k 7 9 0x26aa122448a34698d35b88f468fb499d49d9568392544484c85f62c7031231191a94106a591a32699191430714a1152303558a52068ca5af920615691528eb0d4e8ef232eb25a8c8a165bfc489197cc6d1314a295223ac0d2729))))))
(br 95
(br 84
(br 128
(k 7 14 0x2ac348f0baab31ca6a629f8b8a24aa811222848a36d147d9534687b18c833ad56555a60ef0b1972741d110afaac5cf747d2d46d866518647d311132d40869d16364bd0b25e85d155545e1a639d41973328e160cf4540a6e478898d956a5)
(k 7 12 0x18c8334c3ab0c7599632d8ea724a41cea14a32c8441c747794544c950220c351543ca9428b1f4199677a22758684d2228332d570b1064ccd39b88eb0e36478228ab3529556f709a41e2290a124784d60e87c8c2a94b0b5598eed))
(br 82
(k 7 11 0x101216a318c83a16d310b28e02405d64dc83424a2c05030d14610691bacab8f8fb7395e45c87a370b2168aa243ba9d9645c949438fb2cfb21a47cdb0b202489454d4db1b49be4918a1276eb3d906519370f64ce2f01212ed1124cd0286a370b659170db1b21e494db0b3ed26ef)
(br 80
(k 6 10 0x22a859eeef212455de5398e216ef434c749c3c29d0b458da46c7722d265588ac1d8e9124e85a3642d1b928c38a89fc9440c562e42c40b0cab1b493237152161a236932ad8f01)
(k 7 11 0x20c24d1a9b1de42a9c43d557c92942aac8f9f67b846c050b21a435a69331d461648b1de8d21a77adc859a6779f693538c308aa724cf713f8687ba3e49995f28120e3e63673a46c755a442454e15ef7196ed156a72aa8a0ee8fc343ad56c72050a3dcaa9daa3216a731cea3bc7ca3c488ea225464194f0d0a77caac6195e104f23dc95be50f968f942c44abd23aaa0420dd6659171132351b1e2a99))))
(br 87
(br 65
(br 149
(k 6 11 0x8f0c383a84ff2dc514c2206161ce5b985f6f7080c354255c868ca6d4ab3c3982ed64b730e1a152d33ed4a2169526ea1242fb474b089b16b9d2d40885bedfe8928a679f25293310345444ff2946e9d)
(k 7 12 0x3e4289ce20e95202ef61ccca1b2cff27a94a4e8f841ce7454a4ff23e83aae4234c4dc1ca720ee7868a2a750d4a5df0b12628a8923244936cf47ca790897c75194b50b49c80c7df226d0b77bec3bca9c1e6632cfb978b8c852909555c55199b87dcbe3e2171f4dc96a844d52a4e93f192dce741c4dd2a3dc809ac9d8398252aae8f03))
(br 79
(k 6 10 0x1ae0e77a16c30d6ab216d32361ac90aae0e46da69510b21b19102ab4aa024052b699de9b20669a2e40d012762a2948bc6cef14a19e2a8bc0dda28c205124eb4cab25e16cb)
(br 128
(k 7 10 0x659333bd86959fe45d073bd2b206a39ba8425b03409f20f647994a5548971078193395cdd2aab10e2aca64fd521271d42dde5188da54a528df24b45368b1181bec3e4ee26d020f621e067721aa2a728150847a35451024d926479955247cfb21b0b41c8ac0c4de0e4dc5c558c34096e45d0e46cad2ad3)
(k 7 11 0x2944794ea9204cb19e5591b2330b49885a4df6952849d11a458ac985563ec31a6c26d2ad36789b20661b9c8d32c438734a93647b4d294483711a6189511e4ac551f69a24cf33cac738937d9de61a2e1f72511aef34d3610a992a49d658869df0b0e649bed4e46485a0eab1121cd9efb1da5159ed30ab234818a839204b730d12216d346507769652b1d))))
(br 91
(br 74
(k 7 13 0x11f21b033fc26e062762f2c7499195053181a6c5393686bacf30f2269707f95a264cca3a6f1581b9c81a768f9131cf2b47d024ac54c7e1a5383bc4c80c7d034eb4c2f9210c28ec654e3e48cc0e3e1da9dc0d3613a9b33e56ab13623f1d4ea6e1828fc3d554764214d8fc75f22a71139c5150255c7cff95888c042ae671947c80bf606fb)
(k 7 13 0x10d28c434f6459d7031ce54bec9d242869f227431bee06d314a4550345aac8a9190da350e7398e76395640c541f8fb252e7309132eb0f2ace73ed26651124b903739f6754885d43cab226e7113418f7739f6754c87531c770eafb11563aac8125c45606e74e88f898a527981c3c4e9f290bec4549d81b9d4a9b))
(br 97
(br 85
(k 7 12 0x42c48cd71f26a48d8e869034f8a9456030720e3ad018689739d077c89bbb435c06068f1da40cfa0ba591f4a18a90b3de4a2a5014347f42cf90c303328f9106cf42c48bb50a9b0651830b48cfe304425829f76b2c4fa021bc9f0f98fa2301359232fa90a7f0b08f959364fc0c9711f9189147e564de07077689bc7c63c8d111f2e73dc9086b4887322d060be8b4cd1b95a024fc1d9e95)
(k 7 11 0x1011da44e029b1120cb8fa552f230f6404931065160289a049691249c3536d309167a3e21e564191b0758d97d1323683c7cf74d8fd65b9c8d9a624c838f9096793746dee44c9aa05da5152546d0718e81a5689cb42568a4464b3780a8447cca47c8eb9c934a996c1))
(br 96
(br 85
(k 7 13 0x1531f1024f9068515293081b68a94193f031f6838f946d0d43d1f699061eef943485918eb3ed2627c2d92287bb4105069381a3c408a943d194993a8186776a2a23685bb53ecb07952885b9c85a148ac0d1612185a0e81a153ea7)
(br 83
(k 7 10 0xe711623d21699d40f2eb878ff73885b9d0332da6870869e483878833e5f621da625490a2dcea51a61ce42464ff42c957c85711e833ed0f81887a0cd386a4c8690d4190b26b03738f90834ec2c868cb9bc0da69f)
(k 7 9 0x7506324e1e9b032a7d1e25a8724c9f4d8ead321643d0b3ecff4990f4953ecb2264edf6738750f733d1e9f0829322e45d9e4f91f49a6da64544789f69bb48a90f34e1a9d1ce7d846c55297c89b86a4d96a5)))
(br 85
(br 83
(k 6 8 0xf94cc419198f9feeb1d65cdfe849fa23a9523a85554a183c8c9891f28f0f4d841922612363227cb9d4c87c8e0f03)
(k 7 12 0x671238c8e748e568327640e529aa470712311148ccb03246ff39d0645447646cf23a81aaa9cbb4eb4ed0183a548099e254454e2f910a4a92250a230123f078d91108183bb4f927ce70834e926738ff1521e3e4ed24ea6a3c06069b25a4890f454fd4991f1eca9c553a7f851e2b033fc20e0695c8dda195310fa9725af945602cb))
(k 6 9 0x1eca12463a92a48d0181a8c4b89312624d0650c0e1e73a6c28646eb22e2348339d2629c9339e6645c7ccb497849d0d0344d2b87a7e02cb))))))))))
(br 90
(br 99
(br 93
(br 126
(k 5 10 0x13187a2a4ecac5b86522abf4c91e548f94e967234844d5864565e7f9664f89591e9921e4713)
(br 118
(k 5 7 0x4ccaec544053659c6c4ae02ef48c4cd364cd0624d66ff)
(br 150
(br 124
(k 6 11 0x23e8f12624e367f8ff04b49c0475454da9b2cc30d064f91e46d332a71f3fd2691a845988f236b33288ac8d7e46d1f2026d4d8798ca647790e24d3654d2347899285069d)
(k 7 11 0x13f3b226a6c3c8da4654e6239d1b48e3e1dcb7115618a15ba6c9da4c20a7cbfa6627051422e49d6b84cd3a949b5361075129e9359bfc4993209a9927c8a96645ae89b30c5bcf2992223591e9f1533c8ff509de93369130be9b45b311feb3548a12644fcfcb32268fbae6b01))
(k 7 10 0x1132260f2354d97f0521ef5226828ef8aa1e227011fe4ae0287c94f523715ae9b443e9a39c879ceff48e4a8a93326725237154649ca2a4c52347ea34d0da8d91910e2b5d829f493a624be2691a3e20c3495d3ec149da864ce3ef948e2a31b05283130c45c91f99be5ea9d))))
(br 118
(br 97
(k 6 9 0x1e42ae470508f9b89b2cc3fb5e0a4b449a3f534ae031b2a64da5656d2b9193547e37070460eaa91378da45665c8959e4164bf1b4a93e47c3cc0447c8f2b41d3703)
(k 7 13 0x634447b20e8887fc5e564ec9dbfd118da344ee7280a4c83883ccc1850a889ea838fe9b24c2448d3face36122a72cd1123e88a5646ab11e41d4e8fa6e1cc8d2469123e919069087b41e568aa555616ca392b469bca5a821ea8346aac4a93741d1a4c9ec55a76935984398c4e8f260adc41922ab0b69322a95941839828d0ea95a024ad064ee0e7b0f65ba7c3068625b538fa524ce0e95c3d3703))
(br 128
(br 150
(k 7 13 0x17e872569f3fc739112e72f2b6978db133ad0e455110ea8ac4ceb4f89d5ba6c4e8f6b31723ad1e0ea7d4b898cac479663b9d53221c8323e8a92e75a5675508871f47c932388fa7f2b68f825d1e36959d536c31ae46c3cc45364caac52d862a7737589929e7cc0ceb47889d856620731081d3c96f92cc444da8ac4ceb4d97e93)
(k 7 10 0xf3512372527f1518644d1b8286b46ca890e2a46c75a372513f8989b8dc14db5d2ba285664c5d6559051571b223034ace744d2f8aa745094b6188ba5ea147e2644ca5c7dd647caacc5292c645e273545606fd))
(br 138
(br 78
(k 6 11 0x571334392641811d74951b4f939e069b2ba45c7b48d2b4683ac6d26b304dae8b320df26b87d0f691a22910ce919ae694aaac8c9fa1f26526e8e4fa0e5749b2ce56eb)
(k 7 12 0x43d2320a91d4448d2b61a0e25a73a6e262cc9b2849daaa958c6063d51323c8991373a229b186b32ae367f1d64151343c8d2188ba3eeb11b1343c1945718c0e5a0694dc4c898af036089b0adbe65a829ce9bce45991e4dd1e365fa4d3f))
(br 78
(k 6 11 0x1312ac28e55c0d138ca233309cc6df329083948b3166f523210729c2c0cda20ceb16d819069b286b37ccb44b53625556918a120643d4eab1ea0f4914a9f241a6ceb99c1440e0e2469509381be63efd)
(k 7 10 0x3fd232cc8390f252fd9187ec7d2981aac60a4a8985360689bd4a688d87a8f0513640e7246e1f2d25a1d68381a7689bf63e245135b48d1397c846c6dfe87c943ae6e8991f4cc9bbad1343d072d22e83917a38a187bf65293))))))
(br 97
(br 118
(br 129
(k 7 11 0x1dc1ad3e8725c4993e4043dcaceea110e989824f87346e0ead1560af1b4dcee4fc9ba84d6236ad10f2b44cbe5ba542551541d2355907141afcde362831f85836d1c772bf231eca3a470795a3c5487f1cd224a87f4b926478ad41ccd9418991f374fc0ecea378ff478d88d1cc7b1fd56b318223da62b4bb9d50e4a4b94b5ee4cc754b880c7d2b8396e9b)
(k 7 11 0x13f4dd1920b1514244e5b1b067404da6094583cac56c84a59078d89b4dc8fa231b90841a67131430b282a8a6e8dc1cb795a5448d2b4a891a6b1342c80a23075c92114282cfd078daa48a8ab7b880ae48f0d72b898d7226f70c249c1c75414a3c0636b317223e46898f7a588f5d93617d5695888cad232ae0e455230a18aa2290d148aae616ef))
(br 93
(k 7 11 0x4847a93626c8f899ee85c54eb12d98a460db11405353f50b5c956a91423ad06454fd4b51e4a43de5a73c6d36404b6a5b1b12d454da8f2ac4d65a7ea2ab92de3ef907ca168f9288ac9d1f4ce0a23c8ac7c80cad332ef132ae5aef)
(br 73
(k 7 13 0x3ad0323f0b0f67581eceba6c548fa268b96681cb4cb371362b4da5ac9b23e5f936569b5f21b5031fa5759ca43d8b345e962cc808f98ba0e4fa0dd622f4b2971f4dceb8186d0a17cd16168f08f97e4a50147c766d7c92a21642c5fd4e02f9485373b8568ad96be4954062e51c3b2731341d37819430f741c929b14c0af159b91583a3d3e1b4329d49683c9b48d8aa7c819f22cc04911013a8ee3fab5671b)
(br 123
(br 85
(k 6 8 0x6335c7c4a8a9a7a6c7e93f35c1c8f89f8aa5a09f234d4d6d726a4964685bbc968791fe06106611fe46b3)
(k 7 12 0x40cb31132b606495017c9131ecf928f0348e6e651364d65a549f23e4a927cb32b4ea2fc3aa6cb31369f28481a033d1f2ad32850b5cbf1224aaccad2bc6c7ca224b487206d70feb32b46b9669f8d92527c834461612d77a2f5b1ae404d72b6b68720c6bacc6ba169f3588b984a0a5a9f2963e65a9ea52ad206929f25092a569fa46c043690122a8ba0747969d536b9))
(br 128
(br 58
(k 6 10 0x41482be42ce7a3695a7c9faa12268bb9c45d1e13ed346e2b0323611b97a53034acda39c94a066f1d647e0621c50a3c978dd1df240c8a96695c4c3692b7c9d64bc7e6b2d)
(k 7 11 0x15259c4c88c5cef1173b91573cacab2730b13651c77959058bc6c2f85f26e2a47c889369a97c4da56f99696f0320e858e71cf154a656262b92673752d298b9370fb054a5457c883c44e717273a971722b1315a7ec7e6a44d2926e4f54595a5e99c56062cc8fbbc59c4ca3a3e44ceb9acacb595f9aa528fa5e52cad26d2ba3c0e5a6b))
(k 6 12 0x37a7cad1de48d7303106fd2a49c82971f7cae4ab7e91b829de47c2cc9f958958bbd49ec150b23e4d93e598e71564fcb656f90e647d237ca16ef226264234792d46dae4ac4bc6d660be3d4dc0e2a7f))))))
(br 105
(br 124
(br 78
(k 7 9 0x48c1de0e95ca44a607312664cd298ca0ef50958384d122959997651483c6d3180c14598a72cc9f24e9e1acab2068dd866e26c5d88335df44fd3657150b93b82d7da6e2e5064f89f1ed190eb232ad661b477256e745d372d)
(br 150
(k 7 11 0x20c50cdd5b09f9b91b5f9672cc9b16627d3647cacff150ab8aa2e22ab946537a3bdc46d425f932599063ec4cc6d234783aaa487a657255aecb9899958a12fcb74a4b91ce9b2ae1e4dc23d3e5fd1e3701)
(k 7 11 0x494a3ca442d7e4dc549b82d0bf499764a82a6b0115b13725808a785855a9cbf26e2a139859ef25136479725fc56da7d10f5d9314961617652909ee4ac85a770f3dc4ad064dc0e2b4d20e206a77a92917e95c2c4ee7226f3b8dc064a27d011ee8da47252b6918b32fe3655cdc7b8f7becae2a8d2a294a1648c3bc2e4a23c81a9cbf3de6e39d231ef1743d3140ca9a5255c2e564cc91c2d174ae0efd)))
(br 89
(br 85
(k 5 7 0x4549fa0b1b2570739c23dda4e8d628f3b17cfe4054f03)
(k 7 11 0x8aa348f2ec10657a36027e94b7b92f0578d97206a6d4ea34df1709fc16367b9f68192727f1b26f032b689bdd07919ec9d9154e826d1a7723dee3d9034ed2745c4a6068ba4a1bc771ae568d80976e732e29df61fc968f6f72765660629df6739b91928e9dc0d272c31347901222f71da5862b031da406771322a7bc5d3a44c898fe18d3b0540d373ecad88f2444e9e68e4a8fe5dc06369f))
(br 79
(br 138
(k 6 11 0x3fc6c8d9564e9f440d3a3fa546ba16516568322646d139a96154d1b0d720dee16e061b61747959268f22681a9c2ae062aca2d1e5621c7acad3539e3640e2e9b)
(k 7 14 0x11ef726e9322635e3685bb4aea74bb26e4ea1631a4ebdc4ee068da4a9ac052142c329065750347bb6621d49d075276228ba37010a9a3df689aed0b0d750889c2d1eed9f9b450824c6d36859ee4e881bb43f6570b478ed4854ea51037b905859131372141481a9ddac1))
(br 84
(k 7 12 0x5cbdc4f447b5def1112685855a471142d2b45def2512b878872ace78886b23cab40dee2e54e49bd452849a9d0b47903558eb0508f2ae7e8b93510e5b91b3f9286d0db0310e55cfe5b0103dc2c96a1c932951e484446468f26d56ed)
(k 7 12 0x3ecd72164b602499da56abc1f44ea34de4bcf64bd1335c73c052b23d0e404e749a6c1ee1654c80a7e83b9d3642d4e1829b41d265ac53bed2b47d6e771da2e430b9d365191e39cf623c8ba6ca7468fd2743dd7240d3a9b13aa748d0e1fc406567d86d3da756e1db0b43c30c1c9190f8a8f64d60f0313342cf78aa464553583cad561831f41d1509b3b61e41d5a41c842b53a9bc5d2695)))))
(br 96
(br 89
(k 7 11 0x1150a99767a5690376a44115223e50673a749086d3c92a7f94709620d0737c553a5688ba2b034ad134852d76a7c8c9ee48cb088a9d3dc9b8a9152535d13e6d0ff2b9572176a349682bcec8acdd17256064ed297d876ca5153de262747a88d8a9da4ea7c2c9da2f8ee4e8ea9116d949ee82ab63693)
(br 85
(k 6 11 0x9bc549d3dc5ba0c574fa56a9c8a883769f27b95e14f3d23e50642ed4b42448f17e068fa5a57c54b2ef079235ee5393a968969eb1b11bbe92d87c0dda9f)
(k 7 13 0x206a72dc0ad4f4e64ec154eeb2064ea161b422a751a087bfd4f0312b0b43903266a72547a8958990f2448aa54f981a756e13d3695af721e89bb53e9b21644d0b9087f90757c2ceb44d3e4a44ccff8ca3683a0afb11f47a3620c9f92c2d15275f21dc4788f4a94741abc7d8ad4f51e949da3b5fea72760693)))
(k 7 13 0x1ee2a48dda80acc9d89f8a9fe919ee1014fcec4f9ee261bc3791b7f9ee8d40cad8779d92d0b6f79583aa2a92a347f4d6369f25a4f6028a94183891c5501819ed662347b9154b5214d4c31b095445ee83c8c4f8f79591577c2d56b911b5296e216595592b2dc2bc6cb99464186d89bfc88895cb5fe21e4195deb2322291895a964a7ec2d521ec7fc8c832749189d16f37bfd052fd013da6566bb)))))
(br 86
(br 96
(br 130
(br 85
(k 6 10 0x29c9a85f99a5a9ba3f0d14e859194de6643e3f0314e215224e91a24cd24b43faf24eccd0b47d02f92cc9ea1616e3eef)
(br 73
(br 134
(k 6 14 0x1db371478da3e8bcd50f26e69853d161675a272722e2ca3718c6b83a6e5fa3e818cf3acbb3b8d342d4e536273321e41a6e819d63acbb4ce272d)
(k 7 11 0x119081a39871f4dcff23f1b31a425333a9daa894739d074de369e88daa63f35107a993a30eb630cd747d2a7596633cb4aae75a3cff898c33ae6f172067d82ee5ac6af353408fb3ac36c2d1e283514e41b6b72d464972a3378d8bb47d37136248d2999226f25d3af9))
(br 103
(k 6 12 0x73c6ceb13e5d9861029b136c39aaa48d92d759a61da8146c8327537171868597634d1bb091b0958db0d0b2ed13a8a1e7588311a4fd465b0d11b25a837d93729dd61d49d5d93723c9688f73c6d86f9)
(k 7 11 0x37c2ced26c4890b86aec9d854b4cb337889739367fa348990326e1610f53afce723e47e5e73a16835da1c8da261a73d538d31af3b2bce72630385a7c43636435130deef5d88f46c93c346bc0d178592747d032071b2a4578fe9990693c35dac3))))
(br 122
(br 140
(k 6 10 0x3fd0f21a5d886aed0e14ef955987330a0c0d265d9ce13af97d84d39d571f093598ff4fa2e16e0661bdc3ed3e34e1a8b98620c5593afb30df2cf)
(br 150
(k 5 9 0x35c43d1744d2655c7c3e495b9cab879fe89986bb0b9a8a1e43d51868bf9f70f7ca2ecf)
(k 7 11 0x1032375d2467fa0f4544c7bcd50d26b1d11bb28ab1f75d14b6590a1a1f4619a8a2d44f92caae886d4d6576c84e708576c74a3692469a844ea335868ed13a298e8cf10a5f6f2b293e4d1764fa24679767590d546987d9dc49a554e1f30f44d7630c5ca1aa29dc6185b499364ea563e574a99ff21274439562153e52c35db41)))
(br 134
(br 150
(k 5 8 0x156811fe1f2833bcab5d8ff253554e99440d262ac933fd3a3acff44d9e21ef93bd7685)
(k 7 13 0x12999c1c99c2c5dc3c8392a41e6f1b20e33dd62561687a261f429c55b3e0ed344c9a8f999bac2adf2bb25269933a0c2d0b572167588b9feeb46c94a8b0b8cabcb2a9aa8a7a2942ee1e8709e3ba2e932ae825353526b6519ea3a47458cc7c41d564688d26eab35877aac4ba55121a49f4e89ac64832ac9542d261070f34d0b48c99a6aa093e34aad4f03))
(br 142
(k 7 12 0xc31196192e5994e4b53e41d655541072db2be51744d26752aa30c8d2cb2b548893b4ab2172920e85d96428c909253753b62e57420e1e839876510f7da0e8b9d691d55f285276504f78487ba4c85156ed39d1f8393d7ccd43dc30a74894f88934c7bb9d8618439a251a4cd0b2328d23659b9c2760ed32aa2bd6590bed2695)
(k 6 11 0x207172ea5d6aaa2a0481987352824ec81caeaa428a52568f9968a34d3b1569bc0e6b0908d3b8a0c2d0f44d26216ab48d0f4dd1342877d063e578618a752b4c778ef29d0a32aae0721)))))
(br 97
(br 126
(k 7 13 0x214b9172a9152951ee7aa2c7b86d80a565d88b14554bb50b4343b92786aee46a1099599527c9238ba1a3e457c351f2a616bf1297b93517c42cdb039885dcad1f23e4644d0d2971767891c851744c80cad0347e0ed327e205079983baecb322c8f41e464bc96c7c8fa1b0195a06e720633d1f45c27a6924513b0c2d1f051ee256a185867a148b39e0e23cb341e0633c3f90a7ca044085148a563eab)
(br 84
(br 130
(k 7 11 0x1274b3acbaa4649e3e7a9ce8190710157c9c9bc8c858ef99c7d0339e8a58c0ee26bb22c5dc24ace270196c34439ce9b97e2560e13596b3ced41c47dce8b9da5160e5f0913b8e74993f3716b96a3f0124841d13a8b3c4dc7d012eccb1b)
(k 7 12 0x1350754d5030907540c849692d41c7ba05373b496c6da641ced15e96a370142d7e46cf73e43aa8b0173c7496a2e83846c4d370f796a431f3b50224c83bdc91bb4bb8dbd481a168f85da0cef44c848a39a90746ceba2cdca29135d91b679454d6032d5091f0ed57a3f0b29a195d7015f848442d15da7aa2489b3d2345ca894185a4291c1da6256a2b3c46df2bb4244d65a93a8b0140dcf0d))
(br 72
(k 7 11 0xa2c8c8ca8a8933c1fd5651542b32163be124dcbf34d2621680afcd35790945e3e41d09739f31d1da22551428a1246ed2ed1f8488cc2c2866eed2325f88950bbc9514244c068a94c3481a7a9a966678ab184bb1fc2ce369340e7227e3b60e59a470d21a8fa46ef1de59c0e8b05)
(br 66
(k 7 12 0x22f0b2eccf1d64ad131d044d163e5dc34f728a8292a17f458399eed0810c6838c8f5216a34357e1de85d5d033d4f91ee67c1d57210817c9033e43bcda12cee898f8829f2409730d24e82bbd0922d764a4102e70ef132edeb0d0b19de1b050e78b8934163655be59e26c9fa471308189c75ef2d)
(k 7 11 0x1d451bd483945869131ef69177417ab4c3f8bb868a33488b23b4511695448bb5091d19e75246464e78e9db4517640422bb50239cd33acd44590b47e3a41cd376956951374ac14c20cc011a681224284e7678e717e50cd6030d2168fa6e9ec14db09)))))
(br 103
(br 89
(br 126
(k 6 9 0x10726f3b21a838ee9b847d6c5f17683255cf2312d2d8a98287aa750d0b73769c4c9aa0e4fd214766e24448a048f27626fb)
(br 72
(k 6 11 0x45c3ba5e8c91b3b24c9aa841cf37849f68993746a0248d2b1d25691a2e48539106ff8c8d34649d5447f88394c8626f5073ce6267d953919f24dc93272a15163705)
(k 7 12 0x21a8325a86b4c46535308d31464d4daa124ce7868932be3a51480c365a34d1b82c2411612514a2c263a11ba2a84e72132d8690d2b71748d0728afb27ea886f204a196c4dea2aca28fea11273f91b0eb3fa29466913e5161239d179ca6246d131371796a060a9d1da4241fcea49c354224c95c35ce202752551a4d5211fdf60be7f2248f1f2812548d28aaf04b26c9d89b9e0aa9)))
(br 93
(k 7 11 0x10a54c774ecb4adc647aa3242a031d11f46e5a0be6d10a834ec1485849c7e1efd11f448a13f4da48420e0a9d21461142572364065691a12e74084eb9c4ada682c042768a48d2d958fd1032d2e5218fa12831675092f879a7133bc343b9364990921e2de030d50897cd4899731d7d843c7c2e63643e569b3edce39c73adb1f1f68dc04938ee86c4e0aa9)
(k 7 11 0x3ba749789a6c4752aab1fa56e1a4e956d3106275ea204ff90bec4b919272f54749bcb5f6f90ee1f71d49aa44b88d8690d13f2d11d4e9fa42bed0608521a361d53b0f06d86a6a106fd85b9c2164243df24f8811d552fb4d8f9031c75f211a812561a855589b13a11f4dc5dfa7aa544083b90896bf50a1dd3b0d11a4d90112a758eaa5a6b9)))
(br 105
(br 91
(k 7 11 0xa9aab0328a9d0a539c24a923e485f651602256131d1124089d16665aa8b324703a292145d1322f1f29d4a116b92041a4ca9d50440a3eab4abf44848cc7e1e47c9bc8490ca6264eca0c7ced30a3692d40ca4ab81bd444c35c5cbb3ed3a55c149f92b56c94a961e4fd2d24e2e4dd2b47e062944e9fa549ac9692d94a2c6d47cbb899552262ad3b1f0eebb0aea74ce470d)
(k 7 12 0x7bd6cb6a024ec41c7d0131c5c408a93786b1126f4694b0b084a062e2051722e1a9324655a161aeab24e73890c9ca745a961a4044066293548a539d66bb0a2a16993688b2d26d1ee53a024aa348186540883bdd2aab055194fea52edfa22d3a1cea73d552b9))
(k 6 10 0x1faab4b48b8fd2155620494d6d2651afc9690b2fa26919de24c48e1a7c9de6f82885a1a52c8c26a4c632cd7e214488fd40be439a36959268b21652bbd56bb)))))
(br 82
(br 96
(br 134
(br 93
(k 7 13 0x14c5c8a8a52572d3331b493454f228aa0be4a3bd5070f0936b9365390929dda44d357ab4c1064e5452310e93a168365892ccca3c6d36134590b6772054f0512f439263b86d1dc7c9ea879192747c8529cef24e16bf)
(br 73
(k 6 9 0x9ba9cbf19652da68183692b4785a2683236106cb93a6e40d0b69a7c9994b2fd0585a2681b5ca1a663fcf9a2a2a909331571fa08cb266771b6530f)
(br 83
(k 6 10 0x1448b1dc22d0a65a063b964819d665879859331c4f91e48b55a44878cb42da64db5c2895f1db0f3ca7c27dd6559411de3e22d237a95e4f42bc1c7726c9f42e0683)
(k 7 11 0x48c48c9155a3c55afcb78bf4854541b2c8aa166992325e4be2ad37a90f12ad326cd78f9fc4d88323c9b1f44f93703698a95588f27c6b936d30c622f054f832c150e3ba0c35cf6858714fa5cab65a74458f5699553ac9b2ad0655c5164e1dea2cb4f8ab1ea94a6c979514fb2e1ecf))))
(br 118
(k 7 13 0x11342c7ac3c6989b2fc87a172595aa4858bf47da63d49cc24418ff4f51b4dd3e2173940a670565c5c1de2614f055d90723e57c2d095585bd4727cea5dc1596ef216559a61fe85a3655c3c4f926d34d889a16d3658ef1570913b54c2d7f21020caeab4ad1e23c8ba7c2052f232ac368ca25d3d3ac1420e724fc85964ec4552987a753647d234548ac3caeca44a537698ff8793d55c854f03)
(br 130
(k 7 12 0xbf12acf2ec5d839c0cbb4d0492049a574818aa34818732c8ef40d221155151e7126e55a3e49ad2917c8a715d39d1454c6c2eddeab2e981047a4c9af94683be8a7319e24cbb4dc6c46d174f8cb1398ba4d0385a3e8f36cf47784d4f90a4cd1f10b4189f479371716e32e168fc0cda29c770ee45662a29c5021ec6d0f64787722e8fa0d965d995523d453a828a9349c9948189b8b8a7918778fcf5f29d)
(k 7 13 0x51908735d49422e4225df24843eaac8f2e46546e068bcf48197d879028ba82aea744a9de27c8f22c27c8b90df41e4ab3194520d164d9767a0e71667a15ca37d1ea819ce658cb49936792067cc3cbb3e853a0435c9b645f2654e8d3092389029d1de47da67f21e1353e9090f4a9165fa4d1b15))))
(br 101
(br 126
(br 93
(k 6 10 0x43c9f08385a3e8ab9c870e77f905919013fe268fcd47d95373c845160a5f9254ad29699ce515294c61ef91471de1e55d475f9a621725216a0a8f2b49d3511628454a0e8b23739af0d)
(br 87
(k 6 12 0x42c50c5c8b84fc5e2a5a50549cbf858d78fa027da24869058f91f4ac99c162e9d1037f9f6a726e2349f4d60acf)
(k 7 13 0x12f230954b9524f9167d89b20294c361ecf2164e46591881a6c9f9584b9cf3d4562e4a439e7a94a361a9d21a19495a4e898a8adc8d052ad37245da1259da4ee780850cdcab3ed2626f1340c9dc9c2bc8d4e454fb44d053365cc80d0dce82c5d9eb32163c96329e1d4db0b225f219487a168ba2552bf)))
(br 138
(br 78
(k 6 9 0x10334ce70af319165596634d0f22d740e29f8289f5d9015c81960b61599b42cce732871469555c8d327ce743cf30d)
(br 54
(k 6 9 0x46c8dc8d3721a4ee2e91b9cd31a61c59eaf1364dd261430b27624636937cafc5090f1ea97678ea5f9a6b910d859ea03ca1e1af99186bbe49f8784dc6e0a3e48d9ea80c35cebb)
(k 7 11 0x3bc8b1d4a32249513e828a1142b92fd053e85d93ea1868af46a14879ce46ca139c8d59889579555fa445d8ab59937236b33e67a0c68924c5caecfa2cc9197e8795c77966ab27c90ae51a2668ba427aabc28e46b92fdda29b694cc7a94e49cdc459772328ee72024bd770f22e24c49964bb77afe1a79)))
(br 118
(k 6 11 0x829330d244599a64b95695859cdc2ee16d32ad234524645e0a45cd342d23392364de5e436469ca3e5f857ce62e1568baccbf95c2440c4fa1684a1aaf22685aeda64dc35d12af5592e434a0c2d7f21)
(br 134
(br 78
(k 7 15 0x211a727283332670f28e949ce828a96992e488770823baa51a3e8adbac5dccc41a450f3289b2ec43d725d9dc82a46b327cf255d442ee83091761dce721e39c2b410ee1dca943c8238c15061c4d3052b94b891558b31768793e7104339cee4792e4faa48715673a44cb45)
(k 7 12 0x10b46d2653afcaf10b39caa45a36286467f9a6bb141b285864e73aee7a21e5997e751ea35e1e8290f7397ebb1ce8da6687b3ea22bc5057220d7e6992e7524c5f88342cee22c50e0b271271b73aee8aa91165f92627b23246ff679131ff0f08b7fb9cbf5dc84598772fd0f8092b6792748cbf39d7709))
(k 7 10 0x8d088cf4af53889a353d678ff43ce744d77211f6879472473d8da26a9069ace6294a74579763a8da45e7221f0b13d44c044688d59b3c1b6029329a46e7abb5485d93e85d148fc0c3c9064e59e33c41c2d3347d5f1743d3b05)))))
(br 103
(br 89
(br 115
(k 6 8 0xf236c8488a264ec144ee262028d4f483a76571520e1b62a80a2684c3426f17698792348aa441961abb91a02fd)
(k 7 12 0x1392363d4b9c247aa46a6a109d2868ba44797a87150a345588acac5761220e2a9150cdc95889c444866e8994595c25da20ca9c560e7e92b13e4ec4d072347ba0efd7ab4c3d64613f11898491423f26e33091509a61e53a9f2d28d8dc149e88d9c9132132f2352527a46e5f35829253d43d627352729dc85fafb))
(k 7 11 0x4ad06d344ceb1dc86a6c95bec47e468792124292c2c899da7e94386c3d36242fd7d880a04918f59088595a2c8fa227d9cea95589543441e1a90a2f1512987a2efd27490aa5a6b903c9de1a20d164f8877d9051233b8b739e2b0d508873ec90a1a55e1f2f42c445530528421e1e7d911699429f10b90a36958fd4bcd328b1b86b9d36bb))
(br 105
(br 93
(k 7 11 0x4d15694bd4e724c204a2c95364854e89a7c4d97e3b4559731144dea4f42fcfe0aa91ee35cf72426f9192b1fafb24b1b44d3e1fb2373accae87da760a1733d2762a093495ae5fc2d2343c5fcadfaf91ae5153347e1e426262ccd74ce462fc88a1c7e95242aa245a82d710657a9e16145a9a16830f98da3e9b2cdcf0d)
(br 95
(k 6 10 0x3f47a917499ee1d448abd3b859b43de2a8283cc55f24ac95bb50b2448929e1a810f245d12768a13f922b30858591f2170d4490f4dc88a7e8f1176ba1e95c35daa9)
(br 91
(k 7 11 0x129204952e445dfa2cd3b47c7ac4c6b9664a9432b8a9fc6ba1254a0a35c57c561a7d8f523eaf23e59a848b7ea24958958ca954192b45d0d2a5ae284f722e88cacab26e3995622d4795c0d66ed10f40d1f6b8ed1eb13445054547bc5ce759a743f889112509fdfa40c5590453224fb3c8733d450bf5053e4a592f89a670d489032968b3ed1147d3aa7)
(k 6 9 0x36952f710739dfa20e163d4972ac7e8f69b0f68bace2a7f11a0878aa2cb33c8830ce6baac8739dfaa703ccc5397e88bd747abe62a4ac9b47ce729c9712381b5e1a9d))))
(k 7 12 0x20e44aa454a1a1fa895594b1fb0d49c2c76a8c7a92b0ff1b8a952809fab32023f52327713518a95994221ea92821e646a755ae45984a5219ec2d1f46c7c841bd55323558f511191bdc9990d908a17ea2b0b5f888bb43b4f250c95bd51721286485daef274fd2623693147ca17ebe495894d4666546468dc361e454ff2267fcd4a99014ebe485bbc93c360abb)))))
(br 96
(br 118
(br 70
(br 89
(k 6 10 0x84c352d11d549d46594348e06839265f84596c548d9ef25032e73698b92e9ba0e4b4549d58e46d154f5252bd2305)
(k 7 15 0x812868192e4e465c34ff46d3647c144dafc48d9633d36b9033a3c836998e61aa481922434778b642a429290649a6c243032286586b2d8e41d164cc8391e41e3a4b24447996670c78aa0a86a3a92a428340843d1e5fa432511e85548ef0c2852bc8292d8aa430312b81a0a4952185b2d3eab))
(br 78
(k 7 12 0x50cb324c539665d99685843aed0327d0b87a0c0d30d2a5360c5964094e32882a7d1d1d46559a5c2dd663dd0b958b38b94e55c911370f818f524f054a48596e49d061ad30121c50a435ea04581b1ca920eef42d364ac249230324d6642448d7481474a08964893f0d42d96ab)
(br 66
(br 85
(k 7 11 0x26c4daa4a389b6384b77a447b9213bd4ebb1de869fe30e0e81916516172b21248e0e7b92185c7448616486061228f14392a5a9b8d937505032132d95a7c2a723475294b5252a72b4788741c4ce36c725c41e06ef4d8c73bc1ac0c9f2054f0f)
(k 7 10 0x1472ed052444398e4090b21e5da4c8147892aed7e61aa43d82a5a6bb40c914393b24445a1a63c3d26a709b5d94e418cb0a7a88a721a412d98e7922e89996838287725a4953625a8f8990d44d96bb0b687a06a76992e9f))
(k 7 12 0x7ac3c3bc9cbd61e2dda6a723e424bf9a8d330deaa912185a1e5489ba43033fd094766a0c781a440b4f2a9204ff7a8488cbbe9944e4b243d16798a88f21eff22a87c0cef96aac9a87ab0ccb24d12224b33bcc7093699724bc0d4e40c5994ed343c599214b8a769a24b94f8a59378da5c4992e515a6a713eb92fd5275))))
(br 122
(br 78
(br 85
(k 6 8 0x9ba9c6c65cac248cb5487123296935030313382a3a43e8253c34bb2465fc214d9050e31947d1d1f54ef9)
(k 7 11 0x27cb309540d6e2ed3e59bec4160626c44c1576126bb599bc5461e2de067d93d33d1633d964992d48c9f59a5c20a879791d21ab96596613f471972f81887b3c937da4612387c348790f43926f95da0c369135b875226b727d520de89adc87a2a9f9591f4552d819262ed1b27b0514e87a671d2661c48329d77190b33295196c55f227c5cb3c932064be26b72826790f5bc8e1ad3))
(br 74
(k 7 11 0x10d07273a4c2e8af86a3a26d4e20705206d346ca6bece749c7c3e91944cffa6883bece748cb726f195063af72fa6597d47493698c39186173887d34878fa86986331529a8ea3239d864650521a27d730f65a464750d48486a9c9f699195b4a6cad211f290c75f6cf)
(br 66
(k 7 12 0x1ec2ea1c814746590e4150320d174752661abc07abb43896a255128e0363f0d49aa432d5e41447c3cff15969c4cf711b43e8e7fbece75da7c8284d8b986b3c478e726aeea24ad074351f40d127b863cec96c8c4de62b0c762aab2328a9152a49f31c44c4d238e89321ed326a97c0cbb2c297a831311655c8e1aa7)
(k 6 9 0x10f19686aac40e323c98ea71265d845adc930a249c34c75391d1030d2a7034f48f9515362a9ebe53555a444d9561569b7b8875387510eff23d76a9))))
(br 78
(br 130
(br 74
(k 5 10 0x39c4da5c33885a3f0f4e50e0c29b0ea4d9bd26a9266245f64b9ce29d133eda6b727c24e4eb3)
(br 50
(k 6 9 0x6f13644ccb86a1c4693e1068d27d1e4daa441886b1c87aa536ab25a738819cef98aacc0fd36599ceb7)
(br 38
(k 6 8 0x16e53a044f9665391c24d1e1a44fc55666f0c620440a7d4e2ed668318e8d0836393e4cc81a3a812670d1338ea3e91be54e23a83c5566ab)
(k 7 10 0x10f14e97234b32ec75a1eab0ee1c9334748ba06154835d22841c0c89a2e59915819c5020ee419848519e40e668954d5413e49854e227cb33691d11a8315640d06415491f1569b2cdf33d1ae22552558895d8ab3ac42a06895396621e5d904ab65855c0c8cb2c449564f8542acba46a142a4825da4d070d))))
(br 138
(k 7 11 0x1a7070e75b92654d57032522ce0e2dce727a54d024daacd3818f46589f2de1e4ed03698c2c3465e457d5592b2553d73994598a3c360e47ccb779295343aa1a491a77f10b18cf60620cd3122ab2cc1f54e59b9c1c883488ea937cc642de063bc73b1d666588dbe454d8f03559766985b976f9204ab32e1f2d25a37a4640c8190363a6d564652b48c49a447f1df2d0e724e067ca2e46d0391b1d668d)
(k 7 10 0x3fc87d048e92643d971908791a167f96e3fc122b394c0c599564393e7fb2eaa651f229d02498874b8931750632caaa3294a9c858892ea0c8394747d4f1d5584595dbaaaab9106ab27d1a852669199e33cb727d2e42c9340da695)))
(br 130
(br 70
(k 7 12 0x9512a811020de9541a060ca834f9868919e46c8f858a9a051b4de2e26c8323e062869ec2e1a933fc30865254836586115e9ec2c9eb3d1e5f8968cb1b23e81434859268f3fd12a91063e49f4d88e906bf3f8710e239d1e4dbe50d2fc4db1d2612c81a7c832168fc3512ab137969962047c98f1b49912b3)
(k 7 12 0x35ccf0c243e3e2a6161f253a047324eb32a4ff23e67b1cbb4d1261855e5994527c53a4ce611b8abe51742d02136cf47c5ba0f1563c745b94e10720ea31f499331264fabca98591d29c3ca7c49abd9f0d))
(k 6 9 0x47c65a06971f24752e1f247dd6af2cd0341c6467926858cf29df235d1581b4c0ee9b6789b5488fa4d6e26c699d63fd967925d4f0f)))))
(br 84
(br 118
(br 97
(br 74
(k 7 11 0x15c6d1d45187b5c8b31af1147cf54b906494ba90a84c354323106ae9232031b47d8f051429b9ae8f88395b4cae9fa42d092670126e40d8f2b41cb20a26b0ae359ec9b488792226b6b90717c6f18506ab)
(br 66
(k 6 11 0x48c55a246790782a6c4268a4451396a4a3bd2b40c95c1d562567735d232130726e3649c558ee4f90f3f122438ef2333c91a6e41c1e1aa125642e7e42c44906ab4364623b231572b4de0ebf)
(k 7 12 0x1212572d4e42065a9c9fa8da425461a63c944061a1fc80afca15598f0520644d1f2848a42c9bc7d1113f44dee80cb64a2a2d728495cb4bf41dea1de83aad1b23ec7829f43d56644c40e367acb52e47cf528a47e1a9b6987ac6c12f1b63a6e0a272f55c840c7d7e21c9726a8089bd1535849ea92a041337ac4e5a83ae49184349f1a40c93cfc14dea8fc6e8a5144bc8d1f84c354275)))
(br 105
(k 7 13 0x4244de031b4148693a8dc4c898876b92b42c43c8c7b06d89b3d1e21d361454e41889b3d66bb1663d4515124b903599d4ada5655a561a0ea9535cb329c36d143bc3d3ab70d6414198f6994090d4391e21c1d68a8110a4fd1b0d8596ebf)
(br 103
(k 6 11 0x50cb487a8c4460e2550711121536c78daacaf21250c5a65a87a4b1326d4213f3bc4e0a55aec2255607b8da264d85dc4d2b969d495508a11fe4ae4725254af22e17c918dc151ab3)
(k 7 12 0xf741d090eab310a91c2c5087524b235992526b072cd56b9090c3cad9252faaca191966bb0da4b50f9590111b050634487accc934a899d6c7ac1d36444953d566ab2ee362563bcb51125b1b0f650d32bb0853e966243114a896a1506ab9192d26c97a3e47e574d26e5565ab341c51c829ed672311a4d4854d89bc8430c7d2b13ba0c1c2fa57234aaae06c7))))
(br 122
(br 93
(br 78
(k 6 10 0xe72561b51d9f93f989452b30d9192b16efb48df259b4c27691be51d879fad71058da228e95b126558931ec9f334ae1e47626c7)
(k 7 13 0x484a2be48d88d93345868c7106ff28435dfe5ce365a7520a23c49bfcab969fa0eb454b61a48c65cc63a8928a4ac8dcd5f208b0f1fe3d20b0d44e5b511a69e8cb1568d9fe5f988e7131659a682a1a9f4748da22c306fadaad1244c8fb0cbf32cff3d896b2c11443bfcb7a9b5c6bb0c20dae5faae467d))
(br 123
(k 6 10 0x1232565592d13b134456e4457ed31134587b0f6659b90327b23444a59134dc757227a9bc853927ce713589cb63613388a472140d56c3)
(k 7 10 0x1068d20e8e8accb60624e26c707b4b8799888349a46cb1724e9ae21a1d5fe8d1f59639c73ae444d26c799a9c3e95186a5a40e7e9087509746a757224c97842be48d49c0c7c9314b54739e36ab639391a6d71371b1ce25469b5ea21d68a9194726c45cbe41b5e5a896197f1f)))
(br 126
(br 78
(k 7 10 0x2cc41942bb1d64d9235992720af95db3c20e5626ceb48ce767859a1f2f45ce78090f1f3033ac20d7620d572322681957058fb1c175565089311f63aac91a350a12c73a2e9333c9f3a94127aff18e8ba4ccf05d4b9d64999f4719e12d572332846a06af156c72ee0acb)
(br 74
(k 6 9 0x3295620eab05d80a6d724052359b3c55835d568957966cb1ee47e1a5c92b256e780926c31ce898c69313ac14eb39c44c8e3e4bc92aac81b9e02c7)
(br 66
(k 7 14 0x10b087be556bb1357da2675a462268f26a9b5db3c4049b679354352b48c4fbed05284835d89f2ac55b3d5ecb15622485a3596bf0659353cd8d2d49a463fd761e487c4d9e262cb2630344d3f156eb80b1c7ba167597e47d2b3ac39d767b99f792691f2350521aa142cf72fceac3)
(k 7 11 0x12f0d216c323ec73fc22c5f95cc78691722ecb0bf618ab65c2c8e98e5796140572cf32d5424d1742c85c8cff659092465f0b380ae4af678eb1732306791aac8161923089acc7d8f251064f5662ad7e6191f1858f05))))
(br 134
(br 78
(br 99
(k 7 12 0xa38e7aed54aec44a19659592675a065943bc148b9ff5199a47411f23fc2ec755624cab12ecb40e1e4ad0373850c9d334bd1f39ccb40e0a47c41aacb321e1d54282aee4745202132650be259761dc892acaa5da28ab0891cd948d40d0a23691aec1dd2e91b2c4399e9b4ad033a8932cccb2463baec5d99e33e2665a6e0b2d)
(k 7 12 0x10a91aec5790f438a73a84297429e8a4cd6587be48fa27055d8556aea2c04bb1af0f28a82c7d6ed321e4add610f7cd152d44d7207f50a5a739d5661b5330ef0f194eb3fd2311f05223135db3c99a12678aebad0a2349327ccf26c973a8ab4a92319ea120d0b27c95b9cd3266aba294303b9557610ca39955f732025049f0b87725e41acc4caec868fa468ecf40ee935da6e0acb))
(br 74
(br 103
(k 6 9 0x2a2a139d2320e2cce748cb73acacaa8f9484eb1d23a8d8c73ad1ba891b18695cdcd339e8b011554d89b6391f5b9970f)
(k 7 12 0xeb1eccb12640cab283230f6eb6399634ce70c746a0aa292b35e828961c7c5789707781a3f230ea699255590646a247f24c13907aaa3b0561c2c2166b23a7ca2eb76992f0f68d9670526a81b9c8191d8daad8e47c445126049ad455557543371457594f999365be370521689a3e81b4cada4e95b9d8701))
(k 6 9 0x94a718667a245a64e2fccb99c043a83bc04af65885956cb5f91f27b5522e93c058651c7fa9ccf63d4419646d66c38097e8798f2d)))
(br 78
(k 7 12 0xfb112a72cc7d8fb2028f29e7e59aec8f9f65385f0eb3729d135990f47c9390f3f5d93ecf2721767b2ac9f778cf296b38b9ce87b2cb397667a468f875c0491c7c65889aecaa23e3e65b9903079999ce899339193ecb236b3a794f1573319688a2f310ee43c97439534990173c4c8790320d1d558a8c4d9f1f4d8a14ed1147e0ec7)
(k 7 11 0x8e956444af39c7559b3c57b2c2c91d20d124d60226e67c7447e9b0132b0c678cf8e8faae94f3ac93a9a8ec4c49c6d0780b1ca9a269186d596363fd019689b9fe55a24a722e45d1b8094eb36591712b0127e8393f32c6c7799e80aad8611d8d8f920e3e891962a33f8d9570129d7e2a34f1f28394f1f075a78753ba0ecf2fd8e8d))))))
(br 78
(br 134
(br 105
(k 6 10 0x87a0c3baec41ea22ce5a889d47e951948a89d67aa6a824ae8a28a43dea5d206919f28b9d65a872825565a5d480cb4ea45d232466f8a873cad0f7aa3444eb61ac4a9be564b516a5a3ab7)
(br 103
(k 6 10 0x41c7cbac4b88d599d654d772313d7e923a2a36e72520f5a2cad1347c795d8f53fd970f1ce0a8be4ab4510631d7659996f52e8cb247152150f26d1a046c8eb2f51335d8a175be4eb2d)
(k 7 10 0x4b4a32ec4056e40ceb0b34188d21ceaa19688d0970328c7faee1e4548ac0c50656eb28cbb919510b29d652b31febb46dcec71fe4b53e20c3bc8dce3d4429ea871ea9f4b8755082a96643d2396d5425d233b9168524687bd49691f31e464fc551acb)))
(br 138
(k 7 12 0x3ac3aceacf0fe3dadca313640513639ae6588327cb7818cf1ef990db5d2d23a9765bbe5432d18e6b8653d52e22e59b3cd7106c73bc95c0cda51c46b5df323176818f9106eb25513678859b4952229f6588b16e1ecb781a6c7c942bb25e2353ecb63c3c819455988a4ec44e7e41e2e80acc8089bc2c0cda45c8ba1c458f6b74a8b7075509eb3d28f3719e20d5e5b96651d174dcadf2d3)
(k 7 12 0x1230cb4b9b49512a81c3c95887ad3551e6629c84ca3a858394f994da10f2912d2d31d32943457ca2e21c9ca3a1dc22a1cc26509b879a69190329a5351dbee14d27905d43a852afd1da27d9e888b30cf8eb1cd340d171da4e656226cf8ba0643c99a531340d8f2d444da09f8ece52a11b5112e40e2e0d395aec9598f3347e1e91cb469c75f2f5)))
(br 126
(br 66
(br 103
(k 6 9 0x1013eccb05b22da67da9c41841c1e4242d1d7caacbb10621b0b8091f45d139690744c8991a40c5da632c99c344cc86459a6f9062c7879f69b)
(k 7 12 0x3e4b2c75014acbf156418f922b176994b4b5ae28421e162362e9ab4c81a56ab226c7809ac3d91510b2ea1c45d8643a8c7a26a99205422fd1a0ce0f5a665a05567f26e1dc86b9c8a9f287474404f947502ab6988d63a9c5f90f11650c8ceb86898b9c91a5a6d1eceb638c312b69a6434dae47aac435864c8d38aa85f2bb))
(br 74
(br 103
(k 6 11 0x405232d226b9c76a028d08390ad29ab4c4048bce50f4689babce743eaa551f647d2e738459ce9b47da6559847d87a9ce6141857b4d232acfb8e8c754517879da2053e276d342d133ee0279)
(k 7 11 0x958ab9da3ed339c50855c7c91bd5a67d9ac30a2e3d5866b8cb34e1632c41846a858f2313f0f16e4c91a2dd42d38a9fc4bce726e7f639ae4ace723e256e79a92b8596e35d1f4dd2b8b9ac3da3a9d9428591a7f69c0465841b2ca12ae4687936ed))
(k 7 11 0xa3022d2f134965a9f12ec713e4e52d1154bb2cc79ac0c7c9012a9da2ac808a1459ac5785790d361b53ecf0924349c9b5421b4c74f9fc4595e738cf48da6a7928c329c0cf212688345e5263b3dea31c5095667cdc85a0665c3cc313640cb3258909547940b4c18d5620d665f8a16399e2c91f40cc753c8e2a8d)))
(br 118
(k 7 12 0x3fc80cd425d0348dea8d19e285464d9d428d7e40c9747ccb31cbf3e899cdc63c3d2a5787f1970d247351424f9d42ad165793e87a3450855a5e6e87a54f203d4ba844acc325dee27c46a5e065fcb44a92e30d421d4d751977231ae81c3cdb15)
(br 122
(br 66
(k 7 13 0x4fc4d8e761932f93dc8ba1a3e51744c811330dc689ab1c3ba6b0d136f9a8b3c8e887be5765384d6864b64a9fa669b29cae91a89bed2325245a4696a1eab67c841145591728ca73a8f494a861a31c81081509f27596891a2c46e5a55be455a54c78e8f919e8b14ec70f287a051b15)
(k 7 11 0x34cc88755750d544f2cf21a8e8cf32cc79b84b956cf8784ae9a6d0ce66e9b1d4e5a7151a62b29f3f895a46699bc8143c9f6782cd86f715e7da4669b3e4226c45b0c8e86da18cecf29c9f2262470d43d1367cb48791d246cf4b95e5f94e26c86944bf69c54f28d))
(k 6 11 0x43c42c1c4b9ce69c2c46e028791755c69996f91a6af123508f2579564d46f698be560dc792028bb4d361a73542e0f15))))))))))))
(br 118
(br 96
(br 85
(br 64
(br 70
(br 142
(k 6 11 0x4fc49d0d2b25a2cdce9d95f372db1f2ca24c6a27e5f1c4b932c8a20c499f4ab350fe5063e435964da942682949aad9b90f19ce2852367ca1613485a249b9ca1f25)
(k 7 11 0x4da4ccb214af0fe2b4fa2a86b32d2221e672449f6691b24b0b41c94a73150ff0f5cd3c829178f8b94dc9138ccb158b9295058390757cec3390f4dce34790f4d92509b031229339cafb2c560cecb26d5e4a51b48d2d83bfc4289f388a0a15de5c9370ca5b24c5627d5e216932bd0709))
(br 92
(k 7 13 0x133122435095155241d034266a77cdca1a168b84d8f89accca98183caa5357a9df2313784a2e4248ec5cff7a89acce0657937550f93f8a55490940d1741d699a89ac74b4c9616e715e4b885d146e3d465294bb11d4f9d4b621a5b1f2e70eacb20e86bd4ff410b62ab39257417a9ce8582dc950b4a60677c3c27c4fd0cca25cfa1fc3fa3c2daa4eb2d)
(br 103
(k 6 9 0x26ead1ce539c4498854788f186ad318e3350cd47aa4869372bea715b4caf23620e5a4a4429271b878a7699869b)
(br 48
(k 6 10 0x10543a74cd07f59899abc61cd48eb4cef47a144e8cbb48ca7d09339826a3d86ad01eb1d0f4e8453bd5a5799a32892a1e5911e9f2b50a9b)
(br 169
(br 77
(k 5 8 0xf440e0e43ccb4b84347d8e9d0bf1b98e930e241cc64b9033990a3ca9c65)
(k 7 13 0x2143dda64b15a779964193a45535194fa1f4539a67792d23092062455a13b049d51e0be489d433a74ef6591d20640c6b0b106ef53a947b90365a0e47a4a43c29c244585f65c2c9aa170704b3441a0e11e8512604a466a134b0afc8909a8f5491f0cecb1ce8f23624e1ea769bd410b3534c83bbca93a88f12ea944976c30fa5f94a5d996af))
(br 26
(br 180
(k 6 9 0x83a5aff2bc9ca6a7d17e6593641a944293392cc4778ef87a468b99685c242cd0b398fa34d4a5791249492a15371d)
(k 7 12 0x272e71357abe52d5149aa2f092bc8da6648d2d83a1a8fb0c43ca296c748e818c1e722ce1210b1dc690923a96886ae22e8341c4da0f1b11718c2496a3684c758e57c69d5454cdd050f58698e3d4ff8ed047fa0683cb6664152d5947cd54851662961a849de8ed061e48c4da6b1b4ac504e78da3e91c24ab9ea1fd9657c348ea369d9264d6662a647071a629c9b7ca5677c3c29e3651e6691c168b7f))
(br 180
(k 6 10 0x27692a4677c0ca19254d94e77c6c84a770f0f99d82b9890677c5c99a3687c742b4859a90377a0b07)
(k 7 14 0x851237aa628eab47a9221354a09f7d428aa4d4ef568fa511ce214e24cda64d8c3779949ca1e7a94384a622760e8ecb44290734d032a5cf0513386a1250c4960683d7dce46c41c0d1741e4650d231ce8ba1a4da0f1b1234898f034ceaa474f513a3d4624295f09145919c68da6707a08ef24299c0c84a3b1710b07968a72bf214355731d174ad072530323ea1b9cef878a1c0d1b2373348e0b7f))))))))
(br 84
(br 58
(k 7 10 0x12d3fc2dbd44b8f52a848e0673a5d861448d24cbeb310e2748d66a0a25b0f40d057aafc71844d141850677a1e121fc3f97c3ca1dea20e3723e7796c4068a7a88784c8586a1061a3a8b2d8b32949f7aa3e7387f11f474be5b1351a17caaa6a390b68791741d1f43e5a92a1c48e8a87a0d42b9)
(br 82
(k 7 10 0x9a6708f99d06550229bc2ca4a8299d1e505254142c98d368502d9ce8197d72494670b67f4d9e404943e4a4dd178ea43691e85b3e4f27d1a785a76918938e8f91f29b2a243c9384946aa43c49a428e944f223c87a73598290940c8790610ee34ac968f0964993d81a6c7386781ae68271)
(br 66
(k 7 11 0x5146a9b1f27d23628a398093e41abc77867959767196649441ca34541b0c4dcb610f3b38ca13f92b2ee420c69b2468787a03090a15d93e013254b537878c31ac41a6ca11c8bb23d0f26ca2f51f223d5e61825c943894483405371d)
(k 7 11 0x9a8b61147938954a0909828284c245929ea9d24a5d5ea8088ecd45ca3a213c92523e92c044dc3cbb508a2be44e4e243e6ef511f7cc965a5152d2e9f42fcaf419722565f0ceb923a90c048a20c339f44d1727909cabcfa4ac9f43d9a19d0f5c85cc7e3a4517e40d06879265592841b0c99abe0a8d))))
(br 124
(br 70
(br 142
(k 6 10 0xe323c9b13b8da4c1c5663351e4d9068520eaf09159a8699906e724a4ac2fe87173fd233191b48d1759838c6d234fb2c3e8bf1f)
(k 7 12 0x1fd0f1ee81a0e9198c9aa568d92d91a7c257171231b43d233192343c96c5d0141d668584129e652153ecd0fe4582da2d7241d4a579333dc9ba0283a1e5717e5cb9c4de428aa5a26f513bf4f1731cec4ad1b9c865c343a9961d431cc64d2ad56522ce420b55cd565a42c65838d560f1b4348da0f2b405219a896da435ce49b5064aff))
(br 82
(k 7 12 0x53a14cb20caf1424850f1c88330ce33f8c36992121e90a85de5ba2c81a1e83a3646d2377895bdd373bd0f23626ea691c1cde46ca1c1cef40ccb14e9baf87ac0d6e1f44994b4d8d5fe3d471d0c2d5269b2dc37b4cd5bbe2e63)
(br 58
(k 7 13 0x852ed2332cc30f5598ff6594f1b10a1ad22459294551d18663cb7122d44e5fe7aab4c318e4b4f55994f1b47cff4309cc8e0e8aa3e4ac59c1e36998652e4855048da0e59a851f3894f26e5cc549bc6c9592d8ebfd01137489727392696c1cc7351666589d236a723d551959a2430311f0f7a91561b4c7f972196c333450ae5074fc2c48a0e50a3e24420a850747d72ef)
(br 66
(br 40
(k 6 10 0x42c9b1213e93d488bb20f2ba2b0c0d48599c592ee8a61d22ff10143d664b536cd0cb3189b569331667f9587f34e1e5dbd4166d338886a0f699a92d4d8ab1d)
(k 7 12 0x29c5d8b3338fe43cac155ea66c3c25a50bfe8a1e59b010b21356a911357a9dead1164d47126e5a48c747f91b57d0f4cc06a5741d3e41d0b418b2c30b2afa286329d0f23687a6cb36684fc0cff29c9b4349ba5b070fe4d95b1747c438714dc3dea39))
(k 7 15 0x1690499ccb21bcfeb508f3f994599960cb353d49b568f50e66516613cfe77ae56a5104b26dea47439cc6f5288659de809229b23ca720d6a669e48a9c4a1116514ca20650bfc9290622ce2f51ca744d9de26c2b8aa15cca4da44c622b3515af54b51615eb92744dea24943be6a51b485b1fcca9118624c57259e52d15a538c377a848a7d)))))
(br 99
(br 70
(k 6 11 0x20c8d89f83971137352b23e9374f81b0c48a562264a1c487c952d475362ea8ecd5214349f5059683bfc5f883acc9b3885696dde39d0709)
(k 7 14 0x32c30bfc4f9ea4e8fa488659f47327c65a1c913fd0c22c733189f14e7342841a3a853e84b1058da06a716925b2ca99cead195225acd44e89195adc3e912568cb4ebbc12d221de8fa455ac32361860612cad11b2448a4f87f619e41a986891ed6a32d531ec86c753a0f68ec3d2d3e899bfd0541c01d07a8a4a80a3b1b20aa0c0c8394181a0b3b2064cdea8ec3d0a9b))
(br 89
(br 70
(k 7 11 0x41c829043ac24cd12d2dc750112e194fe9108f17cea1c41d489061728f082839ac7f97c95996833f8244a52d8ba2a2463a45539414af8af25256aac24488fe499971db883996c5cad491186668a1195227f9a9145c9392870348dfe2152307f50cd612109aba149343e3b0d20640d9a1d63a26c45ed69f9cf35849652d535495ff21)
(br 58
(k 7 12 0x18c7ab4cb70858499a215861fdea34dce8e9260d51d12b3f8c341d1d25dfc84909489ce2ddea50927531ea50ae48b71050c24e64f51d4887f3bd860be41dace77ac84478fe499051cd0a484e7508411dead5a91d23acb24cafc0c4f8fea13d4187074ac965cb9d2335)
(k 7 11 0x4d1166509b1014d9156a890fe09715242f52e8c339c451455a236c33fc30cae3dc0c4d8a2f524c08a719a9a6e75aa44459124d87aa3a4b1152232c0e4caf53f8f69d05929e5b698453f87f20c49a5b1d9a89d0b6334b238a7ce60e2890e2a724c6b0ba7f3bd220b530cd437bbc7b9fd864544062e87904809ee87c74114e2779864fc1d3685)))
(br 79
(br 70
(k 7 12 0x12524b1d504b9454b521242482a1b394563624509506560ca43d37719289b22ecb8e9094765a450ea0c6477787135871172b54783c984969ad3610aa11e449092710d6911959641cd4429350e34f475962253721)
(br 58
(k 7 11 0xd32b32b4b47f2866589123c352e60623ca120eb995892a46c377887334c33d4b910aef28a2d8fecb2cdc44150a7399610ea73bcb614ea13d4cb3f89211ec32e56a21283a84cb48cd4619092a7030e6f53354e425df21)
(br 66
(k 7 12 0x32c8591c659fc631ee5046e29cf29b1de1a6a11c5965687112ca0984cf4792126a81bd4ff0f31d5381b9848e9e47333c7f4d91454e2a9286528a8799b25454b52c95f137173bd0b506ba54450d149e923a2dc47ad061a4551b079208c326ebe5b14e30d064d9fcaf21a10466b59a83cb0c8310b659dea119a7aa9c41a1e85a6e4239)
(k 6 10 0x1ea329744d895c955d484caa110e3f8c34489889b7a974f2ad1364c60673895a6ca748dea578419755a206a70e73d54e3f91522b5031539ea2243fa1d969d))))
(br 69
(br 144
(k 6 11 0x21c15c96a112b50a0c569fe2b50e6195ee321e8b96e738cd2be163aafc4fe7a77a369b93b4761e738a50e643e773d8189bc0d1b7a9fea7)
(br 134
(k 6 9 0x1354dc85843c3d0b5722a87937237352832b45612a1236af1c62452384c0c83a2e48d1d123352890f47682f5)
(k 7 12 0x1230b22bead4aee3570a78aa46859c69112d494b30f1c61225f0cf432dea67392b4c48312641c74af2e6162fc4887f5f9c77146c5c92a0282a1e40e128a90f1865ca13032bcb245d0b416baef11a42477a1cc35695f958bf8e820f033bd5a96d5c5d95b45474922845095a419ea5cc5cfe2348311e41d4e41c0c568a78191b57bbd2335)))
(k 7 12 0x5ccb47b8738bb2c538a551d234866257cabc552b4849b84c0c60cf78da2e4261e24452a36433b1ee95a0ec30b50fa9181a0e41a2eaf1039098b41c7b42d412368aa4285a966214a3a8c44496c528ea48b2d2d09143ea60830585883a6c87a0a16122448ac0d0b43d1b41d4148d721235342d41578859eecb2bc9ba5691a424dc0c26e574790e4dc7d8659))))))))
(br 79
(br 130
(br 137
(k 7 12 0xb48db311772d1032026dc2aba692c2a29314b53a8dd649389bc26624fe2aa2a377111e4e9fe9b835b2c9b2d31b81d04b89161668d314a2ab4b50a1108d2569963608469237454c491235fe504c30d34286956d14b526c5d8bb7a9ce81a451f350a14944da6a21b8869c9c80cd5253486d14b032871b3d6830d06d2b66a5c54db0873c6c73c9d2fa089b55d1598854b4c971ce83a28d3968ab8a781d061e81)
(br 141
(k 7 11 0x25ac72ef4328e3feb64ba026195eb3206a189b0e781d0dfe9381db4c24da75b7aa9c918adacd864255e93cdc489357f95e4d9ea434af26ef54b5870706d7f82d976697a936469376198a514469b55e4e426e2e3d61b692863bd154acb)
(k 7 10 0x434419737f8529b431d5e2f431fe56da60d2bdc1c96bbd8610a7aa9d764c45dbfc7fa4f1722f0d65c8c8787fa9d374c525a5852c8c7fc5caf65c0c426468ba4a45c1b606a526cc351662153452730d0a586b2e4f0b)))
(br 105
(br 139
(k 6 10 0x5cd4b23a528a16695384cad030efa5935436571342c259612373d4ad3752b2c8d8ef8699681a269b)
(br 103
(k 5 7 0x14b2375b1011f28f8dcdc9b186435014790d46d372b048cd5ce5165a4bc5dcd5eb13)
(br 67
(k 6 9 0x32c4ec0c8490fa2cad27083a29279589d4ad970b25626a42c9c3d45232a068a4c52d4ec4c1022ba14a554c3428f2b479de39c2dbd5135392b4d901136bb295971b)
(br 58
(k 7 11 0x27b090ca43d2340d0bb889127a23d1b48c245391ecd1bd3c23e56425de658a132e1632d0142cf58dc9c4762a46e124192b46e0620c55eb6a7859cc9590977a0685b0c928acc5541959de84941818811a65a4dc73c6e4215a691674dd1ec32da5164e46a466b13)
(k 7 12 0x1092162968344d2b5295b0d0a75299a3ba0452a743d9de4190365a5680a166521a9b1963be46246cb81a1e29490c0c59bdd0d43e5624ec5d1ce730c4de4e3d54e61d7e360770d2748f46ccb08b4e8918da9e2663)))))
(br 115
(k 7 11 0x9ea9c5388dd050b3aa2e31450626a723d17030ff0eab93160e0e65b053a1a0e7518d4ebb2260bb22a444e91ab92bee23fcbb1cc7a9724748edc5ff2b52c24535358ff26ab92d877133a93716325cae2eb32c6938a7a4f099192b23a8d89a88a9131dc453e46877f8a29fc409ff212be314a1538812357335898529c48d314848cf5cc9e2e14248cd426a5b899068713d52c5e16cb)
(br 90
(k 7 12 0xa71ea46e27031221a4a7a84af40c8d5c8119fdea4ac8d9d496c5dfe25ab90ea912bca6bd4a5c5e26b30ef9190d44e964dd1322b031153ac1d0d9589698c438ea7741ca10c68f8d8b8a848f20c2b64286d043ad2e16c30a79087b98e56282878590b20696926638da0e46c959ff2d52d0d21a90c3e264b4f54c496c4e2e9b)
(br 135
(k 6 10 0x56c21e5ecf29e269b14e8393647926779430f553c8c9310da0a5b133caec8988bb144bc4bbfcb67f958ff44cf58d8a75357645c2e62ea14dacc898ff28313459664e4a0a168bc953696a5703)
(br 145
(k 7 14 0xcf22c7b94f0fe8bcacb625b178d8d6b30ea89840994c55c877dbd1752b2c3b907968439acc78192b22f031833a92b8bcb56650c4b69f034350b44cab95743bfc5cdff1765a3465a1641ca88b38d951516172507f83a072d1039a9717cc545b4d21ce8254c2484a263fcef6191b5dc84ea15a16d7247a36c30f98aa4284a1a9ea5681a5acb4388dc1cf519634c259e1fe5b12cf540c235fe93b2e2ea1)
(k 7 11 0x5cc0c35a06242ff44c89c5e561fc8ec84468af299df5f8dacc579218187f202c51d626cb039c86128aa0e2e62e0e4bb1525a66a5dae42eee6a5bfe264848526a659de32c38b0ebe7525e11e0ecf20f178d94b1133fceb2b15f1b29a678244d67533e561dc389d636c30652e47314d35a36c324ceb032568d90945606869fe11aff44e2e90b2e6ea1)))))))
(br 97
(br 130
(br 99
(k 5 6 0x20e0ff1b59a5c83a3680a6c236361ad22548ef40d36ad)
(k 7 11 0x4b62683a3648cd4368973a89b11ab347d2226c5c51a699371347d5b030851d4ad5094a5d83a976a111a9b1169ba52ad328afccccb2eca2c2c56c8d1eef14156856ce4bb495017faa4898a19388d2d446a84a51fd1f488912844d9428d0fe32d1f3ba94a92ce0224ea11de4da957654454a1c91a268f899cde36770a956e368fc1c858ef579758fc9d5b0d))
(br 90
(br 89
(k 6 9 0x26c8984da147f27290a36be512023e49bc0636899ee63246869014352b89a3623438936912b607291034793548446c6d074b883a3735509de75)
(k 7 13 0x126a51a6a126c47c24ebb131b6522b52b90a5a2e51f4dc97c6e021555291a831426595e4da444990e41972ad25e93a568fa3643c061a772521e5365c885a3c9b20d424348d9fc95adcd341ccb1964b65243a6cee2e42e40bcde368f32c35a6c8331be4658a59dd425c881a46cb22b2b29b0b4790d455214dbbc47c8db9d03478e304b8d8f68f4b894cac77c7d15253073fcafa8296c6d36c7))
(br 80
(br 54
(k 7 12 0x86bbd0b2dc7a9234854a42481a9486bd48517680c841c60295c946faf944228e24d9a65b8b9244832151a484d326c91c0d4b291fe4048b34e1a7c89354b3c46937122809dd662a503498b72e489accef3e50142d061ceb93e496a0284bbd1e75)
(br 84
(k 6 10 0x1f47f822cfacf1c6871e66a450faf517638d9e19d0e850e79aa4a44c2ed1f849f3451b881c7c92a1280c4ca3c6cef2d8b312695bfc8991f41a6e80b8e4275)
(br 89
(k 5 6 0x244cacd0af486528d083246528510a51d1b0993525cb7488833bcb746cb675)
(k 7 11 0xef0cead20c8989ac1d0942dde21c349375699f4586924288868fc519b865439ce67a444566e4a4ce145ce6792e1dead2b9ea43c849591347e1283a464cd0114a2148b5d15a2b50e2e4eb358194525a95c7c48976809371b7c871c24ff26f03236718ea7f8e701908ad1254895e5d9149b9375691a6531a0945b9ba940e6e2236565da161a77))))
(br 115
(k 6 10 0xf924e8ea2a1460690a9446d1e46c83cac21c8b9ac4e0623c31c6c49e6f1541df2ad2dc7b92b3192b5b94b0ad9ac4cadcaccb1ad1ab32121463a10e754681da4cbb102a2a2d5a4243dc4d2322d66a9)
(k 7 10 0x22419d29428ca2eb2106b353aacc096b33aaa40e2859a8815287aa947a82abd503599d5524744b66a751223be3e2e606ad07f9499ea50b311d3bae4ea4d48b5690741aa51b230cf869de19e0649843a3a8112e2edeea54d89b22c3b9ee498f78fc3452e3eef126478933bc0d5ad3)))))
(br 73
(br 129
(br 135
(k 6 11 0x1164bc9643bd422d4e59c4c89af6ff1791fe63a1b6797a3ea787754cff4bd17a5a6ca18bf29d9b0b1662cc9ba7a0e4b521a193741c8aa42a71362aade273b)
(br 128
(k 6 10 0x1351d66ea1136a59511c7219da168698ebf1318ba969b90938c9b9db4ca592989a1692b9c7396e2bcb326cbf9d85297e94a6e6263a16b5)
(br 86
(k 6 9 0x2ae83ced313fca5a168312f5f9094eda6419fe50dcea708157af6425178d9fe2fcb517e8d34e773715e2058a25d522bd1a5093713)
(k 7 13 0x137171434da972f41ce71061ac4a66e3320ce7599c66989da173d538d34d8b50daa11424f52e5a9054a5154352546acc92877898629a6770d397cf6368aa9c16e0a38da69baaa445a871abca56285bbd448bfd3b5991e1bc8299d361e471a944892f050b614522e708dbfc9b4ed22b55387a94e63d2c97a6c8fc2d0739))))
(br 99
(k 5 8 0x43c4da343fd22971bd3720e2463625e8dbd52787a76e31ce1ea8ba44809fe8da6d6acb)
(br 89
(k 7 12 0x6f0918b917475ff4322e4b8f55f89726e1ee315a5056a45e0a16b01969578e92d29e7b9ea4555a5acd47ba03217397625f571ce26d377fc861f131174d95e06d57c5d3712245cef0f4690f1fead26e0ccee53a440b6697f9ea755087f9649da2e2366ead2727514e1fd051987f87a456a5053520a89cbcbfab69bc5d2f1b)
(br 124
(k 7 10 0x46c9b88773a9436a844ed4a3d4ff4dad40f250c3e6641ce78daec8da2a4b91f46d175a88ec5d7ee32964ed2f49d3739e3629c9dcde1e4dc18c2965c75278bb4c528af21b175f8412fc52b8da67f86d237214561f0b)
(br 139
(k 6 8 0x5688d67a2d3b2364cd2d89a6ca58a99da3638c814db4c508e72268122d5e6990d242815fc2c7fa4e1274149cad61a7752942cb)
(k 7 14 0xa712ee32fcd32864bdc62057f0b0bb509cf1321e39e163d443c2c9b44e3618a9b7f880b4c419a667c3dc611382942bb1094394521c9b82c2ce34dc4263638e16d39aaa41de0a2e6cf2de1e15733cff2de1f1346d075d8948a74065e7fc3dc62360ce27050a5c065eb5658f51dca5c7c8fc3c439534096567c6c8b699710a569d34898512a48193c16170d))))))
(br 91
(br 77
(k 7 12 0x133266426aa80c0cb33d4869c61de9121a4a662838194b2072b89a02b518e2cc4bbe501719174e5011eab5274566672b81877cac8b476272d2ec8694585848bfcc747d2925f0d42e065dc14778a13bd0d5d96620aef23e219de45c34b3898368c5592de8fbd43bd7264e529098f3b0c60f3254b686ff0b553a66afc4e070f)
(br 89
(k 7 11 0x19a830ea135137a9ce81a5c25ceaa91161a50322687bd5a6112f540d2e43d131172b73a0a9d1062a5729da527f887a247b1d53aa107521eb9336562a48bc26064950f7f8831732b1fd0f89a0a0e7849d51d44c95bfc50a2b0f416768d12e1ea9d23475698a7828f644c458f70311a17cadce27684c0ca5c4ca587584cad4291)
(k 7 13 0x3bcb7ae420e16bf1064ddce5f9724ea9c8192e4050b40d0f4e925052c35066d2767aa56849dd4222c45c34858150fd0545c0cf953b4c51516276d3538898a5869dca950aec5f8f5698892561eda69114e51d428ba0c528a79d8a534cf6778184adeb031431728b0b7c89d63976154929f48d112506267f841cb4d325c8d84a2e51616752ec8fa065ca9552e3)))
(br 103
(br 105
(k 6 10 0x8f21b131020f67728552459f29711b44d053dd5228487bd4abc7e1a2edf220aa513b40c4e2e9b2262066a46e4246d13226f58688ec6df2a7)
(k 7 12 0xad86953050c64bc43d0e1b0f0af7c8755488d20e9b25618f018d90189a2e97968969ea972864625ca911a3d54e8b23e50e2e3d642285524f5394a52f4761a9b87b8c44e1a2944eae4b3a569d8a989a6e1e0f929a467f26d13172a950899be44189d5c88350cadcebb0a59192726cb92bc50e0a919ce8b8b89724e50e0241c161a2bc96a85173fdf2cb))
(br 82
(br 93
(k 7 12 0x43c459f27b952414ef196d338cbf979ec50829d4251a68a72fe763bc6f82c2c9b0a7458cb82891a2d42ff1fe48442656bf1dd055490524e89889b2da687cbc828a97ac8c5784f65c2e1a32cbf0f51dcf25f9070f7ca1c659014ad2154880c3d1d455077ca0ae7)
(br 101
(br 119
(k 6 9 0x4248097e0b2972fd0f2f20a998bf256d3414de54cd331c5c93832a3e8e48a5690a1b2328e2634782a82959370b)
(k 7 14 0x424ff4044158a4d9a62aa8ec249cb9c475cf0b10626e7299c1503172263dd271bc3b877538ae87978b54dd134ad237f8bf234478962350e9d17e2be3a578b8914ad1785c341c68215ca769a0a1a47126cbf15c4db4c89a362e414d33d84b21c69d3e46234c50ce9b7f94748d414149197e82a06170317e0c717133338638090657468872430312f17699412829c9b6162d536f9))
(br 105
(k 7 11 0xf70b0ea95a0677a1c4ac93c7e168317e398f61edde1c47a9ce835490322f2b3182bc848bb8d1697040c2cae085cf4b6419b50e21681a1c9ba06e7459034ecc677a9c339ee22d034acef25681a268d9df3b4390323e9d9be2e9b)
(k 6 9 0x90b1407ee7414636290f77a9c5a88b1fe43a16f90e303538426571f10e9dc5c5494141c2c41c0d7ee320625247d0b43c0d3a4ccfe2d4aba431308b43c2c208859e4bf20d0e0f30f3dc0d4e9b))))
(k 6 10 0x56b4c2fd42cb106af31cbd89d12e1d516697f8ff1027731c63a7448d13494ee4b95d2252d3b2261de762b92c8ba02cb1132b9ec96a128e9ad7222c45c0c419ed5eb3))))))))
(br 90
(br 97
(br 72
(br 89
(k 7 10 0x6b18a97256819dc2ae5632e4624e261dc3f93986d8e06552563f6263f5079199cada064be96af21a7f894cdd4b819192b62627c3f8ceab2274b91bdc31a0a509263f846c04934dc1d52e338fef7659292ad0507f2d8ee49d7c55abe62a52578183fc14ab4a47bc66231b)
(br 40
(br 74
(k 6 11 0x2b733247274ad3726e7e873cad3749cafa8c549396515c7fc34c738caba89233fc1dc4e9b2110d1f31f2a9a691a4e8386126e7757a0b391ee4848d8c52e079c7d2d054d9a61a73341c7795d5731)
(br 84
(k 5 9 0x2076110773d468a9cc34fd11b509361fc775cc44268979b98e559c64d8958ee2721)
(k 7 12 0x4de368f47d4b32cafa6c228cb949fa8293161626166021cc57908ad0f74b23f01222cb34d231a68fa2283cddf22c2114ada89542b94b858fe39d3646c6c5d936f72669ba02d3869dc4148a454988a59fd74c64c45bdc4b228b15137317c945057a2a731f455238686352d5f48e42ef2a21dcef23d5a3e4af9cf013bd36c7)))
(br 82
(k 6 9 0x49c8338c23d562ac47cfcc6ef0ea46c753e52150a7c20daea919608a8f318a10ca658ab0d23cea4dc8f9ef0d1fb039486bc348f3be0a77)
(br 75
(k 6 9 0x7f0eec526ccb2a45c93638d3e7c830a6ca1548999fc419c6571cd2a5d0a107ecb2549b12926690890e29b1355238d3e4788f6393f1ec9b16ccb19c958c5819394063e42d0d65c6cee75)
(k 7 15 0x4343f11b7c87e94ab49b10663414a10af0b84dc1529252af378a931c774981ba6cc605b1d9dca9076c718c7332d0e10a6f1fccb39cf72a6c72bc874f44d8fea955914259de1bd3623cee2842da4c9b19d5275045559334d92b2aaaf29a114f734d4223d5e91c34699714d90e26be4ee26641a0e9b638b916e43a8480aad2a4648da27050ee4d9124a97241a1a210ba3abe4ae89b20c8b11235527b)))))
(br 80
(br 58
(br 84
(k 6 10 0x57c3b25ae33fc4da0e71c6d2b44c9f893dcd0347e1a7fa5610e4316ca3a5e362d21a47c7cc35231ed0eb9)
(k 7 12 0x11c809729b2dc95a368591b4353690be4398734793641d72ef26a369724d49a8c3291ff2181896c651b47d2114596a43012b5f21371b2dcd3246418195d91b95a034513f95a032114a4ba0e4849fcaee751869dc169734190a1851e3c89b5c8851949b46ce32328da5a4b6468f0e642d0eb921838a149326c5b46c2d93683528771c6834ba7c41935214e24989377886c4cff40cf74d84ba6d1924e36b3))
(br 67
(k 6 9 0x5c99c86ab45cb5c831f2224694181699489136695691b6b9dc2d92b16cc24acb917506950e64b9062d85b20e10ce647c2c3e4869b30883a54d69f)
(br 130
(k 6 9 0x564418775dcfc22a022546d5dc348daccd71765161a0da5d9bd1eef1713bc0c184ee428f2388f52e84b24d4a38c6b2ec9326cd29f)
(k 7 12 0x25677c4d1b40cf94f4404d72edff212362248556c35150698389b599195489ac2d137786d216d79083baec93a7cad4861a1729525686d44448f6a928d3489a021941ed76712fe69868aa994529e45697669215f24051b34c8a92b3bc349ac0cda1843b9c4851134495a42a6d6729))))
(br 56
(br 144
(k 7 12 0x4051b40c98bfd0d09b2ce3686a262543398e9718e9b28c8d28d7c44a1a3151bb888946c7fa1a81dc47655d2d7191a4050d2db03639d425e3635c958693e4d91b40d8e8710651cd74accb4b94640d3680ab646d033dd1359ca43a9de6384bd6c80b1cef4d9c68199635cadc05112ed2a4f886b2c8511295c0ce744566ab)
(br 152
(k 7 13 0x52dc55d4d457c9aa8ca547a6e1126355bbcaf859819b41d52e4d8454490546d1152acc4495621c7ea0a73a2281a5a450b2691d536c704536897115055c50a222634154a9f2228d85116e3712e69af89f176c74393f31e0a818968a243c7d1b465110a2bb27d5695)
(br 136
(k 7 11 0x1573d1272571bad92b59828f06871af05266ab297299fd74779032ceba35cab4a855954b94ad532d18e20663a2602435762fa24a153e1074f9068741496a3eab54d1435c91aad5227d0b2cc96c1e5625c919dc52a7c951eeb326707869232ce95c1d8f51)
(br 128
(k 6 9 0x1971b28b2d21a4d62777196435ce938c72a52d4a473a36978fd6c4ae1a939398f87732c59c0e36a50ee4a51347e0673a6b07)
(br 160
(k 7 10 0x8740c4b6268394afd0ee26e0e41d666147581ca432d664f98e77a0e54c64aba5a255199c8639653506b83a55af05236819432573fc09522072b34d1f15241e565d93f1ba28e71fe83ccc59a0f1b48ea239c1eb5b41c87511aed32568fab27acfc828839d60673c6e730d)
(k 6 9 0x3fc8dd4c829ce20aa97acfc167297f9197e91b83a172b2364a5137e98582cd4468f75992a0872b2ed07739194ac41cef297a93f0d))))))
(br 84
(br 136
(k 6 9 0x2cc6ba1d051051a9055352a0f6391451246c347796641a564148735c834ab1c468a51b69a06d339ae510c483a467943ae417c8d5c863aed2a092d74488d2147918506ab)
(br 128
(k 6 10 0x4e486c852721a85a0e8da4c9093944c9ccdd3d41e3669c0c9095dd0831e375b41e825c5414d5f31f28a57d1b686b646c57e37415985ccd5472872b83855c7c4a912554ea3cc6df32d)
(br 144
(k 6 11 0x20c891e420d134491a6320686a1c4d8a344aac498634a8daa29124ddea468ff0830a964504aaad3a86bc7ce755984334ab81895c2eb6434ab7792a1dc91a8f0d40dea2a65347671cae2651)
(k 7 9 0x44c1d636f90f57fc649aa268cc14958ad26cea2352b7ac350b20e4989512a5d1d5f2335fa172750ad8da57031ae26ceb1f8691346d3f2250347e0a254fd14b0547c4ad078d89c9d45cab6065749595b458fc34a341))))
(br 68
(br 128
(k 7 14 0x28b2b4bd1f028d74f3315a4898af869f263869cc5418fccc57a0620f4342c43bbc77b4e3f3911f42df29586b7799663c9c47e1a2db1f639666582da6d0b34d114dd274a5f24e498b4d0b26cc741e0682c6c8d828d7d119591b6260608fa0a531b445f29392b28298c7ddf2d18746ebe47cab7c8ef15698c0d0d2be65c6d27a38734b51b38e5e52e163fd1b47d0334ce75b65321)
(br 144
(k 7 11 0x206ab46cff0ee4ac2c38d2a599de32d111c70d12b0b418ef4b42ce6f0339ceb470ea266af34d1b869f232d3f15e55bbe1624e0739106598b34a90d063339ceff4d889bfd11435030eb0b4b8e318e4b94c4aab47b55cac15dee2adde639197f8773be16d7)
(k 7 11 0x2aa547ac350331ccd11b7ca5a36a0a1261dce4ad869a44dd1394903829de858779a6490be4a9df3915b69869442389b7f8b69dc6d44e06226c5464f7599394549cc0d2b44c82c2dde17ca6885d6556450ab0e95f695ae2c9452a0c3191969cc6d233bc3b9de4ac2df3311367c966434f91338690b7798f4721693a5b2b41885a54b331c93a2a96bbdaf11)))
(br 60
(br 74
(k 7 11 0x15a41d7631c5f13583d060a0e44697d56318391151a98df2610a35d90615cbb558838d2431b53f111f21c8afbe4c682c047a8693d57645541568b28099a28c9b13659069639465591ebb1463e5074d91e85a06ad3166251)
(br 79
(k 6 10 0x4dc478f7add7c24ee255d0311f2d3d51121c1c328754795a3b92b10ead1abe404547cc48235c8f2e622223310ba9b809b42e51b48536a5)
(k 7 11 0xbb14b371269b09b21e62a095d88ae4455212caac0ff314d915115289b5213a889a6c3aa521454731126a52ae0253c2fa427756c0c29526568ef1dcad3d51e0ef2920ee33bcab232ff2222db2921cee31c6d36f9135308a2809560830eb412f95d444daafcc43fe3629f0181be44cd0688c1d36c7)))
(k 7 10 0x23e10dce8f0e7839f29b20c5748228819ca27f36851478e740c59859819de7ca3c9f3aa940ff51868f59ca5a26c9f2ae2243477a076313986a231b26b2d80a34a88969244244418a1c6315659808f746d1525aab0ee31a1a8ad342567794781cb4867ba1cc22a315123b48872470da8d047e8e7a8a2b3115a5d93123f4140487392a2888af8be023e4ab5dcb4a295)))))))
(br 101
(br 85
(br 74
(k 7 10 0x21c57a62792e41bd36264e614572334b92667321cff33cac8ba629089913244bfc7f8e643cc4ef30a0c3d8b32e51142cca435114565611a71445ea455174448d2568ba430b44b5c738673d96619c6f10bac9f2612e521228484c2852166b1e435c447b434a291)
(br 89
(k 7 10 0x11923441bd42b90d46b5c4e80e8828d6688f19c8352835a3432a0c976b9c4418997f8699bca7528a511ac729c976ba244d53216c97202889ee7f46ae44866e57cff28ef79596f51d03918f9274739f26734cf78b88f03f88ebe8b9fef912e1b8e60c6413fa363691)
(br 99
(k 7 11 0x66bfcd711a3f8ff3da6c35ccd3d5060592fcc4418292db313fe02f94d91a790b23d5218a8750f6991166223446bfe46712024e5f2888ea3e5ea267013d5ae4652d48d1b7fa244490d3fdce20d15469033d89cc5d03031d2d371b465230aaff3bdf291)
(k 7 10 0x13713120cf3390ce55c2f9fd323c8f5295132b15f3c89b7393b4c62f010ff5387fe4dee3fd1f089c9c6dce0bee347cf78ba441bc4ca6e624042bd155e3e496c050d5c93948d314152d21715485ae0dc908f798a942fa2e23deeb9172af27695a36436468ab5cc6ef))))
(br 73
(br 72
(k 6 12 0x26ca595f46a949714e4188945f2642c73c6c94a1a8ca629bc5cf73bbe49d8ee49e3245e6eef073c6d177c8e74488d1552e938f6c728648626b19ee45c2fa5e36b3)
(k 7 11 0x86bfcef1f24cdea7fc5c254a21b51742c95988ff1c68390834e631742df21f290906ff1f2a53344392a1458e14426e2e757ccc4f339121989ea4bd1b2cdfe939de89885c6c7bbd47ca1aa518e18f1b7ca1aff44cf23bc9b2cd42bb22649eee45c85a2ecd0f28da8aa5435de26c4e62e7fcc497639330ef26e5f1b27698c5ca114b8d8778bbfdf228444a956701))
(br 82
(br 89
(k 6 9 0x8d95cd728e34dee7b0379c61a80880a36360e68d90bfc8692b8a91326642e711e1c48d3188f11e89378fd3b8b915e890de7fa0c88a3cf52b9ef17)
(br 119
(k 6 13 0x25cd710598a0286a42535314851b31c5c4c506478793dd1b37c2c5151197a1686a4e8fa361b50da09224150d4551b919452264287)
(k 7 12 0x1ae89cbc89c5c28caca1a56ff0637f90e3d9cf27143aa97695c8c4165e5564e959574ae468bc2c8b90e468ae8092e50511406169094e273431fe9b3f52b09d7ec8cf722280a8290a0b0b3bc0c3c91746d031ce8bd0d364ac95d05398589921d17699111e495a028d1fefd2648d93191c2cee26c5d8cb2122f0113b43931485fe445318b9043dd1e53a44c6f9)))
(br 76
(br 124
(k 7 14 0x3fe5a48ea26109b7f9eb210735c9177f8e718cf71dd514d96626d550195086313661a8ae426d42ff187aaadaa2cc68e7522e4391f42d7225b2f42d9a4b5ea464a3cb5217fa0c8592342cf739d72136e77a8e7077193dc958b398cb5febb09b2065546d8e1541d5ce9b2468f20d372bc26cbf1731a164c49751425c518d9a7553b87339c8c9ec7759a444c48bb4eaaa59ce7f8b94eca8bfe5b01)
(br 89
(k 6 10 0x11b40c57a2635dee7b21a80a4298a267b8b9236d73d4df17059245ee90b9c2b857252e77b9192a7174d65a808f72be778d92f2350139c910d7969ee7b2be42ff)
(k 7 12 0x10ba69ec93a4242e372324244450a63473a87b4c52325c48d223153598a17553b90b80c0c1b65e2748abdc98c050d8b9312e4cd919192e51b1732343616ef0c24d8891ed0646c37c15114850d21c869edae285231ea5cc5521089bfd0b95cc57657a5435e0a8b8911ec96b348ba6e067382fe632f24ee780841c8c4b6068da6dfec7)))
(k 5 9 0x632a2868b39c9d4598339447521d2e0c2f94dcac7fa1a7cc0418ca77c83ba741fa5d6691)))))
(br 105
(br 82
(br 84
(k 6 9 0x2cd1f3bd1338c6ba2635e3e23dce819eb0d07135d0b55841b5c9b86c84559660eaab4d97e35cb742c8741836934a291f4f4f52b9c51f11)
(br 89
(k 7 12 0x10335c35e367ba6e819372b71b04b031aef7978f7899ec3a8571fc7b1d52224275414e29f21e4c92b46d0d4288f29d0f1be061d537256673dcd788aac97a1e3d53791a1a1c511436564ad2189b9c4ad1166855c44e798a1a2ac3fcdd394ae764ae2717)
(k 7 10 0x9b29c899d44dcad3109b3d931858b795a0c20d7e224a788832afce323c824dca74881057e539c6791ea86a564a5068ba84daf905fced2b258931266d4d9275d87340c932bc498892451e6355bbc2b8ea1a459539111032ca9c88a6cf23d5030e72b44418c4aa721695a0c3aa2e9b388a73bc8326d1323ce306150b273a90e4ae2e90c35429f)))
(br 79
(br 89
(k 7 10 0xa112f45d333122e8092d45ce25090d4c636d70f68d88f4d95f13098a544ec4c834cbd42162ecd12f87947486063d51143d039195e28e15d9aa74dca2abc9f96f7aa02d78d8ab2063b90a88b3451e22d72be2e4acc28cf2345c88cbe2691)
(br 61
(k 6 9 0x11b12347cdc9b9478da46e342c7b93585a1a7aa02d7047d164e2be7e4148f91a6e8d8e34dc85b5e5f13)
(k 7 12 0x12a8f2269b3d51111373a06185317a931889e48d91b516568ba6e8695e4bd0d10f3548626a123629e1ce568f2029b3bca766811a3ca121c31a9c9b20dea579453d42659a9523655a9c95a8e97a2e9b1abe448d1e8d85b42d5e44c3191e43c6c4c88543cac837a8731214053185b8c30a3c478f24c92a2654289c6d9a23c7aa0a80a2f1b22b0b6b88f3d48ba2238a271511e8d9c6898438bcc5366d)))
(br 85
(k 7 11 0x891eaa72bc538a9c7d2d14e4491e4298dae504f957bbc438de245ea25a8905f488e2f50be3db351e35d4d3e536a927214430955ae4cd0b2668ba069b9895f22ed743d19136438bf2b1f28fc059a112710ce21f2140ca28d28dea0f522a24448d72895e6148a547b8678b88d11ea90f9208573de223e4a781a459a22433c442448246a14996b82eaa7a7c6c53c3d2b255eab3)
(br 91
(k 7 11 0x12b1eaa12fca71ea9892b1ee268fa1640c57a270b1ac48942899ec8fa2647c3da461695cfe1a772563d8770ff2b4e834b5c80abc38a9af50763da461a2b30b1fa1a616d722620e56f52163da45c666a546b896c4dea8094d1053da444ae268721636b5e1aa929e40dc6a5a6e8b8a91c6f521e56f9)
(br 73
(k 7 12 0x4850d40c49e1a39d5249dde2548fa6f0324f0d19b1719aef2469a89031184a14a9df1513626cad246062033b46ddf3114e29cbf3bcbb38e5e40d0f26cf70af2bcde7656cbf38e16276af1de9da6e2ef9)
(k 7 11 0x2427aa9d131eab32b52b15b369135992a9b06b0c7232cd4e4da4421d12062870de51778af2628aa6c14636874a8875486f3345f91e8710b80abc40dce71a6cda2ec5f91e4daa4478f739d37033d8f510e7aafcb6a8a48abc979ce5362e9b7c89f9eea3a6e1eed72bd0344e5e7b13a8da5646d1331c5c4a5367a895a748f1ed2189b9d6699))))))
(br 99
(br 85
(br 122
(k 6 9 0x10f4854144487a0ebb0a24de42274794888aa629b38c0ca712a25449a9cf2235114485997c95445370fe46a9d220a75b4c55f2670729ce31b)
(k 7 13 0x2823be224648583c6ca5a2e8aa4221e5a88a37031032b5062752b4b43fab649a031b4d87b1fc40caa7312640cc291599291cc48a354eff07340d118385525b034188f9270139c4051f7ca2a388834cc999887f83c0d361230722249c6c489314d4f303538752349313610d1a4a9c4339118d92681a4566cd2464553b07183cb5213f5014350a595412a71b8f90541d3b4ac8dbbe22d7))
(br 93
(k 6 10 0x43ca7bfc88a024047ccee1e25457838870b6b32a69b256837f90d0ff95acdce77a6454e3691a0e21ef57192273a7c5992253d0f4d88da6c83bfe6693)
(br 113
(k 7 9 0x9592b3dbd448a2e5b55b406629b0de20f3b3da065b9030bf172dd36990e22367134907ab92d0971b2624bc8e87a6e0643c45c971b22a8ba629b4adea9f0793490f40c80c6d9a236f549d3b4888fa0c7ac3d074eca0c053693)
(k 7 12 0x2e48b9ff2b28e6b9fe3f490a5aff958d70f69d9ff478da643490f136a99c88925e9b808a7cbc334ed229ba4c1ad2215c95a36ff4c88314e910a74893e4193b59b34a1966ff499431c5151312627b9791f8b88343dfe50c7f73a6466a2a28f6f4ce8657c96d1e563e4b18e2f52c6a0cc63eb71ea8fa422fe6243d228d88bbe48fa368bcc6029325e86a6227298c6d2da18239ed159591783a7d3703))))
(br 102
(br 85
(br 89
(k 6 10 0x51206888ea2ca343d8433f84b934eaa920641c8bbd48bc44933391711a7aa3288c8dee11b033d45724c7c93711466369120220c1151b074284dc050788896c05152bf114860671)
(br 74
(k 7 15 0x3c8844695241c15c22f94c4f301484991064391f0aa8321c677c8794444f9065b8a62b8ce2a50ef925a4b62298c1c863fd0f4450120c8090643c0cbe610be83a6245531484b21ea450b68d3391541d014fd2124685c45ae710be91266539ae83829d437c98c73c5d078d87a9ad0735d2191880a6cb0c1c87818fd4043dc85c60c64ccd69b0d619dc64d9ec6b90733a1e5651)
(k 7 10 0x23c7ba0c9dc04185320c4f748a02b910323f234883548d433ca9c35d061ec40c868f20688a4683202a73c9221ecac879b89655d04d4c91af920657cd5729f1ea48dae718f624448a028897e0e0ba912aa790f31111a41cf30114180a6a8c91f889c51e14c3a94a83c6c8bb8c2fa4c45e023a8e3034d848e3e4d1227cbd49311f4790e4d91183c0d06a9)))
(br 89
(k 7 11 0x16d1b1428188195caf979ec23e764d8fe5792946ce331c5c91a4257a0687943235298dbfc15e024193725f0f7193b40517899224e4a91178799c288ce3a8ff4ed524dc049793d2b74b8b9019ba46367ba4c092758083098d2a18c95a1e9199c18e5689bdc209113a89bafc6d2244d23508851c69112d4686748ae4ff2223149ebd52250c6e2e9f)
(br 113
(k 6 10 0x10121654c0d172763d93628d2a2fe0691a648790129d5226c87c2d3b46e0648a4c9696b46c919330b9a92d46e06878432845095e9ba66423fd0b9588a91550b5e2e9f)
(k 7 11 0xef0e74ed4f1b1527cbfd1318a20c9f5794b42d3709f2dc6d3b43d4e43c9dc057f031722e53e35c87a3e958d72329f8d9cc39d3eb9858af1f2b725a13eafa282a9dcf229e367310e8f04c4baa74f8e74cae6069b03b4b491a0e8e24cb78089b2d6558793e35d0145cb72070f1fe56cf610cd69f4a62640490a26ff0af4453eb92fd1943e16a3))))
(br 98
(br 89
(k 7 12 0x44e0287ae52122691098c5d361ed174457245d112b62bc85ea0b24a61e88ae52125a7ba43137388d0e2970f72d936771ce4d9bc832ec8982f9bcaa7b7fa641d4959368dbfc1953713242f54c8ff1c6672067a92389bdc89abc8c9ea9089588c6d2212b2d26257e5b0112a2565b115ca7c4da423d42ba44ff819014c433994ada1eff899761a47fa6caf14e2272f1d52e52c87cf62e914de3693)
(k 7 13 0xa70f60c43da544daa4873bd460b30717c5c9ece70f5479c638d0723c9b7faa5769914612918a2536578af26cee2bc489134ad034d9215dbfd2a77adc9888d977319090b0ce9126c4bc85175490f445010ee912be0642d1346cbb77a4c3490b0955c8d3132bd4615b95a26f510754932ff09518c99959de3aa6ab9226915d8a3a567b21646e268ba07074d8691fab94849146c9b2bdc69f))
(br 93
(k 7 12 0x95ae51b38c918909fdfe4da22b3043c2e227ac3441bbc43883429537aa0e3d4690f52b8d28710f43c2c7e869909ed2a0af23246958719a8a17e9ed115986d77a647f8239071343d154a90b8691577adc1ee5742e465060e4b490812f54450b4a90b46ddeab)
(k 7 12 0x26e1ec909ee9991acc3da560d6a985b8c8706b4f8f61fa8da169f7185b2843b9fe918fd43cf686a22990ff96a2e91a222852d087118da7d664392b24677a164550d42cb71f2c248dde85a1b112363dabd56b9))))))))
(br 102
(br 85
(br 74
(br 149
(br 99
(k 7 11 0x1c4e7107414749908328a0e808fd43cf54048fc1c13532462160e81996106512045759a2a610f29694791a8220f2d39c59d0536107035b9318cc442b8cb2062a9f9061e4d717e461ac71598571ae0e8d08596911839ea20dfecf)
(br 92
(k 7 11 0x8f2845125c42e127b9163c96c284c2a08b615c21a3cb73c896a6259404814b88742ce7332164465a92a129c85725e830f0e7584c2556625454280bf41d49b204ca222a92dce732c3aa6ca24d4b726cf21854291)
(k 7 12 0xe25495c3ca5b0701ba1d5220e8f3c8e639ca9c1cff42d2f331ce1845f438cf17d2f2119642e3e81957838cb73bf44d5112b8ea358d330a44184ce4b8ae1c47325d072a6ae20c2b9c4a90c22fa85fa19d078787515c4088528a326110a509a68cb3c5f5524dc4522b310b2cc338c28335d521669722ce240c7ea1e833c8b34450339c2ba0d22b7)))
(br 131
(k 7 12 0x88c8c30e328ea76859ce88cfc4c63aa8a66a6a7246d2396be4546364652d919ce85a7257c5c4469a30c61d549b988c72674743e5b0313224755a887517331288b338848ed2510a32d23479409192668335d42464b89143ca043f6468da32859ce7b9452335)
(br 113
(k 6 9 0x27d192470b47c15f197f8af85cfc6b8af8596691c849ca6e4264615c2ba7d3947567172168894e87a8e43e2e8fa4303)
(br 140
(k 6 11 0x791c50b48c9089b619d49f9317ca2e63c743e5ee7f91f85a0c908c21f2613c9429f23e8888fb3ccb23f116198e9143c7f91d9d841a84cb3d51191a1e43c21511afa4636b3)
(br 122
(k 6 9 0x22a2a6229ac6c99bfcf726e10cb36593548647172a290a8217e62b192348c0caca7248e8235cb390a230f)
(br 77
(k 6 10 0xa19159da4b0326247521a0c2c6ba4aa1943739ee222c73e5032469f1b10342e4a2072d34e6280c5c49a7699a0631d039290940d2d454cfa1c3c9da42879a681a6a4c481c065a2a4f940d0f31e831f)
(k 7 12 0x2b6475ff231f2a1a025398f1b42c488b79ca3a63c7c445ee222f911f013de369188d9971d7f863ace1e1f2cb29e174f1fe2771740d9634d0b9890b808d742d0331d1733e8623b171af233dcd31a71b1234195f039b9032430b3f4d34763e46c8dcc48593f7fa0743242919ee7f8812448381cdca19a68593126257506071fb08cb2cc639668f95e8d0af819157cb4c87adc9991f81a429fc2e9e65)))))))
(br 84
(br 122
(k 6 10 0x1112221f63687a2e97121818711ac8f8da2ef9284286064b4b98da1e48a23070419ec7f43d1a4e85f204913aacc9c935489428c883173353e6c24f487be52b8885998e4323)
(br 82
(k 6 11 0x7f11a23d02498deb30b230cf216d029b28212b2b9643a9362238d5e27f0b7392621f2b1ef2548458d7f2381a0c4184d5f96640d261675507f4d90e4b91e59927411489eafcd716cf271)
(br 58
(k 7 9 0x4448ea4248ed25111b1a97726a3f411f4a196343e067f82d8f45f936032d1fe5063e31d268385ca6ce341cbf8191d1f241d1b619729b23a7cafdcf350c7808d723ab3498c320ebf2e5ce4252b202a7cb496c8e0755)
(k 7 10 0x4d2076d464911fa41a328ea425c441c6509205428d0e22352d4087b48971485427d19e3e6c2388f91c6a239d2d40d1f4668245d0b40e42550832851a2a89a1fea147c95c0cc72f843c7f112bc2e9364fd0b22a8453d3691c0cf611f22c04ff43d9e25b013dcfd0e221f8122a843891b228aa8782f41c0d6725))))
(br 64
(br 92
(k 7 12 0x3f4888be4b8ce0e6489ac610e32ccca8a9fc754fcac9ca5a42c84a029899455aa9118a9097ac5c26cc22a89142ca33f4ca2225b8a95e1fdeaf921298a521fc9b244b3a28a0994551fe4a2cd233e5ea0cb6142d311062ad5494c3c918a8432628aa5b430e72da6ceb03084895ea19e8d086792448a2728d1e52d504d72a8914b4a0bd4eb35)
(br 80
(k 6 11 0x4244b60e92c048591a8343c6792d57a7c8088d4057f170674f97e3fa1e6ba0245d9e52c841c4de2f9062153e4fcfd33880c1cf719cfeb3)
(br 82
(k 6 10 0xe30854d8750cf0347b0caa8f226c4d8e3033e53a26a421c44d484febf09a9296d1f2d3889073dc678189d3dd96b3)
(k 7 12 0x1647d12b6595532d36c7028d54aa7a8f20c4ea42afc4687d658cb1270f4d89726c195f281a3d86067a19fc004ca7ba0e42bf432903459377ba349b2aa4291140cca7ab4d66911a61f62e50c404f924d078d8469ce431ed4181a6d8e1c49b11b0b1e57e0b29b141a19c4819967ab4c6590a272417aa35669d))))
(br 124
(br 72
(k 7 11 0x63045b9c8547a3e65b0c22ca218cf54686320e8b47ccab90f61d4a661805819434dc42c8c49c654e6b97548c8fa32791ea4d9558cc6d96c71061fcea0fe7534c269c47a46ca5455351ee850b2f546935454baa144691b20bd6324c483235292caa2a6295c4441a468dbd48da4c3f9ee959fe1ef5f8db2c6ba14cab3)
(br 92
(k 5 8 0x12d1fc40c83aa83ad54c655202264d7404c61953e879f48a935a08b0c5622126028d)
(k 7 11 0x17e24d366312642893196a325c85319c45797e2158e40c3a8759ca6cb70c640ca518afcd70ea1954ab338a74a6a328ea5a0c5519ea5614428ca8b1c827525a850b752881b1cea429ea79988751614690a4110a4d21e20d0f3193e7d9086b12b42d7e42996830cb9ea6cc235c9b1ea23f2b35d0f31afc41eaa878f28db1ce299)))
(br 89
(br 72
(k 7 12 0x10f32d030d381a3b591ee81a1e5a54b1108d31bd491885839fe0f4650ca42a36062aa5d24a48e528d465ea256f723a8da32ff07f50c1c91a2e8cbd43d66246e4a26e8d8ac0c8b711fa45e6e196328892b4448cbd51d879454c51181d748b895c0d169fa327a89b1c4d095d1d8d8a53d42c97da7211fa33919161509eb237b8b0a0e8d2be83c65378d9a65552b27e4560f3734e0735)
(k 6 9 0x40454622590c7350e67e80fd1a429653a20c7304546a14931067f12646c854a711fa9a9264186721e65184fe4f81d05f184fe4531641917214691710746494c3ee24525235c8304cd441c850aa1))
(br 99
(k 7 10 0x39c1070348ea28d111b88f5ae925229e451515919558488d46485b8aba4c442c1cff3f42aa8e9593f034766a10481afcd72069b466429924643cff41c48d1b03539254ac88cdce74643dbfd9605f81b9cc59718dc3d3691)
(k 7 12 0x659f467a0e4d537115309eccf41d5ea120e912021d522194f512e8d0f226d224b49146e14b212246996baa084ca4422a84799aae49d0911fd7222b3723c28a2abf216e31012cc1c5f8bf1425c92245b890baecae062847aaba6bae48f262aeafe2e1445fa645ca342e47e61a36a1053c0c5390383c8d72919a852a9c9fa46bf1f41858640d7e6ba86428b)))))))
(br 80
(br 89
(br 103
(k 7 11 0x13551c7b8f74663669a2690a4445e261fe468c9c63dd09486369f137849097fa368b91352c9ac2489cb49793f197b8a8a13374b60f2b1094b6268391708524cdd078dc04ba93b46cda1ff1b424f59085f4ec9d96c4b19c3b8ce9f46c549ee570f)
(br 79
(k 6 13 0x328f665c4d0f26c7ea1f2b38c232653d5120366f469264d92a11b1b1acfd1229b2944d3991149488cb489a864d66f214080499c5b1cd0a26e5b0d74b26cff17)
(k 7 13 0x40d1b32c45c8c4ee068393b849ee20469a1f29236879ee3f979ec7b91b6b92515f214266e87bfc4d5ae80a1e14d9ac4c4088128c0c9732cf7226486531b9784966f550919bc0419e6f0f226d79d93d06f659c6d70899bc045491b2ec3e2e93226959c6246fd106a926cef12b8ca5a4960220c80d1e435f2888ccad0125680c848c93646a4652c3)))
(br 97
(k 7 11 0xa29515f778eea51fe41c22652a57793f12b4d1028754a0c41d16818224ce8b23c9b12acf5284091a5133c4d4ce48a1d532b14d2952a19e952a6422526541c1457ea5256060518fd34874a50b41ddf010a9718ef9b8e346c22aa50e4dc90a03133dc57c1d9e9f)
(br 95
(k 6 8 0x42c858f70f116d7206e7196718730e6cb1ec81a6d023ba94455023b92e1b4a512e40d4a4b80884a05ae93)
(k 7 13 0x1461fd2a6ba642049571b3c8ba6a2132b257230f584cd43fcb50f3f49b71a0642d092168726b1726503256439354c86d8bc55969f1378b91652822d0b46b9ccf41885a65ae7786b25a2249ab3e2685a6ca98898b8fd819de41a16cb0998993567a068b94745d0b454cf8db4c2168dc64da7e95234e062d299216870af37236cf90b8d3eaf))))
(br 95
(br 76
(k 7 10 0x3bc166131723e28e4628d1d4ae2ef91de8b8a292b87be53a4792b257171ecf740b4c6385563b098b90987b8c1b5463e48324c8b28d3a23e88aa5c64c46294a5126279256988a5848af8ad55030b19697a163bd0b14b230c6e74dc45936b79586993685c444d8a52527f69c861f03)
(br 82
(br 64
(k 7 11 0x45d1f4ac0f788c8cf64ae2eb31ce5553383b0c45e12e32022d8e330e5654c8739d3703117809558493348d1781b2c8e91109754a0651a683a8eea31469b9d881a0c81b2c9b43898a8c12d464dd4e2f0b)
(br 84
(k 5 7 0xe3032bce71dc38a3c8b941818872570b30c849ee22e3)
(k 7 11 0x21240e625111759837779172ab039896481882f907e8fed322eaf9490328e878c50132b0939c8461884cc596a0a1e858772e22472995cc41648b9dee236c043fc4606253311870142df2790f69f90f4462e16f3b45c95aaa87a4a772623143ce16026d818310da1ece7372629d7781fc3c4b90939cde4211e8d04b8b9373a8c66505a7918598a825068a9d21df271)))
(k 7 11 0x32dce8d093598ef5789330d0b5189327e80abc25d86b32dca731d1ac520640881acc8185f519c479498f922f0b0c63b9f245c0c2c86944acd6e9d14640c4392b599169d5b899a571123f0b40c1d60685c05091068fb8d86a9)))
(br 105
(br 89
(br 103
(k 6 11 0x465154444469612337103019d9534de57171474de764d8770ee9b95c3c103374a676889ee585ea4ea5b1308990945214950ca917c9212fa9bced114b6031b)
(k 7 11 0x6707f339032b9ae7b8a395cd73dc9e8ca67979ec5795123b3138cdf174ac808f713b1346cc648c30a549592f89a02754090f0cb1323687a26631357a99681a02889d522091a3cdd4b1372ba8ecb2569b38c445231b8ba7c0ca39c0d120cb1108b328e69dc0c94bd52240d2a3dd2b45d0f4ec2451695a5a3dc0d3ab7))
(br 91
(k 5 7 0x4ac329f33722a9d3d47c873908529cc9d81a9c958f6458d61dc6b1ecf911635cad3a95)
(br 87
(k 7 11 0x45c7ca0c9f0f63bd127c8a52a4f940ca3411c640d3227cd738d53111261f49535e3640d0b1fa516173922ed71964de2e9f448771124aa7c7c92ad72953321090a227cc6c41c0c35c5e6e35c9f895a0c2c6bc5cc333e3e40c8a8cf26d17b8a7c3bc748ba16d789a04a69f28d89546d8630e164fc43c2d374f91b4dc44a4e2e4fd1f2431327c9bc5d9f01)
(k 7 12 0x1130cf8fa26959137aa6c899de1fb2b2530347d1e424f93bc73a53034da94899de26c94a3e068586d08d489332115b49bbc1c5ce2441b523314988f4f93303538c327ca733c4886b4b9861dd3e3bd265712e35906448977a895944ee24d113d5034da04246464986d4f90f43a0242495c059e8f2464849345e122229785a0646c88c4c88c2d1725b034fb8d52c5))))
(br 115
(br 97
(k 6 10 0x1f441a548189595adc658cb26cac8757fa232b4a8910ee4d9d6063f4cb0f29b505f2a503dc1d2e499163fd068192b14a1172b3a9dc7fc1c4ccf645a0d2a47c504e241a268ea0536a9)
(k 7 12 0x54a9d1710f29e915395e27c57c4d070b23bcad1703073958c55395e50e2e05b8ba42af2dc4f91d9a8a2a5acf95a1eb989883063a1a56b91324d43acc572a720e4cabca524a7c9318984568e2f42e56b781a6c13f13409324844ec4cf95b91313f1713289a0f035c98ea313e4752b11d51be47ca3445c95c2cfd988fd0f33554c7ec5e4645d1b7ca7d72cb))
(br 135
(br 89
(k 7 9 0x44431656316369f2a697937a595389a4c9b22648cf627c17d6c9693acf95a0c404a93d93644c90ced2b0fe38d3627e56439693b136e322f23246294a967cae1229493246819ec6795b25cac2c9264099e9b4e83dcec488639683788a7c4645b44e76cf26e2454e29e756394f2265b4ba4e368d)
(k 7 13 0x49c2c4dc0c38d9e42c42616975187b126494f29b28c1ec79234974f88325d269192d4459ee363aa44e87b4f867b1d4e29c3c88ac0d8e9f2ce122c7445c6cf4d92d10688a6546b92421de5620c3b93a9b0f94ea2e934861644c1ed068fa4c5c9224e8674b4914194129b2931cf9444f290a6e06b7))
(br 75
(br 145
(k 7 11 0x5198ea910b4f8c742d1f3d5c63d44261688a26314fd8ba7d96b929465865cad2a4791f256244834ac449c8e288902f554b0c40890bd4cb448711063a9452a29a3abd5523dccb488c511b110733a85b4ad1b8b9fa8125645e36466221ad963fa453eb3)
(br 150
(k 7 11 0x11b22e4cd32cb26c24d4651c88c5cb5bfcf541dc6a912a1029f6589f5188118f014d46391788a029f71ae44a8ff254a951adc9581a5064fa555e2132b25707444f71c63fd0141c922550763c6c90a7e55e567ac4d52c32a620cabc74d74849fc062612c3faaf1314d57e42ff3dc4456f17958f920329202c722e57d8649c8636b3)
(k 7 11 0x32cb7166618f54c857d754d62a2428f2159890b0c7fadd2a2bd3242d1b31c3fdc685a5689c8552512d21b636264859eaa999c442a5665ba1638c548a93aa5586710673dc9a9eb1b548c35b86599c88bdc8891a61c6d6691)))
(br 140
(br 70
(k 7 10 0x4990653946c7282242494ab0c3be563fc9b8989385adccb0c3549078b93342d1b7ca6a38c7fa3671a249990abc2c8a23fc92cad399089388895cec84d1d170f54ecc22a4a341448590ea95389134ed2332c7aa747f8f594bdd111f21d5ea8885b49c6d22b3)
(k 6 11 0x7fadc25536c3038c8594642894aabc9d096a431331c7f98f2b44888b3cc324d22b31ea7198e0eeb75995e4acaf1217aa3e8595e83a22e307aa22514ab1d86a9))
(k 7 12 0x5b18e27e0651b1422f112228b4f8408f988a7d96b903f639c64a48f52b0c2d8de4259e31ca32825b2572196867b145294e7125691428f7122a520e16cea9f8184fa2e8128f211254fa445129ca97a84953f171452d888911542053e9d22d96b3)))))))))
(br 98
(br 84
(br 115
(br 97
(k 6 11 0x4ac6792d89c04fd40cb893343c444ae0223b2b4460e4b40a6033523b21898af8960644e32810793d9235d93520f2b40d36ff41467a565049123351838a556d2b33d07415371b)
(k 7 12 0x226a51165389122e83abe169315e4b4a9a36a287990b3e2624ca581a6c3b89924cae1dc89a5643a0c4b99ea71ea33e8a9b4092340489a027acad0347b4cc717e3fe5634c2f8a73da667e53c48501445072b2fd4a4cd2b48e0ebb02ea6d324d526111a289190c4d1d1454b532f54098e4bc8e89191a56997f880cad7240422e8b111237ea731d09dd05ff214154ab3))
(br 105
(br 113
(k 6 9 0x4fc44d3e49c0c5791152a264fc2c256874c92f4988dc151925f134453ef520651c4994b0b1eeb62aa9aa644d5ea428ee9f9196622e712373747c7b12d4fc4d9f09)
(k 7 13 0x1050f6c3166a52069f29c3b9de93166244ea12e914c897528a74f9862952627d2b1dcef4395c17c9ca9e9e19ea78f9663d656779214d5414ee2614b0b40d11414555224dc06a6404575ea80c85111eb2d9b8af11311222f50524463e95c2c25d3e6196967c068a8121e4450e4951185a0a1226f0f68724652c2d3240ca54990525a7aa1d1326d3e4049ac249aa5a82c4d9e8f))
(br 95
(k 6 8 0x45c8eacc9b2465da068122e3d96144616e308191852c8d6625e6f81897a1c7b71881242e326e169905b8f875097a2c2cf73d480c0d02c3)
(br 75
(br 97
(k 7 11 0x12d26c3ac4c8192d7acad0540467a824b4760eab317cae828959dcb30a2752945f24c6c8f887888611f4a89465ab9242486222027923e89ddcf59687d15eff26e7fbd6328125a48ce2408f52268fc65232832d9f90b47d1390a221071f44490a1288bd656e3)
(k 7 11 0x23a43e1671a8c2b8f522ee35191b11331a456645a642695e8d86b23e889fe7b71b3c3581ae36af3d5131ed0b7190b3bd1351a7c6393745dc68e827e274b7f92d040abd0597a82b3474cf8d91b4161693))
(k 7 11 0x5f484859c64ad76a510251b3ca9921448876794a9311620e9b2cea627685a4681d4d1e30c57a5b132e3032edfe40d8e1261444da64c35113261903012db413cc144d91338c95aed4a45d662ec59a649f0c74f926e31270b1ee1850b4adfe0b684a168971b0e3222e84a230312d40896cfd037fc4c40c2c99b0c1de7e27e0627e2e63b8e0a1fea32ec4656653a1621ef54b576992b6819c69f0f58cb0e4683)))))
(br 72
(br 144
(br 140
(k 6 12 0x27c250b32c84cece747d1315e32d3e56857a470926b134ed665bcdc59a2e8993b859fa87b8c8d91b2ed3b32e12c715a1bcb74ad2a4accb638e725d3e56d1320d231ea73cad174ed66ff)
(br 70
(k 7 10 0x4588bb4a9489b3c9d91d89a56b34fc67867a7d035795a17ccb204a75293b44c67a265127689c5d66d31a67188b34c935290328ce34b89da57092224eda749c6c49a2673a2d2559c3c819161458621e8bbd47ac4c8dbfcc71719ac2566166511f48b2174331d4f23)
(br 60
(k 6 11 0xcb206b490319f9123e4d94f534091714b03948ad14a67abca79b8cf71b4c85926819fe639c67a88b28cc72ec4b9129326c46d36cf38f230f206116c32ed4a44c9b578819027f9dd4ee7)
(k 7 11 0x13eb32a28d8bb22d070f1032ce9e719de5145986e2609749ab49dacc65a7e6e2063ed31ee5dd5e5d9962770323b1343c28bfd66e7165848cf459091671b44c5193e1458630d97234b859c6c4f96689b8cef15a67cdc24e6e29d4712737166e30d8a738c67acc9ba9945a640cb8bfcc746c85a36136a72de0643d0344d667a90363945cf69))))
(br 132
(br 105
(k 7 9 0x24646d9e30e569f15f1708956891a3c8332d4a0da9f25d4f03111ada625d9694ecaeb0b3d09245a773145d4aef12e71839cbcf640ca7c6d0f44c1dc8c95a37174f88dc4c7ba6e8dcac4ee6eabc5d9eb3)
(br 130
(k 6 10 0x5848b88d59d4446d664be064dddf3d22e91a061a63739056a17712291f18e71a7685adcaaa9c6188b41accdb310b38195115f3789a1631b374f63735)
(k 7 14 0x1652771d16640ca2214c72e6e3354444f9554d47628865946752647b2346327e062e62e0639aa6418b0d669725632ce38b9231972b46c9a92353a268d26e50dfe835989347c41b2d3b63c64679112ed8e38e2e23aa32edde4dd2f48c7aa232b2ba9cced670f)))
(br 126
(k 7 12 0x40e62a89e4f70ce3bc91c0d0627294c0d2b3c93f0f23a3be268591f30caf4ed138199e5549dcde2ed30b7186b32164c6aa9f9587d43d254a6068f8af1a64e5671d49e2ee713b2bdde11f0b8ba267192548d3747d132662b63e8589729e473181c1491a7689923264b74ed132545da7e5623ab3226af2de2f19)
(br 156
(k 7 11 0xc315f1725e4c62e61c0caaa2f0b474b88f51668d838c381a2f231668092b858b32630b41e2e6389dc5d2946d2381b9c8593b948bb22eb340cd380a3a7ac3c9591b8384acae164c50b8bc64295ce42e0649471c5c4051a73accef31e7642cef34e4e43c408a5ae95b9ac6dea4d447bbc8dc0d8705)
(k 7 10 0x46c23ec381ca41460677c44a991b88aa2958ef111b1c0d5141c3c5b846eab2b203354f92b4d566166899134da0f110513b8514da57251135989b2be0e9fa872981b9c475ee87955053014453e2945553f017782babc4b95ac315e9f2647b13eb30b215c8fcf65252c419662240a9606d3)))))
(br 144
(br 60
(br 82
(k 7 10 0x22c5fb4ccb2769590340516659cc7e8d348e0687ca43bd2e0e69523aef699134acbb7389339cf587a031b1462de5639d2b2eccb4abfc6199626cad30d165797e136e732d763d4419eb2917e2b63ea7a575317e8bcdda681)
(k 7 12 0x31cbb12e39d8e71a6c7190338d6e5d9de40cbb48d8ea31fe3fd9e10263a6c3b9ceff464873d5321f44dc7445bd50946a9c22c811dd2e30c619c6974a9031871d44846c0461c759eaf12e22c872ec9b4c8a36187ab1d9ead))
(br 76
(k 7 11 0x4ac69a6c871044dc75372fc8e8e78c9133fe5a859549191d5984dacca38c820ce6b39692d08b69936ad0f6bb07fa0c9720696a34e6b32fcc30918e2064ba1f69234c753903136a35f83daea0fd1d4191a4fbfc4451346473c3d1b234bef522631d1a5fa6d6685)
(br 64
(k 7 10 0x44c30caa30976951a6ad11230c49a24aaaf2ca73857994aaa51361cf390fa9f5789f227354695326c5f9664d93e44ce75d994a1a4a8d529b42f849986e72bd2a15ea5c04ad43c9f8cf9aa5a95bd44b93646cff43d1359c751a85)
(br 68
(k 7 12 0xc725aff44c4d9cf1d0622cca2af1a61a7412aa9457b420b74b926b321e8ea8c598bfa0a944988b2dcc321c62ad2a8af15ecf216878cf95a3ab70ca46a829f2b4c309039a2d3634c39d6e61a5c46a7c935987aa5ab72fd4628a38e128315d8b88771a367fa7d5e6d0ea1bc1ff2f59a5ca32b5861669715ebf39d2612f578e4969d53e85)
(k 6 8 0xbb2cc2d12e59cb4438719b54647467c25663ea347e8a32ecda21c9517e24c83289134b9b68240ca35751aa5)))))
(br 126
(br 64
(k 7 13 0x32d4a8b22eaf166658cb458935d98644c8ba270557a0c1075da7ca595a2e4fd171fe0c5326191652cad66578c722eaf4c4a730e06e728a4c4cf569761ee8ba6d6653889bbc22e63034ad1752b4c85a3a32cff26d6653836c0d2b529231cf1d43d29052474becc53945cc32d5ca5c8189b33d5a33d7233d5e15e65bbc26e6280c0c57c5d4a79)
(br 74
(k 7 13 0x14171976b725a44acc1a65a31c43a5e62b928228cc7256e35b84da256612363cc5761772d1660b796a0d2f315c95e512562ce4a2cc479fe63c14511e6623fcc7166618468271a5a54cd35d9c45994a1672d4c90343c95a069dcb57229c87986b931cf301)
(k 7 13 0xbb2e422cef5054a79166262ef3c8879453144882a9452865a24a34120644d1d42da68c91973cc50118d74538934044a50177a06791254a5690a0c244c8596a33514c8779e5125921e73820add414490307d28929809e49d99673a3e4c6068b9c54a6d)))
(br 132
(br 54
(k 7 14 0x4ac4798e110925554b3125a34d2a52c0438d6e3c861a8c4153b39acd1a09f45da65f8834f60b3121e4ada65fd148d4e443dde59a0b41529c43fc27d46e34dcc75b89f0d2611c48d1366191b11598aa9374fc455e8918663843a0c164fa9f4d48d13e446be4c62e67cb52e38ca33bc88a824face1eb9)
(br 74
(k 6 10 0x9759a2498a6429ca52eda62dcb30b728a25065c84dadca521d2e550835b93b2321cd1a9934caf599722bc3e9c496a1eb94b984308619445b8ef528468214a3a94631d765126662186972960279)
(br 154
(k 5 9 0x282544f28d246b904b8975997e5d97261a895d17e16648c3b03c69845fa166299)
(k 7 11 0x8351a24aa90f38a944c5463bd4a579e42fc551e63a24cb327cc7a084ba46a51de4fa5685a2a324b4599453aa64ad09359839acd32851e459a025a491d14c23cc0ca08750bfa2a64c2c7c2964288e24c49f10699188779dcb30935987112d4634c59d054a56a24b920246662992a8a5115514044062e8b1260c7315293251bbccf11a22b1cf35d))))
(k 7 12 0x10310363a2e18e61a06975ca6c3690577a2eaf23a47531406ba3697213671adcbb2e52aa318643c69a7d763bc8ba7cbb5784d89b4f99e88a2425551405fe39a22992bc1b512c313e404a0a548d51536579862c2997aa056685))))))
(br 86
(br 97
(br 72
(br 130
(k 6 10 0x28bfce347c8f8e72371f9fb1c2168a44d23288958a92952bbc7791b4a6264dc0c1dcca41c48ea3454e4a244c341d91b63cd4596269189b9ac7f818771fe36b3)
(br 115
(k 6 10 0xaca5434c547c8a8aa50a1bc91bf52a41d0da2845c344dc0c9ba3ef931e2a5107786a061fd56a512b549096395125715405f2cf0d622b073fd0195929819454550918e26b3)
(k 7 13 0x7711545a3494bbca90fe8f9de2cc8d3bd3581aac3befa429373be0610e51294a895181accef20c8b4690d0ca28a2cb32162951659bbc21d0aa950c8c4ad0e3188555942948930de57c5da2765909237ea14428771feaf41a544a8f98f9164986526d4315288a146c498ff4194294c4c955993720d2b26b132a441a559f191fa85a1a81855a54634a512212ef23e9522d035288da559ed3)))
(br 84
(br 130
(k 6 9 0x24c869eb0720ec70c22348284d0438d0d28ea2849122a30d107230b65c54124c6e8aa121a8fa3701)
(br 80
(k 7 11 0x83a1c848facf234718be21b4528895c351326f0967906850b3a8851a2a1244c89a1e42f51239088148467cd6123e835c25fa4d444a02819ff213f5070b65453739c8648da70d2264ad1b9b88191c268a75)
(k 7 10 0x14110f0347c9cbd44091d2a2f5289210ff7a9442bb217aa0507190ea1026b42d1a5148510a812e47bbd516bf1712f945204514a3214051223f1367b4c46e0e918448a2acceb5f23a1ff1da292a7e94682213390cf84cd545256555f222e461d59e44d8483a462871d13709224eb414091f09b3aacc891a695b3e02e7)))
(br 60
(br 144
(k 6 10 0x33c5f8f9819d42fcc64693650a1434cd205aab98a3a84a54949c648d56818f7206ab2866f150ef5095340d1b698575f93647c69a850355a94679238a93516595c65fe12b2b8188d34c69cde26f5)
(br 138
(k 6 9 0x12b22695a6f031534d52a4145fc1d3381cc45466a1139a8e4a545a84779694670223eef4aca122644e1303466e24d44597e69c0e6281)
(k 7 12 0x40c309641893e10ccf31e0f3529a1d4c295085518ab6386340d4a1eac767a044f91f63a064d60277ce4b887598931188c717e91942a0c1c4db3caba068fcc66a40c9acc440c85559cf0714463b3c2f9dea5408af2326118e95a074147c638e795a073111f73c052a14422d4a39e6aaacc49aa85f2fd)))
(br 66
(br 80
(k 6 11 0x57483cd43aa6a59d0469a044681c92443a530d0c51628a4916d3e0e5f22db454d50940c545283b8e475156319a92922684d15027cbf4418a51ee338eef54251b21)
(k 7 12 0x9541430c24318319557e255563fc844a95b5591a898a2c4d03698878c93126261103a290339cd398da447486ca6c28d0d29897ea1c662a26e651cf192fcd3294cf19e8d09b41ca5739a64689bc1d57418489b936ab23256e462943faae6e89a364281))
(k 7 13 0x311cf010ea26d02638a3204952348615673a056618cab4480f66a7aa8a8128aa14ad9e82847afc46a522566289216638d32ac921464d96c933a9c634c932bc8d2ac94a6a9190398b9d1681414868558a30d4a495c850545a862a61095248c22352340c6b9238fb4c9591659b9c2ae064995e47d03698bb20e95a2dce494080e66a8b15b5788d10443a050905f40a95014592542fd)))))
(br 99
(br 129
(k 6 11 0xb73fc6b27687b8ca30b93e56e4f88325e0a23698d0d2b73a6c829157388dd0c99cadfe204851413cc851504e51a3d9ba45ea03cd04870725cb32241de3f30897489068d26e59b9e12ab)
(k 7 13 0x3fc4d923ab9eacf13b8cadc4690f0d6ff40656e71cea312b20d05679054c97e33c8a8ff9199f2b172bf1323fe56b373aec50cb64248ea46461e51d26243e42a891a7eb5c4a88cc8676ff2ae544aa1ccce8f9311de59cee3691429313fcb3425ce43c87846c5521425672b2a64649b4091a598a998cb34894f1b7aaac9091519f217a88547e4647c424d29927c8b93ef582a825f96ee3))
(br 103
(br 89
(br 72
(k 7 13 0x3d45da6f1943c8cc8c8ccac4189b878b2cdd0f899c63982fbd4771093b9065b9189ba4c87a2680cee368d0d24dc835b9214d53720d260927f15c8346a843f8ce1fc9da350a11b093e54243cf741d097aaac7a89dc26364843bcee1e15c84d5c1fe6e80cee2e0517bbd4af2dc4696f3b45e26d31019d87720c8f9189ca2af5475019589ad1433c54276819ac2626e7)
(k 7 11 0x1090e730aec9d232242af7e852bf5214293a89212399150e74dc246991b8aabcc2136471a64d9bc73aac7aa0d3a5287eaac45536e70fd57b4d0f4842084dc24f59aaba8d42a042a8e72352613540b9c8548536a91463f8832bc9b21e2354a33c850a43c42c54516269b2bd3a39ca2abd52204899844de268da42af0fe3fc7ac34c26929612a1))
(k 7 11 0x4ac46e6a8b922e721ee312a45c9fbe4e748aac8b89586848a550571882aa4245ea57a55a6b721e21cf21ea9d424af2954250d27136e746457c24b94087ac55193fc9cc3426cd32ae5643e27214152a20f1b12b8a9fb190832533346d22909430f7c8909e415e26d312254d367ca845ca4695a3a80b9d52bb))
(br 105
(br 91
(k 7 12 0x3d501284610af4c60629566fd0891e66280c243cc548a91f3d4af30a0295145449430d2ca0a2892a87a94315424ab3094b26e86a548b2ad291dcf321076989294151721a8190353a951601242dc632976832ac7f09d449dd2a1fd171070344ce721a7759a448288b9ad5e20dea4ad224584046eaf3d4a285186c84914488324566a9)
(k 6 9 0x12b06f9dc5c51c2c48cde294af8b916991173b85f225162064c616adc550293091918b37388b1170b16622a7586b9d4a2549d92a8505f45a84e755850a2a86b5c8da76ef498eebb))
(k 7 11 0xe326a7e8859f2912daac778b70ff2770b3bd4a5bc3cf216677a94909024e9f241d5293242b75088510b2110a90a54a11224290222d42f9242286568dbbd56bb1212f8a9598851fb5b11b234cd565b9724dc153217ca0b170f58ba4254c3dc60af718ab2f9728b05f90a050d2a616bf)))))
(br 95
(br 84
(k 6 9 0x12511a838a191aac24711559115da949a8a192877143353d51a18ce311f95a3a85a5c8ea6d4a4ad2549c508ce45d1448d2b83cb4eac3)
(k 7 11 0x83bbc4ad8655c0c2051663895aac972bcfa08b61bbd0d40cf230d0342c1d5864ca842d92f81a173136c546386d65a065591530cab4689b0c72b08bc2cae5d9decb52c2477a067c98e32c1aea17ca06c3264c73e92310161c0c98942f952bf44186d0be75020d76e763d14888c718c6d65c54f54c91f24e202877790b2028781b2d4a2856e9d))
(br 115
(br 101
(br 78
(k 6 12 0x13e4bd4c858fd919516791359cac4891a438ea276b39292a859364b5ea3f53952c5c48eaaa09362649b4b852ce4f259831d2339469430d)
(k 7 10 0x8dcacc745c3de8633a02858653e4fa47485c5d0d2568bacccf9ca44a8a26a196651551918cf072085224ba7c226633aace6a27cb325c136389d546a52464b96626d9e918b9430ca4da658f09091c266a4c6564c443a7e168f92b7c8f90cf48a349da3a95202a525e2efd))
(br 97
(br 84
(k 7 9 0xab203350b32025567a3418443a866a57c5da56872ae8233c439568305d43aee5a950ee5d8575590d4059ea521221e5633e26206919ed665592344d2b4189520c36922a2a1ca38395511f9ccad034743fdf20de6d83c6d3675)
(k 6 10 0x40ca30cf63a6c91883405032cd2e515762351b63c243e60e8f8f92942aa555195bf43b86b518f9558b32ac9b468c72cd0711b8189b7c8a186a03450da9a903093a9070f31d2062066a8ec252a91))
(k 7 11 0x12313249498d0d2b1fc9d81a6c4a90343e5616c7eaec7ea5b2b26d324449194348a227aa7491c251ab31092129f3e5224a8ac8c68f26d524ad17434a192a9d23a869099aaa62654c8687ca0d3b879ef2b12d8d89f12b234ce6a213238693948c834cc3c93a41cb657075d92b2341ee75a29079ca445544fc8e6b094b42d843d2b2d3de562052d5150f89aa48ba0e5dbf566cf)))
(br 85
(br 101
(k 7 10 0x1f4a3096a7e2a25c96c552a254ea6122a1334bcb51a3a94a4541288d24a5c77a8d2a790f226e9f12e813e881284328574752e614a94afd04ac2e7242d033be2a7e87b12a9721e1225428c0cb3339153bd094d47f9ea8d8b8318fe651140ab5b7e9de8ea545166a1edde2cc7cbdcfe339d41b93e2a3154b95e33a366e91)
(br 107
(br 150
(k 6 9 0x1350a14066a7d1faf9116751762d8513e49ac24c24c44acb650a0e617e8a79de51285013ca54418aa3e4fa45cf926688a1e59cac19ca22e91a144f3074a883a8438e465b20ceaa9)
(k 7 14 0x2471f2821358394a71ce63e50a1e3e491a368789b518890f246a13aaa431aca04b3548d422cc65083d06569545e2241d5f0923e9d8574465657a6608148a34ef1df1f13525522a1919114ed1f87c549ea3e3e471cae6efd))
(br 97
(br 150
(k 6 8 0x9f1fa2ecd441dfa811464d49aa84f2751028d12e41d4647451c7dfa9512b23e7d929ea1ec6f20d2a46d2347c51c1c839664dc0ceaa9)
(k 7 11 0x8b103232623bd23889e48f88b3a8794683ad5ca34ac248488d8890d8f95f1fc8d41c3dbbe064347c8ef1d68a84a8442e2aa2c449b88d59a3e57dde1d60f0391a4486945496062672b8888725ca2c1cf78f8a29eb2b167032061fc7559c6c359c71f9b899a8420909838d70347420f4fa8a8b112723894288bd646a923a38c9a41d1f8190b13e838cf4542542fd))
(k 7 11 0x18c7fa1e1845092a7baa44690987a45672b0b388a3e2a44690754a851f2be6e27c7fa0f2b09b41d52f945e5b1b3f422e0e22e2e45496bfd1114254917179b93728654c5e1ee30f22456647d2a8b9174250d4b51a7e8b0bd4a14453e21a84a853b4744ae3b1127d5323))))
(br 135
(br 103
(k 7 10 0x4ebd51f25e9dcac99846d42f983a261fc3b9e4a9a6c969f24bd428395aec3993e2a2f54b53624440bd4adcb5514451b63854a5c459069f95b8c7e9ea181aa9dca1bd52d4694323684a448a96e46a4a96a129d2aa92a8a84aa542b3)
(k 6 9 0x285090ea308aa4893b551113e4ef5d895bf49d59a948688b2c68a9fd1359adc918a9719361d60613afd206968774ea0d3222a3d52f035b88a9d49d22228f035bacc439114cb8d1ac7))
(br 80
(br 97
(br 150
(k 7 15 0x3f41aaa4949f23c9153697614d527d0a22a432d0e8b2dc8d1eca36b8a9116fd418f2678874f86d0f6ef5da544d8c22dcda4548abbd7640c91947092d2404f5544f3133e426cdb1b0f620c9b3692351c1d5275)
(k 7 11 0xa5254368e257d298aa2c848b73e8849ad1a3dc868430921247c54ea9112a20ca222c951dd9e49c7acad0347d1b3aaa433c8a16729434ea5343e4ce7b8f2ef2362a1c448a36125043fe4a88d4419c4fe9b0946ceb455484ad44a8a9a510353e89f4aa1c45a0729425fb23))
(br 103
(k 7 12 0x7fa0c7ba4488a6a2dc54a7e1245c46a7e2ae313a515138a9528090d4551702148cd612b311727cf96588b9f28340446a7dc63a8f913e7c9fd7613a8d1d4bb598b30ce41d7695135898b77190708f4f3dd667554cb44b9520e30965837a751526b0908d3aaa56644cf72130722683a7d7723)
(k 7 11 0x22a9f3e5172a44d6124ae2a26636b311546c84acd3e52977231324ac3d9168ba7dc64ac4acda9927d66255772d1664b8832ee2a25ca29065d9ae3ac8d4a40c3fd14778fe8bc2444d2b8bbf4338fa21c75265178a92b434b4cd61226b6126b51425fb230818487c9862a3c86d3acb53ecb)))
(br 75
(br 150
(k 7 11 0x14d28c89a46e346c9aa644241953a99599034d841c5d1f06b8d8738ba7dc6c71fa2744e8e481234fd43861445313d62e45535544614cb2c256563d44fbf5013e59609f7cd45353f47ea048d1522a6370171b3c598fe679524d41862a9f07ea93e94110e614442b9022dc693f4c2830cb30a7c838790f33589a3e2a63681c052ac3)
(k 7 10 0x14b114548d89d22d32c733cf50e354a1a7ca2a29a256a2a9515158887f14b2921e06425357ab0c446065461a8b91b4888d28b1107f8189f85a1a89d462a095a89fc98957266570b8483c8e248a7c3ca0467a344a971819de7ca2e4ea95facb))
(k 6 10 0x4ac4088b41d0922af548acc9691159b5c419169d8839dd2d11148a65663fe06c71024f941458515483392554c0d2227e2294b0ca0a2a2c28b7e89c9667ea7d2216494a455144448a230d3f53acb))))))))))))
(br 103
(br 86
(br 124
(br 125
(br 138
(k 7 14 0x1c649b045ba4473a0440891206b221ec139caf8e95315faaa873328f2b28ea9c7dea51dd685a0c6399a24d82465ea7595ea70f29694747dd64b51b8e8b39dc044b5d66684b2bd6e1d6b72bcdc5b87507a81aa8ca9a947286a396f012065a18e204a6c12451ab9)
(br 122
(k 6 10 0x5c523392664db04998834ce0b1f2726444db043fd465a4b551276630f0a7a885ba459a5086325463a0d831918e958b716f431763cd461e545531294d97743182932ce0e2ccc78ca7f21)
(k 7 13 0xeb1947c6392626e3612f4312ab7202608c111a6e1e0c13ad56332d096c1e428d9261d6333516d96a7212aa9214794d5392888fb35394883fe86b6a6b2d8084d60294a672d1269aa665ba6f654ee4204693234156865493746a142a65aaaad23fe327560c749693a59463cb5d615f6909b7395f391365a6da5bcb63b05)))
(br 115
(k 7 11 0x7ad5c8ea444dc3c18f5b2e63e45421d229d10eb92ac8195aec4787ea0e3e4e51983a2a49d354550d2a4b4a6c8aa447f95b0c8ea622e41ca32cd26d564cc4899a98a3a770da3c8634892b3fa3c4092298a6d871b)
(br 130
(k 7 10 0x4b456e628ec5c31d371f23e55863c1d4b0e38f88f8baad862631f1423d5564a43cc3507075dccc2cd2249ca90d2216b2c12724ce5aa12529ca6a916186f202af1772d4de3b1b1079385d2375949c9ea6b1f4c5870b09d93854e5a8da6e862b73142c61c6dc629c5465b171871b075639865bc9e6eeb)
(br 135
(k 7 12 0x17c31e5a86a3a9b1cc26e3e428ee50c2c9391d266f53fcf2558839538f8f596ccc435ea4d8f57fcad06bb0bb8f83c90e4b9434328c934d87324d4e47c47e86566570d256ff1273741bac4c53624dfe4894226c42b35274ed151024e9225b95b7fbd656b3)
(br 140
(k 7 13 0x4cc5bbac47c9b4aca7758af599468d1024d8b32628ecb4d2134bb2dcc7305158f91b2cd262561e667173fdeaab0eb30c96933869cb5b2f8ab2cc90a2a60922c39ba848b9fe72a428a81e4af2462e2ae0ec39988f94b1835b4ae2ef559497c5495cd5552ca9abfdd63051f485313961683)
(br 150
(k 7 12 0x2d91735caca3a9e98c6c7f9379097228f1b0eb1f38c9380bac1e4fe7e83aa6cb72891723f3524c41e668da56ff2de422ea5bc5c469fa8b96e4dc85023fd1f41ce531c31c638e53659c6e0224d1b1fe838ff719fc4557275a351f0c78d8eb8f8868e60e5662e9b60aac5a4bb939690a1c0636e57f87914fba95986a6cacaa5864ad1f4dc9cab293c35d647c999d70d0835d8834da4f075b49490d93c5deaa1)
(k 6 8 0x3d45bb8cc34d4b346c959d661a37150ff718ff959d6484544fe5bbd62e15c4566aeb30e3e47c59cee36ab)))))))
(br 130
(br 114
(br 133
(k 6 10 0x286c312f59626a11459f8a9aee4e2ee12518911067761a2f1f073a79452ec9b28ac38fa0e2ec3bca626519c6af)
(br 97
(k 6 11 0x48c4d8ab96c5c54aa61a48f609271b2bc2eca2c042d8a928cc431c8d41b048d976639654d9a6699687fd2d5e52c4c26d1728b0d4a537899278d9c61225d48d8f1f)
(k 7 13 0x14347d77332962852d559075dc8c27eaeb29237fa121a63e57b8c5993950cd241d1a14ab39393747e131b11a1bd462531b2bd66284408adcb54231d064b8de6926618f739a834b0441b1e5a8d1826395b1865a9f4d9a61fa6f28450a3e48d4352d3f34eca03a9ba99a4548fe43cbd7713)))
(br 134
(br 96
(k 7 13 0x47483885559078fb0c3d51d4d956d312d5597723063a0e9bd151f295862be3a53c6c49d4a25493a7c81a2c2c498348ee53a6e86294932ac812a28d9bbac93ad2113274d47a90134cb6c225ad32a51d42d35234a59c981948852463f97430cbaf513626d26919a44288506a96a313)
(k 7 12 0x137610fa7ad442bf95289133acd30108d2269b2ad420eab3408d22047f9a6028513e3d42a3134da325b897859d44d91b599a5422ff610b3208bb939fe7ace4979ce5c52349d665b8af20e174540a743a875234fa26cc30b38dcdc9688127296d670204a3ad64128a287d16a313508c4cb45da0459a174554602a9))
(br 139
(br 64
(k 6 10 0xfd047a6f1984d34b083add582306124262b3509b71a4638dd689a1642dcf311c63ac57c4c93b990b2971373ce4919619ba0e2a6e334e6223e9b3ae272d)
(br 84
(k 6 9 0x11d4c52d47ce311d619fe2729b989d65f25a0fec3ad9d73727256ee68fa6226c50a6f7347ea252d5b96c4c63a1671a3701)
(k 7 11 0xc798a73130a2455391ceb3489372269f60850a747a9752758e9113644d3ec13f48b710af599272269b464b742d4228689a7d824e51b809b40758e45662808392b2851571526f0942d425648aa3473a36b348896cdd1f44c9b20e9b84db1e269f60cd44283d46998985014e4fd3c834aad0b26c2962a9cb0d220c741bad0b2163fd869b34d8295)))
(br 154
(br 79
(k 7 10 0x2bc9bcc4c4c04988719eac7289e43f8308db596191b1364191b1348d2763a8448dd62ac93a3e162bd378d835d2d1b20e20d4b63a6c7abad0b89b044b424b06f2424ab1672342cea25ac1628b8c25274c412d5373a5b133ae2a0f32d22675c560281)
(br 99
(k 7 10 0x4044db04a918221d52a1040901ada6cbb898f538dd72f23e23e9b60a12424c12ad424b5ea8d11f23f313c8870f29b3acab609574889b2a45187942536750c248d0a54a3542c323e99a366186b2f6830c61ae96c30f296a36a5a6e26e7)
(k 7 12 0x39c7e94596a120f315137093f5ce8122a2391a3f84984a849caa228457c6ee61031345440c9dce9114546ce32850e254a14992244c9ea8a989fe87288c3212544931b10e98b8c55c50dc586ff3a84de12c33ac7d24496c051a2632f1830b0c559976e724e8fa630123502a9)))
(br 159
(br 84
(k 7 12 0xc321c2ce36759f73710e3aa6c31946699c6a702e9c7592caff2755e15f192e7394cd6550a620fa60d64ff2de5b1323e22639969d657a73010d65153953885abc3ecb51f899531233980885c7c96c4e6281)
(k 7 11 0x1272272d0a9c4ca2c6d02af26cb70d24d91aa124e3391e4bd373b96e91212e709130626136c114e8996e9111a508834e88726c8d2dd2245b898524e4d986c110e9109fb6a325ba84da10a9b30c4d8d2791365ba44fd4a8999fa4de128cbecff16671c6c509fe75c8c234c60c777ac8fb2b6fd09f2da6ca1236a69792d91c4d02c7))
(k 7 11 0x914c448a6260c4ca71223fd36629fa46875936c11764ea448b7130a3ac3ca6d82315220bb6d509b47d9861fe9b3c922951762465b2ed86758285012ea1c3ba02989d536a90918d8109fb135d88f758c53f5295152d2a5f6558ff267314244bd4b96a625ecfd9cc4d3681))))))
(br 142
(br 144
(br 150
(k 7 12 0xfd1e409c7f95cf24fd8222552511f72942415cf2548550eb7ede44f92a216ea7913ed8b043349ba9aa4a2750af7d83ba0c932a68a48c63becf534cfe17649bec8d26c3986dbab4d2a3d4848f37555a644045c89b25c8d63967653a8a1936c72cc8913efd429a61ff617a86395c12e791beea9b13f18415ebf013c912b734c5e501b0bf52a69)
(br 70
(k 7 11 0xa594355c8c9983b95489246ca1d76554a4c8591b42e027e8b338d371cc109721e5664f9525bd95f6af2128089b2cca7a6f134ada6226fd2ce462bcc127c772de42acc912a487936c77dcec2ccf23ed8e428b326ec734c821e4519a6b331cc224689acd22f5)
(k 7 12 0x15e1b5ea991664a8b3132d33b9652a526132d31cc34a0d5e24d7d42994428c1878b31662cd126086554d943dcdf3b31df60c79d9a418c9b48a14c124d5611b3ba5460a0c598e691699443a92e879094048521323202314eed30d21a4c72b86927d4afb9d91529438d2a990ff4c85ba554a4fbed5e2247e945293140be9527c9b289d42e5fa4353693855acd5d2ba9f699a47fa1e295a694a6e62a65ea79)))
(br 128
(br 150
(k 7 11 0xd328a2656625ca2ad3473fcb49d6b72ad2b2b10a3f485454da1ce791fa4d9d42a6b72acf27e9a52ac713f2a72b1c92b31cc34caa458df63ae863ee7631d459592b1729f2cc39a76a2aae750f25498e55a66c335)
(k 7 12 0x52ced1f1c6fd2ba9aa8a12a9926a84a8a7edf4ca2544ad1c57a3f353c85bceed21e50930484c3491212a946b4c2cd5e4de768f8b72acb31a64185759abd1f959a563bec1d513418c714a911fa4890954df4ca254c8d1ca511e5c8ab52cd50d3c85ccd4608799aa545caa484c351ae7))
(br 96
(k 7 13 0x27c5653f2d1e48c926176419f6859d661958d314e41aac933acfb4f89334cfb5487db8ceb30d8e750226517bb4d0f106fb4253e053154aa94899132e48a3ec7fd74919ff356390917594a161a2bc24a4d521c62b1ac41bec3bbac8aa6d2a8d)
(br 152
(k 7 13 0x44b344cbf4794b469a149d19a7e9320ea590eb353c9073f4ff3d4fb46c34c550f48acc7e83a94c7ea2b712c8489a6ba264fd9ab1c4b84d9d4f21353cd762a428790fecd3f47392d13618b9cf27522a2ce322e4b334ceb9693f7e9a4c22ec450ab63a2a959a522950fb3089b34c9362a7a4e88526c73a4c970b61449b7392e49984eaa9)
(k 7 12 0x1712e2a52e239ec20f78cd14d32b13b3b9567392645509418774249192bbaaacb724cd21b4731dc7d8abb891369944739353f8e742506399941de767a9ce795293f4241fe2a7ea12591fe7e89bc56e33546acc39d8a4dcee3f84d2e4ff46aa47d9075f63e44d0911f7d9eb1943cff3489dbece723f093d51ac7)))))
(br 148
(br 64
(br 114
(k 7 11 0xc128c7a851bd62618ec32ec4d9fa492dca1c2d071914644d014ad314dc3c7f8ffad93b80842b0e6e539232b6c37aaac4194e9b94542cab91362a449b15ea9a16cd4c447d2d89a16c38087729c95b8dead3)
(br 134
(k 7 11 0xc132a1f4286fa96b348b350e76692b9ba4e9192d8997315161a187ea5a49ac90744c55cdd01668e7182d348d5543d72851393c88d9b87e9e4c1918a122a9cc1ca7bf5a6a50d39198641ce313596c4d3616e3dd6661a84615a721958854e48b9e556f5)
(br 139
(k 6 9 0x202c52af152969b91f39e4687a32fd19a335fe7ecb4418739ae46242484d74b26e267191595891121919e49d2472d3dd56f5)
(k 7 13 0x4044053671b142ae46878b97dbf487a5a4b441c4df67ec5418cc30b673a6d198989b71907558791133393a831cce37dbd49690f34d0190844e433510f90a272d6291b0838ccad37095b4d53464e7898ab9bc1c4ecae4dd4afb8a87de4441c1c62c650f7e8fb3f495c54486570726a4ae2a9392b48cfb236720ff3596833c8c2bbeca7b4d2790c4deab3))))
(br 114
(k 7 11 0x7e9a62de1e9130442dff5518242e768f93b808b37a9e439896a0dee3f4f525c8fb4d0f42e424ecff2bd1f22a2ce26f5488af2269d91f15f3b699577d03bc4da655cb6029922631caf448b31e4435fe3fe260947fcb483810c31c737558a39194f47da6f590859c4c71a6e5994efd2467ebfc898c5286b3919a6f548890845adbfd1360857a768fa3685b4cab25a939379dc3e028d)
(br 99
(k 6 10 0x1233513583b3461c349689b62bf41a5f6335427ec54246424b466e5aff869132153b4b4a794f89bee2a1f7217e8592562cc5419ea32d06b509562269a9fe554b53f7dc85ea8d)
(br 89
(k 7 11 0xcd22a2ac7eb4ca21dcaf32986910a3288820d33b0daf548986791fe34d9a25e7f24cfb15c0ed56838a8d31064db3437a152186a84369213085da0cf24e8af1e4e720cad85bc8506f548a648680ec05393c90d26a136a1869862a1e5fa4543ee2a5515e15e2b6d02fcecf250a94698a12265b919077d956f59093908328caf13089bd4af24e42c52864dd2383a3287bf49593b9b9f63dd1b89c55228d)
(k 4 6 0x13325a87a6d0b2022e582d320ebb)))))
(br 154
(br 64
(br 115
(k 7 11 0x145183073ec9c982257132276196a62f50cd15266bdec2b8c347a8b49d66241cf5466e30924e848791ca2e48c2ee4765b087da178d98bf48fa6e176245672b26cb38b3a78c5a9c4dee2f71b44c55e8b2b1673b0a398d4e0e262b0a6eb322641a5ac77dc548987f31e72153458690b2771f3edfa26cae9a661cac5093795c4c9895efb8a8b0c4c30d13549f4b911589c265b01)
(br 133
(k 6 9 0x53c57c4c729177ed5486a42ac915509078fc8c608a2abd8a72a2a50a131922a2a6ca59d079d8fd8f942fb)
(br 145
(k 7 11 0x3acb32261d5fa848fd8a8a1bf4ff1d70d15707aba14849133f463beec23fcaac251741e432d2c230c5d98e61a2f617ea628cc7ca298210683acdf61aca329c9f1ef3b6988b9ee838cec30ea9f558c55c4245665195675c851af50ea34c397a93711af78aa12a1)
(k 7 11 0x8d21b2d2424847596a02a109b0c65723642fb12d618914694284c644f9865e5154265a3123fd872b21242506eb11e3feb699a77138c8e326e1c6ebc4a343f5074265a08f969fa757aa02c35588acad3346d1338d3b47c52d3b9bc05a717))))
(br 76
(k 7 13 0x4db4cfb21a335fa5ca125b2bc932322a58a212cd7a861c8d1f7ea2b310774b9372e5a647cf5558fb172554b72d0ea12ecd4f8e372966f59187724c91956c37f8fb22a8cabe17211a66192626caf7291f6387f8f591a34ab34cfb59a448989dc5da68f8fb96c0466836b355e23d76242af5986d3f92e0fc4d8cd91987073fc8d4058ea1)
(br 70
(br 96
(k 5 10 0x10b434ab18644d363589f858c755c1c86bfceb21a314eb4f95309137509a6559cf01)
(k 7 13 0x41c1fb177a9e486c2402a2bf12411fe314c72adea513c9532115e42d2a8493e5450a1a67710d5ca5457a7c5595e7faccf238cc33ed530110d429150d6a30d62d906559fe8559889bd50d4542a3071feb30963851a12c354a841ae464dcff61850c8c2766b328e5559f7372471b3d4909f6277233ecab28bfd665c84d3fc8fb14899f6f539c2a7237dc558e91))
(k 7 10 0x144e734c2d3153d52a48c7aaacfb22ae740566911375589f6986d22a9573b043f50b6990b7d8ee2cd15435210a2b2bd4c591866a549f156b3305ce7910a4d9232a6ab72885b0469b0c9b4f89b1a683246454ae559fd66a1))))
(br 166
(br 76
(k 7 12 0x39445613372130f46444e42849157bcb48993196a2af527a20ecd908bb3ddca4b49d92a31e4259bee2a47ce584919212a1868d317659a8455cc446a32917ac8c28632809330e5a9cecaf30e427aa6228455942c32355311372c065aff2422a67a256af1422be429f45e2a20d23868d34ed1f2bdcb0b)
(k 7 11 0x22e791363fe8a2ac59c3dcb010cd8b87a91b234050b72c2443e5630444ee2b30fb95a54ac8697bb964620f3748d0f3ac87c050b8bc549d94522a9585a2e7f9231422ae1e69915cb2125690a6e182f54251f4062e858425764b9a6a121260bd6470d))
(k 7 11 0xf78a9eb2318a7a8e7102832e491accb491a954062b2b19a4f5fa28450a7caa96d5567281202aaa562b170f5879a634e16276fd2871528b0991b9473a8a2141b5ce51808bb46c2bdce87a6e75c5c69c2c5da2a9ec8d430d)))))))
(br 98
(br 130
(br 99
(k 7 9 0x8ebed131d6999337da269b136a313a488912354613b1311d4dc7d117d88d13f89bd5d6a725a1d5363c51a12d7aa053a5c4899f6f54444e9f6e748acc1edc6598877d860a2284bece3079474b625f3953dcf134d93738dd6a9)
(br 139
(br 84
(k 7 12 0x3c44b4da9f4c449c74759ce26e3a3391d618cb23678b0c78a6c9d4f9742cd5e30d134dcb37390b26e3e718e713e8f274654047938d9643c69a7ccb39e22a51ce2272d46cca30d1d7f888c2498cb5c67e89bcb51139d1f789d45289cd349d4b66227c739c739406264bcaf759fe81)
(k 7 14 0x10732c404f24452265b0c32e6e83abcb712242d466083b936c12451f38d115293a41c41922ff1d6f12755e9508365936478ee1b491454fd61826d231b08365a74f157a7c9e91a3fcc33d47891b09448f14b4af3c8e77e8e7236f14c429513114e9112724ec4cd338c4ac6d22b31614e59620d361c685a6d6e12327116f53fcfd44d66155659d68327d1340444d123ba0e4dce55e81))
(br 159
(k 7 12 0x2bde27111a69b043d626859f6910f21eb394544255e529eb69368713fd463edfa3ed130671dca78d9097dabc29df693a3af5489ceb3139474b630c4d89ba396c89c763e3fc9bbed13888811030111d2884940a44859f64da7d5e34d1b30dcea9)
(k 7 11 0x11311af1202711ea469e44e6264f6363c6469115e2bde21842963691bc4e22461cecb1892a6d24e8d4b5824dd0b49c9bc4c73a231b48d229f27219d4fe367a0f106d3439d3e49e0248d75113e8c3424da28e809d48144e5aa9))))
(br 136
(br 120
(br 78
(k 5 8 0x1a69f24427d7243d2d5994a1952d54cac4f8a3a7d66518d269c5c578a92e8a71ea8325d02e5)
(k 7 13 0x47d251254f9cb35092495174ad5e1254a5c8e334ccb42cc32e552136b31ea2ceee859869113e4dae483a5692aa43ec9fc8d3e58c9b61935858830d24d9069f42e56a536857a04102a5368c248a8a9f12b2169f9aaa4fb4d09f9a56622c4855e890da914f89f161849726d00cc853f4f8ff8783f2b3094ecff95975533d15e27c9fb952b20475448e7136690ea9f5c8e515e3f07d849723949f1a9d5532d))
(br 105
(br 114
(k 6 9 0x55411fa2b34ca46e5aa929c29e1e2249d2cc9493aa789a46f51224e93628c89a6c935489b26e4e9ed1d42d2b5794f07)
(br 84
(k 7 10 0x9d38c4fada58c5ccad9b3517d43d9a46d2b848fb90cf44de121f73790a329f93b1d2368ca0e8490f26e83d56423341ed9afb9fd149b9ee8ea368984fa3aaabecb0c066a51cf7037019fa2e5947da7e572d)
(k 7 11 0x13d0fba3b351d4b496c04424b23699a4089b96cac9685b4c902102cd424a3c6d233509b7b92d7da364dcf51377dc26561941950a991ee1f5f680a452d9aa7c668b34cc9d2460e7b93f170b2388b34c859944268da3ad55224494515532d350208b5ca065b21)))
(br 115
(k 7 11 0x136af20e5c93a2753f2b0a54b58665c5ca71863ec652e63a2167a10ab996c844b536c719a4cc1f65b136593546d454d89985ce3b1b9abed01498b94052b46d86a92421eb212e8fb2467dc853f8e84da146d13690ae44d972a9968fb12da39953ab3)
(br 75
(k 7 12 0xe342c7acac485861729f27b21395eb232c658e2aa5a66549099e84eb1c9eaa67e5f4c712b71926a9554475525c9229f9a82e8e39ed552b091cdeaa22e9695a671d90bec6693e40899cfcff45d2b5494514ef572c6425e9b21c7d87b71a276d549131f661aa53256c57952c3202cb136e316e1ed52515134fbed032d)
(br 65
(k 7 10 0x72c4ccd30c3349d899c699bd49598eff42c4f965598cb85a46555c70f0b98a95e6254784895205479689513aa399a1a522b32324b53e59b1e7e10ab9085a3a6496a042131d59a466a4744f94e6b145a699a814f642fb)
(k 6 9 0x2bca523a5b8b94eb1c44e429a97d1c66d275729f1222467a244992963a26c936693f4e8a3a64811b65ab30f64dc4fcae7a1f66a27c3346a752665a51d2d109a2a5b352d231d37aac863aa9))))))
(br 142
(br 144
(br 70
(k 7 12 0x30475adcb92768d9c612aafa394a4a5137a91b49b4c54d4338dea89896c6e0e85c3c4a8c344e36202955c9292e24295eb91cd6663b9caaa761dcb996a16528c37390f38cff395ea25af565c8c4d9263fd4e1e46599c83578a52ba39cdc32c6ca18399aa4652ae4e34584dadcd3a9d8e29caf31ab938c734f8b6d3c404f26352297d74669535799696c6d66fb)
(br 82
(k 7 9 0x41bec2ea5c5cb9c48912225ea2a44ca45cf55066d95f67a9ce2cc4bbfc3ddcf1bb49447e87eb9c3f95daabed6639c99109599969145857a36fb34c3b8af4b84f739a755549948796629cb33f52626e14c8b2ebed5e9187f07a94a2dea2cc9d9ccb4c6cd2ae5ce79)
(br 58
(k 7 12 0x41c7911660955548f2fb31eca932027e91329cb97dcec899233ae1e18ea72cdf6698855cbd426c897da26719790e669a64795987db344aa26086da9b54982334855ccb4a289b8d883c6c65548919cc80b1d6610a48acc9aa6d72e7)
(k 7 10 0x38ccb2ca22dea9dc3c8d92f3288b17254b2c32bd6aa2dc4d8e73b3d4f2fb1ee2ccb97a8a949b4c8d89db4ccba38952e4b331e46e71161f723399861fe9b335520c425d1642984cd5c88499afb44d6f2d))))
(br 96
(k 7 10 0x3ec7dadc9f29c34cc73954e3ec97172d3549d434cf207a7513a711a53e32cd326ce3202fb1cd2a39cd312e4dbed52a51c62e53e63885c1ce32027da7cb889b5cb1c8a0cb5ca6c3b9ce4992b65a949991975abd2a3fdca8d)
(br 128
(k 7 11 0x57c5ca2cd54f13b5c94757cac9347c9b851a28b928aaf246564258e7ebec2cca5244c78a899294c77eb9c308953a895468234a24ace734a54f227c39eaeb32dd332d12b46cea4ec84cd4a298f2d212937d9454dcc74adce514aba3d1b1695ca36489d5a6a9)
(br 152
(k 7 12 0x28bdcfd3fc66922878fd63a5a166d3256e743cfd119419cec7b89142962b350e77b82ccf269c1e2a9c8ff2e46996e879865a31dfa9521e43d6e166659c70f3ab94658e78993934e0e132977e9d68789309b96a5dfea9)
(br 176
(k 6 9 0x11f31c85a562a49ab952b83b4c95907858697ea36e72ba1ceb920e5614b454566afb26e34dca9a8f7394a29cb094c8b722eb329cd299c64958fb84841a132b213173fcb25c55d4566a465ca8d)
(br 184
(k 7 11 0x1152123d27f690e6394fa4fcaa510e5949e49da3e659f613ab394994849ca5a4fd32cca062b30f2e54ec647e8e52a4cb4b91f28acb3d4937d93b3d44ac7c9369919739d44994e27284c8c32a4c8cbfd662770f11963bed6e691521ef59739073f5a64e61e26f09213357da948399624c52cad355753e5a4acc542e62f395749a9f649c256629c49c1c3bbece73d58e26ef7425ca8d)
(k 4 6 0xe51948d0d37ea167fc643c90f3fe32469f73d)))))))
(br 148
(br 114
(k 6 11 0xe387a32fd232f522696c044c8f18592122efd4050b3fc1f49d85bc55e202f143d133fcf553a04ae92b61a4e15d535e30b46c4ada71313689c3e0226ca3216b725aaf29dfe171488af90c4dea8d)
(br 89
(br 70
(k 6 9 0x2744ea05213c41cd137a92b7f99a831e2276ff2e52d334b30f13620f219a866c865b01063c4df62433d1cf153360e43e0227493a36f11239ac85fe4fcfb41c9c9471334dea91)
(k 7 11 0x262fd0798a9fa91404a6a5b214d4808f52425da685f2e4809b65a45ca9c3dfa2a6d36695b46457914be9398ba1efd24627278bd4db4d1a6cd4892b0ce496566f1ea33a1e65a26959e487a262bdf67fa0d3a8127a7e955454456ba9ec84fd7d8930d2cb879072969aa44834050f78986a5))
(br 99
(k 6 10 0x89a6cf143c11a814d93289bec418eb4c8e712d878457d92d73a044b8917da1e8d4dae47591f7d845bec9ca02eb40841bec8cc4d2343d1aa7119539c6a3)
(k 7 13 0x3fb9c87a5b5b1823d58669a943d52d4da16b7097619394986334c9cc4d3665a5a1d6f11e30126e96a32fd41abc4ddfa838fd96895a05ce7a887adc1a67da1eb94d8f120241bed2d5787e9e4f13d54e810f18090f15efb4050730d222dd0141d235c99a4e448c1dea8d0a778a1e2bc3bcedf64d906454fd65848c1cfd7aa96428b))))
(br 154
(br 70
(br 128
(k 6 11 0x45c8995e9094a32d3748982e71666189130cd328e2e1a73b49d0985bc4be8da428b30bad38b8b3166f124ec144c44ebb21215ce4865ab90b0c2de2425f68bbfceb)
(br 120
(k 7 10 0x2127da0c20d1620d02639673909532d3612a5920d5e2128352cacae90b408c315e8b8b8ff6388cc2495c1d1b3ec8ca1290bfd66911ea41c489064d8bf0b578ff53b94aba5a7a8af0e309172f58b85cbd5f6739960b63b93665abc579ceb928e169f)
(k 7 12 0x454849e43fe1220ce7669ca715848590b8a857bd4335ce335f715b0a0489891bdcfb8a8c73de32758c77a9fe4dc59ae48b87791d4612912722cdca338c71673951c5798652a7ce5388c71fe3fdea61acd321234facc858fb669ea7fa32af13e27d9aa54087bc2d0706b839f675cdc84a271b1cec718e54d47599caff48822ecd89bd461a1669a4696c1cff0e7a18ce96bed732114a34c9b839d6465fec1)))
(br 82
(k 6 11 0x3d442d5e7ab4c4890b0da7ad54cd908ff80bec216c10f742d1b90a2a6dae9074567a3ec513dc7966b9c5c4f2404931fe38dea85a3f5d368619ce80c5c4ee0284aa493146858ee499ce9f3d4faf1)
(br 64
(br 102
(k 5 6 0x25b213d47aa5c3d55e30d52e71ce28a5a8a8f2fb)
(br 150
(k 6 9 0x4da274520e486027f904a2b04899fe405322bc909fea93c45a4d0f1248ce30cff40513549f4f522a39c7dd5642608a793627e0e8fb9e02b9)
(k 7 11 0x98a4240482a9242af1e4b93d45c901858cb245f6918579fe918c89f2028cb2de2515ea15226e2f013fc60bd4858e724265809fe3fde245dea3ecff1feb38ca46ba6d0d3be8af01892301739f75d328e71eea91828a8fb3febaaf8c872a44126ba574cb22e859877148abc42d5e7390b8f9c665aa5e27d)))
(k 5 8 0xa920e1f602485ea49b4c48e128a96680bec0e69f5393b32d5272c6420c83c8c7dbfe42486032d))))
(br 82
(k 7 12 0x4c4aea26b31062bda61f71522af5918f742c34d3e2456715405ce0e7aec55e32b12298a121eb2310b409226592ae78a915809fa27c911d64da049525613e8198c55e3172023ee2a1ef0b2764a8fb0b2f591c547fc0531959151a67aa63230ff3d6a27ea730f15e9d8204df3b2bc838aa6238ca189b95c55eaf18b841c2d2343c2bcb947e16fb13b878b37dbfc1fb0b578779dbc6434d)
(k 6 12 0x72d44408e31f771204f53964715123312a42767ac8d0b9f866a449dbf4f54b62e3dcff3d6571922e31e5b012322a6d6172d34662e3f431e2683cb64610f3bceccb2a646cb5ff21)))))))
(br 102
(br 124
(br 89
(br 125
(k 6 10 0x202534e4838af95a5e8891d9dc84a388124d2d9bc54a2869c466e63a6a83a8e3fd5396c6c8ca2a8e93a26d264bd374ad3d4662251d2f4ad3d173217a9074f65b0f)
(k 7 12 0xb3112ae7fa2f2d22f3b2e663a0e2351124c919bc6cab922909379d8a9244969228d8dc64215368c9314b519444f212355468428569520e5baacac9025ba74a90ee8b8775ba6e570f28a2e54515257a5b37839554de2e7a90d136578965592d88c1c3dd0a8ac5c4450a45d370f958b7d9d37082106b69bc3e76404a2cec80a432d2444e94548a324dc4636d3))
(br 92
(br 105
(k 7 11 0x155858a7d5636a703bc6e9e9b3d45596399a164d6368791d2b69b4ce5b0709dc055e88a1e83915445ea4450143e5afb10e20d2d5b84b98c5b2347d93a83579075587720cc592d144b241a1cab0a23d4ca8685996a043290d7a90a4850d4b5ce889d48a9552ea35372b)
(k 7 12 0x11f2564193e23e730ee4fa0e1eeb0399aa1a8aa8a8891f11a9b23c850814da0ea190a53969572869b23ca77588385aac96a3a8a9ea878ab1114dcad1d2bce799873c75212428ed4d3325626e5b1511555c7c4b8cb113189a91a8b21e46a3a9aaac1bd228ea1e88839cea399695e2be029b3991d4450f26af5137349374ad1f2ddea2673f57c545793a41c9d27e9b29cb506fb))
(br 83
(k 7 9 0x2dca3106eb041b05d651c3c466163066e464498938cb1e36ab0c6e71ea31e3e7391a214a1936c12bce62348cb04b750d062a44d9524ab047aadc8d49bec3d5f683a161570729f3b8d8a7a3286c6d262544d5ca99234931118e8a980c6d5e3ed6ed3)
(br 77
(k 7 12 0x5b31bec96880902774b8714744360e8f98e8b9d5cec30ca1e5ca4fb044b50a2d82faa499255ce3d48526b0724cf7608752448d9869997c4ea0d0124d8eab07956e1e446162548b31c49a75f6b704b99a02254a38584b28f4f203171524a91a4c8e5242a2cad030769839a56591024ea0ca2c05f6af)
(k 7 12 0x32b04fb1f646d26418632a6660bf4f4eda63ac1fe5683a36990657390a9140586ab11e7d9193ed264d483b9c973fca32564cd1b47883257198f92b46caaccd392a295a672d83aad8642c13af54451f318ab41926fb09d3d5f6d35b829c7c464e79592b20d0155b0c47d8651c2c204ee242809bd3524e30d2b908ce8183b4c13d262034539a66112b723443a051941bed5e95)))))
(br 136
(br 80
(br 89
(k 7 11 0x11422c8a2447b20c8f192269192b14665a89fc4e86d4881541b4c106c3558791dc67499a624a34e8e911072b1365150b0143cf61347a9014da149320d3e5d09ab4d064ad29878349fd3e27c22c951525602810839a8e54ac9f48d0f3ecfe3ec48a2da61fd36a5)
(k 7 12 0x26c9f24a51a047d93e5953526d06ab12e699231c6c787863b8c2a4ba40b4e021ed221a640c3425e568b24e4db1d0643c54aac85a6ae325a9b4fae4409131f66990d85a0e56236969370d2a6020dcb2c4c7bc2cab1022df0b4bc8e4b61ad3295ca25a515a71321689a36e34fabc4a98e20e5d295222330726c859351cc4d3e4cd374d52731ca90da48a3254bfceb26a2bda6f595840b4c959532d29602c3))
(br 92
(br 150
(k 6 11 0x31c972744ea1cab0caa912e4e81ed6675add2a690e74d95669a6434d35959158784bb1d0d34e028113a0537da549d5987bb4ce726a95bed0d4d8b316e95204a9559d426d6643dc693a2638dd69f)
(k 7 11 0x43c43e569faad3522a31e6aa2a7efb1521d66a86a2ad304fa3b23558f55161e2adce4844baa49d698e31eb2339c9b3acb2a8a8aa7efb27aa2a430f09b5994554a2ed3be9943a8d2d967a5461a21b294f5ea3ec7daa24da4e69cac87a47178a8a910983cdc7ab9cff1528e91b0bb2bc8bee6a79))
(br 89
(br 105
(k 6 9 0x3aa2c3aa04969237ba1e7da748d969496028c9211a60e1d44f93655cfd177b8513ed2b41c33c4d3d7aa448e8910ea4fccafbb48b6cd4e5434f29e93ea5)
(k 7 12 0x1071224ec4c93cac8c84b68ee32ca9ecad3b48cf30f1fe45e766195114a5bcdcafc3d351378eaa5199590143c918d82a66ef723ab2c1e46ab18e408650ce545353a9e41e56e814a85116e6511d9aa7a795295d2a3214fc3df0a49a37352563d67e9ac65224d422a8e650ea4acca4a9ec6394a255353ac7552fb))
(br 74
(k 7 14 0x5448787b7d9d42a5cec32368ea5642c794192d26d2e20c2cc85f6af080c4d2e879132669bcac3d906c77dadcaea8a9da1648e7e9a89b0f6b730c7d9cf0b1f735123959c62a50b8391e256e74d9ea3db490f21ea911d7dadc645ce87c2cca4cc61c8d371f64dd863ed6f3116f512665798e75cd4f24ac61cd499adc2bd3e8e9ce61a6e5a55c4d1cb510fb309a14e9374fd2b4b41cccea2691fe7d9d632ab)
(k 7 13 0x3ec26cd5251ce32872a6483a449f55b0c7d87b21a8157887a056e3ec1cefb4058e4faad223ec34d3e72abc8b9ca1cefb6393eab4c869b0d4a2642a9ca328af92984639029d4f487a5a4b4bb0107b7da1e75295529b1528087ab4dca1570d3956e3ec7907b43d361ea9d8caad8ea7)))))
(br 142
(br 128
(k 7 11 0x38c9b13654d0cb727646d3b47e865b9fa2bd524ac4851a24d525396aac5494a9e91312a54a4eca2549b38c5bace76051aad0e5a50d2d24254abc52accf7958b71895bcb58efb12215e652572d1e52a1728516e8fa5a59a544992d5ba3ea93a848acca72bc8baa43aa2b2124c398de47cb7348ee2772149a551ad3)
(br 96
(k 7 11 0x869e52d3944d55627e739449f3954e27445926a7549d441d72242b93ed160eab954871495ca8d1fe699f622cd311aa9434fb47913242fb39536a514e7d96e7f8fb4983c96114c554a3ec3a9dc54b9c9f11638df68dabd1a95)
(br 144
(k 7 11 0x4a8ab59c8c2ac9b8a78dbecd3b2a4c71a6e75859c24d32e5137dcec3fd2a4dc4a8e546c1da6112a50594c94a8b11a52aa45570246d3b4acce29506957dabc8994a294fd1564d60e86906af31d2a2354e28f073ecab5cb9c1d51354845a64695c889a34ab2865bbec266caa3c1d2b2d)
(k 7 12 0x1294644ab9c47d2ab723e7db1c699264e5299dacc4ad661a72943d190779cbee762cab331d262544fae4c773dc44ed66549ce5b8950a27d91a69ae49d9f6b34666a4ec8ca2afb3fd8e41d1972d844f87ea1515639522a47e863c1eca611cf152252a39cb92cc5c89aaad0a3b8b94d5cf071559f8ab2ce6afd25a2e4c72ce5631d1b2e66afb3a87da1eb3136e73f54b31))))
(br 148
(br 114
(k 6 8 0xab29cb71824b536812024983cc067657a3ea515e479664ec4b6ab217f81ef1959a44a77a96521f3b47d2d2be028d)
(br 89
(k 7 11 0x87c048913b30d5669a444192b48cfe4d886c1da6a1276122f54ee469689abd48abdcfd4343cc05a62573b24c9d4b61e20e247139ca1e672463d4f769a0c5b61e69a5b0150a042aa95c1cfd9192b4861e4d490d550f4ae2643d3b2bd2d0d395bd4b22844ee3290a1e8bbfc4d5429dc1c7fa268394e4ae3244da649bd5222caa512b87c9471d56028d)
(k 7 13 0x1fa80c2d153d42adc611a51543573d646698c373857d565b0715538c7aa6d223dcf595a021570738c478b94d9c6914ad0f0b239d22f54050317172257212c85ca0d0f3b9370d350a028b528a52e5213ac4791f528891364cda6a157921246ab1a69b5c96e830855094b013045c8eb4dc3d030d13a1d611a8396bd4ff3f490c3d0139d7241c87a6461a6c7a88d21b2343e0e80a8556c7)))
(br 154
(br 64
(br 80
(k 6 8 0x551a6e527c42e1a42ce53fe4241e136525639e269b8acc5c2568344d5ee7838c72bc22d8e5799df715)
(k 7 13 0x2e4529725951546c8c8d9553062e424839eb179b9a1091479724aa151f13e27cc3304b93abd51591aac4d9662128512b85abd1f839172bd1f7e913166952e5ead3246242ab31d72484a95794a273210f77ac8d66fb18e45d5620c41d5695b0c4f899cad1341abd2a1c4ab14a5562695b0c2c906af4d8831224fa5686906ab131484ea4e61a7ea6d72e7))
(br 76
(k 6 9 0x12320e20cfb5094f53936ab24249a3e1c5ea4ac2428b418794faad42c30b226c50c2d3e38dca53abc2172131d062ac6390d41a865622d22284485eb2342d3eb9)
(br 70
(br 96
(k 5 7 0xe544c2853f0915e719a64653639c5caa4859069f55c1c96a321d45c94556ff)
(k 7 13 0x1ea952464e52a48ce75c9c41852a598c7083b2acce227ca392313ee720dc57321156618ab41d193ec3fe468cbd5662b2850eae70eaf53fd7291121839f67f83fca3214242e92327ce5288fb12b3eca2ff92838877169725558e5184a5b51129211ea638ff484ce243074fd44721cf2b24417d223d50657944392264860e7a98e9f083a27235995e85b94c230cb31864661620dcf0716663bee2aa1))
(k 6 8 0x41134908b3424535513739cd36092334d66510515995e04286d95827908b559a64f885a0c9bb9469a7d82254acc3483a7d861563f90686c8c4ad0648bfd66a1))))
(br 82
(k 7 11 0x113137171013b887a4c6929d8224243e02691dc7fbed673b034a56163f50742e2e72c7c20f0b69890c2df6af1178a8458af40c1c59986ff90891acd17848b326f1722f0b1f72130e02a108fa56567294e868af0b39dc3c59a0e9b9c6d38b88ba344a92559cec7e89546c7d5591860c5c2be2a950a30d26dce16672c2443e2f0118634cc1959ca43d67152165164687c354359)
(k 6 9 0x911f691850a56322e5eb2b1c68ca127e8a2c65fec725a0f2f5989faa885ba54b920ea18ac5c698d348e2a96b9491aaaa2857ae4a18a8a7226a1728b71725095f0713efd27644d2b96a1e7dbfd2b21)))))))
(br 92
(br 82
(br 134
(br 120
(k 7 12 0x44469a3c5dacc0e71f5d9232171f759dc45dd61d74d91bd485956599a629e20e3f354cd7687c1c458c32eca648cc327cd3478633acb99ce46b0cee1e4889ce85aec9727c3f90a369cec349d0614d7ac5c7ac749ab9c1fea31159cac9c91f9a9595354346ceb4ce2e515175951b0b39dd071f4cd218588ba3f2b42d1b8e94d10b2aa36999d6229b)
(br 80
(k 7 12 0x1011d41dea3351ea2af8194a0225d0f39d23908994d6126d1021173748ce742c759088326e91a2cbb8a9354a5a67926a6065285a4624e48e864da172990a12850da4ae461a4ff42e9a26cbb26e69a2e52c1)
(k 7 15 0x20c8eb2d1f0f260bd490c4412b3ba0c75a7ea21ea8327d823a9768e8cb3d455929659ea799092188c8c959d65451d485ea4a51d8f8f51554f9013051a97d3446a027eca51d65c3c3ca3a4a63e305217a8f741e22d30a91fa8da89454e4fd14509809019093a88884c049ec8484a435143cf2e7)))
(br 142
(br 144
(k 7 12 0x2641b5663f46d1a52abb0fb418f14aa5c4ab0432d3e3c52e69a3426cd21c4d3598e709734c54754a9e49f94780a2ea188d8d8ce8512a2151a25c8091b3cd940253685b8a22a91439191b26eaebed0f48c33b4e7648c4adf75d30cd343d077a9652771534b3d2a47541e223f4a1c3cf7405968b)
(br 84
(k 6 11 0x268ea5158484a262360e7f9364edf6c11fa9b846cd4794fdcf01266426ab1143c8584123f2b7d83913b1139d666188b20295accee0bf17033599867725c4eb9d36f1)
(k 7 10 0xc43aa021251ac10a6c462a790ff419564592e1e4f725d36f11f64462a93a1226d0b38de21cf010fa73c4491b049d9157d9cef19aa7c4589f738cb8788b6988b34c4dc7ce33d4c378c5c454f226afb212e7808d34d419cf3152762244442d943de568b831cd50b150e74ee567d9c7010fe22ef5444da9d43de2b3)))
(br 126
(k 7 11 0x5648aacc39d3959898897a8c8d154f839788b344d1f80cd434cfb3489765a3e39c4fa34793c47d8a922cf185c066a0f2809968b94c84204d312e839c8814f9ce4ea1e27c4ece521495e242c2166ae730c9dbc60317)
(br 138
(br 154
(k 6 9 0x1570722f0122ed314246c91881446174d574da48d2146bec254b340442eb29f508189174592a7d8890af1)
(k 7 11 0x3ddea7dc8c7dc44284da9492f889592164dc453e1f660d3450c2c27e9a574fb114acac5864632ca1982f58788b07a2352b517890934d0f33e7a93b4ad43aebc4cb4069a2569f25665c3d2330d372ac41e56a3b4e231712b0f126e7665d3495a467da17113689c99c7aa0d0f1e242e7622d974d46a0321))
(k 6 9 0x45d5922e22f3d84869171aacf53b114e4a8827ef26d22f3d23613354a43291120f2343c88b4e7a20c8bca51b21)))))
(br 122
(br 70
(br 124
(k 6 9 0xa8a744296950894add2315204969c6455f63a85d6986b2871745450d1c65c3c81429553fc9ec5cd343d2321)
(br 154
(k 7 12 0x43441a0431cea94a848b875b8c2445c48e2e7fa27554188b9c8ab4b63a48d3f211074349f3ae7a8492b8b89b18707425172ac48d169f3abc4474a1c8551838513f62675873b2ceb243238b921246599d61291)
(k 7 13 0x8b36bc49113fb887db1d171feaccac43eb29cc35e24dcaa8d39ea2667116aaae243e7b430832d90c746382a859a767283508a1166fd408510ff9ca2ac729aa8c5d221567dd0c25c831d1563fd232bd472aca742850a2cb334c7f36a0c8a939918ab8b98e6706763913599152c283c8d1669a464329)))
(br 78
(k 7 11 0x5b9a65c5223892b10fa1a670d45de31d0ce49c194ceb323aa8a56560ce759943aa84796383f8953ad4487ade2e699233ad4586c4438a3a43cba4450f12e69c551d3285d21a3061f4513d3ac5529508d32e70f2dc7190f7d94741da6c121a348c12ed0f2ea865af9)
(br 66
(k 7 11 0x18d4250d22e185fa9ea1a6353d789a6990da14296acc8b90922245032924226c456b28ba46b39e84add691bc61b11041e42e714390aa30f122bda0ed39e9170bb87b061a7d8ab26c1fd593a90d43cbaa11761be1f2121a0b23aa6cbb5196be40baf915675609321bc1bd56690074d9d4a38ab37a7e999087913533c862226c8aaacbc974238fe455fa69a640b68b34d36559d5e31d)
(k 7 12 0x6d176f134c86a04185034d14243e2a3045d4369a135909b43084dc3ef28a90d0c25d1d6a2c196be43aabaa6a2b110fd1f21e8ca4b8d261222799097144515489691d5825949b106b71748a88b20cc269a649a863559a626a8b3dcd34d9d5e31d))))
(br 126
(br 70
(br 154
(k 7 12 0x484908ab3c4819c99c32d1651c712e236a055e3f8b307248cab20c84f142a0c9090223afb578ee11451205ce9688692424c543914f85a0f3d78a7cb888a838429371741e522ad1f22e852be2a1e241e467d9a7211965994e4f95e698ee32d176126a44659d61cc93a0ce330e16899134ed1f11f55937176988ea148e91d4b94eaf32c54c7df645c32ce62bd070b1524fbecb310286966d330dcf01)
(k 7 10 0x9f22a9113d8bc0442887dc5020b32ace6022863ae4b174896b1d71590ca44ea7e22e8fc5525788739a69ba2717808a6857adeab01123654a463d3b7d9a632e471590c74879020e38ea0c9f9088526f2545522f9))
(br 124
(k 6 9 0x48b2c5453165c3c83b4c26d3b4ccc2e710798af213b87a2e8f986a32d0ffaaa3a4cd5573892c2c8ec5da6244814c53d878831ff0f47c8ea0f212ab312065a8511f879ce43c87cc65a9d)
(br 76
(k 7 11 0x3b9559faccc7434599228084da2cb378841f0b6508b90a2e659493b08b405f64b99459907405f64bcb445883a2e2f59b4c4d98e619c669966f19aa1413477308d322b1780898b1c85c5c7d91730c05711a69d89b4295f218e8699dc2466132921418ee26de28524278abe6a95)
(k 6 11 0x53a2cbca6226d3127c80cb465146fa4851778a549d22e4ec47c7985a767db9e028a90f0f296c04bea4439d36548619a6599952238caabec85b4cb2cb4299f669966e780cd50a81))))
(br 134
(br 74
(br 131
(k 6 10 0x3aaa52d28ec1a2be4b88f9a88ff1770b48d42738bb26c27e9e8d78cd521474a3a164b5219592b107234de6711)
(br 77
(k 6 10 0x8510128834c06224091a972668ea6ad309592fa1cb51f7cc3ca282765628902f99691d90b9c95a36554de5b8830868d22e739d66a0e6419d622f1)
(br 59
(k 6 10 0x1431b11d80b4c69aec8b106659ce32cbb8991369a169187523eeb21688b2cd378dcc378853f88d1d4bb43d52484f1858ff1430139c4f976f19a96e101a2a6af91e290c75a72b)
(k 7 14 0x5cc509a6b3222475a71348c39e021d5e2608469cf0108332ceb46bc66a1a6a128745544e70c3509a6c108151cb74d6d243eb21bd4756535a8cb5f212e549572d2743a95285a6af14862230c88a2e7f9d6a126a234977c96f2d1272cdf30f474a29514d65a4ea42e742c908857c8abc066ad348c5f2b))))
(k 7 11 0x41a3b291a6f921e4c8830e787acca2b4ceb42df351059bfd064b4599a72b2b27596694c3c69a5a1dc30a0c8f3aaedf2a108d0bb3b9367528f258ebc446c59b9d423e5a64ce4620c698d326d063c974419515094569aaa759683ad5c939fc3a8ef3313e95a8e4bbade311))
(k 7 10 0x1a448d747da0e45c50b1d1b2920e1a5f66091a0d29f0d2b30de952dd0f78c744fe3a22ef1284ea43c7b9a463beeba0b2f145c3ed6e4da16694ac44216a2544a8cecaf7d93b698af13b7d9a6c1968b7266d30314b91d515a665888b9a364bcacbb1764d9664892741d1c47c8f0f44542f9)))))
(br 96
(br 82
(br 134
(br 130
(k 7 12 0x928314580aa31f41cf51071dd76759562ec8fc2c0ee26eb41a848d855ec71f8588ecddd68f15650c6927dd627aeb85a9c5464a9788ec2c8ecceae475ea39472ccc46c3e3e9b26a9ea8e4d52928691cf53709eda48e83939131278da2649e166d0794fa3a46906eb2767248d372372f47c349a541c9e8a227014a432d0c27e868da4689d461e4dc9b43c54d452922e45e1e9b9de66cb)
(k 7 12 0xd32aa41d7684c8d394041c53e51457d5d1f3d472b29718a909186a2c2e02f12025153750d33878ab32ceb24e7aa130f2a275a4e4f9a6f18b895a4e69a861620c619d6f12ec9522af52167ab2e474d04d478e22a4972364620cab27a9b1eacb87893116f547da64aa0229c8342d430e227cd29d1d65c63e9b8af959c70178c74508e520e75a0e6e2724e62693c050787a4729))
(br 114
(k 7 11 0x8ea0e7faac4a9fe23ca17a99723098bfd294d9ea919553d4b28f31d234a17189b25245dc655c05970f05091b1747e021364acecc33d5318a95d4ed1f94929262e34dd2b47cab8afa19298fc2e3af10a191a168d8a18994e27f0b236bb8f853e3b5729a9ea3a39c7d3658446c4d2746c9ad1426ca5312c24d93343e531d12e54d378b933558410a6a12ad338d88587cf59705)
(br 142
(br 74
(k 6 10 0xaccac28c84565e22a47a43cf1153053ee4a752ba20f1b42ccb8b8aca34f51e4859764dbc6568783990c544ee562ec9b20c7f24de223cf173a0b01)
(k 7 11 0x11a7110541a7485a6a69a9c1d70565882a0ce7859131ef2b699f639a3c23e0a7da1e2032b78a6c39d1e42d07082f19a831cd50b20a9b14382b2cd38b8830c68592969a9c8d9a69b909c68b00e404424686f25ce22569d414ee22c3e93b42a3e46aac6326e34e6a93256556128090b82b2d1e0da6589439093789570110a49a7536a9))
(br 130
(k 7 10 0x7710e9b23c404952e867469271064d94f0b22a36c4d0706d30d093ae7b1b4fcd4419074584d5d68344d2a27aab23f0b44ceb479332174344d1f4d8ff2c22a481a6a34125069c95299a7484a724da026d1064d51a4d423e4e85a866d4f846d64c34252754cf59717)
(k 7 13 0x57493836cd6469f262a88a8c94f1ac87f54450cf66b171a6574db2126a535f643c4da0c9aa1610683ded21509366589b87a2e2e32c4e91b2b1022848195a434d2264da02419073c49b2ecd53e3ece71ef1720221f7d9590740491d966a8d21e4adf680d352b15)))))
(br 130
(br 74
(br 87
(k 7 11 0x6f09a27d59968f13fe3a511373fe9a45d1346e5a8a8894888b1cc49bc63a44d1b106bb16e41c2c42d06eb8697485933899574cd1b659f64343d27c6775a344d8bb168e50babb2488ba0cfb4ddd68a92281)
(k 7 13 0x27434df624c69c35760eabb39bd478a66698a932c3b906bb899fe8713a23ccb5482fa851d5d87523a795393e3ed373988741bac7583d5f2d35382053af95da44155420db1b31c3a97646d264bc4c728cacb18e5d90e45c1d52c30de4e8970f6404e53b84b9ed9643526a920e20cd343aec7a926b72e8639521953f2d0c225c8316ebba2c34910f931d4e595531d2883d21ab72ed1518e5da750224d1a9b))
(br 78
(k 7 10 0x29c8f1769b08144d364193323a75aa597171ea3fd4226ea77591e8990743c831228ec4c694db1c1757643c898bb7593e5da28cb12965a3e5d8e87b3acbb32cc4a7c4193e817a89727c539d64daacd30d20e8d9a639c8ea32a2bd5f6858fb15650a66a775838a4af5474a710a2edea8ea0d36f9)
(br 70
(k 7 11 0x1d6ab1267da260da9f22c9120ec76191731ca927cf923dd6a11593958617c1dc892495632b0d5222c7722e7c99cb487799b94830abaca6a40a7d5ecb048903172f92d6390732d3e4b91b2871741cfb4cc91394125ca409224fa0f13578eb1fe1dd8f133956e9b)
(k 7 11 0x41d1320e1ccab8eaa28fbe45090f475571731c7c85125a61b08732ec7c974699e8ab2bca727ea30d1fe23a855589f6193d08357a2449a8499a367fa0298869204c789a153611f44b0c4b434c75132053612eab6195e850a1579b596e5))))
(br 114
(br 124
(k 6 10 0x2dcaf3fc32e2e46a0e8daac7fa2e3fe3620e7fb8d1b509371531720c8d9370755cb4659338e9ea8584ce0e4fe16af22ef522f1d7188315e912a587191424755609b8eaad970f)
(k 7 11 0x12e3c536af19613d3647906ab0fa4487d4358632d5e0ff46bc52d435368987d53a043ea5a949291e3270cb858cb80b0c8093757c4c4d85f28556ff46cd4136ab7889f21626d96ab429223c49f12e78a16a720c3f8f54487bc652254aacea42c49aa43c53642d9671abd071fe419c626eff478859eef165aad1b1d))
(br 122
(br 124
(br 78
(k 6 8 0x87a9c7fa0e41ca3a0e1e8caec9691950b8c0baa18a8ab0d2b7969024bc41977478cbec29e32839330ab2b29d192061ed3)
(k 7 12 0xff34d0f065b88a771997151571910d3087db1e2a3aa8424c9fa1a6a34c9a9a6ab4789ea1a6994475175422428ec1d1545c4bc3d361c715435273ac9ec3d4e850ba38ceb8c8ff87a2e43eda2844b9967d93e71abc4da0ebb43e5a13e8f15ee34644e5f6ff43e3a0759755e8327d0f34c1854269aee1a95))
(k 6 11 0xe729d651d44c5e20f29f31cf145cd34350a4ac69c353a196ab26aa72dc71c842dd3a538d39aa328ba54eb1d))
(k 7 10 0x34d0f10f7fe0492a1e535d67d1860fa4babd062bc80906eb24c41d76c350d1420d5e28450db420e5a50a03457c9391427d46cd44d9750bb658ca7243c2a8f741abc9f46c749593653537153a2c3dd6176ff1f2eb94884c9449be465a363a1f68122e26d8f1d1c62dc8d8ebe62a9d)))))
(br 97
(br 101
(k 7 11 0x11923a7e90126b114765a0e28191a5c40a227e827ccdee45e1680aac8d98912e99d461a8887f14a3f9fa9725a8d4cdc62b298a671755a3b050ea1d6125660a8093d7b87748d0d4648d04f26c761622622f1)
(k 7 11 0x444a6bc52d0fa86a3e96c148d11d127058988d8ff46e27050f629a5c8d3b857a22972348baadc69523a4754a46c4acdc91828ff46d2d25b23469f20ff1155acc5b5e234d5749880c6c4cc5d130610bb5f89a37050c31d969013e4869c7052063e22ed30b6ab25c52bc6229b))
(br 89
(k 7 11 0x41e0a41d0f889ec95a367fbe4b3911839ef1d0ab7ca0a8884d1d449996ab8e9424147fa1278a0a8ccd45650a4990f65c751a9106f78907699423fc2dc4d1d46abc878852364632e0a3c52f8883ded23caacd3234a387f7ba1ef14163aa5)
(k 7 10 0xa9c749d863a1c5d0b0f12ae16e30b650a324042d9434526f333f60b1323e9188fc2c95a54a1698a12561de16af1f288a0aff10550c2451a95c6b70d34088b13a7714c4f9d4fa44c49abc16a1c4760e3ba952a0b6d31022ae228e8839760a7d478ab8a193c14f16589d20498a221dcde50c14475ee7fa0ef110e83b4d36bb))))))))
(br 97
(br 98
(br 130
(br 84
(br 113
(k 6 10 0x12312eaf4b5072471f14a20d115d91b4453e2655a9ca5b3511b32d3e4255a8f9224262225ccb9c9634e65b17)
(k 7 12 0x4445295b51302296829aa5a88a022833d4c436a7b391231771b5111da0aa247e035d1098890398cb66e6526a40e7a40cb4dc51d2ed099891732c8ecb4b891d99ab65d9968227e2244c659365da7c91a884dd4483a4f3580bfc1be26446468587715b89a466b1233320e56e26bb42e7e57446dea6d222659752d4066a2674d1f489a0e5d3f4adcb4ac94149a46ad28298c062ef1))
(br 129
(k 6 9 0x1844de7a6d2d50b059a3e622135138ce43c8b210494c4c3c83d5acde62ad119a788f5f89cca5de4cca5ca55389a3e47e360b3394249cdec4786515a7f598ad2d4bf35bad1f0469fd668fc6e6e91)
(br 119
(k 7 11 0x79455392169ca3e91071404f24555d3f445abd1f489944cd5e65a3e4065a91a2254d3324445c8ce737115368a32bce24c95a2c2af2b496a13354c5233c92312799a4683d4c24dd665cdd135a9350f68ac7d1148a3c2bc91a7d1a28c5195e5da7d122e28956845cd46d4454a0248b8abc2e869ba4e99a4d1148d22f1)
(br 139
(k 7 13 0x19d26712a2890b2469e29727226c933c8e24cad49c875a4d5e2362271a448e94a2951e8d8479855a0c2ad264a571a021119b9948894a8f38d227e811ec69115f39404b88f248ab5e28b1fa4d43d4b2aea5a89788f138cad8e384a343291e71a3665a24da3d4579ea719c56a25c59abc4551a2367b1148a7c4fa023f4b525d114b5fe16a711e483478b32d479475c61ac57a3d1b44488b8d2295)
(k 6 10 0x2549e9c646de2a515eb512d5aa6457a228da448888d13ef10d2b5389392b483a4f013c8934451b489272447aa2257923132b71b48c8389f3fd5e7ab8e7eb3)))))
(br 136
(br 76
(br 90
(k 6 11 0x5c4aab945ccd49092a1ea8f3fdca3fc23e8a332464197cbb4d1354f9515c9deac9074dc8dacca917cef40cbb3d0a2ac88a1732123646eeea92549b2d041bfd524a8771ac83a3d3ecd)
(br 70
(k 6 8 0x599649a9849fa6a39c5f9662a913342cce65c85b9cc91a2ab948c84951379192315991a4446ce69722d66e5)
(k 7 12 0x26a2a63209461282e52ed3427ca224632256b327c718ca7faa5192ecf4489235992a464d322654a0f3fa28a948c5fcacef848f72a45a5ee959138db9c4bca21e9debf07ad3909131c61673738def1934dcb1d1722dc951664bc24c225dca1ce4baccbb34cbf42933266ff0ff1b13e1fc837f9028dddd532d0f7548813fc48c0d0773881a0ea96988b39441d0217c837f85d4d5c6a94b8e31532b4757ecd)))
(br 70
(br 139
(k 7 14 0x14a8126622e2a1b612788fe5908b3c54a4d90a2556a83069598d348cf58a907116f53fe422469591f2d848f538d074652544c5ecda294ff2b7892106d9a0da95a364bae56a9f0495a99b010e24648b5797e959964d8f51ea4b492895a9c6e51378a937b68ff207599293f48c9f9ef251e291c569a2e484cdd1b2fa5abfe6a17f093fe7a91)
(br 148
(k 6 9 0xef0da565e2908599259a5acac9aa5624d664f5de544556b31548606914045b9024487f8e2b317d48ad52e49c7aa5c5a8bf49a44cd5790344cf53fd46e5)
(k 7 12 0x25425d5e4db94a32e4ef08f1b4b54492213578a7cef5c89092181cdd1f38c4d93f72ccc2062a9991d909538490778cacc7711120a2810af69a026d8a8a51219186d85a269f1a6458b3308da3fcade2294599a634d5e5166895107219ee85a7d6a1fe34cf128abc4846d1255e2fd4617c695aa25ca41d1306b78caca5a56b324642d0744de25fc849b9015fc0ca992526de27197e1c65fbdd039bb95234d)))
(br 82
(k 7 11 0x12124281d345567b17089205521ee8ba059a94903488fabf2d29094d48a128e93d45c408cb4d5492b2448366b4c8a99ae70c65d82292590a241fa562e4812a48b249f44ac7aa6d0b4f88b5d826aa4bb22d066d24a34d259aa469af1)
(br 64
(k 7 14 0x24434cda34dca2bc579b5224aa322cc495214ad5e5d9747d16e495669178d340b52272817f694894519a6c74428b93691d0fa895788316ebb4d8b90948b9a678d353f2d16622f2d39d2a26d7ecd06521d1704b356688fbd63a4fc8f894a98e5bb93f7a90341cf5a2b4c1ed9a094ba918e5268fa95afd1905a23335496ee4fd337abc69a29ae510f012ec44e9a8ba0e5aa9)
(k 7 11 0xe525616a9f3eae42285965ae527cfa23c59bc43c477aed46b536a242cde227e7a6697e5aa444b5ce173170a24489a3ed343dd3ecd5aa5425d6a428a28a2b54a897254e2092d3097789cab309f8b8491844fb9459a692a36abd123c4459ec3ba5c41c6996b3d4fc5c1ca897896a4a97e27c7b1f52f4d246699ce71a365350748c97212a6cac5b78a1d525d)))))
(br 142
(br 64
(br 115
(k 7 12 0x32c7bc4c7b8f7af8ea4dd079f94580aa4988a94cccd7f9ea8a8a2cb5155c60e9488347c1e54a57a5435acdfb2b0b4d3c8abd4a7a8af7899fa1dc8326c968a23c91a57a549595eb37f8950eab32bc8b48e0f21172263218093f7e94346e0f17)
(br 95
(k 5 10 0x4a4f7137908a68c8ad3bc912a68b072ae216959234546d5e515178f8ad12e579e4a996c04e5)
(br 105
(k 6 9 0x5794b8bbf496a168b8a5c5e3f013d4a29fa7b891c84a97aa3e4de2f1305129656898f691bbc4288526c935694a19d5211f4742d1746d5f07)
(k 7 14 0x27c66d343f5151ee89a2b2141d397a90b65883aa63e634486be485eb1327e38e42fd226599134d9c6254e395a5275bfc8999651cff95a6a75a3e94c04958a9ce9214ae8a2cd2b0714b46dfe243137ba0e758f54adfb1796a5c4b897428834897641c49d2d41bfd521669532ca909f959298b92b59a0dfa25471a0c2bdef1342dcb19))))
(br 76
(br 115
(k 6 8 0x122a50795296e9508b95a7e7ba5ab30a3cadfe4ae3680aa441e3626f0746ce612e4da26a9256b37f896acd7321)
(k 7 11 0x42c852d28c42c24cd1ca03097dfea92dca3922759eeb341c6442ce3728cb2144592172cb5722af09394465ea71c8ca29ee486032d5994a3ad074043a92b96926ff19696c6d52971154f91b5492b77a2e458754b8f73d54a26c46d527723e0ed311b498714d432aa4854865a2cd1746dea85a3ebf))
(br 70
(k 7 13 0xb339423c95394f2610b24a8ff72a4671069a559a029abe56951a6ef1d6b33cc049494a145230865794625d122d7f8af12eb33bc951de30a24713984aacc7bafd2332dc622e411164b566795cc84839194f81ce6e5c9c771575013fd661ccbf2bdde17e932bccb1eee7908ef465ca91)
(br 58
(k 7 13 0x9f0a54ba545052e5f9ce3dc3fd0996a5ce790a2426d0a3bdcab912613656c8461404b94589b25d66728d309b7fa365cb9d2a79136529192549ab2d2e2cce55f83ba94399eeb322d2973a44839d62fd2d809ea4b4f544d0b25b0148e3620c8dc1c9183f839ead35c941184b8a324cca9d0d2b96a5c9691390a7e8d85da0e5648b9dfea9)
(k 6 12 0xcb256510ca4982460284857909faaf59880a36af54a3ebf0933bc953c97227c5caa4e247c57bbc8f48b4c8d8a93f656092ff9091b44cf740495bf62ee7)))))
(br 148
(br 64
(br 86
(k 6 9 0x4848b8af3d507191de485154b62e1131781afc81901263034b4fd8bb4c728d322ae5ab8fd45ce55787d968af08945c5deaf111628b35898839e2f52b7152f6adbf62e26a9bc54fd40606e7)
(br 82
(k 5 7 0x40d9b172428a92566c8cd30658ee9791bf43a91642c7ec5d5ef1)
(k 7 11 0x11734c81b9c1fae54b52e5f9ce1139697f1742c7292245c0d36b70fd4c8cd468f511595a349c90680cb47ab345f52d5cbf52e25c65c5c91c0c4ad5b32dfa46b9d22b31a66697e7884b0dae53c52e33485272671e296c043fe42e50be42d064b602819013fd0372a4d1a4d45fd343b90b789ce7d0833be168ba067f9968d21640dce45d2b40e328fbf522af)))
(br 82
(k 6 7 0x8bbbc4de2f030da38846c0d223d483a570390c8c47845c0e2ed31663beae3fc8b2af355782567945c5deaf1)
(br 76
(k 7 12 0x4c49111e5c96e2dcad2172b32c9ac052d3bc0c48e2eef25a4d60215b19455222071739c4fcb323405fab317295917779031731739d1632dfea39013f45aab4819228d59c8425d2238a42808f53f404f217ac8d154062e25ca09615abd4899672d40dfee5)
(br 58
(k 7 11 0xf6911315a9b442d6e8b11a4847fa256a5cb94468473d52d8b846a42b51fa9173acc4589148480923859fee55a8491b4711ea56d0390a24368e7909ca9159a5c458f177845afcb93c4b51172d8b9fe0cb81a267fc5c2dd57919124bc2dcaa31ea214a23bde25a845c04b8bf4f11e281c84f2ad)
(k 7 11 0xf50ff19d2e4d95a51c849c91720d6677885c8449a255af11e22e46d166f12d66a242e79691766c0473849ace0e2bc4d55e8b8593f0ff1b7f875a033933465a6e899df15484a8bfe069116e55c6596f4f12f5978a4e80878c4c2d5e30b0cb018b8af2cc225ea2bd22b509b5ba5c4b92251c8dfee5)))))
(br 154
(br 76
(k 7 12 0x12317f092c25068a8d9c72147c52e8b012065950332e8a2a5c719206719098da023dc4895a72c0c46cb94695b099191f4dd1b698e50cb091ea84b8ca38c830ae51b455513ae5a4842bbdd3708f8ca430326f015ac5c3d52d549766688183bc8d0ab34682dbd44687720d531928ea89d72d4ba025a440d9a911075d89b42eae26e0665c8496c056aff)
(br 64
(br 139
(k 7 12 0xb91a72108590921216cd14d042b66234d37456027a994548bf153014e469a434d368e726f01484f5569253d59a7924639d378a91341c9bb9cd32fe428d1ee27c9bab6422b5ca9cc648990346d5b4aec241d77396432d07723c83468691fe95a028d598809b4579f483cb55212446b9c90bd54af1)
(k 7 11 0x95c1cf725715122549370320225715818bd9acbb83d7c9092112e839675f7391b788a9244ad8c94aff2321ea979687a9974d7884997f2149498945a6c6465bc616202ad14790a028c8f541d01969e35f739d41b5074652d3dd1b5499a8a90715ed324254afc36bc61687))
(br 70
(br 139
(k 7 11 0x25c4916a16ab330a3c1256652bc45196a4fc0cd45014866e4b5218d9092e3217189716675abcb528c24a95e27116a13e972d4e239c8aad6024e44fbd4e778ae47589712e4fdbd7240d098d852abc59b9de20324d0ebaba06659a5fe91)
(k 6 9 0x18c7aacc4b52a59c04479724e45cdc4eb032ae5c90725ca32b4ea2d4b927c22de271abd0f0b20278883bc4d23c5011e28088496a0272d0481879485015992275af890a44899758c9a69aff))
(k 6 9 0x121242488e346d215f92169c5cff1229097280836c84cd3ab9c2be2e0c642454bd4a3244db17ae8349e41f4f2af20ef52469af1))))
(br 160
(br 139
(k 7 11 0x14d26241e124845ad5dff3d232848ad909092d59af529ab18ff95a8e72cb425d0220c973adfefd4047fa021c519246719575cc867a121669e272bfc5ac064a3ad2b0b992a42ff3dc759234aa43093965a08183a272d0da38dcb0916644ee238c4dbfcb9aa9cb217aa345c92b84857bc4d339e4a2661466d84bc4204da22cf2a3c85ea32c9cb9cd32fcab9022bd527abc5faa5)
(k 7 12 0xaf3d47ea5c44e5a8ca02929014a8b57292b4648cc8501a6a34668b524690a268532eae2cd312b689a0f217a884cac91a2721404e596a642fc928bf90944f1a68e32e4425de4ac38a7e433d24a23cf2e52051a0cb8ccf449bf491a32e54cc2c92a36254fd2a5013a8ff0b5808adc8dfb2b2464ae26839765cc8532e7))
(br 166
(k 7 13 0x7548440d031715277955405374862ebf2e25c481a062a98828c2d177e88d1ff0390c8c4ae2622a93859154949293f90a569cabc2e4818abd62ef120638e4212b038ca0227c81a3e9b9eb153f50109369a47211eb1920e3f6a2988b990cb62e39425e073125640bd46589b968cb91c847b8cb95a7e2d4cd5460655e5a44ccb4b64319405fe99)
(k 5 9 0x8a8fd2a5332f206555330b0bf66848c267a7aa020a2911a673a04e32e62a7e95157440c55e317))))))))
(br 86
(br 130
(br 128
(br 143
(k 6 11 0x17c632968d91b4896a7713639e6685be44aa2b1714b9994596956ef1458690d46ccaa913316e4e18c869dd37898f9859278d96e8bb9426e5a4d62a634c6cd55926a4d956c107341ade6656636c7)
(br 150
(k 6 11 0xa7c548ebfc1a49bbe5533bc3ccd5d7271522ec93067458995d8d263d9dca0c10cd147d868b531c9486494a2a7d18e61d36306964e576699ac4c56ca2accbf9395b1bd8e5966e839ff1b)
(k 7 14 0x7706d9cca489c5c8b94510683c4ceb2ccefb9c9c93c548a86d31d82a8953331527ca0f1b1399491d99a2a52cbd92f13731abb9535899132270d23a5f62677d5e4e44c9b1134da962d9c645d5e2e8da4c8e93383877296e52ec46cd62655cef49cf9253078591350c939ff578b86121b658dabc2a463835b1d820fec78acd459893d6d170d8987f1e29cd2c9b34c54ccd158b9f2e7)))
(br 113
(br 80
(k 6 10 0x8b9f28b2ccb711ac718e28a96c1e4697833c1c3ccf48b4262e3e45db1e3e8310ab888322c935496f3713e22c30a6cb8a34b7638c7868b722c359169f24c91a1d5313)
(br 72
(k 5 8 0x1231fc7ca948a9f24bd17aba36932164a60e8d91b9babc5498e16f153f5f28da1a4a489a6dcb1f)
(br 120
(k 5 8 0x1171366d25ae50fe469665ba2472845c5dea57a647a8f54b6468d95e4989fbd49fcb62ea9)
(k 7 12 0x2cc5aa643fe5a7c9ca792a445eb631cb789a6e10b1324c969267aa3e8354a161177122e9aa3e969e49912d8b9238fa16f91177aa3e47d26a9136136792a65a1e4a942b94833120e4491f41d520f32d47cf58b98e3ac7aa1242c5c4191f3cb1c3f90b0d25e969078fa46a925a8b8bb2263ee5a884d5171722e49aa426e3ec7117969268fb966261))))
(br 93
(br 119
(k 7 11 0x11950c8c99b99a960a19fa2b5741e524665f0b0f19792f0deb7296664bd070b6c72de2a4b57716f1531d074d49cb06531318e18ea1305438aa7a8696b2275721b2d94c9c3b81b437bbc9cd726ac72de2654cc799a171f)
(br 137
(k 7 12 0x41c83c6c7aa5af112f49d0e4b5ae0d5272856e47cc693344953a8cfc96c8d291e2a524652b04ef0d10d44891a3e6210e3bcb44c552937889b21a34a0c78a9582e523e47c2a50a8f97e622a6a12462a4ce0e1e48faa5352444d5fa54a8646c7)
(k 7 12 0x16b7725472a1b0b22a49e367fb5c4d9060eaff9a89388b91ca4acaa25a9231b7c8771849130494a4e96a7a4652799a0c698e754d6e1a49d331192a5423bc8d8f071ca3e48f2a49faa75b2f842d33bfc355323c3bb9506559231ca434ef0b39c49da62664973c6cab4a8f9282e72ac1adcf3348d8f1f)))
(br 133
(br 73
(k 6 11 0xe515b48ce4379a62dd071de8a731ca44d3e81a3e3b8c18b9de8f0f983c6c2de668394b8ba068da3e41d1f93c34b3927868a113989d5e2e42539253434cddef1)
(k 7 11 0x8991ec10b73b93d8bc7c4c52a77c0c9a89f41c8735d821bd52236770c2ef8f8f121ab505b428f94d56a9f0470eeef479b41d93d78a36a95091f13260a545061a94956ef819d441e4e979de2b277c1c77adeca4bd1724e4be8b0d3e421b454e5de7cd95422dc47be4d71561dd5ee515e37850ca4e647956efab8510ef0d2a4a2bbd1709194923a2b963e30408e3e95145c5bbe0689))
(br 73
(k 7 10 0x22675a44999d68f116759cc998e589a869bbc44bdce8b93583a864d4379e27f9bc6c54d43838c12446092dadc34b2a5aef0f1459362b68da5b96264344da9660c4e064e4f940ce58dca4a18a93046b994106898b9ae9623d0d3bd034d8892b6a9054d4dcef9396371f)
(k 7 11 0x1dc5b8e64fc1de274b479ac258e61272496d0e12ce547c6cef05f4a9f2ab1162672d24655c7e2e1adce4d51f0d29b22ce78993544cafa86a7cb431c7e36758992a25ad32611f21a56689a44ef81823e47173e4898437786f8196e8b1572c9f2244b7284e678bac2fdf2599ca1fe0654e3f1b0958b9f2778ef8f8994ce0650aad1315))))))
(br 124
(br 80
(br 138
(k 7 13 0x859374310b46e9f192471f23646dce5588b858f742cb79189192d4a64e5509991c2c96a52b718e40c649b5b22e24f3d24f434d64673a162dce73ae5648c96a46c78fa0c95a3e26d3596c044d494cad338c91f4cc40cae5a528a1a5a12e728991bbc1b53231cea05148a24a39ee499563253475aba28ecaa6a2493778eb4ad6f37)
(br 122
(k 6 8 0xff46c41a33331192a4ea4e521146909214b5525f44c7c7f84b0eb1741b8c348834d91b3c849a6e4329)
(k 7 11 0x46c81a2f1f1fe8caed5922e107273ab8c9185f4d96e8cca412eda144fb012aa4d4a08af94d756a6050129ebaca4a5609271174491f9490e4aca5c7ceab5094ad480a448b95b9e7210f272ca7d1811d56a6915f4d50a28e8f9d56b5996c342424d5a84d9a9024288bcf54a56c24eb73507734ad43fd06a53be5248d0b0aa598c7154a92fd6c368f25290a1fe6d20ec72aa0c41d767bbbceafd)))
(br 115
(k 7 11 0x1fc9146cb525aab28c8694b9989bc0c3fc6e52932324194b22d3791a064d87f47d378dbdc94a5623a9b7f8fd23648d1b28d0491a7291868b5152f547495a664c56a9a9032d23a0728726646fd83aecaa9694299a949559c87f4dcf212395a3e83254a7a3a9387f9acdd22176830969ea3c932cd83150aa938752cb2d8e84a523392872d8692723f2b26e2b01)
(br 85
(br 122
(k 5 8 0x21424260d0cff1526283982bb2467f8aaa6690a5a919fe2ee3)
(br 129
(k 5 8 0x47c8f8b529e6b4dc04a58878cbdc9597e8fc2cfd14fba92b47d725048ac7e022648ad466e7f)
(k 7 11 0xfd7bc64232e54f7130b26b1d123a7ab28ec543dd378da4631e2e7784accd1b20ebb2428bb8cacaa31522a31e37013487913698904319193bcf2510b93f9dec11fa3f8f74d9dea0a050b2d1021fc953c8e648c5dc652252899244a51321fe2e8125454cef7b9ae6f14648a6640a1cb64b4919028cbf480b346b8c1969358cc54254deb534844944348de91484a53048e9197e8c15065a8aa050b1f)))
(br 95
(br 72
(k 6 8 0x394d6b908bc54fe7bcdc948a51bd121353771a6aaf2524a6b607f5ac8d728084cbad1b9bc7c3f91f41a020ff1b9b9de93)
(k 7 10 0x932d4e53d4396068f9ea498f53f51f42ca3310e63d51646d4a42c8fb8cb922d3216ae32168da2527210f59088dbd552206f724c778799ac2d9a46ce31ef0372857da51919a579ea79146579268cc862a8124247444a959a4a5355a90346dca40c12cad1b8a84c8998fbad0723e95c0c5750e94c6e5b01))
(br 90
(br 128
(k 6 11 0x14b5040a23ace45cd063f0d23e42dcb3526a95a3681c544793640c93c6cc647d0d2e451ebf1b4387d2ca79948758ee8f28c893fcb5a069b15b54a4cea47d2b1271b40c771472ea6ab93fd332d)
(br 72
(k 6 9 0x29b1f42c98a32fd09f9a4258f9379cc34859ee5dcd442d5e52d374981de46fd435358fa072913263a36948b940e463bc632367f2de6f15)
(k 7 13 0x47c8dcdd5b20c266a21fcb744c5d0b2b64ac9b7f889639de9ba2a20c890be41926997183fa2a41a65721a48a9153f90e9928c9b24c39532519de8905d9a65a2e6068f9267520c84448a92259a38cb726dea23c1350ebb2b675214669329323e565529391f77a1689a092d1c6499371712d54c1d03252fd2070b989444d8479bdc61e43c8e345536693f885c54ea2542ea0c511d42acdd26c1)))
(k 6 10 0x47c9690b35bdc7a91f9b9fe948872bc5d3fd2263a244565247d8e10a91474af86857cadfe729eabb14b8f8bbe6c75cde664cd29859fe93))))))
(br 142
(br 58
(br 115
(k 6 12 0x869fb1f0c8a54b9436568f8b92560ebb2cc48dfa83a271526e86859c36268ba668dbdc3c5154b626295359990729659a2ac71668b13683aa420d1e45b065701)
(br 122
(k 6 10 0x11fa08ff9898f2d0f271a2654bf4989438bc547b8934557e3fc9abdc2fbf55620ebb4a489bdda7210fe41d1569a32c111b868fd38cf74189fbde6e1fae32422ee7eb2bdc96ca42dd8e90c5626f1)
(br 143
(k 6 10 0x11929a8abbcfd0a5bf509be9098cdc48ba328598f312724ae5a5149fc2dde24c34f428184d04638c72d8549e4f74b57e4ada70111e54a2e5598ec1)
(k 7 12 0x8dc84ef15260c6460a0ed326e434a922d1b3ae421ef0b77bc48b8bb305063dc2da2ea9305e2305076997e0c141c645c9de83aad3710785b4cbf117609179893190bdc8b83bc4ca3bbceb858a927aef45deef142d5c839823acff28f075d88bc2491bfc91c1dc645d078a9352333126e8da4698c8444a2e8aa46f17b85b16e60966559d624e0f211d6ef1a683cd45f8fe7fcae032d))))
(br 76
(br 120
(k 7 11 0xe74a4e321a39d76809c64989fb9c933acaf12620e26959c6b32ad143f8831b52645cb33bd5ea51162cc8b45d260ae8b2cd172dcef5798e48d1773c54869125957644dc6484c2c4cfd9487ba2cb745e2af5)
(br 128
(k 6 8 0x57c1c54835a2d5e4249149afc9baac34d2a34c5fbacb39a8ab8a98f2d1858b8b341c45c54fd95a1ae7)
(k 7 12 0x2a53d1fe548ff96811c8d4aa2612255fa6103fd772d3c855a559a26f795491984a04498f7969527ecc424d35668a5ca5fa6056124719a2a129114a2548d97655bde5a29452afd2623445b4cbf15669ca5eb210ef15e49cdd7e3d4579ea8169a463dcab1ef319693f4ad1331dce469372167ab4c9bc8e4315)))
(br 64
(br 85
(k 6 11 0x8abdd0122e4ae0e859237e9ee6087bc344d5153fc5cc72dc7c4ddc61726f5d8ce2e4b3454fe851ee3dcc13f5c644bd42951541e021fd767b966e7)
(br 148
(k 6 10 0x4dde269abc24cb3a294a86994586ca2fd5e96c547b89b9def72430b7890d41d7e41cf7435a6851fa435a69ca2a1267bc4cff46d2b78bd42971789a66456565da36e7)
(br 139
(k 6 9 0x83a4cf71d66129612b198f9c68597e89262114a55f8fd739e3012364c5434dcf57892d69a3e46dcf15)
(k 7 13 0x868ff17277d7e8e34d718faec44de2e31ea3f490bd51b7897e8392b46dcf1520e455e24549596a3e4549522a83d7dcf01115738f1272e75d9127a9c642c489536538c788609a666d952a611e2891de3352b01202859a641d0b77c548c9e271a2af5a696559c47ccc9193f117234cd370df1bb28f544bdc91b8c3c5269695e7a9cf15122454ef5792b73c06be51))))
(br 70
(k 7 15 0x55cb4fd0953c9555498446c919ac617b85fa467971a16578ee3d51249c843c8e34a5ea52824abc7ba1af544844abcf5112429ce499662af10c2116a52ccfe0d519116a5216eb117150fe0852939ccab34998e2cdc69105f7b885859c62be3c5c6515c439b28e321a90a1685948f742d120fe954d4c78ab04245212a883b4c95b9d2a47c2aabae71572d9a8e33c478a4d1f4b495b9e2b01)
(k 7 10 0x12104f9b5e2f547ce713e435e2559ce4ab042b8af25277254ab5d855b9d1f3f91b1663b8daf139cd349a447a8d315e428ef215d820ca51f39cfe79015202859457e47d0b1fd5622c80a4286c9c20d16378c6b72ac95a2f0b2560a2778591655bbde289)))))
(br 148
(br 133
(k 7 12 0x1351a67e95b2aa24e82a590791d9421c7750883559a75790a2c40a324ac41cfcc112650a3291a2ca599a9f9deca52d3f296919de3f0d049abd7e91899a476547e1a2fea7957aabc4ae9599fa8b1948e2aef1434688aa948d789191821bceef111a77881304a57896b57498fd060a0ddf192aa235126088344c6f4ad4af12d55e225233be3ee52624351552c9b2472b5c836cc54b80a3219abf5b5df03)
(br 115
(k 7 12 0x89accc740c639668987581c542e2b37a8937e98e80a5a450b53d48a2cc7eb1cff4048ac0cea6d22a44e061ac3bbdd666381d105010fd63a84b920e81a02c13acd48b9e2668f748dfa41c63c4c4c66e22627038aa0428a0e0fe81668bb133237ea0224cbb2e4f74042252656602b35a85a9eeb32870723f23488a39772340c9a8aadee6eadc4e2b0d)
(br 139
(br 122
(k 7 12 0x103112528792957e4de4689c8439496c851a5ba327e972511461fb411162477d5ac85321332154472a2493469843a8c78a8f77e99a5a8f21ee9b3688b3dd1322642a116e969374652dcc8831cb61504fd26cc22c2e3226f7504f250d2320f3752d1390a046384496420d12e54851a2145450a8926d4a16c7f94b26d66b52ee4da968b3f5322251538c89bdd02f1)
(k 7 13 0x113052d2e1b3948491bf47ba0252c60a9652a6a69c0489bfdca4cc80c1d3f48dfa50d078ad5c7fa2a2fe628c91f2f71524e6e3dc80b962703066985423f515a88ff909e215186972b5183151156095b50a3690cd43eab278a6eadb951a296adcd45655150a830d46c35eda66973213c4ea21b5521aadcd4891e29fa46adb94ada0e8dc55032d))
(k 7 10 0x44e6a5bbd471bf4406362d47ac862695acc2656a2d4789fa7520576c71367aa5a3dc26d1ab51262046f4d89b0933fdc686f189b949b82edfa7b982a1b2890aad2324246ad5ea4fc59c4ca7c8e5b0d1169b88b26cde4dc4588d37c4def03))))
(br 154
(br 115
(k 7 11 0xcac6c8d8653a865166ff4684d45c848f566a5a2cdfa75408bf2cd56f703688783c3502bb08b50922608b31e48ba848d916c131d1a47c49c1c95a2626d270345c5988789a2ef740c5447dfa2461a23c609228b8a884acc8bc1c4d97b819661175d95a2f1540849917170f2ab3054b01)
(br 133
(br 76
(k 6 9 0x791426d3ad3120e818e37ea1286d546990d9f95117e55bf60e9891f2d5d7412566b8b58f869a7c71a268b3bd432312a514a28d60e4c49896c72c84be24cef235d719)
(k 7 11 0x24c86942d31762ed42ab23248ede718819fc41e46e3439610a1b9c34e34062e7f841916a12eb0347d568d1159190d8ca8243486a02d38b846a845cc0d01282669fb1f55a042fd022d438d1a40a16ae2a440bf63e45499a2a36a0531232c12d501818a91fa8aa047e8f2a52124354a6d3054275))
(br 139
(k 7 10 0x465372275b1d640e36424155fb1f1d68fa37033fc54a198d8996a4b54b8693147cef5595b8dbdc4360e2fcff41eae3048697f8a9ee84a365a8f8334c13a89aab0a929612bf2825451b909428d7ab8c558c72cd31296820a184dcc1ae2b039b84994b7340e9701)
(k 6 10 0xa1167231168327b4d166284d652d194d9167514aab20e126b50c2ab4c94a6089b22d132a542bb12150a5a434ad9428b4aceb9190708d969432355b8c9b859a64eb5a95701))))
(br 160
(br 133
(k 7 11 0xbf2aca6d147f913a2a649092110b2341d1a3c4cac5d034054a98bf420d9a4a8ca549457891f154af40d1b4fd6a1d4852aafd30321304f10ef34ab280972b54685f9d490a648520e60aacf12bcacc5d4b0d12640e4648d32126f12ac46c054ae5)
(k 7 12 0x11f1168d9078fa470d2cd0321a4242e657075d88b2a42cd0796ad4fd80a647e9ea4aca1868f5968fd4347f558e54345a9337ea129e8a139cf58686172a65761332b25ae5052a84e795c350780bfc4254220eb5969512c284936990b5868c7849ca8d7a8cd14ae502d72a8977c342259a5a830a123ca24854688952982f58f82ce1ab50af3361a1e5757ea945fb960317))
(br 166
(br 76
(k 7 13 0x71c84f51217bcb4959237bc6478c042d4e58f890b95ee4b45ac64426331f38dea44e02868a11a7371ea57875c2542488d381d84ada6e47dd686a575126f01484ad959b99099689badd434ac9b7abc62b171199085ac867a34c2d94a4bc84a2526f148dca2a4aaafd23284e510390aa2b52a244d5e226a2c8523b2bc61a484af24c89897a2c81508b9cad2157bc44365e3be571921a77c8c4351977c0e2b0b)
(k 7 12 0x4c50d425274844859a1e2e58089ea84a5c7e1a1b5517a8ab1098f9ea81c8d2b1de1fcc17aa0737404909434cdeaaba5657bc62b1710286890c36964354b69881c542ec89455430d91822642af2ae102909455f152ca57c35e30b))
(k 6 10 0x2cc3f880a665f0d1157887722a5172aa14c92b3bce555c2c5088d2c2a186a021ce8090178c345cbf4e59ca6234c99b9c9ea3e99c8cae8f598bc62b17))))))))
(br 90
(br 130
(br 93
(br 80
(k 7 12 0x10744d270fa48cba3fc3abc44f906e39faa446ce38f91f3f60e8cbe423c8e1ea44c4ce35b89f839ce2671f46c516a21548348e7e8da031341cef0d10626d1f8d9fe0759f9b47e93715899d60be8357c54c8cfd83b1cb99152671f42cb0c1d1e4bde21373341ceb4658e24f2d4fd0b41e1aef)
(br 74
(k 7 12 0x151a28e4893d43e51e63cc4868e3968f98da4e4fc77cb4f93963e1265d5b47c8f983cb4fd1330da8891aac513fca8b1ce59898459515a6a5a4485d41ea20be6127e999461b1113299a36226ba5cd612249926cff38c7c9df0796c041533341c7b288d227d1138cba91)
(br 68
(k 6 9 0x10e9b1263791305171a94ef0d23655dc61b60e3ba4ef91114d91e3b9c626ce323e3e93b94898f14d91124d1eef)
(k 7 10 0x28c2230d5285922296b1d32830514f8f905951bbc6991577a7cf220e590b236a7a5453e71934f54ca3c1a91b152e323e7a3e480aa65a0c22621120a64917e8e7076350a28089f3be7a7a9e42086198a227893180aa4da214750c2368ea73a64918688fa95110c2728a5809de1b58e79244fa9b))))
(br 128
(br 134
(br 82
(k 6 9 0x78cbc50ce39cc5d2908bd462265a8b3328b1f0a123caa42caf16d12082550dac12bd2642cff27137a8a4e22e9338d960ef5149e3f1b)
(k 7 12 0x1130c19793550e2e9bce47784dacca2b04448b7c9d6c59d2e269bcb447953304c294544ace26584c165951224c127e17272ce968c711388a5a89ad90b47df20c28d14491225833315911349ed72d32cde5ac968ee59c9d3749893d6c48accd388c6c5cd2d9b8288cb446a25546c5f6b61f5272d939c6eb))
(br 150
(k 7 13 0x4dd7d271534109b5491307ea9499c75315f24f6754c9b131a5936ff1364cb1c4bab6e3898971ff6d089b4d1636e525e4451fa9bbca1a4e23c514df7d2a76b8d96ef90aa5e4ba49c71268c7267071073c98226d4254c4cffb6899c7c8ac4c5495ba2aa307584fb35)
(br 158
(k 5 9 0x9a823ceaef93c541de530b25e49c6c659535667211e11564ff99a169396d49c72d663717)
(k 7 17 0x4c45c4e398ccd4514b291e2a2a3e1e62b35060a4b3349d2942ceb23f1b38c4ace5112a9121832742d1b0c163c7e8a47c47e368ba4ef93ac45e6a93c5446e8a28693be4c792a227291b45d139c85bbe4e54de52513ed748ba963c4a9396660ef295049ba7317112ef16d8da26b33ad150e2758793ac9a88cd6ba8d))))
(br 113
(br 114
(k 7 11 0x12912f85a2e8da4c5589b137314de2e0b69b899178dcb49194d48c9bcc6268d84b9c444a8359136296673146e2ecb25a48e7e9aad67c923216b5cfd2d38ac212f3f4cc52c6e822530b27afd4cd1b4892d4cc4bb2ca9a6e631f)
(br 107
(k 6 8 0x31c55c7cf54e459a2e63a844b88b9c5561071747d3631d4298cb425f0d7aa3e8ba6a4bd174de5b1b)
(k 7 12 0x8bcc5251fa20e7f232bd372ca9fc6c869314a60e4be162862e63a3625c859dcc745cb78f88aa4b0b096e35159fa87174dc52c6d3f6309fab81865a9f839969295723691acc9691348d1b20d42a99f896c8caec6df24542d8d713093aec6c3ec8d8e224284fa4ad34ab9973d10626cebafa6b2d8b81f65a750e21a54258caccb4ea4895499a1697a26af2be1d65a65c6e1b39)))
(br 133
(br 114
(k 6 10 0x4f413ea27cb2c4b92a2951f1f1de20c4b94a8f0769b8f83ba5c7d2941dd2e919c49eb0596750c246c8f20d824b8777892277a4c235821f43ed1494c35172aea223c94b2de289)
(k 7 11 0x2fd25126832062bc8386936839dc4d89b2be1a47956ef25428a777ca7e53cc795e659de1a44cb9d0d574f62e177a79d6064fd232ad1746525117b1a7e60c35df39077d5d0a49a26869274344f5e24e61a7550a3657a7c3a88f45c9f8da5249c3ac0e1ad7))
(br 73
(k 7 11 0x15b18f1b1f2639278693681ca515136ef11759a061f4ef638c74a9f22ba9ba0ec725af9227031fe81860d6e266595b83c36533924e89a0645d3744e369f23611a891dca7aae9b4662611265a2f0d26c938ee4c62e8f0c14db1c7cc6e3ee5)
(k 7 10 0x27cab2549b32c4dc4c3cc0c4da722ce7a6bc6c3e8da3e52225c91c5c7895689bbc35c0dae18c3d8d6772a49523681848e5b0d46c92434ef55b5cad9362549b24903398a325ca526d1e305118db963e89))))))
(br 124
(br 128
(br 150
(br 76
(k 6 10 0x3f85dc6cff20db44d8632074f49e6a888eb2825974f1f46c3bc84ba1367f1ddfeb9256838bb10f538d86d2b72788a073124e4cca8dde22909070c28f32cb32fc50ea64345db6a6e3745)
(br 58
(k 7 10 0x50d832aab6ca44788923d2728cde28b2949dac2ad5241e4e286a9c6d2b4dbfc4493e0da5528aef5b5428194b46c29d0d524ac86a37430a681a8b8316d8da3e81ca5374716b50eda41e8a759fe93854a1c50a0e9b23d7335)
(k 7 10 0x10d21a950654d92a13542870da1e4894dca4254de9aaac4a4ca1fc3790e611b52a136cd13e953c8a88b3989347f9265ba8e4ab35121de2dc9baf90f5318f4702f4da3e83ca4fa5120e8f849d1e3695850c547190e4b91e508b6d1d534dc6ebe5d)))
(br 134
(k 7 13 0x1414e424e72a89f44e54265a821cf3944499d072a2d182105454487732c37abc8724c73a4f29445221bc9ca568707b1bd232945d424526e5868a5166a26b45a0a529907f3e8949dc6f1cc631fd2247d292ac634454539d120aa32d4532183174a49936a9492a56283513dca38a2d1f1f1b4a5962731b1174a6734b4de3e698ff050ce4ab2b34dce75)
(k 7 12 0x117a5a36a1a8b2522f152973524e9b81fc8f8b90e5d9294b1a69b4dce326e8f8a1c7cef286cb11fa5a669b38e4a57c8fcdce38a944fb5d2724de5693a66a1865c6c46e9669a6e83a448dc4442e429392b1276514acb8d90b1971b94a268acd)))
(br 93
(br 134
(k 7 12 0x15b3d4a88eab93bc1dcea26d5217c83448454a91f20c8f24d322a4b92544d887549d47a88713f07969de7ba668261151288f52e53256c41d2a7794430a65131129499a569a8451566f2dc9311e998f83aa6c957394a911a612d378b43ba945194830a24832147b4c8932526f24e9f1d691a6642a36c70a673a8a969dceaa1)
(k 7 13 0x69c5492c44499ea3d63e50a2a25325484ff23e959df112571536d349381b69e9b8d8699b47727ca90855c9062251f46d2936a6c429125444fc6ce33fc7faacc29509b5c9294192a46d23699de8ca860e1a477a3f818a8ad957073bc41c9a2e4a12ace72b88cb44a4ff23e8f2fa28a55154c891c7c39ea25465a94c1d155c90711948cab1f0eee724d222441551e41a64779fe639d48390b3b87741ca542fd))
(br 113
(br 150
(k 7 12 0x31b172361b62f392421422d18f47348afa672b318a984551eb69b32d2b8b89b55a0c8d956305314d892a6dfe7eb94454d223707454a2508b9464b72a49b8ba7c1e49b989521344da24b99083ba5d82939811d6adbf49b2e537236a913e20cef193054275)
(k 7 12 0x22a8327c3191f51eda45c8fc54e51ea7fa2b5d9b939286467d242265ca7a83ac5d212e8fa1225d8c9421272ec64aaa57378ad34448ea4ad1f11291d4441b2cc2139949327ba0c49d062a59675509231ea93a0d8249422a9a3aa531914765c8d230d090a4aab89593c2c2a5064ac1e822ad2724f2b32e32535478f9722e5312444195195a731f2aa9aabe27cea20e52a12a63bb2e46fd))
(br 123
(br 114
(k 5 9 0x1313fd0b47d17093a5a3244d745ca6e45d372ed34658918cbf432e2e1848bcc5218d9194de232d)
(br 163
(k 7 12 0xcb2064551132cdca890341d114dd9a284a918c9b1369f96abb1b3f44b6362cc83658a1cb4fd46536ff0ea5ae361070b46e22b99ce4d53321ca1a0c8da668ba4a754a5970d0a5ae9177e8eaa6a0e1971b445338694f26c4d87f1426d2a4633a97e5ab9)
(k 6 12 0x6d334fd2e49bc3491a8648e0e2ad0d4466e18c92d349b91941d374468a44495136ab9a9decd24a98a3252d0b48e52fd216a2a66565299b84d0a7511d4bf9ac352363)))
(br 133
(br 58
(k 6 9 0x465150da515473fe4a494929b5cb4d0ee514a2c6d96cd12b26e4a20eff418ff6597efd1276993f5451b49e3e2843fcef5146d970d)
(k 7 12 0x10d49515077488ce41a1c47ca186c5c3fd06729fa8a9de36a6472877419421dd97292868f91f2e48f1facba798747d172ca8fa2f4b4d886857949de47a457e3164569ab9132ff0faab45c65aaf292c688c3527959fc48a567297d454e536848d0e4cd1529669560af5092b8fa0cb18953bd5e49c77ce63e9124e49d2b48c461a89))
(br 138
(k 7 11 0x9ca6f1f49d43137759ea4da871711f7389f69c6c77a3ea18ef13ef553c912fe46246061f4318eac126e912fd118d88dd45211064d861479e4a69515665ac11de4a4f28d98291151d3a66567f0fe4cceb4449392d1b54275a38670674d86777a85519c88ba0c59132a6c8433a84a50e6a6c46560f2511664db350d2be50aa31b232af4452289)
(k 7 13 0x59cdc8cc9c4de66465d626cfd65c5c9bc0c556b61dda681c1c41cea7292217d9b1b21a185299c839d430d40c819971726e8d861869d7473a82e939869faa129673a6cbf4894b2db03728a6a0ca681d206753ec944cd47ae8eb2833346ea21428d9dc6128d2739e730d28e9598112661868ab286a94649b49ceb2d15d3e9191371796b95131f)))))))
(br 136
(br 93
(br 134
(k 6 12 0x89142488399dc6344d342e697292ac1125f3d84491e5139854a14d618e8f35d073bca907a9526cc217c238c791906450f675cd43fa94953889b1424793745294508beb93d4da99)
(k 7 11 0x14a6bbfd1f1e254a1c5292a1753eab0d3291124550e26b154ca526d1524548ca54d22e4729358a9a44a9ea991ca892a4da152e52a3252849b0ef78a47152ed34478f54da6a172a517255975522ac85c55df3d1725593125689a660220c7b84d63aa71314217c8f26d3251d572b27dfe2842ed451934c5de66ad87395cd529839071572b44ddf2d))
(br 128
(br 70
(k 6 10 0x57452dca26e99d46830d2a24cc8bd461b3d2562a60621aa5998bf52dd7251d614b0da897d72cd49b93725656999519ac5418d2925255e04fa167511327f5c99b2d)
(k 7 10 0x40d1524c9287db88ff52e2e94cf43693d4cd124f489bdd2746e2e2cc4d8e68955a530d135a88d352cabae8ef4d43ed762a34ca0a6e55c9434e0745669ca0c27d13679254a89ca6392f778a2c1ceb9aa1e5a5d26e39eba14ae516693a1675a374505a1966a1fd4a2ad461a257311de51e56a9a1b27256574e52ea1b51041985510daeba2cd65a99))
(br 123
(br 114
(k 7 13 0x919f43e899468d21f44dd3f86a447125a9912d445f895438598f691a447942e9a32c599ad564d1b47a9338695b4fd3148e5a2f21ea645d05a8d2ad0b48c6da698491906295964348d598972357e244968da99234a54dca41e8da15c436a34d26cd22ac2fc354a0c6432968f9251a89)
(br 107
(k 7 11 0x12922b251ea1e26b92d74838bf26c9b9e25ca526b929eb4d16646d2390a7e456065ec81c55df3d29a56c9b3491a15143e56362a5324cd572d0a9168ab3591b60d293087d47c9b4485f122949ac61095a8a2499aacd22fa332b25f97d2d057ac973514c877099a091b9b9fd4b0d)
(k 7 11 0x40c5593f92aa48aa54ef142495964a94d4f567352963d9364b94a47d3f41c9b3b93f29e9bc6d670d1964d8cd4d525598a97792a41c9b232b33bd372561a17e4f0cb54c5c55a9691bbc634dc4c956b34a507470d64552d4f5de284219ae0e2464689bd1cb74b26f1b12d91a369aaad6658c85d1d2f46d369f)))
(br 73
(k 6 11 0x26c92937b19dc4bb1c3fa36b34548abbc41ec6a591f31dd65990d899de09e1a4ef0d21aef85a0c41e2e1365185a7c4492e434ff42d032322249b4650ba5a4f139491b8f9dee5)
(k 7 12 0x10329a5592b94aa32529e12f517f9e28d9df0d2269584d4a54a2555191a4ae522e8d84a82095ec67946c4db4e0678c54aea1623463a8f1f1de4ac545b91a528eb15242e8aa8d1e3f0d2632d419210778fc348f8a5a5477c7e1a69488a916e7720e141a8c5d1b7ac7c8da0e819de85c5481cb5ae52ca594a4c90c49d458689bd45197ac7dca89)))))
(br 148
(br 114
(br 133
(k 6 10 0x777e8da972a3232243689991a7e3c44f4fa591b52e609d42ae4653424466591b52e4984d1f582305013c5128d112304aba6c8949a3e918b98192b5059626d1f4050332c81c8ceea5)
(k 7 13 0x184e32b62cc36a6e2686a4c2864f1763f69691a6e49a961a8d8791367146bd4468b3389130fac148e1a575358dcb45996744d377bc0c968f5869e27ea0249925080d66067fcf48fc347fa9a60cb4f1126fd3a89b1238689b7fb8c3ec04931ee9687d49b0438dfe8fa062ba558087fd45ea89468ff2ab01126fd1fc24f0d658ff811ef1f1fb03282aa926a69e27ebd54b17))
(br 99
(k 7 11 0x44d0341c7fc34fd35c1732d7faec90a1a7ec04e309b92a2a83859c0471c5c8dbfe5a3fd171c48fc05257e9391fe89b9d030b97f8ff809c72d869d486893819fa1ea40e2a8921a83b8c2ab134da4e2e224c12cdfe8d)
(br 89
(br 70
(k 6 10 0x7a90d44c5c4b95e3f8ff46c3fc0cf5a3935283036bbdca386bcb4af4adfe45deae324226caf1ad22226af41a4c86957256cb185a5c0d1b8b95921b2b44dce226ff4d65b01)
(k 7 12 0x9115f0138c9ba4c1c61a3699a405fa4d88340c913fc5c09348b9d038689709a8321b01968934ad017ea649aa029e89ec941c65ca6e432d3684da43171370166903232ff246659d695c5dfa40483865d0c9344c7f26dff2d2c70325624e5aa8a7e50c9b7bb9e1a75))
(k 7 11 0x48c80b047112657a444b883cfc75a47178f923177077389ccfd231feeb2ee5a751ae8f9ce969ee85a029912b42d12126ff3dd016594b3ac5369691c2e3e2567bbfdeaa50614496d11245e3e9ba0f392172b3a89b19b172830b8094b136ff2aaa5c2dae242891633f9ee26d26910c29a895a96167eb5c8c9264d896bfe1a7e86d5fcb3a44a6a4698cad4b35e16750fd989772ef1752a0e75c04ef03))))
(br 82
(br 139
(br 154
(k 7 14 0x3dc93ab325122fd1273fc853123e858fd3fc8f93f0d4989327c41a3f0d71d448f91b3fca3bde4a23f51216f1868cb47c9ec2cff3c5fa7513e1def1858a171881cdc4fbc5262426d27cb33fc5486913738ab81966584419573d1f54b284ff2c6f14dc50877659cf0d3a90b3fc56d32509830d4dd2642c72877a0b2dc701)
(br 160
(k 7 11 0x1cc944f90b3fcff2108fa0c9a1828349899bd4ff0d1de13e9b2ad1b7b91f2a2f5495c616ca39c6831323cb95273d21642cf71ff3d92925395fa15165c2c97bdc77aa31f869d4959212a51a668771eb1f3de1a892ea46c65995521e4c2a349c969b89b4188ff9e91aa93c64a0f238b2c7f40d55728a97e92b2568fd2d332c657ce4c7c6e1b01)
(k 7 11 0x47c42c4a1430d4de7a931254c4f132dee3f5214c616751ee32e1a7ab8c5093d909ea1a7513c52192a2449a1648d964d8fe5443fa7dea8fa062e6431513d859637b93d7a83fce5fa3f454696f738c85bc61a3349b964469cb394c49b9ce7ea373d075a592f9ca7a225ce3fa3f0d808930c64185d3f9363aacc8d936959c69f47c5f8f740cea3f8b9789b62b59)))
(br 133
(br 166
(k 7 10 0x44c28aa43a89f9aa562c74581c94aa89f78c54e50ee27afd0eb25395fe455e20ea9b558755cc84418cb1e24d7184d11e4d97e51498771df033f93f2bd03448a922426a452105b3b88f36a84b1bc4eb0d)
(k 7 11 0x3dd3f137033bcf14ace517e40525434efa58fd78997351039299a7e87727f0320283c7d6332e1b410ee5149abf5524d501729de544ca9e3590ca4791222493404ee47d063fd061a992462264a28c9b0b6971367f26a675488f2bc43682cb72a2aab))
(k 7 10 0x9b9a9d52b2420eb1f15f2a8f74bed301246bb869dc5f8fd8f9455d857ea27bc36027aaa495a2624e2a48513455ee91acc838fd549ca394e78693d287410bb929cb130a7d063639627212064ce429392189c35ee135549cb1329a48ccb14265cae830d71893a730d49466873cae1a72d0602ff)))
(br 76
(br 154
(k 7 12 0x26641e2695a332d06589a364860624596f70bb50907ab99695a62e319644c95acceb96c049099632d0344dee434f73f63e49c81a7c913acb8b8ccb4ae2a142835b4cb47d070f1acadb1580c5c419724aa0247c27d566997f0709f83c8c254b94fc548632c7ea0c8f86520d96a91c641a7c8c8ff38cb97e99a46d03184a15451f24e1a774b881830de68b412e6f11e3151e2669732121b014c4db0b)
(br 160
(br 133
(k 6 9 0x9fc84958898cb34419424abf501256225073ad421443df1a97658635969722477cfceb8192f46c8da4e3f0d)
(k 7 11 0x4acfd25647d235dc350313195836b1cb989895d6e1b0125a1caf78692d27ee33dc8f9cb3d7a9fa13346eb70d396031712b7ea2620c91a7ef539e1a4cc91a0e4dc343a921a8c4d1b96898c5d1b44cfd1fb1909b99a270d7b8549fb1915644d37213942266697a4644c7ac8ee64ad970d718999d70d12b8da2683cb602ff))
(k 7 11 0x2ee5b13296516a30d13181893c352b7190d3d495cb5771907b899732a32d5d9731972371a072121a7a893c65214b4f51eb317b90d3f52d3dce528f218f8f741d2b435373d48393f86bc5218ac5c52cff20e24dcaf119b2390895d163225478a84cb24c55c0e2a2eef111565942486a37324303142908fda8c7e1b0b)))
(br 154
(br 128
(k 6 8 0x15e8fbac49b050715283a2a6091359b9ca8a5a3435f89a1683bfc3694b43495a0785598f18a8395644f6b21560a0f17)
(k 7 12 0x197170fe488bf40c81a0e938bc54a391b3c62e1068bd0551244cb7f90d3c453d19598c1245364abfc5a28e3faccef20ce52543ab5d56f713e4b68215f41309196086920eab9091323230596ff25a8ac1cf18bb8c3a9724195640c8a9d679308971fae30ee4b9ca753885490d3b9fe5ca5d222e4728da8ab2caf78824d36412e4e30934fa3c7d1068aa55830b))
(br 133
(k 6 10 0x10c848189554bf44a9394ae46759de5364227c4f9b583251822ace392a324b9fa80b946b901112c1136202ef1dd1241b6849080c0c828913e71ac8b715e3a956713049f3489740c9f405730d)
(k 7 11 0x40c97a270d46c3c903afc8450e36e52324b67e536422bf2d3d52b32e1a1c5cae325644c4acace5afc049e9033d43be5ad74492d1964949b969caff0b24ce1a3fe4272bd5c63d47adc4869ea9fa4aad9fb471fee57b859db49281c567254f73acd196b947c2a5968fc360317)))))))))
(br 102
(br 128
(br 80
(k 6 10 0x45c2262e7fc942fe4aa29171de819672546ca43383b8e69325c818b88d093469df179b956a520e8698e9488d4a8b31d6599ae4a8b88124f37206d38a8e34dd4b11)
(br 95
(br 82
(k 7 11 0xa8c7c4da531b4841e5d671a0e32e364ac7bb2dde55c744a526535292acff1120652e9a19d0348479948a955c2c8ea1a9294d94872c351b4a67a11aab4ad1b24e6e24ca5a164dc0d5724e81a36a59592a69b99b2eaa0d4e50937291b38cda710fea9434468754da041dd527c8af86a268317)
(k 7 10 0x49492c5c658cb92a8a46c1fcb4813ac74096061d65a0963693a8af91362a8791568ba04ca1fceb46c445488145d262a63e22ea3216ab12ee52ce521444a6068d9951547c5666e94a8a5dd29aa9d5f2144515f28a9d6651668aa362291))
(br 105
(k 6 10 0x1174448191f8e8e551622a93048d2228f22e1bc549571f256af23e77a4e3a20e2825b9ae568dabc98a0f0314d8393695cb5f295)
(k 7 12 0x8d2a75f2beb74a890a36959d48d54c744496e57c32e3695a3e7521d52f908754c4446ca45491a20f17819618f847a3441aa622065a053665032a6df275071479661c425d968f8fe754da942cd528d22e7189b42e22294f98fa56821f24d91a0e62295083d0e3a26d1f32d2b41df254d6d88aa65aab))))
(br 113
(br 85
(br 136
(k 6 10 0x4ba0f332424cdfe7ba3e75a1741266395ee75a0f2d1478ba42464f572a3a95c8c2566a90845bdcff729194f83cbd441a66ff41d5337)
(k 7 11 0x247374952b0b34bc34ad88b91a1b07242505219a88f2a4953ad322ce5319246869478491910a4acb433a84cb7f842a3e50cd4912960e1f49528499a2a909d699305eb1715e0ce992054252a3e65891a1a95a7efda0c2c7fa0e20e8505b40a565a50448a563e51c8bbdd971d))
(br 80
(k 6 10 0x15f4d7fa2e0a98ba7c839aa344dd3e990514ddfe8ba945990642d4b2926e3dc54a0e8e2347aaa4a526d0b4f97e29b2d4248cbd65711)
(k 7 12 0x8d11a951411a5112552e4ac9f3951b191024765a8c8a1a32c1244ea1d4c123a41d1d4a9224de231925a5052a88c8d1ab30b33a8185fe8bc65323fca089f7fa1644c6447cb67ac8c91468ff0a29ea994193e72c64959ca4393f2388aa43f90b212cb213114ba944755e24711435093f54a47ccb283171ee4d43fa66f772c4552bf)))
(br 123
(br 85
(br 101
(k 6 9 0x1172a71b42c46606204678b967471fe73a362be99d8df28ba169115342d1b2784da062e3187359c744888ca4636474a9c466621d332fd198b8fe4f44dc6616e5)
(k 7 13 0x9f26a35a0c43827c8c37cdd062670b46d2306a30be50383a548a85499d1d25d171fce211a379d52a4193e9b11154826aa5173e63a48c8d72854c7c8db9c20dca7c9531126e4ddcb0348942bf0c22852215d4707fafcdd0727c9581823a069122c2a4754899c20d3746a7c97111ad8f940e6e7a9fe46b3))
(br 80
(k 6 10 0x434b33bc599522947fca50739024ebf59528bf88858d7e8d26ea59490e91264266164d86b26cef2951b8ba6e9f)
(br 95
(k 7 11 0x5721a12e81a3adc599028691142d061f34b32d0b46c1d50288c363a236889e48172a9465a36167374350b41892cdc3fc351b8e8f90c31172aa441911207294d88da6d6623f0d10286a36e549420caf35549172227b46c49c2c1b52644b2d4a91)
(br 89
(k 5 8 0xa59fc35a7ca91138e87527dfe94a364744ac8ccb41c648ea523962244e5a0b6751fe4697)
(k 7 13 0x1fc3887ca0c225fe8da349954c6446df222e759ab9c4c93524c8b3a9121d4934762ea509f89a3e234f94444b8910de499d5f239d330d0e712645a34998981bc6596ff23a43a2249c6d521448e9fe8d28297106e7578e711685a0cef0f6770ee8bb2d4a950e7548890b2d04ea88aa41c47528a961a39c545413aa230d0ea1f29194adc445a646e82a53287f09c9dceae712e4cca0a3ae74b61aa92dd029b)))))
(br 133
(br 85
(k 6 9 0x11121481afc4f9034ae465fb2c830fd0de4ba54818f84aa6cbf8189519c59d2b7ca5c9a86781d1c3f51da0a33173fd9675)
(k 7 10 0x5b99441d2aff1cc7c9962a4773a926970b723aff5487ca255e88a0c4c8c149a84a69325194a2947ec7d034452a0de4fa9543230a5838fd10252cad131f225ceb0724d2ad30f94d5228e98114a770a548c0c5295e2aa91284caef16e8b949210ea51c7641a64448833aaa441a369f91145a44a18689909b45122930ce295063bd178ea248e922518672067f52ca43bd964996e8a8b716e91819d502bf))
(br 138
(k 7 13 0xa50ea5293e951de245ce9b2cc3be668196629636bf0ce2449f8ba2241a842fc8ba528d5988fbe42bf514d66f0332cc155946102b707cc5ce540d1e4d8e565906ab4c8930bf91c7c34d1e4ad7e4a937030ab22d1e4d92a41b9d4a7f2be242f50b795c0e524dca120648cd3102e7286b2a50af284a583a0665ca62e09abf424e78e8d3207552fc2fc834cd4420dce6597d17e9928a33211de28d7e52a45f289)
(k 7 12 0x1211ea3d652728e54354152c5c3ae0e84c747a8732555e3a8e510d4b97e379d4c75489927aa0afd4af92847a852b94914d4cb3ae2e39622262fd8e84ac6465a2e8eb9ce514a8dafdf246d030a34757e41a647c9de40d6e2371959a443bd360f2ef40d1b5fa94444599fa8d3bd221d6ff41a865293))))))
(br 96
(br 82
(br 130
(br 93
(k 6 9 0x4345167a0ab1341e1a4f94d23f0d22ddea10e677a0e0cb2735c44d27419dc3bc1e1a9514294a368f8f50da3fc7e1a9b)
(k 7 13 0x8f1cf15404771de4da1a3ba3655c7c9e91b139bcd348fc760250449ca632d35071ae2aed70db1f41d1e1b49f65cf616751fe2353d3e54241d2a142469ccee19c4fc1cd71dd3642ca94189f13e8d475171f28b852e3af945e0294a068f9b43b91f379068bb951e06f1725cd741ca29226bc7c16e2e4b91b076cb3b9ae4dc046589b81ca61a93))
(br 142
(k 7 11 0x1fc3ddea1d59685a5c45dc655d1f4783191ae365854975365daac838bb172f7ab941257078f92b296f744c5c9f3157ab4d011ae4d885a3c9491749a6eae42d5e5c8bb15989c550d7abc44052a9fa56558f92028fa568aa548f3a91511e659570123e89bde2ee7)
(br 134
(k 6 10 0xe51425191bfcf92d22b92ba08f53f976ab3c42fb3d4564678927504f12b8e30719ba84d34988b25c4cea29abc4919a71f3fc5c122e324d42699214dd238fa0729)
(k 7 10 0x252ab0eb214048b8930fa9b94bc51f0fa1b4368ab7b92717a6869be4e3177239ebd45092b38d378b8246aa45c8b50be42849b8ba165d39e7a08b5594337206534f23288b50c8c4796ee71de55dcaf13e8e548c9b8e54dd263fc5c4ab9d1b15))))
(br 130
(br 70
(br 73
(k 6 10 0x1dc80a7c9490d45d0324a6c2d906af1424751f2e30124aa441a3c9a92d3fc3bc4d1708f86a2f1b41e024d4759ca2d09124c348f94acc4f9368f89cc4c40d223a9ae729072959952c7)
(k 7 10 0x4bc4fe344fcb432aacb71de1cb574f92a5990d3963e8912950841a7d5e2251b54853d972355c2c85a3e5b927153334bc44ce53d8b933133acb2d1f1572d72913167272bd330495496650dac3f9d6b7868ab1666b1669111e21acb599fe6b01))
(br 74
(k 7 11 0x31c5987f63cb48d98f1d15e5acb7728832dcaf1d63a6bc7c8e91f0ba7f11341a4c912861a3991f0b26a1d441a665da682100ce3e368fd165a0fe1456654d14912be1a39d2d2361bd8e73aa47cabc4593675a16b78ec042e91d248e739907479ca7f9ae7796e4cd1f24c43c1c185524b485a0eaf2ea0c3686d3b9ea83a861abb)
(k 6 11 0x459524d93ebb09b4989b1751223c17556598ab22a241e25d47596a93a917286b311755a2425c8f559524dc2d1f152245664d98e9315e4daed0ae5)))
(br 114
(br 70
(k 7 10 0x2bc5495f4112678ca48187d6591232c3fa3c89a7aac8589b7b912808cb3dd0155c5c5592d13781349254052d9a8f1296af12d71aac96a6e52ff05b25aab7192607565c2c57b8de238c59ca444d965791b59bc44cd0b65aad237ba3f1d)
(k 7 11 0x7d0ea85aad193c442d033fd564649b0af40cfa96aad03290f74a9e23dc7f24c894b835a6c4d1967aa5a7d558da3dd2d1eb192162e4cb4fbc4858f77a96751cf765a5aab3ac742a6161d4932be2e474549d41d4ba2a4fa8ec643f91b809364ad1f45c599531b71cb52e20d1d1ac3fa3c9b42c5488b20c8f96a061971d8ca167507f42d1e1fd0b6587f4d9f556f9))
(br 122
(k 7 12 0x3abdc3a8b9152758bb8c464ab448e3233650978ba252a2c317428b70a278a6cab8a8cb0b3558f754a3e8aa145d8ff8c9a69992e8fa2a953ac74548ea2dc5c89b172978b9ce7f8a90d2dcaf22e20c77152754a90a5ca5c434a23a8754f62ea114204b2b27b1d42aadc61193aa841528783b4c4d60ee71524f9155084fa84ea22c8f55a1576f9)
(k 7 10 0x25c7bd951f04b98d178c9a73524a42dae4f8b93fc42603174566a46463c7c41abccb8ea3457821d02af719174994d5d87f11d30c642ddc72d4b89b2be8bcb5a64fc9113f7b88f38e0249945172ed42f9)))))
(br 92
(br 82
(br 93
(k 7 11 0x35c42c74f53942660e6b92a154771163e4ce42cee4fbf4d750c8c4a942428de242f51f2549df113f4ce1df113d51f3fb4ca6848516f751e3a22d4220e1b49a8b26e22f11f2254839d4ab264f18e8997e850a0c8da6d072661ae7)
(br 63
(br 120
(k 6 10 0xa8c5d1113673a2257489c5dea46d21215ca27297c7454b9c26c461af71238e82588c2c3681fc75ca1ca95d34369ca90c75ea4953529b2b3be231513626d5301)
(br 115
(k 4 5 0x54bf50d4242a57e3b91b2371740d36f7)
(br 105
(k 5 7 0x3d44dc45032622051f8e9f20daf93dc6bc0e23150f788a3e1172b2fe070b)
(k 7 13 0x1012231d3d441a1480a3a7ab942cc833c8814290120ce354915106f572cdc1a4793f47d4585f195024850d21a7e9527acac86c0d1707e4562e9f08547e163da3655b952e09b0928e8ea1721435510d245d0220d2b40cef88c551b231118e91f86846a1a8ea0481be4ef8a84bcac8591781d2dfa3d48dbdc595faa8c2c8e877469fb011d5523e51b1e5093f50109b8bc0dcabf))))
(br 58
(k 7 12 0xf122e5050af72562033d558f95f9e2e510a40481b4cda4f4fa78c544da16425012fd15485460837b8a35f9a655d055245880b9de2242773dd430d0818a9ca908e5196a911e33a15560a97abdda6136a927246e42f77386f146458834dbdd0138de31d)
(k 6 10 0x11d10b36897429571508d59bc4a91410e2cb47d2e429e2e511d16e85c552e48d0a1fe8ba1697729013d5521f4e52147ac75e2081286564f8817295278c8dfa57))))
(br 114
(br 124
(k 7 10 0x5f41de16959fc94a3a7e90aa0b8c7ba2e8d8659f6062073d0befd0cb1d91a82ab12247d3632c4962ef7454fa22c9112281aa4eabf20235e2e8d90385b4c1d47ba5e422fc2a5564db8e2e1dd178d8972ad1b8188b2162a26e8fc0c2a52e699365fc6e032d)
(br 142
(k 7 10 0x38d23156b0cb44b4c34127a1966d3090b454fe42dc65d87f1ee5d9b5eaf112e2ac89cb4bf7b87f0a29f2643f65a7aaadc65d92d25aef3d62a8107a9eeff4550b5591b3bda626c1ac2c4fd237bcb4919472af2385a62cb113919c6137138abd5e275)
(k 7 9 0x17f014552d24638d56ff0fd91c2c7b8852450b559a623e6d21abf34c45da65757e96a8c5061a3e87545e5aab40ca4868ff968fd214428fa7f9192d22a17e167f16e7e88555b8d2e40c7ea030b6992d16e44e5a42c5cb6851c8c9aa569765c2de299)))
(br 122
(br 93
(k 6 11 0xf70c6431d0c24b4a154be4475cf110e248c869f29b0eaa9738a323c9555807783cb5153a8baf944445a654285)
(br 113
(k 7 12 0x54be5113f43c9fb1d137284f12a67a14317242f9969fa25aab0ea55bc5372fe3a8525a282969d425e6b512461b53ea3c84485ff294562e29b3723626a2ef12fc27d53232aa95a4715889fa4a4fd09f9191755c84c727e31e268bbc63a8d)
(k 7 10 0x40ca457e271d0953095540be43c51a69c445c49e91746d1d39a092110320d0b479492311346a7e224b4ab14497444fd27e44d668aa4622683a6cb33aa14a085c4d73f45de27e854a2ccb46c9b90a363af7)))
(br 126
(br 70
(k 6 11 0x25a48e173516596c7495ca41170b9a92d8ea3e9482ce4b2923f1d7b94d0bf8bc54b34b4e7809ac242409e30b1578bc5478c04e79a871a3e4d14d4aa6b0109f65c563a4d4778ff40a5aab39e527f)
(br 66
(k 7 12 0x2caa11ee7190d4857696a0471891b9cd3285766ba2a8b84bb8c85aecf14b533352aa96a628a9e239c8bb4d2338c1e65247e2a30aad031d1763dc8a91d719767baae462564da3ebb73855c1c8eafaf7262436a2bb9686b106e328a9489499d32bb45d42f9)
(k 7 10 0x61284d34049688720ee745e028a89690785aed011fd333526248c5b916d33094b083aac71a5e032d12b488bb30b9ccb40c745d92241d1f42ce314390de4c2176e747c9a9075d883aeca32da885f63e50c8e2af9)))
(k 7 11 0x53446848aac54a849b22ceb0b1ce9686125c96be4ee25d2d1f2e7445362151d83bdc8989144454a845589111e639ad422a5ce2f9594d34ce71424b4969d552f93b91d05d54922f94448d4dc048f92242d0a0e6553bc772a5422ac876993646c4b5f32b0ea2a50f072adcebb)))))
(br 113
(br 130
(k 7 12 0x4bc55dff2327e9987d3f48d4b6ae56c46cb4934c50e29a8b2bd2d9b898cdd4f26b2d4fd2f130bdb2e6e43a5b1b2621f50a2341e5573346e225644dc4c44cc65a2269896c4dccd0965c5c418fa1f4c217f3d48d2214b338894f12a52d148da0865bf52d1744dcce631f)
(br 136
(k 7 13 0x89bc4a0a543c64e48e82176a548e670d0f2224a8be632919250ba52d45e27d15e78a660f33320cbf25cf1aecb4789234b47b94a49ab8116833c69a8bcdd2f05a84d052d3f8f7405225b455bc43dcb541464495ee7ac8e668d)
(k 6 11 0x969fcea97156fd1ec2830d918fa7e9669904aa6b1742cfd4b96632d2d3d6468d216425415f91f32cf59190b78a941393eaac8fafcaf87daecb62e859fa4cd2347ca88cb9e95196c5d0b4d632f9)))
(br 128
(k 7 11 0x504a6cb45349b789a70b1964266a9888112e3faacf1529131709692e7d2e89b408a08f2ab5294d15e9717eb3504a546c44558a6c5e6e85a8a7fa36204a1c6cff28aab96be4888d332e2e5163e49e1622e2352d4abfcf12cccb286296669ba4e9cc3626445334dc99c7c5152e93cb63705)
(br 133
(k 7 11 0x4443aa5cf928a12b1114d434eacb4b8d71512269b0d2051b2311ad323e26e8223e950cacb28a0ea3b52d061b05112818778de891d52a1ac8912b99a6b116b83aa5c7e88352d05052569ea3a869fb2365aac428935288ed344fc8c2469a9d4eeb381baf74595a5d96f1)
(br 123
(br 85
(k 6 9 0x25a2666f11137170ff2be3a20cd7296222262e1f298c44a50cf1765ccc9e896d6c532692a0fef945d971b085ada6e27dae778ad9df3127ea6cdc5f96d44c962323)
(k 7 11 0x4751146cada243d8cb2064da8c7fbf50d2228e9f31b96a5c5ac44c466e40d1d86c6447d1120737408a0c761a2451d44636bf24a899138b88b236d72669b1262ce370d0b39b94d98865d366655e7f138e94d2949ba6691d44b89371968da6a2622f1))
(k 6 10 0x1ea888834ad56d72566b9571b256ef24e789fe1eb1d1574dc146bc4667131418691d7a9177e9191198ba36a2bd6228185f897a9a051b7c951444899274981be268bd45130d2671b4c60b1f)))))))))))
(br 115
(br 98
(br 82
(br 89
(br 130
(k 5 9 0x1131e28a911b49b4818bece4f1898a9c4e2a912270f4747f93b8ba3afd)
(br 139
(k 6 10 0x1394ec94f54451d0889253a26b2b4ed22878f31516f1966e5cc84468ad1e49dab93548a1e49bc49cab248ccb2035ba0926fd)
(k 7 10 0x40483c850f243111373fe4295c744585d21e4e4b71d5494b15f1ecd52243c919614fe031d7e9d42346d3c444901409e23f8a8a8bf53d4868257481c844688d15e911fc566a51501274fd26e4ec563b3b02d2f795c768aa8887a74194b2918a94114195c75fa3f43dd520e63d488fd3cc764299)))
(br 129
(k 7 11 0x4d9699caaa95a03251329d86f45d1613a28a0537152269ea565f9361f7714dc5f677318a93b45e0220440cec832e5453fc549013ca6e433505ca43559ea2a2dcaf26ca7264bf4f59b111379d91524b512a7398993688840a9cbf244fd34e6305)
(br 139
(k 6 12 0x11323c90afc44c8aa3b2b3f53741a0e2b52b1525cc1c78c4d36d326220e3a8a887c8551275157a96d27515476025042767b51133bbce44e64e8da2a9da628e93b87b060a12691aa5facb)
(br 144
(br 142
(k 6 9 0xa714c7726c4da5665a0c46d3e3b876931a627c6a226f53f50126efb1fcec25d0649952504609223d3f5765151b2e5a644c20d03452771b459d45d89faecbf34c409fe9b5493746d1699)
(k 7 11 0x89b348da2641d1b32c7bc4ca35f0f789969555f6626163fd130b9789f47aa36da304a91e67a41cff66a1c7b97f3ee167fae21ea9f898f180ceccaabe7a8a946c41d7254dfe6d9e8a8b2c3fd0695bed9a0539d9e30b20eff7ed043fd521b68a2a45dbc491b68ff3ed9b11))
(br 149
(k 7 11 0x42c66a6c8584342d82cb1fc4883e8ce46474144ee4dcec8739aec23dee879fa0b73b85b4c456765443de6b15ae85bbeccb26d9a0a21ea447f8a2cd202659fe514755db063a58498da49291d80d05fa950cb9e8cb9aaba49c85b2dfa69828a755ca024ea76bb1ee7f9317ea7691b2c7bb4e3aa9)
(k 7 10 0x4b91b4d906d33ec444aed05394c60a26d075163abb1762ecd3408bb26ed341de26688f13d53aec9b94589b4c7720249cb4c6d1382b2d823ec8d8518eaec8eb4ccd23c7d9237fb2d2241c4f937b48fa78c448fc043fed2a2889d7c8fd15393a9395a6771d2ba93a720c136d753d8dc155335))))))
(br 76
(br 144
(br 142
(k 7 10 0x17c1f72334d769f30a27e6e4ec9b44e363ed8e1f6bb24c9b41dfea90fb34c66a54e62a53f1e5fe24454944549e5025ca9c31c8b7d9134d8895dadc25489b1d365c480d14f724d2251c2fbdc949ee915c8808752ddef2b27b233edfeb3)
(k 7 10 0x3fbfcb91ea0eb451e8b3215732d09b2a9537abf45b8a7659a6459264db348184dc4cfb5b97e2e576538f5256fd4bd0344d450f5a2cb567292528a8850eeff28ab311a59ae48b2a67a0eb4516695a0eff09baac4e5a11b91bd496bed0309b69c1c9ba7aa2c559b11))
(br 84
(k 7 11 0x12b1fa3f5fe89a6c919fe7eb341318188b26e7f456687fd148799632e56cd9e84fb4c95b2cbf2ec3da0e9b1feb396c4463a06599071f626939227a92d1773f1ff031364b626c798c146390f1174dcb4cd3f66234e0e28f2d918a720c2d922bb2369b3f67e31ca3a44f7275671d)
(br 89
(k 7 12 0x4c481102255131e63a9ea6c288674aaba5a502809110f540a14c20b69b3fc39936c73ccb430a224450528b1d7f8817aa7498a7a40652574958293d11a9588ad4919299588127e5f7a8814745f0ef014d92b263295cbf49493722646ca62a4a493aee0a0b93594e498af297e888c8cb1a4e22b457b9297e9fe80cad172267fd763a91)
(br 129
(k 6 11 0x2e491cb5150fb5b92b4da9e89a0e27d155397ecd09b8a9850fdaecc471404ee4583368a7722d223f491222cd2e503290a8c56263f453a066305)
(k 7 11 0x8b1074d972d313ecb0ad4087ac54cd27ab507aa765a3d5fa34d9b4113a42d6e65922173453f5771d4f8b90a2b70c2102854f9725aaed2b2b1764ce3a1772d1771580899aec98c4d3f8299a47439a6dfa27f2d2462dd9b1144d0524e4d9771512d91c75f6c7)))))
(br 70
(br 89
(br 142
(k 7 9 0xf53fd112c24050a2c2611e62a404a5bdcfb455825b43c358a5bded24153545e724e5474fc80ced238aa442e49b1cc7dabd0a102b928f2931c4abfcf212b3ed2eb9256af24d8241d010eaff29ef74a52321)
(br 130
(k 6 10 0x31c80ca48bbc460841b4820c056a78abc81a7a31d0f20287906daff14b4b502f529627f277d836bfe0613a2d9175926b5b0ad639acf129e2691)
(br 154
(k 7 11 0x1b4349e48b8b6cdd292d6264949b9e3013ed219dabc88a424b4d2ff25a908854b52140bd478896d44a5bc62251c35a7ca7908b7c5d2d2731327689c8602b91077a895c5e4e819213dd15405530daae9598aa4329899571e329227217f84595c8186b7fdbcb6d1c90a2a83a9e7691)
(k 7 11 0x9f9e2a3c9431c5492c8448d7224dff3d1363fd5e908e620641d5b95d7d175ccb4809364ad011038a90f96a429b8989b2064fd2b54702697f9393047fcf41be432d5c87fbc489c0c31e2657a0f154895118e9ca5a812568b8daf122a78a443a8f248c85eb29))))
(br 129
(k 7 14 0x2d289cb49f83948e5acd14e20e9b5ccf44cd5e53c54244834ad9a22a41abcad31c87a9e267f9471733f122494a76695714f3b89c553d4dca44a5074d814f3924652a8c1c15b37a7aa6a8c5420d5ec18992926dfe4a49589b4fabc12522a766835a9c8302380a429b5ccd44d8a77f887937b8c543492235b05118997f05)
(br 99
(k 6 10 0x792d49dadd1d4d4b924d1126a4d87aca44bc15353fd6acb0c15c87316b154d8974596e2b456b0506fb)
(br 79
(k 7 11 0x11b3ec899a72b0cb9e90b32e5689dc469c5c5c89b34cc132cff95845c6cb9202cb1ccd33fe431d085abeb3050935799611545a9c459f641abc41b350224c56e2a9b2d48d88b83a46699e2a7489133ecb4b2d72202406168bb2d8335)
(k 7 12 0x1d48e87d2ba9126c922272913b25293489363e98d02a70737da16af304288f12dd1d4d8d32169b18c8b5792d0af5c99b350f242d5e07ab93fd3660c7642950adc4d0723a54e269b579132e483abcb569a462e59717)))))
(br 64
(br 79
(br 130
(k 6 11 0x9b182fb24a93a168d9a73f28642e266991359c5c488bb3c4a911542d1b465226dae97513657c54a956880c4ccb2ecb396cd4456625c531899ff03)
(br 142
(k 7 12 0x28f1b3dc7ba2afb2428aa571325a46e8e3ecbb34d3f26c49d22b3198fd2561cd2ba3e0e464ac539a72113f28a0e448cd6097371859d42ece6122bb918cb26e262a53526e80cada651c7da43015998f3b2261ef2b599016999717)
(k 7 13 0x145107175b4988caa087bc4ccba2a0ecd12bbe8b307b66973033c507afcb49d84904f28a44b38d32ccada2a519d8359371320d154397f49cf52e62e6dae9131035786d5ca0e7ad7c90913ad9ee80a2b3b968f510e3d4a283aa43e9712d3314d86d5a55f151664555ec1568f5246ff09b4b6eb0341d9b35)))
(br 73
(br 139
(k 5 8 0x1fc24616bf1364c447666f565a0ea920641e26adabcad901a593181848d0d96b3)
(br 129
(k 6 9 0xb32bebf2d136cd16d2b51531860bfd13af8ad66cd4ae9fa0a3074655e4c5377f91926caf2aa96ab626274ad66ca4c789b7f96913556937158997f05)
(k 7 12 0x274b306759937133f44b489c155226ccb59d4c98a02829050cb074c55a1ea6d1375f968852726312e4dd7e3a3fd9a4c5136388aa7296bec3d5013685d183392cf155693996c4d67350fa96847d014550b36d752d1fecd9a9132bc7aa26b3949011f7332662255e53936244af46c9b31d7c4b88b53913599d4838c159ca63b21)))
(k 7 11 0x11d44c4da44505363347d9434da271d95a547d93a22435ab682c4cfb4db1c578bf20ca745832b352d1fa9f97d8a88689a5b2926289c1537030ce4e916129609fa3cae52e4544a656fd3c46d2267ba1e81a75362744594efd2429fa567bc7481c1522b3)))
(br 130
(br 79
(k 7 10 0x2dcb322681abcbb13a40d2a63a6a5a9c4818e643a6a21cea2888940cc71273534b0420ca244cfb2ed0e4fd0120ef131c8ba0632d8f314d86388489b125d0ff96c44faa92ba1cc7eaa4b39f84eacd0b34e2e237374c525818d323ccc9e25112e8a9f66a91)
(k 7 11 0x3045d4fc98a26305fe4ec0c83907698b54c5965f85aaa31359849cf27aacc568289b5eaa915a911f66a45434b2c3d4d223d36b32ed8e304b315a3486d275223e937131132d4a92b696b5a1645cc60693))
(br 58
(br 142
(k 7 11 0xbb122639f69b12a3fcf25c495488957eacc1e49b909170bb9abfc655498e3ec4b6531359a4c254854497242c4c596699f47f98e9b05141ae552599232266541c9734c699457bacc1a99a7e9525c8a734cb34868a514892103d28a441e8514b52a48ae4cd121599962b43db8bfd829f)
(k 7 11 0x7aa7c8b2cc8d9457f945106b93d53ea94c42a4b990db45a8854c4b5448bb5c846cc73c5366d1362629b44ebe9f54cb4912322a66229c19636639fea9196b94f89b2e56e83b344898521e6d09136c0d214d8974b4ad5992111b98a2629d9b030771129b5ab1c3fe0631e2656acd2729))
(br 136
(k 7 13 0x16d90a247f93a8e99aa90d395a26919212bc5790e711365163aa9206cd107959f68da06b9af85ca74cd8ba7c4d844a6e064b52a8e891275664b4892449d45cb54989547491206cd0898aa8a48aa25a93f6689fa0e98cac22c0d131724899a8acd6be630b995a6a668d396a1c819a62d49d2456665c5d3e69)
(k 6 10 0x89a6c89a544ad3a608c73dd22b31fe2dd8e196b32b62e9314344ccb6392d202a098244d1baf98c51dfa8a8b0a555d96cee56334952fa2ecca9131cb93fe6a42cb911e4eace2e9f))))))))
(br 102
(br 124
(br 101
(k 7 12 0x34d6a992acc12a25286b242b58aa2446c8bb054a24450cc6c10ea47d3348b1d5614428a22752661d6870f1362acc646cee915a89aa3a9eaa6ab2651754a4c4d5522344d9268ba957e23695a2e9b5c85324c46cc74721a8acad6a54ca9c6cd32233326a154633a8c245c7f40a9e7fcad56f727c2c9824751b21a88ad48da32c13a852ad4c1266144b539a4c54cc6ab48943294a393169a36b58793ea7)
(br 105
(k 6 10 0xa58a89f5a97257a3c2bd1e444af2dd3a20c55a3cb945def2b1ee12ab521ab9276569b0995c8af94c1c5580bf4f31aae66485154651d9d8a3cee4656c2ae0f334551d27e36a7)
(br 125
(k 7 11 0x11911195cb4a2c753d4e448e0e819458ca22273211437fc6ca3c4457c64306323bc7666a70937aa6a8ea5a4cd4690a722b5634ad2d4e5571f0715f9465a895116995783fa2ca313a9b5b95b4dc4a91f4da75563074754cada6b3315356a4f37498a324c992369b15ab711a5ba329aaad4f15)
(br 129
(k 7 10 0x4dd2b102609224dc8bafd1b49ca4579365448cab57e26c578c19aa5b1995bdc4f57e27655a3c24eaabf2dc48ab66e0d6af08f4d66e4aaac2ac83579475ba6e571520e48d1b4868a2fe3226c83ca49995aab27e6a1161d677192669da1f2148e7a2749eafc58d564d6773726e2aa7)
(k 6 15 0x2fd1526e5fbdc50c3e93f29cd45a9728d3190e3d873459325293ea70c647cbf7bcac8e94e56a8645cc75fa4c3187318d4e7b84e58f1f45d269b)))))
(br 148
(br 129
(k 7 11 0x1474ac5f9749a8bf8a93d6095512315137214356e14e56a2d56751161b5372d67e23285594b5556622aaa78385595a36cdc5b9371317ea78aa644965629e460d73714741cad2116f138a91514f354860e22cab60a3447841a84ad5798e5192b5b9722dc4dc9b97e2a3dd8283aaca31378aa4d7e16e6d22448a4b312aa2de264ed4595a8f1512b8ac1d3681)
(k 7 12 0x1132fccb3045faac931562b55e6598228cad12b85a2683abc7e9ee608b6c2e0eab40c5c7e9074c891224a10bf44e169932d164ac4ba2a699575b4fd07089b2a6a92a2aaac2c28d6f2340c346590d10646927134c5ea24dfac7))
(br 136
(br 138
(k 6 9 0x5b90b95a2c7d8b795a5426d075aa565ba7c5593627d4e9589f2755e4aca3a6d6e2757f031364ad7e5a81653afb256a797f0346d56c7)
(br 123
(k 6 12 0x44c4d9568588d0eaab24c9f44cd39aaa4938978d91d6991d89c352326e27e7e2d547988fb91c0d17)
(k 7 11 0x21ef52467da0e4ac48c8aaeb1c81156951f62548355996a999a7456d1a51d1b9f88dcf48dd1e424861a879234f8549574727e41e8e878a59d49f91cf606a712629d3e8789f9587f5f87fa06a732c7da06b720e81afc5b881dc67e9189b83ae4ea2753f2424c60683d1469e7e40e5693c347f9161dc91dfca7818b54fcf53229c4ce56fb07f9590f98c0c5384dcae0658df73f11d4ad4790c1d570b)))
(br 142
(br 133
(k 7 13 0x2e47d8fb1fadc7b89b83a7c8da947f93628c65b044f860a7ee2a99a84d845bec9bb8adc41afe563fc10e0eb914e49b06422e491ade1a7514644c57a54cb3fe563ecff2e43edfe83a564249d3f0a32186a644e60e2cf2122a3d8754b94b2b41d2a2565cb2cb3afd074fc9b0cb52a62838f79fa0d52254a717e83458b932cc10519d47f5cc1d3eab10d2ad2a92a266584ac1d315057317)
(k 7 14 0x63bec8988dbed52434242fb3aaa49f9ea9c466569f92363a1b1f117699237e8a2895d554f45c8495a42c77dc5434c409fe8daa66a27c3ee8a5cadcaf46c60b2cff0fd4ba2a52982ab2fe560ea52b4ccb46e1a21b1b44c5cb4e2ef7))
(br 154
(br 82
(k 6 9 0xab156b506755906bf17e2fc8321a5ab2c9f7b89521a65ad4ad21a21d0690afe16752063b93e32c776095e40d7e304a156a4c32e1a45856922870d3609d606206d31170b26d3e40d56a7)
(k 7 11 0x45c5682b556b92fcfe48483ae4cb20ec13a95f0b0af608c156bdc2bc3fafd56608c125a609d55b150c11224fae48193e1069f6092a7524e16152bf2ac5f95e46556c17b8ff24a90ad4bf0da20d524fae45caad4e4ec3693f1b2064fa3c57a044ad7e4187b9f5024f96a2bd2aab17e49b1e2a8d))
(br 160
(k 7 11 0x46c60a268f9373ec85bfe7b211a61830b90a2e46c8da9c87a570b81c942ae4227dee4852b2a4cb45cbf85bf440e46256fd15a4194f2b72a870a3cad3f41aad178589cc952f0e620d36659a72b7b8758fc347ba168d9231457bc651f95855bd4fd8b8a7217090bfa2a629bc6606638fb106a2a9c4082d9e93fa2c2e4240d2313f81a2665bdc0eaa50ef3f56e5628ca72fe470b47e1a99)
(k 6 9 0x45d0313e27ca1bdd3313a9597f0b81c94a8a06fd20e5f8d315af73ee56122bf27c9541c4d9064acae07150912a2b7289426589127d6b0d)))))))
(br 96
(br 130
(br 82
(k 7 11 0xbf2ba1971b9e889b4cbb11b9eb2d3f351156589d69a0e9382a4a29de3b3316f151265dc9df624ccb29cd30ea4e95abb8dbe48a913102ab0a6bf8591d6984fa3a2a4eb0b0db0105f4990b424f54191639a7597170954993a2748acf4bf2b54f03)
(br 70
(k 7 10 0x18f1542c8f8a989a1c55a0626a6959952ff0fe4b98e31c3badd4251cab1170b22b035f93e4648991d17ca435c0481852d8f29406269359a4441a065982a7132fe2f0b252fb2265fc0c80a067dacd26af)
(br 78
(k 7 11 0x7f40c9498eff22e4f5337c85d2668134c2ecd37ca4c5dadcbe3e54334c47c56ccdf29327cd2f516a5997609717102f92cd033fd562ac55a847da1681afc1c62681accd34987d8815997ef944c24e27035ba4447d5649d7631d96245a67f8d38994f44e0687)
(k 7 14 0xa90cb4f956bb1522a7337c966a71421460215e9396a7a44d1542ca74fad4246022ecba13eaf3d49a9023c5265b9febb968c71f257a2e9f0e64cd5e938ea542255e4384086992cfb8ea4453aa669bd481bfd561435fa270b34c102a9579ea5d8a7899fe599233514e89881579337fc0c57848c6e4e23f1b7abe526ad))))
(br 142
(br 82
(k 7 13 0xfb116d30664893e95916bb11a8d854b2e6a930cb2e5760e65a66a9f5388b13e87a0e80aec9d1fcec83865a549722c3f9a689909859069f9a8cb17685a029510ba0a7d152fe5620c45c2cb694e28391a29fe27d72bb20e5cb4e421f5f27520e8992b17297698a91023f106859d49f0f728a4d971710b8391e419f610b8b9d446c547ca750213acb1fc176bf4ea0c930ce4ad013fa3d52ab)
(br 122
(k 7 11 0x3dc7b9775f0b340cec96a7e256427510726a4293a7fd1d763fcd37b87f243272dd178aa7c9e83ca3296e0cea1a4599d489d7e6a46d334f5159098e2ce2e931f22a50207ccd4d33d4283fa0489568bb14f3d13ef747d152dca93a8bb31cfb2ccd319659cad3aab)
(k 6 10 0x7a42c40acd1a911f53d1725791645448acc5cb4d1a1f6631d459cd4459432fe1669a37174989f3e440c64498c77d9667fa3459b4d0b2127ba0259a164ccb37fcd556ad)))
(br 122
(k 7 13 0x9ca12ad4b487a2e2de2a2ec5d86daec8517a08cb13f3d0da1b67b0745d139aa9455891cf4ad4654e2ac46557334f4d34e891acc16f713187f3aa765289d55bec3fb2c4f89f9193b32e1e95906d38a836a369f2ac83abaa50b9a39078d9268aa543a91b4988aa2d56ad20e2cc838792d8a8938ca7576f9)
(br 138
(k 7 11 0x1d4aeacc7d8b389a742bd2746ab423d2713eaf4682bf194991955a0411e934ae065c51b559a68d56cd42fca3acd3a2ed5a2cc40ab55ef90825f8d340cbb9588b254bf32e2e1428b04bb6a7a959f43dda649976ad15640c9f49a366a0aea2e7a5fa56569f73b1767dc9df2a5)
(k 6 9 0x934847f859a273580a3446dfe2cd3a15b0f47e02f9126144b949c3bbfdf224c5591359cd422f015c9217f95ef9468699b44f5a69f32d4b25)))))
(br 99
(br 86
(br 93
(k 6 10 0x873fc7f1338fa564c4fb7fa0c24e537da56918a2a2a911fef54250541828cad36b70634248b5f85cc6d3617d27598b922b2b20a8a966fb1667ea1aff4242463a4adfe84c8d0699)
(k 7 12 0x7aa8c9daac475f651856df6ab8f88b1f6b71f656dea8eaac4d844dea8122417a456e4cace529d1ea0c68b09544a8d3513248d123fa6a837d881818fb1274ea456610628c7f46ca47da6445c7441cd62620441aac546267f4dc54b491d98a2a2066a4d4f9818b7a6c89a3a82add66519271063e56f1f424989099ac54898a3a195d5b9331d7d843d1f98a6c849671d1317dbfd5701))
(br 90
(br 93
(k 6 9 0xfb3f49b22a26d3a25699bfe5a86c4424d426585d0f58db2cfb4d8fb5cbe43b89f7d97e86997051660fecb2ccfd7f893c04ff29f0d256fd5c82ebe45bcc436bfcb324d3699)
(k 7 13 0x1312731348c44d362368d2dd03264a8c4d13151222e48725d1a3d5562dc9fa2a6340d362e49109b2e4ea8787748a34ab08d4dc55669d0f95ca2640c9f0b77c933313fd052a22629996c4c9d4d873036cb4ea9b1ecfd599354b4fd166ff55c048f896a6c2372948bd41f486c0686ff658a5a528acc6062628a86982b2c2526b48acc46a621d50f598774bc4ccc4898081b60b5b8aa6e2693))
(k 6 12 0x25c409669521a9189b24625aa8c8d0afd4caec4442ca365227f01095a068d598b3265965dca61a494a17e9013d4fd2353348e3a3ec3f532bb40df29d)))
(br 101
(br 90
(br 124
(k 7 9 0x4ac8fa3d1b2be8faad2907d82846c9453c548fa1e8abf676a512b86a2221ca18989fe5a995d91f2224ad324d63f2d2870d80ae4246524e436a24992462a2231b2428dcb452a470d5dbd495a360fe99a88539270d0ef1b948a9caca9c6d3b7b9671332b49467d7351e570d48602ff)
(br 89
(k 7 10 0x12b1fe754142a9057a90d4452293071242b9969292edea2a41ae532786a0a990f53dcd24ad0f5c8e6154209353b8de4bae6028a8f50f724e52809dc91a264ea9d228d1fa7fa0a4354e23cfd435058a88f4850d44c4c8899e9fa46cac4ee2e1565644a76024d5274849ec5d130993b88947cadeea5)
(k 7 11 0x24c9912e4cc8c82899416161272710b44d3aa8da6022452b7ba941769334844cad1a21d0d21a4561f114c9224c60a950ea26c7aa4e0a48cff244b93d51a22282a6c914c9391270112e49cd48ba5687a4690976fd3d43b875518b4a0277499224b95647c354aa9)))
(k 7 11 0x25ca8be47caed0b097167294084fc047f46976254ab45df2fd25624e990d68d598872427f11d3e53e955dbd44f8858fd4693f0d45e4611180901246528d1ee1c48d3d61a9959a74265664f9f2214a9425ea1bc4250a3ca1e1a27c4753e4acec80a1dfa21a810a216e3a3d51d41a6c9514685054cd63a15cbb3dd1f86c24ea4ac95c744962efd2a21d4e20eaa928cb315434a36027ec353aa5))
(br 90
(br 124
(k 7 11 0x8daec4fa063d6360e69d404f795a3c1b55e558932957707246378f524e9da262a4b445e768d27cab80843523272947b2adee2543d5074c9ec775dacc7ba465ca1e8da0e869234ec9fa6f1b7aa9c86931277675992f43e9e4a501838a2a8f151324fa76bb22e86bdcbe93a86c06569b)
(br 82
(k 6 8 0x284a3bdca3a9d0b24c17e368684dc35724150d47aa439a26284934788f2073b46d1353a7c908ab28e82a249d8a83aa3c677b8f541d0d41576b3)
(br 130
(k 5 11 0x83a7e25b1fa595e93c349f45c57c0c29d3e81a1b1321e8ba0e09f86d6c6b29e26b3)
(k 7 11 0xa3acc919364ee063f50344c93a270141c48bd56610d53ae5133dd2724e4362626d0725689acd73019aa348a8ee2bc1be032d13b5c95efd226f5599171ee2e5512a60228b0730aa8953013f7232d2424c61e83bd6829920e40cb30baa9988ab2062a557455c8b92cc4dd22f79392b1122ccb996c06262342ed3f2b13e9597655acc2a29f46c35eb11))))
(br 86
(k 7 12 0x1ac35a9c950812970d83a4c1bd521669b2be56992a28a86f3c5662049aa82754149186a947b91d8f848c74a088cd163a814dc455eb292ae562530581855bc5015044b6268fc143f44ac92817a88d48a3b2910b47de284922559668aa961ab7036a54978e845e0e26e1a8155885204952a43590183a47351034885f40ca51a07f36a55323d5393f4177413abc54ab9)
(br 82
(k 7 9 0x831562568f8e9d42563a0a995c348991e1fc814dc74eaf70879d61a7e9f23e4b38ea9c1b5fa42443bf52a2146d0a2958691f19c8692b83a1cab5489b2427b20d0d59aec7c88397c88a6c8f54886aed669d)
(br 122
(k 6 9 0xb7264ab05f1d51a5b94f55acc598f10b39ca125123610f1b2daa51aa70f94a91d25a7ca1532bb13f8ea222b31d4451a25b2b4c838911a2a65f29d)
(k 7 10 0x18f55441c854c9022ae6b0311d2650a2dea723a9ac0480bdd1ab315b3590b468632028d040c04d6ab2ec4065659a0e998ea5487a3a4a54e0ba4ae1e91a65768b93b7bbe49a91d4d50b47d074a855a171d1f2444ea94a756e4d41e4d64dc044ac4fcd701a7bf4928858e9254b53d889034b4fd5550194a751b0d))))))))))
(br 91
(br 124
(br 102
(br 133
(br 143
(k 5 7 0x21a4da944a54186ad4272957eaacfb12180a3214f94a4ca387a46e5)
(br 129
(k 6 11 0x4cd31266a5ca52314aa5a7e4f65e5aa468aa32bf12f8a93d90a622ad318c95550519394b594d0c8c9552c92928b8d13a4c92aa2d85a605a3fa0d564c4895cc5b51d372b)
(k 7 12 0x1732d41ace641aac4aa028c9a32746b9ae56d328c97a4efb1ae7d93d4bd19b98fb29e2068ea5c845568687ca6ca34cababa4c958f22547295b298eea753c41afc165a72b1024e9265aa6d0e09b0d26d2b3ed1507952cf532263234553d4844da7a8acad5711)))
(br 125
(br 138
(k 7 13 0x11b2ba38b39bd84c726c254d22b4809a4de40511639372d16191863ac263938ab2464d9b93695bd49982fa0425ab66e2044ca8a4da74c70ff3729e8f03266485120dd3aaf15a938ab4da4c9eb065453224d534cca3a69514cd394f5571f)
(k 7 11 0x1368ccb503172194794ac445162240cb2c467aa70874e98e0870d2b56395e894187290e9d518e54b4a6cdc4ca75262c70312da9c3cc74aca9c75571f0399792f28e1849da69572d24e1e2d3334ad6514396aae3a0634ac741e95f97d14639474dcb6223072d091254c6254f34d14d96aae3f01))
(br 129
(br 149
(k 6 10 0x22a832fc9b242878818a8838fa8e6b9fc40816c566e404a3a6e524be3e893fc4a8d3878812362a998b94da3e9d)
(k 7 11 0x2acb792d88a1e8b91525e9b2ad4bb3afc949319f91999a8ea5a46d729626c8bca4a73dd7e275291d6a78c8b7a6d4b8792922f012bf3325287a9d57431ae07632a4d1622a4b0a79496a3b252b37587f2de57d013fafc8ba4c4a526832422b646a755cdcc58e52325ae2c7296a4ed2c4f52da9c3d361373116a4f51548d8c60a8290a630f26e96c05571f))
(k 7 12 0x10f1eea5cb4f50a24a51596852e2f297a94f12a1ff297aa229d222f7222a70d618cfe1c46b102d74e87f53c7d572317e0ef334ea2a808d71ae88c550124ca787834d2c41afca74adeed326649e02275238a84ac3d2b0c6948ee1e5334aa743bcb3348b65fc54b5969274645985996cfe464b0c8d0f4ea57151562fe7a94a9dea4cca5a6e3314eb525c254b53bc864f5294dc3ca58b345e6e99aad26eb))))
(br 96
(br 122
(k 7 11 0x9d87c8c91bec91c0c14eab27e9b81849c1454aadf695c7c0feab918ab50c41cae1e47c53966ab22c3e93a9b4ae062045c98c49a46ab31c2694a28eb54b4c69d7dc54255f637942398419424dc3e1a559febb21a1bd224b9362570d1654ac6457895a567e5dc569a1f7192470d4549f88395c0cc648d150c703438ff22a45607374ac5cc7d561cc9328e1bd2f2b0c62d4c24ea3a9b23a4dcfa5aaae2ee3)
(br 82
(k 6 11 0x43438e2a1fc489072921e1a7290d0e6a71fe0a55a844187f7d91d558d71f699a47055d8e515940c54b571c7c4e9297281b5d6a78288b26e2b03)
(br 90
(k 6 9 0x9b1f64a616e32ac38d423ed2646849a555f270aa38d4259429538b9c8480cb48ca167dc950d4dbfc2032d0913da847d4e84a9370d45cab719290d639a854e46496a6ee33ed26eb)
(br 114
(k 7 10 0x1154142cd725d9fe40d1f26d1771cb4455c624d0540c749689b29d054885d4a85110528cf5426d1267f88ca6e1614f297d92b252fb2fc579371948c3d90e8b9fea2a85c62e48ecb4a714f03285567d1277d8ff59a062072922eff2ad2647d1742d2915e85c9c219174dbfc26e5255c75c68d)
(br 78
(k 7 11 0x11450d94468bf8f8bf2ae5a3ac96c9cff50c9417e872ae5a11448a1d434523e57c49a34d355d33166a16b863166a140d1f5c8ab1372d8ec54c4aae8f8452de4fc0c8785d00d225da847da4dd640c3f8db5913dc9abe818ee916b84d1d67da4c7dc7e3b05)
(k 6 11 0xeb1ae759fc938b37595e43d0b40d1f6ba4c1fc8ed15024ac3f87f50acceb42caf15e175064154269aec4d901759668fa16930ff969263ad4257b8e1a95))))))
(br 105
(br 92
(k 7 11 0x809ac9690b718912bd0346bf44a94e1f66d8abd45387f8a8812969592ea17ea943792a40c10d430b23a9694f50c54fe53d1d2571712f0317d3e96110d4281a530b7188abed0b53b948b91a02b314943f6fa6523606434b0c562211b0d06937c565a4750f7a961123292c272a1d429d)
(k 7 11 0xd73ee669d12b8bc042570345c5ae32ec2755e0e3169f4916b94a53c2c252bf38e065cc4ec44a590d53a569b9c67da464e256e312b4952971c2c38e5e9bbec4a4e37d8a0c2e569bc9d5e4a52b0892453a29ca3a8652fb24e4bcb5c66061ae2ae3435eab5))
(br 99
(br 90
(k 6 10 0x1125da06f53fc8abacef04a5ea837d92675a847d896a0afb40dea4dd010f6892b5d6e310f7f9d651c41c7c274ee34a3f337d854e3f3108316e2ef5719310778fa4c3ca5ae327498c06069b)
(k 7 13 0x1290917ac547d1034b8919190f508630a69a503329ea46a5243d43157da7420c50b8d0128250a750f7d966e513913b15759ca4c459bad2309ba85d6e30ca8287296e2a44bee5a38d232e425ab972a0a93bee3e2aa50d378abae061274ddf7150a9a0df71f166eb11220d22bb12e82a0620c25cdd277db8deaad))
(k 7 11 0xe30a55daac448b340ceb4e92627b5b859151231740d0b47dc6435152864c6470512a4086f489ea459caab121858eb17eb610315415de71a8576ad0e314e7195e8d7e871a34ab4b55a1c68a9fca75291f22b0343d0b117245c6ab728fd1c6e5454a524a81a3e8d2162362a72a853ab9)))))
(br 130
(br 98
(br 129
(br 64
(k 6 11 0x2169151c9f43cf54c4aa971928eb27c41c2e62fd286465379d9294be2606aeb2942da6e631521e38c9bd1d3f2d18250c6e305619d9237a8859de625ac7b4be2739)
(br 72
(k 7 11 0xff1fefd4253944c1dcf6858899d69d2d51a1ec27dfa9b94471a264ea128d22dc40ee99978998592f27ca25652942c85a64268733e98e512c8793ac3fcfa2698e512292f465391fe63c951f212424923ac4b26d3a329651b5d2aa0c4a288ab24e6522354d4f4fd4e47d93685a7ee25c49c8e729161978e3858f6510c7ac87394a36ba6d0c72894a2baa8944754e5c695)
(k 7 10 0x9944c4ca544b96a4e9714bc71c2cf23fd3331136275150e64ec2513111313685acf48db892a1c69596909ae8aec3c2cc9645a7d0b1ec954e9c444841b1d2a1366727d3a1068b26c955287312a9b44caf294653fd1ac1)))
(br 119
(k 7 11 0x2449daec4555e2bd339d88ea3e9d84bec8fa620f71f10e40a4d3a9489cc75093c55f0b2726082b522934454f25a8fabde209b4f2b58f131324a835c8ca18c191cecee1e30f495293ecabc4c899f72f09dad92a97cdd2651d0b4cc94c4d5eeb)
(br 139
(k 7 10 0x29456d228d0be4dd161ea57a8cd63052d15e23526f10471fb1d371313a0bef5ad83bcee6e2b4499eb514cd1d89bac2bcbf498ee8f8b0afd130829b4ec2c3797e15a48a34455231d2d89d28d1d27cd60da48b1c97a5a9ca049ca128e9229516a9f4d93147e164e51d27293102f5166475029ccb5d6e3)
(k 6 10 0x1190ee4b5d6ff1e3131664edc649c60ced1945533146246771f7d93b1d6719364bd069da4c27cba40bd6261373b3acff0e34edea5da3e4dc4e7ec7))))
(br 96
(br 70
(br 73
(k 6 9 0x3b907132868f8eb26e266996717286948ab4cdf6e512713ed74cceb85966244eb1221ee1e41a6e270d1f65f8435d72959881418e50b6d73fd0920d3626e1070b291131547e2703)
(k 7 13 0x3ec379361ad334ea5a7717e4185b4d9571f2123c5294349f31d362fc4d86639bbc1b5230d2549f31dd61b48ba271521a89c0566a1106999d6559f6af06bdb5092526bc2c6bc7d122acfb22ca3acd132523ae666b8d78f93989a6d3b03))
(br 78
(br 129
(k 6 10 0xbf3ad3329caabec0ee5d204429b2620ce7a51e3e60531066a599d046b8b326e52506261dcb5539472463e44c489fe9b999ec368fb8aa7c4488b5f861539364092b0b)
(k 7 12 0x3bcd321a3a8bb1d66234e3a8485fcfc91a265dbbcd31a7179d878aecd38f9dc7589b899471771f9f98e8bbd44356631d2a3b9175fa4c898ab9fa2e48d293ed66399332ec0da4549877598e72f0778695256491779ec1d55277c2cbaa1))
(br 82
(k 6 9 0x3ac819424ac2c2fe2e435423b9fc758eb869ca7d9a67a88b27aab4a4812823ae5289c3606a706d4f49b1ddca2c26d4f4ab205de24e9522693a46a11ae4a9361ecef1f21e89bd61abb)
(br 74
(k 7 10 0x27c32857bbc5aa02ff0f5819d73722a80b1cbb4d18e1949b8a863bed0334e3e11f77bc4ff5dcb43c8a70bb5793659975e242c7d936e5408b326d8f1d1021dcd38f93350d1347cd314e8f9af235d89b23a4d2668f926818d457a3e2bd1f1dc9e165151d03bc4d0b4cd1fa2946030d)
(k 6 9 0x145081a9e52910b32edae134ab09bb1489d4157312e84d5087331c7784db94e73d4891229c27cc749a8450a24da514544b2911e61ab5)))))
(br 99
(k 7 11 0x106bb12e9311327d265dbac14576499ea44dd647d130913d93eeb235c6952665063ea785b3d499a77033ec98c7dc64c43b8774ece4508ef011064faec1e4da75a4e269b1fe71b944b66e8fa263ec3ad424bc4c8b226ada2ab34e8b33ec86a3aeb808833ec77a7621b2f919eb135d90d2b656d424fd317ac5c4b883508974dc4ce53ec9193f4192e7dc7c22a3d9ba3e4de6289c0dc6ad)
(br 107
(k 7 11 0x11f42c78aeca585dcfe46859dca5a7c4f90d859571711f6988345c4ee7f1f2bdc624ea548e16e511f85bbc9da1647c3ea74a72164fcf68fb8da70309142c4aa2622a5f0b655a563ed38b881176758bb89bc50b1e242e7294a461a4544993f8fb8c24e2b0b23e5dc8d372cdca4548fc2c2dcbdde11649cdc38d299d9294ed4b85b4e06ad)
(br 86
(k 7 11 0x15f2715f0b43d1f0a740616122771c6f5078c7e1647dc6af549673f099c748f95f2785a467a90b0fa45bd44fd0635abe270d27642c57ced098f85b23a91425c65989d0af859dc35c7e271713b71a122948ba16e3989f638c94abca2c245b3ecab8f88b38e2703)
(k 6 11 0x9529cb3262e31c64ea9471abc1f62642cab8b8bf12a9d0a75295e4aa26e32ae061ec8f91f53a94af7291f294af1c6f508fa54f68590b5dc4e1ab5))))))
(br 136
(br 102
(br 125
(br 149
(k 6 10 0x2e45592ab3294528418538aa54eb0b17e26d155c9222cd4a5a847e2a969d46b4ac0454852aa57e0c699a06ab22d2a40d360af0159a748198e1369531d234194f458811027f21296d1d66c5)
(k 7 11 0x53c1e50246a7496a6615d331371f4e89b51c1fccd8b532467b9674542ca5aa8cbc97ccd37808a522b334c42ccdd198793b4b4b087b08b2d4da333109b3715d4e9533da3c0c69a7a9b8a0c4c5365b3345491cf63b21))
(br 129
(k 7 12 0x14714729d573f115a3a033b20d2f16691a96859d62748d464a543496a7701b3afc8089ec8d194a616458b59d8329032917f0d4db5c498a72ccf634d163152905991cf5159d85722b5f17180926830599ea9c2cc5939afd57372764356a8cc4c11ab3a393751d3b0fe998b5a3a6275808b335694a2a7f0f7472549b17f334e81fd1ab320d47629232fd0f095419ae5f9d49d314868aba099387a6e172b)
(k 7 13 0x10f0a296bfc9687f87c054718a47d562348aaae2e54c39afc3985fc5eb68faadef231ca9593b0bf2b8095b06b54c7cadacdeed321a958ff23af78c8f79187528d6a27c9dc04f54ada71321a3fc72a4299841c0656aba08e58c8a927ef75f8e54ac5282da6e57018790d17e4b9cb0169a470b16687a561348ca4729257157a89fafd1309789cb42bc3e02eb)))
(br 98
(br 70
(br 114
(k 5 9 0xbf3fca0a7e8c9e291c2c26f157892d4ba32206464cb8c7f8ff26d3243d2b40d22b3)
(br 144
(k 6 10 0x42f52bc599c663c242e67a7aa5af107e528b94252e40c5cbed134ad1624c83578e313eb91f6af969b4b521e1eb37aa8fb0a545a8e9fc969a45445d563a24cef3dd094fc52a068b1267bace7a91)
(k 7 12 0x3d4b48e93d7891714f92d4491a7f094e852a248e93dba89b22cb38aa448b9325c848c951d19cb29d0e2b522dc4494ef44d3f7889ee66120c791acd0b40c849039dbee2a5647dae4308aac557385969b47f8e38a889a7e38cb471986124548bdb491cb50f78a5494a263ed13928fb1c7173bd3f42c95c0e2a05a4ee3a9d3c65a81)))
(br 90
(k 5 9 0xff5c424d366d3948189b176891347d4a8917287fa0c819069b369a42453a99)
(br 120
(k 6 11 0x3a93e4fd173bcd26d1ee7d917718f789a163be7a912e45c8d244c3ae0d064ba547a9c67d97677a94195de1b62e4a9ca9d)
(br 95
(k 5 9 0x71c243ee3a859c681a12911c6e52068496628b1d2c8fb23b2d45502244a0a05ca9d)
(br 75
(k 7 13 0x991232ac247aa7a22659c8c135024c8ea5a642fb8ea4414152c867a40ca6bec53d727aada818aa126d46423a59a64b2465024aa749592b5992b466162572371b942a8e22542e6426d1164d9010aa74e54088b3ec9d44d332d)
(k 7 12 0x4848a8ef167454863a26a445c84d93f4d409b43bc77d16e29d13242c4c94afb84877c74a2a424dc52cacb4c863a44bec34c652240d094acf52eca38454a3452269afb0819fc64da48c3ec3dca3dc265770f115848ef2049f36bee5a83))))))
(br 90
(k 7 12 0xa70e69f0a72fd4a89c0c5faa412289808f77aa4652a0657c34ab1d6858e54349da1b033d5a625a691ea1d5fea9216ef12b7f9e2e509fa0e2699a16698f59192b0d5db5c809f61a4f53ad76132fb2ac3dbac438ff3944ebd4d2bb4a829b337f9d6bb2c69693a9d91afb1294553a4360249c0c4ccfb3d5762760246c4d36c7)
(k 7 12 0xf511b0123a78a46bb12e3e93a25c8d274f55084d0fa5f6b94e4356622e4eb8d0b52b4c9190b15653c34369e31538c7b9523c4fb4ac369c695c0e2a4f4a986b4d4a09bc54eb46b8c14e8b434da548514345fc848f86d5384d7baa51ad37aa5a3ec96a470d0aebecca255422aa6d46c54475ea2075d8aa2e1ef1d0f7014acf586b4d3ab9))))
(br 133
(br 142
(br 143
(k 7 10 0x84bec53646fd27e14a9578c5c56a02296470d12b7e9237d9a68c8751579fb4de2a917653523093a0a630f6694113b0f62bbc3361e12e1ed8a5cd35f68c877d049134e4648c5ccfde249c3aa2e94bc582e5)
(br 87
(k 7 12 0x809aecd0e26b90d12a71a35825692b62c6426d218a92e12a41a05125289ca052b3bca2b032907e2062b3b2958a49c9da27214cd2b60bec2ae9b72bc425d2a0d672a5c71c55721529713e78c555a3c54ad3)
(br 157
(k 7 14 0x35d4ab92249b2fc43d365f87bafcc544ce33c5031725629da68c9e29f18a14d56878719bc8b1eda68c9e2951396287366bbc5598a3c471bed0f609a68cb94668eb086ef87871d3428d3acd7d94327ea338d7e1bc729ec2555a66cc5a67722e1f6812741eea63993b4d454ab3ad9a3ecef3ad8a49490c55ca7892531443cbf62c84a1840a6df655b958293)
(k 6 9 0x266c10d33ed9a8987fbed8b211096294d103292659aef0753d92e4f5431f73360b94909524f48ba1eeb1068925d9a11275c3d8a0f12ae869b232d744d8357))))
(br 148
(br 114
(k 7 11 0x102af106a524ea71237e93b47df680ae45c8d343d035290f8aa46d71f63c4977f89d9069109778897455f68157a465350f14f28b4d40a5d72c51014d94e4ec3bd2f1f24a95a7b038790d405a640d3b54420d2269cfd5b8c92b47e46cd10643d4a0fa41a34b562852aacfb5c891232812954e1ad0d0d6499f68793c8b0af46a9aa0a1a669e28110353a9536c1)
(br 134
(k 6 9 0x246b927240d4a8a94f49d1356b4c9194b9288fd04a152b045d502aa881d557e294c14fceba092b47e461d632cd1ae60852b3481b4ceb284eeb5)
(br 64
(k 7 11 0xd727635e06c121e2630369ab440c81a62ad69bf45f82b5e2af4ee2a7ea568f846c8c8ac644da56aac3e06c527655d1f8b8b2a4c515270f778bfc9492a46ef1456994187a471f09b8788391aab2b50c46a86167aac051f50e8a20c9328ca5889aaa6d2b92afe06cd)
(br 119
(k 6 9 0x45b5c7593b608a58086d8a9032af3b9095e13b46cf5e2c527aa29190c6ba464c10e649e64da16781afc939095ecd)
(k 7 10 0x4655715a608fd4059a1e2af1f689a4d8b2119a314cd18a9b9583ab35213ad7e2ff0f465ae1015ab5d252462957e87a3298b143a8891252ca96ba2fcb6b4e42cd3b945131419c6a51fa535578ab5c52d5d2aa62c1242306325a92b87a46c50ca68c99a0c9b6b8295075d8f8bfa1852a0d2595b34db03)))))
(br 82
(br 160
(k 7 13 0x144ef23e81869c7c8fabd039084194f2127441aae7acd12a5394d4f5a63bc36b04d30ef8fb347f9433d3c4af908a2a1ecd80b949092b9d95e0872a4ab030f2ef5a86d2069d8c1a2a2e8122e9d15240aacff66c94959a68b9ae559c61e4fb15eab2d4f115a4fd3134b4e76242d3509250df2b81bf46b9a63f43f9dec1508acd0cbf266d738c4fe8a7fcae0640c958ab78b4c53a265db050118290b5e3f0d)
(br 166
(br 129
(k 6 12 0x29c53841c7d2b6698b2322a2b32515731455216694316328d149d3fd8b0f284a29314e92355a1abf38c4adae2a71f4ad065f909495c6d3)
(k 7 15 0x13110231662fd2a45660284bbd17202e50a319b01879537da265a8e612afb69c84546970d1ca1f6d31cce32d8d344c9994e7798a69a2b0f0533bd9a629c6485a6fb1caf12fcd21ca3164284c3c28d9afb38c3dafcf13bcec3bc19e42956688313e20d032162889c85e2558f138c8fa55a66babc5a883434ab26ce322a86a55823ed172270d0b97e9e227ab984b95a6a1))
(k 7 10 0x45d0966cf41427dcf602e508fce62e0b598c7e06fd2867192315d9dbee56276fb729de48d4335ce32fc34d0f2896b3181c545a93b55a465f9423ecaf286562fc878cdcaa1c51cec5c9c6d312b668c15f9a6ab81855d2c5c9c6d31370f2862f252065f91f6b8336a3032bda649d42808b91731f2bde30d)))
(br 76
(k 7 11 0x4849091f11f5cb4d2ee50af568bf6b887ced8afd17f0d13f7296f1ca26e07453fe321d74548d3d909312ad213fdfa25d033ad1328b2327f1f86b34918bb5a9ca0fb57ab4b915e255155cbf4918b9848b98a90980b95a647c3a9ca91c242068fcfe8b1912a5a9fe3fcb59e90344e8a4fdcb210ab489035164224c95c0d1340973156688fc0c9ec644f895c0d031509171a8a17dfe3f4ff81973214058b4d)
(k 7 11 0x86afc6b9032070d5a8d7728ad8486b13a7549572d313e4a8d716a552e61a1c52520c718954d9065572b04958812e6424ac4595e7f8775cc867a2bc7f9a44bc25cac524224d2e60a7e918ab8c83ac245c8b927c6f213bd019e8a71fe4ad029540dfa1de431bd1f02a9b45c819ca9d242819d6b9296305368faae4acd)))))
(br 142
(br 98
(k 7 11 0x38d133d45992663891204bb31d2341c642bb29899d70f07acad66136f524e2672a4645d2b256f508eaf24dc6972522f35d998a7c04993d4af958cd1e41e6524ac3c92e5de5e9b2d256af3d6421274d2cd2312e949332d12a57a5a7ab05cafb)
(k 7 12 0x2747a89356aec2549d0f20fb4a9e4bb34c065a54972c712a256949ef2d5990653895acd560af9098f0104ac065a57ccdf6cd03f7d956528eb29e66bec9750d1338d26252751365849b2adc6e5969132423dd214bb8deac1))
(br 148
(br 99
(k 7 11 0x34a6d2b05556d147e92b90b14fb21ee511324dea7292d3c481a0c9327495a269712e729eafb62a0459a569d9ea2cd2b8190d1664bcb4f10d2b589896c3df675119968437a89b0ea48a1eb321e91c4cfb3953a1829b167033ad268d)
(k 7 12 0x59c0d232ace310d56aec3a92509b49c3d037282adca1269d395365c9428d1725397671936a586b04868f529d567589d2ac16d2645a467590d55a9e062267aa5c9106155a0429e06a506d206067a88990a02959ca8d59b3424e264b5c643d411d73f21e3ed3b96c852b5989b256205071948c20d2b3bad497a5624a694dc3c58cb240a429692b8795a8d8188d40c4dc3cada5a9dbedcac5))
(br 160
(br 82
(k 6 8 0x13b0d21abb156999252570d7190d5db041c60610e6648dee21f3b80b34212b33c47ec5e767a9174ac57beceb2ee42c5)
(k 7 12 0xfd3949d098ad65a729f7011c60d2ad394f55db5c115567d9d6cd22e728fd242b521f099d9172ccb5395ea8090924280c4c87beceb12e7dace5ac5072bdc5a88ba6dcae3608928f590cf484a26f73943ee1301669134ad8e49496cfc579ea9690f84a672b1267a8e32cf2b96a131707724d138795e568adc4ce32cdea84c8449a2e2ce127ab958a8d))
(k 7 11 0x10127487aec4c5ea9089b4049d2ece386b045467a2bc2bc3e027bb3444e0643cf192a02106af40e42c52124061a96a3244dfa38cab090a556a72aedae123194859a2562ec95c3e62fd0f272c053d1454b4f530897cc4f2668771fab3204c748c6411a7d9de762ecb34065a89895c4ce381c858a99))))))))
(br 85
(br 124
(br 102
(br 83
(br 145
(br 86
(k 5 7 0x45c2c40d1610ac72aec18c91c4f8f2304d27f2329e94f3fe06267357aa863ec20dde3e63)
(br 122
(k 5 7 0x4452121e4f922d32aa48c64306aa9ca364fcd4d7)
(k 7 15 0x1152325860e6b28a4662b1b43c2346a2e4ea2cd4a6392a4356b1114a1053d4645f94f99a168ca2a9e91b554880826b85a2b4f41d3e4f50b87c0c4b8732b8fd545631725fddcc62452b1f0794c92a5a91f23e8ac655f4cc545673d48b2c8591a7e90b47485a6a8e94e9e4c47ec7499d55438393518e9a9fa4fa44d710699933552671d8c88ea2c819fa3c8fd87ace7a85)))
(br 127
(k 6 11 0x42c85c3c2a33d81a6683a169fc8487a671d2b643e9e42e871b21e8d90b889114a53d8190b4f4ad9d9eb19)
(br 133
(k 6 11 0x3042ca2c4644f63357428c14cd961618cd3c4f9cb43819073514f4595a5f96a87a4c2b91646cb94fc444895b1f)
(k 7 12 0x11114a13cc799c3cf741c9493353d9653d3388c6c65a3e8194146cbbc7c8e933aaa726b9c66a4441c6831b43c40df73312a3c98e1e463a0c7d3632cb9c0c9b9f687c7cf527e5566a9cc6d1a4850f29e41deb1b69d4c59c88bde664849994f9aa23193ed3781894c0e0e4a41d67a948c663cc4ad8784f14c399d6879fa5721e3e13e4cd43afa6c4866ea09268d30ed31159bcd49aa3e8ac66373b))))
(br 73
(br 139
(k 7 12 0x40cb5255391d6a1a7680acc12ad357966d715e52e064c636adafc56d5a26dae1c6724a94b80a3b1f11e17f7b2d606758b5599ae69cdc85a36ada629b890cf5314dd1f11abf3d5199d9292547117e99216809049ba1e8cc768623c638be9b3d666cb)
(k 7 12 0x14cfb0718a911998fb20d1181cdc7e8fba185ab4e670f2b62d4cb16697043c0536c7a79ef1b16a8084050e9b10e63a0cf78181be5b0143e362a50f475357dc7c544aeb39370af01818711512bcde362b42bb5c872feada6ec7879191973710f65936c735e3e26ccb2544051d13afcad35def3b2964851935e763ed039b8fb999432ccf723e36ff10221d2a2665aa1d365694f5f9162bc47d5e56d4daf0b))
(br 78
(br 87
(k 5 6 0x25ad32163ed46bf1ae41e1654a32950f2124249111cccd029b)
(br 74
(k 4 6 0x122809a4853d4699ee81)
(br 89
(k 6 10 0x4b49dc3d0313dadc5d2b1519d871296061fe233721e1bc85609374894a7a84b2350329075394a5349070f296d7d172360626cd32347f42c045165a09b2388a3657d23253454b606f7)
(k 7 11 0xff0747c8ca0c8a90a7aa6c10671918e522a409fd5a40c1ea313ac44968831c462814db1c549020caa5396221c431d14e5294d20eaa2cac96a8b0f2b495a1e31c8118c543f95246b948b90f4b552194a54da1646c06064f52d1ae4c52387c7c3964640ca5eabf))))
(br 123
(br 145
(k 7 10 0x4ec8893d445675b048c467ad708596873889354f56152e062e55b172ada535f9dc1c2e7a39fafe1a42e68a9ac0caca2e85abcac7f8fd23a8da2a699d88cd149d919b1cd529135abac315819594f5511734588cdc2045fa2a9ea46c61cd3b2548aa7b63958734ee3a152b96ba731f)
(br 101
(k 7 12 0x222111afcddca80c0d0b23240e9e2d6a68fa6f1b31e3f48ba3e63a991769cec9ea9e23aa926c914b49e8195f2bf038c94a39496cf5198bccc698811fa8a887699d6a6204b3d06168c89b282b4a0426eb2a5a76758b87e88f14dcc8ea051b45dff2b)
(k 7 13 0x8b9ff2d09acad1e4ad368ca0e9b97e54d4f16b2d59c6c2568252d419993f4ad065fc2c8ea328b8d757c4ac5e5a0d31542e7641c43b5e22d31ca4b5195f96612b1b4660e389638f8bf2c6729ac13eafafa0cb32c694bfe6e41d1b455172cc9da9e9b47e0242cff4b47fcd65703)))
(br 128
(br 63
(k 6 10 0x69c7dbfc9ba0e3ed66699373b08b7d90f56d3395a2e85c449dc7c8390e59c88cdcc728a9dc1ebe2fe161733d41cbf26d4b8bc0c8192b34d2e639fecb)
(br 58
(k 7 12 0xb32541ae76658218b335cb5fe394b0c544aa2b5188a3e8d14a2058e4ba2254dae21e96c0e0e46c99c0c2195399b2d398b9152d72d45e3e9b11b4b4b64b45fc850f25b1127b178190d4b63e0ce9120699a6c8d15c8ba5c8365aa46593b23e6e6b9731969b4ae2e53c5cc460ed316a4c62e4ccd79d8e5514ff6596788a0e4e63f0b)
(k 6 11 0x2543796d409f69b0953789c99502a9444691666b911999964dcd70d288c1ebed347c9fa062bc57a766f8ba3f0b0d38b860ccc91348b345cb62cd0a519594b56a8d)))
(br 133
(k 7 11 0x8fc1c56bec9991781a6c2ba0ebf2ae832661ce564ac32b950e33b2c4f95b5a82963e4d1a5035f842a1c5ac1cd72531f2ce605ae83c45720d33f555114a8913045cb9439a54671029727c54a1e48b5c9ca3e95a3298c5d9675)
(k 6 9 0x53d2b25620c8f1d6b32fe6f032068f837a6afb47e6e87cec439f663ab6958a1a04c78f93b3d4cb15a20cce638af0317e56bae6f23059d6e7a4f63e9c859c8d1fa19a640cb7cecf547e6f17)))))))
(br 96
(br 122
(br 78
(k 6 11 0x34c96a0420b513f9a62cc56d04a714f194093425917475c64ed3729d2b475178a89bab4af84d8ca9e666314241ca72b4a13aaec475520fa632054e1030f4ad2547536a5)
(br 138
(k 6 9 0x26c699f64dd348791b43da624d3656d4cb3a1e7da3e102a724d8e2064995d5f9bcecbb92e9b84baee9b9fe8629e33231554b5364ad5f26f432eb234ccff17)
(k 7 11 0x7d1d48c9524d4f44989b465022b4851f47510a4655a3ea048e8fa26d5a8c98e6641d0f082b4d4b2340ca98d3919f67aa7050ae499a7a8f20c27e7aa7428539350d21d4a1266356aec43a324b4b2c75337f92d2aa9595b2147e06474afcb40e65a86d4490a3a96cf62ee3)))
(br 142
(br 82
(k 6 9 0x3aaa4659c63a88f1645d8fe811c453551168f89b4282ba29319f526579e4699364dc7dceca1c5d262763e5d8a1dfd4f052d2998972bc9a2151f3f8571ef5745ce52a48b4988fafd3a8d)
(k 7 13 0x4048d9969303f935225488f1ee3ed2665a44a93e88f0352864dbaa44ff21e23a9cb90d29b428abe3440957499ef292464dc551ae510559885538829a471a4d2224dfe3e91f276469a48b9ee63a4d369d11a4d89f2ea9b0ea4e66a5860a2acecd24d4378534da32818f9fe38c3ac91a19fc0d28122d7275875cd6028d13a7bc6457e0253a6d0a11a8506a3aa7b35455054648ac5d26ad))
(br 127
(k 7 13 0x5f1298dc044da741a52e45cc6e304e9fe869aa32274f72bae34051a85c942a8d2252933dc9d38d0b29d6a24c96ae55a4cc71996538d54a13671ad491ab49d27cb9a5b0146c349a937949360d28f26e4a27c9dacc8f809391f75d0415092657a076d3e85f13442e9a9ac050313bafa6a29e1729568c2c6d29126bb123909378bb8e5ae5)
(br 117
(k 7 13 0x15a9d2370138c4da1645dc72505c8e50a5092680887dac7795a71a6f2324d1747d3a09aa71669338d6a14f0b0a7abc8c50c5d0f2ba91c7d4b0d28642ece20eae63a661bd239b894a670b17e20e7f234dd0f46d4e4ce2f05)
(br 157
(k 7 12 0x2451709b4686f24d173dcfae50d64789b49ad4bb10a0fe75268a94d52d3e818d227d0e3928b38aa34a726d6a4042ca814d93ee50ce2b9f67ba2e53c551f56ae45093a45e7245576455ca1047ba4ce34047789bc6dca879f45aa7507b68ceca507404948754073b052aa8ba1e7b9f611a579bc54ef568a11f4506428ba16ad0fe4dd5743ca1c5c9b29cc62bd1745c548aa1e8ba0e41e4665c167aa5)
(k 7 11 0x50c2c23d2671942a502d868fa52926b520215432a967a0d24ad4b152369193d85b94fa1f49587d50a961a2ec3f8a93a934718632590238d0b9a9f44885704a593e9362033548c34c2cf746ad4afa467190bab8e52573548e062a7158fab44867a28472a1e7d2362a9283291aafc555a5cc99d5d1f86a969eb9))))))
(br 92
(br 105
(br 90
(k 6 12 0xc3154351741d1142c8aa170f0ea53b944ca0e21d2abb1ee21efd4350a262fd8195e7a8f52ce229111e4eca7c951a26caf86a624dcf741e5b01)
(k 7 12 0xf7176a921448c044ccc3150e25467a86a3a2ec7bc7552a520e2054e7190f4dd1d8abd448dee285764890287923123354551a0c5210d2495291525685a2b4521692b5c50aa30f45c83c7487a173142bf4508a1484ea2046f101549d43aa14206025f50a45501152813a8f65a276968ff1741e3a28b0b10b0743c50a9dfa4ac204ea35a6b0127b0b0a183a9c8393f8597b276cb8b898c5c96c1e4652b8cfae5))
(br 101
(k 7 10 0x13746c779ea4f861244a172c8c72915282e52d4ea7ec2c53c9a3ed173e85945c635a8b52a54b01096bfc549231748dea2452d45d015a89ec2c3ea5b177287fc0d0b475fae31529690d28286a34a79fe11b5195cb50b5a89da3aa926d0b72895a3b2d2a6869ff37295faf7)
(k 6 13 0x12b5127652c8448e1b2d1595695542d112848d544714b50a30c5448e0e4ac42c8c50b8d520a555e7a8514126a84af85b94538850e72b4cd769b9d63fd0747dc6fd)))
(br 90
(br 101
(k 7 13 0x10b43c44843a4d8e54a22319f4918a98fa1657429cf263082a93e96d19c4841e5136d2c8e5549f443c82489ee2262efd21e76a50614887d4484c92295bdc2787d2ca2676af1174889129b335388d246914ad178a93715219d1a4dc5dc6f52ae0ce63132c72862442bafa9e522452b136468cf177193726e86a8a9a88d96cadee46c8da56f731c8745e02ff)
(br 99
(k 7 13 0x10323f350999f636933f511094a4d6640c9bc8d4e4d9de8891124e025d92315c91ab49b8fbac4189110693949075d892ca5334450d5383ea6cb32b602ff1414454e5d93a09b99bfc9321b11449111fe889fc4993a9b26e1258b499fe8d48952f5)
(k 6 11 0x9341d01444f745c729297e8894ea2220a411228d08f3189159bf49d444ef9da944486f4a9363e88f38e76af0878a976719232671b2368ac3d4e14f334a60ef5)))
(br 86
(br 99
(k 7 13 0x4e48dbd5031fe729fa3d6072913646d394b5ea82a1a8e92311b729fa96a044b5ea82a86529d286758a14a5fe46c7d94f33275ea545fa3eddebb25a1ea814ea427e853bad1d246471f0d7448e50aaeb3d5423bc8e9fa4ebac909399ba32f540aa24ccfb45c77cdd1f40c75a3f3507f29e76145425463e81c8d231523a2e75375922729651333fa6b2d7fa0701)
(k 6 10 0x12289146e32469d24d1f0812fc2c41ca7254c621f5b10f9da5a9529c828c71f7e8351268b20449942e5858fd45490cb5debb))
(k 6 9 0x21c42a3ce31424b5c641c7aa0f2324b0b44576d71778b95e267178091d051ced7f1746dee4994f2771723616cb))))))
(br 130
(br 96
(br 70
(k 7 13 0xc71224190220c81d1d0f94a74868a9cfe3701041a52ef43a2e579334d60e49c2c9a90777a2e45d1e6393e5d5664045fa4d5e2b53504f49b94a952cec9a9064d64a4d5de12683103372be2a45cc721ea98fc244cd0f47d234b939838a927cb39f852a6e4d0be897292947d23638aba374334c5f89b65a0f0b21654c7e2f1d14226cb32844b8cb63a0e72a4e52272e526f0d4cd174d602ff)
(br 82
(k 7 11 0x4947284b86ca477c7c419a621f0d45d1540883a747f2ec81a468fa9dde4047f2edca69075808974e97640c8db951f2054e7b24a5da623a843a9c9ac1cfb459151369d20e214ea353ed021263a974188674d83719d969d2ed5208da2e5d9e8813bd171fd5b3b72c2c4e865a74930bf6593647a048b8b9390a79992c1a4a914cf4a9ca501868a793d65c2c29eae65a6d372a5cb1d)
(br 78
(br 64
(k 6 13 0x81a24178694a51f869154ce2e5484b0977520e064fd0cb29f63ac9b20cf54268247c8bcce3a4fc649f8f58390e8bb4c848a70d32975bbc929074a5257589d97eeb15a9b309f70b)
(k 7 13 0xf527f031421fd0b3bcb37117608e5f10abf7581c8c2a143aa459936639de42d191371d424ff47c4594245d6631ae8f5196b313f035149b1f63d6a2c72b24f6e2ef2c8a72ec91a161565299bacff1d669a4685a671d868931de872668089eb2e3a9b3fd525d14e8b8ad29d3e46c65c5d033ec7f41d6623e590fbae9fd8e1655d0bafb40d237793d4cc43a6e8394e99bac9485f22e8685c761a69))
(br 86
(k 7 13 0x17c43a1642cb277dc44f82ca149375883849ea99cd4808933783c976498ce8210496c05154f90d8e903424ef26e165d1ea4d84dccc47c7d2923e6993677a5245a08ff2ccc745e3a1fc9b21d3e54c499cc49a12870e624cfe9b212476529185a042feff5391f45ce513553c8c9abacfb3f90d3948a9034997c832064ee368ea3ea74d886a04b345da61070316498a7d2947440c5e165d93548dde69)
(k 6 11 0x4d31c0bb3d86a9c53aec4380d488891292ecc42ee5aff0bac2d22252cb0baa74da467fc750ae51661e8eb0e277a9ccb3944f66a46d2d47d1724cb21e5ca9b2e89b1033d5d67fa9e1ab5)))))
(br 90
(br 99
(k 7 12 0x40c99a064b4449323683a4686a063ec91a06a724e6646434a9d7641c3dcce02ff0b38d8a72ee468aa02d721a15b3351cd73bd014e8fb41d7610699a47112673b28f035393726c53c1d013bd26eb23646c53c7c98869236a29d99851ea7712670d94976f5)
(br 101
(k 7 9 0x15d44b5caf22e4054a264893c5ae5922e5787b7a88d22f1542dae7fa54405fe19ca752846ac301224a76bacc80830933314d9ea0bb01097859d48952aa422e88a96761043c8a9114698ba6e6209980c6d0f1130b48daee5)
(k 7 13 0x46d0d42c85a3eef22e53966728892cc34a9d1742c439de4b5ca5991f8193e4cc2293ee33be2e9b98848c1c1be2e77ced5e2cc4391f48e0f0d7a8af1c644c5c8ba5a57a0e53b949194b8fbbc80a7619dc6539eab327a718f68aa7daed3)))
(br 86
(k 7 13 0x11508b3951ae33f4adc2c838a5779ca22cf12ae7fa167eb948e9538f9d6ef6baec77931244a1759178e8cec54a3a773345ca0a3b1f21a3edd621a698c89520d375123a819d6fd11d8aa52ef4e8fb2af1510d7aaaf3320f1f12294931424918ac0c3f9e247ceb3c8d73ac8b4093b40c8e9a523235388d97c9a95b91c1cfd43cfb23291bacef5d8fb1deeb4d49abfe02c7)
(k 4 5 0x51d5f0722e405368492d2671d4655ecb))))
(br 102
(br 133
(k 7 14 0x35d6719691a0e424af71a7c286468b12635dc6465063583393c5c9c68b908d7282e30d76594f232325095f073053f351198ea5232d2113f25a38b532e470d13b25d72252e347582838a191a22e54cc8c84ac660e28519445f62433b2c71153cfc7d8d77195e41a4683825dc6b920f33889473dd972b2ce718a5232c148d9620c88a4a91a7ce52554f03)
(br 142
(k 7 11 0x2b44b56645d1b49ca49e8fb8890d4a596a7047accaf4b65691bdc99926658fb32d2b2cd071215992699a2e8daf8cb0a363cb687011ca9f95e0c172cb4afa185044a986f32d24260d9461657119a92d25b118c9fa1832b48d96e3)
(br 70
(br 148
(k 7 12 0x1211175cb8c81a9c489062e453a45012c83cc444654e912845f222839a87f27ea724d0190acc20d26247193d50753b1c574afb8e4a969ad2bf217a8a11aee39aa044d4af479372570f48d4359887acd4ee5)
(br 154
(k 7 10 0x6596691cf492d3c48e2e8dcac59a0695c643dca8c6e4a46ce5103aacf6424f54b3ed3741e2248c505673d8ca9c1c4a8c8e120e35f183094b62e16b41256c18c831acd0729483ccca3172eb888fd4fc9ba4699d5450b9642e3)
(k 7 13 0x4f45ac852d27e819ca40642a527a4651723241a1296cadee0eab3909ca10c208218aeef1724a65951bbc844a8a95995e60c642093d5c95e60c25c63951b49459c5d338098f410b37a840656e5a68a9166953949d26ef72d45797395a7f01968e510f95c0495ccd19015d7d6652b8e4a5752121e2d62e2d56595a7e90aa67b11)))
(br 160
(br 113
(k 6 10 0x1e4848b31d5524ac44444f20f220accfe22c957e8953892532d1120caf54a949a9234a93545a324647b548ad3ac974fa6423d4a96a4a4a472c368659496c34f54945cc449ba9f219a9fa81)
(k 7 12 0x15f1116632c75a76b346d272918e8891b4848b395112667a242fd9481d5673d8ca9c9595e32c4fad4f64d5824b860a3ca735e4628e8c953030eb1b252434ff2b59bdc59888cac3ae53433f92b4cceb19659a955301))
(br 79
(k 6 8 0x611729695590b8ca8830c65c6123c4cf4838b9546462d632e39aa641d65a52ce327a1f5c7513f9010eae354a1e3dc59b8e3311)
(br 61
(k 7 10 0x1094848ca429921a9588b2ccc77e9898c9cb291229990138d3d548488546397632434e526e4f6029996171aa6cb1116a1fd669986bacd234cc83394995385089984c8d2d20e5093321464b292b5cc45c735)
(k 7 10 0xb32668ca5a9910263859c0c569cb2332d0f3f8b58cca496a322ff295cd195391948dee2d5294944b9ea22d43233ed1971cd4728e525b43948c77e859c34e5889070fe7bcdc2954f2310d7bcb4fb21290937888b3509825ab8e6b65)))))))
(br 96
(br 142
(k 7 11 0x14521446b2ca72860e39a9d49b93580a165a26eb322d2653ab45484da16ae1d449aa59657a9448dee2a4fb9992d4853371bd44ac897b88f5d94341d2b8582c28db697c26cdc4b93652ae5c626c99bd54ee5)
(br 70
(k 7 10 0x1a4e350423d6623d3f2513e5689f2b682528b3808a110f4eb1c810b548acc859c62ce02ad94c342464dada6e0bf5b4de420a42cc297b8af71d064a1c65993448eae5060657c948191f374b6521433189159ca53541e02e5)
(k 7 10 0x7d3d40d61a8c93342519308eaad0fe2432d5a95a07f34a16ad15a40c858695e4ecfa96b95032915a204bb8692507fa0929539970d1a9f60f2ad0fb210d301069568fa53ca40be53d05c65da470d0ad949014ae4238c91c1ca786c2dcaa5)))
(br 99
(k 7 14 0xe30d4d5073ec809011a9290899497661868bb7ea644e8b30314ea6d194d4a9969ea177418693f1121a53a220b2714443fa44488891ca4c868591ca9e528d1262549b4c89d24d1a4053388b94418a721a992344ec766643d074ad331193f4d25f08a0fdad97cd220e3a9d0fd9da06a7948e5086d0cfe1f71d9acb602ad)
(br 107
(k 7 10 0x234f742c951618094e37acc858fd3d49ac452a5052d21e4c666fd1170b4655a29442c2c1c71148d25a08f12676d4963ae554aec78867549575691123453acc549ee71cb56a4cc42c8c4fa470b868bb1772d4042ee3aa910a4854a91a3b0b72887c2cb31218ea1ee332dfab9)
(k 7 9 0x2148c33a545051a4abdc255234c5c6475eefd1091531d3aa949188342e22224a74692b1ed371c71722226d3248446a1b4152bdd521bc87c045061e02b3fa352280a9c1d68e8093d4a43f9228f95bdd66b5)))))))
(br 124
(br 82
(br 96
(br 130
(br 73
(k 7 13 0x3ec9b11acb41c5fab493827d065397ea2c9e164062e27a97aecb4a8a75c2d2924c341dd7641c6308671539a646d1747d0b658bb22afb45d035f87b51ca3c1d1f0b7174cd36731f6819274f8d328f1b40cfb09f7dc9d1f41e7646e2e0743967a4d12a4fa3493a02606529da064a4b393f274967a8f9b6168f0b21653627cd34789ddfd170e30b47d7e9d)
(br 93
(k 6 10 0x47c3fb5ccb28a3ecbf93845a0ca126daf0b12a435236b93a1cd4e5f9ec538a71024e9de764355e4949ec8dea4cc4ec8d0d8f836a7b0b65a1c4063a29e7a1bcd3197238693a9f)
(k 7 12 0x26c85afc9f115698eb5f84fc2d9675041a069f6b923206d35f885a06693d4774da74779f6106efa393513afb32e5e2050d27a4ed1e163ac9d8eba291f3d2364dab43ae1669c34215a69d439450eb3993b430285d62f32e7aa893b23093a14cb9eb4c85c0d3ea7)))
(br 139
(k 7 11 0x35c23694d0d7e9322c929414d93b5a8bf87c2c92a3a46d1d286929ce768589ba4daee33ac9d9fe20cae8e8cd14315474ea2868d2849e9559dafc9742d1d2029e92986c3d26cb27640c38e7a9bced278a93d868e313a9b17e12931a35264db2e3ad3)
(br 67
(k 7 11 0x4fc349d21a8a8539c72f81a0e47c5159b0b41c75c3682bf0a19430b4d89ea2a9b81a1a4550b17f3d2750d498bf4f41e5267fc35770f07b13abf21a5a9427aa9dd64347aafdc62b486a0c435157aafd7620c48a9c7299a752ed972309f8589ac0c8524d9a41dea7188d1ea9d32c93554cd21e3c91a508e365cf62a14185a4c97bd4a127e1ad3)
(br 49
(br 145
(k 5 8 0x5fa747da06a73dc1ed4e5fb8ceb21e27b0d41c93c55eabb14720d7650d4ecb)
(k 7 12 0x4d9065fa9c9734c87aecaf04daee1e29c50dea81d1d3b7d829eb3152ecf7435a69f0c5b4e3683a064352946ccb87899c548dc951d49df646c79236928f593dc53e1c6792d48790d43f0281ca65e1bc93b4c81afc53915a3a4efb41c32cae544d32fcb5478bf4ec3e76930a786a3619acb21abb879430f253bd4a1a52cb4edf6ff))
(br 58
(k 7 13 0x49c418818aaec9732c5f8bb25c8b9486590669a9c56aec11e1e8b23e972bc2c45885b2caeff2d25a90b25cf5454ef9e9254e8bf21697669258e9ec335d622b3d6597692872cf4ad7d96a0978acf49d6980d8ea7c25d219e95a0a6cd3c87285536cf436ab5428e96a93)
(k 7 12 0x8523c7f0a739bfc858bf4d9a66587326d766f14e29c9b729ea928af8a9ec6992534d4e5d93a8aa7c5a88f3686d7f8bf1367f274cb282369cabb3787d2fc929428695e6d22a38e1a57a04f62fc4350272d0445502fb22c8aa7b0f1d68f996818e54eca11dd033d86baeccb22c9737c8c8796a659423ed76ff0539375340cda21e6d17e1b479379dc8b11ed328676284fb7fa4c3729))))))
(br 102
(br 90
(k 7 11 0x11f1951b42c3b83bd1494c5512264ff20c8321093268548c418d3241194ea4d62a53c4446d266988da4c7f8f649bdd6623c6522a8942c194c65983b3ba4d963f449bbcb321669a7c7f9a6455f66353a443288947a360fe77acccb164731de4986523691104ff31a2423d1b31859c6c9b3a90ea9a28af42ca32228fbac544f21ed52cb4a61b01)
(br 95
(br 73
(k 6 9 0x43c9bc5c9da3e7b9374a62ecb1298b8652d94b26ca7406770322a9389d8fbec3b8e51d4e2404f20dc8ba34ef34d231b1ee2653a2b90f3c9450eb29264db0b)
(k 7 10 0x22444c04a7282348a7658eb12981ceccb37c8c2873b23f237590120c4da9d1b8188ac4446e5e9dc0da647c80839c0d4e86cbd2365a1c95a764060651cf74eda625240463034d898a3aaaa24a093b46ceb0165c5c6b93f2754620457a75061023f8eea321a34e810f30d4c90394a0cae34c752828da644188365ca4f640c224b6d31a68f95e206068321a5150253b2d0f0b))
(k 7 12 0x7120c659154393289274930824e88aa0432d1b2143479448672429353b4c80926ad0de4ecfe2453a18dee18d1b538434844189b28e833a88120cff0125205602215069d13e8d92346c80b2ceb3ca9c329294051a28329404f2938787b445210e657a361d5264eca949dff0114e4ec31937ca9ee47157d87b0818186f9da224352b4de2f15112a714b48cf68bbdda6b3)))
(br 101
(br 90
(br 134
(k 6 10 0xff22a6d17623eeb3fceb11272879477b94e24ce3759ea698264eaffa2a44878a3ce5fe4acf72bd0f28e49c6e8b01)
(k 7 12 0x1051722ed422ee431514e4991523e88b952544a521c66d50872838dca89989045e4daa112643d125491771972509ff01b69f43c8a7b692548472905273254d6036d208a702d3bb8c7321d228d0ea45c935990b216ff9089bc551f10f9492b9b9c73b22e1de1eff4890f3fc4793b414ef0b20685ca662fd))
(k 6 11 0x27a4f63e7ba168910540aec40d7ee324c216e54749f4b8d31a65093f152a4b494280b94ae0f4b4c549ea84a894580aa4ea1a66f19cf71dcbf04d8a9297e8ce3aa1aa127c32a7a34dfa86a1d76b9))
(br 105
(br 92
(br 139
(k 5 7 0x4ac85c0c729fa4862a2353b3b13b8a89dc54c711136a1)
(k 7 14 0x11522b3b2ec2b92e6b8714e859c6dc6166c7c1d760ae33accbf26cd70ce6baee5e7b15b4589d8d89d958a921b113d5763d4428e58d9167da9c8db8cf725c8690d88aec18a765e43c87b945a89b36c548794efd0629d9da1c5f842a2d032b93d1839ec5490bf5314c98117f0355e523949090f8acf453bf676243034449d2a4b53947292e3aa850f0b))
(k 7 10 0x4d51746c506228eaec3c94e48c53936499f51214f1b057368c494bf6422240da9d45e4b5d05faee4e7bc36222168f0f7246e52cafc27d761ed17719117bacc9da1638d3e439eaa7488e32bc4dd3e4dc92ca4db5d16671bf491a169490e8bc3542b5))
(k 7 9 0x28ce3246bb146296fd395264348f8e337c1448d0b2fafcff0813be164adfea15dab41dd768189d20d662cc71a5ca8a74bb918a921e4eaec5d93ae328d7e4d45dc843e917368b342c544f94e5dbf542b9)))))
(br 102
(br 133
(k 6 10 0x4a996af2b4a329c20ca726d2b5c95b0f20621f035c8439473aae597231126b99613a8da1aa760b4c839361d49a9a68190f4dc6c4d526ff0ea3aeaf0d538a74ad72b5)
(br 128
(k 7 13 0x32c8dbaca318e518837594f0cac112e51ceab92259650c41bbc77b2c7fcac3fced0346c49a6c5c9fe4a90a7292d8d9268d59c3c9d87721a2e65aa2cac969264291148883cb51b1b5994646d154c429ec7af9672d81ad452d218191d23b45958cb29cb311249a6e3640c3cc3c37c55213bd1d28e5399659a4f1b9d8d726ccb27695a36b32d62ed3)
(br 123
(k 6 10 0x50c41a6c8b2e49b87f22e7fad40e52a9bc66565c48ba5a7fa6a88ad6360b61e4fe752966327b173bcfd91acc5394b4ac9bc0d175989da568f4356ad3)
(k 7 11 0x3fc21a7987bac306330321e4190f75997230759d87560b4c465d66585392f1923275ad6361fc9b921244c1a3c66065c5111369bc0c4dcac4788d608975cb2e1e1ae50d4eeb08d2c8b0cacea43c8d9d8c60aeb58dacc2443192eb93f94ecb9184ca249d46c40890a052ab311714f113cad443d3a53b05a715))))
(br 96
(br 133
(k 6 11 0x9b1fe5c9366d274a28b55c9af1520e24d25127277da1e1d6466ba32e5136498b569996514cb91c344f54e8388ca4e49a9dd627456c35ae4d8a29276ba4d5f05)
(br 93
(k 7 10 0xfb2463ece7451d632cbb0d07132ca7a38918ac6c509f6ff0b93fc9b508730feb926df6e521e414da284af1eab926e5a414489e61a3d440c163a23b0d11ba3bd5a69502168ef57d8b321c37a45a67f9269d)
(br 123
(k 5 8 0x2b47fad4498afafa2e214a14765615aa1918ff81acc4e96ad3)
(br 128
(k 7 12 0x1052862750f12d5abfe5615aa115e96893cdd079dad4469224dc1636b314726b0d5a893c361e28f1b13b5994e47c9e0aeb12d2e5ca4bd2d8d92d1264dcee2a1d71b8288d4ec9ba9ea1ab49d8ebec8d8b326a5a91b4f5c9ae75c0c4363a4edae4356ad3)
(k 7 13 0x41d0f28a93c8d2114523df6e510681ab44892705ef541a748c87921a7dbd50a5351d4a96a48d0356923246c72ca969ae1d52b46dea4d8fb46c5aae49b9dacc26c53bedead30755c8b97ab2cfe18efb0651bd613485a98d19245ea42acc4b4d2439aed34e8a19376b937031224de3a2d55f1b11ea28b093af5a3bed2715)))))
(br 92
(br 101
(k 6 11 0x25c5d9c6048c5646e346bd4858919fe2a48c7f2ed2afd0a181a369d9617d83fc3ca1c6d3b808fb5da2e46c8ba85c628c4cc8e16e5)
(k 7 12 0x1a472856b8d15395012765a970e39b91522e91b8c9ec2dcaa121e7589b8d8d3d1d258188346c4e89693a8dd0e8e2d4ad27646fb10f7d93a9ba9f038a8eb22afb43c72c8d760f71b1ca8d81b636e596a849a9152be9dcb6364c5374ee2e83ad481911484e547676fb13b7296a4c5fa274e52d49a25ae51cb1550c8dc6c7))
(br 86
(k 6 10 0x87bed1b2e681a6c2849b7d87d94f4348dd7150a79d8ad9d6832b7374062e1ac3f90523a6e3626c81cedf60a141bae46e3)
(k 7 11 0x38c8d8af69aec758fb8a848d22a723d763d4a1aec8d92d81c0536232a723d170ba83234419422446918e4697bac7a85d45c8e2c717419257da0e9b7191b094b6a768bc0488847d3488a768a9b8bb42e1b2712a2453a244fb1dc508ee4da373b71abc4e90f46cad94e9da393726e23cf24c93b4705d9448750a231b8a91951c4ed4e12305a3c6cab94e4da2b0348d0d71bd5a6b5))))))
(br 98
(br 120
(k 7 11 0x106af13b57a232111351c5c3f5061dcfb42d464d4fb44444a6a7aa0a835daa4276af499133ed463d49fa6b0729d115da7c94a5645c46e837353ca694d9dcae4a2e73f28e4962f3b828f729b310ad90a5729245ea48492cad3f5162224c499ee3ec773deba6d09f5791b0db4d2575d48a366ab3)
(br 130
(k 7 11 0x3ed4446d3ec114f4f64a32e361b62256a470913b8488dc24849513bcecf5445661665d981419c6af3d45dc45533f1262a5462744e9a51d48c835991346d3e51c4eacc20c418f53ea94048d13e43d1ac165c5ca88af31951446a66090f26c53b2e5e4444e9835146892a0c59a44f62cca720c3693a98982cb26d3f03)
(br 125
(k 7 11 0x43c4cca98ea3684abc579414f613113d44267a46d09929eb3f2c246caf40488a468a1271d2371166843acb41152b8b2c57c053b1666696554c46133521695883a1d76106cb2be3a28c5da4d11234a78eecb25c22506399469d926af4a8cb1473f0a24bc2449522438a39dabd1b11da69eac14f83794e46cfc336228e95b090ae3793da6891949521cd279dabc4f5ea8e85157855499e56721)
(k 7 12 0xa3065c0ea22ce128e8a723695acd1d90a349b95346c91ced6627c8d071848c1929fb4144460c75963d419a6359c442caa945d064d92511754a0d3e59b2e561e43ca9c89a8c1b491468f524cf2b3125608ce2830941885a574d1673d3d4f2cb908a34dca728aa8c94bac84c1122236523d453bf66228cb344d2b306434d1064867a669454ec46070f))))
(br 101
(br 90
(br 84
(k 6 9 0xae7720285a643d886d05ee9b2442b866d0602166837ba0a8922e7b9014153748ceee31ae3390b4bca3cad0693aec434ae339ee40521099416029ca1f2f3ba2e93)
(k 7 14 0x1170eaa7106f7444a3a2298c2d211fa4e487ca54e252276630f245c64adee4f5432634114f23858910ae50d265389bd75226ba57292a2287059c8a5a4e4e90c044be868ba56938a2a3e46e32520fe829abdc5ce470b869dc488639aa1e6b8590ca9146c7509186a6a2ba9c2ca1a9d9486f29d764f44ecac29e8689a570d1d69ccd5218085111e4694346c8f318f649d05eeb3))
(k 7 12 0x1c64f88b2449f53b34859725997621a9d42c8ea9d1b2311749892c5d214ae024354e45c4d109869d43f52786aec4a49f2830142d060fd1a9d5c846893a0a532507928671a369a2342751a7794c344e9c71d3d5830f071539014a64e5491d858b31098eae66afb20206f3b9434e94f011d6bb48e1a077499b45b8ba0705))
(br 96
(br 93
(k 6 10 0x44cf52a294c352b11d173357a9012631d2524a4b71341d2372bc49a9ca2b443c4c4fa9cd73c8df0520e49d5e09b8eb94afc85ea82bec277017290f86856b94fb82a52a1)
(k 7 10 0x2347d95c54df68b0fb298f1202b547a4c4051613d0f13e87c2c9487f5ab8d1d41536d71267a850c2d1616b0b16a82cd53e43c26e1ee344d0b86879414839362bde226e1f0b0774982da4d36509eafb0f57d96587942e3729370639aa169322c9ba1ee32528288696d0587a6e06a7))
(br 102
(br 89
(k 7 13 0x12907f94c4c93a128bb8c4262e80cac20d26eb20695a02405d6718e31ee719ec8bbac26a572d8f64fa232b0898093553a531ba0ad40c71b9e93a10a8d13b84a2e94a85c64d509215037bc8c819277581b64aeb1ed1d7193b10a88cad2146e023953b4aceb94c3c9d94d90a4a8da3a1c622276a0942a6c2457c75c6475111673baa49dc9e02fb)
(k 6 10 0x7194154a062a6164fa8c75850a4ce34f84fd05110a194a228318e06a705b2228b71841b8d6a21c48516a727445a4ca91418ea5692a22e31ca14f4d9089354c05f6af))
(k 7 11 0xe52630f11a4ee264f49dad485539ee9587b4eacc928e587a46508a77eb8c21b013de262070f71a46a30b37e859bf5112a5722cc8307d508a6c455256bc5ca868a126cfd8293526c29d36418faf52164d8834149ea12829aa17110f64d872c6d2b435233f4feb321a3f68228c44a1e872828388aa56abb)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 111 (by decide) [116] [104, 94, 100, 88] (by decide) OMA.W315FirstRed.r_bits111 OMA.W315FirstRed.b_bits111
      OMA.W315FirstRed.closed111 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e3
        · exact e4
        · exact e5) h3 h15
