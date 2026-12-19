import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` blue, the next red cell at `p` and all cells strictly between blue,
has fourteen blue cells `217 - 14d, ..., 217 - d` with `d < 16`.  We add a blue cell `217` and refute the resulting
colouring of `{0, ..., 217}` by a branching certificate.

The checker (lane-parallel unit propagation on `Nat` bitmasks, `step` / `advance` /
`splitLanes` / `reject3`, with its soundness proof) is copied from the merged proof of the
sibling step `Green14.W_3_15.R1.H1.R1.H1.R1.H1` by Michael Siebert; the bridge lemma is
generalized to an arbitrary first red cell `p`, and the certificates below are new.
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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = p ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 ≤ x.val ∧ x.val < p) ∨ x.val = 217 ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = false) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else false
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
        have hct := hap ⟨2, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq217] at hct
        simp [c] at hct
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
        have hd16 : d < 16 := by omega
        apply hno
        refine ⟨⟨d, hd16⟩, hd, fun t => ?_⟩
        have ht14 : t.val < 14 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht14)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 14 * d := Nat.mul_lt_mul_of_pos_right ht14 hd
          omega
        have hsub : 217 - (14 - t.val) * d = a + t.val * d := by
          have hmul : (14 - t.val) * d = 14 * d - t.val * d := Nat.sub_mul 14 t.val d
          have htle : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hxp | hxm
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | h217 | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      by_cases h108 : x = 108
      · subst h108; exact hr108
      · exact hmid ⟨x, by omega⟩ (by dsimp only; omega) hhi
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR118 : Nat := 0x1400800000000000000000000000000
def rootB118 : Nat := 0x20000000000000000000000003ff200000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 118 ∨ x.val ∈ ([107, 120] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 ≤ x.val ∧ x.val < 118) ∨ x.val = 217 ∨ x.val ∈ ([105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 121
(br 99
(br 101
(br 88
(br 98
(k 7 10 0x257110929e65f0d12a368ad13e27cdb2b8684fcac4992b4f9b6233f04dc5b2ae7f2b88a32891fe2c657d24224fe49cfe224ac2c8d3492e423cb1a4e927982857ae45ca8a7986836d74218b72b079aec642e95b0d84c8c3d92a1254467f792555627eff0a5de4f286a7e7f49849a041b512408fe452ad3f07)
(br 140
(k 6 9 0x3fcaf0a73fa5e24483a355e0dad52153e631322d51355056c9d2b4f8d5448d591925214a4b560e790f25a885212b54485260286a1484b54a895e84ad6461ee86912852362a8f)
(br 70
(k 6 11 0x12b4fc56abe95c141fe9e579661725acac1267b2cc6d5cc967f110ad1f689a486d15f493ed2b5cc5427f251e549224b94995e0c60b3259f9fd67071262e5499189383966133451f51d2e6a30d)
(k 7 11 0x22a9da54ad07ba7ead88a2b251210b73f52e470110541cb24ca9221449485415264f9327d868919e49956d449f86d929238284a9fe122e4a68957dd242bd73258a85a8931fdaa1fc938ecfe022669f0794fa4c24a7d4993e24a9fa69fe0f27))))
(br 92
(k 7 11 0x3fc2ca9795f234766a23c3da8eaf938439eeb58c837a2caf15e890ff459054355e5722286a32f746a644451595821cd441646c5ad87912f8adbcae1358aa332f1f68cc9cd627e6b062cfd0611b3f359b441846cfcd69710d4565e3150e4450766a2c44509939258c9e66633466a2c3d9094644ac45127926a49e0a7e86b468fd66a5d269f)
(br 90
(k 7 11 0x25c9112f1c52f191094399a53a248aa0e84a32ad10995a0e56894c1d8a80a322133d4050d27a1acbf194889fa1c9589fc7509a1a545794950d019fc8495a32f744aac41d1a41cfe424d54490527f110e23fc244fd2188bec1fd279ec1d5a10e82c8d1d0ca44c86022569790e4a9ee8d0879fa46839fe1a11657c84a891648d2f84a1c83bde3299)
(br 98
(k 7 11 0x21a1ee8d8ccc44a9094350521286a0b2f3fcf3230958390724488a3283a253eaf2528ca124a5192253ead066cfe2255488cfc2be0a4a88d66ca60e3de3221a426462564c54f919bcff83a548ca1a3fe0e8d3c8a09ef091074ae7a7bc4484a967bc6512ab)
(k 7 10 0x254e3074642472180a0eaf12ab30484def71ee898a8790f3510d64a813e93253cc9e0e1fd278489ea247921281212409093cd243cc8632ad20e254894c88488d83a55660e299093c952b88898c9e122342d8e32783a5556cd)))))
(br 87
(br 125
(br 139
(k 7 12 0x62a8c225fa5498a950897e98acd0f6b11014c92a56890935668e51246883548449ecb162d6c4a91205f4698a8951915458488b92251ab126a2247d2b642993d95c44992588649e495335162fc5fb1444932cd101478a6c0512b13d9fc11aa3648909ed62a7)
(k 6 8 0x21a8ad6c7f0f73f0fa449462a44a9121ed62c5218649bc2567e9f3fc1c459063d8de1ec4a97256c54ae484953344fa0c19b014495a7b3f84c51256c545356229ab190c654f27))
(br 85
(br 131
(k 6 10 0x892542d4851f45558c641175264ab13e86a9e4992c52a2d5128d0b1355062c4fa448d54aaa40b2b1232812a4fa448a1a73230f25b125add052ac5)
(k 7 11 0x1151aa62cc452c043e8a54c58b19058d25218c8c92c60289202628c521a8cac4242d580a1aa5454fa2fd2a2d4a54c411b35a5c34649530144c5c8090d404fa0b192a1a8d2a52a405122c4b52247d8c851c042c479469dc8327a1e4a53ba5412b3f86a258b23))
(br 69
(br 131
(k 6 8 0x4ab548289f2659a2644c8956a9bc809069fa59fc224956289791c6f18b4b5ca4ca185ca345cc6492b165ef7)
(k 7 10 0x173051731520a1724a99b6b84cc442662334c94494b0129a5294951a43192e64050d18b19a590d18b1944890c0480c6414f1962c354a3dd2543486c6492a1a2d4b98cd2e2b2f12f80a1a8c844b3519262a3a7e97c050db985d4844495a9526240512cda18cd0cd44a325514ac50ad4a8f2b9c369717))
(br 61
(br 157
(k 6 9 0xb92470505cb162282c944bc5ac85fb190a3ac4fa4991997c342e4435921e5055ca3492972c549844d25253f886a353507992b15ef07)
(br 165
(k 7 11 0x44973070b120cb919a89498b153c042b94e2c4b9499ef19048ace02294ca294c920e86a02b5335124350713325569fc8c92582898a24ad0c9a495b250b659c643cae60e2e44bd252dac492b261a8d14f9182cac4b9244818b94f8289ca5b17465258392f26a92c5c2254a3cc8e1ac5)
(k 7 10 0x2e5254244d63a2fe43014349099a262652b486a02892d844b14b1419250992e5fa62c057f171925c88316d1a25216e6a96c5c5fc958b0716a648654c97219b091257bc1c58c351a12d4a6ba204892e66b071ee334f722c2458c358b23)))
(br 157
(k 7 9 0x41eb68f1724a8952e4ca9318a5c9076a886a331529b07589928312683acc2c52a1524b46844a9486a0a83a356632444a9462a32b112541d0dad9068d519254451911997c345fa33150655058a5dd4120a2ea352f5c8c5152956ac1d265b)
(k 6 10 0xd5234224ba9f0895290d0ff0719b1746acc2258a0895888964c350746a8c9282327932a9424a26022948ba261a174d54962a23224a9554893a4a5d46ae432a82c53560e93))))))
(br 136
(br 98
(br 82
(k 7 12 0xceb119a414cd469053353e1123f8da5b5897f2b065478895f9f619c4acb656a325a1b46f0fe5b2a8ce0d244cdcb9234113492546d5896e7e12b9f89596a257e1a4897b9ec4491aab0f7408d23dc954488f26e99a569f0ca95cfd728b)
(br 131
(k 6 7 0xa32563d8b945a7c27d4628295548475897e9311220424caaa9929392da4fe12892a52a20a5fca45f9ee890bfa08f74faa4e2ab)
(k 7 12 0xa32fc95a7c959f6b121a26695a7caaab045d264e17e66aacfb8b824eaebf959ec05fcad12931095644aafc545599b8b68f959ed621525c88b448651625c96cbf3dcac44858ab27f3dbed3e266fb0cd4a4f654c9442512494951c484a253f2b55cfc5184aa3cf60f654cfd262129329e7b0aafb4f894a7c334f74fcfd5723)))
(br 92
(br 125
(k 6 8 0xfd95d350748c9184391b5113e8b95c542a54627d1622c9b330f645a4a358cd3f4a9a389f566673f)
(k 7 12 0x49a2e20e8d14b199991926649c1e4e8b24a938a31ec9fa4e4610623516f711e5fa4e0f3b06f1265b83a2a294b10e63c841cf2952da4c5994a0b354a55266faf8b31863d8b68fa786b24e7e9ec8b2de5b0e24692a3f4ca66a4d3e0f2a5232295fa7b0e2545fa935f89724c3349549a7c2fcf67124e51c2da3cf650c499675f4aa340b6934aaa45f8ae2949f3589f49bf67f2b))
(br 102
(k 5 8 0x17e990b34693f7e83fd0d270ab9fbf41c55679a487b11a2664eab2ce4a95)
(br 88
(br 140
(k 6 7 0x49c56c947d89a2fc4f97cf241c972251e8511e538f744ad43c8792b6a2969334b5f62b419c44956928f12d44afe76a5)
(k 7 13 0x2d45aa341a479294ca28a5914552a251a04d52a25530d07b2ae920accfd099596cfb0f74fd095f88eab33f424b67b21292c9cfe292a51649fa249920e27e47cae93094689da573f13f7d93f958932ce774927e4fcee1560e5fc9552950f67d9253dd092d89912b9ba4a154a5a49e6a207f2cd24a4cfca4bdc256a5a49e5094685591595d244c9493cc964ead))
(k 6 11 0x50cfd12b848d24253e212426868d27efd9ea544884f54995a06124fd214f4f730d1222c2567a7b4c84393ec354ab48292a7b871a88bf23a55a549dbdd530d159438294e3515f9234cdef19)))))
(br 73
(br 157
(br 88
(k 7 13 0xb9494154a548420cb93cc8d158cbfc235724e58a2e54949c9fb164b051fe2e62a1e4c92e43f907272a4c5928b1d34b38cc1c29285264fa2e4890fa16683ce4c94a9fc8f2725cd451a0d6955483ca1442a95158c92f25e918b9839e483d442e65691cfd8b0d)
(br 84
(k 7 11 0x1bdeeb995c5495a2a2e497b14344ee359121e4e241b55ff1922a344b9232929727924a8aa54a32d9414bc479fed535c1c2968d8391d5654b1a3219f8a5455077b91512a5c88f348369e4f768d7c8ac665f0d)
(k 7 10 0x4643c912c51aa68907346324641ecf30d62a948293f3261a07f68c1427e7f64a5464925465aabf83890a32d122a17e998cb55feb321a82a0e455197f919107454b68f2fc92a2a8cbfd4611b051074c6ba2369315079a49a3191fb1d24a9caa24bd8a25e558cc354ab9)))
(br 85
(k 7 11 0x10749cd112a44b14cd20e454629a30793d0468c7422b2b40509938793dc9192b93a560ed5046a547192a0209554c7492a0a8c8ba3344a9b4a533a35a248c890b28ca123c9128d6289512a3ca932520e8081de7ea4a564aa91439287942c641764610536c8c9fc1e4ac558bfc6a885588891aa9512a649a3177e8669a341256d538886cac1e64b0745d8abf)
(br 149
(br 164
(k 7 10 0x212b334423566c908d123849fe7953b14225aa464ff4158a2341c57f07415a2a5125224956a8ff2470962846bfc938a592c1da2a90ff4164a44854a4f254a89fa470916d91c158ab10b3295fa2a4971560e15152d4aff8c95f27c58a473f2fca6bde2a3148d0ea669748a98a7118b398484fbf44fc3d9627991b144d4ff4fe468a8cd49515afa360ab9)
(br 150
(k 7 10 0x1a264bf4669a2710f234912c51aa3551d3b88cb1546a5212294797fa9c24abf4c889669252548d6486d2953d19a82a35a2b31fe9295928d8a24b0768aa484a0a3fe32544cd62893c1cb7939466beff4164ab1)
(k 7 10 0x4dc7118a7ea544a9a2a91a25890962a9c86a12435a23f60ab912a6899a23a955487d15f82a1295589fc848c93456612b5f0d146cbd524743160a464f7868f75462a84cbd726f0d1315524648921a84b14a710962a556207e9252e6b18a0d2892e8a53896c425053882d8df09628cd1e5fa7b5ca7c3352a3154633438a32d13154a29a8cb15622328ebf49a8a58c9c572bf)))
(br 69
(k 6 10 0x1051174dcfe7facc2647b2ce9622e156967b11a714f9430a58cd2dfe0973e87b455073a91a14d4a9f119a5bfe92b9)
(br 61
(k 7 11 0xcd14652afc3364633612b90b1478a52a2b1978cd20a83a4ab914992ac5fe8d080a4aa52e65e344b98bbf49f9378681736382a1a29cb184cbcff918a52345fa8cb98bb14232ff3c84a9fd661f47ea8ca50c520e43632a53c9bc47452c64f2ff0aa41cfd464f29f5c88d46462a32ff202838550ab258c98a9f10727a83c952a7f5885ca2a868b13142aa96332f1728ca4b07101668a3629625cc5d7f4b)
(br 53
(br 165
(k 7 10 0x224a5082c951ab120e8c852c050d41da2a90d51732f52896c5d2714a4662b2f25a2454997c1d526f0c5588c5548c5244550f2b123286a2ab9448a93dc3895444a0e354b98c9e54a9f152448c552a628c84b632a983bfc44885588711543c972fd5288ca4ab10da3ca958abf)
(k 7 10 0x8a854c04fd8e8c584a1a45c54cd48ba1ac514afdb1cbc449663f486b154a11e7fc9441e4ac558886a242431780a1ad112546c1d533f03ea5c8911252a35723fd62163174358a2430112f0d12f4861a893442a32d97c1d5333))
(k 7 11 0x3143f5191c4f222546b917e235191197fb14da4343cc6512b10ff368832e496a560e4348ca1a5cc548ca0245572ff44aa48c90d4487fa25521e4850d5309c4448f2a35f92f3fca308ca0b49434a997886a32794f9c572a511a2555220ec912aa922eb1334fe11958c5d7eb3)))))))
(br 150
(br 88
(br 98
(k 6 9 0x12b0773dd240b63b9ec2d99b2b91c245259a92820c895196c2255933692857dc5c7d93b2d87f3dca73d84894afba6c6424b2b5195707)
(k 7 10 0x2921ab4993c1c9ea542d8590f349468a4c1e4e3ec5f8ee2dc540fe922ccab3bc1d520c93e94a8d20f271f68aa0ea94ac947d895495520f655cfc55c1e4f010839f64a2927d8a899225aa1f5012cd1524aa4c1d0a29c7d20e2d9213dc9429d257fcac1ed123e91751e4afb0da4955290ced4b19))
(br 98
(k 7 11 0x266adc5d129f11945d2346a9c3ec419072da8d3ea90f25388c9a4791472da328917e4ad251131941cb6a9518f745d16a522e2360e2c9172823fcf66ac8c564f6a09ab071399f91722f3f14f2312535c1dfe8d20e3de323548ca34b6a53c92329424b414ac1d524c44aa625b0b6389231ee5b98c242625296d2a2fcf738c1c41c6512ab)
(br 104
(k 7 10 0x59aa452bec5495623499598990fea511252aa4ab7dc5c5992f52854a544ca963b011fa2aca791c144c8a19fd1928cc3528a52648d08d529fd6622493a5435a34775584f9863fbec6194a2b8fe5b17eab09f236a252d3b8c84695495a94468ee91929ad5307)
(k 7 11 0x4644492aab131495fe8388929e32b311741d2a24e7ea2a2560f49448a48ff909c4898ca947da122ccab839151ee4ac1e4a21c9708f35c1ca510eb325e20e76898caa450ca35292b3fc46c1c44a95662544aa348391712b073c857849254c9c556cd14e10a9926292a34a1883cf4fe4c51727b090d6378ff0746a556620a83a5492883d0d274a9c4fd559150ab3ac1c2fd668a8979f60f250ab83c0552c9))))
(br 157
(br 52
(br 134
(k 7 10 0x64acc0fac331546235194cae4112c32fd2e22c8cacc59afd32b50b94685522cbf17eb517e4bcd6b98c8a322c3dafd8aa51322646714a798c848d1ea362ac431515479214559225d321ee8f20ebf5186b1fcbf0e25fcfd660d66f08725cfa3b90635cbc7b9fd86a9)
(k 7 10 0x988b32c64705162988fd033a8e9e52512fb2a2a48a9a6897a94e222ca37ecad73150a9519660a9a68e2b98ac1c6296622aa326572112d52fc22cb390a656a2d4598ff41b54358fec35486b166bf0cea30c33e98a5c9e4599126898a5a86b5ca2d4a1725508fa6a4679106a4c1c5183da956641bfd6319))
(br 66
(br 140
(k 6 8 0x1e4a92d45188754b54599525aa64458f222e6651d1221c3dafcfe0793eb54d135a94909865988f33844a941ee9241becff41cf2b1)
(k 7 13 0x68a622b4b19181fd92b329464ab4b192c147b92a2c5f616654446bdd5ac9988f7254589525f8550d68b56b264b1511a5885195ac903d962971548b3dd5a166b14ad262a166d1294ad166c924eb131430d06599467baa64b0713211a995a88d5883ca8d8a2341ad62b320e528bf7ba8c2cd0e51b0d530d))
(br 123
(k 5 9 0xafc3457e4b0711b1545ab4618c52e516a52a44350717f1554858c1458c358aa3)
(br 69
(k 6 9 0x3fc9f8997facc839054357215c7f2e5322b2a1c550d64907232ff6aab4488a4a1aad3c9322546f4484550537d7c86a0b3f4bc8cbfd72a5)
(k 7 11 0x146599ac7f1624150761862ac45898aa516c529ad467923a0556495241e92ad15a28e5683ae62a1fea51732b18a0fab12a5aa1fe872cd4b498c8ad2a42fd72a517e1e51eb10f659a661b5112e5f897568c55885faa5062b42e52ea52a58624aff0ad2e65692c15070fe4151a2c4bf54c35673f)))))
(br 66
(br 164
(br 69
(k 5 8 0x156c91120d71968a948392a86a32324c32aca544ad420e7fc65a21ee7fc5592ad1128ca1ac5)
(br 123
(k 5 7 0x3ec8c2c43eaa64b0712f58c345393e9592355c64a1a4611ac93545444697d5a4aac65715)
(br 60
(k 7 12 0x9f12345eb6a31193f5050af0710e2b8be4b2327ea0e8296d472b16261893d1c869238c8c73316257518c553bec838c32c5122c52e1fea3529ac2b4c55187ea329398aa335827cff8cac4c5539ec1c4fd2a59220e82a3255589194358a45c46c1d9aab)
(br 51
(k 5 7 0x19258acc4fd6661aa41fd66a50952a5a24652b5898aa70ff46858aa4c93352aab)
(k 7 11 0xfeb316241bec2c52e6b09f7e91a22482a96ad254fe7b16215c6b5498a1ac86ac4bf416a218a9f2fcea2631766aac3255a2254a15a4ad0c80c9cc5588c518a58a24c95587dc550d0b11ae0e12aab27c55a1dff2554858bec539666b14a2c4ad4b93e2c54e7b1214c45fc962e868812c632abb1834b44c925e2cd7ea920a8a8fb8cac6a255)))))
(br 123
(k 6 9 0x4150709564c543d8c5162548992a51ab317ea39588eccc54cad570d14e2ccbe1ecb316651a9452c565629d5719)
(k 7 10 0xfb12e6b11a3592326e4acacfe7b0909c4c598a1aab0fb4364229cab8c8589ec43656b3066a566286aae7e45501434438ab5f92b58c66a25509558952529074ad661c4955592b4bd4e672024750dad886d6d5610e2c4be31bec83a323161aab99886a32a321a8caacd64147dc641ecab8c95262c354e79)))
(br 85
(k 7 9 0x8922c84a54f70794ad3c3f48d959294aeb6316673f115a09622128922a84a5656bf12a24692ac51a2133fa390912112b2554895c951b3f358b10c5a083eb151a51d3f58cadee152c324a62ac48a8cd38a3666ff)
(br 82
(k 6 10 0x3fca5cbc07e6b3ec5fcacff519e4918ff4bc87a5897c1e575110d5f8b94b858a5d861124151b2b59cfc8c91934882a0e7fa1aad3c87b1aa6f4490749c82cfc86cbc8cbfd728b)
(k 7 10 0x1fa8a8eac35ca8c3f546544f7154f625715435161bc3ca8d8652d1512e45c1c97ab60e2439e451a0657096aab44aa4a48e1a11aad2562a52c7fa124fd672b146fb6a8b328c7da5d86a911e49c0b7253eaa41fe8723e46c55188d0d59fbec235732b4b92ab1))))))))))
(br 87
(br 89
(br 141
(k 7 10 0x435011467b94e80c647ea02d51fa26b1919efd4f89ac649a92afd4c87ea24414ee37b3c4d5053b8de99135829ed1ab91425c895212a122536173254266a4c5254044fa84b909f8f99e897eb3492913406a24c5250fa2248d5187d7bc366a112b944c19a8926ab98fcf44bc949fc05fac9)
(br 139
(k 6 11 0x3f5425c912cd1fabf0cd354b68b057518c93557e234948959ca0489202c966a6c0897eafeb73f17e0f6d504ac1e929287b80b3486a02c93f851b248387f9293920f2580b351a0bac92fd534b)
(br 143
(br 101
(k 6 11 0x5ca54a124437a64829aa649fc8682269296d7e26514b58295f7b85097244d2482cd59a8d1326a9ef1910544895408955c9050de95112cd4f9292728ca05aa2b51341592fd)
(br 77
(k 6 8 0x809ec284957e8bf2772180b548690743505a48ad20a7d9290510a3ec8602c912a081234b34950890c051240592cd)
(k 7 11 0x868bf80cd415ac9908891aaa15fbf4405fa9f89327e89a343792a46a6572102fd1425ca359a4fd0141454c4c378579fbf592184669925a9a482a2a7bcd41fcfd8299b3fb5a2c325021fa816a86f468132573295337bf4a927a8286566a35163f464c1464c842d5328cafcf619a5f95ccf226356425faa4484cd67bf67f3b)))
(br 131
(k 7 14 0x66c8c33e4624c91b3d1a1571ed9a6aa8456b24ff511ee2e5266785092acf3f8cf4dd0c929926aaa44951a1eecf5a840afdab1924a8c849d2e470d0649726ac567619acf918c9354b91aa6492616d9f230fe16d53250d55fc669646466993237bcd4498c928a5ab34929929346952334284f6d532465a7cff3f)
(k 7 12 0x232cb1ec26e1b4f21a4d5190fe1fe6b054369f4b135668b9486328085c992a34861b571263f86488d5cc14952d864c14cd3dcfc4d87b26e0a2e64a8cbdc2e492952c9868a927a4f5ab1990919234ad0cd2e6963342b51ac92ba2c435927b192cb7b81dd1ab90771751ac9192d509ed2d424497e0aea8ae4c9468bf7e9eca58cd355262be2a696c92ba2c7e856942d53fb2e7f13)))))
(br 134
(br 98
(br 100
(k 7 12 0x1363dc6d3f117a5a7e7f11a4fd264dd5c47ad4478ad1ed260f71f45d2f4dd1465a0e26cf69112347936225461f6a326ccb1398fa4a7b489dc67aa41e51a4091b45d22296146ad2d491a6cbc478ca3b95b3f3d9174489ca7f1f46d9e8b)
(br 45
(k 7 12 0xa99dc945f8a3a7e8b27caba04a6a2663130fb9c858d6cfb9fa9717135b185299e8b9d8cf20e679e4ada76a59c91356c44aaccb0733b9fc7c7b88d2041352224502b11229f3d8a91179cac49f448899ef312b6244b11e5064a87b9ec9f2ace54a1529b2259f1b09f8989f5194b4fd2a51509525621e448ac448a7c812560227d5752c2b42aa25024acfd2644c2eac55323)
(br 166
(k 7 11 0x52c1e67f2517e1024fbdd5798c4c98a729fa9717079215465a87b24c9f1f6a5488b519624d060f2937da467e19ea92e422d4a679e489a287b07945a4c9fa7c2a64a8ca96972f2265c8f22ad522a49fa583ca4c4f881499eccb0f25aaae7f230855891226c29d4a8b4884d89fbed167f0a5458f6910cf45a8cf21ec5893e89152448f20c63dded194887946546a541889558cf27c3d99e44a056b1b)
(br 177
(k 7 10 0x13ecb1124f9ec2a4ea22cab4089322e8fa2cf21e4f61ec45d1f3ca2c93450a0c6d393c8894f897a2e8399e7945a8c33d074a96241c3291e7b33d022ac9522d12b512632c8b24cbe44837a2d4a2325ca34459e49c9bcf691)
(k 7 11 0x227131327e1eca541e97250f2448812266267c6c2541de1285588934483d8ca7f514b54084f3cc8c125a58adabcc6262ac9ad2e2e272a332c409ee5e19655cfc6589f204f74b9182453e7b272a533c518f641a26360488f307a58919fc943ec832d67e226ae496972f0a5a587f2d43d926919fc8c20662244f627279528519e59e5b53144c6ef245)))))
(br 100
(br 84
(k 5 7 0x7524a469454d4ea590f79aa4a1a48d4b8f7679f45052f2362aad)
(k 7 12 0x2b52515a51cec92946fb0ca56b2c2d4653d8f765832ad4c62248d996f746cd491892dee5e4849da4b45243538f9454562e22b2f47c2427d404c723ab8a38da6c9294b9187d32d014d8248fe1ed4699244489f4808cb3fa748d9a8659573f048c548989a2f4b5b9dc8d8917b9463e8652256a47c29d1267cbd3633c4063616b3f89a256e4d447d3b56c547b024cf32f12713a296a9723e8db3d1a8b))
(br 92
(br 84
(k 6 8 0xab2e913468ab0f28b3ad14558559d69a9115a2e92f11544c4d1a25e5fc1c4fa24cf3a892aac44a4d2a5b)
(k 7 11 0x51a7c930b54fa446599e49a541ed6a5fa645f822e5e7d2b62a33c489468b0932d92251a7cea27d6b190ab196559168a4891514588a4aab0f665b3cb611352df693112ab0ae16e3e58c3c96d9ecb4f89311252d2624eae5b19e44ad52a28e3dc4c9120e56ad4899072b4f2488a733d6b630933d95a5b45a34234b6488912754622f4b46d3e1e45b28c9f912912343cab5160f2a31124ea448396d2ab7))
(k 7 12 0x9507f4294b1913a4552a9b04d9f67d8a892aad0a4852a52aa427cca1dd6e4d80c65f4ee3241d6e654293f41c91a0e8a9dd1a2469f2348384fd8e469b3e9074ab2c23251cec20e327b3ed02264264ca56891a0eb13de328112e2de0e956588ca9c45a24659125553f4ca559eb5))))
(br 139
(br 74
(k 7 11 0x6a9527d8a9558b135536bf16e458894d8a52125f9373141c98a26da1e52316f07116a5262aa90a7ea24cacd107237314556e18c8d5a88322c83912ab488929357dc55fab9246989314490712941d1384a248392944ad44a5254b5392254afd2789b5385b16ea51f6529628909f7d94713f4b2da8c448890df3952a2c83a6244a6d22c5)
(br 84
(k 6 10 0x48a0241d5ac90fd2465e08949beca694a83a2cab89888a5a26e4a9113655d1562c509320e8b2ae260897da4e5eb9058c5536224a5890a24739fdb45cc5556bf)
(br 64
(br 98
(k 7 12 0x4592544d573f52ca483d8baa4d142e97eb5949270f68394b4b8cbec2ac9b9189b2ad4b8388f3554a334bf272a4d2cada9ea5a9a52eba9105ba4d1494a728cad4f7011122ae4e9f93f0fb538b541ce44d9562dd15620f65b5f9454e4528fb3dd259b110a5325f646626405494e49ca949ca259afd)
(k 7 11 0x3543dad45898c2c5f61428c8a1a4a02929ee967f24a6aa6c4486a9fc51a3490a5e9b5683f91a4dc8c4dc1c7ea2602c920e898d5554fd4d47ddb47e935839357d9ee921fc2a8ca093becfe7b52a26621367e9ed070ca18c9b2967f3da864a14a772fc3e8ff07126295466511a1f6a37ea24aa91a284893f86ace5fa234a59fc44bf6927b1123da6e02cd))
(br 79
(br 92
(k 6 8 0x1564313f4d53155851a4df65f127a288b2aca31f6fda48a33366a8926a2d63211245514b50de916292f5347dcfdfa7b)
(k 7 11 0x41d013e9072ac7e8fe7b1253da6d4244c52d4d458fd3d9370144b341ee2614b3f9ed9a1ec3b94b44d3532a8d222b63ee924c498d3506a31facd25a2534d514b227e8b2c69fa967b2ac2ae4ea5a7e5ba4c4d124e43e8913d913449640f7019ca12246335d14a16cf62ac5b44d2562c5))
(br 102
(k 6 9 0x2acfb0c52e63fb55434d1721ed433118a16a6550a947d949898a6a86a4a96020fe6f16c294653fbee628916e16aab25a92d2e8e8f89952cff07)
(k 7 11 0xfd2d45aa449694d2ca92898987b0a54c5079ca4498a927d9314194989a2546232569ec8085d89c1c5748cd2672a5052bf4fba497109e3dd2626893cb1493a5e293274489296a410b5a4a3a899f848c960e98889127072b49129a44a2afd3c9494d46294b4996e450ae5b94b49d3546b918a568ad8a9311217da2698d4caaa02405362b5fa62cbd12c9))))))
(br 144
(br 84
(k 5 7 0x22692a3280afccf04bc4c92c555a1f44db3e02c9)
(br 74
(k 7 10 0x8927c0d31f44d12b711d9ea0291a6423a8980834c45013ee7acf136293151f61fcb789a2596b120244ccb7eb540af3133d320d24fa833d448892644c53d4c9495053d44bf62626d254f45299ea10cf92a66222ae1aa9b2ca0433dfa5b9a43f93626cfb46d6e7ea2602cd)
(br 79
(k 6 9 0x4f43d9071950b3c3ea7a1367d92927809158c9190fa52ccb27142fd6ab2c50905988b1264889faa19289928489898651f4fd26c49cca3e936b127a7e832b3d36a12966591b5b936236a57ea2602cd)
(br 100
(k 6 8 0x5341435abf62616f1398a24215124c4cf328890ca4bc7b44cfc1fa893da5ecf5ac04494a190b31829250f6979ab318a88aa7efd2de26ad)
(k 7 11 0x1193f44654256c4c33cca1eccf5094b011192dc9fa65961f73d0b24c8a59f67b4752f44c04519aa4894e3dc5d509013f5131967ad4529321fa7b2ac34a944f44d3da6492a0a26e02cf5084bc659ee6305143294937e93d5bc4c6796e1fb2f47451dfa7b52c0512cd)))))
(br 84
(br 154
(k 5 10 0x107424b90fb2363ee2afd12220cab24cb7075c90762a5411655c1d8af71256491541d56bf)
(k 7 12 0x405071f622a92ae60e24b41324c580cbc474888938a9079296c55a448ea4afd5c893107444b67eaad8a95041e4a428fb0164883c050910655c458ab1013cb6751741227522516b720e1d42d9fa95448fb1d55a930ae41cea2547517512ab5c883c0449ab59209f16d162d3254b55707027cb655d262296a258b13192494a3c1c224920ba897ec7d56bf))
(br 92
(k 7 10 0x127250fd8e82ea4ccf8c9198acbc32d9e28e0241c7b3ed27230974c612147318a893405258282ed2d6b048b2c5b31b3e0f2707e9f67b67c6c3f6b25199a46e0a454890fa225568d99705b189f85b7ec6c41895335052db2d3b1f)
(k 7 10 0x41d2a7ba84808404f641506cf5092ab5212839257b9014960a16d2a42483a54f721229a7b34c15422468da7216a7b34c144896a3de9a3dc9ca54b7074092f25307424838cb8fc1512c519e44899314a10cb8fa260a2848948d1b8482da54c52645a8cb3f92752c4a997572da8496a260ecd)))))))
(br 81
(br 104
(br 143
(br 123
(k 6 9 0x83c9c48c4fa5e6a8c88d22c9289982a6ebeb30a527e0a495528cae4416628394a4ac9f91b149a90520ac53d93546656133054d862c1462c1e76bf)
(br 141
(k 6 10 0x2e45cce45ccc4cf0a527d8a3f4a0c05662949ca7aa0a6a9f5c88d26a9f16667d056e5b2620be3bb14b752aac4a95a3549905b1fa349aa7d661ecc92648c952a527d7297)
(br 147
(k 6 10 0x2ac90c14970b714e3245bb5a2cab1732b82cc480a0a1165b5bb3c4684593a8d9d84fae65627d5707)
(k 7 10 0x16e9b20aab2cc59935ad90531656294b32de43750b98c939629315b9e44066a2fcb98ca745b98a3d833cb32957eb74d92b09f62aae0e26abf1922acc9248ab38b14b782cb45597e4ba623159e56c6297f2524652ae61a25c315359595b494d6bf13a469528c96e55d2b5058aab8385cc8cae90235aac7ea6a282ab10a6b8386b52afc26d7e5ca5e0333))))
(br 150
(br 131
(k 7 10 0x93a3cafa6a33e4e495522349d21467a9632c30695294b4f8a5a34a94951967acc89a568ba6a1f44ae4a690632d86b34a95521f4349323da14a589d9a49fab8f6a58cafc27e261fd1923435a7e2e14a48c644fc5e661f69f33e4eb719254a320a51a5532306517e69a68e313ae8a388d35d2e2e27d17254113795fc4c34a7264c9656c5)
(br 137
(k 6 8 0x14a6196e59d7c294c32de4e3144ca32afacdee9f0a9ad897538ada9249a952362cbc498fe0a5318c549bec56d8a7bab83db1454aa28ccadeebf)
(k 7 12 0x14f0b30d2cf64c95310896294d5f86b46d6692c5c62831656a7988d53159e0d71759c645b89d2453110651d2f0925bd3e92a58c87f27c0ca892953eb711952afe2efb2464d452b0c52d3333d4a085aba957e14da9a958b1997a4e19b2525433d6e85119909665ba9419e69a78a6a94cfa9b16370124618b2325e3269f1b49e0218b23122c99292324ec3132b32fc4ab265705)))
(br 80
(k 7 11 0xfebf10a2fdaa48d8a4186aafcc52fc644d5f69288f2634f4be362fc6acc4972368bace32fd2369392746d8a4c4b72ccfe07e98a7b1fe8f4b256314f6f75fc4c1a4793dcb391949928939ef2105f619662cd9f1b958c31667f2fe270524e49e52214830bf62c4e324ac4595695ccc334599a4fe0d2b3678811a46292b2ccfe7b5fd2c4595695c9e4b07)
(br 73
(br 123
(k 5 6 0x44d0d20e82a1a29632b910744e7621b3546656bf)
(br 171
(k 6 9 0x25680a7ccf1014142766b0d0ca52c65721aa5c94a4ec657e44c7dc645d4f30d62cbc29695ae53e67862a1b2b4657f07)
(k 7 10 0x10517e202a55cc642a5725f86762c344bd169593f070b94f97e2fe6a314bf978a519c2dcfd4a98a79a4c5c40429572fb8c88b4ee1a2b70d257498b92b06b2ac8b928fb15b4b8cd9445cee0f3318a4b8b77d9234aca0a56ab1415cbed1e1c4459f6c51167dae65e20e8b2dc4589d7d89529692b94f8fd41d052dd9f27)))
(br 66
(br 171
(k 7 11 0xc548d3e5f82f8fec32dc3c93abf7d8c3035ced863d93ebf83c64486261f6b71334bcd252afe324f6370103fc4d865f91b5bc143f9234ad1b4f9236787ba369f6284fccc4ccad0118b135f91313e67c6d6f0d)
(k 7 11 0x12492aa45f841c95526926234b2491a0e6790799883b0cb7939e444e5e233338389f46446c1e4e8b0b34f97e4ae0e48e0af717e13b073f9354959e18afb29e3165f0d0b72a4bf928c313abf8cc1e662dd0516e6188f1fd1a15261c959f0793859d1c649868f18662cbc98a0a808b786d3c2ce022dcc52ce1acf8d886b144bb0c4961a273258395189afdef3b))
(br 157
(br 52
(k 7 11 0x14f4bc5298acf0be478fe44d0d41d7e0d53164f0141d0d679e490a6683a4e47899b0c99ae65e4050d166107255b94b16d8b0767a2c5b9662e4c930d1e30c5b9667fa7889a94c50a535ae65e4944854a5b953629670112f167595298b0d67c6c8690712554c3513618a95c90724b0d44d7ef7)
(k 6 11 0x12712744c5bc1cfe44d077bd7c12a9298a79276667b8529667f8dd3c3d84ea6499a95722b4a9097a8a36a56191b62907028a955262c35ef2f11944eae4e9eebf))
(k 6 10 0x4bc97d2d2706a9b47d5487d5691941ca5c154b5115a62883d2c83c9e821ab1341c91c16ae79107938871ec278f6a597a2c27e4683a26f7)))))))
(br 134
(br 98
(br 123
(k 7 11 0x8397a262ac26a5b95a369f33eae8508323e9e496be1dd5f20e5e05b20cd28b12b34aa59e152cf11254a94c95fcec294cf8d95f27cbf33e67110ee4f827eb73913e2e6d3455285597f3908b3c91222c9f5cd160f1f)
(br 141
(k 6 10 0x12f15244a7c54b3ca7883978774be620ef4f9199f3b11e4f827d7223eb6891415489f5cc8ca6a72a5a78a3a76a0aa59f112724e54a1415496d9f1f)
(br 171
(k 6 9 0xb924695aa48fa5647d2b19f2f5492b1132f47cee6710a4ae721a55248d2f47cee7912f8989797e4fcc44f97f0733e562c42f9561a59e44d3e8525e678694fa4e4709)
(k 7 10 0x17f1724a45cbc8b92315b27c265f4920e9187f5486720e919e4ee4bd173b0d227d721867114f279b4a79a5522c48399ea925e8f8ab8bd8cce5242fd2f3bcec2ac9bae95b1f3c9174bc8ba5f4925f3b19f1147d1645d2f262678549624f91d261333))))
(br 100
(br 143
(k 7 11 0x1525b9e4958b73ba743191a2fd524d8951c4b92a4b73c83ba6c3badd3a2b441b3d17330c6598ad2cd162cc5a8bf4a98c8d0d245956599c66a5053515b1554bdc0d2970e2cfa091533c9ca821b67a234b6b35b8599a4b94ec1a4995852a5c8b333d1538d666b1b)
(k 7 10 0x7f1ee4eafc4a96a9b26653ccf8dadc3888d9fccf5a92aa92de5b952598a0a72b567a342b4952fd5220f3b3f89d52666056cee2aa97b8af96e7f256bf09554cbeae770bf33e668b88d15aa99793b48c4a97e67cac29c95469532fab854cec54cadee93))
(br 92
(br 91
(k 5 8 0x126fb16e668da7c24e9614b4d27666bf0bf4e8abab8b3272a5456371f)
(br 84
(k 6 9 0x1411334a9335fc444ccaf1f0ea25cd25fb0c47d113a8b520e7534a7c22e6611e699d9258f9574ac5f93f3388a9447c9f3a828cbc8f4a92f27d4a93)
(k 7 11 0x1dc46e3e49a7c55d1b3b88b236998f87525526631264563e2ba8a9d43c93a4adee47e36a53b8a5599333dc7ba371f272296671114a2d92e934f84f95b15132b511b9d9662668a9e48fa5f1b4f91f0ee49cbd16a52384ee9a56c540ee9f2d9155f9d43a84996cbf30849a3f2b3c87bc4445c7cda1c4ad8aa9413f1b4cd2388845a94998fad4c719)))
(k 7 12 0x8f4bc85444a8a128d89b7b9dc4543ba948597aa41128d236b710659c644aaa59e12a9d152f75f92f22e33d162fe13330bf999095165ef7152679162a4cf8d8892645faa5ef3b0b78489f7b8951c50912a992244492aa967d5d0a15244a934f25689a664cdeebf16e25645ccd1b8c88925552cf88834a64b72749d9324fbdc4aac61c4b74e9161125b152978db3e3eb5))))
(br 139
(br 141
(k 6 9 0x314b99acaca6c045c8a7a558b31202928b914f4ab16636512564898bfc53e464a53952895448a3a9552fb62cb41c4a95c8a55358a51c5cd3df711)
(br 147
(k 7 12 0xa592d7d8fc263737d97c142b5112b166854c8c295534d629310b17dd25927f11250889588465134ad4aa90d555cc42a557236287da4c889422a526ab5c84a97244bec98cb5928f07d25489668a4c252d0b1244a996a2256d344b6133162895c245292aa4889a3292d2cfb32a4c5594d95c45729f)
(br 165
(br 150
(k 7 10 0x2323fafc2cc5ba56922de4acd20e92b24898bf27df61f61b43fcd6a989a269a4ac52632ff1263f8d71307f1ad3e27c7f54bed4a1ff2b0a97f93f13918226269f17e4f86b89a4aa90f64e5613896164a560ec5)
(br 164
(k 7 12 0x2fc7f1729f07d2e4da3ecd22d83494a8535aa4069509fd9a810b9315264ad071925ca4d2a598ff1927f3b8ff16a7f0fec94099c5f8ad16e956491912a4fc95155c8a548d8a7917262a0e0a595a2a83d7cfe2e53e3249aae5fe8b11a16b191264faa5725b84fc8d8a41cb313e6a96e4f5f835b151541c5faccff09)
(k 6 11 0x569fe16e1963292915354f92a54ae49ca6a0a72e65e8b2a6322b64ac505bbfc499aa3dafe6a2fcc59786aca4465ab353f841dfe314fe1dc931ec7f5fcd45fcbecaa1)))
(k 7 11 0x2635f11f6498a47d72830c598827afe328388126240a0c669ae3eab18a80a624460e202a4b342b4a22049544b2483a4698b163e294a48d598a546491f6aa057e9b28aa4a222b4b915a35b141ac9ebf8384fb1462afe624bcbf0f24ec7e035b056b2427ce24ab1488ae6be0e254ae427eb2c51425c89f62b355603f5926ae1e927909fa4c249d152193494acb57f2b))))
(br 144
(br 100
(k 7 12 0x3f42d5fb132265383da15673102ae79b2cc56e2149dbdc58e3e7d9ef49293258a84d96f3116e93c960a0411a692a90a5aaf317fade26951053ecfe414aba36ff0308f35982c7d362cdfa4943de2b1f0f73b882a2c4d52ad0b54484dad485599520d2b723f3524667c9d2b01)
(br 102
(k 7 11 0x1371b4ca929513233d16a11420fd67a2d13012c47e93ebf09f8087fc4c20dfe8fc0445a369f4493133c98a647f9f647c94c6e021ac7fa2cfb23f1b89a252ab709b8f87e96eff0c62253620d6e27a897ec7e36b3)
(k 7 12 0x5249dc64fa5095b150fa4495aa51522cc34a54449428999e8b2562a626f7a482fd42991138ea2433d163dc7eb3d2a1fecf09b7bafd42699e82fc4ccf63aa111b22d122757f1f808a1112268712250aa51123fd4223e95a76ff2369dbf59e274f75f9a632b5202232a9509194047fa856603bc041e53f19529f43c952ad0f72f99e24b153fc8cb3d52a16187f89d80cd44c8b350bf459c657ed5)))
(br 149
(br 84
(br 92
(k 6 8 0x572842557f112824563b1f12e525fe5fb0c628ea3f63e2931588a7c52cea41c896290723e97c54a0a252a930fd8c89f8a88ebde764752f27d2628afd8f95109f45aa33313f2746e22a5)
(br 98
(k 7 11 0x88a5a446367bc4c4a62646e220b7131c6135b25a929291ff2d8994d14b3deef250b649c4e3227cab04acb6aebf88a9419227cbc9f849194b429dfe4f957284ff09a58a4a5b097bc8c8fa5227e1288888a1271b69411a4a511f44682ab25ac94a90929a13ef32d24f118992752cf792c1c29e968d8954a5258381436dab9c496923aba9c498d2bc8b625f4b28f23438e3498492d12d5fccc238b72746e22cf)
(k 7 12 0x2128e91db6a1c22284d24a7439a5424aad4295253e8d521467c451244488c55075684ba0eff0b54b84090eb523909a5b3d42c3111284ada884f92b11186a1848a1255eebf10a25b1345496c952a41c9dc943de93154255ac9)))
(br 74
(br 98
(br 100
(k 6 9 0x53cb4cf098afe5b131ee8d8558f7312449197e6996c147b844d2534afe5b070fe5f824e46a72fe5b09)
(br 56
(k 6 10 0x1f4ab29489a0e67a2c2fcd220e91aac5fa94f227c29622bf44cb496913a49059cbdc4a4895594a67c6c7f9575f93e3fc55cf6bf27d5709)
(k 7 12 0x10933c528f791ae4248ba2d4a2891569194a679e44465a44e96222cf41e4e4b483ce5ee0f6bf0f249942ab84847ca155cc498a7294a22a533e3624652ae45fa465299e7911b3b8bf88a26f2451fe479575f9091fa9ca0e919e43dae47f97e8955898a12bf6a8339eebf23c7ba367f97e7b2348db554a20a89a2284a367ba24446367bae53e5b)))
(k 7 11 0x425367eafc849074266a7e94b46c0ff574fc248dbf566cd0f7143094c88b1671b22250c259a2248ea2299149939a59eb525a8484b60a8aa135746d3646c494fe969ef0711b3de6315263099a83f85aa347fafa3f0711fa391b1533e4ec9049d5e1247e3611e5b2644b8b6a523ec92127d8774b882c7d492128dc44b69f93897d2c8f89f8ac9c4fc6dfab9))
(br 89
(k 7 11 0x84b3d0717233a328284d8487f2360f490fd6a889a128d4d59a64cb4678cd324e289972173514b62227c649aa4fafc4493507b9aad54228eb58cb3e135719e464fd2327e96e9e7f83f59a5ca5e3f1b149508a4c644ca857e649492728ac7d72f7)
(k 7 11 0x2247e89d264898cafc7eb3444ac423e42afce2b51493f57ead01f4a5a4ac64a2321f692b125a5154d3682dbde928989820b4996a2449a5a888bfa4c24e2c52324258a18a38c266a25c8c9337e9e45f8fb0918af70ad0e2a51d4b60e2ad1f4a54b8713f4f293a49154148da2b190b645cd446d158c88b22b1b9a9c446e0ac51498abf63e236c50da2ac97a4c9c52a2a53e361274d93bf622b9))))
(br 154
(br 89
(k 7 10 0x1016a9731922a13264afc3264a8ab3e970725a4661208d2db3e0e1ab09173190a167c1c2d4d567c06ae7bc8c7f866972ff928cf0a15cbfe331b12d1729d809ee2e464bf4a93dc7ba5c4a4692259a2548964834adc9f5c96e371f)
(br 84
(br 131
(k 7 10 0x4242d90926c049508b61a84508b64385b4991f23f535582d9ac96a3e714953e4cd2749586c524a2ac93a669db0cce11eab849154952747d16b90269a426c9b098093b16e9dcb4f74252a48d1f4958ac9)
(k 7 9 0x619925f94f5cc543fe37251727f8f72367eae62b1f23e17264c7d2e09b84c9c4d97f1f6781dc9b84b145593eb9067d3e12c991c045a9724bd1ba6853b5427cea1a4fab98a89327c6a9094fb164611b22d42b51fe84b159f19))
(k 6 10 0xbf20e44844c7d7ecd0e247e0247d2ab511b3ecca2332d47cb624f0941c84907191f71b20e46e0b1f44b141f61248c458fd4ecbc98a46203732d92e839f7274985b20e8b2628ac6e3eb9)))
(k 6 9 0xc93346a99b6b56e5b1f15112d8fb34cf4dc8c849250fe5fc4c3f8b5324a0aa59f2383d2c152c98f8a8b2646f7)))))))
(br 75
(br 104
(br 89
(br 141
(k 7 10 0x8d1053f92d7ba7c404fd9084fa162666a0b3f0d6669422648999a82a34d59dbfc5690a40885349053341166b41559192a5323fcfd44c9abdccd4151a0859eab2fd0fa0b6f74e94213d0a66cd53e2724fc85ab1f)
(k 7 12 0x435070cd558b71f0b6959fc2161a14938933250b6458d68589885668b908f90b4535a660a8d10d5f90d9088d13a1ad1b25899216aaa495a3a4753b11a4fc163e0c942a348290a46a249f89bf42363e44c21626ff0d25151b1f4584c9a40e25b9aa329f1134665a5163e8d95936f7))
(br 95
(k 7 10 0x12d2744ea5b2b0a99da5a4f9266b1fa2949d8cbec47cea1fec3355422f70117b80c6434c354a9b2269591d0f713508a19a91347c266560e67b89a85fa4ec7db0d533f21a1ee2644d420fe7b9a85087b52cae3230d5211f52c1452c3536f7)
(br 92
(k 7 13 0x41c7bc642ae7e7bc4c5293a4644ac6cf70f7529a59f3b052c35014159e4f835b3c9f7e882c6d1912b4f89f8dbf4f629495232869fb3d1254fdfa93c4c4688d9389523422e7e7d7ec149aa4e46c26cfdfacd55c7c1453f67e794695a4e88d275ee27e4f93b256683f519358f32f09f7ea4b13232f7334ca4650d44c54a1c869338cbdd4a091122712b67e8d15a4f9575151a11aab66c9c9589f9fbf60a93)
(k 7 11 0x931fa82a1a9b1139fa6641c82a273f968d549827e71939521ddfa451220fb3f7e9ec4b60e80b563eab09d968855392713b809ff190fe9389f8cc4c4ed3f2772734c1483a268c90d44c83ce483a27299dbdd4a19e8719ef7106d50aa928f75287dc65076acb4809f686892b54f21fe2646c86a273b7b9dd521368cbdc8c9faa70fd3a87e90e232fd909ee756aaa542c3))))
(br 89
(br 141
(br 143
(k 6 9 0x10d1222256b052a49e9ee58c649e9051333d4683eab33d2b3354fbf486a4a095ac9ef0d0d242c166a4f48507d9ea34d57eb242c6422e45084f9dc8d5c8d544bfe6a3244693eb913e4f5356aa25facd)
(k 7 12 0x21480b54b110142b24358fe26acd1118cae5ee9f0b94950d4068e2d4d6324fe354cd4150d9a8619fd5228482d6c6b1927f7ecfc8ca624f59a234c924a26e028cac466b56762c47e892d1e56c93365a354b113e4c962b933542ff))
(br 123
(k 7 11 0x38aac3fb2c8ccdc1528cbfd160b992a5a4952d54cfd561fd971303365a33692ff4fd564dc8c4f886ae4ad4688d3342b55254d1ac94583b93f54a32b90719ab35562542c692cd4d8cd325192321932d22745afa35971f1524d8858c842a7c465321fd1acb5a824a7f2d543510892860a83a13356688a9225ac64a95c88fcd456aa422b519fa3e7fa35932b)
(br 126
(k 7 9 0x66c943363a17ed5324b98a8cd23ab988cac648cd6a8cd4685ca550533556334669168d276d543866aac5c99acb4fc7c48854a85018e8896688d1f44f51b0108d65ab42291a8964855845195271d30c8f85b32cd622d268d25611a5b65a7d7313)
(br 84
(k 6 8 0x2c48087d86838c36564342d956958391f24d5ac912a2ac46a4e26b90255625b9d8c33244aac656bf)
(k 7 12 0x1625b0ad588ad64cac2b4a14384f9aaa166b2c2d61a888b5324b94a834d24498d6b90ff35b2626126514912d4d6b982886a02c90eeb95883fc1c55871214d61fd9645c4c80c745cc459a0e2cd2128a89389b245891132cd649ae6a28d10d4059620321254bf6a93d17e86a0b1f095658c316e770764892c1d9a24b0709f658cd49c8c8389f2360a6681c53f052dc7d7335)))))
(br 84
(br 92
(k 7 13 0x6b0d69f0ad16a56a5644c44a14f899c652b14a3c813667194ad0f2f08aa1b2b4456a7ea544ad6af767a2c9587bcfc299132f0b6bf24a86a32958eecf9d91517e4967e95a744652b43ad5424fc959eecf256bf88b0c93a7e899ee1ef330954793f2b25644c9544cfe223dd252263eab05d999fa13f92974455259fc4cf74692b08a2ecfcf75687907741e7e959c54a93)
(br 100
(k 7 12 0x5fc4c4d91f1dd57070fa2571b7f82ae7e7707d9fa763fe5b2b2fe264ad271573f83c94495074d88da5e90a6e3e49ab45f88f89a34a6cbf123939de422ad07276bf9fc046197e33d364bc55c4d231873b17e97a4233cbf4be93332664548a92b219dbdcee12a2ea4ab109d46d3619e71459a63e2b5270d)
(k 7 13 0x29d0112153c6489069446569508094c4d4392aa10e24fc9fbdd1233cf7256aa92b67975421dc454b586964a296a895887741c978cf3fe43192249fa0e19f2b4944d1fa792322464a5d979191368c84d17656ff9091541deea16ab0c3dc2dcfe761c536266958fb9fa858608334ad426a7f01222891114945d4da5562bf)))
(br 134
(br 92
(br 140
(k 6 8 0x294499969d12665a7c9ea2c14a5aa2d9e1595ab3e224f42d517598fc6c95a5e1b48fa233352865a2d6af7)
(k 7 12 0x27e3b9172f23e8dc1446cee1331f5a98c9e8cb22e5e27a95c7e3627b1f25e9eb2c939f84ad3e9311124e7e47deeab27a4a9337b9350d616d334ec94298b63c8d69f13e67a567ecb09f3599e1b4538da2dd1497a3eb57b8f72b53d4ae668baf9234d4b51471ad3324e7eb10b113e6b092939fc4c8aa4a22c774ae8a4aca52565599895a2a7732cda444cb5abdea28d))
(k 7 12 0x23d3f4448512f999ee1128d9f9dc5692b2c8852963214942666954dafc4486946445a2676162999ef198883de32830f78c9c49511941a644a91945a259e3ed2b1ec429333508940c648fa229b5f8cf4648d2547b844cf73892b3f3f8712551a23cf78ca0596b509fa8acb5696212acb5a84e92ab12b445ad51b4d847a7e1147b8faac3884da54388d28b8f84ad16710e29565ad66ac9))
(br 79
(br 154
(k 7 13 0x3d88acfdf6bf3342fe02292854a88cc6c8dbec5f90146495c259e7b2028b50ad415695c26661059f93d8d880a0e5b4e89d5fc948d8fd55b342da2e3e3ec438b58297e7b22c2fd053883931b3d42124999fa4693a4513abf16b2672b8487b3ee7e1fa99c953a5d12b8282ecae12cd4984ec050941cfd0d64a9096689d5560a20a9d7ec9c8aa0e405079788d3f67a41d093f52a66cfd96b9)
(br 144
(k 5 7 0xb113d5095a28602b51425f99a568bf17e952b48d916a15abf46197e588405164f54d8da856b19)
(k 7 12 0xa1232bf33449c93c2596ad2662859ab103db34bf4a8256b284a93273f45fc648db0c8b50ad4455054991147c8f8b5a4bdd338c8828cf889ec458cf1acf64a8f7414e3590cb2c8da44cf73369232d2a7d0abc1511534aa46888c541e49dabc14b23369293938cb1969d1154151d8f83b9ae224cd1f659f4bf14a2e91145434a23052c92f1a5710f311229052224566a4dfab9)))
(br 74
(br 149
(k 7 11 0x424529aabf0f74fca4965090de896588a911939ec82a22cb67ad4a4ada849eeb110946d3623eab22a84ad66a454469593d9aaad2c441d15af82ad1e7e455058faaccf93b241411ed56588889ed9e559393320b1f09f96ebf1133c4159ecb4681ec289128d8f996139289128d88aadfab9)
(k 6 7 0x3f49b6aafc0e33f448bf4f444c059eb5112a49ee9f93fb6ac48093d2c4ab22665ab64e46c92a370516a8d8ab93c0536c9))
(k 6 9 0x224404a152b0c2b23e9260f73f65bf592ad0c3938c34d8697e8cf19e6acf5420fd65b255a284c923a559868911265cfc32d3b23f1b7ea4ecf808a11864cb2c4ecd22b2f75087ec9cf765b3e32b5)))))))
(br 123
(br 84
(br 69
(br 90
(k 6 8 0xc333c1c5571f13649e0e33e329d8a52ce3e690c312acf86a3230cb341c27c6f61c5483a1acfa4a144f8b32271541d861c5371bd9ea1)
(k 7 12 0x848c327e22c5126b91a2629115ca942ad8a43511495730713721a889bd8a1270d1432544572cf052c4c50bfc8a8ad34626d56184ac340eec3a4ab41a63e215feb333d932114a1d4a507792b558609347d5b1564907294257494de1213734cee1a88b3d8a7f14a1d4a511341da2494ee068a0e5d92b3d42d5619921265991167c9424e1a1c67f155c88925a88a9450a1288b3d8a91))
(br 85
(br 92
(k 6 10 0x10d23e1c54d3b927332262a31186812683150ea1b5332d693110931d8f8a11dc8fda41d54249a4413cff3b9273392cfc8aa4a0ba389d63e2af1d5052649436c75432b)
(k 7 10 0x4d52527e9993f88c3483a840ee88d252a1b490877369f64abf0758389347e1ac908996a6a4248ca5a4963f0710a8fc345291f4967f119982474984a1441c899fc456a20e41e133511f88a1a92cfc8c89544e5a9291324709a4cacdac5))
(br 77
(k 7 10 0x83cd423c864a8688dc650d68b0c5fd11929114a88fa764ed9f0d68afc48ca50bacf8c89dc949290f358389199f2b84a221519292b0727611f3388a941a67611f338890acf86b146a90d314d246461d250d429492369b8a599c362230d42b5)
(br 53
(k 7 10 0x464d117262a7c83a3e264c99d885a5afc33d729314e24a89cb499a6f114f8d12264348ac9513439dc92a1a85a589fa1e76c3126468ff12b52afc149a5c94fe8d68890a6ad112a9ac35922371147d6ab3)
(k 7 11 0x99294930cf64827ccfa58df1519f332457219e851255f8ad649dc67a4d672b2328a912688b91a286b153e4548894a8a93527d9f1944c678a533e230d61864a0c464d1418eeff21a92867508eecf24a26ea16790d64892a34a5689fd671b)))))
(br 90
(br 134
(k 7 12 0xe252a2cbf1325fa6c4653e4d9192255626eb36784f94a7b26d7e26c99566764cd2fa4a148c88b2ac9aacd92159464f69f0ea514324b933ab33f45aad8a20c7b0954ca6d7f1f1164d8992e6a22245cb3c5c9131f62803db3d3e33d67598dcdc5299e5fcce331101c4cf3f5594e1932b19f194788f4ed2a1fc5ca749b25e9fa2ac92646497238932cf4588d11b1f09925656cf1028c8d2649fd66cb)
(br 89
(br 140
(k 6 10 0x4dc27e56bf1731f44421e560619ba7c46e6aff6189b2567b5f9234dc9aa6f1b28e9ba920f7474dd49388875ccad9ea111390867a8652264cf9b91f9a85f10e33aac458f6205424cb3e56cb)
(k 7 10 0x48c82a2232e531f0649ee8644c9b9ec8484864a54ad2e63e15a7f27a8d6592919e42467ca6a27f26d432b2868988d50c9b9181ec9567d0c9b22aa1a36562549b0ada1a363f492928f899658cb1931f11f8ad252a1fc42afcc322a206120e30983b3c4da654335))
(br 79
(k 7 10 0x953144d58a26d7f1915a628bf8cd245f95a8c834d25196285b5cc7d1113d8c9274648cb145264e33e322b30562a2c2966e9e907456929b958cf45482a2b1f0bf8a82e8f63b0a596d167120d9f1905b84c1e6aa1)
(k 7 10 0x13255c4d111326199ea11124c8cb64ab44bcff50915265961424cb2d9f1915626d7e64855a2acb2fe26324bf13d4ca6c3369218a8b3363eab12182a1223b130f655c267e0deab8399e173610d246963498ab2e5695))))
(br 102
(br 89
(br 63
(k 7 12 0x24aa13dd2c4a911495428b12550962cb2124150949686212a1a8cac212a198a3a41c50c163e23f3992cd458891c141372329f2ba88658f77b9f905a5c945891a16d3e48d133da15421ec9f0f65f89f2da0465a34c94ad2452895a932583852ca626d1)
(k 7 10 0x459146913a345227b12242951143491057f93ed12d88997c17ebf1f24a9e92ba49a2ff23683b3d168d12a92a0a256126888292347e2248e1285a4a6c1251c51b7f9b5422928395784a544492384a850a21331494d14e92509f234c98fc1412ac933c9f22c1d2335))
(k 7 11 0x1264dafc41e6a41e4e4e4b90a2a0c258aab09b292929fd422542da857e14da4c9d720854954da4c4c50a4aa4973051621ec5d5090b096294928420a84a0e731094296d42bf9aa7c1268d8289b14a4fc1c5287f498a53dc4d7ed1))
(br 104
(k 7 12 0x24a22c9f8991926244a9c44a950a50b0c44cfe27d2b8c90d4dafc2968d49892a4e1a0a54f94b46a4e32b924a9a91f26a3fc960e4b4909292665a2e64b438989b4d61a52c3f9161fe96931864f87b494fe8524aa103fa94cf3d9864dd4b4f842a34496969f2c8725c96e32b3)
(k 7 11 0x4d93f2b4842153ec326a3f9364fafc4855a1fc65cac3f937219288999605b659fca590ace321252557e65a6c5f8b365c661ab10659fd5a01967b98c855a7f4aa1ac9157498934a92b05b1b6621b4cb4ae4a8d08d22cda2349327cb7195989f2cc8b11627cb322d262cc51e2a8b65c661ab9)))))
(br 69
(br 159
(br 90
(br 101
(k 6 8 0x16e4a89927ac35087f2dd5a26603211923891a41d6e2dd5a23ab74cc34324fe2265f15a7f618509fd0e10e4acad9eb3)
(br 80
(k 6 9 0x3d9296a9fc21d520e32b3fb3c7e9521a4651b4fe44488bec95c144d47f9ec059e414838acc163f3515244c66d2482ae657111091a4ba20e694392b66ca58a9f292526969b9058382fd1e26c3)
(br 143
(k 6 8 0x572db244051a2145b7e952cf0a541832a5441a259eb715a20a7120d8a20c3895a5b5ca7c4495a0be712258a1d4715c866b150a314958959e871438fd3148d2fae49aab)
(k 7 10 0x899074ad66b93144ad9e1c4a96191313ccf5bc340ad54b0c4ab3e1a2da8941e0213f3d43495256c510961835b0d5264ab423d6e618a3a0a4f5590d67a26928504c952cf3893d4489933d2a1030922489aa55a0d29f13e91156892264489567aa58a28e4acae17d1a4748d2daac86952c322693a5699a7c2a49595b3d7311))))
(br 102
(br 89
(k 7 11 0x51433e87211266790541e6a91049bfc32dfea297c2bb3cda126649c45d11149ce4cb48a3412aff3689d2964232d1119649bfc82a22cf48adc468d2498b765884a4ccb4a8895283d8d284d946aa24349aacb509fc284b22843d942930718faac6785f1c5268d5c992284a4a9512fd)
(k 7 11 0x32c3691f7e8474988d0cafd3154220f353f5969f07724d2a2342354249a4450a228f9b415d42888959b63e49bf572164792e53309f3d89f959b445d1f3c972fd62aac489fe3283c8d2c52554a1a43fa360e1a51240432cd24c9929527a2960289908b90834286549996894f9053fc8fc1c8f926ab080a269344a7c4488334a95a2b7))
(br 84
(br 103
(k 6 9 0x12b2b21246cd1928b380d2c95a961fc913f52a32461a8643371a217386a56b9979014352b4de422e52516701a596c86a220b70d4544ac4572fb)
(br 89
(k 6 10 0xceab0909dc69a3835642771a4ae1fa90adcd60fd1c556d10ad254aec98f93c3f52a0b61fa489decb254b626324d10ba8093b2ae26959de42ff087144695289564821c6968c4daa7f)
(k 7 12 0x9511e255134494a49501223131090d72d1231189a2444cb6a54fb1413c871227ea54ce4782b31f2b3112dab53eb91254352a5048d5690706b7ed2c23522295fb130b6489fa3f54a5690d838913f512955c8951217fa1a1a626a5125a59254aa270768adc1d52b5c8b9434a5c9452e92428b650c4d5a3143bae486b454a2e50944490c34a4a5a16d3e444ff1344841cbcbdc4e0ec3)))
(br 92
(k 7 12 0xcb1969113e5b196498c324c9f8989f829c443596142c314b5461acb43915434619964fc96262724fa1a9182a3444d9622693226cb48884a1a89b2e6e23f052dadc52c5b284fb4ec16e4fcd4ca2dc7ccb4385b9264f91f52c74ac93f150775993e65c94d1898b2a4ca113f1f82867996930d22dadd2afd)
(k 7 9 0x7ec4c7ec8596b3112508cb56b0c429423fc4491f4cbf47e86abf5331359b4410d909fc43bf5961a29097c4495a47da2fd55843596652e6435960da679a4ee950a2ad23e86a0221a698990165a256ec9)))))
(br 147
(br 103
(k 7 10 0x1962859ab90b94063e404cd41542b505b136958094b16a9583aa41054453ecd5c8955485cb344f54247d115cc1432e0a88a556b2b080b356e4f48f8a765c6451d3d42861cf54227a9965c056b2103a9aa62c646290a1e4c916e5e4752a90c045ca964ac1d52d1)
(br 131
(k 6 8 0x50ad45b96a5cb342dd2aa90a96288faad7232c8faad6a618c520a54ae42a572b5172cd4fcac5491f5c8c523ecd5582251fa0a54478fe8f91f4fb356e4bc89a7586d1)
(br 138
(k 6 9 0x14954b0c4a89554898c849da928faa55ac92a2aca9a4a9319aa2e3ec8fcd4559864fcad52b909595aaa2b457d1f27d5b1319295a4865c8632b5)
(br 152
(k 6 9 0x12130c8b8cb47e42c922e9aa0a4aae4d112b0f2d1628d147ccb07ecad424987ecad969f5c8689967f20268a828f2a6415a31f18a5c90120c9332d1268a7d6ecd)
(k 7 15 0x1258992ab9202a496ecd089284ad61852512b766c845249544d213360282b4413a549dc695b86ac4d56618c9152c314e4e952b73f9411a429cad89a0a34b24484d1a0aac66b5490b0d1e32c53b249330e5e32cd13141d62265ae465972cd4f8ab0a15a8c33255b210a15a8935ca7cf609f89b145262688ae42269292b3461913335054453f2b19b2119a82b454b4d)))))
(br 141
(br 143
(k 7 11 0x10144c80a5f192a6aaab2fd10d5bb240b7059a84fcd5fa0de2dc356eb915a51d414ac5b9fb355c8b93154a2544954168c4c64c856616c4d5fa254de2dd64255932167aa44653526a7eb25662565866ab98a91910d2e4a2808710e319172fd314b7ac8dc3799d9eb505cbf5562a64fbf56e15368add4a2dd9e484649ff35135488d1224c914a6990adc1bc5c992aba9bf566cd)
(br 103
(k 7 12 0x4d4669532d24a2e4b58ccec8085ac8632119accee1a3f468c042ccb590a5a50c652ba5868addf747020b3550ae4b61725aa85f72f054cd45996b217e9210e23592ab5868345fab30b2ac3217eaa65a12ab548413254a1c6b2556b0d888cd2a4b9152c534482cd4549672120a88a42425059aad54337)
(k 7 12 0x26e1ab511541adc54a6eb30a9618d15b8c959cb462c44a114a10a50ad58621469242a55b85bb362e2caab066a94d2b713590b0e8e8f15214ad15b93562868d354205c96e1aa588850ae4c520298b362e9f18a5a80f652dbd8aa14f82d4a55c98aa153880c8486cec54cb5872f16a9a8b366851d67355c892aa4405522a4b6c90b32256ecd968909a2b71aa356425bc7f5048d106d568ace76ff)))
(br 102
(k 6 8 0x8b94a4ae0ec514a222a167862a022ae931783ad413f179888faac9f8389f67ae4254ff14b0190852c048fa13311494aa025cc1e2e47c4f9fe8fc1da2b7)
(br 90
(k 7 11 0x29483a7c8394b2f21a4ab3c8a8878ca2e90883a2a9f25ec320e41e2a4ae12cfa4a84839199082559f07192215872f86cec52a2a8392120e9567c445692a2ad728394a27d9f1f11f4bc52d0e4aa5f0712acf8688fc54868fd8cb3e42cb)
(br 84
(k 7 12 0x4352f4843592a1fed16191725f0d4458a46497c351f44572a524a13638c34a4a564da549da928fab59206b2b63e870ff47d6e9523f2f5cc543fe9647d2a09f2f6194b4bc55a558a4bc9f14b2d9e45ba55730704d1c4448e2fb688a11fe83a1ad16187e8a5c960e84a2286a1c3f632869e58a0e2c30e2889fa795c911434b920e7dadd2acf)
(k 6 11 0x47c68b0c07ec86768f92b156490d22b2165ab432d019090d45c47e1b1533d2ab719613e65bf48fa1ab7438cf0ad86add2ab9)))))))
(br 141
(br 63
(br 90
(k 7 11 0x88b0c5b93646480a264dcec4fe6e89c4586a90894556e4da54254f6295368f8ad25484833eb289c34d254b162206913d9fc24f6c51354392acf50a7c89909325192f9598f8ad435192324ab3e22136449530d4051921a8090d4ab3c2a61a80b26762136d4149527b010e29b93d80c6542b3)
(br 84
(k 7 10 0x2c53ec508912a96a95a2b701e66ecf6289193b4dd4ac558a6c7d906314d522658a147d88589cfd1225686d2c86ac486a7f138a868c844498a4b53b68c4c18c5b44ac54a12b5658a8709b68c859ec312d41889a6f0d405252d83fe6b19495aa404ad086d663e42a55923544edfe86a945b8919293b4b51f528a56ac4da2b3)
(k 5 8 0x2dc4f8226268568b0c84a3212acf6a8c327c7e8ac8e632d52944489dbfc9f8cc4da2b3)))
(br 57
(br 84
(k 7 12 0x18a5caac58a6c58868bfd564d8c54f8c524243b0c508c588889ab2c52e63eab077869425c9a2b79f9b4257194950d6199245d2b4fc95c4455c7d731508f9fec52e55614f2f4fcff6189ba3f2144cb15ba24908f22427953896a233708538912314eefb43936cf)
(k 7 12 0x26cd196b240a7aba14a168b0c4d4fd4f942b92dc47d562854e4451f28488a3eab26d2a12384a3280b1480b3c56529629053f5015c8b98a99f1f11948a125c8629733f4544661acfaca2f111359185ccac8ccd62a49cfd2dcc547e7ea14fad45a9722c4b96291f27c1b53eb14d8988fd3167e950b97e9364d53f62a7c47c55e52a162b45561b4968ab8fb456ecd))
(br 84
(k 7 12 0x324b109aa7f15294898f889345feb703c9628933d4e12f50cac97a243e98a5c94244cfc112fb9fa56cf43b0c2c4999378fa958a11253cbc58bfd869b095d04ac96333a78a14b5fe31436a84629134ad73119f92144c86d645cc549fa963eab0fd4a9119f886a5468c4c345926ac84b18f94b2548fc859eb3)
(br 90
(k 6 9 0x88a9c316228faac1432b678889534fe3e895b92b0b99fc449fa571f558ff22b1f4da547ea322562867afd9f843c659e0715ca1b352529a866a24a10a13dae67afd26a908b99ec663eb3)
(k 7 10 0x26d925c89b5ba5433daa19ea123226a7b7e96f1f5cacc4b47ea858623f1926c67a3efd59b4426c4db456e12b7f8c528462c467e26d2b8fa544c4a58fb45562dc67a3f350892756e9ac845893f2225060b1f33d6e47e6a91142254a52867e192573563e67bf566cd)))))
(br 147
(br 63
(br 84
(k 6 9 0x324b127c838a50f235c1cfb68adc5296241c83bed6e4849567a4c67a42315629b2124ac3c93b21528892b62a2b5094441ae962dc4cfb9f86b1013ca6d9ec3)
(k 7 10 0x32c65add2ac9084b2c456568bb252a0b60da3dc9642cb4fac444d86d111320c4267e284a691e0e4fe42cb2924fe43014f8cb107225969f20e3ed4a4f926d15bb3422a67cac84992a727e65adc58a6d2a0ad254f70913b1f121525360f6c52565711044e9641553566567b84a853eb5))
(br 84
(k 7 13 0xfb2ac618256924f559f67704f55b4417311558c52e53f2b0ad7d8b14d86f55889b153f231361aa6f559862ad6e8912513e53cac53bed862544ac9549a92ad6489f24c61cac27d26fb2568992aab5cc54629725b98625ec94d8b109547e566f0c5899629f55c1c359264bd36cf)
(k 6 10 0x13f58817e7eab25e67a6d920cf7ea4d72951623ec7dcd52b10712a9ac56575747d729f18619e935cb441ed1526c64a9c8f85f9faac65b3d2a4ad4933c2e53b1f15995a2f1118a2b87b53a853eb5)))
(br 84
(k 7 11 0x1fea54544b4d707a591541df6b72762644eea688a94d6bf0fb5b868beca5b159e93084c1ccf62a4220e494f241e5a84b156245458c1c44656a9a2ea51119690940b3d7e9b12d22a84d24314b19b89b5fc4656c3)
(k 7 11 0x34461996ad12165852e1acb4aadc8692a6a867a2e9b30c93126a168afc8c907193154a8ff46501908bf26e2e07749afcc32c21dc9f91a0e425198ab2e1ab111141c8ec26567d8d14d91706980a0ed1529010cb5090792a02256a4c450962a7d6220c6b3eccb1969f20e475f6d15bb342fc58a6c86a1233cb79fb2d2a2852b142fb26d3eb5))))))))))
(br 125
(br 99
(br 97
(br 136
(k 7 12 0x893dc4fdee13e4de9e87a7f3d44aa48c843d3f48def193891921e9fa1c8cbdd12b511a54820d254794e658c9430a94294b1944ac48784867692a3c9ba7c9ba4a3e54f0fb187ccf45190ea91f27911ab1a893749458a9e7e2db2948c91a9d252523c9454488945553377bab44fd6a25715568911e447a94456768d588790f22a51247a954627c3f93e1531548d0ead28deeb9)
(br 150
(k 6 10 0x2243cc6421e3228e53c6512a9042bde0e41daa3dca1a4e8ca8d4ad11199287d2260eb1119519fa08923d4b4d4ec752c44fbde0eb9)
(br 66
(k 7 11 0x1533f24b2124af9568ad28cf768c54929ef0714a54907589074fc7f3dce24fd471fc9fbde4a0f917ebe9fac54f190a58c8fd14707295a222a83aa592434893dd6a11f2541c83a2563491192256a5293f07f8cb55075489f9074967a6b0f64862a9f9257ca1c479e55a2c70726e4fe4aad5885f0bf0743d4621a8aa4aad28c26e2a92c1def3b)
(k 7 10 0x5abf4549467b93f2d44fcf2a58cb545496a5189faa5ee0aa8f58c1c2d5fa2c4f783868a3283aa4a56a89fa1a839c49fc955a1e54f5188cae423d62294c92c447ae5470716a10e47a8d72fd1364654a23220e2ad154b54d33b))))
(br 145
(br 101
(br 88
(k 7 11 0x23c4a91e9989f93818d1f19b195446893a7c3d92a8f2a880a64953f98a7fcb486a322735f3fe4a293196a94f3fd8a7905528849cf6554c956af05f43956318fe27c96a1cab6281fd2b4929ab98a83e9fc4058b5d18a5b53b3fd1c3fab61a14e8509f0b29980954ad176b915f9aa9a2ac29a1c5d98e7a2eeea9114729aa73d95643b36333f)
(k 7 10 0x1ed2244c84468e29527e4fcaf908552bc7f4aa641547f4f893a7d46b912a4487d3c8950aa9695f2117257a8d3ec508cbe55a27ead2ad2a27cff51b544a8a75a85cc4457c1c5785dd0d6a1c5ab194c862c4462931314e30714e2d4d538c6556cd))
(br 87
(k 6 9 0x20e9f1077ba6c909622659a44441c1dee7b02548707ad84ac44548b1324fa4a98b077baac334c92b4c5ad9275388d0fa5c9a252c644fa228cb15eea3)
(br 136
(k 7 12 0x1628f15a4d85a87958aed1e8707ba95aa58858a3d72628b114ef7569bc334e2355123dd5a628a93152aab14666962152b19988cb34b15d84495a19aa562835666c54aaac5c951568ad2c51ebb37843a6c1c4ad3790ebb3fd3c2e4a917221e32b147812ab14787c9628f56a1d762c4cd254c555cfc14ea9354aa2e4838f6c596855b54f218b2d1aa54a5b33518c52e52d0a3af98ad50b9314adb2aa5ee9f)
(br 150
(k 6 10 0x1621c572ff17213ec53362f250d18a853d46c529292b362ed51ee17695344c533462ac45196228c5b4fae69e314b92c428d8a28d722659a58aedff07)
(k 7 11 0x9b0f74db54a79337fa8c3fcf74d83fe0f333dd563fd4612a7b9630709564915294c558a8c4a8ab588ff519eed5a49dc27d523550745c4bced6224a838fea92b47fa9c2a53ef74d8d541c4ce0e255ab4f0589e60e9f112569251f3079994eff4fc1c49f83bdd5616254a7c99bfc2c4a94fbdd4685)))))
(br 127
(br 101
(k 5 7 0xad16341aac2b4b9315f2a30b151c54518ab27e7f07)
(br 150
(k 7 11 0xa1c648b94d0b17cced150c5529f31792a8c4654a4655624aa327c428e2ab628bb20c22c97318ae4c93ea35c88315262a8d63071122631722f074a82c506535471762831946a526441d06b113650d0651aa632d5)
(k 7 11 0x33455aa4b13546494a628d554892b1562a302a53655c1cad24a99916d53185495658c1c25c998c9154652554962d541890a2a2c4d50719ca9633750b18a8b18cd445897246458c560e18a58953196a9a5473b03e64aa4aae6612583cccb192149492c1e66ab16a56a2cc624a83aac589156ad24e6058c6676d515258c1d063246495b3b0c5a6a624751927699c95f226725839e54685)))
(br 139
(br 81
(br 87
(k 6 9 0x60c52d3c8d0913068935b14334ad4688924490ac4488f244a958a344b92b4b10897ea949c96253d3ec51c9ec649a24683c9622435b449ad8aab)
(k 7 9 0x14a10eb97e9196ac3c3c9aabf18a64a761ec5898a5729c559196a856c3cbf2bcecf285129a39290a58797f25a1862c1c58d345cc565623cbf0c5464ae354f935c3e77110b121d1e344b1095a7b143cae53e12ad5132528a56ab442253e1aa893d87b52b14294e2b95f82c4c68f0b92b81ecd34f35a7c1fad111252b14b912a1a58ad53dafec72d))
(br 65
(k 6 9 0x2a4b1172628a96a8d541d62162d5a9cb42556a27d52558d541d62851726284fb16422433f1e410b19316c72d58c444a94327cc990827ec53dc4435c1d62af)
(br 161
(k 7 12 0xbf51ca75582957eab298669495faac5295a8b31a14b18b12948708a9f252a1ce241cf927e484f2a55698d762b45699ad510e484cd31a951622c5698b5914592b3415b3f53c85571106899a52962533d89522556af)
(k 7 14 0x1ed071625fb545d8f617f2583c4415b253d8cd20ebf4d8bf45a143555612ad5538cd2e4b114e5489558b565a2ac468997e8b1539ed5e2543dae5210f62ed1a54ac40f6a78c92a1f231a647b5cb3622162d514e2c44ab565a8505387ca152555b34e24492a565215689f2c573111fa4a531838a73dabea673))))
(br 85
(br 101
(k 6 11 0xd67bd4c51cec0d53ca7c62abd46a18ad09fa3a7719b1c9c3553e3344890ab12d48909f2aab6322c4cd0f29f468f72d41f2918cb34e22424ad3d3f25a2aa7d8b33)
(br 87
(k 6 8 0x49d3b119095218d72583d4c23a2bc3dfa8884383d0c1154a95c589a22258a6b9387d12acd324d116241c839acf217c6b44b1676a3)
(br 136
(br 153
(k 7 11 0x4296a10f496aa2427ea96a8afaa642950f98c89b4aab40da52b550e4a8f94288d20e7ca156220e7ca15021074512aa544b143dd1a41d3e2fcf714a92a55aa4944894a469aa7cc659a1524ee92ac99b3f054db6a70724266be58a71)
(k 7 12 0x1c58b4f17e2b547152873f1122258a2b440912c5a69431ef3b039916c55f89fc959a7bd4ce3070c5254895185715a3892abb0e225642a7a192b494a494e2b64a2f125568a299a52a048962d345498b2118a94a563549fb364a71a98c511262d244aa323e58a831125692a1f32162a8e770f))
(br 66
(k 7 12 0xa3a1a17f478a9cc43496c568e7ba8c518a485fc961b6317f4310d5fa8e8f2715a3e4bf54c8ca2b4792843935809062fccd38c65ab330d549666418d54351551ceca1899c96a64cc8307b15d46bf9dc1ca18f75191924a95bf6a63150d5248ca427120e8303f18c6a9ac5695cf2354ad242c57ba8e770f)
(k 6 9 0x669c48c87b9c61f53147a1895c3ea6fd27e17f438a95383b548788ca2abfa3a8ca188aafd46466a72d08ca2a9f8669c61f0799854925868898cafc2b5161f2d50821acfac518aa53c8c57bc3d473b)))))
(br 79
(k 7 10 0x22a8ca0c938638ca2aa310699892a9b19455472d0f9b19461168f0a69f2c52e4c6a399c44445195890d4554622ab92c666cb07b8c858c65960f7a694a9f94c0c6c53de6e7b063628b92c666cb8885c9626ab2c65c6494a564a4990fccb99c460f53)
(k 6 10 0x11543c16b1122292ab4989f28a838d3c9588b553665ccc21e9fa644fe32d55a9621a28f54a0c968f27b886a226a94a8accc8abde9e1f26a95d52623331722b4b9528ad8abde1ea3)))))))
(br 104
(br 87
(br 91
(br 137
(k 7 10 0x24e9a9ba7c44a3aa182ad1649c9e9b5f25222c4a696932ee6f53116242a51171587cec52a627e896a534b49e9b1711643d0655cf632446d0aa32b8a528c4490ac91325290b4d3582b69a8555d263e5772f)
(br 81
(k 7 10 0x991061ed224351b45c8ba0d12c522e9084ca7317989177c91b3f62a2768b9141a6765b83a541ed2220c9dd8441d34d21fd322d7270a24ccbc3bcec3f8652acd71744a9446e9a0a249c9ebe534999790d4652122b3121eab9ae7605d3da862e85)
(br 73
(k 6 8 0x8cd2c4861a15b212562b370f243420d2319a5919abcbc2b46b459290be754fc9c12289454f9938cd2541d5724adcc254328eb45b89ac3dab69717)
(k 7 12 0x8933c33e1e48856c56425d0ba22d125698a7908952b3487ade4a99a4648ea430f9785d8b9173f97628491048c3d8a429e48ba2a879172baacc3e429567887b3c1accf45cec488c518a52d9452a7e423e52b17b1890c65070791ae964b448ce4fd4a832a142459ec50fd4e59e98a5435a96431712fa6a2e4c54d2965b1b19e46d1d2286b2b6a508512a5da1a72cf90c3ea683))))
(br 126
(br 103
(k 6 8 0x39c6c3d862c6435c5d264651d13b0f41cbc8a87324c833a91b4288522449a458b212828ea2e46d2147517a991d54c8bd8c854191545d2695)
(k 7 10 0x5190110aa38b9ec4553628c9fc4cf6c9107455162ae3dc4e7e55c90a2c8c8753145498a8589cfe5e25f3f12289089629ec50e43158ba4c89a361466b0ea939790712649d4f51a2424289cfd8a7b8ba7c8ea7e22b359391343c8dc1ea60d68324d1306b1762a62a8e7612289172274cd2a8ea629ec5f92a90c562eab))
(br 81
(k 7 13 0x41d234bcab27c14a83995151929f052afcad2e4a1a58b9a78a5194a1a19ee2e7f26c22cc9978898b845cbc4492a4bd4b3595b17498195232f2369a94b97ca44a90a1ed222933946d13174f87ca729522652939a2a2556c5)
(br 86
(k 6 10 0x48c629ec41ea69192f89a7c12a8a9933b45cfe4d94525c45e3b1512b07548528f65149197c4d8a93)
(k 7 11 0x44cbb202246469b10125536245529309099b23558137233db24a6a7c64c5c287014d83d93ec539b3d0a1eecf12a4f87f8b87f2145ccd4a9a559e7344c558f60955daa44aa6e4248c8d331b1560fe7b5c917062d4dee4ab3ce62ee4627cab33d062448512a42aa41166f33e760b99fafc958b9fca590a4ab152707)))))
(br 80
(br 93
(k 7 13 0x8a92acf30c153354ac1c2fc7f8b83ecd48d2a4c59794d18c97b158616117553150632360f351f2c555a8c8c8818b88ac655621ea344c628eb2f61bf4498de4b861c566e25c62be626ad26a44c3f64289867c766f573a8490da8d1fcfd4aa64979153c92f33e5a2346d2544c9e6ca1e4a31fa4ca569e44d171e46290733e6b1b0774acb4349f23cc54bab7)
(br 91
(k 7 12 0x10720e8320e4499f0f22a4495661c6c93a9e0ba428856ac9e2a28ebf899494560e085a4c6431485a69f313978474f2a89de1e53d0f099354c5a6cbe3613146e5e1dc7b5f91b8790c5fa4c7e9aa1a69a3e61e1051d1a6968d9fe2ea3)
(br 95
(k 7 10 0x25c3d82eb152610a62c4d86a325a316522a62a22aa3214335155190a4da48549464cca531153154ac1c19e933f8938fe4dc54629870f07f25f33a4c652e22a8ca5e931136290f44cc6c311543e6a4658aab0635590f2967f3dc5d46d515223aab27c4652ed526a25e3ac3b886689aa62d551aac2628e9d52ec31c84ba4c1d52ec3348a387b979354852d8ba8c4989f89a5d32fd)
(k 7 10 0x83a7cfd0751753e24d9ed51134bab422d1b43daa3f59aab10e0be56cbd261f30f55a8c5692e19f1b20e8a887292754bbf483ab48d89ba1e1e23a7521ecf21e874b887ca448c55eed55486321f4904327a1f130add5d2b9797d46c3))))
(br 73
(br 93
(br 171
(k 7 13 0x12d3dc678f995a462dd353165f0d13a13b353284cd65313a98a03cb3d3f5495b5927e91db5316ac644e8ad15a4c9fa9d3289d2dc5465e4eab4fd3a8cf15a5bbfd2a4c40be9997c8c12a795493acf6ac744c8fd2dcad3a92f2dcfd4a8b73f47cab58a2325bcc4989199f9b498be5ab131867f9fa0f2955b89fb0c288515cc74f95689b1c47cab4b68919dc9a56aa5ab15)
(br 150
(k 6 10 0x27445d72172fd4e86322e25e5efd2dd32650999791345d6e7ea0e9516e2560ec54548c93f4bd2389a2ad5)
(k 7 11 0x12a62cbc4e8a93a92a28c9527461aa62b071174552a2330745552b722a4560e978818bbf45b44ebfe324bc54bfd3f898790d2a98ab542429d679219f87ba7f2327e97c4e8246441c8b8f3394aadc4aab48cb55fe0f3173dc5b8da992b423251264e24691d7ea74ca20e951fa6aa740a945ccdfe9fab62b65)))
(br 81
(br 151
(k 7 11 0x294d52328522632d445ca7494a825b84ca5d7e295355ccb445e5a22c9d2328bd4489a322462f2d42c9c8e9494043e5353287152ae63219c5298a8b1729d868194be4aadc4ea5a3cae4bf8bd2c9a9012a31d17e5c9525b98b2d8983cb149d86828a94b71523c8bec51324eafc9aae6335710d4658643572f7)
(k 7 11 0x8a90b3b0be3dcc35284aadcf78a92716e6288ad05733b83d7c52a2a7c8b92b69717095558f704a93b35afcad720712e65727618b98ba3c2922e52396d342de5b2993891b0dee1127c94b393f43ca5b4b8ba7c448f249c2964f2961844a2a7927430e4f073debe435152ae2de4f071274d61a19285193353562af79d84292a629e43e4e29d0e25b869629fb2d07ca75027f13e4563a7cc9e2ebf))
(br 123
(k 5 8 0x42913129b6c55aaa912e6aafc274a914b0d15752c649dc560eb908aaa586ad)
(k 7 11 0xb91aa83afc91a2e4f986a917e2b4277157e9136aaa5862547e9aa790f3071f2cd5b90720ea90cf11567a760eb92b47c886b3c968f30754ade667f0cf5b88aaddfe33cbf2e454adcad978354e24aadcb9172bf83883aac839157eae4a92b67e41c5fcec5fcbcb793a2c10ed5548871134ed2f54bf41e632d52b58a2b5130ad0f2fd3294b2f33572274fd26499a4e4ce0e27e1c667196aa957e97))))
(br 66
(br 91
(br 81
(k 7 10 0x90a1f41117150fe8724f4d0c6348f61ad313cc5c2fe8e4665e2fd0f0f94c4c72f3c92f03dc065f4d8dd5c51c43a432f4c827e4f6b237472361ae2646cf6295872fa687b2c7471aa6b0f67f8bcb44566a8692f0d2d58b92123283a2b6717e354ff17969154c483a627720e8ad9c455ab173c8bf0d252c3d173b)
(k 6 10 0x4ee2a839fc237153fb0c9d89698c8ca2a86cee0e1ad4a22ad54483562b332b31b67a2c4c92f2fcff1fea54591b43d36cd))
(br 97
(k 7 12 0x893e45363210734c9ca39ab195fa5c0ff134387f9dab44d98a3f8c51fc7e51d2f31863af90e063316b689d365a18b4d29aa5a48c92272d08f569e421f4995a74242a531889324eef79da8ca48f71aa7f08a98deea3af90f11991a2a4d52d83bdd0e27e7f1aa83bdc0be3f358777b8fea39d88ac1c979370f09b96c6d9ea9)
(k 6 9 0x146d51aacf19e9f01ec9f8aa6c4ed1798a8d92ad1aa19efd12f2a7074f88ac1d9e8b548a514ad521e4d519316ae3562e7b18a4c8fd41cc62645466663978578ba7d46bf)))
(br 150
(br 45
(k 7 11 0x33c51a7c4f99ed514a22ea529a224958ba7d46bf14613551c8d3e3f59eb90b1a7f17438fd099a1d52d567aec4e94a5484d5729d18aa97e897a1c4f8bf4ba942ee5e21e7e4dd9ea96a80c6b9329aa52cbc25e6344afca7a5e939357ba7d46c308b5293b33c3fa0cc3548950cf6a9074aaa57624e8ba7c45d2abf11a4a91746c572766b52cbd46b7)
(br 52
(br 81
(k 7 11 0x992342429914a6ac5d7e7b1aa5c98a8722a5354a4a8b94d47ea54a55f90745d4d62a7c27893a0f3b265175f93e1ed6b2268aa0e296433b0d6b0c5f2645552b722a21d155c91a6a9075358a296712c238a433b113628433dc7f8cd354ac3)
(k 7 9 0x17ec311b1870712afd4bae429516b70fd6789f629075f88a94a4cd9e8b5b887244fd2dc438fe26d9ed561aa425443b5421daac30993f52a23c5f134956ab3d520d53f59e9504f55d2a9912a8a89567aa56ebb))
(br 91
(k 6 10 0xa91867f03f9234393a26122254a554cbe668b2b68999a20e91628adc744cb353126c1165e1e53e914a89f09932cbc22a8b985124cafd4aa30a3489172accf22ef94a8954544ab3d52bb)
(k 7 11 0x43b546a8fd236d55499aab10e558892a53ea3099a2d5629450d19529174c9ec1ee5e8ba7c4ce6aab51afc464f92fd4a143388c5449f21c4918ca95460e2a50c538c1c8dbf48da2644cf73890ed554b0c45d0e3541349521daaa96786aaa5860a344daa9d1f2951fa4fccf6aaa556bb))))
(br 59
(br 164
(br 91
(k 6 9 0x1fc8ca268b087a2a9b4aaec334f910f94c1c8bcc434a861a5fb154a887a2d4aa31aa12a52a8c97aeeea46425576cf12b15a888cc1ccf1aaa505d349276ac5516a9)
(k 7 11 0x2a4c3038b3d3a30d52bb19a0cebf4e86793555afc67b14c354897916a916d4c59e9d5dbf4528bf4e8c51eec354848d023ca745150794852d9e9fc65139793f11e46d1646a95db544f97612a529ec52e2e9f5f89513abf314548bb3248b4a8fd1c53b355587e98a455aaa929586a3))
(k 7 11 0x355eec31aa5f9071157bb5586a913f43c87b550745aac4a9563dd86ad0a930cfe0a589c3c8c8cf19efd25f0754ccd16b710e6292f1aaa96183262a955b8c32fc4aadc629862628aa556e4316e9b3c887a1c938ad87aac5293349d7e49e5e1ae1eb7458872ac9aafd3a314bf12186a2a89b0deea3))
(k 7 9 0x3ddaac34ba94242a545adc5f9361fc868d58a94a12b3367a2d6e25c4bc1cb7136418fe4bb5586a91722a5862556e4545ba54a69fac50a98ca2ad53c85f899a4f073f86b87add162e4bf22ab3b0deea3)))))))
(br 84
(br 106
(br 98
(br 136
(k 7 10 0x43c9f21e6f16d87c1d2312a29d6d256364f61ecf051a94cf87a371712f5d89eaaccf27c2567b5113e67a5e8b9992b4bc2acf61ef909330d2e1168da7c4490aab8981f99e932ad2a19ec30e2ab7b8cf4ec832ec16c38a5d9e932c23494129e8a1a6b2495294f522c31124cce23686d514b21b50aab4389da4cacaad633f)
(br 150
(k 6 13 0x95b3c7f83fb0cab2c47fa8e999763f94e879f8566668767c644393e61957131623892a0bb7f8f767c96562ec932acc39fc1c3f8a533d13458ab41ca9a26a548d762944fc8d4717)
(k 7 12 0x3392f45c3c2ee8a5189e8c99786db2cfc2b67f1327f0749889a2f455093f147171fe9f8fe33d1630def079dc948b8cf30e1e45c9f2ac4d956cf8da2622c91aec52a8d13a493f44c24d9e618b233e969ac3e772913f498f9b28859e91321c499b47920e105f285ac87fa6ca3146c320e4edf229e7e9320e2eca3a8ca77ca1c29d0e45b3cd24ad3f13f92aab3b10eb18779fd254b19)))
(br 80
(k 7 13 0xf709aa1a1c87a36236cf558f943d262368bc5425e932ebe546b7126979074d44394f3f10ecf8d8f90732f8cf3f1f221d12a7126494319f24967e5b43b3e1e33c3a93d7ea1e679e424a9eb3e1e20e8dd1c45519a4a7a928e2cf9fa1d2e22491cac87be5461230743c445155a92910734c961e22688cf44b99f2548cfdeec3)
(br 86
(k 6 8 0x28c89adc7b8fec312583a2a30cc99f88aa449791943d0e1be26557ca4c7ca2e09197be50e3e526226bb21e24c48a2e66f95b91b43c4ae1ef913e4988c964448e36143cfd8711)
(br 74
(k 7 11 0x23aab919f224aab83b24546223fc9b41e5a4444fe5a2ac87a1d3f88c1c88a5af911b9685988b3e7a156772466794b1724667895cfd4b1108ba1c933fc7ea66cf3491748d4b07a4aec4485d98c4f61e93678226233d7c84b4c641927251165dd260eb7)
(br 68
(k 6 8 0x52adc8da7e4fe1e46c9f9fd0fa590f25aaacfe2651b0c4751b22248be56e21e8893f89a4487a234527695c75873d)
(k 7 11 0x22c1fd06498cf3e516b721e9590f7c8899fca79fb0c4591e41852d254b24cf21334bdf25667f1118677266a5a5e9fa4d0e266f925b3f89aec116f910f1fd3ba5c1d6e2dc9333c969454fe224ad3f205272f0559273f8c8f94fcef1324627f23499562ad9ef75d90f4fc87d2c0ff619fc4c8391343d079fbdd8725))))))
(br 98
(br 81
(br 79
(k 6 9 0x12f7bd24a39217b8a7c852b45e37112228b8f73fd2f4ad175291b4451791846eb6630e3291565ccac2dc5e0f2d)
(br 97
(k 7 11 0x2fa142fa4c9797e9714387a1c55897214ea43c91a0f2f4393c879219d8f7979358d8216432fad87ba3696cd60e43df26301e52d97c86ae4be9641d0d93891a232125f0d7b880cbc90bfe3677236339117c888d5e462fc7f8855fc9443ae60f2b)
(k 7 11 0x699dbe443df20d32d7fa948dac43dd1b34834cee0e20e97a4b3b7c87721f112232f12f43e22f952883a1448d0a45e5a9dc948787d1ee8d9b46997a2f1158a1c83a468b883907445f28b0a8a8b117cc5e1e5452d0be699784b8a234cbc919577cc94494f2a893545e5b077fa4c9a90f498a541e2242883d642f9f5621fe93284851577fc9487c45f2ab)))
(br 86
(k 7 10 0x7ca6c8988dd4d2f4b9112672f7c86383893a66f94da7c4bd7625f2157889abd1227e9f091176a72f4b82bcd72f13fb6a1e0e48442ada557ca4c488bb49886a227113e27c7f9fc4d1221a7121e8d9764fdef25838931fc49aec4992188c3df2c3)
(br 66
(br 131
(k 6 10 0x37d4c3498c8b99e4ccf731a7c2766392843c959e1ee634fa6c43c8b2bdf222caf3dd3eab0fe073a9a57514fe1e21ecf27d1657a4c21e3619e8724e1e4950d1255b50e64cd5eec3)
(br 141
(k 6 9 0x87031a6e461071744a7c07f9fc8d0ec3186227594f89f2be4627d12ab086a2ea9a6cd24fc9f9ccac8ba439ee634f89f26c4d97418d3e4dbdc909e43c8acc8453a6f0d4d4b650a1d86cf)
(k 7 9 0x9327cc315e30c9f7bc8c49836a7d563dd3b2ad873f09f13e55cfd1627aab30e1e27c90aac90a4d5ef921e579ee4fc5f8bfa198d164fcf74cc4cd4390be556117331f234c3c34cfd264acb2cfc908919fbdd86cf02acbf175129f12f87b0e7e0d290a5e61cfc5f8c397c3c4586949c5d9efd)))
(br 126
(k 7 11 0x49a5c49aec30cee4497f5b0891128b4f897a2e89a7d262227322c4355897c4494c3c556231b61cfc4985fca61e121b0a4cc313f97a2e222c3218db3c4ee824ee5245e5b070bb5292f4393f0d31714a41e2e95a7f2f498931619fd05564b412f3397c4469121a0aac445199f94b8ba4d9e25e1de9ea533d2b10e1cd265841dd9e53927774bcfd8667)
(k 6 9 0x4ed5318ca991131a7cbb12a7b92d49542254bf3de22ab12722296bdd3e25a88afc87a4a96a6af74b91b43cbb25a92a1a4b66af743b0c9992954487d0486d652a49c92a1b332a30f979254b69693)))))
(br 92
(br 136
(br 55
(k 6 11 0x4cd0f3dc7b97f1511e2dd1a27cc324d5a5507ba4d5a11267a2d6e7512622cbb359578984b91687aacbb116b74397e7ba945f9072fd1e5682bd128317e4ce0e44a2d6e95)
(br 44
(k 6 9 0x27e67c947bc547522a4acac30e2a3a8cf2dd2abf09f30c8d8a89fbde4a2ac9327cb73a8932dd2b0713e27c876190745443a5d26ad)
(br 33
(k 7 10 0x14f51a1c5792baf8952b53b9fa2e9325617e53d0f2b8e8bf28df2ab23641ca50953fbe666b716e5d92641d2a1269fa3dee0e28b21c3a91e5b957335fb3c46cf73f92b5f91b3dd9e0e2971fc931fa568ad5aa1e7ec3)
(k 7 12 0xbb25ea308745b3c2bd062947545adc4b9064fd2b27eb543b0c19f553a87128d4a2b52a932469ba5e19f2f8788b9985faaccf1262fe2afd9595f1d45694a2e8ea9330c5d9261763fad5868717e24d1ecf9f92d4fc5d9272f0f95788b294939fc4c1fccf45976bf09395a5aa38b85598651a1cad27e7b9465f89fa4ccfaa9d461ad4176873896e45d2b51a945b61))))
(br 73
(br 86
(k 6 9 0x511d54541c7c923286f93ac751915e27f410a32be825183821cfc8ba774b7c8874ed2f2509fa575f2887ca569fd5cea8b8711bc619f2752267ba367715)
(br 126
(k 5 8 0x20e33e9689c9489c54679079a86744e2a9d1158b8a32332f95a944560e4be5695)
(k 7 11 0x52c4cf71ef1921e22a67a55ef2b1357c92a5285f45496be49514b45e321c48ba966995a964aa321e8b9f245e2a12f3ab3c3ac563215e519d49544adc528a33a92d0cf3fd3ba4c550d4a849c873ac344e8eb351179694186a54ba4548c8bb21ca33de1a7522a96a1aa53883aa1c96a7e4cd3a2455e5d0e2504f243d2c5ba540cf3faae71a0a76f728e4b07)))
(br 87
(k 5 6 0x45ccf2369288d23a9aa55faab08a9f31345844a54839178a9d506b7)
(br 80
(k 6 11 0x12a9ab3c2ed57250959689517e18675439c66a22e7ba3438a7cc38a83aa7c7baac5d93a3dceac392c1c3f89555897454b561bf47c87525c3e52b3aa1d86a3236255066190725546b7)
(k 7 10 0xf943a8c2967551a7c295fa26a7529546c32325f8a31fe0e7cadc5d8a530dfa5bb3c7ea0e979079196e0eaa31355dc1cfd6185da3c41cfeb714afd10ea38b93313392aecb73f59e20e7eb3c21f0d45adc43816c8990e7e977e96ec314f295075b8958fe8761a8e7669)))))
(br 100
(br 87
(k 6 9 0x9923475026a159f0120e41d3e12392c1d5626a42c6d073f491a5f25679f414f2f7c93641d153e526ad)
(br 73
(k 6 8 0x26c51c1c3e626519d42a85ba0e713ac3428e4667c049e843d9eb79785b946f911d87b3e4a2932910b15141389330d4960e9511d27ec31462a12b0d455258385521e97a2e4bd0f9dc75f2ad)
(br 66
(k 7 13 0x3e52f46d0722a978b11a60f49256839363e448c1d460a334c1c45b3d7e28c20e7c91d679cd5651d5c28e0e67d252a09f4d8735591b43d87072aef908dcf4bf55b3cfb2514620f2b4fcf96184f5257ca6ca30fe7b946c39dab42ac9b1218ea36a3918559370f46d9f01)
(k 7 9 0x21b3367adc2e875388a30fe714ac1c2551e5156e25547250cf3ea02fd1362dd8641ccf1faab8792550c56be449666cf459072b5ee404b51453dd0ead1f25596e955189b186fd1368f10633d16b71252d4e220eb74aa8cd33b))))
(br 90
(br 136
(k 7 11 0x13f21c22e667ba7c4292a4491545adc5296248c97c3491a0e58a5454646ad4395641d6ebb1559f91b3dd3f8690f27b1b3dd3f44887252bb5088745421ce30710e51a255ac3045cbd1d21a1a1171d4484093e34ccc6311ebb5089ea445dd166921b1d4a8a122586cf)
(br 80
(k 6 9 0x3f91241d76b71073f67e14643d1e3628d3f25e9fc6c8628cad41dee20d76c320e23c47add7641d86cf)
(k 7 10 0xb712acf107294898c88d9ef214fd5ac310e4f9513dd86232a50bf4ac5445b3c52899a2d9f2f5b861a2443a5422cf7679867108b6787ba7f0d61a160e11545b3cc3186458c39f9dc4fd866792a697ed2420eb745834add462330712afd50c4a9eeab679513dcb710a28c85868519ef0d38c1c80bf421c839ddee3fab5873b)))
(br 91
(k 5 7 0x117215070111b618635195e890495f28a9dc41c1d7695)
(k 7 13 0x40483a2210e31c5c57aae4a7d10d157498383fe5a49a1c968c649c5c3baae4a10d2c923a4a1c43e9317242ab88a5412d9291522b1788a1cab3ea8c3e848cab45e222ad5e7d929074aa642768b95695888999762ecaf559f418d56959281cd131126657887a669539c1d0a0f92ac57aecfb2521421d76954cafc44817e2a5d4449d90f43957253e87ba1cab10e21cf255a8c28e7655a250ac3)))))))
(br 124
(br 87
(br 98
(br 81
(k 6 8 0x9da5e8b0c99796e0d73b48d56770930a1a59ee5e1ee7622452cf677256731704a697398b8c99792f22f390ab449626b2b64e9f)
(k 7 13 0x45ccfb1a0d232ae2267e93157498abcfd2155c4c45e8a25e91d147f9f92f48eae093a9a473f112a544e427b12633c4a5274bd17b99571fea6932c6abc8cf7071161ed9244d3e226592268920526ad24e25f53878b6c3c52c84496434509f254a51ee43638b93719f2f2d7270f23dc5d2622e15a8ba6c9c9e95b372ae87cbe26b70486233767890b3e5e4650620e7d91891a7c4fcfc32489a2cbe26cb))
(br 92
(k 7 11 0x37a4d224cab4559f415b2589a3424d7e41d11669110992b51b2f32e26519d42dcad1d5264fc999183f9f56211992a5e990fead232cb2964964eb7899252b47d1d5469f132568aba4e0e26f1141cfe196890cf399270715149ab51a25e88a2449ab43fc1d6e95)
(k 7 11 0xab125454fa529172652a931174a932bb1421fc774aadc27e325b877468fa2dd2acb1624c88ba8ccb22e67c1c839971914645add124bccb15667c1c28d360fe4dc8e931121e8b865cf48989add2acd0b732d1a12691cd4cb07f49e0e23597253e848e6b0711acb1132aa2a4f50ab74492322a8d1462fc3aa8d272714e28e4a9b09389add5ac9)))
(br 93
(br 98
(k 7 14 0x14552c5ca322e2561eb715a29448d1343cb2c654ad51363fd2ab70775292aa33c84aa8d729314a51821d4ad52b50311083bfd2a2055acb25255d45928792ac49b0d461fc55a2c529e55a1b4794bcff659134bca2c5c4be4232e528b9e56ea1)
(br 92
(br 101
(k 5 8 0xc691a1c495359fa5aff07f7f8c6194954fd0eb109f98c8b9786325e8b2333f7fa4c41d2acf)
(br 136
(k 6 8 0x52a1c911b456a2c4a96245a5a1d495a89fc12b2f4392f49836a3d0f5591543c3360f458ba34468711554a334a33a88d12675295160ab899632510e51a94db19)
(k 7 10 0x4be3299031cbe32a313218cc3518a52dc1c4d4a6c65320bf459b48997e7f2568c97e8f0c6a39288bcc52524a91cd4559162c4a331c660ea11354640eb1931cbd321fe9798d4625e9f91719246b2d0d5a0aa7f0e23fa2c96aae4bccf3fe663fd179f98e0e93)))
(br 106
(k 7 12 0x12665a6444cbf4e92f44c21c93a1afd4a1dcb6a4c3b902a50ff1fd3343c5fd5d2665a6632712661572d91828d6f2d8b88d2de263361e25a99adc5925e2465a33e669b88a5440898c4d1510319ab843913254b643d33389e497a4a1567a918882347f89cc41fcaa9910e7f96e791135ba4596ad)
(br 102
(k 6 9 0x1964c899132cb9a88894f9698ca79dd4a7108bce52617e4da4d322930f44ca4a5b175b9172472d8385bc4d076583cadc4bd6e9b16e2dc814dd262295)
(k 7 10 0x8f2dc9908f929329332c11e5b99526889970d27e4e92d52a842227f14a8a9de2624c27527572c69fc464a4fc791265565ab41dc932a93a3f8552741fcab1156849955320ff2aa1c27e49c8c91a26ff2a9fd960ee4ccfe5511197a0e8bcb43ba756e95)))))
(br 81
(br 98
(br 69
(k 6 8 0x12716e5f9114fd1c428a124c9f0ad28526bfa5c5c3d9269d9194466624d3b93cbc6494a4ed0e5b87521ca58ad216871717256ced2629438ab5570f)
(br 60
(k 7 9 0x2848cac49294f2b0b124b4b499431717e21a7b24c42aae56297254844990b398ba5457d2f5890a10aff998528fa58a4ca2a84858798cafa1a83a2e14ab12de5e435175f890a334b4cdfe0857f98c58a4cab1624990e55cee1e77)
(k 6 10 0x43d1345cd2950cd31887a5e633eac44aae4559fe668ff3690f4ed331432f31888ae42e4c24a8daa195834a84978c39da24ee1294bd39a492b888ad9dc3c9d94249d2e2e67)))
(br 92
(br 69
(k 6 11 0x2dc26b19979fe8b8630fe879d9a427e8e978b787c44a10b74d5fe938ad4d61e25e899c47f8ad8b9fc4aade969309fa3827c938cd2e5e45449c6498c4dfecb)
(k 7 10 0x1171325594a7114221cc3889967f14ab708ba4d920ff671254b697175ba5493a2e20f3522eb712524e2e1965e99c649791992a0f2796a7c49933888ff65899d7c99bfc8aa67611275f9fe97cd4ce2dd3b45cff0aacbcca52ac48aa0e3fd2f8ccd65a63))
(br 100
(k 7 10 0x13a9332c8691a71075354ee1c487b55264f50a4d596890c69d91726b3b498a3843e9285af98ca592642c5d6e4d43897e87a4c9ab2c494a8cc60e8555a54389362ca92a2e55e27312a20ff0fa18712a263abc750a23a7125e8ba2c9d0429c63b5112f45cce4593b274987f93e8d1fd96ad)
(br 102
(k 6 10 0x22614b1938a6444daa18d4a18c8b49a2445daa4c95611738d2d3549a5410798a652a41ca68c71912b170835292a7706332a147fa1e2162e9344adc12daa99632b1)
(k 7 12 0x14b2663c9fd11455190ad3f9137f82153f191424ec4e4e1426387b0c2c68ca6449823a4e329d3e8a52744ec4d121e55a45d351fc9b4a92722a87cd47f13a9b50afc4449e917a49e52a4b48cc448511398a751221e45d0f3ca267710a3fd0f4bd172e98d42b712d31863938772264b64b273f8ab7f94349d3514f2b0a13c98e1e27c6188707d968f34b7f9334f9fc8d1199798d96b1)))))
(br 75
(br 98
(br 101
(k 5 8 0x9f13eb929eab1266199e0aa9f568951e4cd4848c95a44c4d5643497c451311246c65733f)
(k 7 11 0x58c944955658a26852842aa4c2850e214f25f8bf93a660f2932861ed515661819a7199aad0a5144cd4592a94b924ac35085f9c4aba6614aa12a652ac67f252e527071564f8ab678b12e6a24bc5cb3d162e458899aacc333ec6550b967839cad33559216199c97a2e1e29cad06d5083dcbccd5cd84558a125e66ae4f6569641ad132548733556852b26695a3344997e553dac67f11))
(k 7 11 0x2671930c9a89330e3230e4e126ad0619c632a187afccd09f93b93ab5262259a222652842854a8f23249e4a83a1586b121e2763224caa528bf44c49c64899132c6325fa3e4a06327e7e93c955a30ca38fe99cb48798630e4e30e32a11274d57e58a4e0e1134f9f4ad25449915255568d02a8dab122658cce4a1fc6d43c439633352c66222accf2269f12a8a84ac566a4cc24d5b2f24a8ac4ccd8ccfd96b9))
(br 102
(k 7 12 0x8ba4d6e126cb2e48c94f888ff968ff49996b7999fc255191274ce0ec55591d1fe97c4ca498b1111265c6414a499394ac5e9262a33275b89391996adc96c1c55a7f1132d728b03fa4d7e0c588a6d625c862c446a8b904aa050ac5889cd5627441a1433897a92953cc444a84467a9531497a67193c8954ea4d6f0f)
(k 7 12 0x11749ab4ab162c3093569aabf18622e9f49ae424d720a6a3cad8ba4d7e27ca5c5d6e126ad226d5618932c449ae4b7999fc99a261b449a267f5f84993324e26b7126ad6485fa26999a4a10bf8383fafd5a5ba4d728b16e569862ac499570d2264e52616d4aa4e1ab716d47526ad6486196ea117e2b52a935c8618c3186a12261173b4d6da935fc65ab0f))))))
(br 134
(br 98
(br 87
(br 103
(k 5 7 0x13f10a234aca5597530795b9968303ca556e9319723)
(br 139
(k 6 8 0x8da2424d4aad0f2898b144d4ab70a5a7e912474549c1c919394892344d6a2fc568894f90313a29ec1e43ca2689a69454e54a53c8dcd53b4be0e51646a3)
(k 7 12 0x2952327e918ada9a4c4890aaca024fd269f26e9fa2644c9ba3689d4d6e28ca51927707b51adc899469f102244a34f94d484c95251145a4e5e28ccb0ad49d3e93919d44fc919467722cf6225070a5519dc2950751a268b5b89faae8927e569534fe0e812265287b9f8ad28cb712a5cc1cea8b49cec9392124b131024a89fc86b31ba98811dc3da2c1e4893b916a39d8a320e51a4e46ab)))
(br 81
(br 79
(k 5 8 0x22507294918a6ac68e97a2e2e52341d971b25e2bf334be22f7)
(k 7 12 0xb751d2f05bcbc9326b1744d6ca789397c8c4ed1724e95a2e97d64f229493448b724d722dc9332d9307186588b11eea5348c32ac2f92a631eea54489d87b97bdd922946927691d04439265bcbc4bd0f488a6a4b3b5254ab13c9dc5055608955afe8e20ebf052d069a5046983c3e7641c34afc1a54b0f8b89313b348349ed9249d341e527072965e8b))
(br 93
(k 4 5 0x15a4656f110815696e9316ecb)
(br 75
(k 7 11 0x1eec317238a4c22526ad0ab4ed624488130c9f2a858ced228513e2c526244b11c586678b10a76193e912c8b12463215b4513e914485888b8d9ed7311013c879fb0ccf5a83b94ec327d220aa67aacf21224aa7d72cb)
(k 7 9 0x535234fc6187f22d6e56cec4486722d6e8d861cee0e8510733c2153e224b955cfd161565f16e619fc4887b349729f13e4ab3e360f69f13eab1364fb0ccf7bc443dc8b9788730cab9f845a9c83a559ecb)))))
(br 100
(br 87
(k 7 11 0x4ca467b2ac8395a9319624d5a9f15a2b5161de4624ca38b8a31ed3e3dd9e7f0751469948cf62b48b498a34f89313ea38b8cb67a3420253a64a344820e5e919dc92a7cf645c919dc24e4a9f838404f29967a6c0999d994ada02895187b29a894562629693032a262ea3117a5c4d3e172569d456c5441a022d4a6c3e268933d16b7)
(br 101
(k 7 10 0x27c5ca3427d725895a7f08aa0e67cccfe12f67ccc8ac4d16b71560c65ba3ccf8d8c3236b73f84ce6a872acc3156cf7b88711e97adc2a7358da66cf45ad491a0e48cab30c61cbc58a7e4e24683d7c2764e83a7c8390738cbe6aa3)
(br 73
(k 7 10 0x4fae44d9253fa3c5ca644a86f2fc9f1ec4aa6c7f93ab483a9a1de660fe7787893d5487c4d16b70ada596227295274ad172568ad3891b4b0ad4eac64e22c4abdc4a97246a766a20e9524e4554d87a5e8b1724aa756ea3)
(k 7 9 0x30c4dad41125f99e89a7516b70f6438bf618792743f91587a2d6ea315a1169540449d0f45c4d6e2b419c71a488324ec37bc1c44e1e20d4944d16b75a825eb74488b3dce2b516a5594745c98cbd6e95156618b52756221c7b30d363dc83c3e6a22c7921e9d5bced4677))))
(br 92
(br 69
(br 101
(k 6 8 0x25f3510e8aa34439ee266cf979467510e4bcf767ad49f87b978a34f96e28c954991b12b3367c1c499470979ee4f1328d3e2bd6ead)
(k 7 11 0x20eb5087255132fe66b728c9793b4e493a332f569174ec8ca6b2f5188917e2b69b1533d6e2dca32a6ab0fe52d4699d9451cee0e9311e22e97c4c41cea935694617f174ed2f0ea5ac6444e2e9daa67f2268d4c87911549a548394b4bd3b3aa8ca681d4df4d56c4d6eaf09327e0e678ad15e37c1d1a4fc99946a5099b3c86b58c84494a67c6d6f11))
(br 79
(k 7 10 0xf70cf839fc56a5ca592745d3a7ba8c3fa325a88da9547110938399e26a872547911b4ce2624e4ead4652e04ed1e2a3ac6449cf30751b2c3f9324648d1fd5a1fd1948c3fc4d960449e696930f244c4d6e1fc41d2a25f4b3aadd46af)
(k 7 11 0xab24c4999624ccb9a98c57867c1d962bca32565199656858ced2319f5345e0e9d499fc20ecb5a88bc1c8395a9332d7633c44a0eab24d5e8d10f49883a0c44a0e935784ea244c6a23c93abf23624cb64ec1d46b7)))
(br 90
(br 101
(k 7 10 0x12e51b0c83962b733c5598630ca689797a0f4940883ce562590fe07f4b9dd861fc8992aaf5b99e6907ba5d8645831a44595888727eab07bcfccec325e7bb3d03190af22e5e4fc2ee7f2326a8ccbd0e25c8f12aaf558bb2bc8b41d6e2364bc8d9f9ac4cd16873dc5b9233b93183a559e99)
(k 7 11 0xb716ecf1868b861a24619a65e22461ac43dd9e3dd867113e6793f24ef761a160e13a2754677262528ee34a2c4eac56f49089a2d322654611707679190ef390eead17e428a4bdcef07618c30ef0f151274eea31134484accd9e8b5bcec83a5e1164aa64b767abc4393e6786199e6919e38a66a228cbb08945ccc349324499f1b5b85d9172f3dc295134927e2665e46d3f3dd863dd9e8329e3311))
(k 7 12 0x26d27399ee2b4b741cfe9313e214992b526971561fc9549abc4790a4e8809a5491ee8914f1951844a1456e360c64dcbc7f7ba8ceec309b13a8aa34ee1fd2a13679518955686d4c8934443ba3c992b6322451529424cb24ca556ebb1ee0c39fa1c4fa64fe41c41d15318c33f9dc2b46593a2a83a7d460c68ccbc3e9328cc8c4aadd762ac2dd32559dc3ea7c83a555ecb)))))
(br 79
(br 87
(br 139
(br 103
(k 5 5 0xa12544c9fac90fe4c9fab9163908fd237212550ac5)
(br 98
(k 7 10 0x3292562a51ec588a590c8c44856d16895b8895694b15b3f3dc4c2dd12528914fe0e27f1316240922a28ad90d2c5896cf693172488244b9a79ee4617c952e60e52d3906520e72b152889d3489d2c4a8a6ce52d4d5734f2434529a446b691d2512a3)
(k 7 9 0x519fc5b9465f03fa0c935b9137e84aadcfd0fe7ecd546890b5938ad44c49a449a93aa35b91328c937e8b128c9fc4cfe7b07d146b92f8a322a9aae45190b0144c899465b9454d5fa2273142e044554628cfd42d2512c9)))
(br 144
(k 7 10 0x11348c7ead4428cf3293d11348d0b0144865c05253f4fa16f134555ac90b7296264a432e7f1314a2ad299f9ef1ba991b051a463224d12754a65e0753dc4489ab41624952a8c55a52cb91891c4491c6c91b2d9ec5)
(k 6 9 0x3f636324b983d4c41d1b3dea64bd0767a0c49d6e32493a7eb983a4c0ab7eae62a8d91b29b191330797a8c6487533d2983880b24b94c91b254c9236c52c596202c92e48c8912368994b154723)))
(br 81
(br 154
(k 7 12 0xb909d5cc5c2258a5c85ba24b52c48aa2e4ab248bae53a0b11a58b191926ac55ef491070fa34ac40d546e535b8ba324a60e896283292e36d3422b6b30d2332a7449e9a49e2e930c54389da6893d3451e331b26693c1cea5b5ccb464844c6d8a0bf1922a839f48da248db15624648aa0f3314d8aa0f27107ada66585074643698e8e187473fc6d72cb)
(br 139
(k 7 12 0xb5112c925ac50b9276922e40cb4d16d1252b165ab108908344ac58a5849396e62ac57214f44b1431562b988c6c5896a6498a428bf2c40e2328ea891a54a3db1452a2a21c6d3dae65a1393c93a27279a48a52565ab9172a4832ac432a24b996b15274b)
(k 7 10 0xb114d8c92ac52327e9076294748d4d0c67fa465b3694b4aae4494fd5c8c32d4b107d29562c529a91ae632224b52c44ab24929fa91ae62b490b12e4a6b168e0692c68e97ae6371112a888fd12ab7648cb2dd624bc918999234d7fa5f2d2464a444d134d32dfe22519444cb97c6c919499788988bdd8b21)))
(br 75
(br 154
(k 6 9 0x464b67ea66bf20e46c44a148db2d56c520e19e8b20ef718a61c6d42b508ea25aa62ac450933455fa0c39fa66a117e58a4e0e3f45b186a18d8c31871b4cc9390746666566372f25596b9)
(k 7 14 0x7ea8450ad441d1942907465424ce22c50ff839fa3154288ae45258a292c54289fa66c52e622ab1fa46562222bf1258ca22b16283160e889fb4d33d72930c52e5fa24ac52e60e4445ac65276a888ae636c3050c642b62250bf56a284938224914990a50d4e7e4fe5efd25e127234bc589167b9f9534bc918aba99edef110592c622464894284295b5950c6c43a5224e8955b2d8b21))
(br 90
(k 7 11 0x10720e41e66355079f9fc3898a8b1aaf7090a2f6506d2949bb29fe3629c839fc4fdfa8da0ec511545d196aa0e18e36cf45833e6b1b41c9490718715a4b55eea1163243132325698a850c590ccd1648446467b16b33f45c33d8a45d728b186908b98b9fe36315ef11)
(k 7 11 0x7f839fa5bb2432422516bf2dcc342b54b91862dd624cc33ce689bf4c310e6796d732d1622b5922dc3fc1c45814e967b3fc5c3de0e7eb3d72930cf12661d2d7258899adcb190844d12c92b443ae516cb)))))
(br 139
(br 69
(br 90
(br 87
(k 6 10 0x3241fcca20d1335835a0d1334a242e4c523a89ad8a32baac265fa4694e464c52e42659a892b44ca862614e2f90129ee2892e4a1519ec404b94c8992352a0894aadd06cf)
(br 136
(k 6 8 0xd2c5224294cfbbae4294cf5086790b3f449775cd2452462c851217e51cad2f5cd845342fe86cf87854d4f2f44e7f19)
(k 7 11 0xd533c4c47b51adc89946ab1aa5b8ab51b2418d6e5594a28887adccf3489b6487131502851365b835c3d3f4284aaac264d64aadd068985b9445b90ec9262991012553264818ca535c3d128517262a3293890d6c1fd72a54561e6951cec319494643fafcf627f194a50e3354a0c65723298a0e7f26c318899eca1ac2633fafcbb4c84fd7e8d98d9ea1)))
(br 102
(br 81
(k 6 9 0xa115e5fa0e529a417e57cc52a2bd429917e57b243297e5dc8dcd66246c2bd6f4b83ae42fcc61fa2da94d53d93b1eca4a769a9a45fa1413c7f32abd6e24ebf2bd2689)
(br 73
(k 6 9 0xb917319142155721b47b5fc94234c54648ca167f110bf93919192ab19eb92fe7e2244c893a6a555c9127b57bf45ca6267912b7)
(k 7 11 0x27e3dabc172449edfa2e47eabe3618a5caac428b94cabe7ecf222579425b8a12bd56bb111286362fe7e2fc67c6c19eab42cfc1749950aee86630951aaa15f9112857228450957070ee88b3d76132558f61ed530954c8f76367bf55e7315e27eab2dcda2acb707f50932bf1423f5723f532af3d879265195286a932bf07b7eabc5294e9694d242fd57add1313)))
(br 92
(k 7 12 0x44ca104ac3d6e43c8abf57e930a57e8bf4bc52c4e2241ccf2944aa654209533bf41d57e4aa642fdfa254fe29622ad49aec3d8b726a6317e7b2731114a4c4a59c8c90feb744cecd2265424d49c9130f0a5224d61fd5b4b49a8c498b724c488fe628935b95b4b3c8ab2641fd5a935f8155fa7315a514ad5b9fa62a26262b435a6a75093838932acc944b15462fc7e8cfb1c1c1fa6f1ad6e4ca2449ab52aaf)
(br 100
(k 6 8 0x7eaac89926b7112ad0d54552a6289335431926694484a95b150b7348ad8e834a62b76aa2676a307d16ec56788540453ab428d0689b1512af)
(k 7 10 0xab44c4c2952a2c2a59fc9d44a8c33d42284e6226260f6a12642de8e358fe8951afc2a689a565a2545fa26ad88aec5084ac4493838569496a9e418cd249ce54a15aa512a20c95488909e50acf0a12e9ec1ed264a848a5e34add061fa7b242a6ade2689578a12443f8935f8ab24d5f072721fc9cabcf2a514a3547b106329a56e43caf5585f2fc89abc6949a2546c5)))))
(br 74
(br 81
(br 100
(k 5 6 0x2731d0d649cbc98b5424d1a9782dcab98c9dab49)
(k 7 13 0x13134912b7262992464b54a25aa509d93cc57e2529ca5aa4a9444cc56ed50af40891a0f3914a5bd24d224683c94b1a5a8d92157cc53225abf2621a692b7126af44b34838af2729492707272a53492d4a495a5a2dc931ee964dd25392522447b9cc1c3f95f233c92d4e4444d594a73550af4b54b4944b145f888a947e8c5a895e931639aa96b7228289fc1ed422fd0749add3ab9))
(br 93
(k 7 11 0x495070d2b720e990794e56e314b983836995322e55a9309aae5fa106691e56e4c82c672b72b42de423fa66caaf16e41d214c899589316a83fa657220eb7122d5628c519e83ae5fb2d1fa3f57224d8a0fe7eae483b14b248ccf18b392c68dd0d360873fae5631119e5c96a5882ace2b58390719acf14f1366933a94296565f843d8e0eb97e87953c9b41c8a87f83ac56e2c4588f27f14a67bf5ab49)
(br 87
(k 7 11 0x33c6699f23089098a451544a0eb95b846d8c8514b58cd20de34a458a27292d2c7ed8d72b767a0c629365fa0e3f4b726d07678b98a85bae4b148aac4c93641cfe1fa792625fa648966889454839112b62a7f107224ca8abf57229d8a93)
(k 6 10 0x26c6488aadcfd2b5722dd9a931aa649725a9cc445361dc4fcff33d9a7355c6c4e5561dc9b5a819e3db369212567b3622ab3985b99eb5418b72229c9e44497f3f1722c56e56a75270f))))
(br 87
(k 7 9 0x478f61ed26bf0485fa8367ad426e227e89912651a2662234990fe33d36a1928850a548e72a309344a72fd80b3448d3628d12264a33f60256b243d87b898b113644c84679213dbf5060b67b3f47e8bfa2c1c918f644ab526c5)
(k 7 10 0x855595ac90e649afc8d8853561e126398fea15f8c50a1879cd56cd2368788c95a62a1556b5101448a1404895889187fa751301262ad09d44d2592294a1324ad136559269d5fa8c2d53241ccf29632132cd2b4c5498cf2c45ac1c5296a41d1529562a30a15a98afd14a1bccf4eb569214acd2c49f96a28d63190cf2959a5aa842891952ab491893838cd46d3f52b1622bb))))
(br 74
(br 149
(br 81
(k 7 9 0x18a2aab52e53264cbca491b98a463144ed6a5ca64c983bfc9197e48c98afd9a4ec83a2abf6491d20e8acd44c4a2649fd721927f97f0762a4c8797e5a883a62996691d127355c91522b3526a4990a71649231fe1c4c95fc1d8aab)
(br 73
(k 7 11 0x41d0f6aafc8395626c4ee0e7f56b2441cfe7eae41fb3f33e1e294cf314b988b340d52b49997a946ab3e1e3f62a25ea5455231aacf888b69c42b2a4a949d3c92d4cb541fd0e4eac423d1a628fe7eae60ebb)
(br 93
(k 6 8 0x44416a99132b188c8c6a93213531a6542ff16211e58c1c4c972fd508b188aac83a224c907265115a9724b44dc45aacf)
(k 7 11 0x324648b54cafc4456a628bf2e4b531b3c9789996b077fa462fd9e9b0d5476ae16a5899307a48c5508cd2e49b1c4af99ec588883bde4646c83bdc46d0a88ad441cb542a2c66896c6d074458a5ca5cc6334839ab491923fca4c3d6a43c5fc1d9a8511b43c5fc1d9aa116a21f0766c44e6ab))))
(br 98
(k 7 12 0x6795633d6e58d3c32c7b6796e12e459467b55962770a13d962bf19e22323122cf4d8cf1ecfd2dd7e591235596e0ee5f936a302ba8cee57add4a4e448d5f1b679e465946c91269793b54d2f0a557d06864bd462a6af0f658a86cb276fd8988516255b2c4be525592367abe362942c4b716ecf968cb33c5199eb79ea462289)
(br 100
(k 7 9 0x24c56996ab08d916cb5a88aced2310f9da47355198c5f95a2d5963fd467f11543d5a8d891bfd469b22a3fccf29292c566624e1e26267b2e36405490ff89a373129292c548db3d1610b0f5250108546dff3113b92c5546b7)
(br 102
(k 7 10 0xa52dcaf2fc3b87eb3d5e5fa044d91115efd678cf5b9641fabb2fd4a1495a89357bf59e4045d91b45b3d6e69057a4d466584ed5e9333dfa1442be72a511687a366310b13075144cf4591357a36fd5ba244d8af3b97e1dcbf89867a6c1fc8b25ea33d9febf9293b33d230b767a46691fe6797e7b1fe2dccf48d5e2de371d16e7e93f236cfbcd4e7a99)
(k 7 13 0x292cb07eaca510fe7ecf47ed2596891a40af9d8c731348489131966398944578a35f8a322caf9ea926944adc659fa20c635b89ea92fd0c62bd06b7348cb2dc54c6598e36fd44b3c1a5534752f5b9fe9f8a1b2e4623a7f2dcfd6782bd9f1d8088dadc6797ea14ecaf23650e26cb98a6456932558f7265362b426e46995d863057a2549919fd962ed6eb1)))))
(br 98
(k 7 11 0x4fc225470f568a1ab4a324e2267e7b57a4c9d8a5226820972955b0f10a25ca556cfea649c15f1ba9cfcf6ab0af49c2bc9348c3d122230f0f244abd4ab70f62852e2b4af4499246c518af41996895b8579ec4995ead0f2a30f22247957add4b2f1538d93746dfa46c5a889529230f5b8206a6b52bd961538dcfc2848988cdcf629ca12945387b20542b50488f2552068643c246b319a9abe5ecf)
(br 100
(k 7 10 0x2acaf0ff518b56588ab2c46dff135b83f59eaf2ac2bcea44d0ab72367e9135b8cf3fd96b59ea244299623a24c7b97a155e065cd512b74e8ab12743d12b73fc2656e29ca33dcbc8d8cb538cb4cb3d6b0110f5ba5e0f72510f5bc4e760fe7ea4c24e26b7578ff1ec2bd6e7fc5596ad)
(br 102
(k 7 10 0x284b716a48942cf20233d426916e658979fea52accf50c647f95e13f7eabd2611b57bf59e22697abc4065e7fccc8e9417e8fd9da5ea6c9c464a6c065e53431b2dfe67c6d6e890690f6cb5a82aafe4a16e7fcf420d135a95e65c65120cf5fa14a503dc665e46dfe67ad54299)
(k 7 11 0x4650144d7e4041ef4da1c65969917e0a1c659680a665e870978f71965bfc56912ab0cb32a02568a54c8a318d0122313113288a7318af2032f3fc9eab644e624f4cb2d12b71fa50c87adcfd9e8632223891131d0d4216e1ddfa65d4c2c8cb4c91d44d0e02284978992dea6af1069996e52cacccdfb3b2767f898d0c1752250d335997b2e32cf))))))))))))
(br 137
(br 101
(br 124
(br 87
(br 91
(k 6 11 0x8aae4c91928533448a2a42ab40c6a14291246b14459214ca521e494a5e569299e8ad9bd5c3ccfcc647d569503f9e40c7373fa455a252559574fcc6794a87b27a56c7c5709552e52319fd42d5)
(br 85
(k 6 9 0xb6777ba3f5f0917b8919fc649f85088d1f5733d2263efd090cedee28cfd12b210811f6aea5a7c7e93e898f89ea548947e7ec5)
(br 79
(k 7 13 0x2e4ad14b4a8c92e68a1d4c99284a95b314a43ac95aa324b922aada8a34454755c879285ab190c907f469253e92ab931850b54eafd06acc43ec942253d7ec7cea2548d142851f4c658d1f0d23dd2e52c5057a888ab563218c3e8d6125134528d8b2f05318d1a2973d2db45628a12b450c6428a5b408612147f50b15ab23)
(k 5 8 0xc54656331ac4488b30fe53ac66346932d527e3f8b107f50b563227e63628ad46464b165e7b))))
(br 93
(br 91
(k 5 8 0x94a54c507fd2c6f48ab45684967e97a1d2ab12842559a99)
(k 7 12 0xad2c4599aa9906aa667e234b1979ec3292a2b42355a62cbdaa1fc57d2f4fe4a4be2a8d25e3fa5562870ad15a58c641f95ac5162032a1ea27f56a32082349fc5f2b58b239f8ad15a0deb12ac644b8de8d12e37b165e9312a254569671925622e76fd14b8caa2995c89524a8d22a2346d92c65622647ea549887915632ad6a88d254568a2a96790db3f50a4d8aff))
(br 81
(br 123
(k 5 6 0x24c58b0c3163eab19230d725886362895b1556ff)
(br 165
(k 7 10 0x22c4ad6259c8c930f21e4b945b0c0fa568b9315868b087b6919589e68e9f1169188b498fd315563f455b153f1f15a09332c65155c88eab49da2a4aae5fa22ab1116ad468a8ac4544cab93f8439e49599c9527d8aff)
(k 7 11 0x568fab10feb93148f8569632311a62aadfe6708f98c9f56923235195888723eab2547fa3e63629e43f8505314f55643c7c43cbc94a5e11345506469f62c24a8884d7c84a5d3e25d261514258a9f1175f61884c7d5733)))
(br 75
(k 7 11 0xf7439574cd5a0ab27e7ead7eb249987f928aba29150ca27c8d2b62a4a9fea230c9f27f2511b158c86193e8b08b499864f8569131f55cfdfab912f3d92f4998621c9311f43a7d7221c9302aa1c759fa7d5a2131f153afa3ef7266485190fa5cc94b22b511848a993d0a48cad1fa898fcfd56c5)
(k 6 10 0x1515c9669f12a4c926b7046abe8c9d4a6b1572598952be51091254c73f12a995ba2c23293588b946410a88cf52a4cd2b47b1556f7)))))
(br 134
(br 98
(k 7 11 0x9727c246b204ba7d0a918488b24642a54f248c25c3a8ca8b5ad359210425d3e6b12e9186d1ed2388a55733d14610e5da9ca32ac9f368ab2ecf6123090848de715a8a6cbc6f53b244f89faac3fa7d2ab94bcaca48af648c324c3c9927b10e1252697458c9098a0592af25d3ead)
(br 91
(k 7 9 0x12b3f13b3bc54b327e4aaec2562aaf0f227d5a1224e91a7b57ae439921244b09b51611a489ed1557b245d8fe3d8992b6628a90914e1ec979455ac9265160fe84a444fd162448d57b244e886458fe1fd2f98a64eeb5)
(br 147
(br 86
(k 6 10 0x9787b3fb0c0b94ea5e5b3d94d8aa7c47cf611ab528cbe4faac4c92655905274931325587f82ae53e970934b84ba4cfe5787b0feaf0fe32526970e23f91a8aa8d3f23)
(k 7 10 0x4892a1dd3aab0ee9795627a7d4fabc5584e9ee9a0eeab4be2a0fa9f09e9f4a731abc31a0aa69327f91ac44b91e5784ca5c3babc8b978712543d91a589dd56097a6abe7f21264a3d86b51864a83e9ec974f8afb0c4ca0aa69155189d24c829fd2e9f958ab4542ac8d579ec2760a55a129722a4b8469ed5e245153fc8ceeb9))
(br 70
(k 7 11 0x9f8af55a4699246599235787924655a667eb11159d8c3a3877478c313ab113a9595a4bcecab9f855a5d3e157474ec1ee7eabc8d5eb915e9f9662b4389a428c8b3dd0e25cf72bd56995a8459ee6d1161fdee57acc48893ab87f24d5a4ce56127333dcde2b63e975c8af3dc5acfc3dd6a6d09f57acc1b4b52c8b0c9461ad6661864996424e667b9bc27d5b1fa2a5d935f)
(k 6 10 0x1ee7f2330c25d26254a30ea2cc7b48cb69d10e4ca5d3e25c5aab41ed5a9d61ae42ec9d2d67e0a34fd1d3b8a8a32122d8a29d599571765acfe46b1)))))
(br 89
(br 159
(br 91
(k 6 9 0x9b9fc1fd42d524a4a919276a6a3afd494cab90e6ab09d2aa918c89124a9d07b45a55724ed1a24556cd)
(br 126
(k 7 11 0xcd2d4ad0d59da840819d956a14e8932ac4fa459a21c458fe4bb0c38aad6b1919a9d8b5335fe3548eabe9755a2423428bfd164b8974f8b507f2e90e976182263e9755ae45391d2155330c61926224ad0d6a4a350f3b4b95ec9)
(br 140
(k 7 11 0x9327c92b0c1ae4a8d1564f9ee01f995874d4ecfe2be9311a8715a8aa4aff5dac424a42bfd2618d3e21556cd1161453b3f83fa859a2b49d23411d474ec8d43a65761329f57b544c881265fe177233fc4285da6676d54388b13a7f21c1f90e97618ff19cf71118e98646a5d56b5)
(k 7 11 0xc310f23043d7d167bbfc4990e354b17f8494cab913ab56190927cb509d3489d1153e93a694f892a7586b91424952a66909455254eac6a27f1fe12ec32ac4c45ca9725a3a770710a21cab5ac045d99a4056affa88429129e8b50fed50fe8583cc4449622bd921fe955c844d25ab2d16a5889ec050a406871d0d52c963110596689f19a7f5095a588d54c8af64824cff0711630cfeff5cc96be8d))))
(br 144
(k 6 10 0xf75884ead5867f19ab716a2c5ee1ee8da152511b50b3406932a649d5db541ee7b4c89bbdd8629a8127a996aad5ff1919a5a95a142d50a16a8d55abfe322d5122242be767fab592fd)
(k 7 14 0x30c5d8b925a82ac4c33fd7c51d5f4b9469f0b92c6a211ab99686f2ae362d49b8ab5ac65eeff02b449bf577379d897618bb0fd4b6ae12d58972932de967f0b92d586f7af8a3a5ca3a8d3e2dc5cbf47b8a3a196e4edfa8909f519eead8f84693b231424a87f5c9aa12d10f5192a351958aec224ad4666e19258cb45c96256c96be232cd55bddfe1074694b8ca84c90631730546850b56327ea7d5f49)))
(br 144
(br 79
(k 6 8 0xd5162535236a8d5335ff1919a32444932cd4595f57adc464f255942224af2ad9a4048915e4b8a4d1e2aad64bf4225161568948d462045368e7b48c8957844aad2ec5)
(br 74
(k 6 8 0x58b149309db24a9a768962aac1e42d4d227f5328a256e354288af62a2556fd1aa4f4591120feb598c6c3d8ad98a2abb5b8c927b3f48c51a258aff)
(k 7 10 0x8c94262ad4315926aab42858a47cf712f3f56a4c57e7e31412efda390f3f12e808b09fc509bdef5f5ab0c4053a6a99a2242646f44c056a2258a0a2891e48ab255ab702aa62ad6a86328e9da9a8729ac30f66aa656a2ecad0818c9862b592b57e8c93340c628a9d124cad44fe6e132b5a5ab56eff)))
(br 74
(br 98
(k 6 10 0x558da27cab4bc9458c442be4bcf65f090ab8495782a5a236ab428bb6a8559e425d56890694fae5fb31109518a335577230ff4bd765196a589561729707f5ca8d3f07)
(k 7 12 0x3fcf628ae43d95a1bd7248c7b5aa6424b41444995ca7c5a8ff48d76b11465d896aee464b8bb25a51d2e0e1febb25cb59f851b244f92627cfe4b8933fd76b91234a5317fad42e4995dac6a28d02c68e8f5580feb94b8b951c153f270ff6a95a5a86f1315da7eff105518a9c152e9f0a237aad72fd))
(br 81
(k 7 9 0x44b24939128cac446879224919fd1958879224711268d3f592ad2464b907524889b64e495158c95f08982d2c36912ab28eafa5dfab90b9ae8b91c52e4b49692f84d7496a13494488da12890ff968972acfab910944ac4dac5)
(k 7 13 0x2dab43ec9449505328a3c566e918750f6a4c95052dae45885b4cd72cd091668fd56821cfe650fe5b24a8d0cafd1fb0514d444ea4c8fd82b35728b18a0a649a244cd8a24dfac9569271268d0872652354ea2afa127f0308fe4ed1d0e55bf43f90e1123eccd56c501febe5993c157297)))))))
(br 93
(br 91
(br 104
(br 80
(k 7 11 0x4fe0b6511b9787946dfe4752529a1ce4aff2b24cc167e6d105579fe4bc8bbfe9a31495515252b30f14dacc167e7b11948a3a244729487534c5445cf613c7f0f6af4fe9a293250ee2bcf63fcb48b0703d8df258b9252283ca7e41b169af9)
(k 7 12 0x21e53a4427f3b41aa49920e9f887a2c7b28c4561e0bea99fa0e769515a25a2364a5252d6ac1c07f43e76754592315548a94bc8ac3c5961e434a9dc8393355e5e0f9998ada5c5c292464f9b2d2d5a8b7f8952443a9aa4aaa417d2a991327c8f9468398c25f24556ad9fa4c2b44ee2a7524d520f6c507b3c87b3e4dead4895341cf94c83cc54b1c1ca5be52aaf))
(br 124
(k 7 12 0xcd2b421c8d2755a4aac43299a274a96a892a5eb14a846bfc4a4b132c3cab5698a9322e0c5a2c944a95a62ccebe15a7318a471aa529214a98a830ad264912ca12ab9f8ad10e4ca0c8698a569be5f110174de9125e55d0f52c739493d909e55a628772428321a794aabc2553214b3314aa2c962e1173c8ab0d34d9f9b58aa1)
(br 84
(k 6 9 0x254a116b190abad4ef0d142254a1434ee1a43bb543aa8632284af24c1dcdf3b0de8795e499455b1521a8089f9c6322c52aa512a25439ab5aa2333b2840be8397c456a4bc4aac44a94b56b562f07)
(k 7 11 0x9913a52b54b514ac50f24cab44a4529e5aa5694926562264879a56a95032a44a58c89d295aa4656a15e91123076289fa0e52c444c85d48abd5a354b52c45896b6121252ab49487b8484cd959a292796a925212a4cb5620d3314a56b074ac5c9f8790da8aac526294912555e0a53c94d84ac4ef0d))))
(br 84
(br 73
(br 86
(k 6 9 0x9fa2e6aa043f9c457891cfc91cacbe75091a7e5f3e58a17ceaa10ea15e751dca259a341d4c52892f494444e2c5099919fe97b55f22e487a5e772362a355666f)
(k 7 11 0x40488855839329514a0f98885145e0e954787ca543fa9546295fab912f8387e9d586d12329590945c7ccae2248c97be495b0d464ac458ff8c88195be5fa116f925f3f1fe0e3233f91f2b2231783b144bcf743cee4460e454ff0aa8f2ce324ad071f33d4a820be51912f9fc1c3e5231b51f2b62883966ff077368832fb0da2d5))
(br 85
(br 87
(k 6 10 0x45c174514a9073e47ec551a10792a2a7d0ee955898a8f12a68a649e94745e0e23c83a558a22c9924483a55a2d5)
(k 7 11 0x41e56ff08d83c5c6acfc8aa4a5182c47c9c6770f07d255628f838d12d52d14a479bdfa23c87a7ea4a5487b45aa771f21dc8bbe495a2f07478b10554abe4a55f89918a50c8d97d2ad51aa8487d0b648a55628f9fc4417f073f51123cda1d5f211b070574a91aa36886d41c3894647be58aa1))
(br 97
(k 7 11 0x83b4420dab3f1077e8875189fb1443b45aa10e4592f33bf434506d50fea39d9a47c9074a4879782fa2c7f12316d5a879fc441bebe11aad23221d5a235a2d59f8569aa8757c8310f23979dc628a30b545ab65228ceaa1)
(br 67
(br 136
(k 7 9 0x2325699c2333f7ca3c6a93faaa4b071171633f8390d5285b20c7eaaebf7ccbc12f51ae451b154a15a7bbe4ab9ef072aaa48b220c952b6c33f6a82cd079294a7d17e3ddaa47a55633b06f162aba3ebe55e5e2b67f23)
(k 7 12 0x47cfc8394b2f0929f492a3d632327e4fd077f8a6c64d141e2e24aa32644cc1e472d0c5345aa28c2564a51ac44192f46c206f68c96b079f91e2429f9f259ab490a3ad187b54ee0b72520e92a54a31a24a96a992322ccf915f92c1d2a232f911707629152cc969ef0768b54d33b))
(k 7 12 0x15e993542b497abdaaf91326aa9434456c4468abd3218a23c9156c44479dc1668d27a9956abdab23146588b1234469bc4b6a8a31258bac43a8dea69198bb544a9aa9911e1a2d54c9621067128c9924ab1059cf52a629a2d52b85aa64df3b34942ff)))))
(br 98
(br 104
(k 7 13 0x24caf0ba58e4a1164ba6a841864bc8b45cc32ae327b098aaccef950bf443cd24687b50846a85560958bafd2f49a8c1bd1622d5657832a4441e524911657a325902da0662f949ab44a8a3348839f2ad4987ca4c4992345cf6912555ed5)
(br 124
(br 80
(k 7 11 0xcefd2b4568a2ced17888a5c5dfa7b0a341cf2848ad5341e8da759f9164bd113f4518817ec6449697072b428e969fafe2e931ee41e7e1e5024a516c32221c60e7e81e64287ab430c45073f51641d0212538895a2e9b070df111fe45bf4daab)
(k 7 11 0xa50d528d2a41c919164ab554a9320e568ab212956aabc2ae220df111fa88a2d4a2227eaac7e8ab88cac222ab9e8af24e4b074aae47e9aa2b46189720cbf43845cec872671737a945f8deab888fd23c98ab52614aad08d8b917529ec47aac41d2a56a4d5e81))
(br 74
(k 7 10 0x3caac488f2d52230d1461235cc44f63f51155851c9484c445cbf5261494a4d23ca94ab6acac27e7b50917518fd1fa426227b5588bc95113f54a295aabf0b9354f64391111ea1558590f359424478feb94993124a98ae496ca4284af5587b49c262f07)
(k 7 11 0x15b491fa6a94a2957e1eca556911948509ec8d111284f641dfa56a4c569faa514ad58cc5c354ad499111e4529114fd473da855624c888528f6ab4a55aa16189307b2957311868d50ab889fa6a884a4d5a7b0af2fd262bd57070a5c1cf62bdaa14257d2c6f56a962e8b))))
(br 126
(br 104
(br 76
(k 6 9 0x45d3b2ca5452d8b845afc6f5587325cb319c8b7fa841fe762fc969fe2e25c9689d4b6de13b2bab9be5e083d2d173b55dfe931261943e859c94aa1eccab905597cf4deaf)
(k 7 10 0xaf3e44b42c9f2871ecee57a743b875455420f715262d5378379dc4892aaf5c887cec9891626698bfccea12bdf2ab10f5191a4bd5a4e9051d48a8eb191254ebe542c30af284d20a5c5e0f251fe97c54aca62d58c85f95f1704a99d422968b5691d4c53aff15a2ecbdf228cad2bc1c55a4693b45d3b2513b4bcfa1453b1512f0f72d3e8b346c142bcff21a557293))
(br 124
(k 7 11 0xa50ab39a5427697a4caf4c84595f3d12657cc52ad513a22d4a4ec52b0cab3b8b2a949512a8b2754230c296671714b2f8888a91a52d449da2e9d21e1549d7facc4962e4ad3314b4b7f843cee1e15a529be5e8b17e274ba45ce6954986f12a2565e4be2e932ad5eb9)
(br 89
(k 6 8 0x354b92324c90f20e43cf7495ca4c4ec3dae45aa65421ab192ae9920e41437cacf6b949bfc6a850ad457b56323fcbf2bd320f64cd6f499fc1ed26ff0ca41cba4cabd7317)
(k 7 9 0xcd3545909398a64262993d90e2767b1747349956b90b5355fe24cb22bd470b598bfd320af558a12bd33470a56a96a294cd2b52626542ff45c84274996a8812856a195052d57216a6accc2bd3252d73250a4c14a4a55732d83949464a48818cb548c91952432a2d42b50fe979334ed2d525fe444518f72d4aae54b17))))
(br 140
(br 104
(k 7 13 0x535424e8e22752f518c313b3fcfe97a4d5b1515630c40a4d3a122a499aa114745e969d2968d3d8559269d23546244a1142ab091389463fdee935693b0fe46a3a66a84173573aa4c24cea3f89d2ccaaaf4cc9428d2609d8f74b07e5943956379dc3d956af1312c91a3e456d64e2934e88b28d2d09d238fe51a4c90a1e3fabd32d5)
(br 89
(k 7 13 0x871f2930b51fe9fa1ea5ae54a14b4d2764fe2f25588b113b2e4b19fa949fad6227b0875c90f24aff58a8c45c4893b3b4448ba84849154689dd0c91a77070ff3e677572aa4d62ad06f3fcda0af46c947fa1ea57c8468932ac956204f11cf6a117e37c456a9915a15e6f528af4ed3a53443ab5262741f93b48d5a935881ec87238677ccec919233dabc1f41f8ae259c57e2390f55dfe91a4d32d5)
(br 124
(k 7 14 0x1dc2431752a841c54acd1071634fcf65293255c95420ab2c67f251239f9eea5889070a34cd4b110a37b8f75291a13f3dac4934ec94ee24b072c23a94b1114a97933889331274b92a6516b90650de714995e0937b9d49123443c86379c4ee1233fa944893a10f2950e79234912a9dd62ad10221c933887724d3a06d22ce2932bd322bc771652a95e9912352a055ad5)
(k 7 12 0x26430c34a6676b513228586ad05ad35152961ea382d6769915a937fb54494f64960e41c9966907568444feb9264ad528ad143070f7115a8a527657a65aa2b41b45583c948894656a941ec58ceca183a22b527e4cc5f85293b4d7fd2c9194d5acfe7688815b4b3fa427b57b550317))))
(br 70
(br 104
(k 6 9 0x5d0b21dc935cc942ccab929c420a92a861e97a8c37859ca4f9508f72e4f949ab44bcde1be763fc6f12f3dcdc37acd429912f43e764fd2f49a5a12696964599bebed5)
(br 124
(k 7 12 0x1070ab9ec44509114a93d11e57917102ab50d7e4ab128a57c5095e99929474ac24e7f2345c266472f28a9ea4b430879ea8a4ac9f95f61929252551f5f88838cc42e87b889333d29245d5f9892f11e57c8e2345111439572583ae427a554aa2a494af24b11af84a94b9293b8aa4e862949d95197c54b4ac22be55a4c9562ad0872ac6faf82bd4b66cf52a21237c4459abcaba764248b9be2249d0d5ad5)
(br 134
(k 5 9 0xb92bc5693222e932bd73250995887f07f3d8db3f2bc3b96636ac4599bd7311)
(br 89
(k 6 13 0x424af15eb907f4256248d171119d9314b5114962f515c8e30728c494ca46d119590f2a2ff2be0e589294456a9902aa12b1a4ab48b8591bebe8492d2bd32d5)
(br 139
(k 7 9 0x99079265621ec6d5cc94508b52c52a1eca514b2b0f6775cc44252778092d4252ad502d67f1105acfe864fe23093d9292e54aad050965fe2b4a13f87b5785a96492ac42b56b09409252d494a233324ab152c0f731b2c245183fae45c932b1a8cb52b07)
(k 6 9 0x10907f888ab47893568ab2ae878ff234cae4b5222494b5478b94255a25f114cac44c91e51856a4e5e4fc4bc26221b4a5425aa28c5a9628721eab03fab57258a4e0f5f))))))
(br 63
(br 168
(br 76
(k 6 10 0x919ed1122283a46930a55c8a14456a2d55a28441d42b52b5024443d963074ac5c498950f6b52c6230d1724452a24d1156be441c4954257a5a7b8b8828793a92aa17f87525526d1)
(k 7 13 0xd12220f6b2c1da2a108f28cfa3a9114aae4c31467c96a2fc10e4aa92b31164452b173d9f30712a59a8d72a50a1142a3599f249428cfb118689325696a362e64a4147cced17889ed2ab10958890d10f2309588943175898622e55095919498bc244abe4295161d5f243432c8c32c5d2ab920e7cb4526ad))
(br 104
(k 5 7 0x25427ea12be2e9920e1ed071f2ad8ba4c3e55ac3)
(k 7 12 0x88a1c354ad91a4c43d2661a2c212953d90e1235cc1cd52522933f84ab526b30ad1aa58c1cf252d1615a931ed5e12707126b31ee12166ad1722b54216152962a125492ab6227b04a9ed720953dc4525588b15955a939fc5c0aa48e12955885fcfc48e7e84c444392349c1d7221242526956a805b889ee7f1713f88943230eec311743d1645e1245c4f4cb239fa4d5af9)))
(br 104
(k 6 9 0x43d5a4a9dc56b0c0f6559dd3a0f98797e7b2ad2ad526456925354ad37851a54838f96aa74495f27ba657e93)
(k 7 11 0x4ca54b513a24d3224c52956772fd2ad52224990f5251145ab415a2b6227b848d512635693094a4568ad408424f6b54ac460f17083a1d7241cbf0f688ab532424996a8b92b48490f2fd32d549acc4c9115592613a21c9352afc294ab3b92f43c97afd26956a91113a519865594a770751968a4c54b070a597a622948b1b64abf5c8bf17f111222770f2aebf499dc2fd0f1bea62770f123573b89188b555af9)))))))))
(br 85
(br 87
(br 104
(br 106
(k 6 8 0x9924c51d3249c644a88b50932fd0913e83ea64917e952c91420ba3aa85224aadc508a91f2919e52ac5)
(br 126
(k 7 12 0x4165a7d1927c9127524e097226824c5417cc9c5052d35c6ea650e2e284912548924a476629913a629ee8e15c939d9bc4f9324749f4b95327c98c75122631d8a9054545089893f3d4c9d492a744c512c53d88bcfd3d4edf31f)
(k 7 10 0x9d29444b144a94a494a58c8495f2950baa6a258aa3236495074f9257c8a519a4e8ab258c90754a6424c99284a98b9a0a3a8907b44a44ea29a89628991069106f1ac924c8571bc6ba6a254a41c4c9f23cd948f91d2e9314752db0932504a0a3a5d23a9990a252ab7)))
(br 124
(br 98
(br 126
(k 5 8 0x98d4d3b27a4fe4a4fe62284a90d6813264e49d3144a149fa7612a5090248513534ee7b1f)
(k 7 11 0x13d4ee32113454ee524a428489a5cc69a464ab9473142c1c2fe8a4296e13f3993e2dd5c9d8b7458385890a6b51c9491a7a9d82f08942c8d27a2844a4e6b5187ba7f2347c226822fe8b272d9412829fa76bf0951d47d216bf3d90c445289ed5d214a9922541067a8c9e48ca7a855493d27af727b1f0c242cc542d5))
(k 7 10 0x264aa54c949d2541fa954c91923efd5084f63ea15bb54494d50e6fd3e8b73f512c91aa20f314f428e7a8393147d276aa34b70264818fcf53139bf52acd12746449cea4acc60e0b72705b939d447d23aba4e95889272dc2a455938ab956327d0992a9528c9d416249d5c92488b68d9288fa341ae4a4f5158f9f49d839cf4898fa55fab9))
(br 134
(k 6 9 0x24a1ec8988ae492b244ca4a1ec8988a3423d92a912e3d87b42912928a92fcaba36479173d89f51a2622c50f61e58a5c8a90c5498c92d4ee54d3490c4512b7)
(br 139
(k 7 12 0x31462c8c62a944fdfa890956a8d53151991895314d52d54a24b3f838c916e2549f519fac544db46484aa25729102ba859a0eb4d41c3ac4525112fd2d572174b52258a3f4b1284225fab917250912c54f85fa0e7eb3488a0e7eb15027b)
(k 7 12 0x44afc4ba0e21602c9091c251e41c8e8574752a1cd1a895bae42256213f074291928f076a89dc7dfac519a64a2217e809f4a117e956a8d58c880b25520a10bf98a7a954cb341ecfa16b3d27d12c97e84f50a4056a891aa955b8d517c2a49f7ea5c508c94f9ec528f73dafc4b94a91aae1422c4a14fd1cf73dc645345d216362a456e823da2c518f69f8882146fa9a5415ea6193473da828b28e9f7ea258b21)))))
(br 81
(br 143
(br 104
(k 7 11 0x972948d152d5098d4cf9928c93e5ab270e2474914a912104ee0e2a5293153e57245438be57f4320a7ca2a1dc969c445a254a08b1e5f29507733916a5928954b47c9e5aa2548922c2252a529de36b71f24c52d1f2796a81eea68b99c7ca2c989e64a224a0a2c54d4c9f8db1445e5a54c9f4b81149f4a9aa9116e5c98a8d9ee621aa62cc448c95f22631d24f4703ec3d168dcee2afd)
(br 124
(k 7 11 0x9ea62fd0fd4ab3449e4a22438ab68613b2c3338eab5fac927a9292593838ab686262bf2b53d071568a598a2dfab90bf524abcc46a9933d4352a2629e985420c2955c8c92629eb5512b70b91e4414a84fa5cfa22d421253f6629512a45a857e04fd04216d73184b5449d33a490922e7a3dc8ba0c4422e62fd4487910b090be5085f44844a1a5f38a2c1f51252d4138a7d5ac5)
(k 7 11 0x3f4a924e7eb34548ad225fac911232498b543dad52ab71533c99254d1254c97295520ae891920fa9dbf511449ed162b5311fa88a253ec51fa3554a355259189111d7e93c7ea226aa953199c5c173119389522292ae4bf548a54556e113414f446c8b44973114958b0d)))
(br 66
(br 95
(k 6 12 0x22438ab4c51aa7e87ecc58a9510762aa41928b3684cb34ad324c53d94a31512262c57bc842b4ae15d261096aa24849ec939391d0da44a7c528954c512d599c5d0d)
(br 79
(k 6 10 0x4f552892d4ad24a41c9d4a8fd1c55a1f2fd44b24938fd4ab3413136cad493e4e21ec6d3e5623e50754845e672d2224cc753e6af0921b1b1aa968633ebdd12c5)
(k 7 10 0x10d3e47cb34488e245cf97e883a550154b24449074a9093dc589aa8922f075488b2af092829591631bddf2c51926284ab24c5548b73145b98a8b112459ee8daa642112c5868cd0713f55ac909535adc4789e9da7a48c7bc86824ed4995b15f30f0c931552192fd31427b1d99ade422dc4494a83cce2e0ad1fa8999b24cd12a31b1462bddf2ff)))
(br 73
(k 7 14 0xc92a4629aa8ba1b090fa4698a31552b118a254b91fa929aa58a12c5548c92dc4a88945b16422de1a1124a95ac91fab916215d28b6d594e256945504676ad4e12c509eca612b77cc3c909a28b9170fd2dd170f2325bd5cf7b08fd10f45c846aa0ed107962c3420ec59d81ce630755d27a9be41c4fd3165717a58d5434f9062c9df31784afc45ca90c62a4fd2de96f95c8a90ad4accef962854b1562ff)
(br 80
(k 7 12 0x2e4c50da84a3c84868a24909a27ba5afc4acf92c64e2248ba0e955f8a91aa5898b2127a9dac2d10951b67a213534ad2948e92354c59dbe61e5718a3152a688d1314da484d18a9473fc5fb4458c5e0e152d510954b146a92962b451218b090b7b5aca9dc3c19d8aff7cccc2a47f92a23ceaf95c83abe4d55f884aa428b234ed1e5fbe58af7)
(br 136
(k 6 11 0x2e45c9173e58b091f254ac414993ae425a89aba4e49df222e4ce5689afb1612354b50f93eb15629f112226667b8d5127449f2950fa4acf944b1612bf)
(br 59
(k 7 12 0x24254d04f92667bafc22ad17e8f93545c95d524856f0f1527f86b4a8c91fab917ed53c861ccc1137799bfc4ae0a56c3d16092b457e3448964bf4449f2b74e9ef4919a13e8916e956487ec5d720aeb93555249cbf68cb48b88396eb933444952d5a4c245a95a4b4cd3e866a7cf98c952b1)
(k 6 9 0xb90b142512c51922e491d2d0962a545c891a7d8a5f85c96262ccdfea91fa629ef21095225921aa892a57e2a4b11aa7ea258b170b94a8fd3151224e1ee2e9522e93a257ed1)))))))
(br 75
(br 126
(br 143
(k 6 9 0xceb93142267655e92b304fa244fab5922b44fa258b210ad27a896488b4fd720e64fcf443d2745a7e8962be44c8f63883ba747d6498a27f470e3531f2c52a6b339945173492651246d3ed1)
(k 7 12 0x46e7e8785264ac9334b922a3ab46667719a55dfe2cca0cae1e931923fd3f5c8c9152d107d35ae45c96a893b8cd2e6222e4225925ccfc5cc3d27610d693a662e46497289152b59d8891524aae4c53465a2427cc9e2218aa9112b3344f9499bc1f2b36689f112f9628ad1f48929238a025689fc7512b3096cad2115a6293a44d26669f09d4f93d44be59285))
(br 136
(k 7 11 0x44ad48cb344368e4793e21a7ca3c7cc7ebe2be8f548a52569fad6322a457cb147a7e2b63f0d28a5292af915a449629f93ae420ef77c86f21a95d1c4696222d337cd7d1e2b4891132115a4cd219ebe63e256839129509344c349d8ad23ebef92a67e4fc3e972255627b2b45887d44a153ec5)
(br 131
(k 7 11 0xc5172b317262aa43793ed119a5c962938cd2e4b119a5ac6566465f212ac92e55221e2b4d6590d66f689dc4b448d2d4fc258a3342c59b19598c92a6c57ca14234a90de9294af95c86f3fda206f4261f5327ed110954e1e7fbe58a93)
(k 7 10 0x54b2423e8d59b4452926b9152334959f28cb14c94281f552c92e4ee8f0a4984b105b93c7c1c48d68a4d7221a4fc7d924343250a9f0aa3c9260f3311f50af90f249b458aad1626888f43e1a548b5484d18c88f3fe5a13d868ad68c9c68b163e13e86c9c2cd9b1925a22c9f908a3c248986b150b1b))))
(br 69
(br 90
(k 7 11 0x16e7ea2422552f71075c9524e82a587072dcfd1eed544d244491e7f8c57b8ad29cc52a462b2441c8f619aa89a4a146293f449212cd5a2a4a9ab2316830d08962c86364c51d27f1722a9ed24082ad6487b44c85fb1f15a2944fc1c93a3e7b5c84364e4251f9fae54e2325c9ec5c9530762899921434a7939ee8f23b1f10a08b96eaaa6c9d5f8487b50cb78fcfd1311)
(br 102
(br 126
(k 7 10 0x1114fd1cff2431f20e5285993e324c9070955bacd72648ff47df33314247911214a11f2935f853a8450a153e484f98fc9c4ca224985298a6addd421325c89927cae53a8423b65a18ce5ba4e960953993e793e4993250a2e44c9925cd94299653396ef927e3f3f)
(k 7 13 0x2226abe45f9a2445f327107192d598a3e2e45cace4a464c57b88f1f27b14268a9e4e6d0c542846a22509644c99262a151f3691716e83b44f9938f9234c57bd146891e294b317262be6224fcd18d827d8b2b3fe0e264c912946566a16a85cacc1dc937fb449fa3e7fbe56f331173e4d1a18c993a3247c935ba44326362dd1912ac96a91b24a264858daddfe232d5445f321))
(br 84
(br 106
(k 6 10 0x43c4cd1e08599a2444a3e7e3449387adc4a93f43da2c90852754213f070af0f689333dc9f0bf3f2770f44b0c479412f838b0c38955f211e8795424c2dabf1199a1f094494ac5)
(k 7 12 0xcefd12a52a3c2254a4a8ea46d3343cfd1227ea6711236888957ec7c9a43d26b71fa13a3ac94fd3b8f92cd0a49b241d4932660e1127517e957e87513b8795c598958a87752c7c935bb447c8a0a163646c8f2948c91247be6224848144493a1e9fd0447a94ad9264ed11999250cf3d8fbe5fa4a51125a88cac4ccfd9693388d060ec5))
(k 7 11 0x21e908f77ca8487adc464fd2dd263f48521e99d0cb74492143c87ca4f921e5252199c647cbf542bf20e5288d0ff43cbb199287cc55fa43daa1fa9290f6aa858641c4cd0f8c89393b547c8a3b551224d32fd5fb4445cf91127cccd211f30f568ad345aa2541ee4210f3fd0a597cab48790f42a256e3e4890518a88ad2512225f2ad1258f86a8f747154ee49b45fac9))))
(br 123
(br 84
(k 7 11 0x5c98a8f0c530cde2157e13ec5298c52fcce2e4c547c442851e324c542c6c315f24789eb2449ae4c587859ccc61a14a15f92510fa4b24b913f3e49f42b14e7071421f33d6488391226687a267a8520e44a858ad5)
(k 7 12 0x5fc9c3e40eeb356c957f190909497cafe4ed520e6ab245c9070f63691b253554223683a158a125a3c9c42b152a27b1113f070a3d24a550a2244458d250b195993b13162a32851728c811f3d40a158b1109593b55f2cd1194850d428c58f8b3839aa2928cacc2264e62c3622b5))
(br 135
(br 57
(br 143
(k 6 8 0x1667cb5424b433f566d10fd59ad4688d53f448add663f5f2cd11d7e93d08d59b45aa454475133f1aab313d6abe56ea9)
(k 7 12 0x3f459912a907712b3d548954659a2829ea54a9628f92cca95b9ac2559a62a9c6a96e434952b4b76484c9b46a8c51dd6ef9668d541c54c44cfd2b6a89ed4d3f4ae0ec52e444add52930b36a9a2484d114eb36687cb1462a36d554a8412ac9428b34fdfa2356e2156a10a8d1a2235667cbf42cd1ab76685a9c46499a850c93464e38ab4688a964bf43e4ee59add3b49))
(br 45
(k 7 10 0xa4accd13e4245665d109838f96ac8c569aa2b4d5599a21a2ad3564e3e4d1119599f24eda2d5388d5468f93248ea82174899db45fa9d21a4ae4618b6548e7e18a858d94130d3b0e242a24316529293a84c8e0e4044eb449fb1495892b44c59f893275665d18a897e88d8de8912a255a2c927e24c84a3e469db1450b0daaa9)
(br 90
(k 5 8 0x254ad0b94650d9986b4ce9221a992347ea563e770c94a90d254c5548ad3f4a90d653c656685)
(k 7 10 0xb7599f2d51f22de1ac92663f55f8f942d10c9599f22851f6889d2448ca4c50b44ba172f92ccd191b344a9726a8995f8fd3551b688c92e4d513a469634908d5b9fa254d16ac7cee2cd07236c335459a022376548d2ac91f2c5428b306abe58b651ab235088cacc80a1a41d2ac90d57ca328390d95b145ba0e7eae526a9))))
(br 141
(br 51
(k 7 10 0x66a9ea616654d954212ab50bea98887eacc46566b54348696a83a32a99dcfc274915b9fa4f5523f4c518aa9908c5869411fa5493a494a5414a148d4da31f0c962a56101464c5429433f4ad52077a0c7da2ff)
(k 7 11 0x18a508b388d1c285a286c9c668b75488cac4c54f8d10d5a3b341aab72e46ab168ea9508b90be4fb14a98beb517262a32cd88cfc5b87ecf45bc454154854b16421724488954b161a1326a88d3556ea9059a456e265facd68c7c47d6a4b45b98a8cc84215921628510aa18cacd9a27e95a1442b1552334a916e62c7da2ff))
(k 7 12 0x47c9f3445696e7e8f911f7cbf5a220e7ea5449912d111249be5aabf09f83893568f96a96e3e4891f2ad126d17eb24345fa6a8931bc3e90a9f8387cc7c8388924daa33cfc6a8f942a0e9f6297209da3bf5075f8689aa1128527cfc225aa68c7cbf5baa44f8892553f27d0a062aa49584cfc84a7e222dd214363eb5))))))))
(br 97
(br 81
(br 104
(br 66
(k 7 10 0x25c2d8c62968b43a0a9f1273f505a4a1a9192d1e51b4bcbc4ae8e0c68baf92b1ec99a4e8b116f7a6899c1c62952f79d8c949e0abf157a092b266288ae8baf899a5e8b2472b43829e56790ff1b22e0a243532a32b119839f23f4b72a5518aa2e770f)
(k 7 12 0xf746c22e668dcbc3152616c62a2e6625ac57bafc628f74cd430f09f4b9275f949878f749d0f918a1a392f1ee87a2c5f8c518a7b1feae87cac25e9796c6eee12f2f0d5529430f9d90c34abe55cf746d3e08b5b92eafccd1b9788a9aa8b1263f8fa4b5124ed5c549512a676f75f890a94979254ad0e829059da861f610eeaf894a0a932522960b2d4f92906945840a2c7b50d1d7e06b225aa8b26653a861f4b))
(br 124
(br 157
(k 6 9 0xf24e86a8d34b459ee7f13a0ea3f98a6aa2e962e47f2a4c57bafc8c9fa23a85358a123a8531862b54fd9587eab47eae4839fa42b1456921628898cb55170f)
(br 136
(k 4 5 0x21e567f12b43a7c93a8e19454b169abf)
(k 7 12 0xf2ad14a3aae452a4ab10631f56216e89648c916d5a116792569713e5b629191ef25112c90fad512b31835aa5922dab4a589ec2656c5aba1427d8a54887cac8b438368ee7b0ff3b8ff4fd2ca59275f8b5c9d3387a2c5f9fe55e1f2ba687f2dca908b4490954b165293031c3ca6a52bf3d8a4b54a5b142fc4f64243a9b0f6a9e47ea7462c265617e5352987b545352987b1516a1)))
(br 134
(k 7 10 0x127649732513a214c58492743d172f24e21e4690f2dab45cafe4a1ec16cbf93a1e8b97d245c91a172bf1925cc3d6e4bcbf43d8a49487cbc87a2b1b54cec45a5e25d2f8d90517f4d9389f29a9dafdef11)
(br 144
(k 7 12 0x24e7bd7c3f696ff07ed2dfe57e4e222b53543ab15eebf29a3152605bd356a890895ac64ad0c9a6b1676233152d4c550c3c6496a1c4fd568c92228962a7c3debe46cf74f92d22cf75f92b0d596d2c2d8b0d34a14bc6dfe22c6abdc508899dc6e1ea9)
(k 7 11 0x9d18b05172224711d46d62c245a99262a1464889628314fd349b5732d16a192a5c8c3189338afd5a1a484a258a0c63f9fa7907da8a12975cd242128962973110fdaf91525c6aa23090498d757afc1d3e0c925a5d232231b9788522c62a5f0910a4cd17075f8a6a974920e918d546c25eef33a6cb5fe2a245a12930ad5a90991912852a229a8945a364a52384a861ea9)))))
(br 75
(br 126
(k 7 11 0xa927c0ee75549c5010bf295f210a8b2953e2232b20e8b20f1b2562e99d52c50934586297414249b14bb2b5487127e8d84b95975660c5274bb2b26621d268b21e18b3f274bb3b7cae4286568d91b12749a2ce2284f61268b46c8da153ed110a50850c6c628591a5428b90842902430911c632525425cccc8c9727f5985b29a1fe2210c7f9dc6c3aa2c508a13a99d52b5)
(br 141
(k 6 9 0xb327696aa496b44869a27b18a0775cc461a8f1218c90d5899227d0d6282af4d4ee326493c3d9e5a285)
(br 136
(k 7 9 0xf921a3e6328514207f7ccfc5fbde1a7b11622d1e49c8ca4ef93dae45482260b0d9393f4ae32b517e3e4a99f818c873f08f25cce5613b9fbe4f64147c8b54291f330ba318b52a50e82cfc2157e2fe7643bdd16c5)
(k 7 12 0x5898af92770d0b59f93f548b9315f24fc1bd4af71ee85688548856290c1c5263149733958b92c4276f750b1487896a76a57bb44f609392a0a7102764a82ae4929253aaa4e22950ad10a94987b9ec4ad5254c87cedf2715090ac513b54ad51707))))
(br 84
(br 69
(br 91
(k 7 11 0x1373fd7c25b4d4466ebf4bc9683bafd4b22a9487fa6cde92ff1ff1b0a5224ea94a5e41c3ba94f916a2d4854b4de89af842a22893e57f270ff24c689132d10d3b9133ba587f25aff4466e2965a90b4d11235a5a751a33b4189d214449d43886344ad57f3f057418e22e4d13594b4bc7fa5ea6ccc86915568a5455a21bc6b15d133b4283891a1aca2ad225270f)
(br 106
(k 7 10 0x9687f7bd7c969eeff08cbe6770f0ffb88ffa6abe4751143cfc9382fa24d1878a517c2fa267f2f1423e58a2cc43e76f95685d21f6514af76893b4442890f3a9ac7f92d3a897d252daf88cc3e765d4499c8c98a4acb35089dacd5a44488cfd1213d0d35d87ceda31b24e46cf70e3274f9fe51c2fceca684f9da0e7e2d496bf43897b4acdf2716af7af84f4b6a7a599489321c9993d158ccee1f07)
(br 86
(k 7 13 0x4fd0f2527e28d347f8f9378f943d0c1462b2f22a10ea6c652983831c54f9b2a843dd0f5990f7e8a39ee498ee512245050e94ace8649c86a133f29a94c3e5e0de2dccd0f252b51274fd3e5abf60f49090c5442be61e4fc92bdc7c97f8a8f912721a1c3cce22b0f10a44cfe5e07fa5cfc59c3e3604f2dcfc6f2667bafc315154991542c3e0f3b20e378b33e66e16a890a1cfd277c92b83b157f11)
(k 7 10 0x274495a2752529d93f96a22c527642529a492921e22b50875a8c57c875314b5838c50faa51d4688f9629742fd8a3154b6512f43c5c98b3f9da2250ad4cefd0bf448f96287d2d49fa1ec505967f2f069b299e2ad17e8891ff2d4440be2bb467e2261f3b8d89da93192be5fa1e7c8bf43e56c52764b527a297116cbf9988acee1e5355924a1f62a5d2669f7eb460e85))))
(br 141
(k 7 10 0xa110e853fc4289ba14869f042a24b35393f08990cb5114ed06166429430f10a4bd3b5088388cfd0e670b73565a294355073f888344ad46cdc5991a9dc3c1f62a21f4d4ed12599bc7f9a227f4d8893f9da0d0a7f13e2cc897f89dace1e43cff29c96a7da22b456cdd2f43c4fa5f118690f10ea10893f93e43c442322bc3d0e43cfd3fcee7e5b)
(k 7 11 0x33cec888679dab4968b34ad3a9f93f33bf416d664fe76d50ff4ecd6b70fd27e7cb54b695c9c0a2b3498a129ca5a4e5608d439ac35696939d9571fb2b04ebf50b3b3f89fa1c932ccfd1669fb545686aa1d3a355075988c91ad525efd08724e33079fcecb70f08524c49cec9fc441dc935683b926ad10ac57c89d94c3fe966768b542530f9dc1cd6f7)))
(br 90
(k 7 11 0x11144a9421ec92267688ab446e321a5fa2258aa11ee459112528ca863646c6290750a228b95a7c3152745814a4ea265e17e89326768b5b8851dcad8d88b2e44796e2e48945a945ca7e230d116112d50e221f196aa74ad9d8a491b9dc648ca249f046cff0f4ed22ad4290909f191725fa941fe369f88894bdc2770f22e664451b7bc6457d3b2e54999bf542b3)
(br 69
(k 7 11 0xc91aad10e20f6d17eae4448892dc2fe76b36a892a3c43e0e711f286adc2ca65495f2fd5c9a4688711f459b45aa1c41f365338f6fd1f286add72166593e416c6f145f2d110f5bb243d8b2be50d28ae55a9304856e2931529292be5faad648712347c91564966fd68a147e9257c817e87a1e3221df2fd688bf1ee5fca446a1daaa1)
(br 104
(k 7 9 0x5993e2cc9f529c459bf43f8a77bb5449dfa4ec7b6a83fab4d57ba4c56859a35aa07ba8a930f7ea842254e276b311a871593a90ea78792724a9394d8c9c446e3264a35ee276810b39d9642969695850c7b87ace76f9224fe85)
(k 7 11 0x95a76354b62e427b54fe0fe93b55eef905696d1b6a8ad24ed57ba7c8ca0e07b7ba4c3e6767f5682ca96a77193295a7f5b90f27657e4a829c43f92b2574906749cee1efd0898793b24cfeb75c84ed127f29a499295090105b498ff199dc3daab3)))))))
(br 89
(br 91
(br 81
(k 7 12 0x276ff27b1f8da0c2152d4f90d172508f9434cb611314edfa2529dd241edf3316aa24215121b4854a99a255726acf42e88b46b463f4b08525a8919a55d929512d6aa84f647d474cd16bf2a623e1326b9e94994d4e9628247e7a94d4e362ba8b20a6ac6c57e2a94929358fd4a60b491aa3588fdde3721436770f)
(br 69
(br 102
(k 6 8 0x42a3f6b1fe2757f3b1fe5fa4c3463f1b222498499febe52e2e0d252a0e763244889346ae43da260a1a434a757f3f)
(k 7 12 0x27f3b47c436770f0929fb1fa5886cee1e772be1fe7e4161e932764ed7ed50831be3e0d6837f91d1a57e129a9a771f8d895119358ee1fcd28d10a1fcff0d235ced1ad10fed50ee6895ac92fe7e0d7254a4948994a6a71f0ad64a4c3f51b8e85d1bc7e8d142a2a6b4686b17268c6cd22b5190d6d16acee1ea9))
(k 7 12 0xa5254a927423e4993353a589524d9a282a49dc6aa14a5a4d3a24c94a74f614a48835a252a6706b33aa43585c9ad263d8892e46a9726b3fa76770f03dced295081eccf3b0ef0d5c8354c6a11ab1106a9a2833fcec379414a53b3384198c68ced293fc7c4a49f9133b3fbfc50812a7f6aa52a147ea61a26a9fe770f5489dcfc44c7c46922253214e9cd9b1b)))
(br 126
(br 139
(k 6 10 0x24c529ab3b2232b096838c9338cd4989da1c5968683a4c8296a464b92259a5f9ee7e8b0b916dfe4b53e5f89d8b93dc7cbf2568f8c92e65a9fa5a8c153689727b9692d9b81125aa657e7b4ee7eaf)
(br 127
(k 7 11 0x13b1265851a1274195c1c4c8cd498b297293838f68b20e13af93567613b4b5923f2822928d3e677074b88724c49a761f33b4cc1d173312b11a344cd7c85b22dab199d8b51265a9548b27625705a49a29d3dc3c324b99691613af99d8c94ee1ea313b8c85a9eca327c2349f4ba657247c838ca27d1221c6f25d5a85648a69328547c4b8974c8a96aceda31b)
(k 7 10 0x2bc8fa8c9fa3f1b11f43e921163fad4979f8a322df225ca36882352f3f0d10a9569a26b42c3c5491b4b946234f945c7d9233441e7e8b20e19d079fa5c3e5494488aab5520ce82a74414ba975c83e6326766c3c55c7b4489e91aad27a46a25922647c9ed721ec354b75768abd273b)))
(br 84
(br 106
(k 6 8 0x10f51e7a838ff8da54438ee57857c8d26ad13b45cfe2466f24d5e0d723878aba770f13383a2c319329dc6dfed1)
(k 7 13 0x1fe8795e49b2443cf72be468b9577f89749b451104b95f25286936888715e9322e9d90f4999c2770f3dd274364ab423e87ced0e1722b593257fa8c1aca56882fd3f43d173b438bf2be2e1732d06b16d2e4b5473b22dfe0ad57b243f88b7f842ced5ed149c1c43d0d41cad6485193221c6f4295ac910a2154a294854cb45ff1b))
(br 140
(br 106
(k 7 11 0x1270f10749a2c4587b3fad41f2894fa8c1fcf62b526af12627e664b49dbfe368789f2fd0f5191704e9fe96919ec9687f13a409326ba5a369f14b918274b7579da4d5ed109ebe4f63e53e968a59d84fccc4f9fea3a49262770f2969d9fc52512a3589171160f68b9f83dcfd2157d1d3113b7fc6d42cd)
(br 104
(k 7 10 0x57c5457a944cc2bd273bb289f8a887a2cbda1e6f1164cd0f9da142bd267b896c5d3e91d2d4b07098a153b528a13fc94a5aa51fe854fc6c3dcf6568f9246cd1fef7428919ed5e21c57c5d4641c4e95e7b25b1b2963dd1742a8d3e2bc9d90a9712e3dd5ead4988524c42a5a9d88549a5ca589f42a8c49835a14c627c7b2aabd3325)
(br 102
(k 6 9 0x7f03fc94b54f887d2457a1f3b528b51ee8da96227b0a3a7e7b7b86d524f91425292eb1117a5a7e0e4ecb1147534c69f8da1445cff4490f3fd62445292568d98ca5c5d3ea3)
(k 7 10 0x2569dab45682dab676970f61ee76889173fc5195e7b9ed32285114fad412e932369f2368796a24d5e7b838929dc9313b4acf992a5c7cabc22e35c46bab54c87cc947fad47fac48a91712e7d929115256a9f12d4453e2768316dfe87a9546b9))))
(br 70
(br 161
(k 7 9 0x8b21e2230524b17579ec3dd6a4595e992924ec2b50aff27a4488756c7d4607b91a774924b1757b242853f292af3d89db552628c4b51b9db55fe2245794b3fc1e2ecd0e2428854c91b43daa1f2856691710e9dc3c3dc8b43c7d46d1)
(br 168
(k 7 11 0x15ec93444999257ab42e55e7b06921e9968992a31423d9462bc579ed73111925c95a689291a305266a69d8851729910ad17fc6c508b128546212a1428e243caf1267112e5a95e995c885276b50d6a48ff9692615a6b24e76971fe8b8ff45e5a10eff9da8c94a4a7b926af64892a7420a934b9c4ad13a9913ea304cc1662264c99289f96a15a307)
(k 7 12 0x2575722c972bc57b244bb4427f572bd92ad1ee4595e66c443453a3349d879163e4c922d5ed50af6488b45c7ba5a9f68a2247c8b2bd0f3fdaaa31261325890b2d4ed2e0ff2d5189f7b86f10aff24d1707)))
(br 161
(br 56
(k 7 11 0x7b46c3dae488898a93075cad47cb344391b7f8bf43c889fcf717216da31f3da8c458f63fc5ad7424aff51be572494a368a643f92a5091b5a88dbfc7b4e87b10f3d932ff21d16d509914e955a922264ad29d162b443c3cbf13b7c8ada4bfd46c908b3dda22667ba1f075c845b559a93)
(k 7 12 0xcd236d108746d7268a8c20ea126294a928966894c1c32a8da225b07445727b2b4688a5255115c95a9312da6a4a1427b5197e2224b60e7b66ac49d893458af3d9234ec9322c4a9074a54243d3f525127b6688ba8c378f649a75a2d5))
(k 7 11 0xb10ffa486f24c9f28c2133f509ee223fc7b4a4f912b428a13da7c50ac60ecd10a214934e8f905592d245788a935691b10a2a67b2169246e5210b317cc1c4194b8ba76a352b444e96a4994a2749516aa515f113d91122a5a93a6922a88a4ab11fe8ba9241e7688a9546b9)))))))
(br 91
(br 141
(k 7 10 0x4592aaf2764c69654c98ced071f1124a98a509534ec9dcc4bbd3506ff12a45844cf6a618aa59dc3c22a5291347578a0a95158f8892e49e912a6b145353e57a0e5e29497a768987c3449c4293b1ee974757931534a6a149d94243482a7d0a2155e83979414c482a774b8f8a9ca49dc1c4bd3b86a961ed1)
(br 69
(br 135
(k 6 11 0x47c4563f3b29a35553ad852a2b2f5361a2bd15294948a5a0abe9798c5292983d4da247c6aabc62972937c8d51214be9b0d14a83a2ad19d9ac578a52363e2e4a5a4829485adcbe1b05)
(k 7 12 0x84cbd5f03e6635f8fccc8f9fe9d815d0a9f9395307f1aea72757a0c9dab683a2a0658ba4c3562f6b4ec255726aa42ff98842a3f531f35b23f6b21b0510a454f98f8f988d1e4ebf06acc51541e764988524d3e0f983cc434a1b475f93b29248676772145ca4dfe0a3c561a17ec5252afb45f32511216a893164223aa9cc5156893d4c5f2fd8f921344a6c3494a2ea68c5255aaf91177c95368c1d5f4b))
(br 61
(br 104
(k 6 12 0x12f10b4747c8f84a5058f8f214b0596a244b60a9527682a157f571175f894d1d5e54d171e52d2be3f4b25e948af9d93b23e57ca6a70f)
(k 7 12 0x2534b0c5449929490f9da540b1ada7c1e50a53612bf9392923e7f92d4257e4b60e95a5c5c5453e2a2b5a7d061dc8ba7e96314a588aa629522289aba9ab93257e3247787c3497a3e15e4fc9d062948ba52951294aa857e29a94d4c254a1318d594dae1e24c7721c22434a54a16aca412a50b5457942c594c5e96f9))
(br 53
(k 7 12 0x55caf15f5f10dabcec7c95222e7cbf4d541d2a1e5a20f249d5d3e1129f20e95112428f2d157d2c45d0a1f290d4c172af329ff174a82e696ff5488512a1a54aaf6891111f88c9c41d6ba5abd3e8315b4ed2a294a9a245351253572778692f5ac2beb75311541cf22948957ceda20999e8d594929add4df30f)
(k 5 9 0x1151fe24b4b5fa1f21107a5c5c5293d23e7fa1e8914a4451f44afeba1e4bfa3aa42fd1fa5a1ed1)))))
(br 79
(br 98
(br 141
(k 6 10 0x1474bca3c448893d17234913474be1a68c148895f290a9484d12d893a0c9751e2228e7fc850d344a942858922429130d3455f4d)
(br 165
(k 6 9 0x4c4d2fd49445e4a93083a4b174984166245df2fd8fa2c22436aa5f224e0f0920a1a307918fd41dfe1ad251121a54afd0ff078bcb468a2e7c868c148bbe64a45e0eaf)
(br 149
(k 6 9 0x25e82d5c8b034a5282cbeaf0925e45a1224725535ee4bd23246f72bf09aba145c962459073e4bf25c56e9293c145f8f94cebf3d84c44a6a0a7b85f92f4d7f844d7c5896cbf8b8a6bde472d)
(k 7 10 0x12d2bc9687d2255eb11297c888a25078bc2424e837c893a52f945e1244421512a6afc68c8dee49c2e4b193d4449e4651d2f49d06af22f0928e9194748e9af7ad9ec4bd5e2250a4cd472d882c9c85112af2b63e50947ed65baf94723f2923244c5c4294a2bd13534187caa4978f7a992f212998637bc46b645c94c9cf7b5a257e8b))))
(br 95
(k 7 12 0x47c6491268a148bc243e6136b125a4a5a2e6221e4c926488a250a141525131184cac569115ca528b15a2262e2b5f2265494256a5248fbe57220a85689c4849ee4c51115a9322e68a1516038ae64a6ad2511959471271712671a5c6434483c5d274589351c49a1451d174452d31927339587516f7f8f98fa6449d268f8c9344b996c5e96fd10a569123a8851d44496c4b9582dae442a2516a9)
(br 92
(br 126
(k 6 8 0x49c7ca2e24e6693a2c7fa4e1e52d4bcaca6a8e54d2f51d2e8891f68c6c7f87b8b91545c8bbe63e41482bfc8387b2926952c5e5a41495a4e928a596c5d274b)
(br 84
(k 5 9 0xad15b1508da24b61b4791c52e0f25b43a2ea507f22cd2b516a41891d2cb675)
(k 7 13 0x52c9689749cac25e561a28bc1e97252571114d2b6a67fc6c21a68d4e0aafa468b89920b1b4953a24c95d7c8325c86c8e9a41d1b1f3110f245d7c2232baf96c888a4c24f723052c34f95892d24e128fa5cc64b482a4c41511869f31f0f62d9270938c9ca68a5bfe5a496928882669707454a56888b29288cac4995f4b7c823a132711141a2d2b52e2f19)))
(k 7 11 0xb6f94a9324648d24293a36fd448418b72708552c64fd688214d544a032702db55123e47c98c4ae9a20f2da5c5ccb1958822f314ca556acd06aa25625a830a148912e919e55a2151f212932d4e2112af21a7ca2e3e517428895792945d26ad468d1236892d4499073e444c5cb646d2ead7e88f90a12e7149ab552c9))))
(br 73
(br 98
(br 69
(k 7 9 0x23e45d5e49c7cabe5f730a51fb318f8fe0d23ca948ba5e8957d7c7ea0e28692be4142f9569fc83abe2f4b08b9e4ad22ea19891722ea12b5f208e434bf2f0f9238349f2651ecbf1744afc4ed1235642109a0a9a52cbe1a0faad10a84cbdf30f)
(br 104
(k 6 9 0x5ccabc8c9742cbc1f34b8bc7c4ac7b8b89da2e45e566922e8996883cec449f23da63173cafc45cf69d81acd248cf67cc5e96af)
(br 84
(k 6 10 0x84c3c4292984cbc424d67fd2c47cff2d91f4b8ffa592f08cd45f2ffab825c6ba99e61f3b08f3fcb63fcd71724625cfe14a3490a7915d5165f098790f29723296a124aa6a0e5b1537ea5dff2b)
(k 7 11 0x10f15f2f3fd1712f324fd8790f588ff43d0a21f2f84cac58a3e2bcbf214b1ab8b187cec45d6222f4b17f1f07d92ac4f2071529e425f19a6a22b1a883dcbc5fc5e126d17e448793251125e89262bf868a0a7b232a6a5ca43397e55d5f3b7c87f87ca63273dafe2e43c8f1fc7fa5e2130f9186a9fb0f7ca9c324899690d4c4853c91121f2f84afe5695))))
(br 95
(k 7 13 0x1124c972fd0d57ba323f5ff214343f65643c4561327458a59c42b531a5bf5fe0718fbdc475315c95a2b4e3510ad35697199dbe424e84a05424a909212a126662529273f512224957c8a5a4ef924e1edfa950634487f3d94b49df28b5c9271f2fd64c5c55c4ae6377838988e2f7a18858c842c64aba4e710f695bf65e2766524e415fb2b07fa59ee2ed1)
(br 92
(br 84
(k 5 6 0x2468791f3fcb6751422890f3fc8f2da543590f23cff2d87fcad2ea5)
(k 7 11 0x15e294ff4b08ac3c8793b233f94b7e849e4a7f07fa5bf62e950f64b92b1ec88a5e9522e4f0d2468892e3fd0f21ead1173d8ff43d167fa192f45e4e04332d44f70ca9d1fe9d98c2d8ffa5a1e8b8c95121e28465a5a744ee3e6321e52893c7c1fdff4b43cca8b0b687917a5a55faf904ee6252df28a93b4bbf63e464fd578afcec4ac7b8bd2c7ba5cfed1))
(k 7 12 0x12a8d44c5c3f512f9119979fad121244852c65f2b111a2a6024488699445a247eb455e07cd0e3e29284c348ebe61e7115f868a8cedf2689275454b515092be2e8d22e454976888ba771d7cbf48484090b23478f925c84c8e3e2134b22c92a132b1ee455173b87aa55ac9))))
(br 127
(br 124
(k 7 12 0x52ca93f4988fd50e3a8556b2447d324ecad3f44a95aa964850a3efd6aafc52d4a5887b2c43f54a4c9635111945498bf5255284ebf592699d88aa97431164549929696fd8f88b3dcb150ae452d332971f29658a84ce47ca12540b73b438b125aa48f90a633c818e4b3b13b92cadeec5)
(k 7 12 0xb93248d16a5cbf452cf60f6a5cb4856492d52b144ed6a14a4cafcc97e83db24a562c842fcc69d8b92fd164a496c1cd50992957e6489509596a9572fd20ec5a5c5c52825a8ba776134a3e6312d9595d724ac8da5641e2eb10d23551f11b9d95c8f98cb6a56290120e950979593b4b60ec50873b91d42ab592a9))
(br 67
(br 98
(k 7 11 0x88cac4aea33b097ac50a8f90f10b51162f79d98c2b62e8d90721e8fa1a21e5b7c98c8395a48c5e7648c7f0f79dc3c29e1e8dcbe56a9117a5842cbe5623e87ab43fcb55112187a3ef79db441f33ba587ba973baf856a949dbe63e978528ad7ccee1e8b)
(k 7 12 0x1a27c8ad1122155af910ad14688fc848b91f4eda247c2da9687cedf2ad7e84be1a713444294543e763e5238fab552c90529fe96869170fe445fb2b22c879ee1173352d0f8c8a5a1e8b0ad1fe9687a75fa16d2f0fd3bc3c7fa8cedf20f74648abf6770f1fc48cf93894b22c4ecedfb1f6888f43c178af2f0ee68c7d52b9))
(br 61
(br 139
(k 7 10 0x2e4c50beb11721f252ae5fa494fd3558b1f0854b46a962a10fd5c8f962c7e967f14244a46a5972688a588552daad162abc968794b64e1a28957868bf43f92d7ed2c5c8ff274c8fd0af6282865290be492a5296d34ff4b0861034d3fc9daabf)
(k 7 11 0x5cbe4d11f21e4f768b14434950952f882ad648a1be5722e5a30f063334c935442b15f2085648856ab15a2af0bf2e5fa3258a264b93248da1245b161a14a5791958b344ec635890913b19212713f532b9056bf676c915118d628495ec57c81fb1f4cae47e94abf082c7c857eb2446e3e25a8da8b1f2768564b15a32f))
(k 6 11 0x68972629632f47c938c52e4c945a575f2bca2a7695a4f2308f528a56293b47d920f993a3d623e4c92c4a55796c112c926699458529324313252d1c7f4ce56bf))))))))))))
(br 101
(br 123
(br 134
(br 103
(k 7 11 0x12b2667912aa30c646cf2af12a629464e895a35660fa59c6d5ec90a6cc632282a9a5f2b848195024ac9c8d12e468494ab144b92b235465048b1473b4a9c592256b326251966514cad430c938384b95637d4cc32ce36254b50758ca766616b4b9573313a9313a46ace56b9)
(br 97
(k 6 9 0x8385ca5c51922f913a5aace675f1075a8c52e48ca7428e872ad118cad6673f031546c95696228c4ea5d7228c971363147518b3b4b9dc28a2d6b2f)
(br 85
(k 7 12 0x6296a63ccc5a98a9dcfc2d4958ee9799a768f048be5662d4c506f838c53252e75133629194d4c551be6a63241b4913897262a5c41d3f418c6b50c57ca8c235623e58ac79dc7ca992e2d4b910a1dcc73cb148a9f25c863649f676af)
(k 7 15 0xc909b31506b10af64862abcbb58d4c5898a3148318ec63149712f1b518b52e4839f2b11627d998234c516a9b58a0c4c5075a8b9be48f877afc1d62163351f2c564a8e768703f9464b89797c9d5a4945f11d24632f904695f31cfe6d9f84d55f325228d17c6f27eaf9fe0e29a97dccad8a9357cced620ad5362b1920e4b92b456a225c5195b1593ced7293))))
(br 124
(br 140
(k 7 11 0x654549795650dff250c72a9252571548ab43295a8e87f986652b5228512f06f28a2d2624d325593352c97c551a24caf18655a8ceab91624984d532b17f8554e33355b346199e28dfe28e5630ccf2ae66c5)
(br 131
(k 6 8 0x2c48d354c54b45c98b3304aac5361922559aab2c66a146872a621c6f31e66ab62c7c5594230d3356899987351875f5897215667a8c33d573330d8b25)
(k 7 11 0xb9334a3156649625c95a04c946b92b5ff4310e7f855e629ed4d56c58fc2419ea3628c514648ac4b92b68612655a34569629b0c333cab27b166624aab0c6355462c42aab5373b1255897231d5b43133438879d8c728c4b88963ccd56c58fc442b64a2c4a7ae4ad1fe9dc7e8613b4a946b10ee468932ad46ad1464eccfa1ae65715)))
(br 99
(br 85
(k 6 8 0x105989128ac7c4d55e8f8a362c1c28d538f919232cd0b38cac44688951b15ff2b2323163e47d1988857119389be0f33)
(k 7 11 0x84d0c26f09a1ad48c8c5466a64244cc6686b109883dd0e32995a9330898ad0d5a07ba1a7f19056c66871558911147159da1c22a1be0e26b079dc94669131958895c54496bf0711a8c91944cbd72930ad2c4b98a85aa64b18c826506b34563e12558c56761aa3555a4fd6273162a31625ca4c24e322dace56ff))
(br 89
(br 140
(k 7 11 0x30cab1322ae568d94621d1b5dbfc1fd2b499862927f26499a4d9e52c7fd252b4551ab91354ac1fc9150d1b43ac5fe12242c7c4d636ff55b34238638d82b8f735a1846c7c1de56ff5580894b942872ae673f050cd686ff6193525284a22446b3332a610ea12443da642ca36b21ecab33cac8882866b377fd0d9eb5)
(k 7 10 0xcf46c4744ab24b17f84aad59f2b11f88a3622acf0852d4ab8dbfe568d0b561852d6b2b09564c5511678a4c551b0892b6931f7fd0c0e329679314c8ab33c46e62c309967a2d122a62663a3db3c83b0d4225683a848f87f8392b46dff2558854d058faac2c484aae568dbfd9a19e41d133d20e8d9162ac83a36cf4acc59335))
(br 144
(k 7 11 0x99284c9105454fe03fa1c6fa1c54ff6aab4263434384cd4dfe2844c9133167882a258654d3350ca9a66a1b3cc38cad4439860a395a22b567b142ad6a21c44aad8a67854d569703dd0d324ed536293b18b2f64cc42ad924ad8acf8293b256cf049a873ba4ac42c4ada1b262a2d46796a58a6c4eca364b15fe95)
(k 6 10 0x1150f60b6bb2d4c651cbc2c4b98a86d28e5e9304ba8e3e18b1f84818a7328ea71f8388f91aa38aaac9f8bb286b51aa234c555a8e62ff14620aa3629760fe9318d7218c5cc151d4556acf))))))
(br 127
(br 99
(br 145
(br 98
(k 7 10 0xa727c559625ca4c41519589735125244858a8c28d0558cc69f5ccb42b53e1223690ab14994f3f05ca4d465690510a92a9b19538a8a4cad21c4952705588469630541d1920ef9559e429c55cf2a34983a90e82ae4ad4f84a9e55624c3caad0521d6309)
(br 92
(k 6 9 0x24abb3fa54a312a82883232871fd7651a642ae7f4a855c92cfd2a7f07982a356251a4c33479254fe4142dac6634fe6a24e329f)
(br 88
(k 7 9 0x4c95a265094aaec7904ca54ad92a033f20a4744cc167a1e44c9541e4fa96c164a1e5634fd5a8d0d54967e264772693b11a870b32aa64ca1aa791153548d4989f3fcfd124fc1573d9fc949fc544cb555b19)
(k 6 9 0x232a3146b31199084dc252a5190909b2ac64f2ad08392b251ab194c884a5566404234e3190e29555b345393625480a128ca444aa25564251f12a44cf484cc42ed0e1c59b192422e90943c0532b5))))
(br 149
(br 89
(k 6 11 0x254b912a4648c9bd6a991094a93d23a8cb35122542350e4a9bd32d5172a8a129f8524b9af9332525b054751a2b42399432aec1948e2dcfe32b124284a3a4863247519468916691d2932546562ab)
(k 7 12 0x1434aa32995a91950c484a2424ea232794c90ed5568a7588ad25484a244ab344f4f64491946b149fa0eb1559cc2ad9a0f24250536a9c4f5122326d2251aab6288d315191194698a891639298b075890512583ac5729318a6a9562b4b90898c836d2cf22d956c598831526b92c44248962aae0ea3))
(br 157
(k 7 12 0x24ab32421e58a5ccc4146499c6963f4c5b185897283062d8d6293156a30916689fa5a8d58972b392c1c56925588a324ab15cc54598b36698a2657213f1ab214186ac8566995a890ad459946d5568b303c994852389fa2a928fd1a3e435885b9cfd8a1955f099329134b1bcaa9306746a8d623343e51a40912c5089316aa3c88318a939fac55719)
(k 6 8 0xa5c7458c54469325c8995a8995687ca65631922a58d2d20d6631452d32b9296ad13221ebeb17c85891966acd152326695a1e42267b0962be5571f))))
(br 93
(br 89
(br 141
(k 6 8 0x262952843790eb906f4693510f195aa64274ad8c898a7b3504f9090e51c6532d51351bd1a10f231bcfeb1)
(k 7 11 0x7f27e8d20c58c841fa92a35726a963150874684084f4cc856a668a313508b238e32143a65aa2446d1fc4c93a489549fa2a0fe559aa3563190871627fafa428e8b528c0ca99274ad6ac84cd26a21c9fa4d2d929aab18ccac415074acf9a8905495019a8b53342aac44cb56324b47f1bc2c4d5838b94c5f35119a0ff075893b351624ec66ae19a58d45350d59099a2447f1069911a8758c667f23))
(br 124
(k 7 10 0x1151322c5061626d15a6322d2613c6351c642328d569622b49912ab12123564263a986f0b92b63a2c4ad8cd2d2625b194846a9625b062994714389933ea61fcc549d2d472b1464a8a32553228d072e5196685194256d2d574fd8a04aa1e6b071634c9574fd0f250939fc6562314952329913228cf248ab5ab23)
(k 7 11 0x284990a167813e623363213e03534cad45a9194e8348b59899b194c898c655ad505b9a44d6369931426636d5988931aa49cc449947070a35ab3c5a8a34698a09e87034a8d1a4d99c17266ce490d85267fa58c59fc8e5695)))
(br 81
(br 141
(k 7 12 0x334c50733c8399e951074a8b798d665b2322e5fa2246d6291f0cf0718acf4aaac0cf0718acf558c52c41c5560953a9125b11fab963a3aacc620cfeb94f8589196acec465624fd4c27cc65b0e229d573193d3fc8d6735132589319a85999f3d494349ab317e8b13544c99eb50b5142d531ace321921f52944a7d8b21)
(br 165
(br 124
(k 7 10 0x12ac910a9a83f9b5422144faaa3c99632b108f8fe794d91d454279171fa188ac7d1d7e8d58cab427e3215a22ceb190c395a3f43aa8750758cdac959438fd54fe23b2b1264fc7d35255157eae40ee671e632256794a44fc7e12c5)
(k 6 10 0x12926a2e5fa0ca534eab92b456b563214d8ccb483a5309628b0b14fd1571d12655c1c62a3acf0e22d536628ad132b52e4ff234acac9884c95a61a2d3619eb51e6322529f628314d598cadfb21))
(k 7 12 0x848b655be47c858be6329088cbe5573b0c5588488da630c66516d724043cc66424644d53e8d11a4d53e324b12353543c7c649aacf162255925c93a13e58cd6127f59835926b9098a3f355c95a711665895a8d1aa64962284929957221343569fc47c5595b3184b143cc65f323)))
(br 141
(k 7 12 0xb118630cfeb9172cd18605caad9eb5131225075a84fd6a89559cd2b2b13d44a626783fad6464f8cd2b4264b7a999eb505d142cf5ab0d172105566a7f3f60a132204998cc85aa2ac829fd620892867a80c14a894255a1c3189ed0c8d55a547e8cf8c8fd8284688d3f59e6f4a93b43a2c568a1828a1143234389ea24b92a2c94a9fd6a1426323a26b1946962ab10e5ba2d9ab3)
(k 6 9 0x6487b2dcfd5ca546495b211195c846542870b995a124de32932dd66cd12b4546794e66c656619e95c6642b5)))))
(br 99
(br 145
(br 88
(k 7 12 0x1262bc5c95a448b29f24cc727102568992ac9f13e932a88f926850ca44b54ad164c7191264f8544fa931053ca7e9a14bafa4c2e60aafa55667f0c64a9565185368a21489b198d3e0c69f1fc829bc29b5f3f905379e526c50a32f89320a31accfe20a93378b198d5e8d)
(br 102
(k 6 8 0x9b2ccaf17257a64254c53795e0ae95314848c53c9c63eab0fa1e52a62895224c518b1f1fd5e135a69fc20cea829e4224b64b47db198d729f)
(k 7 10 0x2329eaacaf0c646499a4f3d2334b3cab4599294255a9505683d95603050bb1fcf6954c857a129555ad42be0a2cd2a5188d15f3fa54a3498b19462b47d2360a630c64b55129b273a89349e0a794fae41ecf21e4955792612ab903ea8d726309557ca53e2bc2be529525251a24a784b97e3e579e556c5)))
(br 157
(k 6 11 0x5aa0c41ac415f3fa54a35c84648da589119c6d2c679af8fc2cebe7f14b2cd63af9bd629326609166c64c51675f378b31c53f0cd3148a15a8cb54338bec5389e63e20c62a8d5eab)
(k 7 9 0xf2b90b9498589e63ea3041cfc790cd9f8f2755cccc53562519664249f0629c4f218aa384c7ea649c589123cb148cacc5a8796291112319669c666ab1624f9460de4151a62ae44246f62ac5262c4588710f2755ca7e672f)))
(br 124
(br 153
(k 7 12 0xfd5092ab312a25556c910e27d2ac511f27719ac89da466f246870f29f9e9193165ead18a09b353f49f9fac5438870deab4aae421b099a9257e884cd5195882ae3efd5c91f04f43cbc7ea529f13ecf62a8c35441ac4c59783fac6464fc22e3262cbd26142c515a21d2ab15b84d4fd4aae59ebb162598b32762ee46b14392318ab127e7eae53e1fc21632915b91f1bc4fa8d56cd)
(br 145
(k 7 12 0x4393eb12b455b14f22c426a62cac635588ca6ab343c7c2c4b9968c5848c5948f29faba8ca28d517345a8a326287f086c519262a8c4c956254c528e8d31ac44a9355ca3213e6362b36ae1aa4c9666f27caba5abc062a1c9f63978d52642b49559a1c9309912aa7ac50f573f95ebb)
(k 7 11 0x4a95a55a5c33c67ae4cd08ab10fd92b250625566af10e678465aacf5984bcbccf49aec928b12e65a97845a4cab8f95e255251574a916c567a8c1729330d2e2be7f1571f05092a6762b3c4993e067a9c7d5667d2d4624c49cbc12ab35cb3d772b)))
(br 134
(br 88
(k 7 14 0x136b5127928be5b8ab2dd6a731334ec167534f882acd6e4153b49d2c49d7c265054fa0c4fc8d3a7f049cec43846d5cc723af83f93631a1c46ace3e26d1921277978a995f3c9fc1e55a633153ea302967f15a3296b192350f3b0939d92ab79f83b8bf192de5ebb03e98ea654d6e2b23ed4d562ac4693a2d5022dd2a8328e762ac4a98c5593e55d5149d45319f646af)
(br 100
(br 81
(k 6 10 0x952e48489f33e367112a25636630956793e2acc316acf27ce22b43f93e67a54c72719e9b1663c867c6caf31a348d95e84867a570214191c244692b1b3187f33c439dcf2c5)
(k 7 10 0x1572720a4a882c953e2469327d5a7f09599adc10e2accf4ac6cce2dcb33fad44a923246955684cea71f4fd564149da46955a85ccd44aa0b27126c54f8829f49513b9fa356697105a999e20d3e59927204632ce7618ccf26a939f646af))
(br 92
(br 74
(k 6 10 0x27c9199eaf2ec5599e4f92627c5599eaf31c9c2469d498b3678b324c51a37594f9fc1fccf579232bd2f33d762ccab13346d665db3d6a8d1332d4af15e4fa8d56246af6783ca8d26c515eb7)
(k 7 11 0x4fa5cbb13eaf16e5589d4991625c91abd3e79099a35163f861cfd6a454b51c499a347f13ec54b93f26a62cbccf5da1c48d76126bba58af16e678cf61a2c9f938872acb730c5a9234eb3c3c8fe9f8dc144bc8b4995622c49c25862b47d08da4e7548aac939158c9e53ea3))
(k 7 10 0x30cab11659a1c5ba544263e57857a12959f84bcbca36182ece2a32559e8116611acf51a4616651a4695247052669f8a322e4e84cbca29905598d5e5d8b58c89f25418d5a465095da1c4be126193ea348899aacbb1225599e91abc2bd560504ce2baae729567a8cf2c5))))
(br 89
(br 154
(br 141
(k 6 11 0x18c668975caac6a96266866ca5052296e25c232cd8f99d575313a578b7122ab20cec1fc634fc8cc31323884e946674492a21cc3508af24aa364855a46a5ab29528ea9c157221caca55aacf)
(br 153
(k 7 11 0x30c465464aa7acf0cf5d88b1873d5a8ab2dc9f1165db3d2a27d46b90954b884a7c92b3d46c91322853d2ec117199e942b54385599e9d2ed2ad50b79d94624d235dac45092e48d0e23e915b95648c872ac2bca53ecd)
(k 7 10 0x67a8c67aec356620ff5f33caf9285dd7ccf2be334b19a5785bb3516162875dcfc33d461726ab3d772b19a1627f19a2c4cd31a7c12a631c48d64b3d462bccf5d823592cf06f27cfe2e446b24d567abc2550e2c5265788d2821dc5b46ae44a932d567aee9723)))
(br 149
(k 6 10 0xf634ae45192a5cb3c66a7c4a89f33d46c927691ac49f897334a34f82d4a5ae52abb28d9e12d3f93e67a8d3f125415623542564ab967aeebe8d12e518975598647e76fd)
(br 159
(k 7 10 0x668953352e9f30c4a99a588fe354b13363347048a0cab66adc334af2527f4f96e16cb712e254b6ab30c45458b563359a3c6c4554b648931fb1f1fdaa355761fd6a0fe8d1aafd2dd2a046a1cfebb5889523e464fea12c44baac3fadd9b3b)
(k 7 10 0x8d3259ea305a9925cbf59eaf1262d492ae59ebb04a6ae7f2529f192cf5187b55c3f99e8d16a6ac655e10eb157c43d5caf0a12548d5a882a3572cf5dc8c7e891a1c9319ab73f894b34949fa66a5c33652a34f85a9ab3b2dc2acae469aafd8f83f96e2e5fa951098c9fa64a8d9f33))))
(br 79
(br 149
(k 7 10 0x24c2d92691ae491ac4cd1728b08925592668c34cd8a48c935684164e79126315873f26a4a99a82bf57297049cc695648895884259351105afc9cfd56849505af9fc4251b9a89ad7e4e6308fc16a61fe8eafbf57232421cab36ac48925a849478d98c6495351d72fd12244ca58aa3)
(br 153
(k 6 10 0x3f50eb92c448892a474d21d625c8b5ae516cd13d4bd8a6684bc2d8e262b0d0f3f3f57297048ca58a58972a3)
(k 7 12 0x31ac4314cd9497297109629624b5095ca9612236ae64e3142458b2794a8c314b93246488962ca54618a5ccb44ab54b619a51ca4336527f0b9314d52d8c551b3e4e1fc64b3e96af07f172fd05c914c91225f33d5e63a98b9044aad8a588635c855b14b12e4bf5301f512ab62b3d461fc14d5e51b3c192cf518cf5798e46067a258a5ca8d871b)))
(k 6 10 0x17651cbc5dc8c3f83fae5462467f5da4c2a6cd49ce648c2663fa99cd2e1726299c1726762d046295c5a99a8d5189737aac4a5466497206933a8d6a48c1fe46b935576cf))))))))
(br 141
(br 89
(br 127
(br 80
(br 104
(k 5 8 0xa51332524ad527a2166a2a64a6a974265770509f948cf42932f71197e853c650acd)
(br 102
(k 7 10 0x214d5172849092e66a712124f6b2949251c48535494a8ea2146429ab3d253259aa3427d7213f3d94bf455a8e0b2d5a69253f4853567e33cb12d42169aa506333e7a15ca733e9ad59087107b67a8c29d5631a149d90e3194e28c8b67b566b19)
(k 7 12 0xf72324b8de9912a388a94288b4c84c97ca90be630d27f11d9aa1d46cf19e7ba0ac3056c64995dac42d92a466422242ea6b1951890c942e8d33d5494d618a91529523246553210ba31a46464a92da8d9ed512e5483fadc994a925828b75885a8994aa0a8b162bb162a38b82ee0afd12e9928e562d45b932950712656a4ec142dd3a5dac45885d5ba8e6ab9)))
(br 143
(br 104
(k 6 10 0x9913e6a99e5b2acf710a6a86a9bcab909eea913e5b8b755b344edfa2ac9f20a8d5689f4281fb252167a6b26af709f7ec1532485aa97)
(k 7 11 0x5b2ad2a0ab4acf5527eb247e8a71c632cd1565484cad6321bcab82899415fab90c9355522829da7a9519a832ad6e2d44ecc6d5276a58c93112a33ea73d0f66acedfb21232116ab4a82daa4cf6a894a5489085354a7448e319668559328b28c51932971465a9a416a469c47b265562ac5891a994b934828f65186d2343fa549d5b96d7335))
(br 150
(k 7 11 0xa92ac92a028caec4482ed2a9998890a64a9928b128d350ac94b4d264e3218cb5416e9192a024485928c112a353cd4489622254b218cb344ad2a2142dd4695988a90b29087ec85527d2420fe51d465695928a980b240fe779285ba8e622a4bb152ab132464a9519057ea5c3d84f94a635196e560fe6916cbb0d22d8b128ccdaacac5899a0c65b51c666ab9)
(br 157
(br 66
(k 6 9 0x2248caa425662809016ab3c50e4a16ea1ce602354b18cb3422a95988a950c66952fd929214c5254f49b27aa980b2426a8d3555233c7b202d590a0a2959ad1)
(br 52
(k 7 9 0x4e9fc4aa0a25d9a7119a5c88d26ca96489b2a562a326228e322351916b355c890a0abb0d69768962990b94061e2429aa8c295527f418952e4d114a4e92acd24ab12dadc9884dce4c90d190aa64a4845916eb12429b808b10a95d88966cd420d52d113225e4a2949d80c8632d5)
(k 6 9 0x1211522a59ed50b11c64a23444ade02404891c4d52c632cd1528084cc94a51524cb56428288ca959ad116e13ab7a0866a2ca33d8cd4144c9bc3359e22cf608a8b5b933354687f2dd62b9)))
(k 6 10 0x2ad533d24ab102ad533d6499e9533498a4a354cd8ccd46487eb264a2dc26d92a9808c3336332108e2d8de4b837aa4971524ba6454b3e4213a4cc65257b852c659ad1)))))
(br 123
(br 103
(k 7 12 0x4a9a2a317299135929353884a4e3314643d87143cd42f89aa364ad1518a316d17cb98cad532a11194d4c913a52b454624a4966b0f0a9c3e6b0d4cabc98899156a9868894d59a25531649395644d51a991312f95ec910d46aa5a2850466669bad61b11)
(k 7 12 0x1a3251922651926da2af08aa0a7f68a1a20ecd15e96b466a2144dc9720d5ed1132264c6b98c90d20a4290d579056688311f4cc345787f50c15a3351062159a2657319a985090a64cd48ca4a494719a83ec662a82b46469f131429521c45090a2163e192852861f3510a5892529d424d49ac3ce3196690f27c2d632995caac2a55a3465a43c4f91987cd50d29a82b450a0b5a7c3622c3))
(br 131
(br 87
(k 7 11 0x2e49aaed470fe6f14a3351a335aa2d46b1fcde1a25cc143f6025cb34f71722e948b982866ca49ac163e19a611724aa0a7f24a4a973350635c8634a59b19a3a7c296d151a0a2859a16a828b53f59b178089a9ec5666a8d044852d3bb996d1a7b9ab357223444932fd26acd08b4cae4a909b3f53254b552acf)
(br 143
(br 103
(k 6 9 0x8d5c9aa3f54b5aa1c324acb55521168d2a4fd5aa549a8b93f45ccd56b0521a4aa024950106787a55924950168a8c4a97228464a3271252449929511a4fae66acd)
(br 91
(k 6 10 0x16216e0ab91aa2e4d5438a09225c9aa7f4a93b1cd62a905b4a89da561a54d7252c9dc3da2a31564a9169a88b344ca09aab22c2d956d11724a93b51c9f2dcd522cd)
(k 7 10 0xcd1aafd2b25caa44aa4a668b15ccd48c9522a5930d19a33632264284a366ca47e9599ac16a69f0714049533858895a999d525644ed2a92cd4fd4b9a22a4b511a7e9529512f052c5722c4b912e33a446a8e34710a6a916214714b85ccd4ab96a48c648c89164972fd33d4d9aab)))
(br 80
(k 7 10 0x16282b0cb70cd689bc5b838973356192327a8ccee665dc3c918d50a349572b18b84aaa4d10692c62ab95b9fc23347669474b8b92d4fe9f2022a52a15954a55aa415a24d43f9525b9592666a9525a5ba6b055c929203092e5434644a9199282d98c5da34715ccd59acf)
(br 150
(k 6 10 0xc9146d10f658ae62e45c254b98bd3d6e7f09a90a45d2aa36494722e7f5c9356685bb3442a2e4d646a368a7c958a51a50568a020d2cd12b42b252a0b74ec149516e9ab3572cf)
(br 157
(k 7 11 0x68a5c929722e61a415a27f0a9152bb4394b16d6e414b110a870b154adcff3f0cd344de0d2a93556e465351aa4a8fd5c8b986cf49aa32cd9990d2025ca1c689724e93535552b73f93521a4d5626a93534a1d770f0b921454c350e24a80b2452a2a9287b0f67f42b45461526716a4f559505530d1524d5926aa152a19c48cc5250b922cd59acf)
(k 6 10 0x9ea02929a24659b4719a27ccd68c8c4aa4a4c5254659aab0a958b0c869a2808a93252a1a27ea6ac992864cd59acf))))))
(br 157
(br 140
(k 7 12 0xfec326a52937428a3264ad5dac45d9621f4651462a4bb43db5379a85493a52adc3e8ca568eebb90b5430ca527ad590886a94d551b442156212eb1294a16a86ac04469aa715592134438cd56ecd0da688b134447eb30d528871470d5a82748ab79aae428e6a28d4a21d724d59a21d210a13db3480a8d6a132549433519a71243371a290c05aacf)
(br 134
(k 6 9 0x132d116234882b4468b3d3212a8d5cd4467959618c3588996884aa8d925ccd42d50e678d12b290b3d325687f344cf42aa464972112414eeb94e8a50cf34a54852b552b7)
(k 7 12 0xd567883448cd26ac91aa324b7354a990b3d2b3d1922de42ad20a2dc9f871aa9ec5b90e5851a5853d2d42d85bb4a24f6fd9aae49a9fa5b99e0f66ac866e0f73516f055cb44215a22dc4d96e19e7b16291a1c5c66b46725b466d56522144cb567a1a2649862456230d6b4314a5aaa44f50a4a94ab729a9e93d5bb564301)))
(br 139
(k 6 12 0x6898c06897e6aa3678b93f9ed650d594c05251aa434ca538a1c8d251470d6784cb44c933433e729ac343351a6ac04c64345cc9521099689730528692b34f6af0cf3d9aa5895a0f658d357311)
(br 145
(k 6 9 0x2a53519ed1172688c39a952a1172669a2324999a8cd344de26ca91326acd4d167abc92a8248454cf542334d14846f242264d59fb3d5f010d16789e952992829a8999eb3d5f0d)
(br 103
(br 169
(br 143
(k 7 10 0x12510a344b9469fb3d08a354112d553c64fd9eca432536254a31464ab555225439b34a35bd044c91966844ca5196a9722e4d5485523342e4f667172669f4d517294a42a9b18a90cd8ca1a2a5a2710996a90d46a9c28499324a99ea1a950f614226a2caf46ae6b335)
(k 6 10 0x27b0d21b2b054c759325165928175aa5aa8ccd8c8465093d8849ec8b3508d2125c9ee6b051aa0cecd9ad5e56a1192549722a5a24e53d1925c95335868b9b55654a632af))
(k 7 14 0x90a1a9aabc4f53f94a6aa0c7c8cc444fd3550a3e46622414669018292b3f2332b20b0d1a25c99a434b93446899a5aa8495ac8b9334fa34466a84956acd6e6544fd10a494b95792b4954335b19ec4aa0a66854b54cd5092904ab56c73519b418faac35542232b52e622c3))
(k 7 13 0xb11ad5b4cca72e4d1334425294659aa11fa3f56a355524f5254d50a294d548505689192d4a920afd5c8771bc9719c4692a50b549a89b64a328566c7c47ca71fa54a567a29e32465731126a0ab669a2a79ea4a4d529508cd889352424a8911727366aac1a2a99aa64548a93252a324d1518911aa8966ca63eb724a24b4d21cfe232b15393316282d4d422c47f29c415fab90a96a96a58c6622c3))))))))
(br 97
(br 104
(br 150
(k 6 8 0x31a4655a3ca3a46948629dd569f07d29556acb3c27d4628480a259e33d770512551a0a33c4892351a7e0ef7)
(br 157
(k 7 10 0xbb28c51a5ca51aa51b3c5b95233d4628ca942c34315463155241490a8d4b010aca857623c62a0a17e6a42c3c28442d6516cf51c1c24a976a9392250a5c8a15d887a2c9b56820d0b0d21e4b90f45c1d524348799e5f0ee3fae467c9546f7)
(k 7 11 0x274bb177191524152e4857725054a53255d93f48d4e0f29723292a8d9f0f17633d470714e4a453936d55497643c928becf51bdc6784bc94cf17426d524b9e5fe1fca724acf8788ca9c67a6c1c63292a6e4554e1dc63144cf4daa487a8dee2b264a8e0a85)))
(br 134
(k 7 11 0x4eac4b5192a319220c8399e715a843e0e9d28d728b10f7b8835b9072e4299f438a6d46a90a33dd592056a588b128c17d465896d2458b0f1165593629506f754a1428ca95a89728c8c952bb588a32ed7267833d8b3916a8929e8aa0e67aa42c54656ae5ee770adad4a944844a14b90918c8e244972b50fe9793ec54b85d96a5c9522a4ff4f08b82cbca68b982a7d4a2a444952c52e59f11)
(br 84
(br 149
(k 6 9 0x12f4d2ec28daacf12567a149292921c67a8d43070a36784ba8c51b3c33c51d3556484b128d2f250972ad46b97fcb49f8a5172b514a448a74bb169a18a5b54244b559f11)
(br 144
(k 6 9 0x1430f14212e64d34cf96bfc29467a844b838d954a3559f3b87829d2e3559ea1147a699f2d7fc6450826d8b2d2ddff01)
(br 154
(k 7 12 0x678cf4d86d25c22deecf50c3c3b93609b6787726e46a350bfc42858a146a942971aacf8785f2247b85f33c1c59f6551a8467cb5ff190718c89b28c870b65f628378b1559f49b929593dc7f99ea3508b117222c572ee7a17cb9519627bc3cac9ee51b3e764643fce233ca32fb14286ff51ae65b07)
(k 6 10 0xd54bc8514b2c6ab3b19e354853c8fd2d4d52150e58c445893d50c943c9622c64aff092aad0a439622c67707))))
(k 7 11 0x14a2256a698ca2219f190cf8cb5452b15430f20233daa33e3296bfc8c84db264a4950516b35838c546464cd5ee26ab93549090520b07ab8429ab357bad54232451d46c52e45382aceea35cbfc05f51c1d8a28c51cac8296751d5b51c1d73351426485285b3248951bfd8b2196a229f))))
(br 81
(br 104
(br 135
(br 103
(k 7 11 0x12ab721ac510d49480ced6e8504894a254d242d4c29d0a214911a52a52a2d6e4d52905745ced8b1f07f2f92a9298a10a7b1253d974895ba84496829ea6a4943ca54488895594ac510a62b26a64e50d4962e0fe3ca542254a16cd2c510142b2516af)
(k 7 9 0x46c8ca51726494a142bb2e432536af918b92be2e7b1524d572224a562866b154218c52912c5578c9314244a52bd0c316d283cee3eab1418f88ca1b3b0d6436b6af2820ef779d822d0529a9c7d4a24b1f4d5292524a6a620cb9869539acee0eb7))
(br 123
(k 5 7 0xc53243155f2315e2bc64c158a455052bc82c7d729f09588d31a857617c9513e31c8d5ecf)
(br 103
(k 7 11 0x2469d96e820694296d3e2543e94a4491f4ed1a5b079aca8556c509a9ec4aa4a8d50aec4588d2d8912348912da5a54d254d4b16d0a45c92d4d42b710a528fa508a105b3da441ee2e29645a993e892158a272791052aaf)
(br 79
(k 6 11 0x172558d2428b707f34ae62e26ab906954b16472d2c64b95620b414d54b2ac62a5ea71f0b7316c63c9924195620b4b20a8313a4d4fa4a98aaba988326a6b2967f8b86302fa448935b1646af)
(k 7 11 0x122c962abc2151a1727f3d87b57c5c12a5cd04772851e2821dea6b912a5092e3bb1432438992c5a997e3e044916a6a0bf4256a6334a5254d66312a5049544b155eab12d11754c20972528d33b41d3cfe125a58a11dd57538f82258a5290a7b14a4a8891a4c942d0420cfe2ae3e35d4d5eb7)))))
(br 134
(br 135
(k 7 11 0xa92c41dca5388fe4647f2a50e55ae48f95ec914a48c3b9173b43852c7c4aabc57c8d170a9528b15cced56c51722bc5ccec8eadb5b44847e7297a76c523eb9528634d4af1064a88b1dd722e5533b83adc548af109a9c7c45ced122646910a8faa52a47c57cd5921530929454e824bd535792a47d522a44f6828b9d9a58acf)
(br 123
(k 7 12 0x3244bb1422d8a47d720f24491654b14c911f2c58a54ae6768715e0c6b147d7229a2a54a832a62e4a588a5d8a9f22231483a2aa99d85cc453e2b252b144fae63e0f2c557aac2a512264428d2a94a99227c64a542ad0a34aa58acf)
(br 87
(k 6 11 0x1925c98c6487b62c5c14747cea4a98d722248b079226829562aac0c22e9fc4a9353a98d7251d232951762a7c48912254f220c896483b9067513a2da5572b712a225922243ca558acf)
(k 7 11 0xa991959a3a7c27d562a56acf1925c869ae91a10a8d24a5cac51e25454b1454b259f3b172282a9628459c4632a431952c90792a676564a9a3b155623254ae45594ac50632a4695c8851a4a562d4d3e1067f1533b156135722a45493593535b85492ab50b62255627d4154b159f1f))))
(br 139
(br 131
(br 87
(k 6 9 0x192fd1928d172b726a4ab147e93627d925b895629ac4f92a27d72649fc495422856a2535b11b0114244cd58a26ac54f92516a64c050233422b152acf)
(k 7 12 0x131494952a434885468a958a3c629723250a2dcb53145bae454b24d22d4c931462a151a40492aa562ff1924056a2a58a18a5a992952a4d2cf0955b827d6e956496233c589121a48564a7c2ace2252ff27cb664a54678ab5885b4faa58a27cb11fe4192a5482393c7f4f9a5732d0b131458ae4fe19a8d2c51e15654b143dae4b17f9014949510184a62b5159425564a52a54b159ea1))
(br 128
(k 7 11 0x1212e44d89b58a045c8648b73133d6e9524a5299ea90b52dd12243436789b408b52dd2a4752554a144da865b98a1ab43152c59086aadc2556e54962b9152c57f9dc629021529dc9529918b512ab910ac5988b74486296a6516a8926d9ea10b5316423f54332444936cf40943224a533d2aaf)
(k 7 11 0x5351507b3fe52849094a58acf0c95642a59ea762862aaca55ccb4314b9528c50f654ae69a2d45492ac567c446495a62899354c51aac94a9720ea48d4a4a86d2556eb91925c83cd64b910ac94ab165a16eb50ee3ca1294b14b950cc42c57218a648691dcb15ca0cab29aa7c8e7619227c955c91554a0ca7a56ab0b94a98a54c8e5a153430cd2e52a3d94a2049567abe1f25)))
(br 144
(br 127
(k 7 12 0x9f8c91f404a11428fc64952021a4a18ca56a967ad44c5fa19ed54d90116b19548fd2a542bb2027eb242259a928cd356024eca6c04389414ac954a47d9e142d511216d2ac998adc5299e508a533cf22aca5448b28b62ad0b3164889262529131f1621072d449dc64a153e13f1f192558854fd345893b8cc8c92a3221c4b98cab8f84b9571f95b3c464a6c94ee13697276832aca0a765b8fa9552c5)
(k 7 11 0x95b3cc911f5599e8b24a9f62c1422e323148b808528f71997862aa64619a7146464aa4448892a54a5348ca967691b15560cd80a244e52a928952a6028ca956e2d5251538fcd46a96a64864cf49ba9d0d2b03ca6ea65b656c50a12249ba1892a148ca84648a55a98b1fa98c92d44954ab6b1656a9101648b6a8701277195a850d3b438ea910f246512a562a2d9f0f))
(br 149
(br 79
(k 7 11 0x569070d288b3d2ab51122155a47c38cb52ac9082a531f4b60e21294a22a9b68156ff54cb64a08564aad2ac50632a47eb352e15d092954d4c6330fd563fc83a0b5920ea92d8558194a5a6a0a97348630fd2a4f373177a6d8cb6ff96a22b9)
(br 84
(k 7 10 0x83a9e16d83b14a0ae63e18a5cc7ca118a5cc461eab0a0ae4c55580d2a55ccb69a15c6498c6498a5c91a58aae0eff042a559209ec263e88a2488a5454e128e853a0453a1cd2a15a9252524a4d24bc6984a84a0a52465fe87c7c5852529dff2d0a79ec458acf)
(k 7 10 0x47838b24a3ae451e0ec58f8649c48d084d05298fa22c587aac4a58a2e4c94a4991415c9922341d63e42d058aab98831ae49923ec9172648e250c0ea778fd058a18b1f2851aab83bfc43d42889aa2628e8e2856487f21e6326234c7c38a5243d32a14456a1568521e690ab41d0f94a8444c4434b258acf)))
(br 79
(k 7 11 0x3144658a334c512e1d4653b8b616e2ab9968cd262c522a349154c4b6b98fbfc232af22418d5e5ba559a23e96a55921c46916c4a52e558d22dc7caf04a52e55d4e3e2555b9694d2c4893255e5f628ff5847ec7ca3a467eabd7307)
(k 7 12 0x55b14b9286462859f0f03bb14b9918a167bfc276ab2dc5a9aacf8785ab3c50aec13b91a1d625599ec52e5ff1921e7fa2a0b655b146496a1d47d62c3d9f1f21e23462ac6762770f0fa504b12f9925cc7d562770f1731f5b82c556c52e5fe0854ab2416c8ac50b5a9a859f07)))))))
(br 93
(br 80
(br 104
(k 7 12 0x43cfd20e4961f2320f170750be5d13190bde6a11af79290782841d1b056687f3f458cf691a0f354abfc549254697318a8cc8cf648e1e18b2312b432b26692a8d83aac4c5253987b1b506106399b61e11b051069583adc31a4605d29a469987905246958388f265eecf)
(k 7 14 0x4c8c6ff21e18dfeab0b52e4c6cf1fe2028c85a94b1966bfd323155610fa1a32b5678ab33c4f533353f43fcf655b144194320e1eb74ac842360a6698a20ecd19ab54c879334b552899b34b56790510184ac4a191a264c64a5fa29536cd315024c41725a98c31d0d327e96e6524a774ac15eaba18c526343918b92d49d41c1d2b1720e41d8a5b88f11e5bad59ea9))
(br 87
(br 104
(k 7 11 0x1171363d86f26c83a1e43e5f3531c8c41e2e4852318af73db544b8254c699356460cd9a98cfd3147ed042a4fd2452ad583aac264912544892a8383adc26d52355222e43de6a7d107404fd3dcfad54c8d52a49b3f53a11d54d321e4265faab6a9cc5b87b953356a98d2acf)
(k 7 11 0xb724612aa55b99f0f19e3de321aa58d0cb733c6a99f2383cd44655612a46506a55b86aa559e918c57bc8417262aac29562b7418629eccf0f66796f0fa9919264588cf4692ab931456a0ea991c342b6864344e60343528d5286b96784ab543b93656a9f254364606348aac7e9aa2869158a0c4a9621ec4d5626348c8e0f17))
(br 136
(k 5 7 0xd54bcb12b22a438a5556172a58b8b967cac31446506a59799f0d)
(br 150
(k 6 11 0x33ca57eae46ac847e99e3141728383ccc5cbf62e354b190a5448501243194adfe4ac3f5731783aa44c8839faa9678a95bb44549a290866962628ab2c5731716e5588d3559ea919e5b8cf55b460e77)
(br 52
(k 7 11 0xa5041bfe322949d26e02d51feb50c6a18d54d9fa2628343d6e952d25c8418d54da566229431a4618d21a187fa94b141a54485aa58a6e0213626d2b23095589728383c5c20dfe33c4fd219192116b3f41bfe3212b2333ca5316020956a9625aa0c589231626aa0d0e12a835bcd420e4b1783aa45652a10741add3220e990a691b3c22b4f41add52d1)
(k 7 11 0x5a87b688713f57241cfd54b3c54ac426d9ed52dc43d5634466ae59e14a484f754b3c4d454c861eaba194c3453f8390d34452aa468953010f2548792a61a1e46a962a983a561e6310f4388d5590f3d8d12e4a97e8589fc1e4952a5633f12a58858c1d5215301243194354b0f5b89f9a3070a1c84d1808b6aa4d18cc3daa83))))))
(br 123
(br 134
(k 7 10 0x8f8a587d4c3cd64b52bc4f95e13f074293b4788f52aa426a99a984cd4c49cc53da0d5ec90914ce22283538f8a0c7c8f93f115a88f5495eb913b444e2222a94a8b52bc54c9f429112674138aa58a64827e67112bd72cf)
(k 7 10 0x4a92950a0e28632cd08f98d2a38a62c92322848932464a545a9c60ec51920fa87c951919e5b646a9c1d8aa905c98b050e24ac3ea625acf43c152c5152b996bfe672b24a8c99221e67d4c9f112648d53ca544651eb5106928d54aabc678f20ff41c651e494a56aaa58b21))
(br 127
(br 104
(k 5 10 0x25c266973592167d0411aa922c3394acda192127a2e4132979a9dd9a8d27e671f19aa1)
(br 84
(k 6 10 0x27e95914b6a3b219ea549591f09f2c60e67a164a47c4fe0e67a1602c90677e92d2851e1066723e8b5bae44adfa1dd1e428854f839a1562c5)
(k 7 10 0x2d49288d80b34b128408980a15925c899a8450a332166a2c5a9623365a1ecb142853e4a3160ecd508b726c5bb34c90638f99a224774bb164204ba6d9212e635c8566669762cb419a5ad04c619a3f52ec539c7e56952422e66a12ec526ab99685c890c7d8a973b8495fac9202668630e2534bb150a2c442b15429f)))
(br 135
(br 104
(k 7 13 0x18a6aaa49d22c91972972664d4999ab59678d507783917439d8732b25ca5c9d0949324a93b073992ecd095319162dcd53987eb24c54b84892a731fa4ca5d9a4da9c7c929064a98a66a849195348cae45c4960eadd4c133254d8995498a6ac8cd624a5c92a31d4c255ab230d53ca0a4945bd051d3552b436789dd0c1aa4ca54b9398a7c944a4795b9296a9329531d4e3eaf)
(br 84
(br 103
(k 6 9 0x2327318a6a88f90a314b957d4c3250a6ac8cd73d06adb51d1aa5aa1b59319254a483cd486d64429aa229933d39a542152a21a8fa8695a556a628c5465ab21)
(k 7 11 0xa113583a548916a3888f9f64a80810b5383c7d2ac914247d5e52d21a08a51219dd0c4a89538839c1c4aa250b5315e42a7688c8cae246af4441ce0e44a156225c8927b6d12a25695a5c2449519a5a42a56ab144466613522d4c838f88ba468f2dcd6b9))
(br 134
(k 6 10 0x12ec5266458534bae44a98a850b92c666224950834684b9dce25bae4c912a2152ec5a9c7c678c90953c90942b14235325bae6a633c42b1646af)
(k 7 12 0x1aa56adcc92761f56d0f244a96a6c50206b667abe4a10290cec286cf40abe031723e33c71a184cb348fb253615f1f09966a0c0f644cfca5a98893259f435b94315e429ab5348d8a18a6699e5c922af143244a1c867657c062e19f53135649724247e9ab29628b52e4429aac567c7c23572628d567c465695))))
(br 87
(br 104
(k 6 9 0x244565fa2de824f879504916aa5450d721ed8a2d819eb99a98c41add2203eb266aa0d4c33d73437ec142653ea98950d69f1325c9edfacd)
(k 7 11 0xb91fac51aca098a6aa54b10912d45cbf4488b97e9f4284be418914ab56a61ac31b3e463542d9fa62891315aa9518ab154cd4669724a448c9462c8c62a024ad0e8e40495314d6192629355cc14494b97eb3448a559f170955c8549f44d6b6918838fae522414b12556b0d))
(br 143
(k 7 11 0x334e66785aa2c5acac5ca34d52c5521592e4e695335a343095678274cd67d666a2b33f1630d346773317208a95629623550d2a4955a8452544d4e2d1668d13353a314b91012e60ab51a2cd458cd252b50b12556b0d05cbf59ad10fd3c8b92d442b252a31562a933879244a92e442b245c831a55933d071628916489ea832b5cc1495836ae61a54ac425295958c568b352f53)
(k 7 11 0x3452f4f045b3433ac6673f0cecf19e266c512e2dae53e33e56172a93345b8b8cf1524e94f27cb6954144693ecd68cb422e952a592668a92c412548ac552c93351e255011532525c588974ab1492a02628c94ab353e2a4549e50518a1cd6a45c7364a544f839b252acd67a14095acb1467ae5522e48f1cc5b13e67cac958e6488b9246667ec5c47b459aa1))))))))))
(br 97
(br 123
(br 157
(br 131
(br 99
(k 6 10 0x146b11725a88b56897a1e93529c40d244b454a4956226268db455d2525568ad5ca340d70f5186f4990d49556a921e9b)
(br 104
(k 6 9 0xc51aa21e6f388f942a94628c52355abb0b9468850de5f88b67a4ce29d062a6a5f87871116c56788524a7124ac55fa8c26a42b25462343ba1c931aa835d82fc8f2545494c3d16a9)
(k 7 12 0x1294b51518ac907121ed55098a3549391e4b3524e136bfa4892ce428cfb490bb469367758939123596282d4a33bc9d9229456ad4bb28c0de8d5684e93ce28b5c85ad24c5454a490622c6f5c8912d46d38993270a4c9d3323c95530d1524d50d5895a2a42450f54a8488ab5aa1c454a1f236290f4b44b9461bd17275c8b101c4da9d28d7e2e59f2713a679629b0bf33c8ea91365d91653d3f2fd2e51b164af9)))
(br 134
(k 7 9 0x7c91262ac4b525ea924e2256a2fd2f629ec93a4a49e222231d0ff2724f25b58f626c1bd172731445a2aa997ab4a78b95f8d167a1e33e4e2fc62b3c67c9e222be7f1a2cf1525cafe4a1a48aa3467c9c489252e62aa90ee33ebe1dd2e87b165ea3)
(k 7 10 0x6283ca6cc556c84136ad638ad68c543e4a10cf4daa5aa31c3f87f93be452572a95685694727106508530fcee122772e55a1e4639b48551aa5a231c94946d182850d5a5cb1ca1a4e10a3da5c5fa8d8af90508e2d52b5f218a5a5aa56c846797ef923aa62325)))
(br 145
(br 131
(k 7 12 0x2d42da871ab2933d3633c9f1dca155976a91365261e2d59eb309155936524b914242b161e1726289eaa4916aaad3ef917643c4495a9f5590f27d36c712d5490533d4628d0f3d87731d0f15250b3d76d1)
(br 146
(k 7 10 0x56acc0ee55b5424c875dab67e43cd59aaa48c8a96a82349b3b90b4956856aed72c72ae8c83fae413ea14db542a67e1fe92ad8a8bb2ae3167eab88be431c9128c518d528d76a90ff33e929b8a9492a426e5254a861e28e0ad1)
(k 7 10 0x18f09050b149b215a3050f9848b3292c70939790ad182ab41566295af931e12d50ee4d93e6898e9c884b144dc5484ad4a695622a7d15309a4a141a34db293f4be2a9327e2929b7f8a922ad197a855a2ec5aacc2ad6ac713f55be62319)))
(br 131
(br 85
(k 6 8 0x9f33c5c8e292cb44364e21b4718a58cd6321f44d5527cb164a850a92764a13b25ab8a94d4495aaf948a84428b392854c942a4dea55c92717238c656a0e2a96a85c8e30d24a38be58b11)
(k 7 12 0x14d88a7c17b97d25254b4568a95296a62c469a4bc88c3c2d4b94b8a4a22a987dad0e2845496a71222a4ab65235462a8c0e2a19aa1ab5085a4a2256cde2157ea967a2c354ad7c838c45524f9254a421d5a9288738dae1e0ea94cd50d5f896aa487b1ca4c365e28c54b559e9b))
(k 7 13 0x9b67a731925f0d17231cd18794986c943e64a5261e848a52865264ab33e63225f4986ab492a122a61ed50f9628b333d6a08528d8af94d8f92947cb143898e59ad5562c4ad314b308b25e9b2ac2ac429469b62b3e422ae7ea915a2b572c713f4593618a9f558b909b54946c567be64a4bc558cf2ad52c50872ae3233cab54ad44d87e4381fa4556ad0549734d5f8b567a8e1b11))))
(br 131
(br 157
(br 99
(br 88
(k 7 10 0x4b421553110449926746859a15530d067469521572723451aa4fb251764996617c929f54620c5296b494951e1566b0fa4527eb342c645191e2442aa3c4794655a163215f338f26b2ed1aad04fd2f9391b5b0aa46a4cf60833ec6447a3576b9)
(k 7 12 0xab10a6aaa46a88954ad423c5faf9498790f16c92b24f2ad15ab90f24488b6890d2248ca1a715a816daa890e2972923264a25c4f38a6c27a0d520de4dccc2930f4d84d479ac87aed5a24c5483ba94a93caed732f24e4a4e2648c95a83c91ec90f22ed16d156845ab445a9452aec49cfd52a4d730511e25e5e2161e1a2a910aad64824ebe8f12f2f14a2ecd21f48f49c3d72a3))
(br 93
(k 7 11 0x172cf05f22a875cc3c1728728d9e2749ea2e1f35083232b5979633f119628234b716b199f9dd6224c11ab19f9dd724bccf25e58cfc38c3d530d13f27b0f5693d28d8a041cd4e2a90fd9aa74ad21ea35c8b91432521ea523292ab562f913326b570b648cfe324d61e15250a0c92cfc971430f9788f12f2f15227b3c1a6570f5190f23446946b926aaca52a10b2235724fd0f3cab60ad1)
(br 81
(br 104
(k 7 10 0x8aa324bcbc27b3cb089d9a854993250c71942afc57d1e2248510a790858ca757e0d2429ac870a99597c5f93d9f5704ba151e0d6855f84e91b350ae8567c9c0be5b21c17d8a71458cf5092b4cccf2a695843db516711159991567d250b0f)
(k 7 11 0x24ebf12762b3ca49730f12725a45517335f8a105b17c67aba4ec5678710cf0d33d5aa2e1f351522cea91dcce2fd3a2fd16136970ce4e91a8f2fccf938631c43e8e24d926a90d21a58a24d728b87c3462972939191272549d7e1428b067998339167193aa59e1625498a5f0632ea8b629c445ae61ef9))
(br 75
(k 7 11 0x3460a58d7c86cbcbf0ba5f9622fda2414b186cfc5c8a52e4c52a454ad57e214869ed63471624365e3448b5f8345724345d54cbc295a259c143dac45c8b9514e22c58abf9f8f922c2e65618a5d45962a91055c962b387a4c5493f085689730f14f87cf50e2325d1530d10ad19784ebe4855882c50b0d0715a9196aacc4d5aa3887118cc542b457f33)
(br 69
(br 135
(k 7 12 0xb6afdf3194045fb44127355f90d82ae45f8d6142bf6785f9a61ab503490b6d173159999e4d4850e2d506f8a8712fe6ab9ac9615552b2c2aa8d667b448aae45ad244990b0d4065e0cf34ad4b70c52f972ad15a44906d52167aa9)
(k 7 11 0x9eb3c548a94648368cbc8ca1a689290e3191125cc356a1159a88a8cfb6a161a671a21d56a4f54afc4788523c4e9bc5496b0d9790d0ba4296b3d678b90dad102d90b453599e292a8c353599aa40d25cccccf86ad57f27156106d12e4b50b61ad06a997886ad60a34499ae41ae8a2dc85314b999aa41d471232869a4b954ad57f3f))
(k 7 10 0xab1a4529424cd36b31262c5f24148cac56617ef910ed117eb32da7424e7e10e2c5263248721a83429ac9bb1827506ab2daaca7a97a6c439573f17e58ace6626c2e50e9d0ae631aa5facc5c97e97cfcb6a9))))))
(br 149
(br 136
(br 92
(k 6 9 0x2fd4a5a88a96a8756915116a510eb551aa42fe9a55a0a67c9c368e215245c3d46c520a2ecc7468a318f052fccf938a322c51be58a7b)
(k 7 11 0x2665364f0d2ec7ca8c46b1c21ea33e912a9055b1d5a2b492cbc43d5a44cf552d510d93889284aaa1a71548a149c2ad5a33d4309a4ad46788a2fe9a12e45c145496abf21a27cbf33d5233df233e12a3122828a95f89f33c84be45faa5476d3884fd625d946f91465f93317f270972a2872a9170f23aa64ac5))
(br 164
(br 80
(k 7 10 0xb5afafc9a966688875a87354c3c2fdfa1aabf998bf938b90e25690aa98788710f9499ebf4156a8b17e8790f38858ccd36355520b5afafcb1939294c5331730f15f5fc9dfa970635c9090eab954915494549fa2f8874693b351528568a8c588a35488289d51cd5a2bb)
(br 66
(k 6 8 0x93aa4c7649f426d6a49d6254a24458b32a61e3e4a951892b2451962ab4158ead13a2354a0874161ea35692f28c458cf51afd52d1)
(br 59
(k 6 10 0x64847b1ca3589f4890b545859a3448e5e9b1928f22d8e5d864d448b1e50951ab4458792c5054b892cbc46ac47e91b0563854c8d764942129ac9d3e633f4455255296a7eaa546b9)
(k 7 12 0x7d2241153ea8d5228d4ad106f2fd161b4fd4cd2e25d764158e25cbf51ae43e8bf2254a6482ab1c89588455469d0bf4b98e23546a5688fd43cbb0c97e90946a8d5a31c978755188b5f90f31e0a710439e5462ed5a2fc63c154a08a9ce9abf21c59c153afd0f2588fd2ed0f0e233b1e0a8d5c86aa2451b444bdfa51ae49790e51ab55293))))
(br 150
(k 7 12 0x284157095192354b148297ed118a688d164868bf5277c83f68291b14b119e93afca38388fa4b97f6349e8233e46a354c94548874147e8fd54afd16314fd2b649c9d334b88296325153235d82948d68a6b05639351569383aa4ebe9f0a992bfc388c62947554afd46b9)
(br 80
(k 6 9 0x2a4fd08ad553d54915689340cf5197ec5849c45197e17e972ec68a8e5225c5f99ea32edf325021d170f9aa2a0c551be66216654c3c628f6970c654a8c7caeeaeb9)
(k 7 10 0xbf33c688ad5497c19e87b15465fa0a7116268851b46523f45d946c57c89731c4ea8d9228c8795b3d54c9492931496462c4548eaa30fd3453abf9a89728c528389cd3e37b1c3891ad182ae468a7a224ad14654b44be4253517f31414e2344a9146f91522c52e2beb14158e3449151b264a85)))))
(br 145
(br 93
(k 6 9 0x1424f25e679dc315264455219f093bc3487a5a314b1278eef91524689d9a827cb58a15233d424f1de5e284ad25ac582b445685293654d365e0eab9518ab588ad344b926e0ac7)
(br 99
(k 6 8 0x2b4a52c4a310552846c1562931265696a1aaa92b4f221546126c982a6c13ec9344b1968a30ff3b8ff42ac666ab)
(k 7 11 0xa91529f048c153eab111869a2498324d554cbcb12ae66971262c5f26891124ccf2666793c4467aab5493333c5aa0a58a6d670f12d55896ca46490e9488767a6c508cf96aad520f6558999dd37491564d88f27ccf93c461a27c7fa1e9b172214a1629023fd523fcee3153eab7c92933c9aa4f050779692d82aada2a3)))
(br 93
(k 7 10 0x15ab91355caa48cb4484a5a8687fae5f210fb3ddc4ecd5a23fd8ea30f91733592a5a43462be4c788cf44969a43c6a96a83849191430f9a89aae4931525c99f11868a92b4b5093a6ae58e46420d525693b4913a2a5064bcb49a8f2494baa168cbc3e884949a69dc9fc461a15b19157257c854d358eb1)
(br 85
(k 7 11 0x16b3d2c44251e4f9fea322a8c858993353e64a4644667ab522a3fd3192b240fb0f8a8549f64a2a4f92748797eb38cac692850b92c66a28e8e489473fe4a2e4d18acb4589f268887a1c3892542afd5231487925679fef922a92b4546a11aa3893d2fcb15989728c5fa2e1a2c4a37c8a32c58f11)
(br 69
(br 95
(k 6 9 0xc5142b50d249942b91254054950838a856ab322a2d48aa16921d4c5968849099fad4c588aa44456a16d4388567c4552445730d172214934e85121c2e8d32d54831d6cadc9542d1)
(k 7 10 0x19e87867d2501314d11358ca2a88862c4438cd6d6b943d6496a227f966173254469a24b0f5ad0e2226aaa4b92d59f3d1725cd355255231449a22b98689a9a2a121aa08ff92d24688b92a64b2da685ab1c20d0f31e9231e5ad1948b90a187aa45cc34a48e25ca1e41b459f2f))
(k 6 9 0xf9344b517ea9068afe5ea325e24cde2a506c7043ad56616667445525243bcb488c3458be458acd2e0d325085a4c252d2230d0e292be5460889c65eb512fa48a996b258e9b)))))))
(br 127
(br 149
(br 150
(k 6 9 0xc94648cae451a0b2504baa58a15214b4b7ca8cbf26a52c7572fd0a18e8bb0a7a5a8c51a4254b1e32d5)
(br 164
(k 7 11 0xa315ac70a362856b24d108b5d946a17ec842b4c5519ab0901dccf6aa5cbb9085297290a5cbb7e89199e7cd2d462b47e94d2ad46a50a2d524a146a52b69a55a158f19063952b9152c55182969a2ce0ab97e8b325e51aa55a3447ca8c515524eab4688a37c966fd5087c99262a8c31c7ca8d56a696f82ab45357e978d13167a82bf50b0f)
(k 5 8 0x24ca7232484908f319878bf48499a1e797ea5c485057eaec6a8d542552a3)))
(br 145
(k 7 10 0x2c52e2c576f91054b882a8576d124a2a61e26c1367992a3285638a934431490c65a254a8576ad0d64d5560ee9b0bb97c652554919119abc95f223282ae46495a8d23292aa480a4a9b63a8c152bb1766b9e86b1014b87963a6c96aee4224aa911949536c7518bb21e5d9ac548d15d85dc658e7912554892a029b63a8e9a147192cc5db459ed5)
(k 7 11 0x4f4bf0a1ae5f2a30fda498e3f44eafda3151aa629395356e344c57ec849091d4856e485ab010b19f9f22a45fb44b92c565498d11633f3e542116bf4be2a2a433c67cd53f54a84689664fd4d33cb39e8c73465f49878ad3442a69a93152a15264325)))
(br 157
(br 128
(k 5 9 0x314b52dc5294213a52c669ad51165bc348696e7eaa433dfa295aad11fa284b523290a75aab3)
(br 134
(k 7 12 0x2748ca425ccfc908b94eacc5251924c6931512167591a5521c5921c4449d48c9a5728b1724285c8b9a694a8b172b35b8672742e6a2c70e21a5728b1a2cf0be314e2f951ce422d8a31c8b5c8a95b8a32ec27eb98aaa45ca7e52a2a8b568c519e711158c95262ae424d524e86296b4d0d6a545516b7348712b468adc4b946c517eac98a589a31914a8a9195267e67aa50b2f)
(br 140
(br 92
(k 6 10 0x3dc54c543bf444a8c3e5fa4d56eb306b1ed4a295fa56935454a49f2a551b1c95a224555a29459cd5155b8a5a7ac513f3893f34ad4348f3157eaa4519fad1)
(br 104
(k 6 9 0xb70a331d4a1c48aa0d52d50cf4fd52fd16e2ed5a1073308b25e6e41b3daa20d497ea844565e2849d166a92caa56a897d25591673d7e8b32967285)
(br 84
(k 6 10 0x14922a7c91597ab4b71554f58a151a6cacaacfd6b111664592f9f98afd112519359e82d84d45976871667c98a449ac33d4256912799b84389f4b4bd21388792225093c44c5506d5)
(k 7 13 0x91112508b734ad419ea12966ed514628cbb1462948531c45622b451a8451a944485f9476d295029d6abe45b820c7f0d63f926309c4b710655ce2cf5fa75aa1022fd3da4c445250a50bf4428cf08b5fa24d233d42d55aacc484e2568811aa712b4339aa895a844a14b5294454faa314942ab562c7))))
(br 92
(k 6 8 0x455392b47ca728a939979390639a62b49828599525ad34f99ebf42949eb1546225162d4fd598829ec5a94a710bb20a933da345694952bf58e4f52f14a63a8c9ebf55311)
(br 164
(k 7 13 0x344c50f962ce45096a2945d946f908b51aa58b11176628a9285a2fd1522158e0bf189668528516454f95189d31c7ca8c8628ca91526392f4582f9e546853584e95251a14fe1e4a91f254a857618a28df28b2cc8aaa526ad)
(k 7 11 0x152d50f911651aa5aaa1166639027c89327a33a2cbb28d52ad314146cf6a9fa14a5491551b54d2272fd42b441f3296a88148488aa4f9568cf02e88e8b51be490aa58a3f4549fa519a5a27122a7c83da5cc70c52a5f28a99e8b2edaa0b17c952a11f23555545552ad1522a48b7cb162337))))))
(br 149
(br 136
(br 84
(k 6 9 0x25f150a19eb542e62a2e54a285aa2b4b95a845d3436cf58aa31122856a5dccf22c9ec258a2cc919f2c55685095a874852f4f5aa4708b14a53cfd8a5242957f4d0ba5acf572fd)
(k 7 11 0xa1142b5112ad29a94a9244b1450863569558c8ad27aa16a87ec54a55c8872fcb12ecb6a1229a9eae509368b945a8d8af91aa143490cf3dae56ab3043a256a23289588812446aa9a919e42d69a55a2429692850a53c91238852c6492a928d588fd5a0a51f9ed050a1ad50e829c43da0a8d0a4c151a2930552bf572c7))
(br 80
(br 126
(k 6 9 0x45417f494a52f8a93f2752ea92925ca522e60ab329a514a34f652163a6a8d4e21d724f44993abf18a5ca8e92f9)
(k 7 9 0x29d8a4557218acf84aa448d152154ed105dca49194b4968891aa41a5292a646d151c94829f224e51d3459c1692464c53442faa65e252d12cca992ab428df2548b30ce1cca32faa5262a4319a254a5c54a4aa3678a921c4662a549f2a3538f92a451c64116bf94a32710ba3c8d13d88f2332f45cdc51a9ee6d5))
(br 73
(k 7 10 0x51b14ad2e45898a4a55a8115a6a92eb31256297227ac527a97ae5fa19f2519e538cf35b144de12948a5db6329ea25aa57c518df4d1472956aa4224c90a554ae4459230d2cf54b15461f429552c5135438b3274c52969a4548d294b382ae5fa192192a37ca2c28912a92cd5b49)
(k 7 12 0xad3152514ef90fe678d53f54e0fec992aa44953a5494628cd6414fe1593c9d451a1d055384ea8d9ed107c9f4639528912333d527cb148a9f2828a52a48b1e492a759ed151892d043f851c96be55c8c3594f2f0939549b639465487f4cd934d0d12cd362ce870556882ab4c522a7ca5e22aad82b45fb49))))
(br 145
(k 7 12 0x17655aa4ad18a5c88926e925249f976a92cd5a930cf535526898e6ac04569920a3a594c51cf451a6cad0a16a8a10b693142bb56cfd5214b56aa458a75661725493693079569525cc458e234c51ec29cf264a6c5186b4399e21ccf4daa414669a4a520f2a354a85a325)
(br 136
(k 6 8 0xcf2ec42aac911aa156675aacc2cd6a6a8ab52b1c58845b14d59ebe42167a568855f9622c5662c494a923c952ad2e58f25)
(k 7 12 0x2255245966b73f4ad35431cf92cd0e166d567c643149b2b5521c4ad598c963c948ca4a94a5ea08b116e51ae428d1659ab62a0b79ac65254bd0b4924a4969a0e292b559e8a92f2dcd53f4b2c967e2925fbf44597ed5136b759845956b5b5459bf4a4cbc4746954915294b333e32456932568851b549e972a4bf5f2a1))))))))
(br 93
(br 145
(br 131
(br 87
(k 7 10 0x1566798ad50634a98a21ea298d62234b154c34628ab3b94f18b474bcc6f9082aacee244992546a9336119a590910b6956a9333531b441633948868c144db368a2649124c2a4d1255aacf07d20c774698a3f9ee9717039a35322e4cd3d8cd2124c87f54a55aab3)
(br 73
(br 104
(k 6 10 0x41431d1a1529d21c464ce79a583ca360aff046a6b574a8a96a8a09c42e4ce8d0f2d5a582e4ce8d82b3c2a263b18a963cbc2f94531d1e26a712a44a8ba26a8f928e28d3559ef7)
(br 98
(k 7 11 0x1472d1ab092ae1e509878ff12a3ca130f4bd532b17243d2f548f284c342129692d7fd2cff1706d4a855a54aa222a921e3f8aa9584823e726aa54abc945290f21e3fd2eda713cbe482838aa52a3fc54a3d462767fa8c2533db6b5421b3b87a5e710954154654a3cf2c7)
(br 106
(k 6 8 0x2a4297197c8a52a58e790775698e2da7733cad54bdc1fcff5989ac04479ff1963ac43f99e0feb39a831966ff43df229298b3c84c3e5609a9853271132af9fc9e8ffa4aa58e95)
(br 88
(k 6 11 0x2c6632a4435054d54512b09468a92fc3c3c8a4a561226452566adaf9fc7c8f945d021fc82a358e54824c24b19547f2a52a8f07f7c8a9958670ad256967f8b83fd5d661f43fa558eff)
(k 7 11 0x4ecd451d4454443cd61e979094d451bfcc6f92ae1fe67ccc7f99f5707b2b6123cc3d1a167a8c3c95d5c873fa541c61e679577facc0ab254e8873dca33a8f728d4a4cca8abb0f21a96a4a174511a66b5705baea8d2a10f4acac4aa355aa908d478a52a65e0791c54a8d2a61e14a7928d050fe54a55fec7)))))
(br 80
(k 7 11 0x22e7c9190fa66a35a25991718af921eb3528424feb32325153243cc6f90ff17589ec2562e599f252c4ac5cb334496be5321fc4cbe44d5454087f3dc5cb358bfc7c9a25489a98d2b20dfe4ac3898a54c3cbe095669c41e4f77cb144aaa51eab0c64687f136cd0fe9509566a362e20499212424e21dc7f5ca35664bd522a451834c949941a35a2cf)
(br 136
(k 7 13 0x3e456972c7978d58790f3f8f91634918e7c88f25692ad0b311ac787ae68618ef78c84bd8ea5629ec06d46a557245c97c356a1c4a93144c9524bc673dd73610f221b2f4c95213c7f15b0f7ca6d4a43c2d55743d2b2b12a3fc5c4955a4cd5743c774abe42a68aa8c356287117479092a4568a19c52a62b1c568a95c8811c58af987aac26d2a43454a556a2cc950b52551ea95c8b32a454a55aacf)
(br 150
(k 7 13 0x18a5cbfc629a254a3c388c7629522cc38be45192f3db1d72a505ca349aa4aa968b3c292794a89ea555233da2d5059ae454946d11524aac50e09968973351fcc53d81329b2a2236929eaa52ad512a21d52b10997c8529fd66059907619aa658e28d52b918e28cd554b15fe172b32a4494d554b459e6918e548f931d72558a94043fae47b1724aa3d622adaa34468b559e77)
(br 59
(k 7 12 0x57d628f1f22a61a3e50117254c35624a4792e4f90e2a95592926a9ebe5ab0f0f73886950441a35721ee71688791a2f7255aacf17210f3e87d234b5478aba1e7956a1c23e3213b0f469ed626a854a3c2b51a173354049a92a84d0ce229495234b154c3d561ee4a9c44792aa915221cf738ae44a8955493ad11a2345520e34b4ab559f49)
(k 7 11 0xb12e4ce18a6aaa4c73c9fc58a3c2c480b566a0a8cad2a549f268a650f0f1f24d8c520ab96393524af94c89b13b3511e5998f1924aa9589352c53d13631d074b6abfc6a9174a8b512ad55489d16a6712ad559847aa492a8da2cf)))))))
(br 123
(br 140
(k 6 9 0xf919ed131c4954257a648487c8a563ae4d1498cf2642c62b2550a8c8485aa64ab509251664bda3154995ead058cfc3d962a52d5664fd8e24a8ecfdf311)
(br 146
(br 136
(k 5 8 0x15ab315a14a4c95b43638ad54cfc628afa3438aa4c53b8990df5f4d95af9)
(k 7 10 0x15a4dd5c599f254a84598b114656ae58e2b46a95a8d1462949dab5aa9b7c89d15a93146cf15a2b5aa67a6da21dc3eac4d10ee959a2a31362776d3b9a2d50a30de9149ab5531518e1c4ad548a92b6ae2cca9345422ccd1578c7344a90c52c68aa31a254966ada4c3c265495898a28cad5982b51ab12e496b158e28c28d1a930a12cd362852d46a65a305))
(k 7 10 0xd110568a846898a0a95ca4c3460a344a96785ca54d14ca865ea30f9878b1a48a90df435090943c97a1e41482c3e868d1fe87a6c4be2aa949ab42ae92213491094a95293569096285b4a967c55a2d5026d8e996a82349b5095ed10c762850a65a2a30d197824e5ed14698aad8289531c62a8c639f2ad056a45f224d2d63b561331)))
(br 127
(br 106
(k 7 12 0x1214c52513626d2a599a30113a3589b31cf231cb36688f1667b588c51064da04a9106c72cd47190694f42a4d7254c52a424a962cb44c895848ad0f65899ab3136c73e4d1928b318a4d932c73460247433e9309958d12a426d4a4cb1c63966cd18ea30c74cac63293)
(br 146
(br 80
(k 6 10 0x5491a953144ab344d8f233d3ad112ab10ab99c7f4a8b358895a559a335a2992323e53695966a309d7c89d5987968952ad)
(k 7 11 0xa9152b11f22a56299256599362a562a313223459a6d6223c5998f515c917172c7628cf2c4990b135a8d532d18a5c8953e562254c52349b11a4da75a24fc4acad1754854cb42c4cd8c90568d5d32151a9abe45c4ac16c74920b2d5184a9522a4cf631529d25e4a8c5828b31671958cfd5a93))
(k 6 12 0xa9136549a28ca4c9a931465f2465a2a10a9136c7809455265615263a4e3227a4dc040f91a66b492d52a5252d5ccac5a8b949c6672a329297a621a32f2c4a38c8d12a542ad)))
(br 146
(br 87
(k 5 9 0xd523c2c69e7b2b45691e951725895a4cc34255aa56aa46a93ad10cd6a905334f6b3)
(br 136
(k 6 10 0xc5163171624c972c704aac62e264b96393d2c55255095a54b35889531cb3468569661c58eb9a186aa5456972c7628479aa56cf447ac5533f09b14aad2562e19a7126d8e2b4d52c55279)
(k 7 14 0xb95289d58a8c2c4fa5c879528792beb1a2ab417351314862a8d5264f21736d4e83bae61a1aa58a6458ab56626d2b27e4eab552164790d53295a4da6423ca33b93656aa6ca2a4b11523ca8c59ab692930b3345320cd38a54d121840c5cd1156a93c858972235a2a31a2ad2a53aa1)))
(br 134
(k 4 8 0x31ac4cf2a4c52b42b5524258a93132af)
(br 128
(k 6 9 0x1a23449cb14f24d48d26d3a3149528462d2612a31354f52a5993d49853cc653e2e952cd5e4ed2922e639e457c24ee254992741569562abda2d5)
(br 136
(k 6 10 0x15d848f6b11626a9533d0cd3c90584a842a67e4f6a284ab42cc8493d0f62bac6a2953f8544f6c70f6b315a24c874790927b513da551a4f552b92da172156db3da8a12c5)
(k 7 13 0x1a284a843442ac4a852db54963a4e72c53c8952e4d14e8678b9126c59cd2612a31727ca52414c59ca1217284d0c3ca944554542686b1a484aae4c52a42c62b5127482c25263e5290823e94b492930950ab42536d4258a1a25f1c494a429ea5676d5))))))))
(br 149
(br 127
(br 80
(k 7 10 0x18a52d2632931193190f26d1949a64264b1315f2a30ab33e661eecf27e99be526484242b38ccb532484a28b352d255a1174b562b30b196be5472512d4a82366acd2c6920bb2d5c93f19a58ccc549f2254b358cb64b07146498529f293a590715a40be6c6999212b50543c2345d82883a34f95594b494587ca542ea0ab92ad3a0a55f83dc5d1d4a865254ba82ae65afd)
(br 73
(br 164
(k 7 10 0xc5344b92c4a924a4665ead1521f3171f3196882fcf67cc5c478f70f5cbf4234cf8cb54568ad408294e2b96393933d310fd8b9393f61ef94a952a31465689d152cf20a8d688a51625597f351fb055c9834fcadccc172c72c6be57d5216c57d72bf7ed8e4b07)
(k 7 11 0x5d163394fc7e98b2124a7e87cc947c962951fab99cc5c5199a908d50973d91f259f89fc944bda2b99cc646a87c9c4b10be38b56323558a204952a44abe55a20b392727cbf5730f1aa628fd3552a4643e4b38baa6b1314518b183a5c4cc164a232479472515192c1c0f67cd2e2e294958e95382bf5732d))
(br 150
(k 7 10 0x62973070b35cbf42558a5487c953255891d1f2ab2c572a30e22a58a18c7b10e31cccb30f93c952a34ab54544a9167194c8c52e49984bae5672583899ae5fa494952c492b144b87ca5d3258ae5462cc59a8c2cd1a7131410f071ece619c7b41cc641c7b598a4a631751a55aa69)
(k 6 9 0x7b0b5908d187a645be4225e1ed527e9092583817e99276327b41daab30b98c8638b140c6672908a69f4713144e5f2952e61ea3))))
(br 123
(br 73
(k 7 11 0xd50ad354a99f828da2589ab3520e6aa6d7e0994a8a95cc1c469f254ab47c95226af94ab561f3b2328aa4a52d372130f4a86695b0f4669243c21f3b4155a8d1463e48b22ad1569331912583a2a52aa5732f02cc92be4e243d5307232995c8a3495054544d4e24688ad2d53076887c953252544d4b6a6ca98ab45aacf)
(k 7 10 0xd1255ab0f07152462952b987a8c838c6254f609512a7b87d0c4ba1ea39d8828c6b1265432f087b56a62fd5310f6290754cec314b95fcb47ca0ea151aac136265430f1424550f6a98e8608d1f2a13882d4e2a13dc1d66254a90d587a2ad1115465a32d07b4a919409520be4ac3d0708d464f72568a8546cf))
(br 131
(br 103
(br 92
(k 6 8 0x1ec4151a38aac5598c2fcc7330874c82d5434b142a8a870f3dacc4e94a4a8954151a2349690f4ecd49292aa92e8a92acbf43e1a93)
(k 7 11 0xa49c567250ee9689b88a5438a4a1c4afc95660f6474aa841159d9a454c452a2544c65212a459a6922ce127108134aa542b509d264b32a64a4b4889273327688c3d2ad50d55488a843b565aa9348bf0f24705f38aac3fa648a8919a91a9d0d58aa4a0fe474aa1aa94988a87d9ad2496a1e8aa543d8a92ec9542d1))
(br 73
(br 151
(k 7 11 0x1394fc928fd31d73630ad549114a847b1d724e5a2254d1109b78a99f88f63ae6e65b12517e934b26a629fa971355c8711a2c55185c9c452b158e2e5fabf0ada4a4a2752a24a4ea55aa212956289da0a4aa344593afd12ac507123cad289352faa5730f)
(br 139
(k 6 10 0x15af920a56a3456ac42eae6934b17225b4b468952e5635f139558c52e4b1a343f98eb1afa3c7ca222744c8fe4b4d27ca8da20ada4a5a7f4456231c255627c9fd72bf)
(k 7 10 0x2c48d2e5252930f0812a58a4684252aa96a963110b1aba723f895414629726ab1c8690d24b5f46952b19f89ac945893962c44545355898b0d0e221b3f3fae57e17e710389e6727ca545498a4f52ad50ada4836d442ea72552752ab120a314fd416720ee38b15351635186ae61f3b)))
(br 85
(k 7 10 0x4448f14288afd1704aa770f3b88d10f39a5418c735f9094ee1eb9508a13145f99a710c57c952b90d521c6a99a4fd0fac9c4e63546aafc669c4c69588d0c96a2e4555116288ce49ccb509af884a843149584c442a4c53c8774ecee1e2827ca545498b11038b34c54a9a2254817ca857ea3)
(k 7 11 0x7f1364c9aa58afc2ccfe2cc4b532a35f8a490f5241ce1ea121f115cd0ca48a8a129950a22a3979ec8b95f2fe5a12b0f0b54a84ad8d0f549cca30a3478fe5fc5e2204b622952e6aebf088ab6a30f0792761ea305c8992b51a54ac67e16b115f8569a22b5aa7125421916b987ace7687))))
(br 136
(br 103
(k 5 7 0xa125422d09508992a5774aad4979f22ccf6b90e25492ad5)
(br 85
(k 7 11 0x5c9ec5698a5c884a8c7b2952a54d04415254551a4252a25552b10911c5161e5094a8c525552d5079425460e2fd3d8b1116a52a2459ee9b531420e2d55683a91b15146a55c858ce4156c258a12734a8bace54f0aa23d176d11a28d2a38c258af9)
(br 139
(k 7 11 0x6ac541c4b9aea669ca945692af91665c8992b49c9ecc5498b92b45c9ed4a6aa2c1ce2a7c966628f94c82fd72f92725acbd4a314ad17e518f2a52a4956a8a12b47ca2a950aa8aae47c915519674f565635115a1ed2a5a9aa15a62ce5f309)
(k 7 11 0x4544a98a5455af90ad2e4f2a31626a8b99f87b45acc6a8cd508f92327c952d5568a9121334e2f9629150aaf911a5498b3f22c794a8b13e4ad1f2711ec6294a5985b1e52b390c59f975729301752a56be4c615a5c9e509518fd464f928c254f984d0cf62b4c5152b922a7ca7e951169f974629721755299b490f3554ace44e54a6aa2a26cae95a8d2a52b590c57cc25272f))))
(br 157
(br 106
(k 6 10 0x5697c628b38c9c43e546950b39b8a5274a908b6790eb33888728ca96898a0f667a8cb34a9a411e6e274a52a44e9524738858c642faa55a134716286295b2927a13a819abe52a93)
(k 7 16 0x50ca121a8c92a5ca4c8c83eac4b9172c517234ad6722e50d0589fd7224c5dd2a121414ae2da4c8763a944abe58b393c88c96a689c449ae53aa30f25c88a9f34355943232a32cd622c490a2af90b5319472f508f9292184552752a7c9158cac44550d45845c55f222a7f4a91554ae526ad172688b97c88b5084a90f4319ab31722e53aa35287cd0ca3558f93348a8ba22c952ce727cae526fd))
(br 80
(k 6 9 0xa9c94a99f2fd1f25994a2b459a8e4a1164e9ecf9295fb1733c3d99e0714c91a7b398ad0f9a2a12993183e6127b16acf5187922c3c9165d0954c95b5912e678c57cc25272f)
(k 7 10 0x2947b052ab43ca12212ad58a8cc6146b13dc5ccf0c5334a92e5fa0b1afd0c298c753568b1274315f30951aac2cc6295a21b6d4a972f9a98b92324ab559e11a4a952b91f2548a95cd165e152294950f68b27572fd095849623e4a96288a94ac70f9628fe952a572a31f20f6529f2b913a84ac62e20b0997ab69293)))))))
(br 127
(br 80
(k 7 13 0x4bc274a37ca2a90bf4334992b4a3598cf4551d6893d2c5157ca43250b15988b2ccbf335a20a54bcbcb17c858acc97b462a3f493294988a5a482061355585494c6ca6922a96a965187ed259a8d12a62be49aac62f07)
(br 73
(k 7 12 0x3a98a4ac5d1568adc688d18abf42663ad514a18ac745d465b91d6ac044593a9a8ad9f8c72ce9227ed131cb33e4345355c8d12b5527cd963a3e4a9292b11f2b917e2e65ed18ac949a8b12fd664d58e4bc3e4b9b2ac67e2a463ac47e8b39aae43c95213b355cb462a19e9522ab2ae41b479b2b143c93a1e4871fd721732d62d2c2e4c5b2afc5b9358097256ac62f07)
(k 7 11 0xb73f4d5454272d58bc041f29b6a9622a5a325059a766a2a4cd2c67e2c49aae4d18a85c8b180cd42c693154c62f071078b841daa58a5492ae5f22e50149552172a52c44ab55661174ab545bc045c898a54c5023caabfb0a62b98bc1c4fd52908b97cc94d32d)))
(br 131
(br 139
(br 95
(k 7 10 0x135146389654d5322d438d95ab191aa1a25c994d32d13222c8f0991a6ca7f6795658a846790e2c4d51724a895389aacf279498a85298a6914a4aac45292ad5b6c441e52a4e8794458a22b2f07f4a94b655c85523c8cab56293)
(br 103
(k 6 10 0x2e45c82aa75a28304ea0c71a5972345aa790e22054226a8d14249a75a2a31664e891565564d4a4c5459cb69695038c64b92869624556cd)
(k 7 12 0x6358a0c2456d49a928885ca4d162851118a4a962938488319491968b13367e7f0b724c2556e49ac5060669c4c5b2cfd568f0ee2748b425425243f9681dc9f494b50e498589a454a33112844455258942b724c23c67589aa091aca75a23f2c2aaa32a48d196949466221625cc44a13193d072f)))
(br 103
(k 7 11 0x8d2548c84a9c4d2a1119444e2cd2e492a324a952d50495428d66972132936a8a106324e5eb93555335079494e24452a1c4956689ac642a49d4383bbf52b255cbe44aa224bc714448c85f9566a935cc345988aaa5160f2a92541c6769d3b8a9254b31e45597e8b135928fd2a62a26af94bcd58ca752646497c549a9164ec954225efd16e4bcd554c5492843a5e654c89d6ac665ad1)
(br 91
(k 7 10 0x1c48a88ac3e7696a54a104ac3c9da0e5e44449ab4956a92f4ec41a55633f15253454ced621e48493ab1498b11072f88c342c6922c5422946535497963259689fa0c419332f88be420ca928c4a95a5048d2a32f549de762b297cfd264bc4be4a8a9e5420ff6f0633f89f4f4fc13e960ba5f41cbe5ad1)
(br 85
(k 6 9 0x436a23465a45a3c6387731cf24e89521d170f0d54589363afc54891254cd9a9624d4a91aa58c66b22c49a8d58c9528343cfca09aa588d10ef0d19a2a5633f47886c457f47)
(br 73
(k 7 12 0x5650e1498a88f2b6330d58cfc31cf24e88aa548745a7f0f2329a9aa1ab1968858972576389aa32b9232b186afc2e90f9f888a930f0952b5aa5c98a5d4e5f21155cc64c58687e9232509748c649aa327e95315688bf1524958b4d18a2a5a2294975c9c58f2f)
(br 157
(k 7 15 0x43416e5e87be4d14fc8b05b97a7e879dc0b9254c5888be68a1a97978b19f8589ab4f0ad58cfe1e2c4a93457e630b1868b124a8cb54b97c9a214a5496268a1b2f1a254afd0f318869a238cbc4ec3cee1326a96319163351aa23d62a99fa0c4465a50469234d5106b19f8d51626ad44669aa465633f878b1354264956a9a57eb3)
(k 6 10 0x20c630c617e739f858c94b97c89968cb4524b94970651892a325cdad0612b0f2fcc62e4953145c98a16d2a637c9193161b11)))))))
(br 136
(k 6 9 0xafaac58adccf2cc2e4c54987155b1d173e41aa87458b53559e598911e4ac8d59ea2df21aac71aa92ac43e4b35893c92a467f19)
(br 80
(k 5 10 0x204d13e53256cbc689f2b70f94ebf44c96e45dfb01051b3da24569325)
(br 73
(k 6 10 0x31d173e50122e29515639667cc64264b92b4c597836ac56f0d1465b95aa0a2b491465b95a7e9aa33d3f3e5151673909d7cbf48a98e599f2d58c85c95a16e9d58ce4629158ccbe1b3b)
(k 7 11 0x589fa56c5c8b852a2b17569fa6aa4aab33c4354a7c8d1678b18aadc33c52ab499978714e56e4544593af97e9aa166cf28c10e8b275f2fd0710f2832550e166711f268a0c9567b5468adcd22949fb44254814654b172ce0215667ce428d5697ab4a48ad8ca9a2c4cf9cade1b3b))))))))
(br 89
(br 145
(br 131
(br 123
(br 103
(k 6 10 0x50ad44f91a284e2cd09d5c855a84950d21429b4f87146a159a1c4ab5ad245094938866d242159a5acc52a928a95ccac494e2548928e2a32a656d1)
(k 7 12 0x9921eab08d1fd0f3d90f55ac44ac44a6d3e464a4a127cc3c31a7d561124ad24a1a843f8a14da329f2bcf610ef9272469f28c94987aace2cd0f933506215052d66247c546522a2879c60b49568969269f27a41493a4c3ca499a157352a5f31f4ab248293e21c439531f27e5625c5ac6487aa556b912b4388d1c5253d8a91532b0e252525469ee1e2327b5785b4ac46891214429269d38cd4a5c653ed1))
(br 87
(k 7 12 0x2024a693573fb346486a96d2a1ec8d8287ca948d354529ed9a0c9468fe7b11acf51cec648cf518b189333e1ec98292a1fc4fc7c6ab3d9a9b22e689320cd3f96c6b5291f1366b089244a22460a404a4a85aa14980b354a7f3d845d9a7f1ac8ca94d14f89517268c15261526912a5cd044ab54258b5324a93593213254c9501255ab6b1365491a264a96a934a4a3254a9454b459f4b)
(br 99
(k 7 12 0xcd2c5562ae1e2ac9b7fccc378828c94aa5a52d2cf612a58d443354a58cb6be42413d4a9ed923354a58cb5fe7f136255193d89b23212ab5325363f9ec2459a1c4a94a89558aacce1326a96266cac4959266a6c2b8fe589ec4a99a23562ab968254f655ac455b36131f17252d5f2a41ee1e57cfec90da264a9378fe1531f43cce26612d54a87f119a58ff1f0ce84c3cb1bfd6293)
(br 135
(k 7 14 0x27649a5c66a6c4392667aa4649626a9261dd6a10e379ac9333d5351202354b11ac3d8b6509467f0854a946509aacf24e6a2c43d926c94d8cd162359262826a9ad9ea9b182a4fa689ac649fc54a4c28ca12547f5a86b14135a54d554b3ea26714966858946b952855b35a29d093808872ad7228d9e2734319ea1d242accfa4cd59b09)
(br 81
(k 7 11 0x25687109439fc1fe76ff212324b93465a9f1514d49d7f91f334ff4dccc2e54a2950e324d11924b54a68a1e3e2e48f82d86935a365ad14fd2c2545291acd4d9412344f91b2b19a9bab85095c991195a992549a411ac996846ad6124d2328080ce5b448d3494659aa50d65493a2846933b4696cf)
(k 6 9 0xb54f433d6a212c933d52952c4428a5388850b99acb42859f0914a0716ad259e9d2d852a7c529f2710a54a53e2859ed54db342e67a5883fc9d559c59a97))))))
(br 123
(br 136
(k 6 9 0x1369513655ab44db34b90234a749669722ad5a08d1ecb2cd4dc94214a514238ad67e334cf4d827c508e33f66a14a51728ead55719)
(k 7 10 0x9ac7c67a3e96cad2ac90a541656b908595b4487a0a2872b4657215750d1a274f70f15e1ed8f05689190a595ae44f99e136cf879435452d82b4547250f611a8708da490926452c663e7b5888524b1f5595108724e563fd0f12951c7caf3dd0d9214b1912924c878a8af828c7142737fd0c4690e464f915e993d93e0918c93654c550549c95a2ad))
(br 135
(br 106
(k 7 10 0x2549a8cf2be864454354cf433d46d10e24a88d2a67a14ea368cac578c72bc9d4a8c727562142cf345462568126b2911a4ab259a2c49528d53251254f51a5b4ab0af1567b3b4266a1a2669fe7b2ac4e85b1ed5f3b0f655c268701)
(br 136
(k 6 8 0x58a5458ab4cf1564aa7a25536cd0e215e7b46952b912a5699e4a5090679ea559a20a8d0c7468fe7b28d732b1434a494a6d9a0f73f15251a957325)
(k 7 11 0xc7274af1264fe3e57b2406742aa49d2bcd62be0ad118eb1095a497268867a5452ae457b463e11acd2e4b10b92da94d18084dc7c67a84334b9528cf68a74324d13d868b2536af92a8c3450a3f9261a29b8f94924c1350e588af649a31fa1894897126a92a849aa67e24c829ed5ec913a2349d28caf10ea935b464aad)))
(k 7 11 0x27a66b5458a0a649a24fc90a0ad15696b4fc4664266d5daa9725a2a92a2347b829051191ed0a49955621254650b3f4255a07e5b2872b1094aa6c1264cc66420a58ccec9958896a9c9524d9a7b6ab1c4f501669314049da564da559214a711fd721fc255928d256a909564a6e4a4ad3d0993252a50cc5256a9014949d937574e86489504d33eaf016aa6c8f8996acae12a3))))
(br 131
(br 92
(br 126
(k 6 9 0x31dfe27cfe3fe66770fe4c9564fa844c56a4b8ab1ec994a91727d460f933aac9f66898a928d1575327e0b1f0144fe264dec74a8a9a5c22ea646b1e0a93)
(k 7 13 0x16d3ea30c71fea3528cd3dca0a1d6a3dc2759f0f8280a167c3d6a4ec144fa8c5599ecd9a9c4439264153e3dd4a5184154ac74fc8b99f4b27ea8926116a8a549d67c3cf67f0c7a589731e0a33d9a33dee1cc55a5cc7055c7cff2b8f767a2d3219f0f21e8b9fec73da3452a2e2ae9619eab7b946a9))
(br 146
(br 102
(k 6 11 0x428b69519e468971fd3e6a9faa12c43f89f2becf469a40ee811a4b1a495f96a773912a445226884dd453513efd50ca41c4678fe95a493f9d83fd1a712a23fa565ac9)
(k 7 10 0x136970f73eaa449a920fa52d2499468ab54b1c4cd7e8792e12b0f54899126a963b542650a4e8a9a94cf3f8f92a6997e8a4c14f74689f0a51a51acf518cf10a67afc67a8c5048d67bdd52d128e28d9e25cc74988d14695042bfd8e549f6921fa638ff3f9d84aa8c4688d688a333c714aa443fd3b4b93b639f65ac9))
(br 74
(br 164
(k 7 11 0x10f27c3de621ec8b234a934b3c43d52212ff0f7170671bd52ab63ac46792e1114ee3eab3fc378732148b5fc5d8ed512e45c11a7f8bd449fced8e13e6922f2d518f97b849ceccf87b247f95f4a53e0c63891aa36787ca14d51927c9c55633c4f8cf458853fccc6a91a3d956c78b819ea6ab252cf8788d11a424fe81156679c622cd)
(br 182
(k 7 12 0x21eab19a86d1ccf15263a4c63846c367e21c7f11642b3c153296aa4e1f3b0575582b89a7b27d7e234a96787f0f655b1d621fa970a94fe5284b1daa31c9dcfc7ca1f093dd9219ea3214d51463889f428c76acc59b1f19e5450915284b558e2ac9f33d9b11)
(k 7 16 0x109888b52a4246526ab3c84b3543550a124ea64a59e2a4fd05594dd45ad448b9d8b10995a992589aaafa6c669aa8d4d47c92daca522149984aa44a59afd8f88d19e33cd284aa6233d13233d52848a922e9db1d6242463a4d3b64c345588b1ec50a7d7e0ce11a69a8a8c8b3dd9e13b8fb1daa31c7ec7d9a425513dd9331)))
(br 56
(br 164
(k 7 11 0x13abf32421d7e67ad48b8a33dd9ecd13320a9ad2c424f70f3dd9e12ebf6a854e1eab13584a22cf66a847b9aa18ed55f854d2ebf28d052a6f764ab4969fa1ee9d9a8ad8288294a27d0aa312646b1e2e14a82aac5493acf8784b93a9f3562ad1)
(k 7 11 0x17f3b19f1f099274b55fb544296ac9052a1c3e54687b3cab8fa22cd0931fa7c9531f4457e21e51cec2a57e51a0a7bc7d92ad1053dd9e244a923482a76b564c344a62a1530d4550a4fc3f8a367c3e76d1))
(k 7 11 0x9731d62649172ac46952cf5a89b2959a89054b3d6a25daa162851622155667a6c10f9a9ed9e7f3546abf59aa11466690a6a8c728d4a08567a8d1a08d67a8ca991a8535552d1085649360aac97e84b9467bb247f8b13dd56c74687ba4c8aa8a84a3443b5552ad)))))
(br 123
(k 6 8 0x33cff4b4649725f8bf928c9232b90b14b573257f8c908552a1f2567a8c4654950e8e4648cc940e31f4657e87d0dfead)
(br 135
(br 81
(br 103
(k 6 9 0x951024250a4349dc64d2b512ac909d3e50ad1149688691ed4325232848691ed195ac44508b694e92b451a2241a542689128b42552344a149450a9e32d5)
(k 7 13 0x3e4863f9c43fa2c2c63e3f864be6a232517491523e5fa5448b3fae429daa0d2469f2648cd5898c3f85cc95627ba48465aa1edfa6b0cd344b9324b13e6727e9fe762e53b1096698c8494e334b93f9ee23170c9354f9272951fab99d892ac49292a42b2692ff))
(br 106
(k 7 12 0x19f114ec888719dc642751f27a68cee6a19e2fccdb697c4593a714948fa22a78c8a5254b52744a942cd7e9ec8b99e0ee9d54ccf8f88b1175f45ccf8889d0cf5fa2c45a5677430554b93a339a22859a25c3454e73a995b2b64a9ac871522fd2e25c8c99d9a939d82349d8cd9a9c4b69d0a78cad4448b64aaa59f57)
(br 126
(k 7 9 0x1bca509d3b8c93350aab0675c85c99d9a935044aa0a668cd4eeae8d10e19d2a21da26489d5f8498952e5566766be447d324ed92294950ff54e0a935c85260ab94e8c92fc8b8ff9e8772860ab95a8428c71fd26551121aca7558b9143174999d9a7b)
(k 7 12 0x8d2c42a6abab95129a24ea7193d87b55e4a19c431fc8b2922c4ff172663fbfc9983e676a9d24958faac2559293a1ab46683f9ed7250c7b19d6212ac72e433b35262c44aa32cd08b46952b904aaa458c64ce12b0922e861366722cf7531625c8f966d7d56152c70f6b50f6b928624b432bb1933b362e0a1a5682244b9545193dad419d093db359f11))))
(br 81
(k 6 8 0x11f0c93557f4924b2d23e96c74254b95267212e5fd25ab091199d8bf4589c9ab1f8484ab24b10a74487b11b314ab545899254c94529520b6a57eae65ac7)
(k 7 11 0x2b40f6cd8ca3afd2424659ad515a7e9196aa5c8fa4a23e976a896c749ec7dfa1566ab34bf0b1569fe87330bf3d9629691910b4947c3da9325119a4a3e52613435691d4b42e65b1f2328ed0c1928524d1f2a89fd251f45882ae65a7b7e91f13f4b6be3789524cb626c8ca12935fd0c29c84a54b6379491268b424529332d5f9edaac7))))))
(br 131
(br 99
(br 123
(k 7 14 0xad314950ae7c96d6a88544522711250e2892b495464c52b899334c92a51904d6aa24ad11a1dc7354a540e68d3892ac51fc7c6a8a932464d252a354b12a64a5686f24a294e24a9dd8b0f1124a8c53886aa24952d88c952790fa629123168a316626342a7c2c4c99a9528c826cd4a9465120fa4dc958a27aa90ee39b146a96d2aaf)
(br 87
(k 6 11 0x1627d224951121aa734aa346282a9f4c5588996685b4a90c1528c99e961a34b0fa1465899a829f4be4ad5d3f1f1a2112a3629aa354318de7d0de895886716c6f1a2588a96ad052a93)
(br 143
(k 7 13 0xb511938b34a90f94694b8c952b116266abe4d9526289eaa42b8eec5228671dc92aa592434185365498b2541446a22cd388ad23254939629146698a5b0a2ca5396284ad2539669c6ea7912a4f505648a9415a2224829f43255295588589f49511a7166828d525b2623ca0a295454c546669c58b2d05b3c87d2b495315623144c4c51ab493ca559b09)
(k 7 11 0x162254b128ea22930f296ff0a55188d25692573ca12254cd24ab11fe163518799c46854a4f492b9e50a15262d3c3452a28d120fa4ab34b13150a9f96d6c3b83c99a71428794f879109a0d24a8a1418acd38c461e2353d25462a8cb10f93c8b13165a857fccc6292a0e2956a85558905086a4a55a0a542a67a4ab543e92ab1152588829c43e6db653ca12c587895414495460f2849c51a7cb1462ac5fe93))))
(br 87
(br 104
(k 5 8 0x16daac50891f47962a8c3555228c9562d2c27e4e1ed8b0509d265f24f835a1e63314f6cd)
(br 124
(k 6 10 0x12524a7d1d4a31253e8eaf70b6950955cb34495ee1ab0f22ea3228aba54cd3dc7b9ec4a9453cb548b93ea32db14449253e8755c8790f642ac4f728d8ac9)
(k 7 13 0x54c8d18ad50c51f592b10669f4c52f8b12652a47d5b5c864b3e4ea5858932957b8c5494950c535862a8d9f273de529f0c54092a51552204f6324b948c5c1467d2643ca34518f29f10f46a4e952a5721627d21e1dc9fa5a6ca919e1f53f276481e52a9310f58aa58b0d)))
(br 123
(k 7 12 0x3246696a51b140ae6a9c5924e50962c3c218c551b3c4b5724d91f2125cb34b523e96a8d8a2d41464299a953186acc4e2c914625aa331b166a9f0969f509628c910f929354b612c52e656a9021e478772153f354a98c27c8f14666d252a569c4a96485164a4a94a9709f8ca8c52a4aa95c90f2a62e471a2c444c6a71f111388951c50acd07d3b8b6a8a3e9de1e478851f53ea30851c66a92aa58af9)
(br 81
(br 98
(br 132
(k 6 9 0x23ca0c3c5f0be4790f318ff23c5f2e4eef907117ca0c9eea514abd052da5aa4869f24b95d25e1e25dfe5d54b2f886943505f295d5ccd47a549485b968adbe52b8895723d0a9f)
(k 7 11 0x7d284851b41ec755c8b964a5442a7c388ea428faa9142d12a21f35743d4b1feb1498a934498be4b1508a90fa98be50a17c589f252cae77145ab90d3e61f758f9e43265632447ae53e1729f45d2b5488f0ee55d4b2fc7ccf0e23ea7da32d))
(k 7 11 0x119434f927ca909527c4ab34e225444c2552b513e12f3524a528ff05b96a7e6b5711e4b53f273191f0eb091fe1d51e4b54af9093a88a596b441d4b584a5a9f388499142130f2bd044a8ea4b54af927d52b925a2149584909998d1212958787525a33d26952164e2ae87a544abe4d121e2d449a54ce96880a149384cd44990d10af9478d16792d4fc9ce221a2164a713444b52284a5552c9))
(br 75
(k 7 11 0xb1afa3c549a26f10d3e58a689ac58a4c829112152a5887d66896b14cd35a7c2469e3153e2a52d1e44f9f2b921a3fdf21e53ec99e89f3e50d588850c54a9723fce2f925ad166ccc629620e262b25aa19b498493d18ab15484aae49ea821dcf6c92125cac61a29286a7a95162214431e5094ab145892ab927a5c98acd7c905335a30f)
(k 7 10 0x689bc5490568b3c2c5525aa7c3443ba543b92b1dd2a9b648849cc1627733c356a10c5b222849aa7317262be44eb459a4442e5264e96c4969210a7d4e895042d058a7984d2c354b92d8c93383eb24f33d0e662ac5530f))))))
(br 123
(br 146
(k 7 9 0x445194fb3415f197c88c90cf94aca0a56a354ae43561e1ab0f519112e5194f8409454b947117c89ea820a7639fc4423e7e95c3d52c511a28d5228e324a88c9c44a911464e2996690f2542a61e2a622716a8a9354415193c8a554a8d8a28c9b0fb191023c9117cb155ac7)
(br 106
(k 7 11 0x192f92a4849119e8a4a6d5ac70a4a24a92daf9888a0a729f81dd123c9d692c715d5b6821e672f984b14878c72b6125b44ac8423e9551871146953b8f943c9aa1ea912aa342c258b2b18a11f95b24cd4a847cc656b2457b15f22bc62c7d8f31)
(k 6 10 0x4ab24b923e424cf43c84c7e568c92b4265ac50a36288fb151963ab45c84da54ad638b95487d2823e8ad1ec5ca8e7af9071a0a7aa9628b9051cf58af916a62b1e3311)))
(br 127
(k 7 10 0x2e463a345a9925c9c45c98f190d14652e0f98cae4c5518851371f162a494f1910a232b10a78c9e5098fd0d8ead1f23145c98ab1335059f849942cd13a4ad9a95344126b93267a58aa61e07123a9554b244f92d7c83b9ad52b925a162a93e4f2c55190512a82b448f91f53926cd1053e92ab10ce3c8999e4ee1195899c53a3e999e50aad0cd0fab12b43e5493cb163e2c4950ee588f2c549a8d8f25)
(br 106
(k 7 12 0x3445392a14729b6842a5612c527a6898a388cd18a66ca5212a33d4acec9e98b110235124ab1c63992f91424aaa67a4a4b104a4f2c71414e4f2f9b6a8c549f33d62894aa4c54f5a31f18a0cd3898a6d23e628c938cd462a558e1e4c9314a109562abda23244ab1c294f22569323caac51421e49557b455325192628891c4c52bc3898b1f63862c7c62abda301)
(br 136
(k 7 10 0x548b9668cd272a0a8c569473d62be45a89b2a52a568568e3431525b5f242692a362b1c0f658a5484962ad6382647b1428d9ea559a27a3e546a95c8b525c850f92c5524ba3c84a8d8b2b08d26cc5668cd15eb9172c54a8952c4ad3158e146b914562ac55325)
(br 146
(br 84
(k 5 7 0xc90ae6496562cf462ac44759258a6447c9315d725891f23ac923e2bb148f89549b1c3eac4f2a3)
(k 7 10 0xc51265095ecd1722bca327423d5e2bc9d3ba6d922bc2c4f2a362c342bd7228c47546669c46692e9b648972bc5791712e2bcacf2a362a544e9460e24698aa38f8a35084ca6ca0946c557b4464866a6d3219c791431ecf2850c53ca8e92254d1334b113662949254b11e686ad0e2468a0b14f2a38f8c511a4da655ec7))
(k 7 9 0x326569ea54b912a2c58f0123e57b447c9a2089848f2c73463e2e45c82ba54f9b69e45c8f9a494947d2b0995b14628b531cc5a48a4b1cc5428c54989b3163e29c2e4c551a4c315f26889528cb114e4ac745892b0963c7e86ad)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [107, 120] [105] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
