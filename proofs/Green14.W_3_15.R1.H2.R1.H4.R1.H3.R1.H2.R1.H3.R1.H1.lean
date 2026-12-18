import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H2.R1.H3.R1.H1`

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

def rootR118 : Nat := 0x200400080000000000000000000000000
def rootB118 : Nat := 0x20000000000000000000000003ffa00000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 118 ∨ x.val ∈ ([103, 129] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 ≤ x.val ∧ x.val < 118) ∨ x.val = 217 ∨ x.val ∈ ([105, 107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 104
(br 84
(br 97
(br 125
(br 131
(k 7 12 0x15e7b0ce579392e911474f29321a246528a89196bdcbf21a428710a49ccb98ea1a751e21c4e686a168a8a8a8caca8ca448cb496bdc19e8a96aa32f6aa1c4e894d443bce4e22b4bb49837ab55e23a96b550e95)
(br 106
(k 7 10 0x48aac9e81e5271d97d5c2d895126793888ec4d66770f22522465a1ee3aab4ab1c1b4569fc9149bdc474a11dcb923a713c8910ea3d9513b81e46d37d1d2f29c752a9709cc351195878a4487a8e8899e5a2b487913a3a7e9599c338a156922879ee520792868e7b23e9587b9dd5e3a1232d089d049cdb61f290bb43e8295c44958e31d4365e87)
(br 126
(k 7 10 0x21491234598d62fa4c55d1c12636475e2559dc968f647eae25a7d1763a91356d153a4bc2fe2b394b572215e2870a63b8e20ceb93c4714387d0fa7509d3a9c57e17269236714aa5c4b491ce48dcf5214151a4b891a373d4e52d0f656ced2ac7)
(k 7 13 0x105167471dc488775d9219cbdc5b4be3892ac70e67b8ee139b6a8a9d4396d3bc956381eea11e62a9d1428521e9513a43956ef05d4992a4bb14f7111155150e4a8f74994251ca392a7731c9ebde361266721a7713a2be8a87978a7aae871def718e9513a439e4254f7398875c8ef2558e8d9cab424282b1d1a57890a3a3bd5c36a42f74983a9e52ec1))))
(br 95
(br 121
(k 6 9 0x10f3f05cc760221c21de221d726b92d2c13b6d929de838436a277a1c7f0f1838a786a8cd73b0d61de6b438fe434f15183e99d2f2b)
(k 7 11 0x10f21b2b10e504504ea62ce4f10eb45458516562561e8b42c1c4392e24ab9358675591d0eb2512f9cc7d01075a090b070c5a48852ccc5928789d6025242ae4741075214c5adce60e6745bf49592e10b0d3c4ab12e4b8794b21a8b2ac0d2c54591b2b3388b112a525455a3602a3))
(br 120
(br 131
(k 7 10 0x6aa1c2f8d6428a29c54d2158aa33dc488c5518c54bcf791cb40ea42a1c45a8e8b0d14a0d6f32450a5153b628711ec850f63b9741ed2b239415a61a4ad428710fc1844d16522472ba89ae5e1764891d230919d9bdef25)
(k 7 11 0x474d74b1471b14649cd75b07b46c6b3a89762c043ceb70d1e60a590bce024ecab8a5c3ece6b1e7051e69d916a7a1c4fde6f792acca386731c877989099c46b1c8ea1e876a818e7b1ae9610ac73792ef3125414ea31d0ac103599e4a1ad0d428792448562a8d4f2b))
(br 130
(br 149
(k 6 11 0x90a8b0d2e50e434b92ae4e639ac222b9ab8ab938c149490a22790d63e9bcab63bbc5c88da358eb309137848a15424851a11b0d51859a1a852444a875499e496a428d638c112a629ed2ea7)
(k 7 12 0x14b46c93d6c79ab70d15b7f8c746caba7831eb6ad25ef386acc519fa49cc109755bf61e18e5ca8a516b66b1fa7b14f1b5681bd167721c970f68da9de71f0ce869728d897a1d275d8874b486957511732f0975c956494aba0bf61f130ab7e843ae446b1c638b925ec72d8de3fd13a59ed5a3fcb925ec724eab5d863c942d92945c7de6ef))
(br 135
(br 131
(k 7 11 0x43495b1c244a2a24d6ab06a95741358505aa639566b8ea544589d53853a7492a8ab9282d54381d8f69d0d6554f6c7116d53c88ea8a9d05f45b55432f14e508c7274d53c92518e86a14a55188ea1a7521429d3a5c83da569d50c94167252e51a4ad42d54388f8d6ab24a274ab3565aa14ad646a89d46842a1c05db0c55253da74d55084ececde28a96a255713)
(k 7 12 0x6b18e50a1cab15701045b550e2358e214314f2ad1424bb041ad8e2148d86a8d4f2b0468f2a3638d5438c721c63aadfa1826a9164395f414ae4e1fa50a1d660639727927696fd53c7c4b982142ad4e88d25e1a0f6a721a4ea1c5461a2e64e53a34972ae4a252ab2432710d1672116686ca51a51c9dd64a2a97290f62bcd74150a1daa1e52d14e59a35010fa354d659d05fb13))
(br 85
(k 7 10 0x11d6a9fa05793848cb58ea335c7c7ea4e2f8d512a7b19cee25d2796c4c44dfa485136aacca09826a84aa5a770f235895a3f2d4ab1cf608e6f04765a6b4a8a0bf5393eb1d46ef11d4ed8e246b23f44ad8f67a09411232d6a8772a27e86b6391f3bd04e214a6292a339765f2a229495a08891769518e91969ad4624b4f2241dc67a08bb24467b089137cb62707)
(br 145
(k 7 12 0xd512a51a9c0d7251fa28e37551470d538929aa458d767555de1f50d2aa92bdc4e85b0ee8b6a98f67838439ac8b28c6a863c7546ef14e3fcd645a02fd8f92b24455d1b41cf73998ead0ea31d5ad559a341eead59a1a8f8b310d51a9e562223de4a6728dde2527b95ca2a760e49435c7c25523071161bc6751bbc28cce4bcadaaa1)
(k 7 10 0xf310a28c9da44bb4ac1c7ba3e9591d2462692849d0a2452a6f0f7459475f2bc6c24a42cacce41d763bca779a74a285d234d2174958e893c7c4bcb70714643bbde615e93c7d0744c4690a2ebbd22d51aa7e8d54a91b898a30f6950793db154e97))))))))
(br 137
(br 85
(br 106
(k 6 9 0x12628d124ad04518cf2b1663592112b413bc3c264ee509414aabc0eb414992921ab1967414685dcb52ab91422246b2565a2864225a95176579ae8291)
(br 160
(k 7 12 0x9392f1b1124991b488bb4ac1c4892a24c9d2448d1224b91a7d255fa6728e25d477e875454508d7251763b94295839ec23a8957892a35723e83ba4c8da5d4ac1096a3692b252a1bc8d30483afcfa07d83afd4aa32c288a2a2444ae9a245fa45828ea166fd1225cc951a0ee8d24443d7e3f95e1cc6317d4689528970deaf0de404c98fd952ab7)
(br 70
(k 5 9 0x41c2fadc35a5c2e4d65f99c2dcc1202fd1fab93d9fe0ce19cbeb748c7c4952d4856e59)
(k 7 11 0x25648a6448a8c82adc608955b852c844154a2dc87a8cc13eca6da4b521193298a8c919d0728c324a190adc648a323e77ade5a8295d23531f6454af2454224c95236839fa7d12a91648b741c8da0f1514a41d432dcfd4aa465b1d25a64a224b62a29ab73f511828bb0ee3eb253a494a2bec4760e7e86b92c3c1f52e48c14ea26497628828b72ee5a649f45d99291129b48fd8286715c7796ae52a7b))))
(br 93
(br 125
(k 6 8 0x8d2442488d5c896a45aa7f16e4a5452e4a091a42c365e2dd434bdaa8725221cb9a087bc6c7bb552293)
(br 95
(k 4 7 0x1727f28c21b2f50d072aa0a87)
(br 135
(k 6 9 0x571bc3564e5b8d5839fc274b93560e7b15e868750c9579ed3a3244ea852a2e4d5488912e51a7725e1dcc1469fe235720ef2f41d434e86b2cca19e5aa051cfe83250a2a36c2accbc51d67a0d0e1a87)
(k 7 10 0x77a14950fa254a6a15231b15e9d1262350e28c3e8b7488489ed0aa107b2b9728d2389124c87172979fa8d2d893a8f1b1faff16e51a8b0d37c1428e828285b8ae7b16e771fe41d3a86a1ee62144e9dc4ea4c7fa1ebe4344356e51c944883de5a85414fb1b1fe4ebf4dec9))))
(br 89
(br 100
(k 6 9 0x22efd0f6b749426491085a39eca2a4a8d39ca43e9264695f2774315e8acbc56c950f0d12515efd3d8735bbfc3e87b4291a19c730ce238ae7b489073dc42a45271b)
(k 7 12 0x3f4b725ad528f1b0893d9270512928f1b48a565451b5685b9458392d6acec2dd0739882bf5724e896a1cb96a9ee1e2e49d3f47bc6c56b55f68d1078787dd147f93b15a391d10a91122fb8d892c34174f69d22afb5692b2a30d16eff15a16e4915d231b828514ce252a299df64750f96a1c10e429ee1eaf6aa8451a0abf))
(br 81
(k 7 12 0x52b048e91b4a522c5095314d58e82162a92c6c57e3677b54c548a848691b3152209762c6d0d56c1462896b14c194852b061a112c11adab0f27612f3b8ea020fb0d95afc5684a87362ca41ed2162c6d22c9)
(k 7 12 0x3054a14a48c6d8a9716e5c8348b7a0bfd0d07b2dce7290d24a5231b29629cb6434929ad2eb95684bb0486922b70a7a58ad4bae657052422e5151ee91948b9a088d8c597a5c3f573170955c87f2443f9e5aab78e90d18a5bc6c4aae602fb0ea5150a31522075a2ab42827556abe1a4741d5f62fabd3a0f6a7094d2e86838918d9ad0d14e83b148dbece6c9)))))
(br 127
(br 119
(k 7 11 0x3f4c11e4236c77e86d17d6e9511b9ea420d546bf44ae42c1458c11828d18a6391f1d55c8c5b92b1437ec75165dafc0f68fa54c551652272952fe4a16ebf1255b95f48e72958e8929ac29f4192a84459571f31642c90ad2de5616e24b2160cac5bb251612264bf464a56b7256c155921267255d8a0c7d2501a54333a488b8f8c195c85e705)
(br 149
(br 95
(k 6 9 0x474599568d08b2ee4e7ba3c9294182841525a099d5624e8f24a82a1d76c1092a5c909541f51b0545adcf3)
(br 89
(k 6 10 0x1e287a9c78b1c0f650c961e3cc1558f256482ac95e2872468788db1ca73588b43c8431646f714d5b9e629c2f94f418d91b28af37888d0f731ca78d9a64305)
(k 7 10 0x33aac60a5c609e255b1c5285bc852a24abb3de464943ddaa62c849294a6a8bb4ac75e211aa0bc45056f4528e1a69aa28b7a48ab156b7156bba0c860a8f08ed2d21788c751521828c13cc4a9239298af1063bccd29f8ac9a463d06360db4160c152648c90c14829055bc3d16a7)))
(br 143
(br 85
(k 6 9 0x2354101accf23469150675ba544a8675fc9683390d62dcfd4960a16f414aa4441448c94953db243f4f23f45b9fab90e633c957e3c48a855495e2b724678bf52b1d)
(k 7 11 0x3c50506b82a5c304d61ac92a42f329613d6ad2cd71d788ad8af359418dab430682173418dbce0a9315e414f6325058dacc2cd1a304f34b88d7e850d4592a4490bcca592b1d7885ba445b9415257259bce0a2cc8a8eaa70a72cc6b90c94428fb05255921fa670fd34b24608950ea4a8ab4b5b853a4aa49d44e52e957ec757e8b))
(br 134
(k 7 10 0x41422cf391879a2e1e1eca1a2e0aa70639e721919251ab3d1164e8d550c861e4944395e45a9f213dd921474fd4394bcc3ccbba8c960ab30c943c64cec6492587d0d1626450e1e50d418eb04469438eadd562e428293a766b11a8f43c9576bf)
(br 95
(k 6 8 0x324f32acec64a1e3267624f1d1921a61e85ad82a8d30fa1a2c469730ab438eaac19d162646715146a76f310a4ede6b34384eece93a1c429a51ebb)
(br 89
(k 7 11 0x34ced1b122f143c46e4650e1e2870f475e20adc6e82c9063bce768dbc50f909ac0aa7b2cebb22ca18791d43c1556746aede21acad1438793b90955928708d97679d451a236f307b46aede2f723631cad122f3a08f32be9143c64891798b787d44a4a82fd9f88f2dc22d51879ee6608e569931b1bcab43e8705)
(k 6 8 0x79bc48ea8282aac82a768d8b39ac48cd650e36f11e63ce3705498f14150f324a1192234aa5a55182d0d16a7)))))))
(br 92
(br 85
(k 7 13 0x23f25093609d452c8ec7d82a51669591d778915152d3f50f8fb54282d58f877a0e75256839ded5a59e4354fd8e87ec763e2dcd5958b73543e8f28f2768ebf48a1555d5598e99c7ea5ad50ae5bbbc17daa5bbec8fb1a541c56e3bd1f235fa88895c95110eac1a78468eac10918fa3c88bbe4f050735b88396e75458b74a94f4ec5da0353157a784593d0447c2d9654b1d47819dfa608735bd8d1abf)
(br 95
(k 6 8 0x2548293a4aa1c1eeb74a9a48288f99c595b90560a344bd271df3b1df1d5b81fc7452cd7250d69dc5505609d43051608641de68f468c124a8f0ea799ac4798279c150ebb)
(br 75
(k 7 11 0x47c4abc477a57050829eea529e56254304d62951f5f22a8286b4abf41ad4a23d2a304fd0d6f382c9e3e22b3351446bf4a29aa255fb2d095d15e7057790143c234f243a0a6ad14529aa4cd0f3f52b1d7da2c4155a95823ac13554a4155a6b8f8a50d6d51ab2d15b05778a5354439ee15f4582ab5f693)
(br 70
(br 89
(k 5 8 0x3fb546a9ac5b9e67e8799ae4a1170f6aa1c79bdc0ee3dc954579879d25fb05)
(k 7 10 0x23705125a5a1e82a9c7d8fb77882a1e873b939494fd1fb0553a2c47e9624afd16e362972b14bb1c7c8f96cd6257630ad3ce3e2934f49e565b8286b0fd35d8c8da3e77a569d0f229cd65260a5b9188e9cc8296c9d7da4c92a0a2bf2541453eaea298f23958479aa5d24af7123b1a5487a1e0e7783fd3c415fa5155a6aa1df6bb))
(k 7 10 0x24c24cea529ac5d83ab04fd3ccd6870a0bce3e11ef3306570510547882a3c4151e23cd57da1d762dc3c4fb43d6e953543588aa7260c3d4e75458950a7222ef3ac141acea3f52a28b2b1ee43ce48393b5b90f1d6abed2679)))))
(br 87
(br 125
(br 142
(k 6 10 0x1cd0e1ccc7359d435a94c518a31cd6314f25f0ab274c73c90e4b845e42ab31cd7490798b8c91e27997c045055645532568bb24cb191790aad6e95)
(k 7 11 0x6b3dd82568c12b60e5bd045992a2dd2e31cc13f50735929569a46495a489211925049190bc51659cbc2f92f18b21809ec5b87d314f6176569a48da0e5bd052f269113f497adc64a0e639ac348c53d9e4be24488a528b9ed41087648a08f6f13ccbe0345))
(br 131
(k 6 10 0xd51aa8b0f621daa3551627576a12363593b598514f30124494a4a97c3d1651576f110e21a78a1e762b4315228e9ad260f69d13a855db24889458aa028e85bd042ee8248b546ac752aab)
(k 7 10 0xd6970958ebc41aceac911b788ad64c0478a0a64c34648c98090f86a2c2b44290ed55089964843c3d1d41421d5a21e876aa8425e993a8733c497b1d0a21cc756b264a3f51b063cbd2625f45475324bd0ec980acc82a36414f115ac9359412441d582a70f64c8c95bd144b9423f5e264c75163f4d546d0510e2b4d61be362b63ac915a21daaa1598790b74ac747e941475826a9ad571f)))
(br 82
(br 142
(br 95
(k 7 10 0x7893af321a225e239adc43a642d8b77da768f145aa9411e34b4ed2b96a8c0ea7f19eae0cf254788d1172da3d8249c35c5d464fcc10891ceee9d8fc4a839ace4a553bd6e23c44a8c969fc6712a469ce0eab)
(br 85
(k 6 10 0xb331c23ce2c10b34c863bbdaa23d832125a23c9ca429685f21bec505e29692d9cc7d6e0eeb70e6358eed563a548691b3e98a4b446b04bcb1c60c7cd60fa38b0460c7d1e4b42fadc2f92d35b1ddea3)
(k 7 10 0x23692a8cb716e49546b30c7359072028f51b04518a31463550f4b5826b8f89518e6b2568da8c5198f2377a5c1aa955b92d2ae90b052625b1141ca5a5ad523566fb093438565418fa3d463ed6e1826b0c135a8d8e354799aa1564a8712b6aa4a8da8d66f1)))
(br 147
(k 7 11 0x47cef146a0cac28d1e5b89186b87a8d8e8d10e25680c6d4622d2a314c7358f3122304c7959bc9596d1ef11466088b0d231d472b47895a8c518d6c712b96a0ac577a5c48a563c52d4a85197dde304952570547895b54518916ab1c46926c135aac0d73b80840467a0bc65602aadd1219d2a4ad0147d044953933a3556bf)
(br 95
(k 5 9 0x4b16c6b20e8688f0c12f72d839ac978082da5c83925435ee6b79a8c089a091b07359deab)
(k 7 11 0xa3146c709528e0f0f10f458c730463cb54646cf320279cb5de97090c04de31e56244639ac2556e8b047a46361bc379e6c131cd6a383bc40ee871e26aa556e35412f2b404d6c149bec6aa0e41cef3ed6e41cef6388092247c1d4620f533543bd2e3ba0ec11462358220f0f20e916ab1cd6ab0853544290f6ad1d1a4050f06f459018dbc5460ae63a8c4ad0787b544c9aaab24a29707a0895a4af36abc4d6b3))))
(br 142
(br 67
(br 106
(k 6 9 0x1495993495146ef25c2ee0e19c8b59c3c2e8aa4a9668f85da3d1f2ce4af10ef4b8ab974954598e0e27956d492557647ca4cac22e1e3fa8566fb)
(br 74
(k 5 8 0x11f116fb78adc2dcfd78afc49b1c48d1e13b076485b9faf104e6464346b1df623c789557ebb)
(br 58
(k 6 9 0xf63f4ad7dacc5bafc5397e2fcfb5da7422c50accbb87880ab4459263daddf62ec45add7f0d1662ce1e7db1c5f88b538a72fe4af1)
(k 7 13 0xa32cc23cd6bb08f31d1a50ab44997e2fd769d202538a74e8bb25c8d1665dbecbf3243cde2445f664c045f992ef3e88d20e53c3c809defb20229d46c95686395131d662cd7641ca72ec5458eb387a341dc8f5d8bb4eafca895a4eb2416e3dd2d6623cb311ebf5dbc64a5517e8389d7d88f31c9d2b6922b54e31cbf3eddf15))))
(br 74
(k 7 9 0xc711f3ed6ef10b751a5c5d88da8cbb5ba84839072848ba0f614790706b96b558e4ad1f41c2b8be5652196bbc17ece1c6b228642fb5baac54453d3ba8961969ed561571f15696a3707518779f6bb1de7da2c7d89c97c96d9d2177aad6ec9)
(k 7 10 0x2ecb32345d966a1166c90a13bdab21078accc92acaa1de83aac508a099d56b331cea25cab156bb6a8a123639b258a6b056b1d1a3bd56648a72cc50ab64a15650bbe2a47c55942ef6a8539df2d2848db258aa3)))
(k 7 15 0x11b18aef18e78a0a257058da9c789aa10a6acb58e6b20e08d96b1cd60929b4691bc6b96b1cd53c65618b2d2343165aa118af10f153941958b78fc1453b2636a311a5383a8def12858a07562a9d928b14228494b260e41437b25debb1014ad2a4adaa254d512d6a9ae3e49432464d365211e3594341929253565a95838fd484a328264a550525a90b55deab))))))))
(br 96
(br 98
(br 85
(br 82
(k 6 9 0x2425fce4368e240889a0daa2fc7fa271f1fe406274b31d1a106d547493292724b6024ed1387890996ca44c5fd8cf54863a4a451d1741c848e9f5aa99)
(k 7 12 0x19c3392efb23a94c3c958973dcb42628d568bf8e93117e89c74faff2b27c8a1c848e8d596d24aa8f228e5b394491d247310a5c752347d0f3cce4879f63bcfb39c849c8d51ccca1ecfb2d4cbd4898a30d713879065552d8e9071218ea244863a7aa0d42af))
(br 81
(br 122
(k 5 8 0x2944e51224e8343d330d1217791741877a5e5a25683878418fa45a657ed508987a0ac7)
(k 7 12 0x265290d595afc6ac3c8f9424e64647c94c1e1e2561963646cd6971de83c8c94c149c9aa47e530f93819532aca5cd54a451e530543e269107324489a766d11e44d3b469c446c8b9388389895bc479afe768e926522629da264a4e28d0d523e56831293590147906f111a0cf2b4051e41afcd21f44861e83095c84ca3eafd32a5113829e22249150906af))
(br 69
(k 6 10 0x17ef52843990f348aca530548a9c7d8a7879231eb0f978732564a4d577c8c949ab0f13b4bbee4205b98ca60aa51ea434f121e97a5c4bd06b77d835522798389712150c8d053c44a54a40c3d4eaf)
(br 73
(k 7 12 0xfb0697fafc17dea3552948a843c5052fcd21ccb498e697a8970f23fcd7232530548a9c949fe44df682ab489889a5c4752f4ad2f231293384a4932f4bbecf135829d27256c7949a60a257294e43ba0e539cc1d5322ca5d7ea50d60918da9e5a0f2a720e0a29c837891d2424b96e7b13940a45f6af)
(k 6 9 0x1eea55f863bd54e1530b32f35a944889ca65ea10d9ca42f752adc4094a23a34ca4f15088122e34a3ac748abdf683)))))
(br 119
(br 130
(br 92
(k 5 6 0x2448b1314885d95d1aab1562668b9593179a9421c8f25e5225c4bdd44b8cb43cce82ad)
(k 7 11 0x1ea8f29cab12161a267fab43d90e23d863fc3ab0d131fe3d98721488ab468a71860db217fa8463a94d3592a629dfe3d49155a24438ad3cc5d9569193829656488a156a8c50d22ab2ee2608d55a44ad0a7285163dbcc2b4d2bb7f850a9c28ca72ace231ca795a44538a329c8750bcc50aec5288f21cd22268a8ec959f66748ab58729))
(br 125
(k 6 9 0x484c712e48506f72fc7b98e2ae433b23e263573f4c7888bf12ef70bf4bd3e2ab90d55b8975584192f155dc4c508f231e42226909dc4889190b1d56c3)
(br 95
(k 7 9 0xab22abb25621d9655834a5d76ff0bb509394e8bb2ac691464ecbc4854655b5532f509db564235489ca449daa949ad4622b531e693ca4ff65828d072926556a508d3394a257154b9760ea6ac444c65e6ac55162344ad276aa2d56b9)
(br 145
(k 7 13 0x4c4ca8b11ead0c332c8b948c75ca942966293a8c3554a7a823d674c642a51fab945890a944550eb96589911b529ab273d546970ff3552f1274c4ff529417a9ab2145890c9cff6586abd54635569242484ea56d2449d4628dee4ae432961a844698630e2a25cc37a8f56a8b930c48a94f51227e98ed59e8245ab271aaf518ec351894932a5272f5127528a128e8f7ab5642ab)
(br 150
(k 7 10 0x8a9f5771318e23ea36abd427721458469ad464a596a52667e9965dae4244bb619ea2b2f55253a2b2912963649c295e65db0c8ac4e52226505eaa3146485e65652948b0daaa102ea45aa529ea122d51aaf53c86a94b2718e2526f93b0c47e561f672f551835532354b2a52820f24cd1daaf5908590f52948396ed5a0a529122a7aaee26ab)
(k 7 9 0x3d4418b2a51598f86ac9cf5a1a44244e63d448b55131311a2346a9ea893687d2952e0db1b24a8a9ab132b215cc7a19ab21489ac7e8b93f5216a83ecc62a4549c9ab217a9e46a87d041add22d58992511e37c1cc718ed56184bc4d315292b2243ece5eaa3))))))
(br 126
(br 92
(k 7 11 0x4ecbcbf7d9598fcb4619567d9115fcc4879560cb43a5c20cbb97bc53a47c30e3e48d968721f134685d88fc9cd698aac4c51647441a359623d434c5769d5fc9444e1e44df61f698a6447d1d4bd31aaa757f1508325d5e47c8fcf4969010cf1f93afc476929e89196c4d56d50bb20e620975782d90f2f418870ca8346cc55b05)
(br 87
(k 7 9 0xfb498ff4bab47d8a782853c15fe5591320daa3547f9ab0f1133eaadf29114629c833ee5e928a0aad0f3c447c98bee7a3ee5f553a8833ec8f9f655547989d60a890a791a1e29a6b4850744d5621c92c1ca778913485f699)
(br 97
(k 6 8 0x47a34a721e7d95b491014799619c751969155882a454e244871f68f569e41aa918f90744ca7879257890727a2465b1f44d56f9)
(br 127
(k 6 9 0xbf41455ccc7881d6aaa75f844922a72b60b3108982853a2ccb2acbb5fc942ed7e131568fa48d052514144c155713)
(k 7 11 0x2ee0e24abb4692e2ed7e9d31cf1146d51f63ed1e234fb4e95920e8fbe55641cfb6a9231254ec3c92996838f98faac80b5453c164e9109d8797e2248fbe556274bf3ec7c93248aae2a054cae4ccf68955a460a0fa9d16e4393d504fa0d7414497ea323a9e889a0883264f9032cb6828948aadab13)))))
(br 91
(br 125
(br 87
(k 6 8 0x1227707d4887544aaca4a025ca2c558ab3e8489d572932628ea268289d9a47b7b88bcc52d4bdea1225525c5598f1718ef70a586cbe4283)
(k 7 12 0x454d51160b69091544486ce5292569cc8676f741a944985b418bf1064155652cc6ee22cabb188322cab06d41916a59dae4968c798a422e65e2ac225567110545ae445d217ba0ec61ee4865e8324c4993236922ab2f845506f7116bf126245562acc7272f741c8676f50d5264485695761a28e677ba9486972974187ac34d52e5264849d84f19e8691097998449ec8348d1c3bc3c535224bc7d5713))
(br 95
(k 7 11 0x4cae4f50979d8b943656a50496b6ff132f52e4b60751f4852dbfcb995a4c1aa7d7a87d21a8352a8c24a6910aa77f832a65ea265728b11a265ea3d42662655227313e91d21e36b5499115989f43686787a357220c8f0e619c6d5ca354aab)
(br 85
(k 7 11 0x11f23a938b995a3ed51311ab1d8382fae4ff95d2c2954e10653a44a5958f58fc843d5413e92729493bd4389412827cd2deb0741a8c538af12b47e82ff3d5124c48fa57415c8a723c93a56832e54a3fc8fae51b0507ac85121aa8929d2211248b54f228e8f9f46aa244fd47a5a0d4647cf523446922a511a4488348b565a08fa46828929444a525ca360a0fa285aa4482cd456186a0c4c91a449de1f13)
(br 130
(k 6 8 0x2bc2454eff1227fa1b131134692b47d134888b26295a268352ca45791f4ac48a1ea77f89128e26257413fdea8914e4694ab9)
(k 7 11 0x5dc1c5dc4c8f15e5294e928bb89c6c8e9ea4888351b546a91e8f8b989a5c284895184c94a8b142bb3b88b5390d12f2e4c710e9db55eb2b0b92bcf2132bb438c743547071720faa3285aa1b44caee1b1341c3c439425288728d4e0b93c90e9310e52a2ca38f8a32e44c4b6458248d33151a960ef1)))))
(br 70
(br 147
(br 85
(k 6 10 0xcb41c2e48e33afc475053385c9d4673686b878c32954620a41539389ac28cbe96b2d22244a543d0590c7c5250735906c7)
(br 81
(k 6 12 0x1e23c50547cac348999294b072fc415e26a90f3c505484789ab2b358bf459058d88291c2b64a9714abf65c7c8f8a583bcc41a363c495c148392195c3cd6c7)
(k 7 12 0x41a1c911e644e3e25aaaa3e6d5fa1e63ae421d96459251f447b0c915da8425d9630c41d0ebb878cb22625d972910698865d06eab982ab44591f3cd9620c8d82fce64bc84c735a4c41a428b08348d1e4b88325d7ecb348cb2fc4b97e87c7c82a1ef331d72a5)))
(br 161
(k 7 12 0x65aad251423c64a8702849d3baeca32ad2228c4eaed0f1311656865a44c755bfc20c8f659164c5134ed4615c8999c7f9dcc755863a4c8b11e31d264ed4671039b2d1e459173dd264ed1f5198f2134a9421ca0dd60a01150e675fb2c9322d4a15c8f1057fa266708f8b89143ccf630ce19cda49505488671de1e71558bb1b47ba26fb1770f06720d965d91632cbb22e662ec8b87afd3ab9)
(br 175
(br 137
(k 6 9 0x25b071564987d28546670a350a1c494d697083528fb569428512624a67558ab0ad2459687518ad244c30d68da8c2e51b28c9192aac4b4ca24b1d2b68248b2d2f1f)
(br 127
(k 6 10 0xab27699aec91a7ecb1970d2422ec86922294ad28642cb438bf4b98f2b0a52b482ae5262e4bf4585299c33a2c2849ca94ce4895a8765833afc92c85571f)
(br 97
(k 7 11 0x2ae6725c8507635b1c4b8ad63895a3c35b1c47aae3a07731cd2a50eeabacc7c5265a9c9390c7979ef299d863cbe3a474a4cb428cab23c96b30704ec76ae4889d9092115ac7478c748556fb28249521a4a722263a41434a94abacb2cb39f641d2b798fb6387731c9741456a1e3eb9)
(k 7 11 0x92a923dc83a8cbf9492b3ee42690c743865a3ea315a15b071171f32d4687928fb19651c7cc70cb4b8fb90847c1c78c7d464a4ab9cd7e28d8e6952c748394f23b0732ece19df625683c7441d265fc35e62ac55c944f54baba1e5f8cb43a944b8915584ba45274f8f84ea4d8eb9))))
(br 92
(k 6 10 0x6b558fb4999c5f8d697196871ee3dd962ae0e7da2629483a2eab11353d068eccd7e156bf44d078790c6592343e0e47499836a0c6b95c350f5fbcc839f6c7)
(k 7 12 0x65aac50a1c419422acc7358690aa9943c941073b95a0e4c59625cf731c3dd261c5470710f28cd6bf10d5f879c1490afe62cb34a9443eae4068e638a53541bd43251c4528c743d5a29525519a4559e60e0f2252715258eab7d8559e448d05519a596c31560bb7bcac55977255f8bf21a8286921c9192a848292b5fa944acceab65bfc32e0a28499928ad10ea112956c146589724cd2a521882ab449a950b13)))))
(br 147
(br 42
(br 85
(k 7 11 0x28d023e99c5f90565a0e899cc28721415221d5126b086afd134e8a0c4c9ca624e682bf415ea4942960b4390a0c1c451c951e23c995f89915c7abe506274791ea9912b4954390a0a91539bc518aa9f53229c82b2d2e105484ea731ad1229c9ca426b14e1aaf524b2135d043594353c15224146728c78a0acb47c7c224d6264892527a94390a0a915387ac1d06c7)
(k 7 12 0x9eaaa2161a7ab2c1ad4e10d354f32b0f26b518a325d7621aa31466b18f2b12e4c9464bca344d3abb41c3c658c7256c312ecb53847a454629c4ad1e35a5c5cb2c2e5968352c1423c21ca0c165635a9d8625c36a9caf65bc421d4e13936d554a17355173415d8f52644ca9546bf))
(br 56
(br 120
(k 6 8 0x24c2150e1ad865ca9c3e8755caac27586a310547897256bf49880a3cbf518879466b4ad0610633afd56a5)
(k 7 12 0xf5494c706d31c9135c7c92a8d131aa244a1a3e9d7a85952c84809ea5590d3d596252a583c8c7aa02177570ab2963b3315612f2b32cab52c847a94aa3a08ab0b95588fae459529b4a3aaafc6185fa745fa5d7624a206caa7458619232513af517e35a95461224b9ac83a0c5c925555222449752a9c3e94abf55c3c31c8da44a32aca5ac856dd57214a2955759908aeaeb1f19655c4e5305))
(br 66
(k 5 8 0x10f45a851312e569428f0f195916275768314a788a524542cb14232d4abf)
(k 7 12 0x14346d5728c41636459254054628d560f951cb451bc50595a3c22d42559ee3c44e9eaab1ea92a8547070f18e9f23d49151905618a320ac3958a3416361ea911870514a6194195a872155a9c5187d5087cbd53a52afc788f122ca32ee0e0ff3c4b982cad4e3c48310ea165bcc7890f20e0a4163620b1b1214894b430fa44c1d56c7))))
(br 85
(k 7 11 0x9cafca34853af52727fa267d1ea898f91ff39878d524a9ca42f53fc53c4e8282a444845063abf9c87344c33922ff18f3b94a945f91d9ea0a10533a4c8b1057fa3e6623cda8793d067a0c4c538ae94c1522b9)
(k 7 11 0x1dcf7134eaec2e4ff45a9c06f83bd4a59d90d1e626a31fe5c841a4d4a08b87ae54e21a834a4f551c1424e261ec935c89117293568830ce37a4d4afb0c71170f7f87ba757224c41a8d4af117210f45ae54e51839a4ca491d9c9339488f90b2c94a8d4abf))))))))
(br 120
(br 87
(br 126
(br 125
(k 6 11 0x23f1d09162cf45e899554bd1729d3284cc04833a8892458a117011928342cbc133013250a22461a458b2125e2ab2f98917486762e4692648b9bcc747e3a95)
(br 143
(k 7 11 0x54cd590a4c5e92264a8c9e8c9519671b03ea435b3792e7b1462dd2a4b87925d0e29d010de919091d5994513248c948ec049397cb929d928b09d254ee07b82ae4475fe48a54d6ab20a28a851d4d54888ea8d214e8d50f9989599c9d44e5aa7ca445c9f29c869acc752acb)
(k 7 10 0x2867b0f6484d75b23a28d931b03db252226421d92914293ab3246a188ea567e4e4b93251d93b2c43d16314c350e3613b51c5d6665c042832349676283239893b0831ad5665d064e2771749c4a93162c8c918831ae772524b755193112a8dcb44290e4ac9eb248caa94592c3c496765da0e5f07)))
(br 98
(k 7 11 0x14e9ca0264c843ed8659a44488694288907b92a4566244c91121ed22b38fa8c7f9925591747c0f32141cbc96a521165712641cbc28491979ee7b90cedf6b735429e622443c992931013ca2e5e28492a45ee08594a4b0f4041be721946f94a4a910a5a4b31448854b52548b254628c1aa9145d8d2b07)
(br 91
(br 101
(k 6 8 0x1454847742a6492925474fe10f1d6a9450f73142a848e8f74be4a46c43c7c50c850a10f1f0ba7cc95aa9123a2ab3110e41ec7250aa7dc7408b1d3790f1f489393ec3546948c7e4295)
(k 7 12 0xd5284912948e9fe9514a474ff4852aab0ea28cab529722ed42176873b88b2ac98aed2a1432949494a4b3b21b2712f8b93b52e4b3141c1c12f8f85092f4c97c8390d1421d731d3a898a8a9325e8792250a0d0a21e97917273217ba0d4a47c9cc5c90cbc87880cbd3990cec8da5e43d1f9cc752afb))
(br 63
(k 7 10 0x2022964aa30d24e94280b542e4954cbec4be3a3de3624221e3b6721b4724a86bde8621b7310d4ea0c2caae4ecb13b969459492f22f3112a6a8832e4958bcb4195423553a276835292b2929643e5f25a8887a8c8b20cab0c9a984ad050655b2e4f07)
(k 7 10 0x46c4c9aa51c7c4a8619ac8b4288b2031b2acc95186b09521e1e8b2acab0702cc9522274950a0c94d543a444a8d548aae3e284a3142419929142864a643250a4e92b2110a6a94583864cbd1d92843a5cab8fa44aacb)))))
(br 92
(br 78
(br 126
(k 6 8 0x5fa5f1d07b32c8b8ec7c8da3f311769ca6222f394c428c75f623acb12e7b23a938fa5432d2a2968fd2483d465e30c8ea2c4990ebb23ea1b2d7f25)
(k 7 9 0x24f6504ac6cfe12b1b26421d2acb93cb43a8fb47d4a254fb8d92724f1f798871d4174fb3fa55971d0cb3f8cb938f352c34296cb438cb2cdee21f2f20e30d7e2fc5de3b2f659fea252c87cbc3cd6620cf3478911fd2f65bdc99a1e32cfebfa1845cbc24e0e479e6f712630cb626516bf0917b91d5f8f397b2e4f25))
(br 99
(k 6 10 0x20cfb12345d257bacc1e64e434fd0e2478ce49c2ad465f251e67e9e50546a9c0b725478712cd321c4958e233a35e621d6ea5)
(k 7 12 0x9932c82882aae4a4c897a9de62550565a34416562ca3e20a4aaae4a4bd254c8496366b11e53cade64149565c9c55892a0c92a2d7e12b2543421cca8292b1f6586510ea5272957dadc2ac6b2fe3e2fcca21e4a0fa3cc55a451b1f82847914fb24e8eb2d2afd0f721d1a4144788fa197f252764ac1c8291722ebf3ed074abf556bb)))
(br 97
(br 98
(k 7 11 0xa515652bec6a8d552afc7e8798da9c0ce714068e3ce4e4acf340492889216570f5f8348f28d11b79a144acf28da454e2242367244cac07195d15169dc3c3491b0124a1126722e52f312d11729494d653a460ea3)
(br 126
(k 5 6 0x20ea329c6aa924e60e2cca714e5991d5fbe64a9d)
(k 7 11 0x65a8c6a90d3890d6585992a744957e12ea32fe56a517628cd50a743964794e851cac19d8f0712b63946695288f2cc51976a118e25cc7959f63dc9488f92a1aa383a96be8d04b8dea352956294ab17a0ce7d0ce449ac389e680a3d4aa3838a5038cadaa4750f23af992a7438833a94475f29d928a580a8d7e0f31b3cc4788535b1c486569d2564152521636a353842a8ca124283a1a1568992a759727)))
(br 82
(br 91
(k 6 10 0x2fc4e4b189cdb676f72ce8741bec988877d8879d9434149555b1c0b73b2ac4c5231b14c1ef3b86a0e0e112ab24a80a624c50d26286bcdef3b5f88fa2c79c6c45a371d20e4350f41d168dced66a3)
(br 98
(k 6 9 0x4bcd50b3478b3798b36ab1c4485fbcc833483dcd2f3928899c89123f292245f9a64e2448d8e32910796a367ba2445cf75f91b20e8b599a676a3)
(br 99
(k 5 7 0x23af3a89fc28d221ac4b4d73b1ef2b79a342553251835c9daaab)
(k 7 10 0x29c4793223f2779a5c08f379c438a0e8623e6b11f406524acf3404d28f13241d2b38a0e4ea3038a4d326a9e641d0d4ad4324a474e293092cec3fc75321131d0fb276aaad3a22eab4ac95a1a4360f3b20e7b8f7474e34312b7b93a43d01156673188e99ce32751afc25692c757e7b82ba373b518f722441a3a799013cc83a0e76a33f8893dc8f9e645d073dcd247cf344a8d1ab3))))
(br 127
(k 7 13 0x13f27427ef72451a4fd6ea15db2c2ad8ea711a21cf74c8fd1eea15d8a19546b46d21414afa8662bdd220659e74348bdd3ab314e50976197271435590efd4eafc658d532d7e2fcc7538c732d563dc1ee8d4cb1d66494cb25482a4a6a8f721d968d5d8c72458b2b17e628552fc5fbf4c5538fd315561e4952fd6e09923a957e96eab63848acc2fcda48d0c5e892a3acb5fc9c23acb5f8bf558bf59bf53b1f)
(br 72
(br 147
(k 7 11 0x2369322c234919a5161146923636a303e6372b1168d9211c4d71f12d1c4fd4a8949a58b0709e91c978f90acb51af409531636a3838c546d4e23c12a83b3c951f65adc14683a0c4aa9d922dc4a9ab2d63841d25a09258ea3e9535596ab)
(k 7 10 0x3f4c7196264d509d6abec558a32ace28f32e8632c4ebedfabb19613265a184391b51a364a1545190e657eacc1471f3285999687236a3928fb29ccb3a8cb6a8cb15658d971f0389fb55139b3ab2d555bed2ab7))
(k 6 10 0x65a847e927112fd65a7408da5c94aa0c945a34d551acc4a892892a34fd2aacd3232c4c9f6fd4eaec538cb29ca1a3e7d996650bb32cab254c8cb1aaa3508195577daed2ab7)))))))
(br 87
(br 126
(br 125
(br 74
(k 6 11 0x4c45dd248aa2f390f244a745686526576809314063e20f4115a809a51d20ec337c6c2dc2a6b748a3a89264de244c34763eab139a98511963a23b494e63eb923a4853150490ab31d4189cab586c7)
(br 78
(k 6 8 0x32432993490bb24c7b32ae442a0cb2a2a47593211519791d11d48593412932fb3897c75214b62f13)
(k 7 11 0x4e51d14564af440889d1444e8a8564ab4828c92f4f2b91061e63a20c80a257a2367956856c141e6b28aa0a4165e875ca5c5981e63b138a9551e497b24ea4451d131a9aca2761e63f458ec4c2031fa29012e6ab2f484ca2722f92f808bb326274542a649c93964890a644b89932d64c98d889b255612f32d15154157291)))
(br 100
(br 137
(k 7 11 0x8920eaf92e932cc10f3b4891d4c88bd1496ae51b49862a4a9dd1437c6d466b28254e5a9d8913fc48ae49d4192e11fa2a9c6b0a79dace1e7b1722e52e0de42acc8e9f5322866b0ff1950ab31f5221412ca0c1ee86771f53abb14610243d7d3a25a6b24a2065a6f14337d7d2227e1ce9f8351ca0daca39ec4b4f22e4d7534bb2c4993a25a92d05222443ba74969f4c53794524c992749109d2464a96a263eab)
(k 7 11 0x48d0cc518a244d68da8c48a2c448a2a8d0a4752f4c8b946c3dbfd22b310a4852223aa3287214eb2c359251d4ada198a2768ea8d212365c98f2f5992165c045c8b33146b11b3789d639049298b27023d553a62c754614631d073b2ee5f071263d8b94589d65832d3b1d1164e4d6659574510a0f6a74e8ab62d65462031b22e5e196ad2e60a0a74595665bfe431f))
(br 130
(k 6 9 0x11f236254915dc4c5d90656b2c4895a46ccb4288b2ac56b2c29d2256c84878cb56d263e7910622c8faae1e46cab48a2425b130f656c7e922b465aec3da4662b9)
(br 85
(k 7 12 0x1fe8ea545c91b23a48a8c48d727c8aa674a9ac1123ca0d3a43d8a4552547498a732324e9dab23591d564ca565232d23a19cd5ac8770fa831aecf414ac1c23e8923e794e8a0ce45c923552471d2464c527476830723a48a471f4ab2c8ea4a494de4763e2548ea248f92a6aae45da3a6aa644ea4a4a9aa919687922432cf244a568313)
(k 7 10 0x10122d1f043ae67a90b2c8d91b8091b22c8da9c5c9ae3e46c8dc0427572bb8988722623b1f43a744097289843c74918fa55972d03feb67b5989dace022449d1594ea1c27676a30d55d8bb3e8c735a560e146355222cd3a7b10a2e4f9488b93e53abb8982dd77134b86b0591ae0e54d455651d8f9ec2e63e1728783a2cf30f)))))
(br 98
(br 72
(k 7 11 0x9290b5922683ca494b546aa5c5694641dab232421472535507948831aa799cc3c909252b6530511b90883a145352f41adc90ab65218e6f20c1ed8e799cbec949292261ed671b428fb22c835b835a4c570ca6f1ec4760e8992392c6d46c9)
(k 7 10 0x10119280d348d89563ce447d2ad50b24a83d8b787ca5422267dadd1223e89a8c44c835ba859223ec94e4106ab898c94e49cc75f6b72b4d53cc849c86aa0d01968619ac4e4a18386953a2e1e17a44486cbe430f25e96c044192a4b8f9204f3397d845a8446e5e46e2647cfb1ed1b90a4c20e7b949070f71ee5b138da8d9285))
(br 91
(br 125
(br 72
(k 7 10 0x5d979943bd4d1b11b9ca2c1925f224ad3288297d72930793251626480a432f06fa9ca4ca0f27b5cb2c568f74bd9250d074bcba254f70768734822a2aad1747aa2b395c89cc541319dbde2b0725a2b6722b53990c3ca187bcc69a9cc5d8e831219c8b3c753b04ace6ce26290d35392fd4e2e0ba831be0e2425352b5327a9cd7e3eab)
(br 66
(k 6 10 0x950ee8b1427b25ea991613b34a55064bcad25ec928b01498a13d994a283bd15163d86494580995271b1769ca0e24283878834043cce65f0d08a4c4d2c7)
(k 7 11 0x992e45caf447d565c98e950835097a32c835689323eab087d0506c74a841a84559964e506a523623f41475569536c844a8955c886a0d42236953dc8fc4d214c8ad29441a842b50f476525c9f20a2b93e672953094543447d2aab04aa0c8b24e968fae4f315)))
(br 101
(k 7 12 0x44c8479037c7d2a14b251423eb546ac562624b6747e42912261aa91aaa62254913543c9223d4dab9b38b9122958f8990f29123a48506262831f26a9bd22955588524431c6c4863a5352548aac8e83d8de1ee3e89ca4f948b55432d142448bb254ad3c8795cc144855a25e7925e854c86d2267f921126620f65719418e6249a2a15424545047b89a5f2504720dfe4a489a3f2132a140f745899137a9f522c9)
(br 131
(k 6 10 0x11b2ec508f621af51aa2457279458911e486a85770f0ca4a9aa25428506798a9652244ace44aa272d125455793d6961ab410ba6acb6268348aac9287720d0a08363a165a0ee9913141a4455a862ac9)
(k 7 11 0x95414a10f2909422e522c9242264f223a9cc54a1c852aab12614648b24a101db554248a0cf60474a9223bc3c3cc148a92590a0a2146546e5aa113207b94a62969f522106910ee41a1542c95d941254d508335542528891e52b210795087c984794a887992324f2774cc542654d354fa5854d28b254485d14a2ed34449f252c9490847a0a5ad541a455713))))
(br 147
(br 101
(k 7 11 0x9110d328f3210f247cda2049921d232d28a908790d594a444c9067f96a84908acce42731f51a269d24a8fc8682033c7d469d1ea928638f9aa9196aac429762ecad90c141ea7d47d2221a21c638fd149c9d4488fe47d4650643254e9390cb4548432a8c41a4456942419fc243414e9221134c68a28e4b415098d0ac9)
(k 7 10 0x10f14656c1424a9151921242916aaac87905146c98d8ad35482899508969ac832aa1576244f928c90921a089196b555713099414a151841992a34590532636a70c74350a10abb4e86b21a5c9aa8b0b23550d42aecf20febb50833a54d507a9554689a444aa263e5069d55886a0c9192524a8551c6c2848342aec1432551aad9307))
(br 168
(br 125
(k 7 12 0x254a13242562e7b83a90ac997a6444d1d4865e4bd391224a966419dc256364e9734f8b8952e5ee46d1763ab44752197841a54a12362ab5f9492197a45eecb22a8e94f438bfca5ee253413e4a9a771d4a92d4a42457232c7b4ec765f07)
(k 7 11 0x14a1a55a48c1445c56bde4aa12025c8b390f2548942494a1568a12368551b2445d762ec97d1e1e28c3ca52ad829571305052244d3b475587521495085948f2ad8294f27e4948397d9c7ad1cf764b2c3d9764759632daa2e489a4451a742e5aa5191d89cb5562946a8bb94a1aa11e4ab8784c87956c54519320658acc4f550a142e52532e9643e5e7ba44454f232d0e20c1963aa151a759307))
(br 125
(k 6 9 0x2745d88364a141dc35ae522484f744cb923a958aa64648a154c935d8b90f74853ac931d06ad09127432992879789ca428a9154852353142569edeecb)
(k 7 11 0x8ed9d47091524f7073dcbb28e7bb2c2ecad245662ed0622a90a5490a85970507b599472222e62b2f2731d13a5c8b96acb60f0f1aa173150796acb49d838489214b53b4765aac508a1568ad23685518f54752d15a508ad2150626573158384e9325584743d9c4561a7ad1c4549d86bdd96c9)))))))
(br 99
(br 85
(br 72
(br 119
(k 7 12 0x6a9e496896bd6820fa46cd739454e24a539568a0c7494c544ecf62731d41cb56e0f3390f2176721b46b94cb5aa9512794a620be9d9c87923a93c6e821129ca52451861aa9ca4a6f9393123b392fa749ca3a49e52f596a8d0524a2767229425b1d3da5425b434aa0d6e1bc7320d321e5292655a4b4419641e6831f236969adab21)
(br 91
(k 6 10 0x7913964864cae5a9511d1173dced2a224648f24492d1e47b9ca54befb1319088aa42c943ea251d27968952624c52b2d23a798389ca5490a0af57da0c7f91d3d4ba3260ab3)
(k 7 10 0x1eb3924b2d83a3ea31667da3f210d529e562b5662b4d57d8f5106929eaa32560f5114e28c539f7219d8ad3550715a4c94e92a363a08d41a8c41b55ea27aad7fd0c494a0ce5463548dab63e27a50e4282ab54e06f2826b9c9c46482aa1e6b1011897ea22b2834e8952772596a8e0f27)))
(k 7 12 0x2b44ac549d1053263e23e8e9e446e828e9f5defd0e25196e47cef11a4ac1c0bf2d468ef4b52ad53c838a5441d0677a8c16677c84bed54ebd45253123e7dc84f21b4fd0569aa839ae4e28cd515a519ab21779310d6ef2629cc7c3a95afb7e9e52a07f2c87f234e229cf244c84354ad378ef3da542b5dea34eb0c16f0528c7783bce56e952662a0e2b3286475de9928d3aa5))
(br 125
(k 7 12 0x439ee910fd3c93a1154389990d0d070f33948ab45454356931275fa2444a915489faad5bae45b88ac855a51c155223cab49d439ea20a9120afd1fa8710e9d5caec4788f3f5724e49d9aaef5288da5422a8eb55223bd3a871392e5fa4753b77a3d5ac30832367ca728d4884c4aafd244b94c88d244282b7488ad1233946bdc4b4969949ca356e87528fd3dd3ab3)
(br 100
(br 89
(k 6 11 0x7aa141553256890a65fe5cbf43f87123a9092d4bd2192a6496a36928f712f3dd062f92535cb5eaa346892cbd1d24a1ec4b65e8b9ee837aa8d6e91)
(k 7 11 0x9583865255de930b977ab483921958b912b1d49adc3c93a1ac7e9ec3ca4d72a715a12b3113195a0d2211f3da54435319d8f710a3dd232d95a0deaa3122838ff7789692d93a444891af501ae5a69428f2468a7823adc27a367612523cb64e8348c1d4625e475468d24e57d2324e7ea0d7307099418fa5cbbd3abb))
(br 130
(k 7 11 0x5392959a441debb7a8ef6181ecf2fd244488913cb0d4e9525211b94a14fd1ee8da44909fa797f87791a853f4a28de911497ea564452114647d25de7961ab447c468d2ef5186912f3cd1b4291b48a356612547d1a6b46c3892d4851b2b0969be56ef61a942dc77a2aad4888fd2441cc5fab9)
(br 135
(k 7 11 0x2ec1e55a2b4246a2969ac235ea2b495619e60ea31ea3fcf54e8ff568ff044a732d9dbd56e13aad5c8a8a445c9274aa744c87d4aadc5b92d2764e2768d2ddeaa383a0c7a8f5489721fab93d9271f29cbd5461ad2b20e28d0795a3452e3efd61a9c215323fc56adc4cb15224e8264f7210da2ec83cad223f44cc84ab510da3d50a18a4bca37ace4991732548cb45c9863cc7b908a50bef551a751ab3)
(br 145
(k 7 12 0x4861a7e826546912958aa7079568795c88dc748da9546ef09d5c94e0f74eae52612b6a91ea50fd2da9c0f2a72dab5861294e6567b8f28dab41e55a41e360e23cc8656c351828e5a215ee164c32e53a5b049c95ee51c6d6613ac313ab91fe25e9d5ca0c41986275730713221dfe21c9d5cacd768d)
(k 6 9 0x31441adc518b923ab741c9c938fd5c96f1f186939fa09951a458aa70a34884ad46910d244bd4a55b87b2dd7213af52e576ef)))))))
(br 93
(br 126
(br 92
(k 7 13 0x1aafb3248990e8d22644d222628799296c4c47c144c91ebf3e9052fd1a2fcef41c9c8efbc8ef3eec6434aaac83913879134bdf64951b82ab492887993073ed0e25cfb4a925254cb10e0b28732a5a4b91b0f12e51d2f43bec8a87792b262644d3123c388ca8b22a4c4ca830fa25ce244cee9324a4b55598a1c4c4ca23d3121e8bd0cf392a357e9d)
(br 97
(k 5 6 0x20aad27477835a55137caac2ad5a24297ce53afb)
(br 127
(k 5 8 0x41487a0a64a1c21d92cb0b34c93abf1275f99282bbc2761e828992759313)
(k 7 11 0x2549d06597a62878552548596a6410b2d4c93ac915a4c899478839f64b626996a8bf17e1f5930719235532fb03ec3c97bed3243df220c879dc593ec7d64c4d3a872720ca6acb50f0ca6aa423550efb4c90f7c8b328cab1f63ea75922ac64b2c28d1a2555664c1c46cab96a0a41592ef938235f61948da14d596a642ac46a761ef9059a8c978d956494fb196770f67d4eb262691))))
(br 78
(br 119
(k 7 11 0x8ebd479a2a88ae492a428e82fd322fd971daab241e5463250a524854c851ce444ea62fca38ea642663a4a4ab3d97dea4ec7bc4c23b252512a7a88f28e4e7bce441c7d55a65220fa991134b9ed7241d111e6889e41e546ab61cb41265f5c9114bc49ae49189888a4c97a3d86fb)
(br 147
(br 95
(k 7 10 0x20e659331d1465160ef935486a3a1e4c92668a9688ebd672445294e5aa7d08d4291d3e441a353218c2ca359623c7d6aa1c495554b459478c925f5510f418fb2d0b28d4c87111e7513936a3431a1d96b9)
(k 7 11 0x4851121ead13b3e61e24592494f555a8c2365a8f0a32f94546c1426f21d472564886cbca0c961e1325cc95111925597e5b131222e4a10b242a0e462446a95948a265197d56254265723e90d1f4632fa0c5689941a1e1e28c4897283042c3cfa5c9068764c1c1b52e4bc235eb21918435255ca0c5ca5c7fa46a0a5e8e88346a1d92cb))
(br 70
(k 7 11 0x495663550741cecff07ac1c83c94d54187b9aa833787132cd53bc4c9d9e63cdee1439c93b24affa89b479c3d7e4b50f57c43e0e658972fd0f92d4626b91f641d1ec319632d7e43ca324a1f687d0dea9924a90b2c7d939484b2d5418850bf5cbcc16626d5123798f52433144cb2cb3b894a830d47521242fb12594a7232d253d5325cc8d1e87)
(k 5 8 0xbf43c87a831303bc4e1e4843ba4297c74378ef137da4424e260ef138788322c419169924d7eb9))))
(br 72
(br 119
(br 100
(k 6 10 0x7d1fe8307fc148dcb4ba0ae7b0bab7242cb928969077bc4cff04bc864aa2c6d0aa11138388ed642c3678ea4b2d41496c4c495434ac856eab)
(k 7 13 0x4548da0e7149489a2a90ab492ab222a795191b90ce49488a9ea89ca51b2768f2e532494852b28f276898f544d0b29508b70b74ace52524a8aa422268d7aa65572d15a4bd295b8ad8a959056c9e872990c146188aa641e68a1e62aad196569294e56e958e84a63697ab455a3697ade26fb))
(br 91
(br 125
(k 6 9 0x12f0ca1e55a8ac848727246c2faaeee95272d527a82a42286a9ca52145deef5093a8832cbe5a107537b83bcbe36129a3975562b5ab13)
(k 7 13 0x12524e12b2796aad051ee17d3f43c90a0a2fc9d564b50f6a89cc3d05143217f83dd4249d572d4151f2b0f78d8953dd1e20ca13561e0a1979464ad452d106f746d9217c9d92d93a555707127329275084bc6c4c542ff64b2cb28831ee0de5f8da84908fa46d435f0fa4fd06ab64879287511de1e3fd1b3244bea21de37298287d10aa6a844c99449c3bd7d431b24e2c2c926506ab3565b13))
(br 147
(k 7 10 0x286ad06f55a8c90a4624a6aaae5a11c92aac8d9732b82a3c1566b2864a2ac4155a83a18551466acb65e414ab1565f8dc4c46d922823c992955584c5ef2308e4593911cf30fa280ae8594a0c8f0574291ea12b24c9466aaae5b070b3c052e969422364717c92a8592cb)
(br 161
(k 7 13 0x1ea41cf789ca48f1722b6270512559895839963de261fe365c851c4c44d42cb37913204b941b2410ead5c88d2e496b56270f196478871263788d1547943c74234933b90e7bc4d5afb0569136abec8f8b80f3413f81adaa7f96c4e0eab)
(br 70
(k 7 11 0x7b9aa1432d97a371325e518778d925405e6b308597877242f78dbec43891a1dfe1dc973dd211432d89b2c46cb92ae721669905750a165b071ee1e6f524aff24ab95989928a61972ad355f628c5ccbc215257bc6e2612e409aa5cd3c7a9aa5ca1cff24a2865a10285584f57dc4d9628c32d25949aa2b5732f04c5872392bdc494991428596c4e0f51)
(k 6 9 0x20e4bd0789837c74c325e8dc4df644e0aad09583883b250a5691e44d0765a8424282ab48bb55f646e261660eab))))))
(br 66
(k 7 12 0x950d559a642de0a127297dab4a49320f734ab49521e991de5ba86520fe4a56ea1146508ef236b74c9965a7d087a1d6643c149959de6990c155a226b73bd42ff12d2fc34c14c917e8f16ed54a87f0d512d6aa1d668d3bc87846c3490995f6b74c88abbc94adc193413e64e0f729193417788991f2d5b97d42f511e7792a4144688f77bed5a0fb4b4f2092f794bbd42c3)
(br 138
(br 60
(k 6 9 0x2651315a872e456942284ad15b132fca39ea7fb2cde7f0ad35451899379f62644dfeb709955883aadea414bf7f851a5488a84ad6184bab572ef)
(k 7 11 0x4bae4952265ca644c8cb7f9eaa109912a50887a5b494c9f62617e55a6492a85ea03fa657e4aaad73430ab1f6c97a88f226ab43cc905f21dea0f7949f626fb4c869264ff12a9085f7b92550c4a68f6189bd542b7094aac694a87a85961ca423d867a9fe69509493fc99a524a65af54c8bf11e4ca5572ef))
(br 144
(k 7 10 0x23cd2618c355a5465a26415de3bd0543e4a0ef4785d1f6f75b94324aef799a5ea2345592d3ec4747bbd86a108d2dc8797f251f6950bf87b550e0b787a2cf7051d1a87a1843a3d6e12e7b8be8f2addf2d7aa643cd423bd5a1fef3354799aa43cef4c9425f7a86aa64414fba29aaad43855a54a11f620a8f77ab58679)
(k 5 9 0x2362f51ea3088bbd867aa841756e1bd3212a4687797d33077a986ab093bd532d502ca35aab9)))))))
(br 81
(br 126
(br 97
(k 7 11 0x912b456a3446d4e65a5c809e6bf11f43d7a3bd0f101475569510f83a749622683a629d33877a0e8faad0543c20e8fb2c6b558a787ce52246c47a370522683c3c9391f1966f83aad5a790918f832d231f15a96c1d560ab8ec4c55c1e1e4748394b8e91f87a757ef9)
(k 7 10 0x6aaccad196599070f31f4eb243556613b0f5e95a23ead2cc418cb47d5a9d64856c145063a316023e55aab09926296a827955afc4c902504796a93a2fc44932b755c3cfb13089bbd6e44d7a132c52f48d918b31f31f41c2760e8fc9c96a825149d355f3138791b44e0a09583898a0e261331377add56236b347c4e98a2ad1b3164f070831ad7a20d5620416e763dc6d6662c4d9291))
(br 100
(k 6 8 0x1071f2378b78a8ad2cd0a28446acc1ee52514afc5636b7236c548c4c2526f4881be86bd12ab78a844d235997f4512b4189d97d7e2268d59ca50af5)
(k 7 12 0x8d7a96e833cc77966226d55ba443d48393996898917787aa26ef5b9869707abbd7a3d56610a8d3bd87232567792b3bc56b2c628f311a85598ad65cc54a05b9bc5ba16432b245ea49c1972956bbd870503ca75ea1413564a86ceccb08127479a0a461023cd0506f503ea76b62748d4cd2765b0e7250494955505aa4544ca74de1294e6833b48d0aa59584965a90cec234c59db0de6bf)))
(br 119
(k 6 8 0xf565af4649233248aa22fb4992b222fb32596b9116295aa294b965afc126ad5097e2453927244e5290ab5f6c3)
(k 7 11 0x3ec4360e659f6b925a3ce4a4367290afc1eb3924532165961eb3942886ce52179acc2b4cb117455064686725e7f23526fb5c9660e6ff3d46a9f61cc90a0d96a507d9fd261cc83092928ea469fd96192f923516b95fd0c196a15e82cb2d7230e461e6b92b4cb6490d4954327264c1c294b9838a56acacc31075ca2c2ca564b67264b2d7f27)))))))))
(br 92
(br 120
(br 131
(br 146
(br 102
(br 93
(k 6 8 0xda992544387f57a2e18f319793bafa349ea8a98a2e11e98a7e5e2ac9526676fd2ae9d97313e439733dacc16cf6abcc69f35)
(k 7 11 0x4d4af23c27c9d4789aa74af3196e14e57cd44aadc5395efd7da0c5ba56296a7286020b641adde63147f05b3d98c9398a8f1012d97e41829d4e362fc83a5bf53e8b1353d821ce28d276b72764ae6a7bb587b27c3f8e68ba6a9da351e2767b22e9da344d6369f7eacc5093222d2217122a923266a7d4f949165174ec87cd51a4acf753c0b69f9ac9d3b368671ec730ce39acc39b252aab))
(br 95
(k 6 9 0x4cc649fc4787f22d6f3b18643d1618d972719627e62fd04fb2cab0fa3aa2e4e1fa9f98b042c72f98a76bb07d1553e21c7349d3b3a88b13e95c9d3b558874ed762768722d86a9)
(br 123
(k 6 10 0xfb16c93a5ecb0fb46ec62ae4e9f0ab9383ed8e8d31646274ab18ea59dce493a772b0634688b20c6598d222dd274e85296d8e22d52f325ea7a761b52b48c63cbea22ad2f4ed52bb)
(br 74
(k 7 10 0x4f452d667b091246fd57b2cab25e0ff234bc7e283670fd41cbcaa50636bb1f62dd66404f32ed1a2ed922c2b4bf5062cc809773d8dcec43d261ed0643c4ea0d164bc20d227eabd962bcc955c9c5d87b2ed8e49cc52dd222dc7f4e88b2ac11b3b7eaec4ecbd1f31)
(k 7 11 0xf69f0fa46942bb023cb6554988d5d85b24c7b61aa4499222eccb20ec632cbb64abc0c7614c69649d3111ec3a4931a8a74a78a12ec3aaa5861965dd3d451964587eabe8a3ec7ec8ea331142235761ed3b4acbb3ed522450f292fd4eb0e5e2dc59aa459a771b25e2956e277493e5fa1e69d9acc69687)))))
(br 154
(br 102
(k 7 11 0x2764ae3e8dd841f53e2ac3ea7d1e5084793eab2ecba0f32ecc998e24e212b4693eab22cbb6091b093da4b622cbb3f96a29ebb63cc53309151292ab95863256b313349e568b12719e56ab8f8277613d8e2b30da4896a1cc9164aac4896abb8d83daccab2ee1ef928e47e1e5d92346d6654c2ee9e9da349f0af559171f0c94692a166ab9dc6ec22ac87a5459a7d47a488daee62fd)
(br 95
(k 6 10 0x2849921c4590ea92d4a8a2f092aea8832eae9d22e3e55e2f312a67ccec2632b4e9560c69d0c67e87560a7d961fa9d0ea5a9c44e9553145c9c4587122d6a2572743d3ac3)
(br 67
(k 7 13 0x17313b2b0f6458cbaf9f71f2ba4ad870f09f30ebe55df71b0cb9392b41849d875f19630d774f918389fa28582c387cf465845c7c4e53a459830d2d886b0ebe0f257b2cbb41931435f651495b0c80cc4659774f9184595f4549e1f2f0b30fd80cc6460b384cf495cc6374b)
(br 74
(k 7 11 0xf90f99ddd4fd1061f6479fc20d0facc367221e930fe478af31a0c5653e5bb2c418f6bb2e90f49c41a1f614c5fa9d0e61fc73156671ee9e11bb29ec328bb4b4da39a34f99dacc658634996e5a92713b3dacd8e4ed7625ac72ed32c9)
(k 7 10 0x5a95248d77090cb2ed3e49b043ccc64797630d610c67e977313287d9965dd25655661a9d1fa13e61b1c46986c128e4fa1efd2d8bb31d0f304fd388a707da090daca7c62aa499a1e7e8fd9893986a744989d2bcf627d960be9f5db265e1264faa44e55ec90fd98a769679)))))
(br 98
(br 102
(k 6 9 0x3cd5e2d52b26301222915392d0cf113045a8b68f05b98bf53e8b0953d83dcb5311e68f4688f2227b4facc2232b9e87ea56620b28d2565aab)
(br 74
(k 6 9 0x3c9faaf0f67e91eb51226396664cb47ea2246c7b10f2991e8b15ecbb18969f2889fb3b59cf44887b2cd8e166459568f5a9fb31)
(k 7 12 0x3d9969f23c6096a3ed5e54a4c8fa46958af9c8273173dde4c996845af662247791c432c8bb18c738c34a3a0232d932d1264594e4355f3911652c7b63cc65e182a708b32e4687abc45986a927229e1e95aae7a79095aad1a2bcb3488ab4f81f33b95aad1e4b496d847107948ce41fd525a89f48c4516f7)))
(br 90
(br 126
(k 5 8 0x479672349c4397e2473b49d2b3928e8d85993e45a1ccd2564731)
(k 7 11 0x9508f2ce473d11b478938fc242568dced2a7ba5f0d09dc6e7a236873dca2cbe1a2a69dc6d179890d45c97a57112631b3f831d764f448d15172f1168d843906bb22def0d38d0c1c68202e8e34b84a1c45afe8a47d1b1ec8497423741849c4958afa2e5e1ed87119eaa4202959c88f11f11a49493e49598823d2a5fce54986866abcf7a28f331c97c34658a92849923e76a0c267b27))
(br 82
(k 7 14 0xb71fc5fa93650499865f9c4b7a4c445bcb417e9f989495b672fd1262650e0b6f37b87f5fc3486a5a24c38d2c2ce968708f55afe8aa909f41926262fd458459532d4c69627c54a4c8789f4c5fa8b4384ad561b5070d7b89310654aad7ec110d3f9527e85250d38d44a984846c8de6bb10d498bb0fe46acd2a44498c8deec7)
(br 74
(br 126
(k 4 8 0x49d391965987b5da4e9dab32d10151e4731)
(k 7 12 0x23693d949d9512a6464ec54c8cab2ce3646e4f3d07f4c8bb31c9d156f7b2cc44ed76132bb2dca9998649673b1419da9f2327259993171394e993273f89396f391524ed175bd85222ecc92468bacd8f2d26249c63cc5324bc87c9d5124f4924e13e3da5e9d3f92f63ce6eb0d08f3d8cb2ed0e27c96aa27b598959e68f27a969ed524b52f10f97ced6e4e5494364f11))
(br 162
(br 50
(k 6 9 0x599113f516a70f622dfa9f0e2668711ecfb1f6fd4f8f74cb1c1eec321d1a48dfa58509509171b532bb10923efd469094c493c44fda493149cb7444fd2297aaf)
(k 7 11 0x24e7e9144c9435d95f0d13e57be45faa4578869767b549011b4a9434f2263230c795c35ee8d13e4c8795789323c792fd52bd091a228b5387b24e8b4f898be55621a49cf67da7c3ca9d8e132434e2439094c491c351b5107155d0d7623eb749ca88669eccb938833dccd5b9142f56e8757850a4c791161e4f61c47b5d87b61a1c4387145afd5275))
(k 0 0 0x0))))))))
(br 125
(br 95
(br 91
(k 6 10 0x25c8783fb26620751945d3fa563a9d13b3faac8f8871fe3a4bd2ecb23a879354e4929fa9cc5d0fb18276632f439254bc368ff170ea1b52a32c744365e8ec3e768b)
(br 126
(k 7 11 0x43a2d3e25c8b97c7c43c9f2ec2a49d61d565f11266a186723c4e92ecb8f835a6261a1c276a219c792a29d22cca18c9330eae97186a797c744a91e182479cd2612e479f47f5d89793e479334525ea1c751717)
(k 7 10 0x51443a76b545c442d516515f31d266879f236c94929ee8b8752552517645d0d3244497c75967f09daba2e2ec8b1162ecdb2524a4be2e7f4c84b8974ec745a92f1f65cd45da568e88bd8d3b9287529582a9)))
(br 149
(br 96
(k 6 8 0x3dc66a9cc724a4b9ee63a346385392f554965e15952c749dc95eea9097a78c712f1ecb263a5e76c5)
(k 7 11 0xc714e63d0c10f2f9296a21c9731d2aa929e276a7a5ca79799ac505496a87a3895888b528f354945a98f11668b52a421d2a5aa4a5947c618bb19d0f35978a7cb5312a31d0b1d463a50e77257ba3c2b30d494da5e98e24acd0cd3390e5392f2f9a86699c9aa5cc7125a8bdc29a1cfe47445cd49ac34968bb2d63a16a47976879ac6c7b9615450e9dc951a99))
(br 68
(br 102
(k 6 9 0x59a4b3508b9aa64c111f96917166419171f98818c36d56c2652563a22ec943c2e90f2acd48792264906951066d92adc3692a1b4958e9474748ea56623249905564a9c4ca566afd)
(br 123
(k 5 8 0x5550d1965bcb49dc940915868f555bc748d95588a4a2a492aaab78ed2c6096ec7)
(br 151
(k 7 10 0x45c7c8da47552871965ba54628835b9fa12ab73f66204ed552ab716afd8e89f2bc629fa97a78b45498a2bc4acc44b9162a49557c756e11654abc549554ac744acc41b4954b95f4f7ec7c47d0d4388757822cafaada4264b7aa89d318870b69d47d863a2747c95e4ea7c9512a8b9889915e4bb2e9f35)
(k 7 10 0x31c20dfa47d974f041b1d1f5b939106c77ec746591d5b8c97e85496f558889908ec5d662cd8efd32c504830c9b4d563a98add2a2869aa642ccce4950f3da36fd15e4eb2c2a63a98a1e4c51d8fadd0f4b))))
(br 167
(br 50
(k 7 12 0xbb23a96c6c978c518b1b9682ed1a3889d31a1c4ca54f78eb2c13ec596b0427c7bb2cfe25c9162c4423a8d92d4d63f594391f23ab3096a6b174756663d2c5565a1fc8720e3b674a85e94a38a5c4392ec30b245e6abb97859a559afd)
(br 41
(k 7 11 0x4751b166658c788841af4599edfa951520b53f50ec34e91711a3c8fd4a99d762647b21d5e0cb4452b51196c5095314b2fd030d3b5715e3c8f94e9ee3a8bcd52f2f1664387eace2e63b344e52d8d862cb45dcbe220b28d2a63af7)
(k 6 9 0xfe54ac32d0b52447f4ace4558c712a7b3f98b110fe3d8a54191e27447552b5176a54385ea0c599ed2afd1564f8f63dd1e41b04254ce26a7523a9ca6ab51113f9fa9543862c444ac75eecb)))
(br 50
(br 176
(k 7 12 0x46a64cb03da631d4ed3afd28eb723a51e36046a5e6acb26a98a5ab709722c5792e8d2466afd8fd6417a183174f9c4ba0972be8a25c2451aaf2763acb0593e45d9b51a9915e4753ab743cbca198a25f1149422c634ec756ef718a22d822462363aa77e89291daaa756ecd)
(k 7 10 0x5b8f7254b45565e47e5a9ad641163dbf63e92845d2c91b1e2345135235321259aa872f24af76584b95e45cbccd12e957e92f0f6952cc4395e659257ba2d6f1d11b1172f9a87ba2e866087f25e7ba2d6e0912354ecd14745cbdfb31))
(k 7 12 0x46c9f9478dad46195e13a57c5c26b254e8c338a5c5490f4753a57adcba1f48ea74548af2a51a063abc750f4ec94549d49a952b543cbc628aacec369323e8af27ceb45888b7314a9928274eab70ea5aaa63af705b96c7f43d3a21e873dd424445ac7487cd42dcda63c9532cd))))))
(br 128
(br 95
(k 7 11 0xf332cabb046592b45d82b50458955dcbd321432f659fc116b54c85aa2d823044cad597270d21d5820875dc745da8a9fc951f79aa4498cd2a5560a93a90f4ac942a4ea4acbd1665adc9786592f45cd63e52c8b12a36aaccb05a96c8b988951b5355dcbc55997272964595665c7e3a08b2648f3693f4ac945dce422e3e17b6347cd62efd)
(br 101
(br 151
(k 6 9 0x7710e8b2dc9396e2d50ea113522d1a6284d51a875da7c2448a6490d0751968b352d50eaf13e5e843cd49aaf4fe5b886c9408e6d43cd51a0db2708b35a356a1ec791745ed8c3cb258a97)
(k 7 11 0x55c22a5c8dd1c25cda5a8b52d846a5cb522c9c84a6a2be967911a3f53526a26aafa5a364a47d274743f63a3f63f450b236c94494acc9eaa2be86565428fcd4ca27c26a93a7e8a48abcea23a8690d8fa3436c9cfd0458ea50cfe3a53e46938978fcd56a87))
(br 89
(k 7 11 0x3f45b9fa21e11f3daa6968d928a9528a1a3e8d2a436952f323efd5aa1c44a562248da1f3d4ae7623d1b3ccb716744bf63a9518a23e8d9291b4751f06d3ba3f2524ac57986288ba765992a348923a8fa3692a556e27b2345c489124ac75facd)
(br 143
(k 7 12 0x5498ac10ca16f418d88d95892aa445bf6968711611a978d9321274b9b4aca44359163dad5e607b3b91f31087a5c754f10f597e8459128310e775ba5460a3621c8d8a935d849aa8b2b4987e96e73192af11295d8c7ea562a4fd2dcee8745cbc4a8a7459560fd35a7c16c6b4f975e617a95a4c8b24a7eaad1e25ac51b58214e8b2ad6ecd)
(br 149
(k 7 12 0x5da545b11d938b5a3aac4a8c397a5c25e4e24e974a95748c5b20c9797891a54419566d1659a63c9425ec921cfe236b52ed1a991062552e29c9708316d6a23d2f273189f14eb50b66490e97468cd0f641b1d8a25c5d1e44ba829514f4b16c4b8a7a5a1d52f300b6a725eaf350879aad4c652c87c94aba1f350ee1dd0eb546843c94358f231d0f52d0f355485594e4fb349acbd8ac1)
(k 6 10 0x10e8319a24f3d3348aab23a8b866c3c9fa1e8bd2cf68d83f4a9978c18bd2d0f4593d0eecd5588e9ed1b2964e4c112efd182878db0c608c166aae9ea7))))))
(br 134
(br 95
(br 91
(k 6 8 0x928eaa1a7460a0c8f86d1a64a9792550e768b23a60aac4fd2f47c1fc979b6ae23d5399c743a9530bf2f648958ec9d3acb)
(k 7 11 0x5dbcc274b543b2c8e865d5ca797a56c109acad3a0b69d2d622274ab22297a2d320daab6083aa744791641a64ab0fa3c9824ea7c1b4b54e98d9727061cad3a2749aaec93aee2ecb52763b1109d9588749d1610f355dcbd322d49d16a4e89d43c74c33dc5092e11dabcd53b2f031aa66930d3b27659fc49d3e475115582e90f255d8874ac0bb2543aede6274bb2ac5da9582a9))
(br 149
(br 96
(k 6 9 0x27cc30974684fa350eb5314468a554a6a58d3908325e7298d758b2f0675592e6384f88d63ce64e0d2b555c5291ac798c144b836a3c9d9dd5649c5a98e8d1564fb1506f7)
(br 101
(k 7 10 0x3dc4c97c4fa1c49d0611a873dd27369053dc4d51a871ee2229f4e60b272d841c9cc33fa744e9274a84ca0cab7b87f1c44ca350eb51476190e3f83d8a68710e82b0d1a1e44bcf64f91b630da46b0d8a2d49a9e4f70368bb599aa2295272a28a2ddd473d9864691f05e794fc164e97)
(br 121
(k 6 9 0x20c919067b9b4438f721d1a5b08d1c50e18a837bad4918872daa4468f6618994189c9e45498aafc265e11a62a0deec70b543947618c620ac34693b21c3bb0d5297)
(k 7 11 0x16a832ac9394e3ba5c315062a4794bb1c6195245893a2d6a2a47b90eb52d8bb12a53d27829eeb5558ab11abb30d2e4152f14fa08972acb2f71eec79290524a49e0a2a52a590ce256a23cb1e228f16a29412e7123636b54387f0775a98e8d4a9ee21e0ee7b90eb531d07432aa2d49d31c97accd65e99))))
(br 101
(k 7 11 0x2d44d63a9512a82d1c2363a57cf392bdc12ec52de6213ab7316cea185aa644b9829f08d2668a254995aabc5656ea19e65666a4d6129db9cbc5093248d2747d1a3d8b33f9434d5761542353ec5608469274d4fa551273e89f46c144756e4e64e951061c53ec54b83a9e6c50e21dc874ccd43bd0c41c9d6b3d)
(br 143
(k 7 11 0x236b32ac9788ba2a123cd1b4bc11e8d4c9e65bce6b21671b182aba79dc1171d5b9e646c8b978f3183270830b67b79d3e0a8912760927458af20a6296ac1558f31564b9b41d5523152e5b035c9d3e79ad6373d)
(k 7 13 0x11d22cf30f6bb16a638bba7a0c4768e93aac9788b13593c151243c23aa3964f34bc6c87c8c9c8970d7238dc9c9391622e1e55d0e7a1ed1b16a60aae9ea712546c89828a1c9498c6dee0f336a54b514779c8ca3aae3cd6b1b9e91b123798b58dcf43ce3705079aee4a0da5a8b6f38dbde9eb3)))))
(br 143
(br 101
(br 95
(k 6 10 0x9f092d4d3f271253e48b3e92afd12ab726a1b64e7eb0492a6a2a727116b79992d16f1d16f3516f253688754c9c9a44d6620ca8b5bc74ab9354150e4d50593a7dfa9d13249d2e22cfd18d0eb5)
(br 158
(k 7 11 0xab10e1b64e2ae9390e8d33a7c2ae4e122469fab343ad47e831a344f84f9f2494abf4a289f255fa67a38489357ea7c5a9fa95938174fd41a556eaf0bd2b29f1c64e26679a54458712d8b5c9cd69f46832af433883272679386d8ea556e06d24e953da0c910ba3685d328e29f6287ca541f6e234ab27ca7dfa97)
(br 149
(k 6 8 0x10655860a7cab82c9c49d2a4ce0a13f056099c9a96a2d4e24149d2d51a8710e0f655d3e38c164e16a8716a9513e49d17054692d0f72f1619a957988b5a4c158a97)
(br 68
(k 6 10 0x27d1a7ea1cb709f438c54b836a5d6f2f0ae2741ac697eabd0e1faaf33833d2c19d06af5b88319c999227ecb52e951662d421c5553a6725de6fd4a89abf4939fb2d18a938c99a94926ac97e99d3f05)
(k 7 10 0x19c388af4684752aaf275fa8709557adc4a88d3142563ab797846d160a9709d13a194274cb594f96d0e11a9f02ac9d2a82895415fa9d338950574ac9c4a8ca4152512265468951594a995fa875793511a62cbc285254fc1496a4a46a552f4f)))))
(br 89
(k 5 10 0x4f531495225abcc262913dbf4b707e9ed8e1574f3396e950ab8d89f7e89f79873254892456ecd)
(br 65
(k 6 11 0xcd08b31e0a4bc97ce4f222c458c724513633252a14e8b2ad9ab70b54583e556cd0c75666b05388b6c10892a73d3d8b7112a527d161dc8955bf42630533493cf51630656f3)
(k 7 12 0x558c12dd163d87b2ac5b9e67ea8693a2ce33d1fa3d8f32629eb0448e629ebf51665033a4c7b22d832b098a7a9cb04b755825e363fe56930f266a2c4c44d5827ed660a2359aab38857a2cab649dc13e7c96e5625cf613eb1c8c9713e3c99a5b4589c8f99599c11a3ab04b58292b66a7d568f))))
(br 123
(k 6 9 0x2ec9109d3f8368ea915b8594ac910972caed1b410c5a28aaa8261a4453d22f393c445793a0c69d3f8631f24a8da4312e4e9644cebe274b24a89736bcd1a52c4fd2e671334eafd6f1d)
(br 147
(k 6 10 0x1fa20d3a54cab11af34bc7410e9f23ca13166b3d0912c84ecd44e9b44ea563b2f0fd4e8f3164338fb354f84cc7f2a9fa972752b0512a1566d60818e3a434d53abf)
(br 151
(k 6 10 0x30464abc4d6ae9d13a26217f514d63a9d3f84e95f1d46a1c19295a8811f578ecd53a1315a66a1b459256a31d4698a971222fcaf2865fa763ab7)
(k 7 10 0x5793a7711a62a5cb706d8e91d53e6a234b70db691354ebf6968707721c97a7836a344b8da4e9fc4eadc25caf12e87b3bf63a9509d13a7f01a662874ebf44d47e8fe951b53ab78eafc2dd2220cab10f237e8872ceaf9e97e1354e9fc2ed2a46d3afd0774ed5e0aff)))))))))
(br 96
(br 95
(br 69
(br 90
(k 7 10 0x11d45d0d49c9c8474d30798a4e21c3a93f079a9c4435314e835c052e45d270a62fc1d3e8d1494748ecc60e1074fcc5f61e49923602fd13204ccbe631514f113a87510e3b9aa992360225697c5484c452349d3eef)
(br 126
(k 6 9 0x2ec1448d92c74839de4163e355f69f03ecd4d583be4524a4d55df11022c7433aacfa1074f99441c153a1154d60e9f46cc41b44511f4c48b3546898a6a8d3282ccf446cd5ab01)
(br 135
(k 6 10 0x4d49abe420aa727cea4d5054ece449d3e4546d2874b47c83cd67286a349aa2a1ad05454434bf35469054e93b40493c1ceaa90a9274ea7a9aa1d4d54489d868f52250d4ba0ab7)
(br 153
(k 7 11 0x3d50713a7ac9c5d893ce4ea50845474d55587aa0f3549d3e711f68686724e9f21c82a7672436124550509f229d6628d09f08a819288d2062a3a89f2347582aa419df620a9d86adc8a8a920a46a7482a2a759c855dff1549d7622b5741cb5c9d3eef)
(br 171
(br 54
(k 6 10 0x1554354e4e9433513e29c9f409c48fa023a9aa49d4b2be93c7e4a41c50c051f4366a8d1f686adc4a61aef)
(k 7 10 0xa12644c91f1aca0c5505549d4929aa8a8a95d8a10eaa921ab78e9f48aa3a9294249c4964ebb24a7ac768282a747da3e80901436124145593e7598a344093e41cea4752f20a43cacc622b1d2744f91d9c9d552475011ea3e91d47ceb3906ac74fb0d5b9290759c87580cbc3aa0a6a8416629f8acadde5b))
(k 6 8 0x41c277073aaa4474fa47ceab73bc838a72846ac264e23e86a7ca146853c747ace56e2732748dde6d))))))
(br 93
(br 126
(k 6 9 0x49cff94a628d08da788aa4e267720e77a2213a77989f480a0e1b626830f94c6264c60e06d164cb3d0a946cd60287)
(br 54
(k 7 11 0x24e1c4ce44cee3586b40a7c55d5f50d1a08a4690d52939170d6504a7271018b8ff49d3b86a8224ea790c869ae47579aa3c21a8d4ea0c10d0d21a6b46886a353a1c486a354a41d012730d10235c955287)
(br 135
(k 5 7 0xd69f26a40889cd435c9d3e7110e4d4f34b8869dd3a8d0791841f60e0fb0d7996d0ea9)
(k 7 12 0x7d4790d44d0743aa44bbbc9887118e4e26286a7c774689f12b8aa5dde11a8f20a875488aa3a4365e9598c26a814789d89da0a0b0d43aa419b314f92eef2dd5c94a62a090224aaba2f552848b83e93b5786a0e639a9090f213a43c351313f0733cd51a294529564b9c4338415314e9d4712990931a7e4e55d272ce93927318b6977782d91a9f13a41cb68f105868456830725ea0a0b0d2da1d5333))))
(br 101
(br 126
(k 7 10 0x4c5064448ecc50e9d080a351d4390147a942946d478ad4043b8da6746aac44c38c7489a34ee9706b0ca8299d0e415123c92920b314e883a4e8323c1e6628887994a1d4a26a8722aabcc493ca483a3ef90e235a5d1a9f)
(br 90
(k 5 10 0x9d26439a3427e9d285de3cc750ea9d39a1c27259528ea4084346a6a5064e8f11a11a77205de97)
(k 7 12 0x9f3bc4164e2b477019927318a73133a7d1a4bd2b49dde27c4f93a6313eef2dd5c528f21cc8a96d0e23d1322613179a761a8d10eef3b8235275292e8316d021de1c64e53071468ef20e8d11a40c9ca6672267796d3f330633a8750c677a1c46a0d3a0e7270e24051a77a1c5064e5050146a0d4a2649a8405412299e4e8f24a9aa7280a355615731cd4476ae83a3491bbcab8f549509a0c9d3e6d)))
(br 85
(br 45
(k 5 7 0x41c2dcee40a6483a247e96e931534ee0e47d5741d522567d1b56e44dfa8f)
(k 7 10 0x27c4cd1ea914f49d1e419b41c48d2de1e27dfa2346b1dc7aa0cda4f1124c4ad4751a1c4f59988915741d3e808e28d3688095a932249395a8e9077ca6280a35fa7326641840bd53249ca9113389eb330f7898f9475fe2864e6d0e23e8ff3bbf51e1b50f44d012770724a23efbaba1e3ed017ed8c3ee6227c81998da27c7dce61e3e5317e9c51a67))
(k 7 11 0xb709d368975acac3684be96877e887869ea6b20e7e8995b96c43d6e04eade1e5a93c468e24ccb53196e9795893c3c434a1bd64eb53f449d6a29dfa7321e2356a7ea5cd629c87c1c4aeae8398cb7083a7e96fd2d895a4a8ed5cb507325d1a45d0729dfa9f09746a05f693)))))
(br 125
(br 102
(k 7 10 0x2dc4192614f2b41d16c508b95aa4549aa628ef2a454b165a16e65234558af2ad1a6d11aa992c0411a5396f2b4ce2a234998679588d2a4eb5513246b163a2bc3a9aaa90ca7aade5af91332ae4560e8d14eef26644adc29cca83912fd45883bf47eabd0331)
(br 123
(br 99
(k 4 6 0x23423caf4698a2656e83)
(k 7 13 0x123276a7a3b2f0a9479232513a8eccc618c34b8a9498b74184955a9da04a91066d218156a99289f6accc40a445464a11eab20daa6d2d6c225c17d3ec325656a4c204579b51a5ba0e9729083244b54f8a197c496a281092ab6a2434696e25c5a922ab25644a7ddf311263bed213e47d041eaab47d5cda11a5b87127552930e27aaac1c4f5408f54acda839989f20a929642364a6d2aa52e4a7798a7aa052339))
(br 130
(k 7 11 0x24b1318f4f040d851f122ef286629de549615096f4789ca40a98aa1a6725c62c5c31506c7a79237ace48b8a3ccce20ca9f2b44e88314e8b3295a590be13e5794e65458a731d5a817e88b224ab92e63ccdde26657a2c63a0d6f31)
(br 137
(br 91
(k 4 5 0x31a241d5127aa4c15e893d4da83)
(k 7 13 0xfd0ca569eaab1fa22aaa994f54088a994f54891f468cb44a7ca09224ce2a4c5157ea3c1953e479063d84fb156a09f20cca2b64a7ad4418d3e41926c54885565b117ec5c7c90f8aa4a4951554899c752d088a7e5a65224f562856cbc33aa240d1c54c044495a204cb117e8912b488a5ebb77a5c3193f8d831bf65e3d9153f4efb09251deb5448b5102fd2a416e52ef569eaa7))
(br 151
(k 7 15 0x16a7ecc4548a71129762cec1fb11434ce2b4652252f4f25a18a77a5c5ba0e762d50d16a6acb45ace69e989745485bc447798b0d9d9011fb114369e1faa52d66279054d565292825ca7aaca525436760bb0da78315423c9494351a9f1faa914a6d09f29c97aead4234795298a5ace456a4a5758af98e91d244fd0977ead6627103f66265aa81ce0e9f29c975aa74314b78e8831e496926b52de72f5)
(k 6 11 0x894ac2a6234f2533b1262dc5f30e5656853ad43f53e5b952d5152c5448b71c4a4a2c38a4e0f1d16e3bcb73a8ef11d83bf54a10745bf453bbd6a23424c9f8395afd2dc30e56ef8acc4f5))))))
(br 130
(br 119
(br 85
(k 6 10 0x15afd26aa0a72b51559a846d5cfd24652889352a50d9c9045a8ab9d465a86aba353e24e8d5d8468eb3d1394d4ea8919448e72f54895c4444e51ab53a8b511240bf48f86b93d5d3ec5)
(br 93
(k 5 7 0x12709d4687acccf28f113469161e43f6268d47d7c4091346889a351e5b052cf4f52b92744e6697)
(br 101
(k 7 10 0x2841dd4a0cf2b50a2c5a83aad53a19c33cd4918b65950a3c93830d4fa5a4733262fd338fd088dbd0e33d1c2c71f33d5cb69f03d966562669399c21d3a52d65e621d4f2667ec9c4698b2d256938c54a63f594f886ccd5a97)
(k 7 12 0x8749c50a9c4e95b4ae6697139af93991835a444488fd5cb69f1e64bcf335a1e9655c8f29c8710e48d1ec7959394cc4e9394cd5a3cd422854e5b1422854f4b3db0c187572d6561132b27c3b93e5bccc9113e2366288bf43b92f3cd4eb5a5862a673143429cc3488674f93179c7c538874f96b2b2d91128f3111a29d6b399193312729a7c8688d35bcc12d8a49e664ccc55acad2e8b))))
(br 101
(br 126
(k 5 8 0x25de62bc87569160afa2e7b274fc7d1115a2b4b22348b9a8ab29e9712792a7d0331)
(k 7 11 0x8989f8fa1a25d479aa344b89cd1d3ec50a12b44ba766a4c64e47d0d4e44566a86cc51a11aab25c0cf1f2da7d8b5709d4f84f903094e455d0c5689f4ecd4e224b134e4408f386cc51a2bc2728d338eeab2569ca5c1d4ce4a5314e4e24e5ea9f62ccc4791a6289d9a817d1aab0b68f24e974088d1d486ce48fbcc9388d49cc54bcad16b5))
(br 137
(br 93
(k 6 9 0x8111e23d3e4244ce8e8ba1f353ba3428e772a6a3a0662fd11a43884a34ad478ab28e5565e5b43ceea9)
(k 7 11 0x16cfd0752748d3ba447e9295055220d4b25c5b46ab41ec4bc6e4e25d4b8ba7c49e22107272dc4fb1522234c511b4bc9d6b2b0974698a5ba6a97c3c29c972b66a2b5fa1ac4ba5e8dcd488bf5274f90f0aaab50f4394e5b25d52c31229983bad440a4686091236e29f28e16c8fa9a05fa8491f26a5bc3d4749c5689f5a88148d0e5209f7ed8c7e96e22ab))
(br 122
(k 6 10 0x12310327156adcd49a8286828326b5793cac9ea5a62855907415bc7c53cb731426a639ec8698a8badc9d4e43cb520c3baac5595a4e95731cd45a92e558c74350727106b709f8788b25e9386b165739)
(br 134
(k 7 11 0x28e56c7c79cac3d9162b5574308b2ae3ea1c9d110b516d4f311275d92715aff5596a0c741c9c93a1f4312e49d0655d3d4e22caf96c29dff0f0c33b8afbfd4f1868f9992753d8a9712753c779994f62aac4d4c79389716cb511ac7a7a0e5739)
(k 6 10 0x93a7d2b0811ec93a2cca95a9c2ac7b7f9dc22cc7b183d9c64e83024d235d2a65222cc70eaa99ec24559161dd2b498459562db366a2569314e8b0fd458e227cb6830b67eaad0331))))))
(br 135
(br 137
(br 124
(k 7 12 0x3f62a2bca79aa049f1063b8a927cd68d1eaba8a98aa849a98a23515315fa970ea25ca73d8ee49cc52c2fd35ad421d5221d6a4bb0c7e84e9c4554659abf506555434d51a0ee1dc8383cd43bc5542bb12e418ee5387720e0e11a7712e939ad6aab)
(k 7 15 0x21cb728e93a7c4488db0aa4157479a893548ab5b9dc1acc32accea889705d956a5ddd1a7729e6a142870d69729d521aca72ad8a2ad6f251865dcbc1dd765584faecab10ec35098b07059978bb0da315533b968772964f64e629b424d8aa9948af106ab29c0bb46a1c97358a125c3aa4d4ea90ab8f89721d0620e0e16c7b18aab53a7c3da565461a235762dc8d559de6b01))
(br 131
(k 7 12 0x2d656931293f676958d55da0c235760af4491a775586196c530c57a90d2bf3d4d48698a819d9dd263f4b716cf51564f893284a59da4e714189c96486bcc7aab3352b6a993ba3927314f5409873d23a7ad2d167905aa05261fa5b6182a48d9cd645aa04549fac34586aa6a8aaa479a76aca34294da40ab2835da1c29c469dc938f557a0d5613b3cc50cd51a771564c93a50a0d76cd)
(k 7 12 0x23a3ceb73d0d65591666845cbccd2289da2d0f0103cb1672f525e18eafaaf2f9c8a720c939ac2dca99ea5a5666a7916e8713e549aa62b36021accd13535a86869357c9c433506b71357c86a9e412d072f9cb15eb2b2724a64e3e4186b59c9c5ea4a44e5564e64f0d40462a02f53c84a5254d6b3010f25a93f7c8835bbd50e0d69323a1de524960213ef97aaad9b1f)))
(br 145
(br 102
(k 6 10 0x2a41ad171f0af4584fa3d77073bc4192535495b16024d5017a84c66a29d8a4053192a2cbb839dea114e18aa780847d5d017a839a448b0fd424e27a836b554f2da3c7aa0e0eab)
(br 123
(k 5 8 0x8ea1249662292ab939250bb92a846aa4aab549314e48f62c1c20ea1438a4a7b114c556ef)
(br 151
(br 101
(k 6 10 0xc326b2711f8e86d80a628706343abc479274f92741d5e262ef22a9294a9aa2caf43a841de874782bc9c50a1d161dc31a1d5eb505b778e216a831de5b2e88b20cf2203570c54fa444693580ad4d697)
(br 53
(k 6 9 0xa9434f5186488c515262a844c61a8dab9350934bb156b2b1571b484c351a0daabc05527ec7c5a8b57a96b224f5938a527c3691548a8422cee43ad586ef)
(k 7 13 0x959dc9729c2d45a9de569309731e568325615f0741aec6187a9dca716318c57939eaef41d1623d7641c83a2cbb4184996c639164b116a720c3145bab96a1dd8e31d065dd3c3d4eec3959e43f453a2e3e0768b2ee0e2d45a98c2ae84aecee31d068d1764792e50aa656139406e62d6564c4f51da2dde87)))
(br 158
(br 67
(k 6 9 0x1fa3f5e71f1facb0a565bbc9a90754a8441e4a1b535808cb0fd9ac1cca19677a0ef30fd65c7cc752a34838cb9390723e98a023ce1acb468cb47c80a63077e90147d0d4c42052ecb30ddeb5)
(br 53
(k 6 10 0x5ac74f54bb2c809eaa71fa548c5869eb4704bb2d1a549fb1f11e4f9563d4b55387ad8c65d3cb3ced2eef1964d44bbcddf27)
(k 7 13 0x16c5a98b0d28f2b07e9e73162c7c3f63e26b01a790d93b2c629fa18ea5354c508f469014c5fa27298a2d8ab5b185593e47847aac9f9aa346aaa423e024d662fd0a72ae62c52d80775593e8d5a94b310c793ca4e30711e0b69f25d9627ca725d163547e9c44ed4f8394e5b55bbc31672f5)))
(k 7 14 0x7eb2c658499865498a55cf39aa9ccba7854b0e570118e2568b538ab32d2eef06294335808932ac839d89314e8b20e3a171204b6fd102c52763995f3598c1c96a6a12eef31672f52562a4fd8f9ea2aa8a99479ad52b3d4c37781da2c83838ae907a488ec04da41e6a8d16a3d52eef13580a625a880d3d314bbf59687)))))
(br 150
(br 85
(br 122
(k 5 7 0x47dde23f39629e449c48addaa3160e4d603132662dd22cd)
(k 7 12 0x20e7535489adc6abbc13f136291377ad43c8808794fd2e26fd2022dc977788dbbc354b53f68f1f9e8f96684d4ea0aeef2dc40a6a8d329aa9108127cca194c535512fd22e0f673538813bd2eb589d8c8f8a7c6dde4ac7e8a76296f1f23e88a36ef08edbc67a5c1cf213b1da57076688fbf44d51a549fa1ad8a18b1b77a5c629de4749f7ea9c236028e8a724c9f0f28f1ac1e265b))
(br 75
(k 7 12 0x2968d8639e487958c51532f8fc049596e1ad8af526a928650f2810d69f8f8790658fa1dfa29e59494f52c67a9e58acb16a4cc80bf432ad50e3f4f22c67a9e48d91b9aa521662287065174791ad3e80cbd9614a32cbd76ef1254d51a779ea528cb6289f16e779ff2b13e62b2cbb998b708daeccb32a34358a99ac8165b15224ed1d05b62c442a54a2a58b017e8fd234c50eec332d6b13)
(br 90
(br 65
(k 5 7 0x10f2725ef51559ac4c21e028385b89a34409f247e020b67921e0e89bf497a3e899eac5)
(k 7 12 0x8f27c5091e11a8757b2c959138d84fa3e95c9c7ab1cd621c8d8d69f20e1ad8e8f6191f3bd074592722c3b9eaaf2023a922279160c69157a1d975f089d548988f839975f469131314893f070992cc05fa47d136284f63646e5e8b0c343b2dde5b22641d1a40498c1dfa0eaa744c639ad8a22735226fd10eef6187e98b1f1fa1d51f3d58aa71fa2bca762c1c21cff4ed4eef45850a1c21d1a0ee9162abd974b))
(br 45
(k 7 9 0x92a372b3d45496e62c7c176774698a1868729d531311a5498a4c43a9231b49898a34a95d89aa3421cea6aaa5870711b66a96979112972f41d861ea8f5dbbc1d60e23e8722621e0f35468468ea29697cd4ca877798acb)
(k 7 11 0x22c4793acb1965d91d4b11a5b93a629ea83036952174eebb898bb669073bc8b11d4c51677b2d0e314ef7accc4f8876591b13589a0e77b0c27a753153e43b2c49535839de3bdeabb23883a346a9ea83adc3ab143ba6a77b0c234c54f90ecb043a34c565a2e963d4d53150691)))))
(br 90
(br 165
(br 119
(k 7 11 0x21c0ee5bab9317b86b3cc50b2d0ec30a73589f2248d90198a3e8d11a4f3b91f14e83cc4e64baac5388dced2e41c559dc9d9fea73c92b4c497a6a44539958a19952b41e631514298c6d1f0e23cd0132a5d0e8b)
(br 98
(k 6 9 0x474f34f14f4bb2c4b94e1e54f3bcac4e63af51262acaf12645a9cf31f0469e5561e52623b3145c1c2393e1f31b32d2e2054f13)
(k 7 12 0x1073d441e3b3109f89ca4898459270732c9cc063e10f0110e3e4ef131265591707a1a3432c5392f2b318cb8b845662798385787ca8e6b4b88ecc4ff143473b89353c6c27a2e53d0c988ab38c1e27350f94b88ed3c4592e43b2c94843dc6631f80901116116499e449a1cb7318389ea6b0114e4f52e4750732c3bb0d0f311558e9559abe626fd)))
(br 119
(k 6 10 0xb69f0a1358b687142478874bb2c4f843a7c3a90ea72d89f1e6874ba2c47d2746cd620e8f14798a569f89e7725e26425314adeeab)
(br 137
(k 6 9 0x1aa49c2465abc2bd964185393d57431564b88729caec1c49c24ea28e635088f0513bd54a392e6b14ea398df3351065552e25e562bc978d8af25d964d49e8579d6ab093d55727)
(k 7 11 0x13d2868f865a57352c74397c3429e9ec264ef503b94e6593541cbe1a11f55a3527071459972f839ea79018e572f9a8c33cc8346884c9dea22c6197345a360e12e31cd48fa124b8c72706b1b63e86a3596870932568324eab8385592f2723596f7))))
(br 102
(k 5 8 0x77af9529a96c3bccc6a8d5959432dcca9124e9295724436923272de3ef5)
(br 123
(k 6 10 0x23e125bbd42a5273386d1de364787a9b48f5bc4c4491a0daa92dd27478713d507070f536892a046d22a2446d92d2d1acb12946eae4a52b3681d4d5478e7072aa445aa7a9b522ef)
(k 7 12 0xb71f0aa294db0d23e93bd42d8f54891f4ad2949cf536bbc2948eb560e25711779ea9a90d3d63e22a1c63b070d5888918abbcf5a59e49aa4a2848f225ea354a5c955106723e4aa927e8fa0ea3cd46abbcb642488927849948494341df3350a71aed32526aa19de5b95a83c545ba4e4451577b54286479391f49e12f54882da3c713d66713))))))))))
(br 90
(br 128
(br 101
(br 67
(k 7 11 0xad1aaa50f25f8d540a84248af568458f2d550cd44c9427d92fa58aa89936a1a50c264e25ca10f940ab436a666a7f0637c92d4e543369277984c8894b95e6d22e3e1e52d0daaf06d4ca2e6a8d1661e4914589125c8b9a8d512ec340bf43545d5086d4b8fb29431a84f215b4106d5fc744b8a110297a2a9ea5cbe1211a204ca970f252cd532a8498a721959248a6516ef)
(br 95
(k 6 8 0x24e9924e4ca0c8b8a193a3c4d4ef49d328b06d49c3f8ee45bbd321432f24661c9c93a46ef4092d0d76312735a2d1a97)
(br 137
(k 6 9 0x234839ec558a12ac48942b3839fc36a828ba3c558999a89695f41122a0d7d354692d7e9dc4d5fa1322e9fcc52d28dac28d368c53f47c9750297)
(k 7 12 0x4196699106a11667a8ee50a3c3b88d284da3e462a85029708f22caf8b8205ea8f1ea8b08123abe4e11aa51669922c4cabcee2847ca4e29e77628f5164771927aa2dde992944b5f23d5168d4b8a7986579dc469fa1256722dde9726a7ec5c50613279e9ac508c349c61a8516479113543d823b5502910ee8d57847cd44888b95c7746d2d5679))))
(br 106
(br 67
(k 7 14 0x12f23a3ee3f5711e898bb22d7f2702fa2e0e4a5394bd1b43d4b5991d4a5f64264e2ecb31665fc4c5d91659a9707226fb9a9fc424af2274b9494b4e509958fb296b38d8a595f294e63e3e48fc36863cc8b9387d9135d8b33dcfc8b2bc5fa9689c266a8d27a4747d91fa5ca6ba24e8fce5021174b1168f93f89bec839f689a3f0f9abf47d96652c8ebec959f6933c84bd04b38d92f0934123a8dbec8dd2d16ef)
(br 89
(k 6 9 0xa108da128d3f4ee51c4595f179e9aca0a6a41d4314b55613354693d7ec4c97a52205fa778125692ccf51acd)
(br 45
(k 7 9 0x44c4bc7c4251e8fc1c47d133b8fb47c97a3ebf4ba0f35135898619de3e0b33d4d60efd0c33b9234751b838459acbf4bbbc9ea0e157073bc6b1de8fb344f90947c4e8205523e56aaa4c27cf242502bb22d7f27)
(br 177
(k 6 9 0xab778ab11723478bb22d7f270d62ac8b7d92f418fb47847aec8b5fc5c0ff3d205261fc8323d760b33d52ccd2fd170708ba3e6323f27234ef3588920c5d9b47d9275da04939de46a2d7e97)
(k 7 11 0x22e6a29689cd522fd1264b9450ea36c7516ef0bf4ba2e23c6b11ecd0af3591f139388b11e7b20c772244995618d3b49d160ee9323c8322d3e791139a91323e7a817e841ce69306b8da5c41c7725e3a25e7693a2dde45)))))
(br 86
(br 125
(k 7 10 0x3f55d2ba1033b7ecc431e8650d1b10f2f5484b87943cbddf4510253c97ced1b2294b2fec61e4bf2d91b10d2d9e50e4bc46a555f3922652c539317ec4c9896189cbe7e29cc71faa197597a1cf21fb134bd5f35)
(br 165
(k 6 10 0x11d08e8da4c8d8a73caac559079a93f46dfb31087549fa0f68da1d860f2fd3bd571f23e4bcf39a859d4e89a3e9310e63b0d520a72aa3657a4c1fe2eaba18879139dcfc5f94e7946dfa6b)
(br 135
(k 5 8 0x1454f5394d495a5ea1c34899133dc7c4d4a9227433f67e1ec53a349f3c95e6b)
(br 145
(k 6 10 0x13b4c477d043be824687f61ce458c3f636871e6638b679478f386879a9cd73d21224cb63be361094bcacd6425075dcbc3f897958a91fc973588f1fc9711a7708d3ca1d76bf)
(k 7 12 0x6b9794589a4cab23a57457c764e49c7b2ae3e0f32b49c9393b1e48777c6c93927838ef8dc267a3bc831072b0f25b21257879419ec93a8695854c24af8f9ac9582daa63e16ddf1b08f2d92e2048d419091e50ebb9790721a8fc6c8497623e0f3510747ebb4310655841a3e47a7cb63e4d6424c72706b4392e4bc539871b41cb6a98987910309126102932dcac979352a63e939ac438939ad1a40aed7f41)))))
(br 76
(br 126
(k 6 11 0x7d8f62bcca8727c770ba3d8d63bacc2fcaa21cbf32a2c53d3d358770eeb38997e5909f439650b321e735597a26810e618ebb3f8f6224c741d661cc8b0d67d9768d9850e95)
(br 119
(k 7 10 0x4444f60e27e228ea2c22e964ed239ec6c95a4e4996648c91a345f90e9f12b918fb86cbd16246373924e8e94b4f8fb2ccbb2964eec28b978bb13bb090e5f93ba5a2e0e2774b24ea7cbe372d11ba597e1772d52e5f09)
(br 98
(k 5 7 0x932567d9ac95a2c6391639acc9587b22e0e1dd076486b1847359a54425568b91146d2e2ce0f13)
(br 70
(k 7 11 0x13508ba5cc49ebcc1dcb3a5c6ca58af0ee5fa2e5e7994b8dd14458ab12798a2e0e22cb38dcb43d4d63b83bc6d071f3430ee7992f44e0f3559a4421e5963e957a8830dabb11f50d274d4a28b4391f2770f52c1cd2a3cd2f86d7c97cd567392aa1b45fc36be1676517ef341e6b09)
(k 7 11 0x27d2f07b22e0e48d1e325069512a1ed77130b620d763e516bf2364451b8980f7679ca551318e84cf60e27296aec8b4257e25e9510796be431e8a57a3621d2b96984ae8877ca4452d2a7a8fb43ce6864acfb12d424a64257ebb1f65fa2c4aa125788745c1e6a7f)))))
(br 71
(br 126
(k 7 10 0x22c5d93b9f816d4f3b2acf2262cd1277787318e7983cf636224790a79e8a741cf220f3d66a05172313f2631b1e69e4bc9ac4ccd44845d5d7efb079244b22943ca343c93d41d2241e765d5485d29f2f21c83c4d021167321c23a9dc1ec2910fb298ee839ed2b2d)
(br 136
(k 6 9 0x41cbf12d62840cbc87255de5142fc8740cb5536128a9c98a4ac8ec8dde25695282cd93bcc9792a6687db344bceb398d8548d72f152870da2e8be2aa543a9022ab365a20e95a0c7f3bc66aa4f2c7)
(br 156
(k 6 10 0x95c341e4b64597f1f2132308b4a94f56c97c7e5a2ec5da7a791528717645a7aadace959185b2ec8b10245aa57f071661defb4394748e7a2a4c508a2d90e59bbcaf92f4f4acb0a56a7bee5f1b)
(br 46
(k 6 10 0x4f453e6a7926b090962ccb63d8959b4791ec50a0d763d45b2267f55cb41e49ac253f91bcc94a6224f073be7a2634f28b2b7d94323e63a0ea925e9dbbc57c9716d8e8fc9e5b1b)
(br 176
(k 7 9 0x8b15277c249e8cd4594184c8c2fc958f830a5416d1a6d0bf368c2811acb44588b8f88b4244392f3f91bcc9188d19aef28aa9a0866c1c63a0ea996891c7477cf46692a439524f463b349521ddf410da4b913334958394f63cb4931b)
(k 6 10 0x3bca94d4459563dcb43c92a51c55548959569521ddf4113f13f779532b1df230f645c7c1e6f727a0bcca28ef9e897c7c9eb1e5a0f649a544a9126319a3c90e24cab21d2aef0f64391236aa6831b))))))
(br 61
(br 126
(k 7 13 0x2273529e4bd664be3e53d3d10655a560e4fd4f0974ac74aacbd3512f5320f3b89cb422c8132912a783b9133f05b185131d46c8d917175996321c3bb0d4f8f8874f6265d489cb51b2629d8590ca5b8ea2e0f4b25e5653b599598f84ba0caf1534eec32d4f6264e489cd430cb24ed673d83c3c44d1a2344b90e63a569e14e8b22666a04a79069532845c74af15e5721c4399aa731d12fb)
(br 136
(k 7 11 0xa121c4bd4741e5a55a1e2242ec1e96b32829e9072cc3ed079490f4fc8b97d0e8a097299b5079694f41e72a915253c41cac4199a4ac1d8e0aa8341de7272720ee4be0f4512b39a58811031333459a565ac5)
(br 121
(k 6 9 0x14e4bca53508d2a52724887236959c857cd49cc9d0614f2b12735c7d2f410a9539669fa0e316374b)
(k 7 12 0x29c9f25410f13a089521d13a5aa42565ac512a5a54509524cb51a4b66a4b43527a87a5acd05996a55523354b62d8447e6a9392f4d69e2a68ea189f2548d418a1a34a949d565142ccab3d4d44bd3ba1a8f2d8792d2ad5b0a996a7a44e6b75a597451d3b4a94f979352a48da4e95a092f24e958788725e9a9529526a17d52629e69739))))
(k 6 10 0x2771d47d7f5527a27a9fa4c9da7a9fa1e3a4e459c6c43aee5e1668729c9746893ce53d24f3f4fc8c9c93912f358484fc8d2b889071e44bcfe3a2ce374b)))))))
(br 136
(br 119
(br 121
(k 6 11 0xbf9dc742d92e24c6b5f89e97721cc3a4c254f828c306b84a2e972b2924aa0b27097658870794790ec70d697498a0cec4b9ace641d3b27b1d49d1723)
(br 86
(k 6 9 0x49d1b0b6499972f08e5f8935d88765957430b6618755d84096d568f25e9d9230a9b0cbe8a46d234bd3b9cbec46e7246d232187530d8f0d)
(br 93
(k 7 9 0x489fc5fa2c971164b92b4bd397d84ba04254da35a2c358812d9fe5a9905fa64fe17d2745845a64814bb2c82a0e9587725c2565b0725a97a76f7b0881103412629ea564ae93058491d0eb2f49d3b30d8e8f)
(br 79
(k 6 10 0x28efb2ac972563548fa28fd23e3a23c990962b8a62aa06628b25a9186b959232af1b28f2b4790c559310bf98c1d162ac8b4c8c310eb30ca2575935a2dab4b05fa2cab4c845d7c82aad1f09)
(br 72
(k 6 10 0x41d0eb330c2e952ab0919f675599563ecab61a3c8ea644b907264952065e15543d742e956958e82553a50a1d86cb246959411032d3285592e6b23c2ac9735d2e7a30c2ea4c9711654aaeaad5)
(k 7 10 0x7f4c92aab08965a5c2e909388f28f0fe3b9094487718e8f3ca4c328f25985fc2596870712fc8717e796a961425321e51e8b0872fc5f90e97d2d1611649cbd1d4c92b3ecb314e84a2c459664153955d0486a7a4250d4ec751e142b31154e52b54a4c47aadaa21a4ca2c3f90eb32c284a3c3dd2747aad9675))))))
(br 125
(br 126
(k 7 12 0x244a4a2c3caa4a4a04555225693f5f89725a98a1e9e4308148845ca73ca2d3e525120fe8327c419554893e870ca8da5e9e43c4c5169f5f897a1e9dd555b4b13a449053349fa2e4f9175d4888d9299f9c42fd16695489f1751b32cad263053344ee5b1340d84b088eceeaaa49390f72da7a62c7)
(br 98
(k 6 8 0x22c27d56499074588b18e7359a643a86541a7220522cb0cd236459672fa28a92565a20f4b31e727b)
(br 84
(k 7 10 0xe35931c63d144acbf2b4862b6962b4f763d54479ee2245398f2b09fcadaa3da1c17e4ee5643459c6862567b94583b5463a3ebf4908ba286b33438bdc4492d838754aca6876a8cd0ea873d8711b41c48990e6d5d8d51e5155b61)
(k 7 10 0x66a0b6152cf731c1ec49a3cad8b8952fe0e2b49127dee63a746a8f6568992b47b32e962ec32a7c40ab41950291b098e870bb9f9ee4e9552635d45841d175d488a70a13ca729f053a0f5d48a2e9614e43a0c43aec9ca047b94e29d0e8b21831aed8e71))))
(br 134
(k 7 11 0x10515432d0e5f83dc164e41ca72fd5262ce4a08f241ca3c14bf9c9390a79cc14e248ca1a9e57e5623d7e83ce5526290c9396646cbb20e861ecbb177238387149c1e5520f2a93147182ce656c708dd3d2b41ca7c14bf20a5fd155248d8af3)
(br 131
(br 98
(k 6 8 0x1314f53908b669ef4528b0f1334bc13e5d40cc68a4ad6b0fe424f7139ed2c559661b475478cd06959a54f615e91255972d)
(br 84
(k 6 8 0x47421cbf848bf33517450f621e8612a7b5982e8dabb47cb48aa8a1ecbb0c338a2d42478a599a4aa2cf759d245d95624c8b509394794b0ea1ecbb2d3dca5c25673d)
(k 7 10 0x14b2ec8b04acb57614cbf45a1c958f623d169d0ba5586d1765a4b5aa254cd2ad411230f1234b3dacc409134c6ba9c8979ee1e2cc599ecab048cbe8a8e8792bb2f13f6b98a2e967128a9c98e286123dc3cb1c48ecb09388cb2ec8b31c4893e408bb27c8138c245d9164f8cd63c8ca2a9e5154f18e952acb66327)))
(br 165
(k 6 8 0x65bdc94c5c45eba7110e599433b943569433daa4419664f55510697102a73d996c51220f691969498ea2e4c68efd)
(k 7 12 0x13125749065a635d93953410fe7e9520da9762cb49682397f273f87b32d8a12e7b548bf7ed545d9961c4ee4b5ee4197e4f5552ab2d54865cb58a4148bcb5fa430832ac82956714889fa367bd04a18b36a87baed1f2d5490509daee2f2d7ed8443a2e4cd2d7b9552b45da3ebe08f4f8479c46b5dd24285021d4da54d564e1123ad2436cb454d558b09))))))
(br 152
(br 126
(br 125
(k 7 13 0x29e225224fc8ed3cbf4f9764bd3f4ed5a47c56c6c45c76ae08b4fd84890514a902ada3a1c4f8712c8514a881256762ec8110e710e2bf45a5c14345a7c9fa0ce20f6834497e56a9c8ea3e8dab2828832ed9ac708b3c91546d1d438aea2e5e1c4950e28b5f8912ec4ac759b07)
(br 131
(k 6 10 0x4ed470ee22d862ed47117539ea5e22d7e2ac8b2ec475564f96d9b2315a4f8cd3e5220f64ca445f90e4f9c51627c8324d632929a9f29d2468ecb42ce3a21d5a4fc6c328f6658bf38a2cb74b)
(k 7 12 0x991664a9ec1c51e16cee1dd669f07b2da0c21d2248d2d08196a0e7a0b68756843ab57ecb09932e9622cab32e3e8d8ab1968d1272f9188fd2cab48d8630cab0ca2997e8b1331b4f8bf46d7625e22d9b23071459760e29721d96bf8ebbc65843d8c1ec774eaec50d025d8ad65d1e0a2ecff0ff5dd4c25d674ac742ed0225cb33b9689da3a8711d658ad476369729c3d88765d1e9713)))
(br 101
(br 119
(k 7 11 0x20e91acc3b8a1256c205161a56724ca2c3dd123ba3c0ccc3a58897d89d1fcb3a2e4687082a264e0ea7f7b83c9fe0e10339264711ee753baac4c8712054f0e33d1dd762476153d921dca0a46829c6565853d22ab4a73591ee4acb63a9708141c994588b3a81c62a93a5c939328b5d89c94238a5c8711a4c9763aa2e3abf)
(br 98
(k 6 9 0x107097849c4284978288ba5a833252a1929583d845592e20c913252b392267b8ee4a91625513296f75989525c3b8e6b322d9299)
(br 147
(k 6 10 0x1c49920b3910e48cbf3fab42b5762455e5f9055597c5295656932751069587f25d76a11059c8992d2ad4e6ce50a541071f9e9059597e4b60e8b)
(k 7 11 0x255594f4a0c4d0510e2be8e8b98c20b4514369b0a0e2857e5d1f2ad0774894b25ebf51c7d9234257f572968997f073fa64559321dd07489052fd3a22643c1e1246c83c243f90eb35093d1dc97132872aebf41d16710997b90e1ee829c4ee21cf75689aa1cf75f83baac43afe2615e47c5cf721c7b831d3d0ead11622dee43afdf743))))
(br 131
(br 56
(k 7 14 0x10655c245d91641cbc41a1c77a4e2ae871304693e40a3c875d916418771fc9da2d2755bdc27d762136145afc0ee41c257629423516ab27c1dc9f5d9172f3c8bb0768b439097b8b322c9ac259a22cbb5fc8c2a68b5f8bf3344550645516f7a1bec42484b340e68d3b93e790ee3fbdd5613a7bc544f8e64398a21e6b095993b15653b344c94e4fa1cb5afc0be8d21d4e23451559434f9e5174b)
(br 86
(k 6 7 0x2ac7b97efb22a97a3b4b17f3525e16e2621e965f8af46c8d9574b17e20deefba1a3444cb64acbb418bb5f895558638bebb2ae4727)
(br 76
(k 7 10 0x1474754b1164e8cd3dd9222c97aed0efb17614baebe422cee5948a347d88ba589d0aa3aa2cff3509f244336ae489548d91c9c2fcab8e83f8e6ab1358aa2e962ccab1228b91bbc255664595619aab19a8b1eeb39187713e64aac2869f244be8b12a89ace96c5)
(k 7 11 0x334952965d297394d41450e1f696aad9a4a8572e94b9ca35270ab22e96c526a20612475479684a9027f7d84a93a5d17616d028d0aba092d91bbc3dc40b349591b16c23ec979e4872467da5493afe728f))))
(br 86
(k 7 9 0x4acbf17e7c8bf3e577131f2fb1f625c18d26a789c6c5392f5f84aaed1b89c9cb38839797e10ebb0a73caae0a49cbb17705176bf03b9e60aab0ff539ef4b8988f2bc5f91c3184f4195ea711d2be5e8731c1fd264351541bddf743)
(k 7 11 0x286fb272276f72b32f12a7dd5ec2ef08ea72ef91b14458aecae1a49e261155d916bf48c17f1545d2dde5a48bd14a2ad3352725a61aef7d83bb350d0933152e315ee93c4c8b843a5e6afb06b55a463b91d2cc4fa2d0e276ab3ed2352dee2469363891324ab0d6bb176a117664a7a7b90e8b4bbbe3699)))))
(br 160
(br 106
(br 119
(k 0 0 0x0)
(br 134
(k 5 8 0x126468f343cbc46afcf70873c95e7bc4c21cf711f1354897a27351ee89aa50244c4bbdce309)
(k 7 12 0x46a1c9749c38922a194743d524a5431022cd1b357c89fd5447a6b47848910da579454328e8fa1ea915e4d636f926a2ec4796d53094395546c8d91ea90cb2ee53437b854a922a4599eca45d87508f1baac264f13122474a4c4e860599ea929f1566d9383da3f3d1168da1c11d7624e8f55bdd5249d454b443e965fa27357c927126a922620471a48f7b6a3c4995621d5232e4f1f29689ace1307)))
(br 86
(br 119
(k 5 10 0x19655c345d95644d2632d0e2ac9f21ce20b6559972746c2ecb6a91078990e932ce86afd0309)
(br 131
(k 7 11 0xc747a3e869e51b1265fc247c8bf8f93d2fe1b351561d4849fd261e4953d8ab44d1b3e417c5b40c251e1ec932fe3f2708aca4f6274af29689c6d260fe9521c63a0cbf3e5761dc1fd923b9e5574304aa271b4991330cb646c79424f610f434341e4b630a3d76a9)
(k 7 11 0x49c21d5f4312ebf1e68ea5e65a562fe3e4accb2fc559265fc7e4e17f1d0c721e962be5f15a1bd45f9964fc5fd8c57e5e5fc25524148fa572f32cbf9a9052fc5f93b97c547ada432e5ec9a1c3457a6a2bd0909729d27351263e57665a13270f25d87b10ebb84aa65e5550d2aa869dc86a5c3a9557c8f949cd416d0e538f94baa5278d84e9927723646d762fd968723655a9e8713)))
(br 101
(k 7 11 0x4d48d08f25ca184bbc176f9468489430977d84254bf0a797e8184bd64e1030912a8ad0c59c1ca1c34fe55443d84bf2db0724e25515a1bd45fc351a091438d24688b40a5ddf3911f938bf3d47bc347aa1b39a183d5131171f436b2976492f44d0714a5092e3dd56206272714b4394a245562948121d2eef10252afe1271)
(br 121
(k 7 13 0xa90d636902ef0479432711e93c1d0d1421d46db0bbe12490952fc4a97f6d468bb22c4a9ed5225e8297e8d14e2560e1052d9ec5f8b6872766112e5fa051ea98694320e95a3ea1895c149547c9dea4ad0577ce447c4bcaca793995a9e6a1ef4f12f2b548c93de862568fc9d437a8a19527b27c458a984a1c5d8bb4790645bdc21d76bf8384394e52d3e23ca5a7c87548872a52e5fc25de71)
(br 131
(br 56
(k 7 10 0x1671b0bf4f90ebb12254aac2fd3e558bb43984439432a6267b0bb4f8a59e4f755b242455652850b0c475deb32267baac4794a4e942bb288a51ecab14e50a1c93bdede10ebb2ac5d93e439ec558f721d674b5488b11e50aed7f09)
(k 6 9 0x1761b543090fe27d527c87b90eef84d843ca565d854cac5488d204fe93d9d2a4ac8b2ed7f3901dd7648a3496aa4924d50d10db1aa54b11a54a1c144fe23ef5939272cf6d2da9154a56727b))
(k 5 11 0x13d12e50c5ad694a62b5fa39437bd842a41eeaab2c9e127125e89c349592b66a261c67aef))))))
(br 80
(br 132
(k 7 11 0xc50bbb0a92ef226b08ef4cc6c13d2da967b2e823a51205174b388629df691df494c8c32ec49871459775f12661b144765aefb0c1c7a89ad2e0e0e24ccd44154b3894b4cd25def32268385fd54206533d0e21c533499390725c752658a26b4b29e21e0f2d12b97a3abf7789741ca9a3a0ea4090f2d97bbec2cb)
(br 124
(k 6 9 0x11321ec2fb0c52ec1c9aa3646df67a92d4d60e236931ea83a2d8a991611352fec31341cfe4d51d62b2c939523ec7daa62a9685f86343bed070653fc4e6ad5)
(br 106
(k 6 9 0x21d15f68b11b838877da1a7f21a296872fdf68386309f329fe273522683c9c30cb38984b9ef2b7d838a2cb324c3db0e0ea9)
(k 7 12 0x4b5530710754a3c2a5f62ec43d767b3160e3d454c1de623a87315965d0f730df6434f5799172fc9ad14598bf27d1627d7622d863ecf7751138ad860e44d07226bf22683d1452e568397f752263088748d85967119683a369388ba1943286f72ab1b309133ec7dc6c9591d5fb2c388bf2ecda1b6d232cf72bd1b30c1cfe24c8b27c3bda58a99))))
(br 72
(br 124
(k 6 8 0x15a7ed549ac4c53d964c9355692d10f356abec19b0f94c1c24e7b969964bd270a5d165223a94d2ee3434c95af5)
(br 132
(k 6 9 0x52d05196415e6f519682c7c314f24b5ef07226838f332d1f41d8a059d2d0e4b5ef0708fafc4d520f3a3a762a454d165f4b1e697c1423e0e65cb5df61)
(br 148
(br 176
(k 7 11 0x7b1c43f4f6953344795e2552e274278fd4bcb4af0e28b43b2c799968f8ad3cc8f22e455eecba1bd47aa7643ca9ac92d23696a055d116a997a0a3547115aa97bbec2e92d3d81755f0f4b67a1172d1169dbec4b55262c3e5e7b8f72471b2872d66c1c25a812568646c87c1ccb0779695ed59a9072b41dd07969eed55494308aa94d487d74e313)
(k 7 10 0xf6fd26448c4acb67acb07bab6dafb25e6590f6ac4c66887cbccd3deda47c7ea3e59c8ca998a1943d975670f9ec1c4c95a1745522e7241c47e4f392b52af50458f73d7e88715e9392e22caf43cf59650c115aa891ab2b20a50deead7d882d0c50d1d7bb2c47e0af37a91f23cc51fa2e9ab2d11f6a8f638c3c2ea462ce1e870b3286fba28a1a665af703dcf5fa0be2ccf5326ab360f71))
(k 6 8 0x814392acb1057993247596ef23a1ed4f7e8af22a8ea1d96fb049b14f29792b0709932d0232d2af5))))
(br 64
(br 176
(br 132
(k 6 8 0xf31ab130ab8f8ab47c1c6a95a22c3d8e29f2cc8f83aa4a5a5a9584bb2e3e4ee36127050ad54d2cbf1665d91e65cb65eef)
(k 7 11 0x23e4fbf477c14478cd15e45b2dfe4bdf63f54310f3daa430e4624c8b2bd2d87cee0e25acb20e79a72c51079685f9f6ad3ce2a1171f9cd0dea46ccb41c9da8e0c30f83997352763dd0766d0c8395aa989ca495913978c546c1f67fa1952ad41c50e26cb20efd948bf21f071aa4fc8b5fa5efb0bfaa94725c56a9df60439fd5a7e8876acfcaf87c4e6af9))
(k 7 13 0x47d073d50d095bce1a48ccb3cdeb0520a415e64ac25de73d10ead116bf659431392b60a7b97ecb1869dbce1a286cb1ef1b4edf6117a1b2c8f99af30bf86a3f397a96313f2d07ed8cf70f21c6595a96916bf28693bdc478b350cc54f9fa31532cd83ca45f8bf0bf9cb2c93bcdea2fe1a52c4b6a6cb3cd1b779232932d25acd28a23e47a1b23a4afc3356625aa98fd2e0f09))
(k 7 11 0x1168da1c91a2e22e37051ea89943227355743ed074593afd189130f74c8831ed3b430877da0efd309073eca1a1d0508d458dabf1f68b97f5d1f68288b5fcd67211b4397e7bbec5f9ef0744d53290bb22d7e46e2623c559871f838cb1971f0cd918ab29c9fa5c1d8a1164f90e22e97075488fd1432e3b550cb9594997c1495a3e8d91597d2ddf09))))))))
(br 102
(br 125
(br 136
(br 99
(k 5 7 0xfd0f63fadd2a489942dc7e96eb34a93a4b53283)
(br 176
(k 7 10 0x579164c88b226654eadcfd126409322dd3b81093274ca205331027f96836b1436a46475ee7f50d448a9aa62a0a4b54141436b55561fcc55087135428e9daadeeb732a445b92d8388ea2d7e20f2323af711e474f71531433b5542a9)
(br 165
(k 6 10 0x1ecb70c53d8915bacc10e952a5014983dc75674f10e10ea95994e29c9d20c2f94e795bcac5394229cf22dca15987f0f2b741c1c7e8fe1e47f5b85496e7ec746ac0516bf)
(k 7 11 0x244a159a1c7b0a9808c50f2b79585b9e57e931767e91d245ee8b14e5b98a830b7488539ccf7459335f9330bda1cc60e286a4aa30751e56176a129c29e568397ea913241cf6c50a73297efd11641adeee4314353e5a50d2d496b21fca1a8eb70652fd2a82bf6622744e994a107b50aa454895c156e7e9aa79a48c50f65b994792672d22a9287b62a86a259))))
(br 128
(k 7 11 0x174c75845094e8b98f2514151cbf18e89969310a997cb4ba4ec54cbc5790fa1a762a65f2db083f98f6508b2be3e63a264ab70da549595452a0ab3689122516652a2959d844c5c33a2f3f14e57cbcb0cee4a28e22cbd5394f4bd5e6517e474ca47a5662fd11a2dd25558a79fc43bbd42d5)
(br 152
(br 126
(k 6 9 0x2253f53d2f046c1d5653d1c2ac4bd06a71474bd06b732822d4e32a360e9125e06783abd1abb11546855a44ca0ce5123d2b1d)
(br 91
(k 7 10 0x1128b192af1929d08b2549d225932510620cce9908b5592a05b95a3b614953a20d32611064595611a8b4c882a2b2b0f232c753a711062e9ee4c8ae9f27123e978ba475ef610955c5ef25328654149512a32c9512514134958ecd42648e7bc547bc960e91)
(k 7 11 0x9131c44840aed7f252aa468958e84596c9131e36177573dcc7224649434d576bf92a64998b32ecb649522176716391d13238c5497a3b253f94546d1d17a0bb4aa3532176c7204bd38c56862a28d1925091d28aabc548f46d84648a147c94648bb46a6416c9131cbb468a72ad9214fb0c5525509c66b07)))
(k 7 13 0x1352543d4e31509d3092224513250aa92a62c76a253c38a3446a66361065d2647aa56255064484e9126121f15b0d049592f09d32d863a10f54d8551234c99a9c4959124b5ea915b83288b62d841c4ca4a98b511514687164cd4a89232d839334ac4cc911fea22456e54cb42356654848c7cb71230755cd5aaf9))))
(br 85
(br 131
(br 100
(k 6 8 0x495fa810e23fa844d5fa5464a7c838cd419c8b2598a449396e950a8c941fd02f5256521dc9f2566299)
(br 150
(k 7 11 0xa12a48143c5496e910fa988355098a1fc1de628d13e3b902c54c8468d44095440b151e23c8fa4488a85aa2028d116991aa915b96c4084fa04a3a46521aa917c8f928e7b12a48ade02f50731fd1a6287344d4f5487f2a4914788b2a49507380a342e8e6915b84ac443fa85aab3)
(k 7 13 0x19cd550a232b039a348b4c4e31d08d6ac04599258085b2ce62404a924492a044d4c52d9017a9e492901a99097aa84959428485b2866242492d46028d4789f2344fb1484bd5322649154c84a34316223f6631d38895a8e912842cea30908f2cd53111259d87f3f43face7b016ac8c4a51a3145098a5d142d51aa254c528ed594c04255ab113c9431dc24a94c051a50a0d5f0f)))
(br 122
(k 7 9 0x38d0496a1e4ac0480836976527ca44244414f748a3c3dd22b794840c9cb780c941fc79508968b77bc4c3ca5b1f4891f254a89c489a3e917c9134acb347c44d2b47e827184850e2e54543a3a3447cd65f90947c9c8792a48ade02d5)
(br 128
(k 7 10 0x51d2728e93d050f28a628953162247d1723e1b51f5fc9e4a8f0b34a91f494c93b833c4c94c7cca23e8d2544aa3d7efd0b27c8755488fa1f6123efd0b21655325468651532548911494fd43d2ab702d9674745d1a44cbf08d1229594c7dfa109a0a3e6b23c3385b47afe4e12a8fd0459c3d6ed5)
(br 137
(br 136
(k 6 7 0x19cb70f65b8a9a28a90cab70b7b0b55232d2863dd47548d5938951eeb0a456f412821528f244f623c204f647d1d3f05)
(k 7 11 0x91099255925852329091574ce43caaf90af1cc923f9233107746961479324b50527a4746db0adc9948c6c48848adc2456ef79483f96e770ce1fd1e5bafe63250f73f8879dd2b5482dccb2d48935245f28494708f5bbdd2721e48c7c43c915b9ee11f3593be423cb7b0933aac2682d51618e9612fcc99a833a7c8113ea39dc93afe62fd))
(k 4 7 0x1325b9fa848b77cd8427dfb31)))))
(br 95
(br 93
(k 7 10 0x889314453220511405ab271aa22e0e988f310ed580a342aa25652810b7314cbbc2549998a221168d80bf423e4a889ea1c496cc60e1c44ccc5de9d1614d64a1fc8abbcf54c8f53bde62469911a40a3c91a2c7786d46a7e0ea1)
(br 69
(k 7 11 0x8d2624c696a72a4919238ea8488901205424055220288c9d3e8f23e41e62809093e44753b3138854c064a40622b71923e5112853107f5091b2328a99898cacff2d838f513f1514297c248391597cc5de99111102f511b01202ef4f84acceef40542d51f227e624c5de1aa9f2aa9ea8aa90a711aa933d2e02fd)
(k 6 9 0x7b8b69f0b69d028656d5278f31ded51faa71aa9f2d9173dc5ba9ce644d2b4c43252b4c90f405aaa13f82de267f1de2627f5bcac92a22798ef5b96d3a93)))
(br 100
(br 131
(k 7 10 0x92a1e7b04f9254d522fd3382da443fa556e2448aa4aa1388c71fc911293f6770f2ea476c238913929fb4b3dacc4a84898e879ed3a2347f22a8313b92a1e7b5082d8a151d43879ed3e21c2f9512a284a8531299fc2f8a12448e879ec63a0d32bb)
(br 126
(k 5 8 0x4d5029f2c29314e9129210248a7ec2ef08da268fa7ca7a2859a7c22d1a44a9e4b01)
(k 7 12 0x1094ed2b46d25106bb10997bd416d2bafa46212f5458535d81b4c7aac2463cc636ef11f7a87b4ac3dd0c878bd48d842f5232546e261335f778a7092a9c4c922838fbd42254e2631f4251d38909475314cbbd16089b09ea80a2c779ea44cf5b0a4a91091b089192a5566b71422828b8f929424b759892a845bace024a491cc448cce5da848fa46b313184a65def3)))
(br 80
(br 135
(k 5 8 0x54acdab1313b5987f49c57966a93d83fa4e7b5dc1c599771120e13b3facdab01)
(br 145
(k 7 11 0x3cc62a4a24e95494c5798b36ac042565da3d019292740509798b3405aaf523619c33acc389328b7987aa56932cc45c05aaef0671aa7f5983d4c50db254fa3c4d551928c588a12710e23f92a7a98a991634f89f8895180b5516133250994a9eb2712a4a5097a90115f5192a3498cd57707)
(k 7 12 0x8e93b476121773394d8440448906bb7a97525059c1cfe166955491322c8316d8b110c58891644525222950ba46a4af55da3c95a3a0ef0b707629ea9f4585b115254ff070b6ef212f55da6427e0e778f51eaef498a913e7f5982a5670788b548987f22cbb9292b2ec53e4e5498a7b889313d42e9159889322d3384bbde705)))
(br 130
(k 7 10 0x1133d522b705d7a848975def315227ca923d022ccc523c54906b748c944889177bf42c32b256835b893a56ef79c244188b1163bcb6914ac835b848c5b4ebbde6122a708b1e5de89a7dfb312565d89f24e9d2450711)
(br 135
(br 65
(k 7 10 0x910b35b9ab1316616e3dacd23070b7122fd16ed58996128248adca189f2be6a5bb55ea27457a0496a460ef90793884aaee4e5bc44468948a72be4a7b7e89f0957e9231ed1aaf6a859a5416d2239a9d6f01)
(k 7 9 0x59a442cd6e176912cdab131665d8b348c1c2dc59b55ea2dcb0bf459b56264ec7b2c2bb83be47e9aa1aaaf5d89f95efd0b639adc1ce7e1ed5ed559c04898bb83827e86bb8891127afd3540ee50e0e9f6aaee0279))
(k 7 10 0x79bd4245fa27cb36a84f966811669179bbc3cd2b599162cd7614e8b2ecb348c1c12b4f966d53cdea3545994e7183c247985998ef30a745bf5de27caf091398712dacc29dfa4c8ab9faa738a2c4e8af4187159aee0f3102d8f55dc1ec22cc59aee4a15e6755c5d05dd460f25798af29c77a0e479669515e11ebb8396623e8b53c95fa49c84bd42ee0eaf084a7ce63f89ec5d0757acdab01))))))))
(br 84
(br 95
(br 93
(k 7 12 0x349028aa824e8ea8b21c21d13116ef8888d80bf44069e17541444408e3070d65292b0143bcc1153f4ce9501f459abbed0d41e229d43ab4928ab88a2e7b9091e7511027b88756a4b4110e40c461a22287111a7a27173ddf63e4712851124a8a8f99aa041c4f3929254e51321e6a4ee2a21d2b418386d3f43490f25145496c65505546ab443a56028f)
(br 85
(k 6 11 0x1023aa2c404cefd1f29ca3a4f9fa2827ccac9f14238c760e14a718882da22929faa580a3c7c88f22ce24e41d6c292a726111e459c68223d420718e9d622234951d602b7)
(br 69
(k 7 11 0x4fa832513f3513e40c549d22abd282750d28090140892bdd071015e93b274fa3c21c9f23afb88846a5602fd0ea43d394945e8ea71a8886d151d21b0f095288d2468eb39a0877a0a7d25449e568e98c4e88ecccfd43d2a6924e3be763be3a758883ca542a9393f4b28d23e8e889a29d602b7)
(k 7 10 0x1510cf457da7c7da1c4388744c0fa9721ccefb8888d80bf425c8aa4aa5a1cb610d4950146a9c848ef33a1cd610e25967203573599e56f301d68a7316d12468474f741ccefb1077d88fcbd57a59154096d3e07e99e026b0fd97901446ae5460e223573f93922315111a5d1480bf4cefb1154091541622504798096d0ead))))
(br 125
(br 128
(k 7 12 0x314952ac53ea2a2a844492a7923eb088d2950e1cc878e93958676a791189a3c25419ca58992a43a34314953d9e69e0af468f2452949544bf49d8790ea870b094d0e8b08b1fd1ab397843d1f968750c633c7e8a8989adc224d6438952269ad4421d139a92afd1638991b2ed0f4546816d4e43b0cf2ad)
(br 136
(br 60
(k 6 12 0x8725c87a9cb72b4267498aa5b070fd4ce3a5d90f3f51221ab6b5499c552d5160e56899d655520b494b65777145838c39597522aa2c1c61cae9224c878d57ea24adaad2c4790e15b5524695d2586c7)
(k 7 12 0x3dc74c72261f4d5439337bd843bd0e21c9543e761c46b0716aa1d2620a4a94d872b1864998e8910e899ee82834a1d5e1763aad22613b4cce3077b8a7cae0aab12e438f623a87a1c929ab130d59691d8abdec2174aca962965d6aa1c9514925cb74a8951515269f4b43c552d958672bc30e4a2a20b621d865a5d6aa2a870c3a8a549286ad865a8abde0ea1))
(br 124
(k 7 12 0x2ccbbb0a849a8c52363b511ab2d11725daa6b038aa31d23aad978ea033caec2b72b62a2dcad28aa5c1e4a4a413ea183c948da4b2d29e236c256c55aa87083c96822dd0710f9aa5ad50a2ada8942952c2929615b8b096f3508db0c55aa47446cd446c555b13)
(br 86
(k 6 9 0x610f79d91589843d063a710d5979ee89a0a9127689a34469262447943aec7b8c709a914384f9155391543d044386aa1ca7aad44f2c3)
(br 131
(k 7 11 0x8d29450b542f45d5091a528a16ad1c235aac307b354bb19e82488531865f5086187f19d66a1aca54356c2a89513c8a8a8b470d533b0d432f21a8e93952941256999335091b519291d0fe639233b8a8559b451e3a7f08db6a45aaf7)
(k 7 11 0x6aa846acbc495426abdc9296e235ab130fd356c231c8e889c961eb70b7a39ee8793e29292d2d1f33b5682354c30ba4a8f76aaad228928e63897d443f98f3b7b94705d8da4b7712e2f91f43cbc7ba5f3b12b1d5b83cd144a86743cf2b714b3c92f3592a9716748a2a2852f59ca3acf4ba2886d1ca5d9ea287036c751548bddab2b))))))
(br 85
(br 131
(k 7 11 0x356823b2029ca22294e26acac222d53b85b2f85f38d2c23e4a529096a86a9dc6aa3cf2071496a2778788924c9123c314f6314a16a8808d51e5b18a6a875354bab396c4c6a84ee2a5286d6ad052d47884a8424c8f5290d425aa44e2b413883f96e7522a9125a296826759bdc3f602878bac049ca1f25456822027314f44e5a28e9cd3d3b1263d8e713a099d6695)
(br 137
(k 7 13 0x2c293d1480cb484c148fa2e7b9f325091405121c4ee4045063a19e56b0a034511e59a4636244544ef0f3e64ab70ea4a8952951e294955b95522ea3cf45bc260a49d172122ca3c59ade5b110f65b8ce8883d96f2d80bf427d0f4552b508aaa7b2d4886b7ca1212a7b112914ae2216c7f0f78d8f64acce6b16eb316e4952d4264e425ee8f16e0a31d51ed22de8a4552d879de82d5)
(k 7 11 0x4140f66727e7ab0bf4d5050656f7928a0c7c425421c6832b282b35b8a11ef416a882cacb388c347e96e4b4fd14a4acf51e09e99d6e9559c0425d279e9ee2549592b93c143c92a49e0a7b88880a5480a233d12288c15fa2972b2028892b5063a95256f70918f91195c156e4ac4ad22950e21ad233d23a48a56f725a1123ba574b3c8b34a8717bc45aaef)))
(br 80
(br 131
(br 135
(k 6 9 0x89acc3c8d543b0c19cba3c9e64a5135985d2746aa7a790f259961355258999d867b0e213a5d1e44ea54f6bb129929298a9aa354f207b2fb0d2a8b)
(k 7 13 0x3fa54f6bb20261966458955dd7c405660ff1b29e6a901164514a8ba2b880c4c4a8ba3723accf6355174b087b08809764a1e488a025b94e5d3a98a10e8d1d4438f29f0f99598659975aa5b10e61867598629aa7921cb30f243b0cb60e27bc94c52544ab5516059cbcbb351ef252557723))
(br 106
(k 5 7 0xa8cae1f0d0b68883b96d865986730c578ceb326a8abe61f130b69592d4ae22ef)
(k 7 13 0x435010c54752b2da029320a91aec25b238084ac3501459015dc943154e255660b67512e95316262aab0a54c5778aca122ec77a2c4c4254594a5a4b41f45d276ab0995bbe0a4b545878c5115426570515795c8c6293a4aa2c8292d48d2abb47c44809050ef1b899de3bc970979761288c143bc3e56174f7256952270f10d95c1566b710f4ad11293098684ae224cca4a832b84c15de18a4ad5c599b602f3)))
(br 75
(k 7 10 0x7723c8790547ca8a132ba092b12795c16230d11e1e4a7a548f08b7e9e6569ae3e43d2d29e9595a629e47995a6b53c044e98a274c58296e554c518b1118b017e925151929fa6b23646e1228b554362305569051058892d80bf587132561ab3d3dc315fa5b891445ab2d0f32b4f60e2b79583db1462cae230549880bcd110e288b544f602fd1015b8c5889aa12a62c05fb2d12b799fa18b2b88c1516ef)
(br 70
(br 128
(k 7 10 0x9296c2dacc2560ebb0da2ec872ce5e41c5d2ce96f30b625ea596d865dab45d8a73588fa9d0720f25294b649483a2cbb4393d41d1d59bf4929614b489d466a2262eacd1fa2883a2c22d6783b0c2bd668f8b0cd49583935899edfa14e83cf4b32c259c4d6e2546b44c89c7c8f91f83b0c83aed5b0f)
(k 7 9 0x272b71def3226a298e3bc8dc4cb6ad1aa354ad3cdde3dc2ee4e9511e2cdab0983c8c8fa56598b32b45d966d58994347d0d0f66aace0f0f1133bec6598fd1def312644d76ad2d85690579bbc47d0d3c9ef07918f313d3cc1c41d265d9671387a049c9e67e8bb16d5a2b4d5919252dd090af568776a8ad23e35b54b8bf5f30f8996710f1f2cc47cb343925584b389c3e0e91))
(k 7 10 0x4a53979bbd1308b21b395b8ef7982d9865dbbc5dc4d5b4114e29e8a30cbb89895d550d11623d7622e969195c31d7645d7ca2a2622cbb97a4652c5b31e574977c443cd4e8f8ad126d589859e2a4351f6ad048982cdb6ce6295986d460e4f43551549917670935d8591c4d545915514f7438889a92b0712a44516b714e41cf6fd12a5dab6030f)))))))
(br 99
(br 125
(br 126
(k 7 10 0x972749f0ca56b0c529014c4ca27452acd1213a835687d2344c53e4c53265176a5aca1c92959838835242b6775515596d3e2214750d0656c7410632a1e5b4f80856b0c8f8afa78c227649185675998a549489cd3e220b74188356c7e6305)
(br 78
(k 6 9 0xad2dc7796f1114356a2226279838ef2dd663bc444f2ad61d2c4388f599860ad949254566218d3b88d0d06f724a2ec7b30cef569315b8618c395bbe2305)
(k 7 12 0x1072dc5bc442cd6e4a88f2dca8a65ee194f70ca19566958884aacc4c84f91ef7568991ea3de62955ba0cc3150ef5688ece4652222be3a835b87516e6511e095ce592444cab35ba56b23bc9915e59adc2bd06ad15a21c7b2729695e835ba54839394456e619e696272ad272b71df118288d2b421d5ac316e2de226489946acc4c88d568ad082ce4baaf5ba0dee91)))
(br 100
(k 7 11 0x8da1aef2127e93a43d4b3c89d82a9c84a020f24ecae1a2544e9e60e8312f21e775b83badc3597afd8f8911ea79264a5bf54e2744ad0eb712a9925e82bf5de4ed2b272969fb4b0991c62af71314ea560e93098a5dde1dcf7254a089998a0c4a8be9f83aec1ee99849250b0a832d544f6b71ee0f6b74ac1c8d91b91bbd2211aef405fab3)
(br 130
(k 7 10 0x1091063c89f98bf416ead24f399881ece25bcae230d04b522b78f895adc1ec29e8fa0a0e56f384bd42750911a4bce5762cd6e13998a7412b4bcc53b1524e959274ad2f0979879977317e853d3a569ec56aec29f5f499872b1275da5e22ef)
(br 135
(k 7 11 0xb70ad7a8e221c59a556e62a4488a5e554e29d0a8a560e1665dcbc8725602fd071314b795a3e9720e255fa4e856a5ef50b33d87b5dc1d228d23e4d4a51fa953160e0712ee8b43888c52dc618953dbf60279)
(k 7 10 0x1e4fd316361ec61a3cc52de56314478f6fd2de3f012363d92b5b9112228f26576ef1154261a11f2d08f316565dc248d976fd8082e8a695cbdde24c3bd260ec9159c6c3c9077b8525ef078484ebdc7e8f34ae0e619e6625b25e598953dc3c9ef090f23f52b3183aed1b23)))))
(br 93
(br 126
(br 128
(k 7 12 0x49d0712f255de1353294a4ad3e269702451b276581664a9aa1c4c4b0d9cb346a560f2312a50c57a0d0e1079db5441e768d59841e772d25b3589c3c2b441d3e5e1519ac5e2625ead0652ca6b4f43beca1a768982aa065e09f21e9e83cbc6590f3d8ce2649327cab139a93526b2f03dd466b1346b246a8da10e6d5286722c9a95443843cf5353295158eae6d46889a4ea7de441d8c53cca4c4fbaba1d2abf)
(br 125
(k 7 10 0x17f3520b610aca54b695b2f22a92adabfa88bf416c2584ad0ca4aa5f0748ca412a97a78aacbd05568478ce53d2e7d1fc5153a8b0694ea1d7f110bfab8ad19445afc4d4e22ae592553a9715a22c9d5fa1e5e234a52269d25e274678999421d2aada386529495135469692545d32cbca1a462748b97afe0f31)
(br 131
(k 6 11 0x1674a82c92f9aa1c46a566323041a1c953e88727b3b5982b5063296146cd44896146b544b68659a55f30f2263e4e248e62bf28609ad65232558566205353e83ea453ac9)
(k 7 12 0x2ce98c8cc926305262bf2a22449a89e9565f510ca4688accd35b0a761e58481135aaa449d6481549d2452a5597f2d0930588827e4ebf09f0ada9a064e2aa9d58e5e2768f0598c4c938ee4f498a229513a13a9588c4d2e1562752f311274bc460a0e225a7d22c774ecc41665e1fc4aa2e4f115f992ef))))
(br 132
(br 119
(k 7 11 0x41c8d8711ec8f83c4c0eb1147bdc4b88f11e5d2647ba26ab8381f51eab13a52a5e223dc4e94a9765cb4274992d84368a554b92f0712666b078984bb2deec924e122979789713e4e9424bc9d9625d27799470f24bcbc5268e4b9fc3d95a9188c14408fa12e791264bd3e7d1e683a3465a2c7999656a068a4bcf332c40d9c2b65e65c9ca09414f917079984165ead132cb0ad234a5a0c1cfebf)
(br 63
(k 7 9 0x25a97a0b2b25a5090d1d59282b2c202ad97a2250447bd449eaaa7c05aa65afc1c63628450b2d113565a294cb354285032f5f91b44493b2e0b131ea20e2657c792ae5a1e4872cca19187564850a2c6a8a152a057f07)
(br 70
(k 7 10 0x12f46cd5202b3101978f5405aa4ccf5405e6bf17e4155a57c918d8772fdab130832e89f2acf2262f71429acb4bf10e4c4f219d7e4c5ef23a2816c773caac50cb4285512e8f3231312769213b27a089da8afe660879aa2b312843de46770f791acd2307)
(k 7 9 0x11308783c8c65a0e12ecb2bf0789b248993383afc658ad12ed55f81765ea110ebf8398c0fad55f8a127d961074c9aa812a9050e26aafc5593e2fca0c1cc67920a9d11355913648cb828434fa9f13e27d4a6aa057e559986abd46a9eacb0c94165e1ae371322653dee1c4f5508f564c1d2327))))
(br 78
(br 119
(k 7 13 0x2447d84cc4c89b2489bec8983ccdb5538afea21747d9c4099c4d3b83d865a829ed420ba4cb250514544deefb48ca44752e22acb3cd7e25cbf9682fc93153ce0a25e9917ecb7dcc41ec914a93b5152e1e49729ef711e4bc4df65145b15a3ba460a155415265b12645d157f11)
(br 70
(br 121
(k 5 8 0x599dcf513182b2c10da29ef3191a1f07125435079490d41e62bf)
(k 7 11 0x8997eab8da544b29ac9410f4f3ddf65450f1063d9f2910657dcc626495315fa64324584f5496a30f899315050f2826d5f93950424a4cc3e26284715fd442d923312c843c48a1df228afb28b2398cbca88a196850d443d89f38d861f1314298afe6b0724a7d8bf5085096c438ee91949050eebf0b644cbf416664896410f071de5e89a0a5fcd662cb))
(k 7 9 0x53d4513f1312236bdc456270f08b3e47cd04923e4da22af987afc434ad5f9f6284916584c65ea115f43b244c50ebf838cb41d0f0f27cbec8b92e1dc4fc1e1f132268790faba2e24c3ca829f83afce33510f9588f7a91120a8f898a148c2b66305125a786395b25962547912d31a845d448ce52a2729521e6a4e44ad464ac98384d60f31086a7ceb111323e516263354f9c4a08f9569356598d7f27)))
(br 72
(br 119
(k 6 10 0xf53de73070f73a92b1127a89ab465a0e0f6752562223c88b2c994b83de730722a3a92b1155cb43da5e515ee0ab9687b25d96958ea26c915a23c7b1eead88c1432d2e32d117b91d3dd5afb)
(br 154
(k 7 11 0x1050b387c0464b2c1aa659950e8b8993546a932652b65e82bec32a363ed9643d051dd5a43c8bbedaa2b47da0a87d862a32c4be02993565b1326259a1e0e26535432a64af7d87dacc585253db252a9e83e9670f0e2a112d7cbec968f22655ec9978c915e24a38a84b3a8c3c264d59489980cb62707)
(br 147
(k 6 11 0x2b48f11ef506d25459222a10cb013d65a254f564b2c2a6cb49492a3697a641565711156d596c4c255563d61e494956488348c79c3e8a0f725264d54e4264649564a7a87b4aa0e5b07)
(br 70
(k 7 11 0x44cfb1133bab4899f6d525a25c77898777bb2c1f759438f5125a8a87294c4f97b8438f63b9072d13ba8a870f89c1c3edee29efb6a9ea8282cc59c1e4a41dea990f744e4a7ab2c65a0ea1b565a1eafb1aa658f7a1c4c9792d505ee89c1c828cb41df7311f646c7ad0d2589be62a591ea65897c3c9cc8e0ef3)
(k 7 9 0x2564acb10f978c94ac1c32d2a56c4c3edaa0cafb0ea32c4d0212d65a5c65a8465b252b610f55691332d0719656bed2a591924195619255a0441a1e32d9295b09052ac7ac3c44dea43becb241c83a26c90871e60e89c3c9786524a94bd4ad899457bbece343)))))
(br 138
(br 60
(k 7 11 0x9ac1c77bcc8390735421cfead2467d8c93ecb62b4a53f89dc1d13879c653510bf869f62b4d58987f2935f838389b42b6267a87a9660e7fa18899c416d1e4bab5de1c593411962fde62fcab7787d97e899568d1073cd7e7da94e2143a0afd053ed5b310878790f2fcfe2fcf71fdf620e5f95b770bf4992a4bd3c4793e4aa8a5f1567db0ddf11)
(br 136
(k 3 4 0x1071eefb0f7559f6ef)
(k 7 12 0x5594ad50f37b86aa362635483bcd7e2fdde811133e539468286872374f44d1a9f1075f9eeab2968244d231ee32c9989bec3ed074390789c3c10ea7a268d4f892a35553e532164f345d4abf2aa7ab26a2711e641ce23cc7d9de83a2625e7f234ef5fa64a1850d7e83a348397eef4cda479a0e8987b97f073cce20f7468fe8f3ce4a19497cac979e6bf12b074cd4652264a1c944957e9ab2df2a1)))
(k 6 8 0x1b44f94243c2ad1f359cc1c13e7f9cb2ca2a1e1424ab2cfe0f66d5145b77c44254fb12b1312af5a0a22d5))))))
(br 87
(br 126
(br 125
(br 128
(k 6 10 0xda89092489944c51d9d87d23414d1a6d13e53cf61b4b3469546594e5b8571ec8d27e2e659ac4c6491f15fa2cd51232432a1e9e2f4a8cd55b2f16e25eb747d1223e835688720e9e95)
(k 7 13 0x12f25f2920a13b8392b5923e92cbc8fc16529113b89a0a44c33c1423b13414ce3d99482ab4418914495ab78f82de3e890918e99443ab65e1172f83cc4aa8c58e832c4c9fc16c24c5174bc9528a4beab0556827e5b1710e82a5c8291d5552f41454491aaa1cca3cdde9f11))
(br 128
(k 7 10 0x8da268732c2c735316264aaac1570729c6ab2cf213546b2d0e2ac45957072cd2b230f644cd620e9513583a3e791591e60e874587b0f68d5984ac1c3566b1355c3c57d0f3284590665116314f67929e599458f9ae5e1b42058b2d09743cf612479558792349765cd626c9)
(k 7 12 0x15682a0cb332419c7b94a453108ba45f224498d9e46649394c60a48cc912e3cc149e9f213e6a91b3d919929127a4f6461474193e89102ad82cc63ecb122244971668d3d86b1dd562aa916491d32c8faac6589f2455705988c514f3db2cab0f6659570588c4c08d9ea444599625557319182a92244cb3468f27b0f28b11325522ab87844e4a62a459307)))
(br 72
(br 125
(k 7 12 0x1f2cb2b44c95b1715af70f78a9ea4a856bdc7a9e495a88951257ca732f9ac1c2e88b0f6b34c88990e650793e62ef510f0710622cbef7658329392ea0d5a8d04f8f61ec81a2c441ec3c92b4f8ba0e7bce596c515621c5f49879195160da96c95110db3911336d845e8da328879aa2a21e4a4ac1c1757aad1134bdf2514ad06da29765247d2f9cbd506b7)
(br 101
(br 100
(k 6 8 0x13927262d3d6112f2634b9a83cce58b071324d6c31306b849f248e7220c328be2eacd1a1ef3962bd47c8f9a58813e65e4d446be62725)
(k 7 13 0x24ef792a276320e4f64e7b8f74686d2556e450f79c927475aa92bd4223550c635d8421ec31f49443c04ca1f25d4448fb5480c967a10e630f626284a22c54d4c74b1aa83838b70f6c50d6314f76321c4e58af54b84b8955ba4f6307f227552c92735927a1bd5572d0d5b38d52560e13d6ac5c18d43079a8839eb2f4f64e25d8a1013d4c6790ce3d52531a1d1b23))
(br 131
(k 6 9 0x8b106265172316641889bd5251663d52541d2cf6c91662dc59b24a12722ea345b8be793d88d25417daa7945c3c5b9aa4a88d192468da504f54aadc2dc8a47d437ab5506ab)
(k 7 11 0xad11ab311610543cf6f359bd46a855b54f3938a5a0a7b2ad1a20a41a2c52e7282aad6e11a9906b498f625556d52b455ade020c94593941adcd562c7c314b74186ab14d63143da65662642564a88adc1156e7a93549cf535b555713))))
(br 78
(k 7 11 0x41c1328d59c6c2661e6970744d92434f522659ccc7f828f510e3cc1c5b9422cea313879ec4c82b6231715af712a4d41749597d46523cc1cfe43c3f8f2955bbec8891a3248d3b966324a123464a0a833190532498a3486a62648fb4aade6611350a2a86d04324a15bc24918fb5bc44da3ed3124a868b73dd077dc4419325a782563b131ef25b09231514ac74c983a84fecb)
(br 132
(br 54
(k 6 8 0x23e898c565a5c599351fcb731596a11965060e226d51ee89c1c4cb2deaab0b39796e43501798a59ec4caae0e1fc41d42b712f50b1596c9)
(k 7 10 0xa141c83865a1d058f8a120cc92ae26b719250b14898a183864c1c55c4d6e32497224a162ccc1670732c995095620286b2c2adef07649fc86a26285962860e3cc6ac7d1315707468d5142f5196c96283bc4c55c1ccb5b8d52dc55c4c508936488d314b7325570732e661562ad93071074fb2cfe79))
(br 138
(br 54
(k 6 10 0x6a91125464a85961eaa1325327f1e6659aa355024943ed0744cf7948fb44d07a8a65428d0c9838997d87aa5c41996559f695a0855c1cfb8887a8c983aac92a228332d42b7)
(k 7 10 0x11341c1077da1cc99990744c43bec9ca561eb713e4a95a16e9541956151658955bc9432d2a9922683b5542284991f6ad649fc568ad3551a5b82b6628d0fb3260eb7998ad3544460eb787856bec22e1e255112b5f6558ad64c1c2b662439ea64b2cfe79))
(k 6 9 0x809017aa34c5226838ff110649dd56285018f8ab8382560288a2498a23077dadc648c58084698a7ac047f9c89f1d49588b2c2ae222863e504a14460e285ead5))))))
(br 119
(br 132
(k 5 9 0xad0bd96a0a959865996c324bf5b8bf8384fafe228b11d509114757e47592525274cc97cae0acb)
(k 7 11 0x4144ae0e5b99664a84aaac2a28a12c2fb8aa44828fb16e65b2523392467d9154c8fb0b2bf2cc4edf6829925fa2d6e52d23838bf22afb0b0a563b2d12b8ac15973125a4599608b30d232d5088b18625e752b68acb828cb28aab9864f93f5563a8b5f8a3cc44fa3b2d20aabce427cfe458459d49f2b6974516d0cb61a2865126adaaa45f711))
(br 91
(br 125
(k 7 10 0x99a1c7f2725e96c15f8ea8f133f8ab931a3d052f0c9a5c750e6309c99e662231d3f845593415ea4c131959ea5f44d26444aba8f3144cfeb311d888a598a5241d0e4e4b09232911a96a2a48cc4554ca5fc46768b)
(k 7 11 0x64c1c7aa0e89883a8689d057a41d13a584f17a5b1f22563a4e509a09fe56bf11d23af54357e8b2264ad263d60ab324a7aa22989254ac43c1d424ac8892b2b6632f1ea16c9795d042c9e68d82884d84972824b95b0d282a58ff07648a09b41b4e62da3c4695394a2207620ce4c9a0898d4c638e9fc4465a24b33b0a2d7ecb))
(k 7 12 0x109a0c1cf325224672cb08d65851506f33d4515064694b22a8891a833fb2e0a1270732d921fc83a2c39906235162a73122741444fecb5f8992b43fc444c44ec7f98afd3247a2c94a72888459c4922f5222542462a53e72593fa4c2f4419229c9651e45b2df7430ad2622fe830795864a47078d9867988f2fc3cd424b57f07458bf0c33fcb4999225f898a227f2465a593cc828635fc259727)))))))))))
(br 98
(br 120
(br 131
(br 102
(br 124
(k 5 8 0x28ca70ce2555617e892554653cac51855ca52b0f0c32ad022fd125384f53140acd2a9f)
(br 132
(k 6 9 0x45a84798969299ea6b5b4f97c28cab9e92b28ca19a9c430e5621445b053ea708b06b60a36ba9da622865b01)
(br 148
(br 89
(k 5 6 0x529474fc0419e563da544f88d27cb19ed2a8905b339232c65b459234ec3d90ac30ce3dd8e3691)
(k 7 11 0x8094a4055e164915385a8b65f97ca6a8b011222c8d2a74fa2c4051a14e5b12a7b50891a2d1b489351b49544a8c12279a3d4a0f6a15786922445a366d5191b11242d6c16cce4ad7f2528aa6c053e09f42a848da454ec32ee6188d2561e1b48515d46b04aa84aceeba1b68aa69e42151a23d8653435d4cf681808a3a9b012543f95e30caf42a844690242b053eab))
(k 6 8 0x48895a9cda4ac444acb4284a72565a1fa8b30cab809e42064a0a3878b32bde61666726a35916bf4fc96d289))))
(br 97
(br 81
(br 56
(k 7 14 0x4495375094a7b3b16d94a022f6732b879e49790f4e646434f94a4adcd454d465627259e5323988a9404bf04f6536d2fc3c7ca229499e760df3b0df5b23c43d019dab695afccb9384895311aca2c4e52f8889cd6d334bc54cee4a91bdc9e848a165213e48ca4f92ab599a8b511c4896c3697b232ae731b0bf458bf2453e29cbf4049f1124699c91369474ecadadaaacd455ca795cf491d155309)
(br 166
(k 7 10 0x11b3aa1ef90673cd01459a42f6520d6bd34a4429443d4e913685f32c79a6b014585f29ccb5e9e41a49192a0208f25404fa19c911164286948c9496a5301358404fa8b214be2454ea92469491bb690f2365b2564faac96a56bf928f92446727d9689)
(k 7 11 0x5e9f28b101849b4850cb5ea449ea5a9483e90a48cee4aa9145237539286d65a248886d929110913ce77255493549495cc5f214e9116d2f996899c88d97c44b2e120db090faa9212792da3ce4a4249f65a245386319c919bd9691bc914458a746853af50a23485131496028b508a710f2f94e850d61ecbe8b549250d6cb236a748867276bf2369f2721527b9290f2a49fb697c4fb2d125b)))
(br 84
(k 7 11 0xa71c64e9f24e1c646910ab33cac214ce4ed27579170f07129e1e790b5459452450f12287a2c48abc45ad4d640487a9cf32f08b7989aa7a714953e222711163d8df2548bdc4486716c2da24558b695a153e4ed2721e43ce280af41bce22aaa8c3d4533cad16bf)
(k 6 10 0x87a8448d9691091b2d22879e443d421434d4890f3ccbc929e64953e49437b2d22f71260424e28b80a7c24596af97884a449f7b838a2c478849c50145a857eb5)))
(br 87
(br 100
(k 5 8 0xf665a44262849ad260d69165cbc65bdc10135af50a2cd1a17a6b48912a3)
(br 89
(k 4 6 0x12348b2c44a8cf71f252d1248a7695)
(br 166
(k 7 10 0x156a92245aa1ea11aa65a442d448a84d62d45a8fea1245972f1123cd013f48094f0f45835c047ea8a49e1ea7498b73546aa2c7b24693b2d22791523cd124f892b54929ec93b2d22f708b5092913931cf3350d6bd48891156c727c27d572532d12a3)
(br 34
(k 7 11 0x2aaa7cd43d9161bc519e4d62a66b558892549165ce43f64656e533d15617d2525f01458809ad262841ad8e895192a22c495ee7b15d94a8d233b08ba4b3b37860a2c298d6a39183ce4a8912a2d503393e6962521ad129f405561e61f6735307991d3c91d1c5aaf27cd2d9731146488b5055a7d12a315b51a44be4be0213e8925e9e83cc8d2fa5a459709)
(k 7 11 0x125122cb1224a5aa790f64953e32d22f717a2253e28e897ca8c4969614e792369513b4f54591894cee1e4052551491cc6966b49849522494a79e9ac244be245454be02244fd2530f539e48796a35522954588d28aa127c06b9c9e5029116a13e6b22c6f48a559763)))))
(br 82
(br 81
(k 7 12 0x3f42d8df394a42ba7116c8b34b044597a3f52a791392fa1a4a52a890ab988bd2a443cab60b1cf3359294e6372721a4c511434d20e2c722c0e2bd2d8de9120217d1617d8e1c57a1c52a799c8c72f45ea569518e36b0497a465217c22acc86abac709194a55122528dd4c5fcbd533b15d9490d4686f1ad222448912244de42fd3e3694554a1a71ad84e4b64b53b54b04549c60309)
(k 6 10 0x14e6a897cad4b4ece27927648deeb311a449312dc8ba5687a027125680b54f2ab1ee27292bdd1a10936afc31e7631e62794989ca627945b0422c4be02933c8ab7b8ab12ba8ab33b4a97ea9))
(br 132
(br 72
(k 7 13 0xb516180aa4a5992a7022d2f349c5525387132d673d1e42a51665966f711e52c23d292d99254d6cbe2724296e0227aa2aa4e21ec9f23446c056648c53c73369534b538349b4b327c1bcfa1f4be1932f35af596a3)
(k 7 11 0x44aac3dcbf55b044051a3cd016096d13ecb44a8c0d6808be9f5583dbcc0be7b2ad0b0127d46202ab0bd29ea67c8f65b45aa444827ce280996ab29d8213ebf5a88502d97d8264894a7c4a566c9388649b4b380a341eccb3a835d6de689518930ab2fc5b4f9925f08b16cab2fd3e24d927113552d3b5197e1ee5f0107b47835d2d2645a9d5273))
(k 6 7 0x12a7bad465916a709322cd6a90f67b85eb2e621e4798de8b3dcd64e46497a470da5e9525b48e36a3))))))
(br 125
(br 102
(k 6 9 0x5fa5460a842449514e4acae2221e95c9424e1e294a795c46926911b47d6e60a027e9e4608a52bdfa2bc90cec4591f41d8d6e892362de4224c2ccaf9ea5622f9)
(br 97
(k 7 10 0x4bd212fc3c97e202a92be5e770794bd534712287921243599787910f4bd0abf54a9c1dca11c55997844880c844aeb27154cbcba0fd53cf49cd3c4f5ab0f14f7e997213c86acec19e2219e4b3f13e319fa6acbd7e97052a5e720632fc45253553e0a938c445792f88a42cb11254c9522f7)
(k 7 11 0x53c1de5653cbf4b92b2cd8ed52dc958935fb0427ca1c3e427b88397848c853f4bcf627c7b2cc1271729d932f7e9211123bc5c4a5123cc7c0f2839088364cbd6e10290c7c27c40a4642122a764cbc64bdd964bc90883978917b9ec34921339213d849922c997bf49e90143e5e7bb04508bd979214bd3d3c83c92263a0dee21f3d4aade76af)))
(br 143
(br 102
(br 85
(k 6 8 0x3bc6c4fbf428e5227c42a9c778da840ee8d1069f8483ba3440a7e52c111a1b50f25357609014ae362fd3d7e9e48d8817e84188329d0b354a582f9)
(k 7 10 0x6730449adc96a1228f3d27d82a30a30ceb37981dd4a53a4c5393ea360cac1c52116d4e28e3e54e5b51827e7aa5833a268e5b59c6c609fa7995e1de8e3045995efd2fe2e1e6831464fafe4e224809e76d041a25461e489529944f52594a456e122b70b71b0b2524d32513d9487ccc4488eb3d3cbf4519fa2db054e8b))
(br 127
(k 7 12 0xfd41a8c518a93045386933a8de612123d5293242a318eb36acac539e629e5651ca396c48a5c64891324b6a75185b59c6c2be96488c1356562a46096aa72bde615e16d5248c1495598f33252b122b3122329092bd12354968f2fda5a5683519ec469251f2fd4187cb06562bd92ab1562354e1f2734a8a76093d22490a84910752467a20d12955785712264a9c4186d4692b4a912488896499d46cb)
(br 87
(br 101
(k 7 10 0x28446b2484994242a12453e14b48d4e41409661e63aa9c37a452b4f0794a8695aa8a1a47e9aa79489293e4a11067912794a4642245673d1fa2068a324a2c852e122955b89509f7ec1482b2464aa6468f64fc864e89)
(k 7 13 0x8b1ec82a6226248add16558d5a2a0c7e8915b87b2dd3150d560793aa2c3c9eca5a1e50922a3538b70f24894744bf44e56e1f3474bc22c7b448f248d4dfb31051e722265f4b5187b6ad15072103ba14b74583ca9c79a0cf65584599489122a751b24225464144886752d12a33da36b3))
(br 132
(br 81
(k 7 11 0xb31524497c3048a598da5e92f54d3c659aa4f6363e673271824497e419661121b57f392629cc6c4e52fa7a4f2b38a944ac8bb094e2a4e210b294f63612f95a7abd65829e8359d7417d4fae9b46482ba0d66bd9c8a96aa4465841d554728f0112244ce4b60a73946ccb2fc4893e5f0dab7083214899cbe4e217cf92dd6673)
(k 6 8 0x5496a8b32c31d6e2adaa245967927a29438a456e1c44f97c528e2a70e283609970512b16397a2c27eaeab608ab25daabf))
(k 7 11 0x24c5ba0c3ccfd53a2cb58d5959393f4d53c92513e44bf4a3ce5162f42da9e36a30f20d595912974a88d0d2bd51b2c9296e2fc559e5fa2ccab6391b15d5967245a368917a5f9e5461e44fafc5184a4b69f5fd243c97e816092912b5591721272609aa22444bf5393050622652a30fd448713f4c1ac88994c1455afe4ea5)))))
(br 128
(br 95
(k 7 10 0x15327095a554610997a8cfd3cd520a384a3c3692b348f29322e87a1a49cda8360a9416e60ca61e24b3b938c107994bf5258b92b14240a2e5ecd0479472b22e1a22c409523ccae4228c4bb561e24a9ca8cfd12e50b564ec3)
(br 149
(k 7 10 0x5388b54cbc1a52f54a8cac89acbc93a8e12910c79792f31de66a8c71e5821094bcec48e1225d074f2772751a940ee53c6cc194851b0612cd065a5d6a548b50979ca44a9908484ab3bb54cb2a4f2424f3669272ac5ea5d23212425223cb2c50909488695e86954a9d46c3)
(k 7 12 0x3054a21e304a3a5a2d1b1467b5791b5859aa715284986668c31aaaf23616e3da372948b34eeb30488799083bc868b2f25f27578b0a731b49c28c915392e122af2d4ef2f61927149328b5244ef2f84b2c33556121978425466b91897a73098bd2c2bd093354661c6c0dacd60aad4e17aa34bc244539422454679618a1204c9122509e55f2113eba84fa8e462bca3246a70f64f97a9797c25974f)))
(br 134
(br 97
(k 6 8 0x212a31129716a116f3549dc2a642236f37bacc9591e4e50f1132b519e6bf17e5792b4254628cbf17e4b88551cad52a712e5a8339a449d2b34d6495c2542cb)
(k 7 10 0xa3042c6d474f0a38daccbf32c7994f5389da8c79aa5661828792f79ced7e2a44f98ef315225e7184a8c234499065fa7c53d072f9cb0656a50c13cc5099248d27348f2a3ad9238d891d6c799473b1e61ee8d225931b5985927e48e8a2549f4e64e69424486b224e97cf672799e428a651ee48e8a7746b2596af))
(k 6 10 0x64a9c0d32b0914ab2546ff1053dd124894e1a48924546c31393ce7a2549729e9e6089f3cd4248c9ea5f29488a3245922543d9232f3fc48a5ef7095489469f9057ec9d12af))))))
(br 96
(br 125
(br 102
(k 6 9 0xaf1321cd212a4f95395e1f31d1f254c05271b0f68e845aa602116a904699e1e99909112671d1164c93d46c85f2ab)
(br 122
(k 7 11 0x2468f8b51e63aab0f70f652556798eb1c122358fa41a94798eb544bcbf5a89924ca3a5e8b31cf295c343c89922d7e8998ef915a52848927173dd5e4bc97ce54e22ecb4f93b13b4193ef70892d4799c8b5a4cbe1a2669dd5c8bd0c4496a8294a54cf747cf339558972240e7434f93948a0d8f21)
(br 137
(k 7 15 0x9725a948919e95aa70813d881528811021accb2948a7c246420a52d502972dc36902a715e9f13ead09f2055e899489f48413e6529e42a586852addaa8307d3d9221f4918b8d55b84be3a7343487a04bf0a920652ad53a4c22e9f4767a27cca27d1d44887ca487be4fa20c539cc3294e67121234ca56a5d4aab)
(br 142
(k 7 12 0x1391064bcbcc70aca92fd31e020b6a731e7279086a0e72f72fc22d56638e21ccc71251a434930eeab28686a7a95a2cc73cc8431cb214f291395bb54c73c9ee22c4991745c6c7b9cc5bb1e429108b31c8390718f393ccf448a7631e72f7b1854cb4b52845081dcbaa194a1494a341ae52910ba525fa8913d53d435594f4f6364be1a639e642af)
(k 7 10 0x152a4b54868f25fc0423492d4d568687bcacbf6a98f392468694b31cd65fca40ee794191622c1dd064595ea643494a1a832568b9793914b97ca433b1d1b2121a20e524050d12f87a0f293c887a0f292525753986cbcd6107117b8932b449954448f246a0359116a98419dcad116659791aa512f9488d63a4642af)))))
(br 85
(br 102
(br 128
(k 6 12 0x7923c3ca2c05953a0f23b492196a1e851162f92b1de3a53cf621e852526d4fa848788396caaaba6d256a1c865214636c1e128d11af90ee5f92617e83a57234b51ea9)
(br 131
(k 5 7 0x8d113849f32b03ca2d4e424f938c7444529928815552d89891a5a8553a7c4f44fcd5f227e530f)
(k 7 11 0x1591dc9f204519fa2fc772da6452895cb50f4c92b11e9f54c849593e29c718ea3709077879068e833a4e8f0be3995e7724e83132a74fca4958abcd529aa846902831dca727e1ef9096a469f4c8999089f8482063e95a430f7cbd43e506234f995a3a8783dd1a6b0a3939ee8321254a5a8f08533a2e7bafc1cd324b50f42a9d3f13)))
(br 82
(br 70
(k 6 9 0xad21e1ac779594956c8436a4296c048385f8fa0252d1f65ce477a565f91320256bbd2ba585f99c41a2c1e4b6909dc899fe6d8f8ff4ad073bd8f2922647d075251327aa4bbd5a4ad39418a34860309)
(br 106
(k 6 10 0x770404f32b3b9de971073597e47cabafc87a9e484591493cb1e772b3ba4c1e6428390177a2c1c490c06464ae5a8f079b69094b52924696a1f2132867146b73de5683)
(k 7 11 0x83036a5a655194f9097f0112e459070f17e49dea1e60e48490cb4bf8089722e1e21ef51172141823c978994f9088f5fc043e902ad1ea8397e89c3c8b5307194a121522a4a27523e7aa262a57e7db48592c67aa648fa0e89a565faa6aa1848b5082c95244ca1a372b909d495a262a57e7d9684acee970c78397e164a1c854e1c50128695c84ee930be0b34b4854e8b27244d1f7ea0cf31d)))
(br 87
(k 7 14 0x2034b3d5052724fa1e50e032120aa68448f3314264243d2d41444a8c356b27ca72797aa0c1951a4750f27d1227c96884cb51d5a92d90d3c43e4e25e8e7bcf4a1bd487a3a3dd3e89358811ee9f13e469944fa2435642849f2f541c4c22daa1ad134f844a4aa33dc4488935c4c8a14b3cc0496c4deb0707aa028e9dd2e224835096323b2146899893a1642a10484fd3dc5e0a41c8ba4e7b96a253ecb)
(br 122
(br 62
(k 6 8 0x4c5392727cc7428e023561235673230aba871d17e89cd5f2554799cc3c132a72267ba98994e63b2d)
(br 57
(k 6 9 0x2fcef32d432864b60f1d10907b40ce60b271463e49a4c4acc046ace4f93cc7cab8835191d27c53c244cc053983c8c9689980907849f313)
(k 7 11 0xf923c3cab4ac88f20c8b1ecaca7e127ca841e672485f2811574ce2e28e4e1563a47441a3ab5a58a1c845a88329cf3398788114675116408bf2872128d3e6596a6447e0a41e5a20acb07922c87a8ea663d0e424743c91d51cb47784fc5d2765c166220f0f4b493c167289)))
(k 7 11 0x131046a066218e98a365244df2ad196898892357f1d04e64f015f90529c53afc38a42838f84697f010d65557e7129e0e12146afc51a0f2d094aab5793a3f0577899225962148d16e53a0eb520e06d83a357f5511246c1483cb6270912b0a9586572d519ee29c55d4b53c1cef5f832d461531d296f95fc7c84bbdfe20e7308ea311a6711e998da7e86d2a5475520225e3b2d09744c3e267d)))))
(br 101
(br 130
(k 7 10 0x2b451bfc518975693ef51424e4ff1ed1225d020ad90cc51a21294a8494a344b8ca25c6594a24988f59c93194a053eaf10d4584186f9ca3c1de6249dea8b27297a98989428b11651a0c84a7294a5e5e256569e72924e86ce51a23649e1b3911f0906724e89a5ce244d3140ca53ea5)
(br 90
(k 6 9 0x25c485163ba6453946ff0974088f4cbd42428b1ee814c88b2423d65e89a054e11ba78e6772052e911121ad2248d164b9317f91f44cff0917fd2cf615a48c851a3d4989ea970f59c91394a4502af)
(k 7 10 0x4748d29c4f9134851ea5035a7cca11a8b2429f8d9feaf090a94af44ea606b51a4490abc2c87990a963649c51c7c48613010529953f1394a5c12750a953e116a5212a786b939fe91538ad2444a50d359273ca952e46c2026548a132712246bfd461fa6b1ea869e440c849ea42369214fa84244f24e5462530190a355f23)))
(br 69
(br 95
(k 6 9 0xd514e548a714e83a7d6a731393e54e4e434c049f1425aced1e204991059c9a61a0caa31f280a85aaf50a928493a7d1e0a3484cf2b474918e70106993902398a11de8932a7e52cd)
(br 130
(k 7 10 0x435eaa74ac868a9669ea1224f94a40d4e6227c8329ca52bc4f8ee2db214194ecd949314f44893f610be244e24194f290a929e7b1b84c7c48612194a7262a514e4f94a2a4e709177a39e62253e95b365209f44a429cbd61aef)
(br 135
(k 6 10 0x14b0d08329e1b2b0d61e5024e52952c1c28d218f92914b0d5383ca04949aa4bc7ca533d5794a6b83c9c1e5aa2be1b1d0b51e54e09951ad4539e453c861a2dc7741daaf5)
(br 90
(k 6 9 0x90c7c29e96ef297071de48d3d52e0e4a48091b4a60f1d3c8a74ac93c7c8dbbe4291032a7aa72634d23684931a5c863e20253c8c1ac5f8dd2e0eaf14e123531332347853a4e1af5)
(k 7 9 0x334af0af3587799493a3d1b66a7c958af2364a51b529ea798f86aa36a577a5c3bc95921779ac8f9de959e54a47d5e19b0707183c9c24f29778a3203392030983a9483abd1a10793a444c5293c92b3be42a514e41cef2b853c1cef8d8a510793a7d1ecd23e4948d86b6ac04a783abd4323)))))
(br 81
(br 99
(k 7 10 0x4ac3fd09328a53fcb71f24e84844cadfeef0f244bd48f8a53fdde2442d9dea514eff9593b4ac95a0c7fbbd1b231fe3d48e9392364ea5c1cd611a538891228d35c1e7606b9c94b27020c96799ca76f53fe570f0917a893a9414e41ce522f5958911294c438c26568f2524ae12838f8ad11ea512b978d208384a72f53da4490a7252856ca5fe1ec488d32b84a35df05)
(br 84
(k 6 10 0x3fc3fd4e479130514e4783da259aa115a4152d8487fcb4fa23c3fcd53591f2b52a5c087a3a9596d32ff3e9121019d87195a951ebf)
(br 79
(k 7 11 0x42491d845f9de49d0f8988d83ca482a1f0d21e3d57ed523e3344bc25de16a71264890894ba46262266b14a8314abf6ad2c41e265851e11a41a961a245ab2b10d8296a7b226212669ac93bbe464b42965aef4b8ef127072bd6b1b)
(br 54
(br 70
(k 7 11 0xcd245393e489833ca53977c2425291899133bdfe113828ff87ca59a123131e6488ceef406125b1222367993d4acbfa5ca493ce54a21ef9668ef29620e7391c048314a6724691849c4404af848ef44d2b14f4ae470143d9a43d0121237a972b5284ae531f44c91bbd2321)
(k 7 10 0xaf3d45f819e56bf4792b41a94668539a5fe3d47a9a5060f9959a51ea121e19e562fd1b2266a8b52fc8334cad6e4ac1df095ac6ca9bfcd53aa2494a1225269448ff4be461ff2927b091feef0ca4a513131ff2b3d60a4ed13226ff10689b561e91))
(k 6 10 0x425291ac94a731b122479a495852a5e372f17e4bb54448ff2460a25a914b9ec4a59a484a3ca626122977f929434978ff958ffa5c851b84a341fe932268d87895c4c95bfd7ef9)))))
(br 73
(br 95
(k 6 10 0x1273d4849eb07286ff05a94ef54090723e83c2439bd5136a879a86f544dff4b19a1b54a434815390d0eead25c5b7fcec6a8424db0d127368791c52ed55299a49ca70b6b725dff2b)
(br 130
(k 7 10 0x93a9e57898bccad7f94b063c9e735b7aa9c0f331528ff12252b1deb2b1123fca53355211b2b27eb23fc812b234b1e621228dc9c3b94e95b343787129e96ff948ad9067b14f639ff2b0a79ec6e131f1024362212e9ac6e1227c369029143c4f92252e1e894ac5aab65313)
(br 135
(k 7 11 0x41d130798390729e273b18e3e5219392127290b1c9c852a0e42d57a9217f90d3fc41b56262059b2b03ca961a435213e5ea49ccd1aa29cb563bd4ff958d531d1d1aa24e1e6773963a9409eb1d4f3b52cf2af08114e5796ac79c8c7355f2f583853be42d60f2912e53c34ff054e6b2983b56266b)
(br 145
(k 6 10 0x2b48ecf4f510d404f266866a431b242f516a1ce430d35d3d1f04a522710b6a7297013c8a50d548a842052229d017a88157ad4d707048a84b5838d54b99a29dfe0f2a53fd8f2b)
(k 7 11 0x7315ec723a908ff95bd457895c8498a52a77fc7c8d81e672a71ea6b63c1c25c39a9e36252a726307408a77fc4c958a5334b63343ba46363d490a26916a91f25654c4dfe4ac539fe41d5e14b4ed4ec77a9e45798e31dea52e0e6b0695395e46d3e1071741ca740c4d6a46c63bd46a9ff2b15e7f91b3cc7c948549ae367fc4d2f2d)))))
(k 6 11 0xb52bc82a9c284a79d8f6294c7958414bf9490543e1aa533477a1a63c24e221a63cac9f0d54354abf2d853c3c8297f0d354539054fb1dea83)))))))
(br 100
(br 87
(br 101
(br 72
(k 6 8 0x1218e9bc8d22690a7c838b0c252132c6c89a4a1ee779892590bfc979ee4bd1394848cd72f44cf7989314943fd2f45e4a7dd864281)
(br 80
(k 6 9 0x1454753113e3e49fa29138e8ff2ac819888fa9e25b1f434c689d14db2111641c45a1a83d84da4bc5164251c7d130ca55c1d0b09)
(k 7 10 0x53a34891124b9456b3110a4b885518f907ea9cf28b10a975a82b4a751ad51b0109713ead428790ca56984538ee569051a28b293fc4faac0cb454fbec368f94fc4c559ff2544c845390a0da412268913ead9087fc844bc4dfa0a5a46633c921246f545a9c3dd137aa5d6a81)))
(br 131
(k 6 10 0x21489a053e469131133dc6d22b325286898a9d013c887ca51b89a4c21489244d62446d2f6768693953d5308522491ad885244d7230a1969315a9394893584d2e36a32264990a44889a1542ab)
(br 125
(k 7 12 0x2fc852540490bdc14e935493914f292521032fa2c056a2536d14386a371d0938b9ee2354f4590ab42427b4888094540a7c22465476422048933832c84a2a055a93040a0cce918b9214bc4848156a4c9153bf406d44c85261b54210645ca522b7)
(br 137
(k 6 9 0xf716a45e42933f4498f74293113f2144922a314b1fe32a0d6e4948325c949027fd2d5a08180d14ff7e9ec5396e25d5a2448d2148914f4b518f759c6c22546284895b9faab)
(k 7 10 0x14f22c54902828a92628190ab421a7b97a0af31ea53c8b8095a4051a434f550922a3091519e61ee8115b21868569ac3d51a56a8e02b307f8ca835189782829d47293fe961e65b85399547291470d4582b52ea78d8242a15b8a151a0d571f)))))
(br 90
(br 72
(k 7 11 0x8146c4aa4e7f9f624f2f839057a86596f4d89ca465a0e20ea9b0c24408b38d9132128dace0e1dc52d052554e8b5b89725e899ccff14e811fe9565cc446d0a1671b1f677d85320ff46ddf314ac779f7615b83ba647b25c32a9c32add9721)
(br 122
(k 7 10 0x252739f94345ce48f90d97a7228c839ce530902ac9f29e5a5f9492f12679997059ca044587359859cbcf7568a5a4c7baae0e2ac53a2d6e29c29d16715188694e3fd465597c3e63a869cc5588b5392e8165cc44c8f21b54625f450cb53cb5021e55629c4a4daa3252a2cbc1e509949072dca796c4ce701)
(k 7 10 0x12f41c65a2721196133217792f8991311b9a9f34b83cc449a5e799662431b0d68d9172f778b7126a74be2625c4592f3ba65964d52f099236aa4ee5b1325a98a6b4b83c0442529b082b52e5bc4e4212a55adc255461cd671b095778a78987c92aa334b2e62ff)))
(br 84
(br 127
(k 5 7 0x1ed322643b9ee7b48acc475327eaac908855686b29e562157ea3)
(k 7 12 0x80a648d9fa5444c93f0183aac1e70145913133075585393256c843d9e6515218d966484a7cbdde5fc0414e5152ead8dc4c2ac9aa5b01518b3226ab28d322aaa344c55e374b0a71ad470149c1ce70910214e59947218d873424ee2124be272924284a4e29c9789c6e560a38ec6c2735551c244a8498f6b38987b2a289a126b2271b51ca60e91))
(k 6 8 0x11311a42c1c84842c862608522627217ebfc2ad0d9c8ab43612f5121426260cb1f277079491f2727ea1307243138d91f17b1329c7bacc1a57a53b2dfe91))))
(br 84
(br 128
(br 95
(k 6 10 0xab22c25b3b47838a5c15d2d95a5496a3d4628c9925a8f55a945195640851aad164b440acc4ed2740a2c49eaa96a56ab47b3428aa14b4ce2ad2a4a4a34b8670ab514e30712755a8d16c3)
(br 90
(k 7 10 0x123484538f691cbc83c4c568ee83d2c3a9321170793a123f495a64ad9092a41c8114e4bc6c56a0eb389a4428cef938954b822e3a4888b3dbf43cab4ee0ba3da2d131569511b4987145a8e0ec3126478f623c8b539495145188f79a232da782cd8ef307553a8c94a5a8f9591123a90a52fd3b87517529117451561d546204353dcb60ecd)
(br 80
(k 6 8 0x4aa271b23c479238da8c4590755abca2895968957982ae5b2b5188b2471b28a8112aab838932055ac314e919f63ecf323cee28c8f1113baae561ec51c6c8f116812563daae0ecd)
(br 85
(k 6 10 0x1f4f6991dea325a8f03dcb6423c87b23d9a7719a08f669476d1eeaa30c7b3c8c31468988b23c95669ee5b0714a6698628d1323a47946a512a5191f47b3451b0e5b2b)
(k 7 10 0x14b0714e83a2c0e663c1d4aa308b83b0caa8a79698e23653dfa9330cc73cbec46cd63f52b3c8475fa794598630d092b4529872b5192b1fb138787eb0c5295e899ac9514a2bcc37e95a797d87d1867711b35a643588db0d2a7b23c9d8a58d88fc6c93a3ac795a8e5a97)))))
(br 144
(br 125
(k 7 11 0x2844b9ee7331c40a371308d95663c74ce2fc9729e9ea924acf296c7532a5156508ab2842863b1b4289f0ab8ba9f1d7e853a0a9356abc16b1d7e89329cc7256ab4cb345389ec75397b8959dc5097ea713e48bdc4ec86cbe3a1ef1b4888da5e567b889292ad1b7e84091bab9dc48bdc48a9d5ac3)
(br 119
(k 7 14 0x9f15a51895ca4ff33b0c8d845b365e22cab4f986b523a4f87e94656c9cf729d866691b236ad7f86391e8dad522334c395c8c559431163d957498e8972ac7b19a61a9d3e1466aa8422546974889328c499465f91b28c8f35556a53346ab0e572d14a446126689595a7b7f9390f648ab455cad8705)
(br 137
(k 6 9 0x10946c1fe9751afc4b8972fc45cf73daad3e284972ac892fe3a29cf795cb43fcab92927122ad4adab0f)
(k 7 12 0x25e8dc749f1fead18615f1146e3a4f8af30d5aa72fc61cac1e54a6195f0f14a7f8a72fcad27225d2729ca5a6cad87052367f89928d9a12b25e3677618ff146c35f8d518e5092e910a12ad9a29d7e9f1fe6182552ec36acae5a24a910b64b9565fa7c8dcac579861871b48a12ad82893a8cad3561f1f))))
(br 136
(br 125
(br 102
(k 5 8 0x45871489cc1de8e4f63a95c6c0fe45a56718e91d0a133cacf6ab12225556c7)
(k 7 11 0xe71b12ed531c951aa59bdc5fa5e2544aa5daa25a953dcbf8ea9423671488892fcad2456627d1d19c7b55c4c0639ee893daaec641566af256b084b92a7b0f74fa14448f63b868f70ba4aa5c46d22b511227d0abf39825ce32f14e578ce6b13e48bdc27d0a5155abf408f72cc8389719eae3d867959c5560ab339ac3ba544aa5c558914bbddaac3))
(br 137
(k 7 11 0xab4a51b2522ccc318729aaa562db554ad56bf1124b840b340b6d546d22a309f94a366ab0d424752b5f82253e7b4ad572d25615a974ae5e93852d3ea31ee8e1ed2b86848a9caaa8e53a841d4a151986978d851cf69f4ad5705)
(br 119
(k 7 11 0x254a327a4a88951cb423cd525493a8e5aa12c29e92a7bad50508b28d2d4152e4755628c8eaad7ea52360e625d1e639566b12e50956a3968459cc49d2b4ee3a4faad7e09395b1c95aae0b0924e95a1a20e8b3dca321b0509528dab2d508a59aca34356a13e45a044490a55ca7a585b9da5627d17294357e55c7b24eaba7c3da0e51cad56c3)
(br 131
(k 7 12 0x35a468f354af102255aa0ae6a9026b1228b9186b12a8b87b0c22d860f69f4091ecd08b29c84cf49516645bdd2222c51d6c45922956188b4a448b1c51848a54a752cf64b51e1232923d176166ad44a52d5288f668cd29442676735981cd3ecd458518e6892148121a19d028b61afc225465f99aa691d2bc91a1e96b0c8e8a14fb364a30c61acd2a2aa731aaa523acd09f9188b87b0ce2ab)
(k 4 5 0x30cb34ac49d86bf14a2fca70e253cad8705)))))
(br 124
(k 7 10 0x28507187131867f8a38984759aab838ab1cc2ae3acd23a95b0c668ab61c7c9494259881618a8c1d5713aaafc8e99a2aca112a2049da2d7e1e4ab2867ac33360e28aa125e2047913eab83d46270f12f12f1ba883ca04a1579390ad89c6c508713c8895f92b0711ba890f50b558641d1b11b38c759afb)
(k 7 13 0x9192baaafd0503aa564fc1d560ab839e41cc8f0c39593eab83d557e4ac0ee5392f1b8f827e3a7383d2c8f84fb0e0f235a828cad8dc4e0a710d596846d2e712a2ad8287b8d6ef29631def0744d6a9121a2451e056cf60b1f3bc13e48a3cad82c4e3610594a5aef798a325a29e46c323c778c338aae0ea1)))))
(br 124
(br 125
(k 7 12 0x1e43c96f21102404f211a8111d6591d8d8f5409175584f9eccb2dcdaa116e3d5016588131d5a7990abc0bf29508ad2dc1cd3240b2e424e47b0f72128a7a8cb2b60244d458887b2b480b2e42810809eccb40a855e4856111d4ad0b112b4204954bb2d0761ad4579070b54ac45560b790abd122369331c63adc63a9c87a0e8d8718e91d16b2b8891b90aad32cd)
(br 135
(k 7 10 0x55c4c11321156797ab1c83a0229dea404355eb1f07aa85ab1390889a05faaf08ec7c55c4c24c8b4086b55c1d5e44c3c893408a3558a12fd17076182ac97a06033906b22d2b97847ce6990af56a0673217aad43f5075793e3f438c1d562dc90a8d121ea20656b527ea3242899ea83aad32cd)
(br 95
(k 7 9 0xa12261169fcc63e30cffa5bf4116a127241d16817a9fe44d1f22228c8f83cad860654c902f530c5696e42546ffa5ad47e96e23b1f41d461571d3fc7f91341d572b4c842662a313e55a045a9fe40946459313f49593f0755a66aacd)
(br 80
(k 5 7 0xa3146cb0b7418b72fbd4838ff13156a028165abc44e3625680a5d96c3)
(br 64
(k 6 10 0xad07a99b1719b1b59c0480a623d455906cd4c9310eec33fdfa30caf56c7c22e7ba8a7b888977ea371313980880aac22e629f668ad26a568f70157c1c2adea6195e202c322e89bd52ecb)
(k 7 11 0xcb0ad32c958dc1c2f92a41cb725d964195b1f16641e13131962bd06196ff56841ab43fd5acb7a86590656ade272115e0f73da571b89c4490a264c60e44ccb7f9210b795c4c98c1d9a16689943418ff1132c9cd972116632ca2a730745c05ea99))))))
(br 128
(br 76
(br 90
(k 7 10 0x22c5b077a59c43b91383acca796548e362dd97211163d88b3288b4784b6864b597215587b32c559e49094597a2c44cf632c279ee5f2d408810cba49032f28c40c4c9388b4b9965bc84e6f5049d1684cd47aa065e20eb32062610946cee1dd8e932128d98eb31664b96ecb0cb8b96e2c33b3b927958b7246cb7aa2e4291)
(k 6 11 0x2f483c3cab156bf1467d95624c3b9aa0a79de5629f2da1c863aab3c851cb50f3ed224bca34b4237213caae12c7))
(br 72
(br 90
(k 7 12 0x15e8123cc746c8dc844587b8d95e2468f0ee83c6d869508198a42242fdac95911e46ca99453d52797a9d962bcc356a0672790f65b95a205962be264b4fd09232a042c8852b503131613d5967e95b213591d30c46ebb2b071618f60f638d565e89c1d2a46d1110f3ba0efd15d968930eeb38da159a41cf50ee5760efd11a63902ad3cca43895a1234798f3597859c1d1b898852dccb2b64309)
(br 125
(k 6 10 0x12f6595a79090ab4f21e6731b12a2065e276fd22ecb276b7908852dccb328814bc40c4c358cb2156ca415b218eb1c0e6652154e31d6ecd)
(k 7 11 0x20f290ca7aa0e658cb1dca5c1e36af25247d138d832ca51b658b763909194f551a5c3c832a0ea31864d54649e42cb20e1e52f22ea7c85971b1394bca324ea7c8596d5578a363830d1e0da90a35472966c8c569aa0f26aabc28e5a418a33cb1e7211641cd635626af10757a7641e4e35626a30b34296e4fc6751b36530f)))
(br 102
(k 7 12 0xce458f33ca128f12b2fe221ec5a83c8d28f5f94d0f28f91a2e0e2bc2867b83ad4bf79890a2c9508d1ec926d1ea5f92a6951ca48487794851c1e5a0a3a7a9c263094590951c1e467dc6c3ed2b1de361ec5fca6222145d5642c8a1cb4af248853cca49595594a6296c260eab)
(k 7 11 0x8e9eb291ea3d50a2ad1b1eb29a69e45651d2b4f51b65228cb732cad19691b54f3211e683996242ab4295a41cad25e90b2c55916a391c244b545848a320e8b9484bcf284c34ac9454c559486131b1024f90710af515a7ad2c56becf729578254f6236971b51e16c972bd021c51145ca4252f5ba95a7915a8392e4a4711751617e8b2369747c2586b5))))
(br 132
(br 80
(br 102
(k 6 9 0x19e56a311648e568f4444860a29c9f899df1b0f629c654585f99d4648e360ee4d5171d0bf3bca745a7d1e44c36a46a708b53c7489a7d570707b2563da3e0e236b52fddef3)
(k 7 11 0x1162472b3ccad5e8da690ef8e9e656b0c7fa444f90d79851c3465bfcd22371f2530732c8988b24e0f35197214887721abf0389de371f08f888978dc4c2228b47bbc3bd26244854f92d0e286afd1625a5fa2d1f070f741d161d52ecb61ad43cdea22c53c6e3e18655c6e2614f231463d84d246a745994ab8394b094994ab83a1a4548596af))
(br 72
(k 7 10 0x1df11354b71064ad4e899dea317a3555ecb0d5578a38f894a3663a8e0f231de2371f2371357879d6c53d5a9ccac41a564f5218dc7c106adab4f628c498f641ade56ef63c1447c98a72ef8292d197317b82de3f0520e65cb47999683dc4b24c51b07908b3cc6e962ccc77bc1c13f078dc4e6a28a63bbc45c7c48d8f2b07323e271120a77a271b29630cde3d891accb71639ea568b4cb2e42b5)
(k 7 11 0x9f2f4b31662ae0f23121518a3779215588303c9d495a0d4ea32cc83aae46c71160a3959eb1302da7cc7538e30755845a3cff20e227114faad7ecd0ff33477a3e839ccb228e1a22620c9f66cd497c36628889f32c2b49f1072f8f92d77a26659cc8991b77b3642b5)))
(br 76
(k 7 9 0x15689bf4911667d85192b1d5590f0837bbed22c71ee0c78ebbe4220626b509f5a92b4742c8f729e969f5584faad7e28c2556a8b0958e84094e8996d3eab8385b94f1b14ec72563d84a9c5218eaadf6cd)
(k 7 11 0x2272144a44566525651d7da2620e41e272909583b554548832e470d09f44c4c22685226914490f1b4618f69194bee42af1218d91394889c6c898d30d0f33d93eb4a4244d23295790d2042b6d23ee365a61a6928ab4a4220eb4a552148ca586b512f4742be9e7b9edf623c4ac6cd228e9ea7d2b13ebf057a058612af327cf60fe3395e9f55853a7c4953f2345c1e52cd)))))))))
(br 100
(br 122
(br 96
(br 119
(k 7 10 0x15a505421418fa2d4eff14e0fa36d0448cfb315084bb2d5a22ccb5ac348690d53b1c5063e142658c741cc491ce60a14265c9d237b827cdb2748d7e20f2d0973e90742896a24da49450cb5225ad0626ab)
(br 91
(k 6 9 0x14641af46d3fc3b8a0a0ca0c4cdaab0734c87b3ec8b4488b1f7133e816e563da8c4c6968b7f891147399b448c140db413e522cd55a9c2645251336a1556bf)
(br 147
(br 101
(k 6 8 0x122af17ea727c1679891e12a313253946ff0e63d84891c591ee7d368854faac5a8b51b48b4d67226a812644c9f6130d)
(k 7 11 0x20d313fc6686d8987ca44a3286839b506ab03fcc72fcad463d85a9470d03d95546c741851c4c639468355ab463906435461270528cff0da829470d038a4e0a22546c73d90547c8fbfc4252b31c35164252541c55e629cc144c8da5053148916cd55a9c1f286a8516146ff5d81c46d45a8427d02ad0da459f422e828ea1e1f4da1cc554fa1556bf))
(br 56
(k 7 12 0x5f996a3146a714232c87a4c2aa8d5b0d1ee43e2644c5f51866c1c3e9073dc9f48c4d4212236c1448c4c3e522cd5388508b3ea8450a8d7e0c71d48d171231365aac27e0e8f895cbc8bd2c48c154ec713e2249122e815197e1563998e9f17a2ad3e21ca5a6a7340817d130710e8363a8d5a08722d46ff19a1b48b3e9134c4f948aad4343)
(k 6 12 0xaf44d96a324641e1e89a9c4045f20e0e14707569050fa1b542cd53842c1d175f89f28c7ba4596244bf29ca18faad28e2148354e0e7ba8626ab11243d5a1f46d50c3445d4ec7)))))
(br 102
(br 91
(k 7 10 0x4692a3fd3224b41277014c49955afc98873132a322c2d916919488fa2dfe26424a8b988951b44ac96822634d7ca4556a71fe24aa8ac24a60298a8d1a08563cc45587b4ad8f014a855c7c7f95713454b98ff31ddf2525af908aa3e833ed8e47c4aa6b2555cc42565e46836a54f60db4155ca522b3)
(br 121
(k 6 10 0x1fe2a68122d5e252ef5da840d68d2530751afc51c3dc1e52505fe6382bcee15d0e50d5183ca421e4a54652ff21e2ee4ac746843a0eab92b2931ddeb3)
(br 131
(k 7 11 0x15e5457ea315e18c8d5388d1095450246ced7e4ecef27c0d6a39da340739dcb51a779ed66254a10a35992515d428d12a5097e2fc9892295284ae9f5dca44d4a35383da54ef01bc6b96a133b51925277293da3566c7093a9d322a2712cd2212398c9c80a623e6a2714a953092d4cf615e89d4d0b350f754509a99c44188340457aa325a99fd42ab)
(k 7 11 0xbf5da34ef17649d573105fa06623bca7116bf94cbc59846acc9d91749d16bf408b329c2051abf9482d8f6b363855c7c5ec4c4c9422a2715ea9c2ec7fa2d1a4c91f405314a87fa2d425454311a6b14ba8c5c9d95155c9d02bf151409295088113553a2f2929240bfc94976c746ace4aa3))))
(br 90
(br 101
(br 91
(k 6 9 0x96d0c4551797a0b310e23088b25cb2073a9a657a2452b29141246aa24541a19053dc41a5662ff1124c9224b52aab0959884a9167bd049f8497bcc42651739424e30d)
(k 7 13 0x4a42065b131ff1d145a0a730d0bb2ac46abcee25f29262ff12a28c8b2bdff1d25b13129b0a822be630d4389fa8c9885197e527fa2c98abe2e0714ac348ba1b310379c5461c48d4395e2bd23297bd0c79a1228c5192a4191c11d0aaba19091570112e55d04b20e24092a8512e559643dc29ea7054090529d7b09988978951c60b3186c9c3fc22d0f235992325e93a470d4b92748c7bc7556ef))
(br 86
(k 7 11 0x13921b0903ed5f43949431e4a1abe7224d273be12811de14e83a8c83aacb3b7877c3493843c25de81499132541030721d461dca5b1d5679102afa1d049590755839a4cab5b8952967dcfc55907519e482a967dabc204c724df6f7a1cc4a283c95f4505f3cd2fa0a8b094098e0a5b1cef2fd0d5701)
(br 89
(k 6 10 0x951ee8512d4a52af30c280902a3202205464b50183863cb5017985160299048a1a8731e5ef31ee1be624a6024ed02a3a1a344bd3229c8722c45c7de6ef)
(k 7 12 0x4b50d1c4f314355a1a96adc41c639571f96c0425a7baae0e21a8b25aab5bcc498850d6eab8e8ab8f8992de1b3911a38847d0911f7faa72d9ca042050d849c5461171f7983587fc7d0d45bcdde06945a54117319ca249fa120fb86a1c73459c47d9560ca38c7cfb45a456ea7))))
(br 99
(br 86
(k 6 8 0xfe28acc3eaac2faeaa895e7ba8c1c682579317b88d14428e0e7d9c6a22a2a330c542ac834b880c9c4b906439c48ba354709)
(br 89
(k 7 12 0x7ba5a45539544ef408b780a14425e65b857aa2610c30951840a8d0a8d07b3bd2a254ef7b92f52d1543de61433d97c25a7ba59ee8321229d25969ad46494a597c9592f9da0c4adeeab07b4765a2d72da0843855d9dfe4eec32d23af722a87a3e679c82e90e6d156670ce8aa5a7b94a556e91)
(k 6 9 0xf79c8e29113150d674951f96a144065a25a4adef1d47d22b711a4a9221ac23495368f27b7990925447d028d24546a7)))
(br 93
(br 80
(k 7 11 0x504bf0716f1316e79bfc17e899ef51838f75b95eab1133dd6e1437bc1c3d94d5bc4c3bd6e79bfc1ee83838ef44d6eab96a44244a1aa2852ad0d8388d41cbf798a1a563ed2242a541068583bdc214919492f135bc5443626435e610b352f449ddf0d08344cef42aae0f09)
(k 7 10 0x87429e61a5468d0f777a64264f33e9073cc7ba8cca3cdfe9110d4f9095183c90b3140532bf08997e32a7c388d2a34692309f3c90b310bd84c053228d35146ff48b2c28ce220e71559fe0f30107928e62ff10aab96886957430ff2ace3510a3434aba196f318a828cf35995cff2262c32d83aad2295))
(br 87
(br 101
(k 7 10 0x10a3e9fc3b8dab7102505512de2a4046143448cfe8184ab44083e966611cc30bfc3c9468196851456a8ea2618aa341f26325e7b9fc5844196a728d1ee899f50252c93bdc9296f137f88985ba4e6d7b9f55691)
(k 7 11 0x28c79a442465e2a2fb83848a1de641cf72863dcca8b51a34488245468b9383dc1c45bcc4084899516a346a9c1ef35428829ede60ab83a15463cc06342bdd57073ecfe43c409221030784d6c799ee7f8f740d2c92901a191f49543519e68b3ed1a3ec1dd0a1131336aad6ea10fe2044096e3fca18fe81a5c5429cb33987f40c24f62048687f40c55f6ad))
(k 7 12 0x91425432ad1321a5e957070bd2544195583a062a41cbd2268184ab448e564e444e527fa1486c251a4ad6eb311a4a8a120e98a3b3942812a42d06865b91b3b2ae2a27729434ab84afc5585588159cb50a2a261143a09c62a2cc1ad02bd102ad848ff0e2bd13193aad22cb)))))))
(br 86
(br 87
(br 101
(br 64
(k 6 11 0x16a9d16a429f2a3011e732505fa2c353a3fd473dc91c9e4208786d0d015a935247552bf0d20e4d65e93c06127f0a3428a36096a8d1054863e4152192a024e450e0a4386951c95fe8990544e8afd)
(k 7 12 0x2628d0a192a62ff1313ee42263134bca59f721808991828d949257f84856e991015a9828d868a1c3425efb5bcc4909853a771122367fa154250ca29214c50151a144364298a02b54688ea14897eacc9a8a2bf49e0be41cc685a0846b061a1073fc2428d1ac13f44063a4068a8b91f4364f213289a90593cc443531a39314964e47cfb8bc853a9f))
(br 125
(br 65
(k 6 9 0x1dc8395550ca8a87317ba7c41c90d0d3ec71437b90a1ef216090d2056a63a34b712940913a08a2cbe0229f0113b6d47642fd)
(k 7 10 0x8ba63212428e8874868a2de63250a93596e3f4a2aa50f011173dc4861a8b9ee6b548a95bc4c28a817e88710286c843990313474404ea145034554a9c909428089291b89a028512f80ad51a4bd2110e7ba4263c7497a371312f4392f80a27455492144c9da2610f2fa2c05fab3))
(br 131
(k 7 13 0x12f16641c343f546c71662a62656dee274276ab0911aa3102b5102fd13b7ea5e7bb1d062cc2cca143676a314294c4e1e4c49ac24a923a8487f98a748e89d2d51598b1e967b0fe549fa2767f0819dbf4a0926a9948a9868a3639ac1be2616b013dc7ec4d6608d26281aa9bc2b7353f4d7232624c68642418e27319ad2d471b)
(k 7 12 0x63a3489ab70911b468184f68da1ad444e822643da364221cf750aa4204c73d8a2aa4fd3592114b3c9ec205fa28a75549ac204c64693b2471b7ea8d4e2d450ce640d1487c3451897d1552205fa6b24e51c6e261fa6b28e7b28e8b9cc11b2142839d15524ed457e9433f56b2903a8aa8754c3497a3e11aa1a14b528aa9a3a2f1b14b3d94551b1d6701))))
(br 127
(br 101
(k 7 9 0x242b71fc4851a2361a10259c942050f1f7ea8c44e82475210b390c4d1fb09452872914682ce4a2c84778955ba8741868a721c51bdc55907270ee1a52ab798ad4909fa3982d4fd39a755649c2764afd5383f4d28114b98a3a9391f7ea1c40a3546c1)
(k 7 9 0x549faa31463f582ab0552340aa8d35aa5463055650c84b1c3de86b5087958a1484254ab4135909154f6a959c344ae12425215a882a42c710d28642973d87f0fe7b2d43da36c75984ed672111da1ad43db0556ef))
(br 132
(br 67
(br 101
(k 5 7 0x434509029d2528da1a13a9f28e4e2669727ddec116e83a1a77ade2830d2524be1b3520602b5)
(k 7 11 0x3042d489aa5670d0f69884e8555485b152a36096b55948b544cb30812a6aaa38d8a9126c114ea32b6538a338ad61b0721a21ac73d92b10355086d7e8a82941aaaa41076155502b5498811cc50636b531d66ef25227c28cab0d9a8810758696673a2886cd5821df2f25735638a92830d2be46c59cbddf450d62572f8695b2534b59cd56b01))
(br 57
(br 128
(k 6 8 0xb30d65985586cd43595f8694b59d1428e6ac125ec726a25e6594b83cd66220ea344d6628c65cbc25cb7a0c4e1ab5)
(k 7 11 0xa28a95984cb2e6228cef2dc5056b1b132cbaac4c2cc9354849c4d6a27d8e2a44692671141208e2815189f26a9996a931021ad1aa3608cb2749ab044996e4d4cb9795552c7149cb789ad4c798c1c5a9465493115b49952a309db06aaf783854a9d7e49ca916ab7898a91ee90b1cc12424bd1b89ad4305ee46e2755778938ea5ba745ba5d970d))
(k 6 8 0x10744ccb3bc59aa449ca93beaa1def719699c4c435266587c96d56bf9ab0441966083aac1cef7ba0ac7)))
(br 137
(br 62
(k 6 8 0x1418683d99c5b4088d39aa44989346952282ab7789708d3ba4c19cc6ab99831aae1e0e665a832513a8d897658932249755cd5fac1)
(br 78
(k 6 11 0x20e3bca99d8b74bc5ac1e563be3605bcecd3214c4f710f1de82a97da4c6090250a62a324228c93ad4c609798a42b55b9474742cd05facb)
(br 96
(k 6 7 0x54c744d60ea323a2a9273191acb15583898c1d4627c284c6a325d971b14612f271691dc639aa35970d)
(br 90
(k 7 10 0x1310f254c04a19972113e659314065e81152404fb32cf2205ef290fb348f61f67328e860a9a2d053105b2ea551e68b01262fb9794349c584928d2dd970d08ed544ba3b0da08fb43642504a196e93d16023dcb4c1c97a3f352d3272de631b)
(k 7 11 0x2cc81809012031f0f637ace36fd1461acb33ece62863587b598a2cbdf6739483ee8259d143ec40d54b3a0bf4a31f692c849087d966858e8a728cfb2ce8b018d81564a105639785b28c978d87dabeb4a825580d1445545a1a4a28b418dc861aa9)))))
(br 99
(k 5 10 0x23e08f9569691aa4fd59c0448e36ef0852d480aa566fb)
(br 78
(k 6 8 0x16a948a4b05fa3049f51c1c4ae42ef0ef142a91215a98cfd49bec2d6625082898cfd9084366a6324a8fbf582cb)
(k 7 12 0x54bec27f435a9432cc97bed53011073ec5d52a1e643015a9071670125e4bd0749bed5241ccb60ca4a0a42509412860e254858085525477a4a80a15f63bc90c056641ccb6084acc4ef24250e62fb12a3299659c056a2cc3f602cb13e0e280bf4b5599530751c6c48494a8228e020f34590955521466595582090bbc39a54d2484ca930a754a8c8da7e7bacc1c6021fca3a1b2d6b0d)))))))
(br 101
(br 87
(br 80
(br 91
(k 5 7 0x829f6196264560e414426c31313b07aa899a2697c2482c861a6d)
(k 7 11 0x10d4944c60a42a4b4f12251c1c82a1a92893a2e85246261b49d0658991d8b9ee85b08489173dd0aab22692a769e3dc2a6ab276267ba443e50aa383cd424a6513a42d9c4ed3d0e14682dcc92d3e4e4c432c35ee09da5a9eaac243a925428ca4ed44215467bc9e0e7f1476093a28c29c8c80a4a6320490a6292a769e3051221a92b048695192c54a2a028688192c84ca22a65204a8a760e8d))
(br 128
(k 7 13 0x2428528a51a423f8a2947909dd6e99182515fa26a44966f10a1a9ef19a92f92c844d4a3a831b4a6b289bf41dde224af11352abf51252cfb23e9790da3bc489bf4cb45439211123ea26fd113453c8b329691a247e91f78a1a23ef123efda2995468d0794692e4c8b3132772683f561458fd40a8c97a64ca1fc3c53260a341dd32b722621ca38ebf512b5)
(br 134
(k 7 10 0x2340f193a0d3a46c1c1ee7f16f214e9213c51a16e46cbc3c5214e933435a9dc161a1a05462dd3212f5bc845ba4e3fbc53a45521304b0935939252648fa7e1de5f61a2bc51a6507f0ff390ee30903454e88f824994249de5e7ba344953a4c9fde2235827d)
(br 146
(k 7 11 0xb7998873fa7446831c1d2f414fef130414f40c153a60bf4788d650441c417ecd4468c6811417ebe626911829889acc4f148a4213a0dc8b9ff132ac8448cce194674f966a3469671e307157273f921116915b89d504899f2910939f60af1113a08aa44ca346b0446c973fc554694147cafd0cfb4ec85fa89)
(k 7 10 0x82c9ca2cd43051a4c93a5323a8b9092149d3049aa4626770f94889d2450a132f127446dee182ab27431c6cf1a5a466b0716a2d6ce414ea4f9160ab451833518293a86b54688b16b073f8992429d1f689ad49116a48a2d6e89)))))
(br 127
(br 134
(k 7 9 0x2344ad6e49d7e9d132508ef2dc426562357e874eaec21d423bd321f4bf17eef4e822abf45a844397e2fc6537a8d1ac1132264ab3b94e24ea31829d25290a64ca1094c50e99087b090993829cf7959be86a338895ce44ae73212423dc81439433bcb734d044fcf7b086995cc52ab5)
(br 146
(k 7 9 0x1212542452ab70b7909fabf24e469274a8ab2cdfaa3040a1c40afd3a1469d13a274d32116ef116e914a85fa14909465ba745ba4542bb0f90ef2428d5fa2d423f43bcfd5f9f490a455617e5245fd0512fd538205fa46a2546c1)
(k 7 9 0x1e2b7242bb11f34a8c28d1a28cbb06d46b06264254920ac177a842555612aa3116c15f96e146c12d45f8bfa1a345d87310e955aade2622cab20a4852a5faec2de428282dc87b3c744596f214aad5df31)))
(br 132
(br 134
(k 7 11 0x182a713532a8c328551950e49c77b043f9de9396ebb3ea6449d7608b17e6d9a9f582a114e5b8a09e260cd50e30429abf7893560c9cef32877a6ac1508bb2fcabb04535ee5d98218250cd57f2704ceaaf76082864f555fbbc50adcfa9d071132775b9de83a4e14624e77b053a3bd326512e565612b2b0c747b4c9c50eb5)
(k 7 11 0x2f44c9132fc854153ebb0631566a3bd3555b044164e2edde1656e17e7baac3dd22bb132b79aa74245760369f48783cd48d89155bbd82227351fcb711d5f90eef4e848aec318ab9391b2addec126a3f96e4d47b97f5510f0577a7662a116e21cbf5e8bd518103454c9f44f9464c942855d851cfc50956ef10a508a72acfb35608a325c22735166aa32a6450459cd5461c52e4a49a9c4654ca1d6b01))
(br 137
(br 72
(k 7 10 0x2ecab2749493a0f931cd556c107555855add274a8c13e8b716e951c4ee1823063b35157270ab1cd6ab74485ad4c5a92a730fa810fa5087d2da969d07d256a25ba4eab83cc47c9662ac5394655a2429d1749c0ca55da66b0731a858224e9f0ee9d16e952857725)
(br 62
(k 6 8 0x127a2aacb711a5b9024c43b8dab74e892a7c40a75fabb1fa5081f2639a9b44ebf54e18d333f556c1)
(k 7 12 0xfd2f428451d5f90a556e9d090c351a1c5324e90d21426333a8a748690a4ec852abb07504ebf54e18d47254484d51a42ca6020ca9d2361a13a4298c1c546bd50b044e838ac24b932b72045ba741ce362dd3a9598860a749926290a541be620dea325e82b09c61a0ca5b1f25b9cc4696e9906d18d1a7ca8c44a5e02b5)))
(br 142
(br 67
(br 90
(k 7 9 0x11b286f14a41c6521752916ea1bc44fdde52e0f1b98a5494a364d46d78859ca47cc6c908daf1448a71169932c04484f14c891a0e22ec2a32569727278a64e212b50d617892450de29923e9c8a3a7f592ce18d1743789c52b0d)
(k 7 10 0x8d7889fc05faa30c67e831a843e8634acc50d12a0c6959289586bc56e9d1014353e0cb0143546488195e30106578c35320f1869f53a1c49120e92c6d0d242495229d17e2dd358682a93b2f92bc52abb092a254646d4229cfa43428cc67e8ab254e90ac1))
(k 6 8 0x3bd0715683b04112ab4283c5ef353e8ef1eeb75a8b520ebb0f738aac5d96aef13a7895627455cad07b1add2b311e2285460699ca74939275bbc52b25))
(k 6 7 0xab60c1c4a8f1448f1958a11f49583cc4285463c65e274ab156f1156a190823a751b2425bbc52b25))))))
(br 95
(br 102
(br 128
(k 7 12 0x45d07a889d9772593a8c0d73f4b48b5195210b2f50d144690216e8b23460a7c4951aa3077a2d82a1328bb28c9384faec8b77a850a1def328c45add2b291f64593e24e890e28551822d47271f649516b74abc41032550883a850a0854ee4f0729a92add2aab)
(br 146
(br 120
(k 5 8 0x4ed27519568127c2ce764ed565da544e88b4c89913b428ce2ccfe45add2afb)
(br 148
(k 6 7 0x46a8c5454b51c5c51956b70a99d8a14c53a2a4816088127c40a549994648cfea1a8c1c2dd264ed66458a127d76ef)
(k 7 11 0x43cfd28c5d841902a355c9c598ff5189555adc55840aad822ad6efb081a29feef1164f9463bcc11462045d946a12dd453a1272dd2a28c7f50da44a9021fd4220e5b28ce3510e240b05564bd1754455c9cef0e244ade8b310bb116fb4e8a32dd56043916695bacdfe117453fc7da7512093a0547130677fbbd4321)))
(br 152
(k 7 9 0x93a8c5d95651b041f53a5984ea55461469555adc5d88d60897a54255169d14d55d2aab5bbec9493a1cc485169d5b89090594a2c4faed820bb4ec85e6ef0955988528443a74949e29f5d89927c3fa84399272dc92955588d204852aa9aa2478aa22acf196a554707)
(k 6 10 0x24248556b7115484f15bbec1765594729409e3071165d9461270522afb12145bbd827984293b1ad4627c7f5d8851fd5608d3589540a8c4f8febb0feabaaca60ea1))))
(br 127
(k 7 10 0x176254a151aa41a492cad462a556b7125449425d8891f556c13f422d0a8287ea2c5baae4a3f4f35d8ab0459a60aa10a1909761f5572560bbc5482550ebb7985594145aa56e1548d12b79a12b7045c852aa951844aacbb034adc34d0d4e4146577a2c2a4b716eab2ee4a7d03bd4251995165da35830d)
(br 132
(k 7 11 0x3bd6e9d09d2153583aec2adde9ab042ad6e97855adcf311655b05de2748503faecfa3055621d3b5583a844684f946c1328a2aec59bc4518a320eb3549cd0b011322ec54976f311a4eadc21e6ac12c9422ec46a8c93845a1dde2eca346b04ca274a91debb1525dbccb71de2ec8b2828e8b79796c41c672dca1559166d9ab04fb0d)
(br 137
(k 7 11 0x254a14050d13ac1071a19314065e4050d609fa2628d254a92760ebb0ab5b90d1cc042d04e7258396eab5492f156548b293f514ec1c4e952fd5d80e67dadd3a408b786a4c29f254c53a234a986aec87a624c63a4c50d21f253f6827caad827d)
(k 6 9 0x126fb5ba74868f1929017e9010f14ac356e08577ca43f602f109d9556f0d59aa42853a8089d22e1ac11e23c65e7e87e983574be02242788f19acbc78d0c54b061a27c952a50d0c14c4fa4aa760ebb)))))
(br 89
(br 128
(br 102
(br 131
(k 7 10 0x2343c53e468ab50a14aa871988852248d948892348596ad42ee5e1028d2f4a9a5812636409e28d252a99dc94638b72867b948ef156a933863c7495c96a24941ee872929691cc4494e33b8d87347494a365d8b7258549ece7631525b90b130f179cee5a95)
(k 7 12 0x252a0d5d2316e5392b3b2770f0f32de82a1c7c54877953294394e23695638c71cd6f2f1424a4c754831cea92aa56e27e45aa4399254ede24ed028d7e9dc6381352543a04f111a54c6c21d52c7518a188da534b48d5287152c7798a2a4aa923622d5621d2d5443fd8d8e955bcac2528d9e263a8cf3a19de28c58d3b7898e955b8c708d8b8aac6e5e63a8c2a8ea4a56aa727dfa89))
(br 87
(k 7 11 0x2348fbf451d1a1350b2107d4750951443a35332f28c31c3dd165e0b586cbd1a514c705746c85e60f1204f68d18e5aa269da8a997e9dc518a316a484a378a651a31d1b21e97a3678cec20d0f51d15137ea245096a14287428b55185ac6c9a946f14683c6968713242c4d5223678cedfb07)
(br 132
(k 7 10 0x21c732ec43ad443b1c1f487548875a8a91de8742c6c0ea3c50aa925677ad50ef310e63adc21b3f46ca8a46a5cbe56a318e2a489ad4234a9a58429c676a33983c66a42aa442aec9a95726b4b38ad50f07)
(k 7 9 0x519074caecc72a42dde218eb741d529507741d524ac26a8de21dc54cad8e851326389fd0cef8d92d46e0e2768da25fab50fd5d8b73f4879465ba372b0678d8fa2522565b1b2ace707549454b4fd25b070a344a0e7ec6d6b13))))
(br 134
(br 87
(k 6 10 0x2d4892847b817687213dde61eef1089c6e4278d7c1763dc3e423dde3434c884a849dbc43dcc78dd7c454b53c4f629d070c2909e2c79dd0d468d0f63ce823dd05789052425d41d42a9)
(k 7 11 0x7ba556e2ed46f1045a56b741d2aa90f738845a367b9c5464cad4455761474112b21548a31331b5ac4c1ee8d2dd46117431465050528295252f7a19def35a81ef3995a8c3de5622cf73bbcc45882ce52195add52ff071509321de99638b70b99c4a19aa3546107439c44cbbd6a0de91a7687097c8d0e7ba2c41d0e75083a1ceaa110e7b8878396e48cf14c9f55309))
(br 119
(br 102
(k 7 12 0x4a5497980ca7baaca60ea10f73298e31c4898e895b863a55e60a1256ab292aaa588591c6e0f3111b2bf211768da9ec74a8799213f4918da1ca70f34ab1c4852ab7328fd1fa87122a724225522b711b4a52ac7448a5a469131ca893b8dca60f25)
(k 6 9 0x2c32511d4a8ab46c2463694c4e4b071ee838f72268dc1d227faec2369941e62b505452a911214c952488a0a4285242914abfe4a1f6255fe852d43ccb7264ca3cc20d2ab74489583a4662c7))
(br 131
(br 146
(k 7 10 0x2ed2a910914a839a548da1ea2a90715d9522971b48bf43f576244488911f6a3290fd3e86948c6d53130a1a88f146952244f17eabc18e8d1fea212b5113b8da456e2a457d2411b1bafcec4bd224f8732663157d234a9232a4919fd43519489dcd458e923f6963f4bb45d35a7896a8e768d1463fa6a5b93bafa55e2cd)
(br 152
(k 7 13 0x334488cd44942830c7488969ee492159a952125a885668a3334a189aa44a32d69713256363dca3334956384c9f49578a345d98e788c784844e36bb31cf14894b3c489c6cf74256a2acf14247c95548e76a5c6c8a91b78d0c2ad423c4c74ad459a7104aa458e11b328fa9125a2767b8d887488f73f8871ec6f42a559ab7)
(k 6 10 0x2d4a912954c4c428e24b5e2cd038c6cab488952ad521569107d0ae918d8911f652a98995e11aaf17632a3655a448d9134091355aa6122aca8857468955486515295aaca59aa1)))
(k 7 12 0x11d44c46b342bd424a8f12be6b311e25a92212f46d0ebb1228db1c8dc4c98818f1f9acc636245213c64aaf4688ea272554a648984e52548a558e11b4889144863d3421d4d4890b1b4acc4489523c52b4a89131c4abc5132566adc46d0e898813c4416c29124278833a1c5d48a255e2a4788f1389dc469226508dc84f153a259afd)))))
(br 83
(br 128
(br 102
(br 85
(k 4 4 0xfd182a112738845ad56e95)
(k 7 12 0x3c4c744bf4b70a1a3f1b3ed122347d17a63a24f6388a92d4735b81c5532560a4c1f64a15594bbcca08990bec3c48d996ca5b0e21cc39d0d0646df6b55b91f252789dc8f8b2579295a9949491f50c90bee361d43dad5e2897ea2c3c4e221c8b54824f1b8f91ba19b452e8649e3e8b31d122aa459255e9954249c9396ef11520aa7b93b1c31cf6a5849e9e1060e7b3792791c6d2aa3))
(br 87
(k 7 10 0xa905496b4b29a793dbcc2a526990893d943284c61167d2427898e7554b0425d238d887cbca1a3f211028dc4cf609f954f697a2447497d1440a371344a4df63ec97a3ac145bf4409422f444ad64e2d49923e5aa25fa1b43f4892aa04508a29b4cb1b0a1d84fd32a2d1aa3)
(k 7 9 0x12aa930451849174715b87da24717e982b50a3548b73f4194bac34f68da8d6a2aa651d444ad4434ab9a9f5831318e18e459f449916519d55218e7d0439167d9a994548f131e6a7560860bbc60d3c153131ad27071de2968da8c8b38a1d6b09)))
(br 119
(br 102
(k 6 12 0x12160a74c70475f64ccc5258d9311f725399253f58e9300e63892a47ccb414887da26432505b4e84aa465216cfb8dcc56e4d50506390a5248637311fe116524853a5248d9ff2132c95828b)
(k 7 11 0x245167d28484a8a82a4283c3445a544861a10d3dbcdfe254991572548b1c045a552223a8b4391b39ade6242507071398511c50eb786ad4414b5458208d7250ab22e0b0d424e60b5869428b4388b20c9a882aaeaaa1113505563ec45a42a14ec952226286a4aff12f98a1b091251b4fd044c6d072d92548d4c4892f4155c4cfac1))
(k 7 12 0xc116eb51f4a14942768b5ba544a88695495548fd09598a1ab75aa1c2dd6a1fa891fa122b72a4fd929f5831313241d5241478cbc609223045d1ecaa44d452f52645a25faaf1213c56e3054206396a236a8a5522ab38c1cc1065112f149833a5556174b522516b7988712a44891a54a6448952c11821cde23c4e246cc728263c84f144bf4245e24e89d245561748945ade4acd)))
(br 80
(br 119
(br 102
(k 6 9 0x1e69324219e4a1828dc9c8dbde5620a4951b4fb04aaa0a92bccca4ed132429d242f33b9552275f46c7f1274ccae24b334ea0e0ebb)
(br 96
(k 6 11 0x20abb20a90aac12b3dca425cef0d09a8cb29aa94f27e4a915d8a08f71dcf65b06d3d93e9155c4c4ad0d4b9164ccaaa457641cabbdc8295741eaa9155c2425c25e4b214157650556ff)
(k 7 12 0x9183aac55adc4984251d43a4d6e122b7109495230755aa41ec835b9051512a56e428ab25255aa4a8a760f1310d44d2b5b9138d9e613b552160f093e8424ba0de5d214779891b12e3d9065d0851963a89bdec2b720af325a1072942471aac1c544196a2989756e2744ed572d838af9feb790c9522bb)))
(k 7 11 0x226b7226a909d5b8f741c4a9ee89add22bb1564356e9292507789a3482a4ab748b048b9ee455324560e1173dd171b14346e2e7bb0415198a748141c1d1a11624a8555b050754889a0a770fe25f0d10a5d3baec428da22a829b61a835babc2758246c835792530424ce253d1b1b1063fc1d76105494ee54b04244e2455253fc1d56cd))
(br 102
(k 6 9 0x10780aa4132938da02b50969f7311f7214e90120f5f4faec126c7a08831ec8d9fe8b106bb18efb9091b12b41b1ca591d7da766231e02b7)
(br 90
(k 6 10 0x3fc5bd047f9133fd6f2106390f2b3de3a10d499168da1d322ae0e0a5bfd168711615c37c75562871d31cff41a456f3120e24e3701)
(k 7 13 0x24662b71fe0f63badc0ca4e4df1d5b89c94354d3b5b90b1d8383dc852d92a4556c7262a882dc8598cb431e629d08398c85fe2acf3095c755641adc4b5570703d91d6e59c41d5611c834ed66722de4227c5b9674ee0eab96c9522bb10d7f91d3fea231d0da0831cf6bb16e1cc6b83aad2244c8fbfca7c364231e02a9))))))))))
(br 96
(br 101
(br 119
(br 122
(br 85
(k 6 11 0x1e62a3de432b25a484448b3392a70982827c9123cf244891294b32112228cbe3dd3d3ac2683271124892e2b93e147071dd8723)
(k 7 10 0xb3949506430d0970f634aed3a4e484a7489518434f3210a9a0e4f095290948412e28d07279cc355b05086a1c97a5d4a26456a054649c97a4655c6593c353e1a499105998da1a5473925f0924649d234f8a597c853abf091aa7390f7a1c8454d2341cc53a4c498c85fe1075348c418793dcb31509997a8261c851e132872669187197a5c2045fa665e28c97348a325e82831464bab61ab5))
(br 127
(k 7 12 0x438ce21d5aa30a098646a466751921246234752b682a343a844790e1394250ead51ad4909213baac24aa324aab448958ab44c9c478449a54667146875087728c34a128756c1415a6743833a8c33a2c56a1e4ebf)
(br 97
(k 7 12 0x19c43ab42926726b07989294364ea3092a62895190d528a313a86a1d5b0513efb13a28e0286886a1d5ab513e0f282a7c3388d244dea32462f6b284a1cca2252942433a2c988a5cc6b2164ada493f29a82a6b558487995b0548e52874e88b21c91a63294261a4bd052035942451898c94ce80a2433a4f2b47a84485573b923246a383847a8c4f95b059392549deeab)
(br 132
(k 7 12 0x89146296530120290953518aaca50ea1146909550ad52c842252b838a12b64ea30fa3a92b50bde82ab12e2f907202973991b4392f24f539682853d4352e6b3dc56a8c508a12b6362b61a87a0ad44b6622571149eaa0a1a0c9d561f4296833106956d544055543a865249c9490e041a5ec6a505a90af35095a879787321e674186afc4f94655a7a55494aaa8750843d553d2a694c7d5b05)
(k 7 11 0x12e4f90643afc51899908ab4ad072fcb301236436923ecbf416527112e1e4f77d8a35589d2ac22903294357e7d08f2ae5610f0d2ad7e46c91c34ab83a844192e25d6a4f47ba434155890c0455a0f3115a5a9573d9192d131868ad94c144a65a15b2982a5c13f0d2b447c050a79c8c48a568095a41456d04b2ab21a2ad0d20329428ab24298a930d2cafd4b27)))))
(br 126
(br 128
(k 7 12 0xa72465fa8c61ad47d9132c8595fa945293115e891132d4b86530cad23a61a9c4891246abc22cf2a57d8c32bc989868b2b2895ac6c5287d2969248535ac85651aaf44aac46851abd12f125a578ad2468fa35861f48d2f64a2bc52ce221d1248c74488f2c35a94b11f45e974923a93c8434af54b29)
(br 86
(k 7 11 0xfb52c8423491a1c978d8c3559ff3123e7da4a88935283252267f97e40ad47fc16628907d0fa7989840c4c40cc56a21cab3fd7f491239e97e2629ac8cb51029e857a0663058f87fc8c7fafc7fc164a51d072431d7dca420e7d8991f14b4392f135a843bfd7ef9)
(k 7 12 0x2fd3a691f65fc542c8ab1168d3ccd49195644c797d97ea510e2fcf13487faec5fc76522bca3156917cc9413f291024fbc63e27e261e25fa9ca489740a8c205f678abc3fcafa4aac20e1f626ab3c489afceb350f37f8409d55f051064d443914692f52244c872fc8b8ead6621222ac8d57a7c5e91aac97e829e3550a0a8d563fd295f836a8cbf78c764a89)))
(br 70
(br 147
(br 54
(k 5 9 0x1465595e17f1f2bcab92a2449642a12730d17e294652464615650b0de301)
(k 7 11 0x7d2465a8a378c0452841cd5465ac342b8575789d3c4574189ac1e46a10a3285febf14a928559465fce452a0c52aee1a105484ceab20aa3041cc60a91abc1cd564d546bf56815547251565f8a999d471f3cd128117e61886c14bf5284a54abf27294c14f11294e60a2957f0d998bf3c4434ad94c147890d91819e6289578ad4050d0d633cc587355191f49486c8c2246992a1b0590855a85229f))
(br 127
(k 7 10 0x12b2fcaa9b436c4c2fe6a21c33a042fd0e7794a421469099e3ead15a458ad40cc452957559223dc6721d462aca34485b28c911769597e8b12b908917c9b54220a671ee9121c40a8c52539afc855b250569e55625656ca4afce60a1465dd84ad1dc338ee56d5e464d4a0931abc8ca0cac2d4a394d0c95ce57f0d)
(br 137
(k 7 12 0x416a30d1564896b352924166a2a2416d34786a7c414b544925a4a0410b414d5ee15ab5a38ad4962f211f696836afc5265f2daa847a1a871dd6a12db092d83aad0d9ac045295a2b42b46661d7d2e5790d15e2fc0455ab50a404bb2b45aa466a14a3ea8cbb244122ab20a5fa8ccead408a8a5c4bc7c7d8af82d1c2865a5fc1c26aa148c5d3f291075089595b35454fa12e55ab56a4a47d5f84ba4456abdf6f9)
(br 97
(k 7 11 0x3594725409f490a52a10fb90891c94fb40ab448d1d36a430128e23aa3838f32b5ef0d20a4e64a49642244b510e6d16a52c86020ad5a8f792838a7c569dc732916a2026d92a263a083a7e5290a8490c949294a1dd6b01acd7c285010f13894b3dd0524cc65215678c0498ab4f24052113e80d6428cab809e31d09f2acb62046351a425acc51335)
(br 142
(k 7 11 0x27ca31cc9d0da4faac47d0127490c6c5197e9cc34d20b586cf52128cf7067242733bafe52a51421429f49448d47014787cc04b5203238d855cc679afc18d5ab59484fa24a11f2449432516b017885ace457cb55fca49986a1c2b4a1225461dc6d7b87bbed0d908918fa41d25449431b43444bc50eaf)
(k 6 8 0x34c8445cf72470756a04839ee51e0b0d1058b8a123655ab6423dd0528e7bd061b4315a448b52863e912f7b1891c6c9a96af120e3bc350e0d2a10f234902ad1239aa2642af))))))
(br 147
(br 49
(br 95
(k 6 9 0x13a509560d2f54f9252854b2114ab51ea3e8ad2425aa74a143890a1d3f3523a14e569a5020da5aa745aa850e1fe86a1c80a3ca15284c50d4ea1c86a953f09)
(br 85
(k 7 9 0xa115a418fa9d1213de7294a44488e62629f51a241eb212c8f244a144e90a4890123d312489d0e651a2489a7a27af5a0a44be4c4a09ee55e0af5404389417acf4ea24411241d560e5053541656809b54309)
(k 7 12 0x3d48913e51ab41095dbd53a1ea9d5695e242f54354a830ff84895a0e9e91c8348880cd54624a86d7c90a0e0a14a4fca451a3c26aa3948a34ec1c28e6a8290a52c3646a114208ea7284da12b405868ea8491a248090150c2546f1146579014391e284af122a70ad43a8c809ea51a3c8e08f52848a9d5e21a47cbd0f0104ea1b095391ef591886abd06b5)))
(br 56
(br 120
(k 6 7 0x2f45588b2f543330bf53901559426d1058f8871f486a02c39a82066286a7612a310950909989390a2349030986845b0c5ea1e02b5)
(br 130
(k 6 9 0x294db09212ad11394851a7c811b6133d1fe156672fe1242627310a54f8a32f452a7d5a30c4b906a59cc341a57ea19fe144591a61a1074108f41d4c408a34faae12f5)
(br 145
(k 6 8 0xb59eca4285462ad7f091125fa362f4485429f948911229f55c04528b534a522ac9090e51a84b584c3499946164f35a8f3908ab17eff9c84fafc40916b52ae12f5)
(k 7 9 0xad8fca489c2484cc4a9a725be12f5098a0652244a59092114256a8c7b89f51c1c4893e13c4fa8d5b1384890ce4899ee19c7d51c25eaab2622ae02294b5948ab0b5409a455a7e1214b1f0d252c8483c744f6527f84fa85570914a294b584cc49c89f13eab84bd682bf))))
(br 120
(k 5 6 0xab27c4fccc48cbf5387d225566d0da9889986843a6602b5)
(k 7 11 0xab212a31fea9ad48488f809b484aa614a79869569f26a5e9299e8bf2d6624f4ad2ac56ad44c53284afe1a53d3d0b54c9021d53f310eb3917e4c56a55c25ea28d2115a484cabd21abf0753588f36ad6032308127e520835284fa957f392c89f13f310a327e862d4d217e9f2acb3391564088f4c5554ec25ea1064bceaa31eab50835194e3d5566d03aabe622fcab928ab7aa7d1305))))
(br 154
(br 49
(br 80
(k 7 10 0x14f3fd130ab849b4a3236559f245d07849fe25a8f27c51cf70cf07a0aae26912522453e23cbf7c9410b595be5fe2367f9e2f98e8f125f0d09f2465e7bc4c4ec1e12870b5439222530d15713a3901425298b8f94f54f7b82ad224521e0eaf2564b5254367e23678d2c5b97905406ae43513a387cd3d0d44dee1d48dbc421d4faca2697cb60ec3)
(br 90
(k 5 7 0x1d453cc48b8892454e3e50ead15e618a37889155843c251330d1f0105fa1c848ca2ca9d170d)
(br 85
(k 7 9 0x7c9862634741caf4fa140b256a05862fc36bdca33ea7424b438ea6209e5197dea17e408ea5b28cfa4843ea625b12d83a8d868923a41d174f884a727cbd65a1ea89a9c1ac7c9f5315193189c1c2264a7abde8291)
(k 7 9 0x13b0d22423d124f8895193af515745d3e26284a1c8951ab430d3e0b69d0de3c87d1d4b6895395e2747d2627f87d406128ea2546f1157868484b2874e8369f47a90d2c9129d5384388790a742750e9f568ad224409f546bf))))
(br 122
(k 5 9 0x47c752348490c4e82ab15627d5a485094eafc27e424367223e1305)
(br 97
(k 6 9 0x25284a8428eaa3c9422628520451909899d682ab22644e6286c144254228e62284a38090986bc441d574fe1220f310f721e130db7875226a1ac8a31468723ca3a0e8b25e02b5)
(k 7 10 0x2d4ab16a8da1a3e5e28705fab6aa3c445ad66213e9121d4213f2920eab0b528d0ef18092f3dca31cc8786c243e87548825cf69112ea5a1d6a1f4875f9294260b1317e9090e48a261f313568911025ea8c48a3a56ad66228436aac82956a32d61aff))))
(br 122
(k 6 9 0x518a390ce42929ca3d4a243174fbec5688f3fd4a48490d2490ce53abf13a518a314a8fa48a39cad43b83ca0a67a3931485493e62eab)
(k 7 11 0x14117e5089120cf229c772fd6afb13986c14295f6252a55f9e24843ba940a745ca4f18093986a1d6b1d0a3948a1294339229f122a77d852bec48929a5a9ca35a894a94949f2915585aa2a82cc4f922e7bca57f1325616a2f48151ca539568ab2d4bf9889cc149cad61aff)))))))
(br 95
(br 122
(br 119
(k 7 13 0x9d354356433b0816a8ff242d51393e8d681a5a8c1fe20b2f504a0cee1a699ca024e450c05aa55491c345064291b553e8b121a0932133a0a153e03cd054a10b2134a5c8b7f8459a49f4eaec48c84ad32736927ab9230999ca13275189cd0493a8691a7c49e029cb5642ab)
(br 91
(k 7 10 0xfa3548fbfcda9320c1cd262b63cd1daea4c52a0cdb3b1f2274f98784e9ab3b9cbec16ca1a029cc842650b0f3b84c8997cc744790a1f5333920cdaab10914e69428484e22d4b3493e50f0a73e8f916a693888296a712cce53a23c8310134995328b)
(br 147
(br 85
(k 7 11 0x2848507d428486834355cb34910a17d492832143cb3390851f5ab090fa0b27d4e942f9282263413c83cc7439a7e721764527ca4aaaa0b56124849c9b49ca8c2f8fb0f7c9c4988599c8d5106429029f8489f4c8830fa19d069d12641c3df255)
(k 7 11 0x1c502a30e6869aa0a136d0dfe29499204264816ad6d466b2729290653a022121f459285f29d3fc50b56b61ff391ab0927287be4e28b0f94e8a129420c719c8557ca74da2150d15510a4591f4138a74428f23e4e2d54f939142f9106296930d14ad510f348699c93928307848a17ca74c6bb))
(br 154
(k 7 11 0x7f9aa55843e42d54fa92790bb568bb23d5615aff3cce44f907558ab6ac244e4bba091f878ff14687aad5a1f48750be45595a2429d2b4a18bea49ee83aae724345193ead08b7f88b6aa842869f42880a275950aacf22ecab434558bb17c83a2d3ad58492f23a50e1f5723a13a87878ab89c1df263)
(k 6 9 0x591aa2949f274d534c842d62e7b8b523a3fe2b4198d2482a3aa0890a74d249521a98a32ac5aa2dff391762ee8220c9f0e693102a3568439471511643c8542f9)))))
(br 102
(br 128
(k 7 11 0xaba34a32a44688d5188d508fb1654a22d53530ef5091a14251a34a9928a7176a14286524c46a8c27ccabb52ca4499164f85b994755185ba9d0a28c8b5083f53f4906b939b54af1049cda8f5290f4848785990add0a2948b54865039cf53138c1c369532546aac0e223e6590a355647ca6a254608f28cd23cd2411e7734c84929fa1ae4e779b4438ef419654a1172112145c9c5264251bbd42d5)
(br 80
(k 7 10 0xab10abb08555c4c13aab9390e256930fa27d0aab89cd4989311564596469a4935849c427d565d931458bb7d8a309099d3eab0eebb89a34459150d72541556a91214e9fe6a86741d27242d54f87fa34d520ef35183fcce37a3442a7c41d274f93a7fa2d76ef)
(k 7 10 0x3bd769d116a716e9a91a7eaac4689a9df0940932a3040aad1a2eca725687976a3348ef28c5588151c3c83102bb4c8a343d521762ede34920a87aa4e3250a7498f12742e9263bcd21faf13aa9c3aaa47e8d577a7d1641d5322677ca4408eaf13541d45baa8a59e25b9a92b27e2611aa0cd50577cc440a1e44e3a2274b4f889ca4f195c954689)))
(br 82
(br 85
(br 84
(k 6 9 0x2dc74bb11a6b11a810775dbbc4291d479c48e88d204ce474572357611d3ba149592144e3a8f2cc340b238c751e4851b01)
(k 7 13 0x2423c95784a340597fc3501909010ff33c361e2e68fc750f1332b08598c04b6b72628993144e02fd22644eaa24284a3a712dc8da484696e475fb292664a4246311d2c906b721250a361a126479c48b9254e64e83a345264efd809b4263294e5492628690713b83c9e930946a04355061ab21428d54c898aaa5d95a2dd0780ca50946884a3546ef))
(br 93
(br 134
(k 7 11 0x6d0ca9f0a4c3d0a8498c80a929c87fc948344c4390689d0c428df2794a128d0404d6872c9413c424d24a09e32525f1328cfaa9065409332850a1e42665e9dc843b8c7334b8811e47d5189dca5090cb0527690d0506ef)
(k 7 10 0x3f41251a811fa16429896814b834a0546ef0ff4a5de54842d25392867e89f77ca478aa4e3250909dc28d1a81948ef7fab413178a4c973889f3fd1a11a42a7cff77a84aaadaab94224f2310e9f329e24ecfd49cfb165ab01))
(br 81
(k 6 9 0x13914b94c4c3588d409de4ec78d2c78cad520e2469de81989f44ec38c9c46c4d0277ab44696e12cf3548632128d2dca944e570d11a1c447c8493c353e20e939ac93a3cda0bd9be7638a3d5301)
(k 7 11 0x3f4ef94ab47e93b329e22571d4edab0116e0ee36a3490bbe770d056bece61b50105580cec404da388249430931cae4e0f3211b412139ca490b56024243b8f321869ac2b5013992efb469252b43c4d5a5c04879258e95a4c4a780bedfa93))))
(br 127
(br 134
(k 7 12 0x15a8d167a0a1eb70ad29cc64682d9b56f2b16e4688d409153cd0f2b55224e3593a8d2dc56aa44e4c6495527d95a8c414d2469aa8e94387833a3482aa44687d5496f250695ba9e568b15a16e453e833c3c398be778eead4685395443e86ab8e6851524cc963aab11a28d494964e11b4154899a5d2712f417788d2b48e91a496820fb25abaa50ebb)
(k 7 11 0x494a712595adca18975ba84ad0a5a847d878a9568a9142b71515b8a92d9f656a30f9568ad11a8ecc43f55a92be4faab125469fa21c8f54aec5aa0a3e8692247d28cab928b72ac35a6248509508faa39583ecade621282a4aa124e1578acc440c952e7d5d87d1273e92ebb14646aad5aef))
(br 132
(br 62
(k 7 11 0x29c8eaac2acd6a12aa5b8a31e7579acc4938819a952ad15a152259ab2b1155550246ab5460d551cac7c91aad559270a340a3455946a95dc4c518ab5090729d164bd1d354559766a9564e2ec8b2aca346889aac83a4ebb1418aa8d5220c51cac44c83afaaeab22c355464acb629d1320d5620d17555bc345d93105dcce2a11aa3284cb5594820eaa8b11a28e82bb8684a5468d16e83aae4ad2751d0556ef)
(br 67
(k 7 10 0x41d0d2dc94a1aef202868ad2860e13b40ab64e20283a273b13a5092f2b5ba4c4e8b57889d77841e832b14232d245555795a9cef868869e285038c9cb7788524ef979961ab5356028b10a2ab274e91a548a980901133a0aab0708d54c355abb)
(k 7 11 0x8d29ca923aab4c5133bc9d84c5552a67729839de49c8d26a46881236ab073bd56ad12922cab46836a2c5baad0a27cb72521ad168d5a8b721427cab38a428d6ac0428d1a5b952778a916e77ad5162244f99440ab49fa4e3bd162a6765056e853546a9575690732a35570d)))
(br 137
(k 7 12 0x5bcac5095a7e96c356022a61a15554a748f1530d56aec274fb0b6a7284a4863948fd7cab5262dca0a2aa91511031594a1a1f3272dd3a6acac3e4c67e82a281949ab2b77895a05525b5188e95b3315afd1ee2b47c9fa93838ad4796c469693f6621faf95699c408d536887d051d5486320431ab5f2a355855bbc234ee1c49923503311024689d25cab28ddf291464ad155051e4a50d43aa5767d)
(k 6 8 0x6ac050d0e614f253692b808b74ae1a930fa508b51fa5abc450b560216e853545494e7d2861a8b1522a4fa09992a92a9868a98089d08554c355abb)))))))
(br 86
(br 125
(br 84
(k 6 9 0x6b44d1d0855048d8ec8526af07bc84c7468773dc92adb0720e485ef1d4993d44cf741c839ef1d06b46b1d3e414449e54ec3)
(br 119
(k 6 8 0x12124255ca42964212f3312e5d8ab2ee42a517655a46531309db1e42485120ee1e54e47cee7214b2114e3b92133c4e52c3)
(br 126
(k 5 9 0x61c842f290c6cc757a244bc790835ec151d07939ced4a4952f18f054855e4f47917b054858729)
(k 7 12 0x2ac8ea760f31d15663cee72a50933b93e2d54e14e917cc4c499563dd3e6389f2acc77cbd45455d89a1a2bcc31ef13408c729480abcc30f7a1c4e421253998e1ccc798a9e2ac8131e76a50e624283408a1c858eaf0817ba426382e9cc812ac33a7cc7388579de02c39c8732acc70819098eaf22e2bcee4bc4df28d))))
(br 119
(br 130
(br 132
(k 7 11 0x23ea313ac32aa1d497a1c6911e505424199c5550ea9518ff2741bcce8f0b51bd1ec761cac3788f5092e0be8fa8c8f13550529aaa84979989d2048f31d067b09d3fd2e41939122f747aec246aa4f52b478aac9cabcac76ab)
(k 7 11 0x1464b9067b2ec48506ab252a51561067b52ca52963d97655a4653132429c897122a33d84e4d28f12234a5d7610556ff04accf21448695492b21b334fd4b49c55a97139495523d0d24672c31e6a187b02f8e741a1aad120832ad1f250bb2ae4f0d0f65d8398bf2755d0e72f5))
(br 145
(k 6 7 0x1273d48392b7a92b7fa8c4a6aa4a53b529fe4849f7aaac638c7258c73d4299298394f3b2d92107783bdc47a8d56c3)
(k 7 10 0x9107ba4831d227b41848912f5a1c846188d3e935455224a50d21b21528a1c85ea791863fc8392f133e889c1d2221b295294305f1e687397a87b1d4142638398e7d84a8c1ea8f0b68761884bfd1b518c313d484f2910891e642f514709558ab0a39cbfc286ab90bd490843d253928a02c3186558a32ac7680c2696b5)))
(br 131
(br 85
(br 137
(k 5 9 0xf911e5386311a7e96cf51b85f18c9f938a3063519cc11ea33f5867aa7ccf4104fcd65227df30f)
(k 7 13 0x9a9f2f511d2354a14e0ab353f4ee71618fd186848c37e96c30d024f8a515149e82c3639c4d73d23a84892d05ea0fd928c3389066714a7a9868f40830d0938a34849ea831124682951d4c5094696c31a097d8e20c8d11e23602c30f2a0bd53ea311d27c35b0c296760713bcc5860c31cce355526128d49e46f7))
(br 135
(k 7 11 0x898c77aa8c26b29434c751b0c21d13498f518e5088d2a61b3b44d4618e86a8c86a1ca76196c7a9f214614aa393893898aaced86819485295e7aa4c4f952c31ea4a64e1c4a99da8e1a27ac3112488c346a8d8e6b07721c3ba343e935aaa0ca19491d49c46ce61abb)
(br 90
(k 7 10 0xf2c711e358fd1c4af8ed0e89b0c16e7a3f50e236fd23626932127c84796e264ac89c6d3ea32025390635840a8ce231c771868f129809ad1a24d0113b9eca5fb23131469fa3f53a44cfd102a38d98f4b)
(k 7 12 0x1269121c94b0c28d0e20d5e63101359072711ea908d8b6f714a7e9226b4987e9ef1b10e5b252869227e9ad861025486196c40a45ef292130d5d8619ac4c4af2466a929294e54a149baa953584a046190ea9518a320d8e8d))))
(br 122
(br 147
(br 85
(k 6 9 0x44c51d0443e92849ec4ad1f50e8247c41d0546212a720e0ac7106538a0c844268313113052fa7c8f8a0cac20e831f1060632398e83a0d0e421464f8aa4954331d0626f9)
(k 7 11 0x82884a73050d27cc3d462129cc345064282b1d072b041c1449ad502273052d50f13e246bd349052d502a3869050f24b942a37f83e4f2a32d505639ac29d46899fe6386f25c8698e83828f920429e730d3fc47d0653b1e1e7b11ebb))
(k 7 10 0x41451ad45aa727c98e830ee898a5a82c70f2829de7223ea32832110f3bc4df2ab2263dd1f156a7918a1a3e3cce48fa26f987943227098290521e42491a2f5b82956a715629e1e82cac8791755c4cc735))
(k 7 10 0x22653a7c619dc28cafa191d30dfb1b12261aac61b1c2a4d65186b5a95608f31d531d26b09077469522d58ec3958438a9519865b077469fa30d526b146ab8fc8c435435381530d31cd631c52c85571f0a58698e48556a79381f66a5a94b0d2527caae270f)))))
(br 83
(br 122
(br 119
(br 85
(k 6 8 0x2569dc2427e5a991868fa1a2731f12315a59e496a4613f574e6832113b4265a426831312bab91247d2724e95d5e125667305)
(k 7 10 0x90a2c7fa8c274d248890bcca5a8dfe1ed8f2d1211619789098de7094e84ade7217f866da441932a3404449332191a8452cd60d6f340546484484d36112179bfc1a5064fc3516b52423cc86a0c52cc7435e7213c879da4296f37fa1b21448618c322dff23436722727991f44e5e9d113a5d4c1ecc395b1e1305))
(br 91
(k 7 10 0xa322c1b4f63e50f262ff43546a11063d91684c141b48920d4620cb628489404833d9274c4ff23c879070d45ad44593a22c89a0e1afb141959f61f2670917c93e2609f41227098289d14d55d22f90da7ca659aab)
(br 147
(br 85
(k 6 10 0x95d5d0720a80a42890fa4850544ce425650d06428999af9226416724aeae3360f09112485059c88999b4112babc16121cc899f4913350f7c9c4415124c8aba24999090544c95d5d07849214167255)
(k 7 13 0x9718e8321e1a60a25cc6a31020971f30f95a8dfe21290a0c9f27305034932939cc3e1a12d41ad4242979e480a42a49a4f94993951c3c0d2939c88384c158e6b0c73fd2d5a8f322463c246388386ce60a0aaa32041b656ff01f5475b1472b9cc3495939adb1e1e7b1f28789cc8c9cc16b643e56798ada0c9784856e132315384c148683cbfc9d9c89d7cc3ce28b))
(k 7 12 0x13905150c2423f213c95506b1ed8e799c95547ca17cc3c4ad0f3ccf248c8f4367222c89d4cc784c1463a0a668cd12b84c151e3e495d5c66c1d393c9211f30f89aac5e93a2765a52c2750d3dc4c55e1b2b8789d262869e411641a74ff9891e86a260a089c853a7fa1a8907b30d3a86c2487be54220b1728e8790dabcaca3c4c91a1ea594b43e26424f966c1d5663))))
(br 128
(br 90
(br 82
(k 6 9 0x559c4508ab3896e77c24558ab95a264e44988b318e3273f453e424267aef35964868c746c63bf52616e652971b16e77c35162dc712865b9df532867e8595bc755679)
(k 7 12 0x22651a244361ea5886a3629678a2ce25ba8416cda898e891c6c285e291a7655cf1a5cd4b73be128705ba4f1b24ec7498b73bc94a37271fa565293889dbed6f1d4588ecf429f2393a3b2102d9c53f1355a443d9161271b1ec4594310f4f8d98e4e236639e47d875458fb3da25faaf))
(br 120
(br 102
(k 5 8 0x2254912b2ae1e2f54614a44d552536c9c4590f42912b7149348651d512fd)
(k 7 10 0x2a44488b28d52750b72da140e27d9a9520fb350319f66a755192b52c2a4eaa343c2452cfb1ad8e2a4bd0fb22e5e757e8319d4bd51abc5e8da41c518da28c6d31cae6a2ad4b1472b15628e572744834a6a7d0d29e89722546474f227b1b52d2b439d552c324e2926917a997e8fd24e6d24f0d13153cc37ed2cf23f495a4c7ea2d0ea5))
(br 125
(k 7 11 0x3f5251de195fa3bc9793efd3c9212dcfd8e8b727afd25e868732ae42ef9da941954a4fd2f8d98e0c73cc7552af0ea29418e7952cf43c86d48995fa284790da2964291225dec316e23c3f512ab16e2adfa65aa8b73f54b13152328ef2a5124b422cd27c996c2116579944593d369e45b9de195fa893e492aa63621e5b9fa793e556cd)
(br 135
(k 6 10 0x5522c0f67d9a94ac319a49d16122fd6199421420c973d9f626112959f5864ad4b0d14b0f32b61b1c908f9035cd4854fa46262432744d4a2561c51383a4483a4e89618f912538c9cfd2dd9aab)
(br 145
(k 7 10 0x49d350c78ea44af08b77a940fa554eaa92da56c31073593d4589114694a1caf252c39a846e3a872bccd1258db0d52116a506551b344a4b64a4d6c377a8423b3d1de3a8cb21488fd1de7ea3b3d1df2152831dde7e82d9e4ea52cf449cef52c858641c94bf59aab)
(k 7 13 0x6519a8908b4289f528b71559dbbccb290b65188b16e77a8cca9285b52c6c4d4ea31d4a31ca5a262f69f1b7e830d8e751868985b519f5520959954709116a577a5c4281333589a7d1d3e477a152226a5b8997ec4cfa0ca3ea44939de896185b9de7e9e5130ef2c8ef32c854a0909654a48add9aab))))))
(br 119
(br 80
(br 97
(k 6 9 0x83a44245212534b35890d2cf61236124a90a244ea532b7d99c90885434ab4f9252ae97d55074896c0db4b489e61bd4b48e56a3)
(k 7 11 0x90bfc868cd7da0c0b5a5a1e120b579a1c917f8912427b127949238da7d9a48493a7c919074fc6c95bfc83c354a8b04ecacfa0ea87848504fa2125b19cd32b282257413e88b1ac5aa0b2b34bcdfe0bd8aa0a8366894914838da6948a8c4854a42449489d54ae83d0489a7d22ab))
(br 134
(k 5 7 0x20c4854a4faac22cab52987230f37f98622cab52c144f9219d89e8fa8389897a7d86fb)
(br 68
(k 7 10 0x24284a261d586ab0756199afb2265045191655cb612b52262568f2ae121d587050fa96844e8335559f63fc8711655a456a0cd7d9392db0c7f99a8b186ab116558b74890e4a59a8382cc407d95cb54601149e9196c4d560ab13d2313335f63ec948c33fe432b4e60b25)
(k 6 8 0x14a4a522ab0914ac9f948c39cc14246264e49f2b2916189166bec3fd462929e8ff95a8e5a30c52a1261cf4494c30f34148c4d5644ccd113226999e8c7334c395cc5f67d))))
(br 126
(k 6 9 0x82a94276929489754b0c54b34788790ee83d24296b24c87741e925922681989f44a5214c51d578832ae2646c8ebc59a89)
(k 7 11 0x9ea436327a329cc90cec0ca839ce629da944a4f99e887c85131312144844c86927cb3411245c3c86893449431d578f112f511f441d1d428fb0d0ea82a24869e244d054ea858611e4ea859aa9125224b545921558ab2768b52883106879f4498f955a46262561a4992a6cb2511620e4278a259ab7)))))
(br 119
(br 85
(br 72
(k 6 9 0x1ef4f1ef2b242f5263072c67aa0a88a0227c92b0c13cea286ab9d5eb4190a2423d013ca56494d54492727693bdc4fc4e0f291552af05939413d4895b9053d42ca6b557b9130f5519557bd060f09)
(k 7 10 0x28c1e54190b549095784a74426826d07a8eebb8983d682bb7b9131bca98a946883a097d467d11321305083a0bdcda0ee9591a4193c46aec2b8ee8b90a941ee77368f529ebb4052b90893c851e257212560db2b3bc145dbdeae16c27e46f7838f741cbb40546c3))
(br 93
(k 7 13 0xa530d090ff42907328aaca4da1869d9987942427e0e32ca5227ac4c5a483ca52211e4e9dc94c1e66cd0c3479294253a1e4994a509329eaa31ea3b8a51fef55b8913d4949fea54bc8443489d86524c61243498b350930c212914ea1b133b90918684a74899872916e4bbfe561ff21425eb052368687ba430da782447d1ad2e479944894a778988aa3d9a2152f23d86fb)
(br 81
(br 149
(k 7 12 0x21ccd44cc348c4d62621d9a4256b1b0ea4389ac4c5ac2493b34f5a0882a46cd468bd15782a24b520e7ac8d868f083d2e622274b908f544482a4731448cd13548ccec3a4891a1d130ce91b0e524b50584a740db4182884ad4196830543882974b59385ad05774b9214250511341087a0ad56eff121aca5230ccda48ff21d274581ecce43b3552d5)
(k 7 12 0x1aa7906548e0f29135504db0920e21b097aa0c12241c16d635491ad9071074e9ff31a5d1c8889d4351b48e623350d2426199b492524c887a7cc4a7a9286c24ca3fcd509d82cc484c35122aa9d4360e2f49d434a08ffa5c8493a1b097abcc3a88f8396a2525ac24aab3491a96c332891b0ccd6a9eb01))
(br 97
(k 7 11 0x6b1ec21355489e6404f394a1a202b56a96c5290aa59f60d67d99c4c48733a0e5b328670cefb868339ac91877226965b0cefb6aa7c2424b089abc152395890c8cd621a6d55df68f1aa3551229729296d54f92b4360a19c770eea941e4629287282a4c1d7f10547a5e83cc46ad2d6a8b)
(k 6 9 0x1fe829ea9710d5b886c246abd52e4ed4f11313335f683079ad50e35495c84415213b9eb0d087328d2b552843ca4acc1c4850552c9c21d6a82c2448d05869aaf505720e65949078d9236ab353e8b)))))
(br 125
(br 91
(k 7 12 0x20c419523baec2ee4a6d1062ecef0f0ee494b57c9211948909d2bad5499767789a442265d9dd56097cc48aa42aecee1a7944cf741a944050f3b82190d42922775d84294a86c842961a829b506af21a5e85590d41a24999085ac4c6a975f2f5)
(br 84
(k 6 10 0x23576405151ee214d72541556af07b5797617d3e11d2fa4c2da7e0e2ac3551242a7c1051d4e90f13b1d6aa4cce16c86957213b90d3c49d3552ec30958ee934e8f7479561269d2ac8ea3e2a829aacd)
(k 7 13 0x2ec949f23dc7789a441e5561e43de7689a9e674992913e6b226795da94559aa2c3150d7217cbd419d21558909a5760ee83aac2294a34aee92cd0496026d092a02af8b9ee4788955c86b22bc3ba0e7bb0c494dacd0ab5794a3dd8721a481267789a447b8f798a760ce9f1767789a94484ee8383baec9127deec31073dec62032f45c9ebde42af948ab123132bdf28d)))
(br 91
(k 7 12 0x10647c84242ff434d5498835186728cf6242af143899b5568905197655c4c83908ab80a648392b256a32ee264052b2ed1e1272b256838690523e8386d89d0557090d52ea1e5a92e41c8351889a748f5d841a8c36c4d56f9)
(k 7 10 0x1011265190745889c85012274155a2454d418387b4154129a41e82ab89c249e855a0d0796883c9455a0c4255713a0be41571390a024ad1341eb241c830a1aae2721405122ad0d2022ad0d41c1c86957138484e90f55c4c28d1355c1df3350bd98a6a2acd515643dab43908bd0ee4191f21348ab44c91c1c3488b2ec9d0a383aae83278495741c1b4d72723a5862a44c354d74390c3df271))))))))
(br 102
(br 128
(br 80
(br 106
(k 7 11 0x2d516b3044a2d660f6b341d5e2fc475235f9e6a27f08dca47f28c9490791a2d6620e8b5f94924659a0f2957a342466b9484a9027930ca3067428fe3caac378d216cb51fcf24493f2d290cf45aa43492ca2d7f2712145892a46673d43fc1d661135d165494856a24a8b0933c8ce3f94641c9545c7445c857eef)
(br 84
(k 7 10 0xc32963dbbc7d9e622c7b83a0461923599e615d471b2467d89da4e8b5fa3c3b92728d7e1664583aac5f8f630d464789199d0730caf28e3628d0755a54799460f707094976aaf30da20f552ea8d02117073cd11478599f67b1268f102388ba8b14e438ae17c8783a8e36b5)
(br 119
(k 7 10 0x424f328b07045c94bd1e6b54490948dea48e0e8f092994f5518484577aaccbb7985164e196869daec28d87238388b0bb3390af314e9394d2128183a8d7f29094a130751891c1d665d889141aac256b1b)
(br 147
(k 7 10 0x49916f3212a30a39492347af420e8594abc2349f8390747aec4a60eab20e888a32d4c34788b4942d5234586d4ad8707789091075ce532d16a61bc483c8e3611a4a8e30755a9c428f184845946899283ca043caaca488b2068b298883389dbc612a306947aec28a631a51e515534093b78a2c516be30c8d9d8a499c8b0e279a9aae0ebf)
(k 7 12 0x1f67b47ad43c54659883bc51b5d9a441d7641d6b4925255878acd461672923af1798b54784443dca65a87a048f0f6f115e96aae0e1e255a14a294a7891e6917e79a22790f1798f183c26a27f096c1dea46c839e749424e22aca29077aca47ac250a46c5187b57a242fd1e22d1b83845d66f1a1ca64a8d)))))
(br 95
(br 84
(k 7 12 0x46acc1ad12a30f30a544a8cd645828c711354a2dca33aa2447d6e8ba29cc2d51647cb3798b547c19c8ba2acca09167125aaa909529075a9ad468105bd04aa2562d6765b4082a8715aa044b60e93caca7896c1e764264e6b5189393e6b2045525406f9ea82555b93e40ad5168f0754591a1c449e46a5478b741d2730d2aab)
(br 68
(k 7 10 0x3f4b7034ced6ef10b73bcce45b542d8fd45a7c1e2fb05d949e28b7e8399e28b5ba9c9388f2ce0e0b333bbde62cc339ac2cc677891efb7e92b125534e6b35b83f8fb39cfc2c8fb4a9e43c56649d866716e93c25aaa51023c52a1de93cac6b9f835966ef2564ed66b79692924ef1356122dc5ac9d16a3)
(k 6 8 0x6b10f1f7ed246d1fa9f0d59390f5b84c63e93aadfa951258b855c1c978713487184a8c52946d59390735419d2d93a8c445466aad5f281)))
(br 89
(br 84
(br 90
(k 7 11 0xa5d1443d842e8e24fc91d5c3b8a72dd1ec20f6876383aa9c26a1d471b11e1852a25f4538c44071b6cac94a36894388da24b6cad8ef3156948ab0ba52cb32945831d123bd042093b2bcf636fd2920bb29aa87b22d0946e7a2228ba28398de8f28c2c8591a9ee5b07)
(k 7 10 0xfd2dc5bb1c5048bcec36cfe4a8f25a55d4531cfda0c6c16e839238d9d487a56c227b1b14594c3caaa7b237e82c96c9fbec4b4af44d142be1f291172a30791c6e4a8d12a51d1e11b17282777e93f51c528ea469dc87947968a525475a0cad6e247552342dd220e62c9d4953dcb60eab))
(br 68
(br 90
(k 7 10 0xd50f642857a8c579471b3cd1a4fc78a2d1b38845d24a36ad0c83883a2cfb4798e14e73146878d91d6abbca09172433b5051d7887b0f6af638a4c75aa2bc7dcf51d486361ed3f2c69da2c39c6c3dabe52fd)
(k 7 10 0xd59dadc3d86aca676fd0fd94a3646d096a85b9fb293561e8d11b6a91b2d21fcc752b55de11648c6c22d2ad531d6e1ed1d3548ea464fe37410956aa0c6a8529ce7e8d95e8d7ebec46daa1aa951aaa5083529aa7114a46daa8da183ed3ba4a9457e3ab1883a0c6f1175f9da556e08d27d4192a424a53ba4a941bd022bd1a28a55faf1))
(k 7 11 0x22e8fb543f85946c1cfd20e20f2546887cf419d1baba86294959dc1dfb294243f92d5a91b25a87c1cd546be42dd1b7d895788b70955b93d28b077ebc4294b23cdea8d042c1d1a45c515e3077e8f50f6955baac2c91a134590b2772861667b077ead6521562ae0e7f0ab838858da347d8851eb4355addf291)))
(br 83
(br 84
(k 6 9 0xe61fa9363c3c30d1a141514f2fd3991e2558efb2c27e889398fd638919f6732461edf68f45846cda3aa2450636479c546b5)
(br 72
(k 6 9 0x7c9c4236f120eab939de236f12ac3b86746ccafb21e78957297eb0c7790a388165175915645ca5fab508345a1e0b28b788abbe4f120c5a9128b7d85911daca540e52b29095a68952d62242be556b7)
(k 7 13 0x3f455916b710f3f56e950839fa5bca4c78781c5174311eef12a778713bd17070733d916b70ef2da465b90a3bcb70f6714594b48c212637796d471b0c74a4f64a51617a5b52c91a97298dbf56a0e2b5256458b58dc9c4583aa2d6afd10fa1a3645adde21163dc6c8dbbc498ce3d88dd656a31d1b5ebf43c4ce45addf689)))
(k 5 8 0x2edfa5b8c36a8b7448c754bec46d1246c8e98e24ca38dd0552b5)))))
(br 122
(br 124
(k 7 11 0x235f62d52243ce30708b3ec99419211f655a661e12b4c69aab089d3556fb48adc5a887a047d95691024a0d0f40853a268548a360e44c46c3c43d1a816a86aa5a90c3c418c77d8670734d55a456eb30a1ac33b8790f838a327daa41cb712755a7c408a34bc519574390c3c9093183aed32bf)
(k 7 12 0x22c81839aa24e77a2c46aad3e1df313557620f35276b724294bbde6bf256246c3033a347161aac26a8d0f6ef598ef5a88d55a0c3bd021de8b47848cda8d1fd569f26a07b94cd44e93b47bbe5a4d646bb838959fc8d41d2708d2bcbd2d60e8309d41d7e710bb2d51e414bf4e8bf94bbde6a1))
(br 119
(br 132
(k 7 11 0x1e7154b479a37550b34c56a4c57e8911d1062c30533cac256b0c14cebb518bb13f4b147558d84ec551b0b5b0cb4194f628d8628d764a57e23d6b558385d9075aa3c4593b5992149d7621d7eff1295f8bd2ccbb2fe0b3120a5294646d07598651dc51c1d76474ff2569dca57e08f83ccd1d1ff2b49d1b5ad55e6a1)
(k 6 9 0x79afc8d8fd46df65f8b0a2cfd23b1b5a895bfcfb0ff275e6bf92a2431df63fcc73f51b5a92b3cd7e9502fdff052d5e61dc22d6b2b6a879b0c79afe4aa1))
(br 125
(br 80
(k 7 12 0xb5494499321171d43d7e5a88f11e55d24995d8bb17e585768f17e57a748eaac43d7e59b54fe2ac8d861c55051ef254e94f3dd567b23a8f03b8cf2b43d6619c4a9dc49522174ce8761b55531124a30e0e21ebf29292b0daa22287a3abf11d45ad429f2f8889992a3abb2922d483a4abb4ccd4e22fcaf2ec449ef250bf2bcbb9787bc963b1114988a4b0723ad53f830c57a0d0f2ee0e2cdab492651af1)
(br 124
(br 74
(k 7 12 0x41cb720e1c4aba6687c4433933212456eab2220e31183847ec65791c895bbc455896c3c54c455121ef159b545b8bb07f40acdaa2de222145d9c4b711759b542ccfe5bc45e34907113248a9e368885aa34599fc598b32a28daede271838470ce2ac8b5f96a990b38d9e28911741d5619c8959a456f31)
(k 6 9 0x1350bab748acc4c88d23646e0f351553290ab748a9c23a8b5b889adc839aaa9598909e263a6343099214b58d8318638dcc60f351263c489994ce45add4e89))
(br 120
(br 68
(k 6 10 0xfd1faa509945adc0f646c1c4ab566a294988c4d8e4a9116392c3c1275f4ee4b1d5b91f2445064b0f2631d7eacc90a4a8e9072666a24cb199c8b5b89ea4b6312faaa8f312824bd4798c75faa7)
(k 7 11 0x3f453a649585da1e718394a2957e0e2c7095a2c4588bb190ebb38afd332509ac960e889aa2bdfa3557e2cd49348475561cd4e7116e25f0f7e90f5fd24f20e6ab23a4766213c7e99d562d4f71315acad1623a90cd4b1c943f9fb315dafd3295))
(k 7 11 0x4aca721ebf0a78d9fa43e4a890639573d5b8998d9fa43e4a9518e4f5fa236932ad6e1767d23a955f8ab256829c4a721e4750f38afc5a91d12d2cacd5621e6f6a8b363887b1cd520eab2fe4a2fc4e9aa639e4b5a4a555311))))
(br 95
(br 131
(br 120
(k 7 12 0x38cd4bd14e99212538a322d323e52b3cc28e4e7ea7e62890794b6b27c89922652256714ee224452940895aac3faec5196645a242229da8e56559355da069222d2b45e629510e6190f1169f9390f3ccbb3545da54fe4bca4cad2724e9ac24e2a10714e8ab2ed2a2564fc9c3dcff295092f16f3b0d70f26b2b1424e96ef308b939fa9f44895a4e9da8c4faac4fa568b26a7eaed3325)
(k 7 12 0x4f9f494956950f327e5a3888b2ad2aa923a6aa1e2272d3dc8e9e65dd44fe4c42ae3a5d8811769d2ae1f49938c311e6b13e8b23a4faad52a11765e93e16a8114645cc5122aa8a9c5130c322cbb9aaaa9d27a1771329eab2926a9ea926193e5d89ad263a13f1329c5d9868e9c6aaab50c242a6aa4080abaac74e35126a96a049683cc3e93114a94511d9a96a2ad2b4b045946b73f51222cbb12aab4cd5662f9))
(k 7 11 0x12f3542547d5191d1fa9f558955dc44555324aca326251aacaaaec4ad465da2228c9aaedaa814a8a32dcd53f46a96e4fd21425473d12f5b9fb3144be44ad6e6183e9125b25e8892992cad4612b889c490a229555aa455986518bb848ab2a42a5ef1d0ab3564f2b0a0a049f93aee22a1))
(br 120
(br 80
(k 6 9 0x26b491870924a4f9351c44ee529529ea8c94f62932d12a4ee9329277256a9fc20ca52ee92177358482154e4a8836acf4518ba20d0a6ad265213e7994a2775f4d57749163a8ca64a8d)
(k 7 12 0x1fa2347f92a44256879769d929c42c93b928fd9885d946578e68d1fc1ee52fda48429637eca51108dd55fb310fe2bdfa2ece3497c85b9fb291fa1c6221558dbf662f948a547ca5a3f46acee523f446a9c7c9fa9107b214fd0feb1b5652959e84a90b351e641adc236f94893efd989494a53b07b27cfe13b4946cd44d69620e76b711a3d845d3533d2d1b4fbf64a89))
(k 7 9 0x4f48ed865a952c2a4ad622a90b74892a12d4087ed2e62955a89107eca471b0a229587be421f490d54a647513f87b20443cc392a741ed2aab2564961ed55488a9c4851567f1565aaa4468899fe9a226ab2350a38cd612a1)))))))
(br 90
(br 128
(br 87
(br 101
(br 80
(k 6 9 0x21a78a2e8522ead354438876a8f13569e0ae850f2d59e90956c9c0ad4091e4e1e21e5ab35838196863515a3e5ab6d439fcb7)
(br 68
(k 7 9 0x1032948cf110ea3a0e146811328b939fc399562ac559dcad3c9290da59c6c3bbc50e0578f9b42bacd468d23659e424851648513113a0cc50241c4fde31d44d66fd2363ecf190897a874546cf1242593eceeb7)
(k 7 12 0x2c9278488995b357ca04318fd0d556cd4d61ac7706b6a8871866b40ab411461cd50e65949210c7352de1213465102ad06b56b54f22ad1b0f540cbc4250a7ec4c7e94f3d673211213bb54b216f1b2ac296638dab43b86b56b55f2910874692f24443a42655b8b70be81568a321d6699)))
(br 89
(br 126
(k 7 10 0x23e83cc445cf61dc1250a569ae529118e2462e45cc7568aeab278a369104d165f6879ecee5249dd560e990de20f3b398b3a0f3b474d62273f26241e26ac9263622e28c8d1ee0f3b13fb3c75e247d2f1213ac758e89)
(k 7 9 0xd524420e7b56a2421461508ad4883da14d52c846e8240ab4a0a8c6390e519ed134314641c78a36852b522055185393da8ca59f652d5f8dab5123ed0715f45e0c3ba443b8b23cd2f4495a838b3a2e83d2d0fa19ed328d))
(k 7 13 0x265f67f1f6b7040d06526a8a5c4c91a97078d8204c7448f2831422850d898a38fc3c41cc71de874b3d88ba04d531c7f1466aa868d8f948c489aa63a8b0f8384bc6c94c3e27270912060e113418d98efd35830a3432a3619502fd0cab712261b1df6ad1465688b02b51187a24aa7b050a1d471b9388da14458f6f3112a32362366340ab51a1eca30b33153c56a443c4f61ec8b28e3624cad10e7b7da25faa7)))
(br 97
(br 84
(k 7 11 0x10710ef323aa3146435e65160ea111622c52d0ef312a4388745c1ce231d110eefd22631d2b073dacc45878a2e0e27695a1c97798810b7070892dcb4449421428138c24788f183a2d46bf087398a2c7cfb107a2a04f251d2723e93a46a5893a3e9196e0e811668fa0e73848a59664f539515f6872821fc7dd5e3a7716691c1e362cc46e3e4251b5991b7da1c7da7d8ead)
(br 80
(k 7 9 0x65ca494c1c4784fa1c8b6a9e423c4ba065e5055f55e0f0919647de610f4390f45d5daa630d55f896a123ca1caf97e8b6585fa2c5f8bf479e422ca0a7a97658f15fc24e3270a3848cb41d11a288b12383a227920e97c251e25f0986921246938eea5a2449e8a9a85917e51d763a909e5aaef)
(br 68
(br 119
(k 6 10 0x8724c8f11e44491c1d561648f3ec2b6922b6731f6a87dab58e790889e55647855d9d1f23d472d11e2ad965054b51897c7d0d23f4b56c2447907518a56590749daa8b)
(k 7 11 0x10720e8f166d514a43b2c4a8f221e360fe2d9de12ad19697038c1d4621245a5daa424713ccd55990707183a8c4248b38a5d9618cc708f3b88f639e43b83bc4cb3a398e44d2383c255b35079424d648d1e23c9691604b789c41b5e286ce612a30aa84ab44b8f24ac35cee1245b557e25c8f0a34391e4b9d43f92d1030951838c252f6714a4ba2d9727))
(k 7 12 0x799aa7ea0e10e84a5c13d59447939c612a365909059458aab5427c35a8cb6659c613275f8ad32c23cad3557f277ca042ace241c7947857e56f30eefd1de12b297e91b2373926b0938c1d660e27724e8f2ac3ba5d964a463be493895949f31b1f620e6b558cb1971f18e354c746ceefb43877b1c379dd1e790249ac6540a4611faf9dcefa5c255a91))))
(br 122
(br 91
(k 6 10 0x55a5f1f4848997a9092b290ab22d4e4fd5af942424ca3958a33d82fa55095591621296c4c4c4979491e8765a24878484e643a2c899dc32afc55a565a9925a24c7b12d4aaed1ea1)
(br 119
(k 7 10 0x12108b478951e5564be3e90ce49792f90c24ac82068b2f84a84518a3658979e71f4868a2b44264ecb2461e52d8ec1d561571d23af3156ad63a249d84acb52132c4aa2e4624e83a4ca32ec91a3acba993923acb12d9192d8ec1d5699)
(br 147
(br 101
(k 6 8 0x424beab0f32a70947a644791242532bd0aa525294e4f210a2cc4e5a0bf412aa59d55a0ca42f91e539475384a04529224b447c8d328b)
(k 7 11 0x45afc1e48b42a125152920454d02bf9ca8c4250210222d1e3da24aa1567922c4591355c24e211684a64849c54228ca11465d94554d16995fc1c4791f41e521024a9426b0e6639427b11e489428b53bcc1328f31caa23c8114e8f88fa189583aac55a1ec73c86387b40d0612ad))
(k 7 10 0x2cc399571f23e8f1672f3cc212ad498488734ccb56623d7642448cb557071664792e23cf29f847a6444e0eab1229796b2c519e6839024b51e25a4a5e6912249694628d12488734fc399568b11e399572d4ca356623c25512c74fc23c81519762eaa5c1c77558ab639e55a25b2f10e2651e55c744a52d43c4c55c5d9743))))
(br 82
(br 95
(br 132
(k 6 10 0x11213ef138c9c3c64e2ed273bd332f0a30e2bb548b2bc64e77c1c549def31decb0715189911e7165adc2836517665a77559396ed5)
(k 7 11 0x4796e6593d4e5aa8922e2de760daf11df0d97836bc63a515394f5aa99176a90d516f29508b70b6cb28c408b786955123c443596b73bcfd4c8993cc8f276444fd89a8c519e6bb54cfc9483eccb5b9277eca51216e7eca42eccb9396f534c87320428e768f54cb4519961de549ce8a2a441d761954665c9cb724e4fc9f98bf65224e9928cb71de93b2e1a276ef16e435de89285aa79))
(br 101
(br 68
(k 6 10 0x21d2708f2acd62acf243bf421cea1643b97a875b9cc949aa49c8ebf54e22efd49c4864eef5587335490aad6e4f1660ae7540a8c1de5bc84e63bc1ccd53cadec61ad2f28c94c864e8b)
(k 7 10 0x5e9c49c86acad4f90a26590a0995fa0b2b76a921389e43bcb742921388b76ac240ae47a14d51c64e1e45050f09778871e56ea1048d2d0e3b88715c48cca8f1e6849c64e49d1d25e9394f4f63b21425de2f432c8421d133bbed6e99))
(br 89
(br 84
(k 7 10 0x1c49927a4c8e31d0993ba0f3b13b4282ba132f4c84ae5f3f46c52e7e8dc750938a1c97a3621ce24c88745d1e0d64d164550e24c91e5b83c4c4494b1c48da252b439172b88f2765708f1bc9a2d8af552128ed5e0ea3)
(k 7 11 0x591136aa2446c8f276a33551214646daa8946831e5683a6435a2478cfc439471b38d0c41c35a373d2c831e5e44dab3d4c88dcbca4c740ab6d616ce5b549838d546e7b3b1ab1344bf41aa8731d3225a992768dc260e31c639aca30fb2aa5a848d58da1d12ef))
(k 7 10 0x2641e57671116d50f25dadc21a8b0f2bb4288941c874796e25b2f21c86a3b214c91d0f345485aaef0892a91a7782ca44897e80b6ab2428b44bf45088b1cd2144bbd0a1fafb0798d87983889122797eaace20913caac1652258c879f72144a2d6ea7))))
(br 72
(br 137
(br 101
(k 7 15 0x81354097a2a575f475f2515333f10e5997a476420872868e4bd7d072dc5ec9e52485321dcad07f4394f4307f318eeb77cc6c1956e5395a2b4a7408a7264ee7912712e236bd5bd7c2ce8a2ae4e5bc1e83092a610942cd48d2dcfda0850af64f2d)
(br 89
(k 6 10 0x4fc0a9a2cfd0956cbc54c4455bf411a992a49da87299692d55455d2e13070a9424994767e2643bd7e8e2a4559c49fbf54e234fd1fe0f1b)
(k 7 11 0x11f1116f1b1265bb546a8813567e41cd58487724e2a52e6b8d8812846a887409ac21d2a4085b1bd528f43d7610725cd647c6c41cd6479e5095588f16e790f99887128a8797cfc4392e5bc6df6ad11a5b90241c359f6ad2dc5496e3ed5b1b498ad24e5bc443cbf50720f1b42556a7)))
(br 132
(br 101
(k 6 10 0x8e8f72708a41cf66a9e43c67a98835a5ca1a787b27a992044baf64e23c977793527abd5bcbc093411432f5e92903dd664e838a197bc4d59aa1c9789ad3e46143173be9721)
(k 7 11 0x2ab1b11b778818387b11ebb23e839ac83979219183ba3e83a4caba5ab43bd562ad1e2a4779528f27aa594b559c60e23c2165721050d2d167179841a2cab5b855d04409574b56a9c4f4f341d0a3895a4c9230e256d2d0e4bc97bcc52d0f079a8f341c41c87a5c6ddeb3))
(br 147
(k 7 11 0x11b3546388b8d844bf51b0e30755a54479aa2ed8e4bd239f86a9022551e63aec9e94390aacf20a183877a0f6918f5da0cf636ad20e418f11027898e839593d8d9113f4b741c9ec6c4796e4855a7955841907919568f11f328732cadc47c7544a7a2ad0f3c65625278cf60e7145a9c4d5165e845bc494a36853ce7a0a120e9945cd429d5a8112e4caf65e354f11aa7913291a2e42cb)
(br 74
(k 6 9 0x42accad1c456cd447d6652cfb1f6b33d956a918e8d91146d0755bbc46c7b20eab54a522ceb2fd04b98efb418ef5d8773bd163bd56b7)
(br 86
(k 6 7 0xd51528f1763ecf6c70a93e6973f14b28b2f549f24a4993e6431b1f211abb3b8a5be445d1b7dc858e79)
(br 89
(k 5 8 0x13f2528d9c454912fd0fd32d1b44a0e4a4449cc8f132c797d54264f346e4210a2ec6d533d)
(k 7 10 0x9ab542ecca9eadc565218d845d65216abbc7996e29f1b0f92a636852568d9f6b74983be37211077e9e556284548a9485de7ea3c3f6b23f6521747521d52711f62c6fb9e8fb9083e4cafb43add16a7028a7158d1699978892640ca8b4ccd50e1428b25a8d9168907796e6545a664210f550fe48418e36875b995f2cb)))))))
(br 67
(br 132
(br 80
(k 7 11 0x6349cb725251e6a5ba4e4eddef3055d559a9fcb7102a99489f78c1c9a9de4792b32c419c4418cbafab49599723868b749d2d2564584095a6365d7d4b948a727aa4831d666a5bb2de32f0995e93d2ab29081568b338d055228ccb5b83294f2f15a3bd05df1b)
(br 84
(k 6 10 0x8fa0f4b459c41c60e3cc38c1d76bf1de1e68dbc50a2972f4c8f11073797f4148c4bc963ad2ce2b318e1bc5b408e224f3b11f2b11ebb23e59c6c8e25cf6918599ce96ad)
(k 7 13 0x196539c43557e0e2a329d972716e0f14a64e71236ef2dcd5658839c4a3ce4d53bc78a5223cb39a9de6ab2d4616c2ce967b1465b9df1b075389239396ecb5382ce6a77d2ca48d531e6a13d8dbbe1a24ed540d055a891165685d90745afc4e4f3a392baba5e0e34b5555783acc2275583b2e6a20e22cbb979aabf25e8e9aa3d92f355024bc7b5e87145b2e4e116bf0778eb2d6e25e9d98f2d52dde99)))
(br 142
(br 84
(k 7 10 0xa585d7da2c78976bf0f145929434f19fa36b30b65197e3f47159a243da3621471458b32dc965da541c48520e5d94845a14889d61a3cde20eb110b328cea712da166451d67a85107aa852d4f699e97636a11665157652d26296a30551751ebb3c9294367e4f51348c509674b28e9e8b7a2bee36ad)
(br 76
(k 7 13 0x21a8b0fe5b88b3551b77a844588d9dc46ceef1a19214b4f341d1b3c51a41dfa22d1b77acc255265987e994955d8788cb2f1ab0721a78add16bf1261ab4b9f9218d8fb2ecf2ad0891c4bb12da1a6a77accaa28677acc449273bcca6d8d8d512494c843287f38bc438aed16cb)
(br 68
(k 7 12 0x5b15a7e98e6aacc569aa9312ecb16e16d5a518fd948b332de21de9328c51b2c51acdaa129569aa9328c569fa6aacc6a89778b2cab3f16e5199616ca3478fd948b363cb43cd4e2dcd54986d519e429c77b544badc5a5213e4a22d8f94bab5261b54615af914e7714e519b5961e3433f49fbbd671b)
(k 6 10 0x518fb52c39458ad3f865cb51b17365a0e5fa2e4e072955b832d3f5b95a650b796a3c4295a9387d9956f1b7c83ce1a6aa0c5b8a09f6ef6aa4c5691b77a8c4461a24ea78d9aa77a2cf2a1))))
(br 42
(k 7 12 0xcb0fb16c7b28d4e46cd523d21126772555a28c8dab4fd146d5598aca52a728c9765a245197e25b075991b1f6a0a972925241e834556aa44f9762a5261aa9320e1fa6597aed7e23d1b1fa9ab54931fabd5982044fa2beca1a6b4b0bd97cb59699)
(br 60
(k 6 9 0x932dc16e3621a7b46d463f5f6a707cadcfd3552613254cbd075dafc7e96e2d3311534528b0f143a289f206634b518a95dab42227e94b3ed5a89538f9518ad354538d53fa054228a6d20532cb)
(k 7 13 0x4c4208a1bee624c9530d059a8d124cb5450d422dcad50c5bc44cb146d54495f50cb74c89d9767dcbc29df693c45534505196e5859688a245ba641ac81838a71ee22a9a2cb4afa0e15b27196989272de8aa17c82d92ead15afd12eb70daa314e5186d4bb2c469fa41cfeb34487eacd324f541083a4e6f1465b25d4b3ed5a49d4e59d15531b)))))
(br 84
(k 6 10 0x22635a142da8c5d1131ac5d4994b459647104b8e2a3a0851c7e96ad2961748d204712b67645afc978ad264d641d7e25e56cec269d546b3)
(k 7 13 0xa3146b3146cb1169d8d514ecb9396ebf107388a3107559c64e41cf323ca3778714856e52c1df0d2d88a08aab2dce3410932ac9e35946815682b4d52dd26205473b16e6aa2d7e20e97cc44ba3c5392e4c47555c9c47bbc23cf25f8e290add9629ca5a82ad1aa838eaa30ad9dbbd668929612e558812f4b69088b38c9c8e94b97bbc3c65e89a422257ab7658d532d2f2aeaac1c63bbd6699))))))))
(br 120
(br 134
(br 101
(k 7 11 0x8b09396e6510677ac8bb4fc9f9de862557e990ca2c89396e69508f312a49cca4fcee1de871d4cabc3dcbf2c82cc9d42c317e4c84ca1c7b90e63508c30ee9f9593de5683a1ce22856e0e2992568ea848eafe4f09)
(k 7 11 0x2dca92945babc1ed52c316e549125295ea7236838af112c379846c41c1d0f0909344932af10710e7bbcce2c39a93110679abc21ca3449331da180a795a1de7092220694a90f3dce28779c741164388b959c5e6c354acc7988b5b85da55320a995bccb70b7459ce123dc51c9c3dd46a91067dadd4a49c4ae0e79883a2d2b51aa586bf))
(br 125
(br 80
(k 6 10 0x2365bcc487898a0d6eaf1318d929388888975b6373d54b0c4c843a2c4398c579fe8615e772556e0b7a3a9f1b05f54bdc9a8955b8d546c9529d528711b54b0c5babe7b1d)
(k 7 9 0x29ccb17e65b0c5f8af539430f730c876acd5971d10e839fa2dc1d5fa5ba1d4e2dc43bf421e3b43658c31fa5b9971d5fcc47e88b46cf74c8831064f976992a67a50ca1b2c45996b7112a7bf48d834a2d6e0f734add973d4884cbf4b7034add223dc2dd233d8eb2d5e95))
(br 131
(k 7 10 0x132f915ea33dc4ed1a7ea122a4549c5873d1868487ba4461a4f2b9885ba4e245fb31289aacb15208197a0cf330e122ccc342662bf08d3f47ecc41f2fd4889193b2d5e950a296eaf09151552c30f327a9165c9e5230c619962bca5a4c9e2217ec307b32d5e7f2de62106852fccb10e8b97e7117f270bf65adc5f94e30d5b29e7aa4aa612a1)
(k 7 12 0x3aa36ff0f65bc24288555151da1abc59a443f5221d421dfa5ba44a214e13a735bbfc875fcc441873116f310e5ba4e837f844a0c224991a51d9ebcd5e3e410e4bbf437adca2894ac94829d1657c76867e8aca5d1b22c318d2af93834abd6f3d48a5422d0e4a5fe1f28ea1caf9a8829ec48d4c9e97f1d3564e21c910834aabd6ea1))))
(br 124
(br 122
(br 91
(k 7 12 0x2b4475962550652c9556cc49c92b50d3965895d054b262cb3ec4ed0d5b21117658835f810e65a594641916bf12d9588b4b686cb90a644bd4b2f9214bd062ec37aad2a212909648f3ee263ecab25e8b538a6cb47f898bfd2b4b0e647cbc58e8721252909074bd43a0c4d969111e11f2d42423b4b43cba1a55a9d4991d1137fc3c4b5fe4ecad4620ca310723cff9693a9504a4ef434ec4d76a1)
(br 147
(k 6 9 0x116bf10210647e1e815f942a326244d4243ca1146419165da657f071465f8a18992b1571f4bc5d8bb5f95641d0e425bc2ad02932fe120ab274c7a1c861ead)
(k 7 11 0x23cbf17ea3099599472f15a4b50218e44d56ad48c1c8e92b12e95cbc47d1e42cb1162448725a9528313838a5a2487a0546106a32627fa657e242c71233f10731c77559e55a102489dc3fd5a1ed3248a1c9890248c5d962fc52d0f8ba8c409225092d4a8995fa27071154083c97c94c4d424bc94c4d222acc715663d8c3ecab3b8bf3ed0e63a7642ad05fa643caacee2ec40ab49143b2cff43)))
(br 125
(k 7 12 0x5f8a78da0e4749165cd48990e2269121d965fadc11f8dcd45d95e0af3ba0ecb48ade629510e23d8621d966a94723665c74912bcfe5485d2544ea368721e41923132bd6ea11219a85092290cd586081b0cd4a1952509232944450cd2224a92ac862644c46d4390a24a9236a130c44942af16e5488758caf46d23558e897c4cbf25f2124229e26274c746d1343d0cb195d8989d46cc7438c757ade62ad)
(br 131
(br 86
(k 7 12 0x5794231e226916e275431d141408b750c248d9fa46cfd61846e82911232944626284a5a463a50448a342d8e62fcbe5388da674189aa448942b784d54848bf079156913f88da451a5bc4c9a9139397f09236fda08bf059a74abb78cb8dc249cd0c46e128d2dc48bf69731)
(k 7 10 0x9120c4395e266268d14b43843d2e26fd07fa5839d2cab5b94b297137eb2c32d0e61afc2cd5e61a3a4b46194b48bf49688da4446cab48b0dfacb25a61afe6295135899464289ac4daa44cd55f887355965151d4249130d520ca6ab2d6ea1))
(br 101
(br 137
(k 7 11 0x1474ac2de568e8fd0c639956b748d2c4c8bf2456e21caf2fc917ed542434b2663a102875d83bbf522951225390e21c971234b2fcfe17f1d2ec47a961ab2baaa456ea122250931425020c65ba8511223490b74c9214a509408f710ab750d847fa8e7ba861fe877e96e3fd7f31a5848a9c7fa8e8708dd0c50afd0e4b9fc50cd2989228d0d24cd2251e62fd0d298a121aa87508732ac39956165ab5548ade82ad)
(k 6 8 0x96a96fd10e1cd7eb70b73f47f95e83988a7bf5229509143887424ff2c2af5ba84a19aa5f943354bf43818d0e52d5eff46821dfe4084bcc5234b7e8a126257a4457a556ead))
(k 6 9 0xb73f43fd6f4b16e7ed5495a5449daa5b966518d561a842cd520a15b9668730e562a48121cc32dab47e847855a1ab50ebb)))))
(br 132
(br 80
(br 119
(br 165
(k 6 9 0xa3186ad32c519975308b348cb22d224c48b28d2f43865a1d869d1e665bfc5188b27c2651651cae6227eab1b)
(br 130
(k 5 10 0xa0cac32d5a186ad4e84452f959968730d1f49095a3e222ed6e29e832ed973112b979e6f5)
(br 150
(k 6 11 0x95976a33cc438f361b2c2232b2ed464acbb5b88707543b0d969d079caccb4392f3cd07618a2c1d11aa9079893b44c2d94665a1cc3b092b2edea8f1e64c596ff)
(br 160
(k 7 11 0xbf21c30c8747d248388f95a3e21ca38dd5446c42cbd4a4bd07618f323e97b2c569e71b43c34979e695bd4549465f8a31868fa485b996ff1966185b43a3c518b332c7995aa343c6eaa0f39d8ad2cca38d8f32b5968720e97996c386895cbc93a570711e176adc861af37a91c8d9961dc9323d762c32b1969116e8daecde46d114b907095dbe0e8f0f744d76b728ccb4185199642aed7f31)
(k 5 6 0x1ff271e69f10d3fe4e1169d3fe56c305696f3b869ff1d)))))
(br 122
(k 5 10 0x504e30714ef314e898348db414be564ad462273b11e1b61b2b4192b20cf641c3bc4d76b7)
(br 101
(k 7 11 0x2b65e873dc438f7619c48b98c61831cac79906712b497c8c56afd0f0d0bf6194b5548122d0e23a2b499aaabc79a3aaaa1cff0713d554a24a65a5f8978d24b54c4b9ee2615f23868a0a7a29c87b7a2e10ead2ecc35fa04839228b3895f20cad2fc56c4d0d31c9c25c8f20d4a20f1d3cd5e2eca089d3fe972b176798a0a3d233d4357ab7)
(k 7 11 0x9f05bcae5e59986ad2ec21ce2918a30854394ef30d2ad1472354889ab454bcc95add7f0d10a5f88720c4997f13568b316f5997e8708f21caaa057ec33889327c5d84f90e47916c338afe4e21af327c2964a6ab132dab447a442265b5686b22d7e10e4fafcaec3548a92fd6f07))))
(br 122
(br 72
(k 7 10 0x24c20eab11f82a428363921538bd2052125e3d9032d0b7965020c68f5ed05972708f1dc63a0e568f9218988b539311ee8992f5064259113a092d97a3d96b70909ade623e0e13b83a1452e5e995992b47d2f4e497c845992123d7655883aad2741569331572748498a8296cbd96ef)
(k 6 9 0x5dafc27caa95b4fa2cbb5f9212563d8bb4597b3165c9c3cc8322d7e242989a52f65adc97a3e3cc3ce5b2f0b396a7d024be624be42ef))
(br 86
(br 84
(k 7 12 0x1667323c2fc4b94f219187144c53afe830d186398a5d24b652c61d54be0f635bdd2211e16d6749252639ab558881acbb48851d1c43a46b65f08749946a71865d966435467107310238b0cb628cbb2fd2452cd61ab4b598912047b47c4e830713b40849a3cbb828958b38d8812da1c408e2a32fc2d9865988f30ca3958811a439acc2fa8e3624c9123d7647a0816d02c32cc8f91b599ce96ef)
(k 7 11 0x1272dd06bf44c49e92234439c5272de6217f552de23072424be6293888d556ecb21a7f897b2cab0e6b3a5bbc52e622dc93a06aa45d668f95527a4f55540c9c598a5a825faa91724c24e973b98cd49ea2624cd5a598eb78391146c61a3c34acc1862ec40a0e828f23a8dace7a2a69aa234baadbc21d6647e0aaaa4dde91))
(br 134
(k 6 11 0x28c591c497a424bd210a3354ea21de628c8714643a763a91ce34154acccb2429892112b798b72cd0552bf)
(k 7 10 0x87419233112223a959236da0891a5aa4356561c5112053183afc4885ea464e24248c7d6e4ac83a4441a5612ebd48c9c4be564182151128d0493cb522b798b2c166ce32e3e4790725e41c44a5a3688ce51d25af35982ad168f0d62ac972432d47b2c24cb64190732d56196ab46e96b3488b32fc46aa72d0b3429052232d4788b5b8a0a5e9aa234b2224e6a72d65a4662ef)))))
(br 136
(br 80
(br 119
(br 97
(k 6 12 0x25f492ec3c94b48e92ad05d95b493ca3c52c2ecf355ac821c8f3cab6929d041c7723d224f9027920ea9aa87922c25f4b45a7c52cb628b4b3cab692d515a7991223af70d28ea2d530d)
(br 82
(k 6 9 0xf3490cb3c92f4c845a24659e49998c6c22c4f90679a4b5410759248cb2dc853c87b9164904f4189f3cd164bd415d9e6ba17e1c6b2792647991689908b322c9f14f7d9968317ebb3ced30d)
(k 7 11 0x24cb325e959274be8aad0869e682349414adaa8327c1e7553c8f71e43ca74d5a483ed3b49908994a86a8978dd55521e422c799188b13df783276659165a63741236459f6a786c74548b746c4a86f93a267905d22daaa9aa91b0cb8d9e4ae88f5ea266291)))
(br 84
(k 6 9 0x6a91efb1667d8fba48f34a8fb53c34868b36a93e5548dd155a1f70d1f6d546e3b13011f6189cf5f69121a3dd2d145a4a1b278382467aa49dc9ea928725df6c3)
(br 91
(k 6 9 0x799594713091498f65dc1c21d3a6a8a523a36abe1a14c4b0915e8da7b0ea5695f1ab4b1bd226389b2ca3a3a1e49512a5e8bdb088f3567b134890d354cb2361067986aed4a20d5efb)
(k 7 12 0xaf2fc57887a96afa4c1c4390d11e6ad254a0be7b20d5efb0fb57b2c504a59ed667d9963ecb32ed4a4749f2ba102869a531b4a42ad4389092afb1217bb2d231307da7d55a2886a2c22df6798e890c4d22236b317e20df6bb0f27bb2d4a7125a1496acacbb5f8995a42046d254d25286f48ca4658e3310690f2a5949aa32c71a2d260e32c4594a61afe1b27))))
(br 84
(br 86
(k 7 11 0x7b9de2367bd85f63546a91e59bbc31eaa126efb0beca48efa291b3dd491f7392885548cfb38c350f1d1aa8695546cd52d30d3483eec31b434a5b563a0f67dcfc7dc6e8a2375507bcec47addf76148c4c49d2f4acb3778b30c7b19ef558391b0c238c747b9a44a9de5f9561a0ef43b551b13d4edaaf71dec710e4fc1df6c3)
(k 7 10 0x11d30c245671317e539226198efb14a4888daccfb8ebbc5f91b31e3a23a1f6bb63bbd865848e986fb23a31d86ef48a541a5664f97629c07a691f739599c42ccbf25976958e8829dc95c6cf71e6892fd4a126bb3cc2548b79acc79afd870d))
(k 7 12 0x1314752afd027accfb5292b4749589afc89a4e4749597b315b82ee371d4ab2c5ba4e1ec6b2cccb578ad996872542dd96af7d89d07bb2cf6166873896e7ed2c908955b9fafb89ab44bc65c74717d8ad15e898af56cbc50d971d22621e3abf5b84fa3a52afe4f0d0d21a55a4f9224f42aa832ee5f0d528654f44f642a4ab415acb8d84b106fb63a545f8cb0932febb2313b4f54390a72fb43c363aef)))
(br 134
(k 7 13 0x15f48d0f1433ce7645a3691bbc45afc1c56e2845d9c636144538f6639555afb1f63d8f75b9aa1ab1d2ccad3ee37131565d9163ccd50ef6aa2cf7598f72567ba8cbb16e8b5fbfc449163ccbb0ea5d9c6360ea713cdee58c79bdd7ea509577887b5447cef44a56f35997e21c4ab1d1b3dd5ac3)
(k 7 10 0x1865d9eead16e7e9492371330d2a23b1b508f71ee8da1c7ba37132367b91b63b0d5afb12b7f94a6185995cc3488b72467dc6e3a30c28d86bb0ff5ba371d08eaad6e914a84ad86d55086a9fe9330c50e767d9cc5d8ff354c7619e4638c36abdc10efb4f63a1673d7fc6d5aef)))))))
(br 106
(br 120
(br 101
(br 80
(k 7 12 0x3193a5989d2456f1d10e484a35f96eff0c6202bf9391ac32ce4765e7f88ecbdee5151d5b93d938245f26324e3cdee7fa784f54543a349089128d219ec9c4aade3e08da396e03fca48a40a152193cf424f295652251927909960248cab1ec2b3354f64e9124e4d4f948d160eaf)
(k 6 8 0x3fe4a21c21e6b0980aec10e550fe959288d49e02af20e2fcb77f87f17f271565b8d2950b78e8bf7f84757f3517f2761a264a9d))
(br 95
(k 6 10 0x13b42422444c9e4ac32ec4a8975093b25cbb52887a8443c7f92a7586fb1428484d64e976184264e5bced2b3ec939fa5ba8c7eaed4b01)
(k 7 10 0xa913d7ba44a51110b648842db63a87cf41acce4b83bd2d0e7bc9552c3083107455084961ea961857a842855e21ec329553254387f2a4a4a4aa54a8a112a9292550aa4928c72a52aa50a154b0df642451a248e8a38483d8ee83a355e9902cd1c7741c3ba0e8d57a8602b3)))
(br 84
(br 125
(k 7 14 0x2cc4398e12a875080f2715da1d5a25a6f0adbb8efc18569124a99c8b4b68e50a1d671d142568915d80fead50a1d67130b2488870b295599573dc4a93b471ef0710e795690f15b451254f61f1d20e9150b0c46891509612455a2549ea265b4f2ad0abc950e43cce4b93d83a8586f9)
(k 7 11 0x30cb7090516aac3186a188c3c2b626849131869555887c4c438d68992a7cabc4b52324a4ac3e22c350921109a3c4c234a19082b5468d84c8c4a8af468c323a8b07bada76af50c3e1ab312a3fc59b0d5a12d51b1cad4b8c313d24b2b9091d25721618969ac7e9c44b6762152d9ec8522955591d24444656a32ac2b5feb307ba44a39185189548d565a0ee95cb486a572390b0d42ef))
(br 80
(k 7 11 0xb7488ad61bbc3bcfb5b97e41c2c9224855aef61a7407d899869d5fbe42a2b38389124e86a2649e0e7f10796add964b41358f8b789c3e422cc9396f0796bd45ba0e0b79ea442dd23250b748c1e5acb7c887cd4f90b78996624ecb91c8602af)
(br 128
(k 7 12 0xb32fc7d956c718e24e2caecaf15eab3ed96910ab848951de8fb1c2428d6590932d075d88faad8f232261564188fcd4f2f520f27638359e435c4c28b2735c7d5f0f23a899454758efb48ab409142556ad2cd8e425211ea8492127a90a464ecb212b35d823642cb0ee839ea84acd5e226bb0f524210e3bc84f6af468af15f137eace1e2cc899fabb7d8b3127294458f30f90821d1a93d56120caa57eaed7e99)
(k 7 11 0x147513d51a2bc5d96ef502cd555e4caad9615e638bb245ea1c42ece3491ee91839972356856946f5434206aa898a4a9e93c85ea49c5452730d561abb5fc242ec87a75ea275f61f6bb1eaaf6584a850e5b217aaec61a263fcc32ee4a1c5ea9d5f88390763a442269d11f48863c7cf3217ac3c2267a9e5761e5414eafc3d53a44cc748bed5af9)))))
(br 120
(br 128
(k 7 14 0x49d32638428f651c9cfd03d995fa992a55e2a454a1c54a8e1228c51a5c2133551a8493a129aaa586a70b73f60e13216ea334c1e7604acee0efd5798628d072de12b31425181fcb7978a143a5c1432f9aa442164e10f2f12243c9e6aa3848a10d284929424caa361b2c428b73f54a61896a6450b0c428b752c25461470920e7988b7eb0d52bf)
(br 134
(k 7 10 0x30c08783aa586a718628c7f2dcd2276b72bd32284b784acc7996e2653a49c4c56f3b5195220c9f3cc839e61528525f35295472b84851a9c1472b53aa586bf146398a1438730a195a1cfe4ac3e97e9f284194a12d8a13fa749ca8e4e264a15b884a8c84a8586cb)
(k 7 10 0x7cbfc7e92e3f47e9a54609f4bc9cb74885197f273ecc45b8b70693e4e2a37f89aa4f2b4f484d8522a113514f275f8266124254735658578b70fd3ca8d961e57f314a9294453d4c409d65cc66b092945399629c4253acb1c66a54b0d43070a9508710bb8397e57adc8397e57bf662fb)))
(br 84
(br 95
(k 7 13 0x3e676ad21a94cad0112938a1a24e9da3e02a516156895d061a29603090ad25650c36427cbfc2574127e1a809fe8b1f6838f32227d1464393e4e91613a9f7d9c64a28cf350843bec94a12813fd5a1e656d0429de629d5b2112b7995a1650b118688b09752ca41550e7988b51c3602c3)
(k 7 12 0x2258684c1457907444445214490f41ce32522283c3586fb226618c322435a264b5467d4bc044794e3fdde0c388c1e1e22309829010f321028c94a790d14484aaa286b2426f5786b4888722e7b8f28f5dc4ca290746caf4883f47bc86da48c6c83d152618e9f3cb0df6ad0839512532d24b1b53b0c56a0f098087d20a416269109d4360ac318701425de2dcad2ec25ca73689f236a2a1d5a83b0df6a1))
(br 80
(br 93
(k 7 10 0x4a4415de51505899071f682c4e52910ef3c8fb3be36868cb1969f94a942449d25241e627977b0c2654a7a811f0796ca523010fb489862452143c83c9c3ed3ab77abe483852a0b27658f54051312f91c1ca79224164e0ca48cd60ecb3f89ea0acb5b8750d4a51fe7d19501145959ea4444e9236198c15df09)
(k 6 10 0x1e4839de7aa442b57ef91ea83a2620b2b6592b77c243ecef03dbbccb30eab07489f225683bd6129d))
(br 124
(k 5 9 0x15a14ec780890bfc9d090a0d2253b1deb0f1227a98e15a9112163bd463abd6efb146bf)
(br 128
(k 7 11 0x4a456aec7e92286abc17691569eac721229cb757921424fd0fd53c3c778a57e87d12132a95972d4c849d772d23e28cbb479de87ab41ea56c9d7696b2d22970c72be422dcad2bc56b1d222269931c2b53229cb344c4be772931d12af7ebecbf)
(k 6 11 0xfb0ad8787e8ad89aec2b5faaf7d97f2f0fb2fe2657a7c77893bd498cb59608f2cd764ad1f25c95a3e83b0ab444c20e56899fc31d06b707b63976ef56bd60a3d57f09))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [103, 129] [105, 107] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e3
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
