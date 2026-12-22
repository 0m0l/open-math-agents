import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H2.R1.H4.R1.H1`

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

def rootR118 : Nat := 0x400400000000000000000000000000
def rootB118 : Nat := 0x20000000000000000000000003ffa80000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 118 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 ≤ x.val ∧ x.val < 118) ∨ x.val = 217 ∨ x.val ∈ ([105, 107, 103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 119
(br 99
(br 100
(br 129
(br 89
(k 7 12 0x86a4a4be03690a986a02613ec2a5028090d15191c06429b07b4c87b4d901498935f856ced0eaf07f19c948cec14d8613ec8d4387d23480a6c46ab6422a52d4ab0c272c1868c192857d2425cfb2515e04d4b9f5830d90bfc26ca928290a564a26c33a365463a47525506c69580b3430a5a202959488710e812c5522372966843a2444a6d82f5)
(br 77
(br 96
(k 6 10 0x1f6439568910e5fa4210e895b86b579214e9f44e96a236ab2fd214be4f0125e2426b9da4e2fd2f17f390b73ec85ff0d0929ad56978a94397ef5)
(br 131
(k 5 7 0x2a42a4ab35a1a9115a244a99286b7a83cad61b411233e8ab2ddfa5a83eadd9b01)
(k 7 11 0x27468aa43463e869e44293a47d0d54a54cd0ff8f87fc7d0647d561e61b2103db453a868d18d8852449d11d68a02792823ee02cd5b96a89216435fe345214e88fa1aff11f435fe7b1699790d9da1d52202875a92115d1d0b4d7dea4063b1b558489a31d4843c9394aa423d69b1f2430d5ba5c66a4209d5590d475529515a86c8480952cd3d9012544ee1b21202cd8d83ab450d2d41e4ea61ab65f23)))
(br 104
(k 7 10 0x1acb1242ff0a97a9217f95e830b12a63a20e4ec733daa5ea20c2fe77072164187b3ec8d5e9303da4c9187b1ae0e95548a92755a0909ecfa9d20e9157b0c0d71b7a8909f44aa42c309554bd69a1ac4e97f291417e87d2fc54a5491a8c745f8c34a86b48cb60e52d21096a427b4ab0c484913e89341abe46ab)
(k 7 11 0x272f524ca8a829090ec32c43d4cd499210f70707b80a7586b720e24683a463a07d2451d3dc8c4892da0a0307618a1c1d392820d70748cb5eaab21a7a92620e935782760e60abcf555afc4a49d13b215784a5214eabc0f70d90bfcf5418f555854a5421ca59ee0223e7b90a7586ad))))
(br 97
(br 123
(k 7 11 0x1071ea5061a42d0d90aa43d9ea86931859512632d83aac5492219b3191860a2460bd61e13a6692a4b4cd44cc4f58584a4e290aa49da3e90a449d912c186a9c42d070f683a169d578129839ac7b9dc3c2465a90c2d4e42c4ee530754b4486a3a2765204e8c3433dced0b43642ad)
(br 144
(k 7 13 0x8d11f2315e3cd23599274e9f404a9a44a9ee9b19918a74c51f959312cde6ff0b34a87b13aa70a9274f61ed4eaf47d5a68c3c609565989d30448b354e48c22d9a1573d42acd2a2ac9ebe4254d223d5eb356825475289572368c2c123479e55a49c931f23d90b2ac3e9ee46af4e893a7459b352b0109b2cd1a07b568af59a34955488fa55221f5830d)
(k 7 12 0x1011074aaa4af13a1123dc65fe4c60e80a9c14b60a454e4a446accd1548af2aca913a4591ead3c857a74a913a54ab443449c65015a98254acd0e166850d19ca744287aaac933c91f4eaa45391f1ad5647c839ad522a5672d4a843926a91522832d4aacc2a4e248a02a766c3c41d6a33552538389028d2a56626c29e969d8085395e9d0878ca3a9186b83aa5a2fd)))
(br 121
(br 102
(k 6 9 0x49529505210f58783ea4e16bf12d0833b2be424a5211214acb4af15f2525af5878954953113d49c04859fe94a6280bd636b3)
(br 122
(k 6 10 0x254af2c452cff98a1aa72b47fa1aa9040ac6622c53986a02c12727fa02544b15493140582b30a1aac60ace5a0d148982ab0d14aaa454844cb582b39c859aa6330f)
(br 87
(k 7 11 0x549ecc11221833906d3d917273eac420e364661e085808c1214fb3d21a9899424d0a54c6642b30469333b868b313b4c9edfe2cc4ca7e7b859fa167191830d87afc8c8a9a0a360f28b13d49ca1cee1e859fe15230cee1a7b0ff2174554ace42ad)
(k 6 10 0x345071625f835962695396614e7d09d58cc42fc34ab4304d2a79dc34214af8638c9a676b3909310d659898a43655354f190955388ca7a6959cb42a5a20fb191333d59a1636ff))))
(br 125
(k 6 9 0x4c48f8fd9dacc434869a30f9da4455842ade3e475fa9b13659933202989f283272b38fbfc2162c4fd8cced4e1fea74190b0246627cc7e36b74d80f647c66770f09b10eff8fc6d66cd)
(br 89
(br 141
(br 102
(k 7 11 0x2767fc8494a24225218591f2bdff2515e1ee762be0f3101ee76b7838852bc3291238889152719da4dfa15e4d98c555264fd553d88d2be8931cee1622490a343e912972a496a3e42a55ff1912a4d87fa5c43a549b8f89ed045aa6d2657c0425aff3e50213b57e168d98931588972529ea5602f5)
(br 122
(k 5 8 0x1ff3940a02952c443887256a258aa485a7625c9b9793158886ced2f3fd0ec1)
(k 7 12 0x2d4852a4fd4b44a89583a024b480c7c55e02856094121d6a2d457e028521aa98ea6c2a496a724b66290a7a971365b8f85a9833918460a42972a4d2484b12544a8613ec644c9364ac044ecba262952265b3d42bfc0eab52a6167f919434405272327a9888d214ad2a6764c89b23293afc2c2153654932ff908fd1530d3fd0eaf)))
(br 133
(k 7 11 0x101182bf0959c8b15492560bd47a9627c89fac6322be02cd10a91a5a194952d4a58d21f50ac1988af8bf25e76690ca264fa4aa15fe214499366311f98a02750fa2333f4aced9a152152673a854d2cf69b16a569528f152930bf3d9315153b3fc428e75f318ad3aa341947d99931a58855fa655f21)
(k 6 9 0xc14750141cfd1fa1530d4047e88eaa61a809ee42af25e5ad4d4ecf610a57c65faff00f73b49c6449c05fa24a809ee1e41c4b52a7b22dfecd)))
(br 85
(br 145
(k 7 10 0x112f74852743442e6295242d123a85a0286898cb52a47cbf7e87d11b85cc50d90a6c86a02436420fd36ac4484fd8090d4c4ca305213ea64232b14c5213ea757e13af94047ecf498891274fb210939f5fa20e7d20d3abf0fd4e8419b47d49ac5a2af)
(k 7 11 0x9dc34d149a4426280a16a63f5073e5269b1fa86a022449326c4e92254a0da2af15a4a8c12729121450e5286aa506214a90b12726b9d93668a452621421536c12a43e9f24a53183a46a6f52424a9a22628509598a4c49c853609398c844868649afc1f249ce49b8da42d157868a4426d822729b2733d48962631625492293122398893e5261a3393045fbe6870f1822963992a9198bddeb0b))
(br 73
(k 7 11 0x44cecd11315a95290a6c5888d9ef3b54bd491a4227254a1eb11eaf71f32153829e72b115f48e6296bdd216887ca62f703ea64f7215fabc3995e5f9363d5212430115f313a92548490c6457cc53227f194847a9218cbe406d8da435f538af5fcc676cd)
(k 7 9 0x7ca62752644c94ccd16a272af2d4f23e5012bf31046d7c9198ad59a6326266898b355f230fa7c92e2de624340d30d9db04f914b25d6a57c3dafd5f319983e91e86847a36af9898ca490d4c55e750fa4b5498e99a182b519aaf98a664721))))))))
(br 104
(br 85
(br 122
(br 135
(k 7 11 0xf31514ea5b073044453a31441e0691969350f340e5b411871160a2439873a19464b5e640cadbcd2e035a0cb2910f340d0e23e6297cc32b685a1d468960ce47992e20c8960860c2c519071b4ae220e21ccd6a509db152e27506c190aa4123390891ce872d8593928e36f9)
(k 7 11 0x60cad11089809529c9222a5062729d24488aa52642de62544e4f94885f79c2e5b1b079aa49196a4246c799524894b21b489507b1472b96aa69a4a42526b4a97f2d8388fce49ca832509d418833cd1247d3948cb49c92226c9d2468e27291a0c858303))
(br 97
(br 129
(k 7 9 0x1828d0d69109196a544889d4b41ee47394a9246093a5911a244489ed360f69d2bc799232d4aaa45663e23e7b13aa39183ea3435a45821ae0e791252471d244f22529ca353a2c29ca4a83a465a1227911f3d9e6871e648a8d8289)
(k 7 12 0x255529c844a8c7b919f21ec8760c7c514919f3394e88728c9520d520fba2855aca258311091232938a39ca74fa4b491ce4a94aabc888a32234b4e94b11f48d0730c643eab28e9e52a0959cc3cacc651108fc8d2b1d54bf42b491225471511d91a5609157c8e027984696415e594ec64609e4234ee4aaa61721))
(br 87
(br 129
(k 7 10 0xc141d232466089d83a0c2565a2947b90a530f12a4384853d3ec8e0241cc13ac9c52845672594e891a74f226c1acf68354d1425552838a925a998a85912a791064aaa44da66471d0f20c190965064a849a8c91a3a909e4fa4e52927241e532d12160a2a83d04d691)
(k 7 12 0x49d070771aebe0fa9d1392c6a6990f24d95335a44c62444893a6b41901163073e52626448be50151c6c8791d25a94c3e0e4846093a50e43278092723a950da1f63220cf2b10fa80895242771f63a2fd3d485313aa644752a41aa5fb230f948a421ce1e2429198891ce4a91239cc3c968a19e4a991c842fd3254c563b0b))
(br 82
(br 144
(k 6 7 0xcb48cf30cb79899246a98e848a4c549ce770b1229d93b24891274b2144650b28ecb532164399ad5303)
(k 7 11 0xa90f354a542a63a4051193a8c91828e4ec106b79a7a51aa65a50c7328d238f8bf28c4690ec113d42ce691946a988c3c4944aca65a21e518615fca5511222ccb53a283510a3a2ca511286799463cc914a8913ccd72d10e51941a8844a8c9596c75520d6a32fc2c9e68722221c6b246533b60c0c2b4549131d5190f1324ec757f15))
(br 77
(k 7 9 0xf24ad3afd23e1133188a2afb2628ac2c4e84acc43c8991e57f1d7e87e9f485cc643230f2444cb41854a25153e5264754b263210fd989f69591c6c2aa752b69a46d82274792451b918255122fd214c9522427b3cc8e3b03)
(k 7 11 0x1624b512fd0449cca34c5fa11254a8e2afb1524b642224a98ac2c3f5962749faa65af313a96c0c90a2a50427b399192341e83011462752d4a8c141cd72907d91983211218a88fce53d0fb2191c760625d3924703455210894acb480a0683c9d9691))))))
(br 125
(br 97
(k 7 11 0x1e447cf247deec11f2253034e89d122f78aab443d824a9154a5eea512a7b9153dd063dc1ee763a9e53608fca52d87a3219cad1ee8388cfc4192d7bc550ea91296093a4784e912c18082a50e94c442a5132d14d95889274f791c0cce2172d0cb1f06b2365303489150f29d5689fc3de6a3)
(k 7 11 0x27440d62fd2823daa531065518b125aa95bc543e51512e8ac755a10e21d471d54896a06a35ba442249d5490e45616112fd2444191ac11fa8ac756e9b14387a062c4bf276f71625f91b455467b9be464b4a48b12fe631585903206f728ca930443d039d8a98ecb44884b8ca878ec556e11a5f88728cbf968a98cc3de6a51e62a4c14e63e2dd962b432d06b12fe2aff))
(br 95
(br 121
(k 6 9 0xfd25d030cb197197e8831ec9325e420e72153bfc1fe9d40e42484a7182a387bd44a65a609198789d08535a8c4c92e21f3b3fd0a7b0b2609cc4ee167f8871fe934eb2e42a5)
(br 101
(k 6 9 0xf5042e2a874e87fa3b0348448c85cb63b154cabc4e926485154c89d7a850dfefd40c50dff154387ec6436ce44550e9d22a80a655eb11fe4b51509d49c84b212d81a763a11942c8602a5)
(k 7 10 0x2633903aa1663231333dbdc9ca3a15f3398c542be7202ca1532af10142a96424762a931362655e12d4cce44cc563a43deaa30fa4393b42d5e4b5154851d4054a1fe99242484ce2763a80a953624c2948909d91912998ec2d4703)))
(br 135
(br 97
(br 60
(k 6 10 0x489ac889ea2460679a2582a30752166b4890b1ac7b4e93b272754aabc1453b91a0e2729d7cab49d95e1ea753cc3dced061acf35188fa24a0a2241b050ea9)
(k 7 10 0x4ad3b428f54ea9c27622ad133b589506b3da769620e952448387c9ac7cbdcf69d0909ad22c19dabc3d6963d6560c1909ef439d8485eb4b1eb2b12d7b9833b35aa4129349112b30344b05465688527694c8d075392146445921958c12752135ca54a1ee7b2545187acccf6891ee8306791a0e3d4f6a709da0d82276f7839ad528d))
(k 7 10 0x14a578f50c1948f2af15b8e91f7ac0d6e15b4cabc56d128718216254889609e50ef585a8c4b516484a72a4b108754cb425c875496251c0e3a0d6970d63dc0c8ca422327b1ad2f3b52844a42a3272a72c443821cdb2d474f60e68ea767b90aa5eaf3))
(br 140
(k 7 11 0x2bc529217fc2c4554a1fa8a90eff589214555a2dd230fd4a8874ebfd5ecb15209d98c8498bf4276697ea5cad09735aa5fe1fe1494ecd6ff4bc854af3256568854c5e63cdfe1532b3cdfa1e6ff13a41d2354bf42bd3a54c5506c3)
(k 7 11 0x9b2161273b4a6062430379a9426e067e90332cf390bfc819fa1443ac0e4215af711f030a97bc1e7620ca2a5b071525692751c0e52c31ea3d56e6584890e4753621e76a90a0a7646d1f94a45ea2a4a991f51a463ab78185288f23a4adea6b54c0c1ad5307798f332c81a8c8ea6c659011331d8190140de6a515a58856a6321262b179bfe4697))))))
(br 96
(br 122
(br 95
(k 5 8 0x4e65b0f10b8088713aab9cc0c4e8348973ca948513a1ad4655c0c3c89d9cc3e42f3)
(br 85
(k 6 10 0x112549f29cc6c448a39e6721e64303080a5e0679b147ba074106293653923398585998b0b1471f0f32181cb4484c37c8c3449214e4f912e3cd0e41aa425aa32f90e88a258a2149d2a443a25670f)
(k 7 10 0x18a3fd671b0ea4d93959c0c9589eacc628eaa39cc2c9092159bcc1129740c112876287cce4f30b5183ca8c4b52751a9c86c85e62433b4ad8630c4e88754cec4f65a2a642f32364848da1e7617d3b0f932a1e1621d2179a5d670f)))
(br 98
(k 7 11 0x919e6a304bc8cbf06f91c9d461f68797f29798919298183bc8c90a53039dc3c8fa2225e070121e81bcd56a50194eb0b5190d79881adc28cf232c2c28c8794bce1e1470b10f94bcd7e252f31e685a8c3c85928c879e67952a2c206778790621f2979a3556af14640c1232195cb4b34b9032ccf35f9f6ff)
(br 128
(k 7 11 0x90abd6af301ce3f2152aac8d8f3939fefb11f7d9112be1ec3089618fb7facc1e54a46d0313190c8d561f23c96e631fe9923640c3cc6e9642d2390aac8da06875a8b730c81aac61852b0e96790ff3d9035b90361932a37da6c9190b90a4e8192115727157035282953155c8c196630b09991bcd5e085a5bcdfebf)
(br 134
(br 121
(k 6 8 0x2472130c43d1a5aabc619fe57a368784b96b3b90a9c90869215159892913252c8446a2b31578529337dc541ec6ba58990d68d9dc85febf)
(k 7 11 0x90b0c7f84ed32b328d5e112a326e06bf1fe14ef740d86fb05bbddf648cab579210fb4dbdd86830c322498a521e512b77d885a6499a06b70c64e676c35a84c92394c8494986f71ee90c44af25215e2cce529359130355851c8cc31219189c9648988aac9da22fb53a4455840ca55faacb39d8892a4194899da9d870f))
(br 68
(k 7 12 0x81a1e2447dce4a70ce48c0c54c3e22c31035592303dc7cea58bec81afdfe0f2519eefb1ee1673981aac153298fa0621d292ae230f61c9407baae232316a246f755c6c222a30c6f75b8bf3dd56fb018d7f15338b51eeab48c2d362fc5fa8c5facc2fc48a8e2afb7f88728c9ca2a53bdd863f45f840a8cbf96c55e731)
(k 7 10 0x2172115e8fbf4246997e8f78392185aac47cb1136f78abec3ec42883d2d5ef38a8b49e6851e6af15f1585afc1ff1543df6618ab1391ee9b8abec61c3e3e216ab22a13233ce616bf21661c3d5e186fb1212caac162599cacc938859664dce5febf818c3186599371f0ff7d9867709b5597e878c394c0ce325))))))
(br 124
(br 72
(br 101
(k 6 9 0xfb0faaf1157f9f6ad08695af74867648485bde6246deaab0a54399a335ee1ee5986844a1caf90ecd1233fccb218089ca2a90bfd5ab5)
(k 7 11 0xff0895a9470b30c4049dbd64230deeab10f4c50166bec454fa4b8931eec31ee61c3433637015a87bc2c4c5ef2310d4055e13dea3d64210b317bc6d561e461a8c80b35f69b087a8e1649c0c641ce52128e36f555888a3e7922d0b0f33b2427b90b43a76b524648676ab619292728ac7c4e51561c45f6ad))
(br 84
(k 7 10 0xf7618fb66a0c2a227632c3276cd59c3c7d986668cd3a91b10efb1eec3232cd4189eb0c277419689dd0632cd87a242ac8c89bc452155a0e36242c323219b3b8da5a0833b90ace1ef5083559f62469daac24d56af1114855628e16f587b147d8b3578b5246a323648e42b31158f8d2fb7f821d6651c6c28e170f7a83d4f65194b03dc853b3b41c3cb52228abed86ad)
(br 76
(k 7 13 0x7d10f46642ad1567d8932ac5facc62956465672187a9428c90879242a5136af80c8d567dc9c48616418246f755a1486ad45a89b5583ec2d7eaf9c897ad42fc32a6d6b2180cc404990a838dacc8ab2e322cc7927248602a39189092180a6c2031b43acc80a2a232ad40642cb5a859a1c8aa8df645459946499392b62b0b3ec308ad8ab2d7eff21e46c4857f0b98885c3e32cd)
(br 68
(k 7 11 0x66936b522a830a32cd7e4c4f54198a10e66c6d0d5ace45587924cab17e43ace761662ddf685c659a04ece6230b7a8cd1e47aa74b561c3c2ccab43d3a1e4a6c64328f25fa959a13649c59bfd0f1b21e2cc4d90e9313606b4143b2e36cd5ac04619ea5a8ff0f75ab0e2aad)
(k 7 12 0x2cc24e1eaf03d506c35390124c87a8c51bed7e17e87a327d0bf57986485197f99b011218ca5a4ee1ef559a74908bf4383d616438879daccc387a94439860bf5790b669217f9875f1968780ad4529ea49c5f9f6ff07934b0c30e1e5fbd53a42cff30d6aad)))))
(br 128
(br 76
(br 127
(k 6 9 0x9cc649cbec43ad47999632d6a0751cd66b55243c859434b35ab2e463cc7d47c2d6169193d8dace3321)
(br 147
(k 7 11 0x1035f8cb8ccbc41c9d81a3632d03a3aac24c9b818b514a3dc859628cbf2d426cbf2555e26cad48ce481832afc9557bf41f4f2294659f53a0facb0f29526d5f2155c8c6584a95efd0579947991891a963321558fd7d8af12390b2d6af3)
(k 7 11 0x13910eb504e86557c8d565f83ba7acb2ac59c2c5999624ccb4d84d93c6557c8d6b212362d455a6e3e06526d565fc8d5efd0fb2fc2fe46b5818f308195e85524ca14f9ac0d493c859c0ccb19681a6c4d97e5682b9274932abd6b239084ae9257bcd0315e0ab4dcd607232ae81bedfb1d)))
(br 68
(br 90
(br 102
(k 6 10 0x1033918632c59c6dfe8592343c8ea470309cbfd664e5371baf98c5992342d965384f63b0316f1b4d9d426e3e46d0b49826df71d46e061f71d1fb190b37fa171b65a1c1f67eb2c59c0e3a4e636f3)
(k 7 12 0xb4c0c1e41ad96b155c9ca2a96878b3246cb2acf37e8b324cf32ae062aca4bce4ea511b40d6e091c9cf25f9d52640c939e5569b0fb4d962ff09d09c9d5367981b0c23b2b65927475f6475e6878b31671f0ff59a4c8ea5e858933ecb37fb2e362d23c93a8dc9c3ca365dd697dc760687))
(br 102
(k 7 11 0x1e6b111b5b96632c8f8ff21d671b41c6461891a169759c3c93a36a48ff21c5354659936b721ec38f91b1163c946b1236b7658b3166c3043994798eade06fb19681a6220621d9679a95f643c3cd23a0c0d66bf)
(k 7 11 0x56491504488ad3cbec8d9f62fc61bed3b03081a755615955a75ea0f29d61c3c1fe3cd6230e06fb065c8e4e7a8919e606ab1ea61c3d22206fb1870f2fc3ed0e5f96e3d5563d47dc0d86790c33cc28aadeb194ece440d561e72725d03588b720698a4eab4d840d6e79bec81a462071d79afc8fa3a938f227479a4aad4afd)))
(br 88
(br 140
(k 6 8 0x52a9c21cf37fce4196a5798cb2cc5254af37f859b2ca3bcdeb211e621c79c9e3a48c93bcd5efd21648df62428524cf5598a527449ad49093a8311e499e596cd)
(k 7 11 0x42c90afc66bec13a5ab3606334f32ac206594eafc22d4ab590d247990329cad32d5612379ad49192379afc1b4659889d12365a44b2ab57820d3acb2cc7da1c2d636f37f85ac2cfb27ab329a4e96acb66ce4529fe79a1e3fdf62069120e4ba42f5558579eb0f3ec23b2341d5e7aaad8a3fc5581ee66f31e6558f72349abc90bd4a55f8f51232720e52d4ab515e4392652afc66a4efb0f37f93966c8d9679))
(br 148
(k 6 8 0xaf81891abc1ad4a47d5a7961c3c5b852c0d86fb0ad939ea2b456c0d0fa290343d231365699619727919e642ab)
(k 7 10 0x21cf325c5299afb246246c32b4b77d83eccb43ab52e24266c8c56a5d6a29c48d967aab48195e7aa54919279f96557391e61e65bc6c5bc0df6216af10b43ab45286b5792341d5ac3878cb2bc9341c81a4e90a956a40cf520e52d598da429b090da6067aab47a890c8c88a82a3da4798a5a3a0f5993b2d5679)))))
(br 88
(br 140
(br 121
(k 7 11 0x972ccfd1525a8971e6428a83e916932624b88325d4e59cec3493a4ab2dfaff0b5a88972d6427e87eafcee2fd0a25c938859dad47e93b90a2abf49847ad44eede22e9693bf45f96b1565a943691627721418a54545291e65659150a548e428a9237e9f57e4c48343c4794b21087ced1b41836cc556fd4aabc2ce1e5482a5064bced4114a3cbfc4b89da555251c9dd254142c3642f5)
(br 85
(k 5 8 0x42c65bf491898a0d0b0837ec8d2a0fd4aa0d96af0b387a42f5)
(br 101
(k 7 9 0x7fa0c95ad48589d9a5ff3914a4c4a5859ea48cb30932c95aa57fc849d93b4754a10e83578bf0d29d8b343a0dfefd15a5784e932832b5ff150ff4c87f9fa89499f63ec43859c6d264e932ff08949bf506cd)
(k 7 9 0xa595c8495c543d8b5529398e93b669eb0f0837f8ff336163d4ff1eb0b56a8c46c8aa94cd918ad518fd3fccd41bec7e915276bf528fd0932146941c6dfe1531b0214a941cee1f217a90f13b87bec3ee3e7a84990afd14e3f5264e9531b9da0d9ab3))))
(br 136
(br 85
(k 6 12 0x5918a2cc594aaa4569e45a8f28914e2a52a1e55a32c87a3681d8c6597c4c6d29ccec2b62a4c50d8da068744881a5440c9cc8cb2ad21a8993a4441cf241cb354bd44e9225f836aa58a2a52aaf)
(k 7 13 0x46d0b32c8a8894e646fb0b5b186291256c6ccb1155bbec518972d6c70b8ea94f50bf85a46af0f740ca57d8bf112b565854c3ca559844ad45792b52afc44881a458a1e490952b37ac3d273b2168188d88985c74f5598a510648a256a256cb0b3878898ac2c44a1a2959659c0d7e2073b143af9391670f456163dd039dc75f687))
(br 90
(k 5 6 0x4894a57bcc818ff2bca579afc24dfe57922244f3126459654acb)
(br 95
(k 7 10 0x4c50d3d47f885cc55e274fb390919f6068590b490af9c84c5e6af196ff4c9945592f48c91bfd96262a4c76164547aacc2b5fe7aa5ca5818a5262af3fcf579da5411fe8590d3d5e622c930f662abe46434ff3d52e21e95a16435e693079a1e0686b2d4a79)
(k 7 11 0xa533440d8a91206ad2625689186bcc7a923818236a99dbd56627b3b21a872bccd0a959bd5e640c85a062b5e691294cd23681854ace7679bd52e2061edeaf3085a952651b14f30f0b2255523c90d06586b2c5499681a549392349d96ad488799222c9f41de46951521498ec8cf2c557859aa4629e5eaab)))))
(br 84
(br 140
(br 121
(k 7 10 0x12e6b3d4c31eaa311225eff389512730f7aacc3d44395e23cb30f243a5deb0fa8a2aad1ea619fa21c7eb0cafa0a5424ead3d8690d2835987b276b36189dc344ecd257ab41a52e950af1a676b37f93b24e7f88d25e76955288f2770d2949ca363fe5e0f6a59dacdeb21)
(br 86
(k 6 9 0x1214547f936fb08ac7dfe21d0b7aa8c5791b23657c85fe0de3d88143c6deab303dabc791ea9dcfe723ed0713ab3a88a321e2a48d0b07b86cec3d846c2c46ced67592760f73b59bd642c3)
(br 89
(k 7 11 0x30ccd3d421d2a41c9dbf4fb6191b7f80a2af7ecec7fc6c34bed9a3fc4e6227fc6dea830a333495919237dc744a90e908875a835a14935589511285a1e3a42d5e1267110e8909cc7df68587b9da55862bc19d1b309133b48485a3e4986924e767166855c2c4a99a1067b14f1b90cedeb0f)
(br 77
(k 6 11 0xfb12e5591510ecd7dcac48c6191150646fb7ec74034a54cd91a0efd21b156187aaae3623723455f683)
(k 7 11 0x2bc38b34a30389ed9afb09d225063d466a251ac30b3bd490b34a58785bbd4cd23eff1fe7a91f66c2d4642ccd3fc7f94166a0df620e8342d23049cee1ea50fb7ec7443c838dbd5562ac3edfa2ae42591419f85596e519e54a3ed4d0a79f964f64ee0f0f16e9190d48c1eb113ed3a513d81ed0d87ced3383a0d8695)))))
(br 136
(br 85
(k 7 13 0x20ec31ee46cf741e7a89103838a3a3b2191c34f518627a898e81648943c6deab312115e41e764b64b0f5290313635906af15e818af9083da0f3b7b86b96b0c9692386c9d2227e3debb0d206878fd43cf74864696d848694f07985cf52b9f93d0f76194a20c735794c9b91a0e598e8a1a0e46d670f7aa542267e42d1b59841e3a9557844c744a86d1c50e44c3d4a23695c3deac5)
(br 125
(k 6 10 0x14a2469b081a252a40c837bcecf65b93b29515096c3e169dacd0f1d0794495a15a7b234834a89b1069523a489068923aad7b84d9c4518f289106950717bab652244ad11d56c545691d44acd0ec3)
(k 7 11 0x224f5087a942952ec5498870ad43ad537030878e862c3e76234797a85691243a5cf55188695ab54dc2c21c48d5a8d5788710b43a5c2373d4388756ad63a21c3d846c7d0f3b1392729ec6d2546c2deab312a1674b56a562547bab67608759bd421d66892969590e1e47aa0e769512b9488715547cf27b0f7a1a3e832ce76ad87843a24598f74d92b454b343ab56ac3)))
(br 135
(br 122
(k 6 7 0x254b355c6c2ccf60f6b355d1c2b67b9f8b3a189fab67b1564e51ab3a3bcc468f2798f330c62aad4a3cd2e23d431e6a706b46841419ed673b)
(k 7 12 0xf330cb3049b0d670d0932767b81a162868fa955659850d5e8d11d3d94a796184ad4ac321679b364a16681c743cd1b49a062ccab9da940f2a555966af0ab57b0e1a950970f24b9ecb30f7038e8869ec46acd5e2bc4191b152cc8fa061613094e8d579ed86ad14a59885a44b310b3ca952628295a9556c5))
(br 85
(k 6 10 0x10314af52064763691c34869eab309147452c96061233b476160b49646b96a94b37a91d3cc246768ed044ee3b2386a548595e48d0b247032072b5284bc0deac5)
(k 7 11 0x3ce1a9520628c34acdfe21a7b1fea2acd5e2bd0321a81ca53b61ab4314b37f88ea549d8bbcadfec50b37f8b39dbd60623a9523ac58588e9fe950b381bd5e60b381ab481820c7751cadfec50934884fceeff7993b5263b0d91a5c30d1d599474753610343a6c7facc455360ea9b59b0d5ab5)))))
(k 0 0 0x0))))))))
(br 102
(br 101
(br 128
(br 125
(k 7 12 0x4b89da2d6e51d0f3305512e5b848ae50e8b99c7421d4610f3b3ccb74bc7c51c5c27652461c650e8ba857e0878ca8424d165189ea92f34b9393fc9143a256a13a3ca4c0af1718c44bcd1e8b0ff45d0ea358824d7ea110ea322e79a5d7327027512c313ab709d44a1e3b031265885aa4d174b8b106d5192eb92cc194895a966f91671713f3e54659bfd0e27445a9459a5c489164bbe56f1b)
(br 95
(k 7 10 0xa32d499a4652c4ec8e4e276062c92798a2452d338b88d91898a6c2468b99a7c40a8c9393844c752381ae428e2cc66564ce2e2525991899a1c21d8729035abd873b07b99c5cb4a328ba53239392325e9294991c1e0612e694a425c4595e4b994d294c8c9f8459a459a6c6642a1)
(br 90
(br 140
(k 6 8 0x23cb312646ae4368e226c9323cf24495515e55516a52cac46192648cc643a3628e8745c43cec597ea42a1)
(k 7 11 0x4bc9c9393f81a243cd2e81c7c224b94b8a32bcb37f8790da5992eb90ee89438895b85c9129717244a1cb77cc6c4e4f9439393e4419673b3fe3612eb90d6892cc7c83f52e8959ce62e2bc3289748be6434b0a49723ca6c8ba264e49c4da4e2860ef33f83cac4908f2a11395051ab957846d27498fd40a2444be41b51a1faf340ae52f23))
(br 140
(k 7 13 0xb72cc5989f06daac6c4f966fd46ae420e6d165fa28c2cabcb790ac44f90e2d8319273b48cfe5197222f3348d5e0872cabd868d89dabcb31860ff3b5994957965fa30caf13bacacc8d9466193f4ed6630d3f57d3642a1)
(k 7 13 0x112b32bc24e8b107458cf1b4f92706d3d8571fd3f330aefd57ae449d160f38184785b48516484fef393d256241d660934899c15e4e9586f4da0e8b28c81a4e4a60e7f5c879c852945c7e8f34a643472424a64e3f5334862e9b2920cb5d94c1d5ea1090d244fca542112a15992945c3695540bcc49c6c144da2731723af340bf57297)))))
(br 124
(k 7 13 0x90a5a9746d6622e4bc8d5e15f215fa54b516e12e9cc6d662667e88351c64fb146bf5289c91b16e43bf657315aa243fd15518bf2664849791a7d5e1ef315aa64236fb5b96a911462d5ee146bf0f74793624c408c28751ad449a5e562871546d3e0678da7c27e66519264551b91a5c8abec24d364bad522b9)
(br 92
(br 140
(k 6 9 0x12f3f2bc28450a8dfe28df612b50d24589b42dc61989274fc49cad42957e99c28cda41cfb2627dc6d2a7524e8d81ec7f0b67999a8494a36b383899897184794aa85fa9f)
(k 7 11 0x972d4bf41cfb266499075096a1270b5f9f6f707521c96c5e6624d177b91d4b6162dd1721628e2e890a38bafdf612efb79c545b8fba3821d6b1b9d84bbede625caf08d4fc6e46fd26220683a7d2248cf31fa83a452e20e6120e7bcc57e22e45cf39b89f3cd2b91bf44553e79a47031334f8b340cf39b89f1ec6f2067f91c1d4329))
(br 88
(k 7 10 0x4c8f34ac2966e9188b19caf79c0e92a1112509462855e4cc939fcaf2c847c8c46d129310b44a8c93a56a13391b41c2cbf53e1fe8b28c7fa16af15e27691abdff2114657bf41b6169b852bfcfd1fe8b14aaf5b89a8db5583c6d0719)
(k 7 11 0x3f44cd66578ff8dc1c22d6a5987fa0e7eb0c2c9ec4a88a9ff213f4b28757d1c24e8b7e89321cff42d6a3fc6188b2cbf57f2b0af4a8b21642cafcc37d92330e0e55d272773f17e21d5e950614587b2668757965fb1d23624e90c8d5e46c2d9666189905ba9ca51757cce0e49c2c2aaa92599992ebf236b30a6c864651d5f4a51799abdfa9f)))))
(br 89
(br 100
(br 129
(br 128
(k 7 10 0xa12248d0fe3392f4ee0e21e3fd050e8111610e731fea29507b0f64999c4292ab79d93b26c7b0c34104f1fc4499e7697bed0f1d12a25e9dd5d7e19c872dc7ecdd372109b4488da7c448af2ca6d1a2347b4dc4499c2e8852ca9290a1c91a362bc7f21e7646c35abcf7075091b23a90a2d2b29)
(k 7 11 0x16e18230a1cb78fa272d16e0fda4a844095530ae50f1d2762bc7f9b96e0dca943c3093f7d9fd0f25067798bf09a7e9950e10e5b9945092abf09b2556f1392c844492a7a84f985723cc7b07f979e63da77370f61bde6670de46d3e0d6af1fcf7070674d96d5f955495493291b7a91b266358ff3b83a1d4329))
(br 141
(br 87
(k 7 10 0x262f50599ec044f48180ad436902a90ffa0a4214f0b41e620a720c84618c840cc5ea0c2515f226e427d13d53966028d10e4b8c224c49a7e020871ed4e49c051a28235a7c9b0f633a4d02b90f64f87b1fe875c88722e8d2b8831728710e16cf68d5387320e7b22e83a7c485fe87a1cc2a1)
(br 75
(br 127
(k 5 8 0x20e44c949cbd4588d2428fd509014851a23e6d5cc644650a2328547cf5218a09c4814865b3d)
(br 83
(k 5 6 0xa788d9d8712262e6325a7a844bd4a1859bc40444ac4a11c67693)
(k 7 13 0x1253d5190f5202939faa73d12143e7b63202909fa9b07aac4a149a174f036c7d0e27a8c9ad0b5b88cac501285273b2a62029b09a35bd494a0298a24c627a7a9131718d534f8f93d43191fa9a77015b8f54c44a5214da7b0179892a7b0127b210ea31a77198589dc648949d5c0e250c64226773d7e8a110e8ca4d1f4f49e9249e92650d460341)))
(br 83
(k 6 9 0xa913b4a84ee32711d526272895a99c4a860a2490a565a18289202957a8892544bd3b5c9197da1d42732329e93d968899fa710e244ac5261317da249093b7ec65422969190745202609b5ea8b)
(k 7 10 0x1cc509268b126405e624d0f9d93c20d0f9988b799ec498b527afd43e762a4a122de74112125a7aa2d2a1cd42ff2028ca7a7a8f5225161ea731ea8b13d3d50160a15361017d9219e99c4f6a21f7312893b1369d96e021a53d90a2d2a2821ff3d90a5458bd552b7117429532bf1f24c42ad4ce214408c2f51013fc94bd62e48d5383a84e69f))))
(br 135
(br 125
(k 5 8 0x9289da1e333f0895389dc052a475252771940526495010739a935535759dc65426724ac1)
(br 133
(k 6 10 0xa70a18b8389432d3054e7f03998c8ca4280cfd2a1619fc654224279d3c9fced26672764b43989667306ae4b4c10e6405213acfd6e79a5c29d1a3cd2e3e5211219dc0526af)
(br 157
(k 7 12 0x29cf30e6b723e87095284fe2354e1eaf34b861a855e6b20225de610746a9d865b96c4396e538fe1fca910729ce629cb6952865a10280a541fc8aa1338a72858210146a9c80a32a1579ec3cd2e13d465fb630f53692c7b16e227191133dab96cce0abbe502b94055e93)
(k 6 8 0x14712933adc3d54e4b8ce2bc673dc8c9486725caf9e9417abcc6084fc4c2db0e3e1e667305420fe3cd2f632473f14248d2ec17a9070a746942c313e3dc8c4852950bcd5f4b))))
(br 126
(k 7 10 0x136465265530424699c6416e9dc667f134985fc4c918a71f6879dc6443a2f3350a2c3063e19d422773f499e69711a548a2102b523e79a2e58e468d809231f4899014e646815c827749428cb1d2472922679a03212462467b998539ec3d8fe8d9dc6542af)
(k 7 9 0x13115f130ababe271913d12350c651608b9ea54a1998236271917e0f7138c89dc95e6a157bfc2862e1f489a7e950bf26b199fa8516262c125a4667e9514b18e4a8ca852e14e8d4941ed1b1911a9287b11b578ca855f0b09b2a8a1608499367d27649a545f94d2fe7ea14586723d2f12fa592f9f89b09b3dabc2ca5bcd2e4f42173d26902b509ec8d4e21679cf49b3ea341e68d5f84d4da855f01)))))
(br 128
(br 135
(br 157
(k 7 11 0x5c9f32346c25c2052eb9305ea5f820c8d5b94f1f16e53a871b44ce42fd422c67227a8d2d446b05f32111a6091241d43290ce9f93a2dc8727a978d83f95e9511243a5c57a4d7219c9d112975888dd548395e90d354319)
(k 7 11 0x1291417a8f7230a09bc29cde45ca7172af3dbd64613a33a244655e4a4cea1142c161d2c469290b939adea60a79cbd6462249ebd62f1b042d8ca3a1d6e4949cc7d868bbec5c823582f92e67a5f88fce52544892a7289243030975c89744a4c4fe32a117e234a18cabeb20a725e473d4946097e224814b88146ce5eb0b))
(br 129
(k 7 10 0x3dca4f34dc5a67a3069294c1ca69e63d652524a4ca60e243292e494a244ee53079ba842264a284b906746d0e2888750a263afb11a475210878ed249b90e48c43cee0f2950811b3d83c8c52ed2a284ada60f252831d44afc41d1b20e2374143c751241d1b0fb43c7572b5)
(br 141
(br 80
(k 6 8 0x15140ae494bd426e91cc57294c1c3ecb294a245a8ff4ecb227c9489327e9a1ee777b4a93b5364319)
(k 7 11 0x93a0a24f9102a0ae41e642926979d8890aace53d4bae5ea3044994eb957a3416e53cecf5418429ea9510afd4b89ec84975889f14e49a2c4994eaf11a3e4fa0d6511a52a1bc8727cda975cc648c8891728c89750512b7232ff14614546a82894bbce3e136671129749bec24c3aabc4f55e49a05721fe5394143c7c21d2e21ca733a4d12b5))
(k 7 9 0xb113d60a3421434a3582bf2d4459464bc6448e527a8f342d235f899a770b27e4fe460f6af9dd3632a102770799c654215f17798930a75193f3052f1f12e306669fa84092534b3195087d12e8113f3da3572af9185cccd1704a902b94d89fcc53944c7c2dd0a4fd262156227e935c833cec590b34950c65f6fd))))
(br 124
(br 135
(k 7 10 0x104df2d216af1638fa769690b57a0423e9dd04ce5065a892763ed1f0cf3b23e49a771ba08512362be826122458d3b8fa5a42d3b499c5531913b4b8b1c7d3b22aaf4093b46d2d06725e7693236afa083e902970fe4ed2e57a3582b90ce185722343dc8d1b4ee4225b4122e89a768dc85022749aa5abf23685a5d82f5)
(k 7 12 0x60a7cfb2730b14b1823062b232330b3ee3e3ec3a9070b969eaa3119909237a8216bf90a5a95226f540982046c8d3f155cabc578af919f65a895224f54b840a54893d41559da5a7154c65061fc9716a812e47ab053f331ea504713d5526087da5429d6a893d6724c42d62e7aa04c115e4b8a0a62815aae53f1b))
(br 92
(br 140
(k 6 9 0x24c45a84af050c8dfa7da36671525784b5f6518d9d42bdfa2be2607b57bf6662c42d8c29a9073fee2a18da7c25e7642c4bced26276933d68225d622369f45c19d2643cec236879fc2d430f)
(k 7 10 0x12e2be1e1031f25b497dc542d60e7d84fa842d49796c2cf310e16c933a8a18b88b142a323e9779bee2a11b4fad416f331271b8ebec8e91f4fc8c918977dbcdfb3126227d820c17ea2af34b8f3184087819e6a946b061e41d031078d87319c7f81a7c8184bc8dfaf326e15ef3067438673dceec208724ccef3a787b83c3d4329))
(br 96
(k 7 10 0x3f4bf0b2fb20e7da069c93e42d394a61f2503cd7f031530f9488593b45df73943e4a22a7e8973f5e6fb21622f3912ef37dcb66289272526421131b41c9cc2e5a2263ce07215f879a764baa4538be2757e2169d9e6a92252f3987bd42668da7c1f75728e2a46dfaf344861c3cf313e0fe4b97e6979d247aaa64240c61c1c46e0e11347556069f20e4dd3b55606f30a9aac3e52a1)
(br 88
(k 7 11 0xa97ac3c3cdea10e79c0e92a123e21c9f508833fc11651a849dce5070b9088311242a5ca17e85490b3fd3b9ca0c4ba7e363ed0b11b7da16930877d89ca1e171f236a3a2e21d4f85a84a396e4cd3f85a36f50548a922526670f69d4188b8f6499fc875088da4c12d12b706533a36874bcee1f19)
(br 84
(br 140
(br 80
(k 6 8 0xf653c2d070874a883a373b46bf4216a39f887998469ed5f4713f4a9331264393348d3b3dcfcbb1d09da9d173d88d1ec7da521ee76a7618a725c6749833cec28d4d9fc2c4eccefb46d0f0f)
(k 7 9 0x3d47d843abdfa24caf87887a4d13411fe858afa390b4b83dc2c8dbfd068791b44c9dc3deb2113f8e849cfc3d8d225d273311fa0c6d062164b5f620c9725afb9dd844ed6e6196c42d3b1bcce2d90b1fb3b4ba4e1e71))
(k 6 9 0x14f8789723611b0b57c3e7a9502e85d92bcd36a109779881d1c8188d8b92ef3918c31ec19cf6f314e3a9e723237170b229c8221cb729d06508f34bcee1ef5))
(br 135
(k 7 11 0x19d074f8a399d87130c33389d186672bcf60af19ca73d8af19cd6c383cec5366a948879dc6c2747321c9699d860e6439ec4990e679d9350de438f72d8bbec4e8e60c287096a75784753a7f25c5291a29cf6afab91722e7b25a9fa1d462d3374ec0619fa1cb21cd2b2d13f3d9261ccaf24cc33196143cd418c87ac8939dc84ce12dafa76a725c51a1e370b)
(k 7 10 0x25469164518c214687468d210e8d1a4614a843984b31b2522bd0e3fc29d161ed5e1448751c2e43472ae9fa664cd3f4a93324630e7630cfcb31d0aba9713578fd06b1855f079988d1fa2d54e4b93383d4e369f)))))))))
(br 97
(br 80
(br 140
(br 135
(k 7 11 0x51c5795c998fba3a1c7d8671f6739da9c2149315d7e4eca310a671cd4e51d3b57d344389d5393e16939a9c33d34b250433a9d4d54a2453885c847da1629e76593382c9ec2427b2c8794acec428cf0b57a9450552039cd4c6a726aa0a1df614ea69442254e6312d339468785c549aa6620ca714e730b254abc2a50e20d5e17473152895396c2d51e43873538548b359579ae7707)
(k 7 13 0x12b3bbfc41c2e421267715c8729a5ac4d230872b94b48cce649073b7e84795c8720255d3f079984ed4a91c044f8a215cbf3d81653f4d52bf49192927e665445ac06770793a2c224f51f685d5c10f157d8877ed251d3392748602a307b93a024d4359473dca60e1aca3a0e8b106505354a47ea434d649ee261ac8b0a23dd3480a2a7eca64616a91c9c20d4a14e8348cf6fd0d61ae4f079d88728d5745616af))
(br 128
(k 7 10 0x11f14648d5f1d1235194b1ff370f67ac8d5f21077578fb1372fd5ea51124dc8e3a48c918b635cec4ed299b92991a2e0f2705f9f71d4487922caf0fb8ea426752929485821925126e33a4f2991899afc4595f3727664c7453549576532383c0c2c8f248d074e85960891d2c3394e43c2d5e304c99089515e5915e165121ed7f4b15e608aaa545983cec41cf229a593392160cae530f)
(br 100
(k 7 13 0x24e49d5e30407e7b8ecedef13113968af929571ee3b03021ca79f9cc4099ca90f6af3064b0f04eeaf1315e5382d9231d9dc1def3115719c358cf2313ec105b5395e4c5695f9edee1333d9faaf2461ac2da1c5397e7b9dbde0e11ac110f071ec9189b21e0ebf20e48cf6af8183da74c108d3dabe1f2915e6094d3cdfe10e579ec1dd5ec181857c0c85a06c192a6321)
(k 7 9 0x1e6ff2464acf33dc0c81a1e40d0f8ac9451e1e4a646f522a3dc7d90e79c55120a387bd4959e74910e7993a25687c951aa99089385b57a4649cf72be6f07155489377992324293cdd3f032969da564f895a1c4aeaa8d54c3e52c1))))
(br 100
(br 83
(k 7 12 0x306033b23a52632fb1211231ee4f014e92124648e4e90c051aaf107968949f291305121228941caf15ec1928549c47cc8632274c1090a74c19d9a49310711f232c92346abe0250501305eb0f182488731fc47e3a7ca0e914a92313a4a9123ec1b51d226ae8396d23132468ec2e6244c98c2deaf7)
(k 7 10 0x277014ec3c41c898093f0310b98bdc4647ba061ee9387d04e20d72d1f31f4952244d3f10b45cf445a3f1990aa44a9122627d2067b916952253a3dc484d624b21217313ea755ebf10e2156e3f4fe113012a64e1234a907112c15bc94f513a44921608895ac06069b))
(br 96
(k 6 8 0x12d2be4a19c226765b2be023e489272a97ac3c519397ba0649d038080c66544c943dcb2455133111f87c054efb)
(br 84
(k 6 9 0x24249ce31911208d90c3dea23449d0f7da242743d9f2fb879c632a703cca4a09eb2d879433d44e891a355f0f9092107f9995e8311d28e4efb14d7a8379ae5a5055e3e63e7dc3e3295)
(k 7 12 0x29c81bec83ad42dcf227694c8d0753c3c8c8b18694ea9c4ea8df613b3b4c451bed7e26d6a14afb1462949d7dafc918a311e7da6e3ab5818276a57dafc0b71f3d53aa787a2408f41cf2af3ed2a3d49521e80a957e5a880946fb16e1f7411194ec054f0f0809fc98a3280a8e4e22685cf489a17317b93b4b5194061ebf131405461ef3140536b5448a70f3010a79384aa9c95a3f0187bec80ad522f9)))))
(br 95
(br 121
(br 100
(k 6 8 0x103085c852e125838c190a6e0649492ca52125290a4e1ea11014e92621e7d24c5c898c84fa991254a61e2630b057abc4e42a13d8fd0b23e91345d2350c8536af)
(br 92
(k 6 11 0x89a2ea32261ee2e91abc4c5424c52624c3b8fa40a85464a4a5cc55f150932bc51b04045ae8b21e52b5b15e3c9833b3da86530f09f24c878e8af0d63ba8c5791541cf260a6e5303)
(k 7 10 0x7da8c274d7030af4fe3a4949193b83c760613a57ca4518af3d9a642a1242252909ae060b210b98a64fa7b096a64b22647f3ea6d5e2bc4b6628908981c04f5518ab83da8c9915e598acc445dfa2464fa6e0687ca47aa9225c7734899165361a48d0ee9951c8542c1)))
(br 125
(br 128
(k 7 11 0xc6a11ecff0f73b142214a145c8c284757f85b2762ea32463fd23a488b9d85291349112ff48c45cee3a9312612749a2449c99a1e5ea1a4848d272712650cce3a2848b142a38bbf45b90b2673b49c3c48c438ce2dc8744a963b03)
(k 7 11 0x49cfd13255cf6a31334596424ca4c8e4f1d07b8b83dced270f08b2565a4989399d0f5090b0ce3f516518f78ea840eaf78ea4e62b914622e5bc565643c205463bc5672c12565c88aa4689a2c4b4eaa324e4e0e29aa4e1ef92062069b5b860c4c319ee87cec7b9273f5169353891c7489a0687c948b9577bcc448cfe22dfa87c6542c9))
(br 129
(br 128
(k 6 9 0x1728b13a4f91d4d96428d07949278e89b24e76044a8e532713f079189b294a3859ac85a4648e0e07f43cbc90a16485279199c2064a4952991c1d365188ea4690cbc44a8d26a1)
(k 7 10 0x24c9f0a322d3e611154988b4fa843e93e4c9ea43c9f5082432b43e7687087a254622536b70a3a1889a2d551ad721cc792148b50a7e52c11232be82909421729f23a91a846092350ca41ad2350c851648cc11230854fc1d4216e7d1134fa46a160ca44bd2350c8536c9))
(br 133
(k 7 10 0x143211825c9421924c99c509ee42af0c157942202c115ec90b245c9764a86433320e5b848deb39609f2f714232464a8642192325432145901326662e5013255e102f92322bd932111990a8435943018791d15e2771d98b24409721d4c998be5ee930af60898abc22f3140cb57250896a550115e4aa64c1202a1908f52e47a95f0115e205eac12023d42269b2d8ca861ea3)
(k 7 9 0x6743c0ce7b50a5298ae4988ffa49125c8ff43d427ab046089f43d262e451d0f3d9f55e48491c3deaf9182484c915e7ab04fa102af1264755eb915ec910a3255ec1988a389f3264e4862efd17264a523249f8cc1c27c679887b2529f60bdd429b)))))
(br 125
(br 92
(k 7 10 0x13311999cb5031ee4b83cc6c244758a9ef332da069b10e4484ac0531b18631d431a244c4da244c6878d9822544a9d49196a06a321e8d82a61f1912a46d17014488b089459471b3de6222ca98a9190c7014b83190f1b43df293)
(br 74
(k 6 10 0x8d91f87d0441851cb5399892d4892d08396a461ef924a43e3243df22268b47caba4cf798b244cd1228c2449741841d35471f0a344a4e361f244a4ca387822ca3ac91db4a260701)
(k 7 13 0x7cc047ca3280a5aa4a76891f23e44c5228964a02930894c592126897c8c92c63224e028b089809f227701609193e50149c3c9293b4493164bdc20c8958889245f20ca8960889304244898dbe602a306d165fa47e3610a8922b396088cc6df21313e63e49c6d036488fccc24d126488a47cb212263122937cc6c8ec0e029b)))
(br 129
(k 6 8 0xf3010448f69394ae480ad480941485012251613e89112935c925484404fa2463e890794cc929f60307169484fa47dea4a52180b0536c9)
(br 133
(k 7 11 0x2c6371913b8d9eec924210f1958889809f264c3c54921404f9878f743c7ba1f3b64a54809012452e649193e50187ae42a4448f541ac6320878cac4f94043e5eac1878f911f54c647c88980c3d2a23f0f12b2d5ca8c5c82465b3120e448b27cc056a4049891f80ae44049c8f2838da42b18c84b89798ccc44cfaaf13155460a42593989092331262909d50649c6d929b)
(k 7 11 0x1eaf94041f28980ad43e5ea112f980890be444c052b0f26229a5352b1f8083fcd64863e955486d20c9b58c6447cf5aa91fa091f3d6322465ab911b484912a52a5c8b12a4c111f54a55061127abe411f3d682897ca54b98787ca256a23657ae47a95eb1048a25f2b50145f32157890c6457c1cf523e579eaf98db253713))))))))
(br 96
(br 97
(br 123
(br 80
(br 100
(k 6 9 0x1131568fa4ef92830d15d86cc4262ab838a5a67350c2214ef4589a1e5744899429677b49f61b2910311a3ec34ef21)
(br 135
(k 7 10 0x1254545167691859344a992c4491a8a8a89db466af91a2276d11659dbd5532126621c5b90f13a59f641c3088742c367644cfb1134b4f8852250754933141516af13106899132d91f35d2c20c855794e43cec4fbeda329)
(br 79
(k 6 12 0x874dd23091b091268937949114bc48d257ca635f26698dc4446b291ca4b74b2964dd0e48e529b20e1358396e261fa1ce8b0791aac226624dcab888454dc389cca1a6e5250da396e52fb)
(br 72
(k 7 11 0x2bcab1721e66e87087358f60af294d9290a394c35f67711594a6e22b297db4441caf2de76559374393111598a4a86d0457cdc98becc63eda3630f92530d252869f311a5826e7655c4426e0e86ca64e09b8ee764dc869a26bb4ca60755)
(k 7 11 0x42abc2ae82485159ba1c2d87b578fd20e5b4855648cfb519dc579f61d4ab157071ecb726e872c87b26cab25f4b3ecee435253f521242f554891aac4d5134351128a99ca6ba54cec98a524a61a48d2f247453f4b588d2eaa83)))))
(br 104
(k 7 10 0x4ec752529f088a34929ea88a0c46ca69612543c44af3d6162dc10a9ca4506af252a79dc3c144fe43c915189cc7c22a832353651cc420d522453624547295b805b3ad062a43e531f08d10a6594c453efb)
(br 92
(k 7 10 0x94a7c4d88ac7d0310f114fad44491a24ea30ff4b22294c0c4c51241d1b234f89183f2b8aa8fcda1ce0f1121a4a50f0348aac29c3aa8c4491a9b9c84d94f11137034889cc54194912365303044c8d1f4dd562447914b2da3653114fbec1571191855a77111f69d93b55ce63e2aafb2967dc7c5388d54cee530f)
(br 83
(k 7 10 0x929eb0b1294e489868a94e5eb3b20e52d55898912aa9c9f4893d64643488a2452c9ecee1a8513944bd61eab0fd446aa9c8a4a727d1964a21494c444e5233b869634e494a4b0f1298785b174a39c99512fb20e4488f83b9f4659da444e676898689ca25eac9)
(k 6 10 0x12240c92a627ac8d3eab042922f91228986ad48888316413f5d8885b98e2a89988a9111455035ba4488a069f1234ee073992845513310fe2dd222253f2916e51ce61afb)))))
(br 135
(br 81
(br 83
(k 5 9 0x194890f54ae424ad0d949f2448348ca87225a222552a1)
(br 80
(k 6 11 0xea378d15799c51e26a1886ca66651c94ccd1605fa3c4d435589d20288a5289a5880cd47a9a22a63f7795854a2b434ae16870f999915359292528968820a3435a2552b7)
(k 7 11 0xfb2bc3c99cb70d24ea1c94a4e43a3c4a4f31e4fb3391140c3d501ac9033d682889e440cf5af8daab438439e56e8903cc0d11256f53388b0358fcf2895b8328809e5414496c85cb4194f22acfa153293a8a3ce5412972944c0c2570b44c4444941405113cbd50eb9)))
(br 67
(br 80
(br 144
(k 5 7 0x85d650d21680cac1a4751a83ad664a1a4793eb445391652e22f5)
(br 172
(k 7 11 0xa590781cac4ce561ae0f27256a593b93be468895d5454bd5f32d0a94690713aa3c064f2523e4b6161a32d29725818688b3751a22a4df2d95c443e8ca4692b1e69dc9c959e74b12b0b6359953e44c0c8a41d2b548a90f3229a5a3290f93294353c88caeda23454c464b15)
(k 6 11 0xf54344551254b448abe422e6a2ab075494568a1a4ecce2574d16144d1e0729095ae495a4ec99a9254348ab46824d4b0c55f2505274ad25888a8ac2aa9ec6b4ac92aaa4fa9e86994514b689346534b)))
(k 7 11 0x893d44690a44aac449eaa91922a4c9578891127ac4485a773d2da9c20d5e2bd4e1412da3452d0b4ecb657a0d5242c54bd44491f030b59e71f2b23d68288d0d123e96c27b3947952af55b4488a563d5162228fd2cb653821a5b448818b729444d68d5483cd0745c0cf508a995221e5414493d3451a40d1320f3b949439696d56b9))
(br 137
(br 148
(k 7 10 0x4345ba242bc4890b3b86912a713e116a929cd220e8fa7ca72d855a3c16cf219d2755cd69f81ae4358f625a832768533835adca79588b0794fcd4f90d61ec830d3290d44854c949389f819535583a842dca74b42d95eab234d62dc9f7d841abca727c4f1164296e2154e2965b4f9ad42d1)
(k 7 10 0x1129f0549ae4a86a844950d48a4e54a9c20c8b5b8a95788396cf54f8ab2854ed10b729e1a4ad42284b49e450aa5ea15e45a842bc8d559424f9e42bcb75083da854ea968c844ed4e09f2dc7d722762bd5735688a713a55cd5217a85e5a2a08654ae9b150f557cc69d90729d57350859ac8542f9))
(br 144
(k 7 10 0x435011533d3d4648559933b8685b2bc93b26024ad3b3cc9caadeaa70af2dc678692719c35adca79588b296f90ce52cb4c0cae790ea4fd0a1d4f2a97aa849495e1ad6e455392154e1ea799ad5240d392a52729d561a435aa51a49d033cd291163d9061166951442bd4d6a95087d20649d5e46aac9f2a4a29250aba3bd46bb487d24e75aca84f2d1)
(br 60
(k 7 9 0x444b2ab1ea819562dc6795a7c4f90745aa42b85ba2d524acfb2227a8b6ab4f8851f48f57b445596e16c19cd7030d655c453e06b45adcab06b48abc1ae3e8895e9f688d116c4495c6706b328477a9a2af0f6224d624ad141add434b)
(k 6 12 0x16e46aa4226969f11654881a234b4f956b91274796e1064ad334ed2945add521ea8316c2da353e152b7578578b65755b442bd4a548688d14ee965b14b64abd223e468ca50aa7))))))
(br 129
(br 100
(k 7 11 0x7721c7aaa443a4221e1ab523e868fb89813cae7d90adc1ac81214894f889a4a8921a611368d43acc4f96e4b525434434fa13f332090d48ca6264cc4b4f549e667ec7c9287d7e82dccd6994c4c2ba8d49e664bd270fb29b4c350e19c3da1c49d0e5bcac488b73ea6c0ba6b1d4d24884dd6e5715e6b3e9de42a1)
(br 80
(br 144
(k 7 10 0x688ef4926f013cc24669a484dc04f34ae527d079808af27c6899c4f8791a602799dcd6a506b928d10ee584d70d94a44496820ea79d244f97795c965a3cc1e4cf2b13615cef013441d53f251013b9a2af9bd6479a6e3cc7995c753c89d1d552f5)
(k 7 12 0x115494753cc7a89192a2b410fd438fd2c94b4dcab172874f955113252aa929650d48c443cd0e4acf397886a8e4e27cf32665552307087799231f256799220b6651d4196228f9e4248b6489ad3f3712203bd24eb4751beeb24ac4b5a286a44123559694716df69f89ca488969928fb51951292a6c8c43692fb978af15cac95e670673ccf2519dc94a1e9701))
(br 125
(k 6 9 0xd1405362e4b516b3d478672e53e6b1122dc6b47e02136b70ce47e5e9f5c85ba6cab689e428e8f13668add22091448a3ca572674fc4c4489d226020b667112b75c82de52911398fc05a2a3)
(br 90
(k 6 10 0x9b1667244c3429559458773c8b721d1222567011274de02111aba4e6b12735a2c809d53e27c4f95651ce44351fa5a6f013b88152493c344fc449391fa5c050eb9)
(k 7 11 0x67404909d4528b94d8a54851e57cec1e4b94d9664795e484a393ca44060e485e621a711e44293a489649e10a44a7c549128759835a44485e63a969484b22532d23f4148a1c234898089bc85e6770b23c835ca4908ea49cd739488a344a3da22451328c47cf2899469f14b3c88b89844ef34747d46770b6444478d6911d65a1e7690ae35a0e910c247ceaa3a0a1d72ab)))))
(br 126
(br 80
(k 7 11 0xfb10f4b29268c8421e564ad4915e4e14993a574b48e2a8387721c9195c35864d6d472bc9c4f854cb50e64cce268b24e9188aa4f4924e91aaaf924696aa493b2626af0919f7471f691cac0a793d2e92f38a89888729d31a58872ae4f2b888f903ee4f492a4eb471f2548afd2c75a4cac9094b14f27a4bce26a3)
(k 7 11 0x3cd46fb03cca64649df624f1f2bd93011019da5209196c9c3b92d93a8d56204910771fe2628e3f3123f0114621e965264f115a9010b78f8a72de22a37dae40ef1341c3ba8c889013ccef271137c952af55827e268a9fc2de3e88a8df6d1))
(br 81
(k 7 11 0x87959e6a10a14383acaceeb91424ccf35c947226f355d041f2752ad72688346169101947592d65f32b034d2662f350cb41dd42285f286850c364e1d54f2304dbe48244a628687cc7d115c8949f24c4cf2b12b5396e4a50d3e4ee910eef35095f1295ba4493a7da20ee49d432b1722dd270ef47509d40ca3cb464e9f08953893a24a750bce92fb)
(br 87
(k 6 9 0x43485886c8e421075592991d1e263e41e5fe1ddf29f0f922729b0d1e9644c16e274112998d2de6a1123898f92534706b7ca469628f134847ca4556d1)
(k 7 12 0x24289a0e44cee34496ae50eab07921d72b512315643c4e8e41c4dd0f0b9592115c41cae8779a844343f89b43ae56a0d74b0a279d1d372270725a2b32d839219ba1d433310d12b4f93679ae56a226d1435073cd563449b28e79c4df64ad232ac959e74b3ec9495643889a469b224d126e89c1d3e09b9ae92f995896a974979a2d4327)))))))
(br 89
(br 122
(br 135
(br 144
(k 7 10 0x5f4ece44192e14f4bc8c55c4d0af90f31ee8e8b832ac46b438852ad4e24679a9c15f2327e21e76f3b09952e9910e1e6a72ac972894712f3b48e5aa922e7989791885132979d854c8c4b952f39f8b721c4ca143aaa49dc0e26a1)
(k 7 11 0x22481c945788943cb4206591b64a284c99ac042a64a8d89eaa64711042a8a1f425cd685b4cf455d064615543c6c5f94e1bc9f2ad2f2310ea596942c4e6a2a48ba4685a8c4bafc8da1e5af912da795e25cbe2dc2661679a5d4642d3b48c7993e4b97d7e236f311f0b1325fcec196167994b559150f39))
(br 129
(k 7 11 0x24a10a44cb6276911f0ea7fc2d464cc3aa8e4648ca0a1d566486d48d7f391256489ec1c9ea929aa5e47010f34b8f351c23cb341558b5cbcb4a8280cec27aada5c879dbcd7e23c15c4f4d26b798a90ca96a649a47a5e4721)
(k 7 11 0x7f2c5210a751879a9e42a10f31469998a223e60204cbfeab2f07a329fea39c8809e6a729eff1e69c994a190a5c3e5214f887485e62727ca1d2144d561f285a0c3e6ae485fe9f2624c5fef34bcb425d622dca72c6a61124c93c4c9cc3ea5c859e8a74345386d5bcbc979fe879c8548978ffaca84c28726a29e8b137c8b1163534941d485aecf602c9)))
(br 92
(br 135
(k 7 11 0x1528d2074f16e53cecaf252559e6579112bd03a78b79da5c08d94abde6224888b52355f3d858a11e685abd110ab96c0e9e20288d54fd0894b943291553f6369688d2846594d6440481c45fa25e533d9da1c21cb5448814b4b59e92d0fb96a471114329a7a8c47e7a142619a8658a89f0b621e06ab22a41d522dc9f81a3422b613288b83a865313)
(br 129
(k 6 9 0x2acb528d2922643947558ab0ce5bbee529f3cc27cf34b84fa8df65588f06b23cea9f1e6970a5c55e63aa1d6b390ab4ba5e2d50f01)
(br 141
(k 7 12 0x22caf53ad4ff0a72dd46fb20e9e8ff26c96a5286cf63e087469cc5a91a7f25e221070ca358bf3d40ad48d5787f0e63fc4c282653f8359952e8750a7c21e9610e234894ba6e5e2468d15eb59ec042d52e1124da7a978f89750843ad55ef3)
(k 7 10 0x44c2168750ccc44d4244d6aaf0ff42d6a29c6f2ddf6a305b22643a86661234696b1357820696b506540912fb51a7c1495195eb5859172dc9f16a329d5f7390fb2854610243ad55ef3156a58972bca39182263e88a8df615e9dc8e0244d1f2bde6fd))))
(br 87
(br 80
(br 95
(k 6 7 0x14b1327cc2c81c04215173d894ced0b43c3c859237e81ae768781b2491a5a1f5599084ba073b948a5c5662f3)
(k 7 11 0x5147cad6971b43c42d233ce6294a8c9aa2215786c3e531320685a6243c9f3261b210998587b21e064a481d648dcc53e2435908710e9f89ca61e2b24b4d34912e43842a2b0f89ca47ecc5e643cfd1fb132b298c85926508d05725dfe48cf6c927cf39082bd1d1789a6c87a3642e8a98885c6c0cb2d4a6770fac8c943c8abcc43d1b3f8d69f2164951b4569687a1e2707))
(br 98
(k 4 5 0xa913e43a5c4ba0628c34a1e1e8d11abf)
(br 128
(k 6 9 0x3ea5c26cae3fd4621e1e8d12121cff4c532b508587a3610a25c853ecf44291a234fa9b9090327b1b43b2443d213fd4546903484ff2429896532bf)
(k 7 9 0x43d1b2911a17e81235e62148d11b29879a49890f40d2146b244a57e89a423cc7991352d931b98a641d498bcd1a27a972361e106879e68d07b42cea8787ecc5e6995f86b44c839fe8743c8589bc85ff03226878bf44e0614f3b12eff90c3442cff90a261fe9743cc5927d))))
(br 127
(br 129
(k 6 9 0x1cc975098a9f10e1a52e17e7d86bcc2250b5f8bf86ce44b4969a47e9f6421f53904dadc8709a973ec861a16d3308b17e973ec864ac9)
(k 7 11 0x146fb1f628d7f392167d8fb51a843ec3eeb226df2a199a7c47d2e10ea112efb9fbcc62890a62f350bf44b52544892a62fb0b72d21443a4210e4ba6662a14f87d915508894bcc5e61cc9712e26c9750cc44b95212e31be5422a62625ca958825d36a190c95921424bd36fb12e588b19888d90b26031b))
(br 137
(br 62
(k 7 10 0x1f62fd46a123e508f97e8fb8da0c14e43a854614ba4a85fa3ee36f30a7086a84e6b78db2494a4210e5bd2c32652898f9212427ccf42254e4cc350a0675bca43f890ceccf4f10e5bafd0750c3c55894c3c909334864a0cf211b61ac943850a0c274a10ce4ccf68994c3c43529485423f4af963214db256f03)
(k 7 11 0x4b452cbf99946131a5a8de6a103adb465223551e73150bf45a9424f8a7a85e6214a164c6c225565f9470bf94d5542099329130d2827e8652fe42a164c0c79a5a43486aa6761947cb150a06594c3451d3b94a26060f655d1c52e52f30a940e524861b3b50c3c2acb50fea18d8992244c8bf16d1219c5b21543298191b7982156f1b0674f90e10b293f5215bc0d929b))
(k 7 10 0x28c9f1175193efb3cc1471f48e0279bf42252e4448555844a5d1a2656a10f4b48542162652aca115687051a26be97798ab9ac5596a509fd3e25b071ec214b18ba0e20273202855b8f3435074bd5d931b))))))
(br 95
(br 129
(br 85
(k 7 9 0xc97bc1c95a02434990d72987a944d93e43857c1ca3358a37bc9c49529ab929838324fb29193217bc4c4a4ae4dc87147273584fca5ee21e16b927240539918898439ae1f41969013241f5333992891887799e4aba64264799cbde42f5)
(br 77
(br 121
(k 6 8 0x1150573464226e99c861aff1424bd234de42f513d8086d948ab8db2986846d5c1acc69708134aae9b95c15c6b9ba1e433b)
(br 100
(k 6 10 0x44cf5404509f72507d5892f41c7a8d23e99d425bc34869ea4a50721e265b226fd0b78686510e695094d49497aae5bc34fb21)
(br 128
(k 5 8 0x1272dc4450e3ee4e485eb2f2424ce1a2846b83911435215bcec133274fc8c9b90e4952150a1b0b)
(k 7 12 0x434d11656f3b3d442c26f0b8686b1f50d4c87d43562ff08accd728712149418e670d7f84ec85eab733ce41fe3de264e6aa7d3ee4a0d6a52267dadda20a3888ff7ea42631fed11214c8895b9114396542067439ad732b25216e93bed1244cff1492ca961a4a43fe4359252a55084490f1114293ca57225e91c85ea9f))))
(br 81
(k 6 10 0x42c2e53f271721f4282892e6d7333dd6f131014c85ca2d3e5b85de426b798409ee5bce616f5034932a1316562566b798459f50d1727aa1a6b42e72ff)
(k 7 10 0x4346b9086b94a9412e6b9184b94b3b14a296966b90bd44f96e0d6651f4404c935a850b578d10c990a84688c9508c9869a4325427d7f87fa6421e0264ac44053250592a11394eadc21ed69f7a85aa1cb71397f88785a642170f26b0143a845b8ff48eb64e431a247522729998ff35a7d728b))))
(br 121
(br 135
(k 7 11 0x14321143290a19087b0b6ab28c3395651a86527d21a0fe7b5084bb450d9d92d284868d1434f73b94a944b855c8451ca73d95755ca49484292f2914f393dcee1a2153962abc4353b9c91310d1b4f64346d55abc5794e4bcee52b90c99683d899559472d9c85089f4286b1ed2e790a78987d1aca72589ada42d34b3d9573d4294b28c6b276ad9ed2e990a73d80ef474c9e55651ce642f5)
(k 7 11 0x25a50a5c52642ff18a1f4a13992eaf0c5969311321f693215081375739cc55f1304a4faa129251bfe1a09b4ba1451cb43fc9b4b95726614e63a5bfc22499aba6d46a1988a307751a8572099a5899282a59564d965433112355a164a5312620b71394a86970d123a4a1a48d4b949330a12d9474b98ae55f15))
(br 125
(br 135
(k 5 7 0x495292ac3f87ca52d144546a50b799a265591122e85cb546b9)
(k 7 11 0x55c7f24e18c5927e669b16a28666143452262de67314d91316f333e85bccd1124e9994348d3395a85728b0de8592915f95ae5135b8777f850bfc5b88b2062250ae4ea294a3a22b94fa8c4041cca3a4ca64e26227d315ca862a26c4049f51ae62222a93d2499a4e9f32626fd1925287527c88aad7242c88c8c0b2a18acac8a93386899a27290b7315082dd2d2388a7d36f7))
(br 85
(br 137
(br 135
(k 6 11 0x14e3d4ff274544954286b243e9474ee1a13f473dd5903ecf50a4d64e997ac848682e47d9aa433b509275792149deaf90a586a5a0f94d50d5c94a1fc8b3ed2d424d4aba1a285ef4b57852c350b29)
(k 7 10 0x4350707d90947aba2c7f0ee50a8c688b22e44c697073aabc444fa5c888d1d461dca107353a7c50b264e28e833255efd2422845ccc45ccac46d54ea242851212caab110b2aaabc90bd50616c8528490bd42851ab94f84a521428a29fa908eea1399f44c4ee1ec8550abd92f7))
(br 145
(k 7 11 0x1927f26227d42f724e276837b83e4ff3b87a94518285114fbf64e0e63f946a1445ee116a14461eb9127a1a0e2e51649d4613264cc43c82ca0c9fa4c449287f28e2287ce49c89987c85eef50b99c93107580993277e82e6728d0a39ca649888d629ea8326250b25ee07750a2c14e767a9433d6728a87793a647ba4e458da3ba34809217a890a652986a161eaf)
(k 6 9 0x28c51906af19211aaf3d50651bdc5090a284909a2346734328d5e25aa35c85790e50e73254b5eb0f)))
(br 133
(k 7 9 0x968b916543330319a2679cabc3d64614323958579a27a9f490a267ac342c9121ecb79c8853d5333141bdc5c8b988942264a5c5c264ce2e4eb47578a12bc3abd5ee046ce45cc568aaf1179aa4a968999cbd61ea3)
(k 7 13 0x95bfc14da5a1e8a9ee8920c961fa8a9f4b945adc528454f72da248b5c9ea9f0454fa5084ca869675a38314b996a220a7a49f4b950bf450bde5622ab93d53e0f73eabc116529096ea13d61e7b0fa1fe6910f112be6249c7f8b33327c5794993b25422af314352d16e4fa84af8a84eca1959112bcf5286aa7b0b2444f5aa833a8656b70b67a8a5c350a1cc4ca14338b68950a7dee9b))))))
(br 125
(br 137
(br 129
(k 6 10 0x1338a886a6d934104da76f792a5b1114626c548d1518db474181c4ce36a6c45946b94f8b9314d1027d768e2ac9baa9c49d488c5116b90ab488e2d187899a6d9329)
(k 7 12 0x10b1525a51e629985ca7c99875abd1e2aa31152a5063e5114a44f455224b44497294a5f1145c6c4f416948a6e97258884d93c27d4750c5464a166204dd2c8536952831469f1112849e4190a8aa44c994bdc969f222c5caa52d14654c7c41946a10a18698a68a16530f))
(br 127
(k 5 8 0x1173305c94f398b89f4e63e2e4a199a8c4052d4593926636cc47cc05471b)
(br 92
(k 6 10 0x4ec99a6c8dcbc44444c34f30320643488c0d36f70fa3a8754883cc7c969112831f32cc5120fa489131f4b4488972228f9951331b1832a0289245360859d5221ed4b449371113648a869ea3)
(k 7 11 0x41c6c58ccc4a50b436969988ba52918d883252918aa8c25d1f284854488aa1a244b58b98cd2214b22564898d462730d42e66f72661a2978d9623454613668a3f297b8548f258a530f11158c0c0c5368b268952838889b0819c4da54a0c41a1ed194bde76a5))))
(br 129
(br 85
(br 122
(k 6 9 0x12d10f44851a264a057899eea164d048fa1e0d144d0496c2d4647cc97bce4879470114118b492c83aa855321)
(k 7 13 0x314d1252a52e46294a4a52d4ad0f5ccf4528755c894a4ad1252b921887c0487a5b1185a1c12257508a11f42ba45a21e58a1a25720287a56c552c841648915548a56a1256b9a0992f70a0c443a83a8aed11b522648c504f4488b2bc361f2910d5083e9d5a262c868e4852915e8325227a8ad05a2912422be530f0ee4db263e0914482ba45422452b5cd0490b25ef13))
(br 77
(k 7 9 0xba252911653a20cff3d5121e4871fe15e77219ba845254222749224908a5a25ff398691b0f32180ad43e9424861a0b12da43252721e6430d7f8a4ca44ec8413aa190c942d33328f2141c36262c48986358a45eac9)
(k 6 10 0x8f106911f45aa94ff14b133d4294f50a594c4e1ec5086886ca6267987ae45a9474cd1f18b210f6438896888b20d8a296a3a667b50ca61e14baca85fe2248f9394b6170f25aa0a85eaa3)))
(br 85
(br 137
(br 135
(k 6 8 0xa925a8fc542bd42c90579eaa154c843d6420a742bd66a4f4308d63ba8e3ef9063508854582e5531f2854618cc51164362a21c8f22d52b93455f29)
(k 7 12 0x1234b50a8c2e522af222147889428fd2d461d4913255efd1f254850d04f5282f90f539d552225aab9466b048623414b4e6a79587ea1aa126af522c428214d75318542af64c6c578b92843691b4c52152cb254a0c6292128d427acac2e44f10a7a94273a5a2a91a082146157898a53453f52139a8592f7))
(k 7 12 0x972bc96a8cf712d5c8f77a845bd4629ea68abd0625ab913968bd5470f1727a86b5789b2e4f52be7a2be422e424672f50d6af7b8f51727a9d43dd364f453d2cf75c9ea914042149b5782454ef77ab24e63dc2a4f245931314a17ba9490916325eef51424f4f56293d21c62c86161212c952a135830952505312ca84368b2c57babd060ee3e50f405396289168abc2a542448f92265af50919686b87ae5471b))
(br 81
(br 135
(k 7 10 0xfa4488faa4f25086f15e7b25a88a1e9eb911230a723455220c3e912c54b92110ef92a542f5088a027928488d3d724d52524a9aa72652732d12d68a85eb0b15221e2a454a99086297268c7cf524252e6aa17c8d12251f454a92345c9e4869522970d8aa865313)
(k 6 10 0x5488ba448ba0e96fd1a24cd723d58a3fcf52627aa0c989217f9f27a9a29150c6c2627a87cc5d22d150c2c808ff2231344841cc50142c41c4d42b5))
(k 7 9 0x13307ace5071b3dc9989ca0e373713199892a629e9cc838dcb4399313d5164cc2ca0e76c90918d9ee27c91a59060e657c6cf70af8d9157ba0c3de623dd425561b4b5a83d50a55c4f10a7aa2c4896aafa5c6d9313))))))))
(br 123
(br 97
(br 84
(br 100
(br 124
(k 4 6 0x1232d23ead07790a8490b140919dce63f0d)
(br 131
(k 6 9 0x25a8e91d5acf63150d126438a1314953dc767631410e3aa155d042452a3d48510d4248d0f68899c3d2312a48d0f6895950cecf62444a90a48a855729)
(k 7 10 0x5052128290a543bb14f51297db4444d0f9693b5061a44c55a1a87cee421a27dc3c4a92156891509eb0d948b5a1cab0fd41a1f3b8e92d18a68c847aa5290c4c4855a7ac3c256430da69ec8e943909425051d0b0aacf64f52321629290f721569392261ee772121e25b1348ca5a21a3394a5eb23)))
(br 104
(br 125
(k 6 8 0x8796c3d2316e2824b4f73f43c444fca3159419b6224b62628c41a5aa587ca4504ea42d1112341438879452d29296a0c348ad48a865315)
(k 7 10 0x85ce52120e40d077aa272924241c7b53cec8393e45494a7685c1d220f524516277253dc1c1d52948c566e484908ad88cec44d07455227aca646a111a50499a27295092948c2bca1a08a194c4d16283254551111147d1a2271550ca6963d51114b2145616107aaca4296863dc846290b2d0af3d921459e41ec7f16e83a2cb21ad0a14e7b8fa3427e7b908ae869458d70794a86770f))
(br 124
(k 7 12 0x10d1fa4ee5a47ca8cee1a9515e2ab29486762ab3b88a3ead053d0e76c52762771147d5a629e44855a23f1527711136a7cb572b524a4e49186857c3c57a452a1224fc444f9231f5c93914191a7c90c3d8aab12d8395e518b94d96d0d23ad64969fa5ad5506121a0c4c4a573334f9294855a4349ba2a96c9404326e770796d552248c4eec32110751d3352e2643456d56772913b83cb61ea1)
(br 136
(br 85
(k 7 10 0x2449f1125783ecf71d3ba942984190d2852287448282891ecb31d3bcfc3ed3724542112fb5cc54629722848eb14b93b8a31fc51a7d121ed3613987a425328c90906879edeb2322a4193744d234f92231462abc359426293e37c8e1f07)
(br 157
(k 7 12 0x122b91221ecfead0f54a8918713dd551f568a5628aaa3ead10745ae4f220ead2247aa0eb946c3c4492a26d72568892e4ad4689531453922891ec3fc8c5ba9506fb04d90e6711283a45721370756ad42b5f623af5878b52450f448489eb4314e67136568a77a9ee460838ead42ab3748ea20d63d9375596a44556522c3698e96196c3e0ea1)
(k 7 11 0x44c2250748c2c42d233711d06baaa454211283a45724dd5ab5112285258ac3c968b58e92d48820ca13d9a456d64b90da4e48344a467e11f4de3ab923aad21ea1a8f258abec1228b5697252dea8793743c7ac8d422843dab51529496c4c4394a8ad3df729)))
(br 144
(k 7 12 0xad226f513b8693b7a90b2770d0a51ee773d07923676f54a9234ed0b0f53c91a91879236767b5690b14b3b14a7a9e58b0f12356ad41ee1a7a83ba94474f652cf491bd4a0c352a106a514189a06919ed8aab25a9b93b276ad14f58676f58793715a50e170f8a91d26c8a91d4a4f6ad0f6a1bd646a1)
(k 6 11 0x4ec48a341374fec30f96a3e12643d04f22451afb051c0c519de8220e87d5c3fa1f413890748aac2362a26e0ea1))))))
(br 90
(br 92
(k 7 11 0x4342249ba0a4e43e5a1432d1025092247d57238abe44893e294912b4339221dd5a9315a48a6e76122891039ba1f0724ef91f6a4c550e22c8943c224eead1f29120e2349191a7d571104590ea18e81d52643c74911f69f30848a8e64c4d0d0da48c46962ac4f9934d4351119655c1e4e051a84cb3a8a127c914390732d5747147459361dd56526162247f2ba36a1c817dc762b31)
(k 7 14 0x14915d98a933b041ced4a839024549ba7707a49e4488ad2dc779d84099cad21a9143a24659152622ca6d2224487a2b0d4490b41d0d0ee20e762450e24693c5489cc50d3ad1c89a469f1169dc3c20c873c9692227906b8884f19cee91a583aa4c9da968310b96a3e8730d554223f35444888812249186c9d2110b4089ba47494d54248c555af915ac9))
(br 78
(br 100
(k 7 10 0x25a17f2312aa4c1e5290a842d6338f7239496952642ad1124b5215f84a94c908959cafc5594e89859272242771d3990a93a560f312721ec83c9d1f4e53121e4c6172d7c8af26252cf65ac7b91a5b131f691c3d079484894f230a785cc491a1e819ee42d1)
(br 104
(br 95
(k 6 11 0x2bc429962870b32d5e4a50b25311aaa0c4a53b8896d02899ca348662a78587d0eb43147313ee2b392228aa26455f69f1f23a9114e52d24652c867622b4b20f3b3ee530f)
(k 7 11 0x9ca52a71074549ba96aa9ed06115949ed222ab23538a49f294c54418f72356a8414f3b889ea4543dca4838f696be55e272a74689dc4483a2a7cabcf224696cec3dc84538a79193b838a5c4e2b292529693b52ca7a2be5430f1151ee521224fca54afb))
(k 7 11 0x12109b2b4f53d93b12aab5660e7908acdcfb48cb226c8ac1d0641d2345491c855b4915eaa91526d074888a9655a4552315d9dc1e1f2913127e98d1498923a2a1f5d2c843da5021e456856cdd238ada6928910726c839373113e446728793196a242927988ab55622290ab48891140c942265b315f883c8c9696e28d7f471238aab490c3d42f9)))
(br 87
(br 100
(k 7 10 0x62a0f4148442cc4ad1079882f8d7077a87b3e53190849eaa94c1c3d9f22931d83a15faa108390765cc4fa21686cc4a58eef925b075093948489a173141d8a4a53b0831ae863f28a96a1731226879ec3165b0707d87a1689be5a291)
(br 104
(k 7 11 0x7ca548a90aa52529c92d7ca2a911155690725af94a9e44190f949f21d4f94c67252afc1f23da0c9f9689f28f2143d0a43cf926e48d3752ccb949848790e3a9e62a44d2748d3b5244ee1e0ea5b21cf2f97e890d6487a064b60e0f74b32e2b29226879fa48d0f10b0b9691f495378abe522a1)
(k 7 12 0x2769110b4912d4dcab14a2460f3b3589d956a517e7a95a7b2b9e441e5a41d21207159ba1e07e8320e9127c90922ad156a32422c9ee47290796295a254ad5f81e556952b5220f63f506878ee43d7e2924d6ab2d8389bc555a790f618b453a93e87a1432cd64dca5c3cf648ca33b92725a86a160e56a4542f9)))
(br 104
(k 6 10 0x15b2950c8c455134fafc51522898854e622445fa48c3c92952a7caf81968289438652865291252ad8abec4ccc64550e043c4e2aa19492d48515859150b943cb410f4f8aca5f70f)
(br 92
(k 7 10 0xa144c4a9f70f11d4a94f26cdb11086bed121b4968db29918ab11132cdafb9889190eab7ca443ed227c824557231224c5239cbee22226ab1399fa52fb87bf432c5b2c30b3a929136759188ec4c1b6632d293235589491d98c4c3ac2ca4c8d7e226ab42e1e2931d24486a929f09198a0481a221d48fa7e624c50d489b5f715)
(k 6 9 0x792468ac3cad1153ca524b50d44a44568ad10a88c3c915588aa257e42c91a448aab442856c4d438a95685c3d42f9)))))))
(br 101
(br 90
(br 92
(k 7 11 0x43442ca622b0b45c5788d2448ea2557533187dc552b12b4392e8ac754646d0d107308489dc814bc7454d0b8ec55273110b14717aa8276917ec6d0b0a3969931798a1a16349a44489432b8abe421c93aae0625c7da1681a1c44aac294899da4e4ba2a938e851a1cab2ba93881a8a2a935687ca2a6308925d0e55c0c4ba4d2311)
(k 7 12 0x131294488a58ec3420d4a4892112e52c344ba2a8193620d5f4920e10755529e542040a92a143c749144c44264978695a4c50d489312b55ec90918889186846d17aa8839da84ad5784186126e5620c959366324d22a10a5cad4a3f56d48a2662f9))
(br 87
(br 100
(k 7 11 0x4189790c34969fb0725a7e92186841cf948a0c5553d7ed4e362434d41e06ab27a4cd218688da3e978188ebf40c6a1346772d83adc9d8fda989148443b46669889125a246635327a9d88524663337cc5c0d148c6df211ba29179ca46622440c6919ccc63a0c5284d14292331142f99693d53cf91a23d8d148cc6430b)
(br 85
(k 6 8 0x9120e7914a838918a964244f222a8340e4221b152a7319cac43f5421f49529642c9bb1a8522f906d0b236d1e2a13136c563a22aa320e8ac0d22b9)
(k 7 12 0x3e448ae45b9332768710e3dadd22d109112f213f5065144463b15859152230722e85be41e498985f20c27b688839e43cb441eca53cbe6aa8304dc95f220d038387b6884da0e4ac44d122e85be6aa910915cc765aa11313e6728e9553d87ca628ec5468d544c9421e572274a568cb616bf)))
(br 78
(k 6 11 0x1f71d0933ee3aad1218eafc4d881a722862b49207215582f94b115f915295f6b108308352921455314e5370b1ea2532b52a4d7ed115616e5fa42a10fb5bcc490ab63ac9)
(k 7 13 0x122b122ab90f9062a1d2226620436b4656224c548a1e2e12643a461697087368ea11d4ba548590e7a9b522ab5ccb4569a2454a511298a456213943c5c18c6d8a9d4ad0932ad2e20432912989b41b62ad143a4572fb07ac2da23f44ad560eafb8b93123b2d85c5572bf))))
(br 95
(br 81
(br 92
(k 7 11 0x40d133ecd1444498a15b9315591d4ae0615747143177d8b0984811f2a14444fb4646525394ad2d12d3acc617152624448e8614fcc6264c4d10ce4fc45f6fd0a18aa4e9592d8587dc8c96c2e221f71723b2342c40a7e62b5)
(k 7 11 0xab91abcf5031adcab8993f8583c9d4ab91c74496167d9eb0f226858af3d646ad15e26c4e662af858614449916a2b47d9090d1f62a8109b3a8b70faab87855a74b556a8626f920645485859114550342d4a5781e41b47b91a66730b7a90b12650a825351714a9996cac4a56f0f18a0f24c8f7211124cbf5153e87d9848552a7e26d1))
(br 90
(k 7 10 0x2629b20685c3428489498a15782465b98e3a44d234fa8537111314c95e4341d43a8933ca7e26a14dbe427e228191713183c2c44e2281a7d3614d8aa5b0b11d7d83ac1d1d85cc44ee060b73b7d91585c4526b9)
(br 78
(k 7 12 0x3e52145450a724e5a2f52424c9f2265a2a51a23e4c9346da3e4ad3462aaf1215884555f390aaca54b2b689212bd923d5170313e5b9114a5311a3154994afb10b24c9dade3a1ea92a927907a966d23c943214e5622433108d98c4c2971395a85f245c91a4c143313d4cf0b68a6c81a269185791d4d9660e44824a989f4db215891311344cc456a1e4d95ea17c9212433120eab90750abd92ab)
(k 7 11 0x276931a24552158875509ec2c4b934496b25219dc0c079509624cda27b4d8c91925c9a32d0d11233ab24918c9a1a64f721079589a225a751e5724850f4cc55270b26243c5250a5910789a062aaa4966467924648626f9508284f67907b898831067b91c856206d8e91387c5443e46fd5c836ac448d1398a644c50742a8592ab))))
(br 125
(br 92
(k 7 10 0xd12624a5314452e53c894c672fd1454b60650468d1450a234f4b86d0da9798a4498a9286844ec24dc0d110894f8ea16d23313686521c32a244f9f496949959e449a45a3150ab156a3888ab29ea3099d3e52934b851ca444c454a53cd14ac24e9f3902850ea324e9e147032849389ca62aa9)
(k 7 12 0x1364e52f43a262d676136a3112b59882ca6ca488998949113314989dd25314dad44c456d132f8e92aa3508ab1133b09328253a8d128aa1c4f52313106898ab8ea9553110b598b24968898a883245364b45250afd11298a9206348a8653158984b50f88a0c4b54a1494b50624543298ac4d52d1))
(br 85
(br 100
(k 7 10 0xaf0b92855e7a9cc5c9ea988f52e6562bcf52e4d6931ea0c2a157a0c509ea5c92114248cc55f0b05090d48cfc5a896a8523078e97212250aa5eb0315a1ec871f2908b273508b91f283a855e5a8911f21232d83a855313)
(br 92
(k 7 9 0xeb2d21689c3c136938d9313e498c562641c86c5606910ea81a26959158788b0d6449b444cf2959693922a4562647e07410da4acb522a3050c4e5227b1b8886b10748c0c2861e48c4cf9227119688928c934ac22526519ac2248da77078ea57030af286528e91d43c912862a4750f96c4e82a9)
(k 7 12 0x10344c95226819648992aa321e488f24a88da2681da53112d89a07072cabc40d4a8e8910d6a58988994781cb5ea206a523621a8941e071d07ea4296c754a48c4cf5889212231d2bc88a44f550aa45552550883142538b5418934da46621062a72d48cc6162b49589ea1a8524caf0c251952a148d045493d435224a441d5f3550c3e26f9)))
(br 129
(k 7 10 0xf53148e91f26d2288ae42455e28252e52917a8c524676d10b93d5522e4f5345222427924448a75361124dc447ab4546a10a55090d2b421d134993b4da8622b511d244f52d4af4182d60f1baf856c74b93d52e2b4d115a62c746891313152f52e516c9)
(br 133
(k 7 10 0x4c486a62f913628450c455212226d43317c854a8c8889348a5d722627a889c5d22a368cb42bcb92869fa1c4bcee222e5f20a18ec44f93d42872d88ae44e5ead151c3c9893196a1e1f92109196cc4eac9)
(k 7 11 0x2242a63aa10f55051106d44cc426cb67aa457210a8326c4f8f248ae4f56885c9f295cc4f52631d50cb4509a22263a12a50aa5111122a62ed17a911222a511721e2247d4f94a5cf95cc3c3c9222453a06342a971111257d42244a1a5be56a1158d92a54c752b0f944942b510a54a2a22aa10f2d112a50aa6422848aae42862ad194891254c52e48ab449aa42456565ae52a17cc3d4713))))))))
(br 126
(br 87
(br 101
(br 100
(br 144
(k 6 9 0x1f51d27446943190b325e762cc9da5ebe12f3b12f1d0ca23c7d284f72791c04818ff49e7e22f3340d2e1f43ea7442a849191b4448d3e509034fc40d17b0c8d22c5)
(k 7 10 0x7b2cd0725c62a441653a47d22d111b10a6b2362e64679808247013cae5022368f9f5a248c6b20ec5345233d08bccc4ec8e0248c21e3a8ba469d6884ba0f1d267170fe4b9163450b2350afc8d836b463a23e7b41c4f6760daab8e93d0fb4193c8e0247d1748c4f646c520636a3e8b93b2ad1791b46722aa9d2853921632b1))
(br 88
(k 7 12 0x91b44b90956884e45a4fb2791c0427e4e9b94591b44f2475392629140c3e8f25547941d23235caac0912cc8c296467980ad44760640dfe4e49ccce2e4044aae43453a1452b39919234853179afc27d56418839d8a3a1c41ced179984fd343dcec2864f1710a2628ea152aab9189512b3923e99c54529561e52150c9de719)
(br 104
(k 7 10 0x852b29d0955b93e40d0e1223c92a9f91a5c47eb248cfa24e83a3f594a8819214f647390d6f94881e53e9510327b2335a4572ab0872ac754a8871d493893ccd03439653abf035a15f22ac875193348d1d5f85927c9147642a1)
(br 92
(k 7 11 0x27e2280a3435a4427c915584393e9713e48aae5a234ab1e6979189f3ce329516a27e462549155a8c2064612e814f825d0319798f307b3cc8e0225cf92227ccdc1e4ab3f8972acd72348cf425443a863a0f646c8e0222e8cccc3dc8de6bf)
(k 7 12 0x9531421c8daac1ac93a9e79909472380a44247077c92304da9f2991c04f946546202652027ca6c1650a1662a26293a2f3348d3e0d33b49e024c452a632779c664230d23254166331d08cb0e6649c3da2c3d966470122e48cb28cbcd7ea1)))))
(br 97
(br 104
(br 85
(k 6 9 0x8324e41d2748cf27d2461ae0e48e3e9524e7c92348493c4d922273522a919f31f3ca8422b0324f239c92344df249d0764a44819214b6264564e0d72d838832546b91850a1c912563ea9)
(k 7 10 0x57c484eb231032429ed3646c90ff99a4650afc44d922333341935142a315250a1e1e192855f8a1326467b17e6495f8c9073e5158790f2fcc9818a3a84bf0b62a4a3c64f943c3c8195293b26260ea771426486954d36468b13a4a89d0b2a912a4e9134f5530f418f946420c858ca463e51987c4c91c854243c87a473d0a791c841ad22508ee8187b23a96c1d2354c4d933b))
(br 80
(br 95
(k 6 10 0x4ce3264a144390f13f4ccb290c648c91d90b250a7b24e12364a14ee4a493c64f94aaac439333d8d221cd68b)
(k 7 11 0x25255c8d013e440e5248df30713348cd64ed230d7335486b93c64809f224f752cf2324ef38ca8c81a4649d3b2770326249e03233b93310a54cec4568e53c8ca08559eca59d94d919e7278cc848887741d2343df219493a46770b635957073e43bc859212d87957572b6192772b94f3f4cc9883a9215250f4799c5455e7629e5a116690ae53c767e99aa4246c9087a0c3cf621f4d459e63cc6b55c9e3313))
(k 7 10 0x31462a0cb512a12983c3c90a7a12753cf29594c8e029111187891558878a579a349fa663ce8e0d7419da0c35a3eab8c8790b0a56221ed4148e42ab62aa4276421ecb340849d3b3b2cc99a464eafe02205210f64864627b2983a458ac9)))
(br 89
(k 7 11 0x4c64680a642052ea904ca6c8b131809ee46465e6a1113798a944e4644c80a1e1e13e7d254872052e0e68d0d63cd1b4ec6b9e89dc3cf389a056a4c5192a44090ea32229890f27cf38cc4d42b9102909210e644d028d3e8814858a0a78ca07135c88545d2313d9da1c26caa2088d3e89b8ec84bf8091d0a9a0a42214a98cc4c468fa48cf342afd42c9)
(br 95
(br 121
(k 7 9 0x324465213eac48092398ae445e929a9134c642214ee23a98a14b2a12624048c9f491cc5621650164901247315c92345c8b92f3322a51e464ce625950a6c8e91987822ab998d1e260734a8ef479181b4959cac44aa862eab)
(k 7 11 0x324a1192b90ea2e48bb24fa45d073cb44a39119ba0f1d4c468a32878328da992e4889e6021558089b68a648c9f2908f2a13a8b916224da27d314458fea164c9c344b928e8ba84f6444649f4a3cc451dfe4762e3fc7b64a85362c43e5424c9d47c92349da30f142314a14289393b25571326e404d183848d164db4425d36c97f85c9a31548c64a022832368c1d5703))
(br 129
(k 7 10 0x8b2acb13144a9630111148490ca490aa55640529293214da8450a2228480aae6e4f47b13b8893d94a2c89aae1eb912122625e429b508b15c92162b24254878e94223a25c799da2e1e1232d2772127f1d47d5647c57d3b8eac4a08a15265b130fa0fb3b4bc8592d1)
(k 7 11 0x12b5b1425c9929b172649ac326429e9cc509a2628a12a4d683152404915c8a9245a2930f27c87ca84b93465a3461e344b98ca8c5a8a1162838c8a122ad11421e4a168be61e14319325363e4215153ac6422a7950b44b91074654268aa47c8a968972911725087ca850a174d154b255713))))))
(br 81
(br 97
(br 92
(br 67
(k 6 10 0xf92ac8a9f2b511f29e968984a4cea1999e71906d49e6224e7928e2864e678a83e8bf390be50d1c32a44f39fbec50881b4425a94bed2b36c467e3447da8695c462a52c50cadf30f)
(k 7 13 0x23c87d34245f65f8a950ca48aa06f3122799232d491aae061ad1f2848c91950a628fd7c6d12350b1696771560a150d315fca448aacf32d9113e448aac50bcec64c4d1232a10f968a7c8f942f31430fa6c9c536564893352e3252d2b2226b2861e22c6b252935f8910ce7d22aa69e5f6b71021b5225f82ea4542a7))
(br 104
(k 6 9 0xee5b98440a744e95679a8443d424890f465e6690f3a3a4e22b275593f4556e7912248c4ecac4fc9d7e24448c9d562fcab16e29ebe5590ea187be4a68a143c122a18abed0e0ef3f798871dd56a9)
(br 80
(k 7 11 0x475012025a9153cd24315228787b0f24ea432380ca49189fc769243c29e7748d8a9121e55c7622a907729d2791887a3b3f0955bccc274fa4cd49348f398d2c3cc9cf613114e3a9a6562932779c8453a062a0ba674fc5393f48cea4fd4d878a722c7b799a489a471d54c648c898ad523898bf1219f9dc55abea3a1ca712357e2a5486b2da98d1e9614f1952cbf9399e562275548889afd2b13389c661ef9)
(k 5 7 0x10f0671dca794c8c2452a62be455a1e446323ec3baad8aa9))))
(br 101
(br 92
(k 7 11 0x4a4772529724e9325251d7e2377753d2e0c23c923291238cd364e9f147338509264fd364eff04c646345010da918d8b3aa31b8eddd2e0fa368f24ba443092a464889a32d4486d4b5223ca7e4eab0798f8918d8a5454792069392d958f2aba38b5297197fa1c508f24ac919692da78a125af97f880d2d3d23a809ae36476660d14fd3499a1e4f17)
(k 6 9 0x2ad2314a4f90e55d1c4993e5591b157474391910144c6e2f1d14a2ac8ba1d6a488ab509a224445d12b528413e43a2522ab58c9c49d7e59821d43195884c512083a5a1d42b52fdf2ff))
(br 95
(br 92
(k 7 10 0x45c4fc9ca48933e830cb6622247d16e798890f0f65b99d43132626890f4c4d14052616e6711d328459966a4ac05421ecb727d0f4fc5b93e9fa1e7988bec1a297499014f95644d1511d4ada27da2444a4d6f030d129d26346061ec791dc30a5542f3)
(k 7 10 0x12624e1f4c5a5cae23131660b745c8bc9df74952c0424e261f74924f031e681a6e02992921e72123a79d26320f65b99d0f7c84064f23202233338ec5cf3266267038ea26b74d92b0ee4abccf97fa841e4892653e4445587779a868e4cca13e62e11250d1c50ccc935b829d332314317142b73cd36d1))
(br 91
(br 137
(br 135
(k 5 7 0x81922245564b4adc0d0e8914296c645048ccccaacd5421a3354f63ef9)
(k 7 11 0x98ae4152878e922d1044cc4a5906f950ad4549f21474fe828913fa3a0c50a3e4fd269168972ab1221558dcbd2d1125ccc622455310ca153418aa631d07b5ca7c8a8892e6629168bec4f850aa65608368a14afa4ca495fa0915a3a86661432b1d454a0cab9f80c3479883c9f47ca626b95c44538a751cea4cc3c9f4a69a53141a869719))
(br 125
(br 92
(k 7 11 0x50cac9b2723eb4421c9b8ba8e8fa5f1110f0f31f9a9a30112f47d4781a6651d3922c88a4489b18914d88198499a563d103308889e4654499c448658aa450f1d0889b4613384ba24614f897c448d94b51ec71f48cc4989a20ca8710e4b9f489244246b64e52b8a9e62221c952a44a9e4915093323687a1d274f)
(k 6 9 0xb10a1344d225e8dc4440636536c71f44a6c4a931153472072f2671950899c65621664da8494a444aa6623e97a8e8781a260240d4f0a144d8c9b1424895240d3344a1da31d))
(k 7 11 0x1622244b66641a85364b52221f1113168cb63a131061419235550be4549621f2414c49f869a687da0a628350c65fe4c44c522ab1f2889a213e8e98454cb649a46629712a5492e16c934fa031925a12250ca63e47e228e92d10e59c469f0f5cc6c244d18fa224ac94956732568fa1e1e344a4a56a11422ad721428723eab68cb4509a30f8e9ff03)))
(k 7 11 0x1fe9711154bec13e87c44ca799233cd4e27232c462e10e892068b86753a056a2031b20303236237177d88127e471110e408814fcb4409364f91f79840a7cf37f96d2e29c4665e8745c53d198bc3d0123253e5298bcd42b9)))))
(br 90
(br 92
(br 95
(k 6 10 0x257013cc5364e439e6fb07f989421272725df679821cf30181a6c4989f06333a850ec31421fd364992ecb08727c25e5e937d89365891c06062349f29a144f943a85868b)
(br 101
(k 6 9 0x9b091a0f3b3faac2ad1e3cc93aac2455679a5cd73d0f34054a46d563cc246373b4b8673ccc906746d12294f301246b214244a6cab29450acc192b39d91979a5e9687)
(br 97
(k 7 11 0x23c931fc26280a964e40d27111529670f9e9ac3393b2acfe0ee4c4f3939ad1713202889118a8a10ce4fc441167b015289da841232ad1f039ec060e792264660e2261c4a18ca0e8b99907296f99388ac46061194454f52c8fa333bbbacc4ee030712219c8b50be61e87)
(k 7 10 0x1fc39880cecfe8d0fe24cf34ba049986729c7993e49a5e3620297819330f39dc3c2066280a231b223039e9ac878a19a845a4c24c9f3f8a59945d40a86320a741e369f9889f88c4c509e63cc899e68b9f893202a1998f3071184861c4889951645d0733cee1e262808670ff9ea5d029321e98a022032f0cf3b8ca844b94e8ac463623b0111d9d90197c460687))))
(br 128
(br 97
(k 5 8 0x20ecb24e90907294f252c2426722d4b278ca849390349d9683966c9)
(k 7 12 0x2244b91b9888b25d4afb24224c648fb44a6e3b0310eb31f626489818f32cc47527a4bed4a1f73122e919272725e918839e44396e79a24998ec0d36bf11b17e55c9c4ec0c97449390ab1597da1e4e894888713d4851e50c8d0725c2c4b2648b10b232afd131d11b52d2344cc5361212fc5950c649e9164f64e7901cc674397f27a4a254acb))
(br 80
(br 97
(k 7 10 0x12740e9254c445f84aeaea3c4c4c6270712144cbf98c9d16069244879599c89a2e1ef912b7c88f24d4a126772fc870633ccce8390f331e7274587c966871f2bf1f25497e3e4b3296966717e4750e93a2e1f19)
(k 7 11 0xf924233c64a48978cbec4769226e430311979893c65f621ca5599311497da071d3fd1612123a9896633330b227e272740d36bf08e9031272752d262220e8dcc410f318dbfdf229648e428e8bf1652193a6c09096506b710659a1e364864eff08722c9da5c438c6485272795a3a29645c9c9779a9632cb))
(k 7 9 0x26cb31fecb0bf2ce271117e59893d7596116a5c4c8db2c22e26bf7ccc47d8c92c5363cc58bed7e10e1f6878e91b7fb25661fe8911d43b24455272253652ac5961362048390e7159b2449d4a4588759aa58719))))
(br 97
(br 135
(br 104
(k 6 10 0x671474189520ca0a22a13da1c28506b7050cecf6a714f23272a0821d434189c5481a760d6ab969334ee3307)
(k 7 11 0x504910b741c44a102dc1e262ce7a4a44ecce45cf5f229c95a1c5590f3d88b144f65a3c883a554212aa17c8b729e8710e794ac62cf622b910e2754e2ac889e48d5c849852a2c599f73f9dd048e8b741c452a4cca722c2cec69fd2c4e8a79f8a7969334ec0bb550836d9dcfc9dcb4ce23a8745c4d4319))
(br 129
(k 7 11 0xef21559290ef2164b142dc9fa1c958f3297d84fd0e3bc4556b907b26d6111543d2491cad07948254e2771f6aa84accefba4a1e2252642a10873cc48c1d235083bcfd1548c1ae83075587723e88a1d23455f603bc1d0f1d09b27e778fce491c8592d1)
(br 69
(k 7 10 0x3444457241c95c458a2268741c839dc3bc9da2ab0d19388e9de4624f119589b1f27722a91b462647448a3b413e52983a8426ca49dc95b14d189b2420c88c74798b2a54a841907359a491c75a21ad721069511d3897333598c93cc2c99279a1c4392ab912393895a26879fc754319)
(k 6 10 0x8faacfb8ca548c891559f6b924664877559f6d119255b147d8a4b4495c443497319a594946642a113b5c9a2344c564848ae4d13155609fa56831922ad17d86888fbe5234d88759c66667f))))
(br 91
(br 92
(k 6 9 0x252a10598888d1a27987a2c81844c46261e51525d26fb0974a8da468879ec39a268d50acc8da064662646d0334459a074b4f48c9a3138783692b0344d22ab)
(k 7 10 0x89c440b142a26a510f89c7567192067d89109144bed0f899fe3ed133fc5591d59a96329509729303222b397a4240dfe3e5110c92ace749059c3d0e4748eaace71989a84254877d855a54649164ed2b47d567da1e067f8c922c43916fb11f4b61e458a148aae26d1))
(k 7 11 0x28aa1083190459f7334fe331d14212eaaa84aa92b198ea6c22d1b4384bc0d1b4d92a9e88ea2d1b8cbfca51e687945126819059212e55ac2145131111ba7a0ec98e881a36c97f86f3ccab1f22ac9da1e230f52b14879f221e938c849c650210e972ac21d2e46d571d15622e7b24cab4a88dc5c44a329eced0f0f88919232466270f10f46e32f320e8c91979a3453e5219c9dc3cf38ca5542b9))))))
(br 129
(br 90
(br 128
(br 97
(k 7 11 0x21c49d0e9d0a5ce63e504fb8e9e43c97e8b16e23f4b3ed0ea30a5a6f49448571dd720f286c9c448f22257f1db4a42a50c9909219b88b2bd0eb311e5f89b27a8955822516578cb23cf33d2fc64c84ae47452d213caac57cecef2311e22c794482ac9b479e572475459785a63aa29e448d6648d1db4a2450ae57f07)
(br 92
(k 7 10 0x1fc9709b2252e132af132979e9aca31168f8979074f677418d84f13b2ad1b30d063a870ee4b88f08b35a5de6112a324e3ba0e79559454ac57c7c0db4597c6c2826d559e7271e63ee8a26c99bced31d43b2c41e560fd074bc9f21e4e2bcaacfc52a7e839e47988b4f8890c679a047949897a769f9949dd050f698e845a7c20f3b3ce829327aa0da493ce646bf)
(br 87
(k 6 10 0x9124220e4852791b2d6241d0b3cd7e590f332e4649cbf16ea15291d22291a3b69839e45acf390841d26bf243239393b0775f832cf4278cb4990c8e3a9911d4848ec8d960f327c8566c9)
(br 82
(k 6 9 0x2c4509e43ee3a890b71f6874493d4c8f311221cf290aae4ecb2421648ed2421e4e21665cfe3b694489dd253d2753213b5bc7443c9c5661a9ec841273b2dcb24adf650d14f2bf)
(k 7 10 0x2a93323097799562ae46246f32424492e83aad22cb10725c8965858a241fc5790a6444932143073cafc1e60e44adc58a425983ca256ec94d8a13ec2860ebf1074fd7e991072fcf22fc59b2e7e32c9daded22763c93d8dda5f6891121573f65830ad33f59b250f1d)))))
(br 136
(br 92
(k 7 11 0x22c9b10745a1c9d881136794388590287878892055a455073aa4c28d0226cf245a7c318ea1fd4728a1f6aa9fe3b832aa969370b4394924f0d14b3a9b556cb13b4b4fb438ab2764f63a87878ab23caf13d9689c9fe361949b45824cb53957a1cea51d0721cab4facc9ba4e9f883a443ba0ead9d9270e2368f28f15a7722a59a0e9f55883a2c8aa7c5067e8aa0ead22a83a450ec3)
(k 7 12 0x4d91d43afccb2ccc323a1131d5f852c7491659530d0934388b24e2641c772dc2cc898ea0e8761ab430d5211d4386596e631968752887409e443a2609183a1d86a9aa96906321ed31d16616ea53c953218692b1171d13e9b13ea510ecb049cae2612685a767d936798eadc9388b27479568874fb0c9191d2b64247461c9d233cabe92a1))
(k 7 12 0x59d0432cb320e0c28759c4e82b92468e91b43843b0e5e588871872f16e59c4ed21672f11b5999640922872c6730d0e22bcb22448e9232329223c8b26cb2a56583ca6c919e64babc2bcb2a55f9520939fd363b92ecb08d95e458af30a650eb36489724c21d66c31864352e1fe9711a8759b255a09709b20d6ea5ac8a32dd530d08eb2cb74d94a1e621cf345c54b36189f2471d24ef357d254321)))
(br 84
(br 97
(br 100
(br 144
(k 6 9 0x8fa1aad2540ea4eabcd2a1082578eec50752556747cd2d1033d25424dd270af3d9dd8a284952b49b15e7786c8c4a83dabc67a7936116b721d5ab3)
(k 7 12 0x4bd452563dcb443c740d65d2560e344aa0d183a465a1ecb3a2883aac2b4d183a1c41d0e0ef0755a563a86d041672f21d5a16648cbd8a27e914a9254743bc8da33913e59849b14f21a25095a7b0771ada211b5950c1c3890f1eb4550acd0e12f4cd3b509a262c1c57a5ab3898910be288dad12b27a8c52cca38e7078ed44aa91d246c247436a45a216783a268f8fe7b7acb52b29))
(br 104
(br 125
(k 6 8 0x1275141b50f0f44c5b84b4f695cfd0f111465b9394b50e91c742dc4b622a0a5287a591d09da3ca62715)
(br 80
(k 7 10 0x12944487c743bcb494a5a4b6434d26e28288a1e1e4750f0f543bcc9196a24a29119b82531343894a228735d161e4acf322643833a1cd70f12a2e8ee2acd69196c1c4765e1ed1d9092157c8c4291d44e522dcaf3a8915587528aad05da0a4428e831d14752e52a094b88c3d0f15)
(k 7 12 0x1164aabc44adc4555a44a1c5b844a728710f1f9f8aaa1c6b83a468d1418993625a6b938799b95e17c25288d14f6799643a92179d3447cf651c544b4d7074391528f2141c28d07a0a5b1d24a8e90b47e5a90bcceeab)))
(br 144
(k 7 9 0x2949194b3d246f523ead314868af4364648d2a02cabcf6872dd668d1237aa1a434f55992a22c9f2543d9dd8aab033cacf3968ad878a7a570f0f294cde2a19caf1464a4f68ea56779187b10f4595e1eb0f33a1c8788756add66a1)
(br 136
(br 85
(k 6 8 0x794493e3bd5c508af1dc9fa1cb22bc4a94244a1d227b0a143a8c9585c95950a1e1e2bd223149b27a89d1d3f07)
(k 7 11 0xad2543595a4a96729087569724b52a1642bc87b3ab4438439654baaae4f30f09b3c87926cee112499e56e04dae4ad3c99c388792566e7712a51ade524752d095922895c95b3f2cc2568d5c95b1543bec338f6838879ec35c1d5e1e56e16d0f21e489ac2dcaf48a54a394841d3e56d1456a8c4b5124962a22c3588b1ec6baccde0e9115a44859a56274d75983c3d0ea1))
(k 7 11 0x2969f2aa875444dc9f126b70da56a1e82fb16e5989fa0f0f4386b48a34839461ac7928cfe1167b0f27105ba0a8cee086cfed67b28c2cd0d9fbcc9fa5a436a30743aac1e448ceea309b4ac33d862a4b50f83966873a87b19d1a28c87adc83cb52aa1)))))
(br 91
(br 100
(k 7 11 0x8744cff15148a72f511d43a424ae264b8937a9130878e8957aa26ab83a849c8af10e4abd65225e42ad0734e526277251571d12b29121579fe21cb125a957ad34f62851f4b892bd52d15155c760ed1121568ad8e9217f84a90ea12c5eab3)
(br 104
(br 85
(k 7 11 0x50443d0f2921f11147504da3a94747cf2af27252887a1e522e45c94a9512d5c85952a1e22296433b2522450f254a396a42f52729e943909f64ad2109a47d12a315948a565a27e9347c4fceb474f49c8da47e5a9523e49a8d21a0c7415f294868e15e593ec8aa5648cb52627e9121e7312a48abe3f13)
(k 7 11 0x9512a8f0f5475471f2427a89196843c7444bd546a123a4451daf92d4568e8588d1e676297070ae97296aa4a42e8f258ced1e173291420f31f2851287050d050e286531351c3c25c49947115c92921f2d8983c8a34890e892963a1e51d08b12d43a0ca194c4e2afb))
(br 144
(k 6 9 0x434157470833b87bd421b1d44c9dbd61e47452966f555a542bcf64b8f559ab4579132be2a3fc89c54979587facd5a28ca393b87acdeaa1)
(br 136
(k 7 11 0x2c421e8996a54245568795a41d42af059cf61e276952942cc899d87ba383ca251549a1df60ea51a849694a21f0b21f474390757a55571d0a1166ad7d89510748a865b1308924df61074fe8a751126d558b324c894f444d2e1e1566d0ab48844d861f2d4a9571567dd149ea970f3c8a122a4ba4c879567da2546b9)
(k 7 10 0x27d1d23e47d4691116599460e293254a34b94b47c44e3e930c238a2cf30f11651856aa3153c88fcbc8709397c744be3a52e1f3b4bbec43c75a892b21f3b27a47c71b3c74579464b4af87c4e8225a46d654b28c96a544362b1348aac7aa0e9588744e1e28a48a1f07455563d5464750f3d566a1)))))
(br 100
(k 7 11 0x484a0c1c94a42ad21a4a861272fba79418395b1d03fbed0e4a8955890d90a269b11a56936242ad4b90d26c90ab50eff08ec1d4256843d06260f31ed36a13147f8f62350ead90abc1ac9508d184f68750840a1e72f5)
(k 7 11 0x12e5589757c4425aff4bc84879e6051a0a3a87a1c1ad0ef34b821e1f2d54425d2a43c36a1f3b5150e23c7f89d05560f6af12625cfb439571d1564ed0f0f10f43a2af35090f2849712e51d1d7d85865aa5a7b3b42e1e8710e41c5052d3fa1c978e89720e8787aae22b9))))
(br 100
(br 144
(k 7 12 0x28eff49c1a27d4e942c31365693a1a3450ee9d50adc1e6920cabf2b449d967d809370573da6e26c9393d9da253c938cb1ed3b491968dcdd4249c3b8cb93d24245973762851ec2911962657e6d86c8c404fa23e9d568bf2b432ec291628a4c74a498b4527491508a0a4cff246cb1371633b628cb50a3eb768a5c3e89b2fe026289917f01314dab3)
(br 72
(k 6 9 0x3d4d11a325083c4deb2d14225d075c907688a12e4d11727a9e69689ca45b5554357212f1f6890d3d4c51359483b8d69786ae49192ed1a58b924ac50369dc659fc356339)
(k 7 11 0xb10815fbd4d11661e6bf409326287ad05724745f8b741e262fd1394bd5420618f6a0a85ea8568cb42fea22fd295690720f1318655afd42247454e4091ac6a27d369239cc74838f689923157075fca5a24951d24a4ce3abf04f4b8d152cb13dd16029d)))
(br 104
(br 95
(k 7 11 0x1114a4588ff4cc8c23a993692e1272383861a170f42cb491951929518e88ed265a20e590c351156a123a87cb65225c51855c3ca3b684c9b5ff239ca740eac3264ab24e4e264a19b8439650f0cb01528930ceff4bc842c9624c9721e42cac4b9a28265973713a4cd0dfe59d4341e3a20eab42e1f15)
(br 85
(k 7 10 0x8323f0f059529624c84a997233cc8443c43c74795091d589321d50f5cc544a9423c8b24a436a2b39484518a190c8c1647941cb5969d0f60ae3d8d723948478f635c8d159c86b8384b5155cd044767e25e468ace42be9741cd641d1f4550f2922a4de4721658969138aae49fa2b390870ba7ba3a3e454ea1b52144cae49ca56e91)
(k 7 11 0x4a8c51fc6b4893b2912315a44d724cc551624245672ad2468aa0e358f69d05791a0e95619e43c92a26642254b122a90a3e790f21073b26c8eb2d2b2d5ba5c1ed219189bc85fe12987c5448a6c8a91d969473fd1d90b2d6e44443cf72125a296435908fa96ad242753cd249b889c3d0a32c7b4e8cb2432348ca586a1)))
(br 92
(k 7 11 0x1eb4112e3da8425d7e26c951667b1107928c3c9427b878aea8a96cf40ae8fa1cca6d559371270f222948b796aae0e28b2928493a0eab9184aaac4a58a13794a7c7aaac8735b2d2e9104361f59439462ac43bcd7e1615bc3cbf28eab89858aac42d7e918ad51e6e2474951937879e455a0e9ba462315)
(br 128
(k 7 11 0x10f2fc5fac432d6228c87d6443d6e2cd0761d154228428d424f5fa7432cca3c853e467910a25cf2655f94749c3c83c95c6b32a5c8d08d1e6462942961b2332afd321e6970ca30cf70f1662dcc33dcdc278f63d46925c7bae893b2cbf4287b4ec8d43210795055628b2912952c861e0d7074a5392722cea7a5d4715679a732790c8d9606b3ca530f2ac559291e61f07079908ad234ab9cc8d8691)
(br 88
(k 6 10 0x8ace493a0e7955b2c879159cafc4b8f226d4226f1511d8698a2c8a48f6991e5eb230a59b89ba4f4991a85962ad0d32c5585919d332312655c3c3152f392ce26ca14bbcd7f21)
(k 7 11 0x4858630cab43d7e851562ad7e5b92161a749109197e48e43494e865adc43d0ec3489a48794527d0f428a348483d1c51a42ad1562ad6e1ad870f4e89da26b71234dcee4dd5a10caca546b44e0ec348ca441c9b969239084ba6c55c1c91ab68a0a2965570725a9b93a9b5b9234dc0f6571ae4aa4d3c4eab435c1d8630cab18641d571d06b6190755c3d7e79))))))))
(br 97
(br 92
(k 7 11 0x147414044391621d466903eeae6741cea20ebf9d8548b34550740c644b5f64b65685a76f94050e9317e5191e20ebf45833cd5152565fa0f2d43907808931468f1665456127e968f233d662a87276798acc550e8b8ca842ce964797e0af4b28d561f35908fd65f24f60f3b1664b5f28abec15359599f28ac2c555f28ad2d0f11)
(br 80
(br 140
(k 7 10 0x20e3ed0eb31e640a1a24d7ea520e42907276f99392b28c83c4d532d0ea2776516e51a4f4d349570c2f3598f311e611172752c8449d35546968988f24c23ceb471132712b3ecc6b721651d3f7da1eb220c8b06341adc1470b9094d08bb0d1e2642c96a7efb24e8baca1cd21167da16633cd4b15)
(k 6 9 0x15220ea9aac450128218c7da1c93cee6a25701a289abec8b1167dc362a42c88caca30e630afe5a17e2774595c0642f9))
(k 7 12 0x10e5fc444e521649132fdf30d088a8d1222444c8749b24224ce2250ea959c64205262cd1f08b59a4e423ec9188759a0f3b888af4340fb34a050f1901d55e498d33d23567216484395e10efb1475134a0434a4f210aaa1d0244c447da2286a45f2ad0f9127a28f99ca26223e5072cc2ce425fcec59a1d260637ca4422cf259b255f01)))
(br 89
(br 92
(k 7 12 0x8d9e71911b9d95f011568ba4629c972be171128288a2e4454745df6465e61263cc8f5794319404466b21163992e8123aa99ec46163e444c051146cb0cb479a5b191f241e0246e2241c43542a5237558cd2c20e1849779d463246e0223d1b88cf676871f644496bee2e22c88a7e4653c2bca18ca020ba348cb3d88a1e162bde6a30186c33521a2be2b417c9350a99dcb63313)
(k 6 9 0xa11517db244edf25048c89356c85931320221619e76a18c8338e73b7ca9489a164c84bc2c4b8fef3119859e68750879a1d134844ecf3266430d1395050e0fe49c6d0b90ab443c0592af))
(k 7 12 0x16251bec518ad2845094b1985828d128aa1ca57dc74af21a908a92c4a18c8ad08399895a8e8751a85f3130a18e9132027ca4df628412e83c7543197990b0a18cbcc80850a4e324b5f2fb528809430b232f35791127ca303e49745cedf62048c8aa9865a8abe50110f1185a4c2768149bcd72bf)))))))))
(br 101
(br 123
(br 104
(br 120
(br 87
(br 131
(k 6 11 0x939279da1c6484ba464ec313107b29ea3a8a6f94ab5222b49da0c97a8e9a9359d95340c6394a45423e4988d258d23294aadc264a12462a1424cd64c72465a2a67f2a69131e630b)
(k 7 12 0xa2830b74b9f3030f9488f9568ff4cc544d6a63e42dea6ad0632dea6c98aa071f10b4c85bca5215686b1f5222a70b2dc4d96e486167b988bb09b24e9ba2cf20fec32de52ad0b794a4450dfe4b53185a64264918596ec98a89142c4a850ca454cdf3148addf313))
(br 97
(k 6 9 0x12532a44495318da2a755ba8464889be41e4ff1556a8c45536456161ec2cc54fe45497a7f0713f64c4d4e455071e664c4d7e9d)
(br 127
(k 6 8 0x10b438f721122264c93fc5490a2abf2565b92547ca1c555ac714d15db9cc6420f95bc6e4a4fc5bc94538a7858993e5365bcc6262dc989365bc4e2abb)
(k 7 10 0x132971294552e9311f06b81bcd2e8723e7d89fd8d3354e0e41cfb47e06b716e126ad095a3e8756cecb78a9311bc418debb0bb31ca398afe169b09b4385b1e4fe1bc7ca1d463cca35f88723479a6c1233f9884fd32872465a27e871326f0fabf90c2d761314dab49515a2f857e52ad37a456f13))))
(br 100
(br 87
(br 126
(k 5 6 0xf92a71512f171225062a245f313043a74a0a466a122c3293134ee5b07)
(br 138
(k 6 9 0xa345c19522c30756188b2867743848b0d17098c3522ff31c9c818879d83194186d0dfe14386a45867f098a1542226650ba3a86527698a0e970d48adc8986d21491988992067f15398a466f0b)
(k 7 12 0x1130838da273126af907b89a747fa163e63e1865b8c63d9f46512e22e7d7c9548588718e4e6d86ce48b93549c5088348ade0e41d312de2610a99017cde6345e6291122f985cb489856adc5bc352e09936c34938915bc4c274850de91afc2e6321)))
(br 78
(k 6 9 0x2627997c7e95a17d761179fa3e87538909fa935fc4c8f87b24e85cc64210f138abfc20e8aa4c9713189a2aa35f83f4eb1524e2789fa1e2b1310b8a9357ec1d4ec3)
(br 93
(k 7 13 0x908b98a9fa22698c852ab104c86946c85fe7a9137e886bfc37c2c4356e2626f8591b42d2112736a430d455ff530db433cc2f8a2a2b317f8f91b4df1348a9c2f91e1f35f42c878988ac2c95922fd5c90d12f1709198c2deaa3)
(k 7 10 0x121454a0bf4ad4397f1311242d175fbd44b61624c8713b7d9fc7dc2e2a23d1347c13b8f89da1df66d8bce48ba77157eae442c47cdb0d9c9139690d09186a5c42cdb319087cc4d1f7e86f2fd0d2831f0638f97e3fbee2ac3))))
(br 125
(k 7 12 0x49d868bae43f49c821cdb318ac2d7283049a5c3f63e87131859bd729107f8aab445c23cbf9cc2c11b2922a968ca8948add4ac717e56828e72bf61a7423c9717d0e5b8930da27f0b2fa1cb7898992c48b817e633985a75ea12e9122e27e871468f85c54858978bbf572bb)
(br 95
(br 78
(k 7 10 0x45496cc44e506a514a262bb898f52960e2569c8f29b8aa4c8a9314d9074c55e262bb7a84ccc52152931262af08ba0e4aa505f9894af59cc2c14b3992831e1739226fd988a590892aec92ce62aff2164a62220f2922a949d68e42c85c951f9cb0c42d4a42c94c1d862629cc95217f8fd1fb311332120e52ca626f3)
(br 93
(k 7 12 0x12d0f72110721679cc4d244df2fd21a0daff9084d8c61b616af063579374b8a88a84acc7859133ce2e6d98a6c898989b616af96a649c87ea2aff1073cbd52648442d5f1515f2d4c84b6426d07d4c9251547d3cc5536b12161277fa1699146938a898a543ea4c8ba35fab9)
(k 6 9 0x8d2e4a530c2948aae4f585a0c28e51e6e40e16998a9fa216c32e40f6794dac442a9506af2168b8997f9ea5195e2628abfcf55890b22e7f92113b36ce6172b10d4852d42bcd4ac7)))
(k 7 10 0xf323ea52dc4da4e7eae45b88bccc8fb0c47d6f0348abc4c5324c53616f03579037a8fd14681a1c935caec1650e4d88725d5a61810c7b3fc548a9fa8303d9fc618a88730c90a527b4eab44b84bc86b21871594818e6a85c54fd7ca455e28cb730c20e79aa883ca483a068ba16f948abe5aa1)))))
(br 124
(br 100
(br 137
(k 7 10 0x484da9512a911125c8a9add0b4354e2dc8d56ad448a3e6188924431a35fe2349137856a345c942fd24278b150e254b510e78b14629fab918a5c90b48aad1e4545694321142fd3c57ea3172569310fa57e632114598bc51a1e33127a98ae5220c542c849ac541233d42bf542af)
(k 7 12 0x2acad15a3f572b50c53f57223420572fd24278b14285fabf7f840942fd12ac540c81a7a4551222a895f98d86a311a2444f50b214544f676fd508b725a9ebf5724246d22e84a074f4f58a2355aaf1724ed2d578af2d45a8c318d5ef1988c5172b50aba9986819534ecc6af8fc1c98857a462a2bc9a98aa316e918493126284a045390b5ca456b0d))
(br 120
(br 137
(k 7 11 0xb52164c58aaf01d48150a8e1642c85a856a2ad8b2b1315386f5089b1314a6aaa15a885d1c9513185936a15789896a55a2457cab98a544f4a9cc4c6a15ba444c4948b798b352a11640a6caf0f29562aec6296e4d898c845b4385fa2421d1626cee7913130d0b3797e8151862a2c9528442e62812624da16995781367798a648908723662815a93d0e23fd0c619fe9b13f50d4d98c2c494468df3145add22ad)
(br 131
(k 7 10 0x7f2fc9da17634cc5a89da5e9b2dd5a62c242455643848adc55cee364b4122831226398c6e164d4ab2de06af085ad42373148add1242c85abcab08dcc522b74ab34106af2d5424c4b52bc42d5ea14888dcc448abd5ac3)
(k 7 11 0x4be06af05bd1c915095ac325e959438a8aa8f2ad13651d3b56abc2be8d2dd5a62aee36ff05698a8aced035782456e55c0d9a1569512ab707f498a34392f18f3b4d8c75bab414663aad1256b161218e51afc63922b710648abc28eaa46c31cc542b507f24521a98918196a2be815190327a9c94b1223ca0d0f4363ab5ff1f)))
(br 90
(br 134
(k 7 10 0x4d5294ac4b93184848a14618915692b5ca5ea220c50a62adae8104b9a8a44a18acdc1fe12136411632ee1250c9b8a9652226c95add422444ba34368bb3a87548a6d73410ee20c83a44204ee3fcc3a193b30ea2ad3f8ff106af10e98891899fead15a3fe864ec95bfea2b94687f99498ab4a15b8770bb98a22b9172a12225c87b24cc33ba45374b)
(br 86
(k 6 10 0x129212a8cc44849b8991142d094b911223094860644e2b3723e2848fc46262a31b47c57d365b8ab30cff2347fa6cb7aec4e634b)
(br 92
(k 6 10 0x2628ad0d0b2c623c4dabeaa91047a6c2651e4d926bf98aec9694221661d1c4bd2685aee6307136284817e9311375548c7c42491545364b47f957317ea172b)
(k 7 10 0x44c334618fa0ca5a5a7e83baa74b25e1244d0945cfd0c2b742d9b2b28a3f4973343f63e2dc7f89d2eda29426e964f25c83a163ab36aa91113a593144e8e2069b0fd619842dcafa5a06910fd42e7661c1c0fe5b95f4b40d2313aa885937311362aaa5a1dfa8596f1314b98bfe56a1))))
(br 95
(k 7 12 0x85a24509727508921681528fd42d728310b20d1226d324547fbf542424fd5ccac85ab42862a7e87eae5062167956abc2168952842e127956b1c4961643492a1b0b9d90d8b95a4b5321fe8ba170914a4c51afd5caec8988f90645e62a544820657132221fd031f2a296846c4eae44d0b7ecc52a44c16f093f63e8310b98aec51445d1afd4d951262fd55cad72cd)
(br 85
(k 7 12 0xb91130878fc258a508c55cd043f5424c672af0a0c7e1252885a5b314c8849e55ac71093f48f91f2b5cb34172fd8f91e44ca0c7c83836c4e8226c89d052d4acc48984b5315b9fa4dd563eb96682a739319f4898fd57e6e2172d52c96c0eaaa129681ac626d5536ae4858fd9da2642cb7a788598503839369557883cc49894b252130d22a81ab58e91)
(k 7 11 0x92a622bcb723ec366a5442cb748891126bb83885a3e564ac439265b986918fae42164da3e915c8fd1150a5aacb4f2085c1eab2d30a0c8aab441c9b155899078198e8a8a88b18dfa4944d89b45ca7c0e3e11733216c340e0f5596a455ea1))))))
(br 99
(br 120
(k 7 11 0x26dfe55c240ab4495ab784cfc15ab7156c584cc49585b9fe9dd0d5b1515625440d22ad5b843a26164751166bec266894899a19a8981829aad44c0dfe2c47fa247993650dfe998ac9495ac65566685885a06910795ba16ad24a4c61662bcd5e4a51112b55879122895b84cabc4692aab79c959a2762ae5679cc44d8255073b4cd6ead0915b95679b161307)
(br 88
(k 7 11 0x22a98abcf527241cf23d49144c442b6aa3cd2b9898a315315552b7a9334ad3b10e57a773786844a76c58fc2424cce335064d5224dc52c4421ca538c261ab511586a627f90d529037a88b8939da944ebd62211faaab44d5439da1679cc43ccff0d0bb8bbd612bf16e558ad45489439392dc9f96e8745c5f96a3c8c51e4bf9cced4a7a848bd59afb)
(k 6 12 0x4ecaf86894bce62315319688a88a8e696ade3f3127241e06f51039bc35221e640e3ead043bcce22ee623cc8390611f3b0e2f39baec1ae830348c356a41cad09596cc49d87f79c357f09)))
(br 129
(br 120
(br 131
(k 7 11 0x5259a951865783fbcd9a48a843255ec50775a94217e2fd6f13226939dd5a0ab2deaa9116ecd17e5789ea456f134aca4334c39786196e55d5430caba4ab64e2845b9863b95515f452cab4122b78993d66a5653111762455e2455644caf24e910bb4ab356e2dcaf13aad6184eb0c2654993abc559765f8a59fd5ecd79c943cd565b826cb72c92b295255a25ab72ac4bcbc55cd58b09)
(br 75
(k 6 9 0x1b415af32ac9c99294ade3a2de1295094a556e10eb78e848c4450c7586fb25e09548adc44aac56bce4e2b444aac22536f306d44ade3a31479a858725)
(k 7 10 0x1093345884ea44cd5b84a932cd55c94c524a6296a569761fcb524acd55884c7d254f44aab56e22729484c51622455e628ff56c969a7b08f7991d5b8ab19ab79f83fa22c33351d7d8c325a88a3ab723a24622ab0ab2de534d89826c7f61afc26d7e3faac3ecab488ab8eadc2b5fe61a8c798f35884aa451d5bb364a89)))
(br 100
(br 75
(k 7 10 0x3896f4148490b144257262a048e927908c52de12950b54557225652316130725623a93abcee8a8915056a4748fc9e4216a7117238c9c55b1438922b784c34628a09acc59682be16558955bce52216e97c9c0da91aac2c62c5e12f5)
(k 7 10 0xb93d43d5465b96b0d11f172f51413fc34c551c245b9421f6b7568ad5a8265ff0d162f55d818a7748c3444d0d48bd55e7b27247cf5969294e85cca56a8911630caf508fb036ac54650d257208da0a8ca110b57a5626a85972af3ba461b150915793a5a848ad49d10d48abc95948af25449c7d16ef516eb93155e912761307))
(br 132
(br 90
(k 7 11 0x5841deaa912c241eaa8108b23c9114b412c9111164b9c692133434446195679d04da186799173ce8685d2493a175540ae4b0a423884dd057210755d173524f4d48426ac33bd2c3fcc31865912e619c4ee5cd05222042dd4a4d9c5630d)
(k 7 11 0x1765bbd43d907618955b932c524e47d86206165bae4579411378aa0eaf0b723e828aa0ecd5c862a1a6d2748e9e6af0da7ab356247d5511f4dd5f0d08ba166b57bd43d49741d5e5ba5522ab0af28cbb15eada490b7a8ff3ce1a15e6d41cad3d4799770d588f505da94c6ff09566aac86a3ec30cd4dbcc96c2c4aadd72bf))
(br 136
(k 7 11 0x21d172245ba2ebf1138b87f25eb743bec4899a8a91d21a62d1e0eab0c315aaf3c8a2a5a8a92d83abd2217e893ec619f6226273f4546196f074e94349c41d5e52986815a90724430c872ae931d66a843ed4641c36d14a35d8a315628df66d8a90722aa120eab3ed221f6ab4545096e2454755c1d9a1b4a5087a1bec55c1ca0c356ab9)
(k 6 9 0x434f557aacb52fc869133fe6f1516a2850d3d57ea520e51976284519862a22a5922b0d09741e5a95488b71e641d0ea109583aad9a0e2509228721af30a11c49186b0c869dd6ab9)))))
(br 134
(br 90
(br 100
(k 7 11 0x4252726aa0a433f27a52e564fd5b310a730cbb988619272784c1c4c52b50572972562128710e48a12a7186973889712f2b5c92149c90cfc48c54ca12f210ea40889a1cc338cc55a8b12e277092bc9f8872be2b130da4ba2ac39a861172bb2761fe12899175788d61838cc5ff15a1861d7448c544bc861612eb909330d2258c24246964bcff12ec32c6ba44c7fa5f4b166d252d5f54e133129a58c864e77)
(br 92
(br 59
(k 7 11 0x1849125641e77510972ed1a45616474bb5443198649a453644c44ebe9b0a53192661c9c7fd0c54d564ed26619ff51a5cc4a889350d2724f512789324f0748c44545134ac899874b4d92b2571525ebba1831986712042f8934ba464f09)
(k 7 14 0x9110b8ea4f5124e25c5fd0c7fc9c83c2ed245c6f186959ff4ba8cc4a192b93c243c87998751388419e7511c4529e54249c478fe57c55220619c49e7fab4a1aed2b2863fc9193889a1c630ea48b0d376915a2866f22651a1c3fb0e8e95c544d9268b9434adfe51d1d61d466250d2710f4120e49a2e2fd875188893a041fe0e9115a0bb98a1d364b9c6128b))
(br 132
(k 7 11 0x25c8b15b31292568b28115126cf3479764b9511135d9e68b439c43b88712e7738879abc3895a8740d2c3f94d4855115b319384c69a0c649986ff9b9643d9c5164bc9322aff10a8a92ec31fe499861fc9b2c89730ce34125e15e638b88350dfe1fd2f14aff49955475874b3ba4412727489761fd02127458bb3ba1c479762eceea526ce2b1)
(k 6 9 0x49c97564529e5290af21cfe4d8ad2969193a2c18c878e922244f223a4894a591153f83694b595264e2931505d9dcb3314dcde42b1))))
(br 100
(br 138
(k 6 8 0x2c490962af162a30715390b30cb95193752c18e4eb957a44589721c4b9488bf22e21e76fb51848a842451a770614696250afc50ab55e8b)
(k 7 11 0x578775d95426685bd4939dd5e7b1ea186c5b088f9887fcac5396ef55d8535eb31579b4578a7628f55c85318a5bcacf54a862a8c619e6af3ba5c3b848aecf644c62bfcc349c3b97f310899dc49d3246afe62af16e49cc59baecda0daaf30c628c52dd2a2ecaf3ba452f2111e41d314c81eb2736cc4a5a4f074889516f210af3d8f32de0e915d89a898ce58a939b54626238c9c4a91730d22c52dd2f09))
(k 7 11 0x2c47d92eb90af0519866258a82bf0ad7d86196e6d0c3295fa2d7315045682af0f3a083ca6d415dafd624549714a4ba2b3750c842e4993b8839848ea6420f3b419e6b128225cf291578f328c7989b90946bb0fe146621e45b9b68245cff1769b1fd02b91434cd060da9b798f35dac57f09)))
(br 139
(br 100
(k 7 13 0x48a5c1124bae4af7ea4284a043164244c4c102a35ca3a24652292b98abec2e4c525e12f5091518c54080b53197ebf4515e13a7d2b4c54587708b3eafcdb210ee5f927aa8bf2d4af17e5698a8b2fc24938af6290b49cc5408732ec8590e9d2452b2d898a31762bd022dc8116e9596a4455d332446d5782464e629b547097a8a310e9d06da285ba56722262a911225cad5f731)
(br 125
(k 6 9 0x16a488fd2452a15a12b0b51a4422cbb5fb34b598ae4274b52b44aa4626668891155dd2466ce562244fd1761b522cd10e45ad42050e62a8d7311)
(br 150
(k 7 10 0x113130f32ee4a12a99988bf2edea44e22b112b5a88fac4589224b85dac57f314a8976292b12ebb7ac247a9114c4a12fe260c26695eab146184bb528dabf23e7aa560a6c52ac99add22974a84bbf51312ef513f89c44668c51470b4890b5acc502b9)
(k 7 10 0xa12249fae54989c44408af47d73091424945dc4cf58891f226ad10222e26b93d61214a7e96ab1036c2e620bb18e27115a9fab902ee27110db314a86d216a32d5021e7310f398a74b508b89a62bb58c26aabf))))
(br 144
(br 74
(k 7 11 0x2622ddeaab15e2bcbb5fa648f92d5793112d989e6af2922964a7a82ccb662bb5fac49b8915292ea1093cc493a8c5b98a97849612ec5d851e4e5da3b4936cfc2dd3a49c1cd7ea311e2ddfe5faecdb3189b242745d9226d8990b4b90b04d87b798b65faed321e6bb2ac31afcb764c4e62f1)
(k 7 12 0x3fd7f1517e50c449385d95a979d93b4ac079569424cabe4ef38a9fef11620bb3e95ab15f8f32b4bf294569e7311e656c55422b44e9425698b3f17e3cd4326cbf508a19643ccb7a49e49956c5451d5a509e61365f9e6a134879a8457cbf9d9fe136468aaaf79ab533317885bac4a71272dd22af0619fe632dd3abf04eafe628aa845fa620ab1506f3cde331469154c56ead0ad98b15931307fac57ef5))
(br 120
(k 6 8 0x4c49891264c750b24e4c5362ac55a5d8b0928e47616628bb29c3154eff10b5d9568f07d3361655d36bf98c4c988bb899294892f668559371f3161242484855a76629b12955b357f07)
(k 7 10 0x25a10b5dafd297e9071560f37ec4d0b5fcc59ab909d146f520e16f31899fe9196b248596e7984893b989632d062ae4cd478a38fd05564c43ce0e5dac47fa165d90b3ccab2dd9ab95f88586d4cd6f3120ebb18a49e62a326651a5d9309)))))))))
(br 129
(br 99
(br 120
(br 132
(k 7 11 0x2cd231fe858b75989514658d264625e1e5474910b51d55f2ad03e512ab518b72ad2a2cca4c8d62c51277996e2dcb12fc47d6e16e794dcbd5a0915b95695122b162c1c2acb70bf9cc2c6296266c8e3e2fc9f17e9726b0719b2393828c9f23d624d53256c8c5796e4c93628b1f3153f0718a568875a8ad5ba5e5f01)
(br 87
(k 7 12 0x48cb33e416256d294895b4a5493c93d4cc9e47012022c45891a5112a751a2ab9c9351a280c2d32202cd9488726566314d109190ab5f31f0a29fc6b18b11978ad0f2c51e680b3646247452dd2f8f83c9629f15679a54ac92f2546b94a448fa664f07)
(br 127
(k 6 8 0x48cb323a2b646598d13142be919eab5f31f1622c4b39c8f211f4fd8d2d44821d213cab5f22c491aec3e4f2ad2cd3325)
(br 102
(k 6 10 0x1670716e4a4f94fc7d1d0ab9184396e55c7d660f32ae932d444525565b9672983a5494855a54f20bb4f9570748c55976954c84fac4b311fb1a3a47d3eb744c944a51222479588b71e52301)
(k 7 11 0xea809e58a495014caac1e58ab7202b50aa23e9725f0748cf2ad26a92825d6e1ac895a957299e8872ac83adc4f91e5bac4f253492a7a9712b07344ab2c65a9109ea4a8908956933013452e40646404939372397858adcb30b128cab858994dc8e3f1d)))))
(br 104
(br 95
(k 7 10 0x7aaac83abc91a3a7f91d4555e9912d112fd4a8ff202af4cac442e2a246ab1571d4d91f23b0145455c1d5e157077a81373992c8c92c55fe9d11d8a90b4ac85aa30125af3428ff4ac56d1f318594d9554b6171d055d064e556170111a85bcd3aa5)
(k 7 11 0x8f10d5d966ff24e3d4b314ab796a5c2829d1324489548cb63e1214ed0435cb448a9a839fc504f25292d48a0f1f9387929e3fa4459a0e9d7a8a5091ce4b241cf29d246838f29509d8ea640fe591f2f59ba0e4544dd163e1fc6b93a455eab1177e88725a25b1f43a456e21c52adc27296c7c7f48aae4e46d1d49c48adc1f28f96c5deafb))
(br 88
(br 132
(k 6 9 0xc51ea6292412257c3646434f51ea6290748e1a799bd442cdeacd2862ae3e4788f918938fe6514a7186ad4939278392705547c8e0213f2706393a16a57a92320e26495919fe1abf)
(k 7 9 0x334f5455231eab304cbfcaf8a8591c448e4e85d254abf0af4c92249c2cadd4ab50af49e463360e10d52afcfb438fb8b893a4483abccd55c449399a7e893abca4b36461324eabc2764e225faa55f848d222468bce54b271418f87993b35f61122264e9111e57cfb5ba94838990779396431a3e46af13d328654891e44b356b01))
(br 124
(k 7 10 0x1569131445c48cbd6b011215a8aac2d7e4858a2fe0f0915a27291505215a8484f2ad5f891132bf92bfc7d88fa16bf047ec69b44ad45a91f55a4602cd08bafd4a3ed5a2ad121c48b86b4f4294d7211213f96335b366eab23616f2d8bbed22f5)
(br 128
(br 76
(k 7 11 0xca55c8415e4ec855625e9ece41f557213cc9c95a9e25cca52449d4f5694f55c84f207797a3ea7b148faad470908714a919e64efb05553b2752893c8d5e49c369945261a7924626e6693aae4d42d8e243a172732d5612bf0b3a587da1c85afe3a21cfb2725f87b11e79274526ceaf90c8e4e45d2729224f499083fabc9b5fc8e12b5)
(br 68
(k 7 11 0x28a3f54a24f414e8a79238fa8e12ab09d9383cc9c93bf54a2dd9afb055a6d3a1555064e9ca7493bf54a282ad05053b5593a16a584847d3621c318d69f93a16a566afc4d94a978fb4397e14abf05bd6d3a53d2f8da1e3a16e91cbc26d4a43afe122128f292872dc1eeaa2dc878f92347a6d9ab5)
(k 6 9 0x15b2715b090cd8f87983853e4327256a7c2449e52cd91aac94843a5c4eaac27d1752a4679938ab2dd9afb05948d5e13b273349186b2cabe5207f23c9cabe4f2324f073c852cbc90c8e12b5)))
(k 6 11 0x81839075f8bf242b0838afeab1f569212ad8a484bf2a207f26cafa8cdc2ee932790c8e1a21a3d93ec521a8fab441d8ab7035a966e12791c34f590aac1c4a692791c841de832f86ad52309))))))
(br 87
(br 131
(br 120
(br 126
(k 5 7 0x2ae3f3528f2d1221e4918098a49d432919a12a49c4ad8d432916350be67b23)
(br 72
(k 7 12 0x4ac8cf315a4a9a24b42b495aaca5252c892d142acff135084ac263eb711f80943350979655a5552a2042c4fa35cd6024d455652406b25927a16f292aeaa955092f4b4439572968c9c204953a8793269a4bc2ba599bc4c4b96e959492748d1f25a92ac484a55e6c5)
(k 7 12 0x4952947cf2ad2c43c9f218b4748e52a1264404d14c9272dd5a234b7508812c4a1629247992a27cf3509298084f956c515a4a98a4f52d4a46950ade2625e9ac049195197ab44ab161217f2f0c9a9aac80c8c91956f39383e98ab110221d293cab456d0462899296919e55a54c2ae534748d427ba29fc9489984894adca48b240c9c8fcd6022532720279cd542b5)))
(br 100
(br 126
(k 5 7 0x10134434682b111d809420878ea74a168afc24f019aa5a4cd4740448b468313)
(br 90
(k 5 6 0x91136b1282ad0f32ac87a0ae494897c9cb78e8aac266b01)
(k 7 10 0x68ca4688a1344ff250d1284ff1d172315ea314d12e468941344f2f53f8a0bd493b44c536cb41734134666474ff1506b9a96e62837a045c95ab710ac599879a0421d022e47d315629f2a2992823e95a9d3fc24509a224ed11f22dd2768a84c59690d1135bb462a25e9b26a93a5e7d12f868d62dc6b208b749c20cd4faf516da092f52e1a3eae41ae5e45d294f86b22e798d73536b161291)))
(br 90
(k 6 8 0x12258c2416e91848917cab4889132dcfd7ca8466a2e15a7f4391d24556127a0ca5e6b91325088bcd6961fac306558adcab24ef3a0884cd494bf4508ab35c9e4701)
(br 95
(k 7 12 0x264a11622b50150a2c93a04d1202173114051a19b012ac84bcd37331625c9367c8aa91a5ccd52780941689b450932172589a250c7450c04849094eab50e4044eb4556425e67f05cc8e0225a8712aab30da2fd)
(br 85
(k 7 13 0x1011479b84a986824744347f3c87d6698b4788a02b90f27e8a39fd9a1473fb3466a562280889bf5f2a113a4a8869e5366289d8e886c74f312ac5848cd3f47ed0602b10f5848589f602445422850d10f1f5c83593301162809ea2c5365bc2426eb13e909868878fae4da1f443ae4a11426b7c9113e486aab094aa444396228280a7443a464e05c9fe821fe5a915b8f92e5fad1)
(br 80
(k 7 12 0x1f280a149a96e629e4cd23e22f114a5013da82490346aab7314f28a9011a2809e7591a3294e90166ccc7c8889f29f28b473ccf213743c45013cc91ca53a5462a4dd231294fa47112a301669fc919139b9273150d26e4de528b90e5912731494a2ea3ade5a9588a020871fd3794adda24947f4d43fa6b2d7ca4480893cf480a6ecd94826f458ba473d44df2fd)
(k 6 8 0x66c44489fa2e59af91fa2e59b0103cae4d14889109548b1612404b9345fa09562c244abe42de3e4a58ab90955bb465a97)))))))
(br 143
(br 104
(br 126
(k 7 10 0x10f1d2465a4e53d91a5c4e52d48cf24b515203235c9f2ab2021e49509743ae491ac672bf04aaac874752e59a464e4917cbc40fab14d87d4b94225c4b8f69b28421cab4b8f64e6467d4e851ce4a6c8522c9)
(k 7 11 0xb3143157fcdc22ac93c5fe8722aab1153e5fe1bc579188ad1d561f28aafc36a4248aac8a85f48b262e122ab4ba6c28d7e245921231d96843c75e290c2c5055610ebf122ab52848b0d2f2712a4884b6527ca454228490a54949f20959ca2a75a087f96a455626c9703ad042e4eb393c9154b6262850e186429164889a44488914752a9705767b1348be5e2b7))
(br 120
(br 124
(k 6 8 0x13e992444094727d3248a54484fd4f93d4893526cbf13e3f68e48cf5fea11fe9094651c814a92150b14438909e4915b8a316e91123217f89928c911fe858915bd5612ad)
(k 7 11 0x58b14b7142fd204628c55092f569227e8c59093d26c42e0250afd020d28ebf44d8755b98a914aa5c7e93d2b5024a8849466e3f44da7a812552f23272648a148e52254cd25de62b44051a56b243f88dac8f394a850e28c8727a56c2d32b3))
(br 100
(br 86
(k 6 9 0x4bc0539061a0c544b84b984792ce0242c9b10e7f28d0309046ace0221d02b5296425274b9458a879425f231430a356721)
(br 95
(k 5 6 0x8d28426d214b9f2811214c91a11a658089925d726d)
(br 77
(k 6 7 0x28c62c8491162918912e4a18a885244797ca7c1465745e464851315c214af177c8379e479c852e81)
(k 7 11 0x46967010915b9fa469f42de427ea8424285509224bb144f8b53f50991847647394842458b09368fd42421d1a4c94321599942c6723e49790891a8c9d25c8d24e469f6024b5153f48a8917c9175992f215084695d27107171418a8fd7ca1c9c9fa4e493d061226b418a995721029f2428d1fa90a843da469111790a5d8b4f))))
(br 124
(k 7 10 0x5aab5011094b8ad5a88499a952b466c057e811fa8497e2b56a4245597ecd18456ad68233602b912a234b526e025053d0ab2d4ea9b5c835ad55a910ff3c85ba173d488918a84f95a809e44f53e80a14b1a0244c96bfe7a919088718c9b2430b15ab75a94727c9ea45faa1)
(k 7 11 0x1e6a12fc27cf35097ea521a50c5412d4aa452e516463f450ad566b908eafd6216a9b11d58afe1a2c58a12740ad4915689124648a82246c24daac584ad4088748ad41b5622172325d02bf5cc2448972424cd3293649cb7294972cca392e26e2f4b5a88d49c9096a971722654b328b9a09b57e4e4fd2524a5415cb34628c54bc264701)))))
(br 147
(br 145
(br 134
(k 6 8 0x2acbf0b1a6b24266922ad29888b1344265a279122a12b6b3b269b2113d526024a5498894909b64d3642b5)
(br 122
(k 6 9 0x5592309282c90c984ac45f9464bd3d489492c455a8c55afe1266c04968639c92e245922729d24556d114f3c8ab8494f0cb4907d23e7a23693014c83daad6212e3ca643caada321)
(br 158
(k 6 9 0x2d4f14e4669fa5aae4489a32919a488a11ac815a8ab7ed8c4d8b51629131848b45562d5330b10a2c42a9e25aa642acca91478b110a99132913e8994a54321)
(k 7 10 0x485472425fcd49097f3925e576421a2aba08b9282a89f40f6c990b142ac9990a866b4f0b128cfa508ab28d8a2823da74c9b3899274c99782955d9c965979949c9ee434916a1926516a649dc3190236a6c55b454645c4c93a7727294b0c4c9fa4eaad7e2e59b55))))
(br 75
(k 7 10 0xb9122c913a1ad22d1122f115b7883c922c52859321122244504da48c257224592242ab2dda2f517268a12908a12e56a344b542457eb6a6c85930d0a14383f4fa50a1d216490b0fa50a1c859ac85a8e1330badc85e20ca50b0d7f01)
(k 7 11 0x10121a2be658090d68889a4442c8ea37ab242e64a8681627f3287f3bd060207d4e92a58d0443a45a2ab0ab30e82bf0c52b5e22c5136490b508b12b4a13c486a26c9a69254053d0b92c4da6521a859dc3c5423264a868912c5eb4d559ec68843c85292b494a466e1430d143015a84aa44a12821f53a48b45563d50d28445cc647492a1abb43ac44e50940a830105985892a763a80b457ea5)))
(br 139
(br 128
(k 7 12 0x2ca34285f29b0d626c8d5087ca5e9f841902b51cc2c9b1724e8f966a34fdaaafc3e86f599f242cfd0fa62a12792fd2e1334bc2459ad4fdb68c52964cece42e9e97242f927909474cac91fa26c5cbf67a0f2fd9a88d048cf51a62a6b217a85a9dca319a3e94f47a6c489621473564b161323)
(br 122
(k 7 10 0x12b2d4ba469109b3164721090b15221e644eaa91558bb2e4b15fc244b50223446a664226cb7234ab48be44a68a244558f35106d3e57f0b2de5a90b44688d1428f94884da04b1216515353e89714697a266d62a4612c9)
(br 137
(k 6 13 0x35a46235547419a489faa51fab3889433f4b390cdc688a3c45099f8d152aac5c8b356ad429576bf0c584892c84c53f566c9122121a3bf5422e4ad5a97e48592f9)
(k 7 10 0x66a8491172091aaa842fd76246aab9a2c447fa3a518790f29d2de8a48b447f8d12845554279a28ff08d5c8b76884dd55434548be42fc8d4b47ca868a143377fc84344a18a93a454509a29d518f92cd15151167459bbfe4226a3e98b39344284c54bc845152150be522c9))))
(br 127
(br 155
(k 7 9 0x58ad450922c9272d18ac3468864acde2455f3130c9598d18a9617c85ba1c998684cc8c489325fbe5eb2122a1b6720fe48c559228a911925fc55f2788794e47894246a64315e215a790fe9150be4a88a2b15f259b264325)
(k 7 10 0x3442fe6af90b396bc4a58ad0c57cbc4c9a3c845f8a1a2648cb592f51924256a17f09109598245e7418ab265e4be4213321326470d09d244919fd92132b318af9788a1b247cbc43e59278a350e08d2543fa8450a45f2f122a234a10fa917cb256f25))
(br 151
(k 7 12 0x909ea455928d1a280a825282ed1a284ff417c8688db254362a871ea3690b528444fe8724b0b7c925434a2b462b370bb0da57408b9324f543490c051a30d0d2127886d809951585a5c5c9a248468c5444d22f91a27ca272d50858c347cc056a1e4d1494284bb2b41bd76344fe9189be5e24344864a2d52128491869ea4950d68a5c246261f4912850ef90d19285ca44a1252d186c5592b7)
(k 6 8 0x3e4589723e51568ce47cb24868b1345ea1eb3913a4c87f50b2557231a21fcf12855a21a50a3592c3109436468a8f91a3394564b0b)))))))
(br 95
(br 102
(br 92
(k 7 10 0x25424f2341d2a610f327e0ea10b54caa21234aaac5ba7e8223e8948c4d93f0740c2495a2a11d43a84ab27e0f1113e26c9f449171364f957279189b27c40a860f010a096f098f85595485a065620499136875d8814f89f136811564bd1f4da3602f9)
(br 80
(k 7 10 0x20eab21c1fe0f1d0fd3ca7c8e9e623e9b49cfd4f84590ec310eab26a225367ea7cf383bc48b855d244fca64e528870af99d864f90f2711622d03174486724e4a5fa7910e4f95125243c9cfd61a2c4d887938f33fa060f01)
(k 7 13 0x10710779976f50835294623e614f840d5441c861e4ae8598640cac90902bb4a84f850e2f215da65eaf91074c9251565556e40be47984ccad565bc1d2a2268fadc26d6a30d0b51851c7d3f3d1864f96f2544bc41364393d4fe2ea5408b721d1f2467ca3c85a8c93a2e554771fd6e9d13e4a5451fa5ad24b208f9e5365bca5f20cf692830940a951301)))
(br 90
(br 92
(k 7 11 0x45bec84c7d011428889745c4fe2e295239398e030b1024b5417cbfc26c46a5e0223c9740bcc26e4264ea52851e2026d4d844c9d074589ea822067294c0440bcd2ec31424b820543012b4fe11b01445761d483102bb9683cd76a5284f214a770f3a09414d6026d07f4c85dc9d0b5285d9fd2e81848c322e6b0e23fab475101358c62026b18e2e7faed1687)
(br 128
(k 7 10 0xb13cc275124badc3ce0e3e49d11d31a2d098b854c63aaa24f95ba6c2648ba2450c1c5bbe62627e83a644e90b1b4779fa263a2744c8da49d030710297127408ee8984a1c4d9fa21d1785850c5c4262e85a1e4e112775ba9423a85a46894b82052e5ba2421cf2f98f81dcf24e9162bf495055584a264e136891094ba042c9123591d50a2e0ec3)
(k 6 10 0x111226619fe419e656c4bcfe3af11fe1163abe5863c48b8e8f179a843fc47512c3788a1116ff116c37c85b90e892041e35543a6612ad0a126c3ca956258491c844dac6130d)))
(br 93
(br 127
(k 6 9 0x1ea84ac4b91ea1372186b243f53649d253f5214eb441370d5884c91b0d6486d5c8792e49d06d10f0b9ba65a3150794d8594383190ea6c9e12a512b4387acb62ef9)
(br 92
(k 7 11 0x49c9788a0e9f48c43c2c344da51c5ca096221c4dc5e22688712c445d0e10e9985b44db1520e4b84b9fc5298c388fe614390749e461c46112e43ccc93924a38b89398c93a1c439030185880c5c4352f370794dc1de70924644e6e1f60e26c7dd3c308db2d0712267d4fa2e2efd)
(br 82
(k 6 9 0xaac243cd238684dc5d0b24250d518b8f585a1df242c43c9e02990fd1258b8c7274f89d42486a4a794d84067259242809e47aa0286c250eb1)
(br 122
(k 6 8 0x96a47091f32120e93883a4e9daac044c885a649fa0e874eb448b9412144ac253ec924e49c9b8492d09b91c260eb1)
(k 7 10 0x19278a7c83899568f386c2423592588f15688d4e87ec1c7ebe62e3448aa0eb1107255624eb24405e2344f14ba0e3462a998e85893b0110758c3424e992560e7c92ead84a1c1f31313e42a55924dc84c5c80c9c809e3074c9070909f64ac9040c1cb30122e89a4ed14e86d21b150fa86c1d629b)))))
(br 120
(br 75
(k 6 9 0x10b09564942b712f47d6e15a50cbc1fd0b508fd42c68ade3f3f43c7480893a168fa1d5b0914544495c841f7274fe531d42d42c3)
(k 7 11 0xd11255bc4d0930c9ba4e4d49b109a6c9eae49cda44c4950956c9c5055743cfcfe44cff7e84fa3b250ad40612619fc8e9fefd5ba245587f27c508faab2de261b44bcc92ab29938a1accccfd618b70c3aa96e2acf3087aaadcfead23e5053593c06130723e495fe42c4450931a16c321684d364e3fdf2a3))
(k 6 8 0x11314b013247f986a122e558285932761b441e5865593e7f852b0c64aac80a7e4e20d0127c4b50144b262eb9)))))
(br 91
(br 102
(k 7 13 0x23e3fbe406d8fd0511404809fd1a4a9071418f8fef948ae423e8923ef980ad45c8b30b21e692a512f4593a898089529445d1f969124f6021fd56917cbec47c3e63e9f12f488da4e81bd1e8f98d294fc95124951f1f626c918fbe4b316623755474b3929f626c94a4494a92fd2528ea8e7f8fa24a39292aa794f87f44c9b5d87cc7d252ab2948c1d2a022c9d48ca4b3072cc9793a23d1f23eb34fa2602f1)
(br 90
(k 7 13 0x116f105983a3e1298396489a25e23ed1f23a849f645cbc45c4d216491f3fc4489496523137cab43895a1fcbb3b8484f29b25c4d8e2916483264e7f9e464c241c44596642166722ee12a558c3407dab5227f89852c9d071f21866321cfb52cbc2750e10f1d49cafc4d2221ab152cfcee0b152a3c4b94b3f1f71703fd7cb12cc1c4892e5285983891225f32f45c04406b27f81a491569fe26a1)
(br 93
(br 100
(k 7 12 0x1073e626439131f2ff3ca6c8698a908849f6f54347d0f6c58990d26e7f8df131290eb4d86cbd369110721b093d486a6eff20e97a432744d224bcff12f48c1c974da544844ba0f013e91312f251e248c1d2a9d21a27cff3d90d3462a4bc849fc3ea7e0eb1)
(k 6 10 0x614ab14d10a2cbd4a45d137c89cc0562122ad68bec4ba1207d95537a455af98984d95f48964c51334bd3a4a9294bd5a22697a458b098387b12a2455af91253ca9a7cc4dfef1))
(br 78
(k 7 12 0xff44ca10164ff29484424fe99cfcb3898949670912a59c763ead1425692f44864cbcb311264cfe263244d95a12e9544c7d2f8e8ad2b68f8da3fa25ff2523e1f69125e5f010954bc2c94359488495232f6184fccc2c94291156599427f89814b2c9fc94cceaaad25299a5e9ac061307)
(k 7 12 0x8f12b1f2420f2c5369071399ea425544fed73d94c7c47e7264c952a252a13ec0459ed1d2943896ca52b1f68a44929f64a4929f687978508da4fda2871564fc33d8e5215968a7b3f43936958fc7414597a249162890a7c9487568cbd42c30916295a21c62a44252c548c7d2b09)))))
(br 127
(br 120
(k 7 9 0x4caec2856a3cc9959c7c132b34a94219cbb62c4c3453a4c8993cd624dd772518a3cc51ab479ace3e2ec752641769966cdc1123da65632792a7c5d83dc955a494ad2d44d48d92aee7e344b510b908bb92ab5f212d468bb7ec4c508a15a9471f11f518d15d85d99256d9d373fc956687)
(k 7 10 0xb96687ac5d76f913ad11492659aa118a45c3e63e875c9274dc243519b90d4864e99121929eb1707ec4da2454f92ce4a4e47ccb5ea2132786a1d76c90813e5724845cc24968426aaa356848cb572f94392117226a90ab50ef989893a2c5693622e4226e82c909b3c9460ee715887f4d4389629b29b2743c261ab5))
(br 131
(br 79
(br 102
(k 7 11 0x167010ce3fa3e59ae43e5220ff094056247c8fa4484a2294a8e2ce4647e5a7f5caac488fd3c9230ca9ea6e91d1cfe2447916621c635c949559fe223f52780a841f5222147e9e5421fc7926449d35929fa8923e939fb01111103254d4fe7ea85623f4449424a50e899fd661367923491c041332513729aaa5576f1)
(k 7 11 0x244488ab3f4fb13166588aa90e7f25d5a2549162c2462892c4cb32b53ac31723e412d97b1523090f23f52a21cc596ae52e3e425a9197962b97d8f510f1d25a7eaa284ac44262e3f6bf1323a3e9365c85cd44f9488a89f43fc050d122c584cbd9225f0112f48b14254949fa928667daf89162c4de2bb))
(k 7 12 0xf314a4b5721c47f26cc5848d132496ae40feb364c250f2f049e021ae12f3172c3978c93e48f92f93826e967ea24c98ec041126d4689acbcfe40529506364f459cbc7cc7e5a1772f45ae421b2797c250eb51e625e6892af321d5a1229555879956950875a86f21d5b2f84856542874bd86f1))
(k 7 11 0x44d22c9112475930120289865225f647d011f31364ae4485ea13d93a9f010f94889190bd52e2c44394a25c9ca9523010917abe43f6262347e9f2651e69e7aae5f62e490c9453d2e25d09439724dc04484fd42566485f31312225cf984bd592bb1f2244892ce024449e967015c87a89b80ac45892588a02445013e52251ae55647d134844693689c444a5fa93c0542cd)))))))
(br 127
(br 99
(br 120
(br 76
(br 140
(br 89
(k 6 11 0x55024a4b53cfc8e4253f22cd213b239cc6f57a54254ad238d21ec569bcbb2aac44aa8c958554193b4fdf687)
(br 125
(k 6 9 0x37cfd4e950aa9a8559fac4a322a98856955f22ee7e8712a1625da2e6a7c841ac67e6913f48d76cd)
(k 7 12 0xaf2b49fa549fac44b6a695afc18ea641b342d4a5a0ee60af5fad46d254424e6ada99091a5e64716a1b56212ab129caf798335f2b52c50608b66ad49fac49fabcb22bc4ac24a6cac4a90f3f3e55b4313d4d60e8a935918ad7cc7c106b50f337906ad438af4a94628c688bb458bb9695f5315b430da57bcd7f31)))
(br 128
(k 7 11 0x90cc4b31432ecc63f9431fd633f16226d47231625fa470726a3c92357c7c95a7e50e3e26a9896cbf938b107d9a936a391c244ad66988a19432da1e7e4e5318f87d926b113149afca3938b3908579e41555d9aa7ab1131848f257a8e470b)
(k 7 12 0x11f2cd0713f8ea24242af1e45f8bfaac263ead05aa247dab50e225464b50922a8495e7d15ead5f89b0b32ee5a57c2c91a170709dd563f094acc4a2923a8a4e254b10b2cd9f8ad262952c418e4e4dafc538f35787d5db360e2c4bf3e5218ac945781773f2a916ad05585accaf43836aecaf4a890ab483abcf20aaa723aa1abd7ed1)))
(br 88
(br 121
(k 6 10 0x12527a90c041e53e1e5274922a49c5768723809f6839fcfd12384b14448239943c964c52ccaaa92894993e06936d5423aec91bf52b19)
(k 7 10 0x15a8928c2b4bb9186959a548385328e469112320d5a42441cfc58d07071165dc8c4648fa330941acd2a0bb8c95b153154648d1512a122791230962c1c2c883448f325176358bb3347f1949cec41a8649462c64928c58ca252628ea1c2d3b16b62cac8c841c64fb4acfd6613f44c9427d1256c662a87))
(br 86
(k 7 11 0x4c443926173913f8ec644854b22d3f98be4519193e65e41cf95fc24598b221c8123421c92958c845cbc877cb449f8f62347b918aaa9a98a04871ee121552433d3190f1f495f2912329391d123452d47ca5e466965f956c607318e5e6f25e830c643afe1221c959fa248f828e1739918419e693a8b079291f48cf99087b1e64849d9f34b4d9563248d2b20e50c51ce5f228e471f27ea6c661279)
(k 7 11 0x3ed199fa462469dabc57bce0e20c84bcc9c8f3a4a12815991908923a693a9e6a71314dadc4660eaf68a5459895538262f34ac655e246a31074aabcf227c9fa1251acd1222452e0e51907579e483a62919234c63f0948b143cd4e24c484b284a46020c63a9cc93232f32020ce638cb34263095fa6d12b5))))
(br 95
(br 104
(k 7 11 0x990f38c93b3116322caf1e532435190fa79589311f53b230af9c93209979c363221659265194ea944986727d4a2ec8522caf4c93909f21df76908727d134113e5d907194ec54262798f38c9a54e5791f41c234b244cc4ac8aa21e63194e9231239cc7d0710e79cc48b90e79c6562fd)
(br 88
(k 7 13 0x1c44990e435e6a509393849a963210ea5858a509d5dcc5e610b4ecc44cc342ee631991c8480824d2393d242b64f1f27649e46a19e73124f013889314a4492a418bb49cec45927388ab2310d4c6469586b43676f30833cce2274439cc8b56d0e322029385c2498917286872569192b98bcc21cf336a242968e21cf398a5632fd)
(br 124
(k 5 7 0xa385ab480ad456c244c5fa84a248091f8c886d448cc862a2aa56977314361299)
(k 7 10 0x91a4f490e293d5456c7c959e6185272ee4648e3f3105da4f2191c340f3a19c4aa4855a48d3b4ac918c293d0c9dc7d024aca32569cc8c4193e18d5b433cc1c6469d855ad86128e9ebb98c64296c613e634e88ca945acc41e61a15e45ad663239088cc7d3114d51c2cf310b26e72294c29392766c8c5561679826eaea32726113522ede7706d458f63c935524ef2791a661301))))
(br 90
(br 128
(br 144
(k 5 8 0x4f532b31e64654a26df34b1394c50d4889c965624f438d7442c9bae9649eaa30d2cd3323)
(k 7 14 0xa724c91163458635391f49a2426448cf94d92226d4b3913252cf4f22644195d49a2411256937433ee722b424cc28998be44e5124cacd0e52c50d0e8bda421d135d0893f96f395882ce728906344a9c18d4e911f22331f2cd129366c6c265661331948e5e21cf313f2aaa5a1c644364f2358893091cfeaa20672a0a259b09))
(k 7 12 0x242ad0814c65e2ed9a2b417c8738aed1f0875dace431905d9c50e1065dced23909154bd212432348c344890679893d2d2309938c261a24c90a641e66921ccd295266513a438a987b41a46bb4c89929ca5799c4256874989922ea712b9da4cb210e46d9a934188a964fb79a2632b123624266a6448502bb8c848d23098689ccc509123150998cc855af9))
(br 125
(k 7 12 0xbb0a35888b1194590e7952c04968692967221c83668792741667f1665198d0216eb1aece48c9224645296641add12cd808792329d0955d96e2956259ce5a20c6ad25aa50a1ab5228710a11aad48a8c272a580b35f31b13e274875689d0e241a657621cf352866a6411a85a8d5a917c8458874f93a5a4156a319194834cac5a315)
(br 140
(br 65
(br 88
(k 7 13 0x1772d0d3390d21cc2ca766205f42cc44eacdeb2105da72694a93a0b4699d8698b86952de6254988939f9b49d43bf4247434ecaacfcaacc4c2254569e421c73448734a9b49d9c8990614cab4952757709087368f3428874ec542246d28c388572ca76760f236adc714387116532cd)
(k 7 12 0x42456be43e55927642486128a84993b214543152a28caa4ec256633434a6266c85150c53c82a93a30ced0e1852a262c55199b095da649896613eaf4e856c342bd3b312ce422bc4c56e1ad5e957e85790e9d2662ad1))
(k 5 7 0x1213f515334316427e92133532bb22aad13148ca513ab39084c52abb2cdfad1))
(k 4 5 0x791faa3484cd24a7e83cc3642d1))))))
(br 120
(br 104
(br 87
(br 76
(k 7 12 0x4942da431947d0712a9092192a3e8384dcf2324bb5fc5453a6ef914b3c92a5fc1cc75323e9ea965f831d2c64afe2b4310b48a8a42d19aba4e49e7a1dc9120f453c83c90a634a9270d2216631990c8c9ba2a2428a95c3f9dca74d898da49e94798d5c50a63218c86f23a989ec48a63154861713055216ae50d0b4385b5162646c4e90a2ac6450c2e42b3)
(br 72
(k 6 8 0x22683b2442d1f9e88f907434389190664cee421e4358fac9899ec9193548d1b928a5c8e3e11f5bc945ba167ecc626f9)
(br 74
(k 6 8 0x44d591e5fa18ca9a267f276fd8cc1c898e64641e577353196e4651f0c65bc6c9f931a5c4cfe47c98c6c9ca7b2313e5dc4dfaf9)
(k 7 13 0x811063a8871d63248e4e9f0ea408f29b07ec4d0e0a39d4d34911390d64ab94b11da591d9fc4cfe153aba7f132ae1d67f3d7e89f2b643193d91b55c5693f130d32105d2163287598b713e5b16608714c7b3ad1e267f13f27a9f89bf5f2a108321c98c84c21fcfd409212cc4c52f2fd0220d3e1450f192c843d643e94447ca6c86b27b3c83f50e3f52191944858fe7ec1c8993b909ed929d))))
(br 93
(br 78
(k 6 10 0x464abcbc4dcf64993279c8441d229f113ab937127578a8fd83afc5f8814d88d12a35b2522a72567d93152c3ee2b632173f418fd1366d49898a0f19799190b28d0b2fd0ab964c998a6e2687)
(k 7 12 0x2269f22679836c4d0ea722621d3e21c8d9ad4e9106d988f920e6321c8ca0ef34f87ecc46496354498d2d1b4fcd26d11b7ca454e9508a9673741d3e27e4660ef30fb42c8ca4292a34dab34386d0b32fc919aec6550fe1fd2b1b1661b4734acfd4e990992352244c9b23a4c62a1e6430b13f55cab19438f9164790f2237317ca456ead))
(k 5 7 0x398ff1b1ac46c43c9e424651b19241cf3273fab448636b3286499862243194343a9ce6bf)))
(br 124
(br 93
(br 86
(k 6 8 0x10e1e8875acc50920e5f87f538b54249ea4a55e625543a649084d90f133f887519e45390e14e43cc6164948d94b89cc48dbed6e91)
(k 7 11 0x21c1b59aa710e11b59a1c51a9cd2654cc641a487468988da48a9e164d82464b1b44d6e11a4dc942beae29d46554db1907326c8736cc5094c82af4991c1d1316e4f89f21d072369fa9d331966a54538c64f8a72bc2dcf29bafa760db1346c794388ca0eaf184fd0dac911944d07579e52ac5))
(br 87
(br 137
(k 7 11 0x858cd8c9fa9512ac527ea10794a8aaa8f194c898d2d234bc7e8ae8f8ff3716d9e9317e931236334750a7c4949b0fe53a167ecf54291043d1410ea7afc951a26c598c73d62b242a84c9564a26e519e4998a8995647d9085aa04a1037aaf472a96a999893d11a5bc944696e85cc522ad)
(k 7 10 0x2644d97e167579ea544d97e55e7aa127ac512a2793e52d6326e5bd4c8aa7323318992168759ab418a4da8c2dca74d8489555b218dc9496a76a58a2b164a4d52d4944acc63631485ab45688d62b2647070458ee66a8d2a0b38d90b9fa9612b3f22cb3a3a850618659a8459a65234f82aa812656b311311acb34c9555b19))
(br 81
(k 7 12 0x899334728ebf14224298c4d1956a1c262892843e942235123f98ab311a62931496862327f3168ead4384c56a892649125648a842d46d9892ac908d64b142d51229b3113755286a0a9a634089b23522ad53c6c4c89510ec56491b2843bc656a037c951907f37cc6364951947cf242cc584a1d5a4657f57)
(k 6 11 0x508a1a1cb7568cd264a108143ab632b516e59864a9c29c3fa6e2659a1c21ccd4493319131488b78985b91633831966fb3fcc440c650ead16e1675912b34a6b552ab3143a856b1b))))
(br 89
(br 87
(br 76
(k 7 10 0xbb1430b17615b0ba296a8724a838bb8ca542020cb3d8c92480ad50e232494a89f2470151cd4324ad89a0249491c066a15aa185835976470ca569dc1dcb62e6872768da266b23d1c284d22aa9c1957656cde3321)
(k 7 12 0x90ab48092a4f58a1fa95839250c542c932156d24809074a95b090835193a6293f48484d252a12a43cfd2156c644066a9087999490ab4566167ec1c19a7f799a6923f412a7f7989ec7d0e1fcad9bd5c9ba766694628e2a27e37350f38f91f13f13a38f35389f2b66f2106692a6119a7f838592026928e61438348b30153cfe32a109d9e71328c2c8899669257d012269db164287468812355ac9))
(br 93
(br 67
(k 7 11 0x1fc84ab42b4a38cad41fc558c8551fcfa4fc7f4aac43f5626291512da4c4d1b11b378fd2ccac8098b2146889a428e9b52ac902cd7e4a95a424c48ec049fa5a84cad2185931495019a8849572d4ab3b46c4696a51cac0de46c4c9b9f6468df593695920438cd56b3f08b34895116ad98c863299)
(k 6 9 0x12b19b19109464694a9253144acfd19799250da9512b194ccdc41cb1799329f13a28d6a4a879a34af9e6956484b51b2433f36a543ea8d32a7))
(k 7 10 0x29cb7038c043fab48ca850eb5087959062dc50a1e021428779b34588a71fcfb11a4c93e5b898809a49909553c664218c93324225324853550893458ad3fa1d6a1162d52180a9c4a880a5719508a11fa5945a1c9f66c6c18c31a64448d2c9538632167e8ad8c98b2113f354384f9dc64864a34c515b194d63684a1eaea3)))
(br 79
(br 144
(k 6 9 0x404c515ea112a3e9424545ba4f4d569e42bd1b5ba4e2bd8ac91155193107b17d92c51154feb298c6626870bb2bc579545d95f31246cd8c88cc8e4e99080a32b12b64e23e47e4e7b57898c6576f3)
(k 7 11 0x9d1629103eac4da488bf2c5fa8b1fa4c64e2258aa31074d949325fa23c4acc6320da3d9468710e84a458abb0fa1e509489120b2af5083e9869d18a9123657a845f99a51a26e2112a3439232fc4fc4a98c7991abc12a669b47b5391919aa70cd254c70791aec4662a91a8d321158f85b314a58999f9555ccf27f83abc26280a663a8a8a748c62cde32494a5c64316972383aede735))
(br 74
(k 7 10 0xa71077eafc53c6c285fa26cfd5895a8b1075f93143913538a718a8748898c65fabb064912324a35f2654e0a731d2c324c64cc9d7e17662932a791a8c5396e18b1319b195d8b718a314b7928c58caecda192b70995fa8c234b76489fa9cbf4caec13b3b2648cbcd767b9885d9e62ec8b3cd924ca9c3ce92af15e66c664721)
(k 7 10 0xc91497ea84a485f90e9914e46b26625bab45ba3615a79c9e2b251134391b4fc6696264c8d4e48e6a5b92393c042c4a39233ce4e99478af0f33d9a429b013db35421e65da6429e562bde6a115e439022fc899e6874cab66319))))))
(br 102
(br 124
(k 7 11 0x2353eb9202b507eae6327d8891094b502b94056a2327ed1c4fa031723e4851a4863280d5d7ea317e7aa023d53223246d048140572af172839ea45e02103015a8f54047eae57e7d81073b16aaba3e42998caec808af27229d1a5bc056a123352dc598915396ef516f017d841acc41adcb54045787e9848d4fae421c835c8e290a66331b)
(br 144
(k 7 11 0xa72d412abb8ca645b93e2ec5bc6d664553d233015aac422cb3203513f45892357845c8d7f27a49322bc2fc588b2a795848d3f89cf41ec53a955f4d80a2c9590153841a1d4640483202a78d830a1c92a7b0157acc30d163f84de26536465957a7e32a1)
(br 132
(k 6 9 0x71051a056645c5d9472b5fae438851a549f04396e514aacd7227c5b90eb358c6410744cfd6608920547175f89da87554e49ca044494140acd6b01)
(k 7 12 0x1469512a8ba7c030abcbb4396e9527e36b31fa4f8bb0368b2fd9fa368359ac42c9fa0a72fdfb2b4a853cfc475faaf05a9468741c6d66186fd1477e9863fc9c9aa4e7eabc0c65996e6a4adfb1b4fa848c88928651c6451afc5b94e23de620546fb2924f89128d0252436a7e322bc44a9cbf27c4797e819cc8e2e272918a329cb77dc5c4e56a17244a1cb77d8b51626d0db2b8cace3701))))
(br 126
(br 93
(br 104
(k 7 10 0xb916221c9b236af4a8874e88713630a5421d364fae51b190d223d318c9317c95e2aa556624c632951168d5c90710e79cc40db314ac6562164ac8aa0ea2fc4cb695663194eafc1f53e042ace2e9f5882aa9c5990e9f4688741c9e8fb134891511f230a791cac358fb13087418d63ec1d3ac9)
(k 7 11 0x21d164252abf988871e69f11e4fc5cb324659a568b92b45d7e958cac422e52d2b43a9459a36322cc8f5a922f920e41df213143acc43be56a03686321cc29595cc489a5610f1398be57e0717ca1cbf0da3088f4c57e9515e14659cad0e146b323d6a812628b88f0e243cc5f22548759a3632b91664b52b7c84fa458a23d0716290a2c8aa0e45e469f047ae5025548f46be4172a3408552e51a58ace32c9))
(br 87
(br 104
(k 7 9 0x1073990a9527443a2e11f3f9dac449e9248df227f13121a3a0c42a7c93c7632a109528443a763a2729d284ea47c8a8eb13272318eb23b18870f24a919509d64ebf1218a9f25993991a0e2c43290aa117e90ab29d8c859c8448cb390a144e8a14294148c5626c9)
(k 7 11 0xa1424142b398ae45c858e7a2473d8392389a151550be49093d28521598a17c88a8b39e93d62c8462a2af989850acc96be60ec9044e7e8164879cf49bc4c21cfe53cfd420b99ea26c927e51d3d42879cf64ea10da31448ca593a85024aac62e08541a541272ca953e21498c544f54d9894b2779a8462942234a159b2642314b91318987923721418854fa8450b25f319))
(br 81
(k 7 11 0x5fae45c97f0902262eb94f966c91426486484c502b92856a870a18bafe96f90bf5c827ea5cc5425cad433a2ebf7c862c84f964c4c102875c883588a14a820e62a19085088928592a7598c52cc23d2752d02b90892cd924fd0631436ae53eb112a40966a18b850afc409125091518572870861025cc7c9f17250afe97171022154264a9df319)
(k 6 9 0x464a139a9c2c4a114e818c81e6690f353a9632a190a2c5c8c98dacc5c9075088710244c64b9095c65315b8a0aab13091319174b43a8636f9))))
(br 132
(br 90
(br 134
(br 81
(k 6 8 0x4ad430fe4dd2c7717e91a87570818f847a0577170a599502a714e2fcad2465299502102a716280a4cef27)
(k 7 13 0x1e45395a127433b972870a738ac44994e1e4b13b88714ec9102b10b153d2cbf3985b9e41274ba1a1c48ce2b115a53afd17270f21e57215a79c84a587749e47014c85992350d4b15b273195c3197ea710e7f4087f4884099562af0874887914b4dde68709b38ac448d32bf45846532264e2875990714b4397f3511741d7e41cb32950e53c6424d0e5fc9d02bb))
(br 124
(k 5 9 0x296a3055502a38f8a30b7a98ee51d2cbb98ab415e28cff1fa5976b9)
(k 7 12 0x194ad17629a9956cc415b93c8d1e52c2664f2398c045ca622fc5d9e664c84a1a624c512b18c8bf26a9fa3c8dd5429e964fe6b4317e2c4bf4864731809272b4b90af2eca39a823e6b2352c3b9125fd564f0102c4bf93a9d162b4bf52d5e23d7623ca5c7d471940c5c133192e456972af2aa4ad35486331b0328e2998c87180972bb438214bb40c64448449b4819c889428815dc0546b3)))
(br 93
(br 100
(k 7 9 0x27cb32547c92a4c53e59ae44c9222452ac513b4d891a6321458a3243234f90b31567010b3518c50f69512ab390c641fd36465275189b28d624c4919fc2cd8a48e4f2118a93a8d324852a1314ab142424a98ea65193191c9d230d)
(k 6 11 0xb31667f08f40966a3059a1d322cc8f2c62e5bc84958a38b893c8c24f233ce631990848e4f210638b92393a8e1a5144364611793c8cf398c856227c4f891a062ea35c8146794dc35f2bf))
(br 100
(k 7 10 0x3150146453a32a320e98849d7f31808bf204a31b6321b4b362c5c5993f4c4b327618a8598c8e0222c7b18a6d15a42ace332115a122b93160ef903fa05460b690947271fd3228650e4e1374191923909ecf2146b10a5c86324053193a64da2dc8ad0c1b6623e8cb2713136b15230d)
(k 6 11 0xa306d4f92a51d2c1474b8b8f390ac43ce3280856c64a592393c04404f3254da51ae479a02589729b8b89509b36a04a184da4f019194b79a641e66d4dac61a2e485ab5f2bf))))
(br 104
(k 7 12 0x2649d0b7a9ac424cfe36ae421421d26226874d9e56212186a6242c91c9cdb69226a5a4648e4e79131428b94c4db194c849d0bb4a64929e42aa63194eafc5892726c59a62850792fe16939312e6326d4c93149c1cd1f0b1134c4b69b4e890a9689cc48586d4c64f0d48b240f2935895a166871fc46527439b44793e49d0e794c84984cc9cfabf12641a26874e85bc4d22fb)
(k 7 13 0x21abf262568989b485294ad1c61a07d9b5321e5e6594f88720d671910e518a25889f488b35a84d5274f9b57e0b13f96a4f871106519e7312c4db0d0e258ace32b90b94653e162b905aa9c873896226643195989093138a343288b1b66299172b113e9186b245c871244ad7d82b5f6919287d99271296649257d9355464691868295332114e294991e6ae909c632f9)))))))
(br 131
(br 99
(br 120
(br 102
(k 7 11 0x4ed2ab712aab1621c50b5584acc52524a98d8d6e910f623e5f9f43997e9555cac13319858955baec2c4445294a898aab2944adcab9984a86358d8c4a89918cfabb91a7c48e524a50b5b92340885a2491a7d6248d0b4a52301252525094a52a15642d5e9924e85a54899885789155c9e022ac598b32bd1a95112b112a2ecaf3ea664af3)
(br 87
(k 7 10 0x48aac0e679568ad137aa86bb1a5506b700fb6398afd5a404e659c2c314f22630b3152247d3e314b180c8c4887d1193fa16ad314f22630b1194c55a4d4fa7f5f88c964929f44952240b15620ff271671913b4c6321e612c542d2af3)
(br 132
(k 7 10 0x29cb748b148c89126e02b503ca6d3e2456e292409f49179ab4598b7156799cc99a76aea6d5a1769f122b72ac59956f362a5427cad99849ad4ad9d91979afc49c22c739396f49569231223ea6b278085d95b3b0d6f38c84d4fa9313e89254918932de7679a458ab1)
(k 7 11 0x40bcd5a5a96f2f15a5b92d55a5422ca9ac679a2280cfed22033f4b4abacac422cf6203595889f1fc99c7cd1559014a56e7912a27d7e5a8404f2b72ad8a23e8591f18ea62dc9f2ae66919e55a2175525e4fcac20d3f631015593e5d8935aafe629b))))
(br 132
(br 95
(k 7 12 0x132930ab418465631d1194c5324c50d46562bb49cec8b8232bb49ced170e693aad624d498a029b27697c65274cccc263512c7194c89915a98a3281137012c6d2889012b458bf415a5da661b193087d4344f9773126215a5d93e7da48ad86ac49a863264aba4c064f2321a4e87d4353227657a666a2932f149b1cdd332bc7310d58cee32f3)
(br 88
(k 7 14 0x274799cc4fb3449caaadd2220c264e2bb0a535bce3245c4cc8c93bce021c61ab52628c931435198a84dd5512775a9a6617de6919f44aabc48cc62aa98cd50d3fa464e4650122f5524f2b2324fc4ad4e4ef31061fd2249d1956cece607d9aa744acf33ea659aab)
(k 6 10 0x9196e971193090d48aac4c8c515a2ed2a3cc62aecf323133194b88c8918689980a4c48adc80a322461af35acbc25c80ad51225a0e3554ac3fbcd565acc438a3e27cbb98c6532cd)))
(br 102
(k 6 9 0x2acfd20c4e8834caec46d069f8cac42dd222dc9f4483793eab7a8bb27e327ebe43e6464f44fd6e4fa26322d4bf2acf3262226ba16a89a4c8e4e21691ad491ac5fb01)
(k 7 10 0x156791273cad424501579eaf904eaad5e24eab2bc2dcab4895f2d4ab442be5a2d6022d427506af8cac446449c9f2171d52afda216a57d24d105f95b3b17ef352c65631516a2fd4a295f2246956890109fa991d27e469da2e4ed2357c6562fd))))
(br 102
(br 124
(br 120
(k 7 11 0x13eaf14e910bb4cc6421c9fc2cc30c3aac652e20d6609798a456e05ba46631b53825e62b72cd3e89041a5c7f12e3fa7d661fc4b8f29f12e0ff3f46c8b98a456e123abd1c55e469f5790b48c43abcb72260b73191a7c4facd7695)
(k 7 12 0xb32dcab2564fafc5bad44b8974cc7f4fae49197e5aaec224919e8972bcb51565aa44246975aa26622624c522b511398afc2ed2e2ed5e204914c53f235c93127c27cbb98ae632fd16a1735109f5d9564b56e917a89f1062dd76718c8af15e4f0b72e56b2b0a72bd3210b8c9f65aa1d72bb12e55923469235ca7c2ddf655855ade5a2e47dadd1a2dcb95aa46621554d84dad45395e4fa3663230b5aac66031b))
(br 89
(br 120
(k 7 11 0x13f10b9fc04bb202b72021fe120dec3232858fe873cd422dc51d0b9fa1c2171f43cac216872de7f0104b46bcd1297050ca51321cfe0fe214658ca84799fa30c5bd8e52894b9092c5769f26a1e695a487b21648e93011fa1fe322467f94a7c0d2949fe6a85bcd42af)
(br 92
(k 7 11 0x1fc3fa544684563a809fd42af1425581fe328d0fd3fa855e1fc6d4d5235da7c46a321768d8889f5090113ebb8d848d76284aba04718ea57310a18e977192768ca47017e85b8fe5103faae467d202891c42d66a45d237ea061297)
(k 6 11 0x4692f19119424fd4bad422e4a646fd809354fc2cabc5795315351d5e8d3fa7c27d2e27c4fa5e7e4ec30e77490d71757bf421e0251c5790b354fc6e32a12028488b1fcbb0fe5da7e32b1)))
(br 139
(k 7 10 0x143111338893398ae41764fac4459134cd3ea18c89744caaa5210ea127e333308b8ca532380bf44f97615e4fc8e5204dae55e4fc8e031b080977233cc5d93f335c879abc262af25d721723eabd629f5587a8f34ccbb988bb8ca64578f327e66263335dae57e2c4b92ab0117244cc41fa891fab94ba056b09)
(br 79
(k 7 11 0x12d14291ca44cd7228499ae64f111fa91c045f85dafd365b891ae4b17ec241f4a7489123f54249cfd5f8939fa8b5884c6469b252fd5dbc448c8fcb448cfea12462467f50cc572172810fe7a972b184836a66b103c96e36a18c88d976912641e6bb48879588bb2bd33251335b9233cd5e2632327e99a46f35da544cd6e48c6f20d62890fe24f335f82154f1b619232aef357a85e335)
(k 5 7 0x50a3e4b56eb91570913153bc48888fa62b984879a84bb2ade2bf)))))
(br 120
(br 87
(br 104
(br 137
(k 7 12 0x4a52d4c491a5e5b059d2d3f4bd0e5589fd1c46e5298d4d3e7f12f3594e2acff270992462a24e7f27e93a46622465b0b12a13e7f50855993312163e5293fa8522b70793253a05927c8b98d1d4228f314b52afd)
(k 7 11 0x4ad4c1224c5fb534aaac4aadcc307ea0cb3438fd2849125464d4d56106912a654d06a111941a556e28a7ea849d245873b232968ad938559cc8ca0d2a4544e922c39784aa0c9f9fa50b0d7f0b23227e4e1315d922631f2fd4a9275165f23))
(br 124
(br 137
(k 7 11 0xfd216992544685b262849fcb54088d2aa3e9fcf246498c2d3208dade52929641fd6e85cc522ad08da967f4894729c5693e7f2d6324c4569228c8ad246633f858b193e4fc8b27e8f317ea8423576568875353e176953c898a35922b4164613fa7d42c5)
(k 7 12 0x1fa2351923efd41850bf48cd5c8f83fab4bb8cd2d668712264aac314fd50922c302452ab7a98c924495050bf506324992843fab566879d8a761c6c9ea5e2ad314a83bab4a113148a5506122871638fcf456afc246c72f3183f4c6a12458659c2c6283168a03e9ad3e13e6b48a85fb631234b9e89f0c6a58f2999787f13f570f2fd2452b23))
(br 89
(k 7 12 0x2167e89f9aa8499119314bb1fe76315e6266163242967f9d8690ff5985a869211ac916a4068a9927627f19566162967f79a866a8709f2b63225a92a35920b3195094726296c2d322769d0a746b24234b2349013ce167ea86931304c6af197990b1fb3b10e10f579dc65091313fa3284bcd0216d3295)
(k 6 7 0x192848c931d4cc309d3c96252c589f4c564929265772305b8f8812458a1f495315762044aa647910e21c318b67993a84fef3))))
(br 93
(k 7 14 0x48c48d3f2b041d8d33438914a97ef91a2918d13e40b69b9650f3f858d1798297252c8a5ab662911222629156b456e2630b3f42973156936f90fd1f53ad15f8688cc9f9a20b32aa65f31923268a62fd192c53cc314a2a6646265f29b0e24a98a7c87e9ac5b91b3168a44a489126cc53f656689f53f1318a11321d22c526626c7d09548b164679cd53e1e68709da1d2a7f10e9f5984d9311e56ead315f309)
(br 75
(k 7 10 0x42c56a5666f90f3568c95597e25494add3e10ead25e4aadda3271561229b568ab628bf244874f85ba54919365bab41cd9256b15f21cc4651f1fe7679a1d670913e20279933648833ccc99facc46e8e166629435999a7d0e3465e28450be413eb724efd50b457ec3)
(k 7 12 0x11f093212ab21e4ebf1259a92a589335b88b16e8090e22c809567f3ecd61249cfd8993522d869f13e5b83e9fc9f89986b309f5583f8ab4887d4fab4b312b509153f4fabf898559169f12b22e4ebf61b444390921c13f1fe62ab8d87f09156a2d6f1322661afdf2b5))))
(br 126
(br 87
(br 104
(k 7 11 0x1923ca7499a449b81dd22f92e65a176f99188f9e632952aa98942254b922a27e4e795588524647506504fa9d0fa42a8592b103e9e53a1cd2a4884fd2498be44fa3b195085da0485284359420f693cd5413ea741f6829164c4c46450b25868b83ea749523a64a86261563ab248ea84939769585841a749525c5ca2e46bf)
(k 7 10 0x4c612b1252a125a2ee46b911316323808b10d71350b245d992162c5176b984864c4c2048ea1626a10c52550a5dac63210964ccc4f667192522fd139aa7b2380c5c0858bc4e322028d2845da557211b0105da7e2681045cd68589a8592b3048d1abb5c85d90b2313b8c8bb919933d1931340895176b948858e468519227cf245c214c70b2c72348cf4bf0e626e91a7c9ea44c942c4d42f9))
(br 93
(k 7 12 0xb912ed1172254b97c8b1689fc1a2955c824f23849f29134449e4643ae52e226d112a46501244d143ae51a21c5c9232e66a689098bac448833b450e48d3355e2f1364a7c4f92b1138c8711f49584c5d6204dc8e628ba5412a458c72398be44c4da21c48e628d3892b45cfa9f5c8274fb1308590f314a87d4fae5a2bf)
(k 6 10 0x212971090a780c4e7e44cb92025cc257e8b2260a59cc9744c04409099589dd2e02b91090e240ae52ec943acc45c8b2cd720b748cc49fa2c7f8997ef9)))
(br 132
(br 90
(br 89
(k 5 9 0x25c872261722e65f51439fc3b97215e24ca71fe7e0fe811c576879783cd0280abe2719)
(k 7 13 0x873893158c6421e629b056d544fe273148898a250158adc5392e5c8a70a721d7ebb2bc978ca044d889a456e2462973189cd448a6c554aad2d22b756897a3e8744c89a46bf10e5fa6d72f90499dd225785c9228b099aa3270e2b99da043795e773cd0e133311c4938932de9621d270e2b745a442bc978c899a1c9314ef33fa4e8197836ae42ed7224cc39385ca4cf33fa057e123579dc2ecee459c5630d))
(br 93
(br 95
(k 6 10 0x9f13e26d02f31022623eae53e7cd14435621ed0d4c9191729b24e294b12e5370d408870e71722e711e69b4a84350e5cc6491c9c4285f3ca6d3f33126162939d845a4c63918bda05e648df27f)
(br 100
(k 7 10 0x12304dc8d3f4b097255e73f13e2469f4d96f2f12a2ce5e5b84cacd5e0b64bcbc4292f170551e61a9a9f3234fccc918955989727c99254b18689548df27f097c9c578f397a6c2c64615f4b799de1a16f0d06357ae5f2052e5f0d79a9c1dc7b89add2a4bc97a2f331ea0be7d1c66245d8b131f29a9355c85d1c47d0fa559893352ca5cd498c9e1a44c9562c8d3e91)
(k 6 8 0x21c8bac4b702ce32870f29690d2ce332f4c84f9e43fa54314599fcc2434f32f5c8f31728118a4348698b2f91a7c314b7999e624e9f91a552297)))
(br 100
(k 7 13 0x15a9d25c5ca4427497aba67190b9488489be669b16261a4652e262dc80d9c4b85993d5442b166648d130851f56e2158b338ba7c3086d2fc3698c9192f7993e7f26d022461b47999a7d6252c5c8619dd4b32831d2cfb3524661c9cb709749cda18cf3a5b15230d07f4090a3152e296979574ce27194cacc205722dc7a913989f41fe5e89ae522f9)
(k 7 12 0x79a5a7c282a6aa2a5c34b330a5426cda1b53e47d2a1fd3386ac44c8952dc4ab15722dc09f8ba5646c548a5c809018992a13f1318a2831d3ccc2955c87d10d2e6962e6269f24e4d96e95488f3244629132972318b339aa7c4aa3a4cd3e48d554888cccde70d58aac4c5e6809625c8b98c8809e6b14d830ae48eac43089f9fd0226c7f58bce1a2b5f2bf))))
(br 104
(k 7 10 0x992e45997319438999731997a5c5b93efb13e23293c4d324e859a269910b89a669d5784650e991e5722dc5bcc4a08d698cbc2de631348b244648ca4ec91e50e1928ca1c9f24d620793ec4c1ee26af4c89327c93a3285a6572bf)
(k 7 10 0xb5a4820cbf3696a3cc3632b10872832f868979c5662cd5e1661e61b191e648848bccf258bed3e126a0cecb145c899e64348b9e73136a7d7eb913f4889157848c3444e625893143522b94f88c9c4af10eb92c566c9)))))))
(br 121
(br 99
(br 132
(br 140
(k 7 12 0x5996b2f2fc2256a1e481569274bd2af10f143a4e0e64395f17263279093123a86a9421d7621d2f175f84bab44348f5a95a2ed668711e8aa6259abc4088f0e30d4b89092a8acc50d5fa965e9909c976bf5290b4386112a2bea73917ebb8b8a52cc5dc845a9668122a3298a6d0a52256a22411e7395a1aa55f9073b0895a91578a2e5e48caa8d648d150e2a51028947ad44f95e27498a64892faae4eb1)
(br 122
(k 4 6 0x588b18b844a62b193aac42e2ebf)
(k 7 11 0x4492e27eb155c9c4d4f227f632bc5596a16b4356c9e421439088f5ac9d6211e1f557270b593a259b230449ec65858cd9189ac8e5e1324e5334499b558bafc2c4bf33616077aeb14cd9189ac742be8662a6b239782256a56cbc44b3436a3a226aa91ac64ef10951e646484979c56a1fd7e0fead27e12c7f9baac908ad12e5eb548817e473f18a3fcdc4ace2b526e97afd630d)))
(br 120
(k 7 10 0x1622555f19056963278abec589329092b09126a872bcfe8ccbc336462c45a962569fe7e1332357c9e3b0117e1124cc067e0b180cfc95a7a097b3cfe022ac9fab66327489271122ad2258c059a0bf4cc752f263274655f0b)
(br 104
(k 5 7 0x1e64f234644ecf54693b8cc348c842a957f0b1562fc4fd12ab4e8bf112fb46562fd)
(k 7 11 0x851e57e4756a85c342fc4bd6b0d528857a9270a586abe2a08f5a9175fa94af7ec6411eb17d83cac5561c40aa8f5293f4ba256a23a66a4eb50998e8ab071132652b686b593c8c2464ba3d4a7ac664209e88f4fe92b5939315257ea51175f83ee2f49102975ab348e85a956cd8b89ea943ca3244aac3364652912b593ac5fb01))))
(br 87
(br 139
(br 132
(br 140
(k 6 11 0x2cc4786348d7e8125c4b97f310ad458875984c93a287212fd4b5398c4ea6d02c92022ae999b6621366d3f447ad502b92e622d0d0f62d54a8f408aba665f1332f9b662b1)
(k 7 13 0xb940a6d2d1017e8992e4b14d898ac58aab0ad053d0c8f554ca56a04b38089b86ad425b312e4b14a90129cbb2e47a913aaa670b015e666d5ca6d02bf0b35698a42c9b3166213258c8c970db3112307791cd453cc4c624e5f25d368110eb380858c8c974c429e624da0443acdea4c453a04911224ba6c2626d48b161ac9))
(k 7 10 0x5fa164da8409b409eab927a94a42a191c9e02cd040d15923262612e59b2466864a053519321899290f24e5021728164cf4576861927d0f2a19ec864f238091d0a12ccbb90a5b13102205721164097d622424a93d40c8c53a949750c9e32fd))
(br 147
(k 7 11 0x2470113155c2480bc48496a424a1212f508f1656a3354225c8d2127919aa14fc064613d50c4c4f6464c613016490b1239e8952b6631305095a7b9883295cb4aca7b07d58a9e464b91f4fc05e206927e46f112aa68c9a1a630914391847b24ca2c52a2948aa46a68a75294d98a2ca694a9f50bf63321)
(k 7 11 0x2c633091622e4b113681036a054e630993f9de130d058c645ca329f098c86324657228592b37e866a630b2429f93d464877e850bf52e9f12e1bc2867a56a3297ab9133344688d56a3321809192728ca04c97eacde31f)))
(br 95
(k 7 12 0x186d12d4cd0871ce2e262fd42442e1217250bf53f016690b42430e327ea7cd178a5c2132f7889bc257219a4dc043c4cd899130f61ed629f84cde422c43cae43f8a525d360954c9627f0a54093e4ba6c3bc665f098690b13f4ec4c48c589724ecc626fd6885cc544657244c2352eb968bf40c27b25c3d8651f54ab112eb94f92143531262490b998b352a1134c9ec21e164d82493e32a51369740c262ebb)
(k 7 11 0x48455b453a8a8954bbc423280a2c206320652251e8b80c264e28450ae449cfd5ca5d9a1a264bf44356a45425487b7acc9092a9764c244c92966880bf572688b98c80f367172cd80c9c5cc652e1626891954572fd7da7d7717))))
(br 99
(br 102
(br 128
(k 6 10 0x7caad1929e224f98fadc4394e5253f273175288f8b198ca6a9e6f2ae473f58bf48589fa1cb7122ab8fbc413ab1245561399f912a38585aa3c48912a38b85f8b1478b1112a73dc5c2756248aae4727)
(k 7 9 0x22e9f96436a929a8a3aae7e8327e8baec7ac442dd122adea8c8bb8abe44fd25247494a855cfcb30f93a9228ea244fcf9488bf4fd3247c28d7f2d4fd1331858b7095599f2872ad2714e558b112aab4182550f0b5dcfe32f1))
(br 122
(k 4 6 0x439469113e5b851a7428e4e9155b44b1)
(br 82
(k 7 9 0x1573f0b7489bc8c8875bc7c465622dd229f0d15bc748b85898d3e45cab51858a7e472709115aa32fdf22dc5689f8ca16a313e24f0b8eafda22b44753b10a45ade72d128e8592393a771958c5445e9245e3a204a194749938953144f94748e7e27d3b4762f1913f9890b2323ca731793c0562fd)
(k 7 12 0x2d428d3afd4549922e449662028909559c65fa8aac44e9464b89d47d179896610b96a6418d7e9991f51a762ad104ba256a16e2aa255a455621199acec2ccab0b4cbc43462e2b442d46d18a9351638fadc0abb1c8e3f0b78845d460feab06558a7e4701027a799197d3e5696e48c57cd6a345556d126a9fa462b4d18a93d4b4792473f85bc64e91))))
(br 120
(k 7 10 0x8988902cc6d5643c659ab30ad8d91966be4939862364bb35662ecc304ac6d2e916889791f48c6c2631b48aecc3048c6d2a2463ecd7cadc22b27619152ec9724e439465dc4c4b8475124b89f8ac9d3ac3688ad3251f1f485a8c2d42aab67ebb30c28e3e5db35f2bf)
(br 102
(k 7 12 0x42e7e897ec04b908b46d6225d1b5cadc28d2712e51aed7e28c95284b117650962fd8c939244bb888a32ec4497e4592f3f1462248c9124654950ac44793189adc14e7b8987b91afd1727112112b35bc6e0317091225013d4809018cc7e362e4988b580822602975c88f94f8bcc41dc5398e5e8fc0497bd5231b5b85dae57ef9)
(br 126
(br 139
(k 7 11 0x324a112e52c64458978e88b25d2211e8b25cbf52c0415d16b91622368929d926891905f4fb4429d130114ec98992710144ac464a9d224645897f01528872971d23615e974f27f130ae35c9c22d9249d3ebf5ca8c589922cc9168824647013464e14b19166c989846d671d0b152d6652e5a4a6374f49c4665b132a227c9745afd72bb)
(k 6 9 0x4045f976b90a12c4c951acc44cc34fa3e2e4c325c57c3ca7c226ceab5c9872710b4389321c9f5caed7ed1))
(k 6 11 0x64c34f916248b441164fac61a7c9231730b68afca791e324b134428cb1244791668da7a4eb94f8d129449d16344f23453136ae57f17))))))))))
(br 99
(br 125
(br 122
(br 96
(br 123
(k 7 10 0x54a9c5391145d522228baa58a9f152b722e113391124ed06d15b91109132cc4329253cce44e54ec985a8c42ce65f844ce58aab09cb26164ed395493168b0c30c44aac9123e83137079a3ccd56287258ba7e221a48b8c627cca27d56899888ea368fb0c41adc8598c478a35f91f6196f3b2364aca3879afc6d254f97e8faae729b)
(br 129
(k 6 8 0x3c97f1d051a25565b8bf17e9b64d04559664d91f43d4627d7e13e9b2fe4af908fa6c87b155626cafa7c47d3651d8aab3c8c509b8fadcc30b73161f3b51842aad7f39)
(br 135
(k 7 12 0x93a8c559e453b243456e2fcf21a2b7315122c444a8c7954c4417e53aaca3938a0c7e2229c53a8c14ea393afe5af91062ad8a538a76180d68361aa455b14f20bf0b2dc2775b1130b2a4be41b443e61654a9c2f85597ca7938b79db154614e5195628cab52c2c55b157f39)
(k 6 8 0x136b727288aacf30fe93861a7d52628a527cab4d9e4a6abe7991f888a78b84dc949889b2a672a77fa8c93879c9d9232464add660a94194f1718a54aae22b1))))
(br 84
(br 104
(br 123
(k 5 9 0x13e61c6d1fad93b1870f47e7f3913f9cc4430cde4351721ac39f841adc4b50625a834fb0e0f29)
(k 7 11 0x4192b2d091112359ee5b5b13b3ce5b3f28a10b95cfe731103cc1c1ee2e45e0f2d8e92701acf74796c3d1f16e61c76724343f91f1741c51883cb52b1f94c0c30e1e0be7921e95a39fe28c79a544aa448fb0c5b98628c955597cffada7e1474528e9fce62220c47d174fcbe53d3f41a8c5451a41d9220f1f96a56531b))
(br 136
(br 123
(k 5 7 0x13e7931429d4629c9da2e7b418a761cfc2dd065593b47c9fc944fca58707)
(k 7 12 0x28ccd092a67455192a6699c3e63221d0738d444652a588b366a7441ab220d8a49566519624959a4e48d4652a187251c466c654f3f14627c7b3988343887619e412d065189f9397ca0d0e1625193e2a31743a0cab6288327d4e47c9f4d92917c94c5c4aaac27243e675f55a8e2252b8ba1d6623e3e55a47d668723e51d66ab0a79fca5871b))
(br 124
(k 6 11 0x47c96c5cc525b0f09b6295a26ce27908cc3d0217d37119878ff566368313e46d8a1ff1b4d9c6a22368348a1c20d8a22e8324e7fa2e9d9868da9d0211aad22522a311938881598c32454ecd)
(k 7 12 0xa721e1fe818dacc46cf783967290a308343853d7d3b51cfc53a972d40841946538a36292b0f0c54388db0d2a2b48151cfc4a84197687255fe18440a8c21e4a8da561eb3a8830e7e7166853879a9c2154e92ace5a08f4293a92acea30f156799063cd4e51cf3043d467eff59c6d6319))))
(br 102
(k 7 9 0x2cc4189ac3d671908359853c3c59a0d1207120e3eb71554e63eab24e7f851cb5318b88fc6c39c3d56a748be4488a793820d22a78d859c3c29e7e2056739928f313f51c2c1b49fa2547170488e6a78bbdc61837a54915589b0a337a9e2f1b9888dacc9b0c338a9c9f89f9c6a298a5453ac632c9)
(br 72
(br 124
(k 5 8 0x13340c87a068343ab4529564d94f3d11f5b844aac4e63eb722e8368883568468c6ff42d4ea3)
(k 7 12 0x25a08fade0687cb682314b749d31b48f327c51883bdc8fc0e5ab712a81aae521b4971ee40d2a46d0b47cf727647e52955191b43d06b7016e958fd3606106b70a3449062dd2b5b87aae72d126211b4c546b720698aada228c42e62f75389f26c4c447dee87a254612b1b4c536b723629e93c6e9a98936ab07fa8e3623b0b7ba9e72c9))
(br 78
(k 7 12 0x4da0d02445513cab4b307fa0ca740a8c5191781afc25c4aacc4ac6c1765959cb632b112a1362fc5d465889698c88a249f87256cc656d1b391354b57ef9878044c1d57278ed2487976f91862adf33911747d462ad175fca6062932d1075dca44c44da958630cbb85ce5eed1)
(k 7 11 0x102c51363cd461ee894f8bb09b30d12b74a92746c7bd042cc6b2fc61bdcb28d52b445f9464d91b59859a042256ed14ab243c89f0b727d12a317613661a2441a1e43d76695ba54439467b90f5fa9479a2e17695518f343c87a0c8d1074693695559e5a25245a62e4f90f79a247f859a561f1918a1075595b79c3d49689e5632d))))))
(br 102
(br 95
(br 100
(k 6 8 0x8b38a9c0faf1929518c8559467721662990a78ca4a0819292798a8d1249d0380a74a090f9295143e322151f3de62156a348d0f809491673b07f59c7de20ab78c9455c060695)
(br 128
(k 6 9 0x1362acf34aa945a84d9e54a40c51c9df2812329392712a52bf62e1ff1912b8bbf49194727a487facca307ea3ca35298c19d66878f89ec5e0689)
(k 7 12 0x43e32262752330f44be406743a6ca74482ee32712164954979a254a146a722e28d4e3e8e3312b62ece25389d9b44d4f94ecce7d51c643b8ab28e3e0e2bb2ae07254c8a71fe43aec12d47e629922616a308b9fe72464fd2321199ccee166744acc9990b51a060e6570e6bb26cf2ab23a92826451a26630b96bcd2af1)))
(br 89
(br 128
(k 7 11 0x8fd244dbe4a48f12dcfd9c91f52632b111747d1b4d8a4902a35888dc7d034ab24464fd8b9364fd1b7f87fc648bbf69242cb1adc8c9fe28c8325d6f1b1394da167f96e4fd0ef11638b9635b91742d0efd8f8c33f48fa3a8bade0689)
(br 100
(k 7 10 0x11d0f18fa36fd1128da2b31085a8d1246c7740d1a26d532507114e893f42354f0f0a93890f589a6763f42354e519533f0ff2ad0643c6e3e1c419546b142c642ee328f919879258193b4c43395181c95e295)
(br 120
(k 7 11 0x968ce47dfa859365d867164fe21c5dc5cf3a4a541467d8cac458cff30d4e4653f22d2a2173b5252d7987fc1cf30ff8ea3e87adc87a3efd23e9689528e77194188b90b2de3e92a32a507b21e6a0ff1747d0f5b931858817e84294453e2e43a76698ca54ce89)
(k 7 12 0x12b43c2acb246896c3e4aa4a5444a3e20c953093f3fd1f0ee34a0c276c216e5590f618f90b4ec9d29e5b0f38847a7f2b11e5393b0f2362833f46c9d186a787a56231915209d55a3a5922e7faec8f851cfe762d8d27e91147e36831561c62207b23caaa79d88913a44aa65b0f8cac454823f1b8ca0c9693b0ce718cc3d12f9))))
(br 128
(k 6 7 0x42c44963171fe2c62e7e8c348c51c5e4f491f2879172ad6311031a8d621198da249161861c6d571f)
(br 140
(k 7 12 0xf607b8bd8cff3390661bc43893f27e19ec71f095559ff2d78a641ee760997fa0c4ed06c3388389ec43ce2c388aa4619fe4c448ea22a5862ae2a7ea1e719d86320ca306d4c92a4eaac2366238b0e3ec91173fcb21ff3b6482ca6556036ce512c95180f73f9d91b4cbfd06b1)
(k 7 10 0x4754920e8aa1e5063f252161873f8a90b106ab031d7d358ab0e3f3112209161cb61e244c90c661a2407518d12c38fc6e62f922e8e8325ff2516317a483fe47071fe3fd2b0b098a652a44c5e5a1470b3fc48c7358cfa4aaae3ef11520f661aa52b11)))))
(br 97
(br 104
(br 123
(k 7 12 0x52456cec56b249882949b2f84dd3e2b3981a231b115518a4c55119f9114fc8c5d93a13e87a25395290f21e43d6441ced532d1495b8a964a2213e4d92ab72a5fb1f14a40c88a5b371534912d5b90754a54de47c2955227d831127681c344fc1c10f3bb689f9b92b0f4691516e51ced1f0fe8fc0d921531510f41d521530f5bcec5b90f46d074ed5954cb43056e25b5911a6954c450729)
(br 74
(k 7 12 0x1076490748cc994c0c4762220f1d8191923f2944636a908cc7d119f94d0b7a6c05290da55c46360de3fc6c9d16e7904ec9e3e87ca51123eadc76073920e56c7f0fe2faee9e2463e11f94a4483aee062a45494b691595d8bb54cfc246522ee330787cb443d3a41e323486929a839e56e11f30c6440cfa8e93f41c3a93f1fac9e55648d5913b888832ecf38c9a447e46525410eb5983c7552fd)
(br 81
(k 6 8 0x2b49f4fc569931f0c98f8692147d2773fb697c648c93b8bb479154f8bac567e13a60c547ea2ac98fd248188f22451e4f038789ca74fd0b79490b9cb063f01)
(br 67
(k 6 9 0x27440d3a7889d8aab420e1e096ca6071fad92d47c85a3e96c3d662cc87a0c85a5288cf447dfa2ed1f87d667e1130f47c25ea29fa5a4d13f88a7696a0e2aa9)
(k 7 11 0x78ab42465aa514aa913e469560ea8d8f847a94a9122ab87b0449d1f60888a3ec14f8a190193a164891146b055625c2eb3756e3a8915632676474ea9b0ea83548f123b033e55a27447c8fa229f60adc4d89723a8926c9a224973891b43d06a90f17cab69679)))))
(br 86
(br 120
(k 7 12 0x2a33d28c839f2790f27f3dd3f20e10e51a24a93e61e0aa408e2a9a889493b87c1c92be4f22972526e92a1e7e48d2508927e912c89f9c553297bc4413ea9839120912ac9df22cc93a4af9439462472724a27e53071125292515329839277cc3cf226f294749ca6e9dc95ef03)
(br 84
(k 7 10 0x3dc41e32106877cc3c46d15a0a325853946c48c55f31f23a94895a0892a1c92a0471245f30305dcfd1f439294ecb3276f987a2a10e7b4ed2310e9dc55ee4ec9540d1506fa790f9dbde0e079878811edef3b21e3b11)
(k 7 11 0x9f16a575231f0911e69a2ce230f14a5149d1359c9e43c91d43ad5130311f41881519152056a0b54e6230f40cf209e34ce447d0f111398f82de731f88c3c20e9651c549395fa5a7b0348be44661e274a3262f78a9312970121e7ca6234ce4f71018d9eeb51414c53a28298a75467bc563e13580ad42a34b929452471d80a7606c9)))
(br 89
(k 6 9 0xf940420c677888dc7d0f80a241fc5ac7d36c9125464e21fd3f43c88c7d12a911b3f5511fa8e91b4191b2750b29e1f115483fc6c8daa59295)
(k 7 10 0xc92443c4e27caa42a4912161ec109d2442462a78a2592103194443ce5a87bc5521947d0699390f7890b49cca4ec8587b1de4f1f64a2582a313a7e8879fb4113f7ea1f11548a92751b64a5423652244839d889112a97894929254c9442a220ca94a46770d15257c4fa1f43a093110dafa17393288aa1749445e28960844c551d22a4a43fc5494c367e87cec4d62a7ec7d92f7))))
(br 127
(br 120
(br 150
(br 98
(k 6 8 0x1665d9e6a915211c73ac887069519d4bba4c2c162a5d855221c552945897e2cd4d48d4669a4c5c5483190e79aa6b220c4aaec25566f33489f0953c90234aec5387ba3a0e22481a6bcd4b19)
(k 7 10 0x24aa913220d12a314a0a58cbcc8344ac442c9b2c442cce79a95120bb3ce32a53882ed36992c43889f2ec898ca964abf026d0b6087998d528951893a164da2479a94a18bb79834a2546995f8f31e652c6562a7176264e62a54645d19153077990b1e71914a38851a6537311365d87179c1d7e232565528e9642dcd283152bb0a58cbcd6695))
(br 143
(k 6 8 0x2b4a727a2fe8ab31f2918a7418ad3e48add5466704e67aad9181cc9aad418ad18a56be546792024cd7e1253da6c99132b15984dc94265370131546c1)
(br 66
(k 7 11 0x8cafc648e24a8b780a6c80a8c4c62a8c931464958e933464b3c8c98c5e02b322a038bccc95fc566226ca30a387acc1c566628a568bcc1ad5251962830835b96259a56333b0e64054616251c064616252a622c66b018b83ca7ec527eb124e9faa4134d1225164f8ce22de6a58c8f329cbf3462b49)
(k 7 12 0x68c54598a31464aace1e09551afcce146bf0aa1c49545acde614654b142a89545a7eb341c640ad2fde7318a8b11c452afc79b449fab459852ab5175b2962c67e8310748eea9fa563249cc11673f92925058c06470b0a92c4a53c83c8aab10f293a96a5458952c4a9a88a710eb39fc64345924fc48d2758a9cbf79c569277))))
(br 138
(br 104
(k 6 9 0x32871525933320c649762a48ca64c95989dd449dd04e227c3282fa64fabb13ac9a488b2744593b3b41ac42aeb33b89b2cc4653a46463137494caec4f93a2a24d4db250abf)
(br 95
(k 6 9 0x2ccbb13a5283ed453225b0f2ec294bb4ec94ad40be43b90ac90a726cc6292a53e826d1339324528faf992814e9b9ca161ac1)
(k 7 10 0xf32ec54be44293246552c90911071f7c93147d92ad1064942ee4a817c86120498a25924c5494958226491232a9112c913632826e92c944b054e12548be498b255aa31317980f73b98839b0455a4a259226441d0651cec22de6a58c8799945250b29d12c921e21d9209932a157652c656613a8fc655ab1)))
(br 135
(k 6 10 0x15b688b329d83390bf2b4d113d53a8e4ef90b33e9a2548a72cd6a2cc2c50a7d16268a94408a5589a673190a727a628e24aacc628a3bcca994f6952851a9e7e27ea959ac632465f32d)
(k 7 11 0xf90d1a8992345e719146689314f567010a30d13d8c6b38c8418a959a1c2245552254ab67260a8df216e832cc64a8cb5304418f9519192d5673980c7c9298a16662a04295e6628832eca9bcd66b18c92528c44a9df32d))))
(br 82
(br 157
(br 95
(br 121
(k 5 6 0x21ac11a29490d25a4eb46330f10f629154761619c794b44bc3e32f1)
(br 85
(k 6 10 0x21ef90e651a5a21e774eb4487895206c512a99339032ba24a557ca24990c23ca555af110dafa1640d8a11a7328c234d70395840d3693a167d344c58e8d13161ec1)
(k 7 10 0xd1464f11470f1e2ad0f18e8589a31506333bc566304609a31515a448674abc48c9a23395a6351c2c43df25888cc3c28e171568845e72c52730b10b9ca3b1543d8212c8c9126289ca8e89a48b34a99c12a7951ab5e27b20610b0b40c589a3150963147f5690b464c533bc56687)))
(br 135
(br 104
(k 7 11 0x21c7b8a943886ce529465467706543acc7990b599627bcdc79862952b33cd0e589ee2acf30879cc9c9cc2d1907748db5465f2528c832a1d660a93c52daca1d567127215635cb5521ef2906d45c65e295)
(k 7 12 0x7ca44446165b85bca4e23e6c23e4308f2958cbc4232b12f92a222a90d6c11e2f7558c13c44e58278887a092948879b04a9246da5f129465e29551b14214b57c9190ce893155231519788628bef15180ce8988aa4628612ea898cbc52a18af112b1958acc7c8f33dd8222479ce45a96679c6562a7))
(br 71
(k 6 11 0xf92a4f1598f14b5a23f52d9ea1c548b378a5422ef1568ad438d179a8c2ccad88915688f33f6323cc25632ad78ac416ef156843a2e5bdb496a2a88c2da2f7)
(br 143
(k 7 9 0x3051510e19d2af10ad3d96ef7111456669e858ce644666f14a93918ac112a62bc5eeab232689622a4952c5fa0fead065a599c1ec65152ab33a54b178acc22444995e228ef1628952724a52578b15221f28cc544083cbe64a4abc55aa3)
(k 7 10 0x3052d4cc3cd8afd4544758a68c0c88a3a6891d34536f71a22c5663dc51b14549e2b333849d0b51b4444546c5488f11e2c5345e73f10e166f14a892b15ee2c454982c5344548c5609e2678e8ab1e2c5345222233940c7bc549f8f227f25588794fd2a44494c0deef156858c54568ad34495458b159bc5e67f)))))
(br 147
(br 129
(k 7 10 0x5596e797ec045592d51bc41dd562acd65894d51b0451602129247394a9f27978ab4789820714fb047ea7301918c12aa9286ba4bc43e4c127673018bafc8b96e3049d2025692d48c5c8f90f96982b7518c113a96a1c808bea30388d69196a54609014eafd56d1)
(br 143
(k 6 10 0x809f30b4cc569a24aa7a0fd7e304f999aac438f92d8f9358be1f329b5860afcf6202c5344911e2ad559013c43bb0448a02d15b8d11a2912b47887c9e49d9c89960c0616a3)
(k 7 10 0xbf28c2ed46b72030b48c5490b29de2688d160bcc60889292f3588f13040895197e93015f8f311679a1cb113ebf1e680915404f3a4a8da28512a4644e4f18cbcd62204712c4c1044a8d3ef15f851a2e1e5e6b1292c10a34f885d244fc65e6f16285b9574313e5897f2310b45c954884297c65134954fa8c87bcda32d)))
(br 142
(br 129
(k 7 9 0xf29b4a58ac10b748cc64384aaa557111365b8ad22e9b136bf3de4af113617d4922b398b8a7ce4225534912d54a55560bea30ca78a5a870ab96a556ed1182629fa4a4891e4c15b8a3a86a597f2916a60cf62f01)
(br 143
(br 89
(k 6 9 0x1012a4d1044c044aaa4b17ed8c24b395fa742a5a32d17e4a82a64b17152ab16244adec64645fb448ca565af1)
(k 7 12 0x10b17e7bc5c78a2b5316f331e27b8bf3dd33230e61a24b5394aa7a3057e4c5ee73b189522abf1e254bde462dd190e64553612af134468aa50f5f1ee5f92b2399aac216957898242cfd808fd244a90ee3eb058a09585936f15682fce49516f151398c844d8d6e4e616272a3c642f8b74ac2e5a2730b60bc5a2a3))
(br 136
(k 7 12 0x45946f70a38789b5f88b2cca337c2c3c97e7b8f75b8588f33741c2258af709b9b9ee29e1f0b18a56899ac5661a4891e536b708b41d625f9ef23af98c399461439ba1e99d7d6e57cafbdc54abb0f85a1c21c3c52a2a4d1152b3439bebe16e3c52a6f12a448ee5fa78a753c549fdee5f84aa24c112aa91124ab461eab)
(k 6 10 0x10d3c5191172dde27ec04608d18ad245f92a09587ac45385b4abc63210f3c952b1272a4b058a0fe4f934526165f4dc16f1978a545261678afc4649a2c66e4ac3da32d))))
(br 123
(k 6 10 0x22eb109f4d90b1649f5fb044ae4651e2a2aea1a6c4dafcad25a958b84ca5616f111a45d3615b11858631e2255221125f4fa8d6ed1)
(br 120
(k 6 10 0x10b10b59c7c858b38fd642ac59cfe3e09f3cc9319176799230b45e5a9510b112b71124650b68cb4c18fa8c46479c1d0b45d0a28f1941c9fc2c1c4958cc5e5a26c7caac8092d8cc5c438927cc2e3ebf)
(k 7 12 0xd13048cac4176b72aebe18ca34fa7e11a4dce46096a9ccf62f1122e3e44ab469f2d09cd7d5626ca32cd6f1f037c2cb768827c915ba16d15182fb444ad5626d3e4e6161f47179b057e166b70c64fd0f0b10b0beb79c8bba4c5cf358c5446c5fc445197f1f808f3202b317679afd622fd82fd))))))
(br 77
(br 147
(br 95
(k 7 12 0x3c4d113e30666202c151c7c689821471704c9d4c951c2de26908baec8727da245c51c2cab3249f788c912353a7d823052380a14345015d8b5439013c4f93053e1120f23fc95014cbc4d10aa3c90ac920268a74266892f93b35b055703)
(br 81
(k 5 7 0x183171821928568adc2b50e8f0f9202325012bb061619280b449299280b056f1f)
(k 7 14 0x4f88156bc456956911e2b504fbc60e13ef17caa45b93e47c8f93f0355b048f96e4f8a7a3e071788a7c8e030347d5a7b2061e23e5a280c0cfe4cc838c1a3c0e3eab11f998d13047c98268c7e06b722e96a3e246f11e2f981a7e7a7929e3452d4f8f12151f998f129ad11e245da2f981a1c968549ec4c63eab27ce642e662a4bb1fc3465a9f9185596e56bc446d1f5592d5bb460695)))
(br 142
(br 123
(k 7 9 0x62a167b21c9f13eab08594f147578ba66620f7231531556bc48890a99a0629c8f88540d7eab2dcfa14991a7c45cc62930b3d9564fafd122142dc9f31a24a9112ab1222ae8245c8fa06ab23eb73cce58ac1)
(br 143
(k 7 12 0x91c44a59923cc045592a4e89ca6455a74a95989591b445b83c9927b2dd464a57ec11220a3548fd157394ac8da21fb238091727c2fa4aab2dd83031823255a274a928c60afda31511216a8728c48a5429d322ad2abf14b4392529d7e5517e4acb6622b4d18a8ad0f64f87955a543da8e460a79e85f9b64a8917f0134582f1)
(k 7 13 0x1491e33b182788a3255a32d10e10ac1244891e56e454f155c441833d8bc0c40c91a06791e23c52b4f0d181c5cf63c43cc0d564cd031a2648d1549e2324d129ef18bacd0e7f20221eb2183039ea3c304f13465a1e4892a455b0507888609930781a7c40d92092a25570360845d2d574548092a25676f118a30428d5798a55e2255a32d1e217c95688c180c0e2ebf)))
(br 123
(k 6 10 0x8595750cbf2ee2e4ad555a88bc7d5af10446871723e88c8d3e10a7b2ac42a7d7ec11065f85fc2c9f5d8f1569492544fa0d6ed1)
(br 95
(k 6 10 0x3242acb229c714f992c1099344c18fbf4649564cd3e1d4552ac5a92b3b14e4a96b0b2172d3063e254c11324acb414e9917695969a43a93e64a024aa162ef1)
(k 7 11 0x912d4c13f4156a78fbc4272b58f8858b88fab2c93462a2648fb45fa1662b4809324ed122174b7cad6c71f78a1c2dda2649224e8992462de3ed17e83f93f0745c429222acb796c7de295064c5468932fd15a5ba5af1078c2d173d8891a2695bb063ea3)))))
(br 72
(br 147
(br 129
(k 6 9 0x45d2e4a48dda53954647011519ebe41172fa52c13c50151b148b90e2556e45c80a1c3b8438c71f2fadd46202a3101358a29f4bf3d0a98e91b2765296a5556d1)
(k 7 10 0x1a2bb0d12de1f3b1632309fbc55a539a23465af322a8690d2b4c5879a21e2c512ad19682550168adc405f24b5e30b8fa8c0c679a9d16345761944053158a247ca02ad2522172d7890b80b145b90b8f91742e5a16ef14b52a80b4546690e64c5017990d405463c501628a912b2d064c54aa234c947e364f4c59692a80a8da285))
(br 98
(k 5 9 0x5b9468f887a46a3968b781b450121e152f791a0f1114e4e56243c1e5130334546c1)
(k 7 10 0x40487a3ec911b5892a2ad237b9fc4b51f788631cca37ba1f0b1124aaa43dc5b961aec3de22165bbc63e0b7b18b77bbc43f8895bc06060b2ab1e28ac2c1e4f6202794b89d85543a0cab44adc5b90ea988ab4255521949521f3b2162556f1f5183d90ead10ea9276256a6b712a2a4b73067642cb78fa8cee06497d46439514b52aa9115439074a90f1831f51ade06d1)))
(br 89
(br 84
(k 6 9 0x11722281ac6a89118dd7c88911b1a5a8d8f1119589e28512d68c0e2f4f2c2106add86a25460646e224646291226b465b0f1e268919445031a2fd3c6c63465b1f)
(k 7 12 0x8da06b50b544bc4d12323462a22e8fc64404aa897e847d574b5024289da2d2d4ac642aa25e2b107ea24855189da065bbc52ac921e25b172633b7881567696a3ef18c91525a8fbc6163c5013448ca0234607171a30f2c642e5b1f7e868bf58a99))
(br 138
(k 6 11 0x648837891154ab43e92da499256858994ad1626d10651a06554c85597e649dd3320c8f89da3ec93ba8c41a923fc0d3a5252d4cd0309a4791256a8c43c9d9da2243e0696a0d52d1)
(k 7 11 0x3243f4399532d8cac481c044e84e53aab0c94b67232a82a37e855c7c8f94187cb50354b44809035891154854c0de21fab112d8ca22a9628445e33340c7892d3c61ef35f86293a20cf354cb48f90f79bf42ecb17e9525bc0da29716a1ef1f788fd5f92d176559628fbf5a331))))))))))
(br 121
(br 95
(br 122
(br 96
(k 6 10 0x10113962a171d13118b2d5293b090ad94ea1a6f0b13e0f29352b16721024bcb6130f21a29cab27c9d9a87b0e29f0e2a52768721)
(br 100
(k 6 9 0x5888d839661a2a3254b1162255668587cb42356628c92acc2cd1b4187b348ba3207b30a3c3c8e2975687750c7f4648ca630b4a88cacc712328ba041ae5e8b897859761471766cc51b09)
(k 7 11 0x2147996c64868529e6862770d45c5793b52d5b4b9670f0b3214979d8a5a593b5dbfe332118a07985da455662618b81ec309cce343908b30e23c8f629d0f9d94985a5c8784b9e4618baee3309094c5c2ae0e799688ece48b95183ca53a4b42c8f21666324a8d4ece61e25aa5097589e4a887f9e66aa1a7642d1)))
(br 87
(br 128
(k 6 10 0x1354648ca2e24e0ef10f14c856c24f18c84cc5dfa3c58a4643162ef1a59ec8c9fa1094aac442b058aab0f198921192b3979310f198a3a1ee433f1664249332cbeb64be0f0b)
(br 140
(br 120
(k 6 11 0x4851e7b29452ac420f3b22a49d6cb63fd0f41cf608fad9ec5f29e1681090a6b0f45cf641d5617ca7859151665b15b41e6a909ee7621e85a2e909ed5a9913b2ac96c2d4a4ed0b59849cec98d2e0e95)
(k 7 9 0x85ab68115a24cb342cab4a98440c541313d9071546848d3b2113b093f4fa0479ecc30903da648d2768f30c555ac921e4851520e1f62a839d907859214549088f8aa12485fa7d1fac53d84e5333e92b094c556b1))
(k 7 11 0xf664ab46485592b312b6122b495131a5a7725789fc9898221242515989ed928d01f6631578c2c4a8936092524a9321294a55e2c50c25586111b091321ed1a85c85920aba1c849dc2448d493cb150b588c52351d18b3108d98a0c87a9c29d320f6993f9290f73ed2449a0d1a29484a528d62cec4c8856291aab0a790a3a11a6511a5f296a798c2d830d)))
(br 102
(k 6 10 0x131084a55664c49d25556c90a54487f42d2a14a4cc0e4af1079529923240b395d25038e8b38ba25fa0b344c0e1701)
(br 127
(br 140
(br 150
(k 6 7 0x13150c41d626b040a95e2c50f6358f19aa433b29a8a89559a624ee0ebb19229531588992c44c92ab30aa2da961eca3b7a95e32b)
(br 157
(k 7 10 0x9aa74b509313a49a95631513a3c879294932ccaa275922943da9c790b33ba75a321146528b112e43a943d9065da641124d5887152a4caa41c2ec93a6a94f2f109d28cae3589d538a727429d2e9909d25438a5ecab114651d5b4c94a28cb34abc45894d908ad966999aaecd2294952621c52e9912a2a890d9515388f162ac52709)
(k 7 11 0x3c4788a527642d12422435b243235d921a58296972195ac42435b3d84854b5b3583892a2cd9226255275a2fd5d890a960a5689624cc86b72f1fa848589335b909215dc8d27571325696252859d6c91aed2b4285dc8e2a2144b966d17e943035a96965dcbc294f2296a32b7883b96cbb1e2b7cae1349)))
(k 7 11 0xc90e22ec93468a74b4399769362c2416a89255259a849c958af1151959764c5219d86d1e5624241a54659c85922245f112a7064c0e5628c9314a7b15f909ae928d0a4a248d84b15830d21a879251830d8186294b25788529a4215665da64c914a359665dd7d35909492429191d59c0dfad10c1265e224e1245c177231e32b49c258b01))
(br 132
(br 128
(k 6 9 0xbb1234ae7e5f1e25dd3c316567325685a1c528874c92b0fd316572f18b071763f6564dd3f85a1c929305590e5f9a8b126e2ee4624cf11e656a56292f4de1703)
(br 134
(br 157
(k 7 10 0x137030d766e12a6d184bb8ccc45a91aaf8bba184189a53a5cbb8cc8429c874c92a1464126e6146b2420c9530923454ee18477a881ccd24b1264a9844a8f2369de321cc53873499b4529324a9858ab1132528890fa999a8a1acc1aebea32951a2648d0ca46a958ac1)
(k 6 9 0x559772318a4c83051a1627362cac5253258aec922ec734652187a4c41e66918a894b234a66e324b15d859946c910ea7935504be14b5f9bb049bb165703))
(br 140
(k 7 12 0x2c4294e21635b4ad2a4b09540a56a324212e714c41ecb34b9772112a1855a4eb2425c961847395841966971cc3daee42b10b5524f695bc676690bba49159d82ce772f0b397a8e53caeae0bb1ce433b879dcaba42a48b12658a2ec78d249c931486caa4cad0725696a93372483892aa507d4bc841f52e29d4b4907d4b8a52d5e25dcdd079d8ada872109790cee1e93)
(k 6 11 0x2341f4a89cc528fb3b49846cacbb0e6255773b34cc4588555766220413b51504fa399c4f11352591b4981ab41767892d2628a9b92c2db435597e062ec3c4d27b08d52a4e7611ac11264aac4e6c5))))
(br 82
(br 157
(k 7 10 0x1e54342c2730b23494a72c586b048a87f94a4a4a58af124292a1e0c540e532d3c60e48494a72c186892ce49ccb44e90b210a395bc616d121a43430927078a8adc54a71ed0d4861e4b49d10f434aa4ec85a206751cac4ae5b371464b8551e4f61e6430f079524f649c1de319)
(k 7 12 0xf112f4561ac110d42da28083ec1c8bc05e2345153f4f18ca14858c1869fa42e428a890d44d18c9190c54649707068cfcf790a330b78a4c1269d215ee1245f7881a5e3178c82648c9a496f183cb4609a278a0e8098a4ad178c8952c449c05fa3050142d1509f8f28930602fda48c50958788ba169578c6426ef185a1ed1968c13c462a16d12164bdfa0f2c162c06071d))
(k 6 9 0x12121662a1e81b047e93b12b2d78c643c6162ccc12752d87895a4c777e83f532b3256c181b449aa164d519788c15a47725e1de57577e895bf4a7c5e0701)))))))
(br 104
(br 122
(br 135
(k 7 10 0x2862c60e316b72d0c596a4ec10bb9b98211a62aacb1839e41570729cb396b245489ba4b3f2949f8bb9baa51e152c11528698b5b538adcb446a7421d12c112d0db2543aa56739176418a53068610dad982a95388d2b613a830f68da1aa56721)
(k 6 10 0x23cb315223d622c567070792a44192b390c11e4a986c8430507039b92918341095378bf2d83aac5895224a96aa60e4b492a5aa959886aa4989fe8690d54a9c41a0254ace36c9))
(br 127
(br 89
(k 7 12 0x11b2127254861cbcb11064ba1dfa23620c772aaa49d07713a5fad93b538b12652e22d1b41a164319046aa642176a92764a4e44ec86330f2362664240c4589942c65fa4ad1b11a42c844ae426921a8c82ac0e4a8754b248789dc652512681cad0e2573f27695a2e42f1)
(k 7 9 0x40c0694bbf5924844ed26fd8cac42371923af14984bc8e06a9049cbe4a15a5dd2e3307242789218c919324459ee085b1a971935bc69248490c3c1a48d25dfa11a4352e6929643191fa90922162fd2632134b2676a7))
(br 97
(br 129
(k 5 7 0x43cf152a3c2752d15af147957070879b9374961e25c0d68d54b265eb3)
(br 150
(k 6 11 0x2a567190959ad4326e7bcc52f53849d92a713778a951e3c4ab152c959c2c5384293a54c65670f23254835aec5d94e09f22e92a529cd6f197887a9c8790f35aa5ef07)
(k 7 10 0x14ea986c84f10a77b859a3429d1aa94861b0f04365f2116653c3d52788a97ec6449e024861a434b30b32965f21216f1166fd8c8bb42c8c95252cec1532578bde0e77053bc61683853a728d0a746aa61a294909e2b324254c3425d4e274a759bf429d4a1ac2968d35a9d670f41e3285)))
(br 82
(k 7 11 0xb313b90c347bc1c3dc29e730d9dc3c8790f4e817ebe43e76b39084790f59ced53191039d91640e5649d0d43d4e25454ac60e97093c85264752741c2ce3283c3e5a152b381aac42d0310b8c93b12790a3b0395aa51e15635c9c97a3a4ae4f0b43cf75388ec0c4fe3a4fe770b2770f59893a768b09fa4cce24ca4c9d3b4595949d3b96a54928459273b94bde0ef1)
(k 7 10 0x9fcb49d927377ea1e81a0c4b503878ad2a5e28f152152ab465fa818a925d2d12554c0e1e0c62aa6492aa5e2b31e214e83c3cf19d9079685495707819031e281cac558ab78c04538f145897202793257625b0355c1e4e91)))))
(br 98
(br 120
(br 131
(k 7 15 0x116a72c4a925a25b594a5199395910254c944ae5f2946676a514e0f2a513e53a357629c35aa52649cb29cc5d9665593eaea6b03093549673b25f2d4a847877968ab81c8dee127411534509ba4cb39d91655cb5630912d5d896a55660b1848f3232962ce77191522c4f32549bfc4589314b3f88f49c9442d1649c04f229c53cb5257b8919ec80a2c494faab5885b42c52d02b31228b262a0aad2aaf)
(k 7 13 0x14e59abc26aa4a732b93c2c21c795292b4a8a740c85abd2249ca082ccee8ba4c8ca2cad63090a729aa4a032b9388f15123e56fd43e76095589528f2cc938ab90e3daa45990faaac6767712fb28899aa4c23ca7528b159cb61222e7b216a72cd5e52ca5aa496aa2a5a8c96a0c2bd2d4a95258a9c4ed5ea8935224b18493b14b2b96acdff19))
(br 140
(k 7 11 0x1852b311270184a643fcab20e79969070af368f2ab04cc3457a54c22cd6f36a0e12036ce47384896d2dfe57a0c24e1257aadfab10af8390714f43d0eb35587eabc2a2698d8919a5faff1fe162b387bd4578439ea57accc215f230d2b358c2506a9)
(br 85
(k 7 9 0x997ec048090d29c3c9ef0752901579011379cc0c5994f0f7ab044ad274b443a027acdca0a5b07ac92b0879c4e64de0657c1dee49c9340caf0e657c343e9272a5123cbd449a06224792a5ea1f49557c1d6309)
(k 7 13 0x29cb3518a5244732bd032ee5e0e62bd165dcbc5dbde0f0907916653cec29e773909d916a535c1c2a4a306b28cd2a741bd58250448849d0552609415888f3c8c146cec30566af0609acbb978bb7b88b162932bcf307052a0e9126e54b065e25a8358bd6130f))))
(br 89
(br 122
(br 100
(k 7 9 0x1311830d12554a622a632ff19b010812c65a2528d6698246d2f4a5530311a2365a14e234a9adcb428caf4088154c967225496aa2a98cc3c2054643487a9e815888121e871463aa9c8da2e96a32835493f2b70f06b4088330cbc4c506cd4695d145011023fa16cd2a52b09)
(br 140
(k 7 10 0xff25f0909509587a165a20c20e1a859092f2ec97a5e12b12a2544b17f82c55141cbe1214697a0c43847a9d468124a20e5ab187856d1a4191c4191b0d45c2b6833d95b53c3c8da764d53912a4392e41ceeb695bfe42a9)
(k 6 11 0x7fc84b1139426164487f986439d552c107f60952ab08d14eaf0af9cd6c4a91b0d186578f743548204b18d841d5ba8a365e29c44ac65a50e42a98482252683112a742c20ca7968a321e7290aa5830f)))
(br 128
(br 87
(k 5 7 0x21d32b516a5692a6094b22e90c2d32f116a1e2a3568a5a1c3ba8d32c9)
(br 129
(k 6 8 0x44ad4f121c858873f8c997c24424b1225e20fd25cbca325592cd08f11f0b0cd449927f9b885a244ab265ec3)
(k 7 10 0x2d44fde2a5085cfde2484a325592cd04ed6e32243198d95b78bfc978b527ef152885a573f21264844c256b2f4387890b64cfc485932f668b512b84a43190b1484cd91a56f17fa4c304cd5596a648ff8c9350873367eab19ab508730e5e256977fc661245d192126199ab5325fa2250907f8bb34c312b8b87f9185d8a545c8d2b8cbfde349)))
(br 134
(br 132
(br 88
(k 6 9 0xab05f1fd561f424cc27164d0c0ee4ab241dcdb0f4394aa915211e83308879b4a7a5e7f83e92e41cee1e61498a51f4a921e529b4ef19)
(k 7 10 0x2464861e5a9c44c65e43d3715f4390a3424cbb3889c9b52a2bd4625cbb90c6418671468992342665e7143830a35460e29340d2a11a6108d30c6642c9112484a346b044ac8d919a8cdc46e770f38830d052a0ef190ee0e2774388da555f4111ac1978a5325190d30f518959c52343c5a91b371864be7657a1f430614a8979fe87a4c7738c6642a9))
(k 7 12 0xff2bca895f0f1376195f1b1438794a2332f4fc53c3d8611b0f12b195782be1e770294e33b2a95f1914a9fcadff2114a7f88abfe32b10698a84ecd2a990a06263150b52a6772116a5489590c0d86234b52a53116a20c8f54c855ec91031530f448c912f64c0c9cc3c95c85fe0694ba144394e891079d921a49568d0c997a42a9618a7a8d2115b24d1b0f2d498890a2b314c9213eb255ec1))
(k 7 11 0x30cc110b5790b61b24529fe3c4609932f619ac54857a3519324207416195ea98489da941a61296bfc22c6f4694b3f8a5c661654abde29521e3f878cee322323fced4a32412ebb8cc2496a4a4b53b8cbc5feb104b8849c51b312129564812d38a359325096bfe569d93b9aa165254a8925a40d2d2bd1a25aff2bcfe85a55e2cd))))
(br 86
(br 122
(k 7 11 0x20e909e51924204365647a5cf3218cac4a09414895521a7910793d056220f411279ba872121641e4eb18788323c4181861b3713e47cad2eb18cc2449d593d9374ba0e0839ba5e4213787a12832244dd2ba892b21aa723e42978caa48c89741ea2106538a949d1e7b03c8c2831630d9b841cfe569712b418d658893d04a94ac1e12c9)
(br 131
(br 87
(k 6 10 0x7ba2c87a4442d6b0121e1ec4aa0e32a911542506424f222b317bb24119408f254a0cb626294a4af73d8952a28c884a8a93c0686791323c9154a686f7459192964acc616f1)
(br 129
(k 6 8 0x4e8c35ac044a54a1ac358a9a889f23cf27bc9586f10f1478831ac5a92e525e2bb97923324f17b81e349a89fca4c9d6309)
(k 7 14 0xc961aa43c82ed027330d5224e970972a8a19564eab58c24588f2204a6ac4ab398b11e54a22dfe0d68b2a4479e44a51a45bdd86f106188358c563213a47b0d922c4f71024a88358c644890d58c3c23d86c90a4c644696a64bdea23de6243cc90614197719589a6122a55d264812548cac423ea2afbdc9b897a49f4ff2623de129104abdd164251924a8c9e576a513f458551ac7947b0de33b)))
(k 6 9 0x30cff12b4b8ab06b42e56973cc241e5867f8c38592349e12f1090c8ca75a92129d921ec9fc2ca778abc12f0964897c2de21351fe6f0941891ad493884cad3785bc51f03)))
(br 122
(br 100
(k 6 9 0x10d12f8584aaedff3120e9cc3c7fa1a2b71987aa4224a986893a16a321686ac662226024361ec1152608810ca91182a951883aec42d1e6d122a94a898a5e959cc4aa5c305070ab314092b272a56309)
(k 7 10 0x90b0456e2e95a16256b193c2413752a461260886b050958aac1ac25e1b2112f0958811ea325612588ff23d0d90a5d531912152890c6449d194bc256225c9ca5e96d6c97c1c2c52f1910dadc85524d50d2a48592d54a4f091399390d54c85830f))
(k 7 12 0x4b8b155c242432755992c107d3fd624a8b122c952254af10f12ae4e0891ac359664eb53c54a18252bc5fe8505abf42164b97bc54a53c1cd6a1577ecad0b4b90b78cbe1250d4f0f1325827d0b1788c12256a9116a8c9e22d458bc6922acf10b2b590a964e4648da42b5107a5a56f17fa4c8d88d8919391b42ccab15a824f232c92a83a2c50e2e296322560f4b12a3065e49e0f0b788a30ca2468b3eac592af)))))))
(br 129
(br 104
(br 95
(br 127
(k 7 10 0xfd2870b2348318a3169685c752b0f27c9821f32540886a4b1d19d3249499648449213c6565746b9c99d4a9b11a2566d4c88d26ca510a495e2992a89c93686a4a9957846a5c9b27286a562b26d1d64a99608f523a1f48d90cac4d89b46c953ab3078955320f2931fa975883ec851d3d425eaa59c953abb)
(br 122
(k 7 12 0x1f25592a2765da5d62791264d82ce1e879d92d8b852ce616851290ab0ab42cbe9b2cce54a4bcab253172730b5989311da4a52ab8380b2ab8f89bc96173921645d762ac8787cb5f29d10e0e262ced2627280a768710f174d821e7280a6c9313940a8e160da38a1c9ca7556c1)
(br 87
(k 7 10 0x49c9c49b144e90e3f4c5499ac359928091f8e892a0264c9c294c18fc754611f4cc75670b080a7502495014c847e3a8124e47e3a998593b1f260d044ca3a64c55269b0d613315306862544a9e58a2949986937147278086091d8ad0ca38f87e9e4a50fe3e8fd41a743e8fe992560eab)
(br 82
(k 7 9 0x3052d26cab21622f430e2439126b55c3c4ad823049d518a8bc49d12643b0536274c155c042746d2cd0e3dc38a74c149838a74c1558a320e1c4d6ab87ceca8a9212b1f0ab2511301788932ac9cc2c44a6d3a3150b21662a4cab10e3e94923f3940a6d831d)
(k 6 10 0x7ea2ab109d60aac155323f582b31f224a86b244cc05460c91f9e4919f29d3055648c455234e982454305130b4ca8c21d8219c4bd266d4c93ab32468a8a1a249960aae3a9b)))))
(br 85
(br 143
(br 122
(k 6 9 0x242a0b0412a9b9c83c92b3954939505821e4911294885f50d2764a565b4d1624b52b07136439462be9b48887a744f4d64da465a13638a1c9d24582f9)
(k 7 13 0x4e8455fb474c9dc6b0f291a2a9b242838a951890a747946d0728e8a25292b04969934d3e507ac896d3496b0428e7296be6164b47cce5457eb0c4de022b2a0a526b879222429b1fb550c194cdca48a50d69194a4b4104aa6d9248cb69a4b5292c60e42c5686b48cf419325404ee2fa8df32722aa08992a48941e5a17c9b919231664dce4c109b91bc64a246fd3c478b060209d3da6c5049196c1d2b1d))
(br 131
(k 7 12 0x14f358929ae1e3fbd4274913585ba4454a7506af06b9691a23a6b5498a244549fa2465b1d15296bd435b0cde2527d31409d93d064a2a2a98e93b948f515291969ae1e3f4c521e0d7418eaa55e951524e87d1431ad06324fa9d26454a555eb1)
(k 7 12 0x4341ed3a48d14489522449d7c843d2d3d1532160bd4305eb2b0f9938a91014950da69274451746df27914a4ee2b219b893a2f2514b4e9e21eca590c044858a80a5649e1a12d3c95260cf462c86365fa7827b17928f9306034f22a608f9236278ce62b0448a43233c92b3757a6c7a80a9276bf213fb0e6e474438de484fec325af5a783586d24aa943a9424a8d3db0c0f66b485524ebd61eb3)))
(br 100
(br 89
(k 7 11 0x2022028f95532fd12b434daa91e254a6c4950d4b50e0c2979095a23447d2624b2f469ac4be4a4be568fa1d52c3087292b19688fca48e88713643cbe535125f3910e21ca3428a323e3da1d1b2d54bd416943c955216e971fa999091d11a4d93254c84f50469324ad334bd0e5554c96a224b218dbfc4d893276875490b21c36a8d32af)
(br 77
(br 87
(k 6 10 0x47d3705d28e865486b48842922a308e7fc863e08e41a461b15049cbe6e2749128c9695d3d672798fbe49085724e5e47d4723)
(br 91
(k 6 10 0xf925d37122434f2112792434d95bfc7884863696a550a112a312e954887fa3b4b14148559474be9712daf9fa939ff4d24e7fbe4f31f)
(k 7 11 0xbf4f22a4b9f32f12395bfc47cff4ba461fc61cbc92bfc7ca471f7893722e61d3c455872f2424e52195bfc48e8a2bf217fa4e48d158ec7d3aad24a8690d21a97454fe24a86c543490e979792312e91cad4303dce4f30d7f8ff10e1ed1b3a8f51c4690791f8f68d9d69a9728a21c917fa3b150ff474f24752a51c8e3ea9)))
(k 7 10 0x439ea3d5625b8f95788749c54bd45b8998595aaf518a91fa7b14657c2c2bf15549ad871f1525b8a97a891a771b1ed5e13b4d11b237fa0c5b89316e1ad2d49aa5ea3f46b24697a523f48dade7683578952b4276937b91d2532d1ad1f4aaa448abd8707)))
(br 120
(br 131
(k 4 6 0x2941ad274ed26af2565d8a935856c95eec3)
(br 143
(k 7 11 0x609ac978eaa43b8c135a9435abc608b748c43b063a1ec5553d879398ec2d5ea315a23ab73c85b9fe7ba94b62dc5bbfd2e24aff16e494b72d8874bc7582272ff7c8ff0af3a8794cc76469b05ba8c4ba1e3a12e87485feb3)
(k 7 12 0x3d8a526eaf9d97661a3c488794b94a49c9183db1506af17320c46d0deeff8b84ba1c6096e3a9b15e618b745e3a2bc43932551524cc85feb3051a94af216c34792f49c618ad2dcaf93cdc07b3cab4c10f6af8b87961d3d3630c4cc75670111d608ff090a6dfe971860f2c32727bbfd372356821e5f1d23a0d71d48536ff25e7fb0d5210f0b24c85b0c918c34765e7fa6d4a43c4387b90bfd672b)))
(br 135
(br 89
(k 6 10 0xb72a43dabc15b8ba767b54bd41ed3aff1522a41529cd6e76b77a92f2ddfe61a5c484f643854a7b2102aaa49990c346089990c95fe4846b0929ed5287619212b61ee5aa90a990a75ea8d)
(k 7 9 0x10b14a20c30506877acac3e4adc747c8879cbd43e4c19c9ea8d85c7c7c92e839078e9237f8793e5077aaec5191a2b247c6b5489794a560e16e9528c4eaec56921529074e835a94a360a341ac955790b20ebb4e8f9569e51ec3))
(br 75
(br 150
(k 7 9 0x4da444888f61aec23d5f6188f93cac2ed222558707107978c52a69e28c4da0ea911eb74885990f2f0f71711eb74188b89b9e6735f1861a4f98bd3d76f516e30c872de922f8b74a8c324e62a8c4954621c93b0d2aa90691e4954dadd231f)
(k 6 10 0x28c5891f51a948f91f3da6c5d8bb9d8a93a8b326c4853abbaf87e93654d34599d44e936bb9783ca6c9cbf63ec305d9e61a2c566136792c52f1524d96721958ad1fa9ca5459ac63eff))
(k 6 7 0x9b1464d966a524247e722cca32428f9d8a3254839675f47e52c30a94192b24abb2b53609995c8566ff)))))))
(br 122
(br 100
(br 89
(k 7 12 0x4a51b25428295409632d09795b8fd0425abf28e2e81469624ac244492f47d264d451ca52522e814694124b014ab3446a4a47529496c222e8d25e871064ed0b23f09269514b5fea30adcb5255249acd40962a925e2147d2252e202895185888744a5c3fd1f44a8d6e13b51a253621cb128d52c1)
(br 95
(k 6 10 0xe258cb411a40a8e2e85c244f8b12770949825a933c90ab1286214cd4da55570722e5786b2134347d4656be40fb415887d1434fa155651936c1)
(k 7 12 0x20cf90588c2a38f9069712a55c1c7ca0e20546a90e247e821c4a0a55394283e4e2ad1022ac97ab4e227cab2b602798482dcab80c1c38be480a259a23e972a266c1cf90a34b8cd839371ff4324b617ca055212d8fa247f84b6531f5b9569516e1f31f5595f4b09541cf95bcbc2245496e55c1e5247df2cd488ff10755926af23e5b9528712621d6e54cbc1ad22286ff2731f44a8d829b)))
(br 95
(br 96
(k 7 11 0xa324c2729397849471a1a4ca37f9ac09762a95462c4529415898c71315273b02ca96721e60225c96a4c8f59880a949ca05470b23a4990e4951f23f0b21c1a69250d492762fce4b31d0f943a1623c878bc054a1f27122e81126794fa6c10e9f3c81c682930ce38a1d4a20c87127a09f53a13b93a173923a878c526e72809e50aab)
(k 6 9 0x20259936a52b47f8ff45cd62ce762ce16283014da744bd3b0d2bb0f243e7649c9da2f435da949d98ab39090b12783aac8b88f286a52770793aee12b1))
(br 135
(k 7 11 0xc5294b3079628795289d9ed2b2544be565dc94a39fe24aa19ee2e2ec972865b8f68d9dd6d66a90ab20d521e43ca8c5793b51a0c41aae7211ea9156106895b98a1d421e768310eab54ce566c1059b06722745585185acd1211f31ce424cab9cb14f301051c7e721768f1571f908a913d5591f51b04608932acf3216284ec044ec90c5d1a810839685da767b0f646d6e42a909d808a941b0566f9)
(br 85
(br 89
(k 3 3 0xa9212b129e5063ec1)
(br 77
(k 7 11 0xf726e8fa0e488a590aa43360e20e9d44c042969d808715491f4f42be593c8d627e861e63f2120e27e6e242714063ecd48be47c9521acf748880c1c3e52249521216a3c6e722bf3980cdcf22434341c83cb46293d49513374f89cd5490a72794b4848b7448f3411553590e2449f2bf39273013cbe63ec1)
(k 6 8 0x83d053b0123e8390784820e965048390c7df2910f29084d50d839e495a3e49d1f83d0612b11215489ba030758909524831013588fa5c933b82c55e9f41cdd82c5)))
(k 6 9 0xe24887390aa47f891478a52a4f9112b78fb04518a32563594721548834256220e6b20c5ba6c1d63ea360b1428ca78ff95c85522a45b90b5dc256225e2256e5485497d8a750895ba0d82b3)))))
(br 98
(br 120
(br 128
(k 7 10 0x2c44dd073d9e452a0e9115e17ea5216af3054624485a464989741d6e7907952b0536136c120e2567741cbf52891c85367955c9c28cbf17e4985f2dd3679528bb24c7b09b83adc9192b83aad2a26b2f28d222466316f172ad6309)
(br 131
(k 7 10 0x7b8a996c4417ebb7cc94358bb43c914a8792257f291624ec4fca54a12e56adc9792a5fa7d360be792fc95295572711e4a52f35a765985ba2f372532307c9e64a1e652ad25254a7d364949555abc1ae7625ea92c6565985f97c5b9260ea9f7b97f3725e4893e954d85f9c45453b95a5556246a52469512aa90712565e7ba457709)
(k 7 13 0x10b2aca487b2ae7294c8cb3075859261f225e52b71212e3393e4eb0b4d85f8794dbe5572709b92a4256eb215f90a4b5b25723a492524cb30f6832429b7cbfc4a5661467545c2b4b351ca6b648c3aa4cb39595b0be4ace42fd1425cea56d243aa4cb38580ad4bcf2f948e72630797c82b4f349919d4978a34be5a1122dc7b3cbe6731716e14717aaca5364a49c8b1a4c8c10679106899cbe55709)))
(br 95
(br 96
(k 7 12 0x2ac42a7c4c9264f89922483907809e5571d080a6d0b4ad2608d35c3d015587d0fa495013ca4c408933ca6c808faab8e83ca1e9cc342c86755cae76a51464d9262148d55abc85955558ab4ee1a27e0e2769327c1f6aa5254a19c839daae56266030905552da49d52e2574951890cac75498f9495365261aff)
(k 6 11 0xa590ac47ebe41e532132fd0a326cab05d6469993a4e427952855ac55f011210ab2ece30712f4ec3cc8e430d28a2a85597cf220e919e537014c93b1324dd079da4c919374049583aad6309))
(br 85
(k 7 11 0x48d1d3cc047b91f90aa48093e27d1f8eb04485f21213b9367980825a953de0f1123f215484991a6b12b9392b26f01a789dcae1e14690c9e3e770794763e9b60a9420e468381ee431f223075483ca029b0794dc7c4066f0760abc404f72c63e202b1838b10b14ac1e5a2a2614450110d5290d3c91f5488d29583211828f91183bdc838f23050757ac66f09)
(br 135
(k 6 13 0x2c480885c0582a309980aec8f8bb83c744a4f94863e304798081f3079da167723c80929839ad261013cc1d7659a9460a0e40507359213e50185abcff)
(br 145
(k 7 11 0x41c88a4280c742a4f69b2568f9012ee0e0f2c14da94549823c9f2ff1013c8992444d9e448932294f301908a94a85116699304911330120213729525394b5831f5188f242a8a3e839350cb3980a444ca767358c247c841ea22cc9b90a6426c83909468fa0e918492b23c9b09120d36af041c263ea3041a1aa384acd828d)
(k 6 8 0x136ff56cb10a5245fe8eb04908328eaa360885a8c51d852258c244d8b1136a9888bb0b72ed22952c61307))))))
(br 95
(br 128
(br 77
(br 102
(k 6 8 0xa51664254a275f2812da48eaa1451f11f55c1c33acd2ac923e18c8724e5e212939184f4f28493a638b92f23e31a8e1689)
(k 7 13 0x324990ab3c82ac8cf94c8f110d4cd448fa1a79528872429916321d122f91f7c9e44cabd6a47c5590764d553a29491925afa5e930e224cf24490a9f2ac4795597a1d832701e4eab524a9d4482ae0e91a7592294b316b071517ea432314a59bc53210a9927a5906d92a25831d25e1e62e2759248c86966550b38ba5e28e466d4c855c8d0b05ad54b3aba0e51c5cbf09))
(br 102
(k 5 6 0x2945d8bb9384ebe61681055c2c85acd2ac9146958d613aa393884acc93a8e1689)
(br 132
(k 6 10 0x2472b10d93859cbd0ebb04cc8e0e4dc39c1e6a0711fc891aeab0793aac978a6cbd37258be23c47d449cd564e13993a3f5b2ac9325e9bacd5e23e9b99478cad0f0b)
(k 7 11 0x25e970c9224997e8992aacc85b042ad321772f2a291cacab7ea160794ad0e2a2654ad330b0d62a9824e886aaa9985a8caa89f358a8a469986aec41ca32b46b3c8894e8651c45910a6b60aae4ea5064a8e2e1ac52994a592747eb6a30c92668ab3858591326511f7ea545893a529ad56af))))
(br 134
(br 96
(k 7 11 0x12691c25270a346849a3656ff0c94985943c8315ec9112a3318ff192a31062bd929346cec2261210ea52642ca147d192899384dcbe20e839dc251aab27223e7fd263a28caf1f5930b2126484cc94831271ae760aa9992b24fa0850c9a49e5260f26b269073b17cb22d4ab1412d63a9b8a313537648ab41cec8591d193275597c325fe8ec95129b)
(k 7 9 0x1073b3fc9dcdd231765592e598ab26cbb4ae47210a55a859bfcaf10b0f2bba4a964220cab10e3eaec4187d21d76559fe12b108d2c55e10b46abc858af11a27cab4aa6e46799085d9379da344dd3226f234692b212c612c9))
(k 7 11 0x3047ca94cd1922ac14a71325572709b4f89dcad56cd788931324fa6c2653ebb07178962ab84a543e4bb1e260aae4e0c99da4c275924aaad5e13af91514eb2427d4af106b6489f938898eb053609f2ad2a448bb2ad32f107d1569578b259b251760fe2264ef113258927788713c43fa943088d3891273aac2556ad)))
(br 89
(br 128
(br 132
(k 7 9 0x132a3254b1155163418faac4d66e224999789a8894be17374399ab5066a6d5e26c5692ab742e3e2532b0af1cd330b2ec335761d6529b97b242c485936cd919432c494b362e26c2ad124aadc4de8a25cab9cc2e3ef1)
(br 102
(k 6 7 0x45cf915658de2b116e137637891b2369b5aa2421d6244946225365451b23641c4dcbea31d12f47d365bd8d2ac9)
(k 7 10 0x42d32b510b4cbc442c9b4c95ac91e225e25f1b43ad51212f4dad5920ea46d0eb505923e97a1e895ab0446c87a5ec14492ac9acb0c4c889265562644d8c14bc7543a256a2bc2655f4309bb18b726d8257c7de24bc7f0c18fa5eb712e4ab0c3063e2d44490ac197a6c518814d89b4cabd931d)))
(br 134
(br 100
(k 7 13 0x2b21c56a1c553412c414946aa495619fe15a8d11a4cad48eaa55f210fa07d2248d9d90e21c35a36532f4858626c28d6e16e92cbd36898e8448fb3905ba5c9b3ec85fec102ee6f2f25ea3469820fa4692f0fe57cee6f43909624846d4a93711f36a549187321e82b11291d487a0cbce309)
(k 7 11 0x16b210ff26e432323a6195e11aaf256568672be1ec30552bc9587c74918af87bfe420e24849092b1f55d041fe8d51c8e12a923a7f8ab84ac423eab2d63a24297c250605541a24af11a44952c32b690bfe1ec1))
(k 7 11 0x5486b609e2c31e2cd15264861aa461b0461bc460952c935962444f111ac966c9478846992c3978559e30958ab423a2951d30e5a0d70f66aa6222aaa9162972ae124259215aaf1294488bcb455a772564b3417717a4c25e295)))
(br 131
(br 97
(k 7 10 0x109091a29f21ad530f1014ea121bd22ab048bde12245f24be02b515226d3a1514f9ac4e90124b5135a6e5e7bb244d8754789b29a8f9985ba3d762a2546be54c94afca42be53273588f2ec3c8a911e795da6c54911495366b979112aa35937291525b8d64bc9f4dc95eef1)
(k 7 11 0x91294809f2788b19394a2c6128b9ec4bd222961e25297c25e2b715284891122f9038a7d531116e4cc056a4749523a546125bcbd9222f372222bcf65bcec48e7a554b797c9c18c57d3e5bc065e2ddef0978a6c1018e9e59227a797890127a58c9d222027ca44525294a9eef15294f4ed272441075186871a49cc3c473a48f1246aa23ef14dbde12ab))
(br 77
(k 7 9 0x2461f3432127cd3c90c7d22ab1565b83a91f214c893a45f2b50f948e4e48e3a25c4864ef923f234e8f91f32f1453a9323e4f3215a8a78798fa5e970979d61a8fc8e12c924225f0932427e2e45e9a793587908ea127991a051e45c3ca96860f2a548e3ef1)
(k 7 11 0x10b14a918f65b8f143aec2bf093c54aab15f5a99214a44c2de2c309796f3784a0c938bb8480aa5baecf3272167cb0e1e2dc8715b449f2c35a90b24648e12bb11248cf2c378a3c84a4e0f30f3248e8919e4c95789748e12f185921474489e2a508764a47095592116d0b1397c9ac3e4773c890be522ab2460939ac7790a45f2b516a3e64284b25871f))))))))
(br 123
(br 104
(br 97
(br 100
(k 7 10 0x5795a4ed530d09daa457921456769186a9c22b3b5488acecd621e9d0f99da369113b3fc543da468aaa446bf54f1f0d69192d25a29d5f4128620e9e2a5eb290b78acc6364544fe62a707748abe162b41dd2627e8697d06a906b22a834e854a2a8348abc4e88d7e89d0c6918a89124c8307b1ae528d54a9e7707)
(k 7 13 0x4451f27627e530727612aaf27c0f73b88aa44ecd68d8393f48c4ee521ec6b54c1d4e2bc9dc344ed82f51153e48aaa677371764b4f58d89529cad0f99a9fa4a51a9d25a2232da1848895234d3290d311aaa1aa99dc1d070f21e1772342c5287725e5791587a0d52122af56cee0ef1))
(br 93
(k 6 8 0x23c9f216f109924e16bf14e5f85f9073b07b9dc8c788995fa4e56ff0ff42c2dd073b95a0e09b3ccb57e4350f1fe53c6c968a3246630b10b96c1d92f5)
(k 7 11 0x47d5e4e48ba76a97ac3c21a98c554e2a5eac903fd3b52cade2276a508a98343579d57e41c22b37479375f86d2454f31152f5648a74ac52afc649112bd7f310879594e14f2d4c59221f3925ac95fbd546256ff12f9893b7fbc414392bfc2bceb313d672294a30ea9395afd370b)))
(br 122
(br 100
(k 7 11 0x2724e582668a951a9c4691b41d2246d525faec2771f848951768d20e87b3487b0486a1e83982a915260c6d4ec309108986b04306570909ca8cab0a336aed2204f44d749bce46192f2bd274b6087324cc366cc54e28d07304608a38bcc57f0b)
(k 7 12 0x61aa414e5da173f1770754c44518954ad374794e0a75293b83cad7647d07276a761c242728329d464ec2889cd5676a942d86c117647c48cb5214449090788b155220c89112a741d624ac98841d1e722a3390b2a98888d9fc428852a6369f61848abe173710626c839ba16c522226e721398da1e896189c9870f85a9d82ab0499770985824ca3a489b3cc743c89b24e6e92ce582bf))
(br 98
(k 7 12 0x60afcf107cc7e1e5f9e2a32123e484c1e1e2657e27684c8de2bb2424ac9b5484c9123c89998a6ca526e5fabd828481073957a62c113698be4295317c8a92bc788f9609529b8883bce4f12942d8713b9ccaf0f69b84c8e3e475114248dabc4453657a13331e288887cedf2475362a55e077aea944c87896d2a0fe879dce27326c2a52aaf84c8e0eab)
(br 95
(k 7 13 0xc11f257d1488c7458844c752b60993310fa5787e992952b4e709192cd0f14252614a66be4c909aa924a8e2931a66256c2646bb24a788ad476221327ca4c7c992cd09364abc7892b60a6e630b19216af912149ac457b249589b09c966969328e3a126af64b06170d)
(k 7 11 0xb50f998bc442511879e2111879ee46bb043ce7099184dc24f18f8424e6245372388aac2ee46222bb879562770f2a2a4c8c91820c7baacee1f11548a8a230f09144552b57c82355ea4d444ecc59226c98c2c97cec548a99da16af266a190b5593f4bc2dca9aac3caf9dc45e2c3)))))
(br 89
(br 141
(br 100
(k 7 12 0x20d2529c2b52eb104ed3d38a5e32cd06954896c650a4659a950b7ada8626495839368ca7a13651a14257198489b466429714642d194bb363e14618d36853355f0115212e4d933194053b428549322a5365b07d90962978f8a92655ed11314a81fd02959c89b4bcb11014e512a3608a310f2504d90e20a8d02609a339163195480af5f46953390a958c648c9194ac059af5)
(br 90
(k 4 5 0x6089923e894388ca259b01)
(br 140
(k 7 13 0xad2ec14f3b5da0415b29cc70f2b443aec4ad45eaa92649c8a72665e1773b26642d11a22c499808689a454bd55a034c1e7643ac4404d2995da5c3d4a34e821e721ec43a559b01448f533442893242853e86d214d22dd9b3b0da87588bb0612050e2c4d2c5139908874e6a214f43c842169eb15d8811254b539a7c84c6f5548536429d0934853a1a55258ceda20de31a1449a1c454c22c50a544d1549a53283)
(k 7 13 0xc50565693ad3d5212192906a97c92160bd4212cd83866a4e03230a903d2d34f0a35b0c5a7863ada5c4ad5b9c84e5452cd7e9e8d54c8425cada9e4baa49c94f54a3642d108d3049694546aa642f97a8af3d44493916e897aa5e030f))))
(br 149
(br 120
(k 7 11 0x41c9fa8651c64588294ef195f8afa2e425107780a1228d4d4fe32871014590166c5ca8884a957e0995d90952afcf63154621c458fc9e93f22e42232992957e7b6889fc960f3b27a4068a9084ac1c26d0e4c5395153252c04083aea54b19d8894ed0ec5848d109b4c8d143c05831f132528a34a9494c41a48951c658a33466a7a8914e92b145d9929d82a2afa359b498b93d10a458e7314ca560f2d)
(br 135
(k 7 13 0x54c2420d0e0bb84a0d6319109224c143a325ac0458909628566a2a9272c92326493f295532111a4a851d44a8c85321c52f485521c4a90b74b9b563092421ae72c18689cc3497a7264c845392f4e6b71903894e41cbe426968cec4a98b2d09693a2749766c656212146a75a24e58230457e5a25f5157d1b211624e64217683a8c655205bcfe8212b3f80b342dd2e2de72c12a24fd51344c19caa592f5)
(br 132
(br 150
(k 5 6 0x1621328d98a54234a34ac645891a5f8750ea4c9cc5898238a1d2ec5)
(k 7 10 0x10d13b8684aa6c98a34989c41856260b163ebf1262fe3e1521dd925fc367741107a48c924c64a5480b3466c5c988a9a4a72998f8bf12eb128c484f6a191f29d470d1635452a5899b079dc8c5484ba645f8bf4c9de923f4336936306d1857e8b92f4cce63e2d45da5c4a89953b242de7e830612ec34aa5062c52ec50614bca35dafe7719))
(k 7 12 0x14954a022fc8d68c8c7acb45aca32debe9690b1365bd7e022168568b24549924c8a9b18f510a499ea8b1ea9d4b44b547635d8a69a4932c614b6545a1414b254990a3e8f69d68828d4f0d4944295266a4b494b44952e12f2888143a0d52f59fc642fc90a5a5fb15826488323e96838d252d64afe322c48f8890be99a4afc4b91a2fd651625fdb50a1f4a720d27190a8a425542b25a2fd))))
(br 133
(br 135
(k 6 9 0x13abf48456e424ede256c4ad0d7e14e3bcbd430a7a1abda319123788895a82d4c997d6c5a9934357c0440895a18bf49582495a27c8c98088112a66b249699ab116227e95a8aa632f5)
(br 120
(k 6 9 0x2129f95ead0bf9d837a475749aec6884aabd5a64c7c8a931465230e2628694acb5762631514ea492b2d64c1ca1a7e1a4af92f578e84cacf3f909214e455e43494f466d34999186697e4bce63f01)
(br 100
(k 7 9 0x12a4050a8fc842fd3644883cfd1f4b8d13f43451b21af98c968d143490c04869218098e4621a68c548695780a3f21af9d44aabe3d43362b074b919345091464ac857f3b0af47d21405462152a1dc68a02486322565a850869d6929290980abd7e99)
(k 7 10 0x242a9264d115268a0ebb15a345075dc8c23b098fa0e1a4991398fc26021d50796884ab41dd1f84c04bb8ca5c48c8cb34569824f5234cc8602b5125688af2ee323e4d17e84b57719908ad13b5d8bb58c6612144b523f190a4cbe32536462bb398fc2602bf))))
(br 145
(br 93
(k 7 12 0x17e2fcf651862a8d2f18b5717f151461c495abbf50a344978fd486aebf49c642c62a22e422fcb14be130d0ab93b5b233679094d2ce4257e9949c047c9a224c668c922f494acb5e2334b11314d51a950a9a498b2d1322fc8d3c52a58a4e1307)
(br 157
(k 6 10 0x3c5090f6264c5519093c43d94721568612c5094859319192878649ed6255e42d101857e909630956884a8d43878608c1519631516309146ababf2164c343361212a58c255a4b4fd05b4ac259307)
(br 77
(k 6 9 0x849e2ad0ea0a3aba66bf3c5331d10a21295839094861a22c92abda2c91460c98fa8c40a3e49afe120eb3324c2be6697877abd6e4301)
(k 7 10 0x4e51d21278ab4c90f1a198b0115a9c8f1808a3255934d12140457b24f1539079990927af112a68aa4c5272fd8fa644a99a2bc892149524d7e1829333464a569a21478ac4369013050a4055ebf4cd6c7e9264542656319689090b164c544a884a2b19325635b8687f13278c64788abc85098cd6c2c4cd848af525e343808992fcb13348ebf480bc60e8b))))
(k 6 9 0x7a9015a86b25c90a5490a6d9240466c1de22561e43c3e61e43d270d0bf49c045f9268a9259692d45492a4de3070a9878a964bd57733)))))
(br 97
(br 104
(k 7 12 0x1ea9b29c64c7c47d0f9c9fa9511b538f59589712ec98fc847890747cf2236a709764c7e420c98f9e6e2631523f521468f58788ad24f509153abc1dc91a6d5211525d371b5b89d1214ac6d4e29c9157c7d9225683d24af789d43f52a3c9521e48fa54959fa8aa36838c88fc547923e7aa549592b2be53c6e3f2164826e562b60e7921642e0e46521959ade34d)
(k 7 11 0x5251f0af4ec650f0cd52982f10c112b091274ec8446d274eb363e57b24848116a595a4679788c95784dad448e1212a1e5375f90b263e25eb515e5343c9529584a2ac91163c835c2d5ef183ab41531f29df207551a9d8233426cf2668ad90be4a883e5071f4ae42a98c8a91f254982a78784c50a548a360a6c6090166a9c54a162a4c195c3d92f5))
(br 93
(br 95
(br 122
(k 4 5 0x1f30f0b1275a23359333)
(br 73
(k 7 11 0x404c516a2327d26628e56c552bc4316127892f4ec529094b6632b09552613238c8254619dc261a46495a3228e47090711a49b91d5e029913184838c9d0b80898cac4c6af2307b4a898c8515424e33b8c89986ac44a87923315232fd58898a6c839f53ad1)
(k 7 11 0x99cc4c584c1c1ece6419094844abc5460e264963090ce3d9472191c643c5314a98a18aa31e20d24ca8e632b8ccb4090a566286c8e32091cc52a48cfb19648436664c50d8598a334a54c50d316472143e022427ea0d0b10d4c6424362b330fa3f6628698a4ec8da285)))
(br 131
(k 6 10 0x56ad43d52d53b242565af125a19278b4676262c97aa0c3c5a23c58a9316a34592315e33315a254b1098926835892afd3c5a22344da127925a49bc58b23)
(br 83
(k 6 9 0x13254c64f140408334c6495a62c911b4ac8e76d1026a6b8dc3df268851be423643195491b23686a8ca911a48b3592f5)
(k 7 11 0x2a632f5084a5b194c83da4719548549a49378b148ca1e1ecb73f45b8f70f1197e88c9ecb7909a67624221dfb193c5261530f7ab440851e5322055319021cf2a54ed2d95bc58a0970d28324e331b02892f2146d0a2368d49c8c4b92627697649e23c52191cada204a9469198b25ea9b))))
(br 133
(br 77
(br 95
(k 7 11 0x46451a72f9062cb6563150d3d63ac12324ae4652caaabdfa0a527673694662ad10a38c8112a76892b1f8e826632a395bc4919460f2c1274b5499731314cc8d5e0f28ca8e3e4cc9328e1214a5aa4caf1471f78c04458f1132c1276960ea4cc8c4053a205213051a1a33912568a0323435326357860c343c63f013d546c9)
(br 100
(k 6 9 0xf10a357825e3f214241e63e48d5ef156c041e4c61233112280be4c151bd41fa78a431f31a662a4fd3c515a188faa48fabe46d1)
(k 7 12 0x992b42b642d118a2b5a3231ea1194b642a924496b058a182c52b51980a5c2329ca1290c7e02b522a1233cd2e3248d5e47c0af3cd2e322a49092152e323e523a49e63ead276a48974a94f2b6282bd5b430e61f279a5860c74b60f33991c7c3048e918b72b68850d233cab45b94e62a145396e5aa4c8382654723a1abc3c9324389ad5e5e9083c83c9ed5e75a58c151c7e02f1)))
(br 81
(br 95
(k 7 10 0x670951f4c533c64314ea224f58788156be42b512112c50af40ab44492a998cbc4328f13e9120694693321869eac110228840d0cc64c9123352a0f32111a44b061a305eac914d3590914af1a492f19260c9dea0d662d26561924c9828cc8491c245788960bc63f01)
(k 7 10 0x48d0f3c464bd4485094ba4624284a5d236492378c7c809094052e0f3017892d1232f92a80bc63ec523e87a32132af19b1f6484d55ea4d0c4c8a5a664660c7c608ad8f98de24b51921e968998ccac8d2323052d959233e4c18fbc58a46460c3c5499a4e52d7c98295b25eaa7))
(br 95
(br 128
(k 6 11 0x334b12d4af10e4ca945794a2bcb53a85352356d1f32abca9a9aa54c9ec295f25154958852d45556e6a4ddc60d6532424c13344a9093c53260abc909e24250f3c532a5a6cbc5a8995794b07)
(k 7 12 0x5294ec134441de23495e5285a4bd0eb121a424f18c9a2991826896215ec12c6e250d0e21a8f9ed0750c78a5aa4ace52516594cc74408b5295e2608316b63da873b5882aa7b9d9f4206aa593143892a1e260a9c951c4b3434c8f97ac3c5796a4c44b54ec53d58216b077888a9e222b439cabda275))
(k 7 11 0x8caa44c92eb12d49f92d4fd5280bc4122b14b8b17896a35c7c7ca028c96a25b2b15e529624cc05e30702a460a94d71f0d68092b0778b4480aaa1014cac4ca3d61e3d65a2c4a916266a66323451a01a4eb2d95c1d1f13952982474369d52ad1286b88c13a8c1294cda68b14cc05e22c444b356aa7))))
(k 7 11 0x1f28325e3212e9b20d931f0992a63247d2e468af0892d9061352f1f64a9c7c854b054e4043e552a7878a915a80841a05529b11f54a9e320f9548989f31f48a02405829b1f252c9749e6223f276099a3e5192331f54a9d92f52461f2a787921424f98f825d4f0f8088089790a641b42650b214191f4bac44ad1f29d2e23e871a4f541aa632c5)))))))))
(br 121
(br 95
(br 129
(br 104
(br 96
(k 7 12 0x4a480c849c89b316530d12b859014adfa24d0b146c5529014ac50c7c509334f603174dc7426d2b8e89b0974d91b2b9084dcde1aff13712d32a1e161fe9312da49574de7299629210ce4bcbc80c7c2aca190cdc8ea5a26643174dbd48592610f0b3f45061a8d558fd5188ba3f014a455c2e8db513f6aa4adfe3f62e8fc7494a724dea223416d0e6da0c3536b9)
(k 7 13 0x11d50bf45086952a6c90a0292a0e495011368925cb314f4c9171dd12a58e9252173741d864844d9fb1f137257f9294849ca42ff0a192b0dee9d1fa4751fab88ea3e9b09b4ae3a30c4dc763efd4b91f10b5295b4dc74f58b90d2e42770b9289b3163ec37ba8c8b85893b3f2cd0e83878acc48cc94da7490c35fe48c589394ca8225c55c1cf32d12e59c849c89b4b91759a462360e9d7a972bb))
(br 128
(br 131
(k 7 14 0xbb16650abc50b3430cb95a982494919723264b5166a128d24a1e56a112649726724a1fe7a796693a27b1d60a122d4c12c64ad3dab8b53c4c19dacc5a59a13b2578a1281b6850972cd304214b63facc1fe4648d5e495e24e909324b966a04608af4c8cd5c9b6a29b145579331366d1fc1fd1a5caee122bd0978850a6cb3213330be9d9b5821325cc7446973095acd4214791fe1228af15793b11b3547582c5)
(br 139
(br 77
(k 7 10 0xbb132f12d4cd0a55d96a3d52e2af5b0fe35a949ec8d9a792725554d48c9e9d0cd408c52f8da47ca14b89ccf48fd8d5b59abc294bb3591e6295b4dd661646b2ae9bacc57b14be4dd9b09109328469cc5bab91f2786f0a316cd24f4e357598c50f55998b5111a44b34dac1)
(br 93
(k 6 8 0x1dc46a5c7f12e1fd4a0da8f5c88f66d8c36982204629dc629fd4b4f14faaa6e10935a5ca52aac132a1c55666918314cb23ad93531436a3e9eaf)
(k 7 11 0x3148718b093d4cd0c52e4f54254626b095a8fd2cd9a6b1392754a2e4a55a98223e97294c1578329394fd2a4fd024b112608950c625a054b4f081a793526a65adabd463d43fb34870b54e472af59c2c5c9ea8482ca953a47c8493d143357a995820f58fc8c7e98a4251ac10c58487fa792a36dcd5e246214368ee8d6087f59d748591a3f9ad9aab)))
(br 155
(k 7 11 0x14ac34249098684a745c9ea48612bb11f484275673542d8623447d233ccd4fd42d7226d0b1235ccd612b506b90895a770d47d7209b62a6b232ae62ca49ac8612485eac105db04c99090921264c853614264c86a226d217e859c9616cd)
(br 143
(k 7 10 0x13a1729f60921247295059a9b1ea5c9862953a4844ed147ed5c85cfd9a2e4f513f7eb35823f55e7710b5a8fd42d9a26cfd6083f50b3bc744a5fa85b35e24d682870b97e87eae4c3958272af7e8af272b95ad54f1858f10f12bd92750fd8e9eaa12e53697)
(k 7 10 0xb31826b26c5c8cd40aed2b07ea8c5ca76c1358a3242cd85860ae4a7a94629faaf5d8c353d3b0a54e8a52e58266cac66972bbab9dc304d69d8cd2d4c14d90d3049091d7ed9c9adcd760b3c854a609961642cfd1fa85b349f966b50d642de2c195a1c358849fc6b4d89a9fb1d42576486162127eaed0bb38545fb1d11a2bf1d7ea4c78c2e5697)))))
(br 122
(br 96
(k 7 10 0x26c389372d2b69ba461434dbfc1dd8b0f8e887a6f0b26e3f3913b83a6e149504db070db374d93762842b142144da047d66cd62f0926e28439843aed3f433894328349292ff47c2667aa4c5c339425284fac4a13c89f5dcdd3721)
(k 7 10 0x9b26e4d9172ce86bb24683ae41074da04b12865a1632d5d892acc264c22cd0750ca59ac912383859936811564dac62e184a096323484308b191c1c544e24b5622c643175d8a325483a6485a0e26f4191ae59b09))
(br 131
(br 132
(k 7 11 0xb126af10bb408e278840aecaf2c4f1a4ab426d025889bd44c92c576136b15a8af08117c2fa26d29b28620d372268217e6a2bf23a4a35830d1821264ba05762d447aec5a977433889316a60cac21a6d60aac4ccb540aed1a16b412834319a5a8cd2bcda8f099aecf20e6816096a3dc5736c3536b91e2588c93c5760be9f09b44937469b582c5)
(k 7 11 0x4352530cb90c2508da6183f92aa16682874136aec26d42cd0bb38936b55c85a450ad46d4dc7426cb350b344d9352349b36ae41b55ec560ca48b8a10a1619c4578a12559a7f09f50844a7acd4aa6c57b1652314a2abc4d53ac30fe1b53b113454db364af1))
(br 134
(br 96
(br 92
(k 6 10 0x1ad2b49977571265dcdc2969dcdc873585069e6d558369ac9b9dd768d1124ccb54a4f22bd022529da82f74dc5da1cda9b26f0b)
(k 7 11 0x4a5215050f14190a52f710f9c89b0eec594a949488725c85bdd0631448eae9b47c85936f7a4c742568d0b244a6e720a31473b359768d31447d236489dd7e429ba489598ab307d4698abb26e6eff035a342ccd6c52ec4b8be9ba48c526d064ac1acbb468776288725d37497f850e43491214698a4da0dee0a53597655a342354ac526e6f09))
(k 7 8 0xbb2d42e576204b128436ae55ec90f25263a7f89b5a8f742c9b578c32ec43cafbde767fabd93211362e56a0975cd057626c5cad497a6691aedfe2c41fcc25464654642bb9b894a56610b595a044fe3a95ac44bc85ef09))
(k 4 5 0x40acd5ef112d4e63ac1))))))
(br 104
(br 123
(br 96
(k 7 12 0x1faa10e624d7678a8c4de1a2624ee5345132468aba82935d9412350b210851f642a189a6c2866212ea124cbb1429b908b4a8498a42a786bfc4ed1f9c885ce44da16999089b44c8684d91b0da8907436873b94a94469362345065694a4c505371f8691347dfab9)
(br 93
(k 5 8 0x2430b45c42c8d909317e8fd4844990b314dc4c26c49bf6629292186bfcb9)
(k 7 12 0x30cff26c78a1a214f18b90b21a8513b85bc54a2430d24b0b6184da1e98c7d720f2216a5284c93083dcd50b13250a6d0b21262879214c542fd0a58f93b989421333128454d3b98cb6165144494b2d62bc626a31e242e424c5fa26b213f5fe05b9d91349d0c1de4249495a26a3969254e5270b52892c1d132771f131969430b61931272214a198c5c2632d3c512284f194c4d369d)))
(br 120
(br 93
(k 6 9 0x9bc2d1727e968770973ca4d3a21621e2e7dcb4934cc749692d988c527e7e262598b343cb49fa4d320fa7727e934ec4c22641c978ca7526ff)
(br 81
(k 6 11 0x9898618a4ecd75725afb52c6429d870b18b13101227574d8c512aa4a031942d4b1f101ab8fb98898a960692fc665afb23b0b528c51429b1423165b4b89c5c9090b3149dc654a295870f)
(k 7 10 0x11d30c80a0e7da94166559f6267f88cacc31a858624b4323f0b0419de771952c3c8e90141c98c5d4a2531323aff069aca7231652a587b04529867e8fb26c83b0c7ebfc47cff203174d93b2770713e24d3a4ac9f96bee32a59993b2842b6b693b3b8ca9426ea11673b8cbfc296763ecfd2771950b0e1e97)))
(br 126
(k 7 10 0x43c8e91f7f89fa1f1f5ca5c149a3cfd428791f45d36214a125c9fc7c898fb4bc3d8624c4ba7e09f112572b67b9fce61f1f5ca8c4ea6e0aa1566eb30fa988974dd669d7f9194842653f312629d8988ca27572328ea273704ecc4978cbfd2609959c4c89bfcb9226c1a4834825d317da1d331d09b98c4e5abb)
(br 96
(k 7 10 0x25cbb0b626a7b428a1c852d5d85dc84a5977293ec4c42d3208d9dc34c594862cb47d88329e1b3b9ca942ee422ccbb86bfc217398fae4429354b972284509e4214972ee6a99908bb0fe9d033a0d8aa51e40caa79a93721ca7858834dc32a9d8a992e672f5)
(k 7 10 0x25d62792744fe4248456c9d59c65fe851194fa7e10a995984b8fb4c9e49d8ecb451c8741c973c9254b53a2649526a97059b249f966314be9996a144951a9d9c9432c4968da9928625d6210f434c9e412e792666a48cb3a1a7642f5)))))
(br 89
(br 135
(br 96
(k 7 11 0x1299ac4c9ab3478a52474334e33b03fd1e53139aa42a10a3c4caf9493513e2352627c939ac1e12c518a3f9760fe26576878989dce5fe1263f98b3b132bb5785787f3e93b44cd49d95e8d0bb4388d57b16130d0315324e96416d8a85a053509941c367227496c2c1769f42932c514353d0651e273584821d47899fe42f5)
(br 120
(k 7 11 0x26b2925290ab42259a57a3a142668a157cd65290cf494b147f99a28c9d1fd420fb9ab363e102c557c94508972ec24cfb126bb4ebfc4dd2641d37256770904ba156a0a3db4d33b4e8b527542c39a89d0ce4ec4c2749750b0c4b84ba6f3b4ebfe4221c7b26a44e422152a9903ecf54d908bb20d250c2959aa055f19)
(br 100
(k 6 11 0x2424d5219688ccb5fe44c3e92b191270d8484c9624ac25eabb0f54650d84886c25029084661281233214c95b44d5a50abc2824d612817a9294241c66b414852a4d4af0929866b2948542cd)
(k 7 10 0x1fe24267528a5cdc976195b578610673dc8626b510d5a8f511b0d15b24d0b4095b90c655e44c9a896d6e43190614986157c34a1a32f55dc247a90d3d61207142bfd3b2267fa769d2424acb4436762565b0909596bd632b1))))
(br 93
(br 120
(k 7 10 0xa4a5b191654ed2d9089d99a931365292a6914a77a4c4c26457a0497242878c85252696890a4c3d9032dabc666e4952d1474de332189bfc528cd0ff133152504c94a71256af1996855d029513a4a9254cc4c9cc055f172528c93f92913465294948a9fe84cd492a273f498495325254a713146687f8f66936909334fe959684c9ec46525bd9f42ea044a9fd5f07)
(br 132
(br 96
(k 6 8 0x48d0707d214a4a3626c513a1348598b694293f277354848ba4291d251b011020bf6942832abc90ced1a484a33ec343f8a49f47f918429214c9962ef5)
(br 100
(k 6 9 0x1ea851267d0f5328fa147193d50142a64629218c8a59239fabc90cee020619ac5dea15e6186a34519074048bbd59a95)
(k 7 11 0x2933715f1718a11aad3168a5ac1c5a8c24ec51a43494295f0d16a51a1a16a51a06924b4af8b82a3379da92a3bfe43190874692f4dd3f498839ec8cbfe761fb554643d8de8d57c048089fc05218bbd445e6215a77a49315260e42cfd8085450a7f8690d0ff4907fa6f3b4b4c3218c896c5deab1)))
(k 7 11 0xf511b0112a1348d25602c921a44c3690aff8c8949331308d4cc35824642655f0d64c541314cb04c98993744caba5aff25b1703ea14af7fb263213260d2419a6726a90a1d0a3bd5c11b574cabc44eae23a89a6446b06933713260860b36ae57c5e02fd)))
(br 87
(br 120
(br 131
(k 6 9 0x2b4c54089ac0533450a2a04934d8c547c8ca7eaba4e7626a93a596c9aa524d632b513554d174da760d264c2e7e2928acc44acb44a87b50c64284d264c96967f)
(k 7 10 0x4b87ba383bc844090e95abc6413b8c93721abc4c314f64d92d2cb3185815eb67b02b9eeb75709aa5a3fa06134b8c90b16a56e173f1355aa734b80c5c28632285fa2058a03dc86324e43bcfd8b019d83d903170a1a492a8989ca0603574d8ad13295284c51553097b3bc06171f))
(br 96
(k 6 9 0x3d45086946c04123a395798c4d4223444e96992624c83fcc542c986c548394b2269b8689b22f0b7a90b2164da148d8082267b26eaea5a358b090a489998a862623602fd)
(k 7 12 0x26d0b2021fc85936236032150b241573bce4978f9238b92f47d3f1318a92f1950833626a125e3367f0164bf4272578b848e028d1462547b1f42b9dcb7199d88ca024056b4724d364043da34fd25b0b9f8405073da342d88692a6124e0e1ee2f19202405518bc2e960fe85926810be585214c626216a59b491a9626a1602990f6215362030b9f90d41d1322f01a5a359309)))
(br 81
(k 7 11 0x44c0423f014c99250bf4113a4cfdfa3f5423d44b61622ef584a548aa429687dc5480a26fd9fa8592cd0a103fa86270d4d8fb08986a269b7f90d0d3018484c626890a4a428d89a8444846c8543016681f532408c52970b8bc25eac1095526328987d3347fc647f94ac5135404ce9b8f9131193165aa5113a4a4a3f6025252544cfecd2023f9133fc4a8d23ec26322258a15c7f13a405831f4dd5e2ef1)
(k 6 12 0x4247ea127ab048590b84986f126a29289285fa0649131f258f143a77013d616224c1085a0450912878fa2ef17db346190184886a03093d5821f6425eac120ec90a4a24a17ec059b4b)))))
(br 79
(br 93
(br 122
(k 6 9 0x4c92d12f218c9724d438c85830f266246b13064212386cce0e1467b25c1e666b92664c533486a2b109d4386542b062e287210e2b90a6c5e32b118a214719ab061f09)
(br 150
(k 6 8 0x3c49887ec4c9ac1de23f50958a542130744d82c51318ba422949514a62a0422f314aa65e24c4424a587c5d6319)
(k 7 9 0x1130f2a518a42486c4d1ac11098cac47b91944e127eae49891990a023f44c6424561aa4c656211b090b2469093dd574dc3425e9bda53384b1582851366288ca74a53c9194247e8f74d9093fe3321588c50794dc35824247da271543c2d62a87c1c608c17b8c18a93316217d034984c357293)))
(br 123
(k 7 12 0x50cc53982dbc42e4da2db04b54d898a6c28586f111b099ac1c5a898b357216c5cad4a3172cd848b5315e205b98a6c49a3eb910942b140ab469cc5b099ab873a4bf6621fb319a89b90a858313050a6d6a1723fcd655a3452b148e97222479499312350a4853150a6d830d)
(br 81
(k 7 12 0xcd3d422ecd265fb012126688fc05fab91868083590995d5c89a56ff2430f0ff4854b1f08547cfa1ac8fa921165a892054b178c880a949919a3362e897e90945d8af103ca4d727a91a23f010cd43e3eb97e8f52958ac1)
(br 75
(k 7 10 0x30d43191428cae45cc248490f5c887bfd093d486a1287ae66ac114246b34508ff30e023fcc37d87dc7495c24c32423d8c37dc3e32f12962e4a123a61bc6564bc50c5c2a260a7f1d508a52e4cd30e3f2b8088b91987c7449ae48fb0df6fd)
(k 6 9 0x49a3f19085162938c84d4cef10e6528fb61c65421ec931fa1ce32a15cad45c9e2cd1ea3150d33411b358fae4908859abd556484335427a94b5ccd4fd0849ea89aad0e52b14b6c1)))))
(br 74
(br 120
(br 139
(br 87
(k 6 10 0x28cab05bab9329b1762c536971214b43fcc49cc06167e85dd5d294e45d8ff2d3f6322329c9847f9e58aa50bb26c4dd5cb64b531424ff07)
(k 7 12 0x2ac9b0968f27b9fd423dd3655b34296160d28c8f31d232ff142cd233093d8b13dd369721255d9a4252e47c2af5b8c98b2d528c5109a4a6c4d9193165a2b4c984d5c26d4789bde62a313f898f7668493361218a52c4c4b94afb0a52d8fe1b45296dfe8499b070592d9922948726d3226d2534cc65abb))
(br 149
(k 6 9 0xab849c50b2629b26a41d3685b34998a5426323dd338591d334ff7e8f74da5c7f8ffa58a5066c7d370144c62c26ae2629b0a58993b84b15eea3)
(k 7 9 0x87a9457a1731142284d23e8bb528bb2be62ff11d334519761fa9957cc65e0f24ed46a514a1a49998abc57a7ecd8f8a32bcbb0bb52c642be629b7fc040ef47519761199dd5d475784dbfc275febb0fd7fabe621fa85abcbb9f8a51ecbb0a1a66629b057a64c998c2def13)))
(br 102
(k 7 12 0x4fc284f225e7f0110151c24648b984bdc9899214696bd455936325465d90b2ecb9578bb176af838bb325eb31848ab26c57c2c47d4628d7212f3f50897177232855efd80c5c9185dc5e624c4abc8c519edea0a325e7e57bf50b50885a8c4d91798aec2cb3f85c059321)
(br 126
(k 7 10 0xbf09089cc42963f014c84fe031f5c81ee964bbfc242978cb0c4b93130ae542a31218984c63e4bac42ad624bc5e320849729b9189b4bc5e02af2323de628093140444cffabc642be022be3296c5d622bd72bb)
(br 123
(k 6 10 0x2264d81ed7713858ff085cc50a4e9771364c842e4c23250a13642d93314e949163310bf175780bf2d2c4c998c857626e0e2569318b3b2149d8614990abb1214c89b58abe1b09)
(br 132
(br 93
(k 7 10 0x15d05f294ee57a049bc044660e23307232629de761fc9fccc409630f5788cac5ea6127e80831a7f6928e621dc318ef1958a143191910b31119a3c8ece3d4852632d9f843dea86d0d0b0ee48c974e8b2d9cc3195889bc044b8ee42c650d64c84869199898a21418e66af0871ee669093151bd6ce03dd6e5b1916290bd61f17)
(k 6 9 0x464c25b22f0b098c64b685a8c0ee8d8baac2166210b318ba0e9b12636855a2f1942cc2b91ea8089759cff43e3218a1b6333b2ac9b868c542c9898aab26e2eb1))
(k 4 6 0xb107fc65632d2161b4af276324b48cc4d9321))))))
(br 134
(br 96
(br 59
(k 7 11 0x14b7f972a30af2ee428d13b57a267f0314f74b2ad5e52d3b13244b154610b3531490a3577090a325d4e5d8ab29c55c4c3288250a9455976af2428493729e72f53f83dabc84aac528af296262bd72bb4685295e265eb3908329e96559770962c3c5092b44d461473b2ed5e2125794757d4b3b21257a26ab3f83da94ab2ec2ed5ec92768495f899ff21469392bc51bfc2da6e95c258af7)
(br 132
(k 7 10 0x2ec97126af1ee3992e57976a717289a8c15f0fa589328e76195767f14a4d4935188b9ee7b0cabb57a345c8f55193b5d828cf73b7b9073dc4867655e46524b999d9c53a2651d0791dec44eae99c5d5e9b)
(br 123
(k 7 10 0x90a267f9a4909fe23f3908d9da2721579f418a47d2b53cee72a50b242e921fc9b26f0b136c59cc744699226d0a234469f49b499135043e94353863418abc554b89b255f3111f4ad174d8af4ee1626c57a3662b9)
(k 6 11 0x146ff2267d0891f527312943fe9247c53bfe72132a096662099a6ca332cc592af0b52eca34993111a4dd055eb90a72945d84bced0653abc46bfc57ae43f98af59c85394a29cbb578937ad0e430f))))
(br 90
(k 6 10 0xb905395ea113ba887b57ae6330f3dc28d0a293192965dda4a32344ba1e2a897468c6b949853ae424cf729cc64fcfe4684689731a4ca75cced5f09)
(br 93
(k 7 10 0x1eeb1079464f75882648d579b5932101b51aaf409493251915e899dd6221646cc425cdab111a5a5678c9194d84dd043b87757c64f2815cc54294465467d235721e4850973c897429fd6225c5f0a35c9dc4d94658a145890743ca35c8a32c50a2e4a53bcec5c83b8c8a72e6862b499294fe12ec94690725c854dabd0309)
(k 7 13 0x50b0cb98ab243f98a0fe46ced2b26d030904c4dab90fe46931408b4cc616c98a811a6da1898c549785b2642264264c9469ec4688d5c8a34c8971ed633b07f4c962ab12e20c36ae6323f84ccd429d327f13564a34f620e3b17229d921fe83ae4a78c98c8094e26a7b899fc24ca7232a19ed928d9d8454da42a64b105d9985729d333dcdab94da0612af))))
(br 93
(k 7 11 0x404335137894b46513849ee213013150b490b984931495e218264c84928c598bc45697309898b91730915b41d13ab9315698af18c88f11e2cc2425c9b264ca2c91e62bc602af1920974e86b3ed4af121f098c892bc58b2d)
(br 81
(k 7 10 0x5cc64c1131449ea284f56497232602cd242f70b96682166d5cabe323344da1647abe0226c7b2946485ca6d2e3db3456d674cccd4da16c17ac2452525669fe49536494a12920fa50bde630b898fb0738495f351312955f0b089286ae286669b8093115b0913a509a447d3a7d0894e92d4cd429b23e96a949887f21f0b52abe32f1)
(br 87
(br 77
(k 6 9 0x3d64212e4f646c980b34235ea33446cc6022626d5c8f5404669193d4dab999c249c901a290190883a8456d1350c64c5406aef11093c626f7)
(k 7 12 0xc51ee12f19404a592ef5848b9314f56090f15a8ca026296c8098a4ed2de30b20244d013d612788b91eb094690924287bc6323c58a24a7aa02991e2a10b2226f1405427f0f584a028d2121f49aa5aa178c6478b169643c90bdc0fb4b8c84797498a974f7a94b80c244c60e13331898b543c50d2e324e54b2d33f80bc6167b))
(k 6 11 0xf56099a9b109216f5608a1212b91425ca6d9a4650b2168ca12202a1669fe7b0a58ca022329d2927950a6de2970a15a849542f17d84b906c17ac3c16cc12d4788a76099a7b142608f166a6e26f7))))))))))
(br 97
(br 123
(br 104
(br 120
(k 7 10 0x43c4494a4bc0c4e95a1ed52528a5508a9153492864a26c2a4ff3b13f4913ea19495f27462aec94a940d2c5a694a2867ea996c4c2a4a71529f8989f050aa450a5e770f94862aec1be06244ee0f69150aa64b07)
(br 100
(k 6 9 0xda9153c849d94ea91525192e2a48d8f67ea5d4f1f09d5d83d9073f5486f2743baeca953c4c10f29c979d97729548a92ee5b07)
(k 7 13 0x24e26d527ec7d07083c9486a2683ca5520b64dca5820692452e60aa6424a485a8c40e3e89822a460ea996a844ed524ed8225ca108328676c15392d17654c842a642a5129429214a542c18993f14ec18f89daa4bb18214e8d5d82aa694694e4bced1f4b43d916a154ca60f0f)))
(k 7 12 0x15f0f13a5a92954b243b85793a54c9606f111f13743d56a183847d5623e9721d6b412128ab26061b4a0aa4c11370314160c7c26f0725d5257499923290fa4cd1b4160a84608a98f883aa5430f09cc2d22c918226d4226e064a63eb586ae412d54c4c5495e2bc96aa61f078491f26b0740c41d3954a130d649254b44b52512d93a4b355492581c1de2c5))
(br 131
(br 129
(k 7 13 0x54a84284c93c552b3152d113743d8243d52b909f21e875a8b58082d50f94acc9ba1eb96092524a94ab457b15e33d05a9ae763c484a0223d5a5cad656304c90ad35bc478a025c93eb523e974d8f10468e24da3d6a26d92b912ed109f78992c55dcbc18a2851f54b465a0af54aac59b261295142424c940492bc566cd)
(br 135
(br 104
(k 6 9 0xa755e528ca14f5042c64792a53e1a4c92a54f2d14e4b90d4382853f131165593b4b5768794b044652e4ed19428aeaaa8744c8994f1949542f1)
(k 7 12 0x66b24c1424f10f1629721e2ad1428fa12b9419294b5252bd1f59aa43ed422b55e1ecfb1ea46aed4e0976491f5c942b5212cd066ced2e53b044ed0e4959af15985cb045c9771910a578bb7ac243ed42f14fcd42bd52284c92e56a10e2452aaf84894cbd830d))
(k 7 11 0x32486ae41925aabd6621cfb5cb043ecc959b343345cad5162e4872d4cd4b8f50c9538f54faa4325eb0d5d84ce322a592ad16a648958cacc24592c557c244cd27508a13166a4bc14f494964ea127e5092520d5ead12f44d3e494774d55ec5548cd21c8599a97044d8b3f4593f9d896cfe16af59899c6442e4e999194b85393f2d5dcbc25a9f5dc4da2f1)))
(br 127
(br 83
(k 6 9 0xb38caa58a25da2fd17223552649a2bb10d7d8d13f435c3c344f554c84a350847d2f8aa4287c3592c10a331552236af598879ada2f1)
(br 75
(k 7 12 0x1030fd508c981cac60c7c07125607215496a43c4da5721608958cd8fc6e02b309b2cc54b260647cb92429b21e90acd820c98da1eb366bd42cde254a3e1034daec20d532b13660c7cf22ec8fbf52ad10d15d90f152689e486a8d822a4b3345e211b78acd9afb)
(k 7 13 0x2e468946f114281ad43c4c959b347a8f18190368aec21ed18988c91378d5cee33445bc41826b22d427a8c13c5f70f035a42c1869eb0310a818b9305eabb9b878b1447d82d10b934576524a17888eb4582fb93a7c78866982a17a91f1e3136289d2849511a5092140ccd2268b64913789dd66af)))
(br 135
(br 83
(k 7 10 0xc51198abec42582f522a3d5829f0a1578fb7889e844c2626f560acc2cc8f87521542a960c84488af152f55d81c50a5088744acc44aa410b0908728d13399a93948552f560c344b9190974f63250bc5662141ed5251a842a5430d0a34bc7c5c851a250b2a42265b699c821542a990bd582d1)
(br 75
(k 7 9 0x60ced031828cc7c12150aa506464a92e490b063ef50955d81e5eac141a3ed11521fd82242b5242a93063e242a92122a642cd1394863ec17a847d568768acc868f1107195487a912a92327ac35722a44656ab919ac11424959af15991f172a308ca565a4b5eabb172474f2c12324650a4f51950bc5a2fb)
(k 7 12 0x305031524551b5a89cc35831f17644d5278b14295522a41073954ae582f514a2663fbd41ae5a7a8a59ad431312735c7d82d105ac7cf55c9e26885085d1e66ed160bec818a1206b95a99a3d43390d10ad13fcdc214a1869a27aa1d82b311950982324849e2a56290d106f5495132264a8a7c34648a7c6c7b54bd45088c9847aa355313a38509831b8f8f1182f585a1d66af)))
(k 7 11 0x1151218cc6c46da29717264919548464c98da5da2a3051becd19389092168aac7ea422a52e51a842429759b2451bee36c105294f21316264045494e59b0454c64868ad316061fa66a06772368729c42d19908cd80903335ea9759b263eaf)))))
(br 131
(br 104
(k 7 12 0x12946494c4c2e61a3242a5732f11b1394a333b04ad652f548773c86292b1d4888d3243ba448c8794a5229f89cb4609674d53a588c14b6b2234c15c89729d92f523a7a8a95c8b946896a4411da0d4449eb32d43aa55610e7a973510fa2c51e48d2d35c9d2f0312d4b9922530f326263044a61ea95cbdc152772cc5f968fe25e3f8469dd232d538a918a3ea4c314b6315232d4f88ca3cb3054d264a8ca4dfef1)
(br 129
(br 92
(k 7 12 0x12924a19a9f9497c45d29246128f24ea195e2f9151277bc244a86d7baa51f4113e42438b34a9478f519c772cc59a7c2a30166833ccc7b99a5b84a3d1a3044aa6650458a5f51488b3a2c252f2316127e4607bd851f238493549c47c8e0223c9f0f24f92e43cbc4b93e50d2747bde82b513e234389e62a5a88711a3cabd5213e7921a876088d66c3c0b397c252e24424683153355ec9)
(k 7 11 0xa2a5b0958a5c57b241529512a972d61242466a34b5809090cd91c045799b2578897c049512af510e66abd92b304d90eb5808f709548962972ac7bad6120992a55f251ee43d4557ca497857d26470978ab457a02244953dcab848489eeaf64848a1e1e68aaf15e5493e4892d123294a9457bc25e2c5))
(br 134
(br 132
(k 7 12 0x9fb2491087598912c55a10e79234975c848b243dea28d53c3c3fd245a98a8511a5a8b5a48970fec92d41c4649626543c3d661c4c12458a12e8111e4f92f332443dd02b514d575514792f0f5ca4c4d8792551a21c97172792c63212a99922b955848a9c9987748ae59218248b14b31669509146a9c4a51a282a898632b987abc0ff4b4c42452b296489514b3fac64612a58d061ef5)
(k 7 13 0xb90a8ae6767a85cca458c655ea90c52e652c101164792646ceea30f2d57209dd44ef0f60992f70c10c157b244b992b15995a0f248b24588f31908d948479e6330f141648872c5f61351ef519dca61e13b879e63293026b41409626d28291648b698329878790dab18cabd7315))
(br 139
(br 120
(k 7 11 0x14b092d2d3f8994b66acc84ab444ccd464292cd2da55660a92465e2452b0909f4a94eff08d4f898a9cd31362cb425696405252464c525464b713050e468d80b34135466ae812d88cd2ca93fa556625c4c549a292b230a2d265e92d2d5a25a4ac8cab26a9289596d2d8aaf)
(k 7 11 0x4c4ad2e45995a5c91a0b91fe967755a325a83f96b1915212a7f6498232522c5969334b45b2266692a33567230b34b51a163234da329709562aac5989162972c95784acc5012442355e2c53696a5c1528f898afa5aac3f88f29d5223c7f4ab25eb09))
(br 89
(br 120
(br 164
(k 7 9 0x2a4952944ab348481f51a9f8981fccab12a5fe9309f899361533f438b12a54a2529f4959a7724a898973f8b12a4cd478a929c12a8d36a1c5892a971f69e9133351a7f7f9a44b91915325a58248fe2da3446aa6266687f1236696c3faa52aaf)
(k 6 10 0xaf034a3e7657c4c11a2d8ff31898c92a58b2d12a66ca464913254cd4698a21c8992aaf54c940d2ff26d2a11546676ff21f0943892d2d0f11940952955792525a57a559b35))
(k 7 13 0x5cbecb50874d57225d631911325aff2be32292579b4b55cb247a825f519d95eb902bc9f21d1b355cb065225b132bc8aae6330f0fe52e6a08f27caf89d147f152608d64a99b359192d0f5548715c983358789ac8ca4c649aa330f4b8669fc8c9eb0f12a3f85790ec53d61f3f6490117280cd456a025cd256b09))
(br 84
(k 7 11 0x10f47c2494a5a3fcaf92bc46481c65aab25a244eec98492d0779d87757c95e2c51f62d5ee08d47cec4bd1a3cabe1e08d1e55e7ac3cb584ae411e57c65722b4609224655ec53d49d88d5793b102af8cae61e7b82be32a4a34b509129d9287bd4245922bd56c508f3d85d07787a555627687d0ca49028f4696ab98484ecee465fe494a709a7710e9557b15e335)
(k 6 10 0x202789820c187c25eaa70969ea9184884c3c8491a4caad8242442522af78b143d5567d96a8c8af4661e0f29321e8cabe2a16c9143ca4a324b8815aa1e9322691a321e61eaf0cd9191387bd612b9)))))))
(br 123
(br 104
(k 7 11 0x3fc9743c40c9b29dfef10a79d9fe64c34293217f9494f92d1532125a0ee911a47d90a528d8789f854c861e7718a7e97c254912364243ceea764846887245522a64a9493f27e627727e26d3e93092a9cde42cc52f8c54fcb5e313)
(k 6 11 0x879dc6492942442662c957c5c0da5aa34455930b0ab43e2aa94794e183370c1468a89b4a5305530f0a78a898c5616c93b9414dc3484a1e42592304878af55c2498b241372d8bbc626c5))
(br 127
(br 125
(k 7 12 0x21f0d325010b354843a2658ace2b1904e52f1987b445c9195484bc6c8cc5425c8aa4a879f91546692f1599191828cc561a0b325e3a0b34bd5e32f168a4c2a4951661a62e22e9b54b15e213178c5c45d6255d1345de2b38ccb4668c91622cd53191829cb461ef5)
(br 89
(br 75
(k 7 10 0xf1246878b18aa422425aa6e130d09b8d89b84866a35e30109b236426492187bd43f5a25c8fd9e87aa64c90d2d1908c9344b9438f14a88123c933d446d572fa15631918248606304b1119439629340e120938cbc44da3309808609a4878853064247521465e27ea1c7eac5a337)
(br 100
(k 7 13 0x10b3725a7ac5c668f14862604096d1e37c4e2eaf1219d8f54663645c40e1a29268a14af8ccbd1b0a9579ea3d65b13378d115f0d10a57c648cbd61e404d1464464fd68a142a25554a1b039ba1c24aa968a5a4043061e90c347ea7a454fd4863313579eaa7)
(br 120
(k 6 9 0xa2c952d12da49a496aa416d2a438811466954c644391d27f1326b212ae55e431915737a1d2646d1345c90c8c6688ca052a5b19a46499899bd5f0109d27ca790a262328d1631966e9340d0ed1)
(k 7 11 0x484486130d3d484c044fb447a909809a3172027a9a2a70ada1ca77a98226f218489f1eaa70992a6428768c3c21c30a54a321b21848592542b687082a790bd552227153f57202ad450e8510e49bf5a319121133092e61a42602b5))))
(br 137
(k 6 11 0x1318b94ef102351e53aa51987992f52328784793f198a9fab9119879fa098a6d1996c5de2c5053b25fa1828711660a9e1e26e43a4de2d1)
(k 7 11 0x9305aa1f0d49a06b92063c53e32478a1f1954b142a52187992f51267a84bbd61e24de2152234979c8a978c952108d54c3606d12068090940e1a1fb23324f16888ba430143478b44f51554b81e52f217a825cc584c8d2186c0e6e9b1522a5e2324852be020c52a61eaf8684591a4bc650f21e85688c91926089527323305a22a4c190c3deaa7))))
(br 135
(br 83
(br 122
(k 7 10 0x86952c9135254a92470d3891712e506470d48c244dd3d44e6a1139ac245484cb1436aa6373986b0428e9dc656621aa525d2244c5790e20acd5243471166972a583210c94e454c86461214ca149d24264aa56626493a5d82d1)
(k 7 10 0x409e2b3182102b3304af5ca43132323065afb084ae51a30462c2484ae592464265670912989a76c1428848a9425928124464b055f0d23a2149d25290cb4214a996accc18988c8a986a34971fa6930572d1))
(br 89
(k 7 10 0xb121b0933481ae44262ef5172b290a968b11eac10fad12e4ef13058c6446b465a81868a35ea871724a860ae410e614ac24424b943b261a242a92e4a098266b25ea232a0ae427d72c1102c93c4909824d454c3521649e28789abc66972304af1194395f0911a0c2af8cae61a1a4992e5a22b6c13242fa4ad121246ae45c93b58c65ea97)
(k 7 13 0x1032128cabc86b148e972d1093c2572688849a290a1c90c5e7e19a58c24d148646344465734d9b9094842461ab90f24a92758b452ef50b19083dc855213584bd44098248d154fcc107791a2a9fa3d52424c103d9de8223582a986abd721b460c34609e29f6287717c1de5a0771ae82797ab05a3131e2609136897205cd05a2c17a8f11eab923a5c893ae42564f397ab452efb)))
(br 139
(br 87
(br 137
(k 7 12 0x13d80bf45c8ee17361538a19fb61598b34d921245ea294b356c24988a5ace422e5fb191093f572ab1823f4c1538fd5c8fd62890c2491bf566c9182989319183ea95231333156898c8d660f6a712ab32326112a40894a5b571374559a358af1)
(k 7 10 0x3c462aac5c98a7ac8c0dec1649e24250d404f51fa868cd80d3e464ba6c203219190d4b88aa130d10f01084d2d82f564852d0e08da1c8c974ac05e2a7066c047aa028d919213f6321ea8090986a1c4688d80b35920ada5856d2e864a8ada867766c05e2b3))
(br 83
(k 7 11 0x5c8fb60bf430626f11567892f0918222719182fb7e91378d5c8c8fd305922a4c17dc9c8485ac261a2d602305f62a44b953098c89768a1478848983091312df494da32f18984663a292c546626f17d8fd44da32d0fb5199280a422cd3114690972548a548c8c4884fc4d2160aac4aa5c3054623d221674f3fb2612f5)
(k 7 10 0x2e4d10c584c8c5c8b384c646893f34626f11a26089fc4de22c62afb212809f642632424fb4658a226fd68a14788f18c8fb0913061212240a6de3136285993648bec7ec4da32d17214ab53c536136f159c0c90880ae59a26cb38492d4b90921260c4d561727b25c5c962b38c9f6f5)))
(k 5 8 0x4849b29e1281bd428723206c94d94f01156648505568cae4c5548c92b41528d91bd64313))))))))
(br 123
(br 95
(br 104
(br 93
(br 92
(k 7 11 0x31c8c4bc5c369470b0ab8fab1498888c7274f90b5193607dc0d3717206ff08f4d881a05461f48b15e81a3d330b36c54859461472706f51c2c49481c34da9b40821a811f4c76926c1b5310db25b4c2d32085c0cda9b46b0498a2245e5a4f818e62654988898c95c5cfa18c4d8da4bc5d1a44d230ca9322e85a462630b36cb532fd)
(br 127
(k 7 12 0xf524a831827ea2a22a9c9b64a90a4c4350a435272b034c2e427e87c89b314f24c532af11a69928c121f39062d262f217ac8c8a83f5327b909218689526c9903dc850a9f62826ed3155144c8579b485234c564c8457bf422d326291a4dd5e63131825153a8680da9992a6e2a25425cf2469929d2464b88b9e536b10c118a979b89e98af591a664303)
(br 122
(br 96
(k 5 8 0x9310f3ca7c9d21622685d0c85ce64a42e6213662a1e89c8e4299)
(k 7 10 0x22ea322687a168ba54b10a385891c3e729921642d0f91891c4c264da3dc5c2653151c2c18e7248d330f96a1445e061e424cda27c8f0a33dd0cf29509da2f493cac487943316262870f44cf244d2750cda9991c848393e206978b84dc449dd0445e5a50e434911a81a1f390e20da83965260b29b46ca40c70f9a92d9391a999182f9e4992620be9991ce6169d))
(br 87
(k 7 10 0x10744c1b6069b07b89c5c1b5366284c65a60a8a6324e98bf60e06fa1a6c0de3dcc532fd31627230791f29511e9d21a486869992927838fd0de4988b4cc85071214c9ee264b483a863041656218d331536da432445a6686264f72116222d2d4cbf6630b)
(k 7 11 0xc93f49924c4c8de1fb3149a7442d234c8fd4a4993d93b49a8c3150a499218883da65fa9f04ca8e2e40c20496a65470b48cde305234f8c1455234992304cbc446b04d2243234b50b1708aa4cda10a991a642265fa18218d1a6910a2165a9951c2e62234992161fa69919bc30622264c142a7c27e864c523aba4e269b)))))
(br 81
(br 100
(br 97
(k 7 12 0x1214c6268b26291bec9ca421169d22a8598c2c819274b5311f36b26b5f8991522b3122b357d8225e242cc5158598c8aa1a2544a9314e88962a2e264345cc55f74d22616e46c4d16274f111242c55f72921e4a45b50a5cc55f6869212430326b153c44851550a624858a8589887c843b8b931c563f3b)
(k 6 8 0x116132fd314f71322a4852d13250c544e91542cc6270b07b8989c9ee1644c1232fce6630b42bd48588f9e440d6e1be166d8a889cb44e5f71f11f36a65fab9))
(br 79
(k 7 11 0x2dc8aa2e94c9c3c85f4cbd48691f8a8891f4795b84cc5517445fab922286929918113158f98c5cca5f6c31fa0f144a956e10a892658a224f52527d1fab94590d314949323c5267d9589d30449d2357cc68ba24608897ea2ab9115304f15b91b291153c4fa5ca65f713)
(br 135
(k 6 11 0x994a5433f51713b5c8f922a7886990cec78a2b2989adc4b44c912408d242cad4a25a8aced720c64cce5eb0b1f248d133ee521f3430f68a9f33513aa72e676c3)
(k 7 12 0x11f0fb93c0c222b97d9037ac8c4360648df6c320644503529253ed8624696a65eb0b04ca862640c5365b135b8a6889a632d4ca6c3c53281a96172b1237a85561a2e6573b3d56e18b231fa25a853c58a7b1034b656b78984e64a10b2d0852bbc656a50ee8a9e24ad39428690d24ca15361451757cc481881cae722632d8aae48a8c59684cc843495e95cc462cb5e313022d33239cbd61683))))
(br 97
(k 7 11 0x40c4a54281a770713e87bec13b4b89b8c589ced2945c3c454fd242c542b254243d2113b8783cd0e173922685bf52aaf0fd42e2226b3b1e30b838f5216af15e75a390b216a711142e868320642dea7d99e72454f911f7c9d441e6a0b68322e873b143298785b22c8f85296e274b07194bed3e4ec539ac49cfd2d89385898a526f1f51713127236764b498c5617073ed929d)
(br 125
(k 6 10 0x7a9313d44a53ea5498a4a532b4e5369d10b2e65616e46ae53e48d0326245529529394c5295256e2dc935ccac1ce2e214792864645cb64466645c997ea7d36c1)
(br 129
(k 7 10 0x1fe7a90b24e3e49985cad4a9d085a94b74185bbfc9391a85a94b995b04649153f830490c56873932616af0f522a90bfd3a1fe2661739286c957a2c4e85bced2345d8224a7aa748b8ff338671b572c103ac85fe264b93068624678a64b947abc4951f3d582b79c891a167fa748585cc35217f87fd35292ab3b5bb06569b)
(br 133
(k 7 9 0x2564c5927d0599c9434ad32a51434194324cf59c8509268f10a5099e569b1721654a2e4a548cf1959170f63d4ce8bce4998852864678cad36c1116418634793945cf64b4fd3c41727ad4c2e6868b3ace42e4ea3e5152770731896c1d150fa4e85f4285398cdb314cb2526af)
(k 6 9 0x1ec3d9e27522e0ff33a86569d03f5427b1fe93126508a14ee82b795894a344691267117445129483da85328523e88942499e53ec1)))))))
(br 129
(br 122
(br 96
(br 144
(k 6 9 0x4d94955d044d676505265b9234ecb74d86526ea096418e4e4d98a7955ce45595f48d174da7c27c3e98a637f9574f44d98b499192750ca19c49da6e82bb)
(k 7 12 0x16e9d88555c7426c9dda63a2064a24c558994da7e662e53347c2ae4e8586723c5cd5d362b7413256f1d12649d56133234ec1acf2ab4d96e85c94da2771d47c9ac8c4ca7c4954a5c892c8d326d0fb9393685a054739091a7cbb15649946c99a851c9c3684099547239c89d8649b557271569a8419b49f4dc8e8309))
(k 7 10 0x4daec50d76a51164d976971421432341d9ab917648cad27d0225c2ee93239086196f291c48ba468110628d3e294ab48d77415c896a462952390aed630912e28e4641c5d946504b128cf2971fe2e495a09b65a22e61a16971570712aa2aec4b8992e4da21691ae49740a8e1226a27caba0c2491a0e50ca59ac9))
(br 134
(br 96
(br 79
(k 6 8 0x2268494b8ea6c93a3a47672848b728652a525226c46aaebe4a51d49ea6b914d28e561125cd2d362157626d32ff)
(br 85
(k 6 9 0x31431676326bf212269398aa30c993929898af0594c9129b8e82cce45d907295289ba264d4839475f41cec44ade122173915f4696f2911a5bd05726d)
(k 7 10 0x4dcc905ac266a6315e424b95d8af64a342c8af2e5029b0bb3255e8e94a26651ce5721372747420ca39ca94b936c2c18c9cc2cb2474424c6236832b1121bd0946b2546277090cf3913252cc71d4d927504296433709caa2993e9395289b5c9b576ff07d49864a2546164b922484a728e95536b7)))
(k 7 10 0x368c2146af282b964c5426c1b576af09d96576a50b7a0a5d6210ba1abc2edfe61a5d93211629086d7f986558c34ecab6484fd3b4089f16e5ba0ae44ba2ac951921242ab2764866eff5dc24528252a54fa3aa122622256459764dac61213f290ffa1d044fa3a93c4572b5))
(br 125
(br 120
(k 7 10 0x146890c555b049284fb06264f440c963a1831d9d84756e971258eb062e9b16e6289507922546b713e5589f5189b5dc5c3395b3b92a94929925d8c9498992843260e9555845a24c95bb344a62624e89a263a274ad2844b9468119a1fd574e92751a264ac3)
(k 7 12 0x1510e2bb36c544f8a19369f50ad449e4a099204894dc94c58e915013e6d92a05365bc75724941424cd131d4fa6c5d8449429b4fc4c45d364ceba0f2b5a48ab15654435c953e2256e9b36ae652c11394e8a12ad9a608cd2e62a30cb994b2430d5a2d4cd1365b9e63a44c5253a5ac756223aa109b4f903252262063ac560846936bb13ec11565b891a6d76cd10250c9b4fad57311))
(br 131
(br 97
(k 6 9 0x19a5916aad27c5a8b556be44589f4dae42764a157114946696b2950925628b5204a4a12928b794a2d5af10af25e7607166a5556c9)
(br 85
(k 7 11 0x1552b47ca2a78a127d1f2a512a50a6c78a12529091b484c9d72bb06d5d836cec4a9429d8e992af0b60892da6c46ae53e25694a3ab90bb474fa5caa2295e32536b040e2997898242495bc4c94a8388f94a4fb5111d36b044ac45722231d11a16d369f32542cd)
(br 91
(k 5 9 0x10913eb90892e494b04b54f86098e3a182789b6769b19a27cad7885698b09589728b)
(k 7 13 0x11d15b09334316124263a9b0b55c8bb9384dc463a2ec38a92ad17695ae6121f2588bb788710af408da7d60c942c4f9424f15793a951825aa3a64a84143114e96a194b5235558487f2132778ab42062a143a2aee12205822b4a124e4ae86815aae67693050b3494ae5160d7092e42859a8b0fa5c98abb19a2526d608f94a4b95aa6e469f))))
(br 137
(br 96
(k 7 12 0x11d3247f8629b48498d6f2b05bc74c99d8aaade56931217f906121495fe5bcad1d3688ec5c8ebfd021122158a5098c92a424d51d4cbfc112928895098a63a5881aac5d3e9b12623d3e3fcfa2869f5c89b1028f27d8abb08f0da890ee369f64a2aa8d0dab72ab275c8c927c8e88d2e49b4fd754210a215369f0f192a12909b58aab)
(br 124
(k 7 13 0x102a314652bc42e652cd2d4142b54d89d17262a8d5619a78a24b9314a116b5545a7c09f62bc546242a10fe5bbc53a4ec8b5aab48aa6a90b245b9217fcac4da6a19a952b4b947840a7c5567693a185289f40bc58abb)
(k 7 11 0x1415cc245596e274999298af119a9489d15ab5888b74ac51a7c5aab61249c9b1b430d5a7f08ba6d3e26d6ecd12661936b513e5b89b3158630c7d4249b25ac5a6a8de28916a09f6689b5aa8427cbb5aae62217662ac4a19085bd05112d4a1aecc58492922225652a109d23e4da8d12177694c86d16e9594c94225465db15e2a5292928b18484e99aa164855a77090ada195d50ca57315)))
(k 6 8 0x3fd171f255abc9084e512a51fef978a8c3fcda4f84fa3aff2128ec5c84c8d364743e6728ec2556c1))))))
(br 124
(br 137
(br 93
(br 98
(k 5 6 0x102c114af108ba42f140c44136c14692a23ca09ec4db0498bc502af)
(k 7 12 0x2743c6620f188a774548686a51fa505116690b26de22744dbc50926acd409210a52be164dbc4cd3f662951322c24d6ab09286a51e25acc502ad10946a167e85a9830b27afd4790b27d3b0de4fc441d499918c192a5293a1927127450935a8c0a36ae2368acd0815187724d6b09132254578ee8d55838aac9949bf662b908ba06122e440a4d115a899136a506d5ca35830d))
(br 81
(br 120
(k 7 11 0x9b4c48593649c9b92a7495a8e4ac9f98a6426c27e8aa52764a42ca2a0c5a9d48f96e9f326628924e9e85253ea3c9e4a3245950264a76629513d93a621dc8914a4ed0b98a04fead13626295c2c9b3aa1e1fd5aa11251e54a1a442692794a83693f1f09fa2c451221e8b18d42c5)
(br 138
(k 6 9 0x2749940877609f4529925050221e7d60c3440ab44da16958939368124e5b986821d4319f44da168160ae43f87d8587940830ae456a1e7d4584ed539ac3ca0a925cb24c6a1)
(br 147
(k 5 7 0x2bc3da843dc4488a7c98a124f4a190ab4958893142dae53f4111f5247ea85865c850a055ec9)
(k 7 10 0x4c4a106350a62b50fa26a635097227d8ac110b2352a43cc95098b210c950a22286424ac9f98bf443c5ad55120a0c263e8962861c3d422dcfd5cd743252b5089d254ad3242ac9b4ea8642555414445bae498b245562eaf8ad9aa06122567d13ec5136b90c931a8582224a126c91a422866a98aaca48ab50cadfa73))))
(br 85
(k 7 11 0x88ab52524a4843ebc55b1f1453f4f14483ec859331038a2d8632445ab4faa1172284fd0f150b161e28592af17221e7d86937888c51927d5786743cc9508a51f4b921a9329687992af36846c3443cc93e94aa124e43d2b7eae4ee2344688d50a6c19c8fa4e7e9cd1ab94fb044c899324235fb314a87ecad1f24f410aac7d1a1fb0f1272b3eb051105ba167d2368a4ac9f7ecc572cd)
(br 97
(k 7 10 0x2b418e129506145a8464822cfaf1928f124278b26621927896c8b5689326c484fd64a1e8b50a744f95a3c498d1d0f2624a53178ab51224c9f26d7224c9b27c87a2d42b505acc5121075527d0f3252acd)
(k 7 11 0xcd2d42853a29460a62b95a93166cac668b94c55e274af9db243c53a1d4995aab47e93a5a99a2d4af4586696b112bc18c36903176085cabc9366911304f15ad550616af10b96093a19aa59e3315aa4c242789d53a1ec7919c755aa86564844cbf45b1023cc445ca4c24c651fa90a34e63ca8488926cd18224d720b67550ad53e9b)))))
(br 133
(k 7 12 0xc3a4c9c325860b94c8eab516af1498b509b5aa84254b96696a285faaf91cc420572508c319a2edfa256b95ac8e632d05dcb461a853a1774560c945a92330e8e17261ad55a18a5cd145cad577111462055e28d420c99da4e7f083579266d28d8205ca4cc35681dc8149ae5772709ba8cad6b0d)
(br 97
(k 6 9 0x1090b54d91622c5a9429b948c91429d3355707064a8e1228264942a304ab25470913587a4eb58689398aaf1e29a93693a744483887355b252acd0b90ea8b4dad60f3b)
(k 7 11 0x52b046095f091424acb918b0949d8218a5cc3c31b255e25464ae59b07046a4ea526c5aae526314c1212669c44f8c638ae40e299529a4286989c54a4d8a29c438b04b507198bf572930c52e5162e4c531abe46182a52e47f840cee1242440ad57211ab960a4e1abb))))
(br 134
(br 96
(br 79
(k 7 10 0x9b2e49313244a562848d11ab95585ca3442932c55d85b16a1e4b7111023cbd4448f293212449322f85ad2d6e852d294a42129a5a147398a853713252446262d5338e88524c9996aa19888bce426d432952826cf246a845194b89a67115c84dccc51e6651c9deafb)
(k 7 11 0x45d2b0c946a6b3b1fe4254b8ba6c5c85ca4c62c4dfe223138baec4e4bb4d8c95187ace41fcb2b932526fb22e12f3331a560b93c8af296b95ac75265193926c5a85ac76220daaf4ce734b41851a6ca524245ca198ed2af26252cda51ae57624cf508a98d2651abd930b0948c584a94b99d849cac939ec49aec52ca5da66a3264eab898c9276938879772989a949ca6293bd5f677))
(br 90
(k 7 10 0x9f4dbec4dc2c4fb0c4ed770922a0638ec461627699c75f64249b5dac44ae4e44450a7d361fe20676934457603ca6e229f09f508545033b9893b88a4df6204309432914250e773108d206a3116181274b8ec1ca18931bc37a2e0f51149408ee24c8b83c5493c4616b9)
(k 7 11 0x176b10418db0b061508fb26e62a3058c2c85abcdabb5c87d93185976b90c247d0250b0c156630a345a3626117264b9b4cc616af64c541273daad0b0794da16bb5890b09da3a98a54dac30fabb276315561b4c55d86d61822e2b4385abd93210b143c314dac9558850b7a0ae44c64e11b3b8ab2546184811314562623498a56762969da355ec961850e1e136b12e5262e5473b15618a7b9d8a38bc4d7709)))
(br 139
(br 125
(br 120
(k 7 10 0xda8b2eca490293a8c524ea4f8c12844aa8e3a13ec189899176225468127c264bb51a544fa86629b0e616cbb898c5518bb26249c9b92a8d022164fa8cbb4aa942eca14d8890bb4cc94a145888d2418d77250ea2c97664cc52acd)
(k 7 12 0x7a822d3eb5508cd08b2ecc64fad662b909b9288fa6ca35c87aa8cbb9882271f292a19482da86629b27250ae44cbd53ec11fa608a35c8a37a814ef509da275731a85161b40c75736a55573166b242b6267a99a13731177133d56226cc502da6e261e5ea9f6084fa6c608f24b8b54092abb07eaed9a18d6a8b1025b93e7aa8d7311))
(br 137
(br 93
(k 7 11 0xa1bd4f72107ba4a043495e96cc45a9fa5247a8a526e632d908a50ad4592a7b84ac4204a5848b53f45a9faa58880deaf36b348890b3bad662b92624a90218b212d2968c590cc4dac90993d8955291d4852d0579f50250c349ed2b318584ccc536262952958af108d2643dcc4fa5c98a18b4918b110e24d83ca6d1e62bd53ec1)
(br 81
(k 7 11 0x1ed02ad13f0916a7e88149c96a626184ae4848b93d6ba938b93d53ec11353196e558c528490a5a84cc50a293211033193b243049509b3a9062dd3e899294214a7f568c9276559fc3e8a51f502264c9193434ac2c3252a50adc2129d0752da24a1408a1a652a9b9888914a98a54445129f3258af1)
(br 85
(k 6 9 0x324a12623e9ea6d1fa2856e892945c9e2418f18e8abcc592af13e5086d5c8a4a629513e52a85e215736cc592cd222428cd2e5424d5ea26cb63d446a84e6c1)
(k 7 11 0x2e4a12c484a220ea8f2dde2891325893a284b95a8a16691d2569978cc45c9624e8b94459a4c5e2950b1266428485094a44c45094e9094459a22441a9450d3a57cc5e21e31d296445e28360a0450a224c45b285e2262a15a8733349296c1e4b7111024c8f2f504c5e2b762a143992923a90a23494285b3ca85829f))))
(k 7 12 0xaf42490a12648b9324a1518b14e864cc511668733152726d824245898321066ae4c1888b118ac1908b121299326635b1312e4c921eb1095589ee120f27b0f6b1909270f242a6d83435d866982c9060a62bba192d10a4b97731177434185c992613045692d879928151c2616f5)))
(br 144
(br 137
(br 69
(br 100
(k 6 9 0xa29d3ed2430c7d499612928aa355ead0af093946929d91a2aa1142127a4c8d5ec50a16192742cb73e82152a50b0d463fc5591a7d3157610ab10aaad2841ed0a36b155f31)
(k 7 11 0x2b442d5b3117617723a1bd426d76c507d4c55a15ead3c943137314cbc4a3a3a788ab1ed760bb3c9f64a1f55a1321ed2755c8dea628bb09b5a5762ed5e5112a6283da55772d2d662b10474d226d32f1988f50ad28a7614557494a4999188ed252915a4da662aa1))
(br 79
(k 6 9 0x7aaac1e52926536b507d3153264a8c628c5285560f2558854cbd442932c50f294932a14db046094a4c89b2952a2c4c9136993e8b1305ea304c90be60a658abb)
(k 7 11 0x9b2ac559b44d94461956a1262f11315592761b24619362846d29556af11d5083fa164da644c532a57888507f98e62629cc3685b8c731262c542b0d92a325a7f8a5558a54986d214f6057a666252c2c9b315e22ac7b4c43d87b289574910a368853da6562143234fb490fa2fa8646cc442b1592bb)))
(k 6 13 0x9db2425d86099a1c3c50cc6559422ad831108b2c4c1559494c54307ba1828e5f2be867b4589b4fa64c15dc2646f5))
(br 79
(br 149
(k 7 12 0xb914298b35090c91fab91730991aec2468acc448e931d608f104db0543295287ea4ca309326d4224e62b523a1e6524551d09b1ce932950891cc45bca63ec15cbec12d185fb315c8a31fabb28298b3592292ad16eb90fd91cc4c584929247313144951e26e6223c398ea388ef315c90962d25825249b10ac5789273f43c9e29b1e2b51324ce522e49b55b054313)
(k 7 11 0x3d419aab648c5285e30704a536c1186c9262628bb49c260e13987b244c956c1132588852642159aab60c25eb2311528cf5648274b583a1ec378bec24cab3f498b0c40a62a32eca088b0c6ab50816d436998b3592163493145a91a518cd3b92731162f5848b7335253144a5371f133a4899262a3ca536a10bb26cab84bd58313))
(k 7 12 0x131096c2cab24e62bb7e913091bf62685cc59ab913a54489ca59ac9066aae0e3162618b137f89989b132a551cb616f1055926bb8385896e9b0fd98aac498f12ae7ecc556cd1fabb28242cb725a99326623150b78a8e2709))))))))
(br 97
(br 104
(br 125
(br 79
(br 148
(k 7 9 0x51a1425ca541e5a9110744e5aa4bc449e5a88a3e7aa745262a47e0e08387a948fa5a4b52307ac915146a5898a37aaa48984494232c5451a8b13a48852da8d0855b996225144e61e1728d2868b5f49e3ec1)
(k 7 10 0x10a3c92243d073190f21f0743cb49893125a8fc3d2e6092d4c60efd1522143d6826360c342a542172549e3134c65a1925c953414e63e11229b273cb04a903ca8cc1328793aae6931525a8f844c56a62751512efd2a50f11))
(br 75
(br 135
(k 6 9 0x47c9c8a99bc447a943351d426ea7dec54cfe5a8fa1cb693d7e8fd8f85cbf53596cec53c4ad4d6e4ec3884d1a5071147c48a855329)
(k 7 11 0x13716e529525f149518da7eae43d486a2a7f3f552751fa1b4fd8d8bdaa491bf67e2f6a2c442968788bf65e2a41fa9ccee5f1145416f29889eb1b3fa0c253038d881ca440e52c10b981ce61a0fe83206b98a907454fd8fa444443c9734d4a63618aa39f84a6071b1825cc345bc465ebb))
(br 91
(k 7 11 0x43c43d0d454c647e0691047e07393c51298842a068912242a862ac912a4555abb14620d221fc46e7294a5a83529350874897641cb464976418969bd1f48a1f2983848ab489056a1cd248a84526522965a9da0e2aa91494364e4465e2771145672143531464bd365098e6209f492221fe762849e8fd9c1267154943531365186f48c0e52c1)
(br 67
(br 84
(k 7 11 0x4442ee5a94886b2496a52bb21a913b888a1f2d21b29418ac8835cd04969064b54291448fd12241cb420e1a2848387ca4f73f087cbe2224e7eaec91159bda830f9688fa44968b91074f21b595b67f0f94c1ca4a5a286521761467764d247899250ca6da20cad1d57225af15048fb242192950626a120d2315)
(k 6 7 0x4553f40c4d86d3f5924881d8ef1556a8c28c88a745f9884a61e9d83817d72a30f2ad29e9fa1e2fa762abb))
(k 6 10 0x48906a515a9d10611141ca582083869d41ea9da0cc986ca67e3249b20e2aa920640d7227694cfe1e4a515569294c42f8895cc5592a3)))))
(br 100
(br 131
(br 93
(k 7 9 0x839fa5e87a1c1f61e89a061f52e9d13b18e5a7a92f3b896c4c43d524e85b1dd233b9fa9c2047ea0c7d4e86b29c3192d30a0c93a523165a4362a7748abc214c643e5225a870b687ca6261232d4c4388fa43d1a42ca6469f)
(br 87
(k 7 10 0x25298bc43d4c54550a7ea842172d4569256d1b0d6418ef3ba087b0d6850f6359b652a92360fb699d88d8f6b6ca55229e4e4b44ecc73185896d249dd04a6a269da4e7d7ea7449cfa42cee22a969ac8aa5a1ee527789896a2b3b1159dc2c4e8634a4c31b4193b18c9d9dc78831cec5d8ad4d4e91)
(k 6 11 0x4c47ec7c31a2a7ea854e9d127a4844cd685d241dd8a13f1335bc4f596a1a07b1ae82918a91f1430f086a0e7e8f8a787887adc87a9cd73b13e4b9065392220ca77ac6e52a9)))
(br 137
(br 87
(k 7 11 0xb7122c5106fd12da5a6e41aa44ecf15265a1273b1443b916751617ea6a2a69a7b9083a8f5244f6a994c8c9685da449d0f65b98a859089d245e33112207b31a766a55d457889d142857ebe42054e485495b552276a31438694c7b2622865b9b47b86a0c3b875174a3a9a9d222dd354a422e874916f454c55a20434aa4949844866285085194752181d6536d3da454315)
(k 7 11 0x42c3f5278f831c55271fa5ad1b9391a4f50a9c458ee1ad3e12d42a54a10a18a9e26b5b86f0892053a57c8f9b5231503bd7cde87bc54ea307d4e83c434c84da8d2549d0629b65a3ba454e21443be44a97d3ebb0a716e831de4229ca19dc839693b26e879068714e4b66e242ff418df4d3d8a4cb43ac852927e46524a488594db4b681dcdb410db2986a462aa9))
(k 7 12 0x45442e2a9157929484506771554c348792111b578af0db210da56d4357c56769104bc6d5e7a836ce443e7e4bc8417523159daa61aa70549faaf3d9212a4489492e54654c56761ec24672909393f61e2743a8fe3ba441ddfa7b8acec3695e3e4971310db4157ea7154884d4c63fc54fd4e87e86990a5d1554c6d4e29c9f276f9053ce52254c3412351d244e9522875348a9c5bae6771540cd71f)))
(br 120
(br 131
(br 135
(k 5 7 0x2a64a55e52a10a99285bc4d1b94abc4de2a5748d2dd6d10e2a55e5bd56533b)
(br 79
(k 6 7 0x20c2d9ac4c4ea2ee53230af92a5a18aaf122a9458a9315771326a9884a51a62cc6ae28454b165b1b)
(k 7 11 0x1a64aa908da16a1608a74e894a5b5524a96ccd528318a1bc830f697548a120d6e46c7ca7f0b53a44154914541ac7b48ca552ad0a94194e25cad0eea925aa79789d2a4bebb17646cbb252ad2d8a116e832ec2de52ada2844d8a3cd644ed4193a2a96aa4236835b93185be4938a1164379ad525bca522af)))
(br 137
(br 135
(k 5 8 0x3c89eabc3da848aac29eced5321152246a950c94358549fcb79d8a9578c10f645aa443add4329)
(br 93
(k 6 9 0x27c1f5268195e9d125484f22066f2be5206fa1c942bd23294c5f2ad0af3c931349f2c524a9489dc852520657ca52d358969bc90922afa18af12243c9443cb58aa9)
(k 7 11 0x282629432518b2d0d64cd4b1373750ca4564f22472545552035a469a2be7f9dc9457cc5f2284a3142a9037984593f96e24552af94ab440d52518a32062867ea9438831068540c4fd0e41a856e12548435ca552a14f87b27c4a55a8b0fe8587b549dc938abbe66208b28d8af9928751bc3a9e642194851bc5bd2e526b1212dd16252b7a59254a5218da0d5f47)))
(k 5 9 0x54c5450c3c13ea115a5dd0e2a07cab4a53f8bb4bd3e069b21e244693e5574b636a7)))
(br 135
(br 83
(br 157
(k 7 12 0x106a1c34469071325a236530718262848c55520f6a94191a1ed2e11586a0e91274628839ed52a123e9720e8d13d4c909218692d143298388d0f6a18983da8454a728d22223672fd8fcfc1a4609f28aa0eaf4895241c446aaf54e8c520f0d2bf1f4b8419124bb047ca744b8e68a8f99e946910918a894d4d1183aa54213554c1d1a63)
(k 7 13 0x46c96be44fcd27ac848f9eb39142549f223ea90c1579eb391831127296be636304f585857a5a8f8c190a7247d394b5f31b42ebe6301ec9154c8542247217a8304f98dd05238f9d47c8bba0a1687050c1c9aabf1f8d92d23e8d11a3056e146a59ed1b54a862729))
(br 131
(br 157
(k 7 11 0x1fa46a74888f25090d11f9fd051a234a145aa414a8360835a3435a849f8914fd763d5168354adc488634a9160be254d6631fa4dd528b5082448554c8b94adcfd08b309152bab68691ee6aa8ca6a65752d88aa506af0a92e516274b95d84aabc3daa4b912a5caeca62a52d1532943486a143ea1a5654216f29a9cd50697)
(k 6 10 0x2a494adc9706350abc27450aa6524a64615e46942a93e41855e26ea154ca6268b11f285522a55e4b5f20a154a7ca2a9e8fa5c5b848a8552af94c6c3e65a9aa5213f29918873e446ca626bb))
(br 137
(br 65
(k 6 10 0xa51ea2dd42c12522dd168d887116b79daa44e9520c17aaa56ebb22a48d15548bb4544589da477b3da36a990860a2ab716e3da36a9948fd153182619ac6df2af)
(k 7 10 0x3044a485469fa62a8c319fa629153f47cb1542af046942872bcf62bc9f8d88d276a0a52a145aa462aec5482a543256082bcfa9d16e54a862a3042de767911529516438a322c5191545a843fa3676a99082be773513b8a8318f643cee6aa17c885274bb2a44393ec122a6091a10a43b056e21c439a49154a86526b))
(k 6 8 0x52d1b42c5785795154b043f9724bd53159dc344e93b3fc9d9ed529f90b12f3b60bd427e962e6771f))))
(br 80
(br 155
(k 7 10 0x22a9b122a708a9f31b4f883d65291159abe52225a8aa0c91859212458aaf0af4188da9c8d42c9b4883e4c71b26d3ec11110f64dca666454750c1a3d641d6363fc7f8af3a9ee8ef59088dc1d0d07b2e8eb1513646d2e1d5633dc8425d360eaaf3dca522a9)
(k 7 9 0x1593d55242cfd57c1c274a983d543e61640e3e2a47c8a794abe0e89a443e5298d91b83a263d47a8f58dc1c7ac4d529f09d216c1a49523f50b26df215283152ad2887c95b1f11f44df23f49162888a426924552af9d883891899eaa90a94fa6e5323))
(k 7 11 0x5497713177070bb89848aa4bb83ca45486d5d83d61739153212891f9d89d2a44fc4c5dc1e52a722a4443d60688b15314d94e236af2441e6764eaec9dcc454b160e1294dc0c7ca721faafbe5393190794c6c18a771153f4ee2a4a6634a6369f8f8fd44488b143fe0688a2b3713e455224e5fa245371f1522aa98bf5062a4539527523f294ed2223654ca53e1c44fa34c51f2fd5dc1e4697))))))
(br 125
(br 129
(br 120
(k 7 9 0x2932912554a4425cc6165365b9531d1224a56a2d6921529192a7c838b52467e3f8894f83fc9502122aaca41bc7f48c951d54ab413e54d654f8da26122bb25c4faa64a224368914bcecab0fe4dcab4faa622c5)
(br 100
(k 5 7 0x2a45496f151830d22ab915262886a2a915cce4244b55c84fb043d4be48aa54329)
(br 96
(k 6 10 0x8e97c4fc94475522ac26d6a0e30d48ca53ea12765488e8ea5f47d6e08d2dd27448b77a9373906b4891a2dd274494952c2da24a48c6794dca53eb9)
(k 7 11 0x12e4f9366d23e4da2aa312e5b92a2c25325c8941c9b4fa442853eb508fc748fa452e41c2d4bf3f47d0e23ea32d4a112e12e5383a453e54447430a7d1257d2f4dd0491a2a913faa4a892f0ff3b8e89b8a312a38a4676970fe4faad8a2dc37a5ea911d3155291152ad0a95aa7d4209f4d9e41b49f8aa8c3f89b4fa44b510e29e9fa1cbe1ac5f16a9b4f93f2929b8488b256a1e9f153faa57311))))
(br 134
(br 96
(k 7 13 0x46e727f1529ccbc44a729f0b21eaa4a766522226e76599c89127e52444f51dc889ea9f448f510687ced2954828d1349077489133b112f564a9c7a84b937113d4c60fe505131106d9cbd49321e8d54846ca4949571115620c8920672f54fae487854c7454b24ee12287d051124e87aac428cab48851c56a87ca53ea1)
(k 7 11 0x2629fc4522b90a15187745522c909b3b93e4c5920fe136a14fcc4a893f115cad41c5267a88726c9707118451a889fa1d6a1cd3b87c1d420ad94d84454ee62d048e90794848ca62aa164821c4394739978ab4fd6c8da4a2ae6e13f379484ba1e5f6906f9493f071ea0ff399da4a20f5120ead083d4522a12d2a794cfe22a9))
(br 84
(br 159
(br 136
(br 83
(k 6 11 0x44d593d45de26314892b483234a1ac892d450b7aa1c569eb291ea879074896911a7f43cfd4195b3b)
(k 7 11 0x66a4a10f257ac3c2c7070ba8929e979ea447aa7c4386d3f929a7825c3c9127c8a90e4aa0d12253154b44a53b8ad25258387f1b42ed0f577aae492a5a1129105f7a9229721e48a844b69e83438878389dd22970fd2447b438fe839d887a1c448f6832b2529dd56c507f9489c9e29113d94a4b0713d94a4a7b4550ead))
(k 6 9 0x8a9eab918a8ab2456889b165a43c8910e3bb141fe76ad21e48a864af11fa9289dae4ad0d248972a18a88fab42456d25abda9e7a92a845b6763f65a20f6d8fae61f29))
(k 6 8 0x94a84c52b4f50fd5091f628f52b47aa86530704d83a9e5195b1511d4491d27d0f50827e5b0743d8af1))
(k 4 5 0x89314949295aa845698a509eac9))))
(br 122
(br 100
(k 7 12 0x1090a7255760c6a1668a160c1c84841cc6a166983130b929d1a5692a4c485ce457682a160c34508b9a0a728499a608a1424cd30626314af42446b34c183c0c26f3f94a4625351839095458a1ad0d44c3589f9ec6b99c1d421234ee3e9fc3d0b434c113f89a3e4d647092123faa250ca54ea9)
(br 84
(br 135
(k 7 9 0x11f23f0d27e86a9c8f91f3149da16a796a1a10746a9e6b090b99d88723f3b1ed064ed0b53c4412e7b1693dc6c8dc7d060f2469ec9194ac52465653d10e9d27a8560a862611f25c42a85831b11a44d1f508a16092f3b48d4f21)
(k 7 10 0xfe8fc2441ea2b4c443f9114f972c11693f93e62c841ed0b9f80f70d83a7f339485389b40dfe971031ff133384f906af429030af8ec4ceac190a8425c818488f8ff4d94e9790cb48f9034d94e2865223e7f28c3faac55b06124a6223fc62942a1a6c27d43130bbb398a0eb1d50a9e4323))
(k 6 10 0x9189b4bc84a89422ee12b91124261e112ab4f8bb0b247e06282591e49aa06894faad36204ab09f55c0d722e50321a8889b90a7d42c1)))
(br 98
(br 131
(br 84
(k 7 12 0x13b48d0f09127d0f9fcb41230b4ed0396a1e9713e96a1eab0aa9333f6829f558fd5091f4d51187be425a4da450f4b90f4d44fe232d0717e89f998711ae1f4155c242ac3bcee3a46cab9a93b4ce1a47ca8cd5f24b49ad443890a4b92b410a71dd7640d3535a4612c913d8889f4cc97a44488be13e6d244ee1230b53cfe5a4ec3689f99be45b53e24697a9a6f48c0e4a27c4fccc4f9b4494da910979dc3e6af1)
(k 7 10 0x2e4819fac90bb648c98681725852b2d4ba444b8af48b260709192142af7ebe484864a7c2ad1213e892461217655cb592971424089ac251349522af8188da7c9dc3c4954abb14a4c44fd150f50abdf2f1))
(br 137
(br 84
(k 7 9 0x852be82f9083428459e55f210852bdf214b3d13e9b9084f94c890fe4fa6e22ab02fcb67e918bc92323908832b490a7c9aa430f7ca849f87b909217c84295f213e67a1162850f2156b244fd494f62213f770ab2ee9e2467b3f968692845095ef913f039284dd642bcf69129642f1)
(k 7 10 0x2bcb92065d8909770f48c249089f12abb2bd5643c4fa1e569faaf50be410f5bbe49f42921818a329c9f5d93109f9e95b2110a56be55ec90f227d9226c7f0ab44a7c48496a425f52abe06224630ad3fa1e8b0ab44a7cbb03a90b3d508909e48156abdf2f1))
(br 143
(k 7 11 0x14f09206b913e27e4687be42452a2ac7c92186ced033bb2440e1221e7ea85f24841ed230d29a55c0cf964abc8889b4865a0a5908a0a42837cc6e1e3e425d2287c8542090c0eb284a7c9da231d0f65051114b218da0c508f948e2290a6d562ac154f69fa133b09ea46427cc6c426763e49ec8636a7084cec4bc0cf62422567284a46a324303559dd92a9)
(k 6 9 0xa9a7c6c44521237415487c93f90aa543371f23e54f0f0bb9083bcec2bd3b9caa50914257836abc1b497afa6e779dc854ec9))))
(br 92
(br 134
(br 90
(br 77
(k 7 11 0x40d5128481b051112f3fd1625cbb3b8712453f310b1c565e8f8fe4562612650aa48fa5e66286a8c451f8d92f41d1b81d04888ee45a3e4bc9e4bcff47d2e1b48b14f1ff1333897cc4c1389dc88a37033f91f122f915138a94389b4488da40ca138b053f4b)
(k 7 13 0x14925e8788dd45090c7153fcec1771ba8c44444de87903222833f94349ca1a0d3e4451d28645418682489834bafca41769f1fe8685cc48a923273bc4c22257e831b09ec6d3f43418569467f15a9f3592f15693a8d432831b3bc7c6485d9b48b084ced92774688ed049dc3d521be1614242516711168d2a2889518790322d1b23681aee82a9438afa4f0346d3f07))
(br 100
(k 5 7 0xef1f037c4d1f51847d467748c54838a19dd4709)
(k 7 11 0xf94541d62a91106137334f89f48b044890322a7ca841fc91a8c455224448a3e3b9426f152234ee7f112489422068fca51146a7d8241ca311341d1f4686d0fe7711a245429f4db048d9330fe1fe9f1b4d8a11de2624533839331393ba8e3ea9a0aac2058230446e9e83d049712e69548c14684ed1b2ad07a0aa45b952152972ae824a4418a927cd74146b063e20e46c55c1c5d455f2a908d54b05430f)))
(br 131
(k 7 11 0x2230f21e5947c43e76888831dd5685a849492e14160c7d5604da46529f09b4fb054215227d36a11565254113f294dc7d6a2d593031562629f64896bf61e2ac48893cdd234fa844b9770f6088790f55c7cae9fa51e5a4f52d87a855226c87a84879931f1364a5414b552508fd26e6226e3e8711f3b891205fa5486d244754da7d6af9)
(br 124
(k 7 10 0xaa8d2a91fa5b9531f282859fa42cfd5d84fa3e81a45825055554aac43d2207548a7d825549f2ba8aa7b0f54a848a89ec9d315db244444a6aaa13787ed563e87877131418eefd15a28506505293baa41d54248a6d3e48d1f18329137490ada3cc48f92347e222465298d54feb5)
(k 6 10 0x41a4c2cf4191a5a8f9dc5a9421467755c4409b94a7d82245094548aaa44d95249c9391a7726d3ec15588ec7c888a1294c194a7c2934755612889fd6a4a5094559303))))
(br 120
(k 7 10 0x14e888913b964a109789d2d64f498884f937490af9396e4bc9f4d9643586f06b37a467a267090de91aaaa65213b492045793a2bcb7489642a8359bd22a992c0c49e2226cb71367727c9da0650aa45b86b28552af9489d2a41dd3f57cde49d5e919282dc9f99a74508ee57a445796e4dad662f9)
(k 7 12 0x26d6b030af48a2a2464627e8693f375a93b87aa457a46878aaad4ab8188888d86c3c0be3bceea227f5588ad55309088c2427aaf4eea2889354a542a987824693d452250cd49baaa2a49150ca5111365bcc56af913a40cf92629f5a821e6a94a843d903524d650d4552c9)))))))
(br 104
(br 125
(br 122
(k 7 12 0x172a337c5c15154a0c609c494a5ab98b8a32649689991891989826f85860a5a266630b49a3c4b53125e2e4b5071694e92251cc61687047c5e9294a7225d2211f2954847aa582b708387988c8cbe096c1d23234b8428f3114c5829f)
(br 92
(k 7 9 0x11140c858aa9b62e0a91fc5e226f107445fa8a87560a4c445038b8fd49a5c434549fb11978a31527e92d8ac449688f8ac0e2e2623cc548ac444fe632d85a1c41e464348da26fd0eb1549843d1ac12a446bf6229f)
(k 7 10 0x12324cbe41964306228a87e9834985860d262e690de2f91e16d3e990c181a1a05f98c2d177e828d5f378934793f498a86d16e9721613f29266465f0de2dd1e12a64adcbe4be1b0348c9c4fe2e4b5151fa28e7f318589b2445f09181c54499834f43d6e5243256f31147230794db053f13)))
(br 100
(br 137
(br 87
(k 7 12 0x2fa7c5244e93248cc62a0da48cc65a0778aa47431ee430b25a0fa9d126438d63ea4682274914d5f20d6912467d90bf44f89f9189f8392948cf621c439167b5381b636930d64861a7b41aa417d224853124236aa43e9218693d54e629141adc2464b4f74113e1acf72105f90cc522c5)
(k 7 12 0x1522a45190728715549de1e21aa93f49f946c52fcec989f3170fd2a4c590a62ff09893136c852a11a53c98a4296cfd2283122955187a9aca792d4867e53d3f2f9fe8354adc27e87a1c7e9318a88d2a491909a6762dc4397c8596e6f28662a465bc3e5a18aa97aa9c7e9f20fa77091bf4fa4858a5f42929499072467b26248d8a5f9692304890a5f628549232335cb5ea9f))
(br 131
(k 7 13 0x27c2f91f3b2632d25b030a93f50629c455294892930a0cc61f448a0e0612d282fd919ec873b8538fa6d10e40cbe53a44a0a92fd93915216f124e5a6169d0838592d91a4662af12711f0b8a93b2932d7eae494848adc9f42c17d3e2655f2343e5af5)
(k 7 11 0x11585a0e6e26462a862634385a442462aa953abc45521579ff030af8d8246630b4787fcc40de5f98c2d2323691aa54ef510b96885a2b2d53848d4f2124641a1490c0dfe22e85cb453a4e85c5414e4fbe52396926fd5c931085a1ab713185a3c1b61a8786d85a9d2339098a3e1625d2387cb48689cc350f9f93991aa5eb2b)))
(br 120
(br 137
(k 7 11 0x969bc15262cb4df1713f96c2cff2629d8ff4d877548839473185896c2c8b92d859bd0fa1834a2e519532d62a1c4d9225492926d2d4a83fd06911fe9b818a2a4298bfd26b709b2a4ee2dd3126c7d49a7c24662968991ee421fe91927572771b0de49d0d3624c438f66b0de41d0e3052629c7720cf743548752529889b3cab44c55a912527ca62955b89b10ea92624c5f29520e1aca9a2e833da458aaf)
(k 7 10 0x4fc8c28cd249cac95c542664251c2c41926a19434c54545d0f9184ba6c4bc8462d16064ec48adc968c518b4592c0c1dd522449f62c8c8a820df29198c2e0eaf15e4988f22eb398aa791825e9e9b81841a468f047c8616930549332321c9790c0e56ff))
(br 135
(br 137
(k 7 10 0x2a55e6f15eff0c53f47ea8d0750e7687141549f21534892aaf4b652b70833d9fe628a1a82a9146909f2c5438992a53e0834892a43abc57c84f95b9e44f972548871327b48c3bb064225b07306524edf28d)
(k 7 11 0x1234ec2a5070d07cbf4a91353193f4591c1c469fa4ad0ba782a543152a395a1e76b92468683f52147c8c919f28395bfc1b68653821e867b41885a8c85a0e5613b95a8d2e50c95a8c5ba1642c50e7685a1cb795a0d82838990f6af4ec0574cce4629532147cac4f5394ed52629214e656a70a988c1e46f5))
(br 75
(k 7 12 0x26cf50af2e527071ea5ca0e2e62a1727aa8e2f2b010eb98bd3d369585b98aaf2e60e2dd177ac0c57949145a4c5dfe26262bfdea2e462abcff0c58184dd25393052131622f59b840cf537a6c214f53f62eff9589f13ef513e4c5fab9122a284a49935a7e4e628f928f317eabe0f23)
(k 7 12 0x1b4c1afa4e24e6d5c9ea1f3174a47aa640b6a336d7e266f06990a269281b63739237217abfc41d179888bb04a90de6d22efd5c84e9520b24da749daa687111330b28b077a9034ec81a641eb453f657177fa3c2e498a6e2e2e6227f9ea55c1fd0ca30994d8eec18989112d489fab9122a2bd60e9f))))))
(br 98
(br 125
(k 7 12 0x10b0d048a5f0d9389b8ec0c2dc9f86bd483a1a7e9ea3d5239cb248ba064f84bd3c45d0e1ea919b50725d3e910974088d4fb057227e8722e1ea6345d3e3d442e7e8ba950e6f1074fd0eab54c4427e4645d039284faa65af1)
(br 137
(br 120
(k 7 11 0x29298a5443be44950ea914a4d91642448b252a20e2fb253e10f59525532d04dd262e2944786f16d0e817c820c5f9fa1c488f94fd0e6f22e45d0e55a3d5208d205f25b4fc444d8a97f9562944ecf29b25a90a456e1f42da448ba6d3f030a2d264a96a6228b2514d41d232d819495053d0b629e8393681a2c9451503317c837936f924448b24488a5379367903a9ed2252aa642af)
(br 100
(k 6 9 0x83c244252a4b4fd20f094f9f220e8720eaf54d0412a919682453f0784cc42452a4f8a92ac872dca493d2fa7d0a819311f34f08b27d2254cf55f21)
(k 7 11 0x7c9bcff1824a845d36c17ca3c2e62e136c17cabc60848ae4c18b8c14ca7c1ea8715e2564d5fef5439e47a95e6f548a0aa41e55245a1c60adc9f84887214af052cf55f217cc3c1ed3e7c888bf44c60f095c8f908f14df2af1ea0f66b0f636a3d5f2113e46c7a9ad07578f547c455211aaf1f25ca3c578f52bca0a151ea91322bd1a29c8f42a7d82ab)))
(br 131
(k 7 12 0x7acac95bc421d3b84814b0f43a22f978896a9c13b87c24f543aa486abc84a7d93432121eac93c41ccaf55933094f884c3c989e284a3c989e2849097aa7e5621f3b04da7d1a2e52e2e557112623c46b9d84a89523572770f2428794a9ad56af7cc8c16e918482e51b1108d4fc26462e54512d5cc442e68b095582dca8a7d23096484968aaf04fa465a5454591c25e303)
(br 122
(k 7 11 0x21e9190f243234f813ea595c3c1ed164fc8d2309050656972062453f2384ae414743439562428f2122bc8f90c8e06132ab4fb0447888c8c8892b90a9450c90cad0ec14184860691a3c90cad56a909f40d0a22e87a2c10a714c6469f8484d646426569f12d4d613030ee5392b4f93184c352221a87a1684cfc84c8d52c9)
(k 6 10 0x4ac60860abd1141848972c142607370c13e509578b90a71732b9cb043b82e546775285591a7760c2410f09087a0a94b995be6770f12b26f2148921282a3246122a4a192146d069157a06c9)))))
(br 92
(br 125
(br 129
(k 7 9 0x1372f14745e7e17c4da5c2d4a988a942d4a9948912d4a8aa6230797a1c2a62a15307978b52a5233052649c83982a955a3c8a86d489825a848964b10b2c19388aa226d2d4914687923417ec288ad55215257e2a6d20e919232fa4491a2a4891588ad42a2913cb05369f)
(br 136
(k 7 10 0x85d3c4a646f5136858ae93ea5129a8c1d522ac4da7d8250c94d456b0d1524b8952a44a9528f25e9e24440ad4a956853cda3f44b90e6d269bc98a4621cda34a3c98a2691a7d361453351b2509f9b497a2ca5eb17)
(k 7 11 0x21648d3f2b043aa6c21366d2d663171317e91547429afd83a2b3122a60ca53e29329548a916a2a49b60cbc608c1244b598c2e1a9300f29f60c367209f9b4978ba1a91107a894645d232a30748aa652f5)))
(br 134
(br 135
(k 6 13 0x1093d4192779da4c9daa64ed262bcf52133ba1a347c913a5a1255850d06057174f25ad4543838c147ced2624d433e5135786d425eaa9)
(br 90
(k 7 12 0x1174bc54497d2e630b27e42c42d4341946879784550989a1cab47cec20f41047aa4779da17513087c9dc5f25d22097418ee2f91f3b1313b91f0b40a4c849091fe9b12f4393f43a0c0c9392750e9626e9f42ea311)
(k 7 9 0x6d13e5791e910da23d232712960a2241d22a9047a46722462a1bcaf10336a3d830b236244a395a2640d1312681cac2be070754d0495a06a1857cc49ba56978589113e0ee9157a3424663270770b13b9b6630b8a89ca0689a0e9128c2bc81a7d2251d0e12c9)))
(br 122
(k 7 10 0xcd21e2351f0921e83a3a41e526092384a7c48846a2623687238892d14395c3c89a5627e872384c5c504cd24626d2e919490b18283aac4f90b2351f238489f48c9741d9303123106c141c969823051191a3d5625696c248bc461ea9)
(br 131
(br 129
(k 6 10 0x2a4814bd1e4ed2f0a996a828f4389bcbd5f2829ba3d3eb50afa18af498afa2a96a53434fb242d45aa7d1f2312727cfa42491c9c42484d456da3aa51eab)
(k 7 12 0x13b2ac47c2c85a5e3f61e2128d3f51e50c8f548b52ad1316b2310906b3191cb48794d2932991a4d3f2b089ad489b24a1c3e7621f4344d3e08f5a9920c93895247d0e1f3b49847cec47888cc6bf135584384f3bcc4c9048abe6216a934788fa1cb6160ab98abc579263b8712d4c9a18ab1fa48a34c90752f9363bad6629f07716b2b498992d4c94f83b8e30f55a3e46f9))
(br 124
(k 7 12 0x444ff27caf09f60952334c12d93d133317e89b36a3c578306929ea8b0b27afd4786b11b4c53e1655e8d0af9895347c9e82ab13b7e84ee8741919570ee4988f57aa6530f0184ef5f13e91d0d27a0810226c77488db555251f238883791e4fc4447a4c08daad7cde4793e7798ad4506121234512657c2662c9)
(k 7 11 0xb543c147493bc8c2d50f3bcb45596aa18608daab47c4442616157317e860a3d5248d27096aae62fd4fcac60a1223c9f2be6229c3ba7e2214a444da609117e9dc47abd5629448cef2906f23c9f3bcc4989313793e48d1f115a8fd2626d64c5c1267fc551e253152953e424a914a60c9d564559303))))))
(br 122
(br 100
(k 7 11 0x98a6495085a47314ab341b53ec11567f931858c14c56e0dab711ba988dd4e2618c5528a849827191cd53e3ed090a2becda14d7d9b52b318b81b6568d93b263539396e25c9a9b46f85ce483a270986a4484907a892316f072473913b48e0f09488869b582a9)
(k 7 12 0x1164f92aa70af41c45d5e55a2c9591895c5c46c861ead11e879214d8af23cab43d2a44d2326d3e9910f2de421dc47c8c1c5164ac3e12123909e48188f91c24fb4dac427ea723e2223c578af526ce47a9e425592324683c4423626286266268f91c849184f51b239095523622a78784a60e91846a9e7f117daa41318ba3c2a4798b89c995329f7d8ab1273ed329f2faaa8837daa54ec1))
(br 86
(br 125
(k 4 5 0x14b1d81bc4434f240de210343c755311)
(k 7 12 0x868a5c7692b554c442c61e43e1a0619d8f246a230f0774feaaa4a22b5548872ac57c8e07090aac25222a51307721a8d9da230987891a2686a4410e499dd2240cc56af92122928724d11424af549091254c50e55a171310f23e262466284a4c11f1392c4424e764ec5bca6265253d9183ba4662af7c92924a16f250b329a2abc041a1d533b2de4a2be531309da86b794843cbd23a4c2606f1))
(k 5 8 0x9526289897a6e930d1528b8fa4a8a922e8ea269596bc48b92a2461ac918244e1a0879fc4d5311))))))))
(br 97
(br 127
(br 58
(br 166
(br 129
(k 7 11 0x16ec90b7435922dde2bf11f4b8af0a94b95f1f44d9221e64c85f20cea32a4af112b778b144b97e2a5423342865a9caa59225aa160bd4579661e5522a48595245583375087ac7c90a544aadc09748add36bb121598b74de26af6484ae43250895bc4de227485abd7ed1)
(br 104
(k 7 12 0x90a271910744d5ec9226fb11548542227157db045484b9a4bb23e5da3689abe3255c44cd34912f1f2ec8f84748e26af6492344c9cc2d7efd1f699825c8ccdcf29b41c25d6e5dbec27cfe5dc4c7d93abfab8bf226859f67f1528b0f23ed335fa5c898f2bba4853d0c41cdc5da1707272bf14e3b89d22c3ba448e14ebb1227e98ac9406461ac123573590cc14fc4d5ef1)
(br 124
(br 95
(k 6 10 0x4350b25b190970b595a26a3226af50bf456856a4d3a5a887a749585398df689a8c87a1649df6975091357bc48096a25a57c3c8cc9d2acd)
(br 87
(k 6 9 0x3151f13d3366e4bacc66c1c7a895335663163e14e4ab360f1b18a2d63e4fd4e3c4cd8391943cb5242a159c2c78878ab4a1548cd3c6327e850bf4238834fbc58b13)
(br 75
(k 6 7 0xc518a509e49518a3d478b1656142c109b5098af17da8c23f1b7a8c1225f642cfb1ea2331f80c6d66cd)
(k 7 10 0x3344cd0f8999ab50f1858f195878c2d2b3792b87895c3cf1173277da8c628ad839f67aaec2b447e26b95a85d946c578889ad443e26c15084b572bb24ec1142f17da7c44de244d820c17ac3c96a022a5eb1b6692d0c187bd5763f48791f8d87ac3e56c93c4968892459a14263609491432d78bed46a7))))
(k 7 11 0xaf7897250c1cf52321764194f1378b14193137e864bf6662a457b24c1212950f56487db2632cd9facc2dc977a854c64599eb01669190cd2a6332d152404a9668a960bd61e05fa8c9750953197e85098b2d062a8e3349051cb58aa978cac9593e5996a5785694319788b73f423e9566c65921faa912b5485794ea989bc58a09564b34568bf57942f10b350b06032105dabe1e2d42a55a59abe130d))))
(br 175
(br 129
(k 7 13 0xb7649730d0959dc3ca6d2e0bb1e53697648c904a9464daa52f1f84857a8490a5df23e5e2c5051a6d2e0974dd52a1608495134dd5ea11362a52a1831f51854a6c95936a190a5df228466982b709b51a5d92f521e509e21931f192b326f13578a113659b243048989bc56e2cc18a8faa536791362a63e954bb440d645abccd6492144c66bd5f23e5e2256a1274274d645abda2bf)
(br 104
(k 7 11 0x2bc4796e48cf95392ef5119908a714eaf89c548396643d1b538525432b2371f4b89d25ca75d8bb46c85a371f1424e8da4c5f2192a75988b2ee471357bf428453c3e26234579eb0f23644d2b87a8642c10ad12ea9498a91528b25c7da0e89aee922fca72a4c111b4ae424ad7e975089bc2ca72fc288a160c4d5ef1)
(br 124
(br 87
(k 6 10 0x3341925498250a9e36f521247c50c4dfa44de2c5113458cd3f50f858950977ab34538ef138dacc359163f489bc616bf)
(k 7 10 0xcd15a43d42b518a7a8f143c30543277da8c7aaec6099a2ed8a3f47ab04950f541e163d5018db35669718a2850f44de23d513608a10a17d91b7ab047dbc5463ed0112b878c125aa98dbd59a3152d12d3061e214958dbd576a704aa8c9750842c526332b257135192ea17892711f4b52a7aa8d9abf))
(k 7 13 0x84aec808bf3d592cd0b52b456b257e09784b144ba842fd9ac94ac8428d4e7a8c5898a125c66a9e0e3c47899b197d884c1cc119a334e618b2d3d5761eac9284849e32330546a71193c58a97958cd053c6d42c103d5468da9e4629cf547c8dcac9b4bb1642a901ad8aaf84c3411d8caa450b25fa43c4595e87941486371940443d1b486327a84ac8602c966864c551b2030f202cd11a5a942285927ac8582b3))))
(br 184
(br 129
(k 7 10 0x3e457946c91930d1e24dc4752e3c51f2b47cf2d1096be5215091f33592f51a226eaf153212429bbe5423141167726cb3a0add922dc495f2c578c4c28c976484de169d68913788fd26e92b148fc9c4964e9bc2df2bf)
(br 120
(k 7 12 0x17e56889628c125d42404c590a7c2be2624a83a7ea17d92b3ec29e7f132270762aa4578ad2242be2628c972be16a15f856a4c44cb49ea324b61628c974d92528a489472d54a85f622489a4aa928427b2149626af62be411d54a4c8aa0e6091e3056e46d2ea12bcf224c9b90a9f1165dd2429e1ea11153063a464c550e4aaf8983ca8425d429d13985abd7ed1)
(br 102
(k 6 11 0x8caa4122950de8996be444c04649f60973b92657aa4c98c864abe02b31216489524e96a25f2bf0599f6a93e65a304a99591903ece2a796be63611959aa642f5)
(br 126
(k 6 9 0x10aa157c4c54a5429289a8c85abdf264afc83a1e5099215ea17c8c91927cc4d0708ea5e571954b143e62644d9223aa9041a1626af8c9132629cc2d7ed1)
(k 7 11 0x96be423df2b9095a5e02b311980972216a17cafc5384bb15925c889abc5492ef56891325afb1217a8a93ee5aa77c87d898c64fb32626d18aaec83864ab454acc8ca0e488a924592c5578b3146b95ac2449c4792f0b7c890bd5523e47c92e648f90d6a987bd40c654a8df2fb538fb4247ac3ca9054bee5af95c887bd47d8a72de1f135991322644e2afb0a189c3da2c1)))))
(br 172
(br 129
(k 6 9 0x324b914216721649e2c50b34b8977c89760885cb42dd824dd2f21508a1166c164bd416aa17c9e2bf0c1908908c195a3c2a56e4bace1e11f2ce4297166af648fd5f8bf25c60c4de2d1)
(br 104
(k 6 10 0x1eaa71f6973e40f24ad3744d432187b0464a1e44ca98cbf423ca74e9824cd2e23b3740446d3e3f9825dc4eae1524bc844bc66920c198c4d5ef1)
(br 124
(br 75
(k 6 10 0x3f42cd8266c04879e2202cd3c4b528616bf11978b1442c50a732b8789b3150747e36f509123701668b3146a1608c521e8da85e2fb)
(k 7 10 0x20d373c42ec78a8e4efb1277d8b9969427ac3c878b95a9e215293b054221e93b04969eabb7da7c7a8f16290b1dd6611e48b24f183abc509fa24f0166857ab457a85e2bf1422bc95aed2719a335071b648cd5f8c112d66c6df62bc42bd47dcb61e17f071768dc4c96bede2a7))
(k 7 10 0x4242852e4b60ef10fb43d72c110166a547aa26464f1839091425cb046292d83bc656a90c97e90730457c06121832b87acc2570f598c9192fd054c652ef1628a116687844d5ea950b05eb210af87a130d))))
(br 142
(br 40
(k 6 9 0x5caecb5142c13c4598a13c5522730f152f168abc5c9e210b25672af68afc2a4a16088caa59a78a9c84a4230566818f53ec41e1290b15521fb491fb394647da3278aa5a297)
(k 7 12 0x115224c1479155f87f18247c3c609092a566af16a3462a60c9c8e4dcaf1e25a9428f13efb1e26695e81afcce1f668c542d4f151a24424a957acc7896ac13b86d22457acc78b054e46c5aaec809a254a12af838f11e319167091ea62aa43ec7dce4f28cb452e81))
(br 169
(br 124
(k 7 11 0xbb4dc832565dc3cfb0d13166e4de2683abc49d6a0fd93cad4649d5ebf21e106bb25b0f95896c3df6232cd8da9c6891f81887a3c3f57e2848962a8d07959078d8952fc3c632cd7da5c5d8b53366e4192b2ee1e7d86898b3726f1341d5e08f93a06b50ee23ea4cae4ea324eaf5f90f1463d5772b12d87bec4a9464659b1b5390740c43d1e14244b15463360f2b0a362c6c4a97e25b1966bed2f95)
(br 100
(k 6 10 0x335211f67a90711f8da569762aa48aa130d1162127ecad2e12f2b3ee1e2268b57acc4b8af8a84baa4af7e9492bde2d112e2dc978f845536b7898974557f03)
(br 52
(k 7 10 0x7ea1290a550d18278c0c43d9a43cfb60acc43612908b341c7da5e3278aa48c90f5788abec4bc6576485822bc792fde2d11014852a868f130606334879f6c159862c24a894319484f154890c3cfb464bf0bb43ca72bcd62849b3c8a15fbc5a37d)
(br 64
(k 7 10 0x304314f554c845d8fb609fad119b0121e2e4b35ac248097e7d88920e90aa58a5253968bc4284a32a5e220eb92fc9721eb35a86729c975dc641eaa99088ad25a233602166b5849392a5097888d9f6b51128394e5f8fb4bbc43394e4baee33a1)
(k 6 10 0xb928450c852a869093c606284b927284a42c159886c247e8cda89431909762850addeb210fb5687da5d8af15485fa1eaf2727da32bb1214e61e7db04429258187ea74a957bc5a251)))))
(br 163
(br 124
(k 7 13 0x2ed3720c899770f0649e2ad20ea1549fa3c47ea858aaf08387889c0caf30542242ad2e56a3141de26d178a7c5d8a32ee5643c9099a838da9c7aa0e8188ca3d0728e563d5072ab1f8da5c1e32795afc9685ccb4f55d850a8d824648ccb59a55c93d2450cb5e2fb)
(br 190
(br 100
(k 7 11 0x2cd2b48457c345d91b57b445992f03121549098688aa0efd15ef16889b44d2b3ed662cc7aa5e061b121549154261a22a83bf457bc5a24acaf43d662cc7aa5e0633242314f53ed522d61a15ef115ebb6890f42480a32cd598b31ea97819211f67aaa457c342bde22bd76d121eb31663d52f031987d9eaa916b0d21eb30af788af5db44598f54bc0cde45)
(br 52
(k 7 10 0x10d242a92567dacc609fa28490aa5e2d116a7892f0321a435215490f599093c606232bb3045092154bc5a233242868fb548972bd0f598c1232fd15ef1688d1304f11a2978192c868f12bc97549095987db04fd14225d52f1688b53c49781921434609e30317260acc4baa48797e7da322844baa5e2d1199214344baa484a1eb31822fdfa2bde2d11425a9e24bc0c9645)
(k 5 8 0x4850d182b30cd8c8c5849e23d642a9232485822bdfa2bde2d1212689e303)))
(br 100
(k 7 11 0xc52cc7e8852bde2d12130d16689a372107aa2cbb4794e4650946c849fb074bcac598d13d52f0310744d8a43cfb59859b1642454fd10a57bc5a23d457c5509869072fca714677242789079694246e3e7aa5e562cd1325e063320e59a56166c5909098691515efd10a57bc5a22cd131a27aa5e062cc2bde2d148484c3478cac5992f0316615ef168a42868f1959131ea9781945026f)
(k 7 12 0x84a42954345c982b30fb969ea509e23ecf54b87ac84f157aa4579ea3ed82465fa214a12bde2d10a990a1226e89c3da244de30327c9f909868f59090f1faf14662623278b45218d8285e2d1435f63f44bc244290725d42f19583d44bb155321424d13c60681))))
(br 100
(k 7 11 0x334f1305211ea41c95a5d8aa92130d15e12ea92bdfa12eaf78b4418266add1642d334b86099ab719aa7256978788b42d5eb30ee5997e0ee5f9b468c54c115260acd6e09b2ce4a8fb44f54bc0c3352a20efb12e41e7ec53d5524261a0c13356e8b10785a669725a7ac3c4352185abd664548c91f9cbf4a490757bc5a22ccbf0d18a982334c159adc2432547da27aa5e077d)
(br 64
(br 202
(k 7 12 0x5b23c6091f03206af0d17d9035fc9c315199b95e344b92851e4c4c17d8d140d7e672363c5462fcf18191b579dc16a9f2bd77070a17e976608a915ed178a9c90a367d8f12a5091fa7ac66561e29cb4454bd60697)
(k 7 12 0x5b23c6091f0318259abc27df640d7f270c54666e578d12e4a1478c17d8f1334af40d7e670b53c6062fcc1202f1518c1579dc27d7657c1c5d982345e2a727e3c478c65099588cb1460bd64281879465a297))
(br 52
(k 7 11 0x404b9304f14850d18278c0c509722430f3ed82b310d84887bd64241cb316650a5e3278aa4878bf2430f578a4c657643d822bc4ba848caa5e2d11fa90a1a3c4c1818b90f5879f6c159862c244aea250c6443deb213c55221eaf0858caec4861e7db04578975087920e6b54bc5a37d)
(k 7 10 0x182509722e50918a50c852a868c13c6062e49ca12c159886c244aea250c6425d8a4645994f0f7ac842bd5a2069762bc55240c5fa1eaf232a495e81aec48539879f6c11522a50a496064e4a957bc5a251)))))))))))
(br 166
(br 49
(br 129
(k 7 10 0x25aa925ac150be450851b0536c9090c3df21134ad6e47d2f21648b778b141e5822432544de2254bb04aaed3689adcaf64b442d45a89d2d55a8115e4e96aa17c9372dde2274af6882756ecd2bc868978fa8d92bf)
(br 87
(br 137
(k 6 10 0x2d4c913e23321808f948592cd18a8c9a25f848542bf10754b14d164bf41174b9b862d2c8ccdd3e18a26e792455af9aa87c8854fb14d16492180bc43c4f94666e2b4c55b94b19a4a9f254c6d4f0f)
(k 7 10 0xd11ea2561a68cdc68c7cb314264c1c4359268afc628ad43c78c05660a180afc59a031f90a1a2325ac7c4acdc49de30710f5092708f87cdd02bf7c829d07978bf9ba4ef168c2cb387cc04d119af5538c5404d18f83f6329514e4650150b360f1b))
(br 93
(k 5 7 0x1194843152e649f6d10957c97232483aa58b2d1921a2c17d860a9e1ef5)
(br 102
(k 7 10 0x3263e43c25e332150850a1f01146c90918fa5af97da9c32450c04fb8d83ece6a10857dade1e23695bc48db248f943010a187a02fb4bacc49d0f4484b6567ca25e280880be49592723f1990a55924d4525e2809278ccac8092725c35a2e332150afc202894b901508c9304a153859a5c6498254adc60935508a154a9e1ef5)
(br 120
(k 7 11 0x17e9722693a8c256892af195f8a9226a362860add071923ed3f2712244d1b6491b4fd5da28516613328d129d5f8bf112a3146a962cb415c278f2b729e3615c6b1f63edf28f1f6b70d6a7878d145880cac68a02839f6794b90f0ceb51f25aa2c9589f406661f2fb87a5d7e12b2af135f8ad21653cad0f7dbe546a1)
(k 7 10 0x7cb245c9f2244f964b145c887be542bf1195c92114e4ad2f196284bcac4863689b25a2a90abc4d72285f643cb910f50be57eb521a21ea1809a2096a4ea17ca8c285f268c6c434f950c3df613910af94fbec5b94ec906b7c966152a353c3deac1))))))
(br 40
(br 129
(k 7 11 0xc10c15bb247c825c3babe3e89c85922bcb778b14285f21514acb53964bd426d762a54248490a5c56c949b96f137884aaa4b30955489b5dadc2747ea2e26af64b4416aa123e95a05f22b489788af68850bf451b149b1464b93645add92bf)
(br 104
(k 6 10 0xa9226af0bb8a8a190b042ed2e11b41abc4a95ebb8c8a923e83842a849d89abd923257efd1824592e2672b0a52de6683152c90a964d5d0a08b91cbd4b20e7911b59c844eafc528a93f47f4ec4d5ef1)
(br 124
(br 64
(k 6 9 0xbb1427da8c3c8fb4a9463d59a9714628de23ed76a71e228cf566afc7aa0e404f523e93a6ebf19b0785866acc7ac7c66c1e3641cb329c66919879e2315fb650bf3c61620e3628516472d626af)
(br 52
(k 7 12 0xfd15a791832114e3f88f29e1e304789727aadd1623c98a56a75d850b155f130c13f4b55c8f16289b1e2777da8c2568992d7dc3d762ecc57ea541398dc7e0230454c6dea0c945a543d61ea72bc8c9ea226029759b3489a3e5a9e214695668fd42d5ebf)
(k 7 11 0xc5404f541c90acc406422ed2a51853bd59b1b0c13f5428f8a9304cd7acac8da2a2d462b25fa18a852bde214ea1232af152f587c4c0eea3609130ad314eea3788225eaa766bec5199a5a95ebf16a5d845a84629f677518792543163e305f6a3236cd4b85d9ac9512a3b952a311b7ab354e0ee50a8d7e2cd0714e5997e3360f0b232335ea12acd83c6c62942284952448e5ac4d5e6f)))
(br 134
(k 4 5 0x5997f1f1eabb21e898b9285462ce42c1)
(br 89
(k 7 10 0xf119278adc4259a64a5c3c57e3c56e324fe21264a02cd203214bccc4064242666464fd3c6263c48ccfc44d5a3c6032185abc609e21e30190841bf52a232849e2831195792e46543010955b8894b88ca5d4ec966c6c335ea3c519898c13348ca5df62dc66a9c8ca5a335ea97959014ac214a15bc4e430f)
(k 6 9 0xbf464bb5cbf44b9464650f8084b94719202b764b347894e3354212ac915e3241ad9b1945a857e62c84789720a166c65ea0977ec647ec8444ca3968774b91357bc58aa9))))))
(br 52
(br 104
(k 6 9 0x2332b23295a06c911364883a26c97eabc0af4abf63215e9114ea9255927daec9092b509f6c12021e4bf4b92b54976244bb32452c055ef1)
(br 84
(k 5 7 0x21281a1eb30a378b148c90933592315e307119206c9a8942236c943d82f5)
(br 89
(k 6 8 0x5fad48092b43c90c05420e222d6e9528592cd0b589841a5d7e20d016689d25c5fa2caf50992f1192406424050f3262612ef513a50c059ac1)
(k 7 12 0x112c93c54666a9c4493abf0f15fc0c122cd2d45c9422fd6a970ad406168d8cd3c5f618afd334f195a8df2314ad819dc508c12d572274668f9788c921ef97ea857e8b122314a1579013ecb912e539035bb25763e438a325bc041c54e4045fc856ec9232256bf90a859a95))))
(br 82
(k 6 11 0x19a90a1a3c606284b9598c55482bd7ef168880b352121260c3415f1950972b31e303030c65e2d11664baa4437110166a4243cc11725fc261a81866bc44655ea12e5662e4879e2c554854bc5a341)
(br 61
(br 100
(k 7 11 0x41cb31532b0fd5f98b2118284c342bdfa246af78b441a29b4bc0c838cd25549598952a65631642305098683ca265fbf41532357bc5a281e3c3ee4e879762668dc1d5e2bd7e137334ad2e4ac5192b1b539272ec8394b44e6eaf15ebf1368190747e361fb1f95a5c7d8a395a9f1ef9)
(br 34
(k 6 9 0x2fc66a5484c343c5425c887c4d82b31e3030f1839eaa920644d211431978b44668cd5a8ad5d866a27371e307578a10bb89bc466bed4e18a509e4950ee2ed4ea33352e2bc5a99afb1e266cad7ef9)
(k 7 10 0x2fc849830d40c8488ca859a95029d9b19509825cacc81913484bf78850c64b91e4bf7eb444192b26c4a99a834b8cd53aa43356a5d866a2737227075789528ccd2ed2e2547da8c7e8bb4ade3131e27db354e28ccd142b52bd7ef9)))
(br 55
(br 100
(br 22
(k 7 12 0x83a267da36b3227210af87a130d0af789135db44609772b09d5f89b1e4a34bc0c909093061a314f55484bcccfb12f2b14f1b59857bc489bf5a213abf1469781dc44cd165197612aa35f93741d5e47c4d9673320f1b1664863e5dcad2e24efb1472b12a66c6d4ef9)
(k 7 11 0x1fb333ee92b308b2ce27211825dc347e9e2d10a7609772b090b152e2bca35fc0c5197612aa35f845cdd2757833567332ed2e3ed2b1eb1b53899a2ca32ec51afc41e668dabc5991f81a3647cbb95a5c95851c7cf58da9eee2668b28cbb09551afc9ba4eaf23e2ce6641d1f8d87ec7cbb95a5c49df63d636122fd95a9ebef9))
(br 124
(br 34
(k 6 9 0x5a99a8b24ea32ec2cc85c4e6e122f183abc338d1488fb5da5c968cd8c8cd7d866947494b5e2a72065183cc2d5ebf)
(k 7 10 0xcd16a66a2c2d4eea32ec12ab344e6e44ccd83abc3c92a3151f3ed46668fb5da5c33632122cd7d850d25e2a719a5a8a151893c2d5e2b606bf16a1f67751976167372363c61707578cd2d450a8c28616af5f84ad66335f70f17268a447daed2e1f695cfc788cd7d8a395c9c89a56bb0fb518f566c6d4e2d))
(br 16
(k 7 11 0x21260c350314260972b323244972d121a838bb68aa486a062e52a0cd8ca84c12e56615e6b254bf6890d3450754d4c5f92a4261a3c60619a165e2a108980b04b95992121e5da57193c552232fd40c54bc5a35917e4a90907751b061a3c6061e22d4cd8ca8466b04b9599192fc8cbc5a2464d10cd8cbd466c1d5371)
(k 6 10 0xb9849830d40c335e219b19509825cacc2bde24858213a592e44b9e576d110940d0f4acbb86a0e2ed2b68aa44a909868f181878a84c12e5663d478c1d5240c46d13ab92149e9281bc5a359))))
(br 124
(k 7 12 0xaf43c66bec2a58a15f131e5a2f10a378982a116644d5a5cad4314a13c8fb518448e2b366a5c9394657a062030b24e96bec66cae1ebf1420b92a506fd336320b94bcac8f0a15bc4c4bace1e19ab32e56a226ad15228d12c50af3c8bb89b45e20a13cb042d4bb898ad31546f1335f620d0111250c3c78ab57e45)
(br 16
(k 7 12 0x17e8b1425ca5478c0c0978cb34f1508b52848960972b3182465e2d1166418f1538d1242c54baa45ca42424c186a06284c12e5663049cbc4bf689071e2a71a29754d042e52a2d61a3c60619a78a8428602c12e5664845da57193c552464bf23254bc5a359)
(br 34
(k 6 9 0x17e8b142951e303066bc542164cd60972b3242788a707941a5e32a90c17da325f8851e4895149178b444a909868f181878a84878a180b04b9598f51e307548fd40c8da264ae422ec978cbc5a359)
(k 7 13 0x1030a12e57e8b1429504b95ebf335e222c975090160972b324248466a863278aa47da325f844c4c7913abf78b445c8a131642173093061a81866a84c12e56612ebb14225caf3cb049c8f244bc5a2206879770d41c4b9e2d154d0559))))))))))
(br 49
(br 184
(br 129
(k 6 12 0xb544c7c80ef37909f31f44d922dde2c5015f379093796be54247d1333592f512b47cf21426492578ade26d12269b9364952e2e5092128923e97ad886b249bb462a49468cac5ac7df2bf)
(br 87
(br 133
(k 6 11 0x7713a5092a34522a722a7cafc8dacc325fa12af966841a849178c1c314bf90a1a0f1284c98997f15305a2232848bf64a3d1b598bf1fa66b25190a99abc60e81)
(k 7 10 0x212c51670121ed114264c1c4359268afc4f99208550bd4d1879192fc1aca78ca8499a5a90b259a0a964b14116a164afc32666d17e845cdd3f25a14a7cb16434b78c4c41d5a2a4304a9285eaf9539193e4c1325010a12554f07598952326493d78c4da31b))
(br 122
(k 6 10 0x34453aa414ea36487ca8df60d6a12cc898a951a9e1ec116680885a56b3648598a79fc65522029ccad827c8c940426aa7508a725d671925af98d825d66a90a754a8642cd)
(br 80
(k 7 12 0x2fcfb1f3011f21922fdf2a389a0e15c62972a914ea38c91968bf4809011254b5f2fb518fd46c5b8a353c3e2621ea5c0642c107ca757e2249120c1e4ae9f29e3615c6b23c899f6b72fc338d65fa9e1e3450722a7ca0ebf4590b4848590f9587999afd2e1f6a90a4cad7e256bf8992b7dbe546f110f49d2b8c8b3237198392710f46e6af1087a2453a5d522370f25d67197d887a972b24e8cc8602cd)
(br 66
(k 5 8 0x97119669e2bf10754825e571912f075d9192a4a378b1464a1e6089b41d7646499c4de2d1)
(k 7 11 0xbf17e3c4c12a54f130c5549822cd9a5dc1c53972608c511b28d3e897882fde266a242459a952e5f2fb1665c87cae57e09754b143e546b9345fb1f16a608fb6687eae48fa1aa719a62cfc7891914f2766bec5a9e22cd9b0b18266d2d2e3c47c98240464afe4e9fcac5a8b9315927897f0b27e24ef9668aba4ef978bed462d4789822a489598c15ccb63677))))))
(br 129
(k 7 10 0xc916a64c4c849f2136b72563e5214da5d9278b1426d2e2858221e5da5c56a1ea17c84dadc305369764bd48fa6e182a13c51e28489bc44db256e0a1314bb4da3e791925da552ed113a2d4b74595e344b91e268973391a27ccacce2425abe4f15689bc544e95e10244c7d46f92567aa1a8fa5d92bf)
(br 87
(k 7 10 0x8fb14f523ed12cc4359268afc3c54e192879e34b35843cf13256ed145c4c8c9ea3d519525662cc8fb1493afe428689bb14484f59fa9c9bacc93afdf23f493a6ef168c2c285ea3e58a0ef13688a93e5011f230552f50ba4ab454e202a125c27464a36264a850992f566a9d671b)
(br 93
(k 5 6 0xc916ef92a44bb4441d8b2d0970fa66a9e3615260a9e1ef5)
(br 102
(k 7 9 0x90a5c8089748592142c908950c643061e43e42f55488dc7c46e3f0112b8789522636f57ca9c64a0e32425d16a190825592a32561f6956491f80c9df2bf0f52de1e25a7a880a24e6a78d84190764a030b0c97a8505931f80c6d2eb3)
(k 7 10 0xc97cb1424450b25f2b904bc1d195c8a120e41e56976291f29cb341c47e569768aa42855a598a325d723e47cc257eb505fa432b4b8c92b5462fc54b145f9524bb450a0894e992bf12b32552c5968a714f1b43c6887ca0f275fa2c16efb2fc87922a77ca8c808bf1fa51d2656345229750bc4689ea80850c044ae1ed121ef59090f11b3ecfe45adc2861ea78990d02464af950bec152a787bd546c1))))))
(br 129
(k 7 12 0x19216b395cc341931f848f928426d2ea90b30f25da6d2e5bb26422dde2c516e4b82ee429760823d8257a8426cce5da5df212b2d4e592f51822432b5d864c7c45c4d5e43c89bc44db256e2ed4b2543381a5372b5d84d9e49564c852ed124e16eb5276563e4b93c44e95ed1338f15685ba74af25c86a8d92bf)
(br 104
(k 6 9 0x2a47ace45392f210af89c54649074ad1f4b9761931f0855093a4ac4d5efd13628453c3e2628489a570f90b046092e52d163ed2b1670f152c942859c84bf0b33f86b1dca545c4d5ef1)
(br 89
(k 7 10 0x2028785091b0112ef590b0420d0f7c9135c84baa63215e4ba8592fd0ad25ca9406422027f22c5260256abe265fbc424646e1ea9909e224287a848d8b725e1ea98c8242f58da0c25deb0f7c93343c4f63321085a36974091b44be60213f8ca42a1116951194b5214fe1641c8b95895c04f58da5d92cd)
(br 124
(br 64
(k 5 7 0x2d4bb142285f6a31462ed8a335ea9714628de25da9c669e2bf1ea226fd3c58a44c51c2d7eaf)
(br 52
(k 7 12 0xbf314b912e2154e25d3633506a9242968bf7e9214b4bf66a54244e652c9b4b90b5789b18a90cacfb15b0b0bf316562fe163c5f6c9518a72b451b14fb16a9b8d9dc7e8af5fa2c3354e5f98a5c85c906b712242a9c4da5d521ea7da12bb1927d97ecd4a842d2b3ece7272bc958f17d85c8f162b24ad85a8c57913518a3359f64dd2c538a31d8957d890b04f14dc6cee3f457afd1765)
(k 7 10 0xb917678b14bf19af521e5dbec22cbb89862bf50f2ee562e478b14f58d851c6d0f2edf76520226c8b1eabb8990141c5788350c4e3612f1f1faa121ef5958cd3c4bb7dd041f4f54e9225c8af3352a26c5d8bb958a13d67ea714262abd522e457afd1612242d4b64a5c7d95a27f4318a86cad131e2fb64a8c8dabcee6f)))
(k 7 11 0x4bae5013242e65a7aaec286022fca72dd92cd08fb14bf8484bb354217ecd648af0af6483f592cd50afd17210a72860e465ea424f1628f145466c65f62e4246365d8f5878f12133f30546a70f162a5e5643c97182a10a79194a3d51f1063bcac9b4bb1642a923e14f2128d830d))))))))
(br 135
(br 96
(br 104
(k 7 10 0xafa4e8391f3d4ea4dd2719d1328d5647c88a3e6b12744a8e529f0959ad0611e6b5288f2521acb683508891e4851d435ca53e14294a349585747e068951adc22483284f53a8832a6761c4f55587d0fa44c0447cfa4ed292b87d8eae54697)
(br 83
(k 7 10 0x1eb2f256898a113f85a259ab3094a867a28ccd44844b35117a8a0a2371272a0d7c51ced2995aa41ad1312b22552a39d854ce5eb0d1272ed222855242893a3f3d3d6262e49e952a10c654bd54624f3d10a54bd59af9)
(br 89
(k 5 7 0x869526720254a1ab71728095286a5c126671fd6f130f91ea44aa56e2a480be52ecd)
(k 7 11 0x85a5c35adc19d26234895186741879224519d40be899e9ea66a0d2ea90d64b8b72027e96e5981820d1394c7c3aa4c819ad520ce19cd7298689395220d6e19cd73d24e2de53137ca7c25c51ade0628df20fe8d224948ea93112a314b3c90351a5d520fef90a92ddea809f2751113d546ab20695881a56a94365e28ea5ac303898534ac3f9949396e8951ca53eb9))))
(br 120
(br 104
(k 6 9 0x28ca917e1ad525192e17e9d28c52946979da143396e2fd3a51894d1ca38f2830f92a4f3374ba84808bf17651adc2dd425b5525197e9794a3b03)
(br 129
(k 7 11 0xa92530109d66c944f817d26a94b85999c795b859ca60225cb70ea438d6a992a841127ca8c3e64e9d1f21ae0ea94f8b324ef925e9ea4a2ce26a95bab48986727b07359075d8895187928d6e2a4a32029286d2a652794bb141f3354746296a4eca4e21125a93b298992713a59cd44b8a54eca602284a3334939299aa764abf)
(br 124
(k 7 11 0x53aa466a264a4b51298985b24ce29d5f888a7489912a953c642fe769492b2ad3b88ab428c9aa52a949853aa4a34284b9472b88b14147354a58a21c5fa5ca722653c9d2917e5192e17e9728cb5276da28d4f358c8a71e488aae5b94e6727e5f97520d373ca5c53a8e7aa1)
(br 89
(k 7 9 0x9d96ea91122255950893126891294666aa15a8671271b4ac53cfd52872569f8670cf354fd4246424e3224e52a126a8ca256a4649a96e891294b96ea14eafc648932028cced122169aa2429e5625c18ce6a79ac6542cd)
(k 7 10 0x444444438f2224795fcd52ea12229f888a1ca34484a51153cfd5a223074d421e2224c9dcbd2e53cfd8a13b2e93a9709f498d653c1c29e0e28c5d46c792752f2b1252764a519aca4d0b4b91353cfd42a9)))))
(br 102
(br 124
(k 7 10 0x4650144881224952327154a5c4b897a0897809922247154adc8093a25418c318c9c49c9398f927014488fa244ac447aa32715484acb48da568fc0522a7053967194488fc64c9205114a9390a385833a24795bcac4e52a36c9e02bf)
(br 84
(k 6 10 0x28682a720e4a9ea2568393f7aa75421432b143073d54f110e29588927e714b88907141a75422beb3454ac8739dc1c969c48acac25c8910673504e28885d0ce8908338a827350cfd4f19)
(k 7 10 0x25d0714e4bc648ca72224bf0a7106978ca869b01039a86322de02c90bf64844afe030304399c4e8893393f254388c73539a9c1c45398e6a4aa5e3229b192728ca068980819ca750d044a84499c4aa9d431940592b3)))
(br 90
(br 92
(k 7 13 0xb320640c40e96810a12571147e3633aa425e8ed448da7f191e90633acd0e07f11d0e812a5469720629443a05f2bf2524063e12329406060ea47d0e21d2f190979aa1a25e961e4877e89741d53295084bbf43292e8a96636d2cab0fe4fd153e6968fa1e229f)
(k 7 10 0x7cc342247143a271919244c044484b8ceb313910b95a4f4544be602bf13f2cd5164a22326021a4ac9599bc442735944903011135ba45f2ad10227e83cf55214a2fd2e9f10e4752eb316e23a1a6b2834baa63212eb3808438875f85f95c834b98c1ad0e20d2ea910612b5fd16020c735087af9072989addf2a1))
(br 93
(br 104
(k 7 13 0xa95bc54275ea21d272e65a2556ef912f478244282a8a86f5559e65a4a50a954f88889f96cbc5455227c4890a9512a41aa65b5943c1c25a87156795c8794e88526a1eaab3c90b2d3f48e8637aa752a97)
(k 7 11 0x40c53b243f44465a974a85190e4092d3f52a97819074553f22a2a329839e43c9564fc7943c44f5222586060530a69712b0748ca66b2d4fae44460e4fc64c1ce2454a510f075c821e23075b82b6231525a7aa230753aa410e715480f28354add5a20688a4443aa4464f5518a94acb572464216571111b4ad52f523228d727acb54ef9))
(br 84
(br 126
(k 7 11 0x9fa0e88a844fd4e29c8d94f9fa5e22c529e9592d28ec24fc5b8c54b94f2b88ae42e4b35b8c54b94e11f24e0eb91426293b56572972da5ca5e89821c95839064b9c6b2a79fc644b51f8388312b0710eb35b89d172a317238906791398fa552ed1)
(k 7 12 0x1f3270da8a9662e5f2870c5889a22e494b15f26705f284b93c8b91731f24d0e3e4ad27ac5344d64ac1c41e222752d3247911df2444889e57221ca322a7f688a30f243c1c96be54224c672a24ea5a7f59adc4487c974e21e51d508a31427962833a1c0db2d44a8c83a22795c894a5b071731d1fd1f28c3fa3e796889d22268cb434652244d19cc7d2a97))
(k 6 10 0x2fc5351525e32a114d4bae4c90c56484a5019ac7d115ca7c3144ba8602648870da40c54a50810ae3f9b62280a5d730311312243ae62a1229506d1f50e4ad3f9dae52ed1)))))))
(br 95
(br 129
(br 90
(k 6 10 0x3f41e54288ae440820e5b9e53f495090749d72f923a5095af116e4b8974e8a2ca44b96e1e5f3352464d4b77cce63e2728909f1fd4a919f27911294a727ca764f01)
(k 7 10 0x24f01202d10fa4049f3cae41b64ec92228e8c5404d15291124f1d508970f2a514a44a9a64c9d4616f13475070da1f34107fa6ca6268ec9d3af10fd8e8891132512744c75e27c87907f5ba247e96f1f0795285b1fca3275127cc9e0227447525a092780a549392780a8592cd))
(br 120
(k 7 12 0x23214994a14495433583a7c4d53ef90a5286328eb4440413a678cd5da2a312e5254641c50c566a14a9709f5295aa309f928e20c9448e325348ad49a740cf4944ad427d2e274675a8538638aa172b0ee31ab546a17c88ca3a80a942684d8ca3aa10525139699d4a4ad42a313e44d0a4991350a75a327)
(k 7 11 0xa4a6a80c9cb327e2864eb904e8cf278ca025c9921113cae53ea304eb263e0778fb267e172b714964a864ed11278c851c9e021518ca02a3649015984ad399885acc5022544652aa3648338f2a50ee4993944ad48fa929d80c9df2cd)))
(br 131
(br 129
(br 102
(k 3 4 0x64acc495e23d5f28f)
(br 151
(k 7 11 0x1fa9f4447eb24d113e1e52e4fd2d5450e253516492d2525463a9768848a5c3ca7c17291a8a1e22a9096a7e875ca22b507ec75a223cb78889f1b44faa41769b47d3eb91a224aa4c75274f9ae52c125a2a454ab4c588864c9c2b5525dd164af1)
(k 7 12 0x9b45468bf447a4572bb1662a2c95080eb293f68e17c9b5da7c2849194c7d724fd1f68aa44fc5aa7d5211f4b8914faa5f22840f27ca3d5abb18a53cb737959514913f53ea9252b57884791f5b8912d4fd4fa84b360cf464848ae4d1969fa47c688a0a531f48a5d5295)))
(br 93
(k 6 9 0x222915c9531518a27ead13ec5548c52b46295b3d7c92f68bc4629725492a49c4fa5413f27a4a5b2f68bf424e304919fa9df2cd)
(br 141
(k 6 10 0x27a4a88fae4a1949418caa44bb444f8142a7acaa4f918a50a7d0ef13042cd92325e213550aa63212d47d22a70c953c649a8aaa9cc998bd5f2cd)
(k 7 12 0x152cd0d13c85668e85aa427c9154b1454b444facd0e24a8cacd9af11e212b295c89d8788e3593368e2e53ea98c897a1c8ca55a2fd0b9304284c513eb99489f159a0a9e32a9038a1c954bb45fa3442846f15a64cbd52a718a2a4715088753a7c50850a45f24bda225ea14fa5de218223f3148be59b27))))
(br 91
(br 147
(br 129
(k 7 10 0x2a48f912c912e3f49d2d4cd52c04548974f83ba8d8a2a55af10225e2a35290d23c54c7d2ed11251fc9f3b8bb0ee7f16a4ea3c5a9e24ea7e262d4cd8fbe44fa3e405494950d978a393e261bc324ef1f5189f4bca35c91f0bb3784f2ecef2f23c8fa8da2c1)
(br 104
(k 7 11 0x1bc9f3baa4518244c950972a31190f3493baa62a236951e45b1474d21d2efd089c54fe23c874b84d89150d3c89a03671129f0c9a48c989a027751bc43590b13f0107f27e93153c81e53ebb14a1953e7f8989b2253b24ca103c91a6b4fc7c52513a69dd46c1)
(k 7 10 0x40480972fd0b9325fa28d82172fd22af19aa7c22a4fa85e2454c195aa4172252649dd42a360c341931328c0ef1f51a8427d46b960842d1350a44c92b428e3224ca189a7de22148f089404ee8c9fc3fc7d9af9)))
(br 143
(br 129
(k 7 11 0xc91394ac0445672d10a31ea97ad9662cd9224496a85f24a5394b49cbf49c913a0c55a2a91422841e66a9cbe602b50917ca02cd1425c8916889f2e448a3ad13c89b668689e52e2525260254a844e4be3693eb912948b4546c1)
(k 7 10 0x60b343249f7c89f68a8c54982305a21825caa450972952566493e60b4546fd1726496a172974f966465522450113e48ae4c9222a9688898a12e4f551be444c793f9010ee9f51b4582324a92cc4a992808b34bbe59b1b))
(br 129
(k 7 12 0x3c4a911d78a02a1152b92522ee2286b444482b4cea38ff137895746d0d649014a53922513435a34d0a39489723c862a4f15d90115af12e454b44fea51264b8369fa6743856c449ca3ad10f534636c93f8c966acc1c4894d91e1128da261be3b292262ce3a75a391d0a13e8f311166c9079258791689134ca468972809ea406262ccd11525c96668ca63a75498754a5111371347576c1)
(k 7 10 0xca95c4454c648cb442e53e5484ad728ca5c8eb05a2a3192609522329712254b05a2bb0203578ca3a89a8c11b1360aeda2f11ea80a22172952cca97e8f52cc94aa582324f19a863868a92ec3a901a684894b4d96bc49cabe2ec429fcc6474f53a91194b05a31b))))
(k 7 11 0x1521932715a64cfdf2a30a395a6a09b464c5a3abea37cc6c549f20c950aa546324c118228e32a920260901488c9244c1404fe324913050151be64e11944c04c1324202a132632b30a38caa4809926095230501112c95184e5370148be636cd1425c9924f8c95988ca84b9325462cd821432927e4688d9472b50c4428c8da5e56254a32e559222cd9fc6552fd))))))
(br 102
(br 129
(br 128
(k 7 11 0x24cab0b326c7cdb42756d545368197a1c459365183ac8c224a53063b3b4993b438a5276c13e52355c9c2041f2813fd265e5a4a4bf5514ec5254a60c9e3a274b91e45c9b49523e4fd273793b113454da064a14a59d2423692c10fd598c14d94689156518a34dbe67b17095599f223455936850ee9322d820fd4aa6c4ecfeb31824ea8c4764e8ba2d12b7)
(br 124
(k 6 10 0x10f078c7d925da1e22ebb43e5a4ad0f88a5428c9564860c3e5af5096a6d7612d8b92b88a6d0e4bc9ac9d26112a35b92b4444acb418682a8cd556b9)
(k 7 10 0x60c964e931421672597a1c55cc18f9233064eab12559a2a49582b716e41c2cd0e0fe872ae0f1d1fb0f5089309583aac408ab1769b83a1c4aadd731111d4996e2acb316e89107559175d993494a883c450f475421270feb719d131d1565bc3c8b9173c9174caec4e8525358ba8c4eadd121570727622c7f8b96eb34ab264af1)))
(br 124
(br 135
(k 7 13 0x2cc78a8c4b6821e46778a229511f24d124d459cec5852659c7d2d38a22294951468f84726a8fa7671255269916621ca38f84bcfd268978c645591f4b5115184ca0526b925693844a8cb38c92b2771949d264f52b46622093a8e162cd6f398fc041c49512ab9a0a2221693a2ea34084ccb582f5)
(br 147
(br 128
(k 5 6 0x119a5a8c525467713b2ad471f16a4ecfe544c15192fa493b216872acda93)
(k 7 11 0x14e5a8f589a2c3da8c44844a8d1f13293988c17a83bcc62f390595390b49898a9289033cc616950a6bc5131925a33ae5472b09d558ab498899dc5591353bd48a8ab898618ca4d1627a89047e168bbc662950a8d253140ae43092a45d02f551b2496881a489322f2d9887152428d2b2d8c84098c609a44c6261c4a4a062a5252d8ca4d7215651cc49886151a3444e82b923285a2e53a644cb05eabb))
(k 7 10 0xea97192a32ec5188ba8d3f95824d02a36491124d76b90fe2254e14e49a256a42c8ca4d2e22422f0b96a540c64dcb5131911144e5e1f4892969ca563e671174ab254625f1125b1707f96855927573c9114b45292624d335738c6576f1)))
(br 89
(br 100
(k 6 8 0x1468920e4591751a840b78ba8d1245cbb4cc3fcfd2af1117a491a13f8bc041fe2f4950bf4a0a02405191413c66a674a843c0519156439419a99d4228c93285830f)
(br 96
(k 5 6 0x80a74b3391139890f929173f50f80a242dd122a3172dde225e8ba25fb49)
(k 7 11 0x8cd24ff13b1f45c8ca3e8bcfc12b9ccec9cc7e167e836cec9dc7e330f0fd12b1d10b33a2e0ce7b13a3faac87a38934bc3e322932f2333f0979fc5c449338cc3e02a110f3fd0b45d2a10a8fc5e0241cff09b4d57717a491d405492621fe8e4fc934b82747f5590f471269787c65421165916e8599c5b9fe8b885a1c3dc5e7f0127a27739808b79289347c9a93f19d2b3b8cc3d12f1)))
(br 139
(br 69
(k 7 12 0x752ec50a62b9123a89422a2a114691bd662c91ea28448ca329d92f598b04192a33b8c92322aca72d6931328d0a246325474950c040b2a198972146a16483a81fd029b5dae6231511d3254211260c4c64a1411260c9e92a180880a84b988bf41934923aa1098d260264c4e4e29c2154e5a925465430114ec99f8ab4b5115d8a12044c92d24f49449d418d3b44b2546f1)
(k 7 10 0xc9404ff2743c64a221114dc95e28081fd37115caec4c4f5225822ed314457249475262bb7884ec9cf1809151b4495314053a405159fa2447e4a7ab0592a3202649562e4f14b8f12e4c9878b904ccb662f113f80831d24f598a1e08593cc5e2c951888ae4ab9317aa1ec927e888a51fca396bc57695))
(k 7 10 0x3249899228d43194449991916c2dd129d3244ee730b51c04518594592328cce5d819d43315c88ed24b910e93a8406133d35471f8091f4fc9892e9fae622fd083ae6225053d4e485cfc3c91f8c93985839d8dfb4d80c3c5d9114650b519198784992755c6425aa393c2e622ec7b2769321eab2662ed270b9f8ab0bba49924498c7fab2648ac9e4c9559ce0ef1)))))
(br 120
(br 127
(br 93
(k 6 12 0x89a7c52be440accb651c64263193e50222ea53c8f9232a522f314c8aba6651a6421c8f1c49b18eae1029898d471734a540b38ca2ea540b140c6f92ceae1a32f1f268d5d2e1a25253592cce0e93)
(br 81
(br 124
(k 7 11 0x44adc96c5c3b96e2de324b62e9544c569923256e2b4c962d5ca4862c2ca4a4a29e32639589b3149894d8c91992931495499c98cea12a276927724c319331f4f89d14e7d2955a1a593270c59a93527a9aa849acee330f)
(k 7 12 0x9918a49c4b64e63988a6c9cc54fcac55cee4b81a60264d256eb313b8789d102a12649f9a850c95492550132450a5aa79384ea04952aea5c0424f314ab25360953c912a50ea691314492ac95b8c14b58b17))
(k 7 12 0x68ccc4f9a27ca4c24da27cb048b9f2b516610a55cee8f2dc529664d5f2934e89360c3c22e7c9a34324cda4ac2268e9a56eb3346661a48c8d18a89ac65f33b878475a3431a2930d1a19266d0b7598b768ccd0f60917053d0c9393be444c937cced6a8b054d430f398398c70727c4551d4db46664d44d61ef90b73a93e99b45264551d2b44d5194796e49535abc3d6697)))
(br 82
(br 93
(k 6 9 0x24c98a5483acc4b6324b61613f43cbe26f90951433f50f1397c0c92a5a232f9207292324fe221dc871fe07254b62604dbe4e24acb66317)
(br 81
(br 139
(k 5 8 0x94a72d14943689d6890301079225fa8c98a1493c9ae4e9f1137c9024a5394652aad)
(k 7 10 0x62957474ed0b2024760644df2252692244fcb4c168adc4f90b44df242c9f2324e617016889f23ab781cbc3144a93b44ade06314256674ac64316528cc4df225297c4c859833b68c3c4b5498593e252c54954913b0181842e568199c42cf2ad2628ca924bcc69f7c89d13b0112d524c62547740d56206895b99c5265210b2f31a7da327))
(br 75
(k 5 8 0x25f0168ccc3463a47d1780c0c93880a93270799db16062b49f7c89fc648091d97c9da293)
(k 7 11 0x4f9f3271f22767144d252770159c3c3393e4750f27ce22acb743c6727d12204939495ba2603032022ac389329393893c048ba4f1d81850ceeab87b442853e43df201128733cee330f5988ba3a49cb794c0606b510f4f89f18b0f7c90123a2ac93808ab24ce72711f3fc3da2404b707149e4a8098a9f07718a6d344ceab18a8390193a4e06c1))))
(br 77
(br 147
(k 7 10 0x27628e164fcac214a14583050aa73984ecc44c602c1898275027512a40b2547170c98aa62285561930b0c944add46142b74b885cac38c7438a269f0d2429270160b4428e2e1cc93126b504a9d616a395850ad53e2742763ea364be42d60e12a688c992a74b57c82c4a18ea2e475019da1c8fadd2e4a51d12520292c74daab19280a3b2f0933263b3b45d8303)
(k 7 11 0xc125c305769f2322aec18e95789b44f910e5b844a1c3456ec18ec0c2ac875983191d0d30159add2e2627c833a2566b7518c13e425cb760c76071f0c94ae661f295a4d77070812622656640d5c8e89927498a56ae7523e9d84092a68c744e98331abb25460d260c4c55d3228d574acc5115d8649772528b291772d2024a87f2a24e53b575989dc049caa255cdb2560c760717))
(br 137
(br 62
(k 7 11 0x1f23fc9d0f0fe339f30320643df2932060ff2743df21fcfd8ba2c8bacc5094e59881b250f499331a27cc9c689f30f24f0355b0409d44c9d3e2330f21e1269d5693f277c84fc9e063049d09d7c902ad23e9f8ba8c55da21832f8192949460c4494c0e2ebb)
(k 7 10 0x131344f92cc7c9667f049942f99394742d1714f2f9fa2c277197cc3c126b77c967030ad988a395b199fa0645d6621ea125247d2798ab5f2b509d40c88a1e316ae81be65e4b52525ab313f52d4592a52f92ae96cc62ebb))
(k 6 8 0x49a5c4592e5dcac455164b977170934b976d10bb2ac49ade4a1172f45e03032060ff038b87125525878a12243f912714056a45d76b3)))))
(br 126
(br 92
(br 104
(br 96
(k 6 9 0x24ca6add1726ca6a2e9f1268186588aac5b92617693559f42ee2e4445dc5d3e51d114c5568d1498e84d2065d9b45d9965a47e6299)
(k 7 11 0x13e4450355c3c2653e2271f40d56670994fa5c3793e40d5613e64a2d27270f6454f247ca6a7d0f3e8794b4511278aa72c912764aac4b64e49c4f992959846d8fd3512b71118789fc7d3e40c8964c5c4bd162348712791aae0612e45497a5e4e4c51983a2d2611a4ac1c971232630b4c91742d0e559b65abb))
(br 129
(k 7 10 0x5ba2e794fc442dcb7011291169fcd512224dac911140526445014383ca84294f30122f114fad49384b50ea520288a5e5e5460e0da1b4ab514b450e2a839534ba2e2ebb117888932acb7127a4a7c49d5649d3e5b9b652c1)
(k 7 13 0x544b1305011016091d465015aa85111113c898c7cc28b92741c186632d44488c5d76951428792e44450a9d161e5261315264e87a8439c7c4bc4488838a5e52930a7a4a3e44e2317608c116e3064e9314d1e444a1f3f808992928960c7ca78899e62f115184bce29389a9c60e9310e878c18bc45769f)))
(br 137
(k 7 12 0x17650c5c81881c75465dc4445d16292a58191710e8ba2445e0699598b32068ba248194a995188188b8ba65770114245d03809171578bacc4be03035db24a496e127a4cf45dc462e22f1125e4be3a49c45cbe7b0181b045ba2e2dcab87a021e45264ea3a2e892653e64864c9ca6add174d8506071d43ca39035b8b727e4e40c80c9e2e9b6083bd1c558c14fc9c133494c68e97a1c4ea5a5989960c5d76d1)
(br 82
(k 6 10 0x88d253e59a8446576b124e5d94649d63264bb4a84aa8e2e2ed662722ee93170ce4e8a33cc760701127318a1949295262e3148ed248ba520ab2de57498ec0606c1)
(br 77
(br 147
(k 7 9 0x40450a022c57660a7c465421432380827d434913f0160c5c27aa4ca582304a7c8e030313218d92225013256e12b85cc48c9924cc8c48e3264933155d93122a2ae3a1271d2ee162ee2f490998ec0582d1)
(k 7 10 0x4caec265769f0894b8a325cc18fa0eb310160859c054604cd5d6701305771722e2644cc8d175d880a642ee931760b4480982839110b726692c1182d112f0197828692c122a60a72d1157598a4aa35760c062f030bb4c96216260aed3e285112ec2657757202405831f18307598bb1575da55a331))
(k 6 8 0x12b45cd125e25aa18ba6687acc22e972ce0268c0c40cb3809016491916681c044c496c5e3295588b312ab110764a744bd2625a97d253981a65a2bb)))))
(br 96
(br 129
(br 92
(k 7 10 0xab08f5dc5c5d93e558ab1771738a349791d2ec9f8385704098cdabb8ba6c50475266879c5261acbb21e3699c3c8eaf51418e9f21766d43e5271558712725916a3d6669b1471f4fc9c093a3e6736a25361f427c8a895185b13e3e8eaa312794a76974988910c9325d16b7)
(br 122
(k 6 11 0x45d1d1265596e12549c9c83a4e9b10ab764d048b9175d84995671878b71472711793aecc992be45592eab91f4d8932469f028cd699ced23a4a4aab9392743c92c7d6f39)
(br 82
(k 7 12 0x10749cac5b9394a58b0f13624d8a1dd6f0110745e5241c68a03174d95741c4fa5c9cc5d8a2724ce532f47cabc5ca3272ab5bc745589f11abb8b89b28d6f131498e80ce24cbf8327733a6c344ec967213f257c91d1470f0da86aec1c58a50a7c5596e8ea1ed19492910b690da4ece60327)
(k 7 13 0x93aac55d562ed471710f51adc324404cf1f5b8bb8b8a4a726490152539326760e35d0c69794adc5592e5bc7c1273bb48da13f295ac1c5d8c92ed465a89ec0539abc5e3a3445256d4f993291a2192a32d6922d4e31d192284b52165227cbb58cc9a485d9932989c3413b45d3b3936c944f93a2dc9f6485ba754624c9f5a88ba765556455a922ae771d36c064e9b))))
(br 135
(br 92
(k 7 10 0x47d1124e535295ba4c20547170b745846a2d4249c23516b7499277ac34117278987f25b0b2dd461d49da4e96a524ca2c8392d4ca0526f913e235764444c916f555855c9c45e7296c2c3e89dcad1744add46d1)
(br 82
(k 7 9 0x273435d9394a50151c5c948931462dcec42a4e53bd6730d127949339c9133f89921693ce44b9135ba4f2951b44899133f94344d76314f52531322227e3e3bc05463d431c2c9c9761c52ec512f3b84f4e24a6034b319294fc9d26f9)
(k 7 10 0x14242ade530d1275596e142b794b4449e5249cb78abe412629e7739868b3285a224c8aa85f240424ca6cee730d34414659927019ca5af934bfc446168b84294f39868ab56499055b1455c2d272fce5a252c974e51f226539429cc9c53810d2651c9d0b2fcb5f2f5)))
(br 92
(k 7 10 0x11122281139459770d16e2d416e533383a4e22c972ec4592739ad488a8e2e2d4a186a7c22c635182ace62d527270eaa395823e49d356b2728d3e038a364e935dbe43f9762dd0b27cbb5182247d51add0b888ff2dcb627cbb1767d24e5b9d526d1)
(br 82
(k 6 8 0x50a7c49ca34f97628c939469f24ebb92be43b8b224e775d92727294ccca34fc3426d2e1331d3f89927d46d1)
(br 77
(k 7 11 0x1270bb83a4a51c97146b7176ff0c99997707a4acc938bb49e4a102a32ee631707f2d4a39383f9472792be44e452459d5e73337f842d35511934913f299389922453964c91769304ca53334f85197d1364a86630d1337fa4e24f293e4e21fe146b72ae4e6727c4caee922ec285454fc9e26d1)
(k 6 10 0xb345cf90f93264f0d0998feab28e4e5bb44177318b893a85f2292a0b25391465517611aa164cc61a4ccbb68859a5c93939ab8d199a2c8ba1a1d5f2a30d149aecfaff))))))
(br 90
(br 129
(br 92
(k 7 10 0xf9177111351164dce6c70113b4091183a4e9323e979298384bca5019392909b889c62e9f1114067e969011e52d978405f32f3189f4d8634b47925a9fc5d7626aa1c3c7ca230709ac05114ba0e405117ccbc285f250e221f22ee7f2f80c5d1687)
(k 7 10 0x44e1a294b713e9b50c440f29f13ea544d42f91352dcb3449294d5f2224b38e8b716f1f044da63b172461634cce5f3274d847d0e3e43cda5398ba6c4e8409125513e4990e79b488722f6304d9950e7927673270f251add4b01))
(br 135
(br 92
(k 6 10 0xa8a4c232a1445471722212d2235185a054621d2d0999ad4526f910e858e296828df33ba8845cfe7b0f93fa1d421f287889010409552e43850a22a8cee0ef949a2c11940d352650851c5e229f)
(k 7 12 0x1fe8990d528b30a3ace6b130d2449174352e8a86344d66ff0674b566a550c64166a152c44265195989aa728cacdfe45d2921a59ce54b0115a808978b3a39fcb746542119498d281040a1c97a6a9949c0418c73a2a5aa17f840c643f87f59a8428cb324e939cc054af9))
(k 5 7 0x25aff29502f91131c632b11029887ca05261494c4e253d3131c5e22b9)))
(br 138
(br 92
(k 6 10 0x43517102f910ed14449320e1565853f6321c9b4749a93596d3e2f030b14f9074352641c4da53178190310e4da9f17888859371109b8b95703097938ff83a4da279)
(k 7 10 0x1c64a8ca1aa514a7f93aad15a40c8ca4ce298a642472716713042d5d6686bfe32b11fe8c8992c61ac92261e43c8e3174d9072cc31a4e8c9375724dfe17c1e6928c9c493a6c8389926eae49bfca19190fe4990e991323ca6eaf135888597c7112624ce28ba6c46531b68e21f69255c93aae839c526ff11926eae10e4fa144da4c55cfa7793c4d3ad1))
(br 129
(k 7 10 0x1931d3d47c9620e2b125459c4c93a2e9b051c9e461f2798bbd5a225c91c9c24eab4a647071a3175ccb4649f268a024054a40426d2a80b2441d2393936d18e83e50f2f0d17cc9c68a027cc5e263e4918a8ca52d8bb45ea9d)
(k 7 10 0x2cc132b3809a2ff1a2f5294294f57c87f94a7a8f53fd2b1958841e6a9f45d7244c3e52a42c873e532f5156b968cb47ca02688c93463a3e62612696c65010b38cb4496be5fe0b38cac4f90c64ca7222e5590f2d7cb45ea9d))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [106] [105, 107, 103] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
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
