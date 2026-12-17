import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H2.R1.H2.R1.H2`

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

def rootR118 : Nat := 0x400840000000000000000000000000
def rootB118 : Nat := 0x20000000000000000000000013ff200000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 118 ∨ x.val ∈ ([107, 102] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 ≤ x.val ∧ x.val < 118) ∨ x.val = 217 ∨ x.val ∈ ([105, 120] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 121
(br 104
(br 123
(br 95
(k 7 10 0xb911a4dca450973311725984cd15294dc7c8f87b9493b13e46acc4f94a509ee4b07172294b30fe7ea4c9612959a4ca505ccc5fa9f2d892a62fd0b3151a5a5aa53fca4f7130a92656f14a988a959cdcb904ca94b949b1e4b0b18a7e9520b6a524e761fc52b14fd3d91f09f52ccd364cc63cb61711)
(br 130
(k 7 9 0xa50f244892a6e998885b1fc95bf49ba4a7c859492d8833f89f20c85a4d8e2629926e47e8b494dac422c5512625e228d2630b22247e62fd4fae47fa3663931449693f54524aff31e9207b3fa9426c8d8fa46521117ea5d72b3)
(k 7 9 0x12910a9f59c4c4f89f59c1c4f8931ed8e2a567111665c91f24d529488d2cc9b2ca92aa6224448989b88ac489a22b396a5c1fd0b26c9ba360ff373d9254dc45622364dc947e87b9ba364dc457a4d424a949492983a162a637250fe54a5a8dc4454bf566a1)))
(br 141
(br 85
(br 143
(k 6 8 0x26a85a2c9cacc9f1298084ca44295332185cb45c9214c8b311a5b98b3f94c1426b334b8b911a48aa56741)
(k 7 14 0x2024c4b385a7c8284a479629eca580d3c588992a47fca58aa12ae2668a6393148c51d3d1e1ec572c48d1fafb48c548b74ad045bc144dd3250552c59f863a550509998939146993db153f111254c5fa12b113fc9292a52c06721c4a0adcfd42d72bd2462cc7b42c8fa783d92f371522a60323133054f929272fb09f62c8dfef5))
(br 125
(k 6 14 0x8894ac72e44b8f5418479de974d8273272a65a8894f7aa3c82a02315422b717969317acbc50a22564a97acfc50bbd46b111e4c4ae4caf44d9165182665a5ebbe623fcef26ca31de7fa2d4ab7)
(k 7 10 0x3d41eaa951c04598a9518b34fc44929ea3d477972bd8093f8885e92758c042c64f1196a5c18a7326c88a8d625640db37246734ca6d7a217594a4a959a8411f214487ed653e28d2124299588a311f4d88351a2427e52a55b90b10648a0215c8390a244d8a346846a456f29598b10b742e822ce3e3f6229f222a32657305)))
(br 147
(br 85
(br 75
(k 6 9 0x4742c4279ae225e888ae5273f17a41d0511b1158a3c20341415724e4792727120296a0a7758c7c234d61dd329f)
(k 7 10 0x11b113ec266ca46c1482a161e47ea658a4450b5c9134148d1378fc2cdb3108fa6616a52be2e4992b91f2629cc2cde4751e315054fc1c444939f8839f454932778f92923e41d1e4faa43d4be0faf54fa658a13e9908f83aa56224c48e820fa5f82c4482c7d72a302354615d17112f89d2444994a42e0e7120e8e93185a64de0f3113d42172d7ac1d3ec7))
(k 7 13 0x414588fb4154a9b0839ba527dadc112a10174cb319b88923e0a9f5e888a657223c2249f4789f94824cbd44a7d73055ba2c2753e4dc9d1ac0f3114793a9b589729716e4141529796a0b452756209f359070506541526fb5ca8c83a2224e467d89f24d72035cb60e88a5c4989328d7220d2b42d330520a405053d42f91f2d51bed62c7))
(br 126
(br 99
(k 6 9 0x2244fdf620a93446569912b499f68291742d11223054fae4a92cc4750b45d261313cac73711d95cfe22ab)
(br 159
(k 7 12 0x11145af445acc4dc69264894589928d6e226895989713e5192f3114613f494bc7c25e3e25e57115cc1444572fb1f623c4f9ccb94b88f044adc9f8fa222546541526b951afc1fe938e92b8885f15c938985f27c4c973058f87b5050524c5fa4254a84315f64ae0b1120b1f518a923e44432c7526b917247d133caf52eab)
(k 6 8 0xb32ac7fc7427d7e27d6627c935c89355c4c3be262e4bf2ae2ea317e16e5cbecab2fe624447dae41f7113cafd2f33)))
(br 99
(k 6 8 0xef49bfd1114a146a53d562fb04bbbc27eef41a6563051054c87d9fc5989d49c2d4a12e990775192b42e5aa554afc4c8ff27f1154852aa452a6616ab)
(k 7 10 0x5296efb1424e87da3c9d52afc42d4242cff4153e1fefb5b8889fe82952a159847d6ea50592656e54cfd568b13613a9b528ff1fe9927d521fea927c47552ab598a5a5644cf67f26d7a4149b0f5919f6a09253d65aa920aef58a5c11f2d2844ebec112ef47c15623ed6e1114154a8f2022660b2913e3ed329d5f8991ea1b4a55faa452a3e133059fadd56a3))))))
(br 100
(br 128
(br 144
(br 106
(k 6 8 0x12aa112a50aac25d231ed42af10b6383dabc3d92e9b77ac447936b513d4b9464d81650b3d0b29b5a88b2bf3f46c9e8faaf5090b3bcbf26d2ab3)
(br 146
(k 7 12 0x16e85afc3e885aacaf2c67a2c485aac55abcee42d7e2bcb109d28902bd4da5c28d2a2fd42255522855ecf236215fa1dc5092abf9facc21495284286172d2b89731ca34194b0bf26d0a50d94979cd5e7b)
(br 66
(k 7 14 0xab156c712a41a8ca2abc2c8fa2d4b14790b28cb7216b32ad2a2ac85acd4210b59a5c58a3ca12985baac3f9fa5ba8c48d1eaf32cf4938abb298e2ddfe0fab1a29dc5a849b1d62216c759885a747da8d6e1de85d142ce167e9451eddf1b216c757a243d9f65b9377e8972bcc785afc2ac55cc52333e4e22497999455789723e77a0c27abd448f66795cad90b9eabe369b)
(k 6 11 0x16265a283be469d2c457a260a2256a0f697a172d2d5654ad840faa925e3d96265a2854cbc7b1de54d952a2bcb71dea1236638af31ddeb182d340ca8117a57a256afd))))
(br 141
(br 119
(k 7 10 0x2d420d6a1ea975884bbd552c72dc4b91247d0b4187d2848942c5095cf6af1167a898a7a6d04399e7ab525a7ab1d2a225424f4468492c46b9ebd49e8d531f02894bacc5894f578b1282b32a44b9662159e3555f572d857a245ea5e6610ab3112af2f5fa24696a246aa5c2bacd6a9b)
(k 7 11 0xaf3d451adc18512fd0a31466d2cdeaa907ea25363f43f63e675988b26d9e2244db3d1e2a53d2245a9fa9b4b8b52a4b724afd9faf45189b2ac448a936a8cb37a836aacb311e97a6d7a48c479554c5166d116892cc98af55f1715e98a7e858bd112af7e94f035cfd2e59bd552c7))
(br 147
(k 7 11 0x3ec8b0ee83aac15e894595626c7da8c36a927aaac6a912af9881027f2bd36d591c5c3f95222d6e54c8f2e52e24ab95783fa0e1fd9e23d2f534d93f07b9fabc1fb533b9369755af422d6a5492313a9712eb1246b54d845cfc42cc52314b849ecd557bbc226165ccfb2ac55c267e12e5190b49ac442912af14f38aae623ec7b2ae4628c859ec4fd2e4aaae0ec7)
(k 7 10 0x1ab31055aa5465acb67f130f52ad52152ab63c8c146429b66616aaf266a5a9af53565218ebd15f553549f8b12bcab9998e534c75ebd6631708b2f4a99f89fa673d8ba3e1aaa5c5e522f42ae7f1f45e4afd))))
(br 122
(br 132
(br 99
(k 6 10 0x85aac1c62e20d5e117ad91735a8d668d0afa8271558ef42c85d0566950954089738ad43550225c55c1c4ad2fa8c54e2a906acc502468a93e89325c499464ba044789796aa4e2b1)
(br 119
(k 5 8 0x1170cf25cb12d53622c9b296a99ed5f271315b8418a13dd2d5e2bcb52c52e2d4126ae5ad55671b)
(k 7 10 0x2632747aac51adc286462acd583851c6e7e354458fe1b5462aca34b9c656a90d5918a39589c92b91ca4d59f826cbd4f26a5488d2a6b64acfe36b3137918831064aaac498f64d850975162668b55cde4e25c9b262832469527f378daf426d6a398ab2ccb54589b2ccfe204a1126263332d5375b578af2fc589425f2a68d9c4252571fd4254cd598a554717)))
(br 138
(k 7 11 0x38aacff2cc5784b8afc9458d2546ff59823671a8ce5533f1271ecb142d56272958da532b05f25525468af4a457962ab1f71b98c5c95a9211a4e616955995f262a8afd4642c489c5560c2127391272540a355e4952711a5450238cc446d256227e135020ae85a5f5138ce552c7)
(k 7 12 0x28cab31cd51de9483dabcc715e63956bd98c144a5522ac55cc57a2bca32ad8f070ab31e0e2dcaf0af8baac5b95e2bd56bd31e630b0b35496e12eb377889077cb522b38590b2d45592e4d84d488e244af424aa7ab6a348ace0a2a4284c725d66ef048cd56705948ab2dcaf15e5991f08344abd7a2c44dadc3684bd2d22b3296af778af63c2e631b)))
(br 92
(br 132
(k 7 10 0x2cc26422a6a7195b1cef26225d662fc3897f2b63867c9ddf57146116a38b8369c4fd25ca35983da5c8b2cddea10b9cc51642cfd1266aa356613246a1731638506269e87598a2c0bb4b2af3189a4e42e367b77abc93a0e506562cb41b0824a6663a567a46c4c9b48aacb33046d2b779ed3a4cb1e62bd)
(br 126
(k 6 8 0x11545c4ba3f610972ce161472b8a88fa8c7dabe2e810ef45d268f825c8b255ea448aa0a4995e0b382a463e14657a367bacc82bbd4329)
(k 7 12 0x17a63c1c2ddfe31c57ace171b0285df1b7fa0f2921617b398d831d6339093638972bc49b1d7b3193c146a849cad1f11a488ab2bca340d4425ca35256615e815258eb19c8c72f5352663dd663ed8f49a084995ec745c58add0b17a46caf28e2e42d8f2514627e9728cf746d6620e91236a15e89328d8e7115e59b566315)))
(br 80
(br 144
(br 146
(k 7 11 0x11312efd055a2e2b3313612e9b93a9b5e93145557270fe5187b13b7fa2c4b9163fcff2b5983da2ca9558971fc5e952735fcfc3f4a9559362c52e6788359c6c42e823562a18c7f1aa8dacc4dbbcf607e91c9b2b8fe67a2c52c8dbecf6ef1aa8dacccaaf)
(k 7 11 0xab3bcb3226950779ecb389b542ac44d16ff7e92b6ac549590a4d8559673f0ab8fabdfa1feb32bddf0526a11b42d9426e6e8dcd6128a89b9fc57a6c26d0655a6f2716657bbe0a17e4146557d4c57aac57c6e162acb32fc2691332abdab3101ed0b55a2c7f96285acd0a2fc7f17f0b4a85f95e4bc2c15f1311f2bc6dfa226af85acdab3d))
(br 132
(k 7 10 0x45d611669fa2ebf0ca549660a949caeab4ac1c22c9726e7f0da3f4caa35990b28c3facc4b871264fe4a546bf4acac252655792946d66ef051cad669a9072264de36b342828d1a85afc85acc4ad667f4acf48597e2fc85aac32a2aaf8b83b93649d1b3d82d9eccaaf779050fe9507f4a8ef32d349b9568d9c49b9568da15664cc779b44c9fd7b31)
(k 7 11 0x5595e599471b0b31ab3f12e4fd6725898bd27e92ace36fd0bd0ee5faa4fd9291f08b3dd66ff166d5a4c548382cd230b8d854ea2bd3de0a28c1b62e92c6c4587f28d66d58acc4558af8b9de20e951413f693151fa8dc948a893aae0ed554897a5c2eabca3494d51df1b26ab69054d6c22ebdc8291b6a882abd1b92bf56729)))
(br 74
(br 144
(k 7 12 0x26c63a7f4927e1533f55854cfd8f151162de362a48f2fd471325a5f93f3b8b333e9212b4f435c967e8b27e1dc824fcd22af134fe7a4fe4aa311220a4b1b5b84bad445adc1aa3dc6e7ab377bfc136b53d842ad52e146b71fc42bbd6646d5324d2d05142932bd0a28d9336515626d66d598c245984b833cf58eb326855a5e270b)
(br 152
(k 7 11 0x1c65a4d527092168a92b84915425164a5461229b10a47ccf5ea2ca38dadc898f78389b122b722e8d85e9273f639c62a26651a2e63cb42b8716aa4cbd8492d2f51f25a1e57ec785aac42d8e8d9354550b7b88507f7b87163a4c3faf612b3)
(k 6 9 0x41c5e859bbc59c2ec31b10b92883cb4bd42d231501ee86b37b9073552548ca43de26156598ff5198f1b928a317ac724a166ff1f6c738d262b410b311bb0af50309)))
(br 146
(br 56
(k 7 11 0x2dc0b32d5258eab146778455079ccec95a0e2ccb48ad258eb108d2467e1268d63849a2c917e89126e36b30ff8d8b385a0e136b10ff519562a42c1dcbf9fc5426e3f1ba0aa42adfa2a4ab998b726cab9382cd2247aac3d96667a6e3624c4890b49aad8ebd)
(k 7 11 0xcf0ab63c1c778b1638915987f96d522a4b39d848ace3e204b15055e19e7fa17615057b1b0a94b89b2a59e15e810af40aa420b1f9fa369159bf40ef49c150b638638ee5ecfd563bc77c143bdf682cfd5e1fa82a2685aac85a0aaf4b84bcfc2c60a85b1c5492e4dc6c54abd6721))
(br 152
(k 6 9 0x2055e274af5e9ef0516222d5e2bd2946d6646d7a42c589467163824d8eb112e51acdab1516e0f7134555e58893adcb31deb11067d89a479deaf82877a7459c6cc714b57dde31c9a89abe1721)
(k 7 10 0x1070b34891315f1ba0bf45989b2dcfd519133bcfd1330b578b11f67ea26a32bcca0af2ce36fd1deff116599625191b57c4c166ef63c2d0a15e47caf1df3b8dbf40d29777bfc2dcfd5183dbf55f1323625c99578ef63c2d6b21))))))))
(br 128
(br 144
(br 80
(k 7 14 0x1169f1aa9b12eb3136b12fc137236aabc578af3ecee7a90b5f8b32bc22caf479fea508b4fdff051fabf15e1fa7b5fb569269052d3eb57e92727a5fbf4ef1664f4b345cdc939df236aca415d56588b32f485afd2a204fd174bd136b133d6a1561fcef58a14558ef589c5eb0908b2bc46d665f91b57c169a29457a7c85a3659833bfd1b77ac50a17e57a944f5025ead5fa8917e4a8cf27d6a25c59c95eaa9)
(br 84
(k 7 11 0x4e5f6558a331d7ea50815fc94f512a0ff41937255299e514a52541a4b13b8bd4dc9458bd52e1d4953d47facca555885a25450ea34bd47fa54528ea2dcff4ad34558c75297a714957f2d1365f91b07f98ea50a344936b138cb4b612ebf08d9c54a4ba6c23663936ca96a257a11246cda40ce45e9020c697589c5eab5)
(br 68
(br 90
(k 7 12 0xf6af0af58bbcb71371465716e5897a7317a8f14ac7ac89728c5e962730cb779165ea3cc7a49c42ddea18ea565826d0b4b98e6716582a2c5bc6d7a1372f0c752c2c5e90263ac41564e2cd3618ea5859ed5f391de3d8571ed0b11e8da6d7a28c8b2550b2369f95d6e23a8f23a3d88b85b1d4a11b31bbc4bb1d62851965789fb2c4fcf6af6391b4dd6e46d1f2bd9e0976387b9bd957afd)
(br 130
(k 6 9 0x4bbbe7e42e36b321622d1b4fadc5b84fa2c9ca764e42d2e2de36bd051cfd1b4191b236630ff77cfc8f4bac45287b2953a8d89b12e8b12eef47a52af)
(k 7 10 0x136bd1eab113a4f95e18f0b5e9632d09b4598e14663a95620a54793a8b236830fe3bd462948532d43459956e31c9518f6551485a7e77cb44e54a46c4e54ac7b2a8a6557bec2bcc75e857bf4b75945b99457a165bcb52a16e7ea8c85abc4f5f62bd2d85b1d4abf)))
(br 88
(k 7 10 0x7d99408157934ee4fc9fdcccb0523e3ed052d5963ecb5578ab0a547936b518e4150297a496431ca39fa365785195ea5023ddeaf3d8c752995f621677bed2d0e23bcca2bcef1ff493b9eb054b9a4329aa48dea1c55611e851c56b09)
(k 6 10 0x650419dd670512355867addf60ee7a936bd0ee4d8ef7aacc4fa16b78291f09732936cb13e67bd56b3907abbc9b8296e1669b55841c7ccb13e27e4e5bbd44f92e59a6d6b29)))))
(br 141
(br 119
(br 125
(k 6 9 0x16e0c734a944db3d532d044ac5464da843d96e1ed2e282a94daf4224f629ab79984d8f65ea24aeaf)
(k 7 11 0x16254a8c4e6b626e66af13357832ac4892a432ae57a2f4b1272a97a8912bc48af45e98ea996a5c1cc834f96633cb124abd4d8a324aa90af99ca6462ccbd0c567aa65aa113b4de3a1630912e4fae67a28433d430909f57ae4a91425792a54819d67095ea26821661028967a7f1f07922481a0a46af246f512e9196648d3612eb32469b44af67217ab333c5b91a5ea2459847a259e18e7152aa65ab5))
(br 139
(k 7 12 0x11a62abc94bd4a515e8915e7aa7ab3162468f2315725490b3f57a424a97a84fae4a9112f5272bd5a88598a8b13d7eaacb311e4ea6d43370b9629522e4c54693d5a8ab2d44696aa97a89b2a426e72b55e89b1366711e54a8d4228e99a3429e7aa04f6c52a4ad850a8cb5a3a669b57c8c2e4892a5464d8b72722c67a98a3c23546314a955cfe2222cab2dc9b5e84495d5efb)
(br 99
(k 7 11 0x2aaadaa45897b05083ad966b5152fb0a9a7aac0a99697a314a97acdd3e247475785aa7cab2a5fe2bc9f20aa315262aac919fa262b1629ee9f5d1565895e1ad7a13eb57a82bcbd44ad5fa0a37d8f541ac4214f54fad4ab6282f506fb15eab044a0d7a7aad5533f)
(k 7 12 0x57964a14245796a6aae42450655adc5c8895093d282895abf47a9112bcf546942444a0abca1166775585599f112bdf612e26c44a113ef55aaa41129b828a533cb35a854a6df649c2d46d33d3d1f558cf42c8488f44a6c5c912fd07ec968224a91968895aaa52e044a0e73053ec4b956912121c4899cad4254a15c912fd1565aadc3f54141939505561dcf550841913395aaa67ebd))))
(br 132
(br 145
(k 6 10 0x4dcff152ab146b30659fd7a2d4369465aaad533f0b324e9b3f84ccb59cae4629559ca9b293555e2049f35494ad4589528d2527fa844a902284f554aad47170c515e5e926a9558ab354b531596c7)
(br 150
(k 6 9 0x5aa2c5aaac2dc5aaa67eb30fe4fd6a284ab044d4d1e55ad64ebd17a2545ec9d6a2753328cb5548b30851753eb52f542ef17e5a97a42c59a0eab5481c5564bc9d62c7)
(k 7 13 0xb90f5778c524ef54fac449deabd2cc89863cc41c58f3f93893d24f522e3d64ebd1277ab1e6eab2824e44fe7b378b93d09240aa6639de17a7b224f59f8ef2f59f419393f0af32cf5a5c5e523bc9bd2422c7f25d3e67a84354b3a5abc63966a5b2e3ab51373552f2633f8987e9aa54cfc9ba6685b1e3a040bd6663fcd51eb29a5a8c2acd5998ab4a4d5a5abc7a8895e842d1293aab1e2ebf)))
(br 126
(br 125
(k 6 9 0xaaae62692a22bd0a593a6657bbc4de3a42e4ec71122bcc7142292d517a57b1d13275284dd4244cf4529562ac9357ce45fc967f17)
(k 7 10 0x4f516b9136bd0899facc0655ca2d7a2f45e99424e2f3d9f98e44d272273fa0aac33d524fccf8ea1649e26116475df271565ad173f17a88b1e6e0a344a52166a1166cb9ec5c2262e6384fa84cb9fc7696b525e8f888a3f332bd7a1aa89172bd0b9aa956a99f82ae7e224b92a696a317254912af8b82e5274b0f62cd521492f6967b1ad131715215f1744c2d8ebf))
(br 99
(k 7 12 0x931eccb10b4490b5490b58cb41ec4991ecb09d2ba7965ce5621e4af2753f09f4c5393dc8c97217075cc14112af2a57a0f27b1123da3ca31de9fa5d621494794623d96b12a43d9626aa3a85a254afb17a2153e2bcbd7d85ca5c85a7c44abcf60911c42da251ea511297658bd20e5ca7c1ecd54750b44a9516b50953c8a79e53f3884f8775786d12e719fce4629e562294773d496c1d52ab)
(br 119
(k 7 12 0x7da048f4dc9d26e4093a853544f8fb1f6b11376aae458912b58ea5c5c95e2e45e9629b08982b2e3f3123b3f17a5c88b5ab3c2c4b54d89cabe5232c2d9964e4f6af126a35c851a849719651ae451996b50f628596284794dabdab23)
(br 94
(k 7 10 0x1fd073f13e2253626c54a2d421528b5a89b04dce60a8109b44952284aa9368982a752f531362753e9f84ea7c9b4b8a112e67aa489a168945cdc41c57ac67248ca50ee7aa5c96c1d52ab27ab2855ce6aa2acfb9285b0ee8390745a460ab9)
(k 7 12 0xf55aa8c4b87aa8d6a6b04fbd56a8b112fb0af36897298ee83aac3555e0d5579967aca67e2c4cb2049d2ac49485ce502af051ac69265b54355462a48b558ab1ed4557cfc284cb5c9452e55f317d89b0f56a87aad6525ca8c548659563dce5722349f9487b13ecb2ac9b6aabe4717))))))))
(br 132
(br 80
(br 119
(br 155
(k 6 11 0x8d9cc7b22c1fe4e0ca959fc8b368bd2d4c544b2c46d7a2c56a9b16a2e4176567aad516cf13e23c836783db3c93126655c9414c4a0bd467c6d7a3d49b58a5c9f8b933e36b3)
(k 7 10 0x4ad4953495a5f6148433e573512e599491ea815892b49d1b5e88b46c46c8151cad9f4103fd4645b3d6a3d444d9e9d3fd661747b2655e2c27f0ff8a96a2546598a5d7b2d1461445eb3c931ff494ba1619e5c962a30bd2c4cfa58bd2e4b19fa5e5611651ae4aba7eaf25a948bd9899494ac28904fd26b92c5472b8989b32ca08bd2be6281275290a33d8774599628c9795ae64f05))
(br 149
(br 81
(k 7 11 0xfeb514999afc8b09195c83a467f5a9310fe7ed2c94d5c7ecfc995f818457469fabf11e4fd7e91b1556952465c9410dac508d2bafd5622a810e255502b50e2c567aa427529103570e254cfc234a9a5c6d9eb3)
(br 75
(k 7 11 0xb32f4b121654a7cbf09b9357a24c71126a95cb3c4a90b828b32a5eb21067a6d7a42c9b5fccc2c2889ec7aa644ca2242d5fb0b2d7a1974b599fc4c84c9613daf4444f69f3f92726d622a4a59c41fc719aa4e7b67ad42fd3e49d054c47f5e85989f5cc1526fd)
(br 123
(k 7 13 0x2dbfe9298867b0c8c525570509ba648ad857a1c48527ebdd85660e226f0b4a9325e97b67d857e7f0b32f89baccfe136bd26eb3678949732326a62cdc55973054f8ab26c4997a4dd3e7319e7f0f68e842a6cc54f96d7f570cf9b9565fccc5e97e19f050c5829ed3e4d89f1029a952cf59ad41419ba7c3dafc628daab9f8bf988ab4c5291fe215574123aa092a4296a8141566fd)
(k 7 11 0x4dc67acc1b51e7faac4d88aa7c5f559cc07b5eb3e6e11533d02bf0bf2f59e9b17acb999fc0bb37678cf19e82a7d722544fa2a9f87f26d9f050f567cdd7a26c8da0a839118aa7ca58a99bb3d6a071444fe5491a24dfb3f0851c6969bb3d664cc5c98a9f3fc46952127057e89f62cfd568b))))
(br 122
(k 7 11 0x4851729685956bd2cc579165993349d574311b85917146b34698b5b0bf2ae2e549c4174855793f5491b22294a468dcfd6650d411ee424fc55c9c91a0b1b5ea0c49cf645a1648e3623645d5e2be4e5755a545489f2fc55a368f1533f908ab26c4d9fc5aa2e2e11ea913e6786d47a6c9f9fd7b37)
(br 131
(k 7 8 0x939fca91665498ab923a8bbfc9a88eaae7e4fd338b89f2cc518ff17a5afcaa9fe27c62aad522a5494d56618b2914699aac99bfe2e3fca926c4e8cb7f9fd7b2d0ff59832c7b4fca45192eff9a8ff2bc7fcce2f23)
(br 137
(br 95
(k 6 9 0xbd24c9f1670b09aae67e7b84bcd445d1a62ca48bae6963dcb9859ec8b873152579f92145c4085754cfd460b37ecfdeeab)
(k 7 11 0x1fd4657c5cbd0cf578a33dd3f152af559dc578fd215663f57a4de92aa89f13ea962a2427d6a20a2d5121468d116659fcfd32cfd662d64213f98bf433d6aa926e4b5ee22ccb9f9fd7b611561ed6a0204f67f4f99eb59085195e559945594652d5e7b8b8cf25f414b424c9f7e91a1968127e653fcdd664d427e16b516a13e59996b59b9fd7b3d))
(k 7 10 0x4bae4af12ebf09f8289f5f9632108b4f94627d6246c8b11ea305f51b155612a4d98aab2662563723578af1293d956a35fc5c3f9fa1fb2f42d2e45c67c8d4645ccf579237b90b33e36b312746cda9085cc9d1b31867c9c9bc6d3646d352160ee449364bdb64f057e885a4e82d4c9a92782cdcfebd))))))
(br 92
(br 130
(br 119
(k 6 9 0x2f4cb98cbd290934b893518a5cc55f1308aa4d8e518bd32c28e7e146812c6ae934bcac225655cd1695898a2c51e967b578989ed7a4553125d9727)
(k 7 12 0x2044467e4be92b3292bd1965787ea05265f84bd3f7ea5caf27ea359825caf8988993bf57a5accb09993c2c671273b8ca93216bf63cc4204b1102a309740bf52625d961ec9f99e8b24e7ea5c4c902a38893f292972d488a8d6608d25cbf4c83ddbd3f111324fb2c9187b2cd1a28c9d5f82c271446bf3f272989029ad5c46d252e93638671cc4fa2c4c64e85a5c4c8814bbf41e53e4c93a42cfd4bb1d7b2b))
(br 95
(k 6 11 0x1ef130519aa81aaa832b1023f52a4b917282145414a9032b5187b42c2a91a454e32b63a4c103178988d42c46a16c798abc28e561272b42d8f111fa18f419a92b15e63cc62abd)
(br 90
(k 6 8 0x112839de81095558ef0af8b98e25dde814cb2c9ea0e17c32d568f16616e8291a7c2a5164bb3e5711)
(k 7 13 0x12b7b82b838bfc9f23cb627ce6194cf2b63a4c45cc726a6aace621ee0eaf18e3566a4d6261eccb83849a7ccf0a949a8c4d47f9c46549b1e56970973dd664acc588897659114c5355e82a4a39fd8428caf8bcc49a966266af8bc1c7b854a4d472b9182daf45989f2bd3fab9471310b234a91c52e12b1151cae82ab))))
(br 88
(br 122
(k 7 13 0xd5549664ad2742d8e0478c68920536bd2cc9ba92a991a5c0ef93a42af28c28e4e83a98bd27c979ba360b69b91b419ec4451ab3106a48e29763c14959964189f11241a8d022dc9b27c979b89bd345ecf45466e9ec863627c46d069763ad40ba8118a850a34099449d464558e7d12e639e53e194791f499a36194771f498a927993b1d211364b4fb175789f2f4526469b896c549738aa51eab)
(k 7 10 0x236af32dde26e4de369b5e98eb5063cb4d54b8830ce96a5caba433782cc4524525467d214429b55626c83aad5249c57996b5778af07195a4c08da4c8e561141e5266d98c145493e57996b50719f899114469266d988368e28d83aad8ec5))
(br 84
(k 7 10 0xab2d425ce22acd589d046a8ab25cd59696b2118e2fe6e2d491a354155c4441c4591ecf88888c1c88a7c51b3d7e4dd232230755b144ae422ccbd27cd50d559a36464dc4f8e22349f88a432355885a6c48556af22290a169ba5c9491755a8c518e255a16c75f88322449d1b5b88f559c42c2a4c8d324fc55c8ce3212c22ae92156719bc456af5)
(br 122
(k 7 12 0x9724225d0b77c144ad0b98adc44449cff3124e8d92746d064bc860abd09f95899947318b8af20a8f90aac2631713721579211494c5ab1751afc45d0b4a56140847d249545cbd888af1de970d64ac2bd2d37458ef8d9962529bc9cf73f26e5868649e932308123e4e77b3e42b5)
(br 98
(k 6 9 0x51bbc5183dcad8ebf1de638c76582fe6e91a0e9520ec788ad42472b888a39883dcc50745891a0f110e645947314f90717e8592617c7365cc58eab)
(k 7 12 0xbf0af32c5723c478e6bd1968131c7fa6e3fcc742e5a578c74750b65bbe42b513748d07558af156a30ab6392151cac88c1d7e15e20d8e25a57965619fc85110c765863a6f3f18f239091d1ec8ec8e2226e7b48c10a7b32cff0740d256a95096abd2e1469f24277abc3792ebd828bd354c75f85185742c9310b3cb2d8e4b50b57aac3550b57929355460fd519ec9995e49aac559270b63afd2b31)))))))
(br 136
(br 92
(br 130
(k 7 12 0x25e7efd06b1ecfd3c9460f248d35414e42c9033145c9c5b9fa33d8b1b057d168d2de7e28c918d85aa7e8d7b8f7065245498f822d1a40996633f08b28c4fa5e7f2b7eacc7b91b5b898d14838714c656919385995c95a4e8d9274c55e7b12b48a7dfabd093959237b91b6284c532204794fcadfa1973141c4992e4fc6b12e934fcae4ec7)
(br 125
(k 6 10 0x133067a2e672b45c468bf12b16b61679a48d54cfc23562c717a8b9316384bcccc729e98cfe56fd067aa4c59f93f33cca2bca90cf57af43d946c7a793f1fa5496e8f0b545b3e571b)
(br 145
(k 6 9 0x45d3f22e2345faa67e14f49a358f2511d5494613f49a358f2b15f1b1565f8b124a9f5e88d2a56624d1b63bdc45cc798a0f27)
(k 7 12 0x974c515236b31222dd7a2c31f24f2554cfc1ed464b895316372b09733c4a95249d3e25d9f1b95ad4156a99f98e156a942deebf12e32d131262563b2b093329425aa568b9f8932d58e4fcc712e1269716a8b9f85aa5d9f2b9389e9e4a1152b518b170a16296a2d59f2b8d8cf292b331c285161b4b3558b365cfdef37))))
(br 80
(br 141
(k 6 9 0x2c62e9b42c4ad3ec51562d53e18b3d4c62e33cf590867a6d7a990f591a0a27a9f5a89b3f56645d8b2927e4f851cad9e48c4fcddeaa9)
(br 148
(k 7 10 0x19e264cf4597e3d55f2109b28d6a4fd7e24e2ad2b2357c5c1ea8d55aa448646968afab8659fd512a45aa0afd9f89bd44559973f7bacc4b862cdd161fa65a5c4dd6a8b9f826ef545ad64e1ea4c4f593a43235784dacdee9f)
(br 85
(k 6 10 0xaf49cf715e27caf9390b7b8254a55ed25fa7924e8b891abe42991663ec8fd062a22d3f1334fe2aaf14157c9c2fe7ef79293349dea3dd0709f36cfd8aa9)
(br 155
(k 7 10 0x3d4bf1167d8b5659fc45aa47d996498bd2cca945bf442d2b32c863c89f2f4a94b85299eb513233d52bd45ccc1ea9933d161ea8b4f8329ec95a5d6227ccf54895b2c95a6c9f0ca4d9ea97149959361329f7aa2d7b270a89fb49598495973f16a82d257af7)
(k 7 10 0x484bd2cc792a493a423de930515e1533f90bec458fd9f87f22c7ecfc9689b91bdd7a0991a4fe7ecfe4225633d074595f333dc18aa3958937d89f45cfd524849887da64a990cfc1fabd2a5f7330a525d319689f0fe45af60b273dea68f)))))
(br 84
(br 122
(k 6 10 0x9f93f9088f4fe369722e5195e5867e26eb52ac2d6573f2be4226c5888d20d5e4dd494faae4e27d3f145559674f8dc8c14458ad67e11a8f08b2be66ab0835a91ac78a91516246cfe36fb)
(br 98
(k 6 10 0x46c4fcc726d2b9193f4dd0b2572d52a0eab19e0a296a82ab20ec77bafc3ed079f91b958f733e92b5)
(br 146
(k 7 11 0x1231567dc5455a4e7ba464b9668d05f9f655c567e9385f9573f7bd042bcbd4b8b0c1c5fb3c974789fc1cb325d572d12e7d9211473f27ef75f85f95f3329e506433f15f273dd564ac973ec41d5eab1464c8909ee6155afd8e951f63dd7e3dd56639151f64855631ca32ad7f3f49c5f9562ad8ef7a0828cf75f92e8f27e939eeab1074ad2e55899216a55fb1e5a71)
(k 6 10 0x18e4b96689a56ab09f99eb595855cfc55bdd7f37166959360a395cfcf75f92b63859d045fa34938c77bc75572303ba0e5f95f334fd1e11b3f2bd563f45055646c558efb))))
(br 76
(br 98
(k 6 10 0x2056a22d572715625aab2d52b1b092a62ab48e4e0a34aaacb58dc5c41898a46839bc9f0ee1ed3f3f5592b48d075a81ee573f4c455bdd7ec7)
(br 122
(k 6 9 0x28c9722c91abc20ccb1c56a5bcfc27d166792e5582355e9527c292b558af64613f90a7c27cafa9af60b271f616f3f82a471b)
(k 7 12 0x2dcbf2f425d62558a53dd7ec7090cb490c153e243055e9f411633e36b72428dabdf612b52a0e9fa2ca312d48e42af095cdd2d9393748d0724f3f469377e84ae5b3141e16c755848e42af242a307dcfd317eb1c4d8f62ac3dc2d8ef75f87b41c5b9facf48c958fd3d88b67867bf5f63dd2791d256a95)))
(k 7 11 0x8d18e7bc169215638af4c73cc94234b52ac46b1c5192e6395e3ecb525e7f2111a5a95727a4893a369f0af2ae4e8d9274baf49ba0a8db1cf2f511b4696a2d42caac7bd253e0e298931368ab2cce45596a7bd258ec5)))))
(br 92
(br 148
(br 130
(k 7 10 0x262f71429887bd262afd09fc7dfa2851f32e4e22695a849f99f1f8dcd47b847d231b9a96e12e5191b57a0495a8446d3f8fa45fab323662a4e11b317eb1c57a9228d392664e2bc4bd24938979fc7dfaef)
(k 7 11 0xa15496ea331c9f8bf63c9450bbc5aa3e0b595aa451b14ef50c6c32d3e63c1c9892a5991541d8e9388fad5250bf2d45a9aaa195c5495c4d0754bdc0f69f50831e6207b4f9532b50c55175f8a145e6efd))
(br 126
(br 130
(k 7 11 0x23f3f1128b2bc2bf2747d1647e7e265ef2b093284499431312e45c7e7e2931f7b88d07b9fa055eb304ca7d1649d3f4b91f51824d473dc4c4eccb40c7d5eef1262169346932c712b1562252b4fcfd162572726e59cfd2e6390b264978f685a055ebd)
(k 6 8 0xb32f45991ba788d9eeb332a849f8937b8f72853e28485abd7a4ac57c2d8ebf2168d8a311349abdde6388b25c32912af143150cf3da5f1b17e57c2d7afb))
(br 138
(k 7 11 0x14628cf74fa2e42c85abd7a3dc49c2d8ebf0a32be6a524a32bc244e2a4bdc25ce222d222dd473f59885ce41573f459c57a1428b29297292a32169cabdde09346ce409d5f95c83525267163c141968b07150a8caf8b8a116e8920e5fc943993f33d16715e82fce2bd6387b1aaa32f49993351a4c5853a27512cb089a167b26693b0abddefb)
(k 6 11 0x63c1c45d562bcbd7dc6c31d2b918bf12546ace2685bdc8f99623e914595e51865ce65622c4ca8c3b902af7784e9165796c8384d45a457a2b2af2f485a4d8e42d1f095c8d1f46a16b331def05))))
(br 88
(br 122
(k 6 9 0xb52acb714220ca35abbc96956224835aaa40e244b1c27e715aaa62a152a310254abc47912c78bbec3d9661652e1968d96625ca34fcaf77a15122bc9724e8da7e4ba7c7f8974ebbd3305)
(br 80
(k 6 10 0x10b0773fa4e1ddde5787f1fe972bcb34916628dde42e5a49c8aa0a9b8a37fbbe7e22a82bbd5e8da241defb1deff928ff5a9aa2163f9369f3be0a99)
(k 7 12 0x12b548778581dce3414b496c2d5626c5498e3ba564dcb4969f4657d855cfcb30ef4b98e25d323bc9f9672b1619fa367726e727182c944b4af46cc70af63a9463c55f6033cfd06a327e47a5ca98e647abe0a42c3fcc746dde28caf15e65b1d4afb09b5e91b146ff778ff15f0b63ad67a89)))
(br 122
(k 5 6 0x4b4ab25abf17e59a84266569bad42262e31e2afb)
(k 7 11 0x2fc5f98e57bec4b9566a9f72d0d27dad47f9135a85f95645bfc678bf7f956fb8a84aa56b33fdaaa10fa388af31e1623e578af4a9492f48da7f1f38d048f966529ff2d55834a167714142d572b19e57a6df645451acc972bd2d15e31d3f2be8242c63bfe5a950bd9f8bd638b325e5a715f84db3c42d3697156af0ff4995627e8d95e5d6aacc2bd564fafd4325)))))))))
(br 101
(br 124
(br 125
(br 138
(k 7 10 0x3fc5e852aeca317ac713f63aad2248cab13b51bfcb0a9a42cff4ed124ed234b55138b1d631917a5b863aad222ec9f9fea3266af25a42e66c758bd42333f5584667658a1c4fc99bbcca931fe4667eab518b14455eb9)
(br 85
(k 6 10 0x14f18b3f0c57f9191194cb167ea3038a329118a9923262a969e23262c8dfe40519132c59fb1c0e63ba558a23d6246532af)
(k 7 10 0x3d522bb122b710b63af480885a46c78c8a32bc578cac7448c540a945b85dbfc6f4a896a566231c41bfd8a45dea15ef514627e835dbfc25d4a62b1e329911e0e285294529947fbd5764fc7a98a55c32cfe32ff5187a8ca8cd448c9177a8a3628873fd073f10b50d4a45deb2d6389920d5eb1)))
(br 85
(br 123
(k 7 11 0x9690b21655e265b26a44ebe85ccc44d5e44e82fd409134c5229515e7f91f1ab13af88fcf45863e654adfa15f314ac7f95f2d85ae454c88840c4683338f93d0fd7f91f2b09596c95bf5034189b1438a228f87126663b1532234851314d626959b4c718a3150b335893342c46bfc4ceea4b66aaad4c38a2ab922695955999952319)
(br 99
(k 6 9 0x62c8c8c890bd414d8a9ad23199d884b141c62b1991bfc1374cc252162a022c49b923157a8910ff48c56330b)
(k 7 10 0x4858a7ec7c7ea322be4cc84fd62cfc629fa18b2399c1c598489023ccdd3e154791325cc269f0b266849098f89a9fab9242a0b1458c667e12284c7c266a59f58a7ea7e0e4644d4e21c5198a9fab924227e7150612c57fa8c31646242234a0bf502950955ba2a205fab9162908817ea0ec5173198984cc852d11990d3c8c84ad4d37399218984f98e475704f9baae3d4b9a08b98acce16af)))
(br 140
(br 75
(k 6 9 0x20290af414a6ac2e429911e5e8a5a667ba4c94a7d6648d0714a8ac2d8e9111a488469c424c9f89a16918a90b12f8aa4deeb9)
(br 65
(k 7 12 0x639ab330a32bc58b1cd58ac8c356670704cc84fd9d8b126458cecfd638c7162a3042ac4995d94b21146fda58b1162a314a2dcbb4c96d58563213f67eff12229499356425785c9fcaf99c2c2448f4cd4a2ecc72e526122a5132b17f877994af2cc598b358bfc4cae616f7)
(k 7 10 0x32972912c46396e5789db1d625d584122ff5d858bfd462462c676ff42d8e713545784cd6e3fd766548972fd05898e8699831d0ea5599262bcb314321d4a18c8758932c7132b9858a715f48acc4cac5fef7)))
(k 7 11 0x2bcb117657857bbc51bfd62f51de27d8e2c52b5d95eb92224ee0e2032f4edde17a73166d52027a8bd44932c722a8fae61613f4d5722658b090e22658b210bb6a9325e98a31573070af408b36a8abc257225f0141c5cc7d8f0b0f50e2b98abbe4697))))
(br 92
(br 119
(br 140
(br 94
(k 6 7 0x24c2758e24cb37bc14599269aa0a2468f0feb31ee99a4e2aa10fd50a6a2747ea8450a660a1232342e2a97)
(br 54
(k 6 9 0x20248a345899450922285fe2c5f684cd42c50e2869b151237fa164262eb511b4b91b7f843a8df649e02235fad5)
(k 7 10 0xb348c2a8a33296691c147fad47b923939fa5a8a125daa25cb348cb5ae9145a848d6a9928c4390549a5ce2093829e448e2a8d58846bf4b50b37eb54236471550d2424ec6919fe48df658cc74cc4491a3aabe1621cb724628566ff0732bd1a5092e2cc9748c2e3609338a5c28cb124d3338a861335)))
(br 132
(k 7 11 0xbd49cbc5e9330b059927374a98a2c27e9329527e3692ec54565627cbd18a8a89f24eaa2ccbd23a62a2a99a4ec33732a841bcee454b33289f2c46f44816c4fd2d433116150c5428cc74993e979589ba3e7f1155792f5712ec785c1450e568d895cc62e18ca37f839a5e16b5)
(k 7 12 0x24c45e2afd091c551b50bfc1fb61448fd59a2a1432791c14314d52853912e5ac6c5ac56167e91b3f485a2f152368ad8442d178aa25f645d0b48c91d848ba167723e8b95e7e89317b239389342dee890b727ca3a58a32d87ea168aa4d2e91cae0b311264fa2e129ba97414663994bd82ce4d5918fb7e885aa6972f443a96b52664c62e225fe5bbec25d3e3a88712e9f6283689740a8daa5ac8e3701)))
(br 99
(br 125
(k 6 10 0x10b404438f71908d8ba1688830922478612aa715a9b4bd1ff358ca6417d0e3fd064e88b9ec3da655e22408a2ac56468bc651e27e873fd46b1)
(br 90
(k 5 8 0x20c42576579ee470708348e122444d506919c632ff246424fe112731ed5e12b2992b39c252f0b)
(br 130
(k 7 9 0x93024d1b198a895c250111b45563199188c91a9d09cc653a9359bfc0f69d588ff48d3211f8dd4c56e4f234fc1c4c40ef31579bd3241c98a03234f83bcc4919e49a9bd2626a5e8e34120438903314052f0b)
(k 7 11 0x1260655ea4d3e59c2c11140529939fc4ca52c54f91f1035f2f41c662992569889388a029f85844a5731236ff23696848a7e5227e230746c8c4c9354f8937b9152f480a7c4391b9d9155eac462a65fe10191a7c1e46d4f9324557a23e4c9c66b0b4b841a7c4f8b39a8accd62b0b1324f9667e8b127e2aff0c54c91549bdd1b19))))
(br 94
(br 123
(k 6 11 0x12b58a4cb3126fb0638a9494ad2646493089a56a99fe32ff42d66a11264643fd4e169711e4b9537e88f11eb12a6918ca16ab)
(br 75
(k 7 9 0x404ab10580a7c80a1227e0e4fd534bdf71910949cf640419543094f8466a622280c9e469f839fca9a0a1264890588a029f899f6fd10924cfe4f84453f130ca2fa4e4e2129f13e20c938f90584c9c1ac5320d3f1ba989d46c8dc644f8fda793397c266b0b)
(k 7 10 0x4fbfc83a1227c934ddfaa11fafb04662e4fbf5427d858a029f42c4f891a7e0e212b32129f85a84ff3316e2bf3148d3e22a9f48d420a191a7e0e20298a4c9893958a029f2564b5094fa86164144993f4c5154f95383a844996efb45c9c50842d0ea15984ebed6e2848a90183c153e24541122b12a658953859cd571b)))
(br 89
(br 123
(k 6 8 0x10507f43a844ba0a41499d263225e160fe7eca495c1446943197fa4c097a9bf424497a9c663e245feab)
(br 126
(k 6 10 0x11713b25e3eab13b45c0fe9384c2c5dbfd4225d573713e558b72ae7e2acb727c3554349838bb2be2e11a5596a91285ff1910b45cff5d91f13f0745e9627e3705)
(br 132
(k 7 14 0x1425a9574327e8b87197cd44f8318f6389123ac8e7e27cd58b89f24e5f192dc0ff239a96e3543896250cd6330723610e1ab3f3fc8d464d450c6576ff1563f95709f95ccd2e285173555e142256874bccc95ad5770b)
(k 7 11 0x988afb0cd44f95ea3a3f49117524b74d65a8284a455cce8e142d52c67749161898d59dcd63307020e929ac6546036ac6922c66b195dbfc4ba2e9a827633355d93557c2c465568288bcb52324698cd4b716e4f9562acb727e6b19838b74042c54621d77197f8bb2bc4896a2749728457ccc509b4b5176918ccd6171b))))
(br 139
(br 69
(k 6 12 0x15efd08d3160e222fd9b8629330924a1b58a6abf632a109f22a83a85fa51c1418c5d9ee127f93352d1b8382042666f388c73184a64a128daab5202354b7405128387b24c57bf632fb)
(k 7 10 0x246ab0fb4160e7308da128f4c942bb1562acfb36893a16995a8ab7eabc918b1415563fcd52ad6a1c4989132720efd7da8c4cca315e49cdc57947235090b06357947095a9231cc7fa8c4b52383abd5641c8dc45f69524621323369137e883a2aab998445324a92240d347e86162a1d469f))
(br 79
(br 154
(k 7 10 0x98c9d1b15615e8182bf428d560ff054b8970fa7f2568c9b54309119509198d9192468aaad46ff142998a114282cc4154ab20d621b543195787ec9d1b20a4f52b50c25194bc2c8d82d8ff2946d0950891a66914265a46ca14c60a0feb112e458fe36a8489875998758da463307)
(k 6 9 0xb71348d332348390b8a90542d079386d48e12a10ff41d4222b1341e0a8b1fa1b5fe4b60ea31119387f06d88b16122ad057e90548e0e4248290c82a4c96a3284cce1697))
(k 6 8 0x1fe25e1622a939b84cc2646a11fe8583faee46b50974fe124b52383a1622a8f18a7ec7dee282a33ddfeab)))))))
(br 88
(br 140
(br 99
(br 125
(k 7 12 0x5913b15a395e4fd4e4fc778891c67f1527e77c6d0e15f211de57c6cdf23121438734854e0e68d14a892655f0b091a3caf3d80e67b9fa9ca30a544abc264653d8de4fd6f31a3e4317123418735393b48c246715da1d46ff13248a460de91318910e299aa8ff08357c9cf73c8a710635abc24479328398f2996288d3897e7eab)
(br 85
(k 7 10 0x3ca7c46abc38a46555671f12b1b6629fa2a2bf1f59bdc38a428da2a5984990a46a82650931a91b41b1420c8d5aaaa424a1ce66a8a9c67eff12748893a44aa9279fa34ca21435a358a1069fa7441455a48da9aa64aa9339f8733ca34e307)
(br 65
(k 6 9 0x11b2432324e45449c9e47052670904d55d4c9ec37a669397bdc919231ab534fc1c8a8bb4fc9fc549c95d9fc26462ccb0a4b3f0594ec56761665721c2360a4fd0ea309a9c60e9927e36ff)
(k 7 11 0x2cc8f0da9321611e57996467b8b38da1449a46992a623e4648c1b66291c2438a5e95bdd26792468a9238385794e6312f37acc9a8b324ddf15859234145992651cec1ac48ce287519671b7f862a6454c8a95f98d0e16630af98e16415fe214389b50eb30652167f9c489af8328e30b82a4dee8d091a1c7b4c83da2442cf699579233dd1e07146897921af98d130b0e6ff0c63d87b2448d7fc8d4eb5))))
(br 89
(br 123
(k 6 10 0xa107f3d8a54387f4999443c6c858af9fd269d10e1fe0a24a584854968e829fd4221d0b46d06ff08d214918f83ba34469b432a45feab)
(k 7 10 0x27642ca15ea7450b546a8871424ed073f7fa8c195260ca6a93b0b1219d93bb783fcee7eff4188290eff4690b42449a749f8b0a4a832164284bfd42bb09f13e9d16e910877f88777a8d0613f43aec48d0ea34684690a6f27c48d46875089d2263fe7e851fe8d1fe33a45571b))
(br 94
(k 7 11 0x4ec2d0711e27d3b271154fd562ae161566d455fe48d0b14eff1237fa0eab33c6c1961677923454849de7b478878d891a2a9321c389de7b4e89306f4790e41905425272341c2749338c55febb0e6319533d8a9a9c9b1cc9d8593742c3ee7f53498259273f7f82d46d38c550711e508b538cfd56f7)
(br 119
(k 7 14 0x1f6d524c9f11e27d3a21c9327dab3310b369054f92347852a2b3348d3a2432310620e2b0b6aabc42d064991e06590a4d3a01b4a59dc85073f455febb13a20c63478a694a831069d858911fc6d49bdc7d93b998294ceb51b49127c455ef2f0a5908db3b12215ed5988a5484329b69a1229ba67714d62b0b22aff4189b2be471b10995a467d89327d3a48e3648443bedaa1f73f48d092471b11b43c55fea3)
(k 6 8 0x82c4d071069d354ff1aa214849b55624e6d157338b89d2ac8d9aa215571390abc7f91541c328ff629b556a3)))))
(br 132
(br 80
(k 7 10 0x28c6524e9aa6e851470515e51ad444e6e7f889cdc4d61683aac919362148962c6d5e9f1763dc91c6cc60e71b2ecf74d883c8c9bc2cff3faf48d83fd2383cd4e217a82bfcfe0e71b3dc998febb85acc8d9fe25649d2b98d4cff828455363151283115534fe5da4c2151232ace6eef)
(k 7 12 0x37d4c7b9df3731c778499330b48d8ec5026b233fa7cbd2ccc785898c9d2b77bd43fd121b457a2444a6c7fa8dde031c6d12a707bcdc39c6d129b5e84c47b2468f931af98e168910b48e6262a658eb50c709f429aa83c9c9b15e48cb53558f0b8089acb45193557c8cf713e5789f63c2dea20e8507d838daa306d499234c5074cb1d8aab))
(br 144
(br 125
(k 7 12 0x2871b44a8c52aec8598aaf1121ea995daf4389253298a24a52a0a1eca532c04a13484eaec4e942af2c8c52853225e4fdfe16b173fe36a323647abd12ef0ab4e8a50ff8abd4d224a528ca2456a42d2382c04c59c82d67ec54c8294b580c8c8dbfc93853ad68662c5c57c2d12c7)
(k 7 10 0x8d9ab2313e5989991c2c2f4993bd768dbfc12363b15fe2bd41038cc58e91a6616ab08b89b18e8991bbe0218b392469915e4b5238d8af63a26164e43d6469927e918a5a46ef5192363a25feb52621664a2ecc729f1b2be02102af2031b448af2ec92a62c74c8919fcb723663b15fe11e4ec8c479fe4ea8c58cce0f67fa16834eaec4e5265193a4cb1c8ba7620e162653991abddf05))
(br 128
(br 141
(k 7 10 0x296ef2f56a49cc5089ae8daef112bd7dd64559231463fd663fd030515e23546fb8b85ac5cab08f8b87155c9c29c875a95d55c2c8b9564fd079186d27f23aeb158e28c4ee9691ad428e2efb778c72164d84fc2d8eab13642c48dde9b44ad57b39)
(k 6 9 0x9cc147da465189cc14fb48d5e8108f5a9394e956bd092da5398288bb55f622e82a8d3922ed591bbc15d41e73233c857c2d6a24d23126919e448e7248cf3075584e60a55c8d0b0f65186347c5df6c7))
(k 6 10 0x28d5622f2746e0a9f1052adeeb308f5d90b41cf59385acc4f58d893c547d956284ab9fc942656a24df655bd5eebd0839e4b52370527e8da2afb7a883a367b8da3ed05234b3391ee990ab7bd258ac7)))))
(br 80
(br 132
(br 94
(k 7 11 0x25c7eace569e935256ef26f0b9888da670b2567f91849e467f3f60e952467f9de9884d1de358cc543bc95bfd764bd2b7b80cb537eacc5da3693c8e321debb0da888859fc6d4c90b7ec9e630507b4d820686f7319de10eef0e69b8b847a0e7f918971fc5d9de21c4cd66573fcdc54e3e77c6e161165dcbca6c2c4191e45869264ff5325b0108dc64c68590b3fcf5feb5)
(br 85
(k 5 9 0x1230f71714198a472b2570762a5485905908852b883a158a9f21642ce6464fd42c95bfdeeb3)
(br 79
(k 6 10 0xa690b48d0294840a374d41477ca52eb307f828829fcc542cef13648d8b179b83f88962c4c99bbe5220a6d2cc82a2489a465995c41b1636af)
(k 7 11 0x25c8b0ff459133fc2c2889fe472b247174a9172eab09fb2b4cc416c248533a6c2ddebb07f8287f21642cfe555de659b8ef9492f20a8b9c49091999bbc7f4e84a5053fbdc2c32b3faedfeb3046e32b57f86310abb314519761767b237070c6ff45ad62e27b1713162c8c5d9315a842cff3faee472b1235d95f074a90b2164b8a1c84f6bb23615c898b897858897fad5de99))))
(br 140
(br 94
(br 123
(k 6 11 0x2869982b9cd660e231d4c3eed28a967433d9250da4ebed05455272f079a088fa9aac598932d2b397849a94b3a9bfc318398feff59a561fea629f3746c4bd4ddf0b)
(br 141
(k 6 11 0x18d073bc9184bbee5e8708323ea6ab11622c7327e6320d232ce5e0debb0b337a2ca705398cda52a3ea6ff2a68393d54dfe1952e9f08739890a0c48a42b326aa9bfc4190eef3392f0b)
(k 7 11 0x4d5255dc2c5da7efb13e0d24cad436cd4368d32541576ff097a74ab8384eaee1629620c9385aedfe2668f1573f216ef176ff7dc541948f3fc49a5e7e45c932ac45a7e6611f17166ff5dbf44a47da268f1078aa4a4960a9d3d8bb25c7f3ec7d95348e0a97bbd2620b29227374f95727)))
(br 89
(br 123
(k 5 8 0x46d5d1ed0b10e3686321e7eff0fe77a0a9490b4153a0ca7f2a3057fa4c0e7538f839a9dfeab)
(k 7 10 0x27d2f146ef13e558ab4bc5793f3fcedab070bb274d5778bb2be6b0b0aba4d76165359fbfc4949ec4daa8286aabcbb858a30d222d4abb7fc8444d5e41c49bbc77b567655877aec45ccc51cfc4f91a4cdaaaf8b882a2dfefd26a28cc64a4de116ff11622e426f528670ef9d8a37f92185b550e1064290544abd3e21453e430b107a992153e167f9cd571b))
(br 119
(k 7 9 0x859ee4b93345a947b91b25e1646dfe99090c8cf618c7b106a50c6998593311b809216ac8d3eaf11b8593f7f8632160db1b236fd25a9f8cf217fa0d4a22aff1f699a2e9d9fe8b2c222efd4150b9b93f3f5157f9b526bb)
(k 7 10 0x9924e5efb0a7529321068da0a13fa9964c6a51053d94a995dbfc52899a949fa4e99b556a3fc930de485fea55d8898de31a947ea0ed557c5c20b3745a361ab21414354aba394d4fe2efd23651d33559ab0723620c295071b90c2d5e9f))))
(br 128
(k 7 12 0x126fb3fc9492342d5e9f16a295761fa7b18cd5252ab57844b548dc1457857bf67a3f512fb45848646af4fc5c948fd8388dc2cfd44acc46d21ac835490a7e46af948939ec9f14abb14ab54d88da469f11b52a0a6aacc8d9fa49d1b6aad512ef0fe85936112fb2ad297e87b09d839055d4fd44d4cab0ca415de2ac82a7e0f299392726cef1367e8a577ca636bd)
(k 6 9 0x42c9f0998589925e8b7dc8413f9bd25fa8387e98b3f46df7171ee3de920fd55bde52b31fa13f4ce92fd7d84f957278389985897a4c7b2ac85d4c9daa626e5e5055355d25eebd))))
(br 128
(br 68
(br 94
(k 7 11 0x63a369f1fe399d431d1b4fbd4489fa45a944e85b107218dc142dc5b88f7ea2c3fd16c7529271163996e319fb1b24685b1d4efb0ef438ef49a1621677c6c415de9d24614c9385b1d3e970b316e47d4cae8581f66590add1622d8e3fc94c9c91a16c70ae85c6d4e49c8590b48ddf1b07b91a2e2735f07b9cc8e16c74d8870fd63c2d2eb5)
(br 90
(k 7 10 0xff0fd90851ce4fd40c5c3f50215f0b8d890c6dfeb3242409fe4ed1742d198dbbc7784798cb38b85396677c85fe3bd270de1c50e4d93f2bcff3dc86464c4810c68b896d0d0f2185b1c57c52bfc0c68f3fd4afb90852ccc3190622d4b1b236af77adc21d4644ca314e714590b45c42d2f0946d661661ed4e4dc5cff14e4d92f0b6389dc7d1749c5b90ea5a82206728cc6dded5)
(k 7 10 0x8d3f50317216c724620e16ef08d1de63a42a58c87a94b2922e242a577c6cc791891bbd2146e0a9f04854a8377841c860a46c23c8d9bcff52c844e8a2a868b2763657bbdf6b71ea6a848c6c8d9ff21528af02be172152c6e0a14620a9f57c6d1a246ef42d2eb3)))
(br 144
(k 7 11 0x2ccbd44cef4a52d21694a5aab16e558ab918d594ad45b885b1d561954a2ad6a1172dccaa534bec5d96612eb55e96e48c4bd3420ca21ccbc7b2362b2b525d8f0b0ca638c74b8b723cff419a54a4f8c718e7b1662be99a958f0b27d5719)
(br 94
(k 7 10 0x4fca5df1b216948a52ccb441e4e4b5418d8fd49e52ab3ec247272471b2c8fd46c9f9238d9fa9696652b51134795625c9d1264fb1ca0907a993eab9392309f91bbc2dc875a92e5593f3f05da949d418a51b4b30cf075589f4bd4e3719)
(k 7 11 0x4651311a5a92948d4155841adc9f11a228b5494b2ab8cc6c94a327d9231765bbec529aa40ad4ab938559662353f2305da94ab36bee37172167d8a55a85f27d0713e2735d27cf30b55818b1718aff7d96aa527c114d527e4e4d8206bb3985842c9f36d4c858a0ad4f522d7632ab8db1c8c81be2efb4654a3ed6e13e970e22cc65662956aef))))
(br 132
(br 90
(br 98
(k 6 9 0x47c5c1ee7e42e620ff5dcae462acff17651c5e0e950ff0e651cbd0b9089bcbd0b9892eef1de839568b9fe4c439a5e160fe713fc4bc2e46c7)
(br 122
(k 5 6 0xbd156f716f17057a062e5ec2c8b9333dc7b95e5e26e8dcc616ef)
(k 7 12 0xd5054cf6bb4cdab170da4bbbc50dfe1ee5e2ad1707b41bfea61ec97858d52167b45e46c718e408999ff2f42ca995350d1b8b9fe85cf64248c899ee50ddf2f0999bd37458b71ed5e5198f1711b5e92d48c39dac6315f5563c2e62890f6838ef4851212f3da47131560e32363c1e921575345d2324648caf2f25e8ba467b0af55a3615f173be6e48c3da6e7363c2e6295)))
(k 7 11 0x6a98ac71de485feb7242639eabd03fbbc6d2f4c7988b72ec485127aabc46646c737898bbc7f9deb71763f98ebd41c14628713bcc518e908e319978bd918ef23e0e3195db1c205eabd85a5c1047d113908257233ec8546c54f8f7246af28d2a07b42e0a2746d6ac641ed0b10b989e64641c85cc65a9510b98a468381ce3f0b4bb158eab))
(k 7 11 0x2f4c73d42dc9f5e956266ab0e32363c1c5e857c8d2525ac563c2c2d44958f2d8581fcaf37a545d9169fb142d67ef510b4a91722e91d3d3f62b1df7211230b53158f198585b98e1471731e629518ec517b197d85e8c52362efb7ac6c25c4a9eab597a160f685ad452a3e9faac8596a41e5a42df69506f538a992fa19ed6a1ec7355b158ef7)))))))
(br 125
(br 81
(br 85
(br 124
(br 135
(k 7 10 0x1a2b71113eaa42a4fa42932c52669aa42969c4548549627d1524e9c5ea13a71265a22a4992158a3126a2bf119582be235f998853d44867f113fd17a19cc2448113a969c5ea25b4349e02057389622be714e9dc9685757d3af52bda22653f2bd8b39)
(k 6 8 0x62c449c85dbd687173fc5f95e172930811c672f57f888ae449b445cc667f152723150a4e4932f85cb54202858bce51e26a9310245ce2f55f83eb450712383895314d18bce55f27))
(br 84
(br 88
(k 6 11 0x7122a7d3440da38cfd0ec502ac54e262a4c3462a22a711f65a41d158d88d840a5c5124caa711f4439266d9f9dc3e888c1c23cab15388919c4919f4bef5)
(k 7 11 0x4652124c95a7e2558f11095344ee509493453f49c5492a2a3fd0f24b3f49914284d19a868a22f563a3462a02315a246490a54c520e8ab466a242c510ed12558e21c6297238cac62c84c7888c55088aa3d0f242ff49c74508a18c81b47548e561d67eb93d622d5))
(br 104
(k 7 12 0x13522a4566a938912956f410e26393a4d4c74ac74b110531542284af9a87115e9d23491638a12bc5095f1b13a57ce443d8b1158c6448471b6a5621e8dcd49a98f190aafd091c857e0ee719fb14f617662a844d61ef546893a42bf14a4ee0f0f12aaf8e82225f9f95f0523690bd42428897e7e87b1562992c2588589f4713f42057e1c4b19fc552620482a648eaee950fa40cd48cac55eb9)
(k 7 12 0xa127e7fa6450b244c8f51c46aa85925dc49cd5724049914228562c90932be3a2bd62b940c5c1ed1d4c9254e45bcc5111fa88cac7ea37355c887a37254751523610b276ac5c45d0f6a838a84f58dcd422f25938855bc85929523211ac509d45d3b879551eabb7f841a143fd0a17d3a779f862cfc832355f19588578e319242c524a0e3216281c4f6c54748d4ac4532404429c458bd4214f538a5592c7))))
(br 91
(br 92
(k 7 11 0x52c57b24a5afc98a224c5115f9921273144656951118a8694460ea91390ea3dcc55e2565aef11622a7d22296a5496a257e21c22eaf8aa4c8aac4912221ee721fc96a367ba6a5422f2d498a6a2ca6bbd1757a24cad11175f95e2bd118794d29b172bd118a88bd544ca2f6b093c569a4ca2ed118e5af9)
(br 106
(k 6 8 0xa4a2446d12ef2368cac44c501448808f546e63174ab2424cb144aa498a027a8f5255923d55217f1320317454969ea80c3d12f9)
(br 127
(k 7 12 0x46cef8aaa4528929124b52aa554c84484955284bd652169a0cb4d4ac8453636ef448ef525174ed53011158b842a243186344cf68aa5642c909d8789d2332142889d5d1543d264ad15485ea1944191718ce2f54044ca545556ba6a2e31a265af9)
(k 7 10 0x1162262e1a4b1225df01090c05124551722f214ab241f4652263210e8bd16027a87aa6264c5d2af90c9449172648bb255e22f31113012427ab252a4051125ef5548a925f19121589212551254c05de2bc57cbcef414889ea9920a8d111a694d8c8a0a5e58d3442c5e7222e77cb497a0a8babc56e2ef544995a31b))))
(br 73
(br 127
(k 7 10 0x3557258bbc314b19f8b18aaa458a2f010c62fcc52c4e64652d4485ccd5196a9352025fd0e723d420572d58abe4255f23bd424f5195f8f92a29f94292aa58a3149faa4ab93a4167eef0779967f390b2cfdde54c956321)
(br 139
(k 7 13 0x3447caec7790268ac420532226020c557a245fa65a2548d12bcc5296bf7c9013e450d24f50812251aaf64d1488868ce51115f31b29318e93f43eee3e49c9fad1a589c95e815892524f3121f11153195087ea72431159c9fb4b2969a9027c8969c49d68d157e3f51524e7e9398aa04953e592b9)
(br 151
(k 7 11 0xd1162ef2a418d6254c3c15e8915e99688bf2bcc57c9534511968913038a05ea4ac3c68c65f23e450ac5de9d089549de2548c9194064ebf7cb5426af9346263460a2c632444465a34b4d5fa26a4d52af92a61eb9)
(k 7 11 0x13f2bc689524fdf28f11568880c3df29d093be57ed52224462a4fd5224e9fbf4939113f67f156888cc9c465aa95c3df2b905cc4552688a9908b90bf7cb564e17e4698ad12a4345f34501950538b44a98aae4192b9265f254b567e1f268abc0d1329424ec567eb127e93ae48a91558b55df23))))
(br 127
(br 144
(k 7 10 0x77a2462a72f916a6285f98b6131cc6a9176458bf2d51d17e5a9a552464c53d5f2990b58c8a154b244fd527788c953238d8a4a77199c93f60c52854d967f3b928929fc48c9cced8f191f2c52b8f504c9c4a763c647f0449331b63b1450bbcf6b1)
(k 7 13 0x2e563171ea9284e62af546b1c12a50d24f58aaa4236872ec10e3da85aab91578dac5de22a5cb249d81a4929de7f3b8a8f58d9171328b9ec4566b3b96ac58e20e91c6c184a16a93b0fb2d3d56315064cfec246c50b566a504d56398d53190c69d8a6cb58e8b896b1d1725a50bbe37010d58ca722fcc52c4ee405193150a14e6a963197a84cbd4b92c4589ab1917e5c96343968811124b572d53d62af9))
(br 67
(br 139
(k 7 10 0x142c91114056a5c9934527e324b12ed1e0e232aee1ec70c9508204fe54cfd7246501173117e896943193e42c4ca3e9422a573114061ed50f52e66218aa13d642484812a6023147a98a991ea62aa462ae6231b)
(br 145
(k 6 12 0x3441a4f558aa4ef1191a4f52856264cfc9d029d533f88d149fa22c708f4fcb95489fac4b96892d1a25cc458e77c5497858d3e42464a123253bd67e405194848ca233f6388ca85df1b)
(br 157
(k 7 12 0xf9295635705aaa5633f47c8427f215ad14143198a9f2d51119f9a23e4d11f268cfe2ab9115999190d599c567ec71025c9192e5aa4649d3149fae5f226a4d53ab122a32ae5a22233311999ab6b11fa88ae58f0f)
(k 7 12 0x474284a96ac642e67e68c44ab8464f52d4a15898e7e344bb4e8a72ee8b211aa5c8d52e4559994e354b99689d3d419602bb314b97c84eac44eaecb968c3c5a99248431642a504896253c65eb3f54854c05194b5df1b))))
(br 61
(br 139
(k 7 12 0x15e4ea361faaf63a245f8bf63be43bd122868cb1d7ed1093a42bf2d5024e84aad6362bc2bc5768a22bf6389885568abc87c44204951c622b5232a15ca645092f1df396897211b3f11146c3c2258a05b9ca9d1aaf6389cabcb90c59c9724491ac70ca4c462c8542ef15e2f97277b4636b120240519509110fd44c044c501449314b4f54cbe57e1427f31c50bbd620ca5fc442fcc6254fe77a8572d5)
(k 7 12 0x111172d59fbe4578b99f8af8db44192a79f890a15111724ccb57e56c2367ea757b1c57a42172d593899142b98dbbc689f2345323e592224d11a2b14e85784aad4c54c96229c9564c844649958bbc2253946444c147793a414c53d4ae9958b4636142ef3e42bb444d50f7cb249691b7790568ac5732f))
(br 106
(k 6 11 0xa14442365b24e7eafd130104099496a55761ea995fbe4232a19aae45ca322256a1128150ac4809fa8a82e4893f97f274fc80c3e761630123731509513e458cc50f46deac9)
(k 7 10 0x34488aa45fbe42fd029920222692509eac926a6492d28562b92428e9f21124288996afd4a214f56489cbe4449257ab24d118a3894f11469211211eb1547d4490a321950a236223e4893248d7acfc4791b2d58b1c5487a942d10c746c45326493d4d51524a4962b3113256ca744c849095b2e5a32d0816493218a8926642f5068b16724c97254c45631b))))))))
(br 73
(br 126
(br 104
(k 7 11 0x8c8974caec2551ebf2a422b332ed1eb7152b905fc9d165445cc55764b88b25e7eab24e14c7b08932ade6e0cb3726ab99788ea428925c4488541428a55325ccc6a623a8acdc8accc89a328ecedde505530a92e62a1ee2615632a3e433b1025ccbe7e22515172558f22e4c532cfe2eaf)
(br 92
(k 7 12 0x80c9c1ee320aab99ee02466229acfc33d560ce6557a043da222ad0b446569519e45c4b99f1d809151422bd022bd13139884bd2ea722aa120a8a850d25aa8b8cbbc6791227f2b8886acfc4698a6ab3d158caa49d89722c97abe2625c8b24eaf8591327e8bc96024c437a547b9319fc1495c56221173b45c25e4b530979293182cbe32bd)
(br 100
(k 6 10 0x2dc4fccf45aac2ae3222e021cc405198799c45632f722d42bd2021ab191566aa862a4650167aa48c921205122a44290244af49da2e44bbe02af)
(k 7 10 0xd53bc0a53cd0556bd2422ee2e4141ce7e4661e465ee795e8509214fd8a8b12b5592b3c8bb2fd42951424c52abd4cc442ac818b9de5e8bf1e46ac65422dc25e7e4dd16bd17a2f4818b88ca3b3b45ddeaf44c04558c59f85058a51578578ab2867ec5888a9bdcaf22a9f9424fd8aab356321de791565b99e8b0898b93b45ddeaf24a88a2e9787519ec54088babd1e2334155cfe02a9))))
(br 106
(k 7 12 0x21ec91731122a4cc112b14bcfd270b14b99e1631533e56097ccd2eb92c67f0f8c85c9630f097b0a3252450d8519678f558cfe22a91018789d92f2743cf75893116e67c550124e99933459274cd0f33d53195cbbc1172f988ab808892e42eea2f513255cc455c06162e4bb06d91aacb78c8a90b7549c4245764b902458b0ccd52b98a852afc8092abb12a4892d5493ab70556672d54ae61ef9)
(br 91
(br 135
(k 7 12 0x90b2433c898bc0448857d042255f216483c95eb9888b9172cf10a57a2602bd095c65214462a22280a5489256b967aa4648af5c8b920223e424869aaf449192e62aef172324915590123245e028f20258bfc4e48621576ab3c81fd32549628f0a99a90a58bfc2a491a9976ab152b99688a9c5012e42a4e2f52927aa4280a553a1b4952f48085cd4e23171538b8b9a6bbd5ef9)
(br 147
(k 7 9 0x8f90abc2f6322c642242af68d341928b9082bd16b98b8c915eb95e93715eab15eb968cc48c96245c4ad3490a2f25649194c572504b1156588b15cd35a31514d264fe57857aac988b968a274d858a797f45149a2ce44e9565cd362e1ea9d08945ae65ef9)
(k 7 10 0x3fc679f32d0c94aa744e9563e489345fe8b15619489898c92a48bbe489478589171626d44994ab68abc689622ad326782ad2a7a98a992c5f2bb0d12e5de2e51606568a2c909724e49cae5a317a587cac47f9221fe7958b45761deb10ff3cb441fe79689524e9fc3e4d17f89d77a2c449a22c447b449ca9ab977abe6715)))
(br 136
(br 123
(k 6 10 0x2e458a160f28f2c6321368ccbc979628ccfc85a33534c9252844fd1ef55491942c8c9528f5caf448ce62ecbf2c43d932af4087126d192a51e48c9745572d1)
(br 135
(k 7 12 0x3cac4b91ea4c98a5cabc3c8af10b95aecc54c9151ed2b5ca543d562858792c4ab8c8b115e9b073929eb0b4653249458c55192a70b5caf42ad36858af40a920c6ab204b18083caac0e30b3cac4af7a87aac438871529eaab8c8af15657ac44b8fe398ab33a658a42c399c457a04955cbe4628972bd560f29527e3c9c4e622a52cb53f2bd1ea9)
(k 7 11 0x3e48bae43f81fd72afa1cfc5c9522a42e4fe54c5d5e079abcac5891a3fcfd175da3c2652e0d155a5e5a265162ac509627f0b17c845aad32c50c54b95647aa67e11e6918af918a4a942828a14590518a97968b11627f25e7cb167e995d88f18ab10d2d11ea42c9b4a89b68a642828f68aa55f21)))
(br 76
(br 146
(k 6 9 0x26287b240dab177825d6271315520da4e8915cbdc25c509cd2da98977fc3d7b1913f25ce612e57cbc5792f0b5483bd5e7b33d921cc36aecaf13a0e33f7fa5d6321)
(k 7 12 0x131262f90af89b448c9ea4cc91515a29d1f22f6322466212e49245a2b90bd2e42bcbb2e646d1828a9142689b45e9a29d2e632f70c52f6322e462ac42e4c58ea33617cc3c7a98a3d47aac4c53991928431b14d10e72d0548735ec65ff3f1a29d4b87fafd16142294e23fddf191fe4eb44c55d8c94149525a82bd42fd1f193455f21))
(k 7 10 0x7920a1ccf70abb3deebb77c645d95e1fcf72ecaf77822aef3cc657ab10fe8792a1ef1918d7ab90b9679179391587848ccaef1debd57b249387fa2f15162a587877c8ccf7b9151199faac40af49194a8ac5d5ea9))))))
(br 65
(br 91
(br 87
(k 7 10 0x97a5464af43f6424856264bbc1fcef448891133952b445899204944a549c88924a95a2505531b1152f5522864ee66ef14a3a97b5368a3c5e92141c90c548793993a66f9548289e487a66f92945054a22e2aa968aac4a8d11f244aa4889f243cfd68a56a620e44af4f907ea54a2224d23ab4516b9)
(br 69
(k 7 12 0x484991ea90be42562ad108f688cf5e91d465de1febd3e45c91e7fb447c9a2ef8a92f2ac9697a34623371399ea4a15244a9602272a568bfe43331a2908529127ac844154d52a227ab44404d1528a995d12bd9788c9194f513211a2f51124d52f5a8898088c832d36c2ad95b5367a8990af5fe265df1b236192bd3e5562f5723d4d13e434ae4fe202bd1eb213449697a7abe51f27)
(br 93
(k 6 11 0x8c932bd08cc6d7a58bbc48455c9ea249cce0559ab1199a5f0f49cf20913be8a6ad0c6a95733101254f587d4e5af90879e48d245563bc8dc1c7fbe532d1)
(k 7 14 0xbd3e44d91b52b443baa43462a4b5f2ef19e6a8d1216f91f2cf3b8992a42a48980972bd12d52b447a92f888224d19e9aa85244a996be6a6202d5778c9242a91217f92f1130f3fea6bd25e7f90f25e879febd25e87c4498bd6a6d114da99010aed1454a0aa697cc57aef8d99c2431525b075483bcb45cc9c354ee19f5396c3df24b477173271075493252c3da27f))))
(br 85
(br 99
(k 7 14 0x244a9122998897a5f1fa19cf7889273de0e4647ab2448c447c8f5274956495268c1c649223d552d5236838d13162299a79bc464b13444fe22993d8d18a8b10a9c94e27ac4499a5a9da224b535445ead1838852642450a13a77689eb070998cb55f30f0246b18c992858d8f93451983bfc4e91a2344fe324db250a325faaf)
(br 124
(k 6 9 0x48490abca791e23d5f330c590cfc344c58e8f53164215f338c885c04d112252c665b0f15e33cbb4cc4ce335387c1c0917acb496ae61ed5)
(br 104
(k 7 10 0x3d414a369c632bd2bc3d922879311edea9908aa3d762a47b578a2c6d3318a54c867e15ea511f1587c44399163fc8f5d90b4cd5e4ec4e5334d6335387c1c5d90f0873f8889fb154221e790e645ae57a1e4a94741167e83d4c54c2c509ed5efd)
(br 94
(k 7 13 0x1192a4549721b49889b80a14579ed920f2a1036aec5738a44a92c49f8f62b87b6487158a16331b17623254a3e362e4a9578b116a21d23192a67e1e4528912c67f192e4a987c442bd724cc54c3e220b15a93f48c6d2715f330574cea70f8cc1c3c9191158cd050b5491b49d072022842ba44858ccfc80abd922a71941d72fd)
(k 6 8 0x16a48e365da64c9111508cf4c91b13f50bf5928b1427a8fd57843dab1521e7b95f078c9272230f46c47abe42234b1354838c57e9aaa1125a09faaf11a6a8d523262bdcaf58c467ea9)))))
(br 103
(k 6 10 0x88a6516b514225532bb2bc3f480b556a40576ef23226719133210b9276330f92887c660e1e51908187a64b9888c91130109557ae5fabd21e14f0f5c83563241dea9d5d95ef9)
(br 127
(k 7 11 0x17a0a15ac65aa4645897b2590cfc4fdaa25ad57c97b0f04fe3226642f55485acb5de2d42250b0115248d3f8cc857b1b0893257a2f562232163195ec6d322d4a92c60e0718c91b465eaa920222b3b3d44bcb632b16ab1c809a21a258af6323bc14258c6e3277af51e2f445562d13e60e25ac721ebd344f91f21f32d25e45a848d87197af63248c46636bd6891b7ac85322650125a7abe5aabb)
(br 133
(k 7 10 0x1ed5ed102bcf6b187be41cc812e61ebd1927c97a344f95d8689f27b57c1c909a22030f2bcb95ebf45a9625e8bd408973e4bd3bd4e3bc97890cbe4683b44a2972889eaf91114091921e90b453abd5da6409d4b61ebb7c9012c5ded5)
(br 67
(k 7 10 0x1331def71f25e8ef7ba9c4b5117c92d16311688fd1f28c9a2995eaec53911344ef7b92e44454bf4d516a3e515588445eaf91117a9a31554a3d8f3b09faa49791e9faf4ef8d89923c88cfcd1132ef7b84fe2283be44cb4446d32bd5d8990274b18ca3cef8daf44fd3216ab1232455a2a947c458f23)
(br 61
(k 7 11 0x10f1625ec6cf70b1778fd484b927e48423d6b19a99df1b2a70f5ea9c18aa56889d29ca9a369b112fd5eabc3bd4e08f8caf527047c657b3f0b153bbd2e162ef7b9111eed1136bd11932636ef578445622331b5ea3c4644654e6923253af51f3f13b5897aef1ee46d1153abd8f23)
(k 6 11 0xef7bac4bd090af6367ba9c4c9aa122996881a258a1637193e49089148636995eaec222a74c89944483a3685589111721774f8cc6d075eb1c6897a3458eaf))))))))
(br 85
(br 57
(br 126
(br 87
(k 6 8 0x26295132405198ba8450b244092a5eae4243534b92a46932a90a92052e204859e52a284f612b1d42c3a9ed32d1)
(k 7 12 0x13380a42a9132c926687a7ed1192852723141dcbe3d99e954c9724546acfc6ab3d5222b0f0992629563cfda3111a2486667b8b922a83ccc32656f75f8a922b1722ad18789534468c64a90a96aa6ab907b90952c90d12b8d1484f6c59fa842a4bf0952843cb462b5fa083c9733125ea644501858a123243c21cfda2792024fd42c912b4d61e4c5359fae4f6bd))
(br 106
(k 6 8 0x5cc6c445723dd0f64a54509ea26687a863233c67a570f0cf5ccfe22a9152214f56484fd2aa988a02c713f4cd721731125699bd47a92a5ccb61ef9)
(br 131
(k 7 11 0xaf12a24a954295e2a44a922c77a89512ac798b242bc509c5522bc58a147163c645f95387a2e0e21c50b4aa658e3d443d627154c442558e3890b3fe663d43dabe364d51d1398e8f5256999c6235387b442ee564b59e9991d07988caea6f9)
(br 136
(br 76
(k 7 10 0x12b0b54a9727ac5c3695e234c52c67ed113f63bdca7885b455e679252a4278ae1f8f915e4667abec59fc8416ab10e28d2327b9f862b450b4b9174759e48442c7f2b2332d0ea4296d42d2a4ac8ccfd8a0f32b4ddeb534cc25a711f87940d0df30f)
(k 7 10 0xbd142465626d33c2c58a2863ca54b112a9187be45e98e136bd31d6223687c5c57c8442cf243e32bd508c51168babc2a72162cfc1e52ac728656ea685c3da22868c98b3f21612a255a30b466a624495a1c3df22873f17a68c6c33e8629b2b85c3d727b))
(k 6 9 0x27e2bd8f1919e2bc67aa6330f1628585791950cfcf72120207158af6322849519e9b6482e4f58bcc458c642c4ee57885254c5508bb7ac84254c5509214143da0a91c655e0b191c85317ab45331b)))))
(br 137
(br 69
(k 7 13 0x4cd6e214bd8dbfc938b799afc4cabc889316aa360b77c9a32746cda4445bb44f99986898a994944fd327c953111931b90854c448da4e2167f0115228593212669387b132579fb45fb650f21e6024c95245c8aa0246e62bd11b50c859217ac92a63217a57adc5f8a9578579fbf5a25d172908a3c6cd515e9fbf6023fcaf28f1b17a5790afd356322bc42cfe22b50fd8ca221537ec6454c457af7)
(br 93
(k 5 8 0x3f4526024c972950a12c632bd0975c88d2456e222974cb446a840b1622f9)
(k 7 11 0xeea93e4d11921354fd9e77549a31b08f2863223e2207b47c643dc457af70a95e890aa4d115254cb14ce32bd8d8a93445c9a2bd7e858bdccf0b18c952688f967cfe22971f213321b1a6668823d7a54b244797b1913264858a3d5321928a9095345322dc8f54c8622172952f49a8973788f35aa41ed324bb45fa3449fb3c2e57a242cf4fd5268d4e36af)))
(br 145
(br 49
(k 7 12 0x1f2689ab271aa88cfc096d3d3f4cc86228387a90af96aaec495014294f18b3f132bf88b1c1528f18ed5649253d42c692c70b183af6321c423d62bd054afce2c788bdc638b92029b46552688b1265193250a254d108c992cf33aa542242a91529cb45ea2148c9928f0a947d0447972649ec37848ae4a947ac57b1b)
(br 41
(k 7 14 0x67aa4d12f46a85c98b4f4fe222025c98b4f33d3f3d552445a222283ccc589525cc6d7a97047ac4b95e827e7d99a3d5213f47ccda2af092a8447bd6323562214111eb192c64858af23c8ccfd63115ebdc25c4cafcbd18a85388c93e50112ebd07b4cabcfa2f4852bd36c7)
(k 7 12 0x17a63c6423c58af4c78cbdc9f847c85334fd5e13f3898b215d87b638464f6bd13f3db1def1103d64ebb7c8f5222f75498ed50af638a92f41529537b1def07111193214a9191aa47a8423d626abd5524fc8f28425e429c952f56882a51eb911ec908fa988f588f7195e83daf58f1b)))
(br 153
(br 41
(br 124
(k 6 11 0xbd1019cabc23296c3ce25cc1ca79155c96243d3f6299e3148f2e5761ea8098a8525a316a6af9c58e45868cdc54c04454fa23ceab957c440e3498ca021bc8f0e30f7a972d5)
(br 104
(k 6 10 0x4fc9704bd4e1e5f9ff071721b48c879a4953150792a6925cc1cba1dc1e56252abe728f20e8e8578890f4444595f079d90f85845c46be7fa643fd16107296a68f1155ca2d5eb7)
(k 7 11 0x232a10cf3d4a531542990fa808fd50b244460e4459e2233f192908d5508d588b3d16404f50c5a9a7e3559f114b84551f1926a58a8280a233f1153ec855ea921658a023f47ac4442d4b015493f28285aa4a991e3ddfaa10f2428e2b18c91515f076488723c57e7e1b6a6af1077ba2c975caf4123538899212e83ac40bfa9c960ec94292123a4b61719037c2d5f62c453244464bd5aac7)))
(br 49
(br 69
(k 6 9 0x264b72428f11e638f92e4a9379c4689f26a8bf4c91ef506f838bf5b8c92e45c95cf947af49f9575f9114660e485326a864b3c64a220db4754e32f747a8450a0233d9223df285)
(k 7 12 0x8eb247a8838a541ea667a3e3219e8f88aa41528f888a511f078caf40957ca14eebb1226a87ca4412d38c1df29b4287d1f288a6c446ae8d8629e462a4a853fe0e774cb1c4fccf8893f7e8b933daa51ccf10aff8d95353d471625c9f26f1f2ff838549f2bd2e42f4d11f268d35211c6a62025ca32bd236d1a3ac51e97))
(br 71
(k 7 9 0x6f54934851f268952f52a6445f21bd62bd1194455216220e71a9c64466a7115ebdc7a90a3dd421925c95cf95ea2c4664e83a7e22a8cc84f908c993212a5fb3faf8f941c2e4d15b86b54c44368fa2e4d13ac66a6af)
(k 7 12 0xf9389eb0f455aa8711112a7ab558e6f10b4453223288b3c6794257c745f95f0b7e93f2fc88a32cf6aa2c5097a51c4ad4ca13d53219e9faa47ab1daa192bd42c6c21c5e98e6f648c708b38af6320e2c715254d7a0de71639e4a9cfe220b14b9114651671688d5136629114aa1425e1e717cc1c0d15797e950bf5e9c516b7))))
(br 161
(br 49
(br 93
(k 6 9 0x1a27ca64464b15e9a27ca443446abe51a10af94a9dc57d179f87a9fa90a64b92857e2e490a859e8b)
(br 99
(k 5 10 0x3460e71354851a299237470d5489322fd36430714c8912643e61e9bb18bf45c2c4c97aa7)
(k 7 12 0x29c4892acf2ba4090c3fd17346b6538fd44616678912b667a14469324a90b4d94e62c45f3631a23fc861febd5385c9929508f50a22a967c6c4544c62a90c46be242858b9fe3f4bd1f28bc454e2146a9f311678a29aa9ca3cbf17aa79391715248a72535155ad1c4462f3f14eff17247552428b93252150b3e368b)))
(k 7 11 0x474f917a68abc489114c936c727649d6e15f15af9fe8b14a2a4811025cb462a205117c8889ab153f4294f9b1899968d54ec3d8f0b1524088888f50aa6362355e48488a422a4b97ecfc3f60288952152c50c52ea86431b45b3c4c8bd3e50a2f4d13e522162689f29d1a243df28d3b86a97c485424c972af11148532688997c8fd5cafc485425c9f2cf45840c5c58af48388d36b442e69e122f59cbe51ebb))
(br 141
(k 7 11 0x25c98c5c9cc1cf7107549318c8a919c549a25ea5d1f4f054c84c99e83452ea932682444f5346721eb3912244532284b15ec647a97ac9a691983c3c1928cc84a95094f4f5194c49ec86221fab9324a9122428b547c657b3f2023250a40454b249a98a6ac6464c8542cf)
(k 7 13 0x2225dc5c88cfc8b97e45d7628e67a2cc79fbf464a220b99fc1e32f70389196acb5214967e0245eb2d7ca023d52d28632d53f45269a7ca7e1f33d9689712ef995c449f99e4bc96c625c4abe41a29788a64fd1f2d513248add770f)))))))
(br 93
(br 91
(k 6 9 0xcf25b213bc52af44784c6571b4a85ad4ca9a3d7a9908f57ac44e899479013166612d4a90f7ab54c623cc525626f912a1337ca3d3626d073fc9b9de99a3d32d1)
(br 103
(k 6 11 0x2943d5165e84d9e445dfab54aa641328f04cc85027f090cbc79408bd4ca6e221167fa645a9de1258dd4c1b6a699246695ea3e32a122a889110fe47a8446532af8b8a177ae44e8954c972f9)
(br 76
(br 145
(k 7 11 0x11731c49c58c6d7b1912a26c1bd1e8dac50b5e88ca9c9b4fcbf2331b63c4426c8f2e51914543c1c514da63c45ee232ff28a36922639be36d118e3d5aaf90a19f95e33885a849fb1502344a1b158e26d1e25ac50711f57b190e26293631b465e31426cded1085b698e16a715ec663721)
(br 127
(k 5 9 0x25ab550bbcc725e8daf4143198db447a92d97be42335318d42528588d1466371318d2e315f321)
(k 7 12 0x222952f4f90f9408f96a972631f2344bd31ccc529f246c83a3268dad431f353398a1484a53e62641cf91aa2e51b5087cd14469631b8891b355eb43111529f35331c5c888c79084e6563149563c454a444958ef25e8b5095eb90a17e826e7350bf52f2fb4450c866245caf4651118e5cb460e2e46ac4c8c92f8895350e5b0f485f30b)))
(k 7 11 0x850ef85818e228146e2e117197fa8463a0ef908f8c9193f4918918df197fa3d421494660e9d0ff47a85a223c68c1df2bd12e2e50e1f468a32a1428c711963af4919f3171078b8428e319236ef5ebfc31cbd1a27c8f95ea6e468747ac48884aa962e11ec75897227487a544460229dea910464c72d46ae5f2d5))))
(br 77
(br 145
(br 141
(k 7 13 0x638b52be023bd624444cabda3391624bcb1318264e6a11bc4798ccfa99110debd2bda240480af4af638b52bc428f616b514caf5df1911110e8bac492901888b11be32bd4785ac4458c65326a8808a99de8f26632bd2bd9ea91427a8639de7b11e4cb3d7a17a4cb3d5ec9)
(k 7 11 0x444346232110a4c831aa4494c6bd478995789977ccc83c9c4782c64a8f5e854a3dde13254a042c4c68f889054642650218d1f1168bdc3e60e3443dd1ea9152bd2665a83dd25ee9988b1c7c9de1f280c5cef9382d4c7014b511639eed5))
(br 153
(br 91
(k 6 10 0x8da44479e47ca7447818dde46d7a898091533c808718a838c659ebd6492d1922428932af5117c85e8f28f68a2c4a88ca4a80b257a11331455de11577a028f7c9a2af)
(br 103
(k 6 10 0x132444997cabc459ee4e925264718d8998888aa368b1faaf649f2bd17a0bda99cd322851108a8e67b9c63225f214464abd479aaa9)
(k 7 11 0x5e9a277bdc8ea1e88d1447a744aa0277c6c7c91b465ded508caf4d13bdee4045ec44f9a2a363bcf96a98c495115e93a1def747911638c7232ef6acec5e8a93e4bd31e0e2947c992bd4293141cf93bc22d7e3257a57a043e487a96222fcaf83b1d322a44057ec7162ef3e5ab0b)))
(br 57
(br 103
(k 5 8 0x648485931b4caf48890f0c71b21e4851940637535eaa4649f21f36b4c8f93d8c9242993f6a6af)
(k 7 11 0x3bc29e1e7b82669a7c94f0f0a722453a64c998c6ea6bd0b1236bd0fd1fca74cabea62c4a715253b1c4c992345314950129d631b318b511187ac43e563132a787901262998daf43f5122873754d1b5887cbbca74cabcf7170f9324889317eaf68a1fabd2225e95e99638b16a8bd17a0f6bd8a8997cc3c2643daf61ec71214c8d1192c73dabe860c92656a5e868a64c957bf40c72f62299a68bd7cc3ea70b))
(k 7 10 0x17aaf31c1a27cc9d16b70a12a4b10f6af8b9fc232bd3465ef713a13ad17b864a02b517ebd1015a8b58797e8763c2c4e8bd8d8a97b89d57b3c345ee45d0f23233d5268bdd1e3ddaa45c509925497acf8d88d94f171fa3e532133214b531153255fc2d8e16a4852d5fc5c33d024944454b1763c3c5a9622657a29d0719258cc62e3445eb242b853cbd173141d6e324a90a18c90154992bd67c6ea663))))
(br 91
(br 153
(br 49
(k 6 10 0x3251268bfc1bcc92d57a8f2222257a7cae43bd2117a17a8f3fe428980890a25f21f3614453968a943888394a7c99e5b0fa2d4e22d512bd47888c1c2f68288c544ae22cf3e5723e519445aaa9)
(br 41
(k 6 9 0x202bd1a46786b3be2ab90f933d7244b54479729911223c3fd7a898088f68a945c892c847cc04d2325013b8b92257a9d075112bd2651e26572af)
(br 33
(k 7 12 0xd58ac641527113a898c93111223ce3196483fe3689809532328095398a2572bd1122328da26022bd7264bbc34832a944bc9cbfd4ab54488f4c84a9129d14a8a99e8f548404ef4ea2429aff8991e9564c848087f9ab3d41d2a6289922a4e9febd4491917a895c8bd294caf908f8a88f3fd32264ff132b95f877a229ca94cad1)
(k 6 8 0xb93445e8b9195a2274ff90a243fe4268a94264bd85be4888b9578ef345213e53222b353e45797e7fc2d7a33))))
(br 137
(k 7 12 0x112fd45411321648c95aa3c535a21333120298a25fab91a27c9414650117a9096a29d12c9057cc442c068af947919404c910a5ebe53a17ebd1a2af0991a298bf55e51d2f2654d3f57a895c82d513012a42250af96ac9c324b94045ac657a17a896895e133213442d63290af5fe4bddf1b)
(k 7 10 0xa93462a8f2e4294d19d8d5172808a5909a33b3fc9c808a5688bd14ef57c853af5723e47ca948c9077aaa5aa484ef068dbc862f54eff0bd5c9922f552cf242329925a89910147a947a8a92e57aa797864bd452a0ebd7f885119405523fd922a572bd67d4e3663)))
(br 103
(br 153
(k 7 11 0x11112547c6552bd2367e8710718da841c542d58c8628e24aaa622b50991aaa1142718c8b094c628c72b11e389331988ae49091106347c6488c854204e9c4998ca22bd5c892c545c818c5538af51f191324951f210fd5c82d4c6714851f1154afc7c88112b1b2327cae532af)
(br 57
(k 7 9 0x2bc888af8bbf43d87e9ee6f2116a5c90a2e4a98885ca02fd2a57a1ed5f1b0fd548195722a56b112362251946dfabd538c9232256222369590a64649722e5327b57d0c1928cabdfa15e990a957bf6422e4a9242af1925c87e96aa9808a73f4998caf63753)
(k 7 10 0x2053321152fd46c54bdc23721509524c8995cabc8a85aa3cb9888b9285aa32511172bd7e88ca226aa84479aaa90a9a1ae5ee232a117aa917ab90b517226ab58cb55422e6221925c8fd54d84549923f573355ea9e3663)))
(br 87
(k 7 9 0xc920e8d8b989a641fb132b89524289112810d183b1c8b9f23f5a2b9266574cc2c3454a344c72e53226428532b98b9050fd90a645c9fabd0b91de7ea85331705c912fd5e87ea42a12427ea25330b399274dd11242265a2fd1f28d90122453912b9345fb2f05aae5214ca222428ca8488a64b97ec5e267b)
(br 95
(k 7 12 0x2644ce0ebd17207b4797245c5c92b0b63c4532b513342cd144499c660e2248f2e5fa11e5cbf59244485c84242fd18d278ba3c45d6a4adeeb93fd324447e82927b898b51fcc73193c5daaa11fa4447ca2307172fd5e868a7442cf97aa047cbfd32a9)
(br 99
(k 6 9 0x3f602890fd64a9c1c48f1fea75e8bd4cae42645ea3c6a94a2e4894c8994798e2e222993be16484b90c66ac05feb5)
(k 7 10 0x224f91fe2326347a84c51524483d91b43a8632232a10858ba260211b7fa2e63119a1a1c808f996a224644656b17509ed72d51fa245016a83dbf4d5509eac917264952464c92e4a90a932642ff318898b92a4c72f0c6ff8d90b2371912f8d9eeb92a62245c8f111a2972202892371989cbdfabd))))))))))))
(br 133
(br 89
(br 106
(br 135
(br 128
(k 7 10 0x2473d16247d133909525d7227a9527a97648b8a5d192768bce512485431b08945e7253643090aac65625551250a74235559788dab8f63e40fdf2931ed7224c0b2639ea35924648cc5c319195293b3dc8542af)
(br 80
(k 6 9 0x31b24549924e90657c94909724ad1b2bd53111553f8e62767b29a9dd5dde4d4ab98d2e4e83bd1a632944dd3b779ed5e2aa2ac3091263c0cd452c863719)
(k 7 11 0x1112bc4e55e8493af52244b49691b114a911929091394a8af46d1b117a83ba22222a5a5d26718caa4849253d4f9425022369590b244b4c94464a0839ac25ea2945d8bb84871224ce9323e0ce931ee767a9569d036dd5122ed5538a5e32b1152848f923f094087324c8c92b84a5d624b44bcae22b9)))
(br 141
(br 100
(k 7 11 0x262f526290abc988f511a42a844cd35ababe323bcff9698c3fcaabbd16095284ce5558eef13650abcf6106af23e77901485fe9731cec978a129dde284f5378a10c68d085509314051a6f57c5c12a63a1442a5e3eab)
(k 7 9 0x8fad455ac488a4a7aaa44b52e55888aa445a9caf1de975aae4779163bd2e1ed5e2e602888a990a845895212eb115e2be66152875aa866a2e42152eb1162a913b152879996aa1778972a421ce64b95e22caca9aaf52a864319))
(br 153
(br 132
(k 5 8 0x24caf29e5f95f311622ad2655cbf4be5a2e55f192421931757c044bd063252a19244c5e02f5)
(k 7 12 0x2a44292654c64c92840fea15c8b928592fd049a227ac655224d722143a956933d592464445315c992fd19244e332150a2c7c93b15654a4cf58c811a7f89c65429d055aa4b11dea18c88ca84c998919097928938caa49eb248994a25e634b89ea33573fa86432d11a26a90c654228519549722e49b26280a34a925e1fa4c97897c5cde55d0731a8592af))
(br 99
(k 6 9 0x80afc4b884a5b315f85ac2602892424864a7a8296934b956718caa49091984841e32712265a2131f55ac48c8af989011f498a564247c45d1b1912b0123e8bbd6120af9ec05fac9)
(k 7 11 0x4c4ef3e446501abc2498a3a4c63efd1265592f2af3d2ae55c0525269017ec843d51954891a328d2d57226b19233215088ca4c84a05012845486f18d4321648c926a8bae446572f9152409313a8c9202b58bc242a592117378f6c910255cc93dc4ca550c8696af1214057e2121b5218ca5d620889fe5a4655e8d2d47c9fa52e1296a5d72bb)))))
(br 91
(br 135
(br 57
(k 6 10 0x8332458a6c649115592d444f5548ab1eaa90f554cb5a28d192325195594d2348f97a889eaab1194957a7ab26362a6ab26e3d4909f345a1901464f5346a68320292901268f9aa9a33396a448ca029d)
(k 7 11 0xd1266a191a64bfc5492a406aa68ae44692a24c80a22955cc2454a12809191130152a746884a912538f548a0c44a32689944a922c98d83d52a1c526a91ea8c9a24647aa32c911942be6ea324bbc663691559014753a67))
(br 141
(k 7 11 0x22c689625488fa765e99d4b210bd3bd162429a94b1f3bcce9107568877dc4d139a34909222356222491235a2245730512540452c6448bd55222d7217254a2c444f5549168d0f57f82f9cc466a63a99e3e9168aac2ad0a2248d262917a853a2492a32989724c5ea915e87e94e892547a8ef47ea63bd1f9ea44ce4ec851febd1fe45dde373f516c9)
(k 6 7 0x42484ae48ba747e8b93fe5a126b91729584b2424a80aa53abf106979de2a4b9345564bcef2765e956ff6489d25a88aa47f8a925556c903fceeab54b457e8b)))
(br 126
(br 100
(k 7 10 0x1173e54115e8dc849591721495a37058488da1642a108b2bd022373b2be8246caf909572f42fd265ea2caba765ed04e22bd1b15e8dc8543252362855e12b49a5c47d265ea2cf7155958939ca6b091619abe4e2b90859292f4951f63842c7415f3346d0b3d17b258b92521426d0a31d129ead64301)
(br 92
(k 6 9 0x98a2d093dd0f21305142bd26a46c8fd5d1647d2e7b884cacd187aac4251b2bd425a898c2498abe0a12650c244051a50abe1e7b)
(k 7 12 0x8788b43c90abc5ac6c15ea55f8af5ab1d130111a5a843ea6b55e8810ff2052a0da33a060a9326e9882d6373133af45050f4aa0a4590aab50c248d95e2aca1848a1888ab1570946c2d54a43d1b5599e02a91220f62bccf0f4090f448bf98be43e55643c44afc7caad7a2bcf746d421264591f444a18daad52d1)))
(br 131
(br 123
(k 7 9 0x12550c64509065fb4448a2617b394ab245f956419114abe4565396893528463a2641b463212a89cc519649312352d325197ca1496a225e8a118ec913a5caf47e284b12f463972c93f8a11f2bd0a963c457e71)
(br 141
(k 7 11 0x1234b431c919288519d2a31ce231caf1c5722bc4aa4a851c662c90bd2be7218f392e65a82b4498a72272ff2be469692d0b957ce60a0f64d92ec764c041dca17f93e324a126ab93455e1625086f68c94638830de4fa35a301428688ab15643a5c6f9a8ab63c7c4b84bcd6ae21c974896a0de4bcec2c4eeab63bfce319)
(k 6 9 0x2e4297355cabc6899232572c71112232d3242ac21cfeb99ac6666345192e576464c9232691194c5922ada32d4458e71)))
(br 136
(br 61
(k 7 11 0xb913750972af16a578d15fb1c2c4d19ca12345720af31d4ad18cc6c4654226ea120c63afda24c452c65f2f715631c80a32425eaab5890950846b1c33aada24047b95ef91eb0940873424af5c854e73010a558943192e452b46370f)
(k 7 10 0x8dc3d57390bd8dc6487a7284825cabaeb1e32b12362ae12a11197ba1e3987ac3d02404f52c48d638c7232f7202425ea8cc3d56f921e07f3293124cb45fce44b50f0f9b939464539192627ace5ee8d638a1119529bc8ca7e36d1))
(br 100
(k 7 11 0x1313d45e8de4fbbc44c042bd7a45d3f6b0ab988c726e024e492c05317a86395f3b12e509bc9f26280aae7a4d08977858d844d9c47798f414864a2048915b9ac25ea2aea797a25ca19dbbe3227c4d99c50abc4d912468ff3be7a97136c78084ecbdb3bbc9dc7c9da424f57b4f45e6263)
(br 104
(k 6 8 0x13e8d0914860a18c6f2c49f50a245e91b3914209b6398d1a09263a94de2848314241bdc1850650abd3f19)
(k 7 12 0x9cc94a11de4b66289077984c65d87120c9d29d565749da0a55c854a25cef14219d061b52f6b09aa42714b942bb242a558c648290513e971765293eb527aab23496a0a46ac67257420cab52c845daf490a84778ab63a42b18c8a125c9f09d90a94318635a92ebd31d13010970c6b55e917414632ad42405192333541414f3587bd56309))))))))
(br 73
(br 106
(br 124
(br 85
(k 6 10 0x1112c26125a64cc42bc63c7e420ce25e9e399c61f1924e888c749d0f3880ce8329c8238c3d22f511f18f0f48c04459190911c52f1f21e1cc88a5e3e578feae2ec2ac3e861cc8b2bd6eb9)
(k 7 12 0xb901e4e244c658ea90fa4a8a9a0572af03d502af2e61e242a98c8812e57f4d03794f195487d0818797e955784b4c97ba9c1fa5eaf5c98c54839916a75c87d17e9511a205928c87b5fae55e750548f2b72e61e18ea912eb98c8b95fa1c232bb418bb2e52e10f8ca941f4f6af2e57e99))
(br 119
(k 7 10 0x54943210b115e6916e79224b987c042a4b113254c855e2c58e242a92e4a12ae3d890ced4a8a8790f2af29e4ad1363a6ac61f1918e1947d579011125ca32808a190a5c589328090190c8e1e48c7a97257cc5eec9)
(k 7 10 0x1eb0921e2c4a14b9572bc4d8ac644445fcc57242499cc5923dc2e61225ca12c6322e6230f54cac5085fa85923252a254a112e50c655321048d2a7aaa6220ab58bd6121567129c43c38a5d4e2ae9744ac402aa9d2eb144aa6322ac1b556b121e5fa260226280abc7a92aa924e50e1e26280a26be12f98a2676b113950e621c62a4baad92c7)))
(br 91
(br 135
(br 124
(k 7 12 0x174b12fc589e42252a254f554944991727a86b4a848bd4578e71936aac80a3246439c45397aaf40f2652ec733692a1e49d2e4bb2327a972735e821c794a97244aa43c8792acce3d4e66d35cac588c58c9ea2ea90a729509d4d90abd80c5c4e87aa334b55901274b93f87a98a7125a84ae496945314f30139976770809e4e629aa2c053a32572ef)
(k 6 8 0x3bd7ab917a256a921280af5fe2f4809415497ab957846aa440592bd39a24648f5222b95e9211eb171632b548b12e5df15))
(br 87
(k 7 10 0x4549d22ab90224ef3ca7d623f515689310894fcd4ef2f47ea2ad15cc14328bd3e8ef1fb37449173bcf91f222662bd5cb24265a21731717254b462a0daf53144c8f2952e43eb443ea2c17a8a9469a404d19cc5df2ab)
(k 7 11 0x17a4dcf977b242e4d1405f2ab137988ab274d1262b98aafc2e62a12a5cc548bbe5920bd5cc557e7f0b91125cb253e324f93447caac9d0997e93eb95f8c92c4255923e57e9d109444d18a82657e952f4d1989f2b93fc9c09977bfd06162ef3460a12b7cbfd56bb)))
(br 126
(br 100
(k 6 8 0x202bd2e44062e5eabc80b1c38912508bd31e0231c92a6abd5ca5c6394212240cad731502c2ab9a9c572f9)
(br 130
(k 5 8 0x4c42f662a10af132c70999398e57af662b912144a2a31caf2249b95663a644cae662d1)
(br 135
(k 6 10 0x31c4c8c5549155ccac315411733d95c242bd0244895a827120453a729e8ca2ae57116290927a9ac7d72f921224e92d4d8e284b9172639374f54557a2454a962f01)
(k 7 10 0x6888ba5612bb2568bae43c901132d1459117b93584af44c612314bd4ae2219d1731e0219caf15f15688629a2c7172959a2ff06768abdf2344848c57c8c73e5a2ff0ce548a968abe82ab15e0515057ac78093112b31e62f909563c45324043d8ab9892f0950844abcff15eab1151ed2a448f90db314cb1da222ca117a3e5314aa643c88b254bd508c7344bd579ed72bf))))
(br 136
(br 61
(k 7 10 0x2c4f90af3c8790797ac2542bd0bf7bb442c4997c9a229c9721ea15e9cc5e884a8576578bb2bc7cbdd7e3e4264792123ca86a6bd87a04578bf2f44b97ef993857be43c95ebd87ae41322658a265732f4b9193d5012542652e3c95eb98787bb4457ae424e87a54f2254b91c65a0e30f8ca657ec7)
(br 76
(k 7 12 0x1eaf917aa118a5ea5c1e61e2a6bd5f8345214ae4687aec48cfe4592ebf50a04314958790f12b4ac8e424b457c8c91c85a22bc8b424f70a22b87f230959e5eb0f26268cb45361f197caac50857916bf0aa975e84acb5a217f31465f2b924a4952a10f52c6452b4448d198f8a787b1487a622bca1c3c84c7e469555897a86953e44b4793892d1e52aa55f8bf4644ace24654ec52e52ec7)
(k 6 8 0x2f4c70794657a3d5193158eb12322957e0f752afd8ed10bd27d623984aabd0211a9b23287a9d8e2c44858f1f119ababc639ea18c33b1e0231c6318a418fd620ce57b143395e9540c3d56f9)))
(br 151
(br 99
(k 7 10 0xc52e41b61290c6498b44688d129b0943e3279096c8509628b14484ae0b0925af95c8891c44f65a84a9c0e65d18d7a7cae6329712a14a8923271315f215e1c53b21689193e4828aa84cc4d15cafc2a2b984a32909093dcaf07184ae662c9)
(k 7 12 0x17b3124b211ea968f58797ef9117579762128c9f268cacef7ba1f370bf388fa2fda29d1ee232a9484f923290af61e1f2116a190a5d7e4247797b1921e6292af9242d15dbfc4c62e26a82c244bc65315e9de68887afc62a5df2b9))
(k 7 10 0x5c5612e4911c42a6567787d2e47163c8cd117a778c72f4a94b838aa54a4ac4ba56bd20ac713a48d8eef0ff31d57918c752b45ef19172274b95e85cafd8e176911fcc7156639b49b95667688639421ed7ed17bcc45fa0a6490528457b24bf1770f3d85da0c63afc68aaca1528ef31c6392d46552c50ee82a327108b7fa852f21))))))
(br 93
(br 124
(br 85
(k 7 12 0x26295c9c90a5642890d4d2b91a334f123a78a79ee028c82e4848f295a99ee563450112af512b2d1eb09a1c3c629726882e6130f958bf98bf44c52a49c879c5ea21f0109520e1ef548898cb49692a43d1b11232234f6af5cb547a887c6453e4ef5419314a8954c8f52347aa642be4e96a1e9568adc2e49529699a0d5e49c63cb57f07)
(br 95
(k 6 8 0xaf0c5254f7110635790f9d93a44441cc6af4a840a5572d524296838b1cb98880c7316aa54b957841a75ea99)
(k 7 12 0x1072647ab544c9074adaab918e5c91a1c4bd2c4b91fe57a360e18ec52e4968a2ae45cb1e22579ea8d4c8633d411a63afa542226346831a355eb915e5c818d1aa720dea996ac8c31cb98384d98a5c906f74c890a5a835b8b96ac6426ca76382be028131cb93d9fa111468f32b106314b988c64f54c8af1e45392a41bfc1dc95809ea9d5b848bd45793b010f22be027aa5457ae5ab0f)))
(br 104
(br 76
(br 145
(k 6 11 0x15c6717c55cf58d90f889bc97a6e7f88dc648dc86ce4f24a585565c829cb98ccbc9cc3ca186d4dabe36242a13d5fe631fe5fa4212d558631cc7a9ed1a3cce61f2b25a4bc496870f0f64dafe22c7)
(k 7 11 0xbf153244c78cc6c5097e82bf4464ff509562acc75fa0b210c729e0a0e737509564ad7e18f052ac25f377e8fd8da843f4f789afc3f5219797e77a0cf62e45ea0a8315eab07bbf66e8da8497a4254d2b9c87b7bafcbf31119468ff5083d916af5585f1fcff4182e55efd31d7f07))
(k 7 12 0x4c45e8bd8cc8c9598e5ea4629a1e57aa122a0b9a1a56a7c8e1eab3dc442bc9122257ae556fd119508418fea15888cbfc4452d4a8f54e942bf0f6af55c1c3fcf28284891aa711b8aa6e3213943cf29508ace5195e88b4ad537aa4556b7))
(br 92
(k 6 10 0xfd21f1126243e22d5087a12b588896cc44be630950a648ca5a5088157a2a4bcaf04aaacbf57b56622fc1dd56af83c5c4b88c97e25c97a1eb52fe57114cb1c509194ba62ef)
(br 76
(br 136
(k 7 9 0x2473712387aac5f91648cb52ae564b64b210a11cd23958a14b43f95f234641e64a8c9eb0fa9af496a1e5f87b84dae97aa517eb58c881097878971ec815fd4c92c858a41d372ac5aa5f2307b1ce570f08728ea1aa67b91afd2ac7)
(k 7 11 0x23677a8425f1b14a44d2eff90820c974bdfe4ccb525b4d8da85de06f55a158e236831234bd077f92154c39bbe36a15ec642f63217e952f421632ef50850bbdea3148da8477bd52e4ac509eabd31e460bf6aa545fabc95a5e4bd172325abbe36a112a46ddef51061ed2a4bc5a9df1b50af66309))
(br 88
(k 5 7 0x4044dabc84a8425ca18891983af43550755b1c4b90929b194184c48ca96767aa0d6eef)
(k 7 11 0xd52dcab20a414aba6a6283a2c9891952a0e7ac5c42883bd511558ab2d50f6ab1c106a55bbbc0e23d96f535287b4b831a6d6a2dc7b41c7f8be7d20d5648ca9c4452add078caf446e2e7792188818e9aef8c9114644c6421234ac862245d317ec25563d47f95646d113dc6495a2a5a8aec3dea53453cf7317ec257aa1))))))
(br 85
(br 131
(br 99
(k 7 12 0x344c93dc888c97a871989a222e03272024c50164892abc0bb354c4e280c7e331b1018f95e7b9cc8c89ca3271688d1405fa19296c05198dd0c4057e254aac9492c05923e4d14065a2143e90a4cabc8a97abf8cccc649250af93c05361a2f90ff2bcbd92c644b64f013e888cb51f3fc8886f93afce223f313444e64f0115293c452b23)
(br 123
(k 6 10 0x3d6629f142578b124a89a853f1912d1733964850b257f2b0e25c8b9889530912866b138caf415f2344457cc52a0855793d1024c8e34588c8d8a046b555f310af6acb57226b2310a38cce32f9)
(br 141
(k 7 13 0x7a8b94c53ec908b18d224555e22c637f8b109926ae42657257a853f190c99889f808b11fe710ff33a84268c6b90b157d4e32bd0b915f316486499c9f27299abe031723e4f90501bc9f5cd0d5348a66132b9abc65162a71f272bd339574ccfd20a918b98ca655ed1)
(k 7 10 0x3e43e5fe22a2b3113465a8cafd173306aa863255c45ccda28b880942c9415faaf1525e889a46969bdf225b1112a89be4215f30125ab94f91f4d4bd4450113589a6617c6d3f505a9b4498a5af9459114c45c8899fab998cd42a4955b837a4682d4d32d126a0928398a5a4c4ab8d14c6a6630fa4c90a9f91be55f27))))
(br 91
(br 87
(k 6 9 0x11390a542757ac912a5eae4283214a91945d218aaa41f4c540446ae4e61850606145d944693273296ab9dd1989be414aa9458549f23cc4c52a2a185f2834a8459b43ba94998fd89be532d1)
(k 7 15 0x5497a6884891f98a2ad139c6c938a93454a3f539535137c8bd345151317ebe47c85da6c4c2a49aae4d18accd7e3451517268a02f9232296421071968c6dfe8b0950915eae49292d8c9eaa9122d18a841aa40ee8354b454a1545b2324b603330f5345192027aa32968c4969eb39a9a0c4ac773563e9697a8898a11b091232d5c8a926471245ea17b5317b1713a77808889ea96a34910ee4b5ea99689cdf30f))
(br 106
(br 124
(k 7 10 0x711ce1f1909b8fc0414f0f48bd422cee43deabf1574a83dbd490a62954cabc7a83ec053a0e2988a787bd5224cc0ce6398aaf273dc7aa030f4ab24545194c65a22ca7a5cf71224b4e64bc3e22026d0ce70f25e3e13226257469ed5eb9)
(k 7 11 0x1925c93350afc133315c91950abc08350d1357c65421f42be264962aa164c84243314c82be62995f857cc498cad724253123717485929516112f2b0919c562f584848c975cc3e2248c50c551709787cae320a525cef1925a4b5239e9929515e2be46a190aa464a22193214464a264b112ac998858c248489198b25ea13a4cb244c89953ac438aa63221e1e63e7aa4447d364b93a4ab2602c7))
(br 126
(br 124
(k 7 11 0x33abc5862247ce247d210af9b833cae1f114089bc4532c52222fd2b47ce243caf3dae41334598f370c539c3e2222c339172b5e84cb1c4c8a68b26a50e72678f889a547b2ae89a655ed1020682c5888a1cdcbd4f97e49d3757a3f31)
(k 7 13 0x28446cafa0c948d95ec500e74d87cac62b1d3219ca106795b15531118a0a2af3166208b5f95e4157b3150c2445cbd848c73c82f6a71b2361dcaf2f4cea554c042f602242a18ab242bcbf9890913e5f95f319a9018b887d0c98a225f9114261e7b95ae457844c39d4e3e31caf3d9e4b9088a3ebf1433745a3647d8e0eb370f70557a66621314e57a579e457aa443caf3dae62ad1))
(br 136
(br 61
(br 135
(k 7 9 0x1325ccac808918c8a184884857a9a84f225d535caf4256a6588954cb1c8c825c73a9cb41e67aa1a9f238092b0993393463256504576a73d51646797abe4a1895454f257840cad2d454e61f25c8f54c9cc256022836992826ed3414e5ea791364cabe46d1)
(k 7 14 0x3e4d1242688b944c5c8b92427cb16268b93862a32f97b828f5d54e02912647aa324ca9c484f9205624b48d9f3194cb144ca544c8794ab458e9f121899ee344a184abdd2791a658ebf1ea51572638a14964224ef50f5589f446562c511393ae5f21735731d15485a2af))
(br 76
(br 124
(k 6 10 0x3144f97e8b1a262b1c1a32d48e4e7b862cdd8e1a2234959e5ea8cd4c6893d515eb238799c398c5346264ac7387939516462e65a27b330e70f4b6335718e3d4c51a22058ac712a629ea1f9ce1f43)
(k 7 10 0x12e33c9c52a4648d2b0f0719698a4949ea4b0f5291391c8448e4a0538da5d232958a2941bc673c92b39c8d2ac70ce18ac78d8968cf0f09f629eb1b0ea3e9394b5694852aaf18a1cd2ac7918c71133babc63a2d4ad1))
(k 6 9 0x5f93f2743d2111925d62bd091c6e3246429a5d62c706750d2a49cf70ce5353db191b0f62887c051914319e027ab1d2240448e4e20caf87bd43dd3e8c8af46b1562f9)))
(br 141
(br 76
(k 7 11 0x246f521f0915227e47191225aa8731212324368c97aa5a9f06d5092a1dd72af98c5c98898c7e121dc919f48f9c632c70ee25e4a1dcaf53d1f9882d4c58fcc5238c92515263c654b211422e525579ea23ec724a8cabd4a3d426e7331e5a7aa7c369224b58f1f25a12b211b4e6af988670cf193d44f85f0d72526290a54b931abe46d1)
(k 7 10 0x1254c4908a58b84d29463638bd0c6c7588a531cf30104b93f535e92363891a429f5083c93148cc6c758c64316424c62e2328098a7aa7c80af56309063c7c31d3650abc4a93641a7e621fe4055ebd20224e639a919406429f2328092a202af2030f4db1e46c9))
(k 7 10 0x257231138b98f312ae48d3e959236384baa61f1918e31c6798877284af1ea57c8e1ed102fda331295160ee42942a5878851dc216c62147796b152e49c52d0c254a152d5c29542689ed5e286770af319a27b10a3ba5c14e6623339a1a958f21)))))))
(br 106
(br 99
(k 6 7 0x232a91ea485314055ec9262224648774c9c6322243db2602b52a6112a57c88cabd322432540592bf)
(br 87
(k 6 9 0x4641431564953212028c9252030764c5c50a0224690a2ab12428a8f6a18c9232363d91b1ee472164bbc5f95248c91afd3226690c0592f9)
(k 7 12 0x3242431b26695a4244a5e3232499c65eaa9242999231421b52f192464bb26367bbbc58877a2d92b723250a021431914301908a10a19991f285218dc655212d25ea19987132425ceeb114a43932a18dc64286666485c4b236a2464a5d238dc05deb50508a180cce2e32445a86423ddf2bf)))
(br 99
(br 76
(k 7 10 0x88aa443d2368abc12b314455e8d20e11992c8d074c57a07398a255ec9123888ef44909111399092bb1191a566211f98c2491a6f116288da42ef21e8f90f46d7a13622718cad431a46688d1428929ec0f6d19298d5e12b314648ca43255e9251f24949514a5a9c487430b53883d9e52b2324a18e0e15c6352cce22bf)
(k 7 11 0xb51f2851fa11b5ac850a222bf7c842afda2404b52fc40431c660e2fcb5889c552a516a16a2fcb583826263a9ad5fb01448bf7c880a324652d31afc112b580bf552bd099cc498a323bc9f80c8d6a203235789540446e46bd12392a02af24a4a91b80a143a97a2fcc64c47b5a9c60e17b2516a579255ec05fac9))
(br 141
(br 119
(k 7 11 0x84a8484a02b52322d5122d6120a52cc65a2bd133988639185727d6a2322bc9f80c8c4f8652255f315eb244c4a59990626ea13250f14264af4b5398509eab51922d632bd2628c8b590abe469910101e51301a6c3c2c4d198921264b13469a8ac6457824545a999d7ac941816a5916abd80a2498a6445632d10bd98b24e6b7)
(br 104
(k 6 9 0xa70a14ca949f09f43d32b113214a9943c4ca7e320da39a6542bd07913ea13d844a845090f3cc8d32af11943d064c51522b0543ce6b7)
(br 94
(k 7 10 0xb522ea9a2444ac41eab588a641425abf602a9153809ea2030f4ba0a4c4445314cbd41fb5344c056a262fd1ea9950c242655258884a65421326310f4ca964220c97142264549cd069f16aaf1553d857318a9264a125d4b0fa9c64243233d96e1068b41c978f8630c723878b7113170f54645acc4f7530813d9234c9014298d5e080a14ca891ec8a9cd3ec9)
(k 7 11 0x2d41326d5796aa115e7a8b53f49950c24122b720e85828af4cb24142fd64883c6532a916e4c96214f3113f01648af2c4c90b52be6291a649a202b52c44f95ec923298a46993188927c99414c97e9191428916a992a54b2116a5084c56a1634d87bd61207a9ccde4f95eb50af9c89f2bd13051392a54b0f80857c044f95f3145457c1d9317))))
(br 78
(k 6 8 0x324549013d5f2b1127989f280a32bd05ec3ce610f7797b01232f91f24a9de3bd5e25525113015eb2666b7)
(br 64
(k 7 11 0x2fc3d4d15361e5f887b44f95790f4257a7b2022c4af2fdf22fcbd2bd93071053255e25c84a8480b257afd0424fea107b3fb257a24b63222f71f283a2d7e34449cfd68c14b1868c94c6bf24e999fa88a1249642a112f988fd83b255e99)
(br 57
(k 7 9 0x9f16221ea15e9ec7ba1eaa9a212a689ecf93ca644c89f5a8d13e4c91f268a655e3e49921e7b95e7b1f29f5ebf45aa2a7e8ef1de5e9a27cabe663e44c8f964912bd0798a92d1e5f2d187adc509f25487ebe57a2f487be47cc1d62649314449295f210f587be5321213f592af1925e8c53d43ca2f017cc3d6f45)
(k 6 8 0x2f47c97a7b084a853e6483dc24893257a2f5f2fd1de5e8797c83f57af91f22f593334584cddeb11de5eb255eb7)))))))))))
(br 137
(br 85
(br 126
(br 104
(br 79
(k 5 6 0x17a9717253a2c5c942af0a14588fb152e0eb0557a645784cc163ea3)
(br 57
(k 7 12 0x7b2548d033a548d2f88d254f6314bd4bd2428e7f9ed164991a2f5231921e466a64663a2cd1a1164a9dc932bc57a5c3aace82a913141437c649fa1e57a990f444af3d8958e8524714b96698c7d1ab90c5508ff23b3f49a2225c62a0b318f84ac747b57a642aeff26b3f49a222557a4fd4b26b0f8f83eae447cf2950ea4aa655ef9)
(k 7 12 0x4d51ab926a2bc33acc25cee578fb15a0aa47f92e2be0e99099244ce2971f1229abfd162049957be4166a11431b338995d8bf4fd1f5185f98a7918a9924a5062a62aa516126a91762ba84995797418aa123497a488a865455165787b4bcdc4692e25e23055c8972bc1f683153155212ec527e88c153206749832a2c973eae462a6432a45f365)))
(br 124
(br 92
(k 7 13 0x4dc3266a7d2644ae2a9a845535499f44d4e68db09c45195e195269b90f3dc6b2ec184ce51c7c35abc4aa2a23a6732a4ec28124427ad54684b89345d84cb110934689518424dee71aa88d033c7c9f4593b7b9942bd1a1852abf9bcc41ccf7544e2236621f4d58889dc552319)
(k 7 12 0x444854888aaa47ba2a42a44fa1766717e7fa2c2f62a265aa429cc55d26888915e90af738c64579218fa2221e5d95e81a48bf988a32bd3e4449ba2211e3d8cf4140d2419cd5a097f317ba549ea568793d10b2ba08408bf45898a43534ace69326e8544422e2222c30a7d0b194c88cc848c88f57d041c6824f54d8cc4552c5))
(br 100
(k 7 11 0xa913f45af422d665049f4bc84488912a4fa067ced22b311e458754b926a9093429225047b45af4e31922e2066a1c4918cae42be2e408b322e810ca40c856a0eeb55484b902b5090d94ca855ec0422d4e10a8295c8d91e9f0ae538f729d3e2a6733dd7a7b9f9350d5505521746d5ec64368cb218a8d52f49f3dc7b9525e95e0e1266722c47cae53c6c10265216829abdd66a1)
(br 92
(br 136
(k 6 8 0x8b9ed310daa987b8bcfc8bb3c5a9aa9589fd84cab30cf4f9665498a6ac649f9024f84595f315e92e67845cfd6705)
(k 7 12 0x2cd432b0c550c5c388879ec9306767a0e114f6af2f502524b3255433517e2849394246e3e57cd53e47d3727f05598bf0bf39d4c48a7d7b3123a5557a08b2be6f1d4f62f0115e29e7e4fd33838a12bcda0539ee92264daa14f8468f748a4c3688ba4a85661bc50b142cd42d50d550945521ee3986d19516a124a82a457b19))
(br 84
(k 7 11 0x578e34116a951414994157b142fcaf8a91b59a8426ed547e9223541b08d55094162c44888b3a094244467d058b0922245e7a284b590a3a0ee5fcfe830104bd044b96b3b16a6ac44930a5a0af4e22bcfa50480879a0a4d1162846e83150dac53554319)
(br 76
(k 6 10 0x29236a7c9889531429e6aa14f820692953143b9c43da0ea18bc244fc6d25d3e84845b1493a7e4fccf4fc662f11062a2c9f5f895b156a4ac1767b355164fafd421427b35422caf50a7e3321)
(k 7 10 0xb32aabd1495f8bd8890729642cfc3d9ab211167b88b6288515d5e9f0a78d87fa9d1610b497bacc5d91b398917b91613e4792665294f2bd8c8952f49f0bd2b8c54f9b45e93e29cc59f8bd17a5717abba98af29cbb0732b94f3f8b9ec2f5175d8bd2bc1c45d354694e282952b91642ace12a1)))))))
(br 131
(br 135
(br 104
(k 6 9 0x1230af9abe45755f54e6b192764944ea668b290792bd3226a508b196d7d5339838a749912d9aa0a8d2e8711ac38aee4749)
(k 7 13 0xc911a62a84b0838cd4c550c2448a5623a6ac64811158cac5013b8b14055e3dc426565713a8d4748cb5542a9096ae61225c4692e25d0ab110a918c92d0f74980819e1219c9ad4e32f713a37935464a933b3d42b3172508b1286122844bac6321634954e02bd046a06922f4af5c84f56285628852bc99bde3215f234a602f9))
(br 123
(k 7 12 0x49cb30912566ac91520633552a35543350d550aa593291662f64e2f4a154850cad8a29298a54c522a99a866b0917e5497a17a54d7e5b110ab93148c8c9aa62c94a95f2a45ea23275c94d214a2c458af909150847a851115e24543355492d444244f622d7e4fa845096213aa15fa1566284a9a444293347ac57a44498d5c42a4488ccdf319)
(br 147
(k 7 11 0x1a2af0b92da8a488549f28f25a9f5184f96ca33590944423d62bd17ed13e5775f06d2225ea451623c9f518a30a98c90568abcd75313e07d51a7c4fabcd65dc8c888a9a8caf548854444c5721ed42af4f88cabdf2cf)
(br 141
(k 7 12 0x4050916e54867cc66a2a427e6a3549f15ccf54a84bdaab2417250cd45baf44695e2f4af4fb46530504fa866a68cb4579422853b1622c4919695e28c9150cd5522c52d12227d3558a1467a85662d4b116b5309145a7d7a14658abc2453251a7da319)
(br 132
(k 7 13 0x5ead417240962af22aa19a828f2b45d42bf10a50b3c7ca2eaf5189f33c2c66aaf5ad2c444a39933117250cd49ac644fa2f2d5190108d57ae4b1222c51463155e6b22e5eaed6b3f13f12e518a354854942bf62cae8e255191f2c535d5c579314d44d543551525ea929ac668e4d52b3e59e1dd110a1aaa5b2b142650b745af43e98a4a8ca5eabe2f33)
(k 7 10 0x26a354b31c457adc356973598ae4998b71c662c91332f4e24cd62508589222cc8b27d434b12e27d3a458a157cce6a1aa58aa4bd1469f9fc64286924a60a2a499ca65a1ff4b4fc4bac4a5a7e51a7e32d1))))))
(br 106
(br 124
(k 7 12 0x914445b952458a957c867a0b749c93ccca364c2424f5f2dd932198a545ba1e4f4c993c04b08bb12349a3e88a8c505314696e9aabe124a4af135b0a7b1f13d8f95f238793d077989454f6228d7b88f88b0fa615788ba4d0449a3e2548d57cc452d5e8fc04a4a8a246831193ae438a0288ad2172af15e612ae718a85da643eabe422be1f19)
(k 7 13 0xc90a125298a5593350a194a22a901448d5fcc4214a210a511b56e4cce2c92a52a27438a6428caf3e966b114733cee2af3f33d0f49aa63244428caf938af8c9113688c91aaf67a7c8892d18457a565198a545791a4a8da24c8f67aa424e1e45acd73091198da1e2865babca4c6428d42464b12e436b255e46623278b92709564adc2156246d4213eb1116a1a6c664301))
(br 136
(br 123
(k 7 9 0x17e95314b09631924692a4e628592c6328f27a5f9522c427ca79f962858cacc5c8a55489f92e52a3c7b8caf427a8d2a52a23491a4e8f5c83291a91933a0cf4a28b6bf62848a949b88f266ae99b1632f9)
(br 132
(k 7 11 0x2462d449cf72d0a32ed7f234c8a32d448d1aa0d25529509ba468d8b93e5983d9676515e51977234a846a8e0aa109f48c9396e6b24c27d1e2cd6f3325a91a8d2a2f44f92ea38283b88f33c9f95c9c4aa343599ea95aae4485422851707b50afc12e5dc8d1e5fcad2a09551cac12f2b42ac44ad213da844592151835cad2e994f88f33cbf1379f87d23d9f3d5493f153410506bf339bcf5f2c5)
(br 124
(k 6 10 0x654595e918852a682c5068d153e5448b18aa4cacbf0b7b48f2d1b2822cde42d9419ec542a7e8253416c8b28d8a9f8c868abc27caf58a8c3897e68aee4727)
(k 7 11 0xa358c64bf17e27e67ad633170a95aaf42c546d116a0b158682a916b199f82a6828ca8da31b0b9459461631918a8ca64ae8a32be9aa299eb98b8488af58c644bae57a0925292e2bc57ac4da991325c93f27caf58a8da23145c93f8cacc5c93f8caf458a3e9f84ba64a34fb463705))))
(br 141
(br 104
(k 5 7 0x4b4af18b1f16652adc628af8c8af5c88fa448d5b8a515757c6533051418f97a41450c6532ff)
(br 140
(k 7 10 0x18aa14041ed42ff0b13e89abdca6a6aff96896ac5215786d267351fe5358b2133d429f04893ec9266505357b93f54c2da354ea1276b142acc7f858bfc2c5ff3b3b858a8280cfc67c855e33c8a99ea350aa48a8a12a4914f85d9c56a2c4a526b157b8a9202879fe915b8328573e8e2c912e598fa38ac50abd)
(k 7 11 0x9ecd5ee98b2495819f6126542f79a818491b087b25a9f7fcd42dd7b2b5cca42f525648a0c9467a8552142a962c8415f3110a4f57ac92a52a26aaf0955baf572162852bd8a48446952628a9478a94fcac8298a51a4226a629533f2ce1f530a354b3d430903bae4c95b93d28277548852a67114aa90f62e68243ea6b75e82152ac90b79e82c4e2b53baa64301)))
(br 146
(k 7 10 0x1469f17ac94644c91951b449485bae41c5325bd249a96f2968c3c28d3f6485892251cfe32688b319ea926a2f6572912b4fd525ec645bb461e10f58a6427e5a43cb712b58a8e82a911e5187b5bb24b1885ab8a13d8735888b28d3f1990bfc948a3a84b114750962bd12ea38912865255e8258aa4ab8af54a6632f7)
(br 166
(k 7 12 0x2e4d1172689ec648912832768c1454a321ed9214aa92f4274e6b387c04599015e85aa2ca34a932119499c501548999264c9cc51d95730911f5197657851916712462a28264a8d0f07fd05468785f9fea343ca29324287976bd242991314892113799a4f314059285b28388715c922245a3150af8c98b210b92a5264053a48532404b948c3ce6f9)
(k 7 10 0x22ac90a92f61f190bd2cd73050b93d89aa7eb98a83256a952f662324b943d67090c9908244e70f598af2e48ca457a21e5195ecf295530114a7f88d2660ad123e42884c7d465d8b93444c51f51a67090a321683271a30fb28b93148c9a31523f210998f97a18c9ad4c9a9dd2626b1942c3ce6f9))))))))
(br 93
(br 91
(k 7 9 0x8cd749516b2116abd0778084454e4e9ce32f912a416223bc9796abd8c9197ca642d632465f2b104cbf49155dfe244991f353234e60f953a34454f953a44949f2524f93ca54839f2998781e526b114e8d14e910e63791a41a660ad1)
(br 103
(br 92
(k 7 10 0x1fd43093f40f707354fe4d5314051a7ea5421e77839073f446b5446c655ef916a2d498a128ca86367ebbc07746a848c89aa365a2d484a32a1a589d2544266aa1879ee0e232937e832a340e6af46a55aab3)
(k 7 11 0x579ee41c90b55115fa542f63240451c65f2910bd8c8fa1fabf0934457ef94aa648da0e17b2724e8d9497b9c622444838fe26b1b0a59ee6b0746acc5a88f83af6121068d1477b96a889ec46a8c46c9d444f6294b54c93f3dc4c87ba36713dad51ebd8c8b52831b16a23e4a23c2d6a6f78dc65dea1))
(br 73
(br 126
(k 7 11 0x20ad10ff045bfe2a7317af750c64779665e8b38bc246297e8c88d465a2f90d15f841b460a2fc7d22cbd34632095849a28cd4c46509a68d198cdc4ba4222d4d8cbfd429917e232a12fe2e414a692e8ac65de2648ac641f55f056890f465f219484c3c3e93b45d1b190815788133c1566b9)
(k 7 11 0x172951728c85ca5e12ef12a0e2b94b8815fbe42fdf22e60ad10bd8c8c51c5a22fcd118b197c8464e2f9878952f6129912e8288abfcf77787b88aaf4b37fc656245cb35c8b90f64bbfc38bdda32522e20440ae48caf4265025cb460a1a290c8d197c89507f82a8448cbf4aa0ab90bf4ab16120f95f9c45f9f268a3459c65ef1112a1094688d8cae5662e44a6025cc3c26b3b4a9322bc995cafc4cc65f2d5))
(br 127
(br 94
(k 6 9 0x344b1037a8412e2ab18c9f28f04b8cc1c4a521415a27c82bcf497a375323641d627c92e32990974c8a9a8632465f2fd)
(k 7 12 0x20e7ebe48082e66a8d26a90afd197cb541fa8b8c919485f246da29901c52f195991b77892a65a2b10d55c86ac65632d03792eb38c9198087ea4220c9d23697a9e3299688629aa7ec3c3561e7b8997ec65f2851211faef11b3dcf642ace32045e4aa3236858cacc8cbbc22b1983b45623bc3f5df1903da2e320f68b7e82d517198dc844663641c214c5a6c65fa25c879ec22cf6fd2331b90b4532a1))
(br 61
(br 139
(k 7 13 0x1190c540973110bf889ab011115fbe4222997cc8426e5fa656a0fea12d4bf8385fa542a7234dd2a2927f5aa0aa120a5aae45097e5ab16224644cad42bd32bf6ac249da222655e264b9132d18294b44509464378fe478a557cdd422650113750c244c9aa47c648ca22b95a8484d112b0950a2257a657efd)
(br 151
(k 7 9 0x1051df191fb01246f91a27c9de464d121ef93be762e50946446d1ad1212ef82ac47e90f849050e7197787ec644ac3c4a98a38c8df22330f082ae6cafd68a64808b126632464878b58cc044661ef938905779093e484a84a4c0450b440d232a84995ac65fabd)
(k 7 11 0x2325152968bdc8488518aaf7c90f6888f5e90f59c1c7c9195e8c52e4bd18ad12cd5e1214cbe4d11eeb35f868a64bd1093f8bf346869387ba658a811f24657a8f0f92ce12b99fc440af46ae56611a951278895eb9465f2d5)))
(k 6 9 0xf91732508f829662054a7cc448ca12465f2d50bf7c8f91ab1952bf4344689428123e223e43e52f8caf4484f78890543e5ed14c840a325cbe415eb946acdab23))))))
(br 89
(br 141
(br 103
(br 100
(k 6 9 0x1121cd6ea727c96898a02954289f2557a0cf351de855089f2849aa355e7b2322266a1ac5b2429a9ee962428926aa12432512a469130111a448a1a9c661ea3)
(k 7 10 0x2241aa51a7657c65521cc6a96c505196aabd728d2321fa2f633014484492a67112d505b44a8d521c4448af46b548895e7b5cad484a322e43baa444c65aa10f31c250a424a951842c3c710af5c8a321f3584a34ef10f57935519052d4d5449351ef15414b548c64f6a1))
(br 91
(k 7 10 0x146ff0ce27eff51ced1111648af488a521fea39da34425298f848c0676244e62029497754e333b5188cced2946c3c223195888d22c9d28c41a45722949f1724ed12a317291129225468d68c14518b928c80c7c1fe832430f519173b348388ca44a8ca69012267695429531229f0ff44890c04ff4aa2d7ac9)
(br 127
(k 7 9 0x8090196850b5682a92e41729f51ca4968fd2a69a3be763be52194215de215fb3d9088d2a602c914d42842cf535147290a16a9934d968a706f428576aa2c29e1e29c5895d06a314642962979d8459bc344de5885b4fa157b19)
(k 7 13 0x7eae42d5051fb0f5ec245e8bda38d1146b10b957af54f1926a28ca78c9de20a5ea84415425ea9dfac9282344b98286aca451c151a2142e55e88942d508e7b044a0c974298e324dd19042b4633011928c8c94657afd08531888c64f7059788ca0e7eabc5e8b917ac9a085abde5a3f60a075225faaf0b92855ed528e538fd2d5ee8528e3283252848754a4bd8cd2c88a5a1ef1942a5ea69f))))
(br 106
(br 135
(k 7 11 0xb91dc80a253d0ef918f9679ec809f284a5242477ca4f6424754a52621294c7c48652935b8f908d7cc7c2357254abca167d2c3e509324424b7574992142519969214a51950cac94a422bc57ae5f224c5c89354893649626b8c8af4fc8cc86033b)
(br 87
(k 6 8 0x4aafca91fa54883c247e87b84c651a2127ea7c53a356ab911a3e845dfa8d80824dfa81093409173f6028d5cb2455c9dd36324d452d9f19839174edfaa1)
(k 7 12 0xff96cec2d43f62ea132450afcf62a44aafc9095253b256e2844edfac9212bf49864bfc97a4c5f8a924d92b799a2c9d89aa86322e4817c8b12a40d2b74ab24534cf8c8a9465fea1908a92e422e97a83493e512bf292549721ed431917247e021fe8150b25fa4bccf11f33d128ca3433d1227d72b525a8fb240f7014489564afe12a3)))
(br 91
(br 135
(k 7 13 0xb927421294a24d18f90a4ed4c9316223495648691dc935c880ca52d3f512235a35b14612d53a248d244e6202894e89d07f4997b53a59ec6886b09d359fc734684b5fe5c9ac234d6539cd932b0b123480901465621ad92a37f84899c3450134992a35c91911a5fc053b3b)
(k 7 10 0x2768d17a9d91a224d107ea4d1ab9828a95f87ecdcb9092c852a53bfd922a44e9728d13a688ff27552bf172215fe1ccff54b26668b094c669652c5c9ff3b1a25cc15062e49d8449733b9fa0c949734b64855cf62751701147949fea912ac93457ea3))
(br 126
(br 127
(k 6 9 0x1f2649a30f28c1c59217250b2547510bd1473b8c842a5da21ec9708d1ee76a364cfc2f4859585fa32f9344c93dbdc1263dc15a27c8a10f6429ee9310abd8c88528c7b9ed928b)
(br 92
(k 7 11 0xc914217aa714eaf649ec8b837a2e5e102650f99dc3c244a132c64448f932b24a988b97c14ce4dd0f0a24082ec64654691932498c1512af3da4c88a9607f9babcf69f04aa048ca0a64a4cce4ec409314490f46abcf6cf)
(k 7 11 0x3e47ca7c54b3c50a02c9091284c93d93e0af449ed9e24cbd13e67a4445e121ec930f69f2f632a10932f490abe3241542c90a13d8a0a24f94992b1ed3ed132cdc8b93e12f3d99eb53451224ccf5481ed2b50c5c3d8a14983da853f53152cf84857a5e9312acf7c838c94116652b83299d26a112f4583395e9333e7627e24e1f2f3dc059281)))
(br 81
(k 7 13 0x42443df22531941494afd0f6884250591cfc84cbc84bbc97a770f58841529848a787cbd927b2327ca022422332596cac7ca4243e333b589193e424b3b58d25212329dc3d92ff0ff649f23e4ef16257a5b1941572415a2908c917e9d15744993290ad9ed4ba6a22b984a7c3fc7b509073fd927c91190828495a488d1ee4ac90af4abe41ee8701277198788921ea110f50caca5854d35a59ed430744612cf)
(k 7 11 0x9f33d422e45cabcf70905ea5267a84d112a4a5421fda2bf25267c64f6f71f233cf714309409194247ba7ccf4e9fe06b879bc8cbfc8c8f927450c261e2f450d247c8ef2b7bb3ce20a164833d43195c9a214b3f85ccd59ea184abc3e5093f87ca02952744266a27632a167c3c25494a857e08d94a8446a755e2525a9fd194f88cbe44ab2484a224ae52135a5a7632a167bdcf707))))))
(br 141
(br 103
(k 5 8 0x40421f215bb24254c95aa7c2d542ef12d4652e48519405115a8712029564852e7aaaa0542a9)
(br 91
(k 7 10 0x3bca9276d11a3050895488caa696b50894f9522773f47d2a2e48925696c916a404b5242c94a81dd12b5235522247368c3c4156245541648c92771920229b1988901325199dcfd524fd1f152ff0ff44b249d854cedff1907754c3e4221f09465de4bc5894aaf3bc4fe770f2764fe2257c15a283)
(k 7 11 0xb18cbbc264b18ca1e2e444ac60ad1046592b52c64216319778b528458c644a942c91128c91a50992571214044cc656a6498d52ff1017f8995884d652ff5c8979fe8894757a0c2254d265625ca5e3218aa91314448cc858a99102889359493144532b95a8485ff2d17244c7c5c92144abd92232b13148c9fa62ae4628af47d73351328c95e23e975cb460a9f)))
(br 61
(br 135
(k 7 12 0xc916a3f5725bc24325aa5a87fb256f211924c99e1ab3f9d8951ab3f1ab094987724467b256e204632028c9dd622044e8a540a255e3244b992408c94aa4c41a461fa811de5eaf06a9de32325fb3b5cbe43e5625c8b12e56eef0a7a19de132af2e453a6a8cac65e2e457ca56ed1)
(br 132
(k 7 11 0x3245099282ac49793e8b99eb514213e835896e9d0bf448bf12ab5315326492116a234c55fc5cef50ca49792f3f4b75f85fa4caf4b424e5e7e8972fe232b4f91116e0cb2f49afc57b25f21fd2313eb51428894d1c49fad840c146525526bf8b853cbc25aa723282a4e5e9777ae46791a2244fae56a48c5ca7c5cabd922524cd1ccf101449314c92d0fa40abd115cc5d7ed5)
(br 126
(k 7 9 0x57b446ac646a91750932b50f97f8991198ba85aabf1fe2253e225f2c90af2c33b7c89fc5d3112657be57e4ec8b93f958979d90e3227cef4c427f2b4fc442249920c48a5e7ed18290545c465fe202558ba4c8ba845096a7fcee96b9)
(br 144
(k 5 7 0x5a97e64a32d50d564846532d55fbe45f883648c928458943196a858c64bf3264aff)
(k 7 10 0x465110b18c992948bf465112324d6622c6229f162ef5cc1435632464b6a58b915ed5918d55fc040fa44abd1a12eb935632093a6ae45cabccf648a594d9aae44c6ca10369a495ed54457ef91621fe82a7d7241c27e0f356484ba0ab97789497319252bf0b7948499632f2dd7305688276835c9621726aa0d5f190d58c92f1ab3b5cb2435676276b9345262e4d557afdf315)))))
(br 69
(br 95
(br 73
(k 6 10 0x6ac059213240ca44cb56125ccc4a69024244c4cafd5c9fe6aa243460a849ff150896a9194453526a88bf497a2f09455721329d112d50e2328657e87119612b99883465f1525e8bc9d02f9)
(k 7 10 0x7ca12d522a48464cccc6ff1524c87d5c85cc7c85448356127ea243f63ef9b59313451141c4ec052123efda9a7c689924850122a52e42f9203337f89906944b2434be53a40444b25aa1fad1405111dc47df27e9a572b7))
(k 7 11 0x1f4d12bcc5088ae53e2bc3fe5a57dad3b5ba0c7f82335f77ae526a109f578d15b973051124993e0fd2bdf2931faff1127c8da3e46d202897ea7d72274d50af7cae45c91298a0b4b15e277213e5fe835bb2440972212896a899242c918dfe31436ae53e23280bfc44b556eb5))
(br 149
(br 132
(k 7 12 0x82cbc275124aa7c2865e88b3cb517e64adc50891a0a87cbd115896e27ccf5ad4c4bd4288ca41f2995f888afd6e2d52d17e4b440c152f114f8c91052667ebf1f30f192948c94c9355054982a5c4bd2e325f2fd12e5fc4526b90fa2d4bf44840932204c91269998afd2a3245b8951dc889f48149afd72d5)
(br 126
(k 7 10 0x2a2bf02867ea98c8b92fdf23e592ff0b95a8a92e4d15f840ae5922e45cad42e67ebf88a7c5a8a92e4d15f88964868c3e762fe22b71422a4d15b84fd518ca0a975c8d10d54cbe49f89fbe6a2b95f8892fc102557cae59293)
(k 7 9 0x4545c9933121f294442c4b9778b1112c9222103618aae53e2c44f926bf10f94adc4b53e5b91549ae5a3050a99494d4b6324643555212ab764d342c52e5f9932590bfc918b12de1e4444f9feb1126b94b87122424cd54492ab7063354b73b92f49c5bc3d26b9649211aa5b9dc5c93a979152632724e8cc85aa930c590c457ef9)))
(br 157
(k 7 12 0x172b5324bf0b92bd92fd02d56e6ac0435420cd6ff5bb2642951fa1ff21a888bc1c8ca2e35642ff968445215a992112d52e632fd2022d4b18cbfc32526679025c858a5c8d162c97f9ae7ea90fd4992127e8797eb95bb441194cb557e648c934458c645cb562a2bc4b93f49ae43fc19502935cb25fa1dc9d4fc2333f16d122fdaa08164ae4af7ea4c6288157b3e1ef9)
(br 165
(br 45
(k 6 10 0x152d53f4648b92c5de4b0b57785fc5cef4089125a52a248d1428135552cf0832265a3e5154b47c8bf4488967c245ca12fdb588092a20d7244b56469f0f94250518acf1faff4f87fbf62e93)
(k 7 11 0x2a4b91aab11fa54b245c8fd2a5925a905324b58f8d5968d5414405aab53255e9f080b556a3e4c957b3c4853e2c5de7c91954905688a934485468d55a87727ca92424861e9564adc588ff27d722a4d1314b14685cbe5251f2d53f59293))
(k 6 9 0x1231fa225aab527e57b2445d624b90f45d929305cc25015a8a9648589732782a7c355115a8b53255ecf0d55a8951f290a259233caf20a9f4192123a90a52f93461eb7))))))))))
(br 93
(br 145
(br 131
(br 104
(k 7 11 0xff2bc3da74a101ece2834e87b21c5c98d2e5088723cff1fe47a14a146ac446846c5c7fb1c5fa5e9598ef70577a92d2234338c3cf60b94a51a62cb423656f7438c72e48792e5fa8c8d9fea10e65cabcc6990bd2526291af57f91e23a2656263578a31f29912d9a9c44ea362533596a3423672948f54c9f2c58782f8a15f95e6331e4eab)
(br 124
(k 7 13 0x1ea5ca345c98aff06311e71465061c4c51fe6318a5ccac389723fd06c74b8951ee93a9418f11389ea995f858bd487c0418ea5354c5889ea7125457ae51a7b18a5c8b923dee079a293af5404c518ab987a1c10a6ac9e0223417e9924506637a80853565a917a98c889028d4a9110c6af5c88f21428c8f88ae499628f52f52d1114b61f2b45c17e1e7f8f55f98c62b1ce2ab)
(br 99
(k 6 10 0x2ac3daf42d57a25455949494c5464f67188a64849110f79aa92850e2bd8c88f05ea0d3a4b91f4980ac4018ad4e27b8889a9a562b9)
(k 7 12 0x4794257c042bd72262850feb52933550c242230f5c87aaac7fad4b92527f90f55a86121429c8af5cc045095e1427ad8d1b142ff4c8ab1fdab098ba5446446e324d4851c49aa0612cf5087f09da4a130f23284bfd621fe970fea1142cf067abd1a4bb5572b30389ec7a8f55ac25320f68f2ad010fe1ee6b0911e7fc65422568ba3c38aaca4c0450a027ac2455a367fc6562bd))))
(br 123
(br 106
(k 4 5 0x84b1c988bf42455cad72f9)
(br 136
(br 104
(k 6 10 0x8ca5ca1232465424dac423471a98b19f96611eb163a4c29d1a1ed8a49cc508d438f53dd0d199f83d90211a879fd0cc50db19278850c5a292450d5e2e65e6d1eb0f318c526c5fd0c62c658e99)
(k 7 11 0x12667a848cac4b91360f6a1071a1a644c81e4e28fa4ac5ea0a723c713dd4c1bd1e2ccf6a11564fd1eb18caf4136994a8bf5c81bc9b9ed7e996296d163a48aead49fc94e29906d4cae632c70bf4a89b2fd8a2944cb1632f9))
(k 7 11 0x2f446562c70b14d84daf61e3145ca528d82882a4cbd1625ebfe32d1058af4c78c919232bd68c6c2d612038cbd4223c49bfd63195e898c242e4714997b1963846cac544e3197c9252366294955e4b190ff8c85c98f312367f97263c665e2443fed26d126c792c147a83d8c74528a9ccb41c4f6bf92c3da299)))
(br 127
(k 7 12 0x52440c241021fd2a9384ae5010997cbd4958b92c567190f9908a10a14cae4143494cb161231602454c72cc31cd12864299212bd8ccbc5097a31602234c5265a228c5e98f193462b250a12f5a2344c58089cb444a532c57a8f528458a1458841ac50ac71322c50a2ac9950b443450a11e715884847131cbcb14caf6331b21243c84a35f225af95c848a42f97a8599f28d8089312eb109da0d62c73e632d5)
(br 128
(k 7 12 0x1727cd3cd13d42adf28b98f270f21eaf95592d136796391711a589a3433145997b098da143d8508c55591b174a895314f57c893ac58e2352726c4687962aada22727c9c5271f29b5ea3c7c8589a3392e46394940c24274f5468689ea7155be68645c3193af9156d125a53e22c7938ab31cf93458aa32225783c91b174a8b95998e4f49c941a7a7b270f24ed0df2d5)
(br 122
(br 124
(k 6 12 0x2752d2444e81b4555fa352d55a6426cf250457a34a18a78b8a4a7aa1a64bda99e51e264950a720d324292a631411324ad25433c9c4c512a57a128d55c4412a4198c719085596455a42889c522d5)
(k 7 12 0x7947d24b358846aad1b08fa9a36bd4cc44445432867b235568d828c85aa2ad1b5086aac56623c50e36995ec2423cab888790589e51e2355711a485189d4d4f61e51b46aae724d49b50c3d83da751a2346f1eea7390f22bc1eea679478af55c442867b2868d9cc6d32d1))
(k 7 11 0x31452622d103da34c588ae4525024853211aab889aa25aa313646895235571168896c44d55c8794458af92221c52116b114c890a52992a655c45424e49794299354a1c4572444a1039c458e485117ca658b0922325))))))
(br 141
(br 104
(br 85
(k 6 10 0x445192228d3144aade033f09ca9f2d1631947841a025cd0d1d2c55e2528c9439ccee1f07256838838c9195e9eaff)
(k 7 11 0x10651967193f45e8bd7ebbc8ca1e3bd0659bdc27250d0c8d0de46ace1f172322333b4b9423d412e63315eb050a9a5d0741883a0d0a106c550c65321fb05097a9967195ebfc42a9a2f48d7e89fa2a5ea0dfe2360e20c4c9462650707828731ea83095419467b1464c8f21473b46c1e1eb7))
(br 92
(k 7 11 0x3fccf10950a22ab25a273052632d83901111a19ec578eecf87c5c8ca224b51158b1c5192e4451a3fd4208d8b8879dc3cff6a8b515e8d021335a5a324d61f073da859eb30fd5083dc3e2e4648ca85fe25cb52859eef)
(br 80
(br 140
(k 6 12 0xa5057418e69933c1bc37a14b17f8839ee5a9ed9eb30b35a8b37b83dc3c8f559072a659bdd9e1327ed4dfebd202295151cdfa7b85e9cc308a6a6a96ad6a646a0ca31625eacdfe28d9eef)
(k 7 11 0x3fc21e958b96623d7a45cff33ddf0101e62e67d0e1f111de1eb0f88a648792109b87c5c7eaf423d7a67bbe03291de1bd050f659cdc7787b59c3e2e1de992f5fe41c7e87ac5e8683c3d564cc55a1ea322cbd1361c498a1418d0ab59aacc2cca35abbd9f09))
(br 88
(k 7 11 0x25a82c942657a25c2d5de999085b8831c66b0f3be12f524e4d91749d8e49c9b5e88bd0d66295172765ead5df0110620c44506f7979074fc7a9079dc3d560164d2719d88d455ea837f883c3caa8e64056a7bcbc20d0a3887147aac41d06ff5e841af4296767aadc3d4bd41bfdde146428e26ac3c20c77a34f72f13b2f5064bbfd6719)
(br 76
(k 5 8 0x98a32bd22e77bd462a6208b9ee865ec3dea0529c6a6f72f63311)
(k 7 11 0x791de414d33b18e2562f110b7419568296abd1fe1feab6389dc3d05909050d22ccef0f29ea1c462e2d4ab49c9b1065a90755add7a33ddf390ef878ef968ef16f2d3b856e7aa7c5e222dcef7a90f12d5056eab16f050b72cad57b290ff33d663fc838f5505feab6393b2dccf7791133c7799f4109fa0d4a1c4cf2cd6b2f08323d564b815d6e8325cab9f96667d4d7b19))))))
(br 153
(br 135
(br 132
(k 6 11 0xb1404a15ecbc4997a2f5567fa5c5c88b9fea3589193d443926b96aacc20ea1598a15eb3c2acff38961444444fd45d567fd2502257116290704aaac8d95c4572157110ab88ac5eaf9)
(br 87
(k 6 12 0x12f59ae47e9aa464ef478d54665ef9039a6e47c0447bd6222e4d114aa17e9016ac5c5e8fd265a23d4993f4d5117355ea8f17b077caac5e94241d722e5f2cf1624dda2b7)
(br 150
(k 7 11 0x1071aa33cc7162bd83c645998e4657b111567f8b924cff599de23d072dd7b0108c9651765f07438972330755855c1d6ed1132808712541de854892b0115697b456e3453b232ab1a2b733e0e344499562ad6f010ab488c752c662209548bd5192e5aaf9)
(br 78
(k 6 10 0x2766397a7ac64495fe2f53b2528caae0ed10a4a95462ae0e166f56a96f0117241da2115389a3494ecd58c93941cb73560223507355eaf9)
(br 60
(br 159
(k 6 10 0x2c4ab232990d15ea7655c1c8c8f57cb5480880be5621f2992ada2b708f7a84054a870f57ca4ccf068a02f938aae8657d595a45c8b5389eb5d8c880be480a5455b456f11)
(k 7 10 0x11eff18e678957c8f94c849956f947c44639013d4957cb543be026886ac6488c04a6bbdf2b70bd344f95b84abe59f072322f4c717a63bd6223546a94a83b1cef808ff222ab16f1513b55c1da22dcc511e5bb4488c04445a2446022953b444d58c9c414d5624c46aad1e838956abd5f375))
(br 24
(k 7 11 0x3148d888ab8c8ab7ca14346527c8344bd43c1e3210e55a343d6bb1988a6424ab9808d11dea1949f20c797a2f494ecf58c88d09963972c51565c848a9f7563c6622a32025c9f22c632d514a4c962222c57c8a3132832223baada2b7)
(k 6 9 0x2644c956d115649ae4346925c8b93d5f2b105ec45325c892a34f944455c656226451a1c9badc88aada36909daada21eb114c8935c84a9ea8d10a466226a91938aadf261)))))))
(br 131
(k 7 12 0x19e9597a1727f8bc24808b31aa55c5e122ada20f58b82551a559031750c2423556d1aaafc33d355c8ab2dda2202bd17f1715518d4262bfc468c6cf2dc6397a7c8c58baae132d0c72e4d55f8f9354589727c9a22757b2f0b93557f174385aaf4f93456e07150884a85726aacc50af4418835cbe59e1c4c70a15fb443898e0e28f68a2eb117263b5467be55719)
(k 6 10 0x8b96f0112d13319978b55bc2423e2e19f095a8931f29916ed12843e5154999eb98cbf47c8a1688f93462e17e5a9428b2752d90925146f51fa5bb462a3143bd26b90b37ea845996e6ac0612ff)))
(br 135
(br 89
(k 6 11 0x24c7b33c5ccb4142812e68709087232849731727292bfd62212a167a8c172774690e3e4274f6b967c1c689722f4a11f25ca4c7b7f8b9126a184bf458849a5c5065a4b50988a3572d5)
(br 81
(k 7 11 0x232a11deb10c54658e77ae48c88cced0e5b91155b442dc4990ac55597e314d11aaf5468bf2ac6abfe32f9063c45323be325c9172dc2867b4c8715caada20e6713d448a54b916e2e4950623d6727155b45f32d0c78c972464f52e5f220e3d5f2ab68a74a1a32778b92546abfc2bf114aaad2e12aab4be0e4459e08da4a0458bd43891ac522296ae5f309)
(br 73
(k 7 10 0x19e2f4c70f29588a6409584cbd32425fa4b47a9e467c2622a11420f2f58886a89788bd61227e4ba2abd16eef8cac43f43dc450940858c547ea5d8e264fd355114aae426458d24973bce215711355ea2ac792222b85f4c8849faaba4a052a12a408f299628d52543ddfa58a0572f9)
(br 161
(k 7 11 0x344f25aa64a11424ea13171321e5f268adc50972cf1728491527e7b6885ca3df2ab0b9424f997907b5850a643e4e2bd2228a89d7cc5cf62c4f913654cf2d15b82c6228c9734d2123449588c1c6ac544c8994a8c52127140be556731a27c883b44f9425020f21ed33110eeb122ad14244a8951094a9dd02f9558f91f284a55aa63)
(k 7 13 0xfd1fe55a64d52dca512d5091958d34cf1fe409561a224485235ea8c98aab88884aadfa29c558ab7aa55aa12a21491389e56ef91425897268a123fc469ec688d50e2d1314f2b7135465aa425fa5baadf273)))))
(br 123
(k 6 9 0x1723f5f31d107156fd355720ab6aae5f21fa9368c5441d5641cd55a8b9156a17ec243d9566792607fb454233d7a2849749cbd32264a12f44c51550a4cab0bd285667cbfdfb19)
(br 127
(k 7 10 0x11d1072ce929cb443457ef91265e9a2508a159821a4cbd2144997b4b7cc64344a17e851c94b716e4cb460a18a5597e993447c966b114b28e9a54ccf16259a8e4a7ea8633210fd558b512d38a42c51265e99f194c9620a3979aa1667c9c4817ea4d7225cb30811569551c1c1565ed2e0e414bd59bf54309)
(br 131
(k 7 9 0xcf15667c24688d119e28d570950849cfd558cf2ae12a1aaafc8882c69315292fd688679fc9ca228d49c50956fd5cc145c95f2fe2e12ab55b9093e468d244797eb92125c8b9688d11a2952e5f2a3558f90c6284a59aa8d59ae59f2d)
(k 7 11 0x464679214c8344b98b9ec2e4d14865e9333d463456f051626785aac44fc974988167a844860a4c49733e325aa665e2d56f0905c8a38c8bd45e12a13d8d15b8b925c5cc1482932263055c9054c4a54563284a8526fd))))))))
(br 89
(br 141
(br 119
(br 100
(br 126
(k 6 10 0x2032f3fc539364fb3c2456e67cec809349289f2828ea6e024bc4bcee32851174fabc92892a463224a8522602bd13601ed4f3b8cd548ba7725329014650a4047f8879dc65aaa1)
(br 106
(k 6 9 0x97948855b9531ea50ca65e1ea7b918f58b84ce8253a1c26ca745adc7b9dc04929eaa081052b3d9093d1239ebd6021cc8b27c53443cecda971eaa928632ff)
(k 7 10 0x7ac8d170f58bc2448c9dd04bd439231acf65ac634fc0423b41449235064a12e5318e8980825e7a18e5b017a91f8cbfc8489f26e02cf12a5e90a12a42cf416ccb250bd9290b197f85b26c2da545e9cc9d8b616d1a16d2aa91534da16021232915348c64abc24248852548ba768d2dc0448c3deab7)))
(br 80
(k 7 9 0x7f8f533d53210fd355732910a4a5aa3546aca4a94d8892a5297ac048b97a4f8854dd9f091fa518fd3dcf640443bf6761aa51a9cf79181fb4da9a142d9fad54f8d529a9dc7c5c897a992921c6351a9dfe16a9ac24ff12180b559f19)
(br 92
(k 5 8 0xd567a5a1ab013f6765b2bc4b53e7e89dc042766d8cbfdaa9710219d9e4c44489f57c05aab5)
(br 128
(k 7 11 0x5ea52894ec29cd544c8c2956e294bd4888517a42cf47aa8d6227aa5354a68a6a8d53b6bd513191aa2f4d57f87a90ab113b58b550e3d4891132d12258c653e9723213b5baa65a3fd1f33c8cadc94a72d5348a733cb142458c650a57897a529dc644962f0f1ab237aa346789f2f4cf8c952214a090abd17a29c6f4285b51b3c146cf8fb5512b5)
(k 6 11 0x7e8a32de1243d232ddea0877fb544491acf23e9d91a48491235eab78caa4878f584825ca34f884cbd0e7fc7d3b0ff10b2f48d0e0a941a8e9a3fe76f52f632b1)))))
(br 127
(br 140
(br 65
(br 94
(k 4 7 0xa797bf44f92227d9227da258a1445922b7)
(k 7 13 0x15c6ad1c22d6e2c5216a8489525894b2116335519a44886b64921588b168a14649aa588912c66a1526313d4495258a96432d0abae85a984a9244b19a835676fd0d54b98e431f1124e8a32b8611fa31c863e05591e7a46a142d66a10b3d90b54234712ba8d4e157357ba846a9222d4916484865e4692143ea6b73555227c8d28c9a93b18e42d550828cd554cfd62f5))
(br 92
(k 6 10 0x558d54bc7c0b6a733daaa10ee284f61bd122ba68a6a5b4686f11a3aaad164102c4e297a393d5746a8e3358f93567c1c33d1a6a96228c8b25cd228cb7454b5163353563e22c975e87b28d426d)
(br 128
(k 7 12 0xc92c42d54a5888564842b257b5312e34825cb236ced0a2d436a3436a5dea2acc925d7a0d5214e64b964bd0b1519b4a950cfc4f8b5112c9284ae1925098ca50e25289f31a14d536c845592e4688d5b882a344fa5d0ad1)
(br 83
(k 7 10 0x8d050bf5127322c3d59248d42a315207d7ab252247d3b27ef52156247c856884b916d527a46a149aa8d437524225cab488ab58885235a20d2a910ab108546b46762c57a15328d92917a82ae7a46a1458a8d426d)
(k 7 10 0x3d47a90ab1344678a32ba8425cab8f91f1464bcecbd588852f5a226acf15d427105733d214897a156b70cf348ee7116e6abd5521572d27ef54ecbd5885592f3b10abd68838c1c214c22acb136bdc7e9aa5195c51b3d4325)))))
(br 128
(k 7 9 0x272849dc9c9930717a828d52f56a64a2482956d10a3508d57a9093250a22ca3123a8a8494aa2f58b89ca15a28d25a1064bcb50f25a509eb23142839237ab2546a90e6519173451a57487b44245a228d1228d7283828f54f4a091b292e4a0aa4488f547d1ad1558449cc5e90a449ea8b2423d55220d0f4aa8d92b7)
(br 104
(k 5 7 0x11f48c5e85baf64a2ddeb0f2422f4b7236b223423522b79485ba457305)
(br 92
(k 6 7 0x12d0e34314687adc23b2ba196f4118e285fa1fa9f51848c14a0aad0f5bca429dfa8397a2dc94c145bd063f09)
(k 7 14 0x5b88f92ab5284b708150b548786a98ca596c942ad6e1430f48daaf554c8411aa30cf95a0e713f43f48587cf543090713560e12aa33544ae1271a19097e8a114295143511426aaa423f214aadc29c8535542fd9e8a122f2d1425052b38d0c4adaa83aa45497a4b50f4a8ca2a56217a6541ce22f652a093f25642b710a5e90f48453d0542fd928409aaa925a87adc518915bca5eac9)))))
(br 123
(k 7 13 0x10f8caaccf0679c44f9394c59e956489f68846b4429562106a568c66227b08d11a88a0a9f68846bd49199f316481eab12960a5ecbc649628720a649629f14e8793e64820ea6a393e6358aac4165e41d054fb4632851055c9921c4b98c8b90e25cc661e464d1324b94f8b917b1927a8cb248c9929f0bd8c8bd68919649ee5e3259efd)
(br 131
(br 103
(k 7 12 0xa14249884095210b51465227d13551935489525e9c428ea28ca864a135b08e32517a50ca41c4ce52d2351cc52ac906748882a045b92d3da445451a21d52a1948c9234a18487ead45bcb4468e3239883882d9f4771c52214b4eee65b1c445b5543358cae42d51611a5088d2a56b233249cc162f01)
(br 143
(k 7 10 0x80bf42a563191921aa711626aae6333526a40632203051423557280c66a69f23246458a5c6f38919405aa17225e0268a342ea678c9199aac4808a91425ccd632d59d854a630120250a0a324a16aca443e5309122508bd24458db4e224433af6021424899d7319a9aac2e45496248a0c5c9a248aae324042451ad18299228c39d4e1eb7)
(k 7 12 0x203050976a9631920a64adc48d8e31e2e12f47689bc4a5354e4de3d6665b929345190d1948872de021c4d5136b721e33339d8424de43cce470f1aa3d8b52841ee028d0dec98babc8b9179685ed4e3210a9b0d594a133517b19919054b45ca4a7a9350d5508d57ad4652c90f5286aa91c244696ed10854696f010912c4a1929728089115ea368c668e9f)))
(br 103
(k 7 12 0x2a53584a842228fa456e35446ade12445fab90fd5c89126ca0bf5932517223552444bd488a914e6aa245e95e2bdaab91c4a184c644652213d7ea329117a895a8bd25485649195089b2ac7e9528c89539946b51124ab2442a348211a2e4c93d9ab4313b4688564bf43d9114eca1519ab1936816a7b44bf4a90a13da6c918ee4ed2f3d8771127b8ba355f01)
(br 91
(br 169
(k 6 9 0xbd92b245cc645cc442e5258cb445392a2f63212a46c7d73091224499223e739989128c539225e9cd0701122469012459211aa9344c9368b111253aa44663e53a4506f5)
(k 7 9 0xc9222b93444b5112f54f190c65ea4301101344c9ad8b12a4c93446353bd444572688d19290523455992bd8091140446c24c97ac5c4d57268885294d58c9214444654eb114ec9345ea1bc244ce3446ac85468311a648d12dcce033b))
(br 85
(k 7 10 0x2129b14f1908d2c6023d4469369aa86124cd1d1c47acd59220253a84c927eb10a7228a75090164963538ca14192f59a8b111ab90e6a12033b8c84452a46bd552d514234494c05195e880a33338890946501122d121242a345ca0250b563e2e52917264a53010b920e3e9fc667616550c249ec445e942488d51aca7368d599c062efd)
(br 139
(k 6 9 0x2432522210a631ed43091521aaa98883da67431ab3584bd44d91a244bd1ec23523330631ed1268a9e870112550a124f6221aa495295e94e6f0896a8a74698c15f3d9491a509ee02fd)
(k 7 11 0x44572fd1065c94f192422a62229e32f52662c48cb56430114e0c70948435553117a84485098d3b9e936fd8083d67e5ea773329e320bd80bf47a894a8511345017e8a12c45a9eac90da57af632a73dcbc68843b25097a93308753d0c53aa60323)))))))))
(br 145
(br 106
(br 135
(br 119
(k 5 7 0x2966f10119d439da4c224b9192f57c864942af15f3b14264bd6027b)
(k 7 11 0x3e45cc44252226729d35957010afa0a227c88115eb98489d2bd09808c913af9424e21f2931f33b242848ea1f2f58b9213e6767b3fd0c4089d8c6817a88fa5525282f564884bd5623252950894956f9425733503e6c28919e55c1c24cbe24cce2ad2f2b5c85c92d44be4948679569588c1e7a41e4a484486769598c90867ad9bca5a7695a4c46aadeaa9))
(k 7 11 0x97588932bd9225e9b50c04509ea80827676c72563dcfe32ff0975c8b949416250a8e77197fc545489d2549f33cb627ccf4d83a8754fd2c4fa3e2e4b11c666ab4b854a6c6489523572548a967d2d5e0fe7b2ad8e12e63cadff09))
(br 81
(br 135
(k 7 11 0x813fd2af910e1fcf62253a639ff011433d8c743b4482a7611aa71427f22e82cd4ef3d854a727cd14c731888a6aa1cec3e509212a1a1a6b2b26d0eb10d69d88f8a153cac9b43884929839ea92cd43f8b9285254054f433d93d026d2502f541c40450ca5363fd2995c94c6c92525489aa861220427f2542656ff11a92ca592137293fe02cf)
(k 6 10 0x21c2e5293f9ec63ac44ea521925acad729f152508a14d9499593a94b3c1427aac60a4a4c780858ae42c5eaf98abbc2c5ea04e9a563193d45059258a33259d89ccae4223e20aa19fcae12ff))
(br 131
(br 123
(k 7 10 0x27c64b3c9292b2b1f29b0f5286122c49f6484da55f220c3ea7cbf8caac7c9725149d2e59e4d488aa44cea719122638c7b0be44b9093e4cf0f0a1338c90aea139afc2b911284cecf559c44a4aba485095749588f515650d3594a86121c448a55f21c44891af5252a11566390f2fe529564894a847121e31d7e8d688509a32515e830a15f9c6327b)
(br 135
(k 7 11 0x3e5094093a7f142809a28d1094059e9b08d8091d2c5016492d25af525a46c05f219258bd4a140612ab15e22294a85251f264a544ec04222a126a52b93f9ec21c555f2ab1727f0c93e5566b22280b3cce2e4404a4be63e99aae5a2921ec52aae73010f64e45ed2556d14e8274a13f9ec6321c5cb3c508a1aaaae1271)
(k 6 7 0x10e4fa6c678cf4d9c44e9fe2c5560ff99aace2970814d90113b4b14b3fae4f6af07f3d89983f8f9c556c7)))
(k 7 11 0x1f284a04c72ac25a8d3e50955d0c2adf284a6c3d5011a2f92e4ce57a121732d0fe67172af1eb09a19ec232d13e53611a58d25093e429d4227d3f58c65562fc4a5422c5ea235a34302c86194a86924a5a22adf29b09fc15624fd42688bf0f539cfcd19498e27cbf55c64f6f7))))
(br 123
(br 126
(k 7 12 0x28450b24d12e412254a1e5fc64e243d094a9050678793f0920b195084653133c7d72ab048c645ea5df254820a714ba4d72172932f48d6889bc251917a828bd8ca62b90b9498a7424f729508a092231ce31912642881414f6a11421052da5d26b964cbc8fa3a68949475f22ac49ae482956a184855c7c9310e82956a12a697af63232487be4d1122688ab50c650a5242a74982a84f6ff)
(k 6 9 0x494689925c9c42861e5f9927b10a4a85fb464a5ca7c7a885508c92152a929720a12e6127cc3c649f2bf38aac284a96482ad0ac94aa4a13a55a84f9156c93890543d72cf))
(br 135
(br 91
(br 100
(k 6 10 0x2335d163051626b0d6539cc255463d482c94a7398a92549155889255aa20a915ccb41feb12a495929412c572163417a954538e21c5aa7a8d54a88d2557309)
(k 7 11 0x7f1cc9d1c4910929ae8235622a927e84919425fe4fce63d5254eac44b509a0962426224449d3992d27494a0a5059f092dae42aa5a26ce625aa95cb444e87324a9d548a52a5a2bf0499c5253d41ac3aa4cce955488d0b693109889cc33a0a915c882a45a2ab))
(br 106
(br 140
(k 6 8 0xb988a345194e31d26c9172a119212671548935c844a8c932ad62550da4e8cfab88917293338b13fccf519ac0db2f498931626d7f8426ae712e55697)
(k 7 11 0xf942431a521c4b97c8f584cd45052964a224b4f52e5f219e812e6128d2120e63bcfc28e5a8498dfe425332766b43897a5c67109979097f96d262e4b52859e2e488c2490a22f50b92850e1cd2b0755aa454992444978cf295090927619c9749d8421c9330a8425d5649c4572fd))
(br 126
(k 7 11 0x24cab12655a04c9126b9344a08639ee7628c5c8a1649a27b7f8284d13da9c63a4e5f3f14246497aa6d13e4b95e8b9172a1498a911948952d116327293a9ae4488b912273b1be5566714e444a129d0e0a1368a1a4a04c712eb94985cc44468f6a18b85ca4cbd11a3da85fe2a4444e619d5295093a9ae42caa73da855709)
(br 131
(k 6 10 0x9d93b5ca1c5095257e4a12240be47b4a97209723692d10b1afaa71122296be4aaa6b0938aac928f94452a3e49ac24e20a13f9ed72cf)
(k 7 11 0x84a0449b1c84919589197caaca1a320a12c9f29b464ce1425cd0e127b18e1ed720b9848f6a79789ca22f93242133518e5cc64f6514c6b18b8f9109539492e45ac64f59c92d08d259433dcfe4ac920a439192e67227f1992ac5fe464a49ea0f6c992bfc5493f649f2153a4db6128111950a759ea3)))))
(br 131
(k 7 12 0x6aaa64a82c44508a9152bf92831d4a5eafcab38b4428e526a8ab63b2418e51d7d920fe46cc488ad435662c92ac4fa5e5a25c4f96ea331e0ab90fe4f8bd17ad15f9490972ae7eb982850d242ac5ebfce250c942529dd867e52ca1a8ae592fd16a50852d9e55a84e21aa38b2455a84326a66a8a155d2c4f9aa639567fcb52a25c558fe1fa812853e67ad4559472ae869acb57309)
(br 126
(k 7 10 0x172689547c8b928450c759282a328b12a8c8ab25d722829ba045ea5d0550c24285926897210a50b2454942d18e8b92aaa0a0aa1848852f42347b82a84a308d429aa29c9397946978ccfc2ac38a4e325c8bf2ada2494b91734910938a431f12e55a1592c7)
(k 6 12 0x8564943371a2ab25d3331c9f8142649625ccbe333f4b88caa4c963b54464f52e56a509922d9194b9195fa8c466c2428e22e49fc667228c25593335b8bf0634bae41dd2d24d2e63c65ab09)))))))
(br 85
(br 141
(br 131
(br 104
(br 140
(k 7 9 0xa30772be8f4348c18f3b3b8712e63e50a3451e86998af9192351a7c8798e999234ed4651c419473b9f87d23441a74719aac451a665554d1553b9c49aabaa6ae63e277255088fd3441a755e25c7ed349d122459c57b53)
(k 7 11 0x31c272951c4b98ba8c2444f9291633957a8e8f4309aa2e9f94ccc15380a3b3b9c88d0af286a6a909c916a6c50b6b794c3c5c8f508d308b948d0c468c5132af4fa8c12263234c5228992448d315eb5394c147a92d549254b5315c8bd24e5488f1ed8aaf0314f6afa98972bca34fbd672414a12f457bd41ad5e28d8a7b1ea63a3450835a647b5797a24462952a37aa7e5323))
(br 128
(br 99
(k 6 8 0x58c644b546a912a42b142a4af518bd99c5c578b15ec8c4153e8787ea3254c3c649529f5e8548d548ca63f53)
(k 7 10 0xb1153466531f12a62a849dabc7e9527a95e24a9ca8e96244a315f3982833ca933a846286754bd4679094e51a425291633962952af91c5c4ed5ea18b1999238b85cc1450972548e3191922c4c94d8b129a918c8c97e952970e28c9522730546522246a9272715a9190832baa61e43c38c6492a52c97e99ea6bd))
(br 140
(br 94
(k 6 10 0x92b26a691067122c722c47cce31c674886747b26a671122b913e22c20cae67a9a8491a6609da999cc74183ca3c915c854d6a6731ce2b1)
(k 7 11 0xa18fb1f5ca448f95e42ac455ce6578b608f26516b9368b948a840e227d731f488831fe3392e519dcaf588912349f2aed550851ac427d2220d631f2bc494c5a993e6aa867ea911f588910ee4ccd6b19284e89d9850ac92a442a44246a69a91a54ac5062c454836a6a8558ced2d1622c5fe1522690a21522571223fa9c7ce2c7))
(br 132
(k 7 10 0x10645cc738bd44f952a109988f5195d4295042a6aa17e8710e2952e49aa0d6a47cff27c7a942a91eb1751d2c286520717a972b11525e99ea19ac3c162637a8629315cabcaaa844096250bd53e2544acc46292a4c572af0e2285314abd62e3158e0cef52549aae57b23)
(br 100
(br 152
(k 6 8 0xbd26ac71354f89b6397b2517a639c449d3e5eae41c4a9c9d4254d7a28c38a4f53a591796893a7c8bb3e4695)
(k 7 12 0xc73563902548815e8638b65ed852a2562da54a910a8fb1c54d8ebd38c94639354f89b2dc712a6a648c4f97a639520cebd21ec738d4caef52e45797a47c49d22bd4a89f152a8d4c49d3e3033549d51a9a45ea25a57a7c54c9f48af5720af4fcd44f97a9b3f420c95478574754621c836aaa54329))
(k 6 10 0x2855254d7a27c2bd3ea116d57c5c4faf646244a1abc489faa10f64faf60a0911853f6145e5a4b42be2e5ec8e62b9))))))
(br 127
(br 140
(k 7 11 0x11526a639a217aa79f8d152868a9c5c8d1539b62a67d0c324b12e53e2768aac4c56387d2849fa2a9f18b412c552a30f750828d9ea1549a26397b230f5639a23454a31c28547358a8bd27c5eb1e4614ea110a58af67e83)
(br 128
(k 6 10 0x3d4bd162c73447a9a28d17a3b9a27a91f2849f94a770b191bd546a910a518a32c642638773d414b2d504ee7aa8d523d5a2c50c9908a09dccf5497a27254a95a2b7)
(k 7 12 0x2f4629625382e4d153d0ca33d94a3144298c62a8d9ea109f9a9291fa1474167c265616f412845055258b164208b52d05a31f10f28d235097a282a9908bd1631725a5ecac5b9fb21648bd07ba1c154117b2368c944ad296480e2b154c8e4226697454548c5236529cc8da2f5)))
(br 123
(k 7 9 0x2629e9eac92a667a468a8cf455531905392ac9262b9a982547150b2450ae59f2b1fa2e53d3d59288829cb9a6d4c5895e4fc8e32bd131152c53d622083588b19894b5307d20d5f238c898a2af510691c6592c7)
(br 145
(k 7 10 0xd1192689393451a2a6bd16d9cb44479093250b1731d3623c9531c1473b9cb458a2128d2c4579ac5795c31cb188942a354c048489ac24c94a9093257a0ae628f62ef6754d1b396889cc05091aa58c4444521589aa6b073146da445214895d52f5)
(br 103
(k 6 8 0xb9494245fa6293646c0414632539a1c5e02951725088fca509444a0a23197e93f54c4aadc46a8e02a9)
(br 82
(k 7 11 0x992a58b110772f553190a198b53908b794b44949190b73f652106918cd4d7a63939143298b848adca9a76bbc648b93b444bda9ce5a254ca09c4444af359532ba3c47854cae6741adc4692d18f112a71f2ba8d5301)
(br 75
(k 6 10 0x2033f068b16024fcd131e32a318a7e8b90952a612c51327eb463e2f4d13f64a47cc72f4314715497a68bf6321112f51f8c9fa6d1a2214fd5eccc6391f4455268b160353)
(k 7 12 0x495192228cbd451a87012e47a8f5958b98ba54808a75c90629c5ca1317a18a1c0492a02570b7809ea7ed6c39a9ea6bd24a325ea26cfd8086b132a78cb1cc1868bf4ad9fb011a229d7b19a982be023454f17a19253145853d88bf4315554f6a695c249491d7eb4488868d56762f6131907eca63e122c72a46292a63952718888f5e851b1499bf4998a10e2bd53d0e2e146c53f41c6ab199dc04db3f))))))))
(br 131
(br 123
(br 99
(k 5 8 0x20c23e57ac6327d31464a54244e6418ce494c5878c93e454c457e464629224ac44de71)
(k 7 11 0x54ccf31b246497231543092124d85cc258a2848cac43e92a2447d13148a544292a41a84c6c99aa7c84a322c55e10329425ea1c4d550850ca423a7150c2656a92121c632232c93d9192845c953114f8548f593d245cc249aa4e38c6562bd0830859a9c63216cc90a89c5934908f389aa5f95f314a8854443d9321e50a9510a889c58a514c52643e92246952d50912686f2fcc6479c572f9))
(br 135
(br 99
(k 6 9 0x38b251125284838a646a8aea988a545887188b144892d25b433887b252215925712d3890af94d85ea5a71548969c48562c04444e24e85b292245f27196854a755ed1)
(br 149
(k 6 10 0x469632d152589a33912a5e8a9509a3291625c96d2a4f296c445c8f23453a344b996be45250215b3ed2562162a9388a9629495086aa2250aa4bd5c8b0cb5350f588ce42a6b68fd252b09)
(br 104
(k 6 7 0xe6314a95790128b4915e5ece45797b294ed4c2f4e22931d3e43994623c714bac65a16c3d9627cbd55e63)
(k 7 13 0xaf4b49695e3554329143090c64a50912f011eea654c7a8f5a484bd26028498d62bd17a7a90127a9cbd4c53c8f54e87a97280aa65a2e4c54042f6029d202c90c54050a4e549202798897a7126611a62a068a264a91e4910ce5798a814ce722bc809e67a9abd6a61c4a4b24648853c8c957a5b01088c24e2c528a1e67a9c95e0571ace240ce535848b196bd4c6f9))))
(br 147
(k 7 11 0x579427ac24146a1a99ab291192e46493b012bea62bd62bd0c61bcd62fd460430992569e6b7a98d5ef9071378bd4788f2fd464cc9998d5ed10d54a911404d13e8f52f4d13586d514d110a3e5ab331aa1a2954c9ac5cb3d5e254c519258bd457ae44a55e428912c4817abe42c49d7a8359f48157b45469f0715e95e1194053a389be6610142a7caec7)
(br 99
(k 5 9 0x15e5ed6c26e023e8e2264a94a87162c7c1c58a0e71f4ad5c53cff38901314955797b33)
(br 153
(k 6 10 0x54c56c952e6ae9f11e4f8ca7fc5c479574f8b9315fef908f5e862be5354fa5c3183e92a56d72391953e54d355e8f52e4c57c847aa4812544092a650854daf62eaf)
(k 7 12 0x71254b9314b58fcac5c98a9f1ea508f5152a1aa88fae45f93a6798aa12c462992315625ca7c7a9422e4c5162f528656a91723150a2a4812c43197e479c5eaf9aba8c5e8b9162bd3e4c6314a11354c9429526ab94f8a90f29f054a54d626d3540c5e96af))))))
(br 123
(br 106
(k 6 9 0x5cc244c4b9162f584a229f13184a22c70a19ea56256b98aa12137254f6227aaa4888c944662256a926295c2495c5447d1a54c4572f9)
(k 7 12 0x5ea56b9036afd42588f54aca4aaeff4c8f51ea57a3d522844bac57a2bd8f19050a7cb12fe4a9e8710711356a2a66d62a3a58a3e324645c9529f09b928548f7497a88f15e9f9ee32b15e8a90338f69b4c952950731ed3254b144c8bf3dc658e524b90e614d2e42b142fd2a214512fd8b3118e2a2715291d62c65f311))
(br 135
(br 106
(k 6 9 0x7164bd48bc041f47180b1c4691f5c89109558592717a88d80be43e57225a88ac284ae6569290904ac5d5f11485eaa9)
(br 136
(br 122
(k 7 10 0x99293091324d8f646a540713cd250958af44c858a655e1499387b4dac48d3cb44519322888f212a3a99092bd1a2868f212234aaa32932b11e38a569758aa426d626293d548a2a7ab12824d8b146dd4ce52541849410639393646d249ca8258e7a50ce75327a23458a6e92a1d14f223440b14a90799ec5ca288d9e881a098d5ef9)
(br 128
(k 7 9 0x4d8f626d62810e24d89b58af43d8c558b1c1e4e21ecb11e5362c58a164b91e51ad105299caf2b96231cd14fc639632d51aa44688723c40a15365495d283750d6a184a94b6510a5292b75a7cb4e24e440d058af9)
(k 7 11 0xc5414bd0a92658ac711ad117e4d8a39e972689395053d27a852825f9a29ea8d8af917229343688b16282a47b236ca9511a54ae42352a54962c584846d2446936d111a45552b92c62c49984b15f32b04cb1cd162a8725)))
(br 146
(k 7 11 0x4a8a12bd525ea3ca31ed0518e5e9424a9ea50cc72f44a98e5ece4e2254bd31d362c41c4aef554b241e5425e95e15f39292a09e42b962a97a854bd5460f2a12bc3d8795895e1ec572be72f54cb444d98a4a89b5e8bd3d4af688af54c3c95f171633f548c734468b140af3f8f9ea31cb196aa54701)
(k 7 10 0xb162b1c2c58af90e262b44324f92c692212a95c9a23e4549f258c258b2b1a2344e225458be4c72fcd19389695ed16289342438cb553010849c5920c690a6438a44578af4993a817c9213e4a9a57095484cb143891a9d07b4cabda2f5))))
(k 5 10 0x58a4e128f854c7d728091f2a41f47149b1e32324f9242a97a828592589ea8caa64aa3)))))
(br 135
(br 103
(k 6 9 0x22446a6d5f010a148602202b764a548ca02255922556a2831f27e95c444fc1a54e444e32b43ad58a1194067e0ae34c66568712b34b1542a9)
(br 91
(k 7 11 0x12131a2480a94535626d09fa0eb52361222e77a26025c8809ea4acf74d1eb3f41d9295222929721dd1f44632242b532488a35ea202b51aa588b15a90146bd512225254642d53f2bc054a3d420e325ca033b83aa4838a541ea64448ccec82bd67e778f50aea507b22436913397acfc9dc1d1ad1)
(br 127
(k 6 8 0x1012c450ae46497262a545c93f58943202c519252c665a1928cac5eac70ee31c35cfe3232431e03232028ca965a325421422656b214042c4d6538c9a6c65eaa9)
(br 139
(k 7 10 0xa15891a4f5930116a46992f5121425ea272b114ec98083149b58c044455284992f543c8c84868a85de16ab116a509434d456cc6ef58c25ea32477ac4508a97aa1e0289222688c52bc44952b580a94809a234501588ef29cb926a77ac5423d44ac056a7b)
(k 7 12 0x202c70f54c89958972d11625cbbc7e9357aa0229cd18ccbc50a324fe0223280d3490a22809338ccfdea14b2120e445ea8081d9731f3033329e333f9d8f520e424c97acd415c58992a77acfe460b17a9733b2032363880bd5de87)))))
(br 119
(br 145
(k 6 9 0xf5087234997aac4b918e588d6678b17ac6433d525c867aa56a2d4495214393318e32b17a8b12342251a7b11a5aa7d5e2e48cac462b3d4301)
(br 140
(k 7 11 0x834c4588b14196b4d04cbd5622031f2c4b54f90114b2d16a1734b7e8909534d80c7c27e8325d62f543cbc2249abd6124fe022a499202895a90927e2a69b0125e80bd506b7202425015a88750b3c16c9fbd55258889264cf29a6796d6a2c4cf50850ad4b92c45c962994b854d532d0b703acfd6e4331d521124ccfd62f522aa694da58295534da9c7d06ff)
(k 7 12 0xcf62a5cd12e42a654d2f5ca7d2e67c043d44b67a7aaa5fe3fc5ca7cb718a045959c46920542cf07e9ff1f43898b148fae53e262c513258bd4629ea98a256e152c50674090ea167d2e123d425aa0a5c7acfd0f2f043d0512b727eff14b1725a05b8fd2d2d4488150b3e02b5)))
(br 127
(br 84
(br 140
(k 7 13 0x97539c47d23c4b9ac919079a85aade7e454d53158e830b73549fac49a98e57419dc6491a22c8f1c4892028d324b613e58b152e2c52131d072d0b91c48b1aa52962892023ea34c92d883a247d13eb925ea093e58b152e15326cd418b4d52c85071f27e919154fd235a9231628f648c7058a24ae2c4d653cfd0613e46b1cc52c52ef509fb159e6a91aa1)
(k 7 10 0x47c9c93294bd5010cf50862c863e80d0419eb525633e7a929ea9790867ad427d8a58a5c5894ac780cb4a090747d254a84ab3d078094225c9fa0294d2deac90b994a123264a16a63cb602202cf5084a5924951758c04508995ac85eb23))
(k 7 11 0x1ea62a0e32b104896e32282b5282978fae464a4a0b6c923297119649194bcb5724242832d3d56ec94acac50923848b9494a13d59216ea5b250511a62c8e0317044b24a12649f8c84cc656209758a7d8a0994fc644c962b510640512405254ab256f2109723448e4284b142d923538891c480b152e26b554fd0719588c516296a3f1909ac7e0a9689910e38ac632975c87111221ce31924a47e327eae592c7))
(br 103
(k 5 6 0xaf404a922e46552a1119508a146552284a980ad42855e4f901296b74a952c9)
(br 79
(k 7 10 0x5c962d1202b518e24441ac66a162971328368c642e6562e66ac91195ca021729725a7aa0da30521280a520af94a0d4b648af1012e52e4d4a941c7e3223eb918b0105cc7d2e41b460b53202404b95a85c93144cb444bd5931722e68894a62b94045888296d72d19689aac458b45ea11b171722e593353455f23)
(k 6 11 0x27eb18c8349ea7128592a931cd1062abda263c8c3d562578af21268ac54223caf5a88f102af64c5c4049fa3ec94a88ca02b53255215e8315e3d51f46c15a2b7))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [107, 102] [105, 120] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3) h3 h15
