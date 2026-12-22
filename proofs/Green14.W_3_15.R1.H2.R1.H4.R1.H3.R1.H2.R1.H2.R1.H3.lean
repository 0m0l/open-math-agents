import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3`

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

def rootR118 : Nat := 0x400808000000000000000000000000
def rootB118 : Nat := 0x20000000000000000000000013ff240000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 118 ∨ x.val ∈ ([107, 99] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 ≤ x.val ∧ x.val < 118) ∨ x.val = 217 ∨ x.val ∈ ([105, 120, 102] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 121
(br 132
(br 100
(br 122
(br 84
(k 7 10 0x4b9c4bd2b44ad668d12e4995f05b1ae5e972fd464ac4e63695c65676722e9f88a9c5620e3175f92725f1516251caebe0ad1c65715256b38c8bf21695897a0e36979bd4427e714a841966d52b44b9c65e4bd4675)
(br 75
(k 7 10 0x1334bd2722a29c954545396256cc64f0b0b52c68e4dc5691f199789ea0a589fd2715b359f9011f4950f6872332f25e2569ab177c6c2ccb12b49a1475f2f92f0d63c96251d7d4e49d0b162559475f4a8ab2be97ab4b515f9fa5eb1388ab2d44aac458ab5df2b)
(br 138
(k 6 8 0x2d4408e2ad14e1c48ba054628d0b5fa3457c57a0cab51a444895a17cad1c51ab10be9587116658a3686245312c54193898a82a1a3e1695)
(k 7 12 0x8f071368f29514e1ed5e519564ad66911054886aa4d625195a612b655a16958af2aca34fcda156aba7f2b3d87b15a51cacab839cc4c54e29d6a262a712f4b5665fa8d1a1071b29c9eaac599aaa34892b42c858ef9bc6d2b390934092a2ad225889128c5895a9b9067b9f87b11a22c7b20d22af11aa306aa9d223bd2aab07b4aac43dab6621472b2ae0f27))))
(br 94
(k 7 12 0x2a440454c64da11f198a9194bc6c548a9266562fc5fa5d1585a4c264b92543cab662464952b62a20a4aae42e4c2ad4ba2c419264b841a74ca244973e92a22c9756aac1324ea3c29e0a7d8c84c92319236ef8685fcd440932b58087e9df454d5154f4bf2c2465222449d0aa9998c15724c44f656939fd0b12b939418dbbd2a26449e7a49e62791074b9855a7b)
(br 87
(k 7 13 0x23659a462fcb16a88da0c2cd158592325ea7dcc93a2b578da9c8dbbccb19156234a93beb6244a906ac54a9a3891106b153c6458bbe370d1660794c93b212b648d4e77a04ad9de613d8a73bd16ad25e1628d918b5cc482c651614658cc4ef22aa387b5387b58c66361ee97a2b190f64c95a5fcc616b90d5588859d43c9461ec655fb55325749ac9cd54e84e91e4cc9d6a1d55301)
(br 150
(k 6 9 0x77a44b125655a164ac85acc77aacea24e859deab2cd17311aa5a9213ec64549354e89d242a93a90b1661dd5641d5275156599273ba2d2a25c3da3c93a556b01)
(k 7 12 0x40454c35192428cc2c13566388a9538b12a52a5848d3f4af9c5732b12a54854a55662347b07195cbc8ac2d726f216588589c50111685a55667f0915984ecbd72548b93c83dae60a588732a498c9d2aef08d5c93711a714048aae49524afc4e8ef29cca80832a6b2b08a2ca169d5c8b313ab91fc59bbd1765)))))
(br 88
(br 47
(br 85
(br 159
(k 6 10 0x4452d13d448994a955569111dccb38c9c4a9112d88ad250d4f5053b9312470d57a34526569b83ecae0aef24648ce648cada231b9c85751c889965e9ae4ec5)
(br 60
(k 6 11 0x57cc50535493bd425dea2b6622aaad17f4dd5af5938ad5bc4495b2725e32552223b9430c293a7d9625dea7120a7aa344492e32c8998bbc49d3944898a47492730d46932c5)
(k 7 11 0x988e32726eef112c506d3b931579274dd2d7aa3498a1a7a836a3489629de26e22662ef938f51ea8d236ef11a44b147a9df27c08dc2b495316222d49d7a90711327275962ae999dc4ae3262b2dfe14755e66774444553af55f92710d466468391b4ce2e1f4f52564e8d1315246d4693141d2a1b512c5579370f59bc6c2748d2562a4bcac174b5a3c9ddf55)))
(k 7 13 0x1177aa5a4b5174dc2fd3962c8cf75b24e7792d0732de5b82c448a87382bd51a1cc49d2a5b30d6a0717a944d51ea3d6332d4b846a868cacd7f2b1de21a98c8c4f56a82a0c2427ba38b651d07195788310693cdc829478ca5deb1b1ea51d5f8a82bcf65b26259cde0a3d44adea96d7cb34b861132791eeb35fc2c25b3193a46127a98f7a189d99c6506274892564ce4e49e468f24e91a9d6acb))
(br 168
(br 140
(br 101
(k 6 10 0x12736cc493c8c1e4913289f3689c99448e0a6a9ea8a9c53a830aa3693a41c3693a711dead314f2ab11e49e4683838a3e2ab5)
(k 7 11 0x2fc7a9aa9717a314d549c8c5facc2b68e2fd4947c5477a6e0f6a72f646534d507d8aa9a1ed32bd22af5418389526abd52f1b14d1eabf3d85791e8d11e49afe2a598d50d5388ca930ca56af45693338bd52f0b1fe778712fcef498717a87d3bc8357857c9c3898a56cc47f8bf4997a57c8ca4c1c56a5cf2ab))
(br 130
(k 4 5 0x56c9c32e4e17abf56cc48d94d1273125e4ef5)
(br 145
(k 6 11 0x1aa9722a8d0eeaba497a65ab45f90722225c7311f1549cad1ab90ee65871354b55488aa4caf46c3406d46a4e564acae9b4bd09346c34f6235112f4af0da935586d2d596c5)
(k 7 9 0xad1668390462895b2e1a49dea710ad3144bbd53e12eaa994c512ef577cdc778e20f6830979ba3c49cf64ac41cdd2e717a90762ad44ce1a7a890bd4e25c83d62f311078bccc1113db169212e1c62a935ccaeaa1eb172ad0b27e59cae6ebf))))
(br 36
(br 179
(k 7 11 0x2bd2a8a89caba9362a34469de48d8a11e4f9ac8326e919ee4e3d62a1ed110f6f54bad4568858e29723572628c510b4686d49d8a939892f49dde49cb325deb050f61ed1a4ac4de567b6284c4f659d7497a669713398c5616bf)
(br 190
(k 7 11 0x1154f4ad3d45a8712e62a7acac8a9aa5a97232d5a354b58090508f658a73dad4ab7ac9c568bf5c9154145fb56623542f52eb580898c9c98a6f5d08fafa5f2b097a5e4f497ac2c8a92b0f3271124bcddea1562ae6e8925d6a2f49392ef52b60aef0da4684c596a4c9d121126d9b8890db2d5a8bd1b60a0993d8369cd272b5f846931524f75d1314deba2243dafe925746d95ce646c5)
(k 7 12 0x32d3e1ea8d57c9c0cbaac2cc54f888997553141ec9e1ad2ef577cdc4ae1619701156418f6f59389f21623c9f939ec6289ca3e1677a4e8925644a2249cef7aa5e6eb52228a9ea1563dcdc0f711aacad8a51d2f2ba5aaab2b1119cabb3785afca4857aaccb938aecc4aace455996576574962c8c2e5498589cc8d8a49c8a92f2b778c51970b0730e68d4a839a4e6d62a4c628af85afe6249cb32165aa5deb05)))
(br 179
(br 25
(k 6 10 0x8296a5f87b6289718a7b5e9052d48c95f38a5deb2b10149cc5918c58289713e77bd441abe331b12e3d8b525dde26e970a49ddeeb35fc2c95a461065193895c5447c9c62c8d6acb)
(k 7 12 0x11f110f6af15e1ecb37a8d52f5071913a2bcda32c1968f27e6e919ecf23bd1941c1410d5262a44a3c8765847a5493cdc8aa4f233d8839123daf43dabc8aa4ecb41ad485877a331b10b47b0c8c90185885c65de7b5e8714149ba668da57197aa5c3d5660c55ecacaea2a4bc2cf6bf))
(br 101
(k 6 10 0x4793f3324e4ad2724f233cc149f81c53a4496c73958c59989d264911222a89f36a264eab13f48d8a778af29cafa3e4eb5)
(br 133
(k 5 7 0x3bc8f25c578ad77aac5253d938ef2bc95afe8e12eef1025ea3cbf9b9ec7797eb3)
(k 7 10 0x96a6e2a4c515f199982f54e651ea7106d46b143d4bd4f9015791977a264eab1ea404f59390521b231eb37628972ac8314d9bbd451d06af8c9371eb1977c6c628c53881b5aa2a4611b58b493b8b52e4ad055a255213e77aacdac588825d5aab14f525158c89fcdd8a779ed7a354ad12f3710246915328f2a711a1ed6a2255624f3f20b5f4b9c48a8714bbbdeb2b)))))))
(br 92
(br 95
(k 6 9 0x28e5685c44af119256fd0c28a92f0b3daf40a2714e89d46885a543f4712365685c1446946234714ec549293)
(br 130
(k 7 11 0x24f6b24693b2c93c2c9199c978cb918cb93a169325e22ccb93bbc8a9664564e22a4baf6362bc2746b4baf48a9664ba6e938584d5265ea7498a644c93e49a05971912e2cc59a345a8de4b9ec77b0c11b15b7a7e222d44c616970f24ba7d9629c3c8911e4f69f0de8b0f24e8553ea5d7a16d2309d3d8ff59a3427475918714462a275666f1413e8714e91a0e27d2748d45a5d272b)
(k 7 12 0x95a4c4ad2628232cd4795e85d1e5972f2543d8a94983c862aca7995a4e5e22a39952596a2937ba34629151238abdc22b5797a5c598f78a88acbd2f0b13a1c47922af746a2d261ee8d578c51158d90b4ac489ac1eca3154bcbcf75e84553a62cbcf711597a5d97192aa839de1673725e7a7b87b2655e10b3be22952324ce472f3dd96b5)))
(br 84
(k 7 11 0x51c3424e561e57a256809217a9d65a9725e918a75982694e38b552e20c106b36abd423c9948506bd8d82a32f485aa9785c6420cda449325eafc7a8809218caf44793ef58d84ac5488a249f12a9761817f2b56c44f559ad46aa02354e235512354717a90714638a258a1ab0d40459a6e5fbd43dc38932bf91a0ec5a88579415ec345ec0428c710a3779ef1144a4625a57a560ec522290bd4eaab)
(br 76
(br 90
(k 7 11 0xc51229092e8b1de41d4949c734a8aac9c7797e9756891a0e9562c444b901254893d883a0c83a548945af4224ad2fcf612790a255659abc3f912839192553d11259bbc8ca47059c83fc8c97c1e4e4bc48d192b65e5d15b05097ccdde4dca8cfcfe85a1d2ecb)
(br 94
(k 6 10 0x4849d31496a3213c7932a5c257214dc8cc2cf6bf017e613d92142d2ead246c59591b42c484f624d97238c849c9d959ec93a568b2724b854cf2a793b2c4b89793c2e6305)
(k 7 12 0x2bc0f2cb56a5c4bd9632c8d12665a5d6657c644c65a262f7498127afc8cf29fc84f76587d2555eab08c8e2ab146525672b1670b3b89d18485a5ca3262a8aad26404ab0b31ee630b57afc0f7058887965885c141e4f665c8d4e28d7e4148385f919e43bcbf98c2c6aa169320a41d234043dc953da17313cb2d56c5)))
(br 72
(br 90
(k 7 11 0x558ef88a2455c1c7aa32314f546882bd62220cc5255070cb55acc3bd195597a899ece4578ab5e9961567b7a8f513d55a267e2accb466461972f0f6658571ad573d83c9c32c8d8692f7a8859968f49c8d8cc544f62208f35c048927a478f6955e83f9ecab7a877cfc268d64853d449674aaf486b559697)
(k 7 10 0x40449e82ad6595e7aaac29cad41c3dc8d1a48c85abc9195e9f82b148d88f1ea7908dbd506af0f611e7b22cdead8287b0d6890f69512a12a85cf65a8cb2cad4b8953d4ad15b191ea5693d4c52b0b09b9374a9ea799e8951f4ad82bbd56bd))
(k 6 9 0x25cab2fccb13a42c97b2c466163f5969f4b86d4849508dd052d4abf5562ac7ea557ebd14e1de7ecf55617a465573d9c8f50d6bd0d643b2d2e12ecb12a7b354c307190aae4eb5)))))))
(br 144
(br 100
(br 87
(br 68
(k 7 9 0x7ea173d03fbee2a1e49d0be8585cc429e8a5a88f174ad8ac34134aa11efb4288510a4d0fe8f8a8551348f5a813e9ab512755e77157ec64155fa42c93a17454e8fd0f6995a8a31d48b42c044296a7e96513a429ec42ac60207b4e4618dd1458ad61a274792d455a1616ef)
(br 86
(k 6 9 0x852048590a494a78aa2c45acc3ecf78c92349cc64351b24b273ecfe22b193edfa11e4ec54428f3318589d2174b10d9fbec2761a82c8dde7b)
(k 7 11 0x9118cfd1155a9324e922a710a4ecfb9189d3d8fb10a4e9233b8aa3c3f53248acc2656a20d3a22a59a44488918a9670b1322cd224ebbccb0d11b42d0a27432a141fd3a4297e462142d51e4d16a247274e90a653d8b517e28c9a8559c047d84e90a54c055624f0542c20c9d77c349fa47010fd93847a748591c64f610542e329106f85aa5667d)))
(br 94
(k 7 11 0x21a809328927e950268ca7b4ca3c4490b4aa5c3eaa44c4ca3e89384bcc616794a87e9ec859fa791161a4f6b544a9c3c8897e9fe1e4a93f57e3f4a99faac478a49847ea16794b83ca547fa167ea5d565341552a4150d2fcfc4150b3ccc492a321869298c5516ad)
(br 73
(k 7 11 0x119256fd115a09fa6a89525c898589d3f50b5f9413550b77aac3e83da16bf4287f216ef4890b4aacc0d142afc8f8c87d0fa449e4d123c3c8aa8b9eebf8587b1a23ea4a49d2b2b0d11f49582a1b3b0ca3e92b0b3f8ada56214950f67d34677050f24ed3b0d1664b88544c2ddeb10aa3a8b38087b90142cf742acda22cc95c552aa9)
(br 66
(br 164
(k 7 11 0x4caccab2a45192e4797e2970b59934589527d10b599190ef13477c8e0a9758851acd52d1216588b34c9193f54622d568916a59a4e454b354823d16b52a4ab2ce169524645c95c55fa464ef7f895bf47f3be0a11e77a2c3c91677a5e16ad)
(br 157
(k 6 10 0x893f4448ef59c2c598ad2cc943bd0b21689588ef4150b5987f2bf0b56cc42a5de7e8318fe77ab425ddeb10feb38284cace16d10830f6d125d62548c322d5a0658ac94835183fcd63fa0c85a656719)
(k 7 9 0xef3f41168977c2c77851cae0a85b442562a2fe0b31256858fd9b8972cddf191624588cafd4615251d331b12f4c9170b59c04216ef448ab2ce4a166ef1670b0ef85a26621fe859eeb30a345a26322cc58c1459c2da256c2fd4642d67570d23e90b9884497f0ba29ec4f5de8cbfe032d)))
(br 150
(k 7 11 0x910fa9d13a3aa2412aab29cf21670b4892315689232858ab77cc53a405195a93c53885a5556588955a9cc9a880ad5de2d632274b57e8599f43aa244c491478f2952028cad616970d14643e8d3014b8750ea929f480a5566a9)
(br 59
(k 7 12 0xfa1ed2a1de7b4eac4619253bd271844ac551649d191128abf5461de8b1ed2ead10b4c90b1f522b30ad2562a46441c352e10d9fc9566a904792e45c555a0fd4bab4952a89513125e160ff4b1de85a5e0aad3c856c541d4d54cacc2b5aa42cea4350b2aa5c42d2e3dd3f8aa555349)
(k 7 10 0xb30916aac40834b966d568aa40fa32a3cfd8c88f3bca929ca386a7432813d4e6744ad42d4b38583d93ab12ccb57782cd7f0d345529516a4a8939de794784129d3a4dc9529cef16a354952a8fd42cf3494b877bec4e912a713a3ca3d860554fe9297599274644392e4648cc5512fd11e43aa546ad)))))))
(br 104
(br 85
(k 7 13 0x52c65051165f9df0b13226477a16953c8ef42d3a2949549552039bf4ef42d2a791fa85a7485aa4b72d0e254a1a474d57ea1612338a757e46495bf4a0a32a97f901246ff414969192a54b0b77a4c25cf213e24e834554885a4626523779273bd2e79568308aa8921622497778aa48cef8e9e49f92e91aa52a42d2d52c4498850d3a89294e211144a729520a91275de25a97112b4a5aa52cd52f5)
(br 95
(br 84
(k 5 7 0x10a58a24519621d5329710a1d4854cacca5a163f92b42d194b50e2326b3ec35cad46a5)
(br 82
(k 6 9 0x859fca3132464e29320a0b63dc46860a369414224f73dcb6161f7572c64fa4633d241ee7b859f72d0a32ccaa126379fc714ecee3285)
(k 7 12 0x13e49bf41ee7b2970b4288ca148b9f64448524e56fd51a64969ea4c9261dc6a8fe1ab193889985a4d669d1ea2167b25daa20a990b31ee234307f3d92d498b3959f61067b0f659a64939dc6414d4c53e49d2428f633de62993d8a5a65670b4289312b4ee3285acd3ab1)))
(br 125
(k 7 10 0x3fcef3c8794f9327b03f9ed114ca5c0f2754b87aa0c7aa5d3e27cef3fc41cfc4aa5d86a91194295249c4ea5a9f24e8ca5d86a52623e9ea0714b52e95295520a3529dcf54e8938a99f86b07eb2ccddea324e8c9de971de7f9059fa2257d3f3bcff9d9199687f224a97aa0d0ab1)
(br 130
(k 7 11 0x25c3d9e44892e27649c64fd42d0ab30a49ed0a4c4b30fd2b6a5a76ef3d9e5860f6790ee88a5d32ad07f276ef4c93b8c9512371912d9d8ef3da36994b9273bc9197c98a16779ec4c63277a5c519267d0a4bbe464c545214f61ed2ead3cac427669618ba8b322ebe27d23a49a49942919091bbcd34926461a452ea5)
(k 7 12 0x349ec9d6a9652769897c3be969d9ed0ab12a41627724d3a1269d6a95f132264df2f0b19dbfd0ab31de808a5354529aa9386895aa449bbe221535b1df1b09927e36fd1fa77c465a236b1256a724c4c9622749b8e253a154a214a929dab3b0b14289d6a88b4b54a4b637010ad2650a1669d2a5aafd149a891691842d26568d85487b2655ad52946a94a29d0ab19dbfe3297)))))
(br 88
(br 140
(br 82
(k 7 11 0x12d2bd969108f21d969d1964ec92d2d2621c9f137b1a7693a487d578a314665a7c3dabdf6790a723e92164650be80a24a7578712158629c1ecb20f631ced1216c2dd8d5f4cce28f65ad49d9861c4554b6920851e6927b24d4e1551b2923d9e55a971120e2b50d244a143895a449e69220289578a90aa969ee85275664cd43071a8a4b4b26e92a932b24a9b8ff38ced26bf)
(br 60
(k 7 12 0x277590cb48ad420cca0c62fc8e8524eb521695a4ed5ac855196b5489ec354ca15a23aca3fe4a850833295ad5ac8ad4894702ea0dfe7dcedea970be4edaa2c74914649cee0a2767d2b42ac7b5792765ad5232314e658973895a196773ecff9d841bfcfb2f83893a4ed0a93829650bf5d05f65a74418834b8899d93351c57a9cbe850ae99ab5eb31)
(br 71
(k 7 11 0x32d171435344cd44aa2155e1ed3b271220e29d216622f49d35418cbe51d5f9da16464cc4e95f4310a50d3acb0ce194549f55e1643eaa43d4963d9c53b3b8aa0c256f720e2a1ee7d3dafc264f644889ac8cb0cb32c547b15e894892f1f7334ac4ecedeab50b57a8fb07b8583f7dd8caa42e5a0d27a9ed3a2d4a928e20e5ebd12f4296b2d25ea3bd63697)
(k 7 11 0x27caf3d9128515e779523bc4edde7b1fe890ef519324f97d0a8307b0f73dc8d0abf0f60f6a744ad43ee4685a661ae763fea29693b55c35a8eff8da5c519222668da44a92767da36854184ca4a7da76855f842c144ecaa96c2c27e4efb15242c6d2e24420d23151327b11b41a5c25ca79da256a63))))
(br 84
(br 122
(k 6 8 0xb3a5afc4b94a14a4b9c485a5ad44952b7fcb44796a5287127f1147438ced2e27e9da875912d248879dd2512fb)
(k 7 11 0x2fd2d2d44fcaf4493f3b97efb2222561625c4b5feb35581499f9dd2a970f2a57d8a514a951667d5fc945292a112790fa4a8959591341558952144ba2a255134114a797d87d11285294a0a557e1c52b2fc0c64d88a256b0d092cb52e528bd5a92d3b83ca5afb17a42ad5121674b2acfb42d7f01))
(br 119
(br 90
(k 6 10 0x38a7a22225e768310e4793252b2ccb0d15e1228323ca565c044b81499dcfd1b4ba0cd23cbd444676406362bdf623d8610b3f1e5564f4f54059689)
(br 130
(k 7 9 0x15a85122244fa52457c0433cad0a4ac4192e770fa988d2654ece4214f62629d4182bcf6498ef3f55849a752e990a5868a580a562730d19701329010ef49294fa25e9da1424d4acb7a828d0a4bd255a79)
(k 7 11 0x15b490d5a49270d40486c44216221c4771125692b6922286a0265918a488986cfe824443d52e25693bd51341111a290d6ac8cf2ab24a8a8cb4e8895250a2144f50142a243ba543b92eadb49152b49fa54a49494351285a0832d4a112af8aa44579314c94d59480da5128524a23e729d328ad1572ae9dd6e3a891f42b4f64ed114bc943da1a2151265a94f2fb)))
(br 133
(br 95
(k 7 11 0x202b512e52898d2d3279132af131224f2ab12d4293ab32622be7240525a5a5b1724a80885274798691221a92a024b54a85202b5125a59e4f625b4b59cbc1ec9527699d261a2744ca152d988991e64af7)
(k 7 11 0x732252f07d1c48996886a0298d143295b25112af3caac57880a5656a6442d252e0ef0d0ef010b9a64b9abccb31262a4cac4c4a525e92ad3cc1444852cf482abf2b11e57a968986852cf457a5a8980ad408965d7d1e1e444af4294f2cb4f87724a9899445662895788916a224f247af44e96a3cb2c496972d0929ecca44abe2efb))
(br 147
(k 7 12 0xb50ad3cc9427e3cd24895abd455857d2c9f853cf646cb5ac044e9434f55e2628927e578af5ad262a1964f5314955e7a99417c899ea6232d4a928496964f6bf697a9e415692254899e9eab58bbec126f54e44ba664a1ea93989392644ca4a773d60305)
(k 7 9 0xb527efb4dc5ac347dcc42b50a5ad245f96a1c4ad4ba6491a625292315a7b296962b52315b3115a388ada4a94c214988ab4829f6f5056a97493d89d7dc352e790968f32b12a7aad4929eaab888cb2ae021eb3f16b170b59f93b1507acfe2248d4d5662a444af16a3cbd4838b9fdf743))))))
(br 84
(br 90
(k 7 11 0xbf4ac26ec38889930e92ad075448b32250a2da895ec043a8895590b2acfba4820c854caccc39d92b2544fd3726566ad085bbd56276ef61a262215661a257b0d0529c48d98655a257a25ca50d242acea225c8912ec318620c854c87152ace77191124b8974f8889f73f27c976184ba54895588921c95a36c32ad66f5)
(k 7 12 0x890979fe6b9dc544483d53a3ca253e1ea3fe331513e27dea8941bec1323c8f58da0e321e52d22a418d7193e901464f54495a97097226963d444c3676bf1ea27f15294e212d92a028ca5cfa21426a945290b504eb0d10a52c043cbd512ab1667a8ad09585c943b9270d3d4274d23fc49c2caa5286956895a76ff7ac652e4943bc342cca538c6459bd556d5))
(br 128
(br 90
(br 68
(k 7 12 0x46d0b06b42a2c22d0a49dea3f427c2c8589f27579ec9f94b48d273d919979278e83385b2c42d962bc8ba7e4fe4ecb7e8779fe93a7ecb3d4e22bc77a7e8b42aac2b6717ab0c9a84d0f7770f7238c8af15f230d73f9395b08b42a72a5859592daa57eaf44585f9ec8b5e89fa2c8ea16ab1f6a5a4693a1642c85d2d7e7b5784b8e6551433bd0bad91d9193d9699)
(k 7 12 0x5908ba163bc658f67f91abe722be533d0f26527294bd42bcf6658bd32d2e214ac9c54a18c38a9567190f64b92a22d1b42d195987b5f8466467b2169fa46ada96bf254464a5afcf6b35789722c4792a0ff4b56c52c2d7e7b5e83d92e650ca388ff3f2da8e87f4796d1944bea31938c8c9e8718cacd9699))
(k 7 12 0x65659eaab03b8650ee9e9e5df235587ed2cab42d7e2fc42aac57a366584293aa555c8c32d3a2fc7d42ace32990f582812aaf3b9eb0534855c8c970e2a58c95b19649cf7230539ed4a22c4f95e9f9eccafb085919194fa0c32a0a2364ec8e3297097a952618457a14f6bf4c87eaac85afc49e1614a51195fafb2172d09abd53a15e5f0d68b42c6512bd))
(k 6 9 0x49cfd828fd7d8fd5f9ec5f8ad2252e2a2939eccb91a7c7dc2c7ea164750b2ae4f77877c748ed252a0fe82cfc3fc8c1973d398fd42d2efb246958d28ea16ef568cb1c48da3aef42e1ab5))))))
(br 126
(br 104
(br 136
(k 7 12 0x36aac5fa5455aa45f89f7dae4959722b4a97d82a5732b5f895264892a41b4755490593d149b854afc54a56571d55cfc49e0a24f055c893c144fbed5a27ea35f80be9f3cab424e9f4e4939373d9ccf295027e4ea362a248da4e24e6e2fe169955cc4156950a745957059388b12a54cb423a95559052655a25552255055ccfe5609555a249f8da5c216325589fcae0a10b42a657eb3)
(br 140
(k 7 12 0xb912623669548d52153a04593a93a5cbc45a5a4ec9c96c6c0d2d55495a30c935cceed29714e5c8ad428d51aa9d3165a20ab918aad9dcc42a51a46d2f25ef73b85ccbcf717e1eeb946c950515211b2f2fe56d549835aba544f7a482ac9453cb62f4b14e545ff3b24ab684c97cfa29e632b0fe2654e7bc6d0ab3)
(k 7 12 0x2b4b909996aac26556bf05450a9910ac9978a9262995facc4b55609996aae63271273bcff4989f93f4c4973c8974ea4d7e4edf60974c53242d12ab2cca996c749f8a97d851acd920b9274d6bf0ea92b25261f695ce4a72a41acb6ab1322649d9c8c94292554ace5b1715259a7625c24ea5a25deab132b324a80aa65b1b)))
(br 100
(br 128
(k 6 9 0x2e4bd2a44989342ace972f08925eb34292f57844cbd7b170972ccaf9e87722496ace5e2cc4bc957f0b0b52a5de2a497acd0a224266ba42a8d5e4657b1b)
(k 7 12 0xb917292ca459817e932bd67398b8af8dd842acaf2ccfa2bd5a45d1b1f611a7120657155cd442b4bf0a997ace4a15ead10a5e95f258d9258ad042d4a93884b912691f45aae5021490ab35d44f7428ef499843b8d52352611a6b3dc93429c41fcef4990a4ed1b57a0566292ad2e4236562b4bd979c4a4927524e3410bd2a895d44d24ec579272f5ca062b19))
(br 92
(br 140
(br 152
(k 6 10 0x6191b3b2bc2975919cf2bd12fa5a7695a4c408bf5ec5424d02264790ca454e29d5ec148a94b8e91132d0213b052fc795e8309ac35c44bd32cdaa50f24089f26506c5)
(br 138
(k 5 7 0x1964997a24cbd40cac53461d1c2fe8f4f4ee562f45e8979da065f51)
(k 7 12 0x2d46d17b0128e539268117a4458a5a8bd2044ec1427d02c513e3889f40ad4f62f48113b052d52f4d116518518d697a893b08154677473dcee17e9ccac5486b4bc6c9da5623d8649c35a5cf649c9745d362225c3c97e404814b9ec3c9ee8b5e897116184973c90f4726e8b89723c9f939acf76589744495a761c461ae9145f8f2bd2a526a509da36af4c85b1dc7bb2d4a20c9725e8292b7ba3526b3)))
(br 130
(k 7 11 0x24d1b22a8126e9797e4bd492f493a589313acb2be4e1245297a4998424d2a46bdc49893248a51965eab4c28b09340abc5e88b4ed2632cbd2b89332cbd4195e9d8acc40ef2e77b459973193a3611549d163108b9cad427ce64b9474589f1168d499249f927988a724d4a29c934b9e65711)
(br 125
(k 7 10 0x52a2acb10b1e57a658af46c57c2eb242d7f310bf4c93f1e443a95962249299492afd7b010a92256a1e55a2254a2629b9943cab48aa361ec9f9fa2494a3613e7b22e57674a91b2373f4ec32895294f32b519294c45a8f2264a551cad7f11)
(k 6 12 0x65d2c12e819e92a7bc449e95e65c0424e5617a13abda584693aafa4cbd95c541e57a57857cbd3749c2e6252c2f4af3dc5c4dd1749c2e020e64b897498552d479132a32a293aacae22bf))))
(br 128
(br 84
(k 4 6 0x119558ab5fa942957ebd0898e92f2fd4ab5)
(br 68
(k 7 12 0x8da5c4fc79a488ba4e9d65aac97a32858798bafc214a58c82950b93a2e8daac8da4e96bed2a46429673175faf40f6af4cada32c4a90a57a64779119f89557aac8c92f8b9418daf6b215e9923693a962567eab8e8af4a52d0cb2be7a812f48e81e53f3d9174b8ba162967b22e5e22c7b1166b93d254ab5)
(k 6 9 0x5192aab10b4fcf62167724d4abf1f645d7e17e7b24cab25e8dace32d51194b8831952a057cfe2e7b12d4c4f70b5faf44392a45d1d5f8bf4b85eafd4a216852bd66b5)))
(k 7 11 0x81292ad14a59c6447556458f659a544155a17e9ba96320714dcf64fc1495a16bf98af42547b5a8429ed7e55851dbd3910a9c9edf63ec77a7eab2fd4a257051ee3de3a3dd3e3de16ab216bf98b141a56a6a8bf23695bdd4a4ec7928d2f2568d93755bdd020af46daab32369d8fb15a08ac9ee5f9f6ad1f62369ba56ab2b2fb448fb256bf52b1425cb35a98a1ee7126ec552c6622a9)))))
(br 138
(br 100
(br 152
(br 72
(k 7 12 0x14e12657a8cca5ca34bd0b17d88f85a545e8a321a9321aaf328bd4a859a34bd255eb251264b43fa4d6612af555849e7e955e9c45595e45d2f51841abc24e9641956b3328ab2cce22c436a6aa34490b28cb32ad2a8514e4d50b578e2106b11f649a9d12d5)
(br 78
(k 6 8 0xbf2bc618af3da3c4aa1a27e95429aa4ecaf569543554e112a357972434b958a342bc24d06b1328a74484993f42ac52a1873b2bd5a7f)
(k 7 12 0x2e485a241626723e16950bf518a34bcf7538bf07dd7d12a35784aa4c32972af58a344bd4e216ab4a8b329d1a0f74fe72a8a4d62711465395e14e49a2562d515e5594602bcfce285aac28ce285acd2a1546342c2f92a812367b905458a3a89c55a045205499c855a5c3f97e931fe7ba8c8fa89c4892b420b2d46e4e2368f85a556285)))
(br 160
(br 122
(k 6 11 0xb52b4b128ca725aa8949a1c1c12a8ba1a33332321c446abe1b2f11e25a8f2bd6228e855f90d97c2c589462c5065392a08558abe93270939d897d6d25358a37d821cb12cc9471a8849d2c58bee4f3f)
(br 134
(k 7 10 0x92a4e169d0d2a912e2197a0eaf717b1b1265ed15527113a469aa234ca23c51a2c3495e9d05f57a355a1aa834483aaa4ad11a932f4e21c44ec644788b1ed3a49c2d72610a3329122a50b3dcee1fc9dbdd262e495156f75e93542c47c6429e3285a2492ae55e91)
(k 7 9 0x4fcbd2bc5797ab927e549734915e2bc5a8aa54a569208f28d5a615cc1c2a55a1525e9c52224caf2f57208b5698422d5ab9a4c94568ad1eeb5154e20d2ad14930a242f56a1a50a71ac85e9c447995224d42b4c3492f57319)))
(br 88
(k 7 9 0x859a425aa4a14e325071548891c5493b88d1ee4ec2d262255f0d06724c36abd1ab902ebd52e568af2e456bd51a2e53a2670b0a3a0d5f1b2a2578af86cecc61f65ce36af2572d16a15a6942d247d8a8cbe161074753e36f525a2e53a5344696a4ece61a19c5a90aafa4ced1f19)
(br 168
(br 140
(k 7 10 0xbf46bd49288f28c7ba3692ad2e45a89dd255a2767fa8cbf14f2f7a8b516aad5ca0410a46d2e5aa192d126bd16a56bd65e4bc5cafc36bde5608d7fa8c2aafc91a5685bdd05a49c4439463295d1b4438b342aa455af4e224caf2f57291)
(k 6 9 0xa92f4156922748d2055ead11a858bf7d851d260e2f64ab909323d524684191e4bce2a92b50e2a4ad1525ed1a81097aa67232a445495a7151885aa44a6924bd0238a357ef5))
(k 7 11 0x49492d242bc38e04ab1911b54a169489da8cbf8cbd44a854a8cbd2564a28cfb1dc35ae693216bd146af8689528d0b4bdea41cfb4945492657c3446a5ef5948ab28ca7146af20a7b946630e3290af3d9868f14e5185d215122344e9265e95f395c82354f2f2370510aa311a4297af738e063291)))))
(br 92
(br 140
(br 88
(k 7 11 0x5fa4c5fa3c4bab44ec934ba940e28332d3e4b8af32d1a2f4af32cc611a4bcec46b2d4a6d126578af658975e95a2f51e9112e0f6972a841af4e221aaf19ccb06d659c51a32d5d2730d52857883658719dc3438af51e9d)
(k 7 11 0x2b48d10ba8a944169e28d054784693a234ad48c365e4344386b5197f5152cec7b88351abc11a9d43838a760a15d4353a87414234daf752b2c25cbf2762fe570da88a3408a34885faa30d2a54a3dca8a0a3fcaf2cdee914680d68d86952510bfa89849120a4355d7b9465f9c53a931524e8914b8499067115a91828917b8a908338a757ebd))
(br 136
(k 6 10 0xaf58a34f712a2c51b2b1262c51aef1eeb510b95952bf1621b457ac4bf468af2fc5f9172b8585aa944b95e45a54a311a4c522b1778952fc4fa8d52fb06713e8b959314ae4e08b48caddf05)
(k 7 11 0x46a544ad26a3256f707bd461a83ad49595e1c46149afc1c4389849149e0e525df050a357848a7d96fb056d659632d5921646ab52a5183d906bd32c1ed1aaf588af116a508b38a16ad19c939de858e29308d498ad5e8ad42d5e9124e858cb2b45e926719a95f1263daf4cb2bdde9d828ad09d49849a757a711624e92657a345e95e0e29d49c2d7f31)))
(br 88
(br 140
(br 71
(br 157
(k 6 10 0x3ecbf1262a5475f20e0fa43156a216c2d9f55f490e22fc83a0cce578999c4afade1313892c7bbda0ccb4e80c643aa69e97a0e370d)
(k 7 14 0x2a27129d0514f093a7afe92f70ef57cb64ad334b871257255fc2c0ca5aa9f2b49dea2457a24e95bd495a4f492a893a66f54e824aa9acd1e5a293434cd5efb28e29e9e999733ed5e0592a53aaf09d2a4e23eaf44368ef541c6c2be8e4ae9e9792b49d2f5a93391857a932709da3a9f337d92f10d4eccd06cb))
(br 82
(k 7 12 0x893d486cec3dabc36842a349751846ced6654526711f64b8a95fc945a82f8cf5d2050d4284ba4cda11a7b57a9c4b9260cf4b2d4977a95eef1125f82fce23eaa65a48d0b4ac5a8ad4b8935fceea2164858b67d2255f4915e2b52d14b16e5ef70ee49a746705b3dabd1a0f6a721d6acb)
(br 49
(k 6 10 0x234bf25a974bc5257f4317f33286939279194796bec25f5da189191b2c20d5e11a4b8bd41d9e5e494a714e5793e83a79515345194f4f12f4bd5ddf1b0bfa885b5785f99c97c6c5399641abe1b3b)
(k 7 12 0x2acfa9315a9707d1c5266595e1c4ad7aa340e2f546ad4418b32627aa0cca3e95a4ed5d196ef1ea659275138a7427c71418ad4b9a4658578e29ca9d6a890f50baa7448419dea314e5f9073b1562d97a57c94fa2776d25a9dd645a8fa4ebd4e2a9))))
(k 7 12 0x568ef4abec7d97e3fa1657c57e7e6d2be494692b46d0577ce42367e235ee15a9714e4aad4d20bf4fd2b411df051072fd2a56857bedea1ee578fb9fa54da8d2cd242ac4fcafa1a16fb216bf988a1bedea4acf50af46df731779232fc2355efb272579eeb5a4a2491a564fdf63ecab2fc912942a8bf529c64a11b5a95115f4946bedeaa9))
(k 7 11 0x55bbc7aa0d0f1b08f20c5594a712b50e5fd4424697a575142bdc46c6b4b847c6d067b88920438902835faf438a822a2552a269294d6544a8db42ace2a50559075138d650e2b546d517e3dc3dd86ad13f4192a5fbd56b11))))
(br 123
(br 84
(br 136
(k 6 7 0x4952341c529662cd6a4e492cb57f0b1519b8b3166b516653d6a62a0e331b23a6291b113378688929444ad44dd1252b1632246c54b64aab)
(k 7 11 0x68c950b035afe4a1932b2ae53071a22766ace51b2561ae765992b4ee6b2964c342ac9ca5e9bc6c49cad4a2d44d672a8cac20d5f1b5981128531692ab1392cf51918ab528216935124b2d59cac24ab3968ab5ec6dfe2ac1c556a516a2d65e3255e24a775face160de930852d6922d57292c2c5269627c4297abf0df4f99aae0f19))
(br 90
(k 7 11 0x6aabd2b21a50d7329052b2d02196a55895125a9111629596b90f6418cb4b4be197071ec65a96a2b1a58832c4589735d0c93d90659d442f8b325f07a8b2cc224491a5a48c47c1ca5a8ac50b1923283899a471912a868831c4cb8ca649da66b9ae8226370d2468d907296661635d96c650b11)
(br 156
(br 100
(k 6 9 0x10542c3449d95e5ea466a4ecbd0ca6aabc5bcbf95a76170d0ca2f60a0a72e6aa650fa5cc153a17c4d5062c51e6511b51956710ab489627d09159b450b19)
(br 104
(k 7 10 0x41c42c44539255c89d59849a754a29c4ae62b3137495664ad1b42d2353a950a25a9d314265664c5628546d071923242d6226b2511b0d4644645994b2549c2d3a4ac51cec104f65994b0b26e92c35111320bf315889b9ed2b1373d95d4ad270b52c650abf)
(k 7 11 0x46428d7e41d3f55922c510b988ab2fc55c1d8a414bf8692531465a941947d828cb5287b20c41b2d8a911371c4cb8285f1c4328e2cb52a4a9d26216cbf5286d2f5053290762883a3b49928711f4b78cbaf9fe8d196830a52ce1695afcbe858cac42460e88883c952320ec513b0b828435268d42d7e11a5ec145e8af65b1412705295962fd7a4348dabcb8aba2cc5f2961acb46a7632b9)))
(br 150
(k 7 11 0x46442b142158a928314a53cd742658a52a4b4b1073290762865a36832fcbe3fc83d264a858cac4089489622acb138a1632c90c58292585a32106b129c4eacc8c8314f6b13cd749e216a712583a228ca16b13984c5330b1499a94946d25a89494c61705262494c5acc448d8a52cc57d4f318590b125599634b83c650ad1)
(k 6 8 0x107444ab1296890b5cc1410b3182857cc61ac908d4350542d72247072570d6890542c4ad1298c35929d)))))
(br 84
(br 89
(k 7 12 0x25b253d492c2c7a8832be823d5a30d07f29e767a8429eaa7978853d5de57858bbc5a8871dd1a554a5344f5378773d52f2f858429eaa721c64a8c68ac5ff1926e648972d4c93fc64bbe5a5791929697ad44952a4fc3a90b2f51b25eb0113f3bd6a0ab77ad52a5193f1ea8cbbd6311)
(br 81
(k 6 11 0x7ab243465a27f297abec9d9ea27ef564c3477a7625e2c5df4d7a94f3bdf612d929aa29dea9748c3b8b9314d6a57fc642acc92243aa5ca5156ef968ef3fc974644bb25eb0113e3ee7e294ab29ddf11)
(br 85
(k 7 10 0x434779fe3be17191ead112e4494a578977ac044065a1de7fc6477c05ea31622871ea0ff9cbd5a21df2d192f580885bbd3f0ef9cd9e2295068cde22202889a28ca0c80a32289de461fe774b84f95e515df1127296c0496c6512b1)
(k 7 12 0x10d4450121a80a5a88b44f510e2447d3d563191ea2f4b17d90d405928c880cbc8725413e531de02688918cac6466d0bd80895888ee4344fcb51168858af41a562b50aa34b563227c8cb549689f9df378887153632b17aa5c7da1a091869eab188842ac6021e46aa1c2092225b4d7aac632891927d8b11ea88ad47f9119fbed12529271e4688254fefb88cfc254b17aa32ff1ea868838c8f580cbd2ec3))))
(br 90
(br 128
(br 122
(k 6 9 0x12e5994b3924f2914a4bd67190978cac42556625eef0f73f4bb243bd2e1df3d5152d4284a87b58da64e1acbd2553f3be7289)
(br 94
(k 6 9 0x4f44d478e2910fe5892a459069932448847a452e52c64a09270754894a859ea5a1624fcd6912967289)
(br 87
(k 6 10 0x99325193144c90b3a902b91325593d4b53927f5d3d8449ec8330889429e4558b34ca54081166728f24e85a24f627eef0c99ea9e9fc9d1922506b1)
(k 7 10 0x192ef156598b34c89bbbd3f14b4f9c8a553c2667e52912b129e44a564e4652723293a7c2264f3f10e4a962ef4bc444fe8a4fe729684fd566d0fe629eca5a78993242553264c9c23d4a59c2c2c6724c992ef9e86b2c49542ca289596a72ef4485591e59a449caa21635396a963285))))
(br 136
(k 7 10 0x20cad11942e6e464c5418b32175977a1c576325698b050ef49e7e1df0b59a548598a8c9de24652c664e27d3f3bd2eb90ef44852ab27126f0b11256506ef8683da64368f739057ce556896284a94a20c951c4ef4bd64b4a25ea4dc9192e55a9c48c89a7a0c41bbe32b1)
(k 7 11 0x82856bbcbd162af044ac55e3bd7b3986886bbc12e7182d444ba4f297ab2454461ac8812cdea15e4292e8329c53c8c429ea57acd22294a725c41566af5c877af4f54b441912d509f4194e47841a9d121072f1aaef4bd343fd065390d6ac8c368a75784ddea8f61a956319)))
(br 150
(br 104
(k 7 11 0x91b144a91a6290b2653e23a85a2295265deab0a39793949c9cb151e1f53e4bac493a3285861c2c4bc154e53c85bbd562168ccbd66911dea596246527296ef808b33240b63bd2ddeab85a7485a0a23482b0d4e41442e332f5983d9662251f4f2332f10b3d9512631941a7d6285)
(br 100
(k 7 10 0xb348962f5464579df31071928912c5ea14eab1ea4f50ab37787aa4458a1632ff07192842d66912c5eb051122f52e4c64e2acb3428952742ccb24aa9e8c8b17aa16ba1ea952bc5787aa5556852a697a75df01)
(k 7 10 0x9510ac514a10aab4c8a51168514aef20a4b91641a6449e0a418892546b2952e464ef55a457b0112a20c7da56856283d4256474faec9c5582727ba79e6bac58084192eff1f653d56444ff4192e6d1273fd4d419254baf47d94b51dff2b065528857a8831e4856283fd2ea51537fcc54da8d7632b1)))
(br 156
(br 66
(k 7 12 0x3144655e264af2ad8a0d7192164492aab12a41835c655622c4ea0d33055ec047791298a1a2acfb6295d3bc8594f6294d5052577aac535117795b0cb3f53d8afb05faea17058088d3ecab20c53ebb110fabd059912ef20dab3b8cac4294b1106778a7c34ff53b55118c877ac5f6d10914c47115e5e9f4d1928893442c55e414ab5e9a27d8c90509597c2c77aac414a348abdeac9)
(br 78
(k 6 10 0x29e7f9df1910d3fcef8cae48cb443be1ac9091bbc2acfa4c507195897249482c64448fe8ca162c5df0d64abc3eda2f51055c889254b96481edde970e2ab099418a538c1602bd)
(k 7 12 0x3250514a628b13ec648290d46482a33015290b3bd2a414955c84fd4f36a8c14f80c151958a0c162fb8ba358b1110b3eda21064b9f47f8d577aad92f514f3ec83629724643dc143dbeca6a0c77a3285aad624948699486a330509fc14faf507d86b5592af0779ee021eaaf1ea52a5e324642bd0642d194bc060a216254f577c04829631955905106f51ea1f471828ef4aaad92bd)))
(br 78
(k 7 13 0x20a98ae4434fb428fb7ab44058bbe1a85cc55e21697cc57ac907f19255c2c64bbd5e7ac047a838c14995e87d23c779863d9e42bd4a7a9668d24659aac868d557882c9d7a1f50a354b37aa0c9294a20cef1c5ea3d5aa975890d404519625ebec295fe868832352557892a0c58a5d7b195c8529ab190f27d93b8ca147dbd5a21a256a149288323ca3416321fd0528e02af105809195caf59351)
(k 6 8 0x3bd6311101589a3410d186886ac477cf623231a2808c588bec58972688b980c14494b0a4a2174b98c355e224ab5e877d2cff3ec57a5f0b24e7796657ca5eac9)))))))))))
(br 125
(br 97
(br 126
(br 104
(k 7 10 0x82851a364c498cfe227955a5410f3910f1942a74256be8391912b1514647c1e760ae4acfd1588ab42a27bc5519518534d29520e4ba7c9d90b43a765a07951a5622b909528c87a36d54b89393542d252d1467bcee0e4fc9aa82852431124221d3a7bcee2aa9)
(k 7 12 0x3dd4a3de0e7115a5ec845252a56c450113f5485493b191194962a23e0ead9d83e96a54c644962a5060ead42b2412e952d443c545ad86522a551296818c829283c153a7bc55199890728e54c64858f74160e13b46994a53692b31146194b54392b019689711ead0ca2b62a455ee14e4bcfe0a8d11e235ee2932b12f3b82a9428cca0f2a3959154fd3156a562227c831314053a8720a3ca3c4e94e47a5d7ab9))
(br 141
(br 94
(k 6 10 0x24f294648901e6425a9c6b210656a449d25c5d94e8f8cac453831a7cad489012527110547c653a49c4ec662ab925221a894444490653c650a14e8941d5aa9)
(br 122
(k 7 11 0x454aea2b432862266b211514852d38890a149fa75159284167e855388f14f51d568541c64468795586d2154a21479588484a39caac4a9ee51ca53ad10e24a8895582550aad10268a8c42ac62a4a4255ff31107190852b53e1c5362c51e454414fe854ad456ac91478a851aada2107478c91d156ff908d5156a52571516b51d0f3f888569064a90738d3c538d54383f2b4714a9473f15a51bfe52a9)
(br 136
(k 7 11 0x21e8c84d92e8725512b512a4555a10a8aa2490a2aad08aa250e55a56862448510647ad632b10f212a792147bc568621632d114a4a856d1495415221b44a51b518a812a97a89fcbb5aae428c8aa1e8e295157b8f714abb1129f11548d0e949fe9e878950a7449a25c87f21d2a6d0956aa0e7ea9)
(k 7 11 0x464548a708fb694e5f243258cac47b8952c4a91219292a44ab4fec915117e323a88caec529fe7f82b4449d12355522a489272939530128e7fc656241436a8c23d767bc1c7b8a95196d7220a294a93490542a7c4a6868c90110b192ad051ab29b38d5254ab416a34f1075dc3da32d))))
(br 123
(br 131
(k 6 9 0x11564864cec94a234f549bc1a32d1464d82fa8d53299dc3c25a949c4a9c64ae2a411ad12e423652a9afa8cbf3f272968bd5489ac5686324d1287114643d6524955388aa67e9f)
(br 106
(k 6 9 0x3b8fe95225151493d65292cfc112ab7793b9fc8c48d318e898a2498ab62ac912d8793b8684fe5a91aa6222b4a51925b53b41aa62ad1)
(br 136
(k 7 11 0x8ca9c53c989967295232a1a242262aad1234689fa54a7a18a1c3e32214244854ace45691315779ec113434661e48ddea308528d620f68510b155686d2154ad1077c552222a8727d6a244779e546b9052617431ea6895b371126895a51cee2a15b6b14e4190f0f4ee7e28c2f8fe9dcfc4a9a2568ab51bbe46a9)
(k 7 11 0x324b9344a910b1917268a7c8c97268bbcb5a4a3d4a6cb6861eac92e42342faa67e8ab46770f10b4ed298a9691e4d10f5448b58aaa445676c990853972bd8c88ac64a92e64a20b2119268c551914b251931d19243515689520f24149564c8464973153481c662c922ad142cec8abd672ad))))
(br 144
(br 136
(k 6 9 0x3d485a244a8795687a9e49f9fe862868f8584aa447c912852d44955a7977ac4448a7c8d3f4a8895195aa9050cef3d9e55a10b349128525a9faa44f8f61dea31ed56794a877a1451aa54ad1)
(br 86
(k 7 13 0x27244a323c87992ac49c8f2d10fe2261692b2442ca2496323c83bd1f0b64be4a78a53e5de1ecc92951522a42be61e2d427f31649a254a54648f242a9c2144391eb54484eb24d13d9f2ef9c93f274429e4479de1fe7ec992cec0fe790f9224aa3e53a3cd0d62f51253c8911e5f23e43cd0d52bd)
(k 6 11 0x216f917a1550a464bd4e8bd23287bd4f2b13245293a224714287110a2927ad7d3b3fcf27d928850f2f568854a544aa1592a3)))
(br 138
(br 88
(k 7 12 0x2f42aa146497a9d0ee344b9968b94e87d10a969947c952f592a8c488c9464f92a8910a74963264a167e3251923292be4649f28c939464d33b232f54eab45182551e51cecee11e469532b7a8d14650a46442b465a1ec8f3d4345924ee32852f53a2a47a8a99db251923264d6464a33059fc1c23e921f33b4dc54cadea1948d5c84acef56522433e55a0dab93465a1fd4320aacbbc689ea51aa67f11)
(br 130
(k 5 8 0x3bcad27e3086111a9d98923071231112a254b983842cc55ac9048ab6769690a13752bbe22d1)
(k 7 11 0x2ad9222552d5028aa488aae9d88691a88a92467ead137495922f5724eda211256b244495aa91065693b4b552d16ad2c2f55a41c2149d98ab5924eda211e3bcf6b988a5427512568ad549390a248cb5115c82a92d77994529115c89f4fd520faa915277a255775688489a375141346ea2a6b33f2a22a67e77232a49a23453a85061346a21a2a99fbd592a3)))
(br 150
(k 7 12 0xb904296a892a4d19e8a92e454b452b111525c855aeda307091528955488594a5489741d769568b542555250d3b202690a952c45724eca195c4fcf9b5aeda2a317a0894ad0ca1a327b2322949dbe6168f8887cdad2544493d347c9ff434ed4650c689723891ebbaee0eb1)
(br 136
(k 6 9 0xd10d13ca3a8cac428d729485552a8cac4b99ca4421d72272952251d11f1958ad47ca0e28c873381ad46a53e45dc1cf23e45dc1ea210ebb29e7ea9)
(k 7 12 0x3446aa72f920e244d16aca42c4652967214ea96a9075ac6452a0e29a4ee7f394941ae7707589494949f86b83c65924342b5631d20e6ac65f228d0d13b83851cee731968a14545aa588b514f3f04aaac54a8e7307648549631d7c9072731d68bd42e4b12a64a2c60ebd))))))))
(br 81
(br 85
(br 100
(k 7 12 0x1252ac8450d2513a58912d52ac544aaa487bf42a5aa3f4d50aa49dfad14e921454a94ad2422a71255fe3dc8c9414c62a909557e2323f521929543e4e2879d8fd162710aa7ea242aa5692851126887720c5262a8910144a163240441b444f6424ed2768a02897eabc9389f3543e4e2859c89487b689c43887158a14a1906286714aa462a27c68963153e552f5)
(br 104
(br 87
(k 6 9 0x9d94a425d2642454a154a5107154ec64ef27290b144e84ee825547493927283159da7493a2e283279db15120ca4a95d32fd)
(br 122
(k 6 11 0x22a1127cc9ca9153158ba7c3c952bf1224e850cd5a0a44389aa57e929094357c8d9ca75122444693938a75f23e49c9ab2723a888f996a728d272c53c8b1112d527288a35530f)
(k 7 12 0x82c8c5292a49d193bd3a5453f54c5493bf47e84ec7515486870f2364fcbf28eef91cb41aa389531522a8cbf67e0714e9526ac557e454f9044dd62a4e9530722a5493ad50f25144113aa538921629331ad53390ae35bf61f3b1de12aef908952945292a51d12ef8a84550ed50554490f43b144764295077448891c50e46a95522632b45d3b2568dd1c6a98a4a952a289598cfdfb11)))
(br 88
(br 144
(k 7 13 0x20c405de8c9947c92e7115b32d019a857ce64e4fc56e7b0f2be864fe323ddde89080b2dde8c8e29d13b9290f2be91bbd1b1f325428ef2be7bc655e3e48965892be5ea7d04f9e4f92761e5eb1992844919495f2852327cbd4e227ef9286938558ca25960893bd7ddead0e2155123e897224f915b8ba769198c968893e4fa5b4ab3f4288bdb47c9127d1232b6864ed49112af9cc748d8f9a1bd4f2c5)
(br 138
(k 6 10 0x13177a247aaa4494fa4489d5693b24e4ea5b437abe40f730a1cfa4c47d4e8ef1febb1de96a92156773f4287d15f3ea755e274851b44495491658ff4edeb19)
(k 7 12 0x579967a93b3d61f191aa1def72773f41d013e50a7a8f52367ba241c50ec588aa47798a51e3257871234c53bc62aa62213b3b14927f199da14428a96a98b110894698aaf878891dead29254b144fd31a38ef2be47197bce462a023fe3253c83a02ff54838a4b197b88c9c4f5038c6501429aa3e5ea89276809f27d12e449013c8f554b161f2d)))
(br 106
(k 6 10 0x21a8791232d3a4894911765a74997ec044b512444f5488918abe421442a26327a80a33f3ba1c4fd153de9221dde8925445cf987bd622a9)
(k 7 11 0x19645e727e85718c75174514750b211114050a23a4ac45fa48c850f2cb2463da3a57d234fc44658411547d42be6429920e2543dd1b30a1d4a4044b9395293991c863a485f22429f3e50a14a7cc85ea133afa8e8913b48e4248c8943c744390644a7c1d4850e34190be622a9)))))
(br 79
(br 145
(br 123
(k 6 9 0x2548aa0ad120a1f63262ac48c992a9042c15156897254cb4468d162abc4656223285455a24557205fa650a2e523396281c4bebf1122fa0d5311)
(k 7 11 0x344c916c3895a5cc44224795891931572cb06516ccb589496899232d73150b92d8c690a2a4b4404635cb2caf93d6c658d19695a324d1ad927908464e256912b115ec92222fe5a57b449f8cb93ae62a5722a202b12e490b148da4a83aa65a1531514f62c86225788c98a4cac48aae59733))
(br 139
(k 7 12 0xfd32d110655c9a32d242324b98a83891b15129405115c85f68bf6d60ca3ca14bf08b2462ab90851e54aad1fa56e42172653248d237438aa24c657222173274e8b924ed196a723d5115487aa227b18c88b44c93147aa22a9908c91a232d73272348888d96aa62a222a90e240a02295154fe22b9112c90f6444af2fb45fa6b)
(br 127
(k 6 7 0x2c49cae4f526658cb4809eaa92362a4c599c84232b106365ae47aaa63617254cb418d9254bd66715)
(k 7 11 0x1390a98cbf41c5921f489588bf2a5a315068bf6322e4266638cac4d18a8b90f6454c6b117254c04548405626342b46372d06312d31c6420c638cc556206d3c98c80a36fd03e90729414aa1956b388c7155cb2c2e4a98a8689625c9526311a54c56661193152f2d18a3169a9fce45cbf4689731513f31aa63711))))
(br 127
(br 144
(k 6 10 0x24aa914e2af238e9f265a6448c9ca4b3b38849676856287a8ef2a6724ee4b331ea42952bb438494aa2154f193bc29e36c53dac418d0a10aad4d8ad25552c9)
(br 138
(k 7 10 0x871124655232d5af91193bca99694165ae477850e4a96c5c2b6722b4f5a188d2a64b3b0556593392a1df22a2106574e93f1fcec91a770518327f3ba391b48d76878cac4548ad1f26aaa438ac499a322b4d5989a6761c4aea7f3127f1912b49428a8a3422d0230ab44291721d1ab10538e35131aa5eac9)
(k 7 9 0x4cb1452996b91238ca724043dc665ab13248ca022032320263969290c7197aaa464952216724a49cc642b672f99d8d52c46abe43e4919c8f954b25ea14b010897cb542a54ab913f50cf64e6764d6027cac65b0f)))
(br 67
(br 145
(k 7 12 0x3242353ab1484648b13262a152b1326374f13958a222c4c942911548a934416ccb4691982854b45190a98c9a36d2fac44295a5c952c98a888aa41c562344ad5498abb908d132468973050c92c6da10ab1326931914958952314a95cc45ef3f0f74b47bc4552223153dd724442675d65a232113f8893f29f3365c544293982a2a50c6898aa988bdd62ef)
(br 139
(k 6 8 0x1155895217254c568e5f05494afd19258c568e4548aac5768f12115a850b12a642f54b6b611158c544e686f9295770f)
(k 7 10 0x267153dc529fa435117b85cbdc588a96acce2b4f1294e52554a22232b10b186a22a9909fa232b12a4b9125356323551154cce2b3f1923448ab24e2193393f4d50799c87ccf462d26233308d688ad22441b45aa45592f75484667222b4988ccc18b398e9393e65a50e435b25a4767218b3990a22434d15262af758862ce434bf4629fa54c45730f)))
(br 61
(br 139
(k 7 14 0x2144d95b7eabc42911345215fb142bd3a2bcbf7eae40f2b9878d15784cc84b92428ab457ea50d15682262af91fb0110a8a9112b72d7eb457ed504ec544d5434651262a22225ea3d4d60558c98a8553c84be1f28d0f24697c26a8ca250a27319888893e5197a95c1548d42a9e1e06592c9c4554e8d0a79c83c8ca851128c8f29190b155eb1)
(k 7 10 0x8a911085a4a23197b8b12744c90558a154f3f0d12e4525253450ac98a89088ca962a29490a650ad122a4650ac97bafc2c68e06542c84b9354b15384150a224d18a94788ac5eeef062c84939df15ad88aac411b3f8ab254e18a8cac4629ded115a8cb25eeaf))
(k 7 12 0x7cb14484d12e4ca1a2658e90f242657ca944c85f3cb542b4c57c87cbd5523f47cc3da28d0216427922a8d2f896a22225ea912429ca5a850ca444f54894e791119f9f28aa361e1ea65c552d23a83a143d47aa9d528aa351eb12422b62a7e8ad22a7ea9daa2c4ad08aa2563494288daa44c55a21563157ab24344c9428f9548a5326421a28890a9919241da28d25a88a95fa34468b546888d7ab262abf))))))
(br 145
(br 123
(br 136
(k 7 11 0xb51154fae43d8854786311e8716a99a1a5a6aac45256a1e4af2fda29b05fa158a46462cb49f93e2549177b5418c7342afd62ab1221a3214c88f9f84ca6c4caad7ebb0ad3791e344ad4fd0e16a77a1c5aa7d361a2993547791e872da349722263a9f418a549441d623bdaa951194293d6aa24528952250727caf2fcef8eb1556a9)
(k 7 12 0x17abb46c1768712162a64ab4295e23c5fa4a9b20eab5ec645685f91e2fd5647507a4a141070749556af2365d8852eedabd8cac43495e5dae426282a7e0e9d95e15f1b17a0e6855f88920d5f071de42b5556c911513e85588d513f0754907578ad22ad54d88f10a9935576d1))
(br 144
(br 101
(br 88
(br 93
(k 5 8 0x3c9c4264a5a7a7e630e24c49d24632830e28f0b54c92a7f)
(k 7 15 0x254155329fa147907d3ca7e9d133418ef43857e6a8a98c7937a4426683559191f491264a53d8a537abc264f9085cb5127c8894b51b3194b5d11b31d0d0a18c4492aab0a5314a63199522194ad464a54e8894642ba166315b05294f29f1171bc862c2ef1fc9886548c650614a9121444a1649d32b531a3c155123c87f272939e4912193949cb513962927afa44c6a7))
(k 7 12 0x3144b94f5dad4538654e9124d4a5488ab29c538bb25d39529e429caf858f6464654fa458a2ac9cc2c7b0875283897d56892b6afa9ea997618cbb8e83b92f51859633da656b012161e4b2a15158c855954af05ddb5454c8bb25d39529e58af9))
(br 136
(br 104
(k 5 9 0x4a94aaf099a16ab4a90b3bd5a790a54da145f9064f95685aa412e85152955883a9e441a1532bb)
(k 7 10 0x2acef29454a16bd2169b94e264ab77ad4216ef5a8ef589522d48296ab10bb58956a9a4a543bd0b2ed6a2fd62254a514abd10b27ce223aab4aad5530d0b54c95226d0b3bd560951c56a9917aa93e576ad0972ed320638eac450d0631a7e46d7699428831ecbb489451761dc5da1557570bb43853a0d3e55c6d52c5))
(k 7 12 0x324b13e477899a15573b2bcab97a578324f939a143c992315f2bd558b13e49faf577430c94383ac05fe0deb15d862a32ff558990bb4cb14d112e45cff2acc54287fa6576b122e20262aad0a1fea7c047f93ec5176d14caa65a3244fa0c4cc8342aad5e1369918a29e32b115a4649b42b2427cff29d36112852028c98a9941aa48c93223cff548a958aed7b1b)))
(br 138
(br 88
(k 7 11 0x1a20633e97641a16331b09fbe49fc650a4657a24af92f576ad0a92db3911e0fa9d41957496888310a6310aab12e4793a55cee32d51723bca9688712b45f91a388d1548a937a3d761536d24456c75571109fd252a5691227c318f637a457229f2d2bc558ab17687328872ac6346cfdf22872755c3d8c64f90e55cfc183a8d75353e6866ad3e32cb)
(k 6 9 0x892b59632e22b90ab56b24568ab88b445c99213ac9568c913ad16a8a9152d12e622bf15156961464ad32d115c8af445a305))
(br 130
(k 7 10 0x11101c57b3f8ca7410a5d99e32434c54645dae6220f6911119fca449d194883f93685b484ca46a33d80ad4888c5173278083ca7caf162852eda32d04fa44c58089f444af1fecb5c99232caf15e27d97273fd6339)
(br 88
(br 101
(k 6 9 0x628ab9393124e892656b011762ed6b1110a6a893aac871567f9ab515ac641225ad0cc53be2207155c9c4fb1455bbe022db3f14a9fd1e3339)
(k 7 10 0x45c808b510aa98caf4629aa26517428aed3d1d4c56a45c3790e91475531124e57927222c554480aa69e15262c05ff2d23257854c657a24e6288554c065a2bd3f3bc6aa4462cb477a9e988ef8ead448a3aa988aac5e83b92a47aa62259d51969119f89aa64850711bc838caf5febb))
(k 7 12 0xcb5cca494b441565e8a94ccb50701122308b94b90a214975a8af4fcef9c8832ad531125a628cb176953bd6a1124caf41ed2a27d0e2ac9517a4ba7287449392ec9512e9c91d5da1d32b5808af06a9e5565dcb5a22ac465015aaf59220cab10e2acbb68cb4575518c8429329b20cbb80af44f92a0fe53a7d361bd76344892555623c3f93e77a6cab18a5692a52a7ebb43c45533d))))))
(br 65
(br 127
(k 7 13 0x4b6a6998c52a4b19d97b211725895227c90ac45aa257a2644cad4a922a46662b11a22aca9648a91573146562f5077b266225c89808539526927c649535327eb18caf50b1b1725893115258c657a095a8ad4a9152d12c5ea10ac94147a8c94289d2773338ac62b0709d5d96a4547ac6d523d52d1eb1b25a9dc5562d51213e57a0894cc6d6a1314653a9f455721f33b2a73f4543f84e51521d0d565dc6d62cb)
(br 85
(br 101
(k 7 11 0x1deb5242484b535522484d511790ad513010910794cb1642f90b544a2227e8527f478c844d3d3f41d1727f479c8b54b44fe67197b8b513bb19ec428ef48a244651742be6420af98a24909f2f5464a3cce2ab1)
(br 131
(k 7 9 0x2a47eb24649113d4af68a540bb4e95f318aa36b108aac4de2c48cb255e10a54b54d110a40ac61f33192548a95e89f1a3392a5ea12aa93442343e9c67227471091a8bd552b18781c60ac912a57b45fa2c42d6327aaa42771d4650a13ea97a84cd0b1957b25ef53)
(br 106
(k 6 9 0xd10f2b122aa92862a6d1153118d9dc236b13688cac4c93d91522280c3c88bdc2c5154fe231b449f28510a548b12a69e7b8d10a99ebe61ef5)
(br 126
(k 6 9 0x4c457c7450d1b90a62bd1013d827c84f74483da7f1162a642be362f67e8aaa44049dc667e8a85aa2a42c641ec8590a368ec0512c92628a8793d8a0a247b21f533b88aa744e9ed5ed1)
(br 136
(k 7 9 0x891f2bd3143d62a18b217caa48a8a9263198d9437c8f74cc90d0c629de878579fc6d12b10b5449217ca64489a210b2d5889fc656a344c508562d4c53d0e42464c512da9ac5ee122b12d46898a27caf5ace45e98a4fd62858d88dac62a7b)
(k 6 10 0x7b58a74a9162649f28513a548893144b52144af4226020c70f4fd1790aa462887c5d123bc6d2a47795289809314fc9fd1e32b113e77898a7f192255e2bc9f7ab250b1b))))))
(br 79
(br 169
(k 7 12 0x1070b1429075a953112967b854bde222f47b27a4aa262e3dc5eb247bae4d183bf48b8a91a2af2f5fa314b13449717a548a962a26220f61e512b165c845895229a82ac50a10a994144cad4b92a62220ab110794aa5ea19290a0254d6c0dcda4492f475e87e98af7119588b13dd92415a28557825d32bd232415fa255054eae44e60e35490a15121053898b3917b1936ac5971b)
(br 139
(k 6 11 0x4c5111922bd722e6222247b68bf4448b1344f7210be3d4b92a465a22b136939222a9448f61ec809a288a25077e8b52a4649a2952363d4cb4e95eb18a91132c5f1ea8895e5e9968917a889ee4343)
(k 7 11 0xa1c4488bf4163313d5ef15119455057ec9c2c4b52a62211f113562a2c597330f24e9115a9013443451962ac50a196b914d42ac44065a405fabd10142aa512202bd17aa92023f6225e996b917a536227aac4589522a6227ab452e2d4a99f9111eac917a88996b9042af4cb10af58cac44297254b462b1b)))
(k 7 11 0x4b97264ad4266cb908973561e13a8f8aac46a86a9eaf90d5446671547aa47c9aa6890532d722e4c924244a0e23cf6995a8449f223cf6bd1fac93554e41cf91332111e454f99092a6f17a4488f4462a7c8f9455aa875485c952fd11b3589d235fac90917c9055c9ed5e2370f1fc6aa36659bc8d8f6a7236839f21ea8cad465a74f61ea88c6c5e9969d8aa3c34468d4e366585b088c8522c53dabd6317))))
(br 153
(br 85
(br 101
(k 6 10 0x7331442c85ad4c590c0442c85a4442cf2c590be44fe321226f7b842d0a48be41e6be85a26424650b8a88aa32912191903ca26bf21454e6b1)
(br 106
(k 7 11 0x4542c512b508738886a7b37525124aaa4588d13c836a931521eb54489b10e7110d4f66e4fe928921e9fa55521ef5f4fc5692b0f488fc12b0f688d14e94f272f71a27c844ce5930f488448e24ad3c2250788bdc236d1445124ac3d52f51114491b809ee21e9da2562325015f87cbd42c4a944c445b5528c9927c9c549044c3e23012990125458c542a48988bdce685)
(br 86
(k 7 11 0x4b8634ed124ed258c885c84b141c8964855d631509bd7d3fab9257fc85f2852322c5217c84292b1564af4449158c8b109daf93e7fc85f222458c544a912b564bd4449f2488955a90b29485a240f242d7e6e27e4af99088934492be62b11)
(br 76
(k 7 9 0x2a5211f285324398a61cd5e3bac44a519578b19d82fcaf85c648cb25ef0721e7f8c9242b140458a02534295f1b08ca250a27e734a89512aa9485a2242771120c70b839217ca158a40458a0ec507358a2439a556b11)
(br 66
(k 7 10 0xbf26e80a2444ad4485f2c517e50d12b11628a885aa487ac512242c57c9cc27d527c8a91c501448a92256a3e58a0f7379f2895894c54d125e98a4fd214049f54880a259253d3f10162bfd624fc44ac4c94044fd63473fcc71b0f738a768584fc2e227c8f51f2712a7252a6859cc629123e5ea3884c4e339a987ba7e16635889b1f4891ee3c9c43cc948a9197b9cc4557e589197b98d9307)
(k 6 8 0x548f539b244b5157aa22d109f5e8792a42a62af5688a964afc3d511a88a9969112f47f9de2ab1091648bf21ea79bc88a7d52f7))))))
(br 127
(k 7 10 0x132bd08535602b50bf4cae4649a27c8bd3d6363445f92ac98a8d11dec990ab441d326a8b12645887d4c94c40521549a2634286aaa4d110eb17a83c8ca4bc84549631b41c485f2ad5eaec3e55a1aa2555ac9064afdaad18a842ad4d50c64caf47ab445a9522d4a97a9155eb26363245e9925498c29636990a5262c99d9ea1e47cb264a8dab6429b)
(br 133
(br 101
(k 5 8 0x13e57ac457bdc25c875293e2656a5e88727d6321)
(br 93
(k 6 9 0xbf2423a97ea50d528ac490a64bd0875497a15a79485322643e61e87589cc588a55f9214c95a43cb122abf6aa0e63)
(k 7 13 0x1327caf4c90bd47ae4528a527c7ba42995e88f455722e44494a4ba656b111924b868ce521528929df217c8d117ab90635f92ac98aab4569015ab545a8af444bd5c89f688bf3462b070a9019d52bf529f2995e8bd4559210aa531423d4a4caa413b47aa54a4c487a9532b5052a62b54c91525c19d4abf54af62209564c548aa42f9568548c95fc55aa0a97bc44f90635fb260e9b)))
(k 7 11 0x3396b113541def990a1e4d5198aab443df23262a3264a2f4d12b4b514a4b62a7caa622444649a254c55aa9b32c68a3208f5c96a63888a1ab4689115cafe2a8d9194451b1925a9524a9115fc55361631565890c451b1a28ca230723683a6c19562202bd14ab190b2ea69f))))
(br 57
(br 169
(br 126
(k 7 12 0x1532d0bb4cc44cb0992e4f6bd1a264abc2544c533012e4c95a888a64c956952254ad2a43de62b912a3c8cad123a92a42c957c2c2f572262bd3685a9927f0b52b4d12e6630b19268bdcf64b868abe0e9f12a9097a4847723a0f695988a2d353f62c453248443e5a971598ca2290cfc7bc1d5215e5e9ec1c50b070af4fe428964896c3c255379889ba43594c67f111054c832a25074aabda2ab)
(br 144
(br 101
(k 6 9 0x10b5aa644488cc5d0b4c8970ff3ca9c3c91942d22ab7caf4225318587f8266325f9fa9c5a8f28f11285abe2eb1)
(k 7 11 0xa917a57b24b11561567cb143ca7e5dac50a0fac9579173fd0b1f2bb5ea647a9a2216bd2bd921455d4c55e9eaab4492e1eb0f3fc0f254c957a50deb170c95797b0b7cab4589a2628b52c42d50b4cab4c53469a0b54c9630b1a226ec59faad1242d2e15b253d45690b92848aadeabd13755b15f311))
(k 7 11 0x889aa8915a6abe45a95a58ab62c54e7b162569aaff1251122f488ab4f64b5f33d3c9014452a58c2c6a93f88a0e2b43e5ead512d7cc44548a964c1e7a35464a14a95f842c44d541c4ae22b510a5643cc762257ce43e44ba6453a167b88829e327b6acb562ab1324c5620cb569631948868a6410a8f2be62b19695241c68973114f92d25a214cb1972d8cac46aa0ec92221eb2b83aa556f7)))
(br 161
(br 85
(br 144
(k 6 9 0xd17e8c956c547a9628e90fad94e8914e4461ef91fa3e47cbd55a65911162cb1627caf54e5dc5c578891f2c53247cab4d17784a98a68c44454f988ab61f0b)
(k 7 11 0x1631135435602649a21630b889ec3d5aa42e228908ea5623071624891154a5af90c956841ce2c94a86a95ac91114ab457e1f4ad22256996950ad46842b252a550ad7c9a2214cb8c9192b465cc6b33f0d13e6eb2d10a22596af58c542b477689124c4a90bd3551301222d14a83162299222a915ec91314fe2257b467a0e3110e256912c91522bc8ea63114ab457efd))
(br 133
(k 7 12 0x88a64b92c48c8b588a5a8925af914b569523252a23c4793e554b4af58c544b53e9e89f2a50e2e498913011114b5324f95ed14abf44b62241e32232b12e45893ed13262a15e56b44c915a4c996b925a8aac662f716245c314bd2b4b54c9634d3d865ac44a95ac98a84c57afd1fa5aa6425592ad0af58b2d12314b12f4329923cab5f321)
(k 7 12 0x1110d12e6222d4bd2e4d13de62fd1167bc54319122445daa5f22d45aa9cf60c92a6b2ad192951925c8c95695257afc3188f6595eb18a84fdac345115f98c112b52f60212b592fd72689edfa09f5a9920b553b2d6263065a22995a83ca9d7a2bc57a9d627b90c5c3e55a538baab49516a56952bf2c62aff)))
(br 133
(k 7 10 0x14b3e43e65ad527b111319c8b12e4a99293141e56f71a24b425603274ad124949ca5ad18382656a5ec0457b44133594164e95ae662fd1921f2855893125c8f5e8f9099324f6af1f2bd568265a3311566497a5253d4c55e897e90f888bd26244ac59721)
(k 7 10 0xfd1314ad117e865a24f99087ea22893e61e4443d87b5e99727a3aac3d95a65896b561eff0b9344b13d9f22c62244458cb5aa3e429d624955a889ee422f4ab0c655a24649a30715a0af4cad44caf60229d722acaf689edfb17))))
(br 49
(br 169
(br 144
(br 93
(k 6 8 0x1a2990915e887a2ead5881e57aad32d32f90d13145ebfe36970a92c50a5682458b111febd4c87fa447fa2d96a5)
(br 69
(k 6 8 0x4faf45e996ad1015e8c565a946294a32d5a18b113d44cb2d6b3916a2657a9710b5e8859febd7c844ad442d7ec54c9a220244ad4ab2b59285)
(k 7 11 0x42a627c8a9152b51e54b1707cbd55a7e8f915a9125c1ef3729a246898a7b8887a95a62c444c9314494afd4950aab089215561564fa44855e96a2229f42d62cb1fe4f84b952ff538629fea714a2147958a7d9610a54a25172b74f0bd488a95289ca44612a512444bd4b85498b5b42c3c2c59653cfd571b)))
(br 126
(k 7 11 0x3145293301344b92a423d7225c852ed7f1d17264c940bf3dad4bb4c8c9569520f3010bb5cc142ee22bf52c5c44507b1a3634425d731119268a146497280af5160c2b965a7c4481edee816284c512b517abf808711122fd3f62c45015483da0e405128512542912bd64856cc48d9dda2ab)
(br 123
(k 6 10 0x528a52c45da6663111326497254c742e4b12d66283997190b99c8d142a7c0a97ac6d9212d859de4dc7154a242148954b16224fc0a577a169a98c6c4287154c1c58b2e32ab)
(br 141
(k 7 9 0x2f4b5156d116a1de48aad0ac910120ed555aa456842ad602215922b5a22ec92a02ab549e4688972ec64ce52215ac93450a1397ab248cae43165a2649f29673015ac142151e5d87921442885329193cce53e32c17ebaa8cc4449114652e98cb42148ca45962442f9df3188ce4839119faa556b1)
(k 6 10 0x5595a912d4a9116264d52b57626444b543e622ad558ad3da0e79132404c9344809a32d4286ac056a2acbb54afc83a4a5aa722227b968f925d76b1)))))
(br 85
(br 144
(k 7 10 0x570f248a9c3c9524d93217a56be4b14890c7797e8b14e314ad3d4bd32c8624488a65775f17e4fa92162ad7a9962d43c922cb538f55dc5c5f996122ad26448b2c52912857782d512629a3110893e6225eab61f0b)
(k 7 10 0x1012723565af924a80aa47a90ac934432480aa4d17f8cb8bc6c8091154885649a2fd1a23250a2ed5210ac910aa98a831622a90895eb2426b45fabf05a9ed1a4c90a224ad15a449ed2215491122bb122438a94d45416a42a2b5988c5e36b1))
(br 93
(k 7 11 0x9b22265a643fa94222a53e61e7e8b93462a8714b210a92e54a44532bf15a1c4ad46c32d4b2115a65c550eb10f94887bc54f9548a95e856a45623dc2b642f91ef074c87cce51521e5fbf458838ac4b92657f2d262aebdc5a99629a997bc854b0b)
(br 101
(k 7 10 0x99244539214faf422e4fc85f2ad08b1219ca1d4a3dd214cad40c2a57e89f86d8d89132a7ca58a885a95eeb922e0a59c9178a8ca912367ba14485158591b8bad51e4e43cc5c3290b428f32125a45e362326d32c553eb1)
(br 77
(k 7 10 0x1531b29a98bf46495146d53150a9529f20891e662b5808fd4b51153cf413ea78b8454f956c3e17211495a9a254bdc10ad15296a2231541d521a2a52d4526227ca0ea93889932485a2a4852d7caa64abf)
(k 7 10 0x988d3392146299280862a6430b247ea2a90a257a4548aafc88bdd729f1726a9924557aa71153f57210b012e4f22f4b59084498b0b34485ae5eea510f2d4fd3d47ca1448c550e3e4b95f864c5c4c8c9428f95ec2e42ad))))))
(br 85
(br 144
(k 6 8 0x2b5162b47c96311218529f30fa9dbc1f2ad488ee344f945aec2b61e1eca53f4ad4287cab57a14ac53442958a68bbe230b)
(k 7 11 0x2d4852a454c6c23671649531510a5e8bd64862c45522a5a2fd0ad4890a548a98d8892a5fa4947c854a2622ef2226ac04a39013bd771b2026487d2255268bf4f33d1f23f4c554939494fd15a4ec559207b7ea647aa22274a5969c5a2bf176214af0d13b8e23e4fa3d55a9d0ef448ef56a462ab1))
(br 93
(k 5 7 0x1628f1365e8b92fd4a0f277a2c909fd3224296a64548f94c8f758a3cdf0b)
(br 77
(k 7 11 0xf71924cafc6889956810b2d68afd4a1ef4948490c056a3d47aad4af648bf5e9ec7a8c9568c95e9153e55246d2d2d4649a3157f8f9344bd1157cab424287a2602b521e1c4bf8a9f2a985a1c6495246ca54556a54d0b908d14552149485a2c54cb57e2d441d6aa9345ee9f)
(k 7 10 0x15317a324bd568485f2ad1ee90ad5324b5393f51517b2152c2c3255a528ad23cbf5e92111156bdc5aafd3215a579e4485394cafe2e2b4bf7f9ec4c4f94561617ab94e88510b90be515568455f268ab48aae442d73392d54a870d15697a3f572649473f50b4556a3255317b0b9082e5fa344c92225eae62b0b5f898c65111925cc545ca0e2f4b98c85e972652d623530bd3296a689924448897b155cc2dee9f)))))))))))
(br 133
(br 100
(br 89
(br 126
(k 7 11 0x1325484c952bf38c9411a6b11622e568fafcee25f5146cf70f7a4afd0a27a829ee814855ead12e1c52654532b908d96846c94265171f3b8890e654a4235672995789c9b46115e7baa5260de9924c4c9544c9f50ad12362be2e25a9ac7e42109549d517077116852ea665e0ea99224bd9165452da5a157f01)
(br 106
(k 7 10 0x49454bd43d552f925a28663a8c6501096a3552d116227a4f663394a88ca62809ad6a3d442b44a888d689631954c6c989a254457cc4ad3457e11256a5c55919434c657d2f68a4d631522e22e8d23298a02995f8ad0fa1f556935888fcc4f52a52b0915a214fa21aa92ae8da5c930f65fa6427a9899d1b42a549a15a9724c5fa642ae3ebbe322364d1f602853184ca15a321)
(br 86
(k 7 11 0x770bf4bbd449642af0c24b84bac4617a88c97e9957c244bcd61093b9c481829ee12e4c9343489957bbe4225c84a431f262f54aad43a92f1de92c85021d52e1255f9ee774c884a366b212bf3dc7bb451a4aaa4a2868cbea222c5fabe721624a97f511a28b17eaf8a95122c4dabe421214b98c90952689bc4852eab12eb11564c4de958d83d60a952adee85)
(br 76
(k 7 10 0x3442a48568cbc3e90a2a439926856881d4ee5487b24c6f42b465f2120a404ae92f3126c24262931ec9a244a90f649a15a21ec932fc5cabe0ef70753388298d2e20a912d4f6065a5a2c8298c90a0a6f0849d4b5828912d5ee7b57813127bbe42892ae1132127c043d8ded12550b1b)
(br 131
(k 7 10 0x3d42544892a67559054bc7caf1052c4d19289780855bfc6f4aa1424ce217e9317e712550af7125469221626d2452a1348934468c9498a550a4155f1624a9bc4ec5c9a32d1f82a6aa68cb4df2f0ea588854abfc1265542afce315)
(k 6 11 0x55bbd01101829876b03d8ea8990a4a4146f2adea09b256767b1bc7fa3eab9884d9ec4daae024d11921e55bd5224643bd019ea2458a0af54b89cc94ef15f0124a80c85054d98c54890a0a3dabd36d1))))))
(br 97
(br 86
(br 122
(k 5 6 0x83bdc83ad4a91f309151358812a2514a84a90b317b842a3d6315)
(k 7 11 0x23e472111e7cbf42348f256a2459ef15242988a97c847bf60e4bc45a3e2a224f90ff1513a3ca3c90a0e23c7f8aa6cd33b24213a3cc850998a460f2fd4244e916494f3217c84fbf60f1f063908909d44f88f28c143b8ceab918f71122fc86620bf190512ae43251564d93743d1f3b04591e514a8512ad6215fa1cc5ef498a91546d2327c9b1364a93eab8387e925909e44c4ef4593ef711547ac5f285))
(br 106
(k 7 11 0x8925c38a6290a029b090a5d2a1c44be2ad120e4ba5536a91ee4c4f51123e4978f86d499eb713a88925d15123211f28a9ac449267abdc2a5ee49d3a11f313d61295af890a5c488f74ecc4909eef92324492f68c5676a708968a022467a3447d90898a25ee42468c8484d0d1b41d2aab)
(k 7 11 0x255629727c2556a9b13756d1224b214d93d3d49b4aaac58a461f24bac64210a0ca68a153ab18a88acec4656285085455624556af58da3c20b1f4b93e0dea92ac5496a9f7b89f26c4151b4dad422b5f414de18c954bac458844a7dee1e52aab42825c428854ed7e2ab12a22556282a36b547c1c215560fa71548b516b07808a968882a5c4ba2a4e96a82a3d72fd)))
(br 73
(br 126
(k 7 9 0x20e2bcbf7c8549ad0517abf38c9447c4eafd5624a9d5786b3dd1554b444089ac1c4ec56a22042f57e7b9c5f219505234495f21946b8aa75a2b9156578b9224979ac5eafd2e1525c9e44d56354e4e2e49da5afe0f01)
(br 106
(k 7 11 0xf514f317b93142498c557e1f47b86b8ab453a34484a427d488f70aebf17e6d17f3141d32af0793dce21e4f77a87bc55a241d2aa912e98a0e43537293338a8a714f3125c4e61e8941c545a286a4a2169315af8f712f2121a2149d47844a14989b43ba75a3159dac42427ba45f2122f9454ce1a3152bc90c7c232f990bbeae3d501203232025fbe45897f094843457f15a192d0d15fc560eab)
(br 131
(k 7 9 0x388b939868963492550b2d1ea1f50a17eab10ab13885faac42ac52a1224ec1573390e24752aa90952fd7a09d4ace6e62e45c8a94ace45c895549635f1252e53abf4785fbd48917ed126211ca968a550a414544d154a54a0a72214689b65a11e7327ea2b125a173512aafc978bf2c468aa6762c4254dea9a1bdce315)
(k 7 9 0x58a149d2a47cc8425ab1428f5548a92155e2c46b1212fe67314ec54908bf4b9013dc4055e25553212568c93580c264629cb912357c8439a4e4b95e1d4955cc2662202792fc8292a2757e80c8c5f87d4bc864a99))))
(br 85
(br 145
(k 7 13 0x794044eb441d5364483fe4a3fe027794c9510187a24828f21de80c8480c14c69b42c6c5a9433c8d12c4bf1e53a27539273098f90911b50e42795e87d22b250951e61e3be43431fe18d3e77c6d0aad13d2c4957f89b579492f44acb4af2fdef070ef4a82249596bbcbf3b87d254f746d0f136bf429394263e0f70f3213e880a42689ed7e992445f931404ef90a6d5ed5)
(br 153
(k 7 10 0x98a2a90a6c9b8979284ba6e025304d92a57c6e62990ce92a868d8429eb39495f226c95494495ff570953bd0d1b8aab44a9ea4047cbd61e4557e1a3151224dbe55ed50f73184c5ee631cd0a3ddea1e4b13dd5e455fe06342c557f07)
(br 161
(k 7 11 0x3449692508544cb5217c87ace485989e45692246d154491513f1b42ac456a0e98856a2c4da162abf262688c254844c050a08556be456c541e50a899089122a13f1b42a256210754a6c8b0ad8aa0e852629912130a2a4552142a257e631257e8fd43e7a4b5094552a3e42555b090ef15588fd10a9695ed50954290f5eab64273)
(k 7 12 0x484215f32707ca1643251314290f7a89b57b54808857cbf4989f21a32192887a1487bd4af6a8893e5fa09f4295efd838f53e531042cc44c4f942ab643250a924a917c84c92242c84f798b544b8d12245697f257cbf4809ea214bd4b88f95ed52b48f9de5688fc85368598c6c9e9ee3d43eabc8dbde7225c68a02992143c9ee897ec1cc753))))
(br 145
(br 94
(k 6 9 0x4951b41c3f8f939a7c87a4a4255a8390d465012032123292a030521e77a56367b0a710b018d883a4a4255a618297e63)
(k 7 10 0x214d53186892ad53a84a94532a91314050a838850f67741d1b4c880c85aab524221e95a89054e9213c890d2495429098fab410a569ab212fcc6504d11df210e62031b484c6791aabf3a8344f67924a80a12bf0793d9018783c9eceb214c8b520e929ec8da4a8510a329213e842c6da2990c268909484fa4e5152632128ab60aaf))
(br 49
(k 7 10 0x928f97ec3c44a0e4bc6c4b9f283ccc7ca0e24a80c1d522256a1417ec1c68be531569e43f56a1aab52b66250c57a67258a8d5125548f21ad0aad7c8429fa6aad4428f2ad4bc844ba0e16a4c55a9741ea705030a3483a648aa0e855791522afd0718ac1d52bf)
(k 7 11 0x4245ec544297a8ac84569e43e47ac5552bf16a1213aa5d5a4857a2d4ad121a5a1ebd20ebf2424a8a95f90cae17ebd15a434fccc43e5e569aa7e892cbcd550e2a152d52862a4852f65e90ab5f20752565aa92d60e41c4295a16d7af94f8f510f429eab50f24850f4c8b54dd0f82abc4255a4564a7eaf4f673)))))))
(br 90
(br 128
(br 89
(br 76
(br 135
(k 6 10 0x44a1cbf2543391646d0e2fcf61594393c911ee224d09a4a91245897d165a1748725636851fa88a8641490a1e36484829053dd265e7704beb6a5afcf6af)
(k 7 12 0x55cab9dd1f0f62464dababc4b48b4284d9127522d5e28b2d22c632662bd2d25b5122e96a53bcbc82a5a25e770e2bba8b2c8ea42969511dd114b65e4452d5f89d17e8b4b63e4b53757bf44b97e2543dafd5e3f48728e524972a65ebf3b88765c244d8ee26c8b1fe77908a2ab31f14b3babe0a10a7b4a967544ab9bc45c7cef16791bfd0f1b))
(k 7 11 0x21f110a98790504d14d52878da1421b394389ca2642cb0bf486be485394f62e438cb5c952fd1092e5fac30f587a324486310ea5548a9c7e0e2ceef1eaacc3e224252104bc6d0e4e642896589692126246eb34b8f91f46d2d87a25faab2968da128789c92f1b4250e0f70f4257ed5))
(br 97
(k 5 9 0x7a919224448db395ea0e2f491c3e228f172fd03a9567921287a1d12d5)
(br 145
(br 101
(k 7 10 0x23d2f4c889559e44c9127f9394365e871395cc14ae8779ff5d9cac45d95f938872c49910e544754ccd65f091221dd32265123544b92725cee295364789b5da66a221c8f1625e90e912ba21e728912e5d89727a8fb3a646721)
(k 7 12 0xa942a9444952bd17b07054a961f113540eea59792f848bd2bc8517a88986361e50525e55e363b87b57c85093a90954521151b687784d24908a996890a967b1b1499ec461e99112a18a588844bbcb3bfd0f0b3bfcee9914abd04492a43d9dde87c444dabe363fcaf83aac2ac996aa1226c26d7aff8d89ec6cd52931104da657a84d0e1ebb))
(br 57
(k 6 10 0x10f0af23e87d0d56fd156d5156cb06b255fa3f48fa5f0965a5c1e489265966a8cb3561227a4dd364ba645e99632c3d9971f2bd56897ecc44c89692d8fd2d5707)
(br 49
(k 7 11 0x354659aa1648942c6c214bb5f93d48686fd06293658912858d8896a9fa97087c6c58d0d1214a7eaa496a1e43e36990bf7ea364591b17afd87a253611f1b50c4b5568965d6c444fd0efa9c6c3bd634344885444d517a4292f8889097ebd7e9aa8926e25a9bbf5335fa0a994d9113f45fb5421490a5ebd1b536995d88f0f282a6c4c9224b512ab12196d0d9731)
(k 7 11 0x2acfd5a458d4c58a1f49055a25fa6a89b1deabbbc840ea87449374c896a65763f477c6d2155cc447d56588797ec1c479aa21d9626e8526511354559324396290b2e621aa8710e4290f88aa42b9212930f43a642fd32bb0ff2be362bdaaab087778979784ccb642cb52855bfe0f33))))))
(br 92
(br 97
(k 6 10 0x20b2b2573109f7b89782c1c254a4c152e2943ba0e9588a3c4585147915087978fe46d1f319d8adc252341d318f82562a83a2c254de358ba454c68f27c84a1e1ccbb2a6464ad498aa1e22ad)
(br 101
(k 7 10 0x1052465987794d2e46576870b38c8875dbdc4484398c829cc9baee62415272ee46544bb07597a0a735990512f3bca6598e6874bc247f8f64b9231ee63479151ee8691b3dce240d44388b37b81851e77c36367ecc48d90d7bc450ea5)
(k 7 11 0xf79890e710ee38bf43dd1b12b2d98a6425c86a568738897a1e1b51e8711647bdc4b91643d093d90286afc3d8e6954cc443f8f610e717e8439ee2220a1850f1b0eef711947cee12a732455f0916f8f95e05721e971f7e8ff3bd2d47c958d8a59ddef3123621b2f47cef2b30f4388b1de87aed2a7bc4532b3)))
(br 88
(br 101
(br 145
(k 6 9 0x131434894542ee621642ca661a629494f449c673144c843fd760e247984852ee365b62b190bb2266247d4349d8a22a5d9c63309)
(k 7 11 0x4642bca723d8a7acc42368f8ca94afa6e57d4e47cef55a2442515272428a72ae2b3144915425ea224369133115d8d857cee42a52d22bedf158cd0c4795e438892bd5733089908a9a261209ea56623d53d12f7ac5488a7a97cc513092490d3d51912a464e21ea36a56133141c7a88d8cc56a273))
(br 97
(k 6 9 0x2544c489236974ac447f8953792f0717a96a1a1c63210b5d53471425ea8390f0c73b109a4a5c9889784a56228f)
(k 7 12 0x63448898ca645392a46d2e18d12246950e643cef31a253215f312628aa1f4309f3889f53884d552a22495879cc4aa3e5789587c8cf71110f21f0923e879232368a98ddf1144b544489f1bc8c954733892b070ca10e4bb55074444ba0ef53892320f110ef328970e67b38c6483a22f5478919ec989eb1b41c21298cbc43afd0f919150f53dc243d9eb0f39c452abb)))
(br 84
(br 136
(br 89
(k 7 12 0x8c87bc65de1030910ef7a4ab443e127b88721af72fc435aa569ee5f9366e5386b1156aa1c56bddde8908fa1e87266124bcbf3deaa4b51b3de320ef43c6cf7869c43788da13553f50e554fd55846d0faca3a84a1d3295)
(br 97
(k 6 7 0x879077a8f7869c41ef498a89f83ab487a1a4bd0d9b90943c87bde9215c7b8f2ab1aa8777a242ad0f21ef7a4887a4613512875692341ce295)
(k 7 13 0x4543883590f7b97e6321d12bd26483a7c4290f43431887ccd0ef53888785fa1e7199a1ca49539b98d12a510e2658a21d1221cf7525192430d38884a1f494ac8c4650d38a2a838bf0bf18d364345fa1ef5439c54abb0f74347bbd4e226c839c58a3dc7b93d3ddab3723e26ef7879c43c9ee4f4f76abbd1222a839cc8f9de87c8d2aab)))
(br 144
(k 7 13 0x8c9ef1517a9710d4c90d5ec8c05721c630c73b6a9c63235477c6e1aa50bd868f78a8d54354abb044bbc959ea1a3be32315fa3bdaaab0976a833a36d5869123f52a12f219ef152255ac304cbbd5a2ac994a89511f1dd864cab692264428eed50816a93277ab6322b4544e2d50ef9d93b8fc6e1ab3)
(k 7 12 0x1329531440a3ead15af50c3568f51668aab6a22b4f50b356bbca740847c6cad29c9784cace36ef4889720e9f2f43de0e9920e264bd21e3641e82a51aa2f64683831a6c91a1d4abb112529326aa0eab15a6aa0ec32a64290f424f73bacce319)))
(br 132
(br 76
(br 89
(k 7 11 0xef12f2110e7b97f311315260a44433917495f887a1ce621cbf4b8bf3bc43b2d76ad02fd0f4be9277388892bdde4bd764c4438e64b8875dd4597192aa988a891f2bd17311659890f55eab119c8398cf1132d7695)
(br 145
(k 6 10 0x446928ca62445314ace43565e1cd2a5fc9c8287f95f31466424aaac2b6920bf95c44e22f497a1eaac444bd7a88cc52abb1763fd1f5692162893c15212c693cbe624ad0548632cb)
(k 7 11 0x9387139ab41c4cb5dc6488a4e4441df4d87c84e6890ee4657648438a1c439cd969717e55996415372fd272ac5eaec3789777b2ca649c5698a44aac8897abb0bb3d912a1b2cc632d2f0cb8cc842f65e1c5fa25e93d447565c14e731)))
(k 6 9 0x25deabd30c4c4f55e93161889314711313d556953dc44879de3bcf77a921272b31df1161ab48f8ad2be62d50ad98813d123da6c975e9193d55512e1ac6f18c7544cf556cb))
(br 89
(k 7 10 0x3dc8d9ee6521e96a363be42524ef15e879df5d7b8879ef495fa2446ca4c3d0e2930f5f83daedee21f4990ab40cf555665e77a422fd377bc345d8fd55487aee3a3f496a1aaac6ca4aaa5dc3eb22bcf70f71b11b9c8bf5dcb66295)
(br 101
(k 5 6 0x10ea525c7796797c8c9e8ef43647210a1a6719ae86f23d76f7)
(k 7 12 0x21ead22448e9248ddf212663be461c444cdc91bbca6f715543d1d9195939a548ca1e3dd0fa49319b88ca929b9df4d26e8d9497bcc4c65250d15d7bcc4a494917f0d9ba9452633079989092b0f3982fe1a0f6ad87838d75ef4921a879ee0c29ccbd374c636ef24e46d0f8e830d76629591a6ca49de4d92343c26cdcef5690f20e91cbc95a1b2114991bdc62a323de62bf3893141c978431ed7e87c8d2abb))))))))
(br 95
(br 89
(br 104
(br 126
(k 6 11 0x8faac354b2455317ca4c4eaa45783ba744e91d4c4dad59c9521512632d3693a935d88b23e989dc3689d32a4e96096d263e9ba0292d644860b6d0659b8751ee6592cc50a99)
(br 106
(k 6 9 0x25a9909c9dd569d04f693194b54a435194b5321ff694b497a87194ec84968499b496a14af529314b40771fa4e7655c653b15)
(k 7 10 0x15ea5159969ee5490f2bc2766321e672d1263dbdd4a85139528928e2934e9522a41c5269d10a1494653a9338a962b0715e9693a4444b50e3bc95521624952719032cc64b2d0529dd2d92a743baa5ee1f4498653b87792a741de922da7780a2229496cc43a954988aa6592a164299)))
(br 88
(br 132
(k 6 8 0x1950517695054a652b110aa828978fa224bc25e925052b337aab420277368612026d499392aa614a84c8c643cbd2e25a772aa3e92a933d53ad5)
(k 7 12 0x82a648c89588cb44651110a4acb532a904ae32d549a74338d52b53a2149d13ad527649c1e921c4d5969257a9f21128512a7aaa623150414fa44a15324a85492f4350b49446a220299224a9968bb176ad101b4a5a8cb553b210ee3d83e9dc2350a7b968853d55a15f3fa4e0e2a4112a52be93318a39ed3255a1622f7))
(k 6 10 0x242878932bd198aa74465314e8fd42602892024c4579398fc05fa465254064223ead2aa96891a348fd555a2726d15e8f9852b31049aece31913a3686d8cc061299)))
(br 73
(br 92
(br 126
(k 7 9 0x1f48d11a9712a5e9e45e8f62f4989ee4e8aabc968bda98552a2611e69225c79888790f3538093125c617ca944d4e224a717c892be428c55a225e021433b9945da4e30a2a8f15f288654c915829715e9c6629d)
(k 7 10 0xb13442f4f71141c4e5ee4044b5f2f72027ccbc4b90f52ce5320715dcb44c8e33983a744a8aa0ee9aa5cf94e865256230914a2949aaecd14e86894a613d84a94a4955e610ea2ece21762dbdc2ac8c9890d344d73392a751f15))
(br 88
(br 106
(k 7 9 0x98bdc8ca743c9316887b8ccb438a5624a79328654b51924a808e2795282a9e43c8791fcec4a8713ca64f721065988939b51207ad34cb2f4b86d2b6b5a9a18686993dc24525a24b5128481c6873b13a2a8b244d263315)
(k 7 11 0x56d4596c041e58b190de224c651491b14f240441646714ec843e9124068a28b0132a0a262f91492aa5d8a1b52b0914a2953a8c9233c85ea75f23dc30c6448d3af98a84c4f97ba747c8f61952f2d0553d92f214cc94a49f211af531495848a2a4a7aaf4a53c9230d616d12528f70f0994a9314494af71131542c4423d764b438ce53a4e5114650a07f4a8e2d1164688da8907199c662b07))
(br 104
(k 7 11 0x125444519c83dc652d4c92526e92ce54a851766a93b83932071a6a77073542964a999ca74247113552a1ec448f6854c93a24af71aa88a4b2d0591c4654ca754b211193e43dabc4660e6a850e76d57c9b4166722bcf78c92d44a154a464f90409c6728cc1c7c843a0632d54ec541123caac44a2aaf4a86522498a0e791053ea626d10a2246d32896a14f6af4c9391ad150b23c8654ccc48a92598be53afd)
(br 106
(k 6 10 0x52838aed3af90714e9fa4c51912d7f8cb259084bc64388ca1852b31849090a57f9394dcf6792722947b9087b84c6414d97a72799092147c4e64eaf7e8938f6af849960299)
(k 7 12 0x84883aadfaf90f2025e032f529e64214b4dcf3311171104ba72a53cc05fa84a64294a0c25fa1e50706198bf5f212b090ca4ac449086d7e86584c0438a621c525909312144a9e62204bd39534ee654ec84a5836d4e5afd80a9532bd)))))
(br 93
(br 145
(k 6 10 0x11504b92b0927562ad0f212ab18493ad5143589a28520e41c80a153212ab1156d16acb42c4d114ab9484f215a38ac49942898ac4255624cab4378e2958613db14b9848a510e478d14da56992ad5311)
(k 7 11 0x9c9492a5ee4eac4a50de1ef114b4f69911646443cf7114caac52962445321dc991328b55ccc25d6225e972428a972a55692d0ad4b94b114c85292f4bac5aa136a983858a5c10a7b9689726e7b88a64529aa9ba988aac49b11aa915211988a5a875887ea1d72a525a464d14290920f6d212879ee7b88a668663))
(br 85
(br 161
(k 7 12 0x4b4fd2623b9314458b090879dd3211647d12fd23e8893309628839fa712b57af920e7e90707196a131111f7ca4288bf58aa92227c81254c9ec894298c514c5569aa27e4a799088895b5511a638a8c52547a891984f2ad0ee21c774e92ad584ac42a6221f29ca75aa12a52c444eb5642153110774eb562a0d531672990faa90ee5488b444774c94dfad1)
(k 7 12 0x5ec448896268b54928996ac84296024c48941d628520e8088890ac54c893a65a2fd2227e8f783aa412b9cc24f7589a234488aa54a2c4d18a83454a774b42751558ab42154b111322c50ad5298bd44488863589a31583ccc2f55a215aa1536709b255ef5f888851622c4d196a2b25099578b142b54264b14294784c44f610ab113af92a60f23))
(br 84
(k 7 10 0x107222929f28f1633dc80cb51ea5242296021d452cce229911144831a144ce5a11f337bc454a445213dd2d0af4b64a88c8d32d12329b8e22941fc8738be64a2324d1c52512593d4ca4883c64e28090112f210faf992d8cc614a8a897132a590890a96032522a18c5319d4b1141e6640431b15071f280c94202928ea6319c7199c4646bd)
(k 7 10 0x1013c90a99109405320909e4c60f29991be54ad50839fa611fb014486314b010c652c84928c519662888a54c48522e02fd1013690548cc3094caf43d842c843dbf5321aa6d1aa9d092d8e428a92124b397b8590d669224999693924a9cd8d512742c90f349332d29a154ad1))))))
(br 85
(br 104
(br 126
(br 87
(k 5 6 0xfa44aa43ea424c60a991150aa89a1a0e20b074552695)
(k 7 13 0x3d9cd2a4e9e427d0fa1a24a90952665a25531153257f8b316701879dc315124c92a0f3314fa1f1115a30d3a2cd524b4c34a8b325a1f4f2f912b319e889264a99087d41c3cbe45664a8e93db194d41c1ed124ccc4f9969cc24a9d7cb0c54a422a50eb3a5883d644f86739cc45656698a660b1f0a5c1cf2448a0d65522cd074c53219c87152475593e47e1e49998cb44cc163e4841e4a9a199dfe93))
(br 138
(k 6 8 0xb125424c8c9269d58838a24a94ac1c52458c653a88ab48792d7789d244a913b19908772243e95e77a4d62d5)
(br 144
(k 7 12 0x246950f62a54a1d4a92756625a82acc792a429552af246494a54e8b329552778d8a5254919e62299087c956648cf2233312944eace3e12b2388ab43d87d244254eea95288fc6493126a95983da4eaf43c246362bd113dbbe46d5)
(k 7 11 0xb30f24ea5a77246af0f90b33ba7672ad12a54c448c9521e4af15e911238f95e235ea9d9c8a53e4b32a659a467b162246d2919f34396b547a8af4ca32254af3d41aab330e3e57859d2dea9d9c8892721dd32b11aa4ca4461ab24f9113d907225236a8316724fcc50715e879df234c9e65a2543156248d2a9921e77911448c348c91c452a48b55531b))))
(br 88
(br 132
(br 101
(k 7 11 0x18a991f44b4da8903e9cc6d4c9191314f65a8c9b5124f519232ad3d522631221c53a1b51231459ab477a5447ce64895e8924836a24154e6224da992743e9122055a912f87122a7d11548d3e77ab4959de95a888abd491b1447d1548d22ad7cd543891f49d5a27b37266194f5354bf4d448828aaad126c59886aa24c520a62ce43e8995698a6113f27918ad13991b1496bd5f279)
(br 106
(k 6 10 0x222225eb7f12d7a87a97e33572227a88924d0c2a689319194988959a461224b98c2265a732cd232fc7c404f522b193e8774aabc62844c7e02534a1cb63256c99d3499acc1cca944d0deb0f)
(k 7 13 0x10f2bc3d8ca8a88d7a9232cc598e67b0ef3daed2a4c5233e425cc61b491be6aa7b62c44414c23c8fa338248ab0fa1955314950b32261e7c92b4313a4bc6c3ca365345255d2561f232aaf9a196e3e2ec970be17cef31a4425caa8298a795e90f4647721e8d1f2bb4544f9de87c6dea3e43e63e2249587d0c9712a671324b92a4698498a2a505ea254f9aaa447c9234c68a3e5317a9e622ad)))
(br 144
(br 60
(k 7 12 0x8c9f495a32c507b25cbaa250a1233ba658b1b0ef42a1a92c443e9124054126286c8e8a195414664a4c477c8e0a25a8ca46991f255c77d353944a4d8acb0554752e23ac515e7d91b541569246532524853151221e8fd4d11092c7d5b39a675746d2e3144f997257c8cb4166228a82a7d0f3fca199688bbe46ad)
(br 93
(k 5 6 0x9921ed52226a9524ca54216324661e7f83bb0ddead)
(k 7 12 0x214264ee2667a7d1f20ee93c9531405326528282ab4778809de858d941568af5044c50b2d65a2495891264ca5688544865131b4a14d5919013e49e93d8da2289112911014950a629aaa996899829343e87d355521c43bb140ee9e9ed327d1f21f4b34c9947cab5191ee23e4fb2e5a5052d43e368942892a028f92d9e9f41f532654642671b4292d65a2487925226822660a8cab52263)))
(br 138
(k 7 10 0x1490f54aaa450d2318d3e8793126f1b778ef5255e891ea2bc9bc3496bd59626e21e67a1a355556be4569aa3561e354cb2af1b7793e1f55e0ee5e9c430ab44e86d3bcaf4692244b2eaa41cd50ef4693a48ab57719)
(br 135
(k 7 10 0x4b4448892a566145a9cb5331b1121131f9cb5418a858d87b50e9a4b4ad10a7ac6c54b5567193e4a48aca3b5f9e93d80a32166465014492a7ca165a1eab31aa3da24599125692b4d0a2bbd255692b232324495a7abe522264972469525a57a366aa246a9594752a7aacd5311)
(br 123
(k 7 10 0x19655d072ce4b3920e65a4b2d1968389932cad489524c456c8c4fc1cb342d44569125250d26f31247074667215546672892cd522551918a4a8c58cd4e5b1111125a5152d4c53e57c1e4622265ccc65cb63220f230af8395a9bce43e90738cb64af9)
(k 7 11 0x3d454c34af27254c7c919379c92354bbc26489488c512a42a2448aa69996841c209dce29d0953547219457b54c6910ef298c63bd0d18cb354e4a859c83165a9909f8391241c893192d59a15530115e7f89bc8dde11f6acc48fa767d0ef2bd1f3ea629d23e0cb3b9a8cb92a0a18d0a919c8c523f530e29d1123d5664c996911072bd1f3198659a165a2643fe0e7d1aa891de7facd5319))))))
(br 106
(br 84
(k 7 12 0x86a4a96a2a495ee710f744a44628f77ac2425a8a95142515aca1ce31926e3e63e11959c6dde464f52261e2cc9690ac5236878a2aba794b51b77a267a3144dd2d48dde897b8a50f54ae1eb341c488f721f678ea13234ac442ce5a869434f52b0ef3cc8c9192395cb58a4ac27af75293d59cb443e5623a7977c8d2a0a525cf242b143b9c63321)
(k 7 10 0x2124ea1c26e65bf67a569e4969079192377a1ef71fa3bc8c8fda5c7c7ac3d3b0115e12b392261e1e64215e95404f51ea48d96879218fab612484909eea722a4f4f596a24809ea9d1de5561e7a9094552365ab5f2912121f47726d3d8088fbf480c252a4b4928ef2be6323425ee2027907980abcb48f2ef2c29ea4a80c3c4c58a4acb4166412950a0cb84a5c65a9447d3b65be4579df233cc664299))
(br 98
(br 84
(k 7 11 0x1213dc909eef90898ec8c318485014d98e471b095808af0e29f7bc1c1dce247c126671c683257c8f92552b88833cac4bcb64225aa089333a94a5c1e02fd2128c88510fa2a3a7f9dc9314a4b60e9580842a6c779dc2572341e5a95888266778da5c4652d3b926a512a778778dc8e4299)
(br 76
(k 7 10 0x80a230f222f70953c819d769588cb4918475df1196865be4bb8c84e63f1b25a3bcff91a32cb23e9288fc6596f93cc8412a90cb602254f788bf450cf21e6364c50150dfa405314992d48c4dddef72562212a82cc4f920a972421d45f98a467c9e59709)
(k 6 10 0x1ee08fcc4a53cab41239c92ea53cb2e421313ccf5213ddfa3dca18f78888fa233748d97091433c9413be220798fd04a687942c6597212621e63e9bbf512f9)))
(br 84
(k 5 12 0x7127a295ee8912186a4a02bc3cff3bd36a51de898c89090ea580c6c8c8f27bc1c29602fd)
(k 7 11 0x2247d2549e8fa12f3d4a8f77ab2c8c9764c4953d4f23be0aad12a4153688891986958399620b1b48632848a518c254a59690b1141c8488513a42a9642cb29690bf51301047cf3317e82165b1115a2227965c267a1974109391a5b117b8294f2ad3f4294f242b2e422027b1c4435ee4b477d0d013da25070a5215120f33d0e319908ef7bb2c14152c7c65c6525908ef7bab522f9))))))
(br 75
(br 88
(br 97
(k 6 11 0x5ea322561e2565a838389394ad6489112226b3198da144e52112a5e8ab15a89213c84662af50d2bd4e87ac3e3617b11848852e44294b193d483abf312722457284a565a8f)
(br 89
(br 141
(k 6 9 0xd5444f51de87a145690b3b41442a645655a444f5177192232d6a82567a5685380ce51942a1c4c532123595686d1eb092a5aa21a92c8496cc501122b69517aab298c650a63)
(k 7 12 0x1194443d53b564f94455a177196ac5497c844bc83a5f3b8ca0a172524eebb878429264bceebb90a7449501466ae879014665e23290cbd322a497c65216a8b983cb423f4532887ae60a8891155ca493282cbd5a47cf525a18e335725a8ccbdab09))
(br 73
(k 7 10 0x1190e24b45553c842b72d80889314b98c87922496b164228a650bd5cc147c9455261ec584cbc9d97a62880cb512212652149686584b153221e96cec62a64425155c98abd3dc442744e9c573072324665a4661210f3c8798cc8443d1f90cb497a3e266468ca1f0962887cb47fa5e29b2f87c2512d5)
(k 6 7 0x2be77a1ead0ef4bd0f568992235f2f52d29ccc444bd21c863191522321223093544e5094a8ff2230f5ccb65723))))
(br 92
(br 130
(k 7 10 0x11b10143d3b390b09229932d0780cb44c59630e0f152765ea3e498f230c328c238a4d3a32cb330c65966619c65afd04ace2fd619612c7314645164658e632b1498f8712666240bf5261324c4814fc8cb30714e85ecc53240a4d9709)
(k 7 10 0x21c43a647e93a40511968849950eb312b10f2d7e880bf509274790959465a8889d5ea551ec31223ca0e2741765f094c8a9c04979c41e4f62a3114065f0f7ea4c7790197a2a1764d5452e92a06294ec72b3ccbe1215197a748092697c244997a4249d13b5943c563223e934cc8a9fab32622949f3be22951de808992f5233d17a2750e13a53918e61e49d4989aa129959cbe5acb))
(br 94
(k 7 12 0xf5314a61ad26cb17648c8765ab441ccb968bb32cc38d852c86328489323c3f53ecb44c04839fa5690913f2d6588923d072424f4894fb2c1e4875d996ad48be45690e2b443918792227ea1246642ad318532324f4ca0e6876293182c2496827ca75f052a1ca60c3633dcbe464152d39c85960faa520a0ca8cc85113ca9d26991194450197925908875681e4eec549986a9)
(br 106
(br 84
(k 7 11 0x48c10940c665e103199098c7aa5a2332f88a1c9687aa5a8da1e3221c9584846cbc9521e2565a87889234b456c6642b311148484a2a90c64e208796c450912396a33216292d22b194243c92d43c45129322212d43c4496a1b2121290c64e207143c643d5554f50d5250f11448f513d96c8483a1e43c452ac3)
(k 6 9 0x930c643ab430c874e92107b879e54b0108caec7d2253a0f26321d4a1969156be44243da3321568cb11990865c66120fa93232cb809e449996875d8652327d119909fa1971984a1d6699))
(k 7 13 0x7ea12f908cb2d26196a55d882a9cad84a443c8979e6427e88c90e8292b4653d3ccbe12079299194b4e612d466c72f47d2656c844bce60f32f47d26242794643e8e70556c25962422b50f1104bcf32310a3ccb64248e12cb0f2935da6415396bf4848534b50e20f01256466af213ca6526a9)))))
(br 70
(br 104
(br 126
(k 5 8 0x2222a50a6a8873dd32b30c3569721765c9cc9315a5cb0e6210a47d2d98a656705)
(br 135
(k 7 10 0x3dd4aad12d929391ab2d7caec3565a888854b46310a47ced0552b0c8d94e588a725e1ee37594c8969ee45e36a52667222f392b424a8729e5a99488494ee990eed54e87ba5a8725a5ca4a7713b3d488bdc6acb50e0ada8c94ef2f099378f52e5253bc6d52b3)
(k 7 11 0x1052b456c8c8392d3fe46bb14a83a4682b0c4ec99132ff5882a4854cc665e82acc24d110a541d86295074992f3fd6719548988c629507619313fd6685048c1cc69305f099a4c945d966f942823e4a6a98d262944f5f28588c8e7220e31a46bb20e48d074c4c69da0a9313a4f907429aac328683899214f597ace5af7)))
(br 88
(br 89
(k 7 13 0xad12f8cb2c4ee328889dbfc8ccbd0565cb441632465969d232569191ec4aaba9988c3c65842ab50743df22144e50aad0ee3fc1c7fa5e1fe6e1761c50b2d0ff3b8fe318bf39afb2e320ca7aa328526e216be1ea56d7e1e87145494c67792587a6622f70852a487a66221966d15a21d964ca441dd329d0de21d4a264c6852a6331b0a90a4cbe0a7704b52b87d552b114c82870f39c7d1120a87bd55b09)
(br 97
(k 5 8 0x85053a167210e53c662a21e12ad21e1e65a4e9110ca56886bd53a24cf530c662a446128f)
(k 7 12 0x47d7d0f1108a9497cab50a1727cc1e5a1f2ad41dea2546d3e499889cc5c87cc3c7c92346d23154255a6309bcc507023d8b319c85dd4c8385558a9198ce4c6f708f2bcc7158c8871de4655e630af31c5646cb1156592383852a462262b1132c919438ac1c456321438ac660e2633965946be24a38973071fe4ce5ecb0f58a8f5454f70f9da2e0919cc1c83c541c49db2e2b194260a93)))
(br 92
(br 101
(k 6 8 0x4898c244c659ce43189d59aec1672d5d82756627527199cbdc41d2b49bf44990e1224ea1e464c60b15)
(k 7 11 0x1191dc4ccb418dee87887a1c48a664711222274e220a9d1ee20b2f84839c7dfb312aa7ec44438af445ee4260a914cacc2be1e9d89120a9d4560e2629d1f2a91ef151394e9528ac1c3c81e495afc8d1554c451e2ccf91151fc4441c8aa0e8f12f8395e7b98c15fa9312d7b939828a510798c15fa3f5091e423283c15269d4788ac643cc147e8918a848c56333b2131f1159d91543c455ac3))
(k 7 10 0x4aa948911246deab31662544aa4cb3afc8c3d5660ad98bdc4ae221665dcc5329591c2444456abc56aec937b8a9088aa566ad044aa526204a959bd61ef90818a859c253221c8aa3ca7109445129308953b0c8d951237119788dc450eb354c64539235d90f7c81ee469115e932ee12c5))))
(br 130
(br 60
(br 104
(k 6 10 0x264919871b187070c34a88f24d6217652d2f499ec2c4af498a75d8bb8dc8d322a67b30c1ee932356c84989314f898a0eaf2e52609f83ab498ae586fd)
(br 92
(k 6 7 0x292ad2944c65a1c60e0733dcc5fa9308f7e9092947e8fda4cc55a13e7ed260ec30588434fc26462944e94afd13a588b191c2526cb)
(br 88
(k 7 12 0x52646ad12515b49406468f14e15b214253e15a314ad98a0e993989cc0495a627794546c30d8c56aee5e2730115b3193c844e4718c95a62c2646cb18a9888c8ef2123262c250f9192d263394864a424c5132628db3109787777dcc2ecee0e2438cd7cc590a9486a62779572ec62d8e5e464c584c8d9683a4c48d1e2632111f4956a0ec3)
(k 5 8 0x32c65926a798a6415acb1fa97a4d321764c59699176ad91af424c4b53948d964b53949a9d3301))))
(br 92
(k 7 14 0x27499294295fa15e994eacc2629d7e87ea949d4789d08398516489dd5ac309790f9ca74254f659c25321a2478e3158380c3495281ecee8398471194594e92b31345fa930a57e84a93212ab13995439a464998612cb)
(br 104
(k 7 9 0xb12960f1520e8ca446196683859c542cd4b1b8ca1430cb3428c35262aad18620e41e92c356bf448d76598850a5978a548a4cafa1e8d90d18ca591e5eb39093110757a4c958429547da487398acdfa99)
(k 7 13 0x9332e129902ce1f2d4c8b32bccb10b0f9c8850b39dab42bd0acb1860ee856587ba1459a755b491236598f57ccb25e91a9aa98ee7b49886994774ac5da7566999093b244619669d0c32629332e72f711e48d5a2b48f6183da65264bd1b2756648cb34c4a565c849da0e52459ced5a21597158c846d66991eaad18a4a8953084c6aa9536b2e12b1))))
(br 97
(k 6 9 0x2c4588b184a4223c8788ab4d51a2344b92c51e6a91f2f421d7b1156c8c58972a50a75894a23d7a7e8a52a5aa49c9c9fa47e873d11647899b54f543c455af9)
(br 73
(k 7 10 0x1fb09112539522654b110a9295de446327abe43e49093980a95323e5017eb14214658088cbe58a2468f928653d4a513b2f50a2f4f68988ac49184ac8c5e8afa69eca58891140480a24a57eae452880a32990fa62be55e242a52244a912ff54833a947b2128c93980a2562d5)
(k 7 11 0x48ca91f2ad0d1406462b4a77cb14202428e24c98d52a504aa657a35499569625c89b1362e49b29ccc1728b1bc5c9eca613258c6456c446ac04c74352911202d509b4c9aa4655a1cd1f3314e5894a344c54c8f5405aa4648cc855b437c8993546ac243d9aa569a25cc442a623251aa1ab3d222d11a29b4cc0646bb))))))))))
(br 101
(br 88
(br 90
(br 127
(k 6 9 0x4a932448a72ae1215709a19cc7aa020be998c88393190a2b199d8894e48ac64779158cc6c42a728ca2a47e134355a0c429769c841aee32244a58a8c50718caec6295f24632a7909392ee1323)
(k 7 10 0x2328288780c8c4490d09144c06361132784a2a1328cc342749190c0646ab0919bd5e26691931246a71923315038c64c599a470955c1c18b11466a61eb114245e8bb4cc66863bc84827d0c6d29633511154188388ced0e23222b119da0c4258a8cccd56f7))
(br 85
(br 119
(k 7 12 0x2cd23272ff4440bf239cc0446672f72362249dc17021ff410ff4e90b199f895d1c50636ff1313e4893d506225273b3c94715c9321a80a32911019fa7443505ad83ec168e225267991c848ca867f856ce4891231903690e939fbe6471524e9b8989128aa4c9f8c598a2aa395935123411228cd4e3709)
(br 123
(k 6 8 0xf942483a0a8aa366322a455f28d24254c7fa8c3e5319ccce12c5092cfc9c9259facdfe272a8d4c8a966ff8d8b341d3f3e66719)
(br 127
(k 7 11 0x214c508396685968919cc644067e48c4e8aa1252aa9d0b3f8c8449f28ccfc919e58b210434ad91a35f22742aa3456a448908513b449b66210a4eab489126712a94348d233f8cc548d851d54795052da182cd1b1672b48eaa6525691c149fa46a1c563248c3cd0ca1a466111fa19cd8b09)
(k 6 10 0x4b43891a62ce49689daa6919cc642248f95e8d9d93f8cc54079389eb539387962a5a22f338c8368f2c50631e53e57c9e4709))))
(br 130
(br 145
(k 6 10 0x4043fd3b190b9292a5126a5bbe33150793f92b4c58a10a4eaec97957989e44e90e4284e4ee629e526a58c83395e8527421d460eea51f49cb15267977c844c4fe454bb2af398c98b09)
(k 7 11 0x4c5ff191728cc546283ccc4c57f825ea53ca4ddf211464985698a992549337a2a59c2496a22524b91262929320dff198a83bc52c652659a1432a321de8ca75ea831de464ad2969cb14ef988315fea30778c877778ef62a4d4a7990cec315070ff41d158ca35464649ca3307418465062328537bfd671b))
(br 140
(br 70
(k 7 11 0x1773596a722733516691d750e20d32ff0f90875296636a0e7cd465e085968a32cd439ca1c41966997fbdc02b6bb513e686f748c9ab06a18bb91bfd0e0aa4ea4c7c8bad4441d64275261ad46a50f9328e21bcdabb20bfe7715)
(k 7 12 0x4fdfe91b142e64a7a848dfe7ac844993e50d237fc25aa10e499094cbfd8a7905c9162a7a88da4292bfd8a911091df154986ac247f9f3154f8c5489b4455260939dc560e4ec28e77150b34cc6dfe24cff7ba14919214550e49a028488aa7e0e7b865214d54952117b152120719faf62b431254c82baed7b1b1760bb59bd6422e4ac976418acedfe9d))
(k 4 6 0xff44415a8745c1473f43bbdf315)))))
(br 92
(br 90
(k 7 12 0x4149787f91a028708710f395988309798d194064646566875dbfc41491aedfe2869195c4bc7c43ccc48dfe77aee5f090da22d5159a7618c8325a20e32b37fbdc3f5660c280a2a2cdfa877791546c7b0466368aace0a8b1664657650e2a2cdfa877f9314341c62b2f1de444da30acc459312a31922c8759bfdeea5)
(br 130
(k 7 10 0x4c523202c549cef232466024c4ef1fe49c65ee9d1de48e321fe9dc66821c66246491bbcc3150de8a8b1a4d2e59a364653191c248b84ed294e5022cc255461bd175398a95fe14b1bc8d98bfc83a3209dabc1e620f259bbe233b498814c48d91724d0298c1d3efd)
(k 7 11 0x84a032f088cce5f0712a4e89f3c8c51e43153ea30f61f52d4fa56120c543c04296877cc55de0794fc1c9c843cc576ff0957fc551b231334ec8ac8d0e3f491c552610f15126fd46825c9f24d4a7904ca0d3ea3838205fa9f264454da3caf426a92a7e367e8bd21e2a9d052a1cb39c8b327576296a57e836cec27cda4e922878aa35fe45459a944553a1e54a931320514ea4c5da2ab346bfdef19)))
(br 124
(k 7 12 0x25c8aa4291a0e225337baac0f3233fe32849ee992422ae2a2ae12ad1fa14709918ff45d3348c9929613b8cbfc464f251c1d1744bf49da461e44652651a14428f3237fc84419461330999bdd56c522a48c7ec1d2e1fe8b883cc5113cbf49ec2491c848f91999bdc77a1246642233337ba4556bd)
(br 128
(br 90
(k 7 11 0x99c5d230799ea0aab266106972ce3651c90c7c449413cc6d56156792724b49757539448574ca1c2254a474d55596146c4cc662bcbc1846f99a371d09ed54cc8646ef1224bd3221e72132bb9192f1ec4db54216c29ca24218ae3f8b30be8326d76999081c50ea52ac43b5442a72558779374b157393550e89106599232ce5e166572e8832472f29626e46d53c897c8cd543a6636ff)
(k 7 10 0x7b21c974e939147091232cdff214cc643bd3a037c8e36ef4890906513c9d1267991c8532ab12e41d2346414f2390c1425a851fe7990aad32c510e4c89d2144e90a994f92f3bd1b1df234b84184fa149d91c6e0a424fd484438753d61290a4556bd))
(br 132
(br 76
(k 7 11 0xef12f19131466470504e9235dbfe32d50ff5d92382907147234b92715377a0e50dfe7325c90a6e82a46611179b8ff918a9a467b988ff48e427955b144668659a0e25dde12b2bbbcf75592f8b882a32b350c598de55897c66867323254cb395aedfe24e5dcbc98a3225f0d4c5195dbfe46b5)
(k 6 8 0x6a88ca7c4ac8d7a971199e9fe0f73d779337b8f76aaac4b8f68b844c65fe1369591821dfe48646ad435aa4843bcffa08f73d3dd56b5))
(k 5 8 0x1051eec525e58e4648e3683896cec97d0c2867b9793355984038c64f74397aedeeb5))))))
(br 97
(br 135
(br 141
(br 84
(k 7 11 0xb31ee89254214bd91966a70689f4a746912a314a59a0e29c5abdcce9b0688de956a83e9123abd46351896a22475eaa3222255ead553868a7afd41e3e971727a84dc7d2e0b6ad222d5449019185889588a02f51fa31c7c889eaf759a1c7b8970bd58c1ce23452d2331f444979518c88d256223dda290bd5aa4950d0f729d66f50378ae957ac444488958c643a87517c5d9ee6f1ee579db450a83)
(br 126
(k 6 9 0x8ca9d254048ca5a25c87205018f8a7184974057a12a4ad4abb88ae42ee5a254b98889d0fc4a95c8525e3ed1)
(br 140
(k 7 13 0x58bd44baf4424f541d5a162975e825d632d529e45c9624455a4453b3454a12e552957a9107bce4972ee5a4d458946a53563e14a5992eb17a847ac48392eb95ea7409d20288a4512871e447ac67210f1f2bb111364790ef5308225aa870bd47ac52e11eb1222b95dad420e9a2f5fe434b52bb2d0ae41c85ea0572ed073b8382b962f53dc51a4b0764851ceda285)
(br 77
(k 6 10 0x11f15abd2223d5114483daacb51224e8c24b96a895ec0447d224e93b1a4894288548cf2d1109214b57a8f553883cd63ec9)
(k 7 11 0xd1139a98bd91c048092368c85091a2808b12245aa95eb110891eb09588892b4f56491f16256a15a21ea106bb25e12b11224492d9488513af59cb448f90a2b456963097ab244163e5eae4e3350f523e1c53526abb7ac25624b44e4f64b88756c7c82c457220f2d1079ac7c5393529e12f56488f9ea9d1358fa221569d7ace47a922428f729c1a4b983aeea24ecaba1cb5a28d)))))
(br 157
(br 104
(br 126
(k 7 12 0x59a3454a2a4b8f2952322a422cf2ad23495a48235aaa911a3cab443a56224d0f6839153563226c97167430954bc1c4e4979fa0e1f44a972818a8b910e9d7ca8c28c79568975c8ef29cb94e92a7b8f96c22aa74a8a35c87c9e55a25c41c1c7bc55526912a0f95dc1d2b47c4bedaacc653a46464c54b3177071ee3cbe55a454b341d5285)
(br 106
(k 6 11 0xa7156951213cab49c922245561c49529d2ea507b77a3283871234ef0fb19429214e4f97aa743a8e23c80d2a32f8b73f454b34392f12a8aa8d073592f04f9788d7bc1d06a9)
(br 136
(k 6 9 0x939b482877cb52a4155a790f226cef5388d25b273bd195887956877a2cf72332d52a149f8f251842a0c9711a2da5f3ca8e0e26c294f535a3442a0deea9)
(k 7 11 0x22a6921a8ca1496a428a952f52429aa2a295f28ca1a3e50a14a711929b2d29fa341c4a7968f2a97ace41467bc55f2294b34565e10e3bcf69d2a4790ef7ca1672ad1721c52a2949523c5292aa3116ad8a94514a569a52223246a8c172bb969c428e724b53938bd53a52458c64a49066328a8c90d466720c6a3969c464a92436724b4bb8ca350a0bb254f742a0c9703dcbe8d224851569535a8d5307))))
(br 92
(br 136
(k 7 11 0x3bd19032c1cefa292a166ef82a445691b1520e116f7a1a4e8c88f77ad40b68756816c6b529e546a90ada4a7a194414ca9e9ec194f2a310e45516ad8f822abb369168d0e232a5ca692e22c6b529e4254a52a4d65dad65625c4bad45494624c9c9526b3ca9632fd)
(br 126
(k 7 10 0x2521e4c949c1c5a9932b07d8a96a3e54b1905296b6d4b60e4be564ad073e4828b58f9059590583ca6c20f2a510eb58c9c42d9264ac51c1d490ce3dcf425ca34a85b5296b6194883a8d3d3ddf225ca34543497aa52d63281)
(k 7 11 0x54a33392528ca861157ba0a690f2bd9cab4a68f95891e535462e92956929176499633946858a74a50c2489022ed63152d6320f2a3548b50a532479518a97bca454a5af912d5296b1913549e529cc14e307)))
(br 100
(br 122
(k 6 10 0x2a44a89554ce43e55250e2a21453aa47922a598be389de619cab42547115a799c851ab4952c62a0e29b5a8b125a7154c1c9683dcd638d845692a38d4552d5)
(br 86
(k 7 10 0x12109b3c93a2744a91aa322a8b2f95f53877a74fd1f2a94396c8c8ef26e724351954819e0e9b5a91911f073e5fa0878cd44b18a84ea9c2a8c654a8c8f0c6478f29b909a4274f61faa322cbe485393f50e0df0799850481a48f938bf48c8b12a33da4c1cd6045bbca349146f9485ee85)
(k 6 9 0x2722156a54a2b07095838912d4a96a9fb3d152256720fa2a52b391525a9c60e14e912d44a8e2a96ac340b14296b490a32c50a2c56a7183854a1435ad5fa3f43ea7435ad4a91524ea9dab19)))
(br 88
(k 7 11 0x195f30d3d453a7319143558ef3c82362af58c8a307aaee869d1de911ea27aa53d6429c9e5f2ad10a96a4e3d55224f5121b394b4e22748f0c65489d5da142754a2ca86a16a2214792a4bb9696a7113a5450a5a8b30fa9d8ad2633071de2869390754d252a11b512a2524f3271f20de469ed2247452d24f2ef5685a8f3431122b4a53c96aef2a242946a97a87aaa4112f952cb4448bb47ad63311)
(br 84
(k 7 11 0x8a8f22cc7bc552af5232113119e9494a80d6b588cbc88bdce307025d6a718cbf4a3019cd7111ee91a0e59a6d6aad0f29092d1f27782d9e6ba3be5b11448a321d5a147411472186833a7a4fe5e234ab7b8b4a72591c4b6a56893cc44418f228d2f217a824d0e71035a347943ab4504f24b86b1de5b439468925e1e60e1ea469ac8aa4cce830ce25e5e51a9e32d5)
(k 6 9 0x893d451835946895584b5de893ca9448877c84f2ad242838851ea0e343464ef529e622465071de3cab522bd))))))
(br 149
(br 136
(br 92
(k 7 9 0xb50a53c96a712341e546a9043a34a94a8a89de54a1d6b0916a8aa0e4542d4f2a51224252d3c9eddf050d614a79518b521c3c96b4d9e84589738a941ed6a952a64e6d612f6ba4a34528a5a69e60a2ec5ea9c255668a96352a4e5efd)
(k 7 11 0x2d43bcae4496683ab44d883a5556212ad25ef54383ca548912a449668711248c3d4ae37c1d2aab6a871224ad5eaa438952565562a57a15a9cbbe0a097479490da5590f553da54aaa0aad848ef4545592a4651eb50ab469df0910e5e89555aa5eab11051e6422acb12965a26c2548955bbe2a454957e88714a7aaad52d1))
(br 104
(k 6 8 0x41c8aa7a97bf48a879325fb051412ae0e29307172fd82cb47e9494a45c88d3f6930583c7c5894a8a93920b3f455462a44e51a54cfdaa0a9a75573907996aa29ca3455aa60ef5)
(br 100
(k 7 11 0x1aa82cf5191fab92321464dc1c82a4a1f5fa839ad33a4a1424743569aa205fa04295d2a82a6c9704297ebea383c7c2c4f24e84e4e3055182a61b096a8b32a44693ab97e8588969c55325109589529511a424e27eae60e93212152d541c2a52653cbc83a2aa31465698497a9a4be0e71a8828c28ce30755a144a90756c2483ad6822132f22b2541d62f5)
(k 7 11 0x3542250756af4438f52f65e225463f4a32b45063e4bdead584843ad4a323e9692f7ab5642a90f53c87d22497bd5461deab092bd5de79569150ab7f8872adeaa317a455eaad8c8869c4893d44bdea5eab47a95a1ecad156714ac1e12b10a94149cc249751851aa509838a321c529e494a35057e84e52ea341c82bf65a0f6ad1524a45ad7e130720a1472940bf63e0e254c1c424a93cab44a879a8bf57ab9))))
(br 145
(br 77
(k 7 11 0x8fc25010952b552224791ee031104aa0b074448980821d13112b5f21ef072b552bd24a4f5014965a49882ab42460a80a8e3ec9202216724149cc7d5a1e451c7c28b494e4f264a164a1532d0f254bde22d1)
(br 93
(k 7 11 0x2544eb449690588ae45c9a30d09d2d4bd838952d6226ac049285e994d1808b14d4838385cbe45cc25250919696a2f53a344f284c06867110958896c1d115c91117211e791a4b983cb5a28d1aa28da228d5a24c38a0e0ea9)
(br 85
(k 7 11 0x41c68b542b507355f23bd2564a144b60e6aa72404f94268642496a72d1468d11f213a7b649a2ad1227ca024f5a2d57784489568a8c389124a9a2d554c7c404e2122f94255abd04854f4338893a86b13451a15a9113d6aa028928680ac43cb45de1c446b44519ee891077ba555311)
(k 7 13 0x24a80a869327254c7c3454e29d7a0f2468d154a1e3ead202404d11f2a98fb54868a78089d2f4b520264a125a85ac445c95b09406ba2f6734321a29e03273883464af724c7ba0b1f4683ca8c1e57ab12229cc143e4c95691168bddde1aa932f477c7e967b))))
(br 85
(br 81
(k 6 8 0x1c5f249438c6592852328094d21c7156868aa52b112024547c9f48958838a75a225489212429c592101444be15cd6891a288a5552f5)
(k 7 11 0x8cbe44555258bd41eeb5084a547eb18891125a54b441bd2ac911a4e92e54ac5ea2a4952c57a1ee4ac44f90e27a90d3d5f21c632b123292838d05eac942c1c8a9f249519163156488aa13431532bc1e3e3e442686b15e81e536c91194e883c251ab17a84d95c8708d2148923292a447f5388ab44048ca163e214598fe221c511404c903f4eb4488aa5ead5))
(br 93
(k 7 10 0xf920ed1146838a313a38c1d723e5aa931462025cd3458929689727183919345ab2d02d60e71948b5146b91253cab69a3e50f1120e56871445aa4943e622871f284d35622c43a90e9d22a83aa5a2f510617cf212b11428f90e244632b147847be55abd)
(br 77
(k 6 11 0x1c48fa460f09404534a522a8754c442a62210e971e54656b442141fab29790aa927a3d48597ad60e3d4951f2855184e5f283c7c21d661e5f28abd55ac910108744c456abd)
(k 7 10 0x8f9ea8724c232a9498689f29d2a268aa5ead513a454a954446a75920ef80d34f93ca8c5285ca02b5888b92025cad45c8e2bd8389d254809a2a510188ad5aa404d1272b90d2c9518236128a8915ac443e592850f945592f51f284af55a8b))))))))
(br 123
(br 145
(br 131
(k 6 9 0x8c87125552ab25a5e8f911942b242f52538aa556106a94da7c232c925ad18297a2a536344b90d18297a4f5dcbc16b352728d464f61927ccd519559362d4398953baad531f)
(br 136
(k 6 9 0x5ea6c54aac2ad528ccfc5a89b4660a5ecbc26caececb5a18b58c85aa6c4a8e28caad531f0d1468ad2d456939589ee761634ed6aa90a29e55a52952d14d88915a29512d515ab109551aa556ef)
(k 7 13 0x5897b193247fb4482a4a1493ec143ba3e1f49c9dddeab8c9721de46c15a23fc22a893451a54c7d1964a8c82a121862a5a952125af9df059d925454689930514d495fe3fd56484c93460a16268c149b1febb0b13eaae9319428b9122b11f284aad7a26cef4649c8f93462a7d09d8b668b262a2d48d26e13432a63ead192324d18a84d956ad1565dcc612d5)))
(br 141
(br 100
(k 7 10 0x3f52f1153fe622d5158ccb48a90720f3920ea9282989a3159a907456322e440c64d1485fb1f07eacd079e85b4dc3790707689431a283cd662167371523fc27c7d56838ca141564abfc4dd5a55ce5194287fa32855a95110b198a8851070716268c5552f5)
(k 7 12 0x504fd3fe420e29bc34f588aa44484ed4186c847aa6f1154856c7c569fb3144572b515a9c9115c8790f5948f21e50b5109194cd456972fd68c141668716683aace2224ad9b8711568541889112494839c536ab5e84396653d2c97cdc4394e6f11283966ab20e05f54d344e923051feab42a0d621532911a4894b1bd3742c145350a88a0da241c3f54a2b62a839668d054acd073888b21d5ab509d7ea0d7319))
(br 153
(k 7 10 0x52c2754a5ea6c5484daa48ca160e119a5ae444507359074daa55a15a44536a96aad457e720b354c3459c255a4245a9530d6a847d533b83b244664a64864c348fc2519568f9325096a89b08fd061a929eaa916a28d53198892d15264a7c272c99a84ad0412a713b8fc9f54c7c5a97a048d4d6a5e9c55210627ce35342c660eab)
(br 131
(k 6 13 0x96aa496ac42a62222d72b505dce40791c4be37a2c9320e62fd5c88d0a356bf5a3051621bd520892148daf97d4611d12b15af9bd56c9)
(k 7 10 0x15ab93445897268c347e9de2a66f1107b445de22aad3f5a23bc29662fd5cc144e52115aef2a61a1ea86d7cd52bead2a4fd8ab24454916a8a35491158915354fd17254c456a1533913557e7254ab44896a54b54234a99c9352a42dd0d5a14689262ad152d16a9492e45255a538872b572d17ec559225f21454326428aa8c1eddf112624859211551ae43da2aad68bf60b1f)))))
(br 131
(br 141
(br 130
(k 6 9 0x8c8719caf42ae9daed1f8cac47ea6a405353f57a3fd761850113e830e28ca02978fae417280cb49abd6b624442923194063ec905ca03278f89dc9c42c662a49d1f2ee5a23ead2e5fad1)
(br 88
(k 6 10 0x9d97b231ea18c8faa69a3244ec667613b195ea0c4667e56cb54b5198f82a519a6a765ed3cde7fa5c3789ca12969c496aa4a7aaf197f8a94b4318e2548714b8be42468a02a93bd042fc663eab)
(k 7 10 0x20e32a94049191f2ee3296ae42029b5a88f26d5a23e9b3f5562b50154b244ed72809524048fb45562140e2b58089b84af646244448e2b52a48f91eb9094a7d2e27d1f55b465a13e47a672d0ab2ba141c5565a952f516a4890a54935157271224e90a9b12e41aa6b31f64a54968971538f82dcb4f54faada22672d2662ba143fd52f512e4044551242ab49555c7d92a3)))
(br 126
(k 7 12 0x9506f25c08d2d49d38a5e3f3182ae4519560d2ad11a1e48da4ae60ad10978ab51a0b4947d5a28d055c893156a3415a2c909728ce27c847c52a4cf2126a551c648c8939c8aba4c41aee63055c8a912e4e86b5a8389ad5251c644d8274de6b4785f23d1f51ab44b9464e8a349ae59209caa5572d0bb4e885106d55495a23c5f25cab51c645686b5489d21546c90464faa35c88fa2c79214bb56c15a33b)
(br 132
(br 145
(k 7 10 0x9b2a4bb2522e49347d92a30710b53892abbaf88c9febb5e84aaf556b11268f9762b4b12d46496a9b17258858d256abba68b54cc2a6025ccb45ca4c4d9531f05a9dd2d5caecea2327b12e5aa6c5892a5693654aed7b2f)
(br 149
(k 7 11 0xe31f075389dcf52f4254ee7a97a3d4234953b9ea7158aac2f52a1aa95548ab3d4951567158838d7d732d0a9235ea17c4d87546bd55a47cad25e58bd4e209125a71549d48f89338824ce2a928ca2086712b4eb5f27a8f838d7deaab4a88f87149d7d72c9)
(k 6 12 0x10d5265e58897c7cea9489b5e8a94d65ab50ad5ec644566a24c6f20d524049525e7120d36c90e221aa9c7dea0ff4ab24504ad54e3e1c5feb13b97aab)))
(br 130
(k 6 8 0x4187da4c644e9314a8a4a149556b244464e4451a1621bd2335163498cae44a64e244858cb442b5926882766288a35732b)
(br 100
(k 7 11 0xb14bc97a6c518ff58aac0bf5f51847d7d6227e3d6a35f97cac4883552eb52ccad0955a95a9b12aa089325c8368aa65e27e47dd417eeb5f0d62dabe254b94bcbd461268f9ec4188f37846a3ca3af9acafa7e8faad633b)
(k 7 11 0x1a224e54ced62ab098cec8f276a35c93b02fa5552ab15299cbda22e42a67655b45632d1622f65e0a941b44b9152558a55ca8c2b2a897683428972ac5da0c559073fa6892906855986f25cab10a834eac67719))))))
(br 119
(br 126
(k 7 11 0x10517268a9a1c45aa22b95282b593211e5f31914b2949f89da59ee324c488a967b242c90ad2acf6d182c7c255565a82888ad2d0eb50a5379491bc4553a1847152d7e6229623055c81e46f5cc148c9522a622ab688b907b55cfd932b)
(br 132
(k 5 8 0x1371f3d56a3d4b364ab45c8b111537ae44a97aab2d6222222457aab14355a24244b182c555b2b)
(br 138
(k 6 9 0xb120cf92d415b394641be22b9222d182cac518d5909725889b2acd5156a37f890847d3aad588a5c7d46ab7c8ad15b19222b908588b460b23)
(k 7 11 0x14b4ed52d51a22470d56895344ad4ac68c8e2215b11344a96aaac5689d0f6ab15a2b672799583d885a4ab41e55b11918588a69e55a52cac2b4f21e6232368c145989b7f891a770d405aa2a47aa252b48e22b51622468547c918691de770d0b39d9494be4705569234ac5ac042555248c35aac9))))
(br 141
(br 94
(k 4 5 0xb91125488324ab18ca145c9622c556ad)
(br 122
(k 6 8 0x90b54a38caa420e3227e9ac660ab13445589b2aca3a585587196a0a85a8858a14b58c9152032d46552c9)
(k 7 11 0x34490b2426c7f64cc4104b1414fe0ab928beb15dc644946ac65015488caad620854acc45492a12a852a4e3250fa3894f1912a54c05921529709598bf5732d098bf5721525c9629717258a0e3215a8caa50115ab92c56a22b4b14b2b88541c6446502688ad90bf592404404fd466ba3f642c934417e324666ab15583450a8ac6468cd42b6425c8b968bf60b1f)))
(br 126
(k 6 10 0xb515b094145ec6447d6a14b4b2d429546972f63225a84a5c25a45d2e3f3182ae40f2972ae3225e3d8851a55b4923eb982b4456a32828d1157194150a2e65a56c5c8b968d363ec9)
(br 106
(k 7 12 0x2b592a307968851cad52256d10a395aa6325a828c434d23ac8d2bafa6c91a56a910a216571964c849896a04b9d4f94dc7d9225ab54644a84b9d63ec9958468ad1529512a9b64a8cabc8428c95232809e5365dd364709)
(k 7 11 0x41499aac2ae3225cab90a13231094bae4465122a52a2e4952464b8959cc7e1221a929eaa924a9b1528c9254dc8e2ac9192548a34bd258c8b532666156464a964d2455af6461564949d4d8853d516c911a648928ab28e32852f67e156854ec8e2a119a1aac64abe8c8c948d5248c4a962aba1c7c82af612ad))))))))
(br 93
(br 145
(br 131
(br 132
(br 94
(k 5 9 0x1522b4c61329546463314f72f16a55bdc5a88f328fa25d5a1fd2ab1)
(br 73
(k 7 10 0x4e9c42a9f48ca02650ff8b9560e2610e6550927f5f84c957494361e950f70c24eafd323dc88a555212d5f92e9909aa92715faad62d52022fc519e4e23fd2254b144a862c3cf2174a32c4c54b87522259a5447bdc31a2eb14689a9f49a9942a8fe9513538a757eb9)
(k 6 8 0x468c6b104ac3d62ab12a0a338b1532315560f69510fa690f559dd632d17e354b1162255aaad0b55f89558ae41c4954cb14f61c45f2fc8797e953155711)))
(br 123
(k 7 9 0xa8c656222299688992f5f2152d12e45888d6888ca757254a3d272f054ae45a8b954d2622314b97c84e8f2712da50d5ba2a35a30f162524b15a84cb450a07154c4556232b11394650a11a514e2574eb441292b9c5194eae526bf)
(br 135
(br 73
(k 7 10 0x17258a442352a58aa47c8b99c8952e4314b9a89c4445011fa3d52792227c8c52a49a8852a4551c64eb1808a3414a491a628e27912a518f2a95ccb42c5f25454117e1c562f95c82a5732d12a58af6029d)
(k 7 11 0x26a2c505446a246a443897a9c9e45e893c0562166992c5a21e5732d2220bf38c457217a7180ad41332d2f6025245c9a258cb420e02bd38858b44b946a74254c52c6222c45e9aa589c4c5808b14045e962712b4c57c89d11a4c92a4e9232d689014b438c445f13a589461a3494b5114a9dd52ab))
(k 5 7 0x2528c9a4851175ca0268cb458af4346524d6322a29aae65a2a4d14650a2c57aff))))
(br 123
(br 140
(k 6 10 0x82956ad29298ada688afa92b18a8d14946882fa8d63497fa14105a4a3d46414ff92882a65256885fa8c4ea6572932da2b612264ad7faf414a2ad8b730839797f6d4755227e5f5456b11)
(br 146
(k 6 10 0x414ee234a949ae44988d162bf17eb911aad8abe4274b12e4a98a831933454b61e82b44264790ee569f22bef996856ac4b98aa348aafe8615a68a34ab2fd5311)
(k 7 9 0xf25aab42961ec5152b12e46aa2a82b445c85ea658a2c43c956bd568ab2b455b15ab091722e6362e424da25ccbe0a2e4c52b4498c596b56122b4d13145395a5296b432722b446b16122bb435acbcab9364245cad68616a4b50a9962afe2331)))
(br 127
(br 106
(k 7 10 0x2d663211628a85aa0e43190c5848b198a4b2d0c5435527c931435a20c526d32a4c860214a792c431692a309980d5c5196315106519631b8ca1434458c662a315311530d0ca314f3012022a49d41c6642232a92c43c92e1eca35fa661293)
(br 141
(k 6 8 0x9962c040b54ca0d631902a56325688991329b314558b54d9a2a980820b444190e51aa4104a941ac632850b198820cd258a66022b456aa497a6441ac632bd)
(k 7 12 0x7b09d6882a67a4daf458552314a9b3cb6022a44056a9b0f21e50a5ea5ac518a5250a18d7b19908952e4c54b4628b54da32bd84cbc404fa4189938841c66722331592896c0425e0298a568c9272109549c258a25692cb48492e5fa4d72a3232092ac6331511958c850a45497c841bc9797c257aad)))
(br 128
(k 7 12 0x242c52d4d51a25ad2446c7954c4413a774893d4c95226536bd17a1ec9796854aacb10f626ca9314d299152bd8d8796a89b3141e4da2fd4aa9058a648f1ed0e2fce2b588d3c524f24e8a52c499414ab9681c6a29093a1bc4d97e689c49d96a665e14a23c7b5a9e4518f6a7a872d88879445ab270b1315463142c4ca62a4d323142d4c532936995e83297e990f22aac5ab09)
(k 7 12 0xd115a6292d688c52a5731116a5483dc45622c4bd0b1266aaa4c455a146934b40f6954151a54c45721525ca4cbd2b438849cbe429925ad51721c5321bcb90de38a652f1162c25251a21220e27954b55f218a315494c94d6aa4c1ed2f4c92f56af6130d)))))
(br 141
(br 85
(k 7 12 0x2a69dc64a91a254cfc3d477688a541d521a2345ea8ccee6629458af452bd4295ea83cee8616268a32216032d2322b2529c603110b18c919232b12a602bd2324656212aa952bd6a70f0888f58ca62b1345063f428c9568858cc5ee7ac445490a152c52d44296ab1888950f691215ea2a4b15ec0462898ac5ea1ed7b09a9bbc62901465524656208342946a9344262838cac5ea20d7aff)
(br 127
(br 94
(k 5 8 0x80a945689980a5c4b84bc061f3310a40421cd31941d3225ea9c65521c4ef2a44cc656283)
(br 122
(k 5 8 0x35426d6a12a8311a41c65aaa93445a8f25484bacca3a0a08a852d4a99da0e32b1)
(k 7 10 0x4cc8468c1c58cc48792e2a4b9518b1354b5598d1314b516ab10d1548b52a562d541c6426420ce2d58c899808a3152710b598a02995c835506354b54cc65632d13d21e4bc9531588319662a44183dd4d669996ad6020b34cc15a22d4d51460c6b559906a90f205711cf2831eeb34cb444b89d9bd660de344452a4af3b41ac63285)))
(br 139
(k 6 10 0x4142d4bd809ea1015e901888d108384ac5eb433d813651aa5eb21051aa5eb1109b3c96a5e8792a5eb015287a9094451a404f55aa1c3465a888a97a9bd670f)
(k 7 10 0x10d88ac4b941448428c5aace42a97a828d4a106d559aa428c7113ad541ac4b98cc3c86a0a2ce321194066651a5c464b91370151a9431a76b38782c507190bd9a868c05fa16a99212b10b141af6330f0992f602434990a342b442ce76b108aac506bd8cbbcf72f))))
(br 153
(br 127
(k 7 11 0xad0d18ac1c3564284ad468962548d10a37aaa4b98a883ae4c535612bf132486029289a98b0983862c25ab2d17a968589a30d05a92f612ab7396c065e1f2852f4f5568f54b5093e41c4a9869ea80a4ab105749ae546126f93450112d7cbd5ab0f)
(br 135
(br 85
(k 7 10 0x588c57c8589c4f94cc448ca124447ad0df2ad0f9499013e622152a51433cbe5ead507988a5a44612355110d59dc34689aa62c05f23e4445aaa912e2b5f2b109d7cb45eaa30549dc63688344c53ba8df204b4f248952f568a8cd617c7c8f9355524656213a48952f56895d0707)
(br 139
(k 7 10 0x444d117a2d6226ac05151320ad84a1c6f5891140454bd5aab31aa0e24a96a798885ac443ca8c3c96a7ab5602a516210962a1c32ac532519193d5aa4b54335496c4441a9249c34589494f6221533d6abd51a20c711262b57b0d13d5262220daaf50d5888d57ac04f2f9)
(br 73
(k 7 10 0x3d5190b17ac447ca1a8cb540718c9e55218a797c88ad244b5eaf90e3195883c9322fce2575cc1c222795484e95938c65622a4b3152968f2712329d5c8399c45e89d58c340e27954b145490d4eae5f2524b31aa970d559c644a8a6c35aa2557a6294d1c573078485487948c449a952256125c98b2d1f24baf6032f)
(k 6 9 0x6aacd0d0e686be40853996a999685acfcf9888975ec0451a5e6a8ad25b1102aaa49d41b563234454a33110a9689f2106a98cb55eb3b))))
(k 6 10 0x3e65f192324d4c51064bc665e2c4b91a25c8468c64d4e2b984cbd7e24cb5058bd6122c65a2e4b11625cc5526bf8b9191a2345520e2b184afd5707)))
(br 73
(br 92
(k 7 11 0xff051bf5fe3f5ef1904698a77cbd1184846c1c88bbe2a1a32f08d3465ef714a4ba76ef26268bfdfb051460ae710ca388714ea5b098391541dee45c3e8a53d88ca94e2ff7eafc2329d18b094c831672a511538afc96a1262a5d4611a629533b838bf17f531535f91b5111a817e88d14a7916709092c1cf2a912a1dc71528b346bf6230f)
(br 104
(k 6 9 0x4144e897a2f3905751a65fabf08aaad197e84cbf51582bbc4165e6a84cafc4853305465faff08d22aef3f60a41d153fd7ef7)
(br 88
(k 7 10 0x414bf3bc4b48d2a52a7ac3c3d4a9879fe12a265493ec15df21071869ea444d5061151389cc7f5fa1f074ac2445d539291538a1221e4564b2f7b826a9938cbc4850938b543dd2d48567257f92f535152128aa3ddf19)
(k 6 10 0x12ec518ad51118292e4844b89777bf421e4b5115f9c60f096284665f0f23296bfdaa990316428882b87e956aa9425623071664452a8d878888ff3be42a507fd04e30710f52a0e222a56aa5556a9))))
(br 85
(k 7 10 0x212889a30f21287c84b10ef888ff9f8315323f5a2ef98858c3e2a2c4889114a8f5425630f1622229568afe0e7313243c2229521e875288890b4183b15520ee3d4bf0f20eff1eaef0ef909113be724fcf71fe77c848794777c56323bd0f1df1121e77bd612ad58888afc2bf0745622272839e4a97ac3c1fa8aa56227abbda2a3)
(br 127
(k 6 11 0x1071627b1ea5e8b198d4c8c95a6aa421258cac43f60a1ecf73f632099469ee1ed142883ac4d57a8a92c483ae65ab304ba65aa2948d2fd523f4264f643cb57214a54c3c9ca5a84a3496a4284a5d62a3)
(br 139
(k 6 9 0x1fa84a5abf02c48b88c5686172a507d1c5621323cc4572689ed4616268afc968d17a8b58894384a1c5c9a21a3054c84c93a7b589bd670f)
(k 7 12 0x1fb05212bf3dc8c9fa50d053f622166851557e8fd6884d2e4951c56b114c8426228d2131958884d0d7b0f1461094ba8e0aef0b5167059787b45442622a30fd1730988acc5487a9c48ac65623f42a4be38cfd15688fd5c868a64ad11a2c4a97ac44d51525c9a2fd59cee1e87))))))))
(br 89
(br 141
(br 85
(br 88
(k 7 12 0x3fd091093ba749c992851221ea4bb250a27464a150938cd44ca223d6128d0aa3dcff424da15af54888790151d3b8f8997f9dcf54e90f1c50114729dff3f42c644ee3e7b84aa64d5035a460285222808c66abd61e0ee991ea9085b80a32857faa4486767f86d22a912a4d588856a449d2a5ea1928c9aa46552809ac436767fc7c4ee4248d32406723fe32a710643bdd0aef)
(br 104
(k 4 6 0x2a46a9ea2831f3d5ff2104ba65fa3d52305)
(br 100
(k 7 11 0xa9254568956a8489ec7ea4298a0353242d526c7c8e921242fd1fe1f5faef9e84f5fe83d047ec864a27aff3de621223bea66b1217f8ef7b9863228eff1ff1f80a1448840ad55a3bc8f9018790177d4c988ef80c750a2a5aaf5)
(k 7 10 0x97879def5139184f643cef1de7ea550a4444d90f3fe3221dde8548c042a71f808953bc879def788a6410b2123b114a842c8477c461a0ef3fdee718c8ff4451f8088d21f1d7aaa43f61e2d5de4853212b4121a7a8ef9e93d3d52b1148552d5))))
(br 127
(br 100
(br 66
(k 7 12 0x6168c64ef24268bf44a8f74c97c48d364a9fc122835492e1aa8ea6480a325d0d54b9ae420d29726c99828f511941a65ee2464852f25405466316257521344d6549321524d4a9bc319010c6f520218e5aef3f5194b8f546501879250f726cc44dc047bc664687)
(k 7 12 0x1ab214c44e5215a86aa9cd18a8d554c64255466a9015482e51a4a9b44d92e4aad4255aa51aa4b72d1523bcfd202a9268355de4d3f43451a6a8a3354ad4f521414d2634b83ab54a308d5198c4688d5192a7b2dc7c5195a254a1a32a3488ad5a86b20c75254ad1a28cb5552f5))
(br 88
(k 6 10 0x48535202a908543842b450946c8c4684cc0480bd5530f1ea1064bbd67e528854c8912749c8d1418832da149a8b641c54358b6970574194a20da2a99dc644e66a2728acecf51ea9d87da8a163305)
(k 7 10 0x1194162a1b4e28d119429ee82b4440471548871ed72b52328289d2451a13b2d9c843cb5054b842a42214837bc65056890912d47e724bae42a4978f9ef190a92165a54c978fc056a9916a25c5ac05321de4a90f92841c3deb2114a2a28d9d8a34c86b12ea31064cc84c61bc7aa5c7aa0d0f1954811aa97ac3c8f84b9066b107219dc65a2d5)))
(br 139
(k 7 10 0x2d505122c916a64a0a6f20a64abc4cc234f6192912d4c6a79c8af2031108d6896284992f5308224995ac0446ac411aa73d86b11aa737b4480b250a0c9358f558a446f084a42917a85ac042d62280bd66687162404f531a9d530f)
(br 145
(k 6 9 0x2130d088a1c9b9986f53c0458864c14b12bcff071118ca1e0a78cb255ef709e9ed92163193248c95264c84af86842b24af8089d90eb10853da9c8c91a5abde22ef)
(br 67
(k 7 12 0x23441c6446ae45c952b5152232857eb243de2211a8cac4c9090a035b31aa5eb0f17213254b54888977aac632214d51fa84a02968f788a656a12140509269fb1f214f564bbc8c8c91631954891484b50b18ca2290aa488bf63e35490ac4c91195496b11042c65625c8235ab1954848a8214b418889913448a9642a92e56a282b524448a82a964c3410b19548a925cb55c856a328564bf5df3b)
(k 6 10 0x10f1054c89910b051ef0f46b449d8997b81a28cbdd328d8791923287a360ab10f74cad45393509182a524cc649690a57bf5ee3f480a15dec9))))))
(br 145
(br 123
(br 85
(k 6 8 0x119125549de8c88ca64a95ac4464962548b1324254cea98789d2a48ca1442b257f0716a2124e922b18f9193e4c9428851de9113246a3277ad622ad)
(br 61
(k 7 12 0x4aa6d1988a64274e277a320912155a3be22870ee42a6447d118cc151a5344650b0511942a657eb11328c83690aa5092a229b4650a995f8969273915d4e60e9d0875463243cff7c888a1e7fd0c98cb49cafd328546b4498a32244856889522ad14654613261115a1ad44aa155a2344c9054896a710715ad244896a42a560ec9)
(k 6 9 0x324214a91cd323254628cb5096b450a8d1256896a344a32b592a9438d110ac92a49949cac4248796377c453243c42bfc49afda29b)))
(br 135
(br 73
(k 6 8 0xc92c42a49b64cbc2acce3d9731120a2451a54819d0a54a559213b4b2a563071324950110142a5592192849c4ef5892121ab1212978ce4450983a5552d5)
(k 7 12 0x4252d4ca6c809a2568ab6ad0c4689b64a8c8386305ac065e25ac99290188a1d362c557330c94a89693a84a65623e5092e482b4468afc80a0a4aad4214914252a4e52d42546c91f8c940509132649a254afd0528a8486741ebeb155850e12ad14384c4425a8d256a9425622133949592a343c7c3d8af9785a9ec58aae220b642aad2f12a215627b6a8a94ec63084ac4d14686d649ed46a7))
(br 132
(k 7 12 0x235192e4c92d4a912658e3f2b098934950ef015aa6c11b2b5884ac7d92a32b6998a920a4ab24b18fab447d3225a49a3e9923e49aa656202a3132bf25536d50571d5922d454b548f926c92ad2a26c44932d50e28092ac95f8235332b23e49aad6307)
(k 7 11 0x1524b96a64956d507b2adab0109b25b4b2b65e51c151113695899cbd5a4ecc951899132d1232b11324ab2426d92b512b55ca32aaa4989a28083d9473b8ca75aaff17258911147192e60a146d5042d0d1158aadf22ac286ab58a741199ca4b3b58892cb592a3242146a92329d7c8bf2a2a3485922333b5884ed633f1625fa329d68b55ff15))))
(br 127
(br 126
(k 7 11 0x4bc7c524a724e32d52420e2d58caa446912272810fa56c863e1325697c8c9c46a85556d244c95a54c94ee242a093f22cf7a4ab4308e3190ff2542b2487898cb5052d90543c974c88d1169928c96a5d9202ec665e9713a1c4814bc1526b9139485928c84ba660a08da4a3229e0a99097264aa459eec94281c6724e532bf14e928973dd731912e5cc1526d1)
(br 132
(k 6 9 0x4148cc7c25d62255394b592a317e968955a895648519632d5cc1c152bf2ae3ead0c92fd198f80951c4da99aaafe920b1538e3192565ad5)
(k 7 13 0x28cb10a36a8a35c92d274a5172928a953cfd63190d55a8a32b48cb552515a92d25524650a2a319043a34a99fce5ea152a396b2429253cbcd54949d8f739428a97ab449c8d1879514e6329685b2e423672254f554b2546324324bf2ae731956bdc232d13264a32487aa4928a5a48b529d254cc665e2a4929254d92525552c95189696a4fcd164aa4648a32955214e8568c65ab21)))
(br 123
(k 6 9 0x4c887133194156226443bf4498937ec1443c3da208cd2d0f4ca1d6a172fd1a27ecdd0f26e29699278f5879ec1a2a92e5fa4dd4b43d329364cbc49507589073f592ab)
(br 135
(br 85
(k 6 9 0x11904abd5aaa91ea84a4a6a909888c9345fa7b0a96a856c5e122a46a97ec917ed17ed0c388c94a9113444ac26a63244b5aa64a54688a988ac6bf07)
(br 139
(k 6 9 0x82a64c90d64ab54b10c91fad142909345ea4ce22871115c9a223484c65620b523622b911ad108ca350a84ac54e7b11a11a54c45623f59293)
(k 7 9 0x172fd12a3887115295649052c5730715250d0764b543d59250d5a2a48d2c6222a5aa0ad51b24b90f613546d17ea1c324ee7a854bd6b62b488bf4888a97ab54d609d4251ab107d2fcaa84b2421532a73d9190e24251146aa42a6228c89984ac4849094ca225248d12e54c45fab9152849094c854bd5aa2a44cd44b97eb25272f)))
(k 7 12 0xd120ab90f5a8a5ac920a5f993170d12e60a4a42c44e529a8a94e2d15f8389732f4145c85538ac43fa544b45546afd929301c592b1af8712563e2c4c9152d15faac23f052fe628b9052fd26558a0ab4b69c4428bf49c9449ae5924e45592f648ab0fa931324751a4d5f849a660b491272508d24e0ab968bf4126952e5920fe37b243892a96afe2e07ec5e3e952fd5709))))))
(br 85
(br 141
(br 81
(br 100
(k 7 11 0xfd3453aaf0f71ee7f9c6322a6028507142952f51ea41cf510a719a95b9387fa0e3215ed17e92710afd80a2445490bf49a2627120f2542892a14429c5eaad2867a90a2469f9386a9532bc7c8522a3abd55295)
(br 104
(k 7 13 0x7aa7c4e9197e9415490550425682a99dc7c27e4e2949d8c88aa75fa1fa8962abc3155e7aa3e15e889847a8949760e86ceca198a7ea2523ae87aa448fa5a889537a9c47aa3441cf53cb16724847aa4488bf52e080d04ef2d0a580c44388fa3b87e95d129dc7c4e52a5292e45d5b14aad95d122a73946bd5530f139879111531f25a9c952f580844c44af0f24c95244c7dfa4b646ef)
(br 88
(br 119
(k 5 8 0x9c8f554c4444a72214c53d553010c5888893155e49ca97ac247a9314563eff22323)
(br 128
(k 6 7 0x1f44e89cd0c90c650a711ea23283c9418d130f42aa43d52e3695d43521429230ee970fa42c1d52c5)
(k 7 11 0x7121e7f8a1c3cff3cb1425deaa9054b14f541c445490f4495a43dea2a50723e7ad6d8a1318f95ec50a987bd5060c57f8c5879dc2a49787bd4e3091527f91f214f710a7ac3c268ee7a8794fd0aff38857a226145415e1e3dc9f43cff4fea2851aa6290f3fd0a7aaa50613e57c1cf7115484a942a5aff12e8abd64b19)))
(k 7 10 0x7aa029109547e02991411ea419df114483be1a7ac84449eb114aaa4415473fc9892f211fa466420ff3cc865a0ff90cb50b010854a90f3be43114c89fa0e10a838cd047f8ff9d90f3fe5a4ecff8f8970e2a57ac84296821df4123aff968ff7ac04224919c48c9ea83255018786b3dd2d29a38d052377c4552c5))))
(br 145
(br 123
(k 6 9 0x3bcc51117789ca2a2bcef3fd0a7d8cac4988ff106af8c8489eddec90d54491162a4a44492906af222ef3fe32a9)
(k 7 13 0xa958ccc24ac94050a404a912a92b2431ac57a9f266af05ec261a12ac925ad14260e4242665a53e22445a2648851ed7a9b10a4cb1458810f3d485232d444aea980c3c29e5a15262c04314a980a32b10a999b250a404a90e2c918a54a32b15ebfc1930d25a214d59096221c06b60c580a1458af44aa42037a156b0158c454eef))
(br 65
(br 131
(br 100
(k 6 11 0x25454a447e9529f12aff16a1631f4889f35552f51fe2a53ebd03dcc3533d8611a2a96aabc7b8a0a62809e505122f723254ac55e465012327ad448fc95174f8fd465fe85)
(k 7 11 0x914293a47d05389eb0109580b5410a951274660a9180af4388a0c050a405ea282795e8a0c65aaa909c9c64e43c54d0b414b552152af2f4f584842a3422a449d07d244aea93fc1c4c20fb395450a4d4b5354114fa209228554d4e32b10950956aaa42a5aa9d579052a5ead1))
(br 138
(k 5 7 0x1aaa90858c9ea214d57bb243fe623261a1df117a8ff8cac4d1)
(br 68
(k 7 12 0x17a790ef21ef55ea44b515e24e9d1b4615e901649112bda22f552fd18a4e8b15aa647e8b59c95223eef3dcee274910f24e923391a288aa5ead51ee14177cec8baa70f3f49ebfe423dcb52823d61e155de4fa7ea98884e5aa54c3453622f7232ff1ea888918cc3d624647aa32ff648b159c751365494177a32ff04aa427ad4cae2557a245aa3bc318aea958c3e0285)
(br 152
(k 6 10 0x10d3f448885264f2214d5264d110a84b252a0855aa7301425635303be771158992f702d592465631f18a648c558cb5322641b632b11de8cb250aff)
(k 7 11 0x254888ee992748ca443c93a488d11ed2c36888b45091a2f53c9193453a48ce458c9c18b114c8c53bc7a8fa48c65621fb193d5013fd92850ef8f8b516a91888ef5e95e222992223be020aeef3fe32b10ff8cb250a09f54bf4255a22131958952d5048c65620ff58c655264a14db3f)))))
(br 153
(br 41
(k 6 8 0x17e1210b53356033d202233254048ca2e7158c1c1c51217a42c660ef707b9c5926885e8c942a6cc580842d052d12e42b1562ff)
(k 7 10 0x6acecff202464c514aa97bc44344c92a6a625d620f2c9232b15693925c83aa5aaf519254962136c956af43464a424a9344be1dc8922e7fa6e024245a92254b5441cff64917282ff80a14d6214a9506420919c95242a24ada5c9c919428713d55210a388851c5526b9da2f0758844ac456d1944b243b8ff4d95b355122327183aa5ee63))
(br 161
(k 7 13 0x778c5809a22154eff068bf50941c68bfe3ea388553cf43268e871014490152a2e77c8429e0284901838574d18ac7ca77fac4649523464a424c9112d17787d1fea3a6c6a90a898094e23e2ba4499202a520222f5b7aa24344c97ebbe421322b522539ec406725490a89091808912649ca828984a76ef07a8e30945eb6244a92151780c1d6263)
(br 123
(k 6 9 0x10ac5088a25ea446624c448ce4858cac42330742931538ef3f4879fa8c8f5505194c5de8544b2421ef54644e5358cc1ce2a9)
(br 130
(k 5 8 0xb13244cb14d12723250af52732510a4c98b012022b4d17e880ac43e87ac947142b267307)
(k 7 10 0x1071a32529c7ac04345fa2b47d848f521602ef07aad442af6023f5a240483b5552244a910748b54ad048c1e4a7789b80a15926b08962a4a29e3206ad6d52a57a8c580c8426485282918084892ead266121ea56a448925c808897ad6e1e1194050b3915e7a8bd808f538c24a09920e2c53d612216021ad1f8caa60eb1))))))))
(br 131
(br 123
(k 7 11 0x255aa1c55a1e58b0915a8c84ea2439ab5aa0794cc258af90717c8a4a4b0f0e642afc4aabd1a3e50962892ce632b113944931388a8a14b516a2fd0a7113a5a95142a0e32c92929288ca14d5449256283569309444c94a911222c549488919444f99c91126a52c66bb6d07762c24e2a9)
(br 132
(k 7 12 0x2b4950ff27d52c50a98085492ed54495b4058a1534d3252a524950c6bd5691f21e379fe93388879ff331574cd2e2d495316723fd531f0fa4492a62abc3149556af44a98aa8871315f24061e93c1ac42a58a13a4ab54c55785524e399c44c8e24ab241cce2c51430e357ae95f1be4ed5498952b57abf)
(br 84
(k 6 10 0xc94450124a1c5f26894180d2c57a5a88888cf63e344d5418c949a541a35d2b949446a2344c996a8c8f885444aebf05f8f92d444ae49925405021bd2eb1)
(k 7 11 0xc53cbe41c4c5404f257ac4928ad2544aa6e3ac90b17c9a23e492b24d120246ac67291202648975890525da240451be4809f2b11623892780b250a3e4d5202b1324d148cb44752a1c4c558882a6c7125a4b4e69564905324c509cc1522529c602b50414bf928934aa6d927c8a549d6d17a6a96271808af1454b4ee71235a29d))))
(br 106
(br 123
(k 7 10 0x1f31f0ef6482a64248bbdf33d4947c99292c545684a8e277628ad0a9a0962c58f8a68b10c289abd742251a2c44192a6162ce66309136295de62856bbd222143c93152512ef5889ea5438a7277b144a89b38c955311)
(k 7 11 0x24254962c5162469522c58b1f1629095b579418fc349e848ab484b14d1518ad344c55f8bf13d506b641a8e1af90bf4c92244909246ba4b8a1c251f444e209758c258b011018f911404d11f2809a27b9e9014a88324c7b5882a682224ad4892d47da2f94047c953115184ea24a91124eb44b18a8c93e44295f014442be034325a578689330f3b8a90792455e3bc068e404f9254264a91e54a7749a8e42ef))
(br 136
(br 123
(k 6 9 0x5684992d3dbbd12f91313bd194cad4988f9928ad1469377a32b113126e2648942afe72c5058a14b529632464a344892ac52a090a6ca244c74ab94a9921292a3277a8d8aa9)
(k 7 12 0x18a9318aa715a2c58b090a94a84f50a8abe45392a82c255a688a90974c9530962c7d25085136b52a54a0f6b5152b148c041a2572c60a4f448a8ab1a189134448ac4f60ad48ac4d1126a95182455ab11a3058a850c9351ac458879689ec568a962be642ef))
(br 86
(k 7 11 0xf70508713a2449da1ac42763ea37cc544659229e7e3248cac4d14e9193be42ff2863bc3bd3a8ac9543648a19e49d47da213b491223c89b4ec7c15ca74297a2c4910e29d09127563158fd0df30f1de10a7d2440f6852f6722f62b258c84e90b193bd922c4792441231f8789d24a918ace5f2f721e0c23ca32b17b8b126d1907758b145f8a498a4ac3d63438f858a44314f2488c558d0d7b09)
(k 7 11 0x3e496905256722fc49a5552c91222fd3a2fd52d1202b1054c6562f713121e8abbd120e2ff20a7bbbe320fb051de87a16024c4215ff191099891f54a559247c934041c4958f8a58092d2bd1f77c3da2415091495b44991d8fbbdf22a45f984b115258cae125b458c26030f0ef4c5f215eb10daa984bdd8a4b4a927254ac43892ac923e96b447c8ff649a31503ec540e23bbfe721fe579f62b1958bde4aa3))))))
(br 100
(br 127
(k 6 9 0x929ea8d08d53912214e3191ea4c539428858c91f215faad22a8c9fab90859291f0be4da160228291c9420d33014a84bc7c92a32855689520ca710e714a44b90620d0a4ac043692910f3f41c65eaa9)
(k 7 11 0x12d3d4af0852a602225eb0f135202fd4661e25a42c3ca394e465eeaf919ec41a46224a90a97aab491a76b987a1c7ea0a414d220aad429ea52c83578853d5524b4af9192d1438a8ad54bd62e1438a9528320e8cc8dee9f))
(br 75
(br 127
(k 7 14 0x132c525a9194f48e428c91d4c82dcb4f54f86284acb64a7ac8414e817a8870ee9962c65aaa920a3165a25ac54c847e32fd4b4a09019686b8caa54ab911a09196a2b350b6389b5214140e31f36a1c908e2998c88ccb4aec248288948d0e2464d4cc858a404f51ea84a0221c998cb155247c8fa1ddeb1)
(k 6 9 0x1236897258c3c588b99691191bbc1ea8fb15525c962162f547d2d2232377a1c5c9522a4d2829194285c9622a53368cb6469f))
(br 70
(k 7 11 0x87c2420a87a469184b14445122264621c56912ff8caa4878ef9182267a86917629eb0f48e1243c579df2321e9d8ef91a1cae93b9c95247d054ecb61ac8321d0a45443aa5eaff8cac43d61e20a3be324ca164625a889eb0f8b8fd2a53ed1)
(br 65
(k 7 11 0x215fe3fd52c510e1198f9ec697fae46887fb15522742a58a872642760e4662b055ca7c8c844a1c44a764f8c53d5ff1954b543d53a42901494f52168621dde24644a1d8a2644295c8754887cbd3b10a8a98a31552ff1de4451f4f890ced1f21442aa5fe990c23fd113d5de4e48f9eb5d628ef8a88a9f4979fe91a766d54a1e3222b1f3d48c9ea9d13e851092464610e4fce50936b160ab1)
(k 7 9 0x2642b53ed11273f4c5838fd3154ab929615e611eead94e8591a4e242968af9cc8d8ab10a7254f66283150eb952862c04d107b68ab5aa185390d19ca14978997fc649c8857f8852469dce50ec5222ef58852bd4a70c54c889589254650115d4aff0c55891216c9b52880b14b191a1d530f)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [107, 99] [105, 120, 102] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e3
        · exact e4) h3 h15
