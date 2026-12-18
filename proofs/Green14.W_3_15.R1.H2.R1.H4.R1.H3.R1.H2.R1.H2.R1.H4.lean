import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H2.R1.H2.R1.H4`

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

def rootR118 : Nat := 0x400800000000000000000000000000
def rootB118 : Nat := 0x20000000000000000000000013ff248000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 118 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 ≤ x.val ∧ x.val < 118) ∨ x.val = 217 ∨ x.val ∈ ([105, 120, 102, 99] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 123
(br 84
(br 121
(br 140
(br 85
(br 92
(k 7 8 0x7ea0ec506d3f67223c7199a948a8da4ddfa41e661418ac7d67491519ba66504c517aa59c93714b391515769f3388c347f915a78fd4563e11e8d2a2a5499331b415e2a9129afd5e8a59b415e8e1b617152cd432b)
(br 98
(k 5 7 0xfd20c88c4c27e12475099a8a395c8c89c1c2233786a56a5)
(br 94
(k 7 10 0x284839218a9f42d512454fa4d16a16a891f52e2229f9188f19d4b371214b915509125b4459f50a46c8b47c4c1b483ccd213ec945a9222c49f918399dd2713e8b0da7d2462a1dd5311ea990caea2e0e1dcc31073784347d4d4a71)
(k 7 11 0x851b657152561667d90c94928b342b0c41c8facce23fd1f44ad45a8519fa7724c912d4a096221658cae2a54e0e44c913f5668538875214426a7072cc4ad23155083b95e48c38c1d433520e59a14fac9))))
(br 69
(br 103
(k 6 10 0x3fc6496a4945d17a5a9c5434b172648bd4456a1725ec94c550cdc5e96a4ad8a2d49a2d4c59b81757a62a864a2d4e21c48f5c9bc6487e9357a10268bf5721c4b9172268b929a856a97)
(br 75
(k 6 9 0xc914ab90fa26972bd0ff61856c559229b35494a50a3a3cff89c557b2122a454a55c87f9d5a228440ae57afd0349c48109ab98f90d889422257ab5)
(k 7 13 0xc510a0cec329d7ab5112509064bd1f0a14fcad7214e89186494ae26affaf8a3a86a5bfe925ca857a093af54e7110aa10aa84ab5931513a4a48fc356a628b5345722748aa4ab907186ad57b0717217a892e56a222d141a944684deaeff0fe7fa0ca16888f9fec35a8771071f1fc41a26af16a42bfd92b3)))
(br 77
(br 80
(k 6 10 0x977fb0c2b4c3598751ff2567b44838ff12d7fa372509f56cdd9ec52468399e33c71115908e2ffa485fcac7fd250748c8db3c4091e4ea5e4a0c64f95a92a23230c63fb3e6ebd)
(br 90
(k 5 7 0x9126e29667110c39492118b2d7f8a30a599c461a6913e528ff434ea850717f8296a27147a1abd)
(k 7 10 0xa52367fb443fe464354ac509d13ad1618ff14b370fa56a9c33d1e56c957a97111529112be4a29423d4a6909d434ff52a15a20ff918959a59f492564b5ff251119191f4454a2671167cdd8a242ff23e99c34a88cf4e9213f5fe710754b921594c591847b159e19e88ccd6352cdc40923bd9fa9990b908cf95c957abf)))
(br 133
(k 7 13 0x11525c445722958a9f25a21b072950a4ce2225c88c1e828aafc528c942abc15b0d8a9072849ba5d7a29495c545e94a48a5d72931064548910d2e60e8ad3c44a9cde3f9155f897c5420d0aa517286c1d3e11586972774445aa848994b4dc3b9732f29af52ec316a648c928427a0da213d722750d19268cdc4dc8da0ca16890d46d3764d3cfe23686b255e1a29d1119bc357eb3)
(br 141
(k 7 11 0x1158f942c90d15c8a562a7c6291564abc2856a0d152a0d8a45441c7c85285921069f5ca8c14752d43358a8a35284fad4a16791f4443ea85334b888a2a892944549f2a6ff96a228fa5d06c307f5a92e0ce3fad5064444dd1343a859e1f41d5071f10685106af14e8991521506a16483b81dcdcfe8d08d3fa849aa4a9710a9294a979fe836889720c67c44a12bd72b3)
(k 7 11 0xd10cf439132e566770d15f8a5618811a30d59a146489f2cd72930914faf44b847c5592454a52667ea5d721a464942bd12299ae59e16a50b3c6296a5c8c519f293fd93230a4ab4a16485aa7ca55ca5c50a3e51d578987fcb64a22aa6a7c34b3c33cd2c9a48a55cafd4625c67ad4499133bb244b852a4ab13bafc126972fda215c568fa81648b55c9ad672b))))))
(br 100
(br 134
(br 144
(k 6 8 0x67a54b5454d517e68cdc5997a2ccee1aa4a9dd560c63ba5cb38584a9dc99a6e9fab4d14581dd2a6aa5c5f95b150d12b49534b3e775f)
(k 7 12 0x2562556683ce41c4498ee48a54d520e67b167294d841273b3551520ec59cac41aa62c7e72d109da8c488ee51aae3e212a3958750918f8913ba5447ce2b50e268b552e1d4ae926952d5662772916a9989351cac5e95f1b678d507748a54598a38387f28c913b9c62b41))
(br 104
(k 6 9 0x47c6aa5a2cccfa0c4c23f2b8384a9ab2d89ca42ce3e8587d19e2ce3e7517e2fe462b52e67a54918ff5991b67a1491b562721)
(k 7 13 0x25655c1d1521623cff33c5592e679dcbf89c848a88acae5227ebf41c28c479b5572b8484ad671320f2910a22cab216ca6aa17210d315a4a849a884a27611498a949838af89d4489916454d595a865247c84cdc9f8cf9d8b333e6e0a31ccd365356471301ad4661cec596472b22cd589a174990ab433c25a50a8e4667cac2a250cd45e9432b55c1e12c5)))
(br 104
(k 7 11 0x2ba24e4a88ae48d946b31665457244d0747c8face52908296bab98884eacc495138d9aac396a5c4f9116789d3fc8991b92b3d662372519f131aa85c1c33c90a2e268584ac86233761a8494a4288a1a44d0d5185ca522e62686a8e5647c8887d1a4a594c1c41a82a58b995c34d64a439cdc2433b928c529469267112166f0d4d81a4b94192b529672513a86c8616bf)
(br 144
(br 95
(k 7 9 0x4dc11e9b5a93756812c9b7f87747d1355ac52b490852267d8a9154a89511311166855a8a514abd136b59bc3427682274ff2965a1dc969a496a952a14959d04529667fcb4fa25a4b4e233d429b0fa52aad7b25)
(k 7 11 0x25485b564a47c215364b4ef2507747c8fb56830d55892a5ccf50b0c26e5a4495a294456822965a7d14a22515a0c35564540a69593697236cf9689733e6f2550af44dd8626f2b678cf6a88f2ad2a0fe33cff61cdd5a0712f52e59a6c8890a6789b2aca75ea248890a444854d95a5e88b67cde1ab5))
(br 136
(br 134
(k 6 8 0xbd24ab913383b1431536315133723e89a769ba16156294cf4dcde66bf10b1c51f46c2263b33a08c52b4af91d85a248dd466eb5)
(k 7 12 0x4b45a66ea0c7c4cd5707123948b59b9561faab0ab8fad57226c92aac2ac8aae63e92afc4d97227d572316a4b99e27e47375ed245f8b5146bf5c84dd5ab51254dd7ec51375a97eb93589ba84b0a9241d721fb619bad51617e5a9155ed249ba82454468a3a0a6e9526eb5a485196a7ec7eaab9272555fa899552c32d83b144a84b6667d5e92326f515c9414b58a0e2a35fc95573f))
(br 132
(br 134
(k 5 7 0x44d2b12b44a0f3317b372662f656bf0ab22e824be924bc9bcad7ab5)
(br 149
(k 7 10 0x17ead17e1aaa3a083aaad265eae4428cf28d7e0db3f41c51c8c4fc51c8e9285162a0af556c508122d9e26a42e2a26d6b495e891d841d4952d6c31d12316b4bb085999f57aa9fb2912a33d6b415c88b116bd1374d916cf0a0c4d125060e91aad8aa1)
(k 6 9 0x5e95ab513517a50cfd12ab4a42d4c518a7527e5e98aa155c8c6a97e508559aa8962cb42d55a629494d8c510a204b95097ab54589f923a4ae447489cb67e1c5139ab155707)))
(k 6 10 0x11341c8a8bf1428faae0f3f16a1dc9319ea18984aaaca8c8e0e244a32fcb52460d545ad696a18a88aa85377ecac03a9aaa38f95eab276b5a08469aa932bc57afc56ad6a30d)))))))
(br 97
(br 106
(br 104
(br 100
(k 6 9 0x94bec42d1b4ee4294c8c4ee1a2b71f252f58da5ca4a1a42d4196841c6c48bee5307045c2d230ff3ba49291f749b682766d3bc352315)
(br 125
(k 7 11 0x21e7f0f21e33e2633e36fd43496a7625a3c94269a4820d0aa5a0c543f49fce485a86779599fcb50e1fa430ee9fa8d2310e24c9721c7f2188751cb6764e44b89c9b50f3f50f2f48c1fe6e2b37b0daef43cb59f1110f889ea1fc9143e5a3d4a4c55111230725b0f4b8456d287ced1104fb4bd4779153f9674fcef489774ed5387cb506244a32230f4691522aa343d4329)
(br 135
(k 7 11 0x12aa321c494a0c4e2a6794183a2c0ff3b3d5465050e25323538cf2227ac1d168d083c6e52454a520f299d889a7b5f11b3b4292921c83cee22276a51769dc8d077aa0c3d46926b079d91147c26a6322e76f58da5c51869252909d52e4561625d150699d9eb0733d16a1)
(k 7 11 0x4ec9ca7644d9f254447a8bb28e2627e0f2920e455079d894c1cf58d888a6c96a223fdeb1b91a5c9da2a0be67cee0e22a69246264cd154d93b20f290d244d22cf8d848c54244df0785888a5c11b459a62289b3c22cd20ea67a6c67a2d23159b92933c90c2c454ea9491567a6e46a1))))
(br 144
(br 122
(k 5 8 0x12d04a95641a9453a5e770f1294fcff4b92926d4243d5723)
(br 80
(k 6 8 0x44ca1a3e89d848aa2648e17492768d82ad22f913e51956cf89cf433c45a37372170f3489b9747526ef92168da5c9da268db3d2325)
(k 7 12 0x1dc4d8eeab19f0f097ced1b419152949b43c46d363bd055646c9b5a87764c340a533d264ed46799e8919dca307792a1b1b4b88726c25e7aa321a4353643d1f10acf9ec6c9191348d4647e36775583bc348da3a215233d64a54236534b95623655c7c2ae3e9b26891a5a3e4a7936cfa0aacc94288d90b47d2f2d48c91a16c93bb14519164dc9bb3c48c8d6a21c919dc9da371f1f28aa4d92ad)))
(br 136
(br 119
(k 7 10 0x33d372326e87c2c09b96a44fd50844a2c9b5a91d1ea449ac50d128b87cec2953627e71948969412467e8926e2b64b15438730f250a4c9b8b597a1c97a6d9efb044d0b449bc859deae2345ca4489298891dc89a1d46ab)
(br 124
(k 6 10 0x2b44ee0e8310f839369190726e7643e169721e9b8914953748d3685a849ea4a49d3789896a6e4dcaecf1469bc7c8fc3e768588f8fc5723e6f26e38a7e46ab)
(k 7 12 0x7a9074ba6e2c287494f54ee1e8b1ea3d48d20e1e5aaec28271839125554947d259da4620e44a7c67112871de26ab0a194a5a568678715593b43cb58a2462247196b140868996ae6aa31459224ac88348a867a28559141286c24e51544a0eb9a48369223f90c569664a4ed23495297abec0fd2241ca323e67cce8210e892a27103f44867c6ea3375a93b4a4b4cbccf20e67d44559391fcb567c6c94cfdf70d)))
(br 124
(k 7 11 0xb913d96a546294c96a24434b99dc1c4b5125698a791369192d8590d0714b61f079da5c25426651c7e830d12347e82c5428969c47e92344d47413baac10b41e5a914352a4ed1f5693b0a09c5571f62b244944dcee5a9185c9172920e9e9172d8784899ca322e265842e92351c962a43d154b40bb2d48c9616a1)
(br 132
(k 6 8 0x892b4448b55d87755cfc27ec596838cb523a4c1c3bc7cf504d8ab83d063e325ea055c7d123bd06270d)
(k 7 10 0x13b47d0f020ec30f9dc1c87848a4e0efb0b5a0f5111a2d4ef419d8ab8fc3452c46cee1e0e248a4df61467755bbc878ab8394f43c1d6c292c1df6455dea10fd0ef0d628a4c555a205ea0ee7120e48a5438ab40e35183bd491a2a122fb12a48aae0ea19488aa84c50ee8ac34292fb13f21aad4223aab4d58a46d3b86c1e82c9))))))
(br 81
(br 85
(br 59
(k 7 12 0x2e4445419991120f418d91142646c52123ec88a133322284c8d8a254fd64afc55df288888d6e8255d1524b4189812e52c8683538d87ea0e2862ac9111ae90d9c8c53e4afa5ca590925434b98ad06762724fd39b6a828abe48acd6471f1155042d5123694b1149626455250528a341629631191bbc9292146525899218d88c9eb3918a58c9646ff)
(k 7 12 0x3149513b46cfd5cca4a0a467ea37191197e8898dc84029cfd0ec53e821e46ef448398d6892fd2a12e2b83eb153e2d4c543c7c9b1121a0d638d058a247413257e0aec50f9a0a327d2253e14ca093f071f50e8510920ec93fce258a2224a7d224919c4959091577bd43e5154592322cae038d84398e31f62cfcef438c9314cea1))
(br 125
(k 7 11 0x1493d4888ad2562a7ab4483cd4898e2284f564a04509ea4be329484fc8e424d438a224bc9f7aca5a31b11549464c1c64a432fa491b27f2f7a93f4a6220d13267218e432f21e5fc1c316825057e4696a04aa44db3964cfc6884ab267292c56770d1424ee221fa92c551924aa48b53150e4954994c4428652ef25a94b46ee24c628fa3aa849d926454b550ca4388fa16a8734c444562250bbc1a4938ab46c2b9)
(br 141
(k 7 11 0x8fc841c4b986c443463e509eac91ea2273d1ff253d6424bc18e9a94c7c62a7c92b3da32d08fa46d26791f8388f9eb4d33d8b190f5648a13d6321371990894a7c50b3da32303f4b8be1930d06d10ac5a699f2114a8399ed1318a19cc534cf41e868998c8388ca859e2852e3ba982b921344bea50be15da3070955a89299c6897c5750b3d170f)
(br 157
(k 7 9 0x222bf43c7ab247aa2622af5648ad1b4bf1eab52bca448d425a850a2e1e41d7e25ca1222b525292a72888a1444d18aafe3eb90d14685452188d056a5551510a888d192a724e52590d057e41c4555a6281fe1e6b4ace5930d)
(k 7 11 0xc9172bf16a5085aae50d1f28c8c986d7c8e4a464c345a942b93fe1e222b9434ff17294c1c86b3d7e8b0b52fcae2fc44682b5868b52fd0f7fa6c1934d4a45a99250d7c8a9f30f21a3e5fe12a631d572444f994afd162e52933c4292643c3d77130b55c8284b53bbfd3611a2b4f5284775aca44456a50ae47a91a5a92550bfd7723)))))
(br 86
(br 100
(k 7 12 0x4252154c8493b90cdd293fc7ac6c4a9374a51b43887ce529485265113f2932946ea212945cfd495093b42caba86fb2264a537a1a2e4246c899f76d68c54434d6236874a53e42c21bed270723e49893859132164f62757157455268f85150d0d1622c033a2e275390a3a9d43676f910e43449ca6961427aca50d3fca1c4d1624c4861a2af3d0ff497f9d6162527f1428693d90a1e36b3)
(br 90
(br 136
(k 6 9 0x8c9f70710ecf0de911378a84aca50d3bc2ec6b43917374895c3f91b3ec9b9de914388723684b3d3e4a494c644ee9277c3c277498acdd16811513bc5d9f73f4388733d3e21f0745516b9)
(k 7 11 0x771171f0b333c429ea26c8734d44e22e459a0e8513e690fb43bd5021171f4889491533cb38da1c2ce529b08194a2d431921a7f91f5c92221c5265f4b42cbb1ea8b4088b3fc9fca543090fb409fe0ee9b22c4393e45a065e1f65d8f545a068605a3a9028b1ff23252b3157599233ecee4fb3e3721))
(br 80
(k 7 11 0x1fb3508db3e427ec945762226f358482ee6f2390bd4498755d93624313458bb13e5d9f67302b9f46a8b9b833a6ca4a268b7fa3715236204e6574fb0cf90c6d0e48467cdc67bfd362f48cc1c103572f66ef945b149491b90892ca60e4a4879fa7559892ca5111fe8dc859e129439a4a4a4288845c3e527d2462ad1)
(br 95
(k 5 9 0x839ae667e8fb90a7c484f93a9115c913111484a28c99c8a8b97cd0c40c1d7a8b)
(br 70
(k 6 11 0x45467a4491a0e3ecef8ac44489fe5c87e922246467da1e7310f92ae60e26e3fe4646e1e73598ff4a442c3cfb0ff49c659ed1)
(k 7 9 0x3bd0724288a241df11aab3c3be2210b396889ba868db3c4d90e1cd276990944488f590957244bd448a1d7e2a4445caf60e26a4daf4a1a0e9367c642254e2ed0e344f909ecf3bd3644446d0e853d4455253d62250d1b90af51646511222d112a439368a89d4489d2f4c567c85f679))))))
(br 66
(br 141
(br 104
(k 6 9 0x4648ca0c28488a0e2b370fe83c3c8aa4241c83dc6324dd0f8f9ea751fa2952288841a7c8b64d349187f20e8b879933b0f225ab34689b22d42cf)
(k 7 11 0x4f438bd4629412ba9bad42d59efb86c4441ce2538b10be7fc8c318ff89acc5a9221bca9a0e3e50d571429cd4e1f07143159a8ab20c419fc55906912ba535ea5457b0f2821eaa52cea21171f3d62ab586c6433e1e7d8ab3ee1a5083c89b5591350b3d8a3fc2c506a516ab38c94d0eeab2cc43cff7ac8c5583baad6acf4a84191347d572d16719055936c567bedfa4659321))
(br 131
(br 134
(k 6 8 0x10955ccca8855a2e12b516a2fc832222d4e2a4aae671917a689364251955a770f1225a90f222a4ad63243da2fb)
(br 85
(k 7 11 0x44e7a92cfc878953d56b491424a98a969352d74954e1e14262cb6263d4c591c244896d526662fc9f8990b48d3314799a273f24689a673516a8789a9c66753bf93317a62d4dfb1908344e324b4fd9284aa270f2271921e495fb4162be44893b48d335093542c4fa1f2325a27c918cccce613350afc6f27c86c9)
(k 6 9 0xfb1ea1e58a4251918b0f50a2c15345afe3210f419c47d25562285922fcc91bc33e5a8cccc7d976234cf54d3b45c3cacbf5a29d)))
(br 126
(k 7 9 0x87a327db14928bd8c846acc4961ecf68a744a8a19e8f992888a42cf24a44d0f227419ebe58a4fc27ef92993f33c4c9f8fa59913494ab91333b15f3338caac3e433e1ed192a320cf213e455a864fccf1910f599414d62a67b4626ff)
(br 85
(k 7 11 0x36a1c6b0d6772ec1dcbf224f51acb3999cc3893e13d0e25489378bf12a894f45fc944ee1e3be6e91bd49193f3e66719246465f21dd9e12a7344b147f571424887c99e91b16ca1667cc2d13086285252450f39c8efe530a1315199f97e1f3193d4c58799e67)
(k 6 10 0xa13d45f9237db148c9ea4f51d3d5422fcb52858a0cf688bf5ea2cbb0d12f5de285f30b1425e99efb39cdc20d1917fa8cdd6a33c9b44c5ec2d3b5f89096a5ecfc5ab3df70d)))))
(br 126
(br 51
(br 104
(k 5 8 0x17211967a4d3b2507dae52644443a84fb1531450a367f8a109389bfe9275)
(br 98
(k 6 8 0x84a327c8ff1f71b236ab909dc2fe4a848bf3ee424842e52e8112e918caf44b91910efb5c9218d93f44c9fc6557111194847dcfd2e2a71915709838a08ff9ec4d4317243cff55ccc5ccedf2a1)
(k 7 11 0xab2fc46c7d3a8ff102559dc8d957115a8bf17e55914752d4a55ec6408734c957a1de87232914248d94e8987d95707a4a2a46c5faaeaac93a9072331b23a84a048cbfd6aa12324a53b8388a1f7290fb4ee53619f8bf115f2252a10bf7dc462a25a24c40af633611f63e53f2f63311528246327723294a8422655c64fb9f8fb77c456ab9)))
(br 141
(k 5 7 0x4653503bc965a7d84b96667ad6332125a8f89725622d1)
(br 131
(k 6 10 0x464c508b8c9a29d0f93251924a62d04ee212a0b15424657aab0559f6b58c8fb92ca44e8ab22d7a177195298a4a445d256ab9)
(k 7 12 0x55c441733ba1c3c5c8b52fcc9345fe0f9628fd560c57ca225c9a30f9dc7c344558bd5fbe61687c940f95ca2c45aad7e43c5ccb4c968892a5ab91f2679764baaca7130b95292112594c3c2d6924beab119f92125e94c459efb13a2fc2e6ae9f956a5a66f95e9332745eaac4cc7fb3d7b253a8252b97d9573f1292e66655acc979131495c957338897acf5a9293fcab12e3ed26b91562527f4daf54b19))))
(br 90
(k 7 11 0xfb23284a2c2f4a1426aa7a89d9334ee929b27ebb2bca425abd8cc6c4458a0bb22e92770fb44e7f112f6327aaac858269d4cf4593b3ec8fc651142444cfb4eec32d9fae43ed3b94a2247d112233ba08a089f99f3b7dc46a2504f509b22caba0c7e130d)
(br 72
(k 6 10 0x2e4c9948fb43e1b3b2851121e7d95621a88becaba08a58c8c564ce44a98b091133ee323eda21f6d18d8bd3ed56315732d)
(br 135
(k 7 11 0x4ba944e90e4b916d112e45b144bb24439264d83ca1d7621ce64b52917296a533b46d1757096a764a344b93a9111567db24d14a89325cbb528952849fa1c559117da5c349428b62d04464c9344b910631bed2e435292ec1427dd859286c6d0e46d0d4d8951d49d13a3aae444d435caa68db15164f11b2ad0e4986725a439024f4d93b46c94a235d2365ccb516bd)
(br 153
(k 7 11 0x12907a92b394261a1eb1b2ae52c923e679922fca1326ae46d2927929157395ec8c254c58882fda2951a2a594875254c5849092ae1b4124a4953a23e972fc55b24abae4ea2368326c4da5cab52822d7e55d757b1905ea2c9b9491909f4bb463627d41116bd5589d1d4bd156a5315732d)
(k 6 9 0x9c925a0a32ab15624b4146516bf26a4a6baa110e499294ab243ed3a2fcfb5c8c93ee36116bf27c459bd572d17e46e467d91b9697a24c4fc8c4fa5aab3ec4dafc94a3655b26ae6d))))))))))
(br 85
(br 106
(br 92
(br 136
(k 7 14 0x1f30b46c7c99f132161e49112247d8646126ef6780ba711d46db0bed132c3239f89ba5b0b0ea36a7b237c94c2af3f19f418990f2d6463e50f48e167704ee5b3fb090f4ccde071aed049fcb6265244786d1bd2f370a65a9c6461de4cd234b4df5723e164dc48cdf3d43636892668991327e99bed23389154b61707)
(br 124
(k 6 9 0x25a45483cb61627696cac9ea5b0791d444688f14c96c1d5e9125a4b51542438c1e461dc77a4c30922af89d048a892c56264b616a1)
(k 7 15 0xe70f112a320e958cf1128391f9fa5677c3c8fa8e8212b41e828aaa296c3cfd38883c7c839bccf146ef48a4c2bf132270f28c61a0891a26b52265b6470f3f4e27721a12377c3e823bd22af12b8a837a1e7ecae0e4cd0f67a840e277918778991386896a46710e287947412462459e48d07122cfa0a4e5709)))
(br 98
(br 144
(k 7 10 0xf58dcdc89c3c21c7726ecf8da1689d5c679ea508a187885a5c3ba94cf96cac1e43b9c41dcf238a942847726cf253cef4dd2b42b3e364f44f50a47b3ca589d049ea264245261277286562850943deb23)
(k 7 10 0x86ac4226fd83d0492923a892344e8250be421f2b3e6160a344a0e6795f4189895d449592b87ac48391347d462251341c28d0b2b87d0647092363e4a8c6e668991b8793327ccf2769ba72ef4fdf64e49cbbc5295584cfe4609bd65f691a275722691913abbbe5a11b67a46852244d90f236fd44cdc51a368993f99a1c20f233ee1e3ed137e9c68311))
(br 100
(k 6 9 0x6d41c36a3c2d46d3b88aa126d499c489a5621277918849dd2e23f0d7c8a0c75092460e952160e3514260e4250f244b191bd42373d90a2a23a7a89548ca5498383acf5f2a1)
(k 7 12 0xef436228912d7c8529233f888a590867a13211113699f1309188a428327e87843cef1326e8786daaa8293479c61a4251124721036c86468f7a921444485093b90943e56242af43deb2310f236af90a944fe2243e130710b44d234792344d5e44e1ef90a0a1f2b256504ef139090712144d0a7788b3d2abb))))
(br 81
(br 100
(k 7 12 0xff5b48abec2a67191bd4959ea475f69507ac3c8fa570991b143e50a0eaf94554210a50c4d8afd12a6296221e5fced2b8e8f54f8852128e9f29511d4a90942a844aca9d063a1414ace28528612c5135848bf27e52f59185051da4a54a0b143151e2157e15c6767a86270721a20c41e3a856282ba449ec752a11e4a6570745462c748c83895e56cf5089c9c48323a2ba55eb1b)
(br 98
(br 136
(k 7 11 0x525253bcf921e41df64e52191db47da5a7a8a533d23909234fd0e13f439b48958844e7f234f89fa769cc8df35704fa3e67c34ad94a4b99eef8d91b25a90d4c9f93e77897226a673898ef24292a8e9dcfdf61098fd2525465610614392538be5212c21c46b1cd1254d4749c17512528a31d3bbbe4741)
(k 7 12 0x10a46e3f41123a493f48d0742a3e7aac43f63a44d2ba9883d74fda0a8428454d43078982c61f2b3d47a838a14f5282a195c1e4709085286264349da5691c3e7208933d0a2254313276fb7e896d1c2c4ef4d141464778f9ea970ff7a9535063ea525aa0942cf233238dc8426aa09c5394964607183a4b2346438959424a3414289d889c2682fd49542f9))
(br 92
(k 7 12 0x89a4709048e5692a0f414a87103f53995c64e36121a95896cae4a83d054a9313e2b8a54991d27d0215c9f48892c8df21194acef9ca4b232668aa0e3bc6e831f095c96464960e1fa84c74929df418a9257ca842d43be3ea51239f9de878e847d4b132128fc8cae1d48da46b54f8a0c4c256a28aa1214b5d283158fc8df311)
(k 6 9 0x12d9287ca468f8ca1442919494ee7d0fa83bd483a223bcff22a91a0e8f8c83bc742827783c2484c452a4ac88cedea1df1b44c2ba5487c3444c244ac459eb5))))
(br 126
(br 92
(k 7 11 0xbab52944ac95a66f98ca4c7c89344c7cc9423c93a99f2a58caf42d6522bc9fd5cff23e49cacbd8c8f9294629455518a52c64b5b0a047ca2a0cef94a9295aa442ce527c846ca62a12b8aa0e59ca41b6762aa6da98cef94a90723211e6d9ebe58aa111342eae127aa89125cba26ad47db14a6276ef8d889cfc15cfb9f9675311989be4ce27efb12dad99e9f9197cc4d1f11)
(br 98
(br 137
(k 7 12 0x10742e124f5f2a119e2849fa0e858c8a1215f22e6f933c5e95e3e50750d4e1341071528717c8854494755c96a829e857a2437be6af53298850817ca84ce0711b45a1b6125051952af4af06312d127c99e854791f19e858dc843e50a5084b50a734487351d7e4fc42be63311)
(k 7 9 0x10b2431b2172b0f98581dd4b218da0c142737c8f91f3091cc8ec1e1644495c64398a64fccf33c85f633d074648c93d8fc4495a328fc8637530a119e41d051d8c89f4762224a88a9492be50785919444a684fc7d2e23f2d505195291967c863733))
(k 7 11 0x1214444f444e3b1167a548394a44488a259f1910b5054a3bdf20fb48c5499a26a9c1cf90b6cce827c8498f921a3ea6a58c8aad04389df53021a94efa9c6c48a22a991523654d1f55a08a5555f313448838ce9142542bd093424913a90725ccf2cd6a42459c747ca450a2bc853e8424919e99c46cb3a0a1619df355089cf5f2839668515548c5542c9)))
(br 131
(br 56
(br 90
(k 6 11 0x10d1537a88b27c6f2471f5cca42ecaa5c9238e90a4ccb327f139685cc8e3e48d135ec6428258d2626526463150d429eb090fb44e7e255093d48aae6924ce1b11)
(br 135
(k 7 13 0x44d11119446ba968b344d23929138aae48a889a37358ca1ac912384b141eb1b9c8952e6522e4499169caf63288823deac9246c584d4c454a53157244d232cc62a5c4fe26919493d6a67364c745e92d5c89aa1313031c7d114b8aaadb1f444e72362be4494f5919198d83d52ac91ea88a5ac5398889ea84b152e44c2bc8d76b1)
(br 72
(k 6 9 0x143151418aa5a7510d496828ca2a464f996af454e128a8fb33d3f26a5e821cd50b5325af98c8bd8692b27c23c9f9cd4deac9)
(br 153
(k 7 10 0x46448d2d849f2c50f95292d62ae4598822a88f21c8610a9f39b242852d5c8bf47ccf25c5f9cd932b04b9d4a4a1a9503ea13358ca159223e67a4c975c90d4251162d0488a32505199c88f968bb8ae8f2fcda09f42e6b19233391f294cb51623cbf0f588a528cd743e947ac8c55ccb486bd)
(k 7 9 0x2aa2e525a0a5b1128296be43a88723c935289ad4d2344d7b1912a498932468f21862a7ce6c91662ce5622296c8d7a1f3230f93bb3c508cebf067898f99191126b2310a9ac66a68f0a14b58a3d4a164a7eae6d)))))
(br 76
(k 5 9 0x23c9292d25a6320d2a7aafc4a9eab521a4a841a45eac91f28893392885c452a44626c5)
(br 66
(k 7 12 0x15199a1f0d3d487c2487c6443cfa2932d12287d052abb0fa0b1999f64a2227ca2499a1e4889118cfb1989af47a92344e128cad48892a42487be64642d1942485be6662af592af532a7112828cabaf910f0989b1427aa9c4d22163494a8f916158a548ca5a84c4d8a24495c25497a88ed24109999bc86475093e4e69508ca1341999228323a9692d4f6128ac4d42c9)
(k 7 12 0x254af3d43e8774aaec21695889eab5222454b516221f3348e22f5a4857ccc18d5f2392896c94a10b118e8e55d3385850d76a71989af44a888a5442e332599855df32521288a56462f4f94251189b144748cc6ea65366624b510b5a9c9d0f4b4314b5a9c662627d2b3e64654d0d1274ce1b1125af985ae48a96a1b43e8db497a923143136289109136a852ac9))))
(br 141
(br 76
(k 7 10 0x3d47aa941de3a8893b4461a8cb3c15f2186833cfaaf216321f48793e245df23122b37ab24544b18c848e1e48d6aef8880e2557aa3c47c9a1f5233b9237aa5c8f843ea69195dea0ce279fe8348ceea506b26d0a1cd233bb3e42c5)
(br 66
(br 100
(k 5 10 0xcf018d22cf90a844e52167b1420d2220c285228f1429f3fcef919671911548a1e1df232ce32f5)
(k 7 10 0x294a0a1a3e9131135ac3512bd12a4753b86b3c4790b3fcc650626a693d1fef53ee4644c1ce269f21a7da271d67b14869de2548ec359e3bd0d5e85064227cef44e5b5b13d77c8c4fa26504b58687377b3d8b1110b54d062d62a9191324a3186389a941f6271524a3fc9f388912d5df235e8832431311e3d53e7fc8d8b19))
(br 144
(k 7 11 0x4a889436227aad44ab242d4f54492512d50485c66667111215f4d8cc4d4a16d38c6438bd646bd15b389de4b541534a12be263fc7f887c3519a998c5e95f134b889aa72d11238d0441c654a445136793d26ef546646c5)
(k 7 13 0x4ac45626ef0cf4554233d8a454a0a2abd8683be47397ab2458572629622e436a6ac5578c55092312e3e8dac9106c57a8b91535050b52ccc2b95da084896aa51b452d752da68918ac4c928fb2e6a677c8d7b190b98c8b5899ea314a514a911b4546b64ded2b518a4756acf868c519f1304890d7229458bd57a58410d733d26e93c64f55a93d62c8ddf11))))
(br 136
(br 71
(br 145
(k 7 12 0x494f524a8c9eabb27a44867d44898c9eab51421f2a52d6321f64a1ad4721c6354cef0de18e8eb111236a7deabd25a0ee5fc94b0bbe2a42c7cafd2a1275743c8c97b330da2f666435283783f21bbd6ab92263e44f9f258a3b3f8c8486922167a476c21f4b917361b194cb094d0da5ad2496cf512437781b4b5a4a7b212429cbbdeac5)
(k 7 12 0x498972945ca333fa989fae42253e3d47aa5d62bd14a5ab3e66fb1724858a1214b58a972957a18b197c890b145c97e7ac5443d724652143d8af94187c94a8aae43693bb1aa6bd4982961ac51ea52a4abd24a4de1b4d24a495724658af999c2c5c98a5f9f2172a5116b5315122f4c54b8bf5843b912ef1f622561a08c517662a14b58cd1c434a55e9722256a62885314b58cd4e7e504913145453ba0ad59f13))
(br 76
(k 6 9 0x2548559afc4aad4998739190b44cf9226cf121b693f54c9f232990b21733233133388c94b0b216679197cccc465f3131624f9197cc8eaec5)
(k 7 10 0x1f4952cc8915744892a32126267359afc4745263a951138ec359eb52661f2a517e48c950d38844d23a091348e5b2504352c64fa2bc869c48585391bbc4850d4b4a61bd6b1344af490a5a9f99e24296d349ba1e8cbe6161eb4d4fc4fb3c8cbe666232f933c9095796a262627c7c9cca6a92a3aa627e7e3bc4f2a69f9ced6531134f843c749f9f8f54dd13909197cd5e46c5)))
(br 71
(k 7 12 0x10d0a8a36470f19e91c4c506264fcef91c54679f6257638582e4bd52c2ccf9985ea5c4b57aa510f2457b1533e2617b330c52a90a1730b5dd1d36d5c24ca12bd723fd8a2166d5ed445c84f9b458abd7b1591c641155c97a910a0ae62b57919418985ec2c2e6172d99be47d8c5294938585e8a54b58b0b9986795e508a19586d33ca55f9473fe32c510f4b5193692e52af62721)
(k 5 7 0x1eb19246598b3909f2bf1233ba5a1deae7c8296173344e42c5))))))))
(br 93
(br 103
(br 90
(k 7 12 0x8b20e868ad122d5899dc47a840ae698d88fa49423ed23284918d523e264ad473b11d35647495692f3549d91d569aa772f61b210c6518a3839aa2e45cc1cd58986aae435692ad91c2423cad3b893ada54e26715e80a72f15d028f50c6415b371733d465de8688b18df603bae4ad9da1c4767e476768f8983bd8447a849fa92ad13f47c6421c8f9fae64711)
(br 80
(k 6 9 0x49c5449ae4486368524a4a892a4da212689a47151264862624647255ea3c1e4b30df234d848c4c4548590c8d1e494339231549ab4a3)
(br 95
(k 5 7 0x8f2221fb414287f91e694c9070a0c350aa33f51ad1)
(k 7 11 0x1110e21fb4154d1f192b47e89356849bbe22b9075216822b48da14d2d1222226932471122287a272d68b548892f445a244488b45aa0d2d190885264ad15ab90875690a4c946d11114867a21ca35688b256935c89928c8b2268768b561e7912a5683561e7ea041ddaa915c8d549444dab2d1137e90f48d136a9dc91a26868fd122ad8ca4c8d941898ff11b3bc3e4a2730f86a15a28d))))
(br 73
(br 80
(k 6 9 0x274479073f53b1521e41cb33e5fa1e47751a54878fb48c772465f519d45187ac8c91ced1e12934c547556b4448dea246f59292f25f1524af956892be5fa1ea5f0be9d23e0ebd)
(br 125
(k 6 9 0x3542e5fa568bd479ab1511f07232245a217b0d041c3622d528288ae54a27e86c4495ae47e922d183cbc345aa5c8d52f85ecbc908f536cfd1e2b55e494f5222d12e44546d68b542452128ab4df23)
(k 7 11 0x12115391c451ef51ea5290d49488bd57a41d0d3d5aa711ea8391e424ee29507aea54454953560e3544adaa8892b839c54ab91113fe4a869117a890c950d11148646f56a84aa3c48d294b5f2d55c82453221a9183c2c428ff4c91f238ca0c569fe8988323cad8588f1ea4452ad52b48a91e6aae61e3d4889ead50916aae41aa94c3ca3a8a2248ab46a8de4786d7fb46468d)))
(br 127
(br 80
(k 3 3 0x8b116ad22654e468f)
(br 94
(k 5 6 0x3e94e9911345ab449626494f591a3c2468f8c9eab5)
(br 122
(k 6 11 0x46c8e1e2332358c94294b113d4196608323ea69991ad64227259a648d6885aa16992349aac6331b041a9642234144a541c8646d5)
(k 7 10 0x354c52e51317e7cc9426d46588c54cc6414a2e5f2a387851b56469285f95b2117ef9236d189cec9e93648ca53c8c52b49dc356a2c57e4ac6295a315ab238481aa41b167a4ae1b0f7c83562a792fc59a468d6887cb1455e4659b440aea338a9411a8f2cc8392a361f48f48c8351ac63285))))
(br 133
(br 106
(k 6 10 0x48be51110647b447a87ca644ca3c87958f93451a11168bd5070f1498a88ab4622fb222247214455a44572b5)
(br 76
(k 6 10 0x12d6895390c8c688a59088cbe4345258dc8e1e792426894a838f5166d1878a706f429ea918ca0c4a9ea11f072cda28d08143468a3c9e23e56bf12110677c66360a541967114861a4647ac8d1eb5)
(k 7 11 0x21e5f8bf578911230d418688faaf3787d254b343a141e48d20c83ad50e8f09b2767aa22318de8310d5aa1ce20c68321c7a9074851186ad50aa50c51f2ad1f291a3e1e08b245fa6321e8f5087aa331b43491a3d6abd)))
(br 67
(br 145
(k 7 10 0x4297a486232f14628c7aa3d623144658b111199f89d46e1ef54ca0c4c9113451e444ad4a51b908b923d464a51b879e44aa327a97241c51c4494c3da28d0f5848bd1627715a2c5eb3f8885ecbd3f8c82327acfd1f119b8f52227aab65210f7aa33218d972b5)
(k 7 12 0x18d0a5e91b0f1094650a5ead44461a20c41c542e56ab38cc6c464d125268cb420f06091a1b54c7112f60e465114848310d8ca42436225ca8d4afb068a35aa0d12c61a5c86897cb96acac8d5182b6530746c2b642485a2d510768a362621a5ca948f0b13ba8c9907ca4268c4cee7ab55061fa4350744daa7721e7a81861ea3868d52b62721083a5b3f89c456b3b))
(k 7 11 0x68cdc929ea2be3268c6c43d3648ab422a9296b114245698a929eb0f5ea3ca190f9292915a314f553907538887d96aad107192222d613371a29d9784861ef517a4d52157c64578a991af587b46362f4f547a6468a1288868a14899dc688b54dc44f5af95e256c52e488ab489b441b53288a1290bd61ed5))))))
(br 89
(br 103
(k 7 11 0x1269690d25b1b42b444d9072b6560fe4d88546b4636a1136898a31170795afc83a22444b99191628c21281a4942ad149204b984c1e560206cb1350a1b210a30d248ab543191370b99ea3b237793786c4636b52264590d21b07142a31261028524cd6ad9589095a68a14265a22355aaf075255464555a42a8636c9)
(br 100
(br 133
(k 6 9 0x7a8af3d63686c1c429553a849a148d9fe7568bf4499491426892a4595c4861a933aab45a87fb450a18cad1358db450d5784ac35262ae87ce41347d9ca4429d0d9cb45ea99)
(k 7 11 0xfd344a10d17ac348f915508ad28deb290efb59eb1b15a20e8d948ef3d637230ad4a6460992b61a264ad40cbe56931ea34513569fa0ea5090afd4591f3d4484b59790fa1ab45a84b25e8742bf45a88742a1a5255a5084292d2a23291a1f397aa8e5610b21284ad08720d0b1910ad125268bd636ff))
(br 104
(k 7 12 0x8d284236525cc8c3f52e508a1172972be46931350919a6932508d97bd61e55d2f8c8932849ca355a2328d11b2b7e88d1ea11af59191f8ca6636ff093388869fe632c4934289d3d497a1e7fc653243cff2b42765e52551465fe494f52761e994687fab5422941dd3a0d3250daf57fa657f0b)
(k 6 10 0x11109988c3488ac40967720c9b58bfc1c65a8891a28c2568dc7d467eca485c456a0a53fc2c95897284a585bf526b9))))
(br 125
(br 103
(br 73
(br 92
(k 7 9 0x4cd190fe99c44998fe494a1a5622e771538c1c4946f2365227f251434fe47158c9151de6f88ab483a2a4fd1529632294958891568bf43c9413892243d07509330f237a24ad41e2213394c344b4de3cc443cc55a2d5)
(k 7 9 0x264574e307122ad25e2663c9c682fd24a13347a5f197e92f1bca156c84478a1978a14fc44284712560e7e91525e44e6b190712a92a2362b290854f90d97965454d32110a5088fa88854f50d90c755ac9))
(br 77
(k 6 9 0x43d11091c6e42236d10c691c84e6c508f2764a14248c8dde20f5d247153f4e2122999fa8f0e2779ce2218c2851e4d063478e7251255f9427190af448d4943622d5)
(br 169
(k 6 8 0x41cfd35486b24356523f6364ecaf86b44629a217b0d344c58d9fb2117a2f471838d1314714c85ccb4af17238af5fb19)
(br 153
(k 7 12 0x11968a42fd354908e3111fa479aa2e48f35623831a2928478e2bd2bc858d92115e4a5415ec648db45fa6a89713ebd1a2b92d6224b2362d4496228caf51e46c2f4e3190c5494e3115c9aa28446ce25c9194851ebd0715e83d2858a18a715c9ab11b6885284628bf0e2b586c463a6320e324d111f218686296b0d2e438b56233b)
(k 7 11 0x345fb1546457c6c2e4f25f96b113544c91e1cc8f2e6226a8cc2f4b5948bd479190c52d47538c45722be366ad648d9021fa889c572324b52f51e445aa4a51b16a5ea3c8c9078aa360ea6296a7188ae4d5ac98d3b)))))
(br 73
(br 92
(k 7 11 0x1152965610e7f1912a52a2b1113e494911fce3070bd838bd2362a4a91152bf44e63288a0e145198a907223154693f277154bab44fe1e8693b8a8911fcfd838ad0de8913f3fa67078891507599c4441cfe25e672968b541df232189191134676d513b38a952e1de9dc548aa22d525542a3)
(k 7 11 0x4ec86cbc1473925e57a3b21569ab2308590b21ce55a345fa345ab1521a4f8f511ed12b55f0711541d920f52951f252468aab4224a1a489f38a4b070912965efd8c8a510f3c8a9c8d3f8cbd4454a547c9444942fd07acbe468a886cbd2ead90885495152942c55340a1a1e49993f54cdaa147bd622bd))
(br 79
(br 81
(k 6 9 0x34462b2468a145c91b10b07455a32d17e5a8bf3150a43496b456311088a5c4b96b0d3558a10d4a5eb07649732f17e3d59244521344c98d8f52d47ab2652344689eac96a9294457323)
(br 65
(k 6 9 0x1aa3687ec64d18a85a9ab49838948fe5ac1c6d7ab244285b6227aa5d323d486b44af8f53f4ea43c45aac520e41d424fc246a99d4ff07889112851e1d4890ff0734483a85aab9)
(br 77
(k 5 8 0x285128f5ed0ca518a5ec1c629292d45a942bd478c517e50af4e62d5ab23)
(k 7 12 0xb92f65f3317b13226a1a3631446ce2bd838bd2d51e50d1b17aa1c1c5296a8f5c81c4f52161a6ab1425ca541e321cc529128f50e22bd10738883c45aab99798c4494a1fa56ab3438a8d117b0d0ea3197ab983c2c4456a2658a6a88893744e42ad5e8409116ab1488ae48d9fa21622bd4485ea3c31622d55283d61a8c89988b1488ad42be521aa6388ae414238bf63288af60f53))))
(br 67
(k 7 12 0x50d0b11e4c8896aa0c44491c8443622d56292f20ea10e2b5050a3e0f3309d978508e2b5478b577c8d7a9b12329248458c65ea8884467e83ac6770d25a89a1a4344b94aef12d496773f88b558a3d4a490d4a5eb072524e61a15a509eb290c59cc360e3d458c3468b562b3b1ea94a37236493f246ef1423bc634fe224ac8aa1b3f3442528aa5a2d292aabf67f119db5572a3)
(k 6 11 0x354b92bc4c98a15a92836922ef8dc652111f115e9aa9b1aa5c992578992fd160a54c9aac54d8bd2e48f264d503f57a8f8a8d12f60ebf06f409a241e1a2d483a4a9094943622bd478d16aa6cc70b)))))
(br 81
(br 141
(br 103
(k 6 10 0x12106322d2b90a1477a5c2570f48c87a467590889a1e32a104ee1a95c3d0a43d13508a18c8256830d12e4f51991bbe22b518a4a8d1436762b495a42c524687b450a2b4d14ac4d6271922d42c9)
(k 7 13 0xf531cb5234c90f52820e9aa52464ba66321063fd2f2d0a19594d7f83ba96770f28677c8c2952f87a46868972872377c442574d7f8ff91c650e22244488d365a2831f444f58ca5c4b5194452e4851191ad53ec514a47c48ddf1125a87b550e2a6466224a52b07152b465a9723e43622b54fae48a92122b0d9da464643163e7acadfe314851071f0e217cd19191541bd53ec9))
(br 157
(k 7 10 0x2427cc3daac51f21f30f6aae494a1a20c6891556c3daac90a54b8f9508d11aa2526ac8d1ead64a4c50842c3ca17c9725f8c52b4315aa630f96295a4b64bfc6a92e355425f8d521b115a894c1c68bf592cf)
(k 7 12 0x2225cad46ab2496844c456a4b592cf0214c6a9a5a25afd3e3e5091936109328593290b54b53e25ca149ae450856c3d921a2c94fb56464b44b52e50ae496afc64b5414d4bc657225d925fbf5fe17f2516ad567cac2d4c922241ea6bf4f856b247cafdfe8b)))
(br 77
(br 95
(k 6 10 0x810a52c4c61a3234c9333e499c857a8f2667c84c94a4f89f5eccd1e0a547cce1b110a63e51e4454a4c8c5243255ebf4b49fa9993a17a88cce1b07)
(k 7 13 0x1064b4244c6af3d5114b9115a831a3d4a22223cad919253f5f283a8447a0eb54f909484a53e43447fc854a7ca0c83ad53248488a43230fd7ca42a16ab1448c2221b64b197a848e428ca058a3f51263478875687ca461cd1b3fe2aad2467c92590915242c548a123bc8ac9509445ea8f21e83a6e26ef992bf5423f5190f599c44909ea1de8f8cc6c8cbfc88c356abd))
(k 7 14 0x919158cc1c4551a43d2a52a3c2230faa8871d4489a3158c93b1d51aad2221de95a0f2d4b9423e61ed51ea22a52c4572222f5224b92aa484918cab52e22b0922ab92124dd5388bd542bd0f59183d57a3faaf192565ec2450ea7211219d97af90a8d0d393466e86c555a2428aab4d17e88eab4f517a8f1a29d1064ac360e2432321a68c54f9091a9dea41cf945491a2b21569071231568abdaac9)))))))))
(br 90
(br 100
(br 89
(br 66
(br 85
(k 6 10 0x11b067c4c89c1d1b989c44f8f548c2c8dbbc1e64b4b93e438651c5231906124489122718c9094855afd)
(k 7 12 0x79c84fd2b456cc40f6614c93f190a327c4fcdcca0f33fc25494c43fc1d2a2167f23b192324bd2333ec3090cb9f8cf2362731568ef42c20f0b98923848cb8cd4dea8103be26859fb219e9ea0cb510cb210c290d6427cca913d63248cc315f0b33c67c4e631b137908849fcad2267a7a92b2a31b11a3fb2d0b9892b216959c4831fa7995b372429697b1307721d3251b2e32ff))
(br 75
(k 7 12 0x48c4395a17a5cc65332b0f57fa1a5c95b0b26a8ca3e7a8af2f477bd5321ea872ad5b1b2361c43888d9c5732d4f986132b98588f9c55707186558ab3b8ab4488faad5a1c49123e57a0572fd23221a56cd4fd1418aa4296c663e2257a2e55ef3236409193bd7210e469c486a32812524be32b97982343b38c342f8fe811123fae58646444bf40d75330e32204619d5fb1f3bd56cb)
(br 138
(k 7 12 0x46e63073d44a879a8c4a946631e62e4f5519fd02232f30fe1945d8cb2d234d11f8d84f8b967cad1b42c42d22ab838434b9a0c7c4a922bd798a321a3fccf98a544a922ab659c417a71256909952252572fd1ea4a42ad967115e4a5ea81a888f996712568d9fc83a5e4a4ffa1a368d1170b98885895659fe42ad)
(br 165
(br 48
(k 6 8 0x4a55a9f21a434cb948713cc86b2e322e440c65fa9121e869fa584fd09f42d7255cb45c8b99695e0f6cf25697bccab65d463299)
(br 39
(k 7 9 0x10b4ca0e19e7f3bd97312328690732e6250465cc4923f43f5075ccb44c5324ab2e1225a5e9972909565aac3f50796996b9a89c486a0e2e50d17b19799130cf55c64388c34be3277c359617b192e5fa91)
(k 7 12 0x77a043cc9927d031911b2e63215e3b8ce4f8cb53c64f540d4410d799faa71fa9f40d044f9961fc8d5688d42c8c9df1f1163dabc558f6cb4ccc4197095c9ea4d662195371fb1b196b98c8f30e2cb0cb98a661a91)))
(br 48
(k 7 11 0x7e8a1a055a9f1431fefd2e656435192e4f58d8cf286ff659e6a31728687a94365d845792d50d97518c877ab465c650d90a6427ca3869fa11ba19c4869ea56a3443e568dbf6523f442d330d07b4c87b44ab6422acf30d20817ea7cb63f4ef2b0af839e70b13e2b4d27a833e6e7b57c6c4b5210aa42d73514c87b21cab48b2e336f)
(k 6 10 0x8ca16cb0869fe85a55967e95a21b0b216fd23285bcc7fa16cb4cc847e90b659e6216cb989414648399731248bd20e79cb48cb2ea271))))))
(br 101
(br 119
(k 6 9 0x13b086a0e769711e15529cbd2f0b11e465121aa8941aac43519418204a70928238c348c93b86a0d2e20d56cf12a4c498a2d3a24255e629522556c3)
(br 94
(k 6 9 0x3cc3ce4e9924e9f91922685d0493c8512484718aa9c488e2246327a9133cd074552a0c7273f50b05b54c4f48c6512ab10d67a16232ab232cf42e2621290a54908918ca25e697)
(br 134
(br 69
(k 6 8 0x1eccf19ec50f330cf63fc1ed5ac398d2c1ed8628d9f27119908c34888cc855a6a84399ea33cce3150d24c8a24648d2e467986c540889a1c8cbcc8c98ac31e6cf18679c24e297)
(br 59
(k 6 10 0x24f130ad264d5859332659eaf10652c47c9e2633e66ab12213d154ab0c30e4e16238cd62aa321628d564cd136786a9fc314a26acbd8697)
(k 7 13 0x234619fc568e26a93247879a3d8a85919132c5a593c4858a1329fc1cb7b3e326108f5598620d1330cf623ca367c9c4794e232611fd721ea831068f12195c4d8a50453907a0a578128295c24e29712911e67cc64e4c451d062a11a38ca4619531ed9f315052e50413ccf310e256c5493a2a3292756c867695)))
(br 144
(k 7 12 0x4fc79c544e932cf19e24ecf30cfe30cff318ff12e679fefd9e84ea2af31464cbfc9392ecf13ac38ca244bd0e7f8977989d61ab4978816189728d9ec50cf15667cc50a8a8ff21461a129725679a87153f89daac3fa5ea1b0c89b3c9ebce4e25c23d5749237318590b3fc30cab3fe7e22c77988ab4491367a143d986679572721630d1b89a5d8a95)
(k 6 11 0x518c650dfe85cc442d133da0e6792e50c67c9d0b98cb419f13156a398c5428e3a83a163fc25e52cf89842d1e67c4c55a8e2b5125e42cff4be628390b3ce2a42d2f3cd2f09)))))
(br 97
(br 119
(k 4 4 0x48490a24fd1724495ad5)
(br 134
(k 7 11 0x99a170712e90b548a86ac5662908c52b433a2b0724e2347f8aa42d53bcec315e631446e329389762d354646c4bbcc5193e5052e84c1ce258493c855a25c4b946770d655a369f6ac7c25ce20c271254c55188aa042788d8acc55af5)
(k 6 9 0x237315187183a5451855a160ec510252c455318fc6cbead12e44d462ad0a12efd13ea3628772142fa7d5a23a18d233d0fe2258b3103fcc49ea62978da8c42e7af31153fab52b21)))
(br 81
(br 134
(k 6 7 0x11b1508955c9ca3a766a858a7c939ee5efb22a25d8a9392745497c7cf58cc6c26a8ca5c22e33158f8d50c62328145c555ef3)
(br 144
(k 6 10 0x2368308aabd024c90a8b054e32f3938f333c8f3fc2be26ab42a2416de6558f38a91317d0a1547f4fab46791b558898be61113558858da653ec510a98842c6cf33f844e92f39381ff3142c6d8a95)
(k 7 10 0x12d3545063e9884c4e3158cc6c4b4e22ad1b4a91b6295f2ad2356c4c5698a4650749d15a4bec33ce252417d62849c5ea204425ea8f9c4546474956855d2442c4c5599e12489d466225e127162830cb440a471f5c89aac3091ea3d613510ab96842a4eab3ce1341055c1c5465b1b4b8ff1568dcb47fd45094289f12ecf236ab8acc52b2b)))
(br 85
(br 121
(k 6 8 0x11eaf0b98f8ad2250a13d89a244ba2a6ac355e8b11650449e828b8f90942a5442d2a868489c4ac87148a2632bd)
(br 106
(k 5 8 0x3891f3f5729f22a38858a3e57c4e4e262af85c34435129891b41886a62898993148646ef)
(br 126
(k 7 11 0xcf13d89a2467842c4d12c509722626ad23e314b917271a48a49c65a44e6a2b423689b3c974c91d40b16429f23254c9733e3608590c754113b9088931682972762465acf89bbc2a6913895912da9a4512bd)
(br 131
(k 6 9 0x12310ac542c2c541628f51dce28583b99d070d11316ce20e29718484a158a4cc62a6b230e262c4e5a9f232282f5244e2bd)
(k 7 12 0x1312bd1f2332d0c5465158f8ad3144b662954284292e8ac6443ea7517acac42caf989158cc344f8af11262a64ad4b89512b0b2271912a41857a2c9f89b150b2112a4861a7a891122858caf4988974c9194290649c8509998a8290a5a4750a89232968c52e471242892b6769710acf89898cb646ef)))))
(k 7 11 0xf677abc465fa6a9433560e3f4c511b62a155e41dea9f1aa7a97a1ed5e6785c95aaf053c64e2bd08545636f54fa2c1ed4e42c85b542b6263150620d4b1d9aa7b57825cd2a74a844abc9e90b8682255e4ba0632a75e8b94650d21a9084ac852e1aa38c362a2428925c8ca1b155ea9c5391223647c6453a3289ab6420ecd525e99a172122a9186abd16f3))))))
(br 92
(br 119
(br 136
(br 93
(k 5 7 0x25cde9911b5191d4246f89aac4596625c8f89b3c45946c3)
(k 7 13 0x2cccb09dcc51f4b626ab11a254a143852ced16c3051a8e1bd9f1311e6ac8d5628c37aac898ad9da2d872710b23e37c6c2833b54e361bd1f1308fa8a5a1b5ab235599648c7da7c46ea63551f91aad4642c266369f10b65aad669719e2cc4dd66cf8d845b3c4c556a37d8cb2ce1616147d3ea30d5b0a3e11a448f2d5a4aae4647c6f14945cdc55c8c21cab6594956c2c584fe10c91a6f6143bed8715))
(br 132
(k 6 7 0x30c5d8ad61cbc59913558cf5d85992d67d2cbb61bf425e1642d5612f336791f2171514655c9d86cb)
(br 140
(k 7 11 0x28616b330ca30a3132b3978b3918b38599e2bd2d55c6c14930902a32cd3e08189aecb36791b2bd2d12b38d248f95e815586125a712444582cccf4b3ed0ea10ce8161bf446d4b86a2a4565a10eb385828e8f21c9795a8c4bacd562ac102534bccc99acd9e21c7eb3cfb42d86cb)
(k 7 11 0x2cc8fa8c679762bc89aa72d55891a26ab21ab31421be5abb4c89f2ad2351c6c2571f8284ccf61a236ab15667987618ab2c1c46188755986ba25e16226ab28cc327acb868cf25ecb2ae8daac408fb4388955a8c22d4b2ae2621c7f475f6284ab85b0e2ad5146599962367da8cb34f9152361de26bb2cc8eb2d9e257534551b12d8e88d4743bb5677135588e8a64ee7a3bc4c65c5586fd))))
(br 134
(br 136
(k 7 13 0x1413ed294cc4bdf611eab1862cccf5599cbf99c647992f2825fccd1b8c8cb14ef32827db1411e659bcf3a094f0ba28cb3cc61b150b4884ecfe859a48108f5587f61877679c4266cb67a161c5877721689913659866f08da08ad2fe6e4de32f3a8a5c2acc36283799f1b8c88397f512626f85aec245562458646d132ec4592a48b0cdf27)
(br 101
(br 140
(k 7 11 0xde84d4ca315612e7167ccc46922c30c220c9721c8d29684cc446d44e207538aac9948acc12e4cb3c4e92ec338856b0d228b24e9584bc245192f513890b3cc59aa64bd2b79b3ede2accf3cc9392ec321228cab25ea2712b4ce81)
(k 7 12 0x3568248a5c30d23271022972b41d322acc333d5a244776a845b3cc310c6f12ef3061d34ee59d2ce3511864752f5058a33c40b0e4f09226828ab44e96157134bc67c6ee69590514167abe678384b91f0b24e85aac62a4e49c95a5ce2cf0c5a587f4b9092464ec3a68772cc25f4b3b92742e0e1567fd2ea24be12514c8c30cf899868d187271023bc2d5a33cc312e1874ba8a3422c7f61c9c7dc2dab31))
(k 7 11 0x93c4c6ac2c61a4e30cf30eed5a882fdaa8b28c8395a22daac3107389466aa0a3546aaac4bdaac3a59de633b1aa93849daac384828d3e5055661c6c27cb33091b4b9418abce331f11b3ecab518a3568a32ccbf4c9290994889940c65e611aab282f342daaaf)))
(br 89
(br 164
(br 126
(k 7 10 0x7f1564c91a771321dd1a44c442ed32a1132186a1948448eeab30d2f42e626110f859e62659e28497618949e65b20f0b1293b9432b4f88d1963ba5c67a2d567122294867b2e324c465984bbab94e0ce87aac4b8c29f9590b28c6199e2a81)
(br 136
(k 5 7 0x22679d4479997431e68c87f29ea285a5c91a864c617152468589912a4cd0d9ebb)
(k 7 13 0xa1cacbb848bb8c93146616990cf459763f8bb8c8bb04a4b74395a7c43d4b959235db3c4bb0c26aace227c9692d8ca66170711519f13a8861c2515a193350d4b061205321fca5a1d42cf0a599c8b22a8350871175614a5134bb0c4baae322ecaf1fe16cb0718a907a8891a574342e122642a29925d96710976589957a044b84bc2ccb4391542c338ba4c8e34b418cf45a8632f3)))
(br 149
(k 7 10 0x13e4cc644f99e84c1c2653e132777f93185bf48485765e993ce3227cab1224c903191e64394b4f87119d572912d4f957317ec7c0b7434f93150d9e5190942c1175d4390319799311165dc643ce3284c2d32216870977f9e685a643f85b40a7dfaa10ee52d0e4c50942c13d4b4390b3cd2f194c9151534a509a5d443b8fe21c8a9fe6e16c2b90e234ee33a5c659e13c469dc8fa5d56cb)
(k 7 9 0x1331911955c1c12e772863211f2863b3189bf410238b0d1644c8c9137ea5d15558cf5dc4494a3e1154592e8d11525e3efd88bcc47626619314451a12f98c5461c2511a18ff0898e91aab11d98b3c8ea2294a62c37e827d0c43a26ff25e4de26116664be96cf0752291aab09d11a9710ea1ae89740b0e32cb)))
(k 7 10 0x262cb28c2473132d0ebb1e65d831cc596cf14642c8d425fa3cc84b1498bf63e11f425fa631097ea8cee2a309216898c55188598527454c73165aac988c62334342d532322a6fd46e62635085262b19232314679c6963552e0e34b0acd8693198aa85e60e3073f4d50c69191979c7c3559e46d2e7755961424123b09866225e132d2128c9094650225c811238c9868225c96aad2398c7d469f))))
(br 88
(br 140
(br 94
(k 7 11 0x12f0f683a2a99c2c8893a5b488cdd1e7f9438dc8c8a8914b90a4b53344d2388896c4e0eab1324d883c4c4cc8d1ebb07b25e2226ca12147183b0c4483291238a3d56142894d84f94347c9d2b4dc26c2155ea73286938d444f8bf9597c48e4e8a89baa6694ba84f6f30f34794e23c47cbc55cfc38c56a23fcc32130745542cb)
(br 119
(k 5 8 0x11b2648f2ac2a30d204ab88b0c279155184388f31a944550611f5331a86161b55610ea117d86cb)
(k 7 11 0x2ec88a8c546225fb0c20d861ec835fbcc4ade64dd2b08fb088fa6cc50714e4191ea518619d573fa8b2c4d9564bd1b51888d4c2930f97a8d7623f1b41c4cea311618c310b46e6293a5641cc342e6751659dc46d0a4c88f20e994d84c90b1b41d5644c8d97c8d95699518a148c83c35e611147a6c86a960a147cacf6434388f28f4dbcd7e9f)))
(br 132
(br 134
(k 5 9 0x11320ec30938efa5d4ea2979fe09ba6d2d86cb0e24693625e544cb95a158af3)
(k 7 10 0x55b0c88aec7a8c32ae4e5db2cf320e4bd533fc54ea2ab65855b1423e92cb79cac798a307144e0eab3cd8a9f18626e7b26de642cf330d9630c619965dd4c18cc36589779cdc22b5165a0e79aad2a14991a0eab0a4a3d0791aecc31274561661b2deabd0ab22a978bb30c47aae630b8891528c4de2b0b1ea3d53a2147ac549b9bb0c8a95395aad96ef))
(br 136
(br 134
(k 7 10 0xc312acb3544f885a4e7b4a936bf1365189121d96619e75909f3d87b24e21d76a538a621ea4da0e71a49e425cbb7d8f309b216f55dcdcce3ccbb5fa641edf626e1617b13355560bf85c85e625c1dd0b0b3bc1ee6e82c9d8689)
(k 7 11 0x224fb2fe3a95025ccafb12eab4f8ab44b142767b225965d956618fb2ad3ef51866583dc9c65cfeb249c61d1495a4831a3c9911549d1e44aac14347a6646bb11213689a1a66cb30deabd26e4ec65a1e366a8bb186651aa9b0ab5d98617c20e6ea565bd4f232c4ba3c7aa631b12eab4c8a322a45616cb2266aaac28d0255b0d12ef))
(br 76
(k 7 12 0x3d44c5fe869f66a9238da6c1df1b3b91b4fa8c4289f1de774baac4aa1af318a2acff7a8c54369a1e67dc367e12f93bec85bbc479133ec85a272d55a5662cb21a7a88f24687226919ec834a8972addebb)
(k 7 11 0x65bd46a9e62bca710ea326e9b65c3426d96534d509b6a96443cee5e89b29596718691b262cb6285d90b1b22a454e242b2dea7921a21a5092a6909d23e166189b23c9555965962f48ea042fe3a2fcd2951365fc35e642c2cc35ab491863bc5ea3c518c5558631567761a163622655a540cebd2fe170d798ab2630b3fc5191e9b956292aba6c9c4a8ab77c544fd13525565e8ab77a159689)))))
(br 132
(br 80
(br 94
(br 101
(k 7 10 0x49d86fd061bf52e42d760fd4bbccc393a0444d9e25e1619f374549779a3c42ccf3ccc39390b5d9133cc9b42d2f3d05065699899a3e5ecfb08b33cd0b12ec316161a8297b3e6e2cc61a2c61c9c67aec6785d7998697a98bb455ff19)
(k 7 11 0x1231de4bacc9193677aec6188f85847c2d77112325d9864dc1c4bcff42d66524ff1670b5d9072a71913a7b61bf43f885a5d86465150a9d254f2707f49d0b9e82694f2b8ca5cf612e8f24f3724f3d1fe4f8fe67a4e8a8a74bc65164dd36f3))
(br 97
(k 7 12 0x1433f422d9ef32530704ba16fd3cccb7f8659e61ed5a0d2977ea2d3a15a7ea2679a2c79c2c9392e25ccf8cb2c889fa1ee86bb40c84389368585b21d054a68642e2226e0e17e839c49b42ca99fe52e6f197989d2047f92e20696757e93719f4b19e8b19e832529ba1c1c4fd3a9029765acc42c4488b59d0d5a19e81888b37e88b21c45827a0cea43a742250e67a0596ef)
(br 103
(k 7 11 0x20e14b9a9ed11899192262053538c1e56b306341c2928148ce283c656677aec07f40a534b05b479032b3d92126e1c52f2b458a5cac7fa2a1c697350568e29d4de971959bcc4ba6618a9795840d2c2050a4dc4a50f4b38842cdcc73507f20c484d27b4e92b7f833d4c33aed03195984092ea32d628cb3a9ccddecb)
(k 6 9 0x10b0f645bcc4dcff85acc77966296b33d84bacde63bcb3858952cdfecb25625663314888e2b3918ef25e40ace1648c4ba4651cac95a5e65acdfebb1fe4796626c429379388520f2795b15e69f))))
(br 72
(br 93
(k 6 9 0x25eef0654cacc77b14950c5908ab16698c2ddf1122283bd43f5074a9077aaf4319662f4f62cdfe2f421d32b385826632b344d9ecb)
(br 101
(br 75
(k 6 9 0x99d7d2f619dc43586951120eaab8ca1a7aaf420d9e55a16ef10b438a9c64388ff0d619332331f3bd56b3)
(br 138
(k 4 8 0x26a15b356793555accbd09d61956ef1e70d)
(k 7 11 0x21a5e9ecff166f31de598f62248faccefa9aac47d2f59b0c4ae320659b957199a97a30cab77b3c458d530cee7797a2328fb0c464ef2f59859840acedf19678f42f61635423d12bd7982bea6255e67b1de89558979ec89618619e7373bcbd67c9c545561ecff3cc3d8eaab30e1a216ab30dde13d55a257a216979fe7b21cc323e7f9de85867a9aad6615a7aacc55bbd9e85)))
(br 97
(k 7 11 0xef434bd166628f34a859ab4d58f97a4f1078fa220f6952257b271e66a90d3bd5b151de8683f8869ad0e3dab56633cb31670b4f83f642ff35479c35362247e9e654e0e95067599dead20e79c3556850839e7195991f444f341d2a5e8f33561a97)
(k 7 10 0x1117aaf4778893d4fd41d7aab20e3d6227e8653d438c1c5ebf47aab44ad5b1507b569ea3d5568567acc1ed5a2cc59abe3224e42a7d0d628970974790b55a245993655c644b9663f8b38c8954dc357af3))))
(br 93
(k 7 10 0x31442d0255a549798a33dde24238995660f697c84559ff314acb41672383bd42b6263d47b4a838a1681598409670b77c4450d1959846567433d8b37f88b03dcae32b33bd9e2ce16cb1663bc899deb332d0232d2f869ea3fc7b08159c2c23cf53dc8d2abd)
(br 101
(k 7 11 0x46467a1655bbd051aa216b37f9533550b55cc49b9438ca042f616798af28c3cd068b6781ed0ba8a54ef55c9c77951559513ccab09d8cb3d662ac458ef57acd020f6b3166cf3fc2ccef2bea66aaae634b2563d8ef5585e9df5917b2d3546a9472b17b1367859ab452ce30d0b3389031979896bbe1697)
(k 7 10 0xd52547f92f5e907678ab25c4d90215ccf38d2e46b30c591838a7c3da059e48c2044e9c4fda5b3d662bd1109f3be22c5355571317a478852f5fe6a9115589d3fc7fbf51112f408f588af5670b12a908954650d21a4aa050a2cd0d21a8cc855e2433d524c58891112f210ca22cb340c6490c345993645a557af3)))))
(br 136
(br 76
(br 134
(k 7 12 0x4c459cbc59c2cf323679c1432cbb8993f33c97798972ed673714644ca34b90b33d76fb23625de621633e26ab24e15b134bb2c4292ef310b4bacc898b385aee6e28c51a1419e77629de85a5c67a16bb7d94479897becf35187b25d56216b35e889906fb6793725f1944c67bec8c9132ce6f0b5d99c19f330a34fc4df61ec99a6de61073326689bec9984a9ed767995159cde16bf)
(br 119
(k 7 11 0xb30b367a16cb1665190b6590b5da044d885a0d96226cf5da3c1669797a4625cbd4f89b2cc5292e59aee16226bb246a326e91acd9f1b1ea4894a6795323490a4698c2c28cb3879494dd3d4c5f691c74a24f53110baed246d0cf25d8a7ac86b21574acc5191238e9574ab165aab)
(br 94
(k 6 11 0x1762ec3ed0b48d1e9b26d14950f66592f27d36256173d1e691891aeccb236b3978fb46d3e85879a2c52922b31e65987b4bb2c2468f38aeea71909392f2f65850d1f535d849d2347d2616f5)
(br 89
(k 6 8 0x85a04cf0ab46e3242c89ca57e0f71910b5593d975d055c650b65a5c1372346cae3f49199f1921e5fc2d02bb)
(k 7 10 0xcb2ec659774326c4744da7d1e47502196476268b5685f9f71d4ad24559e667a162fc4da853e1a44da1626d771d4acf428c67aacbb17f138e87d8ab899ec42cab7d8ab1ed0b89a5ccf45815a9755c4c33c409ed0a204ab4bbed3ec524632cbba19239387b33d270f667d0d160972158a4dbed3ef5)))))
(br 119
(k 7 11 0x15a8119f1b24230c65916cfa4b5442d960c6a55d893d64659768108b26d4aa4b55861318da8c9b87dd25aac30ca56b2c4c50223e6e8daed9e792167a857676632ba40915a4c2daa216cb5e88328cb30ae9028da8cb398b2d9e20445430d74819892710f15a4b5586891965d90b27cbd226cf47896c2e6e42c8598c8727cbd29e9bb3e3719)
(br 94
(k 7 12 0x186659762948b30ccb2eea7551865dbd4599864d89b4789b1e64dc2cfd49cf64dc9bd4c4da173d65a245d9964da7a26cb31233daecc37aca449d1e32cfb1963d9860b616811965da164da3e8b4925226d1e56596107a9a2c9b1e6cb15346d3745936c3938f31eca53d4914b857091249ec8119e91a3d7719)
(k 7 10 0x7aca4408f594b0c3d54a1e4692166290b3150289618c51860f7437dbd59e8b143678c54190a2fde642d233cd361e48dca46798a81355869f08a977499ba363cd0b32ca48bf85b0ccf448c332cbb12e33d773746e3230c7b08ad25869b46c09e3dc65156791525d86cb25e0f71967aee52b3))))
(br 94
(br 126
(k 6 9 0x9b2cc3bd365d8a9cac19d4a3bd231b59cbc5d92f54d66ff24e599278a897da5270f61ed97534bbcc22c6710e45c1c54e0e7b22665a5cd21968b5292946c4bbfd22c3)
(br 76
(k 6 9 0x9f25c8da2679a2c97a0e23cff46e4679a6c0f6cf15e964bacc3fccf458fe3cccf938b342ccf3fc9e1e66942c7b4bb2c4b8cf4791342ccf45859a26cf0d252cbcf6bb)
(br 101
(k 7 12 0x19e8722cd24893c6199f270d248a5c45507133aca86cf458fb296cf4390748827a3c27a1d4a7109761861a5ea627e4bb0df61868722c79a268f0fe52c9fa86a5a66c3439164f0714591ebb12b79a662444989a5d9f61)
(k 6 10 0x4549722a282ef91a6c91aec26cbb2cc5da4ec3388b09ec49ce2c311ebb89c1c11b1ec8b67c5453986459372738883a2c7b07b22d9e1a46b151165388b096a6e692459e7b89a5ec2f3))))
(br 119
(k 6 8 0x59a642edf6cf13756b0c2cc5dd4d86fd031cdc59a66164cc4bc637dd4d9e54c85cdd86cb0cb8590e48c319770b4c93e2ec2b62ab328d9f1b)
(br 89
(br 103
(br 101
(k 6 9 0x7b21c830fe43906838690fe41ca4aca273727d7420e4f3d87b20e83061aea1ce21075321c27a6e949ec813fd2c08f4b3d906bb1fe8d88b1fca5a6e870ffa1a0ec221d5b15)
(k 7 10 0x2962534b899ec3daec95a92418206932b21e91aece29bcbc5d8a59ec3daee27070a4a272b8a92b0acc56534903fca4b60c3293dc4c16e2737a5bcc0fead264b22666a9082b9334b4d45dc84e24543daee6e1fc872043da649aaa64ccb6271b))
(k 7 12 0xff2fd0710210b2b22654e56bb7fbf41ed02f310e85842a05e620c877fb2c859e63cd3744dfe1492fcbc4be6e8dc2c8da26ff5d89b9ec57bcd0b0c220d76ff65a641fa79a15fe40a7c454610f643a531310b26cd349a19534a494c4e0e2a67fc4dfa11753297293fc85a9737799690f330ad28adb47fc4c429133f52f218d82ba2c3fcbe8306194a1c8d84ed64d2274ea40a5d96c3))
(br 79
(k 7 10 0x19f2925e7ea0f5307167c6c839fa3d6368307fd0c41a431b91a0e41d7e9b29695a0e1a495a9447a6d7e159486365251329315959ec8284aedb618aa2d9ef31152f9592fd2d4b99e236718390710b150e2cf7988aa1c83a2a8522d5a3f4f31e6ff0855299e4bc6e42c3)
(k 7 11 0x3f4f304298d137f9e6cb1965d8bb3eccb44cf6798f316d5dc6e1632c8d90665a26bb7fa64659e632d053cea622af34e889bcdfe17ca52ec3fe8ea9a5e36c305dd4df62ee362362625946df7532a661ccc8a8bb4566293d0d960e27fa5ca1c55e6cf))))))))))
(br 93
(br 104
(br 126
(br 103
(k 7 11 0x569724651a28cc34bc6c9682bcde24a934b6969d8c92d09392c651a26ea3aa7190994e9732d4b81fe8559a6454cee2635349a757f130d222a87ce44c6a61d65f194e84de0b210a246ce43be5e24ea7195686923477cbcd51318d92d89a33534c857a23314b424e3288cbd72fb)
(br 97
(k 6 8 0xf9226b910711b315cc14898a1c962a2925ccee0e4edf30f13125ea62af317f8a122a6f13a50a0c316225ea5e37191075684be37195084990f39042a5ea7194e89d28c9711577a4d72fb)
(br 73
(k 7 12 0xa994d7fa66430545417c8d25d024793a17c4e9bd722e5312ca5caa2f97fc6423d320924c97331889312744152eb98ca0efb1de264abafc4566e3d9312ceaf197fc4c0de47c566e06d98cdd3223df23549917c5cc1c2c8d25cc55f6153479a4a9a6445692b98287ca84166627ca746a8b34286a9ff31369314ea644ad314eae57f0b)
(br 127
(k 6 10 0xf94550510f4151911a8cc4c5f91a85a2644cbfabacd32851063e53108398c66a620c8b25c85be446aa67b898850f6bf2428c9f566a1226524f95092b828b344c46d134bd4e32bd)
(k 7 13 0x46428cb3428a350c3c4189743d464452d59c6c5090fa1966bd21e8297a1aaa37d9050f92e5470f12d87c4e76870837c89d7d97e1f2a15e82a65f1ee6e11e57d4e0a28445abc4aa3c57847d4d425f7d854d16479b47b5fcc47d8d55fc1c2a63d9072d5f8b911f5387be44c66e879318289d5facd330b)))))
(br 144
(br 76
(br 133
(k 6 9 0x96a0abf11b20e324360a15336b557e21a4ecbdf7311313693aa99fe15e63143318d81b662bf6ac8c4289d1197f8c685418852757eb3)
(br 145
(k 7 11 0x3fca9c6c968953c8758c9117a9c436897c3c97c14ff958bf59a6c08524633059781e5ea738890f262414858ccbe3654c1b4858ccbdfe63236429221fe85978bd236f524446dfe853db14899130e262bd61ed5)
(k 7 10 0x44e5a5f91b82a1f3b0a382825d0a50a8e1e4644b906c53be3618c1c482bbcda1c4ef4ba4df72f062d4d132ce1e0b392c6e0a0f71314225d7b1b8cbfc14313968792869b8792546c8da4b138c8889a438d4c3be86a9cbdf6cf)))
(br 106
(k 6 8 0x88c8c4a9624e91b48cc54b90b314f30f25242cd23c8504cf89a16934e92307996c2c18e464c6175f0349b4794990b3dced62bf)
(br 86
(k 7 12 0xb133c1a53662c8c2f49330ca221c934b86967bec348c319e33d1561bbe52a1030dde9194842a6c455266199eef34c140a2fb1fe972f449942c32c446df646d2e694290b14450b0ca690eb133d3a24ccf2b2bd0af678873fd266948c641ece2455238587b62842d3b8ac3cfb0ff8a89ba2c8c778a29ff494dc15620e24d98b230ef9b9ff152324158a779ed8650c879f68c9c4349869b1f61ecc382bbd9e79)
(br 81
(k 7 10 0x1432f2fc23d2f7d97e7146428529275f6ef09146c934a8bf43d194eb3c4b8794a52a43d3a2752925e8786367c6d42c30f54149ca1b153c87d8c3879c4ef21a30d238dc650a10efb18643c3c43c653ab1)
(k 7 9 0x48cb318a8ca5c4a91950831c64ef4bac4988c54b8879e67248d3125e32c313a4d942cf12a089ca4da3cbbd421e49512ab1186a10f30d1de5e8972858667c6d0b1113a4150b445423fc2862b0b24c628718c87988c8d7a17b1b126919dea1678fb1ff1b085256628ac2c4c6723d6928cc8d628f)))))
(br 138
(br 106
(k 7 10 0x1f614617390594d83b9ec96a4ce32912e204935fbe452616272a4cad36791f643cf2ad13624c9b31826ca32a8fb3e9e6920da1fe91d9d2b3ca6c2f91e5fa1f0b9cac42b52630d233ec28d26bf9389324616b9)
(br 81
(k 7 11 0x4ec3c8ccbcef050e573b8787c9493cd14b9919f64b4858ca1c5ca0a1f67123e4618e5e28494a327ca74b90f94e9733b5f84bc15de930c68c89fc64be2151318e1e252a11024e97294beddec307aa465225e3623679569191e43e526bf4e840a227cd14464ef26cda1ed2329036ca4c67787b8cc6d42cf)
(br 86
(k 7 12 0x61beca11f6829421e40b142e726f49bec61926a1ab9242c64623294a72937d877a4cc30facf509054650a23c4da1c3da1aa2af491b3c9b89ba2b0cf25b23248d0b3fcf2277132cc7f89ba2973235891950c1e6869b6788726c1f5428b61c3c1ecfa21c7b0f67c9be863e43d9f43c9423e4de284f74367877c144a57afb0a1be4de3da85863bc8599efb1de97097bbe527ca852691)
(br 66
(k 6 10 0x10f163373fc48c508a12da1f3788a0e790872da1e26cef5e8bf0b17dbbca18bf859df4124858bec77d141f57a3bd630f3cce45892642e0e30c61a46371914591a22f9)
(k 7 10 0x2541e5430b05e9e5428dbbc6791b8c8a12fe160bf498831ec9367a744b85f28abf49ac4e307091cec41a1d3a09126e7985d0c514ff3c95e1bcdb235e83ee864be469d1234da859e26c15788cde1628aa197bbc5c9f6a293677a744649b3bd3a10b48e4a9b509b5268f)))))
(br 150
(br 72
(k 7 12 0xcf0f6465864148567c6c82a263bc4a67e3d8b94b9f30f61892a330f24b1367a8c274f62e45c97caf4989d28d862528d9726324b1913a4e54642a359f0721e8992646e5e41c4d6370f1538da4b13678a9bd50720b3120f29046d14b983be6462a695c8c77a373141c4bd1ab3172f985a642359e579234c44cbe61633e264ec7b0f54c838a64f72342c1f683cd6527cb0c46b3e1ed5)
(br 78
(k 7 14 0xc333c678c348c4c946cf9292311acf6ac4c49986a192f48cc333e4e12544cb99da52932468709ec309941a2657e4a5cb3d1a24acf146c38cc1c30e0e3e5aa24a7a9f3070fb2fdea991237a85fa66627cb54db0b1aa4d532256899eaa1c8cf64ec7a93723439493e4b38583bcf64650ea311a8cc1c7c8f2d5618991e489a6a92d64b90839cbd44ad469b125acc659f0f)
(br 60
(k 7 12 0x216234519e4c616446468f12333d1eb9162d502b9ec33cca998d97233c8315385a4c8897241cb4c468a264cf8dc8d1e10b44d32af216b16a9b40bd33e36953d8730a725d7a41d8667c6d0a10f23246bd47841d439199e732162a34591a3c9199f1b4c8b16ac3c618b1266466783e6872320e82a3277a4ccf4792f3bc18e1ec312a77b3e361de9520a438ef4ab0c82ac57243c61a4667c4daaa3)
(k 6 10 0x13944c85c650f10b88a1e0cf87907a8a6441e1ef9a29cc5e90e2c4a34999e8f21e51a7242cc32f6320c69787ace61f230b387c2c77b3d331b14934867a470f4c90742c4cc3df2d5))))
(br 78
(br 156
(k 7 13 0x11af524e1ea92b3d1b0724a3fdeb0b1460ae7c92946c8c1eb2346b3e0e246d524a9985afc0cf46986f5948998589330c83c2c3d66acf86bec46a5626c11b2330e0e7dcd4ef94820cc39dcd61a08546b3cc317a4d8a2a151b230bd959670b928cf46c6798623633d7e6aa364685c95eb0f0b14997a19e770ee7d06549a466a24667abc122ff91a16932f64a49461a46a343d0b19)
(k 7 11 0x4d65271038cd65224df292a36470726a3564611a5fc1cad0cf46b565211b3b3fc4ed1acf03bd7d1b2392c4c898652865626c1334391d264a1aa22691b3cc383cd4568c348e4a9b3be530f097c3df23e5363e64f0d))
(br 72
(k 7 14 0x21e28cd5b4c94519aab90d55c883bd4fb0af24e47054ccc4356262860e7d87aa6477ab60a2bc568ad67a844d9debd3561f2908d929aa284af8389ac1cd587be43d61624c3d59e8d8390b0998592661c35f6132264315aa6195b41d1b3b8690d7ca14918919e53267abc478f61ec8fa09253caf46788d4c84cc8daaf58789921667abc2b485a64ca25e7fa169942a4c3fc7fc8c599871b4baf63339)
(k 7 13 0x4351142c8591b1f34583824946bf28a519e46a847d14d57ca3623230872169915acf8689922ca092622fb0b1264fa30d0b48eda26537316627f87dcbd23236c351c644fd537d883a8cb307b519672f3fc51b3c3c8871545196653c351af9958ff10b4cacd0711acf8d846c44264d546bd646504ff30c46c2ca2855dfe995fc8e4a41e330f)))))))
(br 92
(br 124
(br 126
(k 7 11 0x2872524e2ae9328455d262accf46d56631312612a4688d50aaeab2b092c1e760878ebfc848ff8eaa6ab958ff1dc652fd074aca1986488b350e632585cb44588ea5a8b839490952892761898a30e70b09985a766f21c9da5a28d42ab12a5287748877509291519dc552d388652848d40a4e570f067c9c4995351cff5287fa058b318984b54aff14b388de408a12345694a6f97a4c294c5a9aae5719)
(br 132
(k 7 10 0x3152b0a32aa4f1124e95b542355667a564c52b85afc356561231132cd585cb409950cae5e17ea315a918888114628d7e631227715e1228d3bc4c49a5b2b6a8bf0916ac9c6a8bf23cafa2a3457b160f23050cae5e2468d3160e48e224bd114b5ab0f)
(br 138
(k 6 9 0x2c42327758ab458a8c8883bac492a85115185294211a8758c659621e5fa048d6a9b4679564ad195192b037b3d1b196592b48c57c655a21a95a5c86a2695aac5595a4351357a35aa91)
(k 7 11 0x41c83a26d511e85877888a115e8d839072ac41c7757a35ab231aa48e230f21e2641d632cb8586791a37956751865895695889250cf30d42559d485a560e48d0f12b0e32355c1c4692e4ac57c1d570b6acb487833d7f1311e5fc2e4a2870f0b13bc8c2bd325fc2e0e020c9759a66172519e61858a35279185891e5f9c49985c1e5a9d))))
(br 119
(br 103
(k 6 9 0xa111355c4448a64849221869188ab44653a50c9314224e629d1b62a8487dc444991b151f6a99671948b2c25b134b847c4d1b55a0a46c32cc497c645289156c45f6fd)
(br 97
(k 5 8 0x126a51314e8fb528499173145542672328887da4c4a5f7118aab43b86717df6a3)
(k 7 12 0x8f2942465a25e129901036184a630509784a2a7ec66562329d15382a5c465117ea95f64450543c4454a41662fd9d898a744168a87c2459a6291196465052455b1585a4c24e2a23284cad4615f3106d246a651cb5158d91328ca2a7e2b5052552e914248d93723e1715889132128d14651c1b6633b89c7462893236959dd2e24c7752d4dfaab)))
(br 134
(k 7 11 0x1968d42c55a16951266187d2363285c14368fb93898bee16d5186c512f25f0b49883c2c62a16fb41623450cf30e624141de0a5fd161632c589163bc16329d0fba39579d87dc1cad354cb9487dca64e1268f2b4d5196fb15a6aafe1625685a4c56abc1fe914999e10e6d58b2e33151aa8999709)
(br 89
(k 7 11 0x24ccf21e4559ea124643d4967911425324bcff25a8aa0acf65a34446462359621e4bd229932d26284a3106cb7f884a6446b2d9f1929224ca11054990f84d2532105a2a746d12f2b65c2c11acf898a143d050a14aa0a998585084091a4bc6498c14424e30f49cbc1c4cb49bfe56fd)
(k 6 8 0x9d4b485c54878db2915641d154989741485926fb126bf10b7f8775faae62fd1562b4d541e1e2ac35556c55189741dfb09)))))
(br 88
(br 124
(br 140
(k 6 10 0xff958ab54d3119692bfe172d0ad489430ca9192855ab4cb07744d5a3fd97312450a194ad32d4b212d29092225ea1994a151855a14552947fa455a21697c3489bfd9715)
(br 145
(k 7 9 0x12d98c4423a32a76c3070256129998884cc6224242f6124e8772cc5798d0b4583a84988959c85ec25131324455731a98ab42c8aa3a89a629db085e9462151b3944d317fab42fe1642c55d1e4dc56c224d0b11a4dc5455e172d7f82acbf85cb45f9e449879888b342a3426cf250d0b4289b2f4ab4ea868b25)
(k 7 10 0x9322b551fe49c4564a88a3557132221434508f2b4f236c564a90c2c3fd96216aaa860e444838ab859fe959894308f2fcca2fd3a558b37fc2e4b2d25647455c260e21296c1d42286ef44c488ab05555d561214a8590a2b2b5693b0a39daa69aa0f2b4be1b0f)))
(br 132
(br 89
(k 7 12 0x1428c815a934b9431905f8cc140f6a9ab6930f95cbc28b437a94328e322b44e8712fa8450cc4264a350c665e03dab68a4ed24a1bd61e44456d157f230a1988a11949d8c8bf43c8787b5fd0c236932f5690f26281888f546497a85970b21e5e9235190f4141c4a12fc64988a18cc8c5e88d4c49ac65330b97996ff)
(k 7 11 0x65a267715648d434bcd51aa55c1e1e43e1a414bf131859ec568f5888a6afc3daadab231236aa229790a5446428c4ba4e57059798613b190cb8c8cb82cc48c94926ecb82c5488a5e1626289c4556ef11141d4215650c8d0521677c3d5a20f0f8692b0f2508792851e1e4a12ac26e6e286868f88a0f237a89748c97a9a4b89b96c2fa46462462aad142cb41e32bd))
(br 140
(br 94
(k 7 10 0x2b62a8f21448ed21ecb365a7492897a3c47ab62a3d53a25c8f272456a27d22aa8d650b0f032cb4559ff15ac88525a993e9b48a8851c44ca84ad348829b4478b348d32853e865c55231964fd2338a75eb210a1a468f32dea08f8aa466f0f647aacfa1542ba0e85196a1a464dc8430d2f3fc89aacae83c555a91)
(br 89
(k 7 11 0x13a09d2b5269720a8a93aa1959110be8532c419427b8dcbc122ad4466e28c994e91128482a22455215097e5e10a4ec857f2311b4293908d2859715368659b44bc972fe1a284978da164243c86a1c429328313256a5d224e5211964b97f4d263050be25cbf49a653b0b1131eb234389125f2109149ce55a05f429432f113968bf42cabc4e43254c87a88d42a1e362148da0c1b49146a1d96ff)
(br 119
(k 7 10 0x25e8590f5b487a169a16d7da4c95aacc39f905102256a9a169336a16633922644e8e26220a52dcdf693979136182267b4e87d42d3442cc451c9365a96172108d12ea346e5e46c4891e4eb2d13090a74915692f4dd96938592f26e97a4ca36194714789a56a3048c2d26ad46d5715)
(k 6 10 0x156715244555a83a4c54d1eaf4442742fa16622152213f54e428352b2c24ca30be18c8724d969143e724ad0b15e98c6c49a8ea9a16cb908a31972f1270b30e2a77))))
(br 144
(br 119
(k 7 12 0x42bd6771123652485a3689a57253d682ab056a4e7607b56ced865241dc6523cad266872585c3c8691355849cbc4991547d0e1628c3bab586fb2862b4988ad1f6924ccac50e62fb15a4dd322953165ced26558a30eead0ab3d95b3b6189315616649cbe1a9904e9f69298897a8f312ce1acb21ab0932454b3a4ab61705)
(br 77
(k 5 9 0x10f2162965efb196a48f24cc146a9962fd0f288cb8284ba74659b6924ca544ba464caf47f97eb3)
(br 133
(k 7 12 0x1f73926459817a8535657234155a2fc1ab234cc7425e567d9a52b49065d7d052654220b495f8fb4144155a17f2d6ad24829567d97e994acc443cbf3ecca32d578284b8635f9a6922fd314c855943151865095a975e84ca8497a369712d27532bf59c948a9115f854d579cdf5414bdf623cad16354e62cb0fa56d2459a660b0d)
(k 6 10 0x65bd465a848a855a660a9527632c95a660a7dc342764ee370592865a3687a65eb351fe5e84a9a48a8bf3d6874121f2da491517a59c6d0d9c86d4c82b64a455237aaf4f271))))
(k 7 11 0x929eb2310b8ad243d4f2558ab938ad246f5a982482868f7ac8d373cc5692bd02369182c9c2fcf30b9cc343d4ad558988fb8695a8507dcbe1a98c16720c39bbec4de922f51f0b46c2b66e0f647cde168daae2aef)))))
(br 124
(br 98
(br 80
(k 7 11 0x32cda23d7a43d330b0992f6a61332b4468b23036c4502c32568c89aa65964664aff23248d1388aac43e1641c8f9185151f235e98648cbd32dfe44d232470755c242fe1618c8321e8ca64bd7f986107a0c9c57e821fe67a59414f531a9c4c85a822268c8da39afd0fa9cac3091d87ced56fd)
(k 7 9 0x48c6ac3c6a86a996795284650aad44557211864ed2f4ae1e49c93c4c83a2644e1f3b1414650b2b55bf410b2b10b218787fb2c4ad564adfefd8c855c44287213caf44652b97a0e516864c5216aa164699))
(br 106
(k 7 11 0x2229112348c55211364b95642d332d21e43d2243d330d10941d3a10b24e129d5f8fd4361e212247072630b96aac849fa48442cc33196afc429fa86c3d3241d0b48c86c3c8890a57aad22950814e90b3c846a041bc933b93b115544e2774695691918889e48591346a461ead)
(br 80
(k 7 10 0x2b4cb19688c4c8791196bbc48e224e8a4c9c9b42e5a26e13071de11e9b42c2455a47c56462471141c4e9de4785911e9b7fc2e5b252d265855c9642196a515b1513256a4b213c848d1f254e84f5ff2522242d4392cb4918ff6592956c5523192269595508f3fe17259690744ca2a8212a61a4cae1e1867f9a47fa94559553aa4632fd)
(k 6 7 0x10d21677a5421b1548ab456886a543fe46ad0ff56c6522971193887b23c478e3074a8fd252ef1c5234655aab))))
(br 80
(br 94
(br 132
(k 7 12 0x21e8ac2c3791f2306798656245457792362862a332118b0f42c8cc8d332f18a1ec8fa1896bbe163bc918f6c589c444dcf68c919456567f848acc8c8ff4de9315859192336144d9ecb062c3e56898772ac8f91c1c8592661a26464254879d6930b07595bfd664bcab30e0efd)
(br 140
(br 126
(k 5 7 0x8b0ce97619a42372f3d86f4bca9bfd163fc49cbcdaa50c32572f8aa0e91)
(br 72
(k 6 9 0x33e4a3155a33ca531597210ef18b538892544d1e25e85c95962950738cb49291b3887110b89a461be8725478859fe1ed9f2565842e5e4de864d6365741d5b15)
(k 7 13 0x25e10b48d37253494748d0b7aa3c5865e859fecb10b1a64a19e7b1163d926a51a5963fc52c2c3ee5f3f14a7ab3c52a37234cc848592f33d0ba1a26236979fe85a6511a9862a3cb61c48f14a9987824d9647c94458b64be1ead8a867c6c29636678ad8a897ab6466f909e49199e4fc859271548cb4a42cf929252b2718390b1ecb4a4293089a4c7bac92134b3d969d)))
(k 7 12 0x23c411841672fa2bf426cef484da0cf48cc3a1cfc7a8f593d4c9798646c9bd0d133dbbd2252461bedfb291367a9fa9920e6787d8a92a24d4a54c67a47217a8ad1872529307090c8ea6f59392522b491eb538584de2a969ec8a99e7722aad11b8abd5de79)))
(k 7 12 0x51afcf69914783aac42e3226e8dd0c3994b5344ca1a264b5192a6a1afe6252c2c529fe25723246bf3da55324ad1b2565f91945c4c6d48c8c932a5559091194090f55a368b61c84619564c9372630b30c7eaae12ef))
(br 76
(br 132
(k 7 10 0x95a26ab2465f91155a54858fd2271155bbc629ea28c7ac3c42d7e558bf2ac7991c852a43e1ad51ea8c8629ea4dc29c5f97c86332319e89a463d4526572385c3cf233c659fb530cf8ccbc4659f1303ea46321ed8b2320a48d8a7a897c84918cc2d2ebd)
(k 6 9 0x13f0f7532ac8588555a2c25efb48c341232d8581ee5a8555bbca9849bec92a332397848e3277cbc529199188cc8d0f3dd4c96a42232a587c2cf2464fd314898c5919ec464fa1f50247c2d2ebd))
(k 6 11 0x7a92e3d52b55a550d24625d0d3bd86c5095a32a1c8d5a2bc6291924685986314f74382ab4f221a44d1eaf2261f64649ab52e41c3d91348e0e9523c44cef3d91983ab556bd)))))))
(br 78
(br 104
(br 97
(br 126
(br 94
(k 6 9 0xf911b839592e6269703cae52f190b95388722c9b1f27b5089c9f345564b94bc3c859493e63e1e64a1e4f922e2654e3225c7f24a33a2d72bf2928c972fb)
(br 80
(k 6 8 0x12e83d047d90e9dd244562683883cd515a491590b2422d4b46dfe1d6a625c4be96b379c6487a3221e2ce967b10e8b89893cd52d495318592d43e76f9)
(k 7 12 0x29c8aae6733b1e68dc6479afc07b9ac4c3dbbd5a4d51b4ed4e5144ed0f155cb2425c7c9933b0f287538493e5662169dc9443994955ccb41662e517131730b5f8525731f0b99dc1c3e64e4b9495062b13648650eb5312e8a8ffa5c4e3223264ab48ca2ab97da4c8797e7d90f3ecb2092ab692495073be730f3ecbf3c896c3df23e54d3cc55d16a59e6ff46e321358989abe5de26af941c85a7715a4ab59285)))
(br 121
(k 6 10 0x85ce64a9491342e42bf21a42e42c926a46a4e234f26494349e522d73549e0e242bf326172d157428bf5e8aba144d92ebd136a19089a879122529c69a11685a9c4c2356616c8552c2e5b19)
(br 106
(k 7 11 0x23446cd52717e3e5929f192ef085a770f2268590b77b254e28693ca4f92254b2d07d8aa42852524b8a5947130f277c55f620f293e4a35f883a168aab5929320e4e61610b5288953ce61ef508b43d1394845c55363e445c5498c86164947dca52d247210e690c2c0f723949f30f2921f5f248c3dd2cfb94c55dea1)
(br 86
(k 7 11 0x3bc21ccf4da1428a3213b8ace43f9df290a267a0f1949bec8c8fe0c27b778a4c551927643ce5211fc8c8871ee42ef4290b1fc8c9f2ef49b248a887a2c59c8616116a4c541d62a67c953612389ca44be4667c848c83ed0e9252cfb94c55dea1)
(br 81
(k 7 12 0x4649b3bc8c891a369dce49cbd48c8a79ca161e8d232495132530f77a848c88b27e3e1fc95499195090ac910d41c94c4d164d91317292c3445a6a4e51a93c1c3f937159dafc21c2bafc9a893284858c97c7f9f92d3d4874f88ac8d2f22a874a5defb)
(k 7 11 0x4c467c8496a1f591f633e1f39324ab829e432d55e9a26d7b192722ccbd22a92a863225af91934926685ce45ec648c8832ce728d42893c9487a47493e427d1f4ba1e4ed7e2f5f72927685925216bf276979191b879297d94d33cbd8cce4458bf25c4b9469a4e4b9172f99d8b3232a1a4ea59484fbec4989d9bd16bf5ecb4e307))))))
(br 89
(br 95
(k 7 11 0x8b679272b11935c8c10b2b67a8c05b38cad3e22c4951538cad9f070a1cadfe67bf4296999dca1a0c8b286939c8992d3150a25e9254cce60e164f927cbd24aa583f2350a997ec2c26e1a4a47ecae2649496cdc17d259c9654964296cac969fb4b8c898ab28ccb48c94b92ce4a1899a3c8616f3)
(br 80
(k 6 10 0x11b97bf4f6bd10b22b195691912e3fd0b8abe5fa9325249449c84a0bf632f311b1137cc96961ed0a256f98a8a5c948546892c3c2b43dc96527cc55362b495a36a5c9426d461ec9b56c5632cf)
(br 75
(k 7 10 0x3f42432b8c9197ea644bd07236462572f247078c8132b997cadfa9324a9781c49946c8e0e3d44ccb63641c97cac5797a96c6e3225b2b12d97aa71b7ea7c9094b0fd5cc7c2a972bd8c8afc4d1913e4cbf65af3)
(br 70
(k 7 10 0x994a483be41f28589a0f25079a869f24acf83a17391e6264f33b8f3428488b9abbcd261e71f1e6932ca857ec647a842d23429397aa64f61259ca14f567c3c4991341e5221f2323289a369f24a429eb0b4c92546495c3c494f7130ee4e50b1b678488a1a97135288598c65e72d)
(k 6 8 0x1fa2927aa66167b0f61edfacf19e1facf20f230fd96bce962c4993cca993779a7c535294fabe3627c932bc8da144992142a643f87f96bce1719)))))
(br 121
(br 95
(k 7 10 0x47d2d26b3b26b2511a96896cd65224ca34ae4313092d049589328e773946c342629395bf41dc2d9fa9f498cf2347f3f49899e52a8e57190b6909fa20c3cc961a9b07792a4209f2fcc427a965a22490a32a54d89cc1c8ca7290a95270b)
(k 6 9 0x3fa172119e8cbf420d138cac428e3e2728d42cfd13e2351619e8d95a167ec6526b913644dfa5083f4f6a76484db3cc90a72a87b528fd5c82ca9cb494b254da5e32bd))
(br 125
(br 94
(k 6 9 0x11924c225153899e23323232cf4dc6c2fe16292456528c9c5270712122b494648cae4448f7134f9194d8a0c55211225cc6526fd)
(br 92
(k 6 8 0x7ea7ccf1234fa8c48d46af052ce63224e85c344b54b198393b42c2c5de2c676a30b11c6761c617078a91346485c55fa93)
(k 7 12 0x8aa327f3f48cbbd9e930f6a310a42cef3d91527c7b33dfa27d4622a839fc8abf43d9faef49abc1ed5e498934ec8aa1d46b10d567936214265eb235188cc8c28e26286ab9473b2930b33e2ad513185bf433e7294a324c8cf1ac6487f249325fa487f19efd4a84ee73151468aca51938c1d26bf)))
(k 7 13 0x3a9925e8839077e9316a93e12390b55dec95786b4c49ca5645a6442a72b485ece66707022e4aff4ae72908c90fc758ab5493a4a49d2b1ae0e272a4ae62a2e4751725126662fd5f87cc94fd1267e88b4adaabf4dc2c21c9324646a7c43d5a214afc55264fbf59208d42aba4d62b3b1169f5f8fd1faad08aa5b3546656bf67923085246af64a7c57b3e36a3)))))
(br 100
(br 119
(br 101
(k 7 11 0x5ca5d3b1ec578f64bc2c1cd7256b3c90a622b50d465313a9535093f2241b491a9cc4cf41aac1622c6c256c35199f83ba54ab2e662142bd2e42c895cbd3b42e42ad4b8bd23225e8ecce12b92128c8692671d4be42ad67a4c8690d4649d909466967dab4f641519448952ac44ae662c3)
(br 97
(k 7 13 0x1f2a11f2b90d21ed26429390939cbe411f48d1d2da1e959c9ed621569dda44595727112fb12712a82da676918937d9ee4221c4d50590a2c42d0590a132f2424d5f2fd50ab44a889cc512225420c2a4c855ad5)
(k 7 10 0xad15ad503dabd062f42427b56abc5c9194e43f9132d8e72156b3d26fb2164989391890a244852d899311f63285089c851942867c8542ad8d88919449a2626b1390ab42151227f133d852cf7357ca85fa24244df2a103dc4e42ad01dd2790a54aba5a8989cc5aaab)))
(br 134
(br 133
(k 7 12 0x9918626315484478ab8a9f33949ab420d5617c368ee4fa0cb9262409629527256c552661c1c619164e5153b88aafd265045fce5215e8175064c62681090c4cf61ed067757bcc4e6829083fab4559625c897569dc9ca56620b1499fcaf8392b07f79926bd0ab5892f799de2acb)
(br 140
(k 7 9 0x20c20cab8a95ea315a22e36c312f8285ca4c5599eaf9c8a315a9330e2afb2728a92620d5e2bc8309395ae4ee14e5cc5456972934588aa9cb95ebcc2f62a1e6bd256799dcbe2b555123153a833c9330c48bce2ab9135989218aab516cb)
(k 7 11 0x24e2a2bc5796256a4e72fb236c31461633949840abc40ab59e22aad61b2c4ae624ae1230c8b9c9315062af315e4e52661827e6b3915e8fa25464545f9267722c57cd5e62bcb12e5968d1318d95615e5ea7c57aac2b44c95b31979394c60e937d83291f448bf1fd2aa323e49ab58612f4c5720779cced624847f56a4c8f95eab15ac304aab66290b3d9727)))
(br 94
(k 7 9 0x90b2c7990742d9624cab2dacb22b557ea847e8fd499e61fcfd12e455270b65ae41229f33dfa3f42e60f0b498216270711250bf556484910a733e42650fe7ea8445ae5e64849124265122b913f33ec21e7157ea859719)
(br 124
(k 7 12 0x9f33c50a348ac645088ad24b0cd55a45572fd1aa83a322bc7d1943ea149a902ad09e8c86d0fa61a4a85faab15a2bcb924298ab6764c498a5b0711398b5406d184faa1a4bf5570b2624d422d0b2273b9ac8450a43152c298ce55a5251925b0b8384c55a7f1135095a1171398c2daa47cbf41c4d62628692ad2e454e4e524b907d20d0aab99c65fac3)
(br 79
(br 144
(k 6 9 0xfe8590b4acc49ba9244c25715a4bf50b2a90b3ecfead08f44e3610689995462fc33d5efb30c3e8caab7e8cf4543d92e679fc4fd139a9378a893679555b19)
(k 7 10 0xa30ab83ac48da0e519aa3562a1570735455a8d2b310fb30c89aae0e10aab8d88b17d130b141a266551c644590b3ecf66790b28cab588a342c24e16459fe62ad0b919e85ab5264c54946415a5b83c2c44d1256bf55625a44d7e89156951493f9498c9faad10593905456327eae5472b))
(br 74
(k 7 10 0x24c67b2c5593167a8c84882c7ccf98bcc33cad4994611567a4d9626284ab4b1799fc0ea73658d541ccb5589cc55314990912e558935fcc5e70b14623eab798ab15acf65865c4e921e6bf1962fe62c311b6189d92731798cf7d89b9f67b25c49b3d96ad3f8933ccfb091d255b130c32ad5a354cb17ef3898ad1e6bf47cc61721)
(k 7 11 0xbf216ab06aa2afd558ab30cd55fa845f91b0653fe26f307f9f4f64492e67913284658abf557191863cd269d8558f64bc2e9242cf323298b0cbe5393527e8525d150973b83da3a85aac2fa2a44b0d0a2165f49956261ec1ee7e44c61cfcff2ac644387b12e8abccc38f9fefd22a448fb3d9fd96ad)))))))
(br 92
(br 124
(k 7 11 0x13b22d261c53ebf07eced26a1146465234ae0e3fccf12e4f9ff2b7eacc505315fa5a0b6bf24617abf96c1d1e12545afd324555a43c98afdfa17afd145468fd4ba65670b08b5f95a4b44b51727464a084192ea596c2e0e2169dc1c48c3c2469719049a2d0b98afc22b0f9da161948aa8c4ec28d2cca6745a85fac3)
(br 119
(br 101
(k 7 9 0xcf24c98c2c4565242c4a6c2c3256cf84a8430e2a22a8998bec6798619e61c554224ccf30c58c2e1247d0b19e6189585c546787ed245949cae63050fb518439ccb38584b94a5ebec9c87f8a92f0b498a99ccb310999a4d9e2c4a127259c2c43bed8719)
(k 7 11 0x3f662692845688cab48a89f19e97af63244d1945662fd7da4c33dfab30ca8282528b50d861e44c5097b4b8c8b099c530a73109121d7b197d842d3b2d91705126fb56b0c618c3272b17d891a4c4c51945b0d42a3))
(br 94
(br 140
(k 7 10 0x679c4990914f99efd1328392f54dfa14a4ba649cc1e16930fd50acc22c9111b3f905459c5fac3047ac4912a8912fc48c54e22cc4ba2c8a966a6cadfaf30cf4988f22c1c59e937d854d3f49c1c1fd26cf0cf24cfeb30f3478c34382b9627149c55421fc998da42cfe27ec37ea852ecb)
(k 7 10 0x8a99e4996651539619053ed96711074989322d861f64b9429312e50b0d972719e20acfa989f54d2625ea15999611b22d43073ec27e8750b2c92925829c586fd0cb9387989765cae1616661a8a94a85fb09))
(br 134
(k 7 11 0x24df70728a22b3b5fa12f31079cb2c82898a4cc37dc9c2b507499961267f15e911964ad27458288f1270715e49bcd7f0b23e658f31e6931dc3cd5e65acc498f365a2e0a3ce1224cb330c8d9f6a31291d4cf598c333d16cb04f92671469461267198846d5ca35888d48bce2b19)
(br 89
(br 140
(k 7 9 0x52c3fd2625c3ad7586266452348aa859ecb1322725b24de6272f30feb119f4b6589924c1fd26cb4b8f307f659fa9307f65b3d432b0cfa591585849a5c85ac53251861a85fa07f20d62ff1424ba4c418835092ec310952c3f9271550b3d9749)
(k 7 11 0x41c4560af320acb1493899622a9333c679076190732d26715084f99f3152498a644151616c84a732395bcc8aa0acb46d0c4b52e264cb84892a0a990469332d4b88a9fe0acba4c2c4ba0a2352224c9f1fe85a644561655449a5e57059884166252ca4b2c4ba2a82a1f2b94a4d42fd))
(k 7 12 0x29c2d530fd299a48cbcc48df649c79c6454cf398bf57ea319e11549e927120b0b838bf41467bed5a217057e8aea92fb51898a34859fabf0b64c51a93a167ec149c9fa23a5b4cca3aec65e69314665867a4e4e2124c5079c9318aa4ccb8590524445652414fb051859e6bf98a4dfa95))))))
(br 88
(br 101
(br 140
(k 7 12 0x83083799462352677115518f614a28f638a8f6838589fa2a6d27e8aa8d56143311f73f2941fe17154987b05f3cc540e32141a9586ef1f64955641c84c5542bd05b7f8f33f8993cd1520a79933392f8265ea2953f264ca5f1352953f32c95061dc11b4ae7290bfcef255587b24c8327e7799c1ee2a8592652d15799fd42b3)
(k 7 11 0x2ce260efa3a77498acdc3ca6e5e9de26cef4b4da3bc7944d414b4f642cef59aac86841a3c3d5de7998877d241068f4acc62a28f0b59842c9b86ce54b0505f25e8f388c33f8ad0799894a7785849cbc559270b15ac377bec256492b662106ef2cdea216569ea4913785bbd561572b2f4a18fe1fe16b3186859159793182bbd4309))
(br 97
(br 124
(k 6 9 0x2ac4da32a110a5f89cbbc93a1677a3285559354552550ab4284bd5f93b2ac4ba729b8783da16954c493a172596a3307)
(k 7 10 0x9b285dea31052853626c4161a92c2d7ef31694152a4148a8f6a11e5de2fd0528566ad0a1778136a159cc50d7987aaac4a9eabd21f0d838950f6ef06755acd5b090f5559e6144ab1264d957151eca3778194f638a6ca15e921033a1556488ab46e1f070485427a99d56ad03f92f1390bcd6719))
(br 94
(k 7 10 0x8f8c9f32517e8cc1c11f2541e32fb0e23ed2604f3da8497090c9632fb47a6c49489c2438a271983aac8c84aa1a92be49287b898e319838464ca7ac2c85afd32b320a0d2bf38a1a50a120b32f9394864a6504dc857e485567122a92a8632f3)
(br 121
(k 6 9 0x1b47f16d4226c96c2d2b2b43424ab3959254353625b310b396c9482c3617210712d8ab9085f8683f9390e2612dcac8a947928851364acb67152c856719)
(k 7 12 0x21a9088ca0a9f20f0d12345497569ab2120e568774cbe6169320e6aa6c4f8899ddf221692be55a25436c85aa2549f12b39be60eab1fe465560fb4924e1616b55e3227cffa1cac49490c4e32ab1253b8ce3fc2d5a25a7cc2c42850cd4f910b1939aae0eb3)))))
(br 94
(br 124
(k 6 9 0x1fa90a2414b194957e41d5671038c644a92738c1d56910a289799a6e16255191271664b9870ba2c960e22a25e4a49c2c2767b89aac49867558f6b312a8aa3206985da4b789b2fe8b2792b0dfaa1)
(br 132
(k 6 9 0x2166532c811e665c345984865e85a5d96f51ea434953d55691156619367987791585905456336165825d076589ac1d861cc671ed6695465faa1)
(k 7 12 0xe277a6c33d15898c3454e3072aa2d2a744e6a11e89cd467c16421c62af3049eaa75489059081b59e38a462acb2be25d3f3be5e2ccc33ce8e2ccc33ceb233cef28e61cfd221fc750cb6191b778f31e659cbe5759136f509b2acb333e8e9f861b2dde918a8cf24c9b27e8a93567936cb1662fe5fd1d438a846d3347a274750d9ef390c9432c8abcc22e0e8a9214fcaad4d2ec33488a8ab2ccc3aa9d522fd)))
(k 7 12 0x122ab30c7aa562b4f590afc24ce250893ab44ee628919ea1262568a0d24a29fb314493549c0c35398bf542ab89898aac5690293083ced2641d56a185825aab849c48117e50455a0e85cb51331107558951c57f2517e524f2ad0bf89a0e7e9362fc5f93e1615a0ce50cdf5f24f495fc4c928bf7ea5a87c1d164549b21e48e2aad77a8586f9))))))
(br 87
(br 104
(br 125
(br 103
(k 6 10 0x2f4c50fe4da64454fe2447927c954dab48d9364344486996a731162a148991546513408931cd0f085328e7110f7134566e0e621495a9a2e3622c8aa4d72fd)
(br 73
(k 7 11 0x8cab44b622838ab92339486328510a569724550785a2c216222b4192ad45cee2a54c9f839fc9b22a2ce56c567210b2d4840f25cd16471588bbc648c99b93e77888a428caf483b26a644c77c444acc48cc1c9da5e9745572fd)
(br 79
(k 6 9 0x1e491122991133d9238aab4324aa112bd6293646c1131ba6b1506851133d972042d358a5ca0e5e4dcb926e839cc4292f130c542a0ea6fd1927e886b2465628ef20aa2b1646a3)
(k 7 12 0x1b4914ca6c113214e497146852458a46c774d92946d37778c926c43511a290d48816252d4d071b9090d51b1410a8328d925ebf65e7b1de15ac915a7eaf44e68650ca19fb1337a651641890a224ddfb1308b3bd32730fd64a0cf70b))))
(br 133
(br 89
(k 6 10 0xa52f46d19241a445ebf43993948937324bf7ea648a8fd64ab40d66357e328290586899048c5498bf66e266369f508990a59ca04529330d5f87ecdc4893220c82a849ba64c64dc834fc6d9285)
(k 7 11 0x8da850518a47ac431a6418d1ebd0f67c87b5fb5441cfd0ad8a9157eae60a2e4d511e6a88c917339ca144951e1edab2120e6a8d545c544c84ad4d1e13196a65aa494a98f32745572fd5f84c90b070858aab42e60efd063918992165a25b077e8910c677c8e4216242922638ab559293))
(br 89
(k 7 11 0xfe7b5099222b4b8c9fa9f0f610a7b5088ac1cfd64b3c7e87ea654213d9bbf592324ad28c51cbc2f5924ba442260a142838c87f64a144188cdac634b842a5ea6fd4f82b69691233152142b62a133354889bcd50a4dc857eb259f1b0326727b0974cc6d220834dd931b428949734b22a4e456c552220c5527d0b1b8c82153e67a853723)
(k 6 9 0x10a9ca2b2304294e6391b245288382891ae442a0d929f0fd31592cf28a9488ab2418d0ac53bdaa4ec3f676c94980f6d591b253e1ec21f1b42b259f13))))
(br 100
(br 144
(br 98
(k 7 11 0x9f33c4fab46795a27c48b3dfa7b0971df393684fa0c91bbcada6267c4d0a1f3132044188589a248e889a15f2a17e91323c97027b5789cc489be50aa16aaac9199e06d89be489a2d5611b55c4cfb1fa2ae26891f633e26914fa8c82897244246624bbbc40a7610aa131be616284972248588ca148989be5563e448a2c48a059ecb)
(br 86
(k 7 11 0x59cdc65966678754bd845989367c14798a2ace1633d9622c7d88b799967f8a9843d90b8a8cf658cf27d4612e44d0b3550d8a88aa0b0b98a2de6790b38d8b39b879a2cb328c11659c2e929ba4c8e1dc9f081a49968daccfe27c42d66919ec85a769377a145e9961ed461ec46cf68525c99598a1bec86a370b232f34591b236a311250d46fb4f8f34ec459134f9defb42d2608ba49e5aa55)
(br 80
(k 7 12 0x16675454ba910a32168c8ab77a663621618e27350b38ca6305455e6659b4828f92ccea8abf43ed0b13d7caadfa102319de59c2c1ce624653d7caaccf65882a1731262ab7990b33c5599e9f2cc85cc43d93e1f64619655c2cf398c6636852468a8156fd89a16f99e91512349cef8988b85a1662d5)
(br 134
(k 6 9 0x859deab2322ce161f477a16b38da64a316682b2c1232f82a2a1666508b2cd327509159a63051231585bcc32dde25c9922a3ea4616d5)
(k 7 11 0xab32dde32c59bce160ef3a92e917e82ae36ef0b38dc2c2ac4f9671b48bf50a3cc85a64898fe32cf346e1677a16628903f55622cef47a44ea09f2628b2bc6c799268f2267ea7a3e49aab428610fd8aa44479121b4554caf47d84fa8e3610644c6d5622de66590b32c798993d93f1b59a14ca1f6fd04292f130ef42c8d5613e852a62ba65671b23644d5610b13245162271b59bccfb19)))))
(br 119
(k 7 11 0x2ce170924648c9a9354b5eb0b1ea4f89927c8c9317a98e1685598990f5968653d6722467d4ca44629ea4b66248e328555c6c918ad7c891988918a2cc61689a1489898c2dea7c91b86a4556d509cc367654e3616698c7519232911338cc244c842c65421f31948cb616cb1f63ed2623a8cbec4f519a9c6c505124b9277cc4d56fd)
(br 124
(k 7 11 0x2b5070b08c6750c68ca145cb160e284c56aaac2ae6a13142aad8a18b09277150912864e62aadaa0813db3c8acec40842c652218a8a9b48c9099ea1542ab7ec4c0c555a145ccb60e2ac18a4793d42aae4f137e8750915c98c20eb94888550aadab0b08aa26a10a9a863e2e44f50aa189bf4245fa42c644751999840bf626c5559150fd8cccc8a899a04917ec4d9e2670910b1907559c5616cb)
(br 134
(br 72
(k 7 13 0xb325d4d1f649d968d91325de7310ab658c512f3318b1379c2432e1679865ac90b0caf3499194d4b30932ac9f83bec2ce0f0b15624e632ce16cb21641e6a4650b82bccfa0ee3ed3ea30c6cb03dc6eb2f36289aaaccb06398c2c4c5163bbcdab390fb32c24d1af311f0b9c8a332d0b232f32e893aaccb07722e6af308b98c2c32e4e85ae5ab15)
(k 7 11 0x4e4d51e64fab4146659e7393551a6112642d6642d1e23436a3c1175f46975e61359d91b22d3b79a35463cd0b2166156831c2c45a6a85bcdaa810c60ef39799aab118a1f59e1ecab19ecb8982ce962334b45a34c506d32e333318a9ac4de709))
(br 94
(k 7 11 0x26444e128aab47990b412323d43ccb33fab62a1fc89c64ab0b356c2c8cbce1225361524a4ae49cb1424df655825d1655d4de7197ea044b53910a898c89923dea1133dbcd8a0f396a7220eab42889cb4fd44c644c91ef507b79b14216b3828839faab47893c25051571979ae6a691)
(br 89
(k 7 11 0x4e54510b56a04252cf5689ba52ad91996204b9798f332c850811866ead2e6171509f3cd0b5084563e89bcd0b40bf41eb391ea853087aa14fd408466127ea0444ccb314c83cd1b3e8851968dce442c54cb190f68590b6584c53256d0b0b8dbd52228c24bcc24b2c899163ce1665a64859e633d961e62462b198da144f8489d509859e6fd5088108dcc50230c544dd13409294dd1330c2440bf55b35)
(k 6 10 0x3f4ad1126288122b2356842a0e36a320e1f4c5285aa0b1284c6853f6163f4245ea8ad6c58a2a7ea0e364542850a62c1c5098ad53f626ab14d41e323d53948844942852b62a285fafb)))))))
(br 92
(br 124
(br 101
(k 6 10 0x464509324551b2d25a3f5158cb3c85a2642e5a266c52270b8484bccc31667190814b8812247d2349539cddfa2167ecee2aab)
(k 7 11 0x10911f158888d3149183846846cc54162c2477c55aaab1073546289531622234c56ac248c9195185092327282ef6ac543566e28ebe4dea612e8acde76fd55c4c4695612a3ac44918c696c951e5692d041cb60eab6a888a3cad15689b561248d1124cad12223d56d58a90f17a8aafcb312a6a8630c693a2a6d47aadfb0b))
(br 119
(k 7 11 0xb30b3454c6cb11b5985862a3cbed469f08f2b4d58584e54648d5a9109ca049551885a455b151319dbf5f69311b1fa73a994609196c4462bf4d589889a368f12d8992d8da8ccb13b49df613139d4e3644462cc626fd448fd236d50817eb2d2e23625e22912222724bc4522d591812d36d86232313906db0c4646a3216cb131899318582c4db4991b562aab)
(br 134
(k 7 12 0xab146839e656a4c829051072ac2c49a34c54bc4411a8b27d2620b532351955905465e60ab3e8ad4995455a5449849917197989959c161632c8da32f3628976ace433df61aaab3ee4e1ab133eccb17ef346836aac55b2cad17ed585828d5667c6cb199656c2c568da46d464e4ad48bce331519e18aab658c50ad8a98a99c65e709)
(k 7 11 0xcb1961e633d96758c8998591b0919e6591f1971979887a0a9985bf47e8f222249bf5f61632322a84a230b216fd5596646491a0a3146d8cc248cbf5e64445590525cfb08f41e16ab88859954c54b632910ad85845c65e641c8cbcd57092523ecab8c8972ad2918b19488fb2ac55926971e6b388bf6a6bd))))
(br 88
(br 101
(k 7 12 0x23e63053ec82bcc8a862cb43bc4d12ab13925477266160f298c860a0ee26252c84c68ac2c6288f4294a4bd333bbce3210b21244989b49ca130710a4692b1555c34445154b48ac661613c6310b4288962d4c54e172d18a42a2b1955be482890a2b052c6a9c64c63e41aa6d989f2119b1d1e2a8328d56ef)
(br 94
(br 85
(k 7 10 0x48c2463262c4c246a649448bbe4624627110f94a9133bd128c93312d44c4c96c8d8a49c7cc2c84b149292d89c660e1de62a24244fa44c66368507a902233153e98d222123be32652127c87d24632634283bc2c91a26c52468d92392bbcf28f10b86a4a22709628629e48525b1310a90c9632f3)
(k 6 9 0x4b97f1121a8ca14435de9910a22aef3ca3c77a4243477a3e32fb17e4c83d4c531a451e11f1511f217da6c224f621a9b08f3d8914dc652e18b4554c84885909198ac357ef3))
(br 98
(k 7 14 0x11248c844fa14869f23e51e247216aa6c7da4641490a1afb4fa8c869de7c81de4fc4d127c83ca268946636851127c9253ca3c8c8f2368ef27d127ca8c0f591bbcf2d590891a267785fc4df3110f989c1c44d3e48d074ab5612ab0bf8c8bf46612f3)
(k 6 9 0x42c4551eab049a3cd52ae164dbcc7d92145484a2b13558931198398d150951dc82a326347c86162349d90999a6c0da2168f0590c2c8fa671979c341268f8592508f8a9f44c9b42166147a5556f9))))
(br 94
(br 124
(k 6 8 0x21a934b847a4d7f0b0995facc4287b2668f12a515df2318a90c4e2211988a43137e907435250fa44c642262649477a26467b12599a264652591a3d22ab)
(k 7 9 0x46d3e5facc2427eafcf6236974fbcc48536778a9a5f197ebec3f4429e5f644cf31227e94596acc9b919a9848c661a934b8f321a853f57f0b0bf48d6621a8cc85e648c22d1e22cb39bafc51505568818c9117aa5e161e43d477a3e16435e6971fa466462a7078987d119a9a249579aad2309))
(br 98
(br 124
(k 7 11 0x33c285ab0b119858fd2859ecb10a4859623c7b41c99b2c83a33137e9072422aa47c8c91885a0a6f1384c4444e1211342d04a9c6642cb03b89f1999941486161450f09bc26235546442d0626fd4491310b110da44d0acb21e85a26494f2d508f28c6d2268588844e6e8565c249d9092a66f137a9a766d232225199ba16264852549c3d9b428a1e4266e8585bf542ab)
(k 7 13 0xcf1e69f0f38490b27c7eaac44d5709778cb354415f69f07b7d88d9aa8b20596cf0651cd1232cc22271132d1b1cd5d1238890b54dfb27369251273d94afd354f232d1b44c46ccb8ccc4cf1ab2342aae42a1))
(k 7 9 0x10b3cd1124622c7b859e7210b4c4d2355a844252a5084c95a509ec909153f542ab89844c9b278ad3da6418cf27ea8616f9086aad3212a44c83a172d4caadf22accf25a45556ef0fd99a0e8a8cf13731bf62645499aa72d85be542cb)))))))
(br 104
(br 138
(br 97
(br 125
(k 6 9 0x1727f43ca3a76bf089d7cfe1128ca94955f9dc2e6322e5fa1ab13254b93fcfc172fdb0a6a1fc635445f42a7c286522be3ca4c368f3115c84990eb90879695a79285aaef)
(k 7 12 0x972526aa84c92fc3f44d5aa7ed7d924a61e1735f5fa2c18c8fbf59218d7f5b06aa85de4a4d54dc8c6794215a50d261e24aa55f81fd5b4964856cd45fa6e5224abf3261a13697136a11362148926d4abf0635095ac96a864c7c31afc43cbf325167f2929891f10e8b8791f64bf5733b047e4e4d8c97e9b52f1b))
(br 89
(k 6 10 0x10d2e4a50f6c946c1053ea5a972fe5625e838da7c23685648b115ac92572946e6a46e32284bf4dc8c32494a865628636cf)
(k 7 12 0x21c932469f2563f676cf1264fbec6793f1b21a21f3b6a80be631fe76d57d81ea7120d0a9f8dac41f5aa3546aced260f67d3559e13b4999e4fca52a33c949f33b2324a4d51133b499274653efb52afc1fc64bf6763bc0d2b13f8d57ecedf648c8ca4664a0b1b1279192388bed3e2fc8b17f3b0659fabe488f23189f0bf5f294ad388790f3490f35f778bb88f589c41e5627f2ee1e5aafd9dbed26b9)))
(br 126
(br 92
(k 6 9 0x6acec44d116abec95919325058d9f69f2762233b7da4c41e1e23ed5648955f91109596c1c6a92b317d889cb50543c88c6c489268883fcfc639dbed2ec304bcc43c92798c460a09395a5e32f3)
(k 7 10 0xcf89d151b1e6236cf1929f56b141124cb546abed3e21496b559e32495a3c10b4195b55e6bf12b4f91117e64a159e32519798c913264a7c25d3221592f308564b3e36b31277d847e770f324fb4087dab44ba1e7d9e450c64c98d8a113b7cc3c8f8679e4f989afc1ecf989b25aac3))
(br 66
(br 156
(k 7 12 0x21e8ccbc87a1acf2228c911143958814dc3e8b231415fa3226e1e22287d14d59183156d6aafd071ea14ef56ac3c87c3676c317e8c84d98abf466221065fc661af31de83859d8a7a9df11918f31069f09748d32c512ec38c83d646994ecc3166cf87867c3d931b1922467792d4fc6cd503dcbeb221e770d5890d4643d8c56ac8c8c91991a7d7e44431622d513f1b1124ece30d3bd86fb)
(br 144
(k 7 11 0x8daccc30939370d3554abf0d546d8630d8a11b7d8d591b15627912661962478c32fcc586877ac462b0e3689067c4d2343c8dbed8a46c9b598fb3cc18a7b89b557e990fb17ef38681ed324facc629de20c96a5d3e919e6b12465092ec38dc647d85fc4de64789397e27c3dafd8b136a9131fd191136193e67b1636c9)
(k 7 14 0x4149921e61be482b24899e633c4c9f264c8c88b0c5f91162bceb64d86497f233ce567d883a228cbcd1e192c33e4629de314ef7dc44629795f8bf67c4daa2c431622c307b27d6259a6427cf311acf598469a4796189f1f6c33cccf62d644f94d7984ca7cf3598f30c54bd35871909a7a8f323282a7ccf59b26372d)))
(br 72
(br 156
(k 6 10 0x46c6287aa36b346c8c49c64c90c33ce3e23eb311f61b5461b15930d08f88d26deb23598b36791b4b47ca0e86ced870f09f1aa935c90f3bd86fb)
(k 7 11 0x11322633e3679c6461973053244388dacd9e26d1b4ed870f17209f3be5b2948586fb24a86a0a7c887cacfbb7847e367db0cb390877ae42353e67ace5a7318a3cd7221ac914247e77050d5509932124a6aa36838b946e0b2d25afb61c9c1de9313e415df1f5c89f59883a1a6aa4b3b1274d67649e364dc7d866286ab14b31aac39083cd079491f43ccf27e366ab0cb30954f9266aae65a97))
(br 144
(k 7 10 0x4c90e61b144a98a43cf324e62c4daabf1aa20a899f67b2366ac8c0e6890c6978db0d8ab107da46875889d905799fcc56484a98a82c6c91b55861aac33259ead10e246930996ab3c959368cbcd7e3cca55985f93164a548da8494a721ed2ea56188c9924ec62cbdf70d10f3ecc99c8978c99d8a723e7b61b152f1b355626d)
(k 6 8 0x12f4cc6cf3046b1636c308d2668a33c7dc45136aafc43d8a4784158679b163644daab1064a5526192954f86541464a558641562445aab9))))))
(br 100
(br 89
(br 126
(k 7 12 0x12d47c8510a44d9ecb11a4b44adfe8dc7d121e6913288d33d963fc891950b192361030f46cf611b4ace646d2e754546590e5251b23b133da15fe44c8a902215ff2b08525e7b1b79a8427ea6409fe7988110f95bfd0a10aff236215ff212063e2260f630cae92ff3cd4210e46902cf65ab4b9)
(br 66
(k 7 13 0xf532c978e265cac65c4c7992b389962b62612aa49ecf321e424a499f0f9a949a1caccb09f84c4c7989f8999719a9a04524f5139a4c664645913254f51398289584d0c28642a48f34e41a673493892d89c665665bfc4867a48e627a86332d21a1887cf53113ef59a8cb0194c7217fc4e331b)
(br 72
(k 7 10 0x33c33e366592e1e70d8a867a46f59ca544ba2a33c4ba2b314a8f332e1a711132e65a3991b4b91b1e65d1fe8690d8d9c62a3fccf65c647f9e68f915328ff33d9623679ce49c9fecb8688dcd4734554233c8a9749925a48cff33d35a1ce5ea8d)
(k 7 12 0x284284cb3fa549ca423d50227279cc55138834a625cbcd42284cb5883fd1b32e32868b17a90d285e68d25267822cae40d25e6ad30c546791912af515a7a9735b9192d7985ca2b433d45ccb4a192f3cd2e284b912f8f942718a8f5256726d1422857243450cbef52527fa851a1e6bf08d94d0d5a6195820e86ff33d9709))))
(br 124
(br 101
(k 7 12 0x4258a8ce0c86a33332322b4b98ad0c6a88fbf48fc557286cec9792e930d58990d464fe0b945d7c4aaa6978fb0c48515087424fd2158b2b22a45633432d91f22b1922b3b41bfc40b3c48431642fd464254914b91942a2b359f91912b1f0956286d8cb3e6644d153148ea6a8a90a838aa9b4638fbf6761fa8718a8f0857e8439cc3ba158aff2aa31897629158cb3e56ab)
(br 137
(k 7 11 0x4244edff152a65c8a124e62a155707098c9c85284ad3164212a5ca3f27216122e4ad1425c98c8d8ab5423eab4485650b216284cd354eea2ab0792328555c8423b495850a8156889204915c86a8bf45b0c45a56ff12e569733b045984ca244ea51555314da1093bc3c43bfc8f42aad42fd)
(k 7 11 0x49cc54645c8555685f93f274a98a43c8f27d0b0722a9388fc258ad510d3fd0f2127eae5164347ec650f3fc49c43b15aa15a509c440922b97ec7d5623e83d6c628bf27e0e212c56aaae460c59c8d58a8559aaa12b4b97ec7c7e856942fd43cbf558fd5cc1c8ac3676c3)))
(br 134
(br 138
(k 6 9 0x1314851f227092c42247155857cc6655886d2452a56cd43ccab30d2223622de66156c64488679e681568fb1398fcec24d022328195bcd7e13949cec49bcd628d)
(k 7 10 0x7a897c9cc565cc4254890899d8b92ac9daa4689da1c9f11b0ef3b8fb0c8fbcc47e7647d86cb62ce47da5e18667a559615a58b2daa8c858cec30cb19d848ac65efb095368c348c7c6788730d222c4dacb62c841b44aa5e3e255ea49e2612f3525719799132722ae4e6d41c2b52657d560fe9561a5c56b3d9709))
(br 144
(br 74
(k 7 10 0x2267dafc10b1b35626ab14d584d546d563557f31048e26d55f9492a731226d54e5561e6ab1e68ad24ab270f34acfb5f815c6540a1446e3e659e55a7f0d56192b25dfe01ee628589b557e0978f9e48d9aa7f91b35626849b432e12879f63551b89a1556c5)
(k 7 10 0x8a8ab42a243685f33cbf42a84184fe1e4aa2266598482a25fa1547f8ff2ac4ccb0f65f4283fdfa32d2b3ccff491ff198aab43550e6185088f1b48942c4d5667b1455846636b11faab44858442c66261ab13a49547f5687ecb51f0fb3ba647da26910ab9194995a367d855bf42fb5444a329899f1b89a158a9f))
(br 79
(br 149
(k 7 11 0xf51153f5aa8907ad45224552d389154b50993a544a87142b144493945498c252a2650910938a158abf20a559aa11e5f8c85f355ea4b51944c912270962ac4829498c8829f73115191d242ae93198a913849497eab48a8ad25526122fd0dac52565a48e3eb9)
(k 6 10 0x1570703165b0735557230c52127eab45697ed53d87ea2abf4584a98b2d0ad8ab54fd55c4c8c858c665a2ac8a9faad8f905156917ac6c8a9193f44ac569223707245eafb))
(k 7 12 0x49c93a443d52731556226bf0cf2fd073fd8aab98a1419e5f956854a52d83a1e0d22adea98a145598a9182ce450922988f3948f35f9722633555c542b4b9316467f850ae450afc5fb15e61966a98ca99ab270e61ec574293932d2e6ab155709))))))
(br 92
(br 126
(br 124
(k 7 11 0xca8765a76c30876591f42656972264184393e49a5e5630d971913b4382862b3b498455164bced870f13e15195bfd2653586bf0918f89f061329231f8c8a1879fe3fc50a3f0f9d91f45447ea719959151849d93d4563f0f46626ab)
(k 7 12 0x41662a5264f321e5f9f69326284884984ae8e8bf43daaab0612446d2063215379cc48a98b19103053ee922630512e5597f198f848a5cab5354712e55d4e5a9f0a17f9e63cd4a4ac4ad2f19237054facc8d9117d926111091a9cb636973ed3e1198a91965a8422b294c6ee1b481b0bed860a9cb62257d470da48d4e631323298c6c8caa28794232ca1a3cad56ef))
(br 132
(br 101
(k 6 8 0x4151914220aef4ba4c8c9f295bfc44a2a4a8586868cbbd424bb0c479fe4147fd058a4ad198692b7c8771f29721ddeab)
(k 7 12 0x3ccc31425f88797ec3899e68b18a8ca267986ac4c4c5aa282a4a7e0f2322250493c46264448f8eed591b15f249c506a697455deab2468788cbcd1f4b4799194155a6aa4d2e3cd7e3cd4227c4b89f8abcc6a89f79c9c25daa1aa9596847d0f4bb544b8da4ace4f33b887c1d42c53bd572b))
(br 138
(br 119
(k 7 11 0x1424bb2c4bc6c93096c6d2e7da7cb0a3e0791b5f711285622228fa92972c22c622fb4f81623ad248a23b39445024abed27230cb5089520465a226d2726592388911589e4205aaa17db0ca394d938d5959412c236cc6268d8525023692b39050d85f2a4b545886da493f8fc4646ab)
(k 7 13 0x5fd0d271f682cc447d4a4084b956568ea79986922471f36c6427cfe9512b918a1a18b114995a7e32b313b7d858bee4e3ec8fc6c8d8bf95bce330d25619648e5661a84bfa185fb0c58889d063eab9382c54191aac508bf47e46979572b10655b2e32f9))
(br 72
(k 7 11 0x414b320a62c34354cb1ab1f94855c7c1b557271f61b6469788bbc446463be1ef92324a9195991130cd51f627d8612f1155a55de4650f0ef559cd2712b8ca5df32d0c50da8298b199590511b3ce231910e6191f4fb161a4648dc8c439870f4140db1158898c453e435260db11918889b488c8d86fb2568d91f1631191aaddf39)
(k 5 10 0x1270ea52963192549c92e24cab226c30d589a0a88a7c50a6230e226d22295bb9194c63eef)))))
(br 88
(br 101
(k 7 11 0x30c872be630877facc3be36454833e61a499861434acb641be441acdff190ff20cee1e43ca944654a6d9094324cc37794346c83106ff59c149d92f2773f9ca2a4543c91a466432f499196193921a0f30d90a4c8ab0ddefb0ff8a88cbfcda47c9a9ff2b0c23fc8f42a2b197c8a398c4acda8723623315959dddeab)
(br 98
(k 7 11 0x798dc850943c1b4c390c1441c648c9194282acf33b2322b2a4cecf32f90bec30e1e18c7723cff91889c3c214da2149c9f4ef2355be421b217d888c6cd5918fb6186d3e44b9233b8fb4143bc8cdb2142556ef05294d42c66364b44865a113a6cb6331b4b84be1b1126a6acb497a1b217d9192243e9f22647d3088344cdb09151849391f5f27da8244d493e490c963252484a6289a92492432596a15569f)
(k 7 9 0x2acfb4293f8ac6455c24558ab90a1222a611e49105f1fdf655a1632771362769b4b89b3fd424b4338eeff2270f12548d1342c6556f921a4e5f606d88c4c36c8c45485898494f53ec5488a7285919dd56ef)))
(br 98
(br 124
(br 80
(k 7 10 0x3fc87a46d533c6ab0c3563e92891c44da48d1943d0aab065bfcd5618a08858ecfc2fe6290d4ca09414650fa9cac33a1e479417f90f3311d87ced56fd19e196ff6188732d2b0fd3090a8797f1311f42a0e5fc8d5709)
(k 7 13 0x4bb0c7e90988824ed589c2586bf089d049cc8e127e852613233b91f43d1921f3b09dbf44791f4fb5683130a0c25ab234290f4cc485194281fad6a98aa47d5342d06131324247d1384c8e2247c428c71326654e431965aac558cb8c88506aa7d0a0f3213baae4699))
(k 7 11 0x67aac21495558c30da0eec350642ab7781ee5a3ed1b7eaac8d848cf6851f691a7d57210bf7d9230d4cc4448d2a242d521af35f87722c4b511899961de4695111899113d42a9c444e232191a7d5649c8525d221fe44d2324e428bf39cad569511355bbd4309))
(k 7 13 0x2b44aa5c246ef44aadf222c4851589a6696a1e225157d8ab91bbc909fa47e2a485153bcfd8991f96845556ef9188ac4c89bf4ef87be542c32627a93195a1a3cd239083f9fa4d9254cd2b44d172150849543154ac8a95a4c943231159d95a49cfd455124853249c1fcf31512b22dfe22d8627f5f12130d4d56fd50c4df2bf)))))))))))
(br 126
(br 93
(br 104
(br 125
(br 103
(br 84
(k 6 10 0x87a1c23cad9ba372126a8c89da08d596c4c3a9aa13d564e63ecb44995e1de5b354aaac4bc99c4485458a0a153a156952165abf23a8b84ac75161dd3a8d83b93a47a144786b5ca26d52565a8d)
(br 92
(k 6 8 0x6a92a56c4444d17a8891969374cd1645477c4d174ea4c8baa61033597a0a4748bd4c20e5e23b5724465a9cd52aaf)
(k 7 11 0xaf15e5688ba4caf4e9449aa2a09328c55174e9646a89115342a555e15f370854a905254e71b569a448877c6d5a17f554543b926d54ec648ba6a328654291145c8bc6cd22151a12b1107d8992aaf0ab4a889bbd1732a4e3a23d3344c2f53a8313a3bcca9397889abcbd113579d42bc41cb6265f9359099417f2d8ba362fe268512d3291dab889cc5215ea56a623289a4daa99)))
(br 131
(br 164
(k 7 10 0x284a90a910e99978b1a662e61d144c90e0998ecbd174989a90b2f61a74455522634349c2857f2b21854c7451a0a234995fd166aab1860db0b5790522e9549ae4a59354b496c75174a847906a99788724c24aad7ed5)
(k 7 11 0x46c4988f3556e4bd864b50e21e5fcb4af55aa48d933310932be8a08742b0c4be568ba4d3a4b4bf22eaf55ce43556e5590561a5e52d392c72d8bc64439561a58610b5fa5e8b2632b25b1749885aad5eb9))
(br 75
(k 6 8 0x9d2e44b546d509d4c972265111726ac669e172a39ca4c256a6ab0d24bd722388ca8c8ca745450f51ae69e43c5ccb44bd0f43a7672c3)
(br 138
(k 7 10 0x13a54a1c11ea185af42fcb234913548bf415722a4a8ae62e9314223d1b354d223c52506d554adc5f85093a48d04d58c822cfa4a922932bd721164ac44930fa85941524758ea84508a22542e9f68217c671445d85abd52ab04ecac4ec9ebe11d95d2c4ad3b21a79354ac95a761e51c5597255172670ab509265ea75dec3)
(k 7 11 0x89a5f1125e4653a17e75195325cd5446cd214232cdcab25f1b4c8c35ca5412a5fcb61622c3f97f531de261569588b54408995590b30c2bca9a3e169939c144284cc2d2a465116a82563a13abf6aaac5c8af23d330b0a1276568db0ce65f)))))
(br 137
(br 57
(br 85
(br 124
(k 6 9 0x8d1314ea847f89d19cafaf931ab867a74492464f410cf13aefa99253562e7f895a876f55c4c9225fc9cdf1908ea75425e95f0f)
(k 7 10 0x62a84629ab3128e7fc543ba2f0733c2053a20b3145542454cf489bc17d071aacf4987b0ef989b54220e678f73557a641ec5fc1e5a117074986f888992555e0d54c9226f09557a5b3567ae40951d4bf4150a5a45d5e2168ea42a1464778951f4ef418a91912b411268d04a9f682254d548cb59ea9))
(br 95
(k 4 4 0x10e9d13a8ba4c54898a4d3acf)
(br 80
(k 6 10 0x99234f915e7b02bd661bcaf98cdd330b07b1675322c4f6329b99d32ff0fe77837d5c9d0a4d8d57829312928ca6305a58abcc66e677fa4c3e69a3bd0f8d89887b82d2d1b7f825a996289f314566eb7)
(k 7 9 0x2bc9d4b59f531aa2f5fe244995b89d6785ebfc4cadc4c93acfa9c6428d9e5b90b4c81a4b956a4c33d5a9107b25a57c2e622bc7b15f0b59a64df051173bd0a13af92ccde15759a15fe2b442a64b3828f91327cbfe1e10f4ed249aa2e2e442a64a9a9cb59e8d))))
(br 46
(br 130
(k 5 7 0x4994e5194269166889373fe629912688857d24559eccf4a90733cb32451ab9)
(k 7 12 0x9d2be6a9ebe44c93b4912a3e5223e53b4112a4e8cf5c9332d282276923543ba767626566275f22929d172a4cb59e8d04ed244ebe61e2a4a4a62999ba840fb495083ba54911f6820ef0f077a0abe0e4b59e25a46b3d3215ecf43c8384a9ec9167cb572ab09523499284ce046943494cbfcd52ad16264d515222d32ab5789abe446943491574110e1724ccdc46d5d2667cc53a2aca9b3c6a93267cc65abf))
(br 178
(br 24
(k 7 12 0x4694319119568bf2355208d2f517193e542ff067aa43d90ef911a99878930f630c93429328320e1dd9e8d8c849b3c995fa7424c994e8b307ba5b3d1a33c995f8498b34c9f48d82ae44bcff25b0f5988ccb59e1f29d24245d2f51e3296a657ed513a5091533d22274913787d2329119e8d5c846b3d5226b071aacf4c8992329a8658ea748ca45f2ab)
(br 35
(k 7 13 0x5ba841ed6667a642354e1ec3491a67508b719d52ff122245f21b4554c8cf54aac2bd2d4c90f0daab23552d517e8ca5a132af233510bf55a2cfa25aa895433ea25499c83a2d1ab9132264a19ba1e2a45592d5fa664207767aa6820ee6510ebf09921e6a8ec3df22cc5590e498f64cbe4a39fe8bc1c1149941838d2cf61eceecf09319cde33cff3dc54acada24cfad50ef498bf8b82ca4c8d7fa16329d)
(br 95
(k 5 8 0x2cd5e9911a2ad4261045b55328519ea910733ca93e55633caf4c9269d)
(k 7 12 0x244a910a96a644c91d7ca745c8915e98a264a96a84cb54ff4290716fa5b3c49c543eb544998651a153b1915a0cf9b9ff19489720a8955666f4cc145c93a0d5ab9bd051ab0f5991919c6a9732d0931de329d67a344996e4c937264f9464854089320a4997a8b7f8a6a0e8ac64f94ea844c93a4889d244b90fa36aa62a2660e11a48ae446aa42aa659e1426d1842866a4ad338c871a0a74a086f8ca45f2ab))))
(br 35
(br 189
(k 7 11 0x2bccf15e67a643d85fc5d0b4c8ef2fd263bd0f6184d5f21ee930f46449afd9e9d22e859052fd2643d8607b4b97e9d0f69567883b0c5fa4c9692d0ca9d9db3d1ab908ba6eafa7496a359e30c8a9f22ccf946cec57a5acf8784ec5c4eb3d7ed501ed5759a14934686722c5ea752e55caba4d7e1ec3d926670ce1bc6d4c8993da2d42ff)
(br 92
(k 6 9 0x5592661a5c55927150913d932cf07b6790e4c8bf49a742ad0f22cfad519e4b66a24e8b46c67cb5aa22e0a8d)
(k 7 13 0x468ab4888393b0ee77d7c309222cd4d9f25187152a6af9fe678c22cb553b1914249421cb25512650c753a43cff282a5a2a9aaacd548be46785799f3732855050a2cf619c8b4651a465f2857f8579541f542579b5560bd32cd457c94235fe67a153a43c96afc96a4caf6aa64678bf10a8d0cea17f846b3cc34e83ad04a0c543e87746b3d5619e8d15e67aadaaa9)))
(k 7 12 0x2e41f5665ca641de9330ccf07b618f92659f0f4e8c333c67c5426a9d2559e4cc3c5792b055ca0c2e4ff928599bc96b3daa132ff2e60a3fcb91fea48f92ce768b2746a8d55989d282d567cb61e8d0f630d3a24c7b0ce37a2dfea113a45c43c2c28516ff1fe2bd2d6a9ed323fc4cb54266629d032a75f2b9498992a496a759ebf)))))
(br 133
(br 95
(k 7 12 0x951f2a10a24c4b27ca744eae45c898be53ad52225793a0aa98a542aa629d12798a85f220e1b51e3da548d5c89695f0754aac15e50936631fe95a4c4995e4b50a5f14288a5a579ee622e4a14b49325b25296254653565b317c84ea4ca11276aa0aaf0da24d3a2746d5c9494c5ab2d8384ac6549a7443d0a50bfc4995543d5e96b556699)
(br 130
(k 6 8 0x15f3141c15e932e931263373985097498a0e7347d2446d6683857cdcab26e2bd370bf27a99ce629914b4b60e8a88b11e4acb493abe62b9)
(k 7 11 0x2544c84c9bc774686aa350eb310e1868b2752af91fe11b4ccc66e2cd31908af18443039d060ea911b10a0e74b36cde6283a644b4c248be52aa122a988f91262a6821aab92a65a8f126ff1f30f43915504184915c9532d12610e824c53d96ce498a2a4f682ff09996a4e1b4739ba2a4c5f22e72d83abc25a737cc3d2aab)))
(br 141
(k 7 11 0x9930c51b3c8398645d2f25f212424c65f374ca8450a2211a8eaa6ef96877d04cf0af1dca3a0c1d5208e8f69577cb572ab17a67851aacb312d46b3d522a53b27b174be0208d6a8d597acccf88c3c8389712b7facd074c973051075b9863bd536784cc14bd7f85ebfc25cc617aff33d6610a5ebfcb7419ac619075b99ea3a78ff33cab0a17fc8443d6e5599ea312b7fc14e719)
(br 149
(br 135
(k 7 14 0x99855cb547391119783993a7fa34bf285113d9055e84b672a8a64a908d88ae5aab30c34ed2f9c84ecbcb725e82b0c147459aa0aaba493b5cc1c8c89d519724e6231514612ad52b68d4297a2ac8722242b5450afd16122a112abd4e8c3048a56eaa32fc4a94542899254856acf65af9)
(k 7 11 0x57d1e9525c51854a8e5aab292157495cc143562e274b945d262e4549451f51da48617ca8449d325ca4d56bf12d45ca4c5445d46f95092113a4692ea38c84b6233d13122ef996a8c8c9118ac855612d5095a9330c25e2290a629922a2ae631912d3d92e559864c448c5526b982bbc55917132a110745846973074ea4d7e1638bd244cc860a41449afc41526b913aa5cc417e93a5be632ff))
(br 153
(br 135
(k 7 11 0xff2022acd58ccecbd16e4459e30cab12a5fb3ce233d661dcbd4448c88d2ae0f3b43a2c2dc54972c326a9daae0e0992a5aa87598558e6991aa55aa44cae59e1dea34f48f2e4d512aab7ccb46a89512aa15b895678bf2544acdd56af13b2f50e464ef08b9d97b0710ef96191527707232f9558ac9734912da0846ce5599a841ced2f157412369222ca4ab32d7cc1c3b97e51c659e9d)
(k 7 12 0x42a8df28a8a367c64a48999088b2851545d561428acc57eff0ff33d521574712e55be4274b94bcbc55c5e5a3fc7faac1a52f96b3c2ae722ad525cc541429da48afaaa5b175f8117b7a744eb550611ad52e52e55a1c126cf4e90aa3156678d58bafe3307))
(k 6 8 0x119414cf05ca5c67aae5a4bca38c88ca3c47ae60b0723a54cd58c88ca7af93be5a15ab91153e686ab2327ca0e714592f25e8b40445aa7193bd3b0f)))))))
(br 92
(br 124
(br 135
(br 137
(k 6 10 0x4aaac4eb3c4aca9a5f513888d4092faba4c40922127614e89323424e3a296324691ea33b27624e5e46522af15e2ad2f8484acec4ab0d3aa1)
(k 7 13 0xa34998733116293291232d99c1c4589693aa314357d164ea1e671908d55a762fc2fec29d11b090c528a323292a5185693a8b12a615fd45264f4bf1aa2ad2a9196818695969741ce7aab2124267a8d028a4c872ad2a2ad1a52932bf88821a548b0499758a0f65d18655932734ac245f92a0f69561a75432b))
(br 95
(k 7 12 0x116ab22e931568bcb4519422335152c45cc32d49bfc4399e2548d5588bcac2cb179595797d44aa897d56af314995e254a513a931532bc8b36aad424bc52c66231312f5784ac4ea2544a14c6c644d3125e93a4a13a4a91a8b98a4c1fc8b1ee2627526a1a58294c625d26a144454e4ea1cc65b0b)
(br 140
(br 137
(k 7 11 0xabcec9888d25cab958ab0c324c874b95110e8b2bd57579d8afb0c8715eab11a4eb3e67610a18b8ab7788ad443b9269d67865cac49997317fd2c3154245449b551a2949d21c8892657aac4ea84509326a8994e8c6ca29492a744c922ab14a4ea848b99e0cea5495159da348e44446abc328ab62a84e6142ff15e50c5d966f)
(k 6 8 0x22a8d294618ab95a8c2af3b1164eccc20e7629432b565a33d974b43c1c468832cd0e20d464b42854665d2e56ff))
(k 6 9 0x55cac25657110a355c5c8b855c5c52d4a25cab4ac7656ff12a928a14c67a2beb392e55a56570b0e22749514643a94c225522296a312239a555628c42cc2528a598531499315588f61a554307))))
(br 119
(br 130
(br 136
(k 6 9 0x22e294a6c3d873b15a8ba5efb2c630eae07b48a565a29437d8e5e4c4cf93c4c1166f0927b528529bc971638ac5c1226f458a5b1cbd262948d2127b558a69eca6a93150de5aa95872b)
(k 7 10 0x89a7624ec624c59b2d1657c6459497c4d26579970921e24cb333e12454cf8ca44256918a8b0c4d2b8483091a42459d2cfb4920632a10cf24c97c65f63fc4268696aac97a4c4891a4a87b11a7317447ad54257d494eb0e56234652928b09d11650a3692771864991aa48934c96433ce613b574b4f62bcee95276235260f6ab57a062731))
(br 137
(k 7 13 0x284afa5e970b58bacc96b3c9d9566788b292776180ee959d96ac314a499425abfc4a8775ab3c294da4aaae5a25ac32accf7dcc44a94a4b86d2555633c5599e955a85acc4ad7dc4433c8a2ac9db3cda16667d950215667d1d2f8a854a3449916ab284584e29893b8886d5091d4a22e6f264c30814baac47891234ee444a8a373b40b3d6b19)
(br 81
(k 6 9 0x142ff09531487cad427b12e5aa948ca1e4bdf6931158ca1e2056a10315295f6c322e4b64e21e8c96347623512630923a2642fa54973dcb6564443da8636ab)
(k 7 13 0x4696a65a944b91b5ab3c08b1ba9aac88a3287b0c8a94a4ccb34b8c37d8b3166cf11ec35a91128425d2667bec4459eb52ecbc65888b3c7f9963d859d3d2b4c926a1236ab9b84c5fea528645d667b24cc311167ad4970399ee364c656ab96880942932ac4794d4acf6c38787f19698a02652232b19688ab5f695))))
(br 139
(br 136
(k 7 14 0x2bcb34642943dad4d59e8cf97c6c2852a2656a12f1ed268b8a81bd1654a4c5aa8d4a0ba7b27a1747382a342ead46a86d97899829bd672b26e968a118aab5797e142549166f16a7f11705464bf12a54cb54a1fc95a666f1aaaf598bf26eb50b5a8c6449d2f48c144acb59f131428790f459052fe2a17e4a9a4d54bd9efb)
(br 128
(k 7 10 0x6540c64bf19efb119898b3519072957ea10cf3ec6794d629ab19898fb4a87b5fabc255515088399e775a84cc67d2cb589a06324d4d5254a7a3222d1b9ea94cf0a11743bad67a8cace1f3b0b3106379b41be26818c9f6cb)
(br 140
(k 7 12 0x142bf32c2d522314b5415431320a65905314d52f6546deb589a04575055095222d511dc5aa8421e9622cdecb40a944994218df6226ff2fe962ac872fe662d4a535552415134cc35667090afa9e6523526979ff4b40c1c38922245521f70512665a1257c4d02cf13343d4b1bd4a2a4a36a85287146c4d054984cdab134155e27440906204dea515e37a359606740a94a32c61bd2fa5c1542b3)
(k 7 11 0x59cae1e8d059c3e56b52a24551afb04ec3e562fd0717ea57da8441c2452acf7dabc284ab2fe6633d077dcb45a8a52a6a5b3df6cb2c22aca12d67a5f81bdff0512650c3c9795f1359848ad4a916a82a059e204a132c24c7b50afc1ecab4894750cb60f09))))
(br 89
(br 127
(k 6 9 0x4cd2b10e89897cad13878388ca4bd5737c4e321531bcf72b82a4c4693744c43cad6a25654e368182b2c898cb4a92b32e0a46c37c644149596cc489a0b495292b2360df2b96cc51920a4ac2532a1)
(br 133
(k 6 10 0x95294898af4aa642652a0de99254afa1d2e97cb44ac65c4cde132a14465eb501f9ec994a82d6232b43c3c95857c1c2136f5092657cbe6305)
(br 135
(k 7 9 0x77404a14442d65612a7312ab55095e99084cae2208d95b542344bb5657119da1c1ed2a466262227b8289521d0510e37cac44551426573925680a225d97a4c92a7a8492d8092f08d274b516b093dc4e92cf)
(k 7 10 0x24ccb0b7c65267f2bc4465696888a1c969bd6a126a12c7312571182893126414a513238ad4d5a49be332f20a1264e9eccb4be32cf046c15265794b2bc82a5a8724e5e14a812349688cccc2566313a4ad4a1a968dc159f07))))
(br 84
(k 7 11 0x6199efb0bf468876a90f1472d61c1c186a183c2442d5643d8611a5ac4d9f0114230c9d878c38c8bf88855986a112624ca161c3c30cab5a8c312a46986a3aae5a43cc32ad4309838bf3ed0f234b5089a4ec319037ad6267d97e0539ea2d1b87c454b2b)
(br 136
(k 6 10 0x1fc4bcbc3d956bf25e166a2848b52ac97969092aa96954b55fc2c5f8bf2cbec294ab2d4976190b22a12e16b77289ee9ac3218234aa93142c32ca130f)
(br 152
(k 7 12 0x3fcaf8ab898898ff5f8587b2d461a26970f6ab7fcb4978c3126619568f2c6ab92f2f8992f49c0f647a84cb8484b9568f96dbe1632c3dcb5ff050c312d47c2e0a97bec416161fe859549d216614984cc2e5a22693226ab0f6ff2a20fe99849514269216a9996c2d42bf)
(k 6 9 0x1871519650a36ff09d5089d25e489436346e0b0704eb0e761051960e61498ab24c23c7ba693ac350c3c4b556618932ac9792f30d430f1fea3cb60f09))))))))
(br 84
(br 90
(br 132
(k 6 9 0x3fd11354356925e8a12f5fe524ad237010e63a88334a856e4ac4794143d2b492f556555490a15261f2b61c1c282a9a3d1b8084dd5589c455acf)
(br 128
(k 6 9 0x458ab8ecd48dc5c268438df1b42acc25a910774ac75f615654d1f2d8982cdde8b87790a443b90a214469dd2b1d8db3c214bd8d81aa04ab11754e52a0c6ce2a5)
(br 140
(k 7 12 0x2cc9d93388b3c99869a4c1c7f8ff77a0e5991730cab3fc7f9df3b52d8c7d8d52ae26779fe529173fd660d599c5e0e17f333ed9e8b077942ff5982ae6689c5e0e67cb46792f2947face564bca52cc35946cf77841bfcb30e2488d25eb3e431b)
(k 6 10 0x50c4d373ec628c526ead208cf3494b632925698a50a2c44d9e5098b2d0912ae9d9a49dab59f1b2365994906989d859e5093330d1b2cc7d9173be36cf5698b11))))
(br 98
(br 124
(k 6 11 0x113057b56267fc648982551384c3d263fc949170f61a84899135791127a89a861221e7f83890b0977cac4090a23e57131168495f07a08479fe4588557c4e32ab14a15f134ad56bf)
(k 7 11 0x23640c0446ca0b562619c5ec6dff190874081be2f116abec28dde3bd0f958519de020777795efb0ff33a3657d04578931dd2b778674adff2d908af1470f0ceff8caac242ff0eeab9695ebf141558c3226ab508af2fc4252655a862f07))
(k 7 11 0x2a71352c0499a369081de0f3346d0e41cf94543fe2a2751b528ff839c6271919e8390733e3248424b1b90b3d5a043a7506a580bec7c8911870710e89be48da963221ea580aac92a0e8a848c5642424f91f2246331589a8446a221f33d21f2b25a50613075583fd24cf7d87f843c1e2e44df21fc439268f06789a36ff90a0c47aae32d5)))
(br 80
(br 94
(br 74
(br 132
(k 7 12 0x859ff3111b08fb9c9e161ee261ee026511e93a9e46e5e2372f53d0f8091b7788f4bc97cc497c0496d8626771861533dc3cff598bad052d7c94711f5f4bc49e0a96c2c16352ea76d5860a96bbc5865aff98cac23d86558ab3fe96292b0c4e5a18697d261f07)
(k 6 9 0x9587f1dcc2a507dca51b30cc425efb98a449894a2744894a29efb43cd3293b8619a4ab46c61a5f2983c042aca5aaaff968958ff2ae0f2d48895a164c60f2d43d3af9))
(br 130
(k 7 11 0x19c30c98cbdf624461174339b5df2914a98a6446dfe0da912263bd867f9a62a13b53186a99512765efb0672aa9da9bfc1b4ce195554ebbe624ed2f45e0f190ff24cc39589d8985b9564bd261ed872b097a9bfca98c3af88f2dc7b77854cf76313b6f0cb4597c4c408ca0eea9a576f49d1e5165f0b9884e96a811324e9956709)
(br 137
(k 7 13 0x8b41c5ac448388b88d245a91b0ca8b528c311b3bcbcff14b83c5c98d4c54dff213494745cff488989cc47897c6cf66d0ca368ff34a2c2a75598a743a8f69120c643fe3287892c653af903bdb4ada28978f683a633526345328b720ec311941cfe4b5374665e4bd53879ed6a137af9de97cc4f941d8b09)
(k 7 10 0x1f7452448dcc48d92245d1b41cd30120e1224d92f0b92a1ef926226ea9c04ca202970ff4de165b54d8dcc5075a93762c24a09311f325968236c3a78c31328ccc65e4f7d85f09b92cb44b967370a525cb38dc65ff21))))
(br 98
(br 124
(k 7 10 0x90a26ff028e57217f8812acab881a5bfe27191fe42d1355afc06fafc4cef55861a5255a551387820e85cc4c2ab5fa2c4cd135b890ccc42c4d56af10b24c146852565689adc9387595a52c3878750e6950ef43d464aa155709)
(br 119
(k 6 10 0x6194b0534c442b44b94b2b07b4aa431b88a6452d2a5192f09248c162213320c93a799625b4f61a964329097c844283bc149255a54f63fc7fa4d2f09)
(k 7 10 0x866929414f1ce9ac387ca41854a9928e97a167f92e0c6b724cafa52c30e6ab83c247f861bee524c43ee9e3f8c2a54c88587b7fa6497848368bf3d8af52aacfb03dafd1b4cc2d17212028c81250280d2453ccb4a97f29226658cb40c654a1561571340c645592d4ac260f17)))
(br 97
(k 6 9 0x2be7fa1e4a4811ec634b88b1ec731dd2983c248488ca3e267d83491640cc5197fc842bf2b8486920632226829ff198a845bfd4aef)
(br 91
(k 5 7 0x4553141c4ca0f0107f8f72b988a345e0f092563b8598c834c662a20d4aef)
(k 7 11 0x2370b0f64652eff20e17f0b3fc989491ff3184cacf695090c649534a3a44e120953dc260f17051c65fe147194bbbc4dd09899138d82fe331d0f7098b840cdd1b17f0106f0f6bf9ba370985890c4d1b2564f55542caacae5b097facca4a261071907b8cc4d024a47f92f2fe2f1910b44d03495984bd031908333a26ff7788c89e5fc5d0b044cce8da0c637783dc4d160ca8b0de165071b59bfe42a5)))))
(br 76
(br 94
(br 90
(k 6 10 0x12f59a0f092564d8b72a6ff1670b84cc4a9889cc4438be77a268197867cbce31923612acfa988b95367c4cf613632a9489cc4b329e44c8dace32cf253079789791f312cc8dc1e1701)
(k 7 10 0x7cb14528a54469a67a0f0120e4859e14a59cbd218d8f910b110654eb3e27191114b58a25e85c1c89a1665808ff48459a1c32c4e3297097ace321664bd4cef0309949797c4d0b9881855a6f15a465064bcbc25d8a8c86125d5a7b88c142b49523283528a50cf4c5368ca0c979789785832cbd0b25e4654f4196510f4f32a9485a5c26f173488ca0c499965e26c23e26650ca95a9b3e02fb))
(br 98
(k 7 12 0x5acc45f94b111054b57e2565f9ed6a2a6295566ad7cbf09796a0a1ecd55fc2c52bed172122224c419562ad2a40c454a2550183c5c908a508149a5e9e126978491b085559ec37956a5153559269788bbc0a338a4ea213d55cae222625506f1c5568b10f55c457e43cff0ab24c8589a043544990aab89a2e32f9)
(br 106
(k 7 10 0x5f8899fe2bc96ace16bf98a548390745c4b4af98c2d135fa1ef924245d023fc89a4caf5988121e7fd4521117130bf24313499c5f31917e67a160cf0b2bf4592a851565fabe2e20ecf0af89c641ec932be2624caf85afc8ba3212a8d2fd5e49c3d6701)
(k 7 9 0x4846795aef262951662167fcc42ce6e55d252a850cf2fc6797f2145897c6ccf26dde20433cb31b5991d16644d1d67cdc44d1d678f75321eaba5b1b4ac0425ccf77966102ef2ce023bc8dacd5a4bcfb0ab95bbc17f31958bf8b9ec7da2e77b3c9ba523bccf2130f8dacd2b11))))
(br 72
(br 124
(k 5 8 0x10f25a8392d41d2a5055aab0a59493a44dfe4b913226ad55c648790f41d56d5)
(br 132
(k 7 13 0x951de598ef809072ac1872b83add2a25cb32262dddf3116690a2e33ddead8891712ab71de8ba023bd1756b3d96b520e2d44ad86974a89777b142a713153479364d5a861aa72d25cab11783ad405f3be4e3bd2d2d5a85b9563bc4c938ef0b82cc52a464679562cc9344d2f0556889a167fc150711e7fa5d8abd)
(k 7 10 0x252a587867b2df71708ca95f614b19232fb8b80b7a79972952beddec50fb42e421f6cf41c4a9972910243d6632d9f198b8ab33c2366b67c65deb512a2aaa0c6df645c4bd215ac2d0710e19e9b41d2b0f9c8ab153107414ac3c8d89516ec596bec87a0e2c8fb41d2ab594867bec7da1c67c84156715290733d6a62c4e32bd)))
(k 5 8 0x1fecb52c644b89722c89abe1e3fc7fc2c7f95f070e7130872565689c3c43a0e7f87389c6556c5)))))))
(br 81
(br 104
(br 125
(br 92
(br 136
(k 6 9 0x12624d2e79126a92628a92e448d5368d554d849f90f12661836a1dab3f9d8b746c559873fa389cc54d58b90c4a9334c636194548f24aeaa954167ef3)
(br 87
(k 6 9 0x117276979398b91723a8b90e8a6525498c1444956225074f92727d3a24c358be9f4881962f393dcd48291d12335558b3a7e9aaac1ec699fa4e764d48ece62f15)
(k 7 11 0x43d2ab72a23c9314667ec332489a2e25e322254f8a9154d61e455199fb544fd2f4393e21f3b0c27b5b89f9ec8713b414f76f6185356e4f94d61a543d8a943b54d32d14b978659382648797a774b8389393b9f93b9899412f2f4ee7e7b8994b4fd2f27f0503ccbd2e4ee7ed58c8194fe2f97f0749c328613dcfe2e47493a7f3524ea5a0a4fe6b5f2962549da4c5ca5a4e1fd194c5399fcee2a93)))
(br 91
(k 7 12 0x21427d2a509e519142c920e9907b1a490a650a3bd425043dd155e4545052f318f6853ce22891270d23ca54b5844c468e18e5e85a694f51c44cbe0a4d4854c94f7995c1de8e939de4449dc1c4ac561e4cc2266b2757aac4bcef89a228d88ececef87842c462e45c2165b1b25a93a2e8da269a25a694451b23246d12a1988328ce8d899a76633ca849da922569da6693d24da22d1b42aa62ad5)
(br 97
(k 7 11 0xc5216231b13a27542d5089bcd4d6aa3669085289e63cc175424355888a2b3f1432710a88c3e8a2228ccfc87a5c4ad2750c55aa143118d9e444e7ea491b2da5f22a5967f1310a3693a25f459fd254223cab274a7a733f9db2488a1e83a2a3ce36143150d69510e4bb15564e51111a3692a9713f9d9361359fa4c8550c55aaa9)
(br 95
(k 7 12 0x930c54493e4683da149fa35924cd142143b90b173cd3e4544ccc5269d03dc4d3222499119a6913257194ca4e5e4545251144a7c9694256e1e9f9ee2e4644c52d262a19fc4c3d9399fc5de6d50a98aa3a0a988cfec22250702a93b274fcaf44c566a1214d67e93d6c938b9354b45867f110d598a2a5142f9f48acc67e4d64ea1a38127398b898a8626254990a139a24a988cfde6ab)
(k 7 12 0x2844ecec4cc87cd53a3544ecd6762826acfd2621e7b11332d048ac7432a1e1945d9fb5542ab14546d0a498ad0898ba753e24f4506b9dc54554aa4552732cd556af0af2648895e9f8d843a5c3cc4bced0e4f91149cfdaa43caf45c47541485124841f6832d5493b21ddc5087d5488babc8ba3645c3dcee433f2729d8d588945a0a3b0f12d4e62e8da3aef44d8449dde2852d1129c953119fbcd56c5)))))
(br 121
(br 141
(k 7 11 0x5498b110ef1df315b899598691aaa92cd2e2a4449deb71325491f2b6ef44b15572d05595cb7314f2315122dc95a3e88acd324fc971e57305156629722e4d514b5395641b166213b6aae52e29ca113e8304cb550a50cbd1f5982da349767c644be268c92f33c33e8325282354c534c045999f199d86923c59cbc59d3c4050a62b3e5a232cf0859085cd36325b0f644aac4c8b9368d544a5e3ec9)
(br 147
(k 7 11 0xd519e0a18cb552ec32dc3552e4c48fa229da5e0ab922644c97a691f44c2fa0b2b9f889d159ec9192445192229f12d4458a24d72ef10544c7e9a24a8086b89cb42ba848291aa0a3a6aa4c898b7314b995c44968b94860b1f9f89347c5698b1111950a22315194b63f530b98cb5662ab)
(br 159
(br 130
(k 6 9 0x264c95583cae6232b16e192b3408b73149916e62a24c95583c87b30d25115cc4c4083e96cbf061a4a5d7211a891723685f2dd12735744957264a5d571f)
(br 100
(k 6 10 0x5652106aaae3f170bf4e848d2ca925c895597217e8552ca96a925142429ab210b992d242acd64bcb4e713)
(k 7 11 0x166d5166971521cc9718a890c544aa62644c89aa44c9521948ea5512b711339a722727b4c830c4d1254b165aab0a5c062e2dc6a9727b0a1448a13d87b96aae3e27c6a9729304c549a5a85aa5c9eca0a965c932548b728512ab898a11ab490d5a4953410d2505124c9532d0c507398a3a95558955cc4656bf)))
(k 7 11 0x1314063ea0afc2ab1f8bb242249b4ad7e04f8fa255633d92156bf33d522fcab4bcb46a91f274d567c642fe3a354a3d346acc42cc42d4d3a1ad3b12e935c85f972970835fb3c53acdab2f8c82757ea1156829414d531508c32dc6aa9ccf96bbe261425cafc524a15f89d35477aae5a891925c8c92fdaa0fed550842a64538fed596ace2f4b))))
(br 137
(br 85
(br 143
(br 138
(k 5 8 0x98d1c449722e6768e94307d508f3497cc3c5c84ecc2b91e6930504fab44ee8a43d4b8ea7692c9)
(k 7 13 0x13b22f2d1024c513050b95162226489112c99089f0f23993e992e49686295f5382a266249c9287998d2c9ac3df26504c913691e45c992619f830cf636172224a130dbc979684bd4c3092f3b26b0109d11a4e9866af98791d13a275325c8f31727e67cec96c0444932155932124af91724c87327cf2414d53151331a59ec6492d8081b5870598832c3df291))
(br 154
(k 7 12 0x44b250f0c98a8a9a081ecc2c94ed249f9725f8ad27592932824c9527c893778f987830be5860c287a744893387995921f2649847c9129d5fa845c99217e955481f4c2b9324f6126b94b8a943cef292b90aabf32512264a93259f2d1121f53225a47682893e52a22482ae4c948832a242a87b4552732b253aaf)
(br 165
(k 7 9 0x4c9ac4552564a74448d687cecaf9179982f93f3f2be8bbbcd61f41ed8a8967cb43691248531778612757e4753b3e4a3a2ebf99a8444889648a9628224da3ccc57e4c43593a244ce96c9c6297e1ad6e33cfc19cca48c5d9e93)
(k 7 11 0x6aa0a92cfd332828291d87cec3567e11254cfe82931414167e4753387a845c8c5448c9314e64b87d149448dad554cb445c45e5b334fd0f5f88ec3df20fb410c333dab2d54892a63050978292a6acb57225a7314739c944bab4509224b51254b559361))))
(br 141
(br 103
(k 6 9 0x314b70692bca08f685a9a7f0f0b725a8face1e8d054a7c9962a5c112c5969218f8912255e4b521062a265a1ac7b9dd050ac9)
(k 7 11 0x42a0c42c3c9712e2bd0ac91720d55c98b4d1063152e998c84cabd1f64888d1ca58b910ab3419114bd4e0a9f25e4c952216328292f47ca96481a49977a853b19282c7e9629b2f1524293f9d9331927657b249f864a165f0541905192192852a5673b87adc4ba1e3248f93e97a68a5c64c923e9712f0f9d82ba2279464c92e60ac3))
(br 106
(br 95
(k 6 9 0x9f24c1e53e61830a247925a853192f0f34d265272b10a8895f6192710b5f085a6cbcc64ca2ca58999f8998794b2668e47c9aa5b0f0851e52a43d333f6793f2927c91d1e54296d2e2e7b)
(br 135
(k 6 10 0xa994113d7c885a098ebe4bd2d47d0eb71418a8a17cb0c448c35491564a022cd3f8c822d72870f2c37ccec3ca5a1ed5e274419133f13254ace76cf)
(k 7 10 0x7b08998877d2cf6b730cb313b4bcb627f3b418b316e30cb6a113f3d859a7f3b5ba0d0a2dcb313e1dea95b8b32dd9e830b32dcfe77a86971915e9389da2c7b9f86b27e30e4e8baf93f10f2f0c717040a4c538be3bb0e7f3b2d88b1ec1ee7f3b4193b2dc3b94ec30f61dc879d96e7cc7c3d8b74496624d1f7ca7e96c9)))
(br 92
(k 7 11 0x27cc312661ceca69869509f0499fe7715a5c643d89d9e56e0978fa1c4bced870f07b5b93e0e73f2931549d0f16e61883a2a3dd253f4b3c89da4cc327d2f0509f0d2c329682a2a934584ac441e52a194514ea4e5610f829842661e45e96953dafc3287b1544edf2659a8c324c52d26f92967b92857cec61a1c9f0d657d3b32a4e2a47d2f4ec3e63e4fd2d0f09f3ca5d5ac9)
(br 78
(k 6 9 0x41a7c10a7b2361ecf0429e61e10ef946542c313b0b64ee1e7b5789327e8727ccf23e4f84f8ca5b67d2c4387b67c3d5ac9042912cf4ac8b4f87ccac7c99e19533314983c93f4d33d86bf)
(k 7 10 0x9f21ecf3142660a2a72b1ee1eb7093508f946952bf0f69584999487ab66a24c8bcb69657c3593f530f7470d67cc5c9692d358f6cf42b2409fa5c1497215324658608727ccf42accaf19e8789dc54879174bd3b2db3d41a2ab59281))))))
(br 141
(br 135
(k 7 11 0x42acc80b245982154e992e4f7170309533b838a9264b932517398c925b011aa2829fcad1f62c4512ab23e6291f17254c467e0af3b83b0c648a9464da13b8f854d053f95c4464c051226b531528ca033b838c90c63d9196aa84649528d07346a6566b725a9d8349532d928599928549464cb6024bc6acee324f44c9530146622cf)
(k 7 11 0x11ea1112af16e618c34b862a2499282a923a6193eb955cb433c67b0c5090ab73c89daaccf276b744c149d862abd5656d256788f8af4ec94c521602c911fa984f98655cb68e47d9e23caf057a9c7c9f88d15e83a7adc4790a8fb0c2a556a5b3e77190f625e4cae53e1aa224f634d35315b899678a6932b733e32233111125c8892a58a2262f2d47c3165a264c588b3d56ef))
(br 97
(br 135
(br 157
(k 7 11 0xaba4c550702b9ec429ac9d8385093a42c651f7c86967d4c2e6928c8b913a559731f7c82faad9e24e8aa7254aac285f29d2e60e8b0ae1a4a4a14d6173491726aab3398f87b1ac8a98a2e5aa42ce6333f2720a99ad2539839190b982d2442ce62a1a44a94ea112e42cf5f32b)
(k 7 11 0xa5d7c455164da1c45936cf1079a88acd4f94fd538f88ca93153e54227ea9c7e22ab29296a5e2ae2232488ae60a085a4b2455a843487d5c8f3054bc2e693118a92d2a53910a142ab9aa5e10a791a41e4d2b982d260e28aa112e2b4b964851428d5275435f2221aa795150a29d42870ef12a7350aadf32b))
(k 7 12 0x7ca9a57c43d2daaa195c645cc148ca2a7c8a3cfe2221c5f2a4f905fa58d58fc6542ab17e46467afd1622a8ca852d2a71f5589713a5cb245c8a4a629cd7c5090b4128afc2565a9887c95264afc7c895a4c7d42ab1495cc16564645cc144e972c90935ca5c33e4e2841de725f20b1f9faae7707))
(k 6 10 0xa9264c9268c94093b491024ec94b910217ca76a842a9c428a76ac5cf64bc64cecb91429784d0da2aa9cb99db550e235531522854ed52e56f0f))))))
(br 100
(br 124
(br 137
(br 80
(br 85
(k 7 12 0x10f26a8eaa68bcfc42a129ac9c90885a9a2e4fe3a27e4eb0cad9adbc22d0947884cf5494ee1e2146d1d55e19c8b275ff330ad2067e4551d15b354261e9310a4e83b8e230a14629b449c48a3b4b4593a8493b9f996ca20596475131f)
(br 101
(k 4 7 0x53cfc18e7ea5c5c4ba4c35442a067ec3296ff)
(k 7 10 0x96ff24c1d4eec30ff319262043161893126772053a0bf61d7cb0c5e132b07fa3f5313a57d1ee21b484a141b4ca9da69ec2755f6192628eafb0c42bfcc651d2f25f0f296ff439270c643a142590e49d2e2e8b11e7f8ff4593a57824683151aa7faa47f972979f8930ad4ec7c8fbfe9629c2755a872de8f94e7b0a79f93a19432ccd16c315a5867e355164ea4e1f3b)))
(br 92
(k 5 7 0x4552751569c410f30dbd4b6aa0424cca57e4a4f5aa91)
(k 7 12 0x9d296910ff2ad2285122468ab42865a448d16655a163271141308859086521522055abd0a6aa467a8904bcec8c89328a749d996ff11d428f223a852c25544aae424943b90a65d043ca1232c931654ee1e4f99e85a8aace219f4947c67b2c214a9b096c619fe4553567869474899dc3c0e2858ea12ab40ab49082163b5138852c8547d56156cb7fc85124ec7f90a49c8552c5)))
(br 101
(k 6 9 0x2333b1572b0ab9d8244c59eae44ed16ad8f88121c7f3144289f629093aab43163eab95d2c618ad67840d2dfe23b3b24a5089f2055a62d2c3155e678914fccd563157307)
(k 7 11 0x24a5cbfc448ff355095095a5cc3c3b9095092542842a845095a629c428491206328eae696524244818fae525998b0ab450b1445902b90e25c8852a462d4cd5102b99dc6432853a049a9c55a1c58a1947518a7108b30d244ea12a7508409cd732b878879fe9b1538f93e7faac5244ec954210242d2484a855a2858a315732b15a4793a2b442b14a1558c55ccee0ec3)))
(br 89
(br 121
(k 7 10 0x11990cbcadc5c2448922a812d850b557f1f12540424652194a16a973199787f102285aa5cd252d8bd2c89a42425424550947c425031356856943290ee56942ff928978f644e828122e52e268fb560247c95a3ed55ccfc4f501355122252529e97c65014285f14eff14e8ca02b2c24b95084662a42a0d5e404ac923212028ca0c40972404b96aa5e3f1b)
(br 137
(k 7 11 0x67ab456c2497a2f01276678ad8484693f1710b2f8087b0cb47e969f10a5794b65b3ea681050a031f5b90f21eb79d9194065e4ec0b73b9fd2c2b66a2bc85a9c3d9f1b1022b5522848aab499a1692284cb0ee6590c408d6858c88a96a8923aa12b642ff24210b3b409414493d132bf25e8b93f43e76898091b08cbfd528150b544494221e6152d1540880a24848af32ea280a056ab9)
(br 141
(k 7 12 0x404b9244852bc5c922cb11f50adc3fa3e2e56f3b15e4fc5c464a0ab59652e4a80b3c8ca022027b97831c062e494b9404a9854cf5aa4665ea15b829d133d46456c944696a42c059f0f0718ca4a5c8b911256c863e4648ca43254284498c4ed538c972836587f13d848912e6326d0a79ea324764aa923292c8542ff)
(k 7 13 0x4fc5c56a52cf10e2968167cec494469aa42c6676ff13e94951196815c845cb71ee8a84a842b6761232914e8bc25426525e8ba048c942d512f3d881285aab987850d2496c94204a16aae41432104329e33614249286b8ca14b6524b9121449732d2848c8711ae4a854252f3f17215b492e4ee4945048156d250a26c8514f0950c3dff2b))))
(br 84
(br 80
(br 131
(k 6 8 0xff0814d8ff95b0cfb186428c58e895b0c85256c584aac425018b8a0b15fe1d4855b88fcad3f6194121462c244794142c75571b)
(k 7 10 0x109237552034516e799fe5594961a1444dfe499564249124d86c51369da566a92b7f8c30ea62bfe2612b399fe75355e608c93733619d49ea32d5073618ff1ff3f0e32b43b16369706ac65e61ff21899497d8ff1568f92995bcc6a8ada0a3255c4ca4bee7e234851aa5d459411419fc663715))
(br 98
(k 7 13 0xfb44d191e67d91f8d92b47ce3610ff27cc32ad3b24e267dc848d89fa2c049592b7f8908ff27d231f8d8ab3fc55c7c9389a5c61a36226ff0949c63e9dc6d221fe55cac24cff0e242aae7f3ba08ab22f1b80c1c4793b7f8a0a4c855591f44de64951940480c7d1710a3fc918fc8636cf)
(k 7 12 0x1570733d1522a8511b30cab8389fc24694b91f67ad430ec21fe69a09071e68db3d0b2519e41c79a36cf428559870733d6a3cc5aca48eaac3a96a42c6c9b01089d268a8391346d096788f90989840c7e36cfb0854ca592e8abfca99fecf8991579d241a48f20e67a067f3ba0879a26ff25c8f87fd2d3b8988c9a51f8db3e42ad)))
(br 79
(br 125
(k 7 11 0x4d52126a17257a0457a45018b8853164289292404c5232b9369191023093548c5d410858bc04316b248c85133f0b5389214492156852e2e9ad457315048c5d5e2b4b92362e6971765881156712e69307)
(br 137
(br 144
(k 6 7 0x1ff1533c33d6a1ec5ab3ccb0122a2bcab236b742a24195324882aaad1b16eff44b14558c5448ab4b82aaacff8a869224792059ead)
(k 7 11 0x11a429c45c98a91071246326d0b92b5968118a3fd052ad5a5c8ad2e502584afaa67fd2c7f90e829568538d248399e2a34b27e850db09388b9156678cb52cab36c652211224b4b838cb67c6503170975c8355228910e558811967167ab68335042a24429b666196cf9391f18a5ad26960be4bcfc55a0f2727e54e0e67d2e6b01))
(k 7 9 0x12f2b24a151a4ab4494e2c510549a3e96ae65707084a965691d1b5573f958ad25ab91562ad8a569731718a1c434a12815687112962a44815ccae0ecb242465218f919232a0a4289455961c46295b2526a24f358f95eb9172968b92b66a15a6290b098bb2c65c060f1b)))
(br 139
(br 64
(k 7 12 0x3eccb40432956a123257a3e65ae42d5190cb8c98465ce6c20fb9da3e658699ead6421d47da3e65b54a49f68f95e2acfb65ad6028912579892abc5cd25f7152767d8fb4f51280844bfd965b51d4255a52d1b3ec7fb2d7247c8ea3d563ecab57c1c92a024ec5150956d2c8caae26034a13194056a15d5b531252d632a5a3596cf)
(k 7 12 0x202628ab315424d4c5355734b2032710132a147dce4479fe57972cb03ed26c518b39465220dac535436c654216b490ca6d1e68dcbc5a8fb46d0b1d0b72ae761f679c9c85a4996d5809132372f2367f9a489c7642891724894290c5480996cf))
(k 7 13 0xa5c7ca9c9c5b91f14da9c9d5689186225569382dea69d15a6196f1b3545a97744aae973f1ab150913562a46caf106b5678cf8085aaad1320ca710a5acf4a5c051249cd5214465ab1550949495134555af322a949410f6292809ee524cc9355cec4494256bce7e525012031b97bec8f99629d1b10a8ac4ccb0695acf512156851565fc554228455a14cb23e658bf2934b89c555aff))))))
(br 92
(br 125
(br 119
(br 136
(k 6 11 0x4c448cad6e619271525c96a7e5b9864fd26a912b87896c5e362ac48902454da4b52954b0e7f61156a388aa727b3562e152a3cfd864323621c932567b30e7ef3)
(br 152
(k 4 8 0xb73cc2671544d12456574928f2d186cb)
(k 7 10 0x5843d86558502af08aa4481b68a5c5ec2cb18a96a0a544f3490f68a887cfc559aa6187d2769f1595895102102c336d84caa128e99894a8ec39f8ab27ec314b170c365861c55434721845d3e61b2c3d96e61a86962bc49d2fa68a4cac6acce2aa179c64618194a179ca41ee5b2f8d8a2abd394d62e4bc50d123ce9f274ce3a1b49fad46591736b5451d4b65a963301)))
(br 139
(br 136
(k 6 8 0x14d25f3f0d5369454ad3f799cc3ce7f391aa528d54be7ea913f46c6a8f34fd3c5a8bf3cd265246e5715)
(br 128
(k 6 8 0x3542b9969f0f2254ca4994f103192fd422721966b4d579ec498b529a9557843b549f65a2449832a7d96a5)
(k 7 11 0x13e54d84204f25849196a4c3d92a0d6654f84fd8d4d4bd02af12624d2a408794d49fd843c92532d2d3ecb095194bf3d824e971d152d58a87b4752f83a84489426a92b4fc9fce6c27996132ca127e8797e2965293a593f13f29526659c43159657a453e4143dad4d507b92a0a5a8cb6acfc9fa9707196a5408932855319)))
(br 84
(k 7 13 0x1873f2d507116186519f8f2931232d25646e7e29e9fb0e2a24c10eb59fb0e0ea11268a850b0c2c2c350d1d2f049a05aa1aa6294a5ad85873b9fc641a444e5a9f9fc04a39479690fa487946d4f1870f8a82568c90c44d8676d527c2046922a796aa5e932ac29c93a49772568ccec865d42d6eb3b0fa36cb41c58a369153eca6c2c3236948359274f95bce7f11)
(k 7 9 0x456a29320e8a8a6b0c86455e6a109323a61a862a8dcc4454976183cd3d1b0f61aca695d873f79c4429731a383cca44be970522a49e32f34985d5058dd1c2460b3f0f24ce361ac934c67ef3888a7996a4c5493a37071056588da7f1516a48c9d5f3105aa5b3f89c066a9f))))
(br 135
(br 97
(br 124
(k 6 9 0x13b1261a4e72b09344656bf04acae22ab26610e8ba589d2269e8c583a2e760f74b0912a69a2a50f2b0612a6563dcecba0ce96a124ecace6a1)
(k 7 12 0x7949a3e15cb50ae7350ca44e47325e7e139bb90c48d862a12e1ec931feee430fe1cd392f8795f87f4bc7e9b112128da2a22e0e24c5296a48c7c21c732d652a10a52d6764ee536113b46e3f119f9194a469062c252e93018b1f9f9cc15d0eb5948b584a84558953140ba6762d352e8a8571ac9352c4656a926a45666252a1a595614d8fca41ce520e729a69298aa84b5a9a52887293778ac4656ef))
(br 141
(k 7 11 0x9916a4ad014a94a2cdfe16a6aa85090e7110956a94b018b9ec0f6a14462e425354665e1532d47c4bd531152888c0450a221b48098676b33bc84a324bd3b88aa5aa870614456652c9520288bbcf215b3da54979aa26a613dacd4235469294296227912a6aa8552b72221ab114062e2a72d0e64bc449a87313c4492a5f12a40511449dc97a9c7dde2231d14288b5552ab)
(k 7 12 0x1aa870813b899889427b1f221daa1ab5d414f6b71264ad3b4391d355562dc7b16e3d9ab3b599de1425252d47d57530993d9272f8492f4d6021ecff122b71323fc244c5a6d4d2e9314a4c8f619481438a8a4d2f3b0f67f862c24ff4985d10e7b5b86aa1c4e8ba939da84454ad31495a491d2c3354f63e2325788b2be7616c551c46122a511963f6144aadf313)))
(br 130
(br 119
(k 7 11 0x11f1564553e61c9c25d31558a5abf3118aab03c8c25fa9a5d3e095526624c56a22c9550d2c62aad872b1424fc931498aa842d92f119581ed564b85b0f6ab25e2298cfe3e10255abc8cc7c6295f310b64b895205571125298a32a193bcc27f318a85b9389f30e9629693877309ed564454b222a5aad6e256a4ac27b12f110af32893264c552657310974552fa4c654313)
(br 89
(k 6 8 0x89cbc88c5c4bbfc989420af3f88bcc9c90244cff3ce6288a944882ea7542b725621298c4cf3a5891446369f)
(br 139
(k 5 9 0x1270a13f9fe1fcff4093f4b09fa5b2c8d8b727c5597e5b895205427b89c241ce7e07ba6c264f11)
(br 79
(k 7 11 0x929318fbcc65a965b8499972752d1622e1313122929432c34754e0e84c6c4fe9227e8fbcc32e3707949298489323212f0794c7d2222af346c498a525dfe79c650940849c4c89cb47fa0ecb12d2fe0e4fde71f9884c6132725c4e449d364e524b52acbf25c2f9175f9fbce232b)
(k 6 9 0x14265c1c47c4ea867ef310750c6c2ac8158428a867e4bc2455893c7d860c2c37f82ba931552c54e3f27799151cc97187270b7285ff4b89cc417e7b25e12272a6c9c534f661cfde711)))))
(br 140
(br 121
(k 7 12 0xa494d10938d252e9317f1f0bf5292e8d94d93c44278b653cce45a968d8a146e2a2228faac9752c8fc6e9aa90832ae4e286964cd1f24f1124d4b1716a25e3625ea1a5acc25e9330e2a2a54b6a88b57c449665b1674b5a9331434b22250c6d2e11f9ec6d4b1535363e444d6498459dd11284afa3c9d56ef)
(br 137
(br 132
(k 5 6 0x142a93bc204995a9ab2f15641d8a24e815a841a05ab17)
(br 165
(k 7 13 0x21c9912565aac7f8b730c7fa4c96a1cab1227f94f3b9faa4152d59f8a15b93eb30ab968b528ed550bbc7faa627cab2fc4b956ff49865454d506d3f9fec52754230ca127e7faad962ac194931ed427f0da3b916ff9dbe40b534cfcff9d81ec9f5a94a712cc389226d2a65a1fe4faad961f252afd261943dad43f9fec51f259b554317)
(k 7 11 0x28e77c6c57d3b2adf251dde166d58bccca3849caebe4ae9a0b55492f1143861a5d9632e2e0a57ca5e773f14d9f8a6caebe4ac77c6ea617e17e4bc453f2b32e8e2a2974b51b32dfe49d2b32e2e1f3152367f843a0c2c2d543986b59faa424cc35486294b3f7ca5e7643)))
(br 141
(k 6 9 0x19650bfc55834987619d84b956c327e3e88aa4508cb47d564b94d4b46aa85532b06aca4994b911284508a14bc7e5e21c992848f91f4c942977f8d55b852e3eff0d68fd4d56ef)
(k 7 11 0x16a204a16aa5c5591f586762ac8fcedf22ac22cbf25c6294aa92891f55d2dfe1434b11f9f8a38d6770876aa8696ab0a5be5aa2762a21d6b3377b0c1564fccc559264fd2e2e09f4b86524557331264f93f27d574b7c84393e8313e22491205f2ab0a527c6a95152a062e27c21d0238a94a10439854aab7cd2dfe0f93551f55cfc4f8a1618872048955d2c4a58651d0e8bccddecb))))
(br 150
(br 137
(k 7 10 0x1566d1564bbfc9d82d984977fa545b9aa3fd6a4bacc0c27b4ad562ad2e52ca5aac4aa5dfeef0c350828932a1978b52441445aa64f6a18bc245a92e4ecab5481caac5a92e5bacc4b9569f9ac04629173bd56156ef4b89392f094a85597f1712e55bbc958b525d619d90955cfd5311)
(br 141
(k 6 9 0xa5830a55564bbfd1120f3507b5095654a2317080a634b4c9312a54b5b86149c98d2ca95a89497c88a032f0a59b662ff4b93d47c8bc45014c556ef)
(k 7 11 0x25662b71aaff2d4212997fa5c84a6223f4b25cab7c8972ac52c972ae622adf31d958a5cac4c63e222a595ad44c462a861288aadde2d4bf23e7faac25df33b07c9c54d21d2e5f927142988a57cc7d572b83b0c14ab561847cf9a995f51e232b558932d4ab8b847caf7caac7cb0c4ae8e12230cad569f839390ab3be3e8b89314aab7cd2dfecb)))
(br 95
(br 121
(k 6 9 0x23eab9faa4203332233f5584acfcf71727e47c2763e2867e95988b52a43d926448792f85f2256e9588cac0f25a952710f21e52b31a488acc48ec248a8f71722a4baa5434b)
(k 7 14 0x26214298c76972b41c12745c7e628089f30cab5489509330c9f21a6a7713a21a842868f091564c8974a9524264f11958ab20249e22891014467e4464e7b8b88a94d265173d888a7cb730c93958889425747c8aa4d573f7c92b4d48f89a92a7b4987b50c5c264ab508ab47d3f310509ee2f010b730cab288112ab28855d54c3318f9510ca254a331498ab1fc93354548c2951269d50be69713))
(k 7 10 0x15f989863bd568bc4c44e6280cec2a58622d024ae5210e4facc4ad3e5585f22d86ef988ef80c7c41e2e7787b3cd664c4ef3fc80bcdaa3fcf322aa922aef61a845288ec5cef1ded5438ff1fe951aaef5588abbd86cb)))))))
(br 98
(br 84
(br 141
(br 136
(k 7 10 0x2841de5b67ad4106892950e6193f67c3c27cf330e7e52bec3bdaa47c96a33533553e48487cad8627b0f4843abbd9e9723e8b92711267d0d3d505de1de84cf4fb464aaac28cd067e10fad91d9fa24a3a5c8ca9656ab)
(k 7 11 0x10f1419f91d4a49fa0f4155a8430ccf12e41a1caba08c32ad4208761956a195c644ed0e4f8b5679254653b4a51d1139dd05568b89f2accf77c0444d6a10653bfe3230c9f2ac27cb6cf107198f8ab1fe7d8ff55a944f98647d565849d8a5474a3690c3b0d35fe9703a96d2e3fd56cf96829aff4bb0c5051d44aad4321))
(br 125
(k 6 10 0x4be7f1114b3cd2620f2d4f88c86d146233f61ca4a090f4b9113bc4ae230f52a0e40511222c324229623419faac9f887a5c4ae1ea508714e6d2aa89a28d210761489411071952cfe22d5)
(br 121
(k 6 9 0x30c891134450167ad45289fcad131de25689d067f1144aac958296026b4ac88aae7ebf1564184ae22ab5299f19)
(br 137
(k 7 12 0x24c5fa7ccf095afd3e285268f09350891186a18c849a5cbf2853b10a27c1d65ac32d92650d2e42ff21214a4393e838c9193e542d523aa0885286322d4a1030ca33f7fc6442d0423aef9588519f4b47dff2d9091d4b519506024b433cf9a0cfd1f889532a701107a99f2a125b1125a41cf9429474cd4243d3f3bd26112930ea8567d0612ab)
(k 7 10 0x2d44fe22ab256398a0cfc1c4a184cad57071f22d4a1958285f247d11212a194cace64ed193bc4b84abe5432b6a850a8288cfc9ecec3e50a1657cc25420faf925ca588cad570f0a17c89b2ae4221ea117e0e285558f941c97508f987c2450909a0a5b21121242a14ba4a0ba9753c6656ff)))))
(br 124
(br 80
(k 7 12 0x498bf5bd142161e1b696ff17e17e61214c624c8745b540ae30a2c6da588b2bc5795d0a08ba5cc63e57d171268fd4e12ab13f47d56354ab5f89faac49e56bf839de2ad330e2778da4ad2dfe1e48e92b84a140752ad2984cace69523e42656949b40e5568b87b0c6191341d1952d56cb)
(k 7 13 0x970d55bc3c35430a7ccf2d90919f411ff214995e51416cc2d588afc308f21174b465264295e1e46124e49caa30c24af08b27cff99a4e2bd3f49d9e85a08935046795e42c664215e45a33274fd1f127a0c2622ab0ff41c9fc4c3fec657852985219fc6556cb21e47cd55f91909085538a2e969309f8ca155699))
(br 80
(br 119
(k 7 8 0x12f7dc846d1e6252ab2663625df6772421b4d246cab4c86116e559b48d91d55c85131110f8d9fe43c94c9c974989fcad1b5b86d2be1ccffa5cc58630c51e424a9ec176922b74190a240ef3f619b55709)
(k 7 9 0x4246a8d52ad13491566d0998d8a3a3e7b2255617e7b6a89946cab7dc845fa0e265178882adf729262999083dc6cff0f3399fe93090cfd078dadc47dfe21f2921f1b20e1ee961452eff95b0c47c3dbfe561866d0e67b9f929174991451783aae1295))
(br 76
(k 7 11 0x1ab490bf10988aac4ad7e55bcc88bee929f038a023ec4fcae22aba4bbc46cab9887fad47fafc49aace23ed1b1133ed7ed50f65fa0eab80839bec1cd6b1b07127c7b778a51ec1cce31d1129f95aae22950a592e55cb5de4643d85f33c974f9feb508b6aafc10a6acb52a2149312d3dc7d164643d9121859e4bcb53eab8993b12e9344407b42c5e231b24e1ee7e1edde4faadf721)
(k 6 10 0x878a527c94b55f61870f065949aafb77919119978b724c7b30c9f94bee423cd1312aff46c8b9df0f0ef5ba0c77a5e1291)))))
(br 106
(br 80
(br 124
(k 7 12 0x10f0ff3be9626a7b87857a1f3324d1f55c4c8785599c8b08648696292958f9e44988fcc5569d89afc52e320438ef1fa5a67197784f6771f1de53c645487913a5d0573c93a734a8475d5de24421cba428eaa953cae1e0ab99a4e3fcefa5c6449cf29f9164eafc45a7a29b274ec9dcce330f89b0c30e3e2ae2e30cab899fecb)
(k 7 12 0x12ec32523ca4211313292fb8b88d9497dadca4b0dde5989ec6c59c4c26a2afb1f6292fb4bb0d53110f35f87dafc5f902898b89491226aa4a25f6b721ec37788b93252de6bf43d670124e40861915348bf2d47fb2e628b908af2ac7d91b90adc44cfb52e7e98829645d7cd3212062ac3778ff3ccef0857fa049791b7f9e6236b73ec856647477a37152cc4ad3f484d209b4929d1d4bb0d5319))
(br 128
(k 7 12 0x4a9870f16efb0ef55895879173bdf60614a93b175f8cf1969d14b3ed9681102525f67991f46ca5c5c8db3d96ef5a8972fc2961d430cee7f1367865d2e2e79ad48d841ad6770f59a242361e242f3224b35a89f24e8c921a5a1e7b15e49a2c8fa2e8c9130ef17a5bcc8bbed7e99)
(k 7 12 0x2fd6608daac3be370f0efadbed6ea988843e26b732c0848ff30d2e3f3144626bf7ca241964caad0f0a3a5f133ce62bf848446261131b879f6b711b1ff2b2269eaae4243cfb88b0d5212789aac26626bf2260f2a961c3df295065a95862fc4eacccb4483cc24df31390afd325048dc441d48d2dacc89a367d8fb3b9264ac8dcfe763ec3ec8aa588add5319)))
(br 84
(br 103
(k 7 10 0xab2051b05b89c848dc441a6268fa229511fa5913446764845867e77a1f118dab44cde6a588123c79bfe76225562b456c852d1de15a44bfca790c7c539df118dc6423cb6a82ab8992922c205128cced4b7984a63f6d23aa711d8892d77d063701)
(k 7 10 0x27cb7038c648fc0444a8652f30286971390889cae32ff057204ab529072960215c80c6cff12e15d0183aad2a1f677d8c88cfcff46ca49294ee83075692946c80894cad1b84c1c46c0ee570940a5d42c3))
(br 80
(k 6 9 0x1177d9e72946cff13a799297dadc34a267f840c8469087cacd3290571ff3141c9795c252a2332b233333ec84a327fd2c3fc818cc55dec3)
(k 7 11 0x1deb72ac0ef40d2c474c6fb8b91f2bc8ba36ef55b2c2adde54c55a54b3898a5a2c9f902b33bde645c4aa3aef12e2ce5a47457a5c8636cf1023888dbbc8ca2616645d2e363fd7f214488dcc52a2ac811de6510246d6646dde891317d877a1f1b67a562219457bcc9d084a7c8ea555615f2979852e428b21ea5acc21696958db3e0299))))))))
(br 87
(br 121
(br 100
(br 144
(br 128
(k 6 10 0x399522a57e0773ed6c9fa52fb27cd467a4e2f47d2752e19e691667d54c942749e5f89b2249ea3233d364493e368508933cf20ea40a5ccf2b2892cc9eb50f64b966d5)
(br 140
(k 7 12 0x54c5a9024eddf6f1de206a61274154d572724e54e5e9703baad538f9539789d14232aae4e7b10a27aa74b9524f5df1b1424bb548f89d885509f5aa12f3d8dacc828975a8652a53a25e36cf08b28465559ab15)
(k 6 11 0x829aa7d23e4fe2620447c4cefa4ab4568a1224913a8599035314244c6d0a1044b966779024f11659ab56a2cdab3d082cfd1b4b91b5988a92e8f0cf25d363d8e665a751b569272cc8d93a974554325)))
(br 95
(k 5 7 0x2844bc0410a8925c2148955cfe02bd20210a4fd1b01285aab3)
(k 7 11 0x10122442502a087b1122252f1b45e02ef1255ea2e45e0246454966a1504bb2f25e2b4aaa866a2865a12267d4c8dacc49e9aef45e3225ccf0cf6295a18a9144af4284892b67eb31524b89710224d568993bbe822cc4b97a54cfc9396f9f96607da29dd533506acd424df72f9f88993c5e0313272a4a4a137538c89cc65222525ccbc89cfc9a9259fc6d6646425e531f05c9ed2250c9ddf05)))
(br 92
(br 130
(k 7 10 0x8da62552848fa12454acc9e62911158fa36455130b64bc7c67c6e7eb312f54e324652212e3dc7d27888a4c548fd5c8f8692043da44798acfc55a6a0e62b6868b42c44aaea72798af40f7159882ac979fa2b1113f4b8cb8acc63e27c8aa448ca843d89f4b889465571119627df615c9355cc64eef)
(k 7 12 0x2ba9ca2aab112a907b8993354e161ed0b80a22bd22a4053120288d9cca4453156845e93112362b2ef8e94d8bc0493a7e455df314482f6631b26b0b12680c5e5e054cfd279ac049382551355194938cf24e7e795e8650ca8a92a8977cc62624ca922227f1345662bd5fbec355de23616c8da7506315f6bd2ce5e2632711b67a2b2f0889ee4f171229d893454d598bbc8b91b97ace262f57f19))
(br 84
(k 6 10 0x1e64b2156846e26fb096a828989aae02505011f620e3625a8955c4c4551256c8632bd083237138c849cfca527ecf7d877d044b6228cc4d56c5080a6d7a2028923292a3e8b9019fb1556bf)
(br 80
(k 5 8 0x952422063294a94bf02962f1310252a63218c88cacd7ed520284a324650a2131310993c15dec5)
(br 128
(k 7 11 0x12115622cb389a24779e4226425988b3ed2a12f218db3c59afc77a3225e9facd7ed5046539409e4957d9dec5055a36974485a8ca897d8912362ad4a5aa26321dd190654ba3246df69908b4b90b1ed1b5a89d27f1b7d91b26aaac9c96a833f55a26264251b24446d12b508523693d0512ab02169aa0c6d12fb4a89b1369d28e99a7eab2657ebd)
(k 7 10 0x25d2789ad477a6262cb42162ae4f315e893bbd8b0511b678b54157a62c642d4d52b62624e85c14d59882d505a990525e36bd3563217ead19e9520a5f88dc14bf3ed2a1e46525cbf3ed5a2cd1b8caf62299))))))
(br 125
(br 104
(br 73
(br 153
(k 7 10 0x13b1532f17ea28859cd2a44d1942d0b31131858732a43c8c532a16224d4732a49ba16268909d26ab997a5c2e4f22152a1d4c58c82e65f3f89b3c13a5ccbe330708f2ad6e27eab6490b4ec4f9deb78997f15)
(br 147
(k 6 10 0x5051d42c3262a9792a2634d526265fa748aa164c521828b71170b89cdc4162a13eb71172f89880a25158bd144d4bf44cca0f254a25074a919829314662ab9)
(k 7 11 0x4dc8ccbd13035cbd2e67dec8ea429b9cc8591326267c848992b1d064cee4223b5f42cb789c566e08e8525c42a044b952b997a2c90a3a2de2a10b3b89bbc416a616e5e10a4e9732f8c9430c588a0b53909218a965272194e75308142b1448a2aa98b84594319c7b39d4c45965ab8f73b45c2750a54cbe273f)))
(br 65
(br 103
(k 6 10 0x157391cc9704b9ed02bd139409569108aaad6e9509f25cfa4d65e1f60a54c8aadd2ab9153379022431543cf69d095348f61fcc54f8a9a7ce6224793253a85)
(k 7 11 0x2148aa0f0b09e42a167b1224e8d6214b78d72f117b1c2cf6bd15220f5322a44d7e824563a4fd0527e6b3d9070ea8f2c67b85aac17b539988941e1658c2e69f0b3da7c6290758d2a12b072164f931506364750b55885a5572899383c9594c52a89141b5a5e0ba4a9fc6ba9c6ca9a1683a3d0a0a2951d452455d052b0754855a6f210f26491227d730508f2ae433312a225562549f5cc4e2ab7))
(br 85
(br 137
(k 6 8 0xfa48ae4454eaa9099c55161cd153da2445e4e8a88bc9cd655c9bc9e164b53745d9e6f07b4e922204952457249c974c885c9caea2a7b22a42e4eb74488a9f433cba9512e679d55335)
(k 7 10 0x7b54c8a95c4853241512cf0b7458454ae6d09fc5642754784b9f4813390b07f532dcd615275314a9afc629378ac84a7331534b90219f43217330f219f41548815cd4d2a4850521624f0b82a55324fc82a4219f059bc5c908b96792185d0c9085cdbe0a5fd4cf673))
(k 7 11 0x15c4147327f1320f33a9a7c90992a6a62839218a9150f62a6a71b24e5493b8aae626b717a649372e56e07baea621ecb78acdc8aae6262644162ac913e3daf4e70b0ca5c92f237212e45ca566646d372867b2364752a82a435339b3c4f89d6788aadc9f26e4ab3e660c98ac5c64c2c99a1e9b93712b438b93722e95a9b3ce69b))))
(br 100
(br 144
(br 103
(k 6 9 0x4c9cd15132132735a87726d0a54c044e88344c9e1d42d602bd16a2aa2ce611d55a370142a2426c4d9cd0213c73448bd22c9b09e9f428854888554b142153e15992d4c3cd0d334d842af49f2a526ad)
(k 7 12 0x32c42a025098aab2022158a93119938c5237194065e27c89cec315272f9f9ec20d162028b32cab44c5593e274f6832793d405371361ed069d049c653da68c526b011233dadaae4e2028b24c27eb79eea6ab2a6559271705545c2ce61a4910d3011063d88f4991d55bbc2aebe9f2361f51d558b72ad1e8b42a241569ba163a2b64a07b9daae3315))
(br 119
(k 5 8 0x129252b7112ab2a71913e5bc6c48c5d05093a268313)
(br 94
(k 7 10 0x2828c92f0e75313fa9a5f198288a99ead24e25e7b9fa2a67c66268108546e262c3051154fe0b195c88da0a2e51b89c6435a0b2962a449983dcfccf19e54a4f3589845d134cd279aa245588549cfd7f01)
(k 7 11 0x91405131125855a5c894ae52250c145697e8a840a26ad227016784065e0c540c64ad89a4c4fa82ab2368ca02978ad1413eaae26cf9faa4978891732f112585724fc16721732f20a429b4a98c919524bf41513508a2adb530cfa9a0c4fcd6930cfb694e4183cd45272f216a992f49e33050ab24e7e67c4d0224c9f027d0b3f27a9ac9e265f89f3ca2435820526852a65e214a989b3e0317))))
(br 92
(br 119
(k 5 7 0x2628aa4c559173991549d1749c140cb619689dd353f456322dc24e899aaae6313)
(br 139
(k 7 11 0xa15647324c33d0649cbcbf116369055e9522a54224c732c70529b1340c64254e6548734e45f9ee9a24c954bc418e649c140b27b39953139f89f25a9cc1449cbc2a65a97c4d9e1cc93414bf8ac4449865094a729aadd0649a252a24d7e065234a99acfc0f73f9ac9e2701)
(br 94
(k 7 10 0x97c648288a92785a5e8b28cc49b90b99849d5d3397c4413e918288dcbc85afc42e4f1322a456ae22c9193c166217f0f25a0f67325d2732c4e03350899ee7620d130f7056787b2624660288a4e5f3f11b829054092f18a82a463210645c4c9797e42e0a22e269723285925103511e6262276f42e0a739893f4bc1e4f63683c9bd12732a44fa16554c527f0549a5e2353)
(k 6 9 0x2365089348c1449d1b9793f157278991509149c9e0b311278593f0ab9fc9e270105faac0a68d89b3e0220288c4d2f27c44d26cf17e89aae7ea9))))
(br 94
(br 128
(k 7 11 0x27e9327e8dccc8c839926654c8b510a42ce66544897c65523148ca0c19e9b32a64a910a1563d9356a594ca8927c8441842a4c242652d59e734c84999c24e4eb715642cab25e85a0c939b8ab20e368544a54316324c89725a4fe82a533d5227f170f69d26248a4254cdd1b27e1ecde42cb71ee6a42c4f1ac652b29542aad131312624e9fa3c7b558934c952bf)
(k 6 9 0x19449a545692697098c15124c52a1555a7309f22a67d06265065e29489ab424cba2b6262ad7ec588827e2a67926ad19e8589333d0b408cf8d84fcfca555b1642a9))
(k 7 10 0x2b41cd9e95052c5cf65b93ea102ae7f138b8ab7797e1cc8310a3991b0f76390a2c9f10622e90a64e69567c0444dde2ae321229f09f4ba94ab90842a049544cef09f2867b94c8445d965b8954f8a555a86020d62ea7c9091327f2140a4c444e640849a048e9ce42cf19e4fa1646d3f23acf908a0cfc54d2e233415299f2133aad52c5)))))
(br 133
(br 89
(br 135
(k 6 9 0x286930912a5fbe42f52a5fc44378732e60a5fb4425e81244d68297e152429051ed22c9265a3251326a9a25244288554cf5923552a25e22f373db557f01)
(br 141
(k 5 8 0x2e4262d19784cb4642a120225d155cad468a5e12f2590b24485922e499325a305)
(br 153
(k 7 9 0x44af41760eb909926ed5688995ca84808d520e5265e995cad457e4a2e5014965e35642524f9101afc5c4baaaafae4aa8d1afb54456927ccde26c914264899688a940426526d14e901132a10934cb446890150b25aabf)
(k 7 12 0x122bd22280ae419497a272d5c84893289cdc9bb55a2a10d580888d2572b51019b8913463e3450128a5cc965e344428d554a2a4b8216d28aa24ad0a96aa2ad19bd249781aebe812e64af989857da280b5642c9))))
(br 73
(br 104
(k 7 10 0x55c3e4f33d2628ac4c93907358732272798cb43e5072a58a224a95bd04495f28aa0e4f4d60d654e830724ef92822e6931589b24978d52e63e8b865314d5998a9c1c9bcc50a2f498a0e6513a851074c6a68f01b5325ccc4cad59389d2e62abf1125ca0e9893141d0a0379e43390a89a9c1c2457217a790da99224b9a9cc64e224c92e62b05)
(br 100
(k 6 11 0xa0c4d0120a9f17e1730782884ab4b954d4989883c4c42afe02bd20e41d222f50780c5c5e916314ad225014ba2b21112494b9087c5d02355233d358558ada9c96425f8911233718a4488156d0626f9)
(k 7 12 0xa92fc908505572154888d5c4f489c1d0244d13411030f2fdf2c5113131a9afe222b448b145f95382cc61243c44d12ab112bf7c85492144aac5591e224654cafe02bd13e2265fa0b3117f1121e2ae265fa0b35032a5e5a12a448ca3cc457e4c60b535e88904aa261e25424e7b32af57f018b93d44c3567a4acb4153539ec3c4464e8aafdf2b9)))
(br 101
(k 7 11 0x10522641ca182b245099244e0317202254175129f50889a2a9f64c8458c3565a4fa2f334842949f4495b135084aa849993d1424cd13139bb144a88aa2626b95587323f6322f3318a6a839d4cab92c84a384094248c949ec86ae1231727c569727799c4d92f9)
(br 85
(br 137
(br 104
(k 6 10 0x47c993e49ba24a084c9131f9687ccdd2dab883b24b922535999cc83aa4a3aae2e66f151f283845cdd2d41daa1029d25439a6491338952649126e8b26ea9a256f27)
(k 7 11 0x40552b91428093ec90c54493732603170a0aa58a1129745593212662164e0b749e028984884b1496c055222592454971ed07131a49019aa2572bd049d6f98a82895e95749c99adeaba25722844cd6f98a22890a9c9e0e44d058a47c6297250913275f891102c5122b910a1f84140a84283279a93d90a2592f9))
(br 65
(k 7 11 0x2e48297ec921217264cf483afe0317101549925c848a62b982af450880af4c5448c55491564c84225075c8b9324878a15064ec59e864c7e424c48f0c9224b993d4c8fd8d7ef917e5c83396f277c9392e44dc48a3a93d6d2a3da260217e82cdc479594156f279892d2fc93c160ed1)
(br 57
(k 7 11 0xb9039354f226572d109f64883b262e32440850c94f219d2ac52e5f218a4aa245c92af918a4a9733168cf42a58a2253168a8250c6898a508fb2564c844c572133592e5152822e6870712747ec6a1cc5a305)
(br 49
(k 7 10 0x262954047ca8480af41f2bf24b215085fc1e02c927290884c8442be54241cf96487ccf47cafc8fc8552c51022fea61533d2fd059a9078b93d2fdf2b903aa64b9141a9c1c1d57ef99385cb55210d54cafcc50bf7ca0e959c941127a0afd52325051524aafe2ad1)
(k 6 9 0x112c50b744a0eb924e54b44142f9629175c8f92a5a2192f93449f14a83c5cd73d25b21035af4d1478a952a2a2f444b46621925caf4a93460ebf)))))
(k 7 11 0x50845c04a126250be57ed5050a0a9f3564227c5fb55f2c5109404f94b898c2444933015a89122480ad64282899202a95faf4629aa4be6e0e6b72f61e16e8aa62738283193abd1f24b4f6d55fb4427b178082d35392a032124a80af52e4862a27c1cca980c5ca0a02bd8382fd0f318e7530d14953a399076ad8c4b53792ccdf2c9)))))
(br 137
(br 101
(br 100
(k 7 10 0x9f8632348399e8519f2740c5c99880a24cf9384497291112a112e93c066a534afa1497454215122258a56b3e429f037a162e2459eb311246942284408a16a9bc4884f94cad50cdc50aad0a2e4a3a84ad8a8b917262aac2e5221dc8940b3d2ef9)
(k 7 12 0x156679278bad4027aac9d355031719eb35ac04629aa5593754c44aac8cb553e2dc9b90a93b1488893a2cb324e818cb562ea105bcdd4210b414643993342a845052e5050a39a2556042cf66e21632a16abe44065a8282056a46b3d664dc46942559cc42557278b8912048d18a4a8952891a890919ea84204a1629aa8ac65f2b9))
(br 85
(br 104
(br 154
(k 7 10 0x9512ab90514aa24648ca1ccf69904cc9c974f8b9254a10ca3da64e6202650e65064eb7172bd449244c889102448cb151aa204cf271122064a5047b3e8991ecca7364a7424f595b9327c92d4157213e7d225152821d5f32764a4450a1e969926a9530facf3541752a474ea224cf3eade82a9)
(br 143
(k 7 13 0x13b13f1cca95ba24cf07da4c5467a6244952399214c48b5325a4fc9726f5d3295b0e731ab864d262b1d27c2258a82844a8499274e61923ca7d2e2d28913a90b24a4ae62a7b1521b4679e4a94a87b25acf4c5324c50f4b4c948b548a897095a6a632718b5d07da6c566e22b1d4f61ef9)
(k 7 12 0x2842053a275424bb244152e8a9024a89745522b90e62e62a575155ba244b63a1d4cfa084ce82752556e1746d6aaa433d31a38a93e51528ea0aa62a62ecf9b937878cf28e67d049f3e4678b739d4c1cd2a489261327d0e69567b564e43c4843564363a3d0449ea68bcb6b622b0f9d89384b912a935d4c8a89d15ce641d154f9154145bd0513470ee12e54c3d4728327a9b3e366f)))
(br 100
(br 124
(k 6 9 0x40aa4a0a0e8ca4408f20c855223d02c50d548ae44652210b3d10ac590a244286d2158a4e9173a89d1d48a90a898f83f2829abbcaea1)
(br 144
(k 7 13 0x15217f65429ab010ae3aa84939522fd0ac51223e8ee1f4e623347939ec585012a7193e91962a5c50c5456d6e3d91b5bd531ec9f116a98ee9ed6d3f42862c749f54d2e10a9acfc15c938cd355b9383bc662a8913e448a92258acf)
(k 7 10 0x2e477a2e1d4579aa84a399e778853bd174fa3a1de7b17a54d4c5497244a7d22267073bc2460e8aaa543191424650727ecf03ad1e0ea131552224c55e89726a8977d049389f5051d20e67cd5522120cb0942cfc5ccd57a1cca916a42a7c83b562f01)))
(br 92
(br 124
(k 6 12 0x47c98cfc3e83592b6144462a846a92a919e8730e6935f9114c4358c53994454911454da8d44cdc284e70f22a1b5aa49c679266aa2b374cc8acecdf19)
(k 7 12 0xa11733291282cc493c0484a023562228433d1b019aaa44886b0d691122893d93e1231907ba688927c449ee7f1105b92a289e51241c82a252239cc6a6bd03dd363e9694d4d45360b2713f88aa72d8487354d3b0771ac73449271ccf705989314eca9a8f098cbbcb18da26e8cc0511449336791126b0107b33c89a6c264e28467c4433e6f0118a6ac65521bc40c244499e33c893dc4416e891eccf9bc04e717))
(br 98
(br 84
(k 7 11 0x10925a4497f1111e5f8a19e93b2f65b2123a4fc049f94a84890b54f9ab89f3e57b190a6838f954cce2253f2a7072a693be43eb3e121745124287a4e9f93f8d95ca9c1c92881104519e9338cbe48385144b3d0b41)
(k 7 11 0xf71f2150746416f1f4266e8c893c268206d9bc26225649dd5d5d50519908514651106228d048cc850a8922e4851245c23a5d42a7e322549f3bca0c861217e44c7c99a121ee3e6d1338c8899ba15f2a1))
(k 7 11 0x1ee028908923a9980a54849f224280afd32549192a40ee39dacaef909d7cafd42d507ca5522549152944fa14504b5414658ca630922210a79505559891521632f924e5b92d1950a44499a367749c15d0a1de133fa088525a9fc4451e13273d8854fc0512bd)))))
(br 103
(k 7 12 0xa99fb242e4d597c3c1f268992852a61e1925cc5464aa4b73b0b982884a4409e89464ad9ba64488e68aae56a4bd3f048b462b376487c992809a2854ee1e7b04493245572b5242c99b8b93250134464a02122c968a1464aa61f1b)
(br 139
(k 5 8 0x26e5f9ec3da0a5a89dc14a16886b6486a9ed7e851a25f992a9)
(k 7 11 0x5a90f39a2ab910f2fd0ad10ad488bf4c911448bf689055caf453ade284918a8345226b42b24878b93559234440a2ac921e8ca0ab93d8c9344215152a59281132b917e68b55164044cc64f91524ba0ad12325492eb90851a256c54a9409155c85c9a3152a5aac99da4c2d4a13266e32446602bd20a8a90a1ad2ed11195c9a2648c9345061a26b4bd4e369f)))))
(br 101
(k 7 10 0x6491932667172c6192324d6ab99be45a89164acc559175c84edab2d7ca542cd7226a9f2cd93051533245caa70593953998b9464c98d86aa0c106851cebf33044b25071b5b8324f941d8c64972448b912244b267b4328e284b932677271062848cae444b26a71b5588350c167099b8b364c6c9096a8c8b30a127922f964cce2eef)
(br 89
(k 6 9 0xd1202c9192222b94aa42324b923ed182a5e9f16a2e4d187a0a0919e9ad21415931720a282244f6c908d54a032f22280a544457268c161ecf)
(k 7 12 0x1926b838b93146294280b267ea90b50d6b9809091ab0164c5c314ae4463e18a1cd7246491505935335bbc1530f324ea25ccf6a91f629251d4d53140c94c9cca0aa6a6ef35b44549015a83be22a0aa58a22444c257a11f77cb445ccf39c3d721cc8310639cb44455219ed51ab5939c3c1e483aa6b34168a542859228491425728b848ae57a19e7307928689a0c1da305192314c92990650e2f21)))))))
(br 90
(br 75
(br 89
(br 92
(br 101
(k 6 10 0x2361fe0ed519246d0f0b0879fbcc8989126aa4a2435a3446e762fa063e3cc8fc4e7e23b1b77aac2370ba790744e7e21d0506196a563ec3)
(k 7 12 0x799078dca44cc246a8415568929682c1ce21ad33310ce83c043fe362ac4f949559c6263548da7c83a3622626ab10738b0c4067ef38f96c8584be6280c2cd64ac30d231b2630b8284153e47d567112d47d57989578092b55e9299899dc2132f186678986b798674bca7a5f0b998ab30c9788b426930b8788920a810ab2e84f6664d43aa433a5637110ff42c614389d61884c2c439aa2ec6d3e4ad1b42d32a1))
(br 100
(k 7 9 0xd643a14899dc3bd56619e6cb0874091321cc2488ff90a7a890524a9a0c4cc244c5248755c749ac24e242c44d0b3fd131d1567fa366190ab4486da8990742c4093f41c8955c4c4fd971b8e8859e63565e6b21e1301)
(br 128
(k 7 11 0x2ac9786aa1cc39dc1c28612488919dc3c17e8ca75862324fd12cb55c4c8e8bd29c6b8ca2611f559aa892fe7ef325e5f8224999888fd4d2247e12bd17e90a3ed5a589115654e3f0987c2c47cef41c895591f618a98ab30d079486b8ca4479a169790e8910e3cc8ccbd3e85a657b1b)
(k 7 10 0x44af48e91342c4cc6e6209197af4d527ca59962463644e66c38ca840e31112290a841dcea27e489d63e3f8999d5431961aa4255863fcf32230b2168caf5322544aaf454d0b5591f61b2d220f39793e29699087338eb4985af44087f93c1467a873ab0d4309))))
(br 97
(br 84
(br 56
(k 7 11 0xb90ab8e8ab84c047d8d52acff9690144c6a9ff19458f342d13848fb405198dc8452d0e5f8ab222b99691641e12222b924288a82c5256372b1561ab495091b22683c747f95709628bf4249592f2fdf64b627115c87fc848fa564be6620e368387f7da1c446367f9615c957131f63ed2b5cafe333f)
(k 6 11 0x466367fa8446542b909a444409dd8a2568712220d011250f1b2428cbfc484ada2695a17093aa05420879f90c5f90f33226cf5c99c21e32525199082572950a1d72d5))
(br 94
(k 6 10 0x11b22690a3c9a41d2b01087a0f019491b19d2d13347afc17f6d17f1332cd29d8c92144c8720e59d2b8596f4b4bf89865c7d338c8b3ab735135504ba41d2b5380897ccd0f44d0ba4a7612a1)
(br 144
(k 6 9 0x44d0108f22265d447fb1612950d227c5fc04ff3ee521a46a834976369f8c8ff2168d9d43492a9d84a844098ac9)
(k 7 11 0x7da1f291339888da1e630de5162929236510d24088720e479bc8ea92939eca29d50c242446923e7f9dc2765227612a121e62c44f624423651828a6a1651969dc424ba40a851e1e74b20e85cb596b92025081dd2240942d52268388b2970b3ed1b989c57244c9512d38b242fd4944e321d612a10899315260b6f4b4bf388a16aae6569f))))
(br 121
(br 94
(k 7 11 0x12b25699a4e8f12a5fcde12a104499ca94092d46d2219c4e89391b97d361248974bf50c648f92d8d841b3c46d226b8c8245364d12f42e120a30935a244493265908811942051b67c641564bcd73f84a2626212894a9092668f2757f01)
(br 119
(k 7 10 0x254ad9ba37111114c8349c553190899f9f6a58a5cdcd545842a663701081354d2212349c42d8d2cf8c8851a55a16c42c2602c91134163e272a89a502808a723a93a36cf88942237194048e89b1155ae41c5016490527e40666875c8cf242c92c93352c8e9196ac8493c150212788ae52acb)
(k 7 10 0x8c86aa16029928434844b2e0256b24212cb11a85a3b115c88967a54222ad4c89506acfcf6bf8088ecfd0950895c1519405112364067ea15ca7c14a8f2ae022e45c97e90c64d24645691b8cc845f973018f8898fb2545563a22e93139fae4bf88942a9)))
(br 137
(br 101
(k 5 7 0xc92a64257267a544a99242d4222454d12ab23ea9c2c8c9920e75344b3e02bd)
(k 7 12 0x2fc4657a7b21c17b014453217b1b54842ce28b1ec2a632a1445729f044af6025cb3c4051227c10a9f90b153229238ab43150247692ef02aa2d12214812258a1165156c85924b43bc2437c448493596a3e88a7c2924acb4b642427c8da4a3b313b88188bbd722548f19e62972849c446501489115c9344492a404aba57115c9dd522540d75342e124c501236912a7092130b47a257aab))
(br 153
(k 7 12 0x54b24a4884a866280af4485314057a5c8a93bc18e3280af53b42d0e444a90bd8da8450a22b92222f552508989c4a1445728b4f81c495888c525642a9222b91728367bec64972216b90716290b0e24d5ca1d525e82257b09212a922242cb63bae52a12b2d29298a030b13e2a59efb90aac3ed7a2366ac04c9236b9778bd858b9216bd5581c481255722772164bbd9ecb)
(k 7 14 0x8dc057a52c98a031b90c2c7795290a0a2244057b0918aa91018fa22b94a84850154b244a890a0c90d25423246380af443d1f46d52262b982846e62809018fa22b94a9011931f908954057aab858465422849980af50b1425e90b465074189697b19117119f8549725ea0e369f2025484ac057a5caac12a5ec6e425c92143d1b21441af602cf7d8829094abbc5c97b0b2361731b7db3d9753))))))
(br 135
(br 89
(br 128
(k 7 11 0x13a39cbc50b5413a9b5e99c6a8f62932f1ec97c1d164f52f33cec2f52d5599e23eab9a92d1555b67e14a812ae93199d86b1ec678f6731528b97c4c8897a19c89a964f5de879d895619294ec4ad4d9e33c22d525e8733d88b2329ea659f3f978186b2bd152429422e6233d8bc6c9a89da482e66aa4e150e033aa7095ea252a2ac8bae497b551b9e97f0b)
(br 92
(k 7 11 0x1074acf61ed872920a8989d12b30a66a21fd1f1563da17494089923485a1c459ed2277226438999788ba5e9da1d296aa160e62791b4bcc32b0bb19424f64644a87b43ca586a104a9163d9fc7799e76156679873d4bc8f92a978671767aa98da162acc307b8b87b858a95586b61cf43d95661c145494984835a2c7337cbe5711)
(br 140
(k 7 11 0x4397e7117f490ff2ad922a52d1574967c4c0ab354d63faa58647421d5a812264750e7104090ec332a45928509b22cad17f2b46d531111b67829e26979c59221d1348af4978ff5f9132fc46cc2870715fc7d86a1)
(k 7 11 0x13d5244752a30d1b56aa44a586a10ab09142a231b6781027f42952c32f52a156678cfa4a1448c7c4c894b0ccf54c455a2a6296829ce16bd0f6204e6252873ab0d43090871ecab48884a3a44cef6110219c8b55d255ac9))))
(br 97
(k 7 13 0x2445088510ea183c2411f2950873534458ff1588ae40a133ae6562541fe22b92867e2b4a11424ae22b9458a11ac50a0cab23655a6c8d8849732b43956732762e53b212850aea199894cf63e8b8389b40445ae54a2541118dab435ae48da567e8705fc64e28b67aa41431940419c8f45ae54aef05299ea98c94920f0923e117072966719508bf1365f8912a5170733e02bd)
(br 85
(br 94
(k 5 8 0x3ed3343854a24a789c642948941e3685846eb284a252a26a56e828941e2701)
(k 7 11 0x2144499e8dc05110cfa1a66398c542a04848cf80895a26809dc1ce57115ca542128529515a190144484a022b29588c6d15398a0b250989bbc808cf628835c90733d2a1074b1722131144cf440467c4636954588925447e374b1116a90a2135383889254b9405113ed9f3d398628854487767c24a0a761dcd667c6441c12a85398eecf9a8338eecfa0c0626a9))
(k 7 11 0xcf3bca912f8caf4808a1455de4057a1aa8929552b705e9ee5e18c5c9ee2e40616099284b93dc5d0b5f80c68954c443beb24894b015b82950b0110a5c933110bf80af4244818c91b354b98882e57f5380aa59e8b17a05094e7b8ca02bd97888af4c9295158b8ef05fd4e9a8ac44c94056e2f4254a92f5130932454d7a292bd52c06169b))))
(br 141
(br 69
(br 84
(br 128
(k 6 9 0xab2dc5c8b2a5186b31568b9135ec1c2163a96a321f68915577a7f19978892e4952229d90ab330cfb9e8b3232f32da4dd438ebee42cf)
(br 140
(k 7 10 0x225071c483c4c5b9568a8b9528ff59cac5598630cb37f89f2ac38b3c67c45f617b474ec4ecbd618c555d04529671189cfc7d956224a5799662cca0a22f367bbc0be5d56da0cfd565288fb0d662f44d31461956244699d8fb5e9c59f21)
(k 7 13 0x31420f2d25afb5cca40ab33d4d4a63f4b4dec22f68230d4309034b3cad1667da24a19e889a3c4b5f6cf62c846295a3164219eef4a8fb2b62627eb91de8f99e951f72f16e47d5659c4eaa19e890a226a6eb914a67bee7b11)))
(br 138
(k 6 9 0x4bd0518627cff415134bd7b190690cf2257a918cb2465905838cb958cb2844163e2cca750a063233c40a1c4392b3529697cacef988fb41622b9)
(br 66
(k 7 10 0x44895a5cc42257b19242c512a255211f6cf62c4409095d87311de15ca790a963227ca5b0e12a113e20ec513ebd2cc4a921255f623a9579883d2d66cf4c8cf27b170d6ef2f42dcf2294b7264d667c84379314759e9544c044755a20521628894fc84ace3219e9ec244496667c7602c9)
(br 147
(k 7 10 0x82a2697af48ba323be62b905ea249eb3e82c904a90b44cc57a0be9f20ec350c24255e68b931227195e84aaacf30f34ab3ddf11196948cb9e89f14e8f92aab3cc4a85b79996cf778cf1126b2124c8aca450944a5413f5bd4d414bd1283c4d7b01)
(br 57
(k 7 10 0x1190cf314842247790c0447c466273f1224de42cf80af43fd12678cf5ca02cb2524fe323bc55cfd12262bd4c855bbd0513e67bed73111128ea6227f1d187318089f30e3227ca75ca845ca423bc67ae4ee4acef0774cc842acc33bc04959deb98f8ff192b733cc36584489967c644f88ca44892659f015e8bd18a98a7e83a7c7fa6259b0d434b)
(k 7 11 0x1173bcc916677c042ce3218681848b9988ef80c7c6199e3be022cd9219ea55cb2c2129f2e9190e2b918623e97c650959a053543a843fc899889122467b2443a86321fc4cb3e02bd1192b4c517a30d9701488cf19f1f0658ca02bd4c89111269202bd122cb648a732cb30f652a7c2bb0d4321))))))
(br 57
(br 89
(br 80
(k 6 8 0x8706acbd0b4389525e53a165d4fae41ff194890b14b4ccbe624bd134143d89fa98a9cc6174b84af4909214f5192330541a96c3)
(br 92
(k 5 8 0x465014c498a032d32c9fc44264955597c4a8812562227446a559751)
(k 7 11 0x41519085b2cbd4392b6f090b3e3e33cc36597b4b10a88844d9e7f95197c657a991114a91f444c35688d21d2125e914b51130e32a90cb488cb5681ae1248a14245fea9b2c5593e2459ebd8cb244845ed4d9e4bc649325497c15291269d4ba47c2657a9f23e77a7eab27e1334ba993f55b3cd6122a90bd48952464c917a99a89c4778bd32cea894382262241d0acf15944af52b01)))
(br 84
(k 6 11 0x5cc445ba3e5e8f330d431916e4d92b484ff296486864467aa68c5a0bbc8f85f8897a465015bcfd5689136618465ff2d21280c7d570713f7d85cbed3e11a48ae43c901446262de428920288a5556cf)
(br 94
(k 6 8 0x9b2ad1212a9b4c8a5c25433104da64f62659e0eaab122b74485b9363fd96891ed43190f39f8a712a9b24289adc9f9deab4489f2659f01)
(br 119
(k 7 9 0xcb1114c86b222955caac8c9731516e2dc6325536203170593c90e90add9626b1322f212427722265a04889314457280a5556890c92e44487948914464ad4887744c844693262a0422499809115ca5556cf)
(k 7 10 0x28467b2c5ca0288aac22241d970919f0123e4459eb955894a12a12967d956b961a544a921629070fb90b3e0208517e42c510144556cf4c8c540462a032d6493515679a6b1f1f65351579a2f115c85cbec2e58a212c59f88cae62af31f62e62a83b0d429f)))))
(br 63
(br 89
(k 7 12 0x6590b4b23242830ccf9dc6529a5843af44ab3d1301080ca443c65095ea844892110b0908532cca918c885808cb56b244c6ba4ed02204a5284953084a5434b1199dc4c50a230526241622958aae421d5a2b50123e956191127688ab415a919d89188c640af3b48c049567861a77194046a8ba38c444452943a8572a9)
(k 7 11 0x52a7c44552b705692a9909562a853e11252bbc294895e88954adc52a7d06f30a927d924c5015e8bd3245ea2515232a579a6c8499e224cf19ec920e8599f0116e54dfe85a857a192ff33ddecb1722945cb3d3e19f015e8952e44da2680972a52264d53f7db3d52c3))
(br 84
(k 7 11 0x232f32248c94a3ed12b70c98aa0e4054a9b0ff4d92b41d3f27ecf43b0c44572282c507144e7f192e496a3e5ec060e1143540447cd6b95290111347b1448ae43ba559eab2025693f4bd862948730cab5c8439bc4065a8f92127b01123199dd2c4aaad9eb3)
(br 89
(br 138
(k 5 7 0x1051e697c64c91121ed22294912850227688a94a14391d33d2ab9)
(k 7 12 0x2e433c67c863e33d9610f015ea2419f218f8cf4c467c057a9908fc646197b092e50ea1043b2c2b3374ca52bd8088cc4c6594287156955c8cb2f59226f012e447d3648b24888ab6592f50c66ba142294bd4487725a98ab294af53301122c925e2273b67a3e30d9623e7b30d42b9a598480a3214b67a44a18491940440696cf4c90123e475de9b2459285))
(k 7 11 0xf314a53b2c2e49ec059688aac3cd6e23e7fa653633d962429599e9910965a2218656b955a544c5154b5113cd6e2325ca94cf08ca8506b76590109544b2cc94dbbc1369912f938cb2acc3a5c266226c799369908365889539154d956c9097bbd6e2dcff6587b26de661a863225eb70a52254ef321643b2c255123d8f342e423be960fb52ea6890ef54d124ca965e9b20e64aac43b0e02bd))))))
(br 69
(br 147
(br 121
(br 103
(k 6 8 0x2422e54977a2484cf44a8549e45ea5521448cb9ec0432e6e0e21028380d4d7a1a440506bd1434eb2c5d67632597373564319)
(k 7 12 0x3242463284a848f91f4453eb91094657a2429b242a764890a748f47d6e2225ea3c88a431f1aaef55a248097213788ae65625465c04b92867a42464c844c973115688893780adc44501354be2b888a025f8faad133f03f9373554f1950823e4277b2c97af453a84a91422dd129ecfe0228465c048ca0b115ca94889928c9194457315))
(br 97
(k 6 9 0xb92942845e91f55d24c53d854c04a12e54b1317a2a6bd8091935415d7b29508809138cd4c8cb548c90119e719dca5524d5194157307082ae465c054a2e5016785ca944f5195cb3daaef)
(br 137
(k 7 11 0xb9354bf0b95f9ec52850ae4f69f0bd809aab71aa528f615335612910895395ac95bb2c0f64e92144b24b93b90911301112c9428b910b478a79f9de898893126654d1253c648ca0e4fca9a168f44c057a44444c043da7c44a6a90c2c1de02629724c55a48480a62bd44d4e3eab)
(k 7 11 0x19eef1054c5070c990c7c90c055617e4c5012fd7b339b92f203212fdaa23c9f0b72ad122e54b1f203072fea70b08b8bf4fa865232c94a442fcf622f293553ea18c817ea14f9564d616b99882953e5b956a915a2458a2ad12c99081225cc5e7e5f9ec5b9561ecb92ac39b562e85a245b93e318cb3ca9602fb))))
(br 153
(br 84
(k 7 12 0x20eff172142876a9fe23a445aa8920ec555c4c23cff558b952a2a2fd6683a030b04fcceb91724fe32d589867c64284cf8cb55de2e4286433d7f82e65b0923f011aa9492f4ed414a67e2fea71983b0c4fd565b8c9444b923e978d577973198a901222b952838c659ef317a5b93f559012e54a2ac479deb727c5cafe2a13e5b957198383bce240c648cc844498a4a8bf5cc459efb)
(br 138
(k 6 9 0x5fbec4f86abbd8648529355e71909f122ab8992156b248c861b2ec23ec5993e619e719508ab15f89b0d0b1fe2ae26b318632d9eef98a22b9)
(br 66
(k 7 10 0x26c9b9aab72426aa948fa7eab1565999e4087fc2e622ac217314a88933d8b3788842ea2ac8b3aecdcd580a6417f0b29511a48a527cd52a66ab0e322fc83a7cc384a848089b23aab9090b3bcff5999ec9)
(br 57
(k 7 11 0xab30c42c98bfd7a3cd965f8bd3cc3cddecb5b87f9dc5baf556892025c885ae65632e2f0706f8b9fe3fe162f5561df01464c90ee65ae4838b9779fea161acc232f3232cb848c50bd7dc65921e71f4444ab2d72cf)
(br 156
(k 7 11 0xb919230d726920e809f6599dc294cf799f7110f31668733dde41cb3202a533e2e19ec990b2c98a322a644c1e02bd18a42cf3103170b9528d52e5672f3590119e5e966993241c69232d02b9439010ad5999ec9908859f6992e57e3d1f647d112f48ba2245e3e8ca46121feb333d92166619dc20e71619e71f1f7110ef6199ecb5c82f58665c1e024f)
(br 165
(br 39
(k 6 11 0xfb32cb330c44d0b47cef9890b598d583c0445d0733c77ace3245d072ce021ff2b186ef98ae45590b59879c659ec91fe2dcab44a0e30d0b598f3122389125cb2d9f09)
(k 7 11 0x1df3141cb30cf186678a143ace321666598627cc389bbe62b91225999ec91de8ba622ae0e35443ae4ab59c049b8a56a8b32845f9669917e55a26021deb3232cf64c842fccf59913778a10d65fa257a17e5b95689216b31e6cf908b74c50733c6199eb33f88f9315ea645997a61a84cf09))
(k 6 9 0x226a13ec838995990b1f6b727e8faad130111744e6e33d13445f6b920232e423fd0b5999ec917e3cc4f99efba9827ccf5ebee5232cf39b844c4d56197173bc77a5e89acd7319)))))))
(br 121
(k 7 11 0x12a568690819ba158a45542284c514a8ea24ad54c44628ad4c94b2151213e61d2d421568933d53090a96288532d5ac911544d965084ae0b298f91f1f72b20a9ea573920b152567da26a988ae42a63e8986793c850a5659925cd84ca14265c5c5090a65c4e7a13c32e2e8fce4659cc33d1d9b9136aa1455aa51301)
(br 125
(br 137
(k 6 7 0x53aa49da5e232a76aa1c222b95f88097317539ec2e54a1fc45572a73da7c90889428bd9aa8e2154eab)
(k 7 11 0x559154459e2328f41c1aa6347a0e0a78ca8501222b93d9ce2f6308588888a9e5e18c88972bf2225e90aab1fc558a4ae4f6564a12b2cb31a9e2e4545488544c4488cbc32d925c8bd32e0248482d66231767d0c1424c9727b5f9191531110b215581fe3290a841c63280af5114f86497232e0317196073a5c057a202bd54c659f53))
(br 137
(k 7 13 0x5099719161479566a895c1573110b765c04618ff51ca747c80af5563546a9ec5c8d53fcf63256ecb1925cb0c449015e92123b018faac7b4b0bf3d87b3fcb7658770b71ed12bd559cc1aacb30d421aacb05b93c8f44aae022b49f112ab64a1461921244ad64865d844ecf66593b1435f2c30561957315cc544ed0e232ff3548ca22b961824341474d544d1c44c7d56a9)
(k 6 9 0x10a5e972ff0d52e45c952ab9591d12a5ccb4bd7f88caa49797e8288ac1676b983b0c5b8b9618c39585ca1cb730e0e47515325091725085c942b343c640a56ac64c350853c64ad64c85fecb))))))
(br 147
(br 57
(br 101
(k 6 10 0x2ac53b3c2e55667a5489a324553f13acf64885a241099fa255607b5ba253b1380822b1979a172110b98c1442c7b4796f1350af41129b79986286406a689192469225f5584aaad9eef)
(br 97
(k 4 6 0xb90b94f89f2ad53071425e9ec2034b799decf)
(br 121
(k 6 10 0x4857a9b152b717a4092a8f8d577aac464a15e8a12e53e7b18a5c96e2f45ca54257114a9524057a8955cfc888bd276322f592445731508c8bd80a7e96cf)
(k 7 13 0x9f354c914214212a82d4d13099888980af44a85b92d444bf3f0b744c7d522449527e216a623f535ba2429309449ed7a13150ea66aa25de4c45c838c258a7b41d3e26b0113e4a9532d192282794b60215a9f2a612851025487b4a9094fc459e2a4951722dd0754880a257b1f1925c90183a7e16ab05ec2c2857a7b4d85f1ed3e1928508980af556fb))))
(k 7 11 0x9f08385a6c448a14054a27d9e2f44c891809429f3d8bd13e4dd7a7b1931529536f30a15b91319211398c254244e030b09b2a69d8c9090f71950a02f35e86aa2479b3ddecb2269fa627799e33e02649293555219e9f0fb4ed4a67bbd72c3))
(br 89
(k 6 10 0x30c649fe9b0a90ceb989cec2f4c92e62e424c92e5ff2b1aa17313678b914b57c9d5cc4d86cb02f53a6aa2602405521015ea44a9286122b501648a4c44293314392d6aa8443b2d730b)
(k 7 11 0x14a67a7cbf1724fd52778a517288b3d3efb19217e83d2484cc413b078b8a590c057a27df61931510117f195ea95e69b17233d3e5e85cc2c6ac4c95bfd521217f9aaa9324a5a76b977b0c32483c0479a0e9b1075b9e642616a15e88abccc333ddecb)))))))
(br 141
(br 97
(br 144
(k 7 11 0x67c947fcf44967e67b44a7a3e7f91f18aff33d5624a4ab444adfe4acd123e7738b14d54bcb468828491929d4d524a85598750d1284ea1fe673ec943fd42c5069509a2d54bb243a90a6a8c527e62af48faad4a1fe75294d5067175fec54b86a91362a5d9f190c5a794f1fd4a12a62a1c9f0a1628c55ea5c4665ea71fe7e2548515abd1119f89797b159efb)
(br 104
(k 7 12 0x256929e48399e9508e22c7f2e93e67c4c83a2624acf879f68518a316264a897c4d6644e0e1aa42c4c42a559f2d03b9064bcfc55b3e273b04f8f2c519e9596c0429cce33d164bd070e22e5aa9717212ed5ac89722e7696b3cf226653d054d116538fe4fa142388b2ececa699f2d89c6419ed53c84bb142ad6667b56264b44b99f0f0714b8fe67bed2b11)
(br 140
(k 7 13 0x33c67cbc8399e4bc4c7d9562154158417241ccd0f4f0c5a0885316c25d9d8b91aa875863e2e4ad29c832266794a715e93b12e791ab3d4bc2cd4e29cc54b85f25d3f1350853b54c5062a1e529ebec4b99e25d3f1388cfca0a8e18a52d04f218ab91110eaa11023cb152ea79793f4bc46956a514255acc8894251e6662a5e272b)
(k 7 12 0x429c4839669dab49fb1441d3f20e4bcad0e4f4ad41d3f12f2b89a84254798f91f12e1c4e72b41d427da5a15a62c7c6292b9283a8fb079ea85932913f4ad8a3144ba3e839355055589a8592314316531f0cf41e825caf428294cad2e2556627a9544e0ea187c2495a5a1724acf45c843a5d8a252a6ae44bb152b2b8782867b3f22a9fcadf7111414b62701))))
(br 89
(br 100
(k 7 11 0x2eaac9e99e452023cda28d12f8ca0275079a35a2d515a68925808f32b426c913acbc4ed6e679e68d2d846b45ab1f156678489fc8eb3e4209b268fb010fad12e890ab42acfa48c6433cab39937010cf48b44d646446c050e850a78c885808419222e9d427a3a853564225c5729a9d9bc39adc48882f308b2baae262b479a7646480a33554f65e752149da961bd1618ce68d3550ea1)
(br 104
(k 7 10 0x6a8eb130913997542b710b3565a888d54ba64172b733cd5878ff8c85cb54cf0d58c8ba8b25e5e08ca2e76b71418cbcc3553ba0896b5632cf89a3446941244ea43d1f6a888a349f8a17f88d67d049d8cfa0a22d58994119e8fb5642ab)
(k 7 10 0x12a8989ba1e879ea42a11569084fe2677a962250844512ab67c6447d1a96a1214a46c3c5594b2d8092f234d58c89535444a345594a156ef4adab2d0ab25644add2a2b297d5447c6f46cf5ab0f07f46877cec46adcab33dab198882e93a4551ab707f5ba5421cba1570f4a85d2562214e5d8cb5542b9)))
(br 85
(br 94
(k 7 10 0x88a329f23262d04928a093f25948a0b161254c9f20e9293f4191520ddf418ca034b14a808972964a224971fe47a958b21089378894792e101465128b22a40519449ccae41c8394b1940483a84295155563210a52cfe0289088a12aaa328947b1682425114049fc6484901445724cd228928f0725d3f13)
(br 98
(br 144
(k 6 11 0x5949f1427313e77a3e13bb6d05199f8e68908fa2cee3fd1f2da949fa3e25aff9991147e26970fb998851dc67a189789889a4a9ba228f90b59232a0c243fd3796c74e6cf)
(k 7 10 0x14134467a7e77c448093f2569ebbe8205da5d05a2792128c883c251950879cfcefa08ef808a19e6ef1e73f88a1c20ea1849a28090b4749ec3c1df374ae3afb1de95cb62219f5321e285ff2b085ad94a4b99eef27688cfe82950d1808f333c8490944a8427d194499e85a0896897a0bbc7da32216833f4ae2313))
(br 92
(k 6 11 0x4643563212e46b55a23be032d13e20268c951546901529014a8d16ac7c8a92a4f5196aa842269e9ac4acb6895289f8999759f3d0ef449199f99f136a9151dc87b445b90f4fdaa891376ab3d2b11)
(k 7 12 0x1132b6899de731139f9de2962290c649527a90a32a1050a448d22a0c71f44d9e9520cce255132271533d1623e1e6227525488b55121f48d08a225ab2d0ea6a91b11222a090623a75234d589a42a139b44688ff3bc80a2707226cf3e9010913ab448399e4f90b27d2e42cb67d8f8839c441cfb1920e107a09f49b67c050a1aa15cd527e270703ab451989c5542c9))))
(br 77
(k 7 11 0x8320e4859efb13ea1242528d54399e9712e5090631484a846788a92e67d05e71919e20d4a54d2f01978a5284929011432579a5c5292526ea7a5d9efb90af4a0a326885064a41a033d21e0e24a80c8440448c9642bd23e509194042464b215ebcd2e18c7325e31642bd0c51df193442f6a7019789bab52590bcd9ec9)
(br 121
(k 7 9 0x5ca02242fb4484bcbd218caf4808a58c9195c8a562a7c44c44c8632465726488968adc445722f6322b519648bd1729f1f6b74485c98a9f18a5e822622b95bc654a133294d58cae45694280972bd4b85c9332f52f19172629014657afb07d2f4c58c87d3148568b259e8b)
(k 7 11 0x3262e630a122a52c4572113a3aa71112e83a858a0c5488795ca24a541d7a9f25a8897a10a5ecbc5ca951541cc625ebd17aa545626b71a2629720c6d112ec52e65a14a4aae4c5889114650152d2f1122251962c857acf05ea262e1aaa14444452e45d292c242c467ec514a4ba0ebd4f88c9a31541c41da32d1122257268c444489f54d2f5caf56e83))))))
(br 135
(br 97
(br 69
(br 137
(k 7 13 0x62be45cc1c2e526672dc50b544981f51d68d853a0d19d9a4314ce2ba843590e5b8e256a4c38af57213f4be2b193e45262ad17f87cc1c628e221d431920e21c6b59b45ab7b18a3895a2b4c533833a847cab48a90ad14e862a14629c5563e51910ad17f850c64d16ad941f23490a7d13a2ba8592193532ad8a3e44ed1d50c65aa5054913a4cdab07156215fe6aacda25d)
(br 149
(k 7 12 0x84a52a110ea697255a53111726a8ab0e24ab547cae4ffa188d142b9338952e4d15bd2c5c9aa172b312a6a95a5cbe686314d111ab91aaa13385ca946a972b35b9253548f92650ae60f3d02faac7c9a345142388cf294396e7f85bc548fc1d72bf10a889091ab1185894a8541445272f)
(br 133
(k 4 6 0x22349344b0972f905cacda3251455994b01)
(br 157
(k 7 10 0x20eb923e4b51f83b44949726ac648fa0219c52966b78cd2c6884298b5327462ae4a085f1accf68b563213b4980cbc41c850ef6299d02558a53144a94ab71f2ad5c87cc1c59bbdaa20eab12a77b54bb3d)
(k 7 14 0x119345114397f1512a43be41726aa1d66464d18a85cc64a29726acf5f35f071215a235632cf3fca4a4a808678b9a1d66321d45c9aa879e862a2a4a64b773fccf5f99c6893d465f25293d52c3fda2bf59adc4a48a8715eae4a08cf68b5632536032f0b93466a1aa5c867cb53568d6494a825eafed647cbda992d524d11095097280af65f07)))))
(br 51
(br 137
(k 7 11 0xa127677a569314e3e53f29b2b4989d0c584942b9126ffa4821da2cf1aa5c9a32b9689d12b6294a7ca02b912b7c859a4ca720c4994e59a8632d59ddec569424fd8a2b443a84508cf42b453a1a27ccadfe1f2a1067a74a5388f92cd431919ed16a93f34462a142ccf999a855765156629728084ea15a205c96d0e2cd57330c6a716695a4d425d)
(br 95
(k 6 9 0xd1202bd4e8d17fa6c9690710eb350a222a719107015eaac6885ea76030b1019a91525ecf6884bb3ea61a288b3e7efb15a5087ca1c97628ff10a9d0fa88aada222250a1c97295732b)
(br 151
(k 6 9 0x12909ec467efb276325f70709c8bb3f9d93f7dc64316922e49b41e6b011726a90b524ea4cd0b2e47db550e13a4bbed9ed10c5a091918b09508c535462ae62222aa721da32b)
(k 7 11 0x133559ab192b4889199d929445f6b925ac1a16a1883cb51199b44949de8093f92862ae4d50b93153b9fca6322e48d2527ca12a19584ad8a928c5356334125684a32465f2a140450b44f34b0cf5386a90a835086ac44a14b93f3bc5ccad26257773fd361cc9d98b29092a86664fda24fd2b62aac4ed2b62ae43be76466662e656d54389b4cc52c446a95640a2233da28515a3bd2b62877ced2b5ca4cd73d))))
(br 132
(k 7 11 0xcf3e4ef1726aacc23280cbd024e9fe9b2323e4b3a18711426292a8583aac6786ad05352d89755c4c5993d7cc2c2e5662b4c52e5f24bd110b94397e4aacc5c895508955f8c52567af912a42a5e12650ae67b073982232f39956c51724ab552f2b)
(br 78
(k 7 13 0x3ec643e44ecb65fc64e36104fd2b49b546794abd8c9073e55b4120e4b816f3f2ce974f25c4bdf62e65673948454d543cfc5cacc95a5ea59cc52d2b6aa5e3217e89d842e62a6ac65f2a11079a9de5ec0420f3b9f8ab14e4190e4ab565a20e39a1c5b44ac7682d5508a0a5e8717eb308d3ec7343c1c2933b2d9f64db3d0ad1)
(br 60
(br 57
(k 6 8 0x41c4cda2cf13d99be42f941127298393d7ccaca9a1633df621c974f6572d1072fd0a0e32934541173119589329c8887194b3df73f)
(k 7 12 0x931566a8c62ae0e3549b67b44356aa44421c8324daaa19e8ff106d58cbe4a58ab355f2ef0b716e6ace5062e46aa52a1438d53fd290d58cd048cc45273f276959fe40868c54cf12b5ba957212a5ccf45c8e31919ed16a9fc314a55c956464838fb0e34b8ccfc445732b2568fb45aa97))
(br 150
(k 7 11 0x10e4fd06b913b9e919899fe850959bd4e284954993d44d062cc4f676f92273f4ad0ed51137f92b5c9131dea9a7f3d16667b45aa7f0957d84a94268a14fb0b97c96683cae7a42e5e4ad7e7309529572314a50d155a54e22341d67a9309533ec23e4cf9ea1daa226ff12a1c54ab90fb44d7268a323250b3ee7ad53f842b442accf68a544690733d2a445413e50733d0b3d4bc7d9413e4b395afce631)
(k 7 11 0x35a264aa4c12ab95ba0c9495625488ab4715c888cf4d114238c65aa8703451a64c7cacc65139d85ca365635488ae5f67f083a5442cf442afd5619250cf52f095234b79488da288d5cafe56127070b93451a5fb3df673)))))))
(br 89
(br 133
(k 6 9 0x445aa11b115bae4568bf2864a80b247f972559aad12022ada29d045a5488a949ea22d55c8bf0d62ad7f250e7016492513a850d6d568cb425572234aaa55ab09)
(br 137
(br 104
(k 6 10 0x116116854cbfc234ff2e4d611a3a9dc1adfe8545adc27697a34d633a5a4eb3c4688d2852d4663a2349d14275a0aac9e88b08733cab969ae82d5)
(k 7 11 0x285091023899e276ef50c642c2679d88a8b79ad853d8f82ea54d5508cf2ad150ee49a944085d50b563212f5ba54d58493519f2f80ae42026b5b99e22c45cbc284ad3385b15a8b4265e930f954d3b33b3d022b52d22dfe28325019cd667d064a7d085a0c04a15588b1de93285aac9))
(k 7 13 0xb93542e6c684aac33a13170f950884d055a14546adcff0a099cd6ab6888d29572284d10a12e8459ad1ab96acf4111469f2b7073948ab0d73d88b557295142022d0935add1a49c446a85d49a857212624d428b12650c259210a8b2e445b549d68cbc4249d8b8d12756e0eaa1345fe284a988b46b4556bf)))
(br 125
(br 73
(k 7 10 0x1df1914b2a7132524e94b2f8c8a5a1d1380af433d1610f114bd139694b2031328a52cb69ce52445ab2f9fb146294b44e2a21d2f2747983844e824eab44bd1644c94a8b2f9fb159ec914a3bdaa4a92227ed5256220ce8ca033fa59190cf45a7f1115544c065e3bd3f2329ac0626b9)
(br 85
(k 6 10 0xd123b112e45e992113115c85bc45a35922268885942d106b9699e9fc458a41ccf64cf467963a991514b5333e6633d1620f5326a8890142b3ce6bf04ce833f8c85ed0535808b7285a232480a159f13)
(k 7 11 0xc5112bd1535c91513d88a24889a27914a83cb5aab717a439170c70b5f8689733328268c4c355a3071116a97a89089465aa44572a55b85e97297172bf0c56a98c54d2e445724bd7a17b535f9cd9e8b0a5629076484be66870bf888a580c2d7a324629e42f5162f65a730ad648bf68a759e9b)))
(br 133
(k 7 11 0x10152b142b4c57c8634bb2462a4a80833a0c92a029743884a22c549452c057ebd1723e5251255ec04d1a58d112e8e94a84b14b94a91134440511528f923f116aae44bb247c92d8884ae22f984b167a50c2261247862be4a5339166320268916835faac1433d7c9094bd7a25f2b4244265e22c79142a0c267af96289704b94b3d95c444d63e16e8b18b099ebe5721f2ad3147964897af60293)
(br 57
(k 7 11 0x1dd9e7d2844b99ec508fcfc4a98b2d8e86a9de3bcaea10d64b99f2da0b444550717a354c542cfccfa08629aa42cfe3b1906296e4bcb67e1725e96f3f41c9f94125e5acf9ac042f4c5116a6469aa324bd0714ba0ec518acfa0c245058a2e4a0b152622a4a9aab93163e464214e262d057a2f484b146aadc62a045bbbd42f9)
(br 68
(k 6 10 0x17aef2045e93a9fd04a08c58c9413c93af918a5b8c52de82d117b011019a84fd53359dec5a0c244057a62a5c12e77b1682282bd314d58c8bd2e446682c57c8a0af6023143badc5bb55a28b)
(k 7 13 0x284c50bd5097262be42853a4b850a7ec92e4c533862a4d17190c57c99f090cf9ac041acce5062a8384692a4e9dd9e4bb4417262be4cf29a0e5b85058af91723e50762a045c96eef458505f2c519ed1338c4809a211da4a82d18a86b0c52f682324b99d96c40a2e0e4042548d3bb459e24a7d2f480a12c52e52e5d)))))))
(br 75
(br 121
(br 159
(k 7 11 0x354889218fa26ab2125084ec4da2c3125445095095a1dca1224ab80af48490189855a562244c5652a89c45f6b90293613ec4e4a1d6020d23b9f46aa86561cd5a07d33ce71368b2417a9d2e6261731f3585cb0e5634488ae5f6bf)
(br 165
(k 7 12 0x10928656c312b285871913a559197f81c48329cd3196a86acbd661429d5fb440ef012844ae326895a733a85d1ccab1572d276969429d928a12b62a14319345aac91a234477c6676226d11a24bcff95c65262fc8cc54950b38cb5542b9092a84ad90a12494349225cc54a58c90911321172554ea52c651313a5cafe02bd)
(br 153
(k 7 10 0xa125650c64274d5968d58cb444452a455117d8ef1a32f8cae44b6028c880a24424baa1212ad90af43bcad494d10754dc048a9ab1997856e027519f2515b1523268b5642c905cc06164ad86274cf13a274eac91fe849014eaf536bf)
(k 6 8 0xa124250c645593a0e2796ab4442511898d17d8fb0d145cec52c4e32b920213635d4e324048ac662626ea12b492a2b1990af49290b8089b8c925454d59090b22c68aae26c9))))
(br 125
(br 97
(k 7 10 0xd519c94921859292e4a9a7433da2d58ccbc688b92acf23453a3460e1195e97268cbc94972bf3383892ad16ac9c10cd1274752963225497b16221298c8ab1ce22c50314e7298c92f44cbf88ae43a95667b44ce0f2d1071172a13c8a12e50f1904a8e24397c45ab3f)
(k 7 13 0x27c99a26cf14b4991624e7e0a145a7c8e845cce2289b3ce619e2967f1919e21e7f116a9332233f55b1421c4bd539f98d3e4645292b11678889aa9f419562233f19f4b27e4fd9f130f24393f948a5c64294c59fc459f2f49ae48a92780833e66870cfa9afc2e50e2953a2e4c633ea641881274b949cbe3205cb3d0b5f839972c597cce2223c691564fd4c31666cf2332f29f0b90844572ad15667a3e26bd))
(br 133
(br 100
(k 7 11 0x4caccc314b44e8247e42ab2821565d2fcea710b31c6822cc9390ab46a84e909274ea6ab0c6aaccba2f49d1d57ea10919592ba092b84925227097c9131e447ea66aa2c2ae7b090e72d90b145587d275212f64a0e72f0ab3e8e6a79365f99c34c1cea15647c858b01)
(k 7 10 0x6aa4c7ca12c511631612bd10940447c45724250121295c443fd2619e223e6134162850612c52e57aab24248692485420eaa10ea52c057a25488a02a50b8cf5f288b557254c88cac5591f6a8771568926dff2162cb499862a4a80ccd7a598c527452ae586bf))
(br 137
(k 7 10 0x1072ea5e39b245ca4c265a20eb3f64bfc4b5fe4b5724e8ff2e509274b61d4c528aa9a744e98ab913a4a8d13abfd16172bf33c968f918b1934696ff0fa1d54262835142c55c974cec325a4e93247cce4b4676184d24c4794b1122a52c644a94b2d5c8710ead111f2d82e9d4ee7d6492d0ff96c7c8f911848ce5b0d12830738884d0512936282134162a257aab)
(k 7 12 0xc9354931a2ab12d83890a32d124297b2490b567eff25a32438cb63e1095fccc8c9091aa62c66972f9585d1a32f47c4bc959c9192ecfc18a929c5929685f92a73a08a0a545cafe4f2b1566a86897a9d5f8c535515a092f3e49dc047fa5f1f968344bd459372f136bf0ea529c4a08f2344309c49dae50ed58ccce0ec3)))))
(br 69
(br 159
(br 125
(k 7 11 0x2246497a6322e97a4c226a3d057a14a83d0452b558a222d5113135caac354ab3cca541d8a4b44660ea112b529e7115c848973070f21ad221ac795ca245ca957a9f0bd5149d2e50e225112a66b08f2e51254cb93460f474f88ca23570bd215128f28268c1d56bf040b15923164225e9db2464af602324b93462a1aaab2a72d1729308a9c682978bfa9af4225273b8c86aae4ab2fe22cf)
(br 121
(k 6 10 0x1aab322618a80a94b33b8bd314b995880af4b922688b151247d1318a6abbcb368aac4ad42485415687d28501344ad599013459ec9)
(br 137
(br 85
(k 7 13 0x42ac2f93eb244e90a5e9aaa14045997a469aa52ae45f94152b146a8c95062ad117a5c91150507628bd324b92dc2fd4307a38b951cff14c5c9a2b7779cc23df21aa62a84850e25ca02bd83a7c314bfa3a8628f192e420547a0b14a64645ed048183850452c668ebd109a0a22c5479551ab1917b41242889a2a08d58cbbd6e89)
(k 7 11 0x85355a25ba34569a26aa84bf0ad5b856a4d022ddfe1dea1345aac91727f8d16a90983862ae427b5449bfc455721ddaa0d6677fa34831722e4ff20ed5508d52f5069f8c8a9ac26709f56a748a8d1428773abfc1dd1950919628832cda2d5648a110a33b44bd1193e6c2145a288ae57ec3))
(k 7 10 0x2dcab23248592ff14b95956315921aa2de9655cae325052d19255caca5957197f8853547ca12426c2565a225682ab1292f5062b28755841cbe7719232465092e5420c58ccce82274b923eab68afe0ec3))))
(br 147
(br 125
(k 6 9 0x93216ab202909a2b70ab629722e5194057aa51195e890a849093ead649722ac504d5af93eb7688d114755a84a2972bd5fc548c8ab172255aab72fda307)
(br 121
(k 6 10 0x2f4a12264793e4863e31502315deab24280855b1488ae45c956bd8ca94778b98c86ac644a4baa1141a2ab59315090c648cb4592cf)
(br 133
(k 7 10 0x13ec526ebd1f2c3068b14b98394118b5d478c523c3cc1d3e2dca53e5078faac50937569a205d6aa842acfa30d4256c944dcab928410baa19eb15f2c90852b4c54f9325157a30d3a1f2448bf5d20ec35587cb0d72bf)
(k 7 12 0x15664a32f929455b3c6792f33c9ecae5a1a32f8c88ca82bd141a9b44849a2a0cad7f0717e3e592142bd4e8689f2bf0a17cb268a17b1922a7cafd7211983a847cb25aa232a50d58c9a31508a9f244a3ebe2bf1541d7f3316e83947479153e5074f852913477795c930a65b94a8a85c98b377cc7d5713))))
(br 125
(k 7 10 0x4865e475deb72322ad8a5c88f10144cbc9f5ea945b9474f8bd2e49f24223da2b7af8a1172bd1731116e2851155b457e1a2b777c542857e2a6bf4be322fda3070b90d52e4f25f94964b462a0ea628876ab440ea71a3902bd11e6a972ef8c92f484172790e2bfa3b4622cf)
(br 95
(k 7 10 0x1a2ff0b32ae89141838d12e62b4755c4c5e85ca2280d1d56324b9172d14462a838ab59c2c067689565cc5626494504ead128252525908512927568c5468b3dfe17262aaaa0c245ec645ec04a08ab8c867a74234ce2eaacb996b460ec3)
(br 100
(k 7 11 0x46449642798f347cff618ab232c389a84495378592f514ff7987fb0e26ad0ff4de161aa525fec32ae26d124a465de2be15a50c85fe97c96160ad4e8a16a8ad7fb0c8c8fa5091f62aae26f925e2b46acbc55c7e26252499d48512646542d57783b9f4a126ead12544ebe9bb45feb3097b1632cf)
(br 85
(k 7 10 0x2ae338715c8b92f483b151e1f283b1444a0ebd4f859b45ff0b0b92168fc051952a2af31114491f2cda2284506023e452a3ca3a229f8ca257a3e42e95f44a3c90a22465f283a7d1f629012c2f91f3114b414a6aa251e4fc6573130f344e2a678d13ce3e345fe3fccf19e0e268d663e3fe272d23e67c660ec3)
(k 7 12 0x6ac4d1ab31666786ac54f9418b9106d5778d11aa5ea0e0ec31062e62a2e59ef30f321679a7d8a12f485370b22af35e89534425572d55986a9e689cbd1f3bcff13d7f9def918a429ab0706abbdf20b2bbdaa5cbcc5c9ab138a92f83c6586a1)))))))
(br 147
(br 57
(br 125
(k 7 10 0x8ba4c5faac2e4bd4f85ec64f309f5e9731749889cd45fa1489a42f3559873f0a0ab45fa85922824faf4c314155986bf8c8670bf61a7492ab41c4ad92a32bd9089f26a909725faac57d4190b0da3150c92e52634616558a10ab50d25192924d543293458707)
(br 85
(br 137
(k 7 12 0x424f308d50972688b96aadc0bf533bd3f6297e4b54113f689d48523e28f414467ed55ba24122bd354b98c85b993494645f96f4168c54648d55050b378c52e53e5fc1c0859ea85925c87926ea110950b244289333d058a24c5097a499bc5e98a858cbe43150a12719126d12fcce8387d0d1445aa892e56ecf)
(k 6 11 0x3e45f94110abf95c1c9e9a2484959589583868a42c52f4b727af91a3078f8c92e4d118a5cbe43cc1d3f0b12b47c62bbc4aa4213d6f3f4485c8d590c662af3))
(k 6 8 0x848bd3165a24c9f2f5363e4839f27920e17b257ca6d930b0b98a99e17a5ba245cc554214256c544db3d92f30c99582157f2b8383262b2b7992f3e4929257c8d583b2616c3)))
(k 7 10 0x6497e354bd12ab91a2c949c2c14a9d5e98a678bd24c9b50915136cf64bcc1a2b727d72274d527cf34d86886ab462ab722e4aa26b949bec949726a8d579a261aaf93cc7cc2d922562dd730b5f86a9015ca945c8754ecb9226d568c55f6c3))
(br 125
(k 6 9 0x5c97e344354b93c93a935bc542e53e5f8d52e45cb456f07192102796288ab45115c88a8ef4eb2536cf)
(k 7 12 0x5b86ac4d1ab308a94a41ae4418ef9db5626c33cc26ef95b88aadde621290af53621c5ba54d135566a1090c95011450727a4ecbd92be5361371533de62423fda3151fe1ab1977be58641c2de424267aff1aa356430b59b243451333d17599864ac2754a8a99e9b79852a6c909426485054abd8088730da29d2e616bf)))))))))))
(br 93
(br 132
(br 90
(br 119
(br 103
(k 7 10 0xa1147390a3b5850a0d21102a38bb2c11e21a99419e440942a38ccbc5b9969992f1725591f11618a90c640a85472b14217a99434ad2e4478774b84e9031941a865e156ad0812a51eb988c4c4c9135c854e328f5e897274a9a4454ce659a64a3658632cc4fe82a9a5f1310231a8d431b)
(br 89
(k 6 9 0x4ac6c50b2c9ba5a116cb4144b65f13379fe2374b12f5ea5a88cdc4860a32c9e6f1968da2297a5e1699)
(br 75
(k 6 7 0x44cb1222204b9978951eab18d98c18c42e5f2d4c91b5ebfc1c481518afa8d0b2bf1388921254f52f636ab)
(br 138
(k 7 10 0xf585a3c42d42cb0c632c509ea8f858cb7fac4568a342e2225511162f58daac5c94d103615082a65ea15684bd059b89555cae22c304591f493d4e2888f519688ab43491b888ee954890d216958838dbd441a2246dea95589134145497b4b20b3712a9d25699a268f13199bfc28d521dc7aa0d2a0ba835ec6d42b7)
(k 6 11 0x95b2cb12f44ad3344c3fd1b4aa8c8891b348f5a0a0d4223c8c9ea834c8770f541a5562b71420ee95256a15b89551b0c1624ca56220b14ac46263d636ab)))))
(br 131
(br 94
(k 7 12 0x44c3da5e811568d9feb1026e4731979524bc7b30d2226d630d07b489021ed321fe9926885246419369932c04559273d96e22f4b0f7234c95230c3f94947c8d62f5156202525628f618264f658c8cff3f84365e7fa653644c978d2995ba5495a968ca4608f266267f2a59e0a5c5e2623e467f3d9860f3330ff9985d8da0c21e7b4787b4ec4d6ea1)
(br 89
(k 7 11 0x5ccb51143aa448d7e1944a50d3386b1c4651a61f230914065a2e62252d230e31965cbd0e4b496c8dfe99091102a4a84fe24410f4b65a643d9465f8fea19a848cb44d5222929ad2c5bce32f4cb2c89a661d4812666a20692a18c8b90bfb5d251b0d5a49732b0671307140541398ee96a2250c8d52cf)
(br 84
(br 97
(k 7 11 0x1164a9c65a1dc38a2d425f0ee50b3c67a1e19e77919eb0d1629e82fc3c5c94283978ff21c2dc7196a1f292ad2a8d8879074d0bf5f1aa4b5115ca1c2faae273f17258622a48b17a9421162b47143c3c8e3fc889eb290b9af8712161e8721e0ba772faad2b2b)
(br 85
(k 6 12 0x23c9512b8e9aa05f43cbab92548985f33e9671a0895589dc8ba461fe1dec2952e6560ee5f33e272d22e9590f48e9219f132573d5c92b62c44479174ad62f5)
(br 103
(k 5 9 0x256a30e24455a2352d4457228d433308723ca119c4c2b49921c56a8c8ba3e92888a323d4323)
(k 7 11 0x95a472d1019a86ac66925244ad86224b5355262652d0f446564adfe0772e5ab4b4444ae96f50712c4d52e66689cb62e18a80cb4f522f112024a8879de1a2930d7aac646870b0cbc88a2d17998d5898f52847ac6c2c5eb0d3fc56b57061cc20deb1b16155652a68a12550196871142731062c62e87a3cd5a4cced6b7))))
(br 134
(k 6 11 0x4aac4a095661917589dc389174a8713542ad1738ac4ef231172553226695d1d1748c619338ba467758bd4163335b8a32325bccc4649b3150e5bd2e5e7f899678d53fc4cb3e46cb)
(br 139
(k 7 11 0x2fc8317f4319e3fc4897250b3e9633d7e55ccc25a88a64a15f957130b15085b9573316e314b73d9571396851add1b2e496996ff2ae963fc5f87f2fcf67fa64b191a542267f5086791a3f9dc678cf3fa845199ecba58ff2fc509aacf2342c295888cf2c5427f9182aca35c9dc89889a66cf38a845883da75aa7f93367b2e3281)
(k 6 10 0x14b91a642c6949ff234c9ec898737f8992e6468703dca49951adc358be3b83bae50e43cf52861a58a1ed6ea194b0c3896e0b65bcb4f54785f16e8516277879feab))))))
(br 137
(br 136
(br 89
(k 5 8 0x1325c8b943cfd171324688754cbd0b1425c88dd052f354b928552cf)
(k 7 13 0x1c4b1aa293ae4a118a30d432108d2845f8ee509272655a7b0a13d8aaa84a6aaaad93b3e2e81162628f6859374fd865b92318a5bcfd5605867f234c9ec8d8c582a52c315f9faac1ecab9fade562ac62ade48e562acee0e2995697e7b8ba545f8a131461ab4be45c30d239fa2f4d5253d55447ae44091ea167aa43fa165b848d173d87b679fca907b263532fadd42bd))
(br 101
(k 7 14 0x18a0fe950febd2cd320d2992c50f3f29a4c96629a8f5ec2c264c53d8b788ca4f234c98a7b4787b2ccdf1710259859a657a2cc4b96f59c2c2f92e2468ca6566713150e12b4aac4598b325417c655997b1949caa20495246b338a644ab14f72f097a857a4be2a284c53dadc1fc3dc9c28ce31740880a329907b5b8fea15e84887f5087b2b533351374bd53489374fd2f4cc6566cf)
(br 94
(k 7 11 0x2026504ba1c2c51e7b33cb332c6449d1e2546543c2ca9040533193d9522c4a95582c4fe8ca3d862a459a644ca859f1b13248867a4467a660217c7b2652a27e93cbc4bec31512f4fec24f5191de9a7b13a0f22ea3e9a1ec778db3d42b7)
(k 7 11 0x2a5430953996233c67a3d52254ad40cbc17eb3808bf86b542a5861c433ca997a055a23cab33c9790da6ac56e15620546b927e9388f919664bc5ba3d9ea96a9dc33d5225467aa448a02b34c880aa42acee955b8b32a4b114124552b96acb440966204b346c5f9024a84f59cbcf6255622369515a51aa5864dc9a881a49198dacc10d1e1fca323e36a96791511b959ec9791e2a65d67aa56ea1))))
(br 133
(br 89
(k 7 12 0x4047a943110f54a942cb196908829bc889113d636878791b32dfe43c82a3628a5cd24bda5cc45e9423884f25d9609e4bb2d73190714392b019784dcff50cbd115fa644c8549c488996ad40488996b9439494057ed5)
(br 75
(k 6 9 0x18643d571111b4bd114c9110cb98c6d2b211428c9ea52d4f54e021624f5032b3d4a1888a16588310141994658cb34a8532bd)
(br 61
(k 7 10 0x20d32a132c988a1132f5a1838a6411f432fd333190a2c8d834a92b123665a666226e5f907311318dbd4cb8b8ff2acbf4542661f2395a544c50121ef54a81a50612511a4a556243c7a92395a5446531404ca8f4c820d6e465974d0fe8da5e9925e95a7a27b537ac4542bd)
(k 6 8 0x11b0ff658998dcc4888ff65cac6a9eaa908f2648887f4ca866209b31b2c998088f7aaf46a95a2c4a1464f55e905286285072f2fc50d6e65a36f58b94f1aabf0cb5ccbe5715))))
(br 127
(br 101
(k 7 12 0x2f49aacd0117a4fc51d4d671902de42388953da644c98ca398845a84a367851b3c509374ccd428c872a66f4cc65672b08699428e1aad9a828d32d545e321fc3f9ec3f936b14a8509226a8914ccd458d3f4cc65661fc9b1424bd3258c657b23)
(k 7 10 0xb116699918b12dc9aa3218cb74aa66572f24295a0a2556226295a556e464812cc52e568caa59e133011325b8c72b2a44cacee71b0b3979aa25f019189896e95356572d202254b3958a926c80c66461669504dc8d2b3115248d37011061950a40533198d8cf46c4a93150ccd6ebd))
(br 145
(k 7 11 0x2c4a9a64546a655c44a48b34c847d852988a845492f50a22ad2524c9562ad52c512f4b5466a9422cc62a54a988ae44bea68d9aa46cd53b94226c429331b5ec0433d5226c7b4c8ee1524da144da5e995ec3430cab548992550d186a9568a90b2d0cf6b097a54a3c50d2a48552ab888c5121a2a72a913954880ce57a90d0e36f5)
(br 103
(k 6 9 0xa14e9732f3545ebd43b97a7ac34485195097b1b21a7a891155292a388aa55a14671146a92dc1eca340c442a4ba30cf22cca951c6d4216654c45732b)
(k 7 11 0x2dcc31ea950a1a55eb17434a49062556250932bd020cf258a857a7a8619624caf61b4d1492322e68699978952e4509734961cac869532028cccd7a11151a375317b33558868f5405195ec6c314b997a226acad869725a889aa2028ca657a2028c9112851995a64f6097a872b1eb1b43943222485eb1b37a6488b562eb3))))))))
(br 106
(br 135
(br 122
(k 7 11 0x48c67a428b12138846a8c1e6872156be40e25bd2ca1a472155a544a92213546a32b38091b1434a9672390a6495aa64d64642c95c1ca18f629ea198d061c557230ab91a5d2a2644c93a4ac5c287354192d4ac2d66b10799084e91e4aac4a2ac32128844656ab222c30ab58c8e0e0824aa451112a3c9c4a194395c85f246d0b24258c8c88a3566a9)
(br 136
(k 5 9 0x246f905999ea92fc4aac6aa2a58a12e59a345fd54599524acb5732b)
(br 150
(k 6 8 0xa32c5131664a92b44d53610ab0f255a56562552e83b142a69790832c85665c84c995621c50733d5319)
(br 87
(k 7 11 0x4d4b30c52e646f9067aa6c23e4499562828d2459ea95c8a93e58b130654c83b8651e4c7234a8236634ac8ccf8b89507b5f89546a656701065909174083dafcb9598cf54c648b99e244a911a54acc54d365e132489624bd4ccf22e67ace361627cadca09672f13211b4154b3e2625e9aa644192ab10995f8318ee4ad44f27f097a4479254b659a34c509519f2f23cee2cca09e55a18cb383aa6470d)
(k 6 11 0x121244a912f4d532059d04ef2344c679672b5489544c328ee25e56839c5630d0b19184bcca992c642286b159c044bd6611397acd6233d5319)))))
(br 95
(br 92
(k 5 7 0xa326648d5e4cdfe25f2789c345189528e221fc41d164accd5f1711a4c90211385abcc2f9)
(br 88
(k 6 9 0x899fe1ee2e811234ad17999fe45d211fe2625c45ed2aaa5b3126280a5a95c8e169525e9184cc8c8ccbe260fe9526c9d8b9234cdfe0fa4ada44e9dc4acb51129e8bbd616b3)
(k 7 11 0x91d248591721ccf89ab42cc969ea20495b2c5c2cd5e216927ac366615e8122e24cfe952a23d471a2ace460fa4aa8c4b9462cd0b2311a62838b3ca349ccc51a4699cb5fe119404568cb3190a2c486624ae46951274995e959317abe4989ea80846a334915f1725b2b99896cc50110b1990ace162542facc8b13f7c92f4589fa5f1959a4c2468bcc52a21731465672d12a7c91742c3dc851642c8d59abe2699)))
(br 85
(k 7 11 0xaf2569509558858c662aa910e4b52af924615e954b66280862aa6332113354867be467aa69611e2e4a0aa55f3325a57a452a0479c666951ea2452aa958c1c11af95c8af15eb90be57a45164b4888919697c8892341e5a3c90a48a3c2c4912f9f245e0eaf4a8b931412aa33b888a5a95222c52fcfc3e5726287786a328f0ee2e4a0b160e8cabca0a32234915cb3d5313)
(br 75
(k 6 9 0x21b1999cbcc30f92ce5e4a963231628c8b316719498f9172b320e316569596bfc57e464052b2632d466421964b443c6642991fe297494652d97ac5664849512b2b3d47acb5f30b)
(br 140
(k 7 12 0x51b2c8b04f979136790b33c1c48519596ff90865bfd46b31322cd46b90ff45c65a75021969902fcbcff49946850e29d59ac4579ea44cff2f85cccca38a8930fe90c2c51bfd6648c5ccce0ea90af8399e21d1328d6643449acd7221c5989fd059f130b9838b333e273328d528d)
(k 7 10 0x2e501434f92a4132ff41df215f0714983ab448c355259cbc2bd324cc7f2bcf228288c1c5051183ccd5295081a489598a1a2ce02a302bd7317408af2652a26566504a317256a445c95a75548ad2e4990b9b095a1ee0eaf06faf9494fd458bc45f313))))))
(br 94
(br 80
(br 101
(br 72
(k 6 8 0x1314665e33e271527a8993d2e88f889d4778c620c7b5ba541bc7b5864625e859ccff568950f637c4e22c5)
(k 7 13 0x7f8e68996132d147796e48c91bfcfe950971ee6e20dfec51fe9890b3be8a3fccf1ff233fc1433d073fcfe0954167a56c4d075b888cac4bcf48895a8a9114aa0b318592b1942b62a4468a4b99f3725698c15de415158c87cc5d0b11f230932f3fd1b1ff07629e44166283883adc8096290a6c3c9454ce6eef4669a42c254ea254f6b712a82bbec29d))
(br 131
(k 7 11 0xb72924ec3c45d8a3d5062a692790fe8cac4628771e43c8ee9d18c479567fa0d6e9512d43e920fe1fec27fcb44ea530f4acac8c84ab0ccf87c6c4788f11eab0fecf9684cd96321fca92beb2adcc587c4c8c9526294518a8f18aff97935589451565151ec5899352367f9fc4447947b152b23)
(br 91
(br 137
(k 6 12 0x13d122ad09d82d84314e7110ea1dd2b4d0e63d8fe31426f432fd14f24445d1654a8ad585118298a7b489614ecc42aca4cdd5a4cc911fc77b0c5487be41747d3d83c9751e0ae7b0ba8f8d93acf)
(k 7 11 0xf907b82a5e416224be8aef0957c99f0f1fe14d3ba548ccbddf331ea778ff12a2ea4456a9a8885d18a732f9e44cec2a6a76624dd4b2329bcbc4bec3058a9271314f52b4acb44a9eb0f7cc2c778efa18f5465069989114d48c3c879de7321e3c8ef48a0cf64cd9f1b))
(br 86
(br 137
(k 6 10 0x55ac25d07b479cc45d0b398afaa694ac22c68b43919fc9a91b5249199f618aaa43993f3d9f21fc8f9187c9cd238886f24c7c94591a3c7b25e5e25e36c5)
(k 7 13 0x4452f56c12e67a6ca997cdc416862a65f49315190ab48e8633e6ef509b2a4c5958a912e24cbec591a36ff12b8783cc3e863165e2c462a2a7918a0f323a2cbc87a5f05a484792f2f89798d2e791ea8aac448e8a1fe2b059bc2c46d6252d1b4665e14195a8b2f22a59d0e0aef))
(k 7 12 0xff2330f0ca9b3bc41891cdcf64cc7fc850f3cb1443e9a4641ee9b0fa786f18a7b398f512b6113654d36463d433e6648a6ca90f2c52e92f33d050f667c3c3fc8c8589bc2cef43d233d99e794cc6c629ea89859c3dde314f5858f5105899fc8985761f2b4aa2a43deb0b0378ff2b89b1446d133b862a450f95858cdc8da570f2bb057abbcf62567abbc4d9de62a447aaa51f11)))))
(br 85
(br 72
(br 86
(k 7 11 0x216970f643d0b2dcf221f0b82a547aa5691891bd6868c9fe2674146523838afcad5353487a6f110f987d0e165f28285a3227e879ec20a739f97d6f1320a88a3689882c442fc9e2a46d2e1e43cd05f2ef)
(k 7 11 0x8510a29b1386adc42c8dbbe221756ef5042cf454e37138691146d07223230ef3c92382965ea8f14180a323bd0120277a0af54651e216779ee225050111ef505f58a2719838b0a224669b1320a0bf1989c5489c1d6e7d0ef18e1e3bd1e3d42a70f0f28f7ac2c82896a0a7b9e8a0a0a7b7abbe22113afa47278391513344e83073e443e560f577c6d063bd0f899ed6e95))
(k 7 12 0x8d8c33e43ec3e0e1f56e0797ccf486a024458b134851ea90493bc80c3d2a2623be33511243be1a809ea8cc3d1e02a6468f3ebd477a56221f47c8a947ccc7aa325489531c3e0e10a4cd231eb0f3ca2655089c3cf2ef10221f073e4ef42a4c85a26879de42cef3ca5c918554361e0c685c3cefa0877a1e8582a555ab1))
(br 75
(br 88
(k 7 12 0x83885a6636f510f8090b4ccb2c3e3243cf510a4c841ab2852269987c6448deb018d897a470f3d487c04998c387c660e65085c05051de2166a3be030f8d9232465252757d870f83a5410d31c3cef44c43e1a939788f46e1641c8399c32a4e461270f20e339272312687c65fead)
(br 72
(k 6 9 0x21689c4418e470724618e1667c6c46d074a9014647d216f54c9193bd0b65acc8ca464659e85843cef8ccbc3e927238690b06f1ecfb234791b0f32326277c1477c65fead)
(k 7 10 0x1de28b2f33e2618b214cc20a62c86331b7f8c518b45232464c5979f2ff0633165f0791880c6c4455acf21a7a98a80c8c8686580832d963221d8b2f878ad3d48093140642651ea80c3c3e8ca62cb42050e3c8c590c649892b25f1990c161699)))
(br 130
(br 76
(k 7 9 0x486a6ff44c2b5223f890cbd2741c2c3150f3be5e111488ff138b8cb26f2f14597a0e167b15aa28ad3f94524ecb2331b0c695cbe16262245538c9a48cac5fe0859e55b49111a4bd61f2310f859de43dea2463211b8cbfcef43cdeb3)
(k 7 10 0x464c5246f522659c444da3612a41cc616254c589adc77854e630b2167fc8cbe27aa9c2c978b788c4c7aa32ef3d91b48c9bb0c61bbc5ba5e8dc4d9e236cf1fe5f16e2fa2a316462dd9f132c22dd1367bbcdead2327a8953d62213ab31f4f510a956587f91e850f63bcbe911312f9133bcf61dec31ccad94589a9323479e55ab1))
(br 135
(br 60
(k 7 12 0x10724641d1e5b9320fa9919e3eaa43eac50b0d0f64356e1135ba5683d25329512a539232470716254c451e46c2468fa4c4532f520e46c90be5074cb1454a267aa1a314f511f45a191322258c8cb711ec383886a54c50de61a1af57c854d1308f48b0d0b9ea1a951de435224cd148588f91bd4f63d47aa459ead)
(k 7 12 0x4e91e2550a0f53da3c434f57c99e9b5ba44888f53e56e42aa44e8953d432a74a94783be1a80a331b1870742ac496a92226909628525490962658698a09b97a0f2d09d9199e839960248cbec6c4e91b30995ea10a7ad3497acc4365f0733e3299))
(k 6 10 0x852dd0711b0cb3947832a759620e5f42ac4479967a85bbd4c59c8b746c6b2c50a9120e21a5f9788da5eb37788085f2dd225916e404912a9f48089d58a42659a90b7a93112197c8d8a99))))))
(br 98
(br 84
(br 131
(k 7 10 0x11f11439febf12b9190f45c3987f1c5722532b45d1f23246ff50a4c48d0f3fd42c30f9506261ff2b1ff3f3e4c39994352d132572330e1e23c7fa1448dfe0ea7143ca195cb438986f527e8b90f95c4546ab)
(k 7 10 0x28428d43111fe89ab4568f54ac94a8546c311b90a027a890bd47fc650625b2f4457e9907ac86361eb1b44546ab0c3508792fc77aae722865e11ef522e61a8489afc1c61e778953bc11e429467b0f9592389aae22f9))
(br 124
(br 80
(k 7 10 0x15f4442551e7fa2eb70b725f0b3fe1e13132d077f98e469905f9614c5467183895bbd132fc95c3c51a265fc8e22ab0b7878b724699a2a52132ad5590f48ccb0c6b7098bfe4687a665e26421e9330e4729246ff22625646ab839e418e0e2de1e22eb7478263234ccbc2652b077f8ef15b0f21e48e2643d47110775192a89c1d5685)
(k 6 10 0x25cab23422683c45564bd213182545538a8d213d455c457e10712b2b3ca4293242f507accc7ac8c9e10aab95c461e99))
(br 119
(k 7 12 0x24485a64908ee46deaa111150932ab1214c8991eaad22711489112229955888d243b92f46d3321256222b7488ab42a5412d90a0b114be56242ab8d897cac55ab6273f509ec3fd4650882b2ca35c92120a9325a8dbfc90a1f0b4c91b12b1109328d2188a655697)
(br 74
(br 131
(k 6 8 0xb730c969728d25a5ca5c869febf079499412bd2d44572ab24648dfe4a4ff49831c3d6e2530f618478ceff0f2bf1870f55851a263fcab99cb4559263dc8e2ea1)
(k 7 11 0xbf12b3c9221330b44c89c5c4be7e4bd1b7fcad4253c88cfc95bfd56222a15f9ec186a3222ab5c8404ee88aac3dc5c6593f1865590b0f88cad42285174349b11a559211fd42284509571187cac434ff9783daae22bf4cc8c89a728d8a12e62246c87c455697))
(k 6 11 0x24612ea32de1e9115625e998584bcbf4cc842460a223175084fe36a12431155888a657f133d9211330b1424bd330f4b849a84ab0ab50afc6597248c360e8b)))))
(br 92
(br 101
(k 7 11 0x991624587fac5669d1de918ef2ce1657c38a332f0714665f1342c232a397bbd263bd9e971667785989ba332f77a4c1c4efa6ac53a0a348be4488cf3f946b325e51bbcea2467f2663fac442c95c8cfe994aa847f897c2cff5990b28e2e42c51966b111525e561fe169333ddf05)
(br 136
(br 119
(k 7 10 0x44c950fa28cea28d2aa11452a9414a88da548dd167a516262ea9544d1b12a89cb546ab0a33a83e656ab1670b256c34ac3c3d8569471525d2612e3da44a355843cf68d0fe51a1e95618ad67855d34a3a5e5b25cb30ea56b3e2705)
(br 84
(k 5 8 0x3e4b34ac3c4f65a2561e18628d0f55a56560a3b0a5647071f2678cf2acea284c30f951aad2b13)
(k 7 12 0x2fc8d03dd46467f15657e5a91c1c6183daad1a2469330c918b1afaacab0f25a918ab266bf8a92d87c2c8a8cf44e0a0cf3cc155a43c89a563fc14ea1278290540a1e7b45491c1d1a02aafcfe7b08d91c1d0f4ac5c4a90541d0f20a87c5d1a85acc12f91c1d133a887b0cab4a889aacad0c34b9232ab1342d7e44c1de9e87c2d569508bac64628b0b5f858d55078790f2fd1355a34aaf9)))
(br 131
(br 150
(k 7 10 0x9ac4c26a8d32831a8487186558c6a33abe45889326425d0f38ac53a264a13a8712651ab303ca4d3a468ab186a33aaa480a6223461aa6c243c1fca243d632b9c8c345c2c57e5091a155572b0a343d426181dd86a355aa4ba17e7f1553295)
(br 87
(k 5 9 0x87a329323317266505528baac99846accf92a626cf0c613a8d2c62e7c8755496618d2b23)
(br 80
(k 6 10 0x175228d27467a2e7c8f92cc2cce29d9a9940a3559f48d54c5443c898771fc6351c8df259817d5648d86a3549d45488ba4c51a66ab5f854a4cab30e1e22e59d749d9193295)
(br 73
(k 7 12 0xa319f33046a82559a91722e2a2341fe563fe67414aafc4d5418988d50457d1b3595c3c2c541999338ac642ac8d54850556a32c440afc8d2a8972fc8d4e8512a47917e5894b958f68da28550635f8552a557411e43f966998b387a352b2308d1c6564ad170e21c53a8b3e451a66955f81c5628d0aa4688d274ef0d3e446acc9391a17e551e4fe9591845c5c4be2699ace3365)
(k 6 8 0x45c15a8d99b3cc309d67c3c3c92e10fa2ac49546c8c5890f519354555a44ccf1629ac3d1a234a921c87a828c952a33a899d04234a991c3d2aab)))))
(br 141
(k 6 8 0x33e26ef2a455a54779862a48ebbd56a31662cd2a990a9226ef558a9569234150d25446a16b321655bbd32af)
(br 86
(k 7 9 0x46477c14778955f91733d1a82cbc3e6262fcf98b87b256f9878ab415df431f219ebf4165e1ec970ab99be6162ac40963057794107b3e686ab0a92365ecf0aa22e8d4a8ef82ac61e772463e61648cef1df0b0f697c4d2644d9eaf)
(k 7 11 0x43c3bcca9713abf087c2d6677c14951de4aa848989512ab33e616af11916654c4cef9689915257c4ad2ddec3508bf17e4361e7717e950bf409c47c98c1dc5f2569550aa4898afa9b158c85b829054bbbd2612aab10555bbc25695879df2d22e9587f4a9520aa812a41fca995a561e43cab149229029712f3377a4e72a3))))))
(br 74
(br 135
(br 141
(k 5 8 0x2170141c9720e9593a9e8ef80a8495a7b1122e91a9a45c59c2e7a2ac97234a120e919c66af5)
(k 7 12 0xa1959ff491ff0143425c8f1ee568290525c49a365e26e8d256aba188d7aab4a6830a849d3fc46c35f2b70f92cca125e56235ea4ac859869725e3dace6e038be66691bd425b4325a8f7c92e0557cd4d233dcad57110f94388795810f3d063428569cc633bd24a1986f5afcad564bc4e9417acac5354f554a48e34b9a94d5264e0ca85a8c8e1b07))
(br 85
(k 7 10 0x3e62677d0cf51f21f291a3e5625c5f922909ecf9899314dc90cac90c4ddf111de10a90bbd5e45c4545f41bbdea0c72b21677c85431b13fa0aee11e5fcad0da390d9192d2fc31abe2e2848d2a5fe44447bd431abd2307)
(br 95
(k 6 9 0x12345c99cbc91a2e45cf7110a1a667aab411f3395c466f0b05790b2310e2468b985273386c1c265339788724c9688d49c5e0eff)
(k 7 11 0x4445791e83883a4dff3328645c8bd4e228d8f5434ff839fc7aa223d6364360e7f87fc1e5a970a6c2d0720e5bc5d3a267077f94d2651345c809ea83a2f1b22e4c84ca2e7f83bfe4632d111df4d097cae167f8b377a6465a2291a362ce7a1fe561edeb179ba848b9ea958cba98659fe6e16e9103dc5d2b0f753889fe2632c4ae2265d4c8892165cddde3d63616e91cbccb46dff05))))
(br 89
(br 86
(br 130
(k 6 10 0xef44485a3677bd477b2c0bf433f83797f6f859177790b2a7238790b43ce60bf2b7f89b07b87c2c37bbd3b49)
(k 7 11 0x853d4979177fa224fdeb231328ba2246d0d7ac3c9790791a1624d3a10f42d1942a1dfe8888dc8dea9710f97899cdca4c3e1643e464c87aa74ff0f650d1132cde444ff3711b3f9ff2325697a227ac3e2ea109d4544e92f7f95444e5e9194d276167f9190928d43c3d9234dcc6a18ba1692050a1f1742e8a8588886c5d2342deabf))
(br 66
(k 7 13 0x236658ff51a1e06f4ea367fa0cbf3e81332f41e1f2d1fe2fb2ccb1921e48d1943e0e11987cbc8784692eff2fd0f91c1e9265c3446d074b97e232434bf465332f46ca2a470787c0442e1e6588797f238392310637a164d6470f8dbd429305878c6778bf41c7a92fa9a370f11146e1e6f9183d61f110fecb1ea4ca0b1b8587f2226587f1eaef8d9bc21e73a2a6e48d0f8d98e2e25c6f4150746dfea1)
(k 7 10 0x22e7fa8c990f5519330f13248c142a532bf2845088dbd6223882230f7aa1c879113fc5cff51837a8410f86c8e0e3bc85a470f8dbd5328d11348d2628449afe2e45cff5187153477c14a16587d0ca3ea4ccb06f8dbd5329d)))
(br 84
(k 7 10 0x41d1521e5b8be2dca38a855d260e851071f283c3c83aad0b0d0bf42846d062fcbe5161e8583c048c8852bc1deab5196f198a84295e2de1e8315e8d21a7fafc43d0a51d1757aae0e7d21e1f69a48d0f0ef55887aae467d236224641e420d0a389461f238d91b106c32fc87aac4e8f22149d5f84ac6387a143192b2f9f5561074521f4946c8e0ef5)
(br 119
(br 49
(k 7 9 0x32c215422854643d052855a41596810b787c343d44ca15068787b45426b4d87a15421427ac2d2f1b04ad0aa1115959f6221f3390913d9154154641445d47499ccac8a9f343568ad1153eabc4c91a4892ef50c228d2142a8636ab)
(k 7 11 0x236a125d0a2dd0b4ed3450a2a7cc5c2743dc6e9a0f74d5b85689d7aa1af98bc3c3e95a1eab71ea25e92ad32d3b0506190551cac4adea3e693435687ca848d1f47ca42828a387ab62244c831ea8ba8e36ab1268787b4642b5f30f8b817d431b444888a1c5692ad558a144421f493d81270b8ad2672ad0a13db2e0a81))
(br 124
(k 7 11 0x83a1e8532c1c4ee319966513a13141e47172ac5ba0e43e9a8b907559dc6582fd261e48cab8398d0aa1222658558730e2ab46c461e2ad0f08d43a1a23557238382ae0f2321a559430f038c3d560af2fd564d442d254586c8e0e8d31bd41de263d51341c4d6267ad4c214f532e0f0d196ff919110469dcaa2ad172567718d0b490ab434e21572ba49490e34329b0d31bd61ead)
(br 64
(k 7 11 0x22621e1f2f46c619569190f2acbf48d0a25f1915638cac3f8715588531c8d26246ab57c1ccb10128d1132c42d1382a1e88996ad11b13789c445798c7f42a84f60fe428ff49a2210b0d4055e8d26aa287f18d0aa10a4a4c3dabd11a284d8c7451fd42bf10a21542266a165c660f17)
(k 6 9 0x2fc45e9613b33418c34b85f5587d234579966511af50922fa1647070fa568ad0e2a693b072bcca26a8cc6d072dc919133dd250a22e91c6c18c468e2ab11a8791c1deb0f))))))))))))
(br 138
(br 104
(br 84
(br 85
(br 106
(k 5 6 0x24c8711eb121e6788b2455f130ee4792244d730b1461171306d43a8cee53ccf16289cfd26fb)
(k 7 11 0x930cf1de834b1fe12a778799f131113d52a45afc4a8ff49ac42bc85c457e42cfb3bd0746d6202ecce0f4109383c7446e4617c51445064952149c2c9691b28ac52a8f1133b9223bd2624c915088710b50ddf2105d50c4cfa20e0c6917dd04485f699c7419c5f418f549c2ca0961b2c4d2ab70ef478a09f73f16261c3d0e27f1346c3bb0c4991b3bc74bb8776185d2725146e3afb0a11e63a61bd52aa3))
(br 95
(k 5 6 0x23cff1162828543c1c09d42a1e0e2230b08543c1d1eb1)
(br 80
(k 7 10 0xf54752a1f729518899466913a7f9d55a931138d87fcbc7fc8513568398fb291f71b51b0c44e6e14697c1d1322673948952167d9751e52ca5c2cf50ba47bee36296c31493cccd1b236fb10649c4dfeb7)
(br 125
(br 60
(k 6 10 0x28c4450e8f1173fe0e88a4c8d91156843ae546c315e30e361274b8394523e22cf157499432c44aa4d1eb728224677a4830d0e679365a28e222574f57d3f3fc631d489b3d26d5)
(k 7 11 0x7ac1c1f51f1118c588b188a4cc31ea3d4af86899a73493d5fe14442ac51eb706930c6327e8724e9288a5ad516223c45d1eb188885d5c474af28c851304ed5d2688b0c55caf4464289b3d5a50cc344c89a2c58a3d6e2ae932af2d11649a5b1310a36ac5aa6f))
(k 7 12 0x11b3556e2e4d54985f61c1c34885589aa354ee0ead55cc2c5b9aa1aa935cbfc9693a11e6acb4af1aa9d58888b55862268cabc89cb43a8a3429293fcf54a9456e2233328c9dc4c24a6ac8d1e3d5171eb0d35546b1086a14b11ab4b999463fd3b89adc2b53a5c8b77f842a2daac3022d865190d42cbd4b1ab1383b3cf30f)))))
(br 60
(br 106
(br 92
(k 6 8 0x49afc679870f14193aac266b149c6446526ff22228c1fcff32ac526fb15e879624cd0f1fd5a489391f4af2ad270b)
(k 7 11 0x499f4559267124a10e559271925739524fb0b13324d7e7f8937da6c29651d461e48d192270f524ee12e51c3cfb88885a270f57ab4839f609b92c2c20c5fb6bee7224eab12648d1e1f57f0b17eff23a0b63f947511465f126b73ebee9226c9728c1fe87ced5a6912341d0b3fe9228c779d95e499f632b1))
(br 91
(br 88
(k 5 8 0x8f0fb8d90f86a8ca121a3bd362331b3fd421139b9ff051feef499f42870f3ec779dd1ead)
(k 7 11 0x9123ca1a26a71de42cf9939413e5f6ab1f61414469e9cbee3643cfb7f9494444993321ea324eee24e973955a5442e4250d33a5848af62642c46e17430ef9ba367fb0c48c4e0a223373fc86851a5ccc85a8b431224ac4e1e0c7370c733222c344df6ad0631f6bd2625da08fb1f71b3fcd288911113a6a2337133a5bfe9212b3be173721642ce71b0733e926ff8c8ab26697bfdf2a1))
(br 86
(br 85
(k 7 12 0x43c88becf91f6839058890717afba0a3a3ed0761887a5c83a3d627cc9c1630743e76508552267d5ec6424eabcdd1e244aba6690a3e9e7f9111119bd0e1f0b11b1f3435087d5147ca72915e90515f7da172128e22ef)
(br 97
(k 6 10 0x11f373fc44cef9b90b222ef5ca3622c9b3bdff050ef889073be8a465494e5114bd059b87d7fc3c43936319397789b3bd421de8f5e89b42c9bbbe22fb)
(k 7 12 0x20b0b1ec4dcff8ca16872164b98c8590b3bdff49123829134e443c1c18e6e23d734387cec3bd0b479364bc4418e4646e163e62e2930545dfea110f44cef9790f3ee2e1f2fb9188997c7b4351b8585092e4b3edfebd26e869050c628e570f839fe1f32720e8dc64829f343898349f29b227192463193734a3a7cd0df6465051425e92188beddecf)))
(br 81
(k 7 11 0x4148bafe0e223177dae4ef1054a91926cef4eb3c4e8fb8d90527288bec82bbd72c311123741839f62e61e43c9d7c8950f938d2e4e52e322728dddc4e5f27ad2ddeab25e23c7f13f9dabe4365f19839114344fd868bc6df62264e60e9287d2774345deb4513ab922e7ac361e172c3237172addeb1)
(br 131
(k 7 11 0x42ccf172931263d8fb2fe160cf5e8a29338a743fa16a48ff21632a105c9ee322e45c92a8f858932f41de969d04450fb6a37439ca54e2ab10b998ee2168cccd7a52519509191fe61a152e2144ed2f938bf85a33331b43e9fd261f65f8db0b0f63ed1949956879c53ab1)
(br 136
(k 7 10 0x33c87b0d1b2ac4992a42d1e28b0f4154e55af47d9de1f6ef42c7da1677da66e8d81f57f0b3bd56a10fb1570f13955bbc50dea7d91b4de163ed0f4e5debd4792725650a370b236ef42ac47d82c6568f858618f7052c5deb9)
(k 7 10 0x1624dc8cef0ef99858a6e46ff0bf4e89b0e6ef509861ff0f5e9274cd5743c485335fa1e9d21ebd588bd086952c5570b10b5587fa16bd97839c660a1f43be72bd588b1284778c38cd5c77a728cccd0b1b)))))))
(br 72
(br 124
(k 7 10 0x25aab48c91cbc50e9624ca19788ca5e930a194d0e26ad0ff1ff2f509560a1a19567fa55f615efb2842f686ab89adc5b926679de44cc32de1e30c86addf627f1345c9cc3c92a72ef55a8c4ecaf4ae1e15eab899134b5f6d5)
(br 92
(k 5 6 0x2b4cf4b45688f55abc2ad5a3bd46930ab28d26146659695ed5)
(br 140
(k 7 13 0xab3fc8988582c6c2148f578296cf3d92643a0d3a11b24acf3dc4d424151355c1c1ce2682889abc92a8490a0a89aad7ab70d64dcef8288daf4811ecab899073ec559f687a19133fd37216839fe7da1d26ad083d5c4d60f3b4b6528681a542c32ae36a3)
(br 148
(k 7 11 0x55bee0b1b4bc7d9dec315661855b3cf628689aace30717a49893af55641d135091326a3fc1cef82857b3c41cd29328648c971decfa0af4c37dab4979de3d4a1678970fb43cc6a1142ef6189328493bd4969eaef55a8c839fe44d2d1fe3fccf89d055625b330fa96c4e1e2f4ad12b8d8ef19e7b4be265d82850ec693bd44acb4254a37a8b5a565a6930df6b70af559f6d5)
(k 5 9 0xb73547733ca320e7f9de971aa678a0bd546ab15a5196e55895678ad2acb785877a4d2d619aafb)))))
(br 78
(br 140
(br 92
(k 5 6 0x1ec872fcc3051438715f8ef2fd469311e518935690b10f9d9dc51a4ce2b1)
(k 7 12 0x8310a569ab130816aafc55a8c4394616ca35890728d7e113ab913879467720e85a1eaf6adb42167da1d1314255ac55a0b155986fb5182c97c42a0c28d267118655c4c438af1dd56b183842cbe19e43902bf2ae26770e241d651f689d5cb2931566787785abdaa7d20e51851a4c90946c32c50a226b1569131561b4751dd7f0b3fc89bedab31))
(br 92
(k 5 9 0x17e713bc51b0c859073bd0b3b95eb107dac45053355e0ebf28ce216251bedde93)
(br 124
(k 6 9 0x217232fc2aca1919f687ab424d7e4e41c627433d61e1263d49355ce5f6126fb092c4ceeab77a8c9690b928b48e2ab0e2bf899f6d5)
(k 7 13 0x2fe0e15658d0e1e282932c5f61aa43ceeab0b121d0a499eafb15641d266aafe1643c61926fb778bf4bcb10499627120df69b0b116daba5a7aa1df6354568eeb14855624cd55fc2c878b17dbbcb33915a6a867907559dc2fe0e7da4cbd0bf83946f5388928a156bfc569466abed360a361beddf29))))
(br 66
(k 7 11 0x9692f0f1072dd62fb12a8395b0520a4156256858bed6f371074b8b77da0aff35446d465e95a43c85afc196da98bed622b4b3390d21fe931dec37d8ff4b905136831fe43a5d7a20a51b0d4228c839aa41d2e46d47311f642cd51f6ff49841c6d461f6d516677bfd2e6958c643d562434d53bd132462b4b18cbfd2e2b495096addeab17d942f9)
(br 80
(k 7 10 0x15142c5fa2658c647ca164150b46ddf1119e498f91f28ccbd2109234987057783be431117f254da3c123a8b3c4d95177b0e524655618655d45198da8c3ee6e7f87a9742be4214692d3c899cea2699481ce2651962698c9f2b7)
(k 7 10 0x972acfb46483a2305057afd1e30c5fb552e1113bd567d51ae45592d7d8b71f6d54d87d4985c8692e632d54bac45b85112d7aa3b2916e88877cb5eaf95585ba4d111fef9588b70ff46d6efb147051fe47a5cd22ac145568f28d7295)))))))
(br 92
(br 136
(br 119
(k 6 9 0x45cc387cac4b8b50c395c3c56aad2a2563c8daab58c2c16a3ccad5a24cb0aac5de56c35189330c1e55aab14649c5d62fb0f22b5177d87b12b391867332c518f656a445583c91b4961ad65705)
(br 124
(k 6 10 0x48d2d2fc58a5a5f95112a1627b46d542350e4a861d5562519b44bcde544accfec2a987cac244a9958a9568912b52a1fc87a7ea9518659b56228d7efb)
(br 139
(k 6 9 0x7f11e3d9668d26682c1c588a524cd50dab13f905286bf11e8790f2d57e82a0458a551a24c8d2fd52fb)
(k 7 11 0x4949324aab08787b0c2d65f6129e2accf15ac3ac97efb2160a99689da1e1e67ccd0b83acc49d2a12655d7c55b3c54afc235621627f16621d868d4a8ab33c43b0d2f54c3c5891a33cfe21e8d59c160e1628d0d5558931271d0f25ab559e618930876aaac17d0ec3518ab33d7ea97d87daa454c3c5a8b543cf32f2be1868f2b61e15b0f97a541b65a1552d4aac40f6938788f9996a54afe172b))))
(br 124
(br 101
(k 6 8 0x11943897a8a9444d9ea11063ed2a3fd3b0fbb095f1746ac428c46ab456ac489946d5918a3226cf15ab18c8b115a8721620dfe8ba4c89b3df691)
(br 106
(k 6 9 0x15115e81102469135792b12d85c6449beea221b0f083204a349bec5591a2052657c4e82a910d44e1e15a55c4c32a8d2696856c4d5e91)
(k 7 11 0x9d2a454a0446495246bf36952a118655a441c53ab10e2161255524ea84bf49850a756246461a849faac49afc30d420a991cfd1749bec48e32ff92a8c44d0b48cab216bf21aa4c3cee10f21e8b5f9c4194ee4aac446aa4378651450e205465444bcff328772ac656291498812455ead)))
(br 140
(br 119
(k 6 8 0x89b3cb115f619fe286362c4c320a4ba4e5ea307fa5ea313ab14995ead216415624bc82c2d264bc95c159ecb)
(br 84
(k 7 11 0x4590ecf2ac20cea3ca26931272f10d49c2c5f9652d626564ff41c4fdfe83c4d9e49a3c9d889a355e1dd8649ab4505564bca0a94ad49849a04911fe5a8faa161a8c978932bc5a9473b12671a58932bc22e26438ad44d2671b086798655c4c7d95a20d02932be82d5)
(br 89
(k 7 10 0x9106d898cfa5889b3e6aa116a4984ed259e439c44694221e9d38ac4439fe5a897c1d0f0b650bfd62a30869272f21a20aa19ab3e0e21e161467124424e6aa17f897c1ca7c2c21cdaff58b2c388af408a325d6214a7126a3ba056ad5)
(k 6 10 0xb11e44795a42daaaf1aa2b4d5498cf3fc7fcbd968b055cd50e18735518ab21e9630c87957330453c8db3b588569ab4b0abab4d5a7a5e871aabf13a4cc47d5c99914f232cd536ac61677))))
(br 152
(br 119
(k 5 6 0x142cf0ff89aac41455beec229305256ab9ca8c2c539a7a563ec4aac657c16c2cb)
(br 89
(k 6 9 0x196146b56abfc5091a2beff45d622968710e4bb543891a4392acf5a8cb4e60b070b5388a12d50565807e8143ad5ab0b)
(k 7 12 0xcb0b0d7c55b3e5a122ad11a3fd860a19e55a84935fc1cfb17e5851e6595b0b0d59985fd8d33838479969526eb115eab25e4aad44ce0e2bd5a6aafe1620e32d5a9515e2b52ab115e2b52651afdf6102b0d8c4e502a309da452657ab4cb82c5c2be160e24795a6ac2c2b471679aacb5a8a5c1c16325478932bd5a15e6d6ac2d7e28cad3543c858a752a45c1c8595aaf16245ccf1fe8b56b2df70d)))
(br 119
(k 5 6 0xa16192b46d56a31054995ead0930914ab3df62860acb)
(k 7 11 0x10f3ec5a9221873550c1c2fcad28cd515a4ab2df64cc58d7e24aa12452a51bee0f170cb7f90f226b520a354cf5ad0c658e24bccfa18a4cb489c3d052ca34469ab3583acc5f893568af4946194249a8cad25ad57d889c3c57bec469f65a8d51c65b610a32fd13a4d045192a45c71678a355821eafa56c33f61a860ea921e7da4ea08519aa2770f3ee0e9320e6aabc234d57db2ea30d))))))
(br 88
(br 124
(br 134
(k 7 11 0x8591b23122fb0f24e92607995c3d194290f15187a328524cca7aa8c19d1a8c88d465224653a14a489dcbd3d4f2ad057ccca6c4e1e1e45669a8ba14933d48babdf6b72167fa2e3bc9dbfe321df331268bcfdf6cb)
(br 127
(k 7 11 0x7dab45693b2f6332f09fab6267a8712ccbd09e59cee3225a952f42b6731722e4650f3f7db2c1673b8c8619670b27e59cce5a0aba3672294f5a4d9c32d0e4ea5ab345c15aab45d1b3f918ab9968bce48bd1c77ccc548a98bcfdf725)
(br 162
(k 6 10 0xee5ea17231de8982ae172392a84444cb9181de593ca3c23cf27126691a34234e21e4af50a1495ade1ef5)
(k 7 11 0xe34f0469c495879df437ac442467e4fe2611f4f8590b77c9485857a7f1345e462b4f52668babc61a2f3f7d8a10eead22695266f58789526691885a2f3348d1af554857ccc89cfc2352a50c448c8ca4cdea50a8c464fba7a7e4ad4344d3f8782acac8ece5dead55899c2d132268bc8c4fdea8bbec8c9427aa8c3d61e3d44ae2ea17dadc157139184be271d879f65663244cef508859df337aab53b61))))
(br 140
(br 119
(k 7 12 0x21689aac7fa72bd10d9790d6195f51d5624b137fa8c126fb44d5613afb4dd0d618ab2753717a49ce61644d0b4365e1565ec2c97c4dfead20a274852d47aaa51e42e6e42d33869137fadc4365e25e931268f25f0d16d49a6737859fecb1f67a8bd9794f4bc1be6e2f65f730c65eacd33858a13d4479664fd2f41af5ff1b)
(br 89
(br 127
(k 6 11 0x524f532d2d1064baf41950a388bd4fc9d569466a88d28597131aa2359651c8c1950a55ce2154912755a13abf0d2976a8a112236a359610e7d26b2d12ed511aa951cec2a51a2a66b1b)
(k 7 10 0x4bccb25f1b43c0cb469533f13a5492e5fb542a47f41a1e5fc36764cd0f1ec17f3343d2665b549d97a65c365f070a129e65658bf2b4cb4e89797f0732e1a13b2f61a65cbe3624ca92744295a388ad34a5c2143ba767696afdab0b))
(br 94
(k 7 12 0x90a570b3ec61a4648ece9fbfc2acfa0fb9fa0c9982bbd56a714943996b1347c6c4888f21a7f8a947a0c4892544d1eab3e961495422744eaac4fe36869fe55aa4869e4b538c1c42cff7a8498937fa74e246c8f27424e7eff50b2c10f2aa3d561a52e0fe50caa8f25cf21567f954868fb7f9e47d9ff3f1fe25e6625cab83c6d22ad)
(br 84
(k 7 12 0x1268336b54498695a89da3c832ac41cff43eb2934e88342cfb20e7f88dcae4a3ec9da0e1b5928e46e464fdfe55c5fcee0f6d428869dcb708da1e46fb09da0e1b0b146ff20e6aa4d4a7120e5b8ff1f6519a444d1e519dc6190746ca330df641d7e85438fb13f2bd062be1b07318af13f3fd0a57c6c7fa8c3188f3b94757c1d567d0ab7da164fdfe42cff5b93b4dd2b2467fcfe36f5)
(k 7 12 0xad1c4568796a9334fc6383a4c4ec85aac4298e0e42daaaf26685a462dcd542d070b77da161e60f492f85599d1b1b4b512655a74918a4d3d2f8588f8390b7a9e4e253cb710a4bcf2d516e6abec2be8e979868589d1224130e7707042d3e36f541899aaf2f16a0b52446d43cecaf4bd07071239fbed9677)))))
(br 136
(br 84
(k 7 11 0x11a5a9f7371f683aac558e22fcab4a8bf22e4a93338aae0e4ad3f2f49fc5c5b91f3705d4794623d2a5b55938aac9fb55f7252462de6e2341bc90a568b8fb48e7e8738ad51e2d4fb8d87d1645251743e461f6aa254355a9c556f5)
(k 7 14 0x26efb02d6a30b16efb4142d56d85ce66e20e8790f85ce5568dcac143492c82467147bd45247155c1cfb137a4c2cf2bd0d5838a4cdcd546e16b30797a899afcd52ae0e07f299964796f370f2d517a2d52b1b7dc5c2d43d8ada1c3e167d81273982cac17b3761a2efb0795ec2d1e1e5050f256bec2c8a126ef52b4f30b5590b45cab056543318bbee36ef))
(br 84
(k 5 8 0x7f97e0e279878bf1e5f7250a53892a2acbf16efba08879f6711aa593c8955ac342d56ef5)
(br 60
(k 6 10 0xa4ab485a922821c6ae579961f6930b3bc343ecf5388a11f6f56594349d0b56af46592f9890f1fefb29eab9290f3ec8598cab868a132c878479f55650e0b495692532deaef)
(k 7 11 0xff3d42be4a7ac3c4fdfefb15a6a845d3afb41445dde4aad5961970b12b85c3c32cb750bed05105568fb65cdc27542142fb92bfcd534d241234ea6cb77f90512ab510598a4a5061a9d21aaf85856aacb5069a4a6305778a32b48bb2c28cad55bbc1c449bbd5a24d6e42cb73bd969d1965babdf739))))))
(br 84
(br 106
(br 86
(k 5 8 0x10290abd112321e622fb27616191c4d5e206322c30f3ee228d0a4c2e4258622b5)
(k 7 11 0xab1f2fb21e9787fd64ab7ccb426c552962279093294f24ec3b99f073fcbf8b543cef0b2da5b52650d3320c93acbed0e1268309352d045590a2ac8796a873b8832052761898ab33d0f05a9a493bf84ec3cef0b0794999eff90c644390f2d441a9491908790778793355df7410f216677438ab1f699a1e831e5271916a8c84994b1985c84e30d))
(br 90
(br 136
(k 6 8 0x4743ed6e6185b98707aaa847da0e4dd07a488eb3cc3b0ab44ad3355855cac46d2961cfdf62dcc321eab9097ef5)
(k 7 13 0x12ab70c37d8c3285fead13b97897b0d5a4fd2b2b47da16772f56f0d04594487d0d5a3fd0f3ed435bbd47793f7f90b3fe5e8990b3d50e17b2f0bd7fc4cf54788d82ba165eff33cab2847f95661bd54628442c41a26bd4399e2950b559c60e48446d137f851c6c9d9ff13a09070ef89bfe5e1224790ca5859c42367fd3561349ea4891e18c7542a856e11a91089c1e5242d078d93b7f9a461bd55b19))
(br 80
(k 6 10 0x41926b72b45bbe48392b247257c8b72b6332f07f99e692451e1df0b2c27f9de8dd956e2455a5848c869b0adc495617fab5f31306913f4897481929451f7291f7373fd5a217253d447ab56f21)
(br 140
(k 7 12 0x7fa16711562ad227d02c30d9787f859fe83216ab38c1c7da0e506363fd0b908692467fa167d12755a45072cb1b8988683eab3614846a93a0e5e8f242244fa44c3e94a7910b9096589aac4393343e5e4cd0f2462644d634fe428338adc57a868d92105187a2cf2ad)
(k 7 9 0x2dc88a42712430d3d41c62286888a428f7a83d6472126685a47111ea30e4288a2d5a790418f2719287956847be4c38884996ef510b3d4f32528204342e4a8f3cab642fb2421acef7c84796f213e85bc861a4445bc85eaab)))))
(br 124
(br 106
(k 6 10 0x5fc648c9172328797f3b2be1aa51119194f559f642c659513b9c43b9966586a4421e7d9a442d0f3ecc65262e43a94f221642e1a89c8c44d2644d5f0f24a89a224fd3365bed22ad)
(br 80
(k 7 11 0x16e6588f928ff8cc846596f1316e50cef2dd1e4584abec65a4a97bbd13949112b48992ab755919117257fa44918fb90a263bd2a1ea5d44c44cee955ba7411f0b11efb928ef08fa1ab48c9decb14b778ad495f689ade524443be86ad2dd56464226979bd4b8cb2cb724a97ab5fe79)
(k 7 11 0xef1438795713093a7f43949fefb1fe1c43c93f7fab5f627e7f9dea79c43cab5572505bc9d115587fab48ba4e49929a1adc7fb2df6f512742d5a558ef49c99a26b7878858631bc9377d5caca3c8987199adc3bd3f4cd5acb7dc345581fe86a9506559c56e1f70d3fd9624a65bed1319697c349fbfd5b19)))
(br 94
(br 140
(k 7 11 0xb732ec30b3ec5696e1a596ff2363fd615a8839c4929a53a1fecf1965bbed2209d2464a8f216cb11b3693f46d22127614eadc831312225e6791f138396e6590746d5b05236978f541c3787fcfd2b3be96b72167fb2e9a32c2ddf632dfe6f11b3bd6f4b92819f1330d338d8c37fd6442e6e8dd0c25cde2dd2f30d370af1b116ff16eaba59f55a79)
(k 6 10 0x1057790520f2720aef61850d272dc8f488930797ca47d8fb43eb2979073f89798707938fb5b8fb46c292c395c152f779254c52b4861679))
(k 6 10 0x2542556e61bbc2fe6f490fb3d64211ba1a4ecf2de2e11e8dadc7da36cf1059bb0dde7925e50d2f6796e61ca442cff21e26b1b7f94983b3d66096a0dfecb0a38da5ecf30c7f913106a38dadddf19)))))))
(br 84
(br 124
(br 106
(br 122
(k 6 9 0x832545445386f41cb4824b52a9123213343d665a71256095578f3239ec444b52a4b4e215e96c8d0608255d4338c8c565654acacf321)
(br 92
(k 6 8 0x41d3f5449a90d4585591b35a8cec83a7aa292f4f6a212b9ea5e8b37c445055186a321bccf122ab89abca795928e5625e8728e32111959be7b2d)
(k 7 11 0x41a1d131e43cc84908a7accb441c919de824cd3b29679a8c3422652c84f23ec6b20ec308248a165a2bd5186a548882a916a8ced1116189abd1a242af07137c44f2ad0871c556465064f51908ca1c7144caaab9f8832ad194587110f3b0e26f232853c879157074644992155c4d5ec5)))
(br 86
(k 6 8 0x119434f2850f290bd44595e0aa8722d7e2a290af47fb0cf222c93116c350b141275119eaf446aa24c67abe6ab9)
(br 98
(k 7 12 0x106850f2932f44ae7620c8c9e57b511419c8a117e21557399f8a8a14a129442a4c3d50e4052661957393ca8c2e4a323d0623c9190aa355843a0e5e21cab5f8c314597a436113d55a167e10650956851568f458932ac4cc7ac8d568f57c449184091f3b3c8811c5010f245a85261e58621c36a6a8f2227aa643ba5652e7e3c94b44d16710e248e024a94589a155707)
(br 92
(k 5 6 0x2967514296cd496a942ae6a2ad114aa3c8889314a4ac46a2254a54d65aa3)
(k 7 11 0x2144e9fea50f21e54b0d023d1b452a857a5a910af469073c8599365b45428b7272a2a5a7152c04236a24e855c1c86add5e2acff1567fc065a95095469060a2c8cf24692a8f2a25791a4aaae224ad1d23a71247450954c8ab42895aace32d83bd43fc9d2ad4a25f411633905589d461a2ac4c92d484e2a580841a64162909c6228f242b77a890bd542bd)))))
(br 131
(br 104
(br 97
(k 6 10 0xb102faac794a91a17d0aa30588fe7e274852fa0c14335216b29785f89a2c354f2468d27a8c1c446abd4859f93a3543ca148ebd6a21567d2dc559c4b387120ec21ac831a4719ab546aa165a87)
(br 103
(k 7 10 0x2a31d4450d10e469113ad14559424b51b2507755875508a32848995a7746cd43988eaac8d286c249439c76962bca19aa54a093a2363613b46d061a8510d9d83bcbc3bc4c95968398ee955590d4644ac44f2d5)
(br 85
(k 7 10 0x4cd4b11da1858c447aa5aa3958a10e24c9aa354bb2d89d7c5654b2b2a5d04a5b5431ac6661632b0b13bc6d4689cec25a7ad9d1e0ee7112a254bea3a08a59dc14673672964b6cf418e84e88d9c52a772bc96bd5622bc8f11a4a5414a9ddab23)
(k 7 10 0x1111aa18df689cb497a3a418f223c9d4351a5143d5069d435622cd13119899e41566a4a6ba86a0dab3b10d4690d3c858bd53a4bcb3a34792fc478712648f25685a2ac65b230e6354c6285414a46acec31cbe6625297d152d2831b2529293b4bd226d4182aca49dc351b5182bc6c50ca4234839db5626b7))))
(br 128
(k 7 11 0x94a1c43cbd2333c5a8b5949132c556bd0b15b8a2ad489d048dac6765144a5455bad45aa8a172b5439271397cfc2c458a1c4b50f2f2dc2c676ab0438e3679693a2dd16c3998469633b11a932dc96a76ab0ab9695ecf0a30b943974719693a45b0e2627446abc1dd0e4e858a45562aca35ccb411a61d9d1396ca64735)
(br 136
(k 7 10 0x26691cf457cbcb12cc4a6b252561354b9978a49ea8cd64ac9633b1596a8d5514e65156b2f998c305f389862e4d516b4543cbdf73f0b1558c52d572156953d47a88b1ea794ab545196a4fcc34a8a09e45a8f33d6aae6ba4bd2928261aac5298a5a92f30d2ab910ad51aa155253d556b1a8862a4a4698658aac1265988561a56b2d50c3ac859b54c39eae65b2b)
(br 140
(br 157
(k 7 10 0xb92f4b50855898a20ca59e4b16a8b9354b196846d625ca94c59c8832e4b72ac418d62f962c30b94385f5596196c4d6b3f13d0b93896b13172a3619aa2ac8da5a7158cd416b41b696220c204b12156a71b091d30c42883a5b543890a23a715a8832cc936aac6a30d)
(k 7 11 0x50c968774b4bd5ac4c17b41356964b5622526ac4ebeb7135a19592b2879f92d2c6664b4b18d93516b3f89b0c5e96a868acc6d3325b139ab3c2845ad069257a5a4357a18c9330d6d12d4393a21d726acd50d21abd7d86ab0c7316e678d561ad6272f))
(k 7 10 0x1234eea30d1432b0e26a93b276932ac518e2c39f8b52865761095cedaa2b4d515a1e5ab3b21a48a572f498a15047127657a5ad5558b52b4d56783ca4ca1619642853b2b51a5599e24c96a1daa0e32d2858735)))))
(br 103
(br 128
(k 6 10 0xbf1032f166298ee4d97a515a31b08d0e69511a8568897acd6a99137a9a8654e429794154c689ce36284b511a4292ad189adc4692a46d0a12a4bd7e852856aa3)
(br 125
(k 7 11 0x284bd12b110a09867388b443e8955a92f0ea4294c1f4955790a889cda2991421dd112856a22c3a90a4a98c1fea63bc4da2b7135494b58c8a10e646d2f89abda250c9d07f5097b1b073a992689abe4230c8b84a93330d6b599f8c3909cc49ae622ad2320ee4752b2d6882568797ae4d10d13ca5622d5)
(k 6 9 0x5b89d56a4a27a952b5aa12a0ff1350cf5258dc844955a518ad44d6e15ab528461a26bd8d8b328d2d24dab191572864a55daa4cc92c4d6e21442a8636d1)))
(br 89
(br 106
(k 6 11 0x1252e50d14e4ec42c6dff1910e7fb4410f1b889430a7cb459676a9a9f197fc6e42f502c95aff3d6322561667af5888871199dbfc8d9465452d43bd5a28d05692d38a1c9090a96bfe32b5)
(k 7 11 0x42c810d64050e1ea91202688f543a3420c773d4d1469bd631b1ea3d5fe5c8f510e8d58a8cad0858c890a331b7a86f4448da3288bd51a25eff5f84349d46d0a8d09d436461212c6466f8dbd44e8929ea6f8dc2c48d0b4bc37c6d0a11b1b7abfda23fcad4347fc644bd0b8dc0490843c0437830c750f218dbd446e5e10f1b7a91b85c456a99))
(br 82
(br 106
(k 7 11 0x53d3d27a254ef3f7d89ecb4c503b9e526518a343ae6564f43c9594f5073f4adeb1110620e72968b9436d22e4545112c5ea3d52d7fa0e7f1909fbfe328692a4b4794ad191460e27949bfd8a21c8b254710a3276c3273234a9e41e5192769127aa79658cbfe362373d2c2ae9234391a0deb21)
(br 91
(k 7 12 0x7fa1a792ac4eac40571dcb321868714442c8c62a697a17212ba16022443fe3701444164578dc85ea21d131eb110e21c632869eb2102aa425789c057a484a68ef486762433b7a95c534ee8c95e7ac344fe327abfd628311b3fd0695)
(br 81
(k 7 11 0x15d0aff4344bd0a1dd0e22e771413fcae8538c04404717f9110e241c843fcaf018dbd4083438af013d6361eb1b868f54049fc65feb10f21217aa0e3646c798687946c3c8835fc05197f88dc848d843d065b011218da5b1155b141e5265865a14d3ca4c87808779e4fb4ac48cb59f8878d88796d8622b9)
(br 76
(k 7 11 0x7926c45c3cd4e363488dc861643496c041bc9f95e364e9fe86c665e832169787fa16832ae360f32f1571b1fe55cb602093979e455cb45597b1b9084bd0242d2f4863683102bf2425faae22c527e4be1a2a64dc6c8dc2c0ff4297a5741854e5a45a36574dcbe020878893f4b6023fd231fe2acf28390c6deab5)
(k 6 9 0x559063c9c461c344187f956835abd43c90e06b4893f38a0d6a1fe8358c644d82baac2baf445caeb141c042c4870879788358c0458bd6361ac872fd5711)))))
(br 145
(br 54
(br 128
(k 6 9 0x234b5589eb1b1111eb1b55837c6cf55ea3c2ad552367f923256896a54cff16a468f31b7aa6438a420aeab235ea2347aad4aa2ad5729cff2e450e367fbd4f2a3)
(k 7 12 0x18d326ab4490a232b1468d86acad0d9091b355a2ff25a6194623c51aacff4c88f12d2871b55a8c254a355b54969465f8954686328cf2999c8a994642854e8645389865e8b54cc6c2b72d559434ac499335b3cb564228c575453c8ab57a3c2f53f9cabb1b0ab23cd55785a8f3438dc8622f5))
(br 40
(k 7 11 0x6898a25ac55189d569ab2125b11096c85ab1309d909ab0d046a64853567215e4ed0c5584ad5c30ef2b4d0cf2d51569c8c312a41ac50a5688312aab6a83cd4d0d07941d3c418e34307321c83a1d6d331b90847aacd5093479ab3f15624cab479aaaf13d90c6e22f5)
(br 128
(k 7 10 0x11b0b14a97a5a8ab688bd13f88a36b17aa3c284b56187ab44c52d4c3558f52147aad562a30af6891b7a97e2364eb448da42f52ac7fafe5a18a42b444fd218d8b17f939486a6f53c8bd2fc3fe7e4e5218dbd56a99)
(k 7 11 0xd10d590a232b0a39597e568ad1ab0d1466acae4224aa090d133253ca14a168bfc5185f9572d4c84b5466aaac2fd3d968a9a570b474b3b54f2999c827686ad0ab96837d0cf2d5276214d516d3c96a999e84caacb6b0c25556d50f25aac6871b90855d4c6acac1e51e6acfc4c91e23d562adaaaf13f9e95b1422c56b4390c6e22f5))))
(br 106
(k 6 8 0x11911934468a32ab30eb311079959a228c5aa5b1320c938cbfc21d063c8e23fc43b0da230e2212621e36619e642f5)
(br 91
(k 5 10 0x2d636a19ea4b210b590c34a9962226ff5ac64285fed12222d6421422773946c6da2f5)
(k 7 12 0x24cc32ac7f90e285110ef0116319558a13d47ac44d161c6c2327aa0d0e2fd2105ea233d23b218da0c5aa028ca4b13559112224065ebd49a3c5f9ea5794e04aad65e7312a5f9ea63438f51eab518dfe23d5649a64808ab8c93b1731123a61a84f5a88ab2847aad642345011fe61bd461926315197f90d3fdeb4b16ab13c91940416c4455b444655668ac4aaa3)))))))))
(br 90
(br 92
(k 7 11 0x83d451708733e0eb33bc20e1c5ab5159845ea2d52b4a340c64599de2ce322ccef1de3547159c66a228e832d15a6a89aaac3566acf83859c2c9799e86c1e3220e96a3ca308d59b56027708b232b34c92b0f667987353148b9df01466360710f67f67ace0ea118a48c7b858c5546c249cc50f61eca35299e4153d91c045299efb8b8cf354979c4a18de8d25e8b99f1906f95c2d66146ab30ddf11)
(br 88
(br 140
(k 6 7 0xa30ee7ac344c8f6bd0a32dd4aef13b888f5868c310636addde21441a643d4f68f5ecfc9d8ee4b57b07)
(k 7 12 0x2471d8da640d29d5bd2414ab7a4a842dd2a778a4adc9196e793b97b0d0b750c8bbbc4a9de998dbd45657a46dde4749b8f65b87b2de366911b34d649fa4683a6491a0e4767f494a91b22e8d932950389ed1e2469fa3d1b4caf5eb1120e3bc276ef8da14919239f90d3be367723648d1e83af46a8a55b877565075e966720a4adcef0d11b4454aef3c88dd64f527eef11b3d67e244f546e4683af53301))
(br 128
(br 76
(br 94
(k 6 9 0x11b19f5324612b43466367b043ace3646e470b11bac93f20e722965a18c91c2c67ade7a2262367143cfe3216e9d83831a1d070c7232cd372f)
(k 7 11 0x17f554f4c50f6953bc8dacc1ed2a42dde599348da425248dc852a13f9da2f1b42dde274ff10e37a1642d193dc6d66f518a33cab8879dc346a8f620e7e67c85162ac41add0b7784f5438db3c3da16f54a87b12b0b10b45a5b2f121166aed510b4649b978bf1b59a143fe36458529eb1b8b91b7786794a91c84b397833d171b23717236b33d897a36b348e16a1))
(k 7 15 0x1df110cf2956e20daa48d2d10d20e67a54ef2ce771b42830cab7787b2cccf8ba56221565bc85ea23c711ea46cee83a544a8971ed1e33d6e839657b3910744452adcd53b87b2dc838a52267b5b9643b93622735839c57b292223bd6e2dc8f5e887445662dd9e33cbd83c642331b3d8464f70707b489eb115e8cf08b38c1d8620e710ef3ca154a1227ab3d0720e236916794abd3bd6ea1))
(br 80
(br 140
(k 7 11 0xc321644dfe991ea5b88152c5c859135b986ef0418fe3dade263fcc3106b71ea7b3caf41ee2e44ca52f5fe14b133bd6e2b4ef2f5873f21625a9946dfeb3090a2c8da5ebd2cd322cd5a1ed130ff3ca0d6e51b3c4198689889b3d6707)
(k 7 9 0x54486811de908cf0f667add2b1b1861ed7a55477bd54a678a514a67cdc8b9075e9df45a49e43d9662f68a42cef2163d4f69521642deabd478a51ed1d0f2a8c2d022f4accacef17a4a8b790bd6369918a4ae0e33c3c92ab730df729))
(k 7 10 0x40acc4b65ebd11677885c848159ab442ddec52c24ac7346cd242cef14367beeb23be3a952568b88f5e9de2545852a1ed7a8f9f8cf12b0b2168f12a90aad163bcb325642cf63be72950f685af415c7b03dc8d2a59c768677c8636f5)))))
(br 144
(br 104
(br 103
(br 78
(k 4 5 0x494d510a5e8a3132d57a9c421c79569469b)
(br 72
(k 7 13 0x94956a307f26b199f895414f257ab413941beea61cc56aae8649626b7037ce50a20b5111394cd4414d34356895a5525404732b239d0ca30f63b8e7135b8ad8c865215331b13b1233cabe0228679265ead5)
(k 7 11 0x44d6e57ca45b9a420c34a556ea10ca3a8694752a6a92319491a852d7aa645b8a30bd38a222ae72b70af809437ab552a2dc750b7559fe26e36953d457b55321322649726ceb451435265705034beeba26eea953555a7915a4aa822c87126c18d2a20d1350946b73c84d8239e47fa0d6e9509b3ca367fab4d2284348a146cae9b12a5095341add3285)))
(br 89
(k 7 11 0x23234a1450922ad0ff284a312f1b4287b4eac41bc874d8ff8c87fa5c654891b236ff0739695e8d98c5fa6d0a4e8488631bd0b1b276169912e56857c6457c2c7f8c6202bf85a15321ff190f64cc2d3ad5)
(br 145
(br 76
(k 7 11 0xc517b511eb1b0c6af18a315ea979ab2d10e3d831b56a2216d59688698d5e02fa0caec51064b98c9b8da1450dea3552b85886cbc2adead50f5558f5214af1b6291b4d8d50d55790b012226a8c526e36f525f0d319e446d437a92b85a740d55798e4e4152b8592d1e4af0f537c6d366d)
(k 6 10 0x62c04f506358a14948d2314f2509395593958a8c2144d9e5eb1111b2bd222ad3a4154531513434f2ad236254915793a948912547142c55b14f2d5))
(br 75
(k 6 10 0x8da1a63a991921d472f046cc69923242b5446cc6bda989946e26ff1222647aa447aa22795192589aac88818d0a9b06342c643ab16360f29527462c6daa3549a8855893a710d53ab167ec3)
(br 54
(k 7 11 0xb1264d54bc8987f1ab1931546871326a8993563262bfc416866293b77aac1e5461224a91956542831ea50a8e3617a50bfe26b71224a9465893a3bcc55585b9aa20b1b3554644556951de9d2c4f223cc50ff418e64a47947add42c3)
(k 6 11 0xa10ea991325baf450cb73be0a6a8efa2ab450cef96a54578d551895355062f556186ef23294add4291089a65fe61899284fe778952443fd2a79236464797fa856e85117a18478c9de9d))))))
(br 88
(br 60
(k 7 10 0x4ec8ccbd2308344d4ab710a28d4a465aa1eca556a041f4a11c64a12f258c8a4c8c82a1691a2697568c318697071a1c8deabd0a3559864156e214653d461ab4f64ec49c2d2e186ad13ab746c5bc354aef145295422963205b9de8a85296022ad530ef478ef55c45eaf9)
(br 78
(br 140
(k 6 11 0x276ef4fca78d59dacc5e91b598ad12f46d667d9a885bbc9709985ace4a08eff1070b6ad642ccca2ce4a9109da0d4604996506b36a96ea51de46d7a7c92546d66f5)
(k 7 10 0xb724a809945b87777a92ad23a529c41eb49569aa2956e591055664a137050b7579945f92550d660250c77c6dea25ca321620b0b5990577ab4b7a49a45e82fe4b0b1267abbd669912a9a89ac4e3a09b32a8c508cab7808710957daddeaf9))
(br 54
(br 87
(k 6 8 0x329428cc6c8c8a1889ec2fcf62ae8626e5e2849526e369906580a32d50fa43477c64ca1952a46cef3e542b7)
(k 7 12 0x3e482d25250d5415330d0d241532a124a142b7529ab190653f9de5b85fa64b7828b7508b71465ba15253563224aa10f9509c461956ef0ab435464edab19142b721cfc09b80a332f25685a2641686216ff59c95323e5463e56e42d196acb4434bd203051967212eb32549b1de8097a6512b9284a9fc92c2cb79e936a14c85ec941f4a1a68832867e42cff59a14d52167f9429da96331b))
(br 72
(k 7 12 0x11b2bc5ba172d27e49636ad0cb0124a808fe5b95f4edde105196870144485af6364950d16e4988ba76a5a18d591c055f390ad4b87a937015e87a91b56a5ca8a5a21e366559a645b8559ff3f56841957437a8af16f2d16e9699602f90a35997a20cb75283ba0c7c9945e9f42651b32acd0a534f90ef7da265ea767acfc4cc6d5b19)
(br 87
(k 5 8 0x23a95065808bf4a9a45092a5ea641ea97294ee408975ec64808b78c9eaf9)
(br 141
(k 6 8 0x216972f4809ea85acc3bd2e1c48ea54ee2ac859de975686932ce47a8f55097a284869eb234a90b06585bbd66990bd4c9421a4f54b883528632167f9456719)
(k 7 12 0x1c4a112382943492465e90b59a640c72f4b8bd3be9a28d431ff2f59c6423b61569ea294f58cbe47c8bf132952b4406727c994a13f8ab7796e44c6acec6921b590ee59bd63248c7abec19672286f57c9c461bbc3e542b70ef2ccfa25cd23550d528772cdeb1921cfc5992a1eb232f44950185acd3225c1c5aab38c91928b013d5f32d)))))))
(br 106
(br 124
(k 7 10 0x57b167a194318af629e602085274799dd9632a514a5698a1943190a12aa54995e798083c994712b4ab8859ea5aa58c8633147113a0e34396871314f3237aa6444d5a4f43ca544fc791268b9d99602254a72dc559265ba867115e2b66a1074f50cfe1e53515b4338c8dea91)
(k 6 9 0x579ea1de52510d26299416e9557838a94ee7a84ed4a773d4318de4996eaf629e4579ea4fc7ac6c31abc57a2cca29a67a2c5792612e7d429eab38c8af10a216bf4990b579ea9512644d5e7aa2cf299))
(br 98
(k 7 10 0x52986a32329484ecae772bcf2b714a204f22dc38b0c529e45b8b7978b7619b6522dd2f25c3c95aa58ca842f65e4b48b0c71b8585e927531265ecbc5e9270b216216a111693809e54a46d110a53ca54bd91a6428cb750844d56ad1fe55a8a9f9169915630cab2de7e226b757a850a2852b14d50c051909b25532528933d672a312f50e3a15743529eaad095499195e880d152f28b4350adcf2f9)
(br 80
(k 7 11 0x19e52ade03294642556e3d55af907c9eb1109b34a331b47885c94f51023d91e4f27a92a327a8f52ec6d3213c8c9f32d0f989a0b3f03993e331b5b9b42331b3893624c536327b33c7abe56e9d08ccbc7ac6d3220b2b4f485c9448d1e50ca1c6d233dbd622186919f327464529f291c2c41491bd4f65299e3d5f3435688ca56829ec8991941a94cf0959ebe56e79)
(k 7 10 0x1191ea8c9368f1195590620d4a2328367adc808b74052a1c4b77a8794640e2aba1bd55af9085cf4f2568fb0f30b928389edea29448e0a6f1ea1c54a1942dc831b42813d4a7a9c53a8307f99e97c6e3223c7d14a6585a5e020f2ad0cb014641e6221e49da1bd5f299))))))
(br 78
(br 104
(br 156
(br 122
(k 7 11 0x778f985a6446b542e8a26a8cf3da5423e6661907919363e61687041b559e216d54382a92346b55560be418e2cf3fc20ce220d1b2324659c2d32bf10e10e792358607b2f8a0a6a571ecee7117e8d3bd5626c710c338a344d9e59ea3)
(br 94
(k 5 7 0x2c4792b29794558a3c58843519419565e990b1464aa2acc333ce307)
(br 87
(k 5 7 0x7b21642e5e5fa6448cde3bcf6b112a3cb3c1deb12fd32155aaab)
(k 7 14 0x9189da867b6199f071256795648c43becef61a8c85b543790b3bc41c648d3d87b8b88f2b4a343923123589c43e692ad16241e321434d676206bf07102f9389dea35584a9c44aa323cab59e0aa46c04fb1667cc2daa772160f76d8c91a5147d0e277924a2be5623bc5997f0b0872c52e28d065f9541ed0612f2a9bd668d4c8839f33b2324d90746a1d860834692babc3446c959e85))))
(br 150
(k 7 13 0x8730ccf0f52e8f53891942c6c5c8525ea8d2e83d50e6199e8d428bd1f28c8854ac4ba36be9497ac312e5e8a1be5ea44d2357ceeab38c1c217411eb4920f593c9598c8c333d73250fa3d92f328ef42e4a0df2f1138d9459799477a17255e885901a299491a172507b8c91b859de7d428f92468592383d2499a17597aa647a93549cfb9494309aa56562fe9ea1bd5f2164471c4f91f30b47632d5)
(br 162
(k 7 13 0x12333c4a5570713242a5e6abe43e52983a021e61aa48f9429493e5ea4a50d4947cac4929e57a7107183a4a6a815f7fa6693254343292741e1af9428f9495422466abe491a370d1321ccf252647257aa344965248c86b3cf27ca6c1f2a355986ef)
(k 7 13 0xf91f31d0f92666a0ad2656667c66ca4750191cbc86919508ad25e58a6a99578995e919429eb1b19e265560eaad26461a16321599daac4ab3c67a143a899a56f95587b1d59ef53887128486a141f271559864759ef546c1c4c9078c8915644ad13ac97f2927e8399f192e4ac97a44d2342d5e99ab92342c42d5eb9a48839e5eb2525280a321073ec650a42c99a171957885c9495be5ead5))))
(br 92
(k 7 12 0x13256c6424d33012169508cab5074595e54458c6446c04ef0d04695f2f3d9192267167846627512c501092c656282a4c4148d80abd322327b51acc30cb128e722030b8dbbc9a94a588a524ce211996cd43895f454c935568991267125461877498e233c58a4d1b351163b87b21b3b142265632333d1a33c5f96293284e3451862e8654c8c338cb60ef9)
(br 88
(br 124
(k 7 13 0xab3dc1e3a950ca1350a33bd16765e9967214a6596c044750a1c54a0e2a514a4c90b2d32c6426cef3288d26d199791d24f4512b49986194951267191d460e1dc52964652556f0d2329c844cee6512f55c55d0cee598ef9ca143bec2a48931ac7b1430ef13b0996a2958eab45b8792de3aa2a5a257352771d25643647452be9d94591cb60ef5)
(k 7 11 0x4cacc92bbc46ddf0d09959cb45b87b051a054a50e473b8b94323451a6c4cc2d6625c328ee7b2cdde1949b137075ece4354f65288529a4ee0e7786885a2f254fc16ea59dd34a6861cee7f397791b2b32524af541d7a2765e8f54c9695692d3d5aa6f06f1dd5a1c5aa4749db549997a0e930bd8590d4b477ce6765090b2765ecbd173b9514e48da1769379ed6719))
(k 7 10 0x24a97adc838accb64b13071378712ae0e5b9193d49b0d30722644c6983add423d443a5c438f6414f54799454cf6859074647197a0d3246449afcf514f2fe728c9eb176ac04808255230d3d44aa27012856e435191ea8ca844b52b018381e459526bf4b4e31917ea28bf4ece22452b01139808a325a9548bd5aaf9))))
(br 72
(br 150
(br 104
(br 106
(k 6 8 0x172ab2650b051a6672f512a97a2641c9733df7291464a89528c2ad2b07146fbaa8b929c2ad2afb9e8a316e2acd62ac9eb3d234ba55eaf9)
(br 76
(k 6 13 0x41d0b1f267923928679673b45d5342d238dcf462859c6d0a156a9ce4f97aa8c4d59e2ca62c1e76a9a471341448e3641482af4c547972595233142ce6e852bccb2f)
(k 7 11 0x33c4bd5342d2392885a472555892c8c82a5cf961a3c1727b6788f61891a267b1f230eb2899c557070f623cb94b88f0629a4e3292e60e215f2273290d28cc6d9e285191e4b90f59cbe556a308f4a4ab3d9450a30bb139da0b1b1424fd4689ca482a26ab8393912b290ba651cc1e52aab6783ee5255a54a2a15f2b7)))
(br 124
(k 7 10 0x4bc41eaa9ea841fea52ad0f011071deb79e8b71428f3fc2de7a83aae029520e5b8858c88325455c1dea42cc30952f6a68f10a4792aab15597bfe02b12221960e4bca33a8619463dc452ab904a9472b2173d5c88329ca3255ead5)
(br 92
(k 6 10 0x7b33d054cc42d5649d3542cf651895c45aa9502545d9ab3c82c44f651824e6b1920b0b23532b323628cc32ce22ef)
(k 7 13 0x45c8290588bbcd520a629054f497a4a2de7a79508979072de26a18c88f09b1bc97a9c6c4dbfc9ea0eab0ef4d4f618a4aa84ab47897d4d135bca42a68589c6414a8325e5e41c8515341a9483b16262cd0726e0a9980af41652a0739aa64838ab09b91a3cb20aa8f20cb353d072a659a6d32bd80892a3c83a147a8a3264ca12e997face32b1))))
(br 156
(br 104
(br 87
(k 6 8 0x1946a99e559ac5e8816787ca0c7c98d6e42cd5106b755a54858b71ec63a987b41ccfa19071aaf933e662648598a31b5485c964679)
(k 7 11 0xad28c51adc51a1ad50f94399e146652353226448d0e9719e2cd328d9f8a091a9f8998dc0421ca3328993e51b0d0b34389951c6676850970aaab438972ad2a10762ab427a8f9292aab3caf49192548d0e2ad2a1239e89935696ab3c891a1c8d9f2b71aacf14b3c9074ed238daad46f5))
(br 92
(k 6 12 0x5195ab10b180a1ad5232256354c59dcfc7722e1a414a377882c1d66931053da463559e119a9aac83a4e1a7789959abc6199e55962598c535467bec95c162e31461a543d98659c15df11)
(br 88
(k 7 10 0x952ca0a3caaa4f50577ab44fcaf0f2579661af90ad20cf6528858688dc1d7a4ecff598a98859dcfddf1921a7c9de4446a9ff239f9434348cacc59bbc8c85992b438b885255df11055d4e1677a32bd8d8b71ab0b1f6930a58bd0c2de1a2ddf2778a58bccc55a366ac8d5f01)
(br 124
(k 6 9 0x3c8ff222abaaab42b4529c4f30d0713cbd42dc869fe8511e972ad2b010fb568af07923676579661a15a9512a597a92307915e8d9e9ea59126276775283cc8dea6515e7aa5602d5)
(k 7 12 0xa5415193d4409de4bd055eb142054a4a846d0a3bcec29666af86851b544aa9425eb7578a311a9fab72f416770d12eef6284bacc9b232434a0a333f5288cacd2e06141adc7155a1c47a364b8850f6478ef8da5c4d60eab28a54858ff20eab918b31dcf550c9b27ea1add0b12ec58dc157b01)))))
(br 124
(k 7 10 0x345010af6897b0d07780889a5f0d5e92f68adc7a83bc9e0207938c357a1c45e95e9922686a15a22bca10b1499422655e8d5cc1c9e9237a83bd1e3c91a5925f01588755cc4410f4f52913578e27a8af68851c4489abd72d5)
(k 7 11 0x56c34ab9eb250d557ae46a9de3161a6888dacc4bd3b8d9ea2cd5ed14c8d118a8f18aa31662cd5e990af68b55730103da35721eab110b928589edeb5325e58882bd6a6995e901097bec58bd57a9906d33cb3809f6b98b880ac4b977c4418afb5e9de146ef356024444441c4999ac1d1ab30c388bbd721326aabc3bd1356a4aa10ad2dd424387792389ab50782af5a329))))
(br 150
(br 60
(br 104
(br 106
(k 6 10 0x20eb91f230c4e656a1b3dea578b72b22a72742dea4355a5454d239c8919f2f5518f542d5e990f551883c65324cd5348d2eb1)
(br 92
(k 5 7 0x92a0a4a9ec92891a360a2ad2a8f12a25c6921c956190521d62a3)
(br 85
(k 7 13 0x92a22a107aa8d0b2de7213b54d0b6187142e468f1de859eca18bbce5dea3286a9adc86950f6187074e444525858e246c8d1e21c12ef547a3546b124a8292a48d3742d420ca8292b3742d5e48c48e0f493e4a196791893a166290c6fa9ce5ea99)
(k 7 12 0x12e67a646789ebe4cf1ed07142b7048d0b074452558a8ca99f28b9136790791a668a7310e859431f33309542df3535b8951ea0e32b0ed0ab12844454258af58642c4cbd483a22929073d5334591a3c61838cec1c676c383967105a1a16b12f4389437a8f585a664626440533514659f1b))))
(k 7 10 0x52933013542332f42c929c44dd0b9ea5622494991191c60e254a55bbe44665e42c39ade7a4960b1150af48584ab55118b84e55661a8c414a35583da558612ac328d4b1177ae45283ba14a58c8428cb45296027a8839c47ca84839134c89923e4a107ac9947d42c657ab1))
(br 104
(k 7 10 0xb117a5909718707162a9c8d1e42d198d825d63196a9a46196e7a85ea5661a46284e6b1a28690c348d2ef56abe44be7242cb733c8b99e5b8bd1f2a72867bb4891c1ea34539901565191de42e33692a6a78e691d4459a163eab248d0b7ace63642c518a79e92af927a33d4633d2310e1ed7f0b9cbd5aa99)
(k 7 10 0x24a8c8952f58b111134bc5b953979942332fa9c6c54cd2859f253420d465eff5ec048ca844ad2a5e84e532ff20e4b90719532bd8087b45d0b1947ab549789ccad46194716aa36ff0a9a5c8da0f593288da64ab3eaf63220e951453fd433d0a99c483559ff191fe1950ba2c04a9a8648cab83bd5f2b1)))
(br 104
(br 60
(k 7 12 0x2031b3fc80b548ca026a9ff6517b0d1237fc947f8ff30d2e838ff35646355014359f6d10b9ba366a8d51aa67c6e0228cd586a4b591fe9199e1625ba3cd546491c06ca2c4d5869f47f9864350167899cbc95cec92b0e0e5b53d17e8bc964618a93c3499c05f345186678cf42c31c8d32f5)
(br 76
(k 7 12 0x5f495a473f17eaf46c59a0e496467c90b48c863e4b3458b79f8b14ec51bd6364bc85afd5e651fe5b4ff5985bcbd3b166ff9fa0f192468399e7c897bfd6d59895a46f51cc418e61cd66559f842d3b4387b5f86f97acd1614e8590d59cec51bd6368d)
(k 6 10 0x13f17a445253d52a1233fd2f250af4bd15624917a22e8d09fd651a4ba1d5a591061fe6aa1c814b8ad1ea952c4a22c458d64f512a2dd46588a3439eb3f1353d52a8b328a72b43d67ea32c51af9)))
(br 88
(k 7 12 0x5e9e55b4921a779173fd239f9174cc77c2c6ac8d5e106288ca954349da16b3216bd0a3173a6a0cf65e966ef8dc0452883c74a58691b2362acfb4d2a68e9759dcfdde23c9fa0e7d5e93f1fe296771b59c648e832c767a254ef23a3bd2b3fd1a3cd2495832c75df615689591b3f2bc389e61a11aaf0e2329e602f9)
(k 6 10 0x404ad0ca45d1a404f21e48725556c510d3d5aa2058a0f282a547ca32c5888ef14e4bccaf917e4092a4ee1a1941e646f57c82ccf4bf236f546566d510e8c90b48c6526d0782af60299)))))))))))
(br 90
(br 135
(br 89
(br 136
(br 92
(k 7 12 0xa4c1443880d44f66a83dcad9e2544ad45867f20a46cd50e67b80a0e2544c87f47e87051aa1ce2ea1c26568d0cf8da0f19095cf5aa51aa41466b2ae46246872ae36ef1524c8f626496a7a4ca56a493495a92a543837a132b978aaa652b0b)
(br 84
(k 6 10 0x2f639a568721245c2c1ccd6559193d48d8135ea6f55a550a08a288ba8b094c26568d84d536167356885a8443916ad1df196ab0c459569591b15a559ab2b848c346e02cf)
(k 7 11 0x28a6115642dab8125242d1bac88146cab7ad746197a514f539851a94f54087b55828e36acd75ab3911b43a1655885c05193d8859de8912a77ab5016189193957637014659e9121623284a36426167b5e894cad192ba8cc6d9e237193bc236618cccc8cb3c4268a8dc2d86216894643bd1294d7481485aaa12460ce57916818591b2327b26e524a4bd68a2552f2aa878dc2d7a4659e99)))
(br 106
(br 128
(k 7 12 0x5fa6442e6a8490b28c85afe72890996794b91935858611473919e3095d27a6451b244e54a4c946b9172979d9dc2967a216bf2686b28c3da16bf4482267b450d6518a326c2592851233d87b8599e07b4c9aca364842cf69944ca35cabc464bf9089dcd4ef10f0b216994a68a2fc5f830c667b215287f26b0b3bd72a1)
(br 80
(k 6 11 0xa908b46d0b9ec8421d861ecc30f6cf8993b19f2b0a967c6dfe07798ca59695750d2f18ca5a8a1c294e2bf4861719)
(br 92
(k 6 12 0x4a428ea3192320a915253cfd0e51c6529a89a41ae5e4a50910ea98992925e51852a1c7154c66a2a0cb44250210989a345394a54a1c4ed0e970f6a3a0c7c4692f28c84c4d02af)
(k 7 12 0x2bc95a1644d9f1915e8fc3419f1f0859da3f218688fc855a2b4710e244a1422ce244ceecf8caa44a5212431f2bd5a3bd130d623e53cfd0e2bd4689a04519322bd5b210a79f93f978a929e26718c8909a44ed0e8994690c7c28d1340abe1ac9))))
(br 131
(br 103
(k 7 11 0x5262751256a9a764c91338cd4a912a2e486a374126a262a27124457a34a994b245ca1aa488115a9110a711133d95538a866a43495957492e42ae931354c242e6768d85c93b3b13b1ecaba49dc576a6af2f43d87b8da86271913b0ceab919232a2ae9733b054a14ceab89a3701)
(br 97
(k 6 12 0x1c43590b1327646e26a112a8992d3d51f043cace6409566b5483a9c4a926d43090e24a89b3388ca1a714bb2444c50ccc4bc7ce2b90bf8f84253a8da849caf4e301)
(k 7 11 0xbd46d0d237010a0cfe1a28c911ec8d47652c911a8f8509ecfeb92128097a435925c82bd0286b24f72f17a07b4ea36bd808870874e4fe7b5c857c7c404b9829464a9fc86a265048d94a1d93230890ce718084a90182c7d721dc80894a6d0e8289b2a6a94a87112aa98999c424de4f438a5435c4e82153138ea5d92ab)))
(br 141
(br 128
(k 7 10 0x8ba34c62bcf6c90894653957b3c4392a84a32212aca551227a4d91345282a29539ec2454cc61ee7ef5649093243dd0c8d0a2a7b09294daa967a14399528c9231457abfc434ee57ae51a47c8c9acf62bc9e934aaa7a4aae44bcc643af6160eea9276a98bd4855397c640b33d4290d276aca964365e8b3b89557a359e99)
(br 100
(k 7 13 0x1214251d4295ead2267791f17a9911d9091742c8ba16619fe12854a885abca35c8476428547ca090b90abd5b3d1099a84ed0e57ab5df0d10b33cd617b3f4a50e276cf2bcb9518852f45ec262719095a1a1677877d86128c843bbc850a6a550b094652225e8b9ac9ca54a322e82a3a8ccfea2f5)
(k 7 11 0x10b434f52b44ee262867acf2162430b6199e2267f2b451b3d53190634aa1a8c8ff48c7b13644e332f42d320ce3fc4c870489033d3d4fe950873f9522a63e7a847e7a8750ab58623e57ab40c73542a845785ec4d3250c6418e1a8f856a1c1da8d42a967c2489a3ea890b2bca1848cf3fc67cbc9ac2e324ec8c9ed46b9)))
(br 86
(br 100
(k 7 11 0x4a43be767a916256693d67e57ce48f91f3d4af40c24408f54a92b51895a271926d0b212a99791d4547791630bd4af29a4395709a1d048ea76a488157897a56817ad448587706722d0255c2e9217d130aba4a3a85102869fe699d8cf30cab42e3e09777c2d5f21)
(k 6 9 0x10b10b33916c333c8589b1ea8b216a1618a167c6418e5e7fa463d89d3fe160f545a0443843d0e3e9110521d164d89ba1e16a1619231472b0af48839d2552293133dcbd9f09))
(br 81
(k 7 12 0x84cac08180cbd327b3fc4bd0e4d54309995c64f6b922e29cb94b4f57f93d2e440bd6461eaa711614f19434b93d6564da1c3588cabcf5539ee5ec91922863210b2b46450aa612152a59cc10b3b89a06024043fc34c3592848c97acae72cf)
(k 7 12 0x26c849932b095ca55164854c34f590894952a8cac54c4e1226d1380d6c45886c0537332128ca023d4899bc7b6491915f015c9ac44c464a945cae1215e6b1ed2380b3c28549849ea4dc2f4e2ff8c8a2a049d242ff808a894b191425555e8bc05730b)))))))
(br 97
(br 94
(br 136
(k 6 9 0x10b12347bbc3bd0b2174984a542fce258c644d8734551e2252e22d52f513645891224f62c44592d77a251f011162572726c9691baec64f62324dccc938ef8a95c8c91284c2d1ea1)
(k 7 10 0x27a50c243d61229a978cac491c04226a9448b10fe58a56120953f9524dc261a112a912eb18ca1409511f495894950a6ca984913067a2ce2a92368988b38a8442933338e28d81c66739a9ac6321c4a91364f1354f6122129bba87b9c858ce4e35312244a725488c91267d7467aa433ea73938a2e0307))
(br 119
(br 136
(k 7 11 0x96bec22e3e2ac8f90a5b0b067589723d5532b0a335905459569d87f7d851a1c2e50f6b3ec2a4fe45cecdb3f08b5084091749448b128c8b11e51a0632146ab5488b28d72a5047a8692255722adea2845590eb97d8558b943caca49eab1486171514242d525c85cc2d1e4d82167aa9255560878faad4723)
(k 7 11 0xb92124256285152f515690a72109a1d069a20b3928654c8646535192e62aad0d6459393694a2a5198a81ce828946486c8442e3242e12a10a13d53622546b112a479414e52144b269ab70898c88ca259223f195c805cd350f15296171950891a8602d5))
(br 84
(br 136
(br 149
(k 7 11 0x2167a8911585a1267a8467ab49da9a2aaa8c554d43956f53147aa122948aab442512b7212cf9ba523d4c510951a25574925e2b4a32de5215c998fe2bd34cf8d88d9091ce0e8519ea355a542fd2e2b4714584d4388b1fc8751883a2c55a8d2ab9)
(k 6 10 0x10b04ad262a5854967bec9193b2ac8b8abd450d562cb3d8d82e495b5a1c60ce2ab149254d73b8389ba1c525173b0e2418574ac6dea1fc2b43f9c6c23154942b3df73f))
(br 106
(k 6 8 0xa525c9084bc263f0d1468ca24518a38fab48c92b0e3619688725ca38fae42568722e0e41c45c548a9334bcac8fcfc4b9464ad0745b3e3233e42a1)
(br 86
(k 7 12 0x5353f0a1678252a17db3cc63d4d61ea8933cfe33c2133d2e6571f3d485a367da84e68724683a6c9f92948495c2646242a8cac359f73f8a84351b42cec95c7c2768d97d0a7ad44a18392b46d9ea323e509ea273190ea40c244aa928991f2694321a68a10818ca42f58a8f52851f1d440a3e50c6450ca60e8b)
(br 91
(k 7 11 0x9ba42f5404459c411707116a586a02295ea831ea43490bd62a21a80a528b83a5446485c269a24431ac42568d98e7e2c48dcfd0da6c243990b1064ac6caf214292d42446d4a1071b9fc85017aa2442ce620e8727e95a2546a1)
(br 81
(k 7 12 0x46e1258a434d19e86846e129491671629094852a21c47e9a10e45c1ce3295c9a483a1a15cb115658c242bc85124643fe7e67c84388ab449130d72b918ab838559c59f0962867957214aa144fce22241132ba68899f9c63209b439572384949156710ae55a564248e02f51164d90167833d022ba2cfb0b94a6132b8390129a7ac2441d0e2fc7c4fe1290a02572268c96d0cf2b44e1280b3e36a1)
(k 7 10 0x52a6c4a895439cc84a429f82bc654a8b1367f116629424a88b22445a8612cf0a14395617e572ad360a195a1cab3989b2ac5fc7d2e1733b28480bd4869ea6b47ccf45889aac45c34399171b0958d93643421d2a89c6d164f5130ae9555c24255564db250b07))))))
(br 134
(k 7 10 0x107a8ae444cb9518a0a42a34a916c92928ca128515a6a8b95190a109a6adc3d99215fa0cae13072425b61280c6d2a192b709733e1280c6c244a32b4829c5730745c7c8c82de9b094a809e9ca8c979f9c446d1e1c54681095a4709af9155ba5592f5)
(br 74
(br 144
(k 7 12 0x3d59f0125680a72c927a8f828a864d8fe8508ba1c7d92ad272324b12869a8aadc27e8525e3e225094f56221462c7c15c7f42d0a8fcf59227b0950a022c5237ac6c858c5525f642d2b848b711291a2a67d0deb11)
(k 7 11 0x1071a4a1282414d22c4914550a205417ab24142a32b4e618b1b4b93d2367f3147fadd0a4e42ad0aad91897214506365ca1c5249b3150aab16150ca60f090911eb590d33903da1ce6478f555d24828a8a4e85a5d57095884fd15236cf3cd652910b39a4e4bc25422127f1093fd0d2704249a6f4b946c522a25d1547c2d7311))
(k 6 12 0xad3148933d0102de26ad3150ac9136629012b9110c544d3f569463150a4bc6e3e52501858a1c448ca031b3559ea1))))))
(br 81
(br 125
(br 91
(k 6 10 0x80b248ca4229602b1242226020a79088580a24448e31564a2c839428090129a8a88ac3486d24d246d0b2164a54286328084f512d588bbc6a8d552939444d58aa0ea9)
(br 85
(k 6 8 0x476229920ea911d779394453f41d52b123a4ce6a4049cd256218a874750a3155e112812c5eac906abbe22b9)
(br 127
(k 6 9 0x7ac346494329058ce5023247a972812c61a0be31a9d53190d54e50d0c6a99fc044c9624553f23297ced9321)
(k 7 13 0x4e4c558858c65ab0d056c5494c1d925c850a22b96aaa40ee90b248cac501868b9080db67f3309d8c66d9fa9d52080a55932109b0e22a9367711a4dabc58bd5930d3dcbc1fcca0d59dc64f5538ef2028893519319aea424453b4fe72812b6a94494a2927ab262a1aa58994a71013294e354c90f564ac69a354b11eac9ada2480952a50f564c54c608188a6480b5450a028ca22528a1222816aae4f717))))
(br 141
(br 84
(br 103
(k 7 11 0xe3094850121a8c86295b41848ad909a42829ea24abab4c5848574749523ead314abc36423153d41c242a52ba260285053b165645e031116d1611dc4e421a63215e0244d17069408aeabcac23e89a1e7e21e563b1014667e9aa5640a2e12a1)
(k 7 13 0x16264bd46494b011424fe022c4c97a8892962e192324b180cfc504b1808b18c9199aa1b079d87a9de3d602b11017ab24b91ea64a9e4687062c8626324325355b6773f29632137172945890a50cfe02232b113f8c89ecfe02c97abfc7a8f54a88095d1d42480a12b120284a3a2ba14486a651509a090958c7c48e13111214acae485118e90725c88a428958bd58a47d115caac7a888c251252a0eb7))
(br 119
(k 6 9 0x11113301222b91094489c98d62445731705f25d32133214053912f095892d21280c7c4bc4572ab0c558942529194450940512b7)
(k 7 11 0x7780a6467a84c9099629193144bd130164862c059e85212314b988909325ea4e450c8464a129c8cf90a145c99e48467ce6868180c5c12142c2532243016787b2ad721a4315178488ea133d31642426028527223602a8bd5929518a6788ca12c55888921248d32c5112cf809192328fa1c62aad72162b0ce5211165596e67c7c8c916af14d8cbd5930d)))
(br 137
(k 7 11 0x324215565bc241fe955b853b24ad404a16ac8412a448e27b6496219f010895b8f62bd9f099792116e2de43011353d95629a895b99f096ac34559095bbbc50916918b94067618c6a92dfe434ff142d55b8d525e2060e6a9ac28aa197a0e285ab2b678cf06b42c1c5cb5556a9)
(k 7 11 0x404f51920c93898a77849ab0d046a3ac58888d316024ad0721a7aa03272128eb1484a42809177ad0d9243480a22c55ca54808794e5625cbbc808c53252121290a025709cc258ab1354ee4850110762c250a12184b14b94062215d012c458a029090988b15eaa9))))
(br 85
(br 137
(br 106
(k 5 8 0x5ca430123e67c24ef0d0c990a32ef23221b0944847ccfa09dd72a9)
(k 7 12 0x10907322d932123248592849534847fa0b3f152cf809190a967c242b45694471244f6c9a6adc808ef2a4ee2c519405090f63bc8b448c53bd2ec9428c518a5bc34649723256eef578908ef2dca984a24216130d09758c648c88f548a527e1cea6895bc057a2147724248602950ee2247711d4a99d0aa967c6c21612213010d6950e2b90e6cf2328484a9cd92855492912b091631915238c057b07))
(br 145
(br 136
(k 7 10 0x2c44ca3a20e4cc258a234c542d729511225d3210236a0a4aa5c40a0a4a9cd72ef0f51cd6223ac52166aae48dbd67a256c53d642a92023d42252b0185891112a4a129515244c04a494d515498487154bd562bd)
(br 106
(k 5 8 0xa0ae4c90a0a34f301484b121a9085cabe02ef21a4f572a9)
(br 131
(k 6 10 0xf52142161273067544ee578772bd416487925462ac6130d1927aa025c92a4b8a49575250a7ac2480cf4e632562a90f6434f5a0a122a47b0714ad4e02435490e254c0562bd)
(k 7 9 0x2a49962c8490833d528510a54af6130d1de8482658ab12a642f517a17b39578f5162bd4b84a9deaf12d4e5de90bd53245cef1933b4b44b53977bd4a1889ad94a64858d9612bd42c048f9ea02061349399dd7247c82a821de42ef272a0bd592ad))))
(br 141
(br 57
(br 103
(k 5 7 0x10118a8c8c580c842e63f0d088a24b99e8c590aa464842aa6422b343809594762295)
(br 131
(k 4 7 0xf2828d5588579eb094052a2131f3d55353)
(br 159
(k 6 9 0xa919258a025cabc0b162c2477ae4848c590aa6a71f121242a9a9a2f11054a1490a22b7448c91525bc261a2a453ac6320ef44952852de02bd)
(k 7 11 0x42d331294863e2e501968b98897b531de3d57aa0a52434af214f5162bd848354f2ef10abd808a90f5a9a16bd2b2a9bbc848a9a28a9acc5e2242c54a0288adc1635362a14ad1015b888d4d8b2990a2410b26d2abd848d5315521deaf21abd0f6f5648a2a12445097ad4d1758877a171f2bc85c45734d))))
(br 153
(k 7 11 0x1727aaa47aa02bd089296024ecf5869015e888bd4a0a22c52e48391752c045045cc45013ca2c1dcd69754cf45e8b930880b248391309428cf11267a2d523150b2028490d404f56498d2e952325490d2f4a9838bd578bd152869015e98d2eb1)
(br 65
(k 6 9 0x2e483a124251941d62bd20e1ad4aa90f52f6a60bd80973051e8994285e95c9554a2c22222616bd48885af5623551742d72af)
(k 7 12 0xa512aaf1ea3d5012557a29af51ea8ca02bd4587ad6d5f390c923f094a8ef255019f91252a142028925516a90c5406422b4c54345ec060a2a442b252a12a8511286a3280af484b15629709564a0225552cf18a4044cb159e535de32483c057a27e8392167a2d5233c4aabc2257a2bcbd9f99f3919e19f013c844c24a6a7ec9192cf4a9628519e19e9545aa4c743))))
(br 133
(k 7 11 0x1433bae477a428a92124315a1b249c8a919343909212a7398090152825521a1b262a4269ab71728485cbbc5caa4b18c919908ef80b543982dca196f3d449cdde1524c8a198c8f44b1642153013d43187b2dce6895e8b91729505554c8425d3254972ef0f52255223c891ed62bda68f512a77ae62b11)
(k 7 11 0x41cd59ec64429ea50d334f56e095a9ccc549ce0e6ab24529436793d6ac045e87accd523bcbd0854498a67aa67a122ac9727ad4d1d4ac4418d0a7a91d33d3b3d6861ea5799ea6d4c18ca5534cfa98c98ed0d6e286cf19ea988c8452477d65124b6027a92d8c857a249762883111466a673839aab1)))))
(br 125
(br 65
(k 7 11 0x99040ced11285aa57ae4529290853d8a77fc648b9ff018d919838870a78c9ec4566e3d68a47c2e22bd0d57788abbc4caf6222f49c97aa5808af588a51ab1541d52b716e6a8d55c85e92f428952a68b9cadcd580897a04954844a56e8caf622cf)
(br 77
(k 7 12 0x1010875ec4442d7a778859de4aa644a9deb703da66a60e69985af622236bd3bc8d96f210c60f71739c456216e912c417a42adcc721053c857a7b64d34908ef2c49c921a1b256e0b1a49337aaf6231509dccd0e0e20e3194457a4accd6f07)
(br 103
(k 7 10 0x4850141cd54443549117a718c899908a9264d58084299221552b7142d531d4c2845b8a16aaa6321398bc6c8dadcd5808b917e2852f2fd53611424c862a051b35552858885b932550f51ee2281085a98c58ec6e4343132285aa2dd920a16aae45b97e718c8992dcbd08135542629724aaa62333)
(k 7 11 0x8095222442c650b2a622bd13956b241ec64d0d0e1431940626d50399e5133dabc0f6892a50b88919484908630f73f80cbc319433da171112f43c1d32142b927f016aafc18d0a242632949093388c55075493910a89c844e47b4884298c29cf71390d3490847642ad89c559217a5fa424bc7b3562614a8531a2602b7))))
(br 94
(k 7 10 0x1211eb0913754cffa6a2b190ff54d4a91c048a92139839a2612242731eb156487329602b724228477a261214258c25ea48425d42870ef47ac6321dcef45c9088f9cd4c9709990a945490a2a33d0c7214c8ef15258933539cc8e031b0952c4778b13bd427ad14e62851926e1c489a49def5045afea701478212ef44cf4ae94b0113944897ce53254bd458c663711)
(k 7 9 0x2a445adc2652a54c44222994a9522c45bc8454c469a14d88aa52e08746e224caa646c51215696e2032145cef8d82160321242951193d496c0636ef44890ab454c64f58a91b15a8daa426501202f58dbbe46c9)))))))
(br 141
(br 84
(br 81
(br 145
(k 5 9 0x2f94f191e61c4a717d9f0d21a67a83010b9acb1941d9ea14441928f27ece2f942f5)
(br 165
(k 7 11 0x3bd4d2cc8ca1b151ff0715a1df2162a02cf0ff619074ac9ea563b20e27e875ce56570fe338ae4049fc4cef2da059ea113e7f9075b93f1fe4553e5b92f18b4167bbed614d4b85c9d60e9f27e83adc3591650b3ea64853f22cff6193f4844fd2ba3885a9c1c67bbc1e5de4a656ff55c7c08095e7e7f799def5)
(br 140
(k 6 13 0xb730cf316e619fe7996c38aac25d861df651024fcb77310e34a5d9ea1186a9805696e8250a06d6a9b3dde20c1fa563bd2b2692b31a5dfe19ea9906ef256ff55c7c22af35365ef5)
(br 160
(k 7 13 0x19f0d40489a0e3be7a33e1a33e025b107628cf86aac5b99e27ec327e8688977b3c5b877dac6367dccb627e2fa1c2fa7cb74189f18ac31123895a33d8a754b82162680a1a77a245ba548399e2243b9c4be086713ab1416d163aae5571f0c567862cfc62b3e26156c5071224ab62b3ddf1104adfe4ae3e97618959de8126a44e7e205de11eef4ac89cfee65b0ef408ea34a5d9ea1)
(k 4 6 0x7140453c38a02b0cfe2ef5)))))
(br 97
(br 143
(k 7 12 0x9f254448b96a95a7509fd349fa1d0a21d5aa120e9fadc439152ccea4553f5b9fc6aa5c224950cf55b144ac3537112679ea628cf93a7f4b2429fc650a111465013c8634aa256e2552121a90cdc3aa2a59d2d5a8b)
(k 7 13 0x14d05cd2e562cc978cbcc4ad193888b2e90acf2261bc5f1fd2a44d5a19eab62889c1cb31fe37a244597c9fa267f8c859c65134ac25d072fcfc458da3cd1341c861e65d4ba7c42e32ff23226f2b12e43c65e683b3d43570a12e88942af45566e13f1fccf9ecdc678629fccf9fd56271112baaa6e1e5214f895a329bbce5e2969bbce7ef5))
(br 89
(k 6 10 0xd515a2b50e4a88095a8cbfd0b2ae3e3cd3d2543493d9791a877ab248f90d404558ce45c7c56c44d62b5011171f1723bd5b1110a5691615779d2d2333a850ecf)
(br 85
(k 7 11 0x10d11345a245b91695089c1d2333ea245b144c8b96a899354853a89918a2259e85458429168920e955bc7c554cf4f57225cb5a833f33d2362c4425d138088b11345a3c45add12bd11e8b825d6290a3c9f798b152d238391525ddef5)
(k 7 11 0xef25e33650898091516e8925e32bd113111421b53e225155b92ef516e4fa7e5545ea56869eb4b0bd4193e5bc662a444f52f52e434b9aaa0e22ea86972b17a88852eab2b509133712ba5a6e4849b9e6ae4bee629d7b1967a2c1de9ba3e9a2f52e17b1922ef58a9212f45ec04f591858af417ab18cc548b93e162bd338ff2302e9628f5ea5de69b)))))
(br 75
(br 119
(br 103
(k 5 7 0x11123243a843591189aac1cc8ea5e5d99840512489aea6cb0c5102894c9214646d28234a0542a3)
(br 121
(k 6 10 0x4a8959bc442ad2a8ca022c55e4f4255634d14e58cbdeac92023d49b5084492f7aa444893244841a44892667b0135824a4452e7aa0c04a14a84d956891130d296f527aa0c044be7a8a867a6c6562bd)
(k 7 9 0x648995eacc5ca8c28a024ce7ecb088a026ba98b951a7c47cbd43899132b951bfc214ad318979628f5e89909128682aaa1d962f49789f48a645ea54889962657a8759c2c4c8e2489622c458d2c5898a5cd044c431cf6a659c2c28e3e5ebfca247c59c2c429965ed4e02ab)))
(br 94
(br 128
(k 6 8 0xf32648685d546a69b186506264f5e72706323c990ba4c8b19cd4eca26497cfc21499358cf41cbb539ec644ca66989479e84f9ff3d23ea70b)
(br 80
(k 6 9 0x93b0c504ba33e4e7abcc4fd2b256f5799967f1862c4990c6419745399de630c8765c642e93232c9923e324c45899719a99310ba4cc66430b0cb4388f588f32168f3fcba9b)
(k 7 11 0x26d0b1fca8a4e1453685b24b11622c66a1e6b193a16890b193a6a21cb1858ff1359191707063429962451f0b4acc449d2a4d426de75122727488cb3cd323cc79a6d630d2462c41ad2258d4495c9de685bd44c867408ac9ac419864d9964d08332cce89488f330c23c55a149932d456319)))
(br 134
(k 6 8 0x619569528c7a99647d8627e468715647d86b115e2b22b682c58f91f18aa9b0ccf24e62cbd97131368c95e325eaf3)
(br 144
(k 7 11 0x50cf47fcc465c04f51ea8091f285fe9b0ff98cd41224c98e3e23e67b0d42354509ea578a16798c67a3de632cc333e27191164fd1f6199e1c48ca64c32ad3e2851f23e957fb14619164c50159857c643549957c04988959ec7cc6404b9c651f0b)
(k 7 11 0x58c6479abc089b167a566328541d86a118a7f99e2e4a1618c90e248962c526a10e8561a86b22e5aa0b94fa8ccb14632d11899feab2529b8cb47e828283fd448fc9c8f8fe7fb14a2c322249dea50bcd2b2b0f353c6aa7d2f3fc7fa56a23d4a13fd138c8f52e45195a9506aae53e7f9e6255867f15627d4682897a46cb3d4a143c667e4c519035a64d55cabc61a16cb071214cb61a866ab3)))))
(br 138
(br 134
(k 7 11 0xa30ab3cca31e651b5502af1aa618c333caba0b2c51927a59190b72accf659c6824d5174be62c9156272af798ab2ccf33bc41d650e32cab172f330d2a32c5e95ef39791f2f42de5ecb0d54bde6af89a442bcbd355562bc52dde8caf5e647c4fbd54647ca6bd5864bd2315599a4651c5d96b1)
(br 119
(k 7 12 0x12b0b2ac222b74aa3252c4d9672f7aaf410eb32ad5acf095a694b8b9191064790e9b2cc97a964be32cb5e822c6743acc1b696a367a84559e68c8f37a85e8ab2f46d18d1220c634acc44397a558c63fcab51c645e85bd354b4abd596b12965991f44546222b310ecb67851abd56b9)
(br 139
(k 5 10 0x65ae4aac1c2f497b2e6f311231434b136b15e90b08b27c9528ce35125f310ab28d024aac592f5)
(k 7 12 0x3fc1d311e6f550c28443b2dfe89c643fcc33f9135b9592c430ccbb0a86327aaf410ba5acc839622dd0abd988a30916489167abc33ce233c7fa5e67a1d22cb15967a848992258972508b1172af20a43962a1aba7c50af633351562c47f6199e30ccf5092f33d965e8f532c9514628d9f4b838aaa841c542b91272dc7fa5bd4545594d542544a75ec65e72b))))
(br 66
(br 165
(br 137
(k 6 10 0x10717b530fea9acc2f4e635546b71de1dea716e62c7ea617a62a7c5b89f62c7c4489f62abe8eab17a4f88d2dcc58f8fec30b34f93549d5e2cdde13ec50feaf202bd9fbcc595355997a2addecf)
(br 159
(k 7 11 0x27ca993e143358ba8cb328e4f889254c557aac6197a10e5599e7131467adc6197a7f65bfc2a6b7202cf518cf598ff10139d4d56ef2562f45ba867a1debd86862abc77a9e9ed943faf60218a3fb0c36addeaf3)
(br 60
(k 6 13 0x33c2ae0e95216629315b861c7d5728c79abccf4f87b224cf45c849e862abccb80890abdeb1715648d9679c348596ebd0af27ea6518bd2ad122a6ab3cc27e4240a8d9eef)
(k 7 11 0x508f333d328b2167998695146798a367bbc324de438ef6788725586b30b18ca624c52a2acb326e022bc9f0e248942b309f5e95f310cf59c1e6a0fef3869354342cd5e4f57b011374f55ef58b8ab3cc448daa31011ad46cf0a34f90e5586b67acddf6b))))
(br 145
(k 6 9 0xf540428e628c8f590a7c32e621024ace6027ac5c809018ba7eb3090962658c89580af4518c332d622f458abde70d)
(br 155
(br 89
(k 6 10 0x2842b55e6b25425475284fe17b178585798ccf2ac3193e55a548777dac438ef33c7f79cfc1ec2bd7a63979567987f61850cd59f13)
(k 7 10 0x4d5173bc55a16618c389850b0c809ea30d42f39f9b48ba26254a1618bd2849f02554258b153f3f799ec4c9133cd6e55986196b12acb70fec34a85baacc31364fd6e3fbcc8bc2d7a2160e64b18d6ecb16ef3080a82f39e962ab77a2415e9f898ab0a75ec4d96618bd3bc62a0250a7c29c89808c550a2de6cf))
(br 130
(k 6 10 0xa1cad1308bb3d024fccf26ab3508538b789af51222e890c33f8c32ad6f3f09f30cfe4da16b34acf42acc39f89aa0c6598d134fd671927e42d66f5)
(br 140
(k 7 12 0x779cc8b5bb2c9b28c43acc79a1a28cf34f831a16cb3cdde26d7a1aca35996c3fc6d0b1265de5ea25076589f61897c4d666f1924c8c33ce1a47cf54f80d6b72c4c64cb2dde1aca35989b0f659a6491042d6e99358f2892c57a832269f932588794fc9fc4cf615ebd3bc8b4488096289af50d8393f19c328ce64a1c77c4d66ab)
(br 85
(k 6 10 0x101434c5062a567a89c1c35acc49e26cf20e67a6232cef0a3679c55a6293f3be02c90920734aa1a713160eb117a4f501778bd226ef1deaf28cea3bc5e92a1cc6b77abca35b89528d1689)
(k 7 13 0x67b2c5ea6c3599e33c80b24a143acca3089b3d9627c9b7985099e772f42de7e9527d862549f3bd4630cf333d6642cb7226cf26cf31e63bd9ea31e667acee65b1126787797a8916f0722677b3d962841fe6283a558608767a85666f0c344a0e59859a84ea14230d1321192ef1870da6901435e62c50d19258c045ba257a83)))))))
(br 147
(br 119
(k 6 11 0x2e4bea345c6594b2c4da505122624c519589b41e59647a255e15e65a0331224a0c7d4652e2eab1562ad4d058a6c8fa6af512f319632d56102cb1969928546cf)
(br 94
(k 7 11 0x4c8952c4f62dc99449cc44858abcf683a0c4c9ea80c8c5789512a9109fc4ce644d5e895b818d5eb144d1eab25e8ba4622e416a689203238591367b2c478cf6591919e0ec303fcfc53b3d42505122848948c4ad42cf8c820d379fce4a7a6f4d27f3d7a8cf14b9ecfe02f3)
(k 7 12 0x67c4c5195a6acc489a0ea10f51b5e698a0e44445986a1678ab16e47d57070a3d56227abcd2b2b1234ade6518408a7a7af3a5a470157a224c59629a9ebcdeb1708328d6e12a32d1f51963535599e618a313eb1197319184f96e678cf55abc55a5e67b2e270d)))
(br 57
(br 165
(br 94
(k 6 9 0x45962a725422e32859de890ef5393ea10897f9530f2ab7799ecb11332cef1dccf448f32a6cb50adc6795e5b9232a677cc536112b716f5333d963bc4192a80c2d6699)
(br 101
(k 6 9 0x45cff1129e8ee225deb733c254a71921e532577f89920e44a2c36912ef5b88b1079a9138cacc51bbd9f531174083fd1783d452a23f5308924632cf5982bd4c678959fd05deab1126792ac3)
(br 122
(k 5 7 0x12109522de70d217172a285986b31e65586d10b4cacd92ef)
(k 7 13 0xda40a8cc342c61a546199e464c57f88b85c8483c342accf30e3285acc4c96e42cff558a0aad9eef21a7790d3bd3227cb322c77a2699908599deb928879946b932446972d51658b91926d0b90a1a42dde998082e66acf09f45ccf519e67f113598b36795679c6445d730b099559e6ef4083bc3462a7c9558abc598993cd3e12b4ca545bbbc9f6290b3cc950ad6296e9f2cd86a1))))
(br 156
(br 94
(k 6 10 0x1324494432d121323dd452a81059cbd0507b4d9664d7a8ef10ecb20ab7448b32252a910d60d69b2692a25f3748d323bd0b2dc952167796e8744c04405193292a0ffa9a2f0b26d12b1)
(k 7 11 0x2332b434858ff42d56ef25e2e4a2132954360219ea309559c2cf33bd0243562af2568b8ab2e479946cf77c440959fbce5626e8cbce1a1670b26f2f77bd4978a0aadfe255374162e30ccf45e1a30cab135439514ac2d6610e89031acd2a43b248c92f1670b9ba6497946cf19e12b0b54e7a22491acaaddecb))
(br 155
(k 7 11 0xc5888c37a97af31112f5e645d0d0b18c92a30c9b50af69a7b22e9094d97a273118618679458c322ecb4a823c959a96ef322f0b5e8b727aab1569519655a1dde890ef888c35e8ef65b3c5794219f135e864abca156867cbcc3232aac2d96b3)
(br 130
(k 6 7 0x1174845e997351139ad3441883618af232bd55cfccf1ea5c90b508e2186a156850cf45e9971913e55c4c97c2d32b3)
(br 140
(k 7 13 0x284ea4c9e4b121ccf132bd44c579ea2266f20c895e853912bd67bcc83a5e13243bbc53512bd7f8ef858ef44d2f12244cdf5367b2c2f59e2b497a164499e991320ae995ea850eb3042d9687599137784c912af08759b2cf5908b12257aab)
(k 7 11 0x12acb0cb2850eb3081255966196645ccf26cb3b996c6189565895599bc3cd3136a0e4488759a0c4a84ab2caf9e8952f5622be2690aac5e9e661843b3d9619650a1d6621667b2c4fb0c88bccb32d865cad2109565c3444af432ca143accde32cf341c2dd7a21dde89085b2d0eb34186aac4909de5b1deaf09577b2c2552177c443bd1280af55741))))))
(br 156
(br 30
(k 7 13 0xc32bc6199e8b2f4448f3488ab3cc55b2d023cd3f1666722eaf979ac4c91945c5999eef40a6a3d61a1357a26ea5956b330c7abce7e21ab344440a1af5166cb2f4fe196ef1114cacc7a996812f4ce8715a5c98a32cbd8c83cd22bd7ac14869de27cef88847912816588927c3cd12ef5784d996478af4cc641336532c043f96b23d3632c4dbccab77a257ab1)
(br 87
(k 6 9 0x3caac2a73133d56630f64495345e0e8317b2317a4a83cab6bd44a4667bcc19e8b4c8bd195223d60a2652ab3)
(br 51
(k 6 10 0x85acc599172cd2a2cddf110f3868b377bd43ca0a2cd0e3bd6245c59c2d234ab2c4a90e255922469b1de67acd3241c7b2cccf1364d22455966954883c932650d29522562bd)
(k 7 10 0x868ef88859bbdea1e4952c59612a4494491113015e8dc2ac59c2dde86867bbe223bdea30d962029912a9112a3ca257b6f18621c9559867bbe22434ef7a8b34348599eef6584c9444a90e4cc044d9665b89b2cc9a4487b4c4b348d074aa444d92a32c8f44ac57a7f))))
(br 87
(k 6 8 0x48c5b9aa3bd968303568f0d3bd57131161eabd828bd3bcba20c7b58bcc6a9325e856cd59e102f52b4b98288919642daa56a0456a44d6b3)
(br 69
(k 6 10 0x42c448f52f5563fcb765a0c4fd1f438872adde47cef858ef67acc9097a85b0c4ad863148ca56ef1de5d679015e8ef16f3f7abcc5e9862dcc317e7e142bd4f9de54e3f13)
(k 7 12 0x33d653da3e9f26cab1423b93ec31decb1366195333d2330d9626d32bd0cb2f49a97aa11724893219f352f5424d15a4c9425e9ea65cfd0e32cad354d626b6547c50af4cb89acc55986658c31eaab408cb26dde1629b1368919620d234d986a1131435014da657a17a5ca749b10e5ea641fd9e2f49a9decf43a856667))))))))))
(br 121
(br 87
(br 119
(k 7 11 0x9ea0b2d48490d2c9c85cacc4a946899a8a196c5c20c7313e5b22caba58ad9088b073a5c2c44aae5b1312d464398b1a6d2d124852e2e443596b18accc08958b2ea60974fa2ccb5c83aa2450d4d448b98a95d5727)
(br 134
(k 7 11 0x45c26cc5a0853a6ccb8ccbc949219f88d3165f130b140536559969fc8c4192e1a4589b480a2448962974d92118ab15583c8fe8125440ac5973301e5028b978990f64589565a0444e7a910658f64f996a2b13f82db542c8bec91725f9130107b45966912c51a1ed472b58a226912c56f4b)
(br 139
(br 165
(k 7 12 0xbd17a519667f17a7b0b74a858a747b5e8b92447f17248a35663f1193d522809423148d5c8b121662aad2a2249ebd448963194057a4846a9fc6497248a3567471420f68b2cd22ad16644d125f9135c8a320253a268b12a51accfe1ea56b24448b353ae51a81)
(k 7 11 0xbf4698b5b17380a268b18a5bb2c62aac7a9194484dc05199184793a9b2accb101284b14a9027319655a160e163551225090b4088158bd62b331ea2f4812c45c9567b8c880a268b32c89aae7e8a8cb26c27e52f546455c4e4727))
(br 144
(k 7 10 0x26cb713723099a5c2cd326ad2e1628e9b91c04a68d559a461369d196296a7a699f5311659b565f192328591911659cf6962b41eccb399fc55ade7f1304fca67a33cd55694b48cd58093f48ccf7a94d33c22d9e1176d524670f743a6d4ca6b563327)
(br 94
(k 6 10 0x85a5e93c4ca488b2ad4989a54a4ac244c8991332a0411393a5f4d32ac6a7190536a71997858a6e462ac55905a1852d2f40d36322c6935393bd49aac22c489cd489cfd5701)
(k 7 11 0x11394a8422c7b42e5e3560e33d0b4fd278987b2049780ae497852e5f016a9234bd722fd0b4bc8ca03230b92fe1697a021026a9fe0e1fc56902cf2325ca026ad1e274b9a90109f83881356267f1aa1ea809734b3d91345a367eb3))))))
(br 147
(br 94
(br 155
(k 7 9 0x2c495c4c44a54a68b14b877d043be9ab14494d14d3fcfc45b3d433d19e91889a84508bea49deb1a6c64858ab9fa4611232d2d9f01097a08999093f48d625460a0ba67d067a1e44885f40a2250a54448834b89f3dac69af5)
(br 85
(k 6 9 0x5f192538735890b504b13bd133d0539de97589211df412c42c69b5344c648ca7a9fa4683877a5c9fa2d130115229d024892a17cef448952248b3c8890d644a5d1ef5)
(k 7 12 0x991173be9aa114225d626525444e5b01139a0bd4136efa692b67a0e41d2a4b5070734b532cf067a05163f92e1032111eb144840a9c9b07f89a843d8e64bac4cb4d8c844a9f3f0992063211e6b44839a64cacf08b9c94b9ac1e02535214154b0cf8ca0a33e968b12f52e9a2644cd254f679cdeb53)))
(br 119
(k 7 10 0xa588f1fd96c318665aac22c4dd16896194616c8897c5755cfc32d5644455b2d73151ea5c996970f512f372e4d628e56142b9050cd450d3697374585ca741cd328f0d22e4d611f2f2e8593a85d40a5d96cf)
(br 84
(k 7 11 0x30d193d47a89f28c7f958d530cb711eab44cfc4f9464d901464f555c8c2e6568c9eb1515625516518a14ae664a47aaacd5358d53fc1c80895ae622216c3509ea97062a0285358a395842d2d074649b9aa5ccad16cf)
(br 79
(k 6 9 0x12b2ac629625ca8c5ca2c3156205745b0d42445726d2028892258905509727b17297121458418f626f1941d16a1a59113d47aa444dd0545a841c4818292e88ae656cf)
(k 7 12 0x196a7196ab28c5b8f632c65c0465bd67e3d62a32456825c7b479aacb8cd3432d5a5084c9aacb808997acfc5093d4de0214d40933534dc53499a98999b9aacb8c8972534b05d3dcddeacf90a2c4fe7a286022ddea0f73d2b465a2450c045b91e4f592f58b858aacb90fe1924e9febf070fe2dcc32e5161fd2e15d560c32ba2c9716e7f9bcfe5695)))))
(br 81
(br 165
(br 80
(k 6 8 0x6296e9519e8b1354659eb30ff2d93f25d151fe19d02cf95bbc232b93fc5cc4c4fcaf2b61895ca43bca795bfd9ea9)
(br 122
(k 6 10 0x2dcef2a49f99e2dd2a7784392b5b9cc619325b95cab549c42562e2656626517778ab54c0425e959361a55ac45f84f2fe2e544fe4bc5fc5e3210653cbca89167f2fd520cf2f33dde81)
(k 7 12 0xef192951123fce258c644acef1530738962c513e599292acb9a9eff548ff77c043bd1212a812acd5a484f9deab3fd8a3bc810e2485067794eff3563212341d2f278fe48d215f67ea913f62ac49085b96c6b48552246c558d5e1a1de40d142357f0d2ac44b541e5214665e4364689d5c779562a4ef7fcb60285)))
(br 153
(br 149
(k 7 11 0x3bc2865a0b6ef255125044a9df2d4292d142969ea4b6228954cfc558850e2a95fc1c5f90a44489284889c4a486938afd52cf1ea5854288956444a15fc542e53e3d4a11427a9c4b9548c92852a2e5de97)
(k 7 11 0x22b171eb0d25b3521ac515a5fa1a30c9f839517aaa496bbc86a323d4449ea83a328520ea920e868a18c9eb1541a2c1eac920e91a652a355013d4ab8b17ac3411ef5649623fd8707549de9b0978090154a22314a4c35014650a45deaab))
(br 159
(k 7 12 0x11741cf5b9a2641d13152f541ad68b11a629de54929434d225aa9153073be2218a839de80d150d428779532f18a54c5dea2cd0d1433521ac53dd6c2a58a80854c4cef8893d12d89b150d25b0142aac8890d7a8951731112a77bd44aa84e610258bd4a18a90d25450d4450972ef4b8c50ef7a98b4509562bfcd54350a52444d8b2d2520ab389dec5256c25cc4494bd42b96e3fd2967a85532b)
(k 7 12 0x6785496719434ef12e6b29d364d5213bc4b98b0dadcbc5c9aa156a92e4a14644293e54c066a152354ff4dc0519909414bca9136137019a855aa6828586c8c2fe462cd0748e722fc5facd070bf869ab2342859cbc9f0e25c942bf3bd2e1df2d2245facc5fc1c1ad3e5f8f54a481434ff23548b9152c925e3250a810ef5cc4486ac45ca862a444812468525c38902c91aaa912e54a859f2b))))
(br 75
(br 159
(br 119
(k 6 9 0x21cff4bc809427a84497250cad16cf2224292b5eaac4868221ccf8e8c921a5ca0296a1c868f52e50d28a023d43ac04a196b3e5ecb)
(k 7 11 0x4acacab1724aa2c1ad663d61a1427a9235ed2c2cc717a95a2cd432b2423590ecb3fd44aa8b9899210899ec4ab2cfea19e82fd0248af44092244cb933ce2cb868cf21452c8b67a843d87bad956bd19e4f4fecb80cd45c8733548d2e4cf1ae962e42c5124a942c3958898d74b2225ccac2e656cf459112f556a9))
(br 153
(br 119
(k 6 9 0x284b12e4489199792a58880a332d3d5929b0f528516cf192485322552f4086b11f210d64a8a126af490b24de21a5c9350e17497a1d9ecb)
(k 7 11 0x9f0a14fc642853f010b1205ea4d60210250963491366590135855a3d63538caf45089f968ab42c22cba9b5e99617a45a6ca97a822dab4b2ad0b116cb8cc84264b1a488b1168f18c4a9629b5e8589929b27c54a2dea1199793c4665e67a2d970d0b18a8952c60e17a6b11e2f9429513eb1456be2c52d2f5fe1429b5f821d4221ce2285728b32d9f2b))
(br 119
(k 6 9 0x484868cf8c87ac34869731926cbc8a838899205125c9428b67cac172a19aa562748c97aab2865b13)
(br 149
(k 6 10 0x434a12e4cf0bd33d4226443b2cad3d45897ea1a89fc7aa344c8bf40962508389224f1aea6354bf469720f6a10e250a2c50902bd67c648c97a2048d7a8c3102cf0e22eae542a9)
(k 7 13 0x54c84459671906788154c0642354b9136922343a916a9868a71ad070cb388b935b3c5e86b4f833d525c9c45cc04a145936332f067c045cc650d4f886cbcbf59c8c96a9286867aa519908bf2f46193e5f81ed429f67cdc2ccfe5f8b94fc1e6b1317e9791940480cb45f93ea19a85fc4ca989f2fe6f195e8ad97e9ea5f0144e430b)))))
(br 69
(br 159
(br 165
(k 7 13 0x4b4f52843bcc56197c41c9eb7129509729f1de2aca1628ab11a4b5dec3314be13d6f4712a56901448b73bc893150196889255015e8a930cb77a8a931542571de234c50f54ebbca9618893bd6e4f9ac4a98a808b730dea12295132894057a10256a7d422dd967f2027a8c52e46285d54a8656cf)
(br 85
(k 5 8 0x101315152a45c8c554c4456854a55012b9124f51362a1444952bd)
(br 101
(k 6 8 0x1ac7f33c3599e850fe67c5441e821d4359de9996a0c30c56adccf398b733d0b5f1863d99e2b490a6467a850a23b3d0d63fa567337)
(k 7 10 0x3fc4c97a277309f29966a192fb98629729f1fe265b2028689f33d157aa2e4f461a560e27c7f89a0c5052d0c34495a7acdeb20b78bcdc8bcb67a82dac2d942293052862a3550a33d522a48512abd18a54a8411d1256886a152ab715a509729faf89f112b717a27c9588ce411262c453250a145992167aa66f2b))))
(k 7 10 0x4857b0d3bc157199e91932e5e1feb717a509722e6ae9fa5c1caf895bd5193beb21867f1729f0ad86bfc488ff5099632d72efa58f51aa5c8b977c6452dea65c365f151372984de32869de792327ac85061433d08928553211125c8871de7950d2e5648477a642151577a8596cf))
(k 6 11 0x17a54adc35a2a3699e9f0ef8ac2c3be162f51121488aa44b17e4a92258a231533e56c327a162a92f57e1aa58c5c90a7e469b08685b95add2a54c67cac588955bcfd7a33ddecb))))))
(br 133
(br 87
(br 89
(k 7 11 0x11323289a2e404bfa4cdc89a034523223301aba9644e921234b8bae417f374c877a657311145a592e44d212268164ab444c3937820313a4a426fab8a88ea9964b2c4855a1dc2cafe0226490ab48b84d90c05921314cc4d72d5)
(k 7 10 0x1372b42a6f55e9df1113a45d213bc4c90144af4e6b73546292a448bd3bc959ca2a2269a22689162f511262c844568689bbe22226b96aaac48d325b95616e891631511231a062e22ab718c225324c5155bccddecb))
(br 147
(k 7 11 0x6491f27d1755897a2d86ad03da7c7a94280af4e625537618449eb4d55adc2c498c4d562ad862ae420971ce6e8aa54a995731156f55ec442e49097f3110b0145861ae552d50a72ac4dcf68f07ba88995089d5b9fc61956974a9312564c6a6894bc3d88922682cc6a64f4f54c66e8f2a60f5a99cd133d8508a144cc5013d6467f1063995626ea161a5d7acb)
(br 153
(br 75
(k 7 10 0x514ff142b90bf59956ad2424dc9e97eb923e5613f371574f4bc31972bf12b6196f558a12557a8fa4c4454880c852f222bf59b545594f13a21ca4a65726acbd6611150a1c8f2032f5e890a644dd325ca1ddecb)
(k 7 12 0x23d7b113542ce77a255a6a8a927d6ec31378a9230a14ae2b375e89088f42a733110e58c55decb17e26e3feae7aa22c312a7ab255a12abd13d2e52a50a1d962a5aab307f99d0aa6a726aa220e699214ad17a5fce4d517b112427a890b0e262dddf4d448a13d450aae7aa567790c4652208f2fcff4aaf662b717e95c4488b562a17f131375fc444dd0e559922657ead101978995fb55668b))
(k 5 7 0x292b9166ad02691719406422051f23f3125e8fc0480c8566d5))))
(br 137
(br 101
(br 147
(k 7 12 0x2be91912816a86aa2562a712a224975e825d7aa797858a9e2e7b14e29c2555b1fa98b1354a0962951121125f39af6be17c224bea723caf8baac28c9797825ebf3347a3e1d44bd7cfec304894244af4e613a6aa251622cafa58489330d186318f69512a5088b1cd53448f6bd9b91f2bd56b70ab112a7399533554609d28ca756d352f868508e68f29c8c8ca1fd4244a5d7acf)
(br 75
(k 6 11 0xab266c318630e672f33c5e814c9eac288cfd42bd678a8abe91071a8ae5867f0a9aac9fb0d66404ab30c3d98699cbc0439fd434d5867ecf5ec640f6434dec319244aad2ac5)
(br 87
(k 6 10 0x4353f454c7231aa588d52c50a2c58b1723262aac2661a0f66aaa27f27e2a69b9a47b356971959b3ca5a4252d154a8854541dd2258d2e1ab7)
(k 7 11 0xa15e850dad66cf1154a89519e9d59b0c1ab1918e7e3d8979aa464c53d88531cfc3dd2e2e2644ccfc8512a4495b1507fa9d2d6e10d489431522b3f14d54d5f9fd2d868b14e42842cfd4b16686a2b2f166314992c61b234390d23f4b455861238691799cfd1f558850e34b2462832313240d4cd5a5acd9ea3))))
(br 85
(br 87
(k 6 8 0x9531454d415ea9a890b73bd1212e44bbd721de4aac477a258b111722e4b1628a9add7a296b73162f0709f80865132589de1a11b1743572d5)
(br 81
(k 7 12 0xa927c4f9528b8b96acfcef33c5c962549ab1f0a99f9de1de890eb075c854cfdaa1533f3bc3564e549de5b9ad33968b7152d58f9dc6a854c1cd5478c54f9de112b78f854c1d9e850c54f92a77858b150a1624ca424ab1467bbd2e042a7d8ab113e225deb9938cf2543aae4679230eb4144a0e95b155311)
(br 75
(k 6 9 0x2a4b904ad524f9aebf2d13e62a1454af45cabe27eb9548ad2e64e2c495484a96288f0e267c9ddf11)
(k 7 10 0x14947c29a895eadc5499e33d3f0710a23e893bb545e92a569721629f254a962c443890a27e9150444c863e2144c54d44af56e49c61aa4478a99f9dc850a92dd12bd83871224b909d2267e770e25389f93d12856a88518a44aa45c8d530d5f448892a58b330775c94e2a58a23c5e9ecc3152d544c9e228b))))
(br 97
(br 69
(br 165
(k 3 4 0x4eadc2a50a2e65ad5)
(k 7 11 0x142102b977c544ae2a83aa4b095f8396e2855a6a8c52850a4b85688988a0e8117e8395a1c46788ae41dc833f912d554cfc9ba1a6a8c550828ae4811aa56a442b5dea18a89aca4bd18b114b817e8951a0e47ca14455a8125a8c8bf5191f4455ab92325c95a2151144b55533310d5b8949bc75204536927b568a6ae435d4d29252bd838814dd2929a82ae6224a44fcdcbf0da152b9288a944d7dab27))
(k 7 11 0x2cc7b2dc54867cae4f1109f166678ea5baa696d5025cce562f423e672b88a5c3be2a3bd0a22256a04b9112d55488fc34f6127172a9839aa77152ab8cf839aa850a9aba6667a84939291aacf54c465650c4093e19ead19e8954b5696a3))
(br 81
(br 61
(k 7 14 0x52c8fa5c938264b962c45014b97e232d5a5d1c4f8c512e93ae62227e0e4d4a3c644fc9dab23093d6d72314bf9591517240b24bf598c529b2786cbc6a94b2fe1ab713f1fd7e4fd0a0fe5793eb92fc5c97ed59385fc1c58a02d5a5c5c19483a22c51c5322226acfc6ad2d6608393a96af4448ca9693a8502cf)
(br 103
(k 6 9 0x1324b881429522a6233f102549ab2713513a40c5c40d4e0e1668915aa96ad2c6a844b565a2cca91664088f54cbd42356232b)
(k 7 11 0x324b1152d517e64842994ad224bf6aa2c58a5e2fdab2b23e77923444d510d246a9abcbe5622b5f52d168724693a2a27f5f24f23548c9222b94b8918afa9c1c194b9368b959b569652c429b507173154585caa45f91948d53572a655e4648e5b07172d5129628a925d731195a7c324bf868896a8a99630d15286b56962750d3544e9523551250afe56b7)))
(k 7 9 0x971193da96af25e47caf6499ead09f4b88ba18cf12eb9779531124622cb9438a591aaf3d84bcac2653a2f6a61c5734b4f84291156cac4643da3696af67c1c17f174584686b33e329907b4f9194c9070b71946ae55ed5)))))
(br 101
(br 119
(br 153
(k 7 13 0x21a58a8d0f1713a22515b5917579411132f11250d4ce6b70fe25e9d2856b458872b296cbd2e23a97a1c692a68121a43481a9a6546cf14251845cdc3a9374399e26e5054d5ca1cfe21ccf51c7c2269a28d9f27b58b3534cf1cca3a993111d28a2450b3c284813990aa3af8b933ca329a67c9e5ec3)
(k 7 11 0x28d1545c9e8b356841912ab112b75788702fa2696c30a0a96892faad471f0113533995d5625e6d25e28ea68961c9c5b99e23a88cdd5f033d2d42cf61841482cc6a6ab131454aec333e4e2ad2e45cff22e7fac4af8511d487a5b0c57ca994bafcb5175c96227e8725e3eab12ea592d52d1245527102972a67f9034b50b3d472b))
(br 127
(k 6 9 0xa5b0c21c95afa6e2dcc3a5d0c4850d919171671918a3f9199c8ab42cac4362a103014650d42c8e7e23e5399e7119e90a2c0ff234c91f619569509b3163e53854503233fc3696a3)
(br 145
(k 6 11 0xab855cc51fd630d42a8c2cc9b99a72af2ea5997a4a88697b3397a5c5e887598b308158c34ab0ce20566cf518c5099379570d2cd5e17a6f2ac874bd2c9795e3f99e1872f1fd7b27)
(k 7 12 0x1172dcab33ca5d4c832cc4b84bc7d2f33e4ec327e23f4b8b95624eafa5b1f618b329693a059ea312e435463155e282589ab0d28245af4489624592a52c8b5ed4d6e434a0cac4bd4c5bcfd8617b4b17a79166a36791952c97122588a352c972889126c48a2c976ac344d96e26c96a32c34baf65e4643796e67d2ca5956023d4e328167a8c589562ad8a244b113248a2c955babe2f33))))
(br 97
(br 119
(k 7 12 0x12f15689112b715255c44679372f505116ab082a3d16cf88c9c55a4e2ae961b54b27288aae7e2734b0b188aae624149f9735f162508a1b08a15cd2c58a22ab8a911222a167a8c50d2f4588b4489521d664ad9e123150c63aa9a895b88b127b594d33e5e29a9b7f96c454a956e3e22a67ce6575f25e4e6622bf390a15ca1b2f0b6ff8a8b917250c54a185c9dc5f1fe3e93a269a3fca167d2d4733)
(br 131
(br 153
(br 69
(k 7 11 0x94bd44d59e94a841eb292f4cfb38bd33c54a4eab9e9494d48fc34bd9789fa1b4d4a418a86a147154b3cbd5fd04a484ad045cc46565e82e6232b25f3f54a6b2d13f3550d4386a8e250cd50d6793d559012157b19)
(k 7 11 0xab4ac274d55988f5e8912c4589c61a27eb1558314851c68296a541c5565eac4aaa829497abf95a5c2e5564a44a5fe9b27eab548ab0a9adc7c5593654bd61a1022e53e2ad2a4451f33ca490aab54d042e4ff222ab54cb656a3))
(k 7 11 0x67cd50d21a4bcbf27cbd436b667c9c4a95610d4a972a95f8b12545f9622c52b5f0e2a90bf2c4e25c8734ab152e1529f0a194afc5c92a0beab54c7ccf0e25c8f5868852bf292ad2a4a4bf12a15ca1458d75f11f21511c1aad533f51845a5428d2b41086a5d4675146588951c50aab095a0af42e57e51b3e4f2b))
(k 6 10 0x47e9667b546784dd2e3ea30d59f8549425cc7c5c9424e63f3133c5c9433f51cac9089b4e61a959212845195f2a54345c7d5a21a9b11586a028b2632b5b84d8a395c7dab33)))
(br 89
(br 145
(k 7 11 0x15a6aa5caba56284c91926ac046492a35603574da8c26a024a8992857e5585f92a9b578c90b94f97e10a712a59f2b518cf25487038c34b94392a27d7e970995f8bd2652aaf1324359227d72284710e250d2501102a967a8e9707)
(k 6 10 0x1438fab44bd2ed509564972142635f8d54b8a91aa979fa8c6a82ad2e67d2c52e3e1434b67a8c2235556942bf388992f42ad2e544fec94a93f28c27d472d0a147e5e8b95667d2d7307))
(k 7 13 0x868c52e53e3152a47cf53551154a8c444f52f4751ea5e97d52067144d54b90b0d2f42e4ea12b2b2faa6ae0d667a7ca8a630d2f64e2f4af1393b8c5429524352e3155e5eccc1de1a5e82fc353f27588950f547e1a5e9e45452a58a5c17e1a3fc5f4a8c52e45b2148c91a42a4e794f8629729f33c3ca5a2c4573b9ea5f54a8c8688d162c58babe9707)))))))))
(br 121
(br 100
(br 119
(br 137
(k 7 10 0x65284c509345a142d91615cb1558a126424d572710b45d2c45849ac55685989b41f4b955a5c4c90a22c9756acc93853a6491a592715a8594f4b1f850d2c314a1b7aacae0a1559cc8549c94a620fa56d148590d2e8e7b)
(k 7 11 0x46d0b2168da4e6d14d506362ae4e7b131404915063693a5c8091b29b273d90d40453a4e85bd52e18a54deb270f541c6e634b0ad07b4e95b453294124e7b16698c2cea404988a2d2e028c93c8c9750b2112e4fc50d34f60fe2ad222acdb539892185c1490a2e202aa9479e9eb3f4c41b4fa1b4ca142ab428857ad364e14d419b4216823d485a69ec7aa5e36b1))
(br 134
(br 141
(k 7 10 0x1d5411eb23226b333c3d4da8a99eb70da2968b2446d9899e91b14568650c6ad4089d2a46d208a599522184a589b8aa44123153295a5ca054735115a78fe53458c568e2446ac8448a8c36ac54e102628ea6aa8c6aac57319)
(br 165
(k 7 10 0x1667522c2f9063b97b28e2b9dcf624519599191668ac5c5d4ad9ac4d168d1aa558d52b4ab3a9151aa8a92156c4d16a91622c60e4c51589adc4c5161b51a17a4597c9fa624c5aa6d04997a46899ed22c5)
(k 7 10 0x9b2ac274918cb2c5498aaad6c94a623165f13051a9d014d91317d5665c8c1b4a9898a9315562268d2a4c5ad8911fcb7122c565cfc678d51d52e204a90c24eb3c6aa5d068090119e4ba0d16314b7162a91625cc54459062e56e629526d25d560912053662cbd2118a40ac59733)))
(br 94
(br 128
(k 5 9 0x32a1411e4e9336f9a98a42c4c2ad1e4093a195324850abf)
(k 7 11 0x18ab9085d14be538a73c8479568da148da458a08bc2d7e6d2165b98a7918a2ea0a915ccc40db531063faae8118a1757291828b95f8ab46c47994918a78dcd48d88f134a733e5e33e4f0590c64132799891748d1b308859524dd6c2e8792a66618ca936a0c3ca9d021067905d41c1522f51051568da144c93a429963254d2116e4c617455693555c8596f4526a915c9312458b13))
(br 89
(k 7 10 0x123246bf44c428ca40442953196ac8448532488852b4d53f9074bc978b72344c5157e51c5d1a17e81355534b10132cfe22ef535501246bf14b22dab13468811ead554cfc80a324660a21456ca79abd43689b42c05195184295b352a497c66271b)
(br 84
(k 6 8 0x2b455b148b97e9086ac854f1904fea2835f88329c8dcfd62f5115174855088aa2d5a157231570733d8b1327e90875a68f54c88d9566d33d0b01)
(k 7 11 0xfb1910a3e93f33ccb01054d1b9895ccf42a8429ccb9889789ab4404f58da16558a1274a71727aa459629651bd4a7404fe1153d50624ca3329b48d945a594b4997d1a1237ac1d3617332c04314cb1318a272c54890a0e69c99489a44a736cc4272a398c551717))))))
(br 92
(br 130
(k 7 11 0x13a247430ba56c4cb6456166124685a3289a4416e4e85822b3585a46322dd0b2464921642eae5b26a9189af444d1a8c93126a9185acc52d318a89105b2ac8b1cc85a8e7ba5cc416ca39ee97298983dd1c55a4c27e9655a8c4ea44558b4a9a7b2acae2c43daae8e286ab1176b4996e4eef)
(br 95
(k 5 6 0x6ac642ae1a8d0a12349555aa42a66a0f66d2628acce2f0b)
(br 140
(k 7 13 0x1aa5b13a41c6c67b2c25e6a8bc2c534ea628d50c53561b1b19ecb42e5e10275048a67418690b77c545eb1486b56967909d9a86577826543351aa77cc42ce5f1b13a1d4d5a6c9cda2f424e62efab8c50ca3a8b32771651e373548c4c1b5de3be2a43424672bd6282dc344b9b5aab121a7788a9e4539aa6da68ef4e966a3)
(k 7 11 0x1ab0d3bc22ab14f5df2721a54c1c9f85724e4f1320e89a1a44d524a43ac6d2777d3489aa644e6a46ddf0b1358d99632c899464acd54216cab12a255621ee264ec5c55a36355072b6970d12ab34688d2841b4914ac5c3c91a0eed5a5c34898499e562bd628b321b1b0a14a89fd155789aad5323))))
(br 94
(br 85
(br 88
(k 6 10 0xa99df0b0da3e8ca7ad343bcca1b58a7ac44809ea49dde23c9522677a258a49098a327ad4c464f5a6c5e1652c4c60a8c8917ac9dde1e4499b58a5f093c563210b1932849dde657a842cc489c8d8b51)
(k 7 13 0x3d5132fc952662dc9b90a1489880c843a90b464b742c4c42e7b05448792824065a4563313233053e8779e453d2741898c9ddf057a82fbbca9a0a262809eb271131b44c83cce82b70f53ca270b4aa44629ea404f590933247515f9414048a92142c648391236b1626a9))
(br 95
(k 5 8 0x2c4a90fe23d8a7b07391a5e152436468cd9c54932545631799a6c45d1e4052145d3b0b)
(br 130
(k 6 10 0x9b13622c9da5c6419ef54644193645cc6a7271574dc8c15a7f314f645c4c1175398945274912632741848c4d2f0b08348883a784499e59cf467b16262cc9089758a9c1747f29f0b48a0e331b)
(k 7 11 0x852269d1e4408858994d90aa42e92125e90975ea6290d46d0a911ea628c53d6a686915314f58dac4435018d91b549313d50d0a97aa1a80c849521ab14d8ef12149e1677cc458a544ec065a244196161d4853d6372107554a4222aa94087510677bd5225d0918a9ea7913a4283dc6cca29b1b7aac63297))))
(br 98
(k 7 9 0x82a442b6de2b652255138da84465220daab1569558858a3d1b14699aad43171221131b095a5afc99a3683c64a58796a87713ef542c8d630d2968993144d0b8284a69644e7e4151398a849386d98ac556ef16233d4226d0d5f896bbd1322636cfc58a27231622825b4a85b89c1d56a9)
(br 106
(k 6 11 0x1532311b20d4652e2690953191132632125448632974c88127c0da9b4f92aab58b2c11aab2729b2967b8b89b8684b52330951a5a351926c8ba42a8c2d6643421a989b53685a5562bf)
(k 7 13 0x4650a10b198292325c93a3691a149d2a5ea4ac845089512a9b55c5c49d3a2750649e0a06d2bc9d56ef24626685454f58cc34a2a421568d1373307b46d2ca92562e0f54689554ccc3d49599a6c4cc6d1ed1a54d2e1abf))))))
(br 133
(br 101
(br 100
(k 7 11 0x21556b126254d4f55e470544c6291b4288549e463152f2110a49d2227ca71ea62a44da8ac5c9c8e6428b1486664cd2eef1055089a94535a140813acd65e6d1aa42c85323d4359213199489ae522b305c9aab38f8f5918ad898b090aa10a1244ea6aae45090ac52b458bd666f9)
(br 88
(k 7 11 0xc62273748d32a11068991b1435791c14aa86d31a26ab24646491c142869e44e4eab4fc844c6a28aa5a1b5154cc4acb542214d58c95344d1b82c5c8a88aaae360da44943372a71941842a2aa199bbc918730e6854566621488b14f510a7aa2a968f591d5d56f9)
(k 7 13 0x244415dea11220f71341441c6d429f0898f242d05577c842cd48891342c84953bc88885abbe542ab0a14666a7ca2e25e7a464978988b9de7ca856e44c9525d32075314da4ac5cabbbcf911755df313558b33be0ab90f92cd2e12d7ca5556d5)))
(br 89
(br 106
(k 6 9 0x1329723432a5423633130998b826c04ad9088ba34a91728092155e3299152ad89b2452d3a2b592203450f7210f54c6d2469014851730ccc1ee3226e7b80c3d32bf)
(k 7 13 0x234bf17ebd09f18e364644dc04f5414245ea809ad92850f5a2865254f5889191eb058d889a74989eb454457e44d174854504d3a832c6442c041de914c5019ebd4d6464f582c6d9225ec92231314287a544d51b48c1572991225f8486af13099aaf1330cdc8ba0a4dd7e09699916bfa1a5e811179ea4282c6d92ad))
(br 85
(br 106
(k 6 8 0x588bf898f2950916498a2fd722e4968dab12452b1717248d8aa9098afd2a132bf7a8a9629132fd72f9)
(br 91
(k 7 13 0x4151312a296899d5052569a8ac5c8292a4151549836d355789bbc52d114a95312a36d2d5789be42748d9b48577a2a7cb245c9124a921242829b51328689d2dde262792424a844d5e27117cb145c92144864a1491112a91225490144c8505478b93144a8c57ccf45c98a14488a4d2b3122b193c94b45511044cde662a4b9246974d22a27a892e519a6d5e26bd)
(br 136
(k 7 10 0x3e41d4f647823ea62a6873d44ddeb90a989831ac513113509627b2268f7782c4c75709bd5e7b132267b24689a3df2c513d27aef448b11e52a2a43e4c6b16283e52a2258b57898488c53d5625c98c195155c8bf7a9e45c95762c4cf63bc99aa62fe46f544d1ebd)
(k 7 12 0xf542a0d010b17aa02a925417c8a93142a0c957aa0317262262854183aa64318f2858092b210991422c6a68598bbc4f5de18d1706d4abbd32b92424a898d4c837795245c4aa03211533c8c641bbd0ac5062b24b121e89418950c598a3244a0cf21f458b15011629531890a0a1f480a32855898c48952629213a88c9ea5158a0d1ebd))))
(br 73
(br 106
(k 5 6 0x192ad3d458c6462992324c6324bf45c843248b3a8bf4c8c90c28aafcc6f9)
(br 91
(k 6 9 0xbd22ab9077ae4f2095314f2bd2e5f30f0bd2628ac5c8abbd730513e778851b4795e9178a8f52b4b918b390f289af5f2c9)
(k 7 12 0x1171ea82844e8a8b4b84091e635faf4c90979a9f28b8bf25cc6b905f90f77a2423d7e9512f23c7788f1eea6798783ca657ef55e84b97ebd17a7b16254a3d8a3e41e61eef5cc4441522264a92457a1199a9f32f44c8ba34308bd3bd23055c8f91f21862eb95f8898bd91a2a6117a9891345e2a2fc8acbdf28126297c8592ad)))
(k 7 13 0x48cf9444ad2dd1b08da14ad4f9053e56ec52468a82b647054f898cbc4064610a8b4bc6e421eb1b8b897778ad7cb242450631501648972fc24432ac52e5f9ee221ccbf4c839b255a0853993ac95b8972fc5fa644152164ab4214ad4b842c85931b3193348c18e4680cbc80c8431ac446ea6919df052364064248cef829374065ec9266bf47af4464bf23280a62c9908a1a4e99afe2e048cbdeac92fdf2d5)))))
(br 137
(br 101
(br 98
(k 7 10 0x8bb24b70a15b90755a5411256adccf50883a5450a1488a2556142972b420ea19e95a8564be422d422ad11448b9224a14b8c907b2e89741e224855aa120a445568930890c446ab2488a5d220639ba8450aac19f1b508a356b250a9f)
(br 100
(k 6 10 0x67acc42a7c14f1733ce62462a0d651c04a114251ab48bc650a2ac4295a9f0b13554f17056a153ecf9398c568ad41456b551514256a153e1ec6a9b4cf4561a122d52b456a15f2b7)
(k 7 11 0x2cd424bc8d171352a67f50a0a1942a67f509d6329f1222ccf9414fe0ca22ea13aa7c50ace32cf03ac3433d229f3e42b9f29531aac254f9508f91f29555adc4650a3c8b78b883a14f90c65ba543f9074a87b2366342a7d42135415159390d1f4f92850a0da83c9d2a6355ac40ef0d46562465322457241cf91075cadd2ad5)))
(br 85
(br 106
(k 7 12 0x957ca1a9912ab11352de0216248c9cb78681b4fa9f8cb2414d36923270da48a34b78b86d0dabf8687d254910db3506b3e92ab7057989228d7cae40c29f13736a34955c836a0e9558b146499e4a84692a512c283c44915c92333c43d6223c850b695a0c1d8aa9)
(br 136
(k 7 12 0x89284950b71948d9167c9415b9de854151225a48bbc7cadd2abd20a3a92a4684aa0abd3e56e49c2a67b32cb44fd274492f057785ba5552b906116e821b4859b92d4dd7226ef92b6679f25fc85423e49f2f495127519b49684b492bd9ba424ddf2855888dd052d0f99e97f370898da3d52c5)
(br 131
(k 7 10 0x3e42151a54c5c249322659e52e2e1d45ba55f25345d54ae42850a27e2e10f42c044fa855217275142857cb242e4b132464a166a15348962858c82c63280a15524cd1751c48a1f535baf47ca0245d4228258aa4a0962bd14258c5cba13e8b9f2b1050cc5f24fb250ac5)
(br 141
(k 7 12 0x2f40d741abbbc4664222b19548a986844c357256c42cfd8a505050895488962a141ee7a44adc5850aa687d8ac657b470ca2648524e429ec97135414859fc64fa46442a7c8cbbca95084696f0d0b78f8951325b9f4d6ef29aa95c8ef464a913d585192267e98adc485122a50f86a3298a157a284b10da4bc85315d4909194c5928562d4c2155227d4211aa943572224852a58acf)
(k 7 10 0x2e4c50915e9ec5057a891de27450a159219244a158a224915ecc4232915ec54434a93e8570ea52caeef509124a815d4244a14957c87d25480aa4912a61450f7c85140682895e882a2a7d1f20a22b9e46d44a544888a1528933e82284913d9d5734d)))))
(br 89
(br 106
(k 6 9 0x2fc464f60919851a7b5fa641ed0746830a048aa3632b915a4c90a2663240485202612971746b242331b67849ab592a9)
(k 7 11 0x24a7c142758c9521251acf444a312e416327788b11997c6d1a991158c97e8890746d0a5691b20b193bd32bd0cf508b94889333d1a23633e968aa35461ec4351a54cbc8c94b4153e21a9aa3435aa59f1b4c8a946435c1c4653e2028d2a59f1b4291b28a9a9354362a8d13e8bbbc398a32350227c46b3e3685081435264bd1b67aa55ac9))
(br 100
(k 7 10 0x316b67b22a8b1aa5b8d562d2c36a0e10a833da2a67c6c5b99e3153f2105698a9fa58428636a9b517170ad8a856b551b9388aa2c458f6d519f1b46836ae56e4bd1b62c345b9aa26ad52dd72215352355a22d073558af9)
(k 7 12 0x2c56e14710d328fb173da657ed5132588ef13a5fa640febf8bb54f611745afd261d4d5454a5a37054f94b43ca6a0ca15bae46a99e4f86a9e4d63bc9f3d82b51144ca50d2e482a7c86972b73551633e36c5)))))
(br 101
(br 119
(k 7 10 0x13352c971056492f270b325d931b13d0be5898a898f836d3435914c5085448da8cac41b4919e86d58b2636ab27e8a912568484e6a1326662ac4288336b2636b70b913d8fac60a4dd0516f4b2665bb1499ac54218a58d0d5630648d0c58ccc2850a48be44f89f48acd9317)
(br 145
(k 7 10 0x79156a30ab93a544c9720cf4dd2d279792ad51f29a886a6e5e26d1949c33c9f4ecd44fa2e7ca1546c90ab7c8c928491192a34f8b928418cf2ab4ab14319325586498c26cc5a5a4e31aae1a08562aadf22969b272a5b162eb1)
(k 7 11 0x5b9aa1375358842a8d8aab04fac6a633d4659c641565b99f0d0fe1b455a44b131a7cf9a98a998a9f22e4fb3d4645ccf4bc67a8d66c90f95b859b3c629ab178c84a6a63162e9f07aa6d0208a811029f9a8610fe4da061a315f2cf25e588850838b9b53e355f2b7648b73140ea5bb248cac6a70d0c95b98af9192205621f2c9354955b8892548562c5d5733)))
(br 141
(br 85
(br 119
(k 7 12 0x1413598aa30c918e8651c5c1167a7a92a435314641e4f6f558895051d052a1e48f8daa33a8204514a9e4d658d3423f41519157215b4492f0f6281ec9f8f8ae23c911223ea6448a14d73d0fa4f531464f542ac59353)
(br 131
(k 7 11 0x1171329f202a9314282a941af41528315301648a9628a0b143561a8bd2d724c50d464f518ab95e9e44f91522a4356e755c864c04185164fae58aa30a343d231412a69b4b5c92321a16d53416280f2488d6b7418c7415ea541193ec353526d3e3d5015493506d86b54952357206d2fcd4369730d202a92558a1ea629242550131c3d7ab1)
(k 7 11 0xa90f5548a92f917246a980b244492e91a2e5b89535552b911258a4222428cd5216b6b1868b125c86c8c8ba252a23e2c4429aaa0c86b75324258a022c5eb2354b14163338b87b2c489112952b68ca3eb9a9a46bd2026a8892846aaa58a2a572cf)))
(k 7 11 0x82a1f1727c21f175893ec504aa0d7277a0a40483a5444bbcd50a1368c2b987adc11a9093e912858acf16e4059e48cb7202cf868cf41c2e60e67a062e246ad246b92027a97262a0d3ec91de4692f11b176a93e13e97c650f4157a20283c8ca98992450511a4890aa331c5c404b92b485519de9f648464a94c95a4c5014288590842c0546c94159eb3))
(br 85
(br 131
(k 7 12 0x2ae87a4f0d3e4a921a7c952c917250a2e868952e5f254b14bd11a27daa4a9173e46aa4f0d2a5920bf0d2725cbe480aa495628629247c8bf5713a2a5eb3309525cc70f5eac4085a4ac57a869f22a62ebf1525e8a9162bd3b93e324b92c48d2a4c58b87ca7c40880aa4c535c5ed6152b1152c91f25492ac5aa8c9314629f25e9dc6497a9f1922e51a4ccbd549454b53962c5cf34b)
(k 6 8 0x2f4b91725096254b14254a97a854bd57a5c8a12e4b12a58b111ea808b12e48d162c58688d21ab910d58b152a09590c34909624abd552d5))
(k 6 11 0x26c2a51935936c92e426dea5cc44435012e592a3296548954d95b4dd92ad08d4c90d11b016497225552d50bf13a6ac045ea553610a8340495202274815f89d4352abd1922657e4ab544aae69707)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [107] [105, 120, 102, 99] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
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
