import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H2.R1.H3.R1.H2`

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

def rootR118 : Nat := 0x400080000000000000000000000000
def rootB118 : Nat := 0x20000000000000000000002003ffa00000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 118 ∨ x.val ∈ ([103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 ≤ x.val ∧ x.val < 118) ∨ x.val = 217 ∨ x.val ∈ ([105, 107, 129] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 125
(br 123
(br 92
(br 99
(br 97
(k 7 10 0x17a7aa7c488f524672495e254a6c344692f53a16cd12f43c88132c453e04f9fd4b112f4e2fd10745652455197a83cca57a07f5a8f29f09d7e95251d37475de87122475073ca6c244ce8387916a3c9a6868388ab49b8652d686205fa549ea45415a653f906294f3110f292bd536c1)
(br 89
(k 7 10 0x23a409253f51a8f136b713146a3a99262689324ac78a660e3c56e69136244f1469314e48e9cdfaaf25692894c5c4e4cda09a2465412a73948cad6ef5176418a7aab2d4c422c8f20c973303890eb55d89941d94d2244a923c99ade820f12a51f370c71b4cc2324d9534755d1e4cc8e3b11)
(br 65
(k 8 12 0x1072dc31847c767628296a6c8f11e9f91c44838fd334f14556e21a8ab0460c1c78a2ab74d8b5262fd1a298c555a26468bf43c536b7969314ec86ad44c9821b4795ba6c41c8f91a7c3c89f26d825a89dc8e2aad889a44a5364781ce869f26d82244cd11a6099a48d0d6e49515474489538aca44d9834ee865bc4447983a1848ce6a71956bd4a9854e5268d4491c6491a76fd8388ca52b524498a7288bf4254d246c568612948c5a8eb313d6869f0fd83a35822833b2b4a1a66304f19da34998cd4549290ef19d8cd28268a63153c6a6951392362ea9a456eaf)
(br 77
(k 8 12 0x10721b250c69dc740f14c676692f51f172562ecadb2892a5b114c53e45495922b7306820c69f18214d5a693c93b15aaf15af51077a98d1b4326288922445822dd9a4651d11daec45e221c9f182f52bc4452d0c7393c56e4758221c4394c734ed5a693c85691e66bd4af21a4a60f3b11e21f079d9cc6346ccc2b4ca2ec98ab4d22f40753cc44d25ea3c52b068220e5262265149889e43f4c1328c12b4f3314f898a64266621e3074567669122608c156abd1a1fa78cb4af0993288f3cc463b23)
(k 7 11 0x2f8e69f2761ccbd4eea623b114ee4616a4c6465ea7ce2fd17a34888bbc8ebf488ad4f1528889eb1917afd4fa3c43a765293357adc6691119b314ec7ec764611a8ec8c345317e97b533983f4ef8ecec73479331fa9f1113c5314fc8c1a3451933157d4c3f6471d29a64438874c8918e66947854a3c3988727cc74313e438a91527358d1f238888f2b5eabb)))))
(br 77
(br 96
(br 119
(k 5 7 0x1225d88d1e4911fe62a103c8ff2f618245ab31898730a16a9fc3fab4aaa464711)
(k 8 14 0x22a8e9e47f2528e91598a8492a1e8ea2b4920af514243c8aa0a529fd26a92624a5315094357836c9448cc6221fa8d316924552f7a846a4c9292f9495750e62af0fd43cd252513495314f939495316a94397c4492a5ef54091d4941b64b1111d8aca443c7f349435787f475273954c5c4ed134a6ce16c49aecc6177314e4468ff1525e2ee6250e735743e2e286831aa9318a97bd6561b53310f9d9a43fa84af09c9c54a5693a935489cd9ca11259b8af3d6724c4af286376912f4ad437ac3c988b5a4e6e24e5614293978579433144687451110fe3cbd449abe720bf5291a354f341399412231d548c578ccd3f0d1158b841c351595894c4d172ae2ed394adab0d263050fe4e95b15498810f29f57827cf2ad0fe16d0f408daa5102368bb27cf2d58881b6228ac8c27e2286a2f2f06d28297ce61a8acadead1))
(br 120
(k 7 12 0x12b2f48795224d115dc34434ea2a4d145c8e93f0d5290d4ad1741e2a1532b1435089f2a527170a94994350c364a1661d5164fc3448c5e224bc9f2457a8f17a2466d2557617666c9450d766d166952f62e465156890f34457a2249aee1a9916622b0f688a0a5f3943c24d3a459671d86848a348788348cbc59c762eb7)
(br 104
(k 7 9 0x1ea2db5456888b54db1515a6aa5a45dea9120a4a9176a8951b6221aa9149bf4255fa4887520c8ba456e45c3ca7c22a9f3cbf49156abc2565da4c48af4f5478af24d5a9d11e2529ca4c4fabc9c93b8ac455a0f3153f52d07ec4515a487eaee5a6923691a5621b333ca4daaa9)
(br 136
(k 8 12 0x3344e83fa4d9ab309f8aa0a415fa6a91ea9166458f22cc1d57ea1a2e720ea4dd5b512af3908fa8a726d13e5448f8e95b3354c346693a274cd13ea93f85b9a45dcbc5487ad45435db543c95e54a7cda4ec54a7c2a4cda1cbe1e2052d0955d93a549a454a7c4b576d513a3c9061c49da19672f7e88f0ad26471498389eb5119a5dd1686285672f142d548c5c368951b5fa2b48f488910938e89348adc8e8935d9228f22a9c92a47526ad4e8ad0716ac74348bb479b447a444646ad54da0f24b6c224eab372ab3b8e88ea5ed5a4bf552ef)
(br 152
(k 7 10 0x7914249a2e77a4477bf42861a16e934a8b70bb4796e9316ea15989328434926fd1339c9fa22a5b3a89348addde9d049adc4796e7ed2566264d523a4ca4e2e3546aa844c8915b88a92b1d7e822a45aa9377b342b49d8684e922ad2de2eaf)
(k 8 14 0x7a9420e2f511e4ca84db150ad49942454a8c1d177aa44a4bf4287178a922434bd5b8408bd48c5d5aaf17a7e8b33bcbd478389431d226499670f17a234509271d8b91324dde915b8ef56a744557a7e89328449a9422f2541522bd4792b2bc37af55a2667e9229325648a85aaa91025b8246a147844e8e91a85326d10d4c95aaf8a90d2f47a9425ea3c4ae2a3d672267398e8b34751387adcad4e9414741fceb492f4529265097a8f15e5eab5520a9499ea5097a8f0bd388b33bcbda0adc1ea6d2562e7797a99669334bc1c4814995f1717633497aed26ef13e2a55abd7e8931525ba84bd15a2f4955b8bd47bd42dd262dd4246d2f5ebbc5e8629eb2f4c85e9eb2f56845cbca5c756e287252f4f547c5d2319))))))
(br 55
(br 84
(k 8 12 0x713551111e5bcec7894223d238895f1d23294a4a57892a3c4aadcc1182af2661c53777c463a12295089b1a9e2249189c45aaab1aa22c3486d6aa3e222268f5095ebb0ea9592548a1e43cbb0e22999dfa21e494eb3b17695d3d822674f4ac235fabb479294648a91944626446766909dca58268a355a4444e54a4aceac10ef436728c89bbbe22ad14a95c1c5292b3be66305117ea3e3a53ca0b4496a92244fda78569fc9143e272913326eef8e9374ce9e4ccfd24627116aa4c244952855617a889a2fd17a88ab4508a188b550e21ed53f52e4750f2528890f48d3b9ca3aad22687a3ad52724e53f8ca3aa4bf44b539a9c6c43c7ea2a86ce51da9c1d26c3)
(br 119
(k 7 11 0x111247314ed1d2222449cb25fa345115689cc6c2c915a492afd14f8d91e46d3babc463a9309356b0c5089123c56a66976589161b048c942474993f4d549b3415a8f3988da5c8c95a8f8998623a30e63151a288d148896c65a444b5318da269bbf526bb)
(k 8 15 0x5ba74274be11e65c6488bf4e6444cb2dcfd9d87e97cb708d48b2d5e2dc5bc545ba7450a621fd0f88b3420d6ef1222fd16e7e8f55699624a9cadcad3f4cb8e9aa914a86695a304ad57a34668a15d856a355f430cd88b1448c641a4d588929226bb658ad27264b2d5efd40c5c36846a32cb2dcad578af23232d762dd1941d5e8b7882b52661c64b70f14c91e5ba2d3a19657a3495b15830d07e96e9d12264b34325fa5babd160cd8c9fa454989761af41154659691065d4e62fd5d86199620a7f1c48d49ab41fd2624ccb468f55ba95822f438a4c4a4e2c311b28b0749861ce5ea8d17a30c8385f8dd3d1349c645d87f46d2d6197a2344fe4688b0d26fd4e94115a24d8265d4c5684a9235365c6445491899162a69141adc919314dd3b48d173485dcb4554954151556977310452562b39a9bf55ed1)))
(br 44
(br 136
(k 8 14 0xd13c49108b27e7278a74cd12645441b053e272c13c61a22a9d27213b318ab05a2156598b3348f54fc5c60c36a27f099a55e224d7a10f245263d5072f3562e12e49b05a20654a93acd59adc25de22ac9727d822cd9ac5131524af334ca27ca4b0d7a1ab3b09f2ee5b130d26a89320cb397d3e2e3050526315355a2fd2ae7ea6624cc311eab24a629aaa1b089310e458fe474c355accab8933fa670d83882a5d5a30c459861d526796881d6768b0fec35faa44f8a98e9135d822b1d4e5269d12647aa4c1ab91d23b152af3915aa915661b04fe454732ec96a2a65139aa8c38aab5220e6931fc8b08722e2a3999461915499e44fb044997ea91165241969e9dc7526972265faedfaef)
(br 120
(k 7 11 0x48cc513b1074f5bc5c2772b8382dccb311062dd1649cee2f250b59894f16b318d895276b53165627d3b4ae4b0d1a25e8cb099689666927cc33f92524a38c1c59b2c256762cd17b294f4eea22ceb2994688da4a8f0fe49b0553150b38b8952d61a166496568f32d1a256931272507549b05522fc4a86592c5d6f1d)
(br 152
(k 8 14 0xb513b5aa2c60922107155aa7c2d6ba27caf0cb82a767227c458932853eb509f3452665a745689f22da28babe2a2bd9a24456c5422a754fb048b966cd166304ad8b84fc1c61ab61ab5a89fc2af154e53a4b42ce562b62f15489172cd9a264cb09da665686c1cd52868a865aaf0da8ab56a8d1a20bf9ca4c8b91a82a5a8b272b34e98266adc959a2236b5127154c89ca4ccd5b8142bf4591549ad5aa0fe5d986a1609151154ed842ecb58bafc2662ad165bbc898899944be4a57c57d4e2b07a491b1271513b610d227d1d2ed266511349996bf778d54149dc55a2fd)
(br 148
(k 8 14 0x2549922aad0992b5228d07ac5d22b70a7c5d22fd0389de6d8a89684c95b4322ecb41dea8d196ef488778812462f4f7eaec434d19c8276d13f87111a992b523152824882360ef568ce68622a992b41fc8ea462acb77859c3c911de4ed16254f549967395b82f6c2917ea742c315a1899102ad1ea499426590d4c8455ea81569fc8da0e9d9077a8b3659c6a253c204c34929e10265a4c5dfab50d156883a4a8f0b392adc4984f30d0e458fed5508839fa7915ac35e8454b538c1c496a2b705ac5542d53f69253c286c313226b73f45069e68b565a3f4d50fd43cd2b716e839aaab0ad354ef43b0c999255b89121e534acd16a88d2d55a1fd0f2d456cce0e7ea4e76a9)
(k 6 10 0x197150c58b8af10d3f98af54f815a71274fe53cf2935488ab2ddf391524ad823060a16ef53565a0a96acb4609ab238a86ac34658d596849aa6771521a8abd672d1)))))
(br 165
(br 89
(k 8 14 0xd1232a12f44ea4c4551d14943c9542a913e30c4650244ad45293e658889529268a0c81498cd5e8a51195aa7c689493457666952932f4e2fd122788889ea9129ef18c9de1a2937e86896c68bf4ef1fa77c44f50ca45af44bd1d2f93153d1d7ea4d3a2735310fa990e4752f4991c8d578a48a4c44968711d8888b91da4c465e2bea68b25e83a228325e4748e205fa935aa6444e3212543a35e248881445310ca46a55fa0e76b12a4c91a7892353579313c53911619d2622e5f2bc2f8af4f30d060d13ab0c8ea4cff190c33fbbc54d1d30d063451afd4e88b8aacbdde23a5dcbe93110f5a89497eca477a0f310bb9689399843d1c48a22a8d565e5b555256621272f25a2be5f178ec656acb1133a8fa45931142789271d58ca48a13c62f4f44cfe20c8b1ea3c461145267f0ce458fe9d6689312ba792b4384a8eb1d49a8552b7)
(br 97
(k 7 11 0x19cc1222ad1fa88afc4b93e4899656af404f49b055a21e32e2a20e23430979d597192268d8bd4be328a86388bf53a10f110d62fa4d524651346c6acb4bd1825493146c305062fcbdfb114fb4406765a74a91aa65a44ad43919262306531326e1825f97c453eef)
(br 73
(k 8 12 0x8aa33770fe2d45aab6325048acc45f3356e9519632cb75f84cbf4be2d51117ec123a2fe92fd4f8fd2d45ba84668b74e96a5349d7ec444756ef14a897c44489823d56b290fe2b48aa4ac146d4425ead226cb5ac6432471a7bf503170718c90f24512568718b88916f1929f2b23288a3aad35889464252a15b91d55ca160cacbea90fd9491743c4ae9e2444ad325f66c649f95a17e1f11232f1978cb2328aa1e4654f95ade823f5134faf48a8676093a3d505283154894144c89b04af12d8ba262b4d58ad44fe1225698317183134680bf17489e2184792462aaf1174567295b056e0b757c548aa44f122a458992f895cbc8da791589a763245c1d56e56c65114548aced135484aa0b194542b4bb979aa2677744d3f110be2765a9cc5dfad1)
(k 7 11 0x68a64b71aa8384657afd1ea5e95e99356a67318c27da250caf8b8d53f4f52bea61a3112847a868a7e236331868c6e26bb0438fed189857c5c68a2e77cec4592e57d4ce61de5da1cc6cb1aa5b8c1355072dd422ddea1ea57cbc3053e509ea57d0ca792e3142fa355ecb15e22a78abd2ab78b85bcb413efd132b760c445bbd47ea2a53e322de2ecb13e8c91725a8ca2b535babda283))))
(br 176
(br 33
(k 8 15 0x5bbc45b932af13b4793b658716aad4609fa2327eaec9cb2cae126106b54bbf4c1348bb1fa976aa044893228452bc4a9a4452bf576233070bb3c63262c447898a51d334fe32cb1224c502fd5a893244a166acc222b53054a09323cea5dad46ab34c15083289338bf488d145699739488889825da94334bb47916a1368cb3f47e9aa658fd266cb8c861aee22b5334c11195aab502ef15e12d52adde216eaf4892911e5787149d0cef106b7608af15398ab5fad11222b491578c92829166af44e62a44e32294b5948bb18a91182750933a9135d892adc8f4891682116499d443aec2d526ad34853e2a89a4ca1122568b55dc45aa16a9325c44cce8da0e916188b05691f370ad47ceddf112bc4591e0b395a450e3aa84175aa568d23549593911f338ca94e211156ad42f8a6a13aa4e3aa9)
(br 22
(br 84
(k 7 9 0x19c9b8e27f11d88a3c2851e43aec224634b9113f85a9425343b0c2dd224385ac451eb30ea8891118a6aa84af8e887ca51d123aaa1e8ec46768b05691c569aa53388a50c1a0a3a75355565084795b19103290896a91e56c456a93)
(br 104
(k 6 9 0x3c449b048b22abb045907152455e25282a2a8360adc60830cda9d0dabb2462aef12d4c60a6a83e9224ecc62afd)
(k 8 14 0x4745a9e260a842b632932327e8a12bcf53f8a12bcf536850cfd41d8e920fd38a4c7e8f15a97c5b9fa5a9e33b0f11b4915babd1624462b04a898a264ad093a8a5acb8cad4948973493efd40c5c4656a969fa2d4af8a832e26a7cfcfd5d99a2dccb788b53f47e95f151fabb1facd408cd088ad49d3351e14a4754750ad45da3a9d65c6427d022ed4afd2deba1fa8aa74464fd308818aad4f111e7e96ecda4acc5a8b51c51e16a974489d13b32e6288ad50e27cad3f88cccc668a15a93b1d2233b4584c942cd0cb50a22b50e24e5153aa7692264911165d982690b78ca840bb97acc2d63b338cb2c8a9134b92223d7711369153f425ca7a26bb8c8bb889314462ab53048ab3502ef0c222e2a3255e3f52e15e8722c8aa45e2166913259abd)))
(br 69
(k 7 11 0x5ec8c5293250acc889968319a5a8fe45dfa195de54a4c4f932598c54184e9c4a94984c8bd4e994889ea25d7b331565a8b6b31113d666a1a0c5487d5b89d2a4cd266f138a4c97770344ea9320d6e16ea1c5cd14cabc354b73f61e1fad112eef88849ad49d18464ce4194835bbc62f3b)
(br 65
(k 7 12 0x4f09eb52bc8c9fabb12b5a8f5609133f92e57a7c226a996d1e30d33659497e8711967e984659fb15196f15a88f3f4b766847c4cfd5d840d4d5eb31761e28aa74af252969e22be2b513f87ab044552648abd6e09f579f498ab48aa75fad1)
(br 63
(k 7 11 0x25d1589bbca795e89aa4274569231318da2cb226524af4f88b93eb5335022753925c57c548abc5a24451d0b53552244499c74ea56d3c56c4d52930655253e4084f92256c4493548a925da2c308f5a8a166875548c327c2a542754e8628ea0eb1d30d6aa934522b3)
(k 8 14 0x2cc55986444f55d98c34576619ac5495e2bca15d9f42a4b5619660b52bca189aec7e9225ab0cd6811525e8fd2eda22f47eb4586226cb18c43d3b7e98ac340a5c2ece213ab75989989e2da748a8b62bb1127ad48e932a4aedde1153c4718c88ca2278cbd6e9d12f5babd7a274c12ecf11824e86548c55a24ccb55485dacc3c52266af43056e274af2729722ebb7eb44fa0635ac6444489a9f195abbc32863c78e2fd2665686125c3899e9ea940a4c558a91de54c4d7644c7787d4e8815ab2cc61de7e8e2344b69d102b50e21f47168902bb17640aa5262a449996b5119204715aaec4653a5a96d668f))))))
(br 33
(br 187
(br 84
(k 7 10 0x61a1c8b0d594a0e2ccc325296d563268a4423c68b565a1438b8a18dd3c49c4e52bb04ce233f9289fb0c438e29394ab459899ca456c65272b16646e8221c88ace5a24e5620e889fa939d8284af15a93a8a8288c36671d)
(k 8 15 0xcd3c42d5269293256c64c505da94508b54cd243d652889e26da18f12224c841ad59719106c522248bf52a2d460891988c135525a8a3441b1453e52fd16a7ec65031715e32c65aec87abde220e65a228321cc51e28d5a85d856cc456d451a629334ac50aa3318cad415f0704f98ab52b4698ac14088d16eaf1324c5966aa222ac9738ad432d1a629073896ef145c345d8649ccbb7e91b2bf252bde24648f1e2629318cc1c106613c632cb1e262c4494a6238bf56a28424d118ca3c98bf4b766acc8c96e2b445adc48bf55e11e4cc64fd16645add9abd093608f13051a28699abe3246c498999d49145906af106c15b85dcb424caf5691b5dcc5fad1088c74912ee5a15a913f44788f568ab48b065211b5ac74c912e5f9a2bb16646e3268a466219a5a95a6aa4e56ef))
(br 97
(k 5 8 0x3bc3f43fb2d664c51177ad46887f77b043f86aa850e4fd3b0bf3749aa45e9a297)
(br 106
(k 5 7 0x2a4f522e4a9de15a7120e95a8553291435aa2e2fcad778ad54c44222f524d8222289a4d52d1)
(br 142
(k 7 10 0x16e9332caf0af3a94a26465a0e715ac342dde22d47aa442bd6ef18b90749478a66569516e0e248a4dfa24e2224cb565bbc464af788a10cb38cc4a8c4465bc56a254a16687516e651c4929397a9b45b9969548acc11f2b92838ace0e57895c9495b048cbf49da5707499334ee22a9)
(k 8 12 0x13344d2b26e3362699c4450d0653d435da571713156881182d141cec3f65a2845b9faaf9885dd0d072dcc115e5ebf65222af129e456765792b7ace4779fa41cb7305420eab757cc4838b52a55a2bc54a4d8253d3b2bcbd7eca48b53142284bd24d520a18c9debb1425ea4a88b345ea4a1233b44e22a9478d153c3a8daaf334a95b8af1e44352af12459609395aa4528a549b445089765bbd83411e233542465ea09395c5513465522831928f070fda9c3c6696a549fb131fa65cfc334a9479332b599314ac60a531b253131fa8d99653cfd89c65de29e1534f8c8c13f626933d4a085dd3e3289b2da24942a64a2a56e4a519524d17e982930835b982af057a04d17e9315a8d16094f3d42ce5a9cc64d148b2e2e8d)))))
(br 65
(k 6 11 0x78a2a6d2443453a2671121a4098465a22975a82be0ed14ae2a1a29916668b2de22cd9b192560af78c35162456612d9dc5495b048aa5af168adc32d115a9824ad9a465110c152c35e2c5)
(br 73
(k 8 13 0x22c66ccc68a44788bd3453a668b322a815a88ab452222c951115a9e30d2f4265115aa04aa2744957acd38c64465494084c59a8119b49599115e91b454d568bf43c4cd4a8cd5982aa978899a78cbd7a11564abcc12368a9aa9168adc489fa4442d923318a92f13232cd53f51b8ecc44ee3b115a846cfd8ecc4246364c5fb19668cb1fb2925e96a3b1111d65891102b54c8817ecc576ef056ca5115a8b50ce5d877a7f1156a1cd219c4ccce8f3c9190b314c5f97a5a47667113a8a4c45192332b22a489fb291ab1d0a123b416accce2a9)
(k 8 12 0x5a8f52f4a14ecda8f21ca98a198896a74cd2d5ea1d48ab26768b068ab52e5585b9fa9d1fa314fd4bad49f9a2f123295b341fa88c3e768eaa517330952f448b452e267194c55625aa911eef5dc4c5a9fa2d47eaec2f45b8ca22cd222a9478bb17678ad44a942cd142a94384894319444628cd5bbd47796e7ecc423cb7888cd3c4e23c5327ec7516b31825d85b2f440bd4ce3bc8693177ad429aa4bb4386aaa44b53168bf52ec3))))))))))
(br 104
(br 97
(br 84
(k 8 13 0x1578ab04d52421f8f656c44246521fa63aec9ba465b070f18c8a53562286cbc9caae10abb2465a2b6231b21e23243e6a94a5b07305e244496c1c8892d42c3c214be10b2d4466e38c6ce6435111fa88c3c4b66f0709b428913792d46c6d8e1424de5a25ca197c4488c6dab5904ace62a3542862b0748890c34aa9aa62c442427731e6f15568974fc3d90e4db1e1f3b24260a22252ad2429aa5afd10a52c453a2bf3510f42cb45298b118d9155251115d4689150ca43ca1e254775dcb5ab13)
(br 93
(k 8 13 0x3ca14252651e50a1e5aa951220f2ef4291a2346a9e536c1182af22241c8ab569221a3be2a932bc87a1a1e62a850c74d9497e92f77c44919aa8888d83bd6721069cbd47a892851de4db04889077ab565220c5e926718ca74a48ef26c8d9492929294a6c414428fb1594bbd82a11114d87ec4431d0a4de0a26cf321ac91521a8aa4caf09b3cc4672234713bc31d3628aa177c465245426c938d98efd2261d513256629d17a0ef1b4984092646cdf5357a4632ad)
(br 87
(k 7 12 0x21e8da1448b2c22429686834f8654151548b0490a722451521a8790f4ee2b55414a893b8a996524843b93f153cab420d3a48939272916588991b44e623cc549c887d4e2a9123697a62456269d56c6448848c6c88a930f2233942848ce55ac5126429222744a93aad0918d98f593c91527c97c3e922b49122a9d13d4c55b1b13a4ab1e3215a58d2a8112ac7029a542160e8391a5e87a7672fd)
(br 96
(k 7 10 0x455229b10a46d213c8ef485122448912e32a16529f0778cb2f8891346e6243e4232c4fd0c6390616c7f4fa6c107114fbbe520834d96672a51362268dcc426e85638e721ac88aa4c4d9e67220a329fc9d9968d222ef17a5089d95cc734a6e52ad)
(k 8 14 0x22ad532c8782328748b2c778a4a534538949465fa9f5e849ce52946427d0f9485f20c9b9ca14049a1a0c9b3be5226e72d512e41b2d4a4a53944422a91a0c719a8718cc1c22448ca48dce66a0feaaa442ca63398cb2c12faad2c98c563224c41a14cb9cbf5661fa515de4dc4432d06106fd3bca23bc4da14cb3cce44d9de24c9b3be76454656586f03e8cb13a28cb8abbd43291134c5261df1550894a6a910fd1fceb3165c655a9d2227a89691b394289f20e8da144db554a4e41e5399084ec351541e533b1de4d89f255fa4844d9df294e50a4a5194e89f27250d069b3cc455ac7)))))
(br 122
(br 96
(k 7 12 0x915da7c9084fa0e72a513920d4a24c31e864365e2153e83579fc4367229424739a1a7c909ec40a1a9ccbd5ec512199933958a1c8448d2b8aa1b393890d4449cc5487922505761e53f2113e828998ac8e6e0f29f0d53c932bba48294d2204a54f89cc35ab43117639ec4e9aa86cbd062671109f3993b2189a6c4d89b31a261768f3552613317132133539cc344c52b4db1c9591798b5506b7)
(k 8 13 0x12a852428a9159ca45069b14ab30c58889b13e9cb141965e456a64559262c1d0a4c89165897a2e89a4413941c3d0b0d09522e9141b1d6eaf1322842ba6450a3d3627c15164ca5227112948e7296a360e2359625a7925a9920e89a45aa034ca5424a532284a9a66426d18e4b61e54cd58b8264be4da0c9395894a0c6ac5e26850a9cae2a878d58b841d4cd589a456ebb252908bb196b39c89f22ccb0e6bd08365abc5165227e7228b2948487ce51abba18b311a2ee2e11abb89b2c43d76d5246968bb9488d24d2312339accaf9cc1e6a1e4894bc3c9375da3c5e9667b12345d135db55369d))
(br 137
(br 93
(k 8 13 0x1215944d89089b8ad2686c12864b44292a3e88348d36a64a52186adc9489190843a740e34da9a4632515212456e07748a4d1acb1822165a13e1530da08d2850f234a56422869b13aef2de8b111454849130426c662a49b25a153e129afd14a788d506bf212825164213e46d7e6a9149894d144ca5236c5487cb46090a0db152548594854c3e6aaf0215df4594895516421925b8851dd43298a8931191dcaebd0eecb9a8949528508d59a665a91a9c6c649314c81953e993249a899968af32e635340941234549dc499075327c13e8149aa6530d264b2e6e51c57d4ca497a54cee06f2990753578a49d5274325a67192cb4e84fc442a6ba90d044f927350bd192af9aa5b538dbf424545949452466a4b51a1314b692997e96e1fb491827ec444a9324896f2d4d92d3f496a1c5ba4552d5)
(br 84
(k 6 10 0x4fb04277214549156a4c32642969411f53afd10da09333d87310d90a527b568c54fc444a4879934157859c3e5a2ccad27e231b12d30536d5)
(k 8 14 0x26ccb1113f53665af43f51906a9fe528c9929365ab410a56ca49922b198d8a49f45ea45fa1fa51e3246a4596b313e45535a984da7c2a6b390a530f3250a18a858889d0fe4d83d9e4c962c84464a9ca63715569410c9a6d4c64a2b0d46d6e0f611550ca6a6485295b88ad4e32ad0871ed3a488915bb25962b34113a4d49b4c88342a7c90a6214490a629a995321ec9f2b298d4cf2263538cab49a8b32dc7ba0c3c2829d9a91b13a8dc850a24c991262825541a749da821966a918ab25faaf13e14b2925288942d55b8296865b9a4629ec7e92162a7d5e2bca511aad49891121ac87f23652ad658af2f44fc444349d908a1264878e66994894a44ad252868a188a7e8a8511a5097a13f29a0a948d84fd061a1ce42c50a19485ea7e931516e27729488a14fb5536c1)))
(br 87
(br 152
(k 8 13 0x9d04bd66552f92a990934a9152429d244a1b1d06ad091a189d3d8950ea9d2445692a1ed3a272812742ca6ab348956a6cb13210ac925464ab52627464a1464ab56645511034c56860d31583864a165ead09f83a5e4451548686c1418831434e922c91068b042a84f6b309926a9d868952763215a42b2450d3a750e6998ad4d967f13a1fcc71424ac6d0a4548a9e275142852553207b0d34363a0c63a555a107150a1c5506ad22a1e4a19b8be1a5068560a6c5d95a2ed2a26c8b999490bb329e29549841ea7150a56090b0d2a614b0d4665e0a5a6a735350c4894a4ad8e2ef112a4651545d22c741adc448ad4e4bb17c4ea0c9583834ab4bb246c7909390795692b5d888952a69d246c78c89b92a9f09a4a996ad2320cb3525532bb8d89aa833726b1b0958d8459e4692666f530ad4e6a663cee2afd)
(br 162
(br 101
(k 5 9 0x9d20c22b2950932ad21a50e2ac922a9110d99852a2d1741adc4891546c9cc5d3afd)
(k 8 14 0x48a72fd18a5b982454609fa9f1fa5baec998e63f5670f26d242b526132bb32449a24ad266919ddfa6289f1765693e931825692d3c53227d4227c4f9cc6394cf3434cc2ec50a7d825692f27d33234d8852b4568f14ca6c27cc94295ac51494c91564bf567371663a9222cc996483ca14156da0f64f942858d8f197a6499b053621e9c992853058a25e8d8733ca7c0f679264e659c3c19532bb246314f33922e8d89ca1646c97e864a4d6e5f12f27c696289d22ac97e9533f60e13942b144458a4553afd3d917435150f29c9434bcc564c85290c2214fd3483da6cfd3cc455a41d2f22a27e4343055568639a50a9b2228abf44be221e43cce642c56094325aa4d4c97a2f0d1538790f4365e14a458bbc44495a114308be7b15a6948b1d6e83))
(k 8 11 0x31d154351724448497c4497ca52aad0738b98f0f0f14a9220998684cc85e2531fa73878fd64a2c2f92a4dd225687ec5d0d455929322286911434a62428ab2445d5a4551764bf4e6cb20e295821a486a432f569962b43d840d0e2ac14d84e61ac124296a729792131cf7116290f20ea1c549ca2a0ec8b90c348aa422868b8789ca87214be2ef115a4e490a2a694a917484349931548b1d6e43d151ccc92228ba2a812929c897c5d1564a7418a64a168234a0e2556e2729d3db1dfa83)))
(br 82
(k 7 11 0x106b7075658992149c91acb59a7426d6e15a8d10ab759b1c8a8ef117b1a66b7889110c6918970ae7f16d06a14d88d09f9b9069b4984b9174851541bbd96c121a909de354c1182ad918bd1deb74599608aa2e77b055a9b11a77b2ce62f465abe1533909b2a62b2bb6b0446ab526117b6adc43e424551111595a1f214c878cbc86b544bd3625d8a222d55b9667216e3bdb5430caef94b05073b)
(k 8 12 0x3f4889fa5f59a74122853f51a2544a9e422a9941a1442a456e4453b11a9521a8a9393f51588a0d5ac713e244429e2222856382c96daa835b93b284204f24151534a0d5ac114955d114ac5bc5d1bb184b0a1608a11aa955b895222835250a63a188515a2153337133495984be5612290d7cf11aa998de0c274958d94997dcc2b28d27c789a6424551146d2f7e93748d0d2617c88a84c11113aa644bd06ad0be4191b4c8a298f11a4a1415d5a4ca54274c188b5646bb))))))
(br 100
(br 122
(k 8 12 0x10f166af23ac711744d6e263176582be6ab309583b1e72911425990d4699610a5ea856e13786ab448b2d5e095a629548adc20ea241cb750e62ad63c5445d1511540ab6865b85e8ab2be2ecb07f408e2ada880c2498872be5e81a8ab412240c5ea2166a9d465e17b5199b2e3241c5ba9645d0a544b712a43434b1d07438aab48c9158684993c2550a9108ba1c562ecb98ad42f4c709548a62b38384891943d176388ba269155acd6ecd21a638bd508bb15a734f89f13956c34c73f96ec1)
(br 102
(k 7 11 0x49c6c9c88da4e62b716e5ec6445846478a5526b74e8fd548a920e9555afc1e246cf1498ab41e931d4a86712a852bc4295f0707f4a91248847956639e29542ade622a4899135b838bf51e53c9abbe3693048a3c48d3e36bd2be32b322a1570746c2be371708522a710e33583acc8dbbe62167071052565616671255139a85d9673577c6e32a1)
(br 87
(k 8 13 0x2348ca44a91128507d9888dbc61a5491b26b138ca64899138cbf414d13549130ff315983fa148cc55321671514942aa60e5b88d11b0d156a960a84234fd9085863b21549215e88d4d4a98685b9fabd11a9f1434343ac6e422372135aa6264c48aa42454abc851a549fb37042c851a5489ba7b217ec4d661193f54390931515133f66a9f16a8a92f909fab31fa83931a1890bf53ac716a4a5821454ecc343908c11e67218f3b13e63d0e2b0d41ab42cd1b16689c850a1068b5b93922641c855a1029f1213d92142a45fac51125098a4ec48943530917e89144d8a1cc8346a062e23446a6a62cec4d51a6288d8bd15130fe464b29a87f4c935469dc50a2e1a21b2121af114b4556b192621963246444d03213c58a9108ba164246448cd62a22a853fa8566cb)
(k 8 13 0x1de98a322dd314aacc59b144d4ef5d8c55484292a8caa56e10a4652a62aa60e60a842d455a562e2d4508958caedde2544aad566cb0935b98a12a77886a42953bd6a215512c22561b2154a4d5a264fd2d462aa456941485313c52a256928512a2b447a5552264fd0caad5a8992dde293598b707149966a95083c56e5d8bb3c56b0d1264855a24c855abbc8c95126af1484914a9494d521434f15aacd96870cb3bd6e16f2127c90bbd5a15a931497eacc4c56686856a1642cb5a8fd0b55983ba761a2d446c852acb5d8ad15a5e9351672150c6c277215698afd5485b931779fa9d0bd8d9faa9050af45090aef94850bbe621774586b04fa099bf632b33145d89ea32bd8d982a118a177214a8c50954ec657a3148ac64469fa58447d4e32bb59b2d2313))))
(br 96
(br 119
(br 97
(k 7 10 0x105115177113ecc42a6229187b8991197c945ae6e9d93997c341cd061f6724491548b2c489364192f2c24499d3e4c4a1ca5251298aa1a88cdc8888386cbd76a122a45431e770d14b16e761ed7b1394897d5d3b22acb9089b1fc9f13b52e52285254ee6e27c9b9195c28697a7ca134979484f244a0e22ad)
(k 8 15 0x88c6d3b2765096e8327627cd58891b50c8c4290550ccc3987941929868ad26c4bd5a7306936902484b2838884367688a6c48936435212ba909438a9650621a90a0d76a11225d8bb204591dd06cb98a9427e22225424455a252ad106569f4455429155888ab4244a594a622ae4aa15d86a8dab7244ad16e2153e5dd240b69f245316a89996f474ed311064f97654d045dd252192a844895a1129f2b4ca28a99c9542bd12192891aa850a44ad3d8a52448daee8205b1ccbba2d1d4b4f8b728ea5a7c50a45ab114dc4c10a9b9298a2265250542a6c4890644c635da8662cd))
(br 84
(k 8 14 0x3341c49b8e9118991166c94266852963a4ec4294b1189c3492a2a5d84fc544e8695d93f253549285d18c7b2264cca6484c69f4287f6ac75361258993e22685455258eaac2432589aed5e43d9a20a86a4a6d1153561a4353f92c3cb184dc54acc961e252851a455d65762ae8d89b4ea144ec563b2161a84428275265113aa192894915908c74363b3721a6390d31e3b25578a8a2f2513392c44929254dc86264348698f2524a43e1a4752563ce44967e24b0f869251c58f290c74d93b208c7578a123663c96b207b9ba26854563b2161ab41de761129b88990c755e474af4459a13eaf23a2253f118992514b213341aa3998f25526c652415ea49e58f399b83d8c650cdca4c8c428f27390c7413f335461a2b48dc74a495e46d429f90c4d36c5)
(br 99
(k 8 12 0xa2146828513355a744dd3b61842db66618d5541ce44ce42a4906691869992509fa1c84ca41d431aab741a24242c303d93ec68320e3bccd0a2049f26e99917a19ed5e529e4529ea286f51434f93750dfa4e4a1ca51aaf4188aa22909374f9214349290711a19fc4a5399d841ce441ca55e8d0799088394bf5860fd41c849b886cee62294f51437ad66427915d0d321ac8c34ecf5388829ea794193b3d64b3924a20d8620d5e0f32123a22a7761cdd259d97b294dab42429ca7dea1ed4311748672915789909f20d12af112f55584191b25484a4a4b232224e483928730f33990cec16d3cd7672224ab9e6420f2852bcb748e931d256524998f3398e841a243da867990bd536c5)
(br 94
(k 7 11 0x9491ebb292244bb94a4c24294aee26b709312648b0e522bd13252c37eab47a8ad49849986ad7eb2c92a1a2449f4491578847922a10e69998689ab432942990977aa264208fa8c944b93b151764f89f132bb90bd6921251c4cb3b0cac3069554cb130bb27c91618bb29486a2f250f63e9231589a86529b)
(br 79
(br 77
(k 8 13 0xa3c54508d5a4c748a88f2acd59cbd428711929554f42bec6b9c963a03fd75434398850ca4112652868a496971189844c753123a988d5a1a8489a3ac5a48a1c952f149a2949a8cc5eb17050ca62a08550ca499a88f59c93150c98cdc8e9eb3926e9889bc46271bb49630f71325e95a86f587883a0c5691a508a13c91293112c32229bc4ca49179c8a10c2428e66588d0e8a5252929294932730a3cc6920f71347652850f29895e143afa0cbf286b69aa797ace4f199c345698a284f2284c54c93131525ac850a14a5286296270d15926626c5227258888524a8a93130d0aa12268eb16924dd3326f6b1635ae6e999ec2275924e6e99a3c99cbc408e65f88f508215124cabc732ecca0ca398635d95a52cdca0a5f0d3cd0deb21)
(k 7 10 0x39a4e42f50b69cd13498164e67f7a886a0c8d242fd57894d449ca534310a2349ca87672793f50d378ac8586ad1ea899216184894b1314341abcfe252a51231315641abc90b0d1aa111d4e491a3a486268927244e1a4e489a2642835789ba66894e4909cc4b899c350a22499908909ccaf9ca0deac5))
(k 8 14 0x55b34a51255da6c2251a7eb2c559962429952536f5136234fd13188a767aa6d0613941a34fd12992a269b57ab48885293699908af15e66aac57a6e9220c55b3441abe72c50a1a948314a57aed962725295e619fc4eccb528429972910a65ce586286a8ca53957a355a1771312f4e61e29506f51259c92522b1394ab536065a72834ba942b6265251320cad7aa6c4d95a4bd172868bce506af628c31962ee52a50f555861ad4af65857a0d422ac3d6729330d5a7f0cb948ad57986106af12156b0cde8d1560e6ab20d4a14a8357b1450d0661943898c34cc5464a8a9aa52c4d424c45694b3b15f99a86b6bd43553147543492c841ce450abc4ec87a67299291589ab4d22ec7321e8e95b3324c978811a4d52826aa96868315aa1a366ac4cf227278ccc9323687c4c50d4a834ca6cef0d))))))
(br 120
(br 98
(k 7 11 0x11154b5441adca4a72273173d9234960e22ca1a5e8b844c5d8e835b90d658b71eccb24490a4a24672868a588a0c888835bc3e76af142528d54f8cb5e859a444fa722ce1e85166cb5789721ea1122b308588a7d6a4344bd374f93d1ec3dc85231110f8690f25a919ac1c137489de22d554b0c166b78b85258eb70895bc5d07928598916395eb78c949122c71424889159c5e22cd)
(br 102
(k 7 10 0x41d190816aa3222449a664a18c7323a444ea931321c49b6aaed2b17232bd292494a790e998c8354b2bf21eaf13626d32bb8b84dc44176619c56a41c4da666b195ea842628ece4a4c452a244408d29522e499c43891141d2b4992851d5f92a6b07293115089ac1c28f4987a2eb7448b52549293354d064a899af54917b3538c1c34834cfe225e91d44a3c8e9262f498c5d3548ade32b3)
(k 8 13 0x4ac6d11152888a95ba848ca42cb095548994984de1aa908f99c662246c8cc44b723688aa54226ab30bb4cc359687222989118c8935f8419770d1328ec64b750a944196e4f5374650746d6621a831194891b8eacd96af0a94662246486a628c9c60e13f075f9112222cd0d839c427a91476222460ea95091908ec65430d65b0c578bf232488a924494a3243e6a7183a841431948b2d86bd12a2554a6199614ab509321d6aa91495a888a4a914748ea4b0f54b0d42d5)))
(br 84
(br 136
(br 102
(k 6 9 0x1ecc3474389868ec64b511d21f2538afc6a8b38b98e45e4a31e320c78ead4bfa4a5430d564788a9174fe4a7b87a3a6aa849fa362727b475561ec9b0953daad8ec5)
(br 142
(k 8 13 0x48e7a1233d77a928f1124aaac30d2a10eb32769bb0d5ac709325e9b95d11f5199acd0e2769793c9d9ed870d09b30c61ad40ea935a93621586a1868c716aa116aad2469b10d2c871244594a93718e79126b5569374bd42c377b544dd395591b3548d94a1ed86ab7787b25c619365a8c350c6c398ce25b612bc9b10ac3ab93d27b611329b8d89b2273b3daae4214943acc4ed232363dc85362548952aad8e09b318a189ccc30cb33f98e29667390a22265508da6ca285a084dc4c9da5ec350c845988561ad61ac5)
(k 7 12 0xaac94558f656b142ac55b558aa51762848d9aac54891b0c590cdc909df2f568a1142b50e663ab44e65e5585aa14912b66e4e5218db145095a4dc9cc6c50cbc77cb58ad5ac90f14262a444955e4358aad9db0c4897e245425689f1420f70d569a4a517656b0c8ca7aaaa456a0e67b15a998ad90c3427ea27789f2b6431b0852429b4faad8a122a1136c5133aeab5ab13)))
(br 144
(k 8 11 0x5252a5082cd0f1b86828566435268756c7456895276ad7ea371321a508957e88123a3f676c756b0c27e266182ed1f25136495231b30d421e424a9b5095346e331310d46eb65666e0a19ac6e264dc8da6f354bd3b92b0d5abd14a49440956fd050a6d3e4881429b4f831a6e1e85a0c6e2609986cbc2bd5663bf44c89b13753e5aab429420f250a1450ab55f1b8e8a0aa70f4e45a8f250c7455a36fd0af4ecbd868e640ab586c5)
(k 8 14 0x4e5591425e9c45e95962bf454d0d3be5e1c50d21a24424a866b1b31eb2ad16e6282968dc961e95accc23144965ab348843a3d4230c932f42f4b547a84e24b4bd23624ce3390b35b833a4cbd286372b055a3d422856691a7b3431522314b316630d6a710c723d232d3b81c5563f56ab3122ad49856b155e24cb32b5252464e91e86c1d431d0af2f55a274ab13f4cd7a8f928a0a5b5327e4fe4a15abd9991d96d85fa15b2912299a82ef126578c55e88f122ad50cd63713)))
(br 80
(br 140
(br 102
(k 6 9 0xa4acc87af492852cf71da497b07087a66b388887a3b4983aac5d92a26a7143cbb5ea562eddf1b12a46dde5f826a93a7a269509b49a26ef5d838a4c5926c3bd2544cf54da44a793689aed7a8f)
(k 8 13 0x4da3d2108f46e4246cf246c96a2a8f48c4c48b0c5d90f186bb0a0c962a918991122a24d135daddea9d048ab642c523683840bbcb34368e24c992de5624d53106499674f5d859d2cbb0bb4a9674f1964795d86a9447a522cc95a4c25d273386a1e3a1265b97648a549790d8896e8312b9484fa542b6ba88a868386a1ca590d888832ed6e5f7a841966ad12fa9c3c4ce1a59c755e4a4bd13ead0695d82457a1fc8759d868e8eb2c4c52d1df1d12e5da3ec222e7b2969f94c444f852e6ab387935a3921077a9a45771b89852d672943413ebb38c1c9494b5984397671868accbddead1667788322a4a6968725e8e296b33be3acb0a5a1c9f2ec9738c6d86b5))
(k 8 13 0x28ac30b787bd48a8ef618b77aa442653614a4dc84918989b3bd86bb16e226b72fc56b0dded51228684fa2497044a7e268590b144f5220994faedea106bb528832ec90a7d861ea57c5c5690b0d15e89a7c5693e4363a4891723b494355e1e4244f62153f297ad44fe1172ee52f5244246267aaf56e11321034a0dea579870d628ad10a2c265ae9234de2b1d044c86c28989598a442ed0212e42c74bb86a945689f2ed1d4c4f244b0ddeb503da6e9230c912ec2c8995da6d7a2ec7f1224bd769b3162ecd))
(k 7 11 0xaf44c4893a5dbd4125a2ab55e15b217acbc5985da6e264649b7aa7c2ac96acc59a4459a949ba322ce92fd8eb148c8bb8684a8b365ab55e25462acc2cd227b15a3150a579229f898b3242869666918a52e327b0b38792156cbc5d90a8c88562a7dea3f462b1c569ea1571362c843150a44d2e5dc348684aa151543922ef8ead4978ab10255afc55b162e2d48eaad8ecd))))))))
(br 120
(br 102
(br 89
(br 141
(k 8 14 0x10112b88b141358f9c64a2ec674a89b808670cf4f6284693638c945b937011075b9369528258d4f9685b88b1523390f622c5a99daa5ac9316e8d2b225622a39ec3994733b0c3d8ce53d6f531593891e175395bcd523191761354e52a676284d50a95155329114ac6522f90ee2154e43c968a542a448cc04e622e5ba6c8c96eff458a7adc4ab1498a82fd12aa7c64ce43c853cc485e68ebf55e89088c5d0708d2c89348a9c50a1ce205a98a91889cc20f19315225a9fa8b202799358788d5a93f4d5faaf3d8bd1bc6923e888d25e9cc34926bb479071f23dc644a92249b1441c899abf4ce14f48912671fa1b67224c6944a2d6eb924a224b74a85462f25255014d95721c5da6d2616e7ea2c9a9fa678f842a6c9087198a6a955e88924c53a3441cf642a6d5ec9)
(br 135
(k 8 13 0x7ea4b1f23eb51fa225aa7324a809922951285073a99499294947e72474244e71f1124a919495434b9a855222c39584f5494a9433512a44bf428587199d89111f92a244f52b8888992b1448889494d54a8355126350cd44a93d4d52247d12fdb199c349728c8890c30ee8d39d5c8c9ec47ea6494f66199dfa254a11fa8906750c65aa4849c867448ff4a9432579cfc41e4a2e4f341d254d844972f39a892a248eae56e0d252c1c1ec3499e7650b549c9fe0d26ad5676b78ca742549b629193d89ac949dc660e0892867b211731d26a31535a59353167f257984a892a6a7b46ae48fa4a8111a4948bcd4f657433cd44ee33178ea25faaf)
(br 87
(k 7 10 0x4da32629ec14a679c97664c1c0cf1f0ce3dc5d079c83dc5c8323e1ee2f0126e4d537ab89ca6b578bc751225445d1d4491d469ed7247d071124291b1764bf44455731e463f44458a7ecfc11b013b8cf578f9494449ac960ef3)
(br 99
(k 8 15 0x46452a3a246320e23552b1934cec808206724484a99d932583901098a7234a54a533a028916e910b74ab262e85044b5414a6744922b78b819ec6c50d27ca442558a890d2b983883a548396e255aa8916e918ccb4468b1b249991d236c6890c511934a54a5458b1a54a533ce56e0b741838d4c9cbe5228b18a4e632671f24097226af948cb60e0cf392a70111ac908b14a6744c75fa4044aa024185ba544e5fa8ca94ce896ac7c6286a86933d252a24a25aa53285b9a52b19067348f6c54885b81fa8e513d83db14b734a557311)
(k 8 12 0x96adc7e9aa2756f1908fa3a7e4645bae65a11e3d8b95bd1d3b111064959217250a0c7ca465a2325c9428326a7ca453b071aa7e840cdd478892517311044c95114e68f195b9254443e66a8c9fa5ba0c1ee6a49519a99197ca460e2e4fd1aa1224ee0289325fb1708f7e86924ca16ac642e5fa204690f6b9628d58cc467e8b135234aba6e2e8c8958882a93929f4940935ab9634789533c5dfa26f11799353f52d445aa0d28c8695ccb47ca32bd1368cc449a8d20e25cc951946a860ebb)))))
(br 99
(br 92
(k 7 10 0xf3119244f71107ea2e3e23b198889994c96a3e8897a835ba6411a96ce60e888fd2a69aa5a5ec1cb1c4506a71234691941c8d224f61fa871e643c8ea233741add2a1e648d171fb374fca68b4cabc4c8731ed5e2031f03ca0d5f0f0c7175b8992348ba1e7b1358ba46bd041d4d322663a46c7dfa22c8d3e4bd11a494f6af11a3d9f32d838c50aa9913250d3312e398f3633da56229b)
(k 8 13 0x5e9c4d51fe4dd0c6aa228391141d3623a9532499225fa21e9b09b8fa32d511f98a4a43e3307a98990698b83dabe3afd21ed524a8cc449689143e3307a19cc88889325fa6a846ce60e1c49935438c448555888a148ea64d51aa3893248993074dc8c91848d5efd44857b2499928fd80844ad499356328308ccb48cc452235492a330744b0c558955a94a488214f2a70f61ed5e9b1f23c888ce4f938aae0e09b20d5f392468c9e421e8357a25fa04b6a6914d98c8784665a9b48ccc8c8ff14357c3d1247d1148a0d6e24a91abde6c5))
(br 94
(k 8 10 0x2560f29387992950d225593010c3ab9fa30e1e12f9a9064bca5254e70f4cc648c992809194052e1fa734045292a4cc661ebf061c6c5aa2c90a2241d86bb4d4e2265361764fd1b91a953521e1c5764450745861a3c5d84d4ce8f619c636b58ca848892d0f6a2c453646c12a918dcb4a4a8b115b897a545163e25637317e8993f42663643ca7ccd6e7ed563246c41c1c61f1b3d8912668343e5f1911b45eaa10f2f2367b4abf66ab9)
(br 124
(k 8 13 0x21e5d8b749a642dc4d61ed58ca7425d12b512e111354e6ab24e1e22e87b541c49ba1c457695061a46360c6499871b20e6a96f0f4488b0e21330f4d9cc2d63619caf46e1e934a86196ad507fa4c915a838a45871b1114a9aa4c96e126895a9870f132af8ca9c8783a96a8b15e958c82548b99c65170af4ac3d6e47582464bb26b0f21eaf8385b08b4d8b72ac649229b318ab26ce71f2bc4896a0ce5bcd4b5318994aa4e360cb45132b52660bb3492657a1e324cd0f265362450f4cd6e9588ae4b2a6a43c879cc972bc4a8f6b52e6220719988587aaca72be0e26688a0c468794d8792bd062248c9e5270f5b89326c57883558734e52b43c45a576353a1582c5)
(br 74
(br 139
(k 8 11 0x1118daac5c8bf9fa2c3f63a469213f51626536af22253d422655ebb0778d92e4d842d4c7e923630d242a24446c6b54592d444a15d98c2152e4d8ff18a4457264c6d164055e1320868d47a849b5dc8c3256a2655e1aa751aa88c3cc925a88aed7e23c26e227b192995c9cc314b933a021cc5cc747512b2258a5c99e3616f0116f1d19d5e2322deb32f1ec928b72bc9d8cc742756e3995e7515e5089d5c9193fd8a678790f0e71b6484c8ff47ae44c9fabf26d7693)
(k 8 12 0x11941d1123288831519bbc456a0875c96b112230799a2c356320f6c516a1367b5c98b3388a5c24c9caad8a41c67063479e6975c8ab2ae43a4c889e6971328f91988a2d6b1b08735632928932e4b5316230f22224c1a4e246a8511478932ae2ba0ea125e51d3721c9b8ec45322226324daabb1320fef3578f30d31111a3f8ce8ca657610a889fab5064a4d16b709b4289b4cabd4e0c95b8fd4467e8b075999e69725e88aec24d3218c935b892cd49b2dde70f5f81ecb3110af9c92244bf41270f44add8b21))
(k 8 14 0x4045bc641633dbf55e24d6e8902bcb244bf602c916e1fa8929d6a24a5ac6532bf1e6266362d44ca6e2226632a11113f4b72c912c509b4061e09338c95015d84dc3cb52bc1368fa49254caed422bc12e7b10a57a3672ab08d5596a2255e9362880893449931b182305922c6fd44a333f0225fb01428fd60abc274609faa70a744932b59fafc50c9b8097e18301578a498d195a89a89992974234a52653723132b55da84469425786096e651d5361949196449cd4fe14e6926a48e4aa128b1136892a84934452252458d1aaf12658d4e57914578aaabc939a9544d93f4987b57995fa232994444fe3e888995787b49bf56ab910124523202af9f890d0c95a4e363f4446369f98c8da0f23b1b151717))))))
(br 87
(br 74
(br 104
(k 8 13 0x107070bb90a1e45c8bc8439a4649cde36176a91fe0e9913647490a3b0f4592122e9b93987c75764043cc748e9fc9891b809319c91725e8da73538ec852623b3729690c5c8ca421a4aca325d8ec3c45519a5915b191987c1c8ea424748587cbc8e890bfc918b84848b3b4761f3941adc20d229087326e83a0cfe22a8e9374be42835bb2c4d8e64189f034d66374148c46d772f98839c3c659d49122e8790fa0a5e839d88bd0d2322ebb22e87a0c9317631d1721d372af21399379193745d269921e45ec626f5349adc448d28fb2e3afd)
(br 92
(k 8 12 0x1234bc49a7441a1c2a70741d8c8e89f476b2b327e3f5764fc43b1d0621cc527698a731929efd5984da5c44a9e8c9192374f7ea1c496962ce1f0705541b1cbaf307f929fa18b113f5124444d53efda782ceae4bd234551f9fa1e3221cb316a8d16a48b144f85da349f599fc27e6afd83b2c6395643d160533cc75391fc80a3afd22e45c3d261178798f37088d3d0763d8c444a9ce61e44419c8b39639e443ea654ca9a3aacc5ec6fd4189b24ca5a0c7ea2c41d0f52d06c779adc39a9e3f512838c74d83aa2c3f5164dc8c4d88e639cc4496e2ee0e939b825d0c9fc8cf31e6cb21a9f9f2932ed0e21e87055e96b53990f3795463a6c43cde21ebb39a340499aa2e15ea673acbf56699)
(k 8 13 0x10a930949f25d2223ce96b19a56ea1043c6532888f92344fc660e2348e8991a48d09c91cd246a0677197989f27a2363298a04474ce890e627e621ce3a997eacca1a46a99662435348c3e662b34087ea04690a1cc50234ce5060d2b3232f94890720f0d46448632ff7993d435193f63acb0838f321f072aacd3221e79922851e64f9761e6ff8798e994d8911661764fa66423ce5f317e96ebd07324cb333873242932ce1e2de024652f79831de70d27e226724fde71121a5998e31de70709eca5fa4e486a42895b921224692050b0fa0834bf4f316e79949465fa795e8b3166850f24d88ba252f1a506b72321a566cb4890f2430141c21e7949919063a26c72541adc48b2c524859688d17459a16528c81de1f3f92bcdfec5)))
(br 144
(br 98
(k 8 13 0x22427c831d45544ce420ec691166419860c73da0cb326ec34885993e94a249ea4672306b32524f5f254d8d430be2849141cec44b0e1e4e50f0a9244c99290f53a02ff8da1453e5e1123ca94408f30122ec90c3b188330cb33395722f633da4676fd13614a3cc3d162f444922d14984888b956734b07952879489fe25f431123c9a353a2c3c24448915a22458e122529e5176341adc5150244877204a1809922855923e9bd153e4ec1ad869f0611946743acd22cb)
(k 8 13 0x40bf5191e6475fa891013cd1a1394f5fe21e76f38c81ecb2409330107b8090198a3a897eacc2661a464b31fa8124659a66021e68ecf479c64539323d96e21ca759c0512cb132889967996ea103c9331979a020f34cc647ec0566bd08d2249311f4be02449ede624c468ea1e4ca9b4c89b0aa98a344696a11d54c050b1b11a214214ee8d8082aa3512f311d80bf56616e9d0772ca342656a29c3ce5e919dd1b011669296e7e84fa343f566b580a2596c913626ec35484dc044dc8c9313717e6a52c6d3215465041d8e2a9109b1dcb197c838a93b1062fc74ca9d0c348a3a2f9062660223a7720e2a750b330c83b1915648b1d9602857e84cc04bd116a510a2028544a4c4282ea457a4e4a1c3ca6a736352a0d6e284fd2dc9aa324753b7ea7596d1))
(br 151
(br 104
(k 8 12 0x4caec1ee3b0f09b3f6621930da28bb26c4db04cb136fd8ec8c464fd246724359222e853f60210a5c9fc9b10ab709b85b995731baabf6620d63f4c59cc5c5cc348f86b8bc068a09d7e994153abae56e60845e029bd5dfa752963a9305d405398c832c5d1916f1d3f85bc5c5b99719475221822146b5bc5c91c345b9831da29170ea62c651d7e87e9e487048b14a52156e6089d215fb3b16e60c761e8310a0a52d8779baa5820914ec659625c628faa907780906911069d215fac3)
(br 98
(k 7 11 0x1e6a9122bd4343cd4b4f848af50d61d3c1ac7ea0d0212679d5c404833b9170f8693932449c3df21fb0126e43c3c43bcc7e9e6c9548f327efd29e911fa5b90a2150e106970fa5ca4c409729b2ec3d7b3b09f24a812f4f9878a10837ca04b9224879e61a45c86ce5010ba3590d2a488af68661c3e6e1e6a92222931187af420e1ef91e687c350e16e79c3c19d2624d6f170f27989f65c359345)
(k 8 12 0x28af3081a2a661a7cb2410f3cd161a7c9fac1101a287d2263a0e679d1592a90755490a202fd988649370da2af428b0d468f90fa23a7f4e9571233ccee174cb4546c3592080a64ee4fd030d5ab2c4f827c9942a6c8d2de1a7c91d3cc42b0d5232c833cc87add6aa111a14c5b9acea5a84d945bd9d4a2a348c91ab5868752d5f20653e6a28d1173aa6c3e53a7987b3cd6b1923292a1e48d3248d9641c5154f46a1de73524a5aa8a1e48daf6489e66521e46de65d9abf53e0a6870fd9a8bb92a348ea7449835912935b9827524a435253a85d4e8299d49fc950ef354843d320b71979887a4c835b84190e9d1e6797ed545b93241c9b48879c6dfa52e9f351438891f7e99226e1e79d157ab9)))
(br 67
(br 165
(k 7 12 0x132b3197011350ce8093b3e5971959a2432d015996ea11961253e8f346e028d0faa959b248c89959af4659061f2b74981666a8d2a446d1a9923241d1b46b2d6641c46accc72a5e6b902457a54cfcf9888a923e94d2492be4495f31b1f30742863a0d6e13b2373548acc30d3ef96589286729285176530f46de6c50d64dd0f4191f16e9ac5459907198386196f150c34ec6596d1)
(k 8 13 0x324a9132bd1fa1956a2370d1fa8dc0592b321a40446d1b0d64b2c46d665ba8448886a641366a9dbf51a3cc87a365321a4fc1cfa116b732c63952f33a84694ca1a7650e7f195a8f311a4c5fa8ca9246e6ab30997e9e6c716e7eaf4cab90a94a6228c8b35cc88a0f63152f38f8a92f49cbe50d1074dd87358db148f8838791947d9604ccee3294c3e0e4744991d4ed671f7eb444695219446e0285598469fab33e50d65840b2c13f4cc64ca27e53e37193f512b30f34f8651a5665ba856a2644cacd7a20c42b2c4ee1efd689370b71f2cb8890d8387cc463f632324e64a3ce3f5721a1ed233cc32e46c388cfc3ce527f8f34dc839dc3c4366ea793f7fc6d8b3d))
(br 158
(k 8 12 0x514f910a3ab1ca28893abf44050f428893aaa42361acb1f21d552a10ca4050d3a90d65b2443cf38caf426e992a97a17cb7236fd0b729a845ba6c50b2c609fa833a91b43d0ad113963853b1cf98fa1a18ef38c8f33fe361fa7fc6431dfa29d264198679ca61ec51fa4c8853f430cfaa96090d5a886b25015e886b244c902b5658549f2851527511d2de1ab55084c9548d96ebd0405fe8ed5e3646d1d878cb8f9d48d91b87a15a24640f941d8c65c8c4fb0e6f112323e64a91c1d1b0b754e5218eb77f854e0f299dc3d8a6b)
(k 7 13 0xf318e47552c104cc3cf38caf4cb1f254a8420d6e22a8ca1e79c1d174f82762260a4c9abcd5241c4d632f3106b75e84d9825ba0c8781ecab358cbcd8eb91523053645ccb41c455222628e9d542b74188509b8bb0454c1c4d88e9d57223b1741add2608ecdd52c1232cb61b445ba0e31de61a27cce63e43c933cc3bb0e364a5011a23468b392724a53960a0e2e17241adccb09dd357a1073b63bce32c5))))))
(br 97
(br 99
(k 7 11 0x222bd087a6d0a54b0421ed554b4444512809195e879a0e7e89dc652d6a90aa96882f5e71914b115c9e43ccd55490f214fd21ed5688fd152256a95ac4572871527ea220f2715e8b31dc75214fd295a321)
(br 93
(k 7 11 0x4789fa37194f9c440926a907987a3646d072429b4789b23c54974389e5e6bd1368689b5e9f20ee8d24d52c110e41c33a0ea14b511979f209333cbc3385ac44e28754ae455cf29092f8392d136bd0791525d9aa85e60932353f2f12696aa449a744653abd7e88ea1e1dc54cde2a790ea2a4a121e79a2cbd8243c9b90623b2f49a744392f21d373baa5aad1)
(br 135
(br 96
(k 6 9 0xbd2a454ae4d10f90cea9508850a14350aa953833a85a26b202115a4853a14d59eaa542256a95c915475a279)
(br 84
(k 8 14 0x4ad3f2748aaf4508872fd72b525e4f495afd2fb08b588a4a127512747946c2ca6a730f22257e58d1b4399ce307129484e218a92a1c1766a8a8bf5a93f92a5c3892114f35b08c512e43ad6929299d421c57a1e44957f3f48622f317e23292cfc38cd5720a79e97e9dcfd8a688b931443afd7afd06b17cb3629a21c4889fb494957e1372f0e213e67a4a4abf838a125612b496c66713f9296c2fce273a2b148aa524dd29799fad1438bf0bf1fa8396c5f9ce8ac553a145381e5fe934443c92e59a7e95ced8a05b4392f3b6883c91b7c9a229e7e8710e3ca5c4bd4b8c92f92871494a79e99d42d5)
(k 7 11 0x17e7ca842fd3e7cb144fae4428f335542d1119316221729b26a97a7719798689732f2fdfabd1255994217e7143438a857a27cb32568c97e4650d97af5720baf335441ce27eaf41e6da52a15a29d07143883a229f6285993e875c89f2522f4b38c8f33189f62a1c4f87cb54c63cc7cb563262a5d420b3314a5ac68e98d0ea110e3fa742850e4087e98b4942a7c3cd3531542448e25ca5d7eb5)))
(br 141
(k 8 12 0x4d4670a19aa5cd12d45a8404cb50a5e321423ea5d72bd0b9338d1284ee4d41c6b2c52568689bcacf3ac8b58ea852ea91a218a7718b37548cb1264fb1447a856a0a95aa842a4892ab152e2841dd524bb44244a13fd2ec527c8429ca15e829c33cbe327eaf5722f497ae5a23f4689fd82344bd032d2319172fd5e8b968cbc688a562c852e29c6a8d54b9b44b5a2629fc3abf4215a262c85527911132cf9029ab335658c57ca5d7229ca12e418acb3f572975e8a105b24542d51fa978f33f475acae49e9019082d93f7ea7c50a444b8ff2b142f3acb15521c5012f480aa45649188b142a519389478089f4ba841664feca675092f166319224ad535988ae42857a7c93559b2d6a87)
(k 7 11 0x5caf45caa432d7b1918a4ad730d0b98885eb2cd517a68bf632790d5548508f95a953116286aaa5a2564fd1428aa22f35c8c54644665eb917ab565a1c65879aa5193f57a3cda24ad39244489ecfd13ecb62c841fa6a8b565a73193a8a2c45194f9e62a4c50a979c341ed5262c446ac6656bf)))))
(br 127
(br 95
(k 8 11 0x929aa4b63b47172344b98eadc5c9aa5a8a93385255315494eb07092aa5e648479a4aa90935b893285e6d18ea5c16649a7449a5c6896a5c9435ea2d6e2428cb445e966b509ac657a68a744a521a493b4d63292aa5e629445a848088b8cad41673568a4a4ec8b1f2938ca75aa2ac2064a999e63cd334ba6c9982169325a1a2c5b902315f29360c3c4652a2a5824cd723050709b99bcd422569726a95c1c839831749996bb)
(br 144
(br 98
(k 6 9 0x166871264d90e53aa42aa5c548a94d94e21d669109b106a51334d93341a452e0f30f266419669163adc64922cb)
(br 104
(k 7 12 0x45d0ab30994aaec9a936bd04da5d7a09d3b90f0f1531b14ac75989d2544aa8425536bd5dbcc3263621c4ecdd76cb12e0838ba3f631073333879a5c99a2ebb266419e6c73c81068524d2b3905494b652f66e2ca6911ab2c66768fbcccb4582f997352945d88fa2cbb99847d574ba6c8b798bb49a5636b7)
(k 8 12 0x43e3210a912ed2a4f603570459a52a2368731e028cbcc449e60ce42a56361534ac6e3ea717624449967192a41749ea5526b78d834adca912e2a6911233d8dc65e6a123212a8746450cdd762848090eb31195da549ea028ca9c4f5222452a4044ad4d26b78db2c202f346d661e68dacc8d87779a555246c5dbcd361171f11b2250a0d2c74aacd6e2ccbb09d27a952ce36b765b242ce020838ba66bb508912ec87a9c548b559c04499764d93224cb35ba84176998c94f1673d5b936958d897106b70a939a9c2463225cbb4d95c1433d5b901255360959ead498a77658c9a5e6464648b748c6c21e321271b5baed96bd)))
(br 74
(br 99
(k 7 12 0xb911d033b463b394966622a8caf52d08568ce52541864ce566b705c9a25ba2c83b18c5156d12f4bb3893326299c55256487322c459ec2a8b5458bb3165a6912d629928559c1c22cb98a88b167758ca5a344c53b8c9344c5429154657af3099a6c835b8bb26d52538a927e4583ce928caa65a691164c51d96a1566d5)
(br 93
(k 7 12 0x2a41b532b91e64c8abc1daa26443bcc468f29996a3e4ff075c84fde68d9fc8da0f331378ea2a91a2e41c4e99cb78dd5da29307f23e3623cd15b89922a9ab4498a7ab58389aae48ca3ad179a845b933232692664da32f983915465e6bd1f255da253cd18a81fe9ef93449e9a3352de3613559c6c9ac8e0e10eb348c4d56691c1e32cb)
(k 8 14 0x1aab31727c96668adc5bc541e69317264a6d525a967071e6354cb488f35a8f311f68a2ab70b95493d5ac1e668b232649a23e44dc657a1967f5c8c918a64864aac4058a5ca4ccf5711d11d42b267b33085558c93989ec7d16910b94992b1ab191933d599fd520f931b2c65aac2e53a43a4c285663e49c932b9498f9659fc549721f2871a5421a57a32431a459652d3d119959f29a99e3e8b14e244ee0eeab2ce9e06965a44f38c86597aa7a58a72cc9aa32bd9e9cd6b1b1e62f4b95b9aa0c53250b1b1264d53d8da4ab71a210b29a4a3292bcc8c96e4948dc6566d55491d26b194e4498b34c88ecf50b1b11d9e8932f632f35ac3c2f45e98a858d91b1163453733266835b899906b76a845c3c45c6cb509b284959a50eb90d15b8692e5368caf5e697)))
(br 67
(br 158
(k 7 11 0x8563942b308b1948559b2432c8508563942d559899c7450c3d6ed118ec510a508cb41df2bd21e8d91b4667e232d513250c6e6a5e8d5404c563ad413f43d0ab33164a2ee0e10159823e6b1d50ad4428f6c58d8314b32ee4b1b46424e3292c3c598b52cd4268c75aaa9)
(k 8 13 0x21ed11a2b90f95baf4808cb8c9921324993565acd7232da25eaec464da10f8ebcc8fa1e4fe3250b5450c6e6a2857a196b927e458988659766a638da85f2b50c52e4d54d88ca02d52e48e91f6ab4532c70f33561e9f966236b521e4fd6a22d1b59b55422dc8ac1c13f999a43e9ee2a2d63af35c84fdab191e62664d6ac75a2079cd4f64d5f2465ab1b62aa42dc49996d15c92d4645bbe57a1720993f98a5ba4d42f95a8d52dc6aa6c284b9316368388796aa1344c56aa4c5051d5c8693558a2328eb456e22d4ef354832df2b916e4c519475aa2dd7a2329d65b45761729b0d14ca0c26d5262b545498a5cbcd8f4b))
(k 8 12 0x314285a2bb14e122a72ad8ac71195d8a763a36bd050c6d7a68824ca742c6d8a21ec531cbb6aaa42dccb5c85ca4d7a0fe62a845089368adc5ea9c879f211d87adda29b6085c94e8b20e6a883ccd0f60a6c5091d2dda222ac15c8799ab0f62a4d521263e5362dc41cb741c657aa10f326b0754ae48b87f8388309d5ca4cce20c4547541a84355269b5bb457620ca931452ae4315073555218a835b8b7305729b0c5107198386297b1979a9d8e065a85761431d47c32e6a429ab1b5bb445b8ab29d8ec50b7232f326a5baed4211979b1d4ebd087a14c58d863b160e344c56aaa67a79)))))
(br 92
(br 95
(br 93
(k 7 13 0xf343c55194445099610e4fb2e323cc3fb2e1a436234718253e232b26a4b4cb4ac4792e4d92624cf343d5e32264f30aba650e93232cb8684dc34a1be52b88cbc3e6224463b0f09f22eee4d68e97a5a4bcf9928632869a93693958a0a5e4593f0d0659d4958cb44a1be4435272b98c1cb188b23c4c9827f09b0ff436098d4222d4f888389cc5293a4aa6d2717)
(k 8 14 0xb50c697bf48fd4c6092f7ea9ca1a1c479322a5827ec5c32e6a17afd32ea61fb0126a7ea7d26435151258693b8aa22a93f5e69709323acb4e88eb2c8eb05a2475520d33b13a44552731fa13f54c445ea22fd32e8e8725e344bd2770da3adc16b39338554c44e953473a83aaa49b3f5314fc1d16444446563f5a24452f86c74319475b8bd2dd966711d979260e33524d969f10e2d8874984fa7e873d85497a6323e97a7ce612a6897b1f4dbcd2f330a14d9112f45aa6b3b458992849726aa92dd1d10d5bcecab0b74e9824ba6e6622c455254d5531f099aa4f71126a8897afd3989f3044fa5c4ed2e4fd0ea917a4fa6de625c5baf45ba2c25d3e3f4b745c744e87325d7a25c3fc1c5e8952761ab745ced270f))
(br 151
(br 93
(k 8 11 0x933cc98c1c55cce8b89f2a531839cc4792e23e863988d4190d345e627cd12348b9a2fd0ce1e60ea949ddc549fa4ad4588831a54f9344a94989ac1c7c8f34fc648e89d8cb45968713e8b90e4a91b5085492a8712e8ba844c9a27c9538bcb455e1b118e888a2c83a227922e3e4d14ccb47c9a250c938ba1a2a4bdc354ac1a2a6c18da2133197c88c96d3e8b8630a6304c679a7c3ccc13aaa423de64ca554227d2b107178884b6671909f8cbe48d89a9e69f8cb45974f)
(br 75
(k 8 11 0x88a1d351358b8cb8ccc4a89fa12280a4c838ccec9abcc2453632d4f0d14363a9b918791f2731f28716a1cc879ac7526123191429b08b5ebf450c75e71b0bd2333b418474f37723a8711607921d16c52cced2647486a333b79c3c5099644519549114657a43d1968888c753b53c88a6e1a18c3989ab2e9e9f126a9276a793b8caf420c915ea6cba3f48790679c64464d13d9964dc749c9fa88d3d2a3f43cd1620cf3b3c6417a7cd849b8889b86d148c9364f9f226caac661a4655547c419362952665d9da31d1113187ec44cb4fd3d0f33)
(k 8 14 0x2dc8ca0e43443b463a931194350e1974f83a7c27e0e9b035a4c8f8b94e3cd194450e10d9d936b710d3ce770724a86854d86222851132e3a8799a2c3f516688b712679a1caa8933ce6a9108726d26659fc2f5e6fd4e83e4ba232734a89522d0e935a8438b629c8750a228b0ce2d4a922c7f2f8f915554a24e6434f91532b43a4c4d50e5bb2c7c92d444a93a917434d12a54a4aa6e3a32c8b895a1d173fa6e9f1b1112f5062f443c451605f54ddc3f5528749888d442d916c14d8a9043a4ee629536a104da4eab118e89591707256544c53f5198ba0e6713a5e91654a1c5490610668a2462c3516b7117294954e98221cb745a6e770f)))
(br 74
(br 172
(br 89
(k 7 11 0x2227ea2c799197ec3c1fe2e196348fe3dd3cce0ce79d3c628ff2b07f95a6aa3c650f1b0ce4896e8391b22de60b78eccc79922087a7caccf1b23b0f8888d475faa911926d3226a998391d465e641d177e8fd4649b8888dd3d192370765aec195fa2627b8392d05dc5e5a43cc94e6770722a8cbccd20bb13b8c99d0e2dd06459a42de661fe571d09b3f85b99c8b269ee22c7)
(k 8 14 0x15262c444b98ef31e645d0f46d395b99645c8f92665c75fad11175d92d4458f0712e3ccbd062ccd071163879a8479c44cb5dd3c175e623f39272c75b8c74c81747b4b98f1f45c31e3f1d7e87b2ecc710f3da6679a5e229b19688867126fd126b58785bc444dbf42331199b2c9fbcd2e20c4ecbd41bf42dc9b41c442573f88bcd8e20e7ea4c4ce3283a571132d764dd0f23f3932c959334fd0f47e324dc4487a3e4ce32286c70938f996d18ebf50723295a3e43e3af34581fa594ba6c88aec31b2c5491d3e56a9314f8688b25e56f38da1c799963cc9921a41e2a4de3acb5d93922b073cd8ec9))
(br 165
(k 8 14 0x9316e8c8b7a794f475fa25aa0d3d522627b21d6ab31664652613a9320e55632b39dc3c465664d893798bd1a5fa658839fa4648cc5e22b332c8ba4d6a41c9b8678bc749b07b88acd527304ed1d5a9ecb759853d6eb35082666e25aa9274998b89d5bc7445dfa5b90f83ced260f98dacc1756668a369d659fc2327b889fa799196594913a59c65258390f5b9371fa65a1c9ba3eb724a7e8993f56b0798822efd599ec9932c9d92688a3e65ade3a8b22224c5741c871318399de61b4fd28445e3a932568ec453222a4de3ad110f1911d4466f4f26a50479cd6630765aec8884d9edfa22c64a6d3241ca9a76fd27696a22b720e2de2254dfabd4190723afd25a25b3b839a44c83f91641ced6e49519504aed3c95c74f71159822d6719232bd2324ae9e8ec45e6c7)
(k 7 11 0x1967ed8c32c8ca65115a865a35fa8b1475b8a9272a4bf60e32d1112564c1cfe232fd1f3114bccc2dc79906994584e52d34a0c994d82de2a41cf38c9a496a831159b1c2ce22658fd13388b2d2e2dcbd12d5ba6c41cd220c911fc6788acd8e31cfd284264fd8ab2d774f1762ecc70bb34a22677e8972ec43850cd52e689370f222c7798a3a2c3495288a5c1163ccce220ceb320e3ec75b8fd34468aed971d)))
(br 67
(br 172
(k 8 14 0x115839fa51e22a920e3f43a98a52c44b5a39192863dc448cb2c888a98abce7e8b11583899a5715296221f48d295fa22c3391675295e63e4a9152fd13e54a32f35ac3c418d13159616e938785a92b4fd8a7b09b5488326d7a68bf47c9a24453945adc474b7b09fa16e62be6222229f8c9a2cb9988ea324fe56a92328792b9fa7c52b45e6970994660e23af30d27cc1d264fc8ec34f90995296b2b889154653713f0765aec9b8bd87a3e1a24d93159c7dfa465e61d4435324641a5672b54ad479922c50ae4f92b4349ba56f38ea9622c70633cccb4f865a3465995661270d528f3197350a579c34bd11a1cc6324cca62be52e222bb11a5298ab3282f312b434ea4ad4b1d5486d2a4222b336911475532b1662853f350a7bcd421ec8cbce2265c34284934788b0c6a165be56b1b)
(k 8 12 0x8b43d1b11b65cd4878cb26c938daf418d6ef91267e9e665b447984ed1d8799c79a2265a628b11d95a6b1b5991116649a648d916cb7cad47ea2251e0e2dcf341d16033ace770726a9d8d18ebf459adc9d8d18ebce1e256b35044d8b324c637c8f395c7636a91a220ea924ce23e4599f3111a27ca4d321a31d445e620ef327e46c8da4b074666ab314f8da3283be48c8991fa9d8ab4596bb04d9527b8884f93683262b37e8832224465a34acd6e14a54c45e6c7))
(k 7 11 0x9332e6b1b43c6592641af44d92665b445393620e9b45d3e26da2c10fd3044fc1d3643c8da1f1d08c99cb741e1f3b4990726aa28bd315faa7112b745aa427d314989f13633a0ea911a49b4582345e665aec294a196383a9d1622283a7ca73989dc651d0a545c45e627d0622e83cb43d9825b92d4c60f1f01fb04b752c4536c7)))))
(br 142
(br 104
(br 82
(k 6 9 0xee71878f3548f34bafc5986aa551622c9b1164dccc8d916f327696a0d2eb721e0e33307f4dc3d7ec1059b544d9377987759add0e1173925ad53cd2ac7)
(k 8 12 0x4b46598eab0aa3f4cab30f3508255fa8f041cbcaa3f427e9f2f32a649b9064ab565a13a7725d96bb2c6968b322e76658a12a46594275354ba284f222cab0baa11768db2d2ab70c74c863a658216ec72ecc1468bf4e8c12fc7e9829d8a8a9142bb12ebf18e50adcea22e4b96e5d8b747d37639e45b89bcb5772f12ebf6a8bf1526ab1c4dd3225a8dcdd1749aec3f4d53493711513d573ca4d760d2834b464c7d8eb74aa6c658cb4b895266fd09587bcd5221ed55983892a8b0799d4d523e95459670f1377989326ccb12a630cb4aa2e66975b87e9aa991320c94dccc833cd2ab7137255e616737255aaa96382766f5726e0b732a66022dcfd354919e649a652b2d055468f34a8b311959cb497a6e8b4c9191fac9232994eb2d7687))
(br 96
(k 6 11 0x31d0d21aa1101548b7176a986afc8085518e4e56943e1a43df28518ed59e88daa4284da14b01495531724af92368794a2950f53c365e050c94a787c34f9049a872587c5d7e9b)
(br 100
(k 7 11 0x21c2d5270f31c7e843e4a31eaeb746d2a43c2769563adc47e02fd13d405524dc5dd5d271b43acc2561e43c86a4d3a5dafc1170d2556e08ba149592c3c2ae8742c6d522557621495202fd12ab763a6c1661a4356a43421a8b21ab343ad6360cf3524459a421166586a644d61a9d2ae17f3586a5576cb)
(k 8 13 0x4044451b5498f3d2228dacc599f2cb0f932865908a92228b242175529ac6e7aa110a18e892a4f94662213d8da141a633115983dc648cbcc3dc6c5dadd425553d46596951422ccbb5fa942a516499194361e1c4458935da545da022ed2aa92257e13b8693b8cc3c8fbf40e2a98686722e331113d4aa0209eaa52a44d5d261530d88c6d661768da648912a80c8426425517338cbe48d91e195770d65816e8332d2e444f332d17332223e50d5b88c98d212b2a8c35e70f07ccd4c627c9b93da3accfe21a7c98d6e11f0d25247cf5531b50a1c878a15a821d32cb5d82326d658a10ce8da256a87598b511b4951943acc13d8dacd0e4da855223654a842552ebf0b5438a98dacc4a89292aa959aee562949b2d4bb176b321e25576bf8b854a5426c4d8ab354c9521fa4da642228733a5aa94aacd8ed5))))
(br 82
(br 157
(k 8 12 0x14979afd830d0f362aa486a2a354b73ce32d110648acc628c53450e3cd2a182d112ab31e61e5aa60b167e8b09f916b58c822d6f196885499cc112ad521a0f2b7356333362862a4c8cbcd7e9717a2dc9322d6a6081aa8725516b7305a211741916b73544bdfa799aaa910d97b058a1528d152d52227e9aa95598ab1aa730995ea4c4fc6299d523441c4d21a2409c5ab194eacd7f0f0b7438b7122d54a8b7465e6242ab26c1074aaacce6090f6a9cc4abcd8a16f411e68d1e687b545b869338f30ca676aa5566c7)
(k 7 11 0x4342b9073f53ebd11963b4431d321e5fa6888fb1daa951826391b17647d8ed518e955984ac543cc6c389534c96e31de7195e88cb1da34b08ca84c1232bd9f8869a2c1142b51fa404fd4daf6361325baf48b97a1169986b05772f04cc6cb75087e96e6916e509e42ed6e798bb26e5e995e8f3264b331c63adda3210b3a38ea7991926d2e166992328bb548b89b86b0576bf))
(k 8 14 0x2fc8b9224caec405664ab1c59846c6ad8d2246de6955b8d51aab30ea45d2ab7638979428f1173aadc8b8759ba640ef2f4eb545b9328ca2a2dcd58ba5576d1007f2660e5ba56a2256364ea4d7610b2108f954854a8f3071223c91541d1742add8ec90bf838909c4a7192958d88fa32f3101509231b4b88da0e8713246e2f211193f6a2484fd4e9018dcbc488e24853246d074bdfa955d8fd63af4638638855ec1c53c367a22e86aec09980c350a6ac6e5e12599c3450c5d7ec1))))))))
(br 126
(br 104
(br 87
(br 137
(br 139
(k 6 8 0x2a6cb10b2f0972a53e254850f665a5c55aa60216641996850d6a964cfca2a3a4de421571d0ce9f10a2b505549ee6a0c5549ec5dade5b63)
(br 155
(k 8 15 0x419a449906651968d9bca09534b8792b9ccb2aa626c4ad64a9a0953505220feab32c83115418854559687196132735595d3f631496295a315225052a2b4658f2951492792a1dcf36f398a7c6d2e4c4b95262a4b48dd05531d246a08f612a4d887418f64f2cec62ac934855d8dc04194799a95d2a5152a64b515b5a5e922541ec531ccf2970833ca15150b755aa6830f03e907350fb05254a49d45c9354c9943790e41d9c9e2acee0cb2f32d662ac5c8b4cd532654f839b2cb725b0fa9aec9089789b4fcd426c919ad056f4284c8cb4e9233541482a42855d94120a40d262a0e6ad46d52c9)
(k 7 11 0x4bc3d93a65a033f13232cc32ed3a1928ea33152a4bb5c88ab250f048b265ebb1528e8a964899c54a9879769d054b26665daacee25f330b932d5a0f6b92ae033f2a607b9aae426e929d97c3d2f670ee46ea61931b978559de1eb7)))
(br 130
(k 7 11 0x20f1b15a48c7c2b52a2a42a55a956383e97a9f2b49785f2de67190a9b1993495cd3c32d378d820ccb569e44fa242b66ea901ee3e9f2ecfa1367956ae6221cc8117664a1427cf2324bb3eae434976648c94285597ceaa9a4d144b85ccdd338a8ab4dcc710a449373caf4c112e8aae53e47d192e52226e639a41cea61ce6e639e49f96eb956810b499b9a434a6e97ae57731)
(br 144
(k 8 11 0x1cd010ad39b24122b312a7356d8c48992196455936d2455a9d0ea808c5132556485ba5522ab09d6483dacc3c8d28356b1c4beda48956254978d89d0f234a558ec3019576990cb30d5a799a91f1e44655a9ccee2b3114f8d863a5b4f2c7491921124c9526b5588363a37438b9150998a994324d23288aa0cf2ad152144651e62a750f213c7325d12195221e47517552c51523c8732ed3254c32ccd6e2246965a566f1d)
(br 151
(k 7 11 0x404932cc28a85419670f0998eaec22f399da624c66e2642150f494e4618974e506791398bb268a810bb328bb2ce6e1e4be0f287a5cbb2225161e85418c3152bb4aa7422c9b1314751145cde4640425eaa5dcc43c899564ca64c7526325661e44a9dc4aa5d871b2228b8b38f85132420d2e549e66a24c9a83c91d2621f3541a5c2445d9aaecca2ec9b0f29310f9aa0d2ab9)
(br 158
(k 7 12 0x192ad0598f64f9175dd153221c2468bd14e6795695425c5598ea99d88fb2e6245c98c6e6a15226c7b23e31e469f3cc4448cb66485324c1ed124d9cc833cc5e8a751371013c906c78887b2773728a9dcb61e0809ce8a793262e25c9ba1e5660279326368521e8b89f3263e45cbe18f17419174451b9bb148da3e45c39c3e7643cab21ec70854b8a963c6d8695)
(k 8 12 0x5493242a5b0f292809971f23e214c52b44b996221d4c50973c8cb174b324d22658ecdc266973c922b911f5690a10ab34c952c70bb919064cc9cd4c998ab31e4741034c5519a0a0e761194e60f2318e9d8a94e6c71f618bb26c8b20c91a6641a1c87a3e47c41c5ec6ab0675d953659869d1568390f41939618a94e646c72222a68220e920a6419e4c59ccde3a20e8b9cc5ba2eab11d39986c70c70753c8d31b61d3443d1f23f338e8c363a1c8f89cd4c9f8b81e53e1a6827324e36266a99cd39244558b741926399e4498e6a98ecdeb295))))))
(br 99
(br 97
(k 8 12 0x47d4925a27e8d9841dd2e9c92435471888833b9e556952725d84aa42bb42a742163e9089092a499c89d4550501a4e73b2a89fcecc24ea563246c8ea1f112728ea428cceca2a629c8fa13e713bc9ca56b280c7cf2ad09f25e3e13a6513b154388fa7c8fa348fab60a0e6ad0924e8f3112761847998a5a694aae40ad829aa3a9e53620a4b61e1d47b8f9e50e0ee7510e829f52e08e9ee3e753548da468fc151a2468fa428da344f9494d9e50a25b2325b1b47c43e5a4b6362b4758fd648f86f21c5d1ee5b1d0693a89b56ced2aa9)
(k 8 12 0x21ef313a4ecf2274a59e42a8c94e8f33b41ab488a1ea911ea1911798a1a96f38792191aec4c952b30e6418833d88fc0483568a4cdc835b8b743d3b15256d0cb348d0e1dd151d44b5121dcf2c5908558f24dd21a9869b19cc448f2133433b89dadcd283243234a891bbc1e622446b29094982cdc6a9824c96e59882d649556c7e629b2629a841a7cca2228f91147eb2654550e2b2731e61e697194830f6798e8794fc4407b549593cc466e47c22e22419e74b988730978ea0c41a4687968ad116f3119a994b8ea2a839d9a52a2c659d248fcb41e4839b8f34ac448892d918235169f8fcc60ab9))
(br 93
(br 97
(k 6 9 0x119232778d93152d1b89d1c5493e23c834e88dab4a93b854b5496ae49d4388d9aa9510e4aae42f63224d729d4bcbc13a954b82165e9d0a942cb50f0f0854d52a4651b48e0a0854fc3e5f07)
(br 92
(k 8 16 0x44c4f91322697a46874c9950521e89b542a47d828ca46c8da264f2a31710ea96a84b90e21eae9b4a9a48e85f89d43cbd2e46c338aec650f2fab84ac6d152630525a5452f3ce93139b8d5254116bf13a4392b4b4be3b4922a4b44397f578ea37358392d20a2563a2569e899241957e898651849d4ad462e9309f8997e0fabf8a824867459f60a1b497a268113e7d6a89b98c439564ba7c43a6e8b12e9bbbc97a7244e5b174ac442268112d898872cf13828f31251548d0525b133294b4e5356492d20e8b5f9f43291348a342466a79a553e1271311a9521d5a21c8ca228ea46838738bafc4991a51d6743c4d3acb)
(k 8 14 0x888958d915a49a44de2a484b78da642557a968958d93a6ac641dc5f3246590855194d50d295968652329565848a3c9d3543a8c94ec845491e6a93abf13211b373993a1a4a96aa55360654c92d0ea7354d14325962544c995160ca992a65b372222af232b4f33b85493264cdd260aac965a743493a1a4934c93754b550f1d13a1524299cc108ba4e8624c8597a769225e798d560cdca2a36ef26e97c5c6aade2215a6913ac96589d0b4cdcb3a1e9712642adcca99156a99694f54c8b8f39b9cc569924c9828109960952d50569dc9335632549929d0c9264e6464c9409193253abd4d83290a2aa64a9292324992a82aa64a996cdc1a65a4b5324b552d5196325e61dcbd32e8e5265e51c5ea932f3ce1e9d439052648dc648d93ac912a5b8a299485355328c8d554cb4514ca6a89d45e320ee9d64b2d2313)))
(br 96
(k 8 13 0x4843a98a6ad645b8735583cab4ab2a455b14a4c552e27cb70738f996ab16e32d5a24ccb55a5d231316e26f110d59b8ef1309f5495b153f88a9ab372dc0f2c5356b2485531d1219b96f138d8ef5248318a6aa92314d554c74234ad3c8a98a8ad828ab2058b134b89d14162a2b1387a6c20f05568ab20ead3c8ab27e1e10f559e52e0d5469dd0f0753b8fa9754b0c89a3e1cc4ea5e2227489aac45e969f17e406269708b8faab3113a4f86b1e4bf0f25fd552f1132889a3b2d0b789cc44d81174b32a0419e96794f89b24c6d5492f116a83ed25312931311199a62bf8a852d1622d2e56cc60ab9)
(br 97
(k 7 11 0x2762565ab90ee888798fb54389269d1674ecfa4a82d89534ae57e354ef3f08faac8a92ab910e4bb54f22228fae48fb54672221c63e979f843a271f087a2a5e854e89d1f4c52544ea141b48d5c8974ab565b0f093ab871075388be808734ad5cee4160e21e8f9c43a9dc47e1e7914f243598f90f888753ba552f1b)
(k 8 16 0x3cd0ed51cc9b0ab274d5b689b4a9de9b8ab2349d1d4c510ed54dc5fa54ef45855a548712a438f2c509d4dafd2f3312f2fc954d956166876a84db14b31675913a96afce70f05b9569596862c844858b2d18b114dc6c6a9475593f3149faac9d4b8598f3370913393f3baac59b54a08bf2ce929d0d6254c54bcb61e13ec528248a22b311f5599c234fa489dc49a5c1fc975584996655cb522b78dc4c3992e45a2a099c74ceab22d2a1cc976a90f46c28c549f88da4c143d89743939464ba46b541b49da268d6acb4b62361175999a7e25d3f12a8b9dc642552e4d8954544ac75174912a6acb4d2116792fc4cd2e4593e56c141a516558690a49cd394bbccf69513e43d0e2369b25cda25c43a2d0f19d2ad5888354d68d27445cfc1e48d6a88d4a88d8289545882ab52f33226ac91d8089588c6d26b9))))))
(br 92
(br 99
(br 102
(k 6 10 0x11f2bc0c93996641cece31923a09b8b9ec9bc755e13f2b3173dc957b01101a98b7234998e89b1e67b5e8468f683404f311a4cc755f31065464d216679cdd313d8990ca4d8b38ca563b11)
(br 130
(k 7 11 0x30cc32913abd1499493913e4d9844b4bd2be529c97e9e8107320c2a55ac38fb0420c91a7cca20d361e641cdd5a4b42b50669163419e67b106919232933779a7e9e14924cfd8711057c544196679c466e272af2f42bea7574b64654d3f2a74b1376308393753398a5dc56341a4661a7c1e492a0ea661ab63f31)
(br 74
(k 8 11 0x52e7719292578569e57a2973b2f4af8cd44419e6599861871f2f4c230d3b1534196661c7c419e661af6973121e91a3a1ccb30e61947b419a426cf61e55ac38f839a7c399531d578418ca7329e618929713141986615ec045d8e62328b798ad0adb19cc87a02b320c8da62f33d8328f27320d2329e9bbcd3e46d434dc79d2c50d374ed064dc54ced667988b91d9e3a15d525363cc838ca9e7b27ead27e8d93f1e63f5909cc7cf60f33956d9d8711)
(k 8 11 0xd28fa229b0a73d9571942b6630715a629ed36731124f9194ed2e46516f31363cd3e27c9718a9b3485153f1115a8ca0f315ea0c4d84b937112f61e4644b52e6514a9b136ad8fb0c1194c5e661cecd220c54acc0b27b98a024055ac38f86513ec51e6a513b8c93fa7912b515d5a8833cab43986b7996661aa62259473222a1a0c5493a4d87956b0d7a11b195871f2f48cd4430e3e47caf2f6373121e8d91b5e89b1ccb330e3f010c32b4ca2a58a1e71d1e69f528188f3490f2388d2a95ac46b287))))
(br 94
(br 87
(k 8 11 0xf656c1456cbc4a8c9978b0d3e0a9120a9784d9e72f9d8f319256cfc97aa70f45e260f64ad6454e67052baa8cbc4b96e8bc4d23190b7a9a5e4f8795689fc4c9fc142752f2f25e89a2a791124fd2e5bb35e64bd1325e4fe262de0a972a64fc55233121e195131e7053367e227552b50f8b8832b4598b24dc3e5e20c3ca9337226919314cde697073329063cc5d3f1118a9a93f4d65e23296b143992e0f69732cd62627c418ca732464fde6974a9311122267f2513f97a559b01)
(k 7 11 0x9782a450f11612e45bcc89c3d0222c7b09b8db0c9748c645f9494ce0a6284db14ad43e5e1234cce28b116790f645a5d3e17e43c3c9761c4418b2d8992f18b4f26a96c4d2e5fc04599174d90e53893122b33384a86727e7392c045165f11878205e62369b48cc48793f79a5f1111b4a9174fe4b014b84aa444da5e26d222369b79cc5110958ca6246c29ec629e773f92c0516cd))
(br 119
(br 93
(k 7 12 0x11944c4be328d8c18b931899a497898a549ab36363366e17f4f44d2e11b5452da7a26992022465a406af1d0cd408cda8d262e932628e882d5c8292b478c882c566e4c63623a7312b4f8bb2c89852e272d8b89b137059b82ccc3a5ad489a5e5f11)
(k 8 13 0x1a420aa9336329ba4c8aa3a4ed4721e3260b2c1e73119b018f88299a5fcc62a1615a8ca670caa712254a1cbf88821ccd9dacd238c93109b98c5423aa39cd3b3390e3cc911231d548872dd9b1999a2c4465e4051527719a991914f88a3291276ad40646464ad89866a0b1f454bb90e98a771107b88c4de647cad23f01202cb13556c4c4de2265bce9622a8eca454cf38a89f898bf126cd8ecc423c8eaa5164d89dc749b3ccd222c9b2d8669148108299b5738aa526205971999a5c9792d8992d4760232c25d2a25f1f32d0e8b9884765f5d26297a268126215b2f4748ba7ce65448b4ba562214e733cc809114053679cbc25e23136091f4645165f0127e2b4f30f31d9b894bce961371d97897ade27115484493731464265e6194b52563a326324c44deaf1d80a4d9b1b))
(br 139
(br 87
(k 8 11 0x12f33497ca49793982864cfe271920a081255061765d59cbe522cc5dc4c44d0305166952a6329110f2ed06c111340866a26810e649a54d22a4b322c9cb34b1c4cf65642df6153e4629e9b47ec705145137519b96396c4d3e53c87d0d1316a32ace5f111524189aa2c810f246aa52659839cbcb395797d3c9da362ceaf1d4a8a2cbc2a66b630f697a3213e469cc972a66b3f8988d11aa909549837a25666709549adc16392a6d0258d162d48d599ed9b01)
(br 93
(k 7 13 0x204c1292060d257e7312546a0a5f88166a6e8a0e245afccd202958e85a8cb5106555ea2952fc40b369e08196c6626931052fce6119a8a569e1032d40626cb045a6e0a1f48b2a57e20cb508aca52da588397a541cc7f4aafe9e26c5a937371372f668a8cbc2d495a8cb62711)
(k 8 12 0x105152bf29644454c065f3b0c9126918c8690ce62a4e022fd1988b344a8939791182834c0511202936689332c568494fc44a6a329ac06260c1809cd13152a898226d1320e026909ba5a7b89c44608814ed062027b89b2c808cd0e2bf8e80e3495fb053e226b533502314358e3192b55293a5a5cb09960a99792f2d52b1d1378eb34cb80845d54a904aa4cb35a8b7549234bd3ca7a02cd88c6c2a4cd3993b0f2c1418a912a2fd527312a26e5e830730cea94aacc2c69b3987f2449b59b362226c6091d136c554cbc405192b48c99e7654a5445a3abf0a98c92f1a481809771372f88b35270f)))
(br 89
(br 159
(k 8 11 0x14f263052231307b4bd2a6720a43e26a72c298a0253c99254575229ca26221fd2646c8b65a1c24ec22e29110e4ed4f0f8c80b71997cec4b6331380861a9e870872545d3d90f6aa244a86a9bd0e2d436b54879754f1988aa444d059b93125e454a93dc4c49502325393dc154e23480a5451204368ca8ca44446b297a0b3904f99d0219d23152a50eaf26280853a2ca7a029886ac7d4911f45a37578c99d2653c4899419d262a491254f643dab1988829e814a9266708d20289539ed5ecd)
(k 8 12 0x126cd20a66abc499965792a2ec19c7b48abe0b2919624d9a41c0a2a5a550583b2d762447306548c549b9054be0ebb0f6ab87b19d02cd57cc48988ecbc9bc4d5e19cbb0f647cceb5226af87c044ee0e8aa268888741d164155222d9a226810c3232674aa5f11081498872669d9592265e6788ad44ed2f88902cd8789895788cbc89ac22268aa6e622050588cdc8ea5e388cd40866c75334be63075d92f29f0525f133348284d8cb37899053360f31266ab83db361e144b5195059b819d12b512a4099a6597c455f49))
(br 84
(k 8 16 0x10548a1f1f1078da1e9309182abc8992d5d9134b4938791d4bc87c4d5f011225697e23687987592fec241453c4c29d2641513578954163e9109330eb25f8670468f73b49a459a15a2d5233b89d8632414bf20aad20a2fe2af317f0f60889cb419d5654d454ed171f08729e764ee5e11b254659a4d51989a4c5165e05346c95196691915a3dcd626af808bf2bc569135fa5c9d99a14faba32569a487b550e2bc87a24ad9b862c64ad538cd44c80d3c38c644edaa8923257ab52e9313e44daaab19a19ca7448978676acee3208fa7cfb455fa2c5f86295a29c3cbf4386a98b192fd4e22656632a794c43e92bf4bb0e233f)
(k 7 10 0x4a53140453e52988872fd1322d0f80c7c43d4e4c50124489a9e814b93183a4c8094f2933725298c1d2646d134dc98c1d96bb29e8991541513988ac8f34960b2926e3cd2e83cc5221233cd2f13059e5e9789c3e02af)))))))
(br 96
(br 98
(k 8 13 0x1265392f1322297a0a25cab89abc27b3788b3457881152af89949669130f266a2c1ed56a98094b17e4da5ca911d25ca93cabe531712e45cf28999aef0b7a4826e3a794154a1cc4daa50557b1c5682b8d697152af80880aa45589711254abe6e504a725e369f898af26e7315e22522970895791ba58294ee4d95f373989b4ba2c5581e66e734d87322422e6e792ad5ea90f22255e2241cd239b9e536c78e8992a59b21)
(br 86
(k 8 13 0x53c1453a6f1349abc888ee53b0c5282cc4529579294089b14588a52af54c5c9fa3618657cc4f244529252c31375d9254dd5e2be7f31828399121cc8f329313c84fe63374bd6457b2626bd1861768dc4626ef1362ba83579292a58630c98a04a91314d894a631f61d2cf223e9b0c94a5064fe62af2464fe622a4bd1531f94b0e0ac70b52f6264c463c144fa27254d89717abb0e65d92f1b31c9dca4202558b33b27cbd4b89da6d8e795284fe0a1d4f2a70a9abaec88a764ec39ca4792a63ec7618911e492a244dce68a835a24799e52e9f13e4894a98a043a92526e25d1d539d4e640aa45a9171375726e8bdbce64a4c98a88926c8d54b1d5f21)
(br 128
(k 8 16 0x11b3ca969612ebd97825cc734a96433130c5497a5d8a52a4bd8db3446daa26492a5d7a638639cc6397a909362f676970c73988b4ed2e795283cc6c25d4b211214db1e3a16a2952f210ca1948997af43989e9cceaa90d22a4f61131d90b1d5e2f4ef0f2c718ea96187315e39832a64894baf439aa62614934994529e4c90ca6aa24448489a4893299321236ef0ca1d446e629299512bd1921cceaa966a9c295173c857ad44ed2e25cf2a59085d92ebd89b2c8b9de6a8ef2a54a0d544c5cef11e55aa59abf)
(k 7 12 0xbd0a4c4d76692a4c92929495233592a7049a7d4a33552bf18e778ef32cbf9484c899408f33b83ca959631c4ca4426636f314989a22bb4d911177135fbbe627d11143cc98b90f5158e2d642324f34859609f2be2e77c45218999a242af04f5e8c990c4c236a75e846d4ec990b364a4149f0f34b8f3578af4fd1b66996bd242c712e17a9127c4bbcd3646ca766bbe6289))))
(br 100
(br 102
(k 8 12 0x43d1721e8d95f410a78d863a36a757c84598488f6b340881448a70c74fc8b46acc58516a93882bd668114e43d1b59a4487a3657aa42368d598a75e90f31c5ec6d527111b5e8bd5395e89a08c71338dacc17a7322e3663a9c8b92646cc753abe4325038af5762cc9b0a9998a79fd8516116a908b5486748acd56224a911238af422d6e53bbc29f574992157892d04915eace3627644891cece2a70469533b3b88d57acd8f19156204ab0c7479162768b3b92657aa5660ca8b0e65d916b30ae40abc6395e3aaa49286515f2542af53647d3723f4517b0f044ad4a949849642895ec6c8d892a3a90cdc97a7f1b3dabc26d522c6bd44b1d4f01)
(br 87
(br 128
(k 7 11 0x8ecdc9fa1f2946c59b1c4ecb38794513e6b8bcf42ce3a4fe528d856c5c8d902b316645d5a45d8aa9a2cbc428e61a5524dc19463ab56a629ccbb063ab4b3afa1409263a155a1e58aa98ec849f9494866e32e2e18a65a1e8da7c629368daf48dacd0a10ab35d88146cb307325f3f45e8aad236a2b155313)
(k 8 12 0x11915a44c3d8e8b854e32bd2cc62c5e5e0c594c3c3165317149878c52b62f2f12956c168a4bc54cfc5da2a4fcb0ab4c554d9d3721e14ea99f854cfe2f1989a048b9662cd5208559cf45997b411673944889b2c414fa44ccab38c889c652920a898855e90546d192331354cfc10b2f94a731762a444c91b488c744d4e27491658f306741916265264f063956321ee268e9cc216268eacc4e89d278a7274e627d0acb4488145454ce6b1c5c418551062a1545a9a632c726e8b93745d8142a2a24a812375926e8d925b09a5531308554c755a102732a454a5f1726e4283da051b2369154c4c449614889154c758b21))
(k 8 12 0x11b90b14599de15a1669332e031b90a1c77a42464ad3161e485011414855a4858a10a9b80a4e36a9152488214a94dd24e232e321521951b16654d5d0a9b80aec4ec2473542c06422321368580acc2971f8093b90ab50ec717a8089126e539ce42122b3879011025599c19d662b4bf2cca7399573f09dd055a9d0909a51d5698a43d364063e2b4a710187a6d7b1b549492f4cb0bf4e8a5c5d262364ea6d7a65c6442937525661025546d7a65c057713)))
(br 84
(br 128
(k 8 13 0xad90abc4d95ac315e8d92f132fc25a102b32ae7e446369111b59a962623663accbf23663ab58612b2d22c5f88f2ad374a95abb0c33c89596b1c4dd6644843a254f4a92956c6e3ab511d25a33c4c4b502c325e2ae273f4b92f30c54e5b1387889cfc1e653210f230e4245c3dcde268113f90aad5e30c12f4553d17979434dca1a6ea7cb6431d11912e55d067e90c4e360b3a583ccdcaf26f2d90c758ec51533cd16338c5408bf08162a4c338f6ab23e2caa9c7d11b18a711e40956b30671ed56c59da2e7e16611ab3398a0b14bf55cfe1e23f3f45c5998b3718a8127e3daad5e26c5e9171133f27e7b5791d5a986a713d504ce8f93f8894127e8ba355eb323a92a428c849a5cab12eefa0b16362ac8d91b2bd2ac323e23c958893f1ed5eb32322f6825787b3ca6d8ecd)
(br 136
(k 8 14 0x48c4c1df1b89b5446d22618ab21f1b0f25ab1d9a3345db0d336a91d0c78eb545a90f475562cd8e1e5aacda4a545283be371309563c7431d2ac35a84fd66ab0c344d4f1b087a3ab34ab1d9a26cc323a6689561a9c21e9552a3a23a87a559ab36ac6412f3f999761deb78d81de87b0c6cc78e98644d5ead11655c974dd5e30c8e91657cde427784bb0c4394e27c8722d7e1128723e714bd143ce2666cde7e053cfd8666c3c66a2c349861accd3dabc26d9a8983b94e38cfd8697408aaa4490c74564919fb0c8c90f9eb3443d9a53c9b58449bbe3a5552115a44bbe2643d2161a5e3643c8b12a8e89561a5daa1ecd515e8999a6199c6a98666c3c51d860cf3328f1b22eaf89a7c7784ba3657cde431d558d514a4a8f655abc779494a88d8b31455f3790c744a84ac75564d939474f33db358ec5)
(br 144
(k 7 12 0xbf17e489e6cd22646d8631d9b191e615ef389a3a1e6b1a3a8b23b1b23a79abd9a8911b31d860f3479573f11e4ed63475568b0cec746c79abd9a9508f2752e5da362af1b8e821c8e9deae53c6c5e93b237598fb1d862333b2331357ab425cab31e720f719244ad57856cdcab46e2627f3925255abd1b6188b2bc45d566399c91668af2ac9695ec71865593705ad666ea0d5d265794f14377a6f6196c6e3ac5)
(k 8 12 0x2363567ec30ef6ac7461afc99a362f67f1313f9d86aa2e8e4ee1e22e3acd1665698a4fc62abc21d8aa59d8a51f45d8b52bd4e4b487cecaf5995b6189a044fd868993f47463c3d9a266ef2963393ac70b35298619d0f66cfe7643c2de668dbbc528953158618b0f66cfd2627e26d0f14f3f25e37130c79f8ad31636c30c787b357a44c952b49f9562558ec518a43d3f89a055f4117a475163be5a14e62b0e7e08762cec62c4d022ec59cfd1e558872554f18a5994f3f23e5eb3413f82ab4c55ec4e3691))))
(br 128
(br 102
(k 8 12 0x2ecc331461a9c6285ac6dde790c58b88fad4bb778479dcbb43d67390b39f95623e47d119facc59bbcbd8dc646380f3634dc7c799271b5b8835a8bd22d7e1271b11b5a8b0ad45ac6e428b08cb551624e36ef13745898a427324c89c6636bd0ea3d8834c43da83635eb1d4e46c3da8a24e37170ca3d87b8daf426e46418833db1d5e16b174641073b8cb543d8aa339022328fcfdab0f08ead50a23ab58fb1c5a9262363e50498ad57a47cbd44e331b0b53da8a4088d4651716b218d8a521f412829bc747b63abd6689)
(br 90
(k 8 13 0x27cb32ec2ce6b0f0f73f10f4fd66d546c2cd768d8a59dd8f1d10e2cd7ea518e1dc46e265903a9ce4240ab40aa46a3b5739a5566af17a19d1b5991b166c78e81cdde5eb2c43acc2fd7a59c3c23aa73ca2cc7528832ac730e72f4741ed1d53a2c40846d651d4ac5c978f6bd23ac706794a364758e29c9da264f26e8da1e9faae63a1c98ab246a3a9539acd5e891597792f9080b397c6521b6cfc59c3e7612ab325e87cd5171568dc855e3bca5cd45da3657a542569e16699568af44c863a43cbd2326295a25e3f213bd862545e88ec6d668908715f172b48d9dd6699296878ab9f9218dc662691)
(k 7 12 0x45c8b89359a644d94156a5212b138c83bd371b08cd4caa96a37134caf42049544e2e4a4428c34bc6e4222609f3132921949138da141949512a32c4ea225c6590832a552f486522273f48636991219494122661a5e36915eabc4a94e5986121c4dc857a48447d1ba592390a6c8fb5490abc4382ce92870f2968b3a5a545266e26e5b2162c7532c7)))
(k 7 11 0x15aaf09fd5497569772f15e9f15e1cc9ccc51d438af18e8da1d138c97e1771b18f1d23aaf4a92124313121898b34aabd5ab512139902949564863648840a5c77c6e262920832d50eef4a820cb34391b4dcde431d63b1431e321e4ab2fc55b1d2a22d1b2364091717246798d23d9498eb1d8acd)))))))
(br 135
(br 102
(br 124
(br 98
(k 7 12 0xb32ac49966127215788dacc12a67b1a0e19c971de36ab16a26e3683abd02851661217fabd2631d363d4934444a912af5cadc2d5020e73f0733b9360ce39ad5271b90899aac8324c2e53b2ae539cd262ae539cd573f88a644e51a05399d95394b89929c40a5d060c64699421499b287923672ab2e42e4a631a2641a053608d90bfc8e8712143ba66ca2bd3b9caacb90b9a08548f54f55f4115e8d90a0526c1)
(br 92
(k 8 12 0x2a426ce65ad0c2cce67a8a6a54915ac6409b96bd52216aa916b19889114d4f538c1c7a98e1ea512d5154089b464f54889b16a7ac6622991ea25b118aa6a1ec8324c48acc8e0934b4ca4bd354b5ea91404ba0938da5aa29944892d80a54499664d52d309351072d48bd512b708309539952b38f84ed4d808b32a683190e219d0248cd5262acb34fca0a7f197a8b31527310754d16220915bbd51996b544891a3d53625a8d22a96a6d021029b2564da4d52c1)
(k 8 12 0x48b1d5657c444b55657c1c1bc774e95358d3350c8392f7b0ee4ed538392f3955b045583898d134e841a249163adc30e0e5b8c36a9112dcd5223494a88389d60a6c6acd424d824e897c4cceb77a83ca269b0c754c444d952c135424dfe8986aa4cb6b780820c7330ce3071263d6263fc9d2dadc3a8909cd2a13ab77aa642d526619321c4c354b5632a71522045593a718389b44c26d1988a4d320f5255269d1323faad6e126890ab8987149a65aa13a2756e20536f560afc2448d98f190b58caa622232911531112a46c9d8c9c60e0f59aa540f533a549d9a83f8ce952269d8ca244b519449114aaa5aa254638fe3d47a8f58ca43134ea2444a02236674aaa47f95640489638ab3393a255018da456eb3)))
(br 128
(k 8 13 0x325668d0b3449929b3141e536628792e42d4bd5089b5cd0c2558e508bd31cb35cc64b1a3258e9227f2557aa4f7111922e4ff46c222b941d8e562bc631fe57a4e2e2365ca4d523fc449222bd264ad06b95e8b90c63daa69b11f4b52b54d7283638c712258d8e2252b5c99c2acc748952315732d09b6488d488889275f54c6d66b70a9aad36284a2a4ab925a978771ff2b34b152612b7fa9d86152a70c926e8932a6d7ac12860c34b9774d8c8b199c795b8ab8b81548197cfd1b0fe5cadc46d2a2948fa55121fd43195998ed5)
(br 136
(br 84
(k 8 12 0x619cc4e95639afc4e956b313a9f9c423671599ab190b38d95630cb363896acdaa18e4725a73928790f29d2ac5a8f2c7a4859c6c21c4e9ed66c713f2ad66d58ca544ea4a2bc9d2ac5795612b61dad3f4ec94ba0ba9faccc36a91b27ad55aa8445cc725663ccd3618e9f9ecd53989b79899a333f119a4c5c2de672b49895a3696934958b5356333f59ae42ac7327e8da4d322925097293608498ee5fcfde60bf9fbcd86c5)
(k 8 11 0x4dbd4c52325f897af4c74d857a6cb72331b23aab31d2a11d55a54419e634a3ac762a645d8409aab53f8b3304608b342a743d9e45ea65362558a2f46aad632a116e4d825cf69b9c88c9ed6a1cc628aed2c9b97a4c49893628a1cbd36818b87307b49c6449906b72561ec3d9ce2e9b5e87b02548f3f3d83fa55ab19033cfde6c51174893ab7599191224fd06c5106b70f28ea6c286794d939106795b8911ea7909d4a922b32663d4f2838c9ed8eb9))
(br 140
(k 8 13 0x5cacc6191b5e91b18d66a118646c9d5985c96661ced8e5e8ab30c8daf48dacd427109d5f98e09362aa4bd488ff0539ce5a4e95f534bc8992662c6e4246c7fa36b51fe26e36bd50a644e89d4a98e0ff44d231b59816dff1b2fc48492d053a3fd138dacd5213ab32767ab1c9c89ca56935497a4cc36ce47915e836389ca269d17b1b59d0426c835e8836392d19c16e5a21d3b3385b8dd547a97b1359a4572b70a724c955985391f24d673f09584b9c67e935c93b2371f59d055222620c8927a968719aad4ce25a19e6ab53facc27e5d0ceb54989d27e670cf1b598a721c4493b4ad3f4399c9761aa542d5)
(k 8 14 0x136b931424cc32fe4a3cc8ba56935c8932ad8aa927e26d8e495661ff2509b59bd5022548eae52518e59bd5222a5820c75c9494aadcc10e21c5e6608c12ddeb15055d229ccd56615e1dd36bd15eaf91b9aacc2a566c779846c814daf5822a44e9728daf44db1c44ec64ad358dacd6f25a0b242ce364e4f32652a11210e3b98e894692d2751b5bacc7f93a2756e4cafe4a10315254b52360ef3f7f83b936af4ec9542236936284dbcc8d95eb70b75395f2dd67250b71264ca9e363ccb7a483398eb31569fa64b746e4a9508d9284695245d37258d88d1fc92aa48da6de6a1648a92fc23665538286bd61a9e4a890974d8348f65d234619132554a840a1995129b5ebd45592612eab12f12f41409fe1fe89a5e369354b158321)))))
(br 96
(br 137
(br 124
(k 8 15 0xff157aa7caf2a57224d8a23e7aa2ab92bca94d842aac62a7c4f945142c53d49e13ca285b7aa7d0a1f5438aa6caf370ab688af568bb2bd1a14256a4cab0ad485eabba188a9aaa154828ebb86d1455a8a1434586a14a1c543d8bba1842c365ef54d9dc4d857a6c57b150a10a9326d52a702f65f0da28ad8a9ea17a9b3d45ec6c569a25c9367acbea21424dd15155483193f29137211371b15e7a8b93d5261ea634dcbd8a971291eb2f4dd260bf499374b142bb1563d8f541936d1106bd1725faa6a61267d2445e94942a6c90a5ef531868c54f535450ad410aa1578bb4dc34eeb7)
(br 104
(k 8 12 0xab27c525361ec8309e9b42820e867f282a4a6e2a50c214f5a99e67f26d760fe9f1ec46d3ebb0fe5d95e831ea454bb22a81968bb468b93ca6c8f370529fcaf418a1c548daa556142489fc4b5228d15ea95d8a9242516525161a850b6a51323cbd42ee93154d9dc7a92fa48a9ca61a434a54555224296d15153d4474853ce8a8a9ea9f2764a50a8a9eb0da889b15e4dc6d8a9713608a9fd4252a0c9726cc6514a53d5151768dc842bd0a5488d5dc34ee22aab129a58998aa0c9b08e11d1f3597e9704735915354f54189b0f2913baeea6b7)
(k 8 13 0x40426e4a2dc44c94448b79e8b70894ba6e92a10c92b8ca46d52ad949290654dcb602bd05e94257926a90aa5da6e8a7a899a6e2a0a5b485d90a4d9dca9a2877152a72fc2943bd14ca9b316932f808c5050a156e21536770854daf426cee5b8b7a38772dca92a6c557da42b4ee143613cd520ee7b3cd365bc545789b5e84f8eea12f533928284fa774dc3bcede75194c3429469538979d8a725dea2945dabc9da6c4d857936852ee86f53b825d42b708a9ea5729cb7278692644890ac93b814349279a4894ba6d7a11a6b14a57ab43f8b65da6c33a9c3cd43508af56879aec854545d8bb79bd53646d8b3715a5f84491f94dad1b62a5d3e24cc326c89136bf13661a362bcc32fc4ba6cb0c362a2fc9b3fe4aa118625d3647d152832557ab42951b498a70c6974db155321)))
(br 95
(k 8 12 0x7f6887754aac934ec27286a2e762ec4ee0e4b90d5ba2e661527b798b70fe234b745ced26b913a559e641d262ac8ba2c2e47145cee86284a70a7868f96aa4c1173b9caad8a2ac9313a274fa275728b5bbd429297548f91a3335597627292aa4968fab70929a4b95bccc1de2a10a7ace63a968869528592d0d1640440ae4f350c243573e52ec51ea5ca02494f59083e8691ad728b869392732b50c508fa5cd2df2b749bfc958a12a64a4950196862d2454c9497a4a42db63a0bba4cb440c8420643257a87f1728b1a25ccb52108b1ea818bc9449492a8486a153a7f8bb7a98e8605bbfe922864a5c8b97ac341c4b94b8b95bb46661ea9d2e49f14e8149827c5493e4da494e5cc34242f538890bfe925cb45e69b)
(br 144
(br 97
(k 8 12 0x234429124baa45592e0d745548975089d15c9731d06d115213e7f0792387a91cfe22a9f2355f4312657aa66e15e8d08d4faa58ead0a59ca2a16d525d850a7cae13ad12f4a90bd7a974689e52e1a442a4a7a9c4469ac27485569527b24a5290b1b06927952488834291b430ad4294a2b4a54e45694b437a9e58e9b09da588563896a74286968a27b42b1c5e90a4b4ba970853d58e794d89b10aad22438912970ea42912a127a80945569e552a7)
(br 122
(k 8 12 0x7910679b449d95ead156579422ac3fcecaf56d0c4b8f9358295166b539433ccb186b25e762255e8368adc2068650d5631c57a153910263a5d061167caac9d8be0f29757a04ff49b141ec9e31cf216c7916b9b93cc62047b0f65d1e52e0813c9769310a16e8b3588b31cf2214a116e89106f915a7927835add7663a985d8fead204569024f052c54bb9b9ac8b8813b9e418d0a18d12204ad15a9697506224ca214a52b49c94cf2c7a18ad20431916970b6215160cb375d88b4b9ac4ddfe2b5022253a2dc44a92972ecca4f09f3287725ca7409e5e69b)
(br 127
(k 7 11 0x284d10fe5b92e56aec2a66e4942a442d66cb37509375e8852a46b204548c5294b2970791a52e2156ebba4832c05253165a9b1362d4795b835c94b5244a526d4226c8e95ea956846a04f907719eae25ca78daa58a930296768b4d89714a549ac4b8a535c35424ed375685b95252a2cbb028952859ba6da2f3)
(k 8 13 0xa121a0ae8324e72c508131d36ad1526898e4545b94e63ce49709362aa61a6b136568508ca9f8889f2045bb1c569a3151426291f5690d4e5a35318e1a2869e62a9c88d5dd0d062a42252e50552c510d5486b40ab5264343f83c9dd3654ab5e622c3158e9c8ad3462a2dc40b152e8309714ea96288156a4c2a61a508772a4c756bce76af16e214b55093b31d5a2733b455a211163a0c936289e89f434d6a10939e85492eab31ceec50be55906d10ab31e76ad5282a4d64191b435e6a108b548a1ce49741853aa43ca2526c50bb8693e21a935488363ab4459122dcc541b455e25c7909d2ad3d4294aa11430a23ca9d0a12e792854b0d11a8a9491c54ad10f210653cf4456db37a99291e4a979863a14a545686ad0aba5e8d98ea618cab0d62ceb7ada852bcf2c7a1b15371d))))
(br 60
(br 151
(k 7 13 0x933cc24e2e6889386a6c4dcd65c94e17253c35361b462a04bd344f94350679abc2a4c594a1a4354a344868a754a4cf35c8629a28122eb9049c068a18ab99cc35373b0b936952136b9a489d95e4dce61a26df22bc9b68c74106af3f840abc3e54e204f357a2c29caf7ca4d8a0d13e65a812730d0f324e1a68ae536f50a152602889ea35495ae5525e83560e0fe8318e6e9f26c4da5da2c3)
(br 158
(k 8 12 0x49a8717041b456e3cd3624d53112a6499e7292523451713662be50d42879a6cb73152e18a935490d52cec639f2314d568862b1d0d5285b952a1083869f254ab486939639397c89354b14628c541b455e34454a947c9396893754b14869f28513946ea64451b998c9a1b1d371d0d13f857ce45589357be58a28a3e65a811a2214977caac4e6568ec3454e0ea1b1d36f5222445ea15a5290a7aa6d8e5e8a12b429cc742a6df212ed5035a7c9b63ab4112751128563a9d524044de3a7511163a1454b544dbd5a2c3)
(k 8 12 0x4ecff23e24e56c315a68863a6e7622f455c8d147c2a5726a98f2b618409721ec3dd0cc363a6deb111aa7f8419f2af30cff568a129c195f29b7a888a929f256a95c8631722e5ea830834b8479bb0da31515230cf3405425687989b61b1c4ae8a30cf38aaa5721529312679abc9c9e73b0f949bfd8b290ad9c8f509b7ad258e1fe7aa844d9064dd86ad136418ff49b15f2354b91066a9721e6c7a4cec18715a4cdc316927ace5a31d)))
(br 53
(k 8 13 0x20cc7434d154c344a9326a729252f9107948b54354b3b1521e6c5a485096e5498aaf0933ce6e294972a48553a6e1a031aad0aa10c742ab424e6e5389357b15f218c52936f32229d8b757a0da31d136272c524a968c9a1a6d8e4e49ccae1a16ea123ac507d9c92e18d0a5da6df211d38d0c8fa5af30b7958b796a0da2f51761131d4a61a234a710a9b638ad28429d0a9b7c84699c4d91ac76888131cd128450a9d52c30f9499e64d864c347c9a283578b93cc79b44418b55cbe4a28b926c833ce730d9d8f3093579373910625ce2d10c520d5e4d8935cbe63a0c526e730d09b798a9adc5babd06d10af41825e962155ec526d26f97a8bb09b9cc345c90d35542a90469529f83b45872f)
(k 8 13 0x315071115a688a962ca49cc34315025e95218a54a9d49949f23e61b450af419e609344503172a42ed06f911a50c353626c5546acb5529304bbe50d408af68a0e76b929224d5226d690853155e214c54dce61a09320d5aaf2e44298a9b7c89b18a6aa0da31d0c529d160d52e58b1118a5a8b750be5262dc3f87ca5d8a5bcec5f0b9888b72da53b15f243672af418275518e832a149796be44e8ca25d731121a96993394dbd488846ce61a4057a10a6ac35114055227c27c9d3f91a8326da2c3))))))
(br 90
(br 92
(br 136
(k 8 14 0x97c5c4392b61b1c6192f8b92f2fc61d2df20bb7c9662057f610f945e763e63a2cd17095244f6f97ad2ea27f0874a8675989563831cf9a58c79cd548b8a8ab2aaa5df21cd6663cb6760b3a5cbc1ed8f3907b0ce1ed8ec3958418e6c713ef31ee6624cc3116599ee5f5d7a8a59225dbe41ed2ac78ec64525663cd8e13b49d45f213e28af94594b2968b1cd6699978489cc974752ac5256a493f053458f32b6965fd4431e524bcc31ee935d0c35faab1517e21daa63cb6761e663a24ad0f28395b4b061966710a635a2ec32f18679afe8a045c64892fcadaabe4599163cd263aa9)
(br 128
(k 6 11 0x7ca1c96c4c419662cc899fc1cc979da26c5498c090e7324d13232b357cbc54410e679c935a8a549f2a52625497a0d5ead1190675991735498bf46542d5)
(br 140
(k 8 13 0x27c952cc4384aa0d2e255673b061a7d5af50f34f98e44c995992aaf1aa839e62656621cad277074a952931074356641cf34351622d52564bf8f863ab4f37a9c44fd51499073cd5e3cc1fe9a1fc8b43a4d7e11729d664fe9b512c32d978f34b4a597e931e63ce96af7f92d27e4aca592661cbea2ad2664365ef37a89325ef51e6af1ab2d1f22cd5e14e19dea57be55a79d46268125e4bd022a32f7c8af1517ccee0e2bc52e76579eb5145c7a95e9502ea1d26a91437a95ec756821d664fa4c4e51559abc3c9337ab1de691117b09662cea225e364b55111659cee0e4bd3b27699a5f0d09f22ce222c6754cd5e625c9f09ad2d0eb314b9da2c4f91652d13599fc56561968f34bd4ba8aa5aaa1)
(k 8 12 0x2b50d4745992f8390d31d5a47d2f79bd422d524e445aa63e3147995aa920e2a4c5798ff15313b0a4c79a0e56abd0218689cd439b1483aa49a98a41c83b54ad54a4c8395aaf489073542cca96a85f95aa9798bf83cec4ae5e568a96a8c515aa97993b83a4c4be0e1fd5aafa885fbcd0708759916d512f9597e2fe0e4344350eb36a9fc97a0e79b1419d0e0f6675f8bf25a5fd860e4ad076aaa54329129a88b0cd44ad44fe25361549073d4488bf3d4a2c1d424d515b092b2fd07a89fc22d4212e93a8b153226657cd47ac54910204ff3b4995e1027f7ad455a152930bf45cd494a6a9122a94a5a1073fa1c4d502bf49d44b097e25a94a1d1354a85aaf9))))
(br 128
(k 8 12 0xbf2cc59c4441adc5f966d510d2051959859c64c58896e45cf9077acc34868c239acd5a28457e3688acc94a22c52dc4f98e3147359ab68aaf0914289121c6749830acd5e10a499cc8722eafa18f914b532724388b9ed0d6e18c6295a7310e3e45398a56d4e42931220f6914a88528e7b3e50eb38d87c9029329c8cacc4650ea123295afdaaff21a5e9527c82be772156859abc2652e2bd0a652a22ce8a244af56a042fd0e5b95abb0af153a8a5a775990d2a47cd444368aaf569ce5e0eebb1f28cb144a4f942a9c1f2934392257ab426f21b28a2ca63e96ace362320ce879aacd0d122246522fca1a2be5ab131525f891465666391115246d0e33a4c2cca933a844e502122675993eaf0aea45458895ec7568c727c932fc21c6744acc4ba85aac3)
(br 136
(k 8 13 0xa125e6ac64167454f5423e55a5b8b33e6320a110e897cd158aaf15215a4aaa58e2a418ea99ea544e85b9531b9ea841769916346ce6a99eab42a4c6c5908a117657937aaab44a95663c6415351aa88da24a1318932855ec57cc742a337569422fc5598ea4a54349aaa4a849e890cdc4ab1e3aad548a9292b331c1c51b4a97a142d57c95263d647c98f1d8c84766e243454750af912246cab8e833d268aa962b0c4843cd44b7ac96f8c88b2acbb09f909fc8b8bb90add1909f9f88b4fe9222d3f90b15322b452d619b9425fd0c1023cab6a25584894ead63c644e473408a1081a2cbc2268b2142849cdcab25e909cd32c51261519ba56c622c9d31d0e57addf2f5)
(br 124
(br 80
(k 7 12 0x2bc40bd47ab146191d30d8a09749b15331b1223155e6188eb15eb07083439197a95e6191d46448ca62610e830ee5643f9536143c4e2a1fcff09d23b1b4983fc6d668716649a44af26ec390ab425a878c8a9087b09fc5850f19898972264baa586d509d908930f2837f94b1322ec74a5bd44ea371320d0e106ff44c49906f54883bbfd5eb7)
(k 8 13 0x10d3d411b43c6532950ff30d2a7aafc5b8ff4cb1483894a332f568c5a2841ab49512a569aabf61849ab4951196aafdfe2bc316a31b09d95f5134ab49aa1a8cb562625b0707397a2a25f19a894b2fd2f9cab5ea8122644d6e22461d5cb0c747fa64132ff4989344d5eb7628b331444d32b77a88da4c29b618fa77130818daae9dbfc9d8c78f862a0526c3039acd134696e226890e6816293b30d138cabcae975145439c87f8e6414c8aecbc14ba8ac27f31eda20ebb4340bd55b210ff44d323fd13539190ff072ddea15e7fce441cd54be762be2751061a2751486764863e0d63fcc72ea0d1325d1557c6444d2f8c82c9135598f1d2869798f19a896d0c7a1d742ec8331e875190bd55a91))
(br 100
(k 7 11 0x7f89348adc242bd7f83d9171957bcc3ce422a31d1e7215252a3fd132bd2186894bcc544af83c742bde6ff0872bde7138cacc2cea216e8da4e422dc83a36b323690a4d220938cd445bc86262cdfe204215669116f2157b140c6939095111d49c8626166870b39dc85fe4a51944c8b98e44d675118e27d2611a62cdd1359c855ead151315662061a2cc2454eb725e25e8159a1a63bcc22e95a04c7a8ab632f5)
(br 140
(k 8 13 0x38acc2cd51388c748c74388951c5e66a846d8f1f24d5ac30ad2454e2452a2f4e20b2ab526619671b26a968bf2cca79dbce42ff1662a290a4d5a5b84997b514b5e64852d2f6366ac4c4c9e6435065989741cf32dd4a41c59c5c9d079d450e25d5f0d8e8ad05f3394e57bcc485e69d0872bd5a20cbb5b9210afaecbd3379c35ea08779acc5687a99caf79a044895e2cde65ba74245525e96615e48cd6431b8985e883296875993e205526713e254831028693abf31a5c23a7aa7c89acc8daa4cead0a98ec1d8614b41976b7256968264d2930f6b330e431b1064a61a244accb66a4f457916b386322e7b4b4ee42f37f80ff355993f54c4c968b323aa943bfc4b8b33fd138aa9444d664f8932268ea1d5227ca94bb0daaa1)
(k 7 10 0xb704cbfd1d8d8c730e92951e646c30c8744bcd662dc1cd0a5ebcd7f0d1863fd6e12ec33fde6a12267f98624d133fd32c50c7438948f33b2369339829ce6f30738fc6e260ce930f224e7ef309719c730d28749aaf1b7f80932acdce655d1f8da1cab91b8999c8fb1d86ad)))))))
(br 99
(br 144
(br 104
(k 8 12 0x1662da7b61cec3d88ca0ea661abc8e879418831e58613679106af0af41986879dd0c4ecf5a98915789b4b448cec214914dbd4254c2548950f24e522ad21506afa1adc7f92d474b35791f26e26d2a8561c6c54895274af2b4c50af5692a42add061368527421e3aa95984a906af13a2248725552136953cc7415e4fa14794a94a4ebd6862149d15a7913a5290a1ec794aaa41e55a3d53a528712a44d8e2794ad0d871115a5b8691343a9dc95548254eeb72a44acb5222cca9232215661a441a456e2cd533b7f89d2cc88ab49ba9225d2aa961846acc4bb0d4a274a52cc52addeaf3)
(k 7 14 0x2dc88888b0d524c822586a979a9c08348d4c9ab0e0230c10691a1bd5f22bc3cb0d52ad07a936ad28a7fa3a1412cd13112dc56d0dea857c888c7446d6639bfd320bd7fc0522294a1abc8892511d42c6ea62648e95a79a1a6c9293b476228dacd52c50bd0a93dabde609579cec5252a854742a4858d8a9235e6af59821c737997aff26c4753ba18a97984690ea959abd5ac9))
(br 74
(br 84
(k 7 11 0x5c99268c1cd527aa09ab1123215f1932672504d588acc2be32232b3acbcc2be72929aa1ed2546d6632457a5b19345e6ff0ad2a22b55f19326823252215f390ab57d0c57a726aa0e7325af3688ab0ab1eda3331ccae956b3232a49a2f388c747991f568ad2ce25c79ac9ee2212d83a3b116a84ee3294a2a969a48523a349561ed2e43c440a66f56abda2c3)
(k 8 14 0x12d7fc04445365b89da3b11232568835babc3d9362cc835bbd4599114d8832cd6f2d4887b2dc5b8f5276144f32ddeb39a085b9e6f548c64618c33cd2e5d84b9ed365bc453a2b496c1c8d141308bd48adc2bcf5308ff4ec5b9e6f5a087a95ef3153418e63d986ad272b748c644e932274f63cc7996641923595bc462ab90ff10b3b0b35b8b742bd672474a18852464a5251979bfc15a5b967514288cbccb748bd62ac923683a3a2be3223a61c7c5babcf515e26dea9d1fe26d867aa16722141ee3262a0e6a9e620d6f3b1114d9725796e5d93a2dcd548c742edaa1e685123395bbd65a1873b2bc9dd0c30d434dc45072764755e7aade2ad1))
(br 67
(br 172
(k 7 10 0x54899232911e62be4aa964acc8a84662af94886aa4471286929ab190e2c944552ad16e16e799c45bc44264a55b9862a15e8d166b748861ab4f30ea3cd4b1154ae4388792b5362cd6e30cb3468f32dc2de3e57ce52214ad514af30d54890ab79691910a5bce43a90a2cd4b112328e8a596bcc4b48d59888cdd2d61b5552d1)
(k 8 12 0x31456b2430cafa29ead115a1ea8d2dd723cd43252b7688f3345114058a16ead15e234b77aae49d95e7ab44345e62b45b95aaf41966c59ca44106f93255a1eaf32dca1a6d7250d110f541b548ea32f368a74264c959850d22f93255a444a193aad1ea3d51af31e659add7250d110e2d5091418d559adda315136222ad3463a398b91fe9da328eb45e615ab90ad216226a91d79b45860af68c745bcec3cd7268a344963ac959aa468901324948c51eab796b450a1f2ad3142b5aa1ea8ece56e4b5e6d1488d12869b16e46857c951b64acc495114055a444d568b0d533d))
(k 8 13 0xc514ad13242529cab4969ead515af3688a72bcf364a443253658cff31855d0c64c1ce629c6ab4586a90f5569191ea57c75a24753510661c4488bd572324f91498eb446a95f0116e1ccc31433db453711a2888a6c4660e28ad12e6226a9cc15ab9948a4b463a2bcff4ee32f30d18884dc6c8cbcd11568d16ab0d523fc3463a2b5ea9b0a9688af628a9c1d72569aa7318a3d456abda241cad2dd728311d44462c644e88d8ebd5723d4b968bcc809062b511222f55c9111e65cbd4af15a54a15a2c39c8548f364a9c48880a6c88a02c354ab42a5f2c50f510a62abe72968af2221ff01a18ff2231d8da6c21636889aac354b467a79))))
(br 92
(k 8 16 0xf512a4fc6430d13468c344d3ed114213683a02689077ca64ad579ea25f173e62220e4c8d156abc8bc442b4d54abd6721372f16668c4c68868c4d1ad596a445fa260f543cfc8b2bde622c815444fa0e27de6a1345114c889a0471345116a899354ad08157a546a8b379c4d2227cd10f54453ef31114a90750d13445a2ad25a34622d53cc5468a22345364743eafc68c4c7a8f568a353209321e32f5026ca7197ad451109b57b455a344508d13e62228511a2cbc6893e45926bf1253cdeb1338a742fc798889f2cc9330d424443991657c1c564bf889112ea1de6136498accfd2b43c4483a2e3cc6b43abd5a41c3450e89cb424cf24a91d12b8d8f35943c45aaa9)
(br 104
(br 122
(k 7 12 0xab286850712fc61c86869d2728a84ecd65a4b47f25a8d428619e448aac4a97e9d38c1c4c83c87146ce53a284990999b84dcdd427909b0ee4b9c49ba36724ca76420e6852649c9329d96bcc558a19e4234f2ab9692d4c85466a96be44a91b394eb540958ece5223fd138a83cd328b1134cabe42226ab3565ab7)
(br 137
(k 7 13 0x17b5315e8715e5e9dc5953a1375793a9f4368a13a971024e8ca879684b90e3ba755b2f26e4d52e17a775684daf44bcb50b1b2862827754a32d509b2f53a292775484dcdc4a8ff42d243b92e4daf6422549a8873292a991299ba14d596bcc5e8d59689ba84bd2428da5e2566eaf0654c90a2a4ba6acb6a622a3565a9522a26c951f4f212f21abc7d42a84235566aaa408753578858da5a6aa44eeb7)
(k 8 12 0x26c43aa44d8b354c45071525093659a643c93621d52486a6ad0f243a6621a9cd4d06b7054c1cd615c419e66aa5d073c84da14d525295ab50e1525085e9c52af326e1cd522f4af48ab44b4ca2b4a123694a54ae8525a21d52d5acb0c2f8e6354992de5a2dc5bcb42a5aa15aa94ec4412a9d888a92de5af3438a1264ad4542665a9115a0794acdde67326e3892a21c790f32f484a156a753606aa1d524e8ab0f29f4ac4456a858604bcbea67d26e9b10eb326e95091275062443ca6c3c90ea99b84e9335330d2aad12a998954183ccdc831491753911e424e66e95a9add5f1d13a3c859987575784dd4c4192a256a6af5b85696e4aabc54cc390af4808b330e42858d9aa117290959e9592a66e2a6932109b2dc3597e4aa5e42a10b712a9790af5e6ff)))
(k 8 14 0x16ef91217ca64a909b10f194cacc0712dcf3214c8465ff012267a9fef94888710ec33fc438f93bc4c7954ab448536389525b8f94868a3e5191e61369d5bc85ea4851b2363cab4f31364987941addfe46c488f254ab4236778cbcc4d90646c9d13b0d3bade26a109d0f54cacc7f9863fd13488917aab5f23fd13254619197f91989a22ad54b542563a13d54a1c43a55fe1368ca1c77898af0938d91c47457d165e2f48ea4e36874c8712560e4342bd0e234912a4ef130a4a150eff7987126421de7131e6ff5f82e94cb3242990d63badc8396e0b748994929531b1218da149d4d842c6d072dc6b57c745b84d96f2179bfc429e64542ec844ec34ee1ac4e95e775bc4d422fcb30e2950a88f29b388b721543150f99e8f9899423cd662acf3272b74aa45eac9)))))))
(br 138
(br 99
(br 102
(k 8 14 0x2221e7251e62d693114a838c6cd50710d2955999c59a4632a90bb4c8539671b4884da44b77abe45251a548a92f54e24492a0e8d9222768f549c4131a99519dc1ce2a78c90748c41cb716e83c64d2b34a840acc256a30712a22d2224a98a4566b712af37ab242a69b02da369e4dace3e5e825592f50389029b648718caf64a09ba3f5345e629b17b1905348e325d9234dc6d3210238d442f52319136136b354cb63257a4e464a3a9957cc60e26c64a720489c57a57b2537432721c41c592bd192af4dccc99898af5324e55e8309d2a4b6348649f2917aacd6e15f4107b4e88d4fd5f31798459069d29c4e95e274af13a48902b3a89fc9c9e6418f90ca9559adc95a0e23c9508fb0ad566a916e3896d3da461ecbb41841922b723a7b32a6e22b9)
(br 130
(k 8 12 0x119186ad0ef908ff30caf9c846936af2f65254b0429dfe0f32de923ce62ff4a8c109f9a63298bfc8c8408d29b98abd5ac909b34992324ad54856abc4a94b1115ec19882bd2a255530704ab2666b708357ab4c17f9112368890aa5232ad10ac120e889822555aa961b4416661c663e5e8bd0ea41abd5a2632b3252d10624592bd2721cc949a28356abe0e2443092220ce2bd15a9cabcb35b81069d3894f5052319117312523fe3298abde63453107320cc398c7c54883262f346abd8211e3da444e92240b040eb6da283a92a5aacc41cbdd24d2c3a7aa41d5364196d3d89159841ccd2b79adc1ede62b54f91832a74950ca9161bbe22b9)
(br 144
(k 8 14 0x5e85abfc57c74619fe4e5437aa04276ff8c841d0dea9156be43fe322dc59bce1a1e6c34a853b0c3cdfe13b20cfd86b556aa48689b232af928ff23c8cbcd4e4745b9e6ff4a84c4a910e3497b199f93aff1434953a9b106a7a6ea189fa0e321d4b750cf3988f32620c28d2a56645e8679daca2a633f92abd5ac914313695c354e0529668232a6dea1e6f52bcc31ea23ca59d8b5618c95782d53ef538d0c7f9862868357a3415e8d61aa447d3750c30cb254a8725a08f94687fc953164a6c4451f61bbd5ac123e13661a767632464a0d5e136618c34ecec61906afa1834a54a908b34a3e9113945a94528c97fa1422d4af512a2acc999834a549ca4506af5b8248d2950b234a9457a6426caf0b2c3a19de9d15e2b485255862544ad063aa98892b14a61ce44d90650d5a47cd74119582d1)
(br 74
(br 104
(k 7 11 0x4443299307172839114ed5a2153b1731123a5ccb4f523247430ce5722a755474d2af5ba0c5487b888af1948356b0c4d907578b77a9fe2724895a64ceca0a7288c742ae22f59989b137119188ed0d3b1438e9fe4e676b72767f89dccd5f070d22be3a5cc450767)
(br 100
(k 7 11 0x42d642cc9b988b748c7420e732cea22a4a4a14215665b95a69a0834c6c2cd6e4da1456d2e622a75913647d6f3116e79c6522ff1412463e16e915eae42dd22122a1966b71fef3458a1966ad3ce7e28626d0aad1221c491a1966b71533994b4189159c1ea2f5)
(k 8 15 0x57ad4488ad61a22a91ea2dc9f1ea7b0ad43d663220e56cecbd16e2468356abc2d48d56bd42b6765e8ad578b714741ab5eb19a881855abd0a7bcd6e26e91a769fa66a5a0d5aaf09b2355a798f352d6ef5272568f310ead9d8a7a457a106ad166f35784888330ab4f37ac66822b44cc835b9e66115a9123e57922b30af79841ce56e17a832d53218641c7cbd106af56d2e623bc779533f27f6708320936106ad26d2225d53550b72a566245864b8b741cb42ec9b99a462a422d0ea7bbde60dab741825cf69b0f6a93bd8651136778b320cf35b8b330cf30f53dd9d3a2b459add226513e3d986102f5a882b50e6954931474c377ad622b9)))
(k 8 13 0xa932454919133312a4f564acc4ecff23a5ac45524447fa767aa0461a3aa90af50d0646d6620cef61a45f254492d04599e626c83a1cc592ad286778ef489522228323688acd3250c2768683141445522f52220d3ac356827537330919695e830c248952b35b829f2b778ad54c449fabc2451a3896ef579ae41069d2968630d521527b23e8899c2762257d0d5a2ec83152c315252acdaa1933312283106294ca64acd6ed105990677a4aff30d5a4c8b30e24fc47d22c32be322bcc325c511deb588ab55221a12554bfce27aacc988ff3d4e2ad648f927e7cbd4bd1ea1d48c9f49930d443883a95a692bc71548579f4a530d04568a517a9930cc4599862b55e2dcad5ea441e6ef23ab7528752b465488a51d5522b4a19c459986ef0752995aa95ac457359)))))
(br 93
(br 104
(br 137
(k 8 14 0x137133a393a9ba841fe6eaf0873c85748af44dcfe33827c9b2b8283493a91cfe0ff49156a93bcdc1567799d1e86c125a4b4ce1e47ccfc3b9820ee7f3ca8e9fd2448cb686d50f25852215a93085649269fa189abfcc18794983ccd45c8ae34d46a737252244799aa87473f9478cb2c1b5324a5221a457982b1d041e44b52691328af245571d54c1dcab99d1cefa19290937fd2c4b66e5246951cee77cce9a2a496a45aab70cb9f85e92696bbe9e2beef12d77d3d6e129b09dc246325b8a12549f264fecba38915a5314b66f1b)
(br 144
(k 8 13 0x2bc57d0c0d21a53654cdd5e15dfe2733761850aa42be6e790bcadb373cce63b571374d9375485691f37618274795684baae7947cde3a2844e9c48ba6deb111ea264ad1417a9867fa14fe264ad13a6f0d24caf5360ad9ba3aaf14105f3ac7469abbfc3b8779bb0d523fc445579bb0ddec10a19df372af1748850e6e7f5789b9fdea233570999a9df3745dfecb11d0ff475260658eabc30526ffa9d5c7f95e7a831c768654d8e6e1ea54dfe6915ea98ad25483b1c762e0cb21c9b15632abe6f1d0f22151612234a15820a69520d5e5ebfe66b7)
(br 130
(k 7 12 0x304ad26cb70c115a739baa4658a98891132cfa26f4156ae42a5499f9119b8a983b0c13661a84951963aae622196b926ec3568b716e8ba6e2a2c32be0ead4883cc4441d92af0ef88a0ec342881196ad136850ef3aae58331056c66364d43f96e54cdc5256e54cce0e4a5822b41e6ae950fa34a8596ff)
(br 95
(k 7 10 0x3544e952355371d2ae29357918a90a1abbbe6655c49a75aa13a509533383877a4d2365bfc20eab4a93251c734e8fe45c8bb0536f520e0e29d3548b87f83b0526287077a845e8a26cff4348c549373388824e2e08731d5e464d519126ef99a7596b9)
(br 165
(k 8 13 0x1724ed0ca9286ad0659b89d2e4a933b5415b1d9b9aa117337fadc5986aa466a5b86acc51da1a66cb1320ada0a4431a75723fcb964857a448ca7507071415687f22e6365832c929d0696596e9198824d5c50d965b9b4a916e20e8ba6e6365a463a41ccb0699baddea24c3d51d9c9b48d996399074189cc74852a5267f1963990732d06911395b94183ccdfe12f1b0caad61a5445e6a9988bc466e282a99a49f9889310e34ab424ceac11de2bc8a3493ecb2664999632c1d6222cf07a0a4e9ed55c8569835726f432dc2769218c57a4c739b8ad1c57307136398712e4af26d271b22216e83a1c5ba2e9ba4b563a1727f26dea45d37067a99cc5b996839aa831175b996839394c636930abbbcce1ab6d2af311ab495ba0f337f820ccead0675cb04d508f3708e2f8ee2a2779bc6d8679)
(k 6 10 0x20eab95ead07f9ab2c25255d0d6e4cc914e596244b9839494e4a9a6f3526eaf1d1339481e53a3fd0d962c7371223fca56ef51539ca6e9f848b2e46ff))))))
(br 92
(br 136
(k 8 11 0x52cbf079116b55f99b1715a5f99af912a6684ac74a7a7cc39588714330e5699d1df23d46692b4f20a3559b632bc4a94f5f8f93559b518b9fc668cd254368f24bd1c0da994a93f0795896c6d337c866a04354f2354f9669fc8299a4aa444a8d5669b62e9b17e20b2b266bfa3899be42fd5a2cd1f2b159568f35fcfd0e4acad4166e05ad2e3b2b8389b24c95414bf8baa4399e6618b30fe9593656d2d2a26cad09b98c5c61cae0a131a1c5d7eef)
(br 96
(k 7 13 0x30c83afc41e630507f5f99a2ba32e62bf262cd41686414bf4f9050febf0934db3503171023f9330c7572847fb2d1a1e48d15e8189c34838ce45e0a5f83fcdd0717f1794aa444d3199861d5cb62a43cd7e89d250d17e22ebf29f571164bbce9245d49187572c83eafe1b315094f2b50509f22e66bf65bbc7a92e4ac7a996498e717113a38933d62e7f25a24e57575f91b1ea49cac4bccd9af9)
(br 152
(k 7 13 0x4e52512a2ccef2da6440b5417f3f53cef4b85fc3466acc334ceefab866a6466b54ad9b866a64ad8b87908d8ba5699afc45eaf0511d9589f9ad2e0e9324a16327d7e2cd9a71838ab99c0bfab9c5de9741de641c8b8f377b3532a1091335322555aaf20e5f82851abf8689b95c8d11b174a841ce2792453e12a255059ac1c4392b195984ac641d6ae27e8e8bafddecb)
(br 80
(k 7 11 0x89c347cd84336ae4bc64a389d28e8b9b57e1fca94a99b2511aa1aa27c89fc4e32668b0a331333477a3266a5e36990ef1ea8b1234ce33573388cbbd2ef301e4cf472c33717f1729e5fbbe5253ca1c4c9296abf7c8ef246ff25c0fe6d0679aa7cb389d1e32cb26a5f87f2a3250fe99414319e62a666bf948254cda7cd499c363307)
(k 8 15 0xa91ea3d4a93be728f13a7c9decb050d2b337c9de10f5711a43abd52ad3544391741cf95f8a922cef2af513c86abe59a117368bf8391379a7cf97a822d3f46d3946a7ca517e9d13e779e44653e21d664cdde235f36113e2fd3a10e5fa269f0f94397e99368ef2cd6b51659c4669252d932465aa2a28f35489aa47c8ad828f3898d54b48bcfd7e1e67fd2c8ba0ebf1e713a8ad48b8d57cb35260f966a64ad57a0441d323e5aa1f2991078c84c95a877cd5d264653545cf922e7cab55e3cc56a0f2b45c56be5ea23287113b095a27c958389f8ccd51712aef0a7a331b28e24e7f1343be59691)))))
(br 96
(br 86
(k 7 10 0x12144c11aaf8ba0444d210d3294daf4999534cccb9ca520975eca62644d5720a90cdd86ef1fe7a8ff287179097e0bd77a5c48a674789be424a8f28447af482a4dfe2f62626e932ae55d119b9fd8644c55d214692149cdd5ea9)
(br 80
(k 8 14 0x1492ba33693431295254a7a936618f52bc5254a4895f4326e2e9f08d27d362347f25215e8d649de270d19a1de26334972743d53164a453641425291a9c4d6ebd0294b23fc8f5ecc6b213616dabccdfebf22e9bb34a1c4e9241499afc999e69b13379bfc9bb0c51cee11b3ea6ca39dd7b1394bbc2fdfe579860af4690a3489b1fcfb2989aa47f9ea26d7e3bd4727ea389b3d4fe1dd23250afb093657cee2449b779437acce26f9226294cd2bcc315257e66ff3bc9895e618f330dde77ab89b0ff9989fbce26ef4b831ccc89bbd6e3bcc309b4589b5e9de5111a4d8bd5ba4c94834c752915ec93b88ea2c9f09ebd4d9eb430b757986a99b93123a669ea9295313641d8e63513bc1928d1366927d1d988f97ad0e2f21)
(k 7 11 0x2dd133348989966c942f6270d0bd28e99be626192bd2668bbe59a48d330d29c932294f3370ca3cc5e42f50ff13e294ef138688993745e43437a94f3fddecb1960ab2c90257235de132ef1574cdfea90c91417faa50a3e526719288397cef0ef2a4fb1309755d362a4faff0a90be899de59429263bd96a58688b1369f09b4ebe5eabf)))
(br 100
(k 8 13 0x15e994347f8f389848af59a7111da488ba6e622369b1e6cd49879c4c8cbfc8ca0e79b357a951e63cd074983fe0f3113f898717fc950abf13126f214a88cacc3690a9f2d4e2243318e84851b192329d16a3f90720eab9a45a93a878c8875ba55fe2649093e9d5781dd0798a542369fd1e26484f920e957fc6522cb08d1968693e5e9669916a5b89b28a56623e49f0792153ecb0953e50a3ca6ce245c334e2bd3e48391379acc3e626cb20e799963e52b45d6e9548bd44fe324e8b73cd0754899a52f32dc857a8a2a424deae3cd168da1416f494c4ba4288bcc499a62bf44e4a9d4d84ca3441adc92aa4262779285d409069d16e828b716f31496428557827d2a8520e5b9971916e89bd45b9fe908b789c952219c9089b5ea2e8f11798a331b0ce3bbcc46d1a8cc1d9aa1)
(br 124
(k 8 14 0xad2845699611b8cb2d231312a08d9a50248a4d5a056a1e32916589fb2c255138cc6d42ff14251d5746d1356b0c45d196596e88889ab4b7226cb489191434aa26b750bd42849092946d22ad618256668c89592a442452aa113392c85fe2529104ea8666b716e3fd3f8cb2c28f19489421c451e329113648a86671b0a93889b274a95084fd1ba0ab42dd363ba84a58cb9fc65232589826d432513699045e87293fd22ad07fc6522cb22695addeabd11b32c65ab4bf7f8549c456a049189b5426446d2ab7356322ddeacd)
(k 8 13 0x2544f8714a96ef5136bd0694752acd14a2fc9ba5427ce250e2e27e6f212ddea11f376189b09b4fbd44e847cdddec35e92b4851713790a2e7f26e618f222e574ca6d9a2434f2449b3d41e55a83b0c0da48c6ea641d86ff03cab4f31231b3b91b4b91b4cd6f1320e8d9ea28ecb3ccb746e261a41a67e4b425cb3314d637537f986b511e0e2bd3bc5e9de998da0ecd8ca8410e83d655a17e43c8c24b572d4915692a2d5072a6b750c6dfe11b508a110ead5ed1c56b5477ade261e6951865ba843fde65baf47f98624a6930d7a11a34bfc2be6ec3476aead908484ef56c745092556b0e22a9))))))
(br 102
(br 87
(k 7 12 0x79a645e9f2c11022062e7cb24485322a582a70f3548f364acc2a5822cc45a6490952c1648c91ff211fe1de7e20692a979a846484da067222e9b23aa988841e62889fc9b2f4f94c826592bd19288be498a23175b87f2041fd3f9caa41368d8ebe582137311315b967494d4050d86225354cfde6b9)
(br 141
(br 92
(k 8 13 0xbd11749935136ef8fce44c8499422d5ab355985aa2c245169b0ceb323a938b8355371f11726e5626e3a25de6a105326d328ea4dde0914dd0426d32839ed7b310ce4b96e4e4911233f29e6acad5251d2b3245ba443563e5099d6629cb719c3d859c7c935b9329177825e9f2b0e626516c929a2de821cd4f3da457b1905eadc6a92e9b12d474b5b0aa6564ac355229b8bc4446566222734d830666971262cc93b0a2267126b0a22b595838d84c14463a1c5924444991f2f4b324e56156c1328bd12f1f4dd545049229f1f2f4e24cc6522f9)
(k 7 11 0x3bcbd53b042454e2a4b3039d0536bd64c942442d526083a44e2b326d7b3164a54282951332d4b38f97a715484dadc618b730df2a725a5063e2669ad5cb70e3477cacd2224c22cb538af44985a9c429e674aa457ab364c647797a2f49b8885e9664ad3545c9b45cc592186bd2cc2cc33922c32e897a789326429d66d530d6b2b17a598a745b2632a1))
(br 75
(k 8 14 0x79a564a09fbcd7f258885fadcd58caa48c89b2ddeaf90ff1419f8bf7fc95e618691a3c54b563226c6a89fb55864fc9d79aa622a11de2a4bf136ef928b77a8bd07b959e6ef2928e9e6a950b044e5fe1829ca45361820f69b88c5cef1835339891306264e52b1f254c752616ebd1aa18e22f94186d2d4889826a9272b126910bd35632839f8d51dec11de6a983570ef6a982889ec8c8f96a8a93bd8207b18e56a988a3c17a9b48848a22bd41ade664444456e4daf42665fcfc9d96d3da3b2b88aa424d1f256399375798bbde6b9)
(br 69
(k 8 14 0x1520a947acd932511e7784e567473bd6e2460e6ac6459bd47c919485115488f9fe2f68e2f662b764a5417a9b1aaa4aa622484a1d24a90f3a4bbd823563223cf330592a10f32728f4d888a6477b5477bcd0e2622b2a988cad35839614647ca931129254d7a77cc488a569a89b24ddf395bae43fc2851f21549195c890afc0e2952f522164fe46642254a154a3d92172b30b558d421ecf95cd0c1ed42928bf0b53dcad72a98882cd531915209d96656b58ca842fc50c668e4667213b49be49dcc42d5531195ae5aa494a91de54a9c3beb20b32ba4859548a950d92a10737c891a9dde0cf2b54ae5821fea10ef43ae45489d99c875c895284f52e4ff64acde73f)
(k 7 11 0x232a1222b52dc5ba22b90c13ba2241cd53cc8389d92b2432692c1508c144572a913f1ec8f354a3b04b75cbe41e6a15f89b5c83ba6d82ef1196482caa47b889192a44451eb93260e232a92624fe22b91318ea85aa2a4c9049a453a96ae56eb3)))))
(br 87
(br 144
(k 8 13 0x11a7729c4f891a894e0a2851948e9e645d3e794dbd4798a51949b0cb4889fd0d9279a351619619657a1cdd170cb50e6e10655d0e2e8d26e8ba6d3e1578eaad52a110216352d962d4794a4c9a1cdd174f83cc343266e8f86565a7c4dd1741a051a29c64af479a86771439ba7c94939324794a687174d861cdd13284399032526e89c3552ad085284772723cab66e16341d0e2e27c27cf3392f4ad4d8294ef390a13ac7424e6ead54889a6d394749ca0d6ed1)
(k 7 12 0x54a844097a548c320df2ad136f50838bae4569525b81d5fe9b972a92dcb6488b930c5ca0cfed115a26c649dc2848d26e6e9f13394aa61a1ea9b13364952ad5e8a12b4cb25c54a9c4d99613eb92a2ad8dcdc50972b77c8914cd1d25c3b879285514f8910eead17a9f4d89f2b553370ab999293e522b768c4c54494992bd26e89aa55a272811393a95aa95c8ad26e9b2dc27c9b56ae45c8a2cdcb956aa5a305))
(br 141
(k 7 12 0x1f2ff17a7cb0ca11425e8cb28439a6ddf3112e8396e2c9028b8619fd523cddeb913626ce63fcb94987725d86d10a9152c35690745c4449596d33aaaa57213754b0c2a4b7444ea11e499d55ab968c1456972688ae434d117a65be66e15abd4344dbe48fa5aef53855b44f91a27ccdcb73f85c93615b4f94bbc779524766251cef94b442b57a4dd9624a911df338fbe52f13)
(br 75
(br 153
(k 7 10 0x1268697eb9172899fe355365e97ed10ad2fdfe898a1222bf5c8a4bfc5fae5e620c5ea6cbf0bf54ae43197a5fb456f7b0ad26d52434568fa6ab4444539155a2b707d6893944572a93c85ca2c45aa44754a3d8a979a6d7f6d09b1f2ad7fa2632c9b44c4d9a21427b56bfc235363ccd23cd4265ae4f20f37f9f4a50f35089f3cd96b90a179a6d7eef)
(k 8 14 0xad1e632d7eb9186828b95f84f9f268b2cf3899fc3ccd12b5fe1e6bf5c8509a32161850bce26a920a5faa6798a9a470517ef35c85c9a256c14f37f87ca0c50972f389bbc52461ce5a22b448a427b7c8d132cf313e7c9135e8b944ccb68a447a8bf5cad47f9ea618a122ead4d89bc4cc3659e721a888e95a9b15a292ff0f31d689727301e63ad12b5fe5ca4d1307d475425c87d1e5a2c31863e95a5cbcd5220c20d137c97a9b152bf15244df2b91360faff2e526898d541b456e0344ad5cb2ea6730f24da0cf31f2a996e3d9294c52d79c4ddf4b))
(k 8 14 0x1a2b70b93fda2930813b8a983a6c0689ddfe930f5294eeab0f277a6eae15aa53d449bfc3d4a53ca6e6e5bc84524a094113655d7df2f532e6e3d4ab050d0cee9b0b92ad3ecba387710624cab3bb456f131de5489b2a4ef56844656a93bd72136ad156499364fa942b53652aa4659264f936b968c147a972294f53b8a38e2a526c4dae5524e4a92e45c94a671ea528935c9d5a277afc658a19e7054ed42415a208d3be6268c145493e50d4e247631cd3b33afd7227ca10a59097e7f7a8d10d19c9920eea179c8479879bbd7268c15fe1fe3be62a13d4b90a93b86aa6d6ed10f53fcef5084e5fea92dcef68864af414a79aea62779dc1e5a2b74dc842f4ef4d8ef32c9b3fda22a498bbc989295053152b4573051523bca93e9367a8a38d17fd0c9c8a116e8ea91feef1a2235524fc1c2a4d19ca1ab75cafe668b)))))))
(br 141
(br 102
(br 92
(br 136
(k 8 13 0x3da6c3d85e9ed374f0f71913659c7c2d4a783dcde8b015486516631cf74f628489333dd74bd20a24d6a16b0124411c655a99cf66aacc3db1e333f07b5a8632ccc74b462ad69e14f48adc4bb14ca0db012ec5b5aa9120216f450e6d548994978c72466ea7cb5362665aacc91404264915aaee32f920214580aa4b7091498b33db169e1030131c4e6026d12a8298a6aa4537170a949893799665d92e174b323af32d89ca2cbb0ce32942b318af336833acc5bbcc2f69e9796d3dc1449b544bb15221319f8f29c976870a6b1a9e3cc4768e631195b68e2469e7b4da5e661ec4d85313679194f73309d3dacc62bcd8e18e59c649c93396a3aa91265994e4b8f309533a4cb343b156b2b)
(br 140
(k 8 14 0x9799c7c4ba845b8a9d5cce930499c4ea2a71f284934881ec8750a44d59f8ff47c5a9aaa10ce9395aa45a9562453626c554e24ca2e6624501398690c64596e5a3fc265231f16e2a4245328bbb8672a463a79357fd5d264055ef9266032539354c6b799a6e3e26cbb50891067539016a932b513520864a553299d5d26ef0ce0e62da3c80b54b70da5a92298891a799e3e4c45a99c5aaec5ac042dcb6919682d4ced55089ab255eb30e216667958490719ae044ce4b516487325cb70ff26e4a6d8088741c971164d966b748af418e3e225235e8c9578bd11e388af3db245e96e3dc05365d88d202690d32d2bd66c7)
(br 128
(k 8 14 0xf33548e88b1b54257c5c9694557be4479aab3125ab96a11733a4e9e2f433a4d122d4ab2cc5aa4e56638438ce4b95724b4557cfc4391d4bcac57b1de60759689392d5c9fa2e538af4bd1582a9033cad525792b5998e12ea93e582c508f35566474c1968b35e8d53cc5d99542139209618ead4438549671d338b54bbcc55e3ad549bbc798972bc5496d265984495e8b2cc1e72b2d95ea9a2859c7c599527ca4cbd488b363adc5790259859a85de7c8a90c1328816abbc57a5af917a174c1355df572d811ea12f62f251de57ce4da2dca118a8e9de305f32d16e4b8a0b55de7cc7c8291792af5222f41e4c6b71ed8e9b)
(k 8 11 0x18f2513f45d829693f8f831d368106d8bb055f391075e98e17b0709ba298eaf8b832a4c31ad416a938ba5445d2620e675089a9ec9b57acc255650e24cd5d262d4d550bbc57b1e3b310d5a082cccf2b326c226d2b2ecc94985bb255e2ab5115738d84aab0426c8d60abe3a13691193070b71c63a2d5329312224592bd132176994d8c95babe621aa26d33510b72e824ddeb526d32082448ca936aa44998af3a8cac104da4d325786aa6c35522b783cc65af9))))
(br 80
(br 140
(k 7 14 0x135494ce8f61af44fd3533acc448a75a85a8bd4dccc9308f1652ac34b8b52ac2eeaba3c995e8a73bc54b556a93053ad5aab305ab555217f5a9c57ac333cac315525e96a12e45af4498bd61ad51e2ccb56ac0453893152ab2ccce57b240cebd47a0e20e95a7877a656abb)
(k 8 13 0xbd3bc958ef3151226cef315324ad1d10e338ff26cc32bd2ef354c842f4c33387745d7622e994d91711d90a658a1e73f04bcdca7b0cac4ad8a6a8d547461a3a9715995a3a675acf553110bb2d45a97717484bd12a59a3412e8f5ea6c4aa42c51365d8d5498b5136242a79a4eebb7988959bbeb2254c5514b515e1219fabcee18a929dd2b15e49d3cce30c812d52ef31fe4d86d8288ea4d6a8f08d5788b538c54bb055301053aaeef9285dbbc215769517a0812f537518b82462e9b77c96622349b176ef04aaec42acd1a4d9533d25645d362cc4dabd1208559a34a926e9b176efb2c964222ebb2f445d765788559a3415f458b80ae656087995cba8b1668590a6c4f4cea909b5994e3384d95c675dbbe02c9))
(br 98
(k 8 13 0x48a64272933d889ac32d8ec8419d6a2acb58b8ab116b59083dad48eaad8e27b392c31d1479ec5c48cc344e7a466733f1564988ca545aa9cf629eab0ab2cec2b530ce32b256f354c44579de16d522049fa56a98882ac8d45a645595f3922e474ee0c649cad1d4baa642c116a5385ace519598639671908b26d2a3cc93779662cc3ca6d8f395b939484ef608b518c5aa8b172caa2cfc2d98e24c95a1d6af311645c771e5264852ec154c044663e2ce2244672465110c661890a647129cc1498c388a5c8f91923321498992a4b58899e5615653d842a6c22664260a4c90982af0ca5ac463a08fc84b1a9f395584dc4c935788d59a14639395aaa41cc935395e5583ca4d520eeaf46b0602f9)
(br 89
(br 100
(k 8 12 0x12124325091485360f938c1d2b3116e16d2131d3701042a264219e62928a7177372de024948ecc498a9f1916a3e50e4dc06ae9313f26d0a4787fa025b1fe571224a8dd6e12a1f2914d86343adc40536850698ca028f63841e6292a32910b780a0e1274f8ca548088753e3283aa4cf1f05bc851206319d233116b0148413c5719d222a2b548419d6e83a469a4864b194a88092a16ce28b1cc4ce622564248602850c65b931255190e63d8e3252ba4536bd07b202854d91940552af)
(k 8 13 0x778ab484955b842b1c8d4dce42b288ad51e5bc644688b31d6e0a296a54a52342f51e24daa10ea723eff9cad5de55cbd22c9131c899aab52be32890468855aaed2a8085ace43bd6a7511d7799c95c64428854a91a3bd6b01448652140bab732d55351de5556e3bd6a89222428853296a9510a468ef5ac044a9110ba38d54ca2229517a88a3d6b1948be45291a4756a4e52a4ac910c757bce4a7c8578ce512d6224448f95e8887b504cf392422d8a75a92d4458e30c38a22b533cac28f3328f07968718f8b731c1a52ab588a46323fc5aaae671222d87b19d6a3fd8e09a752d63b2d0ce23455a2c5396ca9a82558f95a99cc74785599cc75bc7c8ea8a45cda2558e2449fd144ab1d564f44d2556b1108d3dabe02a9))
(br 83
(br 128
(k 8 13 0x464953bc4295649be455b1c47d11459213e526b718e12b19136d57cb0c3bd6a5e8b70b7b19febd318bd4d8214d5778857cad4af1217caf5263e44baf48cb1d86891361a48990850d8609b3199642895e8529124297a73778d525a650b69687332a15f2c11368995e1c46098cb715e3998e9b5e8b516ab717ac149b240b616cbd5aa3cc617ab53987b31d362dc2da42c103a96d825e945649c49095e2728899d6a95498c71214bb0586a9)
(k 8 12 0x1d4b52724ca5461a5630d232508ec84c74a8911872131cb554c44909212f4ef989390ef48c864ac118e1cd2a2d4bd17a18d6a7344c578af2d63a930e24db0d12445131cc5ba4c41ce22148fb5536c348be44a95e2f477a4c0cf1349a564244c7c916484104ceb54aa4caf0c73885ba2642bd98913152af28aa089b1cc4d55f50cc68990af4a28ef2a5220e7132268990a4e4ac90bd2d45aa4cc3958bd484c74c91116a49987390b57f890bfcb5499872b5487c8f988a3c1fe8b26df2898a916af949adc31b1c6383998f1f4451ec34888b26c1045116a369c516bd132af121244b51b41ce5e99bb8998992157a4d9319))
(k 7 10 0x2f43cd0122e43b24908997c88cd5d923ce026749ad42a4c918c3fe02f3458f9404c9202324da226c9909214056a6749adc5e9265289d2dc24cbd5a8b78ca65f22f4aba42485195a94f44d6e9364aec17725608a9126b72f59212689addf212264adc49aec31d9213549592b748af6320a5608bd63aa432489a291f2f48fa5af948830af4195f2913258e17a891414297ac97989149ade029b))))))
(br 96
(br 137
(br 75
(k 8 13 0x94af4d128a92be45095a4dc1373388d1e1a48450ca57a26ecb26c65937011363296ab91119b96aad7c896c15a35103e94a6b26d7a29e9b98c0ea5dd14d75368adc52a0a4fe4a14b114b4fe344404ad9b84455a80cdcb6af2222c32f4dda2285f31da28d1105296230d3e4869f25d99856a7f110eb1f494a590aa40854fc461a2028eaa4113119b8931ce3e9f9089326c475264d9e497a8e9f9ada213e6515ed1093578faad0ada991131a6df2c524a24af9177295e87cc9452d4548ca4569e7218f9294849f1a25caec4cbce5a514a516a9931622ef)
(br 91
(k 6 8 0x5caa4f90a11dd56284829aa7749b442e4d1499361e70d3e426e02d13babc1f61a2a447af4909f2869dcef508d53bc4d922579dda2bb)
(k 8 13 0x4daf4284a926e230d1962857628536f91454cd56137113f84dc4576d10a2c445ac3488be572054a7e230d0892a53f2110127d36f962826cab2ee22969fc315264dabc5783c8cb112a32d3fa7da22b4c509b3153e27d970d0c94daf41cd56186659fc734f84f0e69f4d87f26d76d10cb1cd560854fc44bd4d842a6c4f89f4db155ef92b82ed4215e5ed655b210af2ed42265970d08d499561e53612655937113f88520a9b578a1142b49e576d10b5568ad15acb3f8ad1968d10a9b57be48888d5781e68b114b5a22bc57a14a2c14d550aa4ef371451b4b55e81e53f0d192bd101429aa92be5362429f15a27d36f9629053144461a7ca7f452025691f62c84a2b255215a798496be9b64d14b50ab929f23ce431f1564f889315e72d1295dd2f569e7117792f192bd3e47cb145165e9b90115ac99faa55ea7)))
(br 130
(br 127
(k 7 11 0x958c35e8ad1e6c50f34fd5e96ae58f291526399631c5798ea956943204a909b57b1d73390af32e720b67729ca7a4b17272a2cad5250d3f187294b57a2b4c5272918bd61a6d8f01136224c91424495aa94e64a07750a349ca6c79adca29425155aa9808202794db1c95aa58b210be2a4e25c8b995856a034f47c6396f2b908a12f44998625de71f32e52d1)
(br 97
(k 7 15 0x971fc53850937379295b210d2449724e4ef0d0974daf4ac823d5a5593e26d761dd2d444cb3f87757d64b99b92e13e5da360ed1159569294e494b44b94684855a4dda25cd64529223cc0536c715e4acfe2b4d128b010ad346b20bb689b456abe8b373b92e2b4b90da2b55f455384b5572be82d1838d111ab907726ca74950a46ab58ea9)
(k 8 12 0xcb0a9649970d15265c0480a4286864c350154a844f98e32d17434c7469170c780c850d4d8b2c3479926a70e64993f79c0552ad0e64982f53e5d95b3709342c05365b83a97656cdc3992f49c0552d120e4d91115e888af80a2c88a062e2dc9b638cb1434dc440d2a54d9122bc8b46c061a41caf0e62fa347993e5688b46a6c5291ab768849cac9d1d4ad0971d5a24360e7307568a0e6397c978bb3493e4e95a9b0bb83845b44ea1d55aaf5489cc5c0a6af1ce2e4ba7c8b91741cb73f888c356d3152e5053926f3f45d5ea90be1fc24d52af3a8972bd6ed10b74db1e9eb9)))
(br 144
(br 97
(k 7 11 0x799b98e295a22b4b5659fc5095a09e529dc97688ad63a344b89715ac74dc4b8f2a74294a3fe4a9b12e26d8e2148f9d4ee5288e84de8a92a355e7717a8f95e4db1d5a21442abc97508a10ad278af508f3454954ea9)
(br 127
(k 8 13 0x32c79bbc4d97a48cb2bcddea10c73e4a74d850d15525153377ab4568692a4b7539424e4194d264cc5362b4cb4b51d2bc29dde735a850a65392a450936569e54a29c50996568a14b51f4dd4c45850ab5529311f538c723ea956bce8b0129e3ce6212e5ba4c5bbce3e2653923ea952b442ec39aa6a60a12b55353498cb26c730bb5095f56a4c9f2512e579964ac80cb5234cd3625c8fa9ce61f29716e8b8971ccef1d25a3e4b2aa67f014ad26c5)
(br 87
(k 8 14 0x31d372231708b27e6e538d18b97715a1e5a317a18d122eada99cc2eca9344ad3149c9766492e9b9b94e50c5698b1765c8c5b93627cb745c4dc058a13e69224a9324235529745d5a325012b4808c956aa456b154e9321a5491f56bcc11a405376591853a4c469372315a25d3653bce5e2b44297656839d0d968d0ca29ca1c050a50e4a9b2de2f310a726e0222c4f4eaa932d124dc4693654a2e533cd422349b26e9f0854db1c1de6e5398e29c1ece69192737a2aa55a20275295a21d4731a25d12691a6e6b0a626c45cdce64dca714f17499e58b1d)
(k 8 13 0x19739079a5cbb77a645b89713ebb7785f1de735387128596569e4529de0f2a50bb49832499a8a160277d964624c4ca8b0108b3992f1f1260f2a52b222cd2648654ca1603659782ed7a4e4c92cb010ae3faed0a52a662e9b12d10aa132e022852d32da231d5a4f4cb284ad5a8b728439a9c4b83ca9ce69313ecb628569cc49d3c265421cd5a62953370e25095a284a78e693629e54a2b511111568a7868c94b60224679cdc284f99bab43c952649f248cf350c0427a7331cf2a7b2a14638a14b90d2b4a13ca9406342b1c973d8469425d3b8c70892a64697358459f3373982ca48e02779b92d539cc80a5ac73cb15371d))))
(br 151
(br 97
(k 5 7 0x6d4441b65651602a9202bd15e1e4ee4bb44468d5515430d)
(br 142
(k 7 13 0x1e61374549a22a9080a8536202a9398b72bac5172628b4aa27980aa52717025cd29355c5b885295525b16ac9b48b72645a4f2a53545bad6623145085b3caa45749192631da54224c5b3ca6e2232c5b94a5a98aaf9cc34659422d572126b55682e6a186a153655c7162be46a98a5b8d55c838a5d4a0d53cc449bcb49ba85364dc9ba4d5ed1)
(k 8 12 0x53a4c568f99bc449b95a4dd7626d9279c347c8c91e61a435e7010c64ac5f498e645d0d247375785bb463e24c48e6eaac443e527010f21e48d578bb405421e4a149c35362a4d115f0d7989712ebb0977c89b868af8b9cc2dda22dc6b7c8b7868c518a798ba4cf3a7ae45b89977865bbcf2126b7126399e6995c880a4679bbc48e22d107996cca5154210b0164af43291a50972404f33c8bd6485e9cc80c8c930ee4bbccb61e4c91e6a13fc35361370d080a6e1b2309b869a29309b86bcd5f31)))
(br 158
(k 8 12 0x17a7114eb73bc09383c354e2660277a6c197179484d96e5496c5b8bb2b4569429f54cde224fd178090132c8d14e80a6cb798abc1b58e545391426d8b84dcac538af2960317548c5272a72228085a50b5718f1153a6c2d5426289353abe1a2844ddaa9b26e3a98aaf68c743f8ad6397a4a450c4463c05523543a9ab0168b0c778abbbd36176bd13665c360e15abd31cd126291c355e2bc3689b54cacd1137b48a79c8aba9c88a73374d93932449a733757c363a6b)
(k 8 13 0x4ac639def37f8196ef3e5fec50c3638cb8bae6ab290f9618b6b0da20af8baa21a2933cd6e1cc4fbcddf55073778c395db573112221c5f22daa912717186c75c8c72a449be58a26e752229cb54508a94989357b15a31d22e45c79b1c0e6a725dde15f438b857bcd8f455c8ef2a449be459552688d126cad7cce44a553778a126df32d7f91718af94b4498d15c687370a7458d54d9e612e53bfd272b8e87f2a45495a2a54e4db1c3a8771d68a6ab4465942568d54dbe5870120e26cf330d8e5e8b7515a2196a554cb1aa67307352bcddf31))))))
(br 144
(br 97
(k 7 9 0x1011f2bd11f5a880ad5f2ad10a22337798895391113f1f14e3caf55aa90af4e8a952891444404f254c7d5a2347115ea90a9abdb4828ad3c8411e4af54cdd0a2a52d11d54c44077af9e55a1d45f1dd531f01bc75549dc7f56abd2ad1)
(k 8 12 0x2ccbd3448b89996a3e215920caf9092be50ac95ea6c548872cc9b8089107954a6d8a2b418d23246b34dc05920a9265df010b34c84da6552c518a52936d196856aa44a95aef09b295522cd22c504aaa448d2a794db46231d064b449926ead4d88e88555aa412aa94c864a6d0ad1080a1592152753e4f2ad299e611980ad442b44235195a880a6d0ac923a468d128aad64aa566af1765384aa32a9043aa50a0f6874cc05665e91f26c79a9c5495e3bc4c9124dc044d8698fa550ab3648f91254db244cd361f29109b64a1410eb531aa5671f1363e4c92a566af03aaa442b2499be536bd568a91334ac91c755280a6c202f94288ea141348543ad552b36282faec91a029b0d2469924f602b3056953334d8711ec7755828a143b85f3daa50159c7c26d2a22c9b9190159abda2ff))
(br 130
(k 8 11 0x325011220c94295a9b122b354b44919e6598ad232b32f4c50ad919e60f6b559aa6022a45e952f31521370142acc28b0154a72ad648712530106311ab38f89557aa5a2ff17a0a73892b1117b0120288ab55247d2d095578858f885256225465aa968b0c599865e8f357894d3e2218719404af4456a15aa92bc5e854accc38fca45495f011222456e1a226ebe57cdca783aa6d4f86ccd5311a289b30c314f62a5874f0a653de605f4893a549ed66af9c8222a9a7b148f0a959ade5ab9)
(br 158
(k 8 12 0x474c515e3be3ab5061c45223fc915e8b310e48c745d95a53966ff166af2322bd5ac35ac047f95e14e10aff59c7cbd166af488568875994eff166af5ab2461854d3662986793255e2331f0795690a2ccc39cabd222543c90142abc4ab0e5ad102b49f9bb4622808c95982d567012024dcb368abc4484aaad8a6884db44f22cd6a14f4dc8cb377c463a1a2559372315a29d928091f6898c5a8af8091f2bd92325014aacdfe15ead1515692b11404569aa4292d0bf1109b9bd5aaf4ab4586a9)
(br 165
(k 8 11 0x29cbb294ff111b19fe5dae45ca1c2e4ca2f592a985ccb5111318f9012e65b533ca6c2b50e2b4a77f8b510ea913a54af5720f2c55782f60288ab47fb4443ae57629cc514ad117a5793a5aae516f31925c857ae4c94890111ab92031d548809f3310f3578f988ae45ca031d5a9290f7111222a6b99696b3119280a231d4aacc23ead2f5221224aab56a16a1224726cf2ad7c853c65010d58ca02950f92f4af8c894ad60247622ad548a94652d14e4daf45a9513c84fea27b4ac45722b42faa456abc6a90a4455a9b0fe2f8a93b83baa4f64452d4da55a2c3)
(k 8 13 0x17227291214bb68cb42ed72b51764448eb44c94daa4689925c8b93465a2bc3dae56a136d107b88ae455abd525312d2a54a26ea7ce4bd5c92d7f89cc04b92a55ef30c94291107b80bfc348f6b92bd6a2bcc915f190f6435558ec4552b31222256a4b43f8973dad572444850918caa32d6886a8e3192aa4fc248be5aaa337868b38cc442b55e8f9379685f88b4552c3061a5cbb5c88089b4055ac9428bb15a6318a5cbcc9c972c3032abd72214af64acd223cc7b2ec77acc4455a26e77ab522f9131464852bd66c90852bde6618bb21457ce56701059abc3d987119c877bccc34b818e861a633115dae56a21ac9092a86ff4d85c98a32444a364aff598ad61be43d9667983195e96acdfe23ead35587190ad3163a12a3a8f2532ec1d4b53dbcc5296ab35c84aa6ead0be2b52ab961c455287)))))))
(br 99
(br 96
(br 77
(br 153
(k 6 9 0x2363ac5044aada2f51ea15f1d0d2a50ad7f9578ea14a1bd61a13e5295af5889e4b6a4a1e4c94e6620adac8adab9e4afce5eb05)
(k 8 15 0x62c5c7aa3b2b0811a55a5e8ab18c7cdad0b3720a7a827a16a23d4af628f51eac58f827d462e7b2722f52e4450547c7ac5cef42adc153578e9ea2b4a510a5298b1d0f22b4a2f5888f58291d808f54147cc063e262ad49456bd62e731573d60a4c4f54063e47d2b7f8f5157429a256865262ad929eb510853d4c6c58bd4c3bd579589cc341a2853d4ba344a5152ad3cc444b90a948f59c953059b8a915a5114a7a9e47a95a929530514b018fb0c3fd31a891145c7330e764788294a48b446491d54ab4569222248d1e63ac504ccc51d4298a52c06af230796293b14a11aaf629491833cd5d0b1d23a9c91d3cbd61a3444893ec528aad30c62c744092217512112631750627cca20c9f29441ab4f2f58889da151118aaf2f46295a64a02294c5202858ed5c8ed2c288ca294ad3cbd62f43))
(k 8 12 0x15e435010f28961aa448c95bcdfe4350110a3ca2586ef1ea276ef7f95e04f9ce86f51434f91aaf4188d1338fa2291286a501e4e717a1bd5564dc16a3c9fe6f43276aba3e8d27611f018f88929c8f1123c88f34a0e22ef0f24753a4f892abd1aa961ab42a48b116b70eeab7f8ad21442adca9578235e6772aca19e66b5285794b4310a52addea2b44e95a52d0c86a0a8d20222279568911cd3955bbc11f3aa5cee0ea35d1512a961b44889014ac99c75fe25c9ca341dc6b9da2d4a2349f03cce501a288b9e46b8ea2c0554fa2479a28468f213d1343287178e88f9118e93d3948a0d5e214970e6890af2966645e868b0894cd3913757a2f434f93948a0deac5))
(br 121
(k 8 12 0x23aad3bc3bc44a56ff4295e14eff5e83bd12b366c04112c3539012024ac44cee1a4ee32b5598889de872bc9f9112f66ec307b9d97aff56aa45699a10a9d8a957acc548bd958a946676a70e6152275de8ccecd24643daa55ead7fb245693a11a551d4955492277846a7eb3528a52a4ef13a598429a4889e55a0ef42c154a434429573bc141c53a3c8974ac455337618b708d9b9669d1665ba95ea0f2ad29459aa454919116b72cc59aa676770a9a48b32b4a5276b72a61a850b34e8b752bd5fed1)
(br 136
(k 8 12 0x2cca7488915e96af512230d6a50ca19375bad4797aab413753bd56a6684fd06f52bcb544b140bb5bab45692aef12252b163a23a14e7b4765a0f73f07b9fa0d6ac566a644ad9a2cc9b868b5448a4b0c968715aa4a2d692cd4a88eb0d5a09f55abc27f3927f2b3db343d95e968b377c758aa905b4e24ace4ada089b3149518a830510ea79a2ce44d92a1365b9e506ad5784e92a0aa9b56857a556e790af2742aa568296875254f2a916e1526947a56296862a646ef8e8419569f09f5795658d6e952948b855a1a75ea15a790f20bb9bbd53a1769d26e794a94b4315a5290a2da8eab52aa90a92ed2a4e8a92744aa7679568ab52bbd86d1)
(br 91
(k 8 12 0x47c7ac5cff0cd80a6e10a3cb44c98ba6c26caf0854d8a957c366e1494da14bd15a4d9a2f50ab1a27bb1abe2f4307faf4af5688e95e916291f2259a117b1ab415f17b18cd4cb15f22544d87957ab5924ec3488557c5c3fd0a7a89122e8557ce4489367a91757d0da283034bfccd1124a8d242a6d922a45786920a85262794db255a62905276a54744e4c94d95641abc1a6b29cbfda333132488ff1fe8510b396888fa441dc6545a3a4944aa2dfe85649012442027792aa444880a2e854ab259ab3)
(k 8 14 0x48be4cd046acd9aa917a548a711ab366b2445c23566af0735384292a7b1228d59bfd92202ff628998ffa9c659a9923a54ca93444db24f97f9862631718a2cc34b24c377c342d4c54894a186b534c667629420359b1bfc58e02c38f9ea404598d161c6464a3421442b26b29b2021e5a2c5133ac901255662af2347d3761aa55e091a9bfc1eec6af30c8b93a46522f91fe2bd86a922e45d3a05559aa44da15fe08d42a0c8b93f41d4d3314554acd5ec992843c7464a6cc314a2a4c90f2b1c5d3661cec3e4a93253661af46189b2a441b4448cc38ec066e10129d25649cc53276838babc2447326cbb8bbd686ad)))))
(br 93
(k 7 11 0x2dc7a89b5bbe42aeb34a8ef4e8957989d13a955bb247a8559febf1feef4aa6480899133177a91714b0113a4cbd57ec111764a321de45d36c92e82ec5c8ccbd324dd2f30c3f9a40d297c5cfe15d36998888f2269d3fc1c4ef3493220a9b2267764cdde60e246882b24994dcdcff09b918af11e9ba1c5c32536bd0ff1e7373260a8bbbd82a1)
(br 87
(k 7 8 0xf6c518a4da84a911953a3a11392a8592992dc2243fd12a953891c044db2423556a95088d45c54c1444d567fc747c8931d5530162b04136c903bbfe4a80aa56601de7e7b54a7427e406ae774684aa4a7754bfd42f3)
(br 75
(k 8 10 0x1012a42a4935f8ff5092f62a644d8bf17e952568ea855216af90e64fd56a912641877398f9475569962c4424c83223137c95212a62be44aaa666b705ba26023bd4208920a7192896bfd3f80afc3fc9507b47ad6924ac8926c3dafcc392a8552f3083778b713629d0679bbd1208f3fd52bf12320dde54a9e02136b77a892aa480906414a579bbd423fc40a0c54d52529cc404e67fa4c40953130735388b528735482cce454c05573f1139b92b0ef1d5591d7fccd8ac1)
(k 8 13 0x55c44c10aa222649e6bf2cd3a26c8e992ab60d5c649e63e4ab15255b142547b54942b3888ab22652a6d83370ab628911254eaa44a9fec959adc559114e51d324ef478c13cdfe3fd0e22299304494136c9929e6a13d60a26e228f9b83249dbbe329d2ac2628982939276ef8ca3c9292aff5b8b317ea10772ad665faa40c6bd538a959b242757e55823542c98ba647a8b54c8349332b5085fa5495a85520e6a91569962c44405fe4c50555855c150107382a0277153175f8a920aab628bbc1448e0a7fbbc404c992a0aa910539b154ec109d14954bfd421de46c040ca7fbbe0ac91053ba92a959bce7e8b)))))))))))
(br 121
(br 120
(br 104
(br 127
(br 143
(k 7 11 0x1dcbf549ec2fd3a415829b20a136975e8954f4970c14dc157225d6e8b13a60825482ae4f260a6d2e26c9d14e359a4538d62546b2024aa6d2eb703792efd4aa7a16c910d246bf60ab90da7e8fd14e65d160ac145c9c5494e5b8ce16ca39bd162dcfd0955b8955ccf4255362029b5ec84948a72f4b72e66a2e67a112b9a0c152f1b)
(br 140
(k 8 13 0xc31ccf29b11e5b9868b092afea22cd170f0539673550a771b1212557a12abd2e59629cb38d8bf17ea10bf2b8bf61af61e9d0bd8d89b1492f5fa90a2c50c3e6e2f6561ab3b5fa5c0a187cdd360a9284d74b8389321ea15f9212fc49a1d6604acc53a50967570874e89150d2d96bb0a7a5916294a90d529516b39d859c8c3586ba88b345d0c3c9673b1661a54f2b49b1c56d4b5487b1668d0a5918bb52e6e13645a949da1d9526256bf14b46e6a2446992aa45997e9d1374a9321a49192aed421664deca5726e5d9a45984e922714db0d7a122a12ca928b9958b993a7596f7)
(k 8 13 0xf7166c71666589b5e98e166f754c84599215ec6c1732765c745d97e82823d5259cfd3309b22d521529b2cd0b0fa4a762ccbf1ee5b90f5fa5c61859c3d1b48a3a4ac8b46c26e1e8dbdcd2a91ee3dd36414468f6f75989b5faed4202acdd3f8eaed972514e1a54a11f374ad524fd66214cb0c753966549a42cd164b8cb5da364617663a542ce7ea517e2ed675709aa6576cb8e92b242a72ce3701176116c72ee960b322d8e285768d82882c9ca2a66bb13382b1e4b07)))
(br 97
(br 131
(k 7 11 0x549421532d6390528cbf999371973326a629533b7bc945192d6392f28cbf998a31ec99a628b12d5493a5e942bb266cb7bc64358a528506142a3958a52a41d89291c62aea929bcd6a39d82e50e7ba759727093a848caf5165d82a4a1aa842aa4a5a4ca422d4a509461c4d54ec66770f)
(k 8 13 0x9b18ea5a36a71524eafc276aa62af65e29e5ca6ca714ebd32e4f19146638cb2f64e5492d0a793a843c972bd8d8f746d2792c1452d466382fd4b518bd5d8a563c642ecc73b9971d97829454cee3269232bd182cb9382a4ef372cc5492128d4a62cb4aa90514aa34798a59af6370127e1a6668d89597f3f4cc9bc6c0d72f52952c708913790aa48dae5365fbde7612e2e6672b1469c89d5cc6c28e362669d7bc657a25c50846a5c25e5e9d5cccc50892ae53af765c3452e3226a8ea7719494928a143919495ee9b0e663a9e861aa2757a9dc6450c957e3550d0a986a14aca4a17e549742cd3a458bf4bb5632a12424d5398caf66f0f))
(br 92
(br 130
(k 7 12 0x4d48d2a49b21b231824d8713f40ca9f26d1a52b05160fd3dd6c54caccb14a304fd4051a9b4bc7c7b8cb6092563d3c6093392825d968d2667ba6cfd9185b89b9993f7ea5e3f31083a36ca1acc125c1a4a527cd627d1e43c913f54e8b0ba2352e22ca560a6e3e1371f4ad7a27c2341f4869f8fa5d9727)
(br 134
(k 7 12 0x2ecc723f0f12b8ea942ecaba8a87a5cc71824f94e792a8cb31ceb3d21e32d1b05565ccd0f4584e8cb26cab3521e4ec94464d6a54b89b11a3aaa455cea9302dcd53a2ae754db2d7610ea508f54ced8f2f12b32c294c18fa6e6626c529524e935106a54bcee1e0ef2526a7d0aba6d96755dafc469361533b514ea2f40d29b236573b52808d49a74a9998a963cec25d1a11b334eb2e4af7)
(k 8 12 0x8b9784f9f4951372f9aa4b1f0a79792721c45cbc9d92893a5cc72ec659279ba2c8fc6c5557a49d962f6ce9d4ac641f45d535a1a6c4eafc43ace762cc9b9282766a6523aa512e16e6b4589a8978ed65369511b3593660cf42555225c9d30536bf8fc3c274c722d4a31c31e635d4a89db1cbb22c0b73b5da1e9d9a847aec4590f4e93112654997675da1c93a1e5d98e952fc938bb2a69224d272dca99d89d65bde4b0713b31e6a234c79285b22ccb93852d519daecc718e24cbd45997278c85d98f2f09b97a575713695c9c0d7274584dcbd764bcbf4bcec11b2f5d821d1b3f49d2ecb8e89512a3f57e9712e136974ac9e3e4f49f94b2f0bb25d36478978fa563701)))
(br 82
(br 142
(k 6 10 0x13b47d1b23ea323651acc9da564d946bf2ae16d0e47d7e4ad1f51b04959663588b1ad2b96b1c9096e6093b6386096f1f51895936970b78fa8d7f0d0b313abf8c8c15089516e59a8c9d89d4dafe3f0f)
(br 157
(k 8 13 0x5ea5c4ae5aa30b72f5166085b97e979fc7c4bca34863e28d671b048accbd909534bcd517e4dd1f2cd164ed96330f24e232b3878166a9468b36aa1c95459257b849bdd8e1065b1ac54896af6322526517a6b62cbc2d91225a4b4f7929ad528d0f792a5a18e6b2fc2dadc43d233597e41b04b39488b8c9a5470717e2251951890c644dd1f908f72fc5b97e9716e41a8ea7593493915251842acd8e1a4a95bc8454bdd1a28a69272c12fd432b29cb141ad8e5faa44ec665f0d)
(k 8 11 0xa326663a7f2b1471b09b2fca195bdc265825f91b28d7b2f0c718f499284ea5aa331e3218aa331cf7958950d58cd6492817d7aa38cd2c5245f5192ac73dd17072464fe3e314b74492b14660a3423eb35191f60b144cd82246c17ba6cd30518e2de5a4aca35e8bd8d8954845b8609ae8ea38f8539371f8792d2f5254ac27cb75484d94f2960c7e0a20c4b582639ad2b0519eea69a56e14f1f28495cb58247ca1629192649f2b2a4a32695ea2e0f27)))
(br 142
(k 8 12 0x5998e5d87510ed5548bf4e8bf099a2e3eb712d2fcaba6e5ebb4ac6432d6e2cd462cd8e276691aa930554382aa1e5ecb5d847ca34dadc9b97e4bd1b4daed2a1aa99051a65aa9b6087d11f9281de5ebb31cfa5516e6397e75116439764b58e5fa55530102a656bf4b8b3459462a58e2a4935d84bcaabb30412f4fcca995da75962745f96e8d8cb5d95432c2a4999b997575d9d5370d0b74d89d5f9661765ba6c54acc5493abf868b30a95f8a959a1c92a6d4214e4a946b710eb3166bf0955b8a90ea4a9e49d5f85b60a6e3f0f)
(k 8 12 0x12650a3e8b23e47d168d8c94653995a8c47d2b51895a8c8b5392b0d549c1cd663aa45191e0692363e8b5382852a62c650741996b712b518839059592b80a8d1e202a33590f4150141d064050765af49794648e6624337146304bd4bc7e364cc1d4792356e09a97608b755d471f18216e9590bde0a2ed1b085539575d93729e372f1262cd0a1767524a60b1485508b72ed96f786813f599ac7c0d27916d525b84ea557b1912b3488fa542563ea35b89523e8525610a978fa8d7a1932f5491f60c042557a62a4a0f245adc5189d90af428e52c18fc3c4acd225422d126495c8d5b87bcac97045c7d2b51b257a26e7ec7c509264acd325548a910aa732c96a8a9ac0410a69ac9532b60c164e9b))))))
(br 101
(br 94
(k 8 13 0x41c2fe1a629430913ac311930e8e8f8b942482b0e6e2e482a6c4d8798c98ac38387fa54771feb79fa2c1362460e95988117357ec144ac1d7222a26eab2f2964e441a96fda9a543c8958ac863240499a0a3fa858220ea1132619230108b34a12285861432125523195ac9c8a849834d553d52516a11429b938b90c14db0e1a22aa11429526c50c242b92b34bfc8a9274bd33aaae426aa145b0c9a94d938b31a5fe0e24dc17eb27150a2d86b58cbdc8f8256f74dc3426def198489e97f1f1054463e7ba6c8fbf44a820d3b1f5f90d979ef195c82fc9b9989b7bc342857e4265e285ef196184dc44649424f52b5cc141ae7a26e421365ccae0b0113e7ea7a16d49978a6cadee1fa9590c664e9704652f0d9781a60b2383848e6aa140497a470d20e2865e1372f7bc661241c0f79bc84d21324d942136571fd2b37a9c65febb)
(br 134
(br 92
(k 8 12 0x142c527448c62cad0eb511941e5e1e44aad67a234b520e9d82ccc154b52c6959e88d2dc9b8284fc7d7e2344aa6c849164ec665e4f4979352d67a8d2de7e9720a9ea32415360714b97e3bcd422c6d4392e55cee9b2660ee9dabc665e28a9da345f92a4c50e9dc6427cea1b52a4ec368f34546a6e0ebb28a9faae27eabcf63e2af1f48e0e2327523441c9f0ba2d9dd1b450734aad46292a12e48d1a490fa474b3d151a5b3bd5e5eaf05ac666e0ee8d1153b94345a6cc509d3b91545c665e13613c7921c5fc756e9d2d44b9191269b4e9dc4d8a1a6d194e9195aa2e662329d11641a762cc8b43ad421d1a9711a55c8eccd3a2a28d4ba6e56f7)
(k 8 13 0x7bcc53f1ef45123a292a791315667e84a841079987d256ae9d5d85d96e9d84892915459153bcbd2303ba6e433b09b29c53a0429c923c9de5f4505545662a28773a88d329231fc3bd14fa991360ff2f27f233ba755ec904ec2448e0e7b9094765e9b5d862a0b1f28a82c8c3f8509fd0a4fd150ef570c9328c91928b192773ed151a4244f91b4562cbd5ec111950822e5ebb0ac9c5162ec8b4acfc9fbdd321032f1ee2643dd2e712851625f1940a1e121324fcd2a127e1968a84a04142878fa0e7bacc3486925f594c8998ea555e0b238bdc38884cad1940a5c3167e0c543a2e660d3594244bd374cd17197ba8586b5))
(br 89
(k 8 15 0x424b930c8ea028716aff232123673f51141490a0b014664616a5ca033546448b14fd2ae27ec588881314d510eb97ea5480a32649196ac8443c163e284324b991a344ac6423440932d51926296a6aa8a2d8c928ab931c8e973583abc4157280a3211a7eae5010879bc65fe324b510546ae443852d0e996a9924645a6972512a43c8d733583aec0618d2a190ad63211b1921229b21127517fad6562e4c34ae0ef7)
(br 79
(k 8 12 0x8e9014649d84aec4c92a29610e7f16c7993c1d421430190abc8488924e49828948c6abc8c212a12264e5b0c6224b74b83b140b76341d5e2bc075acabc57c266b0750821c5b83abd8a2ed2709894262d5e4621e3eaf80b049f87918a4ec164e223191153c92a0fa552349582c9d2e4dd072028388d1fa9d82c9cb19861598fc1459d1f46c064e97202465019789b0fa19d434f02da1e973183aec809019783c8c543c064e10f0112316eae93c163e23292a62a28b6516474b04e96c4a90e9131898a44f32783abe6ab9)
(k 7 11 0x15f011015788cabd42d514221c2850f3f23eaf30c5bbfc224999ea57278084794efd080c7c80a864eaf0a1939eec328ea991e49ca3a9687061d666ef750bfe32b5047e32af7f85da4f05176ff64854dfa0349035393bf55e2855323e8b7fc656a1197b84164e7ba6d2eb92324648cc9d224ed2708d93a5cf75c8556329fa2c1274b50916f77fad65695)))))
(br 98
(br 134
(br 87
(k 7 10 0x28b4353c8c9794591c1c438298caa7b1c7c8fd6c1e6460753c99345978519633cd163e48d2f4261e9b1ee598aba1f19141282693cc8d258389b2cc1e67b0f4fe3f3b02d98dee1472343c91d3d4e3dc519ef4f5985b21e51cee3f1b)
(br 97
(k 6 10 0x23695c448d9ee11f3741c43cad16a1097a6cbf9988b4ee1e26f050acc453b9ba1e3622cb306f458fe3d90a9b26e92afdeea923695907459123dc4ee4b0710a276f744afc42a9d52a3)
(k 8 13 0x27d42f70bd55e0e2cdeea312f41d7a25679638509267912f9ca9269608c711a31c2fd5cd2a311f46d475910f6084acbd3c9835351afc5e98e4ad8254bdc2a4a2af546639494e5832f9da9431e6e16a10673639475b9788b26e6621ea917a45966a307b54b1e76292879829b05ea833b8382f6b653c1d36a3918f731c17f573de76a31ee638a751845946695081a552c720241a8e768708094f575189baa49d942c17ba6e562d4479374d8b51367953cbc508a76089bd0455e6f5954a1c598a7c8d0f53a8e3709079a292f4166610e5b8d89d9164dcbe1e0ba9b7b827e6e9b29c46d3b49879415370f23e9586d8d84da1d0599897cee1e8b0a7c6c9dcad36f76084794e12a6759c6c23e509c50e20e9521e768b3dd6a2c641cbc979ec29d265ea228b07b47845c1d2f529673b08353d7a2562212f49966a925ea59dcad8eb9)))
(br 131
(br 149
(k 8 12 0x24c84a4a9b0a9498a94dc9c61888cdd362e44a850a229f5cb344a8489ae961e4a09bcaca825b82aa4415524aad64e8b11166888a1e1229dfe26c255362f586bf998255373112acd152c30e25389b27e4709ab816c4792a022d54ea906f4e54ebd0799c8e264a564ea30b998a76276a31665497a305729b12d5497b278493b166cd2e4a992bdc146cd888254f745a942959ab30e21bd4a66a8e762129f172a70a7489055283c9bc5b5ca4c5c82d94c6b529051e54e8b18229e12a39385c8d2538693554a9325ab324644a8dfec7)
(br 154
(br 99
(k 6 9 0x849275c94b7fa4c56e127f99b2d0939ec8b48893a2d72bd08959892d2cf621f431223c9125c8892e5674b45abc425462bc46a444aae5662a44aaccb99662f4d6a3a984aabdab3b)
(k 8 14 0x4bc7fa12d515b1233b35a8c425467b9ec538d61f53b13b9b9cc9da1e121538fc9d3b5ca2c918b9426665ec7316ca322e4e5052f879094edee9b1410f32f12a53b55164bcd54d892d2cf6af10e4b4428773b51896a8cf74d893a1e7bced1616d5ec312745897c3c8b3dd3626c7ba2d862a49d8f64591e49cd69114254842c25929b0918cb0d460f6791260f65f489365b0a34d8f6c957af45c95e51861bdc28e1266d2cd63dd27125a5abcf649c5c94ca7133438c3424af7b8b966dac43887a4f732f89319aa12f4d74b4582a4c13f89ba85162a4b72717a54bdc66a12335092e5830f0b6af4da7c9d8214bd91c2696277230b629cb9256320f73b92d2d5e1164253657c8dee246a5c2430cd594cee1eb3))
(k 7 10 0x98c2445c7c29a915187b16d5e1743cce493d3517192762633b5184652551cecd60a39dc6452d5f253d812b1934a949890f948958ca4aaf0a6c9c35cee32bd4584892a294e33b0952cc4aa8e7642484cb4848795caf4a5a86af25a295ab3b45c8c54d435781ee5f093feb6081a6cc4ffa5c66bac7)))
(br 140
(br 99
(k 7 9 0xf6b9109ad852bf5099da3c3feb64c5271aa3dbfe96a72763de120a348cee1e12a12aa49a5473b7facc23c4fa944aae62215252d744194e1a566a325a0f68f5ebdc54926968a39da1e121ab4b07ba5a9c7bacc4892d5986953a8dff2b)
(k 8 12 0x14f43a6f0921e1ee8d9ec29cf643d1b4dd4c46d36c32968db55fe2fc7bcdc9bb5612a92361733b4261e7b8ff2129dc3c91a1ef757884aa454bdc3ddfe2466984a8c10f3b879eeafa4acc4250f186fd97813347d266e9b7b88f0b58f647cddee9b5f83d9164dd345b081245eeb357843d7e5b122548c324ea95390f5fd3443d06b351af4356120fe88b0c2e9ab093fe364dca71169552e4e2fc4d9741a4a13dbfdee10e49cff4ac6c29c9593a128b3dd6a0695495752d7ac349c152690d641a7e4e2932729d87110a92f54e29e3629aa92f64e2a4955241a52abd7bbfc0d24397453b55521ee3de732d2ae7bd757a3dc9d9a4bd59c25472b))
(br 128
(k 8 12 0x15795a8caf49c53cff95b1c59a6e2cd5e2cc53aaf2b51851cad8e1525e98f4f26c2a7755199a21c11c8329ee629e96a39acae4f0910521d7212b9dacd9a1669b0b366cad4613659d8c4d9660b69babcd4459061dd673f5785ea2c325461830528e6a9b0ba9c8cd4f8b921ccd5a8a70f29c9928351cae4f1f13629c64a6d4647c3bace7e0c10ce2dae53e59b3452cce21c4da847911cfe14fa0c14b6a91294e63eb5023d064e5385497aa7a5a8e571b)
(k 7 13 0x5485196d67354ac2ce7efd0cd51a4e2aeb35791b12a8b0b34aabc244b945b367e28d1b0a951c9e571127e4ac4396f335182f537571173f578bd2a42b3355c8b959b342a42dcb6b39a86795bfe36237291598dae44fa7e538518da2d8f75327d36a91463d9162a4c94daf420c4d93e5aae4a7458952a4c951cae4f051362f44153e4157a9b9382bca359cf4bf9d857a6c16c2d99e7612244ca5398dacd9b0f)))))
(br 95
(br 134
(k 8 16 0x2f4b94e84192ab50f613c7787ae52e424bd51828d7a2cd6b090895ab0c598c34bd7a60a94fe01070f90a3e695e982a503bc3d3a4bae56e4fcb316a42a6e80c241d8d659a946090f4fd2eb907b5087b4483da5d7a0f6975cb0d533b1528485ea0d4a618b52a454820d0250ad4a943c24a513354ae42f45ed727b548b928450aa666c34b957232549192a6aea530d46146bd2a42f4d28e8bd8c952a52e5ef2b064cc52a4c50995a3e3045ea9e5e2a441e1264a8c4ea126483d89d2ec7d729714a4dcb95493ec1998a90a59da75093241e4ba1ec794b81e49e5d4eae409f3b8f8852949f8eb061e4ec90cdc90ccc84cac4997a4b84951d9997552b923a284b995b05ee9b0a1528a18481dca93ec2497a94294a93ec758264897a4c8a8f6a1222274ee223334fc641e4f73a83ca4d2a9b12a0ba9d23e761ed4288aa572bb)
(br 128
(k 7 11 0x1094746697239c7c2dca98fcec276b954cac2f60e27c4257b1907915267adc865e294cd15219466a63535e8cd59a6e3e276a91aa4bc64cd0815eb0c5ea6250a0e3063e9b95817ac39aa432f26a294c3548d52945eb0e332b05ea963307a5a8c908a12aeb325a54c866e42450ae410f3f8eaa44c4a15299b21978499429dcd60ebb)
(br 140
(k 8 12 0x8397687acc95c744ed1f348a9ced5226ef759a56ff0b6444f75487bacd12266972763dc3c3dbdd42c308161861a853e09da1ce2a114b9b90f9dd25661334b84097deea195c244b90f256ff519312762766eff5d861c3c87a57094f8a105b9da748f9fe87a8c438819b8935260e4ee1ebb59b5420ebb13a5dc3c7bcad3e142bb09f1ed428fc3c849ef2b54ae49d93684986276b930c88a6c95c252e13383a74838276a7079da941373383b0c9d8538951f4cf2ba5bfc9a8b59592f4d495c54fb095184ea6c296a630cf226ab9166c34ecec1a5539d89aa7536ff0fa5a87d9ac261e07f4d92ea7b0c4d6570909b9b86995bfdeebd)
(k 7 12 0x3fad45aaa426d9af71099da8c26d2a1363fb354254aec4d898c544dc7d467b92f47e1ebd061a841827da5cc44d93366c7d25518c34c466c95ee30c1429b4f97acd42430d521872959cee1e1255992a5ca4c59887a669b4fa8577352126684bc9f668bd61cd42af313352a4257a9b0c350a4aa9519092e4cd17a54cec6a97292a6def2b))))
(br 92
(br 134
(br 123
(k 8 13 0x1431332d636a94666e8f176233378e8bb9288d23c469dc3696a2d4b74f1574653a5a836a1d53378dacc18eb72a48d4992f4cc99a4b6b1594c62a28b5f92ced1650c566872f0a3d453b46c94535119b91597c65770713b9893b9283b9b4458389328ba1d144554f2d94529f1536dee5e0a5608bd0ee59d5d3b37131bd9665e9820ee8d57d3c4ee6e1594e982549de9e6d8d82f69aa0a3b374ec5e93e4585d1c4993bcbe1e24c47af48b286499432e943479dc2360a2220a34f8e9dd4ac125c12a5d278714592ea999a6c18f3b41845ced1a0715aa844baf6324ec4750e5654154676932cd524cc0ef57388ba5b2a41dcb6c11425ea5d372b)
(br 130
(k 7 11 0x18f3f26f1b2ae6385d917071372b99cc45b89b2dd8219c55e825b5496a1664dc6d5e2232b63d3c0a72f4af83a2c234ee15e8d83aec2f51655d5e29d572f61e9b918c125c1c4831de7e8b1162948d4b8c111a5d57a6e3e4fc8f97a9731e5745)
(br 151
(k 8 13 0xa74ad2e5792b63a4c41d2b3ba2c539330e30f4590f28a87a2d5e0d645a943ca9caf6390711551646879dd77430f66195e2c6932f4af63887a9d1f10e6195f074581e6b6a747e360ceb525cc79587711aa11264554257c1d773511b24c63d3d1e1162d63689538c746c53e36a70c14d6371f3b8ab8875ac6c5e8874ed262db1e5616c4ed8e879ec87a2c5791e2770f3baee0ea927641d161264bcec8b8783d8874588b53c3d5e43c43cd70917b2b1064cd1f3b2bc958a59da2d8e2665653b87c1d76097959dc2d9525d91f5a88b30d3b4ba3c4b88b36a1e5aa9e37190f2174b61b457d14174c13bd5d7611a52a5c55cee508a14b9b63605b83a2cbb152979989559c8b20e8a88752857a652b7b12a4f8975e9745d42654b199b84ad74558389d0aac10f64c8baafa19de1e9b)
(br 158
(k 8 13 0x1761255e63a346d09f87895a3f5751446c3d2e2357611b2b6388fa7c27d828d2f463a1eaf12346d14f25513627ca7638235170720ca71358394e4d9e55e7511b8c96e4cd0f4d91b0ab33119889b4266324dc3d760d24ca3b0f57887dd4af15e8d116b763a542247513b3d9a4998c91b47c4b84d459a429d1f45a84e247c8dabd1a087a375950845a86867107b08b509c49da661e29e9f8dc648fa34d646c87916578599ee371929e1768da667657a352ab5)
(k 8 11 0xbb1364ee330f0b54ed5e41d1905d4ea6e1f1f1191169b0a116d3ea52d66e1b4751524fa94b5a7c6c5484da5c508e24451f54ad6364fc8b0b3ab93725c5b9faa58f2b107638c7418d64fc9f906c79585a8b595cfc4c65683ccc95a0ec743d164654f22a87a47075d85d92f3315f0f4d8bb2573f13b8a8a995b1c4ad2e166a9464b726cda08754cac9da6f195ac6c22ca98393b2eb378c91f15e4b9765d2645788b25e3f1d4dc3eb295)))))
(br 131
(br 99
(k 8 12 0x3ea624c53e4ca0c4984ca355eb308f2bd06465350f74796d2659cec489324943e8bb4b498b311aaf2689f12224b4b46abcc615466c251e4449891e4ac64f27b0af46949528b32089da34b721298c65ee0fa2f51e9f0bd3891aa7294f222292a6492a221f5112f64e9f668b313247c9ca18af989668d119456869893b4788aced66b74aa2c47a3208f25676a93b88d2a498c5519115166a8c951a495524ee33491fe9dcd52623c54a540f343918958cd7622bb2221749f5e85d27d2629c9f294e2127498c359d24529673b4684aa3cc311e7b2cd532b)
(br 149
(k 7 11 0x137112b241a0b1f0cd4145ed153e20b4d083618b9a0a5b4fd6453d2c5ad7ef62be82c7ca6c446694d5660a5aa84334794faf52327093af5160b54fc9c8d24aa949915234a9598a9142455055ea2c5e96d36f7)
(br 154
(k 8 12 0x8faa454893106a14f96627cb33d8b39d8792f4415428faa4b304ec7d52734dc3c1f5261f44aa3291a3d7a414c35086695430537058f8ac9525b14b5387d29a4c4e92a5a8cd2d53ea109ba9ad620e9653af64e1f56b134a28a9c7ca193c1426a541c4c1549e61e8b2328f882a6e461524f89f255229b20a1337b2d96a0b753535228b938aba861d4951e6a69b13e4144fa1d176b0f33b8784c53e5b23231824542634f87d495527b07d5496e29d0e8b13e4c89296cba494f6b3a5abc61a7650c8f4992f2461761f4314543d1a7d5792f30d4221f674c4c5a6243d369324687abc0e25fa58c399a1ea14f83d8932bd0f1913ba5a1f250673ea0a27d9a24caf43c8d66bb)
(k 7 11 0x3dc5a8a98292a494c326dee8b16a3e92a19a8296d1aaf0958c83890eb50ce950fa458cf059194543e4abb13e4d89b5493a7b802ea46a7274196ca98953b8176625b41a6c45505a99ed5e1362564ecd1ee82aa49890f8f8953de324643de931519b312730593d4d16bd))))
(k 8 12 0x24d3b11629f4182c7c4ec3baec4aabe4612aaf4de3620a2dd9a43a2c6692aaf8facc5992e4dc9b1199b95791acd762969f2864e49c97a9c55e46b35788290e8b082a25164dc9c3b9364f89559abe3f350459673f9189ec25192124584b917379aa6e4e0f64d9314651622c9b9ac9c489fa8286b22d9b3f8f866a0b1f2cc5988b232978fd4e36bd15754854a851f5a85ea448fad47f8cd9d9252d54554cfc1531fa28a12f522152a147d6b2745882aa426a6b8f941548bac7cbaa852a4157b270bd23254936954890524e4da56ae47d6b1b4bcac1fa1a55257c7429f4b5391f19978bd23c5ea9e4e15e5ea2c3fd66bb91893aa42563254af656c7)))
(br 89
(br 134
(k 8 12 0x2ec51c6c7b9760b734ced46a51374adee0fe7d21e9b51c24908a17bb0c20e7ba6cd23de122563214e650aa951ee4aa6d32af276465321a4a7a14891c5522770f4fcf71531b508992a44f93241caccad52851192a4d29321e13734d66364adeea184846656f710e4dc9fcae42233377bc7423495912a911b31cd31990ced4a11b1f2328fd6c838952251a21ca32ae958ccec5093210e539ee8d448a7256331b579372bcc720e15950a1c63a6f219dc3c1433743c6c9b83fa23378dbdd86b5236518bd234639527b9f61228c9b2d432a64890f7415527d11f4c42d512264cb3b908654054643d1b7ba355ec9)
(br 128
(br 102
(k 7 12 0x5dc851d0ff21d1a55d461fd8f2b27e25667ab8a32be8e136bb9b9433f58f2304d91a13b34a343f8cea15d88d3555f4931e470716e51844bf49b57c7c1deae1de8e5466e55d374d91f4ddfa214950ee9113790a256f1b)
(k 8 12 0x11b98a133714a849098cc1c83bfc1a60a2652aaf236426567f89b8f9572ae4266b234660ea3042d5d0751841d46858492120b1b09591a36a3090c951a4a8955eaec4a90742b1dfe2647d26a28a55909468d2362249b8fa0e8557b244392a47d4628d1210e9312a43b1c9da3ea3083d2d1a23891a3f3551898a34234ee4d936421bd2aaf4c87f2868cc848ca5426e3e7fa8d42d523e8d94b46e32112873564211b9e92a910a145a3624ca19fa3e878e8a310727eabcad1b4291b50a1e1228c4666e83aec48d2b49b1c43c6dfe1431b6191908cd9d16465470cf679dc8d1b1323f51246e331f23e06acd6774b8cc1d5eb5))
(k 8 13 0x57d0c84cd47fa54619fe13d428c321ce33510e30e92a984a847f821e93370875086557cd612057d2e92870a52be92a315e959dc64518a4abc5265a8abfc4c97657cc52a0a398a645187ba5a9b5dd24292a3292f79ac25421762766957a542a69543e7612aafa5a8c9b93761bde32bd17612abb02dcd29596b1dfe8489aa241370552cfb2557b245a845b0c9dc249d85083e9553254c669613b8cd2e92af13254a92bb4387fcb4494204ff19a5abc7f95ec70af8cc3d2ad51465e92264863cac98cd42355e2be3e87d25121ef2b10f21e83948831c613351234d69655d4b57846c8d76262b1c8dee48d292133587d25424d4a3a6b49046a8c6a9fcc7a4c8c47e724f54987ca434a5620469a4c452a1ee63caca58a5a2c2358f2d3debe2947fa56a1a8d2487850d24a4a7657a249d95ec9a5cd64acd)))
(k 8 13 0x146c912e0a195c25461fea10d6244b214a892a50a0e291295432745814b0d95a4c485ff1f242244a595a8636b510a26d161b4b595a361164dc9c429421f51651d2ca283e9d5472b5484f6ae8fc6e1ac1136a584d9f59208cad5164dcbc45c9c4696b1f908648c98fa6c8fc6e1aaf182305364850530439ad6363fc3f58242450a956b274589b20a4acac54d211372b3589b4ac6d2e133211364ca555e08393a2c464648e32783d2ca7c6c91a9e1526322c264c193d4e3e9b0697f83684742c9d361c50561cad46bd04655f2f3fca1c1d3716a0e30760838c1d7b274584868630435aa66f1d0ff2bd6a3fd7b190fa98a4a8c85a9821c57a8b1226b93c1e9609149ad4294e2c10a324dfe61aa40a9829a5fe528a961af656c7)))))))
(br 96
(br 119
(br 141
(br 100
(k 7 12 0x10a44ccd2be735ec256f310bd3285728a9e86590add0b0116e2dd7b0d1314050d3490912e9b5ea9c7fa12425133e8c717a975392113b1f226bd202854dab44c5213360243432a1d13176cdaa88999b554366aa1)
(k 8 12 0xd12e4a324e9099a96a6c4f46acc5fa55490d94909a2d5809218690d19b015e868a94b926e2226c898429aa9b98a2410b217f94a48432b34484cd4295d37011364454a1f4a589b465a9718a909590d54b977219882947daac4c518c589cc6220ca9b3fc51b1497a42a518acd8090d14e93cc498a4e9b098a9dfe66880a233193a8e4613b52c8422cbb0bb97a6e6216d2d6684d90d59676a512e4d976cd90c04548a52e69690c444d6b24d65e90890a6a8b2ed9b099ba8480a1a203273fc29c973595543c254240511027e7b3752cd652d0f0962880c7c4be12a10c518b2ba5853c34c518e5392e6b9ec457218a50c44a51015098aff0d25698a2828750c2546b5))
(br 132
(br 95
(k 8 12 0x1ec50b2c5488ac35429b02d5070d9d93b58d96172869ee260fa5c96e5616d2b0fa3d6632f1113d5725687fd5c7f485427b0a598a7650a56cba5854886ced5a2ca86bfd427b1ea15c63508853d4a186a6c55d6757e1acb99a5cada7e1429b9983d65e4c43dcb62745227293fe9627498bfc554fa62c444e94b7fa8656a30a111140a1a50a8c2851a77a384367f134cc1f4a1949722c67d86cbd2e1ff219b94522b3308121696216669f0a146902a30d2435324092d4eca1469fe0ebb)
(br 100
(k 7 10 0x3d50d27424f013d489a430d5da6c7a8bd3d64e4ad3b24ef563a9c0e7274d865a27552270d0cb4390d899f52ead0a9938a745820c9b2e9969d042d9642ff4352e20a29e7f66c9c48c4c4dcee194854dc8576a1)
(br 130
(k 8 13 0x24f67063cac25e5693b2eaaad155939550f645b1caaa5e564cd272569765ae4638b993845976659372718e1069d294ad93d54b217263cac25e975cc4c9b98e22c972d5732735bd42749720e4e0b241a7441a959618f2b49d4e2dca3045a5e9620e4ea74489714a4bb2d73311164cd2e5d86d0ab9fc6daaa6225cbb8995e5216124e5dd94cb312664ba2614636974cb93d545ea5a9a861cac459773790bd53a06d93d5419e4e484b6af667317f82a6667b1374c522bb24e999279b9572d45566b3395a2d72a11465c8a963911286260e69f31c31e56a322228c9f7a9427b0f50671be56a15c98e25a889ea9f9ba2c5cb2e4ec5)
(k 8 13 0x2262264f3127695c0489a4e4ed8ef50b1aaf273eaaa4cd2798a6c0d72f52b2c44eaa629553289991541d2751854c559a28e275524e2df3589a42f54e845d2c8389b25e4e2932741e9655462d9656a314624f4953c3fc1d7695b34988852963f92ea595c85fe21ccd0a9336669b133438a59081964e9f66a2c24f694cd0e4d44dbd427d0d35a96422567a9ec9b4859a9705e9eb336684b4ca86a95353d642bb9ba841cca7939271432b15a50d2d2e18b2715b2118b2b638ad2858606b938a11ad0d97a5d961732b0c532e6f2712b5ca1a4ac9bc9d8a4dc1c5722ab2b9ad2d42870d65098a32e1b2f256a5a1a3d46b435963fd0d10e21d2e1ea87a5cdd43214588aa4e8b0ff5098b2b15a15548656ff508ff62d2d46b5))))
(br 138
(br 80
(k 8 14 0x354416624164252c590f526cfe4b946bd14b98c85fe6ad647fa1aa91aa10f4b44ca5a8c2ee66bf141998a5334459366991c85ff49296999334d931658489495ac9d314584bc4dccd7f315dae46687b32e4e5f849ccd54ccd3626289a567b32c48d0d1dc86aa6669b4b861c1499cc426e6691bfc4c5364160f27458526e65f845526974f136469ab231370d0a5cc60a91a1a8b08d2b4d224686bfcfa17e6ad259aa9518ff44c1dc9f89a0f0510d98933839fe89afd7729)
(k 8 12 0x136ff09b4b85b518851dd7629596bf0cb9181f682bb32d7f0d29645936658a5936ff968c718f2b123348f2a5a2c4352ecb5a89b26644cffa5a5c07b4ca0696a314a4e89f4caed7ef52566597e4860a445521ea61d2c5199649d37231234cdea7fafe9226ccb1febf1970594ab4639113d4336669b24ecb4b8cb25e41d2b3d4cb16449d2b7a9ae968b5a8889eb4b26c99a9695a46cb0f589a5e3d666bb5f84bcac9b05d9174393a3e49c970d6c795852a0663111315d9294c49b274a5459314bb2e0ab9))
(br 126
(k 8 12 0x3164ecb09765cc43fda2224cb98c84668cd4b8cd5184db264e3449f832d2e4f516b93164f2902e6669b66839a6c6f0a344a0e4e136d127e99ae52f3182c7c5f8c516ed12f6961727b4ec9094911268cb4bd98d2d2e26c25d371f2621370568af64e32425da32d5dc4c17261cfe0a18f3112e63ae6462625f9762b48923ed14bd14a5976b9899311735514b809a32d17a568c326da222c52a0d8a09b459766f25d73050916288b5cad64f11)
(k 7 11 0x51955525165da8653070a14586a9fd363fd4622c4a5164dcb4c98fc0419602275ea4053108941d160daa94d977295088b28d8a13e7a848a7d428b14212999a852e9b2ed730520223f01112f58282ed3a89bd451977015f93712e265eb13176648c93d53a948892fcac93fa6cac256a32eeb2f57fc1542052a1657010c948e770d10d5a9270f32b82bd429c35a9435aa60ad120a14b3b86ab58f21)))))
(br 104
(br 135
(br 137
(br 164
(k 7 10 0x4b94262897285864a5465b0a5948f55c8a913e53d2d861353298a25a6552ca5466b0ca2b44b9f4751966a28456a35351fea9428977a9ec16c34a5ca14285b13d8a24e4bcb45298b29408509fc97142294c55496dfe23aa53d5729b09f948409fe8512e1f5464f9968a1951d17a508a93b9f41ed1a32ae66a2e5eabb)
(k 8 14 0x1534586cec26e8a137454b87b1021dcad16d729b8284dabe972cea902a90aa93d8214d2a90ee974dda61b1f0a728c939769f3c8a726ca30d61f536974485da7c9b27572f50d54889f7a89f13ed51a6b249c8da5d12274d554cb4a2a6a286b2284284a73d93685136508eebb11a428accd54286a5c3586ac34d212e7b3b942a99d84ea14a5122529945d8a754b565a0f6a90d63d89a95d36978f89b1465396f4b49c518a32d8d63d85e95c9d4da5c508a126cf226d32bb7ac84868831528d25ea609b2ed1a7d2a30d3b84dc5ba9b165a07b46aa527146358a93d97b1dd36978f84f6b254d59355233507d9aa7a26c7b2ee8e4d6977510d9ba6b5114612e914d8a93dc7ca59761fd524b8a5354489ab353bcec9a8a92ed3da9cb54329))
(br 131
(k 7 11 0xc7106a323a142b79d91d0be41ced466196c9da4e27cc77a927276a50c79da96f5518a308d51b1d866b0a750883252a4a1b3b97863a53490837ace4a95189b879a2973271423d4d535c76964a4a5044c9ca152e82f50a541952c311ab982a2c0ee878e88d2858628c0e2874fafc27c8b9ba85ea22c4f93b469dd72bb)
(k 8 16 0xa590cec90a725c8790a590a3aa12f462a52296433b9ba6c3fd425e9294e44ba72214d554c8676a723a04bcdd429b13750aedfe2a5390f65dbfc9ca942eceeb99dafc2de763d93b14a50b0c82c9d160b7419728b172bb03e8b9b3a1a96a5ca1438f2828ac876a10799c9330d1129d90cdd3612e9b272c510d4d83ca72c545cdd4e11d4854a5393b4b14a4e9352dd2f3b2969da8ca18992e66a7b10e388a13faec9c91d10b217f825e5b4925b39408a54e9729b5fbd45f94e4b85397ea913b9a9fa975c9ea618529ea61a4e6b24ea7518f520ab929214b3d415726b0c57a97249ca9508a54ba9d165253911d9baa45f882a1d52b90b94a4508f2850f3399e945294f5908a72e60a8b14e459522049d93a8c8daf629d160bf42a9ca540838c84bf4e852d64548a5acc14bf5ca5d371f)))
(br 126
(k 8 13 0x329ab1f1493e87d0b73e93798a3f4532c4c3563a355721fe978f8a32ecb90fa132bb98d144d9461dd76d504c9d66232e7e17a890fa990faa906565ae66a9789c8c5c8b926cff28e3e17232cfb4b13a6aa8c26e621f4c588996f71aa3a89d2366254c7726f2d3eaee26bf12e46c069ac952739ba6e4e46d8629cad14e9726ea90a79392f317f92727e99a5c4bab5720cb98a3e9712e9113632d5a2f410e7332e4e32d2eadac9e4538196b2bd4b8c547d1151a2488aa49399688ae62705)
(br 123
(k 8 13 0x4d4d50f63294a6ada407f658c39dcd4a5356272144430e52354c5349513e825d3729528bb98c344eca14460e1459da346aa8426d3b469424ec4da85ab2128a62c4627232765c89f2e6221294de76a52561ecbb10a52a562cb4790a6e6e23495a6d96ff133aa9aa1aa93136cb95ae61a2e4a90a565cc41fd0a528a51f44d4fa52a86962346550c52d1aa09f68b290a53167e2824fa6cb73168b111424d44f8a19190da0a14d54d834cc51132d4b2189afc11194ccd2f46d360a57fca4b965927090a84bd4d8a129490a6d96ff28298996b99585d9972725293b0c5d92795a2265ae60f05)
(k 8 14 0x4194f230839b8a91867aa0e57051378692f0f225e356429b86cdc80cad1f07d9ba4e8fa6a47d4b134b91f3fc4bd219bc3414b69445219bc4d4249cb731430d4624c856398aa729f0d17261812f115cc3537371114045091e4e2e52e3fd55434c51466f24e7fa84969fe4b5869753cac29e6a10a57116974d84b9dca754845adca70b715aa93889a9532153a02977f826e5a153399164ba6e8b0108e54c40922a3378489d48b4ba9e4e27c9b07548a9cb714a46a2ca28296b29b99a5d731f0bd8689b26e9f16c9128e3e26c936285bb145b9471f468528574d9fc48a8d424b45161b110ee4fc7c868692454226c80a463e574bc4e0b1b))))
(br 134
(br 135
(br 95
(k 7 11 0xad28dea528a31727b4698a16c3f92e9312e7b3b8b91f4539725521444cfa52a8d533b0a4a349e2271f3d5461eaa35388f93d723140fa691ee3e1ed0a4f18d522145494a44d0a5b4fa6c2b49d43856bd4354eea53f83ba94ff13b524ee8707d294ef130d63691326b3b3bae51a2e43c8a9c4d0a9f4d91308d899f44391ab9172a504da494989a145ca8552bb)
(br 98
(k 7 10 0xff116af09f89a6c97a0a15ea888750a6e26a908b4d84fa6c1ae0e8b42845946a744c5b66e89a6d53091161473b15e9da2e0e47d0611687116f54ec14354e0e7a9e516af538a0a0a831465786d5ca344be761eea915245ae63a7a9e53739)
(k 8 15 0xa88ee639528eca41ad52214a94d8770ee8d5dc242de4244e1212e6b2867b0eebb56889c248fce432516b753889d1444d5b150798e91d47d4682a5f39042c1e5e28f414be27090ca508f22ec760695e8ee9726ebb26e8b288832843b94e794988b2ee87214dbd489913227150528ab513b89d9de0ebb468a70775d917070155469dcaa1ddaa7bb4824caa529dea3135488312e549ac82a2d6e0f25091b13044d5eabaed1a22c774ec148f913a8a941e48127c5d93b2d9de27154d8a908711a6b4b9765b8971023baed3654cdc5483ba35770711a4d88d9773526d3e09d228ab350553551abb3b8514ee8d28553138489e9eaa716f1f1527b87941516126a50af3ba3577071ee3d60a4bcf71ea8e9ee979e47ac154a2867747c2ecee4d51d4fa4c4fa86af46a6e72b9)))
(br 123
(k 8 13 0x30c4a6669b2ec61ad498c141273584b244b9766a893256835a81fe2f677a7ccd372929f1b1394c5272b82ae420d3e51841a84429529b9b89ca6cff4c60ac512e3f89312b38a5cbd5a8ff14b3109b4bd2b52ce47f856d44ff3bca44da5e25e564cc95d14eeb98289325c56943093fcaf64b2c9889b9b8294b94688d5053729146a99d82a477a0ca42a49ba0c8416a8d2a49b948772a4b5a6e43377f8771ec51972548a9319094c51d4fa6c5293624294a94eecb998bd93e9b1521f4a913e9ba489f2a622bb11a629414d87f28d215485da34a93bcec3f9214d83252146ab4a53bb2e2628c93226286829b8a3549f48990682894a76939ba94549374292621489aa5429b1261b45b4dae43fc41a72a52e51a4db2e56bf)
(br 141
(k 7 12 0x20a775444294582aa4919925160a9b16a0a590cdca991945116b72a5920a957d144bc4e0aa72465a814b090a5354ef699ba8453ad65e2d62618e4588d11b37af88d57d14a2845d15365bc445b95f3982ae429c2a6264d8abc253d45cdd4210e3c946a726f135a829d5f3944e0ac5)
(br 132
(k 8 14 0x24299a2c89a669707f9787a9fe2690aec18b3f31ca795895a8e0e16e2e52f3f899133159622c9714e62b1e6eb509f8995244d722a54e1172f65855d33b394555d3345cbc289526ac84a34d8b915ea715ecb10ac55a86390751cec44ceebb15e51a6c22cbb26cee26d5e2be26b91164da2618e8341c9b51b151a1964da5c6593643a2c21d96af1354d87f35aec4d953210cb5789f152469dd7713115458c554a8d432316a4542bd1a4dd7c978af89854c1d4735568972ec95adc89ab46396ea70af28e5e89a6dea4851315e5dcbc4fe2622caf13abb97cd596c91352a67616e5665850cac9b32c20d373fe564ad3665a5e66136f51922266946a6b3b27c1f54a62942a9518838859ba7c9d92f6589d284ee2748510a65234a14fcd44284e91a779d88550aa576bf)
(k 7 11 0x54cac1872b54a9c659ea5c8294ff2bcaba6c5d8a12355f4365c86463fc6395f51cc42ed361433ba355ecb059d46814d8a344d315096a50d5af5648a92265ccac5293ecb2562aab93d84ad72974d997330a59d9361929b7a93e28552a30ff44c99ae6523fcf51531312f41eae50e66b9a08ff3d4cb44cb991aed7f15)))))
(br 99
(k 8 14 0x93a56830fd49caf4456a82ae44250541b144b461a87219788ebf5099182d62250e434b1924853d4166e8b9385ead493b24414c930d523244997b0593c865610b5d093216ba792d45791249b2461a7a30e0a90cdc64a0a4155222cb562cae36a7097a0b0f629091219398b0f56850e4264a0a20b2784a0c2dc939ae0ab91065ab165626f2143c21e6b0445013cad4d72106b34a97059b835ad484b244c435a627184c1657270b59384e66e2154ba49ac5aa0a3ca2e1ec553bd46490f192324fa414b535c9dea27695a8c7aa761931549cb7a6a93c2656831053262a32612212f54d449d4749879ad5a3dc7bad44a4794193d0fb353d5170f11625645c5663055c845ad49d93b1359d9ad46415090d657ca41ae127a9722e55f3545c3d8b07)
(br 94
(br 101
(k 7 11 0x192f50b57aa741430515ac9989eaff0a15d87d19331284fe4141eb374b9922273750aed3613a3d66e971ea26c7325d5ac909b9adeab50fe4e882a2c7f7fa864f090978286492f1356a02fd0a14d856b240ff3584a2a12f3790a8626f7)
(br 122
(k 8 14 0x9721293a2c84a42bb0891131390849d074185f30e6e25e273526e899fc9b8bb89ade129d03f8c39ac4e42ff19244c5dcdc64a6f27848a33fe1ead1374b96e8a831a2c45ade1e28c9b953a59ac4f90fa9898a7537319ec5a884a0a6931905325472b09d848a9c7e1e415210fa849766e8b93a9c44e422ec2e93b27848a088b59d2b97c24485352829d84a864613793a2495a2644e4e16d50ccc4ce6250c9e6f09829054051326e8993119b3793c240afaab075185766a2753409137fc55924e5091130973ea8c4b94364b35027fd249c8a14dc3e89d50c4e13351062ecca14645a0c6525e3e153898cd2ee6e9d26eff50c861e9b)
(k 7 9 0x88c3c6481fd36c97fc542da6e5093d040a6ea73564c247e8fd2128b16a7e9ce4e26e64c9c49e57217f852ad49cc149ea62c912e415472b0b50ca978f8a550c86360a15dcd43266b270ca64bf450992ff0a550890a6d9282c6d5b01)))
(br 84
(br 128
(k 7 13 0x3fe6b092ca109949fe8d1fea19ac8c0e7355161223f458db240af3ac7e8b0523609b28dff090ee1dc8795c6d42c51461fea350992325fa3fc852b64218aa13250512e325058f943218da9c8d850cac469427ecd6461374523e516571b82ae48499a5c936246aa98a8f9cc2851f90bfd460ee8d214a13f497a26214a52866e7fc8576bf)
(k 8 13 0x11f0fb0f0faf728c4fd4943aec09ba993f358789b7b93a3dd15485fea1035a3e8d2841ed429d83b93ea29ee3f55878879fb5521e3ba34bf11aaf13587a86121fa972847eafd2b888bb28a972128aa848a9fa3f5767bafc23446943099a8358ee8d8ac3e92b90ff2753621f290d64ed925f89d50c244cd36193095189b7bcac2473594861ca61e21e6b2fca1848bb26cbf2527fb262b495689b45422cbb50c240798f9425b4d8930299f51a509dd760faa10fa79415170f20a26def2b5cc1c4da268384dca466c1d130df2b82816e0a88c6c4d99b0f2122e6570709fc3d26112cd21d4646c4fc3c4dcf7091ef2b4dc4d4243c3dd363de57072121fe40a6e1e7bc4d7ec5))
(br 79
(br 144
(k 7 10 0x88a3ead0f63dd364dd76a120a13749d2ead1359ba8626cb246828a123e7311f39a5e6e2851b538970652864f234159652d131cc44e7eaba3ea32269784fd5732cc44da866ebb5fc04899138790f17e50aee6e20a5f9430923e899762ee870f388a132cfe12f2b1aaa1116a732e4e1095d9aaa10f243afc415762927940c3d36f5)
(br 154
(br 128
(k 6 8 0xb932c5dafc9695e49d971327e4ba4f1f1961ac57ae457946c5468a71469395ec55a8a311abb5f83f917272ec48d0e49e265fca45792e5d86d0d6b593ae54309)
(k 8 13 0x2e4af82856abe52fd23646c9389b66ca61ec50f75690f3dc9b2ed42112fd17e2ec93ca5430965852e362bc35a44cd15e9b87ca44d9aa49ce60d64dc9e5a2364dc9cf7578af65c258a2631546c9385dabccd828bb5fbf45da4e13727578bb2fc50a5d970916a3b95e1764dd9c2ed372712e5dcdd4219a9b8f9670f64d88d5dd26130f5cc4c15e5dc540af1dd1b435dc3d722e48298a5089b5fbdc284cb296af2ed7228d7f15988a102ec92a102da3542b982c5426d5a2fd42f70a131572226c514244ccd57ae536292acaaeb95dc3e5221e24d6a5fab45f8cd2fe62b91260d7134de5a1ad6a26c735fb1487a4e5d85fd5cac97e659482ea4cbf5ca86130720a2fca720ab98783f9472726f0f06b89a564ac2ee1f135c85cc9d96970855da262ee1ebf176176753346697e6d5ca8612f5))
(k 7 13 0x82b148889782ae46a90552529568081246632782c1c2230593a5d727ac54569425c87f4d843a2c6aa8d8a1165ca843d55a509722e58ab508b12e41a042ca75ea20c65a5d730593c242d45391f5cc14538fe4ba860212d4399b0144c4dd9a4dca7898a193c1453ad58b1b172136b950841536ad14349d2641536b91aa26d72a1839051726ac258af7)))
(k 7 12 0x7fa848d96e938426362d465939ac4b9921dc8532cc66ea185ab263e1c4529ab2750835a3e50ca46496aff65c042ee6e50d1f0595dcde0a295430a54ec7e1e4dd052969b9ac4e44baa6891e61f1f53898a6c2966f0509b9ae4ea1ad59647ca73fcd5069388fe2ed2784884932bb4dcdd42f5))))))))
(br 102
(br 128
(br 141
(br 119
(k 8 12 0x126b91762257a11d3db1d5212a91272bb051cb54154af53624cbd5ca5c629662721ae829314623ca09ad26c514143acd52147412732d0ff6390eb34489f25c5663a195514f4b2ce64631cb286b2ceae8f99c40b5682935cad45998a28c97919212129590944d052d5a844acc6aae4b511d245aa5e86b5aa5c5ca124d85cd5d213baee6ea112a4485a94f63a4d5221c2dd1655cce4b58e955988715c3f57a9705b3f6820b75f468bd2badd36177211764b9b542c9)
(k 8 13 0x2d48284ba4d6b130891dcaf82c7c24492a729b8289b5089b64af42d5525e854ad622c708f47d6a5091f0c68f4b845a7c1ad26974696e14231cd647c1447d2e47c8ec451eb5548afc14c919217448a72bd82a5d372b14223d6a2a44f83bd2d522445b4dd1615c8f21d46a11464f8a922d3747ad65612b49aa4af054c452d95ad58ec516e5c93f4dcc754890cdc2a65a2e42eaa4a38f95f0546862cac63a6e0af9fa6efd9e833b1656b926e31c6716d26a1e56a905b23e67126c75488731d377ea256a57ca3a6e9b12b4391f16aafcacce414ee9baa54255cc74dc7e96f3d0a35b857cfd217ea24af850a1d522a48b28d6f2b05b28e5657d3790a6d92b3))
(br 147
(br 119
(k 8 11 0x2f4bb32417a9b8284151e9b4b847a6d92a9272152938e84e5fe8b8f823cb608f9bcad26a962ad419d164148f9ea5dad53e4251f06b49a3f1d4b8bb1095e85d8fa5d36b920e4a4ff294d528d864c4254a5bacb44b947254257a25aa096c8112e13e852ca8e975173712661884cad4630d412571d45bfc9591690b556a4ac7b26c2d63a8b5c90917384a15251892837584bd41e4b98e85d2829ba16129b0fe5253b2d8b9a588b10a7f10a9f0be4f969239ec4f869b496a8f9bc1d76a1)
(k 8 13 0x254bb2bcc9089828205475364af4107214588b4f8d55797622c7f8832ec9ba9b24a0a6f095ea845a884ad5420ff117375086b23d6b2b5483588f05b95a4d52b563b1422cd6048a7e2211e5b2a673053240f6a5c453eb5088a72a9828a92556a0b52aa7d06092a85113daa51e4153697958c913e27e4aa12bc8fa2647d363249cc1656975e8a5a7c7a8b588cac5ea22177377a8c9414f51520f25b5ac46568f08b222b54f88b57c1d8eb9))
(br 144
(k 8 13 0x2ecaf0bb4b8892a56a648bb4dbbc5189b3d576578f520c5195e8915e2249b37aa60a3d4bb1eac7123638a331e56a90ae4b5230f540d2d463f55e4dc45c8c54cad8e895a8b52343b98e5792526aa4518ff31d5e891465d98e9564acc4dd7a15f84cdd763fcd5578bb09b42a9a2bca426d77371052a6ce9b88751976234a957bfc5195ed55987aacc7f9aa971865aa8c849367faeddea113b4acd628496a6e4dd42a93d8a9125549dea1a591f4ac649524dc8c3be5609495d12b78fcb43da565b9de4ae0a4ee473f0a91aaa1338549ac3fd5277a852f4b5189525e779fe4fd0913f5110a3d9feef9ba8576bf)
(k 8 15 0xb33bcc91de5eafc2768f314bf23a22676b39f8b931ddf230b92fcb39fc4c3245c8bf519ac4dd6a2e5928b9fc7c2d5de1deb5598ef15eb55c824d8ab5146bf548b312e2a5472b0a326e8b9f976ef5092f4dc98a5abd0bf2e52f2b0a12e57a142b53152d5488f2e4d54dd673f898b916a5f85fcfd8aa906b26c7fa8d7e5caf411b577f9aa55e5613b518285526721d165dd9d130a1438ff355472b177379facc2a56662b1e4709))))
(br 92
(br 119
(k 8 14 0x4d8a12d5771305da865298c1c3d4a194a8247c4daf663050c994c6c2fd05a48972fdea20a7b2ae1b69a6717691a64d55084b9766389318ebd9c84d9428b1369713ac738c16631511f2fcc92928fc165231d1f2f42ed3e1e48fa2d3705176bf98bf46392e2ee26648bb5f92b44ca096598c9c25d375dafc4c66a40b2424e9f4bc47d0502b549818f319ab244098e1373193c157a4acbf1771316aa8840a7c4fad683277a88da562d85b3d52b998bf113a5c544ae670517344cb69599499bd4f62363d50599975362056a971278282927199c16ca2653e19c4750e712656a8b22a2047b329277a88ad266622c792365264e815aaed4309)
(br 122
(k 8 13 0x1290c794c1c31e52a0c1427d4210682abe9ba7d6a2d49f4b8a128a1ee7220c6b4ae83055e88341c23d3b2b048b15060f29f47ad58f112562358e16e2457626d5eb30afa0af483b1d9249cbf24f2388c543d8a0abd366382da6c910ce5bd05662dc9f1ec9b2cc27e0e59b1e230f0bf43d0207b36a645d509054fc9ba0b2724e9795840a6c4ba4e6b2668f08b9389722d36a15e897a46af246bb43d6612613b3b41c9d072cc8293a1c52e274b588cad8f09)
(br 131
(k 8 13 0x98d2c23696bb1425ac2450945829922a56af704a4a1579ed520f6af4d88d5dc3c324a15d8a14c54b578326a241662af1365d89f3553145a864e059a053191abc27cb3918714dd23458b52665aa7d76a18489b07b26cbb94a12771764d84daccf6af06aced6626cbb4f84fa6c2d5664f9ee12a187cd482909222b51420b65a88f48a7e23059382a5094c5164252341536a17bcac84931038a6c48a7e63278284f8814dcc43d9324db255e137117b8832227b21288a6e1ebd11e5995e4142ce1f3b0879ed02af9485aa0612093a7d7a24e7b22d5f0509d8a97a1ed5ec99884a9e44e9524fc141053da3d5262ad622c7)
(k 8 15 0xb30678dcad6b11095a2e4e44637051064d867445670f088a5e36244b57b8142b58484bad623270912d52649cc526d42f71094b8849dc9b8791b43c5da1f099b85ad244dc7c4dabc16d0619c9735905314f65d936a193cd53e46c3b8579dc2bc9d3b97ea13d8509ed370f0912d5ef2b1498784091eb5141a498b0f49887a6d5e1e50f21e9b0975a8a6cd61e7b50c248d8ee20a772fcf60b54bc9e5711548c91113dad446d09a3abc2d612223377eaec2de4a054974d59a9dc6299cb7948674ec0e27719e5f4984c3c2570919331b2887a3436a1ea11fac921294ad69212652d0647a7eb588bdd662dc9b1c52524e25cbf7ecc4578a2c16362564da5e4e28492afdef111ee0af98c15fa1433587c257b13))))
(br 100
(br 122
(k 7 12 0x263054d89b0814dd061e057a053650d4cff8a854d029b13620d134788b141919fe6ea184af4c702ea6d94c4d765a85e84797b275da8612ef09fa46520a8d4e0ea3136af409490a8c95394696f3f7f851a3491081468915ba558e2349aa848f15e41d468131e121ec273533dcd48d15e84a6c5bbfc14b9f9772546b1e1eb3)
(k 8 13 0x31c98a540caaf2ee52a109b2549126aa194c3c0f6a19488aa8662f71510452a68540cd543091421ee7e143470a14b96f3f518b728290af426e4aa91464d92ab31464d44baa4f625d36a18789b12a2433750acd762553117a0f685598586527b54a85ee07b4ad42a910f3dd2a2ed0f26b091293dbdd42b30a340a12212a398af60ebf2362fe261578d98e042d7ecb1b5ec256e46d661418dadc8da0a83aec5dafc2a636b39291b2d4b34481669131e4b1b1662ecb392c85074a825e4b1b0bb92c844a57707083cc57626e653fc1ed2ebf137b28ba938bf7faee430523617e859a84bafcbd17a4ccf6bb8284cd7665aac2542ef))
(br 132
(br 122
(k 8 12 0x4f9debb2f45ec3cc51766293626d7a1769d1215dca5debf1060994daee6e1070724f2b16a26d5e4d577131513156a10a478cb215dcdd3e214486267f2269b07b4091320e9d42cd56649c9590623c9d899fc4792b41d134ea6c3d9160f64fc449995834a3d76256970a9ccd1e7f24e1b4651752747a2c4caed37375e8bd1375aa2c8997a11f375aa5c52d2197a264ad07a990712e83afe52a3081519215066e41541262a08ff375ec9c90a524b529839414c49d4a64e05d9aa7c59282bd0f6a093f219baeddea1)
(br 119
(k 8 14 0x262892c25f8931bc448e2b52fd52c520a9684bcae2a2ecb593851a6693af44b9169590799a4eb524e2d45ad4e5a82aed1e16b271665aa2c5f8a58b32b5aa5c41e6a3296a8ea42bb9b897256a314a51b0cb30f651afc8e842afe4241e4ebb7f851a36b324e999375849ba64fe415468daf48aa6e10a2ea6c89d860abb0818aa529bafe624cca528c41d468dacc1372724ea5a67078a961107b0974ca4a533137278287f4ce6ebb00b2ff3d937334b8651fc3fe2b335d8ff51afc52e56939074ad1e04752e5d95c9e6e4742ec8b20e0f274adfe26e652832b8dad6aa24cbf1279ba528b2569490724f2b7fa8c21e829bc6d8aa1)
(k 8 13 0xbd262892569fa1e4d57643c5493b3f4b83dcfc16c9b0ae7b9ac3c4faee6e4dc5dcfc2a49d4a6f62cca95acac4ecd5eea1098a257e09b7b9472b12b4d9379aaf42a49b7b9375da7c3fe924dc44e96a326e48dff49a8887a6e27454e9687a06274d0a9a7b13409fe8513a7f9c66ab350c1c0c395cdd425991104cd1f3795a8552152b5638b50af94a369ba84b308926cbf39824ce3414441edee8d946a147aa626c5)))
(k 8 12 0xb525a4de7e951fe4b91f2861f25063a544dc147fafe4a2fcd517f252c694845b0cbf7f895a7495bfe4b0550bbc31d6a1ef372a2246f743d37290f743e92a9508bd176486529ba545d80f6b37bc4cfe43d2112959bdd36a11ee8993f3dc7bc1d2a1433f4cd0f129a4bde4aa95f823d2a40a36b531c5256a12ab58da848997e26cbf1ef13a4896916a11431b95aa58a2fc4f98ab521e62a4e49e564dc22e6e99089a6e7b26e9f3f88b2bd372990a85eb11)))))
(br 99
(br 104
(br 135
(k 8 13 0x3d46190d9dab4889eab90ff3b8ff07ba1b0d0a1872d444aa81e52a7322e862958b3b8c8a90991468d549a46194a85868117393cb15eaa70ff548a50a554b0d0a96a22274619294e51a8513790992a98688894356e5b1d3fc28dfa272774885b242774e8296428d54cee3214e2728d52a144689cc959291044c851a9d7aacc30d0a07b54ae450d3a54b0e2208d326528ca442e43d9e4e22cc529730d46a744a5511e4f73583cb0c3cae4f6a99d86b0d65dc9c459399da941ad4e11a955d9662d69d9acb354b0e5a1e4324799ca4462992325223ccb4599723c8a30b3979473946a75eb07)
(br 100
(k 5 9 0x41c4353a09d49a4e49677197eae47e854a9cb39088cbf44ed67213b88dbbd07236b342bfcf5)
(br 130
(k 7 11 0x4ad266192b7f8a71722cd87118daa41e5862dcc52cd2246d4a4dc478d72b08d59b0d532d1ea519de5b895a36795381df4942bfc4acef429374ac47bbcf2c35688b10aa718624e8553cac61bbc7a88d42acd4a03490d42cad4e2566b77966c31495386b7794959bfd5321292599de2cc5692f54bbd86464a5a6f4911b3bcf24ac4572fd)
(k 8 13 0x2423be36ff145153255cc1c0a99da942a56653bfe430d14e77886cdc54cac88bbe42222b929c5cbbdfa14a618a90695b9fa95132a58ec042a656152a577c465a9725a2733b8689530c61a96224edfe01ad524ed3d2688ae459a0ec30a912349ce48359bfdee09d9da942961ac306aa4c355533b538354d33b12a255524e94a937792309db3ced2b13a8359bfe424dc46acc2b676ef15211a3e8d2a9968a916c56952699d8a71524ebbe4e56cb38db0c9da4e116930bb3b9794b2373b24e4a24e8d88b41cdc49e2222c3b8d2979dbbd2ab90c52cc91bbd262a4ad354458d641a5449895484d2a711ab39dbfdfb19))))
(br 92
(br 130
(k 8 15 0x49ca91118da4eb51024bd664c66efd0bd48c249ba56879398da620b35b96a07b9cd3d531b88c342f51e629662228f16719272c55a8c52225ea3c256933aa9c5796ab354c0488822e332f26f270c24b87924446a06724d5392442ca7b2dcc59c87b13a933887b56d064e1ec5548f3d9c44192eb7316232b84bd48884ad6e8ca74b52a5ee20c57acc88891276627b14b8ca224cc2bd4946871419674b98a2ca4a22bb22212a9d98cae2b0725e93a4613a7b2328b48e2222ca48bb8ca6229f6113b3195a4c9592ebd2462628b13a22d2e7b08b37b0e57118a8bd097248935d9168acbc3d51608f1ad22f55dc9c5494e1252e2668f6189cbd44e8b54bc45165044e9ec50565939fe8d49cae12ef)
(br 90
(br 122
(k 6 9 0x4bcac22c7b0f66b40c9c629de5064e5250d12725d1e59a06332f256a58b3296546332b06ba5bbd0e464a591145bbd2b1511a628a704ac468662c1e4e4355d0f63c93b52cd6a727697ace330f)
(br 136
(k 7 10 0x9d9170f296f74ac9384f4d7372cd2b8dc04ac84acdd8a4ad375491b4ddef0d29617659d75154a93b22a8b0714591947aedef0704ac564652d0995845a543146b45d2e4e116792548724c21e6e4e67b1d11621a2cd5337438b3a59392ec979e9a636ef)
(k 8 14 0x59c3c41bde5307062ce4712b6830d21e3bdfa46c83c56823bd0da8c6426e45495a928fa0cbe120b33161e2a5ef29047408c513b409765e2a5ef0983843d591de62cbe73418689dc6d0f11ef71ee4bdde3de1b5116635a443dc48d2f7e9ef51a78a71ac8791684d264e2cdfe1fa83d2c849fb3d1fa84a560baa6c24fd77cbe76818c92b11e35c9c778c52a6562ec9ad6c4b9532bb2cbc8c94b4bc599df578ebf4257275391d12f2f7783ca9c9bacc23cb35498b2b3becb1b80a4c245664bcf707b8cc6e1a14b939ed1b236b38083de12254f794a34869671914b499163db160eaf)))
(br 100
(k 7 14 0x465670f2767a9ef070bb3de0e25e7bcc61a9d0ef465273282f5df1b2022f5df273a829caa4693a1557a57cd40ab352347521a9d4989724d7aef97907465ee14f2708f539662cd220d6a72cd1a23c9756cbdeb0913d8d9274be324bcaf2f602fd09d98848a3456a1c957a85da74252839da5623c935dbde0f15)
(br 135
(k 7 11 0x27c358f2a72129dacc2cdee9e9374ee322761265e9c4f2a7115a492f4f676b3a0c34117434353a21256d4b489ac3d95b52e32889e54e27448a128d59bd44ec9dbdc5ad3b8aa56524ecbb2542a69221b299dbdd1a1f4546770d3149c94a4ee6a62c641165dcd4fa5061a7a98b09145a1c44f307)
(k 8 17 0x424a92122f48329dfb0125e222fd45bbc8a9317e93b13b312622ea9257898cecaf525ef0983817526578399767998c261a8d21a29695038ced31869eb2f8a87d2bc408e29b89dc6cd69318a1c4c54567623c71294c51ac5d141869033b498b3578a70e30d14e499166b28240a568f2cdeb2f848255559da048a92a49cc5fa17659aa42ed1b4ae9e7fa4c59abdee1eb0913b86c6c7fa2a4ecc38490947cac3d61222cfd46cf22570949c86c6cd6a713a255523fe2a48d274bc3c8d73b454438932f4d6a51025e91b88a55fa15465126a50a54987b5e88f7acbe12ef4b84ceb69d98a1e52b22c5e95ec51162b4c53c93b0ad2dcad1ef5979ef0914b1eb2b4393b0c33116647bd427434a3e76a5c1d2a4adef151274a8539cc22e5e7bce4978afadd7445c9c5993e19c8b1e54f4b62bf50719)))))
(br 100
(br 122
(k 7 11 0x10d5a922a705dce52220411b5b9c9769196828d76918cacc28caf83a5608d3088d40a8c40a54a594f4ac95add1951845a56b721f194aa45662d4950a39da5e1ad31a5a568d2ce9786b2ce9695a454f15097c65270ab2b5e92f3bd2712222ce32b5a92f28d1a3bc51a344665e20e5687a456610249cf226e7788395cbcc28f12f9d830bbc77d6cf60c27d404808fa43a0e5697071ac92780a8d5b09)
(k 8 12 0x12a6954cb4bd07d5ec248dabc1a6568d851c6d5e28caf848349ec153513d9317b87b1062348151ceca590651cc62aaf0e623c54a8cd25e8832b67b57c260ead276328f73e85495a2a4fb3b86887808a910948676690952467628e130710a2368512aa996c05fe16b210ad51849a35439098490aa4a58a39dc1c979fa848a98dc055eb320e2b421516232a9214f69509596891122859eacc4f63621d058cbf4459525b8695d89d9a54e13b3dc355a12285236254ad9d9a567217f8930359a50d5acec49ce61e5053eaf41f65a1947d21d26b321a3d92f16b21349055eab612ef))
(br 128
(k 8 14 0x424212ad48af428c186568707aa8e569184b141164253230d0954af54e0ff5ec84fd095a8d7b091ea7ea360919aaf495bd6131956a5c4ad5a62847c6c30e364ba9cc554c1450c95a3dea5788ea1493112f577857824d23273d4d649ca524eafa1d2c49d26528897acad4e2a48908554a1c4c92b42a44c325a95bfc97abc3be9695a3246512f5598779661667798695186ad548af44c75fa15a59cbc8392f599ec48d4e59a2c24566bb0d52cc9098a59a442a58a874997a0d697166897acae1230c2a52648b144751e45926ef062a4d2257a9c17d22224a943a1221c851532d7f98657ace36b5)
(br 84
(k 8 12 0x13b878af8cc849d87184861d241a55a448611a6333b908a530e22b5212434a5a77195a8356a22d62b3b2f43dabc618c35ac442bd493dd1a29d115ac255b0721a2b52e25652c24ff0b35293b6188d2b495236b37fb563242488848c652b84ab60a292554b38488f2cc43b0e22ad10e2832f848529fe61a2461ab6430d0ff4a849a548f5d8876194b46c3fe4221e12294878dced67195abbc46488cae1241cef20e4788153c64f206959c648dbbc3dd278ca4424d4eff08f8394e1373da443bcd2875990720a2465eef49c256ac5)
(k 8 14 0x3dc2b56b07046d0e2568da1d5a2328b4ac756aef1fa4888692a21ddf1d5ab14127195a807193c84d6b57a828c90c3d1b0d0a34851b190ef22a5da4632868ef257192330f7aad5662d4af1ee1ecbb3c83de93115ac1c485115abbc8c8af4456a2cd1105dcde0abd77905242b525e4665659882a6e8ca3cb35ddbc8c8bb3bd2b829f4d57aa455a1170714e59a0f0f12f3dd061dc83106b330c6477a22b510e21d065390f29c83598990f795cb44c95b3b0992b4f22baad41af66e20d271469788cd6d670f06b8790f2d65e1ee0b370ad28d065a95d26e53ce41ee6e418a322d4f2782cadea22c4e54e6b0a72cd164ec2ccad0e2a39dc3cd68d1ee35ad60e4e456a5a9bc9c9c8a72b64f0577a458b09))))))
(br 123
(br 104
(br 84
(br 137
(k 8 14 0xb37f9731932487892a42ff4a57e4a5922ccb9325260a5cdd2a9ac64a8a1f291fe6a97325092aece62cdfe6ac84ef4915186a4a0d643cee8d085a8afcc9948949aa770436ca6a9acd23bc3c3bb243b87786afe433b1728689bbf4254f643683215fc449491b0c543966ff92892c3d37868d521c4a98a4a5aa69ae8b309f1dc8717e9b9ec82c3057429aa9b0a08bb9fa76ff929aa6924a25485b29376aa4642a110a4a87d1acc5398958ee7d07d4292a92a844299246acc50b1636294c317e3b9f41ecfaa1142b34e86b30cc512128c9161a85ab2d)
(k 8 12 0x20e86afc82850a463248656143190a1142c59bc153622c6a9ac50aee0f2712e43d425991113b0f5f94f46c4b89150cdc92a744dd42b32521ee6ebf8c89da5c43e4a2770f277219ba8443d3750acc9dafe1a1e4a48d596a768d0914a9378693a1ec8b6aa849dafe0ec3092afe1a2334f10792a1b3b3b8839fb192667ec152629e47a1a4160e791fa9721e999fabf88ae41262cc429429b16669a4c860a12b90921508b91a693050775f96608b34acc9baa29b50c3e4a43c314a89b533a0cac428bfaba77291059597e186354854d8d2a10a5598a14dd5c6497f3b9bc861a2d68b52c4586d4dc8c5f93522d670f1361768d478929a4b959a4c48527a492b4a87b1766e5686924422e6e526572192a8632ff))
(br 78
(br 140
(k 8 13 0x272b312abb2724692b26ccb5fa942459622250a6ccb5d850a6d7b271962847d2a695a42a55f8a15e89b1674d9225912b312847d5d892a8496a3490a5a91099969f452d3e46a956713047a357612252a35662fc4daed420839cacc0ab31564919baec52afd964e44895d7aff0917faae2cc9b5e94f15c9f8890d282a992546bfd962f465d4dfab90ca3e88312566116832fc5296e22136bf5e9114944a8bb92c85422fc529645688352cc50d2a625e42a107f468a1ce54b41acd96c3)
(k 8 14 0x4d97e598ff50c3c5c850cee1e142bb9389dce5271873592c1c5ca625665a50ccb0bba19420f62ed233559cb652077468591e536bb2f4659765649998afc1332d32d1a26cbb5facc25263619272ed22504929ab591ab294da842a83baed1ac990c4c43d722fd86224b94845fa5a24aa190c4d362cf131762f53626d86a193c44226794e4529867f176294b965a344292b5c9113c9254ed332832b9c8b2964891e54190a6d7e2fc23572bb0ff30ca50f29b9093b9ca14a109b9ca42bd8789cae5930d1725985cafcb3878bb11ab30fa2eccb98afc2fe62b917690b2626fd))
(br 93
(k 8 15 0xbf0b37fc3cc90958c84a9430761826d3e59a64c90a34aa8a6a9e6272d00f33742850a15330d988a11050d3251e48550a6cbf1424953742acc1429b9b93782836cde32cb7f90f15a21543376180d28d59a64950ff34a8450887d155a2361335d7fcc52a26c568d28d6a9e45f859a1c694696e1fe7916669265368589c84284b3878a1af52d8285ca34878cb64ca426459d4e532d1aa0cb2d4b8a1a6c969acb38789aca5420cab32dd9321899290c928653358385992665bfc0bd47cde4e46e260ad50a6c50c4c49acc938ad9bb2dff21125266272d8ca44b3a721ff0fa49325c91b13665c9cc314f49a2265ae45f9662cd7a15a59cdd96ff8c84d93e59a64b91262cd971929226e1f6a6958c932495315ca5c3492d3fcd54c9315cafc51843cd4a359b2626fd)
(k 8 14 0x10d95adc42942b322286a4695afc889054290f25a43642bf9da94092a5d7b219584657a9183c9c4e52d83892a1a8c919435373321b3b5fb0c10a2156e59842acc48adcd55089b5ec3d1912a5090a5697a21566c91aa2770d136a13686aa6d0abf90885095a156e5e9ac46d6e514853557f310919489b2f6366aa8428479326366ab144652225264a0417d931b42ace5a314bd324bf17a21566810bd2ccc58c8b3878b364c6c98b55fb13))))
(br 92
(br 134
(k 8 13 0x4bd968dc649dc3c62862b2d338c89b314d587c241b5921079da264dca61e43ca79b63217f511370f0a197a1f1984aec4e60a878714c45050f8aa851a2fc99a22a1911a2c150f4d8255362669565d0422e62a0b24889419cc148397e50c3d6e2bccb41499cc441667110cb9994b092368794246c5d9164acb75798c56329d12b4b911829194dc97a569b9b44ad2623d16314d54dccd4211ebb0a14448f99a6d7e08d5d9dcb30775dc1c9b2fc49846aecee234930ee8b839662b45d1a4932bc52a5d3626d7f510c5454e29288b6aa861ea90af314256d5a0942a9848408a10979bb2ce3510d51aa56d452625645b5542a99489ba6695d444ae9e7fa04af106368d22cc8b2ed3230cbb20e8b11b22d0eb338a841ff519b840c265e04c985ff519591d99b2e3231499c6494a6e999378daa622b5)
(br 149
(k 7 12 0x2f5270a08c998d74aba55265e90950c1c4c62a272a0af612cb2ae5992a5085092315106b365884ccc8a9c48aa44a15ec644884da860e18aa10a148c4e122cc9312e5faf4122974d966a18caa4059d451b072a2cb27608f2b6a29389aa65223483aa4a498a2cd52a132e121526b2924a95240a3c20e8240a92b309396d3e44c952a5264586759a84455422275d05f21c8184a274b0b0a0e9f1559b2e32b5)
(k 8 14 0x499426b10f2d5264551d49542bb0915097e23a6b11e91a3abb5ac4442432577311925ab2c177235ac462644c36c644686d8c88d65c548ca26fd0c9898c983891a8632849137eaec1dc9b0675d91545c1d42a906522646455512a6522528d1114391d45aa60e0ce54942498a11029f08189a4cb74b26e8b11e24d0e16c8d24c8723e26bb0938988744e6e5445dc265ecb8cad692b30548bf7ec4464a4709898c92741e4a145aa60e26cb304f1cc40a5d364dc50c1d16a91224b966097c54b64bd374cce68f25d9621293c1c4b942cb45d4e32bd)))
(br 100
(br 134
(k 7 13 0x145454549972105b98b3b4ac95a74bb051cacd2a95f8bb2d44584a9a51550aa5661764c45fc856e9d2329488d15a6990ad596ff1461ad522f4b52ec1d542a959820ca395a749d942a927650aed7e0c239a8c1c68250aa58a264a10ad8c8ad1f4a15ba741c48ca050eb565c242f906628899192a61f5b11346952bb46d66274610fa5aa128113a1dc654685ba74972355b2125e99a4222c6d8aa8596af)
(k 8 13 0x1fea31fea92bc9b8a97f8ff57acc2ee6e958e64845dacc28cd248c4acde424843898a4aa8e56a907120546bd7fafc12abb11eb59088aa3ca13157a2cd5e28447a569bacc48af61205acdcd249d22bd02452abb116b59bc842457a22c8f2cd6b2b7fb2c08598942a32ee4208c9a51e50a8d7a46450c84569cc43cfd3d9f5522d45b8695d96a11e4badd23210915096a09528523194e87d4baf59601cd231911f0951af44243591f1951aa58a4b51521424484a165a23262a448765ad44a88d5088f21c7d0ca57e4223ea6918caec968969ecfa29234cb58aa92be2a646ca6961032d4c58aaf59c4c5a9464885786b1472b84ab444cf695b155218a9118aaf15a23d8b095e9290b516b29a89354a65a4c457923298ac4c26e4dd5389a442ee6e8707b8991365a52af9a823d8ab5226a395c256707))
(br 84
(br 98
(k 8 10 0x2847112b5f96a22d43373542d4a1479ab1313630c1acb3a09a56a5057e44c619c44391644d370f10e619334d9173750c34524a1292b546e26045b0e6ea123a4dd86b51868eafe1b110ff4d93761941136813c87facc86c456a166ff30c23dfe3fd032d11e44d02bd2266188ecce1b115f8a3244af0f68d916c30ffa4828e56ff9291b89a6c2829ac4e364adfe1349586a1c4891622d862ba8f12ba891daeab48e8ba8b4dcdd4319)
(k 8 11 0x30cd64da850d2f4469421021a542489ad6b09061ad61b1123a30c3d91f138c8a10c3a4a048f849491519b94987c24899fe84a4c3fc879219bc7456e1e22e6f094389ba2d86a11378e845cdd871186acc1ee321ee1a528a10f7072221ed43190909ee770d618a4c24509258888f2b449536a190c4c26f2b8487b30c429429b90c34958f639843ca33e9ee2608fb29a47d7f90d13f3713e4ea6f132561c47db2bfd361374b9ec89a6e436669b61c657abf))
(br 80
(br 132
(k 7 13 0x4398737061c657e9f25240843a05498381fc9d18729a5a6ecb10a21ce3079a897b2c9d4dc9aa571526e409febb8cacc30c9f5f91517e9ba1e8a97735465660bf4298c8a9fcb70579875397a5699c65970d0b75a93a1feb51369d8c88f177372760e276296564da5c9092f4de32bb4561a2742048f5a93b130bb9bc344ac47cbe2a9389130d2e4e897a949b245771965af48993695927478ff5e857a161ac5)
(k 8 13 0x22cbf2423facc8ec1c244c34ea0e12d52922b51864894b2189af4c50acabcc3186a51965b98b1d5ac34909133fcc38a81a5fecb196795d889896d4dfecb4888aa441a64205b65c552313122165a3c84d2ff22a26d7e26c93a2a8b25d96c34e8af62852d1b8984f923133fe5686b14498f65d8bb52856cf69761afc8e8ff34915488a9a6f270d248c4c4dd16ff9091d3fe1a20f5329448c4c488d2ff24e4bb0d7acb12f8aa968d84561b2f2973746eb24a461a745dc363a2569d4dd1b2961ee6e1ed3a8d984244694e8cb4aca5246528dc54bb8988321c7b19715116244f6bb7facd6b19))
(k 7 16 0x32cbf17e9f0bd659668384de3ab38c832e671986ad4293134356ac505d92238c648cc356a4344da1ad508ccac7b26e1abd5f824632bd08f5e8fd59848a3c2451ebd10213a40d2ce22975308123cbba9cbc19577370ca40a2b2b48ace320e31986ad596434bd13e2bd66b5052c95c6596b559a455a2cc5faf44f966b508f5a88d02b66a87659074ad0ab5598795ea458b09))))))
(br 126
(br 104
(br 93
(br 95
(k 6 10 0xd58ca74349373553212b2d548874ec7425a95264a99b896a65aa196888a926e99969f53b13089a15325488ca4c21e32cb4ebfc3e91a13f13444aa44ccb444ce232cb4453ab9)
(k 8 15 0x26c28e3291043d1d37899138dab4b924a9b896c9dde0b74dcfb2d89aa41524bd731d8083baa426eb3b2ea2b98991307fd2626a9116a4ae60a2cc1de5a26f2da4c4e1e3544f89ba2c2566e6acb536478aac6c4acb5de692622563a2b46aaa49d152959d8489531b1aa9d5252d899dc26248c6c9d4d82449d3b89159cde2644c54a55fe2273749d7293136489fe1668b5c8874eb2e328d12a0954ec643ba22b94d859d0e4652a82ae421c91116b98cc9d9649c1ae331b1278291b276329b0cb4a92782ae44aa0aff778653fc96d244b51b4ac643bcfa990fa4ca744453e49d96b989a5c659de2330520277c6c8ca7536465055c890ace9b32cb30bd4d966275971908f909332a60aef7f89d2e44ea6c21e774e89d4dd0c2a4ee26c97778b9b39ac46d364b5524e9f43fd0e1551b9bace26c9))
(br 81
(k 8 12 0x4657aef2761aea66a88298b198dc7c1e54e3bd1b5b9665fc74778b725a978f877a5e3647e1e2364ec7c3263ec50c912e64c7e36b720a4c92d0812452f1b2763213b190e2408d31f64af64e9b20a2332746d0f5391b1aa25e371915b478a78dc142049d4d84e9ab6753c3e3e415de1ab1943c9fa1f1f5fb0c87a7e2f50f0d65fa773fa392d25a9b9391f21e8cb0c1e6928c992bd2cd0243d192fcc94e91914e629670f2fdaa2dcb317a5998a1e48d5bc14214bd47cb35bc3c3593661879265195ea5c2463e5985ba453f62b263713)
(br 141
(k 7 10 0x12140410564a6cb3a7c643251e59936465115ccdc465720aaa5632b94b992ef01ee32b9232c34b825d87199784b52ec3908398c9488d28cbfc5389529d2ec3095a6a22b982c7c26d6643cf2172b730cb34689b0e6936487d17261c7d2f13)
(k 8 14 0xef2fc4149323cb630c7f973053584b4e64eb2537270ff5985cbbc53c9c1adde53bfe32314c311946ae4a48a1c64a4cce3eff8289ba6cff64a2c474ff20a8ca22b91729b9b8c33fd7e1278893b0d545c9e32b920a52e32ff778bf17eff09dc65053d916b917ec30ff12ab93546a9d4f2465114ea6c4157261cfc45882ae4d6355053252d4dc9e3e2773f05b25a7b3e89fae4d74b89a5c2fcb326c8b7f88b5c8c3968c318a8b045a557262a6c7f9aa4e8d596acc5c9febf8c8bf1aa9113a9b0bf4e9aac30796a82dd166b0f29b4a84a9ed7e5260ab98f919061a1cb6398ff2e4ce1367320a9aae4f34920a3596e6282db0d3a6acb6270f))))
(br 119
(br 84
(br 95
(k 4 6 0x17a9b1fe445722f5369718a7fa8c7f972bb)
(k 8 14 0x14144c6484ab449c8b84b1424f11459115dae45698a12745c4572790459231908da5633015ca3426c25f1b425370113684ab57a2ab1112b0109b2966b528816a848c7c458f68ec452b191164892788c15729712146c4ad3e022371d4447f82774f43d06370962901237115c84387fa6e21e37414991b88b1488ae493a128e972244a550637014484bc244de4288972282aacee125b2669784991f219ba4ebb089c46824dd1347e431b568359674b035a4e4e1ad2f3b12a5997225a912e51ebb0959b9aa7f94b11f2711f335ca2c1fe692452a4bc35d048fced4e4249da1ca52451e19c33a44875988b04091a34a9eab3b5cc6e32b50fa4d8ff069244ea5ac6c5ac2492a0a7d8c91b2cc9b808b312e3e90e7b1272431b898bd2ab3b849cc848809e509938909d489c96369b56849c9c21d66424a0c4d271b22d8ac9))
(br 93
(k 7 10 0x10112b1948a5c6584f56888ab45691e59a23194c84b88f938b38da4602b513b8988b19d2a11a529ac34a2265a552e0d632c814ac649b840a564f115a8aba6e4c64e9311908b46cc64ecb01f6328b93c460a4dc25d272f44d115fae40fa9b2ce26274bf2cc424554686b4152223c7d4ea6e3226e0220b1946ca4c4d72c9)
(k 8 14 0x2fc7f87fa657ec508325e321664e9fe8dc6532bd11d9b848a7d1d8d8b31fe59c6449c9746d26ad314659662cc23e4ecb8c89332d5a62a461225c1aa872467f1d30c9bc2444a3228cb6658a5a5c4b479426767318a8b9b848a2ccb6ac9c449414f445c642b6424ac75224ed3d1199dacd4a4f42064e4ba4cbd84c6e02197193144b8918dc4c898ad31425d5acb939012ccad31637092822ce4250465c855a6294b22cb332e32ff64827b014451949ceccb22227b0112a40c649ea6f1113d80a224f53b8c99d271b097a26819d91b4ecd647c4452a40511425032765a5c49ccb8491f12ecb0b3499969123e49c976592749a063212f1b2863598b2723a9c91b8cc7c21d2e93b2e0248c9ba7b1b1494491b4de332788a2d72b5)))
(br 128
(br 84
(k 7 11 0x9549445977354645391f44c8fa264593735465729723646e3e46d8a27f1f5c89da1c9123a4ee1248ab422e7eb9478852f445a36871168da44a5ae54e4ec8728c44e6ebb0919b8506268ea1e7f1b59ad44d65e9089b2cc5396721578c518a9b26e90a9c4866e10e57d6d3797ace1249caf46c5d95e8dacc57a821ccaf9a83995f35a2ab426ea628aad9fb1626c90c32e6964bc23d4b3f519092e484cdd76bf)
(k 8 13 0x1964697e176658bb32d0e8d1967957ae45f89bc9d132bd1f5cad46591f2ed7e23c57c4d1f27c236a54588fa2d221198fa2d5ea71864fafc8fa3208ca96a72744b2d6a2d4cb64c846a88510b09648a72e46a973190758d91b42b255e2e4bf11a5c8859bb2576172356268da1c13d8da14af4385c9028dabd4f2f146204b93555e4fe371f052923218d91d424a510956a44b95dcdd6ab324e5793711f44a9ccb1194aae52e5f88f27ec521293a6c204854daec599355cabd9246c57b248f91e8d9132966eb30a59398625e26cb2fd6abd))
(br 101
(k 6 10 0xb5226166b590c6489a0a17e98c4d7627eaba3282abc44ca8917199baed665eae4274af1434de4e2bc8f7fad6321024651f1031348abd663fc9100d28f90a74918caed7ac9)
(k 8 13 0x126bb122af15f312c22be6a26b0fa4a32097a4ad622a91192928fad61e4c4545319b90f3bd25115d882a32879ec9b12f8ca62bb0f6a757acc878a4923194452e02453727a19671944449e3226e0b3157af488972325462b5094841ee7f11548a932498ae5762225487d64aec64909176ff54c8430cff44c4d987330b93d9370f548ff51af632bf14984a2243d1b32430d168dc463e8c888a642463ec95182d5199cae444d2221502c95788da33132228ca6424e918c84d9278ca4626c911313949e630509141845926812445b3cc657220451a4424f1948c7c24f414092748c4d92af5e81de7f050af24652c918623a61843acd733f5a97f11127a9847ab4bf9f92d09dd567e4dcd5a4d06122365ca92b52fe231314657916504f211b35893a6c8da3e26916497e18452e767fa4e2be26810b54595f11a4c6552c5)))))
(br 132
(br 90
(br 119
(br 141
(k 8 14 0x3145389913762a3256aa50eb3166504a755e1a13f375058a29cc52cc475459b8b39ecee02852421ad92102b93143392e6b0d28725e348c54892123453cbe322cc5c95a811721058a4486956aa682471015388d5c8a0904656288756b267609948913192aa59c048990e19c9735ae42143594616d0ea9a0b16ca930a38689159af452d662a454a3c4dd0eb3569552cca0c4c9b92f3d5c89baa58b1118a9092144d2224e4bc4d7249c29f65c396c598a918b2751854a4ea32d9177314635a5d0e14e43cbc4ed4e5b92f4ed0ea907947aec4be7644ca321e83272262065e45834932abcbc4c8d33b359464ed0e978c82ccae47aa45489d9ad2e1ad772f059a1d5221c6b4b93b5dc866e0ce6b09b95d35568ce8726e465134dcfe1ad2ebb09089f9a9966e1c4990d6539763221c9729e568b09926ac543a8e96a1)
(br 93
(k 8 11 0x8eadd328b23286a4e97202246327aa3c7aa6e7f8f58690143552bf25e404a5c666e204711ea690d69183acc34881398349fc9da22730e6932228f54897088a77373facc7aa3d22ad0a5cdd338c8bf8ea2625c4991e2052ecb9786583cd0489d552659099a5a6e4f88d4b9ac504912067a1eaa4d0626245112060a8f93ae490a66296a0c845bcb62652cbf0815ca5e5e16f89cb486cbc14a7f5fccc458ff4b838998970ca7f9fe971947412297a589dab4bf4cc56cfd4b7fc866e1fc851ea28c6b8c88f2e6266f1ea8ca5c4f8bd244c3478a6c15fe505055c91c4084b9166930c9f9b95510222cf251c65fe204970d68b5cd2e4ea1)
(br 147
(k 8 12 0x3fd42a30ff629370a38cbfd42830ff2d8b90baa14b834a1c50c866e285861cc97043a5d425b41cec0ca7fb143c8ad828ad2650ea14998623c2e89d2aa8143a840ff2048e5d50a4d2e23cc528261a84628695b55518634d9542ff51cac628a3205422967312ea19b89da5d726b047c6442c05fe4645b6962574baa843cec34887a09874b8cbfc358654f86b61cdd421114fd2d8a324aba9b05019dea6b8886b0a2409c435a65434b5ca2c2e49d1fe0aeffa58879ba8516274569425c91c31434a84ff374984e92f54d325b1538c88b4c94264a0c39cdd1e20a90c6414b01244a12063282d4c43a4223c6b488ad6488750cdc488812eae52ecb)
(k 8 14 0x65a97370ce43cbc5548f5c98a242a5a0a6726e8750cac47486c855a1754244d7e2265b418a0c355b173133586b15a5c89d2e4ff5087f92243a85065b9592b10521e56a1458bf21c404f54797250a1b2f658264815f9166596432e6e5c9ac4e834974877f8b94dd2b3fd16294872e52b65a86969709722e7e242314a196c4c408815998a275432fa589d12e8f18a25d42ff1424ed5c6289d177484d261bfd434b95a8c4b8bf14241a5c3147fa85074b2d849ab48f152c511549a845c8bf5090e9711e628a0a3a872ae83b0cff50a8e5611e86bd4c5107418ff085ab95733b0c5051d9ba1e56a1458c512f2fd330d23ca111e62a1a4dd0721d428b020d7f0d9d8e643a5d9733))))
(br 134
(br 80
(k 7 13 0xa312b45a1c32cbf4398c5295e2cccb439fc45b14b70a32bc872fcc62cccb44c8741cbf3f85994e83a8c99afc57a6629e372f8c91b5bc543d4b9358a353861a8c879584ad73352de2627e45a1d962265bceccb27e2e4cb99cad7e9726644d072fd4a1e51341cbf30e6a51c3597f371465fc1e325baec5f89bcacbf0a322d8a47457599c4b703d5982d8f55a6943843a26715c90710e45acc5192e42afd86a9)
(br 128
(k 7 11 0x12f4ac5f92b53c8c548a92e49dafd2e10eb32fd0a0e6bf5e840845a1ce25ba5d973f0cb978cb898cb91abc54972598a95f84b96f3f4bd96bb152579726291e55c54d1c3588543cdd660a9aba14bd2bd4f1b)
(k 8 11 0x23c43a9c2150e44acc5e8bb42afc469525f9aab909bc65661ac972ed7e12f192dd961325bb2d924dc2166e892924dd1329c5395a699d97abf54c8428ca7116a9628c90a34390745aa5660a38391ec506951a9c5282ee6e87b550eb342844d76b91729ba0e53a2dea132870b7176871619793743a5d3229c9764a2d967115e14657977195987ac657e25e6a9fc2fcf66a8bb97c65964647a88329d5e14e7349ab4439468a976b325e26f214be32cb648af1764bb2c978972ed7e8985fa5dea29d1357a34499962bccb24e5e43cbb5fc65720b634a8c21469438389a54626e87cee26b3226b917a0a734ab4b99dafd5281)))
(br 89
(br 140
(k 8 12 0x224811c454cff508e3151fea90a14e9ab4b14690a5e486460d59ac4c40865524815c8d552cbc2d9464e86d1957226443a05ab07a5abc10349ada761475b17e28e2690ced5210213c675cd245e88157937274b950cd42fc4c93d3a6ac86970f14e2f60a0ce932f456a84d64d50e24caf2f6722be2a14e3546943a4c89a85531b10f499ea09aa7b1390a646a97349a3871284b90329ae6a90a444895c568ca34996879b835a44871aa19671438715cd260ebb)
(k 8 16 0x2142ecbf9a952a1292176cb9a952ad15e2ee6a4450f2ed52b91324d49a995222bd7223c9ba8288c6d0a46cb954b14486465f88b253231726ac4c6291354c6d0e59d2b2fc91a96142a32ec95c6d521532b5258a9aa1c3155ea797891a7e8d91b95a1dfe1428705694b95a150ea32460b9224ad9ad2e26af256629134ad531ba38870fe62c6c8d93d908ad9aaee6f0125e95921879212272f4acfe132489733f43d8af50a13f913a58409fe9201aa6956a1cb95d833a26b987d255255d8a203232854b2464745698b231aa2848d40c4e96af0710e301438875caec44d3d9d8409426aa1c6aabcb9a58b95dc3e6b07))
(br 94
(k 8 12 0x24ecb0998812464e8f65c645488f4486b0b79f8978a52649789d4e4e8f6586b3fc8f5fc0429cbf35832e67192565dadc2443dcdc4e54d489335365c9d1ef50618f6978985192ec38c8bb07f9ec9d07031a2e4e187372a7274b883a6e8b1339b889d364f535dc659649cb717499808a0cad13141534f737127a9a562ee6e4ac5d94d93d4d3731c6449ca597737908bba989728e567f226938bb9b8a395addeaa1)
(br 84
(k 8 13 0x26ea108750a9c34861cdc4b9465dbfc5dae42e4c34b9472b50afc4789fb0d421ac3da3c0f7554bcac506aa23e7e9584790f35a0495a4f11a4a4c5852b4645fc3cce17f3f0369eeab2b4b849e928f5da8572214931265fcfc44526b924e444a18da3d8b130e6628a15c92123646d27295472b27646451cad8a4ed5a2e543134788b29e23e56a3276224ada5835ab642236a5ae656930959752e4585d51a854e186a125e958899ce7e4adfea32ce214a19baed7f0105dc057e23c28ea6499ad5a1768f5c8399ad2d0f635a4c28ea73b2968b6282e5769f1728b508bf14b5c98a8b14e1ac8f568c33fd4214eff62a8e5707)
(k 8 12 0x23c852bc21ce2a112e23e4e49c4ba0e6e4dc8f24ea153bd413d93d2d23b38a5c9e5626e388d64153d5253747c9dea0912664e8f1fe938ff49c8724ec39ba8632cb1214988b7a895bd55a4645dbd57e25d19149a090327227111059392ef5081838818993f11346c9c5f8d75780845c1d5f355c89bc4d071ea3d626283010812e682f595c9c8d8b926ebf4ba4e0bb9bbd4bf90c642e61e5d8938932fd2e5dae626256898b930d7e9726ebb14b9b94b2ee262e65727809374a422ce21c576b983cd54215eb92261ae0e912322143da37278992752e0ea111b43845a368714b45b0d4252c8d91f274884164e8b5ccad8a9f))))))
(br 93
(br 92
(br 119
(k 7 12 0x23e0a811017aa762b4f28d26a7a97e266621e43b975429d0978987ac4d924ec98c4c2059607d206c69da5d272f5fd1412f4924ccb3d4a1324f22a4ad196814c47a949248baa18283fd2e2824f83a4c4c94a4e8970e29f3e92940b2c86bd42a4fa468932353aa15fccc7a93b32c5062a1e66aa13d6325949d94265cd44d626f56485d2c22ea8493c440ea4fa3ca193bd60a91)
(k 8 14 0x234970ef0fa488d26d5f13123524af43d1b0708d24411b67389326ac3e26f50f54652ecb087cddea658911367ac3e260fa7983a845244e8f2cb3d68a10250c1e6618438942f587afc2fe024144eceebf11a50a4406a9deceaf2866aa4c3e2612343cee47a34bf21e2e97ea183aa416c918984c8e2358af3d50e918c80af3548c4d420fa264aa28e43a6f1310f0748cd5923d448c660a2bc3d8c349246f508d43c1e1eb3083cce324d43b93624c4d966af469072a499a6d432309d166458ee754db24165469430732e671997827cb31dd1a1667a8ee8da2c8c598eec9898979e4771aa811073d4774693654d1432cc250856c648d3b89b1373b2844db2d0228553335f8a92fc505514692ed514b4916613679838a0a6c77898815fa4c1aa7983846b5626af0778cbd42965e1dcf5898a55fa861f0d))
(br 100
(k 8 13 0x226a12a615389a3d2212382cdc48c4d42bd142274ee0fb1913f42c050d54afc8c88b2848c90711659cef2f24299cdd365ba761a214a9a6426e1a9d1194362a82a857acb22697a1e11b26b2f3fd0b013d50d438508995e91357c348793589bd68e4645152142c042f5324d54254c366e21f370a338c360eb310d1f53a049cc4fa9d5f848cd481236bd132388cb1912f2fd2142c042dd2625e9d659135ec34f54d832caf370fe48c1d66194f52268517e2160a7f0f54660a0cb869f45493a42a6d7f3309d215372110a5844e8fb19829137aa4542ef)
(k 8 14 0x43427e6f2124423286a928d54ab44664286b2c4066e43d0e0d72343e0e43552b309e9f92d232cb24643e6af54f821dea8d10a9b14651e4221e1f1959afc12f49d3712737a455aef13659856cdcef24693c4d1ef58282450d8989180ab41193e91e9156bbc9194a3e922cb4b937087cd66e17e1a4d5670707f2454b011668391948c1dd6e9d16e91c362624e792470526a2a64fcd4fe87c4c3f96e0693c9fcb74784e97537219bbd413b272de268389ac1e46123359b84888b27d4a798ca0acb07fa3715187358c9ea0c30be61c54a53cc644d637379792d25a9189897a6611e472764f15267353d449d074793a41d190bb277f8cb2d519314b4b089d4bcbc8ccdc9ba3244663272333382bbd42bd)))
(br 101
(k 6 10 0x20ab908a922753146d5ca8464c8464889a5e2e60ec99a826a755c9ab07193578c90511348b258ab3097ae63245442b154218a6f41d234cc8996e62cfc8c8792669d22caba053662cbd930d)
(br 89
(k 8 12 0xb92a47f972912b61aa5cc66961aa46d9c6aa2c51a6e462334b56e1ef52362b72f2e71b6488b28c6495321919193144bd218daa43090aa387c344bd1b8c890d1c3545b46d9e4648490947230853150f1b13531567308814355242cbd930114b4146ac8e7e1527b26e1e0a93dc3d4e4850548d3b46c172c58286a8ad44cd5218c9934b0d59a8c5354c21ecc526d0a2e4d52b5530fa3c4c28d92284c991889a6c355490c254c350e315473b87919172464a96ad246493a2641244f8c9ec284c93d932875c8264a92d90e8d6acd69707)
(k 8 12 0x5e947010b99787728e460793bcbd930d2b65e92346cbd80891a4e3161ebd7a84bd6cc911628d3723142284c9a7c6c324438f2b9408c52a5430f86a9c2a5925e91909b2dd352a61ac956820536c90a73d90d49d36bd7a8569aa43e1a465275ea0c244975ea1a28519105354ef0f549ec43ca1549315e8308a154c3e1a9b5c8b9244a117226c7b50c9c1e4915c89b1534da149164af43d8a70a18d9726ac9d36a962c4c1aa912858a106a5c64a111a26cf250c3d7211340592ad0459376787ae464b1421e7b1365d5ca855205b98ae418a795cc3c26d313fd5a16e9124c7b26d72122b962b257a284629425c83cae50733172315432326622a832e454b16760b93cccc40a8d36c90a926d5a6284d9e5722b426cf2b940959214a950c3e1b07)))))
(br 93
(br 135
(br 104
(br 137
(k 8 13 0x7d2cc3b9672921a9492907d94a1a8c9dc15c2e9dd36a1232bd3d6a29d2524a50a514d51ab0d15146ca5193b9250775c9fe79a493f46c9d26a828751b64a495294350a4ed4542a91423d5221dc7aafc712dd0a0d243a64a11321cd9210eb334a144c8b7649aa912a67e2cc59a14a110a4895277142bd8d84fa144d922772f46193612b7548a842649b50bd4f22cc3248d4d922770774da844daf4468774d932f54ec842a52a152774283baa5aa054d253e9fa642a4ee1e4a94fa14fa26413635a643ba32d53ca7c1ddaaa917e4d8ee9da1848a543ea143b93f1b0853e91948994810ee9d5082e843995321f50a6acdc4c9024e8a96ac1d672d)
(k 8 12 0xc91e52514592a04909523cc343d5223d4f2b90ae43886a4b1d0f2f53ba7488a5a4b4969273fe425d5092112d9a9e4648473c8fa958c8914852d172790f21427990a75ea03cab54242aa4429395165e9d159475425e8ff4289913a4c9e5eb2186cdc4d9723fd054889113ab91724ebd4ee1fe2a5728d324a4a4264972f543acc3c9374950d54886a1d3a0f2872229d5c84953285284428f2a924a25d429d7f850836a1d322641fc9b9ba84f3210996acb450ce22e51a234874da75eabf21a6189ca327920a9d9ea50d45220b9a486a8d55ccbe760eeb93c9428b0a18e8a1618792fd73515489ba843292a6ac74399aaf50954f87d5488b27d42c3968a12223b85f50c74284bec311a88ae413e3b9c4f20ef3946bd53b07))
(k 8 13 0x107166f50bd7a8b303ba4b134ebd43fc9d27e4283889c1d6612eff5fad632a111d86a2246421d135ac1d664650d2948cbfc254ad4650f135faa412d5469329898ff0a29f552af868a10fa50aa44b502b309b4e9530d1662ce3286bfd7e1453ea44a11430d21ab37ab2413679579422ceaf22aa1898bf3d428457d9e2b138c83b8bf13a77508775783ba8443abe33130793b83ba355e22c7750c1d522a221c5493a6a9de6b290af2a4b5a4c64468b513546a450ef511a22d6a11aaf548770baaf1162355e879ac1d660e3411424d90709d899dcaf0ee5f89d9ee0ea15487126c275154d83c9c438a7452aa4ef13152bfa8ca4285521de2a1527716a875985a8f2255431d272115152d53b9e6a33b838a11429d1ea4ecef515fc661ab9))
(br 100
(k 7 11 0x90bfc9085ea42ff8cb2c5e919598a92cd7e51d73130af276ff59857d2d495cc1c41d362855e1dcff1214e93250abc50a424c4f29b659212a44ea6cff5f9354649b1c53112a464daa15cc3483893d4c32cb348942ff5e88d25531266949338ca861af5)
(br 92
(k 8 14 0x9fa4f1313144cb51e4a18c8812860a32ca15fc1c284b39431989891414b52fc58632a183aa47a8a12630546428e678cad6262455714b4aa8414335a5c149494b9aad60eb31666589789a0e2842b46d2d49d2851a4d91328553415f865ad4a144c4092519c9950afe463fd0714f4c4b65a85b5092f2f20e13b319789d9187926250a7666bf8cc3489833c9c83a2c97a58cb28425e36262cb3d4a6a864e950b521a7965957067a58f3075092f2f12646ca5c9d4228248943277ac4e320ad2da04912847fa260b5a6a864f19092488524f3079ccc498898c1e4f11829294c498c4c05b4ecc5961b5572d5432f0cb3d6822a49d1e519508509969d98ccd7eef)
(k 8 14 0x242cb2cdeab52fcef048e43297aa0e46dde3d434896bbc45b2ea6ff1531968b7f8718da447a849ea6ff6591b24e61bfdde791274bd331469b2c292a4447b0dde26c91658ef16e3b92e93c4dea9d22625f0d49c8dc4d4a127a9916cb2cc55e3696848d064eef7f883a4eef61849e431324eef7aad632a103550d8cab60e2b449cff23693c4e32a115a2b62249c2565a122a123e4eff8cad5de2268ca1a872957ea9))))
(br 92
(k 8 13 0xa1358f71341c8e91b89c6407b5fa8456a4e2683835a4d1b22e32a90ce15329153114151615257ca6264d49495e7b1522a6228b838c57a913050c4e92889eb4b09924c87a8a6b3b46c3da36af14e4a8acd2c8a9533b4d50e8b8cacc6287aa0f392b4c51164b9c6822cca88a92ce766b2a212751285527b18a448a91533b83a2e522a2731267a942a895e7b06725d7e29c97358baa049e8815fd449e5d5512bd673b46c7f9ea2a54227b512b31f08aaa35943a84f538a2e330d)
(k 8 17 0xad2368994a7f986126872948f97ac34491b5683d98619d673b5fc3424cd61ac48a9d8a0f6ff12d3497ac35f92d1fe8b46c10ea321a679da5a21d3b12ac33fd1626ec33fd138d9a5662a66b146539864b9ed1b0f661afc3d84ac54979da370d17e11d7fafd1b4392241c5192ebf61aa4033a9cbfa9a1a7b7aaf421b1d244af3d4f68da7c25c4dc7190c7c90a1aa77aa2c4ea6e8d889cdea290833cec485aa4ed2d1b3087ad2c619aaab8d555d0e1c4d55391324445a960f3b8a9133fc8d916c354acd43190296768eace3228a8e952b3838a11272de3e50d7e50c45cdd43212cdeb1115e46444c6ba08b71031922d4f0d7a9131138d8f5359170d629192530706110e53c86770d08aa42698688cb152257c4c22cbd14eaf86bfc8a896d4e7244e327f89c8c34186bd566c9))))))))))
(br 123
(br 101
(br 100
(br 137
(br 124
(k 8 12 0x17228a7111e8548a848a890a635f4289898b2115b09398bd2b442acd0e4d4468e27ecf44690a4acc47ea2ad112a195fa29b2b4d62b1948a8c44868ab4c54b8c51b43fcab5b98a85508ad4651513540bf51a11a5d0fb4d0d13ebf4449a28548abc28d1a22b430fa46915214c7355084d5154983c8e246cd3551f52efd2355ac106f518c5224970814ba54598c540ab50e112a315a20512975785ba2423dfa329154ac652213311e4992f518ca047e81dd663591f518ca445d92e48cc572b5)
(br 104
(k 7 11 0x234464f646acc1ed22a11211293dadd0a2428ad4c7b4c81ed6e8508dadd0b2110b153f52e07d7e8b70ee6342d047e90a16d2f531fa409ed22af0811426f488851024b50b532b848a542f4af2fcc650cb37ea1682485154645690afd3492105f59a44fd46a8c5f91552d5e147531465798e4e07b9ac8429b41439223dc56320eebb2e51a25c2bd121655a22aaf2ecef4307b9a8bba09f5fa9d)
(br 89
(k 8 10 0x2127325a85054d2335398a11ea5f42d7c4690a08590a353206d46c543287b46a154252c62c842484699462a050a8acd522af0918aa122850912b2112a254aa26a52ea71538a46324a5313d442cb4a090a2154b4d523150da4890a216bf21468b97eaec234ee4792d4a44a92646aec236523fe6290a16be15e8510e5c95e2a31948c543d8236a2874aaee6e26a8c91933a4556282489948108d4c90e49ae43f4ee48aae96b5)
(k 8 12 0x9715e7aa8c938b58c98a465217e914314b58c9a4a59197ea345a8b53066a2d4c12ed1a3045acd4958c1274b53dc9c15f35609415aa428d08f25d6ac540c340b90f6b799a74a31274655652d6e5da465a0d2a32321570798a462a4654117220e24c556943cc4314b0ade320de31cb66223b618ba4462a624c4d25c93123a8f315221a62f515a85baec629cc25d6e21a6293c40a5d6a234afadd768717649d19558378f6ab25d6e62a4642950e27e88f5096a142464fd5ca4c9a9fa1ce328f0f62e4e6b74e847c64b721a4852a9d0fa2dc7123c7b48a85762b45aa42489431909d1b5422e4f546522254ad2850d90adcc515a62972fd4b825485a99cc4a8e2509212374162a4418e6a0e26294287a085692a73a995c284713f4c5a091711f2b18c848df538c9a546bd))))
(br 122
(br 96
(k 6 8 0x41509115213275a838a4c1fd268156c344b81fe1b332128a8711fe1a93568a1c549aa4e4bd4138c3546bd15a54d56266972661a25cad2ae2eef)
(k 8 12 0x1313449103fe329195acc8b83fb462a4544c62b1748917434d199abc2cc40c5cd19691713995c65222a2bd17e2ab275eb442ae5a246332b04aa445e9c6a2988bda0894a54a0a15a3438a856a044095b0d0ad8c8992448195acc49c95c650218a8f48af612a313183855cc62a24448aa3431ff318c8a8c1c489411ff31a1c5499840c24ff95c656612238c54545094093348c657a2ac9788f26293a9c2449aa64c4b323e6719778a5d0c41a665192255424ea697bbd030908b17d0248828e867124423c939a6a646a5e81a8c642cc914795350cb3255fe123535592f1054292f10655d364f5340cc62e424426760e29799d844654542502212a30d243a5ce3410d22ec56c5416687273c895a76970b284c9d024cc21d140dea3a1c5421d2e22d470938cc61ab5))
(br 134
(br 87
(k 8 12 0x1394544698b57116408ee68d1462c846889e458609e3274e43464f453e8b58ba0c4d52711b17408a13151668a8c2b43e9a2992344d5a29d1354e98ea6204d11428b518a12648d1e33559c6c8c8909e58a484c14689722c2b4d19ca0c778b89ace45bc243b8979aa4ec13eccc4091a5692751456c54c1508688ee49ccaf1077788772ce6f15166b54c807523d4ce63d87f4d4c645c6341b44454b228a839a9dd3b43)
(br 92
(k 7 9 0x68c6d2b4cc78a1250aec506862364c657432dc4c87f4ce9b2778839adcef119aba8b2b0eb3384a748c94d8484bd3224d5a811564cd3b4b9c6622044e92e6112e71a0895b142646f95d0c266564ac9de2b5)
(k 8 14 0x16e9aa745b966f13042ceb21e29549826f2156a4e7612a932ce362b666b50fe25c9db196e938bb2d4508b74e834a7497568ad5aa4cb313f55e322bb4162a8d0e284ad14521dde9d102b513a568ad5a82b4fe5ba741545e9fe6ac12ecfa930b74c9350fe9756826a81569fcb72aea2a42ef4e9cc2a8e21f2879a98aa39d807b56a5dde12ead2864ec124e2b5de4e5275ba7412ead60893ab456b154609377ab4b74e84bce2973c56a8705e93549ab58217aad315460eeab07577ab456add3a7399c244e96a2129d3992731546264a13049d10631566b518a93a7242462a726f43a8e562fc9d2828ca52939318aad44784e6566f51b0686ff)))
(br 140
(br 87
(k 6 8 0xff4c5f22b440a749168d4c4389aa44c616b3153ea6b318a8b8b53f5f213b3168830ad4fd15b0959ccc0ca812444e4eeff8b8ff5988aa44ad0e6284c63b9063da75a343)
(k 8 12 0x59bf47c9fa254b504aaad464318a17b1550d2e4e911421a27cc55227e8a10ea34a4c68a0c9c9fb610ef22ad1989434b4e824e817ec5c4993123e66ef0ad544919888aaac99a5e9ef91763e45fa594b2ed15989152ec488494a9334ba7acd6ab916a2f54614256a4ca34e8ab0bb28d1e6517aa10e232acc28d1ec54882f53a2056a931221b4815ad4c2656ab35c8b311ebd24e4386d20572b511e06d5cbbeaa584ad50a76670908324542096a0d2a9146d6624222c8f8dd4c5f94b2456e1a2b9418e7434e8bb11e12abb41d4c41d0c2640f699b09844caee560fe47d4cab8dacd6a0b58b9f2832fc6f06f909317cc6c488b517691b085dad462a44de17abb15b3984cad46ff))
(k 8 12 0x1e2a32dc41aec24e9d8aae482a424ebfc8e9720fdaac742932d12f315a955314b57eae62e27499ad60a2b48eae4c50b55c95b3d1538bcc45691d5c92762843a3cad2e67a1729d2d663330b74e9560814ed555a1054ecc4abd55426285093398a749988f4c526b55ccae12ef094a84c55e8ab77850a8cb722a94aeda218a28ca9acc4898e62f909d246a6504f92c224e91aa9351231598d4e36d1579312f482b44ef16a98acc2d662f907f2d4919897a1224ecc5a24ad67155c86284e943551273377c9c21d665044c56a55d4c5098abd93cae120b71727f50a74a31265cad45d946910af245562d4bb5c8ab2e65628448a54579226098e36f910950a6227424526a15d85ca4d6aef172518872e56a28caf0f93f95e24d0eb512a24cab9a89ccc5f2918dace3b07)))))
(br 120
(br 149
(br 92
(k 8 12 0x18a11ac555936f93448c88b468931f21b61b43122a29a286a3448a5536bb18a4c8bd2352624e4dc36669721a8aa3a1156891d54d2a83105a988ab45229321a254bd82cce4e17e41c54319361367f4cd070da188f4c4ff15324eaabd23a95143475370d8ca74988a9a3aff8c828755535ff197c893a129d1568d2541f2939d91a2564e2a6a8a9a938c8bf17683a1a661ab522a868ff8c84ac643b9fe43887a5a3576234c5071bba130d14f7ca3a1276150c499f34d7fc656ab3)
(k 8 14 0x3e4465269986ad43e61ac116a5e919688bd83a4483886a8c4860a1332f3562abb6898a0bb28e2ad10c59888aa6a42cc51d4c9517cc3582414690d2a35ea6c014355559467d9a8a1274854dc358224ea11320d24098d4225c97a8ce30d0389ec8710f1d59c656a29327142938519f66a284a34dc34136a19ac657a2acb50877c8a12457aa32cd8b09176236a111b3ea8d8228d8a049a46aa9aa845d922b312aa310e34922c516646a3a204b0a8453526997c86294359d7412641a84ba116bd274a3254e35514650c49acd334d348a1a0caa95550a4ca6a42534ab8dacd22b58c824e3654c92a8632bb0918c92526b194eacda2ff))
(br 134
(k 8 13 0xc50ab608c13453ac305fc9d094eae49da8650d8a285a22d4bd16a28c975ea844eb4586264a988b1dcd1a1abcaf8bfa18bf93a75721433cabc2755ed10c342546bd28693a121dd36237530c74357ae67275145578d1142b56185a93715515720f2af15ed1146c123228586b516a4d9a21a3478aae64e0a3408eec11861f2a12729d57b4445897274da117154e44ad549caf622e4e9d3fae41593494d8497327aaad676304275a26096ac316a62c244a86d1dd8249d0912faaa6d3a23d555aae6668304cd155e20d722bd0904da0e5eb99d868abc3689da356ab98daec9995e4658612a4cd1b32a4caf4c8bf26c6309d0c355a14b58d8849f2712d666776087f1b47509d3fa54b509b4a982137252553a23488c6488afd6b3312a5a88d3b8459d4954dc6d731d)
(br 131
(k 7 10 0x1871946c48b14b914609d8cb0cb3ae4ea28cb3166555424658ac30a1948b98a92713350b0e335348976bd0b99698a3041168d5dae451b164a4942f4b561973199984c56a62abc5a94214739628b548b0c5792216b315dae636f90a991d465b89293993a329d13ab35c82cf255c84d6333359a745e91948a8d8626a8309141adc4188348c9c55531a99865d9394d4aacc4a32ccc348c6d5ed1)
(k 8 15 0x11244522c52668da922229162acc15e5ba45423fca32bca16082de67110bba1c54489771b5c820d722e6671162be42455e5d824e6a4d51a91598bb2e60a075245732716f1b1724fc9094747418b34a4b93e5225dd0e2ad108ec46661558da66911361672d4bd318daedf22445dbfc2872f4c5335c8916188f8e80bb5548854d27315dc6dfef90a9bfd212524d531aabe44d5febb8d90913f88c7666b35a8849fe0a3cd636ff48acc5aa66618b528dfef9628c32a622d86b92120ff3aa7573392a62ff1b4445098b4f61915296b54842cd4e4e848c354cf90599c4a14858622c9328c9aa72b3a992d7cc6dfe91096be41bd23537faed7a15e20d7731153488afa3c9c61976166f930c378592864e98d4d231b13959811d867520d7226e75578af48854e72b92ccaf15330d5e1944e91b3559a44599394d6a6bb8dbfda319))))
(br 96
(br 130
(br 149
(k 8 13 0x4841a55a1a61a62ce4285de1433150339868ad68cc46288f6886322e8328c4baf67208124e629a6730d15662bbc94b4662a52424e61a287296883494ad13698aff15310662d06420f650c47bbcd321ac8bd0569ed36348a31bc832fc3672f51fe4c5364cc83cc4998b541d0c22f339cb15024cdde262ad126267274188310643ccd2ea568ae45e899906ad2e4156a9a8c837a9728f1073114620d4ac51461b4c53187b1a52f41a85df09)
(k 8 14 0x1392e45697255612f524e7f8bb09ba1ab66210727263339482bc93bd6a62629b8bccc4d893a957e26ca545c7fd4d5a54deb439c84e58a93ccc2fd4a5687f4dd0d722b494972bb22f3915b1b2525c9314a55a2a6618f731242f59ccccef0d21a49dea5d8a1bfcc3187070a593828cf339a2c34869171e686f556af45794a5c8af2e4938b98ba942155e4a54a2a68ba95733341846a8c5791b4da84b95d84866e7fa37592660d29b0937fa368659c469dd862bc3890a46b0ea7290973f9fa26c86a3652136469fb3398ae55ad10a3059ac851b46528393841a7497a4e9ca8dea2728f2ed7225ead28d8614a486b294a12830849ea812f5473903dbd4c32e6722e486b0e52243374f55584ab666ef))
(br 95
(br 104
(k 7 10 0x49bfc4cbd446c4c4ed76435159583eaee267aa8c5d85da4dfe14645656a187d89aed36a121a2ee4a1263ad4c11e418ff273ad04898a5c5c98c4e4a86a353ab92822348aa67411335c93394d550624f4121a8d9c92915594a42690aac35068d0a326e2620c2e5069b86d0656a5)
(k 8 12 0xb92b5253d488a1215a69146892e64a4c493c25eb5527224e13d372b4189b1728d5d839a355a49c3e94a5cca43d91b3926a93c26aa50c4da0c89aec3e8bb16536294b55ccae820ab2b4e695a7616b1d126ad899fc898ad7f9728d3bc343fd1a4da8650c4d8ada1bfe4a2e49b8384982b6735551bfc50a6c1370da88a2c3515a1ae6564349591d1d515519f43f8812352e3f4aaa35561b536b909ba589b5d84699ca1a6a7531a841fd260fd3ecd54b2051aad89be45286d4857613a46c355a4c50d16b091324ebd488a124252986a950620c2c973154345554a51c5e8614b0714a5cc543e8815054709959070f528294a95062e55b0d10695850ab4f626ca328443506a5a0c2666ef))
(br 90
(k 8 14 0x256b92b4c528625d8a84bd44a51721327aa83494a714244bae44ed2741cde5624d5a47449a86830af1a52e23526ad1563152e2142e62661a5c938e93311a62cec52d0d07413bc344d4c624415e7748d541deab1d4ad721264b9ad4328424cb2a19434b12e4891a11b4b40d555a4745ccacad62810940a4e975528450ae451b160e4cd431fe848975ccac49a5630d43418970d29356cde1af909141c3e62684cad428682262223e12917aaf42452b3192e24556444a51438a8695061a50e22f52c60d327aa833c9d179989d2044565e8f2ae570941895c2495bd54652d21056d2e224f4ad1075584a1b2715a51c5586ef)
(br 85
(k 8 14 0x289333e89d2948d499dc4755384a529ccac1de6613c7f95a0c1ccc39a98a5951d0fec34d87921494cd51a094ccd134d9ec398fe8d0b63fb0d02ad08d23739afa6a475fa06548bf47508ebf64a20c638aa35722569b03f9d4852462645657355088ea149989b95a0e1a0fb130ea38a4c3f6968a9fe5ca343e8ca214a216d1a434f29b0735c8fa48a055a4cc214992363a3fd5a7320c4690a1fc979595b1362be44551a7c8f922a3e6132b418fd4345c9eb15a986d1bc770ad889fd86ef26608d839ea4d98b3b9c90918aa51f4b99593313999a0c3e84b9334da14a22e4c55291b1d14a0ff3d4b339425360da9b23499b15732b3b91b1070d13992a370709b92915aac4c21a854d9092a3133e97242484a267d29644d2eb962cadf220e912121eb3983a0c1470748c6c84caddf41)
(k 7 12 0x18aaf089a3cea41915215220ea48c4d5e632120ff093a84a6ab130c661c944d60f15488424ff499fc898910f9899fece266971267f95a6d5a2531324c631133ea6d76bd15a1f2ad3e834ab5fe455134895e43513226bb4683e55a5da4c8315a5dc4c2ecad89d9c8aa272b4d88314b2b2262bcc33e62a911fe57aecc6d107b4d8c626c8886d86a94aa8da99852a3e57094185710a8aa1d86ef)))))
(br 104
(br 93
(br 95
(k 7 11 0x12d3ec4c6a91af50d54d9ea99089c85fe1b4a30da51cec8aa43432428a90b134da849591921a8d3564e11b0d10da2a432b7f8991aa9321a83a345562f437a846526731fa7d1024991a9b89a741326d8a889a35fa24e9ca63154648c92b44d3741106990779168a7ea4c287259c892c4e8a7ea353ab9)
(k 8 12 0x132489fb3b4555324c8a9367aa8c0fa9d244b2535113c93226c8d3f5731321a888af0da504f21e4d29b8a83c915b190da188589a6c428f6af90890c4c1ec6f94c55224a44c62a9b1f283abc3c8f63e922468811023e90a574dc4e5aa1083a189d235661533c8794ec54455227e9d47e95357841d0d36959892b15e488fd2451a13a5c8b9275226341d0c13315488913f697539389ca4492c840de934888f1fa9093a932cd1b1b7f88a93a3a9112434d3f52b3124a4e8951fe4ec964245d5315f52e4ab37ea348a95e4851524a9d4d8ad0ea3dc9522a189c64958a110d51a8a909e686455213f41e6432b9889b286a9a6295121a1a855e484a9967190d24dcadfe04dcae42957a83bc9b56c5423298d4d2a46bf57305))
(br 78
(br 95
(k 8 11 0x88ae4fd09b22c7f5cc54898fd61c644450d2531528686c848aa6690c654a14b412228aa3286b0c8d5c85a6528ca9486945a1a66465fab9aaa0c8a88d3be0e86877c5d273a8619ab1143459e4a1b61a22e32ff0b93994717a182361a8ca941d4ae4351ab92aa88a3220cb91661ac399ce424ca3899153547528d360b296a8321115a191577ca4a0915a19074364f390e23a90d3fd0719528ef26d192335321a8cd049290d9ca35732b)
(k 8 12 0xc31faaf092a0d2b44e4e4adde7eae4899226188aa457a45490a2a832424a62a9157888861d262a354779ee427907b8aca55a24a89a44b31132531548b0c1aa7b48abe5aa111326c3fd1392a45424553952c8d09146c4c0a52cce51a123394ad06ff598a13fc2667b98a6c9394b2cdfe50a455a54d1307b48a844ccea1653352d4a50cf68357899a4c49ab447966456864e66643498a1b3309293c8a2bd0d362827fd0c8acc4b3a5a0c598929d5368d5c8389669109b5c967391154895aa125c8a9397f8b94848aa44fd93888cb4fd1233999a0d8719))
(k 8 13 0x8ca4441846a4542b307acad2e25689a5c44d2f1948af420c798a91b7e92744c99a27290a99668d2f9534b8df1b488429a47925731040ca50aa51fa3c90a50ddec382ab452a6607d8aa9656434f521a9ca3220f41455394ad0aa541afc8a87ac5d1544d22113488d51fd5b2103b1fd5a494ad069949940c713949f2d548c546a91b20e89b55232d508a13f41317e8b98a861bf5ff434a8ff52a0c30a4e44cfd4b850c4c9aaa7438a8a51865985da9c54a99334bbf6aa12b5346cb93fe729122e1fe9190953166a9c4c598418de91a9d0e2a186a9d0c1d6a6977eab6320d2a9bf49095330dfa485424854a5c852c845cbf6668313350cf22a7190f3438a899a86692e449e6626e86797eab60aaf)))
(br 92
(br 90
(br 124
(br 140
(br 165
(k 8 13 0x89a044cc8e911760933fa04409865da455b430892649e5347ed5424c4993d5a5dd74959760fe4f56d450225c3f5065da543fd065da64c2534a6cb446955408bafd48cc425cce2ac9726506c512625c930ba88a1cce0a198d0e5d4897612b628c65d29e7fa651141a8444e8e44e564442ea8420d2a10643975424c9863a4c421d334f127135d87eaab3107f21cbb1d0fd2ed064aeda4445daad3c4a8a6caccaaac4d22b3)
(k 8 14 0x30d0e47966559066145453c879998621c8189a5c99902475424ac4ce3a23b3341d74c21414ad554195a8eccc1b4952863a56c4d2e4aca18a92f1673111e509672b10e20e9f430992051e4990f135dd84a7a6e22a912ed66244976184c69a9322ab3958bb095a0d674f0832453256bfe8609ba863a4f186a7a5e66244b31fc509154ca3c4566e930989a4ee2ed02978990c508914aca39338ed74c21231b44c50cae2a1273330c4889bc44918e8a8d4e57134b8a9cac43d0c49c4d766f))
(k 8 12 0x1312cc2cca5a37315da34244bb98859d2e3afd23ac51072b6668d8979592b2b68612f414691d4ad8b0d2962462a23a9514b95a64910974566e10248d5448cc696ada885dd049111548d0c436ea4c85fcc50d4555b514688394b88c740feaba594d4bcad8a0958893b4dd231d15a3097615a812549e29b4b15a5bcef5548cc5fb130a1aed4b979334c52d8b85d95b2f8a9552b441e62bb8d87ecdcc308a92e939bc6c5852f338e8bb25b171771d0bb8ec244896150c5656ef))
(br 119
(k 8 10 0x2ec25e565dc5c8392e07749c1d771d099afc978e841e831b5dc345f85dc1ca79534ac76361aa6325a82a4e57150bb17741498a7aed6626250a4e5651d1d23a8714259d3d2723a4355ac399c644bd5a49e3a4bd1d0be378d3415d8a5ab491618ad0d258e82bb2ba454bb4aa1b1d22a23d76b38d8229aa61a444552749ab423d664bc2f8ee691bd26bba1c44245419383bcbc93d0576142a0d244b9650d8e84595a4f55548c9d861269728261c9c49a5e61ab493c76662ac8f12f330a1228a14c5412c92f40a4e5709)
(br 134
(k 8 13 0xe3418ad0c6a8e240c9c106990eed50c340ab4fe2051a2ac97186354c32186137cdce3510bb456865358a287152bb1d11a93aec468fe3fc44d273f93d0250ceead9b8a1d152782cc4574c5545272791d18a972ee83110b326683a38a8a055a18449d463a282812865646c30d5a0e288d763b330e22fa2a7fcac8626f5d2d3152ec98c6c569118eccc8a94324d0e153a6d45ff2b37c649592e628a0aa32b8c92b2064f09)
(k 8 14 0x20e8a88d89d4462a4e49e273118a4588f23a97a9b31316a220c7fdd4a79fe89d849950c642a213271459034ba1881316124cc22c912b4bba5d0c48b16224c5110c64ac6ac4446ca69696a062629a8324c93ccc3feba20cbf939774309145aa210620d769350a545596125aa8d350623ca1498af24c1ff51388235ff517aa0e86127272baa8aaaf5998a11a48d89a063317048cbe2218b1199a0e454456628ba443f62a0ff5131498bf6971d083cc51a7eaee26454a5d4418b13a5cc41c69662c26560e31545cff4cc97830d2e2e91097d452d11e439075d2274b30889d262b471863093f4dc61586261493a92313a5c743895d04c926750868344ebb613088497c84d3c5d4cea68871fc4fb0c4e96071b09334f0871fd613491b138acac8d81c6c284d3c84849cdc31a0ec2ff9584991a7723ca5a128789aee32b3))))
(br 93
(k 8 15 0x3e4b308ca545045695e4dcc4a18cc3498942ef8a877cc4a108acc5debf2a6a1967194ed5c14388bbcf254c1157f432cc989432cc9388bbc50e0a88a830d4e82fe1b2b44c50850a4e56ef84d143bd422fc77a85f2444889432ce729d272166a51368d388f92cd273fd1350c56326d1138b9f2778b316649bbc77be54218c4092b173bc9594252d1ab3132235661672b3fca9c4e2af98ca444685fc4c468832a248a3687198b89711749afc4ee628d7784092a2cd1316689d0d3146c6446afdf2fd)
(br 78
(br 140
(k 8 13 0x25c830839894224e2e953bc88922bd106b3226998bda184bbbc3f9162dcc34b9069598889cac970958ba0d1e45539273334ad6619c8311d309d4a3c5543611de5e9170755faf6862fc970ea83186ef9884898c8345cef0ea48af542244244ce459153fa845dcfd2f88b97e9e57899d25868359d2c98850ccd430bf20e8698a562e4ac38ce4a12457a26731285de46d2b083a18419267799ce61a9b2625088f4c4a17783f6aa9ca0d665e9395561a899311165ea8450939a0c341233929f6141ace5709)
(k 8 12 0x889fb172f48a9158e91d88bbc868b32f4ef888ef123291df118a895af4958932c2758ebbe1211d5bd845bc5c468751fd6eb320e92a56bd2122451d30e22ef96a849997a222f58b841d0c98a4f3322222f3328246907439ca6e1a235332229c909999d488ab5de24cb3107433bc0b2ef12e41a562a4e61b3104bcc4a177c2657051155b8abc566226731444a19117aa2e2e5044696e416624ce233908b98a2208d20a6945cc5119ca6d098693310da0a2339142a0a132b5e92920a59212a1099c5d153a95325a0fe5982a4e563f5394563b31186272931ccc3a1c45debf))
(k 7 9 0x2343091950e2aa111d89909245ea829093f411a8359a4633171422b44195b438c840aaca184c342861a899138c8ab18aa18491d4b44195b197e8ab16f2d454fd2970703f66e6355c4c5566652d667e8b328ea9a6f138ac6522f9))))
(br 124
(br 90
(br 72
(k 8 14 0xef20e41ddf1120ed5176475de2cc8d9564a66e5928626ad0853565683895c4c3f50221557074a82ad0a44daa7f226b710a4b8970c6aba58ab83bf458cc3559aaef448972365445595540bf6274b56cc4598ab9989b9660f69547957338e89b859bf6521fb552cd573312e8ac6d864ad5510e499660c68715a50a4c2b4fe4dd0eb33289503927ab502223552aa4f55d2c2548e2566246cd65091e9705996e654cc5450d15546522cc569de3654d1ebb898932cc30c834a8499074356899126ad2c9752b5434b0992b6262bc47966998dc544c95a0c6b38d8a12cc7e9328f89aedff19)
(br 97
(k 7 10 0xa5ab50709789b148ebbc309114bc6412e98cce3221a4c63297a3849a148981fc4749cc6334b56a04476261fe20ec288d1ca596199c744c502ad8c91b4648ca0cad29622e6f1d62822ccb1d2328eccddea1)
(k 8 12 0x90ab4c511252cbb4a94b5094b56cc42b66e216570d0c2176ad408b33149bc84ae977314c9374849bc554319232253199691926f0d4988c9466125c59d2d1246d1923694c1cae90b0d50849d2c266a3610a1a594659c6c308834094b455422628156d0c2ecb1a06a2456764acada1c35fe43441bbc4363a3bd0d56ccc4490d29677ab50218cb73149b88fb0bbd432b849193145da548c84ac6576990c2a5931102c54ba24a592e2cd324c4a59fcc540ab44b8813569652e3a22319314ea2cd5aa189a1c23228e268144863315195086a9030d4650621a89a329514b89a328921a839338ca863a2631b35440c34264ee40885455664c4a121298a0697131fe8894244d3140c655aaf)))
(k 7 10 0x9155abc5fab4569155f890a2a832b48ba2a4b60e4851589a455ea124a8c97e17e778ff44e33154241ff158ca441b53644c0df258cbfd22bb50af4848fa619133fcfd8c8909fa83a268915a2ac8da5c4ba05fb1926e8c88e95b3784a855ec5))
(br 80
(br 132
(k 8 12 0x831a6571902edff1995a2c04faac9d5a5d8a0cd5270be43c6656474bb10f2b45c348aa9612b83a0c89cdc44caf21e0f4b9a9534744e9032b0abd4d2f95c547fa26bb8cacc5690d8e8915d9412450647421c8322e4f5561817e2e93d542052149d86ad1172fe1b1d9984198c568834dd3a930b0aaa8340a945dd028795bbc2bcb54ae1a21ac328ddec515a22b612325064e1df618aad42a7198aa8c489195188726c5292243a4c21dde21e32a316e275418cc4ec2979590d26eef2321fe4d92319b093783cac2456e4dc4d76bd)
(br 140
(br 90
(k 8 12 0x2a21a6670d031a5449bbc49af64e910634091b54c49ccdde204571025f21d6610286d4c52ea652e866321a17b4b5da569393824e670d8ea944ccad869438b95507fa98f6ad5984ec5c4195b0d93a3aaf0bb52869474af0c61152ea3cf6914a825e56a52eca98934e93347a457a1fcaea8e8e9775f12217caf3d8a9a44fe4ac56ca50f4b122438913d87f959764b55d8ecdd671312149946598932ccc224c1c45941a4459642695d84a97b4b0b3a395b1511e254913daee26177211535292234af48a976b38d841acc2b62e24c8395d2c5694615e5931838c5d0d41c9c1070d4d68e56c5686ff1de49e1a7f9150e27faf4ef488ef1df271171525c25ce27521a4348b22ab3a1a0e8e44c89d2cef4363a49c40bbc4187521c8327a2a4bd5326689ca42bcdd1ba5acd5ac3)
(k 7 11 0x22e910ad578ff48c841a62a24ca1a6c36c4c2a6a51a4daff5d8bb0ea5dc4c34bfcc34e828d538aa3c4a921928a1c962a9d22a20f154eb0c8a8970dabb4551e111aaa4a61cb44fe4b154ec4c96a2a485153491561bfd22bd))
(k 7 11 0x4e923132272143424cad2fc96a86a5b0d3aef1213bd22c51864e84ea6c44cf2a55d88f20e30e4a9d48af424440c5ca58a4d2cfeb317623d5548af6262865bd744594a579862b626972ec82c9e1a1273b23a910894988a9225dcc6862ec44a0e76a515a938568ce931228b09e839db0ddeb5)))
(br 132
(k 8 14 0x314ab0f5435aabf1762cd8b1926689a964350221a40ccdde5989b91e9dbbc25ce30d8e89397af54340d2837abbc5e91959c4d762b4f5242388591c6a30d166c52627a98b2d16662862ace634b151868ad5984bcbe424d4abd4c54d1e86cbe620be43cbd031995ad45e8b31334789cd4d8abd8c9562aaf508f7a8a5a4cbb56c648ca4223c4c927998993550731316568b08992799a3deabd262297137e8fd038c4e6a040cc66b137ed2d5a1574b7a93752d8a0ada9a04a695a9d089cad3a44d564f056cbe571513754e9e194ad7f93754e26bb8cacc555ea2aa5956862a6249eaa451a462c750623cc515a98a4cb08ab10353989533d51e62a0e560be43acc4091e85127270b2408f547a5e664c4c52aaad01c49f192b53b3361bbd6a91)
(k 7 11 0x2332f2fcc51ea3d5762544656646dde86ddcd217b192bc45c5ec9cc5a594b49d5d4ce32f51222cd5a1c5195dc4cf64642ee1aa51222cd5aaf14b488952cd5af5979131498998ab32330d1268dbbe3ab5)))))))))
(br 137
(br 93
(br 104
(br 100
(k 8 12 0x244991f422b534187d1269177ca50d0992a496a44fa123531ecff4ad342464228c9996848532af0a12ce4296a466a0af2f5327d11ab316e4ca868a1b4a30a91c4d691122b38a86b1f4508fb2b1529f03e9432d48a42ef0a996acd0b1b1359481e532552444c9f436946175229510f3e8ef27c3bcf64fa55228507b488e65cbd65a10b511ea6d132428e2911231b2e442842bd44aa6a0eea942a44f62a47a9c53f298ac1c579720854e95e8308d4f9521ecaf2453a7722ab9a18af1dcb9359210915e92142cdc152852655e0ea32abcbd48cd42448142cb56604ed050b2d1525b8f64292641d1b2dc8d9ed5e2a4338f69da4cd4fafd)
(br 80
(k 8 13 0x3d8ae24bd50d28a247451296192948cd6422430f13b231224dcde2aad09190a522770d4a68a28b294866a0d2428fa32ca44d9223ea762a13b217ab044285b152b322af594861c3e1a19c8c9ec41a1eb77f8a1a6c26d1a3db047ca32a34ec943d5821469d968c326c6926ef59086090b4328c96bbcb7a2c448c88510ac325a27c7b8a885a29f42dc8d418ad3b92d3da446088d428930ad469dd226594879215022967b048cb4f646586ef0f6a91228d4ec1ca289d2cd464948548842d7c779369790826d3a59a8c9295a9124a1235f9ac8632137451199aa442a50aa289b10a3da466b219b82de527ca14244ee3790a5b937450a9578c34d9294652d3e8429dc236a66b119a1952969ed233512d3dc961f1b)
(br 95
(k 7 12 0x36a2f430b944496a42d53c92113699428991494452d3eae5fa13685235829f10a7eacc5162296aa61fa7d498c135477c44fd3382e4ee4850f7aa7c3f5723ea0c9b08d6087d6a8b93bdfa93a18f50ae7d0fa7aa7c2e47da29fa9383a740854b5fa7d4f869215361fa7d3daa49185061b2b9d8468f64cca460b544fa74b3435ea3d42329f4e8f54ee53073f496a8b1108d60a2a7eb54faa3)
(br 135
(k 8 11 0x991324e89da0d0c26461a764a25a9d83c642e53b30e869b143488d54a891215534cadc15f378c85ca548ca749996bf4968b78689aa327d26b0d4b6364b45ca5a6b232969f5fa97242968fa4d61a4b41f66b1983854e926ac542b6ca2f4266a6af9ac642bd06304ad3b8c130c9f4d877152af6a89b7ac8454c9f4c9ab2da19e4838f62a47ea0eb324292d0d0a1f5434343564243636839fa779d84c8b342c6c4c90b07153a4bf45ca4725143418a93b92159c9d848c86877935b565a13b250b9839ab2d099928790d6996ac85ea8d)
(k 8 12 0xca488579dc8451676c112d9487a9d43bcee42d5096a64d5306d20d2305724cd0e8a13a6aa64a94a5472509d3565a505525cbf45497216725a4945122b9172fd988246cf2d09f1dcb342d1492922548b29a8772cd0b5194c1c8885cc45fa2cf29518b9444428779f53226c4c9f5471b09524553a689b256779f636b7132494675cbf65a970a38a8952b64222aad1435696eaf16e4ccb52245496c1ca192d59c9492c453a1317f9659bab42a71556ae450cb3928a1a4caf8aa74578b7276961f536957e8ff13a5cc949097a96c6d1126e968d62363dcdd2d3e8a9c5662fd4b892bf42a55a4864a1f525167657ea4c92cb51b19)))))
(br 92
(br 126
(k 7 11 0x475114c42065a092d968693122af0a9a049147cb63246427cd548c8c3393b47cb6231724e4ec2456b119888f0236be933393c4ed026509547a465aef0778ef1baa8914791122319938934664a2b441c1c772963ba22bf09588c6662f9)
(br 136
(k 7 10 0x544a948c66c645051e6acb42049f9390d3e4b3086d05426d4d92d11e4c5834177d14439172cd063bcd53e51e0e28b9f3190b343926a926296bbc9e3bc24d52d52a2938f98c8f94fd520a2cc68f8777a3e82b508f8c88f5486aad51913e6aa5a8ca3e2e24eb511f197c88f4652d0ee3591d4652d47ad5de91)
(br 96
(k 7 11 0xa1c34a91f2af87aa7c50be64e23d52524a13d5deab24a142712128d143a49429b4f95323047cec49d3f92a84f53682349ba49ea9f1370d28623d439d94350be4a1bbe8abf21a46c436368d50df211a7721c425153ba4d530f)
(br 106
(k 7 9 0x1410f54b62e91046a7d9a2ad224343887746a7d6b31083c9d3f090ee9384091b0928693a62cd5fa1e07798a356af9091558849dcaf049d04a72d8784792223d2d11f49a09dc28686d04ee1f28147a4d6aa9)
(k 8 13 0xb51220ef0d5acc51921e123315abe42fc91a1945246627c8f92cd0f24632244a9568668db512a4152a1a8c8c48848caea23e64e0eeab28553410b648cb45490245d4213ef513e3aa85231947c9426c98c9ca95085aa665a1332d132a18c9318684ccc49689950ca450c65de43c989312cd2650c64878989dd6aad1de244b51426da085aa86328f7cc6c2d5324d9412651a5490f514b53889dca448d3b5a923311670913b878da48a6c38c9c3b92624b51508b584aa65613b96c240da9996871a08c92ad2329147a28ab4888f14b389dd6b3129ea58a1a3c65de19a954944695624d7e24a9150d148ea528c84099c8f21c8c91a8315a7798ad5f307)))))
(br 95
(k 8 13 0x274b5222cd0cd9a9de599fa4347aa7daa354262934ab35f211ef512a23c7b4f9f2cd88a64838a5888ef27c8f166778ef8cc1c3d88f1ee2f1166a84a9095668a90935990f4fcd454cacef3e92b152498a94fcd455a52ef13e2929a9ed6677b3542284b306d94bbdea1f5fac91de3bc47be4a9928f93bc47aa55a1029b282ef10f5050aa98687c8d254a3c4695227c934dc347795223cd2ad2122364a1dc9b86877215de11e77215527da481534190a94869521ec86d05de7d1de0f68f54ab6220934dbe42951a0da8f4da7c4b936518369f4f6ef0a310a7b3eaa54221228721424e221a852428f4da7c5064e9290d90bbdeac1)
(br 89
(k 8 14 0x8d1360f64c94690c64da1ec9b4e8ad28c22a96c1e3222292a528dc65de7b48826a7b8cc1c8cc459aa1091838f526a51dde9126a77a8448bf61242450c655246549122bd10748a85f23f446c8f48bbc0ee49465424dd23465327115a50a362451e86aa622b527a86a3224448909455322a44b66a47a44993e9492f4e319152454b5499294557a19a42a048ca465a9507b548a92155e4a43dc6d2223a46e6a2929aaaaef949ed9aa109aa44a1544a894f28e49d4522ef94bd60e4b5fac9)
(br 119
(k 8 12 0xab05695347a457b1911954840b34917c8499ea47c655ab511a5652256477528a91dcfa2827cc1d1b1079891b43486bd683115a86688f5ac2454a4a5ac465a334ab14b9aa748aa8f290a34e89fa8e8f66c944e89d9692d23d6b11057ce3154b5354899a242244693892149d0466cd56b1b8ca8494848ca65a9085a9c521a6898ad45e9294c50a9110b218d87aad4478f6418f555a460e19441b048689194bd486a628c99a0653893560d549ac65231b25a1f6524a49a9f40f6cd94bd6d2129275067b26a38a4c3d8d649906ab48c1d42c9)
(k 7 11 0x1094651a43d42525194456aa9111256a4c2484a2b1950af450a22a4877988889421dd22b58c8438913bd449a929aab044f54916a54d5652a187be42b57a136bd16a5e93f114c8bd09f87a6d826483d9174362223c8cc459a091216a30764a544d49ab260e336224248691e9b60a7c90a52275292b63222a6687f9b461a7643199281d47d2de6b0983848e43292dc9b2bb1988af542f5))))))
(br 85
(br 92
(br 84
(k 8 14 0x7ca331b2a2a085ad24e30722afd05123c479c682d521235692c120e46cd55a9194944b4cf07282b7304d599919236838755bd442d5ab413063a1826aa365b9ac6ac345bace1e41cb70d6d548a4c3a91518b414f88d21e46e1b41245aa21e6b2456eaf12b628ef4ae2a2528ea2af916e38c663623cc10753f92b998b387922b79291521e3f87148ca5aaa10956a8a53547515d86ccc47ad4999fa19d6a4f8e8810c511247b566623d6b414f8ef19cb723c5a8ef6aa4d2311)
(br 96
(k 8 13 0x4c4928fea4a4e62a84f515e7a8339232352e223f47aa229f235031724a4ecaf9dc9f8d82bea3253565224e5bd361224f3706d4dd06230d11a23c992349ba888f11a47d55fa2968d5444de2afda48752d48d26c22a77aabf416b2b93aa21f487a05fb49498123296a94b92848c951b8ad7c4f8ce479063fb14368fe48c9d421dc41d2257d274fd0456441b553e3f63b37106358fd2aa86c6cef0f578fd0ca48d2c52e4a93d04a8a4e0ea40a7d8a2aa81194aaa45fb3788be495856ca452e0f312128aa972ba483a96c454ea4f9fcaaa2a91508ad2464c69648d27a0a7c1cc6a96e7a58c5baaa462251427c91a0c9ca0cadeaef)
(br 102
(k 7 11 0x50c6d252a2338c52d91992a369935446636929323d56e6aa5423cb792891425316a848c65fa35447a7e23170a123692888498cf49445fa25a8da4b5124a8dc6420692fd28248c451e3d448c456eb3071839334c48ea633b7e9313f5aa254911331b192454e243cc940a6248bf498922d5498814c43e91a0c2834aadc98b555e1954112a3f4cb1d2828ca4622f9)
(k 8 13 0xfd3547eadd0d22a4890f3248a8da20d2a915b88d45487bf483936916abe4115a8a328f9681de77318692d2633b77830a4c578ef9da64988ef9dab5f21fd273147a98a5442d8c319a4acc98919314c22132b93be4989267a9150a2b7cc42832b84bd45063a95a4c4753b47cb4b6ef8388f048a3e5aef25a2049149acc23e2e206930914925a9f245df31119409222be62f97e90d09198931939317ebe411a4796c51e0e7f24662ef6a89fa8f1915aef1bc7c8ef3e6132708d91e48bbe3a4f89923c44922ad7ca5c1264c99c912924f598264fe4ba7cad245de264d507f49cd6ad7cd2e22b5))))
(br 98
(br 136
(k 8 12 0xb516acd21247442a4284a7d5e2bd6a8909f13f09083909f28b88dc853e855799aa110a25b094f96a3e43d8b5465f29f66a6414b41d04d577842c74ad7c83e4ca8510a5092145d12af1f2cd0f9a090910af9508f94092745d21448654ca6d3ec110d8d8a110da0abcf626daa07d1d6936920e3391e51d9c77d8c4295e7b2a2506663bdfa284579422ccef42d06436d0ce3da364f8e93707338a4223e6f490a6479422bd12037485433707b23e43414dd8d3ea9)
(k 8 12 0x41d1b4fb344b4f54f8af3bd430910f27e8241c815a93121e8166887a154248490a7c42a044850a43daaa157be44f96a29a0c707429faf91fa9f57b247e883d4464a57417c8fd25696c1e121934f224bf0bf51b0c13efd3551ba08fd3551b96a6e4209f4dc841ec53a089b90bf421682215f30709f26e42d5578cd1f2147534ae130708557826e4f42c853666c6c23a9b90b5542a90f940941549094847c8a0a6e434d0f946921a0c969220c632a47c9212422dc96929f0fea5152cd5088788926e42a91361ac9b878a10c640a6d06f9084a428935884cf48ba2506485091414290246be459d373dd25369f5784ca7c25633499a166b074fc25eac1))
(br 122
(k 7 13 0x1deb3142cd839ab09121508915a8232a14f9231766c44779354883366a9f0b766accef83b243d8bf10f3da6c2ca6a424992828f4d9de1a2845097e19abf2861327047b357e1094298c839fccd50cd49392786899224a121a13d427b23e42127449224c9950f3342e88aa184a6d3e04d94244922d5a5c8ca5889166832708f285aa142792b2890a13cb5683212962947d13ebf0a395a86830912784b25dec1)
(br 119
(k 8 13 0x4841658613d7e9d0a14ebe4242a14889528586a91864b4951f2ad12a2cd5b1148ad46190d2b5364aca5ab4fa12591a829b15a7d42842a0c9121a16cfabf0a59f284d54eead9d848b5442844b553e48d046a87daa93ebf186a589b4243f92259aaab62210746cb69f20cad02151583a7cb651b0c908752b4fea51464248abe4a93f8a34195a7d22228e520f99293c27c9c851f315a0a4542c1166568a12a45266a50a8ac1182fd3e883a5460a8522c9)
(k 8 14 0x6486182dd653749445829f13a22242a456a5251114288a7c1f50a554e67760be4524a4922a1838464f94b5230723a61923115a8a9324255932d1f31112b4d6122a5921251c4fe0f74b33d2632a166acc50992262f9087a2a7d7ca84839fac94e8292a1839fa7d54911222465317ca647e92525622a910a26285839fac909f2326487f19cc9a4acc5493e64cae0e6a84293654a7e22a1669250fa22a7d56be41f64aa915157d0222aa89f4a524a8d3b8a5215530d26211aad194d52161a13f3110f4fc3536668494c64095af9192a913a3e4fe468ad7e925549dcfb4922a0ce3fd2c31c9d157c91528f255486a9643d8852da7d364d48d0b69b06792aa59a52a84868a10a5869431d5483ec74ad7c8cd1aa4350a9b4fc4582bf)))))
(br 77
(br 95
(br 96
(k 7 11 0x3e509454a09ab2122a909f2485ab491aaa114b8b89dcc50d77815d47173e452a22295eaefaa85b9473b95a0c5c98a50911285531d07b549a27c8a11a2f53183e61a62cec4ba86570f062a1b41428478c5409cc6a94a792162250c8f0d1a1a1a47ae5ea14a485aa7910f318f61ec86850a1a0e631ec9e6d018e526aa160e1e4a3a6e854796d429f)
(k 8 13 0x22250be43e542d50f92cd32232455f27550af43565616643657253f61ed121e24b0f11548632495f2755081d5f2a16a85097a77c1c3a92b5ea3c95925444fd8ea1eb75c8fd354464fd87a8da29d13e6aa222f49916595a32889aa5909aca50a8ca4a6aa229f5088e93f172564faf424e621e47f50bbd72172fd35487a0e7eaf44fa3b117cb348690211999a429f47850c344ae1ebd21ad1518852324a5191d5021d49fa0af4479193e53a24a7b21ebd17a4966642a7e5249572a1838d110f27da285137a0a42bd7e8f9147411334861a7b13a4797286c744787b18a8f9088f7ea7e22a9))
(br 80
(br 96
(k 8 13 0x18aa93e42f682689f2314f590caca18c57c9a2832aa5e84c5aa7b46da2910484f6c55497a234c368935123150fe99a42c57cab4434f93442e4a986a3a475f31bb996b01e4bad568973431aa8a92956c1e9221ab91458d8850da3090b457c836aa642c514a18485a28856ab46224251124e42a2b217aa7c6aa3a3546ab45060d551b4447986bd489292f494b443f88f15d46a9568652e43fb543d4ca3d5aa5cd0c329721fc9ad15ab071223c9515152136885335152da3d3f230b994929314f59a862cd55226a32ca4f55e9298685e886d0d3ef59088522ab926a4fa7610b1b31b15f24544ec8450529868630f6c37f88d1ea7b4ec9490929a287d3142ba143da766a2752192c6da30f)
(br 102
(k 6 11 0x2457a8f09f47ae4949323be331b1de27c99948832464b6529f26b0f8488ea522766a38acc4893ebd1722457aef8cc1c7795224662d5042a7d661ec3545e9728f91a7e2f11)
(br 84
(k 7 12 0x4544663646e2a4cc91a5aa392bbc10f61c6d0a518595119b93546d25879ec9195c51a22434ff2764a8db0d5ad112343e4a27c9113b2547ae4908a34b50d2e486c864a464f92e60e10a204f647cde2223af921e4f843a8e564ad5b1921b1110a568914750f3193743e5615b374fc8636c50a37792128c90a45a24b49ba3a2147548c858a0f23acb414cea7f24572d5)
(k 8 13 0x88c5c486224351b5690d4850942a7c5b95a8490746d0f42be40f98793f1b428854c88dc84a1a371556842c3c7fa36915bb4427e2a5bae468a2a316420b7344ea4193f214289096ed148b54214879b58a454486327c961849d4424ea5698446e4e3d52e242959a5093e62a915e88a90b250c59090b1b0d55ba0c354f2204d58aab44564a43c95cb6366aa45a2a30b7779f2115486327c91544612752368392192c3c4564a22b19444456327cc95de425117aa457a087c6d66850c3929060c39387b8ac9522a33547c8a312587a324f61ab5a21f27797b45454454ea2f5228f0f5496563a9222f4b387add729d))))
(br 135
(k 8 12 0x11b908a9244a0bf61228290a14bd102af102cd0f2a97cb145e8a92f69215335215f215f212761024698c46a7d5ef96288690d3c92f217ab045b89d598316331b18b0713b2f52eb7958b74261a22afd08d66a6448ab457addf22a42de530d1023b865287153150650d0d1439dd54c54551af960ae44545266e2a49d9ac648693b21568524f3152764ec85820b3434346095ec521a2b47b25240a8ece9712221a994a50a2cd3a1a4b960a364a182850a53e58277085304c6434f9484f2af060d061abd12b2cd464c9415652942cb6361664287b153411e55e5ecd41669d166a1bfcb9a4c9426f4113b475797b1917a9da46274a9a0cb5fad1)
(k 8 12 0xfd8b9253f53a1312d95f0726248b54fd66ae4244ad51b4424572292b93153e2b456d25de277433f428e932568b047e8a920d1d608952f4c13445eaa55a18aa915256b0444552445de5057ab9478a90f5779525eb045e8c19898a2229db0652d15183f51162aa44463a4acef2f56eb91465bb465a970915c8f9244d15183f62e3f4917cae55e264910f548ae59a0f957b1418aad57b443456e2b53a222f966ae5060a32dc8f489eabd0f548ab4335f22564889156af44889156abd52c50af3d9465b8bd236c556b442451e3445ea233323afd1ea5797a915b8a94c48f56ae52f19))))
(br 89
(br 141
(br 100
(k 8 11 0x21e6b1521443946a90f642b341a55a489723e4692431d245523e442cc59a930b98a898b150a28498a159a10e3d90aa112142b1442926d15492b0e65493142b1417d0a62b45472d10e4b448cd4e63450a4d62a21c915a894d8477cf42969a9ec8f48c659abd16a668cd7e952334fd2a48a952ad264b22b454a645689198be6961234d16a5499a493f48aa8c98a322a5a29916a232618a88721e7b24d52ad9a8b0cd4f94c49092198b148aa42629522bf0f4ddfa2bf4115f2f88e17e1f5396b450aaf)
(k 8 13 0x1f25ca32af17228d2b10a2153a54c3da32d056a444a4f93fa15a20ad4288545522d1518297158ca444294624448ca4f93f91a49456c5632d122a1fd6eb94e83fa1eb715a42a2224b0f10a9196b455209aa44a9c3cf71966a848c89595215a4c98495c54a950c64264a90ca918c881244a95689f628a5a4d7210a7f3bc264c3192a542f9b286290f8caa446656b9968cd0b0a45526687cb1454c350b5f1524342a55156be50b3711911d328f64895b317cd2e22b5))
(br 149
(k 7 12 0x1522a5a2bf0935482fdfe8551b244b51524696a15a224252e2b194e88c96eb96683d9470f081484d196afc68972a154c944552d689920a3aa28f54d9285848b925a508a14552d48b453a3e42b6127ca441fd427a8f5649f25cd4484972425eac55a842cd4a8ae45a97af90e22850a2045e9ea96a3e6a5bb259a324649f41ed42cd2e4284c52e61268cb55307)
(br 165
(br 61
(k 8 12 0xd1043d02852b4fea11154b49aa2a96a060ec90d14b5115f9422bc22b494b60e7ea052964aa44a9222fd5226b0926e949298c953115084c4e64b53140c1cfd64b344c88c9f3071378cc45424a419b3584898d4c2f6a6918c891293317cc1cfd15e4f9314a55a315231140ad4245118c8fd12696a2257c65a241d253451a43c91115424f94888ec659a51c7d245a3070ef489a266c4454ab54201c5233584850923197cc1cfd12238894bd6327ec456a9d)
(k 8 13 0x41d0a5c95aa10c583b2421eb95084569296c1cfd64aa4234a13260e234c97e8b91728d3256ecd1f2948489323389156a04b988819ea6811269687ca4622b97e8f91459aa462630917b19a98914c5f28183ad44e922568ad3344e99aa1149204f956ad6220d14eafc10291849f224572b519ac97e915102910b946a645c94a488812e542cd212888917c8a5444919de9a9553d448ab6a709262c90ad48be50211d7ca648889fa49c572b519a568ef88851d6a992b456a861210f8ca634913eef5c88d2fc9297a56a84246628e93156ad5f22321f4913d66b0f68a760e5b))
(k 8 15 0xad192fd14264a14436223f5724350ab50c97e96ecd15a2b4c9578c9222a13396ea907ea125ad743451a5096a25afd64a168a24b0f3261aa31225686899a912b54228ead28e915a850b35473f5921225492d4543452256a7496aa4cd8384895aa988a8426aa1849f2264917e8f94252156848aa4cd88ad4425152a4968a9a49355092d8cb360e5052122a54b45fac99b8fd193090fd64a5a852227c88c9a4c350ad41ce3290a2228494a6f11568a14b592a913e02dcd65b073f592cd5f866c942b4913364aa109188ad4c904ec65a22bd92464fd1fa8cc456a4b50a66a0c7ea1208164cb50a3f5115a8c92859a1dca14452d54afc90864d356e4b5fa1194e850bfd52d192c3eb67b))))
(br 97
(br 141
(k 7 13 0x5ec645a8a91dd42f92321433544427d6a50c855225c21ea3215114495a4fad417d5227d6aa17cb1443d524e96a4993e13b444a12b56af9434eeb912e2449728c2a4eead12e1aaa9222c19b846b04b69f508a327c0a93da855e4f97e1ed1)
(br 61
(k 8 12 0xc18688cc3d7a1194ea44cd23ad5305dea10f95a90726e2d61b113554226e485aaa125d52c514611d6297a6aa8d424444ee1ea354afc579822455212220d3aaf2a6325f84893a0bed552d42af0c6a3a861ab35a99433f53f9da8c28cbf42899a972527e51b55420916aa855ea987b444e9824843ba45521dc953e4a952d6a0815abe477a8452ca14eb44276969baa63225460af4f92a250aa44e946578af1aa92a8552d1878285f2b517a17c5750aa57ead)
(k 8 13 0x77a84c54f8d10f95aae5fa2fcb9344438ee3353ea16a877ae49a9dea16088d093305de3ba843b8285114fd2ddeb50a14f89f4eafd5a3143055a2f4b53048533542ef18a5f8c55a85abbd42f908387b460e17e62be462af43f61ed15196c29411a933449f87ab58231452e1ed15789f24c354c15c87eae4d568a355220ec513ead12162b546ab342060e4851150d075691552c68c3d216aaa4549de2a66e15ea98789f1a22229f7799c3692287d0e96c15083be0e60888c74889f35552daaa120e7eb14354c53053e8684fb15f2434d554ab412691548674f819e969f608ef12249aa4262f9a5a7daa4251122b0d1114f9264455224d22f956ae56a0953e4a9878f92a56aad12254b1443448552d5628952f5ea23a48b55dea111956848646ad5093f87b45466b)))
(br 95
(k 8 11 0x204bd344688ad3257ac51923252a1c4c57c8c95e89ac3cc968864a3aa0c35521f3552b51d324869fea98b92c4edf243496b14a1548a915264cec5e992568c962c24e621ac913240b046293b25b534361e45592d122e5e9a27789734a85ea3e42b57a6ac24968fd87b443690f4090f68b04304ad509195e955888813fe5a45e76a93e9ec485f2649820a1a8a5b255485eaa4c10d59698a1534186b454a22af90a15e8816ac2424abd25aa496915839aad115210256be4d1498ef1aa7b50b04fb2b)
(br 104
(k 8 13 0x314a10830a94d6362a5aa915097a132972a448952d562cac27d7a409aa234d51aaad9d8355354689d35542c131657230833d8c54f95a22a4ec965627c5098a2857a9103ea5d7aad8dc642f48d3e846c6d8a5083548d609f4929152a582a11fa4b49f8db14be06ad4d6e60cac868fd455214a5aa1faa1c558262ced061fa6aa364a60f534fc54915508d54294a7acac6a9353992e265493e50a35552c506ac54915093b579eac135c3c2158a94a1a4ec428ad8a9526ba192d2a625298d4e77158384b68a6b315fa12b311aca1142bd1195e842d4cbec50ad9a98a8a84b58a6b42abe36c9)
(br 98
(k 8 11 0x246431b0ff2431b48af42d53e254bd50c44244a15ea1a6ac247a8c63564643c579eab54fb0446d12225064fa562bcfd0a17fad63226b1b1824a97b3b0871f4d542cae1ef912a4857a1ec15b215ecee86838485fe1233b47af5fa2846325457a7c26a918c88c9cc9721642bd8db242366ac850a5e83e91e56848a3c3e9229ac6e32bd4b842a3cff5a8914344edfaff06b121465228f5e838d052142c6d9223c3be368708cc95fe2569ac642b8f7218d9216aa4542a9)
(k 7 10 0x2d4c11115a99295232465098784ba2b194888ac1cc164af45a8a92563547ca3b1b43ad446e32465f28484553a4b5158dc6522bd06acae46c150bbc87823d2e9112ea98c90f212548409ed1b8ac654227cbd2a43d53e1425f5e86b54c3d8242519232ef0ef348f54fb04f9091bbd0ea95a95327ca9a36f91fa8aa12bd2128a92354cac408bd232818aa1260bd592ad)))))))))
(br 97
(br 119
(br 145
(br 136
(k 8 12 0x55b5456a8c4289f2b50252c8b4e85694b4193f496aad45085096d5a6385fa7cad51b4422c9b2fdfa568ad6389106b48a97271aa56c556ab91726a85c98ab51aaa10c54fafd162fc6aa85362e483b148ca0e915583156a50a44ad9d835ad41bc771126b26daaa106a8e3412460e0e2c528546ab8eaa416a9f5c95a2a5361ab313d47d10748ae43eab55627c8314641868d2d3e6b1224f906ab1452460e51a6d42c1)
(k 8 11 0x51952156ad3557215251afc4d8ad51856a8ca96aa85a21a2569564dd24496522ac9ba4a849cbd5831508ca45315c9a22524a522d151848ae44db455a2f49cbd5830517a24eb513acd50838a2c4895a9b09b9cb1c0eeab98ad4142d59da32a95c850cec4c5727a94549c2447d359073150aac9d893d244895b3b509251f43ebd6722769198a6d820914e68aa31425495a499073b1462fca14e53a555391233b54a2da307))
(br 153
(k 7 11 0x3e47ccdcbf08b5485052983a6d825f8f95ac3449e0e20e9b1ed822965b20e7ea2d6a0a193c1c5cbf42a4f6ad5fc245e9422b426e52c186843536c1928d1136ad09cbd4a14db0643050b5335422745097aa918ecd4d82853abd142cd0a1378bd5faa4f62fca12d49cb45462d45f93659aa4d10914e96a0fa59a2cceb97e850a746393a17ebd549ec2458e4e86f24aa154a6d5b19)
(k 8 15 0xc52845f85da866ead12f50b044bd6a2a490ad5aa25ebb142ab15ab560c34419525d8850b6ad15a41b044895aa915a20d82344f6bb9b8bb0916a98a7b182ad558ad15aa95f8a4a1a892fcaaab41ad224195a284b92b5772f5ac442e4e26a95a42a4e16d8224448a2d520518ec259a30551223450f65ea8a1529a95d23095d8cd0d548aa46897242aee5a3e4b9424888c584aa4568775da4a2446f93b044a5250e31d5483baed3960d04629732d5585095b091fa5d838ae462a44a1849f31d10620e3a2e5762a445c9c15c7750972bb9b891142832ee5b115a856a844d916b934450b343163a9291d36aa44295a2b5061531d45ad57f07)))
(br 131
(br 141
(br 104
(k 7 12 0x1e29898a8526a1f4c5828549f44fb15e2af11a1525da2de33b2624d4fa146429529f62cb45152dada84988a98c8a99da5a13716eb29f12657ab446aee0a176a906f3548548abc0e242cdd222da629f78878b14c113b5666ea926ebb509dc31d761129d21e950eea1578bb0c663c3d4615e892146296c428a92165a8d08560952a14f94c8793e18a3896d223c478952854b51a2a44d53a54c9542b3)
(k 8 12 0x8aaa57aa125298929509051370f24aa154849543295e9430ee4dce42ad37316382f60b3986b04558c1509194c408737549dd6af919a2f448a4e4d4ab15b37aca85520beaf122a3a1ea90e2bd16a2255e1170f54c35e215e668af23a7754aac22d122152a27c953bad415e8951936112af2f53ef110f8e9315a93178a85f2c516a0e2cd508c54b4a119a5495a4287b4aad5f21f29109f8690d315f28519b250b52327ca457a7178acc50850a76327882a4a69322cb31598c966274c1126b598d758e274c1176f121e30682176771768b78cec275e2bd8684e887a5ad554893c9582a11fa54919b294222c779d82edfb3196ad424455aee4a60bc5f2b9))
(br 157
(br 104
(k 7 12 0x294a314663ab435aa4639393f4a93baec609766284e9ab2317645cdd52a1029294cd5769d4184695329a98234d6a30fd2455a1359c9fa46aed3a83638a11556a91a50aa4529420e2d5549ac38a0d170f091578a1106a5176a3468a3294e2244a3629150f626b2535a440d638cd6528ac3c48d0f9a845a862a92aed52f1071418714588b5184553587a2d52bf)
(br 124
(k 7 11 0x93b0454a8454ad44d8284d6a9a98b55558e16aa908560922c78ec3c5d8a9558c12ec2450f6aaa5423f43b95619d16a95a9252ede2b915a1e21e2b9285169d334e21726aa74cd4d8a326c3a8a18e8b987a2d52bf1e2568fd2a4549461473945bc64a045c3d52ab152bf0a94592ab511622d6a1170f54a863ac5)
(k 8 13 0x1564dd43291375693762c2443d8af108b5f8ad0a9a488b9bc242ec4db048aa4aa956ca54228445aa57222cb9315e2bd16a2d40e31d45b161243c4dea288ad44750fa09095096ac526e28cb588afd521170f2743548d504a187aa420c7755854682775d8a91c516b55c887a6c1dd6a4a4bd2a61ead1415596a2a61eb960887b145496a1dd8222c775dae5e30d1394561e2aa45663351118796aa9035c3d46419291313ba34fd5583bc8c2fa1a15e930f4db055a152f12d438a2c4689d7ea0c5d846c361e24a7178a6d72c7)))
(br 145
(k 8 13 0x3c43884fa6d42cd16ab90b5848752b53655aa418a56c25427889b13626e52ad60833543090509c59a62bc56614226cbb568f13552d62c25533508728d0213548a8de2232a1143090a31c58af10e2b9458b9172bf182335024e972a1172f14d851542ad5daf41564dbc59a548a90ee524a49dd36c15693913e7117a608bd56882984a90ea60bc6929b2861c66226c3a8ca5a9c692bb5cb1c2bc4d53ea3a28a96a8af13ea37884698a9ca141c68a9ca4417e4a511599c68a10a7aafc8d9ca7428ce24b58a9893993bc431e322be7227572fd172354d6a9459193c4429ea5146090a56cc4ee8d0a29dd1a54a843f45166a915687a9648528a7acd4a2b1d3a50a0d76d1)
(br 85
(k 6 9 0xc131460a844658aa90c156b1c222424caad60888b1552136c12a5730d222508ee142c12a5724949b62be421444632f15a8c53e49126a122718ca859a284851dc4950a5099d52b3)
(k 8 13 0xd10913ba841dcc79ba1ead2fc24a8ca4454ab66e3c4cd15aa95facc2458a15337232836885a8d14e9523458f19568d12a57f5b02f5e254b142a5aa38ae47894254b461e3c4a92e4d10b938a84ee4d46a8f5274a138ae44e94a2155ed14184896c88a328316a7e8d1429e20ce38c25530f598b52f42f471315e23353ea10e286ae43c4bd4f9294647ea33471e30f4e53ad1042b453a7897226a712233993878cd45250b0d84aa57e8b05ea7413f495997acd508a17c8f927287c34ad21e1e55ac75c90d10d56ae42e61e7915a1aa9f244ad9b862c24b987a842f6525c8bd4461abf54816d3f0d05ca0c4a50a54ab61b0505b4f98e5c9eb0f6082a61a1c542bd09124a8521e7166acc489aa21ea9428a93e4bd51b14869f25e95217b0f638c760ae5e29b)))))
(br 95
(k 8 13 0x9d94349e220a145d0c566874b87a7487834bfcb97eaa40d7234f92328b4387a8c5a90f4755213ef12d4a91293894278af44e9e24db45462cc45a7488aac5eae419d72d17e859972b526e2ce52a9568bd04e9c57ab9093172bd4eb445a840a7d52ad0813fd7a15aa92f54268a8e47191aa464c513662c86225c887b5448d3988a2a13723137434ee1ea368bd42d5e24755223aa93d8a9568b96a888b14bd156459254da844e64ad114226d7a47622a95185abc4a916a549ec204a12e56a54ab450d7250b54315e2548f13a8a9569291174387a8e770d)
(br 89
(k 8 12 0x62bc447556a93d42a542d1054c756a2d4cd7a8ab3c58a274a9689ec5c90f093153a5a0d3b1968bf454888ad4a11115aaa61a2d5ea04e9527b26e4b0f10a28553050c74887ed2ca14e8a154c65a2ad0c52a44e9523fe32ad11a5c95231c9d2e4ff8cbf5a22b5eb2310f7e95a43c87cb49c9f254bc43e50a2b552a11fa13a56d3749552a156c65a209bad5f22f4b5789523c50f68a145a942275a22b2b554ab61b1b)
(br 77
(br 122
(k 6 8 0xad354639aab90f6435aad117a6890f638688ab639ee66344485429f91b0428cbb908c75c83c942bb354274c787a8da24550d243050a15e967688a126e5c9e53e63c3d8343)
(k 8 13 0xbd236a911b50ab405753d42a98d8a92f5e2a308528de223b1110f5188ecddaa56a84474ad9ba1e78cec5e8855590f53c8ecdd431b5488787778cbc609e333152415114e9aa176f143d83431522a5aa26ef126e879e33b13e3686d3ba849b9e282c45831b5cc3441666414f128e3ba8636444285527b223230569772150a2b3b0f19aa626286093b5921e90aa4f950c6e6e0d24291b0f087aa5fe30573050bb82921177498aa1ef10da3c448b55524e8d54586d13aad12343cae855d887d9d46a1a185d8ff54972fd1727fa3646c287495c9e48d9fea1548932853a1053cc458ead1527891163a4618f4f8da8e3235454ab4c129f2f1527b28ca28bb90860cde1e286a54e4bb43ca378cec829e24ee1e3c69e2747cb0442890aa54278cec2a44fb0543119bc6e1ad1))
(k 6 9 0xada1cec5795a2b47b4ee1ac50bb3b93e436226a8a1b1cd55c90d172c760bd40afa1b5516354c12b48686aa2e1f2f9d92f087a75aa6091956d0d7611162abc63a768cab4f6d1))))))
(br 93
(br 145
(br 122
(br 104
(k 8 10 0x8550a6c5261e8d050a6e2a8f28a8a8c926c5f89b4ec3e72a317e23c4c97227d3abf9389d0794fa644ea8c4e9724c89950a3d37111061c51e4d4518854fc9d7e11e5c9a4a18a12e62287d049f4db0490828e4e28d36bf888a313ba1afe1ed50a327e72274578874ed049ba522868a9f13e4cb566a2745188550d0445b545c97e24494a159250a7e4e2641e4999aa744ca146a972524993564f2d11e4d4e65c8590ab354ece51b07)
(k 8 12 0x669aa4da64c922283a84889116aae423d6a464cd508a1c44245368ccad7241d929512747860cd60e2568f41d722e4c10c90e2c19ad8c485aa509925c8a114285154b9242849c583275f84951ea108f50a64d508f4891941d4223cd5079a1c462eb926e5ca1e1aa15d1e855f88f2e542c14da7c23d8211138a3c4a5099ac1d422641a52ec1232304a32128fa08464da8f4fa8536bd13215b195089aa4494c1d922344da3288a6572b3))
(br 104
(k 8 12 0xb383a34fd28622b43a48d524e569b0fd598491e4a13f60eaf1413553623cbf2ce88a2f433f57235515958a13c4fd354b29293f525468a96aae60f3b0a596c910e69db1e0e8c89dc1dfa464fd2327eacc609aa2b6327ec1d5e12b190d54e9827ec447e91e0d3213f55a0f150a34959a5462e583054dcc44c95a2e42f523374796723ca11154c95a4151f374d82e5fb115f8c92844ea0c354da27e8a7eae4236629ca822550520a85949aa325051ab299aa460f27105478a11a447d0445eae8d8691528547a35662e454a147e8b323d52692857e11aab923252642f4a147848a3566ad08f9b95e5ebf63217b190ce5151f2511ec135656ff)
(k 8 12 0x1923f57293066bfe4aa123a93c44649821094a5829b508c909b50c26564744d4b550c25522331d42484af41c5e208495ce29b50b342a4fa2452a50919286121f4952859a2654957b256618f111118eaa4524d5548d51ab494458e2857b09212426565eb055a52c98964a296b0919a368995087178a6c98911b1878d5c266632d0f223de3114d9413c488d0c7e93626c7746cc44756a4c4f146a3e764649da34b1a76a90ad3292a92a0a23de29ba4b1c24c59a1c63ced1a25a50c248e9ab3b548a2a772911e59c2496a4a82bc463905254aa5249578cc44c50578a4aa14dcad7307)))
(br 141
(br 119
(k 8 13 0x9d9ce0ec916a8cab428d2e23d92d110a608712b5260971bda32d46546a109350966039cc50a59a5483a85931d1a224cbd8c8f946488a2ad12cc378d1464c6a350a6c46449e32b550982a5059926b57c8952ce324641ccb383a55923242652659c6542cd1315a8d225c991928f1f23f5934316ab3968ab1324f8c623d66b58889bb042d532b35088caa4cd157151934528a8a9322ab1956a4464b1c88829aae5a2a7271674f4c63219592fd0838df414b5f2584a0a9b07102fd25a25a4b94c5f4085337a666215a4cd3d278c8408f28f10237a64ad88ad526b9)
(br 104
(k 8 13 0x4b485137829928caf48ca6ea111a23d9218d430724a4ac54cde0a1471112ebd24e32494264799b937a1d14912565051945e4aa350849c6442a2a928429330d4566ea106a93315488a151bc6629b078cdd2621e791aaf10c6a1a182849d9de6e1cc634ad0c938384889b4289ba2a849bb2566af0939582f4e31911a2e64743d432559bfc27c9b57aa610d11af13bcec3cc443b8c618d36afa186f08d63cdc49537829e29b0a93786f4dcac4ed1a245e23f593074983f526c909996a3566b9)
(k 8 11 0x43a9e9307896b110de9ba86861526f0df450deb51528cb1d268f1053c50f286860f2c72870f49a6c2956a26eaf6491116a8788d26de22d5318ca6572b310d23b2b6090f465f216af9050cd4f966bc410a4d522958e8712844d67a98a329566b2566102b3232324b598a4c2cd4249ca92ad0f49cac7884d9cc632cd5e18c4dacd422d4c728a5a98f370775aaac3c6770f49c340ee31cb4514c6a1a182d58e470a695aaca1c3d262bca296aa10afa64fd9888d2864b2d59be57307)))
(br 122
(k 8 13 0x354568b32f60e26daa9116a6695a13a7fc85153364a1deb526e77af612a12324144898f19479194248cad4a1a455a2854141443ea25992950850a1a71a0c260e21f096aae418e7fc652208348a856e2ac27ce24cae41518aca4da4289313e4adccbd4889551a841728746ace0ec90c92e68621e934d86324eb91378285cd0e1e9b4f884a848790982a6d7a42484909a0aac84b2420e4284834ce55a13a834d9730577b048390796810a48a0d6f151298ac1d924b45264b2106950972c18284e66aa18a12656e83051a0e8746acc5992508d9da83395193ba1a6e1ed1)
(br 104
(k 8 12 0x8f16ea1a0c496329b9ab1516e518a347c14a29aa9b99282c1c2fe8a9b9aa25ad58a94582937414a1947198692d1aaf123278c343565a4be321a52f132d578c54244855b849c855a60c16629b0569055ba145b8f1348b748a850624b5524af117f0d1520d32192c142a4ad24672484419429192c652615a524a13d9053c434afd1f2559bfc83a1e26ca98a859a6459c1cd5968b3182649e2968c182c5c609928287578c3418355324f13884cbc536415de54c5427497a453256c6526b9)
(br 119
(k 7 12 0xbd3243260e1930541d82a120a8cab428ca18c9312b4a160a948c90745450c15829b20e41d9220a13641ca62aa1608c91269924aa18cb342fd826489b8c8bd568b9992908c12b52217d6a830b54c95a93232a316a26eb5499414b5470750c24041d230550b04c60be4dc644260a23e32ad038d052d8e9058ac1d26b9)
(br 131
(k 8 12 0xc1324a91e224e9f608a354a947883ec9449c34498f931a85829b12a50b343263a284718485ac24a919af104990b1d4aa1ac94387890950b3536b317a5490f7c82cd6b4b0bd244b5499662f4a920cb350cdc2a526519670f84ab418e69286764d869212a09452d5f2a1938772844dcec4b4508692362af121b0f9da0c418a15f98e8612d46952871e243c9950a6d665050543c25676f11e25a956878b559aa4978c79d91d21f3b5484ed8ef10812dafd0f4dd445a98e31cb58697e4bd3b87d0c7c85097d224244794152cce8d0bea95ac9d26b9)
(k 7 13 0xb928c16a935cab46a88d2a5821294251a54b054a0b293146a103ca4d82d54d8a5284c904da8464ce612bd59811ac135507431e2137192324dbc53227446ad4a9568849530f28298ad5aa23482a6c0f28ed557e829e35711a549370f60a4c78878a6c1375178c953226c9388da8c9454937570635fa1f4360a85730d)))))))
(br 89
(br 141
(br 104
(k 7 12 0x214a127210aa34f92d28522f125a245e2214ad0f956a75429b0c551932328a5314654f90f10b3741ca590a7c9153e537251253d90a1373f936854f92313a8ac655b31508216633764abc4e9520771cd329d2a65a26ca7cb4bd2bde21faaf64ae42a54238891234c95c8af15e9124678a1e8d10a568ad4e81ed0a9154a864a21492aa478af656ff)
(br 119
(k 7 11 0x2aa917cb34246324c49196ae447572ab054c44214ad48be63a10af96687e99a2662b311231913e133318ecb48a952263154fa3b115cad41f231a1ca58e84dadc8a9078eaa44cad5724659aa10a1548855a87c943074885065ab55c8489294c50a5e88550c1c8cbf59ac9)
(k 8 13 0xf94ac88b3488cc46492a0d32b5c8ad578f15ebfc14f4a90f38a859a2d48c843a3496b14aca529b95a6acd788499422866e142a910a50a452b1d08f8c94210ea1388948a18ecf5190b71c50b314ab3592050aa44aa459212a915ac742d4f1628f1928348d6b54aabc245358c885628bd3883c4b50e2c998a1448af4af4ab35f22830f1315ac744995ec911922d5e464c93c57b530fe11a78a74b549850aa4989e2b5438f14dcac48852e8aa14e8ab285523259a18b3114f48c95e253ca5a1ca12bc98cb56af95cc1c78850a7d6a64888aa44294288921445522851178888aa54ab509554942c98e88887b2651526e857cad416b314fbc43189a2666ec9578878b7509e29d08c9d54255a1e4daa4184a6bc51e465152ae57bc5323c622b521e4456a64b1d730d)))
(br 149
(br 131
(k 8 13 0x455931d0b507b50aa45eb166e314e30904e9228d688b707b48a5592f50f14e96a2d51eb910916ab9095276925eb34e2334d109155ae44a90a48891518952629166b256e424f12127a972b50ab5c92d78b358a4b041bd5a2106f5648c984862c25e23d442a96f90e2f111a388f56294b4c5e2b90a1388569424d20c509c66a2e58b095a89b972b53242d4c92845098af1268c91e2a13885a9c57309548a110a10a8187be49b8852f4f528652c90b74a95250ae42550a5e8bbcd542f166a1c2f448b14ad2866e26e91a1ea138887b35f23349c92398a744ca447a8fe54aac5b99a54a85722f43e69a17a71a084cc253191ae4164914684a64a4aa153e7cb35e29b)
(br 122
(k 8 11 0x11592a7417d3221d43129a5a865f56ad4cd0b7508b5428b52a2831022b906a1569192d532056b1d2266a0e7309122879254e92310705090a15159789d31e4a236730f51b449c89ca2a914a852e2a855688ccc410b43988951025fa8ab56a14b8aa1e2548355a459a2d50923a48e0a8788f206128516e4661225497a3420d22b763c542061210268c3d0a4542558f1943d233951b24828c7336321a28d2d532184d121e41a444887f26d429d10fa090f11a5590719232466730548b356eb9)
(k 7 11 0x212bd27428dfea92d455c4ab24a95bb345a9522d5325687f8911a5e2a319a3fcb948ade5a5eb144256a788a92b42d4a984b24475e2274b54c8a95bae5264249d0ad84972a905297284c65322128756ad542142649e309109509e29d2d57b0d1192dcbe418852744ea84bf3c5362342dbc44653a9922a54add720ada4a14464bf2f672429e2242a156a744960a4961e4952616f2550aa5fed1)))
(br 131
(k 8 12 0xcd10956932af15e4ca1268d14848856682293f353444f99254d249957bc42159a34468ae464972ef13a5a99b49b18c93c4d1494689e3492e42391a995796c2a57e2e509335e2468b919aa11de8ca125cad484bc50e2e4a1122f120c24462d1509788f15ca34639731d57a2c3258e2231d54871135525e223a9564a159aab0474b247632cd5091d54838cd450827d0aa166d26124742853a5499aef09ca353a6688ea8553495c8c52e4cd42466a442f4226928566a7de29b)
(k 8 13 0x22c4151a9b0455024ea6ca9509e2af222146f182cc44593623e8221ea931c7e939429224ea6c524fd87a2d1aff0b5568af7e8b53344d9fad1889393241e33962a8c2bcc24897ead15e5ebf6121228f046b467264bf4a30d15493655ab5fe3f4519faaf1531124a7e94288afe3b192220b95ac466217afd66896bf45486395699156a95a847aac22d52b55cc463aef0ef3354268855b34d1136335571147892a6cb93248d17222cff68a748ca122e442a96ef88ad53222a84b249d08128729a5956b5568854e5091396899284d146294231612688479027fce5928b1155089168a6d46f5))))
(br 85
(br 145
(br 119
(k 8 11 0xb513b83b24ad127838aac1d82a1232051aa58b1d0c554b562213141e4ea1129838d588ced82a50356233b12920f4993a8441e7627c52512575392cb562209f3f8b648c1d433160a6c6289f5a99226539324415159cd4ca58bf64a724e6225262b411398aa221cd7e137118ba7c449322243989f4dd253988b5582f513b4760e27c488c54549138c762213e4dc718ec45fa20f3b276b19158e89f7e93d41d23116a87ac644edfa256a5cee0f310ad6a94b49d3e2366b0958a9528f8ec456a20a8aa848abd4a08916a898a4f4b0911e46d285aa9b4fc4582b9)
(k 8 12 0x1112b454a3d2b0cd4994223aa90a123e3a284994fb3622bf0d584827e22c53546ab0642354a1324989429d023c994fc4488b562ecd084b144dc843260a4de13354fb057e324b9494d5047b148aa124262e6aa6d3ec195bd4508c539922182c52859a284508a16ab0536424f1304c9578cd15e66b2426c735f9aac17a91d4248e93ecd276668c98e87184b15523c44258a47484b5572a90f10b63fae59a1493d4b6d5608316128e90d529b959090c98e9ab3b07d60a6c2659a849099d8a93055e222a91aaf12724ae4a27e6ec14db158f07))
(k 8 13 0x2a6661e32b0f195ad4a949a3c356664995e133a0b55521aaa78d595ccc8795aa791d23aa7d06569360a6c868f931c23aa9998d531c5c89f6ab04272c14443c943218eaa66f0d4d92d0c15c8b92a5364cd9aa195b1454c7727cc7609271829b7c8a10af6393e21aa9abe72c113ec915e668cd958a5152af86bc40719ca3b3b669392729b2726494c5085318d2b531825092aa357be58a0a94da8454a4c2a5420b24d9cc6a98d5e3c4878eec108d78a32b521e8eaa5270d14214d5e9d91d2b4a10c929abea618222d6a5494c9b08f9383fc9d8254cad26f95cc1c5a9826495a28cc1126c95091915a18aa98ec4456b054a152c72624c622c14d893a84506221224f891a0c458273075354fe7e8aa9d4aab552211eaa94186be4a0a9f190d6569554363b111929589947491326a6266c7315aa4d72ef))
(k 8 14 0x78a942f42f4a14acadff1904ee7254b04f98790f7889122cc7152244f15e8a90bd2a5ff2550cae329b0bd4a8bd92882871649f28caf656234f125a4e437c657b2b5293b11a1f3175087892f17a7a329108d63ab4968f15e9055045bcc4ad5092d1f2bd4ba1f2b4db4427c50aa450a72bd057ce61e82b1d8227cbd31c952bd92054d563b0f325f22841050be8d57ce58e54b0454895aa4bd488bd57b240e30f429424d8c912b0f57be45497a2a4f9122bd4d90d2f54a2f50d21ef957bc58a3c4c94b49a92a4acf992a84255e250895648349f26f0e24abc4a135af4304a9a08854b53b46848cec9daf5e2a50de1f263508c5788a9c155a3c53e18a5f4943e52b3b8785f64abda307025e5a91689825a888a84464c5688ad2227ca329150af45e88aa4542c12d64e0a92229162a84224ad889113e54252ad63aef)))))))
(br 119
(br 93
(br 141
(br 100
(br 102
(k 8 11 0x1073f41f5fb250fd31ea70118e9324a2463218e8580af42d57a8ba3223242a5c4864a8ca3dfe27c4e64a1ec9f98a14246321ec48a7e62bd838479434294390a7c0c64c6a69f42926b580a5423e5a45c972cac72d4f94042a8ca23d6afd49ae418f01277074a8673f5261223387b19e0e955e9071fe83c947f96113e3dcc60e9515f13f372987b27e0e31d370142acc0c132ca6aa2cc9792a322152184832b043293659a160210a33acc4f8b33da443dcce0ea1)
(k 8 15 0x32d0134465ae40e23ec25961d463a153624d2d2d41953ecb5c8ff1534297a9b2e44b93ecb17a658ff4244c9370142accd73d0c12e61a30463a14b980823a8580a6cd116a49ae5fa2028521a931532dc9398a1abd2e425d26998869cc9d24c975ab2ca12ce132f065849fe688ff245660654661291509250a14364a9d0b748982284934e994509d44de0292a15372109ccc53616a935c83dacc938e8b32e60226cbd86896cc4b37fa544a9a25c8752144db054221aa11555096b091f28c97268bf64e214263093ea1abd2543eb447c84d9f61a242489d48584a856e2e4498f6a103f4d33b478fd49d7c4d859972fd3dd2c17c8f4989150aae0f13))
(br 90
(br 92
(k 8 14 0x59c042ce022ce2298bf407750a4e6f09097a98c759896bf459c444c92ecb9e9ac15649a3c468d2ad9da5a65849b1e2211ec718f37978ad32e96791fe0e699988ad2644bb2df2888205671124e435119d932936381848147840b2d671927696c0454c348ef59968671dc234813ba3e762348165cc41dcba40823a4ca5d0cd3117ea549da5a26542426224b48c9094ca85119384a95b412632d23a7ca8234898d7ccf3b0fe4651e3ba860f131131a52e4c93b44c999682349b9e602254c240a3c3e66240a6526077205268f23284a6542cd)
(k 8 13 0xa33886b48c2452c345289748c0452831d3784a641a4e2a90cb2127135a44cd8c84cc2428d32a5084a3a9dcf4d69107ca147148b3602b32022050129640cc4989a5f208539aad0104b9dca5c1e6232cb78cbe52227cb317a1133ba052e204ab97a9927707a584f96685206020c290a6632f966a548c9210d2817ca02141548b3409962662273849090e66592689be5112027cd0c4291388a3c3f926b348ab444c4a92d5186989bfe32245f20fe4ba8c598972162644c933ca9418c932ce5e15a932ce4224c97119478ee1dd26b726b0789a461212725dfe83c6424d325187912e811c44c97b194dd1e2034142c259aa1))
(br 85
(k 7 11 0x44c8507928d13a0c44909090da915186b1950d53c7749c27e5228e830789a843065a2a483a4f197e8a09f489a85fe2b4475460f7294649d899fe2b489b05f2a148b443b8fd0ea52c44939e8889b488a441ce7626f438887749bf52a4b51124c849f27e919506221ac8c91d43270fe4b4ee1fc7750c1e26b9)
(br 80
(k 8 12 0x7fbe4889f252d134c60eb929614349547277c91d4d94b57c1968294a4626d1107939727fa5e90880a0f271f292a6241e9625e42ff5194f17a90a5c15325a0a530789b049085cca60e2aa9b53d072e602cd09b838f929f075c8931f241d22a393865a54aba4cb31653494b7ca8dfe2dc348712b5225cbe4a5abf078992f20f130914ce5e4cc9189893c5448cd546bd848424ff4ba8c9f0a3469354fc1d9b191274cd82435015c83b97a3f8bd489672f4861209d9dc9236967010bd99c259b37)
(k 8 11 0x9d2673b262489fa254fd99b2c6393a38a6e1527ecdd2a930cb8398eb31fa4b419ebea7cee0f131727f89b44c4d9fe89a4c4aaab3b09b4a946cb7eb44498a380893599321fa389dc638b34ddfa935cb34246021469126448c059a4c451c058223a7e9f2a3266262f951a6c4cc4da23f4989fe33466cc5f3330f266a4c4ec4ac45fb135c89926e910fd3e5464cca34d83ebf6262f444cfa937fb441fa95998cb498fd89ae428d2a28c8f80932038b1d32935cb363297)))))
(br 137
(br 126
(br 92
(k 8 12 0x52d2f18632519414f73309d5aa0b312129889d23b512ab09649311a44b8ce13e122346f4e8d3330cf4b8ccec7ca62425924c60a4c44ee0e2cc8f8bccd278ca4c16b4798a5e2d51912a40c164f1105998865609a24c52a414b51026508d1a27d828ca7b095688972d66269b381ed7e52d57170931ed7e558912047f11e775ac1c1029333a5e2551e194953da5ea229623d571711ea5c1c1dcd14e8989a29d3286d2054a0ee47a056a4aa5e772d)
(k 8 13 0x16aad09d5e852e6288a5450d553494955612ad04ec1d194a9110b327c655a915abe42b56a3fc4e8b323e12a99feb525a196124eaf63299048448c665a9508f84ab56aa90ba8284c65a889f57e41488afd5ac10bd60859d2e820b261204910cea9136c13e8ff0fa9d2129693a8f0fabf0f63391e41d265eace32c912d5483eaa57e26c96aa5924144192e3389596c64c940856953052fc4db25fe12d3eafc5e9334ed2d3e8bd456631912d464fac94e87d24c49cfb11152255222dca2d2d27132264a9324f76f3ecb556d1))
(br 132
(br 131
(k 8 14 0x182bf1029a8abb297ac90b5326ca2cc7103366665648715aa3ec255c6411e915a8b50fac15f92d11a4c923292ad92f5046d557e122b31228f5aab410a48b243d522bd23296b349993b968c390733a0ad43d56b454791912299d54f50c3999233513117f334be2a4c53b10333aa9eb61514488d261ad53a4ccc13d40f6cdaaafc196aa27cbd7ab265229f2d09f3fd2d27122c955a844cd264d4b61fc7a9ed5f0f74b16113ec1264ca292b09ecea4d5ea5b099d1e2a0f76f9ac65420a1a7cb52708d3bd2d560a1999233514246922f564857cca9313e27c4f1fd267d07d3d87aa34fea15f857d26672821c66259899509fc4f9565bd4b509dc5254d96a3249ca4d8cb3a4e526c679a0a3d6ab9)
(br 136
(k 7 10 0x17ec1182f50599888f0faab276aa28327283217a84793b05252f55ea84554a15f8b084bd16c72f2aa50c9e0aad09125eb3568489869d1867aa3d42b524e294559d65a29498a5e3dd157e23c4bcbc8ba8e7b0fa23c7b3a9fc28475478a11d4f691828256f94c99d2f12d9594729327a0a3d6ab9)
(k 8 15 0x814f89d3dae43d64e23e5aab081988857ac14869eac907f1ed72988519ecfa4ee1a2647d435eabf12e3f9062ab2d066a5ec2b99944187d2e52e772b499a4ef519a2a4fa42afcf65ccf5098d1d33b09ea9f4351e2f546a109760886ccd21648b55683e9dcf50fa7ab2498a5a51a66bd2d542b70bd648992cc4ca7422a32a657a6496a8f8c8c13261a4144ed0248ad423cb382af55a12e5fab44b90d5f8c94ca4c25ec216d832d5c860d145159226e0a5fcc464a5a16e4baf5498289d5f83ba2e5b0ce8bafc6696a97328b54155b6116a27c619221c6c2b5478b2d84ad2d53b1923225c8f1fd6a4b43f8f6bf60ae45f9063b9634cd2e5bc35432f)))
(br 138
(k 8 14 0x2d4479654e88f669ff2516e56cbc489333fcf21a499b0d3a15c8f3fc52cf69d668ff5ac1c868ff03fe5a4ea857b078caa47a87109d92a442dd3aa15e8770597ac9c4894d50adc50cbd6af9149141938bf94bd55a1614a92d03596d84f6388999b532a10b5266925088ea665b310a7ccd265354b23c999689a89db0ccc4c8f74b50c660eb91ea7fa5e0a17ca5f270f592a5d4614319094af4fa509295268705568f52530520a52d3349542ff12650a5a4b5eaab5b824dfe5c907051514b6524cd4b7f9194ea847a8992a49d3e84ea4d72099498f67d50afc968a14b4a0bd696ab83b449090a2dd27297075094b07d689212cc9dea434a0c1c7c9dc0fe3ca947da09fe2e5f22827f83a84909277c8a1c853317327a0bd57e20f2905d9495a68af60a2acb91730505cd2e0eff172d120e41eaa41d7268ca65ac1)
(k 6 10 0x284f564c94536527c850cd41ea953d8a89ed4329648a113e7a9052fd31465427b5cc1c5c8aaca42fd0794c15427ab04255920ce9fbfc16f2d4a88f1ed42c9928a10a15fbd58321))))
(br 149
(br 132
(br 80
(k 8 12 0x8ecdc49834bfc9b41c142743fad526bf22ea316a4dac626c2f9199fdcc5b9058ba6f63418b70cb2b52e8b96f63498970669368127697172dd4661cbc828ab9087f4157a4bc8f0672fa756a2fc58cff054842dd3a479055cad526157212d5864a482af4b551c44ac8b54188a96a4068b3713b4b9787f0feb507f324b9b293e2d527335f88f3fc7f8d255502b530c2fd4b20eca61ccd9a11a3f98c949fe5854b1875540b344793a7f8cabd12661ad54707)
(k 8 13 0x13951c645bc1431d32cd20ac116e8c9ea1f42658e939790126663bd60ec90a316b07146c1808c910799946c13eafc28e32828a3414274fabf608146a99fe719891e990719888347a456a09b4296b0111ef51334f8bf4153a7d64b2c1ea91828a0afd8218630d22b525e51c6497a223d5114887ace583054786930c8899691061c444e902cb82865a8d7ec1aaab47a92d3d582414b56591711ef519a5fc1c82b2e661925a8bf2d55b2f25e49e0a2d47d2665acc57ecb1564bd6a1f4a52d57e26ca0c9e0b1125e0a53f85f5ad8d3326625aa0d8cfe7d5fc1d2641d11222b552c26e8f5acbc6087988c1586b9))
(br 138
(k 8 12 0xc3242a11374c94b5cad46199a2229533572444cd9b8a31ead112ab930d56294f530ca599ab95a8c12629b142cd093ac6a1318a11323dcb526b95fc1c2b586244a17a8cb5c8cd03fa8582888abac75565926b95f868982f509b182c350860956c3688d1182a17ad4c54cbf60a22b9968cb3342869e4dbd4c32a7278cbe45688526d2713788b0ccd5092913a5589d2ad8626cc394cc428586ad60824479306629b11947a5220ea1558a963b0da20a16088398d9731143ab9263066624d3712707b197c8895a1e5964cd829b23209d3d93e630f64fa4e23271a29895a2ac3f9e43cad622262a11231160b0d7305)
(k 7 11 0x444a1986ad1fe26e02c90f52b48580a220792ea6c9115256b0e0ad123214282b2431c8f8c9923251950c064a1f32d4154b1013e4c6bf60850b049da62c919232430e6ea18ec045cbe60e28411f194899228d4260c04648f56083da0c9330ca4a528ca8c2fa4e7f93761a521ed92c150c1642cd)))
(br 153
(br 132
(br 131
(k 8 12 0x2d4c914b5c8713d50d10647ab4a0a5ea5ae56a1970d3d452e6a7aae5924641febd41d2d42790ff455310ce3f95231b0519508ad186a15aa8c09bb0536f5648c98c86496a773d5722aa9ab244d9fe584206aa1fec2ff8acb445e924f8aaad2b0c54f6455873708ad8499a49615ea6b1950b344dce240a1a7f8409f416662f5668715488146465c344cbd5922645061af513226d023d93ecb282504fa545418694598a4d722e44688b5c9f4164813ecc42949fa0852d554127d970d14aa08854fbd58219a8b0e242a6c3fd9a7b0b9335162e46090b0d3f9274f8c1215366307b1c4991771a275920d27f5aa4c4ea1a408677fa8d42bf)
(br 139
(k 8 13 0x15a4da84325365f8cd1053eaf6325c9190bf388bf1730540d2482af55b3917203713cbb0550a7a868ad1f44c95ab316a5e922b0a3d0d2e42b5365aac25ca1aa18ccbc7a9724bccd136a34dd4243432bd4a164826e62a13d60a06e3fd54419493d4a76b142a315a3d61a28cfa509eca4a1b2f5fb043057e8288f17f5520a5fa4d721c481244cd32482922bd11e2fd26b98cbf47a972244b98c85e97298a6e9b4654212283122509734b14248973270f52b49b9c5325c9554c522735a92112f5c9ea79648f53044da842c9825089b1cd02b9828651c4692844353a50b243e9428690d9793e284f6c113649c9b4989d2948139ae57ecb)
(k 7 12 0x5fa85314348297f471428297f3715a48542b70bf869724155b3915a5cbf43d5921eacd414a3508853d451a857e414275eabf0f55fab48297e56891305eaa39c8b90ad3e8bd47c650d0ad2e63286a865e17b19292bf20a5fab4aaa62b97e8979e4b9284a9a3a9792250849d052f5cad44349aae44fbd4f2c91ea609314654227c59093b5919a9a0573052729783493e9d2044f8f70d2824f8f6b9b5afd9727)))
(br 126
(k 8 12 0xd10958bae41fead7c9315cad40cb8acc58245c54bfda223b514b48ab04aaa5a8e9498ab4465a3b315cafc6089b3fc4dd24619fea968822cfa8bb44a48d165cc5730502cd7eff3360e41d0547482aaaff6885252d13acb5f849d459a3460b175cb2408f27506954889502cd4d2a915a99a11eb554882a6c45b359213b2730c9b91e1465fc9d3a9b6881bcfa47a627717e17e9d4d882c5cde931365fcb44794b59a0a5fb2d7319)
(br 138
(br 96
(k 7 12 0x51972ff252909076689b97294c1c4d9ea8396141d9a3e47caf4a951bfe5aa114a28493b2d7213e15d433105932ca198a9450b341fc98a2c9b50ae60e09998a431714a4f89f86973417a8a0c3452937312632d03ad052e2e4994d9161f4a3264f6f51164d946a17fafc2c81a4659b93b273fd42197555c82f434a864e7fca5a220eff4a442b4468ae66305)
(k 8 14 0x56a1b2f4943c9361e49b2464e274b5618b09464cca48f161a794f469869d66c1c7fa1a2b2a10a183c9e32a92323d4ff509196690d4642455a65bd56af91f216a5f89182a4cf5568793341e549a0a63050cd25b4b98ad419b613d9329ba0a3347126662264a7cd45999b610e24ca6e32a11ea50438cc5261b479124711329326d42bf8390716a48a6241d42950a10f73183afc3c94298c1596b90c38392e474c308ccbd8707051ca60ef53fd4227c94a64a113e9d0cb4f89d49ae40faa183bfd7e079658a32b523271961e55ab90b910b3728a94a848383b0ca48a9292a183bfe0ad1))
(k 6 12 0x68c1464bfc5c9ea8c92513a5bb24b9129908186594e943217a972c1828c116607b265eac150c85fe13ac917a1e49d50c660ecd))))
(k 8 13 0x172b504eb449bb05ea5cafc4c5730510513a45afd72fd0b95a97e2e61a15ac13445697e15a7968ae60a0835fb04d13242b4d18284593ad14c44f8f7115fae5fb2704dc642d632a1838cd908d12e41534aa75a20b346a55731912a121465fef9489270818ca22955cad424ed126cff90b24889015a8b93349512a66d544e9565aa3e322545cad418e47ad4832ad2a66c660ec37e901304b9079489731917a17a91086d8e6f4597a42a109d3c8855165e1948590b24b1886a660e9390729717282a9c9cf21674b1728ea1b63149466a686c9e5e49c7307a95a50cdec6932ce42b514a294c9137434ff4cad506040ab4feb90ca7f9021947922e93a05721bc7f50ad526bf12f5c82f51e795691111933cbd42172b51422b4a15acbc2d542cd83b0e133b)))))
(br 99
(br 97
(br 85
(k 7 10 0x41cfd1f247c84c4522ad1f2484b325552d511f43642405079196352d05262809eb219587908950656436472120295c154e10950e3e86c8440505908a384cac1e5fa2234390c8d5ac111f80860cae0a1eb2b88905111829eb2b8a91f41c4a895276324b456c442b6731f3c8808ea7d54c8dfad1)
(k 8 12 0x4c5fab917283890ab61ac108b83b4441cfd256d52b5524250715afd5c895b54ad0ad91bf5a209153b34d12f41e5f248823c7d7eceda2ad41c642b5522124dab5722b5a2294a92e45c9069b1ea485098f8834dab5823049d0fd689824eab468a8c295a23f5728b1525c83cab456bf5a24e49c952ad405829b91884ab4494cd5392a56aa456847a7445a46220df1184ae4528a35491f568a52e4a92b62ad12027a823cdea52a5a21eb3947d5a08b8891ab98a88f89d2a4deb908f378bd41ab612c195c144452221a849fa83ced5208acae228f11622a82cac82a2a8b52b040b29d458679dbf5720a995c44fd4a843cec0f580c84454ef0947cad5ab5))
(br 89
(br 141
(k 8 12 0x66ae46695b190a9528992a480a95aaab0ad9094a404951ad221ac8e922264933fe02955c909132225524ed2d5c8b9226231d1f284a447f9152a612ad1fe4e484a3a7faa5263fd0b0143841d1933aa483ae4549731d1f2910ff21e3e0969bdfe894285c8d544d04911aaff49c059ab50da4250748884cbc3a96a56c84c2424424ea41d2a9117221e122b5feb59c829c992d5fab9a58256430d0fa4a90f0109b9ea422d50f090ad9085b25a7510eb59e84b67a909a52aff54895474fd09e92f96aae9b8ec0438a6223a6b488abaa72d80848c9496cf42565b312be91c0642ff42884cf45a883a56ab190a92460e2d447aa6032d16a8089b5b88d13b4790ea926dfb1f17212b4126e022a4b57ea4c2732525b318387b1163dbfd2a10f1d58c458f6ff23a9b80a159ac9)
(k 6 9 0x44488ae42ae3a829fe1fead6492f25f1d3560247623210b5668d526c4dc7412ab58ec45321571d08cceccecd54898a76b50cd98a231d0cd45c05721372120a90bfc43a0ab92024293b49b3592fd))
(br 85
(k 8 12 0xff41468a8c255a264856b451a3463a2027d1a260cc46090564c1d362231d182ad1aa1ab11938a38ec054afd13b609fa29622202a56a82b61a2931d80a96862950d1014454ac551c84193314d8fd405099e8c1344c9182569a2910c52b58268854c76224449095a8580a9686405111019691d88cf4428d54762295054c7501528fd40440582549930d4dc864614a7fa3aa94047ea027fb44c908ec45016a909628fd688911523f501428858ea6d933d1aa68823aa94ab5435552c53454a5051d08598a1ac907ecc50d4c90d54b5537214990130424d8b09090a231d153016288ec05a22155aa506b1f31f68a45471b)
(k 7 13 0x254c53f4224c57fb051111298be448b4424489939fe609a2668ff34532224a93463a2444394a7910e3d8eaa92658b011826891d7ea1a43622152c51820a74f62cb462a628ec445493234af602304d146c8c20e195f2914059a24e91688a9264915e95b19))))
(br 102
(br 97
(k 8 13 0x6795a86327cb5448cbf54bf48a92b84b0426c7b355524c4f56087cb54232b57c9052fd1954bf412b94c149589f9bc2542c1129509f21aaa18c860a851984c1d17330b517e4daa5fa405aa608479ab013047e9aab512a629013f57ea92322c64a6aa95c1495c247f9491b4cb016091917e918b58cc05aa06f91d5491cc42fcb5aa8accac5acee6f090d5998d59dc64828949ab4316a6ad26463045fa32d59dc060ea145c9c09b96c9e0212aa98c83697a90a4462aa411f27809eac182901152c55a93111544d0740be452d2b7f9025eaa57e2530725305091cae531511d4adfe4ae0b2104e8cf2b8292b7f847cce0f1920e2ae5fa962af4b60a0f2b33c24356969194b848bf20e609ab2393c0542a3)
(br 89
(br 141
(br 100
(k 8 13 0x8f11949522a720e9508d27c912d855e7a55e32ff0b51a523070d301478a9234892456f2d03ecc4505fb255b93e25292823a52911c6c20df5798c1d2a21c5ac1c9f26e028513116a48c65f221612495197e88927c215fa9b25602bd10145ca7348a12028742893202857e8929728cbf48c973090b6ff085256427e89b2dc056e8b0b745e628c919286122a490aae9513b2d9264257ab51124aadc9e8ab9cd128580848a9c9f2142d6028c919448915ca4c80891928918caf5fa0e2912545a9232d03da452a85043ad52a4f922bd04d6967b48a860e67)
(k 8 13 0x13183ae4839164b4b64990a41d4701116369215493e20f391fa0a332bf4717ca0f55488a5254d51aa8b28c549722a64a6a96c9380c64919fa62883ce6324644ed0e49b161206342a0e9110a28c9120e679ca3a890bd20e6748c644489f40b15f2474911aa9f11e29daa8b2326a9198488ca4dfa0d32d8399d7226e538a719eaea92e454896a3cd55ccf4408f9428f95ec1c24d722f49d99c5e9c523190b606397a3d7a0dea74288f3548524d1621d4610a5e9cc870b649a333b33a2602b52320d51c63b310e23d93f1983842cdc9f8488535428daa9b0b528dab1914b254f642937514b56a82d64687232428f62d5ab3b33850dff2d1532351c1e02a1))
(k 7 11 0x24280b54126a744893548935c82e54e9364bf441cd52a47aa2a2f5faf91314b60f09a58d5484a91fe6a93f2f5fb0191a8c325097e88caa4b916af96a84696a50ae48cbe4c916a4193f09838d50ff969428caa47a96af91064fc254622e7fa8cd5192fd41d1733))
(br 81
(k 8 12 0xbf314a10c55a97efd25a0faff23d7a1ead51aab524a2760e41af543190917a848a0d7a22495a5490b156a2f440bd57ef917a2a56a4c47aca57e2a5296285fc1c107a9a056a5ea0d43090f51eb2d4b889314f5829311f4c513ef55f826cbd1ee52912529086784cad42c11222027d549364052a6090725260c058a0f94065a9510196b044aa321529b80af422495b0424329609530196b152e12d47e428c9317ca2447e322648113f197ca54475fe038d063ea984889112851520ce2dd053944c7df2c509523e49b155216d1948c8511f2d28214f4b36c7d13015a84ad1d62c845ec648cc1c52c53d056a8ec24548da4949292b075e8aad0497c65071092a50f1d3556a20e91ca50910e1ee0ea962c05431b)
(k 7 10 0x608c15cc14839078484fc1cd55c89120c83a7d82a10d58b85ecc4a183afc8290750841a464fa85821bc6084ca7e0e6aa85722e4a15fc9c24cbd12615f98be4fd5eadc42c1d931b15249d92324911722f593335b9093e493a672b1727a9f2910a1849eac9609091225eb048c9198eae44797a47cbd5cb25fa17a2f5231914290890c7c98af5f247cbd7eb263697))))
(br 96
(br 141
(br 81
(k 8 13 0x28450adc424ff3e94a889965b8ff1430993b1456868c9d154887d2941f66227e4e9165c1c9884bc25423fc9392f096293e196508d2ff0694b8cb564e709568cb2847fa124fb142f4e610ecb2f4a17f94b012227c87ca85fe222c547c43a8612ada5ad441d9641c264d55097b014d894b2c6295b111296594307434569a2508b52857a31443a9596284de2f4a535537019383152256836a428d80b2c94a0290a85ff231312242964bd55f2a1242c57f8c54f8c511241da2ab262449a23fd8a97115a0913948a5ca46292f217f809f07a5d541b64b277ca852220f230ca62936297290d32314262cbd0f270a1438652d54e838a96286d0f6c590bfe032d)
(br 101
(k 8 13 0x20245416c6b14d0e8b4fae4ad1071f3373190720e872032f1ff2191a843187ca449394b0139ad4509094f89195525e90c34e6ad4db24838ff318fd3e50115ce618ca08fd43501469ce7a1099ba2e7390aac3261a12256ad456b261214a6486b21d6b3b0bd0ba595acbe02202b532480a133d25a6497414b019699279a9890992fd43443c26664c46498b3d4845c95a64c345ea4e4f49dc854a25eb55cc064697)
(br 85
(k 8 12 0x1acaaa629b0d12e47fb165a4c6223e494a62968f9a2c04ff5098c5c8fd445a23fcfd6286893efd9886b47c6ac443e553a294a5a98b2d809cc32676969393261a1932d0e71f7e8d5214324e694a472d808b98894320e325019d85ccde232327264a1a344629115ca7cc97e9274a44d94a5ccec9bc460210b63849ccd73d08580a1a4953123f011930d4d8809ff1f6891f568ff283096283567701a18d50994ee02a5262ff91c847c8ad9d85cbe62209e83ab4539724f8a756c7c5ba4f1105358b63556222860e7f11147d5a1a29123ead2b89093e56c458a97a089741c5b92e264891aad12e5fa1ce0e910d1489275c8a0a527f83a7e5a14e4c5132d0911f63e494ad42a5d9313)
(k 6 11 0x41c999fa1a2b717aa12e4fd48a5c13183a14929f65a29cb75e8bd1420fb0d5ecd41f65a282a2a430d8f8ad1f5421123ed14fd5ec9456a152ec9))))
(br 101
(br 132
(br 153
(k 8 12 0xa112f4bad4c914a5c94227649e8247df297a5c4497256942c35a886ad4a10348e29f1652e39ab592870a54793615a9b05693b2741a7c43a84fe13ab929426eaa95a85160bd50a6c569cc14d3eb905ea0ed68718a26d420b273568ad0e29f256595c8cd2f0522a54d2e49d17127a9cac8bce48bab56a12f570ad11267102972627aa0ea727089206a71782a8c958aaa1a833252b15a64cbc93d06d6324569932f506762842e50d2c942ad3d8569735508352cc4294923dc34a11728b28d3ebf)
(k 8 13 0x25650b0c8b84056a174bf8bd2d061599ba1cbf4843daa74b95a5c45839a1c4356abf9d96b2ac25e5d17256a1d2e5055615a529a57e142558bd5056a5721a6941ceec620d05a9848656a115a4acad3f92b0894e9434b45ad41d60a9d8e6ab61c9c4556a4b84d9ff1713a7f95707a58a12d4bf4144d8a18ac1c54d8652d6a30e0a5f99c479563d50297ab9411415597eff04bce65a1061129d204cf4b5056a3149898b3982d4e4ea3))
(br 126
(k 8 13 0x246a50838b880ae426e6244531277015cd2e46971fe8b8c33fc7fa2426cc33fe972991a8c92a2a82883a933118a56ca54a2d456a530561897262b522e4c62abf11f45663055cccc528895589b18aa50694dd55062ac34557594a44b93d55ae5222c6890ab61922d109752b14989564b88d08acc51a8b15591a5e0a2864453191a2d7eb94f8b5111484f2ab2aa628b9a1c14bf20a414795597e7305cc166691891c46aa971a2445213c9122fe922fcab94a8d5a2772d2fc5588d314a59484d52e9e9e45a92e870fe45afd7323808b549441536ad15691c059327)
(k 8 12 0xa11fe2e50d3d586b51235cafc7a9052929c9722ac3c922b9a5bd6469726e3d4ad5a921558b9172d113e1cd5641ab60a2b4831728b0b94e8835288d1655a735f8a597f072624c5730595848932d122268ae41163fae62290bd427cad90c34b897e5aa434991c9c4144e5ff4b8b856ad468aac7fa524cafc68c164e0f54e9574b0c3559ea3d5f32d15a989a3059581a48d568a4ab62eff1329ca2ef51ea869431370d3d6932791a8c116875c94628d6a4a452cc427ea6f52e57e14661ad490c8c528ad27c4fa65397a89f5cafe1a095a2d4256ad45aae425ca35abd5f20c394ab461861af6533115a1a434db53152b4417f554f95a9ca6212ead68ae60b33)))
(br 97
(br 81
(k 7 11 0x911234b0ac9ea9d355f32b22626a83a229d3fe5709222568446570950850c542826f50c9e0eab2128094910ef924ea5c26564ac23d2d5ab512915aa7a58ab9389095294a8428652d108f47d5a29d27091538cf5750c2656094cad4268c545697a4c4a94a50950c9c4dc1e67050a15390d5264e404ad2022f55b291a256aa5fb23)
(k 8 12 0xa922aab082cae1212f5a87782cae2ab91fe7a85abe40cf5798c1656244829573390f2b84a842571512b8aa12ad5a87b4ac4566e9b8288aae4438839e491a6e83a1e2aa111f848878a94b067438959eaf941cf31550ad42a5a247c54c248fc55722ab292ae83cc4aa8a599e570950c1517330a52a429622b90bd23cf6ad083888835ea6e0a2b56a435012262960ab934450e428990d1660aad21a8294344ca1c155a85558568d7050d74b16b3b1054862242aace64142a60a20b1155b44558fd21c6b5a899c7c5296b1182ae43e6965560a2929b34646296f915654973059595514a5ac04a3aab3320e9095555e0b2b84a851727))
(br 137
(br 81
(k 8 15 0xfad10914d95a68c7c569a208141b460a5aaf45e932157073fe921ec31a6c558ad4dc9c7fd2e52354751363dab5521574117e25656a1d6b4b7ca8452682296b524ebf7cbd44c51212234d2d8a1a4d52ac489569f6892d0974d93f312468285ba4556d13e63e3e4344ad1126895a972fcf9a583ea0cad4dd141f4895fb54688f956a3eab888d12b57afd14da992b449ea4a42dd4d8a23d530f6a9d5457cc64eaa72b5092b083509116289d2055b4b5a91f13647bd426c2f9ee3ead0a5c4652c510e10f2b26d1e4d46d2f53aa182856a049f21a9b18a88831a75432b07a9f50218b11286523d61a7b5f8974b427d8a3e55b1115a53541282a6d4e4ef524e2a4fa20f2748a855709)
(k 8 11 0x45c84c1c435064c50950c142cafc15a8d20e0a27d7e3d45ebf5923d45297a86a0c54e0e4349d418d54be46a1106bf3fc9c949f2246f53e6564a4b93e522569214cc50aaa8323e17542ad16e2f4b782a442b44ea84f52764d57a282ad7ac3666c98485ca448fa46ad0998b7a59f4bd9294947cbd56b25fa971225255a23ead15b1184888a3ead325fa15a88c2456992fd1228aa427eade9641d094b4869f252e0e84a845f9a25693613f2941ca091f6384c44505f2534a9c1e12f51fa4950a23c569ee222c68f091a59edea971053e5fa3252515b4341d0a1ec314ad3dbf622504f90a0d4e0f097a9ce4eab))
(k 6 10 0x12e51c14146ad46bfcf513b3fe7e3fd46fd0bf4145254a48c84a3508d113eb9888a1c85ea2e49b5044da7c80b55fb27)))))
(br 126
(br 81
(br 141
(k 7 10 0x5bb4444a328083e9371d6891d568ad34468a124cc057a3448ec0423a91688992a6032d62a5c48889a3e65a45a24242b5f244501549a27d088aa63a20ea980a958aab12a4258a3e444552c58e9111fe84d041a5fe84a0490a328f90947622a95688925aa928252c2f5534139c2465a9602b5)
(k 8 15 0x3e4569072d58a5faa441e0a5fb44354bd47448c9cc380896bfc29e96409fe6ab0c5f90123b1162aad52055ab43557e55ce4f22f4ab3563235422e4eab54b0da3231562f48cab447956c58492d2f411f4b696c57f896b1556464c56ac846285aab502478504eac555c246291e23a4fb1556254c56ac455224ec5093aacd58897abf0792744d95a4aa457b190c52b696262c52b556b57c8bd136bf1494657a8117e9d07b26d7ed513e27f1147d2d62854c756e12d2764e9f2b58616f1f48aada3132322d4242a55a897314d548c8e022320ad40c24c35accdf217a56919232bd2ad23271565fc7421e46464799382757f3383b0da2cb))
(br 90
(br 101
(k 8 11 0x971218ca7b27186474c31868e9cd0e15ac3476433309743a421ccb3a5890a4c97348c58ec6c4b9218d90e2ac49daa8b2961ce7a476431b528971211e556565ab270b3a5859c65099e891c76431b48c048d856c6c43a5e1212156c6dfe2b48dbfcc34089723683a5499a36ad2371948be4628242ad40636878e852e3e970c539c9c4e98a2048756ccc3164248840ab4b343c6e1213b19314ad7fb2459a2a16719123319186330c9189d5fa7693102ab11e4dc80afd26558499568125676739388d093939012b49139cf45652659a1c10e55d2df24455a8ea56360cf1d24446888a549193199afe3a489929d061d2e02a54589524c2451d4a862cf5271b23a254c224ebf21ce2414c94088748ccc2563a3144c63a9520459a791b21c959d9352025993c8d2eb9)
(br 97
(k 7 8 0xc52b4b94ec52d5a2acc527623d56ad488c53fcd512aab5489f10f3b2969d9ac5691e2549139aad73271012029531522404bf1197fa54c554888c8c4045fc46472711e41c77389071671909198c14bf33ccd728b)
(br 89
(k 8 12 0x202b90bf80a331d232ff13b4897232498ae51733044a9d216482649fa589f26485559ae121125053d54c054a1f27f1267c99c5589333a9c5ea222231332a025d11132454a97096293d8085e9530912d4ee0f138c9ac27cab20e852f5f2954884894f4b05d80aa4398a733c7c44c953f89512d83c4cce9309ec5ca74884a9cd3e1228eaa5150f9488912053f4b33c45724ec850913263280af42b5265e8a93250a7f123499095e99c80837aa526404c942a2d0f1b)
(k 7 11 0x9529447592ff08cbfd3b9fae46494a0854a9ac256228f4893140498a0293297115cc9c13f3115a4fc4572314b932484a22ad21264c1ce61228f192b71932752d2f130c547d5a6488923ead03ba64899093d50552c58494a4f449c6490c043cab48091d8887310739a15f29548919405314442a51e629013249f35cf44893e1f31f4455a475162b52e952767c92da889f4766225d2788c4d731b))))
(br 97
(k 7 11 0x4647b2962e53705136bf06ad2cd6354b61a26b9185c95a7b18a5c89f6885b56d2c9b8284da74a59cd7e122b931442a54bf1a25f9367f55c9c2e4c5939561a2871dc235a22e57e671074648cc45015c86ac75076886ab4468a03072fd8b279188cb4468c149097210a9d2e447686ff68afe668b)
(k 8 12 0x13a3cc9d1b2e4aaafc689095688fab636c917a2e63a48cbd5688493a8dab5929711d3fc88a0248ae67e13624da2c909348a024749f35622b91a290a023551d4990a2fe22c5938c50d14258a5ca7c3565a910fa6898ac911d5c98a0fad1315929789824626d12262229548888b553e2768ea5602b9226345110e6a1c8483c4e3a2127311d52c8602c508580842cf5133e9a227a68a267d62b2636ab0bf4663a325197f8ad234bf116c999856a0319121628954884aae602ab0fa56887808ad10e16e267d9287d1094750ead10e4863b01428852027d0932091383a441ec8b429268762b2636b3))))
(br 141
(br 81
(k 8 11 0x49d0e4355539a96ad2024544fa034b59888a7cb362a6462a1a3164e4e51d2b52e435270da97809018c843b14628cf3923ead09729c878f96701a5a248090159859c754b23b0d2731929624c2f90f1fa0c05121d49f0e26905b25e3e22622870738fa234b6294b28293296499a47c89721e831f0c59eaab1156aa4a58ea8e92725d5a19c3a95a3396c56c5498a02a7aaa55501b9c9c3291dbba5c56a03193063a9414bcaabe416e8297aa55a80d2d0ea1)
(br 89
(k 7 10 0x29667192569cc338e65e87319e770712289942284a529691658372966711132d56734c8326270727a6290780d2c27a91404ff37429ac9ea5e4ece62722b4a0cfd537708b15a7f19d533b3783990142996444cb122329cd5b7726a1014295a7f29e679dc1e960ad2459634cec8092264a2c509962846542848942cb12654c453b569fe6e87)
(k 8 12 0x56c7c5c95b1114e504c952d8a853c85cc7c44c444058a85359cc538a7648c518a973584ca0264b14ad90a4c628995c95a0854bb26762dd27122978f85c95af927e2313093aacfe10e979989898aaaa5c3265e8f099244894b8a55588f122ab0e2226024f52297a99ac1932f2651e244f915a64a0248d4d567908111e224912943295b554bcec63b1a1ce61427f1428b0c54891d809cc4488b50a5c4dd163382463b370d63cd043c8ab35b24e60815c994891726b4bcf449c4e4f243cdcfe21c648b749e32472733739832942358bb3f142a54bcbc569925044495b37428ad202891644d142a54bc8526cb)))
(br 101
(br 153
(k 8 14 0x22a9ca4c6293ac31875710e264a15fc1c4c97e0d2c9244a117eb949849ae455502ad61c9c20cbfb58bf4994b2fe761930d21ac512264bd47112f8391d9bae448a850e13250afc9393843c650d3d443ae448a94aba6e19e4e83a85868b1222854a294b9828aaa044788f97a44b92e84c50d41942a5256568a58eae57e55493a827ca5ef543a5c438f523b0d4c90d1c489106f52b50241c586827cd5486ab51d11583a4ec350a8c90a6228cad4085191e3cce490ab490c75322043aa749917f1d09340ab57224c1752f1712654c8ccbd1f27648c31874b0c34eec24ee0e872c3211538c9668f92162cbd2273)
(k 8 15 0x3fd0e9797f390c54988759986852422dd378fa2e839cc21d2639a2e47c52922244871ce3e83a5a5c505372acbfb1a960bfbb8bf2c8338d69121a697ad8d2e25cbf28248dcd1617a99324a11569126e8694a205ea1ea8148a5c3494a48a2d0627a9ba3c5ca1a434892e491358ba9714190aac50572bf111439494365e5fdcc12f0197d4ce62fcab17e2b682508ad4891c55d2c4f4bf52d72464c54f555489cc5c93a2e537435428b61c9c18a50a1d26285862ac284509731d18a2fd4269b1a4c2860b5315652ca5ae53ac31262e42fd729d26e19d7ea5a85868b93848974bf52c2fe6ea9c9c4e8a13d502870f5b18912e4ba0b2b95f84e9025cd8d0e2ac62943372e55393a4d2e2aaad1f221c978f92725d1e62a241ff194063e3fd539898a9924e2ef4524eff4391552d2761a85472b))
(k 7 12 0x399725b2fc2b53a5cd2e0e1f24f88f93c4416d725695539c1d5627c1ea50d4e0e3147cd549f8891156d2c478f54082a51e87508932975383854a3e232b13e27e2256aad47130829159ba3e568982a556c5256b9938abcac958732ac8f4be764be97275692f0e2bf0569573d21abf9d92f07fa853138afd172783883a2c508c54f95b1314b5689ca232721512156c55494b444aba4f0750cad46c3))))))))
(br 127
(br 101
(br 120
(br 141
(br 104
(k 8 15 0x1014648acc54305d9f60e9330c3e4538ca38b0e326a86188a32c666a0c3aac65318aa448ca62244bb41e6b570ab2e4c94ebf42a68ea64a115331986913a83f8f299245aa284913250a2dd773d192558935c8319d47f23afd08fde43ca748fa0f6331a455e55c92a6249adc91c1d76951561427f95a0254d013255e4942ce6b074ad770523a648775789d285762ecab186af2ce8e2328fabd4e2a71f12a50aed6f21)
(br 124
(k 8 11 0x24cb318a5c943070a15a84986559ad523190b35c98a2cc3f47f59c1d764ad195aa542456e073126875aa44398b749aee3218a5092aaf16a629cc5a8a15da4e0f4b18a284c93164a0b34ad6a911aa2cd6abb8cc844d895ad44ab26624ac21e62c9628c109b4ab2464b164a1a42f4b53154e3145e98a5a9a68f2b0875e96abb10e2aa753892a918c8a1262254918caf42266250ad426d2a92b24928871fc55a96679584284298e973164b160ea3)
(br 94
(k 8 13 0x232bb1768093164c842ee32266021472b09951c044053110ac551b24bb4d8fa27464a544e5467d2e422c93509660fa388c94658a6751a448b530b34897621e020a137847c9c6299c66a3958488b35dc65019089d13a730953990146516a727298aaa609229b13a48acc4c56ebb0ae1193152a3e8c9464e31f338628eb190ea6290b0153895a0231593312028cce410a48c258a246333d83a8ea6691352560713cd566aa1122c55188f16b211022972b5083a8e2a131522a38c845ad45a8949c49b16b195089162a8e02c3)
(k 8 13 0xb92ec648ab62a8c06933a9cc6119339766920eb94986711a6f51ad4339222dc61d1c2ee4616e69246a64ac34aed26958c853c64b780853cc453a848fa325d91947d6e956a8b70b55396f012559216e9112551b258b211224153d83843a44132712550ebb8c93d28d051324493f4ed3d8cc86020a1518a3233215ac040b991e32874caedaa15f0110e4aa4229c9aa428751a458a41c26a8d489355da1c5a89510e57cd52208d9aa1d773d2025dc15722033d1055a86320292a34c551cac92a027e96e28caf11a9162c8592b3))))
(br 93
(k 8 14 0xbd2cc24e965fb45210d17e88b17ed10b97ea6ab383c944fc9ba2d2641d460bf98a54a104e932585574a942575e9a33716a4c46b5e86b136349229568adea64dd07135469a2254f95e9214fcf95a823a65aa8759c646893684859b45258e8a2a84a2acca358e0e20c5e9aaa327eb316a5086a92a8759cde332b1722d4bd8091d26c82a3433bf5a2324d508d43a0ad110568c045e898c85a24856719ab8b94147e9926aa549ea4282b442d4d590c666e324b5354bd0b92d4d5a886ad5e92084aae7143ad44a90eabae4d59aacc7e821d1b353548cabca1a588d82b460f23)
(br 87
(k 8 13 0x101232a12322cf2380ad424a8d48e02c9091c65aa9520a256322253509286350cd50f578f883c548a9fa62c7c4692a5a98a6ac64808c535633219d86288d31592a311d8c8d52d52180cfca4a7a62843bf4d5324c592882a34c5808c983d8e46b30518b9316c7258395727e51967478cbe454cd54c93a4a86ac84a583f52b5393c1c7c895a989507fa5a75ab19418fd4644ec85662c69132429727439573f52b1d035a44a19e90e52c996a86320c9ca3a48d2d3a1aa754749120c8ed2d2b1906355d274888ea55fa9e8fd404c982863a5c7e864f44dc1418e9682d5c9ea0b451369390141c454ea4ac669649d199ea448cc841aa959c833ae5218e90564bf646d1)
(br 81
(k 8 12 0xd3478cad41195a98b2b538c9192c583a54284875a98a3144494262982878f8c12d4c518b1983be44d9fa51d8a0c353c8d1f8087c92b33d1c186a131656a78c88c86762a448c901a9a56571fa8aa324647e98b5391884b1656691fa1933162a32f983af45a98a648c12333b7c8123538ccec17e67a9c7c1933123267a98c5464628cf0161c8d7a3245727431483b24df3b0c5809223150964c8d67571920698fc65015a8318ab6498a272675acad2a1392460e246321094190926602404c564a6caf53119406763250191a420c998c1c4250a9ca43012aa80a7319a989cc150946656690ce8c93950e0215c6707d1c4cebf95b0d7b27)
(k 8 13 0x1fa9ea432523a90c041fab94a85bb5642123372dca728650d420ca9159a1c24e564de86955ac6464850a3e30cb319273015a890afc90b2449522474feb909320e554938ca2e56b54a88cd0c12b5ac668640646690a1499361069b0d25cafc509724ac9198c1d0117e4a8bf2556b19459010955ac64e7531425a890c653ac35e8ab2a661af4438fd0938e9fd2ab91436aa3a0dc676195339afc4ad01476961a47ec74559cd7e4052b82b05a327)))))
(br 126
(br 104
(k 8 11 0x3fc6d5b0508e9cc9d53afc50ce61478983b9e60f4147483be636ab1224e8a19cd2a1133ea4489a74899f24e4c3919133e493b0e3246cb3c8c8cd0c8dac713a0a55560d22491549cf241a54187270e7572b3633c8aba4e794dab60a079568a1c151342a6c23e752167a9088589a449092510f1507da0a16269d64abc44c954e57212354d2b271314ed2c46d5a296552629b4a93a8d8c8263135255a69046a6d2b1912a46ae60a1168d1315c8554c63289a757e1f42348dc96a691a269b08dc9642465255f87d89a7592bb)
(br 96
(k 6 9 0x15d4683a26324a39292545c5c6487f28cbb1e41fd3621d46c956af48d813d5aa3a588fa5262a8c5c98b1b8392126f152aa28d565fcd45aae45696ac589848c4ca307328d5ac92fe4af9)
(br 100
(k 8 15 0x1251464e848a3d6b191219289d1468d2421c546b58c87322c4689b20c7310a4ec148f98b21a9a26af119a9a26bb03891eb52363227ab5449454246956a8d0317087233218d88127a8991931642915797644c409122333f48a9c56912409222b42467f1946c5c4ee930751acc4e84ec65760329a50254d231911f9c892d4c6940842c7d2590ab425b531a50a4646948b1546bd043c64568cf138d93d15a62c84496431b11a4d8891f523135782e6269b5d881166911c41d49f91fa5ad632184912164a892822cca5c7e4223e6942502ad24a11fb0a148990b1546f9)
(k 8 13 0x2b64283ad445c2cd77215a8c52d57b190952ed7a112ab156a36291944c52d5a23ac589a332108390f4b5192144d5e476373118a0874c5474b568a346c4a9261133151d2e0e16d56c844fd4b56977318994b0831074b51d1c89a364fd4624c8728e96ad15a4aaee328123e8991b41c8da965d8af448bb56c4e6250c2acb3328734552a21cb356c6c8d91589abc4aaee32915abe4458455231b598898614ac6df224e5694312b232ce728126e9193d8ca261133dad48d5984ee331516a8a9158cc4df2915783ec8d2509547c651327a9889544d6a4c60a105418deabc5e32b31132cd1a25498c4d6a5fbe576b9))))
(br 132
(br 93
(k 8 12 0xf9166b90b35cb24409f2bf1025994b24e695e92b1471b7ca8452d6a648b53564645d072fc1432142b245f85ba64a190ad5164d5664b44d946c92a6b55ec0424293cdd6a49d9249d7e20e5b8b921e6eb50b7a2a425a92751b24519424d95593afe5616a5fd448396f5fcd415a5741cd540a425fc9e470d09d649411469bd4d6a484bf6a80e2a15ad942759220a8328c8f5ad4c5fa4251b562e324d517e9891e2a69923e422047129491a661a1372fcc71750ad5162422d50f3741d662749114ba6a844e92128c791a5324894d16b6150d4d7b19)
(br 87
(k 7 13 0x2b48690d31642c90c9464c5a99aa8684dd2cc57c84fec2c990a0c64824f0d64a6d194089b315f2a316a64a3210a48b258ab32021870146642192c5193077c862b2505135b9c65671b0c5838d5808d58c90746501324569368ca05461923250319828c90c92d4d545c064241c80cd490a0b1914628d22c5598c509b8095a315935720e1015a95a62a84c9b3c9c404ad18ac9ab8ad93c861b23)
(br 96
(k 7 11 0x7c86498b0190a0b1b0b5324bf868b50e6c94157a24cc320f23142c924282ad443646bf45c9c2f5155097e434ad1152b66280a1abd648b517aad2aa8aa8430d6a5ec050d9a898891ad4bf80a2c64891c052b50af45096a5f95327e98c8d930d9398aa3)
(k 8 12 0x874844e66a5bc04a59232cd0e3252b90c649090e434e62847330d7a4ad0117f0d256435014ae4282d4c5c93a50b0c45d218c898c860286c8d172726a2cd8a166409ce323148cc55399190106a9ce2e53c64216028cc8c3e58a53a732b9f90106ac5d025ec641f3073f9172f632a131696465312430110190a844c4c3509930d2021ab010d32b8b8a13261a8120250af64ea31024641874b95a857a0a149cc5f22569aacc14262a4e96f9438931fc8ca2c47d268708b5b92380a142cd5a52e023263273909211931915a6297250cae0a4647c97a62d2c41cfe62a148cc5411f01202a15ec9d471b))))
(br 96
(br 141
(k 8 12 0x2857a11b257ccb40ad92a02a35e880a4aa37cb2428c5ad0e0215364cc4969925ac057a17256a1cc51725093562c1c5592d648772867f07794b156b017c88aaada34b1015a8a9a6d924d525455a2257071725698a21c77a5ad41474392b25f31323e29d17989236889b2345094b2311626d0ac907746ad6022ac14689a6c285168dafb264a0a324e9655be58b21030d4a9b2360214690c9423687018b890a7250ab49cc941a68e5a52d4a6862b4a514ab59cc057a29cab2bc3fcac24a529095e4952b41cfead15a4d9131a434ca542bb049ab4a5a9894a4f45618a528a3fab4ab46c05a305)
(k 7 11 0x2b4c914b1eb23518c92ed275f9318292517ef590891aec91828d1abfa1b261a8b0bb499462961f57e3d52552cc6a3a194b4dc9a87d9babc9aa967789be449c829072b6962b646a32267caed42434a1a4ef55a8a13d407f50a6c43ab491bd5474328651a472764af49089b0ea569fc498d24daee262bcbb1769b9184c9211371348abd561171d123939424daed7e09b57ab489aee0ad1))
(k 8 13 0x13f123532468b43483acc8993f34820c933ca949396e91059939135b8ce69a9af44897e46444d1b8ca456a0793496a48c6542f911b54e624644aad4bf17f2344e1a44c83cd48da0a10f3f89c65662d443a37192fc245425f8875ac4df2b91f22564217a9b12a484ca5f93725167071662ce26f5a88f521a7ad4c5e83d9374b4ac4d6e3d495242839eabd2470d938a124689a54a991655e470d13a50922254a108e5ba46a6bd2ae8d93f89be4484714a8714853250922b38cb24123551ab31a592303c9a4918cd2c24e3291c844983ccdcfe15d360ff375bc4d421372326e1231991c844d93a50d2c488a15b91b4dc4d9209b3ca540d29b3cab41a46d8c89ba527f89a860a284a99aa21ce6499271192ad5e4689a757ed1)))))
(br 137
(br 126
(br 104
(k 8 13 0x2ac4996e47cce47d3a1867726e669fa5c2744ea6cc310a4eace930f21e16eb364a3f1b0a74b847d2356a5c8aa4a9d97b0f4d839ab50f08a9f61f4923a9310546c56a2f4b4bc7d56c113b21e7b4188f87c9ac9b9ed0a9123a43d373da65924150f25d86464a3a37052828db24428c92b8a95383dcdd470f69a94392a47673b83b9e4c95b937137a9b152f0f4d8608cf41186a0941b1a4490a921d4a691a321e460899a7e755ba244fcd662aa6831d26e9face1ac2e4998a941549f4ef0f1363e4d625ca93e88abe63e62b2556af082cd5234a97a23632457c656f5319219cb7829518cc5cfa21e2a60a6493a850b727506bd095359364d491d8d0f41abece2dcaf16e3b0ce23457c14bfbd93e6221e9d26eaf46c3f8bf4997a132c957c1d66bb)
(br 124
(k 8 13 0x1192365da32b5266277258d92557b2455842a8caf6491917657cc56aad16a0ceb5326363048dc648fad42d556c94b898922ab0914c637191361371548b255e58460d2457aa319474a48a9304b54984ba34ab2cd5f3587864c945acc4839668ba4c599924c632af5dae44b89b20d5e182ad23f1d1028eabd5618614b4995f6d56c849fa9628e8e2cc57a055b3123e57c756a2a44da5c48536af054c96822a48515e8990a8d9209b60c761ec51362b456992276631f2f5465055130535878b930576bf)
(k 8 13 0x296bd2ccbf27e19e1e12657cfe8243d1b047a5ee33f48b148e95a5d88cc6c4dabc2be324d96a91136214935a97ead12646e5a57c758b2104b49b5f91d55aa58ac10bd5f854d3f27e571224fcaf2151af44668223c6b17c919094115f215589743d1b2bd41097968a725e3646d5f214daa58a484bd12d336930f04294943d8b2d4d90f10b3f9d93f48636a3232bb13f48949a08a326e7b90abd66c92e2474915594b2bca888196aee2e0ee2dc3c49aec8787b5d82d67e7b48abd6621e2769ba455e9b30d7a4741ed220f6918eabc9ba0ebb2f662b9)))
(br 102
(br 141
(k 8 11 0xc92842863264c848c9921431961af45aa1e6493b8cbe43a92a17a50cae0a1265ea3d1f2856a143211432b61aa421e774fc50cad5224d1f2bdf223c47be576b9051a8632142a380825d431990849a9c41ca73da844489328632971262848ca5d4ec312b4b92b83aad522d49721e4b824d524cc841d527015aa8c243014667e21656ab7cb1423cb75c8479465ba245bae496a0a11ab787aa602202a72ac404c55396f0f7c8b543c3796b012024065a57aa43555e5dae4498ee5a9562ae5a1dd7a9115e5185dcd60ea18c80b68d22546a72567cc1c489124297a51add92b3)
(k 8 13 0xa18c9865daf45da3228cb7046abe930764acc5197615eab304d51aabb5c8912ec99b05eaf917e4b4a11f2bf1527caad8a1f2c55b82bd42f503dabca350acc465425dafdaa054cad8b2d2fc5594628e5619c974fd77190a12cd76c992c845d84b57ea917a50d7e59b25463e450d47010f93e8f955afcb9044cacab7cb144b6327c855cb602156912a4b91524ebe451b269a0e6c992acd6e30d0514211a4ba8546bf2e42fc8951b1430d4ebd17e5c8a362be5821521ea9695eb915e2bcf651a85671924214257c656701256598b324d7e5c861a9c5396eb37abe5ab0f))
(br 96
(br 135
(br 104
(k 7 10 0x42aa542a725ca1848e9743a487f24b495089712e415250eb35449dd5e2865bc54977aaac868af6285b0c63b877a4ccd423d5491e4a10631dd424547ac74f2afa18484f2af15e62a5c5b9355e49d4852ea18da6c21b253d8978d8a121a50a6d6ebb)
(k 8 12 0x46afcc509b5fa14629373b2bc4da42f50b926a7b2362a2fcf54283c9328512e8aae43ea42f54d9dc22b49509431764da864a292772ec3da6c50a8e1a2848d30c9aa4b2b2a2a6c35722fc25d7e2b52b53a8c8d896c6e429b628948c590d3490a5630e534503ea84f613656a8586a1cd4618fa414a55c97e2a69b62cb602a913629cbb050c852da9a6c538974db0e02bd04ae1a9b42850cd5522d448542a1cd55a4043b94349c349da56559761525d92f350fb154da857e2d50d16b1d1764d836a6d5e234b5142a9498ab3bcd42053626cef155c82fe9663142a92ac2dd42868972a42796e8594a42a189711c21d425d8da6d8a143350a11365452e5dc36574d13628cab137278ee9b8ed0deaf9))
(k 8 14 0x11d2b5429b10d3e57256856a3a7768aac346962e49fb45563e4d111d509f20f6a0a4a7cab4c93bccd3697050b46963e41ddf2b903fa863a48b45563d42ad05285222855ad10a156993334dabc099a6d92f97a850aa57ea30f95f97220eb92fd523d57a16eab41454936415255b8a59fe0ea1152bf68aec4ad724ac95a5d05256ab628ad414628c595cb6023244b60a4852da992d61c057a29eb9314569720a131a8d8ab5202c97c85b94f3f4ac25e3e2863a2868f9cd5a7728626d8a5e82dd64a92ec48977295084bab448ca5018fc15a31b))
(br 93
(k 8 12 0x5f966c92e4274bf15ea93db444a8875997216651a1df22e55215e4e9527b68b5425da31b1522f45ea84c91aaf97a81e52a869432115e50aa5a2b71422857a13f92af42869692be45e8f92f52541d42c97a886b24f920ea95f8d508f047a5e32a18d8b5245aaf913f4787ca328f8d8b511f196a9672860ea95c823d72214a964a1c11f195cb551b0a9508b59aa3215e8514257aa59307598549ec54a3267087a74798c97ed5050d3d2f1b0414a19aa634bb393507b50aa51959c1c5e926878951193ea4487a650653499237311f50d4b83e8f2951f2992a43ea455626442a629526d922f43b2422446941cfca5c1c9fc951b50adda315)
(k 7 9 0x1011531923210e33a8448aae2af912b53850aa4f91427ccad7e1930d3e47ca9cc555adc8084ed7e50a8df24ac9092d8c8af809ed66d50a12ad4e5c821556a762828d524297c51e02770629530142a9d671b)))))
(br 97
(br 141
(br 131
(k 8 11 0x119176f14acbd101569234b4b55cb1c3e4d17e9012e455b458e9517a2ad1948d5a3e47c92b4057af162a8c5e9f2638285231909ac9522f111a548f911248b1e33015992b3e58acd1e280856b04f19c8598b354c04c12722cebab96385da44a118e5dae431d5ac1166f19a81bcab5488f2ad9b0109caf4a956972c10c5549354e46f5ebc65615afd08ca45faaf15a5591e2ae3e2a4a14590157b042cd5e16c4a92254aae3ec70fa4792b50aeda305)
(br 104
(k 7 10 0x50c643cd0c78a0ab314e26d762570560847c0449c9747cac0cf2b3ca9de2bd1821dc8c956c70c13b98f4f4d848a02a7bc440632c759d5c608af244ad03baad5ac78c857ab44d8713b94e56899a42979594580b0460897136c148a021ec9b122ab56b1e0b1f)
(k 8 12 0x12e90d1d0f5490f78a6c578fd28de2668912b50f54a9c5a95266acc28de22a59b2b16615af95a89716a12f4754c845abe5fa2a428e32f966c7c7c87890560af456b1d363042a65acd3e451905608a966af45499a0fb055e882952c196b1c6090f28d9a335f24b4ab63d0d4e2d4cd0af3b98a3354f210ab464c566be430454c15194b9565c8ab56b1e3e17b2716a2f58a970c1938f120ac14ba6c609e2669053c4b50b566b152e7720a0eeab2f55ac7062a8d7a48505082a85523c4975ea8d8221ea31226291f232a14a862cb51f548a95ea5d9a182791832d2be3352e55c7cbd63a9e562d44e4a95ab1cab8b523422e32a16ab356701)))
(br 149
(br 120
(k 7 12 0x5096a5e98aa3050a8cb593a1e21e9728d8ad50a1314bd5181f546a7044cb43e94a9353b1c87af582525ab0114217b056084e98f496ab442a57e4d59a1421a25c9b53a5496abf9385eafc4252d5497ac551850952d15d8bd19ab30bd4b60ab93458f07)
(k 8 14 0x6ac04828b55683ca6deac1123415826ab440a151afe3223ebf1472530447d7e50b545e98a28d7e117374b54307808f524e8cafc284a38cc9428602232a17ab54142a94b9eac190b3466853be4a17a82a4a18cb357e2a58a2e4a9272d113b271427aad45997a405eac7568f9176668b35a8f30120266a846698b2d1a213ad1638a72859af56a937344f51a257c82cddea971a2272797ab1c31ca90a1b1ca93ca4c4b86699ca354a8419d124baf6023e44b8bd3cce44b89751a6dea0f250c850568a9d830f1015f8b96091f17ebd568334a3498c78fc04c52025c99abf6a82864ebf17e4cd42cd17e2acb52025aafe4ea31425e972bb0ad5a94666b1e0f09))
(br 145
(k 8 13 0x1770568bc47899a7a98a047e731940552cd5fa8c12168cdd76848b9213011058aa42d163ab45d890c059a4045fc361216701788598f14dc058e26c2ce42c71014667a90bc5a2d508f0a34152163a6c1469b548ab1469b63a9e0221ebd050cdd37217a8a747c26b0178c1453a6f2168b0415aa917abf18eb98c85d953052fc2cd8e5d97a57c64579394b9191563cce58f1f68bf41528b31e0231c63b045497a5d89cc158eb90a94588d5d88b5f8af15f192ee0ad17e85497a63ab4c5050a1ab545946bf063ace026285dcd542cd848c73442ad9a09b82b1d7268ce4345163455e2f5461a2ab0c182a6d8f010a968aede307)
(k 7 11 0xfd0917ec2487878cde4231cbb43e0a1522ad3af15f877485050ad82bf4136ad82b1e3ed121e0d590aa4b93458e2fe124845cc15830d19a4de1e5c9a21469083cb1c82cde1e9b60bd40bb82ae4f9041abcbb82b45fa0ad82b1c82aec4155a5cb04304c7292bb82b462a2e4c528c62b349aa1abf848b93142fd4218ebb2fd72152bb116bf68c5431cb3176d182845acd9a116d15fc95e307))))
(br 93
(br 149
(br 122
(k 6 10 0xb33448391950919142b390b343c9f2464f949542254ad355722dc4eb55a24b52113aad13964a8c7c93968896a8d92b724225c87b594654d6e2dca37cb053631c8b8c963c948097268b55670f)
(br 104
(k 7 10 0x10649adc1a632d520a5ec6c598355070d24a6aa36b34289d0695fb051b5085693b2520ac10c99c9822a67cce506b71671b5ec3c9f9828389fc6459aa5aa23cc118ed541c6a8b92cc9d2a60f494989fa668f46c4957e82b044695205d8da466b07508c141d7af1)
(br 131
(k 8 12 0x1013e496942b90afc056a57d92568499672d5c880c14cd50c6c5a848d465ac0592246a30fe1c66acd508ab146a114628d42b5568a92cc5594152d6a930b566a85723046097243543332d424c2d546a12785ca4c5ca861a81034a0440a4ca15a8a151be42d5326487119b3550acc10aa1998a5215462032d2856aa95fc24354b54994228cc1266d54d834a8ca1549092a4c7054d25aa930fa31d2a0d28d668549b4c76acb4bd046d093dcd59a2a43d8e27f5aa85662a4b309b2a43f98eb3969a48da96489359987d20ab36396a93059cd42e96aa93d8565520bb33a4c143f85d48cda9546854a54b57ca8572f1)
(k 8 13 0x4242559249d52a31e2908ad0a196a8e1f2521e84887acca3789093c5261662ce4226d46f1262b996b5432454b542754224ca160afc60942b9878bf2f45497224d7ed584c3446450adca9142791521f4a15eb061e2a48f152a120a48542bd8d85aaa4c7142bd848f143c46d1e60cb4569aa4d89506690f5f4b636b547a4c21ea8a55e26688f8d982a15c90928c969e228c51a859b2510f495427c92324ea354b0443d0649d463050a43c5191f2749b557e17f09232878f12cea9c3e2e63a8c23263cb5e21ec63a8e1f2513b8784696a8ca661226e8ba6463a4de2d522e08564854a156b2d63c6d6701))))
(br 141
(k 8 14 0xb717a5bd4c2864717192c701333f52198a54a131a5ea648e2e24d8ed1192509e28c878a1f2590a0a09b42b242f632b521e1533d91c5c918b549b1e02b3084c8c80c162e214bd63826cc6a13e4284a6415262349b91c5c9890549b1d722466b1260d6af559922bc23a4d4b7889abc5429508f4997a5791750c15a224d0508d7c9265ebc43e52a80972b526aa124a809a2335f23c4c91424cc4cd27357899295101465f22866acd416e6471725a87f649a22e49ea0a284b94059a8d19ad58b8669a218d728d19aa19ac8d6707)
(br 145
(br 131
(k 8 13 0x132c71722b4a15497a142a931cbd19250aceb351852446cd542b36684c9424f0a127a04355023050a26c8b50c34a296a2930d4294528cb550aa4548a90e2a199adeb35fc24609522a492b25664245497ac15685451ab312625662c70fe338a8a0cb33555e1f48292a8f34c5d7231cab234648d64ecbd41d2c4e9663049d49afc46c15a2fd071a09053344c821a351e958b8419366924d8e0cd40a844a864a6d465250116b1919b09389a4415724b4af15f49648b9212638c742692692bc9aa859a8d12a254e251d04264a94a90966b5566234a0bf42a49d2366a15e6b285314a846506af6ad2c15259a3ca146c15a2f1)
(k 8 13 0x849092b60248460c55ea0696ac850524224d5230542f10852f60afd68a3c6a8d50a318ed584ab602305ea0976a8ad828fd1aa60c869f571e2354c1909057ea3da29b1e2569fa6390108d7e8235330111ad16ac846ab36ae424334d178c945492a66b54fd4782aa5a84c04f551acc3561290926508d50b351c245992530442b562f0f0a10631ad0a50aa58216709305ab218090f354c107126d8321192b37a864c5443c22e2b57469574d92524280d5c46a8552c1212455095c982d5868a927408742aa51f1522a464f54eb544ce4a26dea3d44bc944b88d0ae854dd5e1ec12ce988a92656617254498a76335749bf5a2bf))
(br 131
(k 8 13 0x2b463ae47ca8428445c9d7f0d0a4866abd92b317e1674982b44f97e86697e172937eaccf9166689055c8cd50cd5e3251426695a52ccd5c86497250d4460972555433529250a5aa95f860ab4a5a5a82ae45fa0ad17e9051aabf1aa988a90c924ea33159a546689b5fa845865a26a96a54bf41526415422fd0598ae44d4a893b314a97e304bd2860ad178c5c648b528482b055a1ea98943171922a446a2d830d5f8b09615251e4d54298c5c25662c7142a0c35722d4873350519a2857f0910a549fac91722848b20d2a2e4a1828d52857ef159878a6250a0c2cc9d2866a2743253a857e8b328552bf282aaa62116fd2dca1166a9a4c15a315)
(k 8 12 0x20a192414c9aba6c59536a105097a2a4a134a2eca8f90cdc0af3731cba3c50f4389bbf60ab32aa214a9a6e621829b5089d59afc569aa4251e24283689050abcde4282b453628cb53250520b2521ed559868a4c26d32455721369d64953251265c9a2d508b469493188b549374d9271373e9728d26d2623445a6c82aa542c15fc341ab0d5c9a23245eb04d1478909aad120a90b05364151524b0f598c924286a6a48536c11aa173172634e943271329b60b457ef5)))))
(br 89
(br 141
(br 128
(br 102
(k 8 14 0x2bd1a1171950b549e891284ee62a142ad265eadc5094e5b9232468ca3c3c50fab9dc508695e8d557a9c64ade7e08996ad496b242165b0f0baa54baad65b197c9254a491939878af37a242d4a32be4628c42abe1f3d8b89125a852d457844a550ac963d0c648a11e25091a5b1526f2acee1468d16a82aa4b74485396d570dea313b4e4b655adcd58cc7c538852456e29cb722e5391f4b56eab458a7192b70a153c3d4621416e9542b244890aab63cac9c96e284b514248a8e3213b46a8c50e72f12730508d50e722367b238b8f10e2a125a949539cad496aaca3958850b6a910aab276156952d65b190b528c8596b25f2122ab0a52acee378549232d3dad40f72d0de854ab258f07)
(k 8 16 0x1933d28c91c8448e42246a95182be4210a57d0e7253a545780fe57a467264d0c8d14aa942c142bd1a7c873569396a9434ad0a8710e27254d0d4ea387ad43444b6423160aa9558ad2541d44155ead4d8874c91f4aaa40d2b7069c0a6d2a2dc1a6be9b9081a65b3d25aa2c145163f2154a1592132872544b4fe484958cce43e4c950cfe1f28762a142150e55d2d47e4214a8582aa56ac70b721d1a3450a21ec94a8a111f2d2831f2160a4f4a3cac2da771f9084c8a9429ab3d0d142c144a90a214952729dc7dab215792b464870af53a0e55d2b43cf4aba560af469ab478fc842f494a44a53891f479290a1a46cb3950448cf50b055a82d8df0715c988bd9ca76112b527294af498a3ac9a1c5d2122e538a9af4de87cad46f1))
(br 104
(k 7 12 0x495928521e495922728d32632a915e21f1954bf421e64ade4a628a742842c3daa4750f51c42a9d5ef111f55a3216e9147c92abd9224421eaf53d222bd93254ac14e5b2ad2264c7de21399dc651f2768faac15ea9928afc950ac963c84538fe244c93f63e3244952221592f15788a90a11aab54c7d8f05)
(br 131
(k 8 12 0xad54ad45aa8424a5b62bc462846922c55382a47148bf462bc64a464853c52ac90911464aab632464c50711417cc9546fd15a2a64a123152a498a152ac7648b91fc194955c8a32558a91051a9d8a5c8a34ab25e3590c78c8518a354ad4539731984851ad45195efd0b59c848c9495548712a29542b1d920b555a4428e56c978cf41190c73948b1d7254c4a93946522c76485caa4b50955e84d4b4aa4b725628a09c42d9ed729118a4a89551a3e1532542862a8d7a24b5357b25e3052327c92d4157242519509e2464f9232b93a88d1ec2866a2d4bd146a1a9c648cbe43f67a4a58a26b291539ace64a0e28d1ed722345097b538c8aac65f2f14883f4a1538f14acf41e28d57ae414663d7e72214a12bcc7a8851d44b73f5e32507b4a88d23c9517a91286a612b2d7cc6592cd)
(k 6 10 0x33424275244b6b50a93e58eab08299a5196d22f11e257b242445c94ec9578612458e2445c9856a4ac34a4251c3cab10e16caf53b25524ad0f08f5aa459a1aa51c3c43d6e0d2a751a45e319))))
(br 149
(br 99
(k 8 13 0x5b8a35499b1915219a23672a31191173948addeac919a2a45bb36924e4b513f5bb35ea192a304cb250a3255212a44b259ab7968b56ac0419339429521529c93964a150e82b446695268834c04d16488c96b0132410a52a2d6ed19c88cb3455aa43d61e82a32d12024eda2c992887a32d11a25aaa5ab2119247d5a518cd2d602192a310196992cd8384390121ec54e5469916aa9335ab09096b15460469a52a689055c85ca359a8b0a3336935114618a9aa928d66c244291a2828510a3d9a52a22c7b5c88528d8a3144294a8d66cb60e0a996a544ab3416d52c50c5b184599a44a96930108b214a9438a990b45aaf1)
(k 8 12 0x10e5fb545fc1c548a9839019ca8c414f55b9aa3561241c2860e7f99880a1c80a9c829925fadc2d6026a8a183c2546cd242669a20a166c05aa0b59e8a95f838ae4b51252caa60a157351568d6693d13a96c14284ab12ac9a49514b64acd3fc1e660c525496c959250c8d1fd070751bc46a8d53148717a62a9d4650c3d50e3d54ea321a80853c350151b556a2027f21c4fc8c953398088092264ce5eaa709d2d9462e448b25ea272a6ac2224c942cb4235523f8c9225465542602b7050a8e0213af92e4a17ab559b0f))
(br 99
(k 7 9 0x8d1e29524284921ab90145686ad1e247454ab63223521415a2fd21a465a2808f14a99ad51e22a4c986825b4364a6e02a309b2ac809726aa2de20b64db2546344c92022ad92f1829093c43c51ac9202405e28b2ad9b07)
(k 8 13 0x7e882b25e2424c92ad9b0717e838d1202d509182c1de2232f1142235e3070a780b559a05e95305335e2335730711f4150720b3f54b45fa8b0f54055a2f5fa21aa924222e02b5202cd6ac3c6895a46478919648c990a0ad17e8f110178a54286029b901b587ad6c9521a68cdc2361226de301abc8411ab9242a180b35aa0d182bf49ca0226d924c9aaf11093c5016ab360eaf1093c478a1301326ca20367a08f519a78c05164d875244348ae3d51ac91e284c04809fa405e29b1e242602404cd40880b348cc24334c580bc4d242442602cd0cd49602f13f51a21b093c48499a2049978c05ab3b8b84fd9a78c0466bd4202d5849fa87ced4e1015a9574d891404c95045a95d43592405528d9d9011923148d80ced9b090bd58d2213757809492929b64bc60ea3))))
(br 85
(br 141
(br 104
(k 8 12 0xc131c63d0d0708f25cb7152c57890129e95c8483c158212a82c1c48a9c48a3a80a569b63a4c153054ad0760a849ea0a1e2b7306828e86b101a1901a0c148e9f29583abc8c992469f223c18d22b70af0955ba46861dcb720a4a97297999ec26a6725d725ba342bcc92452af978921286153214a4a1c051a257330924acda2bd2343a0c15824cc245261824a5229382a345b9821e49ca2a95a18829c48aa729599d049cbe58f1f)
(br 98
(k 8 13 0x3c5011fa1431914143cb528e5628e43016694f1191e60264c7c53936253013260f170c94b88f51cade29511726e021363bc863e0c651c7428e028ec5e0e16a4799c83ccc23e4e2d60e4b63a9311ea395aa48f91f48495c655225b2b4744a60a146ad90c7d8212642c844863a9909328e0e23a9348d0548536a980b1c3b8be4ae3e1c60e2d4c1808fd21e49592f14a94f4ac318ee9598f1f9091f256304f13190163c1d460538b2970f15a8b5485265199e3f2b15e41e7646463947418fc059af9)
(k 7 12 0x254a37cad40a131a8df2c11827c8ee324f942b1c504c60cf439ca3a06778aa43c4cecd958f14f4951432728d78c14338675084694d5ecd8b81dc8ea2e86cd7cae424d05484f931c955a9211218eb1cf96094348464a54c728649be59a1423bb04c75680ce46a3cb7668b554819d1ab51826696aa949cac304cd50882a470757882b0483ad4cd12a98a4af147527170b516a9366be57301)))
(k 8 14 0x18af1334fd30521087afc4d90f62c85830d0c1628fd5f9013252b83aa4324a92bdfa4550f257212fd82d1192669015690728cad14e90946c1628c12b53d15a41dfa952572168b1c4050931d5a202cd18a68bc64a1465f90166c2468868b1e561a32780bc60e00a64199d5f078bae40cea95c83ec1c56c7d8ed17e806699e2eb99ca5631d5b0709b0b933afe1e28d0f0bf879dcc756c3450e1e172bf459053350f21ebf54c04839013b83bc3d7e3f50f263658292b90b45828d1ea4a909046a2d0f5f89b2fe42c1868c141c3344dc85827e866c260ec50a121a43642c1242fd45a1e49c64c1d46bf54847a549097e25e3e57bf43b94e838fd0ee7ac3d7e1365fd5e42c168884a02ad1214c8fd41d5228d2160b142631f7e8f12b50714b8fbf52a90b458f1d))
(br 98
(br 131
(k 7 12 0xc92560d31764bc4849e2a3a3a16b0920a5ac0484b245852548a0264bc62e08760a12a1324284ba2845b44bc42d91eb595aa47e89485d959a44c6021ad2264d4de2bd12d2a60246b1c0a953a025b1524aa2f4b5a93549416d4b8f97b2b788a714192bf42566292bc592f9)
(k 8 13 0x4d4f92f45e8973c4c94a89153d8e9b0cd5093f548c93c57a6390f4fcbd3e4c7a1a9c284c63c62e45c50cfd521a57a1219697a97638414f18baa4a9af44b4bd4bb1d3625264bc456a7ea93e4a9af4c719a5497a8f0c9549535e9f263a6e87010bd4a8c714f54cb454de2bd808a1254404b64baa42d9f2bd479093e4c1232a90f1232cd4a86697443ad44890e34a336554a844659a325e26385714f2d9a4a796a0f2312d4d31954cb405b34d3de2bd53cac48a02648c903ca5cc953bc65628ef114e21ca715a64a02974dc844787896a5b19a3ea5d4f2b54846448c852e64bf44d4c6958215929ba9bc57a14e80b344ad4e0eacd80ad45389516aa795bc4539fa12b31495e2c97c826d8254c14488912a6022b41f5524cc049153a5d8f1f))
(br 128
(k 8 13 0x2d420b0723c82a6d7a11fa2b2483c1552c11924652e30437aa442952c98385ea3e97085a18978fb2536c70f1285820e3432856a2bca1648c12d4a116b1f908f10a1abe2eb540878ad447ca15a96e64b352a25a87b045b98247d6a16a8d25592cd7c887992cd0c9284ea3c4c92864a2845095a6982b046690a4ad3b0df2d479093363e4ad3f3e42eb3542b5548a127ec90b5334e250aa4609362a4a166d4c12750d5464c945095b056084788f4ab241b60a41cca4aa859a272989314a6871720b2b07d828ea3252a42d4de26918212ac966be57a0ad6085e9f51f54c141f27d5e882aa466c663e972863064e2f434c7d2e668bd1324b92b1f54b258ea7)
(k 6 11 0x1093e4a10a1548a9204a17cad4549f25e8f92f5fa1f2152a7254f93495f4115e42a128acc58ec90a71f21a4af6388729d7b550734e5f325648a92f42bcbd9cc960ac1)))))))))
(br 141
(br 102
(br 89
(br 124
(k 8 12 0x5cd8418aaacee7296c045c8c23892d808654d5231918a8088798f015490f0469ce1f1f2026acb5722628ca031f21522ab11f2f522122fd448538ca4aa46322a494a7298a058a09dca535b0a048f95f311528c9fa915c91f4b4852bc4e502c505d2773996aa51980ad42be6a17a7109596a3e5557a918c84686548d5457cd446ad45ea54488915e9c41f6264a89538a166213742c745a90b310ba2569a5450b2d80b24488c927c7eabc234b6a744891192852f4e21fa6713e4887164a146496538af4af4a84aa7c1954e3892a918c89f1554d5394c52a670e20ceaf4aa258a18a47caf5acc52d0bb244ee2d87b57cd572f1)
(br 100
(br 154
(k 7 12 0x1132e41d47121d2278878a367616e631f226849e20fa44a444ed2238ce4f19287d2544891a2463a7198a1492a6226ea619c89aec98a8cf63c5314faf44f931469394c4f14489f11a4f82aa04614d9ed72af0a94a86d0b98cd846a13f1958448cc49219d190ce2dd464a10e672ece22344d90e5712522a054613f132269bc242bc6722cc50aa1)
(k 8 14 0x891c49d95e4dae442a54215362144d8f68957c04a78a911e9116d361ac7b112929725b09125632699d823d3725262954050a15325136b957842cf44e5193889b21602205420d6405313dadc2ba6c47c652aa30910e33b8c9fa67089204854dabd7b530b72a496d462608d4297abb438bb23ec70954063e2557a50a8c8e855a56624e551928a3809314058e854dcac4a4f116a8acc49d95e5e87111dbaa16af01a185c8b9406766912a92891d5e028502ba342346e4da0546a110aafa892508d2155e5ec05fb17))
(br 120
(k 8 13 0x13d1233102d9429b948b71229b9cc0482ae4458339c52a2d5231910912dacc148f9254f543294688f90a8725ac36293923e5e9425590187ca5372b12915f3962884a844fa24919885095f291125b52339928a1ca44dcc455d36a11294e536bd062ada692f4b50b29146e33a46733b27226d423f512af808bd2bc5acc42458b2d0a1489fb255cc5c84a3216caf449421445095e8d5c84ac64811c42d95e890d5aca12a10f6b9158954e50924a254c54c6521de32912621773b8c87184a840b69119cbb9d87b57ae48b35)
(br 128
(k 7 10 0xb92a4519132d9594a61e21451abd058ba3418f1f11a4b65285488476572d54aac3898a0f631d0ac5948bd8c857a3454e52fd18f194484c6a71f1174698e770fd3562eaf5c867147476572d2a71f54ad44253b8c8428d5a1aa28d10a6a89182a6ca892a4a54d0cf458288121d6aa99589b152af212414b554d462ea1)
(k 8 13 0x4e4ce4ee1e7111a234c39a86947ea6911aa388339c4d5a393e44e1e5d8713544a94e389aa89d1c25489ad4f61613dc4c8a2bc4399dab0f04ab555e2551333a7cbb9aa842d58a21e718c891a6f510439c53711329d0a38c3e7a1c6ab350a71c66b1950c242461e1232d5581ee1e2c27b27e5a8107b96a456a27d6117a9182891a1e8d23e47caf40ad6121765e9c44d51a16146cecb65ea463216caf11648aac12b2da34c59689f3563e27d5eb59882770f9ad852521ed50bb9b92b6a891a44672465aaece33116a4dd0f0ce2d576719ac240cf0f27cbb9ac6542b9)))))
(br 98
(br 85
(k 8 11 0x60ce50f0c1286131d152205315c9290f719425422535710aa7609590bec1204acae5e29f051a8602788992e445946c111644cc333a853e187012032d21243e52a154cac9689f475015091d406760a1215e343338850a980a854628498ae48e93ec127228d3ef110529a462849551c055f1711925a1ed5f0154b1c272f13398e11a713049939867619314d53926280d3498895234f19c9c44a53587931958b697c7129e724c5398096e3e404abcdc60c3c5393938bc50a202a912a1251ab9129878858089b9ee728113e469354e5e29bb055ef9)
(k 7 13 0x2bca115e2bd429f21280cac57be42bd822bde24b4b510a34bc456450ca5e295958c110a26d5e82c04b521225602a10a18487b449294249d9b4d22bd3e22494a852af18b98e25701109404f6a154827d830f0952266280ad42d8955793560bc5f2a30af285e210f84a85522845a88b4dd0f50c0496942f19584087754ad457bc5f2c3))
(br 92
(k 8 14 0x12d2f49aa62af03c8daaf9a8af5497aa110f19cee183435790f4e63e4754250c3187729c87a6ce71f0918a72744cce0da532472745a840c6f18fa860ee3e8f653072635088b98abd3e50d31127458cf1f08d2a44fc9d1620a78d0d1333a86562869d9231e34333a84318a64a4f11364dd1a4ac068628b01508c90539ba34b726e62af8b90143c98a872d116286673184f93350cef0f39c7c899338f91398abdf2ab25623e2e4b464a3df213e790c743e763190f4f8c73e53a8d08eb522e235f2ab3b823583434c44a91a20b435588d105a1aacee48d371719255be55e0a68d0da9b0afa19826309b18d3f2b26a14c7118e8613f234dc5d42bb)
(k 7 11 0xbd1925092a8b88512d42b04c97c98eab16a5085a94264c5d2a47c649a45aa855216aa911e1ed2ac912b93a321a552a15e82f52ac963854ad4234ca5a92ac9139a998f0f7ca8c28552285460f2a963846aa4bd152a1958952adf2c3))))
(br 137
(br 124
(br 90
(k 8 14 0x9d95e2a542808af404a10bb3ba46320ef3b05d9de76fd98ab4284a93380fdb299c7f3ba56932bd5624c5cc8f4fa848c8ab43e7617542775dae44ad722544aa7d5e27d3b2846092a4fabd4628498a142a4cf3b2bd86c5232085a8a82c50bba4ea20499555b415452319098a158b0926648a3a9a891a0bf6ca405610a1b085d80d745c92a5d9522bd464c90a465012329156d445555a5566a585524c58b0911da8a828c8bb98bf676b3172508a5d5531568ad2856e1cc59a158a284a0a56c5609351dc324b9a8a825554146522b30a0d4d4b568b329aa9dbc59d2d23317e84d5261fa671fe76afacd76cb)
(k 8 16 0xab172504a162c3c98a6a4c58ac91552e592554b913ad11a264acc2e4d1a2a12a187aec51859ae5765785caed960bd51b4451b144ed722eda28d8785485caecee59cec5698acb05dcc5a227d8aaf55925166ad31465848ace4a09332ce60811c4b73b54d54a0c955a495a22134162a8c688bd24a5c9a33b59aec5555a5c935495375998a49459cd5a2af64bf42b49ab444db14f218a1fe6acb084ca51daa9011769fa2851b14519764f9aa32d55619ac3d4207f15a733bcec4d5a24d47727d4243c6327d8aaf07f9a9255549587f4fb1682cb5591d013ce6cb0aaaf56cd42bdfa0fb350fafd65c9592c1))
(br 104
(br 96
(k 8 11 0x13ebb1353ca8c4b68662a022eca332d1b050579fd961fc9ba6a770913fa7d7618d2b1230520a2264a18e6b0f51a842b682146a128ecb2be6a2bc3f9643991d2b4fe2349d285762655f353b8a14b4a09aa62abc6583fa45420a9a09d444b155f354f8569dc3fa843c9464d525454fecb23a4884495275102c54fabc18a9f2455e50c14224ee2a52957c3ea61f43ea8c3e94a7f05f1ad46314a92d89f474449525cd04ff2d11a4f8b922a7d3fb2e56ab)
(k 8 12 0xab11a64acc4f98643cc959cb4928bd2b49182859cb4bd878a9a4c232ad98b2d561aca9a76b331592a30599be0a13ecb2cc9d8c532cb3a0d4d922547727ca0a63531921f55298cd556af21e46854a34952755626ec310a56a454225b0f23457aac12a7b21522a14f9050949ce770f08d2a51948a856621e8d08e2461ea11153f52a4eaacbca324661e32d1a2862a519a3abd5625b0f4c46b1fa7d6483fc54a90fe5487f6587b42a45429f1199d85797a7b24d921f4174f69150ace6a4544a62a7d14264af42e95f4fcb44a54264b2e56bb))
(br 149
(k 7 10 0x2f48508596aa682516530118a21f355989aacca95097a31419c7fa9cd450af5970916a2f5524b4cb0ee4c62a40552a15c8af8afd2e631564813e6a1270f59952a116a64b2c4059257c9ba633550af612bb1013f97623a98ae4c5968c92849898aa3156509fd9628cbb062c76032d548b50a356996c908f0d261a1d461dd76029a7d0ecb3fa857ac1)
(br 154
(br 96
(k 7 10 0x62c3c56a3443c6362aac54d5ec90ad3265209d27d5612a1084a6d4228d920c6a10aec965887a8586bd1924c55e262af5c85a8812244b5125f55abd8a28e42ca50912d4d9fc969aa5c9861dc3f8bec555abc126533f8eebb508c522a42a5aab0af56b2454d374b55e4b4933fa85969f)
(k 8 13 0x30d3e918a84fa456abb1662d4b35daa42ac878af55a7c2c31987acd6a284879431910f8c8b5988afc6451d5f1c6321225a9c6631550a7c2a4918c887a4d6a19c33a4ca5a1e7b50acd76b916628498b2c2a4f657e2ab35d81f64a9f152146bd32caf4fab44895e52e4a28ca92bd5ab37eb245a8ab3255e1dc8f2bd7214155abd8a05d5da1eb9156c5186b55084c5722e49115a42b258aaf0c52e4c32ad5e13d76a10bb508af2ed92cb4f8b518a28e62c909f5da857a2bc2e55f0f2ac1ecbd5da842f4934ed765bd5510b654ec9bdad5357b2409387d2eca4f555a893b2a2aacdc556774b98842953569fcb29c45dd54a950ad56709))
(k 6 9 0x1254c54687b241965998b410a32bc91a0c9592fd0cb122a32aa92c3d422bc23d5aa332d92c119646566b5)))))
(br 130
(br 97
(br 104
(k 8 15 0x949728cc544995e428ee56542a91664d5278f92909b9bd23198a81e51f2710a8d9684292aaf26aa281dd5b454687755c7c2354e4a8ee56d2b404fa215672d54b1c6395e5d8aab2cc72aaaf3c84d6aa92d5d2d548af2ec2f4cb93d04579522aeb3338cbf42365a54c23c8e65cac24e429375da7c4895a73ac885235967910a22caf28e4e89286938cb46ae44995a38885538af4b51228a5f29d422bcad2eceea9a08892145090137c9c459122850aa925a2035d8f8a365a3449ca9146379575d8f9c652c10a0cdc9ad553e8088b0cba0a8e562bca315e32d469f15e91a788510a45af4af11a4ad0acb287290c595cb4389721f48d1d48554887cdc5e9976d197553ccd6b2f1)
(k 8 12 0x2ccc509156af4a112b4656a2452b4348ca85762f48f2cc2a55a1e4b52a4e31f15a2f6722b53938847af51f48c658eb90a95a84792d3c9275aae45c95a59aa58f0121a4d4c72a43ca8647af4224715e9970d568a931d0d5c88926aa11275666a47d8e0e23bc7c2f8e295a85522248f9c465a2aa15eab450c93c7ca19a887c7ca15492d0f23bc7d8eb994847ce4549225c95a23e794d85ec9d1ec72869ca8a28b594e64e26d8e11f395e850d15532b80b0449d7228d8a252acb14629421d52d284cbacae66a26a50e5a0bb3ad6542b91594b656c554832e6ab9598a925210fa1a4f3d4d6b2a11421c52240422d2b94a829a9c552c51414f5353393a45ae57a038af552c5045a1e9d5eae45cb2e1af1))
(br 92
(k 8 12 0x91464d1142808679587f21a5b2863fa869ef1029d3e80c7c8691695a4e4eb527280a9e2728b9390d21a54a4e33a090d0e6a925a8fb44434be93a2d1a31449ce71f29e93a853ec109f21a68d3de23248ba44f1345fa1a2752723450da09144062e86a3418e8618cc54d8689d4a69f60abc6892313f0d0fa4ab449597a2a73986a744ad2ab57880fe9322e730d11a0fead49b444d90e3f64e49c3a94c468ea6357849c34fe9f60b2c2a652345fa13657a44d1404245922bc919cd3d8e2d45a8fd57a7c3e96ac91394b62e68a45e2b326a8692b9487925a65a35a22cc8bd0e02272a09824a5429f27227e032b0cba092d32d1a23ccb4fb450d08f49b1e4ebb)
(br 147
(k 8 15 0x2a6bd304608c951b1c80842869202af51b1d9231c4e656bb15226aaf6390128aa15ea1aa360ab4256a92bde24349f4ad820a549b058e0af2f4f255ce42ae02a9192fd0af9c8c72a602c11019c8912a6c90c948a7e6a2729509faca82a9272bd9589c9a4a586bc546c519221aaf1464355ec92d451af5e2246224a157cd4648a9d654252af409f1654b539cc3582cb17a658226830127cad518a92ad8e4a494916cb15a2b446a7ce2a3608c93f43899249b1c49a021c652c12b29482a4b725a096e4a4715e99217b41465fa214649571f20264cb58e1e4894052960a8c9697a0c64748c9f50aed2219255997292c64495a80956659774102dd4d5a80992404c9658a15d9a4448f2648a15d84aa8c44b055626aa5956a31fb2365a7d5ed1)
(k 6 9 0xa122e9aab50d050b062f0105dcdc54d5acb3c849adc42bf5124dc9bacc5ce6eab54a02152ad1425d95665b0652d1))))
(br 81
(br 104
(br 97
(k 8 15 0x272549fa5d943190549013e92b2d2bd8e2a4f915e9dc644ee32255f2cb7eaac4e90a286af2f4859c885285764644abe5fb0f07d8a98a5290f42a6a4e423cdf412723153e56cfa3152335938a531471494cb06f65a44bb9dbc44d4c64d46f9592d24afd8c8a11faaf095244af7ec64464fd2a45095335294c52fa4a31d2b2d13e0f2957eb2d56112530fd1fa65aa8bd9a88fa86fd4a90a7921a9693914ea98f8a742a34a1878a11226f0e25091a4883e97487af4f3350de1a51ea5152488861e45e9c66ac51964f8a787a15e359)
(br 87
(k 8 12 0x18a8b1f28c8c59cb1c18aa77ca034518a9cc74a1099244be808b74498a24e9d4552a1969d13ec52628ea2a5349d93a55fa1013e98b395e432e6a62be4294c52dd6582ab0454f6a74e90a2048924a62a4426489398893164e4d52542d65fac911754e72a385286f4952353a084f9f42d95687a466a0d65999691326764d4b71f2246a719122649533589159b148ca4a3266a325f3271352735312af94882166ab331592282f9193354fcc69613e992449d1924fcd459a94324fe5b9fa43cc99aa1450939488c942b145b9fa1e58a4ea56b2f1)
(k 8 11 0x37b1cc12332307cd2d2360a8431cc18f85d8456097d2624ac15084fb0596ab1424d51e29c8f63832ea72518b1924af97eb248a8cb4a90a25454e3ea72856e196851422daf92387c9acde955e88d27d2b0a72293e19325468fd5352534d4d8af121e3f5920c12faac62b252618a8d09a8092aab18a0d647aed2ac996855582ab325960a93d91e95494cb18ac150c749c9398c848ced521528d15341101224b62348954cb4935589dd6417e726594124c3148f8ea4b2d32eb2ab60895564969418f9822456e23d7b27023ce2bd2a6c52325d64ab34884e58a4e5191a6b35380cede2a5)))
(br 98
(br 120
(br 132
(k 8 13 0x4ec53a0248abc6d2b6244e33510a21c6d4063e4a59621444abe2e2bc48912cb9aa7c95a7a2249d99622a46ba9aacc6193d9490f0e253c9c9ba08a18b86497cb694e931221c586a19aaa48f94265a7222461a829594ea93a9354e42354e3ccf61e2a48910a295267132d3e0a759a345063e49aa5930d14115248cf6c22027524448b247927a9aa86ea0facb324799c87913564b2d0142af49a8899c939648671129fb6860952691124d5529310f61a84ada14e22727515246b241e51a42c3d4e284890c19a85b1e6727527c42b2596f9)
(k 8 12 0x10d19687be43e68248a54bd0ce2359221c7b48acc4e6024943692a5ece62e86a947c92a5ea020214d329b1af52210a9512a4d4f942acc404cb42af5922550d0f2bd528869f2854d4434bd64c8c4592a4faac27cc99a822596c97cd2d5f31091404c92aa80dd6521754896e720e3534e45eb24224a9aa9929f9a844992952f480aa448cd65654d2b27c2a536c98687919d2b27c5e95ec97cc9c055b2e52899a89dab335548ba93e892a61a26c4d8e253aa448a321c65226a95d7eb2a110f958915b5310719cd666a795e8892841d5173b0b68781c5170f9d9a44d55226b2b50d65f2c3))
(k 8 14 0x2daa2be4285f280b0d1d1f2474ab54b1c488990c355aa6022451764857aacb523ac97cbf45e98e10eb6d04a71c5015482ce2e91123938c211957cd5272475d48b1d1a1c44fb2c63a64498e280aa55632c4f89ad2d669901872ba0c7ce24ae02a95a8b543452d6af92f461aa5422842855e631f25a89157a7c57899245960da9a9f2cb4050ab3080a1491a08912155ebd12250848c7c852855b38871244a1539174ae02a964c242bd564e646475014269643e1a19657cd424e1257c3c26a86a255eab21257ad53e4e4495364354b87a3422c935288b2341d49f2fa255eab6391d1261d50152aac809360ea8784a85521c4cb13eaf0af424be65ad49a93514271848a1142718ec3df2c1))
(br 86
(k 8 13 0x32e12a10405668e9faaf30df207ed2d96f919657c5c9f14280acc348b61673b47ce280942a984ad46586198df232d3e638932bc4c62e86b2c65aac94a1254a86461f2cb1868f89a9f34b57a7d6a2a44daf42a65226cbd2a6132b061d6652284579435584cd50d0a721271aabe61ec10cb4f8cb2d566285522a5152631f2f492a0257d4b48e62851535e98e7c8cb8ebf42f6b24950d349f232e3a31c1fce240af662c14d898898cd53e4d57a49df2c113e599015e9f2fd28240892a3489609154966221602c7578b331ca91371f152a1262852aa4093523e57d5582054a6eab1f38885204bd2a5435b182638c15e8654d4a5c54b54088f21a932f48a96b1f54a9c49838942b30719aa7c14b608e671aabe50e2853142895a2e7c87cbf4cb550f957cd48b9f2b540b2c5ac0612c9)
(br 101
(k 8 13 0x9aa33093f498a0254e3286894d4d427c899042c06a669122f94d86522a9a9f48aa6aa18481d48598a1a7110d938799a9f44f64e12355456322132b9aa8586f10b347459aec93976a184889285f24343aa62f911250b0c388619c6562cd7709788fd1fab314a28586bd3e602b51220a11c66b31a583e49526abd4dcc44a9015ea1b277892545c8ebe4bd11248a3ab37e8b52f4808992061a6504d50eb35a9c426a85599f21f2855da8612c91274485599278a266a1f49acc448a862e16b011f49290930e6a325092a69ad653d93a857a3c50124a3c4bb06322e1292d2e6aa17c9233c45ab261ac1)
(k 8 13 0x284c70757882b9d542a93e47c98e5492ac9095aa61257ad42a586304a94259248c91cc4af10b0930de25aaf4848a525452c04564955293e254a55d9220fdaca960331203097882a51213e8521c86919549a4e25088780c24849e22a4bd80a94508a5be44fbc52a3e602af5a8254d2494954050ac70ca1a4bd4a9010f9afa550af112a5a901968262c74da5463c050a50c742d6323c51a225fa244f1112fd928fd3c4b580abc428875082648d244cb192854e2d42684dd4e7a8580c2592b3)))))
(br 158
(br 120
(br 89
(k 8 12 0x10117a64a545e8856285d6a73526a29d0132ea6735a8bd10ac528e2773728e9dc3e1a1774b43e6ab543c2412650976459a98a424918bb9dc342ec679dcd56a0fd87a1b3b141438e6a78731fc6723c49bf676b50cb868398f73b9aaed2ab918a43daa2447327650c3c8799d6ac31194a84c90b095542e6129f0a5a468d5c9aabb296919534253135b24464b911a6aa56761ae130f9a85ca7cbb18ac9192b5042aa709539724ac3e1aaf)
(k 8 12 0x5481cce2a98490f3242fa7c87a5443cf24ac355e17a86abc3f50987a1a9590f4acf2a961b140eaa914257a7e6a2bc5061e95aa58a43493cacc94a94324caf2849f25b2b0af2a84f3a81de767b4e4994a96b0d5d8ab9433525a4eca19aaa46296b0d0ba3898abd61ae45c8b9425762ac98c8d5e314b9142c1618bb2565631424d234fcd55312b5ab0d7a27c3a93eb90c54fb2464972bb0bb3266a4298ac10a0a1e125c9865dad61acb))
(br 96
(k 8 11 0x434a92f495a1b0f1525ea848693545d0d46895a1aa550ae44f98e43439a7c42b1d5a15286a9487a729babc869531d6289f12d54cac9bc5c5da469cc35724d484a56a904f9cc9babd8a1cd4f0d15a54c8495e4de3a9362b1cd6ab10d569354361e4343b93ead5a935434bd06326b2987aa54226aa904dc3e52c72f455a5a9ba1e43e6a2d50f63ae496a1e2a58f013cb0c2ac61a4649a84ac926c99a929405318b9090f2ab213370795693e5dc8c8496ac9868bb247272d493b257acb)
(br 99
(k 7 10 0xb30812455ac301274154aad8a30cb35ac2430c2449557acd6b01166549232770f25a988954d63250c568e31f87b0cf224e54b0c48eca9d93123cb396aed6ab90855684b4f25aa4d762444948ec050a9b10a54922af0a925a4e63a854da5566c9)
(br 93
(k 7 10 0xb30715a95a43446532b365c2423ab332d6a1962769129566b58bc04808808912d596bd84a848b92a5e93e404fd4c51d17a2649165871404cb2f50f0959b24252a154891cc5fa1969f0655aace1232d0f958ab2d4a13245aa66798b8558cb5a93b87c261ab9)
(k 8 12 0x84c3cb3172ab08759b2480880acc98a2eab5c9172cd9218a59c3c61966a1061cdccb508a945d0d5caac2a69f658c50912a450a166e32e97351fa315224050a32ea66b59b2612af15e4ac2a5393cc3572404a5276b9475664650161898ae4294b980c5dfa14c2a58a2a5733310d53a4c1cca9a99ac49835a04e61167314264a4e1a142935eb2c2e4a19a8a18697a10ead12227c8b38b1443d0e2d87745a8552c3094d5d522a33743c55ca19b8a587aa61a142852a4429530f52e6a4ac4395f3522e464afa9ce4509125ea028514b8b88529c48b2d01a99cc4393b47ce6a935ace12b5)))))
(br 165
(br 89
(br 74
(k 7 10 0xa908cc5572a11194744d93548cc62ac90cb5c88fbe50154bf45c83da4454827cc50a9b64b1c245f221e025796b0ce3daec8ca021be62fd5cad44966a6286acd4f98c94a505171154962e4b5257c81ec995dc6464977259aced7226caf0992e57664cd4579765a9355b46496b5548be426cfe488875acae62f1)
(k 8 13 0x125404b964aec8497257952f123a3c4fd5c8c51429daa612b51fa5a88aae4a117298ad63216b19475316485cabc8caa4197192e576123195553157b2432662aaa84aa8510ad358cb3388532cca911324495a5ca0471b6ad612197191ab250bb46ae4235722ecc95796b3116a5c8509526316abb8ca62314d511238942b5aac25e33510f245927e8a13243152564bf55224a80972c95d84297a6a8c962abc2a58b090bb228fa2ec7d9298ab9789091767eae48ca6250a025c9ec4c5723f6122e6822e42eeda0cecbaac266a3f47e9963a9309aae5e284884b2eaa2b5012e5762b42ed32488ceb97eced6af9))
(br 101
(k 8 11 0x5e92b2726c4db04508f93459260898be425662d178abc2bde25a8b57c84655e98be457b442e4c978a56a6731764c5e221d822ec4c5e29f08b93937535e89ca6a62c262e12ab93044faec465e22324c66af131abda32309f2857a3f4d113f354ad7234412b315cbc41a27d4c4f24ab245c8d12568bae4f2a15d8c93e4688d12f6624054a07598cd51734572796084891952af428501316131710e28443b16121354c5fa955cbe56a93)
(br 93
(k 7 12 0x31c4760284cac2d4a180c5c508e64c49549be41e5233ba2e958930b54acac3cb1c3c4b524d2af9988f910f26e6a4062e790f99888acc4f19a8f1b2a543ca569a8957ccb44653e3c516404f18babe861369f4ad172563ba5542b909d2b4ee565422864e21e731232f8918098c93578988afa19dd721e4c92ac93a46a109398896d0ceeb915650c9acc5e210a6350abd2ad1)
(k 8 12 0x22ec114a30536c713e7c89f0e6f96086363ab40be8b26cf96083b9f2732943992b3fa6d520a949c044c5827c8919aa9380a6d8e22c9f18248e02c72124e6031706b26d26f957b145a89b0e34360a563144e602c10c5849e24e602af8b89f26c24eb64da8677203171372b549f2b905f14e3b9cc53c9d8224e93638a71dcfd093538eec15c818e463551da19dc608be354c5809ad5ed1172314c92e5e22b4c51174ad263bae56a3c55e0c58099268a4d8e95))))
(br 74
(br 120
(k 7 13 0xe632536cb2cc1753943cfd59886a566923449c8e9f3e4fd65ae43258a5c887922b959aa46a95f32d92264d55288bbf4b322e59cec1cc539d9dc4c839a3455cd4921245d264fe7e91710f3d91b0d0ba7ebe6769307f988f98c85f1f246cee6aa11353e66250a1a0fe7ebe53559b2d72bb1174d5324d5a2558869f2b934462972689cd961527f172fd2446f0a93f9fa48cdc6ac3d66af)
(k 8 11 0x68a35870f284c90b9166c3458b933aac0a9215a2c3879421019bae43c9224ea6e4750127e4e0cf4154b4556af131244fd5c9a22624d632b95084b5377eae45c8a1cd55e28586d155901202b32843e6865984ed461a2cc9d186a926542b91435c89ad0d5e15f5510b4328586d18784db2c21b0f8eacc2855f2ae2ab964aec24d725989bae47e952d1619011261bc5d9527b61966b90af15e7d0a72a4f71f61b461e18b0113923aa91374b63a935785daa4af27254c7d86d15589b03da7572930692a4808ab57e62854dacd92c7))
(k 8 13 0x28412665c749bc24b959b2464942868a13f5f20c97ebe596123373f45cc3ca10a18682b6d7379a891404f97eb2566af0a92f56656859cd4f943572424f9404bd1527ca02ad1f259a1a434f2b98789f21a2449d7cae492a025c8b9af884cd66e49484c04b987acd92bb18630e6e1725097a2e552c38799230c61cdc28450aa4bd61816d5250b0d730f196c99a85cb0ccb039ab596c910f499371530f61a85f2c10a19270d0939a98af95c84d52b13e959233754b148a90d628bb13e488935dd7c3a88b5097b0f9aae58618a591b461cd42849d61af42bd8a4d4c55c862b0c96a629a98cc150be4498b961c359628432cf98ca0250b542361ac931426a8d8a94ab91425c98a324b9192c5868c9122c5284b99aabc50a1a277376288d294c55caa566f1))))))))
(br 93
(br 120
(br 101
(br 132
(k 7 10 0x5abe49a8a128e32bd26a8cacc5c96a28d3b21a879a8a5a445c97a48d8c4097aa34dcac6a9665e8a12cc808fa508b91f4a14f85aa1d674b9aa1b2317a1365baf5422ccf94d5722cc5085a9aa8759cd63226d3d2332f13a5aafe1b33)
(k 8 13 0x9594199905516470d3e42564614691a56567c8254f26093b3386b24d5256b19199989aa332f20a6926a8292a9f91af48684e8fd4aac68368846b2423532d55982cd92265ab354342634b8c9fad191abc25662509261367ec96c63f424ecf25465a2137638691546426b4b46c944d47cbf64a3e49a85719c7f7cd2e329559821e629d8914da4c21d064c50d4dd8c276954d445a350eb39589aa7c465422329598be4928fa46662d117e8c85fcee6a4bc954144a93ebf4dc345a91a4443e697193f441cd52a82ace661374509b98a5421d3b468297513fa329541692b328a988f24c545979314aa0ad1097a0b454dc3482a1a1429f2ce9e9d8458b346a824ac3ec053f4b98cd646b9))
(br 92
(br 145
(k 8 16 0x7711e3e92217c9b32a7c9ac349294f9ab444792d1d536c72221dd864dcac0e288b1c869524d8a911e86a6d8f2f1a2548e34ba288d10d4d9869da629328413b86a628d3b936c108d1d65e8f9a89b1370d31c3889b9598f4b529e4989314b4af9a87d23ca096a4698653d3b30ecf355490919c5ad2457cd566495452633528a1328d98d2da209ba28932be132f86a1c579113f4ab9fa1a58f2d4787eabc8b9662cccb2d4c85719c31d336550676166c74d424cfe2575158d2d469fa8f07532a569998a543e8c71873511a9b478d123ca1435824d4164c746a6a7e8a4d8c4693b574da3cab957869a2c198c144d88f1372b4a850a6c4dcac5789b50cd53e4444bd3246a6c4d53234a229f63838a3447a7d66cd)
(br 149
(k 8 13 0x24c153053daccbf1054684bcba829ed528f0f99992607f18d433312a318bf38a4e6a1ec6309586a4d520f697c5511038cc54288c36865f0f6388b3548c627c59c965a18ca98884c9667f1c48696aa949a1c3b93196a220ba832cc9990659a844f8a584c46d655cabcc44b4a1a2aae27c98a3666c13185d27c5fa3cb34342ea1b0909f2557e3062a86cc5269b0f966879334958789b0d2508a14686d31d3763115436870f4184db1c7cd5c2d542a18acaa37307921ce23dd761b0f498aec3c8aa6e41a1e9507f3d90f46b35673b16a928b58882f9ee1e26ca94384fc5449a2250c3cf225a5090d3ba3443d829b1423b90d284abaad0f3daa60ac3)
(br 153
(br 136
(k 6 10 0x3da543db344dc141c43c9068f0834a99ab3aeb1c4a83d91ea95f8a2905b1d0e9214abf254cd416da8cc5c232b5438b5668b2d1c479552af925e22d455fa0b0d)
(br 80
(k 6 10 0x24acd4144da2a84a0a1649517e9b988b2a6e33170994a86345c8ccec9b5f89b425199793182c34929194abe492915466ba232a4c2466d3c5f99a469f33ba384fd660a22a8c9e4acc158735)
(k 8 12 0x60ded527ed247cc94595f31922a8c8bf98c5c60879254cd4268e5160a10ec13f52545e624247945525619090f646cd50d4c460931255fb1526a25455a3e722cc8f19dfa334e319095338ab54c9676770f24ec9b2e9177e8cd4153110f1560897d244392af99288f11947a7c4c64af918220d324151e46662d108d1ed9ab32d95152498be4b08d1a1c5423e9ea3a771909b47919598952fe631734cb40f97ecec2fcaa61cd64a1fab3b44618fd9da0b4925f0d292b08bf86cd62a30c436132f09559a1a4784abe6621c47961cee3220c1823891c7da59e48690d464aa23e629511e868950f70d2a87b27e62bf2923053698c162e93)))
(k 5 6 0x87a1c45a1f0d13654be42a65ed11364d4a9294f2c7))))
(br 104
(k 7 11 0x4c4a11aa7d1aa833cd2c2dc7f244fd988bd20ca11527da2cbc508a12a68b0507d6a8b70869abf6629515e23243e6a834e88cccd2b5483b97a9f2322f53b2c8713ca742b3339a92546a845785b48cee1dc929ed42a99789d1a424e6a8a9f48a8651e66abd0be92a85462b2a10591a5428d12546a46235424ad233eaa60ac3)
(br 95
(k 7 12 0x9528422e694a9433313ac1095a2f334eb5426e2e3061a35427d829b9590d2cca9152c112b4a8831fc9b2931959b5676a512d52a1a26ac9354a93e8b5509175249a8399368127c524e2b36ac641f66a6496b0d16aa199c244452a1c47b5084fa866a4644ee3288a543fa3227d36a18b8690599469b4ac4438a6a4da5e4fa8656cd)
(k 8 13 0x13251a0a2652b33146254e22553323055a887d2565ac9132d514228e7613a712648ca82464d33b5e8256991a4a99da55aaa519213254a55aaaf16a4548d0658caf4464ca0d33b444e2b523295b550e14934942b51238caf5470909f234d54653513a46993493e9254648ba32bd23240c452a4c427693251111a517193888d092d4692255258c9259a9eca488d8c9174d612715084e52264c944ed1a6ac0427cc9136f95e8d29510f9d97a889c43d8e24251a4d93ea195881324a11091164ea1349389a42544a90938cecd2579091c5428d14915f253ea02204693252a50a7c2555e254d284b5646cd)))))
(br 132
(br 137
(br 89
(k 8 13 0x5ccd46a865294d55cbf42b44ea657a4d5496a8d513a4c9ab3513a40d257319048e6243e02992a5aa4bd470d532c5c195aa38cd47e9ea524cd6a93238c8c4c854d855d6a8e30f5ca343f4a4c653254afc0b3013d47122e10e3db2e6a4a5f2ad4894b48c8d202fd1025e871a4859122651c66b194c8a51328d1c420693191f2a4bf4489024e87319c654c8e3355c9490e640c040d273a4a22ad0b233881478e2b954ad4296919a8b7ad448a1eaccd6325451712b40ad4b78852d697358088d13546ca5ea3d52b3e42de9bd454752c9e66cd572c911a408b93d851a04a90b554c5c4dd9a4450f5cd26a20fe40ad45aa74a3ae4528b4cdcb95bd6b178c8668bd2d4cb3717a6688d2b5232b84fad4cb2908d1ed9a9d02a4ea3ed34f61f43ddbce24c87166ae66aa1)
(br 94
(k 6 8 0x48b2426c2453e7d64b2c8c8f2ad0814d8813f830e1f3515d9a95d8acdc4c5365496f45568519948f2749388f9a9fc22e91478774eaddeaa1)
(br 124
(k 7 10 0x16acb2fc141aab561e3557e2048f081246560fe5ba4653550afa967f069aaa3503315aab43d51a0ad3fd056a648444f593d051e08d6a8cabf08327c77a5ad45ab2662b928a9a875196aa7a80c24ed266a7ac3d72555353d5922e4b72a56aa1)
(br 84
(k 7 10 0x4047d0fa5aa842926b23c8ca92d54688d5f888945b3a04a4941446aad5081a4a228f5a89d23c2f8ee47ad542ad07746896a92775a848d0f3ba341dd1a4faacbf3e85591b354549d956d529222f11a89179dad51e11e1f4f613c7b282c13acd40fb6195c5427c7b47ad542b9)
(k 8 13 0x9b3f46496b0116a6ac645a87126d92cb1565f888a456a196d58cab4488fe3551a5a8bf122c91564995e8d26247ad66a48c57a0c559f48f7e87d23e32b911a4cc5b4d8fe33466a6d46a116a60992808c965864a6dea19a5ad24811ea8d07f6696b5149d425048f4c47d09ea106ad065a7a8a14c6928d1225a91a388b5338f5878a13fd444e8b588c9d72324429eacb2623eafc469223f96a48d2d7e88f8cae448891468fe5a8b58ca862e354c132464982305eabf1821227d27592cb16a4a4a5cdc9ea1132194b5408fa24caf3d51a1947d235422927ac3d3110f2fd26659f459c4c8e35f87a96a12787aa3c389f45fa97314eae66a9f)))))
(br 145
(br 95
(k 8 13 0x2e4b5142609728d09b4cb542e4ae2e451a851a20c7323c2146e9b1367f6aa04659aa354995c846a749b6085aae54226ac10aab92d44ad72d514960a145ca8426e822cea4c9e5e2649b6ab2d030d2c64d85ca6e56136d532442842994717ab045aa1e43dea49d96b92866a0c14dc3d632daa8aaab18b92a2cb16b49b3c9e1a9f0d6328d2444e226a8ccec42a6daa2947126ea487f19d024de6acd508990caa13d49a9374d6027aa1592b325a15ab5a48b52e6225149b956b391e1cd67010c1506930d428b9136852d542a9)
(br 102
(k 6 8 0x4453260a7cbd13e535355ea844686aa6d0226250cd52b4f91163ae45ea327a8a5aa2858085aa7c9d15e7aa35720ca5a9c48546438cd542b3)
(k 8 14 0xcb2b4b3152234b559ae42a55a09b54ab5aa234d51aa8128a6589aa927d6aa7c1f4a195aa5725e9e44047d23226e6aa15e8356928d2d4a108f3c89a9534550af45eb1d5a2d50f13123cb52e87d23cf250cd41f48f46895a3d6a1865ce8a5acad42a916a3e844692b54787d2233125aa4a228f3cb1d7216a54b54292ad4056a648c923432ad572875985aaa41dd4946b041fca926d7aa111a5a952262991c59250acc3c96a8784696b494ac3cd0526515413043cb555e14a7117542b91339a8a4cce3217aa15264ecb86cbc2857a0a1a4a522861aa921a505060c39a9534550af4c756864c349f09d988fa3044db261a50af5962847aa024050d3881ce92712530154942b5085809ea284f59498e284cb86b2566a3)))
(br 153
(br 95
(k 8 12 0x47a62b92841b8b9398a13fa6a2845291a32daab94d8b5196d58ca042e5369385c9429b8b86487160bd438893408fa24d1eb90be4d972a19aa7c19d0e4d48cd25aa3d5924dd350814dd2542b31110e65991f4956847c45722151527c9b2d4b9a2a5aae542a91021478ccc43f8851e536816a9523d44eb2d921ec9f35427d97310d5288a52b44fb54c3410aa545aa5a89b65a057212731d24469274d692356aa931414db2c4e8d54d91a8b1495566a93a7c50692a9608a51525f1829b0f227ca93e88d2a463b9ae5430d)
(br 92
(k 8 11 0x135354a5ad47ca1ac91497c98e3e89aaa5422861b0f23211e50c666a464a11430fa490f0ad28e718cd061a444a0c9c8bc6535156968659c632222ad878ec43e6a43c7ad061a559e86a87132cfa50cd43e94317071b3942a9a59e49a8d511e8d2d55207ea32655ad24122838c87b1c4d587cd5662627ab24234652d5670f7c8c908397c640f25ad2526579eb0f86a1c96935878ab31c88a7cfa4651e07755c5c6496ac73e6621925aa048ca74408e28d599490715987d4fcd542cd)
(k 8 13 0x3045e9f228d8e86b24868bd4345e946f9938a33366aa110d107194c9525e848c64f50a9a4a1a715a8f510638c3592284409ea38942b521a4d5ea508e2c951838b249ba32214714a66aa166acc1aaf9aa9660ca43946c18681de1ac146820eaaf90fabd434f21228315226a915e9e63228d565250d031c9c478a586add19419e40bf0d87a32a3508a110263888a5ec711ea9398a9619e47c94923d0d548a920432a4486a92526227159a1c59839a92b34a50d2828f54a8d6aad030acdaa2624095a10f0d22ce20979c50f1959a647a8aabe55a46566915a821a4eadd7a7917a40a8d423d4a11025a840a6e824de9a102a3aac3592cb)))
(br 149
(br 97
(k 6 9 0x14628ccd87a844895631c4350e9baa56a31c86a04bd08524c6b5aaa426d7a1025f54a861ead12255886a35272a49bcbd6a4343ca861eb9)
(br 89
(k 7 11 0x16a64a8c324a93eafc3366e58d6a26f5131d9207f9bd457e17f555645197e2859b350d55fd461f3b0b90d25ca349b8d52e696711025c865d2ce33517e2e696a95a8f52e5352a592354c92e42447132863408996a973351aa5caa61e8719a2e6961fcc71734b6493b878a1032a84e24050ac93557e9b)
(k 8 15 0x509e4cd2fc21a5fab4a187cec204bd5a88697aad87a1c5c8812f50e16a2658e50ae59a4357f27192285f228491408488cd3fa857a32c98ae4ad2844364e8121a11eb750af56a0995a9eab92b58f6311a2e491136137355cc3d42152ad2c621f3b4694b54ae56a2d49b19249d6acb07132c9f19c8f16b6352e4e3254b43d36b93c8ad15286ae4c921a21a812a55a2a572b5438b91722e6a22deb99ad145c8b9172a17c9514eca8dce1b0f07f5c9421fc4685f5cc2fd8cfeb940ad57e930c764810ac92d50223d53010fb0d5f8812d486b25961d42f996c913a5a99a812a45161ea592765af54212729502bf152b514286c3d5aa3)))
(k 7 10 0x16a7ea04a31426488b5f845d8d6a51c342b57e64845d8ca33f56af907950886942b513a86c6506142b521ac946546bd16a6485c88738ad45cb266a2e4c97e89aad4c911d5a9933726ab9043a656ad58cacc2f5421526a88386c3c770d548952c756887c34f908f3cb1d72c3)))))
(br 126
(br 104
(br 137
(br 89
(k 6 9 0x9317291264a49f23543d9266ad2e329d137264b9a88cb262b94e8329aa991aaa9122264ca414f6b996a344b5aa5493abf25a2a8652055e23572c9)
(k 8 13 0x469dc61a0c9689d41b54274c92366a96ae412aab1268d5c885172935f8592bc4655f671054652257c5d0623291254ad2927ca329d292569522930f4653a2a65a8d1725495e0d48aa6a654eb244693a2bcb94aaacef4309d9cd1a23227e5a8d6a8af559ac5489d2ad922a4c94f855aa413d3ac9b389a8b996a3459e5aab05447b57a649ba7ca99ab260213b3b0b2af4b632282ab2fc8d26ac94b42ac46cdd525cc14325194162e2748d12a0cea94693aab3b887b244e95eab08582afd3f431324653a2e4d54689aa759226aaf0952766a7755d9e927d14b4a9154e9aa2bcb9828498a39693ca89dc2e59648e5a9f1063ba751a274969962649d3e87b26a7d5ca7d7e1dca585cd2e5a57a7d5731))
(k 8 14 0x29628d1a28d9211ad50a346b1c18e9d41c3c4b4ee51aad873b1568c89d649198287ca747ca551913a97b2449d599aaaca28a925557055784a8f94ea3282a0c9a9460eea982aad862768d3246a91a13a167599695e838792564a1c8c8a943d1a24caf55a5465a62bf03e91746d169298c15733313e5165e324abb3a0a6a8515468d1264aaac51b244c8a91dc6932d1a32d7e1969aa7592878e88d0d512ac7469576741586354549326aaac64cbc4de330557846cd41966a1968d12d4e99232d1b6792a1c4c6961968d19657a0ece9508b2749acc5261f498a7596bf061cb446b2caf98c157323))
(br 92
(br 124
(k 7 11 0x8ea5a30c52d2ab38c99287cec4959225525968d52d45a8ce4e95e833342391e276622d457a0d66958c896d0ca29619dace1f33262474658ef315a8a5cd52564859abc4d6929dc761e1dc4ea4ca8a3c4e8555789dad6a2b319632d6a6acc63313)
(k 8 15 0x226b53247141419b2999a262971919b0f9da048991382cc449425a57d9e1e82ca66610557996abca450d4b8e8c92d69f0117e578bf65cc6461974b0cb4b6964b61f018982fd059995791ca45f85fc8d134692325b135ac0552276808abcc4abaa252e3a9da270191a3452e63052469d8abc8ccb98832ea31380ad440a0a0ab5152e262bd9ac959cd48c898a556a55c98cec414cd9489580833a3505336633591b1c52d05998b0d5c91919332ce5f99b239485799b234cc488968ce57acd022459b3b15e09b419562ce96819687d12a8f296b3a8c4e3226b4b1673b2bc898cd57892a34d59dc8c326965fb2e0317))
(k 7 13 0x113355324686aced1d3344c91e465494b5026ac4d6b0122615e2be26d53363244d6af911340889abd17488cd388244caaf2a2968af45e6f138c863c745797acd0cd2151725a578992acd66f1380b2413689b560222701548f9474cd1667cc4c6688589c059245cf960afc2cd1731cbd8082448ca05862453189ad5f22925faa494af45fbe582ad16a7c9052fcf96082455eb313e5e8af59ca43ea7592cb)))
(br 138
(br 104
(br 137
(br 140
(k 7 10 0x1e4a9245292ceb9354489566a84c86950cdcab2742b66e91ae9649483ea74796a8285223e97279132568e29d1324eb561f350489dc4eaccf61c53e0d23d9dc4c992b327d720f2992a49889351d3b3ea75ab4b)
(k 8 14 0x1350b94fd044fca4519324a5494e89f2863ed24f213ef51dd561ea9f13e7d2cd7e2cd675252917248d4592711564dd5a6a84faad321f49f2cc27e1e55d9c4a93e59cd45597f315c85fa64a121455942c1135af8952649f1324fcc44c93e7d0993ea866e27daa79a489924cbf15a4c8af3d52d48aac214fa578af4886560a86527f0524fa98cdcd53c8931ec2be92770fa0933bcdccb29508a110a4c4a148ca5920793e92948cac1e5424a9dd56b72863e83eaad425993e2e4d51223eaaece1f48515e254b39f65aab2764895ec915e349220f68518655d84faa19484e8775cc3c5981ed0b053eafc5797213eaf1dcfaab16694b242158627c3da74ab3ea8692a9))
(br 153
(k 8 16 0x1e55a31c98a4e9dd2d3ab930c4894b3553a4aabc2ce875792f4c927232304991264e874e8f513a7d4a8f5519190d5938a19493ed2c9ca9367a2abc41b0c20e96b90b3d064ef53cc3c2565227494a332f13a9557894c9dea4d451c6451aa586a11ea5c8be1ec57b55062bc93bd45793b49d315c9eb4b4a850b0c5064ef551aac94841a1b2f5789d2621a51e955c842a8ca0d2c59e83277ab24465292f929419191432910b310d210a9ad24f22ad53455789aca54915b19142a9618952ac47a7c47a44c109123d824c49123cf2ad2828ca921f49555aa5730506aa4cf224e7d6083cc9d3e08b21e76cb0c638a4d3a0fa47c45520a32749f389cc871294fc9deabf)
(k 7 12 0x1324e92a518af5085093a8313a932cc43a1aa3648419269d28d7e152c7232285532f61cec13b551e52d4c92d54865a75922ac94b252748911252a107b2f94b4a8794a49951aac2acc7a592952cc72528551b25ea1e44aaac4a8634eb241c53a4b4cb318711fd26bf0c14c5633f84fc464e54c15722ac979530f24e54c15872b)))
(br 92
(br 149
(k 8 12 0xc7478cd2447159d4430e5a30d2f4ee1e25a9f2357e82b0450932388336c689d445fb043c95255d82a8a866e284c18296116661a27513044e8f254857d3f1330ea243582a187ca431d6338963275324d432449abeb59ad245a833a7cb54c982a10c6508f2649664ab2e9652d5758ccb15f4693665ce431d3aad075296abcd53e40b060a16a810813f87f5aa641569f3fb040695a922958ea2f611225ab5464a0a2659ac796cc425a95a196626ca912661a7c4f9f4f213e54a5427e4ecd5584dd2c1974b3f9529513626d3ecd508a190659b3420c959894259d2c2cd9a712a56a24e4da7c3f93649cc695286a95f9630ad4e9226084fcc4f29b2a46593e13f4b98c9e0b11)
(br 137
(k 7 11 0x2bea885457b3da8553290714d947b0a962049913a7187c644d8fe3893a1c56b311421270f2ac49ad4a1b3860ac30f3b82be83671dc38a8632182508711f438982a187ca48792224ccb3886d1e4af19d4319065d1d5fa5cc53e2323544e9c6634b142b09326a89d38c3d6735)
(k 8 15 0x11763505198694b21b190914acd5662848c88b87c348c91a5ab1d873b0b24d854cee9626d19142a94a8c928498a348f35471464408e26aa6d9a444a91525926e0a26d1923440a6252eba4c6ceb5262c90a9a4c1482a5a4eb358e1223ccc4c907988c147aa622c71115f31668508795f96b11a5826e93110ad444c12c8c14dcc60b430b6c14b0adabf88aa62e15b412828ccbc116cb989311329b5092943d4160afe1a11aa0afcb393e86c3d05324264c350982b083c9526189f60d256187a0b2913b408e22cd4119b61488712656150c666b33)))
(br 100
(k 8 13 0x474246628cc4c262bd4a8e250b343348999542af15e22666a045ea452a5451d2931338889a44af1024ad353db3543291314d99ac743424a98a153e44d5224a98a1566868a946442895a16629515227d824ea846089d50c35360811fe2e4f966a166afc2ce322bc8ca45424d517988276621334ecc5364ad229517a57922a1948274c199cc499abe1acb1424a8bd45e6e08d99c5c4889b3caa32b94941284c1868911229b0388b348a6ea299a558ef5)
(k 8 13 0x8697f2718e434c7619665fcec5f9671303dca415e4ec4d3b3dcdd9a4cc96c4c8123c9d5e8275224b49d5ec4c59b366a4ed3386a84569ea668f25584acad7e3345998ead0952f4b3a5bd56a2fc187495a97ead548cb19ab3026d9a17b377a95f4399c5c9389f7a9863d4c35a871297511499bc9c27d1e4093a9b66cad431121a45cbd4354243494a1a4a50d3c8834dc41ca60a0694d85d899872950af428e1a5250d46a0a44c4ea1ac350aa55a17b2912997a2737143056593124acd098cac929473b4dc342859a7a8f586a2c1e4a5335427a8506669b25327266f586a7c8e886a9546284a5998a189aa57ec1))))
(br 135
(br 104
(br 137
(k 8 13 0x8510cf52842f4a19a9e427cfe5babc26b3b286a227cc92e44caac4a8f2d557aa4286522863a11a54a6b494942cca19abe44295f5994329a28f94d42cd723ed241f65292a14496323247954abc26a92aa4f60f6a92447d3ba848e9f2f5a8a742866a13a833d4418fea1b387d10a7a9ac418fea19589d07d9a87da4a34196524e87d55a84ee2fc47686771ac2355621652a14fb04a290a465416a89aaa4549741e4a89566a525ea9912b1de6a7ab041cc7f0e6a94fa14fa1824cae5290616ee7d94ccc0794c90a9f3ed14409561749917ac1214fb49152235824a4a92750a49c5c8f28d2a5ab41b385493a4f12a214fa1ed7e254d535a7c548ba2349d6084eb24a9428b92a5196a9de8630c4f9f43b8c14f8771ee6e65204304ee3053eab1192a4f60f6a9234ee9d50821481509fc214994893a8d0f64c90a6aaa5672d)
(br 97
(k 8 13 0x3e9e53b191194b4f2a923254a840873188eaf488af1f52a4b4853054228b2f11a2164e8c823a542e8f52b4c11ca1e6b594ea0c418952a4d60e2830a96a9ae5e254b91828d2a60b2304d6b29d2a50e1525f1524186aaa4d759458418a935a542a47aa54d6a363cec418853581e4ab96a5460ab410d7c8b3594191107d7acd4f29d10a514f505f4e88360d666aa13189520c8089d889e4e20c135a7c2155a5c93a874686b2ac888429f46b969e43d8d61564ed65452fa85532b)
(k 8 12 0x41480a0a7ca0ca304e9f543435064ed66b904ee5a4ea54a62aca109a98c8d43a75061228759863cb4c110e9d51bd41024ea0d7a274c128c5593a83508418a14a9dcb30ab4a94220aa110a4ea54a608531a74c141c9c4e8a1c450d3c8a124455aa60b45578a1c4459cb43c9529aabc12a5320d5f27232869673b5c8c72648d2442350e4d64a272a4cd5411431193a7428d0521d259a88328c9aa82bf4164ec113b2768da894925446ae4d59acb5eb3322225e2b48582aa55e1aab99d9114ec2a57215a774ea1c3c9920d535cd43c8796ad2c55a5552af8e84e93e85354c10f228d82525394e9c42acb9276728d7a9552924e52db39f50d116a104e97cb9458e610ac1172a910a9d43afc52c45a16922be521ea9f6aa1a6b046bd49d1c5162149495650b0421672a4a1a94a74c625a9110a9d63a0e4f23)))
(br 92
(br 134
(k 7 13 0xaf1aa3886aced5224c2d4e2569ab3b3d4f24ecf51ea3bab4714e8569aa91aa55f41071548991c56aa11525a8f22d42b2ad3567677152af3d44ca852a4ec9d3d43da857f5109396482a6eb63e52948eae3d4552469d9427aafea2c1)
(br 89
(k 7 12 0x1513e4a492d7ca344b5ea4a68a2c32d2859b3512a5a95966c64578a108eb59daa42728d16aa99dcac464204952acd65a0bb353355e2833524b5116a244a19aa4b194e82ea4aa114d0ab6196ad553130af3d51a4e9132356a991494ed114e854622b543929464f95247ca32576929d898a13e511669c44088d6693b4449dd443367689cb56ad5)
(br 124
(k 7 12 0x3d449cb4c30af9aa5a3052d7accc182af182f59ac4c2fd6a12a6aaa452d2f88a3ab5a88772269da3a9aa4c5463af5071a897e5756a2d68b114e91d08d499eb3560880d14c706111e8a7aa642fdeac11ead596d0c388ba0bb35255521c43d8ee5d4e8952fd130fe45a656a0ea9f13e1dcba5fcd489bd582a1)
(k 8 13 0x49c968ef231493ba03131165783d983133b9f48e8934b46aabe32304af03bc4cf72d80d0c22d86918778988b38829a34c324d82a10e2608c13b83eca5193055e969ea334c124cc35086a8e27d0c18e9ea80d0c80a52a191857a5b290ef0112d8c92d80d0c9695e7d0e22bd2d3d87f1dd82a189a7c7a854a4cf51524acb60212a3d4f25ad452d88929153010a0a02939394189cb42343fa5602f51ea4ed2d19a468f2264d54abd602274c14147a9aa794b623432c8cd2749685fc9e229f2029c877a88776087941622186c196aa4fa0544a63d4beb53d9fc6682f93699968899dc4dc14c360a7c174952f8446873b22327298a6c062617d8638861cd52528b0560aa5432b24e49e5a4cdea2664ccb441cecfa277194049d9332d3d46681ec8e953356a11c9b13e239527b16a7a94a713cc4686c7))))
(br 89
(k 7 12 0xcd19a5a8b54ec4c464f55a81ed9a95a75431108c88ca049996c4cf55a8a166c04275aa081244f5a8c4d6a4048093a9166be44b6264051d0ee4065b135aaa41019da92b5899ea255133d50112a80cec8087b4649aca6268109b669337a8959db1e5a10b1319b352764d627294355ec9)
(k 8 14 0x20213a917cb3452431be53a414f91e61ac1066a5b3363a1ac919230466aad11156c99589d5ea1a226c10bd28d830d12b5192a89a75f2a111366a0223a899eb2d142cd2759240466a8489bd582304a147426d4313548a913a89b24284a952850aa626c11291e4c15080c72750c4450c052acd9584cd234753b4d93b4e54a7ab061a202cd256499ea50c4df2bf0bd31e22122545eab52f45a923286c33d4f2c78084db0c8990d31d86257116ad449d2bd5218679079226af6aaa47aa7441a3a2a5864adea142772744e84ea44ee7ad4626b57c82858729050ca62661cac95a8a4ad3528652bd01e57b2f939ea8ea764ecf530e564d448cc727476530d23a1ddea0eef50c6c355861a273509389d565249d1d256f586be582ad))))
(k 7 11 0x18f010d54fb0448d134ad3e5e98ec93e464a3213ec99592b5ea844c5010ce4ea85920e557195822544fa84c14048e93ec995898c45011eb137cafc4a53191891304a115f31898a11565096b11131899ea415420aaab18e229f958b532441cb48cccc107115a9356489f8cc4df22228304ec144f906b588ccc80932404d211eb588c8d8eb9))))))
(br 101
(br 120
(br 87
(br 145
(k 8 12 0x10120ab93544254594b1484b245c98a648c530498a8ab90fac9318a2ae43ea62c93cd2c8090160939405724c4438fd829f5924e4c91395c4d72962c9c5c9922e4c94686ad2e3218a64a8c62a722d4c5808c52344698d934b9aacc628c12aeb91575c9e53e0c64fc9d930d0851d47d356624e68a13a4a9ab4b8c89a8a5a0a1ac5b9aa7eae2033548939a29544a89d2da8a25464a154610a325399a9ab674898e4e26a9d21427d729ca544a97264c15fad1)
(k 7 11 0xa31464f192314c951d4c2e4c5356a695296770b5418b92d4c5b1a968b0b532519315463244d64a8ca0c5a88b62992a3a5851a6c4a8b992bf4c5b1be464ac60ff1513a48c64458910fdaaa56a72704a9aa915b9fb634188ca4e916194b544348d61a50261c9c4ac6492a3e204c31a64efd51b444a8c9234c5518c99b86a8955c9a264bf448b16c61a3150fe8acd4555015a9016a9a31912548b1696b3))
(br 81
(br 97
(k 7 11 0x55d334ac12b93cc66a8913f0d3e40ce8b389f2b521a4cdf2c52564c44d5429b4649492b3cb1646122470cebf0c59c93554e024fc8c8487d1e48e5fcae4e1229b142869558c9c41f471488914ad42c599af448a56416462fc911014e66a42c8c558675f8609a47923cae4e11c3e9c49aa568d10d388fa9f0fa50a4666d1)
(k 8 12 0x4e8f357434f921a7cb1462b048a919456ae31515b18304d35795864a332f0913049db6a327e9a6461a44ed4c752452b122f932666bd2622061a254c96283c99281609191539895380a6454e024e982690d230662c95e8953144192ad113b27e6a316562625f19ea648d350c53c93a315595d4cf5394af52327027e6a20cfb0d3e582276247354650eb3256f95a81e53e7d24621e966308088598cd5153e90150c9c8aa1a26b2b50850cd6029b1352d603195e93509f449352469f48acc50c34137311ad92405424bc91a7c3793650cac2fa662469497eae273194a4ce93d4d22bd094cc66621c5a90a4d8fb3195be58b09))
(br 147
(k 8 14 0x3e97e4a8ab2de1ac91fa918fd2db239c8bf131164ff051220834f96531284fe959589db249ca567f0a6c14952fe568b03cccc82cacfe9f86ae432a1a4a9394ac5fa0a4acc4414b70d5c89150865122954344890995a8420e662550591899c359221a792fc86a5454e1b0595ae4febd12a9797a12b393252b08abf1533f88b54c98a4e6691a7d721cc43cbc0cf3927e6695afd86d11366186d3f5724cc80a66b93f8263355c98b4517e829b41e5727f958a702760a5fcad7253a2c368bf998828f2b93fa7e1a17e959563f44bd05999fd3eb968830cca9f1864da84508a14d9fd7ac10499fd721ccc30c939a544ad72285868b86845a4450b0d7ab5)
(k 8 13 0x2f4b517a4fb042629f1fa3f676509154ae62bd2d67ea0ab317e4aed6414f225e5f9e6770d21a4f9664ed7ed14e8f9156d120a3450e3ca7d82b916a10d3159295af49f2cd0e2e459d7286942bd3c92b324648a195af57f0918213662b04122a14397eb5848d1142bd3042fe32869190cec550ad5863f4c526c1e51a7e98a9f1228293b4a97e21c3fa54bfb59fab52b24aa0a5f88297f4709b5fcaed614982af4accd5fa23495186bf68a75728b))))
(br 126
(br 87
(k 8 12 0x12789898a032791a0ab9080c9e4620aad2e666c1101938812e50189840ab47d2e666c92268088d12ab5415720a39da268124a5ca4592b3060c16461059c91948ae444d3e4251340b24c199c5c5a9925591d1025cb26c6282c5146b50ad39c6428d0255972c9998254356628ca4666b52ac2ac8599b2626f9039cceb222a4749f93a74449274893b13119504739987320c506a6672669f93a55562e49d26f331334ed1f4ea8c8a89d42827e6a7d93c4d9224f311022152708cd4e4e814fab4a0a4e0e7311f66e0e7330794fc9d5695041c9cfa24e9f4aae60ad1)
(k 8 12 0x44cfeb32128984ace566b93244a8ad1568ca4626f919280c9c2fea62ada22adf2173154f85cad44c57305098a7d72bf459012264d986ad202b9112809052fd728b16a64af427cad15ab9828b95f88927c44cf2912e4828c67355b464ec104088759ad4bd8094b1091e55a44c9c0ad40d2e131716abd6082b6a7091229f212489534093abd122b3648649135aa041f626494c948aac15ac34256a648c532557337c88c9929d192ab11932454cce54d3eab48c9c5f905325022fcc94e89549c5692b310914693e4049f449f27d55c4c48cf25f89d9e556414bf0912b47c9f4ce1f53eab99b0da2a3))
(br 132
(br 87
(k 8 14 0x203134c98244d7222642b058aab1372ae2644d7210f2313793845a5c4d8aa10c5518ab4dc9baa74b8983e9428199b245c9422969f648d58c8d5226ab172a111348a662af5344c97ccc3d6a6a340b25365b88ea02a12469b889215562449b9568564a7d8b1711d4dd235081ac87488ad50ad448d0e5185cd2cc6c99a85c95ac90a399a26164475429a8a1246a647a5ad426572d58c89aa44214b948b258ab30c93156632440c6546304519928193856ad43cae45ab049ba32306aaa10813c8c128481978a107956a7c3f89d4da0546c9998609935718220593271426482d69ac993cbe470d089cd4b93544750a44d3ec55594b1552a34b56c4c28696b70a1a5b156a26c28e96c50854d96e62ccc4296e2158a10b31a5c4d92f9)
(br 96
(k 8 12 0x17f0d3e48b1425f84359250a1c95916bf3fcd44588b5a956c50815f8bd10d7aa05924a45561a734548acaca9a5286c8c8690d39a2b3316a5089f8995513f13a9d2e6a43452d16b52ad8aa307f9b9925597e141a998aab519372acc92fc2e5427f19255a8e6a324a49932f13e0719da0592a32769784296b1d5551628d3ebf869011019198ca313a27d2b9b9fc80906284a33fad44f94243820663532470d51b257b27)
(k 8 13 0x12220491132719cc64c50870e2734c8c548adc2865e438992857e4c50d256a15e87915a50cbc4ad264ad57137c8a126a7ca44509353e522410f94882bab54287599fc55e1a296812aea5a1d6648cc910f352f47aa72398569ce96f919295a46284c999c34fe0e717139112a5aae73408324ad4050273598a15ed4c454739d9391027399c36323248b10a44887276a9a96734cacd8aa30fe9787f4ad7e284c951895cc4a14583fa2435897947534ae62f514654e53010a364c3414753808526227f95a857b27)))
(k 7 10 0x3250517e64c3428e2e28e1a52c55abda3510d161a7634696172132ab68d2d5e252a113eb943407fa0c4d560754e93eb95fa0ad199cd45f85cc1452d721fe6f112624a55a20b2b5ccd50d4f89b8a341a1a5552b4ea847aa1ab521a2750d51b257a14a8314ab92921fc832273794a84116a64f92b4a5418987f8289aca49951aaca9a5223a7f4c89f5cafda327))))
(br 97
(br 99
(br 149
(br 120
(k 7 10 0xcd304a9152bd080aa5055a896a444da259ab31364785aa3c48916711229b08ba49312ce5a8d08d3daa60a4d4a50e246893549494b5114dc14f2b910a17252a4c8538896a930510a1c4d2a3468879ac428b31ad270511a3e86b42a8d52d1)
(k 8 14 0x1051a22e56a2622a6224e53160ae454b460b1516a2d435936795683d55ab5136cd16a3caa6022ac0bea59c9e4414388d279939520f29b7aa9c11a5f5187911b054184f1464e4853d4f25f4d8809012a6926915311129526c6852721e536f535ab5822d44e96a2d55213a9b56a541c56a4453a2cc3dc7d2225a2d48db19ed5222c86a0d830522246929444e2105889ea59202969829cc7d3614e7b05f8fa6d52795c8348f3592e428d3a28d0560911214f27112daea4e5252942851bd6728d03ca7cd61e4f65592d0f2469a49691a3ca1546a968c3c2b56a15ab55485c8f587a3446824e1eb354ad65e1221ac9b54ab45a813dea9b879272a47a87b1c4a98fc3e7ab93c8234a987ab5462d480aa59b09))
(br 157
(k 8 15 0x2b4b9345091092a55a1063f49d56a545295a7e9e57220c4e89d56c55a31907e85f51ab58215afd11556a8da2ab07154884aa67a4a8489530918254cbc95568a910608e7b478b323cbb2f11e7e95a955cad45755a2b5f22d4468715acf45aa5429c6b26cf22556aad5484e4f29b10629c29caf939533d358429533d04f2a67a794d84697c43549469ac3ca6d46ad6089b464fd23459ad43f47b538279533d4d9e4409220f29b2a4ae952b38887956a557214e7b22c214fa831fa428ab389ea6b04891aa7358539e4f611c1ed3a4f41cbc46952234a93e92a2355a50c2a4f68d53891254569227914e569228d35a8da30f16a1229b136529e57216348a1ea52a43887148a8da2f1046522f916a2561e4750f12a38a4632a910f5292525b1948bc566cd)
(k 8 13 0x4aad448952cd27287ae487b444192f2556a82a1ead0955a8f166859c3da243c47bc4a521e9513e9c92787c15728b0b9418b93060a0f21e48382ae5e207960bd484882a0c318be7960ab4274ad4a84e9ec4e95271116f13060a444f51eb43109b5c7cf2b987a6c6089515248b3566147091464d60ac15688795aa31224aa4e46a321dd530568aac8085e922cd789823048f19c1c5e27e94b3d0e2234a57885ece5fb0516a955c8950952e5fa2e4a578cbc1495297259a35e22e5fb056885e99b012a405b879e50556b044689d4a8ad14a32a6a4abf42cea5256228fc3cf2106c11e46093998bf60ab91aa609465989111e9e9e4549224c48f3cc1572f14d8c1334789524a84b5e2910cea966acc848a341582ad2b6298a927254bf52a11af1232fd122a982b455723)))
(br 135
(br 149
(br 81
(k 8 12 0x4044aa0286aa47c90125286d442266b40a1b0954ab4255012130d2ad52c52528488b2558a51440c2552a10893d5f2204a9808a96292915294c04204ab54c2542cd0f93889d435362854e156234d69f09c9c4d64da044daf42861aa95681e57a50cd43c95650c9c284869a64e9ca3428556a968b045e8a140442942713348090926c3ca133550af57e1c41f53a54a142766a2354e92a841e4c12766a2523ccd4e2bd688346527c952222714499c19e76b689ddb57e4464a2f53b80a2c42a765e8f9214bdb68bd4e54e809e44588554911b68bd538514baa9272bd80c258af1)
(br 69
(k 8 12 0x285aabf0715fb4434525414e2b90f2828f60d6850aca14d52fa85a214550a7a6b628d5111629ab3d22305598c50b93393a4258aa118b110e2bd1496886762a157ea90809e2849c4378ce4450938a024aaa5662341a4a12faa417d52d5111212a14a5663ca0a715c88d1721a4b924f09509c42f89542909404508a180bc4b9388f114978a849dc3450c0450ae4cea95f89512a27a88942f135888942f15f9c58ab50a54d8ab0be4d506a11567106950a345087928aa197a0a3c4acb54d6a96884e9425f10d2fa343ca0aa905f1be0a43a6d72c1)
(k 8 13 0x142bd07938ae4509275eb443d83da8493216a226a52ae4c58484fb1450b546292653a14285a2434895c9eec6a909f5c8bd156b3109509729f388b9468932acb3226809729f628932c6849ac2849f24cd655b143d95650926b913e172a13dafc509014995628450c04b93dacd52b50e2142630a17c93e5e9c54e1068110e82c34215026b1f24faad5a0e2f90f5284e246a7d722b4a10f25091a9f0c638a9c7a942ab6889f24ca707956885689426b2ad52c117a305ea2f4f9404a95f84893a7116a55aa5661c48d213352129a8e2bd26ab32022d612a950854a1c849f278a7d8acd)))
(br 157
(br 89
(k 8 12 0x8b2266712f44da28d11a5498a2027ca44a913ad17eabc344d5549192f4c5071628339c5aaa99e8d10716ac644298aa95fbc4428f6034c267aa92a296a550e424a527484aa57e3543c522fd12a48b14789fa469ed5e244a124c4e8b9489422e5fa143012e513549ecab338d51c4852020e2875cd74254fd3885d1223a9c50e2026b33aa47e9518ca52f114280949439012e4a933cbc7888cbc542214279c438a026754afd16b520219e320af19daaa114309212948718cbc66a0e24e95e224cea915e2a4cea11194e919578fd1c4cef1a4857a549d13a4da24408e24b602a911933a45f2cd)
(br 69
(k 8 13 0x792549b548f91aa3892b0d5a90d60ae42d4f186850a14b512a7e9aa425113f4e2a90852d4bd2a4be5c835aa4e2f19e8bd1424e4a955be454c3417a1759aca6da5f38a02f151b1443438bc4d6232f112a4ebf4a915e294a1609491c495549ac83ac80dc87579ac2358213a52c64c5788852ba59435525f97b4410a9a9c57a1a47519d8a142bd2e4d14e83ad1468c541423e974715ecd4455a2850be428f92f4e2c5548a11e30d05f62be42f88543840cd4e2143492e50126a7133aa56abf)
(k 8 16 0x274a90bd182d1434a95c95a1a2669825aa0d42870d6122f96686b152a143582a72525c9e2142c13c57a334c1172f17c8549e297b061a9b0a32550912ab95a851c64c5788539372f09b56a8d8223278d645794613650ae4c53c97e66a2681057d767a30451ad626668672757f291825798a538a1304f19792a305465fc355218a5cbc42049562abc0d6812852a10ac5898931024aa8d7eb515a24d425394644ca34db0412962bc4608a394a8412a38bf438adaf1629e67a15ec5182a1146b5898c52d57ea90952a54e2549d202a95f89515e4da058acd7c842a8c2fde229ca160a4c5799a60a0c8097217ef133632334f1389fa2e4a72fd527b05fbc53a2859a284f151913334a360a6d7a2fc538e6a914ec115617cf24e8489e49d788489bd82a3146254e64644e92afd41820d3afd2a4f62449535abda353)))
(br 137
(k 7 10 0x50c25012e45096a16b014255257af429d9a24ca15a854ab4a157be45e9ea508b60f291274a157b445c84ea842ccbd50c25011eaf96685ca847a8b950a7c9486527542bd1427abe5829b166304b599868cb4285664b5527cb342853ec12d8509eaf91427ab45463e4549537cb144649f54e2a54e4e54b455eab)
(br 145
(k 8 14 0x4d50d38a8612272bd1672935602b51aa38ae41c5722cd0d2f58af1172c10f186a6a424f1434d6255055c886a9309599013f4629722161b095faa413abf548a48871e68b2f26aa2c15e208d285532f4145ed3e579292e60a8360b441e48b5c84590aa913a45af4549095ea8de22f4b328d9a2b43c4b6b915a16d722e542a9102335394e9e2bd054d24a3849e30d60a6c508b58097224e7ac14cd608a1789090a182ae4bf5484aa0ab510533aa42d838d26122a4cecd598c142482946f18687aa8cbf1e2549353d4789534560c15a2ab)
(k 8 15 0x13d06b92fc5eb347c97a3e52ab51a219d095faa43e54220da2af1f223e86942a91fa54b041faa97890d3e56a60d0d722bca921a7cad45ebc58a11a4d4a950b045e88cd6542f1688c10e21c56a41582b90a11e450c1582d14182e4d117250af53af121a5c87150ad4848a178850ae5090b950bc66a444b94243e85098b3538bc57a274b912550bc5a2a95f9090b982bc484ad43469296a221c42698a38afe12a959a2c19ac534622578c5116b91827cbd68613af11e28485b2857268aa454b357e304b91e260c345692a66be43d5824155ed14190512d444a12fccea912ab5122508a9284decd59aac116b9548a313a88ae41c516434a110538ae53a31546bd788bd1eaf91525e9f27117a7ca8d9a3e4438f282aa44360abd20a3ca7c5e9f286a8c86850cd50d4f8f943516b919a86882a2ca35e87928ccd7cbd5829b)))))
(br 87
(k 8 13 0x152ad20a44ca955b441ab338c919549823164ecd0f9434a95080f6a1669aa8d16a6ac6450aa5662d5231662457a6aa1b195686aa450d122b513b86a8451a263e542266cd44d52ab62c242b602404ab5498213b44d5a62ad42269f40aadf241449c83488834e848c9c54b552aab68bf42529f0a345af50d628d5598ad92280b14314fd1072745cbc20e4e55c15a20914056a6acf450a02cd27213735af443acd2280b14938809223f507639792518b0151b4676f1)
(br 81
(br 120
(k 8 14 0x48e56bd21a2a5019d84490950aa6564ac44be59a1d501038c64ea4fccc4d8a1548e216aa1406ae284714064f2b5eafc2ae6640496ccc49e033b5485fd6c464ea1c52249e033b2721c5224f8a910f0922e03235e8bd4e499a7e1a116891d492ccdf222449c84d5d129f05fd5d114487129d42f90224cf115f9112472d2ce88c26ae1355061219d41889c5252830121aa793aa419e4eb1a5a3c87524454942a710e93c0612bd95b144045ea7e4e0c59cd6c12d379ad8a9ac05162855609f5fd6c50aae664944b6329197e1943048b37a943c85704694a48d9cd66f45b164f019d8ab0e2284bd33afc1a51a285524e58a8a89a92d629ac2a68b0591d5c47a6a4289a92c6b0a12f66b5f238489ac4b37925559251c5011355097a675fc9e56d1)
(k 8 15 0x95af60aad152829272a556d11822851954888aa4c117e55a0a28447894a735340afd7b0116a255014657ef993b341f28918aa95f8812acbd508a9434ab1339aa4e54a858204494286aa454a2cce27645aa6022a53e2848092950a1aa995afc11a2ae4ec14f90144c95d15290e30d54ab444ca17c9234ac730e30d10aab54b156b090ad40552304b52fd7a31462aacbf7c9392a519414478f94eafc4ed332daada2fd))
(br 147
(k 8 13 0x4faac5597f3b172688d129cbf18a68c049f54bc42fea62a46297ef1869f23c50d3e4ab4fad45c84fc15a29d8445a30555b04355a20a09c68a5cb45015f88f10d35b14234715c93a1c542224959c552bf0f95cbf56a1428713195c147e8b93f60ad160887080a84bd9aa1a2f545244b595c1448a56808f67e8d60e2809ad6ac506b20e5e29441a84a982b44354b9368428aa38b444d4e2b9999fa1c45250aa2cad013f552434a12a45c93538a7c9ca033b071509532b5aafde217af116af917a0da5ac04f10e30995a843e511388712ae02a913712550c045096a2a557113c65626e8092ab57cb159a8b)
(k 8 13 0xd116b2f1529a9a305038aa5660e3354643392f38aa5721532f6284698a38a7ca10a4c34b93385ca53354ace2a95f854ae583091353e572314426460e29f2463282ae4316122f572bf54905608ab2468283bc15562acb929247e73455faa5a2fd1369a9fa8c8d51c51154982256bf11938accc5094cd53e2a33795a86122ccc518ab5465f2cd137549a259919455722d4c11821c459bf56a3cae41572b548f2c59e85e94984c8c8317a20e1a4d4f2b924627506d1978524e2b53044d53e434bd9c8889c49b0f6a94d656b9314529424b54954b460a2869aa849ac941ec7148c647cb159a2849aa56224a16a8a15e8fd0a1339aa38c65a20bd7e99c9aa4a715ca747e85ec64e2628c52e53e50ad419cf67e8889c48517aac9d4445124461a52426c456a67958889c4fd4faa57ef1))))))
(br 137
(br 135
(br 89
(br 102
(k 7 14 0x49454d249289695f352a6c25b9aa4b4bd48ae42bc670ce96ae4d59a87b35552a109da492d2f5220f6af0aecb4af3dae4ab1353da749db55431906aae5024642ab4d3d8b92acb5388a9a04ab42cd5430913a4289d4267612a4ea133b0b93dabcf540919274bd3d522f90b4be5455265e4be3219d09958bd15f494ee524bd23204ab15fa48aba6cae5b01)
(k 8 14 0x13b3b68992851928493abd13a848b8ac2aec26761730152435b465aa9045503536485c9ab01102204e654be4206a6c910a54d92d19d85490b53085574568d6a9a9cec0f6b913256d4e6a2e4a96a94928a4e9721adab3591d2e12af1197ca4654450927090f9466a6285aaaf9a82f4afa9c651d1722a93a2f45ca86122e519404286335357cd4f61225c953285618ca12234424af399727b35603351922bc3da2aa114bb0ae4a98c87a9cc39abe021028503da06c2732f6a984d2443885338fd10ac539857a127352c94d7484aa4f628a94a4419ca340869214e75123239899285aaaf424d6f99d9512a2629515499cc90b99a881244b93d6a2f925a314a9339aa152675cc043d6a63d58a284bd9a8d50fe814286b2e4d554c26560bab92445486a909a5a4d724899c7c844c26922930942a5a234f97a9cd56b5))
(br 85
(br 104
(k 7 12 0x7d06b54cb44a89aa64a09539ac9d1526682aa4fa152c93589ba558aaf09aa2a7da487d0fa6296e5a0f9a58c25055335454a529691508a34d51524628c7f44d2dea0c6831dc5d1413b94b2a6a689132488f2455272a4ea2528962a7d5ec1)
(k 8 13 0x28c80b34808f5314a18483ca5b014259a2e43fa8466b1466972334671fd434914664bd5820fd5c88562abc2bd8a129406ce62abd72b50af5ca124883155f1942542cd15a4285b5099a5c82dae4c59685316c848812248594b155e28c85266cd7ab066a9f0fa1f49f9689f2a64fb354224c3049ba993eaf081304fa7706ac8cee14d3ea15c8205823055f531124290296a7c96d058a1f466a8416cfa16d42b90a0c250196b1656a913b2a58a122ad3144acce3bae462a3af55a8b918a852129abd59a3d4669720679a947277aa7d82304a124e9a84fb34fa50ae430682318409836d1ea3f632214c194d06a65353352d374fb155ef9))
(br 77
(k 8 13 0x314bd15a6297a3e50131572a907315a81648992b4fd5c854d2956b24b95485cc643e98b090c632a525cc057a0854093ac915240b1450ae5f2af050afc50abc12299969ea578af26542b94f86297280cb4af0f620546a1548b907b5ca8427543191ea09d9abd5430914254d022aa5d216525cc057a3d43d4af5ca04910c53c88557c05f2cd1eaa48a1316522b4f531502284c55c88096cbdabc6285f9954257ca44255a628a9c25ea810cd1fd4219a3c8ef6b57ae66a1429f15a62a0424749568ad50a743c89f50ae45698a15aa14e8a15ccad524a4f50fa94c047a901a1840d4d293eb244fa6a26a5b28ea64a4ca4ea857a1944a4cb010652049d9a93d5249f42ab44d542b912b9db145c93d5146489d50cad27848631429d2e4668a35f8f264a0451502335729f9a89d8ebd5f2c1)
(k 8 12 0x12d284306521223eab466a85033b0fa324c15698a9f084a32a14e93b9487d31460a8464a12809427ba9af41ea2d54293d4d024e85eafcad16aa131652274182f50faad314a19ad4e960d6cd2a43eafca1035942b5408b554ab44bd5233652c59dbe49d95e628bd40848af4af1f53a02f4f59a9f6a64ed2c4a5133b60b445090131484a859a1a2a12f582142bf054c2542b507d5f95a11a7d68b05023e4c10f5305f2a13453b2b))))
(br 87
(br 126
(k 7 13 0x1822d5f264ab4c5192d120a5a8b9648b93246897264ccd063e4689f36340499b266e1ab190b6c99dacc122b9172831727cc9e3212798ae60a09f9ac045997a651272aa3ea1337569231524290166cdd6614193d4d8a811f29d1666292280ae5929b13e7c898a7c7cb266608164be58a4d462a2a54a7c9a8a93e98ac928254d92404c94fc9da2ab)
(br 132
(k 8 14 0x2f47ca84a58c13253e7c97aad1927c97ac517262a2e1729f2a42b572bd8c8a59379a90245d729f07b5caa45cbe542091a5a669f1462e5221727aa049f99c5c408b9488b94c4c599af4554853d5024e84e99b3324572f964a6c315922b4d58c9352a4b5172568a96ac645ca6e7cb24f62b4d52849a9729bb25362b480ae440b542e4f64c95a205016a8b924451d016a95a5b91a341ed3e808809ed72a105b568ad489425c880a145cb54489022d86a9acb2ad9a840ab4b91721aa5b5686a96e0335468569aaa0cd413256d4d026ad541325b5c9ab018c8b962ad442932568ca4d4f909b98a327ad4d024d4995cb2696b319a4d5274f8c97c93319b17192f9509012664c6969f1925153535480992a1a5c5c64be5721013d9ab1710af92b65769ea9850983692d4a39a935999374b44448598be42e9aa6090b35a5a7d8aab)
(k 6 9 0xf913e40451b257a325f29b0b94f88cb144dd3e94c04c97caac1569f508ab2324c5196aacd7217ab911a5089b4d4a340acd920aba589b56a7cbd608a09aa284992463a4d5272934b4faada315)))
(br 81
(br 126
(k 7 13 0xc9192ad09dab61210255d2e02a918a4b5920c13250254ab4c584849cd462cee03171924b45f96b0910140b250ab319215ab50815698ac9428b532448aac55b14a5afd26f910a968c52fc5fd248bcb4810b32fcc92da7696464c99d89115a304c948a4d56d111956a02465a2344b3649014ec10b09305929b4791932464b453abd)
(br 132
(k 8 14 0x1190204a141d543d9532b59827d1ea9628812cca956ad426acd50840acc40a6dea26ca9568a962b24598c92f49dacc9f9a8ad3262e2a43db3656bf13e2b4c57c86493ec554aac7c9663e57e18b352a440552b33e56a1f250afc2b427cb339c066a284ad54ad41eab364819d92b35084d9eac96085e9eab319aa11312ccb6235192a4d2ad5ad4d021f25e9311f53e64afc4d4b57c89abd57aa113e2d5f2ad083508893d4ad2856ab34e9313d47d1f24fb347cab454a84143534ad524fb15574b16a559355f894cd4ab628ad314a10ad3250150ca44ad8aab5481ea9f62afc1eb5356ad454deac97c89b10150850bd4c5648a15ad4d7b27)
(k 6 9 0x2b45255aa9094b255abd20a2944b44ea86567d5f854c749f55b442545497a4a566a13d5921224eaf459a86320c19a98a9f0c94054288aa495a324c592608c154e02bd11154d7e3d5928cbe64ecd)))
(br 147
(k 7 11 0x202bf25ac9202648fd4f9f24aca92f42b552194b93553e2b57aa11017cafcfec1142285820f54fc144ad3ea15c87abe4549f32b5f8405730512280a563053ea115380901445093e656bf5eb34688b9404d1968b93e4628f51eb2b7c8ad31488ae4f54fc256a4ac95be4d10a15c9357aa7c44501688637c911192f54f9cd8221280a232b1094d58a4ad729f12b27e2208e5acac9f7abe59aab)
(k 8 13 0x454852a454ab46a935524f93555b4b050d2c9f5c93726a7cd2d224397e7b0a1388814289121d5a1225c93cf72b0a99593e3e55a628b92569a9f29159aac2b5525f8ad2f44d5429f8a89a94262a7c62be462aa40a19aae4f54f89f68c5556c111a5f84d523092e45c89dcc51948be56a4d8b913ec10b931612a90913055af92769689f54b4556fd05497a3053eb98285ca7c94a32848b94faf5424ad7e0f66ac64a916a2760a8ca5ab9232f90ea2e50607b40ad53e214a8a6a4dd3e7b50c2566314b91724aca184acc18a50c2656a914259850c247ab05724258a9f12b5c98a7abe556cd)))))
(br 89
(br 149
(br 99
(k 8 12 0x101096a354682b44c90b726c4daa60a2a4b525676b916a2d572141489414050b2d64846a94a0aa24ee72911469d68bd43d52d3d929648a98881ed93632c64dcb602cd15219ab55c9a2122f52e47a97238b352d648b9122256621eb25254b926271a8b25371504acb442d4592116c51aa4b1aa9b11a628673552b3b5283d92c9b08b3dcec12ac52a6c6254a523537055c888a5ac51ab631513884a9a4559ed8a494449925ccb51b3b064cb4f6164b93245ccb51a225aa9b66bc45a89b64848b2462bc4538e2326c64daa67a14a46bc48095a2728d136ad7ab254614a4e92c649522a58a27446aa5733b21e5588d355e21527164a6d9b09)
(br 135
(k 8 13 0x152bf1a262a8c1c5163393ab9038b14bf085629aa87549353242148d21eda538852f53b80b1547090e2549e23c4d58082a6c7050ce2952945a1c549e21528b97ced7215278cf454a943fafca3071284b93f90d15738bc529143559a894a144289f38bc4b96285509a6b0e2979f2284ad34a04b917256b55528784843be486956c9404b90c92e682a88a580a3480972c57aad42d5f23552516a4689da9a7f409ab2980894a15e218b010512d502f9101445295a942b91f2142871f33b9a8349f33b62bc45c9e23e4b904fa16524a5f2f16285c9aaa154d8cce2ac48ae45597240be4355522dcc52a43da6d731128a1ed7255c065a1722ac7b26d53112c64d6763e536f14e8b92024f56aaa9aaa91724e8d55482050b013d4b94ddb478972c50c52e5e20fe712d4409ea206928550cd612cd)
(br 120
(k 8 12 0x334508a15499b090b94ea12525111f29d0b9324f6445f32d17238c259a9b0d54d96326c951315aa1d7226c5498a2d4e251d72878486292c235421c522870315025b7c8816aa6d9a8b18a2026285fa152b2d648d106996b1462a5a4e8c545af419e5280867a991b3b5296311a6288d40cb499901409432907b4593b4e89b3148db19353149f0b68d96a243f93b4692d4a53925289629a49d8890c634a565ac908544935444e22f46927b114a98af96688908d6497b0d19a152875aa8454a6a1234db24cdab94a2469aa1c43d5d6b011223484b4284b21c4889648d0f1f446da2454e038c8d0e4dc7c3d93e3491a236475780b1612a3)
(k 7 10 0x18a5c8a12a4e20ca5c9ecfe8718a0e223c2d95e02a95287125a8325a91d5ca952d0ea3136285524b44e663052d572152b5152428e2a1848a925ab925ac90b9438bf13ea117238b2537093f9292a43d496cc5023d4a194b2431496a53015f847aa480a056a27491ca54240480a3c48d432964c2546cd))))
(br 120
(br 102
(k 8 14 0x851932d156356769ca74558a1314d54f9930917a6a8349c5228b10132536123394046913548a0264a367620c54c6923672284692f632911022d942314d214b494251b0127c5e88d96a12c9a5a8c58cab4ecce4e93584c3c409922f4a8d2519314d220d010cac92151a18a8ca94324fe9b4f8469164dca519016e96abc0692816aabc4096311240a6e024889b6488b2ac64a6c852bea64ec58e028b348af24457c3c2bc854db251a09b40c05aac7)
(k 8 14 0x3160264a8c4058a0fe9512b5120a4acb592c710545880a73056390126ca4949689670d28b5ed2d4618e9520218a91404b62027f26cc527280c64d24e50f29301a0868c049146a8e76a513a1229541516069235162a4cf054ee1e1fb6353c9b2833b163459370563ae45261e0b5215534945880a6c80b24406762851910e52c0696b5135a58c99d8649234b5382f4c652d2e02c551c24236722d4b92a44e522c53f6c687846883246a66acf43491b05a2a12214951930509162992a3355364f44d9013458aa3042c3e7a1929b3f464a02c551d040b701314404b6c951a3443d2ad59d89b11284cd4a9202bd2024ab141a53626cc52a4d6c90c96286b54b445493e46a64255014657a4059210ac96288d17b193154a32452c641ad221ad12c568a8c4c90f405314ab5696af))
(br 132
(k 8 11 0xb521a2a5aa17a8135696af10f26a4d5734b5a85cd2d5e8710a1499dc3c21a874c9424050d2027354a2d6abf07aa03395a89162886a1d520c780b253632464b14fd1fa3993552672b50ad64b1c628c553a02a4a1a63aa6763243995eb505255aa95ad1420c712856a9da5a8c3549f5c9422e450a14509c5922e4834588090164a6d3b1013d4e6325364ed2d4610150880a0592a314264a1423572d5578274b92ad529ad261e15eb526c4d956a916a46ae42e471469562e45491a714db258ecd)
(k 8 14 0xd1324416964dae45c848a6d9228da31d192325473b1720712a693118e88d315ea2a48ea1a94b25110ab2e51a6ac0676b52764ed56244a118e851c53626d3b2e6522e45c91d54d26222ac9b29211b494dd8d3b80b348e95e31c4ed6a4c9524ed02639aaaf0b52ac856397a23ac72a55ecd80880b1c282c79dabc4e551928bd8c8c78090157b35922728b122a917acd04eccecd94a030f26280a7254880b559aaf136809394741863b314052a325394c60a234af66b1d72096d2d3b2da8c8290563ae464a5e82abda2fd))))
(br 99
(k 8 12 0x26d1d424649ab272634b0c993a544d8c193c142759220a9b6083cb2423e794db05fa84ab44b6024744065aa52bd524c51d13180d2c8895e52a630528d821aa7904aa7e7217c6acec51d161e0f33180abc6a8e22360a101399c52a40546a57887184b1420d5e1e2a51272a5faaf4a82a4be25a5f78a941f64e62895315e2224957eabd4612746a944a92224e954fabe0ad11924890a212712a48489f88a658acd)
(br 102
(k 7 12 0x15e2be3a87ae487a3ac519228c634261ea112743d42143093c453b058a43c16cc13c61f1f24e87a84609e23549926c3a8fa53ab8553c472af5c8272812853193b241e5364e64ec1172408852058250c25ea9f13b28c6aaa4508c93d45b4da7e1f2b18a5c93e4884fa6cfe13ec55184fa6c4051a3053ec51394051a14c674f9016aae55f17)
(br 120
(k 7 10 0x49c608792a48692a50552a3528399c4325524fa8e1228c9510f86a3443d524ab548287d225464aa7d5ec512a8282a5830513b49d82a352882b0462a8ca28c5518c58292a9f12ad557b4457941548754f8629c46893ec1a58a927c8b15260c3c4fa1a68c9c3a90664922434a9468468ea3cb053eaf8290f49caf3252ab9)
(k 8 12 0x2b464b14f5152868a91ea93a7e0a4347aa34c52a52ab90f54da4e0b69b2bc30a4eb924e193052fe72f59a89b2bcbf0a68297eb9548828b93d57e51c9e1a14a5cd2ca90a55084fafd0517e82a2c338ae1226b20cdea37ac9c3d5063154618a54a7e0aaf68b044588fae4a14f8b93155e31552127a98c1468c14fab4264c12bd3e17cc927d52c55188ba345c8e68b1464d8e69f10f4289b2e542a95fc245a909649825790154839a4ec112a82abc4a5094f92280aa572304809726acec41572af1462a57f098b893b042550545a5a2fd0560ae46284e8b9229ab272a52a24e9f82abda2fd)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [103] [105, 107, 129] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e4) h3 h15
