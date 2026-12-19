import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H2.R1.H4.R1.H2`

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

def rootR118 : Nat := 0x400008000000000000000000000000
def rootB118 : Nat := 0x20000000000000000000000003ffe80000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 118 ∨ x.val ∈ ([99] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 ≤ x.val ∧ x.val < 118) ∨ x.val = 217 ∨ x.val ∈ ([105, 107, 103, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 125
(br 97
(br 66
(br 121
(br 141
(k 7 10 0x113311ff210b325dff1909527c2569e9bc3d6e0ff3f7e87f51c8354c4427e6e2ee9e12b474dc5dd3e1f2d16651cbb4689d294b1254fe0fea527ca7a6f0f14a4abfd6e27cb326e771fea39373fa0d52f5)
(br 135
(k 7 12 0x77a24793267a306869b86096652c2cbba4c842ee0e5986b52c64244d64fc9d3068e1076d0c1b6adca7bbc53d47b6a3519888a9306932913a588b32740cb59a4a2616106b12b84aac4a92949ea9ea4a8cd626e9714f233594ac1d772d)
(k 7 12 0xa59ff19054cfe568cbf478ada9ea624a878cb66e27ca53f692296332720a25d76304afbd4b7c4498c14fe25ca520ac1938fd07f0ff2bb688d1fe6214a7f13ea9a4c144dcfe2a2b6ca51a4dc8354c344885f4e4c9b692a27ca32a4b30de46a96930b9f88d2dca9525277f89d1467b0a385a24c111246a95df21)))
(br 130
(br 100
(k 6 9 0x57c7cf659c85150958a895247379087513641aec8a8959f9fd531b123a8a3628c9f1464f8515ba5433a4494aa2a4aa62b070ef27b1956848e7b1927e1f63e95d2552fd)
(br 149
(k 6 10 0xa53f9771b1065988346d5ac11fb490ef90a2a608f547e3729056cfc677e89fd5d1f8dc645d96256982790b33f85f5d8c141cd61acb346923304a4c1cf24549fbf45dc1c5dc6d06a9)
(k 7 11 0x41d45252c12530326a9b9290fea9a292960c6c59bf4379063bc6f20e322768354c548396e5295227b59137290eaa96088fa6f1b25361107ac9595ee32fd127ac88d26e52c11063f8d6a9568f7252c111928b297bc1c2b854abdee2cc96b04fe4a49ec663f1b48d8c3bcb712e4b60e9f4a84b9e44a92f195894545447c1d5a21b1b107150bf231fe4fc1d52bb)))
(br 148
(br 123
(k 7 13 0xa327ca526ead13e2253a4dcef52896ce51b0d7071767712235a25523c53728a8cbbd5a16e9127cad4a9bc27454a560e2b4b716f079d8a927454a5519888510a29d2a5ea20eaf2dc9d22253e364ee0ea996a0c5989b6090f244ef5296d0f73720c9c982ef5686b2cc9c976772768320ef554a34388a94a8b31ed155689cc7d0f4556e22af58d89ddd48fa7735272f52629d8a97ac560ec9)
(br 74
(k 6 9 0x10f16f1541c8fc6c46d07488bb4b82b9766941cb483a3625c5dc1e5a50d1b41e2b190b7419214e42bc555a4e47acb5155d9445696e2a45bc0d158391f0514556e54bd636c9)
(k 7 11 0x9d3245695c7f1828dbfd0f23660c7c4e52323e7b568af272a960bbc5b8a98888f9df0311e5ba730f6088a90f3bd4ab71069694a27e879dea546c44418ef46b06426b0b35488aa733b2731f0145929d2be7303568a92b6228715238939778890e246a74a94f84b51b529c4ef4888aa0ea95d9070a2529c44453a57bbd5a50c8ace4ba9ea3d62b0723e7ac6d92a3)))
(br 157
(br 100
(k 7 10 0xa926c469365497c712541ecb3909398c820d3a579ef438aab40ef7bc0c59c2e428c851abc4a906f78aadc51a628c8550aa2548354ac45b952f78ac1c478ad2cc794d8369ac8c96d2f8e2b151841c553522b450f6839f53afd)
(br 86
(k 7 12 0x445211fa4ad0f909213cd645994a20c713bca23dc872427bbbcb22468f9de7b305074c4f3391239c90749d238684e8d63f9ecb30a2468eec1908a0a72518a91523f4588aa49f95e13ab3294e22c4879ec514189f857879ec8a9452a21e7e9eca577c648ca0621d23465e220e2af9)
(br 72
(k 6 12 0x952428688aa1f2d1ef4156512455522be3215c41abc41bde72b712a464358b72ba172d66857ce443e5aa97bc1c7b8b32bc87d641668246ce6422bdf2c1)
(k 7 12 0x2943c90ea90895295228d3a588b1388793dc9d22283ac66e1628f1829b7789d13643aa49c92ea52cc3c2cd3a1f2c141c5b5ef39528b741cfd549d47b8a98a8a987965152464a958c5454915589670f7e89d06f4aabc7e9dea1ac4246f73daa622152f78387ba6c4e51943e5ab10f7888894e62a41c6b25a578790749d0f8ca547b9070a3154aaa56e83))))
(br 166
(br 100
(k 6 9 0x2c5354e5f31b1398fa36fd1352563e49cef81c84262f79c8ad23f1b11f3d966b7909fb192da5b4ad254d226c328f72692ab7488b726deb15)
(br 156
(br 40
(k 6 11 0x5ba6c2f8e2455de22b4f4fc8f25a834bac42ecfa4659a9d1de242ef478f93bd463bc834dab417d6e4d8b28c8cd13785a3246523b6bdce2a51623dcf55b95a1c47f2dcf51e57695)
(k 7 10 0x12347c60a4690bc42c47b9d4e249d1f5b92747cc63b0b22c4ca30459788952b4b13cd64788f23c479ac8793c5f2254c12e8a33dd4a14679589f41e5364883c9f2bb2bc88a36cd4e8f91e55a19a6f5299c528a52c4fa3045192e47906b1328588fd2a5453542deb2d))
(br 149
(k 7 10 0x111182f10c1888ff47e424450b21689969e2242b115a9b2dcf3592427e9e2338fd2de5a0eb21608754489b1fa90adcf34912d2bea7d5d1f8d895106b17e85112e692cc41ac4a56687e9e4aba3f1b23e77cb56f19)
(br 163
(k 6 10 0x434969121c4b73bc5b9de833cc4486a2af11fa888f78ad242de3e1830b4364e24ea31eab18a8830f558cde36f912d7b8b78a9fa78896c6c5692e3354b2731896ac44b93a0cb2d4552abb2b4a319)
(k 7 11 0x1ee8ac7c3c63214658c55f3270f7608f752890d64f920e24f574b51f5bc652224278d6410691909274fde3190c19392778be55b63121444195ee216fd2de5a58d24d2237211075b9df113c8fd4544e89d25d62cd236912172d8c91b096a3d623353a56c9df2bb)))))
(br 175
(br 40
(br 156
(k 7 11 0x58c657506096f217f8c11fa8c9f490a94cd93828e1721232f798d9448dfa16f5b3fd239088dbde1b45057bfcc1908ff8dbd426ca511e41a764216f1b1529d2bd2a11e41a74af106ff13a57cc562324778ef319369d15a64abd460a6ef17c224be7f2942b4b7438fe951765693164a8c3d53a8326def15)
(k 6 8 0x95d0449e8252cf7a4c547e915177073f52ba0c640c1acd0e1652464d164650cbaa8b1b3f683210b78a9153de0e33545456362b49d0b756a55fb31))
(br 67
(k 6 10 0x1b40a98aaecc95182a593153684566e3a962ad59881c8c3ec9d157cce42c4a98a864ac4a99184ac54da2a566fd)
(br 58
(k 7 11 0x1fb2747c2b49b7c9fa7920e4c6367eb3441cf59c8f598a3e9188920cf13262af7112548a94185295e8911259aa47aa0e82224a915a5b788aca723f552b3152c14688da24c13c8a92242449e7bacd9321)
(k 7 14 0x1154848a8c190d0c6091f5985b9663dd4a60c8519ad87ac2e620f31f7c82eb0498ac4a30653245f51bde2b3902ca762a59bf49ba3213e9d21e4f9e44fbdd3105f27cf227def398f879274c111e41ac4cd93c1c9ca62224b31526497e6a1f28ace53126227e6a4d6735b4de3e0c99bd045061a7c85f8ace60603ca75f3350f2469933917664cc5eb1b))))
(br 67
(k 7 14 0x162255523dcaf64c54f90f6145193262a7cab4549362c4c90a29eb1548d76a92f93f48cf9389de45447d378ad043e61e8c858cb4f78ad1c58a2a599f30b5b8a3a16b348c64891abca31522af956ce487a2a2cc5488fa4f4964c566a25b0f4647bc568e23f31152b3456160953dccd28ce456977190ea5daa477b2646fd1362ed2a1e56248c795483dd599c994a29e55a19c4566e87aec7c93757ab70711)
(k 6 11 0xa5669ef1b1033de3e3dc7fbd6373126246d1f9abf44e5ef0d020e72a4944f13268e152c99a9274c4f5a0c543051b3f6b255c60d261622b4314a9cadc3d672c123f1b3f6824e4ad3f444c6e6b21))))))))
(br 122
(br 96
(k 6 8 0x25d6e3dd1585a2490882c85061e5054baa44d8f3518349e4908d32d549f44b8974d885a8d0547a94559e64d895a7296c3e164e421eaba1a241fc8328a5aa990844a7c2bf394c63690a0dee9d)
(br 84
(br 136
(k 6 10 0x4e51f09dcfe732b04a52b69a3a3e9fc6c9ca3e2746d2549fa0c8d94bdc4e8954148d528f747d663cc799ee7f2108714741bdccd2544aadca315)
(br 156
(k 7 10 0x388f685cfc7fa7f1b2369692d9fc3c3de423de3e3dccd12e3d906958d8a525c908c98f8949ee361ee5a95b48649d4669f47b851968f764a562ab721e8f91fad89dcb4c98a88ac2c17e1e64ced299fa8c17d56418835b91f3d852a24324de9512a2fa35460a3156693523f3b0c94a89f41841adc7b46ca5ef07)
(k 6 10 0x3dc5d99295838f728c958d9e7290955b8ff79c8494894c6d6e4b5298389fa6e41c85e76121e43e42414192ffada7f298d91b0ffad8839fc85e60a3256367bca60e71)))
(br 78
(k 7 10 0x11f22a17c9b1c5f30f13f3e495c561e455ef0b252157354a5471b08366896b361e4e5ee174668a37bce51a2248f3de162367bcd48dce49aa169dcb42ed462edef2938c1c23ca319e1e13f51ce4f74561608366c549ca3a456570f26223652f714a4a67f21a1c4428ccd9c83fce529a8a6a4d51d085b36732d87894a354144423656ff2870f0864c4b1294fe5dcde42f3)
(k 7 11 0x10f2727cc6c4a93946a1707083aee1e43d62f30758da22235e6176a33cd114ac8421664ac51e11e44a9464a549b518579ee36a9446caf1772da58837b9753dd921ee832726530a556f1516e7991e445073cc21f2d1071b44add2e11abb10b44bcd4623646e22792bc11b799a576a30d220cf344add2acd))))
(br 87
(br 74
(br 86
(k 7 12 0x464692a4276724a5198a879232ac9a5fa54c1c2a96e11d24331859df394e8aca333b4fc91d042472740cf331247397e9190c2698a959505294853921c4edee83549444e53b29a94a77438c9391bd22a5)
(br 91
(k 7 10 0x83a2b39549d49f20ea686d174539ca441d59a1d5fa53452a2a1fc8744ce5226529a4888917d3e5349da6a98bf483ce4ea79054cdc549b43f494bde1e184a99c9462a43d27129a788aa7329a19299dbde0e4e454cb4cd29b21111536968dc551283)
(k 6 9 0x444fd4e4750fe83a72912321a5fa3fa0c41cd64090720f3926283a46fd3a9e41bcba22a52c669a11543e1677aac859be7241c8aabe91c64224d6272792fc2c4085f3cbf53ea3)))
(br 82
(k 6 11 0xc128c51a749c9051958259905105809bd5a9115277854901789ac3a887d86761967223701a6b356e019ca3392f8ab80c2c9dadc19622ef51a249d8ea5893b5351116f396688ac660a8f)
(br 78
(k 7 9 0xf70f741aa41ee835486520ddf1107bb24f65989dbdd06fd10e3a83262a5121d621d59a8f1922f8511560227244aac2167bce50e6577a8c3dd060f6550c93d8df15948455ee832887ccd43d99432906195df154390349d1b1df15083548f2454549de7b64c84648839c83dbbe5298bdceaad)
(br 72
(k 7 12 0x20b0728c51906414f6b709c91e432243bd927b5b9d44ecab4a4f98a8651e43c92782c0432890a3cf2ef3ab041be521bc3dd219d90e3dd01378f2559a87ba0e2a465152328acec873291b2cc54c1c41c54454fe77b060aad)
(k 7 10 0x5b9dea306b404404d6b742d3e750fa202cd448cd3251eb11822b68ac7559514a2a3ac14488a912b73eaa4404ef3c8f907541b053e20a6120420a497e9e24158275216358fe1fa7c9833d484ea3f4c1829e51ead)))))
(br 129
(br 119
(br 96
(k 5 8 0xa515a52a3c7ba42828f29b14a454a59089182aac4e8a7a4695c454a102489134f8aa0aa3)
(k 7 11 0x13148c951237b93b151214764653d1d8aab44a63e908958ea620faa92b4951962a0953cc8515a6adc5292a4b4f717695368ad17656a54f223495454558b728d1aa5548569eca2a8c438f65196d3b110794a93a0bb968753ca549d9883d92aa92742549d3daac274f69b1625ca3c5893aa3918b9272ad2a4950a232a762afd))
(br 143
(br 126
(k 6 9 0xa3469395685ca1d3a651820ca3ece5314ec544055a2928d25c87549214e9d46495b0529a829560f2ab272a93a9314e55a95)
(k 7 11 0x40482d65221d529415531b2724893164bdc90a3a829e43c905468973ab04a284e51b1b4782367291272c9519150f94e8f93cce490a728d20e59aa55a1212ab39ac8cd28e8b1b139439393fbdca2a4240483c74f99c9e56e2dc9b0d63aa428ea0a8d60d7c528f2294f94e95a4852d12a2965b395b9395045b95a51ca4f9416362929cc741224ece52b298381cc771ac5751a94750b94895f568973ac158327))
(br 135
(k 7 11 0x29452be454c5449df219c4dd0e4aaa62aad12a528a57c89dcb62ab71463a86115c5491a2d9ad4a4862ac1121454f94e881608f211a44a949507b4b50e44c555223c87254969828d14a4aa244a9e56f111294b4a9359299b8a0a535f09535aa4b79584a9bc9486b9da8c971624a4d28f93c1c9d9073064e27707276958e85c93a652565a2e54914b4e8b6a752b394ae2afd)
(br 71
(k 7 12 0xf36f21888d4c8dd7cff372723360e7e8aa2c47cab4f22965a1395dd7e36414a520a529d45695f529ad832707ea9b2d162569e438a02c193a6e305113f68e1e4fd20b2715a872a246cc1939fb47a78670958ea42792022966e4a8ad0f2955dc6c80b06be7716e46d112b4fe2b5761acafaee0e41cfd091968757e8bb66c6c2b4a535b064e69)
(br 63
(k 6 13 0x8a94a4aaa48aa360b3536369093b8add4f1082accf98dd7e6e93ab4469224554d4aa4e2444de367ba94a6a2a95afadcfd)
(k 7 12 0x2b4b70a5388a54aa8c24546c14dc6694647427547294a88ea4e2449595a8cd7071232724ac6d46f704baa60e254a5234456724ee0ea951852a6c3aa3582255fa28cc12b483d7c23a8ace5823de22157472ec4abde361519d92b1d4b60ea910120a529c482992955191b41d5a20aab0ad82a8d83270a34693a2c4a94b8ad4abf4df4f))))))
(br 136
(br 74
(br 102
(k 5 7 0x2ac439560d63faa56e830f2528691e56e43d072933f54bcc3c8d2438691e5e61c556bb)
(br 138
(k 6 9 0x13b2869b13e5691f0b058a0cbb368ad4ebbc348652765141572fd0d22ec58a367ba0cda10e3f906f730adc5687b2dd0616e839d91b4b63aa9)
(br 126
(k 7 10 0x830e68da3eb90791b4a9ac8f31b5392a5733f05d9a4c22484fadcf24e4733d8833ccbb36cc42ed7227cad2eca94391d5588f0c24e96f3c952ad9d873184a92ee0b2313ba38fe16e9f8f847e7f591073b4761e97)
(k 7 10 0x8ec3c5c93b50e62f727e4e9071e49d25295cfeba4fc799766d20d1d8d89cab4837baa45d97220c9f21eab13e43d2eb712e5593141d6ebb3c841bdc23a6b528bb20e7e3dcbb83c3d532d0924481ccf6ad1df1d3c8f31764fde7490d2834755321))))
(br 82
(k 7 13 0x146c11624fcb13fa3ea911a548b6ce4216b9296ef40b0444aa546112a958c3ca48895c88977856ced6223c4f9fe0b150e22a51a11e44945050d21544d2cc7754a369247c2c5527f9b88f0a355a2454a35df21032a7d1221e4fa749489b5cb048793ea946bdc1fd364dc5b9e65f27279a1e714691b12d46ce23f202799a51ecd)
(br 138
(k 5 8 0x23c9b07b4d906a9182ad0f721ca34495a0b97b963552b5061fc77a0c19d7256a1cca9d)
(br 130
(k 7 10 0x23c4b93641aa4608515de799089fa0dfaad1822cc7717c835484fb0448d3baea5aa97b83f9767bdb491854a0d82ef9092312d98a46ef15a4fc7c8ca9229241d15522a454ced733f7e83dd3f41aa59a8d)
(k 7 11 0x246fd1293cd6e2db293cd3e4855623c6b22546c113d3590e51a3647c6b90aa45d88754a74548f2106f791848506790f741a35823de0ead03dcc23cab5fa3cc971de2251aa33dd822c498972f7162f31ee1239c92eb97e824ae65a874e87bb04519ee3dd821829f23cf2ad1ee3dd0e9d3368a65)))))
(br 143
(br 126
(br 74
(k 6 9 0x8f2a4b120ab72ac25cd24043dd64f21e5564fd070975bb343cc75527508f8389d0734e6b2790d2a93d9234855913a3ccc483a468ace4a2ad0f2558792acbe28c3cadd2e9f)
(k 7 12 0x10526c80992a309743a0a9f0794bac44392e22a9b20a973e8598ee414e2970793da6ceaa90aa3c8c14f8c928ca930491982794d959236c90ef404d27947ab40799cb24a92e464a92559a855192a33dccd32877ab4909de30692a93a8b952477972ad1315c907a4a7e0a8d1462c52e2ccea2e53e2e4a31de80ab50e9d))
(br 96
(k 7 11 0x1ee8dca501237211467b99446cf27b8972a48d1565495a79909d44e48d90893c040e29f9487b9cc3c548d321519297ba949387d5b95277939908ef7bc5423d4a23d5a2ac94a94b70f294972754882a4ea49ca2d7e531b25254c851b05)
(br 141
(br 175
(k 6 10 0x27c22aa91528aa54fe4f8911f2794dadc828f2234794f88aa949ba02b33f8912a4eead0e25c845592892347d2f8ad3ba8c3343cce52a809214544891a3cb34d28f)
(br 154
(k 6 10 0x1464f95a7d15a2ac9f969e4268e25c89ca2a4badd2a4e55a9114656a74588955b94655b34ac95a1ec8222417c955b8e29716ea29fe7b272569de0ea9)
(k 7 13 0xcd19b010a50f264a569b212631509554ca4a0a53050f94e5418085c8754ad04f98a80e2912b6d741828549c4ad28c559924e87754a56532713a6689d2a4404eecd52854ca44f8528f64b96e574893a0eea52ad9b4d4a8ab17253d2b4d8a9412a5153360b19)))
(br 131
(k 6 10 0x4e4e29728c8f0a55493a2a49d9d9624e494cb52a5244d4e2f90e24ac659b0f23215a4fc15529693b150952a4915b8b70c92fd7d464b53928b152a53ef7)
(k 7 11 0xcd2743e53a669ee6513e9513f879eea5232549df152427b8f78a9921e6027713a7b848bdc9d2a62a2a47c8f6790b3454fe4f9154391551901464ef3da74b6ad105406ea12a294952dd8e428a82e8f232a465a18430a44cd12264c55ee12b2122a454b72d0958abde72b7)))))
(br 150
(br 52
(br 96
(k 5 6 0x216a3454959e64fc1442cfe518f31df2145454c3cd6a5)
(br 126
(k 6 8 0x13e6511b052c480921524a4a360aa913e0db2725d6e1cc87a5d623cd5241c479de879b483aa57695)
(k 7 12 0x29abb0952ba7c38c3c588a53f9055da3c3dd4a85a1e24478d3d294ec48a53618a8958d8b1244405e24059a3dd22a51013c8da27d2295a6adc1ad5295852835a8cb74a9bc8f488970952fa8c829628f5d89512a519ef3b87835a94f72543dd4a2dc794ad3448953054fc1c224ca598cd2a293a5d6212e7d19a550e305548cd12e83adcb12a52a21e9127687aa429aef90b3428ccd85bc54af3)))
(br 45
(br 135
(k 6 10 0x1f26094b43183531833722a29f395b93f7ea1c5192a8d851a74a52a6959c983291fa6088d5b9073f5463f4c112a54add073b1522c2a92a8b13294a1ad0b20e4baed2af3)
(k 7 14 0x30490bccfd23a60c5422a955b94d295e72720e9aa327e90e4dd6e10158972a3202448d645576a90e241e6a2ee2a9d20279a945ba54de152529154aadd1b236f33fd3c14b393f4f314ab7938951e452bcc8ab066e2344ea0c7ba242dcf29583a7c2a62a2ec85a7e0e20c415729f7e854c550b60890c2de73f0795b8bb4e8c12dc4abcd5210580c8c8097679c2d46ef))
(k 7 13 0xc10a366ac4a9202a51769522a455827e9153f4c1939fc183159b9193f482b045362ab7232f393851956589951520305202a510694a0a558ab5d9e6958d828cde914e46692b1d24ef32ee0f4f115aa90b3052212a7e9470b153159c90b41d761624a94a54c2de73f12a3f4c1558c11e62ac795da55461e67ea5479c145b983155494d3044495266bcd4aef)))
(br 59
(br 164
(k 7 13 0xf73352a52c6452c2c2a67e255ef15137908153394ad462a1fe3e6735193adc8e8a917664a729519c324aa54cfe2a7882ed2aa37bc1c15252bbcff0a585cfe42f305da8c3ce7eab4a9273dc4564f3f54bf411a3a94b218e8752962ac1)
(k 7 12 0xf31e656bc5153f47ea2b070b73f91f270f32b6427ebbc839e6568a92b5e2272b73ccad908568ad4ac1cef7e9e47890b90a2a455463c42b4aa4e4ad54c560e0a5256162b4a52a61b2179864ac451aa47791e51ab4419e6485390d3194c55a957ecfc829fa2941fd530590939414a38ab0454a0e6095a12a6f1214552aad32546f7))
(br 96
(k 6 8 0x519ef0f129879ef0d41443d5a3a83f91f0b43d4a294a911e77952ad82c84549463a92b43c9152882a3d5b15)
(br 126
(k 6 8 0xf7419593aa543cd2a3ccc951ae44aac44393641d1e3f93f3dc8aa0e555188cc8d073cab491a2a15a41a54a3106979f864c85eea9)
(k 7 13 0x3dc938f74fd2b326423de2a0917bc561f7521e3250f90d84465e2326423de2b4d27e479e223c47946122a354cfe2a22a830be64a8dee091519ac24546f787c1c0439ad5329878a30eaa9295e2166a91529521e7787f14647c2cef9fa9642f30aa3c9ee41cf754843154a1a1e64bdc91966a91e642286912a441a0e550fe54cfc4d92254bde2aad)))))))))))
(br 127
(br 101
(br 120
(br 76
(k 7 13 0x59a1cbf2468f8bb4397e2ce427d1065db343c90e49d7f4511f4651d4397e51642651358f891cd61648c85afe3a75085c04e620d6e59a1419b390f3839fc91aee3248cf3908554c445c8e3a9523a4749e1447d50d0e48d434a97f15)
(k 6 11 0x79a28878aab445507419e6952421f2756683cd14c13351a2441ce166123a3d8a19ae322470b2dc919c6724911a85a4279139418714e522894aaac8f92741921256460ae5dc8c5697260c9de69f))
(br 138
(br 65
(k 7 9 0x1129c95a4e4ada1a544e4cd4e847541a1a252aab1721b48550e320b643d0e722871910e2ac87a1ce53ab11625692a2c50a50c5f286894ea7c82828a2c669629d27ebb918b116e95177050515d96ecda98b10555591b5bb368699)
(br 89
(k 5 7 0x8723258a0a990cd21d4a1768ec85054c9944c93a2327cb3522ab)
(k 7 11 0x17e9911945a944d57e9f272488bf3bd0b216af5288b23a56abd327313e5b94a569561393e51b48aad9a2ac4e86743a944e8a560a7d7e2b4668af5fa94b112a2557e66aace74315a4649fa72ef0f70b5785fa2d7616c5f9ec870ef4a99a5160a8b528579169920a4cab445aed6215a5dc8443932b141450e4ebf4f848c6c236cd488992544a99a913d90d5723)))
(br 144
(br 82
(k 7 10 0x466369f2328b08d459193bc2259b0b57885b3556216afa99cc334c62d9161bc77abc37a2c8627c8c9012b5de46a2cae2c62da1c30a7266aae1723042c66020ee8d5686523522b31121cd1a2333b4fd27219192333b49cd6f3)
(br 89
(k 5 7 0x15a7f304328653d55691272272f555a742ec9d514ca8288d47c5888746aec5dc2d0a99)
(k 7 12 0x850aa2ec58bcd0a99042ac49979a7447d0b2173fb184892ab71068ba0ab116257a66a64ed3f799ec2ace610ab12ac214cd8dadd062c493aade68904342d322749f568448aa9aa74cd08d1ed3a254996690c4e53a55d393352b0b5588d15b05080d5d399aa744589f0d2f3ae91a8510655916cd5889d22c830be255054596143ac41f53a9f5dc8ca2a0a4f893bcc4c8f3469cd56c1)))
(k 7 10 0x8791ac483a468ca0a99232838388aa8391aac0b7233cd0e48cf345a944c89f4a9625283a9ea2b68a7913e20d56954889f156952628c89945cab9cac53a27d05608b30a53182bac458aee460b79ca95668b1621622a6515dc642dcbb9abe532830917c891256465993916246c6499132f941aad9b1b))))
(br 121
(br 122
(k 7 12 0x5b953393063b0f12a6684aa0a912744f92aa9948792c49598c6c2152e4489397c894e9822542628d9c8e29d14993b05562344b9132758860c9d4a10a972444b9129527242a9452897282ab44b056e1073b0ab3889741ccc4fd2a41cac1e438d452e529660e242ac49f9f89f60d255321)
(br 66
(k 7 12 0x8cbc480a331b1315894a294b14b96e29452992ad2322967a3be62b14585f25d7613b19176adc5c3267a2c576adc6d6721052c65e221a9eca459c661e2fc5f23254a5458bbc5ba0c5694a615750fb3d59c64db45d58a2c3b90613b6d3face433b05293f1714b19788528b30d64acfd5260ca61e304890bb4cacc5da7c2dd1625cb3ba88b27c97b289527c7782ac41ac7f3d98259aa43da964349)
(br 59
(k 7 10 0x1164aadca58cbc42dca52b68d948a58cc3c4a8b12dc5894a8b14a9faccfe998529754fd62972dc8313a4fcb721aceb7211514651d3348eb061e15252c3c52c65e211aab2c419582668cd82a6446846b053f3a84bccd3f82aa45b9529505b9a4cd265169f86b60a964349)
(k 6 10 0x8cc3c2645fa9632f11325683faa4789529959886a5c893048b12e3f916b35b8ad19a992556217e5517ec12dcb312a304be77a2d4b21))))
(br 141
(br 122
(k 7 13 0x4a9394848d2c4f93890560aac4f94a5883250a9f5d8c94d83366a4e4cda19c482b05565313e3055621452956c12dcbe0b72a522649ed532429f19af9388cd5c98c4e51a549824c5395b85d992b120ac12569c93924497adadcbe33572b311a19b395483e59aab2c4e22a43c9928290554a7c9889ec862e2a60ab14284c5631520a4aaa4cd12a2ce525482e90b5b44c849084f851a9b248d4a88d66ce56e83)
(br 143
(k 7 11 0x2b4254cd28a02b70a52c5de531154a8750a69990890c060a9b1f2a088d3e66a26c9099ac529aac336023e8cd5c9532155a41452953212024055a5c91554d4d360cd909f24d243015598c8aa6a94a42336722b539324569921ec9748953050a964ac45bb36b6153053357218251553053352119a58ce602b3)
(k 7 14 0x5894c5495a6315a266b780923454a92dd929b1623796e22c972629b3188b26e46bb22a8c9196695b2b4bb326422672113264cf602b30ef998c94d848c7b809dea527c2b4953ca645c9dec908aab477a15929b0ef316b631666ab2989907f42a0ac9598a90cd44890a54bab716e4f8b727e0aad1624f89fa68b13262e27ac92c49f82a1506af)))
(br 96
(br 144
(k 7 11 0x1de772fc57a7c4e55735a9420b0114aef99adc6291a5788d4f8591a43bcfa265230a33342afc8d52846880b14f3335ba6cab875294c529889579397a826c8921a16af9188d14a8ea027723a0d6a59ca02af0b6d0672f599aac4e51dab87b4748d3b9ea3150b13646a173908d42e728ea03574c897215010ca9da44244ca428757ace41c52280d5d6eb3)
(k 7 10 0x5ba6c8e8c54dbc4214af3d6661ed664e44e6925cc76862953113e52ca42bcea52c75e226c85acc1edea43d0aa50fa45877abd320e6579d51222c4ceaea19dd3aab08b205ea42a7e2abf057ccd7298a5305))
(br 131
(br 120
(k 6 11 0x830854fc642456e277194a49956856992772bd565d8851565bcecaf41a541328b8f95e42afc47d3216655a445595e832ee32cd)
(br 138
(br 65
(k 6 8 0x952c493a66cd1923260a266bb32562851923260a2659a4c4cd1a48558cec4153e648855883256266d0c9ca9a64ccd6eaf16e27464a15624e59af5)
(k 7 10 0x2e4cd2fc4a95a5497e1c5627317e2459a2bc579cd2a2dc992acb123acd13258a3a3d53ebf45d0c66a0a2dc9f26438c14ca27d7e0c94a97f49162f55d9393245899a7713a5256266bd4334b127c44b26924aabd573323a265766493f0b1569933b0c9a4ccd1f388b133572b3))
(k 4 7 0x11947448d199ca3aab2ec2663a21458cee3283)))
(br 91
(br 161
(k 7 9 0x5595f1d10193855907398e857ce4a93354a214cd7cc3c296324667626c834282ad2b1d2947b09c8bb1d44a0d5ef10f5418ab1621ea534ab244aa767aa0d16254255929b19aab10a335ea9da0ea20cd329924d95653028d2d2a2156266a0d5f15)
(br 156
(k 7 11 0x3d45dc5d3b10a1623ca15159d88aced275790f7aa0c19c9b22de28a898a54a5193151f24854a1928b8add5513b90f43521454868678aa0d0a3344ac8464c548a90a3ca6c8a99a33466a96022b698c8435c552aab0f98793190a2a8357ccc7a885454f10a53b9ea1750b2107d8a8a542ac45291f4bb3516b3)
(k 7 12 0x8ba02324cd15a4a9e47719280a147799280abe66089b1a668510a2b4d33b12244abd06334850871750a66a2d67210839d89da2d665551f524aaa3ea49f48f90a671566495541abe671510a57a4e22a90acc4c95a214ad596328aa0e7610b2145666f1)))
(br 161
(k 6 8 0x4a84393255a2d6315052a15164e8790a5216328b7885d48545ac62b3b14a12aa5788ef20c41a562aaf)
(k 7 12 0x7919ca927455c534b87515248a54f62756652c845292af1122548ce4593b150f978a2a26a7b3c5159984f52af19190159c7c2cd01254833bcf62747948cb18c933901254ef3da2c58ace3e26c2559252a2a8b10e57d1558aceae85052c847795264c566615277c86463253627c2147545552779ed0613264c8566af))))))))
(br 122
(br 121
(br 135
(br 144
(k 7 9 0xb124ea52346094919a48a0d12b7093aac41add825727e255495285ba0d49609ac1cd5610b4915659ce51a20c58acca510ac127643a256e4745b96246a0c4191b6d2c63991d43a766b54d6c5ba4e2a566bb)
(k 7 11 0x13d08d1ed4a2fce637111115488d2a4791520bea346a741948d519522353a24e2faec62952ab3cc1e7228227cf3511463cce5831d0e22c50641d2a2c4c13c8aca0c951835b4484399b3728228e1614b0b08735aa4f75b176529075596e1ac52c2d52959c8951129f2944f512b11763155620e4b8f685589e424ea34495624e9758b34ac84d69e9c9acf6a90a95593e52b06932d))
(br 144
(br 139
(k 6 10 0xbb3043885264ec13faac3348713a5f3f87993ac43fa4ea50b32965205f589e6928d09f4b8b15994a49d1222582b71123892a224c1419274b45893f3fa48890ab3f976471768f0863fa0e6ea9)
(k 7 9 0x97588a952a3c588b198855add5f528afaacb7609fc658a930506234418e6a9998c121cfe12a975da7c609762be8d52843aa27f111a4a356223511414398964150d4393b3dac4888715248382a7d533f1525298327))
(k 7 11 0x98aac1122252f4996a62b127298c2c47a6e0fe47d7d3f25855d7c9f131af93e66c5c62cfcbe27cb12722c4b92cea28d14a55828e72c14fb149c9226093166adc4451d9c89541652a9a784faaa146a5a7ca441cc64f1b)))
(br 91
(br 129
(br 87
(k 6 8 0x2a63da44a30959c939488891ed4665112244854db2428d121133732d2243c54c745063f394aaac93a6e8baa610e9129a9ca56b645c8bd4cfe25298c5dee83)
(br 143
(k 6 8 0x2a4970a99ca1c25a879cae419cc94383e69b2d3064ea32529c88d24443a266e11264a9a25a912a6725f4aaac94a72304873366e4a4c14e57254c4a52264d348a88515691a3ce52a9b)
(k 7 11 0x4195651c6cc10ab9395c4688dbe522bb1399089da8e52f719a5494a335222eccb4a9150bb83966a9276a509166aaebe7f12245d3b8e8b332c8319643a3854a0cfe12e7cac4a95d898c5c8b854a0e776f7ba3c90858a433b8a8a5242a0a2443956f99689b28d822771d1569dcb60e19c9d82bced2a51d0f2d13b51b06730f)))
(br 89
(br 135
(k 6 9 0x19a9d92d43ce44852b8889dd6cf714b43a770b25b479cd242259a6089da15622a6afc84f911d4b67739489392224b4cd9cd1c88a72f754a0c96a722a51a44446ce59a15245ce4f7334eab9)
(k 7 12 0x13b060993499594b94a62334b196c5c64864a1ccd9c92d0eb395cc7c8fc8420a5893db69731756c5899b47a78b1a44c94e45f2529cae63f1b0c92154628c9caa51a2531b11a64c5d222349ca94468b952d3cfe22f53172418b920edf2b19241d1c292c920d534f47898b2539091a088d9cae63ef7))
(br 81
(br 135
(k 7 11 0x4b43ec9d5f14325a45ce448b064e286a7877149609ae4e50e2a8957aac4b63a529215062a7ca160f744d044b9128ac744494a7cd7c8a9f30b9c91f4ae228710e23911a7c5c234a5304d223460a5c77548459ee60d24349367144835a25722a4b911a25e83394892d4853925ca0a229cc541aea293a3a7ba5b070fac14183de869cc55933b)
(br 143
(k 7 12 0x1c46099a892a44e512b923a9ca54669528d2524550b9c9f2504a94a4f92be4767685ce6b648455d044bca41ed57394a8a09f2655ca442fa4e03065b4d44a7265236b648515253394a8955ca7c8d95246e7245d3b2829ca562ac9)
(br 123
(k 6 11 0x534c182cac214a94192264c5c9c9154e5220b142c55933b20e17e369d91b0a9418c548976455931722a54a724891564cee9e6f0be9f1124285c9bd2222b1741992af)
(k 7 12 0x4aca7cec1acde2ecbf1b10602f93f29a7aa4cd35976083324d623a649acbf4f27c96a62af8a89f29e35c7453d2ebb90c5c5d9398d98210a1b4c141c5c8da9a9c98222e4315d226496b5d97e9e2e47ca8243a24b1272a09f285a4485b255e0633e9531b304608579834d8adac549771742d3f27))))
(br 65
(br 169
(k 7 10 0x952c45899b070c18bc8457a420faa91524f95e855890766c542a5824542a4d6c19088515e48ce5072229cc552a2141455ea9589211357cc6c8a9f32d66c3c3250a25a894e49157822e5f44a1442b053e2731b242c141c8da56326524a65a3252d9dc5552f7)
(br 161
(k 7 11 0xa94a96266c6c49d174492745d832110e4d96b1ed5e14445d5e89304a9908952a485588b1276a92bcf966c542a444a2a60d7e368389b2228aaa6762a44d9524fb044d95e255624fc562ef7048c753b9c95f45c54cee422bc95a6a8ed7c3dd533b83844a54b925aa908554ac62a13689244549ac90a8e8ba76f7608cd2c5f30f)
(k 6 11 0x10b2d222a94a8f92a5623060a444f966c6c57e362a4c18bbdc888974c4c18bc842a582335f24b60e4acc133460c86230f)))
(k 7 10 0x27c8aa0e93a1eaf3245492abb26c224911229557854a2466a445795264890a45129587aac48982a7842ac4c1939524ec8aa427bb2d4a0f966a4556244c94d85c8f765a944b5155889898363909ee9f02f9969166aac66a6ea663)))))
(br 85
(br 96
(br 84
(k 6 7 0x10f0bf96c751523a8593b5189b5fce44de361d4891e61f110fe4491f45c4ecd70f3d8798e871274579d53f21)
(k 7 12 0x5293a54d3b09e244d741908938e265a757f392429c9e48f84b527a1a461e3c8a527620e4e9d315460714ecb41c53b275fbe443d8a46ccb3a832d0b3ac9ca1c3cd611d3f93e8ba1f43040cfa3ad5ccb50e83272562bb414b63a25e1e45c57d0d3ec590820ca49070fa0a3a45d3f2721f0b05fa0a9225a99a4e5f4f82bc3d1741b154689))
(br 101
(k 7 11 0x1233902fea3294e53a45d230323a9ca2f2113e5f8b13f89ca749185c541e68e2169d2367210b8ace457e368bbe522cd10ba089f5884e95f154c5214489d1064f9e6920714fa8c8aafd2106b51a7a90a46521e48e93e85a444c53b90a169d3367327)
(br 81
(br 139
(k 6 9 0x66d45454b4449922772d54c54878c557841d3c62abc8a99a3264e4f5525fad89f0e24a9074f5dc6c66a1e8aa4311)
(br 133
(k 6 8 0x12d4c53b4ac3255f3329254992668bb9cc9c224549131dad85f7c949276afcae2a3e45266695c56230f)
(br 157
(k 6 14 0x2a50349cde5fc1d1f12db0850d1250df32d19315ba82be6b12a4e94a57a09c42751283a3420cf2c52a4c913a294278ae9d3884f1065717d1a62be67219a8d3143caa6230f)
(k 7 10 0x7cc742fab67cc35150f932539ad97654c6c2f9f28a8f98da231f1f218a54c74244a98ea95150be274e26291af99c854c54f988c3c95a3e2a62a4e51f4ae1e17e36244a91e46688ece5531b095d06ea177293884f9f4bf9ca764f07))))
(br 131
(k 7 13 0x5f92a7317e858c99d95f33066a7353a788357c6c6684ee72cd469332773913b99c45530f152272a94a92b43d9b0309c9931f2770f1223ca7e663992d23f29818f92a4524f254cb425b4954c556282864a54792a49ca1e81a757e2565da1f4910f9a89196be4468f9236768591ba9ce59a71)
(k 6 8 0x4e6d2a90bfa3b34b4c84a1a1619a4a945531519a1214ec547cb36861394ac5495b36161ad1f22a9d915a9ccc8ac2d530f)))))
(br 79
(br 81
(k 7 11 0x46d2718a0bef749d3b4507cc9e372d23688879224a5a1c84329922a27cc6e4f1507b97e3627f2145622a91274e8a4a4296a258ac113995a2e09d4494a8710ef90879cc4493b061e22eaf1125ca1ca08c1a6c9e2b0b)
(br 96
(k 6 10 0x858b9273aafc5c953050ea8b921829cc17f0b938a50e21a692851e5364851b49d966322e45c889d5522a44487f54c5e420c55788a8f6a9c4552750a990a63177b84ad213aaa60a83)
(k 7 12 0x2ec4d8f95da14275725482faed0a631725483c9ee8945482a2e49cc52a4be7cac48287f3de2eaf42a0c878a57b85fc3c4494a3dbdd3a1ed5f112c525c42a96422ec7ba0c9b1314cd7f0b8a91513322a87d1ca3aa6f7419ed53111624544eae57e82939456a6127318b1bdce70b5d87ba0a852e48aac482911455eea941c1c3fa4e2e4b14184eac4c641517908588c74328f2742e2acb)))
(br 133
(k 7 13 0xb328e5739304524f93190e147396083190ea321421e56a9146c188c3c4a8cb22260996732cdee21e63122872723e4a9338a9489bd464cd0728298a928ea72c10612a69283acc43b2c318cea35fc548a8b328e3a5d8b33dc28e1ecd0b328e762770f2ecc628cbf1950f158885ca74214952762abb65ac43dd153d91d3dd27454de4548aa14c607b95e8551c560ec9)
(br 139
(k 7 11 0x1ee63215072868ac447ba0e45622b3034c46420f71b0f711549214548e91aa9338a90de46ca438be522a324e46b2c7b887a6d7e18c7b19c9151b048884f6b6a4c8511519111728f32cb21e47c844c6e423e62a850873c8cb445724552d7ca7417caf3d9158391588aa50623c54c4449f06a332c4e86f235462152e63143908f965a1d76b115e59936166a94790308f5492b15838a90b142c5546c9)
(k 5 9 0x152c90b328ebe628f7a18879ed1d5485943c62a864fcf754a0d631124e4851547562cb)))))))
(br 102
(br 91
(br 87
(k 7 11 0x1533aa2e4cc743da6c4a932ab101658f94d889202166728b0ea65a54ca22ca90fa99139879158e8264798e94cea9555ccc8b8952663a3e47b4d8990878ea5557031171ed122549923a0f71742e72893384aa94a6a168ba2602a3236147413e61e1d5054543a8ca1d62a895c9335ac42921455133b58905455521a41d5131d0a24751b43d1341043ea6515c851548754495f5353b34c552a83)
(br 143
(br 89
(k 7 10 0x9ca94174694887f0fe912c696a3c8b1964e5ee0feb1ce65a875299458d2d43916548455357cce49692d43b2d22ab172548892156254d410fa328e2f91a434c6d22236a93aa5c4c5721fa8b4b63a0da38a1c549de1e4e4438ee3dcbea93a8414bf1b0fecb05d3f8ae46cf72fce5228d)
(br 81
(k 6 10 0x276970d68d224528a5215f20cb4d44c0410a3ebe4c62250e3e4ee1948d4588288925cc655d0429a6531956f98da444a88911287328952443ea1d5626a894e444cc40e3639cbe51a67)
(k 7 11 0x478794cb2c1c47732d3232d22ab11b7c8f223b313e5154c97244897535229b2a611a914767612e246c75323b3b658245f27922a7c88d1e62222479a6d4c29a79a09228aced362828ea951513232d22f91962648d0ea95244be1b44a9e47ca45375304d32c873b55ccc4753214a63478a54383e522cb1313e51a4752a7729a658917ca1d564c515534a6be53703)))
(br 119
(k 7 13 0x107154cd0f04ad334cc150b9093355e3217719176f9404f38da148e8fd8c951106295e68b90cec26e662eca504cc6ea69b3194d2248aaa44b9127c844d4e2a994190f10e9c8bba6c2d4611d42d0f51a242660a8d8692161e972162263a45a95e72d085c8441c6c4cd4341c553226642de721267150c71b52b2c4b5318d889414225073b908a50794ccc63a28c8309941ddc658a9265068726e2b03)
(br 135
(br 150
(k 7 14 0x85a1c465473b2ac99147a48872653b26cabb4a945ca32a4c544d8a32948542d0e5591524532f9117a791252917599172ac38a9485265f31b0a3528c521451a2451a96b628c4192e5b8a8529325b7c91d22f4f0b73b59ce44298a4dd4f4a84ca6ca35288ca14c55988526e38a95f2584b0d4c4c8834ad3e2b11099122ab7c8a3445199dc1c51841d6d2e56d492ad4a52511838c5242a4a2566f3)
(k 7 11 0x7c9e4af9322ce2e798832ccce20cf33c9ee851498e8f32164225c41c1cf27bcec90883254a98e89b3f4ce3e47ca0f1d3cc0c235415a54a0f641c760e7c94f4dd2b136599f363338a29654752b073e4f23cc2ac631567b99acca7a6e14b6d9cbe63616641ccdef11))
(br 167
(br 101
(k 6 9 0xab23b3b047c6c7ca2b434c88f5298c0fe91559073e491287154ca0c4b62ef30834b91b45c454feab4892d46d331bc7ba3d4ab3)
(br 136
(k 6 10 0x8aa42455219b99c7926e8bcb410a3cd1ab3a38f32ec20d324a91a1634d2ccf942d1cbe3cc79aed1f1b1660f73328a2cd8a8ace50620d76f7)
(k 7 13 0x4553328e79c9c8a841c54d23f4f27bcec23c9548a0247445519a694d8ba45660ca6292b4d418a32548393350d538aa657645c78c1de64cc8aa36b33cc51d1d519e7272728e97679c1cee202a32728eacc1ad532f8fe8312a2871554d174caec0d68d2ecb38bbccb72d12d41c41d0659bde32414f3272a3a022c4f95d94754d32829e72d8d8f92ecf30de48976a328e1e648cb4fe4e4917bace2e85)))
(br 71
(br 175
(k 6 8 0xf94545dc1c8bb2c32d4a222cb9891d83d8c8ea228aa0e3ce4e8b0837e865a0cf393883c4483c76067907ca2b39888993e60649d971b)
(br 183
(k 7 12 0x3cc83548cb4cc151d2069d8a579c445dc964d87eacc658d2839dc5440e3a88c1c25ab32eec61fa32c86b39d9031e45296c854dc5c818428d258cb5034192d40cf35d86320a8acec41e3af34588ca2e4c60a8d22ab11e6a565c9c9d84d97659cc62e45656f7)
(k 6 8 0x4b5173dc49d77032224ee2a2ee2e45489939177b9a482a4e3de2220cf78c87bace2e851112c699c7443a77159b93b8b88ca0a8aa6445a964ecb)))
(br 63
(k 7 11 0x29b3322a3ce3b3716681a5b1723a3e4f388903839214b49688998c0e2f630449438aa0c2e90b3f512b30f390a2acb9bcec4b5321dd563cd1640c4568e12a5b79cb450e2b3b4188592f4d2173141ca1c559727115a89374385f2068e8fd88865cc6433711d81c1ec6485111071523a8ac1e762ac41d154ca0ccb13b41a06659e43ccee41d968b93865ccd1545def5f)
(k 6 8 0x8ea2b3b04cc557737103438bb1aec71710332c960cb9cd1cbb2fc6c525760ef3141de658c83ced060912baac83a36832ee072704467298c6d06f7))))))))
(br 85
(br 101
(br 76
(k 6 11 0x2f8ff2746d110f685c548da225562b3922a17e9d2bcea1d52b1d0ea49c37c6c858ff153ea441fd1707385cfe42266279dc85a3a829fe4ef305508d9397e9e0aa5f9f8554149f93fa3c54fe83)
(br 72
(k 7 10 0x12722a712369e5048d22a1d5152fc2e7e4d51d234919661b4a5b1c2e3e4851d13f858f7153fce41fe4e20c719aa2a17c42c858ce7e379535063e715286f10f1f4ac64a688d22b0b1fe7240d2d0beb1a9f1b075aac54e2f9)
(k 7 12 0x1e4414551e4be414fe8d13985890a4e8ccfd2d121858b1ce6326738838c652e2fcf31e62c88d9c45933ce51aa5093c06922868599446c6c5051d3a871529234851d32c9c2867f27643c2cb3159c8654551d40493a6a4fd478aa0e329d06785867388b18c26720e321397e9d4831fa93bccf295)))
(br 87
(k 7 11 0x272a941a741530122d4a26c834ec4448d52246791238ea1610c6ba0aa52afd2024194a028c5507194e88ec652aa31172428da2b53136f91159b9331ccbf0b3a94928699cdc908754566e9b8e85291b3a9ec154fa26d031587850d07859d52a99)
(br 59
(br 121
(k 5 9 0x9bc744450b9fc851b1218882a4e745153592177726a2658a54d3e5b0f27e43e9327)
(br 76
(k 7 9 0x1074551b22a8c92d25b1588888d3e374728e1cc9b8588dcccea1ec5252da793f9dc5507392360be3fa750b8395342ca4a763e55d43237339bc743c89d9ecaaa33159f84ac450796823519b6c45074e92d446370f)
(k 7 11 0x21620e8e80cfc23495276862761620c958c91520615666a50ea35a55530f29e13b192a53b87885aec88aa68591f9dce42566a4cd2d888952669d9dc3ce30707958819ce641c641318fd4d03339e52a12a4699c39cfc8fc6d52fd085c553a4a88885f1ece29d2941119fa1d7641ac6320e2a50719ca75f24048720c85a5552a3)))
(br 129
(br 76
(k 7 9 0x24e5f05f2ee42fd0fe3e4bf371212687b7e8671fa8d97c7f9ba6c839f2444f99b883a347520e4b62b0f20e8aaee92710790bf1b3a82fd1c83a628ec7c5733976950c551e364560e2ed473788ac1cfe222f92aa96c561e83)
(k 7 10 0x53d1f23ef90c59b8f950cc52a69e3e413a9b7cd0c45495a3896c54d6a987887a3487b141c52aa951c444a8be3f888aa61e20ca9519493e51514546a5b1138c1c11f98a46674a847541338f69b23447e364f54133a5552fd))
(br 136
(br 38
(k 7 10 0xc50c5464f65184661e594d93910f1925af938a944b8a52c48ac750e28d06a92764152d2fe9e27e87cec1ecab4f0ea2a8f94fd8a5f418791067f4da642a47928c90a663a1e4f62a443cf2752ec549323c99e1695)
(k 7 12 0x2648d19446a944688d52acc4c91b4fd1a23499132ac9c4e6234a915271438879c676c511a0b30f52839b147f4ca6c1cca38784d90c85a4642c573149b20e6ba99cc39a8cce21c3f4e6790d643aa5e602fd667e7321d7695))
(k 7 11 0x216a908b62ac49924426258e7e3c97c75051b1ab29899e169509ba99471b1222730b4a848d179ca5c8ca727ca44e242c28d239c9c5330711616691a6cce518a3588b4a732328d2a26cb19172328d32fd))))))
(br 88
(br 121
(k 7 11 0x4b40f2fd4b62e0f2fd88877c852d87885c46ea8514932c65ce63a0ee650e242a342351e77b2e4219454a362221f4321f0b101519972796a941119f9de9945877c7487c449fa1f2d51b1491896cc64e4b63612eef11a4193f3be92a90aa3f951938cb2468b7787711a5f10a739fa664305)
(br 133
(k 6 9 0xa50c58ea6413b0f3d86f839fab31114caec0894e50ea55781bd2744abc9d8089fa1c9d5db2c2bcf64b5113792d1ec24eaf9ca1c90a5a4e64e6f8084089fb2d1a429bc96a2222b3f65a1d76a3)
(br 139
(k 7 10 0x8886931a3c7e9ec2ab39328812348aa3cde1c45f3da8c4ea367e8890de8f2bd462749e8659ca4e8f65c043f52e294f63f4468cb1112e691fa40622296725b478af0659c8658ea3d96590b90e2874c88711a4286b0718a8cab3a79bd4628c21d0ab34b8cb4149c996650e693c5448df22346559a1d1ebb)
(br 145
(br 67
(k 6 9 0x832ec23cb28088c91a8f5d854c147bb1507110991ec8f2c851b160217c8f5d89fc649fc45032bd06fd0ca272a52c90527493a960209ca75df154150613b4f0558acfd76cb)
(k 7 12 0x223059f97c47482c04f70a9889fb47349968f27623d96ef20241506af0cb318aac54c54c8cb28c81a4e6324e96c160209dc653942a8c1f2854e98c9fa325c953050fa1034b63665d1e0a6291118b3942a650610aa31466598d050cb11e9fd8d27828479074f8aa65766f))
(k 6 9 0x7eacc59b2c8888d23cfd59846a9488995965911e8298a18a7b1668f7e888cfc153393f62a3f53962c3d464144ec559683)))))
(br 82
(br 121
(k 7 12 0x20339484a4a7246cb49691b11077908ef96a22970779092742d0f09a42d27359bc1acd2ef968439dc2352d37a548f88a8c3f846c452d5491d444878ff2d62844cb41be7f212224e65b0f85acc7888532c879de65a7485834a3546223433bc1de770b3d88d42d973f908879974316651b14828909ee1eef0fe448a90be994e443d3f45d4718cbe89518449eccb43c2e5abf)
(br 133
(k 7 12 0x9903d9330f0f6f75fa6c466da4650e468de2033f43cf6b31324a8af1bc25b599593b9c9c567071222549592b0f4062223e5f12d19cc62b89119d0f0f0771ad526f0be8082bc7ccebf09917c953388180abe72a3127b184e94e6619d462724851d4e51a5f27e6f599151128a99c4e52a4e5124e50e485331d01be86514493993c055ecb)
(br 139
(k 7 12 0xf64691543d034b4f71ed7f1123243d1a2343dd1b6d4651e1f27f51c98bdc7bb15193d88f088a36da7b8d83f9ec8f0fe7183acc8884d2be720f7114e6023151911aa908962abcce2369caa522a31f29c89d3de32099465394ec7493c057e49d5ecb)
(k 7 10 0xaf4650f23a0caf92a4ea2cc2fcf6712cc448ea32cb13247907598349f254c04915189fc64ef658af0b39fa3e7bc44a18274c6bf938993e5de2fcaf8cb2d0e32c32d1e37d3c2a4c58893365cfc5488962abc4062265a0e7bafc818809955e8dbbcf723))))
(br 87
(k 6 10 0x1038e99619d471704857e753d89505f25516659bc2a8793a9ee3b230bf918e633875454958ea1e19c3c9ed361ec8a9cc3d895454e71d6586f4e450d558ac3d470b)
(br 84
(k 6 8 0x11711a11162c8e3a871068b85f90c9d0ef4d97e75919ec838958889151c2c25d059084b8ef1d07790c169241c9718a7b9689518a1d4c53887f4a9ec4b8c53da0e22f3)
(br 92
(k 6 12 0x12241c55051065f91a2ed2a8285d9a4455771122acb3784e8be37d3d3f2fc3a8aeef3dc8c25d962370313181a35362445f8debb51c5c47d11459961394aa2b114d86f24432cdebb51c2c41622f3)
(k 7 13 0x12307132cc64387f3dccb3dc5c3151f27677216721c5372562265c2c8e921105909a67621e85a0f35255053165a22e22617214150a658fd12b0b31622f319632e7e32d1e5f8889c440c5f8da0c8f32c6588393a8cde11e4dc450332c26c87878de26c6f5fa8e2e0a383cb44ac444389f9bd46cb8584ac44cb22242885cb4fa4aa8de6bb))))))))
(br 87
(br 85
(br 81
(br 98
(k 6 8 0x11d419e4a50f2950ca3c6825048ec2e9242dde4b52113993d64288f7451fa60c75060d7270f64752735b04a2bc53e89)
(br 74
(k 7 11 0x13a56531448ce06b44a325d16f4d0ae9dce523410991e4b79c94d06f23896c9cef4c4be57c3935ce5230b10b3f5024c8f2274791de5b9fa894181ad128c9748c891a2b5f7793141d155bce5231d216272912643f49c9fb271c9e4be11d858557e9ad129f)
(br 82
(k 5 9 0x812641151ccc6165bce40bf39858992256e225df0f07722cc24089d4c8f144c0442cef2f8d691)
(k 7 11 0x859aca2a248e93e19677c56169924218441d7e2a49d394144189f2ac55fab11de7e8fd2727ec9ece0ef909947e8ef1de658ece47791b2a88920cc97ec9e6a23e1e42a8cac9938659cbf43d9f2efa284c9f493a16325fb5b0558783f4be894f885ce45be3aa2bf5934913e48b2c649f28c82ab2487a25fa8315f4193948bbe2a9d))))
(br 96
(k 7 11 0x206658a62a506359d44fa3a1749f54b14a5099399528a89909932a444893254d14ea0fa9b21e0ab454f8ae9743a9e52d8ea258a52c841f5361498eb1475448650cf150fea51159191599a06754cafc20d524c92305)
(br 101
(br 74
(k 7 10 0x1e4891e3412c440d154668285a4420c6b42c1ae62fd44a7c9d93b162a9a2b317e91520c91778339ce1640c670de9120d6f391e241cf146420e4642e0f39249150bb2124ef1444968758abbc2166f489e2b708bd6d06fd449331d)
(k 6 10 0x93bf515122909e28a882c54f13aa644e66a474838a84ce3b150759c89c964990fe898ec0d7e1326506593a733504c9963b1590a744e48917e998a881a1c8a88793a06bf4e8779ad22a5))
(br 91
(k 7 12 0x2a4454ba82890a6653137033aa44224448fb159090b82a6490a0a45d275044e6b71d11529ccd0343a942b939988a90794b6b652c8443d4af10a926487158e89102fce52321090c754a83aa498a1e2a63a5353948c56664c40de9144d045364e9895c22a4243c7606485154c490a2a22b330aa6b93a63411e24b6369c9fa98a0e272434cc22943484ba17666898ac750695)
(br 76
(k 7 13 0x5148191d299d47e91b2aa2a19432c553a4c51b1ec3c4aa890c92aa3a279df153a94b21039a7cfa0ee9d3283be1e1cd3e7d8aac48091b3f5154d8c946c40c514af2364bf4fb052b6778ad90f3269315999150c9474a2a3a989d6b677a02fd9184c63afd1153fc1d013be06bf07358898d0d0722a678581cd237e9392a62b371237e8792ba67211153c6868391533c2e3a08fcc5fa839cd3e95)
(k 7 10 0x42ca93143262b05112bf02aa244cc486471d4f9d55221c890773a8298b287202bf44aa54a20ca1a1677c853b111314d9312069190348e8a98afd3a1e483a2a23e7591aa5314a89f2c44dc3ea7d8a13f4513e43c74eaa90c93e9060eaa94543262b0390a74f6fd))))))
(br 91
(br 65
(br 157
(br 88
(k 5 8 0x4549c93164a14a92427e8fd988a93f60e464b94e46d2728523a9caa62a95)
(br 61
(k 5 9 0x224a918a91098ce54d90864c160e87ccc6b0c5448308f28f5695215b1541490b1522f7)
(k 7 11 0x1174441ad3144c843de622a4d71521e939114e54d90835c3d39324b90d6a98ad047ea42435117ba2e19478a434122e91448a9244998d67ba560e2423ddde35c3d55608f7242998952a5ef5d10e6b1524cc94a62f71ad2b5510ac9054a549121ab62a690a3b086b9c8a97e8ad1d4789fa9598859dfa9583848b14756089088a2a4893a8d2272892ea54348baa30c92b4fd4e6b699a1e2b1d)))
(br 169
(k 7 10 0x1ac8a90af723a9511e4d8fd3c494a9b151159b8fd4560e1a5ef314a944888f78a8793dc454c187c868a4444852a7bc56621ac5695279262504fd838612a4f18aa563a7512d27a6b13e4b522f72b721a29151f2608adad9e4b122a951125492a8a9ae3a15b2105f3053e48bdcb10f78aa566317)
(br 181
(k 7 12 0x115a1c1c968a2a1e6a8e94b94c3c8e91d4c62a484909fec73712a9b89f2624762a951158e8d2913f90710725af94c6c74f2427894b8ad0cd646d4340eb7170d23a8910b198c55430953286921d2303ad848c5c75060a2a5d4893f2113eb12364752983a628aa5458c14fe0fe26341454be9505e6092d505152fa7c8aa1cd727)
(k 7 12 0x24e7f3dc245127c921609051447521c289524b8accc7ba1e224c190888b04f9085288853acc6361f33326e8d90521e67451393be67318a8f9534fd29b0d46c64c548a9830593e0c24f5f56e0641cf9122c1b1a861acad4c498893a8b154c512215829f15242a0e8a91521662b118a42a2af9c18439635b0d74b0d67bd0c3a82e4a98ad0c309e2429536335862a24ad24456963317bd3cf717))))
(br 81
(br 100
(k 5 11 0x4567698ac45897c83a2a989350126c9e9294c49a1318fa4f5f4a50b4ed17a4a0289)
(br 72
(k 6 10 0x34b141f4be5c83dc8e2fcec1ef079d8ee2fc2d2a6f1ee8f817287a0a3b1fb5a2e2323b11215c7621d049cc767623f314ec5f0999c9de1665)
(k 7 14 0x7d2641ac7b32a24379631159dc2e9277a145293222e8590b87807739b5c7d0b14b172663a6544885ce41e6d685c752a6710a4486094a89214f629f1b04490a6ba7c5d1f0f94291243c9ed63047c94a1f5832785c041724c994793e835c5c8b9e5122148386b449e52a9f)))
(k 7 11 0x326628ec547bc1c2655f8ec3d1749c26275255e22562a7ba6c31672309219390a243313e462b0536485963dc8ac143091d3be2b2124248582174918a915486a65311d2b62a4891529b2cca24485454908ad2162a9b64ccc15a794c821ccb1d4a83aa2e7c9e46f488a50f2913d834a3b310694758ac118af910a534ea3dd1f629ec428f91ecf282b253703)))
(br 79
(br 65
(k 7 11 0xcb454891ee7b22a4a9ef07131262f7889378e8c52a642c10c187a2a18a89454c1909074a9ef292366593f4dcf622afd2a60e2b2ad2143aaa5830524e28b3f49d079989b20afd0757e91162d15ef230f78da0e3f4c55189d3f5963f5072b67bc6c3de37311fa1e34f62a8c8a927455facb44860d63a7915a1bf478b14274c51d69ea918a98bdcf62a43aa42829fc4e58a98bdd8317)
(br 81
(k 7 12 0x49c3d9824489ca7a89214952d73f49cbefd02fa44de32b148da0e484a1c5478a2a99a3e478c8890896587d195724ac7c514bef77e84a9ee6f0fa42922449958b231125c92a22a9cc5cd616c6f20a6b658951827ec144a8fa9927f172f82fc3d070456734b2fc5e3a1728b32c609f28b85cb060a6b0f2329393f62e2547d0fa4acc532534254f2fd8297e4f0b)
(k 7 10 0x414ca64882b253665d4c8097215ac9062d15ee2e60a6529882b241d5430bf457b9e53624f330829964e0cb1f7e94d972315a2e6a617307304ad858ad7e8609958a1fa0b9a69d4f62b5f2609e47eb253673)))
(br 133
(br 100
(k 6 10 0x1211ef152428a9ec4d8485df3b3d9673917e789ef0708ea65163d844a64828f69b39890ced66fd05cc55023f43d85f37cd43d9321ed73154e86f05537ced310145178acc6722929ec9dfa5f4050aa3)
(br 76
(k 7 12 0x8a9ec20b153d9944762a78878c74f61ee90ce425672f11fa83c9c49e424862a78c751617e574dc8c4a8ea568ad254f20f1304de753287b4d856c8456a3b1507bc555a3dceaf1659cc7ba0a32c56bf50e1319fa1f21203053790f0eb3122e56e1e83c757eb314a4a85f254ef8e82a8be1dea58e9ec3beaa6511d49e924e4efaac549c9e24ce2a67878f110e608819c9fb278085c9941ee6f32a7522a3)
(k 7 13 0x1053297e7b41c203194e642277193e62a48c4ac64f978ab4c10654383dafc54a1e2222b052fe0eb311945e72245394752715a48cee421f2ad0b31ce773924e8b97f1d8ab2c194bf17e2e1131d08122473395342555a48cec5fc5c60c14ae19d011014292aad1194e52a65a44de22a7899cad13932a450ea31151fa9510e9d1274ec05964e4fd0be5c9bc93c0546b1)))
(br 139
(br 61
(k 6 12 0x5197e57196f70ea2b9ee43c1135b2ac765a21bf4a90f73a8ae202850a93c486755fa6c2034d8197e7f0fd878b2214a931506b10bf54865c84f18c8892458aa5)
(k 7 11 0x15cf71fccb0fd2bacc658ad464c551a943e55a2435322b1d7e8a941d224c966274853f546c920e0bf1b41d3a6588121e8532462a0d46b108ac741b62ab17e8a91531102ac7532fd59822b1d6488358bf441b154614a40563270b22551541bf59687))
(br 145
(br 67
(k 7 11 0x41962ef232178ef2b9e2152c915e2a1df157b8f7454a931672ad056906f77798a54c44788992c64e202b12949395c9cccc4e92d23b214e4ca3c90703083aaa7256d1f273338ec55decb0f62cc7b5682bc9e0217e551678f994958e89516447527ad91d8fc049395f7ba0d6222a4563a28e4e77d6c8e916405471f106a2bdd92fd)
(br 55
(k 6 11 0x10525493a8ccb1fa46c48a8e4e570912b5462544a9971527265c8490d6e32548c112148a8d8aa50954c851c9e02262fd41506b11222a55a2b428e72c52a54a4147ecc562f7)
(k 7 11 0x3dc828ad7b9944d93a7922a42880bf4ef3aafc7b85fc7c56bddfa4d8bf7795c7b81d48990a0ac524282bbcca314a923aef5fa944c8909fb1d808c541506b10f7a194354899a37214151f4d8f71ef1b778ef1323aa0b6f47c41a8af720a8e877bdd05a295dfac9)))
(k 6 9 0x13340c3bcf68318a54acc87a2a818f71ef152c50743266818a959907112061628f0b13dd3a7b4182ba6566fd0ad20d8a20c87889939ee2c63ec97ea8c2963a4895a2b546599153f506cb)))))))
(br 92
(br 101
(br 79
(br 147
(k 6 11 0xa30d7431634550645c8bc55476b1151ae2ea384498252d1ec617f15a198c6083f4aa4eafc651e43cb05470b09697cf1272fd25b15b388cbf51582c8cb694b56505328790f2957888c9ad22f3)
(br 120
(k 4 7 0x13121c99d3d1912b1d0fd4ac8c3183ea1d471f)
(k 7 11 0x1174145192a910c648c63a78b12586307931a8c9aac4be9d20ac1232123335b87f4650b0ca912169d439191824653a832a69198c8b8650ca9d1566a8ca8e9f151350a38fd148fcc53f2f90711f48e8a654d4f313747e6305b191747c974c479cfc9fc8ca1a471543852e2e46d1748e0a83060d445f8b84e97c8741646a32629190748e6a41cc148cca1ecc18289d8a98c5dbce9efd)))
(br 91
(k 6 10 0x22d4a20d2a22c975689512a6712a7520cdb150874152e0fead1274ecfe47a0c93bcd2afd1321fc975688a9d4f320c23f538ca3a264874ee2aad4abc41d515439152b5ee1ed2a91)
(br 82
(k 6 8 0x47c2c8ca1739087778bf85c743bcde8b9394750e21e16610f3479467b90b2728d2068abbd0e25c939e68f10b8e91781a1d7e9d0ef4591e42dee24e85a3d7e42d46c1)
(k 7 11 0xf70875188ea16875f88742dee9d2165f9ee3cc7582b045fa0a3dd0517e82cd5278b88e8ef32a750e0dea311e2ed0e51afe17150a1ab62a919e63dcbf28e16f10f70f643a55354e831923438f69d15b0510e5680dabf91a1d761bc8745d062fc3da3c8b79a55fa2cc4c50ebb0a79bc875da8c4182fcda875da5445ab41ee169d87b8b842cdabb27e832461fd0b3be3a93a766543a762ab1))))
(br 129
(br 91
(k 7 10 0xb113b8abdc8ac14456766490722b5f2da544a96249e0a2628ad4d3b7ba3c4388392f594a9630f0fe58d1e588c12a4918284e68f0f0ca8a92d7ec7d0e4147eac676b31063d8839d90e14a7ea1d278f88ea2452a1ddea31ee8a88d8287bbc4c15288ec54244f6368f2ef08bce4fd98c7d2a4e4f1454ea9b)
(k 7 9 0x991629723c4c91558a0c183052fd322fd4a9b0ad5296264a8c82905478992c5058f9114e4a32c47ec15de2550509d4b91aa51057eac62e7b23a8b89d1ef3b8a9312948f9df2313b151de3dc9d8a8ad19d4aa39c8ef1e44d91a48dde9d0f6a98882762b3949c4aa0b2d1464a931828288ca64a762b3b12d8f9de455622ed7e0f33182c8dfa87))
(br 136
(br 138
(k 7 12 0x37a54bf3dc3dc1415c7b7e8bf4dc5c1953a8712a5188b28cca1469d5fc2c3dd16518a928cbf414f62a45fa6e2e3bc91a749d8f68eaa50e21cf727656a8c51afe16a51054a84b9067b264a33686342ca1a173b0ca874eac44a93a1948751832bf41d60aa9bb8ad2543aafd36060a8cca82bf4295465f87582aa69e9f13b26c589eeb328c4aa0cda28c7b9d5821d4a313b4aa0d52b7)
(br 126
(k 7 12 0x9f1237b97e8d1395197e5b83cc873593b4b183593dd3e564a32fc43bdc4b946b71e6439465f8c17ba7e8a65123a285b9e6624fc41cb49b8972ee474510628b2379cec7993e5b8f213e7325d833146c143c8f39b84fa167325cbb968739c8839d9173cc5190679cee7e1770b09220ca32fa7c41adc46d37c1a8e85bce621b40f2578289f7b9cc2493e972a42f97e4faee4695)
(k 7 11 0x27c45e9e77adc79a741369f2de8a5289f2dc4ba954626c20cf346ade0ac11e63cd2a518a528c5291a3ac153e28c41946c12cd6ea912a42c3ce9e9dce43bde7454e8839073a96f451669692a3cd7e1ec8951a95522dc3d89cd54329532d51a945f879a949f2dd474560c3c4f9464a89f514bb02991e51cc6161d5454ee47394e8a327c59add524148d42ca50fe5193641adc4193607348d1a9ba2a7d82f7)))
(br 143
(br 81
(br 91
(k 6 7 0x8722497096ce5e2609944f8ce1ec79268b5c04672d9f4648c9448fa0d64529a7e9a4f222b4d1e28a8b7393f4f695)
(k 7 11 0x58ce458bf4325fa26422de2a52bc2c3c52a4e9221e2ad528fd588fd1fb0b649ec3288ca16f15285b3262a2b4c97ea1c8580c27d2fc15fa3f63a29a98bf47ec8e8a1e31911b9aa0a52aa478c2c60923a29454d460c1662fdb188ace48dc649ca365693952aa42f85f268c11362e59c4152a4e97e46fda787c9ac5f0d634dac2f9f263065254a59c83292a8912a274ca5f7e90560c2e4e9f))
(br 89
(k 6 9 0x46cc1192fd3dc4e9fab111a870a5788658a9fa2a4488ea64c54fd828973244bbf5620b63fd3c46a1c46a6deeb7)
(k 7 10 0x4d9dadc09126ade76454f146c8a9e2b70613c6c69dbf6a66307898223465263057ed4d3e08d1953efd859cc8a9ee3c60e608992024e5158e89541662b1105a28bf416c69f7ec8c22a953dd05272789828aced6e1538aadc1e56f1b29a98a2afd3187ec2c1ed157e8a51fb0560a7ce63c4f71eec11157b8ad8289f4abf6469b)))
(br 52
(br 150
(k 7 10 0x2a2878f254c5c49d46414a554a7c5fa3a5d87f474bb8b8a9474bb8584ad3451a46177638bbc423576a94fc1c32a0a42c4195c43aed2a0e64197695588a32630520a8d0974187b39946954fbf44153e2fc4f89f85a8d4ac10b13dca38a845d069f182a332844c3ca6a2e9f2c478bdd4a132a6ccca68794fa8c4393221f3b45c877e915a6a0d2ab7)
(k 7 12 0xa8bcc3cadcf727e4582a5466f21dee0419b61e43147a6a1e8b083a1bdd6e2541b50645ac48ea1e56992a33de0f150a34ca1e6488b1e441a54a33dd6e2952349c529331d12a22d4b1979bc47ba0a8a8f721ebf08f56a8c3c57ef352887a8c45506f75bb042c52e12e4aac4588790f30f4a9eeb7418950834aac516414ad16e954d8b72548292af311558a0c42d1e43843cfe32ad32546fd))
(br 91
(k 6 10 0x2562a83883939fcb7a0e9b8a342e4e9f115195050f1a1aa695419462c5674f146ef10b0d73b519157b91514aa30fd9dacd630f)
(k 7 12 0x21ec120afd41c455ef1b11541a3a3f4c11fa1ea8e1f3b20e778ca8a883a2a9d4f84fc9d4a2649f1fa5713ebb4a91b3f562404572ee0a23c58bf4ef27def230634153e22a5da745dbc53220a8f10f5da6432a0a4aa7dfa27ca5415822943f64f0107d4c93f43aec988a541c59d2afd93a7d470b)))))))
(br 82
(br 157
(br 121
(br 120
(k 6 10 0x1536d9fa324747b878526433f23217e430f85a1c2b516951215261623c359bd0b8394921ac187a8c3152187a3a0d67b4b6320759fa1cb328e16bf)
(br 135
(k 7 10 0x27ea91395fa742731d23a4f51b2951b0451886274a322c73858d7212726093926445b0642650939df2d05f51a36528c82b52a599470b1ae4291242486864e49b92aa92931d10e9e8a93045495693218582a65b1110e5fca4b7873292852a616224d72177845c841de8512a77aa4d72d27290a76327b)
(k 7 10 0xb1a19433fdbc20ab33fd7cbf08b2751e3f88d2c60a23c52516609be17270cb8690d11a2547182db552938b322c7b132a49bc0cb59265222650a21a55415528785cfc1a4b1828b18c8692161611154a3460994588d6970859f982bf3d9051225954d4ec641ed0a39c2d96ef)))
(br 101
(k 7 12 0x22f314452d4a44696e85ce48b96e858bf939de49d823bc6f12742cae379dec156857e7e8d11b172720df3f3bd1fb1c640ca871bec647c8f1be730b22e77c75232124e8c84b63a489828f8589122d6e2dd2e2433f2331f558a3166b713f3dce6245470b27f193784c98285c757f15)
(br 96
(k 7 10 0x18cef26c31adc4e4879df031ce42ab15294877ab491cae4206b55bbe07051294e51af7216474308ef1ec3cf610731ccc469cc4091b0355afc9c885ce69249c2347d9cdb49cc2cbe11793a161a6da5f08d1bcab949f271488379c55aa3)
(br 91
(k 7 12 0x25288aa48190a88c8443e42f115b244959c8a3254214c6ef90821e514acccb321ea3147438a850e1ea30a39ca55e28b0994e4f12a63a28d224e4a1822d131158cdc35962519c44e52295878a1c3c245130377cb44a9de4d82fa4546f7)
(br 86
(k 7 10 0x8b3dc50e520e281a8c953de72910e27795f42c7bd0ca1bbec25647bc5c45865235ef4348c8499a46465664654650ca1cdc85a324668695458949bc7f26c9cc2def1503122c45d0d0e47d4625222e330750d2a15d0b13685a64a1ca5eef1)
(br 131
(k 6 9 0x8a9e30b12210b37c550f5895f4650b216715facc0d66f48a8c39a061672b828731e254cb49d5f82165f26a4546ab)
(br 136
(k 7 10 0x42952b313654a17150f64b5df0325a4e8a90f6ef9090b25aa98ac742fd3a7b8993bc85908bf1ef4317f0b8a8b312aab13f559de5f9ed52750ab22e8626cb34288b06d214a94384e952b12fe16b347827557431565997f0b4644293aef0b39f8b11de6b968b14e9eea93d88a86d9c9530b152ab13a2a556454a91125be728a9525f85d25470f)
(k 6 9 0x8b3dc0e277859b45fa5a7bbc41ef0b5f9628512746442c2cbe38a7410b2f89b5b9686f7baa42be5f46a160be358c26f5490b40d5691))))))))
(br 147
(br 101
(k 7 11 0x25a42cb7a0a143ce42464439e64fce5622724e6023aa1c9ca023aaac9f5fa7425a875b8ef10e51871216a09ae425f55a445f8a3a16ab4885fca45597ea4a42998e95a48ca30715353a42afd3f151164793e0be77aac4fbccd642c778beab0e29f5184c91aab27d7ec1)
(br 81
(br 121
(k 5 6 0x5f3bc7890f47583491de0d65f0f135a7d6e2453928f195261f2d)
(br 79
(k 6 8 0x91c1d3929a46c69a391b8b857919391e34d85cb431929536d61ac5f22a80dac9c8f98d98e8e06543ce432d36171f)
(k 7 11 0x15707121275562752d8b9494b6173925a2163615691d048bac4f90854593a43e5b0b9c90b1f247c0c5b9dc859a583010b78d87c9bc7cc5cab14745cbe87adc87c2e5a1945f1f2772ac80982469570b8f84e4be35aac4e54d8fadc9d03bc7d6f1b0775b9568bb0606911163bdf20f93786b55b0606305473e49cc2e3ead)))
(k 7 10 0xc111f9990131adc60a670b15a60c8c1a5e26095742895414c12c65af3045a36853c55a2068d42d050732153ebf608c150c42983035ba6c29ab741c5fa0ac19988da6499adcad20a4cd435fb048e92d85bccee2fc8da6414d8fcb50e2a4914aadcad091234771223f3584ea048d5fb0606ab)))
(br 142
(br 101
(k 6 9 0x47c5cab27cb73bc17f394e8a32fd8247c4b63e875b855a75df0313eaf96e11f0b2de2e2acad264949329d77c84254b1a791f4391727cbf8589093343adc51aac4c8874eafddf15)
(br 129
(k 7 11 0x2a4c526c8dbbc0a933922a39c8a32fd323c539568479362fa8d8317096ce50e12e954d91f26c3be5a8751adc2a6222dc4ea8e7251d8213aa32dc57d435fa6450c9d5fa42c1a491b306022249920e19cb741e7288932a94a8968a34ec4451c6ddeab)
(br 136
(k 7 11 0x4a946a9152ef25a5b6727785b94655d0442cbe7792a7b0359ed2b2d548ab3cd490f6bf139524bea360c3c1e6955484b956a9998fe2ac50cd6f342e1e12d7990b91aa5df211235f8bf3a8a31161de6351c2c51a7c32adebe0a4c3e1677a8c28c9b85afd3222c9d16e859df2d13a96aa50e0892f9dea329277afc46d2d54a555715)
(br 143
(k 6 10 0x10b4544abc48a8f12c566b71525596e859f242c5ba164d07b5b91785a55e225aa92de2aa31565b8ab2de2b0709b5f88790b2dde24d2be3c6165f40546c1)
(k 7 11 0x9ca7521133150a33ce1ec117e908b778842e0e77a8c53d0f3bd46b7152242a9a49de3c4a19df2912b19babcc922dcf341c4796e42d461535b79c3c839465b8b72cca4a9ea38b90f7996e723cc55879adde254a542f879a165f15295878f32a5dea310f85a0e216f11530f79afd3222e23e1617e1ea3202a19172930f85afd832d)))))
(br 120
(k 7 12 0x25a9f09f5ba171f16e42de6872164b51f5ba548592d8b89cc2e3e12d8ba3eb72b485a650e079cb616994ad648b885a655a2c7175b896c5c3fa173f79c8427c3490b0b8390b60896c641125f96c2de6bf09f8ba168388592485a655a42c2fa6d82136245665f14681a556ef7)
(br 138
(k 7 12 0x1971926c0c12fafd37172423be0aab20e608398a32fc1cc196828cde4f93f439df4b12a2f9debf2a621d124cbde2227cb327ea3932a30b39fa1c77aac21e7220a671d68ebf65c2c4393623ea32c63627c82a465a0ee3ea8d821224fa8c244992facc7796703146659bdeeb7)
(br 144
(k 7 11 0xc111f858c182b2c8b98240d6e65a448c9322651965ab43dd6e47e1648c42c2ddf2b2322351940c46a32852322156ecb8b8598339225f255471f27e7b98219d3a1bc8d48b2e1739042d244b48d21d0a39b2e169b82fa14438e6cb8b81cd0a65c1465c2ddef3)
(k 7 11 0x17d373bc4f96ecb25a9512a658be3ce324d91f5b8f377a8c2153e798f31e68532e72b10bf4e98245e8620a5f8bf41556c17788ba0a8da4448cb4c15bc0c4f865856a346581add2210a9f0b340d6e91968a9c442fd360be858cc8c8188d4292a11f5323597170cb2be1662e8d42adc17d465b85f2da85888489bcbf65c2e722165f3bc9b9de9b32d82f7)))))))
(br 77
(br 152
(br 91
(br 119
(k 6 10 0x81a141b60a40cea8a87baec7b95c8942a6446e5a10b2d2a6fd456224451b47c4cc2d4653442a2b3999915594456a69dce48aa76f70ea648ce15ca999c9196a26069510320d0a10681c151ac1)
(k 7 12 0x88a648890560a3427cf7609928507d0ea791b488a2a8b93e2c6969ee4d8fa15322344fa1583490ad789fa40d0a22b1f23e79a593347c42aee4223f0382cdc305114693d3dd0a28e8ba1460c1421582f74fa0ca6a728894d3f47bc4506276f745d461e28aa5a8d8fc7892246d92a32727ea2e3f6a7038f842a0d3e95))
(k 7 11 0x10b23e77b042230b77afc3044391f370f73a97d1a1d57eb31e21e63e4192aad12a42d1742a364ed030f24ac7d5ac91fa25622304951ee7ea2a20d831156a7c4e84f9e49d0f2677e83abbc40ceb212fc27c791b5fb0509f7e8f217e7517e6736a553223f2141488a06830fd1e49d46e3e95568bf4549383397c833be0656c1582ab))
(br 142
(br 96
(k 7 10 0x45c9b887c46425faac8f91f56a7c5248346adc559465fc545f8a38b85265abf8590f167031123c8794b4fe1e61f210792686781afd5628c794cc4194946885d24f2146839e88390c3c17d1a8089cc0cf31f5b846a5b210e654afd3ec5)
(br 138
(k 6 9 0x2a454a64b7106ad16e4c8fa3255a15ac94ec845b992a31fa8893a3bd32bf15a3c5521eca95f91b21e8fab5924f842ca2a906754bf4ad15242cda995589493244d5448cb4f111f48b256e95)
(k 7 10 0x1fa3f57f0b1fa8dc5c10e557eb248d9fa22275152c5908fd5faac23489265fa788a348adc2563e7788fa073956a361531b4b45593e77c86223bc8f9de40d1f5593e95099a793e77c84314758091f4a91140ddebf7ec8c5b8b72b46496ea3488ab4e881ab5e2f9)))
(br 91
(k 7 10 0x952b49121e4e63e256074115a7e9a447cae1231f2b4d22368547c85cb48fc0d134d0fa0d285a644899295518649234113b879a49fa1c544d5222b62a4e4892b58a0f34320c22e799ec0c246724063ea342be420c94c151a0be791463c9a487a027740c28e774861e4fa0d8a4850513e792022245790a0b0321e4fa4282a0d0ac1)
(k 7 10 0x1f29915a7c9828d15a48dfa22a91bf4c14cc2c5d82762a91aec1a50b91aa5fa48c4199315115a1be55a871237e95a2b4829233c9435fa15829f1f248c4ec542fc9f91a2a997e879275431f31f12e7cc0d5a10f90901829dc2fd21469f22368d82c0d82ab))))
(br 72
(br 147
(br 85
(k 7 11 0x30417d6e60ccc4a91a455073063a04c6c65f9ca9a9585a8c4055951a7a2dc27672a6a8c5183297cf941a644bab68a0de534aea32b425b1f2fadc56a0f1d4a8a0c6cc182c0c4853a22f21224948c14fa3a30643452a88ece50118359046b0499a2c84ca0859ad833d3a88eca5192649f4862a2171f1124663aef0534481c8aa8935a7d2acb)
(br 91
(br 101
(k 5 7 0x1d46d2769ac1c4690e90a5d150838a8874bab44b93e95)
(k 7 12 0x770a6198c6256771f2774309f96bcc254f3968f911e4aa5e06bb112608c1428891e45d254d221d050694aaa65a0554c95b45214c5272a6a550581a0c53e36086c1c89304ef0f9d86d30477115a08f38e97c2543ccae858655da14be9f06f15d06254ef0f968c125a449f2838c560c3e06404c525464a023e98a4a97c4a84c9f339304ca649de3ea3))
(k 7 11 0x1f28fa2ccb1e643a0665a5ca910b48cf396917818f321d96bb097628879de2fcb42fa2f030becb5d8f342c771f43ba7481a2e79a16c560a8c81881aec4292aa354b2422462b0546216a323683c8c1950af309551887a55e6975d88d982a38f895455212349092a7924679a5c8ab05969f)))
(br 101
(k 7 10 0xab1663a95a13256d160687060a7cab40caa1debb27c81aaccaa32be5b8b330456976b78b9de3bc2b52e44967179ac845696e27cb745cef9090b3bc9f23e77aad471508ace51920646d2d9ca2aef558971298aa0e5d22aad089ada0e2da658ace56e95)
(br 129
(k 6 10 0x152a31175d966454655188aab50e455de28c8facd8a99041a64ada2a2a4a9150be45672a32b5deab02ecca3aa64ada289da8c77c862a106792729da8d8a455072b4236654b4c98ace52ab7)
(k 7 11 0x79c3cef45ab443acc314953261ea30f34591511260c3d0621f215983058a0f7394ac3d46b713220e9959915568599464abc43cd2a2b5672114645c556e146b7609a40cabb23c87acd32608993058a0bb79add2a19451966c524243862bbd461467990f394aadcef2d16625515558ab22ab35b8a29de653144c56e56d2355a5454864a556e77c5546455822768aa8c4f96e55a560f1f))))
(br 138
(br 78
(k 7 10 0x10b156ef10fa1a3e3be06ad03250f9dd0c8fc8cee2935517665282b111254aac418ab2fe92c981bf4157432fdfa17f49858b10f62b68651aadde107552b49554c445f82fcaa3f88377a25560ef328b339588ef0a25fd545d97f2d1434864e2fe162b50b7799532cb)
(k 7 11 0xfd055329e23bcb70bb36b2e5a99050caa8888b9cb2d623f444b2d560b136a0c9c993330fe155766489933858ce65b035ba546491f132cb788f91e299324aaad286256223be060ad9dd0ca099303a88b728688a565aa9))
(br 126
(br 145
(k 6 10 0xef47c32ebea791140ccb7788b8fa54779398fb14a78cb4f9571532d4e63e1122252aab08332d2a62ac49ca5aa977d9c1164ed5d7653e4e1565777c8431672809394a939659de40c589194eb2e4ebf)
(k 7 12 0x47ccb2768f997831394b56e9dc0c87bcc315623cc4eb2d560f6a09544b56e65096c3d06c551a2447e96266069a823e5fac422596abb19cc8310b9bbcd034acc4468c55895a4c44b9e245d3b81955321d462cb552b3))
(br 120
(k 6 8 0x2343e6868fa06ad1524c8f92cd5a50d034aadc194954c82ecca9916e54a565af308faccaa2dd2a3e47c91f4c9555acb)
(k 7 12 0xf92c44cb140bb2dcb5e688939272a3445f29d12d9c84bcb5e68889da5af344566a9032a656e3bc77ab477c442362e273271329cbbe46cb4e85b9d491a5553030654c8a32658a10377c8c88a5d5a12a62cb4972b481ce412e7d2565af318ab32222b4f3939393cd1177c8d523bc48cef81ab45d9523bceef3444939de1deab4493598858a34bb2724cc9c448b258932ef91b2d3b21)))))))))))))
(br 121
(br 122
(br 135
(br 96
(k 7 12 0x90a3b5b59a5c488ef3ea8c4e92120e59a5d525181de549ae964ba74868d68553b0c3593341d0620c79538a91ec43c2d7e9f06b29c3592d3dbbd2e1ad0b2044e61677890a5a6b549ed7ea50713144eafcef9c8f247499c448ece41de8788c9c9eab32d1375b8b3a186b14b50c51d6e827d77c85121f461a0c51a428911d4d5334b57e216bf9b8a3c852d77a1d52ab)
(br 89
(br 84
(k 7 12 0x893d94f2d08e29c83868a8a3483107435250b2128a338c920a8da882a26b19a893dd6c43aee7e0d653a148d216899684feb68d1764728e27eff21eb68990c949089d4fe4b1124a2acc933852d06c32ac9099a8d4e8c319b4f1ff5b8d85291a472b2289ec244d653b265b39)
(k 7 11 0x42e932d24289588bf0969ae728d528a356c225474908730ce592851722ac5ca36722dc224469ae4a53cb428e4a2341ad1b5b29e5b3964a442768da0d6e27292a251a2925ca3449539adadd2e24556cd055ce61656d2519a8889d98743908cd146a59ca240ba3dac4cd92a229cae51a9d))
(br 131
(br 150
(k 7 11 0x5d93e50d564fd627908558943558c5ada2429d1a50d2a48835ab6a342b244a88d58858aed0a6695349066d0d5611a66d0d7628c549ed414beb6294bb1522a4c51ed4a28ccd5bd6c779524a91a529922151e62a9e7739)
(k 7 11 0xb904797351928892e64e3bd2788a741ee4a0bb2ac7b99d1622a906b9283cd242a4d647c9622cd04e952a313acd93813a710ce8d5597e549ac5da3e4a146b72ac8d2a42fcc6548a32fd1a9d2b650d762a5862969d2a4c5559e63b39))
(br 82
(k 7 9 0x22c46c2c2a4f7430ab1ec6b4698a434c5ada9c2231d4955206b3daa65a52427556891563d896d254335aa642ef12d07b85ce50a08d55ce53a1ec3595642c6b3d99c9d0d623487558929de6b3dcb552bf)
(br 159
(k 7 11 0x27cb718ab12a44d4b731436aa576274a98585bb0c7b1624e5530b14f11a64a1cf61b586bba1a3c08f3d9e48d9c972172972241e4b9224d6c3518cd03da14cd44c856214620ca361a249723a90a4a24a9d9acbb61925649ed52ef1522a4ef58846aed3e2145ca7c3bd0ab10fa23b5b42cea11e35c9592444a1a547d1068558aa4f6bf)
(k 7 10 0x272ab2dc4b51b9caa42354613b391524e53b2115228e732d55bbc55a1677952a705bc35061768d2a4b724e5b93b548a941ac51e08f5d8f651ca5d9cd68d08d51892d452d3daa57e1114693b5516e49c90ced3358a3c9692da4933929adde2dc8690d2c44e61a7b54a9c519393d8a3139969ed52bf1410f73b9093b5065a16f398ebbeb697))))))
(br 144
(br 130
(k 7 11 0x4f92a3bd4a1668d12d52bbe926912b3bd2e20d6625d2a17e598cb5ba4e5454977a154b2908525d4e196ef55897545273bd62215827905fa7ece2fc83869371679fbbc3beb2a4cac1cc9f358bf3bcfa20ca786d6d2e0f64fe568f13ba88a4a34c339bbc56cf6bf5287717e7108329e1a8512b359d5821f49592b97a7e4727e20e5e27e8395c3566a9)
(k 7 12 0x234a9afcaccb11b5b94aef25e32ebe295df03065a06c1938a91531d30ca1a62224792a4c1869fc6094e888a986a7e6e4ac95b044e982b37f9373fc8d94160c444a8594b54a4b66225b47122224fb4160c0ddeab2965488d296a986852982304e743153018b93b32c52966608a996c5c2c4a94b8ab09d46b2d4a2a583370b14b87332d4a2ad82ef8189d03da35629709ca34a94ea9452926c116660d05febf))
(br 141
(br 100
(k 7 10 0x2c447a729893146a9c54d0b55bbc47895a3d622c5668504c616ef5593912a51cc54e3fc85a8c46a1a7fa172f4156691139479373fca729e20b4f9fa3c2565212a7d9cbbcf64bd3f272ff21b3724e1ee6e8f1fe9ca1aa707d8087d9cbbd2e041a160b4f3fd66a9)
(br 130
(k 7 10 0x19a60ae453d113d91141aa42dd7223d523049f93ea791ea98882dca99fb36532b0f24a52230c86a5d521e452ae43fcd220d3e61aa582a714a12246b357229e91151468ff53d22cd9492f0a2ca65608f5192bfc1bcab28ab4aa28394d3d52b3)
(k 7 10 0x2732b12f9ccdc52bbc334b1af8a997a4e2a4b7295df0110195849e6262a9cb30c553c069e5543cb152923b3123b0109c9135f2fc2dde11208d2fc34c53ca9c1fcc53c9822c5524c59a832623e98a10b9ccc52a58bbe6eab)))
(br 129
(br 100
(k 6 11 0x2cc1e6722ac98a9cb3a8a44869072cc838551fe97a9e8510e7559c96a2167252570d9caa42a50a598b3858549630729c46952bf2ce2f2d)
(br 95
(k 7 11 0x2a4978ef2a2ff05f4eea30746a74294b39789ccc66e19a5c9413ca345293a2529d1e662ef27639aa60f2512e8381651b2920eb91073be532d04b83a167792d0b917e0f4b46ce53a23420e6746ce52d548c52a5831d08da88174cb46ca53125298d153a13b294c59a4753160862a167918a858ab2c4f3490b34e98b292a65b17)
(k 7 12 0x49c61962292b09829cc1e3a2cccb8bd7c2a2939533b839972f051a72a98ebbc8ba1a4c64a9484e9830b77883ce424a589fd2783a7498966cd1273fe3ac1a08b311a5888d66c1c65a6e8b8c319a49c73589fe0f5f23a564314f254d262f4f13185a3aef96aac166a93065e29531305de4c64e4a61b05)))
(k 6 11 0x149445630710720e77a5697588489114588f2825d3ca7ca307988a5d7225c3e91a41c1d5305088a17316582351642c8d4ece52913aa924a889e454c1406b12a6f1febf3985cb60eab)))))
(br 102
(br 131
(br 120
(br 150
(k 7 10 0x1774f51adc2258a25465a456e254349968d5da7c928e2489274a453c85c9e72ac9e52aab14693824b146b949290aac2cd61c58b59348b71163b86b51b141fd668d49d0b44a945190b5b85b1c47f0cb93c2d564152526a5ba8685a557699)
(k 7 10 0x9f2aca545d2313b13ecb93898a6424e7d4fae6470501fc6b52a1692122b70d65997ea59d85ba645986b1fcce7ba944a932ab818ab2cd972908d338992669f9eea59d8a52dcb34282dd5194a94546523caac559765ba6606262b91314693eb71324aaac55acd9725))
(br 135
(br 136
(k 6 9 0x4947bcec93a4a20cc525494db6766b09db693916e7932aac3169ea18b7315432784fa3446a76dabb12a92835a74f7b6846c744acb6867b)
(br 148
(k 7 10 0xbb1de548a92151a7b1de5b89d2544785b3ea644ba4576558954d4528a7a6576ef3dcb41664ea35764dd2755c0c77835966a50d2b712e5191e42b0c2e93242a36da12ebb1acc52cd221065289d4caa414a6b4ebbcf73b)
(k 6 10 0x1944319c79274f7215252860ef435da7612a16d8b1dadcb42ec6b1763da3c5dace4a27e2acf265152328a93c877469ee3a2ac26e38a3cf227c694a88f53d32bb0ae9aa86779ee5b49)))
(br 123
(k 6 8 0xb317697a3c9f1063d83d9972908d4b4f7115292511a234e72d18a2a4c539c453ebf09f2a6921969913254d264a29465adca99485b98a9f08f5b9254b58a990833daa62305)
(br 129
(k 7 10 0xa92c4a311ebb2cc4c8a8a651a2349962892a5296dbcde26294c945153b11222aca3a938a4c74a6a9327af854a349123a99a7cb4feab0a9418bb4ed462761132d35a8ccb5284cd454c5325718a54c7488a3a17c7394a3556bf)
(br 130
(k 6 10 0x4c441cec18a5b1ad52948852169998cb43ea622629f5894a554968aba89f4418ee3ea5b314cb2c28c4fa2d723b8b12a5062642c532832e662294a9358992344ca2d8a17254cac9faed1f11)
(k 7 13 0x972b0ae5c96e5b256a330c8b16e23c9f589ad0b04c9fc6b5b962cb065a75325b8358d2952e53e4c5490ca8f58aec27c8d22242ac51627cb16581f4c62fa7c27cb68f03ea7d96975dc8c2746507f3ba344a9e5238884c9fc3fcfc4c4fe35a74889e44193f2365883216771966b0d74f106216cb35a7c2b88ed2cd60f2c51f44c93a771226b859bc628b655c42e72653b8550d7252aa65659fe5aab))))))
(br 119
(br 135
(k 7 9 0x2dc05b62cb51aa30a93d8a99d8a30bb519527b96cfc3d87d3154628d632316e485622c67a2ec56cd64ed76b79687b2ec35976b70f65d8d6b1a4a5c1ed1e216a3c94d61ee8630c479ec969ae52242969ac949431219d9ae7e969ee92a5)
(br 130
(k 7 11 0x2dc7d2e4bf4ccc40f6935c94a2530318b2d01eea296a0d8a4ac7b47a4d5240c81893a659649cc56323098aec468574badd3225c919964c53f418269dd2e99589310c339a468f2621a47335afc34932cb5285292b4b9ac25a9f9252acecf68f27e4b9f55321)
(k 7 10 0x2a44ec35ddd6e295531b0a911d485264bac5fe126a52c6021963d9461e4b949ac441945555494951ea981c8c1e4997e84b532a32a40d6a31129396996a58588927451885a8e6224ca391a644b656358898585f19d0b2166b51896c750b65a9606bf)))
(br 128
(br 95
(k 6 9 0x10b1fab9314b3274449110f29fa55fa5492d2a58a9f12d246796293a1ecb354aac3c62e9592d15635c0d5212703628548b2870499a489acddc4fe5a65d8e16a5)
(br 120
(k 6 10 0x40d568312d4f94a8f16e0ca3ac750b5c956cb03fa0aab4884852d4a4de4ac8e919a48ea2e9f9fe85a254ab3)
(k 7 11 0x445628f2cc27dfacb16e4dd520b15da3c2c434a951f2b32e4f2d13f48c888f62a6461ec8da0649c8d8b374185484893b033fcdc5052688a5b3f236ff5987927c96a44938e29d25aa565aac93854c46362e41b64ea94185cadc368faa907b54b1424d522234f62a4e8f9594925a17526a92227fc6d6606952c9d9705)))
(br 149
(br 95
(k 7 10 0x1facb16523526788f71ef39133517ec5c2e4a97b8a990c1429446acc52892a353aff1272f908a513a930c552966ff8ec0c4b5464c52116652ce52628d0332cbe26e24e7f2d14acb40d0e196a52cc4e54a9327ea39dc2c3f4f2295214e8c52a65a23b431964ac2ca4a620f69f16693a7bf67f11)
(br 130
(k 7 11 0x13e27e629907b4caac98890adcc5a4ac4819234c52627c6b4c622b907d13e485fe7b1b69a4467e4852d3de46a9061a956e4c46289fc86bf49589111ec88a5d720f31111b444f6692068da5a978a59396c46841cfd233692552a4d528f24e7f9315b94a16f49588990f29f24e975cb2c2428da48b7236c59489711b4ba4d722427ba369315992a932d0931fcff419295251b030fe9fc4552b3)
(k 7 11 0x24293598fd65bfd11172549963dd292e47baa51e24d2d08f54a529d3dd67031fa16e494b3548529528f4c64f2d88a5c7f892cfd234c4c58887fc8e06152fd0c39fa9f110c353cff0323624aa948e06ff59898c9c4c64f0b0f2fd0b33fc0c3f646ff65aac5c94a598b38b848dfeab2ce0627eab14a9face16f1)))
(br 101
(k 7 11 0x5cc8d2715659bc43dd7e0f2bf0953caadfb170b1479667885251e1ae52a55f8b34cc939ac7f55c0c0a52ce6f033dd1a2ad6e1413caae4f1124e2244f9573108744a957f0b0ff485264fa925284b93e811274f9274ba3572485595455504f1ed0613c7b3b92d3dd7f311273deda3da3d3305)
(br 95
(k 7 11 0x1724ca4c498bb286938bbfc4fcf749a762a65b05166559433154a2950a2cc2a4f6a0d0ca0b165b0f12f909ee31444acc28c9344d8d31968b33de770b1522cc2cd561acf62cd7743152c508759c2e1e2a49f1ec264a93da94b37bc445990b4ecff4c859cec7b81569294a3512549ac4c5130b5289d23446a627924623566a908d7fa655703)
(br 89
(br 85
(k 5 8 0x12696ce44de07290819fe6e415119f903a791110e3d8d70310e25b47a79de1e24ca1c0dfea9)
(k 7 11 0x11b49bfd111ee49846cf6ff0f68f1bd53031fe97172618892156230cb1548c34e8b12dd2e0f7549dca791254cb42ee525c90b54c442a65a4a53b0346c3c0629651aa52465212222c9146a4d7214a499c43dd1b3b88f20e0629e7fc0cf746d266d036a4c5b41903444b243d3f206ff0b649d3cd64bd1b4fc8dbfc87a374f3ba35530514645cff49811af781ca43d83f9ee6e7b93b22dfe1ac7b87a254af1))
(k 7 10 0x4ecb22e6622a58b0543c939ee13e879ee8649cb7988ab0f6a962c4441552315625b9231333155c0c788819ec11a9d3daee1e4b51116254c0c88a2c24e071b1273de223c606294499213daa60b3b2222749981a1e0f25ca7c9982849a7de24b5114baee6e8f))))))))
(br 97
(br 129
(br 119
(k 7 13 0x13a969ac588b135c1c28cd6c10fa42c9caed1e29cd6609e4254f2255522e43ca9cb1988a948454cb429a69969526f52898a4435a358305152262874e9072973153b24448fa24435aa49ba7424aa4a56a7aa48935cb54a23a929e49ca6e9d0d72d83835a94296235511a48c158214f51e5b2b13a05f4a9e48996a8c5288d82b0662ab)
(br 131
(k 7 9 0x1775f4bc2a4deab01c4a754cbe7206b519bc5d8b396cbe4ac906b23c9ddd64a13b37c95ee0974aea32549c35a1aa997bc414e28ca746837a9d526b9d8a949d562a42a559928a98e9e43591e23d1a29d529d08d14ea93586916e7947cb5770f)
(br 89
(k 7 11 0x1931b4692f54d3c789292761fe375f4693b46d6e4ed0f14e6f0b69d956325058d9fd5220b1b85cdca2a5f0121e43e9e1934b1930b978f7162324ff512dc878de244fea90c996a730b9bc943791e12141552ab1622a60b4d3f8c128aa90f6a8b265e495214f48da42c93c4489455488d60c15ff2b)
(k 7 11 0x49e0a295e20b74a9762bf2d58a5c48485a529152c143d92b1ed0b52bc66e8f055c9c49d5687c94559314692f3c4c943d530da78591e30d0f29095523e4a1fe622acf125254a361b5126255a372708d2acf1529821e32f98c2e6e1e249d563fd2ec110d1adff5b20a788aba78c9182a8bc65e49cfd20aa97fd3442eb296cc656a7))))
(br 136
(br 135
(br 131
(k 6 10 0x4eeaaa1a544a8bb232a79acb312b4396a1499a761ad5d0ab35d9e4e2e42965af72568622cab29c9c9ac469593caedde9d1ee2348582b04254a720eaa29c833dc95a193b12a46aec1552aab35966a9)
(k 7 10 0xa90bb42d0a8f21654a86a7044add0b4290b54acc478a752820dee9d08342d6253c83358837b94e8559c6420d521953a307434a89d478951524292b4125a65448570a9566969d9aca18d647aecf60f6a192d484a935a344e952ab5293d55490d0c5493a29d0a529ad82ef))
(k 7 11 0x7ecad0726e10a4aa0e9e20e2a48da75074f7b8972cc98bbdfb190fd9584aaa5219b860a0c9894a60a9e4e838c10d69525aa5262608954c656fd77aac10b21166a91315cbf65613ea914a59841c34b354c866e2cc182832cd53377b8909833710a5391e36921528a929d832b938c1276a983823d4b2b05ccfcc114e4292b3195bf5df05))
(br 150
(br 131
(k 7 11 0x2ad3b0fa574cc6b29c2b2953c84aa0a7d54aec598a5358a72c4f2549824147d0e2955d9a4519121ed622b94e2333b35846676a7232a49f4464953c9928f50d768514e1f44951a429ad5242c8b16d4a0ca7d152851192930b35a95462a4c91532582bc42cca93c64a0fa2cd0b2f12a27d0b310d65dd3e325ac3ea86bb0d62c4a94186b53cee1ef7)
(br 135
(k 6 9 0x52a3c224c942952b311e214a7528549a4a793753d3a3594f53a15671907932576255562b290aed3a13b3d9126b1553d9f55214e85608a18c1214d68d2ad4aef)
(br 133
(k 6 10 0x13114934a94528a537cfe562966e8f182234ab0f78cbc54a49c7bcde62a70c9489e224a8d54848a9446aa4f13484be32466628d3c49bb250ab30ab4a93a54849552ab449821a4304d28d2ad4aef)
(k 7 10 0x12b053cbc0faa997bbcf623c7d4c52714e47cad2e092aa4a742cbd671914a93825e5f5b3063a097305067d0694ba3c97ace37011312ce6e11e59cfc598a3ac86998d7e562543eaa4c106f34a9442cc5de26e2169e8f1924dd4f54ace3705))))
(br 66
(br 135
(k 7 10 0x26eb3182a714a42c419aca759c640d7792cc5755146c36521aca72ec2749129eeb0d4d6330720a4f6522953d50e428cbbc4651e50c1ad4b193054e2a4c106b46a95de2f68b0fa47cec8cad66b06b29d52bb83805554a9e9685c945290b5894b294d611b4b53c656749)
(br 120
(k 6 9 0xb314a598b354cac2cdff190b3127aba9cde9b89b9eea52ce330b0894654a2cd530d15a5494e11956a2d4606b548a999c943594e9dc9e0a15325152abc65ef07)
(br 130
(k 7 10 0x14f0d4945460e59c64868c19b93742ca759aaf1b125435319792f05d3de5f4959852a3c47a1a98a9cb39b8979fe9fd2435a63579587b304c914a29662731825d77c848ca6225ca4cfd319583ecbd2b4fd317791912ec92a566fd)
(k 7 11 0xb3434ff1675726246d4b4c56625c595664b9072f868ef236b37fc844e60e236ff5990741bdc25e7ba0d662cd2efd13125c95a367bace3212e3fcf759c65fa26e8f09d98bbc909fa57deeb38589cc660ec9))))
(br 59
(br 164
(k 6 9 0x12520e52d6719059b2616166552547fa96320f759aa60b210b36487ba969fc960a254970ad2a65eb38cbf49ba1625cb30aa8588b7fa96320a352c649f905998a97bc960ef1)
(k 7 10 0x2cc60c342ccef85c84f70954192efd0539672f3bc539de59c2e42465fac9041c1d2514f4dd671b548a90a99bc6d822ccef1df197e92f25eb31662a5062a4a73dcbbafcdc6094a98bbe4305166828b3859372ce1a0655194b1927e7b8f754c960ef1))
(k 7 13 0x94a330f1351ef5d514ef8791b3bd2b828a720d1b0b329c46d46530f868b341cef43e32a92361df2915220ca70a982d46530d87b04296323261a0a959cdc528a729582ef87854acc5298225ca959cdc2a65e3064e49ca99fcac56952528a929d82ef82c8412ea723e0a878a72a460c3dde4c43da5453a5e32fd1195c83ec1d461053de0e8312b82acd521166b0d62e53745a3c8c90f90acd4af1))))))
(br 127
(br 101
(br 120
(k 7 12 0x254ad2622ccd23ea6424e7e9f5314fae40faab2b656808b71565ba6441532ad9884ad1a9959c842252a16e56966872fd320d69f2b4b35c8b90bf3a8b72ccaa991722cd32ad8084c92aab12aa70fe45982ad242b395c74264b913f271665c9453ea360a25e9126259ae64b07059c945b966854c88521c10b4b43a2c91a0e989e4f756849caa34c1c4f96e265162b4b77bcc52b19)
(br 126
(k 7 11 0x951e4b109598ae40da4e982898e89d2243e9e646ab0892e49d3063a095369825c939262b94ec76464e5258bafc18327988b3306564c44993eb991c142b434a549d0d227573439182e51a56c144584f9564922d3b3d8f7274da9598846a756719)
(br 144
(br 140
(k 7 11 0x2450b230794155a4e87b1cc912752a039a654e5689920d627b1325897d0b312724889d0ad14e694697e8513a999885597e9d053d7d1a5fa1497a661aa508d328992ad4a13258a0c8bac64595b2b7174adee8d4289c87255a953ab3)
(k 7 10 0x52a6ab33bc21532afc34938c1274794351a274797781e61a6510349d3b2525682ab24a988a514a60d7d25296afcc42164648ebf0d4685a48d98a74a577afc589665254a48c4197e4588d2ddef3111ab34c8524fa29d5186c8c588951f53256cc4f213e852628d2948685fa148d98a658305))
(k 6 12 0x13924a4e61a9d304a090d48d3a60aac5394a035ce64a48e1a2525c85f4cd46628d272ef4e85594f0d60afc98c142729d92860a361a2360a06d162859888359836cac4ad0abf52ce632f7))))
(br 129
(br 119
(k 7 10 0x257210fa98c6cc114a5487ea73314ea8230455d2e42bf0a6a565292a62113674c642c914e12a7d0a546992a73d85fd4431562549e44c6429d15225572495631b499414f42fd2139a9c4e4998e87d59e429355c8c0f6b12a4aba89822946094a6b04c95a54a5ca5a49f421562528854c8b13c89960cc64305)
(br 149
(br 89
(k 7 11 0x182304ca2ac853d1562a458a429d304f746c8c3049d265fa548a93dc9d0bec146afc2a4fd8d8a915192a4491a367ba1642c9129525527e8913f47baa454a36422535d11b2160c140aa99294c18ea42f1)
(br 95
(k 6 10 0x29c2751a48d317e98ab10f754646a9121274c1468793049d7e87914ec162a4c0f295224997e8a5548fd2a53a133311524ec8d1a0e22fa3582ab)
(k 7 11 0x15a5896e54a5c414c9548694156e24c3e9227b55d345696248490c156e46d5127557310aba883eac4ab2e5fa2ad8a24c9d3dc4bd4553230831ed1a2a4fd14149b04468c193c860a0c5529ec2a4b9234b2358c162a4de211a3f5727b648629fb3d0914c4c1a0a0b270f14849d52a3556a7)))
(br 134
(k 7 10 0x14f91a346495b82858a0b5b2ee46a9246c50f664957431213dd925444685554c8423642c14be0a495294bc5b854d455f46a8f218784cd4490a7424e0ac112f60b141de42a991acc2ac5d2653a428ab608a76284ca0cbb13392aad52bf)
(br 89
(k 7 11 0x12f48d4312343aa44cbf45f90ef127721172529524882a54a48aae869785f86f21d532f0f655d0c5585fa65764bd53232ad44788489e28d0f69caa646f705fd46464bd4f50e1e9d0a927254972b1919925060b1b)
(k 7 10 0x5546b1924ecc455a945caa427662fd1e2c51233de6245cd6548988d6b97e90f3c58b5b1e20f12754a7b87844a44a555d0c6289d12e4eac45897293294d625c194fd98a1d764c5234cc9888d52d0d56bf)))))
(br 73
(br 120
(br 131
(k 6 9 0x1f523314428a762c6453869549255c94b2f27222e52277390923c9174b8c81b67ea52e64a950e262a4a172798cafc549724ee5229cb998859a34a9a48314b39fa4494a92a526259ae64b05)
(k 7 11 0x48c628d7191ee254a53063a1727b0d67ba96334312124b050bb8cbde462cf3f46676b31825998a4cd3b9285c94b4312a5c94b2f4ee32bf1525c860a957e2a4c1182692e4a51726088d529ac544d252b154e4955114a8b598bf2428cace772b))
(br 95
(k 7 9 0x13b251823051b0d14a4ec642764a21495b051a25452a1452a76321627924652a75df2123a2764648c732e64a25c5d87b25cf24953b2f11a6290a4e8952e6af238c93913b192a2b91727b931a88c560d2656fd)
(br 130
(k 7 10 0x2cc9da36106a930656256a959bdc21562548549826918291276a55384b91a91119349621a51a850ea1a51a52aa5662623ea5c5886b549ec55a95df2124a2972346e9e11ba7c65662c4a92e460a62314c134972a7132548fa5cace560fa974c498c8418a692a27d589525cc8ddefd)
(br 140
(k 7 10 0x4e952276a952bbc14aa92145d97962b314e2748daa506125548a542d448da0d66f70f64b869244a55387d16221495549ec4e90a274fa972924b956a577892a743e8d212e46c6d228509d3890a55a9567212622acb73e8c5348974c572214950e6c55392f4948524655e6295778629f44bd3d0e2f7468f732ae566fd)
(k 6 8 0x47448c6c9591b77c842c5de12b46d67257b8988a986a9c5492b46acc54956ef908b9172b314f2b3bdfb23)))))
(br 66
(br 164
(br 89
(k 6 10 0x3242dd17052c64ad1719232fd11a48482cfc8b52bc40a9358b75b2ecaa22d4a2a35b2ec29e868b8cc3c8ca56538c943c95c144e562538875dc6532f7)
(k 7 12 0x29ca699220ab72c4fa16ec9988f14658b2b04bc85626b0fd484f74c8c554898c84f75896c5893e2628c9df21119628833bcfaa92327886b90a957e4648cbdd0f26321539ec569620a58cd0d4e29c35a94fd465de2960e8b26212e7d314909ef315f89892f2177a0ebb))
(br 157
(br 89
(k 6 11 0x8296243c6422c419924cc94548a72ed330d828b3ab76329c9d08329ece8b8cc848282a4d65d907670f652962a78cc6c4ca72504546b68d9488313b5b162a78cc3c2425522e4a22e32f1)
(k 7 12 0x49e3282ac482adc528835bc1c58898c6d9224a98c860a1acbb041ac6623d85696e7d4b94b210973e8b198bf632ef08c9df213dd62304f75289923443531909eeb141898c8490a5d76bf106484e6484f60977ec643d9172121a98a42735884851a4860a4e5218c9ed4aa7))
(k 6 10 0xb722cbb21a14b5b3c4fd3de32097978c591bf486a63215dafc0fa5fcc60a117014c6362ec8b12e98bf445c9c1f52f1b8cbbc324f1808276b72109dadbf43248d0ee5b2feb6f7097ad8e280c6e32b3)))
(br 157
(br 52
(k 7 11 0xfd1625497e1cc8b538c12a56721025d5252d245893260cc64229c4c642c98dbbd07082accbf11a5397ec1948c12a5ee23432566b717e2648d538648a746954a5077adc1566a990c3411aa90a72ce0a991de29cef3c8aaad12e91a629509159916a59084a97e59a645f96645a95e222d5112e22d2aef12a62a9dfb19)
(k 7 10 0x46962b72365bbbc7ba1e8da9c909e243d3a7b982bf2322960e2c4c913190c142c4a5908b712eb17ec65de8b0a92c52e232fd14a5895321778c110d9090d609eea95f84bbf4c1274a9539ec2a6322ba9c92f54ca4296731987905153197e854c150f099a896e0b75b54c344893a2a54b199080a582aa67f25465e2b3))
(k 7 11 0x2fca72cc25c952951987a966b0a72967243d82295e23c4fd3052e46492a32f126721232f70f7598f78cc3d522a4909fa3bd82973dc7e9e23c4a964a42a7a59ec8c8fd14af1598ad2c4a53f5de06982a96a583a2c2c42ce3283a36a26091d465fa21e8388b8c9ec2550583a35e2266bf27eb307d91bbe42ab))))))
(br 92
(br 120
(br 101
(k 7 10 0x2342560e4bab4439074a88d42c83c9498c65ee26b2316f2511660c9e0a5fa644be0229e98cd4fd82882a34872473f0c121e6a8ccbe1a0919fc76162fc99c1482d3e0e12e60c04494f24ac1c20e60c04f30b11648c24e63073c83c9d48d60c164e9f)
(br 129
(k 7 10 0x29cb34cbf43dc9159a344190d17649c960e1ed4f49d4f2f28a8e82ed1a3da9c1ad1ab39283dc960f0f14e859761768d42dee0b382a343c9d495498839ef254750b5b85519c494b6f752a3c1f4954990b4c8a92628ec2d4abf)
(br 73
(k 7 12 0x107075808f792c5c4151a48c873a88d2a54b0d08d2dc5b91b25838b72361a12aa5c1e32466167ecc43f64a3292a11b0d42d4a29cb30957eafeaf1d20a858a72168f9592b12a82a2c82c2e0f2707b47966828a8a7e7ba3cbf466164148d1d44fcf74797ea58693f1772f1ee3ca3c8cafe0f3b)
(k 7 11 0x12753c1528da7ace1e1ecbb1768f29eb383c941170f42d4b1917e87a1625e5fc2c22d4b0f8c88ec3c56b24990f6a193f5990b5fa961a26a5496e85a4f050994a94b191ee3dd532583825632b720e545598688b156329923a2fd315661a0d68b8ca94d33b))))
(br 126
(br 130
(k 7 11 0x53d6725024ca746cf646182ef4fca6d3d2795c44978fa4ec2ed3b32e4e8f2767d918ef1df5746c47a567789f23d97274b93711b9dcbd67190f232cef049cbe322fe475707388cfc5da062c49f65927274a9232af193e89f25c8b1768199c3992ebf1263d89f659e449b051b31)
(br 140
(k 7 12 0x4ec4497a4c770d23b92625cd6a710e5192e12f2f49bbc4ee1e2649397acc27e967bb2c59897ace762368f11b47a349712f25f3b13b4f46acd2625c45cf746acd972508304bac46b2ecd28f116234f64bbbe762fc93a5c2feaa2ed1f23106478bb7797f318888f3bc5dafc4191b4797e779ed261ee93cc42fd624fc8c4fa5d9695)
(br 100
(k 5 7 0x2573929e93a767790b80cd42ccca9da1625cb32752643d2f11abf2ce0725)
(k 7 12 0x494ef24c9f0ca9b966659de871961f5267910392ac447a56445de658cb4fa54929de24c77c0e6211e950934abbe228d16629c2751ab38190323b4903594755329234ac45df0f1358b8a2c444aa6b019193508f4ac45459583c92b12349bbd3a652924fe02444cb77a563a04cc0cca4ac74328794ac46620d64ba62930933591d4ba464be630304e8f3174f93f48d3158b2e4abf))))
(br 96
(k 7 10 0x3bc52851d54a577c0c59bdc88824d1aa5869111d44686b42d462350b43835a3526a581afc2ce764ed038e8a1967458888b206a31ac1eeaa28c4b9ee8b117781ad1ab717e46a944391a3dc0e1b0f13b32e522dca9888869df29046ace8a22c7b1addf118782356e54c44a0cee36505292baa7caca0a52ef1df3181888a2ccb137539de95997550a6c46566b4c64f05)
(br 84
(k 7 10 0x4ec2948d77c442dca5888ef9dc6493a9e53c1d66f458888ca4ab34de770508d8884951e8d49895a4e0a5f847c4488afc52a0f059dbdc8ca0a9284169e7b528829ef0720ab320e2356646486a33393da967607b529df5514a295de414a583d745d83da95de1ecbb83d16230f14a4687ba351e235de41cb307b46a961e294b34acef8286b42c43cad7f03)
(br 78
(br 129
(br 100
(k 5 8 0x1079cc342fe7207b97cc6a32512583c9c2fe630b15551652ef)
(k 7 10 0x145494f7479314e40968f92d465e8d0f644449ce51aef0b138a162867b162b30b1a8c345d8b13dc1d1a44446ca5df0f09bcc616554b124c87778989d465a9483a869d95ba789bc2e632546832d4a83a624449c9970d28325afa344e63a48d3188bbe8a262652c483a4c4752532a94839078e841c1e1a32c6b12665d8d4f9289ca4a8f32c9998a36a2bf))
(k 7 10 0x119324235928ca022ce1677a4c514a2a35de3be33112222824eccb9cc3450e8a1accb20ebb5fc451a2624ee4abf8585fc44cb22217ea5495974f8cbdc4a5de2728d869398c846a95072aaef2869394349e0e77d16230f))
(k 6 8 0xea4aa4b0f20a415ee4345bc1cef87d14a2a0a11b2520b457ba4ccb03cc3e4a1de8d43c77c148690f14e59cbe4a77b268b03))))))
(br 82
(br 120
(br 157
(br 95
(k 6 8 0x11d4150f0f62cc7b0f6c592c1c4c9823dd513d98a1123ba4a7b54c3441c0e27f1ae0e7b2ac64479324ad0a4ac95cb4f73052641c24d827bcad4613f3de432b26f0d10d2ac64f70b)
(br 89
(k 6 8 0x7f08b90c350b1263fa17052161fd0b82c1c83895c86164ad2342e0b3f054a87218688b21d211ae330f)
(k 7 12 0x86845c661e435ee3dc8290320644aa4aa9690d7b9ec42d2a7ba2e6e3dc54c140d6a92a92f7bc0c1bc5b54c2e568f1297b82dc14f754835aa52e21a7f132a4c2c928bef725446a16349ad1611af70eec1498c524c6b42c1a4d649a168b0be12535aa4de87bdc4b4713792f3b86912934a350b2fb054707)))
(br 147
(k 6 9 0x4050b11641480a1f4355a9c4b6164b60a2168ea3cc181cac5589784cd66172d458ab21695cb60a24c96c2d464a5052932f12b2b34996c2cd707)
(br 142
(k 6 8 0x2fcc114e5997f65153010871acbf9fc2c958bf9b85396627f0b5fa64c180cb43da562350b5394353d0f59892a56a942d7f03)
(k 7 12 0x18b2b4644dd7e0fe7b91a5f5983591a5f9ed4e3dc7b97f170c553cbd270d24a2351916f494289493248cd351182929128d31519498829ee62c8c3157f174665b070696296e4686924b4323445cf6448b3304d2c5a788b9a434b157e30492a575125629cf6c597c0c3de2e29e42a48bf81817d7f1705f5fc1e5a10e5fd448b17ef714e2560e9b842932a77b84297c29cbe99051dfcbe695fcb6330b))))
(br 95
(br 157
(br 123
(k 6 9 0x10d0e25899641d0d43cf743222214c194896c1c539970d9ca34c508596832c934ca748590896cac5192b36c96730b24a21a359054b6166f9590541d0d10a3bc94f6a9)
(br 135
(k 6 9 0x4344b5212a8714ec648588535acc43496bbc0d653c84ab194290d21a1ae325523277cb55222294d5543435827b)
(k 7 11 0x25b2b4641552d304f625d96ef2321cccb7783d8d659955521df3160c1410a519969d3051a4dd522643ba76330d1192a65a197194e90d609051970d9f844a149305924c7b42b2ddf0b1515487794e3be568514635aa65a1df291373be1699129469523f888cde16b328d3a0d70712b46a1629c368e72b62a4d8303)))
(br 142
(k 7 10 0x32d0142c1128d9b9df1106946b043be22a90a8aa4ef808ef85cb42a3254650b549821de297398ca74c1888316b6a19ac858994e6b7190ab4e8359ed52ef96c3c1df452232d1df2915685893286ab32dde9924a43455c9492b2d1a85ce53a4e49c92b92a343be56a8d54a48ef95cb5522a41f47349b149587d2566ba48be65a358303)
(br 144
(k 6 9 0x2c8d28d3bc658a3b2d0b190cb4b8779ec77cac8c89377b2d0b05077d2e5a6586924ccb608519964acef07b4cc965a5f0b21f477165328742c2c97a864684c94982cbe16214c10cb97a65df03)
(k 7 10 0x4450d15695997190449eca72f90f0b21a889258589529c56e165f11a58a16cb8cce442d260be42a4b0b9691909b97e730b3be2211e3bc6423c939cc2d969d0a732e1a88a16c108bc2dee31488bbd0b96897d4495956222596595194a3488bbc08792a2f2d4c843c949bc5d2f9cc2d3a1a42566949b1432cd28d08123556519263bd3743c2d8303))))
(br 85
(br 147
(k 6 9 0x12d3590b2f92a82c1c10f35c0d221ad3a4850560a9c818909c4ad15311152c146851a741ad46a906b51cb5218ebbc82a7e1ac359194168e8ec85decb)
(k 7 12 0x10742d050a58e72d85a0aef2a26296e274c146a1610e9d25a82b05df0321642e7e32c5dd330323232ca3c0c609cd330b77c848894f3be5a0be4ac1c2665aef81842d973f0a9808b7234a986cdc40c1cca985a06994465a1531191bbe422a4c120e2a5df2d09d13f35aa5de2a5663054f110a91ae4a53a0e77c0e1f1d))
(br 75
(br 101
(k 5 6 0x57d272dc4c582ef24e77888bbe5a14f2724e77b060a1ac4c517054363321)
(k 7 11 0xa956c54cec58a2c8093b82939486224165a4bd2781cac8c88b23282cae4ea718211d2c4d75f4be5a2b73b1ec8b29c60952968b72a44ec66763048b939ae1f0720696a3646d26126539632120ac14590343c4acb456e1e4ad5b96c8487242306073105895260c16424152d8187d29e1f3b3d9111530f13b87c649d89dc863224ec111141e7693aa65a4ee1e4708ecb552609ccd6ef))
(br 70
(br 135
(k 7 11 0x4e93712a97c95527b07b97e760f754a3cf6458c12b73912aa9139525172708ccb4a95194945cecd7071195261625aa949cd648488aa44e91154cecf6232399ad16ef09cced2721516a709cc0d224e51140d3a15135c95524e529272a708556ca79cc34968859c95213a7110aa790c6676b3)
(br 140
(k 6 10 0xef1669b9df3b14e2a5de4de0b2706594f514289316653a745994e8525ecb9cbdc32cef05f5994e77849bdc6b659a50a2da855d50d19632e0a4e61b2f08e3989d65842a2e0aef9d92b4ec98b2e4f21)
(k 7 11 0xf714e7bcac5494927651926a990bbc11e59aa6430d12b9c9529dc1c20e4ed4f95aa51e1ed4e4bc97d444ed275f2a5664bd5f49d9624260d2460ca45193b3daa5df0324212d40d669121a9388549ddf210909adde24c6b65b06524ad073bc3da564a5518390d44525598428f72177ced5305)))
(k 7 10 0x27d2f42c466173b49c9da0696a443492f42d320d22ccef4cc2e76938a73bd2321093a4d4e779961ec9f1de629a65224f2f42c314f649c93cc616a74cb041272b47a0e29e6b1ed0b7796623d07126ef2563dacc3de0e778359ed1e59d4c20e7b4ad1e7790d59c2e76a9))))))
(br 72
(br 147
(br 101
(k 6 9 0xb781a5d192628392a4050742c4ba0eb756bc41964249426325909fca0a3aef818958390749490cc616ab)
(br 129
(k 7 11 0x64a5a8daa4414c560992a70c9416568dadc46cef414829acc55490530482b154e9312377a0e183053c4c995a8c9192e13298a5dde25a971314965e8d3260ebb2469898212a82d3d0f5389897d2525a9583856d1498c949ca421c52596a542666260c15deab)
(k 7 12 0x5d856849c6d5255c145b9570141cdc87a0a243058c8215764f956315272320ac180a9c7892d3c4c18089688f9fa5c96cc44c449b16b2c182cac499560992ee762cb3149a5cc18292d15723156c187bbc92a0a8c8c14291934853a2c6b2ac9b8a3a7a86bb9685490b5bcec82916314f29306b5488b42d6e55cb5e307)))
(br 129
(k 6 9 0x2556f070953156eef054a732f468a977c8c1fe0e12b2d2beb3a9f2377aac9292a598ad2a65ef10a7132b3a298a24655a9c7893a13254a36a2b3928b712f9489d2ce728d838bb2dca1aaddf0f)
(k 7 13 0xc153966839de8c88f232b341c90bbd6f0f14e59bc49086292e46ca483ce5190ca62a661e21eb7789dc1de83adcab4a98a405072330f044bbe1e83adcef2d11a928b3328ab3a98a4350124685bbe4229cb378a4c4352e8c93f4350b3bd564fc4c95b2f25f010959fc2de2cb)))
(br 120
(k 7 10 0x2b49faa4c112d5d84b8eaa949849ced073715a12b2d40c49a3d532b02aa55561dcc154afc4991a276819553211a55495521530356acc1549fadc42e7eb34c8992ad8225e809fa8b091cbc17cfe1fe0285cfd32553055acb)
(br 135
(k 7 11 0x13f48cc1092925234f7435d892aee460c554a333b4b503ada3c7e9563f56224a8caed3a2070d035d6cf681a23255487b2ad82bf02ed33030ef197e98255481a23411032aa352d464a8a2214f50d2356d1b5181c9552b316e2069d588859ed524b427462aa6171140d561fa4eab4a90f645ac488a7254a924e5492a4aeab91827444952953165aab1565243c8ca4ac0d6225a95549eeb6ef)
(br 126
(br 140
(k 5 9 0x3591e953143165f311064ec54a4cbb479574457e2c4bf658cb0ca2a52a9377c8c32e4a2a58ab3)
(k 7 11 0x2c4a947cac4c952b30955893ecb1035887b54bbc9f895969114b66e4fc95cb5375999640c9332d2d77a5c65a2e9b8931272b12554acc15435a163fa74c144b2e7e40c549132720693cb496996152c54c623371121d4c554c8ddeab12622e896592f81891a173f152a59772f166445524b8b35dcde02444225574926458a5d03206254c588aa65640c81aac22323559113daa5debf))
(k 7 12 0xc15fa4c77cb4cb26e5f84bcdcbf498c165c342ac4eafd2612a628baa912e993065a13b2d65c0491895aa57e8c84cc932ed5262c8d0b9ba4e2fc2a4c585aad31054964c5558ab2b8a949c8ddf110b3166a949e4653d5609d5889d558b3a0d2b1ecb3aad53237781973146a169d3042ce4a4aaa45498252ca992c5c157234e92354bbd7f03)))))))))))
(br 129
(br 85
(br 101
(br 127
(br 149
(k 7 10 0x11b0513a2fe724a59aa523e7891fa0893d04f185d343f6aa0f2fda0a0a2164ad45e331129488992523e8994e51a91a889115f94a728d338539ecb127292c2c19c7d9ca34f21ec7ea730b24a20c9299e728d4ec8c8285fa0a730528eb414163e3c616879385fa0a5f07d3c99c82a4a3c85544a1d1ac1)
(br 143
(k 7 11 0x10b19a8a88d60d043051a247254553a09d85a1c3e57e8d52931455234a860c9c57d7f0b14af90f24c53a60a34eb391fa234952659a2bc95788a5cc49cc8d3a0894da1c19d7e8d60c743e4677892726c7ca35822829cc8cf92924c9e3313c9294e5414eab498879256721d53d2622bd4a48583272521d4f219b557ca3682217233e4919f2792bde291)
(k 7 10 0x4851b0c1a0a0b270fd3068282cc44e61723085b0662274919494d4c48eb064e24f0b50672f510546848a9f418d8a5272c114a60d5531939312827c91b55136a742e4623aa71123e51a6b2723ac2c2c53d336362bf391823cab49ea4617413c687250bf9ca8e3050593885a66470d)))
(br 102
(k 7 13 0x1360b35111d2ca3e9b23aa0c9d3a2dd2a4ac839258f8fe594690716652d7c4aa4a52c7d232908fd1d2b24a91988911231f4042fd1a8fd26462029d2aa952460e790875291a2c71f20e9b8758fd3522f91228e87f17e3fa0caa82fd1b519887f96c760e1059895f83a2a7f07faf93785afe5622a7f1cc3e5153fc74578f223498c2ce621731454f93f9d4399153fa463e99)
(br 122
(br 96
(k 6 9 0x11d414afa8e38d064f4f0f948912af1398593624e85ce53abf089a085293b21a3880a249ea4616ef)
(k 7 10 0x17e593e489112950a3a17394a9e490a72949f20f35f53c9e8f2ef0a38aa4293abe822828923aa3a17391df290d6f996a4449e8249445e0e79ac921405251e69257c8725a41e82af2628a92783afc9b91541e5aef9487f24eaf08d49e0ebf22aef21a8e85717e7f83d7c454fe579df4715e77898a2b375fc2e729d))
(br 142
(br 119
(k 6 8 0x22a99044c54da4853911557a2523410249f672282af2449ca75122429ca753323112529320be89264528ca8a9653a265232d)
(k 7 11 0x4e921488f12a8f929487468594d8ff4f052b0486c8e4e2c49d83abc969e29189d14e2c8d6a510e7560860d55014c62e24e49d5e9d83afc282af9c8af8a858be4892bdfa3f48d2635522b41272859fb234e8494f95fa6cfd137410675fa358213a489f265454949f24c88d6088d9ca943f49248a565a02aa1d5b2510e57982751fa8589991a55e31f))
(br 147
(br 72
(k 6 9 0x8d48c1ac958fd050b25a07152ca51a14b01060a1e3f25a090d4c4a09311ae5b2585d648ba5291852ca525a0878c7c52a4aaf85cf417e4678835a542be3e35a9429c7f2ca3e35c968321)
(k 7 10 0x10517e750da3bcea950557893148d0b3cab49292a48e424c480c8d7e9d27a9097e20cad82b042b35524b414e835d052a274955889d8083c52a5653a60c2c1b4794a8bf5653b413aabc28d21139273413a90b0b34180afd3a035a355a10f413aca43aa642657e17f0b4396582a5))
(br 152
(br 87
(k 6 11 0xf226c8a8aa745ba949515522b474e9474aa0c4e8256a64de176912a5fd54793c67221c794142662a95a39d4146454e86b3a86f1ad4a0ce3794735c2d2a91)
(k 7 10 0x14f09d3064685a2ebf0ad3c8339e52a48d533e5fa21cbf495050f6369124ca56171f25612a918f857122274eb1f918790794cc143689d2ba568e13a7512a9185bbc4692d04ccb5224e89960c2e3e4ac2ca568d26e8fa570b5f8c10aaa5a5f4e9832b245dea5))
(k 5 8 0xea991dea522eaa858d1e6e41e5a23f399189b3f6829d2724c8f6a0907495f291)))))))
(br 131
(br 102
(br 76
(k 6 9 0xea62a2a7d2565da543e8de23a1c6772b3fafc50e1e772627e87f9394f47cbf23a96c3e861fc730bb989e58aa7266538fe5d925454e20ea8ed55254553a83)
(k 7 12 0x12929e57a0c418f938c9c9ba5aaa9fc80a3a48d06a911112b92bc45d85920d6f2d3f894cae3e0837c952a32927c9c57e09d1e68a2ce93111493cc941c5f2a4cb49ba5a4eca61e8d18a4696e4c51d1fa629ec50e22710be41adcf24ac1ae224b46b94c3c3dc051d54a54496b25490f21e8fa8c96ade522dc7a9c5f291))
(br 95
(k 7 11 0x78a647888d475532d11d4c91a6708d9c85197e3a1fca321e719d880be48ea64a393a7449d1d4083eb14714991d19d1ac10778e29514138a728d3c89ca355217c8784b3e48d9ccec4e5f32708d7c8f94084697cf2a34e8f90be9da4e83041d064e62a4d82f512a0fa4cd069d23a3ca5462a254622582404f947532af)
(br 88
(k 6 10 0x8d3151757ce72d14d1c4faa912d504e29d12d9389509564c95527e829d1a0f6a94a9ae1e0d69d1529537864aa4469e49d77b0c315264c90121e64bbc771411964a8a9177aa0d3a2652aaf)
(br 74
(br 87
(k 4 6 0x1314a435ce47e9521dc3ea0d6f4130c549eb1d)
(br 97
(k 7 12 0x1153eaa46f159549fb0f26e1f53195bbc1dd524c5397ec7caf9272a63e2a4959e5de4a444a7407da084baca22719c9e44e892d0492d66a2a98782b2a7d464a4e63a8aa3ea96485646fbdaa4fd0df27091324489c676ef14195a761231f38d7e5a6b)
(k 7 13 0x5191f5b9dec903f4968227652272c98e8a695c6f2dc37929359c65a4b5251931d0deb72529286b969c6b32716e7786b488551232d78848a1f3b47552a51759680d70fb3a3f390489aecf2d06b87d0ce24685f2456e139a09920d75f96a449ca529d2723d92d13b35ce4e279778ef23a8a81c6b25796887ced1d9c9f40e26faf88ea772d7781ee731d879ac9cc7d52f5)))
(br 81
(br 87
(k 5 7 0x809de892644992224512a50be324ee4188920dfa77a74c5)
(k 7 12 0x2945498af548cb730c6192e18652a24912b8234aef54189d276a53bc3c418a515291359bc5b84ea5a31282a9a775908aacd1525938c5057a7ccc3e4a94690f449ac8ea4f1f528a922435a3e47ebe8d61844a9496883a0a749692d52aa42bf2d54487a3f394e93954a3446912c57a97c91a820be9d8e877152449ad4a14396c75417a82835f959ad86ef))
(k 6 8 0x75314548b73bd2223a7d4c8a93bd3a62abc6288d3bd3a23f250839dce5522a69108fce5f29d2a29693b23f5f9ca34e22a444b1582f5))))))
(br 119
(br 96
(br 122
(k 6 8 0x13b391e42b89d9ed2e1b49c9f49d0f69c9d50e1ed06a90f249428cca564f33987851d4c51b0c9e90e17d01245470b968b707790d0c8a95750e42519f68289)
(br 97
(k 6 10 0x8710f449226b0acc1523570912c88aa1cfa20b2b9890525731202414a587922225390ed2b3ad663e11a44c3c5910f469d457a44d67b13a0918fc951222501244d6a3)
(k 7 12 0x990d69124a0d6a910e598883d87385a6495aa64243d230d6a19ce52a510594a7224721414ae24a82a4450d0e48a968214656a94494a3a66429ca529146c9c42d4a10f29264af3a9052bd06050e730ba5851c2eb325454b2a8e2961691c849491f42eb296aaf0548cc44ae4224a8aa1c4695a3e92b5292321a092b5f9314ac94a628d15a48d060aff)))
(br 91
(k 7 10 0x11b10e4a8f31f11f4889554bd43e8a9a291f11f3ed050b7f87d11f9c88f9ee5a957ad341648948843d344b63e950c2b28e67715e28e8a50c8fc95115365a8954a9454894912952824b67294a442889596aa5ea47d437f850d1254d044c852d0d1250d2b2d8ec544a84c912953688911a8ea65fa25a9512d4499325146992166489596ce5223f41d532489cc4dd2d4a98b390af2452a62a24f331)
(br 81
(br 87
(k 6 9 0x115a184e5438aa24d70f28e2754a91c0423a98a548aa629d087bf52d44b168e831152e9320f29525a29682899294742c20cca3ec8c328fb152567291)
(k 7 11 0xa0a0b3148c4e64646e2a13b310894ec550f1d0a912325968ad17c449ae3649d012453aa523e4a63612d5493b159c86b47ca68a92762a8fce427254913158ec6ebe1232d1e4a946c3c90e4acbf3985bd41f552244454a52349135aa44055248a265a23f230bb4acc4f24c5234a49892d8a87d91ce40bf398784e47a5f96a253ac3))
(br 86
(k 6 10 0x3ea7426c918da5c0c31d2447f9398eaa27923e3ea74f68dc8ca1a36a51393e9555063a21c91a19554e8ff2c63715)
(br 76
(k 7 11 0x45521414790aa1ecf29b03da17313c93a910da2a515484aa2fd3aa5039a248a9de861527726cf6af12d1315fa754a0f68ad0d5f1126220a919ec91c75fe1124c487c762b430ea2c4fa7b57bf4242891f5152555e263254542ba3e1e46d98a5536085cc6432545522474912554b1b)
(k 7 10 0x12a62aa498a744e83ca76629b13a164c5236969ad1d54a9496898aed3ac315550d52628a910e4b4d689528969ac41cc53aaf09cc55237f89d55d86254579fe9d09d23a953a89b13aff2bd067913a4d9fe57a24a294525a7d6194128e832edfe504b3a43238eaa43e92107d58a43234eb24f6fd))))))
(br 143
(br 96
(br 122
(k 7 11 0x5064224a4ea6cb74391d42d7e3cce49b87b30d1d10e51c2e7251c87d4c87d6642485390a38596f59808a72b3252dc1c6865b9d6828928e49485cde72484a6ce52d80aa4498bf4d840686712dc9b438aca732d14687d053a28c42e7296cf522f9)
(br 142
(k 7 11 0x21cbf1465fc54439364e4d655d435fa940bf0b4d9461cc7710b4699d7ec518b010ea50c40a6d4a15750d394d9e58aa711a12e48952469ac9190b57cad316969b3c8a92345b952469dc2251ab32461f34bb2abeac879166829b4389d09dafa166b5189b09b4e8a9528a0d7cff469ad7f25)
(br 152
(k 6 8 0xa5314ad049438f25f9d4ac8f21fb47908ad8297f3714a829fa236a5858ad6292714b0b30ceaa706b93a1645d2330d0b9c83ca6c85c5d5b25)
(k 7 12 0x24a8d14aa9141929f241525549054d91b28e167ed64496827c8871368d31475ac9011d421f214d97ec53e90521c2b54651e0a7729c3b90ebf07543d015490d948a95367240428e17397c9ad4a414506424a60aa71293e54a07e57d064a56529829ad232705f98a2fd4b292832128315a483ad6493a869ca94915381368591a675fa94ad1669094182a464aff))))
(br 126
(br 152
(k 7 11 0x9512ab712a9912a2556e236cd07b3ca369b07b4dabd32750af4a89d7c83e94eb115e4da469d0e67f95e14536953c9633fcaf29a8e96352e16a983a98a7933495a38a74949591a6d326709d7c9321375312a1ccbe53d1c4953653c8cf2ad)
(k 7 11 0x1394552328e0fb0b414c9a69f3271f21ec64d349ea72b33e6b2324ad4053948e8ac314948656265493e55a28b25648339234e95f450ea8a92a7d9cbfc8d8ce8aa467cb3417f499682555f398a90117e26d2a59e4b399189694e17e9b08d3393a56a1e4b4318a274f148d4b92ce5f31d))
(br 91
(br 89
(k 6 8 0x2a4913d47fc141e3311e31db188eaa4929319ca965a8707153525438f94692d0e293235523e4a6a4b2d46d22cd)
(k 7 11 0x14af122a52aa4529f2cd1fe669e47a8f12a54a50d9b2d1ff1b051a95121ff0b21666d34788f266cc4f9455325349ccc48ec552aaf0918286d43861085a3b3998a2a6d1923c52d448f6914a8a0ce4ff2167f87ba2d3442e9a3148ea567254c9cc2e4b313e4f224a912644ca951513248be59a9b))
(br 86
(k 7 10 0xa18255371d0f985a4a10ef9a1bfccef10f9a194320a991e285ce478be4ce4155f8da447f945a694523b39918c546c244c3538d6217214dc966218a1434d9564af17c9e44551b619258e9f23e48a9f2ffa191d2433185892a43313e64e9d)
(br 81
(br 146
(k 6 9 0x57d7c85a470119c2a5862bd3ac919a52a4e2255ebf061aa48ea0215cf948c9ea62be2e1f2f522b0f474c914d93986469f291af857d3aaf11246b0c19d524ea94cd1f298a46166b)
(k 7 11 0x1272a50b4899295152628c542e9a24f2d7cc0443cc914af9938f5294958588abd4a554833a94af628a5254468a554a2b0f2023d4e2f93584ea948598aaf5f864b0c19e2b1d1ea7ca34a0a3aa6a8e3d5f32706b529ea535234c52b0b20233b14bf39))
(k 7 12 0x7cc9cb3216272549e2bf8e94393a94969313391d2468ba17313ca6ca18a93c4913391d32453a44f22fd3aff1318e89b4888ad0c8ea6ccecd03369a8ad0c3daa4ee50c7b4dabc42d475396649d4a3e424617314d8a99f29b5790b2c4f9415fe455313e59b1b))))))
(br 95
(br 96
(k 7 10 0x43d2514387a9409b33c2e728bcc4a18448eb254055e2870f0b246a172b4054b2728650c6b928a531462c3462c0411e8662852a8cd725939318bc743394e2871d0ee3990e752662168123686679288d24f430fa0d7250c4a4a72399351a6795bfc50ca1a16870ce9b9c828e4f391372521e8ed0df224e4dd2785ce45052d9387d9b91d21f2da1be53a23a8315750e3a85a1d52f5)
(br 81
(k 6 10 0x86a5739495431fa2258aaf2168091548e4acd22a7c94392bd48e99a3155e53e02193437ac5c2729d7c87ccb4919f29d6693108392be49925418a8392a0264a255e1391132535c3c35c054b27)
(k 7 10 0x9d10b28698a1b274ea9480a86af0ce98a8662b342a87c955fe48c4eace3a0ce6d07e339e49d9885525a6d0fea92ae1d6869d1fe675286704c6730b7fa2b435786713733a46c550c20d773166c94a19230c92ad0c91cadfe2a59a257571fe2bccd9288ebfe63434c8a1c952b10b2548d2659a42d2398cdc23531a183c9333195bfccefd)))
(br 149
(br 127
(k 7 12 0x1ccb329b430f1544aa3c93a7b08d9199c98a0b1b29a8d88dc8433a373948892a173921693c853a1ec3cd0c91a625299de2ad07d3164218a5461613a7d4194e7b0833e99e4650c4e9ed1b5987909d449ec3c99c82a6662fd1227e8fd2174d3c87b2427ecc5063f449c6d66b71254682464a8d908ac9264c85f54a360a21c5064e4951b2111a4a4e24ce4b054d882c9d4ec1)
(k 7 11 0x5baccfd4451515a5b9112b488ade63270c1619156688d305ea46c5b9062fd34c193d7c468ce8d84d91ac3568c320a8d60854b0ccd888ad28c51cc42fb064f4f12942e4a49466bf47a8a966add6628a9ca227e946c30b3316227eb36462b4fd13641adc9d85bce4a97aa8c61854cb54966c462a42c6b29c4d8d653a17270fa3d811b77359ed6653b0c8284d9aca7a09432b33985bd5830f))
(br 155
(br 87
(k 6 10 0x1e4a909541662669f2991ea62b044a9122543aa442f92a89858cd7cadc3a98a0f275316421f4c582901669ec8a9f2989472a4c528efd3d91512b3122a2629544d047b3e56e079629227b3e58283)
(br 135
(k 6 10 0x1f5829b21660acc7c9facd0c54dbd4216aac947d4353624a88b0c7eb35667b0c19392d3f44cc959a21c9b7ad0c1830b938c17a8f96684a9f260bd47cb350633566b7)
(br 167
(k 7 10 0x7b3ccc493a44a51065db3466886966a910166b14f7111214e8a8a44263214d9e49d3d8828a9c96429b03cc9536c333ab4338f618a7a9866703cb154e7b2fb048b8a53358a3e4f5132cd41898a1a3e58aa70f62b5867c9fd3620aa50fec3335671b)
(k 6 10 0x334f518666acc5290b66890a2a166c34ec955a4c4c3202a509b80b36224c4cd7e846bd4cd0449528792892a459ab35b87cb346692156a6c5698666acebe7f))))
(br 89
(k 7 11 0x19a809ea7f0fe0fead528ad3063a669eb4f0fd669477a8a0c2c6192923aacc2cf73319b239288eb04f51524c9173dc969e2b4608c1182a92c48792c7496a4acd19a549220d69b21d82f5a1c3ca196e60866d0c5064282b05ea48c2a485a46362b53a245833b15127435b04f618aa7182938dd3c549825042abc67a15a5527562152b766d0e4aff)
(br 83
(br 167
(k 7 12 0x10f10f66d0cc512252a1a20a6d2628e9f27911a485053e64e9112a82a94156866282ee2f31939234161ecd2468e96248d1a23b0f3c686246cd62bfe4a9911d1ff313e5364c5860ce45caa26cc33cc944d94b437894b11d4c5932130d3a090cc51a9914a8ace4f948ab47f892c3c9ca864164aff4d875294f54844cc164e11d3ca6c4b926a521e5291d7fa658ac1)
(k 6 9 0x48456a44a524acd09d1e51d608ad3052212a992b490b054a1332566c3c879e260ab2588f19e878a659a0f2ad3061aff))
(br 167
(k 7 13 0x90d0e1ec10f9a18919ec9d4b4cd888c56089533637011178795f0a54c4c5334fe50d5f17266414af0f12a3c91a8e9f2ff4c8184ce0f6c93e4aaf11f2910f19192e50d31242c53d8babc5f279192a5a429d568af1861acf654d17a1c3c87a424cc9382bfd8325)
(k 7 10 0x7cab46695b170c18babc489822b4c18689d3048e95a9c9514559278a553d92bfc2dcad8087fa64a9929213d47f99b258a893a5b017c9274752115a3fcd725404a390e0cec53c94927244c950135bd5830f)))))))))))
(br 100
(br 81
(br 143
(br 97
(k 6 12 0x10a9b08d2f8ee2150717c8d358488f2469394950b2d1127c8852fc6c7c8792fa75375f20e4e5251f29d4d84a90a82a5e372724a1f3599c82265b251f33931a0b0b10e5150a4686353491a1d3afd)
(br 87
(k 6 9 0x8d8f6fd26c48d2727290cc64b0b11706b232467b4d90ead03dd15fa3e4919ed363e5311662f96244a72f585898858d2e8a859dc44a6d6e85)
(k 7 11 0x2dc5bc9c4b62e4e6165bbd45b81ec934ebf69e2dc4ec2e4eb90fd2dcf611b2d59a1c3d878c96628e9ea12242d1798c94f50b716e85c96621ed1742c38912b77aa1444a464952342cf625c7b0f6895ba565a3e47aa630b15f4050a4aade3622e631295c9ec8e83cc8d155ca1d3a9b)))
(br 95
(k 6 9 0x7cc95368115e7aa62850851129d989ea8d095235ea6f22e9392549d2f98844c9450e4a98a155e205724c49ca14968852625f9ca35eb0b03ccb51a275723f498889a1c2d5e93)
(br 87
(k 6 10 0x24622e9da469d92bf422f2598a1a13a36c56870b0b71ee864953125e7b56831c944950d879ed3a9b08bc950a7e88585acc9d86b12643cd73b7e841cc56f07)
(br 135
(k 6 9 0x272f54943d61661cac61c1c538b724a1edeb1508d7abe5362dc5bcee0f4305bd6d2341cf249c496461ee2a9b4ec340aa872464a5c92f2172513b4bd525b899c953950e172d1170be8796a35eab3)
(br 151
(k 7 10 0x3d4b921a87152939ea1ed721527ed35051fa4553137931454d72b61a9c5496e938b7276a97a972535290de1bcd73b61c1c1bca92dc8b92d9da35ea5c8808fd2a64b514b4b912d46bd50eb32028687b9287ba1887123538d6309ee5610b250bb1ec3593ac392d3c8aa364ecac9e9b)
(k 6 10 0xf75ba769393b7a90d0a29d9ad87071363d51a3f4f6434b343891846d7e770761853a0e910a72ce2ef5127538538549fb1d494d73b83b0cdf4f))))))
(br 91
(br 77
(br 74
(k 7 12 0x7b8fa5c4b88ac3c44a2affa1848493cb6b27aa2434a5d158f82b99c9901466f1f25a90bbcce891e20af2f8a8a6c8515b29151df213c5126998a140ffa1c547fcc42fc7c8e25b2b3bc968578dc7d2e9123e47d2e0cf4325a8ea9b1f448266365365b1f1129cbbe6279)
(br 60
(k 7 12 0x11fa2ab4235fa47d0f92886ce4a5c9492c84ea42a9a8921e3fe564851d778a4ab290a832510a3ace47ea72234489d64b695363e9707fd0c7ea3a48c7e4af9028e8b97cef90d14ea2b60a22f1f4bc96bbcad1e252d2fa29d64a24b2f3fc788bf1f1392264a82bbd0b31)
(k 7 13 0x4544b5ea3aa2a912868f8f67c91f8a91f494ff23ea4bd5668501561a59a6325468fa1feb32569bcc415e62ef4289110a8924a24aff42acc42923152ec841fa8d4b8929fa8d30859c95314851547c612ec7aa62674b50a8703e9855a2cc8aa625991c971664b9f52225d1547c48926b34c50b05)))
(br 89
(k 7 11 0x2568688792bfc9490e3dcea21e4ac31624b5250bf3943bd410e8510ea97a9720da4293754cbc16d0a3dd531f61a4c58a0a78885187259092f16297a0f3b10e58caea220ab92149d88795a365a3fc5cc1461ac636970439b5724acf746d0b7fa644dc2ec964211f2ac9495d452d4392525aa88ee4b5732f46e0a2e47fa0dee91)
(k 7 11 0x1ec6d4a95a5495ec30b17a81e4979794d72578f725443d2af55d85d9dcf72c497a1e1ee3e9561c1c0eeaf48823f4d549ed2a10a30d3b535529511d3ea5d7641d3107ac944a8f31d83d7c30caf44925838414768520a912772198cdc5ca5d26ef172489073e88dbd5de1ec3d91236c6c4ed1b7b88558c1c8dbbd5e1314364e77a4441d5213b83aa5def529a9893177bfd7683)))
(br 86
(br 97
(br 77
(k 7 11 0xa9153390ce139289393da553a23f392467ca628fc94f34b24a1df3b3d91f4c41d48d59a6325abc8410b25339254c4f305262928ff57e424c4afc7d2a4a60b1b26e78a6247c555453c4ea92d3429cf305918850f63393128a7495a1a8faa62a06792a143f905348ea43aa5672f)
(k 6 9 0x3bd0709892f839d4f251497c950754a9c8da5e25e55439eeb31234c50712f47e4647e0e1ad1f8aaa54e950909edde0f6ef438f91ec378ef3da5435a054e9d))
(br 77
(br 67
(k 6 10 0x672144ecf64ed237e93ba18f90fd3fd8c3e64e98d465e550553d9f226291a3447e472f12128325435fe4bd1f989ec92be4ea7922a918771234bcea2eae4f622a92cbdf29d)
(br 61
(k 7 11 0x11f21e77a3e9515e879df2123e7792557c1477a3a255052731f98c2c86a62091c953b393c454a3f154a91b4351f4948fbbe424c52146c95bf60aff262262794c9151f421a793ad14494f24acc69a5b435d148ac75319490d1e3250c3152569bd5c548faef9d892877c84d23c4faff21b451e23c4f2b94c60b2f)
(k 6 9 0x1051f279274a5a466703aa5cf93c8929731f579251f2754ecbc5546b92a62139a5be4978fc6c496463fd2e4c5257c917237230929e5fe8da5d15908989a498c2e0a63)))
(k 5 7 0x92a352efd1254bcaaa92367b8a94c92eff216af)))
(br 126
(br 97
(k 7 11 0x2c495a3e919668392e19c790a73c8d69325c92a5677a3e873aaa4495662cd2e494ef21e5263e77a4a9b54a140faef548874d875538a714f2b0e221cf71f4b8a713b92ac60e25f071d492a3e8759a347c8b18392325a2c4879ca427b7789d9ec77a1d7224b2323f1525677aec4550eb94d88d23e5c9ed4e9d)
(br 77
(k 7 12 0xf64ad662cc7b54c144548ac2c7b5796622aaf1155163e92bfc23e91bbd257f9ed52750f6554ea1fe8e9e42a91721c972a2b891b33c8c4be767b3cae42aace4a8d0ea45c43bfc43be443c8e4a21c4990f1f8a92547448e42af08acbe762725125f2543ae4f69d12f4397e495fe3fd1523e77a4a7b5483d9332546d665147fa46ef40424c7b1663dbfeb222e91a5ebfa2c955e85)
(k 7 11 0x839de5f8b117f0b1de7ba185fa24a78f83bd1fa2a14d641cef1de99105779ecfaaf12f2fc8fac64a3e8f923e5f8d72506b2fccb154eae413a25c41a74fb2b07d4bbbdfe29c990ff419264ec1ae772f3d9150d72543a7572bb13225b1f133254684ad1b42a5c154aaa365605546a1e4a997f88513b26e928ef2f3d9254743acee16995789312e49c1492a3572b3)))
(br 131
(br 97
(k 7 12 0x950775895e85042ce435cb5625992f0754a65f5153a343e9725889d5789da549107bc8e629d53bbc4b90d4952d498f54548a88d7aac411a6b948ef5452d495159d90d3d525454eb2f3d8494d6455ee58acd0a4948da4b390a7938ef2d23e850ef948d64bc8ebbeaa8f9ed2aa9)
(k 7 12 0x8d2a4245ea5c896a34b95faec578b33d407ebb29e764c88acec992cea277ae426552af979ec08d49ca8c550ab10ef9d89dbdd223bce6a97a8952443f97e4ac544abc49d9de0cabf4ca75722467554420c6b3aaa4ef25e3da645897e9386b5493b77a155e93))
(br 76
(br 89
(k 7 11 0xf6ff015ceb2f4892f42a6c4ecf64943ed165e23e45545868af544912164b2f7fa3aa903dcca1ecab45488ff5490a242ff8d85fc8c5fc5c4b5232f15250c90a5e5fd44aa8dbfe4a8d121868af9287babc368854d8aa9d46d2155f2f2fe628e85fd551501ceb285246425fc95ff0b)
(k 7 11 0x122a90ef0ca8aafd3ab915b85897a870b5f87b2431b77abc42d2f48cf215482a45724149790b1ec928f72f4887b3c9d4456161febf42c3c9ee4a48d151ee5e855784abfc8e892abcff3be361fe8e9ee5f2305fd0c3da5f1f435fe8ec55529b131455255f9273bc4be4ea748843a4abf093cbe1aa71053e90598bbdfe1ec77819e468acbd7e9d5c88dbfd0b0ff8da5f230ff85a3697c5536bb))
(k 7 11 0xef1319092a82a6c778499f5067f986b1126256ff41921415014949cbd4495fe272957ac54929df234daa4225de49ca9246ef418ff24c7a9ec1ee6e80cbc534f63be6291c8491c1536af2164b8619fc92c2d224d86187a9ad5e935489ba622c64ac311796bd51ab3)))))))
(br 95
(br 73
(br 93
(k 7 10 0x28c950fd7f8854d99a990ef3f5fe41deab108d2c51e7e8cd4c87b9f43e9e546b90ef838ef3f5fe24ea1a643e49998bf50e3bc7910b3be2a993e59a07598bf47912547be536444fd0fa328ea574ef38c544b662f901f65e92995329725e3f646234ef9d831cb4a0cbd2393c1d729d)
(br 128
(k 7 11 0x17266bf4c514a5c95e5545c93afd3162e6b14a30572668ef31477ae462b36472b1fa18a52c75820ea7cc9ccd24b1d478c11f28f13a3c983578b85c8f94e87ca754a8f1664b54a850ef368f2990a5214d6c197a6c7c8ada24f95789d5c8851464ca754a13325282fd8e9250f992cb451ce5ea1e4fd0810d68957a8d9a3143a9591ad0aaf2e496a94528f13ac740d28553bd5830b)
(br 142
(br 96
(k 6 9 0x4e87acb54a6b0fa928af3abf42e53a52879173413c4eb0b13a1cd4a9b06b5c84eae64a06b28ae497a2e6952a3414a9728d1a26cf20eb5d132791468da584cbf4959061d54f5daa92b29e5ac5)
(br 76
(k 7 9 0x494da4bbc4788a36684a8a57792cdb2d1de1b5363f4cd3c616af27695832c1d2b9385c8b995995fa19419662b90a8cc4cb2585852cb41947d95a175577a74668f919a752d87f3f4ef3149624a4b09723859230a792be53679)
(k 7 9 0x19ab90db2d0a578925668daaf2467ca0e20eb92555e315627910b9c9f23e49da164dce4b248d073e4f24e5153e44b677070ee26d0b3a9253cc8d729d0a519a7ea54d22047d5c8b94e9251fa77ae495314f2a3)))
(br 149
(k 7 12 0x4be629902ccbe62c12cc2665e2661642dee1c4994e92f42c97a16c56084c9b47ba1427711388ef4ca7420a98cbd36629594e5274c616c12ca941e2909e49d97836a644c962790b24ca75fa4347514e3145952cbd82ff06d2953251b347893a3c4cd1e442e2a91a0e9d478cd1623be5e4c6169d4c94613a870654ea65057e89d2948d216469d582b9)
(br 65
(k 6 10 0x2e5070b95793b2e53a8f0cd3c898ae53a991051d572455eac11323f4fa305ea0952c4c59da3cc15784553a9941c35bf43891ac15c88a9f245d834310a4c8f560cbd3739)
(k 7 10 0x3c88d4ea3c7ca6446b047a8839c497a6462b054a1554ea64c15c96c3144e9c54a5c8f91c497b145ca35826b13a529724789d7e852bc4794c88f4685053a8f265f29b0c55794a5c8af7e8f51254e92aaf0f592a944e8adabe9d8aae51e14e9b0fa4555598abc24b314e9e2a513ab94c8a52e41ad5e1ad4a0a73123e6b5cc942e6823cbd5830b))))))
(br 76
(br 127
(br 101
(k 6 9 0x11d0de1d4c6a708d5553a23e98a752b2ca1c1b63a15ef1214793aa6c3c4851e53624698a750ebb0ef4950d11aaacc53a83)
(br 93
(k 6 11 0x10e2632333cac42e621bd6613a4c555316a2571be4624297455de49ca72e61b2f0b9418851f27918a48e62674d9512aa9d4342aacd0f25)
(k 7 13 0x258a90dafd439072b09612e4a1650f0b08521679928608f31dab88721a42c832171d11a8ea170f9298e8641455214439b4428dac12bc539e65e48c89295152575123e959de55616750a786c3cf909c9d41d672f98f92395bf41f54a21b0f4292b62b0454cae21e3a7c8b94689cda48d5541e6ab3185c94ce9b)))
(br 133
(br 93
(k 6 11 0xb34544563a45d2f0857ba2e0da429e3519795c8798a6c7ca6278825f3132a1d3a063969fc4b4da4ea1e2ab91f228c92a5e919ee21ca198d969b10a3c8c649c5f37a9e62cd)
(br 77
(k 7 8 0x811f4852568a9d42ab319591d8a9fc4ae7a47cef8e8ef2731f2732f9899c368f23f852cac98c54b24ac2963e77c744dc5152cc4ce870ea3163a8090f18b1d4049e2043ca342728d368f93c9d54e0eb314762a63)
(k 7 10 0x2babd011bc0c162c9c3cbbe3a4b2626688fc75315799c878a39595e23e9b8eaaf4ae622bc3691f33a1e3ab324e5c9553c43c879aa9e3315792710eb93365618c60ae49689d43a960223432a625299a8ad54286a577a3f2d1318fbc63acb)))
(br 67
(k 7 12 0x2a65f1d4ec1826725619eae579187f9d859a2a2c9b433a020ef96c742e4db558a86d246679595c3e4969d9fe5e9b093c7c8a9fe3a304ef2871f11f52c052b10a5788aaaaef4ec8d172c89d41b2c66a1e55c5893acb938851e49d24f259d847966fd32c8a9f213af9a186d1966259c962e04a937312ce4b57166495433e5314e898a75726504e9527ec74cd91951246fd98cac668969b49d5cc565ebb)
(k 6 12 0x4acb332c629fa93aec2e5310eb1d1f23150618a5728662a9e1e29e3b250f9306aa4294a62c05362bd1d4048e87980a6c83658fd3c43ea74cd01e5f3433164a08e6d98a6d762cccb12753aecdf17))))
(br 88
(br 101
(k 7 11 0xaf172274a752807752a2b394e98d5f0b1012ed1e41896c744793b0157c5c539174149d41bfc8a8455732b1fb1d1de0932d98ce4da4e47ec74834489c9b485528a0a5a95273250ef45d0b3fe721df2f45ca0c2d7315115263259c8ef5151510b98c957323088a4b1d4057228296c2c8d9ca953a87)
(k 6 8 0x85a944ec7ac2d52429fa8713aff097839722549d25dfe11524af94e8b354a3c4b8b90b933cc52a2e50111f252167fa47314ebf50ebb))
(br 101
(br 133
(k 7 12 0x14d45d0518c8722a669827503390a574d8b93e50e5912524f114e8afd052d60c744e90a282cd4b51249d1e19b555048fa4f2d43c0429c8f26cb2136571bebe0d6a723c9b3aa2e075479b4468939d51ec11174791a4489b4b47740a743a89210d3d6be9b2bcb285318339b41274ddeb2d2ca14368ce1b467358393a88d0a73730b0424937338393a86525e8fa6e93d05550732d0ce8d2ca750f39)
(k 7 11 0x46a74c125cac4e88d60aaa1831f96c7496982b6aa29386b77c048faa22672f1f2969831f4da4e475de57c51bbcdf23136468cd2729d09d9ccb44d91ac18e8669835506b21eab2780c5c49c8d53886a3e988c1a19650e0fa43b05360e687123a8a4260a6e560895390e630c61f26743a34438c62149d3a8a9a46572a691a34f933a6e72ff))
(br 81
(k 6 9 0x54cac494d637943044d6cd7258785553a6b80c5c3191f49d179c9052573b276638789284ec7e72634ec9cc5e3a25e9398c9cc5e030b)
(br 89
(k 5 7 0x2164052b2029ba1f0b43a144ec33a6d0e152224a992a1e168f)
(br 96
(k 7 10 0x24b1d10b01286978ce24a97bd433ce48bc750131c2c2c9294147d20a8d3389ca1a92c3c4e50a475394699cc6ff1521b5727c87c984388da2e4710e30130cbc961f24de173923b5727685d0c7797295a3a0dab94de724b6032f2c9394c51d11ab93e43091d5c91a7cbfc495fe98a3a469f3230ff475527cc2cce87)
(k 7 12 0x21a9c92d3b13a37c8c11a349f263878f14b63a19a78aa2552bc9d80c5c8e92d3c4cd808429521ac814c53a631313395e19c594ea1e730b3fc12b96aa49da469d43895aa443a76162464b6172b12342e5b0142c4507))))))))
(br 120
(br 97
(br 131
(k 6 9 0x1234a4bb159afcac2a4d64886b569773b0930e2929ae7654456972fd14e0df4535aa6560a74691ead2a5772f0235772f16e1ad533b929312cca991bdc5386b23c47adc1132594a354acd)
(br 149
(k 7 10 0x97a3646b91364694d93972a510f9287915252d465ea31054b859c9498967054684dc8c3ea5cb354bf4539364790e3f4a926c82a6252a3452dd4ce13146a1ca314b2fa89310bb43875338be53498c154e1fb254151f233cab44e61a23c6b528539d497c350faa84d94e7921c53cbc4694aa39290f091a6cb346ca452833a6cb346ae45990f3588553aa60ac1)
(k 7 12 0x1d460a94296720eab997c34225823e54a12398a72793e55a10e3125e5196d722148ea1ea51d5532512786860a94609d491a9a1530f82c9492a469392797c369ea72161ee3ccc50d4687b42d821fd0f21a3fa1f25098d44f652cbc4361eb71019792587b05362e4a512997a42828f2ad20ac12760f2ad29424e0ab94d843ae5772547cdc9c8a58095f48c91bfc3d87f4d8ad9dcdc358a7a5c3e4ab3)))
(br 91
(br 101
(k 7 12 0x11f49441cf24188e925989d5364bae48f9474761a21cf73293125f1d1432aa62ff92a0a122af3fd0a4144951f42e627920e4951f42e62f73a84de6275244476632541d9a9925e8f9075784866eaf0912655f2f10e25e793dd362655f1f989070798fa5e4e47c195f32f8e83e6971f7fab423a978f82d8f64b52f1f9883dc7e0e95)
(br 131
(k 6 8 0x93a0a5eb933420d5e2bc57a0c94c3d4621ecd59cec2c71721f3b5c85320c62a8d5e43d9a7b04aa4a8f20d32bb)
(br 143
(k 7 14 0x42cc113185a3c2be16a319a2b6620ca4ba1e3a17221d05529eec67facc85ac6af93126339262ad2c69692560c769624e98ce4ad9b9531533dd8cc1878ff42d414749ca1654d0b4bc4cc7541a58ad21697ce66f3121e80a3ac10ad429312633962be4f218a52ce458cf752a6214b1d60d5c9895a4a92d3dd4a60d043a94a4aa3aff2d848cb411b17b188ebf539ad9f27914a42b052e9b)
(k 7 13 0x8ec35014c44399abb2764790b4043da0d5e5dcdc8babe3dd17578bb0f6ad4745cc3460c065e7f8c12770d1532a95b5285560c961e4ec3d9f28299b172bc4c5265dcbc2ee5e336a6334f70f22e97860c9e17010bb2bd0f9d8af8593197c366e9b056cee42859ee4c4cd4ec66c748e99b018b84a59b0119a8e8f7258787b0f73dd0c60cedfeb3))))
(br 82
(br 77
(k 7 11 0x43ca30ff8fa469ba5621c7c973238e90d1732587b04608c20ab257c8735cab42572f3e51d498f919b1d0ce7bbfc21cda54cbd3242c97d4495a032d3dd4621d5a3dd171018bd3c98892a1e3b1f14642d0f0f276988a886d5ca02878ecbc10f254acceff6096c25f015192f08bae4f9979555a2b4a321e7f9578fa1c8fa5621a8f9c55a1ec8780cbd8297)
(br 89
(k 6 11 0xde8bb14878af8fc2c4687b0f73dc5d8a21ca33de161ecff4ec7c9330ba1ab43de5629f0518acd3d86b2a221ca33342dbde867b8b83dab5fe15ead9dc947b8949ed9a202cd8ba7707)
(k 7 10 0x62a9c8fa862e6562475b4ec414f791cae4a8f25e7ba6e1c4c542d4e11e5b42c3fc975491a6b8f893c14f72632f29c8f9fe2a4c5979ae56c10ce6095e2bcd61ac2a6472b11e35cedef07276858185ee8725e931ee1bc872630560c2e561272b1266b152629ec4e65a11d87ce55e4c51d60c2e3e1ec1ee57b14f695c8c3d8d7170c5578f71ac949f2c5568c515f0d87cee0ea3)))
(br 73
(br 87
(k 7 12 0x29659c962f5b11723e164d83a98aa723c5365e7f8fd8ba0cf645d66214929d480b1583430c56087ca6c1fb313a99a20d8a7b9292f22e669ed0b80cdc3f66218a7b202929fa9b918fd315f2214359d4c56090b272c5166358f6fd32c7c7e9526294b3589120e7707)
(br 127
(k 6 10 0x29c859531f09b5492b12a9b53967250794a84150635cad1f5488ba475b0ea48d4b33c7c629732b53966fd0750a73ac763e18a9b2e4b329e56c1)
(k 7 10 0x8f92aa910753907549669111d4bd322cc8eaa5fa2628512f53a62c560a6c4791f1372f53966cd0b37ea0e4dd0742c92a0f232464156660a0f5f24a82c5d1e2ed1d3e4c108d1d4954dcdc20a8f9187511b0560cac328a93a92b079788ba34469230513221d27519949887ea6e4683a544d8f74ca0e0d6a9609d63eb9)))
(br 127
(k 7 13 0x2a2858cd7ea9c549721553c9ed5a60a6c5c9315d91d42d2353b2c19485439ee0f6fd82acc255055c95e17c3ac8cf95698219485415660f93cab460a9c21d1ab31f232abd971f15153897c8cc13e47b25f550f75469f310b92dc7c1ecf24c52a2b50e7bd0d362628d05dc8e635114e57c9c5694e57d0d961828d484658f70515f2a32346bdd6725)
(br 133
(k 7 13 0x202af2e4952252b19a27286d6d4357a9c5c99a2e4cd53aec868968f99ebf54d10a4ace4c19399a8e85ca3caf2731f15a1d54e1d5722ab2b4acbe629b08721505988a5bf63ab323e2b486912af0eac193875254a68af3a95a5dc16620ea15f234ac7e3acb)
(br 67
(k 7 10 0x47c47dfa47656494579dacc4755259846c1436a46955c87c9555a9b0f730572578973e55a1665c95e575452791b2c3f4a997a6e28692a34fd2a51e4bcf925e9b925a7c8d363f45ca3b255985ca3a66cbd96bb)
(k 7 11 0x49c65abc5db3459841ae4cd5d9392b4428eb0117623b4f47eae4c4519eef94891d2628d53c9537171661ee8f87997a2ead0f250d2b1d4d88fa6305136955c865c14f728c2cd46651236591724b2321e8513729a2e4351f919d536795782872f43e4a9b053cc48ba3e4a4c5258388f12f45e9ea77e892a2f4f4ee86bb2bd9a7b))))))))
(br 130
(br 65
(br 91
(k 7 11 0x13b3348dbfc7fc3487bd4578c15c8c52cd9a2bd2912f48a64b99884895f2117257aa4c1868b929aa9305eb3712a3f4cd455724cb2c7ba4e4c515306de454cd3d49098327af8b3454c1878484c154bd44c87bacd52cd1529887ba77294c62a60ae65e3f51b048953217b9294f5418dacc564f24c89154d3490cc5ff2b1ea29295c869a608ff8a826d832925e58a2279182469622ba6662ef)
(br 73
(k 7 10 0x2c62a59a57cbcff05064b1b3f5ff5b17246d66304f50b366875234b960c96ab4f0b397a362ccaf608cd24a88aa4fd0af3a91ac1aa8549bc5c9528f0b366cbd773715e588336461facd8ad55524c51145576ef0cd889fa23d82304f73be4615260bd42656259923454b354b348a9fa09e8d60ae65e1df2f0a9a68a959c6c91a62298a92e4f6339418dbf5ff2b)
(br 88
(k 6 10 0xef32ca90629ecf224a979ed52f5011eb395aa49943862a64a91159793191bbcf6cd19a0af91a5f317eae44c9524c5fa4c515778a8cbcfd12b505531b5987eae466a6596ff)
(k 7 11 0x6f21c7b0539ecef10e3d8a760cbe629b24e6081ee932b4c5fab91762a43f656bb29e462474f43c539762ecc52a6572f12f4ed4e5dbbcf6cd07b3f5152455a5c91b4bc92a1a7b5487b434918f72b3bd7665824a5790925a8a443db1497aa497bf566ff))))
(br 60
(br 96
(k 7 10 0x32c62a1e48a6c4c48d12226e9198b1536b70ac91b252dcb94d836b154e23c9287fd656e9b0c548898cbd3649dfea711ab995a4c539de1d63e08f53cdc4d91eef04dd3e831f878a310aa711ab914ea995921173414c55ac3)
(br 152
(k 7 11 0xfd1237eabcb9132669fab732c335323351132d625c8cd4b56e264c3132b72c4b97ecac49546136af4c84b4cd4dc9428e1629a36c2d36995ba441732f2924ccdd1e3dcff2429b9332f4d9254444d92f6692f7fa654e1864d99b2544492a22f77787f853cbc93a3cef66a6596bb0bb0f685a4a42d6e9b30c10e7fc9d0b4c8ff2bd6ecb9084bcff3da1629e4647d0b5ba6c4ad1fa495ec31fe57b2dfaad)
(br 145
(k 6 9 0x9904de5e994d8579fead65c343f5872b19a136a986896ae4cd9583dabc5555256b0c96955a2ae5df11061c84cd9592133447bbe222e44790f4d976cd928ff3359749)
(k 7 12 0x34854c368aaf30ccd3d44c96e5886928c9b12ac33d488b35532b0d223cef619ea11e9966aec47c57c368aad0c55795a26e9b5ba445c9ea0b12ddde122ff539732b499374acef5d8c55255923eff2e5362dd962aa5554e2ed1f25152ad94e1634d47cac489525b90f7ec7d8697))))
(br 75
(br 96
(k 7 13 0x1665b9525c9321eccb24cac952c35298a196a509352a6459aa4ac952c33acac7f861c9e3e7787facd374ac136ff49ebf1f3bc2cc9b5b8b349b165229ca32cd322cc6b5ca4447c6b52897bfc3aadd66214234548b27b92a5ea54d859ccc7ec7ca761c3c65a2e4cd72ad)
(br 141
(k 6 10 0x59b0c48a949288ab0cff958a52b45ba463f2914a25692962b37fa640b38fa6522b910d1266196f1f494994895a24c2dc9359bfc3ab0e56a9)
(k 7 11 0xb732c5896626ccb5b923211322dc8f9289b88aa4979fa1665da6416630d370f2aaa64a16f0f2b42656ebb778bb16ead65d444c9725491f3bc54ae454bd4b324a2a6225ba6c444d25c853c95115492b47dfac387877a64155465c92b1ed33251de4ad662e536b74885cc95371234444cbf61f2b32c5bbbd772d)))
(br 70
(br 96
(k 7 13 0x9b0c395a8cb31222568f24c87a6ccb52893c7c9386b61bbccb518c306b619257fa456628ccb12b47d373bcd2c356ca44893b7fa624c5460919295598bfd66990b37f86b1dc1d4beb361aa412b549ad0e47996095c944cd870f3599c35a45360773aaa44c532915980ff9299d362be6747cad26b9)
(br 89
(k 7 11 0x12b528ad3483a976ff4ca144bc5da3e5265698bfd325cbf428ccb3483d91e5b99659948bb1cd72cd17216e544f6ff4b5320e292adcad2e4989517fa665e2e4979257f8c38fca47fa6636910c33366e3fcc35397288895ae5fa23c505494de42f70aca9e5995949186a71ae1e3d5772d21e5699a0ab0f7a87b43cbb7fd464a48ca7a6f3b2562dc7b4895a5f02f9ee561fd5ac3141929410bf4595bfe36a9)
(k 7 12 0x2b4b74d976914cc845d85da64b948cb4136b732d7229c5c96e9b0b742e56cb14e3dd1e1b59677aed32cd0bb2b4d21debb1769b4c8675cbf46684899aa723648ab65215a9b0a766922a3093b34ff538ff4daed322ec4d976cd262915c83d92651bbc66886aedfe10d889b54961a9ca499a8f54c8c43cad0c332e52594292518632e9226c8f29ccb94cad9a16e56ca52224cb707d1addea312395a3d52a5)))
(br 76
(k 7 10 0x2ec518ff2b6cd5da9c7f830616a51fa49bfd4f2b07b42d4a7f99a33495cc54622aff1653de62cd5dbbc87a4a2a4c13f65642cfd9887b3f50b57897aa497a56fd7facc428ef6095e7f84dc8f77aed9acb)
(br 84
(k 7 10 0x2ec123553d4429230d61a9c182ff2952648caa8fb1530586182f5126a547cac256858d6a55185d9f4871253f61e56a54aa92392a45862ec61a468a88f52cad26ef092c3d2b52986216b72165da572f176a34392b33495bd51e1867fcad26b3)
(k 7 11 0x9328cb12b495121126196ef2dd1e62b0656a50a39594e305de910ef518455debb4992b32d2a0ce96caccb528853f55b49182182a748895062bbd46915b83054e9125648a5423ca72ccef4292260ab58630c61a9c5698a5bacc489823058b2b060cad4643cad1832b61bbc5bb2d4b29)))))))
(br 135
(br 97
(br 60
(br 131
(k 6 9 0x7509d15c6ba0897ce44e9eb413acac3a897282a2a4a2165a3d4759ca3ebebb05f5d8cd538bb3e87b0f6bb479552aa77953110fa54c741ea3d2469e29c91146bbaacb4d73b)
(k 7 12 0x929faa71fa7a95523e4a9b1365ba4a7ec7c10e47a6e4a10e51c2cbb0eaa70bb4da167ea3e5647485c94fd8f8a328aaac4447e8a4ec8727275aabf4518ea23ead26d0e21c58d7d1f2577c8c4466e2b4b707553bf63ef903ea1cad2bc7aa8dde42c6b28c1ecea35ab51e4ec10af59c90b929fa755380fcd75f2b4ba9de8f95992a1442bd536c1))
(br 70
(br 131
(k 6 10 0x4a46b0b133566434b31ed4e129b6a92a31824ea5a8f27294a5a55552a735cec3d68218254d04d6222a4a72549ae76334ea28ca2b36532b0f62751e4b49494e9d2a4d6bb)
(br 96
(k 6 9 0x12b11e0faa94388951bbc272a3528b911d51a264a9b24207b929d50eb3097ace4a21c9294a5ca6ca3958a323c754a40f6a9928b5c9572878f8554cea929494a8dde6b)
(k 7 10 0x47c518f6a726c21b29359254444ece4778cd92a1b294d8a7096c963e445de6b0a71ae421132566a6ed2a5043a6e4a1726728c524b95da3c1ecea94a9e564e4fd8f84d99c4e9ec5393aa30a79693a8f77c8ca8abe2761624497aa55a07b2895296cae2223f250a992d44668b92a5632d5b8b947c5c8979ac9d54c95fab3)))
(k 7 12 0x13659adc5b946a93f4549374ad391624d94f25162fd1764a96307a0907166b73f4cb5125629c58c1d7610a48a8d361f48f4ad071371f2cd6e16307166b72568394e4ac4dd7e3ea35489d90e957ecb426cb30f993a3e221ec3daeca907b47ac60e2148f20e8f9ec8707b47ac5fa9d08511e3ea3ea54d8408e29b25683a3e7d5182c93a42a6d0ec1)))
(br 91
(br 77
(br 60
(k 6 11 0x12d4845055996a4242d4166c94fd1fe8eabe3be77391114957677a3e3fd1d0c539912fd1fe4ad0d9d92d8ece6b6972724483b90d2790d31c9cff428994ecff10d4ca3f1d62b0462a3ef9)
(br 70
(k 7 11 0xf92443bc57529662cd232112b3bd1f449f2133252e566fd169449667c8b9254da3d50a28d232d16624a73449f23f52512544a94f9338592cc10b45cab2539892d6cce893e65acd1fe8696523f394354a1128728e4a276a34858ac1)
(k 7 13 0x9148462bf462cb457a5acd1de2a69da5466a24b9266861a4993e8b986c546698a25acd7abe43d50a4dd212452b28d8ac104f256423f491176254eb41a88a5172448e247cd2959688914aa310a44a1d8297)))
(br 93
(k 6 8 0xf53fc3d677073e483a349b91e778f583a5c41c28e0f274887cac4a97a84ee0e7ca8c83a659b2d1de335f225f274ec4cb360e79)
(k 7 12 0x3144ee1a62dfc39a765791c770b93c98257c7c25e994a656058d6e1a839dc1c7aa3a5de5651d1f3da16ef23e3d446b3460bfe561feb191705554a265a3fd828d3d8fd1b490a444547a8f546c86867ea0e551397acb42e4f5a387aa8c874bb06764942a4999295492a768e8a97acb47fb0616b3)))
(br 88
(br 89
(k 6 9 0x85bd44962ecd1ea24a9d22ea512d83a2ecd20e4962ef5469ec495fa3f50d09d5cc9532ff1257e9524b9251fa0ff549564b512163f656928857acb51a87)
(k 7 11 0x12b0af4c9ec2468f9591f77a1c2bcf553c5c7a87b15c438f6314ae831aca7958a19ee0f3b0a76688f3bd4a3e5ea23a5cc94c53d4f30b07b1fa1533b8a8b9336472b0874e9f34341915274790f6cd3d44e8f22a62a7ca1d1e778cd4bc4aa2a2759a7acee0ebb))
(br 82
(k 7 11 0x254870a992a0f510c588a0e97cb49090e9d0d23587fc952f43b04505520d6a922ec59691f1ad27314ef1174ecf643a6d82a30874853a66a2256869031ce6167f9ac8f9de92a5e7c8710ce6d5ca1d821ec4a5173d9ac1ee2283b342a4cd91a16496222455a8759895a0e49566495535111223cb312544539859ad532d0be37a7422e9b42e4e4ad079db05468d)
(br 93
(k 7 11 0x1fa55214970a321caa6525e7ea1a1fe4dc8c1563a4bdfeb392a0e8d12e36952428c54bd2541d228e8875c83dc9477c1d9b2d146938a35c85994f2f7f90d4dc7cd0c7ca2a8f439273bc83a359a9d23a7f84dc949ca2266cae467ca0e79)
(br 77
(k 7 14 0x97c8cb33e51518a67544af18ac107f95c7b42e4a25f0d0f67fa172528da414628ea2552bdfa489512bd520aa7b3e59a60d544bc91c959a1ed2a62cb42549122248e4acd5c95a3fd6623a62a8d828d10d3d87b5688f9ed5e7c98230421a92b0552ff629251f2751f2c508e8f92f869ed4e79)
(k 6 10 0xa720f3b4ac1fab92be0e8f8af53853b3429eb71d779ec5791a9591d24448a354e475df0b05c91aa33d88d43a1612585c8485a1dfeb3)))))))
(br 75
(br 150
(br 97
(k 7 12 0x2be97c1c14739306be7ec7c4a89b14697c1cfa4bd66129939faafc6cafcac52a6d1e23c54b044aadc2c4958dc9c2c53a534874abf63f0104ad7e3626c29cda8ea3e4e29c9b2cd259788f2552f8381b4575192b1b1464aa6c838908e2a32563624aa316e954dd7e3e910851eca3a7a5e4be0e2c5513f44e9461a52a58c9c349722353a1946958d7d1ebb)
(br 91
(k 7 11 0x32cbb1e4952c5171972709ec9d961768f958b91772711a7c962f59b93b1fc931eabb83d7c10e91405ea2e44dbd66e2ec3c90a52c0443bd596091599073b32cbb83cbc5050e5884d99727162a3a5ef5808a316243acc608f29b32e3a1172fa8cb318a0f631b14f24aa6ccb48c7c7ea229891b47c26e3f41044a6e3e49cbdea1229b20c7aaee762731f4cd531324d90f2f044cc4bb4acee3aef)
(br 73
(k 7 12 0x2c637371463d4b958c1c1773b1eb178d9462a4b928c5c94ab183d3c7a8a53154e2e4f559825bd4544fd316971d49c2e63a48cec27572bb83cbc5c8f50ee35a955225ef514660c758a08732ae5fa93c7c4ee36122528a53dcee424389110ea90f64cae4bb97852973010c58da4a2429997a445caed46ef)
(k 7 10 0xa32c456e0e959de65a9414ac53f4b18f851a95de172b102ca6d8a26ccba8901475dea5979ec24ebb3c9465c88fa8ccb23e65a454a1074287ea3d72bb58c5c28e9e26c809eab3978a38f92f28dde2cd5111f4951ab9177273bc9786b11b1faf91f93880a3b2f77a959687))))
(br 88
(k 6 10 0x61aa411aa98e95a11aa995d4477862bf5fe5c825c9485619e41257f9de935c842acc8f61a7424d4a11549bbd72405871b03f4a28f6184ebf4afb0d722cdfebb)
(br 60
(k 7 9 0x1eccb25ebb10e242c55dc74539deff0ef09962a9d2218aa90d230522a77f8fd13b255ca4c5d85dc1c7ec7d464945dc9c808eafd538c13f51125e7fc944a8eb011fb1f4d91d4047fcad070a2a3b397ec7d52c3)
(br 74
(k 6 7 0x51997510de1edde7fc6c9d0aa4e91a4bcff47d3625683aec2767b4eae5fa4aca713397c1c7ec7d52c3)
(br 81
(k 6 10 0x10720f4f12780cbc53bbc80952a520ec320e97852ae452aa45c92148a669e07d315229377c6c0fd8ec7cef8a95a11f8ec951a4bd4f47c32a649b628cb1014dcbc62a3c136878ec7c80bbd4ac1)
(k 7 10 0x2ed2726cb909b46d664ad76ff02456653b05fe5ca4c539de236ad13b474f67fb053665a945994e29d821832b52b0c908ad548ad26c2665eb315aef14acba882ed0a56a6cef1764bd1f0fa56a02ef5cb2d3a0f94963e4944acb28fa965e9b25eef08fa6d27202ef52b2d8287))))))
(br 119
(br 73
(k 6 11 0x139485113f488a736714b253345c98c8d8b1839071525cbf51109b244b9b3ce4f60b13c9524ec748347cec2e5ee5199b2919a335725555275)
(k 7 12 0x2750e5c99ab1294a701d5253cbf4c156866a5572304ad52a6c528879389d4e443aa462a663a2c48daa59aa30ce838f658885304aaa3e7b5494a3dcc156860a94428fd484f260ab51e2b49499c336523f4cd4e5213a9ed4e23a92d25390fa4792256a1c4c4f695ca5463352515a8715a47cec88a4b2915a7e9d536c3))
(br 143
(br 126
(k 6 8 0x3fd2d4743a8b9438b93fc4b4c143acc33a5a494a73c9829b4ccc42cccb26e3a2544a893588cb43c95721e44da75fe24a7927456a1c3c9d58739)
(k 7 11 0x146619272b0878e9fe619ec9b32c30cff59860c7449cb5294e6562b4c112256c94274c18e86095a677fce536139a29296692d30460be5398ea1c94a724dbfd975f0a3146c152859b05fe668f70ad3ca3b394b4cd23a475f215b314764ac14db144959a4758224b310be66c765a18a5894af93fc628be132793044c90e9d9284d9e4953ac76730b))
(br 127
(br 149
(k 6 11 0x19c3dc3e95351599514d898aa31d4352153cbc4be8a26ca7908793de72ad0f697a4a49536c11262e5362aa98a654e1327b1332f59bf43aa522950e1674549532cb)
(k 7 13 0x2aab91fabb182ad1364e4f626576aa8ad1ee99988cd62a9c7b9822647bab4c10feae131a8a665e152b1484cd0a92c53351274f71eec13d8af944754a51712258a6636b315a5893159d7655531538669b49119a5530458a7566cb25e5691d2b4b3608a2a65970d))
(br 151
(br 76
(k 6 11 0xbb0aa3a98a428c192acc60892a3d3acb12b2ed065399612527a1d6693a4421d6610e9d47ae441d764ad1e49d4e29c6f23d96cd121b39f23a99a4c47eaa31d9287eaa290c743acc45cb36569b)
(k 7 11 0x4996665a9449ae495b341732b49a6c8384799e56c320e14ea5659254d98c4d86591e795c99a15a8f1729b29c66acd86751764185694a2e61b374d93710baa9768ec9566122a50c15cc359614a5ca6ccb18254acc2ed866694a14b319c85b19d72474cd54a3e5687))
(br 71
(k 7 12 0x3dc335eeb332c10ef72c5726181bc874caed9b370b930c5db366f5f0c356a3a30c54a1d769385dcf5213362f4f0b1a895228d8244461c6c52b2e430d1722e51d43986444fd6687ea1e9e2e429642c3474cdaf9ef2b126618a94a84ad394e952a50bbafb0d627b8c32ed9b07)
(k 7 10 0x26eb3059b366e93b2c2431b9b9970d4ac28d4a5c9862cd9b071fa1eca346cc18689e99b1792861a8cb11865db360e17651a0c9285db35fa45c9943636a72cc28d4a618a72cd9b0714a2ecb366b2cdf4f)))))))))))))
(br 119
(br 97
(br 85
(br 126
(k 7 10 0x3048c8969eeaa306870f1f21629d1e55a6086089d7cc3c4eb24f71f08c9528d828a94e45dc652b0715a4a8958c895549924fcc14544acc6232b0f6a1a0e13a793e4c90573eaa65a14e4ad0c4e92b318887d1069d2555e2727d475312974312a515319ea0a1b6967b2628ea8e3f23)
(br 96
(k 7 13 0x444223292a6570515e8892b4e6ae2b5470b2162b5465064282c541ac8b28c7b0af4327615c2a5153e8b256a1e865b8f8554aaa29e4aca2a1568a112a332a748f94535a3445a9622115a1a2442d4683857a19f55e22a28e729d2420d63d28e728aa244192d48495ce4fa1472d44aa5eb0f)
(k 7 10 0x2571512a5284fd7695295522471f03da59766b4ec3c5482edea9d58911286f54a90512b1109d222a995bd4e213ab18ac1c88a4625489296162541eaa94aaec42d5e918a8f510e3d4be17d2b1f222838f59c9251eb2b2bd126b1234552d0a685abc85bd6727d87a8c247394e8955162247c3cc46421f5430594ec447cc7e2aad)))
(br 100
(br 126
(k 7 13 0x1b4569530503ea16328fd3458a0b0708f878a5c7c2a67e13b4b8fc642153a5391e4e63f0f3d809cadf358f9ed3a1ed364f4b147c3df2069aaa9c5790a9d058a349daa8b13ea4c5693a086ad8289c9e492a748558a3e0f3b09d4592615258a169a116af3a8b12a41f5532d116af28b1f4388f9ec53d0c8f162a588547c6427442a4def079d842ac44ed1ead2a60b23)
(k 7 11 0x13b0b43c7fa0a7ba1e50d393dc8591e515059790142e872191847e7247dee9d7cab4536562629d9ec98cae0a4c48fcadfe14b9da261647d3342dee10a952440f69535aa4f987adc5d86b23caf11ea79d89cced624b49123e0a2324ee52a92320f73b91ce4918af29e1629c5da747aaa4859dcb5ef07))
(br 130
(br 60
(br 145
(k 6 11 0x1012b49699b2526253642c1066d253127751515ee87898a9e5b070b99888fcac9dab632fd1522c42ca9e1e48453c3d1a20d2a2769ebf43dd6faa9498fd155b11)
(k 7 10 0x12544428e56fd14643d6e2a62243d2b7e9b47e8ad7b82a63f118792143e66214a92229529aad0aaaa6230f11e8f8cd2e69a2c662fd959ec54888cec66a5b0b7b893ab52b7e8aa8a996cec50559968a97a8accb6222b4a9a4cae1f0723e5790f2e44461ea34690a2148d5489dc3d2111e95c44909593f4e67bc7d5ac1))
(br 65
(k 7 11 0x9da3c8aa76b757a543f495a1442b3632b107b90895c1d237e89115e8f1f62aad14e01dcecd28f56b048892149495c4495bf44b656999ef4d3d8ad25b2b8a92f07baac4407b34c46aa3ebf6462ec3dece0f6af25292a22f7aacec24eaa96cae0e23582a9)
(br 70
(k 7 10 0x5d95af715a19b492a65721091908596689da573f48d532512b48e4243c9fcad2354c44172919685d8f65389dcb4d70f548a321e96a9ca966c1c41d7641e1e2e4a91733117254c1e5612195aa646fd14623e9b8795a43c1ae1ea311e8fab4d22b487a6d722b4771ad52c1)
(k 7 11 0x3047ba2b07404bb0c17ea2a7bab44a94e2c895358fa2ed1f0f2328784952287a02a5152c1908c18ac2c28af7838a323c4890a47a9e1e4852d8088b21447cec479171156c8c28cb12b4348b248a96421f4459295260e934b45295a4a973118a8428934ecfab10faad0fab97e8aca94ad08aa5a8b52ae5822b4951265912a6b05519d0a7a8fd969f5532b))))
(br 135
(br 70
(br 131
(k 6 8 0x2668b2ec7a8ea94cac1ed522a4f52156210a41adc52a3c7a8712d90aa76691107b5486b53cb49a90a14e69aaca5ef3b)
(k 7 11 0x4844293b28deb3923e7ac944e53a5491d3d616948a70f53da742aa6b5b8f6a99dc44888b723c5693a5385b549ee76fd23a15b3b908429eb5f4a64a0f7429533b88a940f756a167219b1f2164a2a428c7b8f90b397e82aa7b7bced2988c8c9d9439092d2171f9289dd25fa216874a456952136f752cee22c1))
(br 60
(br 157
(k 7 11 0x2427cab4215f25bce42a64210aad48454bd672c1023d767b7a9455687cd1458952f54292308f55576569ed2b111161831f4d88b0a74ebe4c1a18c15b842a6c3a94542a74464a2418ea953d8952b49d0f942ac51efd25a3f6324b62229ca907b175392148f5da75622541c4854ea0caf16257a3c4492a3890a1bd1ea76683ecd5111fa5c89588cb5ef07)
(k 7 12 0x8f90b57c942ee5a9514f96a4a3e68a8520e60bd456a0e6087ab06166314e2a4d64783dc943d917230c1a1a4b0b578fd24a7ec8cf915a5487b53b063e2570725654b05ea7524a7c89b60888b06562a45163ead03e697455790b3915257947251458fbf44e95b11918f92b45695e429eb394942c95b110a97ab061687))
(br 157
(k 7 10 0x1f3430f59cadc23d0a3d47ca3d3a54c44958f64787b23c4f4f6a991847ab447a75f2fd15e3d5522b4a72a67a2dc8f50e421f5552dc9c95290d0deec113a2528ca5ab72227b548a907d429ea9d58861444a290a274a9aaca44453a3d51154cb5ee29caf0f6a91ea579290f71942a759b07)
(k 6 10 0x7ebe44ec1c54b04274a95dcb4b59432dcc1a5abc838a960bd51116253a5a3dc47a54878887521c439ec7ba2d5f2310e948754a50a1524ea1e222dd1141c57d4e54b05eb2b))))
(br 140
(k 7 10 0x92c844e525446462b5254446352c2c2233185bdc29c53aee7619a9c93931c2def0715f988a59ec56896d7c5b5dc1e7623b1f21c23a7b5495b3b91bf43f6761fa8f256b70bb9dc1cbe3dc7ba1c7ba0f331fb2b1394b44299a54cfd4b7ececf62147fc84214cd91bdc13b838389d13b4d4c6562a4b12bcf7276579529391bf42b48f9189395c54a283)
(k 6 10 0x4c64a2b4c190c2c949391d43d90656847166733b25a14f392b677297bc1c2aa98ca43d9071453c9527b56cedef1112d1d415b397bcee0e4745f22c5c87b54cee22fd))))))
(br 101
(br 85
(br 138
(k 7 11 0x930a3a3cac48931475470b2963d4a09f285a4546106af58852cad7e256a52be0b5315e3049d7a9f20ea28d22f50912c848d05124b5331d85893d54254da6092748d05ff430b2449224164e27412a58a74fb39162ad2424aa45fe244589644e4fab39fe7ea247fa645f87d58be63b23)
(br 126
(k 7 11 0x50c9889d44cac2a9394653b2324644a3a4763e0ea9d1123ca56629b1620ca3ac8c3ac9d3a20c8ca3e83a473923244c752aaf11948d2a234398da3c98341474f93a88d1121ad318c87b3ca54919318ca75061f3631194ec8c7cd0d5aff)
(k 7 11 0x2bcf52471d8387ace6161238ea8cb18094b246b17fa7428e820bea34684e646a38e88d475fe1471d808579eaa37c89528c254f59e82fc74f551ce61691202a1a464189cc2e7a29480abc7c93985bd546c10f54748e94b23808989832b0f323828a094a60d8c52a4c23b312727d2189114a9d49c8dfe0611cd4a591fe52ab448dfe48e3a989319292d1ed234a89913b8fa63192327352a461721)))
(br 95
(br 82
(k 6 10 0x3dc4ce1613a7d91c5442dee42cff07b218e62752659909231334dc2e2b2b21613a9321d110a30ea934ea662a24eff2430b66c744392621691d9e4301)
(br 88
(k 7 12 0xff42c842ec833ec543fe4210e7f99cbb0fa838a9431725788343c8dfa950871f6422e44392b82bfdfa2e47c8432eea27b8ff459f62a931214555e24e8aae52622a83172937f88ea027fc8c16f52d3933cc47d16646fd2463fc99c2c9ca33232c8ff41c550e9d)
(k 7 9 0x1237e90b0eb1524685a8d9ab9098a6c8a915859f5761fb230fb0723a0a2949f57610f0b48c7fa17553ac55729d0937f883a1682b343a9331172336849bfc3fd270b4ec557219a9323a22abb66c2d462032324223b238abfc2ab1d8ac2d5e99)))
(br 130
(br 145
(k 5 7 0xcd49ae4ad0ad9084bab62aa514a578af8a8932bc468f256ae5fa19c7907949932834059ab1)
(k 7 11 0x90a657623f213f55a730fd335629313257927232fd263215895a60a0c20c90a2aa343852c85fe24296cec90a2a835b9274b4589070fa57d1b315cbf41bd4b211731549cac5288315a2c4c141cbd0e08366ac466ae526041a1663212625cc5420d62528bb2568aa0d32cd5bccc24c992959a2941bd4a5dcc452b364228e2b0b))
(br 140
(br 65
(k 6 10 0xff262488ff66a4cad2bc2549921dfe1234aa1c21d2aff5784ecd441c49c6cf7aa99498a147f9331566ac48e87ea56624842a69dcc52afd099246a7157f83c8f942ac4991fa7f95583a559ab7)
(k 7 10 0x17252c2c918a52c526ff3dc5296e20e9d295732d0912b54a48dff21162568b74d8b17f891a5572fd0fd275265291d12623e46675884cd8d332627ca4d6e42caaa6a25617310998d9faf9147075db34438b9202a59180cb014e94ab94989348498c54fd052c066649b356e97))
(k 7 10 0x9da1c52a7614b1b20e88ced72930938d9079d849c6ea62655357d3b41c2959b0199adc10f1d569011fa8a93a4059a935c88ec550724266c054a09cac52666c1c2e6728ea424e49321cb966c2c15c9b162938d843932b10faad90bfc669462e41f31b49b348758bf51b23)))))
(br 133
(br 85
(br 138
(k 7 10 0x11124c9b09328d329c82567244a8d22af15e224a95b95a17eaf4b5321cc5b95a871525b9434cabcb396eaba369b888872861ad224cabd471d14356923578992dd26ff0bf9c848d4c54c44f62556e139a1afd82286892ec155a9d2e7211343a0a4546f5)
(br 144
(k 7 11 0x2dc7b122c1126304e6a5286325392ee36192af2456e13957a45461d4912bd83310af518a189fd0526b725a2452a62a8d121332d9881ce5a990a31ce22a95282bd4739054a665b1b18b1191c745b8a515248add2646e46ff)
(br 141
(k 7 12 0x52936932bcf51463c844a8d2215e7ab2428d5e324f97aa46963d5772d0954d95e26c3b926588b13d946af1433d85f2bd46f54e89e92a1126525546af2a69e94320f4b54c1f4bf5f51bd523390f59c8ff18aaf14b488a9a7a919cbd4f210f40512224919cbd546c1091c95fe24c88c8ca38e84b6028912651ce5eaa9)
(k 7 10 0x445393042a622a524a14a4ac8ca194691cb6222dc7b0489ccaf9fd0c15e953167ea313d3d8c551c8e731d0e6224f94e439aa56e2872d10e2455e7cce5460fa62ce44e4a943d0c449522bc879ca8d82f5))))
(br 100
(k 7 12 0x7325ab913190bfc4e51b41d52f50f948e721339296f3125f2390933272f922425a31cf52157c8e369b0992449d21536578952663a274bb214a9163399d88915257d3657ce5ea2747c9392728da1662af0a79d95e98bd5ee0b798a6c215129189d2be8598abe4293)
(br 95
(k 7 11 0x1234cc999ec7b8f799a46c111d91a664e52f3e82be73153dc9c8852be4323067579833398a64455ea3349b3fc455720f72d669154c536634caec9084d9ea858a9392ec275fe4755f158385cce4cd1762945dcc4ff428a54e99b2109b959762edfe8ec55329311d319313d60a45496b3480abd262ec1f4c59ca424fd3350c7d15e88d562b1d11d43d5e4742faec1ee730f96b3532a3)
(br 70
(k 7 11 0x31aec1332d47d9a7aa8c5d9522e6720bb42d7c489773b1d59a9302fa659a4b5361531d3fccd49c8c10a912ec48d373911141536c1989ea2ec4d96e9366bdc4959a4e49998925244ad52860cc492b360a0a588c7454b3456a6c4754688a0a9391c841ece6286cd7c8b9334a519a415214e4cd39adcc14d939095316732d14b11286928859c8b711d9ca1e3ecd1f23e59a9cbd5470f)
(k 6 11 0x18b394450e7aa8c4399a1ce76b70a30a957937238e8f92ed9a990c14d9260c10ea994d9225dc86627a85da1e990734d926b76689925a2632d669eaa31256693b336428aa4cdf05)))))
(br 93
(br 141
(br 85
(k 5 8 0xf90454fdb9d04faff1f2589113fc48d0d533d84aaa43252a915b94f122564f2548717ccb546f5)
(k 7 11 0xcd29e4ed9b190952c5062624c5628342bfc5199a1f29b2e4a79eecd172668f94dcec2548541a7211a9523bfe32931ea404f9668a3335322541fa950fa98a15062547d49bfc25d2653c469f29b1f299968fd41e76cd8c828d232d44441cf94ca76cd272334917c841e768354bd61eb707ca6d6e28b213f41f4c627a989f506857f87eae52604ee0e8354adc0f68354bfdeac9))
(br 153
(k 6 8 0x4be0a8a8f583a4c8e84ba2b051329d89b2665b0f66adc838264b762a63059085bd249312613a934cafe2aff)
(br 73
(k 6 10 0x4bc8490bfc4ecff1222dca33ea5e43054448c99a7f8cd2e52e4147b8cd328733de0b1998bf42fd055c9ef072325f95649e0b15)
(k 7 11 0x4444650566cec29a7b909053248c9933b7ebfc3fc11af547aa447676a9a649b398416629b242ff1321fb1943e762a69996b3498a2a5890f4154d0b19d9ef0745552f541888c644cc151d21e1a49996b342a60af551adc4851508aac687071221069523552b721e8aa8deaab))))
(br 85
(br 141
(br 122
(k 6 10 0x9cbe4952c4a192d13a48ce51506b41aa6a67b06b12a9354adc2a4489e6a67cb044a51aa9a3a224a9476022949d122890d75f7c897222893e447e22a90af0d691122f9a9ce61ea3)
(br 87
(k 7 11 0x2b9dca0b0447dfe7b0c148932588792c6a6630b10fa9092a58a643e98a90b06b7230a91856e3fa0c1f562152368f296c752a22521202153411528acb63a955ba4c7c941139454faf94886118b39878a0a1e4e51596d6c7ca22a091596a4e3a48e02a3)
(k 7 12 0x1412342265a9dc760e455f2931fa8a84c63efd405113c93109598c450627a9092b2d2624ac46463e44aa3a0da9998bf5269b18290888c8c80a4d2a08980c4493c7c25b2780a4d46a515a41852923418f85b9f245563190915bd0526ff)))
(br 126
(k 7 12 0x530799c952649f34323e152c5889ec315261524b2b63ea311f8e8c120a96a223a9ee629b14e1053ec1d2615a465927b2c4f91631d8fbfc83a868f84f5432bc9cff3ea620fabf0fa19475a1c84458e648526958e87ca65822a4648ea992429d3d895314419f4a3cc43151231507450953c89d2543cb1512194954cc7546af)
(k 7 10 0x41c47d3a54983112868386289da1a96232711f51a0e14a4da74a988c741629d888910f69d2a532314910fa8fa7546123392a47c8af271f29c8c2415534560abc3fd4356857c15822951d88c84444f6518a37c9431f3119382bd1f9ca8c0b2873d91f51c463a23ead1058fb05ff15)))
(k 7 12 0x4a4b11fa7b8c580a6452888cc51f4cc650f02a5ea668f55c92c62933272be02202cd202b92be32931431f53119ac54c85c99aa72c4a5378a58895e0fd25a231d17266c045c8fa62a44af49c8c20e7eb34f541922126998e85c9ea3e59b4d10a4a94a2949162ca4998090120c162af41923310949ac58abd0680b36324449b2234f4743586b2593626e3ecd09bafbd4668cd316522147cd7c993cabe1eb7))))))
(br 123
(br 97
(br 100
(br 131
(br 157
(k 7 13 0x7d7eabc4492aa30a94984a52d0d3154a91a5f054c552a6f5188956c8fa1e8ad255e6b09512a715482562a6f51891579dc4a95a2ecad2153a1ec8a9394a55127236d7e366f27e216be5f5484ebf44e9053e95a42aa423922b757a0c0e2bb96891276720a34e98e2a2728d7e823652590918a89143e526b08d94a730d0d63dc7d52a7)
(k 7 13 0x879ed231394b69a4b4869d6828292d9491f4b41f65a1f4ad578499c429e1e7b8f8af1271f3acd42a52648c144dcfa1374f9f4be5992d41a16b24e4850b742c566227285454af8a9a0e52a97ac6c4d52d428af3aa0a2444dcbe59a163212a3a95f8ace4ad1e296a0a57e2a85988216bf390549675f42c55eb0b))
(k 7 13 0x13b86ab42632d2be364550b46dea13946cee1a2bd0d5692d48dfaa709312757548832a55e56c41aa5ea2328511b42a1a46deaa95b8857e8af4355ab307f27e6e4a89c9526b48c86a2b432475b1528a86b1530d456733b46d462868dc844653a42ce41fd3ba1c5443cff5653b3da2aa956887a14a9454548ad2562b3b152b35b9395143e54f1b054d24b98a87b173153588d53cedfb1f))
(br 120
(k 7 13 0x59adc2ccacd0c8a85129cb385d5d0a14f0b57ab415aa7578ad21e53d3797a6e770d10d43d363fd0f5984dcc48aa1f431364695ab3918a90a94be1a9b9dc9441a1e43c5c94a2bd5a8b15a54aee464641f48d194634894a568ad42d642e546608a72cb3942891abd5b31858a324a0e27748a1ea506b879761d48523506a911617d464a50b1768d146a93b8a957ab67707)
(br 130
(br 131
(br 65
(k 6 8 0xcd56c66ab62b4a95dc8c54e822ce5a7ac6c5d92a16e952455e1228d538c145498bf55a24486c3c3d8b71c47eaa27b36d542b48587aed533b)
(k 7 11 0xa922c7d25454ac68506b548a94a9170f0fd4586946435aa50aad0af4b63625b5922a9fa5b31859292e43d92935aa676911522a5762a55a29d3e2e4ad458a92ed262ec217315693efd1315dcb52a4ed0b2eccd489e4669521497ea148fa22a482fa8ca79daa55a23e7aa5b1b42c86a6247e36a71ad3e48c1527b59c6c548d61ad4f3b8787b1dc879ad768d))
(br 143
(k 7 9 0x59adc94972c111b52a4660a7c91a222beb38d89b6093b525fb0f09da368590923136617e929136b96088dacc6b54ab4608358a5adc8da1536c14f853bf488c8c4db061e1ec4dd14484d69a93654b04136c11ee7646453cc49b91bf55a79)
(br 89
(k 6 9 0x25b2546c2e4164859ad0aa992844636a97ac3c23759429522a692ad12f56c92a227b548adcbe46464a94b43351a54c44428852355b54bd63683)
(k 7 10 0xb960860ab4f2262ad30507332aa107118c8c11828386c6c86c3c1ecc14190d87925106929eb5510a608c154c3636048d565f0b46c2352d98c8eb6a71523e87aaa61a26caaa1aa988826d0a2349b5dc84214af4ecf690aa51556885a4c85a4446d3e5691a4ecf51eb1b54a0c2ca6215b3b9495d4557210a8354a6d8337))))
(br 135
(br 65
(br 157
(k 7 11 0xa1c44b71374d94ec11153e55a5b91b14f431724691b54cdd830d13a5b92d46869214f525b155487ccd4a2c451513a5491a88972275f32da185da74ad038aed3a27552f514e1828d0da8aa4552691fa2456e0eaa0ca51544552afaa89d2a47aae49c88594a361b07)
(k 6 10 0x54982af24b113d5674b0f560a6c50d66286bb83c8c152758385493a29f293ec1ca991910a54c96be2328594ace5a8889d08d42aa44e95215f9ca74a22725a553213ab04a9c1deb1b))
(br 70
(k 7 11 0x3042e5833b0f523f3b9f87b0ea5b47e46a719a428c62671147e524367624a889fb1f9182f9729bc3457ca243c7d829b1168d9392a48b9d88f9eb1b0b2868f73b53888a5b29042a8e524445695329a487ec7d2d1532953cecd7071364589b11b2372509f113d68e7b318afa471f0a942bd4ea20f2d4442a6234b0858895f8fc6e5207a9ad534b12342a6c4466e7ac2d0eb3)
(k 7 11 0x236f948cc14dc2b5f260d0ca1c9421582f50ea9d82455e42b044295e888eb23929eaa71823e5363e63615fa2a6e461373909b60c844d89b609f31107b4d8590f47553bf6771f1165d8928a75166b1f29eafcb4389524a94ef58d8a310a4e92afd2a488a5a2ca3ea71fa8884aaec91969ae7707)))
(br 140
(k 7 12 0x9b97c4e49f3fd0a66a942b5ff2314a14b5f8d95f91a9c2bf1b988afc6d4a2b5113f6471f0ff17d1f4b6be889fa5b857cffa1a72853f492aa55ab311f8d842ce4cd8585393c9f5d8a72e2910d653ae29f2ecc619a96a3f1b2ee530715a4285495e7b10ab3889298382728a94686ff15efd19b110af28c1e4610ab308559d7c839073ea62244a92748559cb44e8a7acd0a535314ac463683)
(k 6 8 0xb33fc7f9311d54e3fd670b10626ca7a1967112762b4754dc7c46d0b2ee625243dc7c9cbf4ea44429e731f9d8a720cb32ec9f47e5307))))))
(br 101
(br 95
(br 73
(k 7 11 0x10b3fcf533446a16b90f94d83e51736c9616a50c14e93b3d49dbfd6283045d363ac2c4d91a2726d85ced4a1830d4543f5821c62b170f1454eb0b5c87ea0b1742d9a2146d334b90fd5893b3110a36972c1216274714646d2ca95ff2b13b4ac8ad0e162c49d1624ec5c589154ec2dea12d85cecf910b3e93b07598c2d3b155c89d66892827a6e633b09d98cadfebb)
(k 7 12 0xa1aec8a8639cabc4eae49584dd0d76cd06313ab913af541ac42868c9ece6518c63aa9410a4acbea35d88a9e3315788a915789d44d946bb5c92b136bb668f5588c10af3db348a8928ce9b22eaf54c8cd8e726320a2bf319ca8d4b0b286275061cc98892a36761fb3195a0d6226d0b10b24b4119c8ba3273a1ce48ccad4aff))
(br 120
(br 91
(k 6 11 0x21686a2a754dae47fa3e20d5e9521a8aa1622ab9334ff4184be629dc351526259ac70742d223fc83b35769923e1073b0998ad0d5e464839f31f12fa1c557222b432cc1ed158ca0dfead)
(k 7 10 0x2871517257c340ad86d0d5e0bb2b6871515a5dc350f2f22a4355e2b48aae44555a3aabe6212abb66c2c17695c651fa99154650612556c6420d5b15a188ccad0b59bfc21695acdfe22a9b07586a2b3b0b38cbfc8ac2d7293))
(br 130
(br 65
(k 6 9 0xb933456966ff19a7ea2a2e4cd978fd3d4af8b88a99a997fac41fab922a4acb1a9f1997b348abfd629315e1e55a2bcf5588ff4c89d8b395bf5155c84ce3246656b120e8a93195a659ab7)
(k 7 11 0x59a6485a949899a4c9625c98226479167211312cd72fd1fa8392912719528a559b3452972c14684ca9c5ba947f962528fd305729328cdf2b05b9ce620dea54290728cb37e851a35822949928e2aad03cac5ea3f5720de4ad3b47ac49791e9966846533532628aa4c8dacdfebb))
(br 65
(k 7 10 0x8aa1c4a90a2762a93092a7485599f3170ca8a9154a90ab7115439262162e0877ea2a950b157a156f311765888aae48a91598ac48aacd262c4912643da628aa0e955bb34254932c6aa8684a93a45533530998adce6226445485a7a4d6611d0d10b3113a11a854cace562621729d215673908525562fd15e5889d59b345b89d588ad4cc5686ff)
(k 7 10 0x1533992659adc2ed667cc5d0b10a2ed720b348a1445d0aad28e978512caafa1e160da7316c369be2f3952cc442d625b966294b395852936b721617e2eb3488539bc7ca3cb35db34a98a1a64f6266627c8912b54a2ecc62ec6d1fa42cc4f927248a95262b4bb0ff2b1765b09ab35392b4bb8dd7d66ff)))))
(br 93
(br 122
(k 7 11 0x7fa361532585acd070a395a368aa0e9f0a906d14553154180d25891aa941cee0eb723646ca325229a8354ade562a50b12623cff46c6d664ac49cec4dd3e2152546c2e0f0509383a224c48a8f7432ce4abf22a11b3b8791521f2b8591521e21f538a91541cad6e1cc43d6f3b075131af8a39da162b0b838ff0a34890b3108f16e834a89ba3d0b15047a0d6e8593f072167face36c9)
(br 127
(k 7 13 0x41992fd2dc48d4e4c42dcda315314ecf68318a4d8629ed07239584c646fd5f82467b4cafc9589ca8a66c952f55e468da3410f2b4cb256685232549317e96e4ad234d882919415fb2b46d662ae59c8c95bf57e93)
(br 102
(br 131
(k 6 8 0x11e4bd4e58d3b5f85f23d63230a72fd330b088d8e1623cbf07346ddc46a236391a7c234f1a1906b7)
(br 149
(k 6 12 0x23c08d47c8c9da0d0e22e97a1e4be46a725a43e76832fcf6990bf3da2a3f6469f20a8790f41adc8a93e419662a7151534c973054784cbf57e93)
(k 7 13 0x26662932cd7f0b085538854451e2157e23cb358882a868f038ae51eb30f25cafd26039a34f1a196c93286832869b2628890aa710a4993b3dafd332313e1069b5b854d1f4f26c454852369eb34982dc9fa189f49a6cbf10ab3858539662657f6309b11eb32fec69320a62846accc5b1c464719)))
(br 92
(br 73
(k 7 11 0x12b0fd95a3c7eafc2763269efd41936254f12a464a751e0fafd2169d5fc543253a234f14d88ac943acc47ec8d7ef90fd9788d2751eb30bf17e9912a3a90546a3e1623cbf1224ea34fd0bf23d1a7ed164611a7e88d54a3c7881c62b0b4eafe7707)
(k 7 12 0x13142c7ea4a11a7ec8e0e54d1b45c41d324d883a7c58932bf7ec8c1e4694f90e32440afd461b4f1286838bf9296d330b9888dc5e9f2d03cd0d070bf4e9fb319192d3f51513251afe171114321e82bf4de50c9b1e246a3d0e1fb053c451afe160fd8292346a3c469057ea0c4c91ebf589073f5933b))
(k 6 9 0x4bd1748c469e30b0496469d47a4c78adc919e250c931114cc8d1a9f10a8889282fa8cae8510a8ac461613242c2d234f892a3c4949585a6526bf)))))
(br 89
(br 133
(br 100
(k 6 9 0xa32644e52206d8a9d532569372469bc1d0aaf0995789942bfc0b73ace52211a3ace5522bca311554d248d97d0af5)
(k 7 12 0xa59c893264b74895a41c4cab55f3109956a56ff16e4ad254984bd231942a2224a852dc92c461e136336227503fa149996a4488ab66208556d7cf105264a859c9495689395c8c272998c8a9264772e64b0f7f8cd2a45250a1534992a2210eb79cc3dea8d0be0599c8891d53285256934d823ca39ca94928bea3a655e41c936690f25a92ce5ea4acc10194f70f9281ec42d664b0fa4a65febf))
(br 145
(br 127
(k 7 13 0x152ad17e1f254c6cad4e40aa998795b4946a1410f3dafd32af136236369308b649fa2bc57a2c9b5688332637191922868d24a7b4bd322a4c1106fd49cac468266728d488c113946bf656091214a93d8734d9168d56854ab429cf645bf5931f)
(br 152
(k 7 10 0x33443cbc274852b632af13611f3dc960a24c3dabe0ef109395936256930758889382a6c82a22879784b60b5b0f76320e7ecac3d8fd958a34884d56a6e3e8d1324ad4a24a889ec93669112721ed0a9924a934dafc4655ec9)
(k 6 9 0x136958609228d8fa1c95a3e47a4c8392518b0778826c9cbf4f69924a41a4d7e64abc2151a21f2515f0709b878bf9cc454a4e51f1fb2b4991f15e889ec579fa88a1c8da222332b7ea4ec6cd)))
(br 141
(br 100
(k 5 8 0x932327e9528b8fd2a48549abc3d8854994f56c20d525f2e56ef50995785b8f842aa5eaff)
(k 7 10 0x1eab1054c5d057a95e7b0852528f4159a2a5ea2e43d4daa920a42c655e9304895242d3e5a668a905f54c15eab72322dd057abfc8282a4549edeb0f8b83a90548a6d262e494b344895247d9a334b914742aa5eb0509b369225487b26d9a26deb0f5b86310b292642d8a925254a15eb052722a2acaa53942c3dfe8d))
(br 127
(k 7 13 0xf6997e96f051925f87b132b741c645b854a34c924a7ea64f70f02e49932bf4b721506304fd0a93356e2a5fa83829e21258cbf4c15fa4c829e26483dbf57f1f19a548a9419820a992a7241ade1e4e592f5)
(k 7 11 0xcd0a9828a964bd423f0543cf5468f564a1c2957e1a5723f59a24a60c14c97ac5c5c9ea6691a12154bd4b91facd1368d829153f4f5648929827ec14c93c4bf8ba4c668498b6b912254925498b6cd0b25c92154bd60a136cd1172a64a4e572f58789320a49b348b892a5290aa60af54192d12293087a8d0a48887d2486a1f3954bd592b7)))))
(br 133
(br 77
(br 95
(k 7 12 0x4b51115c33531111989d6728798c336222be622e583330af7f8af98c8ca31ea1434c98d0a272f560818cce43cf73327323889114ecf551a944283c98c5b4c8b929888a95373d91e294b9334fd14a5cb06569324a60a6210b319685cbf442b05264942348526475a194b918cd99cc6222a48ac4424d3342b05ea9f)
(k 7 11 0x4dd2b1232e4c195a4c57adc494fd988f56087e9833191a7c49442cadfe3fd3e3fc60c952b5b89cb05eb0f0a1abd32568ad43d6e4e53b8688510a9f182939588785bcc55b4318256cdc5195a14a9360cacb6f11e24ad3747890a7288a961e1434cae442926b7668a310595a4c9595a2e6462b66e8f099214b796842b3453c8e222dc82b05269f9888c9e3430ad42c8c8ca56937f852c3dea8d))
(br 81
(k 7 11 0x10f21e56cb964a9c2b4b97891564905047b26a31504b549722da859ca961f2b054a2a9c9bd224548aab5e20a19bebf1522aaf64c1c2732b4954a2e592bf064abd4e12d91ae65622a96c14f11fa96a2a27de21e3050bf1564ae450d2378992af8382fa773927c4544a8cb3964ae41967242abd7f3109183a5623452a2a60caca78788ad0c43e2a23c4551f0f9ccac214de57cc682c1d92125b1a7c8ab257ef5)
(br 95
(k 7 11 0x4ee2ab9036cee0e0db3b60a94af19a1079ca2a455829d5c8c11fe7b1ea9da3c49677071821b60f2b528839ac7a88f11e3c8ca993064b43579d411ac15c852972c17a99a0eac17fa7c4e41b62a9911a85989fa3c44e9519dc54fd5c9eac9)
(k 7 11 0x7fa1a7aa9d074ac5c95e669ff190b93d429d5e5ca460e0c12a51f3b182f533453898bf4c14551eb995c145385cb06564ec0a7256732398abc8a92b98ae60ef126e9589ba3ca78384be6e8f29c4dd1e53c1e6229c4e9e27e8752762a8f0af2449d4c8479324a93b159dc1d7222a8f2dc2a45c95f1b9ca5a4ec5495e7508f5895e858ac1deac9))))
(br 100
(k 6 9 0xfd83a14a90d248c5456ca0c563f451192de2b3127216f3116f4f20e8fcee2ab910742857d2a2be8541ade2a0be17e77070f641a7211f4f50caf8bf3942c5552f5)
(k 7 12 0x83a3e9da94b92bcf50512650648c88a473913e854541455e8398c643090a5482dd3b30862ac49f18a4aadcf33920e47d07a29233e49dc1cf2855784f96f392a5721529f2dc41d6f3b14a608c11e4ada3553177ac3c42a2a20e6f20d520b783a148cc555e25715126a95c823d074690737883adc9f41aa5eb05)))))))
(br 127
(br 101
(br 120
(br 76
(br 89
(k 5 8 0xaa572351d42c8595e4f1f20ab238e85747c95aed1a85a1c9295a5d85da36462365705)
(br 161
(k 7 10 0x12319a494da3343354f4b10e4a88366cfcf620cad7cc64a8a7e578932545794ecd06d2bcc6bfb18b72bc57afc1554e57b3441a54b6106b72bcad43c742bcc19a83a90a4aa4c334958c9ce7f0b1065788b2bd5a2b50e51cad08616caa45a0d2a4757f15)
(br 145
(k 6 8 0x4152520a1543c95f058085d90157cd505839f424cbb43892aecf249d190db1d2a30b4a92b82cc4514a2ab4f24590b60843cd51942d5f1f)
(k 7 10 0x20e831512431941cbc92a2a20c938cbe41cc8324cbf928bb24c4292a5fcc6322dcaf2b63f53079306a626283d4d5a4748d558bb224a8aab07233314189b304b92ad272b1213c99a1e4852bd7e23e3eaaa79254cd12714e55caeaa16c4aaae3f63398ab2fd3f0fa8f8bb989e48ab05270b))))
(br 85
(k 7 10 0xf9a1a46671e43c86d538d659c94948f27c9d423b2742c793a8a1a16755f88ed2d0546b04a18e6338731fd056091516691a868c8456866b7c955221d525247053cab4464d62246d19c794991f06b8ccfec60af4fd131d10b1ee7f192528cc56860c2368e33915e4899a2be62334af8fc64579228913998866ce63e3e9e64695)
(br 79
(k 7 9 0x13120ab90f21ed764157260a4c182892157e2e4c10de3057e7549c2c2bd2a0f2b9172cd1253cab4c62e498a3e792ba1f5fa8aa543f63ecd3a93142c98aec4a88d1e55a3f55d455731f4383caec3cab4c11159a91f4f5317e93193ae60b23)
(k 6 8 0x2466722c8ca0e48e0a793043499a488bf1368560a9cb303a9e4af489430d62ed3998919a1a0d2a2bf532cc8cabf432874b0a28386b4c4b38c91512b19a1a0d5ab7))))
(br 130
(br 126
(k 7 10 0x10720e47c2b63707ac8ad4ac56c8e627907956883d2d63262ad2ce574913e4989327d0a059caeaacd4692b48c959a4349ad1f2461628b95cc52a246691232cd1657cc55b1923e95891c7cb38c80f3234f9f4184bb91a541e4c1a58c193a3662b9)
(br 138
(k 6 7 0xbf48c2a2995d85596627cb341ca637070bf5d8950cda8a650655c45cbe4648cb324c256aa59a0e3719)
(k 7 12 0x24ca509faaa024ee332309aa7c994188d40446c664614f2324d4a172932528caa28d598b92cc3494a5ca4c0b946a7d262156729405831b0349e52a2b485335322b413258d450abb1323ccae622567324c8089395b354a14a568790f2995dc34528854c8999ac043c8794d94d8ccae460ad46a948091b5da6449895a5e8dc651a4054acd59891a7c3c956ad24ea507956a3426c91a9cb3296024fa658321)))
(br 95
(br 126
(k 7 11 0x4ac3a982a708c96479989394ac6b0a3315ca74a98839583e6aa25632b9306861e4c12749aa329c89d25662b991a7c49d2b48d31504ea1cc98a4a790738ebe51a19caf0ce27cc31922498a164c6861f4cd919e52a4ac98a2a45633431120a3319c9318cc8d3aab23e20c9cc1c4188b5449d49cc6564948ccc48cc544951af9a18429194ad7423b438c9544e8952748513abb438af2729d55cc646b1)
(br 138
(br 145
(k 5 7 0x9cd0c9cc2c266aa2649d5dc349c9399ac7c2a842932554fa72254852757719)
(k 7 11 0x10b194c84d8b9c1ce236a329d49aecaaaa29a8589335593a3283112529194c8aa8bba9a75270b23e8e84e982ab0b98fce44e9831da0843a94951624ca2c4954a1b455589335117244932af2725593e27d3227c2c9724c9d5261c4554352541a74448ab0755ca4d3a0e2930a224a1d4a27c9b15532c1aa84a93a8310a1ac714ea7e3343))
(k 7 10 0x11d405191070709f09f8cd0cc611935a7526a527223652556322749ca960323232214cd4c8a6cad0b4488d10a4ac66620672bce75324e33485859471550d1ae33635295325624ea5236969360852cac859f44e52b8ccc4256994283ba748552c364721)))
(br 85
(br 145
(br 102
(k 6 9 0x42d0112a9ac6420e33150fa4991a23e7909f20e8627e3f194abf420e321633927275296032708d9a833a36525548d9c9290792ce6746ce64a27491494a58084a895aa9e459a0e331b)
(k 7 10 0x101202a70fa52a4d3d2329ca54b111f4653a47c7d2623ed2cf24c48ea623ece42791d30c652a274790ad9cc947ca3255036abc7d9c8af8ca5562fd0918c9198f91f123194a89ca744aabc7d58c544c8f229459ce6320f27d13aa58093d2344a919529865721))
(br 140
(br 102
(k 7 10 0x23e953f43f52758d2b13a2c48d35c6eaa8322a528fd2171522a7c89152c6eaa14b630f31b8fa4c488834750b4a8f67c89107746c6d4a27c184711653a4ca0c30a4e918ad0c3f51b4683f9648aa36834e8a54543e48d41c6d22b3)
(k 6 9 0x2949509f4c5074a9629d039d8cf62824c8774ea4d4a236a514a9d59c8411a551e55a167254e835cc4930f698d0c19cf6839cd2afd024c8398ac53a08330cc52a5294324e954852315))
(k 7 13 0x3f52112593c54668fe40515334d71b092a0f278aa7249e163f656304950c1a5a728a9f49ea4291242a51f2cd8da4c8e91d0cd85c95fa0fb2b11a85c36421f4cd14b0149458a7a3e59b558dd8c92a561222754b0b08d3294b2b9094716266cee2a274a527a911294e922cd8dacc14a48ce4c12524a566202917cb36361131d0b11e4c1399278ea3666c95fa13ab13344a962669dca4c9e2b43)))
(br 140
(br 65
(br 138
(k 6 9 0x2864399a9126235a869515a4e92a66a7c2e52a19ab32e53a9312a33415e86b94e89d43ac42c458acd0a0aa872c53a15458d0d9a99)
(k 7 10 0x13258c1c5cc8e2ac8d4320e6b12a579765996224a9d0da28a5459a1672274b10934a91c7cd0c588b1839357c9ac2748549acd9b1b04c9ee1a0aaad16e56962850f695988cd05592a7433469588932ecb14ca15672113a6684fab4439668d16259a764a274668d298966b14281acda8712316e58cc5432393f4c507359452afd))
(k 7 11 0x29696296be9313e58907165314357656c8cb3051498bb318bb5985ca4c5c92a58c8c498c6a5162b39c89f0a55398c556467c94a93063488931bd76b366c6c162569cc939887324d4a2ec8dab452c364614acd2b44c93a4959abb22e918b1a369ca9423c96be4ca45672122e9d8b9318bb23a66ac44eae526098a1d3eb92b466a2e43ac6462c48717653b3566fd))
(k 7 11 0x13ebb2ce0f29475254343c92a58859ce42ce6af904ed557659ca59a2c49485385149d9e7222f390df2959b364b1b172568b99e91f2ccb92ed0e2e52a1729f29d9a272b91275f0b9334ad9cc5c9c879276627ca1d62fd0fa988a55985da661b21))))))
(br 97
(br 143
(br 100
(k 7 9 0x92c2c214974a8b3b195eb70a5a748b568952bd6f151192a4f625cb31223ca6d6e57c9d2a454c555a25c9292a57d5a54a6c414b14bacd0b1b2962748b16297af885a68a5ce5213a88d8f245ab453a75564852312e26d0a2b4b945cae0afd)
(br 85
(k 6 9 0x828774e52aa94544aeea4593a464b107754c144e632cd8d9c40799ca5425646a93a9074fbf4262799088b246797ea2a09ca55fa8b242793bab47e92b24b1b9087eab43f51b496b28d4a446aa60ac1)
(k 7 12 0x23a4f9f21725892a429e428a7672254a93a859ca33946bf42de4252d2b7e82952222c9098d5b5f8d895bf4194a52556e40466a449f38866a449f42c6d2f1920e0f6792dc15a7980b041e56e60cae428a8b914b56c642e516608c14b919485493ccadfa14e59a446090a54ab48389b60a7c838a714e912b2ad4044da7d82791721830124552534c116e60c044296e2163291a7871214534fa5e3705)))
(br 122
(k 6 10 0x4d966273072cd5216e9515283966858ab2415325306560a9668b72a64260cac514cd94c1c12646add52609293250ab38dc143ea8648505598b31669fcad6e2ac539e442c15830f)
(br 87
(k 7 11 0xc91fa8dc642883cab43dbf4c18790b1accd7883dab5934302755a4299b1b8c8cd42de2122852b5923f4216331b82acc8aa362548cb355642cfd2c5920d6116ada6c2ccd78849bf42ae2b33083aa854a0d2653c6e0b07)
(br 73
(k 7 10 0x3050720efd182839077ea528d0a6cae428aa0e202b341e360832ce56517ec64a1a564ad525b9014ad8214b4d4a60ef1182305662cc59bf6462ecfd17733839010ee454fd3ec1e3615260c849087d2ce32fd24229ca92e4b37ed265705)
(br 66
(k 7 11 0x8db24f12ce98c144559278d0c1f5318d84a962c93c687191e21170b0ba58c6d921930b15a64c6e32b30bb25e326486b42de209f3ec6d331ac4f87d4baee0b0710b9890fa190f20b231930b59848d5a5294f430ad32616b38c857d667eb24f11e27e8539eca5a192125e66bf5671909f982a7a183264a7e9d497ca5670f242486622dd664c464952b37ec1656464c90d64ad9af126695c160f49)
(k 6 9 0xb350ca945445bc478a323c53685adc539668cbf4c105295b5b45905324f1105788c98aaae663c61707))))))
(br 89
(br 141
(br 130
(br 122
(k 6 9 0x1235192aa425d22244b966893129127513da4443ea28d54adc9499215395a7a472421bc83326a34f54a1421552c1)
(k 7 14 0x19a4a50a43d5264d3c24e2a2b547325522459a08ebb3250a334a9215470d22652642a44ad10ac9a7c6411549d5522569925daa6588cd544a8ac5538c8949728c952910d242ab4bba0c1c2e4a7648cd10664aa64a15266cfd3d19a549269ec8c5455266cbe0220c1ed22c983abc1733b8ca52a28c1454cd2a682152ab15afd1214b9211a5225489742b269e2b454b24244a9a08a946aacbb1f))
(br 100
(k 7 10 0x1eaa915efd136023abe1e9b54885c951948a142b499578fd4563e47c41c6501429eb2f15e8f854abe4a23f5b15fa2c041ac3598c879ed3627647ebe8d0fe2a4d70b232879527b48c950b210a925cab8f9ea0b734a5d0ab1)
(br 140
(br 102
(k 6 10 0x13b294ab176931264ed1a559ec2a4ee4592e4192211a48aac978f84692e195569149adc2733b4996212293276b14b824cbb928934183f53ced1a85)
(k 7 11 0x16e5293b46956a91262151a55bf4568834293952852a144694aa95b84ea4c29d0a9915242a34bb2f18a0d2a93149142841a1442922c55b84295a9cced4a11a8510624a429773b47d1a4f4c852a4c2a58a4e54b1f55c8442932558972ae3e09742ab442aec9c9528a84cc5572132a93486942a0e76b1))
(k 6 8 0x1212c4cd162908b766a4c589392a64266c7c909254045dced622728511b074059b23054ac4549f29ca3454b04859251572119b39adaddeb0f))))
(br 145
(br 126
(k 7 11 0x15a29d931941c58a86494a73da0e2b485b241924cafccd92aeeae8519a82882cac45c665e274c12573fa190520ab98383364a5cc742e53abbaba4c17e66ce5450ea5682f9733964d5c11a812b6736345825d72b113938afd3a3e53160c7c8e90621f0509c9d64abf4c8929729b075929729929d92af)
(br 96
(k 6 8 0x43c8e845d0c496932f87afc97a2a5ac46c1de30507711daba36b65388d10597a4e5608549afcab0d297c160321)
(k 7 12 0x2c42bd524eafd051631508d15ea889e7b82bc44e852a8b254050a216851258594ea957852a7441602851512168ca2d0a4ed2480abe420c992abc9c9931f8acbc78a4227655a167708785976859f8415e31f0876496285458b14e84cbc43c5214d892a6d52c957ab45293242926216a215a41175162b4c94e55e2959b07)))
(br 133
(br 120
(k 6 9 0x3f455adc15b438c8fd95a3e871fa43c9fc051f5bc8495a0e122ab5bb344c88b8391531480a1582bf)
(br 135
(k 7 11 0x305190b79c8ad1524ea665e486021326d22a7ea2c4ca744eaa64a7716e9785fd25fa808b711743276117494ccbe320a8aa51a1ccbf4c992552964a85050c771ec653ac95321332564abc4565e0d68b9c88b92854afd82f5)
(k 7 10 0x5490aad08523a6424e4a958669de2a4ad2515a779085693b4ad574fd6f218caac15a6f0de752665e4ad1f1164284ccbd5f257e84895f250de496be8590b244e8cd45a6697842a4d821762159325116275262bd3264c1cc18a864c945d9932f14949cac13b559cc7dfabf)))
(br 149
(br 120
(k 6 9 0x87a4a829057ea0ec92863da0e60a4c306862b449bf4c13d846c960f3b02fcf646a3a8b7e85fa2e0e23a80afc7ec15831f)
(br 126
(k 7 10 0x1390e654972a489990c14265164ec6441516c908d0cd46d261e08b4fe9299828a9a64b6aa28facab126266a36320fa8b2322664282955928504cd25415f887085315067d33432ae63223254e429919aa92e60a93)
(k 7 11 0x11ac12dcbf10ac9046a14a94c8f608d9faa65e2142164a5510a4951a8b5b81ed8a992a6a911f4c9528d60c1424e4a08b46a1412e934893a42a665e14a42a4a8b5bc645696e2dd821ed4308d26c2a94aa93dc945d8bb29d3b4ccbc3342f2a8588bd161525522cd6b70a7979053d96e4cc6b46b050a15266c95390cd2a2a992a726b305eb0f)))
(k 5 9 0x10f21f0d12f1ee1e78887d255726d7e3c5272521e78ab411a5fa4de307)))))
(br 93
(br 122
(k 5 7 0x105136c9131488cd58905548c94dadc829390a910a9f94c16360b92a666bf0a999b262b07)
(br 73
(k 7 12 0x23282c84f120a24a62a0a9790add1b13aa6a4627662fd0b97e91511afd0511b52a469233e4f31b8ca0a78a6c559153f60a1f43ea544a8fab9788b120a91132236fd588fd237194e9f48c9153f60a78ae5070701c633154e8f10ca78ae4cd26e4a0715ca744c972f183893a9707131aba0e4c507459194c44c973074ec8c5c9322e5494584ccc5074ecadfabf)
(br 66
(k 7 11 0xfd2dcc54c44650f3f4f62427ec644c6427ec149fc3d6f3b22a7c846d6e838ca0a1f36722a20e37316488ac952f3f44f91a64c6e469b20a11b18acd8c9314360b3b4187ca929991a9c25d3190a1e8a862d248098e4618a98ccd2392898cac98c8dfabf058a0a2c53164c6d0613254c5498b248a953059989f20cc5192539071b13e4198a2fcb198bf64707)
(k 6 10 0x838da648aadc0c541c6d32a72fc21e90a0d6e29a98a0c29cf7237ecac3c4c92fe662fca7918a92b4b115266931465057ea2a78a647e99a4559278add0707))))
(br 85
(br 145
(br 143
(k 7 12 0x1053342542367279538eead26a9298a5295e2334b4a8c527c8d8287166c1c8ea0253a4a314f2495355160ac11625689b13e8eafd0560c54414cda2a7a19b354f5f24f63256d570ce1355a2fcb1073339e54e4ad2e620ea792c43aafccd17e66c945f96266a9c1cc9b234ce19cfa1dc8d8e88d27c24d1a6766a5672fd)
(k 7 12 0x1630717e414b183ccc41ce6a715a2fc8ec05821f4a58fa95414b183d249ea164a84192a18b5b42e4afd10f92899224a580b057e14c831832719a4abc42264a4191d217394abf60eaf08e9f29b8d81f29920c9894e679c8678ed0c33cadfa25680a4282a6c3164282a9c8ea5680afd8242c7123a80b04952c458c143a98a2030b4aa0af123a2249520d5e1c44ca54833ebf60e93))
(br 141
(br 73
(k 6 10 0x274912a4cd256fd12144922548fd454a94a99ab711f90b0433485a963e296562728a9f4af3350618a4aabc7d294cd8086699515295231914a4ad1f54891609073051a2656305)
(k 7 11 0x529dc80a6ca70fd11252aa53647d4f3d08d264ee11a489331f53b341ae4a808b1335012560e1e4839fa8aa543eac42c49f8389d27c917c8774cb363e7a94c2a49520b07578252cd2a60b077a84a95a809dc48536c90993243baa6425654180c163f3320e14f07668549626693a4ac1d5e4146694354addea83))
(br 73
(k 7 9 0x464484988c57cbc63e4548ea2a8fbc536b711f29e4250d7e4ac9aa3b0178b0419e8650d7e4c4f912a672631d8f8c11e26694cb71e26795bf48ea32588c14757e2c4bf07d8ed2dfa3143391f49e029512a4e4fa52afde307)
(k 7 15 0x7cadcfd305e31f1823d63a959393344e4af5fb064a20e5695f1947420e7c9d42be0e950839327c99eea57a9452b06731f788af4ac3995f251f20eb35788579d50704d3e99af99cc7dfa26c92afc92bd4254fa2fd4a669ea15e99132cd3189aa62952c4cd399de2b4322a95822a63a1abc496867ab057e2aa1de822bc9164c544a99a8abc60f33))))
(br 73
(br 95
(k 7 11 0x4ac4293b0197c848ec5495a02f10b94595e4e51d4e8b929449e02af78c1c5c85260e8fa62998e88f8d2669e450d554951f4c532af3a8851d53efd09d214a580a4a0c5a5c065e1d428a824ca9672494c515e757e9390b983a864fa3b418a92b4744e54a62c05e2c1)
(k 7 10 0x9b1faa70b17ea2b0727241d5229d9a29e428ac6418a4ad2d6e2dcc1808c1958af2e498891265f2b7152194955cbf45290162875294d6c18f8cd1e4628998fbf4314f2c1538529ac3287d428a72e4ea404af075a5a9d8a790a533a762aaaec05320af98bf5153aa560ef1))
(br 95
(k 6 10 0x1e28ad0c4288cc555f231014295e7accc9094315599a4618e86af3d62b252029890f9284fd04f11ea21c9992c3e8647caf9184054a85202af14d4fbd666c10995789f3254348e3efd)
(k 7 13 0xad304a525615a54983494ec92982afa1a3e990c1a1adc608ad306427e8c12333b3d61e14956a147ca731f91a3410aad10f3c875a8adcc116eaf0af4c96f01a193b958a5bf4c10c1a5d0c254a59c8ad3f48eb0697238fbc42de763f4b73a9154c91b1fb1f31a6610a78cc48d9e2495faf910d3d4ba2653b16ef54ac568603ace63efd0635552515e929d4f24aab442a3e4552557a6646c9))))))))
(br 120
(br 102
(br 91
(k 5 7 0x489cc57a0c47d22b313259c2c4ed294889fa5a9155885cc4b69235547d3247d012d685cb53f33)
(k 7 12 0x57c8c5d94648d5f0b11949e6623eb92bea6233632bc2fcc651c9e1612b310634c9f43a87913255254339d6628f8a7a4f3524eb1a5b053eae44c616254898fabe469f2468587f41849e167d4f892a352720b0b9584d1f27d14e1fd6725246859d5222535323e38cec95a7238c8c969230e71f9c8918cc2d2aab))
(br 92
(k 7 12 0x1773549e0a4ac8c414955789551c2c2fe628f8bf1bcfa59a4c0499774b3c947233192528cbf0fe954c89ac8d0b0f24a90b5fc9cea2673549c99a2a8f91f1f64f5325a4c54f2be6a5143e8d3317e9314b64f232c612679266a99fe4f0b82a7c568ad3c96323422e66ad8293926685d8c49c7d2ab7)
(k 6 9 0x2169f4aaac2b4f24aadc4051949e462550120aad17e399274164675858912460de35a4616955583ec9c515fb1f12724f059195349d470b4f820d22ad2556eaf)))
(br 126
(br 102
(k 6 10 0xde8fc8d4e8d2dc8c83ea62b982857ce48bc6441ac40fa4698d059889c9f4989e63eb991a7c46448ccf3946841893ce646792765551f91c652aab)
(k 7 11 0x4e5275fa0b2327682adc0f35342d2382a7c0aa60a8d122fca345451a7691ce53a27c39a331d24e1ce760ae47394aaac8b8a39d88f9673b8c88fa7c4fa8c95049c7d1ab19184c6469513a3e831a7491a5662932c608d8598e4e9f5f8930794991a4acc417e955891abb08b9896ead11fa4893c2cb388d1f4a59e47bb8846d8e572398a7e0ab9))
(br 138
(br 95
(k 7 10 0x4cd1726a27e322568eaac668852254a5c88b274553ea7e4f53099558992c4b9498990634cb344b4c149ae66a1627d2945dae4ab938cd2ee333b1324f83d44eb3672ab27e662144fa254613a60ce41b67693a94608754eae5270b)
(br 85
(k 7 10 0x11f3d49ca528ca445ba3285abca095e504af1329f9389111341858a524632a309913185ce51957ac48ca16959198f95f0510b0599d89185cb6720fe96a74950fe4ed2796a465215e4fda4858fe99d5442d4642e672d0fa41893c7e57054c8555328327c85a4632cd)
(k 7 9 0x12a4e93e4c562af25e24e76b90995b93ecd12f6694a4993e2544ee66cd5b93b16e4fb36329716e378c122c97569274f85b932ad1329f5785d8b741a659a0fa83304bb16e42cb798a765353193cad7305)))
(br 141
(br 102
(k 7 10 0x58c641675f53a34146599bd1b170b30dea346c2c12a3e87d177315ca3646216b926a46ca60a21455646319e4838ca7c419662cc32922838c89927e0ab71534cc7c88d94a3323a78952442663a4650b48ced4f378b30faa38f85f1061075f2fa3491abe8cd3ca99012727d91c9d3e11941a743ea644e6168ca555eab)
(br 130
(k 5 8 0xa50794fabc217414fae42642ac4ba7e4f29528991069f5788d11a93252a0a7d72c1)
(k 7 12 0x12b5f27c53d5f46c5c4aadc122968f24ac9d3e0952c54a2c5720b949d2e9e6f07ca52a55192a9f46c8c5b89f2dd5e2752527296a3e955c827e469dce451a5d4b19276a792a48c8fa1611f42cbe7d4fa8c4fa564e2c4254b10a32fe0ebe57cb749e9f2d7a84488d6091f1ac89488dea3528c12dc4e982610c1466a642d4691c9c4e8a523285a754624a1fcca9d58851c2cb74ace55eab)))
(k 7 12 0x2c44697e630808fb05099414aa31afea609cd4cc6bf85882c052d11a2fc7920cc61d49520c8f550f218d7e1e65b3108d94842cbb4c9733117729829f6469f09f82821c152d4b8990d698c644ad330541adc9da1642d46133054654b20c266aa82a32a3a987f47cbf27c27d7f512aa1fe6e8ca744193eaf99818cf218cfa9f11d4e97e2753e57a0e46ab)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [99] [105, 107, 103, 106] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4) h3 h15
