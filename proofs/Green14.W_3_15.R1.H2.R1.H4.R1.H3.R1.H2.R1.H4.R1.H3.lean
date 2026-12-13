import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H2.R1.H4.R1.H3`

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

def rootR118 : Nat := 0x400000000000000000000000000000
def rootB118 : Nat := 0x20000000000000000000000003ffe88000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 118 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 ≤ x.val ∧ x.val < 118) ∨ x.val = 217 ∨ x.val ∈ ([105, 107, 103, 106, 99] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 101
(br 123
(br 100
(br 87
(br 78
(k 8 12 0x5f2c425d078c9278190d464b18b94120eb19da1c18e4e8c912ff02ba149a9d49a9214298e621d48527693a273583c2c10e31a144e5452f9d6620eb1916989a32fd4b88ca1c939de8c9fa752324b5fa852763f4ef3a93b3bd0e10e3531cd60ec30f140d3186831c34a6a5a90c4e6a485de25a90c4dfa0c6779f6536a6c3262a1bfe3241c20cfb9a92142cc6167b20640c9a9fb3b438fd23e5898e2e0f70323e6314331c9c318489d49918ea7192a618e3e50626fd7f93146d274d428e6a93cec94a763a8bf21483244c75340d8622e435379d8859898c26e639d9ec0ff312c8fd9a8fd42922751311d4ae3d8851315fa6f3531a661715)
(br 66
(br 72
(k 8 12 0x10742d1320e989358fa262dca2bbe2ef92260ea31cd6368bbf4318b73bc5bbeeb646cff16f1307b5bbee9a11342de34398c84195664790b9b83e4c6b7166c38d9313e4238cab37fc643fc31ade821fd192de5e44c8cbfcf618c32add31232b30fb9ac1d8729031d0c31c2c41adc286329883d8c73752c83a1bfc9a186875bc11cde5b9322cd0e2a71931d0d1732c5446c8f5b913153a1c55fe4be2e1662cd0247cb44b6a68bc5616f5)
(k 8 11 0x44cae242b778a5c455311f317378a1a3e989bcfb6190e5151b10e8f58a8c90883ca4a8bf43feb7213e83fd1790d6cf94568a12445e0b510b318c288c7533f8fb2a67dd5ca3a8c5430e6e18cb721d1e18d178d88710e3d9648d9cdff2198a848fa3289a2a1318992d3ee2ab71213c43fa2662263732fd378abfea60aa7fc647f9fc81ade5e1fe633bc2328ad0dfe7f3d85647d3d65b0725a90acc4e66e8d9fe28c598f72178cc451966166f1989377ac561699))
(br 86
(k 6 10 0x829ec82a5c1eca31532b8f685a64973cc54438a30f6993f931454b38583f91545a656ef10f6205462cd421733344c3ad4c1e475a9c5c1ece65cced2efd)
(k 8 13 0x4644de867f7f8795b8a1bfcb7978f62a2a49eaac8591be626d85a644bc7b26a8a831a067f98c2d32f111347d17a28aafd21a94a324353578a722dd0b216998a9fa4d49aa1b391f640e3e898c32dd2786d147f91efdac897d1447d19479ec9c9fa892168c8ff42e727eacc81ace9a9351bea60b39ac2d3211f537ec568625e85cc5193e498933151032ccb797915859f3391f68cbf62e9105720f0b4c8a12164b87fd4c59cbc7b127978f6073b0cc6170536a6642103979314b52112741cc659cd61699788bb49c82a0e4920a5ca5dfa18c989f26f1ec9905bc1e5245dfa186b3a299454d1330cde13294954f60f9869274ee0f3926493976fd31cd43e4939870d9a92742c49d87357891744cf924e1ed6f0da28f90fb8bce5fa751fe44d2f11b45e6283d4d6e44cf62653985bd5227d))))
(br 78
(br 97
(k 8 14 0x8cab4b92243ee168f86d86a333f12a5c8751ed5b3114d1f73b5893b0ca9323e755cc54515de262ef9087d9ee323f45f11a8c9fb3f8983fcc4172753f8ab3f8681d61b274d5191199fa6afd3be0e13b8fc9c90855569465cc6444cfb9f8525733b8fbf41622dcbd1f4589bc7e768193f27f4727f3b7d9fe2a872327ea5c7e96120e8abf5263f52e484226852fcc47e91941c1c4c53b4194d24f3b45c55620eb0d28a9cca5192824650b9c86323e3a9fe9a7ec557205f42cc442881276639ac1c9dc5546bf11f0919cc3519aa92112f194a9033f47ec4c3686d25ebe0b27529a6d93c368a27278c343d82abf52f130972fcaa272bf3191b7ec1e6a4a53b0639892e0b30d4c51f3f922752ee24f7794a6a97851cd48fc9cfd9da1e2aa7)
(k 8 13 0x2fa4cf31de4789342cf32faec1e65dbf52e1ec8c8a3977417e91a514fd455625f1fa8b8fd5691558c7d0e2167ea4d7f130e6419e64c515588872423f9faa59ec4490b21e2abd53883232f30f68ca167e8f317d22a710d4564e22b1311748662f38c9157ea1d763f40da8d464e6514bf312327ec557eff2528c9313a90b1399390777ca421c4990f0725e73194a91744cfd24e272f33692f0da28933fc439261ff531ff412c4c72703fa4e5e10f1320c637fc644393b49962fd099419260b2933f88324c989648b8c6b147c2e2ab9))
(br 81
(k 8 13 0xf9a287cd150b171622166a3edfa434f146cec2150e17c8f04d5f28d37c4d7617c9723c438f937c4d7a9107f83a268686f2f4b12fc589fe2a435154390d05f5e90f1597859a3446cc423d622fc8f2cd1b2d047af4b12fe4f158b90d46c29cb38d8b12fcb347cb445cfb2f51e5fc5616f521a8c837d0c3cab62a1e3053f41e55b159d9153e47886f8acbc7e86f4be2aad07f78a552605f23cbf2c64f151f256bf62e20a4abc40da9537c541f7154aa3c8a902262f11261b5321b47937c552abf85ae43b92e0b97da1c978f878a1c8512e3c50e8d2f9293c48d1fa7888b8aab40ca8d20e959ca06252958a88d78a9c97378fd2144c6368abd457e06194b97ea2b1f22a46c349f8f1988958abecfe4a4f12268c837c557294a54a2a1a2730794a357ec3)
(br 93
(k 8 14 0x5f1bc0de86cfc8da1a97908a125dfab71fa484fd58afc598992548d538852556287036cc62a1f42dc46a1cdb31908f121446a1c4351911f31368838aadd320e679a3c3d906b716e3e9660c64695f5b9ce62850ab96f3142c543aa8a348fafd5089912a6d11a1613ce6295234db211214a91346bc4508b346bf54eff1621335716658d150a0b742cda950ff5b81cd1e6d85a645b92ab18abd41264391e958a9e225dfab911e4685f11e6d8587e9b47b262f31de7ea5c1f4651d4852f8799b51e097a797c6f8983a9b4f31ec42a2a837fadd424bcff12f439e6971fe8f598870beb73cc5b8be54d0b22ef90ca8d37c4c4c50d23d6e2362e1be16f52164e5214644a9eb31369178a8516628cdcd5f10b464fd3a9bdf23f4515e68d59bfd4e91)
(k 6 14 0x42bccad46c4c20689dad5393a762b48d4152679ae40e30d488fa4290d4688d59b0c8682f60b1f23e82c3498a77155c98613147cbf998468d2b390a149545456d14c322ab904f4be8559a4626b7)))))
(br 120
(br 97
(br 86
(k 7 13 0x4660e8a915459152330727cbc2173f8c97cff093a1cb648a9c3a83c9d62a1f71922a793d9293cd667f081a1cbe41c92be48a9031de634f10b4660e8acbcde3e4fea328a4092643494c4c93c540a2851553646c950e0af96e5216c798ac4c235727cc342352644d151f30d41687253fb0407f3ca1c42a054610f0b10343add4242c59c64599fd3a4a44650b43acc5ba327b2528ca4a8abe522af)
(br 121
(k 7 10 0x10a44d12a71255f982a10a18385ece4b98685ccbcbf8c8b9284599fc50afc96a4a50cfe269710712527c365e2350b9f907435134652e13189a6ea7c6489c94fe253134343d87f5992f1925e1fcff9b913a590725e4f25539132d25cc944bc657e9d)
(k 8 13 0x2528c88724a8a9fd729d12e57a844b95e5c8972dc3e863428eaaf508bf07931abc4a56622ab93a9fc4491b94a3221d7221a85ae4da21a872fe66144b9119183155c9d4ff554ea0c08592b054e2e48caf52e21a92a34bd51890919b2a143363286cd440cfe5f8a77fc953a2bcb90ff9287f9fd661fd2157a7506182a72bc2e61a8ca4a9d3ace44b90b538975b925284a31424d97297142b7119668973a919436722726d25c9ea7978b716ea117aa304c63685c1c4c60f1944d9aa737844d9aa712921cbd4b87dcd515129a7913afc953ab33f80b34392accb70b3928215671911b59c959aa77f831a141ec9e1ecc675086a0e7dcd5193da755e91)))
(br 91
(br 102
(k 8 11 0x5da9c7ca6c3cd2e206206f346c9413146c7de7051d536b905c4a994633393a9071169faa719419250f9abc65135d93144d0b79a5409b358ca160e631d5e8e41d1942cff41816c6d4ac64a2c4c50d0336c957611b050d6988bd8fc1c25e531313f89a630b79a6415340cdf1b8389abe4b326a948f396c1c949553ce63038f8a69664a83792e851968b294b6262628dc0c1a47ba692e2529759c4c40d4e11567079283d9f28b11e41a1642d4e4bcfc4281c6ab1f2ab3153d4c928974295532ace3291)
(br 87
(k 7 11 0x1211fd3926441899818c6912a62da1614798d0c0f74583d65422162da657244caa92f12f2742e1a92c0c3d91343489d4a195311522a1654df27f4850650d5722a1a663215d8949a481c1c7d90337906892069711f81a26f948a54242949ee263e6ce0f67cc4c978f743458a1921accec1ed224292b290834a9444552a5152e750e65151545a66a62622454583cbd0b24248891949ec3fbe606ad)
(br 93
(k 7 11 0x29f0b126a1a072f092284da1429724af94884893e9e12a46a6490ab4568ca4ec751ed424b8ad0eaa115a3aa5cbe29c9291598ab496a4aa137a467f131159da063e636131a9c6d3f02fd4e36918c84c9ac7ca2a3da84296795694224243922474acc626ff)
(k 8 14 0x7520c1951a5092a5ebcc21515989334847f2a832a343c9ed534be8aad13b4cd032529dc4d5a14181c7c47e072723f1379a6c8aa0e8d8a096397abea9c7e0606986a367da4c9d93b839f7634cc27bcc264f38f83b8389986d4c8392f928accbe1a5548d54d418fc0e4e28f032cca2a2a2cd0a4ad4c81a76a99bca0a763cea71f0509cea62b26923494a5b5359d3c8c9f20df53b18672423a90b59a389908534d65e73f89a440938a92abd24a8d48883c951324e99c6446925256822360b1f79847e670551c3f9233b0958ca2b530fe495228d24a9892599be48a851418712447f4987f81cbd5ab9))))
(br 94
(k 8 14 0x9356cbd0b182f310e22a87518436072f10d0ea42c665e93232f34ba441fc9b03d9f2ad3f825ca37cab4bb4da1e76176518b625a90aec919fa1c1f55a489fcbf8594547c25d232d12ea6c8448c65e71321a4bd0b3ce3211e3f92b5fc2e2a4543797ef920a1f2912b62a8708aa1d5a5fc2d46137031373b07cab44555b2f3fa4c868958cbcd2eb910744e761353a9231f127199784bc1c509670544de6136509671926a428da4bcb6a720e898aaa9ca12ce327f09b24e32bf85b34599f285a4226a2b4f33facc5391e4d9532ccf33fb04669228abe63e0fe4889ba2be52107f5692242d7715898a724c488692457715095a1c8f5dbe4143659b84790ebb2448e2ec912dace32ff)
(br 73
(br 92
(k 7 11 0x1c55abb15a1d52f4dd144bc2fc2d3a0ad97c64829e68d4b8c112f8689585a751e42c9b5fccc7c8754561611597c64515e68d4ba4415b15389274665e12a569bc9587d25662bf85a8c25e7fa16514e922274ea1ff2524a5125483982859d6724347cc550509d255372f0b392a0aff1313a92a1d454d33318a8cd82c2e5647cff234235822352f2f1830b0958a94342d253abe55a7f)
(k 8 11 0xe246a5c3cc4383a2a23699cbd532bef34b9fc5f879a9cad6092f13a8f12185afd769b17e2524c9f27f5685fa6d763043e4993fab44e95a4a8ad37aec3e91526d76bf8583f91a9707f2352eb328ac12ec30536bf79c4c216f35f85fc4d0b5d84a4ff130ff0b59b344e8f310a257051372536a9d8213a66bcc8311a438234b29d3fa45661ecb32448a8993d859599fc24892be4fec1569192630b0f98ca16ad216b311a8aa3685937237574fe328f1361b6324861649519263214eafd76ff))
(br 121
(k 7 12 0x113226ff13626c899fd0b66afc24a5647da2c4d2ead121858a723e5e4959a2a621e5f197f8ff09da4a8d42e7e8725c4dafe26bb12e4fd1f4391e4d51911e43a35feb323e3a9275146691f4592f3182a3226c6911e51d2e8d11e235194bcbe4ab9)
(br 127
(k 7 12 0x44c49e0a92a8b2b19a42d0313a66cad4ebf13a48ae442c874190b2168f21d22b30d240e5e464f6465f2115319671985925167199c86942c0b675216863e9ec3ebe4b348abc1cd4e5995342c49515a188ad0e32859ec85be485acd5ead2428589b234bf9282891e5fa0c988e61447b579314ac835fd4c12b43a366ab38c87b26d0b11a234de3da9c2549b7c91a2631585a1c4d9163dafe26bb)
(k 8 15 0x28d0623522b92bc11b134b95ead22a86a0e14f92a3626bb19a145868ad2ee2b431214dc0d5e1462750648ae481abc86a2a232b94192b5188d26e06bb24ea18bb418a1cc457d152781ab50f2f0bf1354151595b041d4de4391e22a6d28d7ebb4d8b3166ad037cfc9543aec5dafe2625a23d76951770516653c6f958bb9f89110659aed1e28cfe0a39fd069d2eca35fc55722567f25648a9c5383d8c67f9587f41afc1ec6f5389543aed9a1431274c62b1331a067f28d2113141cc681967392329a89898cb6454b390aec9092189a0659ab49a851cd60e1d4f64b5f21467711354cfaa198e2a59a455f0b)))))))
(br 95
(br 121
(br 102
(k 7 9 0x23529444a091b250973063f051254c94515546ca48593346c95729d11e94844cc4416568ba5d723fc47cb446a17054cadc989491fb31829491039b9ff699287f3f50513f9bc96220e68d18699a6c9aa4a4a8c182913415267f94a844c96926485ce64a4b5394dc1ce6f331365b91b4588883545330f640d869b12e41eaa4689761ade52a5)
(k 8 14 0x992427e91eb107ea84428da9910d36ac6629b0429faa10469b48590a6409536a6e427eac662ff2e412f213f52611917d764649297d63314d8485367e93246892a6c7e9365f58cc5fe17a58a6caaa350b0eb191368591a42c2ba3667250bd2c53625298a83250cb1146d144c5624c51a25d26fd5c844c2d0d4648cc1c3f64a8cae48fa268183398c4f2670398a6c85a268f8485135f206236726d9894583a9c8c8ea0da7eae51a976192110d445554b6725a5552072d61a6c888186874594888a1b3321a6d9c89c9648990a344c6b2495339c93190c2c4c4be30c929290b30c6185f5885b4ce173108d8baaeff9c9133fc388e4492652590c654a9d089a1a85414994d882a6c26b317e846a16428692182a4dfe274a2a0a995c90525290890c14f69b1330ff82c86521cd331b5728d26290c2d4ac1))
(br 93
(br 73
(k 8 14 0x13a66983110f94d9730d17233451ae64e4dc5423446d153a2354628d73070cd2e51a24236cad37131fa4544868731263134d8c122ab112e60a2a9d7a9534a415c929d6689d0ef4653a491824ea8c255f24b8974ebf57317099868994e9022833108ba748f266631521a0f3314ec844ebf5360d2455376922a6093aa37a99a12b1530498a5a608798aa74309314ebf5730b0f927292c54435827ccac2366313a287ca4f0d0a1609f32512b4da4e8993985cc42a73185a4f1522a66c64da0da3e9424ec54494da11a85226469b5621b45f4ecc44eb064226b131827ccad051059584a9447589cc5faff)
(k 8 13 0x11ac114634aa62e51a6d08f66be4a989b54e2a1365723553608af2e44db35f26319a23290d0d5e19b19899ec5797223cb98a90a10247abcb96087b54cb96693a1ea669736921a5ca6c2e62a37a3c579195a52d899ecda08586a6c4e91e3dabe424b4305152ba6c9693af50fab951c2c8aa4220b219587b858486169d419274ac3051a1832529b1585cde064650b2349b22c469318c9ee26ff05c9b5360dab912a4553aaf09d8aa069b3184cabcf64549d0952755e2753612b2d107155c9b42648f2629d5789d4dc844e84e65692a62835cbf6162729d1252070536c8482a26fd22ef904dc95399d845c4d034cc55feb1))
(br 65
(br 78
(k 8 13 0xa1a06a991aa50af3d47eae62a24b394654ab112d24a7ace4b0a320ff47b4c557222a1b45f98abc28f698abd4256624c5478aae5624653926293a5a435179cda44ca724e633211155189dcb5193366626519909212768bccca39c95d4b0b1393f49d93315589314a486ce42173986a4a8cda49ca0695a164ae332152bfc4ed17989157f9ea1de4926485ce499a43195289b2627fa2efd20e8a88acc6167f25d729314a4a4f59980ce6d319df438a9253be1642c94cccfd839212e61a19a7ec1ca6a871525c90a9632267192670727e2da8acc5df0b0b209b3aae4a5b48b90cea54688a964859248aae6828cc36724644e54b0d1473fe9a29653151294e61a49c939df4583cec4a63286ccc4544fe9a5bb484494b2d0da5296315bd85cc95fa19a9cc951999c2eaac3)
(k 7 12 0x42c0ae8585a9490aaa1d4819c9fa1faff0b93187eae48f85937618fd7fa55624843fe3285ce494a3218e728552abc1b47aa4a95a1a4ae0a1469995c93aac5c42a2a264f92e65623cb943415e67379cc2d4ac1095a6616204ff57840d0b9891542e56b923242e2a11596a3282ae48f959fe995b91922a92a564651e4cc41d2ba996e52b71551b60e2731146666c306d40c2c8cbfd4acd))
(br 149
(k 8 14 0x4354a5cc2c2529c8ef90965195283ac350745572232a50454db314d9155c8236529cd552d2731952a4e2e22a0b29398a6c31889465334d939465462651949a944e5153f4c64d9463f41d6633945526b9858b9264a2a427ecc44a68a1cca0a6c9329b1990a95fe9d172414a726dfe26aa126c428753681ce8a3e5fa7550bfc3aae5264550d4148aa1a4860a590f6498f9aaa0b171f24c8b94e4f93692926642ff0b94ec929d682264b982c2d4ac11365389b1f21cea68f52839a9c44e661b53339a94f604c4fe995ca6e1629cf92643d9054651ea57f8369f3150da7ebfc3894a5c93a1cea61b4fd0e3551fb197cc5c36a663fc2d264a4858b98a91594d55411730529a479fe5cc647f8e61f246ae536049a29cd4a670734491a4a4f92e53623c971f255505949338c9cd4a4b5051ff194c9656ecd)
(br 156
(k 8 13 0x9d172a32c449ca726cc618d82668bd1bc4d91fb1931a7a4e6351a9440d4e5894a10b31d0c3688f26c8d90c0d821415291a630a531c2c5891b034ebfca1a16b7085528815e8a7216a5668465253d57a41e52810a1a6286c968e96899c1e528d1ea4291142d2544937217478a9478398c85a32469274652e23485d854659d034da953ac321623c85ae43fe16995b830e3e8b9cc8c8f930e3eff5391116ea1c551742c7fc654a24c9388f24d3385a958228246bfc36a6641d1a93031b354e4d94a20e6094b3349c2c4ba2a3690b40e0e4a51547ec249d0b2069b4654a13c7f20e454da8b119989038aa6d72c34e82d9ecf9127466a681bfc54ed25a6064647b99c2c54c18ea7178c86d40c3dcce16a51331fcc23689245519669fa42d195287e9cc9722a7f4eb0d5e75)
(k 7 12 0x7f2a61cc8ca9686232ff2d30b2de266d4cc254b93f892524f92e4dac31865ebf43bcf53fc99c2d5e1ec633fc47c2d4ac118644d193d4ff2324566299c2c8a8ff8cb0d5e23d292e494a328aa2631a656e25c730ff4de326d0b730e5223c9b9ce333352b342bc8b1cc45c4dfe2bc13315319fe163f486c9c5cc9425c8b1fe9222c7f5cc5489a0e8aca4998fe2bc977ec65869d))))))
(br 125
(br 93
(k 8 13 0x10d40caf21a8cae48cb341628f25caf37847a5ea325c4bacc2cd1e3486d2cccd97a643791e1726da899a8d036c36a266ac50f170b91622cd32f54784548ca5b57484e637a655e1729523c47a645f41c579372e69f150da336c619b634182fa76263d4899eb0d22ab951cfc3d4b9519221ea654c91ab343c2c10d58a1cde3348a9820eb155c8fd1b59a7117266a351e24e4bae44bb35de29e0be9d1230d122b91c67e871827e8a3274798a86d7aa3e161de970a35153a4158225d22b924e516221b44ba4632cd97a4c2f94f8980ca91a7a65ea25ea988324a659a40c8b20625f4544ea6971424a922129a9a549132a0d5e25eef45d0b22e7a91566d4c4559a9324e7a84889966cbd1719a4bd1757d4e628ac0d1eb7)
(br 86
(k 8 14 0x172529bc3bc8552897a5d2245448a5d72930fd45479466265288aac47f86846a46523f43c923155ca1c3f60e17294cfd1f3bc7f8ab0c2441de8ccbd2eb949877ac50b07f49a17071ec3f93b778ef4665e97438599d413b445fa4f1fe7e819190a2146531577a1d869d097528fd2267f1fa468a9c14feb94981943290a8d948ea0699497293829fd86c122a2ce5e25cb38b87f3bcf609d39967390e659c561622f1922eef24254c49ccb0d9cc2d4a4bc8990753139429230d0ae1a47b428691ed23291534b9222766954d0b2462ab95b8a9bf41fcb798a8b110a32110a28aa33c923590950a2aca14918da1a4ec64246aa8c84e9d487564ca3047b3c88da543a8f643a74a33906f4a8950caa316ea142982454b31ed3a0de8ad55192846094a6548ca586af)
(br 72
(k 8 15 0x77c5c908486a6630cb179cc2d1e2350b49a943bd0b4649399aa14794124f2f42d46464a110e49a8d2ebd0a3858a34392f21cc128c97a5d26b907f1558c88cd3cfe93232879792f23c872362e1947f1138697266a1e16b325e3bcf61eb39456162ab2f2724e62f1922eef2aa4355310637c5e730b52abc22b295184d6be4bc46d7e522528cd7ceab33f844a0ea1112a32cd0e11966acc9ca528ca9421e3e184dea34b9154848daa63ac6440cfe8cca4436b21d632127ba924358fe77b06535513a42d4a4a5021953b4a4de4a481a750e0ca7d0b63dd0ceb3957b0c618c3145454d261ca4ca86903479155c829632296532d1292ec548c972fdaa90b1ec5c94c52a0c41d312beb5bd65e1d44bd5fa292f7a9bea63dc0c52a1a294cac39c84ca5c8303ad4e321263ad4d179c9942662a167538ca3c3a9ea8a9154cae59ab7)
(br 156
(br 87
(k 7 11 0x20659cbc779fb17117399670b1172ce16a50a61ee06b71153f52a50cb09f53ac31178c921434b354d1785877c2c859de870959894b175884bc7ad4cb18da5240d729519a1651e2828533492a55b842cef9b902950daa2a42a50ef42ec296a758683)
(k 8 13 0x2168ba4e9da3c8584c8ff0b7aacc22a529628f8587ec5c8c91a779fa971273aa169d9fd2645d411df2f23e8d2c4498738b9df0b43ae44557220c47ebe9789ac6d154668e7559893ca53b0fd599d52e4ec8acc440cef3a93f3bcceb943b0c52842d2724a1d620de14b0b1178aac50e835c89d234a561a8c2ce1642ca34983fc2c1fd3a4687f3aa4d722164bacc468dea3618a322e9389098c51c5e168f52b043047aa5c85c552630d4a0ea42d193fa7442d194e9729308f8ca95664443290a52c64779fa24cff15588990ef419273314a599114651541a3c8a92a4b8f5107154cae56ecd))
(br 65
(k 8 13 0x22aa5085a1cb78a9fab930c3d90e4654a3d56242c519032171547a1d721fa973bc4a5151d5667f61a7445d0b25ca35287f0fe7ea5d86c116225c589194e9fd860928ca94990a5266221033fa662a133538ca3c1fd324bae56ecd021a1b5730b4ed0f155882e4b4b0d2a0b936a556252c542e4c34a82768bae4da9558bf55e216f51497aac43f5621de85a32491de8c9fab143abc22b0b479175891923428e2b0b3f50e09e8aa3c971664ba2a7f49ae421c2aabc8abbed21631146458c54fe45511a28790ab1913149d3b3f888a328acfd0eb97eb0d3a2e4172b7828c37ec6c30d3a2dcaf5294958893a76b75cc541254a58849acc3fb0cb14e8b713a4b92f59a4d7319669291471708aa757252a4c3f966578ef49d2952b0d8355)
(k 6 9 0x4ba94b910e3faccb70fd1cd0e4b85362ab922ab33fb0c21d17479865c831a068f2e43f88f2e516995b83fa749759b34284993f85ca644ce16a54787eb0d2ec1))))))
(br 130
(br 102
(br 121
(k 7 12 0x1310ff110999b8b32664cade527f844a6cb4a64975cc944dd62598b91455a4fd44ac4a52cd1e20e2d33144ac450accfe3fc49916b914a5c9bd6e3f494a94266564ad1e94adc102bda2acc0fa46ade8a999317eae52f1f)
(br 93
(k 7 12 0x2c4851828d126a110a39a642dcefa292e0b9516626f20c974c8932328f11724ddf455092423d4223c8aa6d625b8779824bcf7431727791e7fcad325b1114c4f212646a847fac692136b11267fa863212481153579de733fc3daa64c51a495318186f49a3d326d049a869211ab11fea18c8931364ba3572fd)
(k 8 12 0x8f25c859bd5e40c630e64c6068d42d6e991195b919579664ba945990b3fc8ca16af0b492632b352877a328f15e872d25c8b98cc2c0feb38cbfd6246c495192c9121df2946492a51de8aa644550745a0659ae56e126b909391230abd86a122a8d87f9b4659286d19632b124a9885b1dec11de499489992632a5aaa0c3693256477ca54a0ff0c149cdccea1126975e8970fe33a844a5533f8fd4baf48ca948d5986d3f4831064c88f3ccc445507491668d8830f679479ff19589154c4832643051a25e8741a6c49a5d721fe3f8e6294cf4b1328394a5996c53899ae5364c9e42e5360ff1511e5ccc5324a4939254a831335292f235322648d5ca5d6f2b)))
(br 96
(br 92
(k 6 8 0x794d8389bc9749ab4216734794642c8ba4e85a3d0625ef330c4998647de72713b43bbd2ea507319cbb4385299cbb4784ae96ad3f8bb0fd8fbcd2e8d)
(k 8 13 0x9b61ab4619261fe9310ac3568799febd1e641b0d4230c56bfd1a0af998933ce423bc959e71fa29cc30d2e57c6c0c636c2e8e2c30b24e568f5280daa17fa4c285e613c7fa0e773bd5ac33cd6425c837a8a77f8ff242f51ff591fef35e85152153bcd868910bac92e59885d655e3d442ce64b946a541849a943daa697bd4ff1361cc812163692e8f5294b49c8d7fcc65623c47cc47791ef525e50cef8b8939b52185abca98a1939361668f46bfd7647d0d10d1371f9087325e62a512726c7f23642ff79a642b65e15a5dcbd262b5e625ebb57943093c0cea1255a20cad4ae768715a9592b97a4c5389b49d2ef3528bd2bc49ab4a507f3087f93a847995a599768d7f88d1dea51261d4714387f3bd064283390a39a1c7f46ab45094a5391f4bbcd8729))
(br 93
(k 8 13 0x3bdea1b55e9908f98842e62992c55e08f85a64b17a972791de478ef0a1368f24cc34264da1646924d0a8f9893112e2cd1a08d4ccc56e8f0974c962ef7a8b31ec4366259c2c21442ce66d98ac440d2e40c3dd0e62b757810e9b2dd5a4686310e8d2dc509622dd325f4285ba844d93b5bac4799423ccb626cde990f3929033cd328d36cc40c7194284ca1c26e99439b51ab37fc8442e6223e5e16e5888f4ccc5de1e4214f221632b111950e4e1cc36a3e62a2a655e42cef146935c86d7fc548c93b778b1578690a9cae624ad3759c65fe2544b9f44a8fab123572fd)
(k 8 12 0x1eabd1628a84baf5fab930c14a7a9bc529ea8ba164ae7687588fd5ca0c3bd4a61854c43cbcef94a94378f2c30ef378b10dec317a2774906b3158a1cf2b98a8839a53113b83a36c325610e37cc60e2626f10e798a92eb97eab41e572184795081bdff534bc369373c86d37c2d320859be326d529fa184fd1f498a2a850f225e427e9198aa548a9fab90f25c9fa0db150dafd4a87fa631942ac416f294650aa510b4a9720da956187d1b5625287d254b9142c30b93eac5fb55418a51fe9898669186214f64b9e428cc33491925242d72b70a9d0e32284d2c3308859cca1a06b709522e6e8d9fec33cc5442cf25c84c50720d0a6920e2a7434ee2a7961bf55aaf))))
(br 140
(br 75
(k 8 15 0xb30b3668915cccc17b33669ec93891275727e8b3668a514aaf2e45297a59972cd99866ca42bcf69d2e6271717a5da2612224f0d42ab54a24448c545691afd2722b65e3f9fa9d5c8a11424e88baa66548acc59942bb1fa92a2ab966a4c08fa9c9d2215a254a51fa7541842cc44295a48d666753579535c82469e2455f1b2e62622f33052a0caa9d66644c4786559ccd2329126099246622655e59d4c9399895245fb1b04ccca9348ae59ab70bd244a59389d89893a74fd5cbcc2cc7f669fa0b396a7450b34fd1fb5514227566334998fe9d2befdaac6d0614a19ca25e8cd3ac6e724cc1426f2a71f8db344a5534a896ca54a3aabd222b296cbc96c7de6c3)
(br 65
(br 102
(k 8 11 0x58a3caf169246862e666871153f87f5c9761228729eb19fd66930a593a56266665a5330b383a46522a715155a9ccd2b2cd722cc59a443bebe2bea659bf636b70af59891124598b72bd4b339487f22a99abd3a294b32be36c31621fd66284a5578245deb7186509621254aaf8d85885f4fd76870a7a4c3ab0d667f16610a511ed6252abd3a27f551ac256aa8acc458acd730b10b8a9f22730b4ad662dca512652acd2213a4954d52d54a109d2969a92a72b304cc55622656e2755e284b15992516c5ba44599254b43b48af2c459a85faff)
(br 87
(k 8 12 0x1fe6522e42d175c9fe1fe5c9b49d98a54859fe18e2e852667e95a1fe18c90c5e62a12450a20e98c6c50cc68bae4289f2a1bfd0b216839f2144ff0a28f22ab998d4d2ab70b19ca2a4e51548890adc2429c924c70b273174289c90b0b4e858c351724248ade4e22f39454a6917488588a28bce53b690429468e8dc85fea50fd4287f881989452a214429ec4568642acd2248410b43869fe94a454a0c759153a19ecac8aa9894499a4206393a964948a942448acc54fa18a54c65a2154bacacd3ac3)
(k 8 12 0x2c421562a514a858a543ae44d821e2b3158966272872429ca3c4565e8b9550b258ce61679acd4a1229322a26c9c9fa879880b28fa3c854ab114a488feb37f88a8ff59a4c26c9e14a8acc4be454fd7fa1c296728a8b325e7fa17150e2a5588fd79a3d720ad2e65e4f0722a9315885f5ccfc85bbc3a85c9462a22b2f286ff1155cd3c4850a496722e62b37599fd869d09d4390d5b8930be870216a65f23d22b79390b24c071488db15978f92ce2e29f1585a1d72122992427eac4256423e4b37e9212c73f122b385a1c25443909314adfa2b47ca62852551548addfebb)))
(br 80
(br 102
(k 7 11 0x3fcfd4dc45cff47933439641cd1e454fe33af44290e54cff3facc41d0b4dcff438167373fcfe47c94fd5e83990b291668761a445891e21658abcc62bc8f1134cbfcf64c4266a7153781b65ea9c5526bb)
(k 8 13 0x43986ad1275e88761a44799624c55a17a8f29cb32628aa1dfe08aa1d5b314d841d1593af52220ef311598ab4911e6a761a741372ce86991327f8a9fa037bfcc725090a2b4346caca876331a148b896a2a7e9634298ea6b7087147298a82ce866342b0d222a6b71214288b9ec8748a944e87ecc50aac87eacc1849194c5686c356abc24eb78a885c5423d0ab7988428a997c8f9395f4a626b74889893624c6d34c5459a2a0b742a6662455361b4d32112a3a90a1d4f357c9b988f934bf4369260857ebe47b1317e9b56e917f836c5422e7f86f85cc50b2108585845533137fa2eb12868989522a0a24c8c72198a1491a9add5ebb))
(k 8 14 0xc32e52d09aab6625994b211867f972fd24e7f9865b9133fd665ca44988aacc5fe165212168b9ff392447f94e4cc5b47bcd4a3cc3fc4c3cd4a1333948bfd661393a889a6f4b79acc87059a467279a9d86166913cc45d2279bf44c447aceaa2ce4a13347bcd4b395ca74778fd47879c1e4e3e5312ce260de871fa8f5c921244fd14e479b4256427e844cf324dfa9536cc426d6e5391ef927212325909fa10e915389d24b2122efd47acdfebb25648853a454a23c7f13622eff5391e675887ca4d7229483a6a2e48f30c734d68e1fa9baa9d44955536a62264aabf5f252cac4a536538a5328aa9f252a9dfe5ca456e27423cff2da944e9d44381865bafa0f294dc9d11736abeff539294dcff2aa9ad7cfe915984d94e6f1265bbbc29df2ff093256fd7c8da8f2cd76cd))))
(br 80
(br 155
(br 87
(k 7 9 0xef1224491530496a45f30b0ef1ee763190b3bcfd4383dcec8598d76b10fe544da3c88abfc92a2b0b60915568ff24a66a5a07da89b62b0b5da6420e8a983274188545494c9d220474189143acc455063e5226385841c2c2772792c1c3a87cab49143a531528a90a2a4854556c45dec3)
(k 8 12 0x25f1594ab44d83ccf33141d1543ac47990e1e6895a5154d8fd45444a2b2122b2948af4225158f8f35392e223070adb4a9294c55dec309da16933cc42d2f49c54974d825e629fa2a6f89921046bce427ecc449c541a5154ca9dfebb1e6115949fd2615a8742cf3133314d8f329c8fa1c9592b4985e933158584997b35799fe261d4f32ec40d1e15b153f89120747166ad43af44d50da59762527cab62a937f83be771142cf312e9592179a644bcff3cd3620f3b77ca40da9b42c4468aef9d945455fef95291f1bc3fc6f31848a426379a9c97094a74516225756bbd86c110e7fa164a4ce10b92a221fc9921e2ab10fe42d0eb310e77b0d0621cb310ec31fa8aaf43fd66455075e8ef61ca5223bc3f52f3be2a9342cff5d9130fe1fe0e1667f85c944c626fd09b4785ea3e6617a59c94fe7ec45e6cd))
(k 8 14 0x294c31869d2bc5262e85b34989365295e66964254859893a5996e5282deab073bd8611e3fac43facd9a2548545488a944ea362de5307186529f3251293e52a1f4cd8a94b5557a0ca0941b4881a0e8ba160ef4eb0cb72f4f325ac88db0ca998652abdf2061c9e2aef1262f6765b88da07555848561c1d1394a44938b12de260df1347d0726a42a4a894a5865283fa7488a3c1fd672966bcc479de4a56e455253bc8a87791eb742cc53627eb70991e4fa489be261e52908f2da659a107859e4f90ef8b846c8f989b616991113c9f222a4a9e490a15322428594add5ebb))
(k 8 13 0x19abd2dc44cfa274b9988bd59a3ec30fd3e62e598779fa9311a939de13a93234f97ec5d7244c89d15335bcac4c94a3bcfd1ed5e26ca9c9cfd0fe7ea4d722e4a51728da2a88b356e2e4a53d5112363fc549a96e274b97ec1d8683066be57a2bcf62ccb9438469fab32e5261331b23c4cae4998b354e2a2ce0e4a626cd5b857c0c93c5428b2949e071f172949292e5159d92781840cdf5f51e370744d86910b95196681a265e9133d85ca56a32cc20f2f93c0c3da7713438cd2cc468cd779fa9d09d235fab94987aa630344c570f51ea57c84914cc6ca98af3d6068f5baec4d89908d59a762647cb7226b36189491eb7222204b723626b3668c32dd4af3))))))))
(br 120
(br 127
(br 87
(br 91
(k 8 13 0x4547d8ee40d1e7b08ed0cba358f20913bc4e0e9913e8e92223a7f24b4518691226fd3da843c899249fa30d1348a243e4894cb349088926e261ed0e4c4fb26c649ac894c8891ec61a2618c83b1a7d428510620c59428832267b3c864a141edfa794d83ca32486b2216527b3e5421f2871fc839f2794c8831063cbe4418f27b48ab43ee260d29112357a18a99faad2eca240c4f9231304f9231589bec48aac485f683448a9922145fa830a13f9231383814636830911fe3f031fa3f8ab48c4df295)
(br 97
(k 8 11 0xcd42c4159a7f032a7cfe8509b9fc60c9c55ceb0b07982bf53ead0ea09f3a96d218588516c93d15213188c99440ab4839f4850f9428f6609d5faa128a9a85d8a87b0de3dca43d9667c89bbe62a635686b1fc81a368c8649dd37899138398d0a44c838ee7b224ea91125204b2495924d5254489ccd435c9485a26ae0ea318f72f22a92c4d224548ccd493c96425441e62a752272509f44828cdd66cd3f883afc1fcb228e591e4c942c4dfa9d)
(br 100
(k 8 13 0x22a9d20a414b38d86b166878e94b8ad0c8292113a429fc4e87f4853248522438a84953a5b244a99fe0e265252aa92a44439032e90a7f44c9c919271674c6a71b25e82c8c1ee430325e55e0a5fd0e4a3e54320b232467cc0e3e1f49d13a42c84338ee53a46269b048cc4ea1233d27721428bf13148c4c9dc862b0b07c8a367137432cd5a40c8aafd3a17f431f30327b2309143ace3e2fd05838a19371ad3e1f481102a722a919d536ad286429453ea4459c4dcc63bd0d1f8a91f112918f74392a7626fd)
(br 85
(k 8 13 0x41c48e3e8389f3ed072acd44c8b94192144d2227ea38fd5c933134fc541fb13133234fc1420e3f9ecc15083f8aa3ea7d32cd2167e847937571fd7222a7ec2cf90fd9193d52c85cfc7ed1e269f0f960c7542514a69fc4052383a4e5b113ab91593a0f0b4c9271f293cf449606871363e9073d91313489d41dcf68391f11f1550e50cee8941c66a43239a8909225d0773c84f1dc9f44bf44f91d3ba662a48c7b0b28fa1c89c1cb1a864860727055448f67792a747ca162e499465153e4898e8a1a473526c448931d17524a7231be448e7241cf91f26324c2cea3e48912447c6b10cce3ec8d3e23a5113e4da264224685c1c8921642d0e42e0ef94885cc745cc544e4b98589cc8d3f071271de3a4fa2444d1f4388fc8c8fc4eae55d3f83be5fa95)
(br 79
(k 8 14 0x13752c49d35466971b26e7b08583b043f60e4487f7d9530fd83d8e1683035a644f41fe0f35a9c1483aaea398e3648442b349f8659ba1e16b30fd928fd8f91926c9e84326c9ebf52a1fb1f669d415a508ca397e8aa8715a508f94a51f2852a6312a93936225fb053383ba450720f2726c48a430b19a8289cd5ca9d163efd3e85c9d49d24f2126a93a449282da1c794866a1325ccd60b5780c8c216aea38592d8de7da964c4a5ca66e15191d5c5d942a88bba5cdd36254a14c4b30949331598967470b64c5224fd4b3fc1c2652a215155088559cde320868504323a5b4aa644c4867528f2109fa8323ab859943579bc56162829ea7e164c1a3dcc4fd41abc8c2b4568fb1525485439635648a9f4ea172bb02e62b495663f6382cddfb13)
(br 133
(k 7 11 0x9f9671947455e322263a951f24767e4651da9907232f931848be60659d540eb3d3347f0759e8893e52a47d1b6696ce647cabc8c91a0f1b49cc659cd49a92b210913197e1768ed5c0ee432ce9a9189a4315)
(k 8 15 0x1032cd230e63b8de16d212bd4c4064681cbc908a99cd132da2a6083ec8545919671d3e47b28689907a981a642511163b90e4610b1348c3a96c917c8f6274652156644c2192145c8c28d4c439222d97ef912254eae29e427b08589a42b32ac648e9f247d4b1666f2fea64dc1ec773a977572d87b54c8da96f948880c4d230ef2f1229ca8f5390880c8c3d8a74dd7648d4c45686406472f0b646491c1d761f522f92964c515ab92114f4b0914389d254ef5791a371d9a8ad244918a2c8e0f2f22a60c764e6326e4bc5722b1d1ee42153449137c9d4952da6c3785b15c839be360958acdd2741df64dc7cc7d0731915025b35828ac747b1824762a63a188a9ecf91f23daec15cf9238b91ec9e972f954cdf474047c8ea928a8be52a50c1dcfb518ac76260de9b9ec89a3e439139bbe6067f)))))))
(br 93
(br 91
(k 8 15 0x8740c83bcc9f1f29b11e1139fa36cd5383c9d4f945536910f9819e622b4b4fc246a69fa9731898bd4a4f320e7cb3479a453e0c2488a8a3669236f936889a3690c94f3314da5446e0e4a5058986d9290511949506cd27a9d9159b9250db1d9f91eaa4ec79cfc5b20cd6206f94551e0ea3691c79a063ce7e5b0aa47854e3289d64933a9210b69b4a9e409b36a55458985b4de06145e68d2a681a0e62484b991da9cbd13227150da9099a24c8348c6df69913f132553ed0e0aa99419073e51a21c7f11598c84f21e43ccc423292be4ca5907945906fb48ab43686d908731061fc913a97c39926419b63620c1e66936a4c8d9574fe321ec6d90d64f220c8d0da9b13f9886d8d8f3899a4cea1)
(br 83
(k 8 16 0x2443f87f18d0b3f47548b340d23ccc4f98992106933bf6463f50779a54908ac965fa488f29d0871e4cd488910872fd3a2a89da5a371912a40d7f0b1b92346c799422566259c644aa6ede24612b3189967190de4550e6692b0b9f94b46c4a9cc3c8ea6692b132a283982f30cd256a3033fa648ca2a42c48d0e66c66d2a284c9b44d59a711424a9a49aa16799091923289a375912b48d0f6f0694592a41502677e8f93cc819e7690f3989667ccf44d531348f33c92a1671966d4cfebd21642d2242cfd216995e848c951542c95a4afd4e81fe629b09b98c2d2ac92168d91b7c899494265430728a19e4af912a8295319e4b318992524a82cc4f98190344ca5c1de62446d145010a280cfc13a871e47ea5505989436f0d26699e462433f1229ac6c92c4d0505153f92a64aa8710e82b35668d)
(br 67
(k 8 13 0x36a3498a543045585882a4a6d09fcd522ab91d1e62cc4e8a5546acc9a9367e967a58912343e51b5111a3e9e4c1ab819df260a3433a547e9f4c642cfd2343f4fa469643f9152563248c7b305fb4b182aba6e2627e60994154b2122559aa35662e43ed5d314fc8ca624666e7b2cc9a8b1a96958cc1c25298c4d1ac179a7c3062648a424d85911d32a2c7c92a6711a2648dab954909e43ca7e8a9154fd4b3ccaa918c82acfc8ca3b57245210b93eeae1fd212467f158584999c5c9f246a2cc17eab491a268a84ca6f190ba4cc5696233359f90b3cc494bb2340c8a89b92c4eae1331d2724cc644c93715137253682b69679c650b0fb32a4a3dcd52232498c94989194c647351f6238fb9a9371590883a325912a9aa4a1462ab924a8ab25fa9d)
(br 79
(k 8 12 0x3048588b7e8c13fc4c3e8feb31820b9a69fd1942c9893182bf6260f949c6cf30cd4164a48498a54cd8cc8c9491913afd9884dcc57e22aa2a0a7d2844a9373191c4eae670f224491a26b93a8991fab93e84abcd1326282a4c415fa7d07d5c8949e7314a87d20acd5099cf60ab134141f4aa1fe7ecd19a9d5989aa167ea8482a26bd22682a344151a9b13a44d0546ae47ea3a3f62685b35833719a3e87d12a668fa7912a3e9844a8fab9ab8cd25481101918f39f866ca50509534bccce8d2d91b19aa594b8dc8c9a8938ac2c24cf33c92589875669594ac65224ad1b3ec8aa334b20ab30932c8599b898c66971325292a32f33f89a935a5c6c928bd0d25cc1663130ea1f59a2f52a82c8dfb07)
(k 7 12 0x1032cc4e97a06d46a3a859bc3c903669ed3222a793044552590a75262cc609154e866a756763133032bcdc20b2b1193493d486167caf5421fa95a4d3a670c128a7ec1d423047ec547ec1d3a1fa9d6486093b3710645c1d32bf)))))
(br 96
(br 129
(k 6 9 0x8729cf323a4c60a23a33a6c5f94e4155727929b449c9baaa628e85063e98aacad8289b0bf11a873a89d234ceab2b64b572620ea4695b31828a711f4388953aae4afd)
(k 8 14 0x3351353d145153e8d0f31e6758e8fb52e2a49515899fc928758ea2a0b98aa7ca789bf4568f348d4e5f84f98665032a1d4f4b13f052fc92515250eb1d414da22aaca1c4f94ecd15a539234fc1449afdfa3f45687ecd55645450c76968708d5592b2566d3f54f0510a4754223b2b55afce614356a5679c1449b3495aa66185095a9330e864752f335057991c12b22a3aa1499e63ccc3538f34fd2c52cc33cd3efb2168e88d0e610d9b1da19056194b23acd415e6ab3fc9c66a0a11fac926fd4f9051268b2d25b102448ad27e754989345bf54e4d44fc54538fb499872f13255898d453e2ac55a7e4b130c327e5229c9f2a861a9c509669f3489f13e8d282ad5cc14ff1b))
(br 102
(k 8 13 0x4dd078c9fa9f07f0f343bf53eb92cc44c4fc657aa707f798f34063a09548d0e32242f3404799331d89adc5b98628628cfcb927eb7448a72acb70fb5c89f5b956833ce0e29c4993e27d726187dc751f5ba2420a9f5c90153c8c4c94e54c35973233cd3e54c92a0a4fbcd6e285870745c9c1866d2aef95596641c838bd415077eae41d5224e84498c930639aa329111249bf57226a913f48cbe57a674f87cbf4215fa3e46d22522284558ea9139b0c5e95624d162ad22b35387ca548911d4c9cc8e841a24b39089f7ea2c42eaa29e4a20d1229c738389514e4ad55357c966915bc6c9288f10b61afd42598939fc3fa168744c43966254877cc7c3b90e938b33fc9556252494b20fd5091ac333cac559331d11349586915384fd4e59c744591d7c89159c7c11b292ad224a8894cc956f03)
(br 129
(k 7 10 0x915390e5fc7c3fc4c2feaa17e1dd2755b252b1d0bf95a269c82ad2a43855c7d7f5598bf459931b28bd0872ae62c94ac844bd135c95612f44e623f646b90fe8faad0e24248b244de4289b0c544fd89a42ab53836a42938ab7ecc57f25)
(k 8 12 0x2e4c307ec4e6e2327ec4e0e9f15a1fcfd23572870c943a9c11a85aad0e25685a1c475564750e61d2c6192555c854e18c7720f2b17a49d4c8ac743190795b0d7e2429f0fd4fab4489fa4f92a1b491126fd43ae45ea9c4c97a4392648498bf53e4550761afd1650cf32168a95324af383ab43cd0b98a0e50d31126a1a462abd14b4f883a2b4b20ea622a63a1828c5526b924a1751d22d25448fb8ab0cff2715a2548a9fc7741c675c966558839127f22a44a0ec3244899212542fc4c388793eb0cceab09548af425513224fe3b892c4c5ea560e2543fa4e5c54d8c8959a9d448d2abd33ae449492aae26b34f82db0c4664aab156568ab92b242055648532648ab489ac39922455252629abf5211cc8a9152bf25989fd867917a24e9108a7355a554f1b))))))
(br 131
(br 87
(br 91
(k 8 12 0x3f913a2a64a284c9fd45aca845644368a4064b2f8198689a4489a8a21d2207ba2d649f22618d0e9150a1406f3fc4cbb1d532cd10628a82d64f21fd0a514852064c626754b8194fe49d29a2d654222a7f25f454c84c8bb2f29661a068703f9be6250c4d22ad0308ba9cd6451418288c7530d650c4ca0c0cfe4ec4c63693c2c1aca2319593ad4ca0c0c568ea5dc4dfa42d55284fb0c7530ea57555566525052f93c0c5d92d50c4d2295)
(br 133
(br 97
(k 7 10 0x3353ea10593aa2a3266a9d0ad4f9594149ab354227e3366a874ed5c4155a17e66cd52d20a2fcea42cc542214bf27e9a9352ca1d3afd15a18c9aa1d3a4490aa313b9789da766a4fd2f0fb3b8a88718d0a1dd13224ea91)
(k 8 14 0x5b2453f1dc569235302dc14ef230918a8bb2465a2466313202a314689a0ab31764888541448c56f21138acdd2d1773112b39177352d849ea7552468da4f3525e8997f153a98c0f73b4e83e90b3b226754892322a96c4c519664c52d899bc5fa264b5311233acd60a634cb24245462462a1929982899668bf27264a8c41b3444d93154e8bf2aacd44c8a9faaaa841599aa735745527318ee99244ea54c19b39ab9397e9d42ab277ea0c28eb289a452aab26a8a88a9f60a2c68dd641a51f48dfb059890513554e0a630fdac94f58d5382a0c2b49aa56a260a8e4e46d274c5391572d92724f314e5fb230fe4e45cab3317ea0c55e6a82acc96885988659c81f5562dd5e6aa36689787d2864f1506f8a82d9153a9bcab9f854e2a592164f3124eab8ab9fcb6269f))
(br 126
(k 8 11 0x4951f49c8285064b134150f231424899a284913a851ced130f2a3a7247d3b44d93531ed3a2b2914e449e7248d13a3d0448e7255522f94aaac51850c943e6ae9fcc626141318ab5199a5654182c6c9397f989713f9252c731a3c4ea649c2ac7598a4e951453ea5a25a6b2eeae93c4c254d6255763ab344c52d51d120fabb5c92d64c16469f15a489052fc4397f475082048551ab49fa4e91a761947510e85a3a8451e2691358ad214438ea9153854e4ea3a4632676a32fc2466b64931a3c4d3ac3)
(br 140
(k 7 10 0x2ec488fe7b0fe2b4955dbe40f67f0de91899472f0a3244c655ca312abb28a03231134e92344cea255f2ab0a366a5e33425546671223f93551d66a61d4852544ab3466c064624a45525488b34c54747246bb2fe4065e0cf154968e7f89a7c3290a3a8a710242a8d3a564a3568328ea42d64276433594f2f14e46d3fa3c4d22c3)
(k 8 13 0x40d1b15a5da0313132c90d27c83d993032031397a1c206899d5324e9f2ab1538d91b16c6f1151ee6296d2d371423eaac2650598a4a46e53534be269f064c569621c9f0c98ab0eae5144e9392ed2a27e0a2ec5da7d9b57176809561aca7a8abb4f84e90b3112251d3d934b91848a827caac2cf1f98a7c53b0e3627d2f192518a34fc6c1ec64be5573b3fcd40aaa7918c9206918c6a7226819fe5e1394e9227f032539a9a74ff415583fc4c3589aa82638f855a8d133fd4c978914d5452ac8d3e27ca7214ad2743594e5696c35a2643a4456c8628c91358915398d8727)))))
(br 102
(br 91
(k 8 13 0x9724e999334b93f25b33107273fa7c808ea25c89869939fd3e8909dc9505809e63a8751067f558f31d479a5c52d33829fd3e8d0bb4f87f1d55621479994754b93147c3ac648ca4b013c8a713e65458ab06f989661be3ea7226618c659a7e360b35395547cb33cd3e6513e53a165a91103244bb53835a523acccf344c8990b3ce4e7f2ed3e95035c4c92bcc419e63ce268b9f842d533fa0d1312e4fc793ecfef39383a8f32786b1d53e9711909ebfa894723292d54f39f8913cc2d8d69f969fc3cc919689f5fa2e660e64193f330ea918d879cb4aaca525819134644a92ca8a7e4592f41da4b38a7256628d3ed7699)
(br 79
(br 147
(k 7 11 0x15326b232e4858852448953b0c2857e264a15e898ccd1f5c8b9488415725ed4c5c94f237ea2c25abd7982ab0c4d4ab23ad8f32547d2623eae4609654d4aabd25ebf9985e972f38fa5c17b358585b2e4ab30483a9882a6b0b10b41af4ab9988ca52bd25e85ae4415292caae26284ac9328083ea660abd799fc989331fcfa20a4ac8c91cd4d62aa98cd6161565f889195835326a9cc2e3ea3)
(br 63
(k 6 10 0x11f1257987b4bc8c97a3f5835342cf399d3c8592f42e662ede6871e64c52d51925151af9e6a3cc52da59012a27d07d98a5b0b1423ecbe662a679d15654b51915679c967f13)
(k 8 14 0xbb1871b122458494a7cd666b913599acd2e46d3310ef31250fb35a787d0614a8fb312cd0f2325e0cf4555d4b9194b25a94d5c9179c4d760d632b04415353eaec44cc64386982acd468d0899871b4b89ac8d76246bb1871b2d8899662cca761c6c89aed2224a9a8b32fd0a49535215863aa5caaa4a9aaee660614e91b251224699441a269517e59a1547191862aa4c66ac34893516c308f2164f34d4b7331559ca5a53e6a915d842a373120a4a90b2d040d54ca42ce4ab87d22586a7cd5470b0b992955988c39a85c8aa44d5330cbf9f8b92a6bf3c9594d45cc95833322615d871b4b85eccd232468717e1f5725ec4c51e7e142bd99b0d160898f99c4588120a8960ccc2566217e6b1b5191b4cc4144a9d6631326b0b06b1951a4a9424d5393ec8d76fd)))
(k 8 14 0x495e6b9135978a348d0e79aec7e8899fcf61669ac6428d338ccbc7ea4f234383fc9de6bd1473baa654c46bce7e1fa7cc6d3f3788c83a9233b7e83e95c7193d4c4a8eaf9091598a9c9c9595a363e2023aa8f33203131667ccac999139fa4f53092c4e7e54e4ef33faac08c97ceb3f5582b9bd66c3103918a385898c8c96a7f0b5d88c8f97e90193c8c18cfe21c7f5d88521d470b5e84968f1312a4891b1b1234b8ff2724f035590308526a8923450a62918da066f12e2032781cbc2352e4c5553a83f6be37a1485a248d3383a90e4f1558da066f48cfd86a70bb1195d9ee5e20d3328c9aa26bb858929fc92aede621c54cc641a6651c2cf35e851a74859fa79a8586083a9842e569912b9aa4a9d999fc1fe53030fa4092b4a92b41a8d56bf)))
(br 97
(br 81
(k 8 14 0x234244c940dfa469bc46cbc4390a20b314691348c98cac2454298c6c489059886550d3cde40e5ea715a3e90a48c48902448faab85840882cc4f2ad2148289d559f5fa13b35214e221c92aad0546842a6afb26a1a50b0d0792055a4690b310793e482a6ab97e91a859f63646c710fa4950598a3421663192aa234fb0bab87d1c42253a5690546929455053e90c3051a5e8891c47d4ecd43e8715ea164e9f04166619c6393a7d7224e339f4815e9270794f9931511240c949da661f48106333a264f354e83e8e2bd3250abf)
(k 8 14 0x1052066f4fd2f046cfc3a8cb2711b33048d0e5e99475899274ce0afd45a7c40e269783c96c92a44455254d4f2fd26608096e4f339785cbf6268b4f93b4cc369fb2b06d9384c68f1349dfa10e4d4eab999a2c5594e439257ec0d7e9d2669387dcfc2cd0b338c9192dd2740c9309d5c96f330b729d222dc93a9e8a26ab92dc8ca866679978fd1fb0349c5724c97947584854fccc29c5ba84be284de15c3a97a9328245525a390b334f9e45c94e509013ce321313aa9c9dae501166c92669f7e8a15b93e26324fd20264d3c3ccc953a672f2ae1425b514939395315749c6dfa1fa7d2f47e96e850fd5ca36669f828fd0aa40a9c266fd3eae44d471939338c82e6673144d277ea744fc4c64a792156e4cc7ccac8991346667477ea857e97))
(br 92
(br 95
(k 7 12 0x7d08326642e4e753fa649f01fb133d90e3ccc52a45419c8b7ec4cfabb0ca3683f62693a5493882c4dfa7d4fa5c25e932acbba2693a7cfa0f2c910664aac89a4e9f036a666251c308db319689ccc4f30b4aa8c998fe5a5332067f978a32667f29651864a027f99cbd26465e621c98a4c1d50e1153acc527331324990ebb13249a8e1642c85ccc85a8c8aa4afd0fb1315342e667e93151c9d3e9d)
(br 79
(br 81
(k 7 10 0x1e4a299419e3e17449e0a3295c5e8ba7f3cab447d1b49cca1e443932658a8872664a9d10b8aa0a48d3123e91d3e6a24693a37350fd156439fe8e97c547e88b3fc16ee7d07f8f9639882e9dc791fc7e9f62626afb1f450535496a685c7e4e95)
(br 93
(k 7 10 0x1050a2bccf21f60a5f0f33c92a42c3ebf60b631250f233c8d1a4ccf320b233e8414fa4ac8cb311a858958cbce62871233ccf22972323292bcd0e25a7ec8cf34ad3c07585c55254e9450cb05126339053ce621dd67254688d464b0c2cfd3cd2a20a8d0b0cdc798ac2c8a891d9c8b82bf4fb13)
(k 8 12 0x24e9544c9989125f333f6268b10e4ce9e0ac9d617330f24ad4e4e10e5e9413a9331515f1674ba3c96267f089a340e243d14eb27032c8d0e82bf51624f2f29e42c85ccc9bd4e4f050b399a1c2b4b65582cab66223567133fb04799233cc0fe7d1e68da2935acccd0e21c99a474f25ea9a4679c9d2a0ff4f2c6a7adc98923a7bf496a831b0571fc930ae3f9265947ea64b4b8cd64626333153a0a8b1f79c9e0a41493c541fd3a1e51b251254151a0fd1fcf259569273cd2b3111ab304aa2b513f899c151593915133b3917057e9f62697)))
(k 8 13 0x1e71f048acd339d9e7351350fe3063f3b438228cb3b11f22d7d2628e95c543787d8f91556a3232499e62be931252caacfe235192361273b51e7efd37c4c235e61fa4690ea7a7693c7d56951e6648ab12b3b3f92315a933cc54e3e0c93cd4cfeab938568fac915a930c9a9864d4e3eab7e86f054e4f2b558ad499e659c7c16556599fd1b0508d49de64987b24cfe44c9326a873ced224c8ca6a8799903514379e7511e7191261165724de7275689597b351bc3c8ad60a4d472f15a58c15abda2ccc21e4b03978b324a8d262ad8983cab459a360a0dead3cc79bec8185b79c7d2ab7)))
(br 137
(br 62
(k 8 14 0x17c415155697b2f1bc559545d97a28a99799533e4569772f24ef3499154148aa0b413e5567f0ab132b32b68a28aad82a344fd5f4984c55a4a9bd56fd22a599564cd1b22a828d2b3105598794155a8d022e53450793fc151556842843799fd7b2722a3260a5993355bf52e10b98c143f68e97a171522a42893293e44a6a691a16b312e558f285af546264f303ca668a2660a8d0649332d8284c9662b0b1422c992fd5da7c4f8a2a4cf312b8aaad82085cad564fc553a0d2859faa1264325fa9f5d87f42c85aec9995326299d1dfa85a7d46bf)
(br 72
(k 7 11 0x464fd50af4438f60ab314c88ccfd26ad15a4aaac25a873facc3cd7619c931e6bb10b9faae6250966a712a1dc6b2843f4a31fe620c935d9c7ea865a955e87123248dfa6b0aa3a8acbf52b3112d8592d7e91aa15d8651194ba3685217151fa3f9194e92d24d1b2559a7c9692612624cb2ad256621293cd3f2d27e4fa4d425992514e1555a4acc48ca5227c8aa4b3f4992996a8576b7)
(br 152
(k 8 11 0x1924faf43f8558f27f4fab44ac9f3262a3252a27e4abf05b4b2a7959e611a3abf42ac6a9293f799fd3e1647956b045b8bd2ac4291ab39592f51c5fccd274f899add922dd277983f9343a8fd4cc7f3c97c7990a6b1272a93f5b835cfd1a40d3f3f9655a970b32253e6484f8afa774b3f9e43ca155aa30b715532217154953a1fc29c6a0ce5992a7d1a0b72ca5c5b9e47987f2ca355a27cbf13e5fd2c9fbcd2abb)
(k 8 12 0x2acb711a4c93abb02ada64aa08bb1fe524a6b24a68aad07f5e87f5696e1fc82a2a9288d24e6545a7d820c93ce7e4fd334faacb71252a9292668aad4b8fd2347f12eb71324e92a4bca2c8d1a79a7d766b09728e32968c128e0a24abf28c2364ac1348652148d19c5b87f609d45f8a3bf4a39fd829f2520fe79a4ab68aa112e27eb73f42b4fd35a34a3378216025daf48d08d2aab4fe1e6466669707f46aec42a8d3eb3))))
(k 7 13 0x21c954bca315348cf321e964aa5e225469f0871e69faca5e9715624c46a5e874bab42ae823ccd28583fa1687142939783fa548a91b429674aa8c48cf324e5e5192328c8cbcd2a974faf40f340e3e85d650e54c45ccd039784fbec8ca52aca852ab7))))))
(br 121
(br 95
(k 8 12 0x42d1d30c8eb043060a859565bb344951d5c83f50f3f618c324a42e3e2ae7f97a6c4ca4a7e88f99d3647d0b3f50eb9988a124a990bd509325583ca548fa656f3113247c995ba259a21ca710a9b066c150eab60c0c8690d092a7573199789b0b7829facd0b727ec627d820e3193f53ab98f8b916f0d12527ca17e839c7d6f139f91f4bc2556f1d0b78fae45b8b786a5ec381a5c4e89fa74a29f6261424a93b57304974d885a7c4164a89a659a0c14f9dc495194ea1c8ca5d724350b0c14cc0c85c74cd24a8cae425499a9a7e095274a17ea5cc14fc4e6ebb)
(k 8 16 0xbd0c94aa429d0fd82b044e9831d44c09548c0c73558ad0d2bd15a914b9131564fc14819161b4730ea7f55a1d832713e44e7e40c3fc4d0b9884399a90c0498c14459214fc641055c99a934f8931fc6b9fc4d2e2828b13b34a833f09512b599fc74504bd45879129506628ea56069b103b19594051d0c92268a92c4e7e15993a3b0344e5a24b1324f0327cf244c4b64e5663b034aa448190d3590e4fc93c96260f2ad116b18f28d829051fa82c9c8eab233c0cac8d689cfd2ab903ed0593a2e62599372ae7e026c7f23f1285cdd3224a910fe9925557310de1166f4ca24b38188ecfc4593e22e661d4b4914bd06592ae67f012665993f054bb363eb7))
(br 125
(br 95
(k 8 12 0x4faeca30a366986579dc27e7f4e898a757640cc357a1c3aa3a9a889a1c3aa4c5ca7c1d6aec38ca5c2e5034badc08a9f53a4aaac9f3383fccd03206cd206af4388c9fa870b98c9fa9323228f137ea7d2e40cb91324bb356f1f1130ff03979424ed5e12eb909d8a9831d12e3f942325472f4984ac4c2e68f1522a60c755624d032e44c92ecd5b82ca1c49ae44c52655b3455b04af0ce2e592a38585ca5c8ea8410b9aa1d1224c754b8bbb241d5fb478aa75861155c8c30ca8aae512a31163ab0428ed64989d126bd61a5d3f27)
(br 91
(k 8 12 0x23af922d1b242808f98ec0c2ae958ea625685f10e89be52208744d2af966aec898cd4743a8f95368b1399895126b93344ac4cc38d8a8a023e63a872e43ab0e0697086a3753418a12b5862ec4ac6e262632115c1d5324a8951d522bb28a1427b9891d7c9fe06af15a22cb38e90115a3a8f94ac760625b0320695236454f240d2b134888ac4c5160679166516068722681a557240c7c9fc4591d81a64b31168d9012451b59a5d9a116852542b50a22cea27c8b4acc44abe4a0aa69dc543287b428a29fb313a8a0a447ec74a0a3a9708748be52b0357c7c4a922244be4493122d034c8489d48528a40d13489137e8914299a44c8ec0d2a8928661a2715578af27c3caa23351655ccc25e4f27d224bd7266a4c4fa8e17248a029397c4c06948a5455a1e3e2bcaa8f2475295052b1fb58a3dae5f0307e9d54266b0d2f27)
(k 8 13 0x8727cab0955584aaac9f4b92f28cb32af2343c6440c691ed1d4ed0e13d44e7f2313d919d53e4d44f993153348ea769d2a64f92e48d03439d44f9398ea5556fd0ea4f84e5f295559322649f9b89f2ea91880d5cfd89cfc196aeb343c2c91a2651a061128aa65921fcc911d244a323ec98aced230774fd130b439131820ea892d906305470b0fd2b84ccd4d616c7ea428328e17234f84ac8c2b8d68f875454ff410aa60a2a156471d14647e261ae469f2465182ac853a20d9a3f44f9f62a3348348d133a8914e48a87744bf52b0b55842a745095a4fc541d5423f53a970cd9c8cd244aa274cd3fa248a99a5687f3f4ea42b058727)))
(br 91
(br 143
(k 8 14 0x284992b42b68b0120a928ad24a89a2b244c9421d55a284891a4614ac74256a612aa2b24ad8981a52a234f21ed5342b2497ab6622563a9b0852247533828f2733cf4939fb599fa362165a28a92c4c3a925a0c9cf21d52f15fb18ab21e5b1d23a9ea4a94a5a4b683130d3274aa4492896a5f45494ca1942b683253c97e8289125a82a4ac92b455c752ab91320f7453f5421567b22443a5d222843d8c643a450a0f731132f90fd3aa5d5a25c8ed044a4de5586f2adf21a4ac9d52e914aabc448a72ae99132ab988ab129448ab99df2950fe156ae998ea020ea9913223a999f9b4948f21d52926cde8906f4aaaaf92cc1d46d989667caad22cd)
(k 8 13 0x30d1333416480a3d1251e6221455a444892144d054299a4c52a895784ac750520230d7f3313fb589fa1c792fd052c90a7f08715f05868869425f89d1d2f272c62f8951f2991f2ad4389b8de992841ee6e1252ca64ad284de918980be912a8950b637a64db314d85dcc45dbe4225313e522a71f2474bba18910debb9883fa631d05f98aee4a996683a95942a84428ea2169a9109189a028915a509321d5122b442a84f60de75254218449bcfe85a1523310914aa4af9579214742ee622fe3b2503aabe8a26d47988468ea878e9330f2570b230d0a7f93c345e9225c95a1124a95b470755692abb989331fc1c532bb8691d2b496a444aa5abb50c4d2f2f))
(br 95
(k 8 13 0xbb25caf0965d97a2e5923e47cc76a27f1824b9693249d3054e1f2995d8a8cc492be4c15ca6c0ab0d4c4b241a024e5015e8af13aa764c9c988af3342747f2bcb2878fa6e4c4c12561fc854e9824055e87938f913b3113a51ae49ba4eaf6484ecc451ae41732b989f2cd5ec2c3361619a43c2e6212acd7c89b3f50b6085793a8909d15e8922d4c47d3a66c749884e9d6721d69b0b0eaa988fa667e9d63a85b064eab12e29c539b48ea5ea215e8726244a9e161252147550972668754e898a75929b42e6e28ca124a9d033c2d1d5088ec953a8913a9497a202bd3489d2847f4388ea74a13aa5e4ec3)
(k 8 11 0xc11f28e99b2309d20ac14d9221d4bd66c2c49d822469d20ac14d913125989474bc9d222648d254752459aab06524456922871223aa46a709198cde1620afd10a215323aa0b0b6484a84ad853943c2c4e616919534b9050f6489d495a3bf5561d49198210191a8d212ba644ba46164ad2461625d2364a1c1fd126089113a44d053abf52ec312a51895112757e87d27495b685c9d43243fa264a9d0897ea56822245f494474c342e7a496267503ac7d2e9548aae4eaf)))))))
(br 102
(br 129
(br 95
(br 121
(k 8 11 0x479fc3c87344839cc44699c79305729b10e4d94523c87262bd5ca743f5174782f4992bcdc92c5d3619c26e6792a0a891df070fe9943a841fe4a2747f2428b8b916e991fa798f9b66223446bf49d91836a345084aea31d4c8a8ca51a7f838a12749911f45d1d4a6aa4de0a8d60aac4d9063b90e21c9689e8f24294bfd0a41c7720e438ee5b4e85b9a48b8a2d2569928498e9174de42891513046e4d90721dde4fd1f26e9090d6f293988fa3a2d9492491f3fc61cde428926e7f9de4d96e2dcef218ef3588d10ab78fca4cea5)
(br 93
(k 6 12 0x1214755515598c9505105a8c544d8b39f648656870df3741ea2274a793c8c234de14f272350e1e46f0c13e5025c98d371713a262875c83790f319bc2c247254aea2859de48e4e11b21242c14566eff)
(br 128
(k 7 11 0x8590aa3112a7083ae492a250e85a7424ea291f49e4a89155998872368b074eb0c11e894dadc1f28f26d7224f293043fc1d3a0929b5733f3e4514b28faab07094996aa172949ae4ac146aac234939278b96e8f34890b0d0b085a74b645ce642d1751d4c5358623e735b8af8bd151228c8ba3cab223457c85188531c9c938c18fa6c61bbc8f92d42ade52a5)
(br 142
(k 8 13 0x22caf0b98a945259fc2e4af43c8c5188aa4a3a98d3b171554e9155cc2c4e91657bfc578ef21c9d918a3286a89cc57d14264c69d0c14dca62e23e9d85877a4e9d2bd2110f577fa9428c526bf810a149e924948512544fd295f21de4920f2594b0c4487f4a88ba3f4523eff06992ca54a133aa9d41f283a2a98d4572479fd32b709d2949396e493065247cb726c7ea54518fe60a35f226cc11fa0eac1398fe8d0a2368ea955c9211069d13a3a8eeaf106a324e57c92aab51839fd32ab)
(k 8 14 0x14ab72acff09b266ef3f66e938a5275291f2ab83c8c3be6e838ef41d6e3f4ef919377f8871313fade5f151378a8b99284caac4ca74b998c2c539160c654532593f85c9f25299e4613629433a850f3709b2b87f0fe9d43ae61610ea11060b3213e50ea50c1828b233a9dfe22c448be2b8fd39a1c087273f51e49c90bbd0b3f50e4a5366706793893a6e674da9442d05449f294a8c989421ccea26c7f1ccb2a76183c92330573412529f929838c17f9213f4a391a34494fd444f257d5194b0c1ff274dd324c4571313fa1d730b20e2b93785839a1c7e99e3e1d4872354e234993fbe5560e6164fe8d08b1cd12a707344885a25729b08b222793a82acf25c9b4893e4ce950f21d51657483a2a7c95442e5a4bc5cc2eab3110b8a92742d2f98c14fe990ff3389895c2ca9c96a7e484cf1f39a956f2b)))))
(br 85
(br 87
(k 7 13 0x3e50b13185c9d070f25c929485fe3f60e0f67e8b9286998acc483c44454ff2923e93a167ec8c5c87b42d33051821fa953c89b1831f5cd04eb471272dc5296652255f20ca479368114642e6648dfa955c8b749d2310b484b32d4cc741d51e1d53623c9b5892341d3a2dd4b01)
(br 91
(k 8 14 0xff0e31f43a947c83ac7d728d07d8f94e234ea990479d51a20c98bcc5062a23e22754a883216754c9e48f9f20b3691252192d475252cd4498a0e79468abc15274dcff23a7fc54f91073e47fc566e3ccff82d4492a2b3f22292892a0af342e628a9f27924e1ea8d4760e7c8838acb5327f019cfe8d10b368f6799884319c7b9483791b1b4a5317c84347c8aa3a7c9fdf62944c4873f0ce4dd27494863c8a78dbfc218f210cfe1731d3387c9b6371fa088fca4a6be419c731be7e2663ea724a495158f91d4a4f9839fe5a91)
(k 8 13 0x304f9184b13389391a7e99c8619c8ba4e33c94d61377e93d272523c9f23e41d64f4128294a428d6099e3e49c3e4cf1f24f050832442c68e678acdcfe16349079468fe48d1522a791254691549522c1a0ae420a7a97525092a463ec146ca48fa568ebe50eff2524c8469e4ce2529d264fe12742cfd3c9272428d2c9054f527234eb1f046ca5212c9293e49391b4933bfe5616496be496a663a23c6091ea50fe9d11f3ca360223c7f2171f41c42cde4d8f97f929264a19faf98fcf44a5257f8671f27f8fa34ac8c1a0a524cc9d22a7)))
(br 125
(k 7 11 0x8730cfe30dfaaf0bd2e50e19d3749c588a35ca1c4050eaf9182254652a444e92152c045156144c7586ef0893e52a2454a10695101484ae22caf4488b2bdf2a5044d15214589141a66361f2af1220c7274595ea523a455064892f25e939b5153e5769947841a54474fe4887f41a6572b7)
(br 130
(k 8 14 0x21661cac24e8f4caec8b90b21e3e42cde52906524b906f4d92393a6576af1233051a9395149d1e3cc6712144a2ab111a95aecc11668750894a3415443304619826746833ca64e8f528832ed5e141938b346cac49d32bb53bfc578bd2c4c30b1295fe14219d4b3761a3c12933a857a3054a1e4a3d25625ca1e560999ba52a511e52946bd1fe2951eb12164c491d2562af4183cae42e5361e43ca251eb118643810c679bb0cb147a95e62843fe2ab122a9883dcc47fc54455fe8f0f6af9ba4e995dbbc3c88d1bc39a0d122348a88316c20e8efd989e57208d95a254e16494bcc8590b11294c7de66f12f2c8779ff2112512835290b1bc1cc8b98a3422e623ccac11a979b51e23c6f8aaec3794a216ef47e62f311e45458cff2b978458e715779157fa0d32b7)
(k 8 14 0x242f54c562bb14a51acc5289958972ef16627562182a5338995d946146c12e419d0e79932b177a3c3293a30cbb4784ecbe0e30c7cbf63e1651d2446724abb7fa9c49d1707999cc190a2a454fe2f5fb37162608859fa3fcdd66877f84a5fe859873748c61891c85297f99c46a4e49e2e61a1691c744a586910f6379fe4dd2324a9bbfd32bb538a4a52216a52553291c7448d378b90b48c3fcfe85cdd32bb578a5132af20e8592741de6bb129439e685af42450e0f3244ca8744879c7d0794b0c1e6b1252bd33879d264e067478677fda422a9299d63490a56089128c8399d7b29438871331d57c8c11543cac2d2aca3e4af3589292467f9e68f5e8bd0a590bcc339e648a1d8628e85a1d5e0258f6998abfc4ca2b0b07b41e4af35dcdddea1)))))
(br 119
(br 141
(br 125
(k 7 10 0x5ea5c4b95e2ec5d98d4717050af4a52c51e2949ca3a90a655eff1f21f2a58088ea5d72588589dd311398bc54f91325e8ea54e2e975da4c3181fa754aabcac9f29092246492a512e994183e4f2bb0f90f3155dac42169e2451dbba5d26b7)
(k 8 15 0x49d3ea3033c5e72b1080c9cfd41c674fae44f88f20e9f5c84fbe5075d841cea20e754c830c0491529cc989f2935b8992aa2951e4faf44f93747ac452824a953eaf05292a4cbe49dc1c52a44af9fe9dbf6aa45424602a53e51e29e9bade909230b2a648c1c256a69dbf662b741c641275ec0451c5c49d7b534f854df2294bd809cc4ca7aa9a0d6e2dc5557a5dc5c5b9721257b0149883146809fb531013f57a3f5729310139906090922a539890a9507019d898c1d0109141bf6a6404fd49ade32202a52e4202a335af440448bf57293101418d6404f91f3454847cbf55e2aa5192635c5c35a65724a51949c5055551496f929e93c0493bf57a9f91a5c1769312e2f6469f8c9172a6466469f838c126e41e32bb14a0e6bb4c93eaf8589f252af13e5e97657c65fea1))
(br 147
(br 127
(k 7 13 0x79a469f1428c8571068f1de0ac311a1fb231fb054fae48c93b24cc348c5664af3508933cdf63ccc3202931e63f6469f82ac450d234f92328e35b0c9350afc82850cc649c14fb5c883c14fb588933cc8caf4c1509fc2848aa64b14183c8ff15498949294fc1d05182fb79aec5f852afe861f69d88982ac424a42a5418a126450906a51061ad429f9184494b0512950a0b232724669a82bed86af)
(br 130
(k 8 15 0x36912bd2c4af294c1233230a58ca0c9704f9e6ab8933cd7b31506d281155608bd22a91ac4f20f2b1304af448c10bd3cda503450bb4991914d8cc8d3e14a4851950cac8ca7d8650521041d3ebb3054252d642ee429979cdc27d7e126972ea41a8c5192e9f5e83cd429f1e6995d891a7c42b0d5e20c529470108310631cbe864dea60864928c459474391a7caa88d80b0c19435a5d4af360ca4203230cea34390122a4baed264c43ca6c977981328930686630978ba4c16c933c8c15f8358b28f8ef334bd4c9898216c931ac434bbcc22a32946c1948798c8bd98c8d3eb9)
(k 8 14 0x9c9732313e61a2e18257c5d72bf1865e96248cc31761e5625792f534788722a931534ba2a91a7d731901653a4951e83528af29458860a7d728d918466a69f17a45d1f5ca4cf309f5789d5e89ca7c933d573234b828d4a8111948cd62951d093294c199c5d23aaa741833348d3e48d26b95fc044ce7646404ed5547335f9298cd4d3e28cbf2bcb9146bd2c47ea028c97225c51afc8d9485c96339464248b621547293284bae522252431ac418faa35ea7e46252a327c09d57ccd071913e48d5ea108594843abc94a8d0210eaf06791a8c4a53e202af43ccd3abf618b9096a7d7a27d764c5729707f2ee6e2ee52a179c1c163174985e976933ccae455862742762ebb22abd1462755ec30c330602a5a289315ec39b82c64651a1c919238c8978b88e977178aa4c4bbcd72fb)))
(br 126
(k 8 13 0x126b12842f4c19b9055ca7c5b8509e682a7e8f043c6542ff5888d20ab12465f91982a7d728b13e2928ccac8bbcc306669f5e81ce6e47ccd6e0a790e6b919234648cc143c982870c191d3e669f5ca5c4656e8b9171173fd1a829f6935888d4cc8c9195cc143ccc17f88d1f572bf4f91d1ff1541c4dcce60c5c45e6e4edff1950aec51d07618f90c18bbec2f693054089747d053ec464f95e9832345d1e12b47e0a9f1f627c935f983170de1129f24d7e27c934bc8d72a30b9828829433720ab99984ba548ca843e905449333cae64620c5cccca991d5cbed6e17e7da542668fc14fba4a32a16189f1fe83123b48ff8ca8562af)
(br 138
(br 125
(k 7 10 0x2c421e465b8b17fa2c3054a5e9728b9335ba5c1269717287918b985826572918b986a30c3609374ce9a13a5d286aba66998e855d3a750b24aa1c4cd72b710e8bac448d333aa6672af16207f20cae998593715320e6e992c5fe4dc54ce7171539bbfd262c499a3c9bbfd6ebb)
(br 130
(k 7 12 0x2dc2653eb90ea25ca5116b112eb741894da4609fc94982974f8752c6304fe3047953c448f24c8d3634ba7d7333162618a3a16874188f092b191229e4c497b195532b94fa8c2ae99afd320b147c8d0b14aff418508f258d128c891a8652652c21e4a0a24994a686ff0c13cae53eaf092498479febd25e85a2e7fa4d421727d08fa69e5621cc5c84bd5ea72b22ea9ccd0b2562e65e1f617633fd32bb)
(k 8 12 0x13b0b1534a6aa1cc99a76630709d2955e5dbfc8c9192324caec4c6d28c932af9b92910b27d7621673578a4a52af61cdc6193785c660e1060fe85a0e6e28a90a7e46af07320c938caedfea123a5151d8b8a9adc5362eb925ea9c66561535b850c665e2632d8bcce0e11ea52f447abc4c84ca7ec2b991a5c2e4bb13e61a2ea3958a2972972bc1f572a39195328cc307315f2913eb93d8b727ea61cca4a729aa7451ca587338385094aaf0b4b0c995784fc64995188ca4c41a65769d0594395e27d461373f8fa995dae616106a526449aedfebf)))
(k 8 13 0x13b4bd1716ef32848ba6f19079d2d338bafc3d53a94c8c2be462ec8315e5da863222ea32bc4caed7f0b1575282bd4a9c9330b46457977174e849aee6e3ccc32dd2f17657c5e8afb0bf2c44cb05464055e5d89587f4f88b30430d4a7379ccc48d3eaf09998982bb9b84fb04c30975b88b58983332462c602af07b589821ec6d25cc14caed1e28cbb2bc2ecb779a5c5195ea548c28e560af44a7c55c5734a96025d84ba94bb79b065305186464fb23a79a85625b89d0f3508b13396f3f117509e64153ec15d8bf3ec58cfb27f0b52a0c51d37509377db0c80ac22fcfb9cc8d5eff)))))
(br 127
(br 141
(br 125
(k 7 12 0x2345dc642451d16252c06ae771424e519232bd5289fd1d56672729a8338db39202338995dc851b170c62e436aac8ca72a53384cc8c935dc9c14a5dd5e32af12a3e522528245218c9f2144751127c98e72a512141a648092293458c320d5e0c6a9a0c9c9357ca4d76b7)
(br 130
(k 8 12 0x8324f2b1292431952c04589151b5564654a672568c91558966bb08b958932242c51a8b809530891e656c3232b1338992428d5da9c459fa1848d1068b14e2354a67958ab1211865244a96025dadc2dd19528fd4851283849246839125b24683bf4f21eb272dc60a3448e86a09079a860a344cade8a5b0c14696f2111241e3223572fd459414644c96e46d1448d321a4b346c848cbf5769f1425c89f4c88fca452c064e11ea51624c9b451d4b218c889264a55b828e838ca848c97244a7dfaaf)
(br 140
(k 8 12 0x1ccbb1dc6194a588b15dc9c2f5423e5622c448a42c35284fd2b7ea8e30eae795599c5e972454a593a0e49c50c1d7620eb90a53197aa10554ea9183aacce9f0473f56614a83b0cce48cb35d85299c9f0e659a444c91abb5089ea44235fa256a54899d56a705b5393e4c8997c87383890a2c73528471cc9496d6623ca52cc52835962a559c8459bf506234469cc418a714e85d54592571f3988d59a4556b708b215621b5325288b2153e10ba1a3e750fd83a7c61a3d5629452adc0d6514a94258bf506af)
(k 7 12 0x2523c9f2a70a527ab33e5225cadc8a8b7949153c848c557229c89a3eb77c99c7e93d2e6ae495133b91f9388fa26955babc294a12acce06d5da35ea0a52acce8d8091705dca5394851af50ab45d1b0102d8ce8d0bb19d1af99a819d228d9cc1d3e2527c8e29127279284949624a445e8a90a657641cf53e52933a354e41c7e8fd359272730785aad5f23))))
(br 147
(br 87
(k 8 12 0x28460a0e4e51952afc284c12960a1831d27d5623a99132c123aa55fd0c589564f9694848cbf4a227c2acfe7e9460e286859f655a5455a84da242b727d12544494e41a4a996ca99263240617691398ca02859f72152a0c5f91f55a0a10a22c832da96320959caac294eebf859191831d4044094a294ea2547f55ce5f6c3094a028ca7cd62aca123cc64a4f5a284090c8929294a334d23a948798ca6445df623c6b42d57392d91d4e452957011695288e98d3255c64da4e442e72fb0b14289c9954a82c042950e2850a284b129507199084a8b12ac9f50c65fb23)
(br 93
(k 7 11 0x7dc5427d7e49542c10a117e9d31a2a16f199fa0c41d1522ab14388a9158ca0a995b8bf0c192a2a8ca850549d8c8c92517f198a89ba844f8a149afd835320e8282650f077dbcc418a14991923423532fb2c50e23421c64a4a32a12028c886b1478a111e13a8d1e4a131a654e0be274992188f1fb5560afc21ace1f5227e86b23d828d2528ca853f23)
(br 69
(k 8 15 0x41cfd5ca7ca720e29e462dcc3528b1162a51432196248d435e94a9f22a1ad4ab741c64419e6247010b7419e6995884c912bd2462149922506b11e691943219073f9fab90fd46b053e2f4b150c80c8d4e4644cad20d6b723e428352c1427d0627d2691905798107a598d3e41c1452d3e499071909120a9f8cc8cf35e8499434f9e70548d824648ca948ca3d86a10485e68f5e8875c89311ef358915286499e69914d90a86485e6a55bbeca9a56419158e93a20ec318649c75420d263286b718210ac180a4d4e484fd1fb071fac120a224993f62a292fd60d0c40519909197ec8d3ebf)
(k 7 12 0x41d151152e52661b04509068385b962838ac643c8838a8f3838b9186a728583051620aa3ca656efb2167dae642cfb52d6349858c64498c64e49121c7686618997987d8fb41d8c4fa3a4667e27cb123a4f90e934311948b0e2a52cfb11a5893ef38388ed2c9591a8591f4ad4352cfb8ea4c8f91fa1939959f64ae96c320a8ebcd82ab))))
(br 126
(k 8 12 0x27c8ea2683a9c588a705953acd1b1922a89a42a4843ac4c313ebd8ca841f31d0679cc1d3e2c441d3e27d668d8c817349899499b8c146a7e0a1233ccce3087ca357260a7d7e41c8399cc114e838348c246c166e4f427c932360b374ac82c8ccf1950aec0fab15583e8815caac9b919a1a47054f8a19a45111f48ceabf0f9b1a820cf63918aabe4919398f9e5193aaad2a11382a7c2ee2690da48fa761059ba7e274904fd066d2156255d4714f3f61923167434fc6542af)
(br 138
(br 93
(k 7 10 0x1331348c4a49989cd50b09985afc4a44c943352de270506b23d3216f5523cb34184c94444c634f99c1fe6e935083ca7c1f36354cda909130b353aba657f1909924c9ca6e9fa1e164fd398c88f0874eac44fee682a4c45d1e2167326e7f5788324c3ca0b2343a666a2656efb)
(k 8 13 0xb71554716e6b16ec309f1674730e32a12320e293438fefb09f265422660a4160e4163e2869f0ea3c9333914a18d326d0990f658986ab9c9130d7434fd5c51d061653f218c89f1326d0ab4a9421d5322a73912a50a7cb7571f610e9f142838cc86161ac41c1430e7214b3948506fb0754852a47532ab5b8950a29d1324a4994f8534ca9f8ca84476266191350d3e42c9c9398cd0c264a139c4e7e44cb927e4fc644fcdec60ee9d0ee9928696ab1064652f4d44cca4ab937089a4c7ec7434fc141561673761a74952667221cab13528a86998ebecfeaf))
(k 8 15 0xa72dd13226a13ec244595989f2ccb74193729d2b22747509f71917e7d9421474dec6a133851d427dc644cc15164e8478b741917132a750c64fb9f88d11a9923c1328c945f62351e1447aa657e9d2325fa845f9195091a9f17e13f4cd9d1a2351950a9e4624482a324fac44589f29e7e8d14ea11178c93e53a7566264fb13e24d3a42d32bf12b4dcfb3f89985a8411732a4a829a53e14247c15328d60aec918ab0b35da030515647532fb3f84c94aab08352bed6e48c5092a0b20ee5133ce54a2ed322956efb8589513ea12644c92511330e8f4d509ec5092b23142b3156509f62dd47418a6a84834f85929a6980a9632af)))))
(br 131
(br 126
(br 85
(k 7 11 0x2448c831c4c50b0cf29f122539cc8584f9e4c120ea64049127e264fc41afca11669115982a329f999fc4a8ca103055c8918c8951f28d5fa8c9c91f27cf94687907330cf31f0f29f4a8c31f630cf33911a27d1f9182f9d465aabe40e3553a88daccca27c61c7d2b1948899c7c9f12224e654f9fd72971f63e84150220cf29f5884fc65423e52346426b3147cfb1864fa17553c9d52aaf)
(k 8 13 0x2dcfb2fc4b9422849facd4e578475f6af5b905176bf1f4348bd45e32a114b1f2acccd2e465595d88ca855eb34f91729cb739cdc45e929c9861397db0d5e45c0f28798937235f22367323051b04afa9953a4c153e8116e416b20b361a5caf26a9891a9f7c8af0755993109137cfd4e2555ec3122176af4aadca68a1a9867406464de8e9f8cc6c4b883588952028ca0a2249125648a3566975b821caf49e72651e421d2e4589a9f5768d0ca4a8fa1233eaed1a3cafc4691f4ac6458cb347e562cd1f99a322b28908fa8e5533a0495a3448d3345933578579bc8310679236c67d98c153eb9))
(br 147
(br 85
(k 8 12 0xc348cf230c94a3259e732348a7c1294ea048d33867418264d6831324a9dc42e628f8d68125247ebe19c4cc16a61326b2b64391a167d4fa8ca98f39f81c6028cd4c41656f38f83ec8c3a8ee274fb331e66b119a99e71f4fa5c4de164ed0b51885cac9f9993129a98ae54921701135afa7e262932b08d276970113a46a3227e0a2028eafc9fa598c8ca0a2c45f966aa465059884c84546afc9fa5942830c12329d57d7e4fa8ea64fc77079489514b485cfd32b704120e6225265508fa1f432a85454a65a2a6ac9e49982a7de67f2663fa1613b195889db0c518c69fc2d232aa8cd4e72216a52c461939566169d80953515571064090ea3146a99fe3a233330a38c9551f6668f8c13fd4c6088655e5a2e49982c2c0fa553587d999314d53985c8d3eaf)
(br 95
(k 7 11 0x7d13e61a8423ea318d3e28c856188b5bca4518a1266a5438a510652942af0ce19ea694a8d8622619d2951646bb06b19e52a34fa043f8892654642d3348d0e1692a8c75324648d764924685aa73303e90a9ac8e520fa67a9a8d3e22c4392e492165b10e418bd4a53f3306b8089ad7cce0c7294fa8d869d146117234393325c95a3a1f531419fd6e47cbb2a65d92354d17331053ea8d3eb9)
(br 79
(k 8 12 0x94cbc89dacc31760fa32aed1fa28b70ca48aee52f313594a6214729aa8790f39cd56024cca33e824947292e65a06551b049b851ce63625448a6a7d94aec459394c4b64c522b946c8c5897a9b9552664aa5c40666839489720c20eab238d9334551f5cc642ede62c4afa99319ba3630c3ec8c2ed321fd82f30891ad825e8ff530495293328c7f6095310a655ea0c5b97655c51995828d9492d4a42368b012a67994d51622516027d07928c97a985b0b69779c7c858bd919457988325c45a344692e419fea7315cc14a983f9e4858fe672b21fe921fe32659b8a72eca99fc3eccc20485338fb231822047d244655dbce5248c54e0a246472909248c6636a1)
(k 8 11 0x4192923eb951cec97c8c3597625e8115c978ae9d5e972f313a2669d9782ba8c3a8e2a58fb0c4de164be4628c2765e8fa5d86a7099828fb0b141cec9bc2c458a131c8d0e4a5194e49c897286521f650a1e6e651427da044b906464fb438c69d61abc7d88b1e67f08b8294a57a0ca89168ca5a54cf332a5e520c38fa2c7dabc2555e83186978d83ecf34587d9fd0699132af0a6b5a265ad3b41aa620b1f79a5d72b7))))
(br 141
(br 91
(k 7 10 0x15f39474988c32be72fb41446a7661896a648d55861931a9a3e972bdf62e461ca60b4504197680c667e25e3e3ecab186971193ed2a3ed4a835784b9532dc6420d5e4bc153f3311f25e5a0ab309944f91c99a1653977312cc54cb3558654592f1f8c8bb0c34bc7df691)
(br 79
(k 8 13 0x18647d4755d5f2d2a6a1147050b9264599a52e5d8ab1312fc8c57c6726b579492d48e72c32d89cb0c8b8c39a83cb0ebf2d0754b8ce29cbbaf894b0e6b2348917187351124c9575f08b8fb5f4d6527c933231124cc15468d14212251b0c4cd5755abe5a262b92aa98a6af915e19d1b39919594b60b0b15e2bab6aab4754d2e2bc970c34b9e431a16ae48d352175912e57d4caa92344cc33c91630d0a26ac346d5cb622c2646923a0c8f966851668d5185cd8c47d725f06340467a3aa7132628f9661563290a6750b0d2319)
(k 7 10 0x167192348e9f23e6322bf4f13b59c7d1aab1665586f20aafc7d1a0eb3f0ae6f2022cd231f8cb0c2f4b13792d41437a8586254915584a922ab12a429461bd1f48b0e3222429522a12ae16139519666f2ac1bd5f98a3e4c4ce51b0d1aa71862648ea729d255562ac8084a9d423a0e6651b0e322942254a4cc144c861a0e32a11194e8754c95547499947394aaae16af)))
(br 140
(k 8 11 0x5294248acc9d26657aac8f9664fae49d8bf30c9f99ca44e8b35c9561fca34f84fa8cc3ab89d2e4ab2df3927e662dc4fa744393eb913f295dcd451d564cd6e2dcab58855c4d3e0f64fa74b9978731065fa7421df698ae42aeaaccd5e2449f51aae1628d374a5873f13e2dcab5f8144bf99adc9f4584eaf43a87f48aac1fe269f03c9167599adc99b0d2e156832442acce20d7e9f5185b95699095558c32ad7e33ce4618955b956518b7272ab99a0c2ae6628c7f33a7d5f53)
(k 8 14 0xbf1053ecbf9da1d172269783ec4ea68ba5a5fa0a9f30ca992d3ed3b20b2b518fb9f8a3c4c5fd4e9699aac0bf31a8e2e25cbf5e8af5884dd428297f3b13b51bec9ca53334392d2fc1123c8ea2674754cfa7f5cc153e2532d414fb6188f93f330fa38a8c26539a5abc4ad464b4fb9f895a3a4fa64b925749166a9ce6962452b27c96ca539999fd57351565ca722ad053ed4627d76294992842967265045d0f397da744c8a3265f6b91334f9722af1d2669f4c9531473f1f7339caad5e09941aac20d3999abc20c58ed2b94caec10618cfa9d4c89f44818e5a9927d72a35fc2c5f8fa59899abdf623a61a44448b12670b4cc14bf39891123331334cc142649f99afe523ecbf13e7da0a8b1634cd3e7dabc22648cb67e2445993e7fa59114a52b4e49120a96a7e66975c92d2169912d9991d9fa5c0eb334a91d4cabd56b7)))))
(br 121
(k 8 12 0x11e4ec845cbf4909faa12ac4394b13abb89892a57110f55cc044cd722e576552232d938ab256526268fae45d94b2933f89cddfa97024cbb89cb52e116fb262ab1f682959969414b67e978f93f3ec1722228d3ca5e7e7d88b82c7dfa2e420c9b9e51e47d73312944791f5c88f52bec829f68f90144d1f0994fc165226e95c448bbec4ad330547822e3e2247d2628f8d6794fc1572971224450b4153f4c81e495cb6228ba3c9692d95c7c3c9722568d17341888911734180cfd2eab93adc4166e4dd562656e2569f936a108f2be9d2c8d24da944b63e52d2d8b91f405139fadd2e4dc9d0c12269d8b91326e6e9f27e6090545d1e12e714ea657626ea12ac17a4fcdd42183171173c98333032a4e273f5ca5c27e6e07d89a2e9f5caedfabf)
(br 91
(k 8 12 0x11d13248c54fd044922b38fa2e7eae4264b34797247d5625a4b5671f23b2f4b847e768f23eb945ccc8ea020ea559335323a80a2e3e44e2eaf11747aec3d505455322bc418c68b52813b7ec552a52abc24c4ca0cc38aa3e6e11d8aa648a93952932af11d99a269755931156244834cc54107154ca2c55906af0a655a264191749a5d732706324cc347825d6625cbb49d3e2e2031308f17d3211e41a65f2bb226419172f5135984c97d2661a5e5e24c26491406268b0914062654d261d5862f4559390cf193aa4566978f88b2ac54e5e8314a4ab0d5f1b)
(k 8 12 0x1011865593f2e50f1915680c2c0ea9761854d1e4bae4a10ea204758ea5556fd2025d9312ae51ce4529324e5572185842d2a751455cc051d2ec5dac5fb1713920d4a48c41c2c3f64685cdd45438454fe7eac44c5730b2328b84a9234e94a8385ce44b962247394e885ce54b0105cbf47fb391923259264ee8bc75564848dbf5191128cc7460c0485a6ea2833a8e373961c9c42e02067559873918622d0e55c7430e73198a861a8caf2e433830d5f3f43aadfa14a4ec044e932bb978fd28c859faaf10e23c878a8a122ab922a9d49aee2e26442d769313980b0c42e7223602ab1462ed331165dc8d0e47452c0445d4245431c5d3abb4984e4ce57a9480a729d6187923a994e557450bb4c85318d0e1fc4ec0418cfa408fe17c634eaed260c146a3a7f11a6755ae64ebf)))))))
(br 96
(br 129
(br 95
(br 85
(k 8 12 0x10b16c85ccc3990b5c82ac2cef3f55e8923a5791e4750ea11720639bc2d5e991271de7e9d6aa3bca9a173144cff0897ea171d8a87795c93c2dea7d07ec750e49c7ec7443c2dfe20d1d11d44c95360ae2832799a1739106997aa743fe824a4ff1471f8e81cd0f5728df25051d15423c8e8e68738c7e4e2e453c7441a3e4762e570a736be5362826b15dde26c33a0419e729391d4062e8f0a38b819e737793a0c9c89bce4f9338671379c964b68785a9489a3a20af31d572494a5908a53fc3ac74f915f928eab9368ff24b1d1e48ebe44764ab97e890a947923a1ff1d7ebe42b91f23f2735828a1c9b95c93a6f5f9983fcd725415fab93381f2678fa95468d)
(br 82
(k 8 11 0x11d4049991d11b0d0e2b935a5caf2be29d3628dde4cd21172949f2672bd0f230ae999279c927234a9a6c2b94e638e95523c5ca352780c5c9385b4d8b93e51a9084d99c8729d219592714e2b8a9a46573e4ce9b0a243a428d9cbfc0b68319e72146639389bcc51d4062e0de855389bce4f91211fe869b672af21a9b9697f896a6e6d5c96d0f0b09d4c4b946a161728d05b9b9730b4390b53931242ef4b91f55c6d10f332164ce52235729d29d36f3)
(k 8 14 0xef4e9648309d2a91a4daec5c9eaa8806d2baee627acdd362e42bcaef5778429aca720a7a89d4346b42aee4f230bb318b94691d4041e46d929ea3e90abb4dc5c2153626d727abcc348ae7c91a8e8a72bcea0852ba6ca7799234ad2f57c5a4b906d86a4a8aa43532bcdc438571bc879b898c950590a3423642ef10d4951d3683493643a1643275dbfc3fcb947842aed3612d4eae42342d8f536cb53abb438f50ff4dc9d5da1c90a6d4e06f21d0abb2d2998d6479d55e1731749d470b)))
(br 119
(br 85
(k 8 11 0x529ea7728e7e922af091529ea970ae3b92e23ec3929ea11a771ea97a59e449e2221739928f53ccad1ea4064a6db486b4549e92d496b31f1259ec2d222b31f1598f9d4571fe8922ab97ea1c296224c62a187013593112e43c9e3e565313d616a31867f87d4c4ff8a851e4f290ae85a654a187232569c9e7410d64389157d1deb210da295273d5064ad2712f571593fd12fd3a88d11a234e6224da870ae977995b05)
(k 8 13 0x1dc8782bfc7aa8c4151a21cf34bae420af53d9057f8a185abc4554211ea182891a1e4e415ea21c47c15febd17207b5cc044890e4a49921d464a6432306b9693790bcd2e0d721079c9e527fa1d424bca37d9373cc419e6216753ce6e485fe991e61334bbce4e485ff290f34bae60aa511e5189d2b4b943846a94ad82882a943ba8c9b8f2af7d893a6f2b242ac92194a444a522af0eaac8a4c8d3a24b69123599b90520b59065aaa0b2794a1d42c3))
(br 127
(k 8 12 0x3e54a8715e49cfd5390d55525455213f50e4841a5faa71215d92152986af24e8591a7ea1e6ea10fd5387ea9e260ce6b122af0ee5064ea79088d42c7ac844d9fa184a77c89099c1d4cf1f4692585cdc4888fc864e16c539b53645435c95fa49493c86161ad0b0da484495727c9b4ce122a5494752dc7d1b4143aac2ed1e1769b0a0a62f32ed0e8d2d846957271e626c21d369911e8d5dd44528a546d04da2b49929442a84ab14e1161e4cea77995a10a995da6c2ade6569768d90834d04568891e57a2e4895588746cc5fb05)
(k 8 14 0x8fa1ca31571312d439872f02ad4aa31235289ca831f55a1e3a28d867aa275f23e8991f518f397c9c10f1d23eb944d5644ca38ae37a3ea361bf45e9275284b63efd0a596c9d8621c48d3785a944de1647dfac3508f513649d4a565273f5871f8285f294872268ea629b13685a4e911274750e89cfc8e9ea93a3c30dfb0709b8e855d868ec9443a42a52630585848c4c61cc51d7e95342c928872454b2d0da4952229643410897e889264db0593c7d56a71058b882a1e4e24abb4741be6249d7705859553ed0518c8da1a9ba0b0b529050917d8914152e18d432714224e757da0afd61821cea21d4a8293d1eb2d4162f0b0918a889be4504a9c7e268ea24eafd1ea47d4a4cc8fa442463e41512fd3ac9d56af))))
(br 126
(br 127
(k 8 12 0x1728b0877caec1f29f5789f5d82ee927cc566e49c4f97b1522b23909215049088798da44993e5381953f135dd244753e43be696a12824750b1e74139829e82790f27fa5892d0447ec68ea56799fe4220e9083e4e6a789d0636244226267557aac1d53e14e7523a0eb4995aace61d55e2741d5424ea4c1d5173cd3e49443943357c935495728d5dafc4692109f21e4f3156849d0e13f27459e44f83f89f3cc9d5a2269f5da36b214f2b2829f17a2f54e25741262f3558a0c1d3f2713eaf4484f95e7920e0d226a7d1613656d5c1a527275da357305)
(br 119
(k 8 11 0x41e82ab13e50425c7f229074f9e5575920a2ec82af53e46d5610ea1113051428297e9f17e3ce0a25c7f3caae4e9b097286360874166691a5c519053ed233cc9d5a2b27ca4413f2724747405127c9d556af021d2f234688ba8df624f1145d151234cd2e939768d5f83cc9c4ae628d8287ca444452ef3079c9ce629682c8cf34ba3443a0a49d46ad55ae47c8f92e6464ac7ca2b2341c91abc21c775195e445153f973275588ac9df62b41572756d6446ae60ac3)
(br 131
(k 8 13 0x285232fc56696939272b34b5193f08fa352f4b7caac21c9f09f51aae823ec518a9c7c7f1469f3caaeb2146ab7ca445089d3e49ba2e918ad82a4d2e0870f27da09f2970fa48891405124742567d4bcd5f27f558a1274449423e4faab5f8972fc25d6625d2750cdc4b97e9d1460d6f920259a62894baac2ae8206b3caaeb24dc1fca3a5aadf2914fc4c2b26982850c4c226b3053a89127cf90654568280941405052fc4bd64ea8955abc4cd56043a8556af2460fb3596a5e260fba28af27e3626226b27aca7d567909755be54611b1063c9572756d660ac317623423e87619945187c8f932cd446c950f234b8a37d887202792021150e8d14643ab4408f226b13227270ff4b46a7c48a2aaf5582893e9d043a5cbb4f8939cd568d5f8aca7c52d3e810692ec24cc32fcad2e117270f23485f95a5cbb4fa360ab9)
(k 7 11 0xa5a1d2729648c654b479a2c4c32889cd51191ae45caec2844b89f9bc141953707344c163eab93a9c2752e5d89d234bb5cafc565215264e25c46aec93a8d7208193c151720a8a92e454bb8b905939d44ba4e2e62a12e4051d8b899a271f93a24eaab0793a84f902ad2b2a49d64ec35781d512ab2bc5589f4e84bc5d2746ae57efb))))
(br 141
(br 119
(k 8 11 0xff1f64bae485abc91a16a308f26d424b8f551af42bc9735820e6b37c8d0b51a942e4af455f63fcaf508a13ec41829506fba98af2e4a51eb0191a5cd62bc4697b2d0b931bec5c8b94b86b1f73d10b2157c8cf22942964e14b31172529ad2f2308ac9d175c95e45d2752bed469f0fe1ac4f9067f3b822a4448c8d2e27cfb1453a94a7ac04ae8f59cc2e7a4dd170f591a5e4220e8587f7cae448a0252abca0a467d925296032709d4fa1625c83cb47f7cbd546ab)
(br 127
(k 8 13 0xd7075da5e90a7ca10ee5389b2348a9fc26ceeaf89823f35494a553d0642ab2421215da343d5153c977274f95e27c5d1e44695a57859559dd0718697c9cfefb1279589b14a7349e020da9b24259a3576099a2c9c938b99ac1c428a19393611734c851abb4f89b0b636a42732ec558bb404db275389f0da428bb0a142a7c4fab66a6315a9b5782d9265591a61a82752265e91a49aec1a6b230c6994972ad11350d321f67718727578b324c14293349734183a7c619260de3cab4854f8539bd3230d561729f46c04ff05)
(k 8 14 0xb93d45c88eaed228d0bb488a53d54b51c9c1472323eab20a949054bcfec393abc31926045235727aa5ca09f2af5595348c9a92393ae41567f418c6af4f815a529c48d4995f53ca9a4727558529c48d61a5c6192742d56af14a2f58649c49d4a61a36463d4b92bc2365aacb0c4d65aa5ab32755861a3461a47277da7d461fcafa349f30c4d4fe6193ea112e4b54149c7ca3a80a4a4b5eb5f05c9f35fa0cd4fe4b43c89135a5c8a9155c9fd3e141a393f3557aae262e455d041bd728d15f9588fa3602c32162ad0b5288522586a70a30a393ca54a11b2d1139a88fd164f2905f44e6a93a17415c927234214a53891a970e23c9122251aa361a7c558bb49c42a6a28359a99fd3e618528b911242d653f4185abe0b07)))
(br 119
(br 130
(k 8 12 0x2acaf2944783fc9d56c30a1a7cad57976ff15e5284cd4a8f14aab9883f95e9f2edfe9926228eab2664cc9994727a993328ca1d16469f5793314699cc415d560d6519a53f27528ad27c4f95aaf2ec57c8dfe0a1348af28d129f4ac11643924ea21c7d9fcd2ad61ca42bca3263334f8939ff2915350eae99947314c88b25c4b88b25e8221cbf98ccc1c53ea3529274cd350eb45028d0f43938c399d0421e8613e8b7dca55ab9)
(k 8 11 0x147171eb2f0a35ca4e1e487484a37ac8c91851ca586859f215ec324e4855f237fa844b83ed143e9fc915787f0fe48abca9a46973c92b48cff42e4248c61a83073e44f93f988b93d531a0a470b51aac2e53e27dfe1feaf6181953e55abca515613eaf91bfc4e55ec39088ba16a515e51d175c8a594b32ca43cae64e9f17257a4eab28e4a64ec351bec28c85a75ea10b3eaec755c8bb7f8f5176ff266518bb55c43ccca34eae53e1fc3aabca35588725624f232525cccd3e972bc41a8d4abf))
(br 127
(k 8 13 0x4d6267f0fefb14348d163f90520a3ca7df6414a5a0b4524491c8490a0a7309f15a93a59f67f509054844a5218ea16871f62828ed0cc3a589f30e0a7f5584c8ab294e71d28a90a7d7f2711313eab3ecbf858ab4d897a26a5a850549c2acfa56a6e8a29450c74508a152a7c26d2950ab64212330e4f293e410b3ac4d724864eab216fb48818e861d4ad89a7c1723b9427517341898672443c9d696ab0a1a64b93a8b956c141d522558829d53241c85cdd4349d3efb3fabc97a421363fa649327e2626caba430b49e462e43fc4e0a07d3fa64930939b90542921858a11e64e9f7d843a74524f28514255d214ea4cab87d4da1648ca9a47450fb2193a657ebb)
(br 131
(br 133
(k 6 10 0x15e2bcff4989cdc224991729127d5e27c1e4894fd0546ab096a67614fbec2ae622a69f0a9a8c7f4fd0573050af2ed3221c9317257aaca510e5ca7e6613eb915618d327d0993ea9546bf)
(k 8 13 0x4bc4993e61c4c44e521264f987139ba8447696504a0a3b4b89aac4fbec2ad5f05089c750e5282ecfb133d4a51414e94ab9498a5a7f1d5593ebf04e95a9327d7224c9f899864a489cdc25f134993e7f5087f0fe3aabc4f84fd2d333f87f57c4c44d3e5784fc4e82a35593328c1fd4224c51aacfb13050d4ca355abc4f84bd7693146ab3e9413aae57e4a44f956af30c578bb4cd3e0eb3156ae60b35146509f68291d5f85ca52971065cc1499afe5e1058fa5c415727f12e2e60b2f1724a4b98e894a74b997afd26434b917e999f729226518af2628fae60a294b95fd4d3e2ab4117e4a5471d27c898af23e9f5192b0fe51c749f5f8a52e60b535585793efb14255c4d2f14627e525cc158727))
(k 7 10 0x10e4daec85a8c414529734b51c9ca7105157218588eaaca4a52c31223f9464a4652ae429f93abc5093a0bb228ea9d5c849c9c9b17651c2d322bd2715e3f9d4939469d55842c3ac9d3ab926d3e42c4a63a4fc9d4abf)))))))
(br 126
(br 87
(br 127
(br 100
(k 8 12 0x12340e3f394849ca426511f2473790c1448d25a8892c0c22ef92ce4a1acb38ccf42ee4a50d538ac4d227513e505215088b484872a88fa467b0f69f2461d5f29b3cab48f9395f93912340e731f44e8a41d1f464ea40c4864e484e6898874fe06890792fe73232821633b5d8bf938b12fe73079294146492a3f210895588c964a998685a3cea23f0343afc8f8ab4491f43c4e2a9d0b3c1e464f63e47c4fd232cebf13908a1a46871a48990e918c82c4bf81a471fa289da3f210a1a74aabf14359e465b4915166f138a9431f283967591f24e51259891c7c3d913432ccab4511e69091c4c9194159a1e86919289f2469b2860a85)
(br 85
(k 8 13 0xa10f2509728307991a0a2264e1393e4aab12e62a9f1729112740e822176f4550349e925248190b93d05121e49ea46324f5f27511f8c8799191347d124ec9fd0cb1c8e7258cc311343083d56728c939464d685c8e4e23a2abe42aa2479123448b124633270911c8a227c9ca326d58ae62a163191e49cbe45063a893992310b3a88fce4a279162b92623a9555063a505228924647e6ef981a549185158a425f94126230e0e91c9c55663030fa9895527e931521645c5fc56862869bc9433c7e0642c5fc7e47393c89cd0d0348c46d2740e628324e912864864689a7d1247539276a1a472726248c56329d)
(k 8 14 0x1434fab40b29f90a741a50a145864fa5427621d17a19b52a50d0ab11033d9214492740c5697713a490322b137c82aeb1a1cb19d62a5dc4d3e45c42a2489a2a81be56227c1d4854fa2427cbb8989528a85589032ee7af99182ecb19d8bb91c84244ea48c732ed2a4c49142cf42450a2b498a7c918a84a90ab15dc4e32a115a224571ed4249c95095348f2ad61836a5441d152326d4a90b47172bb5885cacc51e6a988bb1661e62b639bc4c42883449662a2691312e4f6798ad0c4493750e324c573234fc1491a2621e06039a066d43a7443896958e88749d034184566f030fa1ecf950c4c0da874a8874ec8d760853aa84418939e4ea9508ac64456862a6b3d8e473940c48d079ca33273aa7586bf)))
(br 119
(br 85
(k 8 14 0x2e422a7958a0c242799391b50c125638291549d463cc8d722725c9f3150a144c9c17e4e4c42fd162a7958a7c58881ac68a1cc9727691c9c58c6e6a48d274860ac90fe90946194d68aa443e4c39e8c928a989e43cafd427504deb2750f66191558a0c41eb29122a4b89793a7cf20f7470cb1d1033d91d32c042072daca444ba2a3ed2393a7d122b250c95158c8bf1f72113b83ce497123a2858cfe3b032064d5255894748d7e90c9d929d2b28c8f24c447cf3599c898a4e6b24e263412c607474181e5438acc4838492a6a3955124bc9d3e1134112e50c35c8e4e9f30c58e468da3e48c4bc6cd6f9489250ee48cd63ecca3ed43a086b47e5a891554b46527c9248ae491c644553f919158dbe63a95)
(br 97
(k 7 9 0xa132440c8cc9d427d9923ec832c4a6a84c947d4c2459217e47e0b493e4c950d1491a3221ca2c9df624e8320e919234664e752064564e4ce0e0652cce646875f89fc0d270875fa4323123588875fc1d929d)
(k 8 13 0x41a7441842a3cb91194e4a13392740c8ec54b2465069d91a1c2757e2ed4220442a3c9ca329d41c5ca992708593ac64646df213c8525c9d8eb3341482c0cf61f33311241cf9b18833ec4753a5ca5e673b14248882a068a479720cb1d26b211452a94542ac53b2343b2493883b245cc166646c4162b4322a4b4c94168a93cce2e162a112a9722ec908da5d373aa2efb1024552725d7305a98871d5052144e8795cc5412a97105a2a15021e5193253a41573331178a89e9d52f1b1394a864ac495218d69991b192b99e8a6a7642464650c93e84499492444f2b982c9e469f0a139907419377d8b1324730854a88c9f2952c576838d823d2a58c642c6a6a1089a2c143987cc5d1e54e36c9115a9a76fb2324edf621cb1648399f47982ae66621c4c66ea110e98a3afb32447e8a5cc1606b7)))
(br 131
(br 85
(br 74
(k 7 12 0x3accc3cc548591fa9c9c456762675340c3cc566242d352c64e4c4aca323cc9d3e3e446e060d6894664f5948d5461a325051989903ac854eae44e827323244eae99c54a0c0e634723e465231623aafe62455414cc35a44ac9d67613785aa75906ba9d9e4f391f25c828d548f9f6655048f9f739449274e5132069cafc93a068c892d9e73412483eeb2892e4f9465231d)
(k 8 13 0x44d3e44d9222a9f3f893a7e0ab92063264e2262a3260aa10ce418c9508a29544e4ab271393cc553eb104fa6279245427529249d03ac94917f3112e2169f93a0759aa89740c5069327283598084c57eacd5440eb29122a93a7c28c81afe8244c81afe922a72740eb31d0bf22927144cb014489bccd03019e8303bb9274ed0310392d06b2a304ee2a7d3cac428879588eabf9c95910d1f2c632187152728aac451d1f81915589035fc745dece5556720ca12827d5890b0ff535fc9c26a7d23699d54e64b821e6a3a9f4a9c7e4e0eb55496075916209fd04fa73217279ac4d929d))
(br 97
(k 7 11 0x414b117e82a84919f632464c4c950c9899d4b1a9a0482931564f92b3194a850a548292a97538a11928504941a55631b054cea1f6919650ebf9c89da5d2315548d473a89fda52743afc43becf212244d599dd4e3224b130a249d35318bf3ad3431a7eb3aa73b23e92a465191d47df649d0344d23b7a1d929d)
(br 91
(k 6 10 0xa12c47ca329507da0c1411d22f1b7dd652a232525199ba849bb2626254a2a860a6520a2143265a1763a9f66f130c931a2f05509cc326263256213e7d82849d3f0510b224b141bed2ab9)
(k 8 13 0x106a32845f90620d46464f92ed42850a12fcce04c4da875cafd7618c87204439249886d7dae506950bf8b8833d83c8958ca0ca10631ae2ebf43a7450842c4d2226e41ced3a23a20d629d2462e4ed3922681cdc8ec6c48ae446d462154248c2cde44d05123372e448e269d3d8a12444d5379193b3d892c8d3b58a7448c919ecb14eae50ec90952c542649720c989994454f2b9214408fb5ca544b9f6123bcc4d929da69192329bc4c49e260cab97dc2c409272ed7249d5759d3b234383ec8ca99f75924650c4cea1f64b6371d1f7451194bc4e2e0fe79224a110b54cf244889248a1069a0d4e331b15398953a4893d4e3264a042a7274a8bb14754c9249ca3c54f3313eae60a9f))))
(br 125
(br 139
(k 8 12 0x952744aae4910ae858ea2fd3a4ace4328ea4ec04155124e5212e62b1d2268d8b35d841dbd0b25c4e97e4e9f09f2a8bb8293a26b0109f2ace50a4753927cbb4a89f2ecb90aa9da3b398aac44f8ea5690a13e5f0ca8916290c553a17c194451d672892cd220da8723c36a248ea8a9a9218aa743aa447208126a9ca42895593514681c54b143a748a9153790e9126aa2a2a49c91ce4a4c551212242aed669f2ab248da4e23e9749cbb89858cdc25d7753087a2d6e06b7)
(br 147
(k 8 15 0x1d4224d24563a193155882ce9d8e88934ccc45a8a5c95c4eaec324bb9bac64620cb985a1c508ea2e4be244b92545ca8a8727a51626752325cc16469f21699a0642e2640d1e8d90320c81dad0b0a641ced72b729a15e762fd133a836b241d57e326269da28af94491a264a9d44ba33058db0c4e89130d1d42d2a2fd053a88093eb924475115b3a744652227e8f6490eee30d1d0951d67f0b13344d124ba2a9f8f84f992a113eb90c9489d43c97224491a371d2b29f44a5413e5f25cf224432a7d1244c89cdd1b64a766a3249f0c98aa740921c9b5064fa5562ab)
(k 8 15 0x8aa449ca744e63a95558c9192488912269d254ce23c9d23a952baac45626414ce414f61730559a7e6e54d1d1d43ca7454d038ea541d52a204ab272754eb0c6189d0ea955581e4494a95a5cd4e0a9f4b851ce47340cae937458c959939b389bd749cd9e661628b2ceae13580c4e7e4048e9633981c8c325165988b2cec62eec9192b19fcec216265193f399670b0ea489920b33927e9ca06c9b084fa0679284ad27281b268ac34388a92e8b27c8da6254d2e54e2b13115b191525e36c31494c5398ec0d6f1f)))
(br 143
(k 8 14 0xc68bafd05172809f228abf9cc8c4a8f928e90a927ccdd422e45cab60ab70871d52e3e49ea5e460ea950f21d6729d5f8a29e60ac320a8a9f2589420f244c946526f1548d3a25c8948d153e52a455314e4f90ca27249224f94acb47c832a74959cc8e3a0bfaaa469d808564f29d1279c9238ea54ea4843cd65392e42a9593292b2d48c3a92af948aac4b63a42c5992f172ae4a4dd238a89bc54428eb257c82fd3b5548c42cb48b93f91c96022ac61a74b924649d56a30fab11171628ec8d0b14ec34e8871f491a165599572bf9c9254564244d275144b8fab94860ac9)
(k 8 12 0x2ec9cc2cc9042d2a4e963319c992ab0c6829051d463648973252343889a0a9ba842433750b24438c93aa0a975b8bf48c50892a8592192871d53a97618892e492b24489922760377192b689d0753ca568249475255229b01e4db4192ac5572720a4744eaed7e285055b8915147ca5b1d5585f9392fea6215f20d650a15634521658a7290c9d1d648ab2fc09fa1d3b558e858cfd4392b26024149ba0a2ed7eb1172589f248a3a80aac58a3a9f82b8d7534b9667cb262717))))))
(br 93
(br 127
(br 100
(k 7 12 0x8f4890b1506721d1a42be49c891966554688f10746a7a6b09d9ac8746acd22a7043a34851f6261f51d11a3e90b079181f6569b9549ec6d669f0831d48d3084f56e8323cda4293d24317488fa4dc429447d24ebf45848e4a4952389d151d20a23cea69246839f4cea12424e52144c2c4bfaac6443a2621d7f259187518ca70fa9f12b48eaa44e4a878389f20689a1c24b5342cea40d1343afe2a9d)
(br 95
(k 8 15 0x698c9f2a126221646cc4b21153ebbd315ca743093114b48cce09348e623e9848ca16a3073481a4ea43985f23e491a0a8b50845a72654140d27b33a548d5c88396441cb31922a83ae53a9f20a4692a3cd174288ca14368fa9b11e11e98c64818e6f943a54aa284919f250a348520e9c8698c88acc5727ca54ce085349315cc143e6462af318991512b313e60687458839449191a44cf30da92a2a8798ae42aa559191598c653ab1)
(k 8 16 0x29c9f08b27562871a49c84ecc50e4fae45893e5388bac4aba2c9891e4f99d0ef90b32969d43848936955b843a74308d2358879886147a5434a15622544ed1b13e5bd2d0713f234a9234383e6468758d5445d6248d1b7ca3c21cc221eab310d65890eb346c644a91590898adcb19169f8983499df22624891534c844f88aa4c4690a675bc4c2466734922950853989534ac632a109f2b4508a72857a256a5a3430a853f493489889334ab44c5369510a1a4a8cc506b120e5995198a344295322e6214e248c28b17a27cc229cda6734a86322544c52ab127c4fa357305)))
(br 119
(k 7 10 0x8abec4c5157dce4499074fa3b191468cbe4c9127325e65b8829a5198a9177c88da7c8184ac6636b717e1a60a20a978cbce629b17e6482fe62b1798b12544b48aa762ebf09793a768bc152627495a364564e8398c95a0e54e4f0517e2fe2a8388d7c9051513ea8d334bc5c98822e0b274bbcd3eb9)
(br 131
(k 8 12 0xb711b50a7c5893abf09d5f9054fb24569624f97e25cc92fc59841535a8966c989a7e6e03ec4d929f0951f56289afd3a8710e5b8398a125636b73f9371929d1f264c6c192a38dc9c46e324dd1b64c4d3e91126091a16256611250f314aac44c5064693542c95d7d174992342c7dd1c91a173143a757e21c8990e970aa32a5abf22643b24bb8b259cc225cc92488b2469798c144b87d5f843a267d64a7499a26918828aa7b1674acc2829f57e25df69517e0cf138b89143889d253182a353eb9)
(k 8 11 0x28447a5c25d1f0304aa46362451efb226246875c88cc74589423253b1304ba7d2a1b497469674c489a5d3ab979821d3a05f91a2a9f5cbec4e89327c952344c4c643a75730b93afc43a9e122c912e7cade265c8649f71d2e51e2265cacc095b7cdc9d89889a329d5ca5c488872451b8e91b2748d5c88ea4496aa24687d21d3a4d4f34aae52efb4f83ee2a7cc74508e71307dc563a3243ea5e269d12e0aa974692a3ee5a29e89d5d27036a1df7150fb49855195254693e974eae57f17))))
(br 119
(br 97
(k 7 10 0x22a7c88aa332b47eee2ac8ca748aa0ab991a1c7d8bf464466634b959192fe662ac8ebec7dc560617a8f2329d2e48c972ab91d1c8ca3a5c9190ad27d3a559e4b98a814315414ce79156b936c9c2e57e8285fd4e4e2fe0628e4fafe662e45593a4d573671315cc164707)
(k 8 12 0x13ab104ec64f991a2ebd2ac13ab14392625d3e27d5313a392c44ba824693e589e48955c9c3ee2e4f97e048d1a554793a875893f46c9112343a36f955c748b9071f29725aa7a37175e8fb41415b0558c8d0e2630717f2720a5697a9717e4b8978d8972fe4f174991749c1e57a24f233297c4cd27a391d49e2f1504497e96266b19e62a1532f9e64f0520e8b9179989d0f29522a8ba0a8993afc53e2e53c879183ca1c17b5191d3e661c54f2f6362972317a82d4e4e974f84bab421d5ab111f2fac696a369f12d8d8ad9190795be47c90746d3f3125a2ce652c6959f9554b6371d12225d5a23b1b1e43292a5ecb53e23a9123a58ab43e855449222c4f29f2fc9d56b9))
(br 131
(br 92
(k 8 13 0xfa5f03ea4e962cc7d25a98c6e9e4b5193ee7e6f1923ed263ec7d55a167f1225694b919251565e986651869596861a5632262a4ab60a494ad275931f296938a5a4e651254d4cb1b23e989e52e17a4ad2d2712a5ea5e5a2ac97575152cc4ac7e3246ca9c9d1524f252cd9245c48d179c9944ce72154a79e52ea5a4f3514993a548594f8bc55f61e461113a9a2e8fd2c8fc643e96322cc21174b2a7273ccc60a9f0c324c3ca7d3a106ab30c2f4693ca7d2a24cc32ee82a7cfabf)
(k 8 12 0x2aca70893e556bf20a5f88a92f5117c893e5569f1621e55a5e8bd2b48eb253a07f47cf2ad32493a7e276963e4fa9f1f2275931d55a1c4990e24c9d5e8f93243e4c9899bc649f28ec7d5627464af43264eab4fa44465427d956648be48d053ecab3263e1013c93f8c8912adf264c6cde09155a5480922bd3252e192829193e44b9e57b1b11a3c9929d22a51d2e2728a99c4a8fa9799915274a28f94aa2a619f95332447cf32593aad3e254bd13e46aac3393e19c9fa4e9f3c88564a757ec3))
(k 8 13 0x20ab1122bd05ec2d3643b24ab0ab415233ca322adf21f2ad2468aa7592c32e4fb05595a4eb263a899724f84ec543e87d4e8ad2ccbda2c4ca288dace3a232bd2b64e912a25466a2a31353e5a81a3644c64eb25f9fa764553b0f2405493e93a5f93ae5f71711722ebd4d8ab274509923268a5583393e793253b2761897186499564fc9c3e89f4a93b175c88ba7cc92ac93b0c27cce4b864a4cab30c4b88e99505455129f93844a7e2764e9f8bae5f6bf)))))
(br 93
(br 138
(br 127
(br 95
(k 8 12 0xaf26cb6991424e45b5888715d0b18c89a7d327d132499134f89f15e9990a544f9420c65155e4da859209f8b90e793251958945116514aa370fb8c903778574dd5c438514c7234fc9c1ec97a16a998e42af4ca1477a4e2542155ea16489b04d98e172712326f032b85cc8c31d4e327786326f0385a4eaf4c84c90eb910f0b126ef11721e0621eae9b12727589b41c5274996264891c9d3217c873bc5891e465134f8ef499234650f57248832c441a6481a1c89a7cb60fa9f05f93a2e932ae9390b28a1c42d0e49c49bbd0b3ea664249d0b21c4590e85a64858fb778439e5192664e9309b3bd264650b43ac4da9d)
(br 100
(k 7 11 0x871fc71254458b79f8b78d9d42dc874a92f42d326d15e2be6e838a59f71926d0e263371434b3ed6e851324a89916e43a54da13143a549b23c57a850a26cab92790abc4da9c979629391348536874e944535421729f2629b29a5c90e6d4a8fb23c9b087588fb4fa54a142858a27572632110f2742c4964689a6d3a671f6436462732348490a45363ed211f69bd2cb11069bc0d6f17)
(br 125
(k 8 13 0x20a5724237893c84ae2a6574595344cfeaf07d2b90b93a2e1579bd4e0a8f16682af454c8b4c82ba64fe09d1e66e939f42ceae90c5d1eb115a588791fc284f20ef3ed5d3b210589e6af0547a4c4e848ab431a169d4984667e59a42b3c2c9c8799abe53224c2aacc4a926599949c9064c9266d06585a329d0fa8b8711b47f499e5628706721d177c86749c49e0a4e8f34524f2124e912f8871629d22e10e990feb1329428559a7ca78639382898e6e2542425145e96254b18da0ea61163c89c9e62f4b2af1b0b18d91746cf353498ad25236a549912610d16910fe49a848da6e989e626b7)
(k 8 15 0x16327162b909321d3a4c8992769627498a146d58da49389fa1e969126234922a396e17a535325124e4f210bd908ad98889abc45889d455e6d0f640d13369e4578a3d45273bcda3cc85320fe4e8da34ac5211e481bbc9aa164d9315bc4e922552116f031365bc4e522bc264b157a6c578ce53c2c94c9e462745893228a141626d4c8b7166992c44cc4d0b31075498992dc932c4da690ea5e96e0f2b749a4632a12262860e20ca19883eadb1307f379161bd5f314c8b755c5bc1c4cbbe924c46711e59a4e322c477a32a1107a8857cddde93a3224c7d263193bcde993686d292989fc98adc24c49ae4fe52c98da56e24e4f070992e66eef0a1428bd21cb756853d4d322af31142479a4b949c64f305))))
(br 119
(k 8 12 0x3e4991f2a122e22e974f929253215b932fb09327df72704be62a1818bf058cdd425fcc61627c5b96223d3217a591a42ba650a1328f3ccc60a9b20a31847c14bf85831a742757e829f717588829f6652753e2069721616290cde06a111d4a91706548ca64223d62fb0734c9111ccf2a2c156eaf13215e94a644cac44f8930be9985a757ef520a0573f8f70b5f80c6952757f0b17f17588950faa30974a96249d1751bec42cfa55d3328cf2bf29a28e23054f851962fb2c64464f0525e858889f62e3a87dc5d0b4eafd26b9)
(br 131
(br 95
(k 7 10 0x13f292849491d4384fc7986c2dea474631ec86c2d5e99142264793e95528473a28993d61ab104ce77274650e474f5499134f828d3e4cd26f52bcb488324e668785a744987d1d53e5889da2e21e16b125e93a3228e169936851cc6871318994631a7c9d8e293a3293031a65064982dccc18d626d43c2d3ab9)
(k 8 13 0xfb22693b24244b92c6771942d0f3f19228cb34b86515cb949a167f25203c9fd1921b2749a5d2226a939138ca5c8693ac9439053245693a935ccbc0fa970733ca52a1898fb0a59fd3258b25ea27f4b08db25194a5431314286cbd22b7085a8df6648c91e49d02dd2794cbd2e46d29509f6262645893a24ca33cbec0e32946d0ac97a894becc91f664bd485a5f2714228450ca51b8c92946d9313488952c4a32448992a4653a971131ed3ac911764893a167d82831a1653e2ea37d9e5729f0589933513a5cc64f6414fb09d58c642e5222771949d3ac9438a2a4e8cccc4647f97c4d3e1e448a84899f61f46546cb982a647d83ee669d4187327542b106546d0a13341ac44fc4d3ac985889a8a1a499326661169936899c6d0d514f22674b23264cbd134899464831a2e85509cd6eaf))
(k 8 12 0xf509b42d428296226c4ec2d92af0b143858863a18b11929d0dab94da1e5e1722e532275621f2992c5ea9b8b8f52e46f21c26cb93d66e13a9b8b90d1319ca744e8dab943ac42e50e2e496a62f58b8478fe439b42bc9b2d25ca1cdb310869c89d1e66215e6f2d28736bd66e9985afc285050a142b255e3250d0f22652957a0a10aaf64cc51d129132246533750850ca60a26250a14869b486a45931397adc2a8554f89f8588f1ea48a7caf5b84c89d2e5265884e9734d4fc8c5cc2d7e12e9129e8f07acfd0e0a38dbd43cae69e93a7c50d0b4e89390e9910ab104fd0e4e2868785a75ea28c389272483193f271cd469d16242d0e6d5cafc4fa4648482a4259d5e161294a8b1479228311f035babe2efb))))
(br 78
(k 8 14 0x42d62af12179bbca2a42ff0b1579de14543c9c79bbd2f2d021e4f2f8395e10eb10f546c85ff230b141d0efb15e48d3612536abcf5859e60f590c8dfe485494a448d3618d173fd23938929b6173943821e4b5710f3328c21d0d0abc8d1aa0c94da51d4443cb483a461b48398e2e26c4da1de7455c8b92bc2b94f0b172f311a2f95155d45aa893d1449deb2191bfc1b5622466555436cb4aa1952123a4bc86c8c80a43171568a929ea6d4689097c25b31929494e5ea6d85a1d32bf10b26e5e091cbe4e8726d4e48c7b1629098c9b1624c6430b5789b2628396b1546393890cc53615536a362e2e51d26c99a424368b2791a1c43890cc536f311d49e4628caf26e630b5f88b1ec9b0f6af12748890c8d36a724248c90cc64e435234c51a877f81de630b242f32425fbfddec9)
(br 72
(k 8 13 0x4be0e5783790e8d1eb217fc8c8995e49e0e77cb44bcaf43bec4091e42dde7faf41e68a12a42cc444e3657a5e4224289a5e9911394a843d9f21ec97a652e8f968af15e4ca3c2865e5f129436d62be2e475de554438f34597a5c11d32d655e28b1d4365f070af8b857d165ef97dadc3bcff4a8651deb910d43bfeb222e2cd079492786d565e2bc474f957c5c2ce4a86bfcef28c24ea77f87f26d5e7785ec356f2f09b7f8f94c44c65f0d1f26515f2f8f6ff5bc4e8a24b2f16f131deb996825d3197adc428b332abc98bbc9884aa9caf91843a350b59bfe42c9)
(br 144
(k 8 13 0xb72351e9b0b75692aaf0978b857c9e46f50952b48d82846c14f613621a9946c1495132f591bfc2dcbf4385fcc4950bf0b74ca3e63054d85b97e77a65ea2dc9509b8292ab121a2dc7b4790b3bcb732a655e0af98c94116f546c8c4a88d4bd532bc7ac8d32bf1624693725e2bea69b26eef2dc2fcaf98c9c5164698a3533050b74c816f2f1ecfa998292314e5b8b143cc52ac97f9b486a460574cafcef26e9790577ade622de263bcb12ddea49cef45c8ba1642d4e3bcf6990f68d891d14a2a64cac907b988349947b24f414badd5e1424cc1426cfa50b242353215e99508a126caf648589922345f1ed3351132648f6af82cc482992b31365f88d3250e5395e127a2a661a234b17ac8dfe85)
(k 8 12 0xbf17e64cc428a990655064ea2addf648d0b132b15f89964abc1628792a1a26259c9592264b148d7eff0fb24648e16bf4c8af3bcbf3fd92f50b72368a12a4badc6523cfa12aa2afcef082cc56e8f4d832a64b109b5ba555e11742e3647a64b17a89b2c57217e8ba1c0f6a10fe993eadc4c4995f885cc5de23d6e9b13245c3dade2649d0b1f61ee26b7ac8939de85a2e8123e622c4a1a4e5b87b16e65a8a668aaf0956496229c53c6c5b95e42d7e42dde654cbd50b2d)))))
(br 72
(br 100
(k 8 13 0x43947394843be724c88fc9cb73bccb45495150efa58b7898859bcb721e5ef5252968a321e72908ef043a2f319c93255a289922f4326d0b8a8486166330c8ba4e3be0eab21c838979dd0721caa7b92a7418685c3486d54f59c830c7b8fd164a8a82de1aaa9237ace45cc944da861ecc35bc5430d6e4a52577a1e96085c36b28bce4f51177a91f9489b49c3dade1b4524e5b83da76a3251724d8b95b8998590b8b899176871597845d270971ee3eb792d1433a860f7435bc5626751462de2643885c5d2730e422171510e5bc842de5e21c6361ca4ca3d4a1a2f2522650e5e26e2f450b32690b3bcd72d4082ce4a8aa1c2de2b13077cdcb749e3e89a6292c85fe85)
(br 85
(k 8 13 0x2e47a92a8a94b293e44494a1125cd0477ca62b4316e52ddf0724216f15a089d1d483bd45b9df1523a61a82959491d4b5155cd844550122e9396f214482ea6caaa5b272dc7fa0e5564e5bd04a885d4d96e7b30e527cd343a921405414485f1ec9741c47e824dd019089ba4f0b96a26b20ea52d14b1c56524b4a0a2a755c85ba171514b2d7cc941e5294051d0f2f9a29138a91349c6b20e44e4e9d2965a48d1527477a4e5b8caa590a6421642e4e6b4c893d5422e33c8d363e63e08fd04f6b9a59e449555ac86ba5a1cea13749e832120e7791f93a8c11f93d9c93c9512874e88723ea325a6b18c9091f5185908f1acab1f43c2c2254726f0b1131f43add4a49c438c6ef04326e4f33093a0ec3779ac5b8ef06f18e3ab7a08aaca51d24b4193c7c29f1749e4a224b721dde0de89294f98fc2d2b39)
(k 8 12 0x43bbd0b08728eaa11e75274f242cca9913993a1677b0cb70ef91a2e858ef42d4a618951944ca3c4aae56f2d2d24852dac848cc72726c7fbbe521ff0b7c92d14e1f2639b90d4dd0f0b0894388390e90c8d3794bbd8624a7924b594a4f90a0a26d24bc21a5432c4e5223df3151122951594c847c865254a594cb56ea108fcbd0e8b8fe778379fc3dbbd320a5948ea1ac94c7d0e3fc9c0ca89438659484399672ef6187f01d9fe5f0d0c3938a129a798fa2e1fc8ea8b1f97a3c3d88717506272753cae449d1f2948fdae8247d0745d6b8e821d12331458f92e5e4cc7f1459494590c7ea612f3a90f3911f1fd2a2250f29619956efb)))
(br 78
(br 100
(k 8 13 0x3ad54854951513141e72a89393a90a42d2f10b98a0f390f683d464a8a9fc96aca11d5faac4be4e77a1c21dde93b0c98a7275aa885cc45598630e0e3dd4485a4739928ab30c9b1319ba2f0b8accc10f1f41e7241ea242883d649392745e173122e15661a264e83ce483d464a26d0b8aa8c2ae3e2630d26f257fa2e4bc4de4aff45ea22acff45d36282ab055c94aa2ac873fa249f9f680a1a6d1564bd0e9725f23938ff46c58892cfd0f1d17f2377d140f67d104c3a6a469887da1b2321651d3777a4f31b29273bc9712e3d8779eccb4d07b559377f8990aa8797855a6e2f310631f650a1c9b9eddf23a290b3fc4bc5c979fe8ba4f4d1537fa5e26d0b8bcc64a0559bd443fcf6495569b42e2b21)
(br 85
(br 156
(k 8 16 0xbf2c46317f0b26cef1362c4bf77d145fa9658b06a38bf2563e2fcb11e68a998c61d42ca1cb100ecaa779ba2e1d4834ce4ebf8585f9d485a0c106b1328f34577847d0b339e5366d1f6a68ef8aa4642c7dd3485c8cca53477a1715217233c91f42c91c9e8321186224aea0ac2a596219e3e0fb1f318b125b1709533c7e1647d472168377a8c51d1f17f3749cff9888f95993d545f92d5056251c967e23e47e5b4710e4956254c3ac2d7f378a8b117e4552558d4e0e7f)
(k 8 11 0x7988d6492a22454a2c95113cd24990c377a66519411ecc3125513fca52121a94877c4529a28a38a8a2bbcf5968ef4b541535150f54c5df239092913315088d64f3453ad1c22a839fd251073f945484fb4b5de499488fa8d0b28a51bbc9b10e93a0e7f24e49d4351ddf21448650a89dc7f5fd54939de3bd07a8cb5331d0998ea82929251dea51de49cef83bd65a4b449deb23908619f696925a0c9c9b2be53511a3bbe8b01))
(br 97
(k 7 11 0x3bd2707b514a310f2177c8c859de3fa429c9211fd5b3726690a5c10e3ace4294a151ca4534ca7f93880a24790ea48ca29e50f3923a28ccb2977bec1de2ca1d1226e939fc438feef94820487195df2928a791de898082ca1c7524221c79369466324236a6e5386d439470b1460ca491b50eef093a04a23182ccc53f4550e4c5153a9fe72bf)
(k 8 16 0xff42c97a8a51a4323284242ef4bd0e8bbec8e84cca71fc759393739475019788e98c9b8b81de499cd1426cef9cc85fe47501051c5cae4dd17318834cc7f4850f3985afc485de85885c065a12132c747f23aef1edf64bd010633bc7f11f32a423f92d0e485ff1d121319465548b9de8fcb63a242654b43f94699d56030b5fa642e4998ea023c88745d060c62c2929b50eb910e454c621c7f25a643f8a2bbe468b877c84779b5fe2949ba2f150871e4ce21d1741c96173920e486468b86d29617015f942b1))))
(br 66
(br 100
(k 8 12 0x12744c1ee529292539d64414f60f70522e1fd872540a37311461ed32f50a3948ff9884ccc47f26261a8e4a48c9bc2c51c6deb39129b6845e86264a3a8ca48b9ce6212f85a65ea0f54c9427f7fc549ba4e98898a8415d0b98a65fe2dc16f6d94c9cada4659bfebe131778a69f482cc56ea161c840f6997fa2e45ea23fcc324663938811ecff4d9214148707b50bfc4c42bc8e42c3778454ff1126597a64496a28a8c32c45725c7b1635b45415cb215c933190a856f45)
(k 8 16 0xb7998fe5187f514a3a88ef91a848596e8f9df053ecbf4b521121318f61fc82c85fe1fe7f0f6ef1f263588509632d3ec588f244c156e832167f850bbd861fd6e24e24ea17fca4949f6828feb70f22dd42c390ab44c8992957e24f2f45c2c62e5165eb77d8f916f292c41df232dd0b2fdea8d8972fcb7a2a665b01132588992c47f28e5a0eac31fc2b49561bbca294a21d171861fdeb294a88ba0d624caddf60c72f15c868639b9217fc2c8b831c9c75978577f87585a644389931ac45287f3ab0d7f39))
(br 138
(br 54
(k 8 17 0x294b12e4991569b1053ecbf4c817e82a42574c8952fd7258a6d574342c099a8cdd42828892644aae5567dadc3fd325cbbc41616514ff2e562544ef0b12e66e3d62f0b0b13c9125cd1d56142589e450a247abe47d956b95ba0c23e8baddf62948590b3fcceb11de3fc988c73785a657e0bf2c96ea510b5fa42991f24c4f585879338b73bc5ca630b10b5fbd4ea9508f9fe674d8674aac5573922e5b939528fb588f9508b75c8f90b74a9628909512ab19cae55625c96aac3fdde85afc47d6e21cb777bed331d132266a225e995b8485fe7aa6616c9)
(k 8 14 0x2b4c919255d0c64d450b10b8297e414a158894a85862c45c9d4a525556ef11f7d85cab60a2b592b7147475393255645c8baae860a51d67264afe16173053ec7c88ea5652a11425291d4aaac56b256e28e56d253916eb916e61ca5df33129475424745b957394a85bce54a569932119219255c5e1614a8715ac32addea307caacc9588c92527c96e649d5420ff2dd42c95690b3fc5fb0c41df6b74a9fc484559fca3589322c506242b7242ab09c94556834a8a125477a169916e156952e499a38ab1569517e999cccc619422ad327f3a85ba16996487fa6cef20b0b07ba1890bfd362429985b24143373fddec323e514732e6663fe423fadd5a79))
(k 8 14 0xb1162831330110b1ed32c913355849d07a09f285aad0695272808918574b8f6996488925d2a20ac919261c8c32499a29ec1df456496e9756882ac423cff5b98655a54a5264186bf3ec3fe6291aac42d5658a0d2a18c5057f0b1f6b752ce43fcc31f6b7112ab4a877c44a08b72cce54a22e77cb493a2efb24e77c8c25eb6988b77d8ff3bc50c9e464b4cc744e47d88f5f8ef55a654b0114224e85bfc5ba16654c94d2c43da169982b24db21)))))))))))
(br 119
(br 93
(br 138
(br 85
(br 137
(br 91
(k 7 10 0xa10f54c8f5509cc50836aa4794aabc948a4974932b4953c89522d521fa4d61f532ae4a61e0df5796c74909464b6af0b4c9f4153414a4ba0f6950ca2ea848ca3a3da167d518950ea17cf24a4baa126294a327da989497496d3df691)
(k 8 12 0x25af528e93abc53a442a72d48896d4cffabc6c2747924ea17a9223d4474fa1f52f5f8da8c508fb8d83c9dca7a1ab450d4e52c4893f1b4b85ccac54d724ccc6ae048953418d93a4d55f53938bd2061ed428b2329d26a2e4549dcf6afa3bf45c9222460624493ae55e50d417a8f524542187033d439922a11232d4e8a15684ea0c810f29724e4b9f2915e9290af51e82618af2bc9c4e9dc5c9534a451d069e973eb04a194249cfa1f55215a1ecad4ad0c3898212671306f27d5c896d0ca12e5453fe9249d2d21e146879f4f22bf1b48cd6323fc4e97a50d1c29e7d878af60893af461cb523351524895a2bd3e6183eaa4b9244f659948992f47f8790f299306be5b2528e919a3a745c9461472da5c2e6307))
(br 97
(k 7 10 0x4e92b11256274a394e9588a0f032067d9423e85ea449d0ee79a1ab43b8a11e4910fb9b8af938ee7d908a12529182b042a8fa20e7d21f4310f3ece4f21e460922284da444f53cd0c22279578c11e4ee7d908911e52d1fa1e50b839f494a624a64f4382a3c1e452cf347858bd284479423bbee4e50c25a829f656a1a7c4152d958f50f26ba193f85a3e0ea3)
(br 92
(k 8 14 0x3ed0b46c3052d1e439c16227a84ac44c123e162bdf615e7aa547aac63753088a9c778583a8fb1110b608faaf82842c7d60a2c3e8da1f47a95e6d31a657e444af2b56209f1de97111321e51ef508b3691eaf4ad0c1fabf11eb13e8fd4a95a9310742c859de5a20e264e645ec641c971de9e43e4e7d14f49e9642cf2958888ba4e7d4b4244fb1b22e46e0e8592a79499414b4797aa8c0db414b4a9963a39ff394784b8ef770ef4f51907304aba0e9928d7e183313fe0a1e51b4dd2b0793e89ba64a336cc56303)
(br 87
(k 8 12 0xff142f93f49c96e4c899a58a9a0c8f489fa9508f1f4fe264da2a5197eac45baa62367d2dc90a3d26444a9a228f0a1246a6c11523ca0a58e42b741841858ce51e5b982792224a97e5885d4463aa90bf3e92a48505498b4a54e699a1c2c54a421e562475272427302bcdd17aba4e8da4d324c494d0cbf26248885d8d433ec858250ca1c74a1c144dec609936c7687215bbec3c9520ea474daa91e56e475324c60a305075f8989614a6874707a9ff414796e3dcde4213b431f4a90f254a3c0af373ea656303)
(k 8 13 0x2164a498ce607530b781bec16e9316f037dc8425df62527cadd4207dd9d6e42d1b83aa4993e65a0f2970f2b781a8c90a3212596a8df21f228cf95eb04fd7d83e57a950a17ca8e372711b16efb4190b3ed7a1631b4982de6f6981bfc304b7a99530f3114a8284be594fb1190820e43d1e79889f5622848b9e445cf27d05ba73537ccb54629c770b71de96950a1b05073eafc838fab112d8b84887d548f216f434ccb6ae1dcb7879430f9266ef2d4c696a3859113e49915348a6e1fe1de167c9b45ba46969513254ac4949294e53245d5f2737749c9d7ca8e36304a1a6e0ee47a54b1a392c25d4641cbf25d3225d834f3fca98c19094f51a44a9841e5aa0d3d46506425f97e06f5)))))
(br 125
(br 91
(k 8 12 0x14d4e4f222c4aa4c9ca431d4cabc24d62cd0b1286922c672c3096a563a4cd5e3dd8620ca113351d0a1f4db4d898c1132369834d25a910c134890c7532af1059b8a1254a3a6b0ccb29020c937b91758cc55e20c32abc9b07d20ece4da8c57ac63a5048ecc45ecd52926a9891d94a4c1e52653d061b5364c5293e9314b44b4e32948d4e26272f92327ca441e526b123a9a89312283a988324a659b1b2ca9c89350e421e4949a5ee10ab13dc54e061e5269b9887d0794d899244a926e7957c863a122af3049b9e5050f2b16186917a9111724cf2b12a64191d8187949a659a8f26e2bc939c89308f6185ea16a99e5273744eae106af15e3c96266a4c50937578851827d336921e4cd5ed344d87d2f4a626cc62bc8b1f29c9e52757999394cc98a66bd049be66698d5e36ff)
(br 97
(k 8 12 0x15f4a47751cf72563ba8e242932bc3b921579466e4a5452bdee0f257cdd211264855f3915f29252f9a1ab451a42828ee514630f2bd14729a3921262952c439c1450ab41247982a3e6e1432928c9884943ca194a15ef11054a85133394d58c8999c9da389ac4dee5264efd07d1dc835789120d424e8811dd361fd46094af68696a448107c994793b8a94a542854f86f06928a521e494a84eb210919b973050a6c9df29cb351ec1)
(br 79
(k 7 11 0x8e9731114528e2f1b13728e2244cb90f7478cf537e82528526626f73fe365f0578b933d4dfa1727f98c93085266a7138d849ae5469717a9692d8b846cf25fcc4bd4d8a99cd5e3dcbf20a7b97f112757245d2746c90a0a5fccdfe2874927433953a1896d4e36851423caf626c1)
(k 8 14 0x1f28ea8c4b04dc14f798a3a1427366d4c4d8b93f8b94b98c518519a5533e5314d95e147493e59abd1724d851a049d334b931ac419a6719a5cbdcde4751333488ae43366e89abcae2b45c8c711588304e6af23d7b0b242284484e6af22628553398a131d5d820e6af05725e9e15ce6a18d88bc6d620f9aba5c8f11e26294d3d2f1b5ebfc7b89cc75135681b4a398bde2246c25d463f51b4dc743dc51afce61e536146bfa7ae4272f77e93925a9cbe636cd131a9856d15312a6864b48e8328f34547687394c6ae47498bdc98ac4cd8dabc8d8cd2b4f94a47cc6e87278b84bc84b119a26a4c62666d5cce8b8792c4cd4bc6dfe93))))
(br 95
(br 73
(k 7 12 0x1fe790f2af0f533652a31fa7a9fe668f533546a10fa429330fafd7fac47a8732bc7d0ff3e9c60e15e7f964f9465fa3d47cb35469d19a50d5e3d41ef4341e16af3366e05797b3652334af113978f720f37859f53a44d030f21f53a57ccdfe990589c4a2a669d83817c97cccea55d333ea753215538a74464e2275327d7e8afa2e79102cd0f29d043668859453a21651223173c9f546b9)
(br 79
(k 8 10 0x262857ed4ca31461cd5350b3424e631fa87d4c3ea8e22b90cd2e686099a1bd4b1ae5470b085cc5821821e5332d2859a1832d5c84c8f260d5c949524a499459073c83cb3582a17f8ff13242a8c8b9279481e53355505ff070ff3c9525c89d2e4aabfd32c17accc3e8b915220572a313ac10816697254e6299968265373115207b54c1e523fd327d4283a93294d0dea1834520e6094941cc18294b55d32ff0811ec7d668b49eca90fa7aa160e214cd60ca54313)
(k 8 13 0x44d42cd22688ae4276628e8a10f6a3669722e4af3d51d2627a9464c5727b99c5c28d36578a16684594628cfaf50a9a0c8b28deacd2bd3a1ea45942cd26c1fc670fa329ed0731abe6e28c579f418c5f9689c98d5e3d4af369827f20e7ba2c89a224b5ea579ed730b0f5418a4d4c9b20c4e49b7a88b4750b5789b5098c14d5e7b9993109655d4b3da86264cc9caae85cdc0fa5ccdcce5392f2f81bfc2e44d8f55c84c9727b57cce2e2047a8af838af4ca744cae61644c3dccc3d83dabca189842c1606fd08315e7b998a189833a5f3781a65feb1)))
(br 80
(br 97
(k 8 15 0x103a99fe1628544481ab4b79b98c88af42f61e4460a17a7bc3c88c16a67f8a6adc2f90647a4e40d3350cef070cda0b048297b119b83066a23e0b4510247d4c53a0eff16e20ea1ab4f25359a484f7335833734d241ee759b895d160a1449b9d53a484511419ba93057faa493a967b91d22623e87530b73de874587be49791392893a3c939ee9d7e8829eead0754c616b713185c1e6e2b466c1c97a96b70a77ea0e55d4b5bc4dff1924e5190556826f5782c9d825b8a315a6090b0511e51982cd83888cdd0f06560c165630482adc95905182cd9b91e060f63bb0496a1eb728e275462456e1947d6091c56842cb487a9c87abe0e3d56e60d3c2156e215829f898214c198cdc0a342d7d4783a4a60c4def29)
(br 127
(k 8 12 0x669cc1eaa4adea693a0c839fa5ba4c484b1182cda48cd949072dd2120ecd13220e0eb1b4ccc569fa5e9210ce3db34348fa66cbd3228e98a92995882ecbc17683211494cac56f0312f2b7079489a96242c1c33bf45e95f53a483c983311fb49819491822dca627052429289320e0e13b7320e5e0f26904298d3e5e926918d92f4c4b120eaba4ca593f55d26588932c5fa7b0a5c1c549d53e851262f4934bab48d95e12cce4a4839ccfa19a9749a64988499066d2a424eae79348989cd293e8a99cc9348ade2719)
(br 91
(k 7 11 0x4a53346d031198dc2c42cda42a3c40e5e909033060a42dee5720e82a528184ce0b378594b2c488aa6f78d858a0b331ef03a2abc43d374c89bc869243df243c2bd2a26d4690c0e531d20a2642466aa089127e5e3dcfd246a7198d8691f52194c4c9b92d243375488dcb5f21ee2965d4882e8d34351c6ca1a6e51a427bc0c1335336c4e52f5)
(br 79
(k 8 13 0x43d638b9cc7ea4e88a4c93860c1536264a4a52c1039937219a6928cbf59a4a5eb531ea8e8f53347bc44c1a984dcc483a224c952f54766f0b0af3347ca52f59288b0e6af7e839abcf5117a4a3222caf94b360e4153126e1370594c9cf5252cd60ccc1f27ba14c19393752cb13dd36304850f29489121632651ee73579293e4f7223377a9291220fa49cbdfb1966c6c3f52f3d90a6092f04cd251940bf4c1a992f10f3d922548f542c1c3a8734292d32b065203369afda9c663713)
(k 8 12 0x132973ec4c53d138c846e334f25a46c9d8cc4d7a2374f44d32cd23626705988a38e8a59ee6323b335794b3dc94a8d0f12a90cddea0fd39d4c94a8ca48c194ccd1b668f92a63049d518f73e6369b2669bbd44dd1b4c933a48879ee52cd5e93313699d2457be56317107829437b88295cf74d9218e87d8987bcddea03da0f6939cdc8cc6d9a13a9b047a666e7cbd4368634287b4eabc4cb3562264c113b132569287ba3e6ef507f4c8a326632cd5ec2c1e49d4ba6e7b84ec4c4ba8c9497a4a60aad488990ea4893aad1039ba3a939ee8f4d8992524a5330511b8cbf4949fa23d32f7668a4b3444636f50f74d8f77a99b2d2229399b058b91b1ea66cdc4653a8d8cd2b66e771ee8e8f77aa3e1693)))))
(br 130
(br 127
(k 7 9 0x12928294cdd55099428bd2e5822bcb97ecc42c447a14b9839fb491262bca4a52bd358fd253070aba5d265457b2f3e87e9825b98c4c4dd316085252f331534c95252573377e84b9ac3396e4b9f44caa65ccdc4ccc65f03)
(br 92
(k 7 9 0x12f130df1742c4a8fa3f4991f59a3cac441c993065a266fd2869487598b055e1e49524e4b8f27d88a7c2934d83893cae2224e7d0ad1f65f1315b0b378fd132519f448ab52e930913e82928fa6c1c81ab498b043e90f4ac44f2c3)
(k 8 15 0x2c4182889e6a69f146b716e934cc5bc0c23d3260c2c4c5325148c87988d4c4b97b334f82a479a9cac5195a9149c9c0e749183318b89722f073053e4a44c5493cd156e0f298ade061070730616af216498fd3053e29254a7c54ade8a1222b4fa9320e60a7cb794c4c518931fa60a7c8c875174651f652b748881099a074d3ca3d621f48313f490b73993641cdc5b89b20c2f53e7d97ca4a98794984fd4e661372f16f6381a3d32cd0ad3c9494ad5227c91254ad222a19113eaa48c9966e24488aa4c110a3e922ad16e8883eaa491568a1a5a9160a0e5241d3754d1149c608c15696221719489bc27e8a1cc9f9b9e51ec3)))
(br 75
(k 8 13 0x1fa889f444e5226681a27293e87aa3b034cd1eb70cd2bcf5318cd3d4b9518a4abcf599c5c0fabd898cd13ab9113669726714654e267d4f8bd2bc46ea64ccb1c6d7acd1535787d5e8af0f73eaf653135b8a9a8caf25eb90b9958fd8db34246523347d0fab99788dbdca0a62fda9c4d262a6af19a4bcb154d06bd1621f59a930b726441d1b9aa5297a4c5965ebd3e85e89d429335798c4dff19133669038e8bd89866d4c3d6365ca8d331469899abd8b91313a5c922f70facd1291331b3e8669f572a349851ae553093488f51024cb343e99ab951c6c53d9a8e9492bdea98ccc5caa7134f8819f498a54cd23a254f58183492f4c9f627291821a47cccc66a8d2a226998f5519f53220ca0aa68bcc45ea52475534c9f5231b0998e9ea66a3d6f2d)
(br 135
(k 8 12 0x1ee66a275318c7b1ea66a26bd13a47ac45e8a1a659a23cb111e997ac2c1223dd13549323ed4ce64743eb35139482a686998cda9abd1eb713a41c2759ac11ec44652b7aa8fd4447b41c4b51194adcfa0b7a9d7c4eaf6860f52f53acd17ab147b0c08fa4bd6a6146f55e87a972a358939998a322e7aa3c1ee58a3deabd14357888bd51e334238fa3dd1ef5a9a661628c22ea352e23530af11e73a18b951c2c42e4a608cd3d4b983ccca9c4d3e3342b4a92f4e74524299a3a4cd0366a3d6e25488a74839375b9f441c7baa6aa47847bd6867511e7b96e26739153251f343a2847c1cad305735f25a13748ab49528aa7a18fa1eab1143a2a4e29ea6cd47af58679)
(k 7 11 0x11b66a26bd11b2464e578f7668fd41cf789a4c28d7a2f4b157a262644c946bd66c2c85851af63646d0b5789697a7d0fa4b52329898931332d0fd34962af11e39af59ab713185a261fb313ba4e0cd99c1e522dcf722623e4e7bbf6a6c315e4992f4fc5bd2d7a8985baf6364952f122b73f43f56f1317b1ba9a4eff))))))))
(br 96
(br 135
(br 97
(k 8 14 0x27c829253ca92a10835793e085a29e54e810bd3d52d444419113d9f2a4a854e9d0a12749127cae2848b27e0e1029d0f2a10f950a454eab0cd414d27c92115e7c9ea66a42750f96692d2d2acc94f2bd0a14d4489bc79acc148e2848d52466be42360a484f53a93520b274b4a4ab3254457a794f84ecf532b345184ea0c7a9959af91374855e5153b4292d217255e8a77a9e6728f105478889ea794154e40d1122305938f51074fc165ab90cdaa8cd14313928a726c2348e6b2860a13657142af066a1542a71f650ade9e4d49a90a1d48d2167a6b046c96065ea8c5e95ecd9c88f11a6b0ea3290afb0ca0b66b3a8cd42a853e234a1106468af3e8a72dd433b08588bedef29)
(br 79
(k 8 12 0xc74312950ccc06f2aa3d7aa324228652f308179a6c2ac7728aa1a187910750e8b0599abc939059994611b292524164f1179ae426caf314a18d85793a63a1885cb4bd5189910b291371710a4da9f2d2f4429023cabca199894d250718a50cdc9ba6c4b4a194d3c2049d4a4ee6297210a32ca5432779b341e47b9689d9584d9e63611f2b0f31b518ab2e43c98d270f2afa183c942cd22ebf09d9aa8c47973059991b19a2f9372d26e4dc8490a0a245564e8a0c15732779bd49487ac95290f52bcd63bcd5561562ae93251572111a2f5565f94329a385328c42d0d2b1497ecd45266a629ea1e60b2d0e27a8f5a4c94509576292d7dca6a63d4a49eb350cd3d6832d1439ac84216929689b50ca5e713)
(br 91
(k 8 12 0x82cb47b8f741c6c82ca42c30ba1885122c581c84829ee7daa654e86416674526a928f318b3b908af7c897264a11429b083629f6911423ccca41d570774692e50bccae7d948992444d64215e527d55c4c1f2912a432a5a991327ca5c9092d7ca863606d2a5ee57a0d0347899244518a926642899f556f507920d3213691234539364ed5341a6441879a14d625c836283cd2e41a64fb292b894a9c46a8c9ca6e94a5cca0794cabc7b8839cced1ecd)
(br 85
(k 8 10 0x1dca179ca415d425e8ef35121415e628cf35e92525305818a11f2bd25ca789a441ec571070ba190520b290ea62c8527819213e40ae919a97626af1464a5278192949de613788bcca3146445e739a29131e6899dc1f626af9a8469760ab91393a89c9b51e1743aaa4f90f21f2833aabd420f33925ac54c86b2853a264b9141909473927a51a26f9488244ba792563daa44067a9a83dd265a226799467b90a6442c7b4c95250446e7b0b3cce4faf5)
(k 8 11 0x24431abc51ae44ecf69987b5191b274c6cd0a4a5b534187cc6d463e4c62932d28c57d0d333dbd41f4a1319723e5216681e637392373514247c945dcaf2388f539032929eaa68315f432bcb5eb0b14e4d8348b650ca49ac862612e9d07b94a859a4d5055c9392364ecb41f4a18d87b4ec85eaf3153334a98f98dbd5464cc8326651b344193599946f53d87ba3c53b34539424e84cc14a33dd1ef58589b44ccd3d5e6bd)))))
(br 130
(br 123
(k 6 9 0x2a65c97b172a68ba4215f31243277da7c3d6424ae8a33652b71ea5c891235692a2b4a64b9988af90c2c4ee4e13e8d24a90a44a99b846c452194972c3)
(k 8 14 0xf31e6bd0a13ca52c314328e2e565292e498c5e66799451ea98ae4978409437922ca6269f26e478f37f87d9e7373fd224296e0857fa858613f373fd1a3cc50b0c34832d0c93a85e695a7e523ed0b3cd292ca3993e8f039a866679bfd332108ba269f242c3488999f69f4688ba4e57c4457aac1e7314d95e0e679c859b3709712c8d8985091b33142f390bfd3216e1d556af156c30d246a4a1a642ff5489da344bc79cdc47a633b46c4572fd131133217f89395e61c855622691156af0835bb344894e21542c39487b235721325ccc461973111522ad3321b28991ea66a161bc7961a3c3a91a3d532ab13328f3129a2368f2b08f46cde42ff15e669fe4dc8d61ca43a8f346ae48e1fe49d562e4ff988ab2de531318623573110b79493729c4daddfe132af26e2be869155c84bb03))
(br 125
(k 8 13 0xbd94bdd131564697b1b25e15eab11a9f11ab78d89f08d94b0cb77bc44524b97e9297b8334b9a4bf42bd3e5ebde2e1fe66add570cd5b8b94fcb45593eaf0af94af636334ff40c9499abd1feaf129578b92bccd96c5eaa650af7e857bdcfd8b8fd1eeb988827d865bbdcfd484908f73f6931709f899feab8b9c84b72429f579295ec6c558f75c83c9429f57c468a7504a6072144586484618fa48ca6267f88bcb59a186133317bc442666210b4ea659a275867fc86ca1f22a44d95f4f4e56e49c93a2e7f95e794fc6c27e2e94857a269f226b7252c388bde8a850f345d3e1294cadc81aac27cb740e5291898f722e94c4c1171320e3694adc4a441c8542ab57825a998dadd9a2bc4f94257c85fec5)
(br 95
(k 8 13 0x5c87e98d9a3f6662e52d89c5c2e42bcde06274b90af26e4b377bc2c44dfa334f590bcc44c7abce424ccf30fa284f7137e82629b85c94494c597a1626d1b2181bfc858f58991311744cf346bfc45d1146ae5fa28d333cc3f54296842c04fd142ff99850bfcfd79c5d0b0f794a422143f5253bcc4c5a49ea0f390bfc7ba432950a5b1366a7c7984ca84af26a98ae488a5aa098a9a9f62649d2122caf2e4a0a167d23606ab)
(br 85
(k 8 12 0x1f2a10a37caf5110a17c98a3e83cd8a7d96c4c798911f45146d5ba36265ebfc26e3ad1622b909f54cc6494c5514e6245069e84b50b3fd52c5908a14c53514325152c518b2d89abc09185cf4f28994644cff13a3ec444ea7e4227628ea701276a993f130c59e84cadd470b0bef996bd48d84b5f26197327518af18aa99088d284911f4314faa90fa6295211b355ccb626fd22292846bfc2858ab2abc2747db2bd43b91ec39082e623551422358611b694a451ce5232509192a42f5a088995e61c941523cc855ec510b519418994730d4190bd65b03)
(k 8 13 0x44cbd0f23d5468987cbd59a44ccd5ec5c899ea669133357af30cd1fb133293340d1e44caf3d4cd10a334af629ea564994a4f932d3c51ce636b718a17a62c6d5e7a8f53162641d1320e89b159a0f24cd9a519eb1b44d729f079ca60e85861c1c57c5c6293b137e8c354c9d18a31627298182ba6c85abc29e16cd0a3859f2f51368999abd146494c590885c855e2772515e39b162628d213e5eab71314d921579ea315073ccf589907107acc2d9a9f8d9112067f9872f09f7a82de771b45cf37e8f37f8f324aff13b579257f85d505eab724a7ab0e07210f524aaf8587ac2d3e41c7a92942c450b61bdc8b9fe1fc6f15e16485e61e71b45d0b5e91746c39c2c8d8ff90bcd3e10394c1d0b61b366ea1))))))
(br 126
(br 124
(br 141
(k 8 13 0x1467b9948523a9513a2dd0a9b12aaf1220655ba569e1729528d3e28c9326ca9abc49ae5ee9704baf59a1bc9717266bdc508de41d063352f3b49866d5425522a119a89a5d3e136951314aa4b1310a17a834ab356e2769322649a5c4995e5ea0c4eeaa44c9512691a0895a6a85ff1925a4cd2d4f9354b4226a7a0d2a46922455bc3c12b2d4d57250ca344d2228c489417fc4d3e1c4938ef4b0775ca8ca184ad0662515254d54262c4ce6ab13e2e84953aaf0d68524abd0919a8914ee4aa1142c5898a12bc8558844e6aaf2e5eec9)
(br 137
(k 7 10 0xb927452d42ff1421aca14c53a07b5f91b315c8ab9ac2feaf3124aa5a85ff1913a5b84ea85870f15e5e90a4ec3aabcbd1364ea14d6122a727c92a7686515351fe4887b4ec941864a48a154262b248897a4ed2549d31314a14593113ec32453a2ae3161f3b49d5eab)
(k 8 13 0xab142254cd47c642c5922c557071073363a5253d13b439389513a50bde5b0f0bf7f98620e931625fb245fcb63a1fe5cd54a105e954f7aaa96c924e2049d23d365ccb62e2fc12b2755b0cb9888f71471575393a8c11f172dea69b33423e4e284ce5b956c3025cbf348f72d8f749d552ab912a428bf9381ccc333a8696ff8c95311751a44559458b9439dae48ba76cd28645888d0ca2a853a12b3d96b0e1f2b1868e8af12ab98b8ff4742e53d35963176489b30caf1366698657a3c24d365792761a744aae6322e52d2742c4f6af1922bc57a762e9f15e66adc5b95e1628f4e9924b48ea8a9d50b0e1f33)))
(br 131
(br 97
(k 7 10 0x2a47fc644651e153337f93b5cc145393e9c8469433b3991e2575f2f44188d2854e47ced3a12a82a3d730f13b27ca723d3a13ab113f055c9337fb2493905958b911f1923264c143b91957ac6764b49d095969167728e3babc4b6ae93a7e26ab)
(br 127
(k 7 10 0x6497e5090520ab74185fb2421692a131d8c264b95fa0a93192163414ee331b0932c48d11a99273175f85fc95924960b331426488d1f4a1828a88b957c16621f4a10f69da14349924b192415528da088d2af3b1272f2aea595782cc63313)
(k 8 13 0x12f4ee329327cb70a12769213a7b54d148c91923264ade771b25a98a822374154935648b18caac3491a414f72b90528d564fa5e1035b9569522e46d3246d0355a8e3a2771b2a49916ec91261273b8dc64649314ed2d8caae26912661627bd063628ab70ab8ec0c3d93121f3555c4e8e4144dcfa47b244150fa29259b88ca8454a3283162c98dadc8ea0a4d6262722a9f44c9b45d58aae7616333077968ab8cc4e2eaf1039b899cdd1b8b8828a15fd1499cdd1b4f93941423637195bb349691a127175f852e5aa311abf22e98ac5561472d2342be2e4f89d49afc5f9460fb2d89aac4997e1f626c99a91724c9f13e970f640e5e8bafc4065a8ca864d51d4b5194794340c2dc4e62ab4a8b1c5c4684993f353ec4c9dc6415e9f276ab89cc60ab9)))
(br 75
(br 152
(k 8 12 0x9d2e4958b981aac40d3357a26b727693a261271349d72f3266799054de068e8f38c95789bfc28e36818af2745195e2659b1b25eb94982bccd4ca331b5b91d4651b7fd3c8e84aae44de06af889330ff4e95f531fef38cce449d464bea64b49d1fe5ca4c24eafcb572a39585793b53173053fe664bd331378cbfc4b63288c9de61e6950f328cfa335429919a28d333cd2b190cd328f34aae6360958d8abc15fe69069245e63fcaf82c642bd562bdfe4b6364ea642be6a4a8b3abf2d2be0ab989a7ca9a569d8b91f620d6eaf172a32324ed534c972938d89d2e4992beb74ee26f7)
(br 180
(k 8 13 0x1371732f2a629e935c89354d9b170938bc9c1ee58cec2b49a9f5ee58a4c589ef5357890b2458c65fe13ea326a935cc6c46d2724e92a360d2b72ae433b5789dc6d720c9264fa4950534c85ff0309d9c84653b39236697f8a4c5d1b04aa3e77195c826cffa8c5d0f66bcc7fa763262e4ed2f3fd322dc8d3243ea649d0993eaac628699287d2866aff07b2366ab92384292aaf0a17fb34349056492f09d3fe93354c9f44665e1927d234659a89913a7b96ae53e1f49ad4c1ed3a5cc5c3d8c95bcedef13)
(k 8 13 0x3fc8f524888853150590a644e9562dd3646d224cc5b957135799a24d133cdff1907d89858c6d0322e5b957135791918b217fb240fb89d266a4aa0ab911124d726692f7d89321e8eade6623ab781896ceccd1194ea5b1d79881c74275e7197fce45b8cd22296ae62e2e54628d1b13a7b2829aade26f712d3dea613e9914f27d42c98d95625a99165499564fc641bc7b27d0ac94e834af479b244a90ab74d84e90ac908cc6d32554c94653a20b2110590b2519509f432626594438c89f45827d2b198d9a5fe49c3fe4293c0c27c9bce62f330fb4b532485928cc6ca289a93e9909f1ed32593e853d6e4fc6c4fbfcd313578ff1274ce92908fb9cc5c3fe931346c4795312a50c4dfe13e95216371966824913464c3051553ed265793b96a360c32d89a32650f64e5e64452d1ec79ce5564452d4fa55734d)))
(br 152
(br 61
(k 7 11 0x79c4d370af3366e990b18188da07374c89511b4acdd72ab26688857bfcab1fe992e626bf0ff8d8831febf2ae26096aaeaf1346de64bc7bcac558f741c6c7f9ee5b0ee30d4e7ba76ab19069206997f81435779bfe321ccab2324cd343b94e5b8992f1727fd5caba222fcab89d344cd037fc8481cdd161331316789ae65a40c2fcababa8f13579ef05)
(br 47
(k 8 13 0x6196e12a58ade367f8c34ed541fe4cc4c2e4fa2e65b2b4f9ee30cf741c146189923d6e232bd10ab12367ba6482ae4ab8f39392d24cc37ba74de0af4fa54bd274619054fae4244af5b882cb4bd2a6af4fa64cafb0f749986415134f9373fd6e414af4b489bdc5b93e1ef357dc6c42839add5e23a8dbcd9b373fd3230cf309179a7cf716227cb7a59e628ccd3292f3a9ef550b224cb726e9f30ce67bc1632a113a22dfe5892f12d1325ca766ef34984ca7419d42464266af1342bfc3ce22b94fafc8ea220c32c4f34796e9541632244af16e9bc74b126e4b5119391346d5e9f4c849d46650f339c1446c739ba4e3ba5572ab)
(k 8 13 0x933cc5b9263fc58ae5e7550f7498955ba0c3ce262dcf39b85551d5b9e71b16e335e67fcdd3223646d6e798b17fd5632a10571365c99c4e97a773de5e236952e49ba4e8f13a5e9627779888a3c47a74b9618163553de32137554cc6c4d91b4748dd4d5e61a3d6efb024e2681a65fe3fd191fe4b66f1d13a39c4cb109d9ba4de6bf11e2c49925e58c645396f131624ca2c81a6689abdfe14ef30f39ba4e9324ec32dca98af7fa64e6256b730def051621cc79963554163220a9114e732bd3228cb1235450acc74f3478f33ba5572ab)))
(k 8 13 0x1f557032571145d1911950862aa519558691ee7d64c6c9ca3688d144ae322acbf8b89532636b9156649452e60a4ae223cd2b8cb0c284992e57e4860a4ac2865e254a19dc6e32cd17e4ce0a18b032fcc91e695c16428d8a99732b10a4ac6c4990a1f542f38cbfc484ab9ef415f83491b3fcfb21649452bc409a44c97e2759245d567d12ab996842ccc54d045cc45510b997a2caf10216f549327d558955ccb60a414950b9648af418af2e5566b04ad2faba5abf4a9574be0a116a915e992c9f46195e254d221495414fa66a863313)))))
(br 102
(br 131
(br 135
(k 8 11 0x9b8b97acb43d4e69d2bc928a12fe531312d4ec79488af4ec739b919132f94744d559556333b8d8951f44a932830999da928d948730589335999a8eaf11a4742d9ea81a353258ced1eb7146276184f68325404942ca4f6a157821543290f24ed294692950a754e234a3252854f8a4c152917a8289d9487a946bda3ccc94c0c469625791d4a519508571d4465423c9ec94a728d4eced1ec308d284509e63a26ea111e9996846a74790f31d09f9b846a3c9f2fc974ecb6722845b91a2fc9723c5b4c822d3d374f82e90a9f265432d025eab2d4fa7652f3)
(k 8 13 0x46c19d7a79a2e3cc7bac881907694cc951d1e67b847b0e07290c327eb226642cf3b4cdd1b4c89f45cc326ef3a484c9ecf322679a7c42b0e5245c89a2e9f133244a38dadc15d32515294fbcd2f2d1fe4a4ff44c23e6f3b618c313a830f65ca53137b80fa41af5462c676b713b898852f4a148bfc27e665193328d422dc5796f3328d070b8dc64998b125299798a71069ba3d8644cff1fe948859bb0c4c97294bcd3e42cc37bc148587f799337f8a2a53130a1998857fc9d3ebf))
(br 124
(k 8 12 0x1193ecf717e30ca2c5df68c850cfb4ec5d0b30e1ea31298c89123430e5699a868f4a61eb70859985ea14991324c50b174889c89921663175189311a488834aadc4f9265ea8c578933a8834aa6416e6b23eea4cca312e919aa16322f44b54e992522f67296c5c969ea0f3354b6169f26a2141c69e952665a106955788f5557a11b35286489332d7aade1e2f52d17a2f499a655eff0ee4b841abc977f9452ab314e451cb62e93146215354988526a536669ca5499578a322e9110f4292a99968851314b69e955eaddf71b)
(br 75
(br 121
(k 7 11 0x7dc5c949727dc4c948f5265730512d4793a16e58bee024b41f5329d8989ba844c92650bedfe2524a53ea12c413fa49f49fa85fe0db6547a660b2102653f2927301969397dc6c96a429492125b291494b4a194c4d3e2751b23a9d9eb2d9c82053e27cd24e4f24ccb44dc26d7b259ca76d223a94d252d3d4588f5595325f2533b44e7f0f)
(k 8 12 0x45c285191ff217d84fc65133dc3fe66b1c860a4ac9585ca7e27050b949bed472f1ee8b89918d217f93e4989f5190543c2660aff9989493a7fa6627250a7af6020853e98b011464cbed2612149bee2e244f50b9465470122e4c9470f4f89912690913abc65ff1b04a5225888f4ccae0a44c99c15fe23c4995eff7d8a6c4dee12d2be6689ca44e6668f8784cbd41a49194c0424c31a14af0a34292521522bd4ee022275715e49c85ff19062d3d134ed0a5797a7ac3c8c842a665a18a99498b12655e29b195ebee36b7))
(br 152
(k 8 12 0x11b0f2f32068588f7988b8a785c84a38da647991b4c91b12197a169923690bce073723612d2453212335429471b85c64858b9819251ef0b13785a5f034c89b9724dd330379afc7ba069090b30d175188f2644cc5e361624cc85e64848ea2e8ca3c9c891234b12f63240d2d103aa9b5331b5bbec5c894973132525ca170348447bdd321273dd02398934790b2f8f73da664a4dc266428f4a56e132949732703d8da8f4cc85e705)
(k 8 14 0x24c20a819ee8da852643d868f0fb11942df6674981a69a5ebec94c1586a311b5097e29cde2271908e37a5f053edfe0de1be0a9ba8449cf78ca0afb1eebf49a64485f65f847c1482a42fb2fd4646ca4c951d0ff416923fd332120682a1f2950bcc42e367ba060bd8dc2cff3dd03418990ee950ee39a34244e64ee3694a0c4c95e8f8792b495211ef1912246ca4948fa2351e9982adc81a16206ff42d1b20685bce6e4bc09141cee36b709da0e370b16e4c8a72de36ff3de323dc7f946244b15b87fa6ea1798ff11ef34cc860a142f32657e0a78daf4991054a54392b0c2749ba84ae2c4eef311e4687d23d221e52ab78784cbfc7f9471b3dc25e993cdfe4a4519ff198d94713261a9d3781a847f8ff509327bafc4087d478479ff215097213340dff214cc169a7b)))))
(br 123
(br 97
(k 7 12 0x1f7572dc4ea8c9c8a1948a7549050df0f3ed46263295b9b44461e20b1181888cb4466229d29b29899ec8992d858a1cb61ef90a99295140e521e4a9214889527ca753722244d0b29968989233744e325142348354ca4b925a5cc2e0a10a89c6426a95214389572450b2d89ca5924b4418af2868f2913a4450a5396e07d41ab4850c92355250adc35942a794cee1f07)
(br 92
(k 6 9 0x23ca318c9728a96be441d313d6720de48a665b0b14685a361469d888a34b89d7c8489467ac2c85c4e0e9f085c1d463e48c9079696c5fa8c7ca0e88d153a5484155a9725af923282c1d2293)
(br 122
(k 8 14 0x44488c2c909052a70f47a52b70b78189927cb745cc98d8132c98da448da8c478bf519055b82748f92a372d4c8265231b649b6173121644c4164287a3c89ca56e04ca7337276630b085cde0b0344e4a8893b45d0b09185cdc94a2624616c943e367b11e8884ccb4c943cb18d90344c3486d24532245922273b4461f1b5b92525a4ec4d1b8ba5c274a9368968b15fa768a5189c93a548e2774893e27248d1412f3b96ca4277396489f0e68d0f6648614189146cee5b1b5b92d4dc0a2931469996a742665a047ced232d64c6e1707)
(br 87
(k 8 14 0x12eb11f29917aa19194b6267b1213e63689a228391312a4e90b1110a4ec1d7e0fb134c4f911e216530764847c9454c4507828bf11b4c8a1aa6fb478bf3dcc48da5c32636f98ba4c1ec9712e98d4e36236973e50720e4b897a9a6451d9254d2e54e1e7b89a7c275065f9394b5f2494419272d25b138388f09b36a648511e3d87da4c7b264da9d23613a833d91e324fb4ca44464afb26372198c2c4868643ea6041c0e4a25e232d12e82c850f9d890cec214959689790c4e52050a0c9744c62d645093331969b41534b8f72d89c3c106c99c9074c4f996a4414189ced2e1329746462b24fb98c86362840f6ad909e4908f29c84baf4a19490f7c894c4c7cc6d92851213263641421636c9989054a60e10b1b7ca468ab7)
(k 8 12 0x27d171266d22e928285472940e5e13264a5e94c0e36970a39699210a4ccb636f92325391e4ba5e4fc1c515112331b7c89f1f28521690921246369928a8dadc7da162dc994644ebee3693236275625b896c6e16a32228d8993ed05978852fd0520a998584c9f64860a8f1f71b5bc0e629b14621649a747dd16228d9210879433b4c6431b2627cd156e12a9aca44f89f88d142f487a653e10a9313a7b27e2242e0e0bd88c6c4b88583ca56f2d19213b88a5e524e85b8b743c4eb252f3b8dc84fa2dc949eca2be45ba627c92f2513e4b52125aa2b256e2064a47126a62a665b5310f24c99909933b4b9457cc6c4ee8a46d291295bced0b96c1d2313)))))
(br 129
(br 131
(br 150
(k 8 13 0x48c4cb91425c95e2bc3893242a5e2615e855f83b8a34ba444aae65e9309dc6cbbca52a12329142652c69da3ca37a88ea3d5e4ec214fa2545d488f5244cb2989adc16147ae4af368acbd4b9879410b92e8e31d23b5948823c5f549331d3d4a3ae5463d45c88d475333b5f85797224a7a975236118ab2a9e2e9641c68209138d04b35f89aac51a5e8e89d2ac55a8c3293a50d56bf7abcc478af29c8f3c8a2a6e792a428ea316f132390b295082a4f653a54812e443d4e9d6487121e3b9ec8f0b0cecf71307947a8d56c3)
(k 8 13 0x2b289aac94a270f12f30e4a4757e099559871d156285872987889a5e61ca44bcbfaac744bd2261c959211161972b12fc4a556405114a5870fa2a74578ab618c97a8f530eaa226ab2bc2c5e6f509d508154ee952759212a7755b0e4a2552512a5d2fc176524e8489c4991ec3b97556c9252618792fde60f64cd3c4a93f9298a5d55c3e3a16e61c3c2bd62a08a0c969eab2fe8aa91725788f6196259c92ac4a324ab3847c951b51a46823d4af15e5c9ea59cb0d0e3a5188ea4aaf58aac234798e9ea2c572f311e23d1a12aaf29c476ce588b1aca3cf2c387894bcd1d0b7948b78d956f515679ae42acee21f292ad4ec324ab14bd922e47a85c9c676ab23a4a51d5cbcd7f39))
(br 75
(br 156
(k 7 11 0x2c4bf1211927dc75221ed732f2422455a2bd3b3d857c848da3a90a451e282792e493a824c63a9151aac989314d843e768ea54506772113142ac55e28264a548da8deab7162648b13253a4853d0ae47c95314752212729b37559e44ca1451a7a90a4455a425fa75ea4750f1924a61e9d5cbcc495925063a5044cafc98b2642ff)
(k 8 13 0x8ebcc94901a7c6c9490125e89d05593c85bc4d932524a3ccc93ee3a8785fa1e64c9455c44f3a2a74888a7c4e362749b0a349992475134ca443dae65e2227b23c7a899495225ca8d562bc069a691e531329a8dbd489a362644ab264a910912bc8e795b8bd13ac913246d0a4ebd48da3a9179cb44e862abe2210a214c54ccb442b2636129519924ca465e099af8a7a65ea889f423d32af15e11d4cd3e36915588e9ea57ca4ab0b2428857a88e962a0ceca0cdd5e23aa0c6d224704cced1e1f4af24557655b864cc45889d64a6c949565093a27469589370f29491e8d93b3b4cbd5e62ac0ab3cda498ab2999296579cdc1f5321229992858a64929e56e2849922c4c47d4ca14910469f692989e5e7051254c83ea1482cc43eb156e1f442a6f3179b25ff21))
(br 152
(br 54
(k 8 14 0x1251e62648ebcd7e4951b12f88d166e28b2f7da742b33708f9ba66162ae36105619567915699156b9889374142f7595a45d3c932ab23abf236c97991b1323ca0a8f09949522ab5bcb45b9e616ec916ea3a65562645b95eff0af5b87d2bd32ab82861cbcb77d91b20a558af64adc9291a5b9fea38b1a6e5e990ab2fd3212ac364bce6f212b25885bd1e4223cf32dd671537acf45ba8e5a47479c8592137859ff2528c8ea42f35f81e622c3111a3aaca389997addf739)
(k 8 11 0x5596f254891146d0b2d055adc856488d9fe854cc84132a35f864933219b8909872f7d91b17ef396a74146bf25f3725efb4e91b156a31565fbce5a156a311b4be6e9990d3c90848a8e5a4745bd652f28e97c85921469d324ab1219ba657e2148eaacc310a4aaddf7390a72dcf22153246d1113279c866e07990cdc264b748888972a715eb73ccb5562445165e9ba744893a2dece156b789cb44e95630c244855ba4aaf9bc85920ab4de4a88cb46185ba15fe2448557c860a7b))
(br 61
(k 8 12 0x43c92b25051294466e4961e9d05bc95375591d23a89c95924a47aa262ad8725878899fe5d8293743d051e655d3e8aa923a8991d0bb13978f530de630cf5283139282ad52c31420baa927556af156b988cb495aaa928c33fe6e4765a494559331d64896aaab927a2165694a4ac3061cf52a2bcc32a64b1d0f32dd2a51bd61f3924a88842adcaf079ac8a72de262748f90b0c89bd65a15e7aaa4578fa255534105ba8e62c855e222a712aa961889aa5eb2d558af25a58bd492855ade5b131fe3fc9d2ad862dcab57c859230d13041adcab89a22a91561524c8faa3aad5e1a47d25e99c952b7fc860b4d)
(k 8 11 0x23a92a236524a88d3c43e3a888799870f92911222325e74fa2a748e90f2ae4a23cab3fe0a4751120a2455725b2925a78a315664a0a5fbccb71562fde74fa2aa444d26619562ad3230e4a12623d56af0a355ae43791e42b0e2209d23d32f511e284ab3bb0de615eab0f54751e559756f2d0a755849d1eab2dd5e495fe4f47d8a73155711495863fc88b0c5fbcc949558da22ab5c8950b72bcc387c963a0a7235325ba545ba8c5bb2479afdeb39)))))
(br 131
(br 97
(k 8 13 0x28a9d2a442cb52b4ec27d3a96bcc4b5225493a13b354a51126b2d95847a745925b6105b91f2d488af0ea5ea3d3b359d81429d3d8f2a727c5093a4b4f28f79d641432911ebd1674f91ef39992957cbb85e9e45ea766b5995a8c13b3da755e5149d85e91e8a4ecbd9ca751eb10f25ca56949454ad251e615ead0af39a16772954823eb2af9e4a92153312751686f30b723e220f28f2e4ba0e6af29c8f42cee5b0515e4f9252e44f91657ca55251c8ea6a92a527b02ba84f64652935a9c8e9459aa529f4e8831ec1c485174d650c2ba84f6a7085a7adc275293587d204852fa7e5b13)
(br 121
(k 7 10 0x995592942cb45588b94a5aa91378c8ab1927b2349f94a229d1378c92d28e524dd29828a128e3a4944ecb51908b276761333b1853e98b4f96ca6269124a19251a449b91d559e6720e7252a29cc75522349f2c446c740f3398ec453a1567b20a8d0ab23d331d26a226998ea7c11e9513e9dac9774ed7f3911e2b6a19e5574196bd48288f9d9055149d8884f88d2a27947c75eab9)
(k 8 13 0x5fa0b455792d5c896a64bd0a2a165b057accc2e42155f29549292527b4ea5b134ec25b837a8f54ee362e4a391d8dbd4af23688a6a8ea5a5fa0a58cee862e4f94a492a534715b3b1353e94225292d1d5e3e5ea0b329a2a748e8a12be522be4aa924a2e6c23d87a9647a9f4c538848cd532252b097415c7f25cfa629c4629ea8ca66772d89aac39a76254b141458a0b4316254a5a414b1a2ccd5e50ca313ba196251c6dea2ac94cec8d93ba2885284af94aa44ee360fa48cee521327d0faa91429155cb626b7)))
(br 124
(k 7 10 0x2142f4e242c6c4d43ca6af513f458da229d04aa449d388f54c8f5428b71c49913e850ab265eaa38d85b97261936951868588cb44289d8e89527b1d04ea7cab93a8d2246c2acb77dd4c8b91d5bccd5e17aa32369f28651aac8d8a348addea09d4788527479568852f5472708e9e55a2f546a710a94add8739)
(br 75
(k 8 13 0x44428e9f1b2663d547392362f43ed1b96ae4f5518265eb4f49626ab226888f5133138d8968a9c9e728da441f5133c9178dbd496ae5469f13328d22125968952c5699cccd5e0994e636a37a89684cbd423cee431b89adc4b4f246c32cb5394289f4e92d1625e8bd42ce4475625ea753617b3909f50c848ca4b2d04e632959689f50c7428427e369f9f64212b29194812acafab64ca7e5b134888c87b516229d5c8a49566488f4c8994fcb43489bab69f3c84f9e4ab1423ec6c8f4cc844c83e9371b23c2faacf20fb1b23d0a11dad9f49ecb5225cce41f53e1f5325ca22136799ca75eaf3)
(br 54
(k 8 11 0x172899466f1dc3d4b944cdea72662145794e9939a265711112aa35c8479dd5e49626ab08f9282f5059ba3e222f47ac948288f214ae484a3414df1153b0c4784dca17a9fc265ea9d8a161a3cae13a558fb1313a54992f523a94ae4eef30e6242a179890c6cab12179a367d898a2ccc1631d41c2d1357864943054dc628f350ca42555e24aa19e72150a3d86494799332d4843998679cdc485e6578a161a3c28e724ed1d90c6deab7)
(k 8 13 0x79a222851ec31e6f5186579eaab1eb1b11a56d145e9251eb394452a1e6f54c88292b115ccb43ce2644d4557829ca33993e9cd15862647991e8db244cc8464933397aa149096e226b7929014b4579ea89c86364152919294a332d10a23694c4c94c75427ac85e64b4852f4af1e6f59ca441cde60faf38985193f11222f35c9430b14156f3344d5e15c5ca9c94adcf36189da3b39494859399da2f1b0570fa8f2ad06399464ecab61c4423c952147d96a224b51d9c88f90bcdeaa92427a8af3d4c324e6190b7aa8e7244c85a2eaf3d636928a1abcb9050cf33985bd42ba4e2433b53b0e2244c56450c849f2b94ec32e43ca721e49990bd5e69d)))))))))))
(br 97
(br 102
(br 135
(br 71
(k 8 14 0x4a60e92c0c274f250d42af0f9294c14b50a29c4eac5ea14f393057a2533f14f232529cc1c0d6695288290e6951b051a18242a9c82ac41cd3e0f75353af4f20cf494644e8cf29232fd0798286794c1ca0ab226a67a495919e52c150cac5889f9f2fd0e7070fec153835bcc39c1cc152894a33073f4c15089c9149d13a7b06b839fa60a0c94a324a5827ea855f3b0a53051a2dcf20f24552333c9448ccefd14648ccec150a6c2bd6e19c8715e5094749d7a51d0f157e8a5798a119457a8e4705ed062a894e582fb)
(br 78
(k 7 12 0x1694854946440cd68f943292468a9f23e495ca4bd5f95f21df7390a15395e25a8ea3294a9cb62322bca7949ad0a28c29d0a14329519ae5617a832322a652a103eced064ec9290b2950abc548853c8a91e4d64ed190ca42ca542a73dc1c224a9468853d40b7392c9f6bd419250ce518a31ed4f2120e10e3d9954f2950b043d982838a31427b29441942c19088fb045fc0c52a141ee0e60a8652f3)
(br 148
(k 7 12 0x142874e42342fce6a1438a909254a854e29492a855e28487518a72bc539432b0a13154e57ced0b0712a4695212a16d233b2489695ec54290347caf9293b9cadc4b4ce0a94396f3b838b7087358f6a928c1ed0ea19fbcc539360a596d46654689d95e6b152579f5064dc79a1c5790e1ecaf21e76214874d95d42c1)
(k 8 12 0x91c943394e292a17bbf48a9f2b73cc1521ed428729dfa27c87085a9a9e0e4b4791f3535bcac578892854e29ce2142af25696a9d0a2bc50a9dfa295e629c96a7ea92956f3b087509e651d46fb02dc1cc1508f3050c2cb6c14f93b12ab714a1ed42c15788727c4395f3b0858f67da1d524f94af30831f489548bf0af85a0d4ab739cdc2bc9f21dfa6089d97a43da451bcc51b051241e0221c579464f8bd4ad3b50c1c2bc8750bf44754af308921d463cd3ec1a487a90a5ea8c106c14f946af9c8af3f4c128df281))))
(br 125
(k 7 11 0xff52bcc20a8fa2a6e7f952c116254852a3d825bc0c6096ef72724e5217f92140d1e23ca1608a48959ca044a9428f7eabc2af0590a062462f68e678a812739afc5481d1c8aa1c9c9e7274e9054547ec753906544952455f29ca44828f98e8a520ac18fc0444d1f908891128f274c193bce8aa3)
(br 95
(k 8 12 0x9d3fd16a909d7ba06a715e1528313b54ce5ee7b252126320a794c0e56274a79c9333dd3e850a12a6562a4a191819d4f030144d66750a2c458f6af7fbf43fd5214789ca5ee2941f4ff45aa606b70509074ea1c19d124089ba253a9b81bcc8394741e4641c81a0a83cb440d12679584760683a0279a25393e5024144adf27a89f4cd2b83c5422e0e9cc9c5ba0e2424da263a1acc58093f11a4bd126779c0e521f24486b93c0448e024e61649492ca606671ea81bcc2f64645a169584a64e6b808f510b272f53e79c1d3aa3)
(br 130
(br 71
(k 7 10 0x20c4de5679a8455e5691a8c9dabc2943cceea1459075188357ccc24679a84529435b458793cd234d84a53752a2c5296280abe76484529462f4a160d6452c66572715918329378a73c92148cc12b2488fd3389bd6455ccf2960a84aca9279958a32c448512a10339bc45a433744a95e703)
(k 8 12 0x60bdcfd266526571512b608a52068faa5e72120f23152578af294486b2a111fa0a42a9608a910733106af0a948c0d6e29499aa41832154c0de614af32dc49d3e5292750b042de2b4913e579425bc64cb371ee4ad0a09f2450e65518f740c7ba0c929ee40ce68d5b8a320692aa421642a57984ed03539bc999ee8313e29e5679a844da76798f38187bced062669f3cd425708fa254653895a669f3cd422bc45a7c7988b4ad3ea19b99583291829b8f31e660cae4e126b708d292fd11248b0656a781879a8449d03798a160a944adfa28450cad01608305432703064337b5a967779aa43b9061534947e66256a981add16090a85834b4045b9337ea0d5eff))
(k 8 14 0x58953031ee8190354b0414f494e453ca5ee23ca493a0ce7b1228594a9e070714e3fd52fd08f2750e40c81c1e52a312951a167f9ee7e83fd169dc9c3993af7838ff1335290b579eeb724e22c4790aaf9990b7bc1c2bdfefd41c645792b9393b4dd234744a6472b8190b25610f238e92b4764b03519491232944c2462aff1fe495159bc2c48d373389b8694deb32522a4de4b2948c0d8210695c951d2161172ba4c5457a4e4ae061067b7bca47b893c769222c60d545550e10a33d1657030f6f794c8c42eb24ed2b47569257594491d0a38ed6ca2a6651cae924cc998c1215225863b5b10a1ec85305233b94cb451a164a6664cd2324699a2d3b93848a15ef198384091f314847fa42a915e2bdff197e92742d0710e4790794c0c41e4e4a44cd0e47937250c17a94a2964b2181cdde6a1)))))
(br 96
(br 135
(br 85
(br 83
(k 6 10 0x438d6f3252a4a728f14b4563e11f157a89c89a329131f1648f5e9fc3c942222874e91f2849c8b98ad0d1255c8fa2a9cd0c81c1d225b)
(br 67
(k 8 13 0x1255ea2259136a3c7ca10ea3e8591f4b62247d5e81d66af94443a8f33eca5424d4a2c4479ca696610ca4b4a1a8b1f20f3b2d88596ca2a8d7a23ca2a24309d41868a7d5788f91e890a3449f44e93deb392469d86b1f6960fa5728d425e8224a6750ea7d57c9c828bd112a151a468583d53a509469647c52529b5a0e51a8626444568bd1d513491eb393e47a95ab9a180ff2b51a874b1414a60f133ec54468fa11a6b164751f4b620c7d5788d1f4755087d1729e9d5eaa929eac907958898982ba167d222519e6a12924e451a26b31f1d8570eb392b2894785923cf34d8f341c48abcd703)
(k 7 11 0x7991e23d7a7f0fe0a6a1a248f57854bcc8abed039091540c5094aa982823e06af17a3a881a3dea79142454a97aa064543daa50357c843d4fe116a12255f13a382851e8b09a1e6a1c15135e9fc1ad12113051233ac851eaf9395c1ad461eaa3479131ad5f07)))
(br 92
(k 7 12 0x16ea31023fa7c88a2a9691511588ca5ee0a9505018fa22ad0839a516a5829bc3cc87519110873ce23450d33511143c541434fc7d03a094588c155a1ea2da06a727ca90a5a9c9f9a8f59cc042da0627dea40cf59c94305b4f91e45d7e93153a9e49395216f1321c5bbdc9ac04fd09e9393d51553058f893a26a520e54c165a0f33590e7bd14a51163fa0f058884e880ce4ea82a1e068d)
(br 78
(k 8 12 0x27ca33dc7b93924e7bca5466522214f697a8a996851d16f54b4939fc7a8b6a7898f52f44b5ea1535914e32d2e225b4382a8ca4294b111394952154bd5ee83081c95454494510a8354a3422a939bd461226f0a9358b6750d64a4827b9467b5382b303908f5516228924a1ea3d6b3433ce4205b19d159bbd54588aa448e8a3d65a52d279a9495862af928a52cacc0e4a153591526b226aca2e0e152a58b75579ca50ea1)
(br 71
(k 8 12 0x28442d424ad0b5699c4e67685abc1295294e85418b7468af15a8d438ad15aaf2f4569395ea0640d39579d43e68a8514ef53ccf44f8855383f9a49da8a79568469a5295291549c93a2c9191303509274e44a53781a847da76a29e55f2115a4f84b6569dc9d031e6b220f4520f3b11595a7e5227c81a9ca10f648942af44c144cd2324699a1d361ac870bd218d707159829425e9052f6a7270792857aa7959034e4f58594749df6a3)
(k 8 13 0x568fa8b14a358fa9b136224854fbec214a5358ad29445aa4fa27ca57da0c2bc8a1f475214b69b83a90a5b13645a77378287b1f69dadd5720a42bce421528520c42abc9f13b4cd6e9b7b88aab49d9d48a9f41f5528543a842855e28a8a9d4bd3cd3e27c4891aacab445692185f25142260630cb6b2a143847d2d455129f294a2a2aad116a1828a12948aa72af159859f69f7b852d42a71c45295e47c6b4f94e22d430509f29ca1a5a76272af0af9ca7df6f71124691f2aaa2bece2a313e53856c7c7d5194b2149dcb442a7695911a5d1495a26a5c554287949944394a252f710e24f117987dbde52ad4f8489e41d686489273dd4a835786721650e96af1365253944696114f5a99e54e12788bcc09b1529695a868f9955a7924e7ba8e88bec5691b5302f68e6722af77dca54681)))))
(br 123
(k 8 14 0x548ca4e8ad1d57287125889074465247cea9f04fd24f9a18bd4ee224ee0e2a42468af929d3a20c9128c6713a2446743d549f122a293e52eaa5b24a81a2a889ec338674ea6e522228aab4af27c184af8a88720e227b08720d5e444b4c95154fc2c818ad4ea6e6ea1246a5891121acab67613b42d5a42d3e2b49f32d64a99b81accb4b1364ed032349d99481a2aa14891111a5294254ced075505750959514a2ab25ba593616c9b9dab652294263338fa341d63e9113b4391a4eca5a8a9b94ab5730515a4093a5c84a4fead245460ae9120c4dae56e20c409154e652915783aa422943090b4594c4c428c60732168a6594832a157b111124293749cc647c329425cd24ea5e888994a194c54a1ab22a4659b9274bd1f28aa58cb119494111b115cc153efb)
(br 129
(br 85
(k 8 12 0x8aa0e9122c7924e1d4af2124e4dcaf052b27aa4ea309cc851e23c35946898087b10528f212ba3c47a4e6b41d22af2267e88b23e429c8790ea7a94b2114aa3808a49471f569054849096b234154f536a260b1f799dc929ea47cf54152179969484b24f4b927449cbd92a24329ad224a55a41483a4a82a2a912828294251cee4951a272af47893c15e721152fd3aa1c3cd0e1233a9392c9b51e20e752b4892d879a1c80a24e62e41e7413a94a5714a1d6aa9284f5e729829b489c1d22a7)
(k 8 13 0xa526ca314a97a4251a3c40467928ea5495a13a3ad5572871592a53a9496909d92d6529488f510a52ca5e61ff4b25a5253a29dff2f1498a9eb2114b495155192b90ca64611e4542bccb11a59e424b59998276b325455228728e444755688aa4a7aa1c3aade562943bbd5e7219ba841373709b9ba3eb25c9592e4398a726e9399e4729aa86f49c5094b372b29494654972872520a994a84ea2a4a31223fcce51a8512b7131485fe0de6d2ae5099c9194972a795821c43996b2a1242a916e5384dadca7a08b729e42ff152519362254e25a891cd4329033a6d1ab9798579fea92665790e4794f290a7a0ae55b050674f4790ea52c845094a49d5b05159a391f93a8d1e49c48cdd5e2bc449224d88aa2547291464dae420b1f57a3d6efb))
(br 126
(k 8 14 0x2747c994518ff2755222d722b4bd09d8a8eaa904ea1e96093a1e8a9d89be543231133b891c550e8391f48c918f32b697132262b6467741d461f21f5532357913226450793ce22899948a8a19fc35a8caf4f9153991544df24547554d049ea4222657459071ad463e4a957c8e4eab222514ee5b91347d5e097a8e798ea7f2be2745938a496ea3292a0c9e2afb055c9de64854b22290c9d5a52c7311e1bdfe55c9c4f8d28d11fa58ab3fe4e1578f9cc7dc9cd2adac875235111165051aff2ad5249c1cd2726e6688a357305)
(k 8 13 0x12144c4396e44cc241cff3b9723fccc90a96243231174b7f850d0e9144df3270ff91a168990b194ffa5abc4a4f94e929488275f2911f2ad91a8c42e421de2655c9122c7f0ff134864e1fc911fe85c848392dab893d054ba3c4d5e42d5707d5e95e3bd1ca495f27093a7e2613f1396c1d46ab24244ca0c84fe1fc7fa44abc4c4dc3cbfc8f3a8915584dcf2750fab79cc855e2be670a4a52691dca12f4cf47172b7149a38b93e69a1bca115b4d94c9d46fb0559f7274cc5195f634faaa28cab0a34795731446565685568aa09d455506a50af1fcd2214ab9d68a7fab55224e146ab10a5babc4d333ec0ff3720d4a2f52255cababceb5514299850af5472b11e28c8ba19f60862bc9ca320f335095e51622266a1abab652444948a388cac910fe459d41fcea45a5288ab57305)))))
(br 123
(br 78
(br 86
(k 8 11 0x91111a5a163d9f442c7b5792928b3b889490f64dc7c47cf6af44423f357c923247458887b90cecf30f111465fa43d23909490eb292929b89b52e527d2462a20e8ad25111134ee0e065839264729a288320e8aa1c4de2b0b26e918a2c45219d9450c2a9949ed5ea1232908ca5783a96d4e43d0b4bc8cbf4be46449d0f29838459279dcd491a3f397c891a2647e72fd08fce61e8990fa2ca47ea2719113b4c84f6c91fa28e7290881ca5210cb11106299464e52932abe8a485194e42862281ca41d67228e52af8a9151531114d64c851905116caea2aa2a850e4554557ca4f6fb)
(br 81
(k 7 11 0x48c88885a466f819ea2057abf10b48e2a49bec949f23e6161257ca52a1919154e632272af7da442f441e664a6468b272085afd0e2a5ec2d7e44457a231504988a944e6462f68e9797df69f17e5081e9e44d5298aa84f64cc43c8d3622b25123aa8f5a1ce61625b1115f21d458ace4a3a7e9cca5f70f)
(br 126
(k 8 13 0x2a6f908519df30f41c7c9314668e4d42866af98793521593131724f94e21c88a9cbd142648913254e57d6cd628483324bf2a433ae51614c889425e99d37231079187ca0ea720ea49f285878f941d933b0a922a57be453ce6468c8579d43c9f21f2a12be8e3e64688a1c5389151542bd0913c9524b49aa5aa17ccee1e145429f4a2a844193b8793b2734591abc2aa8aa7649ec64865339454bc674c4be19287a22673688cd1d0f10f3910651126509275e99e2a17a871064652364abcf6fb)
(k 8 11 0x4494a91afcfb24242d193ecfe42c91cecfb9ca0c4587d4c6162f5f69f10e514b6459361f4a53d61628b15295f648ca53e6770f0f5919427d9192d23d6422868b2315efb418a72bc7a9e415f4ba2a843d20c1f62a528afa2bec2955e2bd073b879ec2725b4f8a78c89c96c8b8788317a539ac9cc2cab8ca8b5f85f9291072d9984a57e8ba2d1c29c8b4ed0b5fce44ee7296919abb24968af948a72d894d14184a994c4c9c9533b45c3d0a02fabe8f37106488a79cc8c3a9062bd231912924a94d1494c56d644450ca4286524465aa914f399dc3c589035381f6528cce49d90b2d57b24f707))))
(br 84
(k 8 12 0x4ec455eaacc2cfb1f69d9ec1430b3ee2a2433b3dab492a3299a4648cf6445254b676495194549da46170707b5696e88a0e20a879ec87adc5290656c444cd064155a28522648a515a5750b0515e1acd22b5435587c1e7622aad0bf3da2a52c45f648d0f2464cd1387a8489a66bf0ad41895214ad508ad64a2c9192356a6c284833d83d90a831228790aa12fe0e20cbf20e52c3d6e0df0507b83a855b3b2bca442d4611187ced6e255fa5693922ab72b436c448a92afd7d856a54f5087878ea56c54247118791556c14f2444839eb3927283ab482bf51a21e1f53ea3087cb529448750eb0745516b712382bf57eb9)
(br 81
(k 8 11 0xbf12256c150f0ad8297e468ad509052f4d72320a4e62a8896350e1e47ebe45511a39114e646fb09cc3d7a2849cafeb61432313ebf0879182f6473928610f2350c56d70f0ad8a879526229cbee8a811154888ac8d5a15a48a84bfb59152b4914d88aa730f112528a3a86a58aa7c194a129a618aab440e5e29f159ca45f7291237ea5a7a92342e2a21e43ca4ab4f315098c8cf2fd20e918284fd34bd10b4fa1f151154592afd5f844a7c194bd918dafd12d223298787ea72611e53e4e52956c54448b736a45f6b9)
(k 8 12 0x21f1508318ac940a445292a50883368f31112a488a2a848ca72fb32502fd0f64de72284a2bed3e4ec9c8fb8acdc9c8a17cd149d8a9c55f729878c927264bec3ee72285f248d93457e84f92227c919ba844de7685a0c9cafc5091626f2d143299dc3c3f54248b260e8510652c87ced42242a1245924e4a52442154a48a0c24696486767da8442922c994adc3e522909233edfa0f30f414a13ee2a07b8ad253914220e8b2427b3cc3c41c7b3cc143ca72fb1210f6fd91b268a41cf90f721272911221f495244f242d43509f7159b8a1126535434a942fb19215c87a427b5092314315295f6851f61ed4232a4652ad))))
(br 126
(br 87
(br 85
(k 7 11 0x41c9faae1d68e77106153050dac5648eaa108aa06b18388344420cc99fbed0e9d0755089e95cfa911154e63e938839f32709123f674a893a464210f629e563399d83ca5482a4264a848390e27b470db272b9010db6335a44408fa0d7272f42b9f4f2b1918b148448a72919627981a3c4e9270f71f4892709d4086b48c8df227c8710335c1c488f94fc9cf2a3)
(br 125
(k 7 11 0x416469dc9c2147956952508a922aad0f6a1bba1c22667ab90e2466728e4e81048993458f8ad3267e878a9c7eae2624e62b1f5b89dab656942873264e8f2262a491a3ac917e1eecf454389c9934d4ec91d164e9d)
(k 8 13 0xff11999a075f10e484ea51c8c7fabe27b6340e46c902f51591a4e874e841d234e9ff3910791b250abf21e5086364882ccc42c8c91891b260a917f899a06c928a0f3138a93354a06566730f14e14ea12bc8d3a44c89b241d48764c8c24dfebfad9ec5099210f0f41441c7b54afc7ca061ee26c9142649071ed7e82c8e8a107051f2c91333dafc2fd4d4164e4160f237fa2c48d5a058a1d1f45085358f69d8783da0421e1e3e64e8f24e9d4187b152a48857cd14215624660a90a3c2a442a4ef9919493e61e2a5278ca75424f50510a8393d3da048387ca0e8549e1e1d46d21491516468f0f63e47b53842c4cb154e0e93a75933b)))
(br 81
(br 85
(k 8 12 0x4a8ad45c8c23b2356cfc5c98a3cd2a56c0c1fe7e4ac7f8793f8185655a48cfe3e0f39fc4d03139244f39fa971f2b613f314749c952c58fc8ece18a29c8d2b0c58897a50c4c54a264891f44d230aa28c555b3f1f6286262f4a1918bd2862b0f09d1e455a28792462b03a3a1c4a98a1531d17a5689f4ed262a2a421d22b93691348c50a2623b5b91d141fd5a48d4df32715aa38a9272bd95843a8427323a3af61e2852324628448af6a66b938a924687d1e0707)
(br 92
(k 7 12 0x1150a5a47554d4ca4d54748d030fb118aa1cf30a78f91e47e9626a91a3e56bd2bea492b8391f44499cc42dcfa56d24988ada4c1cf3052065e8a4c3e4e4143393a4fd0f2228197b4749cf315067369221fc933c83940c9320287af4514e9950e4549124c3da556efb15f5344fc1449d3e933e88ac45032f4934e84b1f69f3cd2abf)
(k 8 13 0x93afd0f20b2310591a1e7b0a0aa60a416460d6539e4a93e61e1f2a12a57f2b123b18f92a65a4cd1f314a7122469acf34b21e3c952938629e443aa68efb0bd8c89f17a67878a69e5423ec2b54217aa71424da1e1e7d9e450be68a8120e7c83e64f2b8c92741d1924e839e60a21c7c94d8ca848cc164628e870f2839f220e919e4509535ebe68b2b8790f22a2f68b4749df68f23a48a4618cf32f483a7d7e21ca70872f673230bf9c92751e93152be4e57b078788ac9c8710e5264f457d85fc542862b2741e3214b4396c8528a25522bd232a5856922872f6464d49147453d161ea11425e8bd4fafdf29d)))
(br 78
(k 8 12 0x1925f9f70343c2b8ce24a672b4854394e10640d56445f64e51d10a50d1c4ac461e870750b73b87a9cf73f0ce19e4e43c9594597c0c4468a8514542a4a6726659d014461e49545819ed0e0a2d2cf70f0a1324f70353c8c7d85151d28a2d7e17e85284aba38bf23aa14cc292a1a394788c3c5597e4454251df7034390f5391107d41c64bf292fb0ea19c88d150ea12ae4f150a15f8a114242afd16089c7692a111691a76858789dab30f24ac929c4391655afc92c04879925588722cab5fce60707)
(br 85
(k 6 10 0x7f43c3fc0c8b103438ee10f0f40c8fa2e4643c3ba2c488c545c0e0e7103ea1d423b845a5a23e3e96c3e92a3aa867e8706f50c1e1e1079d959a5875a38951d67e8725a1935711b47459de067b)
(k 8 14 0xc596c0d0f041487428ce28c9e5a0851d4ce5128e7b45c8c5f92750aea43cf243cbf16e93c151715046afe0640cf220b2b08729e1f3b9684698a428eabf2670545c1c0c97d9dd262fc56c154e324bf43d6e234a1107a096c288be368bf324862343aa84ce6b21e5f9ec8a8f6fb4383396e8a9445f17e82c1c43a0a5f9ed173f2561d4a1a589fc14fe0ce9b0a79fb24908ce5262a11a49d267f0507b5383aa0aa733c8e060a240ceb1532519083a1495a68bf47ceb230779f91f50c99d262a486462574983c1516ff0454384bd591a88a87568877d97e468bf12645a2221c9322e927903dafd167d12b3cd1f43e9291a0e8d8287f0bf3d95a2465a8712d81adc839075b879144693da2d2ab9)))))
(br 84
(br 131
(k 8 15 0x1cc2d95e53a743eae41234b4f645d9d7229d3a8d126439469583a90a87226952bca33d8672bca33590f48d1611dada57290a3a28f396d64e64543395b4511d28b298987bacc3caf05b87a9d3aa125a2548715e6b10f3d95e1ad0e739484392b294b51d14f254eb24142a73994610a44a9c4e94e872d88d10a8708519d0e5794729064a150e9d3590f4048a9d44291a3ad14468eb2913943d0a9d2e516bf1398e86b928959692b25462ac425347a0a5b1310e489acf60ae4490ebf17e5b077a3a2ce21f4a13147997e489ad46ab)
(br 121
(k 8 13 0x16e5ca8c2d8762fcd6870fe438a33baac23a92a3eab3b90543c94a4a5654588a3aab4384716d371fe6f09d969598889d3fe42a10e64e8ff27642c9256908a2a1c778faae9a7b07aa8b4d12a92d055644525474276969bc857e475250f25fd161e2acff5343d6ce2154d13fa4c44fa4ac2d8df5b29aab8fd160a10ea12fc18a3e9be0a5097e10ea32dd1a7317e3d5429d0778f8f55087b628629f4f5a6aae5a890b7468519dd560e6b7095a25464d99d7ea5)
(br 91
(k 7 12 0x22c1ed2aa108b4ab24bf07d519453c8acc7c7d4a4a6d160a29a7d648459f57e1465fa0b3f45482c44569921eb292434595d35427329a9488b5f81d43ca1495a69ed920f6ad0f6c914d90cae0aff2723c8454f31182867295157d88922a8722d7eb9)
(k 8 13 0x3ed05ab9cc9d0b3afca13ed3a18abf3ee726709d338bf142af2b846ca54e13a6743c3c8086b25487aa98a252a711a878784394f0f828772bc5c93a877d84392b0f1cc22a8787a754218a7f2027708d2ca1c516022942c516c52cd1d567b0cea68a13ed0e8288d2fca13ec123477da232d154509394951a679490514abf5c86f1474592a7721d56a32520c9539ce4a1ce2223a7f9e48eb24fb9c87fc1490b269a20a671055c8af7f9dc1e57225f454853a8721e51a423168a28d0f48462d14f6a79195547c5ca2237c1414728a1e72fb1294dc45926ff3b89d43a862aad))))
(br 131
(k 7 12 0x22c968589ed3b3b09d1232991a6e21c8b25b3b10e22e260f69d10a8735ca61ea104961e7b4eb243244e8879488721e9d9c9926b42afc5180ea2c9928787a748f28c3264a456c2277599ca44d645417e1e9d2269108ed652258a3c58a8e8eab)
(k 8 14 0x852749194a84bf2ac8a8ad909e418a45a843fd42852449d90b2422c9b93b4b42d495661e26e9111685c3c4dcf6ad15a8e8874a61ea310f3d8ff2b33785add42205292757e15987a022c901589e444a4e4a4899ba442450e2264ea3558242a14281e68a8948add932512a5e9627d83caf43ca54b12749395943a45565f992454a59ec3d843c7c7b3cbec1ee42c95683dd4c458f7454a45150e948f2fb17a4eafc5892a4e922ab518ad1169513747d1e2be94c7ccafb16219522c95bce42245914a4a95a618a898a8b3942849272592253a13a6713aa35f8263494dc87ca4c315115878493ec7ba2a74428674786d216524e885274b22763a56c8542454226022ca7451e2a8f09da3a8d56164a2a142ae2a42ac422a8f87af442a543da1e2c83dc3cfb33a7490a162048f3f94e4eab4f311)))))))
(br 95
(br 102
(br 121
(br 129
(k 7 12 0x2663fced2b1ad0b2747f8733fd6ea91331fe56060cee530735843a7616a50f2265420e6875284ca94b94ea4c35921474ee23a21499236526b0bbd164a948998ecae0e2525ccad0b5ba8c50a46989821725e94b3733881274b9438c10b23c931449cc98ae56e9b)
(k 8 15 0x295371f69d20a294b77d839c166e25a60c04608732867f05949013ed3a2966b126fb285fe97045d4afb284d24fcc14487727cb754932297134165224c44a7c858fb89a653aa305e9427315260a9650bfc49ae52e2f48988ecfd262557ab951bf45193617aa327ca12a41c63a92a944dcdce626e7b28c3d87b928498ea944d8f61e4c135a7d02183350ea32c75724dca32dc4b8674b5124dcf260a7c92a5aa913b8eae6824948510227d3b2d09d35860a6c7b96bd496af67213b7da940fea53d8a5284e73706b4f8a34ca76421829b27e1ac1ad3e529ec9b60d241acc5136b718aa56093b3b04ba7cb739a9e2a4a53d83da96762b77916d372d0a4d6c4c94a428979dcb53f2aa2bb04f62946727427caec14da86530f))
(br 125
(k 7 9 0x1728b0937fc9c24e3b03085285260af3daf4935cbf4455fe2e5362754ac122e13b2f13abd04ec5e8a25f2745d729380837c8d0b33a8c1328accd162f460c0c4b66609944c76068b1164ba4c8090333a8d72b7)
(br 129
(k 7 11 0x41c2e63b2f05cc750f231730b12142e568ebfc858ae0cf2342d827e8c10ae217315ca665e9b11d23b073594e2e616a30f24e8b63fa3a2ae90cac45c765e25f015185095eff202b97ea4c429320c11ce572910b44ae54612a6091251ca45051d26690a3b3b549cc29d82ff10598a1642e2a8086d2263ab9458673dcc10893e953474b273033cbd1d98ae536b7)
(k 8 13 0x7e9ec284bd3d9264a4b95bcac7ec744c8a15e85ca524a4fa7b5bc3c5c85c90b4903594cb51222d3a55d27498812e49d2a241e5a7b1728b3e89d13a8526683cb4bd1fa93988933d490a1e7aa5b2962a7c60887ca4b95b9fa1825c8b993c14609292e4935bbdc2bcbd5cbf66228c4a5332513ec113efd50a6c879ee9790f6096e4e887b042f666b75c82e56e8b2bc5bbdd264e47745c7a95e44a73070ee809f29cc3c0815ed2d21339254e61e1ea993792617a7aadf1543d3e9d16e45cb74997a5bd3e15e7a97b3987ae5470b))))
(br 96
(br 85
(br 129
(k 7 10 0x14e8126279a02890f349c8714b0735887116b92954f4120e7988740483a0c485eaf3b789d21c5ca254e570b74d8871073121eb93fc8622290cc490bfde68d0af9084b5ea87879464c4f579896ae422cea799073124af53fd6f0b)
(k 8 13 0x10b44c41a0e27eae9092313f47458ff272268591320ea1a430ba391342d06af1ea44c7ac2cfa42d4a3d53ea301de8e3fbccb95191309b89c441cd3ea19383da24991524cc8c834055efd05b0b63f9e6a126c3cc1fe9335143a4aaf153b83f9d43fcd43f8af15509f62624f43143133cc3cceea35281f62615329799dc518a39185b79c457228c3b90e14a873d88b1ec7721c8390e6b7c915142449324dd1caf230fe1ec2290e1f62a54d068e51caf13146a1c2d5e18a518af21e872d0af21e87251152b8a11f4f67c92d2e93f131424d88a9ed3242d161dd47232424b55213a1ed413ec852d9cbcdeb0f))
(br 121
(k 7 11 0x4ec4c41542ff098a7ea388ae43d8a928c10a57949ecfa2049d4d84ec84519363eca13d86b13a9b1ee772952899284a514a7b096d254a8110b4c93e9d7a84d9471107d889114d86d09752d14f7295cc3c88a4220e1cd4e6b949114850b9884ec85ea0d72916e52ae491a4285bd5462dc4856f310999884a56f312e51b052469096ef512d889231ccff948a491aff90899c8d2198a953703)
(k 8 12 0x528b929656879ec8787bcad0f9490f5cadc4452d3d53a9898a9f14a5b8f7958b78793e13afd0f65bbdc2ddfa1eca0addef2b24e252857ba7e623f4f73fc9d13b0f1ee7f8e69f50a6c3fc9d2e6662e5ee0faf527435ae61e2bc87a2aa514a4fbd452896a65ea9d04ca2ef5878f5222275ea9f8aae5470b03f53397a749b438af13a9bbd413a8745946b9858359a48d26f0b1252173933a6dfe1ad0b05c99ca3919019789d2e6161b4234cf217fa6d4a44cf50fa44ae43e9ea4cd210fb0b0fa4c94f2b7f88588accd52539d5728b262227530b280cece61f48d42c42cc246cadfe5ca6d6f031727f8b94f84ee1e1d606b95b8af20687a0223445692814fa9482a2a4050f528879f4895b9114fae5462e4ff1fe40d72b71163dce643c98873a2bdd0a9f12e3f9464f89f7ba062771187a9536fb)))
(br 123
(k 8 13 0x9b4cc2c13742c2e72214fd64a4c7e915206163f5f67b05bc0cfb9487ea7c9d8f51d626b75caa41ea5cc2c9f4590b3f53627c14385abcb99c992990751729f14591b25f6fd2564ac5cce4c99d92b3245c88557ce51585c1d269d17a528f5295060a12f656264bd87c4cf53d87b12c3f656838b9263d4534bd45e562832b43e53130fb8785ea066795ae56e2bca522a264bd9cbd44c54a17b397aa74b985842953292749490a54889c2cfb4ea943e98a1498a85f9ca7616f5115276623f51522cfa2a53913189c561620a8abf49c9237ecb4bd13913b45918a3d1627117dae53ea3)
(br 126
(br 87
(k 8 12 0x93246324a18b94714198a3a2249764d5dfe9b0b949d0749937132b945936474475328b08ec9c98c8cce9b7fc0c3d850932549ecea4fc4c9d63a41d270a49e4a4a266b4787851cf6a949d921f4589dc8b0c91d64e93147a28878e94722a3a9531d0c950d161e7b1128084ed161e3e64e08a9093b278ea8e461634341ca092741e3aa381aac438b925c4e8c95cc9d261ec516728a91d4b8b993a4e2e43c43cfd23050e1e7ba289cc563b1749d56fb)
(br 81
(k 7 11 0x2a44fa742751113aa1a3850c1d171434722ef33f8f349aac5097a3e53a9b123378f61549d798838993bc3c51ceef311d49e2281a55563ec7dc4498a3b0321e7d92f4760644503799f56e274f303dcce267dcb495a8e3ccd64a9274553b114f88a9e47da7c4cd3f5bbcc27cf33ca544f9e69d4987f1f6358fe552741ec96be6861274ce269f266f39887b7da557ab9)
(k 8 12 0x2e4ff10a7f93a3fc91a7592a109b2e41369d8e973234384a91ab95b8992dc9d07548d92670c990a3a19c992dd2e8a842a4ac9264a099e468b7fc0c1ed3e23a8710e9b4e882a2c4692ab75cbec26d3a4b4971369d8981e4f6a12429189748d37037f972f317207d3162250d1e260ff131421731128517239381cca4a233f79a471d2462233f79ae41e62d9f4c59681f67e969ecb750c4e1e04aa1e7f1d1fe2e67e918b92871d8a8b9839c4839367fa642bade06ab)))
(k 8 14 0xff1367d836ce5219d9fe8583f8db39486d621739474c9a1a4cab064c85fe06736a42ff4d901324792169d1fc29cff476728a9b44e9ff214988ad0d5611d90a4c4850f4eaae229904ecec649161d43598b0127296b26768549887c55570720226e3a274b985843d1da9c1d56a310e8381ea8745a744567248d1545bfd325189d13b3993af524254646ff2e4514d64ad3a5c9fea512ba2972a3162369121ea5713ab14b8972a259e8a6713b2d52a6de61ea732e4ff3ec254895ca8c3d51d9d83ea243ec55fe0d29523442e2a755ca2d6e14a8ad0c52a235723a2a6732b8d6294a0aab1d2c48d089c553b533f84b4fef5294af4cc1c438b93fd124de460fe77528174fe50d2b174e71d83bcc8ea16938f50de799fe0ea311a8e811da1a9512469ccae2248ec54a585add56a9)))))
(br 102
(br 125
(br 92
(k 8 13 0xf33dcf218c8dbcd2e0c61e65b3311b4b982f32d8f706d44a5d7a22a8ea26795791b30460a2a7981a6c2252d1f26092f1f1397fa5b159982c4f9319e71f8d882a333344dee087272752663b3344d5e11382b042451382cc51d0fd1968f1581a2c19512989f24743ace4658a84ccc4f945422a794d932678d832c741e63b3123b1581848cc448c55ee1d43ac5444a2a454fd32c7407599a8b4d8d8657ec055e14532a0b333dc514cb1b09948c552e9322a878991f491256361324a9231b5e87d244959681a5131f0fa48af446cfa934b8673cc33a1c9697a9716279a4c3da540638fd160240c3dabc9333834d149379a241c48749a44caa3)
(br 127
(k 7 11 0x2a4304ca2f506a511f2151310a23c898fbcd162f45eccd065452697044c051d99a26089a6c05394982252a2254b4d41abc488ca4193920c934b9332871d02a4eb339ca4c16254cce728357c540c653541405e71f45844d347caf50646521535153e44555267121448f95e8799c47d23a80a4289aba5c2663a226021b51f9cabd271b)
(br 71
(k 8 12 0x4642aa5a60c85150651130590a3a8ca2a8b2c6112f324d361e72d1a4319064e5e6852f52f1b0852f48a9f26096d060f26092f333cd370f0861e5264d88eced1616222d333108b4c953152e879093214f29b0ca8b44c0c1d4914b4852f5034d92605ba9ac719206a3c5506f711d2028eced531124c8991d4f29b9991d26c87a3a798184aa2a32c741fa65449f301498464b0c56bf332bf1b286a98a59dc3c9c9539991d2731549cdd06af)
(br 141
(k 8 16 0x206898c61418fc4de68b1f24c95244c993c853d5548a72809e67d2eea7a26894b91d1130157a4ca311d3cd21404456bea697a255e74114d4a94b59449312628d4c94d4567217b2f4d4a5454499474d8c8a6c7c3192651cb40b2852252ebd7ca6c5648abe44569f195e94d0a32bdf2bd09143d2e3e4b69914a4c9015ecbcf396890a6480a82893de06830852448912a428f3314fa44a5d4653d1305e9ac957c93940512af0ea428e2264f313279ddcfa1d4c51e47ccb45e8eb410eb5d44a5d261827cd049cd342969a14d4b9313e4b7534c94179cb423b5fa087bd05524cc0d06490632bcf345879a063057aa51621a52a52abd064e445d2e33922f9232405122248bac672af498af4b51d2be534bd97c64214912ebe48b9e612a58d34f38f95f391e68b8c520cafa6857c85414c539af85118c57c5c47cd2f3a2a254665)
(k 6 11 0x4547e8f399a5ca314d80a724742c4a941947398a9394042252a549331d7eabc25c52abd064d9470f1828a88e14b49264a9b29152e90144d0f0af2028b9da5ea6c84a3c551d44c0cf7)))))
(br 135
(br 121
(k 8 12 0x529cc10d1e8fa5c4b52e4a4b96096c4b5219dab64b51e5c89dcfc5292eadcb4c1949ac4494a609730b1521cd5b4489e9ad5547d5b4b94a27c47e4294a5d831b08ea422929ca365b5b35a16046d6ce66b9484b9ad7225a7a9f4294c1969ea6b27294b141a6522b713a09130d65855b449cd1b1f8da8c19d2d46d1a214f223d4a11258c7c46d122165257236968f28f1294e63eb94b842aaa25e3e214fb29252283058fae5829b)
(k 8 14 0xf93ea0c0fb159c854e5a9abe636730f94553939ae425b5f4153b2f52e4b652398969e45ea5d72129609f31b1f27e9ccfa524a0be44bca49491b7c9cc468c1524f22352eb98fc4c234e64797223cf20f28f132a0c55fa11ab911a8f60c0c1f2319ac9baf9325ea0a20c9f907969828d81a1611f29cc50f68932c0e5217a3e96b8fa5d722f4839f32d3d43508f550bd1f32d99a167d157579072bef9969ea6b1327ca52c547c15f45cd242cb4f53592d22ef56287ccd45ed05298fa5c4a49945e5a4a63e7a8448853592962cb4858f98bbd4948c5225331f39a3636a3))
(br 130
(k 8 13 0x2bc4bbf52915e4b8977eae4244837ea521ec27d12488fa975ca8c24c83579467b8af28c49bdd730b10b3789946879234b94d890c2c5191c26c4dd8e2a5b09b9b9217f84ca27315c8931829b94a34a28a926e6e25e8b1829b18a7b949bd2214e58ae498a823fcb958a4c479729b14a24ca39f8a326d822525cd2e628d9584c4c1908859ce2b372769592b8aa3c8aa42ff22a468f692947067a3a24f797ca50703037c7d0b9f91313622e7f1f4b91f4a4b9519293fc2254a20d5211aff4ccfc8f91f94a8c47929428479ac577a92626e7308b1ae7f2923c9b8f8f524d1f7fa5e424a44dd041165193689a0a6241ac41829ba09372e662224a5136c194a34106991829b2b8895885193689112a51fec146c84399315cc2e06f3)
(k 8 15 0x11d23a24c6b4f87d3152317252a98a71ac918b8a78ec1cfd06914a4a9393e50a51a694d3d4c55ac254c52d895a69eb53948349ad7a8bc043d652256f53f572252f58d9291ea7c9ccb94dc4d0b40c9497247c22e3f3f4ce0283a167f9fa818a92e52940cff23e99ab6359262cf21245334188f2e5361068e9acc551c04fd42e36f30b1a9e6b2bcbd41841af51f7e85797a8383842a3e1ad7a9729a578389ad7a83808f70977e84997a917bc6c98ae45c84987d2457a9706b5ea0e36a38982633358ce71b0b67bae49ba4ca315522a7d25a5797b3117a7b95e93032d9c99968349957aa38da0e1719))))
(br 96
(br 85
(br 129
(br 133
(k 6 10 0x92892a2a9198d2c9287acb525b48f5454b4ab325489154944b6b29ebd61e8710615954e5aa0a25eaa304f1cd4a296627fc845c88d909692e5ea1d436946830992e686913ce6305)
(k 8 16 0x1130f55e94a3d513a387a91448a6221ca37aaf4a58f87921d132621ce274702da1eb943c7cea10e4dcc444bd436ae491122a553d044850f9d9fe14a62cb5294451518b210ea828c5968758a8a590cc41527522642f51050fb15988c5908a18fa8298a8994c4e8e15e75244439462268282bd42392287c4c3a922ff8f8ff3d4890dab92954e7b091989ea314a5276a3cc49685d878bb93e8e2243e97682f59088fa450f3cc1ceee5c93657d1c173418f854d1e42f5242287214a61f3b829051214490741082cc5214a68e9124296a524952118a3eca5130f8995c87a425c8913ce627fa2648490cc5132b9114842465a90cc488a625a55d948c590c4e8e10e1cc5b82ae482a6c4b92210e3b92e8987c4c90a5248682296a1ca54182bfe3e8d))
(br 135
(k 8 12 0x50c833cca3153359065186b1072128df62a53985abc828891f685d3d4620b1f10e4a69f1179ae42bea654cf95188a952874149ca2a549168308943a8e1627b1f4d5394b425cfa1127da0c85e6f50509ea6b5186b578f52849e15ea5116752524a546459f62a2828722c8d5481f5ea6b47d2e485290faa928294c54ba4b4a3c941f52da9c54a391b210f625d1b2915e2787d2bd5215c628fa18a451d55e6b0d71f4b8f52bcbd12e4591f175467d8ad051313)
(k 8 11 0x9125caf1ea48a8c489639089151bec579464fd4b55d213aa5625c8fa8c3ed530eab93e6c6af48c4c2228fae4ff798913cc799221e66b47e7ea311f7997a970892a68258d22af89bf42bcb93a8539cd22216af419e60e6a520279ae47ea0220e16af216f59e93940485a72958579eb2d809cc7a90b57a0c505fe529eaf39083594e8fd048884b9aca796cac9691a2448fa348b23e5ea5c5ea3f35116c5a0bce262bc7994a8d28a9cbe43d6a62951a1acf57c89120248906f585cb4528b9798af48d05471b)))
(br 125
(br 92
(k 6 9 0x8da1e7ba2a454af3dd038287ba5d4a9b07510b3ac54f22a50f19487a941d4f227d0b32c5626444266af3ac543ac0e0a8b15ea78c21443d8c61a5e665a2a0a132672449f8a83cd2e7d11332a2d4aa3)
(k 8 14 0x82c0cf71948790581882a2a3ac0dee8f06b28cf7a2a2a62c6c81820cf34bc6cd623d292062c321243299da0dee22a818c31b51a94819034790f46d3142d3b24282a164a677330202894e4cb219dc0d161e435c85052629dbdc10a9f244a59092982852cc448ce44893f297b9944ce0a4e4d6214a52162c9d5ee8f41834ad63dd141129f1eccb1b51abc107033de8e79915314a58787b8f74b89f57a0c4895e43d4a8b14a4fa1e4890f79a8cca21441a9494c54c5116570a53151551916651154d86322c9b3e5224ccf741d8c4b44dabea9d16530f13652a4229662294c59686b15d1f22c8fa5e52f38dc4c122979991304fc4cca828913cccd16266899e69b1e657851642f38fa2e36ff))
(br 121
(k 8 13 0x518ff3d643030a53d60629442d46f51ea3d54713065216261ad4a28c9f7aa5e372d1378f88d8988b7f895c457248442c8d4dcc415e42f511a2b89b98ca48884bcc63eb92522349ba088d11a9b90bfe070520a90a3615e5215247ca14b90b210329a4573e8856294b2a51a5087d0aea11171f4bca626141459472d06927d164dc8428e2247ca127e431b7a84f63f112272911a236822365305082c7d1a9b0978f88fc45293ea8d730f)
(br 81
(k 7 12 0x2569742d0308d7ea0685c150f0832460a8782347b81c1440ca90f6978f94262c3e272909198891898bd4ac917a84f9231318a224979f27d4c97af54b84b9525e88f87d5097a979a91f7c8972a653130891f52e50890a4a9ad2c4c9f2974e4caf587c6c404f58da0646d0352844c7c7908fa5e8a81a164b43dc7c79899f61e20298c2e0ab9)
(k 8 13 0xc5295312e4f53fc95923132429491e5288f7aa26253135cc3c7a820e76af13254bd66e4ecaf25648a1f13949fe122879d4a1a628fa35730526620e367b8f72e60a23cb98791b3dc17afd2e656972525c8ff2e5fb0509da5cfa112978f8a49f297455420f78fa5ca1948469052952f1f5cc3e264c4f5252572627aa3cff2e42452b8d913949fe2428abfcf51648322a7aa466ea10a18991e5cc3c4c5122353212287a251e15d1312215d07319488d1293091b2b7f825298a5b1f48a1e8d5cc16069b)))))
(br 123
(br 81
(k 8 14 0x25697464a392ba9ad70f12f25d224189182c0d0b3ec4c448656f58288ac64b5c3e265351522b3108ad1d3f137dca414a83106afa46628984c9528327c94a45397a94f124419cc9b25713117a789c9265ef54b8254b141abc4f906a52524c97a912623e9424c4a12f6c617b63488a195c4e321074d295150854553e419226504292a4ca7d5e20c42a7d4a07b57c5d233104494a8ad7d3f137d8731233925252a0e7ca142944490a4b9535f2f6820658fcd5f2244852a65313044c5c4ba66424441ce2f3d54a72f587c6c9592b8987d4e444cfa9f0bd264fa918d88a92b3927c911224c657138c89142e0a4552d4a44491128b1f3e8a2c44f31b22b0b878fd2a458a17150a9a08fd2a5399799c4b94a224977e9522bc2bcc251cf33114794c4e2a9f28a28b2f4b89740e6245d2951d410df0b8aa45f6b9)
(br 84
(k 6 10 0x44c64a1ef52e45c9420de4b906a51212451641bd445ae60a4a4536531309122c7b94bd5930309712d41a95158989356d151152c506a54789711396a944a6271524d72fb)
(br 125
(k 8 15 0x9703dab68b4d295314544c6664ee06245153f62610a7ea8b4d4c489c552628a7ed34a54c42968a89c550665085499068188356d12129a98fda6a0c32a9a934b841c854a40c95a729320e2a1260653250a48cd4a5afc8409924d0ac9a6bf42468294c562622a959159c922244a2a15929306140e4240d224e4c942842d7d2f7e84e6235f0b624c5e2a8398c6c21505448a6a0d2e2452152a2a4b4215928dc849ca44fd12250d4741c56623f49156d4d4c441a06a52062cb17a187915a93a9c568a8f1fa8a8972948291291226fd10b89c551625c912729891111f45cf3554152efd0f242d4148c5526b9)
(k 7 11 0x10f23287ca4141909235f8c89dabebba5ca53e61f1b21eb921e242c910542a2a83498879cc830f564a4e3609149cb487c55730b11b2e5224591b23cb94d942454ad1729125283829052364594548ca49488b5ca372d14d94913515318dc859303))))
(br 126
(br 87
(br 125
(k 8 14 0x8da14a923e87a673923e89a3a4867703051aa71f147171471ba2880a4287ccd039d881b250f89a3a4751319240d1332cec54aac8892147d1746e025044a86b629e490a72819963a4e48ea43032268564a4c4e63a1957255a8eb68908ea548dac6a64751f1731723b1b498909733b5366626e2c61e90ced1d818ab04392b2d4ed355c9575b29e99d362697113415224f9138ea721271b2368ea0b332af134b8a320d3942a07312c681aa62a7318f903206939b841ac4a38d86520aa2a3a8f23ab90b958d4e664d55f26b53132650a92663aab26a98ae62715)
(br 129
(k 8 14 0x21c952c47b46c8e89521d134851d2c6768b0f24a9629b2369b858cdd36a1043d144a8b13c8cab94dd1622b530952c52e8eced370f282588572c51651c43d125cced3651d6b1225692e41a1f3b3dc145c890cdcb99d92544c62c86364751f4dc58a3aa0c6c474fa112978fbfc32a0ab9458428ea82a243ca0a58a5d36c924a90a6e9d93b8e931485013249da7f1d2b91354c988fb412769fc752622721090a26910f2754dcc4a4a2a5660e5066289c768e048cc68e7b54c2465a64c763eab)
(k 8 13 0x405125499248d04f9474830a91319ea46827c895223218ea4c6497a4c51d3a98a224a1264a9324d64752b5311d508c52161e43c91132505131d55a8c418b91413e50b1b878734547ca2b0f1928790f0e6c98d8abb25fe43cc95ca5d36224a928275232a0ac6910c51f493449528ca5b1d12a4d4fa1ac575098a10e8925c3aaa42a6799ac549abe63f0f2429687d2866a1cc9a91b3598a43e3e894b91f54b255713)))
(br 81
(br 92
(k 8 13 0x24cbd2969fbcd032064991f4a8915ec6c4ad0317a2dc6cca29a5ed3d0344d2b2d1e61e7318d8913e44ac765aab12d3584da26958f89acb435c4455a3a43c7c2ae3b031121ad2ef326a96a06454f98fc4cfb0f11198a3e111a5a7c3da230f3e8792457a1627d21f1f12331819114651f4c5e705019d0e65a29399a9118292f4cd4b1274f28a9aa7224e9f5b4b8798ce4f99430c169a46d1140d2f25f454d488a3e99a07059888e9634fd253913f310f227e629cc4427299d7e3aa3c0c48a4e2a2457a23aa7a5c99a6a9cc540f62dc7d032f5224f91b79cc446e5e25c614fd352afb)
(k 8 13 0x799f71d106244f3a592b3cd2e8c89f244f3829f60a9264fb494645ebe42f1e65e91429d4262a3e8787c4c7992e8c9f6878ca08953d2e549f32d26c4c94262a1e738e88312e9f4748fc3c548934bbcc9b0a0a25193e6be314934c91f7997a912be798488c58ed7c8fbcd2e22a24d0b5f3ce322f51f17a45879ce271b28e509268f893242898182a487a267ef340d0e2a4a109362a249fa32a089fd1d061134b2a4970c54493254cfde61ad470f67cc7e1e7d089a383da3a893e63e46c508fb3f49a4626ab))
(k 8 12 0x49c6c4789322d0e39c0c22c871cd1215b43a0a734bbcc25de6126958d8b1a762fa560608fcfd2ef3095458932571f9fc0d0eab0f6358c945845a5de67d88324c87a327d9928b08abed262249779a44649e6738d91513f22d1b8e9d49512a46d429125a878a140d1f9f9158d87946d2e51c3dc7c5d23e57459f5571327e47d16504498e7198d882a248fa322831b4fe4a2852a47e0a977988aa369322c8ea82ab09792b248fa2a0fb2b456822ac4896c9ba76959cc670e648897224fa8b90c1606ff08b24df65590320625de67d2227d897465e64f429e967985f1763f4981a360a116ab1f69321e7da0a3ed264e49cc75570323a9cbcd2ab9)))
(br 84
(br 85
(k 8 13 0x414f50ff928ff829254e5ea8d1d47f91f89a3a9524a82896a55055c9257f892a232d89875272a0a1e2729196a563a47511495050ff44e4a2e51388a348991224a88a3492a23412831d439d68b3f12a414fa1d68a1218f905a39f626325050fb4142dfe224414ae7d1d44a55e4e6361ee5a6d7ad34928a32be8a24a21e8d96a54a37a8879d4a314664a1e43ea22ab4796a563a49487929a3d152d89c1c7fa265056748496a83138e83cc847fc144593249c4ca3418992265d48894a829115e83122ff28e878a095d231321eaa8246876744e5a50d132731f2867da265da0c752a244f52831d2165c9fe7ad2c7f9ea8e91d3fe83211ff051428294747e83133ac542c8be51d1f42cc22b9154844a91351cb49688fd052d8995eca20ce646c87cb48b2bc1646157a1c950c23ed1f2fa8d12a5)
(br 81
(k 6 10 0x294870be4385f3cc8750a1e82bd4509f7130fa50a1e828829ed1b89879a850f415ea7312a2960a454a57d87d3ec7dccc9317582880cbe5a9cc7d2eb9)
(k 8 14 0x1ea578438f33b23a3ca4282cac7ac2ce612ef52951e32636325057f85291d8aa3df68304fc9792a2aff12a90bd44acb54212257c6c899cd922441ee7685abc9495b90bd490a2a2d8f629b2195bfc2d92e8aae60a11d8aabc8aae5f693236398af3d51e14a3aa1c7a94a3ac4c99922955c9fe3d51311a14e8d439414748ec4cf258d144863a89ca428a7928a8aac55e255ea52a3c12b39468224eb450ea89c54f2b987890bd45288795e261132f235eb2914a578af2951e03e95aafbb9ec88a34e74511fa0a52969138a846a5a52e5f4588ae44ae8a2948d25e3e3cca6cae422b62aff829152945794a8f20a3a875449115283a9e62ab97d8899ea57c6c3d69a44cfa7324aa2a729090549521a6bfc44cff4755a4a91f1d4a6a72573ea5d928b)))
(br 72
(k 8 14 0x4a51d11347482c2d124fc55cc4ba4a50a4ccb462482a15125c93210a892e6822848ebec2eaae53151126493211624df665948891e4a125c8326d1e7f931454a50894a9928a9749955c84448ba508a0a2496844d05298a974aa94a8aa655648490ca42b915485271d7d83165b13485931b05c957418a88b2ac518ab899ee522530f12d2eaae3b072167fa1e4150611e9b4b9291129b5083d8329e48744d14329ff2164899324ac90f5a4c9a083da17595064221f414a62a21c7928e8a8955c943da164593651815c7ba29e61e505532433b4c41d47b62a631d11f8eaa7157d945494f5454519153caf443a427525aa09418e931454ae22a7fd0496a871d8f8571b45f45616955581963e8ea1c9298a0cb45316b63fd373ecab98c859339)
(br 138
(k 7 12 0x1373309b4aa26589b52128c4a66636a4247546a11113c90b5688941c14a285c8f345569459c8195272957d1b1729cccd1f8ebec1e499909219c8519471430b36a24223315168e4c61679418a34863aab1120a14489b3cd14e626d052c50b3d51d4786910e8944c509f71d9493918425536972229c9e5721132ba6485a3e475212828ec7d0ba1a2420b4512b1d449395c9842ba1649539a291f8e9e5570f)
(br 144
(k 8 14 0x499468929498832bed12414fb52a0c3d94a20d12a10225f66521e9cd048ecb505458952c5361379dbed26972ac4c94226ca2a4cab56d121f71b3fcab9891b136ff2ad2ec923a9c88f0eaa2a1e8ea8447ab4f63149520264d347da028e9931b14798cdc8e98a1956345192ff4481cd39adcec9dcdc8ea771b12aab2721371f31592ff4b9e4509f61ed41558a12c42c962a5418a0bee72282ab12a52bee3a51529132ab0839ba5226556a50f64a6823c94226494a8b114e4a332d6e1e0fa931269908322556a112e49b15926d)
(k 7 11 0x58a26c923e8ebed051f6559244951d44d92829f73308dc451d7d992829b4a3043d151394a3b0f1064159220c89b26d2172c94766612655b2464c1464a3a87a28419569544c3da170587885a0c87a3aa12ad464ec17a89a2a767b095559055c888ae4bd3268b411119c82bc461e64d4c20a7d564b944855a0a83326630b146a28992ad2a62c74f32d))))))))))))
(br 121
(br 93
(br 131
(br 120
(br 102
(k 7 12 0xbd48c285325c8a1a4cd4524b91429989cc42651e2024aa34c54f9371c49512b3916e53cfe12a9f2dcd34914f0fb3f8bf1fd47594aa662e0fe0fea1254d34989cb41651a4c84793e59a349512a993489f4b43f96f1343cee234b7156c5819052544acd46185f255134fb1543291491a4999693b11e5992b493b853d1aab11a9911a4a932b78184892a9f0674f95116d327f0b34fa342fc9f94b154325)
(br 97
(k 7 12 0x9f17ca750945316072913e12e4fcfe621dc62a865207d4fc149f8714fb165b131465085e9c53a3dd5a26687cbc87bdcea25a8721ebaa5a43d3aa325e4dd3e87bde6a4ec11ea32465b4d11a28ca748ce487ab58b19036cfd454cd1a569520eea99d89d2a4c59693b27ef70b94785ca3ea2628a754cbe062dca911ec52344698a96cc413e3bcfd5296a454325)
(br 92
(k 7 10 0x23292a641668d928a7a3d564953112a2ce4b4f24b134f935496767712a3fc7fc5e6a4ec7586827d1b310a911e8da2c8e0a23432a745f9d44ed462feae4c666958c8950c69d4642551ea92264cd45978b37f8972cd3e5151e8d92a4c11ef708fa8cbc4ed1e5faa64b03)
(k 8 13 0x4c5294645998b25094a629fab93116e54c967e056d15532912b194961e772964c45498b259f9294c6ae28297ab4c5a2a4c13f312863b96745468b72a5571fd434a8a32548d62cb415a4ccfe6209f62d3632277459485b95262cfc32446aa67f3b2969fa864a14e4652e5b93c9f97c62899469fc32a4a4a9251c58a9f96a442f58a43c9fafc98a529f8293109f3dd2729a2862cfc5f11a971fc4b93f5584a98526415454c84cc5d46bf0a98298a143571c45d28a993f85f51a7e5a7d0b34c8bf324b716647a355216e6291b3114b9ac5c4a98a2360b23099a54478fb4aaa69212b3520a4aa36af290bf318fe2556e6289d30859a44599a51b251574a88d21cbf18a4aa7e97194993148c9fca45b85b1fc914fc641a57e2d2469a454a467f25509310d24bc82a7e473503f9229fa5c657aff))))
(br 123
(br 102
(k 7 12 0x13716e23647492e40daa2a3c96a7d1a2345cc1448cb52e23d424b45bd261e23c7b26ea2a7d7f2513e2468f0b9a2a6e9f4685b94593a7c5896e8f4b89f18a8f5089f5f84698b452865b98b2d4961f1114221ea16189398d3e2fc9ba8696a1e4b5229f4690f21e96a5d6f29)
(k 8 12 0xa725c5b92e2dd424a5925f2065b9375e942464992dd2e4dd928f14296a8a286529f15d2fc9f8c85f27cacc3c879f42f9354fa465a27e5fc4427d0f21e3e9233596c653a09f96a5d0f18a46afe8a19229c59a1d1a5bc3c59afc50d571f4914697e50a7e53131923253729e5e51429d3ac9284be16e5f25a86a332f4b8a29233712d2d92d274c10ee919ba342d8a93049692960a466ea10c182a320a6912765a974f854a2c4e886aa446a74d6870e213b138c831a84a6971375092950e8a4a6269f13b319592b2a29e48d4fa9e1ec3043e2223e33394a84b90f4697f3910f4697ea99288d24e49e5223662c182882c9c2fd0f8889340d2225c3bc3c88a7cbf60a368ab9))
(br 129
(br 95
(k 7 12 0x1828d1452551aa910f274c125929272a8c767616254a3c54ca4d20c14cb14be12a4ed0c16351969394ea34b49294b494a3a92a1b512528ece51aa943bd44984991e43ce423c3291e8736d451a609515151d28b4154ae4496a26291e4a4fe43862a871d088a534343a3556cd)
(br 102
(k 7 12 0x23a4b49d1e6229481b4f224a6296c6da88f69991a345e962618954687b08e879299bb0d8aa124a5a4a29e62294892c44a1c75298783cc9d51918592b24944054958ab2f52e9e42469e9996aac2648ea227947a520f3251332d2528d14348c7556b7)
(k 8 15 0x244f52e44e53a59d5228ab17a89d5ca3c2e527979591ea61d7c2c5ea2c5868f24e23d872f96a5c8e832cb44aa3c5b97dea07996a3d86a112a5394f4398a5b8911592c65af53f8a0ab258bd462b0c27327a0892d06b24965a9112a145a0a5a4aa1e3a2557248c938b1a7cb5eaa947aac25f2913b25a8892b0c92ae4495299fbd67249497b0c55bd65ac90ab32682948a72acb714e9298a5ba8c9c96e951564688d4e98211e8d092a934547c9cb711e5654f433c94528a59d2fa8c9495125479e435aad52878e8532dc1ae7621a4eaa527ac8a93150d97a9c0cb39488699693a0b7aca932d125a2a6f393ca3d8613a3c92f469534511e4689caa28d4e953255c89c89127683250b92a6a221d82286ab23421e1a799cc74a08a4a3d622a421d1eb7accb5eb0f)))
(br 135
(br 102
(k 8 12 0x12514216277284f260c744b93e398a127e6e142614795611e9728447a6e9f08d3b8c14faacf227c730f6ab0b63d97a8f4ccb4524f20ca46a745f9e64a2649d062d6d3e3baac0ef1da1cde5b3928a5c91d49d3a2565a50c9b91e4aadcc518b1d18b259f82e51ac12865b89f939e6931114946986524a794f89cb43069e89a853e292508fa12b5514232d265a9f938509572d156bf18229e9544e5a9f628c10ee8992b2d25a4b53211a7d60d256f29)
(br 96
(k 7 13 0xb3ca45081dd57492222928d2acee552227517e55b150f1d156204ab438a91561f68b498e84d4cab327696b149da5a50a442cd2e558509dd6e7d94c4c4f84cc761a17e990bf8ea1c5fa7d3a49c1e48745d042a4ef1d12243a7d56f51465085f44ca14b8949d4854f83c98c509113ca7d4ec312943535414ee235058888b09d54a1deab9)
(br 150
(k 8 13 0x4dd1949423c654c98a04d4ca6a553144797e55a555226b3729c23e3254a553a1544c994c52528ca55231d13a5150a2644caa49527485a1846532652a56626485629610b34bca44c90a53e6b194884fa9f2929f190e6265562ad055486513e7342d24fb130e612a65439162b2fb0714e9f4274c6a14b8a198a27542635385ea74348713ca2c4be8650d5f468a1628a15bcfd1e0ac9c53a42c64aca8a949194a52269286a288c97c8f9b9e444cfa53aa53ec30ab3c9920ab548a94ed644e9569bafe72254b10fb50e6e0be9f5588d49d1e9913227cfb9b8b13251e8508d4f94e5f9054789f13e7b55aa692f5)
(k 8 17 0x465255144c92b2917b0d21af50f55c892af492bd4f24fc8b4ee5221a7932461a14494f20f28f61af42acc94a87d4fd4652c86a8cf2f59ca442929c8f68f0fa9387b39a7dea27d8627d724751330cf51eb0d1ccb92266190d0f68f7a89f5c9e47aaac61a85161eb250f5a4a220ef494468a06d46bd6731d08d43a7650972142b761ca67e4342968d324ab2a8ea828ab1f6265c864ca4c342d24828c92fe528691d479733b22661a844e63a2cc4151a8f92bd6a2a912e4d5924a5191f429c3ed5e52144a95647d8cb0d0a15953b0d424e5192728cb0d7a14e2a52a255865cd762249427ce224b5146ae42a527aec442ac9709930d2e5393e791564fafce22fc1ed3e619e55259c9f93859e4a21e3abf46ce5ea9d))))
(br 79
(k 8 12 0x519228f0fa17d0147d14ff07d314959683ed14953162244ca4c04a4a9a9507689a023517deb291eab90d63b9723d5113e87d13a328993ed143eaab2996a5c5c8f2609255e94d13335133290999a9e5ea1d47d15fa4a34798884a4ea3e855404f2f50f31191891515490c11fcee4788fa29e44a8fa991024a922244b24cca65aab05f14d590be99445499b83fc4c19d2a2fc8c338913b8533f8811f4bf3794a844468a7f8a1122a29fe79ac87d2848f514ff44532137349828d25a175ea9107d898559f4be99226545552fa8652287294c4abc457305)
(k 7 12 0x3ecab284329fe7d89f9ac9f97c3051a7755adc4e956948fb5c89497277142515625e97e5e162559dc4b4a1948589dd573f3f86b3eca4a85fe9709fa344fcc35e9e622265494744cca5115085e8b6a2923372722c4948d2c33b916970ca1e57a47522a1aae5a0bd474b155a2e4627f3749455c045591ab982905077a4c75f68f))))))
(br 95
(br 123
(br 137
(k 8 13 0xb30de5ca8c8b9669b11925a54d0afd2b91a972763f542215663f44089578a8c7ea2242a5ab33e99a7b0b308d909fa9734842a64214fd3da84469fa973e8a311a7ea5d72c90549f50a3b87eae52e4b492acd36b1166234a9262fd3e9191372111a3fcc58ccc44d8c146953291196284959a810beff598c526c8d98d250a1fb310c146862cc48d7e9a44c50a5988560a6c909fa7d24a94b354218aabb3498bf430536628b30eec146d143ec862210b3110ab31020be9551434b16622344ebf52e7d0629a692948c525c629ed32cd96a7c789722144abc6323342ce6e7d0992149d2566f31262b97e827d2e7d121428973e99ab338850966691fa609f4598f294b34b9469213f46d10d4850ac105f4286d55c429334540acc3a8994a89dbfc2b8bf5742cc53693)
(k 8 13 0x24b0d46486a322c48d90cdc88a06484fd8cc8c928da519fa51e430b0a7cb4f192c5c11ac12a6521524dcde421319ba7c0dab13c95213b469b52310ab34ca6c7ea8a5261e2c459a07374ee42699284fd3424b5b8785f9bacc1a47d90c8c2cc4a8bf314fd5c1f62e3f66e17d2510a17cf73759842c84fd9882af311f50b2126e98bf646a12962cd4b9b84e92a2cd0b213f646938cbfc1fa3f623318c8fd274819b4a29e27ea5e4ab910b4e90b217693f5425c90b5145cbf44d9377fc3d3e27c6d21e8b8a17fa5c3fe2e858ff4f9ed32cd))
(br 135
(br 96
(k 7 10 0x314439425b4a288db6a650aff2e426c970fe3baad9a14942a6c977f972fb142135a4a34ee0fa7f25a429054d542599ec3490a874c92911a1f662ca50b4909766936a14b53f1310e0ea2a53a8709abfcf2548ff34a153e28b234748ea5b4923a96ce49b8fe21c7d548850a395d0aff4dc8532f5)
(br 159
(k 8 11 0x2741dcda3d966a913a31532495530d04ba3485a1e06889e22066d24a7b54ae413287a18b313287629f6cd0851fc335427b2b87f19a5ca341ec853eaa4ee19a5ccd52e06d4693a0e31d41459c9552771431ecb35498b2d1524ea6e86a150f1308d519424288d23c2b9ed5210d3da144792e9d166254f6a9589170fe214cd2a4f65709d89a5d320eeb31527b25d3e1374350ab110d428c52e59a9f17286886a64da599454dd0d2e4f6a92864b8da1b55285a750ef5)
(k 8 16 0x7f973191257fa264852d7adec2e51d7e8669fe4da3e4a1724ea35ea1724ec74ff8cce47aa2621d1310aff8ca7c9099a8c83c4fd34962508694690aff11af51037eae6a211ef5132cd968669ea631722e5ea8d10a9b4eda4264a17e8558f26d549454a53613254c0ca104c9528726ece857f97224aa92e61a14921b5742a7c429fa0f68d2155277898c512925d3e1fa7d3bc4c479433143daa556f59688ea9cb928a509034463a545115c99b2507d2e4ef1317250e72549434cbd53b230a93c4aa0da991e2a92150e13e4b9f45490a878982352e0da9924aa943c0ca116925f5b4383191a629a53e0d2994b90d13229ea3a1e932526e9d89da1c97adc64aa857f8852a5ea1b4a91624c88740c4cf5142cd96892a6cf512e9919a7aa7d3ab3)))
(br 126
(br 127
(k 7 12 0x4ea4c524cea10b39ac9d9c85c9b6a211a264b142cdc4c962871729d989170854c952875981a4b94686942d4426259cde7291a752f030fa4689d49937428214a1a5a5c25e5e1566eb3a484fa469b99c6293a930aa48d372469bc14c5a8891a6f654ea16af19091a7d8a14911a99276ae9f9889710f632624c4aa4ed5d66264b1132b312e98a7490a6231692c1498aba4655e624ba7c59a7498a0a9ab054313)
(k 8 13 0x2329d132f112e53849a069d3c50f1d2a61dc153494393125cfa9f78c4c4c8a104fd5e269978b348c8a89f6266084ed5c9749821e622752f2581ae4349328c84bcb49d304304ee88a1e3a4d54944448c43cc64b035c8950b4a86ca06d98a6607253059a3053125c23582989231827d2845897331ab9dca8a5a9189527462a1488a6496ac61544cb16ae7b9884ede4236a24ea97312852e4144c91b312844cb15829f132292b2a5a43a64ca1114c9f53ab389cdc55c54a1d6609b4698b01608c113a4d5834725aab966609547889b1f53a97898368554bd444d6ae24d2e9d111a2a6ac15c8b92645c9325511a26a8d5c8b926b134cb059b17))
(br 120
(k 8 13 0xa721b5724b0312e538a93050f1d0ee18b574f89327c1f6691dd52879fc4c4b8ee496061ecc125d26b91424e9822750e4b9134c90b18b134fb348289b09b49ae61a18b332e4596671d8584cc34b9132cd8193f2cc549dc4a952254c596957485429f016d3f312ce5a26d4299082a667e598b330536388c162a4e273709d3052649542266064b503152609dcfb1254c92e599829b8e84967e9513f4a93a932849283dcc4974a98b2d8982752e9323aa2a4b035c8952847b3049f2625253144d255093a608975ca4c243574b5f64fe069966c5c305522cd3212e793045ca2e389361c6329d4991d06d3dc644b9828bccc25d2612e674f89b4cc85423142750243acc4ea5e06ff)
(br 129
(k 8 14 0x9d24a1829953c34919824b94e16279274c124a86aa50f1d21a92a6226e4654982b91661668792b3496a42608c94e89d304193334e846c15825d09923582c58693104d90f5198c944c62345246a930572274a913a4e4db25139549832309b21a4ea352e276462a583217a9692e44389e9916660c444cc842cd263390e2a2994d98b2366cdc908f214e6d0f281969823253a2a4c14b63a28a5164a9d3057248d3f156652cc18b2330557016694513b2110e26cc525a1ae428d91855932cd1572d1329d989b44b65226d3ab324258c87a889d4da5c274b94c88755b05eb1718227454583318b860cce3a3053345c4d9532313a4ba622a58337908275362cd5339043acd5226ca94ed145992e09d279374bc5cdb510275929b4b9371329d59c864a09936983372e4908b93253a2e49960a6c29e4654443accc19baa460b161aff)
(k 7 10 0x42cd29f13f248b2ab1373fcd23fc46a6b1394a8442c9b4f9561a49f2ad4225227e6e27dfe6946b048591a234b24041651b1394a7409b9193f0513f139b87a9f689cfc9892f2d30492a269d8b844e46a893a60a35fe99))))))
(br 123
(br 137
(br 75
(br 135
(k 7 12 0x6933692850b38caf44da844367624a3aa6d4248460cd47e8f24893b255e8a11425716e7e9944a5192a9369d42d642dc214d29b90859cde324eca2d265226c11b29609fa693366a5103c57a9b142b710a9916ec90cb49909474dd358c83bcec9aa8b49949f42653a132652047ea324ca74fa2dc3e922fd26d422c48d1229926e9f941af8fda9a044ca75672d)
(k 8 14 0x29c495e296a44cd17a9b2e4668f1489726b1362f89ac644289b5ec86ce2f4c930c8d3b9f417ca74c96e6489d215862e49b22ea7172569dd1b31077244cd30dfa4d47893b254da8488a5a444c94b464cd4e2434f12e409378c95727729288a5ab34684b5212fbc56f3f1354a59a488fa292889c42ce228d26e5cbf6462364ec842e67a988852566efd8c91916e51832a6522265fa7d2427ea84488ca4e9ac16c668fa81276be7709946a32122997eace5a24c496be7727a96a6f192dde29f050d464a526520b34989b50c95e2236f18c89910e488fa2ccd28d12a5082fa85e2b70a12f5e29b0fa49826d0ab310a7d5e826d0b6510a4ccd52550c66422d321133230b342b241668512aa19e947928a12ce6e98c65faff))
(br 79
(k 7 13 0x26ca990c8c90b04526521ac5b4c91109d334b7253f572173498789d216320d65251159d14c50ef0f60a344899a0ff42c6537909fa4b58a4a43a90a9b3164633498bf4a91fa4893766b14f62523da4494b3417c4096d36855990d4a4a4cd410a4897c9b9bb1582a10a14d919628992842da5450b16622625542ca90b65e89150b14f605b0e2931dd1b250b65eb15664a582f1)
(k 8 13 0x1829b18a4597c772cc9f82af2359a15fe24286cfc429fa274b9369829b149a2a1a770652e69296ace1e8d0be59854cfe5a1533f43cee2a49b2cc8597c4d966ff49bc4215521e286cfc54a5a1e2a93f6470f3b84852ab1274fd314be2a52d24c7e881878a97fa1566c90997fa1e50850bc478bfd360499424ac85921429378cfcbe10f0f60adc4a52d789920ee3c462b24489024953a495e2495728d36a475f3782548d90b2485192bd12534951988694c5fa1327b30c54d2a4591a69908b723522a17f8bd0fd649a47b0ee8d0f632442a350eb31213c8c350b061ea7)))
(br 89
(k 8 13 0x12f2f12e0d32546a3c123251fa4292d48cdd1a215429f08d8291153e323c440de27e90f40d11a28549e28fa7a364ab908796d3e1268f149349729f46843d37295089b23511236fd1497e86927cb121eb30f4bb34499492f41a57a9b17a4866efd4b834c3c9324245de2272334a9a89b4915164703468fd29c4899a7ea7d421535115321028553219bc145e8992a5430f0a154b261a21ca727c4c962972924c91e4bb241966e1515266ea7a3d1a293634ba4c1a51e4f8a76482427ecbcbe850be911f434893488fb374baf43c442c84fd244be2442fa153e53a8632ff)
(br 83
(k 8 11 0x30cf10793c48d0d248a85ff23103284484d2bd7f97256ca121f6761a5c27c4fa46465c897a1e976192323cc50d24889191a844f8fd1b4d230c9e9a450cdd2ebd7fc64618912e440de221522adb0d2e43cf126e948428f2bd87942ff2e5830d25a8189923440de34f20a8c83a9bde32f0913c9e260a7d3624af11e27ec1481b249f5c90b4649b9e26492d3c478c3462c64df4f1829f0b98293781846b24a131450bc61a1faa18ccbd8620a8ca1478951489197e84898cb706d349228d0c327c85236a33790a8448ea2306d24e551488f13268a1365b44cd451b3790c0dff31)
(k 8 14 0x91c6478a0a416463c61e1e2a136b3436ae44f87ea7d426484657aa1368c92652e3f4ac9532143c2a643031214686d548a962c34498629a44fa45421227ea7c975ec65fe3c4fd28a445fb23103469926d2327ea5d724149398b111439fc3d9b371e2234f12866e5b82e4a12666f2f232495e34f378f1233371e2b77f878c9478ae478a0a508a149cdd1e206f113248848a7cf223cad24c42e06991223c8952da7de224c82ac42458a244fd3a8fd24486d5d0a9f50cdcbe3c466a8451449b3497cc51e7f9b418b374793e2228f1fa42a7e6223c9f7fc66463c45cc3c8784451a31543314fcdd82484912320c121642a12e49186cbc117215090d81bfc60c3c90a324861a19a7e95d1e51492d661e2841a47990c0dfeb127286927116ff8caf52e9b))))
(br 127
(br 125
(br 120
(k 7 11 0xc51366d13a5f304b3232274cd9aa5c60adc62972136753155248c6d4ad244e95a2329d2b4ca628aba1c7f2625f0b79c9b52b650cd2cc3352e5b97e6a6288f2dc5ba5d2aa104dd1e4bcd41d4794bade4222e8f2dc4866a4aa5e32bd)
(k 8 15 0x242bd3d427e26aa9212f60a485ea9718a82905429425e9397aadc4b9829ca0a254aaae44cd24a1142c18e84f4db272029ca5cb78d81fd426d2cd1713f284db271624c966870a149e929c88f28532970853d6724c982b790b344862e43858d6539264589214cc351911958d2416e4f933351228510a959099aa1011c632447d3cab43ca328507d9aa6642bd11d9c94b16e479373716f5b1323891b3f90bd52e16266c5c2c62e9f04cc857a2156266a5c13264d464254632192a9273192a29fc8692485ea875991d4a52145c47692526432703cd25294350a0f31d48490c9dea9723a9491313749142215373790add830f))
(br 89
(br 75
(k 8 14 0xcd48481a1a809eb5109d306468d8a893b2517264c361e78a6c90905335e33510a10b1b909212c53a485e31923648d0f9c92f13a8dc8e32fd0854951a46492c8492b3490c15e2272bd26a21cb1a8c342150e58c661e2435f20a4389d58d44414872c6a30d8188290e2a27158c0d197ecdc1828d9189f8d84c899488649a48d27c464d2b142c848c8f54ca7438b344c91d08f35a4b061e24cbd119235272511b057893b277231425e8c1a4c3c4fc6ca291942d5dfb13)
(k 8 15 0xf1090c15197e893232bd7889d21a90c14f1818852f61f371e26487ac3cc95899b171492850546860a84aca161e1268d285fa19a8d11ac127460a8490a32bd7890f0a4bd61ecd10a2469bc858223735669faa113f315458992566bc62e9f20a153050c54888d54b260628440d22c97e9030febd7888510aa10d27a90a50a643c4d2bd152458f51a522c910a5c94910b192427895313349390d3217aa361ea72427e8fd4c8829578cbf40a9abca525145ab9530d1172a6a3190d2515324951323d5349428b92649caa2a97ac3c4366e484215324dd530d22e54c961e122429fa991453f44152f2ad464aa991c0d1a4642a64af50a2a353252492cfc82a327aa4b5154a14486a226f0d10a26e1565f5146c95530308b1551a5252510fa4aaf131162acdd0afd648a926459d3745d1a54c0c34a3a32a4de287))
(br 137
(br 120
(k 7 10 0x629824daa4970c54dadc16ec536846b15820b75689f2dd2b3109f7e9f49f8914fb14be9309b2de0a629238c87d908993044a95a4da5c4d8d21e53eb7069458993fa9e62bd13626c98b1419dfa19d8b372f87ecc4c56084fc6d3f2361fe7e6d252c15b8c31a44c8cf2318a33a373118ac1538cd24a4ac648b89ed5d374fbf40ea36cfcbeb715382a6d2ea1)
(k 8 14 0x4a4993eaaca11054b8286530560c6c2a4629b45f438a15b8a8a34c50f22153a9b2a248551b386d4daa428850a2d52a791890bd4668852f4348f24cbd6427d0471624c96f3f1368b27e4266a841f6a21327d1ea42adc9b90c352e4bd23172285530d2926285cd05eb1d16e468652f2869e48da28bd14e5b8acdcd3ea19a82dd3297136539e44f9365483f90a6b5ba85eb210fa62897428ba98a4de6a4d6929f50ca5830f11a3250a5e8c125c8512ebd358c12dc9709f4ba144ba4cfa32427ea3233058a27ca74642ae8b9184ad5d3e9717aab07d29ea22f58226ca49329f0474b8d625cbe8b172c1abc16624dc48cabcc4ce5f22e4166ec126e8d9050a93ecd582b705f33982324692a51648cc18ba9c305238b8931f5234587d13220b575bc8b306925f4fa5d42fd))
(br 83
(k 8 13 0x27642a12f40a93ca8642f51424857a4e450953217ad6c3150a5097a242a12f61a2a5414e44c89d54c85eb231174b864a84bd9188d25c8b214b3a2e216422375b8293148c974aa8433a623692ebd8cbf434a624b87ea7c8d2664612e750cec524a6290f3167a79246958c897a6e12a629a6471912a8dcc57af11569b9050a17ac850d2424e64a86d6d2e1b4910daaaa6c11b51326cea928a9ea829cbf44f6a2a2b144e67a82a42f52a226ca990c364622e9712126cfd33c8c3c6a23c5fb4f21a828791a493a74215253c9920f243c35335190cde6303090af4908a8ca52182c0e1a46c4750f0f41482a461530d879051e454c34564f24c952a19bc85eac1)
(br 77
(k 8 14 0x2de0a91216a24e822c7990c1490a84db37137286322af1982bf48ca2e494958d93340e6ef103ca421525e93246d460a58c0e6e3f4f14f83c9523253a234db0305c9b51a64bf4aba06a7bc50f231173c842c8516143211eb391623d6430d4e892a0aa1232bd788b2a735345c4297a22eb150c65fa4e44593a2c4f32103cd6e721e49d90921338952c47895b908b1a89e62f252a222d510b29d3247990c36069720208787cbc0f30f2850a25c3ca85eb212a2a28fd919298780ba9f4caf44352e50a14285328d90c166ec1)
(k 8 12 0xdaf51431d20a508284f5b1c5c8b4b84cc14a19fc8490a46524a12f666152568a92746d92d9454ae6a122e90af67ef112182a2e24c48af4a108b4ba47278cbf4869ea1f632a893a4584eaa3653d62e24a2a642a4ae6a124abd0a6b9bd67f0f1565089515650b3505243313688d3f4c52a4f63f4f1079b4c842b7213c92a58ce52e3345ca72fd314a991892c3c2a60b2308d2de6213a8d2a647217a80fa9990a34488f22627990adcc51ea8298a4bd21061236a3053692120b5191aa61b03))))))
(br 135
(br 75
(br 137
(br 150
(k 7 12 0x949944caac94992476321f4f54ca74284c145a7e4645891a5ba928ccdd292d221d669fa64ca4713a5584ca743baacfa5092959c8c328a4bf442c64a9a329483ea0693272f88cc7440957493b82d83f6929529bec408a4a1499304fd32a844cace6e9f)
(k 8 14 0x13f1b27426e428b06f27e36465294eacc2664228652514f54d692c12ca1369d0f5245564ed96422e432ca58216e5d6329516f05788c11624c9945e93f4abc4b92386b1ea5e90afb10a4eacc2450a1958278a853e1514da743c89d4d8911b4855bc844d8a15bbc61b5927e3d4f24e90a4a59a4141a6428ea33657891d4d4328ef296087e9e28b13242c6c3d4cd90cfc49e825266a8e86590a52c12385cb34f124294a744a60a7a9295266ac13f646252b718335869448691b2753e3c521129a8c345465e9fad91d4348e93b5133486a3af10691e44fa64fe3d51a4356f219f8cd0ab469164ec844dbc42ae427893a2750b513f6462530d0bd1dcb391a1b451425e923a4cd4a491d4cbd5827d))
(br 125
(k 7 13 0x948f21e41e4fac1a497207942cdc3f4d24dcf2952e49acfc5192d484f25cb06b2c31214b56e133219a91b7eb344c9721fa5f13796a1eb61867560c74949294a9214a66e484fd336925c82329194a5537969295549099b37079618ab66d24b960c9c5c83066f21237394b56e4744deb24de2f21137aca929ccb6a212d9c896b0d0a4cda461cfe6a45d2d26e5cb064ef5)
(k 8 13 0x4349b24a86ae42750d4dbd48893a11ab926c78a1e3a46c9d1372d6685ca6e1a1251629d4b6b71d8c85ca349293a5ca6c2e51b5b7aacc5c879619272e42fa4ecd2ca81a5ac34784eaf48197a3365b5509399b69b28bd9ca3c3ca4e8e99aa14d91d22296b35660a104745a3eb2c314254cb112da9a551f270479429d11f2d8ed6cb38c93b0c14db0c2c5431d868c10c33ca84544f30d186a891a4b64e5b8b716ec39fa3c4350a2c4589e51e4e42de7242c36b6274b960a6deb37)))
(br 83
(k 8 14 0x992a50e4dc74558f2648439b479469034eae4438bd3253640d730d2729090d22d1b5493a505054865a4b69ef50a93b93e17a5690b213f45ebc41ed92a945877284bd21a94a14429425c8c91e4daa9a88852f490bd4a14e864a049d0f264932ab4a65b1314213254a350e264a9214469422852d64a462632421e9e9d87789a35722a454a8411f2d27532275525ca344b67254b25eab3142438794d8a1215865c8628ee59d214350a5e9e45eaac5652948a862621a992e41fd32ab0c35483a9fc854ca8424485358ab09927cbe4898737508ab6281ec9f8da3b3918b41869e5eac1)
(br 91
(k 7 11 0x3346698725292324a92866ef521a628ab1fd422ac96a4aa90fa48a8454c34ef1304ca523cd6c90a0a3ccde1a28527146909e29b14242b0c4c8a49f5461224d9c461cde42f51464c8f14db35f60fa8b1423ca6c4689927cca789ea1950a10d3ecfc3fa7d426b1423c490da4f22aca1a488d21a873d552434559f4a1949de26c1)
(br 89
(k 7 12 0x2442f52d48c4cb91221831346894c4d0acd18248878d657723660a6c509e34f6684793b25525ea11af55c878d243ea5b292362065a7892d1f53b192e626771497a84e5295246f256691111af55c896a44c13d4b908192972cd4dc5c214cd9f84890a99969827892d30434b341332d304ca78c4cf50218d68bcfdea60ae51a87)
(k 8 15 0x286872e4cd30d0d05c9e50e42ca99bbd4fb05f438829ea9290aa93bc4c8688749dea45d0d3d53625a0fa4291b4928a869e33f4b4791ea9d549dc7e98a3f4ee2641f53262d1496943299397e272317a1e4508f3372e5ea26ea4c9c9b8852f48193a6c1e66ec313749cf25189b26f2790bd47aae5f614246a6c3c91a0f24297c6b5091c4d8fe284f535894a84bf2710a1ac797aa1c0853c8ca475295b46546d24bd0cb2da287950d0d19aa121a50cdc5e865a4d9e6a2a4bd4b4f109b3354329829492e45050a7913aa97a9de26c1)))))
(br 91
(k 8 14 0xf105eb35e34f2261e2cd7d9fc26de23c4fb66a3c789ea66821aa9284eef189cfc7a99a0f25899a8f4d91d3d41e56347b35f62acfd27ef189a5c7a866bc5363f52d13662bc6263d478c4c3fa9ecd26df6c1122669057a8f509982b366e099314a12faae2626ca73ec2ac89a84ee46d363f54e6f0ab4164a40cab4a848aad4e4e482bf488a0acd9b890a0b37236957da3c46dfa565054842c49150956fd10344556cd9b854e5a8da8455b342449955cfc3c92d46d429f8988d9dc8da7df65f98844496bf44a963039ca3c252cd07d6697d3f1319a8b91e46d3efb4b90529c1fc9f828264794fc15373704fd4f2f93f375088dcfc9b8c52863694a7e0a11a771294890b4c97d57132520be3bb35564e48b9fc216023f8bf4f25a5e9ea9f8dbed8327)
(k 8 13 0x1eab32027aa324dd429b44c315365c854937217abec2370126ea14d840643232172d59835c8c26e4721142305564d44ca34524ef274bcb626cd136334b917319598a148c2e63219a8150acc55942c1151305422664626f5126e9d8c88ca44509f65a978985249596c74408aa9693b13222b91514b49d89949445729723a4b5225cb05f6fd172668cd0cd62cdd3610f1d14649ae496942524bd80b3566304599831d2e5f63055724b3f13f9884ec94c5598c5609251d52e9326e989663f52e3367e60a848ca423154598af43f4ca9293125d2a1ac408d2b33058b2d89bc45594207f4c93ea10f2ab7a92715664a1c9b192b926e2633748c245572da7bd6064648ca448cc748c90392ae42e49f9192e50888ae55664c4dfa43425e5f0308781c74a592f81ae4508c15e895494c596c4de2a7)))))))
(br 95
(br 123
(br 102
(br 146
(br 133
(k 5 7 0x1312849cacc509676f2766294240c4da8662225392a567371039882dcc5361334ecc526b9)
(k 8 13 0x2cc2849325d666921e83ac63f478b16269f14a315424e8a4ca62631622c316e529350d2b723526294a161cec27c8d838a5818a92958a27c46a94468fe7ea85261a49f2273d13a5492d672b02360f2b206ff4c8ff4ac949fe8d528a5c453e2224adfe2968a36a341b532b73f52613b4514595ca44fbc4a48a4d15129c95251656ff5983fa24a92843fa74415119990fa5a7d866b04e4e222329276f13fd0c88b154a12b3fa956613bb496c8d0e636888ad29f2db144ae6e5a551948a3c4d3b789fc167497fbf5424ed0f27711223371379dca49d942ff549ec8790f2a4991529db0911044d653f0f057998c3b4c0e6e13e46c5ca4c3ca0c0c7913e99a29454442236999c148f96950c3c5451a61c0e5228489a0613f1f2861e891e43d93e997889f0895bc0c1e473988fd91a4c448814baf5729b))
(k 8 13 0x1fab9099a2d242ce8b2908d595263fc2f5fe5cce5fb1742c78a4611a2dd873b0a52a6767b948294cb4b42c5b8652536d52cecb321694b0c3fa162658a08fb698a73549ee230716e9a9fa27d8625c2de82468b982a4e7612e4f934514fd7fd2412a5c91b29a1a6a829fa9395848e924a9454dc9581ca45251e9bbf42629498494a366e09f30a24a9a4c141e499a292a4cc99a8a6296cfd9b8a928a62b04b3a4c44a2a1e25545889fa2244f90246b044091a9782ae5371f0b63168a2dca53f89b1ed0b4c8951424fb16922a54909f2a4a12ce92ff0a1398935ccc5fa1ed0b1fd4b07b9f972fd09f26e924c89b5cd1407f3db150b2753213a7f54cb62224c0ff35545272b142294fe5b05b508b3468b30b3a8a94fe254a5549ec2aeaeaa2b35350a0c32dcb442c3d4a4b66a132751824ca941672346a5aa09e285a2a6e5313))
(br 96
(br 92
(k 7 10 0x11b112525162265145889d42a51b0521a949314a6062350b88a9442d3e11341257555b894a6234ced2b2630b52a8c1fb1f4451a12e3f4e71f0e64b9a60a1a44fa168122281a354a9b09d4688d88a1609799a350b528959317e92b4ba360a93)
(br 82
(k 8 11 0x2565492b2771f9cc3426e7b8f92389c44329e29c86516e4dbc4829e24466e7b20a78c2d333110b4c93707b82a7254c36761cc3293a991063d95d46aa6261527b2d246a6dff210499a49f898499a489a7c7f8a189a365650c4b1c441aa4b70835b8a922d4c25913519311ad068d9d9130a189a1b3b2223c677431379d8f189aa4f643d0510755226f122688a3e43d55257052268fbc6ee7b041c36da4c4ff9b94725d5d89a348f93323ef1988f189a7d3729)
(k 8 13 0x4449587f85acc9a98a85a8c629e2548c5518909fb35509ec25d06518e6b70e61ed2ea59e2274f13a8b742a4c444aa444f1428f162846933374a48fbc60a18a42adc8b9059597c81889265664fcdc414f14450aa786849a349d2824e8399a439a4d1b451354361e16e4f8af2927446c364216f4123439a1a78a7e8a85054d044ccc61a27de2c589a6c2dc359fa8d27e56284428b6b310a3f58aa71428f90a4150d62a7cf62dcfd16e46c3446cec99905389555050d485055b875415fa1426946cad262147b0a742a4c1a662504fa1850ab705b4490210d414b66142a7c429218192e2430325c8199c41642735b9032427350a3536ff)))
(br 84
(br 97
(k 8 11 0x8187fa9632838b910a44bfe3e2e443d4b1921f25a591140c52c7c4496d52c345388d21547079d9ac89a321aca12cca59287f28c52c8519789210d252c961a2063bc95730b20642925484a3ad84a9a4819d52e4445c9ff1f23f0320667172a30ce4449e8552892a266712e44cce7d1033a925349fc88a15669b08fa2625ca327e7383cee52464496770708590a521f444a9451b165a314b32864b1378859a428512189c451f09b9d4b1a6e8526ea5948f192a433b86913113a4a14486268ca4aa113926b211499aa32fdadc7dfe7b)
(br 127
(k 7 11 0xa59290d2a252c86570322692a1a23d0d1f4435254b9a4a590cec9aa3292820c8f909a46b95acc24a256430323225642929a562142fd4f8909a5032154a9b1422ae854d87ecd4c54144ba54899068512aa13e90d4a5190993a90a2654d4ac8490ad325232869624ca4a6d2821431347e4248d4d8ca4afd349130859496990cec90c7d4a7b)
(k 8 11 0x121b6c945891b0d21a11b0390cac9287f486570b20a88a1abb9624ae169b24a959074ae522172b495e22172586a8c4964247c96c96220e7219b90f41439c1e524a48fc852578929161535e32124278c9537869ec4b94625c852865628ca8a42968772aace1643462bc4789543aa5cf615c4458a4e8a8b161ab11e2155129f4d84ed5d46ca42143d9cc9d46c849ba2319136314f625e522cc9b4ecb490a524a63e146690d23b9ed291693dc9676097248aa7b0aa1ed2e4596bc54b13042e228925692c4c368694b837a55473b5b88590395a8c34a6d1324a959361a50b51ced4ab9)))
(br 78
(br 77
(k 8 11 0x12524a5d368bf3115d89a6213d3110b132cacc514fd91ae42ccff8c9454489709cc9682895caf44b89398849c9492cc67224aff4c6322069cc9449cc4a29032f64a975cac490a727890a4351f1424cc8586a3e634b8b928c25cea3c64aa10a331a166210d285132547c9b84de732548617318185ecd42f6327511a408e21c46744c9489898a363244a1566c308d8688524c43d0a81b0e5210d9c90a4ede2267254ee06c312b436724b5e30b4489340d2911b1112640d864ae1646ce4a6a4af15c8859872d0909658685051a048561af442eba2168598a4e32a5)
(br 97
(k 7 12 0xa1a6a7ec7c28e3e41ca599c648893586935262fd8983e92d41a949ba269710624af189ace3221e81c9424b112f54a2ce1f1935d2c4e64a40e421fe861e29cc351302dce4f151c1e6b3b0a12f48540cce4c4a5166278a52dc4444892a1b394654a46566854185b10a2dc4444af53e2073110344a32a51128c8a55ea06b33f90d46435c9496a7f13139889423c50a81cc5470b)
(k 8 13 0x1193f4505261fb312cd625b29696a42788599472d167218c89364c2c27c939a859927218c8b324dfa4d48d10fa5a57190d62f656fd39bfc44c24e76b1389210a39dc44a5a7729256435257f90747d0d127439dce51a272ff11a7f825ab389a7cb12dd2c24a3ecb4a3c86272b8c88509997e731124217e724cc0c4850a81acc81a4a4444cc0cbea30922c96d4dd254ca4c78851926b490d78a66422ab0d2072524a9310d9592b4364aa39ccec28e324b496c65e213b24d32f128f1990c4e16a504fd16521ac87ce4f19289cc441b673032561ae4a09792a2271a2a4d1a1ad2b17a4ad26f18c8899274b126988938ccadfa273110f198c0c2068ba57319982dcc5e27ea4c465317892b14b3117a29607259ca8e16b9)))
(br 81
(br 92
(k 6 9 0x11f11f4ad4b0d2760d2a54da173110d41d03296760d2b730c34a95372510b4a9334c48fcad4b190ca85882adc939589cc2c415315b9272b4a97afd)
(br 97
(k 7 10 0x88d14948a586c8414a6b0d7318c88faf4c53268a2a29a93164cec4c4ae9b9488994e69142894648c9122264a53ce61a853f442e0e8ca2613b5b936206173142820f3b9292d89a258a25b1310742c657a0851c6322069b92ccd13096a6289263298985ba24c592ced4af1)
(k 8 14 0x25286a1442885a14ca2f49f2347b39c84fd02065a9585896a629f62bc4132859489986834a5459a64216425265a4ca32bd789294344490a42c81a16694abc428a854082ba161a0d28590b2ba5417ca229c8fa5689a2e7b14f0b239032af172ef2b42cae8578a66629b0d24c92943d0342d0d9d9294362620a8f43423c82c36428910586a6496ca485ce485ab64192989c650a2068fa2e9b1368c8891a58b2b0a3936952b65f9692b53e070b25626e522324657b2ba3834912c526c4d926464c596cac96c2e6313089c85252428690d4c62759131077775bca4d221b51112c53d89096f5de732b17996a431385cede2a5)))
(k 7 13 0x1ec3dc641f5325e9422641a47d3d92195a8495af6324ed6eff025926699d889cecf65b824e267fcac899ee32a527695a32b9094972a55ba322588ca94ada32a13db0c428233332932134cc52a23e695c895a5a8fd1495a074d1338ba9b6516f3b1428fa767b52890bfc42c64a6921167491651942c4cb95e842a8421632bd40c2e6273b11952826c95425cccd869b))))))
(br 129
(br 96
(br 85
(k 8 14 0x53a2e0ae8596c4f19e6ec511a29d174de16a510b236028694182852adcfd20b0b2aa828ce369fa8d98ae429e3e8385b4cd0f5c85c946262f1526ae2dd4f1f11a1ac9351c1c14e87838549aca786c3d4a16d3311aa31070f20253a2e87a6d8b1d05291a2358b37808278cf31129504ce870c5949cc0e28d3a896c748d529290ee38c758b490a54392946c0423a98a3465aa93182ae63e4a41b4a34698b312ae62c760ecd1723a8a9224b9828b72a4b94ac2a4ee16c78a62675ca9498b163a26e2e63e770fd8f8b79590d47e6e731729b88ecccfd29321959394a531252909fb490eab98f99d1aff2729891f4de424851f25a98c5ea626e822748fa2e50e1e9b1724cadc4e52d4cb1421e66a98e896c3c19d0f1f25a98c5e16f5)
(br 82
(k 8 13 0x53d314365e13a78db63a62a0c62a4c2dcc5998b731546539273b25e9088d476662347f8a739b152620e8d2dc388fa41b15472b1265390e2563c50d83a0d523fc83a56a1ca4a92e51a0ff499dc3c47349c1ca7629ac3d5318b9114b5319b898c84a74de1a13ca7498b751c2c3351d8f8692366e29c88a63374a50254c96aa446a3b294e826e539a63f3123f1d7884ba1e8340497a1ea72622048d62cde1a1a48d1eaa1a3e988a48ba1e21e3f7b5c846ce45a63e9188d868b982cc42d8e633a5e2672b46ca499a1f1d2a612f42964991a6d246c85fe9b)
(br 73
(k 7 10 0x53bc49d33495bfc2dae44854e4dcf15b84c56f2116f0d7f8b766a142366e5046916e8509734a35fe0ff4a56f1f13259943376688d5cc14539373993727a3a45c8bbc427a57376691f1378fa2e53cc429ce71d0a73493729e630d7fb144851d0a0bfe433b5b90d034da662ff629372e424285b4972ff22e243419b9cc8b93745cda28285276424f4d8b92dd3729c5ca2e9b93e16f5)
(k 8 12 0x1fab910b7a87e91a9721dfeb320a8599a42deaa313729e6247c2bcdd9a21c43bfca71fe57428ff085ab850a15fe5729dea29d3714e4c66f0d20415cb629c98cdcceff62a6c438ff3d52e4344cb343aa0ab910b4cbd5060c54692b4ed12cd3d54623e892524a5fe5ca341ce3e47e6224282c7c15eda53c35fe850fa23f0d2424e63eff42bd44c47ac3421662f10d28e91a738f8f52ae11246c7cce27cc4224ae3491a739b84491b3111b297fb1536b7))))
(br 102
(br 131
(k 8 11 0x5b98aa317a24a94db4bd519fc4e9331fd4a5496615c96adc5b89962aa24b5185b95273252564892a65a78a8d872b14a256995b88ecad524ed664cc6296f2b062d6e5b3b5195b21d865b07f3154206794a344b5127f3154a21c7330d52314a92f4a898a99099a292b949299da344a48962952c3519ac8ba4a31652174730794a93a4cd94ae4944b6de99c4496aa219c5c9ce8b290b9398da265464a4ff314687f0fe5f0792a4b9a187f17357a8a1c2e47912a49328952e4a4d7d51959ce3a1e5293143791a4a51143aa586ab)
(br 91
(k 7 10 0x42c518e72b252476561cd6392aac12aab3c8730f29b28d7242c5ea5642e7f1f21626cab0ff0bb2cdd333112946855a343fa3d52b31318b9fe58c42cb63e1a4992a47fb293708f349532511e629ff2b054a35564dc7ce6a521e3fc5045cc167e5165b1f95851ae428e3ef1858730f1518e72d12142e6e504f158c5c88da2ac70525b318f99c1fb315c9e53689)
(br 139
(k 7 13 0x49acc3144e9728d4992d262314a996d3d4648446ca4529524e8469cd261121e9a44ec7494a35472509d498692354701a59ac789723c56627498ae4f151c2c28de2224a53989691ea51124c95337132f12e4aa2a4b93c82172daca5254a945caf53a9b25280a4a2e4a92642525d398991eb2951a36464a41ae4aa9216995283faa5661fc4693a494f25c9745ca8c85851a347faba6662ab)
(br 155
(k 8 11 0xa524cc304eb0cfe49acc2a4b32b81749e8d31526294b33fcec5494a23482bf4c5499862a47f59cac54898a9506112a12952627e1fe5a4ea24a959c2c42d12528893c49d3f8a911259cb4599211fcbd44a74ae1512bc8d311312b9325caf42a566125adc850b44b0c44a3e3fa163c47362a94ce9b24649454a941fd52b30a92e4af233892906d2bc8c4e952b311a3f93a3f4286d30b3c973312e93107f98c2c5950b98a46574c8c32465709ba9a822952346c7c52898c469e10554acd312e9fc282a9266b2a786d3f49998c2cceab)
(k 8 12 0x2430b14a1669fddd567ac3c2ae4aff0ff469fa14a49bc4b927461cfe16294b31873f55c7c80a3e27e529671f558234c395a8c15e5e3c4b91e25ca647893aa58fa6c95899234b329436846ca54a950dab98faaccf570b9284f24e9522a5122a50b52848d56ff1435595b4d8a9359eb0f282a28b923a46aadfb1f09faa5564053178c2cce1525296c528ce3fa6c909e25cc2c2526baa8ab26d421fca9598a942deb0f256a08952e45295665506863c4b929a91aadfa20290a74b92869fbc6171fbb889294509521b5562354a7321e274ab8f9fc3590f1731f4d85491a5292a1b5731f5599eae87)))))
(br 84
(br 97
(k 8 14 0x11d28325156506171f26e4de830d0ce5b86b4350f2b12b21b2f21b370753c93b1fa291f4dcfa033b164a2847d90cdc438e62dd471fad8a1156c502aa1cb7928ab42e6f0d14185c7c28b6d42d0e2dcfe51cae7e8924226e029588d25a1f48962a6e6e47c8faacee25b1f26e8f93f959fd6ea5136224ee10ba7c952f4ac56d2b2ba1737338ab23f5723e95adc2d89695d361c4675593b373facc484ffad8fe4b5453f63e1ff734dd1f1219ba3f5b2d92543486c3c19e56ff1123ea1a4852d38cdc12d31a74e31f4da5c4b90e25c879984490a731595461aaaa8a8728e564a50d3c49d21a7893b6d10a46a9c448f14350aa33589ba7e998d6870e247545959cc2b8d637a8c4699d5707)
(br 127
(k 7 11 0xa0a7290a7486d444d88f8f5494d66d5599c4d89d55a242ad0e2ad6e035c95e282d44495e29d2d8ab1568d0ab3164a2ae3ef11514d957050f1235566b33a943b91e08f92da4772a8774eacc11e1f46959caeb68f85ccad0d0993eaccb656d0d4951f121af9faa8cacd623e751c44eac4388ce13b1f1fa953697)
(br 122
(k 7 11 0x26c731fc5ba0ea31362cd074788d51d444d8e626c6b3f90751ce42161a5c93a294b325e7621a94b2452cce4ea94d627491a5286b244ea953648c99c5c91cdc4e51b0755db45990d2744c87346a8cd60af292464bc34b91629d4d891a6f2111f247373393b291070cf2346891a0e8d8ece5575704be769710e21ce7073586d25d36a7)
(k 8 14 0x97c35370aa274f14b4d7071218090186d5c35a169796e1ae0e26e78cb49d1ac4e9fd2f2b11291892a1a8fa564b4b9452360e154755983a92a772343a92a4352b494aa8948c1d4ce2aacca8925a28a29d49588c1d5643c444ce51c8c1550e8bacc4aa5d3642c9b25a78a8c5593a25255a36a28093908d9cc3e1a2ae0e21e43e7f2578db42ab014ea1a47d560774cc05e3570973c65e22251cb60f2b52c7444a0e2673b16d2e276955189c87792d3c46d144a9252a925359b4496825463a2368b23033a368b0755823c469ae4b512b64ec8710e9b2ae6643421e1e8bc94d76d1360cf1d55d5c5b82dcfc9d439510e29d4b90d495114151d08d91a3a97a0b4533cad4ab9))))
(br 81
(k 8 15 0x2f4990955b9925e895215323117a6292a6717a42d2a42d8a790c92654e4962e83a7411785adb314ac7422ec52dc9b34a5e9d89b2de3a23eb78584d9a52f42c8596f1d3388bc749b22f0b4ea9485aa2262b73c85291798c2d3ab921662aa2969253c842e62a74e92587824a794292d44b160ec31124c8991323c56f1f9889523b2f4ac0894c9269d358bd47c9448c973c93a45c9723ab79fc7c5ea7e4e90b4156e274bd24e5f315c8b709d2e54e13ab98fcc495a1e324a29e4b98fa5d86fd)
(k 8 14 0xa530c30d4b3b04c8d25ca1a8330d2b5296c6b0a17f97261850966ff30c4c9731d95bf45c91d528a5618b930c8f986a525adc0f26907992cc51d3a90a6482a8f27521586057989314763eb74a88fadd72254b918664898c7d0d34a157a30c2f725a48ce4bd1747e5a69083348e2b952a6c224b385844aadfa26e53aca428c94a8ab3264b314d82cd1f4c6428e8c992a6c4e63e2ce4a24cab26662fd7f89dcbc4ecab3bc744ae5e2872f9d838a2486a62958a7a1a663a7f1129b262ac92122f1d07f9b94f314cc2d4a29c4bd4f0d404435360ff0d4c52d85cdd070ff43d367e887a6e5264c958610f52c7461c942da1e4fe1a43e3a1b45b98c2c86a3a2964a2946717499c96629b23e24c958e89924cc39291f1872598bf5729d)))))
(br 135
(br 96
(br 122
(k 8 13 0xa912eb3216a31527b19a9b23a29c629965b49053bfc599469d9a87d2741aca73dbfd52214cd10aff4dc846295229e1620c9721d0b5989dcd4c542d463fcb929c9695d3610d33acca310d42a9cb93dce426420d3aa99083150b96a04ff2e69218b2f17240a8c474c69b14e4fd0f0b102329727b9ca94266162142b94ea923b3986825d393e90a9b7f8835cadc2a50e7f81d572a93d881214977d89d2e44b6929ca042d8f64e9728785883204a53343fcc25383496cae854da7c2429927827a941fca740a8e3154f3fc9b27a64389363fa767226c7f1363fa74b903fa6e221ee5a2dc7f90a659a1d43d9f43d946831661d53e1b47d1d45c9acb68712da49214b68e829fd52ab)
(br 82
(k 8 13 0x286931d09b508a162ca451e8650c842ad425268662cb45181fe76832d92d4a44ec744e67e4e6a73b358272879fc755707081274b9276f10d63fa17490ef398e939103499684fadc3f946c527e26ca33187f272a31ecee524a49ad3f6d9485b9ac8b96e7f1fe9790bec9d98a8584699c7f11a770b985a1d565ec40a7d362e41dd529c9395c9e3432763c63b0b3dc7c8f89dd463a2a6422a29b02dd46774b09d4da5c851519da3ea99489791a21ca73dcee730d)
(br 92
(k 6 11 0x6b12e518ef3b0a925d3e23415275439024c96d563f53509f4490246c15361fb454144e8b73ecd5471f0759c9fa4e5f650c4da867ec7c4ebee8a15266c7e0b11)
(br 102
(k 7 10 0x9b20e8305b3c536a111f44e0a44d8aa309b9e4215e2674da0e1ec10af133a6e269f13e10af126e898691f689a49952e44d064ed1f44c062cee526944bc54621442bc536b7132485f644c8996e5a11a871324689da7936fb88851c7f89cd43fb150550889936672267709ba493553e267f07f0791953e5b9b862d0465a4a1e3eab)
(k 8 11 0xf125c43552788a95595416d562ae0e2ade24b9d455850aad52c509ba9253c7caa434ab20486956a962a6c1e229ca986a14f618a474fea11e2629525b558a912e1f6974cacc328659a98a1956ea30a9a28579a9ec28c4396e3e508a914754cd4eeab3e87ec7c4693b3541415c41a7c508b6ab5483eca5e2c50811fcf62b94e252f15b90d20a94bc4308ae5b4fa15371307d2cc9f29c25e6aa13d95625290a143148527cae5b4d82da6c548a955936184a907d94a14b626d2ea10b74bcee1a16e9711a0d275215527b2ac628a4ca489a932142a6df6ff)))))
(br 102
(br 78
(k 8 12 0xfeb311f2ce4a839ac4b9664a60f3b12e30cf183966fb09c9fd661ea5ece52983aac8385b1ad4a1f6a541d861ac30e0ead913495074496d6641c41cfe4fcb348d0738ce43ba6557430a5969258884fa5dea1065b59835c44f50b73b12e43bed861ea949255b62307071174feb30eea555aa445c8792833af646284bd4b833aacbd59890a229cd0c88db45ec954a9b11d4863e2f4a1928b6ce43ba6f1f2429cc954a17a7f09f519dc8ea3e7a91d9299d670b)
(br 159
(k 8 14 0x5b43c5535ecd48ea267aa3eb7051adeb627cb75c8a514a54a1c21d529f11d398b3a7885b1adca0a224a4f150d2e4a31443adc8ed2c9aadb3b838a126492a2247aa4b97a9ac4dd662e5467ac2c1fa5caf5460a9225474512a8f142f161bec2949f3987da9478a84fe28494972a31f6599293c5427f9a859af4525e2a108ebc543130b951942fb7e9471f7331846b1fc899dc9ba841cd1e5cbd5523c4b926e5cbd6167b062a54e6255864969e0fe992545292a878f82b8b33f8d74f14553e5afb146294e71f1215063e50547a4c4cee3f4c51138298a0da8d9287b51d2aa9024ca58a0db2531433a55527318a1dc92a16675486720e92aa4c594a8c26626399494dd1310f25a79fd423f52503da55fa5b9cc5ca8c509fd7aab)
(br 150
(k 8 13 0x186fb26c4a897294b389a0f2914aab1123ed4a44cf626c899ecae2c6a78a54dc94598f6f54787da3ea50feb341d56a901029b4f96f5b4481ecab4cc843eea69bce4408ab54889d4cfe48d5351ce7495289b96e5b1567f156a95991d277390f655d260f4301a4792ba563e899f645c8baae462041c53954aad66277394a42a53eab83cd445d5608516d3651d6d1227c39aae0e2a44d9567dd243eea622f1d558739bce43f8e61a547295287d936559fc4a54a46a8c21d56a959b14294b39b8a922f3907f54acd570b)
(br 60
(k 6 8 0x1431d11f4f9425ec948fa2226ea9a6e4a23a92adc92bf6b6970b926cab9284d95725a4c8c559429c86b1ec1eb39a993eab9289f1ea1ee8a92aa492ade2307)
(br 51
(k 8 12 0x23e47cf159a473507f3ed07a488d2846526af18fc745e835ae4a9265ea8f8b92b66b0bd478bd5ca6c50966a19ec91966aba493550c4d692a11571f78c942cc1ce8685a94d22943c54b1f10a92a844d9f61366d92af51247c38bd48fc955208ea513651a25234cc8483a4a0ae92a6d0a2650749415d363c64a83a16920a959aac2349f17499216ae9b8fca4828294b39bc44ada17391363c56683cd63e3c5110a578a8256cada56731f8e91f2cc5a5325cc444d6d25a5418fbc44dcb342d7a7ace48f97b50d4a2968959a0e0894daf4ff0a12cdfa7badd264a56c5996e6285b98ab356e93132d2598a9da5360e44ab16b71f04a942ab62c1e5375)
(k 7 11 0x4dcb92ae3f0508d34c743485a4f6a92d2990e63fa35ea0f6ff42c9491925b485b93e854484bc957254d0414b49928a53992524ab723f354bbc427c51a542de9292a94d223e42a95120ff4dd2ef5548518fea50f69748d3321))))))
(br 120
(br 78
(k 7 13 0x2ccfa5ca647d8a9868b29c632a507d50e42949fa92843cfc972ce3a20e9f5c92527c8cc744dca78ec2d4b1f0fa4d9fe3ec59ced864649dc352552a147f93f8e87526e53cd42ce3241e528549586a11132cd361355995983c65864d5724844c897a775538c654abd)
(br 75
(k 7 12 0x2e4ff07ea331f5c87d89852d44850e6529527ea85fe7b14a30ca5508953248ea963e10a7fc651f25f135ea6c14242c64fd9787ec4e3e3c91923f2923b330c32e6d335b18a1132850b99aaf6a22431330e7efb07b52a6a2643d8e2a55491f23b135b823f21bdaa490a3ab70b99fcd48ed445496655486d4435a3e3bdd54b192a85cc355120f350ea4a8c342c64f33b)
(k 8 11 0x1662ce766920e599454954a8520e55c439ee3e1122b9ecb34296c5c9861ac7f5987f0998ca3b3b21a92a154b510732e64a2e492b0e0e791194a5252e4c383862c4cab942c359925252929471fe264a525a4a14ab8952e5253dc7d4a6724a0f6958f839d1c558753dc7c559fc47e1a51e428e9f626125558e6770fe1ed0a0fb3f9ee3f131070b70d4190d3982da1c773dced4a0d7254ec1cd2a125528754f96cf71f5c84fa14438892152539894d25132243da152533a85873f0c51f62647d7226d6623e5eae442a76c3838852263151942e3e4e52f5e99d4aa3)))
(k 8 15 0xb30f67d9cc598f207ba4a231f9f8629ad0596aac2255659a742151e2cd5618a8f2acf22ae5a166ab4ea6c9692d13f4b96749a288ca3a92a6a9199c3ecfc4fd0e1fc6716cfb2d5588cd1c4da5d3b1327e19c339b4284ceb35589299ca71f69712eb34eb0ca4a4a8c919143253c8a14ebfc4967e4e89719c9d039a246d55861a54f73f8f853d1b3f2744767e9588ae41669b274224ee5baae26095214ae5b92f3f619133ec9c92e918772dc9723b399fc7c3ca46515053ee7e1e52329e8e9f73f4a93b110953d8951e52e91af572a3))))
(br 120
(br 81
(br 131
(k 8 13 0xc594d14415522563224c9f62a172d0d2a988cddc85d9cbe25b194969625462a325fab8fb42ec62322a686c66169d216c19d8a8a772d24a0f6b312644b150b968349fc9325aa49130b98d2e26a505b87b2de77335163e4c53b21a3ea634b2629d8a525633574987926a9d5eae45ea3e9d90b4e91f608b73150b0b707b1727cd3594a65a314ada923150b89cb43494325a5889a648fa7735252449562153ec5abb34948c59693b0b39ae76858c84b438a754a6296d5255b42c64ad89d9dc9485cae66c3)
(br 139
(k 8 13 0x7f152629934d96a243faccc105bbee5a525290fe8590b40cb626a513a608a514ac14992b4d57ab91f68092d89885cb46e1a49914f7d88189cb4284bda792989a748092d89b04fecd21a96a3e12b2fc2e6252486af51f0bd85cc5724ac4e9830166880b3452c7462a1b314dccc4e9824d86b26aa2c7d722dcc514a62b059a40498a6c274c126d4ab9868b726ca2a62b90a5608892645de926996b342dcca4a89ccb54b1d7d90d4bd290629e4c1a2cc45484ca14c5a88953143f926a58ccb62757)
(k 8 12 0x42e020cf0b3ee3286a94c10fb66987472328684fc75f6970a58ca16868b933444b0cce10d42b0d4f4b23a12b10242d9cd662a945c84ba15861dc9d2ce6752bee322942963254936b9869314352d0579d942a91314d9f695d441f50a0eefb52c6426d4e224a133b16275723a16f0540480c754a2954526b0114b0d183055c89d304b73145e9325ba6c2965a4e9822958b0166890b3450aa44c9724754a254a5558951e41e4c6854dadc24c9f608a52cd311264fb065ac58982de0b3112e4eb3441662405313c9314eae44b93b4e91d4050d414ce5ba945b852ae60a112cd16ea580b06671f)))
(br 75
(br 153
(k 8 12 0x466cf01434ff1731f19a5282a93b196184ec95195cc1c668935c89d305ff2b08347486a3e54e0f3b5291741d9a464808bd95c5c5b8fd60c7d7207eaf62e2e47122efd2dd275b17a2f4a17e9532b7f9ac0fafd5c91d30ccd19a7f12561c647fa3a8cbf5424050720b0d2aa4ee3e8682acee0f1952841e76a51698f942304eeff142434eec323eb9549ec2a5fe6691f2f57220e4c53b96c654a334474cab92943893a4756eff49bec82a1a4951d0fb528b95ec64b397b0d97852c75fe2e4bd20a96982b7125305521ed722752d8ca963e12ab72f460a3e55460c7e0286a945287b5eae62e9b)
(k 7 13 0x187074351318689bec4398620e7db343dc4d422273b22686cad4a7f13b10e5b3ec2848ea1a909d4fa7b899724ec0e27f89886d4483a261fe1a8fdee767b5290716650c4c9dc34fb61aa48397b2cc34aa6a0987079dadc21c738fa2e47c7dc5d9a1272b8e9860391a542731661329330c7b1cd432b13e3d9864989339bee26fd))
(k 7 11 0x438f71f9f8773ee5a4fe76a513752b0c86a168ba0e157318e89697b0b20f3b126132932acef1d528852f53761a7445d361058fa2e45e17310a94e61a47e022ddf71d52b04156c18f85594a60c7e0a858fd069225393054b018b84b4f6a525292a842649d2d9425eaae0ecd)))
(br 126
(br 81
(k 8 12 0x284b71329d0c1246609562e544a107744adca99faac2de629b0a2a5e3e274368ab1ecee5b92f1f9fb0c2dd122dd523062e45c1a65630df73f478369333f3046083dcfcc14cc5d56cd0974993148c975e8c10f24e9821f52e934444baf495a33338b8b396e6724a5b9e49d20ac18f83eccb172263ecaac962f4922644c35c94fb8baf51103b8e65eaac7b25e4a5a44fa3a85d544c89f4bc159a0ee95216959f447656890fb055bc7e7eb9)
(k 8 14 0x1b48955cfc4ae7ec30ab5488baad36c1137508c15487923f310a1549333f082aa63ec155b34959f62628ecacfb5c88f17749ae41431d959f6736680b9829ce562e5f71f618549cc9d2e4284e616d3a5ccac2a53a19a7b24d72fb898a90f7373ec9d26c5b88ea624dc7d1111f98c1582b90b92763ec315230c9b478399ec9b9b87b3ec5ea6d72cd105ad8c145d1d9589b1e49d2925cb063eff9982ce2e88849a2626cd25a6692b44cfb6081f58313142cd9b9cc899869d11104f9ee63139b8cd222c18bae42f672524a18e8304f649a842927549cc6268cbfe9697))
(k 8 14 0x4052b3ec4053a21d5620a80aad6f1f45c60a62186a5306222ad2b82cdc8f8969824ea6e6e1373747e224a430537378284d93b2f7d83d537549ed2b1321ad2b54943512748fa56c11525bbedfe0b788cdc898b31ee6e40450c4d373ece64ec5ca89824e9264acd62a5424cc6b16e937dbfe9641423c9d59c051316e54a222a60b2b20a234a92de026b1429a87ac0513549ec9a87b30d52fb9fa5c4fc95d1d572de0a24a95d1cb72ae168992d095abd7d35156b7156274ab27e4ea8a2269aa0beeaf13094cb56f012ae4d8972029495757549259a8992ac80ca56f051570b8f9013ec8093f7dd8c9b27f132264fc9d929ea1331396d4c44e960a5349524ccb4650c1349524ca35f745026d2f2d1674b89ca62ea3))))))
(br 91
(br 102
(br 135
(br 131
(k 7 11 0x54d1d27294a94b125296a8c5191f4bacc4a58a6192d4743291e3dcfb294191f5987898a59c951da596c4752da496d8895b2b71112db0aa7494784a99461db4c4911b6d6e524944c92b29789ac0f2658e8b314959a3e5afb0f2488914c82f6727907993c4529a9949293252932d29296a0729073a2ada293030f3539385b0b6b30f22a8792d879399de9f11468b94b47913f2ce3e81a463aab)
(br 89
(br 125
(k 6 9 0xf134c74294d2549353d5132109155858e3e897891d5c99c25c851728d88878a24911565ca363a12eff11aab90b0427a8990a6a56e731b11e2b31b23d1220d5256e7251cab4d6932d)
(k 8 12 0x96a345ea24851fe77097ad8ff3710a2ad7a244d25c847c4552451293c4b9a5a363c481ca45eae5362a43fa448d55d8c7897225ca97b9362a556085359a45192e890d6479567faa6b7491398d88f2ac7fa86839088d95683157499689111e8911e23556a90974489746ae64af51fe4b4ca5491d17b255c91d495e23fc7ac6cf10ee2adeaa9908495e2495726b26c46aae9210a234fa54d24234a960cec4b8ca55cb6531311223d522a5720b6a910b3f91b4f91b519942a4b6b94693b0e23dd368f0b64d87d35ae4224da7ec6d2e12534a142c8d225d728d09b3390b3f84a4cac146d464ba24339ee16c770ca678da45e22944791d4baa45492e152a4d3d133fa342d8ce53d133fa45571f))
(br 96
(k 8 12 0x2649727c5c8b90fa48aac979ba6c264338fe8d5589f1e2559c47893f11a4c9dd574912e22546b9359031e27113215d223c8ce4bcdc1e55678d2427d1212e33cd51a1ac8193e89a08f548ae5371f0c518b1b4187aa0c1f52e3d506242653c51aa33587aa0c8e92d5251a77558b93c444c84789734923e628fb294dc4c4d8c628c1fd1aab3b8559364f5398dc4455936445062acef1d07f25d572da987f11a7724ea31729b8b8a326c7a8ca8307f20dea0fe8d3baae42fb)
(k 8 12 0x8d91a89a8c4c9224a890a3aa0c7e26ab1460fe4c92aab11aa38f9ac244bd55952519ea18b2548626831032f51f55a3c1cd321dd0311b9cbd5524f87908540de247d72670bd9285e9be3e2429ca3496a366f7a9cd3625a3e98b1302ba7d1b1f3ed4623c8d91b7a95b42d2946e3ea321650c46deac589a0e7e890bd3d55627d06162224f5adc5d364fc9f26c9fa5a4293f7a9ae2627eab15b4fa7e559ac39a52788714781565a891e6d29b8f91f45d39445210852389b30d124dc9588d8c25483479572d22e5192d41d6df6970aba1894c0d8a46c4e686a7aad1e18b5b132226076d2f5364844d9574929294b16261e31b23c949e23c6ae565294e549329aca4a72949297897a9b20623e7e26421c8ea54a4a36aea93baae3e5653952431a2e47e372108d558ca4e637111494e4ca20d1e45c518fe7755cb5f6a5))))
(br 120
(br 143
(br 75
(k 7 12 0x499565f0ca0fea322d2a22ca344bec5190a1d46527d261e4891a52a101999ef1722c2acbf3f157ad9414d6369f5c9ac58c9cc9e7e45a3c224792e6828e82e60a80d0516112fd075398752151301a99572362e9b0d21ac935c86d236654884f5ee6942858d13459019dcfcadbdcaaa627ec6d12b3)
(br 85
(k 7 11 0x2442022fb051a4a8b325523291225927e83982282c59c88f4893922d034fd074a9e49285f2ce0a27a5f3a8c14c498982670ee2625f819cc3ba2d1a22d0346d3f24e9fc1d2ab90da1724acc4c1ab8458e63f9dc81a0a2e58249e0e5b4690314a913fe3a1fc52d5c4c60a52a461699)
(br 81
(k 7 10 0x2824f91b1b2360ee35a95079384056698c6c46b06ae5b09b9690520a89a94b324f07458992348960896a6a9cb053117244ace375f089b18b9224a541d3345883a926914a9914932a265a1328d2258250636fb)
(k 8 13 0x11b5ccc47da242d9f6c12161fdf62da643b91e449225e847cdc8991e359be7e1fe7713f8293fa2c4c7fae582494958382dc95012e4c11373296344cde894f84796d37216991695666e23ec67d86f1945ba49a424a6932a254a8b0338b6858d833c6c2dbdc448f734a2d4ab30c1809050f25cc2c892825e944a50da7e90b416825eb064e263532f459a4459983412ae7310b9894a24566678d8c10c1224ce39cdc16546cde622628ed5d41609e43c9222451250491458a0a24e66f12a5ca8248a362f966528948b2a36628ed5d416096e061034151b5f1412f4da489bc46a825a409b314cd6d4916623582b98296dee9b))))
(br 131
(k 7 9 0x13f085cc57a2f6032745c45931554fe51885a6549898ab0a59ad3e85a8e2f2d116558ab96a7681ca422cd28b87f45c2548f2ccd349968948d2a525a9925aa39d8b328c478fe5b0c34793b3fa2c998ae244993faae0725)
(k 8 13 0x9159c5c5c9ef0507ba369347849a2cf746d66ff08b529564d841a9447a6e6e2447f1221a43fa254aff1368dbdd670312740d4a0a360d3c6091ba7c5d3646ca508e8d28b46d4a8f08f8194a6088ba3d2e9b9b89f8ff032729bc6c3591625e36ff59c04559364b54651c295164b9ac30442b15474f02c9dc6b458931ad2f3f041b152610651cc6161fa8b28c9735a7c265061dd1620c529dd5617b4b17a96a630b1325eaacd67f93849c9435c842148959a5c9d8c50b94bacd271b7f87f2cc1fe92850a5a7e6259a4c12e419374d2cd0a27cb349ca4262992968a53c9b17d222168314a6b3f834d252959cb5ef131358d94f08953e927f898bd1fe1626c9325b4f25c4e444cd53123a1a51b2da7a8c304234a53baae4e3041a65b4f519fe2e46c24cbd8dc8460c75fefb)))
(br 125
(br 141
(k 8 13 0x305312724e54160a634f12e98a3c5189b11a9312d8e9394c51aa3a791f170de329395281bd729b0b92a4dea0c4d661a4516229ca345c8b92a627416084cc4cb99891115244b0c44ac488a629ca342e5825986544d0546036a5556792643691ab913651a242233946a9454912348b92ad31a0accce11a618b9a091c2265891afd98a021338092b4d5064289127a096215c6d61ce52f1f12652854a72b32429ca9447e823d672c14588f957808a926642472024f53590a247ace52eff)
(k 8 13 0x17cfe4590622cd630526ff01de264b4be992a42fa26c18f91f5ca8c2ad2d3045588960bf44ac77559fc358ee5ca8c21d5614a4ba0e954051e4c4c15ca2e3e25c3fb04529371134982a2dff3312e1127f27244c7d1641c45e628395252d1480a6e8ba5c20289828a4c760e8b478548f54c8831dd834f11d45a3c6090714946b044ca94ee2a441d1a4c616997a9fc52982304ee05f969832b1dd4625549405394b89c9527d1329ca54a49524c8ba41e727723d171f55883a2c5e9ea60d3c45a3c1ad821e4c619cc1519494c4306823f4c198a243060283ce5171f5c8a541c4988d0ef1d55b0495a020d6c1908938e8938ba5c2e9125c9393060230420d13059088fc1c3b94ac18ea2dff27))
(br 130
(br 123
(k 7 11 0x46e9e9b236b31fe5893e3fd4fa093185cac5ca5223d29116b988c1c458a4a2ca0a8a9b2367f8ffa4a344d916b9af898a929911e4d9e48384a53146a6d8259ae4b611e5ca2ca2a36a4a522244fb05729b3785b445312824d23694c944495246e2271136948a9478b37fd243593f0873ed1566234914dae52f1f)
(br 147
(br 92
(k 7 10 0x28c26cce0df1f2448fbf51651a2458899b29124450b47d3e47c7d51c1c2ac9b339070ee35cfcff0ca15d1b1f1ea8fa7d164ac418df3109155c7d46c109f4193611e4fc46562ca5893f118384c4d73f09335a7e261568f2569f8932f5124f9ac4884d44a6e3e97)
(k 8 14 0x27c8b41a2421826d2b4bc04f2223014583f92f2b16c4ba6c448894b883974b29fa98a028927cf28b9ba3c112378fd4fa0e6e0a3aca0c4197e56126a913f798987ec9454a232b4051e565111524dc6f44d063f1b11e30526202772028f41d161168f4b9374ac9dc1d06ff08fac8479371fa0860a0f598590144d1a51d3f514958c14fe3f2126f3109bc7e622d36588a34596630b4c907141899412358252a0e770fe7f8528da7fa7a0c25eca25e828f54aac4b89b25d124fd521571f60883405371564d8974fc3bb06031f0775590120d17072ba26caba7c4d1a53c4b90a47d828961835d2c9b0c116c978fc6d3f29))
(br 127
(k 7 10 0x4bd0422d67254cc60c7c4b845ace6e08d59a5cc105ecfd1e235668b9588b0d6973063f210a9928832ce6e2ccc19586094a59a2c6085cb0682ab8fc0c2e424d23299293b8085165290bd44188d9488fa0c0e561267aca62608f412429484fb04b3a0a34948b3a0aac469415ca5e3f1b)
(k 8 14 0x5991f3f9b8de8b28c4da6e26c4d97e520d645cfd1e972523053f167635482fa350b4caac117372ac526229726e13f315cb06661bd370d64ac6b22d1e2cc59a2c439ad729715248932859315251146aae7efd13122e6e5c88b478a0cdc8f262b94d9451373709b9bca49489b98ae51a26e50491306529b378a924417e6260a644c8b998c2c2e6622cd31306528d1223c8c128ab354845922b309b2ba66c15cd05570314d8885b4fc4db0427e7e27c9b6091e82099a2c8426ea92e68b111525c85cb048f4127e518b729468a30549333f458a0a9a674da2454932aca52a514635899224b94db045ea82b3379351332109990a22183454fe528d122548b908d3baa58259d0556146892a529444b92ee95a7e11a89618892a49fae6821ad3e4705fac9132e622fd4bc6d07))))
(br 85
(br 160
(k 8 12 0x47cdc40cf2445722068f54cac5c9531310b44417cff133c83cc45733103c97254a3e220792e4a947c465689a5c1725f9584a4ff4f89b0454a164fe261728b28d0b2161167988cc41e49fae447aa6220d73f80a5c3d572898a92e616c193846ae42cceaa93144e4f25c93f5355295262254d64d9670b15249d134a89159c06364a5251253c9733117259552b30ea7ab06071f097304b349849c8626183278f8b312a45877609671f8d8c11255c84fd1b368ab2554ace06ff)
(br 150
(k 7 12 0x3063b012860a54c5067f9b85f95c449fa570b09342e7e14a77174fea7c4c95859a360685898a8c97262628d63b9667f89c5c1444685747523298088ea942565b24536c112254ace063043f92251ce444d66a914a0eea59092b14a9198a66171f28a262574886b4b87712b1dd325f51865244bd17a47a2c2ea732b132469dcfe22299222246528d0a9264fe1e4ca48c760707)
(k 8 14 0x13f47d132ca8e88fa5c596273f46c441fc933d51f46bfc4997a8891d22626eb298c2c44cee8d8f931306662f5111821cd139fc7d2efd2162362213f46c444467e20cf30b9890b11b115285ecfc889e60e2264063e88d4c3bc743d4bd419370b089d251f2cb113ba358222642e7e7f90b2343297b3f2948e8ff46b063e7709cc44f52f4fe7fa0c838a58ea3d1626c5e9ea27e8d88a3c0fb2b2f9363d4bd0af1147d952f272222cd3f1664dc7e162169ac7cf527a2a68a11e8fd16731146c6c494ba4952144492a2279b289b3985d20e7324a9083ca5483a629988d94ae167254441335d5a63f3185917153250c1549332127e2e41feca998fcc40fd93cfc3b906599feca39c4483a7e609252e8ff39ca51b03)))
(k 7 10 0x8d8f747cad3747c4d91b4ad1e5988f11e8b1ac99a6c4d92b47c9ca6a829483ca6c6b49d2b1b8fc041ae7e8d88d97c9b2526b9391b4a5ee1cd2922c3dc7394a6ca086b26c48a54b394c6e3f1311635a4e22cb39b88b1ae5222c9582f4f34545c9d1f07))))))
(br 96
(br 135
(br 137
(br 120
(k 6 10 0xc30b98fd041734113b359564d95f45d163f0d0758f93b47d4b1d10a4d89ddb54a136693144693e618fb314b334d169329)
(br 148
(k 7 10 0x8d28aa913e59a5c4b5162a52d4189b3ec1ac9f4b1164193535aa51a07da29945991f359d427e3e86a952e6907d559f619452a3414a6b46d269614aab0ce45a3552770671fcfa1dc9f1fca393905548598d6752952ea111a5089b1ac97285fe12e9b1861ac83348fa8b2b84f89734acc34b0c27ca734a2cca85)
(k 8 15 0x1270f7434fa46a5c8502f4a123a5c858d9fe2965d55a1a7926a2d30d4b50a1f51d10d3ec7c55cb52e0fda9aae4e8912e0fa978f92725deab9085868ab079459571f9a8872e60aa91421963e0f54baae5a11ab90ee5084f35aac469fe1ad56a91ea508a58fa5e3b491425e88d11a772f68a52851a0c44aac33a85ea0a98faf544aae4e22c22e971b141449330d3fd0a20c652ac2654959865419d41d49210eb320cca55a2422d061f4854d95c3a92d47d353294a3fca550889284449f44fa95ea434ff429ad2e1a43ea844fa1a3bd142928b7fa143ba944b9561ac971fca350bd55321)))
(br 125
(k 7 11 0x3fcb930c1e2c54d8f1618a51e2c33d50d1e23d5574935cf47a9364a64e5c89cc742967729868a53c46186552ca452ae692a303b90745938854d8bd2140ca77a28b31ac9b42d242b8853fcddfe234750579ba15861562ac65419ad4a2ac559864dcdca4a72548ab1565199512710863f8ae35a0deb21)
(br 131
(k 7 11 0x3dcb321a78972a3094a0cc3828837b87720d460f2b9a596c284a728d86139a5c74296772986929252c3789ac789720f2b93c6b247696294f50b590d9dca506c31455063eb982a2c819454163e21ca34164e14682c9d2d7a8ad82ed04752950f59103284add04a743d2e3aab)
(br 143
(k 8 12 0x29451bd494ab2829ee9b0a95587aaae422949b788ab14a559ac9b948a31464f9acb31397aa6eb67110e55832b0d66314aca1c2bc843c8ce458792252f054dcdc18b4112eab3c536136a30ca6b5287b995874908b2ad22215362ac8b528a1272ab7a8a31fd86a70ab3a8fd51535329ea52819d1a4b9ac49cf1359d4f509735a967a55541194612cc4d6824d545329ac3b8d6a5518359664dd543c49735937457b8ab0c32393e8b294206674d85b22cee116f125c86aaaa935a360ab9)
(k 7 10 0x2731d484829394a6b65cd3ca79217f95b3163a1ad0540d72b30c5218c33fcfe30ca8a52296433b41933224792530510a214af214dcdc4ee3608b9bbfe423fc61cee522963aa71565c921ad92d12155d242b7218694f55a0c82ae56621487414a30b3284429530d90a5b5b5384890343aac4ed2730cb98282a4b68ba070b43a0c5c92dac90d284ab29c2795e42264b982a6e6ef5)))))
(br 120
(br 143
(k 8 13 0x8b4dc972825055746aaca08ab284a73ac7426a8d22c9f28303829ee3dcd222c628c546aad0eff1333dc44def45468264894a68a59d030ec4d98a360a21c2e8a334a247f84b682a389913226a33de8a414f744e628d6281e68a8b20b1b20b0320643a0b333dc34a5c20705ab826c15fe5b42a6c4dcfb2ac5b498539e4871ac8593f054586522d271664d897358eb3d3dc4d9161566b26c77998abcf5317e832cd53d13f9da9e4cc4dbde8b41127312dc151ab909b819038588d9fc1f74593a7e8b89881a6c8b2a4b92b298c2c94a7e0a4e5314a5ee1c4439725f1ac21eae5ea6c439dd46a5)
(k 8 14 0x20a5194a3598b0b14a8d842d3e16a729ea198a9b085858b351c5c1425e90a9ba784d84fa6def3114b1d8bc348e852a8e1603b92da79fd4aa38bbec28cb98b89a8bd24e63050fe51cb64f070509ce4e4b452c9d46107297b88711a5eaac0aba29d572930927ea2c598d6970937b8fd4b97e7e25c18a8b2966b3ee4e7bd142f45ec14c593bf41072d52a8d3e166509573f0654689f25d0ac3262284c53ec26a6445df6a909fc2cd349968fb2934b4dc509f655d3e52a53fc4c2350e7ba363ee3a06b0b35ea7649a2e7e112c58d9ef31098d5d3b8d8a5a77457bca626ff))
(br 125
(k 8 15 0x4d9872709b44e3e0ee7f47c9b28a9193aac8f851c7c51c44ca4460ab904b4f5a7c754617a7ac14a317a7a8a124cf52fd3c59d16294bd3d5469f0c513f05489294e51d27d4a1dd86475ea7f93882c9cf520b01282b90d24f4429523088f45468852a6824fc4c529ea2cd86504c327c5298432a1496a8aa0aa6267f1864d84fc4cb935a5c1dd86514c38089392f3d15f46879234654fd144b9528298b41898a28c3506aa7d5ca8e3e44c25e3e11649ae683050d615f3f92f1fa291f2db335060a0cb397ac85ff1b)
(br 130
(br 123
(k 7 10 0xa720c4f842d3c42a7e1a27d1b435298fa6c4195226c8327e52a51529492983886d6c37a9e3ec328225c59a364213653ca426d1b2b8684dd7c4d9325b2822ccbe14a46a6ce2978fbfc95841cac86a0f294c51a1ff2b4c6062350788812e93358975989724c25d03a0a5240e625b4da363eb9)
(br 129
(k 7 11 0x90cdc418e655a365ccac2e6824dc5992753cae4204993799a6d1b290939588d126779b93753c861aff26e619fe7a848cdc538894d93748c9c4b9361e522ff1219b8ab9b556f5a0899112a0bfc4d90b2663691a9b4488d42d3337988a726d310aea4682ff30e52234469fb310915593316c4cc574dc9d3146d05731f)
(k 8 14 0x137372acb913e26c4c54227d8a739b94155973130975097a0932f52f3189bfc6194e25e2622c731329b9b853c9c46c4d5612e26ca793cc5fe4cc22cab3bc9c0d73f4cd2e5564f115cc7c18b019b8629fc50cfc25c833598a3f4971fd429f89830e9b111225cd065613b28653131eb2b7f88d3d44d952c316653a44a513e528549ad1ab90b937877559292e4c254a8c618ab215227e8c3294c27f13e11cb9a08a2c0489264a92e51a5045353ea73784c93e235527713ea70429e48d4593e9b9b8449fe489734113689935505fe4cd728d559cc3d4a50fd46ae4d62942e5168d4d8fd59a5e3f1b)))
(k 8 14 0x5e9ea529cc9ba3e8386b47e26650c33d52795a261e5139b8fd1eb0107a94a8b27cd60ca6b59c4e3f1b14f0a793cac53cfe3d53f1324228d4e89c7e360738593727242ff12e26d8b130871eb213782942bbd6429b8f90d0b60ae44bd537217fc0c1cdea27c971527f898c518b1330c62a6cf31b9ba844052b93901444f54866e2833f26a444a16294a7a9fe26484398ff1342c236263d6172d1314d8a35c845d7d0d4d4c589d063e23e5e94a2f66a1fd8a7ac4dfe2571d09b2e6572701de827d3164e0fa32cb4bd23a1965a0d62fa26834513244b167f132424d51d18b4189bfc49cff9089723a85c9d0e46c0ee7d2a6913f91617a62d4c8d39c9c97899592267d19454c7389b165b1f7e893a565991d83cfc4c4f5438f59085387751a9451bd65a4745cbd6831f242036a2642f5a0bfe06ab)))))
(br 120
(br 75
(br 125
(k 8 12 0x11b0b98cc1c28d4a618950f245c851e2e4a514c4997c529ad3f272621668bcb6264e63a0f2b910e29546465394b48b4ac766617a529a5414744a8952f53611e35a557252a2cac94a5ca7e4e26ca507ea566ab90919e895a0c4e371f2f64f9161265f58e2e4a89f22e7a1e48b23e35d8e4227b1d48666089ab9ac1ae7a55e6a4e54b2123f1315b137538f89baba5636ff09da44b94a94a4351742861a1442a3e8709f8c86927e529ca3a95ac8872b43aa84bd1fe61a147fa3a959e89121c9b30c712768309f489494e54a9504aa0c4192a917f93b52d6e4222c52a8456e42bd1499495b90a1a8509b1a491a094527e522cc8b8ec7e270f)
(br 137
(k 8 12 0x2cc21d673f15141bdc619263fc4357a50cfd0611b0511a23eff349868559c6c36a1e3dd060d232c7c932f4126f734a15668b11f0ad4997b3f2f8932f566ab09faaead4991f133315e94223e9dbdc256ae4f63f1b12a2349ea156650cfcd247cff1638fa7eab08b8784a9a48d4767f3b438950fd46a4c27e4ebd11a5e8ca4a93f5049f1268d828a925446a4e4b1f5c8f73fc7ba3645c7c22e770f17246a3a4850f22cd33f25a242a69a57a50a7d4a6b0a5254912f4a17b82867a21663574ecf77f859d6cf7878951ee8dcec4596646ea73d24e878ff25abd7bd2422cb3468551d4a5348ff2450a2157b450c90aab34697b1754b5135324e8da421a4b987a2d2a568915e8f70349131b236c9318c91a5165742d063e9b)
(br 131
(k 7 12 0x4fcf720a7b86b93859c7c47af7275c8f76191f2668fc15fe8b082c7c9fcc57223c2960a4a94c6b9393f7faac28c958f942478a62847ba3d064644fc91a08b346c15fe3dc51841ca5ee692354a1671f23f0127e7b8f246a4c5192a5048d82849c95ee5b11f4aa0a495ee8b5c850bdc7ba2d873b)
(br 143
(k 8 15 0x4aa94b920a3fd414752a17a46c14955c83aa554aab0ab9f87bd1455236459a48dcc48d9ef5b7f84c942349948ea4f570d2bd12745a367bbfd4a20282d8cf72827f88d506768b13e27d1b1b0a2a730143d05b1a367bd6c2349fb18fd8d9057bcc48ea1a808877e83caf43890f411268d27e0b3f5c9ac4ed0e22c82c6c1aeb6f77f81fe5524cd61ae0a515ee8d5cacc4a90a448750a364a1464838b26b22247fb2522225721849111b648a296a2662952b8929e4f71ee912f4238f75ea145193b7ba9424b03283013f6d240676214a0c9444bf6625ec48607751131b7f87fd244c55b81d05ee9534845c1456e82f721a82a0248ceca0848d0607270f74a47bd06062cc8b3dd2d82cc44aa0a0f303ba93d27a95416367bbfd1a19c7915a52a1c52a8c1d4f240d12157addd4389fb5934a563a9b)
(k 7 10 0x4a94a7f9868b1fe878ff43e0623c436770f3fd1630c61c148e9725293e958da0c4761e43cff9988510d27c14952ba6c5190e1371746dee26c92ae443cde1e23635c840be35c967e8dc148cbdc4590e82cddfeb3)))))
(br 81
(br 131
(k 7 12 0x3149dc3c495427d87b97d8a14e419bc9f1ee5f988a10de4fb142acbf1f829314b485c9c96bdc94c3e269123e1fd1fb2917263034691f859134cd274f8a9089d34fe2ce3e6942c42e269f4590b0be24a94a5a5fa7a3e4a61f3b7ba942448f9e60a22c89528f70f2fb1753c9ef1f4aae47b835ced030d727378850fb93cb53e294948a524632853ee1ec3)
(br 89
(k 7 11 0x1fc9f0a12f4ce4d5294c6ae0a53fbee5a494216b3318dd3c0851fe9f1b988a7a0e26f70718c881c94a58e84ed4a9ac65255c817341a4c944286929693291168dcee270f21e8e882a34988d244b143486987826d5e62854d91d1ee8dd7c13d89c6d0a62bec21c7719e270f488915c90f1f74528b2d15b8ece4ababe4b51b7dcc443d318dced4b1f)
(br 82
(k 8 11 0x4150b217170def724a4ee1b0f26296896c2e4e2bea7cb44a52da7cec3165abd7b8c587c4c11b3bd3cde0ca773f8bd2172d4f8bd46c2341beb63fc769e49c3fd3d3f2d8b82528ea43779da2d1b87bec4a8e2448ab112ba9171129f96a36fb2f88b09f139abc75f649d5785cb43493e4c53b85c6cee16c21c85234c244d5cbd4d88dcc485a4e4e436da55d8d9ee226c66510b4590abd2669ca5a20b2d46cf798d5cd71f)
(k 8 13 0xf721b0f08ec5e1a87a9c3164e3147f27c3165a4fa0dee314a187c4c8ea361a4fe4f84fa44b98b8b987bec43ca2a6a3bbecab48855936958e96346cf75cc7c4150b4d82f9bc9f8994f1729f10b2e53e5f7d90b042c6d0ba7a6d1311a58d2d46d2a26d0afb8b842e2e5f02162f0ba7a9c0be853793f137b82167dcb492c6cee1bd4e9106b1dd2ab92be7d8a094e95314de9b13e7b8c929c7eae49baf8b92455612a9b07719d2a912e5f689095216b24fa2e12a4fbecce1f69122e81a6e5a2aea0a54a0a142b2859aa4a57d8a9113ea0a16b98d89da44b922e9b7b97e3f31))))
(br 82
(k 8 15 0x44c3b90647c1447c8f23a8cc3e168721e819062928fbfd16953dc10343d0ba1a3f212170523f13398b33ecce42c4f2551620dee8910d47c82a26ab3b87bc1c428d296a9313418a7a54526170506941bdd1e11a8706d46c1422e1e8dc4c89906f75991b21c957d9fc3de5293a6644e7e3fd131073edff33242216523fe4b0f04595677899f622e0f27a492727f0f2271b13383892c1d139f90744e1e235fe8b129496264a60ef79d91349c45c1cf79682151a2da2c93a361fe7eab12d46c89cfd575713345a367bbfe3e6b)
(br 89
(k 8 11 0x8711b43e4b133dc1dd227f97240ca161c149a90323b0f3fe4a21c92b0c45a3622d032abfe4243c7f11f3fe7e47e1e0d33f46cff2589829c7f1ae1ec321e22e3e8dae44961e47e06282b924636ff828c3244b91b444c45a36ff929a5ee8d06b51455468f743d598586b29c7f3490f12d7b88d8d9fd220d62aa3411a2ed06367ba444592544e36237257b9a5fe236ff13f1231b3f883a2cd646d4f0f1fe3f883cd52587bdd8685)
(k 8 15 0x2acd71f29cfb0932855645c4c2ac8b89a44414f7405194dd1e538831ac559258da86268f9f6ff0671ccf78fa0640d0645926b907728626539f6c304527c7527e8da28752563a3fc226ab46d142a9033a86b3ed2b1d438fb10685255221fe9314f03045d060a7bc7c92a2643d03829257ba34899f62ac8b8fa5572214a70f7508f722c6b42c4cfb61a242165a2a91611296a2d2a42c47ca11ce7eab0958fa2e0a1068b7b8a2cfc9f9fc45c3c4b516918994b4143c8438d26b9f9fc9293306b46a1c8992a69a484aa0b278fa2dfe47c255052dc3c16e4b0320a92bdc8288fc951a435194951f3a88fcd51923f254aa2d722770f40c2850643cd6f71ee899064cd0f35a2d8707)))))
(br 84
(br 123
(k 8 12 0x4151f4ba3c94c1c4650623c83890c360a4361e839da948f88325c39c3c82a1e8b838b347e360a1324d70712ea7acc8890f9da0c8f91fa7887c1e76a786b0c25ca54f99220e59a14952965a14b3b107294b3349072cd0a8b8789143c87a3e9724a8c88396a941f4a596a3e87ace3626a9284a51ab34288d52c3e1b131664188f4b8b325d26294b325e3e20f110d659c7c88c961e2548d11a93222fd82ae425d165388921ea51058fa5cd620b2b1421232b256fd82a248ca0a24ca189a5c82a32a541889a3e8b27247d25a0c6c1168325e32292a0bf52182cad66ff)
(br 126
(k 8 14 0xb93fc5c9fe8f23655972285fe4151f2b15623d22619731f0ff43cd646c6b0eeab8f91b0d6498e63fbfd4313142559f64fc7515643a563a26f050d645c3c285231b03e9232746e3e2447d9f8a10fb4987aae261cc4fe3a4ad13a0aac286270f23e4ac488fb13a087da4c15fe2548fa270f236fb23e2928d88c1572891724643e943057f8b9142ff9b89da0ab9116ff12a41572069a0a32952b650c15ff2b478b11227fa54559057f91b43d055c9ae3e0d27d1fe8da848f8925591f39846a4ca5a369fa851f7f90f415726b898c31223eaac8f20a0d71f4aae5f697021f3f3aaad0e14146922414fb0f25aada3e48c6e2608b2ec7d860578fc148993f2331b43e0a8d5c84886b5cc952b0879ba3224c858990540e564163e8b11f8290549513a094d125488fb418cc6dfeb3)
(br 127
(k 7 10 0x47c87c744b90f4a9632519229e960a795d2cf258c3443cc9ad92b10d16c8b9ba0d2e23eab52c848f80b66da0aac2ac97a09628b4782530da8a433728286a432b418a2c6c8b53c1411725a0a3a08592b256223e95b250f0aa4ed2b45cde4247c8fc6c16c5786a364dc55ab73f46e4b511259da560b6550ee8b9bc860ab3)
(k 8 14 0xc94164e25cb91124bbd4a59ba0ca72cc1ce5a6492755c1c55a2e3b80e689162977a9054354a839b94e598734348e94a7aaae0e7f24e2c60e0954855727242f59b89512b1d12a58a9458bd65a2945c94b2b242f54360a8f1662c51e0496b285255867acb5421290eb0dac8b3a2b0c94895166a39cbd5922942cd2e46ae451642f506f4494a1bd4e4b54559b0e0a41c2568282ae4f520aaba9423b3f4382950725e72954842351252c164e8f20a25af54750eb355c7c22c8eaad4a869217a882ae4c33d442d56a510d415724354a414adc85ea839b94e12e52a2c4854a47aae3e30c55c74564a341573251219d98652d218ec3424a8ea5b5928e724348faae42f5598324aa3ca5b590732e63b4b09fc750e47696ab04aaac799c8b11e68a2444a91aa7968f50a5a894f1da5a2e0f0f))))
(br 126
(br 92
(k 7 11 0x12f273dd3f47cc92729a82fa4e4e237352c6515358d9963efb1491f7114491f4b91d065a2c7c8fcd52559c3c889ee8789fc9d0324e81a24b315f4fd3e978fc149892e24a6d20d663251910b2171f98c1522bd0839587ba7e978983dd1b35a5e3e1ef2b44c818ab4484fcd69f4bc7e0a44c4492f1f87817e4f1f23e87a245ea2e878229e51b8fa5df695)
(k 8 14 0x193131ee8fcc444d1f8299247ca4c4e1e7da2489841519589924a9225ec7d367da5cb30f747c972ce324c47d8b690a5cb34c897414fb2230f449920c550862c4d92475277da2489a3e47df69723e18af747e320be932264ac7df73108fa64c932acd222624bc9c82a32f720a12b318c9924c5f63dc8917a734bc7c44d2e59c3d3626226d2e7923e43c4ac7d2f19325871b0449925f9f8ee8f8897d93f43cfb11248c7e3a1e49923e9121e24442cfa993267e6d12a9707d126c524ea19f9272463e87a2626ab))
(k 8 13 0x86cc441a94c332441d870f0a7619368989b3c84dc7d0713713948972cc47d0b3114ec3256415258fa949889f43d1f4b8afa3e972944fa3f312ccc942c4e372d11b8fa1a23f0546d0d9883490d42a0cb3232878b182c7d4a0855094a4a89529529435364c54f1f61894a144a4a535859c7e3647d369705994a85afc644a88dc7d0ac909b284bd4b8894fca515b8dacd0b0f89c8446d0d4a4b92f9073788dc4c832cc8fa6d2e44d0743489a1a5f0be5c889a1495948af92f4586c7d924b425b1b89a0ea79bc59a7d1f8c85c97ca7a6ca72cca2c1c98a5229c9b9085f1662ccfab929e8b1f82859c7c4a67707059c6c9b4289b4bc4e1e91))))))
(br 123
(br 75
(br 77
(k 8 12 0x42c94979057f92f3c61a1e32f0b68dbfe335b2220fe2ce435f818282a1adc0dfe59c45a84b387859c3c42942a4ab6ff8c8a1464388712145ccbcee1c48548bc49d8ff81a22a921e7f9222f5115989dc6d2f3fcee4bc90bfe06c186cdc2371917a242bda0921153259dbc421662509672daf8770a190cddfe1735097b474ee1f130a5608573f41834186a435f8786092948952570a554982b9828a94a44e549afa6a7ea04afa1e7e95f81a765a25a9d12a4e9727faa6331f)
(br 89
(k 7 11 0x43c9aa33372528c88ca765b1313a43d5244dfa2748791186a0e8fd148fc4c89a068fbfce21fe54d4b87c6464a344e91f7fbf50a8b23225e7fc66b61fd194b4548ff034466e4651121e26a929c464a3285afcb62620a3895d191192e6a6fd25a90921122cda0935496724e68a564c9193394650a20a5b60d7e3f1b)
(k 8 13 0x555531107f9ed52a10a53e887d64ff50a6319236b9a221627f21ea99dc34445038d8b3942a9434a5c64f60a91530390a328dbfc1faa18c8519ee1b2fada9c414fd9d85894e364d4ac9ff191723fd62fdad856dfe7b548304ee2a4fd36853304571b0fd9dab67b53c7c4fd2f47e4e4b51a54886a4a978a14461e8faa423478a1aa992a3e142f147e335b3d9192a4589527113a428b9388549c6768345c1c278ff2224f4186497a88c3429e5a889ff3121ea147cc654c77444538a52c4ee3ecb45159296a8210ac90fd42cb6a71f2591109f50cb43bc7c3f542464fd25a834e929285834b1925c8b91fea29a8c92e5fb3b2d8548a98787ea7ea17fa0c119486a6a17fa3ea723e2a51f525fe773d9191218c97c47d6996b342e51952bc4274ff58972fd09fbc4a4bfc7f972fd3baa51713)))
(br 83
(br 96
(k 7 10 0x1ee42a921b0b22241d0d4291f28b112f4853c88510aa950c3c26e6e8789b1d48da7ebe5085c8e73b1213f4da486bf1b37842d7c6d2844a67688a0e1a21a949ad0b83c14858aba14a18981bd2f81c6e1af1)
(k 8 14 0x284c925ef12b678905236a113936b248da26f198a0f5f1036484298b137885cc14c929e8f94f57e372d2168dab689bc6622452d216f1839bc10b3ba9c3c2be4b4fda5acca541d0a25a7ec450611a83a161e42d924944b52989a63571394be1641e4f0321a14a599c48394a59a1632bd7890b0c648c1c48acc909464452520693c8492bc4c6484a3469197ecc5429d1e26489d216b212a6f20c3fd2ac91363a90af13488f9fe869730543c87a0689a1af14491110fa5a36853243a87b42a841e286a36852789d3f87b10f78a16261edfe8d598f112964cec1b4a3378216a6509ce1e7b0869b49128cde4fc2e0ea9))
(br 79
(k 8 13 0x78c4cb933489a8c0a14daa66e33446c9b5489b2a59b0543e3e2a50f0a12828554bc626892328799a233112a4cd26e6e2a4cd11943cd64da34a18f841ca420d531928426e62509195e8418d6452524e9465f96bc626a51454445e8a950a6e6e4a446d379aa8428652f1898a926c2347914ab94dc3c50cb94695249d592a6360b6ff15cb94dc163ec11fa8595d25b3925b4b8c888a5a5b1310b696d2e328546843e32233578da16850febd788612428526e14b42ca6268fc3ca590a2163f05026d0b2989bc5822152523e5248592a3448a3f050acc95294884da250aa109b96e968d81fe932d1374dca626f166acc334a982a32465e21530f19aa11135ebc443de26697c52a0d161533712d4e9531915266a1a5cc1499a6e12251cb6262f52d93bc61707)
(br 67
(k 8 13 0x47c50931648a14d885cfd06464f121e788fd64a327b568359371f02dd3e628fc0d729d20a648829252e5e33115a5cc7d3646417d0ac943c98bc626a311f3593721f1f21e0348ee8392cfde3133d887a069b1034dc3478a1f1306f82a1f1f44aa4509053c50f4d89b43c4d86b28ca926d73058f8509292a50b0f14594bc626c10858d7053c55a445293c4c150885a0c8cab42da06b94e8f118ac922c314ee859166f18a9ac3d464dc44486c2c9e83106415114b67e3b8f1358b93c4ab9ad166f0e6418b5cfcd61429d434f145c3d53071364a4f15088f8f14a61ea16688311a4851f6491f50a1f0d10543d1ab922624b4f4dd133f835a34a187bc552b3)
(k 8 12 0x2228197a9d11252aa4a3152294d6054cee0a6493b879ad471f14614a9d2a50628c35906a53061e0ee9d97a3d89256a9429a98ceea64585ec3cbe3ba8de3131034e8c1878a93060a2b426f033daa43ba073121ac128650d3b89a6e2f516204ee4de06a578a6c3fd294149b669133fd0d21b051ff192268fa32575495344414a92d3e23194e840b34a92524e4cd40d1229552444b6a62858ca751a3fc8dc7c4891a8fc359202f61e9da7c6481c94153038d854c0e4a21452aa6bd11aa98ccdc26e98c65294e952a4894a9444a74a9969195ec4de2b3)))))
(br 135
(br 96
(br 83
(k 7 11 0x2cd2d0b23587f2a47b59a141e48982a5a90af42766a7e952a1087859361e4ab3f903518819e4a32724f4bc7c8f9424e57a818949fc9b42834a15530d12e42a7213a4f0f33913a284c659a5c0832ea24fe859a84e61b372722166b1f4d896c0c8fce61648486a148692e50a7552f512e549031c55707)
(br 75
(k 8 14 0x2434908d8f6a94d6aa5087aaa61a59ca12662ba2d030a13d50343c353621d6737292336be7e845d7cfd9d9053363608eace6b37089408a555d244e94ab94dc7c5985cacc419e49d92d99967054585319ab355c1c3e942598a12cca50aea92e44d5662b8b33fdec8e116a10fe55acc46d671f4f8f50be4d9f49a9524da843190e2427acd68e136cd3facc2acb39aa4e4d87554c7d12282789f4b903ed46768fca44d5458f9eaa986c4c4fa1a429512a5ea2935149ca9908a92e47d2f4651d485152f53c87d2f44a511b3a1a226922e6aa653d44da95461373fa3ea9243273f59afb)
(k 8 14 0x156b326c7a9ae26214f51523c5427a90b1315215266aae9211a4daa5731f438a11426b29242cab5c8ab2e5371f11f908a31fe92fb938a59e28b2342861615c50c2d1608ef51eb0d3fa0c8f91346cab3fa16b30cd42cb63390b08d2150e4597b1f3088b24482a2445ab4cd10650a14ae20c7917a66aac86bc4fe9b0f1214792b83d4f30b338f50a9429ea5d15a7a9e4fefb9b927252a91073347c17aa33c45ec9ce225b3347d1a1ad52ab096aa4b6129939531f51bee0e9f)))
(br 102
(k 8 12 0x5594a599ea7d87328c7b222fb2064a546ab83a3c1ac8f867276272721619d373752855a1ca4a4a8984d9567f42e6e6759848943291e428c67949113ca3494b14a983a7c9f92713e46e7ea94193646c9caac224791129db4a6e3e52426e3e26d436911254cfe261523393a47e227e9270c73596da420d520959cc7dfb3f7d8a91ec47aac12d8fd263a88bee0e20e6320ea49c4fd113495364e4968ce899a8ab1c5534712d1368589842a744de6b2d7d9fc9689d9d9214e63608947becab0e29d46e6a7ec7d6697)
(k 8 13 0x13392a1a8f84a9ec8b2ae0e1fd1f59a5c96a9e4de4a86a3e216675989d5452d25a4a50d496a27b83a9c23644d3aa75988d94e4b51b4d91b1724ea6cb354c7c3fcb9549664fc4c0955e91d392e6ce2e53e2e67e23e7523e9554bed2efd10552966548215f6a92261fd059ba945eacd3e44c19d1b4292510b134eacd4e13b45cbd05276a3041af6669f29e0e464598929729b2cd0e3ccdc2a61a59886a949dacd0a21a59a157a166fd15ca750c4c528a5508fd5e843acca542bec4ee322723890b594388cbed4610b194962617a8b2ad3b82c1d2ef1)))
(br 127
(br 102
(k 8 13 0x414f13f45294226e83a2d573314223f07558ab1e282a2cfb52c9c95a027a893c163e1425299df71b0a52cde29b9272433755c0c26e93b0507559212568fa0f2724f1b828a12f5372cd1324f0778a7c26a54c6d278f91f2845e9428fc9e6e0ab22d1e59cdc6088d9f846bd6362f64f2b41c525fb130a916654cd6360e2a9525fa2ac80cae4f1f82847a942368f95a0e89af47ea843f656899578dacde226a47d531b0b39a87747d53211425ea9241521183018fc9df697)
(k 8 12 0x12b20a4ac6453c4d4229aa2a93058fa5c28b058f8d612ac921a56e4337282a293790aa3054d852537a2aa290c15661672126e4352e59b2412ba69e64223e92d06362cc97a8c154f031074f94e29d424842964f195e9214953723a928a6a829bc9642a7818850cea110aa541c8d8a6c149bc9606a7549250a581cac5ebec2cd0a4657b130a199822e072b908ab2a4b32862617b2b44e362af1317b0727c144cd723ed52428a92aa928acbf662a7818fd0d325236a750885484fd0927e90b195e9e52ef11053ee4e414fb8d87dc6d13788f14141fa9ac7e0a23f053c4ff1b242559e212150aa449cda89095cde4e9182c0d4e3ecfd3c48f9f72123e7aa6e41d13788f1485f679256286267d9e27e93714f2b8194149c388be5397254cd4a08a726e4e54c0c53a62fd8fc152ec1))
(br 131
(k 8 13 0x2ac55c14fb0ab829f6a30889e4244f32d558a52ae0a7d92b41494aacfb51a3c4ac9595d1f968226568f828771399591f3b97a8f558a4a8b1f7da5c234c5045c458b376689d4dd5212f47e5aa94b8a32344b63ea91113c87996b355613a97c951f25e8fa9d930313e27d526084b6169f3060a0d727414938ab99b342f4a6a46161230b9f89697b0512d92b36669f4589298a9394f2f0af9ad295292955b36062162855740e566f10b958628ad1f4c53b97aab9984b616772160a5a4c2e5a5e9ae4e9f096b164a8c8afc944bd3b92b16062bf2b25a4152d37c2c859425eaacfb93a3d4640d05206a30cd4cc539470346899ced0528d532509f969312cc0f6a192a5aa99fc4c284fb23cae27c8f99847aad4f2713e93813b25596772f99c652ef1)
(k 8 12 0x25a225313cc14a1324ab20a8ca5a970ab1ce36166c941606237053248282f9430346e5b315189693b2720a26cab96c0c8ca5a515524644a8eaa939c6d2efd0ab13b4ace7059383f4e651d7d3712d226421d4feab24e7e87ecb6be972427e9211b5121bc484f275285225180aebe652acfe0692f475a0a435f4bc1636137859faa11229089148473859faab085224da518ab1bd224b83a95c55a526d939317ec1606c1))))))))
(br 123
(br 97
(br 96
(br 125
(br 79
(k 8 11 0x6516e8516ea522a216629081a50b15a492f26e8dcc44e88527683217a88da42850a52366e2948d98dc6226311f525fa23eb907f7ace43f6623f64e91d262a4dd0b1ea9d1527e9eb1b909d4a49271fb11484f24351123687c8512bd15a28b1126f214c5121fb1f49c1963e90cdc9ba431bac8a1a6f2121a1fe6f415483f6e31f1278fd041fd4a25e91d151b115cc141dc5e90b070859797eda5c8a18984690ab70a18a94b214cb430a5348ca4149b468329a50b6d8890f2223c46587d54428850e65ca349e2857a2150f44442c1ccb4508322485838ca1a54315a49130915151a3aae48293932a62524b9a2975516275f1458da0a2e54983c9e3f29)
(br 87
(k 7 12 0x970fd2a52e2a454a5d421523b4483f4ea9759c3c3f47d4b87507354a1542bb07f2a526ad2428690b0ca599fe6e5645bca626910754166288a42237272373144521ac93b4147544897286920fe932949da467214a489fc214a51dade52504349214a50552c343a94a7322a94bc55283)
(br 63
(k 8 13 0x12943424e6f150a99b9731115222a935c85ca3497599d4429362227acbc7aae53a24d0511a34a1490a2a17278c56927523690bd552485152625b93997cec46e7290bd429b478da4251c6f2de520cb53978a99fc454a831398aa422dc50ceea59d8b722a82ae63e911ea888a9c465e4463e14a5710a3d5529d9082dca942cecafc7c20c8aae56e274a523485b6c46530f12624e7622a899dc49ccb1f08d41c46521e2933a9290e63291194953372764be228325225e8388ae60aad)
(k 8 13 0xb99c97745083529772128c97a3e9122a4be224ee422cca31665c93e530f0b937a7e4865e4845e90b2987887accb946d449c87525e839093b11a52ca47aa2a7587aa49c976294a148939908910debb51c9c3ca9254897c44aaa2a82cc572fd0a9c6e6246c8dce64252489c453b9492121a83c9c41c6c5c9398d89cc6e42106a19393b2e54994d3cde21a8891140e53472064a61a20e235511a4292644906788a528cca40cf5445733997859a5cb92521bd72918f911097a9c7d2f0f54ee1b212220faa10a18aa16920a796d06a117241a5ea6234851427559ca61eb7))))
(br 120
(br 137
(k 8 11 0x528bd4ee8b0d0a6d2d573f89b87850a7c4dab459d03a3d354a21487cec2da4e2856e526874b11abb09f2b4bbaba6e8b291459389b2a6462cca19484dd144a5365b28c20c5b949fd5a14298a7c5bd14a5a367f28e8e27c5b07d4dd144fa8d760a11367dabca61f1515e8d85b4d923167aba072903fced0626d3baf89b91dc55a1acb30f74910e4b8ee50cff3b12e17d0e4fa843f946afa3827d0243a6c3a90ea90a14fa35762cca185de520d25bafd2d67491522349b43a8e52652a12861d4a554abe1f25)
(k 8 14 0x11b07f8acec4ec91d249f8a855e52b484fa34ad5cd9e0a50c1a6d2a48529a652a1878bb81a6c82a1e3e487d5e36136ad2ee06a722a818a148c57e925095f4b878f90b498d2987d5d038daccb28af25e7f2370f9d892a361473b40cdf4f15224d035c903aa9039ccbc25ea59d8bd568772f6727f11b5ea7c5e94f4de770f4d881c948197b1b5989cc9c4297b1b14f92a5e93c0d4f0d103928829529f918af1c487a3428506b708d2a55a142835b8ad43c3196e54a0d5e6b9d83e907351722a4ef1516e469532508d92c0c82a4a2847d4c66b235d8b715a419bc4194e26b3b4bc3c2d946415394a52513b4b9073587abc2cd479a9254a459cd446cc6ae49d7a9f8d841abc9f48d2709ace64f0d0bb9a92798c1451c561707))
(br 130
(br 92
(k 7 11 0x3d5069317647e1e40c93953a1c7d22a7131839ea2531b8fa7c4f84dc6d0b4992e1524dcfe4dc44a0bd506a50711d526439070ca771371f4884da1c3f937313c83f6633b44506ad27652cbb8886913e931dd0307f99e6640d2287c353640c87c45662629f276879be0e050cb71b4f9dc2be7ea7e36b315a50c5053199d2d3e6b15d4f92e48a6e3e8d)
(br 148
(k 8 13 0x4ec8da06a723699a0609f99a1f6740cae9b2222b606b3098d2d6613ea1445361365dcde064bd0f28697a9e87a6c4897687a9e770d142418a18d8519dc6b29caf0d76315e4d46f0de9aabeaa830579ad52ad054a0e7e57aec5390629cd686c3e770714538a6e1363b1954e1aca58718dacc0e2972ba6ec61c4a926c4b8b326e4a53c6d3e13553cec53c6e1e49c51636a59c47f94532a342ba6c8d88539aa55b1f)
(k 8 14 0x2b429e0e2b4a78fc6c568ad4d8819218fa454eff2629094b26d0b22290c6d3e47d1b4444ee1a215eb2187841d5e599372529c8324ea59368589b7f88fd048fc46369f09f26ca7a5846c6c9b4b99b0fb4a2443e763d9275d841c9e162b629c53ab6771f1438fa423d8af5d92585cdce61129b20640ccaa72424850334acc2cd0a508a13c8a1a6e9f43d12f50afa182dd4d5d50967070b3b18a126d3e26c9a9961e4855a43c2dc9b4289b6689b5e8ca9f4484d94e911365388d26ceead0ee1cd4e4da7cf31f8d81ec87a6e66266a1a6c99ace37251664d94e2dca9a431b4f91b1e55b1f7fd643d97616687c84418a1a6f0f90bd4579764fa1f070a0d64ee53936568b4d052187c7e3615b1f133aca83257f85da1e4190f20cd28d08da1f3b41a94569762d31b4cd071113e418852357611b3b87c861aa9)))
(br 135
(br 137
(br 148
(k 7 9 0x2ed0746c3ea1b3b2369a89f5b952af16754cfa5985496e1a537698fa5c2a50d0a9abacd0a13d5264a55c4bc6e8b5f1538dcd63e8d07d9d81ae965da7d1a46c66c941ee965dc55521acbb46c87236b35b8691ec8a966b724a87067348c242a7d36a1)
(k 8 13 0x14aa98dc344b99a21cf53c91f284b3274ffac90d3fc9d548792a49707925e965dbd57325136a193b548f547d731513a7f8a189f8f9e44e9fea18a88d11a144a1235529d08d9195fa0ae41e48d284bd4d8a15dbfe4b4913b16ea1a293b504a09414dc8e2a274852827d11b8f9949d8810fb1b57a0c27ca74293746e3e1f55e790633a8639d89b43a866af910e5e89d3fc7a93a7f98c3d6822a53a8712ebd4d85091a4b9529d9d8469a426eae790f24690643aa576142891e427cf2bb1470f3357a96956676972829a91f12e13d423cbd4ea143350f250bd4af9daa63721))
(br 131
(k 7 13 0x11a9f21c9720c2e45f438fd2ec2dc8d3e8279f576534b821d6e7e96c86a52635394316e579f40c73594a844d48d94c344d50d28652bb41894a0caf13a5491a50a1c4ea1a94a9cd73b0f2468284a69f1024490aa7378579358f97a7a8ec4ecf59ca4a9483b10a448f238d64a90e29b9f66a532822f66a948f531acd2e4943acd4509fa15e7d2866a51457ce61b3b3d5071b)
(k 8 13 0x2171115985a843fd1b0574fcdd4218cbdb384f98c872f6869b12317b0bb383fd0a5ed7a79a185666e7fc2ca0952aca531b50a9c5e91a50a46272a488d94a0450a225ea74b9a58b92228d13a1adfea1859290daa127225d5294abc1a52ebd8dacc284bd59849542bd4d8a712e3e5363e54ebd8d8469734f141bda863e6364dcdc909218da6e3e686a79dc348d89f28616152979d87f21d6727c2a4a12369731844af53f374d886cec4ee429cc6c46e1a46c8ac2c0f7219da36a950cdd4e27c27e869d02a4ea40c9490a234f8da5c42d1b29ca091bacc95120c63ac6d52a159bd450c2e56eb31667b05bae4ea2e50e949ae9621cbd13a5c94594c8d362529ad4ca0a52214819a8fe4bd7c26b5f948bd4fa6c2be7f4693354c5165251525a092529e6b5f4bace362bcb72e49b06f1ee86237539a8b97ea9e771f)))
(br 145
(k 8 13 0x55576899dc27e0e831315da9cb322646cbb839c441e362cd1390946a917a17b1b598bb8993b2f4549454edf3254c60e8fbf4599ea89a5e524512aabd7f91540d353f63e9b10607541aed4e4f9374388d9fe750ff8f9454d62613f1b2743bbfe4af97e86f15b1f092cdd76ff0895e83090aff94a7d364ecf51eb1b1213a87aaed4e4452143a747a87592bfc41e6a27e2a3364b2954a843fe268fa0e20e8d9d56644c5c89d2e4df071292e5221942dae55b1f4390b293132925c9fb070d67ec7c1966e4e9115ca1c2ae5b26c35aee2683ca53e8d)
(k 8 15 0x5793e51c9f44911486b213f257cc6c495154368290a2244521aca9241d1394aec83a261073c8d3695644f8b62bd22f98dcd4448b68d97646c94aed3e8d0f54195a4853e1b5210ea9f242ad1d8237217aa0c90ab4f61ea3d64a6d11346d062154f215daa441915569762cc59a0d5e21a929b45a64a8a9f2915388310e4192449515b896c564f992a2a914fc2c15c2755a872f91b0795d92303378ad07981aedfe21d290c2bd061216525ebfc30922242aba67294295d3e9b))))))
(br 81
(br 125
(br 79
(br 47
(k 7 13 0x2e498a75291fa7887d2355221d3a51d2f0c9389532942db48d9727e8a578905112c520a89a955221d3a2248da3f074c4628c74d1e24ea1d0516e54ca50b4111b4a4c512964ce50a10a634e8852532326a466932f788952744fcfab97e9949a8b95b9522735f9192d26243c449aa5a988632dca99490e85a385cbf4a99fc5496a5218b459191942e2227442a8af19789d2e5fabd)
(k 8 13 0x1eaa92f45e93a2f4a93ed24215524a53a2157a7113194a54408933e86f4aae44a5053e8912a58a1dc62a26911f57a129414bd299f57241415e32bd22a7eae49a8a6931aeac6491ea98a93514293f59d6325a5748ca52a970948f15cd84ca46869124a92e4de4a4b92a63e232789c4a93b8850b92a68298a32254789c48594c1c2de525c92954c4478824c1d0f9492a5cce57ea508a9e26529893ca45bc54d644d491435fcb6c23149511b514f1ad92a4a6272d10f788958ad2454bd66a314c90b63bca5050f5446b644626a498d0a23632a142de525ca4493a74a911b9a91b17339afc563e89))
(br 100
(k 8 12 0x87a3e1e28917294a549484ee0f292fa156e236952e4fe2744a60e8d1395ca529510728b154c53a4c5e241e52855f98ca293b3d61a9497221a549725f3f8254b99c9bc24d3a2e52a5150a5110b051522e4f59cca57f3f0de2a63e2f890a72c5579291124ad344acc45ca37153f8a120e710fe97a3e42a241be5295098c6d294a898c6c9d915a3ca50a5f5b84ee622348aa16530724e949210a4d7c94db50b159d9452e52991ce57f030a4bf4ad8a81b50ea92461a2a4ad152152f59ca565209190b1454a1689a0e8aa15e277)
(k 8 14 0xbf14a2953f3f84660e63207295f9c44693a12489529295497c889267a888a95153d67e14a9b81ae413b4a6264aa9425ce233c1d153184b572870e2205fa8693a4b572bd07f8a953291392a5139d8bf5e8851c6522524e9fc8c9527e97a975c8f67f0f1722e6722e49ca3644c95949675ca5c4a4b981ade3e20e3c56e4ed2e6312f3f8787b25ca52522f5fa87c4c2de52952e4de0927e9299c9dc9cc0d5e910a925ca1254ee2f4a92846b18a549dd491c457cee2f67f1327eb93789fa5e1e10a9725e772468da9e2a49d3144da549c9528597c0c1c4b1314a92329d152b943cfcbebb0299fe7e47d0714a7f2523f98aaf818f12a4378fe712522529157885454a578c4c5786594a54eead)))
(br 95
(br 100
(k 8 15 0x4650d48c25462a169b131398f886ce4fd9985cbf64613a9513ab9a192912a32d345cbf6268b23e3c4fd8987ec4c4c6727ec548aa0e6baf80f71341d15969eb431724ec7c40d23429ac10b1378b169a1e28582d6c7e915262959c90a434f512a4e90b31172fd1124091a42c1cc63c4b982c2c216621e2858a878c4d0da690f28642c5418e6a629ea5c89d2e62b1f11a1029d539730d9c847d731521aa90969a512f10639a8892061646a744e835bd5319493178a160f3b)
(k 8 12 0x111252f50b94587d4daf44a5ea13a8b26d7b2307d3146bad9370307d234f55494a788630c71140cf54e89d14a495237aa057b0b2460c6a524a2a4fd82943172fd5ecfc7c97a94c4c22e26272bd7ac8ed627222d72f58591516d9482955329b0c1c4a60e8f8a1c1d1f5cc44205ea2361a8f85e90b0747ce25394314340bd50d47d73399dc3c5ea0a2f6462522a4b9828852757b07222868f1628c582a244a43d4e2bd4e9154149d07a9c4654eaf5732309d226e2a68a907246a76521e294994328e29d10a8a9e27d5ec4d16274a1a4eb910a7a8f5868889eb391123ecb4a3a4f155c9e26307d5cc143e8f23c50d42af6169f))
(br 137
(br 135
(k 7 13 0x929fa6311528915949152a45154750bc4fd2fa2c03cab62a8745a6c909419690e4fd530fa9f5e81f60e9f94aec9682a485284be8ba08079a0d7e5a7aa5c3d66b073e4c62824d633073e57a1534bcb4839f2a109ad4d2e295531f94c6c8a9233e515459610f12a4bea528a9489d9a92978be6364b51515311b353e9510fa54cd48b50ca60e0653243293aa17ccd4649494e9495cc55fb3b)
(br 100
(k 8 11 0x12e37972951222248578b1409f0aa7756c56be27c788558aabe46276949ec78be442842cee1dd175f56c54df4304f86f2be77299684ee629d262b90af9bcaf9dca62a4c43588598c5496b15e30715e14d23f29a991522a57cb676af9bd4e29a54e529d9bc3c84d65a794a91a3c5190c58fd050a9722a3145098b41968f55165227c8b22a23552284654550a639a8469b46295a7911a62a16635f2fc6c5692247c2b62a6b29e8a29c42a2aa18d88a97c8a9ac57a84a74e97225d8afd)
(k 8 12 0x2a4b94a6369702f8a35f2f5293784fc6c0df5f27e3679143292e52ebb15e05f26d3a9489d4a55ea15685cbf43b8bf3f5d8fd2a4c52353f2317a4a55e11b4a55ea156854ca4974f92912e8a897af9bca697a5ccfc3152e9f5dc64358ee2c2470d63e98a6f578628c591abc8a8c551515919231366291554cee4a9482fa2c3895277a39bd5a25c29e778a98a0c57c8ef5f929bd761f498a5ac521a2ed1b3e885a36852f58a5f2162a576770bd586464a4bd379ad3ef1)))
(br 131
(br 135
(k 7 12 0x7d2e68a434b97aa7c23e4150a7a8c69f1d88297b354a5395383c4a92f66a2f67294d4c4a539a998c47e522160a7a84b9f57a9f29c6c5b92e3790e9f8c652464a54275294aabcd613afd116c5176972da5c885454f12a516872f9154347ec7cb0cb4274914696e2855329122a8886c6d299ca2a1ac869ed535321a4e44ec5446aa49ca2a91a998d4f3b)
(br 79
(k 7 14 0x20a78d6c9711f4b89c9931f2b2988be29a872d3d6be3c52d3d42ab5f59cf54b871789f454d2e64c7e521f4c50c53b8fb190e262bc57a11f4bd4ca8941928f5515412f89523486a14549727d224a75f82c6c82842c159217cb97885cb245cbc47887d50d730537c2c324f13895242c7887d314bebb439450b97e8c57899442ca64a4f135a460a4a4b90bb3e9fa62a5c3887162bc57b23)
(k 8 14 0xf52f6369708d539bc20b1b4b91b42c4a972771ac91a0a284f118d058d8634fe163c50535a9cde4646321c92ca48da1b051230d2c5928c553bc55e910af17d4210b46cbea18c838ca48d972fd23685c54234be2e51b37aa60a1732074f9da1c50d16858859dd03539bc15b2fa2e161f4791bc37a448521d8aaf78ab412996ced0346d23508877889687d78cec9dc6d234baec4b842ca51f42c78a1a2de624d498a148ac365226b3926b153f63f3b16e29ebe0f2952348fa6223e63a0a152f1b48cbe13a1dde28f87713aa78a853c551f3d93947c4e96f1535cec358ee29c7728a0a31c2c5c92a23e7a9426340d4f1b3787731442c6462bc45095a4ed2444894ced1b48d0a5f031a066f48d3a10e9162a9d5ec9)))
(br 143
(k 8 13 0x22a2be771f2fd4bc6c2bf1b2529b4bc0c26c8d9c9fa3f49b8ac8c7c92e918314ee978dc642e52938853c6cb98a8b97eac70505b8292e1152a60a6b918c517afd14d2f58b190b654d5b4bc16369f21a5ca364a4a29fa293458aa86464a5492e5212768d9235cbf48d9194c42a677495cc560aad0f51730548cd63e451517234d82e55b1544429e6a454c62548aae5173914e525393e502122f94e835cfc8aa2d72fd9d84ba94f98dc3c2e6b24e5157a8f529cf63d50348cd6434b9246a720a81905919aeb613f3d54e5cce50528a908772e4a79cc3429c77a189d434a1ae673150ee538a74e8a4c5572fd9d836a5c4b8adce4a94544698a97af98c62c0e36c9)
(k 8 13 0x22c7708ad55162b4ef2f0ad789fc7ca46b3c3c25e3605dcee365ca5e068282ee77150bb4bc0de2037c955240cbd5cbc61a42c444bd4bc6e322369787d3c868c949e1628b254e64623212a6398cb4f58d90d21a8890592c0c2730d37c2e7e3c445592f5262284c5a99e2122a11114bb1637191e256a7264864a8464ced2f0d97919122f109d8c8558689162b255e121455930d2428a9214561b0f1053c64a3c493a5ec986c0c495194c57213b9cb261a2733178c2c31606454a10914bb163243c62a52c97a92f1393252f5b103789934d139649e3158693b57c57d8b1924a62abe94bc41d8c64ed0b31606c998c6e9e11b524f937aec5c8a986c142ca6f86bc45686f5d91b4fdf22bcf7190af8d86f2bc1b4f9454de11321456bf3b86b24b3a7e4fcaf25e314649455f318cc8c0f99dc36a69fc3e86a7))))))
(br 86
(br 84
(br 89
(k 8 12 0xb70fb829fc49d2434c443093a1852643887a325513b593a88dbfc4a63282a44d2af08594a0a3484e8e6833a8828ea9307d828ea835b95912322b132bca4454fa4292143ceb0d07d8a90a1764af143a841a43a8d2af41890c347dca50e2147526e8d91b50d377f8752861a8fd643c50e0922babceb13459592421fe366949b248791943d057f86b78882bfc92c3ce64a490a1e48c3482a4af143905494436964dd2585834c16367d9ccfe8d)
(br 131
(k 8 11 0x1194a4a8c14f110e4d489ca4faa127208727eda6b94b2457929414f14588b27c458f6af9b91f252324924eabc9f918af20a2850d42843c65059a97c579ed07331299191510e3dca5f615986a1c1beae57a3f298c8691f655677292764188350957116b1cecde0d22ec355f51829195654d0fb1acde2853b40cf72978a4445539649f68ca363ed055cbf4539767d87dca41cd0e4354f3b35889aec4a622fb1294e4216531528ced062263c50d9dcfc4288350adc44d5342a9c2529d246a6af3d9351e25cc1482c6c8aa4a9a8af22aa194c4c50972469372e622444855b929434f157ced170f)
(k 8 15 0x29c43e771f26e3fe3221a874ee1e2772578c4c489fa39843e6b213f53a7889d3c4fefb06f242838290d47d13648913fd034644ee6f0d24a62a423f9231378d349b8fd3c49cbfd4e13659d433154eff8c90f3f49c9397ebfe3e13cfd55c1064ac86daaf1edf6494145e294c3c9115e2889d88c84465fe5cbf627232328690f2890d1dd03a7879286f10d6a785c94687191e264c354e21e79028a9c77a18faf1324a18fa830d23e90f4d922a11e26494281894a84c93c6770d9b82e31b8ca44a4ae45250f5c9e4a4922a13263e1e40a34341c64a1875418f21734328bc43486943921524a226e43c49439a47d24652a10948f14a4f743b6b262626e86972870e65c9fcf10a1399e2af27e1beea1dc94c4d5e15e9d419294ede27b0f11e25b9bc43a530f24294a72afb684a5399fa06875c945f715)))
(br 78
(br 125
(k 6 9 0x24c9f17287119233295787928503439ec4d9fa2624468a5cbf67e1729b8190b0aa98c6451539b388ccc44ace6a6fd57944288579d6320ca419fe52b3)
(k 8 13 0x2cca727c870b33f859d2d1b4fa4c3f9fb1103ea04be3d87d1fb671fb532888aa048a915a5a4566af252439729d9530b34a632615791988915223250fd57c4c1454e3593b3d9371f2365d89cbf677073cc3c41e1610f7ca3313233077e88cc54f91f21f62a8b12188c0d362cc59c2c599357c9498794752553167438cbf55ea110d14e598932be0f19aa8f91f20872a946336542898a9cb32328dcdc3f85ca2c7f4d96653d0c98a529d90f29caf0f6599fe871311b8ca17078a855166a19fc9b15e8192c2bc7f9d89b4ec4dc0ca72bca32713617cfe1fe06b992bc48a8a12be1a276fd25410f157eae63e09f2be86551239088fd262a1ec4397e6afd89893a1ca19fcb3aa6af40d4e2369cc644fc2c45692565499a8af42d3b9cbf60ec9))
(br 93
(k 8 13 0x464abbec919f283c3c46e32828f60a77fc66463ec262955794f1b13620b3153bfcf3210a99a44dbee328288cadd4221e7da865396e952165ba848792f43d727fa6cf3152262bdf614e3bcbc43c3caf838a1c649aa529cc3df22462de1e3fd158cc4c5b8b78795f073da4482853c6e320af8d97248d317fc64143357cc3e264ed0548c20d5e4953587c6cb9838a2a72af2a69cc55072e5f6fd0fb41ce21e5363e4a19ec9fa07074889b1360ed06a105f8985f839f6935b8b73ed071023a9f2314f6830fa5ba4c10e77838b7226c53d88596f137ca455e21e819e43c8909e6068d0f9378438def981a454ef1)
(br 120
(k 8 13 0x10a7c8b344d072491941c94c4cc2a523642c40c6d6608562c6d0b83849c41cc69a94adc3151685c1c4f57a94c6e264a5394bc52a0c4becb377da7c9787d838a52ce8616c599f70f486163ec83a1c30a0d6e2273129421e330721ef962a846489222a7d1d4a521422a7d1d4a52dd5c3a90b218c9070c2fb20e418837da156e0bf1314afb10b9b93d20b378d89498686b33fa4c29462a164194f0d277259c8a1dc559166872869b94d4f626bd8c9073ed030fb529034ee0f2729646c7bab81aeeaa5456a719106b7948378ef1b13b928a6c4ca78da0f2720f0b2ddf291)
(br 126
(k 7 11 0x1fe8dcc5391078d9fef9090c4dfe2cc9524c752f6371927244df222c89d4e2a46c8ca2a9cd4e0e285670f12247d073488dc7c8dc1cf3052364ed1b10b5b29e3e4ec9ac6e0e485352372726aa2c5626c923220b190f679988959c82450339a289124c9ac4c28a0c4f53128a5636fb)
(k 8 13 0x18aa2aae491fc3e5073cc3c3c9064abec949451f67f49b242de0a414288ff46cd31941828c65293154226e7dcc444d8b2309f24e367facd9246c3eca728c8c7b3cc84908fb1f70b878fb14290b250f5b9191f7050fb49b24fe41c27e528283496ca1c8485c3e328327244e32418599067f2dd261310b687d0ea7194abec1f482a53438ca84a190220d422dc7f51526c930882953879537da5487a8a4850f8596ea116e3f9f24dc5bc4cbe9f3cc543fd0d46c874a62a41c529f214a8b8aa0cb3878f94643e51986a1c44cb38a96f295082ce435924e3fd1b8ac64454b33f96f298283cc844163643498d4e2b1905bc4e8a2dcb316f038aca4ac90d9d9032cd0e254831666594ce5f691))))))
(br 91
(br 93
(br 125
(k 7 12 0x25c5092a2847e92f53e42954b83aa8432992954997c5090a4892a9b0da4bace5345892a3f5421b523312be4e52da7c56a68308a9b41eac91262a855090f24e97a9f2115e43d0b154a89741c4acb44ac0d2220d5329115508b1252a1428af40d220da830fa15394bd5071554c3420d22548455312e9d542f1)
(k 8 14 0x4343e52250bc4465fe86892a85e34f21a21b3f81897abe6f1ea838d90d3c44b4f5a9c6c8d99287848b261b3ba792920a87c6cf110f8d9e3192222626d23487a1436a45430da1a9c50891194f25489122aa19489f29aaf12d2892e4b4bf5f11548ca4455224954d908a6cc5faff8c8106858aca4498a12629f428974a89153857d4c57a2d071b0fa1ff214a84ac844a9b55218a32abc37a9d234d09f5094e2bd067fbf592494fd0ff92cfc3261a94c54f98784b54e49434d358a9106d92a2aa924a9482ec85253aa85e31312d4954257d0f0912a60a4b496cfd42648aa99246aa442992a187cec50993039483267681a441b53b41a1ea98685a4da7ea5c143453f4324c69157a0c22d070f8d8a72a453a344882dc94ea4152546a85e307))
(br 102
(br 120
(k 7 12 0x12587a6c5fa0e4952d89a7c4d883c3d4e4fa3420e8ca4aaacb449512af41842c652515e2528996c4d3e24a852be724a5194961ea512d419134d91324c41e1689cb50353853c6513226931198586589cb42bea5ca64b035988da3289cb5f691)
(k 8 12 0x49482a5b0713b83a4b0f21e2460a43c919dc7c898b315e52d3e48c4e321669f11f40e4a918289f20e88a26819554e48fd8e76a5296106f59daa57e41c92acc2542da9e0f3b44e1f2909241d1f5549f999134888fc1c94873afacc2cd3e1669f7e9229725e4f92227c4fbf62214a65162fd57a0e323d42cca78fa443d54e445668f92983a7e0a12f8895e8320625e3e9123e4468b397d8fb1535393b4b4f541c1c244f5445061cd1a4951347cf54452eb314e4b529a7a0e8989b2cd298fbe61f1b15f5992e4191914e25d3f1f828b30fd46e6a92a5313879034651315294bd44fc7d7eff))
(br 84
(br 125
(k 8 13 0x2fd6c9a94743cc994c4c1ea754b87f64a5410a4a94a8aca622415139681fea7294e5217aa0c8a85d446d2236f540e723d51522ac99091548539488a12bc8aa149cbd61e25ea3c9d350f54193b3d503a39924ee1f2927664c849395b9d841da4c97ace4930d0a120c71564448e2913a8b321f070a1ca441ceeda2849da0d23154292d1131c65a81ca443d073b52bc44648fc54fd938879fb110b349c665e2d27f23e88c3c9112e1b50f88c56521667f3f48a94a7ea7c4aa448892a529eb0f969154ec4890e454ff0322a931123f8834a883369153a95746bd672b9)
(br 95
(k 8 11 0x8d296831124451f52a7c494c97f896a15e232464a1f4b94929254829e28688d94a14494958792964a86667b1e25c9292e6b24351f7f8948b3455fe7521ac98190f3243d4ea3ec5410b29648f587bfc42bc44a8f53aae6268b028a2d064f8f1285033d4ea3c60b0b09722de220ef52e49294e5cc36723d47aae4f108578aaa3d6730d41820d4a839ac839e21eb39869ec3d5119fa2a1c4f583a2e1e41c4b91646c3442bc5933b)
(br 89
(k 8 12 0x11bafa962e60a11bafa972578a4442c7b2274b48a843a88c9d636971054650d44c8297278c2c44e5a485eb1b2f878c4c8287ac157278c2ca7a2646505889eb1b3f842ce5fe83042d3e36838a7a85038685652f1b8f9192371f7f88da525f08ac6d2f1f10aff8988fa37392261b47f8dca5eac920e3fcf14a62653d1f17278a5313a58469425cc945cbd61614e8d2261ce4aa11254169e89cb51103f3989731c7c25c39a36be888973248d9cbd6370f)
(br 131
(k 7 13 0x139369fb1b2e4949fa9f2365ca4442d1b4184b68f1b7e90b1071b48c644ce1a8d93e2e50d0af41c6d23051429986d418834f8a715e8348bc422a9ccec41c2e1a20c6b788933f446a9c2f93e414752155e838db2489894c4d161cc53c34f121a235e254ce66b1e21c4f541a2e7610a73135a98c2161aa90a38ca535436761c65a54d0d7aa0e370f)
(k 8 12 0x3245cc3c09992506a5088a0e365cd1e321ac85a8449542214a1358852844550a4a5254854aaf41d1de24ed253f44aa4a7a92d3d54b1b27626aff4a4f1116b98a93b4948d3c54a6b8786b20c52c83a69ec908953d5060f5419d47fa569a1d5fa970ff7e90a2150646cff4ac55931320a7884f9070510af13269a21f3b17278882921649b61b0b08fa32899fac9a59064ee1e7b9f848c7cf108cd8d0b48a847a90d42a0c509354a696858b9436770f1267a9221fcff4ab262aa7)))))
(br 87
(k 8 14 0x95284adb242844a94a834a410a5f8da529f252918c84b9064fa841ad3e1274a49290d1d06a50638d8a545a45e21fa909ea8b0f5093213f52e789f31b12a5094a6b878972522527fa16428a9e289115369150f64b51541c6d0a215faa1063428fd0f74d62a45931314282844c143c90a7ea853e46ca122a429fb192768dc150610689a2c294a1216524561b3b153429fb1b8788325c878da8911b428837ea859224a86cec24c8c86396a0a618da1a8348843d12a513ba28295074387a840caa541a45e3070c91129f2f88ca7c4f9223ace52a2724b4a23ad4ca0a7c4e496a72511d6a6224a54f9950613e41a949c90f40c9f8aa5441a72879928510621441d3432ce52a91948b129441a8494852962839ca14326264e5069186848b1427c913a90f42a844483b2529f41a95e2fb)
(k 7 12 0x10f4650d048ae4c986cec92a5b1b40c46443d372599a36b30a5136a19283ac960618a86903294a13ac9676bf0b92951681848abe9f43d038d88310664a1ebf29292906a19dc1c14b032148da868e09b92a36a1878c511b59a15931309f43d1240d225c843a77611d494a15420d2832e494a850310687ceca39399dafd4afb)))))
(br 126
(br 78
(br 125
(k 7 10 0x2ec9caccb9276177192a4ea930b34faf4549664b82a67ea14397a324a122a54a1eb3a0c54acd5e7b17212e8aae4bb888bb2ccb90be5ca1c59a92754981d9d426a753ea1cbf509192daa2d241e6228ca2ab95e99ca39072cd15879762bc87acc288cabb051b696420d5e799c898db44f9774d263538c8872829cdb5521062fe269ca9345113438f64e4b0a9335839f59285)
(br 131
(k 8 14 0x2ec46a9c879769ca5c42d3e3aafc1d49f2ed2e5fa4c24c9ca2d7ebd1065d94754e3247c5090659aa6af918a714e5150ea12764eea6af15e539764baf61e21c16f46d479ac4cfa12d064eea6af0559aa7ea7649ec2e52e27d762cd2614e630bb4b891539d445a1654a1d42284539729714549c514e3392e516bf5e99c9c850be5764e4a492daca730b5f8b0acea9ce43ea62166af2be9fa2be6464e4578af5d9595353f1b8c8af29c7c9528b25a3e646bb1528c9457cc6c7ca7247e933b8789d92731939b7939a992320ca0c4d499a9f59285)
(br 137
(k 8 12 0x167190a6339162cc59a63198da5c9888c9c5662ce161c46745afc17d42284bd4b93e578a9284bd0838dabe3227c9b1525097a8b5fd1c2e42bd42f99184b8bf5f262ff0554b8f6af12e9f8caec22a1ed2ea12bed2495155487b4fc92a6ab309aa77451f4f25cc569227e50567254b63207b2154191c541e50a1e55e1f49150cd5f30f12e2e5260877c92f35123155088f8a597e7ea125c508fa45535a9abc4b53531a9cf620c2846545afc4f89a97d0e3d8bb2fd2e11b1ee6aaf7c9f50ac9)
(k 8 12 0x29cb312e59829d7648a85f31b0a92e5393e54e1f2752f5672317a27e3dd0d4e10a5797b395245eae5670f0bd3382e57b238785caf491a6259a145097a6785afc0ce975f842d4d662cc288ea50c675ea62bf15e08545afc9cacebe2143dabe9a272bf5ebfe461425ea5c4b93e29b2d07baacc6cea715e15e83aa82f52e42d9d3e222968975ed552587ace37192325f9194887cafc4b97f4b46d3e2cc5cbe47c9ed232224d5f31b2925c93f53cee1e2b6af2fcb90aaa2a9d931f))))
(br 92
(k 5 8 0x47c41bee2243c7d99e930507d9671121f4982a349509741e4a20a9720e9290782a34cebb)
(br 127
(k 8 13 0x15e1a552752f45e94918cbd538bd52457942a959c3c48d4e21ea959c14879393e4a9918cd28633aa616bf17e498c9334bb508b319259a2cbb10620d7e539ed5e1664fb34912ed7a10a5ea9c16741a155e5eace371915e50442c65521d5421424baa43dabc1d485285520f67557afe8e2841d542f911a25ca19e8aba1663195d8a9152b32327c97659a845982cceaa13dabe1e0759ea84628ea22c9f42aa491a6627b234cd0aaf6492343c9fc657b1315e548f914b46d4f1915305488971525ec8c54afca5a37054f89128a9ea72a4a26851162cd1b22a8b42862d3425e93053daa5931f)
(br 141
(br 84
(k 8 14 0x29cb303acd515648b387c4c25cc937a1e1d47d0de0eaa12cd0654e1e64a155e0852354f432844bb148990644c83a99f53f0725aaf87f2bc9f8290510a4a8ff574b492fb23e7d8fb0ea2bd8a2cd0b1364c8413f057dc4413f2325df62bca0a7c10a3aabe83538389f5388d15e75599130de649430726c41d0a3da0cb320e4d9661c63e972b8c51f4952143e96653b24a594117196d350a831053e92a3aa5c3e87dd054d428973a9bc9319)
(k 8 14 0x23226af987ac42f61e17b0f7cacc3e51f48897c649abe61ea72327c882a84f9599073e450d1f2cd0b195ea7c8388525662232857d9073ed21226c950843d2d7c95f8cd9d4e12e509925ec4c12b194bbec3e4c99687c992855082550a972857b074faec1069314e418c962a5d6233451d8a83232bb1d43eb2542284b31424b9dc62a0d224150f0f2fb097afa0a254a114227d2afb29c48a0ec6254a71222ed2afb176a3a5c83a693148ca3a5e422c6911230f59c64a696626292c1c83a3e59cb453d7644e8f194b8afa5a31aec7d5149150896c1d1f0a19ac4e1ef912e285f6244975989f25c5f0bea12ce264f48ca5a26b27afc4c24d230712214542fb41b250aaf))
(k 8 14 0x2cc66afc9c95e27ce23dc7c0753da855e284afad83e542af9d810b237ca85770702fa7d5e20c2bd2d8797749246c950bec4ee0e8982ecaf83ce4838bb50be64609f2ccaf29e3e4ee0f390cd2ed4225ca126d7a286774914228626f98789caccbb0bd3dabdf62ec57bec5393e50c25cc67b57c4d921394b93eb309759c3c5893959bec4f89f7daec1670f3263e43c2cd1635b262643c9db260e43c97a1eb1c644ace448b25f620c988bb2930f32676a110632626911f6bd3dabea681)))))
(br 131
(br 66
(br 84
(br 135
(k 7 14 0x7accd132221e30514329a9abca708d43873538274fa2fca120e1a435054d4a0a929caa31520a7894264ca4d75357cec2fcf6579117a8a0cb4a0c5414315a991b291538abc6262fc88abe768b129898a148d43888a746aec2f8de4d482a32286535d0839aa53514e6a62829cada4697c834f88d1193c5519aa529cd4d4f1b13b0b334953398f62f75337ca55e1d464ca53e0fa4aa745656d9abc450c350efb)
(k 8 12 0x1163ee72bf17e9f15e4faec78a369ba5246d299d92d4a6260953d97729b69297ab245f8bf9c9763c51b0877aca5922fcbb32441992f1bd9b49c937648237718ca72830838d93ac95788d324a122c3bc8cb889d3c50d858f58da0d3e11a7b22c85a7683086c2d062347a9d5164ecf73908d4188d3db248693a248f1436169f5fccc7d8fb4f8bb13efb9482ed4264a7c8ca0a9ca5a7dabe36253511775914d4194319041abec70528227cafa8a72fb8688d2841c5f6359bca71f69f11b4ecde1dc833d90358d27359637dabde291))
(br 93
(k 8 11 0xa2a730d2469d1193ed3a508a1538c5a297c4a92e2768a25c830eec9488970daa2a84232774b9069131850d5c50d149ca3264a458aaf192247290cd50cdcb63ec91b1462a847da0a509268a2347ca844a4eec912d8d8a17d9193247d5652d3ba5d229f0632353a3ec3ee3246a749d9f662a852e2329d888a0e86630c625ca145b155e44d435388d12a4bbed13094a5b6b7d8fb44e321927d3ece24e4c96297c46a9d3f0f)
(br 87
(k 8 14 0x1073927cc951423292afe72272a52754541919415575153e2ae9d6492489878aa713458185534e92b292f63652483255f70f06f20e36359f6648789ec379071b3ee3220cc90d641bc616910923688dbc672648829e2509931b20a789ad222372d3c48291b24a7c78ce48d9534a51b99b24829e216641c6d929107d15389a848b1aed628450d4e762a6b313a831f2952b2a18dc3e6a043a861e7b21e8b0cd276d654eb733059a5c4b6e2276a683998284954b906614894726a9cd4e1f1b8c8a109d99a0c5fce42855724a7c0932d5093ac91421673764859cdc8378a4616631e29c855de27d9253e4b466c644d5e2f91f629e77398784b6367dce5192b22cca749672564496c74d8cbc5224dc48a372d3c592c5)
(br 102
(k 8 11 0x11b1d6321d4c54649236a5c949578c894a32a541afc1f6975988313b42d06bf52878c2c4697e78d154f3914a1197da5d66464f1232464f19ca348cb154e910b3438a12ccfb1668d142284b38d84ecd5f719166c54b88d2a64698b3b166a9c6d4f0f17e18abf4e4b6285053c50f077ab841985662557b192ae2d91987954287294e448c656612287ca54e8d11a53b16363e4576329c939ab92417b373c6e29c96c509e21e31946a46169f)
(k 8 13 0x16653af441a327da947d91920d4a2f4fb598bf2950f245426311b2370d232fb529c48d0f9a28bf99922495198794213f1b25a8cbed6653b14131ab96de23ee8a078c652e3c53e4a4f15fccc3e66b45a3846a9c45afc85a7c2cce2469234ed7e234b37dd144d5194b8bd2cd3e2f53b14d458bd4fc2d7f339c8bf6483c517130614f94f1b14afb22625c286268bb589f8d845afe7625b4923658ce4a2ca5f61171313f1b3ee326317a2ccbd25ca78d897222a79d89f25df6710c9a48a73c8a7295e22cca79ca361e9d)))))
(br 56
(br 84
(k 8 14 0xb13252e4f2fc5d93e1d49f3789525278a1c9f6487b27c8b5fd5c4ed921931f075a387513a78d548cce65e8fa2c6495512f9d9057ac35067b4b8c92369713a3d4ea52a0d3e27613e16830d23a894bd53e8b04b916f5949e27b5fccc21a7da1d1f27d9247c4365e1865a8192d8f9ec8189f96894cb63efb4b8326533b1f664c0c7d992326073933414afb8d9732d06914a779d9258187db165af137a4496aba2533b12e7d9732d3488b2ec4a49daa98afb04ba96ba5ee5b3b8885c9f72d44447d2d7d8a398c9f29e3621ca72dab8a5c8b9dce5eb0f)
(k 8 15 0x81b141932d62acc4151ab92767d87527c9143cdea501b491a074543d1af1192878c93c60696a454e514b911a5ebc43165a914faec589113d49e3d68e49cb92c4b33ec97a3f339c89ad15762322e6bf2d4449abd61e2ec46ce44bcb5191668197af12be4b5399d9494e49ccd5ea5ec3d4e25d0f1458f8b314b4d28a56545aa94a4aca65a5b2727892e1d57242ca2bed4a17d769325a16e723ee52524b92ec3eebf3987bd40f3457d89178af53e51c9f1191732599bc42771112724ca6aaa3d149d827d7a2f517234ecfba293b166aea6b0b99ce4899ea575393c57a4a5f622d359dc3d7e9d07a9169d5f9112230f12d13b62c46723ec48c7e32a51065d88cbee1eb111f8d911465f6b34b87891ba2ce42751abb0ac85b9ccb5e22371f8ca4448d7654d119d8f9464b31f28ca73538dc3d4ecd))
(br 84
(k 8 12 0x2ec6f07d4e93f47d2ac9116bf1929b894a1a7893d063243e8a13c49d9eb0d97a0d2e12e4eb2446c923d5114ea0d5e15e7a9d44ab249da0d7f3312e7d97e25caf12abf1ea7d84abd57f393a8899294a9f44358a4b52982d648da1a44ca70ae5fa5652f5649764ecfb15ebb115415253d55f1b10d4b89d1eb0d5797f3312f8aa5a1619d9ea499490d3c64a436237b419b4869e240cf197a3e2367dd3d1309cc365e434f19fcec4ac0c4a52b1f4b919495051f68c9933918b2d24a20aa541c343e8ea46d2d248ba1de4af157a448a8af5260a12d4d5f7151422852a2fc8a92a66a846b29b08fb46ca9cec8da76f59c89fc4d23142918a725e361e24ea86263519a7aa364a4ec4a97e5289709566a84af291f67a8fb94841ded6d9da76230f)
(k 8 13 0x28446cf2bb12e10f46ceaaf0af9daed42f1087ac52e4a8af2ec51d534ee530f50b3425497508c911543c9a41a4a1067d1d636f157a447899217b131625d8c33b879f621e9509287a852e3c4c92770f538bb4e44192f2d08349522f1129248a17c939494f30f08399a2606a3eda6764e547a9b255e9d07dc3e2a236795d81d55e5da840df0f57a95e22944b95e5d8194c69721e1ea10bb50a559a15ec911b3ee725d8a76496c4b8c957ccc444a1439134951194866a54a75ec3d3a09566a849294a970f13a94a494b320c9c9f4aaaf48c6425de225c50afc9c9e2a76688796287139324b60792dcd61ea74ea3429caf5d852942970f22ecc92d8a2a5c8924abde22bc5294e57ce45651950aed9a2ec25672a52cc46e5a4967246464cb49c9673744d2578abd22c5))))
(br 136
(br 66
(br 93
(k 7 10 0xa28a931642af12ea785b4fa6c3152e142c52a55e21d292f53f130a95089f21a50c9c8294343092c5a292d48c2a61b0590a9c6689d2a4be3152e254970bd4bb148aaa55e18a22aa9316425f4fbec285526292e25c9f4d854a84c550d4e4a44faf494c55f70f)
(br 135
(k 7 11 0xf53ed0b0b3a7a73191214e6467cb148ca3e7d94347e460fb41a949f27685a9e7e11a31493394a49489f25ca78dc6566237197cb34929f63ec928877ac8c7d9494dc54f9a182ce72f5292fb858b324b3f13753e5af98ca7442e7e3ed3b8a8bf2cd234ec8abee521f7651492536d7dc55252724e428d26ba1462af54e8fb48c4687aa0d5e53ace36a9)
(k 8 13 0x133515210fb31ac497acca90a52327dacd3a3ed527f08aa6690d0d3a48485a2a7f54afc11390b144ea52a991a5a46d29253338c84ccf72d4554515262c866eaf14e21a8c98aa7232b34b83fa74a50fea97d862a320fcbd8597c8b28a3ecfecd129998fea95f89b94391a164ed0b86afc8d8b3296671918a1669d2a4fe314979fd5efb41ce43f8a12f58a1067f09259a723fc645eb163621cbd2861617a2f642c514a7f7d8539668d09ca9506538494e5671924e8ca72458294c74d14abd85afc466524397afb4e9272524ec64c51065fa2c2fd029b0872f66f0b026c83529671931844c8329d4b199497a14a539671982c6d9a3d4a68fb94a0a8923e7a9f7152664688326e0a415f65fa95529f)))
(k 8 12 0xfb2fc7db3429d2e0be877d9292670d26e94bd57ea918a15f4315e4beaa4ce73194e8972fc294a162abc058a5c92c57da3339668f544cfb4344365e4dd5f1b13757dec4fd3a8692f4b82768f375797f331139184eabe6e2770d5f9234dc62bee732154a0c52a32166f53ec598834395e53d0c3eab24a4bd52c653a274a48b326dea15ea54fdf74312a0e22caf52952c659a3ed3b2328f8a57dca42cc8352a0a277214e5eb1b14a8f859b35239291514aaf7d93924620e867da1c41cedea9d54c3c315424e92143d52274a90a162abe26094cfd3a8d09543d3a4149566c641cd9ac512a468f54e9193d54387aa54ebb))
(br 83
(k 7 12 0x246751bd52a10972cceb1906fab894c9606f112946889a63577891911244e527c8599422cd1b578cdc59a48c50c55529f14518af5919312bc3aa448fc86320c5908c548c0de339246284de234c52868a11a379b4f906f9d86f3160696a5d222333111a62a32972332390aec8c8236bf193a9195e8236bf1f9484a539b3c964625a8f92c25cf1598e262d4df30f)
(br 87
(k 8 13 0xa126e4bc6454a2b0518a8cce41fde22a4c50495098d3e31576143353161e2627ca2aa111550c64a90634f9214bb159211548c6418ca948bc43e519319529f152bb3bc4c2a5426288598c8ad7d4d41632869593e478ab2548f17cc36761fcc50f68aaa539325ea4b4f11231943c3e51550922c92328a9f25521e7f0c9a6a2aa9192988f11e217e42c9a68f17cb1626830a5418894892143c918c8892544f994989394654a2a7398aa0c4f906c93f95f232bd48c12319b1890a5c919c841a45934d6283b906a51eb230f148c5552fb13e4889d2448c98c3a8f931b152e1357ca329143c3d50f244eaa9508186329d2443e430c65421853a630924e9fc48b1417c90cf43a9de8e1d4513ee720fc630eaa08f65f87aa506242454c213522630ca419fc18c9ba267dd3522c529a24441a2cea3f85f49aa592b3)
(br 79
(k 8 12 0x44cfb1f641a744d92d05b94a86261dc9b8fb34454f950862a5c4dc5462be6264850f22af57daec7d8a12ae7acdc87c7d133ed1214264c4c7f14264a462a1dcfb234899f67aa0d4aa911912ef18993623262a5df6bd18a1a462c4d7a4b444e5a8ca5c89aae4dd7af127294a32fb1312b298d7e321213c6ae5994a353a3c4879e282d6487ce492a3e43cf189ca478be40b68d286ae26c89a3489b1522274419d49b9066187c659ab3)
(k 8 13 0x3ec9b07d434fb41a9417b0f7889ca1e594690f3d50664acc4d8c9a68833262a4e4912ba96a7255e52789573d69617d13494f13dc3c415f6aca263edea8326e8f9f67ab2566a9087c4c4664287bec465f61fe87c4cfb62a84244a7c85fe87a6d7643cfb1f28c9f69c9dc868fb938509f70f8ca0c36a423f87da32599c9294e447c9f1921af987a6d4a08ca6af98788d18cc564c4c2850d43cc63f98a3fc7f43e268317687bed621627a98c7ca32750ff20a8cc7d9a9118a20d622329d3a97a2f5233928248953464c50cdbf91a48d7e3e7a82d8fe4a5193e4c7134957b0f3256697)))))))))))
(br 93
(br 137
(br 91
(br 120
(k 8 11 0xd2488bd284db3f13b4887513b48b169a9717a5084c8d29b9dc5412e53506ff8183aa6cad13e7fa55262761be2e913fd42136792843aa641a49990a540cb4d6292a3aa455f3111a56943535073a94341c56d34ca244bd15e48ab4a18a9154c454d074310f21c1d2b2909932a2a09764a4464d358a26caf3346489738a452b2d0971ee2e2444dd7c20c919fbfe0626c83083489ed5e4a436837be497488af244f71706925c7b8bc85421362fd7c988839fbfd26095284d3494a4990a1238de2bcff41aa67725)
(br 127
(k 7 13 0x19b25098c5543571312862a911312628ad7d4227f2512657d3506314959432529f1b4bc849e8a0be54d9595798bf415e7aa54579ea992b2853585310efd3e8316431b153253c8fd21a8524af54688abf4852bcf54188a9f2732a6830abc8676949ed430f131316423e459d5f42cc68a05f20d0b318a9292634545443869af9032bc4ca150621442b14954bc869a45450a769707d4bcadfac9)
(br 134
(k 6 10 0xa69313e4a713fa697e969107153683150911f69b210a9ca62a6083e8794897c3cb053e07545e6230436c5653532630b57bec4ac4c97b214a6a615294b06770f)
(br 148
(k 8 15 0xa14b523532fa5c7d9922a43e90aa1a084c922fb324a129c1b485245425f0fa97a9c54f912e15250d04509f7538a9f24ac3d5424554d649f7532fd3c1324892b4da987b12e48d4e324854219432a4c2f8972b8242993686948c5442899368a7a5c5f48d34c132d4df62a4a1262264a92469a0650ed0aa18ad4d92af057cbfd4cfb2d4b9215087b14d42a5d0712a42c55922440f54b4cb4d48824ea7154297c4690ac17da7c4692a3050a28e23677073e9f630515325430f)
(k 8 13 0x790be54d5e17d3e993e41e490a862a0fa96cee0e7cc3c989f213b41a162a48427d0a57cc69a3e5fac91922f89115298beca9c6420c5f48b262a26c5f4b8c97c93b4b44563290a5b5322a54e3296cae9e324fb05f4b85f25e322625f7d85f64d7d3e26424279af932970833d893af89717ca694d90a0ea71926213e5f9a83e97c429326b08c994a2194ea83a9bec1fa57e427d2f93b12e4c5154cd4cd625ca11fa90aa49141b255e2a4c949496a0f1928e54ebe9d93b20c5e9ed83213e61f1b)))))
(br 79
(br 126
(br 100
(k 7 13 0x3eacd233e4650579953a21c1955e993e8655ecd43b8873289d2457b1505255f8a937839f3433ecee245421332341cfa1cc87292712469b8a0a93378a9499a8a9917a89ce5a5559a1454e4e10a2f4f74d41e6e504328fb4d4f646236579f4536361ee6e91908919cc48a065ac5)
(k 8 15 0x4ccc45ec544c97226662146992e64646d66609943a8993e98a1534cabcbd524ca524f9a087d1ed1726e5cc8cff015532af2f62a1c50a444af2f52b5315e1673746cff428915eb163257c3ea744aae44e8955cc8c1f4918b8915e8879f5321327d29265255735396a5c12e7d0ff8ca162e2543ea743eaa4ea0fb2d13a0b897e63577fa1532bf18242945888f92a4693fe9227488ae4ff439192e45cacc88b044953d8ca22f90b9599f260d262e25cb314e4d966851825994f114ca347f92310b533fe3209159c8d1b28eabbfdf20f67d2431b182ff548f91f2810f99193d8cbfe2e5e9310becd1f2a39151f65fcc6a63347d26c3a8ca3e9ce47450ea214b2214752f8124a7530bf473e87d0becd408cb3726e9086b2cc6297ea71b292a29459885317c9b9e8c146bfd32a1))
(br 96
(k 8 12 0x50ca926c4298a2149b3cbec3b85cbd4e21f2850f532a658a9713a4c94913662c45022e4a92624db34f226cc51293898a4dd145498a4dc8494c3d0abf256989524d98af10948574ca153622e94a1e855484c9ec3e4ea484cd26c734ca158aa1252253458d89992929253070b6909461ac7787c9692285292530d262136bf43e4226d0f2fe525e56d4843b9373191d149892390b142d97e8791757cbf49a1628416d0ab30ce9b1ac1cd0a4d8863e4792e4b67791c96ae1aca5a4a3350a771170cf23a2a6e228d)
(br 131
(k 7 13 0x488cc5f93725d222a278c9442ca61f8321e7b0c9548f5494235332d5c9519b828685244e22447aa151b2d1512baa8a151acd0f56491a50aa652214bf1665f888d0cf2710b338843be4599432942898a9c42acd328d1f2c5a28388a2cb5328d2a492a5ac578c8c969920995f8cd5096c132c98a8a11c446a14998ca466e2cc2d9229928d7218b374c428d321c4a362cb44889128e5a9589998c55e30b)
(k 8 14 0x25cf143c509eabf0f12fd664bc5c78a1eff2325fc2c62972469454a4f913a8aace86235570854d91b4533c8c0ff66b15421c4a9879e23d44c4aa62b357e7b2328785491a6b09d46accc59188d315e22cc98a1ab95fa8c2a4f92af193a8f5948713149b5e871234a916654abca697ac5a99fe142c94c43e87d3891a62a5c2365208d39d4e3224c7364acc4d61e28522f9af88791525cb3969eb290b338842b249762af54626cb32ae7a97cff064943150fa5097a22a9a954c596a5cd65390f3ed193c52d59854abca13d43895262cb4bf534cc6c1254c90b1907b50b159a2147b0f911b2318a7c96685ab89bb14f6cd2d92d2346289748d1acd0e246936790c54b89b31430a35667c89b2ae8d11a285f343092c591a1404dc929966a858a7ba28bf234a90bf2d51851beca13145498a5f9ec5089d46acc2651a62a5e4311))))
(br 67
(br 127
(k 6 11 0xf64ed15214ca3462c64468f70f08d4cbc42150f4951a4552578b041ed2e2ae55d6685468919acb319c214fa62891a6e85599ed92fd)
(br 135
(k 7 10 0x5491a62a86c125afd0f18a8549f5433165a2a4469f6530728a8a8f12525c9e28d3164a324f97e92911a4e9293ecd47e8994697210a8d2a65278accc58394910a5ebe4a485e86542d15f29d0c97cae43062a92bc68723)
(k 8 13 0x27685c1c4190b5994353841a74a9888455e30b83a64235f62763241c7b23412323a198af978ab421654c552578b0432441d5262bc67625690bc616274444a391a5c2a64685becc913b42d8225a62a630b83bc67e5f12146897968b93163227681a35e2274a929c42e5a13a8da2a429988878d5c2c64278919232b10b98c9e30b8a824eae24d1548bc5f343568fb19d431927d8c91b48c992f9a18cf5f7e836a2a7c91c9898aa717c2fc0c3ecf13262a192b1988f17c9dc4d878ced0b8ad3c3e64618b234664a4642fbee233f519bc274b90fca0a16657e982264c17893b06b2cc7742c8d92166c90f11a64632566588b385a64788f1918b385ab4c1a18609254cbc413a7791b24f60fd649e33b09abf5920aa992a4c578c8c265154c52d78c2e0eaf)))
(br 73
(k 8 13 0x6f146a79070faa39d87daf91b0fb568faa3379c42455a37a34a7bf44664a8d8ad2e4596327d0bea12cdfaff2ae0a3232ce863e636838952ccff1670b4c8f16084295a60a36fb1f28d90b3e55a60bc53630507085455923c5ff1b1f61d5e2ad548afaccff14d428eb5345c4591ba9a2e54e6259a5c4c87e1174385a2efb17229a91d4d173e87b0be8559b25faaf2ae486162cce221498957409b5362ae9d2863e6aecd059d064211a8cc8cb3aba1490849669ee222345c82ba74973e96671838751f5210aba87414e9c490925368a095c2bacc989154093d17a185ca4a42d06ae9b0e6309723487f9a6421ff2536a358227425a8a9e52ab922e3c4b9859f47d8fa710fa8d518c92641fa2e7303ea66629d1254566212a3f25645a664625e2eb926e50a623d941095a68f93a8851d5322144d9d4992e6e331abbfdfabf)
(br 127
(k 8 15 0x2f45f8f942c45afeae3c450c8cce2848d2a45095f191530f11a54bc4464a93c4d2578c566afcf69914e5f92e5e8974681f55262afc8d3db047896243c6f4c8a92659231435906a93d8f11454d5f30f2f42bd033d4f6c95393518a992f4f105050b2162b24a98909624cd4d5e54d7b194bc6c5083da2ea15f86f1ed5e2629711a4b859d5d7e852a65986f0fa7b5fabc4591b4b8f91665f8a9a152e5717e4a859dbd775b487a325fdc50a2fd8a7b9e83dafd1aa14c8598b34ba143d87b5389106f428f67d4ba844dc919673d4282847d316433b2433710a62cf4f6af64853b24409198da5d7afd)
(br 133
(k 7 10 0xf15e9933f27e44632509e2649bc608776483eacc284be4b54359a2c78a6d321f2c92429191596a4a26ca7a1a64de1fa3f4a72cd32a11224cbc48aa5a4d5214b5fac93dabc254f6838af1ecb97e8a31e27b13a5cbf5922569b2424b5fa12ab93d54683121172fda18929b43ea05466f1fa1f4cd40888da5218692d334af789ed32bf)
(k 8 13 0x1193c51aa7444ad3f46497ea30bf49532568bf51cc47e8fd5f9924a49d95f2578be47e85ccb4f125a78c945cbf546971435886909134d0cf92c55a15f4319c57a867caf5fa2fcaf243113f45486b1165f7e9362e511172fd26d7e18af92354f570d64d8b92422e5fa835f85159a488b97ea1ef953d0d3210a5098af913a78a345c9e2889fa972524e972889fabf2c4589f2bd51c8c4899a444fd3e8a93144cb354e3f466a9e1e3f4889fab11827e9ea668fd3d4ca33502995f888af43e97e49566991e24e89d5885fca49d3c532a9078a5c915eb145093a5e9374445fd4d321424c9942a98a810bd3ba7592fd578f125a8c9e2991113f65a19b2919a9d8c811aa766c95e26f0a17e82752efd96896c444ebf63224a9978abc5799a7e8ca868cd4081c59b2578854c44fd58afe2e7b)))))))
(br 127
(br 149
(br 126
(k 8 13 0x1f30f0a9d2533053249195243df220a8364864b1462d3462be482cc446427ea7054c8551f592b3a4a1460a627c91909f236924cb045fbe4e616319242990fac91322dc998ccc4069a4c662ef94187c88ba3d8a9f0f647b24a5931a2aa29991899132a7042d24f6bf1454c8cd1f6929f59a8422e8f469233e54207baacc44bc5d7e11f550a5d55f34908f3290a2169a7cd963214d90aa4b914db2c641bc6998d260a930b32727cc8ca4c14598b3a9c652e167493e4599f254647195092310e48acd92bd)
(br 96
(k 7 11 0x10d4145f9e22e4499368da8c942e422f5192a364682a44496aa24ac52364618553235e28d84c89b1f28d49afe1a2652982d144698a9288d14d49527415f90b31462a3646315451322458b532b2132bfa6c9c1a51e4da3628e9dd664a8d82c8420450a454e17a3da9c3dafc45e924c89cd4d7a8f91899043a646992a344b8752148d4fa84525394cbd4102973189743af5670f)
(br 91
(k 7 10 0x5952650a0c284da5350614283122934bc841ea8345c41c368a14e6d14229b1942a068308ca15069790b241069166825e065394d41a468a136499b4a68f6495311534d36a0c214fa7a922498a0d6c4c9234d81a5e430507aaa4da121a9a0d2e4e45eb35f30f)
(br 86
(k 7 10 0x12317b19414829264657af10b310b91966bd9c891966bd78c3c919353161e4a60a78d148ca0a4dd0f3d94d11a872f44cd1451537050914cb16461268315242a3446a1d6649c265425e87d1a4496b2a6a4527190875eb152f21)
(k 8 13 0x469731911b0523282a445994e3891a4d98a4161b452468c82ccc64d91b1942891a6e8a17a50c645e88d8194323628c52a43e95262d4ca4a8a1a6ba8d82c847c8973e50606362af4a191831a5c3da3443b2436a843194221d92bd59c3c7c939545459188ba34bf3d56621c16e47174142a3172a64645ca93d5670f1054b9672158882c0c8bacc9c8c5a2c8d7a33466972f11363e51b4509d2a69a3c50559c852624c4860a5f8f1819ec8c98a18b053c60649a5cf914d788ada3e722e454c3c91a88c5a2c8c4647ac3e722468da2903152236b30f415199090378acd33250cd2f482a1ef540d4e31453af50321ef54b85ea0aa718a829054652246642971f217a7ca5c318f52fa7d670f428649ea818f925d7a9105eb15e2234c58284baf6332107b7ac3d1f1b)))))
(br 89
(br 141
(k 7 10 0x5395e8309943c934f92329e068d27a53821533234fa84918c6a7a5c27d0a13217d0a9f29d4229cb9042d4d26830856489ea9cb94cd6d5e25c7129d7b1918a4d53d5093113d4cc8414f5b4cce51a26a990ada9e9946ce61e8293912212f5f42cc592f5)
(k 8 14 0x5b22a629b4216b6910911f62a829311f4914298b21062cbe424545ece522ad1324d854d5d8aa0b374983dcdd424e49791f375e84194f672723d91e2f65eabd6c479535e85f21c7b17a43a3eca2fc61236af3742bf462a6a98bd45690a4c89ca151a21c4fa8445d322929ba150e8d11a23532bfab8455f2a49535b978af15e55d5337106508a7468f5234a154d6c24c7ca85fa1a4f54cafcf607132a4c97162464a93f5268309d499623d4694cafc3e4692a69245d05499ea8d47c94909ea2bca110646a154f11a419395788d43ab632264932461329f21eae7a9268d04ccdd3ea128ea79514e66e43d234dd32bf92c2c9792308290a9321c7b9bc35821ec628a95088715b2d8da8f46c8c13646b0423ca120cdaa9a88236b254cde430508d9b85462e8d4cbc426ea7a3d26272a288dabc8c46a17374cafe4b03))
(br 95
(k 8 13 0x3d92147a4cb395b8b8a2c5d624554543d3e10b393345c893479431510ba6a9255e721268f28531a89b49c939abc3c62d1533231725489b142692e4a93692e53df23e5174156209ba77312a32336a342352e4c4dab12470b1e2f94cc0c909154849d81d51f699bc952610a23ceb4924c316421ec7d23cc5a48a798a643d91a23c7bb3a2e28af931846a849b4990f26a0e3514d6924c98b574fc964626f212173108d9bc347c82d26f9ba3e160de8f0da9b46c942a7219b90d4844693626e6e26e9f25478a117220a8d92a6eae9381b044dd2611e991f2a124c4e50a5891a499314cd5c9b9261624c9268f2ce9b9ed5e1324987d42ce4414fa2bc854794262cdc13e5f4292731abc6646fd)
(br 155
(k 8 12 0xf12862ac13f4284c98aa328f18218216c6d8a9faa13c51e9325e929fa830509eaa93d8a1142bd182f5338ad3f41c4ad26262942998ccbc989425688d1b482942f5608932f4a17e99d3612150cbc2327b4892f90ab426542338f6fd418abae7514e4499525cc544a4a9a8c148a90560bd45e942498a48992f6732117a9156951594548b94998b579288d13ea9a4c64abc5460a4ca84a8897a687324ea6bd7ec651f232428a9294e5215691515321242265430d17aa722a86a429b6087895e9908d43b04608b1298ce97097498f625d32830a16092f2163199c629527b4ca9c272bd24685a64ce2429730462a167b416b21c4908919b4c1509e29b12182a35260ac9b491a8a430554a3e4b03)
(k 8 13 0xb7236930874cc0c24287d4e322a7190f6c957825ea7195e9537a817a9f142634ccbc262634c89950862c857b1b13d265424e57afd20a46949508af2849f062d1693174c8515329f0fd8c9a4f95ec9450a6214262a653907b27c8d4ccc6360f69918a50a7d82f59184566282adc234c5326631b10590a4f0d0a9369224ed41909e20f67ca64a8a3647258189084867eb7368f6831fa6098c24a63509195e824662c97ac6c42d3264c0e9ea7)))))
(br 122
(br 91
(br 125
(k 8 11 0x95348af54cae2565f4fc54578952565f4fc1c12f0f27c9b3895324c4faa6851467d2f89f2a6146654f97d2a23490ac43069e5788ad3cbf5341c6c4c5273e87512950a14a9a4e7d2f8930bea30be4b9829f0a3439370f3886d304284992a6a65f22ea9c3c454c1a9abd070d1522a66d4a86d0da951c4959153062f4f10a8a98221a8acad1b45cdb534995729b272871712236d1c8aa62578bf538182c62a60c5ca1c2c57886cacbe284a91522a4a2af0a9a797e2a2a49960d4d068f)
(k 8 12 0x12510653c6c98c2c54a531511e2663640e5307027d471b83857c1c83a3e06972362bc41b043064a0b66d4a87b2173f305068fa18970a98692194cfc494da2a69a33521989034b9828f95945435290974fc6e0f05092b0492c568641c82a2e9d93b41aa68f20e5495313254a36730d95853885c5d534ad06c11064ed1b078dc3c28cda514be0daa926241a450f21f152368790d42d0f368830e24ac3e2b43478399071b1b44e61a8daa421f539590d8184792241d3e37155384aca99c9318ac3481ca4539065189523ca720683488a387c6e0ec9))
(br 133
(br 96
(k 7 11 0x47cdc2455efb0a92e55e47c144e972434b92daa0a76d251afc1b51e4c66e26f3127298a3df60aa36a3e0a125b4d243288f3cce61e04e98e4a14f310f72536da45ca8c4e5499187b23e4b0f5fa641468f29cf21328f50af44dd1e4d88f3793726e915083ca8c938755c899988791d672917d92528d7e26c8710e2f4854da3e1e9f)
(br 131
(k 8 11 0x43beca115e4e51ec914227d325c90d13eb98a886a7d0a09939a7cb96692317a3d83193efb0c6bf4cda53a5b041a1cbe2465995c45552930a97da1d1e07b41aa4bd09342b24318a145915193394b566995788f0c6434f69922a4ea4d7e6d1374f88d5c99211a27c8f20df69911e2162ac99880f25f4f8af23c2fa7d32fb14723735579514fb26729110e20a5e95c82a1d1e1662fc8ca888a9619ca63632fbed3e4343189f97d329d2e57ea3)
(k 8 13 0x7b1f65f992b349c4e9672d13a5cc8c17a8f2e50d3c8b1a7c8705f4fa65f625a995f90d64c542657e0be997d993310bf988a193323146132a35fcc412d2fafd32b34e85fd0ca32cd7209996a0a12d4c9b57f3110e4c8bd11a999cc8c8794f4197eb30550589e57347878792a436ae4584b936a657f1547c94479225185391f1515e2169eb364846992b38793911e99123518a34ca845391e29d462cc4a89927e6e8f132a748b26631b1439190f0872bc9b3c88f4689d2e57e2a69d2e5f616c6d9bc8e7209b20e6f2327e57becbf05cd0e470f66824a8fa1a6e791325488f264a99ba842e5374c94651c2e6aaa4cfd374784ca3ca398bec1e51e2661e2e49951afe2b11)))
(br 145
(br 131
(k 8 13 0x11b5166a5151a0c9b0a3d530f18a4a65a669394dc96ca552bf1326498a2fc94b24b154abca29454695209d3891b4514131a8d7e4d4b12a55e930d2588a96493913345468c113a629527b28ab15785265ac926a6289946d145494946a744e54546ae61e870971e4c9236724a65a13294b34a0a532d08d3263649e52958469931b1924692f299ace522525414d454d7493cb411e3b973274945f8d88d27464a1446aa65339518b92871b8787d2148b1d442860d253915f98a6448943299a98c4d5f62fe867109d244e2518cd1319a9e459a4532123292650a8d1314cb168a9f)
(br 136
(br 125
(k 6 10 0x2c49f0f28710e21e7212c4f932730e64793a879099a8d03e962995797e1624c9c48bae51e16d213053e9b10e1a52611f21468a34856211e5f28d3ea913e2668a27e36c5)
(k 8 13 0xc549c26537571624989b0e2c549d3e8f0a9315274fa8c2658a54842a7d1a2365c8c53da648d0f25093a5ca7d4e10ab1234588a9147274fa7451ae57f5b0a926d8246c33a6c4f97e8d9888d13e9b2a54206d485066f0b690a7c2848d36a42a90da16d3e90a6d1e27c50aa413ecd2a51e9962cdc1729b378b9878c1264b30f658a0d5e0f221542c108546acd3e2c421c7b5893e2c5522c4a29329f4d9e43c8aea65829095d54c149298a54a843689e1e4f64ec9d9370f9c87b04c9c68b579090f2cc6d66a351e08328cde57276579ec59839892a93dac4264714e90a6084298c718a8f611e3d9e4c12149d908c11ed469309549c38a6d1e214cd1e4a910ac13993a1e43c8eac15ca7d7f43))
(br 96
(k 7 12 0x2fcb90a0a757e710d25ca6c2be42a9272a4af4438de8795e1f57e152832e51e20c8f15ebfa988d91f2111e5fcc4d220aa911ec51059bafcf6991492e68a1c5499080792657f43a4c9c5f9429b2a62a132bf0a1a3cf2872bc92a928d9729b87829e8a990c50ba26a6d320eb3754c860a9f)
(k 8 11 0xb94cafc4797e4f8bf10ac9549371517a2fc5f2f6ee50c5391e5ccae7618b2b06d4796743439370f04e97294afe2a2e52d82859a74a1ae4a189d2e567498788a9bc9f0b3469362cc9b4e89b5cc3c274a94f9152e49d4c92946afd4628287d0c87a342fe2a07923533392874987a6c8a90f23672a947c942648d53921878a932454ac426d629912529d375498aa19ed5e2a6992349ba62b1136469462a48d3693711a38d0e4293041abc9cc3e867b4784d850c5686145429329128df72912e50d9250e1f390e22cd1a4d98a548b326cfb4cc853f1b))))
(br 139
(k 8 12 0x23cb959c3d0508f4b847ac57e82c0c4695226c4993ea98a8833344c94647c56620a194c549eacc9790c4426e2a598992452128d2e25c4f95eb38283793ea72cc8f648b91624cabc5c854c55268f0b959a7df60850af90a64c6234a93dace1f1b166a18b326d3250d3e1664da7e56037a1ea74c8b34fd6c27e4a265065cd0d2b8284e972935f8b918c23e4e572f44c6925ca4c2a50a3889d24e8fa49275ca7df6c1)
(k 8 11 0x4442a48f828a964a1f0721f4310d648629533f20e60a3e0a1828f11a9d20f0d2e61ea320e242c182846c350764c0c50d1b4193608da1ac9389525f8391b41c98a373720e8db2427e6d54c151e304a3242710a383a34485829b5fa4c64a1a83890d4e0a87887c4418b379088ad1e561230d93b043996687c1df63ed071f69083dabcc187d0c13242a452e16331936917d83250a4c98c7b87acc64853a56c12ce0a19246ace1e132132916288546acc5498ac17dd4e369f)))))
(br 102
(br 125
(k 8 13 0x88d2447c643f4bd47ac45f8bd1fa8b40d1e4649b26e5cbf55e9908f2c44093a47a669225ce22bd7225cc7171665c8bd0b94595345ce69957c2c17d3a2351947888cbd0b4643891eb1838b17e878d0c47c0c578d2468b941c7ea3d632313f919070b09597c95a3e46416064450341cbd328709b828b923e3246457a644568a464da8f8d855e6223e4623e2a5b2364651e6d05ccbd362e51b4588846a1446c85c9e8213685a666250446cc573051235053685c55822c4a9c645895e690af8d91747a644a885cc60a4ac98c2c19673178aae5fa9312a4da062a63297d262a71140c4a962af4188311595a2e9312f88a2b030bd264958884acc6322c4368834aa662b5347848c5c4c52a262954cc65e2b7)
(br 131
(k 8 16 0x50cb308d3166e78c0c43d4e11a62cb51140ca120ab11fabd4797e464fd11e18d06b11fa1425f29cc69957c8c78943878b1214bd97a0620c62a9d0f08d95a068f11950de2af14e3c51e1fa9759af42bd065988d47ac646870834e92b18d3f1e2bd538a109578af41f5437886350a655e1ec7ea0d7f0b0b397887d0c10a9757ace3616c2333746839cdd425fd0c508853f51a5face1617e46a14a1142912ae50a229696cfd0d62d9faaf0a17e88507d889421950a7322223d0a874688d26446be58b4528a17e858c850d158a232852324699cb61f522232a110abf7ed8c5391e4d5559486090a633168a10b2d489314e5197ec9e469f09f23e0a7892d46d0b20a78a1f3b2bd0605b538af41c149da370f12d2f5322555ef1a1897a764cc9606b7)
(br 149
(br 91
(k 5 7 0xab847d4dfb1925e5392f4184696c9720d1f050c645423ea6f909b7ca34e62a72d4ed070f)
(br 126
(k 7 12 0x20a8cae50626c3e4b94997ab34b94f2f14e2f50f0f08ba84bd3d891a8448d43192324c9730549a3c524be938b30b95986947a4d1a1cd0f4dc879152ce2f4928ea9a4698c65429f1492648ca853e2848c9a44abe49911e3eae526bf)
(k 8 13 0x43c2ce0a3e61e9f1195e93e1426d49887ac4465627b11949e2a2356611a62d16469f03ca6d274662a1728cc8e0a9392a3c4ec53c8e7e20a8ca0c62a5c4e843c157210598c0ca178a9e5e3c5054651720696a2e97c8c8c9232072f82a1c4de2a78a3225e9b82a4d1e2348aa847c8a18a96c9711a1e48d2854e11a5b24aa14dc8d3e0f72345c91a7d0b5f90b54c8a9f3430a14d8c592c8e1e9908593b0f2f54e5f88f21662a9cbf10f5391ebd3d90f0b982c0c415e2bd43905166971e21728d82a3c54e2a85878c944dae62ebf498bf1425f9e30b1295097f15129509295e8a997331564469234dca6af050b343821646794dc3d3ec1)))
(br 140
(k 8 12 0xb305cbf566931153e522879377e8910af42c3cfd59a7ca986324d434d94320c87d4d4eb70bd55c5e89182c951e2ae8aa868f25e24d1e4bd5e50c914fa6cb1a4ea72fd32284bf127a1a6e18b274796c2bd3659898a654e4c563479b6220f7310c598d742cd7a650b1a849b14242acd3e14e59a149957c6c416221f55eb91421429f20a934d911438992c55e13f372fc5897ab3b189f24c62c449baf64e8f7ec8c256364e89d0bd27d360e69f53850a7d671b42843c87a7e364c57224698a55e29b13f53d319b8a798c50a7e3650c98a55e2a717288afd3221ea720c4aa6253bc56f0b)
(br 129
(k 7 11 0x1368f09ba655e1159bcbc62c8d1747a8422e97b047b4788f2e54e26ca72bc97a468f9b8872bc8f59c142349b4788ba9c46848a9f1797a6d320c146a6ca708f30686995bbc448d174786d13646d5d8211b231824a4f136c5c36c2d32bf)
(k 8 14 0x43e86085318f70f59a7ca1905b3adc4990fa18f10852c4c6234f70f59c5c20a87c6c43d82b9a18c109f608f6a714293132839b89d13a99036cc53260ae57e46c4697f392e5670b13f4395e3144ca0afd2929f9494f89f1c4498f69dbb8b10851a51a9f439059d95f434783788f49d9c7891a0ce9950905244f29f25e878c116285a655e22ab3a2e93478508b9468a12928da2b053f434d8793c48d129b1a8442cf24a54950af43793e3393f0f646c5c9f25e4f87b57cc446cee8611a82a1c43d1a9798c7890f3c4f643c8f46c5c788b1b154246a7eb69953945042a7cbd2c52e7891b3909f4d88f46ca43f4714988f58849a3d1ab959850a0a859a4b91246d3f443c9b3168a7ea7c9b88f3488f2e49d4689b1fb634f8a198b454a488cdcf685a657f23))))))
(br 92
(br 73
(br 126
(k 8 11 0xb311b23414989174c646bf166a994320a32cc64719098afd05858951942fe8a5153b92be647071194c60a6493b17c59d3d2e48c64d351707da490717e63054f93b0fa4e92a46c64c9232236630547925194951828d10591a17312168ba0a7d5fcac25cb348e324c61625e2e4c4a9c6d17a2896a330725e2c49b9185119617314a888d14858afa9cc60a0bf95c5c4ea232312b8bd3ca4c9c17e5791f0ba9cc62afb)
(br 81
(k 7 10 0xa9304c918291a2af14ac4b9234f8f112ac947c1c3793e25449d4f85c551e2548aa0a8ca167d2fbec7890712753d3b18e17153c883bc4c10c6388c11e617153e84951537c9d1903e8f29527292994144f31598c2d3abf)
(k 8 12 0x1070998590b48d2583a744be3292bc448c4e91b0b92b044e89d9292342d2f0c618e169d4c89b56c54609e23ec4c53abf8a88f53e162751525e4be2b4f8c83ad3d5241c48e4a4450b24b0796a744d8e26493b5f84ea3cf3152764c85f95f3b839254550713646cc55af10f12fe4a3c426e76bf8a88d82b04b757083afcfb4e89d60845d0392a0ebf1828abec4f9922b5e21254ec54c116291c1d7f43388415821d5e2ad12f3a8c15fa75360b39295f4ee0e9d09f8395af120e88888a0f239288bd9d3b82b051b4507525c91d153e1f61d46559936af25d3225e831e3073ec8a936839f6af0e241d1a9756846c951503aabc9f8abec3a89f46c158291)))
(br 79
(k 8 11 0x519827ecc4a28c141e4f2324a2d89d2453220a92c2d460bf85c944b90b48d7e9508d26e47057e887c951b0ca48d1b0722e7d8f98d898a641cd1b0791bf68a49448a6451647072a6032d15f30791bf4416564ac85c957e20b23838970de5897df6a393cb48c88d146bf8584e859b051b451827ecc44e98293860a368b079191520a105a99f62afd11e5193a10f4da35821f48d7ed15f711123838839537e9cc489317e8fd26e8b237d885897195fa7d59848bed82af)
(br 67
(k 8 13 0x40c3f5117d887a34f183a332342c0db232465b1a44bd1778c0d1a1a4af1e30310f2bd0353d0cb332c942765a42c59abe324ecaf788af1a4f916681cbc8c931788af7dc2ccb151fa1f6af40c6d78a5441e16107a4c2d2b48cb37e90b23522444af40d830507da0ea311e1dd4643d36ad0fb43d466d8a8a2a1e833ec42d062bc7791a068f0658c87791a06ad22a26c95c2e1e7da8d3a2869ba0f2322efb048d1e9596cadfab1146255054560e1f2a4c55fac9)
(k 8 13 0x3f51a970975898220c9b1366d11a974c89951afc25c929faa18fabf4cabc64a4a4969e444afa1878a0a2fd6264cee560698a96311132af7d92545505182458da18243cbfa19fb2b9d9a446a868c83046d4d91b457dc44a194e5f845d15f6af03b95f254e9432fd194acfb8a88f15f37262bf22afb20a0d28f9dcadfab1919bc13a4abf57e2745693b45d3b150fb8aa4a82bf51e1057ea3c3792aa3649030da5b1e26906d2d88b1b4d26f25e11ea1a632d11b1137a9c4c5fa16d034e92d08b23e4b03368454de7d51afc195165f91e2fd36598a7286bf2cc9b31891a6c3a94e5fd0ca1a46fb37abd330b))))
(br 87
(br 125
(br 152
(k 8 12 0x2c49907e9168197d33230ab85534a644c91eb1918999789b88f58c8dfa871322450a569214a8590852f92a9913ab11a5fa23d1b14548482a460659cbc4ac5d36931224d85f254b326d3226d822328dacc609372553323099132958d9110534cc566f537ea7c8384e92a93478692455a0da2456737048a42b39797c36aa64552178a55321d50510a9f1054566e2ccbe9960858a2a59093479a4167499b82ba3ea6997ec2c4aaa61f43ed243f50a2c499368f21d47978a552612b2f29247848cbcbe46d1545d214ad4e06182488933486d58c5c22f438691778c2c8d91b2b4a12369528832cbd0b3a921515152448a9230d8bd4d06b7)
(k 8 13 0x9f91a165bc1c83a365bc54c11264288ba172d4e5154c894af4936091512b294356e6d10b2f45492e8aa4d5a40d1510397c356e24c9f0be41add3707d97c35832109f428979b497096c6d3e8197d3225e975689bc8c9342c9f8388340c41c6c4990681c356e1179cc342de069b9072960a444993913f19918b724c9f1264f96f418d890a73239bbf4649323f4ad3049b91b4bcbe99918fd11748d92852b4598fd1fa69918524cab397a650e26442b2469042b04ad0d2999184cc0cb33065e9b49864a92fd26c839662cd92c51fa4d92f2929bbf566991497e8854d88562b053e284a49342431b3eaa620f2f8197c2071b45cd250c83c0e5e1d456a9a690751964252652c112315a9a0d6f45))
(br 131
(br 133
(k 7 10 0x5fd0c31892da49130a22324ee830bf499394dd499184996f1b4dc369230d41c9c8a8950c64fa65e22658232431a653a284b10c93da74c10bf4596699132479824edecda20c5ba845b85f29cb34cbc42e88ac3486166999a90ac94887c9374ca844eafdfb31)
(k 8 15 0x36922a9192fd1669f0e64981926358ced06b70a919278a1e7625cc919278aa464b165e0a2cbd1e4a51b48a5c24506c90838da4a25f25a2bc56f031394287d4e9820fa5b43de23e52210693504888833c66a82a4a7b24a82ac552272789ecf90f13db258a32464ce44992d24e36f97e825f694cbc44e8ad12a9978c64214c13c53ec51f2274a14f8a12fc83588a897e4b4cbf66227454858cdc7cca50e6d2527c8834985f4a5374fa4427e364d42fa7e6efd93885304f92c4990993ea7c488f94e8bd6087d2fc832850a0f2bd0b31f4654893a1f5e2991f22f906853066a6317e1264f96297162bf9c86b2cc8313abf13ea17cbf4789f24fb168b23))
(br 134
(k 7 11 0x13ec1a18f149a6c25e9b49cdc1f30f3262ea71921533b54d174983dd0d6e83126132a132497cc53e1f30f3262eb308f08354860afd36931425389148506629ee760c1a1bc4c91155498b379783d9821ede264a0d6f031e26488f2cc7886d8c8b764a0ca79881d4c553bc453966c9a7892a3c0f74b92a644cb057e20cb34544453293b0450d3206497f15b4a64da30460a4c46de299132c948cc66f0b)
(br 140
(k 7 10 0x2a6fd16f1514e5fbe454d377e8a70a7a6bf6364dcbf25ea74c8a72f49356921244fd26e9347c8c24d5a889550855997f531326294d0eea9d460b377e84989f24d672f0ada7d67530932c4997ec8e360bf4a859a654f4f2424889d3c48f2fd2a2a659a654f4313223c969538aa64da48cde1731)
(k 8 13 0x3c50527c1830543e86b729e0833dbc50fa1c5c82896cc62eb3098c6e863066e26e4ca85661667b1329d16645d268f5fc2c829e2548a91e29b08f4dafd26314a113790c144cbc65e18a97414a1932f11820d34323d3258afe2e4dc5666e991823066f051374c86d47afe1611f053c56f030b15498a126609434c91e9b314b62a4da4a539504f9488f97e88b97f3907cc6d0a4785fc2d332d0a1598b32fc9b4990b26cbf4cb0426d2645cb31229b4cbc4828998dbf6624dc50c6c5e9634317ac12b43c9f28f17e284bf59858c5e869917ead8bf7cbf45eb168b23)))))
(br 77
(br 152
(br 79
(k 7 11 0x22250c6d0b0b62930b5090b5f896a448c90b5fbf5f34322a495e24150b7e8914acfb5b90a93092a85e2494c54888da22a1142f94284468a8548491142f14c84abe450b142fcbe997ec8c489fa24af124532264bf091cdd497e89957e36a142acca4a6e8285fc2c9c91194932a4c8e4a11a5fa6491932a16284dd32484f30526e4a646a11214466ea4bec8592191afd0ac1)
(k 8 13 0x3e6463c61612541606f1979bc2065e4b48ba164965f0378a1c17cb32d86d0da6f50a3c4788f1239290a21546578b9213f4a31153f66e8f125909470d3c616bf06f5187e9034eab48685f4ea8d0e08ba171528b05a49e48a887265fa551258b90343a751e26485bf57eb109d3787e983053ec56bc65e1d4851e23f60a7dd24182789fb0591836c54fd859032cc852c6abc1478c565f370571330b4be6e42d2f829174bde220a5b16746896aa367509b4fd91c951e10255cae6d0da919211b6162348527445616919b62e8f13a2ae5b42c4424a8f26646fd11a4e94323d5742b057e9311540cfb9495f25e85c64afbee3645d0b3ec12642c85158c9f72f8688b8a185d3c28c6322e835092681cbde220b2b24b430829e325a1882d26567da4c42c95cbe0a495e27dc0d1eb7))
(k 8 17 0x977dcbc3ee524ac95c64fb8d94f86adc29e365b84ba327dc5d0b236216a12f4fb86ade9e27519286818c182c3481a4660bee5e6f03796e49be63681a1a20642ee6f99587e98281c2e6e46c24e56f98c93726ec18285ecacb740d2e127035345b90b45d271521645d2624282c0d6ec17d8a4a4c1dd03498de43cdc2f503389039ba92fb91a3c236465497ecad4350849bf5f61fb2b0a17ec65f22570511a508a15e92145692fb6091b3f4c123628a997e8bd121b2a84a2d2582fb91a7c4361648d1e44485a46fd588993f43e53ac10c185a464962e8f49915444918f947bf4a288162847a1b2142b053ebf))
(br 79
(k 7 12 0x26e91895a466f5e81bd7a5f50d2317b376488d9fa5f305434dd2350a3c2f9f29198218a42c6c3e51518e36a1adcfd2464298ac150a9c12e5e9435f8d8286e737859394b5350a19abe537042a85f34517a96ca647070a31467723d7a1dc8f1c5372565a2468ac6c4554542c1cfd10d97a0e465fabd1fab98a6a0a4cc6d2951907266472d2f8714dc82a1a1bc859089b9bca194af582fb)
(k 8 14 0x11a5099307103838da60bec83850a4df69710343881a1d92a72dc25f0725efb499034acfb10d95929435f6a31f643676858a2a6e94cd64621afb32607074391b10b82c3450a9c85a7e4365625cc981c1c81bed6e5f042e7e4ba8c40ca12f9192a72da7ade562b4c146c91a16a312e4b4bd2db032fcbc418632f52d1314365f032faddf642d2350d1b21b2f2067e8a12070d31546c92064a495a071b5088da86a120b0386add4e6f206509925e89bc14fb4b4a110b4be0a7dc0c4ae5a9d92b3ed3785b242327ccacfb51a064de46bd3787dcb50312b51a0691923378ad0fd2fa8df6bd1f62f507918f9435079db250e41c0da7ca0f73649735092f2b08ab250537d0c2573b45c8bc64859292ec154242c8aa0e7cd0c7ca2a10a69266335396a0cfb1f28691b95a0e41d2e50c25e432b82841d4d5650b2f7dc0d6e8f)))))))))
(br 125
(br 79
(k 8 13 0x273454850a22a90a14c5a4815eda8598b046089693356e225f5181cd26c10d22489d4a4a6a72f19697a2dc96ce50a8fa8e4ea522a2161a54851a95e214a9d2a622126265469d7e851e8a87a14788e640b148fa22a560c4c265660e3290e28596d0f838918e689a1e2527b99c4494a1f07548a53245ea1a7921e3c932648c9266728521a47aa49c85f3c8838a4c8e725f4ca754631434a14a49539ca042a521414e28f24e486270d13254a7582f50f5515131277ac1c44cc61957afd071839fa934e9070f599c44fd548f52228d08d5292744c7316cea93609292872d0b7a6c548a91598bf48ba464552d446621cc817a8812248a9f6276124e1f44447ace53a548932f5fb232f98209a249f481529bc3e893a266344ad61fa9cd8d138b889a8afd91c7d46b9)
(br 100
(k 6 10 0xfd042ca4738a93916e3dca552f5145454993f5261e24e9fa9312ab7095a63078a9fa254f59cc2d46b9093a0862c8cf622e9d2e6161ec4ce16132b93fa4e0e0de49a742267b91d1413b1549ae5faaf)
(br 135
(k 7 8 0x28cb13345998251a947e9821faaf335662f4a53d5467b078a9546305117a8f10f6b36684e54aa35cc2c549464852927652bc626166a9435ea22e2a71138acc59bc59a25c46b044ed1354a2c42c8acee568ba8d72b7)
(k 8 12 0xb74c4275fa6096f6d0e25b9525b4414e22748f85a4d82a52161c4f65bb347e885a9582216994588b5b81fd0b8a9fa9d14ac149ae452852b053617223672a551851952f5334f626c5990d51bd4cd2f4669821eaa39ca96163344d86950546b91e210351c9d4a7a99a136571368d5cce56e6714a4d87a99a5291ab38b87a972a92bc459fa9b21a2227a99d074e91eb3858f533491a16af2f42a62260a94f61455ca74cd3f45288d22e7f42d72c11ea668609ec4e88f3c5830b5281fe2e7b09da488f4ac2d5e33483a744691585b05733949889a6c41d155caa47a94a5cb0413315445193892a24de21eb0b2a485a4c98a2a9b5cb356e75))))
(br 133
(br 81
(br 92
(k 8 11 0x4ad2522af510545deaa508aa6cfd95915929eabd03f9f4969ae56929eab713a1830345434aa48186596bc460a5a7889d3b9397a9bd4a0d32d444f52730306d868d6a50529a65a88a067d5ba0c3c52a529328297a4e4f12cb152728abd6c64b43eaa498bc43ea1a1dc9998c56261fa78a5a41d4d4462a7d20a6089d7a9be4e9f1e20da998a882bc42546d23e5a1b66315838f5079499022f486274a7a767a9b4df159c84ae929cc55fac9)
(k 8 14 0x274f113a78cac4088529a4cc553a2f5e29f0ae4e5e213998bc56e5ea6c22b0d22a6290b31142fd1660fe40a744e9e28531c1d92af24e98a264e50a4ad3144d8208398a773927242c645490a4c5198ac1c958a94e64a4553998d851e05f20e77392727cc1c4e4f92650731107192aa9d84ca0c9f9888bce53bb0c949592d2f53f134e89cc951324a93a269f13a6093b9c8af8a8899559dc4552415554e6064ed194150a8386883465130d281cac20e6289d0c96896c4d274f8bd2765664e2655989cb65707042a0e564ac41c364e2549d8774b432c0d328ba0e633978a948a98216652cb49684b21eaf91c56721114e52552c3c54a0c60a728aa4a93a7cc947854a7cc94e61a125444be9f25a87a645289f318795e8a988b17c7d2ceb62be87230830ce4f97e624fd53598a52be872d4cce53af5))
(br 77
(k 8 14 0x43443e2a43e42ff10fa1ae4a198a59a1aa903f8db435cb34908bd2c43ca6436ae67217b15879210b95ece4294819b45994b339ca42750b95ec3d3a15e9d264819ea87a94429ea9f54a3c434f643d1e1ec3d61e4fa3cb9548991ec3fae59a0932961b3943c1d45cc3499bd67214a59bd61e8f4ec448a8f2429394acda62e668791978adc17a75578512c4992843d84c9d51eaf7f88f2a42996ecd5c8a12bc98a4c5caf53afd0671ed4a5b90d10a7a94a4c8f18bd0c8ba427b1e2b72223fcb712786a62a5818a52d2997a99e72294789fe5ca4c2e52620b3352a3c7e8a1218933f9ec7fa1a5c90d2e60ab7099415424147fa64b78199e563fcb9276a52dc085a4a65ff251254e4b4d25325bbd61e234a508d338f2a1172335153153311123878cd99bd4265fe78899414ce2633d444b620a8bbd61e434ff90a153ec1)
(br 89
(k 8 13 0x1fe73112732512b4c878d1d524ac3ba649327d3a214419269912188aa54b130a7a0d2547892a3c9327c99a7287a6582222a925a87a644969e2fce53af513e41916479fa20643dea99142fd1193e942819eab7548990f54c9ec3a87d9ca4c2426942a7d82ff10a479825e95118254ccc4295321243154c847a948a87b23c6592a64154a592bfc3fe4af59c83fa1447a744e50a22f3947a950608f2927b4cc945e847832d25ff254cbd61e23c49a141ed0a3d51336a64132ff89bf592af07b528fd498854f83e5395293f073050227c52adc49b05e24645e93f073053a266b71425ebf5fecd)
(br 73
(k 8 14 0x273073f47a898c4dfa3d60e7d24aa18f90ff154793908aa66627f27226663338384acb53920e50df325286478d7152aa92a2a4ccc5fab9092ce5324c49f13398ce41066d9cc951e24e98ce49c9333383a944788ba3dfa1ec4c5230ff153c6869920645c5ce2e8392a3c266853181b5329998c7f3ac1c45d1ea19728384298c23c654c93a7598bf67213a78a648513242d4c2e626fd64abc0b63fa75720f54091e7885b1fd7275578b90c6991e2495f21fd7275266909654a22aa110a2847d3abfc4553ab92724c521918b90b93f8f936cee82789313c478d64b982a965613af50ea1d53ab910aa54fb045b8b9172c12ddea50cfd2325cade5629c579ec8892b60857ae5fb431314cadd060a199b043fcb999adc4c4c15cbf53ecd)
(k 5 11 0xaf256b13245c95e6688f14c57d0c8319dfe3365664a649c9522655e66c445c8494995ccad9ab7)))))
(br 129
(br 91
(k 8 12 0x669fe8b0973062e9b24a2e50d173151724954af15199a29486a22296522964a69235824950d3d5533b098a1a43572235eaa39d886a4a8aaa446bd454ae5164ecf924e7aa2e23676a32767c8ff4351ac14dce4a0a0a52894a0aa9305721f244e83292830566915434a29155ccb42a451b061a90d045299a5cc1676505214145360acd1364989b99849d0642c17fcac0f14551f4aae5461214350545516ff11545bd552c9)
(k 8 15 0x444c128a334f536c1c0db2547833a95829b060be4a9529363d441e76a508d7aa6e721526289b31662a595a8c4d8991434db041f33b92a72a3419931724a4ee0e11b3b2869b6083f8b93051b4b1254347c9630793828d725794a7f14a305ea71a18c12e4f546cec4788f4e94360a6e72099529729d3342aeb9173274ec1ca30e24d91ac113723958b93d42744289d45572a32be770764a4c458bd4d8af2cc8b11a7ca6cea274a93342953a54c8656274a9276a5276b14187c91a8b26c166692955266cad3211f2b0f95291a314f92349089099cc6a595a6c46905495211412360b4395a4d82ff))
(br 89
(br 137
(k 8 14 0x485153f47e94208546ca51152b343a93251e52a915ec119230502454c12a4c994a8c3f6562a452b34c13c47ecacf71703e4993ea75fa29678c5d823f5929315278906958549ee1e2f4990af4c9ec5e8f72b1325492ec97e81d4f70f0f72b60bfc41cfd20e1f5fb2b4e8629ec314f707112282894650afd6688ca14f13f478b148b90a5ecad463f4c545c314fd55d9b2b10a6683fe8278a158a7b18a468ff45c9911a50ca4f142a6d829f0d222a7ecad127c99226d2b608529a498a82893e59a214528da42c541ee964db048a888d1d2b52823697477aaa44588d4d899a6d3e26e1e08d42d5c32af656cd948851124c9931525643d36c12964a61e64a56a986839cac4d8f70f0c9458a195aa487916232bd95b35fe2a45e8612250a54a9442844a154acd19a8b10a87a6de2b7)
(br 149
(k 8 12 0x16e2fa3e27c41add0aa31fa45d829b0509ce0e41cfd5e87b1fabd8b88bb04fd4990521e78a8b1711a4958b0711a62915415174db04478a139bf53e2a646a82891a45ebe420b595046917af9a290f4545ec66a68f23e21e8d2a6920c3255eca56ecd026d265ea3d3a2855224cbd6690f29b2147ca12322f61ecd5b8a124c4787ca3ce6bd272a487d496328510a0f685284faa909f509193e57acd7e890a7c18d3e3dc3c4f89a554f13f6931f046a14f62148d4f85f0e7255ba84aa9e27e8f13f64a868850d28d82a4d82ff)
(k 8 13 0x264bd3244da4c09987c953641d8a27299325fa7b13a4e4c13f41ed4a8320ec957849ce44150a9f4dcc444420d5e36c1cfd20f0f20e7eaf4f620d263f4142fd399ec23285888509cdfa215829b4fb3449864a8c4e94660a7eb6458c119a8d19a60b1488a72326c232652a93d82153ec113e133452761e51c449c93e2647b27e1f254dbd4192a93d89f1530f4d90f325160f6852742b67b87992a94c8bd2343e55e9911f3e99a0c99b90f92a655e7b13a54a6c5e906878af47d928b7e892c3c398733d8734da7d82ff)))
(br 81
(k 8 13 0xf19dc5c919e248c3164af15297a7b24c8697226de2b71725297a18b253f62e498609528aca4a6c34b9464988a6cc5732d5bcac9d91f948a1434c550d0712b2bc94fd4c8fd5e8f12e53511695d4c50d1c22e8e22ea69926a22e8e1ec5ca2ea6bd2d628657291154a60e4848aa2e873b5bc3c5c846ced268b8b97e90d4a40f3153c52ab95bb243c4b998878a94b98f8812e4f1274fa23e4297af162929274a52e43c54a5cc7c54c348692d495e2c51fa7db58a6a525e9f42253a1947d5eae5164b4bd12a2dd265eae44297b0d22ea697ac517a498a93c4f61e2932f4962648a95278ca478af60e2748ca5ab97e9f6569f)
(k 8 13 0x8b45c45a2e750573191618a5098c8b7fc3c338f72b13316d0f66a7c334f60b6cd4fc44264bd5145e9322f499a2b34b94f89f05ebe49966d1449a744fae64627c9d13eb98b89f17b0f4ac5ea740c5a6a2a854f8574caa5fefd07b8b87c98c31a644c84a6827ca948d31bfe1e13b55d0a295427b2ae939588122e4c9e444a8486a228f9428d088a3f2933a943d8e640b145c5fe242ff434f18b846bfcf14c94123ef1131338f6a194a153ec11294ee1e169a0a24994645ebe49992b36a1e3d4e72922a4b9f243e3e27d2b98ae487bc59a3c44a4d27c91a509292853ba0cac5c8e62e5fa1e48510b29a08c52948578a7c1eb414d5fea385cd1d329d91f2848594c3d82b7))))))))
(br 97
(br 127
(br 96
(br 130
(br 148
(k 8 14 0x27c4fa849b94e939fc2dca750c3c41c4be6e2a52783a7c43e6e90adc42a9d42bb20e20ea991915a19334dd4b1de267dabc2ee46a191b2468da87014d8f111e35a7e9accc5691227ce22be8617d255087147c6e0e2ec359762ad4b8d8579ae1f6789d5c494538971cd661275d38d540ee599cc5b95e5999a89a2c044d4e6ad07f5b94e5152f2b11a04d29cea124ca3494b1275b1176738d164ea19459aa7e371f0bb17633a6e6e2831f9389baa55e2cc9b2270f1532b11e4daed2e544acaa2a949d4e47c8f8a51d48d9bd544d94b89c3c4b8b323c9b46cac1368d86aed6f03)
(br 92
(k 6 10 0x234919258985d95b317e850de32520e7dd06362b4758ad5c56933988959334f95b418d8a5a35fb1f052d061ef508d4dec249cb70bb46bf66243c9124e19d0f46a3c2450f2ed1a9712b87ade8303)
(br 84
(k 7 11 0x44d2b14a4acbb348a116653c3cbba8c94569667d8fb29d76434a7c9453cde1e1664d88d2fa5c7d88d5995950adc8d842a84b793a9e57211427d9271f71b2371f14b25b88a147c1668d4b94f039586b26c4b96eb3092a2492a1606a7879073ec9b10aa75d8a72368795e1bd4e6956d0446c29c9ba18b326e67519290f9a88d11a390933791a236b3236774b9a64301)
(br 68
(k 7 11 0x81a2b413c4498cf210af8a85b2bc7f8d9277891b2be429f12b4de4224f0322695a86f5a0c3c81a422831b11b92a26f14f82669b2de9f2512553d0c40cf5a0c4e1e4cc49cb726cb399c854580da40e62452e3fcad574063681925203458785ba4f1f167373ec57d2e5385391f259388d4cc6d5bcac92a6e29e570f2362acb3998fb57c064359)
(k 8 14 0x1135da6cad22646d0392a3e7aa9c29d1f44e073123e7d94f2109b50e368793390c0441e4e2ab1b40e3e14f1b41e5644d1f07a9430747cbe8994f1b9a81fe969984daeeae2de067ec4e624acfd0af47e831b1362844fa154f0f1768788d488bb98c0e4a2073711e46d3e56a031f0974d892a3e4e49d4e2856f2b3ee4223e8190a43d0346d22971251357a2cd1f4689b2cd0a9f07ea4e6548abc3366a1dd360fb44d075da7d1aa112747976578fe2bc93a3e1e47d0744dfaad11b47d0324e8d92781b35220f3271ccbb568939c446d27959fc2ee068da1e9b42a9cd359)))))
(br 102
(br 125
(k 7 11 0x47c52912af0f924f494e54a14993a4d1f11e44abceb1d24e43d5203f9dd4a4e91f48cddf22248f15eb315e7723e4997e720ea972dc1de6e8f9fc0eb574b97687877224ff27a4c542aca19388f224a15796e149a6adc535129c83aa24a69a6932715e8e87755aa52f21)
(br 120
(k 7 10 0x21e8da5c9a85ecd61e8ea3c40e3a2866aa702da1450bf66a46e53070a152835942a5286468b35bd1653130af2f6722245791b450ee47a96530121e5d95613e5da1e632ae922bc5798cab9c82ed1a5b90f1771b9ad5c4f97619e1f4908d214895bc0e5325)
(k 8 11 0x1032ee528f11f2bc57aed1e4047ed551f53880a57211f2fd1ea80c6d6697152a484faa6524545ec8427d53299ba845995e23eb34b846c943d5f27124f0147850a3c81a454e2bc8f11b8fa5c286568fc9c928549d49f8f8a91531d11b46a7e267711f5294224f1f48a9e822aea91428fa3457899aa4ef1511f0303faf4a140d1e2066717a7f5384e4ea4fc7c5940cef279baac2ac2b976a14b833a7cb7358ab157031574312e5b94a25d7a3d4bd5585dd252950cad1e2dc89a360c7331fe5697599131275ecac3d4c640c9abd4ea5e9e44787f4e922ab1254acc65585ea24a990889a5663a48a994a854f0f)))
(br 137
(br 120
(k 8 12 0x819ac80a568d87799a074d9490309b94d5e3aa51f21d54229475578799887f25c50aec2de96af28683d245b92e296429ad5e2349b5dd5e53451762ed2e1127f1f2fd43d5e4dc3fca57a067879769f0b317a55cc53e7f059a153e498754a512af2529888797779177313ca5eae29641cb79f95794a669f09799d1c55e627d8791a54225cfabb26694c3e931512e1e47b2357643c7f14221566970b99888d50aeeae4ac4fa2c4bccc5986950c3c50aee921370f1765089359a5caf92e2357687ade061dca116e890eea50f2ad0fe87a155f25)
(k 8 13 0x3396f33136970b72a4f645a16af20e16e5f13e9babaec529ea2ecb726e2b030a75d8a7242abaa55e26d2e2ec5dabc474bb28890aa4f93a97a977ec8c25e3e15277578a113e5c89f2b4ee79077579772312e7a82a4eb47152528fb1d2b4ef418a84b97654a7c2353ea10eeaf0a75d92e1527757c8dfa1dc8f97697067a09faa781aac55cf24dcb70a92263b575785b92e4c4ff575d82a55e771ea578931ea9b5dadc578753d63a475153d4f2978dbec2ed425e87910aa12b8792ad5706baba84284ea55bd4ce13e5594259d1c3f953375792913e4d9e481a3426e665d9213d4af12942aecd6a15b8f540c496065e885358bda19e42dc16ceaa944835ca44a4f635add0aa15385d97cbd1474d9ea5ec347abec55d493a88ea93573facc3e8ea94875a48aea108d976539d4bd509217d9e52f0f))
(br 144
(k 8 12 0xbb7a8778a95992c0c40cbb479372567e92b54a9d420f5ada02b34ac4d8959d54e5e9e52f231ea80a56144a11e54e29c8da07253d425ca7819eb2b11a11f0346cee5392593c7e822a42a6667949c23d1a0ee53c964f039baac2072540446d2eb30f5b492e50925236f53ca9e9e29c5d9564d925539e66e57cbd0bd5251f2708f17635add422de068d95c3c4ba4e9b8504eb498e9490a1a4d5d760f33725cb79c8bd3d44b97d010b75d8fe2acbd0bb54bd4f3370794b8b74a4ab3f82bca147c9cb7858972dc2f4f28f5dd261e404809e45bc7ca503aaa4794b84c576a15bbd636fb)
(k 8 13 0x1427891d2b48da7d01559dc788854b90f3c51f5b88f9ea9755a6c8da623d45b92e758e8972dc7715793d244b93e27c8e4d8bd3bcdc5b84f92f395497c4bae62afb23a40636284a1aacf58a91f7e945454fd405e23d47ac061ea7125456064ac57c061e1eb1d43df6272a4a025ca3c8d976858b6a70ee5d2568391d7d9ade22a499a6cfd0a992a92524fd2a54e24a86a2b039ba8480bec2be028da2af1a6881a842de92fb20e43e560b7a4c3df681bc65214ea49039ba844aca73cc3cfb1f63b9362730b454d63cbc57b2f)))))
(br 126
(br 87
(br 137
(k 8 14 0x5f96697176930811e491d5d3e6b0f14660e568c95ba2c97a86116c92b483a7eae22c4ba7e8e29c24c85538853585ba2c2ba5cfaa910f3597e5990f2ecc953a740bba69ed0a1ecbb4b916a113a498c92cd164f8829ecbb22e46ad1ada41753148d4d12f053d907192b7458b320e838d9572dc835dd4c19c4727e8e2cd2e3250f0f987a7e835b89fb250f51d4f3d216558ab1218dc645092242d1b42bc68e24495091508f148d527512e5bd7c54aae3a1675f20c489164fbc459c14414f68591723568ab117050b7459421ed2275116ad20a4b922358a12461645a159277)
(br 131
(k 8 11 0x52458ce42ae4ac9157411922a4c92acbb1925dc94649571fa4c145ce4e5892f4953349c938cf555f91d293252b297ce455d059226a9fcbc41a925f99b2778c2c2a562649e225c6f2631f05d55ac4cd8c83c9533527f190834997653d060b1b0bb282f92a455ce52a24ac94744e90a4ace4479064a917675f8bb3245da0ca72729514d8c90b2eca725672bd978f94644096254840a3d2b39669310a7a1c660b23)
(k 8 12 0x43d59217490b155ce43db248d84b9d5929190f4143260a7ba1a9c6491b4b8649deae4bc324a953c8c53c6eceb321e4cc59cf723b595523b230c993c0eb628e7543cc91f21b4f993a3c4799e16bf157ad9660671deae10a8b93d6d7e27e7b2ed4e12723246559067b050b34f64ba86a709120c97ad93d53ace3719079a49f2254ea256720752ae7af912e11e974a94f399182ad2b570f925d2a25d4f1b8c89705fa5e0685d244793a4b84bc84bf3195f11647afc972724bc8cea1dc47a5d572523646d033aa9d922b4a4b2411e9764aac4a8c953c6e0b1f)))
(br 93
(k 8 13 0x4b9d44baf44b94d12ebd8dc6491a3646e3220b2317b4f81a9c49c918b1335f26747931142f95b88d93b3119af90f1172ab416063e57a3e542670c9234a191aa54e3145e9033ea54558f94657ab10bd7c8a6a8632cd12746e325c8a121593054bcac5e850a464c523829575733833833a85074f0f63391c628b10349f60a3e4c93aa84ce08b5098b2313a62a7d0a5f4b8548a92349f33a84bd13a20b2b33855d05058d94d2f50597c0d4e25d0f4143e98ac9296ab9e2164a982a4c4b87d64c0c1f4be3d906144a592e75414cea15bc4c2348da5e32648972674982855e271909f89bc49594910a46d5d3f05498c92468dc640c331515622744f99c8b89be4267059a90542d25424d43352f39085a4c144f92e0cd9cc8c9ac6d1ef113119a58ce6468dc657b07)
(br 102
(k 8 13 0xb1149117195ea844ad1f369f21fc8ca3e8b3b8464eabd8388ca8446e0e95af4ceab03e5161dd033ca555640d0f23a8b1034ad1e4599d4219c59a0e24a773d90333a2d52bf028626678a825632bd7c96610a8f97b1b055a0b49508a111e855ea2e0e9f1132cd224156243d2a10f599070512a07559c0c8a9671f45afd52b7149465073e6560f244d2b524cea111e4a885cfcf9256b342af61e3e48cc7e360ea48c7c505494fe1e48c944168229a792a45091a67a49f32b81a9c45854a2d664160e2aa82a2e3e4e453c642733345c1c45c7e4614d509ec5ea3eab11f2863a4fa2e2605724d3f1341c839f22848f10ab38caf48cc7e360fa14ea962966932322cd4da4a8499a969ca324152752d16466371f14e3e5195991e16253a3ca133af65697)
(br 84
(br 143
(k 7 11 0x5ba0f2703dc1523538c92fd6e246a74ec0c4160e0ea44d2564d5d2724f075f905324173053e90a41cb33a92abf5ba2c82897a574d048a9d673d8cc6c4d95623282a4675459234653a27a4ac66361d4c90ea4ace43a92b2304acf52b8dc648ca421f593053d92b1053e92a8b46d6e97)
(br 129
(k 7 12 0x43d233a91b4fe0aa710a4589192e675098abf09d46d2e5390517e755bacc116b35b878a1e59a46755342ce82a4c154e0ea282a499e0abf24a2dd7e4a8bf29e0aa10ce4854e5fb1497a361d56eb34bcac2668b3384bcb61ed15339d427e59d06565054997c154e1fc879427b22c878850bb051d516b35b882c6c7b1422fd8a6723646c8b5b80d2a3d34ea4aa84c53d8539d41d6667d2d2c53391d2f13)
(k 8 12 0x62a5cf124f192262dc62a5e570501fc973ac4de2314b325e3218a56c4d0782925232b30b33250f5bc4c82c1c878a19672544d0745afd0b57256898a745507938bf17e4cd572de27151e24ce0a5fc1c20c78a0b335bacd1644c4154f3f1164154eb3878266673ac4c5bacc3d92b33b152f4911b1ed4e2cd6e29c99afd1916f2b20b0746ce641c44d6e2268548d7e4154f0f0930be9f89c6cce20b071230fb153390b09fa4cce0ebf458792fc3aa54898bf3149595d3464a5705082c86568dadc15e0a1b58a2fd0727e90c4c52e262fc82c8657493a99d2ea1)))
(k 8 14 0x12726cb344c89c1c599721732741d2650925818b949d2b41d7a8f11b3ca261cc104651b459958c667508939fc95a270f1312e4f2675e8aa9e52125f25085ac8ce5cc4e06a70b9839071432b0454cebd5ca2e4e23c85256bd87833cc4599f32581afc81a3653a9e8ca0e16653973032f6562e47d16e4acc942acc5395649a06c50eaa112b59af62617a6912b469033eae44890ac98291b40d1923624282d6e06a70a12f51655a468dc1c5c90a52542136b917262a7a90a0a49a9e0629cc52148f41462c857b2b09d5c97a3e98a24ca72f543133c8a1275271165c87922d4244c9b4eccc5093a4bd1647497a66c922e27031034e88f23234a157a19c3a90a9d50cad7e97)))))
(br 102
(br 91
(br 130
(k 7 10 0x13e3d52e59206792568795e4ac7f1eb1b2bd3e890b34984bc6e3e1e6069110f4569246c791c45da163229225e432b25646d4f0f24a526430144ac449c25e3f1b2be3215e4910348c944885fd5d032ca16520bf87aae8523645c7c4697f0310f929f63ed06af44a9423e7d4b8af49d1b4187729c8da068d206bf2e92723e7ac6d0343ce22369f237011ea81cae9a49c57c3c43d6703103599018fc6e4aa9)
(br 148
(k 6 8 0x115059a5eaf1b2ae46d6613f13578a727eb381c3c236b315e42c4eae2248990aa5a96922cc49c4e06f120640cce24e9992b81aa516bf)
(k 8 13 0x283154845792b8f90b19059c3eb28cc941f715498fb57846c6dea3ec4bc6c8b0fe4b9172b8fce44884babd2a1670f3ec45afc8fa5d5246c4bc64bf10af10ce8dbed4a236f52bc59a5c8994e7921e81afcfb11b4295f1910348933113254e54af1b898c909218981671b46c85ea2be022671520f2743d035f91d43c80c6c15e891ea8faa6372111250552a4c55f624489295e22949fa2a9389726a25e3f578da1f7510f46d3e4891b11b9ec3d4a858c854bec295157dd5c839f6af12e12a8b5f89746caf7dc7c4551b7d84fd1aa987bd6727504ae433f49e922ed2b126484918fc6d2e4e50124447e36a511b4544e4a3214a82cce54aaf7d9150a945ccc958a945c9c90c0d7e27c2ceae81a4422681a3669929019c8aba1427cd2af8ca95e34d)))
(br 131
(k 8 14 0x2866682aa50b3ec1f6bbab83daed23191f22a49290a7aa3652234bd1522cca911eab29d1af59c8559554b95f350a97a95f397d846d64a915e1515da84a97a8c52351e2845d8f553a350b29829434fc16d3e23c97285773526a9291e2ed0a0ae219768f10a975e95d2145392f354e63e918cc6c2031b3ed2b1f73922e3e2567da5c4aa2c368cebb5093912246e024965646672972322fc80c8d199ca2c1248cce4aabb5e8fb139919397d9b42fcab9c8bf2ad058097733578fb0a95f87dd25191f7394bc7c458ab465765f8bb53af4e21f6f908d91ca45dc1446cb616e7216d762727da5c4faed231942c9c4589724e9ca5212f578ca94a742849cbba4c948d8c53d85dd5cce3150b2924e27e36237355dc654211e42c9d2923694cd425eae4d4a54893542c657a1294d5254e4d64d539859775712562d155ef1)
(br 71
(k 8 14 0xaf49c2bd570f20a5792690a2a87a4eada6ebb0f13b8ab47cbf4b90522c62aecab9b878a0a8b2ec29672a4aae4f331193c67e12f059985e8bd4bc664e3d4bd0cea514f2314e2f4cf3f87cac4ad375591d43c5599c91aed1a2445666ebb08995a6e6762895a264f030a72429778a1e829051f2ab81848a430543c0e30f5ece43c48d59819d4e8d81ca64a18aaf1e28290593af60211aa750c236421568d9c83ccd5f30f1014485d92e53a3653057a893a2c972bcac89727c919492724e9780c163e1f29c9129717a5642ae6af9ab8f54b9c447d2e8d1129c8a0c7df3277d842c843c48625cae25d7629c29cd2a509234a5e4214ea53e453ace1ebd15e1ccaf528754e49cc052e14255a2c2b98a9748c7c2ae86274a1215f625c3395efb2b833c05261cc9f1662cd2e911664bc063e3e53f5dd5e331b)
(k 7 10 0x1271dc62a3e106c57d9663c42cd3990c64fb3babc232c58992b2343d6527cb1449c65662f5054e4b0be418d7a51d0f2eeaf197d92926b394144e49f908b348c663e971ea8fa4e3c487c14e24e48fca51a12b78a1f29628c51394b89748c7e32a7))))
(br 120
(br 91
(br 87
(k 7 10 0x10f41480c2c1067985cdc24545a6a524fd3582c1c44880c6c4294b19454568834294b21a6852d4a429ae5225d01083406427705364289296929f3abec489252451225c35a2542244a686b92a258a1dca110f52cd68914da5a0d4a1e46b24c284a5a5a0c2ea455a284fb122c9085b269687a0ca5992879ad0b13)
(k 8 13 0x7920f0518abf13645c4c59a271b17efb2367da4c44cbf226494f29b998a69e5f62ccfb11d49c4e36a10289e53612264c15662147922d7e116bf266472243ac744288d5983c90a9b62b26270329a297138288d9dc6b2fc495138dacc1158d9d526fbab8bf41d13064cfcfe4fe1e21f132fd17431921925690a8b99a1eb321efba489713352e26859f70f09325e271b508a12fc43d1b8297eb3092a0a7b25d4222d1b59c4e06a9122549154150726262c4cfb5684151aa70f29b1525689b62c4e061ec83a3436a0c9b92f7d836a0c8d1d6266709b1ee2681c6c484ba31a0a4ccacc146356844eae48c6434d244869b593a9e542bb))
(br 131
(k 8 12 0xa912b428854eafc24c92a14a782c6c8290a5097a478a917a42953335fa2c959f6998855e8c5284315427918a7111b8c8b362a162614a62a849398abd0c52a526509ec31499cac4fc6d267113e2f65664a160a214fb11626aa13d8c542ccd7e9715a2751e1d5054f9151528aa334d4a44b93f1309723d8a0da8f46c154226a7da0a8f5eaec1d4c55088917e751767d549132fd3a0bb8dc145d8935690b13ab82a60b2324694a4a4288b2ed5a2b5012ed8b13a285e9ac62a6abb3ec1762b0b24a8c98a495235686b22b0b18a8cc6d0b130c5899255054314f358dc1522af)
(br 86
(k 8 12 0x7d9668525282a4ca12f44292646d4214337237133ee2aa926687a4e4290f509258193755c932569ba4aa140c49942fb22b27908fb0f93ed7b4720a1e4458f3055088c9e57b375da3c2744bc82d0d530fa497a24f2524a314f6a981945315050a91f27962c942349162c4c3caf576a71223c87923721928abc8d0b20292a0b1b5992540482acc1ecf282a9e864148b2ec5dc0c144f30b9b91b064c843d9e6035712213a49944a5418a580c9c908511ecf3377d8b3052a0c6bb399c20ccf370559092222cfe8588b245527712650eca0d69191a9e26af)
(k 8 12 0xbd0b316717cce3bc4cfbabaa4958a13144d98a64c0e267d92b3ec4fc4d7a1a4bd3241a4b2489922f53f134156697105929672cc7720df651c970c6548fe7789abc8290f3c875245052567981a9c4057a406ae818fb2ae5ec645eab617a977dcd4809f68ca9425eb6538bd2be0295b164229cab284851f6af10a62c0ca185ca5e562e4717daf4f22b69fa9a9740c27a975e95f01829052fc598a4c154a2957e8512b8292b46d4e137335fa841931b9097e46d2650a744853a0ce4ea6c46ccec50829a4da8d50aec338ab3c8a52e60a314528a13aa6d7e20a8d0ce0ce754da84284cec55d9274845c90f4dafd3b0327a8290f628486b727176c5818c948432687058dabe4a8f))))
(br 93
(br 138
(k 8 14 0x13129c25cfa14ea950c4c4f8b12552efb23249c10b578cc15f64649b064a32a190962670a19ba4e4a8f137899f62420f29b99a1642e073720a4de42fb47887a0aaf0f2bd10554c0d4ead08dc647a90ac9a781e4953ac2c28479478a1324794dc0e6e1447d2a479157989573ec641f5313cc144c52a26c9f42b241f4da27c4f94e35cfd0a534f2214819b4af1e6fe0428f29bafc0c25cea9fb481ec83429443c93754a320d685649d6a6a1898578933ca54548f22a4511e52a58cdc508c91374a9a50a4893749cf34d131ab9397ac6df6b70c98588caf42a666ab58935192a4adca908f2164e999299f8a19ac6e0a0ad216ae215231905b4faa45260a2159227d3f50ade261b410a9f9388513ea99fc15f707)
(k 8 12 0x7da4ef92bc368f5405134ae467ca9c9ca429b94f4d895538c5898bd2c4957da5c1f6af48a422bcf512e919f2bd4e853a467c8a7c852ebd1f75727229c95a5e42f58da3c2bcbd538828795e95ea7918a72f4af7cab4494f29c8a1236f5226af9095211e484a950836aa5eb2b1427a8a1152f536a9c1d64229d051066d54c4e7e10d4acfb42ce5f2b7136285055388789d245560a4cacf32182a9d5a2569bc8455ce482c6caca46879231e4b1a290f2ae724c417a559e66e82a5e43254781e64305272284829e643371054ba1e193391312c4929e52f219ba6c909293e61e24490a55921426d244790952469aa982a9c64a0a1427b1925097d5205f4ba9ac990c4d6f03))
(k 8 15 0x2ac56d1655c9c90b14485424dd5626f3943d7e64c2c3250559893c14c98fa271b0c51e60a42c90b154244ca727592ad14264848c144de424b922c98f90543c4b83ea2d1b48b2626b705268aa8a4287993055397e43cc94143bc8c9bc5432435a84eeb321e0afa2a2b2f2431b8289523592a756890cacad4753943c4fc975352195a1e56c142552ec920a1162968b4ac5421b1545c4d9277090cac8d828952359221492a9a43d0a7329a47d378a96d42a7039cac8b8784891a22a7545974b16490f3248792564a2c90cac4959295c6e0ab312b3991f2b6a6cad2e53447e72869d4428ba484add15693aa244a8fa1930d2731f3ac543250a4692f4dd2b0b639ccceab345afd6ea9))))))
(br 135
(br 96
(br 91
(k 8 11 0x14283214418ca5ca34978a590a3c44e2a28dea4b4f5668a310647b346b52844bd4a1216be6319a284973c8cd4480ecd6a924235947398690d09b81c9d15475e21ac22606790894b9395290357b351e25ca306ba2a3435946a55ccec3c457a3c81ce6022e4a4a4f131494e52e47b362a505594e45c91f0313e1e51f498e91f3d44f94a579428f909d452a2a0d29726ca10ca8d142752149e2e442a6c3a90aa125631a942bc7f5291f3aa7cd645432a342e6564fa954729)
(br 75
(k 8 13 0x1525ca34bd252651fa47d527509f94a1a850f9526af1512d4bea254bd43f8ae5d9494a6a20eaab9389d23e7554c843f4b92a67609ccee42452228d558a10fe939fa80a3c9d9ea833a9213f57a790d2409451763fc56523f4a93d55647c449951a1fc9d91140e529b11e205363e86940ce3275288f1f4fd0fa40a6d7aa313b9c8f24adf212da3a7628ef53aa747aa3e3faad52292bd09b5eaac8ea5e20e41cee57452773723af19383cd64a90818a8a93ad25facd)
(k 8 11 0xd667142558f2bb11a388bd2ee921c4fd5ca8c5265a9c9114688ad253993850d25facd1135d83caf5461495ecbc5597b2d29288ca4ce2ec6725a7a9fc5d8fe1567f42cce5d05dbd4ea2ec675590b5e9e66e47c528ea5da843aa52850f25d8528f28f51af64e0b66b2ec5ca227a9298f838a3d7aa383a7c2acfe2acf185819522b31569f0f266c2c4493ea99b8835243c5293599aa98384053747c0c448a5202753590b41a7e4eaf)))
(br 87
(k 8 13 0xbb26e7f17a94a6e2ec94b152e8507f42e7e203394384f901255f33993a8c2ec47a0d012550e21442aeca9276a9a3694b152e23e5daa47c90659b145e90e47c2e6f11097c0c819673b2f44aca66e27281a944e9223c9464abe64e26e8993e81c543c53b1fcc542e72f91e2b343ab44f84aaa4c5819192a462a32958f91910ead0c55e8329ad0e2b29594a14629525691f2f5dc1c78a3e1132565315252f95d84188935bc44a8a31126b78ca53e1019ca4414b373f89bce63e89222224378cb3994a544391c142588f266d4e6e2960247c5d0ca3cce52a8f81adc53d5317a47cbd7654d3b8f94944c4b51f36a1c88a76979f84fcd48c93ba4a731f49e2a4ec952c20959cc76a678e0c93a3a9a8f197aec9c93b54e931f838979d4bd42d0725ca287f78a1d66fd)
(br 93
(br 75
(k 7 12 0x5c8f21eb354a92d2759a12b2d3d563070f54a879588d25091125e9693afd5ea3c978f91eb159c9fa2532f233111eb399f88f1f2ab123291fa4aae65a12a62c44bd19af58d92f1c511206235eb393ca8c46d2a284f2284ea3c50e284969039ca229594adc4e99a0c583a233743483a750e09b316427ca331b1499a98a8cc1c8c98b112924b51b8cbf57a26ca4a2638a8c3491b444acc1d3e9ca565285)
(k 8 13 0xfd17a9391143a8c9392d2f63621e22f91522888612a8f3c4f223d299693946c6321a78a1d297cadc4292a254a112a50cad061ea25607514b50e4d5290bda3cb45097b2f26aaf83ecd496bd5621e47ace4f94459a2f65e46c42d44b5cb6b32b25e256b22147aac496a32cd17a518cd4b563594bce23346928443a1496bd51b3f0a11e485ac91d4b59a49d1d0fda3cb562284b10799ca1a8597c0d1e2749512a851523c93a2f4792766a17a8f4292f9b8889ea8f5c85097b350bdaca152a3512d5493a408bd2751e0f23d53a7ecd52a2f4949ea950f32f12d31a327e953594297d3f07))
(br 102
(k 8 14 0x9d0a1589114e52d2344b68e8fc654a73142558f910b494e49c8e242c654a671f29ca32232bd388bda492aa32722b8ce23c96a32a309b23d7a51d566709d2c8a12a49d33a1e222ac8723c43a8455a545e867558a90cea143cfc28433aa50eb37e82349539aac5489a90a675093a870a517a9d3892a8f089274e251ccea383afc9f855cb53f9c87cbd51f2f44657a858d89392d47e6b4923a629491624ed8459962559c4859abe4428ab314a97ace42168e12a8f2144eea6718fc660e3e47910720c714eaa40959d91f4e95775a984a94a578dc64236722a65a0e24aaad1b518594ed0ac588862a841cd5679111276853f87317a8f0e6ab8fcfc889114d63e5ec6dfa970969fd4a2cc59cb52e11285046676a53f8894646910a634bcb4a9a067947881a4442a06a57889b20c44939838f54b51f7c98c25e3e7a9d636b7)
(br 120
(k 8 12 0x46cfd41c10b1526b3f438c526a6b224438d68583afc4390685903448673591b3fadc5e8a541c26ab97eaf53e147475354397a42c542e51e2f4e25244f9c50b075fa743c8a54e8ae40cbd3387c94abd4f89f14b035b93b2764a68e8502fe573b4290d4a6064d51929e5f93f295e9c4949352ea42ca68f4914a8a8bd9aae60ea30c5296ea1e462d45462f6362fc3e94a62a8c8ad841557e4a6067183852adca39c85465eb728e3c946232715257f0708344d7b1b428a9097ae6728ec0c850792fcea227474387927676a124e51e329aaf5fa97)
(k 8 13 0xad10f1114747d0e51c1c4fd1f0f59fa2b479c8a33147f888a32a2a2a5a712531f83a5c1252e8f8fe10e9716652a2a6725b1f11f96a2a7f5cadc2f5275f96e17a690ce4f9e42ad3b9a9355e9354aae41e51946d7a31448a55564d432a6abd0fe4fa55733f4b82b592525133cd144899225cf2ab17e44d0e93a7413f498fa0610e79888a4cad3549d7ab98a842ce51919221672216327113e34a728ca542ad425e8bf17a9f4e89d64d2428b1d4d63e8189723e76455354657ab98384e9728725a4b4d62e45cd663f0710e4557219d0708599e2a83a1d3a0e6870819d4aba22819f62a6725a518cf0755afc0f3155cadc628ea1d4c53c8955c838c7c6292b2d55895222ab23e758d838c7ca14ea5d52fd))))))
(br 131
(br 126
(br 87
(k 8 12 0x55aa455b24565221233564bc48d92f1233b78aa71927210af123d6e2fccd4148eced2f0bb4293b3125e40e4739b697c91a3a5164e4d52d177058d9274b515789052c48ea3759988358ea5d93b2f3344ed0ab19c84bde2a99ac8da4c91a5ebb8ca0c2ec815e86521497a3e939921e63a7525ebb5093541441cec4292f3abc43e8da21ceaab548c923a64afc78a3e49e3221ca29d63b2f4ed243a97a4e4a910b9cdbd561e4a94e49cc8c49ab71909d3a9571d13f8ca931fa98498aacd4d359176a92b2829768fc663695)
(br 93
(k 6 11 0x91a5c103216728ca74f12e52f2f24697895509195e89524e2865f493b92f334853242759234d2423526b995897ce44aa5eb981a3c5e90e4a923829492e64e2e4bd4145c91942a56369f)
(k 8 13 0x828509e28727d7ea90b95253ec10cd4788f983054fc6c8f8b9978936099a30425662a4b351e0a12563acd08ea2a6743aa57f03159335053993e9c89cb34525525cc162a20ab9156cd0bf3344fa168ef18c854d05494e4438b92a60a47d7e2774910b3966d144399a5fbc64e272549732f2fc516731f45421cb12543aafd531d818a3d6429e4fd05530523ab128e5e8a3c663ecd8da5c378be5c8bd17ab9478a12f446c0d7e23f190de8f9c447e369512a5eae478972b713f8c9394652a5ca3d22464204795e91934ae55a46cb90bea49728f11a42afd9228b492e45cc6452495b3972514b92f85f85c7c4985cdce3e1c4b978c9c2e4aba38b95e9318fc6d3ea3)))
(br 129
(k 8 15 0x5245dce42559a9cc745d982305472905b2446d5d9826692951d444a9622ed46970da51afc28de20dea3608592c48692a4a51a434e28525e51bc429546c107ca44bb969498eb351e0a38eb357e304910c9a4a8c4e92225e51a76722ed0a56d142aa912b6529557c9c4a94628cb1254de4344aca4a2c743a8950dea394d1e5e4a63e49d7b10a1ee5e66d149792a915788723e970c943a1464a8d7ea9094aa52a5887892f47e52912ed4612a4baa4cd11264a8d7e4b42149151ca45f16266cdc9557b141153aa54935492e5d8579533922a57b249b91e97aec548bf3c52e1955e1422152a8f5ddecda2bca92ec47d2f549762b55e8709754afccda28af23e5d8bb10f1f57a545788f2e63a86cbc7891ecd4882b9bcaf0c118271256525cc7c54a2a46de2c91e286aed46b7)
(br 120
(k 8 12 0x1479fa5c2463296aec2b4b648abc628f2246325564e49d3910b41852a0e4e9109fa1d26524d74557848a633f515772f15210b1916e3892b0e29f42c9d2e294c53255ebf0919a92351d0b514830f9a2aec0e25ba6a8f8d88f5d8c54d5274ba465a0ea972ec4b95e5d96c8d97611f1b0bd2aeb73f2ed2e918cb3426a24c5742c9d3e455924d5155d9271bc4655a31592af192bf2692b27c8ab2423d422a4c53eaec9ca6ab6c6cbe24d450ca62cb423cbf8cd5c9a8ad3250a3785ea44c94797e2172d24c37a6abd0f24ea153f2726a10a9aa3c949569f96929465352829aa7d7b1b388bb14a32a7c5d94a690ca8a94a93122569351454d4e3274faf572a3)
(br 102
(k 8 11 0x51d451b4910aba394760aa4958a99f93f48a8c5263a4fd539cabc4ad19479199faec5797623af94e5464740e34d96a3af94e8432735b47c524cea32929c906af05e942831f2714795ebba2823b494e5768f21642d392731d272bb3babe6f272728c89aa33473795351e7e26af907148c65398f851bd44bc7d6e23e2aca37ace48f9357a97a1225198c3baacbd96be45d92d0e2bd12b1f2ed22244bb51c651e2dd1f232a2aed5f1b)
(k 8 11 0x4fc8ca165b92baf8859567e8f2bc2849a252854a972254b94b8852a51b21654cfcbe9f03cc2d1e2dcda27e5f13f2f9728f51ac446d2b0ba246173f47854d5c859533f579450faa924446d464895f2a68a854fc145793e3188f858af5496e514af28c25e8a55aa4449064296e13b9ba44a393ca423d5a3aae60a4e47aa8a9cc744f89f52838d54afd163f290e24a68a24d2d2531f529eb591265197624cbb28d3e2a451c9d2e47d6e2dc49976a95785568b1f94c1636c1)))))
(br 95
(br 126
(k 8 12 0xa12a42148f21c599fcce9d0ce2e56ea30a14e8bd4151d5c889cfc406428ec0de29712a80881a1c3aa5d3a1ec276028ea5de2af0ab2e49d4396e2dc4c4f31d4059a23c3896eb92752e25c1e5729f10a3b96ec95184aa3c3a87b8088f64a1c17a3aa3e029757c7c325422555e11e3f8ce796684ac8d15548b722aa95c89192f6722a8e992a1206368678a9152931d4b9d53a2bc50879558b932546578a0c8d5244d014e9b4a0a931514950875549390ea38aa53a2dd7297a289d0af5088ea853a1d47d2825268e85549731506927e9a2dca14384fa84855e88196e38aa444d19a3a3aa13aa5de327)
(k 8 12 0x2beda62a568ea02a90973246797901324548ce435933993a8c93a3e273271159cc7d72b709d5164e51444a765e51440539a28819ea632f53b2f338af0cf3f23a80c0e2240d6ecd2025c90a6289d2bc57a066725a42a7d4a2ce81a942bd4a770f297042a5c4ea94bd93a7c3bb244a4bd32886a26896282af19a6cb4af08113a718caf5035299e5e13e14b01326aea31465492e1fd4b030969fd4a54896834b1481a94ce8919285518a51d4529c4850752153f4d1722154b394bc9d6ef1))
(br 91
(br 147
(br 96
(k 7 11 0x13b47caf27646e3e8d15e28d298fa1a13f1311f46a8c57b368a651722ee264a50d2e5464a64219431a24a966c544566e8d915789213c4a94e444e9af9869131766b94a1420cfe35840d1e1dcff3746c9cbc59a12e7d26c7751a942949f3f847a857623d2e23c48942770a6359069f5782455e7723e0675112334818cb592a66e1b44495caf20c57c0636868b18a5809010ca9f8fc6c5dc0e520ea9340d7305)
(br 120
(k 7 10 0x40c7f09f226773fc54a51222061dca6a7263969fd4acd06f1fe0610af90fea5b38852869e31464a1448a94ee12d6290a89139214b8d365aa54fa8c09f671370397834b351e06294a7114b4d96a8c794fa5c4295a22a48ab4569929ca15f210a3aa852e28a4913e3ba4464a14cd1371d93b1230b418c989b15121dc8520c20d12cd0853ba8c214ee4f9ad4aaf)
(k 8 12 0x25a4fca50d050963499b92d2bc9f948a1244af86d344ae9e4f89f57c6c25cf93f897979214353925c25636f94788f4344294548c6c94889828c98682ea465a23d0d90d343e4a59b891224f92960229b1b1214ecde32ca52b395786f122af0959ca5ca554c0c455035789514fa0947506331520a25719a693e978d9490daa313e4a88354a5d72fd1768195e2bd4a20a8aa5b4d4e42ee9a9cabc4b54a4b9155d95e81a3e6e14d97cb43e48937c0c808a33bc7c2ed2a41abcaba3e34976818a52548357a3e36cd)))
(br 143
(k 8 14 0x60bf41829f7ea8c1dc9f2a68f8a8256c7537eabc29e954152e2e425e9b0122ac912e9f51848a02770954ba7d5e25ca30a58094413e652aa4893ea551ca42bcba27cf2750b3948971fc9babcfd171a0d7d3e4b545808b995c158218caaa72770c63ba0b011121b67214a224d2912329c9d4529fa122574a87962c069a565194ad0182a5c1127780abd9b1b1058a859a2a7faf8794552d0a32fad28ace57223c549f2808893e50151c6d9a4c496889a2994a090119280a43413a9418285192a8994c6c4a68a246428a864c8480a2a0cb054a68a91c4d3425652565312cf4d9789528c9312264ca4a2a3c4052252a2a65afce55e214a54a42bd23050799c9d44d8b949946224a324c90a3c37929194ee47a729157d7d821744752d51602306929ca3c256724c54660ae5fb03)
(br 129
(k 8 12 0x2948e972871e44c57221432491a6b143fa95e2a312a434ea0a394d1c789727f528f54a505242a287f416370d0feb959aa4294d22c4f254921474535313394d80c6d12cd1224a91220289478a506f448ee2f9244892a2454a650f28f3f83ace5011f42c4959c8b1224958095a12290a25934d122568892b5933149abcb2a7286878c4c48c369a4156512b3909157c3662bb0a58088944d0d1472923a75a38f52570523a47521449219c9d5261d5050ca850ea82a3d76c1)
(k 8 12 0x60aec5d9110958ca22a35cbf413f194348c91348a3a648c50c6304eea580d5d4644c80c643ac7420d1d868244ee4fa96334b578a12bc4883c9d542970eac15dbc44069a6497241482acd5227c8c93e975d85d897809934d578528a54c4ea465554069b5718a5281a522c52969b2d789313d45d95e7ad7c555014993916244c04bb969394044aaed5e7ad345d89724d524ad0144c159a2155f0855d98c88ca42be02751112bcca3ad543fa94194fe48539288eaf515e889ea958a2c4454912af80c15831b))))
(br 147
(br 126
(k 8 12 0x8f254509014788f4a9b43264227cc9a4c54ac95228692c10ce2430147a5caa8a94e52a1d495369134b9211924fd262a9d09899b154191d4569215a4fcc5493262623cc180d1460862a4c8a9827f3c8ad2847713a428ea832555264913284cd1d412b553ad6662504418bb4ac8c4f9675da5e324b5414f4a087547a5cc180c6c44c8342a8a24d8a29241c843b93e50c4e2a1d43aa84cd2143c99a8f4b8aa9951508354915a49d582f1)
(k 8 13 0x2c42c53a2550548c0c97bc44e4dacd0c93c4bb48895284831dd524e4c91cc6725c8327277629393c4bb32478a0cfe85202648449f2913244ec063606f94a544e92a628f952c067226a8aa7448a02bd214a690a9ca94448c9a68c9428a59cb15e24e4103233e4899cc059aa30549d4a13e4ee5149cc849ca9428c919cbe606146c551490c544bd3912989924d62333b2264951a942527f8994621c839cbe5e2ad04499cd6479063b8890a34fa949123844a7c899153710147d5c2951e6d13e4b93920d0147c8414b0147912a32527c9054be060de3bc7c379053baec898778295e36912a8910caad22442a028f20c518f952832c15227710a448791955a41a7cfe434f146c94a1a82da446c9229485455e2559fc6691f8d86b229053366f4513720b018d83aa255659de35728a94a1a2249755c8552c1))
(k 7 11 0x11325c82a43372262b49f13f059ba031b42c609468e8a3152c180b34978c128e722b50e24248b04ad9b9390ab9ca8c80a6ead62c0c28d5647ac625f0132455ce60614d97c063612a9c9d501139808514aab445632548ab9ca4489a02c9ab859d9d3f40c324ad9f967572ce9f9494060623cb3abd843269215b57898b380d150e2369f119526af1d12b392361d58246d0347c052efd)))))))
(br 126
(br 92
(br 74
(k 8 11 0x5ba5c21d1712eb78ec0c4bd0745e3aaf10e5b889add163d88b1cd570f1235187b10e3dc8d7a33497aa63f9128b0f62663a23f4d97a8d6e131669471f2065195e575599c0f72f42c2b8f149e166944415cf2bd20e8ba4e9324e3d85e9e52e44c7d469f026cdb2d2be1641d17588579f4579cd562227d4f9234548ac5c276623f882c8d1739c1d260d28b262919238195e6d0d2398da8f28e9192344d039799d0ebb)
(br 130
(k 6 9 0xa94c423556235821f48ca928d549230f6bd2ac3eadd46672224691f444932f54612f3160a7c1f55ec90ba22c9741c98b051a15f3111144d3e9725b172632705b9892621c9357c1cfabb)
(br 138
(k 7 12 0x892ac932322630324c8babeaa0afaad4c7b42caa9913e43c9f13e8b558ab23a9927d462ec4f96e8ba8e2221cb710f2eea64c63aab81810f175da64264ce22e995daad5e15e60c7451a7c8baed267d1175796215f170a357c2d3248c57c2d0e4453e49d0714623b074bc5d269d08b2a8a322cda3c8af4490f14985b241851651a7d3abd)
(k 8 13 0xa38b8f6992dc9f20657a22ab13e9d1365589191e60c5cab5da341ed464eaf4325465d91a668a34e878992a32eccd2752612643a745d9927d5784ea8cbb13a51851a64ab66c7c1bd3219a993d87d55abc458378974fa2d3a3caf4ab3509316ea36685ba8cab0a69a5465da7cfa103338675d982ab4682a8daa31263c4f6af14645b044c65a48d175791abb4c82bd76872228fa7c51af49882ec594ccbd2e2ed394760e934e91721e8bd3c28e165c60242de3270a32ee2e3043da5e1f5921e49e16918519762652e931463dabe2f3925e2bc93a8c93aee173114645cab5788ba4d2e51e4615e6696f1f98c744fcfa27cb72f4f24e89cc5c9757851adc9f2ad8311aa824d3e5ea8cbb07b4c8bd3cabc25d3e4389921d5e22d7a1329749a766a65))))
(br 102
(br 85
(k 8 12 0xbd28cae499764451f3091a17705314339769550c646290b879498e91a2071d0e70f11e5b9d42be729190f3985747d238199d2a79103939074fc62b04af878872560208735845a3c54a4c14a3a4e43916c510b30a54ce0e63f92a42d171f127459dc4aa3a19d1a19cb7a0c0c4590b4aabceaa915e2932b4c60623f3311d93a2c8ec0c85898a0e958eabcea4fcaba0eaf14348e3a47e172711148d1a49d0748d318ec0cce28d1323a5266a2868f631038b91127e77a39c49cc2e1e206455238ea17270da50d235786f60c5c45a0657c1d7699)
(k 7 12 0x51c5c2be2e93142579762924acad0f4057a15f2f49c38a022ecafa9c5d2611654c0c951334b98221567015ba3c2864e11d10e4bc0512af2865e176a12262e28c952857a1d415f0b1474743eb689a1424d5e51885c1d76954c8a311d1d5828908951a541d4be1d6264c5074aa656ef1))
(br 87
(k 8 12 0x304a12a421e4ec92f43257b171265162e858934288bd160223a934aa3c1465da6428e4f0b051b2499a2c5cde45c44d3244e5e91d150e2028c9648ea02791760be899963a80a64a2b25269d2265d8a344cf628cb31133eaecbd0b34c946c913259a1c428ea80a262657a7b8b88ba8c87a7eb30b328e2e93b2498af61627f270952ee6222d0320ec91824bc064e32626182752563b2f0c94044cce68a12f013264e2563b1749bc44ce3a23c7b4388999c89b2419d2a89953a4c76ae4b51f44c1dea71d87848d773124627303a9c760e32460aec4c976809234b539a989ac3d013dd1422692079a492b152266a2a69512a50eaea9c1e731d8b86491424c95224de44e6b5f2c4505498a982293153062e91c741d672a0875a48c919c499d67e05f3c912a378c2e4eab)
(br 77
(k 8 10 0x60a7e4f230a93053f4710a5189f549831725e3061e1d454c54c18b8a93064e1823ac76028f033c7517818254a3c4e2a6787833a850315581c8e4e16e8bc0c54d4789c3c0cf498a945468a90fe992268962c9d82ab0bb40e5e4a8872ae3a25c8a90a5ed1e261bcbd24c9197a49d1433aae4e17664d25011458097664c4c49982324938ac762e9d0b78e91d4c6160c15596f1d8789730424d3a2dcbd518c560c2e4e2751312a44d7a9730440d2a89cc65e1822562b1d0a32762a4b91560c9e2ef1)
(k 8 13 0x9192659d14455239388b4cc732ce1e19e06ab1522a68a2c4c920683a46a9558819268f0ca994eaec12aa113a938a8a959bc41163dd1d5213fa3c3c3a9fc326ae9388ec561e8b22249c59c3c98cfd428199c54aed5624cab22a126994b8992072f98aed3a2acb31661498aa2e8ea925e4762e214a1262bda3a5c4caede228ca91529f32411743aed322ed262324caec8b932a34f8bb64a7493a3a08ba3a828987849d16c922a9f9154fcfe1432743ce61823dc7d1145d1d5224e9f0a147e8f0f5183bd1c81c9c51983175daac43d4645d7625cbb49992193270a1a3c3c879928ec7d562cca912f938a1a3a2c97aec156a6d25124568e8ba8c5251fa3a2e974fbc4fb13)))))
(br 96
(br 135
(br 85
(k 8 13 0x49d2b4cc99bfc99c2c3d5161367d19a8d33d4c939512a69dd24a990b9dce42de6693d062a1dc45cfef540c15d3249d12af90847c0c1e5321fd3af51364787544abc4e952468b28f9de3a0becd14699bd4af23eb928681a669b889545d8432349b1c496a4eb9a18a1c9c3fadd079990b24e5ba3f3b5190720f53819ac3d4af9383fcec1fe76f52be0e0fe4d2be2e12d62a4e5947cee811668988ac4c9997626546cd0fe47d46a53b89b33418cfea524e8397c8ea2b13508a32022fb3485ae459a669b888b910799a3a96d2499c443892da4972a989b17d6699ce5eb47)
(k 8 12 0xbb176f526c668ca3a886c4d0a50dea2bcb9173438b9ec3d4f63385ca6c5ca8caf0b0f622c2ba6ca61429b0a14baecc61ec5498a7711a62a5d66ff07fa1642e8e671337fa5cc608f318f70b1fe2e094a5e569b50c3b9023d8af170c62062f0b51a9462a922cd0a116479d459a144e8bb4297dea08533a6442ca42165327177174d867127949278ba8d4a50d111273abd47ac4c2054aa35ca7c21552405134c889a65ea3fc7fc4cfa26689a0614d1340d324f9d57212e55d0aff0977f897899f42247f478851a48d1fe754bb3566434f53344f83bc4e1a78a9445512454fa1fd4ab9518f528490a7294a149da664061a0fac5206a50c689a06859495c5289945d3d2270d45497ca50af10a5214c659a060e2a50c68b86994a16028f11a22e7b52ae536b7))
(br 129
(br 91
(k 7 9 0x314754c44d946a523ef524e22ceab90ab5288faad9a24c28c9b33c7d732b0937a88fa6ca35283cc344594647cceab62838a3cf124e44e3e90a66ab116b93ac7444927428459d5721728d2248566815d0a9b28d4b01)
(k 8 13 0x93d2501093c0546a518a15d36518a3528b91729b2922be026f5dc5c5c94641d17528cd294b94685ca3b15172475312e57680d5d3645c8990166a3b5720f2b628f923a474bba0ca4898a580c344749b0734e63a715290162bc41c54a3d55f23a809772f99946b993a4c8e8cd8086291d4d97257e2667ab9390cd90a265caec139af99d368fa348fbe448672554ac9514f5f29cdb46294a7ad24529eab9abc764e1461d53147eaf1d4049085ca4eae2e54611acd2e51ebb8b89d234475156691d234a95288eaa5eb4919a7a9274ec7311f2ee4e9da8e3a711152ed1d2291d277153882bce51d7aae60eab))
(br 120
(k 8 14 0x80c4c599464b4af5dc5c44c57c068a1d63a474bb8abfc2bd0142913173330faa38ac2c4742e62ebb3e90142893ae45da3a3fa8422b173fabcea1febb15f0162a4c4755e172173271f25cd5e3a15ea915f0b5d9f62a23e4560f3312650aec5c91f44ccd2e516284e72724e858abc5d273fabcea33496abc7c83ea8e172762aac31576938534e7273166624e854d8931d5729f2028e901474854588911f45d279c8ff49e02854d84ce3e8b23a8a91d4564e3fa4d7214642c042ae993ac759ab70475018fcccfe1fd5e09798cce4fccc216679587f8093f274d90718aaf25c42e2a9c87f1c63a23b57809331cd3f274992f42c85d9c85cac3da3a86a164ae3e4bd0b939398bc0489a0e8ba3e0e29393a7d46a5)
(br 138
(br 93
(k 8 12 0xb92920faa30c67f5cc5c83a928988b28c7f5cc2c4da4e49c2a49b3cbd4a18e9f24ce16ff07f87d1d5730b8390b26c669367110b3e8eab98b883bfc85a643ea3b290a13a8a34ebe442cfa1c4754eae64e9324e1524ca741ccf2445175490b49d32857a9274d888893ccdea755ca7c48d33ab87a95e0e34366d24519262bd1eb98b93f1ea66a8c8eaee57d0c7a9fe2c2b95261733838a314699c1c2e471a2d0c172a4a2e827cd5c2e5460ffa49731d2c651646f9ab87115eb9a19be4eab)
(br 79
(k 6 9 0x16e971261cc93a1a0e1eb4390c9ca1a0e49ca9152f526c8396e47ca0bd64e49d3ab94587fc1c83c9cb74bccc49d7219447927499c4858f993a054aa3)
(k 8 14 0x156cd0934ba9425d4a1fd5629483a7526b924e49e16117332bdfe13951c2d4a49cff5b87cc9c3e64ea51327c927a4b342649ab91463fe663fd0757ce5566703fa65562ac16eaa992a8af1fe54a164bacca314b83857d5e2e2e64e930a920e8b9feae518ff999211c4b941c7c9415ca935793aac2ad162652e51adcfa2cca30f9526ae1dc6799946ab107164b993a4d3a16e970fe49abc3f93645c3faace60e22c9cd272707793877a387d5ba4685a8d4b1d15e5c9665281e439a84b91c63b2715f0b11d2e60e93a162bc57ae62e7f4988589da17073fccc4987d1527c8f9a4b34a4a8ef5038c75267aae51623a7cd5ca48f55cd0d073fc9c4ce1622482a2d5241d1710745d73393fabd56126ff1272715652849916ab6688eacc66a2dfe12644a168b5cccd6e75)))
(k 8 12 0x9342cabaac0ff3355adc8e9768084ca4d3a267015bcbc558ab52c49d5e3a24c57aae0227499089d5d32ab5dc5c82880c156e2a4b32941d566b718a224995ba4d2e42c8598b1d127015788d18a995dbfc2ecc65296e2168ba0abb405261465dc5c8e8408f94ec5d764bc7ca76029313649946b7a2848d165d9466f20a7a9361a4f551adc4157627445cfeaf3aa4d722432b4e482a4237aed014742ee0a80901469f21315dd34579265edeb3985828e56a52661c546c58edbc90a0a808b944e8244d017c93941d018ed15564752125c99a0a4ce3a20aab48e428b0c6116f52853355aec121a492e579d63a2bd2f15e4294b39808316af1d1332110b395da4dff27)))))
(br 102
(br 91
(br 135
(k 7 9 0x4cc849abe49086526692a0c548ec1c819723c546295663d5032a695c4459947395599c455724448897af941c88a0e8ac0d567926617b01a98611fc89818a5077448fea95984a9121fc894ca8d720f26714a3e507469327f0f92a51a1f4774ca8d572d)
(k 8 13 0x23a932cc8996649c5489926b908eaaeb1c7d175c92f1398f99de2a307f9e2b34b8789c5132e5163c4b3126ab1fe4bd1324de2971564e5fe2ac8fae4ff8a897a0f19475e28b3a8a8916ff23e294319169797bc6033317227299132773d5562e48ea648ea5d262acb92a4850f18ea644688ea64a97f89978974809fe265e2534995ca247f91942d1d406663e4789fe992e52739458b91f3390f59c8349fc8f9f4895c838a72952644b616897899d472720e8f9072827cc7d564457241c4a87f529522557224236a2c7f1165925e674cd9445483aacf14c9525c9744584ca2ce2146a50f9a1a55e222c3ca6ca35ca263a25b1f27b170b32acbe0303))
(br 131
(k 8 13 0xaf2e442e86a9a468199c8a9e28190b1fe955784bd0b57ce572750a2c8e4e28a8781c748589d3aaf423d528c9195e90f10e81897a1e1ea538acc5e88ea07231324e64e78c2ccea30f1859330f97a95f2325e91c0d0e18cf14548accdfebb0e6919e21fc73998a322a88ccc22e6651c9c236224c5117cc0e560269d5173328c1f285a2deb2727e999f21173328e16af9c8a3116284af51c9c9387f9d9314a87f0ff430cb455c93b50c4cd4438c9e93038e831a7e85c552711631c8c4687f8be3fa6617331ea3d64ea311a445237c9438ec0d7640c7f0fe2ba8c3d826a1c570fce2731461fc871ce6652567470fe4cd5e2544693a7139d4e1eab)
(br 136
(k 8 10 0x8b2bc9728c5188ea1c47946ab54c549ca3a5d8674ac529331d2ec974e8bb202932425c8b98e94580a1e072f242254b94055e5193d4bc31503458188f1f28aa7451ae4514c57ca42136f98aa6446a2a4b5157caad771728a525454e89d4c89b2cc5e9325ca8e162bc57a2e8f25ea1d1451ae4f614a9d2e481aeca2acd0e136570f65191f4eeae77216871331cc3ba7ea352896d0d33216a38a9674708f1ecb22a72d4dc5d570f)
(br 81
(k 8 10 0x3c50307b4cc7419d321f29d31857bc4b93dc3c8ba0a318f140c789732737890a568bbc4f65149d112f120a4aae52627485a32f1102b95ec047893a45d055c89d25ab93c532bb1279184acc60ce6378c9e1615f013c62e274af0ef0b1ec3d61e91852bc616672168baed322328fcec225e25cc9c62c5c2169d216b99389d53d278baed2615e670ee10b28a9d8a9de8f0f0a585a1e42c773d5762351d3e4969012563e7ac2ccf270a511ac5808935dc5d5739)
(k 7 12 0x1e25cc9c971338eabc98a420cf578ec0c89a0648497b4ab69f91340df30f20690890c8c172af91c667224303959210f13d9fe3fe473308791c0e3a8b0b93f9164b90540cf1485191fc9b57a5614a9d1fc939728b14a3fd8a970ff40cf1275213aabe3a93090a4d03438959fea12ae7fabd3f36887105a29ff270af7fc864622e514ff93a1eaf40df244c485ff23090bfd42630e262a4d2ebb)))))
(br 120
(br 131
(k 8 12 0x9f1552d19c81a1e43c9f93aa44cd0343e761f3031324fa4e4e9d0858814ec9d3e42c4ac9f85c9ccea30932ad3a5e90b5295728c21d570f146c912632547270ab87977452687b13b51aa6ab064c5cfe62a4c3f9470b2f90b19d0f10b4caed2aaf027e2b334589305b9529f8accd2e294953255e28442d3262899a74e2935dbfc4b6062067526487a555e09d4c97b2b10e5b8bd255570f0715e8b754887aac99579d41d44eaf6669f45933264710711749995899649fc49d334fa5c1ecfe22a7f64abd26264af25e8bc0c4d63222eaf3f8859f45793a750ea4a9fd323fce2935d8932bc49a742f4999689f2f49d9a99493a5a8c893a7c8baecc998a5424f2d4f893cbd4733a945d85793b3b4c59224cbd217274fc5546b9)
(br 91
(k 8 13 0x475165cc54b320659a94898406d26327e662d30181887c4c80a3a2f5364051d439733323a5cc0d1621cb94982e6669f117429fe5c88552c069a098ccc98a3b034aa6cb90b91c606a59ca5c628a6c0459a2a98b250a11544c749ccc48a85798b252a13122f1564898b265e11d448f75b2068bcc672955c92758c7b1398fa067f093ce5638fa068910342e7213bb3af681cbc4c90a9cc9e0208ccce9e89cbc4490b274fcb54aa3)
(k 8 12 0x17a81ae4a51163f94a932a4152ff29431ae66681885296261d5010923fae4274ea276024750193a95269720628b013250f8988bc4d034d92155cabc649b0f67f49abc8b90e09daba4caf137039889b206b92bc44d034aa1df209d49cd52ebb09924cab27e4e1f298a5498a762e42c55c3c558f985c9c6288531593175784fc9d17085c9eb647d0b45e62955c86299c9f42ca393e4ecaf85c3c0cef9558774ae1647c8542d3f271f224e9d4fc5d4a2ec99a4e87a7c4c52a12a6f1ed924043db257a9b1325e8ce13598a7498a14c564abc24d3a22f4342c4f92637c9d4525a5e91749d3b353289f22ec92eabd12d36a652ab90c63d87b578c54650b217272161bc9393a748c98a85abe0218a8cd3d132172729e8985b24c850e242af64e9d4f85ec651349c2f9368995e7b12d2f64f0b33a965ea3)))
(br 129
(br 84
(k 8 12 0x1332f0cf57273271397a94b071464e8f52951e2ec64a8cc7170b348d76868bb4e89d23cb913a45880a148f599452e4b35dcbc4e91e5c977178888e88fa4acc5165e3d54591aee0e8708fa2f158e85dc5e22504af145a091ab922a9491f9cbd41fea22ec389fe721c68a0e71f0e236aec7e47c43aecaa071a89434ee736d0878a94a7ad24d71d83aac529515984ba2b134587aacd1e25c7f0ce8920a1a52a46915224ea8b5c87a9728ec543393996a941d5721fdea47c7f8ec1d56b7)
(k 8 13 0x932ac7f0ab939214562e9b31455a5e192931f2ab9385298b39055a2885316428a88e99515214c59cb262ea322e17287a03174d89362c442cd0e4989d45556324870b997a2e32a2a1e44ca763a21442c55929304cd24b9133518a85f4eaacfe2158b07246474b98b8579214b626275731788843a7457a144d972a31365789b13745434f22bd134285148d89a1c48c6fa2abcaa887a2ae53a99978952648aac4525329d046a1d3a13a878b8951e457e4e9d55bd41268545cfe62abc8b88d5582c4ff178a846a1c468e2934eae60ebb))
(k 8 13 0x11309f298ff3d4c654e269713af904ea5dfe10d899512bdfe7aa150eb30f52e61612eb93d53e3d556a31660954ebe63a5c90b2ad17485eb1109d8e9727a89d21488ae421d3a93a5af54f8b92bc28e5af555c1c2e62e7f84a90b26d3a21d531d0a94f89921e1655bd48590b4e952b9054c85314a5ea1528f13aa35cc5e2213a93284851525090b470e254c5d0b1262633385abc9395226694aa499aae8e4a62e27c38a4c870e28f1671534999aad0d85bd4444933d4e224cf5518ab15255bd68e18c38a4c7a926a38b8b198c8895e23c36a65eb3313a931ea49a8e16b92c624e9604fa14c638a4e4e2ac93126a49c46313a0c7493c8af2acd494a8218e92a90f59c94b98885284499634f9d442ac6a5a2e930b99bfe0f15)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [] [105, 107, 103, 106, 99] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4
        · exact e5) h3 h15
