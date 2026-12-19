import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1`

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

def rootR117 : Nat := 0x4200400000000000000000000000000
def rootB117 : Nat := 0x20000000000000000000000001ff100000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val ∈ ([106, 122] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val = 217 ∨ x.val ∈ ([104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 120
(br 103
(br 94
(br 101
(k 7 10 0xb71164cc9c4f96f2f16e589270834ebbd331d1399192713a45c8d6249c3e98645c8cf30516e28cb10fa7da449212758a44a318616f2f7da74b21f41dece4bc8c2c4a33ec9c91a5efb3cc44519620b2a3246721f451b0cfb3c91d09d51cc5330f02c58b2b878a725d6d25e518a758cd448adc25cb748b164709)
(br 83
(k 7 10 0x49d2347d0f42c3bd3f88a16a108319a8b1453ea8c4450b33925432925223b2745c41927272ef33c8e0a10339859232dc30c42eaaa350ce61e6914643891a57052568fa8d0212e51a472b23f0b1233ab1563090cd9a860a7c837e89b84838cd449947278788ea1e47ccd41cd4878a38e8cd41c8e1699)
(br 77
(k 7 13 0x23a4ce732713799c8c0de59a09394ad1f9992f0c79fa5f297dc449b9de0b791cfc9481d4d3234ce733745841cd43bc8d330b0c124e9d988cd2c52b9aa2230451a7521348951f428d06445234fa8412a669469d2bcde334fa12ab74bca345a46521f67327c98a422ed2b94c8d331712f25e4a547179584192b2ed47171298294652563239b8812446b21c4acbb8ba8ca0897a2ac63f09)
(br 98
(k 7 11 0x3bc8789184884b4e3e1179490584a4485a1e4bd2b4a62e28f2327f1f4ae127941abc525294250610b459f68ba1e2927924612834bac4123050793ec2c1f52948c5dde0d294a44459e4aba3e4ae6f09025e46795893548d231741a8c989039090f1170b091cad0677c16724acef1870342c28d07170838bbee52a1)
(k 7 11 0x42c1e5471111f05f2cc153f3309f122a394c5c45c98b04d34f91d42d1751a64a19a634c949328b9ae3e47d1722230e1e81d0c9cb4c4b9328ba6f0b4185bc744ada7111a6106d39f8b781a2f297d89708324e6631d871d2728e83ea8c8b92e8348cb794c2c25c9d30e3a12641cccc39c92312631d073321691b0e530512951851ca62e12b48d2f3cce421d3a21d472961c45dea1)))))
(br 119
(br 133
(k 7 10 0xf2c512e5388e45c972eac44a58a14f112672958829d174ea5b4925b295ba4441a3e43a6e31d5625462a456e31c1aca348b148c93f9188328e3ec12465091f48d825bb354f3909920a51a85862244fe46a708951c5d6e11653cfc2c88313a45d85434accd631d)
(br 136
(br 88
(k 6 9 0x891567d2568b14e18e8b0faa7958fd2762e8314e35d1d938a72854b0899ad8cd78b91d067166ba7d24e8ba7656a31366b8aeb5cfa59d272dc5bd1d1628efd2929d8b8d73f51d149519f54f23)
(k 7 11 0xa11234ad4e52890c749d50b0c284d75191d35ca109548a7646b713a47c7d4193e2dc49d3d9595d9ca8d2a1a7271064e5471f28e4f47d9cc8c4a889368894653a254a34f4fb2b5389d509231faa504acf646a72561f52b1398fa5693dcc8e47d061f53d91a8daec1))
(br 130
(k 7 11 0xd745c2751748d4209d28e46696296b23c44844916732360a9c9386994ea39aec50a79cb0646089a4b14c18baac8e8592264a1824e92259122891129ca3a52495315228b12214339272d744a9e461229d11d51a46898badc26ca72d729668a71126f2de3a23a890a31373366d262e5a422cfa29d9a35c41936591ae7d4ed24458fa4e94966ca646b1)
(br 129
(k 7 11 0x9955b04b10a4a2d6228586142b14cc843155618f2b12a629428fd1c28cfa107334e83ca0ca366b5d625bca46181418fa652551b5d8251c2759651b5d6218a8b494d75bc8c18ea161895224a15b88913f8fa644f92e25eaba5cc74189d658cb16750a5d17330a365d05631d)
(k 7 10 0x6f25d2b3358c74146d76096e13641ccd6261cbc8ec8c16d9a2ac44922a362851d24519494f841a8daf350a514a52d02a36bc6582232d71196bb04399462a6a5b5e529114948a3a2ac73119a589ad255613e6ea36ba256e5a4165332147448d3e41a6e48e3f29095204a548d3e8ec656317)))))
(br 99
(br 83
(k 7 11 0x3ec4cd631d42466a562c4cd9f8cd9392109b8e9fa9523a7eac420d62cd8fc4469a66b589194c149099a828c111d8c9fab139862c141a47d62919225fab14190533587170cd93a3e09569c7cce284398c169a544cce6b18e91f11f35b4d230b)
(k 7 12 0x10342c2bad330e173718682a232b25249622858838bc7c8c83f96f038e84ac74cd888b108358c64b78bbec5885795739212918f8b12be56163177d91f123170a18faac8c9194263e284692bc911747d3f62eb141b148291f22e224dc2966f33859634cc20cba409765296f374ae2e16e91304a58491d1762ecab8fc445b8bb66c5df69b))
(br 129
(br 101
(k 7 10 0x28c8ea0a47521a39211330f9a87ea32611f49991a7425f09409093c8c327435d1684a4490a328162897a5c47687471478e91991b5d32af0891ae531226b89587a2c97bec97c253ab710f35d4649d472dd162327ed5c53dfa7dd1c53cfb2726a1f64e27632d74f8d749c35e42878a3d0e3a7f3f493c6443d2f7dadd2ab1)
(br 107
(br 91
(k 6 10 0x9113b05242710b63785b1bcda33516529628f08ba12731027b22d3a45c8d51a247d9214148192a841a5299283dd262e1ec8b1129cc3ca4c5df695)
(k 7 11 0x4aa4c4089ac3c9ec8cc6095a593541c5dfa2468322d8aa3146508fd4d5061c4fd4a88b4243d9471762abc23349232591fb2119b354e94a132c124282a7490a94da2bc107333ed177ea743c91245cfb94a94a18fe46841c7dfa994aaec22425c9a8f1f6922c2334c73527e48d35a7aaf1918a27632814185792f35025df71da19fd2ab1))
(k 7 10 0x2c4b711960962465872b09d2bc25d178ca0d624649f255831f1824a51d12f19589174bc81034c76728c91713a48d1e52955bbec4889115e42556778f8938e28f08b4245265ec3579de5624c9708bd265eab2dc5b92eb17d83ca74a303c962fb5583bc255f472123ec51e568b58a5c559214bd5e58935295467dc5d06c5)))
(br 139
(br 74
(k 7 12 0x974da32fb969474d5198e92b35c4dca44dc653a24448891d1d2ea77eac426c4d91d1fad739a9c3f5aea34487b26cfd4c92b1f6a70a77eb5e924750f8cb0447c779190612f3314b532983a94b3747c9951833623510cd949124ccd434a5219d124b5354a532fd6baec2932d4c5297d8fd262891f7296b845a9c9b176fb0aba4a52d79189111d98942a71315251294b5d46b7)
(br 79
(k 7 10 0x82abcb147c58bec335761125d414cd608fb48d4920d629b0464fd41a8d82063559f49393544523206325f07d2766a2bc40b0440a76328358b5c225821cc44c8c7e8992266ac36689b23ac122246646cd23244bf562a7)
(br 64
(k 7 12 0x9d41c64af10f8cb0cb704ed256e5256208351b040fb113ee92276321f612b195a6c20cfb4ae921070f8cb148790982832c251908b4193484841c669a7d3f56208d47cac26c3d46a70a699a7e8f226ca4a32fd41a8d8213a0de3cd259a9b29226d35848b6a7632a35890f48c13b492ea46830919f49d4d91a7ea8d5e484b13345793a2759b231826694e5253a730a7448ca50a8d6ed7)
(br 107
(k 6 8 0x1561ad4a3f64215683829291233521ea551b148299a4d462a6b0f15d52a0d46c10489752112244b36a622546b7)
(k 7 11 0x58a0c579632b11958bec2944bac42ea6a52a46a341841a950528c4bd06b195891906b17db1428d825882c7359bac4426c67dadd222c4224fba9ade3a146af044d262291ac6569b084b14b782834942c510650b0546112910853ab059a294910c5a4a147e99a8908a0d283a488ca0e6a7d1fa8ca225b9d562a7)))))
(br 79
(k 7 12 0x13f47d2f1ae4cd622c4589f48c91958a9e3e12f99ac5f7110c129eb3ac5ae24613ad797ac5f7091622bc91aec8cac5970f2461facb35d271626994f1f88927828a7162cb87c844bd825d92f58855d36bb1167d8cd53b04939330fa53c8d3613a66cce32b1066b4d4e24297a7a66b4d42c3888c326cd349e0a2c4c31325d962cb11960986a787853b0c65aec69a5a4eb046ba324dac6132b)
(br 74
(k 7 11 0xb7659ae0d7a7add4e4fc8b275252c64e2c4bb8fc442dd1653a4f0516e928d715ecb4c91912334a32b753c3c27497589575d85198c53a6c46646af0716b9362ae9b7daec2bc973184bd749d4dac6222bcb10e246c8c5395d3ecc638c461e1a64d95e34d4ec12ec2bb234dac60b2b)
(k 6 8 0x1230b7538b1658a72949d136658a153ac64f1116229d6e4dd394ac6594f4762929274c515b4d94e65ac64f0516226e83629ae315195389d1223cb1453ac5970f))))))))
(br 133
(br 119
(br 97
(br 83
(k 6 10 0x94a3aa915a8795941a8e274c14f666272752d647a0cada5a1c4e652225338e89d272c121e8eaa6470526a43e9643d4f59c2a499879ae46a31314d62e1333191844cd6324e652cd)
(br 86
(k 6 10 0xa33ba247f4651d0fe52d1e8396e28cee63cb41123cd2432479b0c5e5a28e3a2748726ea3336336d13a18f2d18e47cbcf24760a6688f111449dd475701e4ff2f88a3abd)
(k 7 12 0x9d252a9063a352d4491751d0f4e864ca419d3a54c767a7911d5497a8722e20cc99482dd12a92763b053348e9375188d5499a28c19e3ac75e88d4b4cd1471d448af19c8743c8294351c753a0b2b73048eb1c82abc2af1d3b89cc74b24b49ba871d40a8c28e3aa923a9ca52bd3aa842a4c9988bd2723b84ea24c95bc164615e834e446b265a2843b90ea9137338a157ce454b2652c5)))
(br 99
(k 7 11 0x1b4ad2724e48996c4c2726150992588b144d131d25a2f53912d06f4ab3566c99483190e2c4f6ad8c93d0b128526599842852645cdc2b45995a7930916971520cea12c489599be3b330dea3939273470ea47562829392459b3f4988104a9626f9fc756611275475291228c8919491d44cb4409264b53f379573989856c649699a9cca44b8a93788b9c91344c7666a7)
(br 91
(br 83
(k 7 10 0x11b9888996851c6d4b94a44ad044cf636a38399be7f1d296669132268c99d821cca314f949571348ce48e8cd8c853d67199a8244698ba96a315244881224ceb398c3c5ea722a51127f1d19a9fce4ea51c94d3c82a533f4888ccfd5a1526291f3d0a9a7cc61f23)
(br 139
(k 6 9 0xad26256b3452e52535491122252226c95245934b96c4c26e52315292265a4de3a4d444cc61ea309d474c99a88299b0f98866b26520c9aba265ab3)
(k 7 12 0x1ad312624a4d7230a29d4913264694d0ca2a7313058c661e4c52964acc9e946828c94e652c50b38cab44756218a910b188ab6920ad62a467224659c748eab55218a912c458ab42873f23c91cc4ea956491d25a98e0c8792f3b25a525399193750e3b0511e5291d89aad135d)))
(br 89
(br 100
(k 6 8 0xaf19c2527f252669be664cc1c669620cd4f6374f095334af3327a5c33472234cd3289762866ca56233466a5d1317)
(k 7 12 0x56c1c5e99c0af295ea5c83858964692a50ea3856c1c97a7a2c51cad8391e304ce41cde304cd2f50e2f4b14e4ad4752f3321e21c49a5d7a9909d4c61e1132d4c529629312b59a4c44e93250a3b295ec5c4c90233526304cd378a9132bd33498a5b4717a60894a848966ce5062663a0cd8ccd4498933394f10f4b5191e1bc938dcc428d7a1bd4f6088966ce61ea7))
(k 7 11 0x4a4949e4a926c9cab498a531723a1fe728795a272a3a4d2a992522531f06b919273154828e630f4ca9c4a9474590f1d5324c52d8b8a39ec9ea731321ea31394097a54a0d4ec12524c42b4b32d4a51644d2909398a52a95388989151ca62ec51565682468f50e0b371054b58b47458ad4c89b0ba8344e2ec9)))))
(br 99
(br 83
(k 7 13 0x499a661cdc30c6f8ba0e1bc3aa0a6691e9334c8299ac39bd7c44e2e065304919ca4c3ab4c2a60ac39babc9c89ca863a84856cc5272b71d548a90de49a86521cc2b7393a88f8ea4c474deb30ded34a8379ccad922932cd624dc3a97624d226f6682360a3ab4c1d51e931665d91d20a6739a0e28475479be273f09caae262ad661d4ab698a13345ec7433556912725ae264e457d1d2a669d5271f)
(br 89
(k 7 10 0x892b51d4248fc5c49d928c929a1858c263e11aab34cc512eb1ad97c2a437a948b8fab15d899a7f2949c14b2d58c5d921a71920a58c5d2756d240de69cfc1bd930799855c7e1247c8385da363f571628f9764c592658ba5408969cfe5a1928e88969cfe664b51f8487f252af23c58a5223d125d88f649bc8faae2f13)
(br 77
(k 7 11 0x94cbc94c1c52cdc97a7f1325e23a3167244c4e6e2f421e6ead99a2c4d51a1566491b330cd98d4e0e20b330ad528895b8b764c0e6e2bcad20456976a518a4492f8ca52b70ea4487d1ae52c989c5c57d2a222ad3265e1761ecb762c0c64a4c3245994ce4899b8bb2b49b8ad38cbc14e862b264a360649a563e16c1f4c597a3eab1226485291ac5102649d4b79c8b744cde2709)
(br 71
(k 7 11 0x2949a94a368fa910debb1134de3a2722c5378ed751613752e271d8b88ecdd86a12862232f22e61c1e920e71741c424f643d0cd34a83a90e31c242b27b2990531ccc8b87b84c0c0f319abb0c61a5e1d52ad39b848a2c8b96c464a9224c999a125bb4e26ad)
(k 7 10 0x43856686870f6559a69510334d2e6b56c24549562944bd22af3582267f1d0779ccbc97a7f3309145947558d7175088cc5c2d8af6991f55c24a193734e7e16f37578d32f737075226ba7797a2d5b130bd2ae664a62e4c48bca4bb6282c46ba4a2cc30c35491230d9331099d251661c455b07)))))
(br 83
(br 139
(br 91
(k 6 10 0x414cd6194b5981cd0259cb48e9bd3789cfc8c884c14cd98851aee6a28c2f6266692abb94d3c4266e4de6a18a5996266cd63211b4f56c535525361305336630f)
(k 7 10 0x8ca5a94c4c6097aa311d4c466cd53226651cd489a952a4753108d4a94735146899bd52bb1625e90544e8e0a927f19609cc2c51f37a263a0c153e33351460a3ad9be0a66cc61e4d443a9451a0a8999a6f5dacc17687a8c2ce1ecd9a94a1354de3a87a8d02c3))
(br 94
(k 6 8 0x1392a456d3c98a53072468ea625884ccdd4f9a89ac8c9acdd3184c3c41946335762656620c91a26931094e51189aec9c887878b141ace7f1f)
(k 7 11 0x34c315225dc1c69906628a35dc7c30d322251f43c3c47cea87a3a47c75475a648d130931be0a43b4d8a24689c7c89c1d762630525282c1d8618669a1c2b5a705105918ad69a268f1224161e415138ea856f3f0aba793f8e94f19b3f25b4725a94a6abb8391d2ec8e9766f0bb304a94399a83132d30ce16244b35065dcd63e4148710acd475194c411f8343c7c57446c250e2663e0de99162aba7cd61eb3)))
(br 91
(br 139
(k 7 13 0xad0952c55a8b2ecc31294249d1d4890debb05d8487b8cab42c8448ba8b62b26069b0ad61c1c0a13dab52f8c93f8e891324a494964b1464956ad192146c9a4a0484992a49491ad129596835abc8f1925eb142757aa194c4c274b12f9194a93f8984ba3c4b9fd5a1125492a6f2924a9fc5892a89a3c334959aa622344ab36534f6482f54666cc48c8bd98a561eb3)
(k 6 9 0x2553717a9b1395ec4c4753159c3c4455b07035aa44a626c55e85255a5249564c9c2f4a54ac3d674f2063250f59b0c81848a6ebd4d856af6264656709))
(br 87
(br 139
(br 46
(k 6 10 0xf240992c317a6494222c8121294af58a8311e204bd25506314c951c7c419870704a60f634188f4be062f5375183a9628b2628164a6c978ad8ca3a3265a2f6531329244e322f4a1949314a592b3)
(k 7 14 0x97b0c56992a325e325471f41c5694a64c4c4c52983894a629aa8e3e54c628bb47c0c4652962a8c409425697ac39b897c652989d94989314a5861932f464619933156882b0c97a0a519dc8ca6a1e58651a3c40992839ac1929a9025e9e65e58a0a22cbd51a0c458818c8bd94c4d8a20b314a5674f))
(k 7 11 0xbd40c81a3c61a369888710e9553e6ab308d2b4999f84c84dac41ee8f1384cfd7a1bd470acc3e128713335599190b128eb69b8bb252bd4aa645985ecbd2e25ec9152c525ead246bd9b835af45eb14b3a3c26071f0c51ad8622c56b0e9e2264c63694a2c9930d7a4b5291173525a32653491769544d6707))
(k 7 11 0x8f18abd2542a4a15e91ec323a8c89505ea55174f1064ac266a29f3512a5ecc62eb317a2f411ac92551f175d88bb148f619171fc5697645d9295045a569e2ecc93fd24569291f42566a9914b9ac5d762c494a773f1631720a2527d45d634944c34cfa4ca2e9564a3d6707))))))
(br 98
(br 139
(br 148
(br 94
(k 6 10 0x1bc8fa272331c519f63ee6a14f37abd2355296146ababe472b1565385d4190312246c4c835796615f4b61d1c4e92e26c51a1d5231ca5a26af48aec26c871424dc4c1beaa5da8d22b7)
(br 126
(k 7 12 0x14ac714e2cdde5ba1c1927922491a48c935cef122b72c945548b70b76bbbe96a3077946af31cb251c57b2552b114a30e562aca31164195654a95ae14f4dd5b45952af2ac25c8754b0d92122c9146d75bcbc1e69eba8a90a35ba46920ea6f2b653adc48aec1464dcc6915bb5ecb21)
(k 7 12 0xb29d2c42be8a17c6394e8b2dcda51cbb2bc48add3b1318e778fb4386b992ab2bcb79784e94a50923079085ba44bb166c912f45b5cef51851abcb31ae938837db1d6229457836d556e910c75baec77835a8cbb5b8a32355ec989cb422cfa1f45b95e77964a9519370c728cde3fbee9615e55845a94a961b24649221469136ade5e2dcaf0c72bcfb491921365388f45add226d2a6274d)))
(br 100
(k 7 13 0x2c8a33685790ead548aecbcb3a0c24518fa116af2cca346cd4599de2b68fa8dae2cc6b112a32ec48d1c3589722d621674f0fe8951d6d6e1c4911225183b916c32cca346cd406b5295a8b3c90a22c7751d234912246a04a4a3f2357cb42a5862b4a982818daf5b2cc6baa54731)
(br 132
(br 94
(k 6 10 0xa0935469230ee59907354eabc48e829aa5c5192f44ca3a28a39aaa44b946a0887a8e6ab1123247414d55e1bd356396e91)
(k 7 13 0x3c9474d522af2dc51b5c28dae5b9b4838a512b46949569e444c37a8eb6910c296ac55e1630729d135b8b72ac5794e5596f0516e2aeb6a36ba2c4e8a552451cd4f220c7d2b562106972dd12b316e2454a558ab20d5a16e910b796a360a0b722c6b96a942250e5b956ad1228d898612b622c912268f2d25a506ba54e92ad58b1c29d0e29d8644d8e28dae227554c5354e87b21c3dc8d5aa9))
(br 140
(k 7 12 0x4ad5e5b9dc638812c56efb16e9b1665697c598b33ed762be561630316ea317655ccdaf490fd1ed7687851aa2af9592b2067b16e2a63ea36bcdc619574ac4befa1032b7e975235781ecfb56a047dcd58e2848115240d2cb1296a30a528dfb830b128cfd8f9edae8309d2bd021faa6a053554840bf6421faa9518b348c6b9072d2b441bf562a715a558bb378409bd4e4bc204c72b578579163fab56e31e6713)
(br 84
(k 7 14 0x106619351bd460832ecde9d18e2ecdebd15118ec136d360b310ef14e6b9df47a49334fe260bd2b4fdb288b2f68aaea047eabaa513b3515a29c7b4e91320c9ab0d7a7ed1e9e1766f2945e93b3517629d663bd874723889abc61bbc61a8aa735e4721)
(br 164
(br 68
(k 6 8 0xa36ba5e28c28dae9d7d8c717656ade272d17621d662ecd75594644ca35bbf42aca36b85d8a3ad8b3a3cb56f05)
(k 7 11 0x226438528b748d6d4620cb735c51e9ec758cb53113a2eca748c14588b1518af35c40add3a31c20651a266fa792191abc6b9de898a3a78bb91add225915a15aa361841ac4ab0a3d3e5a11ea3d3e0aad256599f622e26a5638814d42ec529032b96a6b5b12da98ef475785954afd14a5184594655d6d47a7a472d15e559462bcab91c15ae79))
(k 5 7 0xb71ae3eca7b5d0631cb7898a3186598b751d45df2d06bc15062acb328ddf31)))))))
(br 130
(br 119
(br 145
(k 6 11 0x28caf27a94aac0ef47558ab2b52e6581f491ae95c1ed634757844c3cad324a7a456e8b122102d73496b54a9c2a4ad3f8c94e45495d5e272a32bcee3256e2a54ec311e6192e4e54f33)
(k 7 12 0x257592a45b84fd26a91e5862a47929e8e1a693152c399ab4948932acc33ccb416e91274b20de6d54d7428f4f505562a44495264b0e562acb71534790c3c5ad3963850952106b12a526c797853ce5410a722e8f294b494a82142c79c9932f5584fd17493253927264cb445ca56f13))
(br 99
(k 6 10 0x26621cab2dc4d8b76594ebd938ab2de0f2115e0a19cc9d560a137c9d295b94905ba44835ea5b2915a5796e55ce455893bdc265f13)
(k 7 12 0x1230919cc4d09273275e88b49e4244c65b0d0981adc618a730e561565bc4d665053127e95ca57a24450922bd0cb49845d6d561bd867928e32cde53986a990c1c4ad8698832ca761cad6618648d4e98aa44ae63090795796e53ce57a2bcb730c48d5e5b9873981891204790c3aa8af30ca7aeaa6430f079558915b83ccb55da388b42606d7)))
(br 151
(br 99
(k 7 10 0x96cce430306baaca9908b74acd794c1c2735d34d1615d35a2c834996e1295ea8448a949c86b94a32af2a4de12d77aba8308b1f5df392b557130830a93b91a930d7ae831d7506ab8f835cb45488348af45b8b1294a94385ba457a20d575d0834395d55ab62709)
(br 119
(k 5 7 0xab2dc28f2b61c0c51d56122b730e5230d5307043ce4ad11e45b2556272948c955a2d6f13)
(br 94
(k 7 10 0x1294243ab0c848ea56b2c425060f30965c3c87890aa43e8a7a4517298384855294c1d862b48310f2b4f25743bd14eaa907d3389b3a906b10834388344d269184abc1373927294a451611b48ca5f64a612b7)
(k 7 11 0xab8db5caea330f0d3568d715e910b7489aefd94c1c3ed09498cb27b2b61890a5c95a42cb242c3838ad09348a26fd1961fa56c860ec31358795d958751928756c255e23621cab83a1e8b12b2b4a4bf632fb12b28d264395621d3a21d5b096baa412f076188b157090cb95b0d5e2433741c90b2d13196c312d8989128e8b94bec1174789c256f03))))
(br 145
(k 7 12 0xbd2264ae120de14e7ba3a57095e8515525ec2606af0ad89894c4d7a81adc899962acee4842a642cb4b8cb5b8bd0a3988752f642a953c3c11f51a4cab84813d3caa4b137cccfb0ea94c2606d719212932cab2dd161be66284a92b52b61c860629ca9152a327a3c93d54c861e2bc204bd2ae7251d3994a9c534ab24347121a3ca5164e52953ade26ef)
(br 91
(k 6 9 0x6b9df1b213030ef122bd9e891165621aea114f4588b53a4643070a39bd22244fb22e06598509271434737a457a1234f15f47638a78912ac9da3a2c48a9ddf13)
(br 97
(k 5 8 0x13a449421d553473244d55e3250e17a77a8424c6f9eaa41d55229cef50cac54aee4307)
(k 7 11 0x3be43030fb29e7a2a4bd588579628b1df3329e43072da41cb15ec248f8bd22d5e2bd8e31caf77c4c5987daa5ae4258e40d07778fb4245d8ef59c1d0f3b0bd077a3c0ca78f8a3c4c07ba3bee071f638226af45c850320623e2690aecc983884aa453df68483eac4a9a672183b1dae1930727229c8b0a76995e75a388b64c4ddeab)))))))
(br 93
(br 139
(br 107
(br 84
(k 6 10 0x8f206b71064a91e3789ac1d0e5bd2c54cfb8eac43c8ad14f526529bbf55e29d3b21212212632ae3e23453a1cab2dea2a3)
(br 74
(k 7 10 0x247094c44ccb44459b2923e41d5e2951143a6c47483ca54a4143cb3623510599fe0e4783f95f0728cc629c915589493a71094b35328d206519fcf73515e0fe8914a993583f9ee8efd0d243c469fd12546120cd52cfe892c652b7)
(k 7 9 0x16ead0833d9474d4de43c8d28e6f5ba7490a94519054e8b756921528870f27f23c6f4c9b44244d91e792255a4854a2448f58b1c468b12254a4c8224795294e7f26b0f4389d2944e9494dac4bea1e92a64deb3)))
(br 89
(br 79
(k 7 10 0xfb589f43e93a669e44e9fa66a2464890a948ca74f226b5115ba8c14a39929ab35124d53325232495f60cc444f244992cdafc4c4145ac6737a6acd44843a3532a70fe425195882960e5d28c2e94a674488d4c823d1a31cd455d2b6697b11294f22535f19a94963351123cd459295)
(br 55
(k 6 7 0x2a35b08958892a254a23d52c7092c85138f92113313a7abc3f428e9e8d4c87ec4d053351209a99224518ca4a482d448244a3552a7)
(k 7 12 0x4cd927f1630f024b4b44a94fec70794a8c912a7946932af0589533529432a56c9a88a723e52325292e91f0792359a2a63e336522548d09aa9a8a3d0f398548f2fb11a5292a6126a52a6406b26a3552a7b28a712a55c3f6976b6394f1f2967da269294e8f12ba8c3d1287)))
(br 83
(br 84
(k 7 9 0x23f3322221efb5bb0c23f1199a4695123578c34cd2343d3b212624c6464c6a211a892741be62750de88d46670511e4a533888af0e2449bd0715eaa8754963e7ba393f13a84ca56f1328a8480ff0934a346510536841469bea2a3)
(k 7 11 0x274638b74a92d2759b2913e2dd2b0913a5e89a96f094ab0453cde19b314a6465ad234d9214a5fa1fa83c84a30e2cd9a8b2a52a5147350fe55c8d2a335131862271f1bdfb472661f55b33587350bd948fda391390a0a4659a1fc9b4ac8d3e99246464a2a824ce92fd2de264a51f2dc6f14136a932324619c6116d873566855a94cd6384dc8c91adc878b73f9134fbec3d9560f7134fc7d2a89))
(br 77
(k 7 12 0x10312a6323e4789099b1f31b1c44c54c8e3e2a42c4ba47e469531abc0ea7123e4cd1f88a0e9522313af91f44cde40d137d8668a2a3e267dca45152a515418984c51a88d154166c7e469f10354e6e40c4fd4df611e37cdc4a9624486faa91f13226a5bee52b7)
(k 6 10 0x4caf44ca5463895524f223c950a5c44fec744d4414a4ca555e3ec254838f8c347c458f192a220c1067b21e3f1126643a3d8e257111068fc8d5ea90a63586b899f6137449528f0b12551254beea2b7)))))
(br 107
(br 145
(k 7 9 0x2343884cc251a7b14e53ca788a1f2121247e6a47e3243d1f1f626d326d26a265369549882a74a51b4de2532526ea3c24fb5bc0c9f93f88827eb753cf61e2dc3c9069908f3591d27562909be0623ea30ab4a88f58a7424cea4cab612a9)
(k 7 13 0x40c638a526b0759a073312514188c7d0f5992951d350fe87a96067d21e5487ec7d0f5989bcd4a581a6420d199f854c960e41c5998e2a64a3ec463e2661e2a43f95e8ec0c548a0a4a84acd033f8952a55f0716688a121322a6132981c7e8e9326a7e90747c256a70f4855253d0722284c7d8eab052d3f14e44cf63b0f549250df1d2127dca606b7))
(br 131
(br 148
(k 7 12 0x1e4a957925544feb326644d323f55f25cfa7d91323e5b3ed4e3347912ac926466aa27f59a7c6393e31c5892a7f12a8f08347a1c5147f6583c9927d424994aa7d673b2ac9fa0625513849f653adc4c98e5e89fa1d0548552c3)
(k 6 9 0x30ca3c4c11b47a88a8d1d525bc94234b714ea9a3c8427efb5496b4ed8e27c8713f3b5993b0b310ea99dcfc9d8b36499b358f89f24a254b184cec548a956b0e561624e9a4619e4538a761aa64311))
(br 135
(br 83
(k 7 9 0x46451e2661aa41be269097ab71474691330d52153134856f050b32dcc39fa4295c44a38a33ecb3a982a29ebed0ea90e2bd61cd49a93f4244c957352dd2a1358fa657a256b394d9894d4151f3d0f628d325ec7d5323)
(k 7 11 0x186bd18691aa448e56265095e91f28f0548e0697206899037dadc3b89510991af52e0fa84a8c4d52f231f691a26554fb81d1d3e42484af40fb54cf68691cd521112929f7035bb2c51d2e2133b4395712a65cec2343c9333565d1d3eb3))
(k 7 12 0xfb6591e32cb723e0b0316f1313330e222dc8ed1e273f0b3a3884932a910344cde4ca12bd2b427cab286bd84932959184256747025526b388a133b63827ea93dc4c4464219b119aaac889fa2522893295232cd4d53e28c89a7c959139f9ed52153095ec8d4f1f)))))
(br 88
(br 91
(br 148
(br 83
(k 5 7 0x2259a9f10a2259ab31fa951de6b89f1f6757e859a373f3bc89a6e44c5e3aa9)
(br 125
(k 6 10 0x2a72f32c89a060b32d2769226ccb9aa7cc711d4490322596a904fc5c19285adc9c4ed1cde27c42b24feb31358d88b46e3a27c4fa5c32e8ead9533fa465a4749f245fa23a6b93e7b0de3fa453a95)
(k 7 13 0x32d1331c448b2ef04fa149d89acc64847a444ab25965983a93a44d072b70325e91bbd3659966828b07513e45d6c8e93744c44b25162752a1128b4f9ad361465931c9527d4211e26d2244a7c44aa44ea55ae2971306f1fd9a524a32a50a4ab24438953fb5c28d0a112856693a0ca4aa147f30a7d671726e275965494323cb3286b6b5ca19666bcb52b09)))
(br 163
(k 7 13 0x3bca923a48d21474b228a90c8cd62266b8b903424fb24dae950c977889116c98b913122d78491d31c64c5df6ad18e7da84918c9122950de894582a63b0331df6cb04f92ac11cc8b8b91318245c8dde22e3abf47dac6a9a464fe271d54a9c849f63350e50489a9c87bee3a224449928b0ca66952a74260a0596695a54c848e95244c95648cd486932713a2259b3519253e123ed53a4cb62eb3)
(k 7 11 0x1ae4f9de9b2cc77966c90d78198e7792759a2409fa4964c94d8274b30f59891a3d1d1530f22287a26c94a888a3a7541487a5c5992f20b2377b25128b07f43e0691843cbe220cb2ce1f350cb548a954c4acee1e32e5f038ebec48dde23ab30d791bbd1248c2a8ea27e4d3790532c7552a7)))
(br 99
(br 139
(br 89
(k 7 9 0x15a870f23e8c74f24e19e323252b7e9510fcfd549bc5250e5257f26a3f6534f338ad12ac90972559329839fc3252b7e913254fe54864bf4a91fd5611141a84569929731c7c538a9998a943889ccc41c7cc68f)
(k 7 12 0x23a88a244a97a9384fa567318c4f8c637a22a3a0dfb2925623cfb44d3e41c6441911839118f9f644cfb9387da9489a3f118cab494a66284fba98a11536b41929464fb040d5c8f8c952731fa8c9523ea0d3e252fb0ea5686f4fccc54a0cf60fe7ed1c3f65299c442147d41a673555a9c23c95818ad284952668f0de3da9ce62b64a94ea3d4c83a5f33558910639a9fc88903192a506d7))
(br 151
(k 7 12 0xfe77b2c7783255649ca60e4a51f81893ca6268c9f43be0a1564189528526ef8887e9df29838ab49cfd4644994557556ef89a2c25481a0e3e24ead83856aad2715b19898831564aa6a54c1dae24c8e9ae4653e4726a499528ca0c4f9262f5528c9bd9632c828c935cde2252e22632e0b6b20b6341a4ddf331ae44c559071f4655b09)
(br 85
(k 7 10 0x15e45ca626ef02bdaf434cc3f9df3b94c1c568ad8394115b4f59888a0a6f6b844d17470d74495a3ed05de7d949464474aa44e5a22688d1d172953c9ca0a127d89351d4e44ca7054c0e8e9abee3a26afb10a3a8d7474d2224849d4669fa69a3a9e231f)
(br 157
(k 7 11 0xef32c82a067d1de8b4244cd1e9f847ace3efb1098f899c44a121295839ae0fd465425f0e6957d87d3ec3f5f6182fb88a131f0fd4d5098fc1d0620f3320e8365a7c35e32465de8fa0e12b88bbd07458475196ba6e1e5df030cb938cb77c15073ea1293)
(k 7 11 0x2273f2421353eb2ca7286530714e29dae35c5ea0e82a9c3cb2e672719635d1f222fb3991f418d723e8311d6b9f6cb8188ebf527898225df1d0cb7e9de112ef94c4d092268f9ae778ef658fd3365229ccb5ec44548a732e4e77c152747)))))
(br 101
(br 79
(br 107
(k 7 11 0x46ca399327079152a79388329e3649ccd2a667114244866626509af921223354189aabca91339ab34df072664768f0311b2a4a32766a51d1d81bec3a854c2511a789d8ea9d09981b3632524444f2ef2a68e1f4a7cb4a7a329d0a7a4a9ecd948a9334750579f5df114167b23)
(br 131
(k 7 12 0xc94cc779534703c95321a387f2a66711044d545799aa89f4de26b414261e544ef26755418a8a67117dcbc5e9fa7786f11b779217ede4fa1df3309b2a47f898a71f5275f0ba5e933668fa6f0fe2a47f9d8ef97a0eaa0fe7d10a4ccf24ccfecd59897a4d0326a81a2ca926a819fdf729)
(k 6 9 0x938a7548a79f73513264c9c2f54ea9a3c3c416664ad2f4cd0e0f264a527d2648290591cce4e2527d1fa9ec74b32569086b1f6470524e0b282a2ca0aba7d91c449383e9e646554799ec3e8eef)))
(k 7 10 0x8793d08f9eaa646a7053aa68e2a28797abc99a8e3788498c9b27494abd2a24e87a4d6651c81cf44fdf63ed0f8e93a9354b5c998792643c90e8b20f3307f8388b88a1f474992735c6bc45070f224d474c90345907466668797815dfa3eb2423cae0fe933e8df3d1264751f331493e95f47126378af2646f24e522be8e99b5e46ef))
(br 107
(br 102
(k 7 12 0x414223494dc5c2b49b8b8ab48cfa1f4a0a6628e2f2703cd262f192f84ce0e88cd43e899c8e07194184d6331153a7c4ed065583e8f311a08a4c1c57c3eced29292794f88529e7955c4666415114654e2325f0559f53e27c9b37d248c8b5c650a44a9e2eb3037ccca32329f1660f255d3b332653f2981859c8491ca60aef)
(br 96
(k 7 11 0xfeb32a417ca09fc3ea1d673b0fb4d83ed0995a4d5277cbc519362124ca0a9b4a909264a714e2693a6f5485795d1f51c9912aa70fa4d9bddf230952a454a0c3bd2a7b5387798c27502548c912d26a252b514d91d3bca95191d1f46310f8ea5a51d6b4e9bd67171498c93626d2a20ca7192958e84ccc63a9bc8ea32fb4244cd4796c5cba23c308ef464b2832553a9f)
(k 7 9 0x2bd071d0af4dc5c45d364ba544aa2e2bd363ed1725a4ba564e2548da1220d5e7d9aa7c9d907446668483fa3f1751acc4a488a1f3d3e911475334b8ab2369f21e13f3da791f51ebb2313641c5d5eef1f645c4191b4abee3aa9)))
(br 87
(k 7 9 0x998f84adfb118ba6c0758faa4ef918830f6519071f8ba9c4591f8484fc1c4fa46ef3e83f4ea591f43a8fa1bd471f8bb2420e2e4c82ac88cbe53072464c891cae131f2463e8889d4b226a652526f15589a47118fc5d361f4948949bd4641c5ca39de3bcfa4d4fd0fa932124c9527b8fc8d4ebd)
(br 139
(br 79
(k 7 11 0x2e9e43c8fe9d1298887d1e66aa315a4a8419fcfd51b24204891e44ab26a220cef9d9352928cc44be4752d0ef51cd47ec44225fac98f91d0ba4e8795e9fc49e229abbe8ec11120f31120e939df47a49331bd35446322f5493bc9097a1e489a4974899073f86f77d1c77820a148937cd41fc7d2c9133cc46525453526a7e97c21481939fb130851e47f94bbd92cd)
(k 7 10 0x66cacad14966b243fa1e2b59a25a26c7f66d2418e569564a5c418a8854d450687b04cd37888a8e9ab04cd55a9c9aa1e4451d293350a327507295e840a8ead66843c9d331fa4b99b351fa3f45d4b8891e49766ca592ef))
(br 119
(k 6 10 0x26533182475934110e838bd3252e22682b368e93066c9c4c94f1b9490799840d1341e52cd3068e40d0715741c83a0d0f669f460a66769f093c44428fb356087d24e4a527a3a2d92ab)
(k 7 9 0x4742acfe54d1c9aa32265132564e1098fcec90a6b474b95312193a6a54d1d4f0f097319fa254fe5491f0c94a9068f51d261929519a56a1e525928f21ea7558950f2bd2749389d2f622c1292526521fa8344e6653b353f07))))))))
(br 83
(br 148
(br 91
(br 84
(k 7 10 0xd350c840dea183cfc90a271724622e26ef20a7d913779138bc7446d218391129f05142b1c1e7e2268b29ea38b93f46dde9120e9390722e1be0e6b9092728f1b1df23829272121568b1711babbbe269f24e918b5bf4fb48e361fb21296a38b93f45e12d7)
(k 7 11 0x44c3bcb36b9054fa74cd1f63bd1d077c4d0745d9a9f59891a748bb35ae950d75993e1aea311d35cd29d4a91d113a9a2e77a8d7aa119a28450c1c416464fc399474f8db5e4244ca333466a7c7e99a89946958b852d471719a499471b29e8894753c6bd260b231163691e50c4dde91))
(br 97
(k 7 10 0x8882869efd908a12a54627c4f89fa3a844fc459b171fa0d390a858e5e8af24282d3c908af49905484de7554844a744c9facd050c450e24d118287ea8642a94fc1c5660a2a47e97aa188850c449fa8a9cc164648450a8ccd24251c462e0a19099b471354cd9a9f069906379ad524854211250d1d3566cae0eef)
(br 94
(k 6 8 0x3393e5f3343898e6587520e2e06ba39d6461067111383b2d3ea911f3bd564f8ab106334ce6f27e2e20c66a2654a7c47d173391745aac8fa2683a4d8ea1)
(k 7 11 0x2a41329d4f845e920ce83a568e9aa7c931214f837b5c4284533a7e2ea166acc4464e1fb2111a50a54cd4263e2a444bbe2648483c14a3c4d3e2cc7b09f2a5fb211524fc4ccd8b847cef8991341d9a9119a41ca3c5cef4a91f44c7ec5c6693f0790a8556c7))))
(br 143
(br 139
(k 6 10 0x20c12d12b30e621c205fa9f59a5492a5a7ea3b132227e8814186f2063a444fd6ba8c98a4244d522831384af454a320f6a9908fd424a989b1c2ccde4c86b9114face32cd)
(k 7 12 0xc71de305665e8690ce84a54cd63c4412655b1c5ebbe2634c419a6c72ccbd1822a4cd6381b4fd54b050e18ea1424a95ea4c5997a0a1304d334ce50915d3692a8963aae234707e9a6751a69926a9f0ea254a34caa428c66a7c7b3a90f25a9cc4d3255bbd822641ee26a94257b23))
(br 158
(br 84
(k 7 11 0x6f5bbbc6593e21cbd24277a7f5f2421cc894397b535b93f0753590f4713e44d4d870f18e4397a31cbd4f91346ca9c3d6e41cef43c4f9de87a1d871119644d8e27e8d9957a20e93b1d3e21e599a689cfc89bbd6e111839df2b06f95911a9c3d870523a2dc5b97b130ea1d49f5ec44609865bc15de24c37b2ca68ef82898bbceab70a30efa69acea82b0c1bd42bd87888b044fcea3bd3f88addaf23)
(k 7 11 0xbd1222dd431116e43ca15ec8c6083bd82b32f489b1d561df1310f5988db05df115b8ef21e4ad8e77c45860ea35d5695149489865248160bbc1433987af646692260c1779d4ab8784d4b7598c377c3e3a31cef28c3056623695b05de871ae59a562208d34e0e93a1e4e5495bacc5b82dd024d60bbe0a89))
(br 139
(k 7 12 0x44439a969548446622cd212275324f89f09f44c141de3fd2cc21f46bbf51d44a1c379531fa4b4fa55821429f13511e6f4fa259ab319a848ad8c87b54889c248999b1917a15a8f3daa4e635d13335122a4cd1028895144553051528cc4d3ec7102889191074ea648daa6424460a2b43f5234d53244a7d9ac3)
(k 7 11 0x659a66b98f3f0c782bbc8986099a63d7c54af622224a9166ef10751d52c782a7c27d666b83351388a0b2741d8eab02263b057792133427c6f4455277c160ec31214f982464bd30cb591e4753961c15df23)))))
(br 143
(br 73
(br 99
(k 7 11 0x2271d0839cc4542bd2cc77a52166c94a4598ef558895494e2226a77aac368898eaa65e2ce772514781a2644d07496522f435cc9838a12529c9929b81a26ab1aeaf979f451d3b4aa2644c5591a5ea56222342a68aa8af454b5e5f09)
(k 7 11 0x3042b65ebd17aef12f5499a40d4625eef5590313240d46a90ea9f60b5c56846a6cad4f93d25e9eb5c84932ad548a38d73ecf51377854b5c4ca558251c1228d34ca984932ad2124260e9b5eabc778cd6b84f66a9292b07033b3454b06223060ed712588bbe761356088733494a55925e9fc6697a8d112a92062524c99e2688bbe8eb3))
(br 78
(k 7 10 0x8cceca0a4a2826f1f68f2913e6baac2adae4d4ef26a3cca454623194fc5c2adde4f8559092667628d13232cd8ba7d6645c819de1eca18ba8cb311737851a0d324be129f6bb047793e22e48e129b578ef15e77c5c0cd9486f426b259252ac946953c8a34ca7d66bd)
(br 99
(br 85
(k 7 11 0x3ebbc28f032ba779fb133e881a55137dc749ecd44aa260952a4549464a8490969d1ca7111514cd6388a26445a640c81bbc699fa77c4cfa0772e8ad8894b5d84cbc1e4958891111a88ccd03978533f62717)
(k 6 10 0x10954841c255a212a9212ad22219df684ace76870a52227b1f63f622872355222241a1c7b56913192cd24a12ac90f2ad8899a89a1d6717084a0cd34f44462ea3c4d52084d451997a0c97b4d5a9f))
(k 7 10 0x4fb4c6ba2e81888a26d377aac2adde3f4cd4f89f1de438fd4253e12db5c25111928c94588bf62ea36bb043360e264956b8c1335de304cd0953be7a4f58266ced3e4d4ef09777b4c21ddec1558544fd4fa8c255ae44c89bf53e44d2d1ae64bf5dec10ef568ef0de956b8814d494a825b25c25652a09bd3e25c9535c4aa269f1faef64b362eb3))))
(br 78
(br 153
(br 107
(k 5 7 0x4fc1c83c5c9792620684c8d3e2430712194a7d66cb0878b91759843aa466acd3ec1)
(br 119
(k 7 9 0x4faf4083a0cb2994f891c0c438594fc155acb20e2f52e4a5052f68e3346f2f62e484cd44c93a0689c750522682929157378e59a1e4995ec5d3eb312b27cad13d3390f1d8191d48e0a23c90acd058b869cbc948d397c845691e2cc5b2ae834fc5e0ec3)
(k 7 10 0x524bd90911828465825f8991324f49135ab839b5c659ab30ad6584995a7f598a932cb3618b312520d66c3478256761211e66ac39287f0b2524f24a513352532766acc1e499939050fe1fcf329265661867d9e4991067d9c57a3ec5505b3c8d6c354b2d3f07)))
(br 91
(br 107
(k 7 12 0x659dc4860a7113e819177788294666c0c8bbbd366596445e12519093ecb28599ea926f81a548da0e05937c0e8212a51c0df6848ef4bc77956a30b340cdecd2065994b4bd56958ba2421295b68438d709abaa44f606255f61de592cca92562ea1)
(br 72
(k 7 11 0x2b71d06f559174720e42497bed7a16497a2c83c95093ee064dcfb0b298d6e2e54d5577a6c28e957787798c51dde59226bd2562e12b1717a4a8fe2f495a3c0df6a105981891964166065b22683b4d164be1213e97af4978592554b3fc0df6cb)
(k 6 10 0x50d313ed551decb12544cfb549174a97a30ddea11059f8fb4be062cca5a5efb14759943138b903142c345ddf1d1553ed13388848de7135840d2e22cfb69b2c7d8cd4b8a4b34de69acd129f)))
(br 97
(k 7 11 0x27c4f854d264266acc05f20e8eaf5497a2bd961068f2bd661fa40e6a1f6791ad52cb4fc1c82857d1e224dd2351e06106af83833d1d07147a5c5d6648c166571126e17b2b83a4c548675e88757d1d42ef)
(k 7 13 0xa91324d4fa9f1234f89f81b5c48d479293516532ef45c51dde8384ee0ecb6b95624aef06340c7f3ec1c3ea12d72266b87d83b341fc95839ae51cd70fa37c1d9a8926a40cd7a3a653e35c88a6a4fd4755d4137877dad1125483cd4f29f8bacc6596626509206fb0cd2662eb34f89f164b313f17778848598ba6c2a2798bacd5ebd))))
(br 107
(k 7 10 0x3bc97925424999be0e7791120f2525f0954b1c41cf24255240c979524fc1c779532364abc15f33bbcb5d1e06335492d666bbc67132a0b2e4e2a4af12525676c7152cb83acc415071053367e9bc0e4a116a97d8952a612b7)
(br 119
(k 7 11 0x2647d24a950a9265362654228ca920e9965af49987d25497a855615351ca72554b1c6497a2f4fa4c8c74aabc508a9298a8a5516b72be49d07a9863c0c4850599a832713e2647d64c1e7627b0319257c1c284cd338c94589957c4e8eb31051163c89e9fc1d5231d334fd4728e4f9930759828d7b111525bc145187721cb754c0c3f553070fd2f6224ac9097a678187e97b2b83b1d42c3)
(k 7 11 0x113598b34d457d4789c0df61431317a42552cb038a4596508a181bee5eb719621250cac50cde0649d470b72a51e50cbe26c703ea7d5e2124cabd7a13197c245e9f58e2444ab256e02f4e29f54b0c819037d986b709f5ea4a2a441c84bd61b1d4225c3ea66849f6912dc244c95b9096390912e27b0c9ebed3ea9658c71528f2bc9d854abe8e8327c4a92e1875f24b3f32d5211b4757b256707)))))))))))
(br 100
(br 123
(br 119
(br 97
(br 136
(k 6 11 0x2845c86150bf44ab04a891a8e891dd55d9e88fd453956812646a0eaaa5cbd3111b296595123a614a542a9)
(k 7 11 0x50c3c668a17ec5c7ec74508c1918629431d858c14f4449725692a335432d15a4a942314a154c761f390c55595e5090f42e726099a474859353f091a2e6b66a84428da26a2ecb0652163ac554cc40de85c7452d5185b3471548a52628baa5965c84acb4fd3341849b9ae3a184839ad9a7eaa54329))
(br 139
(k 7 10 0x11e6314d131faa2c8c628b9c8c2168a96c4d1eab09fa2982558c5262a18d8872ad1e831821bc96a3c1b49e89488245414498d2e549414c54925b13458972b460952a139adc5b92e12efd5788f2dd52cb)
(br 160
(k 7 10 0x2ac25ca15b956fd0c11332d57891334c15b92d558285562a669a8672851235796e55a463b0f09ca7ca2a9630673235784899b29314a15b8969432947557130a1579222ddfa285821b45265e93bf47ea2c3f4916b9f55711)
(br 153
(k 6 8 0x13ed320e126a982b2c898a98286f0949bd529315a8b85b1c3f63a8289898305918c10996b9431d122609164ccc4244a96bca616af)
(k 7 10 0x18e56a4c4c52985abc1231112b293d92e3349149adc5092260aac1565bcb61e2de2616e55ce45b92f56aa45796efd8885595f392a4cd858858af82a842a6462bccd2a6173115e08f91a25562c4d348dfa12ab125e91bf4309271a72f48ceaad54c46ba8b056a7da665885244c15591323b0528649a270b0fd5098323578cb2ac172fd48942af948968a9306baab216aeabe6299)))))
(br 99
(br 107
(k 7 10 0x870fb318fb4cc57e67113986090a1fd9ab125e23afb9daa5069f1fa54a3a82a1213341abc4d59ab10534195f84aa6229319a24438b362284820ea32904fccdf7111db0954889285faab0de5784dcc6af4590915eed25e57ccd56139256671d26aa493784ca5270b)
(br 86
(k 7 11 0x10545df61d47d8fb8da2e8fd45861d48b9861c5f751888415069f13e5bbeced1f68fb0e72a920a8590b1f71798917106c322c4587f4a8b747bee22cd1f68f906445a60f311226819c8839f711163133988f2be7d9a68991741a7cc215f97c7d350838bcc4a8c455309)
(k 7 12 0x85a2d1720ec320a30e168bcc48b91789d046988ebec8ec4d6e85ce49692a910d38890b45cfa0b744d7449aa2958eb041871f44c8b9f6215073ec8361ca4898fb20d138bd04b20b12be27172273940bf4459264a5114187f55b3447c2ae3efb45c24c8f4a91741a27339e9171271d1f624d861ae2ecd9891144cc3226829531fc618ebee7225461a3420df610a7120d86fd2a630895619138bb3652a9)))
(br 139
(br 101
(k 7 12 0x15e81a082bece2051e28d8b410c557cc50a06347ac462abc89add232d15e618b118689abcc625aa090aa31414b4c2af25d8a244971764ba556f0903795d588b140a3d4625c4ba055efd23a26262b0d2e22c8312f4ce22949acc518630d07315793142495a5299aa6fd131b996b99aa7510de89adc3eea64c4d24a98d1ea9)
(br 125
(k 6 9 0x4a5fa9f0c554850b34262a12549ea9438b93045455aa94fb0c08b94ae4a17e98212aa0aacad668a8ca5310c398ab552b7)
(k 7 12 0x285fa62a8c46909628c57e9523f44a5faa1212c531a0c28d3e6287ea7d1ebb29a31854ab4a490936ae4e6b711e18a7eae546544ad2847ea04262ad84aa5060fd5ca8c28afd5c92b235d8286a2a9146468a8aa55a62c242a454ca5422a29720572fd61c7c49cfd4f8814d425296a6a8f84c2c50bf42065a7ea12c514218cab47aa55e152a128c12a6f51952284a95795f4f9ac3590256a3d6f13)))
(br 84
(br 149
(k 6 8 0x609430513222d2387a0a27cbb09556adcd77dcc43f5964ccfd1fa76add4329087768875d95e14649cbc76c8dae3f59608797a775120a91cc55b09)
(br 159
(k 7 11 0x7d9da8f113222fb3b55a9f1da3b51ebb094a850e06188a1cc57d888bec88c7c83a3aa123ec53b91f1054f90f110759484698622a123ec541b0c6991d3b542286262134344d1eb71f62773144509438fb426460ad7dc444187191c253ed7098c74426aa989f617dae47c45262631d1292c9f7116190f21ec325e94c256ecb)
(br 101
(k 6 10 0x3fa1e0fe3ed1f1143e762665e932268789dc749d8950fe479b4c7114a5f64a612b7087cc63a9493b4a622c3)
(k 7 10 0x8493551137a8984ed20e8989344df6b71264452e3ec7d9da8f22d6e47cfb44d3ed3021ea221d9a4d9891f3ec7da1e22c32260af30d5a36d76624c51384b1438894c2d062b47120d2605f91c249b8c14ac3c88a124de1e87518fb48cafa461c5f6ad1333ee8e4cebe9da46834f8831c44a8ca4891d1fb293b4e29308f7d9da66ac484b1556d7))))
(k 7 11 0x7da12c1162cb2ec3052643b4c4169e44d0f7688eb04cd4e5297d92d3b4ad28e12b71095c95a4692325258a85fa3b529414fd11a7ec25761734122687bb448982fb08f1026b5cc256e19a3b46184ab5a630493c145891b0928250982fd6b843c97839f6958d389c2483a2630e22cd1f6244fd282c10b155b360e2863350733182668b155d0448bee22087af9572f12a2c4bf2384b5e6a9f)))))
(br 88
(br 132
(br 99
(k 7 10 0x3b45293465113529267d0e63e952950751c485a565a26a246ba65152957689a92a7323e8cc0c3fa3e85d74fad70e23c8409139aaba8f2be7d9069f30820cc27105f23c833a8d747ce35d0d7388f3352552ead)
(br 107
(k 7 11 0x47c2bcfa56c8c18257d4d3611965906ed51c5c22eed428fa2147d10a4b98271ae88741430947174084887120d0aed2b481861579f66a9f0fa1da81214835189a934ad4bacc9a8a9cb4a69f48b8632ad2d13e5596f31a9bb5224ad3526b4d28e25933a9cb5829504f93717093a9cace209a8525418caba99c66a071a6a1632a9)
(br 91
(k 7 11 0x5753508525e56952a44dd290fba3c4d3665c0c1d4951f4821d47d2b87d2158ab31965484a89547bb65625476904c559c3c4468e08531cd44d50ab326242a54a9768899f4b325a1f522952a6530715a62a0e1cc22c7385c4d1e1039ba26c527ca997285a04954d8549ac3e9520fa9f23d2abb6584b9527520e628975ca147d18254a556717)
(br 87
(k 7 12 0x2151e4dd4f1722175d9ba3c9ac4d8a3f45d1f5363f41858b5d0fb3565c5c42cc68399641d361ac25cc68f08f319facb1031da6551847eba5d5ca6e2e8126a204ba41c3f4d644499bf4fb17659072ba40c5cae9947d4da7c8b847c5d964a445ceb45629daa9)
(k 7 11 0x269724a8792e58ab311723d2a658fd3b4bb1daa915a4292a1fa855ca5d67071961db194d5661da8512a9720654b2c948ed4b52a548ed10f899f66abb8388f107a8a6ca88811e47d1da859a8611da858c87d7eacc2069b0fafd488910ca38a14791fa245119a9f57654b2e2e9f)))))
(br 84
(br 118
(k 3 5 0xaad7628b731d2b51)
(br 102
(k 6 10 0x25242e3220e224a47788126891c44e29b8b917079438e24793f41c444d91f197db5c4ad0245c45dae9b22e97098a52b777a2cea24c226c73be668ba3ccab3)
(br 126
(k 7 10 0x3bd0b083b2cb377ccc246af3a88f65822c872c9d56632c9b9239eabd8b170cb8398e5b8b78dbec45d5e2142dcb2755983abbc4f91e2bceb1765c44629f69985b84fccd164cd5ecb0ea42acc40b162f19)
(br 142
(k 7 12 0xd703791e4d255ae3bc38a06d74f881bbc81b5d975104ceea959884d0af23d96c50af4d93e13e83167493bc37b2d1e651ae2ccd73988f65a56a31704ab1cb759827d068506398a55ae18e5b8930e68f6b88ba3d96106d732d3e6518e5b9ae35cc7398488d2b765a56a2fb2a28f8659675b45a167d88789577a2c639336bbee235d)
(k 5 8 0x18e6bc441beea1de6f8882cd0e4187147c46a31722223e8b8d68dc46a2fb)))))
(br 102
(br 99
(k 7 13 0x1020f288a622de93173b49a0fd26c5d0b44a5ca491947d064a5195241be5f33081978df41898448fb2946489d05de9310b3b52e46499c2c41c45262068920a8c9f48da228ca0d3ed7079598ef458798638bccd1e2268b0e689c5c419f53ead23253d171f65220c8f1378b93f7d9fc466668b2c93106b91f333890711ae849e2e45c8b85cc502a1)
(br 89
(br 119
(k 6 11 0x97d253599c644990b4587d13e852a23cd2667292262930344e534109f60aa22144f92e790854f91e1e52e15d17570794f9965255e6243c9abf68317)
(br 107
(k 6 8 0x6725ca0c3c88a7c26e2e4466a6f21e7689f8b97c8c929217198187d9aa0c82a320794f9f6221bc7f0fea30fa1f50a1fd273ca7e2f49)
(br 91
(k 7 9 0x49c1f4814fc5ca092b45e630f1f63ee4e2628110a40885206b75f8b97c22cea41d0a40ae49aa3245ced51e824d653132221da6f3ee26444fb938fb3b60e2246907521652311359e840a7e8ec10fa0c51240d462f49)
(k 7 11 0x811e41f4858887919d2728288cd49b5b0f240ae494837a247d216321f4859a9031304d1950a0ff2d41502544fa17f81ca49389fd04a2d7d363fc44f349282465da46488a32b98b885a3317232ed4bc3c0e61bcf29b8b9e64c43ccd43c8ff49558ed45c25e224de9b1fe2f494b893d2440a6a252829be933326a949295c86f25296d7c3c8ce1947d3fd4496cd693173b53f07))))
(k 7 12 0x41c4491f17032a449a8479146fa49e441e9219e267d8ba6c147314d8ad25e44e7e9b458ad1179f92997a6e061f51311eb9094c4e82768650de89204899f62e9b4f889d043e92e48c5c94894c4d03a4a2ddeb7048a6ca4a8e624a5050488e63cd24fa2148dab6419f66b11030c65070314610b3340c7328eb6204850228de4d4d9e4134f255933399f693174f88ca7c27e5287d044f92985ccc99c5dded7)))
(br 96
(br 107
(k 7 12 0x4450f40c888758588f2cc8ca229f30ccc20cef204950b326ddf1112a429367a13641a7c10a9f26e82b30b74290b398731be4e9596840a6c10ab3379069f0e6958ec5c44488a544f96e4dc5cc79e851e4ea892b40e669f05453e9b398fe958ebec45d366389b59842d8e59a4c81a6e322dc91823e475d579274dbbcae88babf5d4d95d49ace227d)
(br 89
(br 119
(k 5 9 0x12721442c5c85a2e8b9888522f5d88cf485a3215f45d3649d575d889f445e3222e559f622fd)
(k 7 11 0x283131518e8857687596d241f6165452d8ba547d9da2826f136939518e9fafb10aed838328aa8920417e4e8ca144d90f3ee4e888a8c752d8ca562e9f12610545c3937c2c2e8fa7f4ab1c9387ea047d2143e8671cd124291722f4140936b626b1125a4b5da4768f41899070ba8b1267d25efb0ce42ce65188125a9ea153f1720e89a2eeda488b24e8891d8592709a88a167b170859ebed2ab7))
(k 7 10 0x889f48b0fa45b1c3ec1c47dd2495a8c5d3e0f383c0c42d233ebbc22c9f3c8650df4b40d0248c40d4481a2cfb17578458bb49df644dda9f23a8cc0c0fb23ae87d81bbc1bc769951251c1ce630b4090b22642e9257a2cef3e93127afb2467d4ac5d6e9b)))
(br 126
(br 99
(k 6 8 0x4790620c2a9be827d91659147a0a04799f65462e1df5d10b358888d9f425cbe25d07173ee5249c4bc5c978492162e8329e2065f133be82b3)
(br 119
(k 7 11 0x1173e98b414a48e84fcce2e22f359491b48d2724641c5e22cb0c54588b26a4d622206331710288a325453b13d409123cd6c458f22acce2f4159a5c2ae0691a322830394891d76224a488d1c99a8e94c8d16247111239e899cf6828ca2285035cf51f9189f99a5e2eaf)
(br 89
(k 6 8 0x2aa24812142f8815ca5c3e90abb1174f89ac5d414bc1c379f60ea429bc3abee5e4a4610d64ac62d04be858b88b1021d4ada32812f8815cc5d2eb7)
(k 7 11 0x32cae89b1ad464bb1432e22314a126e8f32d0a26f2353d2eaf09b314cb4656e26ccb2a31957a044645c894cbd3665a2d6e26ccb4641464dcdc8cc4c358fa94a32cb8ba2d5f030fa44c445293eb2c4652993bed6e28f1d0fa32cbb7dca60e2bc23f03578915da6c8f9f62ee56246228cae47da7a54d2340e8e40e664f43ed162210651dc503948858cb2e2e9f))))
(br 150
(br 72
(k 7 11 0x43cb735cde9f28303216c7062c0d6e63a2c1acb76285796e8127d7223d1f16ed70ab26dae65cc52a32c5b8b7658c76ba24b923e49cb76b82ac8f8584dc2e4ed72de62952ec5c638b9818c710665903170f395a2e35cc785a5662ed)
(br 60
(k 7 10 0x1aeb3166c722c4b88f2cd8e5453e2bccb216b3458cb3144d9ac5c04d4bc5d661370304d4d98b17578ad63863c4ca18ed93c1c12eb33a916252a3accd79398b17a482ce0e87a1c8fa262ce1e2ccc783aac8faae23eab97859984b983c5e6b41)
(br 118
(k 5 8 0x11749c579ae639670b23e26b1f49e0e878b727cb389d0432c40d849f2ccc319)
(k 7 14 0x4d4b331d0f16663c4c659666b8b38fc0c8190327c85ace0e27cb30c3036b9191ae50c2d8f3315e23ccb14197a1eb35b893c4c8993f4bd670b63a2c9e94662a1693859a5547095599ae65c9d0bb48c52dc9f24ec70c725e1614c4d17d0b3144bade929aacc24ea163855c9a2e892b35ba565228c59a5c32cb3409863232cb335c59ca547055d3331acc9b351966b87f4a55b20f4759adc0c29759b168317))))
(k 0 0 0x0)))))))
(br 118
(br 102
(br 107
(k 7 11 0x479371742c21c9338c645490742d8e2a3312849988591e9510b4a95e62918b84e61731232a923e2d64d91f318b87187a45f2ab08ba45f241d3e0fb98c5d0f24c98a1ea34a84aa447154adc9884aa844b52b31838a12a331858a15061eb3)
(br 99
(k 6 9 0xe245c98c1d22b7094c1d17139b1a3696c7d22ab11938aa442d174081fca30727e37c2c8b93185a052a20552b3)
(k 7 12 0x60a6c50a622a3317ca32b301ac8f48a7d7222481494409822be613066af908740ce44bd1750c6446d2b3e541409429759c3c09b48a629f5d8a90fe54a844ad0625a8d9293f46c95cb52b3159c1c43d13a0887a268f1f2fb48847be50327c3e6262534742e072f13e81c1c989314889f22583174d83e6321b62e83a34a921f4121607f28a562e83cc445c96c4d0a44d2515f3ee2f3144b0566b7)))
(br 96
(br 89
(k 7 10 0x10713f0f1523cd364f932aa8b71e65ba6ca8a7cbb2f2124263e3e5098b8a0c7483283258392587a1c858991129f21e1e26a9f8b88728485a2e87a256ea311722e9b10ad34f9171e683a2e9b2be24e970b12f4d612a957887d2ca3c0ca125a8510f42be49788f9a9414bc43ca5c1cb3350d72d42c256f13)
(k 7 11 0x11345d769f0ab7c84c956799de0612d89a7c96a3a92c0e0e1e42e9257cc4c0df1f40a8e2eaf1090faf98988bcbc8193e4bd277cc4d0a45c8ba7d12b721642d1727241d17a49f2ab3c90345d0e5351721e5ec722623a92a26b781917988087549d64aaf06b0d65d96addf2a1))
(br 132
(br 137
(k 6 13 0x51d7609930a14bb598a3aee0e2ccbb8ba7c4695a45c26c8d8bcb483a2f3522e166a93e50311a54c5e8a45d0396d847c88d81d050248abc54856986822e4951f48f31522b7)
(br 151
(br 72
(k 6 8 0x31c4789fb16724de52d720eb9106126836b9032a58a06f21d8b17658f91298fc0c47a3e1b4d7175cabc8b849b5ccb9f86ba565234d1eb7)
(br 152
(k 5 8 0xc712e6383ce96d7518c71af4b4aacc4690a25c854aadc4c8598d365a050aaf)
(br 160
(k 5 9 0x102af26a7c902b3043a7c8fa04f223eaf2dcb327cc730ab44b96e0933a8b379a055eb9)
(k 7 12 0x206639a6b718e4a5ae69aa432cd75184bc6566638329fc9b25a8ba346394d8bc655e23eaf26ec726c41a6ed7548c769a045c95a21eb321e8b94d8cab41bd2e4790735d0ec554831c9bb5d5a53d37579671715e2bdae255670f12e1671757ae4255668b89b90695aa5ae15a4d08f54a0c9563c650212ab708bb2cd3256d74b9374658ead0d64d91e20ec3629194dc21ce6799272b6baa4e351))))
(br 81
(k 7 10 0x5b91f2b232968b7958f342d02b31f242d6610f03172f957c7c2366a6588d2b4b9958b329625ab3a785ccb5458fabd021765bcac0dab996c7d22254cb98c5c8d8a91533f918958784ac8e3e26a6126256c79d2e6a812629a935548571ad1fa5a462ed7)
(k 7 10 0xf98f9518babc2bcab7c952d710f599321af1954812f1f63ab487a3e1e72b6baa4e2256126a96b9670f0c55788359c7c2dd362a5ae59848abd9717a5a1c25d66429762dcd7a58639aeab10ab72ec4aca5ca5aea9389021536baac27e2e87aec8b8d7a5add2295))))
(br 84
(br 168
(k 7 11 0xc712f29279255af0b18a2b5ae1b5255992b0f2361af3787be42dcb3978c726e27df717818469842069fbed0e710af255220435b95e75508c72dcc338cbe0f2926e42cf36b9f63ec47c3e5611eb731da61ae2cc99926d797a2efb18a4ad4234d1e24dae11f2f495670f4391718a4796617d430f12520cc23cd02d751845d3f50adc7db1d2b19)
(k 6 9 0x7187a27610b735caf15e7550c945b8b72be0606b8babe27294645986b40c479670f5784793659c2d8e4bc59c3c27c2dae3146ba552339))
(br 72
(br 156
(k 6 8 0xc64157898a5556d7137579563ccab6bb1c4ad3e2acaf7cc3c6390f1f72f5b84be3eb925e1732f28e3e9b32d5f03)
(k 7 11 0x12b1731c8389f18aaf18a5dade2f1323e2565e2bc314da4aade27030ab5ca0e2dc4395735898b72acd76390744d1f15e5bb2c2ad5e5b8d61b63eb916ea181d0423cbb2dd2a2558e16e27d769583cc42e4a15796e284b92dcc70a157956d7858b726eaf23e2dca347ae42555657b5e1e09b65aec254a36baac6584198d0b50851dc43191f515cabc40d2a51ade2ef9))
(k 7 13 0x40d0f0b32dd2b3110b4a9ae1a6958790343c52d6681a1e4d3155e810815789f2dc45d0245cb2af658af28dae6290743d134c44398a43d1731d49269076594189a05661a6810b32dcd7858b32ecb783cc52a030b4d3e28c956bacc44d6645c819a67f4a90b43d377cadc8988cc4e2e22741818d70d747cc35b0c3377cabd421177c9c455a5487a0eb91964d95641d0f44d5e15f035cd04f32d))))))
(br 98
(br 84
(br 107
(k 7 8 0x1fa6f136f31165787ea4612931177ecf48491da89e47da1213c4d20e2e3ed0922c99a2e7da124f55a1c8ea3287932284ab11d87a1df64a49121ea2cc450923518b88708fa4c8736cc443a4679a2e7ea4612a3)
(br 119
(k 6 9 0x414ab21cad3f42467298a641bc98a1d6624c6f6590b24c8757ccc227294c5564c56622c479675165c5c22cee3f67a4a48ed44f211d3bce53106f8e88b8bd460a071a8c1ca29fb1727298c3d0ec3)
(k 7 11 0x2122124dadacc28ea28ea7a0e28b12309498791c586cb23a7e861cdccb98856cd456cc613072a2546128982cc83979f309438ad1054f49765b0c8290e21d5b09878a88fd508874dccb98b0c2b66a94c260e4a4358771ad0f5b2061ad873708122c8f3190f1311e4c498a055a7e9379ed3c9ea0a89c8c425291ae5e89899a6351828fd9eb2e2eaf)))
(br 119
(k 7 11 0x26ab383d0461a2e30d17a891345e82af00f317a0a5d664c421e2741558a0c5c8bcf415717a0c4d5e0975995e8125e89a86728508bd05665048ba04a15b85065eb3113a0aada64f450a831357bf444d052067ea262673982c8c1f440cd782a2e730b24652c876588544c877ec5d5e4e49cc148ba1d6e91)
(br 89
(k 7 11 0xa09967e92f84830ea29889a9e6832d0a221c43cbcc30987a5c1ae5a25e6125e817e89798612141449094698546b7043d130f251a2665c5e832d020d1346cbd0e21d077985691aa325e899474128296b2e2f0930887b0c87a0e25ccb8bd0443e72853f502af)
(br 124
(k 6 9 0x57a04618c387a8447d460a0cbce2af52830abcfa146b70871272f44ce220cd744cc2af468ad996d710e40d2632c91a5ed74b9c55b09)
(br 129
(k 7 12 0x6d97c2432e730f21251b5c518a10c350a8dfa4a50521e97a2e23b517da8d2228c4bd2e7103b9b5469184adc899463c8a111342a06722046191611640ce65e4e626a17e8fd089c3cd745a67394884991a6d04be2e8b234c241446cbc156972349397a0a7136d4446846a2e5a2735d20a2273932ee32d36a4612af)
(k 7 11 0x9151b5c0fda0a12a330913216a348adc4252e2bafd508a799689d0426f512b699d065e82a2709308369fa10b36a8e135d48abc3f4915b8418269067961a4626c61a5c89a45972d099c4c978cbf55e81))))))
(br 93
(br 89
(br 96
(k 6 9 0x1855154c5d0b10749883a4c8745d5221d0f1e685c1d174cabc51d3d24a8925493a661e1f6891f69528e9983830c4c5264e9acf426a644f6929295f89892d04ad9bd9a8911944a7aa8a562e9f)
(br 136
(k 7 9 0x41c7d21e83c244260e3350963846c2457aa4cda3a4c8391f41d13579254258f0b13d87a127e86124a792be30c1d9a9f0254f230db51a4f41bc8f6395e8d5491327a89a7c89abdfa18e2e52e164791853e8d10e21e790a3514fa559b17)
(k 7 11 0x4b52a2561208727e2e95668871f65453d8ba12c720e8babd53311f245dfa236122348f4f4a323a8ba1d5222e9f6690f41c838f920e8744ccda3a4c276f9879093f60e9f2266384ca1c4f65a84a5e1e83bcc9e85913e8917289cd4f22361223c89a7dfa2be929729f66c5e8261)))
(br 101
(k 7 13 0x3ee2682a7ca90b7818b77c89f8f9227353cce52d0f248cf44f4a348d443ec253e4fd3d544919e6af15e414fba8a12b754c3c254f3818a89f684add52415331fa84c4c4caa244e53034fc1c1b4954b891254a8aa56e4149111a4f522f9037a44d647aa55e1fb1311182a2733227291311e44aa465a5492d515fb3d109b3a0a2a5f699a060de911f2548da6151d453f17)
(br 92
(k 7 12 0x819097c90383848a562e9708523e4b62e917cabc1fb4789896a7aa8a44a8c24504c24cb361e3f489c244d4c288b360e01bcbb3d4151348cb446c249e89189bf42e32d9486b47c8fa08910de7988848a0699c7c488c28fa8b362e9f)
(br 99
(k 6 8 0x11f2125ad537da7c66a123ec89c2522b71223e93747e130b09e99b1f31889c7c8f4396e27a66d7c89bed3f17)
(k 7 11 0xa9079a35177c8f31e70713d91c5d52af0a3414cd4886f3ec46837b3523177c87d4aadc4ce26033c151d4ab05f68f8446135f1fa222958491d4158230606fb83909244919f6c1212608c144889246a30520a7e9453f4c17d833153513e4c1998792a4928fe4aa442dd2ac191cf457ea62544ab06668193d47e46cd2824889ed4ebe3f49eb05f65047e99b1124444a7ac191c4e2e9f)))))
(br 133
(br 68
(br 99
(k 7 11 0xad1569c844d67331dec38884758699ce51350a1492aba29697b5c779336b9765a44c955ba448bbf41ae0e77a2623d3644c9b04f498ef1fd8645cde95598494ef599e48f9df1355b048b84ad441bd2b3106f8986f30ddea15983dcc4a125d5acd)
(br 91
(k 7 11 0xfa911aecd24a6bc0c23b114598653dfa18692d4492cc59a23d0f1bc53d2569a1f3b0c39fc1489aad82b31114586d2ba7d4889b116ab60882a5236a2c82848a56532515ac366bbc41d427e86ba54899466d3f5220b336a0f511664d94648cc59a26c3793695334a32a2254a39689b66c658317)
(k 7 12 0xb31a63341e65a4c59b0f59a5c28445c450a415172ac55a3d82095284df1709e9766847aac464ee59b3586ef0ef0fa7788b25295093cbd4b3792713d1e6d3f62e91559112843bc9f2d3f4256a298898a52ef50b3426506105334de9b265de23a991fc8799a474cd98a226f4ab0566d7)))
(br 58
(br 99
(br 80
(k 6 9 0x94a6317262c31373bd873915d57a662bd331571796a444ccde6186b56aa4578530e66f11ec396889ce5313eb0461a26fd)
(k 7 11 0x4ccc3122ab093578cd12222ecd98a2284a5556d707d33522214cd12a66a456e1393ea455e3f498b35529b12621266c451a24a8b9873d226fd24a30a3488a62cd54866a5a84cc466c440ba6f34e7a1864f34e5ac14aacc4443dcc492987395493144498c149689b23ebe9b9a72f44e124444d9163dcc59aad))
(br 119
(k 7 12 0x5cabc599311433957a1448d1e509314a9051733d44c9e8b92849b82a272d5790544c9508b2e9294c52b2d5ba4426ca8b5c25cb79caa2b39e898a2295ae8256a31916650ce445c455aa90832855e2556e04ac469682d74262a8d2c98d743396f394acf44c88b11e5bb0d39106a5907379cd2b2d59b044c4c1093a8ab58618731272ad13183a6d6e1264b503511394652ac120e1bc8b6b96e4bcc566cd)
(br 107
(k 7 11 0x54adc137053189b798a941abc66822e62cd548cd2a44f4cd23e623353d94a5522ab19a4250f5b892a521b54996c155f0319a15b0909596a44a908b9888b8884acc522cd5592d1533d0838b8ee3cc54a0d172f182244a196c155ef912a4249e0f997a0b093f55e29311236579173d15a1fa56d26227914295548932848ca62a4a641f67a22c7396a558217c9488b7ca0c88a5298a559ab3)
(br 91
(k 6 11 0x113284495099790957c0c2bd3612ec3838c125b094a627171439784119b0f34e7e3062e08b5186f4acfc12b514b63294a6317368254de69cfe0e22240aa45494625a6f52c574fad34ab0692b3)
(k 7 12 0x96a5582b30a10a7a12957c93c4b4fda4c1d669720e89861c1d424d92f12d478fa152ad8488323c9b9f851c24ef1f7c84d850d65461726b1095c94283081246129b97c7e0615c96a72f909b2bd1c24b2f4f5f29709325a99ada4a265092a4ee4bc3c94a5a2ba7eaa4c1a4c1d662a298ab43f5422a298c255a2332f4f52928a84abb3159d3c13647c255a184fd106c15088f1169b489762eaf)))))
(br 73
(br 119
(k 7 12 0x13917351102308612261860a30e7a819ca142562240942050c15139cc7423cd7398ab9ccf48ed74ca2dcc73daa45581573d639f55e5b8b75097212f559e44f4fa36c15ae9102860b2563863a84ad6189dabe4960a812a2989059c8d725e52a15986d0a9388ad3090248c1448ca56ecd)
(br 99
(k 7 10 0x2a4c11526099a2a5871f24a8292b072671313747e7247d9a08993e722dd9a913e93f1571f2733784a6c1fc8f9d9e61bc4699b2512b0954850933424ca24acd48cbc84c7d560fb39091949ad0557b5c3344699b2f9293f898379e6c107997a7ecd4a893a3f250c13792f6ba3e952964cd1f55c4e72b3)
(k 7 11 0xc250a4a33572b30c12929759c1c09731be45c937038fa0e226979e682d1c7ea5a60c1d66af08297d424251e213131824d90989c15f28188b21497a1f3925e8792a66830b3652335563060b4f59adc4a99a19a633cc244f24cc8b66aac18c8b4896e5686322d5f057c8c12dc948710ad9ca04c10fa9182abe061ac951e4358f21346d4ab04608c240942cd0af106929e450a55521253fd448b6699566d7)))
(br 107
(k 7 10 0x22e951179e88b917379959aa907b66ab426c8b9e92a26d5221266db4849ed5ac71033d9060fa9108337aa477a2e3cdf2549e67a2b4a113d2e93d3ea447787b246069982abc508cd5492ab711a25c8d3788530446cde5baa4549e67a2860a2b44d916a92343bd17318ef37a859a2346f2944b59a24e9e9bd8243d2d8498c548b766ca52ab3)
(br 119
(k 7 11 0x2529945c4da2f3d10631932285171f436a655615d4741cf7050af2064d8e6a91053dab450aae4a20aaf11e4daa41ee0aad99b1c1844f9690512f0cb3d8b86d829bcab5483292b3d14245d2a6f27aab60917234630a12e60a4c44a943518b8a91848b98e83a86526f66acc29495a890a097cfe624a622a8a55521114f54a59a55822b44688d4aacd9ac3)
(br 99
(k 7 10 0x12569cdd1f07319b298b92d3364b070c3978309ecd39b8ab11e79254cd8f839aa4cd83ab426a7a529093d89c8912e891669f5569b07d60898a3498c5d0922e61d249a45c2853d8bc148bb34be0bb2f15305102889827911a50b364a234a522e668fab70f3408814688fca622c327e4452745c82cfd29bf8c14b4cd839bd2ab3)
(br 91
(k 6 9 0x4ac3d3708b30c39a1f4382be51722f0704ba057256826a1445995521b5071532915217d4f519315459b1746925509171a630d0982a2f3f14f8495266ca52ab3)
(k 7 10 0x88a54b961a4a1f48d84acc12b5134cc11114a54969a5d6707079be42e6124265f038f8b68f2f34156620a619dc3195682be44c92f4887b5692f28d3641543039b94f414284a937ace0e47d071fa2a55a414a3508a11fa1967a8129451a35674f2120c28f5c8814d8c15982067a9b489762eaf))))))))
(br 143
(br 68
(br 99
(k 7 11 0x85045cfec366ab46684bb34c13e8a525cc23ee76214fd0c2cd1fac149888bf4c112acd1137e8a125d9a638b877a5a851dec109798a8250b3586b322e618c3a08c30c38894339428fb1f414e2f2d488fb7e87ea06871033e9872f05388c4d82ab)
(br 107
(k 6 8 0x15151b348da5a445fa3f420dfb17519335043f5de4ac5d9ab31fa518f93bc445fb1748aac6684f9fc88bf5064a8445fb177788cc0c889fa3f4cd8cc5d46c1)
(br 89
(k 7 13 0x10f3e52f410a0a5dde25cd312eef4c48984bcbddea196a1477830a8c77a2e97a88ef88bf441d174b861ca4f903f9bd5f08d18c55aba5697a891317289cbd25a0c5d3e12e43cbc97d0443d0ec32623e6a22aef9a0c5ddecd02ac749399aa0a23072a24da32445fa4659b174f881a1c618fd2835d43c44aea5a545fa66c5ddec1)
(k 6 10 0x9f09b265725683cc440ae3ba146da0c4cfd55bbc26b414b89727cef4298201fea3174f823e827f77ab59ac3))))
(br 99
(k 7 10 0x304a911154b346095289d1c5495e11a9991166aa5422234f227391525059b25599842bc48c4e727e85465e8daad9a2a24f66a69a327ecbd827d226182a5234a91194dd52d706146ace5e15646cbd114ac2411a7e91166aa5421fb5f2068c9f294894b3622222837ed3c9288cc452a40d1177ce566c3)
(br 107
(k 7 13 0x7ea12b303abe612a93044f8a93f566af077a455e2cd82305533d0609e72b59a067784d8fac1157097c8a8ca4f925f092569ec455279096a13395989cacd824255287132849030f34dacc84a228ea7aa960a545483092f54c255a153094aa8c48e1e28260c8c4a441d0566f381855be4a915f998c11e68292ace22cd)
(br 87
(k 6 9 0xf928eef09194a0e9f1259eaa40db2f819f244c9ca228754ab4979e64a53e779097cae4264f32b8549fb2f4b9472a2f31fa929732f83854cbc30a229e88344e5e798efa3ce50eb3)
(k 7 10 0x46d52848a92e4f246d9ab30a96989512ac1084953252e69e9759c1c6095f66866ab5a60fd608ad54c1d869f11b133394389299c50a1d9a4f4cd1fa88903a0cbd2e0995cbf497c45a63f4222953b90ea915a4a52f54b3586ef)))))
(br 119
(k 7 10 0x44d110c3504f22e4af2ccc250cb49a8da41450c4e5a9122641d2f44d1a4944e622c39e889a842852f818619c4a182d463aa9091c467a2e4d71a6a1142444a15052eb30c322d42a997bf4194551f54218ea18d8a1818a10c315542a9828c72de26cd)
(br 99
(k 6 9 0x1c4910cd489f43892254c24848a7bf44a952cd888fd10692aa4cd1531330acc33622334c24bc8499a91558915790719b1120f2542552d71fa1f49566889a342ab3444d1a66c942ce3683b0d52a1)
(br 107
(k 6 9 0x4459a20e82a455e9f12266882a455f03041e565265e977ea124459ab30389431d33606474fd838a2a7f3d3f491b36221c4889228d3f612a9)
(k 7 11 0xa7a26cd11b7da129faa56644491226cd1f659bf49295146df6a90b97ec26562cc2a6a284bec3892250c4e0640c548cd22d674f26a244a981bee4eb709ab0c4252eb72bd3e212b72be064b5513f4285fa97598929874d1962858640df71d14f46c2450bf55307)))))))))))
(br 96
(br 105
(br 83
(br 121
(k 7 14 0x1fc2334f82c9c09f2b2570590890c2463c2c8ca72254a8a72815188ece67a4e6430d9b89ebe4466564f4c57cc164ecf23a86a43070ed5482a4cf3b672a3062d6e73052733d8693709bc65354e6ce86a54aaa8c48d2d86c149ca462964f3d7c93d3b476c9c2866ea990c3c958a30932a481518a54ace61a4344c972fd13a86aa6431f)
(br 79
(br 123
(k 7 10 0x4e51343443837a3d571105b47939959394ae1b0512191891cc5218792b3ecaca473182a6490a6289a1a334409130d4841bd3b4796e91cc60a1443aa844ee1a6699622a91118f89941656534fd436761264acb639a3e4709)
(br 143
(k 6 9 0x1094448e844aae2219c425392d8e68f91c4c8c8266273921b0911f1991a54898992a489ce4225fb199189d2843aaa622cd)
(br 103
(k 6 10 0x21a4359b572324ad0f49e4242493a6695be44e61a89828a3c8c88a1b27042d56570f6688510a44d1c732ae2667105336561de95b3646899111130544e4e8f)
(k 7 11 0x4143e4a982c6d132263e48f82891c344c5530514d5b8818681cebe91ade0af99e91376c9c4e521246cd86a2648c98a1b570de91a3e0a22647c1423e0aa922248e1a51c9199c8f89be67aef1059c9358891d20b31485115493b51c4090b5f276afd5c4d676106468f0c3afa0ab77c8991f284c4c6187ca435b44e8e87222908657cb35db0f))))
(br 135
(br 84
(br 67
(k 6 9 0x4752b2a73d26e142f90d7539eb0c4847cdf48da0e939ed1c11f3d42a6a436133b26e23df207b3119b199fc2c84ad21d46daa888a1542ed)
(k 7 11 0x10511e992729a9194c51f9f83151f25a66466f23219b194c891c84a1464ea19a3153136cfc86a150982a4c428908fb2867e959d52621444c149e93977a569f9d4de11d3b4ea4cc849dbdc28932464eacd1319fa570541b0c3489ea1435a3c8b28825a1486a564e44b9f9be0a1666f23288a132b09537c84eab7))
(br 102
(k 6 11 0x1f6324852b67935768a9a7635bb45b927470d6a3b3ceef916b43986ef13148532858919bc9321d0b26aa3a7286b3df29513f85844bb41be7f0b5b8a127556b3)
(br 156
(k 7 11 0x10aab0ed43885558ed5b8892159f0d0ed4c93d50be46189dbb50e67842b3e0a214768fb617c87d21c7ba7ac377a044ee1a909f2848a51f489b166a44c285f33d21b0542a2c4ca0a0ed9fc2d0e224992155610e8527a769043ee7b5f1431d5bacc33ca3cf5f219f2d1f33d2092d435090fb678fb9ebe6be4ca3a95)
(k 7 11 0x8926443c451926ea08cf9a9239ebe433e1b092121352e67ab723284a1d662ac99445197787b99f0546444d3576c261a21a96b3c96d1c4aa0b0b25689bb4a98879d86796913446473d7ca147792386a6a88876c85324857233e324850d4f43693a1b5225ad4d5847b3520a5d48994a15c8747da67a8524253d0d828a52468f9e9bdf327))))
(br 142
(k 7 11 0x4c4a147c50b1c839ee5099f2120e638c767855b1def4908f99ea13b890b3d165990520a9323eab226cf63ce447d669910b9fa4e12b0d12ac76784fcea6f30c338eacf21aa38fc644360e31dee3dd0b4783aa8425586c72163aa1b0711e868876293b12c859863d988931139c9d542f79f84c8eac3126a10ea51c663ea9)
(br 72
(br 124
(k 6 8 0x869f66f11695a3c44e16c720a4350e55bbc93a1229295c9e22143278593f49d390b79f92b4e5026391c9aa429ca5626cf)
(k 7 11 0x848a14164ecf2722de12952225ca922253d3b6724150b8384ae764e61682a04439ddee3349cc2c19b3b3ba4cab8fc344247ba2682ce6163dca7c4c3dd139cc7d5622682ce489c259ec71328282261b394450e11636c441750d9cc15561033905d3367305127448fd5c87d9cc459eef))
(br 65
(k 7 11 0x20a889ee8dbbc2568f7b8669dc66aa4c78f91f20ac7a3a4c256a98289091166aa63e4151113b8fc35ee0eb213dc5493b0563895c148f90595c45dec31667b8499199faa4b38fc2c465f28690918649903054344fd9a2253977c46562730d0ee273637798f118f851dde2058f6b8993f22e16cf)
(br 58
(br 156
(k 7 9 0xa91668512a2ccfb549bc4ae0a1bc88a0b3f54bdc44e4222289d24a17cb3c126cd3b55223d0b59c7c89a228292733d3f27e67cdc4fd9f1315d8992b1f85b1c12d4092acf9192b15667c9c19b6b67c4c6688b238282255667cf622ef)
(k 7 11 0x47c41e7e8faa424d5244b1c89a3e9394991bbc23e9563c24899137782564b1367be4445de8d84ab3e26414aa94311938a92842e4a937c160e4463f212228491f23e0a937c160f474991122284bb56e11977c15863dc2561288c7e4624713424215f224e9d3363284c1422eba1f29d3089d1125cd764e225494f50a66c459f2b))
(k 7 12 0x47cf7105a7abe1332323288cee3e9310577b0c7badc1f32786a123e5238984a8da892143e519a6a060a1f45ca0499a254b15d3b5032733484a668588b3c55882cf4ed20a416174f93895c147716e952bec77b85998f0b0994a98e9309aa14995988563aae3e25691b0dde224991123e888a16cd267054294a8b0fa42912c72425192d1443d898449760a8128e464c785893c35137c8932048982a559f39))))))))
(br 103
(br 92
(k 6 9 0x30d134145b99b190c387a0a49c88a0acd45c843cd265b89323c9e92790a2d4a43d563dc7720c9bbcd370d02e92786a4cb750956227371e7274dbe44354244488a453626488a4556ef)
(br 80
(br 124
(k 6 9 0x5bce6564ad3993c34496564bdf62f52777c450b0c33b4619db374184aaddf70f0ba2668731cae93b2788830a7e8e1f47da74615b848adcbaa4a52e427727ddb13)
(br 140
(k 5 7 0xc723a44c5bbee5677a544e99b210c351a424459b0d)
(br 156
(k 7 11 0x91a548e99b2109bc852b41af43bcbd9183096ebd1472dcc516e61aeb1e3b1311f44d8f0b09ea2e42106c33ec3ee271d6391f25631e3e83267135e820d86bd77c441851f3ec8f9419bbcd2647c9ecdd133ec9bbcc8fa270b5289ebed6e2831f1ee832827dc4c61bbe230d)
(k 6 9 0x91cad0b0ef91c343361e3b6272124213f278685905d44d7493c850d6392744ca599a8308313ebaa5a4e895e88b1127d25641b0ddf11))))
(br 98
(k 6 7 0x13912790a2cef1161171d4d90947b1c4366e9390f49c997c8f94342732745c15dea321a7c913639deab)
(k 7 14 0x10d2730529486a3227b137c9273de0aa3109488fb23e9cc2512113134c9131e72b0998994186a133712a0f57af723a1393e52b3bcdf0513a449db11489e72751876b1c24af77790523f0944d8e910f751d1f44886c9c3c99b1f28e1f2852264f137684494749ddb134ca7d5642486bb449c45231113ed0d4588b4958f1d0f7869de830fb3b6723b4f23ee320e32f0e2ed84a7c8693784bcd4a9b))))
(br 123
(br 79
(k 7 12 0x12121a82ce488891254792a60a7d84d4c8bd0995e936121560df410f6655ec4449d2f888ef91c151244c9924648626ab76a6c3ee3a3351d988ed9089913f30c742a5db218989d8ff3930c9c984ed8685e98490a1a3bcfb5e9e476a1a1857a8917a618899debd334c227e7576aa622a1)
(br 119
(k 6 9 0x1114bc20a6f91a6c88887a72770ea828992f4a9879be46a313288911416720fb41494990a15ea1b39488928fa4cce61eab2725c843d0e41c4542c3)
(br 99
(k 6 8 0x872169da94ab082a4e5e47d2f55a6c2a6428584996e90aa485a3e7d8ab27eb789ce63a21c931475e953253ec41b0e22a1)
(k 7 12 0x20aa326c618b921cc351850c750f559dc24c874d8415263fce5460a18992b7dce5095ba5441d8610687b0d13889da226a36282ccfc23b079f905426572f4d89321c76aac13282a4c82c8d363b55659216834787da4c20a6b87a3c908fb869217684c67e90a7476a1430e0e7d9d63aa15baa455892a271143892c1cfb5b93f10995cbc338cd489fd36bd))))
(br 119
(k 6 10 0xfd2728cc8c4f8771bd25558ab61c444c9194458621c82b0c28ef9898b382a7e669d06f9184cacc5494683a361473989cbd0e26444d2382ce40fe273054868e77a787cc9c968fb39a0c3d56c5)
(br 99
(br 98
(k 6 8 0xed4390742485a12ed49aa423e16107979ad2608f97c4d0e79a9407976c7c1f65f139c92f4dd071db1f117138e9e6ab)
(k 7 10 0xab0ab898871571388a84b310d4467626c7dced3e4455620e930bd41c45862ac7e92588a129320e20e22c397c7c23a8b8983ca271183886ce49991f928751e5861d6271d478f942489a3e494458fb1347ceb3912a254a13a9492a5194ec75670b1264f888cbd0e1113cc7d562dc872ad66ed))
(k 7 10 0xfb30c9921a8999a8928eb30755488faa6423ec8344df21dc1fe5e87030c4d0e22441be59b4759bb423ac55584752b1f61859c761707087aa49544d1e1531d838a79092334f97ce492c7419b194969f0f5989f22644d0f1d642a906b24e564f9130d75f9791387be4ad8757da1285889524a93e509898852252521266845d1c439ad531387acddab7))))))
(br 80
(br 124
(br 118
(k 7 11 0x152c313f485528b810ac390aa61e93a9c969221ecc315287a393e0834dceaa925b0b242c58b89bcb44290390b14909452433d42aa61eaf11ea3abe44521979454b62e21d1712d8d98d2257d2f1279ea8a96c5d3e49d414444295f2d08f9b94710a3ed16262154f2187adc3ed135b9114b6aa50c5bc4d0322e8e5152122f2d9588550c96c9d3e10350d133badc40c31a1642c506b27e2653c9e1ecf)
(br 98
(k 7 10 0x419171715e53b5c45a1e7db3c539f68b91731adc20e2e7db1c4991631cd72268ba1c8ba0c5799e6ba2ebb051e649dae2bb27a0867a1e28daf458c92b16e53c3c24c7b9fb5e429d03ed9f2b19e63bcc538fbb4c3e7a4cc63bcd2b16e91c3e8213343d1c79b1c9385d4992744e8ecf14e1fc857dade730d)
(br 78
(k 7 12 0x93a0688a268cb3ca0a42968d78cc7c4150f44e4e43cd718e6bcf52d8595d4f46393d5388f61c852d8f84389b9bd4689d048cbec2562649d46a725a9088f21e32c367d7c8ba1e152a712d8ba32d712643b1e3e166a735e164b4618c34b21485a330367a0c4663e9388ba56c37784dcefb2a9f4714ef3638950c30507b53d3c908ef117274654e5d678679269521daf33)
(br 103
(k 7 12 0x15d3e92521f395ea1a1194996e954345d96984465392235d3e9472329312f8c917779765a14e7dc457a751064398e43d21a39131ae7dc3cfe1f65d1171957a3ecba35cfa4f2223ecba854d826c8ba0c45b5c4ceba47e72a7b59748f8538f235ed6319765a6f446160de3ed2c89a1443d1353a4a4350f44df73912595a2645d256b9f7035b8a70d73e8b75390413f131135ba8d4f5f139b590549cce4f3d)
(br 83
(br 158
(k 7 12 0x13927ca3a470f11743ceabd105918a289f246d790a5b5f8b891a8e44ca3acc8b90ec31750b75059a14cf5f87adc96a1e35d0f54891a5b473cc9ba0ad7ae891b5d0f18f1f9cc2c3ee26878fb414585af2316ea3c3c821eca30736ba1e9c96b5189127e26b731c5b85b8de85b5acebe21691ce4f335e6727)
(k 7 11 0x4348b9af192421760a534bd3ac9c8c86f0c2bd28296ad69c9760a17b0591bbc5e8ef2e844cefae9f489a229ca42bd14748dde93cb4ea3ed234b449a2291aba96a8c4e57a96d6448e4aa08a93be731330c7c1aebd92887a267d2f68a247130615ec16722cc950c79f9d65b0b))
(k 7 10 0xc3030af55293a32c711143d5251d1143e4e8cb5c96a722dc99b1e7a1ae872dc6b96f3d3e89192388b5cb75e899b1c2e93d3e882ce5254f57ad749843b0c534899673d3e91f0baef2ce5aaf1399b8531bc4392647b0e5ac71264652d5987b57b5ceb0b))))))
(br 140
(br 103
(k 7 12 0x2258e156071d18e506069d3343bc3be730b29687c5c47e06f396881986ac8f481881b0e5a7525630e2e23e7db0e07518e891a232b2229c88bc453f51669171870343cf324a6186f8b87b19ac35389328d6f2b4ea5430c79c9c48cde45986a0c0d3a4142e8b29d66c8427311a888329c95272ef5190348e423cc95256798899c9745060627e4e22672558288ba0aa088327e23512259b0d)
(br 133
(k 7 11 0x6bacc314898e892d653ac7037c3d4e5b8b7818879e6a72de2e30c8729cb708f21ca76192d2756f0f7784ec7453bcd8e9516e30d8e21dae8b81bcaa564eb3f53845e3ab731cd710e4767e89a9d3a09387a9c49b5d9aa914b9b91747ea229c82b1c53a225bbbe7247caf31de70d)
(br 98
(k 6 8 0x2a4979e68b1e6a7085869531711729e1ab70fd90952d716e799333cc6b9e7179b82eaac9341a2610aab24d4ec7)
(br 143
(k 7 10 0x19ac31664f952d70ab2eb1c91a2e2230d61bbc61903484a96b8c30c34ac4488cbd8e93111618b36b88eaac88a4d8e9d043acd462cc504c244a7d9a5644ec44a309d88b355227cc313f435871d030a7c7561c8c7e94a3353e8ec5c8b93986bcd2a5044cc5e42a7)
(k 6 11 0x43b0c45e56254a98e9e6c710ed7061a271d1564fc14f3639216b8b331c49dfa66a7c5544193f518299b0d20a4749f3cd86950cd3794554622a98b8c30de3f50d52c5c618fd3353e6bc8ddea7)))))
(br 156
(br 98
(k 7 12 0x25ec71df0b0d733d1703077cbe2685dc4486062270563974878a7126d75481ddf6cf2dc998cf7db5e062173705d9bc4c1ad054855d9bccc89d0482a26a7226113a3aaca5678428ff135bbed8f1d07b21cab23ef3a3893113a09f628e5d82aac89a0a4de6624d4f0b2262945d53bcd8e3cc3ee3a57e0a5d05d828a779dac7d94e898539165d8291379d1c859e6a5678a70ee82bed6f0d)
(br 133
(br 119
(k 6 10 0x7ba2723ae9f445986538c32ecb40a3b5a1c7b538518cea76184ad652367b346194e14f0f4168e5b8c3888b727e89a9e46bd20a96905309054b5130d)
(br 99
(k 6 12 0x1250ae92a758fb0ca70619273f539256b93322ca789c144495e3cc1a4a93a8fa9353831d4d0392824c6b4a88554c74bd40c3194a4786133e275d0cf1854a23d270d9981d63a86a3c1d50a33a9d8737)
(k 7 11 0x7bb0c61a2643eb630e6e66a9c3a821c6f24e3f0f5390f5bacc5b85394f495270f6b853c8cb76789b936cf2dca792389a6e4dd238fa9e7ebd0a75796e27ea7187377b88b4143794a5bcdd9f0d28e2a66e10e5ec7d9e23cb35b94b4f443d7b0520a8910f45b3daf03)))
(br 103
(br 119
(k 6 10 0x12d44c8f8a717a9989c8c227472dc49ed6a3a665d868618de552265d48d9a0c31309b44907235ec144161a4aca730c4194e61c8d7b11)
(br 91
(k 6 8 0x3ec944be26fb22623a21513137dc344764a539054448e92703435f6952068991304dd1e271d7db1c538d729ebe44c1ae27250a387a4689a9e3abd)
(k 7 10 0x87a26cd2227d87d89b1c879ae48e26bd10687855d1e2614b1d227117dc344f90523b0320a4766f0d47851a549f14703092c1492c3d26bd6b9331e691a66262ac6b2f54f272224f6421f71d4147dc458e1164de6692c143e933135e8449e682ccc4ad1f44d13411723dd0689bee1a9b)))
(br 123
(br 134
(k 6 8 0x31c17512ab0551866e1bc378c6957db0c8993d226897dadc4493b0feab30c57e36b77dc44578ef5591124cef618c31263fbeca7061a7d4e77a256f05)
(k 7 9 0x2dc2de0a90a7cc70ab08991c45de7d082a22c354848e0ac377b3444d3e29c2dd4e4dd873f54905156fb1f69b0a7828ab30df6a92dd8f1d1231ae5bc761e126d744c54a9c918fa53986ef88892a6c5ba9c92923539254d89294f2749b5c8887f132612ea8991bbe0abd))
(k 7 13 0x30c434bd8885ec4586ef0f381a22d71862acc32ea22c718644448d3654c0dae21a89c751163a4c63859946a99e70f5e90f1e71f86879af4798ab88acc44de6c7089bcd6655938fb13e4989fcf5870f147236c324d8e30d4787c149391f7d8bd3361f1121a82a1ef323e6bc8d5221f1117a49e1b0510548cfb939253ee1f1d5b89f30c43d7b1114689a2299c8ddea7)))))
(br 136
(br 84
(br 135
(k 6 10 0xa7484618d7858c37b83ad145553af442cf729eca9eb347d8c6498a7598ef2dc21c6f41a9d869d1259f851e4b3f4aea22bc43acc8329e422dc43abe8a30cb7186a74e9214f441d174188753d150aed)
(k 7 10 0xa8c5d070754ac63a7d4f33061a74cd41861a66bd3353ef70f77788f9de8327d4e29c3aa3af714e29c8ba0ceaed5782f5ee9f14f1d5b92529c53926cd1364989353af5af2304fd06c35392b10d7bc756e4cd1f1061bcb730e3af7638c720a89a9c8b8eaed063d767a51d539988310ac39f849af6a2f74f8cd0bd4f93f49bddaefb))
(br 92
(k 6 9 0x42ccf29c4a8c329e427dbf43eea224cf710b2e90aa710b16f2b42b3e7b0d09f53841a2c53a7d9ecd0b724ecf075a2abb174f87559833d36939761aed)
(br 68
(k 7 11 0x14b7dc744f966ed18e3bcfa16e9f2cddb5d045d6eed3f53e2baed3f4d72dd6616e7ebed8e43c95d74fd7796467899d0626166a731cefa5827e62fb7bc34a284ea0ea27e87db1c539deb735ce63ed231135b9df595a45b9de3ed8e6b8919f71d14ed77b9cc828cf3f4b77d84db3cd79193eba22641b1c9f87f89adc1f66344d6e4db3c1cd6e21dfaa70732ccc320e8e95892accc387bbe9621ea73de4ebd)
(k 6 12 0x33c6b96eb331c95a1eef0ef8783ed8f1d14149e42fd434cd1f6778fb24daebd7b8af27dda48d334ac8517b4b3344aa27273bd9e2431d242ed12acd29666820d86cf77af6b279))))
(br 144
(br 84
(br 118
(k 6 9 0x45d060aba3c4ceaaf0eab7041cdd131433ce26755787553c8c5b87f1ac3d96e4fd155942859a26b70f6af3a8599e6619a430d4528a149e96ba29d54f0f)
(k 7 11 0x4169ec735e669d12f4146bc8cde3f4bd0de9196e7516e9d8b8bd17a9320e7e97a751062de1e9d61bdc97a464758e6b8d74591d43c55d1c6bc8e2ec50c3869ee1066f2de2e47de65ac5b8df1721af38789d10e37926c50a395485418ea4f90749de733828879af3d26e5667e44d0f9ebdc8b89f1d5de6bcce46a7))
(br 92
(k 6 9 0x1175b89f61bdc2dcef2e89ec8cf38699a45c419324593f237ea9c2de068b93d2e8b2c8cf3869431239ec9d5113eef66b3c4c94e8b86f29c9977886b3d16c5)
(br 76
(k 6 9 0x5ebdc939de23ea70a195f5d91bddfa7511367a4e2bc4fb3d36ed0538ef238688540c9ba2dda3f5aec5)
(k 7 11 0x48d2712744c77c0e6640d864750d206bda08ef8bb3c20ec71ae5599e8b19e77c8e82c510357887cdd1367bb412366bbd4e2f5ee1171d21e89af4cd0de618ef45c0d9e43d1329c778a783a26731de878c383b3430c8b678cf99c0d3a16f03113167035bc3dda2f45ebdc77a3a5eb3c0899cd8e6b99e8b8eb144f99e27e1e2bccf81bb4f359))))
(br 84
(br 172
(k 5 8 0x66becf31ee12b31bddf71d1072569fbde3a91c148e9de26f1d9fc2c7ba1614e10f3f61a76a30f)
(k 7 12 0x5b9fa750c387853cad0d2a6f77d9e629cc343e1643d1d1e62163a959bc8ea56b7828c329c5b94f0d14e6184e964de3abbe460ca7b13a5190f4760a275ee35d9a6f18a20dee6320a5191d7b9d62e390fd2f45b90e758587348d0d0eafd0a3415062dd0ebd5390535d8a31cb70c387a1c4758f054e835d3a93117639874748c4753a14f1d3aaddee69))
(br 76
(k 6 11 0xfd0fd3345ec1646ef24e2ccbd7e8cd3f5df1f1fa8ba1a1fb4748ddef721e24e48dde8986b3c51d2a8687ea9d66335de35c7ea9c6ba4c6bc8d7b0b21ac50cf24e9f8b90b59a1aed)
(br 68
(k 7 11 0xb345cef21642ddf59063d2c858e9da22e979ee76c1c31e3a6bc2eba4505bc5d3e1dab720d6610b5ba74fd6388b90baea7461b34fd7796443c8329c29e1e77d2d0e2dcef33d4618a5bc750b14e419df177b848ddec333d9b0d10b9790b24f0f4387799f7508b458292f7e885a9cef12343ddec322e8fa1648d0b53b5c3ce1a49e1e85b3d9abd)
(k 5 7 0x2175d23a8292d26e53d7616c710baebbc998b73bd4e43d9ebd)))))))))
(br 85
(br 89
(br 119
(k 7 10 0x12782b1429e231f08f23282a2d6f0b11742e5a2645c93249d12a782d1c2c49d29e7a45d118f889a3e55e16a79c84ccb44e9324853953c142254e4ec468e831054491710f414648ca748ca9e3e445211273c90b41465629f18a22224aa9a39fe0e26a4456285a3e2e1d48922eb1282c5438893149d5b8449b49d10e4795337c9c449333923e113314e521a39058589ca6a892e4348def99ea154f0f)
(br 83
(br 135
(k 7 11 0x1f49910521b1936a249d03f96f0d2ce89cd51242c89a0ac54cce41f2909d47d0ea6d4c87f226829b5124ec9c368449dab71139ca62c54661a1a4aa93147ac4a3c4e6a44c85c15f249d191f25c9dab70f956d6e9a9da264b9a3b164285085c6485a7ab916e85be50a26b193e53acd)
(k 7 11 0x3f8b71fe8e0fe892663a2653e732327c96e19cf33f844c751e4653e851194fb345551d3990b2dd0a6691e57c448eb471131d3ccfe224fd4fc1c82a22214c719e721a49908f3aa263a1bc4e9127f7987ca14a3a643f919414aa894fc9c45cf93f49cb16aa1f25c8f3449fc7c97223ab14cb16820ea992244293a27d127f272849214c972c5968890fd79c84a5a4eb1155589213e4ea4eb36331f))
(br 99
(k 6 9 0x1da0b78ea158a494b744a6c839135b44fa788523289106b11f65e4663e2272722658cbc3ea4a89c7e8293127465e62c52d466da23f13106b1ab84bc99a3f192c9125d0593eac6829d)
(br 91
(k 7 11 0x92a427f0ff1711385c9c90a12416172f18a44d4f22637a1244df6448fac597ce422e939fd3a274d25492745d121a48997c74478751728f768b96286d059629da851f526212a0c4cada9e4151f0b226ed4483f94776c4d3b0f)
(k 7 11 0x19a19552b1152ed2ae226831d15289a3e629db0f226429113c9173f88520c891272c90544c1c8991966c7d3a49c50692525f62161251d330725a334429065d8c927a391351d3d49e6a1d48924e669e48ca162317588a39fc22536214cd3fc1c96aa29ac5dda9f)))))
(br 83
(br 99
(br 88
(k 5 8 0x93cc51124c910fa48c244991d27cf342c647e911329353bcfd22727a0886cc65a3ce3289)
(k 7 13 0xf34b53942479c644990d3e51942955434528f9aac7d224f0cf4991612d62ce462c646291747d273be7af9429192325d24e9f4e939424f94888591f9ace54119e4f9e7191332d71fa0a331144c4c555220ff498e955266a893b7ec44888a8c45353f62e3f63b414489127e121a485a443282e8f71f1fcefa0a2672f70f9938aabe41d4f393939779a50a42420be52305))
(br 119
(k 7 10 0x12344c2264622462a16273913a4490a4e48589c3c3de461cc8b89a448ba4e2c71742d0622c852444893c4868e9cc14b19188325a910a39ec7393a7c398ee4b45d368832449f3989b3c42e721ef2347d4710d44ce5064e4918f78fa153e1b42648936ce49e890a72f736a161ec3)
(br 79
(k 7 11 0x12741d1f20e4b5198f9f73308cb363e7dc8c43d070712e66b1f90a0af309d3e4b938939445121c4b92641545f88a264e0ca99266a3a22897ea33132321fce256cf90cd8fc650a47c7bcd466bf5322ec8bc140ff552ee6af744b0c939338f891c9e0a49c7da1a7358891c9c4d9fa8cc7d9a1274299c7e91f9a844c364e7b23e26cf)
(br 94
(k 6 9 0x416628491f7ca740db0f3287f1eeb7a0a0a44443d1f27a2e6521e8f8fd1fcb7898b77bd043fc157689)
(br 69
(k 6 12 0x66a3c909238290d3e6270f04893e6e8ba1e9387d91e909f2869c443646b73160a26a90919869c42474743e128cb156242caa8b79cc9c48c5d9acf)
(k 7 11 0x43a945ca1447e42829ee1359a9921e1fd06798f7226919e70f2828cc7d768920a668cf10e3160a3b59b0fa9820e6ecf0ed869f662c3c4d5414659a2149913638a46cf1f27876a3cc51e71f17687155506bb1321e2dd7705133265765050548b362e45c3160b0f21ecf12db19e68990e44cc366c7ceef9))))))
(br 98
(br 119
(k 6 9 0x90a642471342c1b51305459333922648e0a2a4f98b92345c1e4a9458869dd3321a389ba8e63a2c3b9ee999ca0c2de9e4849ebe62e2e49910af91124cce6830f)
(br 99
(k 7 11 0x7da2647d2f11f7ca1537391f63ed123ecee1a479079768fa8c82f96efb0f21e65aed9c9372dc5f0b767a3f13a0965371d21289bcc2123ecd4226127d8fb4711b9b8fb8b83cbe63eed4d846dda84a83370fa505db1f498872128c97484bdd3a83)
(br 103
(k 7 9 0x9789e833ec4290f9c91f21139479057d91d23e7310f909ee8510a3c943878798fce4ef0d1194e5124e48b7d882c9c674751e272909174711936c5d06099908ed264f31f25e82becef0326e8b89b9e47dc4c999c8fb1379ca0c49907134161ef9)
(br 91
(k 6 10 0x21c8517628e1e8914689811f394490b0f8685cc1c8f90a2c4151e06d82a3e6e838ed8980da8928e859ccbdf7032269383b91f275d8a18ed89a3e1ef9)
(k 7 13 0x772128b9daa90ee13748dda8baa51ef70f21da8f4284d9728511747ced51d0a7781845d374191ea513d47d173b51e45d36857c88528f030ea50506216271724281c1d1641c7e9073dd0f36c24418f324298a6a918de834d8bb4750f47c5c247138b90583a2c378513b8899ef354e4da21d213a83e5038fce47b8759ba1f213cbb552af)))))
(br 92
(br 103
(br 119
(k 4 6 0x96a6445903619329f027c4cda26517969fa91)
(k 7 12 0x66bec3351f210893990a6688cc7e722147ba26895d8998788348505335170d08b4188bc64b77d8cd1da3c99a6d4784c9db131fa8cc7cef0308299a8f5da1e44c9abb476b35322266d3b45ba4e44d1f3ec7e1d60acd48be4226ed4788bbb5361fb173ddf612776c4c7da1af7141464da3ab353247d131137eaed271f6848791b63f030fe36c341765e51c27c5d2789cd5129f))
(br 93
(k 6 10 0x3b9055484e4daa97ba3c548f94893215d8b9da6d0ed36aa51eaf212768435352e9191ef41369de3e1da9122289838897d82272776911839138b94148dee6d0554164e8c9d51e9f)
(k 7 11 0xa940d3e2069f77a2421e3acdd0745d5e26c8f5b8912249c8c3969d5df0b22647a3e1fa6691f23e7aa98893d13efd9091722f0f1dc889129f869231124889190c5c9910d44b0ddef720e7b90d0eaf90ca44d223a8f3030ea444f2a9578549d4499121b4f73351f0f08f818cd24e498ff137ca456eed)))
(br 103
(br 79
(k 6 9 0x1173e5f64e4f94251376a443e5f6524f99e87924ea1c4c89b3493be5da850a390b138493928688a15f63dc42a4f1376a248b844c4e6a1ef25336463dccd25a93c4dda99)
(k 7 10 0x2643cbb489274b10fb5b87d52842bdd3a24c7dc4450626b74489bbdc2f9e5dac70cd4c84f45df215c2270d4c9dc86aaa9cbddde0da531377bbb49d1da7d8ed7ca158e83044dda4f9b9059384f335058b8fd23e858b7918a99ce2e6f26488a727d77884a242e917273135ba22fb1f43c9377bbb58e91))
(br 99
(k 7 11 0x1477dbdc7d0913e9092827d8fa4c44c794887921292a4c8ca125d0792968bc4e827dc463e495090b78b87794e23410fe4fbedee8925e1f65d3de8e2331f8e85d3dd229d22e838670f29120ebe45c2466ef7083a3686cdd267957854a736711254c9443be41125f496727c9e63e22ef91ee912a44b5419e947283337ba253eed)
(k 7 12 0x1514f43e56740e3e931321bd111070527b235486359cbd49bdc244992a63e838ba3e491264a98991741cf227c2caa5eeed03ca44991f5de5e8791de7d8188ba1271051e7a88c5d0648de66554ac44ddda0af42bb48c97a9d17a898e882af4ef08993d12139a0a25def72127cbb522b7)))))))
(br 125
(br 55
(br 103
(k 7 12 0xf92f4b121a8b9ae24d8aa50b14592310f3d90545c0cc54e90320691a2d2ab7139828d78892b4fc5892582c24958f79fc457a25619a5dade47473dc8ecde1a51c86cdd1f7c84893c2c5aecd2ec8ca62730a8ac49e5da0c6293d7ea33238ba6c8c873589051de1a21420e2e4e6564666705232cd7c8d72dcfd5e8b722efd2728ea1f194a91d3f48bc658ea7)
(br 91
(br 123
(k 5 9 0x44a7d530828c7398da4f0d31c3188297b099185c92b2f51cac5241225dd7d3731918a92e54717)
(br 118
(k 6 7 0x81c9c59a23072068692b49d2d7cc3c54888d2566818b3222637ccbc3356619ab31525ca8e223343e8a748a8df317)
(k 7 10 0x2724e4f993d7c3e61ec3256878aabe4a98ba8c57e2e3e64e19a54c5c20be61eb314e45d054a853c5d055487541425491a9d53178888bc8c48d054dc0c8ba0a8892f84ace8eb119a1527cc9e7a61891518bd43503122f91193e90344c5d361366320a2f4a99ec8c9e905448cd2c51f036baec589233e4459f3175189d45d0322e81a6c7ca8c4eace5e136812249ca448c93d7ca760ac5)))
(br 107
(k 7 12 0x4bd8a7b8bd22e4251945e5ec512b97a46f7548548f75e8bd40c922f50366c8c424cd5ecbca38bd255471fea31758a6c476063e44e936bd27a7baa6461628326c8f8baec27a7ba575f9183e64f3d15f9e9cc2f4a958a0e2ea70bd9782a62e93cf54e27b2751c4cd528c9174664e5f14e47903419d44bd17445524be33515887eaa29cd4ca9c148da671117b23109548a924b095ecbdee9f)
(br 99
(k 6 8 0x1528c9192a4f741a9c29e0a4a8989527513154a328358acc5488ba0aa9466a641a7c4f454c148e9398dbdd4ec3)
(br 83
(k 7 12 0x997c8a9424fd5e8a910544af5ef23106444f94647e9522a662f70895eb364623298aa4548fabd51c5c62905548b14153e19a5da24f91327cc9c1133d8890521a8eac4cd98aa4c53f4132a362a3f198bacc27f05548f90ea5eaa5198780ea958c9532b152bd1528cbe63e3f427ebd9189bc353f82aa5eec3)
(k 6 10 0x9541458c5cc315261bdc44505435ee117a489fa872345e4af709122491a2e8f7bae57613397a0a7689b1fd2758c1c7e9363f90528d76768fd113512a31958c5d669f))))))
(br 60
(br 103
(k 6 10 0x458936b83ba1a9362a9425b193f62e7b8fd0a8a5b0358c65ae9f0a535e3214a9535e22257114758e246fd1ae8ea965d99b198b91708b3345ccae7e35e67111ee22d4a5cce61a45df29b)
(k 7 11 0x2ccc30a961bdc7b9114148fa231720a88a0e0ed88c9476be62e9b5d8bd22e5ea2441e8e27b118baec2a27ec5e22b159a7c1eca54d9666188bbdc8bbb53ec7146588529fd763dcb11eea33d831532a9152b10fe47aec2a5ee628c52a4f791895aa4f997a8d2646c9d97b3321a5ed448ea5b1913b4161a23aa93f50d152bd88bdd3ed7))
(br 65
(br 103
(k 7 10 0x829f3192c48ca948c8fd5e881c65629f08c92f7ec5c7ebdd3eb90a549b14449322f57615cf72228cc5d7222c86bdc8ca554a1116baf4918fe45c3445911a8a331758a6c48eae2146d3d8416730d20af96284491363c442c4cd91c35177e8868f94e92b4e5030508b86902b10997cb3632a7)
(br 97
(k 6 9 0x1da29243672a97ba7c4648bbf53e3f4a94658e76acc54820e9f22291cfd533d82854c3c5497a0a93a933197cc7d9a22efd2768691148e7e2a3118baa5eea7)
(k 7 12 0xb3162c72ec53847aa47ba9d8e7b034ac52f4156647d0f23e87a0a62d1d4e0a988a32314a9466473f40dae9320e2e62e45e3211f97c1c205118fc5dfa3dced152a38fd08295666a99da9d8e1f32f29c5461a8ba224452f48e1245c4c647092768b8ea5e89fcf4cb115492f8cac43f62246c88ced8e86bddae9f)))
(br 103
(k 7 10 0x3dadd192645d91e2329545a94818e612d8c9fb173dd729f10f10a9f8985bc8d166189f0918898b4726691b5ce6a70b72799a254b942844d6ec70635bc5c5396ef94882c5224c84c9ee8e730733da153e44484a22bd2222c495336470d2624ca331714e5bbe5ae2330512a232958697b23151a4932256331709fa39da5bbe5769b)
(br 91
(br 123
(k 5 7 0x5244fa1f251174dcbc4a93e1869f1d55231c47c5c31a7d373112382913639110c353c161b39)
(k 7 13 0xd71668f24e9f27228ef94e51328c7ca72b393d7c444a98b88ba15f30f1664a8b35381ee2ea754859cbc54c3e2225489a069f26c3face8eb121a8c9ae23c21b394664e9f8282c53e8912a47aa427d124ac662e21442a6c4f88ba7d0f3b9274e52d3fa548f7caec87a5e4144d94659cbe7226df2c521a28c58ace2e43e224450f1470d9c84fa1451a4418d2226c9f42d7c4f52d428a748c5df2ed))
(br 79
(k 7 13 0x3b4f708cc7d2a8284cbf491a22a97ba9c45dee7688887c95305a3a2646488aa6a6731fa8c888bdd52c353b1c4c97251df2829134642f612f7918a8a548f11e9b15254d234dcc5198baec889198b893c5c7e8fe954154e0890ce3fa568f175d89b28f2722f195888ba6ddab30a99e93d39899246a913354c449184d95273a3c2486c656242443547050bd84c8c5e8bd54c45eed7)
(k 6 9 0xc714658976d701fd36b11eea3111205462548f91a9dae7b13923245dfa3dd472331f549d42f4f98f87f12a8f8baec4a91f8c93d45d1154c3d4ec3)))))))
(br 130
(br 55
(br 107
(br 83
(br 145
(k 7 11 0x13909b472628c9393153d7c88f959474f62e8121a2dc93a6e2e2de564f5f29513d3e4cdaf8952256e4e4f993af44ca127b9274e4f99ea7c4e4f9266aa27449e228914d5ae62994649ebe42548922ce49a1cd1eef)
(k 7 11 0x42c42e1252e327cc5c23223df2cf93a361f3511f3271f2ef4662e09a814348cbbc93be447b1e175312a4f90b63851cf64d23e569307ccf62e49d1ba3893a568924f6b5b93111339132848992267249df24d2ee16b32324658e7ca363e519316564844acbf394648c94f4f519b5be64ef3))
(br 88
(k 6 10 0xbd2829697b2110a5e99a8889f26ccd15133536bda0a248697a09a66a6d2728eef316429904093e4ec5ea245e171910b4a92121695268b31068116e4c616954e8224f733e6e98a6d7b09)
(k 7 13 0x1092644be8284a243bc2549122e8991b3c44b15363bc45d372311e449cc27a92dac85a3df233e1242ccf8cc0d3ab71224d93922e81c244b64a9ebe52a12a5ec244da65ee1f2911229b12545df29567836c2436ce58aaf12f7792652d271133924af94252a1de891f2436723bd0d989353224b094653ab30c5488bd1375ea25364c9192326d24a20d233bbe445c93a2ecf4daf53a24c85a744954385a6566bb)))
(br 89
(br 119
(k 6 10 0x51c9f21e52e2e5ae4e54cc303ad4d6baac5e66a722e939172329f9986693254cc521a3ac45b89090f98aa62ec524a264839882650a66847c5d5331878a396e639944fe3292a9e730b)
(br 131
(k 6 11 0xa942c4c91d435529549485842c34cd2167f25685add1242cc54c82267f1d334b4aa30d54a9c49ca9998a92e58b2116e6695229ca99e84f9fc9b09d95aa66711)
(br 99
(k 6 9 0x2c462aa442d1ea7232549214f5314251958879cfd194249fce616951094644aaa67e2de4e46541979473ce9e0b2a91871925e5bb16569d)
(k 7 11 0xc527e8e2e5252c64e28e79c9c619e6a91e6c513d7cc2d4f0f0ea5d98a11ba3ac4adaed3e3e45c9f22e4ab272671913d5451e51cbba9883474bbb5aa423aa92eed6c521e425199f898c3e9f0b53c5c9c9f28795f4762e29a9cd7e5619a29d5284d1d6222453a758a4e51d15284a062a5394267e7cc3e16b7))))
(br 83
(br 98
(k 6 7 0x48df29d212176f94e9b4308e6368f94ea044252220d3ac70751b5260ea9363898a6717246798a38bcdc8ca6291cad76a9)
(br 71
(k 7 12 0x49d0f12393a1687cfc9f10651c5c4ce4ec712a42df2548cf434f92a6a628cbb8b89342cc363cdc31e162669f20d53071113e62e3e59e1f2cf8c88ba47253e55230d6f2b0e60cd91ce451cad9e4ad0b6393d0951b6730b1579cccd86ef)
(br 134
(br 93
(k 5 8 0x8c952464a9ada1491093a168c994c22f49f26a649ca322331743d27ad9192de5689)
(k 7 12 0x9126442ae44d89eaa58695083678ef61a24429224c830a1572214e24ad2721e6796e93ce51944d5454a325c92621ecfa9854cc4aac6451d535121677aa28ca56f9336663e519918710f99ea145490f7ca54b5a228c887aa4ef42cb79ca25873f13e1f29f42830eb71d4acf32a25465a4ce72f94a91942d32335114648593677ce44d8e6b721677aa23be228cb0d124d))
(br 152
(k 7 11 0x127049cdd0785879c64a993b1c5e93e6393333cc7b591949c9a13393a7d77210b716e61aa61e19ea319f53938c32a661aa60e41ca985cfc335365b842c2e124c899c763228c830e6518c741cfd522a4266895e93328d535b5dc5c176892664e45c2752acf8c861a753f22e93aed52254a90a9aa8bd2a5772330d6f2b19e2a4cf518aaa72cf999251d4cd11254ade46254692d69fa2491a669faa586ef)
(k 7 12 0x2f48cc84f92332b0c395a664ac854e646ef2ec49d0f13791cfc5dc5d5222ea922e895e8c322e93d6d3e22e9baa5190e62a52727638f9273271865e9f2b718e7cc641957a224da4eaa6562747328cc326630e5691a0dde2744ec844ea56a93e44caf493a3254b1c30e56998b791bbcd755)))))
(br 98
(k 7 11 0x26e45d1ea91167c88b58840e865f08f7ccdc45a0c4e522ef51b3c12b41a4d52c70b9488912a44252254cdd062a60e0da912a441a0536af1720b977a4546224424da914d84ae327cd6c8492b7c8f94650981cdc7cbbd3ab7)
(br 77
(br 103
(k 7 11 0x5bc8c86a43473dc5c89d4752a868bb3cdf24e4f95ec9c9ca124e4f70cd459095ec8e4249df24e466a725dccd418694b334bb8bcdc589122dd173de962dd3716ef79c93324c4e95d4aa8c4e546913ce4e1222726d44af5772b1250dab791a663dd395189cb3490a73551339ccc52222eaaa8d06ef)
(k 6 8 0x26e264a983ac44f90b86a2e24cb195bdc7788f8193a2748b923959de897b91942562b71222f4a0c0d122bcb716f378b890c8c91cdc4252591cadeebb))
(k 7 9 0x7ca332b0f71b64b3951b3c247397b8cf06d1e672f751887bdc9d54b0c91a0645854bdd464653915243672f761adc41d5e10b41c343bd3ec30c328dde47addee1ee23e569f5d8910464c28386a559eb9))))))
(br 65
(br 83
(br 73
(k 6 10 0x31c4fb5c89a6e9fb3c5e9f235c7cc3d670b085639af1909e3b86d7c86d5989163b146692b3cd092a8a3c350a29ac53682263a95a1b3115186c860e10d9fb0dee3cc4fcec839ef5f1139fd1d8ea9)
(br 99
(k 5 7 0x445528f14757bcc4eb0c7ca3220486c454754a7c206324662e3bcc546626cf)
(br 190
(br 64
(k 6 10 0xef0f94661a62c5c2aa327ca130b3cc7793e464c52a62e8590f79acc48e7e629de4261642e32d72aea3a2e4267e0d74e9e719b78c542eba2e485c2696cf)
(k 7 10 0x9b19e66c64336324cd474cbbc3bed6314ef4c8ef2e64209f4d9de898885d26499a16330d18a488714e87b0ef998ef9ea7d0af9091b5cef4c9250cf4d9174fe1677cc433d3677c4512bd1ee21ef3a389f43c90bdc61bbe463dcef45c8727c4eb0e22a9))
(k 7 12 0xb913377c6467be441c8799f2b276efb78f330ccf19e9fa790b112cf9f88c9f29d1de5ea24bb591de2bd0f3bd0e166d743de64f877a24489de62be59f470cf27d361130d8c84ad7a86a25de21c9f10e4fb0d53112d623cf6859e61524fc5d0b21ef35992b43c95ccc8698b1326e87bcd9e81))))
(br 107
(k 7 12 0x779f2952168ca74518bb3e53a53040ac4bb33d364e858902cf5183bcc551a244e93e31546f913e2ed3b1930c5c4f91740d365d89f31dee45d196785da758a26e92abc57c5c5889bc942f4c3394b55f03126b385c2427440abe161a4892041c5223a8f340abc28e2e9f67a2c778a32ed8a43427e46ef7b85eaec4bcbe4b53977ace1699)
(k 7 13 0xf72c44cd0ec713e3dc30a971751b3c3dd5e27552c307ba4c2228cc362e84ac55e212f7639472633718f092ba5dc5c9b98e8ba2d9e9b08f5d883a2e45e1b0b3dd5e5554343451cf7a1a7c8b9169b67ae48b887153091e68b12211e7b21d522e436aa503175791718458a2d9e0db092c4849478b89d49aa58ec508b27e8e05ea1d3347778752ecc52329f222a3bbe2e162ef1330b838c32c445b158eb3)))
(br 89
(k 6 9 0x9f88c5c51e2e2653eef05793f474c84ca1c546229f8baec77897c5d256ba1e1e6c724ad78c821e8eef24a61b1c928934cb5e730b18e77a1e152878b932c5)
(br 107
(k 6 10 0x126af28c4ac2cbb0cf4f8bb1de4099ab14d84492abb1de4d8ef1b5124ab3cc551c5c24c24d2acf3155e25430a7337315468b1762f4ef17b217b849849ce52aaf119269629b8598a99)
(k 7 10 0x4f8a385abc3a93e4e44f53988a7deec3111618c351b3c2828b92b41d869f5d893a328f22e45986ef6792d12a54cf48b9170d57ae424c91a7dee2a5621524fbdc93638485ee9908f4391148d3f175d879cdd23102588b93e4cd489762228cc8d3f1767a6c8b9322c410eef45a8d9e6381f323478814dc5c3e49bc86062e67254a2d5ec5)))))
(br 135
(br 60
(br 89
(k 7 9 0x27cf330ca0a32494c33f92530d529309f3be8251ca3bbe2eb11474994726488a8f254f84fd05e651e2ebb0f31472e55e93a095b2e490bbe2ec51324950e53e2e2644b444963358cc5c8ba4a87778408de9526492a4daf0b)
(br 107
(k 7 11 0x77106f92554a11d2f61623e469911f1754aec3143d91ebb8b826672ef3e441c5c8ca73038583ea2e9125499679192174f067be58b410bd54a172549abc2692a5050e1527cb14f79783e4ef8fa664610d45903416788c9f2c51112aaec9398a8cb3e2ea3)
(k 7 11 0x117106518f745cc70b0a32724e4eaaf1468f8585ec45eec311e3cd250a33bc5ced4f845cf751bbc8f1075d8ef7b9da9f61891aecf71df0b3cc5dc5c4de06435173f952ed57861a4c8b3b4769264aabc3ba26222ed8fa7d9eb914654821dda4caa51e5049ca2e459f2a3679232330b3cc7c9de10e679e73945d043ce1a21c81b3e4220c49cdc43c4df2ed1190c7374189ba1d1e77c5d5ec5)))
(br 107
(br 103
(k 6 9 0x10312a26af91f3194e88cc0d1752aec5285ec249ebe5223e52aaf11629450d3b81a048b8c852a2d8aa313f297174090b5e916a7)
(br 133
(k 7 10 0x2f484916f91194e4fa45bbc7ca330314b4f4bb172124c8994257a265f22652581a2ebb116335f2445250cd132bd32cc52d10e66c65de52c1bd52b18ba9c4e92a42517589324392542517264c64bd26b3)
(k 7 11 0xbb1ee5da645e8446fb3f54966445dea71032cd3253a4c126f9629ef2f0a94986f5d8a90bd37bbd4e3bc819113e54e5d9bc54a4e3e27e90aa45194eef7bc8c548a9538b7ab6a30a958a7a43a9d8a2062a47b51d44315f21bca54452354cf57717)))
(br 89
(br 83
(k 7 10 0x13e184bb0aa36aa50f171de629523353f3b1321137d43c2c9e8852724cbbd192a64211ef91f29d224a966b0c4d69e13243cd696227354852d4c489a388cc34f92973529654c849ac4efaf327646e8e21b390ed89cd531036d1e1a76c85e646c8dd1c969139a95b4f5f2f36293b23ef38c8a7cd466be61693)
(k 6 9 0x54a4c76cbcc321610ebb4a85d98a76a1d52254a951c2e66a54c1d26af14710ec58b892d5c44a4a870a9988a38cc5e16ef2321de3fc5d6220e8b9fdda9f))
(br 83
(br 103
(k 5 9 0xcd484b942466be442531335395e89fc7df30b0b18ba427c8cd86c644e6421033986840ce5f2c5)
(br 97
(k 7 10 0xcd21647e328113d3366a33616bd0f73366a336329f2423e67a21a89265397b85ea249942c9ebe59aef0a21db554649c91286d2caacf50e0d76910a4e8db55466424851f0cb312429a9de8bd549da2f0d7b886a636919498a4247df35508985c659aa9)
(k 6 9 0x812f48b88179c6445d02b93e424df23b9168512b204bd49ce445cf67990e4c43a90a36d551917b2b49aa42250e1b5f221a85a466f246262a38b9ecbea1d5245c3dc8c51c2d7abb)))
(k 7 11 0x7b90f0b1ef1726e438af27252a3e1624688aa5eec30f74f83b51754a3d7641cf342c25526bb21a8bbdc3dd021d552ed578459da912540fe956191630c8b9e9daa52329f67ae41da87548339ef0b0a97b96251c5cf30bb7c9173b55287081c2c81cbe6e2a50e93578a5040ce54a40d22af1172733745a8d9ec5)))))
(br 103
(br 83
(k 6 11 0x117435590da40c4c77848dae815191758a424fe26730fd6b8294db5510285b5dde44cf363d2c368ef51a423be2739095ac51648d3e4350b7786ba75f2cd)
(br 107
(k 7 11 0x85a3e8bbe4af13e1d51607b819b48b27d3a40c8f8651f45581cd48690d3353f234c84ca131f21b230fda5c5c799358ba76596470340a8c7790d9c97652c7798aa348606a522e818cd206a377896c0c9ab3466a653eb1)
(k 7 11 0x294a314a51d2d033353925e3363e7792b434efab92b1de86ce458b34bb9b98e14658d548eaab4b162bb8ba6c86a068b88b5788b31d6245c9b9038ba2d46c504c9871f3b8f94366e18a47d2c5292abb2429786d89d562eb9)))
(br 107
(br 133
(k 7 9 0xc3033bc4987d528a92cd3209ea92cc5994eef43d2c5491757893275672f063869352062e0df5715157a060621a9924c5da75662cc9b29ddeb11320634d666ef5897627493598599170d29ef910e4cbbd4ecd)
(br 143
(k 7 11 0x5da6454a9c5998e53a4c4c866c454e9f1665183e4ea6f265094f8f949cbca5a067c9de3bd033787719b0349877a06753e43094e4cb353f2315228c4f966b1869210c2b128250532a381bcc438f33f64226c892765e184a8c45621ccbb088ced231f91d3f4ae29c96a926f031de4094d91d2d4717)
(k 7 11 0x3cd2f081549622054a5188153977170ef439034f826a614ea7e5e2a4cd0bb3795f0314eef11d2770d2af03588af8c24cac444a22a766a7e464bc97a7c53962c716303798439e69d096fd08f3bd0f4b13b2f11db494b4bcc288ac62f33)))
(br 99
(k 6 8 0x26c8bacc0c71759ac444c88ac62e79a9c4250e2cca79d91109d88944549124ea1d8614e8113a555fb118bc7c1f4a749884a4e5e1fa2a50344e3a818b8a710997a4de6c5)
(br 119
(k 6 8 0x45d0b23e85b0c42d0e2c45185d4cd63558bacc3f4b13364621cb144e2e222c307cb3587638f92d434a329b1333616a7)
(br 139
(k 7 10 0x518e642a062569544ca310351c7d3a26a409851140d62b305d3a8a5255762231f5884090e8f10258a6ca516252a8d8aaf1664d5115492b3cd020caa9132bb166265523cd1f40d2d462ed2d132409525dbf64227c205670b1165995240b16260ba30a0488aa427cba9a90288acd62a7)
(k 7 12 0x4bcc326f5f27e7ca063b9d4f30c23a9623e58a8711d444cd548a9958cd9aa4254461cec26586cd868a348461b35f219b0d3e44fd527cc2c66a7c3e51166b0ec61fa86aa54b152b10fd79c845490b59b3526a7))))))))))))
(br 132
(br 88
(br 85
(br 99
(k 7 13 0x11f111a18afaee6b0726e8f911a190750c9f444cf9a89d8ca0c9abec41de63ed5a2a506c50ad3cc548de444ff17a792d09649bcc25a22ad9784e952a3a0c4e92aad8facc23f4713e6792644954e62ccad3cd2e41d1b4a5130cf9ba268fc2d22a71222243892679216913991b42c88c7c2590588cbd2e0fb0b45c99a2f4f2231f5d87992c44d4c2f50d94bec4ec6552d7)
(br 103
(k 6 10 0x21a8562a0cfb29c3f63e25df60ab1311f899f69d25d5a23e89a4536226fd538af46497a2e91cd5ae9f)
(br 93
(k 6 8 0x8f2f421a83578754790d3ec2929a9560e8f4fae450cc6858a1c8c49a4688953a1c2d7a10647c8c2257a630ed47a1f53106518ed47c5d52d7)
(br 94
(k 7 9 0xb93cd1e0e0ea448f3418f82f9e61e970f20ea3cc1e860f2838f8791f443cf2836289119448de645d03a39d47d4dabc18c42cc75d22ea9d2d2225439a6d3a2543ca249f0f2b34b850d37448575124f4199490a92449e552d7)
(k 7 11 0x10d1061c51e850791d61a40e3e9f045e9681a450620686a6cea43d0a9521eb30f223c435ee8ba0d0a2b45688576a1b0f5983aabcf3059cc6baa8c3c04dc8e8eaf3a9e6fd1e60f28f20c7187bb4267234a4ea48d354a491a535345cca1e423ea67176b5d52c5)))))
(br 75
(br 89
(br 135
(k 6 9 0x45cf347c8c9195cbb441e6aa18935c9534714fa3972b70bd9885ea54a717ab99ac2ca395b2b449af65e2de2e4d4bd85865135a7a1a85225dac5)
(k 7 11 0x79a562e4b74f8ed16e76b169f1715a4ad0b5b97262cbc97a163b62e62c7c42e8e11156b1c9595ab7979112dc5ba17473162f0528e4ec4fd1e520fd95cee3e2f4c528e51d3e56ade5efb01733b4f96f293ce0e1475ba7c1766f948c5a385c98c5dc64c57684a973475bd3e2e3b50735c8cb1c56a8eb797863cbc8c9fa628ed31c5c5c8b944c2e3f2d))
(br 107
(br 99
(k 5 8 0x28673143389528323e9309f41883319272f04b9692f8cc2c96876a3c41cbe32f3)
(k 7 11 0x47c970b2462332f42c4c8c72376b144e8a3c8e1a2248ca46711238c9239aa0d3ecf1294f895c459e292a198c9397841c2e1e1e6a198b2140c6789362cae0a0831e99e9123627e867f23e3184aa44de18d2b5b53567a6c24c9fa3aa4444cfa488899f49b391f33e070b2d69489110632a827519e8931881a57455043599f493cb1646bd))
(br 99
(k 7 11 0x42c47906cf4143b5e6678f350e164bd1722e97bcc9bb3e6645d2f33c57de63ce2e97bb50642ca50e60c33b41bb63f1923e27e8e5b841c459efb0cf414fb3984799f2d19efb488449170e6cf3ca3d073ed5a51c76c5c49cbc4389648b3d06c50912b50b15a48b3ce6232629facf419264dc85a2e83a3c2950b9bb3de6a7)
(br 103
(br 94
(k 6 11 0x216830f2fb07ec351f41841bf5f6b912948df648c9914991a6e8f92f959e49a86391a4506c50c595848cc50d0eac522f1f28a34a5f2b9192b4bc2b52b97c8df69b21662833c8c45bcdfaa7)
(k 7 11 0x23c2e83d869fa8313748a5648d2b3ce1a9b25679847cb50d3f62ea71fa86896cad1e7d8fd5384652f91cac7da1a8326e4de1af34d9034ac53c3c4d495c844d3c8c283041c8e42fd12d0f31995a1f0d62a2c41820e5f357d90d1071f12f8c82ecbe6a25f357ebed729f))
(br 91
(k 7 10 0x314952e48ba067b98a5ccb4879473dd3e6283192b2b4350356bec2b4bb4ac87952732527b98e860ad459f6204a925656f7918ad42cbb81a3c40c9195e48cfd97cacea1c55a20747245022bc48cbc3dc4ed1e563ed232321a7dc0d2a9b)
(k 7 11 0xfd0759186579aa42067b0c72b919e69b09b20e2e50c87c35e63cd1611f434612ea0d3e13e2166131a0c489e69b4a88fc2c20cf2fd1229b5eae48b91722f233a9173b491c361e18491246751db0f5483a80d7453d9d422d067995c8c48c91117a29e5070f5eb1451a86839237d90f1fd0b22e0df238fa6d7a48c91bdc79c1c919e70f2564663e3f60e4783aabd1f4dc5d2abb))))))
(br 125
(br 103
(k 6 10 0x40c8b07d9a95d4d9fa0f741cd4cb25ed74e8cb5da7c15cf7106d74d86ba6d3a246cb3f49b5daf44d5194198a23ea39cd4ec7)
(br 91
(k 6 8 0x4bc2ce5640cb3978d71d6461672b40e0b4725e27cbb9190595bdc639663dd074f842cad034a952244a952c42cb61b29)
(k 7 10 0x10f41c2062ab2954a7e0e43c874bdeecb0877b87e9234dbdc0bf0d5c8cb074faec246bb4a90714737c8c65a755225e9b2745387949aa41be46bb5e90313aa91364e84c9944be92449e552bd4fb5c3dd1e8f91946c99c44399137ba7e1967983ca41ed4339a06236d71fcfd2a507470e61847ea3f5d2a50681ced3ec7)))
(br 130
(br 55
(br 94
(k 6 9 0x29cb335c6bd0c57976177437b845e623eaed9e24667a7424aa2916ba6c7b8f731d964c54ea91063dc35906c722644d2b4db3d2225e95d05318784da45aec5)
(k 7 12 0x33c2edee2edaf43176598d763c2c22c9f2cd722168f15f4335cb34aadc28f03579662458ec511681842add664f8256cb5b9ae8518a6bc0d5e18a5bc0d8e2dcc71ae85acd764d1965b97635e065985d954916389f2ec49b1c8589f2cd6e8509f2556e6792b18b2163a46ba7d0955b99e23285b1ca4add662dc9f12641b1c4192fa4acc858b35ba55ae9d))
(br 65
(br 103
(k 6 8 0x123444a3c0c26d3b2104ec664626e229f09162b1c31c4da455a2b4d742c4da44fa32c9b1367d22e81b5d3a810d74d8539036bc8e1648d8abd)
(k 7 10 0x28eaf10b2a57aa70cb4f94717a4f8c72311353d7b1157c5c2a57645d96f70a1985764f9661465d90b429235d3e88127cb34e89327c4f9e491aec24caea06635791748d769104b858c29d5eb5c2b4c24e9522749f2a42f522c5a389f9ef3b15262d1c4e8d730cbd2617b4f2a622c7))
(k 7 11 0xaf12295a5acf19e658cf19f236ba7cb31ae59a2249b1c38972268d7a18b331d8a1aecb31c63acd3a27c88b1d5b2119633d365993a35c35d4647936cf21627c8f8cb1d5a8109f65aa46798e5c8c7628a93159659891926399235dd25aebd)))
(br 135
(br 65
(k 7 15 0x42c27c85a2e79a54a3a16bd30886a2d0ab91173ceba091ae9857ac5024d8a85abd7ad70fe628bd216164eacc4bd177bb2c42d2232caeb5d3a12fae90d9bb1421b5d62b2c62a1aa74586b9fc5763e45daf0b07951857d7522c55e889cd5194fb3c91a2e8594745d0b59891a2e7f1af0b5eaec3cd5e6b8d710aaf768918a38bb5d761e65462f0d25e8bbdd9632ca72168bb5d7aa9)
(k 6 11 0x3b4d64991ea910d4593e5eae42a51ebb18a35b3c1dac5548bb112935eb5c79a2e0f324ea2a92f58a2f48b1238ba7d9e1272f153177bb2c22e83aed3e42daeb3))
(br 103
(k 6 7 0x10320657a048b31c35d5e4dca74584fab58e2b4af206a3409848ba066b881b2d164d58e27ccb22e9b22e81b5d029d)
(k 7 12 0x4dc87152a7081a74851025194aa9658a9538611e6ed10a30952c52ec1850247d0d4a837a2d0ab957c5c51917548a92cc4c8ea79a5e5ae2e9f4e8a313e59a74857689ac5c4294eed6288ba16a95db5c8f8612a65e1525454d30bb62e12197926409841849dacc0c4bd2640aa425ead204c245d2f54bb5e6c7)))))))
(br 72
(br 105
(br 99
(br 84
(k 5 9 0x32c9b5e9daf721a651da53a3442e264a50d234ad2568fbb5ef551136284fa9e47ccd2f4adef05)
(br 75
(k 5 7 0x42c67a364a4c583853aac47b3e3f214145e98a224c51e6ed0798fb3d5b2f)
(k 7 10 0x1eea511362abc62a9c4bde63dd6e106f74bd1367ab420a41465d065ec5578cf3154e25e678f55b5d14e44d8a27d7a4ad1f07e678fe47cbd5a41c7699e2b58b2f24289855ab65f1fae9cc829470ab8fc2c42e6e15a672de8ecf898cf1dacb08f859da44d9ead15a0d73720ccb44d5ec597840ab497a568fdd46295b2d1845e98a2dcab1dacf568f5ef39)))
(br 98
(k 7 9 0x48cf319e3dc499e643c3ccf53a2c8290b4155a3ce1a43caabdddaa9037c8ca32164ae46977b88f841cbe569725e82a2644dee9b083308834ba8d9e4ac4bd2b41c3c4e4973cc7c0b931d065f0744d5ebd)
(br 94
(k 7 10 0x4ae5f0742c24e8e24e5e1724da4d5e4fc7c3ca262ce3b897a4e569720e4a42fcbdf6b75c8b7658ab1059c9294b9fc4167254a7d36f706b2431f5781ae6e8f9057d98c791465bc4d5a4dcfd12f7da3f2944d36cf)
(k 7 10 0x3b44a50f799daaf10f1fd2f49bdc22486aa5ee21cf710f96a548691a4ac89c3ddaa95384a9162570554bdc43e4233e562a626ed56adc83889ade1625c86abe3e096a3df30f09354c7d4e24c8291a1bc5f23d2ab70ad54c84499134ad6f0d7b86b0fb468979b453a34d629cba282ae9b48d89be59eb9))))
(br 130
(br 98
(br 91
(k 6 9 0x6d2748d22651e5a2346d948d7155468df3790c0c1c65611e4dc0e6e7d89b1be26c7037b5c7712e318de9b9b92f4dc8b8ded73ecbe129468de9b5c939272949be26bd)
(br 99
(k 6 8 0x7b26290a34678f68314e4b9f629caf4192c798bd54895a0c81906d744d5e539bc1aeaf9b853d5f1b418af898f346d4e93)
(k 7 11 0x5ec3c5ebdc0df5d8b93744e0645d2f126ad54891ae4379ee9b14f8ba0c878c235c4d7aaf08d3792610b91926ad0f61b48d9188d1b4de49abe061261ee46bb07b1069498e4645c28a53233788349abd7ad706fae8af29e4212144d26ad226247496babe06036cdd0689ab441a5c2728d918d7498de4ba6c48c8ba46839b8f326c83958919273726e5f22e91a0dae1ae26af26e26f234192921d1789a8d7acf)))
(br 91
(br 107
(k 6 9 0x37c0c4dd26bd13f21e8bd4445d230fa4dc0cdf475eaec8b8732b5f2525252b6064dd251234d9bd7acf02768725287292ce3bc8df28b9371be070b)
(k 7 11 0x11219f0355a3c85c4c226f940d9e7bbec21667a3626174ad33ca1bdd1e2f4cf0a395bddf6b91478187dcbd265d92f8585da7f2312f2f1772125efb27e14e8e8b9234a96510a4bdb65f2b7b851a5f2b14991bed1367a6c4a8cf45d0b8989f2a495918bb1529328c1f62f134689ba9ef945d56a7))
(br 93
(k 7 10 0x33c67a244a9f263a7451c49c85179b9f75128642cba42ca95688304fbde86773ed1ab911a22e9531e1610f79a3552a726e4993e31d4717b37678cf27f0b17a4ac8dee5ac3799ea313e37a3e2e9b28617b2345ccf4d8c728e87a2e91be4919062764abd468a1be4a3a6ec728e1ee469512345e6248d434dd4792af616d7)
(k 7 13 0x10b0d68ba5647a86f72162a44a44e98e869b7b84da4c9191a4ac49cbc92c8d36f70935592304198cc24ec95312072957c2daebd08f8589b2e95a1d47ca43551f2fb468a8a0d133ecb91e6418ad4683e88148d06af85b5c52e627d9251bc836b92e9b5eb3c35cab81857c2c7b8834993a67a6d7a42c29e167b830cdcfb67d4442c9b20cab81a755a126bd030a0deead13e4995a46a9d52c7))))
(br 125
(br 103
(k 7 11 0x88af4569725bbe405d448d7354b84bae4b77c85452eb912ec52de0626c40d293f52f4105ca7cad35a3432d3e795ecbc658a75c8b93144a68eb7818bb0da5691ab9252b77c89f26cb75e88f26cb73158f1312f5c98e25e730935b9374b09b5b996bb25e91925958934cd239aa5d7af7)
(br 91
(k 6 10 0x2a72b10348d2a89d1c282bd97b14518bb89849cac4b56d49be43151a96c0e5f2913b929432be26e8f131365392a18d1ea7cae5227ca913ebd918a5a92236a6bd2822e49b46cae5ef7)
(k 7 11 0x12f12f49ca44a499aa72f153235587b49499c45234fbdc3dca391b1435e521af2f628874bdeecb054bde0e43d0717254d2a88bdd3e21a88a6af7558d70954f88d5489f5ebde46bb14723eab8985d9529f152a99079a889cd55388aadeec7)))
(br 85
(br 107
(k 7 11 0x18c8b2544dddaa90ad908630ad87d4c3f64254ca3a5c5d2a1472322efd12aed23552bb12a22279504a9d2d12116a9cbd214992112aa9d2d3a54c4a9071712a3ec857624c26c89a0ccc1f4899b92b5326a4dea69093f237baf42a4bba9a2228296a24932765e11a85ce4bb153299da37aa5eec7)
(br 83
(k 6 9 0x4fc4c45e263dc9ca1f1345887a5b134aadc43ea63cd1f23e2e41cf708f41e6a7ec4d3ebb1558b886bce6e4a4bb8394114a5dd7e3e23f392edee09cd3e829b99f3542e26c7)
(br 77
(k 7 10 0x3dc8b907499da4850d45deeb923e4ddf2cf20649881a872f44e1610796a551376913679137badc8385d8f91f9682e9271f0ba49ca4cf9b89d23eed23ecf9084e6831f21a54cddee47ccf23e67cde26c7)
(k 7 13 0x11ef733c8599e769ee3dced8389d24223e6aed89adc7b9da67947444ed8f92f3de0e4454127626c70206932eced9ba2e45d0d7babc3e6262271740e3ecf4191f226ed020e8f2986bdc4b95e50d3ebb8382551f485138b89583aec41c85ade26ed1372de26cf0a98f896aaafd90917282ed86bdd1eb9))))
(br 135
(br 93
(br 70
(k 6 11 0x358af21ccf418ef51121548f744cbac84eeed1da21aed57952226ed1ad3eb90a6378835eb147c8835e9522f491aa5ee106a951b5c10da8c85e6226b72a2a30873b55190bcd5213ba8bcd3ea7)
(k 7 12 0xed29c54b150f3b0992f5ae1daa97bc8c5e9f30b0cb35d7acf2160ed6bc84f791c5c6b879a6a15af3a198b2121662a8cee484b94f8d7123909ee48d46c55e89abb44c47690b35288f342cb71d47b691123a9db2d4aa5c7c92a3b53e3e4bd27c7ca4a90d44fe12a8917a4fd4431a745cbb66a1aef92f61621cf30f735e468baa290af58a79))
(br 91
(k 5 8 0x2167ba3c4859e45deecb0c544cee1272f28dae0a9435ee89a4c54a8d4e8d)
(br 101
(k 6 9 0x17b2f45c20c795e89d2e41ec63206a2ad07d3caf66acf037a8e2e7991622e6f3cc935487924c498933ca5d7ac5)
(k 7 11 0x10b3dc49a4627ca89529345dee24cbd1d47ca2e47d7b518593952d0b2968d11a9711aa976ae479879ce51621c935487744c1650e4e4973ca0d7ac51ee2727985890a5e93126a71da49a4610eed8ba8d8ad70f289898cdd132171f41849ab4836b8499072b29d1f08913eed9ac4d72242a70936ba262569a9e491c851326aa341af58acf))))
(br 75
(br 145
(br 123
(k 6 9 0x6b24c8ba42613b4cf0ea6bb1427d2abb24212a8f95adc2ee3e0c6c52ec95adccf4d83c97631d252b2929aa87211124aa7daebd)
(k 7 10 0x13f1709f5d89b7698acb103255762e4cb768819db21628b93145c98b2f176958fabc2f4954d99628d8a3165eb71da1dc955d8892432912a3cc2c90aed7a14690c0ca9079979292ca7990af58ad70cb818d732d7a0d6b9172629970306b319fa314f2bd9790327c419363f4c565af54626c94ae4a725276b2c5eb5c1b5964ac3cb2cd75eb1642cf))
(k 7 11 0x2b4c71ae24c8f99ea53b8ad639174f84a60e858f98b91742e3ea54aaec2ee2e47d1785865a7d12434f9127031967cc5c57a0e65a7e523e51723f0b768f923e9f26a85c0d9eb91ee3b5721d4ed2ec22475a1bdccf4d90325481bb4f7658ed12b0b3dd1eb722e25eaf0b932e42cf1ae197171272f578b932d9e28d6e6d8193b2dccf29e65c5c528cb5bcbd8ec5))
(k 7 11 0x4f8a93f8a927e428f946a70a74fbdc4d87722e7ba6ca75d8ed2271f22e9595550e42f75c83baf44de4247ca751a271722e5ebdd8aaf09b5d94e28d136289b1135eb165e22e4f862cac2fd0d7a9b29deeb71722062e818b72b445a9c4bcd6b9206c59092b47d130d6b90d628d0689b141473134895bdc4f97a6d7acf04faf4b7978bb31546137a0af5eed7)))))))
(br 84
(br 130
(br 123
(k 7 11 0x1f615ab7a1a172507db1c8d08f3ee7ead09f7daf64a8bd4432e2e4693f0c532e572f4e93f4ad2308141c5d5b310bd4d8b722f5b53818506a8ab4bb31c4fe4a224bba4af5f617b2f45d971104794330c3c836588724631a0c8f6291a0f695b1424e1e4b89322eaf9ed06cb18688a9d3a32c9b13632c9b5d9ac6594e21d76c55e89d3143087162d64408259b469208c5388cb4defb5122230cb7a1d555b21)
(br 99
(k 7 13 0x7511e9f3cd1a27cf35e87993f4711e4f91a69a05115684faf652a714e59846acde629c7514e479855b0b15122f1122223cc283568b329c8f030adcfe47cdc1bd6653cfd1abb14e4ac9b2c8bb3cc37cad2a45c99cacad22e2de7ebb23879a9c3dab69e222833ec51d06a74f9372a22de6f291e64f9273365a74438ab05f419364b9ec87a3820e5e79a74de12b4e9c526c5)
(br 135
(k 6 10 0xa1c84598f353cc429ccb2ce4a45e635106b4c55e2ec8badd1e4948bcc54e4bd2514d8bcc5670b095a74185066594ebd9882d69356d541c53a20ca725ca3a1c8f0e29336d7642c5)
(k 7 11 0x9d1661849734d5b0b091a229f6585e9868327c98aa2ad08f56c454e15e8326259898d3cb340ab45453125d5ab785947038abd069d26295af429eaaa88612469798ab58a13757c8432d5e06156a9e9b3113365a2632e6295c457717))))
(br 140
(br 118
(br 144
(k 6 9 0x11f1595854f0f1772311799823c46aed4f0f9d831506d71ae6396f2b08f20c956396ed397d9426ef3638b727cbb3ce2e44cc52cca9a9e1e29daf35)
(k 7 11 0x13726e95c3c5b883638b311e41b1cb795cbc1ed062de564bc97cad671726e4bd06d71864bd6e2552f6388ba6697a1dae0a786a570f079c348f9ba57171264cd2b43b5c5b98e6bcbea271037955135392f22f135785cc7cb329d8635c56b4c34d2ba8a0d8e81))
(br 133
(k 7 12 0x29c598a72ce1e6badc6bb1c5b87545d0f21eb7176c759841b0c91aec2dd0e51a6b0f26a44d025bc5c89b1d4e10eb725ec76ba345b98e3d9ae081aca0c9544d4e9d11a3da4631c3cb5c9629cd74996e20c6396e9734ce216e638a353a3453a0c63b4d02ad)
(br 143
(k 6 8 0x619272b35c6294a4ec9d40926c72ce988bb13240a8d4e6bc8c29aa3988a727c578ab6bb145188d3f642bb37886d454d528a709f5388397b1c568a353b0d0317)
(k 7 12 0x13ecb0ad6589aa544d5e72161a9c13e8d44e2e07b65a2697c5c5392f1028365bcd3ac709d909e68ba5e45d2f63b5c29e1e4864606f1d4615395a0dea74e9fb2104ec84de26e95a356f518baec899ae4d61e15721918a8cacad1fa56b1c9595a7eb5e5e1bc43547310f6568d77ec862ec5))))
(br 105
(br 123
(k 7 12 0x4b9368793ebd12b5398aed2568793e86849cad0f27d7a6521a25f2144443e42c576890b14cb5e88f13b4798e7b30c3b9f6638fb61a7d5a791358884a58f31a684fb0cb72ae1a2233b222755682dcc7949c51176d548893e61841a7d8e1ac5f23d135b848e1e6b4352b4844fcc44c61e4a61a27d0f90b0c6188f4fb1d4e444206a2aac85728d)
(br 135
(k 6 9 0xa7485230b35b895131aa95a46a8d4f0b2a29888f21c91a9e42c5090a3555538a2c858a4bd1316653c856eed)
(k 7 11 0x42c59bb4628ed42d2a898c521aa7bb642136ed1366591ec508f7686524279083439858b3797b1c26c57a5f2b5e85566f2186861921434eb29242f35392f3cd8b0725e44495cbd2e17a28f214ad7293242ed12f909213cb155e0c551ced23252c32469dc344f92961c854e053c86220eb2176d1c538f24aced0b18a4448d568ad9bcbd8f1f)))
(br 125
(br 136
(k 7 10 0x32cd731c27432e5ebd83913638b709f9e65ebd6bca44b94e20c56a7c51a9d86494831869544d8f1f041caca344eaa2b46baf4f243c8fa26c735ca5c1d1abb046ab56e44d0f5d81e55b2f10e55c3d8632cbb106568fd2b53e438651448d53b0e7e4fd3b28e51e531315a2ad1b330ad9dc7d8e1736d1519fc94224654f976112796bd242ecd7a488d1947944cd57af7)
(k 7 14 0x1770f46c9dc7c35d7a8691235e961726baf42ed2635cb94f83da0c9f61c35ef291960ad4fc1cf761849af4c56b8d73dd6f2f09d92a463165e30c4fb1cbb35d553f427cbb7b93f6bc365247c35c2ac28a7d8e2ac935d89f6196ef786ca43dd865bcbea2710bd6b98e13e53b0cc78f8cb11ab715ac31af237ba04619295b85bca491c7d4635c6badd1f978c306196e8d86ca45d8ad5bc8def31))
(br 135
(br 70
(br 93
(k 7 11 0x6b9f31f2768bcac599e7251667995a14e4151845e9b454a91729b237bcc44a923494839af2bac892cfd174d5ef110c23b68a1d5515c80cb4779a2eaf5981bde6919da410b38b93e5ba46246769ad1141d863b5e651051a1c6f19479a4641be87b569854f21)
(k 7 10 0x10b3dc7ba9c85951445eed711149a164452110649d45ee44d117693b42ced59ae424ca35389292a539b566255ae2265994f2176835c1c4997289a3c1b5074ad2689a9deeb71da7b890bde0e0879fa56af27e3e47c8fa0ef75c89721c4b96e8bc2c4d52a43a42ed59931445591da4fe3ea314526888c7d312630d9fa548f92547ea2889074fd1743662f723e23e95c6cf326f6176c854ec3))
(br 60
(br 136
(k 6 9 0x42c45c8761bdc4798643aec10f1f41d862ed661868bbdd969d0a8c7d72658971069328a896baf44790e4adae21d864ad72ed)
(k 7 13 0x1af2347e7e8b92f3ce4a9d3140bb3d93f35568b9314cb35d7a4bd2518641d7649567354e84ed1795aecc3186b9768c32ccb932d0212655b149287bced1795aec239ee958c583a3ec30bb3de6acb38d443cc91ab46baf4918f345d666593e22f51479ae9d5d865a7465986ad09ad455a5caf5ee4ac6190ead4344bd23a28cb41e6abd628c3315db21))
(br 50
(k 6 8 0x30c29d870b0cb29d86f7090a5d4a49851cc447c8556c51511ef31485761ef314858b0d17653a2632cc529d461ae6594f2120e539966bc45eebd)
(br 170
(k 7 12 0x8fa5605994e6b9b66a975188bcd5ef511f2958c5518246bb30cb7538b71bd97177bcc41c4bb419ae08395bb56630d4e42cad09720c613a8a72ccb936bb54645c30d97357bc4426ec32e48bb2dee2ad5351c6594f171572362a1a24c7bc8c5d94e7bc4432cb77b98a975688ba4655aec91b1429d8645d964b8d755bdd3b21)
(k 6 9 0x21ac335cb310d98b142dcc335c95acddb2f010e61445069d5d8b31865ba9ddb21044b2ca7618d723d5630ced1864ad8a30d1765a7506f7)))))
(br 145
(br 70
(k 7 12 0x226b91135d8bb30e3e1da17c9588c7d72af0ed264af5d91f6191f50d552ab215cbdc858bb4ad137badc5144a5475588a624d5454dd4f1375da3c53d455dcc46184a4823f4c27f5dd56422b4bb254569115da8e3e484a696e53577317ba9c47d0b979ee14ea342d6e23ea33dc4fd467bc4576d7)
(k 7 11 0x7ba6ca723e539da24c9f7bae4568f7989550eaf790b146284858af7418f715551c7d4ec31554ea524858acb196b713a948936284e98a94c848894390bdc4a4f73164232cad22622795eb5c14762977371da5d98b1318a9891788c7d5e5b9312aa5dc84485724798b132631f7b92112aed2744a93ab726228c7719642c51ee225213caf5aeab))
(k 7 10 0x3dc3155e315ee3158e8318ef3117a5a267baec3b49e329174bcf72592545d2f3dea6d71ae8f8d73165e5186bb1cc57bcc42f58a17262d1cf30479958abb238c5554bb3b4f38689b17262a0cbb7b8bb2a651b1432af5af21)))))))
(br 92
(br 75
(br 144
(br 98
(k 6 11 0xc32dccf14a4996f2f15e434fd6787b99e9930a0c5292328c932accf3b83ca948d2651621a990da3ca35661454d4c2991e57b0f07905d55a1491986504f28d3b8a3a4d66bb)
(br 48
(k 7 11 0x8c9fa69c7c7995a10d79b4e0e878c315b178fa9c0e30f41e868c879a47434661a569077eaec27e8648dfa4b42b686cb23d6e48cb74bc832b5a6f71969b9230a720c206a2779bbce1a19648e6f611332519695cbcd61e656cdc9792515b2f6996f2b4792f13efd34e3ecf)
(k 7 11 0x25eaf2cc3bb4c45e3ea702cd1a41428b327c56c44f2bb1764f89330ea227e867e8ad69bdc13e7ca348234cf24d5024ad1f23ebd43440bf6cacf0cf2eca719e6b4686d69841af4b327c678b31ad3e8d0a7469b4469617e96e85208932ec9f13efd0f72a2cf3b8a3b3d164fc34e2117071064fbdc8697a27e7645b3c9aa8686aecf329)))
(br 136
(k 7 10 0x4acf91355dc5c388da3cab495a2efd11a4090b3dccf3caf495a2e234959e57b2919e7b84acacf913e155771746823f417c9545b9566d5692b45dfa11aa09ee6d0f733df64ae3e43d66795ea2423f174ae461665bcae1eed)
(br 64
(k 7 12 0x3ce2e22e8f112b387c2c2cc2f55e59cbca34992345d4e25427e2e22e551b682a344c7c185064d91e2a27ea7df613e308bda8cbcf2232fb82b3c23551504a1c14186872395a1a4351f8bbdc26d9e47822e85acee32d4a9170f30cb0b59c3d4610d45e1e79abccb33cf245ca0c35eeed)
(br 160
(br 48
(k 7 11 0x10d2ccbd176628adb14ed878d348cc327d178fa8c13e59bb66a16eb316f0311f2cdda67a7cda13e3b56e5d7c8cf21ec519e5b8b72ea246798a795ecbc2872d7c9175ec145b86d8b8ed45c9f868d316e4fa257af7)
(k 7 11 0x5bc35ee3e4f776a342e9da17494ade0a1da5bc35ee890c53b4d609f94c344f88f5bcac4d91a6296f177b9b4314cf3b66a2ec1bd670f19e5593ef7868c333c234d38fa2487b157a7919e1db071570f868c523e2b59e76c0c5b8679235b9b46335be42a2fb6791f76a7e5e4a4c5828b70b727cdb171164ad434fa2e76c35ee71))
(k 7 10 0x11928cf716e4665e4a5ee890f7868f75e8bd34e527903fc3d861767bbed194f895bdd195ba541bcb735a0a7b86b1ef1f4f92909f94cbc67c16060d335a3494c15f213567c0c35a0643c4d59efb4f833cd335a35f32f1f68b83b93f2986bdea271)))))
(br 105
(br 123
(k 6 12 0x40a4cb728e50d47234ad3f51648d0515a53ccf2832f1030f3686d29c9525ea511e7ea64ad30a2ebb21156618a56792b5bc3426e722ae1e2043cc44499855a15a95a6d9e22cab28d6ebd)
(k 7 12 0x90b0c62cbcf3051e5690a544acf22572f30af63e2ce164145e967474e428f417c9668562abc3ce4244d052bb211f30b8792324285ace3ea712b9789bbe487ace16b709bbf46dae89bbcc2aca726e8240c4e1a22c7309b978ae93ca39ce266d14e1b532610fb4ae5e4ae26857c88fabc0c26b57a6444d1fa3881103219ba6d7acf))
(br 93
(k 7 13 0x11aaf19e28c42a943ca4e1e14e4da14ad8288f0a09e61a8912186a15560cf8982145555d05ef0d3e433caf29d0a4a4f321469dc2643cd1790a0a51d173ca355e2429921679a354eb31561fa46a4cab7b8444f28d1113c8a3a0cc2931fa41622ab57a542ad1210744cd5053dc8ba0a7bc451a28e838fd7bbecc22432d143899437b87dbdea290c34ed076bdc83cd6824d622286f745c95a0ec390a34f29f)
(br 87
(br 85
(k 6 10 0xcf314234ee23506479d49e33ced0c59092a5062747819b45e92a17b119c91741c679da62d1e06790cf22d0679871444ea3dc1dc8b87c858a85)
(br 130
(k 6 8 0x8bc2c95a425ebdc2b4bd35b3c5eb143dd0b3cd0206f40cb48d3a92d94a1467a865b889a872d08141840a0e06ad286bd8598a61)
(k 7 12 0x52d2148d2f102cf0853d93e33ca73b45399e4bd4b7698503171134859e47cc52ce5e18b03256314ed7995b4b8b90d3e4bd2232b1119597b3925e23c629269b3cc0c9794744481898c511640b3e427ba16468d12a4f94b4689524c88859af61627d9e4ad0d7b90d7698b393c89327c85a04465da7b8bd52e169519e8590d2f4fe62a96793082051acf11a5bbdd0b11a49b150b0f)))
(k 6 8 0x22eed47c20505418838f88310a3b50b409be1ea70c587a2e4145e8fd4fbed86214fb55bdc0bd82bdd024a4f742956b7)))))
(br 76
(br 93
(br 144
(br 48
(k 7 11 0x8323c9893e4a9eea710747d1759831acd3e35c658c51fd4e6baf49f91a5c13f615388d0b346964719a84f9c48d1aeeda188bacc48e62bd62c3c53a8614e6baf58b0514e0fd5392f1759825d671729d3f19)
(k 7 10 0x2cc4d94e22f19415662cd0d3f65221eb3628679442cc9f8b9af191365391943d668d76a142324d61eb34694326c8b9af193a90d082bd9486ba54135369f768d72cc6baf58a7918a35ca7091b5cf2c55e887bcd1759820a5c46c3c4bb2c1c44146a9d3e9d))
(br 152
(k 7 11 0x87af442e3e51d0b87acc6b8fb42848d4e839236b82ce8f0f48ece8d30a542f646678659669724685a9e1e2cccb29c65c8ced14e2cca732d2e618b8952cdaea317a25d4718aa77c885be451e16b314791af5ae254b327ca398b2308d275f226cc55e9be2f050fd1450a20c5391e57a34c21f63ee473526d3ef7)
(k 7 11 0x2bcd714714e9d3b6267ba7c7b9ae14e8d30a548fa2e6b8fb1357baac899ee7c9133de6a8d20e8bb2c91a0a246f77da6d3e1bd170df1f1ae29e2631453b5def231066595a4d47dbf54e47d171af23629857a4ec7da1e82d1c51d1987bcc5186f8ca1e82c5d6741)))
(br 98
(br 144
(k 7 10 0x30c2357aa714eb3077678b35388b6baac43d4e08387af59e2adaea30a322caa3c85697af717acf29ce617af733ca730b4c21e6baac67a1ea7052b3cc2ad3b86baac659a6ad458419970f25633cc324e1e48daea70c23cab57a51d171970712f7688da5ea1d6ca7a3c3d6697)
(k 7 13 0x9727435ca74e92ef91ae1af053dd568b14629c4e9a6cf156568ab4e946d77c83dd2eab196569851611725ecf4b81dda665bdc91895a2f5b47d06cf5189714723539857a13524c82a5f4787a5c4293a3ccc2a759d0443d4629c53a8df234cab4589734c2754e6bc140c30f53830a359ea35e824c97ab74787a5c2760a26b0f51a9d6731))
(br 94
(br 105
(k 4 5 0x15e4fc7c6593e56bdc3c88114536cf)
(k 7 11 0x8f90b87a9c87996f714e29e1ecf1ae1854e0a746a1661878f729c95a5e91a16d74a43dd0b6b9860aaf10643caf598fb41448e6227c823ecb344a354e059c2e0a8310b209e4599173cd4e27ca7918af2cc539674b2170598a35ae9d0cb24682b5cfe13ab319e448b34e859a749ab3e62d71e61e721919219aa9d1a20aa70448c24ecc61eb312324d4982902d7858b335dfa97))
(br 97
(k 7 11 0xf733c4f92e25d9e7babc7ba1611e614683cb3c27c7718642f769857a048f9f69f055232614fa0cab4eab442d124984ba1f0b578082ab43e4282a7c46abca091f90a0a974eacc428c223e8684b479852a43d6604b1acc28d5188788d2ae428287dcd5ee9f11a82acd3a28c41d1f28cf7869dc47dfa33c7ec7d467ba0482acd2e47c87a3f210fb7ba3e9f06d87be5a6a7)
(k 6 10 0x20b034f881485353c8f76989aa429f09f13b218cb3c45a2ef71218cbb52e1ae12ed776c64d3599651c4f71177bc1427d3a949ee13b1967a5c76b4d5ecb)))))
(br 64
(k 6 9 0x42c25d0f8b9e643a9c63bb44d9ae1f64aa5d863ec3cc3c7da0ac7599050772360ad70fb415aecf5ba745789d6791319f056391a0ed42e1ec32167db1c6ba1e7db3cf2ad)
(br 136
(k 7 10 0x2671712e5d92f44d8e6bc7c08d5dc7d4e42d6e2ec42d2ebd6bc8c2ed8e17abb6b86197751226c78f8871e45baf444e823cab59efb19667846c7c6b9670b5e83c9962566d1967967ab54614ec32dcb34e8bd2744e90b5e9e495a96baa35770f17ad3)
(br 152
(k 7 11 0x23e87956bb21e24ab38fa5c3ed9e6b88387a742cc469a6a7879ae2356e23450d0b2dd3a30cb5769518a43c9d59887a5c2acfb2891a9d5b85ba5c4b8b734d3e610cf35c39adca29d5e88d56cbc5592e6991a2acd32358a1768d0b74b9a646b14c2a30b30b329e1e8b9aebb1563986f3092e14f0f5dadd3a16e9d5685da9c43c85b5cb74b9b44b9175d827cbb4698ad71aeb730a757b05)
(br 160
(br 48
(k 6 10 0x2ec45d0f46acc4144fa35aeb70a75d98e2356e43da6a5094a5d6e6989f13ab76b90f34cb759882a34b753af49795b44cc735cb324695a6e11b4789add3a31d4a3b4d72a24badccf1ae67c7d46c5)
(k 7 12 0x16e16f2f4bacc9f0ed3c88d9788d3b626ab29c47ccf4b95647d3e5396ebd0d7558d75d94e43d665b8b743a0a0f235acc599aeb797863accbb21e5dade269d1435d8c30559dc8b6badc6ba26bb4e8c71764badca51175d8772dc97878ed275aeab628c32dc55889aace644e06c710e89aec8b8bb3b61e32cc72de5e678c710ebb8fa5d5a71))
(k 7 10 0x8d21e6b9b556c52ec3ec959770f9aab43c9f616e972ee1e82a745d92e274bd3c8a30a35bb5c51a9c4192ab34689727ca728c5d96e9d1454696ebd7d92f0cf95a5f0f698bb1295ea9c9ba5e94ade0a61))))))))))
(br 124
(br 102
(br 103
(br 92
(br 105
(k 6 8 0x24e86a22102992462651df69b21eab22246430c2d134190d485119590b2423bc4d11488489b61ea7)
(br 125
(k 6 10 0x11743458429d0646cfd518fcd49a822dda91a092f4ac3890248d06a3110a79f92b4592b2ec2889724ce2ada8c6447d173190243d174890d0c640c5ea32d)
(k 7 10 0xa29f2ec9b91f22d4e83048bb4834f89688d33a0d4f0f13e0df170a1c85025951748a2d362148b08347a454f0521e47e422b6a243d633ccce27c40a430545887a3e8d23e47ed6a1c8495a1e810de539da9196a5c43d1347d1a58c8b544e22265926e89a3c24d32538df1f0de45d0e42071a8ab42b6a31943e2245c23e262363e67117379177694f2d14e47a2d22ab)))
(br 86
(k 7 11 0x27443d19989190938cbeea28920a31c9b7da040e29d225f6910938c87d16e49beca7988b7a09324b522970e29693a4985391f7d92d4462f511133189a9f58e9d48aac888fa505321c4912268126b117d87121e814458679)
(br 83
(k 6 8 0xd743c87b4c27d3a43da6c321a0ce49cdf318783798493d444acce45ce60abd232879de28e1b66b0f6990f5ea648ba16898fb41449c3c829f655c4c26327858959b4778787789b4d6e91)
(k 7 10 0x2dc44d173e9f626f17768445a682a457a13319123052268ca2e48bed763ec7daec8b91755917829f6915ba6c20c954e8ed21e4aa7476a2eab48919156954c883484fb11744c148ba7d7a286526069d12245d3afb22e20643ce6894e91751a3488a16878a38baad6ed7))))
(br 83
(br 72
(br 91
(k 7 10 0x4a49ec5c768fa6ba630f12991a2642d13292298fe6bc8cdf05113938899466f8b8a324e1efb2462366d22e4e2369ec8d138b9131da6d87aac4c4989be7e415314353e2ad0d4450547836a1cab4161ed3)
(k 6 14 0x21a8da4ddeb90414fb4c51a9190585cfc773790f43885cb46d558ab41489c3d3ebb2268593e46d2644cb588b89c9c99a27170834e91742e5a1276344ccf1f1064f88da788891a834ed0b8fc6d56c7))
(br 92
(k 7 11 0x61a0a2443dde43d568511b4193e2431b87a342468d3ee7e2acfba8848d1a9f9691925b0b48c91a7c20d33a8a5aab8f88d11a9f2432d87aec46891a353e5688f2148912d19e7a76a361eb7095a4dde11a1bcea55cf61ed3)
(br 84
(k 7 13 0xd730c6b91735d6e8d0c74f8931bc85add31445ae2b4d74b89342c1849d8fb0c61b1d071906f8b8c32ddde0de41cfca3a744193e4fc9f90c6d8f0518e1bd3f2b62e48cb74651727f116b84667e44636c38fbec3791a2cc90bb476cd44392625c30a0c9f9bd111072161c7e362cc9f92ec30511843ed319f9c586834ec3c24cda30dde20a2166d43adc438830da879a92127f3137b0e1ed3)
(br 76
(k 6 12 0x1bc9313a4b89d379314a51b236baf413e6f2acce0da6f4d8378368cf2328cc420c849a8de3033104198dac20d8646614690f48cab121276466f242ed38aec43e6a47e462431f38867275dec321ed3)
(br 152
(k 7 14 0x16f2334c5ba471912337c148c9765b92e2cc8caecde2eca32cd1b170de1868b9bc34cc2b79e9238fc3c0b77da0a69c9e1a06f5bc9e3230e3e47c8f9df2327e778b36bc6437c14d3858b7093af5760c2bb829bc9713e28dae27c599bd768d8b82dd0a254df0b095618615ec7e1f6b22e418d34f861c7d5a30c255865e8b724c6f59c2e1f1b1a61df2334e1621630e8e9196e5134c8d87a0b39)
(k 7 12 0x12669c9c939f7191a63bcd78cc2c25cd3869f71b216498fb61c7c1766f9998717119177177d8b7266619be0a6986bc2c82837aee332720a7dc5c45df71fb58831a69f8d9844696e6988d3bcb734c920df171871fa8861c7c1bd765b9866992493a3e8bd44e21bd193bc4149ec3cdeb716e59837c15768d34cc224f1909f939df130bd4993e61c7c76877b0e3f0fb585bc4c6196e69c3e7341))))))
(br 107
(br 93
(k 7 10 0x13a61038c5c598ef414e9bc43d6e2dc6f17b41918b71be2efb087a74ab3788d1bc3892a478deab8b9231571742c4a89d41c3dda49d1109d5bc3c5b89d37c8c379562932d5bc5df69128211f2346838a4d2342d2e419173788f97c8f20c3393a45dda7112d98a555699)
(k 7 11 0x55c344c8b748c1454c641129f5e88ca1e8959863a449955c7c82854adc618c818512b72cc5ba46ab8b848d5717466662f445e3287acc8baae3e9d097569110e231c8b48a4c389229d5590f08d1bc8398a24815989d1524e89d8ba342453aab5bc2c8fa2e0fb1f858fb0932ace241c65524642750220c9d54c3d6612b0f22e43d174891954bec464e245d0f48aad6eed))
(br 119
(k 7 11 0x82ae4829a64faa4c32646596634cb7958b34190534d3e6116e34d729110f21e9314796c5d660893cc3d871f18e43cad6189727c915b8d3069a06670543d669d10f28c41ab5861730f1054589d8ba4448ab56e0c345e1e43d53311178291787a05670b)
(br 99
(k 7 14 0xb77daecbd0fb5b89d22f0b22249c7c8ba6e0fc3b20c7d222592aa718fbb55691119768ed7daa42457646552cb20a798f3448fb3cc11efb8fa0d52b3282465064b9567d8c310e1068f61becab8f8b326e9722644d3aab858ab30c6196e48bed76ad)
(br 91
(k 7 11 0x19c25cd397a2e9f2a4b91268ba44415174d8ad12a5cc3d670b03792ecb8b81366f98aa31743df62261bd3625d971713aa8832e9f2d8b8cb2761efb48aec4e4ce34d3e8792154889a2efb11369a2ecb4888d25c9f15645d117da442cca28b8b323c9155c3d72ed)
(k 7 11 0x1f65caeccb0b979a8e7da2e2e47d3ec3f9121069d54b0e3e254a91871122e8185895224b917241a05dab30f3448893e93220c9561889112b930c23596995d9111022ad72b37681be32b31052d719205669d12346a322045cc3d1959bb4464c224536151308ed4886f253233b5328d06f3b53319658ab1668fa5c5ae423cc37b2d224f6228d5caee2e9f)))))))
(br 84
(br 144
(br 118
(k 7 11 0x1ae618d71226babd6ea102b542c557917315af23041b5d334dc5b93e6b977258bc64578ab4adae2769322e9da1d4e11aa735c50d2b6b9e448d4e29e26af5d81ed2e25e564ae6e832cc8c8a22bca2cfd42a76188d11ea72ccd72265393a44d5ea15bc3c143135b98e29c21d4eb72cc499134386f53b161ed3)
(br 78
(br 105
(k 4 8 0x53e0a899e64fb1c30d064fbbc30c43a9d8b0f)
(k 7 12 0x176459870f18e5b90f77c142855e15ea18f90f284ad7796e23e2060aad63863a0d7624682abcc718663ab4bb629ec43cd75d96e12e5bc3c21e865bbbd872b0c72ec57c3d8a31cb75091725f0f6baf46b9e62dcf3898c530c8d1e66ba86461e62ecde9196f178c91b3cc288bb316328725c21cf35da3462a861e21ea39771727c5dc8c43ed6c32dc87bce0aa7))
(br 98
(k 7 11 0x832ecd791c5cd318610eaf538a769c3c57857cdd4e21c931a66f77c153d15e6b8ef35d3220a9348d4e204a715d40a467b8b88fa8482bbca761ab41be0a20a14e9791c5d5e196899bca728f17639176b8a721c32d2e6b94f2315e51e3e93083579ae539be1ebd)
(br 93
(k 6 9 0x11735c1bd3f8b95b1922f051964158e2ac4f62f0f6b9e41238bab6328290514e8d0993c87936abaad23e1e68d539aebd0a746cf61eaf)
(k 7 13 0x3bcb731cd730d0316e4d996226c7509aebd08d5788d6390f5e82855a5ec3d1961c7c30e1e82865c3e7a0cb799334fc652343c2dcaf91865abe1f3d4684b91b191866598f051868cc7d5a027cf3a2a34a18b9af2322e93a53050af8fc3d7a2342de261968d87cf5a6a7)))))
(br 168
(br 130
(k 7 14 0x7d8c724cb777c340cb23cc329de7371972f639df191667d8cb30cfb1f630cf39ba9d8f1b18a2ccef28efb0de51d264f94f465e6a7638fb1662cdf66984fb4cb337a9d6f271666298616ed33cc18af39cc6d4f0f07b14e5999641b1e6232c274a74c55ac74082cc8353b1c99b2c41859cc61ec5262098a8ed75b5388f22444cc596bb378b30dea72ed6f17)
(br 140
(br 151
(k 5 8 0x23e2ccd785a34106c58b9f6ad274598d35784aacca19f69f2b56e2b483638c72ddaeed)
(br 81
(k 6 11 0x6f24d8a5d96ea70a75b8cb22efb1112dc659be7ea75da348fa162769bc3de65b91f18a53c3d8657d3b7d86196ea731430e7e98aee2f0d22e61902ad22e2dc6f87853aecd72de4eed)
(br 74
(k 6 8 0x1971723e77b0cb70ef6189bc2d6ead0ad61888a1a4453ac38f89bb0c9ba96b776c3c1871f2ae47997175791749d6ebb)
(k 7 13 0x1766b9e63ccdf0d3ec15e814198e20d7623ca51bc528debb65c5c56b0c4dd5e22e831373dab58e5ad436bbb41e6bb87a3e11f53a742051141ab5862771f7d90f1ae87cddda47cef1de79b5e6631cd73bc0f340a0d8a5d8bb8896f171ae35cbb638bb5bbec6293a56b0c93a2e2dcc3314b3878b76bbb69687))))
(br 135
(br 60
(k 5 8 0xc50a99be2ebb3b4579764ac8dbed1f2cd8665cd410f1f619175d9db11)
(br 81
(k 6 12 0x1d4539965b9a66d0ea14ed336825c838698511b48f44c58a5d8f3538a7a681bc93205865ba9cc52ee1a32cc529d7a6512b0df315d9f676898adccb2ed4e8d)
(br 74
(k 6 9 0x4f45dc342ad762ec81966ed1dad35b85d8a737caca5cc51f619443699445d763b62222ebb05dbed0e8badcc28d)
(k 7 11 0x4ec3b6beb714ec3069d7d6f2717661c7c4685bacd0311b5337c5c45cfb628b30a246adddb2f15a388ed444ea18b2f36861976ad2cc25c8334cc24d50d34ce2c513d419a6a71e859bb4a730c35d062767abb1da1be6229e6ac52884ad06bb0835dbec56966ed1764ad1f4c5666985baccd39ea9d1a87))))
(k 7 11 0x41922799333b5af0b0c735e666181c64ed776c3476922798bd13d37b14ed2ddaf171de2dd2b27e4e29c93bb6222cc93a9e16d32523b436aec3ca364ed4793b1c24cb7a58b7958932dc5ba8e4ed78685d96ed710e6bcbc4ecbd6187921d8f1f888bb0b59bcb73b6962de5f291765ba5f310d71bd4e5d8bb5b8c524ebb8688388cf62efb))))
(br 156
(br 80
(k 7 10 0x11331c89af444d8e30ddf0d0933c899a4cfb63863ab43c90ebd10f77a4d871f097a2dae3bd37236579a7256396e15f1f0875ebbd870b25234e7a1e7134158e4148294643d2ac32de1a23689cdc439470f1de5b98f055ea9c0d343b0dde34d4e3ccc351d5e3ed8e08761bbca714ec735d7a3ec77b0d5ac5)
(br 152
(k 7 11 0x18628d7a4f51aa734c31e3e35cc72dc2edae63a367afb13d315a624ebb7dc342dc25cb729d7aef08d57b5e4629da70b27a18a34d4ea3ae8c510eaf2168fab4314a751af43794e1a6fb26cf6aa0d37dcf51b0f10f48e7a43d7649c51d6b37c3d23628b731c22cd3938d387a9c29d7a92bbe1705)
(k 7 11 0x226fb34c8594e1e58a76c3c32d263ed762268d2b53d538bb1a6c7768ed1943ed6f0544a4443cd35391f7d835df6bb1f68fa46a79e85b98e6bbec5b95f0f34dda3bcb714e76b5c47d8629cb7768c323ea70b329d6eed8dc3c13f91b5d0f5d8b731dda0ed3cb1e3efb10d2354e14eb725ec776b4d1311)))
(br 162
(br 136
(k 7 12 0x57e2efb43c579064f9de11aef32e1e6bc8c3ed8e226755388ba9d3e2f5af331a6418b31dec310e5ea7aa78781e646bd6bc2c6ba4e2762e19689c5c29e8b95e9fa367ad791827f3d91b5c20c9d08357e7e8d1e67b177d835c57a9e473d87aec286c769848d771731df61f6b929c5cace1e25efb48daeed)
(br 152
(k 7 10 0x2f45eb1546978afa7ea70debb06b4e86b57c8e7b1714217a61bbd0631de65d82bcda4693ca72f5af0b12a4bca3628ef1a6a725457d2d2f8592f48c619022bd6e256b337a47179ec3c2de165d859c2c8796e27cf363a9c45d962bd4ebb468ef43c8b93e79b1c5393eb706153aed3a18e831174193e5da6ccb24648d3e48d768790f79a9d7b05)
(k 7 12 0x9190b3b61e18e3ed769d3b6262eced1da5d9a67dc4c6bc2e4a0c7799766bc2cc51e62ec4d94ef335e663148798ef32ecd785a76336118e2bcb731cd78593d1aeb722682b1d4e14f94a4ac71176191345d8e8322e45d865bcac62c3c42d1721d8e21d6ed74e899891b5e17250829a6ef22ec74191329d3e42daf295e8af2dcd722e6bca5daa1)))
(br 130
(k 4 6 0x24f711765390b4cd4236879a853b25)
(br 80
(k 7 11 0x45c9f95f1f49c2dcc5b0c3c8f8b735e4631cd7998af14f2313a57c7e1f110b78791f15e6396f0b9791f45c5e9865bc2c85b4c8fbec8f8c32f61614e9362c3d0e0ef5ec7c29cef6196f0b1de3bc5ea9e1e45daec551cc431cb7448c348e162371f42c85a27335e8c72bcad18e833cc31cb735df644cf369a1d3b25)
(br 136
(k 6 9 0x4f4a32ac8f8a71871f98841a2caf1967b0f0bd32a1e45d0f5d92f7689f27ea731e3e31cd799bec3b65e27e4e778768ed53cf61ed3)
(k 7 11 0x2ecd793bec3151657c3cd31567d93f22e1e6999429da6156fb34e263b42767a314ed978ed89d861f3524642da62a6a3b1c8f93f5dc5df7250fb34e4e28e4611f51c8cfb8b8d7146ab1e6d385869b153d23e4bd8a9e8c514eb728a1c3163645829cdac56989f96e5d97aa70c324c6f779ae24d4ec532a8e1f31))))))))
(br 78
(br 144
(br 80
(br 98
(k 7 10 0x11340c89a06cf1033787b8b986af20a89a9c81a265796e53cac458cf3bd86ad077c5d5e22e8344d9e45d6e05ea5d062dd1f373bd8616b2eaf4438ba8153c3c21f413781ee8f2740d0f458b7116409ec5baf62e10e6122e5ba465d2054ed7)
(br 91
(k 6 12 0x30c51c69b3e26ed22635e4e2ea9c8b9ae879033bd1345c93a9c81cac8ba06d794834e4e8789189a9d9e2562b626631ae87acddb5f2566b881cdd1335dda35c30c4d9eaf)
(k 7 13 0x49d4e45c87d0c1666f29ebe09b91c5e67276b8972672714625d3649d4f5f226d367af434cc250e06136419a657a1c34d7a931a657b3e8e14199a1c99aaccf56849c0c55c5dae1bc9333c9b94e89c9cd3286938af29ccf8c9a65d79b1c639173b48b92e6394f1f0974194ecf8c89b94f0f6988bd1d2b10e53c3ddec3)))
(br 76
(k 7 10 0xef1decf12e31aec4ba4e10255bbcd36189f13e715da9c3885e9e576d711721f27318af17a9f29d1a779a6b311e5d96615a5dc5c5598643c3d4e4144150687b4dde2b43b90653c3d9e14e4b8f30f2aca3aca2acbbaec15aec5)
(br 72
(k 6 11 0x10520acf1050f2ab38b5c40c835694e35c6ba2289a0b2740d5669b1c4d91e539236b84ad0d9e164a7468ef12a9b29c82b5d5643c98c9da6b710f768af415361db0f037ade4b056b9050f338c3d4ebb)
(k 7 12 0x33d4ef316653b5cad8c841ab4b313e679e6a782b1c0a5c659e835688cc5cef1df0f5983fa329753b0c2b4d767adc5b9ae2b4d78c92b15e5996f4110ea787820e6e959de6babcb315a959aeb70e64b90f35ebaa782b1430c4fadd4e4ac5794f0f62966d3))))
(br 150
(br 93
(k 7 11 0x47d1743cf3412d65ba965acb74a86b9070f82d4435cf242c85c7c35cf24ac5c27d2b0fa89c44f90b12b17146439e70f11a5bc154e16e67c3c5bc150b19e5bdac5192a82d0dae611ae518b329c46a16d782a6447cd7858d729c47d4e255aeab0a626d1e27d4628d6efb8b89eb5ca714e95878990de8ba6cfb24e0df3123c5bbee2e87a9c1dd124a89922e879066f2cb5e0a91)
(br 91
(k 7 13 0xe31714f0f1177690f6790f35e17310975693e6ba1e35c6b25c6bc0ce3511da678b329d3e20aa7879050da4f9668d6b98427e2e1be1e2ccad8590f2b59e811f6698892b4a74387da6ca7519030d793a06ab34d2a164a7252ab033e4f433ed36539ae42d1e6f21e23cfb93b4e0a911298ca368586b99f172566b9bcc31aeed256778a36b9855ea1)
(br 97
(k 7 10 0x1230a74b8d3a090f5ad47a8a24095879deb31de43da6a74498418efb5684f98f052554e71033e9683041d2d9efb568c745c4ac3cef598830f38588587b4c9753a0443d1f2b281883a5b3e322aea1a3d1f2cc4a96663a9e1633c53c3da645c56c2c8fc3ddea1)
(k 7 12 0x35cad20455a443791653a861649c9715a20d426b88159cbc47c8f3ed5a0f655a0dae06f55b5de61747959d2e2e0ad2ae3f4115a3cd6681244678cf24c872983caccdea181879acc2ccfb81a4ead14e49d0356a448b8af1e6a785a860ac7))))
(br 168
(br 72
(k 6 9 0x1171366b94f1f0d793a2e136c72de07371318b8b723ebb88bec53a16d30a71a6955b8d71062354679a9d770f0cf4d8931bdae14e712b58e1af2711f0f27a1ce631746d6e12a53c9ca486f98c5d7705)
(br 64
(k 7 11 0x11b1722e2ccad6399e5bc44598b319f2b88b4c2973123f4108fcd55a4d497599e58645d0b1aecf5b82de5e6b282871867962c3c679175794e29c41ab58e45cf35987dc0c14f1f4aa5c20d5a25cc73bd674b6190b21e569aecf5bc6467841c5d5e2b4d743c87a4ef3538ef26cd722e8da4ea72b58e43cf312f8ba3635cf393b1d6612753c3c8193716639cbe2e26c2ced66f93b5d6f05)
(br 136
(k 7 10 0xb349d1f16e1672725d3e33cb749c6396e9756c644fb4c11953b0cc78f8a72b59efb0ef146a75b841a9c2554e7325d8607961a5d670f0878f92708728d4f1f8c8c32cc51a9e1e27b1f0955ba2e67cadf6bb)
(br 48
(k 6 10 0x1171e6d31764dcef5b879a0d662dcc32ed6b46d4e1666f25eb798c3c6184b2946f598a51bd762575952d2f5bc64798fb35cde29c45cded75e87da9cd75d8a714f0f12753aec09593a6f0337b5d6f05)
(k 7 10 0x35e0abd1562ae9681b1c2630fb5a8ec30a727c9627cc32e87da3287cbc779af0537acc7da324d61e22e939be0abb2163ee2e25f318792f8c91746c598d353c9e0ab711735cf2698cf45df607340d6e3eca75d895a367961cd61e2b4a5b0c4aaecb78c85384b1bdaebd1de53b0c6998635ce63ecd781ade0a71)))))
(br 80
(br 107
(k 6 11 0x28e918ef33ed697af443946c51664392a1745919e9498546b712a9785ba3e4a3c8bd91c2c3149ea16b733cc30f19e2dd0e33d47190ef948a78590b6392942c579856e18441af59f05)
(k 7 12 0x1de1de9789389ccd8e4451367af444d8e77acc1a713678ef61abc57888b0dde20b1712713638611e50320b170d35797b1367a0c77891c5c77b0d5e1de48e2eaf3156e4151944d9f2b17a4c586184cf3b56e09767af45383cc2d2ec3418ed0ef988611e66f0b07d30dde76adc89a56cf579130c32dc43946bd30cc58b0f))
(br 64
(k 7 10 0x21e69a328744c69a1ea098125e32c3087b4c4bc643ce0ac75388bc15ae43d1321f3110e89c658aaf08cc5d8a414fb6793e232a0b144399e82a9e1e45ccf21c8b99e8d10b37c15aeb722e35e6635e1613f177d90b6988ba3445d5e4b96e6344c5058a798791742cd73cc85ade0ab3)
(br 76
(k 6 9 0x82a3276a7e2e20a51cc61eb30629763159f4189893af4bb82a9c43862a33413c94609798c2c48d1a85aee0ad7)
(br 136
(k 6 9 0xb72cc0b77d9854e1f66159a7c30c6196e615389f0c28359c3c29e4649d1733e321845393eb387827d1a5ba331743c3cb3df6bb)
(k 7 12 0x6b25513125194147da1e46a32828b720ab32ec92511e42dcb314ebb1661bd7683879f63c82ccb73162e89bec28d6e13ea75d8a720d670f46a321e6a714ed70ef53b0c53aec1766f538a71bdaeb78298489a0a18a6baac4d9aebb3c85ba1f2f0ab639665b9762ecb72cc9313414314d7558c726cd75d8d7599e4a22ec21d0510e775db5c89a0aa722e8c8833161eb325e13f1343d1a4b8d782adcc341))))))))
(br 72
(br 144
(br 118
(k 7 9 0x29ebe4b9a6af15669881cdd5ac7065c5cd791847c5c8bb5d560ef4329c3f8e2156712b686d787aec45d1335d5629ca1b5e1e699410cf89b4c24ccf89839d1d4f0f0a36b90344d9e15669c4cfe28cd327d4f5f0a343dae1fccf89abd42b7)
(br 93
(k 7 11 0xd71e71f079d463e57d964d96f170cb0a79ec4e2e445af2322e0f3a896f2d539aeab09b93a2e45d4e29d2545daf050bd6b8af5c95113e57cf4b727ad78b8cb35d3226a5bcb43896e46cf451aa61b47f23e8d79d454f0f)
(br 103
(k 7 12 0x3cd0334d42af08b94f3d2e89ec4d03184a746adc1bd0fa1917779a61bca75b881a1e8b984879a645e5a6f0b7879a696a9cba43c89b4c55a1e81cb4da21e8b9bc4dcef2791735a2c44ed679a9d1ab90ab53ab430a2e16e77286830de5bb2c4996ed7878a8a86830b74591737a6c22d265b9432bcb737b5e0a21ea10de88a6c5c8a32dcc750c4da6bd)
(k 6 10 0x11350996c73bc5ea0ad710f6b8ab25c8d5c8a163c7c879a645c9321ef313d24cab77a1ed35c8f309ea851a3eaac55ab58e45c284ab34e26284ab8b88745cab87cf56ea7))))
(br 150
(br 93
(br 130
(k 5 9 0x21e8b99e5bcac8ba6c2de2e67bec1bc4dc8e2e11af38796ea714e45ea24a532d7)
(k 7 11 0x2465ccf416f236b851a9c91bee4e24c53c8cf38fc34678b926425d46a78f8993b4871da956bc2c5b9315589b4b84dd045acf356d4465a1c25ee21f76ba8a569616ecb079a5ea2a708d27d2e55ae67a2348fb5c65a7ccf2dd47171f6768b742c4a972ed23ea8a162e5db67518a198c9511a5bb2c5b9e6a70a327cde50dda27cab53ae67b0f))
(br 91
(k 7 11 0x49d1b48e0a0d348e4f0d24651c5c8b8aeaf8d348d5337c3e7aa704bd128f35c44bbe4a11e6b8a377a262e34c9528c34e7e47c154f0b06b8e669a3e4a34d4e27a4abec8293f9ea9e1e1f650a54730957d9970328e2ecf07312f33df70319e53a8e2e29c8f35e16284a7036bed46b923628c8f4ba561eed)
(k 7 11 0x46c5c8bbb4cf0a8c3d9ead1566594e24c794143791645d1f6782ec154eaf5088b29c53a2ecf2161ae47c2ccf8b8972ae5e8956b1c25dda3bda612f4bc7c8b9172663e1471777c2c85aa2658974da1e2e31725f0312a51c2e3eed57806f87c2da6a30ef8590f69c154e11b171bca722e87bb487a2e45d0f7681ac835793e612ecbc8586f2ac77a844dbee2e3ecd387a5450c8f4588f50cde23d4e7dc159eb9)))
(br 93
(k 6 9 0x1130a78f90b445af230d733d1f888d749e1a31cb733e26fb1517d92b7684ca8c3b64683255ae27a8d2dd964fcaf53c3c938993ed5a4fcaf5392b14f274945ec8daf05)
(br 91
(k 7 11 0xda89156829f43e9f6a11de34cd720aef1566994313a7869a3c82b5c82bbe4b0b0699f70d42c3ed0e55c3e7a34c879deab10f9e89f3be52a189851cfc85c6cad82a9c7d85392923e4b0534e1635c4abeccb256a78788d2acfb34c29cfbba87d0eea76995ea189b3c85a3669834e5f1115597c6df629e1eed)
(br 94
(k 7 10 0xef31c77b2c8991334ddea120ad713624cab6389f0779e622ab11a508ef3ca4daf1f0ad12e82a6d5e20aad13744cef99a858e13649916a107949aac828790fb0549abdaf0b050c4da626c45b5c4fcaf34cfa146a137c4e0a1af415ae1e15ed732c22d3350b4e22cf)
(k 6 11 0x10f3b4cf1da44ca8c3d9ead055c4d4e29c77853499f44594e8d077ccd251de929d4a78591f44d9eaf50852a22ab29c5592529e0b0b20a8994e44df6cf11f55bb55ac7))))))
(br 144
(br 60
(br 93
(k 5 8 0x119232cf11e25d9625d475998a76c3c8f847c659647ced4d9274656662c5c51d23568c55e9dad7)
(k 7 14 0x69cf542c70a177b0c2cc494c750b5e4e69af435d5e0d350c3d8663bb432cd7578d315f2d1a6ed5089923e5088bbbd462848f63b0c5792e63bb55a11335e4e1870f44da6a15eb3c16b6796b8babd421568b1966b99e992ab1710357b0d5a33cd7026f6b878978196b8ba0d136791322e8363887a0c8bb1daea15e86798ead0978784192f0f6baac6988990647d04d38788344cad113a2c3cd750abddac5))
(br 66
(br 80
(k 7 11 0xc331c30c46c5e5b1f1de5bca431e4e5bcf40a746abc53ade7a173433bc35e2e81ade5acf0cf31c91c0c31c2eabed60832eabcc7a38b729daf1715e53a8e30ca75bc3e7ac5053b5c41a0689889d0467a9e1e45daeaf62829d8b0f61853c3c6bd7c87b141ac5927e2628d0f6babd6eed)
(k 7 12 0x11961a5c63986ed09eabe1ec5046abd4e1dea7618af67829cfe4dcb46596621e04d8b9bd5eb353a35762ad8a15ecb1561470f53b144662e106d718aa787aedda99176678bb2ac4b9570f62887aed1a45c5d95e15f1753a3429de62bd76ab14e5586294e6722caf4b8af15f1722c57a9d1b0f9e8b32bcef2dc1668ca0e2e1571f87a9c8ba064d4b750e1ecf19e23ea1a5ca7878a729e8fa5d198baee5ab9))
(br 92
(k 7 10 0x87a5cd30f357c7c106699172ad2ea58797a09eaf46b142b632469562b5190d662a3f0f2d650d2b47e0650d1f87cb52e2bb1313253c3da6cf21e15e9714eab5684bb3c4b91f53c3c11acb26c8f08328d2f1fb5c5e5abb)
(k 6 11 0x8bbb434d4ec32dc574d352841a355ec50cf19f0357ab42bd9e35dda34d8611a4ba9cd35e88fa5c76a4682a6c4b8978788d8bb2c24676a3482c9c8f86b23ddb198b88d87a9c246714b87155b5d7699))))
(br 150
(br 60
(k 7 10 0x59b0c8b98e45daebb18630e163ec63946c3678c35dab42bd9e26cb3166d75d8c332c8b96643d961c5aebb5287d9868bb1c6390f54502cf067becc344aed5b4108fc6479b3c59835cdc308d71f5784bc7c56cdd9f0b14710f5915aa38599eef619172acc323e9318615aef9990308f619d55f0b061c7d5e3ecc356b3d8ea1)
(br 80
(br 118
(k 5 6 0x21667853c2c4398153b4e1ec313729e1e4dc51b5d5eb7)
(k 7 12 0xa331c11f3bcf66157845bbcab0de1bceaaf6396e23e1de6eaf23e9bb1c51bbc5b98e28dde8961c2c216af8291742d4605d578af8f8952ce1f0b09f9eb4c51bbd8645cf30b33ce4e77856d87393ccd785c158e13d87b4d6ea70858a787b4c85a2eef61887b4c0d70f9b83b8be418d6c38f9af0b57886a2f471414149586cac42d5e3eca769c3d720d3539f70f0d78babd6ecf))
(k 7 11 0x4bca3069a1d4e8119e45cd776869a9ced598ab32c859deb320a7786b3eda6a7618ada3ea322e87a4f05037accea448cb29c9519e42daf4b14e6bc14c245ddb315da64435174148f99f2b0cf45d0530aec56d9e1863e14e8f0c2bb9ec3e82b9)))
(br 80
(br 98
(k 6 9 0x216878b789d3420d37127698d791a9e16878fb89cf46191363840b3cc321da610b9b8c38fd6489d1d5e24e6395e6f558a721ec33ed6f0d)
(k 7 10 0x156c701d55f373be662bcd35b8c715e63c7cef61c2c4155e12aaf87894cf5a6415de42c55c4c77a4e27f1b2be17056392925244d0b9e83ed0e55cf61ed35ba9c29c86bbc4ae1a87a22d361830e3e89c2c87a225ad2f89b4d5e19d3f14e4450f253137db4c5065629f2989abd6ecf))
(k 6 10 0xab34c639ae7921a76d0430ced518a3a0b14539da2cc91a1e89abc79a26a762a040d32d68d87cc48162834d66c5216a344d05ae8b321677b0c43e62bb0fb51956c586885cc5da99))))))))
(br 92
(br 144
(br 83
(br 130
(br 102
(k 5 8 0xef58accd305baccd3839231234ad26d377ca427cd377ccc1ce7e1df332aa95a7323459a6cf)
(k 7 12 0x41cb75990f77cb4919e65b897679273b8cf2dd1616f27598751ef0f77c3422d8a2e85db151a56879b4c69adc499e62532334d6e770d35ba2c9f156519a691a66ef86a444287bd657d1e7652d65dd74839ee46c61bdcde23683a4cb73cda63d3a8b29551a27e579ee83266d31ee4b83cd2733699855a1ee610f741d3f2910661b157aa9))
(br 105
(k 7 13 0x232ef0ea5b848bbd5667c4c1bc55cf5de67c341bdee19e819ec3c30e3e3bc2350d47d521531f66a4c234deb73a8569b48fa1ecd28245a455620448bbc369fa66a2d9f11166458cf41861a5c7520cda2cc83a6422d9ea1668cf2ac3f4cd4999e24cb7869dc5596e67a2d2208f7799a83a1a930838691ac319a868469bceab754ca415a46aa61e1dc8b09f0727b0f2a2ac86da09414ecee54c7e1af3)
(br 85
(k 6 10 0xf72b41631759c3c5e9072331f43d66f31ee0e220a353ebb2464a62644c7310f969eebb4f83a93cb145a448897a2343a8da9928443d1741e5a8da453e15a8f11193a2ecf4590747d1743d66cd)
(br 80
(k 7 12 0x51c2dc3dd52c39bc3467c4c2a56e61c1c678c33357b111524641755e61bf461a32a9418b7488cd4f92d2233d2f4cd87c5c3f502548ef3f4a93d87e9dea321e7baa58621ec5204bd13e9111b9493d7baa56e22c91116cd67c8c428bd9388fc363223f0d2f55213712f3b8cc7dfaf3)
(br 75
(k 7 12 0x43d3b1ee8789977c8c2b487d1519919193f5065d90f59c5c88a0e7b8bb8b84652d46d8a549671718a3dd52bd87b0c4b5552462e25656c8e1a3f445bbe2218b6330d2387b3c116fd868cf046d46771f1160ee59d4457d063f0d8c845aa32714186c6445c772beb322e7a8d2a61ef3)
(k 7 11 0x2eea29e91e8f8c33fcd49197a2b4bd8b9512bde6a9036cb4bd8bb1415257c7de6678409b4548a947a3ead08baa88b2becafd8bc648f9333142eea2fd8b8cd126599d42458a0d6a9618bb236a927acd59c5c51457923413a8a92eea22bc8b2467af3878434c533c7a91136678813bc8b57a1423e7a46cd621e47cf44dd87557baa43dd5243cf74faecafa525d88b67b36468d))))))
(br 103
(br 105
(k 7 12 0x25c25d026f0f34bb0c89a0a15e4ba0c8f30857c3d05928fd22687b353220a879e479a5d869521e1e6561de3e5b886a232b2231f4b84f264aea1a82a266123e975783a9e650513415226f26536bd21a2b52e16b3a8cd4cd229b2acde12255c4d322b49e9fa569e586ef1e63bc2f522047caeca8166a6e0a51c1d536f749c36bbc5e99b2b888529372b09d86b1de46979bbce1a20e1e8b)
(br 75
(br 119
(k 6 8 0x1ec66d0488cac658f648e2e0ce389ad1625b031fa5886b66c8d329f2464c9234350530ab419a6f82849cb491a5a998192358c919ce2e91)
(br 101
(k 7 12 0x5ec5cc30fd948733ccfd1c4833084fa0c4fb0c8f43222828f327c3891a8b878aabf62e4bc459334724a459333529449cfdb3c8e066b20a8b8b781a3c48d0f37845c15234287ec8c9589b45cdc8caa2236830f79c348b90d414a3c0c409fa5ec5d0640d2245c810773797b412661ec5)
(br 143
(k 6 11 0x10d1433bc0c30cf386cdc618c518a9930d298182c2b5984c73531427c9981986fd8bcb406da0c343093261bf5e65acaabf62f1909907930a0c4c9ade70f)
(k 7 11 0x8c98b050629fabd91c343b8c545c3c7e8fd62c5c569e64890322e4e505057b8232f386d04919ba3c2464614186cdde6928102bd9bc8c19b4382a1af3459238ba6c879ee16305a788698466ac6323dc48cc24169f4310f5ecbd8a10f868459326b46d0c9190d79c64918f72470fa1a5ec53b8913cd250cd79a2c91c4422d51133bad1de70d4d87ba5a45c14a19054466661a46545e70d16e93c0d1f2b))))
(br 102
(k 7 11 0x9b037c4d05247174d90f48c44d1791a6d328d143878ce4ac82cfc4d9de6e83067899de1dcef4887b2464c9de7f4f842a644bd23174da84264fe45d1f3391f40c40e3f17a88a38ee6f2644d5331796aac8c923818998a1a44f337a6e0a4dd0648c91c0c4fa2f3320d421059ba3d568b)
(br 72
(k 7 11 0x44c4cc0c17a6f94a4626cb78b85d11a8b1df23818bd88a84779160da4cbbe261de8b81881c7c4d96e47a4e23dfb1308f9184ccb626ef8baac44cd64d450d0c45a6aa8a34b7314ee0ef1f4dcf745c45d5ec54194322e792342355ec565c3c23d6e0de9b156b7176866291a568c518a83127247432dd164ac939ef4337a6d7a174818de8d2b5df05)
(br 93
(k 6 10 0x8311eab0851e5564994a4d86f45c4dd1f55b0d1a7722e619434148bc64fd418990f2c3468a1c4c4c9871f0c3368f28f55a546188f5591723e95b0cf29f)
(k 7 12 0x27c835589ba2d173c889906ab3693c91956418cb20c89906ab36865c5cf3030933c9421ee8ba7c8290d8ca542ea850661026e7ba0cab509dc7ea54de13655c34434ee8d156fd4c87ea0d0f8b850e472b20af311a9ba2e08d82d0cfd7ba0ca18c52de5665c3d1685))))))
(br 123
(br 105
(k 7 12 0x43d2b44c3a87ea65464152eef065ce51632c770754d9bcf226432e727f4890f41482b2cc220b4f1172f0ad45932ef1bc2f65f1f4b87790d37a3e2b65e9723d52930ee2443f92e244de8b122997781d4ad459e46d24e4ba44a947aac9c830c155a09328e231f10f44505ae8fd9cbbcfe23e834bb0c2f423e0aa99298615a87b2c868b3071528786d488ea1847556a3d16b7)
(br 97
(k 7 11 0xbe8d54c3c41c27e0f2945d2e41c9e957111df178789711aa932c56bbe0a4f21e5d86f0bba190f41d1762a151f4b85d87f2eca3a8897a1c7d3e4e41e6870f77d0443d9610f83a7d5220e9f18a65c3d2ebd)
(br 91
(k 7 10 0x30a5c28dde8509b23d3e32c62a6d7a48ca1a1b052adde9125a11ea1cbe1e1d4a91860b250235df1144e4611e46cecbd878506268f1228793b12313a087531646ef558ef28d2304adae1a5e91a4bd0e0a8b025a91a7a8c62a9323779962a448a84142ef23cea62aae2717)
(br 85
(k 6 9 0x9948dde7ece44f9229718a22d17245fa44ca3c8c91a6423d231777a14434fd41a0e44505929134bd0f41523458c546c8fcbc8f8baa445d0645c6f3b93b48c89c5d1ebb)
(k 7 11 0x1de4ae5f0f2be41c7977c1414383cbd2e15283cbe1e41cef12e18cc20c675185534382a7c3f45ed0cde23529226bd4151621e82d0cef3f5332312e828a90a34fbbe4628e1f17054cbe1e3bc970de2f4ad30aa60a0ef315470f8bb2c2a61e2a60a918829be2e22f2311b0f15246c153ebb)))))
(br 93
(br 87
(k 7 12 0xab232f31e651d3e3cd662cd052ac3695a4691f4b8a92368ef39283f91b474cc3c8295611a9a88da0c3c21461a1c15e7071413284d98a9710a4891e62952ab9e87b2ac6f1e43c8ab27d225d0994b90723cc5559b65a1528313297568c52cc92cd4428da5d167110da990cb3cd666f468314caa3aac3692324881cb52348a5dfb17)
(k 7 10 0x8290546bccc313225a40e826d1e586187518baaca08c33c879828ab30c1865d478c38f9671796865967171e6598f392846a55862c4c520679d444698acb2ce2e7987a5c25e5a0cba39bcc33c846a4a61bcea2264c325aab13261c3c4c8a961c160e1564b91acd12e55a1f510911b482b351b3f0ada3e6f41e8208d65c3e7a79065c3cf21e4949b4914688f55837b2c35c7c308f2b34bcb62e9f))
(br 98
(br 91
(k 6 8 0x4bd05116284ab8b8a1519d45088d2855e1fb2f4bcac61845aae828b88f28c45cbda0a5cdb0f14643c51bbe1a43c4d947055e85197a26d1b054583697a971fa5ea8489a362e91)
(br 87
(k 7 12 0x25e51c59a5e1e414ab17b2f839bc41e0a1de83d1d562ac24d7b0f97875414ab055d068f0f91a2c32c5e976d623430af450bf64620a8120a6f16b818bd3f6c72348840d228d10a7e8ba91a8458606970a1416d6416c2285fa8324682905b5a0e6f2062160e8d82edad1b41aae8e15db5b2c77aae1f17)
(k 7 11 0x61b4c4158630e5e34d220bd51c5c4c9169301bcf34126526b32824ca2eab22e9583ca2c47d3d3cace8211a6d282795eb0e1e9710f4152620a6f21f175192321f174b88bc148bc3d6612f2312386a1e82879244a9378fd4ca4da634c0f2d3a0a2f0f5583ba2ea122f0f14282a1ea9082aa60e87b4d86ef)))
(br 88
(br 91
(k 6 9 0x41d0f097839672d0ef2cd0b0d20a87b34167476684161f0d3f44fb34ad4ba2c2cd9a1de6b13eb34b87eabd4317)
(br 87
(k 7 10 0x1034caac265970f20a5089955bbc978a191877a1445c0d573713e4be1e3be0a415e60c68b21a9a9fa77a15570709f26cfda389f1224fbf4408f241af65e266ef919073f5e6971de2155627d2e23cef1deab1df0f284ba1970f27c2452a4f9765a25c17d231f5e8852a2216aa4b68e2451eab2063cd0aa105ed552248d3e79a5dfb17)
(k 6 9 0x87bbc17a798b8839bc285031766a7c184994f9e619b417785e9e4a3a2c998792d3343ccf2545359688166d041fe1ebd8ba5c21e6f7784150f3cc5c9110241b353ecb)))
(br 143
(k 7 10 0xef1dea921e97a520f341798f330894c34fd4ca5c4bca0bcd2e4bd474cc9977b4c41e5e1e4a946483b4de61fa34e0f2f0bd87956254a969d1c2ce8e83bccde1fad31664bcd6974cabc21eef548548eeef6989f34c5ec3d2ec3)
(k 7 13 0x1661a6fd61adc86866d1c97096a5e1a82b2caf0cd82a1ad39990d15f0534c71057a34829a6cdaa857a34d32ae1a912851612e48c3469bf411f0569b353241454a84d361bbc508579e6aba0814245986790b32dd42614fa5c5594291968ef2f42a5665b98651dde93c360a24e4b93d54a8430e5679c35a707))))))))
(br 136
(br 102
(br 103
(k 7 11 0x1514bc64a11365bbec48d0f11612aed3cc66569f091a3e2851f9fa6cde34c832566b256a14594e4fc8f875b391629e7f4726b0f0f2a8cadf6bd12e9f89fc7e8220a69c9d231a72b458459d482a144590aa153845a7f2327f2b7dc342568f116a70ada2bec95941514daa4a6e461e45395d52d4951536fb2844f8f728a794aaae2621a8f95150a6c45a9c8c9198989795a3e6717)
(br 91
(k 7 10 0x559a611ab38784fc650534e52a70b3a3897a0e8b20e21567174b95122cb37dac49f9a68c859a9e1f0b0a782925699434943a8d68b29d7a2530524ed38690548c47c3e2e43491c5df6f712b22e9f8c9432568f11ab3879170c647cadf6ed)
(k 7 11 0xab2ec2adda589a63ed7642cbb2c459bb61e9717a4b85ebed261f65e8fb86a4d965d8a09167dc351755bdc1024151943cf31758855a2f0f76828a879e62eb122eed6593f3dc87bb4415224d44a93745233513c90f48c47951659bd1b175da7c11943e6a8d4f827e3246446d1b3555c7c545762353f17046a7c939f842c2ca9236370f5984fe16a909493f3ac7d529303ac7d0f59aada6a7)))
(br 126
(br 125
(k 7 9 0x55acc9f152bd25658adc12e9f589132c54e5dc5c4a5868685265eb706b3c92f5ba7d7a4ec27d872f122515494f977298bbdc17a8ba5c979ee58a2d0626c9712a3caab17489175d9173dc7baec2c4f245899ac49acbea27ba5d3ecf)
(k 7 11 0x47c2c56e4a5de7b825cf30d3bd9e8b1de1394fbbdee67b0c5085599f3d86a5633c48aac555ee8d252a177a9c3dccf2ee2627cbb8f96523f4594853a4453a844593e2ad223dca754d552b2ee7b171de13f1730e3e4cc418974fc5d6247cef12e4193f175388ba0c47cb14ba7d9e47ccf2264f95ea8c5d771919e2f5ee33d1633c679eeef61820c913bc7cf72cc4ad86678932accf48bbd4ed3))
(br 84
(br 174
(br 118
(k 5 9 0x28cf78788fa9d1725622e5eb725e16e6d1d672f77d836a8c36bdd575516e7b9235792aa1)
(k 7 12 0x2bcd31a6fb09519512c30d3898d31430f1a71f5193d27e57a0e779a634e6675035942659eaf60aa71567d88babe0abb0c313efb12f7dc5eaa05b9d5f614e939d60b39868fb25cd35690f156116b77d89322da67510f4b8c32dc9f7d8fb5587dadda6895e91b34c22da628432c153e0ca3ad5455c7ca187af67af7))
(br 168
(br 125
(k 6 10 0x30ced12f4fc5c769764ac1c45c15f359be5628e2f2f76adc4ecbd87a2ea70919793ea98a70f246a7c379062f53e3b4ad3fb0e7e2dc9f2be55a671b869250c3a3ca427c7f61cbe2ef7)
(k 7 11 0x12b76c9c30d4f1f13e56bbc5392b256b37684792aaf5dc5c47e4a6188fa8d4e14e47ccc9fc9443506c37bb4c579ee2ac8faf64a17aa324af75392f3dd3d4d49e9ef1f2ac47d2e539eebd6186b0b39eaec32e4af78b90729cb31671714e234a15b859d7d1737caddb0f))
(br 156
(k 7 11 0x42c3bd6e55a1ef7069c35ef3305bb4e2647d2327b0f34d4621a9ebbe0a4352324c9f21eb77ba9c28e3e17b1f4f61e24c8fa24829a6a7778cb21b1f03faf6468f8a1c8d1f44a52ef7bb0c0a356c7d4e5b88985ba26370d7bbec4654657837916fb5b91b4fe1e43c16f1b86bedeeed)
(k 7 12 0x21f3f18653bbc539771704bbed1713ec38f8833bc61c3e1627b0522e6b5383ee0e5794f3f10544d3e4fd4e57c5d768d20a2bd7648d0f34e1627c34d46a714e77b0c6195f178fab4509f62bc44b0e3e22c77b0e1645cef28d0f3ec10671228ab0553af428d1f15557c4e2e4fc5d91328d6f177d92f28c419467d8a359c5e1eed))))
(br 72
(k 7 11 0x17acf21af70cf778af33cf75e8f786d04858cb0b7829a70d21ea0bbdee0d626d42bd67a2c2dc8d4f857d6f1b86bec4688d15b0512667b4c568ba44cdaab77847e165bb4c7793e5bc1477aae1aa719e5b88dbee1aed)
(k 7 10 0x24d5e10b87cf54e21f3d42d6eb325e1d5ee0757baaeba10551956c30ca4ad238291aa79ebbc6983a95642cc32ada6a78f88b30c829052ac55b4ceaa777829e3693c145bbec77a4e30e3ed37b89588b29e4f050f7619134154e49cf745b4c95bed9f0d)))))
(br 140
(br 102
(br 103
(k 6 11 0x1b47722d12769351129cc34a22b445a9c9f30d0481a1a2ec819de8bab4e212a5b926ad27cc35115109320cc29f2a24b9761a19c9f13eef1da974aa844b89926a11e7991c5ca74f89f0b73acad16b1)
(k 7 14 0x11759bb425eb376830aa2bb3b432cbb4cd1f37a4623e999e66a43ddab18ba7c4f89fc2d5248c699670b166ab27e1a27c1bd3559c2e1e27c3b4bb379562353eb38ba9c8784bccc1e53558c5ca74f84f90f37ac5960a194a4da6ef1621dead1630f8587dcac9f28258c3ddab7))
(br 126
(k 7 11 0xc32dc1de9749d629f0b167aec27dde4a4c55084ba7cbb58c8c419de2de562851f2c499b3d3f2f102588a104b9a73ba8a04b186858a6458a9d5e1334bac423e9758c0d9ef3050902a3538af25d62204b113389962a733d0629ccf0f2559065785bcad2eb14f858a9c2058a20562af79951097528974aac57717)
(br 84
(k 7 12 0x23e0a353ab61662897c7c1dd5e4b8ad4354e2b4755bc2c1d50f5395eed9ca0485a52869daa11da579de1025dd34579776b3b62e2dcbb21eed21e2b5de16677c3d6f0b16e5d8b776c5d2a1de5bc3414f0d87bcc15a2061b1f539de5bc2c5296e15b0b40c5c8b8972848187bb54618b1723e45e168d0d385ab45995e43c45e1eb30ee47cacfb5bbb65f51)
(k 7 12 0x97a1e3be3e23ea72dcef85d342bc40a9e3e3be0a3be170d17631445e1f0b40887c2d4229c85abc85adc5382e8de952055e5bc5d621038593576a5c43e5e85abc948c385bbc819f68683ee1e4bea29740895a5494c35421f69f12e8b5892b76b3c13e5d9bc678cf27d76a53b6a2435422bc43d5ec515ecf19e57bb50233cb310f6790f57a048690243c972ee6a2edda9f58c5cf32d))))
(br 102
(br 80
(k 7 10 0xb10ed8ba7c0f2931fd3eef1064fa9c778ab24dee434ab53b4c77893c4e0644d038b9132470326e91c5d2a3bc8fc0c53a470b13e53c4d175e869a0c34cee5d030a0caa34d2a8b1fc8b82ea469f3ce66790d3338991bc69a9d0679a161acf)
(br 88
(k 6 8 0xb31671710745d670d22e1334b59e7986c8c2ccde7b891a7c4d94ebd6789348c126b3a39bdde52437c356f051174343ccd53e5e88b0a3a6a794fc5c42c7f3aa9d66ab)
(k 7 11 0xb729c9f13e951067993ea922e29c3792e9f2acb70da99868cf3bcb71de5ea1ad330d044f89b67877a2e81a6d6e2a54e3bd17065a7cbb0d22e32cef2dca786c8d2e10d7ba7c4f97acf0de1d48d4590d53ade0a40c4354e9f1173b5364794eb708f8b91347e06cf55811f255b8b747d4ea9049a6cab7b96e26d9ebd1ee5b91f2acb753c343de465390d4984c94f1367bbda691)))
(br 126
(br 80
(k 7 10 0x18630dde2ac549bd5e2456ec509761886a5da64bdde2a43fbed6e930f34b96e4dc4ac8d5eb10af8b84fc7d178684996e5516e5997432aa4918b748e56bd518bd58a9c4cd266196e45c618c3a3c350648c6f21a932ac45df6b748886b4c7dade5645ca1c344ae2f2309761bed3ef7)
(br 88
(k 7 9 0x4acef12b2f47a47c5c4599e7913e2560623e59a562e2ec20e0e59a7e1b2d1668fa1a4dd0d41e665385d4d54726a22e8f370ef45c8e2eab045c0d9e9587905ba54c23ca5d3e41cf702ecb62ecf10d37add2210745d3e21acf0971fcbb174ad4576fb)
(br 72
(k 7 11 0x4993e5bc34ef133031762549fa396f1721a5462e4349922ca70f729cef8696340e3f1796aac538f211f8baad2a2dc8baad4645def2311f5e9de0b77b9de8b11aa786b4c5b8b7a58a3a2ecf2de5e46c27d47a892d5bc5c4f9565c4ab27c7f4986f2a67f5bc35eefb)
(k 6 9 0x8b2a44f9e67922ef71a633caf34e5e4ac9f2edee4d4818bb8ba54a58bb27ca77bc345d8932dd4628c7b8f751a7c4faed2afb0b7518f73bcb3528834ab4cc351))))
(br 84
(br 168
(k 7 12 0x77c2d1741d0d03891eed86bdc7b90b45cf72dd7a1eec38692f45c2dd2b0d3dddaa11ee26f3f2f61621641d266194e610c2f786b4c25e30d2b7bbb60e3dc5396ebd16e2de5e23cb77bbb62e28d1741c29c8f1fd26558a39fd861fc3687518cfe915b93e22e28d6e61bb44f9866137bde1afb)
(k 7 10 0x1de435ee3dc76c0c53c4e462565e8bd77c4c5396f0d69886adc2361af77d8498a73ed6f0d16ebd82a445b90b44dee3de5644d05778b781885a9cb75e899986ef186579a6a70c349bdc7dade1a0deaf2dc20ec33ed6e930fb34e263be0aa720e77905539a629d6ebd2262dd177dbb68aa1))
(br 72
(br 150
(br 134
(k 7 11 0xba49a5c37926f70a337a9c5ae2e12eb14160e153b5c9c7dd0dee9f1ee12697778974fb2c24dee24c8b539ded31074991f1263bc8b40d5707a389929cef91858976ab25c58c1e2eaf20e7b8f741c89889aacd37b9634f4587b8fe62a847baac978b8d3146829dc91a269f2262e8a151bbd4e1174f1628ba0e7ba7df6b7)
(br 119
(k 5 6 0x14948c89cd48bd1c2ac8d4590526ab8c4d4e12aa12aaab25e2eb7)
(k 7 14 0x16f1305bbee4e44c18cba9785bd25ee48ced4d4b751a26fb4f828c6fa8c7cb723eab19e41d6ea109f5d87f26d9e58d475bbed2b1719655844df60ba76a8e9a91afb25d97174f81ee8e4bbb44f957070955084dbb43b4f6c52c52e226ed55c5d5e32cfb44c12a977d927285db1f25e659f689c5d9e0955095632d074bc5c6589583a26ed1074f8931fe5e0db1767bed6f03)))
(k 7 9 0x20a9f0a79ebbc2de7a2553f1562552eaf76c0c5799e5b87babc91b3cb78585ba843bd6eab16e285ded3898ef18aaf0de45b3c818a13165677ade0abd147264a73b55e09749c14ab14e49b4dde34c7da7c6588b29c7f69a4c7daa64f91677aadee15669a2ced113829a6a720a4a8952266d7bbed6f0d))
(br 150
(br 60
(k 7 11 0xef21a4351723e8b84dd04a12c61acf41a5c22e1a818b18b8a0a961ec934bc345592624cab3ac0e8e28672af1623b4f71da838ed8bc0d5e3bc839634920f352a25093558c5c3de822cc7da3ecf5085d58c352e9f030e3f031f70d15e7bc5ea20f741df650cc233cf737c36820f7869bd1702f974839d61afb03fa7c978bacd62bb)
(k 6 10 0x45c82bbd0343433c5096317b487b94e6987b24d5e67c34c2830d3868ef16e67c0c55986255132959e19efb5bc354339086a5cc2185173ec4bacd62bb))
(k 6 11 0xcf0fef769c3429d6677a0634caf28eef1a655986f707b829ee3dd13415335055e1f65d295a6cf03bb4d4e3dd867dade1aa1)))))))))
(br 88
(br 140
(br 102
(br 84
(k 7 11 0x14eef0ed9da5ec708353897a4d8e5bcac20d4e29d17097a0d8e4462f3365a7c7699646d4f0f22e5389b29d178f89b45c13b515de838da9e160872315791c0c29ddf0b2a2a4a6a9fc44096ef85a229713f1be4697bec09e714d84f418792231747aae6611e71292890fba4a9a7916643d1e41a75dad7)
(br 99
(br 65
(k 6 10 0x13588c7c40e6a53d1b4cca74993f1f653c7e223eddb3b20a9a856ccd131355694f1f88b3c30a2267921a094944d11999db2f)
(k 7 11 0x67926a12262667965839926a1226ab53a7c4b847c5cfb65aec8b82ae271729c9fbed9e45e3e12ea78584b88b3c8711e61b1110b4bc88c5c3cb3d2e3eca755cd666ad22e0ef499f444a9d17948a745e3e16649a9e1612139a844d6169725e930fa42949434f2ab9990b0a755beddad7))
(br 89
(br 107
(k 6 9 0x216ef103948ef8fd041854932e224d50d26aef85ccc1e50ea48a11274ccde7977997172926590b41bb44b90b4cd21216309050a216832acfa485420cb0d0c512a7)
(k 7 12 0x42aac970aa9892e6f1573528a9fa3e27489a92659e66632c4acf349a8c4489bb4859171069776c3c0ff114fa1614216333a15569f8b89a91b90bb49ac2e1ea724e4166626653a7c5690687a4e762b43e92725cde9f9784d61ea785825e666f21f358bbbc97a2e0a79ac3df60d3170fb978692262f4910f85bbd2eb7))
(br 79
(k 7 12 0xab47847aae267790621a4ba0d1308b2e88b91bbd4211622e2222e47272225588b11e7991c5d36cf136b70830fa4c9cd9ea71de8b90f2929a92386c5cf241b2ca288522e79a487d9a9298291b11b419842acfa25d135123e1267d45ea248c2b48f20ccba8c466679868508f2ef32c176d682a6a133294ce7647c5d4f255d3b3391a0e06d7)
(k 6 9 0x15ab701752e83091a5cea4dd069b106a795b3c20e665b897246a712e26cb245cac3c92e41ab59e24c86a6c91a8c999329716e13a3cccd3619e8351965aeef)))))
(br 84
(br 126
(k 5 10 0x14e8babc088ccd3e57a0e2ecb11757aec4453b8b91723f3b7db1c2cd2eb7)
(br 118
(k 6 9 0xe241b5c4badc5994e2ec834ab1c578f320d8e0d64090653bedae2bcd729e1ec5079a9c8db5c29daf23868b31aec529e1f21)
(br 78
(k 6 9 0x2bc9195685a2e7db5c41879a0dae1bcab598b38b8d77db1c598d72ce2e7dadc99a2e31cd77d8799f6c7023cc2f3999f6d711195951223333dc5d06cb)
(br 134
(k 7 13 0x18e8ba0cf31f68bb5c75254419176b9e6658f345d8a5b93429de618e6baad0b0d78896e35cdf17049b5cf34b8c741a9c5b844666ab4a44996f3b6b86f2de2efb328fb0fb45d8e832ed2b7522e3ed176b8d71ae53a7cf3099a7e222d688cccdf176586f24d8a14659c5ca73ed6e3d1de5b91f798558ca53b5e4721)
(k 7 11 0x65b5c27d2e41b1cb722c77847b1cc52ddae6587a6f21687a9c6299629cbb15e4fb2ed62eccb0f435d76415976b378831963d528975bc5c5397613f176591725e559464994ec50818bb2dae13e8b99495093a3d3e556382264e979956efb)))))
(br 126
(br 93
(k 4 5 0xcf31ca88c7419562cd2f17)
(br 99
(k 7 10 0x1291f73b16e4992f2f05ba84b31708fc4676679419784b94e9794b54657118ba0c419f610717106fb8f88ba0d96284ab20d4e9f102538b72a21863e818b85b9031722e9dc7df71d24e20e9e25c4352141984cf49d4e26e4ba962ef3)
(k 7 10 0x3792f1714e2062eaf041840986669f2be2e29699c5ddecb2528ba5e2553a12a77a75420c545cacb325efb12a2556717059c5d2aef4badc29ccb8b89d13a97778ef0ef4e90316f174ba563a29c32d3b1749c3ed970325d3e40ca0a1a22d0d53a5de6cf)))
(br 78
(br 144
(k 7 11 0x2ccde5bc5c8b98f1f1de49d3e45cd74191735d760d732de7031064f9e612f30a0cab498df0563ccc819321e6918df059984199640dae9f11e1bd06c722e8243cd71766ba0d411039a96e32d0f40c5693f13b59ee2ecf16e2cc59aee1eed)
(br 168
(br 74
(k 7 12 0x3bc57c5c4189320e963ecad27e4e4b8ef1df291264f8de8f53cfb45e06c71032ce2e25dda4ad1713e95c9d0f40df6b72061de81c7488cae6623a95ccc88a0d038b93f16f4b22e95a5cb590f5bc0df6cf0c733e6642c59c3dda33cb77d8579563ec8f2cd2eed2de2ebb)
(k 7 11 0x1f4b732c5b99e8b19e65832e4efb40dae9f22e7699645cfb22e85bb5aec70ab639ae4443ebb62e25d6eb30d78b88310341ab440d06d712e4cdde45cf341acd8e20cef09f31d17419f6ad0fb959e69b071266838189b142a307bb5a0e2ed767859c5ced1aefb0ed8b8ef33e9681a0d9681))
(br 150
(k 7 10 0x1aeb322e9f0ed2be2e2cdaecb081c9d2f45df685844e2e95142255494bacddab71f63ed3e1069f12b4d94241a0420d763ed2e25c8330a562e2848f12e1ee2e6ba0c20cfb30a5606cf0cf42d0399867cd4b78b9da33c4fd279499e35ddb3b23e76c5df6c7)
(k 7 13 0x40cb31de6b8c78f8b7858ad35c959af352041068192e8b95a559f4f0879aecf9a841936659aecf40d04415de040bcd97036b88b1966ba6a9f1e6107036ba0479a569567812e4199e61569771142c6bbcd8f3303eb3cb7568ab6b8599ae779bccb48d112dcb221e5daccb5b5c55d11639765b8c727d9ead9a8970cf19ecb41984418f3598d7658a11064db5d9e79408f344460d0625c67a0eae959852b17))))
(br 144
(k 7 11 0x11f2e89f43c4d966bb9ac5c205410831ae994fa5d9e5d882ccc205e74111e9a94b1763ab424d8e6b88b1bd9e282c712e8784ba2e6ecf7985db5c25e6649c9745b3e470d1ae659764ecf363bb443d3347e2e31c6bc8cf386879977170f3638f32dc46d8f3b6bc345996e5dc3dda85)
(br 60
(k 7 10 0x25efb45cd712e4088b45e0645e1aaf1ae10f81c5d5ecb1176b90f1664d8cb9a8cb529db174faec4ad0f2bc41a5e2e25c9aa64408bb25e6a25d4b1706ba0d2efb4f84199703079c353611e4d09a8362a5d16cf24e1af0b4bc8b999358b8d776849d3e76ceccf13b52a6a76c5df6c7)
(k 7 11 0x31c639aeab1332dd173b566538a73b5ae9712b5b98e2dcc74f9172dd766bbec768ed878b36b9333b4525f6216b34badc4a832bb566bb8b90b0b78bc0c9f9279da2efb63da421aa7598579ae836587dca50b13e2b69759bb56e16e951da27e2e6bacd7661)))))))
(br 144
(br 130
(br 84
(br 83
(k 6 11 0xf7166b732c49a46c518e5b86f4285b9bd2a32c4191b3dc7a9327cf314691adccb0d057a0ce243c830f641a7c57bcccabd10651c8388343ed73f09124c59a4683aac6ccacd)
(k 7 11 0x2556eb314727c59379073dd06cb041abd7ac5127335de24e0e2f58a32d072bc2759666bbe8e246bb08f498bd37b2dee9909f2ecc52cc20d3ecb8385e906c532dee20c4e89327d06cb21a5e8832556623a5e99a9325e9f659bd8e48c49a8eb312637b1c0c2934187b8aa25c74cd3792741c839953ecb77ccc0f7b5b2cde2cc4fb2e8e2cd6e0bb37acc8312a11e83659ed3a0cab332d9a26c246714fb2d7b17))
(br 76
(k 7 12 0x2ec5ea444f86f838831bdaecd09f658bb838cd2f45e99a2eccd17a37abd36246bd19666a7cff476b8cb2edef4309b29c975e8a397c9d598d713e9b2cc955d8f717ad716191a7d97270976b966c51662144f89341a75961bc1bc83a3b5d9aef)
(br 148
(br 83
(k 4 6 0x18e59a1a19f1d77a1441d233f89348ddecd)
(br 153
(k 7 9 0xfa38b2c3360eb31ee1ee8312a4eb2d9f431076396613a5ea7d972712632cde7b8cb2ed5e49c6697a4a9bd9e9b15e6794723a936383788349b1ccf48b146599e10a48d1e1a19e6f18e65a4e3a5559aef)
(k 7 13 0xab28677a7c778cf629668b0cb4dd8e6ba0e778ef2c8c52cccb1478699aef45a4c3365e3bc33d366586599a9f6b966335df4317a6596707a39271965998f070ab8e99aefb59bc284b30fa35cb34e964deb70b383842c1e1a41d275e99a3bccf32cb718a25d6f2d18a488ef2dd0b0d2862458a93af42dd6650b35162f44f98e197276b86bc8dde5bb34fb4f)))
(br 164
(br 60
(k 6 10 0x176678bb6585dc1d67331ae59c5c599ee3ddae67d0c4584fc5d7622d9e9b1ee6591d1170d2b59eef08eb1cd74984d1af0d474bd378f73bc96a3a5eb3d1648c8ec0c26cef67a5e2ec5)
(k 7 11 0x35c45b2c0ab669f60e8bacc28f0766a9c7b9ae67d0c6b99645d762f48b22e45a759e9b08b256a725f3363886a1437a759e32c5994f4714ecf66bbc33cb74d86f6295a31cbb23aaeadcfa33c67d0cef0cf77aac33e8633dde1ee67a6c67b5cb35b9bd3a1ae9b1964d966b709b2ccdeef1de45b3c09b2ce8e6f77ccd9a59))
(k 7 11 0x35d4326cc50d76797a31451e9ed7639c431e0e62845b3d3614337d05176b9170ded731d675b18e49d3e31c40d27a38c799a7c639474fa2d5a19ea307193a7c639ee6ba4d7a09a6f18a56a2e5acb065ccd3a18e45d1c99c8d5aef)))))
(br 135
(br 84
(br 60
(k 5 6 0xed11f1722ebd22e769173b5aec513d8bacc51d0d1aebd4c89d2f62ecb)
(k 7 12 0x2644abb4a718a6b8f35392b29d6618a8f2cd561e6cb09d3dc8dcf597170916bbb4a71ee4594e29de629e4635c9e93acb2f62e286d7156c57694507691ae13ecb4e95e2cc919e6cb4584f4bb274bd41b5c2163a4e97acb2ce2e1271d3341c55ebd17a9753d5491865bde3a5e86b96665c746b996bd3362e2cc933cc499ae7b8bd57a0d4e65))
(br 76
(k 7 11 0x35ca719ecb1666598c6b8a735d9e3dccf659c4769ee106cf08367a849199ed728e7bb2cfe12a3589d41b3c5eb5c27e8e7bb2ce34311635ccb2cd3a05f50b3cd72cca3b2cf32714635d2e4dc67b2d160a7a396176a5d66c512628e4651d663dc27cf3476599aef)
(k 7 12 0x2dccf29c2cca15bbb432dde2857a51d6632c43acc9f0d72aaf424ecb27aef1966baf6474f3e8c518ab309f9d94779b2c31596cf458cf23cd72b6b301c53e47cf64ecb06ba0c31a8cb39ebbe2e76867a84cb1deb319632d9e8b3b6b279)))
(br 85
(br 160
(br 76
(k 5 7 0xcf0fd1fb1367a7c40cad43438bf59eef22e1560eb3)
(k 7 12 0xd726c2b59eef20e4d9ae49d669d11f539ae51d6631cfd3341bc41d1d8e77a154218e6b93659a74b32919e24e5f147a189bd1dfa8363849c93c1cbe50c631fd06c7568568f741a2625e0e8b0ad83906c7629360be3898abd08397c719398ac76b8d70819fc8b418ad47e2649cc5a4b1d662146ba8c569ae971fa4590d3f4decf1660df1d509ae24e8b56b1dde79))
(br 150
(k 6 10 0x26cfd27c629aec718eb31137b88f678cd3160e8b1366b96626c48cf2c5a48fd35c67a6cb3246c594c5c31cf2ed1766284da7c9567a64265663f59e41cc524419f4b34bf58e25259c1d9aa7)
(br 145
(k 7 10 0x8362936314bb89abc1768f89bdc419361274ca7e26cf116a70fa51e2e2443c87ea3cad48c5c8690a255fa4e92299116a767bbc3bd22668aac6d52132525daa93bcf225ccd50c336523cc9cef17a2f62e76aa622d7)
(k 7 12 0xef10a3cb1c8b889c750d334dea925231cef33d164d53231cbb35c33d1631e671d378a9334bb1aec71facf8b8d731dda7b26676a2e5d99e35c3f9dea4ab58e9109b578f341c4752999a9e836384dabe2e6baf45e91644c67bf4aa83fb348550ca58ea7))))
(br 80
(br 76
(k 5 9 0xd731481b343160609f8998a77a161a3cd0344d9a0834baf486a148189f89b3646cf)
(br 148
(k 7 14 0x35ccf1ae6399e23f0318f0744e826f19e1e6c783a2c7e88327c6b99e639674737889b3cc7528d72b70744d6f17079b1dfa66a9c1fb175780fdb5a0cde31c5c51e823f54ef317a1fa711074ba4e819e493a067da094e93638592d6833cc63c4d9e28d03254c75bcdc77895bbc9f5b8a7cac41cdc5e93f1319aa713a20d9aef67853b349ea6e77c0daf23)
(k 6 10 0x31c81b3c83adc3cd8e40dae2470d40d9e3ce0e19f2377b3491a2e6b9664bcf31477ec5c40e5e4cde68bcdd8e12da198a77a0c8e8ef919bc77a1a20cef81a2c77c5d9e79)))
(br 145
(k 7 11 0x40d3762b3c5796e22c9567a3c2d317579175b81e61a8b0f31767a6c3f57a315110694592d4abf59ea72be94a2e4c88bbdc4a98b295b820cad8b94e29c88cac53d5516692648690d6295a7967bbc93879628af46d52314cf778314ef3c953611bc0e2cf314efb0a66061de6917a790a75eaa622d7)
(k 7 10 0x10345c5b8a767a2c419ae33cf353b1c329064a9173cd4e41d17a4acc41d175d90714e9ac5c79bf58e22e9b20e8bacd6e14ef31af031fb17679a42b58e22ead26d9e22d3b20e81cbd170d71168381b3d8a7919e35d3e3156699))))))
(br 136
(br 84
(br 130
(k 7 11 0x8327e367ba4f891ee197173de674914e6591209f65cccca2ed2b512ba41a1e958fb5d8c710695b2ce232c6396eab8b318e8395d74b29d0f799a2e5d8c70c7999f62248326e2e9f658419c44f9954ebd05b9949fa6698a532b43d66126c72dd2b43c31e6623e2e9f6582467e95d247bcc49f91641a56879c54ecd)
(br 125
(br 60
(k 6 8 0x11f172ad8eb32a28388ba3dee27d8ecb18e659492ea29a244cd2b4bd26715e84992f4d93347d259ad7)
(br 50
(k 7 11 0x10745c21a9f45ea2d713b8ebdc546768b91b3dc236836bd4556c7147476360cb9dc75ee2528dc3495a5e0c6f79dc76a2b70a727d9609729cab2669faea248da7e8310f4bea21ce7e936baf45ba8e29e562cd3d87824d4e3dd3f41cc5aecd)
(k 7 11 0x3dc879318b87520c6f95acc8389523dee2548f8b8c73dd06cb1334d52b8e88da7e835e93566b5caf8a3a770f10f9aa76f78e8a703aaf636d72764f54747e36c718e65bdd0651c5b98e1565ec8daf1b2762f64632c1c5aebd97bde924ec6bcad2f136599963d196126716baf4599969da8865c5c8badc9fa8e8fb1c4c48365bddfb55)))
(k 6 12 0x5337a9d7ad722e778aeaa6bd3341bd7a66c5c66bb5aeab0792f59605791e83659669d1066baf45988f65b362e20c41c5d2b22e95acdda15d8e841d7449b5d7a669954f0f)))
(br 102
(br 60
(k 7 11 0x93c5d2b0d72cc87b2e4e286a0b5e4632cd795af4878b331c4db3df7351f6638b332c919f6d75e86bc8e1a19e9b95d646b841b5d7a2ccd74fd2b4360b290d78b8a3accd79384db3c0fb2726d3ed791865827e670713e97c5d666b9fc2ad3e7b92b679ae1235d93365a7c97a564ad3eb327ed78ba6e0a2cc67a6c4db5df749)
(k 6 10 0xb74ae1eb331c26ca735d41558652669f965f6176b335c59cbd431ee6b8d733c3dd9e6ba4536246979bd6e5982d2412ed75e8d7508b335c27d961fcc75989f3dccf4dccc3fa9e0b29))
(br 126
(k 7 12 0xc722727227171168ba4eef1def71664bd27779e433e1a2bccf5ea2e2dc8eb3dde5390d21a4abbcbd55877add432301cd8e33c554b8555dd4491041d1d8e0e6c725cbb7b92367da444c8363a851233c5d906cb09527d6e10e5bcac9f28e58e2e8363a865232c86996cf23a27cab41855c7d6665b1cf2fb)
(k 6 11 0x5984db3cb732c4d996bd0f233cbd50bbe461c4b30ef5eca44d96e8b88b15b1777d260a1175e9e61e142fb0b37d942829a409f31d96fb9a9171075998efba4877acc679dea15e9e6a29d))))
(br 125
(br 126
(br 80
(k 5 8 0x27ca70b24ac974a93eb7081aacde29c834f91d27d4a20c8710341aac41a7e8e1fd6ec7)
(br 60
(k 5 7 0x10d12f0327c41af44b906c720e63acc4f99e15181a7e8ecb)
(br 150
(k 7 11 0x31c22c9f24483a394b1716e6299627d6613f1731d06590b331d065d8cb29d3f3504892f1728e4bc0d6e0e69120c9740d9e2071d27c836388fc0ca896f175da546798e3dcb7488914f94f1969f33d770d)
(k 7 10 0x40ea29fc1c7b9071ef2b5b8ab27ca3a0d8f1b18e678955d825d2b2b5989f2ec4e89f54a0d96544f731ccf2dc5d93e33c8f27d06cb14641a9c7b1720614a32cde5b9662e10632e0655a47175e8c722d3f16e6794e2ec8365bde1b41))))
(br 150
(br 99
(k 6 9 0x4eccf5283fc368f431564f8de4ed4a2923facc8fc0e8f2713e5d86b9ed3a27cb33c8539968919e44a55233510d45ccf4b8869d422d9e834291733d22c518a4a9421d5662853a224c525522b7)
(k 7 12 0x418a748c5c16447c0e3a48adc48d068688ba0c9181b3c1ae9d0fe4d87f81a459e23a819036ba74236a39bc978b92f33e06915b8d72a31733ca799eb75da5435e060d63fa44a390d6b9e64e1ae659fc9b6790745c4a91741cf29b5d9354342ed033792e91044d365d8cb819bd22595ba7c314545769f8b88baee0e1d49f0ea4fa756eb3))
(k 7 10 0x18e4b2ea1e5052a88bb2c7a6f0d741d7665a4c4a91740ccab70ea3284aaec37926cb308655bc34658cb6391727d4e4351746c499944f926796baf4658a94d4cb8389f2a424ca94f841c5cdebd6b88b9bc27ce23f8b313ecb54d1d356389ac0d9e1430345c9a92a54c6d6e9d)))
(br 130
(br 102
(br 91
(k 5 7 0x1de891de2cc491669244d4f166a78683aa9d526f)
(k 7 12 0xa72266b89f6594e7f2a435ccb0cb99a0d3e5988353bbc8599e4897643503216ef6b8638f749c2ce0f51869fc819271af5333d7a49ccf86a6c5994ea91666793349ccfba8cf89bbe8e6f02a69eb324e54b2c54a9d8e49c5e94f86c2dae29ca38a39e53eb332ca29274fe1ad777a4c2f49b17aa76789f99e49e9ebd6b89b0d2a729e99b2c24e9fa64a7b5b5ddf23))
(k 7 11 0x77a0e931966f2dc379265ba9c09f24d9661999472dd4f0d13627d962374753af43796e8d8659df338ea743bcc76582a9bc83538590ef3da5699a546598e5baa432c6ba648b498d716713378cf3bcd791af53b4509d6b9492929d5b853a4c4aa7ea49bc44cb337add8e196cf2269bb1c4be26b7132d7818cb1aeb30eac71473aa2c9119649d8e1bc8b29d9e22ca75ba161b2d))
(br 85
(br 150
(k 7 12 0x53c4c19a9929d3e33d170d19f0320e22c86b5c85a9d9ab32929a8cf86862c4c83a8f0da090d20e41b144369eb345885d2433c9f4299a47d233519a225230d53b1c2a8b37e9361ae539665526c86966fd314de0b34f9766bc9ca3136538a72a9aecf9a91329cd79190719e9b091142fd6399aa709b66b5c35ca763b142158a10e9b1fca766ace8f17)
(k 7 11 0x13345c4d62ea0a7445cef35d7a19e9b3bc5eb5c24f0744d7b414ed1486a66147629e4a5a8ea18b93747c2863f1729cef91854e0e8baf4599de488b341cef3cc3682fd21a5e886a0d8e4d84fc5d6626b0b01369f919e666a0c3491c5dae2cca487d9ab1c3a8d734af4a8c354ecd))
(br 80
(br 102
(k 6 9 0x27c899af032cc8b94ec714e0ba9f678939758f0d02ea6e1a435de216835e824e168baf5ae3cc3ce1a8322644d7a86a4d8f371365393e7789f21681a0d7a20677c2daf23)
(k 7 11 0x18e5ba46952168b99e6b8d791af428253c4c85cfd8e0de52b1cb72746796e958b86396f172745b93a958187993ecf067bcc92c72dc09b4ba0c4da7d9e0fe9f282f318b47639e61b2d123869de5989bc5cef4348b94e955b883a2c5986f41c5c86a9c319e6504a749886a06933cc5acdf1741cdd8efd))
(br 150
(k 7 11 0x1ae33d1f53c2c13e5d1bc9307545ade0eb30b327e0e2ce173518a0b7a4c1d1f599490c267ccc996bc0c6793e6384d50679b1d4e33c41b1d8a29d0723c26d9f1f4a862d24952924a9744da4e62d1c5d8cd4fcd4254ea4fadd671723e31e0e2dccf19e8b4d8c76b867a2c6792633e6633de6c75383cd8e27d6e8508b09b1729d121bcb73ab340fe838392742dae1bd350de4f9e7478b9e5670d)
(k 6 10 0x2747794e3bdaebd062abccf8f9de6bc0d0d14e3bdae077cccf2d786b3420e2e9581e61acf26e8fc5d360c55bc5dde0eabd21a79b3d4efd)))))))))
(br 84
(br 140
(br 118
(br 144
(k 7 11 0x1e69cb0cbb0d3478d353adc34d1e53a3e11a43ab63679b1c41a5620d4ed70bb6bc8c0ad5d9ec9f8bb20e6aa78bc4c3cea21a6b7ac86196f2b166d31ae5993f53c5e4a29c30cb7959a72f030a0d862cd6e6b8f353ceeca2dcd716e7b18a5bb4c9d8afa58f334ea615f17a7a9e6b0f)
(br 102
(k 6 10 0x1119f89fa851187a9c87acc7d93e8791145d0f59adc20df62341272b97a0c53a7e22c708da35424fe224456e22e55bec24ce224e97a2f514fcda46c458ed7)
(br 168
(br 151
(k 6 9 0x4acaf1f6d7256c30309a6ad4788bab5f614649a85ae0c2ad2844e4ea5684991c8f87a5566b70d3569ae2569b15a4ad06b312e41b5e22c7)
(k 7 12 0x8babc2bd5a45d36c70935d90b50cf363b5c29c3ed5a59b1cd79f87f4fcaf8b8b712b61a84c516ed72cc5b9664dd2b619e6a78787d9af3f27e95c3eb28722e25c52c6f9f95f95a9d861a70d256fb1671713f378a73ec9fa56b3a5c3d6e21b270c39fbec23cb39fc2c869f65bc5d8e950d32854e14ebb08d53942b78b9394ed1706f53cfc5b91737cae1e22ebb13f50addaea3))
(k 6 9 0x51a9caf146d70c52ce1e13f8fa8d4ec30d343a5e4edf6c713f6b90f10e87a9d8643c55b5c27e5f2dab2a54d359cbd6e20ca747c4fe764fd0e55a546992a41cbd8f11))))
(br 98
(br 107
(k 6 9 0x1e68332c8bd44a12167d855926fba89fb2f10d999333cca8a0e2e4bc27a0df622e9fa0c4e9faa153a1c559513087ea9d42a31337ea463f62f21)
(br 99
(k 6 10 0x23c7b1374788141bcc8ea1a8725e798f386897d463a6f0818589311e8144de6a7156fb0834ea5e9a94a1053ee3a7ea0c50a2613f23d0705a8a42ad0fd41bcd0317)
(k 7 12 0x11756c4bd2141b0c4991761b2c85a664dccb2424ac7743c7d8613732e0a52d444352341a26a1051569fb210b34ae922a32b0a1569ee6e2b4f38990525d9606d65d44fd2a243a5e82a427741a062eaf0546b26121681186a1186fb06f308fd1870d50a8d218f851b0c9a93551c2c9ba7624e722066af3878518832629b96b99aee0b5110e61a842bd062b60a89a04879352055a7ec862ea7)))
(br 93
(br 144
(k 6 8 0x14f2782a2f5110515b17639ae7920a9181851a0c28d3dab499bf62eaf1062671765a564d4418389acdf1748c8bc154e9d)
(br 168
(br 130
(k 6 8 0x133479847dcfc37a4a7d89fa9cafbed6f2716628cfb4dd4e22596186a732d6e13e1bd4f5b3ee2317)
(k 7 11 0x88c5c61a2e7d90b3eeb23ecc311f1788b1c55a162962ed722e22e79a9ed61f6d729d6e2b44191aa78889fb5c619f64450b222c33cd4f1f186445f61bcf353c3eb28718642cc35393b15661c449ba3f0b638af1f647a1b118b8a730c1ad87172acfb5ba547d853ade2e0f337a9cd71ae7dadc5bc5cc20de27f0b30e3ea72dc5b956d711f9da7ea58ab1f641cfe1a56c5e22a3))
(k 7 12 0x4a44aa269d06b9be6661a2e7d9352dd595389d10b87a2eaf4a91735c8ba5229e173f5192745e0b3115e35ea628c959f82254e551ae7912aaf8b91726629d073f22e619ae7923e415138babd5a49cb72267da4e8fb1c185971724e87a3e8ba9d3a29cd74cc538c729e971f9c91f06f35a27172bdfb11)))
(br 133
(br 102
(k 7 12 0xb716eef039c6d61223399f8379273f223395984e4de49a9cab89d53b0dde8309fb4e3e0a741942c3778871de7b638d35bab4264585118f8871bd433f27e4ebbd1753837926ef0d3518934d49f9be36a7599311a6a72364e9a6b35bc3c126619286f24dde0de49bbc49c95176388b5b91f55c54d5753cdf1b126c708b77add4ed7)
(br 99
(k 6 9 0x99bbc4991e4aa9c77a4a254896189ba3ed353ce4899664dd4ef322e14287618ef08f77c95173d92530da644440b4c1dd86898d68d53ab421dde978ef21d2f9292f8b94ed7)
(br 91
(k 6 11 0x50bbd0d0a19f93f59837cfc214752060a89ce5df1d05151a8e8c34ea55de53c4ec948e93aef59821da66d4754f0f0b38b88d458a16182864aef227173d94e43da6ad08b2751729d0ed7)
(k 7 10 0x11a4eacc8fa068ba1a45d3a22f1f34d5a45c4093b5759abc9c93a28d578e9398696603aa8e3a770ea875087756bbc9c939868ad2c28323a34d5a9523a56a8e7e0de509662cd0e51cfe1e050cfd46818b89523a568a19cc14234a19fa8ddea7))))
(br 143
(br 97
(br 83
(k 7 12 0x7dc74f32669dc442b623450839fbf43ee3a8b846ab6234b1398e894a2f51868ad475f62b62245c753cdfa951e6102f326a88ce61a1a73f055869de6983d9fce63a34d5a0eb3f7ea8c7ea6a8bc845347e2889d4c8ea8ba5227c4fea24e90e94a0e22cd)
(k 7 11 0x59a5c25d66af15a284a34450e3bbbc8ea2234e5e20d6604fd46771147446ca542c70f688888c5c87579174b840a228363835abc9f22e20d3ec71f688a1d5a25c41b1d6645c6390e4b984fb18f114aa744750d3343362ead4f821c9588a0c9f10e1e441a1c9588ab4cd6388ece54511d45d2f309175188bab4ef5115a21e72a2c45de89))
(k 6 9 0x12f49956d73ec1d4d78891b2371149a9c29daf1704a8871ed07119d895222cd19a9f5389d10e29cf73b7d8cd484a8a42a50fd90a0428aa8a0e9666c462ec7))
(br 148
(br 83
(k 7 10 0x15e8e9e64fc5cd708ec15263ec88c9d134f90544de6c720a9b9118b895d1450bf5dec31513f5de13f82c9c50bf63a49c50c4d3e3ec083614689fbf542a36badc2ddde186c741888c5c27e6522641469a6b711a0de5550b1d3e24d1713e49d26c72ddaecd)
(br 73
(k 7 11 0x1964dd86ef0fb7e8c3186a17792f1dec310d32e4efb8e8fb30c30b3461a853eb704f90679986a213e798f395a34959e69d5092f041985969f66819b2b88a3c30acc3cc3ccdf2b4699aa1928544fd41cbd3725eb30419a73128656ef61b1c1e72b4bd256388b24e97bed6e28486a7e8199450cad9ad7)
(k 7 12 0x3345991365abc4fa2e598952cca108795c4586ef07993f33309862cc619e6a137a6a5280f6838b82ba0d872b22e7da7e22c724a8b882accde699f61ad4289830acccb1138b986545f6a18e8c344c6b18630b353eb713e4bc8763881a1d6e2859ad7)))
(br 83
(k 7 11 0x1170f3335ae11157a5c1ad3f569052555e8d8bb2c34c9d8291123b0512782a7e761053353e414f66f0a189a0444c46b353f118b921040d449d93c15e6c7086cfe0a7990503abf5053dc8dde242fd4d47ea044fc462ec3)
(k 7 10 0x246529028889720c6b61b2c1ec990d68144596af04bc8d0513f1765895c14871fa4094b1761bbc97a4266b5c6195654521798659ee2e7d85290317898c33cd3f0834acf3509bc34a4c4d9665084f906613ed5a8182844cfb4f9138b986ad474619518bcae22c7))))))))
(br 136
(br 105
(br 83
(k 7 13 0x1264fb2c3a875899ee1d43a9ac32e76f728f054991f44cf70fb44e8b054fb1c28ccd44e7e948234ad9f93f0d23ca17689115a8f19a3a95b3f8388f2769f11d3a95a4fa4a24f55284486bf1376cfdee41d3d4ac4fcde9ac94fb2424ee56ed87adc44926468f712b87a3ecd4181fbdccd4f88f9de6b3dccd1ee66a7e5210d3ed5583cfc95c3cef21e9f4384fbdc1133f56c1c95bbc9da629ec3e0ac3)
(br 118
(k 7 10 0x1073f47dee56b0c1ae567d823e7e5128a8d8992b3ec24223e3af79f93f97c4d421ad1d2922c912509d439ab44399a95a4b0f59adc27dee0f2ab8f94347c27cea5752b43d565e11b1f25e6b2567da3e47e5e7925e7d93b8fbdd5a1aca3a1697a1d66c7)
(br 123
(br 97
(k 6 8 0x10e9d092c1d0f0f030c75f69f13a8691f2764210e8d126cd10e9d9fa0c13f43a763a21d061853eef2766392f3ed6e1dc4bd06fb27697bbd3ead)
(k 7 10 0x2265089f4daf41df3b4981d6ab2f2869dc3d6ecb13e27d5a27d361264fa84ad6381bd8e47a4d973311f4b93e1de8727d424bc9f4d92f4fc4fc4c8f1474fe0ea15b8aead2a113ead63847a8e97a4c979124750f47add9725056cbc4bd368723e9788f97ea25684485fa8cbd369f5e847ee29f6388f047a46a29ccbc4ed1f0f22687a5ea121e97ab56efb))
(k 7 11 0x1569727c4ccfb4f956c713e778d651b0c639967d88697aa118e5bb2e0e20ec377813ea1929f6bd31c4b88317a791ad8e15ebd56b0e3e931477792b8390710eef6192b31d077d87933463bec484cd4b8c756b0e3e48c65c1c7d9665095a2b512659050c2cb4fb1e669d0c76192530ccd838b708f99b1e2618630cf266c1c23d8e5bc4d5a4bc89c1d0f18f3311d2b58e87c95670b))))
(br 125
(br 123
(br 99
(k 7 12 0x20c545225686f5d8630c623cf76341c5c23ca13188ba3e26b713622e89d4d4315a5088d7695f6bccce635cc61ec258f747151838d799a873b41a7c9ea7227e660f69fa3853e26a9cf489d1c41cec46d062247f89ce457d0d4195357ca7335084f9071b2be4fccdaeab1764ed064fd3b4f89fa0c3594e9f5091f1fc4ed3935a7c3f9434fa0d5ac3)
(br 97
(k 7 10 0x4fc86c748b8612249d9fa0c2790a32844d7438d457a9f21e21f1709e158ff3f4189f9bc0df519fa357616f3b15183cfd3ea70bd4fd17878a8a1f1725e9f9fd06cb13e27d4246843cd4a8a0a4d51f43cfc50935a8c5d06ad)
(br 91
(k 6 11 0x15348ca311624546499949aa1a3f5518ba3408f1fd23531228783fa46a6653184ad7c489948d4e62623697a1e652a68d49b2c4993946ab45467a94818e731b2271d86a2ea1)
(k 7 10 0x12337a6c931261fb490fd379c512ab0ea24cc25fd4944831c6c308c65247149cbea246d3350c18e3699d25fa9f0972352621e4fd0f6b8ae9494cd53a8b5e5e935eb2c4f9569189b23c892ac43a0c2367a0de499abf427cab44a9223ec6a9d462ebb))))
(br 93
(br 60
(k 6 7 0xa317b4565c5c266cb4fc1c3a917928559d6722ac43b0c4799717a8b1c4cd569189192ba8cf62ed7)
(k 7 11 0x2728d08d8bc4c6ba2ea322f0523e0e2872547a27a87254a226695c1d0f2571f0cb0aa899ec5d1a45e0b5112645d0e61851c5c51a9cc737854d138b986872895141cc7828c71174950ea71ae5395487ce49e9175189f45c41ca353b0d135146cfc29ca229d1a0c346a9d0e23c514a84793e2deaa46c5e2613e47c5c4fc1e0a9d))
(br 118
(k 7 10 0x45c21e57072369fc3c4b821d5a9f8391b09f9fc1c4ad0f0f53b0c839392a294846a4e732b9795114f398782cc9f35e522cc56a2e5f4527b1b8badc538a7469172371f18659cfd0e27f514e49faa28d4a89c9444e4b28d6688f91ba3a669f13e61ab428e999cc834f93355b5cf2c7)
(br 83
(k 7 11 0xc30875e98e5b8b76685ea4c99a1e7ed709f9489f998873341054fca6a2c39fc1c31ccb4f96e27d8613e41a76be31cb30874fb0e7e52c898c34193d6b8c316f134fd145851a1074b50bf653170d75e846a2d1b2cca35b895a2e20e7e7161c3c49a2e26689a7d8e0552750e4ad3f66a0cad11b43a7d871f)
(k 7 11 0x4f8659369f5e90da8c1c2a699879a8cbc4f90f3f5eb5c97a268784cd3ecb30e0e45ca8cac9f5b80f68932e8e831fb2b0f282a269f0cb4fccd8e9d0ab8384eaccaca5e24d429f6184f986559e418699d464a1ec619571b14d068710e558ad61a544393e14c3f4a71b55c4c3d90e4cc89d1d564f879334475569521c9f61a758f1f)))))
(br 130
(br 93
(k 7 10 0x89b1d07065c3c65bde8624e8d274ad479672524a49d0799923418f737a9c4cd5110d41a9e0ec324224e99c4d5ba28659866216e6d2b44ce1a569d47ba24afa7692524599648909d2bd4e65967459e80dea7869675b24a11e8999c1ea317)
(br 123
(br 101
(k 6 9 0x2c8a39bca3a5e836388325d5a9310f928deb713328d5a8795523c631ed071729615f1722e97bbd064ed2f243434c61ec3)
(k 7 10 0x13e879c4a7143a8ab4127258395d2b42754256c945691f177793b21ea348d4eb712615141cbd3b276a715b338393b4bddec713a2f4cd4f9218792124a97d455a27a4868698c3c234bd4f88d27506a10a19ee4248e72ad77845d3ba892377d543bd06ad0feada7c2249e9c6aa508ef98c3d4ec3))
(br 83
(k 7 11 0x20c32e469fa2aa31741c89a5691861c8e8a48e72ef16e2758615e8313f989426f5ec3c2cc5693ecb30e2e0935693ecb15ac38389fd1c95c5cc314251e2641d133fa7d8f3313f244434cd48adc63a7e4e2dc5ba4461a0c5b8a16393f61a7e0e10650a76c725689a46b72564fb0ddf29)
(k 7 8 0xef2ccaf24ab712b44d4244c86b2cc292b1c2cd8e31dde1de57a0c2f5429f83b0c3bd661656e31e4a31c4ad064fc1c83a564fbbd860b2cb09f61c1c658cb8babca79964f83d984c35689f12a27d975f95b1e669d))))
(br 135
(br 118
(k 7 12 0x4692b0934aa4a95c1d4212651a854e48492a5628e2e8d285aeb720e95895d548d5391710e49cfc90aac7ba34909174ad212c945484e2796baec4852b41843cfd2b24a95c1d4247d2b0a19fa568753b0c45d5e668a76185bc5d2b4b9215589524a53a1d170b79ccac2556e53c84075278ff3f2cb351a4ac10a3fa556e2de365798c29d9a5bcfd42b3)
(br 97
(br 83
(k 6 9 0xb34ad1710e45dee334ca2753d23f2133477a7e8bbdca2830ef4fc9f8f97a8ba3421dde5e88d2f443a76aa42c21cf75e99a4e9c67ea1)
(k 7 12 0x3c95707284af14259a1c4493a22455a75669703ca240c27b50a750eef04a8ca972dd662dc4a9425ea1ddf0b08710e792355ebb0834fd4221c8d20c10e5317b43a0c438a641d467e2f642a1838510f6871e44eaac8d071aa93b8f9514e4f246ab418489569314853a5e843cfc1ed0f3b8ea85de03beaa931e436a34fe09d2268698cd52f3b14b5792f170b24baf596f7))
(br 83
(k 6 11 0x1ee9345ccd2463dccd49946bd04ecec9fc2d0e35d7a66a0c28d3d3dc43c947bc5d6e28d7a27e95d64928af5462f3d4848bbdd7627e6b91eb710b9fa2eb366a348e93a24d9a35d7aa1)
(k 7 12 0x2468ebbcbd046ab5de0e2d75e8b709320e765ed7596f70d75e86b8a1a1d4b4f5deb70cd6baf61620e2869523ca177adc5bb2dee13da89ee2ccaf3de428d196598558df536b9e577251315b99608f51b2c4ad96b308315ea8a34799eb5d7717))))
(br 80
(k 6 10 0x112ab24cf224a93669ee106cd3dd4ebd117579177b866946bd3dd175388945c51a9c56943419434fbdddec309d29caf94a1624a2be2f131318b98692bbdeeb7)
(br 85
(k 5 7 0x51c92c7420deec326c0de931ee895e8f75d8518af4a91747aeddad7)
(br 75
(k 5 9 0x10b47cf75687bc947792b37a9daebd0aac5d3a35d4ecb0f709cd0dee9577996b723e45d96c3)
(k 7 12 0x1170f741b0c7b876abd7645cf71eeef618f75bab427c912b456922ef495175b84352b948f7334a35ec7c7b89f948a35ebbc4195b17618518d69590d23e27173dc9f9458bc7d76a7129938c3495de0bda2a7c4f95a4aa9c1551e2555ebb8bb2c42ca75b857c5c7694f3f3dd764f51b176499e4f75e89fa9c53add9ad7))))))))
(br 130
(br 98
(br 55
(k 7 11 0xa73bc23dde879549594783a1ed309183a1eaf0774b93643cbb47bdc22e61a84659c4aa15661bbd2311e49916cb22e559074dd86f71ec74878cb77a0e1a6ef9189bbdd073bd0f5587b88b24e0e7520e879b5870d18e30cb331c59986ef1ee5392e3a30cc745c30e86f7418af23d2b186d30c3b5a9e1e4dd435da7461848abd3622ec74181c5a691838f731d9622e8327f0f10f36aed4ebd)
(k 7 11 0x61bdc439374ad86ef13f1fcef638b8a0cd340d5e2ec77b1cd32cca74388b26557470c71073be66d30ef43da6a74394f4c48ed262e810af15e3fbdc4b8976583c9fc45c0d5eef3d8458feef116af21e7ba5ca7618af136f721a30c998e87b4ebbd572312f10e5977869bbd320a34385520c7934ceeef6192741c2be0f4b15e9b21a5eb1d4e93))
(br 123
(br 101
(k 6 9 0x1024ccdf1710a2c88329d8e274bd2b65e1fc6f0fe9290d2ec5937b1e8e9310a43cad20c3c9063b965260ee8329ea18e30f37b0c39a8643d864b897b0c234bd30977433787b23c8b29c959bda6b7)
(br 97
(k 7 10 0x10d13a868b71be870f12fa8c7434c69ade0e24c48cf2419ec1de461dd26d377ab49190d2349d2f44348d2b6a2932de0e23461274b727697a4c1d61a4693a569eddea10bb468a14284193e9363807b30d7eab330eea9cdc4e50f1c61a4748327d3950cfcdea7)
(k 7 11 0x2843889fa189f69a6c37a9c92a2e48d174d84c62e6f48d4ebb04693a9341827542937784e95aef13656b4e4a2ac4789f2ae0e28e932addea137a2e1bc419a69f11d9da4d4ec71a625ea3a4d4350834e4b2b0ad2764b43478a1c8c9328c2762ea122e458c2ad7780c33f4acde50a8d2313f37b4d4eb7)))
(br 93
(k 6 10 0x12593b1d0745c29e4e30e0e1966f8bd4419661494c30df17639e424a8ba3c9f1bd8e5b90f20c6f53a741e6cb2ce4a21a98bcd4e1e6a7a88254cb4c8f39294f47838cb41e2eaf)
(br 83
(k 7 12 0xef2bcbd057bce0e27e2ecb03cea66f8396b41ddec3065d54de4981be7f1b25656c1d8620f511519fc6c41a74d34f89d54437ab269c1c27da72779b1c126a18d850cfcd327cf326e4e69eb7938c74ad23778798410a8a7e3d869c4468f3b5a85866f0c34f996142c38697a931666196b30cde69ade0f29)
(br 78
(k 7 10 0x7795ecb31cb7038a7c34d6e596592b59d3c2dcd641cb76592b59895b1c10ed64992b5bc1c8ea56ef50b0c32c49d969f838cb13e65c1d5e15a4982cab53ecb15e284de2851ac37793728f2b07b3092f37986ef11b958a10ab29ace8e56d3c9f0f64988f1029f0837793e47a4c3591e7b30b2d8f33)
(k 6 8 0x13ecb3bc77accaf16650adc32cb3208e2434cd2f54219aef2545e99acb30b1c659372cd8e434cb2cc8699aa17784fb2cb321a5ea860ec3))))))
(br 105
(br 135
(k 7 11 0x142bd2ccc30a124a8f5b847516b7658ad0ef4f96ea161bdc499564790e1ee8f21d3220c3590677a1d86c51865b9471865998a871466a2dc3167ec31965998b473789927b3511e2dcc53a9326f919474ede6a70af10ea10a14191a47cea439e6a7619131568f0ee4dd1343abca762828a3c23ca2a70871b4a21aca746acc59a265395e0d7434dd138ea856eed)
(br 131
(br 121
(k 3 4 0x2bd969d12963996a7)
(br 151
(k 6 12 0xc70cbaa8cb8eca432eaa2acc38f85988b18e4b95e5bb0d422dd975594a742aa755e8990e6c38e8c356b1463956438a1314ad6185095ac3af85e90e6117a5ba2c3a906628b756b0eaaf7)
(k 7 10 0x14265af4778c55789348aac23c6f16686a547553adc1de93508ef6294e2aaa727a8690d5ac77d1d265ba84ea24c8fa1aa714e28ef743526a141b0c156c53dd3225227e6f3aadd4e16e3bd26a10954a61aa727e579432d73f4dd4777b14a3aa6116c52b6a121a2dd42959fbdd871d)))
(k 7 11 0x938de61b1cef0a1619e71f2763bd8609799956ef91b142dd1647d861de65cccc38ebdc2de6e7789f2de4e4ecc3256b77b863a4c9f23eb5b0c93ade5218a94bbe4679a9c29d3b8da464ed233ce6e11d4e54eb79392b2569bc753b7b850b0cf3079b0d4e09e4aa347963cee3eed14e768c727d1d18ef70ef8eb14ed5584fa9c2bea794bdc5694257cad28ea17bbb56e3b44f8754a56ea70a75bbde4713)))
(br 135
(br 118
(br 80
(k 6 8 0xa714e9d10e49887578d755b144ad0e47dee0f32b2cd2e26f6b3cc9297b57ed657d1f1be373f53b0c599ae1ae265ad1b538d74dc9ec4c348eaa78e835c4d5eb7)
(k 7 12 0x1ae2dd5a62a446196e30d4e2ddae35c972dd2b1865b9e6a7598af30cb715e55986c516eb31765596ed7176629863ccc34ba9ed25128a2bcf76189ba3cafc4d6e06b7b95e2bde6bb11e4ee1ab715fb393f57e3e151b5a36b09461a4dde6c35388725c89adc5bcac21cb7a3a7653e2e30de6b085bd1d3b2362de9f173cc82a759a348b943439135792528c91cac55d0dae61857c4c41ab6d74ad8a79))
(br 98
(k 7 11 0x976595e4bdae9321cab07951d262cc328f2cb978cb35e4628e195ef1d275569902163665d1ca1498a10ea4c8a35ad7a6f91a9c26a4bd06bd9b8af2565ea5d96475de0ea971bc4bc8c2049321c6fb5a46a153b0c3dcde55a7a28c835e8871239ea6a972ac539de658bdb5a5e6faa8ad4744ecf41bd96bd3c8a735c53b0d4317)
(br 123
(k 7 11 0x113246a712655b5c91a2e6b856cdf1748d4ebb22e11e6124a8ba355a508aaa63232464e53f4ee3aa153adca396e17a93978a38bb2c9da8648cf63bc838594c27b77a34978f6835691f17a8ec1c91a3aef5083c91a951c41c49db48c246a0c7b0e2bd6591748c91834d562e970a7cd62e8d06f9fa2e91a854ec3)
(br 93
(k 6 9 0xd718635e2f510cb5b9176b9170dec348c8b9e6438f348c828d53a7429d8611f9ac1c5987b1bd974710e12cee37a6aa7798cb35c659e69ea9e46246a72ccd711a2b53d3cb2e2eaf)
(k 7 11 0xd749af427542b70411c6aa25c6f2891a554bdabf3f2dd42c30755b89d2bd3946d3b1d5861bd1b5ec8c5b9862dd164e8c39f8cb57850b0c61a0c65abe4a30c8148cb7186598c3418b346cd45b9666f8dc5c5994e2ccaa94209e59d1d3b46a9d871f)))))
(br 145
(br 123
(k 6 9 0x29c55b14b730d1715a55853a2e769ec3a93d41aad8a3b4ab5d8ad08bdd67eafa9c4a68e9f93f53a856f13)
(br 107
(k 5 7 0x992ec2369955b14579e631636a707962bb42f427d7a9d18a50abe663162f03)
(k 7 13 0x4a49ea530d12989a854eb70ed11e142912aa837eb14bb2de6e16b62abcb7898af15581a7c3793e2555ebb15ac56581acbb51e9e9e841aaa34a394794a6ea1035d1cad5b976578af50c4d4f1716e434a16181ee068bb2c8b942b70ad28606c34e894942b70af0af94a861ac353899a5c50a9c9315b171268b8decb1293ba2e53b0c51e2e61aad8aef)))
(br 80
(k 7 11 0x2ac933dc8b9e6a73b481a2ec508e9bc3abb5563f4ed8babc558ab948cd4349d79a4a4a43788f49bcd4e31479a9e2ec721a24d8e4a50d77837ca42f51d0aa77c3652932561ac478e95ac583894a5e833bcbd147948af3be3a0bf1d2b57b077b88dc748fca5173cc4f4f78e96b24d4720e5279c1d4ec310d8e8478b841e5640c95c1d26c322e89a0ea79490d09321947474fe57c4ddab7)
(k 7 11 0x274f73b4bb12545d7a45c48a1aed63a6c7b97676a2e4a4f708f4caec63bb61ad71da1868b913a79ee71aa89930c639aeed1daf72883de3b3330d1708344dee6bbb4f222e6d1e43dc8da5ed7459c57a4748e9ae8b1ae990f251c5ccac5))))))))
(br 80
(br 140
(br 102
(br 89
(k 7 10 0x12b20a8bbbcd722ea709527427e1aa7888a71bc53c462f1f21a25e9323e8ba9e5611fb5a3633a9d3e29daf2909ca0e1a8b91f2b58e1270d14e19d2739126ad77824e7ea7878a724a77965af0b24213f33a7e2e21c9799d1712a4ed1790a9c31a2e90a5e1e24a59485aeed)
(k 7 10 0x10b44420d9e9f0d7498835399e27cd794897c84ad35d3aab056a7493638519264ec7d0b7789f20c28c9d7798ead6788fa0c41bbc76a54959114a506c712945d1e4a5323bd171131f10d8f9de8bca4ed42a7d4ec3))
(br 78
(br 144
(k 7 11 0x50566a779a2ec31238b94e4bd0545dde15b0514e2ebcd8f3321e35e0a918af31cb70f641b5e2e22cc753b1461843d2ac31e689b1c77adcc212a63ade4e2dcc329c61c3d2e35c61bcc899af1748e06cf14e5956e59a26ed)
(br 74
(k 7 11 0x6792b40c40e568714552eae44657175782be3e67cac95967174b90f27e879e71721eef2a2949fa5152d1de8bbf6972b53b0c45d0e679262234b40d8630c88aac9312f23c81a0c67a89763a44cfd79b1c33c8b9df0b969173bea29188190345d1f0b22eed878fd12e3f69681d4449c87d2ea2ed1173b65a31c3ed4f31893338974ba8b3e56b7)
(br 64
(k 7 11 0x227171dec311761c7cc521e6bc2c3c946899de639051de41a8c8bc4c619e606cf18640de63be5e8b8c72263cbbe1676cb410e51b0e3e14e77b0e66fd05794f4b14e97618c324ea31cd6e23e3f4798ba5ca72dd662dc44696c37792f15a6b9e705117419e66ba5d8e0538b9e6c733c5799e77b0c474d782ade0751)
(k 6 9 0x19e579865bc0c42d051fb2f49485c4d6eb3096c5d6e4fd4b61bbc8894140c4bd06899deb34990b18a67cac2ec756ec7))))
(br 126
(k 7 11 0x778a34aadc618c3978c34ab1c7da2e2521565ec761c7c5189712aa315e51bbc0eb2b45c8bc852e45c8b9031d102f351c7d8645c8e9e72963a9c3ed3744d6e4bc484814186ba2e6f1744d5e45c8fbcc45e428b2428ba054e45cab11789adc79a9d8ec5)
(br 66
(k 7 13 0xef1864bd56c724269921415de30cf32258e45c445de1e6a34461b3921a8bc84c78f85ba543cc51dae3e8b98e5bc3652a715e2730d45d4e11228d0553ce5de1dec31464a95f1723a81a1a13f3a95ec329ddf395b8a714a3796e892666192f44d133963c2c8790f27c28caf8ba56955b879abc9b857d054f0f21a44d5eb790bb4102af2de062dc81638af2dc51a9c5396f39869174345ba1e6bbb642c5)
(k 7 10 0x22f0d57b1462903297173bd9e76893095abc7acf3b52ac321a42d124bcf34a486aacc3498ab27281abcad6790d62b1c30c79c34309373bd86ad67891c3497a46504818b92f45d8ead62887b3caf35c4bb0ddb21)))))
(br 102
(br 148
(k 6 10 0x83a2649d4ec71ae53acc44ca7638a77b8a76b853c9d1367af429c27e26495365384b9e506cf0fe53d2549883679271fd4ed75ec8c29ccf8693e59892a26f718692b3d7ad3)
(k 7 11 0x12b67c34538cf7db1c57d4e4fca73fa1669acc33c4aa1aab6389d42d6635c6ba4c4f89ea4a936bbdc30dee4ad8e9d09f13a8335d17a2897becd74aea24acd39eb3d7a7918e216b31418f97ad731d2618624daebd20a2adf6c77b87daac69b0c18645c8c61b4e7abd678c72f434d566798e42d7b3d1a64a869c7d661fafb639a54f39))
(br 156
(br 99
(k 7 10 0xcf19f130f253c7c8f8fd10a47522ef89bdc44cef488d73bdee186ef10b1367846a454f0512f418aec2ccf89885c4cef4582163e83085679eeef618cf226ab03bcbb0d55a4461956fd53b4c2ae2634c55bf54e30c2375f8690d4291f7eaac89addee2b43de3a226ab86a159efb)
(br 94
(k 6 10 0xf724ecf08fa0d1367b4c2dca73dd46226f71eeef69bf444dee7788994f77bdd6e10577a24a7bdc9320c91ccdae53c69d741de7f1ded7a09bc419ae3dd37330d74da2d9e91)
(k 7 10 0x1ae59a263f5de1eeef87842bbc8990d0fa853f5def7a0809f48c4def0d7d8778aaa32369f9ee1ef0d69a1428dde34d3e28d2a9153adc67886bdc435a6cf08f89f7bc35a6a74284fa9c1070d27d4ef77e8cf3dc538d32bdeefd087abcc21fa86ca54e252d367855c743dd570d44a15dec3)))
(br 126
(k 7 11 0x484ef618ef35d7af715618e86898c8ddef75b8ef0d7419df2f44c35d234ce82476d2f75ea244ac95a9ca794eef5b8f72564fa9c51e427b89da5bbd8623e24cf777b0c95a3e4ae1aa76984fbdc86812f4f4ec5c86bdd2ab721a4aca7106f74ab1c35e5e27c9135dee3dd2e31ca7a5af5f729)
(br 144
(k 7 11 0x1a677b0c7b9dab704bbddae3dda6274829a6f76389d18e83a3e7bb4c2b49d7bbbd86286939deab15a45b4c52c97a1a4e22da6bd2d225da6106ad475dec3679e45b84fc1cef6184ae664ac95ccd4ec714eb730e1a5e91329cd730c4e8bd2762e6184a97a9d53ade462ccbd055c358e31d3aa70a5a0d3ac316e59bb5a729)
(k 7 12 0x8b82bcb34577895a5444a52ef5b8a73bc8790f545122569594add661a489166611e43ca0c30902ad12e3ed2b5163859984699de79091bbcc218e679de6144861bbcf2830f7b48c233cef3cc3c93a963ec496972b2487db1c34df6cf1a68b94b61bbcf22dc34df6cf1f659c3c8f9f633e1e5f0fb638d32568ba5d9e8320aa718682a1eef44d457a9d))))))
(k 0 0 0x0))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [106, 122] [104] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
