import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H2.R1.H1.R1.H1`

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

def rootR118 : Nat := 0x400300000000000000000000000000
def rootB118 : Nat := 0x20000000000000000000000003ff000000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 118 ∨ x.val ∈ ([105, 104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 ≤ x.val ∧ x.val < 118) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 127
(br 126
(br 140
(br 89
(br 101
(k 6 8 0x102162cd42a7c5790e668af27cb721d0aa11562053e58a747b84f90e599291f3a8f70fe3aadc92a7a8727d0a91)
(br 66
(br 141
(k 5 9 0x1053fa3e9f0992c576414b16493e97132c70cd27aa0a464ab704ca0e5e324993d87f47d3ed7)
(br 157
(k 6 9 0x12e1bdae43cbc8999a25d0ef91ae35c97898918287b122f943b244b92250adc1ae752ee5e10c1950ebb7ca645b90f2ec82b1)
(k 7 10 0x9b9fc26692f71ee8b25e0c54f932f79b8552464a9b09ca64f67b8996390f0fac90d69143d6c358abc9464ac7377b899244ad20a589ee1ecb11ad0ec9ad94f0992c52e55d0f5b0cd2c4bf21eaf375dc8c4b8914392f5b85b9ac2c50e5bbdd1610ec91ee9f4d8872dcad9ac27cd7b59fc26537a484cc953dabbdcf653d370b127c7b9ed5c2f4244999ed5d49438996bcbd7713)))
(br 94
(k 7 11 0x1231f25896f3b10e15d1621d23431254e94240862cdd2512f2aa0d336926e56492a6e9cdac4f96266aae864fd318d9394c43dd3e91918ad24466be4b19d9dc82836a644beaa92a76b22b4163554e9c43dd1e8122a628d7aaa64aa13735d069920a819899a26ec50d666c952353)
(k 7 12 0x2644f9ae9d16e9ba444d87f22e864e91d0fa8ec4d320b19cd6c2aef7378f83a93c6ba745ba44829f29913a4b99ab19d9dc488752045da45920ae8f9773713b414ef1307b1dd3a2fcea0f6244bf3ba7475ad8d645c8710f375dc9532af19a13225ed727e3e265627d8a92f226590cda493b2fc7cca18447cc27d11312f2fa88c31d24a5ba44eaa1))))
(br 75
(br 143
(k 7 13 0x6197a58a6c778ee263051ee95908b19cd6c9894d9ba7a19b5b9cc8c618754f9374c8669232f4c49f5e89b936c51364bcd6c9116bd569590a14ccc51d0d6cd58898ab28eab47d23a951862647158b348e8ce3d9d5560752f92a6b5bd2caeaaa53c9fa68ad3cc5357a58bbc569e6959883cd6e619624fa5457962ef9ec6c16e56da6422f5de324af1555691ebd2dea60e2ad0af6497a4f08f5e96e79b29633b)
(br 137
(k 7 11 0xb72c45696277157988ad2c58a2b5ae8513617e7b26cae15a4d95e626289f5d9474bd3f48c978e6919d4d6af1314295a3149da6ed718a4295a5bcc49615b313baf44dd2fa48c910e9dac446c964daf44edde4faeede2ecc32dcfa13752daef70854caed7e2dca39ee7b058cf6966b10a62a6c9b8b19daee2ea1)
(br 107
(k 6 11 0x4dc24d5a2fc4caed421764d8d7493bc5d93e49a0d7a15656b141d55a850935f8995da842b62a4bc6762af66f4b1424c52f5ec6c6291564926558431f27f24d7a2f4a68ad266430521c50b35773b)
(br 119
(k 7 11 0x2c4264c9569627709f5d9628509927576588829f55a93162137ada96f35f9414c44899a595da84498cdad835b2498a7b578d88299a4a936428b258aee76af2729da5e1372f4ecb24bcd6244cd1232f509052ae672166226c3cd2b59277053351ebd)
(br 95
(k 6 10 0x2f4a10bd4d88513ea15dcdc1acbb0b1315265e9435b978994c42ed2a428eaa123a5db166f4b042ac5261f4853144aa4a4758b575084ca3a264eb5b2ed5e133393cd7b23)
(k 7 10 0x4ec6f1429d9d4bb13b45d42b113b3b91b5bea68baf4215765788acee622c4853cc5d8b74a90a3ad2d422b45795a7b2c42b4675d893284f74b628c9142474ad19d8ab11151d54219d8abd4d8ab2f416e5ec855a649535dcec5b8f75ebcd1f37))))))
(br 124
(br 157
(k 6 10 0x22643a6c438a16baec4798a455926688ba6c4c57a649de2632464a14bb335de10aa165abc1968748850922876497624cbb6baac214cd4189d215922bc65a1d76b1)
(br 145
(k 6 9 0xbb136558bb59562931575589b23d7652ca5d5cbb5fa844fd578993d4fdde324939babc4dea24fc48d0eaa554bb98af42acaf488ab2bd2a1769f2bc4997abf1e230a7aa590a875088523a5da5562cb)
(br 155
(k 7 12 0x10a19a9f6595d4daf45f9363344a90a8765ac432d6266aac5b95e10abd17ab12dd162f5361629522aa1659571313e4987f24c7b8b58c6cb3f9269f5e8852f45950ecb588c935d562556e2fc5897a9b2ad8b4b)
(k 7 11 0x2c4ab048cf44f95743ab9475067f13159a1959a38aba0c6cab821eaea12bc5e85faba7d8a3141dc48add2b558dcc44f9620d69935d6e2dcb14984793e7b9aebb0bbab89f35c3c93a87a5afc4a90ab75084c96e10a6b2ed0f13578871367f0d7a1a2c4c93a8309f26dae8506d5093a2ec8b4a8ef35c8f13e9b428d47797e6b8d74dd4d7b2f))))
(br 138
(br 102
(k 7 9 0x1f43b90620cfa931762ec659e4835e89f13e775585111e659a55e950874f94d618d755834a5424c5da3ea6979b57a1264faf4ab21d62a11de1ed7e4191f16e831375dbbc4fafc961de47aec3591eaf2dc2dd165d95ebfa98691ec4eeaa9cac43da7cee99)
(br 62
(k 7 12 0x4d9de99132ad12a4caac638a15592120ac725ed708382bdd5ac312f26c7b4c89f13e9950afc3dd261ee930b2af4e8c327c4fd4d2a13e5599cf735c9b2154227610f3bb39df2f0af21a7c2fe6e7bd4d32bb0ef97a869b8ab21d4244d373bc7754d5e4e63e31e76b11ae9ba365262625f4b54e3e2b51f44c56b5e76b7)
(br 152
(k 7 11 0x589864fc7ccb50c27d5e5e89f65c4c828cb4384fabc4a93a56b2cef4102b536998f89f57845d2c833bc4095d42850b5cda355ecbc2b60a2bc56c7d321dcb72d2aecdd7b530cb2bcc75896e32c4eb1c9badc8f56847cdcb712ab3a1d7617a9d2b5af3b)
(br 52
(k 6 10 0x2bc5096256b2c5095f2f11e6b949535422b4d749cdc2555e5b8b724d5a58cec132ad12a4cabc2a69ba1af65e2ec09e9b24dae63ab42558eaf09556ade7781)
(k 7 10 0x126872fcb70bf4292a0a25fcbcc31ed3aaf2c4588a69ecb19b8b72c67627ea9abe5ea1102192851924f9c55a47c8f17ad71ef432fd3a15ec32ac8fa869f4a85fc7ca3abd3b2869f1763bd7a5745fd555f2f17623c6b5783dabd7f534c93b09d2548f5593b58b2c27c9d264b227495264d647abeda55)))))
(br 145
(br 87
(k 7 11 0x1363591f250b133a5455866a55971d17a6186b26d26ad2ba9c847c6ccb26d0ac922626c8f9b996bb1961cc43b363a1cc35996856491313647cdccb5d9b418b3724ac74d89298a66cdd1e26ca106b92a657e56d3745c4e97e27536c777847c949e9d5051924f94285658bf3bc5693a48b2c4ed31abc4c2764a4e5553a98a163393250b5b26e9cc7cee7b)
(br 95
(k 6 11 0xbd09332d769d0796285d9a50a27cf3262bb07b7993e20b315da16ae22e3e1e7314e57a2148e8bb36a5596b110a628629847313285799578e8ab9324288562cc576a1)
(br 99
(k 6 7 0x126ef09f4ac7c4752acb2724a84aa4dde2143cc9f34a5596b108b7782bcec829de3c4994ac7d3626d96ad)
(k 7 10 0x1624dd7a9b24c9baac3242b91d49b2d621427b19233ac423a9d33562cb5589d1ac4990a2c57a9b162cb5da1c66820543372a6cb5d89520a4ad5d370bd5dbdd5a1843a95a30cce791e232cc29112233b34bb55a3c32d5a47ccb588255e2cb5d85db14315ee44d76a126e77a4c316971f09162af419c58a4eae8bb2cbe9f))))
(br 152
(br 98
(k 7 10 0x5dabc488bf23d42bd2ac21de6b10874d8f74191f2fd2a17f4b296137531deaef34ee6e10e5fa84af0bf50a7e267b17e52c732ed7a2f493568931e621cf29b588d71ae7355850aec9111f4dde6438692ed4b5ea153e5f)
(k 7 12 0x5e8b72f63e5f18e579764bc875ebbc17d3e08ba1d745b97f4b8e85f46d3b196898872de768b19655e26bf5d81626d398bf2dde254d3d5dd5c2ed7e2f5de4ed974b1265e99654e3f5d7995717b4b05dd5cc7778b165c6c778932c47b65cec788be16ef336c7eaa950c22ed3210eb1428851ccbb4a865c855a2ec215624fd5a5715a1af4b5ea0cbe2dc5daac5b97699176aaaf4556767993b5dac4db05))
(br 61
(br 159
(k 7 9 0xc310a50a7c93113aba76b113a274d652c77ac542ab0931ae85569134a82ca9675254899ae8550adc3366e10a274ba4f9de260593bc4c63ceddeaf1422149d13d42a855e2542567a9155850b348513e955887b93d3de87255555acb)
(k 7 10 0x52d9ac513e27d32850cb479ae44ccb4f91735c6bcbcaba973750aec4e87535d3b17737509962749513a2558e7d2463eab0cb3a90a27d2a23e75254289928550adc9791f3a85d9f4cd2460a1f51f186a14284fb344fa458aaf))
(k 6 8 0x4988ea4d96b112a1ac8f0d649b5d321f51d126911228550adc668ef8d8ef9d8a1244c912ab165abc3a99266922588899dc3bb2e3aab))))))))
(br 143
(br 156
(br 138
(br 100
(k 5 10 0x4bcf72c417c9b32d3e61967979ee2748558d145253b1d)
(br 60
(k 6 10 0x6592a4cabc27c722889f4cadc618a1aaccb4faf4277694dd550d74b5b89f6585bd2cf748586ad0be7799610359c9659cef450cecd928ab1dcef0fa66c5eaab1)
(k 7 10 0x32cab4e932215624c461b3455c752a2249d19a990c37ba5ead10a2149956ac6d25111d33556578c30f665aad3a0f761944815683babc5f8ef2be5e52d3f694c9943e89d2c8b72acbd4485697af725455b350245d624bc5f9626692c669dd3355)))
(br 89
(k 7 13 0x3c5371935b1eecb09165cf54919a1d606116b12fccd918b1335569d84cafccd08d56992b1ad8cd13a4fac597451622649a2165a532bf336923dcf113a4fda48d65cd42c6764bc4cafe0617a57cbcb13344eafe163dc4fb344eac5975524610b4c95945d1a5522e91909ee23a85a657e2b48d055a5d1a4c93a9b588b12459b25)
(br 75
(k 7 10 0x588754dc0c2f4476aeb14d8abac4cd55c8c3d96e58cec588b145e6e77a9253458bbc66d26ca22e389de9926349aa9494ad2c568c9559622c4c22c4bf17e9346895334bf064aacf32a92ab13b87b2dd2117a5ba545bafc4292a1dc7b1ac9b92ac6075b)
(br 68
(k 7 11 0x2659b0b13e1dcd7648750f27d2558eab09555842cc4551ad32b727627c7b13e64b2e462f52f13255996ad9ee0640c56e424a99a7703a9ed325eafc56d23928b74a9ac6493ecb85abc668732bc8a2bcab26c66a7caa1552a0ef28a6477a4c5bbcc9f3250ab1)
(br 61
(k 7 11 0x296793dcbf2c52f0b49e499568f72c53a2ac994ed1b2509997a775511a788ab2653baaa544c8774e84cb1d2a5b82fcea42a649d57d34638999e92a1eec932c1328ea6cf24ab1d5a2745f8994f9544fa14955882664a2b5973d0fa42ac44dd254cafd5f23)
(k 7 10 0x155ad851a595585b0c31cf235c1e4cec74aaac3caf411a4f9e55a2ac511e52ab72c432c32d3ec70c74d91e137174fb255a3342f4ee339e43cb241e52ac7558c729665a7d6226c8f12a30c994db1c2558e31c798ce77498671dd36b12961e51e0e23b8fab12558eab0774c86b2fd264f51e2fd2f2c5362c5961dc3c99a674aabca323))))))
(br 164
(br 100
(k 7 10 0x514551f5560f190d6d5e8915a4ed4b3e83ec14224aa2acfac59094525e89da64a8ea5c3690a1846b8f135d164a1121b53246d64829f6428eacc9d8829ef530f73ba289f2841e5361ed2e47ab4d244e3b15)
(br 76
(br 79
(k 6 9 0x17e9717e5a59a890d25f99ac117e21512215666096954e2a9b1059988ad0d57898973059aab0bfb4c2c26cc52f4b70f6bf989538a8bf18a9b2e28e9dd834b)
(k 7 12 0x4da1622abf3dabc9e8c1468c185aac6389b1366386b5bd4ca99ee2a53c22d1e3b9e4f71ad2e2bd4f3dc2bcf646a167359ab45597e4c56e2b435adcab4b846aacb760bcc1ac735b8ab06b4290566add120ee62aacbf3d87b1163d8d6ad11aab4b88b2167325e9707726c4d1ad1a15789da4f68587b82a1566d72ae56d2e12e55cef132fd6616e3bc4cbf156cd609138a8c725cab2fc4de2ab71425bb06971d))
(br 52
(k 7 10 0x3ce624b98635d7a52c65bccd75ba8485936618a18eabc4b8cb57845596a5a556e22e79a34798eaa160882a24a11123c50a60a6c1e62a54e6226ecd28582cb42d7a9f09f13e9b3c90b4284fc144993ef33d8479266b16e7b1865ea6c286794f926cb8a8484614d897a2f2135af452cd6b74b8284febd23c35a5c1ddee93075a58cb42c8b8eb4b3ca7d82ad)
(br 68
(k 7 11 0x2a8faab17a5b88d55bcc42d7a2156618a2558e7b558a15bb5ca5a0a0bf4b2acaf10a3ca6e8a15e81564aa11b051131af3352eb2ab216a5af4f3988ab16e5997ea114b82b14fa2d230af45ed2c55e6a9e8f31d5159bb2d9a9f)
(br 96
(k 6 9 0x55cf31d4cb46aac8ea845e8658ee26aad1a9f06388d4b9cccb5588b26c8f6188997c8f1dccb26d3ead)
(k 7 12 0x2ba2acb7a58b716eab7982347b39aacb76b84db0cb718618b4b858b746996ab0516187332d5631c55adccb469ed5a2dcad2fc6596e4cd5642d7a2f6965f4fcc45e91d5791d5b844dae7994b8e9cd561cc9badc2baf55a2ac416634b4fa5c2bcab04b1d52ab78e861aacb76b84baf42b8f628adc3ea86c3568a1aac3d96f4b14b1cb2d3f15))))))
(br 152
(br 76
(br 180
(k 7 10 0x9b2cd3707726e6e4e967250775b8972bd671317e8590b11b4d97f539294b778b8d2ca5d1e269f1624f8855b97e16f253bce61375e97e55314854dbcc56897216ab62834a5c4ba7d7a2169b9cc892156e49445c4d7e0e678a2c46a5c1de4a9d23656d5789a1566d7)
(k 7 11 0x17ed759a6f45065142c5255054f8ef54c4292a1ec9762a85056bd349289740d3352dde1e281d5c4597e5bd2d2b550f72353713e6bc4e8a514a2cdca6aba0f29fa2c4cca54c9f4762a35d133be0a15a6b8ad45b1c57916bf2a6a591d818d778add2b792ae554ca4293b6289da7ac58986511a5793f05156c57795d40ca58e681c845b9e4116d75bbc52a5be4b59))
(br 68
(k 6 9 0x2aabd2ac99a96b724646e6aa993352eb252e8e9f1663155627c5f936675e83290aa12556ed71212fc9f5e89f12e8d558691355592e81a348d9969f5b890a5cb4969a2c0d62f3)
(br 60
(br 180
(k 6 10 0x2142fd425596f030bd50905276a9c95629709d3155622abd156c550b5c57a7c9089a98b211629d2f93b1629d9293b2ac9f2762622c9b11a4f96262aae6e156c72dcaf27d96ad)
(k 7 10 0x9abc49a95f92a5c3c53e4b8cb5b8b7315af6f05bd3cf71569f4b9e33323646d2e9b879cd5e215a9b0f14f89f56b2c81aae0b570ca16ef34a91332d37568ad2c49d92a9baad8b5d1de2acb74a86baacad15a4fade0a13649ac46baad8b4b))
(k 5 7 0x2fa14950f34aadc41522af13e79ac4214a2b489752eaa2dccb1973b4692152e0aad))))
(br 144
(br 100
(k 6 8 0x1235d4942460a2bd8b4d13b4deb23e89da6e9ebc522b307d17cef8284893b3ed3448cf58a123610a3deeb7592b36992a5d15)
(br 172
(k 7 10 0x4aa6a82a9a9715ac113b82a249aa6f79082a5d5a162974a8f10c177c14c52553231446a54998f335e770544e142dde620a46a44ad35d6613ecd6088d17ba38996b81e5627779d6c265ae4dd3b79da52f25)
(k 7 10 0x9b858abe57d1caf95f539a8759e8ab0b1668a3cd53734a7c348bd15365a7c9eac59af307b315565e96ed7b4a2452e5ea3882a2b4b4d537bc8919e89ea7cd7a69354f4569a44dd3e6b9f48595652d0b4f8976b826cd53d12f2579b36d299)))
(k 7 11 0x12e5b9668d92a0a123239eb2413f370bf4fc4d324bd1364881a64cb9e92f414bf33466885afccd9ba666a1e68daa69f11a9793d4f8bf3485b8d7599ac1edae4fafe8a27d9a9908b15e4fa149725e6ba2b264b69071244995984fb04b39a93312244d32b30ad3ab063b59)))))
(br 137
(br 124
(br 152
(br 107
(k 6 9 0x99598955b9dc2656e276aba65668513a5149fa973532818697354a94555c1fc674caec85976b74284caec3d8ceab62a843b89f428511e56e1dd2531542bd)
(k 7 11 0x79284c5079abc8c4a98b4104b90ea12f43990f035882c8e6659dd5e55cb12164dabc3c55e58b2c3b8f1428f165af53f470a132d1a2fcafadcb32764a15ecb10358afc9b90eb74a8af08730a858b1d10a4cd4b4a90316ebd32a82274c512e5b94b43a55e22dc09f2fa147b4bdbc6284fd3499429e21574d3099cbf5093b12e5b97e992ac2cd0a8189565a1d1abb))
(br 146
(br 107
(k 6 8 0x1665b9dc2656e2749106ba486baba6566852829a86119cb7b08bb176a0a450aa106f4e9325b8b712e48acd0abd)
(br 80
(k 6 11 0x10e1943992e75286854f82dd171aed285648750b64e9b4264ce5a62e855dd143bd474f87f22e5b0cf0b5d992690ea51547b0935a4c740ea774284f98645d6e859ea8291)
(k 7 12 0x2445b95ec913a4c92a21d1abb16e2649157810ac9578875dd15361365dabc46b2cbd4f96461936648cb2f53e0bd40cd68713e275927755d0c4d8c94b85ea5d56214890a2a15929b2555e25478a24bd28278ad2854fb144e81852ec927d0a0654c91a0ca8742aec27cb7abea7aae9742b268a132aba14af32c5891a40d572bf494caec25d0a25d1ac92a89d20665a363a1dd3d09742d64a1d0522b3)))
(br 142
(k 6 10 0xcb12aaf10e45a8407560d8549508956592c6589ba6b495098459852e6b495082ac953fcdc5590e2ad6f3565a34998a11963a92b59045542ab3fd266e2dcb7aacaf32c5bd4ba4a866a77)
(k 7 12 0xbd28a3ea86c21f45bd24c217a1f543611562bcfa1f5425987d5b8ab2cc4aaddaf493bccc65a6e25e760f764cde8a27caba0c8c9d93a50850aecb72fcb34c8a1a6826566192875896f0309bb3966af0c2bda8a832f099598995b8ee2ecb39d8ab09d0ee5da64a3692ce79578912eca3a7d96292850794f8c32fcb7878f72dcc35d9ae6504fb04ea2dd2a6928e4545ba161e2dc616b9f41769555a454335))))
(br 100
(br 144
(k 6 8 0xf12851217ad74b825d1a5522e9159c9411d50d24a22b4a133c542453e224a10f29b2455e4dc449221d47956abcbd2852ec5)
(k 7 11 0x2bc2f469a8c544695a32d668ac74264891768d0ae40cd685a2859a349da8827d0a4ed1746acec3250568b721cd759a165e19cb70b76b947a19de2a0ef154be3a2141dd695796e892b6b4834da54210c6b6ba5d15099234aa27d2f42861ac830a363ab392d2462843c8c4393b21d5e5b956891765650a1af4348acc8190333a5e4a21c56942ab50e2b41))
(br 164
(br 76
(br 70
(k 6 8 0x1ccf635d2ebb08925cd6989aeb7032a84558ca779ab041cc973b892c3d1d8182dc8792c3c3b89a35b5d0ab3)
(k 7 9 0x1314d45696e690bf5d8d75996f0b0fa4d4ca2dd0a9f17e878856b94f0ca9f5dcbc5f976579662ecd72ce161ae8529a2151252cbb4ba844150ab34f8a11670f0bb15b5ae0ab342b5e5f3d15a5b85fd1c92c3c59b5cf61667351c2dcb4acd0ad785860a6c5f99a7b19aab0a18a90b0b4f8752545b89d599963a77))
(br 52
(k 7 10 0xea878975d9aea115e4dab42bc9b25d5a2ec7512ead10ecb15a7750af41ec97569250fb150b435e2a45e3b4b061266778aa964b9175dcd542b713178821d8b3116f15509318285ba8450b0460a0aad196bd3b8c11153e98a4bc3ccd4eaa10c125e2e82ab6d2224971428bb051a9f)
(k 7 13 0x3dabc578ee7b9aead15a4b84bab4eebd1ae1acc52850f1831d2b4d7398a121cad65aac4a93135c2ae628d25d5a095a58e48e9d542b71965b8855e85e916b72e22fb2e2a4b865ab4a13d8ad156569dcbd285829f07b304cb55859b2cb4abc4585765b34429967d03ab2d563345099acb578cd5ed1d3e2f4608f61ecc13baac59942b7878850f6b30f662aac4f90abd12a50addae89)))
(br 76
(br 152
(k 7 12 0x15c970fab735cbf15a3bd762ec59c2daf3b10e15a5dac52e17f0b5b90b6b88d96f734faf411297a394b8ec0c5f8a12bd3e0ef82abd031034298aa15d850b150b142b3568b305b97e59cd50a4fd8aa16bcf42fd620f3571575f97b474f89f20a27ccab313e85add5a10ab72fc85af5ae40cab97e5b9945fa563a771765b8d7598bb2dcbf28b57508ad16625dde16685acaec7b8895b88559b5e7651e068d)
(k 7 11 0x53497d44772b31d15e81cf459846acc9da5ebb2ae9f0b39db5ed3250b4cd54d4ed422fd7913f595e88acde062b2b30ca4a935bca4b470a14aa6b1d24a2b66ad73b87d2cd0326aa1468af1d4509ae9516250b167b21))
(br 68
(k 7 12 0x10eab0b3acadc558ab5090b2ad5e15d96788ef2f43dabc2bb2e429f0af9888741466c841ed5e8197a42cc5624855915e65d04a0a45561820f7215fa8498931486d266abc5648598af4989315781d4b2af2fde2cb4fd1c9d8af8291540d0e2bd3e5e4b32856e40c609dc9aadd570f166315561358da62a15b89f2dc4f9595bcc57ad7)
(br 60
(k 7 10 0x15e5093e56cbc2bd3e56c8c4e8ab21d422853e568a125daf2513e504a13147d568a16bc844ed622bd3e17e5ba85ae2c4510b79d9573709f65a755b310cb558955b90315acb2bcf62dd7910a5797ac517ad74b81ae065e996ab27cad60862ac4ab07757c74d70abadcbd3993b7b8b765ab4578ad2157a65a7e6359)
(k 6 9 0x2bc2dc9f569627b1762ec915788eac4bb4d86592246add5a0f665a1d0512242af53f3113ec10ad3e82f55a733dc2ed7a9f988ad2f5ae97)))))))
(br 119
(br 138
(br 164
(k 6 8 0x17735a5c5c5da422ecbd6684c9f449976a15fcdc26d3e132cd578619e5055689b52d7a11e4f92e4cc142859a82d4d7733)
(br 124
(k 6 9 0x2c45d97ea12668da6eaf26e28457a553e55843d0c4f9262147d2850e475573758b2c4cd2faa9ae13e55954cd9c82d2a126aab453366e2fd2f1a64abd)
(k 7 11 0x5fa8465898b2d3eb12f4ad1564cca3abc3355f414c53e6ba24b495e81858c6c25ea9cdd770398a645d97e5696213a3ca47212b6a1d9c1e47d58932cd5789717e4a932af1862aa7b4cab4a5a86ab10e10a511e662a18794c4fab18185787956a7c4aaac289473c9561f5551e62eb1658589455508f55996790a23caaa550cba589997cc425d624fb357b39)))
(br 139
(k 7 11 0x52d250fa2772550c84a9a969dce4334bb998265761ad5e7b9c8c518b3d90d349e992066a4d62cb162bd07b298594da86658d6af9cc8c4f89f4397e66a4a28eab0cd50a7c4caee42c1286196ca2f4ab2664aac43e891264ea4aabeaa13655997378e82acaf438c9214bb58cec9dd5c5e95e5d955197435897f390aaaed4358c6e4af9)
(br 141
(k 7 13 0x15e25d622b3254f556791ae8909108d2152eb192b241aec54c848a5d925054f4ec66cfcc192c845e849a555e2556227c6093e3152e3cd8e6baac4f8c579ac42752e6baf4f231cc52d2bd18e4b90ab117ad744846bcc9f1aec713ec50794faf463abc106aaa4caf6392eb10b14b8a16baed333109f589566384babcaaaf432e3a2f53eb114d4a89d4baee622f4972ec3252e5dac64af9)
(br 142
(k 7 12 0x99326429ccdc484f66587731c81a5c4990ecb58856d0e4c9ec9c992cb5790355cfc3cd62558b12ed32a485fd254213333578b1255965560731043b2d622c5562842c542bb1375899aaf99be4329f25084cafd213355e19297262c78182891ab119af93259723)
(k 7 11 0x8926556126c725c266068758bcc18a6ba5cc19d832de6b12bc12e6bced32bb9888d15e990791ae5d9a52eada48ad2acc915a25d768d15656943410bb3ce62b115a2b58a3064a272415e6b12ee632f0c59ec8c3045dcc64a2ecab2643e942b14a8992acb115625cf6c962cde0721)))))
(br 146
(br 101
(br 124
(k 7 10 0x10e7ba4424685a1d3e55a344d90a48af40d6a3a162e474bb2f49ba8e755f9170695d9230b7ba84368f226c872ad1a15e43a8450d0e9f42ac4919399b84fd0c578b748cfca18d7398b85593e551a62a13e0e64398576565235710a399220ea28cdd5f398589f1624fabc9f8bb3494148ade3695)
(br 100
(k 6 8 0x5b90b1571b5791b163179fa245795a2bc8758a0b2309d09f8b8a143a1563151424795e0bb2aa34854386b21d22b3)
(br 156
(k 7 9 0xab2bc2cab48eac431d474de17310b22b4f22bcad288952148d0d67958c8c0a2855889d2b4b12c8af2744faf45b93ead15e2b4cd41ac4f315058a7d0a4693a3dd1748acc8b9665b8871e66b09135a55561670b27d7a164669ac42cc44f8a2469556289)
(k 7 9 0x798695689f66d044f95a79cc4588cd3c482d8d3e4151779a243cd47908b751e3627c27d12ab2b58258d662a30b0b7b79771b2869bc0e6359056cee2a4fc4fc562e16fa3cc6164fd4727c8bbcd122869f1211e6a3a1e2e85a844ec49cfd6e4fab4d349))))
(br 107
(br 94
(k 6 10 0x19b49034da6369709d21685246722459210a48cbd0b4cacc9799a27666d24d3150798a9218d869149429e49985cc49d92f34a2e1647ba1616f9)
(br 80
(k 6 9 0x3ad045f9e66911b42c85ceed29906d25cb34c91525cbf2dcbb34d245265e90b244ee2a4ee2e1233355e16f9)
(k 7 12 0x156265674321f3322a558f92cd1599c2c07b54d2f4cace1e26cbb8b8afab49d27c59a66161931b0c90d69959c2eae850f94c87b25d15569155d84ba2a79264a1be55616e55be6169312625c45576931364850520a694bb255a1e4990f24c87b4eb24f918e66c2ca099a3c93223df29355898a64254429e4f62162aad5b8f910a46922c910e8290542a65673b)))
(br 95
(br 133
(k 6 10 0x9543ac49f2744a93a21d62af0f234869a49f2a12624c6927c87933672bd10a2bf152ec87a16922ab2f4de062ec9896e9bc0cd266856d42aad1c9887759cdd5e99)
(br 93
(k 6 9 0x2c42153e509626907521e4611b038bbe426d6698a924988e9b436b3422cda3d9a5422af235788725c11a98d9e73231f24b9663e67b170da609661a52e54c8d98cde0699)
(br 173
(k 6 10 0x132af17a81ac4132af0b326647039c9d42a7338aa068316248e06f313a3e440d1b39588438eaf95090317523167394cc74829e65b857a3c40d622655e6b0554cace7213643acc4daf450ade930f)
(k 7 10 0x58a6475266a1a7d050a12084ca14aa34c3c1f259ce4ea45c4cc8d334f9591e43d835c8e72aca64698792379a6c2cd0a0ea21566995790f45d421ad3317b431630345821532af1f2879491e2993e62ea12d291a6225c85349327caf5376b))))
(br 89
(br 161
(k 7 11 0x2c42655e48c144fa72cd1621569f66d5c4e59b371052c4cd3fc5cb4ab2192857c899a491d988a4c3cc945e0a1931540c9ca930f157171424c8ea47455246a0ab285648ab48d5cd6871564c84690a9958864a6c3269298a650ec713209f4cd250a19b493e54213f393e57af7)
(br 139
(k 6 10 0x6b3dc2f4af9caec4d95608d2449943d3d375dc0c245922b88290e58954649f291334fe26458a5c1ed32875dcec1ad32649f31b)
(br 172
(k 7 11 0x2deb70f414649773b139336760ea43a7cc914943a650a2655f0b19a32466d5d0a26c913357a3249957c6c4c464c6d0508f4392e1ed8e264915bd6e761924890f42d3287978429328725e8da5c4cb1e9e1567f56c21d921ec874caec649329cc2e6f03)
(k 7 12 0x122b731c4753224592970b76497c3356e7ba3c668b1ab93b244cd5b98e7bd3c48442ac532648b13ddf3370b117a55b352e3356e414b16388523464a845da650e17b237b84ed6e43ac46390e48c142256ecd3de9e1ee9b26287336cf6f0aa6687343d3212fa2c3d1da49f20ab2121c266165ebdc156065e90ab1336722c48921539163454759251))))
(br 77
(br 155
(k 6 12 0x264c94e457be4579830f13255aca5e8f932677151239c9397cc5c55982126438872ba2421cae991a4f95e83d92f2121d9243cf315a1ed3a62b25621a44bb2415d1e991824b88d98a1d7703)
(br 161
(k 6 10 0x2629918e7ba247b8f29d1125e96287262608c181d6417b0f448f760856bde2b4909d265562655a618f75e9633915e4398e15a45d5ef116339918b18ab24439ee31d564550317a9f3dd62f9)
(k 7 10 0x3dc7ca1c25ec94150a3e52260a7c909ee0d2bd3252e3248b9650e4849545c99a46874faec7b8639d45127cf21c43060ab4c84d222b214c8638eef125f150c53c8bd45cd61a60a9764ab4284bd4f90e17a67242ad1c462b252e1e4f93253ab1)))
(br 71
(k 7 10 0x27c51262a88f3b4a64c92c2b4be45e8bd2be16206995d8af2f5035599c9d8266a67cabe1617685adc5dabc79aae07591564755e216b723aaf2ac4caee62164991a55a930f7454aba8e66c6d3e1168d9823db0d5a15c770ee81a1d3b1266193264c6c61932649ed5e28481a44af18227d92872929c89f4cb355743)
(k 7 10 0x25cc5216285032433b4bac47c8cd8583499a8b4baf4819159d93f206f925cb22b62a2b4a661703989032062d2b18aced0b50adc2d264c847c993159d939273031319cbe616af05890f698184c9644b992a18a8994ec4cc0e62bb)))))))
(br 141
(k 6 8 0x264b717c5b88531532156c53ca842dd073b2d21845993b6918b2113e7941af49d9121e242adcbb4c8792657a95)
(k 7 11 0x2f450a542acf20cf4b50b14568339274b5e83c8d2ad093258ee2eea6999dc142b40f2615b899be46926576950f2c54984de96f90a59fd6e2757e3e4995da544c9f205d55d2cf2c550c74619561565ba542ed0e55a742dcf2414d2ada483daac1e55a50ade76142829a41a90a4a93b82a24a3a5e526169d9e57b15)))))))
(br 96
(br 95
(br 82
(br 79
(k 7 13 0x657a875509263dc9c96cc711f4367221a89a2aa194ccc4a5430f309ec282f52850e11ea94e69b0b11543e524e53349c47c85ea23cf310a4796c99a7225e427b8f88d25c85509270ea4cd2138a5d26fb11a07149b1ce654882d05494e4494f343cd32942a6c7c885639490cf4510ac79388727642cb)
(br 121
(k 7 9 0x4c40f73732e730d2624c50fa48fb236731d07b235361ac7aa3e509ed2e1d4659de6b4383ed2e6912e1ee3e7da65272106b26ccb9791f32cef3d886cbc869ecc24849b9970d20690c7d1a2429724df729)
(br 135
(k 6 8 0xf50c6fb2172513918a50c9616216f513981a172535a1c2a49913930a1dea50892d25394a50a7b0fa409394a44155254d33254289dc0d0e28482bd53b0a192c5c929057ab1cf69b)
(br 142
(k 6 9 0x40e82a924ef91f611e4998c31dea87a0ce4a488f9c865a3cc609b81a36522267d1427b4c8c70d7034399c23e6b11f0b1eccba990b12663b2e4e09cb1dea50a5c7aa9249d968f22e4bd394ba4df675)
(k 7 10 0x3191efb115485ea77a3e929ac92a5231e2a12ea1909ec31e2a93b2c99a421334b98f1545df623c504b293242639ee3e25c8f2a67ca166b92892c2d0d1533ee2a23c8785bd40f72563c7c24a2da1e1621cd618e486a6574dc0c484ae484c6252574d8593e50b43b2ccf39)))))
(br 91
(br 80
(k 6 9 0x1d4850f5454fa16c7324a456926b0a4bed1390a5ceb1d0fa24b0b4392535c3c1d485948999d63a3d642f3)
(br 76
(k 6 13 0x4063e6b2428e89ba931d8f9ea4762642c6b928a91f69743d273c602751e60d733808fb22c6b87a14858809ad1a8712641516494475171f272fb3b8f53ec36c951e524f52931f2172535b348ea267d)
(k 7 11 0x23e81a348509347d9a08b348e71f26690a4d1a125454f224a4951780cccd25b2165252934c3d0a9f10347cf54b91d23af52ba1ccd6694588086b8f9ea971033d480a3b1f3aa2c7aa4a4ee0243cda8f6689aa2a349e487a3a798eb413e811e6999c04f31152da7c2d8f64586935c3d0a21c7722c7b0da73087c9501a48f32af018f9ad1aa9)))
(br 79
(br 80
(k 7 10 0x871df153d45264a1e669909454951f22a22e66ef949943b92139a344d8b63b9453dc2dccc3349732c84f628b27484e6c50f25486714c4d95d3294898bdc77a6333454b622e15d0e4cc9415d0e66ca61e8510e3985d8f7330f37d8f7214b87ac54398b619d763dc85de75)
(br 84
(k 7 11 0x78b14fb11343e523ee2a26c87a3c34b164a11e62c040d2bb8290f20b5ba191743d8b25105948d30daba14478415164950a7118a8f3485b66828b532bc942248592b15371f1494e434932851d4f24cc3ac860af5)
(k 7 10 0x13b1f132f50d27d85f4d8ab9dd17094d5d33b89339cbdcb63dc7ba6cfb24b0b87a1490839b14e24151e23d3a1d4873cc438f63a8f24848732a65ea49ccd1f678a4e408e29d019516691e6428d659494c50d4947ac547b96c4d60292a1a4d541133397a8fb264194c523e4a69a4c3d0abb)))
(br 76
(br 80
(k 7 11 0x12e7d03dc4e52514899d4c507d2b8f6f59083da5e7d8a890cd442b3436a6e4abb065c7e5290bcc90a2a485ea2ec42ca5150bb97cd6262ec8b33422d1a42a1c428da9b92c3c929ea11f4f48ccb1f490a5cea24e5d92f4529290b358b1d)
(br 89
(k 7 10 0x1294941ee267ac85154e48f9ea2360678c741de9221cab9de26215039287b1dc877ac3c3d92192834c950a10f2f0da0de8d214d2154852769ba5e6d43c960623a91d243dc4c32c95eabb20a1a51a0f62350f5787834a15e301)
(k 7 11 0x65a2c9323c44e624951e20725404d68709895d1e4750e77887899f448d161ec8b668c5438691ea8f90134a5c818da1550a3cdde524f580a1cd64847891b1d3bc3bcd6973e87acdc35a164d61e5dc9434c051e454f50f624b692022ed3992d4cae85242929e68092f25254e4a69878798eb1536a9)))
(k 6 11 0x80a1a5050b7a9649791ef919632e422c832e4e6b12f7da5cea12e62c85153d4949f30d18b310ea4c49734c9576036cc58a7ac0c8bccc7ac85e6a1)))))
(br 137
(br 79
(br 101
(k 7 10 0x7f0ae3f8a0cd68e771763b8ce194a11e44499e6ea39494dc50a0a8728efb20a328f2773fc54a585699e2a1e49d0654950e8d5d8b3284339fc7766c8492897a63050d247442cc50f1511b5468f253f898c1433c96ae4945da1c4c51a4c4ef570f21dd9a10b294953143d1c98ab33728e47c56cc6ae9b99e8af1)
(br 59
(br 141
(k 6 9 0x428859aa8b592a43343a9328592894d0e0b571863d9413c55628b294d60a45479335331f242989f2284aea8b05262f1948a124a793c49aa4b05acaf4133219f91d2434799a6af5)
(k 7 10 0x1214545baf44d666908693362b4922a52e431f22a40666f515a23e9999d562662a68ef516608a611d5434928a90a671f3dc948e9291f749998ab1431d3f85ea6ca49ea1d5427b7b84d9053d956f509921cf62f536185574987d0c1ea9d0f18f9d4439228508559942cd3d88520aad2f53623e3364a334a97ac848291f92bc55757))
(br 80
(br 125
(k 6 7 0xa6a92a523a90b1490bd494929475e22de3647e43450992f6860692969333a68448ff4b0ce9b041a4a165315)
(k 7 11 0x1772123690a5d1728e51c1d576679087b8d91c4391626a7545d294287b17a7911799a1e85258f746c8d91d1572578d5c459754550e3e52942ccc4a50a43c3cc22367521d1723eab4697c2ee5e5b83e50a613d86123425e8a1cd0b698dacc428f2214792443c8cf21bf82e8d2c52944a61e85b48991a4734687ba368a9fc43aea45d29428878accc14743c9515a48a54548594c3cc29b))
(br 94
(k 6 9 0x264891e490a0a17cf24c5e37f23699a1e2b421d37292260a2b4f2525290f23fcc5e2610564d24ccc446e0a78a1f2942899a8b05448a4a24f2fb)
(br 122
(k 6 9 0x3e4a92424cd49314be22b41485f6890a4a14d221e99d0443e6a21e66657c892a9290995325a501484a19693ecf74144acc8283ca1d054294a9b)
(k 7 11 0x56cc44db14b33ec928878a9ee5b125788fb8a9fc978878aa523145bace4b0f2522530d4c45db14be05911e4b4311a16c8792b14235ee78cc487c35364c41a692ac9f24cc9423769328bb46d1a0ca7b26c5b78ca567570b6a4956549151a48533416d9aa9122ab4489090b2911a691024851a428d25f56885adc5b9ee7b12f1b598f145c486ae8d95c2ae5b7887923642670792145bb8bdd371f))))))
(br 91
(br 59
(k 6 9 0xfe7903d3c4ea2ac7546aa41fd1a1fc913aa843683f9f62a7a96b2aca13c4ea9926a105aba355246cf14cc0426a8d5486921c7d24a9a8d77f0d6474c84895c7f087429ad430f)
(br 89
(k 6 10 0x992068d0fa1fc973aa8422d520d68b4c8429ad430f20a2152e1cc751f4854c8971fc8b1cd3528a8daaf1f15794a151b012b24c9f225ca1b487f334977d8a111b948734cc7c92c0d1a91)
(k 7 10 0x11a991ec8b1169714a235525f14a235524bd0f26b01475326b0265ea6b8787aaa446a6602890a53f92e0e64892e4393f45cff1d0754b87b42aecbe26b1510e85054aad1a2354a48490a2b4911b3f3ac741d52e3f93f264fa49422cd51a1333f42aecd6a1)))
(br 75
(br 72
(k 7 11 0x2f53b13252956618f71f0ce8b8bd47eb32514a264c37d8993b8619571f46d5cb48ee17a4c9dc8fa364af72629084cc96d23b90506745ed2acc951b030bb474762ac92a0abdac84cc844c9ea7ccd51d3e846ace031b)
(br 93
(k 6 7 0xf51360fa691d542c30ef3e8871ad661accd12f258f67d50a647c8f930eae53e360d29b17c919ae5ebd)
(k 7 12 0x78a6690b0d522ae8dc7d56770f9a288b1de660aba099c2968246c6c3b9ee426b2ae978ab8dacc3a8789ac3e9dd320fb43642774686b598abc7c90c0c4e8773abd5563c4f524303528909d499149309f6a550c741ec3ab0e42242c32ceae1453b9672908d8f98a2f4997ac86370107fa0879a483b9e63e1ae062424f3dc8fa066b06b34d254a55c94c6ca4cbd7aad)))
(br 67
(br 93
(k 5 9 0x152559ac97b2c1b4850fa511961964b979944bd571ad0a1ad968d4cacc3147d9786d4697a9b)
(k 7 10 0x1f2818b2a5103a08819665ea9040df28d1654b1d40424426e5f0f508c51968d0b30f20a4754578957214cb46c04314ca2150346a4532b3121858f522aa11dccba0846c0d2223446c86022941ac775492981d04525355492581a348abe61e1ac879d4494d7031663bbd4234fe314a535943244594e86b3aa8494846bc47f7cb2e3aab))
(k 5 8 0xad15a9b0a92ae7d9092156aac5585e8f29b0eeab568ab07b8ba857643cad2cdee7f)))))
(br 119
(br 144
(br 79
(k 7 10 0x66b14fb0549315dcce0a8dbd41a55a528828e247a3576cb034d2529264ce1d55225e362ecfb14a9b2667d9ed1b176cb262a4bce2ea10d24c952224660ee99314ad18aa92e925142751051fc1ecd275acab4f252ccb46d9b1f)
(br 85
(k 7 9 0xc709b1f68e405473587d8f9dc4887d4b9255244bc7c9607d47aec9c9e71f938508faf30faad3bd0440cb4c7d8e23e4e2b447942753bb0c1f602798f346d421ac7f65898d1c4baee0611b8095a514b29f5e67712256b1c808651d6720eb4979a5e3e8d)
(k 7 12 0xf71f3b8f54e47abccd6970f580a3c9b0ea4681ecfa66a852e05765cbc9da347b47aec03a9a5f6458694e5371f0bb47c0d5a075414f71f3cc3e98e9b548f30ae3a8755da3d42c3045b1c9b32e8e4a41fd3613d2e695683e9f61ee3e3354226469284d6970d62750e3fa6de6a5)))
(br 138
(k 7 12 0xf91f29f2ec30cbb66a0b5f03c9429f2ed9b491965d99a2b60a2949f2643ca2f49a58568793353f4b3b83ea649c9394ccbc28576cd416a6335057d9fc9c841536bd1493ca0ac356866a8449d1ec30cd4e51e414cd4baf57628450e925e9e4087b0be443ca5428fcbc8f88faa4ee49d1e1ec2dd0c3bca542cd253054fccc529055595ac7)
(k 7 11 0x26236a6c2bb2d0e13ebb66c5c808a2ca68650e4a2ac6597a9f2ee622a4a51868f14a9704895d5a9b14394a621dd864ecf30da48d0e82ab156458f350d2222c9b999292247d99657a2a7e3f050a52ac4b99b2919666c94a3a622b4a507736aae83058fc0c12ebd2ae6231e022949f3e47984c93f59aaca65e29450932bb252928a15e94a970aa9dcaac7e522ab398083bca5392522169b4192a7d9b1b)))
(br 101
(br 79
(br 144
(k 6 12 0x21a8732a4a1a60abb12243a740d243a24993283fa660a50852542691eb5922e993caf41fcd2ad1293884593cd2a520a51d1b92889265ea20a32a248d142329fe3ecd)
(br 102
(k 6 8 0x55217273c445cde3c94516c913bc6c26e7f8abd415c246529c9de3651447a464f010ce8d875292792a67f8a84499c4590a3c94354d4b33d142f91d33a464f1f)
(k 7 11 0xf14544c51d435232731c8d8578a94524a86a464e639014345683b9a4ff15a59e4928a5234a18e8572ee1a244c7859e20fe63d0d4b8aa1c505292b842ca5322b443a64a5069949013c889124792b8874cd14948ad3c932c79392908598a662a4942b58e34c7de305)))
(br 99
(k 7 10 0x809232120305122f721cad0d690921829212730d47c21d218e90d799f5261263d91af721c43c743dd052bab536a523e8691d404949f30d2168ed650e09d296d30b4748fa4a49c7d7a94b4103c95a5f19e3e2b435ce64a8d908a5264788f24ca360aab)
(br 67
(k 7 10 0x1e2590b211585a3af53ea64a10912428e88522e6522e8d92aec0e65da3643014cacc12785c0d223363a1e7214550b475ea4a41653a0ff4b46ce4f986885832a4b393351b211298ea172780aac4e4ce4a5393e4ea4888ea6447522166433922af97a8f324e9112215d1d2cce47bbe61aa5)
(k 7 13 0x24c378d24e52920a8a9a526ad21650922b30529d45e932bb2b81ad7648a843d5253a922a59389d2020af3749d7699034a8576bd24e46aac4e4cea590894a960a0fa2ca642bacc4953224f255ea849b89393927273252731f33a94938911331d9291d08d47606678f92780aad9a0914cacc28a9099e7249d22a506f9291543450c2d2649c81a17254caedee8f))))
(br 125
(br 102
(k 7 12 0x7ca72a51264751550aecb302ce3f1b828a92cc7ca3ea4a94a4a863a24e99a6ef952452893998a53fce62a284404d2b308a9eb393b8d63d51f61862c74448e3390f5414eef349aa45263a79a72a590a5c2ca69808859ca3a4e54a23c1129390bcca2a0b0109326c7409a9347e8a5291f8a9eb395493908fce62a8ecdc468558a8234ea778ed2532b7)
(br 130
(k 7 10 0x2cc5696697122b723e2f5122dd6623f29484ee9f14a4cd274c42f5132112751479c863f294f8bb5497c47e36564a993849ab2ad2b228b1f54bce422445bbccad266515218fa7c24299a7d7b6d949c413e2dc9fa28915757b1b94849d5b1f15227d7b3f14d8f84ba44895eccc9392e5bcee4301)
(br 144
(br 60
(k 6 10 0x2eca917aad152c71ea4758a618c54995a30c565763d5e6bd0e69950a5c284ea0738f9265dd15155e88f17c8da5ebd7aa7c1425f0fb01a2a2ab7)
(br 53
(k 7 10 0x4e4a92ec2ee9280c9c3155a3cd422a4a14c8459344c9e6f511d3ceae9329e8f932a4a854a17d494057a97139272a0bd54ac722a0fb493a9ea22a7d405321d48a9947a8f53a97d424e41a52e469425f12e469c54ab7)
(k 7 14 0x45450a3ec51124cbd42cd324fb1c8a81b512a10fa997aadc15a549442dca93ba762ccad8fa34a4a3ea111a2dcee13e56a363e5e9544b8bb4c82b976992856e47ca4a853e65a284caecad0b73b927398a8469429f12e936282f4f34fa244ba6e44a8424ca21264f91d4b9d542a913e2865e8ea65ea4f)))
(k 7 11 0x13116e5353f0d0ea24d8a2a5eb1d0995b8bd5253e3e47b4e4a1a7c2ecfab7998b72b4ff150bd47c2f6aaa4c3e52554556523d673278681b6932714af10569d52e4f94a5bc7c515f2a4a849c9e64cbd63b2f))))
(br 89
(br 128
(k 7 11 0x234276858ba3af109d1ea992888725c5492eb70879298a316927713e2a56e46c8d9ad2f1f46c8427c5596e4f92f1baa89d2884fa241a52e2531b4fa15e22767725292a14558288d325909254e5298dc7d1acd0692771f90819a892a49990cec2f56e63a3f339291f26a19b5992c3e86112bd2771f12e4c91f4693f2504f9dd7a235454ec2368e2368a7b8fca63705)
(br 146
(br 102
(k 6 9 0x6f2848d88510a695da5c475520ef0f4692948aac0593691b0f5488da5d22b70859c891284489265207794ab31b42d1211b4ce4359099a14a15d88ba363729524d29f)
(br 67
(k 7 9 0x1dc489521ad42752728790f0cabb4c95b0fe9b2ecb4c2d3e850da0bb4fa1445d769932859194755082ed332f10a9f82af447454c3d3b3b885976f706b4cc3d0a2169f2451d43d4218f1d21635c3c2f8ae35a4432aee068d)
(k 7 11 0x31cb70bb4c9392884fa2442ce69912e5d9a6b22648d10b3aadd5228246c6c4492246b1c87adcd72116e2153e43c2aa072113e69ac881a44bd122b723e9f9484baec90a7c9796e6b4c887d1c9713246b1cb754c1423d7631cf623e161a45d9372f122f90d23fc2d7a1ad0b43c915b847e2f2320a07a82af4ad20a850e68d4dd0c0d285128a109987a6685acc2d3ef7)))
(br 122
(k 7 9 0x9117a4bd3123b214ca5c8e8971dd22b7242334f7416de132f7416869f097be442881156514ece44756e43aa69e10a9f282aace443cb797be48ea724e56ea9ad97c12e4fccc91bde2a4be3a21e4fa24a903b32a664349)
(k 7 14 0x8aa853b40c50a0643d0ab716e2450ebd0c52ed52234e214315316b6273153166f210a1ca57a153214a607050a1ca450e52a14f848ce42eedb29266f95ebdc2de062f4998a84b93425c5916ea926e993ece4a0942468975eab4328973a98a9122a27a7e422a5590c7568b725d3e4a52140d235b8289f1324e4f62456e26505132829ed3f5b7b894a442451d4baac8e9394a522b711eaba86486168da7d9b1f))))
(br 143
(br 77
(br 123
(k 7 12 0xbe92a9491049d35394cd3b909214a5394886197b4914a5e987253f8949eca4882d6cbe1ec792364ac363ab453539a584a58f4b2f8a4af4994a5424a539273234ce4a9f17a528fe052ce505486b65f2853ef3)
(br 130
(k 7 10 0x4f8a963d044f95956c845685f55c2464e5711655ca6c9cbe674f85297c1e47190ab456a452e1162a4be9f0a29c65246eb254ab58f5b11b49c7f4cc52b1c54c855a28278c6d214fc9448a66908892643b92e8d558ac9e493a66a2a42639a55a49490bd456d155301)
(k 7 12 0xa49fe2a42a7c8ea02c70ae2f4ce15c674f837af52e4a478ce48ed244e62a949c481a2b2563cbc40c92b1d565042666792a34a9071a091aa59c8a12f4a522e8d4f8529443e942a926ea4a4a27cc7bf9a48ba768a85593e559288d629e55a15a2658a790c5495568d808553d4a50aa274ab2f5ea52a5de721)))
(br 53
(br 91
(k 6 8 0x52a861dc8da58a531e16670a129299a584c9dd9b1d236105aba4277adbcc3351a2344951ab4b34a1a9aa2c15521a48d4153301)
(br 99
(k 6 8 0x125101349d526a90f64a53945926a52723a8790f76915b41122568ea2b64a8d9089107956a360aab)
(k 7 12 0x27285c9d4a20b2742c5f10593c055a2730312192a0249501669dd568f0b224a3ac84acc14d20f3404ea0eb214155a6923679b35523d49d2348e9e6cd292809f5321e44524a4860269090d4cae4864aa4a857a1215055240d21949031695048d90a2e735b25248672486372503d9d440c92ad909e74952881c1415a79d26821353e922752072546c8413380a351d3bb355697)))
(br 71
(br 102
(k 6 10 0x1654a295864e4528eb1d5b83acdc5f495054f8266655ea0a9f80a2c30cb7489254f8b720aa980c6c1418a9d6720ee8d8087724a91c0e3a266611153b9d53eab)
(k 7 12 0xa92b45ea7c48a3ab71561d4539c87b2ac55cec92c6d5a49d1b4f8858698da342346929da6022a426602b707561ab43a97a9f0a394d506730327e4e30ceeab3cc8422d0312e93c855a49d3e244999564a5218da7ce24cc54c8493cec2836928f2193a06ab1221cd5a504f14853f1b92834a7cc30b725e667b4ec48aac5496e30c915585bccca3a8b2928b274fc6e03050912b482a7cf6f7))
(br 85
(k 7 11 0x13f15404a4931526ae9cc743ce824f8f320279a349f398ad1524c8f33907a9e682f314546c04fa24a236031b1ea3abcd872109f4495227c46c79c86b692a028d39836a24569e680a35870503389099e9e9c9d4809fd1a4cc46c844e64299d5c80c6c90a660bf3311b21adbcd2e13346cb6316428d26e4569281286799fd3ecd)
(k 7 12 0x82c051d54b1c798349ee82a4d5a1ec234ad34a4c237213dceac3133ab9e6234c38db3552971ee2a60a246960e654892af4f3212522baa2ca4e2514a92f8a3a8b29808a992c144a54126a4a4e4a980b36369f14b4ee6e1ea75ad95b798a980879cec92c6c45d2cf211b0120248a64a5894d55711413c6e32529aa2c06369f82880c6c8ea0282a2c415e68ea641cc5b4944a6af018da7d9ab7)))))
(br 77
(br 155
(br 123
(k 6 9 0x4e4bb1769cc941ecc392c3c17b215d87f5693b17a77878bd132f54fc548795a2b49daed261dd8643cbb4389ccbc3bb0cf95e84294b29798f528455d432912950af410aa194bcd3f0d)
(k 7 12 0x10f23a1fe2a26487a2a79a7c97979e4265ea5e8bb43d019d8a52ad0f2b449aee0626424e0624cc53baacf20d2bd0d2a50d28d0c5559e52e2848d1ea5d15a794fc849ca3a43d0397881c3c54c75393ce4217587c743fa5f1514240e1e4e48b0939cc0cce274a57987d275762f4a52a53f217a90347424eca295ea5ea066721e91a669f123429522a53a46aee4a4745dc3c8b8f524cf18ed2c628c546c860287))
(br 167
(br 128
(k 6 8 0x42c3c3162e8dd2c3166663a2e18f298d886a7ca987c149d90d9293b2f4aa24c4baf60a4ec43a2e63a4d8b21)
(k 7 11 0x79a072f2433b0f7948bb90ccc97a468793b43e4243d218e8234bd3bce666711214f92121f053b887a7c8ec0d0e177214b823677214152f63887c85ef5b13340e1e2a30326663c565e1a4c31039c9175da342ee7631637410d23c9339c89721d175dda50f9082a4852f6369f094da63699a42ad17a81c3e0a15b171865ec3c2ee42236733b0c356a1e21454a4d8f331495a5214e55a11a6f11a875dc0def25))
(br 128
(k 6 7 0x45c9388eaaceec724e8b9258791d21a8ec9e968707745e3628aa9878932f4f521caca8a94a7e4f05)
(k 7 11 0x49c773dc4f91a52956c71051ee82d4515948a52f5f217a52bde727120a4e5ee5a4796388aa3af911d439ef39389150aba1e93a950e2a4f31da4bd440e3a27c9d2342851aab2f61e43c5e9324fc9c4cb1c8a9038e8548a15ed261e87978b4ab454a4e9f087819530f8288ba949108bce54a265530f18e8798a2af293e54a0f41fcd2398c2a14157a9f07f348f24e8468ef295244f8bd144ef3938ab5ef25))))
(br 155
(br 102
(k 6 9 0x1425ea7cbb1431d1762f5570f15926577031761ec90aec4ee4292aae1e13e8b4ec3baacbb8abd4274a92ad261ec4faec9daae1f01)
(br 123
(k 6 9 0x5290d3d53e7b171499425e931455ea564a94e64b0b05967685aa6575e8b986956c944a6e70d498f51317a93992c2d3ebb)
(k 7 11 0x207252522ed0b40e4b0f13355976286171d206878991862a10fad9ec87c2c43cbd4fa06bb43cbc3b903ad83a97b3340c2dcc3819354057b5b458ad404878a980ade76404f524c8a89f548f5454f3334ed035587d1a434a345593250a768189f2ac8eaa64fa65ea4d57a790a927526267737a97a49c8d81a1d7721)))
(k 7 11 0x22acd3dc292ab8a8ab8e929414f7869c4669053354a24f05568669dc0aaa93bbdc6692782a2c93ad2272bd49d9b1b4f88da449799b1d1ee829058da7c286d21ad523dc35b367222c6ba4c3d6e43c24e0678c144e4818ef41878229dd038e8614fb3557250ab8782f6369f13b87aa43b97a7a8f54961e24e3aab66892c3c1535113e54ca4ee153694a56f1b152568bd3d48b4f8932f4f555c9e0b01))))))))))
(br 101
(br 144
(br 82
(br 72
(k 6 11 0x31cb718f4716ef70b32acaf639ac0f68ea8456a365229b752be325043dc64468f72935841adc3d826d050b43abd126715611a8eacd0e272f75b9194e51d578b327266c7d3f1708e9ad8e93)
(br 78
(k 6 11 0x9911e4990e869eb390af2fc879c88f24a8cabc52cc623292bdcaebfa3a0c588f622f393e9292f48cc5ce29f119438b14f84951935aad8e12651d0e6510e5123529224994657ef3)
(k 7 10 0x2b51d16e58a3a4e54724c7d4f8b731d5a8b04499e7221c891f53e56abc40d5e8c850a663a2c4b7799b44391e4a48fce4ce2fcb7418ef11749bec19d1e5bc7de60ce8f0f35097a9f0ae358f38fadd1621c8f07da8228a2672671294151744a7c9c9254e4d624b4744a0d5ecd)))
(br 138
(br 86
(k 6 11 0x1245932431c7f2a6a6a3a933995e1fcfa991363e8588d27f50820e32694a9845787b27e2e1fc9f498590c73c676993ea74558af12ab7288b72bc9f8b857a64ab2dc21a7cfa79)
(br 78
(k 7 11 0x7b4bd0b2f4b125e859265e84acc4cd1f563390b12ae723c5331d07d4c885aa6f749d26272512728bac424c8f3ea657e07d45cf6995789c96485a3a9924a51e72b143aec21d7e24a7da3e651e62e10e8b8651e556a0963390ca7aa64fa9f098cbd1d2ac92ac50e4e54d4955e24ab124aaf27e2ec9)
(br 74
(k 7 12 0x2dcab1e250a644de5210e55abcb19c99c0c3395b88ca726158a0c20c7d3091719d1254cfb3f857ce4f29f0695b93e27ca112750a659a2dc58c649ba62978af0fab7a988f939f68ea64da0f657a649c8ce9f0fab73caec55847aacb73c8b72acdac9)
(k 7 11 0x11d2ec534d29f04993e799cac4788794193e3ec7914d7d9ea6d5da641f53e4743bd26bb2c29294b77a7d424741ea7d3fa7c5087f22e9b9ccfa1ac829f48f15e4dcfe47a84dabb4cb3419a16e433ca64a14182cc9b23cda3ecf53ea6451c934786d1a44c9f56ea15d899285920fa335128b0fa7f0552f898ce4fa7a9e53ebd))))
(br 89
(br 122
(k 5 7 0x17a911474f88d4ed8e9d0f75d9011ee2350ebb368af0e627a06773dd3a99)
(br 130
(k 5 9 0x2b44ee022be3e99057c047b95e0fa46ced2f43aed326d13ecd)
(br 146
(k 6 9 0x349012aa3411a78a660208d43a65766d06daca2e26464a34aa9111e0f699578994881ed5e63a64b127caa9d0578acd1cfe9f50827ea3c04ee8ba7d3a27d22cd)
(k 7 13 0x13a9f244c902350ebb3693a48a644e922ad08d4889d244cd9b89927de31f27264c345d89f0da992749e1b4914399afb0b11f6994e9222b439a06994689909981a4592122ad09da464f21cae2dcd699789540fa3d4c8bb2b427c8ba1d7699489174dc3e9231f44c48c653a405190e6405199ca741168d18e7d4c9392653af107f4f9394eb34ab35))))
(br 68
(br 87
(k 6 10 0x9f4c8911559345193053d49c8ab4895d4fa543da024c8872641dcae558f643c9592254f528a1e4f11966a7ad9c80a2f254fa749ca02194829f416e9b1f12532a853ecd)
(k 7 12 0x92bcc51cf310ec99295d3d491262489ea9d08f29ab4c7cca5087f82b353ebd047eb698ce68a828559289320279afc873683fa7d9ab107d4fa2e20a7a9f4ee1b50127c9105592b250e1f4952441f53e798f580a758eab0554c4fe4a8ab27c5093ebd254a2a0a7d3c899254236632523f05132f51328292ac936879a641f51f3fa7d9a2542568285aac92a8522b7))
(br 145
(k 7 11 0x2aebbbcc4cadac256c343ea1a2b88b359544c9421f457a859a2ed22272511dc8c9327b0f15a5327d4e84e97b4d233390f69911615caaad3ccd41c5621b4cd19b1907d3c8db014c84593610c574f9e55b050995785d956af3c8af27264a1d3a10eaf668911e29d3344e99abb3d846562f310e26632bb08755976c936a542644cafc9c91d4ca1c4e8cd4ca7d7627407d3daeece66a655ef5)
(br 61
(br 166
(k 7 10 0x177053686d32a644c8ab1175d9a49966a84328f727c92a6a875d8404f24c85164c942ed32649955e9d1324144c9940d4fb4cd14f2488578fa654eab4575764d8e613e64aed222dc50aecda324ab10ebb4e84caecab2dd9a95)
(br 159
(k 7 11 0xad2ec56bc4cd035ab5e2551222651a2ec550732a9e55a15e733c4bb1f68cce53a1325566cd43c9222bcf110ebb0af479cd3a4e4f122e43aed1a1328f22ea166c9421d3a2ace62acb77889110e9d16e2350e6d5d91721cb766a54438874f96e0fa66a655ef5)
(k 7 11 0x911e23c68a1b60a7aa641e5626483cac4ab2ed328d0f22c4aa2dcb122e799255888f21d32bb36a542ecf3928929ea4a8faab24a4aac67217655a542a8a325649450ab25176f54ca744ca2e09f799e66a274819e2559289116e458c7799e52a264a29e60aad)))
(br 54
(br 159
(k 7 10 0x9d284b1156c90b778846c4cfb32a6410ebb4e8f3508579769d2928ca4c5d9e6a15888f404f30fe579532351ebb4cc948c9228e8b7798af264931328cadc4ca32875d8092b143aec47aacb764a5443846aed1d5b95ef5)
(k 7 12 0x12a4953abb2ac4657679834bcc79c9542b71254e86950af44652a1033cbcc3caee4ab10b1162b721658aad2ac91e66481cd62f332422c45ade3abb4a854ed254e6e42e8e2352abb17e5ba5e22c771fc2ca1c735895316e3b90f1746bce4a15c3f9265f90e5588d5bbcc978951f56246aee0a16ef30f2828b746aec5bc75ea99))
(k 6 8 0x2c42ac78a7d22bd026e4af324b3958a3420a8d26c9294b82a7cf20ab2dcab591a522ad1929a846ce44f9e43c8ee2c4bb43a2ec9928ab2edea9d))))))))
(br 120
(br 99
(k 7 11 0x11f0fb0523a7ca2a21d12b72023f91247491c0482a2b1f3e87923f051f28a90b47cf6bf3aabc2ba16829eeb30894f93f06d4ccc44c93e8ec556e454a1a6235c64495399891d4e6468ac7d56950949ecb3488791233ca6c2ce4a9122a955588ca4685882965298f9ec48d0b2631f3c97d3e12a4951f3c9ec399254c51f4bc8ed0c7d3fc547bacd32ad)
(br 72
(br 89
(k 7 11 0x990854f8264d745494ee47c429252e9fd6f1304d5258d9dd3e0ef1b2ad6ecd16189919329133364a3351942e6a059cd74594a621926b51e4b134650a870214f7298f80f6ad0fe85a2ca421c774cc962610a7b54d0b4e632f7)
(br 124
(k 7 10 0x10e27aa2a631310a5552b194faf4899194950eab23a8991d4644cc4c33c94ea1ac4c993132268ca1d0a1f7292968727a43aad2aaf12f19a4abee3a2544acdc4a90b3f8c84ac744292b294c4a1c96262543ed2b551f73526a89c9636b7)
(k 7 11 0xd666aac5ea7c5589f5da1c5e95a2dc3eaacad2a8ad15ab742cc424a875d92721d561332524a24cab266ab1911e499564ccc56e6d11944c874f95a21d560d655214750d67724a3a90a8757842c651324a142a1a54ad8c8a189cfc5690a4acc56e7b10e11f4aca48710eab2260ce3bc4e4ac95784a99b1b44d012624fe26254cd8dc956e89)))
(br 63
(br 89
(k 5 7 0x334875ea7c4153ead0b789889a7d9a7b892a349f43a844f88ca269f669ee9d)
(br 91
(k 7 11 0x8ca848922609f2a8d31b14236c764a2b46d8ccfc06d92a0a994695a2bd2a233393cd0b31085255258d84aaec66a7e324a5252ee262842aa6452d0e1f69966a563af90bb262c92271d4c8bb475422628eabd2a264af17d5b15)
(br 86
(k 6 8 0x82a4ca39132be6e46481a6dee7b0c99884c992afa389904c9f6269f0ce499924c9ee6e2e24ca4def15)
(k 7 11 0x2629512af922619a9fa38669ed159ba8417715262f950826337a5a362847d10b3189be53ebd11a324ee465134950eab0f93a8774e88522a3a9e43e90a87112cd1129d1294481f4fb249d489a96877ca553e46d1f4752510f156488720a4fa02891f64749e8ef478991928f134766ef90792566e27c4fd9d0e26e9f3251d3bc5532af))))
(br 54
(k 7 10 0x11523227e93928f74e91d4544cc950ebb098a3ac943aac24a997b880a3222abb98a4a8ea650eb324a455254c83491615d36992328aa3a9350afc4a8f922a8e8bb3ce4a6950898a32f323223c7321e6224e4abb095459133989faed0e24b3f66c7532b7)
(br 45
(br 171
(k 7 11 0x27c4c442be53ebd11e48d3f4389d09d2550e7b08789be53ebb0873c885a1d3aab10a284f62648d1769513e857cadc1129f3a87b404f94141dd7e1dd121f4bf7c9d41d4f64484dcee757cb35325544f8cd4ccd427d123dc953a4e49904a4cf1f4fa249c9393a976285314fbe52aaf09f898c97b89d0858da7d9ab3)
(k 7 12 0x1f62c9354fd3734a629f42af43aa6a9289f2ee2a4959a2fcb742a842ecfa2dcbb07d1acbf3aabcaa2dc5ba2cbb08c9d5259cabd9a2fc3499a98add0a992260cd4cabc27e2abf9b8af15ecd13ebf9392744d0b1925dc550e2328a91343aecb32fdee9d09f5e8bb2ac7bacc8aadc1dcf64491347cfa2268f9d59aaf4c89f2ec3e99a3ac754345))
(br 162
(k 7 12 0x19aa1113508f744d322859a730692fc438895f9545bb353213e44d255d9954256a2c225422fc6b21d32af1255084950147d5e7b3e5321ec4fc555a79094c4c59c7d3e123478fabb2ac44842c4df2b70ee9b8851f50e27d120ea474fb137cabc1ccfa1f26b42acd321f4bd13e85509152cc3ca7c4fabd5a49)
(k 7 11 0x1f2b72acb309f5e88ccfc4fbe5315b8439547d33556569e4166734c88f508f90f94a99c4a9853ebb04f5f2bd4f95a3348ccfcf9193315b84050e992262259a9f59a144d42253f25215421f47c9d44c60a9a95a17ef93a9545d88992a0a3e4eacd202648773aa15322ac4fa244e55623aab3a8b75d90b4c47d4fbe52aaf)))))))
(br 138
(br 99
(br 86
(k 5 7 0x4f94a9b14a8b252296329513e232a4c154a14b3946562851565887b9f5329d)
(br 78
(k 6 9 0x132b10bf2ae522fd320878cac5074715e0d6bf529560fa4950eb141ce4186529c85897f554cc744392a5581962e55ce5190e23ea65620fa4491938a957e9f)
(k 7 11 0x890d28e8619c93eb711d30aac2fe3a2cc4395e59ce48ca0a5b97e9f42a649c8874295114759a15324e49c99c45c99475392d90e834a9392548ba0a2726543a153eb112547cfb42859ca4c22c48cd4cfb0fba38f72fcb1246a3a1cce619c88722c21df7392663a12aaf0bfa08b12fe3247cfb82a153ea5)))
(br 63
(br 180
(br 86
(k 6 10 0x44c27cb14e834992673d89d59d1c348fa1a4a12ac998984c9ecf20f29958cdc4994224c64a850a264f2b71361a5263c87d24d3af7)
(br 78
(k 6 8 0xab0774cabc5e8bd2656283132588f250d9a334792ccb13e90e9f0872a8873de6215f2f2c4873de86c9)
(br 76
(k 7 10 0x5796e750434f9767d1924c458cdc1a5315091f2f09795e627d5d9b44383ea7d621dc829429f10ec95787d07d8987d58cdc875d81ad423eaec1ae5ec95ba143b96e2dd062843b9434323e7d4f894d1c3e91f2f1423ecdd76cd)
(k 7 10 0x20a1e4cd44a7c215063bcbb3e89c9f5360a1a1d0544b341a60a43a1482865439567d4fac4348693a961534893e4fa534bd069929d4f21e455d1c3265eb724ab1192f736857a7c5d8d6b72c42c68e25f3164a1d0a2c4bd14d4a68e9f2520dabd9baed9aa1))))
(br 125
(k 7 10 0x648cd4c8cd9ba84b30959b99215c4a99a3ccdd32af27294926415921e532ad099a381e672999b89f3256126e1f68f3943ac43e90a1f46d20a854c8795693941487272569514e4fa9958827e52611e4b3ce432865a7ace872724e5f27d4a88e86b9ca659ab7)
(br 59
(k 7 12 0x3353a9f0ae9ca3a6490527482b34794fa64b315e2147d2728eb3532b709f668cd4eaac3dc8cb36723dd92263050fa792321e5199bb353ebd14146626828937b84d9a4f2ad28615c9d989664c6aa06992d24988d31956899096ab263054fa3a4959224c510794993ebd232990cd8cace2b49d3347d9baae72b1)
(br 169
(k 7 11 0xcd41482b24b113e47af45899a46464cc60a5715a648af2b427cfabd3c84c8f2ad2bc3eaf52a0d23e8ae9909f348fabd58857a644cac4286a29caf427d7a6766cdc8f8a10f299979413e47d4a88ca723f016eab498fa329958895139aaa329966adc324995b8bd275664e4c9588694e5314655af7)
(k 7 11 0xb12dc2850a873dc50d1f4c942cd093588bb325321e55a51c5895b2f46c668f3434fc1410ab133672262992c4ad3363213ab16484110a8710a544dab10dacd508bb58d3913e569929cd0ca49f21630342e727d3ccdc4f89b10a3ea7d624bd294c427e522acb18cd1d1d3254226c9f129466263c9633729682a32b73dd5a61)))))
(br 162
(br 54
(k 7 9 0x9957be444925a492524b4958892a94a124ab17ca0c7c87d92750d25331d0794e8bd2dd4224b4912650be5624dc9da4ea9c94929f6f92d62c68ea98bf11eb721e5f314caec5093a474828f60ae8797cc532c9)
(br 36
(br 78
(k 6 8 0xbb938bb7b8bb66a3c3e8ab3c9624e43cc959a9f25e2949f2c64a12641a95322c415d0651d3ea59cafc4f9562734b5f83e9ed760b32550c2872532ce56287)
(k 7 12 0x9b90e5fa72fb528b74c892d2529509cc4f843ce4bd077d0d1fa497a9f589422ec1dd6e1f53e431765f9ed3227d5a791293e53e568ad285922b42f4ad3c858a1d4282a7e9224c2c5054fab4a11627b893d057e3ee0aa54185290ebf192b70bb3e8598fabb43a7d3285))
(br 45
(br 78
(k 6 10 0x2ac8724a9f2cca45e90e334bf4fa245d93124b494f9e421ec61e492a5f695da3a2fcb14beaa9910e7b8f78bb244dc9bac4ee438a9d9c43b362e2f421cb2a52c41de6e995f852962bf1ddef39)
(k 7 11 0x10f3927c92a84495394faf42dcbf3aa6414347cca929e5620794f977255084fc94a98897dce54a2dc82a2c3a9e41f493a6e773aabc3a8fabb4cb348f91f14a57b185f9eea50fb5f9ee9913e4cac6722c458a844397e995d850aecb3142b70874fac59285))
(br 78
(k 7 10 0xb238ca45f887334bf4fa240b2cd2c6aa0f69793e4956265b4a645883b9ad5e21e2ec90b14194d293252653e2bd9222eaf569e44f95e4389f0f2af11287a58bd0b23cabd9a1f4418f7172bc8712677588bd1172ca94990f2b15f8772fdef39)
(k 7 11 0x1129f112a524a44a84991424caec106714947dce54a495422dd32731621f7394954a5842cc954229569285054ca2c4f93908fb34bd9c8872f64a9f5888f96325508b70ca2ba7cc916e579d5322dc9f22c3da655a79)))))
(br 54
(br 180
(k 7 11 0x1428f2ccab12752afc2154a4dd274bd32af09d5e8f95293122e9dc95621665797ea512777a3258662b1a3a0c17e43a4d3a334669315fa4c98add422332f2c33117a8b89d43c956246447c94336333710e9286911ecd8ccbc1f49ba2e7b578499f56e2c50b0fb2f4387bd4c1a8fb2f47cc532bb1ea2145790e97a6662c9)
(k 6 11 0x8f2fc4c90eb32ac7c8872dd331d13a1ee47a4cb75089b1f4b71258c9f68758823c336a2878ccbc23cb7a9c94ae897a1c9623cb7a9cc498bed32bb08b4a9324784e9322c50b311324ecbd0ec9))
(br 93
(k 6 8 0x9f10a4dac43e88f6685b93f3142a845e8fa20c2ea3c9c9f59a13e43c9d0a9903d9f5325f91e4f83194d4e6ce5145d0e9d)
(br 100
(k 5 6 0xf2bd043a7d622856e8515e5247bce4aa2ac97abe629d)
(br 156
(k 6 10 0x9f15622ecd2fd3e9d10e27443a157e2755e10abf3dc3585557b351230a945b8b727c79274af5f8b72bd9a275ee991164d87d26c8b90e9d10ea5418334aa790578b943439953eb1)
(k 7 10 0x5093abd0924ea94598cd5b97e990a59289d98943978cd2766eb1049d0aa53368253d1b988a53366e214588af4499c85a3ebf50ec629421d4aaf055a1899055a4a255ecd09b4c81556343668895e9e450d9a5f8cd2fe3e1e49958a76aa9f))))))))
(br 102
(br 123
(k 6 10 0x122b32ee531303cd16b75285ba45662960b1f0a15d8895b850cfd620f322e915b97f291698bce54a252914e5672517626af95b8f9588abce45b97e8311e07e41d556e91528a11062dc8748a956719)
(br 129
(k 7 12 0x23ea529248c8f942a54c9f31d0b72acf2448599331d1562248fa956ef3162142479b532bba4c9411659ccf25528bb508b72ec47d6e734c8b72acb31e6851669d132bb0731e68552942142854c92721c599dd3b45248528b759c745bbcc1ed32bb2d8b72242bcab89be41431d55accfe2ecab10eb322e2ce367aa2623ab38fadd2329)
(br 141
(br 72
(k 6 10 0x5e9192cd4a55a3c529197c9761014968251e32859dd669f112474256aa0ef557aca47d9557ace4aa977357c9192330b2329cc7d4a06147aac3b91f31a7d66b7)
(br 162
(k 7 9 0x296727c89d598b3284995da3c4494a215f2272a53e57a4e4a3a2e85598f910ab35da7c274f92253e13e893e5621b4f94c827c679eca4f91f68fce54aaf0f94f87ca4d621eaf94c89f11e46c748fce54ab7)
(k 7 10 0x1194051d0ce2ac36a4d6e2748e9f25ba548ea948c9f21f2778e97699578ab2cc494b3949f31d404369f259aed1e14a2156719081215672926af9080abd1223f294654a0ee9d2021de328559943505357c96d3f57)))
(k 7 13 0x12547411e35a656e2455658c648ea0a7a9491232913e5553a588ab48ce60255c479b427d7655a4633230b4a5227a9ca4b6980a0a9f5e88704296d459ca4a82a7d6220a7928a20a9f266d2491b4915b93940442d1f2da7d5e8910e358b49ae7285815e1ed5ca14cd2447cfba2923398ea0a17e579249108b8e8495a53e48c7e520853190e45d1d3927c23cea16d3e54c6d41da4438754f95b2bb1f5ba4632a5))))
(br 156
(br 72
(br 123
(k 6 10 0x23cb711a1198ba52b7264f6ad11e6391711e3da2f1f435195ba9408d3e47ba1ca61a133038f89910d43d0d538b88716e3a97a4386b4cd0e32b3)
(k 7 11 0xb711aab1769f08f2b64a7b09d1d55e890bd2acb72be36f9093aad1e08ea32a59eaad8e1f2993241f3179ea955e6b1565b83ee528b96e55abd122acaf07d98e36b77c88bca44fa4a8e9f26524e7dd051952a544f95626a63c2d1245c3291b0d25f1921b0b528acc94294cea1c742bcf65994352c341668d14af935c5e0687))
(br 78
(br 99
(k 6 10 0x43892cc4beb10fa2f9ea1f52a17d6248c892470343aac2c4f62ac9f44abc58acc1ae5e12643965620d6591d43aa6c2ca4c31a7d7e21a929d5eea5)
(k 7 13 0x4c48913e58a944490d989194354b2f17e2fcab2c498aed0f030a5478bb2c50ef711210d2cafd4a1e4b18d859c35ee4bc4c52345e06870775790eb11121063186518d3f2752afc479318b8b317ea586bdc934515e27caf4a89f2bd622ecab2c42630b589765f224a516248d315dc0d0e22418c206d29f93a957e17659a3c5894abf1ddee5b0ae2c4ee4750e0b1b39de361ec98ac458acdee7f))
(br 99
(k 6 9 0x4487b3e55e59a6417d3ead2461e51998966495122243ec8c1ce4b312cd32495010fa9327df2b123e7a82891ab10d6bf11aa0bde4a5a4fb1443597e7ca361a2fc6b46c569534bde64cbde32a5)
(k 7 11 0x7d3d52313256963311414650e5889f5fa944c88710ebf52c0c599255895a5051952bdc1175b90eb14988948c58c6d3e1ec1950e8dbe4438b18d9eeb34c847e1b4152d142167ca1d7a236995b9661f2870b35b8bb43a649f5882667ab721c43ac43e51aa0a32f728216f1f45c47ca9c2ca327b489f54cf78cafd4a5b24a2ccb78f82bdf2950eeb11323e52a26562b78d88fa32b1262ad2cdee7f))))
(br 78
(br 162
(k 7 11 0x7da024ecb4d0e4b17099495629185fa654b1d1930d129638f20854f9de260c998c9459c05631b23e898c9868ad858c5e7e91d264a52411743aed1a7aa644955e43b266224a8ba1c1ecbd2bcbb43c4c4491d2354abf94c0c15a5290359c7d139484cab44ca444895a5dc4c2ed1a2ec3ccc56317929313261af7)
(br 129
(k 6 9 0x10e95649331d434a48af1768726252afd320f6872bd932511e2f4bb438a55f8af1dc3d94a87488b33fca452459a664a15592a66622acb3295411665fa3652c7)
(k 7 13 0x24b3110d466635717657a4424b3158b1c8e91d3a858c652a7a8af2fc8eac42c5e631e1731929b44bc8eafe5217f1d4c85ecbcb12d263afe32a517658824cab2c52b19474f515e58c94da0a398d3f132c5662c54a4bc9f1ea4aaaca52cc8cac58f1b)))
(br 123
(k 6 10 0xb34cca414a50d668d14359976f992c5c2943256946a82b39484caccb72ee6210a4caccbb0bb94a4a98addf3132b2648929cc852edf30d)
(k 7 10 0xaf2dc7c9fcbb0b3192af4286494aafa59766b1f21f2b73987cadd76790992b6628088f156c714aaf358bb1326d22494a950f2714a4c9921fcbb7c8c93e4bb1f27f5b92524a568f54ccc44c8b72bcbb92be4f21568f07ccf556c71293e54a4c81ee267764abcd610b131432bc46a6627291f23e4d62cc5595e6b2ee27252b2235930d1927c9320d7252641ae4af952c750f03))))))))
(br 121
(br 120
(br 143
(br 91
(k 7 10 0x1ac1dd56551a44fb349ca829a9357d9569119a22421602fb5f86920292d4cd63eca99aeb6971320bf213dd054686b12246c46aacf25f5693715ac94291b0ab3cd5c8d9fc4292e459a43485d27cfe44a452b3102da563623c971fc4291e4bafc4b8fe8eb35f6558f7112cd0d2954588ba344866353474d6a5)
(br 95
(k 7 11 0x24a9322442a427b0bd26642970faa909b4484928a1a47d25642fb4ba7c272973592112e6111d4949289b4509b214bd4c25cc2a9cecf624b33484a487316c671ee6e10a5b1b64b6905b9ca42614d89cc5c27e722547190a5df6a5)
(k 7 11 0x514d6458f68d9053e87f28b0528a236cb214da5c4964225cd74a848895414fa9720a1de42d73daac6495a2a54a294851ee1dc9b82aa53e49c66a7c4c4f266b5d56c5055cc434a951e3ec4c55a6b1214155a571f656c4aa444ca94d624319325372f022c9b33d26428c8b2c8542694b89b0569e46990cc4254cd558957da5c3483eecb218ca953ebd)))
(br 125
(k 7 11 0x12ab716f211214d5315bd5c041cd5329790af45ba6a12a5157f49948bd0bb509655ecc45e9425492a17e9352d26431717e254bf12ab7989175293712b31295431d24231d5a274ad13a5ecd42fa145d97a1b56e9598824d5a5e9d41f5525093a13a4cc857b3516e5e97e8517a954b8d725c5969a97a732121c25d7a4846b1fd6e63a54428933698e55cc72768ba4e724bd3b90afd4b19)
(br 107
(k 7 11 0x56cec4292624d57230a52141fd4242a556f1b0b79097f1717e1b56e13abf50c745485bce4a949824d5717a485696f2116f1b9dc94a58c39097e18a935591b5bc04428c730d5a5585696e8515ac59889dafd2e2b455b16460c7a5a1c49c844d8499ae960429a6ca939dafc4d8bf498c350bdd4b19)
(br 95
(k 7 9 0x11d0bd3169b1712a4e9034c84bc0d520998b9b5330cd1b4d24cc85424743dd371740c989433b52c941b52150850b14ab906296a12fa143698e31e7290a56624842f642143219785b933219dd6d2e27290a6c1ae734b2ae12f5b9089363cbca587b316ae51e43370c7a389749ced4b19)
(k 7 12 0xc511950b0c25e32bd0296cb199dadc2de3a0ab368ab22d4b278c8bb0a15dc743d83f9eebd4593913f215dc666e8f12e5589bc0d8645d8a207371ee439b4975d8ab30c0a92b4ee4fc8e0ac518a4baec4153e4baf6021ec7ba5c7ba94569561fcf752b140a29327e46264da4baec49d213dcbe3dcda48427e6ef7528f74baf6329b)))))
(br 144
(br 82
(br 95
(k 7 12 0x53309ecfb24c6b0d67d91f3ece32906b248931ae4b19126358f724cf6990d61ec6b92a3e45c35869265268fa5df6cd06523e7da35193891d4ca74999eea38f71ae064144d90613286a4b3335da5ea1ac496d27b125b4a6c4a833a544a96c4da4bee3ea9)
(br 125
(k 6 10 0x1c4459eac70953f8d650893a3c9f25e3ec3106998fe1fc8f27c3368a3369a698f89909f54e3e3fa448f8d6a97a897117a6a4542b713a488cd44891334d21a532bd)
(br 107
(k 6 9 0x1865bd2c50ad22657a970939c8934ba443d586225192657a9d29230cb7948a124e321945146672610c23d6a630ed247c938caa44f926265255e845c7d6ecd)
(k 7 10 0x2f4509eac30fe45adc4ed1647556335862ad7a8f0fe3d53a5497a9b034a3c8c9321acd2971369f5e89f23c1b4a94da5d860d23f9291a4c26d334398b6a91538d847aa497ad9ad6f1f04fc9c478a97a8cd5099d86156224d703152f511b35a4d8eef))))
(br 75
(br 125
(br 122
(k 6 8 0x19aa12a45096e23ec3549240ee8fb0d525bce44e96e2dc8fa6ec34fd527109d4f91d27d6e4749f5d97e99)
(k 7 11 0x2dc5692ab126663986568a09253b19a56e7705589dc1f4f6399320ea771c5862b454afccd1526b15aa6a556e1cd311a434a622259b0558c7c27576106a923a995b96256a4c132752b461a74cd9a84fd6c6196f4d4aa842569a5242c513612924ad349212a4dcac8fb5b419e55a0cb4513e8089141c1532bd))
(br 143
(br 173
(k 7 12 0x17a58b5c1353e24d62770a2aa4d23e97e264ac8fa2651948ab57a1cc551a4cd58850d4d6e6b0ea468ae619252b57a254ad15c0fe8a8d58a6c3e84a9dd862a64c87d4f91a30c249547d3baa57e4141551a4ec942a519324da95589ec4d99a4f9de0792268ab10fac913392952112491d52536b0c2489cac4e24cb34eeab)
(k 7 12 0x2dc406d2bd19ab103b9dead1de991eee613aad116bd2dc494d266a62b129cec2dc80af4931eee62f4b4ac4a62f4b7262b135c6ca3abe494494da4ecc4a49de1875f9295461bd45691e35a4447b36d21ecbd0773c92ac333461a66b9c6e9aab04aaac54cf6a96182764aab28a8296992a1a276caad649050da4e86d276d32525562284890c954e4a9104e8db2550a3c8cab57a9b))
(br 107
(k 7 11 0x26c23246e4a99639922b6751ea7161aa49984a93ac37a926ab0ee2823dcec2a6766928592ad1255692a254cd0964d8f73b3b93b49466c15261ed2550ac4558a108dd6ceeb13384c51949537ac9e55a1ac4fa2c495624fc6d32bd)
(br 119
(k 7 13 0xc72ec5daac6692ab101de926b4c98e648990f6c9558951ea9f1ea9d20a7aa65762ac49aecc9569f41a5928f12a132f54e84aaecc91267aa655624c6958cc40f695495923353e1f4cd4c824a4a7b1253692566a657e495622c55aa1)
(k 7 10 0x2f47b1ea2257aab0997a88b12a669ed420d2535eaec263035b95a51c573dd162b44aac4f6830ab2a41d64aa161895143251033c92aad6481b607252070d13a36a85624e447c94ad5ea6c4365e9d89916252d427b0a1588a15ea6c4c99a5884cbd53a1ea4949466a6542bb9b8bb1261dd325ec643ba065ea3c4997a2f6029285baa5ea6b17a4c836c95622653b3112a334a920649265ea4bd0392a86b6bf)))))
(br 68
(br 91
(k 7 10 0x2aaac45a0c988d6bf24a4a8ab255224ecaf92b1b2acda152668d61b52b1ba68a6d5c8f19a549ac2a4eeabadc7c27d7a5092a2ad2221a265eb4b3684ac7c4aa4ca13d5521ad051eb1b66b5c24cbd4f942254a1488a1265273699a20c1f495319067728448a4d52fb)
(br 95
(k 5 9 0x194712632558898c95427915b92b349d09f2d858a6c8723e06254c31f69f3b83dc9542a9)
(k 7 11 0xa29ae930f62e98e1dca13d5ae3ec710a0d363e5d4fb0c479de1b41b54977aa4ee284a96b88f47c508f62e932ef142d76489ea924cc0c7ab5d8eab09d1b51e6b88199a8f619270eed7558c30bf1f1863ebec3d672d71591ea445a5278f8f56b9f69d23e1071b6bb353ebd035d7a71a2855928ab136559fc870e6d73691f0ab2541435cc72aa55520d782a7d9ab1)))
(br 61
(k 7 13 0x24ddec70ee274a16b850bbc33c7c30942d71052547554835bbd1f35d3a776490335d8eab09d185ae1dcd74d877142d76184e9527740d8ead1ae40dde8f87724c9f3286b9369d1948f9ae4d9546bb364a2b46d0faa91aecd828273318c90364a744398ea94aac44fd261335b81935254adc954214dea27c4fe6e8f77aec24c79588bb0bb4a9ea92b354207dad9dca115759d374cbd447cea1429b61d3552bf)
(br 54
(br 145
(k 5 10 0x24d033d4bd133315da3c21d62ef04992ab155b5c2852612671588439ac3d5529b1377aaed32bf)
(k 7 12 0x10d55850b0d768f0a15587a9428f5dbbc26e8f1ea875dbec24cbd558a9153254356ed71193251e4942548d24d1ebb11e494f749afd4226e175de6bb0cc95582ed2ac9137818bf5dc9464a4a5d5882c2c958a5440c7daed2a1766992a856e2c4ab1eebf11e7d88f7782364af75faec23af59b8398d64797e8d9284f11f031f6bb4aadd3331))
(br 47
(k 7 11 0xbb2f4ad1765e8bd17abb56a3c589424653abf055b1d5a1dc9328562ef1264f85092a791ea9d13e9119a9355b5c11b25588bd5085da7c4fadcab4a8558695da3c4fa6c4d8ab478ab5b89b4fc7c2ad2ad756826cfb2ea7c498bd1753ebb17a64aac5d9563ecbb50834984bb4aadc2f6b2176b724cd2ad4885e8bd11e43aecba569e4418ad9ac641dd5a107654a8bb10f0392b253b31)
(k 6 11 0x5e903284bd3d5310aead5da3c5589307d49aad8eef09d2a53612ab155b5c10ea9358871424ea4d760e29d2a536bf)))))))
(br 102
(br 128
(k 6 8 0x5dbbc9cbec4e5f655c7c449222c4ab36cfd2305eb5d562ae6b9ec5ea253e152492456e27c4faf4aaac44297ad717afb2721dc9f3bd53a6c7d2f1b)
(br 148
(k 6 10 0x17f0f46c073bad6e1f494ec1768f9b8bb5fc0c2de36f517e56cad92b1b5b91b40d571f236206a56197e1269727c46cf64ba8576ef)
(k 7 11 0x2249743d230b12a45b8715887154a5e3f411529c85895252c0e92272a57d845cb752a4f494e63f1d02860687da4f211fb4ac4b7448f717e5bc0c25e3e6bc6c1ae070f54854a7e2c48f8eea999a2ef723e778892957f030f648d5605ba94d75b2ed7f0fa480973bc7e3623c3d8a535afe1f5b23615654a3e1f3f1de479ae2b6b38d70f5fc8e7325)))
(br 84
(br 156
(br 82
(k 6 12 0x26c6b23d533ec8684d90635ac64b6908bade3e418b76b8f747821f25819ea6b5fa347b83dd363dab67d8d70f5f831d0e6b21e83589262dcb12fe3f19)
(k 7 12 0x11f12a63c643a8d74ac740ee9b588d76389b5fc945fbd41ea43d2a3e9dd563bd76618ef6383e9dca6a14f55f9ec8f8b146e0230c552161a21e91afc4a8b730dee919291b0d731d2ac32ddea89162a48fb35d261259bc3606122f709d92ac42764a3aafc4766632522958f88fb248e9ae7db1c8fafdea97))
(br 162
(k 7 11 0x40491a1a1768f35c4ba469b928d725c77b1cd72f23a1363bc94f5252fb879250bb9bc3606871ae8f94a628858685298a9b27ea189f62bbcd71361dc6b26d2e13e4b9deb691c7e4ab114994a1a7a95b48c359dcf592891c744b93b47eb691847a0c9459e4a77a3f2981afca1a02779f686881ca494bbd4914d4495b4bc063f05)
(br 168
(k 7 11 0x1eb290f711f0594c351d1ae2dc829eebb47c94809de2fcef8289326c64a3d8a35c8f2fc4de069b92c8c21d3624a7aaec82a36495197bb151e46df612562862a4d8f1b77850c944de3292bdd7e7b11d4050d9a83ebbcfb8289317ea10919bc0e4a46dea97041c34478ad9ad7f25468235070d16e778c54d8919acf540d7f2582862a3c9b3bc4ed255fc3c9dc6c49bde32a5)
(k 7 12 0xdb414a426ea594c345f96e63c642963e3bcfb3d51f8e836a6cef0ea9718a5b98ea58cc9c1f66ba54c5137054ecf58084a9222554b298f852bbcd70ee4892e18b2f52c7e331b149296520a59dca61a25f498c8adcbdeb0f))))
(br 78
(br 156
(br 95
(k 6 9 0x22e8cbdc3593624d0326ef55dc8c890922ecc781a5c1c486a32830c78e8f587a335b3587b96d0f4d95b3d5f6a5)
(k 7 11 0x9b8fbdc3d5ae1df036488dbd50335d8eab09f4a90d4665e09b52c35197baf44057a819ea0be8725d3611d464fa4da5dde7daec8e8ef35e4a1dc8190a8325426c777bc94a29194a91f2f4939291913b41c950a5f98863bbcd79189b3bc42bec8c892af636d71254d91d4cd2b1f4b89b20d4ab1))
(k 7 12 0x17e449930d15635d1f5897640d7e4484dc0d1f64c94265ea23e791627b97e99206c992cc42ed0e47dee43d035fca45d91f5886ba3eb18dc042066bb1c81b255608cbbe4e81a3c3d5f6778ef35a5c40d1e4da1d76025ca577c9d0f8ccbd7a093c5e62ac9034c93118e4bc0d93250da4952e5293b10afb63885295258da1f1958892a645d88d52ca49289bc0d1952c3d7f51))
(br 72
(k 7 10 0x206c32ec64aac40d1f94ab45e96e559014c55a790a55b9568710646c2de071fad856c7dde1765b95b1b80c149292586894ab4b78fbdc499ea11b92a1a79133195e8891f6975b8324eb1f1de92c0c3267af51ae478d6bd10f475ea23cef8189f35cb717a9ea5e3e955584652a7badc254f78fa06c32f54b39)
(k 7 11 0x524f526cbf3bcfb17e4d9f69910d878bfb490f434f225e32bd11b07d4fa65122fd1f132fb4badc7d9ae8fa360c741cc63227ca2a5e1a1264f91f4bd6c7791b6bcfc778bf35a3e6bc8c40e6e4393331caca5d933192ac430c43d86bf10649512b12886b08fca4d6b731c87afd1a27cc32dcb12fd571fc1ee8f3ed6e51c6b5dc3d86b9286bb2d6d7f0f1ae5fb1e32a5)))))))
(br 91
(br 138
(br 125
(br 156
(br 102
(k 6 9 0x890fe4486757a940f27d0f26549ac419c5b1ad5e09a750f228a55262827519e3e1d5eaa91269d9551f43b93435a555e4763e555ea99)
(br 66
(k 7 10 0x2da0f76d3f8c31ed8e31ece950d7998a52661ebf26e8f9264c67620d3216c831ec2da4e2eb11174cd0f4a88b2642dc5d62bb0631ae827c86b5490b4c90b3e47cb252a254bb1314ab24499314ab5d6287)
(k 7 12 0x25c58ab45897e21cbf7a88757a9431d5e2bca24ecaf47c8f92657d54ca24263c7c87abe329511f3e89358826c7ca5abd5a18c994ec930fb1f07790abd2a790ea42c879ad334aa762b49549821d063b8d6751124b9f4418c735a945251990a1e20c6b63a555e2323c9f48ea563e17e750c74ab25eaa9)))
(br 141
(k 6 8 0x66a0a8344c9a9314658e99a549a8f999af44a8792831326295b88a0a62955693164c7c8e89594a62f5)
(br 166
(k 7 13 0x19aa52543c99a9912a17a3e9e43fa669523e2f49929666bf4b9212943f90a3ca55862949982a7c3e97b484a49f3334a84b93335af4214d220b333e93366d2493bd5321d43d6966d0973e9e4a5a268550aec1ea7f2154a4dd42d70359b485509320c736bd52ac90e2899214a49dc64c218f193250a0fb414643ec84f2ad)
(br 66
(k 6 9 0x34a54a5264a4a52a9262d70c33d4694ab2435cb60fe950fe1fcaf13262b141864ca4f622f0f262c935a845e9412a941358691ec98a321ec5ba4ac4f96b85892a8b2626b12a509ed9287)
(k 7 13 0x524ea3eaa44a5ea23c9fa4a9424ca4ccc8ea793e9510f324d6a1093588bd52894984589fc4197e589b5424d4a4ccd2954d845893b548a91e46d5081ea7f31e528c984949b49daa52a5d17a25436a4d621ea7f5283686d1d66635d274918f3b3d552710a4ac49abe61e6488999b4929254bd63a4fa643fa2615e9dc6494b24c24143dced520f63f9a43dabc8ca62bd284f2ad)))))
(br 137
(br 59
(br 135
(k 4 5 0x2933327655cd412a6b2ae8325)
(k 7 11 0x129142f91313c9e29912a4595678a52a92826493b6b8a9324668f254b5e9b211296492947dae284998e87b11d54aac5ea928b99842a8499153338d81f553330d2264faad0952151f3d552c903cccd2a2254227f332173b47d52d7a692446d2a508ab46d3206b42a84952644c92a3d5534d648af8afd263e9da5442a3ea16b9b44c91b4f8948f295284a194278a663a13e9513f59e3685a85ae7f))
(br 48
(k 7 11 0xa115250b244a83da1542d70a12f5f294a6220cb322c534f645a7ca1b244393e45b5e93332762971f0fa5984b9a4a98f86b20d42ad152c9a6c8410b3edc56628634d242bcfa34c64599422968729568ad0ea56a863a47cbd2ca4f912a52541ee86a16b9fc143519789dc644d6be9dd26870f)
(br 180
(br 80
(k 6 11 0xd72b43489f3e8d7569e4568439a48fd04faa907f4483eaed2e52cb1419b42b8d73f94f2cc9f324d78d91f21f331ae7f3da160f641c0c9f5d88fd1531262a4a3e7d3d4d685)
(k 7 13 0x2149f0f23e8b3348794fab41f55a1033d512419d4ad2067a897349f44be1e854584b9f447ee28915e7aa0d3ea910a20d162153e0d31f106856b95a3d44292f50e4b0f10ad744a949793e5d8b36495a20cb30d33b13f1f10e3e97e41c0c9d89f94bd49699))
(br 37
(k 7 10 0xb12b44283e9e4895ea7c448fa7a86d1064fc3d0aa923a1e4f13f8bd17e59c0c78c7e8a9086b2cc7d87a643a8bf0ff4329a43e5e7d3c87a9d47d548a6d2cb147cda1acbb1766d0be359ae7f43d0aa11762674d50d7a505217a8bb8194b8f88b10aa11062cd169920a5052156aa48c9925da5e777f)
(k 6 8 0x13e7313e43aec4391f4b9ac40d2a15b3b1764b95b4d509ec4f95a282a8a9ac94a95150cbf4c94146435c85528b)))))
(br 143
(br 141
(k 6 10 0x1c49914182963711528cab43591ec90b1308b1334ef3913e1b512d728266c948c8994653e2a5ae0d693cc5921673f967639de7295)
(br 156
(k 7 14 0x2c43eaa4990d75499a890bfa19562b4959d89f2544c9524aafc4c91da48c74a9ae964b0992ae8633466aae660f33303e92aa9334ce4910a3a9624c85799b334a96c2a52a58b1eb69d89f192288af9987d2be4263aa48ea64458f23395e90828a2c8e9acfe63a5696772860952c4fa529873331c28926319ac7bad8ad2949555a762c495162529314fafc908953fb5c498f54752e22d4a2c51d4a9ae9661)
(br 146
(k 6 10 0x1123c9524cd6c5a4f6358a0c847f11f693c92f116558d6794c952ad27628495143693c8ab0cda4a428b54b5c4c65e45c98ced6256c34cee42c9)
(br 161
(k 7 11 0x52d331d1929bda43c855c749d956d75484a9d4ab64d044ded22b49563c645fa0a2fc7b16d05ad941a58b12544aa3c58acc598e23dca54a9ad5a132cd52e3a2c48f1acc3045ced627b9a5921ec7322c458a52850a4a96c6d0dc558953d895415166720a4ed622959a4a9fdaf49)
(k 6 9 0x504a0d6c8e8268e24aa2dae31c529524c9c498a429535d2c22dae23c4cacd933b04c8ec53a5852a541e6428caf55a3d4284a99da964a9a5921dcab2823fcec458493b8fe8c97f90d2daf4d)))))
(br 107
(br 122
(k 5 7 0x25452c8b30a94586961f23fd2cdaa105fda54a50a144e529486d25083ba5592a9)
(br 157
(k 7 9 0x2a49ba54284a6262a12a5074b12a50953350a92899234898afd4b8593343d6912a4c54277a0941262c94e51915250898a846d27abb6997a1442850d0b3110b25508830c9369ec989dd2a4fc8cd0d254e526b1)
(k 7 9 0x3cce4f92b456cbb9986da1ac450c998dacd92a32a926e2b65e2964a1574398a8424c7f43e8612a7922e8287b43a140ee953c858a96c942ce66250c294cda6a533392d2452d420d244cc4c24659a2b49895a4a90c4fa3298d2cf20d297ab4a523699a7d0abd)))
(br 95
(k 7 10 0x4eca1a429f27642cbd4ee43392169dc3c42d0f10b81ce66e2942773942ac4a941c34529422164fa1e854c93928552f51621633305ed4e675b13254e670b1633b9c899d6c7ac2d3e3d4a7c2c166a9264aa264f510aa135d6e1f25)
(br 89
(k 7 11 0x284c91427b93958a142165e58937818ad5087564aa4a1943a486d3345a65e855e90f31c184fa54c8442c1454b34528da668c943d0a32552b19dc645e8ad8198e1426b1928742863ced035486945c2a8ad3494aa99090304b14a509850b437b854a94649034ca2e2b450952c99da15620891a5064fa944fac441aa59b251424c8a13084590e616399a1330f09987992f74288532552f5)
(br 71
(k 7 9 0x24a9c9fc3085dd4c64cee4b2127643e1621f0b15a64cecc32f0fa30d2654b345797a334f77a84f90687bd6c2294828614aabc4f89f43e3243deacd2183fa1f199a8f727cad105359170f0af21e62348f77ab250b43)
(k 7 11 0x13926256a1ea6a849d9695ea1e1fe9a2f4b297a7f14954cfe2f61f0b9c9f44ecfe4eccd87d0c4a89366962a19034bd21266818851b676b19885d25440d0f97a144ed0a36ac543251421b50e0fa50c3e5e264a19084c9f59af502ecf685aa50e2b4297218192143e76a9069a59f2a13c86d22e852a443c0c5699254ced630d))))))))
(br 102
(br 89
(br 84
(k 7 12 0x49492c3ca28fb4666a43e0a92889c85194046ba372534cec80a4a4e445b5c92c06ae4b81d4ee4791a4bc04d78d9ef1f21e94a3a829052831d43e4b0311b94a4210f36c14809ae224559ae1e8d9288d86b87a3672f5)
(br 82
(k 7 9 0x4a5191af25242949217d8911234d122244b3398c93922685a376192af448a3a1a4892c4476525992c0c35cfe242d7459212368bca48dc6522122469cc35a2c7f9cc7c89a3e27d0f47e5243c6ba1f4909a46d3e87ca42cce64a3dc6bc6d3924a8d8fb42eba35c3e3285)
(k 7 13 0x23646e724e48dc0512971058d9190c31b42a7c4293eb11ea1e21eaf6164943ac64416028988c9de4abd09ca5355416b6859052bbd446529abc7e361d490a727f23e92c0cbd11b9c9f2f55591f1ea8faac3d6423d672fb17a7a8ae8fc6d2e91)))
(br 124
(k 7 12 0x287192728cc2c4a51d46e0214a2566a42d0e328f14a809eabf14a3d61ed70f513242d16529a8255453d6529ac6cd64d4fa14a7b2028ea2cab23a6ba18852f5af1304e52aaf8e89aa652f15e8bce61e4051947449877579170ef0fa49eb39939351325293350444cd5394aabcbd1554cbd636fb)
(br 82
(br 143
(k 6 9 0x232fb2528c9214a45364319b1a3c85a369f08f8192f4a4a9a65e31d0ab46d1e0fe6312a8b7d84599cd73906b3f90548490a5516d7)
(k 7 11 0x40d3b42c40d5221eaf27259216868f035c3d0abf01ad1b5e89f4e50f42d0d1e2f455e720f7431ae1e855fc644a5214188513b2bd033d91683a191d35c4ca6a528ca4a10fa4a732510b87a37194284fca482ad32521690a37195eb5c8d9398e80ca3b45e72af08b4490f4caf64221e90d3c2c8832af4d21f5b42ce632fb))
(br 75
(k 7 11 0x90c648ca3caaa0210a5ec66962731940676bf23623280c6d213ec4c9c8a68a7332032123d160ea8f55a3629b3346d1d0ab80a9a536968d88dadce4d71f2428caaa3c63a1c4f520a5e933218d84cc75190ea3295e7ac84216322c62f699c8890809a64295272a992134a669afb)
(br 68
(br 166
(k 6 8 0x83217010fb47e721071b80a549c9211071b4150b6ba649c91b1418dc7e0242d1b3d5aea90c389890d6d4b8288fc86162031314180c7c5ea3e7ab5e369f)
(k 7 11 0x4e64a80c6c22e4a85cdc90a4a80c4c90a2640435bd636d707dc6d1fa081acfb85ce4124919cc7c9e8f59cc6e021ac9cc9d032071343c2463e4e5eb1b948fb20ad71f64fd454f602132f52f5af1b0950ca930ca4aabdf6194958f88db5c57bedeb399088311e2a63f012169f1b41ee86264d61ed1f0f13e27e3e2f4a947a464b5b))
(k 7 12 0x792369f11e1eb1b6b9569117e41919414fa35880c6d1ea9232928912a4f610fa1c9422d1b2ae871901ae1e8da3243c49c060b43549ed1e2542448d41aa487a3a15685c74ee991224652a2067a95e831ac8093e1ae1e4152277549ee261dcf52ac3c956952c426642485ea11b292c4b4abe4a89347a643d4d68daa64a132589dcbd24a93132858c9b5af3f))))))
(br 120
(br 82
(br 143
(k 7 11 0x7b569aeaaca51912989c748c89f948949ec6b569290d719aa8429ec359334852a8b6b94b40e3b2f20a254a0c15ae286a0c1427c5b94a3295aac6c1ad568d8a9a648dca6622aca9a644fd245f93ea2ca6b614127d13050b33da76f72fc6b9aed325143309ae23a751ec4c8f7317d9ee494264cf3111da1885a2ccf5b35892a157f39)
(br 125
(k 6 13 0x45d130958d84ce9b63142d789ca498a5e9385f92a7b22c8321c214da639ac7fa585f887b2a16731907c9fe961414e4ea9521d5f1d23a47636464999192655a465236307f50b5e9a20cada567321)
(k 7 11 0x2374b3fa848508190b43479033dd05598855f83fa84856bc942ccd7909ee5f8bf142d7a598e35c2ce726b9ac59bdc1367235eaebf42c644954210b2559855d0b46d0ab329a186528da16a14f841a844890ab30926b0c24896955c6b42c64995690306b1fe96a18e8a2a4a2b87b3fa8498a321b5331ac3d8d67f92a15af13)))
(br 74
(br 124
(k 6 10 0x24447cdcabafc15e50c9576648a12be3a28523132aa2be3a3248eccc91a191dab8af1332457a57d542dcd6362362162eaf9cbeca58fe2866610d4b2ec7fab9314e5258b8a12ca92a1626d7)
(br 152
(k 7 10 0x4cc74bb3241398f9e6421073927d12af10b4f9174a4998e913236fb5d992691434793906930a3e3e57464cf4449de26214ad4e5f69127244d1b0993c9231fae8488fe7707bab922458ff1f2a91345d1b4286924b2911264aac2431f45a64dad7)
(k 7 9 0x4dc35906474eb2123247e3a2ab414d63623c6b0d71f929a48991e2ac7b8f86327d397da44419ae31c6d3482731f94bec2ae3ed748a241a4913d82ee4aa123a8ca168f9b8ab133244ee7b23aa11252a921494d28e9ae2646c428db250ee5092542c4daf3f)))
(br 66
(br 146
(k 7 12 0x82c7c36c4c286f7415665f9ae3dc6b9fd338984a523131522a4c948c16b67b098b5c698fa2c5f897ad88f35e9a32482b5e7e0fe552265060a9117e695984cb5d390fec998cec2ccaa488b335c112a93251e6b88959a460a143a685d59a4423eb348b249db5e271b)
(br 140
(k 6 10 0x8da85ae1af2f46d3e9c96c9c8d7208d7349fc27cd72d84faa46ba848207f1ad670135cd2132d798d5c2cd3256b1c6b91e2f575595064fc9fcf565899131f2fb2cd0e23c9cacdee91)
(k 7 11 0x914c51726b1b13e225220fea16bc4c8d9454f63e24415a7b3ec6bb18891ad934589ca45246b9235b8f8b3166ad27ac935c4fe7a911ae15c6b64cc627051458993b29a9cbee2e20ab34e63e082106ae48cf4a08d72cc6b966919ec163701)))
(br 86
(k 7 11 0x8d11a2f503479e43ca8a1e64a82a443c8ea475319291347cd74c60a234710e23aaa45089f23d5e79a288d07557a3caa44cf723e3b95e552266ba3f05489ec3c9031ae3e17c1668aa115635c7e261e5210ea3cd1431a45f69711f44e8a1032ac84358998f8ff13142f7929452648d8289da668fa2c7f6b847ca12a64b130f61ee4af711b8fc1522b3)
(br 94
(k 6 9 0x1663d1b45f90659cd44fa3e2ee274526247d13a28bf20cb39a9550507f25d3e106fb44d76a111312e3dd67352a847a5cea11f1f2631313d8dace0a91)
(br 70
(k 7 11 0x8e8e24742ee069dc4c35c7d3206b4cc7e73450a1265f68086ba025d4e480a663f35202177031af1f4cc142ed0e9882a50703192778990313254d0d1e0b26d4c4f96b81a5135b1ae64cc63e54c6b9ad0312263cec0ae732446b4c93b43b242ea267ba0a448649ae8ec7cd6a959847e5244df31d226bb03f9651f89b5d4325)
(k 7 13 0xeeaf1254785795494a42694486b20c2b71d5791f34a3c9d9f6bf4ba64244ee358244ef1324ad79f835c7cfb4b8908d7a691f92d147d9ae9144aa451469476c226e974c841a932144c3492319a696110e979ee909219ba266b935a69eca291b48a24474874193f45c5d97c6b8986b8f91d5fa5e4aa1)))))))
(br 144
(br 54
(br 146
(k 7 12 0x226a123c10ba69054dc61add6482aa51f1f11f8185947d52b321a44cbf11354cfc859568d8a535d6d4240c0d6592c6b685aa5670f12e266624c5062a495132349172c962a189aec284a9a16992c5762ecab46d3b2c448acc20ed28ca9552d7)
(br 166
(k 7 10 0x167130ae99a16fb20a4149dc66b64f6262252b1f0af2852a0d295051174694aa848292a997daec89861c4cea132fb0bf1f828a109e5dbec1de06548c31a52f1f4ab244c913434ea8294b2a54a23ea912650aed2ad7)
(br 141
(k 6 10 0x47c7d85d5d89ea8afb3d61e0f594932fb8e9312f51f1224a9124cbd5af5b0a514235cfc2a67e77152529eab3878b09334564852ca53b6b84aabca13d427ea135966254f53ba663b13)
(k 7 12 0xa123e25d4f7d8837aa942c5f68fa54192971eaa959850bd424d6305ad859d1450bd66e4a8a11eaa91ae2a506a51ea8fa5493611ea47cfb20ad74a974294b6255264a4a97a97a711f635c8ebed4a1f4d721e6b9c60a26f0f35d1d7a91f3ec5db5d2a99))))
(br 84
(br 82
(k 6 10 0xb0c3cd71255353e2544151e9f2d83599e7205b35a2daf1f13943d662fc9bace1a46e2617e59ce63f030831f635c3c8db5ca221f254e51a43e0af509544d1f35891478a6c4c1ac28a335b9cbed06af)
(br 89
(br 58
(k 7 11 0x31c99892b1d1a55cae496162aebf24a8734cec469220fb57244ee22c972fcf734c7c0d36710b9dd6e4a4ee269b891415458fc0c2ea9a5691f2b68a13c972b685a3e7307a8fa464aa1046d2483979324fd3b54c8fab72f9290f3ec46da672f5)
(k 7 12 0x14123ec914d80a064063f0510597a724cbd440d1fa28649a4348c720264d5cee1de7e1a43dc0c9d95677ad9564a20248c960a2648086b87c94237692b8fb46cc235ce5ea8d23e1ae8a0f66913b2b8d67792a0aad))
(br 75
(k 7 10 0x56c24b0d0f6873a92a831ea509033d4a1adafc3593b2bcf5868951d4ad12a569ad43132365588d2b495478adce4254d3015f87a94d46cd3010d23eb2418f8534942ad35c7c9c91f2726b3e841a3e7524c3e8d26b5691d1298ec6c244ea0d67d1d4955782f8d68d7ace6b6fb)
(k 7 11 0x2762829da864b130a13a824542ad15e244ee20c91509d49589864a03050933b95b478d6ad0774592275069246ba958fd342bcf528525898a13d5ae2bcf51f67a8f551602284f56bc6c1f61ae3f453a857bed1f4a8c3035b1df68d7ace42f9222ac359d68a1dc8f8eaaf2ac96b620aa29231f35c2463e9528a829f69a89))))
(br 72
(br 89
(k 6 10 0x42c92cec3a8f52ec6c7a91f2f6b22f4ad80d747da36971195e883405eb39085ced2f1ef1792892ceeb621f3b8995708d55d7ca2a8257e735b8f8adc966f03)
(br 82
(k 6 9 0x27a9dc7c8fc4c56932fb0c2d72062071341850d5c4e6b6f50715692a9cc7df6142616b99c286268f9ae5353947df717)
(k 7 10 0x1424a8bb1a55b594644652b390a12b8aea5576c90ea414fa29a929d5421a48195481c155a47c41a266baed2a7b0ba11f92a84ea514aea36753d43ed3f055e857c7c4e55efb35d2a89029aed7a818bb4a8bd21c2bb315da550646c81aae3e0a131c6cab17a57d1d8193ebb17a2852a8389841a64ad15a195334529eadc1463a1cba95a3d67220cafa6a55f697)))
(br 75
(k 7 12 0x5da033b40c4c95a40e7240c9d976adc349da073192a0c819160e2928694aab49292ac911b34c04d71f11fa5834c06764748fc06b6bf17a8f89f40d0640cbe0ad2ecd24f8acdfe8a65145509d42b4c998a3e95a68ad05a34aec53d5a46c34326bf3108b97d5a17d931f92c4c4c97a1a4af56a3a1331d406362644c95a4aabe7227c7511f4f8ea99176bd17a27d5e34ab4578ad2ed0134a569afb)
(k 7 11 0x2ad1a1565daf51ead0ad92a849285e8d26149d03568ab9c85593f5d5da54928d7a691a1a447abc2ad4daca2ea1568a1262286266baec899393263f034a9ec2ac8295e3ea7d7a21f255089ccc4579552a89)))))
(br 84
(br 156
(br 82
(k 7 11 0x4a88d8ec7c8da3af523e116439d47121481a0ca21ea831ea6b46c344a4d6253039b87ba3e7323e6baf8f7a08951666bac44f61e6b3de7e08d2368541ac48fbdc16cf685afc2cc8db5cbf428678f9aed325116358bf1ad1b2d858a0c8f23e6b5787b3ed0b106c346cab90b3ed5b5961e639ad0b19)
(br 89
(k 7 10 0x2c53546c46c945f9d4929ef1f0ea868730e6552b45f90e7592c0c9292599a164351f8190d4650b7b83b8e63dac6364951921a92a335747cd6851251ef1f46ed223e85bdc17d8f1b039af655a3b4325f1b35c3d1af5)
(k 7 11 0x9127b0f0f79292a7aa3c23cbf2546b8fd342563e2530f45c58c7d1b809450af9a9545368a858688f8f7255235b928f72141ae1e3ed8e8d7aa244797e3dc951ea254f507e3d9f6b6bf23a3e9ea6b8f8af47cf50af47cea7ada5f697)))
(br 162
(br 141
(k 6 10 0x47d0f82c4d251ea8f91f8288925ca52828e93b87ace27290856491a35cf225c894ecf52528547e2635c1cd1ab358842c4cfb2cc33c7e0b01)
(k 7 12 0x21b37202bf17e404d71f14afb05fc7c2b91a6495a5dc4e520c9ad977132b71f9283a9772586859c942feb71f0949eeb65dc4e3b030892ce0221a94bec41a7e598ae35977139786b1633f11335aac899aebb1665250d2b25fa3cd72ccaa568b31299ecfc44d4d0d1669fa1b1335d6e4b0f))
(br 174
(k 7 14 0xc982a531f18f1911d7d88908f1ac838ca3aa5a188fc650da6c9c528a58e88510aa58c886855c44cec6b59c4c11c6b52bee520d6a58ca14295f61f6a547abcf597c3c8289d94d57c4c8992b1f9483d94a1ad6685226af12b1f8c89eacc9da3e47d2e44a54f51412a83da55227a8f559c16031b)
(br 89
(k 7 11 0x4cd2f03f2c6b617e752c6172525e3d64b050f597821757429a44587346bd431d0aa5929ac414929ae1e6493512325509297abdc226f525f0594a3a22cab20a414f75b10f9bc2e4b03081c4cb192a0a0af0512e469adea4145d2c446525406ae7a9ad0b1b)
(br 82
(k 6 11 0x86c3c46443e0a570592161e6ba1a3c474fa46ca1a1b331624590322d3b2ba370f41845a7f0f35c4c99a3a1ea429ed0b21686a4a7a9ae1ebf15645847c94f53593b3d636d7)
(k 7 11 0x10d3d42ae1e5dc94868bb92cdc2acee4143ac6d063d47ac74d71306b92a36d720a86a024a5ea1b64a429259b8c310b0508e2bc6c998a1488914297c92a367712a4688290f0f429ae2644c92894b242faee27032022548524a4a9b42f8ee9189c6e9a7b1062844ed257ba66831ea6b898f540d7e26a7ac6df697))))))
(br 156
(br 66
(br 89
(k 6 9 0x979328713242d4abf1324954ab1216ad9ea42d4a6b125ada162c63f03132264265ea8ccf65e4ec3b8d639a65631b11f466b621e63922a7c6616f7)
(br 125
(k 7 11 0x992c49146c58a32868f58d91f46c3d63687ca50d44d6c48912089b3c7c4abd6374d22e8682c4be41da4b2aae4898e87d6e32a51658c84ac6deb310a5438771ad3286835a1c35a6529878498baa6495294d7278b95b262953d636f9)
(k 7 11 0x1432327d22e8ccc43c9630d2665d92f1f29521ca5858f910f465eea5a1a3c11614586891ed2a0f68ccc5621ee8925ca54784a9ec5893289236a5a5c45d1a31e32a535c7c43d12232869252e22e8ca0c992169f98885bd5250b6359694cd070d09da0c6b86c3cab8a9c2c6b87c654abf15a449f20d72521635c654a49531294bd12a4c93e52c7c4cbd636d7)))
(k 7 11 0x81cdd5b35c579eafb1ea830997a899819195eacc8197a2f50350d1e112778f865495ae0ca3aabd1f7d9e442c8f35c85acd7a3ecbd1063390f2971da1bd459c0d4a871ea8190b2f4f540c1854a185f343478f546dae12944875529f2af0ca64bd5f61dc4654a6106345df69714a3d8ef038fa548ca3e207252321ee3f5b42d66f7))
(br 123
(k 5 8 0x49d2510392acc4ee4a19331adc7c3e531166508b356ca4f652c56c0d164a486943254c57713)
(br 137
(k 7 10 0x4a4f63e5297da14bb1664a501449921664c83dacdf285132648577c9cc8223e73106973c86b8ad284bf3f0be9f5dc6c21aa12b4be598598b350ca450be67a0c98697c3e4fe2bacd1a49446d3b2b8fea11f2992b4ef03)
(k 6 9 0x13756933311ae264bd7dbe48dc04479ae8fc9486a860857cc35f612586cdc8eace061f72f156ad9772587a1c434fb46d0612981c7c35dea10338d55418fc6eb61123d51f59c6e0305)))))))))
(br 86
(br 138
(br 99
(br 143
(k 7 12 0x141090a6e77191162c677390614092e27cc94289945827d534128622e5e9dc6539388909ecb146cbf5b0f62969d9ec9f7b93b5889d916f7a1d24458ab2652f9089b22e0a22d62ef0a9264f6276c92665e27c997b83ba74991928558c946485599c549ee721ec8b0e2348c2339529b1526b978672a6360ea4fa6c28a2c64a329c952789ec3263a52aae8695)
(k 7 13 0x325193bb5c1f48558bbc7b9620eac9216ab2646ba54f71564cac4ef251ee2c5661449522c7b6b9de30cab0f661bdc55ac4ef4320a35d2a1527b50d9242d321f46bc951b13b43588465ae7d9054bcf798b248c825cf6d764ac50a1f6970615292f64a6cd33b0a526498a4297b2454b0e4a50d2f14a4cc956616297c954377c0c6492a494a52656613a6193e8314a8d8c3a1a55f6265deaf))
(br 63
(br 161
(k 7 10 0x4d95638d1cf7136d70f7a992930a9435e7e416a64584a8f33720ad7778af214b11de69226779ee4a5ae26cab22e6e6152b0c20a5727d365589b23cfb11e7dcdcf713ed73db243088c992619b9691dc284f6d78986bbc60a525052f4ab030a84f6292614db5d622f4a513e9b129309edeeb3)
(br 141
(k 6 10 0x1131054f962b308359a4a7d827d667789852a55258fd1c3897a44d052c5664951f64a5c589de7dc5c898b19d8c98f88995d7ad7)
(br 151
(k 6 13 0x4649da07250838ca4ab32165d8a9aed0b1273b41849af53b050a4e523c9924cc0d364ecc92327d59cdc40d534d84c97a9ba5864a6cb39dc7c1865225e3225ed31304dc0cce5e86725d76ef)
(k 7 11 0x7d5ecdc5eb5c2c4bd3ebbc45d5efb1de3bcfa2f4c91f6b18b8fc26e6e266bd6b87917ab177a3e7d99c3dd662ce3e47c931273b6b9de2149babc937d9ec1f4939090b7ba3c1dc98a5e266b95307eb18b8ab2a69b186499565f2a6a5338f744c99a77692267b91758881a769b35d926111758a43533d824cef213dd1f25))))
(br 135
(k 7 11 0x589ef0d17a4795f370b13b89b2548f5eb5c4dc9557bec0859da068f0bb479664dabe6e17a9f898bb226a11554651345af5af2f1524ecab64a7226e9f0f61ecab4f9dc45956d7a48990fa35ca550aac6bcec2b88b27cab3caf44d84d95c778992a35abe334316626cb35083253659a157a2ec3bc4cb313e324993da6d5e1dca4a43273dd1e117428b12acef490f24e4479374942af5af25)
(br 144
(br 151
(k 7 11 0x3dc5ea5c9d8bd4f93b0cebb5790317a8b4ecbb479030c2bd15e4bced37370af3dc973e857b2552b313626c8b4ed1e1ac4aa6d5e0d64daf41d53634b252f1f12650a3e12f030b12652ea15dbbc4b89722e3e1ec549f461962795089d2a44e87554aed261e57ad7)
(br 146
(k 7 12 0x41abc898a945d3659a5c35caf25ca21633b8b94c0799bccd360ef47898a1778ab26c8b8f8972828b24dae6709dcdcee7b92e8b849cedae12e579423bc4cef47c54acc24e76d71b9ec506767793b8f8932a4ee324c28f)
(k 7 9 0x4d8b1599f6972bc5791f4b88315e4b9e62e2f44b9dc3c932af3e94c648930eac323ec9548ab2649b1de9f0ea973c99c47cef8189d186a93b899184a949830ca2a91e49d89726ceac90f299579ec136c930cee3249da655e5e82caeca9185268f)))
(br 153
(br 107
(k 6 10 0x1e43387945d0c598a499c1dd5619d87434591b4b94323e5ec6d3f1313ea083bcc5922147950e9213e8524c27d0a4e85124d2e779cac413e49aa4c915264cee822f49d961555171f9c93b2f6532f)
(k 7 11 0x1394d8794dd16c324e3be0a8f125a492f1669bc4cb150833a4e8bb263e17c82992851392f9e57a9f25264859ca4c93083e95c77549493c889a64c907b2ce529c850a0c8f64984a1a5e4792f414f6a909d4191e23ec93d9e46eaf0f64f949588c941464a9e4fc4e3627c7b2c672434ef253130c9a08bd9cc7e5e97))
(br 27
(k 7 9 0x4f92f13176f70c37b95f4313b4b95e44d772f23e6b929264a1b262630cc90c93bce5ee524276653bce5629d23e12ec9116c327e261df494be0aa911f4f9132968dc7d2e47d133ed5e27cb146c1ac8b98cbc2c52f4b91e46d3f395e857a749f2868b23d8679)
(k 7 11 0x414b145b0c1dd564ed1d30c5ecbd161ee58d0c5dcbd26d70b15092617e3e5e86750d56415f62f51f8da7c359763ecef828b32edee8f0f24f9ee32459d25622f48f91f3be96b113e58bde724c48fac50519298a53138d858acd1b2266b0b38f9de2f6268b17a49aee5e97)))))))
(br 120
(br 89
(br 130
(k 5 8 0x4a53122e35e468fd143fccc2652242c9492a3e5487d4b8c93f8772f44cabd221fd0b1b)
(k 7 12 0x18f4346c245562bd33250fe358ca15c35a654a35c4792e468bd2bd3ec58d8c9264a5132649528d14a6487b4c88dc7d0331d17469ac4c92218e8bc0caf2a9764b2108ed14ae22f453d83fd15ae27c4fc5c772ae9714255cee27d0a1163f92242d14f6d79285e95e9f1dc62a4a971425290ad78dc4c47d4a0f7139484294abd14a3dd0e320554ca34949034c9ec8ba7e4af7))
(br 82
(k 7 11 0x1566b63c7c31e42fb1036184fc4cfb5e9133ed5e0d638c7d8e126d711d55855b1cd71f06b35d861aec3b4c4c4a89f89bec9329042b5d8615e4b9257a0d7619fc61a46262452a22ea11ae5095742b0c4589735936bd7b8579464226c8b1ed2f117430957dabc26dee8563c6435835c7cfb44cae85838c7c458f6d73ed8e99)
(br 75
(br 141
(k 6 11 0x1ae9924c0493b8f3218fa0609f2147d262bc50c85054fb1447e7a44e9a1593cb150590af440cbd3f9ae35d2126303898aaa4a5520a7d2264a92192cc63ec9)
(k 7 12 0x11947c8f9ac6397a23b1f64a5447c9f13ebd3252a07bada771f23e49bee8b210c98fbdc628c58188eccd0364847937213de6e2ac8283caac9990b1c35823663214db263e3dd21415ae284d70ab4fb1410b450ee2651b57358856286b2429b8f9572431f06ba2a15aec989c94137199b849c65ae06498f3b6b9ec325ae8b082b24bdad9ac8297a9b8f90327ca28d79fa06c9266a2af6262bc9331490af5f72f))
(br 61
(k 7 12 0x61a6c27e90a85039b9ee26cc3244ee8f0ee1fc8562a7c1d5522a91f3c91f1331309b3ca27373f89924a89a0ac34887745d131931f0ea62cdc8b8ee9b8998fc9642af1925d8f2126bb13f92b0d221928520a933f845922772524ca84314b24ca4e42d70c9428c9554c581919a18852bdf622e8ca15ae22c5f2543249990c944a89527dae2550527a97a0ac94dc8e3ec7)
(br 47
(k 7 10 0x50c4c2f6729992fa2c7c908909231912681c966e13ef78fa3c4653e2ae4ec7c3ca8491558bb49b5c6b827e7264c7d36c70618bb4997b3719219d571f4791331442b2447d2f3caf53e40c64a144f9571f6384288b50b0c216369f122274ee50aac8298a475195da4daf31)
(k 6 8 0x11f1133592a7726c92925619379089b9458fabc4866ec324a3c428619dd36186629dd5630c8caed26d71566b862c642567297c7c829ee97c9536c7))))))
(br 144
(br 84
(br 89
(k 6 8 0x415250ea23e4a2349b1f12f030c523f058d90b1ee4a7728a3aa4a4bd2582abc2bcd618e8d9282be5e7d1a60a2658a20cd70f646936c708d1a6ae22c6b978af1a51f8da5ceac9)
(br 75
(k 7 11 0x35c3dc7c9f07b1ae060eaaf2853e23a7524526c50ea8190d494d25089d9ec4be7683252254ea9b9b82a8d26b26c7b1431b89834a3ca12363db15de0699d9dca16b83cc6c3ea2c4a8ea34a6c515252a8fa20b2f349ac2a9053e90518f3b349ee3ec9)
(k 7 11 0x62a7c77a2e26525244eeaf0833bd5ec713e0c2c53b8a1057a3a2e1d4eeaf8989f0d613c5d3babe3e15f4745c8f986629ddde276771010ea4ea55254dc7c1a63e1f55eef63d3463897a6e6e898af25ec3136c7315de0ee9b27c1d57662a4daf23)))
(br 78
(br 146
(k 6 8 0x790ee81b2440caf3c8d72ed321dd03649ec5095e49855932d763850a3f594c41ad5e45cee5564a5c42d413b9422bd3e22e81955621cd030ee3dabd32b3)
(k 7 11 0x31cf6599171f52f1f18e4bbbc4c87d2625f1327b5593123e779f44bc5d922c49aa6566771661ed864dcef4c81eddf4564abc2f92e1442faed1e3da4c47cef618c723e976493212ec930d42192832555e5352935c7b95e40cef3ed2e1bcad97daebb49cbc948f28c99231c9718644d32af24c58932265667728418e7b25d5e50b268a1ae419dea12bc931f66bcc457c4c31cf644d664bc7e6b1b))
(br 72
(br 89
(k 5 7 0x253032848c8d2bd2064e62ea50af5d84baf44bc7caf2b84bc8d92a5c4babcd699)
(br 82
(k 6 11 0x40c8195f1b15e991052c877c0ca11063dabcbd948c331cd22f4af4c99c47cd65586b20c7b57c5c142977d9de52c974e5ae93)
(k 7 9 0x4bdaebb1de6b90363aac1e469478bb6baf4415ae628c755869142ab18a4aca46b95e8fa0705619034144993b49606c54c9ec8298a40c935593b1af251df051f66ba3ec709397835ad303928770ee8dd4d2f9db15321ee358fb3c95c4d525414958d9a49b86b1bc636b89292a6b8f8319e4957dcbd7a97)))
(br 75
(br 146
(k 7 10 0x3bb5caf1923bd132bcd79f9130ef1f0eed726cafadd1489a3e578ab2c4a2a3536284bd1ddaf3111f35e3645cd6515922c4bd23576691031dd621dd0363810c559fe767722677abd03159ad959b4c7d9255)
(k 7 10 0x192589dc778558fc0c3ee8a1d592af1622c63e6baf42f50d6b9de2f5f64d5755163e2bc52e3e7dd342bd8b3b23e1d495315ae35df6bdac90527c284d61bc575da646ba3e7daf4fb2f062c65ae51423b032be7ac57783aaf462a85f63154528a2c57a40cbd629cc5ea7e262626712aadaf2226c598d6456e0a2ad8a7d0c5aea9aa2c063f1b))
(k 7 11 0x9ca3556234694db1c508674bd1b8f9135ea7c4f956177375ea3c2ed2a216bd47b5c779ae35d2a458bd4f8c74d8692f51e0ee8d254af22c6b9031dd8e57a6c3ba06578bb4dd7a8f28c8c6388f5d86393e28a2f3104ad358e4793e698f8ab30c4795945daebb5082631f3bd36c78186391ec927c2b97663a655e7b)))))
(br 156
(br 66
(br 123
(k 6 9 0x91859c8e2e246d72ce160bd6bc8ca52ce1f252b64184da94972cebe2ce1e123031671f0f2bd9bc344793e529662954b1670b3f9222961e2944dc5d8f19)
(k 7 12 0xc32cc81a3ec7949528d0a540c649287b87b24294c91d4bd8c91f94cbc918bd4b8c930c5ea7c4dd7a64a5c921af23878262c34d91f4f97c1d53e7b25d8e791ae4f82333163945861e448a1f195e91927e91c941464b3164a544f92e4ec4f92e59c959235d2325c45d3eb3024dae5192a9492b1))
(br 72
(k 7 11 0x2ccbd15e639865e9e42660630d5e4984b966555ecbc2cc819ed0b929861256baed26465255ebdc1dec781986464975ea5459849566c78192620d25578555e86ba4e5e3ec40d8663c7c22e6b57c652a0bd6bb0cc72065eacdeea5)
(k 7 12 0x52cb13dc7bcc4879ec7ba5c2b25f5592e2c4f73e88e8f6ab4db1c80a4a4963e435015261e265eeb31ee4b9ae0516bbdd869321e4c4972ccfe0be4ac7cef1627bc958f030f618e7b25cea21f37978974aabc2be1e1dc4d932af6388f266ef07761c7c49b5c57875494954db1e46495450ef47e06c74b8992068d0c7818752655f2f3dd66a9)))
(br 162
(br 84
(k 7 10 0x12e40d6635e472519246a031b10f48e4a869033ec81c7e532f21a92891cbcb4a7e31cd74be4725a491b23697809e41ed5e24a94b252e1ecb327cd78786bacc4f84964a5e37131863d9175991f4a487d265e12f1312e59c7c47d2e59c063705)
(k 7 12 0x4a499206c913e35d862bc57a06b34c83dabc771564fb5c358858da5d93131254c825d0b2523655a2f3164ac459a6247c5a5871394bdc40e1a23e6bdbd599292312791cbc56d694b8f791c96922bc97808226c92c50b25989e424aab3c8bd22608d81bde4a999887911b4b96699808d725e25c6b92e71202b38dc145d91318f4b11f38966972ee3647e4e4bd1f44e066b13b2ec8fc0e4a234c389bde5291))
(k 6 8 0x86a332f2528cbdc5988ca52850f659abe5f0f2263ec48c7c4b96713948c912e30cc963a5489b160230c9943c4298a4ab1e331b))))))
(br 76
(br 141
(br 99
(br 89
(k 6 9 0x1dd524ec234ee3dc7c8083b9ec8d92a749f2115e81921121489c5254063f0521e8090643c83404d2274a91393da15aeb1)
(k 7 11 0x10b0f2488792349f8fa6c3c922ef03bc863ed709087ca16728aa4dde3489724a4ba7420d3a856bac44058a1ec324f695a18ab26c296864058a93779f609b9289b8ccedae12e49bbcd71398a8692c52e7718a2792a0f73952a2a9b8faa4929154a89cc949540492a021a49f4aa6e3e1dc3b9ec4e4f67c913010964fa55f61f3390f652c843d912214eeb1101588938ea55deaf))
(br 107
(br 89
(k 7 12 0x152f52c452969a2c4c47de305139358f5495132c53a3d5522c5132330542809a9146a3a6b2c52e2753e2b0858991f3c5051522f4f54ec849e09d214f64693da9c7c1224bc86a6bd1225489d2a642f53589297a9d2a492a15637d0f54e846bd5524c5194289d232854f87ac8437ac447cbd3d52210a49379ad2f2f)
(br 93
(k 7 11 0xcd2a44b897aba1443c6d8c87f25c929b5e20ea4a8f2669ec3c99a9712a2c553929b642a108f368b14baf44d89d4784051b453344d8d22863b21369390da4e95927a673cc84338679ca42cd3d9390f23489e9e63b211214f4f646b352ef5)
(k 6 9 0x27ca1152f50f64b87a9ec791217aa5d9a23ca50778f9217aa5d52c513e2852e25d5227c8c87747ca190a5d9ab110a488691060974590ac52e3343c8b11e53a0c6419e6423d52166a5d3ebd)))
(br 75
(br 102
(k 6 9 0x711224fc94476422ece2242f541bec5091d1f65da3a479f8b1474ee23e774fc4c2aa50c7499a429f5793927d7a4e5215889c9eb330a19488f8cd5c9298a7ac8576ef)
(br 88
(k 4 6 0x6b1dc31642fb0774f93980c7cef13a368d2b3)
(br 60
(k 6 8 0x8f23e15dde47abc8e91d54b141f2f54890623d921dca2a42779f6834faf4314a1a793e4e54f27df64543d5233915e50a4a6291d27c9aa7b777ac85debb)
(br 53
(k 7 9 0x11d125a9a262a675215deaf11d40cf554b145794214281d3e260f58a8f590d3c246067ace5debb20a2031f9092134877d4478a865e3bd137caf44746980834c949ea0a90bd69e898a9c853911aa9c0454cfa46b263e44c7ad3d1f1538f95c7c91f46aad22b3)
(k 6 9 0x14f19227cc9405671f3ec649765983d4fabb2cd3a0fab31eac5548c9266b378c4c3263e13abb23ec5778bb2f45dabdf623a2b93e7d23a3ee025d9a56721)))))
(br 87
(br 59
(k 7 12 0x4544ea248787dc86026d0d6588b1255f6244f189be444e1e8e84fc4c4fa72ef3d88791347cf14fca4ad87b8984f6b6fb87c8477a4b39449338a899a72fb2529aa67137cb342a642153214164a3c478c843c4853d93f058088910a78922f90f1abc7442a7e26b3)
(k 7 11 0x47cef0894d91e335df3d0cd77bec44a2a15d1e22435a95151364564a162898095e3e22454a429b27e4fcf6262431f09e54e0b2520b011e207b5da746db4c4c1acaa1d41e9f552484da4e43a91d233d59d1c15d928083d9ac35c05663e44867a214959cc05f62629d1127cce44a9631524a52c849e8f9aab35df17112488da478b1334296732513e954063e254515127cc05f622a6696c8a99a6d245df27))
(k 7 11 0x48af43baac0db214562ebb20223aa933493b25562457a3ec2446d93bbd760bd3d6429d0d27aaa417b3d272fb2ea4423e7a93e022460a7759a3c1f2bb77878c4d6616685166f11625db354204f54b14335128aac4488aba14913bace3e31449dde7daec829134853a1dd22b37a84ac7c3bc4c7d8ef978f14a89b5888a9e2778983bc4c8caaaef66be44d93a66a24162774287745d2144d3a45c7748acd7a9f)))))
(br 151
(br 89
(br 138
(k 7 14 0x2a46d15e27cbf24236abcaf3715e819ea232bb3244a51915361176358cb5189a4a0cabb9bc3d0a4644b474494de32aecc936a1c15269459393267615ebf1f576971255ea0627e3e325eaf7064c0c2fcf643abe4a1935b4963ec7)
(br 144
(k 7 11 0x18f030af47d033285797abb09721d1b039289bc0d8b591ea5da061ad2e7d0a55e95e819039286b93c9740dea9d1375789b95cf724a87818a4c145797e7b9ae43c95762327d8d71c448d6e3f052b67dbd4489ae53cf75dc952e6d0d79297b42d6b10f83819194dd2557857ce46395e4ba4462a8a92b24d78f83dd07051ee4b85743a35eaa9)
(k 7 13 0x47d0f13787c645d8c71ac9e91a878191f7b841bd4359ef1f1ef199ca4463919293252f4f56b9197b9250899968a7a9519289731eaa4b236069d092b1c628d626a0a4d4c51ae3292a1d0a31c15ba8c94d687578d74e5ea10f1947cf57b91d10f9288725e268fca446a3a0da9e95e0a0d28d0d6c94164b514e606a9)))
(br 93
(br 107
(k 6 9 0x19a334da48c6424b194993712536c64a2c4d42f110e3d854c96462849d7cc3c8284ecc492a0a62c644bbed2625c929b57a0f2669ec474f266a5ca295b12c9b929b54321)
(br 125
(k 6 8 0x24267105256429fa1c28a9f93812aafabbc4ce4650f12af143be44e6322bd1944de251447542579d4c54164297)
(br 119
(k 6 7 0x4644ba3b030cd33867495053683e99aa1123034bc842b87d4b86749c975e9310ff3726e9086d1eed26725e0715)
(br 137
(k 6 8 0x27cbf15e8aa06670bf918bf7c8f94c6062066b1068189fa2cc5e217f311ac7d8aa1c2074f3591507d25c0d7e97)
(k 7 11 0x4644863227d258aa0687206f711526303438a9c8490c0d2e43d154847899a579530322b1947921243230579d85556936cc607154dcdc78a1e3346d25e4213666a862a24626eaf0ae9b21e626d1e2f91698aa42978189f59c4facf692aef1053cdb3bb4c54498929b49750831d6d6757c849d8cd7cc3e32bf)))))
(br 87
(br 125
(k 5 7 0x9cc651d0958ca2654cf98ebc419d9a649318ec84276724e50a548449ed9b0f)
(br 95
(k 7 10 0x3da16632428a89b92b1c8aa1616c4a95b3ac84c78c89b92e3398d03075a492ac78fce4a5933486b623e9bd2d5ba99218195b47d8f1d031d6e1642d1e494d61524295d36152429134959b7b59c7a91592a6f530fa92b1cf70f)
(k 7 11 0xb3b24488572b69764c7c454d6192a3c94f6087a06591d59a7b2070b9b9214553b19281c2e3e8f1221f2495378a95e1e3c53e1d44951378a2433875214af230a9d1d6792a2610f486a66715e6f1564878a2b2522a486923c5154864a4ac7d8e9b)))
(br 95
(br 84
(k 7 10 0x23f214e41f5218f87da0b217a86b81a5c9285b1ac43ea69b23a879ec8e48490b5c78c769e23f199ca940d72587a3e21635c3d3926635eb7217a89b23e77a4a6b81c8c4960627d1d4e63e4a49c9e5eb15)
(br 82
(k 7 12 0x47c930ea6bbc4474d61f71d35e4218e4ec9b8ce6bc7ea67b11da991d35e42fb78890a848ea7224d3947642fb66a5c1ed0b54e2a789196ba1e23f1524eab84198e1e26d8f199ca14419f61ea831064bd4d0322a90a3aef3588ea4c8720cb69d)
(k 7 10 0x9b2747912743d3af913a4159a890f1485f697042c650f23a92c0d3a51525246c5103879ae6d2461acd74ba7642272b4c0c9888b3beaabd05ec3cda9b1de4f93b47d8e7d8aac41d4d7296ad9f71d4b92723b0323a6ba5cda09f25cfa4d9e426d3e87a162a0f2428754ba7c4589b3692f1d266a289790b5de21128b2428aa1e7b12578a2a35d1d90a5d9aa1)))
(br 94
(k 6 10 0x21d2135c9c992f110f439196ba149112144d066b8c922aef12264c4c90b5cd6226f10b182c85f69702768644a3cd745844a0cd78587c9fc910f17c87f15e2a854d8f122490a5df69f)
(k 7 12 0x8e9216ba1ea519221e1e485af2327c499297a86b8188191e8f9de7b1ea3d503779ac8ebee429709320dde42dae22b3b05724d03a198a24d236bc948a88c95d153e9aeef1928ea7216d4a2429c9d62a4843ace51d324f71f4db1c35d522a4509f621506cd10506549942c590b5d2e43d5707b25cd70b690a2aef66a842845b8ac7d3e23a2433b41bbc214f642c4e9532149b5d8eb1))))))
(br 61
(br 138
(br 59
(k 5 8 0xb15997e8710a9b0a95f85fb1c54d0b5fc3d0a4853aaf15ecd)
(br 169
(k 6 8 0x31c5d967211de31d664dac42edde47b342861e6384868b0f5793918f4315e50c3d4a112af2859a273370a19b99deabf)
(k 7 11 0x2ec4db1c43acc91a76b109f59bdccd0750d6551b46591832aee9a2ee76bf04eaccbf4f9212bd923bc8f2cc99a767aafd7645e1e2fcb328ea6a769b6393b12f13166f72d69dac45d8eabf0bf5db36d2351623bc9b57866a0651e26ef5d9213dc8710e63ac56650d2314251deb0b0c73aced7e4b)))
(br 120
(k 7 11 0x1dcd7286192908c9485529b8f9aec711e4863e1de2623d9aaf20640d0622ea189866a85aebb26e485ae7b8f711b216382bcaa3695cbb4386d2028535ca2abcd6b309cabd578b857d152123a4f9ae5dd5e269984fda4b4d4c9a8ee4cd21a9d6e3e1670116698aecb4a8ad74e46ba269cbe676bf)
(br 144
(br 102
(k 5 9 0x2ec5d9268f0bb51d5e13e5da852e3bc4c0ce9ba2f695dbbc4798a0dabb43d42bf2162c676d7)
(k 7 10 0xbb2cc6b31459a9459a346291a0aac55895e0ea46a5d7e23cd73149523576790c93a8b34686926c8d18e5997ea51e88318a8f1ac628af3591f5b11f3f0f55f903439036395eb32aaa4879ae47d5221cd740c80a1e1dcafa39477baa56614221caf98afca9a3c54d42d708746acd766d07723e8f5791f35d8e1ea81a3d7647c9f1dcaf35cc71171dd5e6b2c5669d))
(br 102
(k 6 8 0x6bac48991342daebb1065d9ae16d3ebf0ef23d77030429dd3e5d8772868f57835ec21acd742d6c3d4af9c93356c6b0d6bba4c8d7f0f)
(br 156
(k 7 10 0xbb6b8439acd75f8bf06b438552957f4959a144786b59859cd619566855fabc5d9661546b96656cb3c8cd6855fbd42ec2a92242acd0e4a841a7431d668558c0c6b95235d762464d94a855f881954911ea8fa069d063a3465919578ca1566f7)
(k 7 11 0x6b5f8492fcc759a1459923358899666b2fcea1ad4aaf09b2fc6b2cd0a48cb3a4bdc3148f0d67bace7e3250543e869bc0c2cd622be2644e069d059aed0e588c92ee2616703166851674d8d64786b5f8b1123ad9ad66a91ae4046bd2566bb878b110a8190348acc89aedef45))))))
(br 71
(br 133
(k 6 8 0x9390f81afc3594a59aa45d93314b0f14aa95f967391695d8af2751221ebf5283b93c54a1c4668ef759c840dabb7b96649d0f26ea393751e1eaf2957f15)
(br 124
(k 4 5 0x17f3917640d7ef10bb7b89b4ec93aed7f15)
(br 142
(k 6 10 0x1568ac52ecb3548bb2cde33d0afad9035d881d6c87c8d524cd0378afc2acaf4b8af22cab528bf2bcab1ae4baee46cd)
(k 7 13 0x449266d5f9672118aa94543590f5f95ecd19a90a2a37aec2a539454d643e0a2f464abc8a952b30da6b966bb9093911f35936a94548a92336aed7e0d6bf2bc8a86d91aed9a57091aa49b5f95654c81cc4970f5878cd26e07235d89daa6bb3c49d02c9232b9ee695daa5668d1762751217691275669f))))
(br 161
(br 85
(k 5 8 0x4ab1cb30ee6bb342cdae2558e8d18ef90b3638775799a6bac44e952668953362a9f)
(br 77
(k 6 9 0xb317e5789f598b348ce41b61e2a6bf23ac75291d2c566a90a91b57e2fdf22f4b30eabf1e4a94f963150c94755e0da871eec75986ba72570da63be4528da63c757ef1)
(k 7 9 0x878f97bc8c9354c3dd064986743afc48d6251d27a9abc28a63a0d7e325392c55e0bf21e8af14e4439631559cec35d7a4558e43c589b466a25152728a9e2f95f8f10f15f8de2bb5c788a93c63a2149dbc5157c880a156287115a4a768fb1d668b)))
(br 51
(br 133
(k 6 9 0x893346b9c8b49ae431f0af2ee428ac4c66a7229642d714a106a55486d06d43a96424e521668a12a62bca5afcc62abf)
(br 93
(k 6 11 0x9f1065fd4c554a18a95740de2f922a788f10f241b34921ae3a98a469e4cd90a5c19aa17786b10e57cc4a15f893aa7152a62850554c8d909e33122b234d9214cdae6d)
(k 7 11 0x6bac45292e214a943afc21d7e24e3eaf09f5e8cd588a106b2850eb15fa2c4dc964dd264dc8ea4eb61e289294f917e58c5666142bf152c589878a24f918e2a4855fa942bcc7909625fc56a627c8aaf48786d5489f8aafcb111f5791d27d52c791a6c6688d2c4d613e63ccd234d8c92c4c58988d3e466ac5aeab)))
(br 41
(br 171
(k 7 10 0x8fabc3c602b32fc2c55e59cec4049f588b127d7e10a8759a2c598859c89f0dab190859c749f78a6c5f9ae8e890cc56213ebf4b8d72fdf24cc5f9633b59aec234f54b8f92c55e12af13353e1629d15ef109f4bb34eeab24227e3e18ea56b821d0a48ce463c85670b)
(br 181
(k 7 11 0x10b25c4ed2eb12ec4395e4fa6c27d7a1154299a9f5891722e9b0d6559dd5f1313e3f98e40d15aa858c85159898aef09f21c489ddee2bd0315e489dd8e27c7712287216c7b38bd22b3b9bacc5d8bb26d6242d6627266a961e78b5c989661172327c81d44248b68790363ce53a09f989669d1764b9ee6d9084fa5ca5669034ede2bf)
(k 7 11 0x31a3eaf10e4b9eeb32fc17e63998bfad8b11eeb319abf91a2c51e2699848ce4878db153c6469b137818af0c6971664ba7e66bb2428794543e4625c2cd2ef5284af1e25799a7799aac5d9215985997ef117f157c9034e4cd17e5dc54274cd3152e80834a5d760f2976bc85633b1498792227290acdae35c9d335212453e35c819398facd8e4546d0a59ca140eeb39c8f94550e52a748a8da52b357f0b)))
(br 171
(br 31
(k 7 10 0xaf47c25d62559dc4754a7cbbc21cf925d761bc485527899a7755b5c21caf358a14584590f311ae78be41c490a84c6975dafc549e22fd1d52a6c7ba424e436bc5213e50e3e478a73535f8a913a42ce43693b2158858afc7b96222d7e9d10b4397e5890b7baa45888785c86923e51d1aeb12721543990e9190c2d8eb3)
(k 7 13 0x85abc57c7c25c9f5895e2bccd55939486162c4ab21eaf899dc9c89f2ed9a13e5dac642ef24235887508b10daab3bb5c4c4a135c48dae6bada76262870c635a5c35cca359e2f95dafc5897613ef144836aa53920af19191d52a6c24490c2cee4b86bac5561ee58b1c42e42af2fcae13af7484f14f89111aa90b1b58a991a2c5490a9b06d214d62f4e2328631348195d1abb08d54c2d0eb3))
(k 7 10 0x2c44b95f131561ad5e63bbc3f8b14392745c2c4af37579214558e9b0a5358bb2a67cbc52150852aa4976289088552a0c4e9e2196421acdabb98afc4d89faecab3689b528bb7b88326de2d7043aee2e24442923397b88710a36afde240d531ef0b0bb4b90eb19087b8bb58a5c21562878a899a765f89b244ef5b35d8eb3)))))))))
(br 71
(br 141
(br 107
(k 7 9 0x2529f1214e5eac315206d62aa4cd5087912254b243c9522a59ac57aaac7a8f52b325464aca334d4a5422a4ef12a92a7e77a8556bb20a2628ccbd3a27c9d296724bd058a8791cc52ce427492a84dabb25e1e4956192534a5e42294ab14a44a7d9abd)
(br 75
(br 102
(k 6 9 0x23a7da3eaf15e8fb0c4e63eab11f3a88cc7d225d88c9f2fb4188ca7353928bb15f39778554ae7da3eaf2ac4e6a67cace02bd)
(br 130
(k 5 9 0x789231f122c3106bd2ccbb14f7a9861252451234c857b010f52f69e54c9292144ace3ec9)
(k 7 11 0x77b244e5debd1562848508577abd923c4915ecf43bd5e284af618ef558ef5e9e4475520a98ea02c5558fb0a59ca031f61857c7c8f942c5122508af4e91b256483c987254057b210a98f956232466032115f390ab90a444895efb618f12748ca7280c849c849154693ee42915e88aa7290b0c90aad762a4ab15255c7d9295)))
(br 147
(br 72
(k 6 9 0xbb09f1f2ef5d95ec908957b0c30cef9192541539335123d495495f2bd17a15e78a260a286f94a8f966aac5e9552a5394a84fc7e0a13f193ecef2329cc7d9aa5)
(k 7 11 0x852753e27602bd034a153e4e9562755e54b24325529785d992a9829b41b5765e89f2ecc95489f30c4fa02bd13ec97885495e8923a232852a53ea5232f966d5c4e57a2bca92ac9c9f2bd3ca0a202890bb2f5de1e4a98fa7c2bd127c91f52ce59b45))
(br 59
(k 7 11 0x5359a82a7d5211279202f121e3be3a1b602a90da7cb3556c5122808911d52a3343ca5556c30a9828f523f6755c23f4d10b29abc04ab66acc8a8579e4919c89143c8a9669f66866c3c4d92266ce4e23e52a214ab2bc2ad1f66ace0227422603212144a8b380bc455894a7d124944fc05661de80ca5f2cdab89c9699089f66a242ac8ca7d9a4ac5427e0a15f532ac82a3280a7d9ab3055602b366be68ebd)
(br 51
(k 7 11 0x22a9e99b433ec55abc2a51522a7cb3686255f6f5046aae870315e27d7a2f4ab8a89caf42ad9b250f1336525484faf6729552c7c5e852c150a8187daf42955e5ed74315565ec0c36aee4218d0317a8fa7de23248292aa554824d5e8909abbd5e55be47d84aca5198f88caf4af77842c652992a959b57)
(k 7 10 0xe2246b6bd0a5578cd5ec943c49eb357b0120a668cd80bd42f6727885eabca52a49f82d0c30d4a5489d2a49133566272a517a52a44579528a8a959b245297a54a7e4a10533512af1925e869468a98299ab380c7c5d8f55989d14a854549ebc480b357afb))))))
(br 85
(br 102
(k 7 12 0x1ea5ea44248da488a14749f234c32904f9852a508bd48c6430c7b2ce067a97a1ec6d50894a726b5291a5917a47d421866f1ae7b27d2a4fc8f92681c8d1a7920243d1f1e487976821b45d0c2a58e88d5990f35d1d27d8aa9)
(k 7 14 0xf981cf414a7cc9d2a3d4af21e85af42f4f3039ece413f2ca6b0f2cca50a55161ec59e90b40d0f4e52a1eb0f1770382aa487c544884a9549147c3e51a4ac767a08db4d9d5735c5296664c7e0af11766b895245923d4bd4f88fc9c1b5421b455449dd860f2c3152b32ed1a2ecc90a96b875648951b577411768d9d861c7c619673943c4566ebb818579dc2a9229894b272cc8a8a952b5e1721))
(br 93
(br 94
(k 7 9 0x13ecd0694b9de3347bc553e3dc4fb3566850d2369de24f313e53e15c43a0a64cf566911ee25c26cd26d9087b9a4931e62a4d49f24d9aa12665661e90921334f70eaa1b482bcdc97242d7a98c3103accc4973be4e9d)
(br 79
(k 6 8 0x515331670f2627c9675712a30d3a94a0a932663c5210f242c54eaa110f455213a8b3263231153e53a54c2d0e48e0af5)
(k 7 11 0x98cdc8abbc5643a9a4da26c4d9b62a4dc4c67ed77893566a847b9ae4fc99a4e7bbe6e635c4f0f943c0c8d9891515c36a2a7cc9cd777a748a89fb5c7e35c35e434d24f1577a0aa907524e694a8f52bc938799bc0d012523e64e2433f6ba4d3a242d70d29e91b2928a8a93340de252519566427550b0c1ea750f53ab0c5095e7b15e879b81ec578d2979dc85de24443a142348543aa566c9)))
(br 94
(br 133
(k 6 9 0x3242d31f93a07210af0f9baa7cb34889f0515f9eea5428a52ccf714abf4ece45094a3c9394e8c913e692950b15)
(br 77
(k 6 10 0x2a27b97e61c3cd70695090f44c8443e326485914672851ae43c64c56d24644665e59326a22fc7cbde7220289326429d1032067cbde8a9c86f27c8289740ed26912f193264291)
(k 7 10 0x244cd2fca386d1f291939aec328e0b29d21672455ae4646750d22a522a819393351940cb499315a191518739123213263eaf0d75296649d1557cec6697e2b93547d861a46b8918f9274e51533686c3528669225759850e4e9114a852427b87bd0e4e9d0f7428f31510544b353e8b)))
(br 89
(k 7 9 0x216851e266a443b8bf1eaf785a74548f1828a92bd7e668a925215e76cd15257afe6e2bc43d0a9b15e4288554c2d0e43c9cc7c8a9529cbd4b5936273432a4f70313942c2deea511a21d0a4148748843a3552c9)
(br 87
(k 7 12 0x1b4f226df29d152c5127358448f7019db3421c31c7d9a1f33947431c3d7e3c5211062cb3499878a427543eb6bf3d8f1484cd27241afe7624e40e1ebf85a94a3878a2b4d484ee13a66924aaad26d2032128691938792fccd27b4714a4893a970cd5092141522773d92709114a7590c7c296720eebf8acde16c315228485936913a88726d0b4289b42c909ec3da1d3ac9)
(br 95
(k 7 14 0x35c858f18e91587921266f1455aec309b2162a66a7c33512314f6a919a5491f0d2972a42333935c31949596cea9c3d0a19e3e13a2824942953391412833942c3e066bad89c9ae2729f87a1427a74b3aa6819b4878f56b93e43e06a94d842a0c909364e9524553942b5e7610354e1f39232449f29d08599a420d7390d6d7b488587aa616a5)
(k 6 10 0xd710f35d36a512ec911f7b85a66691a1c34c153685a7c78889939ae123399e9194e4d711f938ce6b9ae422452a1aef1828671ec33869a1a2d9ac3))))))))
(br 107
(k 7 10 0x232bd2b22763231cbd9c91541592b111952875295056197a9b20a3d48c9d444b143cb1d525892527b010419fe2b1924a20e33395ea7c54a2a1e632829ea25d7a0df3b1fc9ca5d62bb0cd4b8cd1a50b2332f5e87f528b12a44ed629d1528c8839ca94de2728cceca1142c912544e3247cf59ca94f61e313334122cd8c9d5171136482da0e32bd23e78c153eb3)
(br 99
(k 7 15 0xf24e52a4f99240464c54648c327d2a52ce63e324a5186957d8c977abc0d6836494a2950113d80bbd2620afb4f8a0d0d193d4ef22b1f1419ea0b012867da3ec30929ea753c8fb22b1f82a7c2744e4691769a6b27a8295cf6c927223e9f82a9536a913945c80993057d93b404c977ac44a519233399e83fa460a136a911a494f69106fad9072f07b48c159220cc940562b3)
(br 75
(br 89
(k 6 9 0x637cc4c1a60305119978d27cb3411a911be7a18e261a478a460ac9078a460a1a4466ae41501a292409b1f3b8752fa459a9f13e404d2b1)
(br 88
(k 5 7 0x2031f2029cbec4f5458091f9c9c43ee72495f28c94580a748aa8a8f9dec9)
(k 7 12 0x10533420ca5050925de1263e9f668fb0774fa731f61818c8e6b0631d4d71f0f20eb3d35bbd92af04f54577a7e3e7d91f4e501272a50c577939405694663e7da7e9a27c4fa031f202fb4e84fc4c494d71f13d3593eef64af461861a845ea9f03131284c5aba7e262f49497a8bd3c7ace45092a9f7d8c913b4f1424aa7c7d8fa2f4d64ace45e93a508a14fb35debb)))
(br 79
(br 139
(k 5 7 0x954142f687011294e59a41602b317a4e5154a9013e515588f966bbc1f2953bd01579294c57afb)
(br 59
(k 7 10 0x22b1323f053147c98a224f96688982abcb11f28c8c6515473d4a29e357949623e5191f2246334d28e0f743232469e301abca59a2c60ab31132c8f219a80c15123c519414b120a8cb3566253133ed01091a6c653122a3cc95f2bd)
(k 7 11 0x752f62682a6cfb47c2f48e192bd0f294a0af547d362c4bb19aef0790bb290c92eece8fc1552314bd325e29bab99c2f63e4e5010a582d142960a1e2894aa45f633454b148a8917caecb1058da4cd2d8c948af5df27)))
(k 7 12 0x162bb14a508a1244a58f91313d44d053db2536405031056494af512981c4c5e89126d9252c7c4d9f61f301152c977d5cce324488da529371f0da127019fbec4194d49901324da48bbe4e0ae80b24b312a4f47c9633980bec989f21ecf92c6021f2bd0feb19c8b164bbe2e274859014e50f7c8b323292a62f94e936226f948af448b0ceeaf)))))))))))))
(br 107
(br 121
(br 82
(br 136
(br 102
(k 6 11 0x27c4b87f9ba720fe418f6bf949949c97a2b69bcc57e8112b3ee664ac9cbee7e0b72b9b9254ddee4ad370ea9f0ff395b84e66e7b27d7a4acf712b96aa58a8f1272733747891a728f17e7e2363eab)
(k 7 11 0x479a4990bd30d1e55c9c2d30d3dc55c7d869718658a0a9e84f9ef194784ed7f192258e3dc43946b705f1c5467bb0c24ac440a1abf1ee5894e4b57ec79ca141069f5891f27cef5184fac431672f71872126690afe1a1dea34855612596c8446c92cb5460fdeec526e9f93b7bafd1e10b96a1c43895a669fa1d7e6b29225a3aa7cbf9b88724c959adde892163bcd626e632165b9d90b27e6b92a3d8ea9))
(br 134
(k 7 12 0x9d042a3f197baa48f97a47c23552f551842c7d6217e2a58b1f13abd11a8ca15ef3912e1c6724a4da18494a5c2f53b39329590bd41a5c5f8619c6526d8284e97e932f44e8db1f8c844c7c8fc655321090d65196196e0db4d4957e2dc9bafc414f76196e273255fced0a1468281ae8aa91526d97b148c8494944cd2f4ed378ca14d244afd265153920ab709b92afe3ef1)
(br 130
(k 7 12 0x11f2b254d0b4c91b16e55c7e525251b292c742cb48d8bd17af7478bd30d5627c4a65a8fb0c0d69747956bd1267ab1d232110b4ca9212b3496e2257a8f2ae4223e96a42bf94b34292c791894b1d1b126147a493b4fedabf34c86562533b0a3afcd349928a324a28e925b0a3949c42f7495644b9253fc853f349254ecb18e21fc9790d4d3f3d8494f6a32153ebf11b4fade3ef1)
(br 133
(br 144
(k 6 11 0x1271865ea445faa45f84e532bf4991922441a657a9d11e06730ce52713c5baa4cd8faac284bd4f8a727e3f1b092aa65a27492aa526c7)
(k 7 11 0x4742659b310bf31d0a44863d7c66c7c4e98ebf4c8a910eab0890e29f54b1e932d10a23eb730cc72fe5a2fc7aa3ea923e49b363a45d4f47ca983593a54cb48563d6c6390aa986b17b1b8bda64b39054a7d6218f2f18a63a1c2158e4eac45a4a99b9254dd3a2a451e929289f9ba158ebf969390a9a72bf47a14a902dcb57e2a7395ea744e454d7526244a92628596b1def19))
(k 7 11 0xbfa48a18ebc42fde25e89d292f149c845897a17d8e27424e7ef131c94929789fd7e17f471ac328694c5e27f5bcb431d4d11e4ea0c4f853cd68563d241fc6b61bbe5a24c8d8bf63a167231e424bc5ba1c28ec32dce2418b714742b0e92a31474cc9325b4d3883f8da4b4934d4e4bb926711659ca5a5966685a4afde319)))))
(br 75
(br 134
(k 7 10 0xa2ac45ea445ea5e2f45668a8558a744f9863d59258aa427426e3ea961892aa57e4cca2a74915ebdc3d45f8e2755496224c145865fbd53a1531112534a3e49b255a27c92ac455a6e92ab45592556a449d5ec844fd865f8ad13f4bd5a930f6564929274556c7d92f1)
(br 136
(k 7 13 0xbd03dd15021263646d8eb117e5e8fb46d621194ad379da4ab163cb407a9d66ebf5096226e95a4b59568559f69ed152513e55bd57a1ea5592558af4db2125627c3ecf3374ad5a6182166ea15f85fd545fd144c8895592b4fc157afd11a234755f8f5494ad11b3ed2b909d58ea9093509521eaa11424ca7d7a51482a0424a8a82c6c9293f47e0aab1692d3453c89ba3f459c99562cd)
(br 130
(k 7 12 0x1fa23e42950c701a4d75b8f87149656f14cafc324d6499277a836c84fd04d4883ba64fa4843dbc52ac98faac3b90a1a4348c797a368fbf43d895a4e5e4c442d147d8fbc592ad18e1b64209b1f23e93a042663eab25692a028fc6d9ab10ad958ad9183cab4998f9021223cc851e4842248fa6642b11014c92141a7e363352d1254ae7e4943cab63f2108128a989e4898fbf556bd)
(br 128
(k 7 10 0x17a58c9c4d64278c8c2c67e2fc55b1e471d0f555992152f5618ef1a52d0ef27d9a855887a9226b254cd12a66a7c4299ab15ec6c1f6421525593b2107755a8d8623655c844fb357a28c6b4ec9b5f93913a46d0b4513a42cb44a93b210b2ce4ca2a6ab46c9b9291b42b35631f)
(k 6 9 0xc310ab1042ac65a90af43c65ebf1625ebbc5588f9e5862ac978e6ad649374944c84fcdc9daccc426e8fd652a23e732b29f92c857a10aad3244eb0c2152550afc4e8565de79aa89b93b2f92af632fd)))))
(br 68
(br 126
(br 91
(k 6 9 0x42c959392166f111e25592b39a7f1711642ce61173b78885a0b574fd571f09ec06de505010494acc69e29cab10a669e2a327e3e0a12fd6c8311a950cd39cdc9ec067f1b)
(k 7 11 0x9f91b779393c5058f9174458e0e72b13f9891177c6c77c5c4e4f21e29c97d471f62aac4ac99234938b92b8884fb363e1e31744488cc542bf04ec5d1147c3c99aef4142150588a173110a2635966c6d3e41482d1430a442561682cc556bd))
(br 120
(k 7 11 0x126bf0cd25662b717e2a4cd25485a484ed2a4f50ab78d89089f66adc28cb727eb6bf8fc04808bf95864aae460855bc063613e07da28cd90d6d32bf28a4885f3e98aab2824693eb78fc145f96e2a455b1526186a99d93d41455b14bf105adade3f0d)
(br 144
(br 102
(k 5 7 0xb12dc5e8a927d6e24d630109f8dc2c5e885a649f5b84fc6d6305)
(br 84
(k 5 8 0x44480cd48088fc345f89f5bc468a7520247e169513e12a35c7d3f27d6e47c97a7f0d44586f5)
(k 7 12 0x82ac4750c76196e20a553d556950ab11132a0a9fa283891e9f222ab7aaf44a89f1bd2d284c711f8591f82b25564047523655a556e27286882a032747a7c3d672414c22eb0593aad7a910ea4a8c37a8bd2c45e962651055b9cc0938297e7e77aae962c4bd22285a0ab70f588a164acaca9b434c60aab939b41278fc2d9224f1f2845061af56197e2029504fcdeb280bd57a9d)))
(br 150
(k 7 13 0x5596210b455f88b1629b6685596e54a54a310ab117a58b34122955e99aef8dc0466861aa43366e0929533636b718e4f52225552ab7ac2c5e91b5b8c927e77ade93af55614eb117a8f2031b429232f48dadc8dac59b0516e51863a8ca15f84fc6c1fe72b4cdc959374fe624dca79db1d620bf80a1495a6e77b155311)
(br 102
(k 5 7 0x5bc2c5b9390854fac420d3e3d546b78dc042de4e0a3a08a380ade3705)
(k 7 11 0x7a8f75e8bd42c346197f011411cc858684f956bd82a029120247d01868c72dcc31deb113e47c9f3bd631b88aa446e1618f2323e4297a0a354b0cbd146b77ac6e020c746bd4a084f97e7b963551eb14588e64784f94eb11626196ea38d8a928a14e4f97e62b163a16222a49d2f430cbd4e88d54bd454b1428d865b89f5e831cbe9f29d628513a5e8c32f4b1428b128ca962bde1b39))))))
(br 145
(br 136
(k 6 10 0x508995696224c8f27d7a790a7638bf2f427d452485193ea2924beb19ca1414e49bbc9f23d8e5faa41cc6d5093221c9f23d5210a4ca7d7a2ad1f0f25197c428f73da7d6226490a84a928d7ecd)
(br 134
(k 6 9 0xc917a64a749d9eaa90bf4e893275625684fd564653e9123264a757a3d5532109354824c4fa154f191264faa58a11ea915256a4c1e54e4f55611b4551c7d92f1)
(k 7 12 0xf10cd4998ea92922429d2565a242969f4f5648f12a58a11f4aa8c9c9e4a966aac2664226d52bf1221ed9a2368519a912324ca753ebd092a74859c88ea74c746e5a2a642314a326c9f66ac41ed925e864aac64a360a89ee92b163a165a15a1f4935897a790936495a27cab5ea46422f43c9325eaaca4a3626556b166834a8c911321e58a0918f9ed92ab049a8c8564ab5e305)))
(br 152
(br 54
(br 88
(k 6 11 0x495451258582dcbf85a2f3729f1b0d232492c742cb42750d92a0a132734ac842acf22172541532cd)
(br 91
(k 6 10 0x435468d24a4195653a443f4f1929ea42a843b8ab19a829cc66a3e922fc7aa3e6e24f0544447c2e4a49cf123678a154e99049a65e22653f47dfa3c60a07f8fc6c93a3c9391f66aae1695)
(k 7 11 0x254c323445e4a4aa648b9fa24e16a10f5908fd5f9253d59abd0699692f18f0b7e8abc35e23c5922747ea54858f58691b7ed2c7313731e1688c9c50bc43c4d28561a9c4e89544464c165a25449d2a49e0ac92f64231477d2c737e91f4343263f05788792223cb159aab)))
(br 61
(br 120
(k 5 7 0x7931c8d88ca165ec321ac901e58b058faac45d2a2144ac5d42bf)
(br 126
(k 6 11 0x4748fd2446c9327cd23c94b1cd32c513e44532c71de859391324e4f2c58faac47d1b4d877a3e795588ccbd1b079558998dc7c46e9e97a6f0b4faf48594608585cdd42bf)
(k 7 12 0x1255e90a7a90da2a74a2bdc27d7a13e8558885ac5ef391055e858c2d3a0a19b98ebf0bf0a120e229f9b8aba7e3645c4dd7f0b63ac50b2d0a12657a47ca4c14a5c94955684caf5220f597c3497a3f0b4ec8444636484a35f890a36995e90b3dc82c843bd36445464fc6d62cd)))
(br 66
(k 7 11 0x61a9c4aadca2a1a92885b165ab10bd4f94e590a72c66e2c58e8d888cdcc713f1b7e861a9cb7789a486846d629f2dd9a2dcbd22257d253161ab19c85bc346191f5bc15e24dd1f4445653f1b7e9e4969fa3bc85cde662f4b141858a9c4dd1b4f9632d09f8d87b97e9f9bbf58a13ec530cb72fde31923231e163c60ac9)
(br 78
(k 6 9 0x49ac4bd17a5fc642f632fd23e2858624d620f29f5e9395f897a4ebd47919242c956c2c15af12fd265e9eb0d)
(br 102
(k 5 8 0x28411e794faf42169f488794aadc469424a92220a8584ac7dfabd1fac53caac27cf2b1)
(k 7 10 0xa120a42d0547ab45e96e31d1b4f9569517a0c2c55091a1a52a156c513e47d564e56e95296398a5a7eb2ad08f2555647d0b4faf4f2fd049e175f648969fa42e72955b84164e39add5a1cc3991e9f07985a0aab5e8939fa24e72a72b58a9119224c1e5568d12f8ca858a23e7eaac24d46bf0797e8648f31f82add2a46449c34325260f2b70f2c98fc155af1))))))
(br 61
(br 159
(br 141
(k 6 9 0x399e2ad18a3356219a20cf35919a80a229912280a23395ea7c3ca523f485649254849298a4052542ce444672cd58a8c123395e9591e30528a48c04266b2fd8f8a29e446b3622ab)
(k 7 12 0x1631118e669e209d5895b213c61b2f0adb0cc910d2029dadac54625a489e35b13a28a8527491486b6bd4f87ea844b4f142a7ca35f9050959cc843153eae9599cbf405faca749164bc5571f15a5e8b10654faf60286866c44a10b23caf51f55890ac4bd16223546292f150afdf717))
(br 88
(k 6 9 0x951e44359219632196729d236464092c551c6e7218e69236639119b8fa27ca334c665a8525a28c88a729f8da42cd)
(k 7 11 0x45c9092f465377e8fb45de2a10bf9688f9ce4217e737e99a24418a919c9244883fcb51b4299a691fa516422224108234a0e36794faf44f8f519abd4150da7879275de142c5122668f2bd8b8909e53933466d3e164b439bf40f295246bb210fd484a34e923398faac3253a7b8c90d29111f39a96799089b8f264c35e2ad)))
(br 85
(k 6 9 0x56492c5d1d11d49a5a5e9212c446b34589925f8fc0424e568d84891a4a97c46932778fc147ea4218aa12648d132b16687508f66c944391ec554c449091f23d5218a64c7de30d)
(k 7 11 0x1112fcaca9233652619294150148532a308e847bc61a3de22936397e0f54450f0d61aa42032d4857e48488b1d262371118e2a4cd8dc0490c3546b10998d84ae427891b46a64908998dac60a2c490a84398cd0fd95a367347a6439a3646c95d951ea9888b124247c9378aa61ab7))))))))
(br 126
(br 133
(br 124
(br 146
(k 7 11 0x262850a143932b72f44c942bf1665b8b327d315e895579cc2bd2a4c54228451d2a5fabea62fcb713ebd0999c939278bf31abe6e8f023d32af2a8a5af435accaf11aa9aed222ccbf11ec312d5d97e9915e4f97e52e9e9ba5ebd98a742bcd6565319baac154478af42cc53a272a5cc532c7)
(k 6 12 0x2da5397e244cd25e7b99a85598735bcdc4a8bd4f96d2454253a3c2f5ee2f65e1f57e9d0c52ee7a66aac4bd7a62cc499a5e4be6a9895631452d8b310855996e5f95f350b72fd4227d5e5ec566f13))
(br 89
(br 76
(k 7 10 0x4e8e6bd24aaf24295a2652c2765f69989112225fc7c5f91b4465f31aa8c71ee63ce49798e7bcc64a652221dc89a02af9a969929d431e3e2aca58e6c7a495331e630524a1ce623d898cbcde4c49da9931274279ee4397f491314091132cbe6e06f1ae632f8d88747d012b32510e5fcc58e85)
(k 6 11 0x569170874295e5ecdcab489172acb692298af53b3913a244cd22a2dd0b315089f2748511b4fb3442a0a915ea242153e4687549515215422ac1ad0aaf0ab9cddd22c9))
(br 138
(k 7 11 0x1254dc9d8bf2ad424e897c6c2ac9d27ecf375ecc49585092ab713ebd9b84fab58e2f49587398aac4f839d2d6e2757f373cd245583baac52d56794a8f7254559e55a30cab0595da4c3cabc1e662bd4ece45789f5f8ab0fa98a856e13ecd15e23d3e55cc57a8907d8f79ba3c93568f74854215e14c7ba495489c753ac9)
(br 152
(br 68
(k 6 9 0xf69509da652a26e8da659aaf13221542bf0cd9a8a12369942a0a1331b09bd755eab4aadca597e27d9a9a90a2ad2a2ae0abd11e2f53e2f55e227370639ccaf3dc7d56c5)
(br 61
(k 7 9 0xbb315424155a1cc8f5e9a427d5e18b1f558a127c8faad6e2a6af13749a7d7a2857e7905797b4f47e4a1567962ce44bd1f6392d5e862c7d5623d4f2372f5d88999433542854155e0af27ccb3731d7e99)
(k 7 10 0x1ee0c52f50e854f9a42f5424e956067558912356f1f39821693372365bd6f1f4f863b0dee7912a4890216e33c7cf24ed370ab3396f1f92891204559e58b3905ba5423cc74aa9ca1348c51565bd2c558ab5bb34f216e5d98e23cc75fa54558736391e31def252a62aca763c15326d)))
(br 68
(k 7 12 0x4aa644e92aab13e1cd56c51325093abf15e4e522bd296256721949a9d505399110f27323d1b42adc09f5e832c5d5f399b88fadcaf8db344e91e538bd236668d6991326f06395485335323357a7b18e9357939444959cc4de5a9096f95a3c80c6d6e23c89abd370b795c3c8d83098a639f559244f61167d564915bc7d575b)
(k 6 9 0x8fa544f956c50bd4f9426909ca7d7a11e952856e4452118b3957848c7d56790ca4299a55850cdcc75f897c4d762424066a750bf414fa359054b4ee850bf80a6e899955e99))))))
(br 137
(br 85
(br 68
(k 7 10 0x774451f0972aa641dd3a7b0579966a26a8fa8e2a1ecea0e6788c27b3eb24a292222a9d185113daf427cbda58579ecde28c8b97a50917579ec579464ba629f8fb145e877284bd1425e97e7e4152d2bb354561e1425e92a7b2363e4dc3ec544abc44c9cd5eb7)
(br 124
(k 6 11 0x12212325abbbc495352f4af4e86d1e43298b1d22a7d5085531532297254d5236521e2232b12a62cc49fc942dd4257cd6be15f372969fc962e731463145ea227128ebe28ca70a651cce2e9f)
(br 100
(k 6 10 0x91a5d951d13e13b4b77a3e1cc47e8e9dd2c4ee3ef19f9ec87a3e47c9a98522b308fa2d5a5088b1dc3ba8c508ee7b4ec547795e4ec488fb478f91d51ce61dc7115e5ed1c568e23ec7d3e97)
(k 7 10 0x13f4544e91a316b25d11a8a8bd4b8628958bc7cf67313f47c8fa5d8625c7b5ea7c25c915e84fcf6c5508a3a84bd0753154251d7a9f14225c915ebbe9612ead057d1e2a9d15e9137c646691f4685bcfe3a0eb3515ebb22213ea31ce3ec53d8bb23ec5082ad2afc7d8a9f4b86f43c9f0aa3c4ba2971d45ce64fc7d6699))))
(br 97
(k 7 13 0x43ad279142f914ec90c921e9f976835088fa7e6d4554e10f1fe768f9e44bd3f42c64c95185ecbd2e454974fc6c3262a5d89d9767b5085262a1749dbdc43a7e62794641473b3d93ec921e779454c54ef94287dab27913f1924a428f6f95ea7410aa727d220793e54e854e897a7e8522a9f5689712e3dafc2fe8e9dcfc1d453a1c3a90b4d8c8c5216932f0875f8b79fbe542f1)
(br 91
(br 120
(k 7 11 0x29c9f23e538854f87557a44a2859c7cca4c48fa360a224ea0969dcfcb3262890d6f942a644c8af2153ead27e4bc8acee924f9151ec9f3c92f47d3f4c8aba14af7c89ea634745ca4cbc82d043d91b3b44a548ea3e9789596842834d1cea7b5f851cf73f5345dbe62ea1)
(br 141
(k 7 10 0x2830f0509333f132af3988297a1227d564ea7b4f827c443bc7c4287b3ea029f0f62f473a0abd134722a878b38f87b9f87b2354144cec5191541959324f62849524459a648e1422cd2224d044ccc4ba454b30ea7b4f8852bc42a84bd10a4909942c44264ceaccc5132f)
(k 7 12 0x8b9f88b8fd7ca5a7f170a13d895a85124c4894c99210a992f4af10a5da56a17cd1c5ea762f4c22763e57a8b1ee9612c27e62fb1662249f9885ea7ca77ca2c4c5424a9ed0a224910f6956689da544ecf6a18a919265761fca728e8f94e8b1222455a0ff475ad427b2ece737)))
(br 79
(br 61
(k 7 10 0xa29f76f9ba969f9fc3c57e5e8f15bd671f2225e888af4aeab31b8fcbc4c937309e2428994159213d78b14cd1055358a2259b1b57832cdc3146112e399d542f15f93107a3c87ca62c5508cb3704c9de96465317da7490880ac2fb64ab21d63288c6d7b47)
(k 7 12 0x2b4bd318b31515150a51be4b78bf78cbcb62b4bd17e3f13a78a8c2cd0b2f25cac25c50a2ac95684ccdc4bd42f12757e0bfb594c8f93b2f5ea2c4bd5e0a3a38a197bc57e12e4c513370892988925e5e9d5ebec19297568635791915a1e5329715925a257a12e64ab4a692e44abc82932b32621e459a145450a838c897acaf65f1b))
(br 139
(k 7 10 0xa35f95e891370eea6bc55e0fb57946f15f93d26f115d8bb073535324eabd7a7b0f1538a35f84297a7b5789d0af3993a78a6576f907b508f94bc8c9f27b4e840a14730a346bc5921f23da143d9cc5f95ebb13b8f95e2347b42bc532b3)
(k 7 13 0x2f42647cc3d3abb10a1ee6e78acc599762cd7a29c42916b3132bb9b8bd4e8bf2ede2165428ea3e912af09fa849fabde2bf0adc6c9d42acc7889d3c6cabb0a11028da156627a7dcdc44c6c9d9467da744f67ef157b247d857a1497184fb2ee6e112af8d8fb4eaf4f72f))))))
(br 125
(br 138
(k 7 10 0x2bc26c691494d89d579ee2ebd15e1ec3355e8f5e8bf334569a43357a5f9ec5f9931d8ba4c3255e22ea15f88d9a54526f310891e68b175ea7c4f95a46c9d9498bbc43f93e1947d90cdd4246c45e92224579a676f14aadc9d85190a5e9212bea3afd43491425ebbc63a56562f636c3)
(br 152
(k 6 10 0x56d4cc70995e95a15a5e932264bd43cbe8a27f493bc2268b2f82c444e89d418bd778bd2b4c782c642bd7a4f85085790a894c84a906895ecbd6e17696a544aaf5871b)
(br 75
(k 7 10 0xbf14f8da221d48146c9d8caf42332f5ea1c3355e5e85e8bd2bd031115e4753a2fc9db15e31997a4c31e22579334bd7e1459bc45191594a95999c6d7a9f0a188a3a08578a845097a42a763212a3caf636c3)
(br 68
(k 7 10 0x10f10a126f151c5c13b1710b11122564f242c6d3ebd042c6d3e4dc8da1ec92369088588af421622932229f97897dbcc92024aa645f99a20b6f3357a7b1463c4fe9f0e64fd394859a78a4e2eaf22226f1143d1e78866cdc9519a42c049794225a88cbd0f519354bd5357d6e36b7)
(k 7 11 0x19b171114650b2f57a4c51b0c2de222049d3c63230c9f25eaf0af4892a53d42b78d83a90a3bd9a99132bf2dc27cf24e8bf428e62bd9a33473b7af62e21e8ca2ea12325f84ec5d1b4faf49088897a9f8d84e58a5ea7e2e41497a0aef8cab42f428d05336de9910a9c9e266a4e2e4e4669e23c50b492775b97abe7e7b)))))
(br 123
(br 97
(k 6 9 0x526971f2628a852677150ad29e77118f8bd8ca049893b8f9392829dc544ee5af987875214bd8ca7447e961f2859d92f03dc16971f11198828ce469116c98aced5ac7)
(br 79
(k 6 10 0x215671915a22c855e967111665ec544dc7ca98a2af49b88ccc598ad2ce6254c1ed8a408bd4e98f2f8c85ecbe2b4b2629085e9672f26259d4e322f45ecbe2b2b)
(k 7 11 0x8fa22c723223e22bb10209e8563acc5192e10b3731d66c911e5093a455192228ca849d5d8a293aef4d82fa049d59af4409115d84c9194554288cdcc75987b26c222659bacc8aa329d5e888be487aec4553abd9da1c4ba2a454ad5e87cc444c55a0bf4d4c4f94ec64568f94ec557631c5e98f1f15a5ec445e8c956c567693)))
(br 119
(br 85
(br 141
(k 6 8 0x1310bb3b1315ed641767719039b14bb3d84fb152e99222578a0ab2959d9595e851c45310f34162a243ca42c9)
(br 149
(k 6 10 0x224f91f271132988798a9f23f10504d44a2b438f8ad09782a66225e94c88862c4642444930f2bd82a3c88a3e8c9f212e7926488a258e22287a2488be58aa3)
(k 7 11 0x3c9929c9ec4a851b162282a244489cb0cf3150a344a2a0c277515313d8989ec98d4e0b4b1124b939a181130527d74972433952cf73b23a9c91f448792262a12b2d7c814c7b8fa24f99dc3c52e865194b3144a932bb3d8bd12a5157b438a85d9ec5dd0c2f4d65dd2df317)))
(br 97
(k 6 9 0x10588a33313e420a934455a4bc4ea8d422757b15042a9ca33689dab4f617a569e4c71191455a5e9469d8ac7c539464ecf6257058a8a1276a728df30f)
(k 7 10 0xc912f9da5c8bbe427d2e63882a5d92ad11b3d9f26487b0851f2cd9dc5d260f71714d669158bc6d3eaf0af2745793af98b8f922a5693b2f099a189d8a895335f31749aec47d261ec4093a9b22abb06b47d2e5dc6e5e0cd275764d55e7b15e224694d905142cd49c54578bb4ebe62e26c0ca4e9fcf62627b8fd2c44662445f223e2b2b1174a8854c5150f2979791966c6d3ebd)))
(br 124
(k 7 10 0x5da644eaf45dc5cc30cd9baac619375b95933557330cd4c88f274cd5e90e10e51b24bb4095661cec599766497a2f45ec5c599773b4392f3345094e7325e4dca1256a68f5b8a717ea1102a317a5f9469d6188aa72a312239a72255773d1325eb35572b)
(br 138
(k 7 10 0x15a5095f2f11e4e89b1a47b8b8bb0f6cd2754597af42566e4bc97cac9bced1eb725e2925ea766609582d25199d9054bc1e4c94294234a8d1195b0c0774eb2489518a4cec1e48930e932b8289ca559aab)
(br 89
(k 6 10 0x8131c5d821532bb26e81132c743cbc46cbb4c84eaf48d12f41576993792b11d4098f3b4393b46c5093abb0872fd76993dc5c978995f99a3992f414a3122cd8dadc47d22438266a6738288ca459aab)
(k 7 11 0x5f95e5ecbc80a72a0851b162282aaca4939a993b46e024e482d045394655c4656b713746d6e6195630c88a32b723aabae84ca924ed1b8cadc88a3a47d3247632ab6692b4ec9d937959018dadc4eeb247e0256672ab44864a5eaf2fc51b0c25636b729223eab80a335d11d55a773909ba655e5b892d6c6b55b34f73f)))))))))
(br 91
(br 135
(br 138
(k 7 11 0xa144c8bcac22497a2d4a1fc875088bce52a216a9216a139cdc0a544c4656272a5254a17c852a25397dca48f97a7aa76928f597c342a54a5087d294ad4585969305504f91ea51ce482c4512475413e5250f535ce52aab0a1beebe4e5119da1612b85a1461a8458616a95f87da941adf6a9669118291913785a86f54347a93988cae5e8f)
(br 124
(k 7 12 0x997da6f2d978a32941f8de619569512aaf14a4aaf4a99462f65ef59ca4497858d0c8889997cdc42d0e97a3e5a2c52f01ae5685a667a4ad627314e52a3c95a2f0d9ca142730b4397a10b9b9ea993992b9483d6a6bb0634c8bd0c635a66a6fb05b5294e444d72b4792d2f496bd44c94b1112a958a9c9d2b7ace556cd)
(br 89
(br 102
(k 6 10 0x48ca448888c2d52730f5215532943da8d12468a311a771ed0b2a685a9d231b03d4d6a94681fc7cbd3d522ab)
(k 7 10 0x294509327323655a423d4496430b2170539843c2c9091b5191b97bd672910a9a167310144a326492f54c2e96235c2d331b968859cc4c899588f55184cbd65f1b436728510a486164852f7a91b4ec23672f5868a9c6ca9bd411b1b9e9252156290c2ce62bb0b2175923e296172144c8590e448a4a4a80cf513469ad56a9))
(br 82
(br 102
(k 5 6 0x2249f88995ca445e728d81ae729555c2c88a72121a9a0e360d656cc7532228ccad1efb)
(k 7 10 0x1291a5112169910d45c9c1c652232719084a4ad45c7c7da1641529ad9be4e2bc2f50f0b24285a821331b97bd6729108911359464226b2a4a328f9686b28c42e7a4bdea4910b1ad0e1ac635fa3c4bdeb0d9ca143591742c35bd50615e8920c7a9ae1a4ec276a341c6d0b2b89cbec8915c4acb645c2c45a56214afa991b54dea859ad1e057c94d73d24a950e24a95f2112a2267a15e422233d2a73935bd556a9))
(br 159
(k 7 14 0x25440529466ba465295d8953d6729125a254f59ca14488f54ab348883a97a4295c6945891334f635891558912a4266728515242d143cb363625a85236cd82854a2c86cec9ba1b2b2221594cb34a9908bd266731b7aa2423cab4a65a12a4caee424944951e55d24525254cc8529669254752f1125092f4ed524bc97c6d33211325084be0a46a659a1131b54c45ea6d)
(k 7 11 0x8da5442953a2c442552254ca454c344a88588c2c2362ae7295488a29d455a555228c8da559a2164363f3926ea2845a64a31aea72d145a9c6d0b01139444458e7219b835cb4a0a232155823553398684a99b39147112422f6732f8dbd43d455af64246d0a3d4771432b93b516eabd2152218c774ad9b05))))))
(br 125
(br 120
(br 138
(k 6 10 0x51c4a94a56ca4525175f1674a94a28e8b4d5674292156cec5197615aa11f244a947ca54fe15aaf2fd27170d2428795681acfe519a4af0d28552d348b822546a507194a565b1b)
(br 82
(k 7 11 0x5f87b20ca12165e630fe97a2c4295e253473fa7c20ea631916184751fd3e15359e7621e5f6504593f2759e8e27c46ed257149ab9ae5f4d42c642246b9785197e699d93b57c34518a32fc6fa38a32144492aaf35822663454845964227e5b4d25b1b0891f2955789f21af942ce4ff17)
(k 7 10 0x214af25a9094594a5f13091978a99dc3415e992268ca84ea1e49156877122ad284899018ba1a8942d3445c4ccd51a5155a4650d21a5fc5d0a46d2f06b2869393842a4c7f5fc5d2b3109389997a163228497a542af314cc4fc9e9a2f64fa1b4597a162612220d324b5428525e1546b9683fa4c851265d8fe16cd6af9ca562ef9)))
(br 141
(br 138
(k 6 9 0x112a5162a11297aa543fd3c4d5394a6ce284892562eaf26621457906890949865a7aa55460f747223173fa7ca799a8f)
(br 82
(k 6 11 0x8291307194c151996897a2e6190a72910f5224994665a28e97a8c24ac499049588d7179ca1445c832f8f53795e15f334f8ab95e6b47aa42225ea0e5e2255e464894e51ecd)
(k 7 15 0x1424a9e43aa729125a28c913d6728512acd0953c8a0c9c7ace5222032d202889eb394287aa8c2564280abd9a2a40929ca14cd244a94187aa224f51cbc54a3c4295212b2d3d47b48885444f551a7c1aed63d86ba9abeb68926ea789099a96a562e2545e9ea5da449ca144a8834cb365f31)))
(br 134
(k 6 10 0x4bca6be4a90f93d522224f942835a154b3915a3685eb242f4af97c14f5488f5548a6a72911ea578f59c93711e5188aa54b2114a126b12b4f23e50a15a529528bcec54bd67315)
(br 71
(k 7 10 0xca4294b190a5548a12a4a5428a53e65e2a4cd9bc444e6162a6332710b24e66c1493a0b0144893c16624bd114e448c9c88a16444d6a912f82a22cd52c84529331b5524aa0a0ee34a56a9668529214e6924acac9c8a9484cdb0cce9e243290851e68b4d9389f4e4afc4422d4a54b366f15)
(k 7 12 0x9cc2d1d2224c62e8991744d220fea5112af66cb445e62106af19a45e727f52c844c4cd1f29c9f4ad29a9c9ea951124444abd672a5222a13f824d922567244c5d5e44458ce464a14a6a7229ab1889e53f150938bb97c4c9394a7cc5e5a5483692f244ca8913e1fcda4bd114e4c249caea5908a1116ad146438fe45a944f95a3d6729512a53d4a225426d2a62b29)))))
(br 133
(br 141
(br 138
(k 6 9 0x3c9629f13e8523c1e4af98a5458a5e4493b4a8bd5ec954151e6d28e1124fac47aa566e276b1414988c97aa569e7f0af27d626689dc665e4669f33)
(br 89
(k 6 9 0x4f9321b4e62849f25e9924820ac497cce728527247d259084fa5e8fcb60a9124212536ac444923218f8469ac8397aa44cd0a4689f4488d548558ef1f11939a7d22cd)
(br 82
(k 6 8 0x4649916245c45c92b19ca148c959485394aa44418429be9e8f889578912547b15e834fb341bc8babd064f8579ac7aa551ea9)
(k 7 10 0xaca849514247d2a7912a50a72853349c8cd3ba444065a2a43fa14f512a919c882d3d0d0ee4f92b1f9084f8953d55301668f53346d20a2f672156953350580a442f4af808778fc86b6891ea494f5255222c48ba4e8f91f48a565a49497a9eada5642234890f244a541dc7336a648b9564c87b4fa459b31))))
(br 138
(br 134
(k 5 8 0xf94e49ba674112f99c645eda42bcf9529b49d95a2acad08552e629f5e9e43e94a4cd219d9eaa9)
(k 7 12 0x266b4afd2141499a824ced282d3cb4905308da3d5532f15e215425284fa0c8babd6215eb127ce60faa92f4a51675364e95478bf0a52a4c288a3c1454244562528e622c44d9d1f693691949429b495899a4b1f20e643ac672611f22c43ea84a58c8bd45e72254a52849d8e6b192da44494a66843d554d1cd63113f94d4e52d44428442a94a95fa3e673724a828cd1e47aaa5390a947c969e29e9545d5eab))
(br 144
(br 134
(k 5 6 0x3c8c94889154c945691236844c9d230524e368711ac289a441abd52a5)
(k 7 11 0x12d92cc42bd52a502a54b254c6d22f4af55e0b6111252a6293837d3437c94496d282d869e12b3114d898451946d256628924a4e5618b919496a6a55794d282a6d6ca6a734b1124aabc4485ea2d4a2456757132254da3c99a54a225a53149cb4b34a992d4c66952244a9a585499a1d522b3152a5ab83ea442aa0a892948b8ee9557d863eab))
(br 150
(br 85
(k 5 6 0x9390e82a44529222643ba559aaf0d64a85b669050de3da545285759b35231f)
(k 7 12 0x2ccf90f950932589f48c932448995987f27df359087265f2f51254e52a495624e4995fcc44f95e2bc921ec29a9f42be4a52d84fac49ca247ca54889172f672a53fb344e4693e52a2cca522e9f668454bd0e4bd32910992a491a690e03e9fd25aca62855889913e5b1314f962469124c9fc2653e91669cc2fd7a24492afe4e14b25978528a52a49e87048d666214d93a15f29503496d4a54afe6e8f))
(k 6 9 0x22255a1aa513321b695285e94b0d0f9294b6295313e667374282f66e1bd56950f32f48ce488827cf248d3662244bd9c888a6539272a509557be556cd)))))
(br 120
(br 124
(k 6 10 0x13e92a54496be2967e1ac7b978979eeae8513f1229f2fe8e2b94755cfe5594d24aa6cfd2f5da841ad0a1fc832254a52cab2ed2aaf)
(br 134
(k 6 9 0x2b42367ea914a6912228c92aa51a234915684fd3bb0ab26952c7c1eca5488a544abc978f24bd4d55d1247d1729a359172f08915e82acced5285)
(k 7 12 0x8d29a750d69da3646d123da1423f29506361ee7e9508d9fca3448a54a8a546859ca4c948845cbc8d4c836946224fe9506d9887366a644fa7e1927b8fa44ee1312452a1163d9354a8913e48b249793b8b84b0ae46cee7e9942895192912643595627e8ba9aa53da255f05)))
(br 124
(k 6 9 0x57aac5e95ebb2222be522bd56cd03694d3fcdd292ad42254949ecbb2ad5e284515427314b0d2ad7b15)
(br 128
(k 7 10 0x254852365891a4a52acd0af47e369692d46e7e912b6194b59ce5a21a30c7b94d6d3b908a915e9155833521a3abc214955499aadc7c90a8282841aa4cd9dcfe36890ea2d673122ab968a933428c9166c148fa1636b3)
(k 7 13 0x10d112598f67307b57aac9f9298f8852f4a6abe5f1b0a1a24a52ce52265562948d25e8fa4448ca43894a9922636cd1175ad3b4bccd24532648598852451264cbe3615e915581fd121c53ea52cc1ecbb97a46532d29a97895224bd2bc28d131f5588f97a57a24c913f198d8af49c57cbe5315)))))))
(br 136
(br 102
(br 85
(k 7 11 0x314518578af9fac491a7d330511a0f3454cbe41624b51550cdd3e495314852d0f69f0da8da431f14a3e8eeaf4cc2c2bc794d8b12ed1a3e4958f9adac458a3546234a941450953152943d672948f231446bd553230af52be51e4947b24a3da161f5532350b1edeb232946283cce4a1c8d2b7abe5330f)
(br 71
(k 7 11 0x3e4a50a54d9762ecf72f0bf2bcbb29dea5297b230bd2ed0e0ba9ccbd26fb2762469f548932a426c7b91a9491a7d7e48d3b0931ee5e91a65762468aa4c24a6d1248a9e65e2ee467b07b9ba4aa51163da7d7af7)
(br 141
(k 6 10 0x2642955942933170b1518fb978b1202a32ec5891a5094ab38786b26c80a0ab11f6a522699579ec4291a0da52a9caf4cc2c5143d94747828a697a85266169f)
(br 148
(k 5 9 0x9f13e4ed23878bf2edee99049294528612269d92542bd0611254252acc2873f454f550aedee7b)
(br 64
(k 7 10 0x27c4993f0b0f227ca59c89bac5f2f70b31f29b52c3c15f377d90b12e2957e4fc8c415625ecbdee2961e7b1ea9c88bafc45c8787ac5f2a304fcde162941ed4252afcbb7b8519f23d4f60fe8742d3752afcbb07b9babe1e99)
(br 57
(k 7 10 0x4fce41574fc2d667ccb50f13e1f6859fe5a9090b87a6427d7a4548745c7aaf54213f0b13e8722abd21f175889f050a14c53fcb52115f0f4c9ec43cf2137237c82fc415629f7ba1f2316250c5cf603dabe2efb0a714e9faec9f91bdc26ca791c3d3345)
(k 6 8 0xf742d668704bbecf758a4c7b8b31620973359a1c9caf6169f09f5e8af2f54215e5912e6917ef95287f142af1217d9ee970bd7b83fcb51585a7d627b)))))))
(br 84
(br 71
(k 7 11 0xa524631d4a871ea8a93d4858aab0ab628a343d1b484c72edeaef0c75293e49bec26cbb4c89b4ec9db1cbb4388aaed2618e99a469b3ed3ef71267a8ab628934942acfa8eb146297ef59189f2ae2a21cf70a0c3c36da64a86c84494937b892a6e5b0b6934389298c43e925a64a8735b1c31e7692a1e2428795d0649d374ecb643c49ed32535afd4b0b)
(br 81
(k 7 10 0xc53d4112c352bdc80877d349945d3e3d4fb61c6c242a545c4993b61cfdf627c8fa5e1f6879fb0c47cbf4fd873b7bc344ad3b4388761895b0dde1df230855290ec31064dcedee038a947bcfe768711252a2e9f21e779499fb0df6c710f7a94a1dea56387d10e44c3c368fa1c46d7abbd8aab)
(br 86
(k 5 7 0x25c1ce16b312e9f22a316427ba4c4f9363dd26252f78ab0c4b89b61921454fb3dd3ec7)
(br 76
(k 7 10 0x62c8cb31eea51216290f4fcda27d2e11b0f45d0b599cc3d64626ca725c39a7d8a45cf509290a1e578a53d65f0b59c6c25d8a23f0b08d359630f59aac2acee2167706d85a9c1a49f7ba6e460eafb4b842c2d661367d87185a1d4ac7)
(k 7 9 0x25a8a96c619b461c3c87a267dd14536162fd392cc52966ab9246d7bc345889b6194d3142fa2eb14fc6c4ec9b091bbd36876188ac2c858ef9dbdd2622b0b3ed1b1f68b8f73aa253e3dc7dafc35a4c7b97e9b10b358388ea494d70b598a08f797c3cef4da1d4ac7)))))
(br 138
(br 86
(k 6 10 0x13720ac70ef32ce4518fb3be0a17a7b24c7da7cc37bca413b63c14d28512e1df055583ecef3d8ab85a3c3d9569726e8d8fba2a7d7a4bc4866efb14577a93051234ee9222c9f9bbdd8679)
(br 94
(k 7 11 0x3bd2f112af0f544c84949435253b55c3c7aad6949299da168d9fc294a1948ab7c9b44f8454c441bd542285567901edeea5286522bd12284f77c89312f779f6989697aa84a2a369f2163be0aab3ca3c11e791ee14af747be64a26c9f46c7c9121e53e57a3cfa85)
(br 82
(br 66
(k 6 10 0x1f6bf1ee58885ce57f3720a0a498e1f3910b9ba257e8f1871b044c2d7e2ba3ecef5197e7bbd6824dd434c52596a0ac7)
(k 7 11 0x20ac314648e0ac71ee12f3dbdd6628c4dcb5bbcf6f761ca43ecef519ee4bca3087919ee8f63be416337859ee3dc94956ef6190b1f7295f8a3aba65293051ee3dd054d9393e57e2fd1355639050a19094982b0c7b9f62727ccdc31cff4985afd1e30cab0f722efb3d8fb4f8f75989fbec7abbd872946c3bd25a3877da6861f6711f3251f2efaa8f53bc45eaafb25691a7705a4b1d4661))
(k 7 11 0x30c3eafc2ac3dcfba291ebf3a9e447a5e7b8a3559866d1695257e5a54961a1446c77aad461df3708bcddf677a243c8799b90563d243ecf73be62043a2f37329244ddf679b6ce43be8a494fb63be50ab1))))
(br 144
(br 60
(k 7 11 0x3991e750f555aecc30ef575275792e1ee7d98e975f83bd56f511e23cab4b9773d9d576990bb82ac447942123ad9ed3e2849f7d8979288921a7da3c4ba660a11e9f2ac2ec97bb89bddd1f3da843d93e997aaf451477c151e0ea17a75398659c8755dd141de8f5dc14f61d505276829325e9ec9f2ad2ead)
(k 6 9 0x348c5126558ef61bd652a107b9ec7d9eec34b8c32c859a8c86a0a8f34a941de85aad8a216af5e81dec31deb155b1546890e69395e4b91b2ac859cc97598509d43bcfb0508f43e4655bd57699))
(br 150
(br 99
(k 6 12 0x27c3d94e3bcfb42d5e3dd0b59a6425c858ee419ecb34c9595a5121f685da6324c6721ef3b2630b262fb7cac43ed0b3de323dd4e0631ed7e4e50f0b3ecf79b93d112c3779191ee2648785be64aa5)
(br 141
(k 5 9 0xbe9f17a534bd4f8af2eca32c62e28cb12f586fb25e29cb397a9f265630b11221ebb2cd3305)
(k 7 11 0x1133dc9910e30deec52bc4cacc5791328af74faf42a69f1edee2849985afc1ecc38789d9edee2a73118b59858f9264c57dac47ba263ed0b2fcf713f133ea621f685da4b495e6d0c37d8b1859fc859870fac8b12468ba644396230c77c8deef9a29cc61844c2cf7628a34147d8894e492da616bf529392244bcbf85abc294a2be49244a7d7a8f)))
(br 123
(k 7 13 0xa52f45287f28c3fb1662294b37aa04989319795b4ee3e56c4cbd40f70fada771f18a5889f26d7aef91d147d8b3295167c89fa4c8717a9f0ad2958685a2c5894af92d8f516223d4b330f65d9f7452490b3f92f87cdcad8bf26d3e5347ca6d5b61862cbdf64bc7f0f94f94b338585d6b72f47e770d0794ec9f56898c2cfb2468fa633b5884c4ef20cf6b1216a7216b34c89d9f28d09985c654ac7)
(k 7 10 0x514c70f9a298eb118ea313e435622642fa7ca55f9492fcb11624ed7ea563c2c176992f4f217a5b0fba2ab64931e5e27c890f3171df3b16962a8a52925624bd170bec3117264f645c994fbbd471b17a18ea2a8d6242c9d9ea4beb67b0a9afdeb2328a7abe4b2a8a46deab34c8a32b6490f5598a7619372169e9eb535fa042b6a9c2d7e26ebf61a3c10ebfa4a7a4fdf67c8a32fc877ab1d4b0f)))))))
(br 141
(br 133
(br 76
(br 89
(k 7 10 0xb125e4152f489194042c4f62770f37b1d2f42cb43d65e47c9a9eb2f4890f11f63ac47acbd0b390853d61e1bd5e8f892c3c92c7d624665ea9092abc774e85e8ef0f27caf0779c86539c7d2247c41c955321)
(br 82
(k 4 6 0x6b9ca4214e6b1ed9aaf11e55854c855ec7)
(k 7 12 0x12d3d4969eaa71528f12f7a9014c65a1ad9a19a9590abc3d54e27b2d4851e4f5194855e12aab12aaf24266a9c90a3e626d24a1966209d58a7cab0b14e8b11ad0aaf12287a5ebb9687ac3c7a8d69123e4286515b3ba155ec79c81e57a9f09d3baac56e4aaf29e9188325662bb908ab1625ea7c1d8f549542358eeaf669ec80853c3cc7276722764227c90abd9a89)))
(br 71
(k 7 11 0x2ac42b2448af455aa4087d4d56f52f67279086b1c62a7c7ab0e9a14256c5431e2ac929676115b4cc45a62b1915a4e94b391223ca7d7b2f17a64855b265a25a7aaaca55493b26252cb4bd12f98a4652bd6720c9b3cc62a95057a26024ee2b050792a58a3153e1a498a4aa16186926292a8491a62af64857c653912557aa54a2747915e4f9cc2ac9f4893a52ce4a7a4698aed7b21)
(br 86
(k 6 10 0x4c435963193245793e59aa45994f4be622ac9894a9f12242ace3e27c4aa955e15e59a457b3901ecb38faac59af4aca72a5488a54c4ac9531f4ac842553e12aaf638af2f44fc644e93e4ab24ff15)
(br 79
(k 7 12 0x2a4b3254cd1669894753e2ab10f24a99a4e4cd24e98cb463aa56218a66abc31cf2a922a31cf6b106912562b31fd348c8c73c82456719669d44dd2526f31167015793196c5c166c980a2a2459b051313c892cc5924b51514a98b36321e492a6295092b133672bd)
(k 7 11 0x5f1bd0f1627f10545c87b1d620db4f59c9d8da878fec761a9c17c4e562829fd4a2c4cd041465629d18e4648bce4be3fa94f60c746aa49d11723292ced6266a0aa537acc91a2a448a933531454a131820c933918f192248ca84f64bcb121e8cb3435a0a912557a24a6b0fa20e629d12545562a16485ed048b97b3917b192c5052728cb354aaf)))))
(br 125
(br 97
(k 7 11 0xfc5f23ca6a0a8514611228cd28ca944650ab1a6852a544687b2b6711fd4aa3948478fe42a960b2d1052154a5494d4149fa5f2951bd44889f43d315644b93f1942894a541c5230522a7913a448ae5dc851ebd)
(br 79
(k 6 12 0x54b14225172658a119a3a5e0d2971ed3282a2e8558cb4f50ea56932828948ea4ccce5e0c53d885529fe2eaf12f4288522a79a281265a8510a3cc56662149710aa525e5152da39ed2229497a5e42bd)
(k 7 11 0x284518a12732d4bac466962649324a499ad94d29448a264a442a66b6c935abc7791925b69514adc850d4b896a426b57af42c47b518272989ed46b12ee5a1226695a1bc36922ef43cf69b5e8b1324a52b480a64448cd31672274a14292d0d72922428ccd2c6db395286b5e8ef27f014c9ed5f17)))
(br 135
(br 97
(k 5 8 0x1210a728e7254bd49090a02fced47397aa940a32a4d32d2f60217654c844e90a51ce5eb23)
(br 85
(k 7 11 0x5499a2ce5a5ec04132732ee4217691969292659b0513952966f520a4059a1ee261853911ea93354a0f54e92254a65673b0af2f6031721a28258abcbd152265232d08f5797acd80866cf4549922a5332d1524b53d19a5d9ec2fa3ccf6b6574cc84254bbaa691099a99e67a13279908c9518451327b2a68d66ce5eb23)
(k 7 12 0x335212430d09cd6d325e9390bd9cd6d66f50af808b32bdea2c480880a65eab3080a159266abcd6136b10c919a997aabcae13aaf2c4335217a84ea3cb380a65763d44067682ac45995e5daf42aab117705808af080a14a93594eb319a2bb3d808a71c42ccf75b90aedea9937c8c82841566991321674542ac41767b4c84e99a7b58abc598af26cb33daf60317)))
(br 119
(k 7 10 0x162224972c4cd5e94512a315472d2f444bd44aa42163214cced56214214cd3dabc4299abd8b8b10c9152c555cb4264b13d84a98b5b558cd15c42ccd3eaf059e5a914a9622bc9f66af413966a7c28d52ab6284faa5925ebd64701)
(br 130
(k 7 13 0xb1122ad2ec648cd58a8c56946488a344932264a324592af10a36857a14cd518cd2ed22b31464c97a166f13344b92251cee3e22458a655eab0f1129519294cb363e264ad224a545431accab1e28a957669ed5e454cd5e85797a336ae3b0abc659a13264abde27d0f12453218d0a47d5b3dcb65e9f0a54883c65f2d09f1dd228ac7d4604fc7d3f2ba251915a52bc50ac3)
(k 6 9 0x4295ea6cbc55851aa58628d933b28e1dcb38f8af4ee7e0c590c7c42866d14c53dabcbd4f84b8be254c59dc7d8701))))))
(br 86
(br 120
(br 125
(k 5 8 0x9f049a96324de2a89b0c4994a31cf71712648519232c3226c93d889ca5191138cb0d4b2f)
(br 123
(k 7 10 0x47c44e7e20ab331e3e46499051c7e2a86b265e7b092c16464944cc151597825e56216632f0974c65f0d45592930ea48c64cbe2a1ecb348e260c94283ecad272f82a7c153259d89788592c8e0a13f92c8c649432f137978792a52992cee2a1452314942d3450ca43fcee26c3)
(k 6 10 0x61aa49f92345d3b4be3e1ed5ec91222ac9f132b33263e27d5e3250a48c5195e9fa2e7b091294b38faac9fb0e862eca4b0c428fa22caf13e85a2b265f05)))
(br 138
(br 151
(k 7 10 0x79a298e15f133be53052724ee520c74d85f1bd16c306f4592977a4c2da7ebe1429d97a7b1165088528a8b5ea7c9597a46529214a95da4caef7054976932f4549923cabe1a585378796117a4793e49c36660954f88f64abd8f0b)
(br 161
(k 7 12 0x4fc4d93450c9558ef9498415648cf608f91bbd864fd268a7917a27c7b19294a4e2e9d8a2a6e94a842428f3ca52bd18f3b61bec5888f192c728a63a52a33d9374a464d146489d58ced26324c7252a10febd23e5e9374a4c71922f4f345a4c8d3e2636113b9c91364828b2426c9f91a7679a4d145269a28e7f5ea773712328a3e0a928d24378fec99db1c9d8a90f661a4ca586f7)
(br 146
(k 7 9 0x2925e9296185ece463a8b494a64624c49ac42be5f1fd2951b0e76f712a3f93e49863a7c2f53e8b13a10d3e529fca6156952925ea2c3261a55a4cce13a4dcc27f43c9db1cf632443cee93c845ebdd1f0b)
(k 7 11 0x17b373f98e0932f66e7f31d0f5891721e8b2569529e9329e87a3e430b22e45d5e1c430e5230d8e959dbec186519187785830c7b28c8e3e26e94a8b2342d263243dac43eca3428a3254eec323e5148f5d842d1592939d90d09f3c9f415cc2a509f3cd157af7))))
(br 144
(br 133
(k 7 11 0x23cf2c509d4984997a5f47c8c8f84ca458a23e794a9ec8facc16682a51224e8ce0c91e6bf274785da7447e97313d9395284ca74529323d91f55a4567251521234c57693166af284c94e85ea3c5ea2c3d93a54a4e1a13f1f14a3dabd8f2f)
(k 7 10 0x48e4e2cd0d495760f6a5252932ac52b0c9192f48d8e50e8a7977c145e9233d8a548d861ec91a7c4eb0e261265ecbc619261ed933b868919ec0f72f5da4cc30f64fa1a6387b4be8a7982bdc43d869da2e45e7215c8f077d151e2f61a7914257a765e13e315264357b2f4b8434f72f18f170a147b0d4afb))
(br 156
(k 7 9 0x13b6393b86a2efb1222c58e918869ac869628552c2c7da464bc1dd3ab159894a54a32328552c3c49813325919ec9da525eb0e1e55c1450ac71269916d9b94a14b3748af49894a5993b63c961614b0b27c9312b56e5f1f14a3d842a947b6192549cec43cf65994a4bcc31670b48af61af7)
(k 6 8 0x10d1330512f82a1e47c5dc3c3d987137bca452498b26164bd23162b38792913e5258694c4c97c35ee9d0c930cb387830e2687ca44c8974f98649c65eea9)))))
(br 81
(br 156
(br 125
(br 97
(k 6 8 0x27e3b90a0a938cbdeb0d0f16292f0bf4d0bf3b4294710b2f0be4fce33b52c644fe763d493afc5431e764fcf913a5295f4ac55ea22b5f27e5262a255497cced0b0f)
(k 7 10 0x11511d6390f07d2061ec722a22b0f42c35621e3190af6297f0d09d2957e58c55273b129252af2c4f60a55f98af18c838a4c42ac449afc4f93b4a4f6af86cbc27d8e3e47b08d1ed0aa527d7e0773ddbc42c3415c2f9ad0ac7588b125222b714e84abe47c8d698a95e2bf49813a42b1d62214654c80f4d74920d4a7b0f93e8f1a4a02778989f2f14aa4d5f17))
(br 135
(br 85
(k 7 10 0x2bd9a4483cb1462b36470125631eb6254c520286a7419562cd3b8ef0cd4ac055ef918a314c79d838b1c912a54a4cc99c74255873b8a857149a9a3a2562b33186628969c58e66cec4e98a6499b2b7c8a9133b3a74c9087389123cb144084391a7162b3646f5)
(br 97
(k 6 9 0x13348ca1dac53a3286a033b08791891c9519436d610ef99590d21af99da1421ed6152879587912a8527463aa44acbe1ec6338a9676f5)
(k 7 11 0x21440cec2cdea3e462966f59587ccae2e28a7ca14f50b13149d3b90a7aa6e461f218ef552b144350a0ca64a04324c2c77aacc7ca322060212b7cab68586ac6768707bdac638c743857a744e90ac74ca535b9190d47c7f10a1e5ea3d54abf2b664a02af09d2951510685868cd80ac6767b)))
(k 7 11 0x246ab13ac313a6387d5589395ac44989d5798b1703d98aab30e3e47e4616240abcc58bc042cc2164a5163e7ad6c61a6e461629312631d3e10e850fa9358c8e5607ca743d9f2a549afc17d8eb125222d3a47c5f63b0e762b72f15b7ab0c24c629ea8797cac2c492afd2631495ac50e0a93b91f3ed6c4bd1f2f8fe710853b8f938c94a761cee1af7)))
(br 146
(br 123
(k 7 11 0xb112d6393a13b63ac62a78c8c2a4851e3235998a1159192395a76c758a1c4151595a46416761e3054548ac8d7e93094c5478c4c8a9e3233d878a0a8aa148acbc3c60a0d2851e62b2395a7c8983c60a2562b4322a52c4c3c686274f1899eed61f2853c46393b151530d416b623f1543d331154e8a9639e3234d8f1042afde3131f254c347c9293c4d23c8c754c5676c3)
(k 7 13 0x156514f54e89d2958f150c327e4b6a6ab8fa2e91c042665a31c8baae430525a07b27cc352d244fca45f9669912a42b25e221421c57a7cc34e9571511722e9f5998627c4eb0d7e27c2165e2154b8b9ecab57bc5f213a52c552113b13b52956af7c8c354857a748fa3592f186c4c3360a3da2e0cd18ea94da1c4c9928a99a7b91854a946492954c8c7aa531561882b347aa1aa54547aa2a2652966c8d570f))
(br 125
(k 7 12 0xe290a4c4993e0e29352bc44c9922324861b3f07d1e289a48f14ac5d260f6429e2c54fabc133211174cbc4f645ca2b343e5298b89d8ccb420a6d94a1b2108514a718ca1af1498f5275211172653b2d0fa3d926434388bf1942bc53ebf07b27ede09362c861ab1242a29194e92d484499427aa74a994885153451267ac861a4ec6290a29a7d204712154b19035cb54a4b50d42c4de2c3)
(br 123
(k 7 9 0x94c7d194b463c84f12327a91912163bd55250c96d252b4650b0f10a4a4e2418c34d8f1486b62a4484a97aa1c4856293958548f6c50c92a642b10be53b0e770d09321e5621e760be43a949f59886d6c9b0a749cac20d8f3b5891f1df431923d58e869e35b06d5390d2fced8715)
(k 7 11 0x1151622428aa3d8614b214558f0522a19b2d4565215e2c677157c8854561a10a649ec8f90ac50993d87b15b3dc7c854fafc08669828a94150ac378c4c30e52638d25790a45485959218688a99a2771328a8acad0d42a1c454859d85895e9d4a62622aaf16285869edf2152c50a9868c963acc43464b1eb67b24224749429528ab0deb0f)))))
(br 76
(br 151
(br 135
(br 61
(k 6 9 0x27457891275eb3916617e59ce50207d8ca4aaf4e82ce167bc658e8517e1217da4a7ad6d0b57b3423285408af479134953abb)
(k 7 11 0x2ec578bb2bd1f611f33731c2fcb32ecaf9490263857a4491aa51e6315e2bd4a1ea2158f0b59895a9c4eaec3d53a63c2df215224a82d447ace50ab32ec5e9029b919bc48d5215242b154e2464e54a8513acd24652aa57e0a54da158e2a44098e855992923c42a8b2310ab31455e94542be57687))
(br 133
(k 7 11 0x4c47cad32524af70599bc653d4923e4b348847c94f536cb498a4a3d492a3e5a244af13136aec92aa45dbec2f4ca9587d1c4a78f852af4af7d8c914a59cb4528f62a5676992a76436127219b19369394882cc7ba96327c9b4465667ca465b3711954832cc64e0a742c66721f3251393dd4a14e857c853a1567199687907b4955e9d14a59aa642c7)
(br 137
(k 6 9 0x7dd1437ca44a421c9f1ed7a1ed5e9d7dcb44f4fb3d8af14257be44589fd15573dbed7e2843dabd76f1)
(k 7 12 0x2f44ea5abb25a2ed29162c790827d7a599195da4447b345997612ebd2ed1f210f248896acd0ac73c5ef0515e5d8ae12ebd2ec3dabd1e12329252988bd2ecaf7cd14488af2ed3b2d12a5f976f115e13abf0daaf4989321d77218b838cb45e95e5d8cd52c845d8a55f84fccd0a4b5215e95e0da7d17e5e9c483b7a7417ea53165b2917e5dbc632fb))))
(br 133
(br 99
(k 7 11 0x14b2716652aa45987c94a59a168e292f798ce4598f92a87b3e457acd222152710b474154a19c5f94c274ee2fd0a2c4e6b313a0655f9ed0a4117e53966f723e632d15e24caf274a9528a91313ba756721)
(k 7 11 0x7c9673921ecd4b47ba1e48a5a650b3294919c8b329459a465a2cc5095e3b9ee4248523294879ed9aab0da4b5f24cd662c4bb13ebd1ee878f9b7a6ebf1ee90a1eb32983e4debb2bc770de2426f35aceae0ef2143c27d66f73da745f8a5548bf154a514a910bd7b852ccd0f5fa76723dc2ecda52afc5e8f95da442fdea0debf52aa65a0a9aecdb3117a578bd2be7254a96428f))
(br 135
(k 7 12 0x8e962b30f65286b2c50559d4c1767b2ae7f170f72c4136573dcf6c72750a1eb4502347b7aa76932d5d84ea52479ac43873598f547aec4788f31d0e9b0f59ea2658aad521ac9d0de2bc2a8d6bb3da3c7aaac3dca59a3d41e5eb530f73d5668d2c44ec747b89d5142fd77537a9ee7323)
(k 7 11 0x489772d1239683dd1d3b2771790c0407b91b1e5a2acc790c143345fca4c711f59bc646f704fa465a27df214e5987b4fc8c5e9521ec3da7d9b290771667b9185e9667b4fa75ee17657c8c2ccaf5dc5c8f95eab1565a62e7b0f69f23e5d97e2cd3ef707f508955795727c2168aaf59857c5ca5a8b3b5fbe5e313))))
(br 133
(br 138
(k 7 10 0x98a7c31d4e578379e46155a543c8bb30cbd2cac230d0aa12424b498a4d7624d5e4c47cbd4c327d7e1e459049b0bd57a9d0c7325eaa918e7b8a990835aa57e0c72fed2f918ea99393b2bc9d8c74ee325486b7cafcc2a5)
(br 144
(k 6 11 0xbb1272ec6d4a87917a559b5422bcbb27cc321c61944bd3253b3106f348579667224cbf126c72bd52a5)
(k 7 11 0xbd2fc6494b0f07b9ac434f73590ec752aa42ecab2bdf252852aa47c94a859e831df29d2a443d0a43d52a55f89d27ca929452af5ef391566497a2a739528af2aca52f5f230c21cc77cafc7caecbd4e85395e691ef3932427cd264cc49e98e5d95e5ebe443d7a415860fe27ed2695fa950a2447b97e439a46497ef508637854cd7690b6875f947272a690e6b63a95532d)))
(br 135
(k 7 10 0x4da56a517a829ec52a2a33466a96a6ab08553956508854e54a4be2ac30bf3583d50ea94d8f626cbb5e835936a91ed92272a514242a9c7a93a50aed864e5152a49c9393c9533d4144a60a123391e4a97ab355723)
(k 6 11 0x4daf65e9e99b231f291c043265a90c1491a7613e52c8d3b5f8ef4aca12a4a2c8d3b5d92b0a536ad32f4ec0f2f9a289d1e4979b6d3235e85da4cbd14a5ecee1a2f4349235f8cd5ea960af7)))))))))))
(br 119
(br 97
(br 96
(br 99
(br 130
(k 6 9 0x91a3e90ab4469110e71f56887a3e23e56a525623e3ead34d64999565381a6572121e799c54a092751458f9c48511e7da3e6956ca40ae35a6d0a20d1aa9)
(br 136
(k 7 11 0x3cc2260279a744081ee6941cecf342a9c0ba653d51228af346aac439061ea34a6c8742879d147720d1aa90b223552055b4ab3251363f9062bd14f21eea69559da6c90a3ca334ab446823c3cf33588f2b54625228a6deea5)
(k 7 13 0x69569563ac842ac69a3a8c17c52c953614b2909cd5541359d54e2b27b5582454e5491a4e95b2514e5493af513647a9643031ea3d5522148fa067aaac7a90aa7087929eaa9252a59e8529a4275eb390f5558755394b0311fa2a4a5293b7aaa64223e7a9399da6ca77b9392a49c95694c7c2247ca7672f551c3c152568fb52d064209b21d530397835912a711f3eca29b7b8f523e0fb417ac3c8fab54715)))
(br 148
(br 130
(k 7 12 0x21e99a7c90a3c2b64289a662b6067702ba2d524d8895594650c7315689478891c4834cc44448af51f216863ede6574fc9c267574d9462ec8fbed3ef70694787123e7519a69489311ac8f2a50a1a48f8b6750b6cd44a9c23d4624479a154e1d48d20691558471e63ce06889ad5287)
(br 138
(k 6 8 0x8f52af466cb450e2651a8451e26204892752751beca3a63030ca1d4bd214a5a08a52069d0a58897a81a06aa26ca329c4490a9f0ea27536a5a1d42f7)
(br 135
(k 7 11 0x14b2113f131f64aeae11eaadac9cbee4ea31362853e274a52849599d271365da773747b34519234ccbb272fb4fbdc47875195255563e1d54210647aec8ea714e0aea92acd6156bd2151e0cd9a8651d4cdaabcc81c954287)
(k 7 11 0x9aa34750491f6a59964ea3077549461947553b34538a77b88f12f48a9d9a2568f90c0c19d5981a4e0a5c068b270cf034383296b52de7275188d12b3ccd2a59088d1124e85da751b251064f9255155a6528a8510614241bed3ea57bc44a183b8cf4727ca1a1d420a34fc9df6226061f69f1463f8a90ea928caa1438a2bed3f471420d6815383bd0ca14faedef13))))
(br 85
(br 67
(k 7 11 0x49c485455bd3e4de5628a55194a29664f110f54f89f9394995c54455213f4ea1fa4c62b6f49d3e2f523131014e4b223cea4e52226e93c85e70307d888799ac8f22a7d81851c55030a38aa069d0faa97a829936a19641b512244ae8f2727d5e9253d4791947d24a8aa42751ad430f)
(k 7 11 0x5088e1e4a3a4880a8c81c845ec151f270f2509224147944882c7d133f87ac3c3cc0c93c845ec151e571275192752e42484a28f590c7c51a4327888f53f456a8d218a8479e6791577a8f323ceb2181854c7c548f344c9e0a49ca4ab44f91abb09f7e83ec85eb47899dc0eb219c888a943f923137c89091ea112247ab4f23d5151ea81a02791ea49d03acc1512a7))
(br 78
(k 7 12 0x14e8185e9eacd3dd21879033d4bd8a8511ee439962339087a84f54450e33496a6c21e765b53843e22871f69f5ea2489a227b8429bc419d54e1eb13243030a63d87ba387ace67679c3d010aa3e8418b2517a9013ce8b1143aa47a8f510ea19a893a8c7a89da3ca7ab8a721e86cd968a317a10f437ab3450bde2a13f270a21654b3288350a1ca2a462864af78889f21c88a86a728626f9)
(br 71
(br 130
(k 6 8 0x15b231215da7c444f52f53e2b495a945392156d9449d4a49d5a7324e95a669f34d647d866a4e695186d2154e89)
(k 7 12 0xd2ad334a30f22f475668ad29643030bd3d4f226ca7438f517b274e5463f42f6b3250a17e8bd2ee4b4914f01053a166a214bd0a55e90b5796be47a8bb28d7b39668bb2850314252bd41a55a5394b3b90c3c978ad2947d908552f4539d427d123ed4a19543494e42f54af966c545289b937a2ab4a73c8a724e9baf65e0f2ad296424ad2715b4d1274e4d6bd5186527ca329d0f11))
(br 155
(k 6 8 0x1115da843cd1aa926c80a228a94a7f21e44552872426687521c7daf4f38785dbdc50be4909eefb8a8f70fb7bd348710a3dd121f6653caf490bce229f)
(k 7 12 0x19a48a9c43a423ed9a2869f24a3e686a17bc54538a7358a127ca73c8a717a9f7b81ae4ea929ca143c44106794f91f122792568953853c8d1f276418db2754c145183366b497e8a728df2292fd3e62610e9f2949187b8f2979d63e7aa9c7a97aa38a8a527c7c95a21cf342a9ca58da21cf3a4a8e2209f4b6929c842a9df30f1494f92f538f52f547150f3539274f94d2f48786d5264ef351c46a681)))))))
(br 126
(br 99
(k 7 12 0x693691d11d8fc64795583a9e47da766957a5445464c0cda48df21931f0ca8ac443d8f264c0d564ed0f22afb0f6456432307b3c9930357a744563e25664c15154991143d1d40d393251a454834e83ca327c9394648ca4d927d12b49a0ca74288ece43d8f320d0b194aac47ba5e13947cee3e22c8fa6ca323c8294328739286c9466767b28a64a321f51d09b7bd1672519187b96224ce457c662aad)
(br 85
(k 7 11 0x1c4ad09ea455e7b23c9fa622b4c90957caee261167b1e7318f8611b54b4543d9218ac0c1ed9313095908af8c8ad1b4f22b4b11e59323a39dc8a919326463cc7b81881b26264ac47cee1e06164c4c2233921ef9276c9b7c8c3d9e61ed9303b38bd40d0f0bd446461d6068a9e443cf68ac6423cda44c89c0cf6c9a3a1c2b4f217523324da1dd1123df2a7)
(br 78
(k 7 12 0x284af07b5793f131155e90a57ac41371342afc3d9f648d152c8af6492310b1323b0f7c8792725932489a22f923c444fb578a11f5627b28e8a11e51a6c222833c9f243d13649eede870819118a9e48ea42c93692b48c50d3142c4df2a705da16624e4c9466462b464a1cf60ca2b44297a5928ce49891f2f67227cada49e5198a888a33231232772da1a330f1255e81964692d147d1773142c4df2f7)
(br 71
(k 7 11 0x14215f1f2073b3d8cd2ec9f2be6243df3570cd485421ec3dc0c3a8f72319b3b24287aed5e2423a84ac8677234555a4548acbc35a8c879638a8678cb357b470cd5094627aa2c8c40d227b3ed5e870da7c91f193231f32b23e416463e65745359153e576a7)
(k 7 12 0x2f9234adf2855ea7c7ca9c3e5ee3e6ae4ad23338bf21cf6a10a73c89cc8deead115979314063e19c9f2b6463cc88cc47b17b152622b4bd8a9e69211fa69ec21d625794e26ca35ec8c0eaf7568ad5ec56721ec898a72be732364887334a344c3dc3cc4d0a51a84539134ed2b3188519ca343ac5f22849b27c28d5e4f850cc6ae6711d456060ba7b8fa4677126509231234bd2715569464fbdea681)))))
(br 121
(br 82
(k 7 11 0xaba4e63cb5211454a5199388fc9c48a9c39b1e430512d5392729cc78e84dd1e6713aa70591ad56c790c0c828c7549274dd9a1474791c6729c40d3b44952c79084e95231d0b4725a4e95242cee3225a711421c4ad81c849d18ea90cecd0f68594c3c2fc448bf1ad4e2258e85968c7548358fe8f29c44a7463aa64311)
(br 68
(k 7 12 0x54b342a4ae2acee53c8527156538ab3344c50aa6d164e1cc8f23e93aae4305162548415228f1dd5626c48aad4e0732750e63aa4b113a4da9ca391f20b27a6aae4303125548a32862c4879da9662aa64e214c50a34298b279c8b4c9429d7e51a14509f625693aad37628faa99687aaa420a7aaad527d1526d2da9291f4ddea9d90c44549562c4a31f64852524b114e8fb94aa4ab43892a5a7aaa58f0f)
(br 152
(k 6 8 0x274850a7968912345d95663a56430502fc929d96c445588731d3a2844e89d63ac44893aab3d8b12aca725b1d13b1111e4e85d55c84db03)
(k 7 10 0xab0ab3b90e63aa44a5520ef1f55c84559292a63b03066a851e2ac3ecd6a9438418f54b4d6a963c3c485424e87705d35a1d5311054b1e421524ec86220cd50a3c7da76872724285754b1e1e1428f122549dc5586b54a1e06465111f61de3f2113a21d525163e18f3b2b71f90c0e9a7b))))
(br 136
(br 138
(br 86
(k 5 10 0x1ee414a2bde52591a49ba928e87bc8d274bc7bcdca18abaace47bd268a791ee94a0aa9)
(br 66
(k 7 10 0x4a43c9628704f9467d3caf45894b0524a296923e458c94328f282d268a551123dc872c85b28c43c3cf24156225e938c795a1f055287b98c3ca1c43d7e518617bca5436d2524394a4bd2b2572950bd45f9ee5150e829053ec95a865216d0f4e91f3ed8ea9)
(k 7 11 0xc2a12a44d942bd2425fa6e7b88963a94639627b90f10e3de1efb419769d0795e82bcbb288f250a743d652a59084f9e44ad8ea582a3c3dca731c2049d7b89d2258e3d87897bdc9591e94c9c47a5347112c733847902a524e7ba753ea3)))
(br 84
(k 7 10 0x20a7b90e731eac728c31ca29492982821e0a7a98aab51a244f8da20a9fa292910e7ba761e4ac8fa6d8e145829cc9d136c75688ec7c829ea21d8aab51c8c514f542887afc62a1ce64843d506874e82ee42316067705987a1d562b523276a2a3b2541456835c3e8a8521ef5639ec829ee3d83d95e5243c7b4e95621e850af2aca387a258ea5)
(br 78
(br 162
(k 7 11 0x13148c418714f8f75d8439ee7b9c9249894a2b48f9184c4f73d4a3239c96410abb9885927c55ab64615b0343c56976f73d9e47b8f623c3ca067b90e7b28e1e1ee8b2ac42bed3e1033da1cbf28e02890bb4c5237b92387949177251438087d4fa8c51a3e4ef9)
(k 6 9 0x819ee7b0893e4165ef31b2a147ca462eca31edeef52721ec924c4439f50a22498be64a13e41bdc4f9072913e87a247b89f51be54b2d057a2459528bb2952328c5d9edeb21))
(k 7 12 0x2ad1a49505568ab224b10f5558f547a8443c594792b12747c3e52a536c8427d0f5283398e27d0f7ba96324dcc713e4de1f2910662da5123dca35149da947b946bd7c8b10fb750f74f9461067b12463a24f95887bc8d5b452623d8a3448a728df2c53d67285))))
(br 86
(br 138
(k 7 10 0x47d05294dcc7145a587990ce423cce4a54e1529b63cbc638a91e454a5327a1c149b95249e521624a6433712a58946c79cbec31d524be320c7458f743a48bd028d7cbd2c83bc8c1debf1f40cbd3cd167250c3ba841ee874929289c0e52f7)
(k 7 10 0x4a5214149cc0c4ee428c903948c718f215160af71138c9294960631c63847bee8a791f69d90d349481ee8729899391374a58b21808c751429257d0e8b218287bd148e83db1c8f90cbc122c590862c868a122909dca724a8fb1e3b3981c8c22687a06f7949194a642a5))
(br 81
(k 7 11 0x11d3dc1228ecb632fb22a48a561f69f24e9147854a458f0507ba7d3a55849d1e55a7c49d1e49d562a58e9182854c7c93be5238092731cf719a0f535b1d533f292949296688fb1d532387849df27ba7ca391e6395694c3e2b251230328f747a6a471f8089f19d2b3ec5e93ef78a894bec13aaf2158e31dea3edef1523e4295e5e89d2f4ab7ac8c7d8ab24efb5793d49d0a18eab7a8ab10f2b5ebe61f39)
(k 7 12 0x2144e94ebb13b393367e3354717b538a967336470f24213b277c89ece487b36470119249d593252249c36922bb908af12244a9c93a959b051274889b98f3b57923535152466b5391527495c84564b22532b33b34226b294a454a10f40513211e448ca59e85ea24a593a45564e54d12f90cc43352f9bc557703)))))))
(br 85
(br 122
(br 96
(br 124
(k 5 7 0x1e4a325680835c9d471b147151232ec91c9e7a2468749d470f13b92a6a879238aa4f13)
(br 79
(k 7 10 0x3cc6c43927518650ca9d0f3439d64311127455124c85f2f4f2518799e43cce51513a3aaa50f0f2422a61e1455e98a890eaa90ea9993c14a088749c1fcb277a194724f115063e56475508890ea38aa58b13)
(br 61
(k 7 11 0x26ef328e96c1451d0f151e64860a486028ac7c5d89b7983bcdc53e469da5c4db1e031b27614f91a773d4b905137213b890d1d1f6381d43acf6434743c0c3b9475dc4c4d836a6c9dcf51e47ca126c264a99094651e267d3b8890a9359467d2a69da6d8e52451e7b031224e8fb3924615e761d53d0db11a3aa50f0f)
(br 160
(k 7 14 0x13912724f13454479e7030872bc3d4224e6d2424e61e82a2657489e40af0344d2244d0516349e8e8292b142538ef4789c8490c0ca3c54ea2964b9d44387d90947270753156993c145b47d90c0de62c6a9a3ca355cf34b4478de595495a50f4310e1e4ae7d143314a287a7d90843b15473907d47a864b5e70328651c561e89)
(k 6 12 0x40d1528c4c513051018d9231e60611e798790313254901449232713244c3e0a40d0f0549455987a1c9388728903065284fb0f0fb117990f9d8285e67d0fb0191c84939524cc16ca57)))))
(br 101
(k 6 8 0x13f1191c8482851a429d88c9c4749f4e89112e486469d80c6c475224e84e9329194b4790c0c449321d51d27d3a4ac9f51cf315)
(br 121
(k 7 11 0x12714b4752e12e63aa69a316471b18f211522a64e31e43110e25155229a64a46a996829656c790c141ed4b11d98a473d24705488c74e83dd351f48d1d14991c155207ba3cc452a62c790c0c18e62ce65a2a64248425a6b63aa54a152c509ece52254b26470f)
(br 81
(k 6 9 0x4ec9c3e62287ce41e53f1511b3c84e6471d0e22725f3ea7d52c5048be6028f911456562447cc063622a7c9ac8a9115482fd6c3e53a549226b9cd4e1ec7)
(k 7 10 0x1ecf925a90a5c3dc5496b24829392ee06153238793190850642bb8aa3c3c901548455523e522bb152c94a8809e4a9262bb909314548a9f3271f28aa9c3ca261f6429712e2949754b142269754b25331b11a3d9763c92117a798a87d21e43d8e44d767b4e82574749e431511d27d1e28e51e47213db144ee3687b1d5311)))))
(br 137
(br 126
(br 100
(k 6 9 0x9914b5bca6a1c8c90a828917af926a9e8af1f4ee13b30d9c526dea5a0747439ec5e8af3e83e8eb218f8bd2bd8a97)
(k 7 12 0x1ec284ee2850f0f131254a13c9129f2b4505128c851c95f29108d439153e850a244b9327d3a82b9f55a1328d0bd9a8bd40eb341488572868da240c3432850e2849b3cd244da653e27c6b26c1d50ea11429126a7d7cb043e53e27d2e25d5e2843a8614fa248794b4f8a18ebe50ec511751cf625c81a448b92eaf4c93b0a18ba45f2bb))
(k 7 12 0x4749f142484fabb20611a3da465a8aa421772d486223251d3e63699091455f262a8c2f6524e83ea5e422f62aad08d27c878897a8a82a6831f8790f27c87a6ca5252919695714743d0d1b12e43a345d87524477a39ee064a5254d491c9c50c548ac3df2c1))
(br 87
(br 126
(br 157
(k 6 13 0x3a92b1d3e4b11364489b192898f84652148d1f64c149c8995dac4fa21cbb5098a7b20a21e893e5392f4ea488754e48fa5d921b4a124487c14953e5768f142193214e939588f94751b28f1747d2acb)
(k 7 10 0x8aaa71f22b1724a162cb1ee3f0311251864a044f9e4649f27d2028958c6c7ca1e648752c41e67258b167a82c8c25e468d9418182ba8e32e3f2312f1b4f91b5dcc41e451a444aa66b20791a9dca11768a9f43cb147c932955890313264c6c4c8c564c8e431d))
(br 101
(k 6 9 0x46c45cf28ec540f24cc553e48593050999092248c9da2e91c8425e3b1b2464863a48d63274ec044567212558a76021234ec859212a58a74a3c863a495394847b10e9e8a590c752303)
(br 81
(k 5 6 0x50e2b0f2448d89f938918b91b0c5adce61ef9236a289cc8c62be64f01)
(br 76
(k 6 8 0x90c042465a49e430543c4ecf6588c78ec0c4790521e93c54fa454752249b63c4448576649623252131e3a2c48ec948ea56022548aac5f31b)
(k 7 12 0x9dd545890f18ea3c0cf34523a20b0f0d65d86ba3c0e8aa90872870554cb4828790fab115305a2a3b1521e4f9762ee768ec840915167727486024852782a1e1d51d09bd4d22bd22a90aee06176a90414faa95dc86222a4914dd0111d809157ca548e91d80c86368f)))))
(br 82
(k 7 11 0x5190e8ecb4235472718e8ec8444463c851a8ec3c549316084758f152a52a18f113cc4451d4e922cb1115490f94b050e2a41ede64c95ac708ea748f8d69163b2c2b941538999885924435d048d93b0643031224461e31ccb8a92724e88a2b2b25a28e4f0f60be4444f3548a91318a87b54c4454bcd8e24a79a457a25656c559650ccb08f819968d10f9d9ec40d2249d5a8795c3da642364e15d3b81aa58305)
(br 142
(k 7 11 0x31c3e5facb0819ed8f3d091a2a7d4c58e3f45525593210cb4e87c92efd2a8972a52a1fe2ab112d23ec732e022ecc97e8c71969728b3d18e64a63218187e9969528df291054b15461527528cc5888a30f2c51035893b48d034e98ac97e84fe2281a743aaa4879fa819527d25a81a5454b15e613f93a7448488a4b274ec04588b12cc0c8cbf448d177ea2af9092a760228e93a76062469d7eb259687)
(br 77
(br 152
(k 7 9 0x125055888958dbe48a890c949548851e42cb64858a43250da90a55e7030aa4a88acad1b48d3e4d525255e6fd04fc5622193211324fc55961932d485e60895ebcc91265fa1e44495c6d26445d0349c6d44af58305)
(k 7 11 0x48af415cf963a64488914ba2aad08295c4eac64640d2e2457af324223f254452348606494489d60212e36c860a1e62acb2021f2559e888a034531c88a4a79c3d0e079c7ccb80a06452228195642206889acab9961dde71f2b42454544af60ac1))
(k 7 12 0x47e42c110e4a8368af4192891bcca3b2cc190c0c4b8ad2064c95a576388f1e651a7c575e8439149f6588197a571965ea7c0ae978fa35830109923c6392da9cfd319293125c98926c72622627d2bb244f93125c38a8a892baf5e6287290d647a8644ab24c88fa62f308f4394c0cac82a7255148b5923f4144a52bd60c145097a4c892af54623c6b28582f9)))))))
(br 121
(br 102
(br 88
(k 7 9 0x40d26bb21e9f20297044cc491a1f4982a3a12f0118afd0c57ec3e72810871dd2181892c861e4849192f2580a749c898c95364fd314e4895192103cd5e62fd11f44a47014f8a291f9289dce50b0113b42bf52f1b)
(br 94
(k 6 9 0x2ba829b0d249d3f01146112a2a6d3e23d4991c142729d8093724725079264e651ce5fb170f203d4da7d1229415d129b28c9ba7e9223ca309d91a7e730f1fa09f7ecc501ac89993e51c06731b)
(br 93
(k 6 9 0x24224a798d85d126530345c4a6068b92e9d2368b8579f90343c9d3d9824ba641fb1b43c98c5cf646c82c9d2e09d939217ec5c11ac580c6c2534f49cee4d81966f2950c3d829f)
(k 7 10 0x8723c9692782a1e9f20a4b8c5236f5253055184dc3c9089b94c154a23e2358a3d44dc7d530123e9092124f1f94c1445d3725a94d3e364dc3d3ec1152524a94a4182a526653218285724c2baa45149bc851d43a96064e53148501062d2542fd8b862cec9b2844a5428110e9d044982574da7c40a6e07350cdc9d908439ec50a6c1ed0f3b94a961ebf))))
(br 122
(br 135
(k 6 9 0x2f45e8509527b5f847aa49d5dcfc5151b5389d5e97f230a35497a2a49d5f921087358f6a963a945f9765391b348bf13aa32ecf628d7a31d1123663c854a2ec42a4e9ca04888bb90a7490c6d3ec1)
(br 129
(k 7 11 0x12e49d3321030533215d84cc857ea118a137233140c73b243274baed326484dc7d211394865f1b60a9c2fe5a4a49d9088d98f3117e1aca78d8a4a5c8763c8582a520a649324e44e94b21609215d9234841ae5290a957e07b90a3b5b5341ad2ec907b24ca1a926b90a958ea9)
(k 7 10 0xbb0c790aa427ca360c7c648a36284f9ec9c93e975d97a25cbb29ca32f490a7d831b1823054e5d98e0c754b14bd28a4e98ec1518519769d04fc9cc751aa4264f212e639ed461cc224bea34fb06360d6a5073549374eafc4c92e4de36bb2ca8d84b94f1b0d2c75293728a9ec6ca1a753ec190c4431d5217b4531d822fcc115260c7e5a07394aa4bb3045489d8e6a952b1e4305)))
(br 82
(br 96
(k 7 11 0x1272fc9390e5fc0c1ed7e1f69f93c3c23e50c9e1e2628f91b35a5c35afc8da9c4394ec781c844ca3610ec7818c729c0e66953afc3da1e7629cc72349f21c8f8d6a393c442a68a4ad2748429d3331638872426394e4bd0f3b0c732d1a23e9713635a9cd23eccb4fc9e5305)
(br 84
(k 7 9 0x88a7c82893a8e228f049889119084bc760610f5b10f3b8791140d3abf2761272110a1ad27278286b2153b8791d0f64987b478d7290f63586b49c860621c7b146890fb1ee8e8f13b4493b47a4c9f889939ae22c7)
(k 7 10 0x12f12f0511ea32228ca6e465024458e44488a1f290c77dc6676bf082835a9e07296297a910a38c962277190924ca3a2351d9dc4496a522534588c0d0f5fa7440c9d6392926e949cc8888ec459612e43b2c9981a757f21)))
(br 142
(k 7 10 0x9703a8934aa1d52c714e146439ed52c50265fa9598903404255fa81cc440cf24aa5d22bb0da204f2549174e86d024a5dfaa112e9d0c563aa50ebf102139629392730332d2afd1034a98aa96392528c7b23226325254659cb2d3a2044e49ccc64a273194aa7536b1)
(br 77
(k 7 11 0x2f480a0a5882ba4458a757a9713a28b216488128a9d5889f20a912757b23101514aa4bd0a15a5ed152982b041929d908272b14ea545d97e858c8398b14ea54464995d87712a58cdc44a5d7b1b7e83e93ab1494515373f57e85888bf0958d89590aec4965e4a97ebd1257e864a7232647254eac6062644faeca284ba3dfabd2c42650221d0394b060b31)
(k 7 11 0x1464faf44faec6484051991b1d5240505133315d84651ea35e9b431d5220a9f5ea242f63217725177218184cb1cbb2f60224a56b1cbd2ee0a9707da8c4fc861e8192d28c572f48d2867da3e62a7e0229c2ee8a3ecbb94a7e0ac1))))))
(br 79
(br 141
(br 139
(br 102
(k 6 9 0xa107baa98a91955315830118262a3a988a5254990faaaa6279579310fa4c5373bd557a097434dca2cc415d7a06a795889526d760ae7d57d55961023e8c19bd54215262155e4cd455dcc65af9)
(k 7 11 0xf90bb2f52e4498232cbd3060212a51af492b05f327202182917c84a962f98e8bd304f998a6c24d4658860a8cb17ca943d92e4854a2c4a38a88aac4a34866248c2168a890b24292a5156297808a312e88ac51d7e8429969526e9c83e9e450a168a27662b109d98a8df2af))
(br 145
(k 7 10 0x7ea23370bd12eaf7ecc44dd5e65c744557a28c6097a62a46032715e659275e8cb2f5fa24ec52bccb0cb4ba4ebd80b3448596147394a4f92659a28c29e02cd6287933493a8c26cf226d9aa760851b043c9471520225d277cb357af5)
(br 151
(k 7 11 0x1829b294476269704baecbd30523270bd29d362464e32c93af59a182a128b1112e3eaf626f90bb2f425d767d898751829905798af53603ed569a232854cac45663ec11f24291950aec8987c99d36bd66bf44b51313311609271371144d7af5)
(k 6 10 0x444b128cfd0bd2ae132b14babdfb3114a254a32c52f1d0a3254b14b98327111609014552a2bc5e9832751bd418a5ea5c4492f4d11f468c596b060205ed04579893160d5c1d499bc919a6a5dfacd))))
(br 78
(br 125
(k 7 11 0x2f48bb04162cb43c7421498af496c5dfa3f5214b43d931a3d162217b2797c4c88929464a2c457a1ee89af5822fca38a38bc552105fca62e8cc9d96a507eac4f622b37659315152150c7b2b4a18f6fd28c52cf65d9212bb2e2eaf)
(br 101
(k 6 9 0x1230af91c84448f2484b32723e4764619b1748e422f5112a69701dd9b558bb044899a9a8bf335217ac8e4f0110e22b172ce90c8d5efd)
(br 93
(k 6 9 0x47922f908ab351f2507b1f55e4ad137ac441f626287170f71357bf489888bdd137a8a9bd52d0a1c04f93bc5c3d91e49e870f14e3bc4d9ac1)
(br 61
(k 6 9 0x878f72b692c3d7a45d0f60b34918798a9254461e1ef1544443c3d82f50ee21cfa52c7ed4e3e2b498a3e771f64624acd8babc3250e7b8af334ee1477ab04bd238f7988fd1eac11fac98f87eb24fb13)
(k 7 10 0xa516260b350a146cd4987ba942248360946cd5e8444f28f28c29cf7918cd3dea6c17a92f4749898291226888479e62a21ca9bdd82f514621ca73dc53c5d82cd2dcac334a558810a7d88c4c126f951b344c8f751bd57e334445f31322221e1e524993e5698991144e5e28c750ca9914e8791bd5828b)))))
(br 71
(br 102
(br 96
(k 7 11 0x4ad5348c14e63958cb4cd2b0fd398a72d99649d37538f92711265933311972117a4cd2765ca647052a614f53958f958cf5918a12f4a506154e56fd7b8bb2927923e5e89965c1499946f993c545d9360f72fa4f2b24ebb0ae30a6ea614e871ec2a8ae30a6e470f)
(k 6 10 0xa595c150f0758783de468ac942625f0be89a9bf65612242c942c912fd4d9012462948993c143cc5596bd0f67c90f1ef2f1fa3f5ee87d4c1e64a4cc9e2abb))
(br 122
(k 7 10 0x1ec41517234ae22a9139878cb8aaf47c9212a6f78aaec4cca32564ac9b91bde2a28c51c9c29e472109b91bde221ef331464adef5324e438bd4dc8e1e14744cac4adee28c9b32cbb938939532b0ea429273caee1f5325aa2a42295361332765c8e0ac1)
(k 7 12 0x11145495a67051fa8a891176fd08960c560abd0854557a4550560a948a8f913254c55764bcf722a44c157a4451548443c3c4ce8a51646041308af0f15a5eccea705609232245ebe42f48728e1e176c52147d976bd82b0522095aa60a88b1482922bd08728df287a2209ba9aa47d9972982b054b270fd6283c922f9455771d)))
(br 148
(br 96
(br 102
(k 6 10 0x65a2a84a1931ab97a8f85b50c4c1968614932d0cc58b8c589be48f91f92831caeaf0f0939968621e854b58a515278fc04203439687726c895e84d9132365890a2c5b32cab99697a6e3f05)
(k 7 11 0x1050bf7da94445574291f0a17d9371152bdc518cb25afb8b8bb3ee1e1f65dd0d2f82888a868fc149886520e868fb2c518a3a6842d362e97bed4a222abc151f22287a8497bed372722249e86136318f75714711a38bb4ae5e314878692962aa17c846aae88cc51f0b61cd365d947194f6a17b927485454b52f0571568a82a2a2f4a1067999472743c88bdd4a48d1df713))
(br 102
(k 6 9 0x5e9771343c7ac547b8891ee0a25abb2f5f32f0929ea955e88924cf5113494c2449957e2258aa32aa294658a91724ebd80890a4ea52bcbb08593af60acb)
(k 7 13 0x44a94950cb0f640a8d4abf0a53ee4ead0cb28e627aaf49c8ad284fb8a8bd2b68a32d1198832e4ebd0cb28e2a87afd4a20acb196a31f7310fb518cb82d155e2f4c52ed2f050bde4a97c56262470544c316233917e264a15dc55ea8512f2f5f24b9464742bd2149e2efb405969115e529ea4c95a0a51ed7e1ed8b1110557ab4e6a9)))
(br 64
(br 169
(k 7 11 0xcb4890f7ace4315326583ee32a50cb3260aaf21ef542cb43d4a58894610a4cc4577151762c63a48c4e56317193054748c93248e0b3157bf422a99a160a52847d314dc164e43c4cc45057ab043d58287a022644b4f51371f98b044ba2e8f852983692664ecb8291f26245e72b112345d3645d96af1498a860d25398baedfacd)
(br 162
(br 139
(k 7 9 0x4e4af2fc29450aec57b150b112b46287cc4d7610a9b3ec21562bb578852bc4e52e3d9f2bb66bf43e50a489013e59a075215f24e646af0f95d95ecd7eb2c26ca588911336720852b4f29b294cda491322265a944b4b262b35f2c1)
(k 7 12 0x10b110cd4492b10a578cd2158a5dc4df2fd222cb11544df245511b5b048f9318994d19a893260a7b0c17c8853343aaedfa1fa60a1e2219af73d45d982f98a8c12b4668cd60a2466d2456b260b2f22a88842c4462bf48a8f99690f455ea0caa531622c132d0e1eac13f4cb183113a8fd3051132466d260b23))
(k 6 8 0x1ea8522265cb45d8992fe2256c54cd0f798915668f97ab04578bb0cb43ac63a17657c5457c8ca88bb0f665abe7212e8a982bba4c5d9afd)))
(br 155
(br 50
(k 7 10 0x196b10fd989829112260a949184862acb22a90c45f617665a54658fb5dc85faaf21e8a85e9e485889116582fdf31501850e8b2ee8f0f11649cf75e92152c4582f5117a495e0a121693175d8bb21e8ba467b5e8a49f31507ba3c3c284f65257717608bd3046087f58c548f8af2f64608522672bd22a60aec5a542af8bbf596cd)
(k 7 10 0xaf10a96a2a66af4bb121455f67bab493a627a9319683dafd523dc7a8f53dafe2a25ca51ed2390c446685dd0cf93ee2a1ef311eea505b48646f5888cd8bb045e8fb578bb2fe3a1ec3d83d982bba1c5c8a8f645d835348d9afd))
(br 96
(k 7 10 0x414fb19a26c7b829f71f22b2b1523e4a9ab91f1167d98cce0cac53dc4c82a4e3dccd048a9cf254c163f5324e525ee7e9f20f31f0f52f4f3431437c87cd0e92a18a8a70eaa1314a53d49b888a982c8c524f9898a1669434c51f1fa7ca86560f3310f21e59b1f1232ba8536105a9a6ca48f71311a3e50a3f542cd5d913295f717)
(k 6 10 0x5d98aa907b5494a0f6a91f6a55f8f721d8a03ed0cc57bbe4795ea1448889be42fdf26499c1d57e7b508669ec98a442f8f6164c57ca157afd0c92a60a325ee2f4f2ad))))))))
(br 73
(br 139
(br 102
(k 7 11 0x4e84dbe6532f20209d5e98a58be656275f6a31329c8b12bc5d95e999087915ea315e62c8e02146bd2ec5160228eaab12622166e9689baaabdf31b0f93aa024acfb4141cc8595946f94057a237015885893b1509abed42973e576cb1f22be9218ab127aaf9c8af2842ecafa483cac4194c544abe72810b1aabe68a244bf115a4a32bb06299e72b10fb314f626cceaf9b844c040c55895f558ebe636fd)
(br 87
(k 7 13 0x1152234528a28a4ba46ad28e430125a8a9454b51588946f904bc849cc555a2ec28e8b1548622fb222988a38aa422ecc9589314563a24228e8b7747414745a68c548646b18089ca145562a4e464d150ab128df31b2ca25ea6414f62ed395887d315f211264c14a32fc4499218a893395a5715a69079aaa0217abf9c9ec6489d9cac43e87daa91b62be68a254c51397dc563afd)
(k 7 10 0x314cb197230ad4bbeca2c1451976f91f64451b32e462f4bb32cad8a879244857c8852748aaf44eac448921237153690a414f965aee629b17e1761e4995fbf62a2ec7eafc0fe817e93a32c4ebf50eb17cc7446d5246c9d20a9109928e57150f74e92251be57a1471521428df228df69d5f9155684855a475461f32b474db1520a4c4b17c95a8512156a44439ee5892745521256f75fa7596a5)))
(br 151
(br 102
(k 7 10 0x252829271327cbf636a714e29d063ed033f63abf08ca3691aa903232fd28a7e947150fd4bc6e569caf44e63625665c547da062aa977ec6d0640c8dbf63ab12067ea2a40d05454f993849e2a8f3384c8494ec55ee3e48dbed051f62369950bf52ebb)
(br 122
(k 6 8 0x85090a66069127213b2140c4c997158eafc1b479274a38aaf490a0a11f2128a51c6e222374d27315414aaa564394a8ac458ea9)
(br 82
(k 6 10 0x658bf32d3a548bd31ccb48d548d847d1606196478a963c14314c74cc0e42414f704982932c78acac908cb8aab45f865b1e2a2429749ca97d84caa4bf11e2fc9b4cb1e071d)
(k 7 12 0x1424eafc32d3a454fd9bac44550318a4abf56222a8f54b1c9484ba64ad8192931e0a18a5dbf429d8a5d95b038ea442756240c438cf153f57a11e671294ebdd764544799c2756254a1ca78e903064aa51f0507ca2abb479056595b452627ca2b2917a5694f1b9388eaa58e9b))))
(br 145
(br 126
(k 7 9 0x2c45684e8cb63a1d624dc32d0e9d1964db1d7f1d0d627a90c6d2e4ec64d144f5931b5389b1373d07b62c843dafe6e23c90a0a5f9ec4863a2c5931b2428293a4752a9b63abc28d7a19c33a3697588971368e83dda6033757857a3c7cc6d4ecd)
(br 136
(k 6 10 0xad0af96a2a6d042abe7a7b8bf8e95b4511d528a9272bd202bf7a853c6d5ea314a314ad578bf3152b7a82757e62bd63b210c5589522a53646c429524ea6d5e4b52117e2fe2a5488f90c754ac7)
(br 101
(k 5 8 0xc72c45fbd45e962cd1220c94ec863a7a87caf4b166c048a99a2b64e2958f05)
(k 7 13 0x10112782890c0cf79cab41922a58f2d8286d23a26cf69123ac728aad0daa290166895a94af26d8e8f818cd256f58ac945899a31c09935a451d6298f3d1368aa3ab118a2663a569932133606484b10b118aa35792327162152c590c742421a552a36287ca8d7af50a749c53a8c3694685578a7555622c442946af1463e50aa762b36031b))))
(br 141
(k 7 11 0x1eaa90c957bf43254e2958e1dca726caf808639f2af7ea548e8975d84daec4c8c53dabcad296062ec8e89764abdfa12ebb474af80c840bb7ecc44ebe4ee53892a6464a1442be414f45272c542c044b98e53bf55e52ac4262998e9762c4bb177191375794ef97e87729c3b815d8a479b54f3f23229c7d3150a65a5c53862a155e58be602cd)
(br 136
(k 7 11 0x2c449097659e4f90923cc0c5d9f2f708f82863c14b121e067baa47a9f2214b110a8781854bd5ef391765f95e196bf528af2950a10ec51eec754cb48e88ea3c3152e639ecad578a911e5493a4baedea32c54c74ad52c84177052153648490c0c4b94e63c7d5efd)
(k 7 12 0x12d4842a4af294b11ed8f051313147b19ab190c0c969ee66a421772115241976cd828c52bc98aec66c76068f1054b92152ab4489215299a2b4b180858b360acb15723c5888f57cdcc781858a0aaf0a780b363e2ecc70639ee3eaf26ecd8c93731c1f2954e98eb11624dd5e5392e7cb363afd))))))
(br 67
(br 151
(br 99
(k 6 8 0x858888a9d44ec759645445657111364a4d70360a943de22444ad9ef3b3d60a0754dd1c7abdc6b81aa432cfd40e3ab1)
(br 155
(k 6 9 0x20d9a33488a74c10eafd4daf47a97e62992a91f63ee420cb5f982f98a911196c12fe060f619d36bd22a26e22c17ba9426c8ac7622193033dd96474bf26dfab1)
(br 71
(k 5 8 0x592454e40c7b0b29b0b23e4ea48b2d4ac102ca74852454a1d4673253627546bd)
(k 7 12 0x4e4324672156226d7afd1622149152b2ca3088996f952b043e58232c595888ab2c7cbeca314741c457a214bd0b181b2d92183030cb2cc5451997110fb5f915163036591340d8227e81afc96af62257b0a7429cf795a3a6484ea6c24e9d41922a35e8a710a475961032ca7481b349ca1481aa532bf12b5f895a159619acb50827543474acc94e536bd13626eaa9cb04af29))))
(br 139
(br 101
(k 6 9 0x1d4577ca9423afb1458abe54abf24e3f4a36687b9ed4a22a1cc65a2a94cd7caf44cdf213b21809221454ce2af9528f964abc9c90a1659a3f66e2944767315246529398a96449ccd91c0498b253ab1)
(k 7 11 0x7f0f64d95cf922b292862f4af358f69d0c55488a94af90d62dafd3a4544c4ff3943c5ed150a09d4daf43fa1ebf25221ea5a28834eabcf71103db357a26c4d97e9d589430bf4c8e61ad3a7b28a9bbed5efd0a13d83da957e286508a59dbe54e14a8127536c11114e58a3e57a162bd07d7cb05022f45ea453aa3))
(br 145
(br 101
(k 7 10 0x4a60682866c55f2a51053e47c9379098f2b0464b3114ec754abf0fd668913e54a5193abd1034e98e21431ca1c863a9d80903488444f715222f9244819f31d5289d13afd40d0564abc15e5919cc97e89c9930323a64bf66e47503206c924e8e99b014e8819fb1d23b0109cc753a529658eb1)
(br 96
(k 6 10 0x9b2b93a63aa46298e4ea8c348f5335f2a707ca7546bd09b2f4f589929829258187b4ae2218e31cf6990594787b63aa4819034451a23ca13dca61e2571518e3d4a18ac3c63a56514c787c45f2a5)
(br 126
(k 6 11 0x2fc19a7b9b82b9ed8e51420ab3a3cc72dcec9b91e226774e89d639ed92af2862c885648ce518590aa0d6af42b253a4ec4c94628cfa40d2b1d63ac40f69d898a36688f11e4468a6b13a479ed5ebd)
(k 7 10 0x31cb114587a2abd27243d9a3d4f98a9159b83babca72fd3a4758e43cc719a40e76af09d5ea6d1e17a9d1368f15ec751c944295207b52ca64214787aa42961e85a290f0f54748b87a653a2728507b3991ea9628a523ca322a214509e68a7b0af398a347be443e8ab110143ca321f457c9629d5e8a913aaf0f60f6653163ab107b5f91e2142ca3aa94da958f11))))
(br 101
(k 5 7 0x12b52963051f613a63ac5fb1917a1218ea755e48495b054a24e52a756311)
(br 96
(k 6 10 0x40d1144d0118f0f2baa4b2847c3df2a721ebd1474ae062067bca4f9899030b2733e441bde2248463be44d98e7bc461ea5)
(k 7 11 0x242652732924e899211ee069d206c7121828c72f6068f05b4e90143d0a1f721039a950a2245754c3cf607b3991ea96283d83dc3d4a2bdf21ec9b9ca1450c7ba3df220d0143cf69d5e83dd0aa513a428833dac4a18a520d1e23b030592254b0f3dcf6a963c445e89b25c850c94da743db1d6250c638cd4796c4851d31d322428947bec1966e1033b91d7db253a21ebd13987b251e32499639ed5efd))))))
(br 139
(br 61
(br 87
(br 82
(k 5 10 0xcd14632d226691b8ecb45195a8ec5465a372141492a224962a8dbe45182a68b115f99b0f)
(br 94
(k 6 10 0x1453342ed0f88cb428e8b152022448aac4a37c89ba62aabe50166c6c336361f64b8fb4db366e524aa8e6f910a4ccf240866a05364894739a2bf42ed3935892b3602177137e90143df69d)
(k 7 10 0x475014ec842ca62414fa415962367ed3521274d6bb26e21652bf03abe47d8bb428eafd9ba524e8fb2aaf98db344553245427345a688526c9ca5e6efd4089910aa11314e5f60cb4d809f2cd23a9c89ca5e02c58d8428ca2ab395147b0120cb49f2555197eaed3ab1)))
(k 7 9 0x5145d87eaed7a9118222a42a057e588c11194ebf47eab42465a8aa73315ea6c609295f8a15d8249dc4961e232fd5da844a5028d9014ea8d7a13a8da8c4093a9b0fd2771b3b942405369758b3456887af450b053632cc10cd5e9829147490a2aad4b84292e444cb215ee831f665c742a62226f3b60c3d7ea5))
(br 49
(br 82
(k 6 10 0x19a4b91b51b14af07f95a1e27425af94ec444e90b2f4c89592d46bf146256f70832b4fe4a5eefb0f741942f94b834cad1b1424b6768dbe54ec113a4294625a8abe55ecb)
(k 7 10 0xa30f910a975d8a76084b9faa764a442364eb054627462c6d4e236a72364e88550a5d760cea329c7e93a2845da033b8da5d62cd1f210a9711342be5fa568913e59632c9d13b7ed4d1d0d627465a36cd2c91b2ec98b2d0af94c8bb0bb4ea6427576fd28c3364645464c8dfa2649287d2868a32662857cc6c509323f52a4eb2d62af))
(br 82
(k 7 11 0xf79db04568d69710a628858895a2a72725af9132349f33b60a9c5e95a0d34554c9d90543ea7571f64a5ef2f25ef960a6c959f63e43ed832917e608d64dd4d021eebf2f53aa31825ec6c51a2a9088328dee1eec12b52ecb)
(k 7 11 0x25c5ea8c25c4ed4ef95d894a36a7608a76489713aa35ea444c9825697a2ecc1324bd1fa4c62a54ac6361f2bb304c92f4e615a9106d5d96225298a8d7b151625ebf41fcf74157ac14087cc74a32b4c9098c64f951af53a9b09d518c14a51b5392d4ec42c6c53a757612954d023e53a8da8d7a1969b28c9d14665d145193626d7653c6d62cd))))
(br 145
(br 61
(br 87
(br 99
(k 6 9 0x10f4550513a1e4ea82d1c8e89d3ca0b1f2428291d4c57e5717e82a94496067e9033f6423f60ac91121f53a4c44863aa39f532b1)
(br 163
(k 7 9 0x7ea24991327ea6c5e9124c99432ca2c44fd35a041ea58a15321468524462a2682bf502325210fd64c151e226bd1fa90b24b14e9dc8890548481a0acd6589d588ad22682bf490a0acb64921415132427eafc8788f7eb344166690b2d3257)
(k 7 11 0x2fccd266f5b389089cbd57e66a6480ac44166246deac92b864c1480ce480c6ca295b90c445e89d4c93d41592fdbba5c7e92117a4cafccd1f847a644050364c84484fd4cafc3f5928ea02b123a80b34af37)))
(k 7 12 0x915ec4cf509d64962244285f264a757a9b14a1ea7ba94ad0cd244879229d7baf5368f089a8c7e8cb24a88c3cfd2ba6e8e3f66e26c4dce4669eb0f7bafc146f5335823d4cd5f95a3051d182ad52850b356241466bf47ace4ad19b015e80ae3ea75fb13152f564a5c2431d15ac94d82fd218890548921568aaa3e23cbfa1c461f3b09981c754ac7))
(br 82
(k 7 10 0x9099ca30c14d8c165a3c3053651c9c1ea5ea3d3622c7acac9b51bdca2835b0642264a3146c17b8c58e8c52068db0435b2d224552140c94bdd5a9718a23e4a8895a8d843ea68da6436a4248a1f292223361ef960a9c12d4e47a363dd1b519053dca39ef114590540d96c7)
(k 7 11 0x274c719a46c9d7ab044b97e21ecd0974ea36f56098ea918a6087ea5ec52364bc80c6deac1489364ec9d0f960ca487c6d9aa7065a452ead13610135c6c29a7aca46b34a041f29135a3c669363e5229d51af417a9d4d8fd46c81a9d9ab1)))
(br 99
(k 5 9 0x20620665d54ad2071da7881ab51d9da942a63a2b592182ad1f281c754a9b)
(br 75
(k 7 10 0x1f6296071d3348dbd465a0640c7da071d5290317b1b7a91d2ec5d8bb5ec6d9b4f11117e62992a97a8bb236bd236b16688da323de235522281c754b3b15a8e9620d2244b3550b3395e8bd3f50564a6c3e6361f53a2755a2c48aa364ea663a5145ecb44ebf59313)
(k 6 9 0x44c3f542cd5d84e922bd15a3357a325627f4d97e57113669760cd29653135f8bd17a455214cd7f294d99c6684093abd2c4ad4d85dcec2457a56a6d1ef7)))))))))))
(br 123
(br 97
(br 125
(br 96
(br 148
(k 6 9 0x21b2f22b3b12141c449fa5f03083888839dc3c31d450cb5588a2a177454561f4921e4444fc3eaa43d1f40c5693e1fc97a7d0711528569fc54e229f8acdc43d6e43cad3f8a1d251f4453f13)
(k 7 10 0x1491469dce44fc4c2ec9f2f89f9b8fd5150f4e50541cbc524a38a9314e61b271fa5262a31e0a0895ea7c15e6ead88915446731f13e43c4ee1ea91153d4fa4685152ce61a2727f1129f4e9032a50f09d7a94a1ea9f3ace58f21))
(br 126
(k 6 9 0x13e56c7ca4a1e8f8c9898465629727ea68109fa1cf62fc9f9890f1073f1fcbf1469f8a8851ec2ee92aaa332f4ba7428c8313b41a556223e9dc555ac7)
(br 91
(k 7 11 0x5287aa074d207394ac544b5069115a2248352843d7f154e50a47d2257050b264225e389073942890a733b40d220f58a91320e43434bc3d507392869da4e5a49cd6e5e3b54c344ee16083a6a7c9c8a6a24a54fafe4e13e4c52940c9f5295b4d898294e241c345095a2854b1997bc42729509f449061073b1ea42ce52b158782f9ec7f27c96a2a9ca563ec7)
(br 86
(k 6 9 0x40d314fc4a606f121e8fb1c4a93b47d3628c949924a906933f93f152324fc4dc0e5220729789114ed1f0f13fa6d8e272853c53ea5)
(k 7 12 0x7f18e2f68a9f06d4b8a2a5e5e1253ebb0a5a2841a94fe136a563ce44f89f20d4a2a7375262b0f0a2a4243cbd0627e5fa84a913b63a961e7b21e648890a98693a7897d3e31c4281f67e9797c42a253a17c5ed262a54a7e2219c44a7c33843a533f15244cbd3e1dc896497c47cc643a7612247d3ea5a68529eac710e326770d4a67e7125227d0f63a5672a3)))))
(br 137
(br 126
(k 7 9 0x4c44f93b87d2458942f912e4f8bb53b244944f977317c896a159213e4b89dd262a7912e8a89f429312849f5dbe425d4225c9f42b268a13f310ad98d249d88596b2427e222866a122a19289f98be6de9d)
(br 96
(k 7 9 0x54a0c25283529fc1e63e5247911b29252f13fab443a52908872429729c21d3a4852e5f9faec223311e2a10857c9530d8581a5428fca4869e2bd4d84297a9b129a1a62869dc5e8f2429293c4eaa15da7c13f15409150a154c842a6820f6a9a4c953a153413e61a10ea147c1369fb3d5e530f)
(br 136
(k 6 11 0x7f14a5493abf10e2757a26e52225290491e68a51a74a917a9496ecdb8a7c539421b55221ca74e81268a854faec0f3454e952ad)
(k 7 11 0x2257e436169f1299192954a2b0f1e29094951d3b4a62a3d85393f29528a922a54ca423e9f2f8f69d13ea3a761fc9f94bc64aad12214a5693f4324aa18a8853d54d668bb1ac5f43d1f2fcae284529425d993211f294a149da429109f4fd7629b1564a1ea9868910eaa92945494a56c0c2fe8e4ec86a634d29b295686b64a141773b17f4792a85e2b7))))
(br 143
(br 157
(k 7 11 0x3f4c1162445527b1433dab414454c545b1ed5a4e4fd64a8c1527b4bbcc0a59ca8c9090d549ede6bf0909829cc3522304fd4e4a4a731556856c54fd648609bcc728c608958a8fd9fade1ea722287830485568c12d2fd14acd79c451540853bcc568ad1130f519e68b4e90f0c19494ead0a39294f3911294921548a79cbce1a0f648b0448a8c15d461fe5e4bc28952573dab58e9b)
(br 165
(k 6 10 0x18e9b1224f8a764bf453882a9d224fb044f94e21a63b24d6b70f62948a94ac72a613163c16be14ac797a9c45915a988aa558eb73588ca932f183292744f905af88b253251d54997b1d36ad)
(br 173
(k 7 12 0x304b71055189b4b8c13f54e5ba445196e305369f15945891a334d4155f116b725e456be82b1cd613e81274af828c54ea4c48ad254582b1d36ad115569fa2b4fd3d886a2a82a8c2755a7ea9c86adcd6c90b1a28a2c44fd28d7e27442adc44503a2a1aa7359112069d050aa49790842923599c93913e89a2c3536f3)
(k 6 10 0x568c14f98f4312956c0c519112727ea234522260ca50240d3a5243ace53163c8c5495a294465224e5214cd534d3061a4648ccd466c444898266a07294083ca5a94c0d3af3))))
(br 95
(br 121
(k 7 10 0x94931284b39ad3b1109b9dc0d0f0cd988449399bcc53b0b1e2226724ed52041a9676a99493f106538892a64b3b4de430d0f12752e43c788851fc9f9bc2d4a314a5254869e29ba1442a743c50a25a854ec2e6319)
(k 7 11 0xa514542c922da7c4c66e48d297a93386ce47ac3c998a52a66e13966a9486aa50610aa50f24299aa1252a9879ec628f5528815e93313b231e286c2d3e04eaf53b9cbd49dc34214a99fa4685c961ea30a18aa068793340d0f9489dc550314252c65e2099a1e592c6728527650bc4444f5419033d6724ee1ea986adc1f227e630b10f48d0a51c653afd))
(br 83
(br 134
(k 7 11 0x4bc9386d2865f4313792a5f0b12197bcc4867e182ad2ec429829f938a58c15dd0c82d6e5f111396083262a9ccbe16f514d304f3a7882a9a94ab456922c112243ade7e2ecad3cc2b34b8597617d373797c0c43de64851525254b065e3e5393cc92a733f1828a834952f3326429ccbeb6252c118e87ce45b8c951c54147419ca1f21a7822a5ba99214558f2f0c990c3e873b)
(br 140
(k 6 9 0x88cfc9f1119b8a5638ad222a5a19e72f1f2529e70f18a78c8ca492f16e979e74f78862a62ad08552bce6f0b)
(k 7 13 0x79a46f131c979459184bd825ba0c98ab4bb9dc54569764f83168a9f91810e94aee7e4fa742b529a1b1e5f1109d1ac3050e3796ebb9f93b3ce9e155315365dcde5f032466389f9834348d770f1032869e43c9cab42b29f43d424e662c1272f39b84b6b337277672be97cc58f0b1375da72878c943d464a56e454adc4497a43030ea5d93f2318e1769ccc66f0b0a19bc3d82f5)))
(br 77
(br 155
(k 6 9 0x10321af31e62ec9781cbc0ef0d40de6276f14448694a98c0c81c555a7f1824a4bd3ce2214a8aab41e2bdb5a5ec10bd448a952982f386a7c8a8f9438ad304f34f8a52b4c14ed8f0f)
(k 7 10 0x5d9e63cd16222ad63cbc31e5e7f1114295a4158240852c458e49d2f24a93a5ec186a7c116874e8834961a4b511182f54ed8f0f21e819e225f0343d8e3c42b65e87b1e324e4ad24e4ee1e40cc79792fadb04f313a1d8ee276f38182a55b3b63c961b4f))
(k 7 11 0x42c5294db28a531e770d216a4929508c79dc545da76878bb1525dbd44a4a931e5f3b8687aa7e16c105a6ab3b21cc79781ed528787860a946094aad3f8a52b456d2d0b4fc4452c90a1f3b8690f0a545a7e2214a7f182495194b41826919a54916b31152a7e16f3)))))))
(br 122
(br 91
(br 99
(br 84
(k 7 10 0x40d0f0c997a1f3b1124985922ac935860c3c9dc341d529a992d9dc55072b12f54cd71f0879eeb647e964bc86a0b6b22b539585f2574949616b309dc349dc5490c3e864341ee770f42ca7a77159c92947e22fb)
(k 7 12 0x1f64196691112214959f6894fb04858898790f9ca4220c1f91f2fb249f8aa546092145512166659f64fa57159482d6a9cac88a1f3b42eea8f091214e253d3b1229dd7cbe2452afb14f1055f428a3c3d0b48acc4350b4290b48b2e72a5))
(br 134
(k 7 11 0x2942ed4321097a865243c8d9ca1425e9707d95a3f4d4c59212e5dca64210aa511f59a6220d2ec99ca44a090f20c9f8289f43ed22144ec6b41a943e97a899cb04aaa5625e6d8a895a0b434ec21d3b87cbe420db2724e90aee22112a512f879d56910b3a944418b325cfac90d657cbe538851665541a3672a9)
(br 148
(k 7 12 0x4ad4ecd122a39762a65721065d0d2b5296625664a729505f95a9e3f0324250d1f242fb54865a3e992a59b110f666a5a2344b94252d04e647c59afcae57d474fc4c5290a1063f8fb1f67547d1c23d325088f54aec29afb47aa72b348fb44d2b0855094b41286659f695d4cae50d133d8fb286a3c4c17df72b4f9531553251e554c965d0caacae5f15)
(br 71
(br 169
(k 7 10 0x12d48a66623ecbb60c8498c2c2ec734ca764e46d0e60e241a9676a917654b06430f0a59c8a49d49f449692929ccb5324b5211329dc3d5212a6d214a9256989cc254a13690a5497d93150fb4ee424ee5e29e3e0995d90e4f11)
(k 7 10 0x13f0544465cbc2436b82cac87a228abeca38a12649197c0c6099245511508912226921e6499a609232f0da8d4ccec8884adae1e22287cbdf62c72f8189098247e7f0f176668bb14b0f54c46761b47dcb45a5829c96954c94a3a5e4bd31a7c561761))
(k 6 10 0x112c127244d9291242878b4c940db25a0b06268a88530622a1059996899f51f2b8cb23eb346915444539670fa9895a9d3e99)))))
(br 79
(br 96
(br 133
(k 7 11 0x4944ccc66e244a4d5c82b1e56730c7958792b26528498952a70f254a0e6e8721a434435468314d2f68282a3e5648c47c957e7dd8c479397d854a0e6e14c6723d7e4e5311f64c5399ba3c9ca9d22275052fcfb51c9ca4a829b895d061b13)
(br 125
(k 5 7 0x10d26e8fc548fa43051219b8a99993717e3f11063d25398aa234714526e22242a94e61b2f)
(k 7 12 0x42a4a8aa1ab314787a3e21ab397839accbf91d6ca2a6e2fd371669d91c4c31d218784158f1199a2628a63c445ec3d054348293986cce5e204992f4214cda2c16469b24288a1a82925879370f69d8983cd241d6872113a4788f26e6f1104dd0d1f0f4144ca6e4ec4e46bb08191aa624323898bd2654708fa4c8e2a0c52945f9c9534d2f4a0a725ecbe1a287530be2659b310ea8698e2eca9a9c860b2b)))
(br 136
(k 7 11 0xbf284bd13211e995d88abec772fc17cf6524998aa3d7a791322fc44b145d966999ca143ca524c83d9dc3c932bf21626f157d8793da3d7a2249c91e5908d39a65661643d9e43ca65769d0975f9761a5662f4bb1235dacd1e2fcbb25d32142bf2cc23cf24caf4f6cd1234d9337d88f858753d9214344d882cccf622c9b91a168f62887c54899ed760a599a6d0b26e252829ee7e8abed8ea9)
(k 7 11 0x59d1c26e72a4c8c2ecc7b5863d1e5628b4991c5495a47051375d89d5e97e59c2c89a2a26d7e2571543d135d889a449d598b34a466c1405547a6e730f0b687c56462fc4eace162a4274cd0f31547936bd10225d394893ab397a6495a2a17e1e17c59a1c59c950517e495671517e27567139190543495b1cbd0974849d5ebec8785f8692b8aace5e3ecb31672508a9e57a31df6599275fce616a3)))
(br 133
(br 96
(k 7 11 0x40e4a8f13747aa4b498e23d7e54ce42849d598cb2cd0e24b6914749169529473947af420d7e53892a63694e82ec6798a9c3dafe6e24b692225396965d4c276a7da64b6124a4e5312eca7328a73c9154c5433747a6432c7f14186a9c1f4a528287bd9468f20ac79584eafc24a9db4a3d7628c53a1a32cbf4e89d1f47547da45f9962947553b1e7293)
(br 101
(k 6 10 0x11e2645941a7463a1672a50bf23e7223d2245546bd036a3d3213331059266d3154eaec489394e863a24274852451e1d448a1d8f395284e9228f4c89145592b3)
(k 7 12 0x52afc5985f6497a8f14a5e85f59a7421d665f8911e57a152c52f5930d2768a852cec59a1e56c71155e9374354e1128aa9d8e10f39272bd3249959cbc5f898946bf17a4cacd3a246266622c2998aaec52afca789cd3ec2b347821d1ea9294b363c945d97e63843acca3a1ebf152c71694e95223d7a11f374caee2a2cc2a49d17c98a96a686afcc714a31d4e54cde722742ed4e5fa659b11)))
(br 73
(br 151
(k 6 8 0x4549cc441229b4c91e25715244c95184e9230d45596bd115446aa454988a931e43051530d958c714663c54a998f110b2548cb9dc3672c1)
(k 7 12 0x2ed1e82847aee2b2529e4e57e4c51e4860a14e23cd32b0ee5f9494853147aeca298f398a83d8a7a0ce61ac11211765e8bf52ce4a08f2c186815d7b2b324bb8ab2c5f99647d4e11e3db04bf418cb23d7711082a3cbf11ebb9293917f212922928f2fd7629c5f91f2128e731512b53a4305608a711ebd0f6bf1252ba714dd1e2869d5faee2323))
(br 67
(br 151
(k 7 11 0x8698e53b145389b20acb4ad0f2a4b0a6e4dccb6389db2ca986ce54ac1095c565220686a442ca167243492b1c8f54894aa49110390a2b2b4e50f4cacc3ed464e445c3c519832b4d88a9d49165894c4440e428a8c186cac8a8c186ce47da1b0f12982a1e86a4566bd04798eb3879392a61a2ce2ac9)
(k 7 9 0x454629155ec3c23d7a4c482a2a8f5dc9462851c3d7a1ec8f5dc448a89d2454a4c5154348693f8894f8aa7576cb19653c8f3d88f15305434419769cc5490c3eca1648f28c87a8447996a5a0b048985dc4c50582a72ce7e28c5191356d32b3146a71762831329d829d878a32ec9513644577370b2aecbd9294160cad1f23))
(br 61
(k 7 10 0x2ee23131395e9831f0879229b5e887a6d821474dc95662229dd0d768f22a6085292622264a314a2949251c467244d76445391539ca9447a661ebf1924789b63887a8c4dd0d4b84ca72cb47865a3c82a6d8ea56089125ca321a246069b5e8fb32cc926c274915295264887922bd4da3c9299664b1d672f)
(k 6 10 0x13b26d5b4ad4ec1272bf14e50d2b47aec26c1372f4ca9d8213651ce57ea512b2ed1e43c82a269111547cad46bd)))))))
(br 102
(br 91
(br 120
(k 7 10 0x2931704fd2d6725272252b312998d8cf3818a72cc9f08d3588d65bce0b1f17611fa9a449a92a991398b89ca548397a95f63ecb313229c835292b2d17e59af44a93f4cb2e1719081a0d3225281a0d4a263170cb989bd1f103419964a52559d1d2223492a64955d93115742d0a2157ab347d3f13)
(br 148
(br 137
(k 6 9 0x27c9d95c3597653d0f2fcf657d1f2fc7f24597630cb2fe8e959762233147d3f4d12e22d524ac7f43c8b5292b43d1a1ec574b48d11a65488329ed3eb3)
(k 7 11 0x13f1528681a76a72969dafc5a51a8b81a506a52662acb266446962459681acc29e8627cbf0835295248ace9625436a64a1a9d76254a51769914b332459719042d14a497e53996738b8cb4ec35a64a90da6128a8cd4e2a11e54d6685166bd87caca58c126482aa4b325446aa6a7958654948f25487a9e7641539097b488d52bcc98a45971f))
(br 71
(br 169
(k 7 11 0x23e96c3c65a763e57a87a5a27ca0c3e3e43d3b7dc54295e64ee1e4edf7112569388f90a65a44a923e88996a53188f9969123e3ee2255d3324596a53a89525a8f997152222d85b15d96a54c87e97c3a9221ec75879774f0a5456576349d7b19)
(k 7 10 0x3cc95a762949979c143e6565064b0f0ea4f8f95288fda4fb4cc54294d21e69f3c89f4bd321321a54af38f8a5206997dc441e74113f492567993e998284b6d69dcac95c951f8791f1f22a4f930caca3bee2a1f2a523e97a76992768f9157daa62361))
(k 7 11 0x10f16617f4365c5c2fe624b5f251c9ca9298d4c2f5f355293058a915294a9acc264d6f987cac4d52dbc9254b6864b44b93e46d24f9598bf45c5d89165d7e63130f33588bce6962a7154165629e764148bce44493252bcc98a45971f))))
(br 121
(br 143
(k 7 10 0x27c196a54b89b4fb042951e295364452e22c88945829e29b4faf44b93626d32494fd4452626d521972913b32e521273b889a48893b26ccb94a354a0814a61e828a921482a2267529492233760a6d3ebf08b4b91140c4b93f452049d4d836c4444c1596b1)
(k 7 12 0x1290b19cc5c4f97f0b088a7d1e12ecb1394ea6c9f05293e9b8787b27e228f5e887a6ccb10f4d85f1fd969d13e27d3f88a1f375882653f9bc450f0da4ba6c9f93f4792ecb5d826d3b88a16585375e90f087d8caf293c532a107b47aa44450f45cf62a53922e87ca51a85a945da5645d0f42ec64442966f0f4da7d7f25))
(br 79
(br 96
(br 137
(k 7 10 0x444990792364749046ace4695be4a4a3e22eb388a045266a5262a55cbd7c87e87b26e8b23065a6c2e2337141929f249432d16229d1170d34992bc40ce5eaaeb3085aba865647ca10e7431225acae7899d360339964757149328ef435d88519417f4732a84f729)
(br 143
(k 6 9 0x5f9292cc9a4151720a59d4cbe45d292a6258e693c154f2b0818a92b82881297293c62e3c45251e789bc791faa2917989454a60a7326e26a06469b)
(k 7 12 0x9b99c442668f4dc3c292bb47842aed4e2b294d8d66525372f11125251693435d94e21c889cc82a227b5994520b635f929454186531114394c1537230b3ace962349d1945f93729a1c5c59a6f0b21622f252ae47ca61e4c52982853cc48f4990b293151e31722b29508829cc949493985f4e91778acc0bf53879278aa3d7b2b)))
(br 126
(k 7 10 0x4dc7c4c5f23e4ce2f42c8fabb4c9234c4f71322e2cd17a488ba15f220ca74ccac598b38f891aec5262eb389a04465661f48ca15135888caecb33a885a335752511438428aa1ecfab1136bb2fd321644dc7cb31134aa8411142acec6899957b3705ecbd3317b234d8bf10ab308c97ea6bd95858e332f0398bf15a9cac28511629114cc8d768f)
(br 136
(br 71
(k 6 7 0xa517a5f20a629334bca2ac723929ec2f65e2cc9ba4b4799887afcb32f6469b0b31ee4a26505079a2c9646bb)
(k 7 10 0x53a3e89ac44daf47c94e48cf91f34589aec899330922dd5e624b88ca529b52afc205364a487c64ab8b7135d9254c51385acc8f8628c5a2c4df24ba642fc948494eace4a10651d3159a9439b1439827506b332c966e1f4b318a3a8c54c97b37166928bf52ca45e8bda493213249628a119479081599765fda62e4a56917e79a3d16267b))
(k 6 10 0xa72c64dcdc539155089b5ecad1f1365d97e26e7b20c7729ce629c859dd1f4e9e22ed6326c26cbb59d1c1ee8b2328e91c5495a8e2ccbb0932f536959776391c151f25))))
(br 73
(br 93
(k 7 10 0x979785892f2f95a0c1fa2fcac81a573197a6c60817e229797bec124be4c4a2c54f95882fc551106d1965e2fa852ecb092495321f3431258bd5d820578ba1649658fd11742e4ac109d8b8fd85b2d42bf13f22a3224b3b2332f8a891c941e4929f6989268b151f291c653a8f)
(k 7 13 0x4acfb0fe9b033cbe568f0ce47c8f2865648b2c275293ec29e0a94c7d2220c8f3e47da3e47aa48fa16a79c82fcbc50b2c3f62a8b8cb8f8913f65e9714a7f20a8aa3c3e62e9f91754e3e42d2f1534be0b1f7884a65f0547a9e56c113642d963f43fb2e563f41966e4e842d2f8aa74fecb41ac46088ba172b6587ccac8cc448c91742e56cb5292544465c2d06bf))
(br 67
(br 101
(k 7 10 0x12b22e45d0b95a94858851b48ca465eb322e8591742cde0fa9d9793b47aec95a224ac24a9d5dc443a922454b35dc665e3ed2b12f95ca4464fb3d8bb97a762e142b385af48ba560673fc2c5dcbe6e10b2f9458aaed3ab1)
(br 71
(k 6 9 0x256a7206286564ec91cad4ec107787a061830f48c8aa324e61e50cbe56bd1520dabd4d9117d8bd0ea5ea6e46b301e65f254e9113ec4dc97d0e227dcfc2f646304f9415159dcac8a92f92c0d32bb)
(k 7 11 0x8cbec204f197a1e9b21e62a9c4d94e40c9b13aa797aec314bb5392959897a1e9b06562a9c4e65e87acc5996220ca74caee6e20cbb1665dd144c4bb859032ce5f377dc444ad622564bdf6bd5988bcad4e2f453902b11154446548d0b5eace6efd087a74f14d92f42d4e25ca15988789d3c65e9b1174b942b310f91a2e274f18593d97a9e56c1)))
(br 133
(k 6 8 0x4dcf11964948cc4d7a9d0753da940f7113c488931929969d4c8831e27b1194eb2d4abf0c132c88a32928c12ee62994e837a5e4ad7e60a65e2a7)
(br 61
(k 7 10 0x9dd0d7640d11598878b35dc957a8f1822ee227e91387afc495135e9621e325123133ed663f4489113f577131fafb09d5db2d2e252a50817da4b0f2ed7f171432857a2756232cfb1f69b5985ea6c5d9195eb2c8c93988bed2e27681a32bb0cb60911122cb26d66a521e32d432cd761976353c245669b8c83ac650f7daf51f2f)
(k 7 10 0x5291f5e9768f14a5dafc6291f608236233908f62c3cada863c49d89aed3258a9c3f87db045d838aed7e99176b14b895a44cb176658bb7886b1773147d3a992c54e1293c532609969b05dcbdf665a5c4ec9b609396589dce50f32c989434e9e2bb4c899214cb58a9cdf17))))))))
(br 137
(br 91
(br 120
(br 82
(k 6 9 0x4fd252065e9bd1f0d6534fb4956640c7d942819fd06125509ec835fd1c2cd2d2851f22e4a05f42eae852f69a9f276858bd2163217a50a3e7b27e52ad)
(k 7 11 0x53c53c46cfd325492abb1317c8b3a78bb1ed3b14e4ab2e7ec9112a7a7e2ccfe8f84b67e3e52b7527e326627c92d2be9d9333142d944a56612942d7e6251d3b9f9297cd159621a7512da78b34367e25ab34fa169a1f259a2c2765f2cd0a27d424ee3e7b15f81942bb2529d93fa39477cb2e4a91))
(br 134
(k 7 10 0xbd2846d143152142161ec12825d9922161ea91124b8da224f98a8a30f987976a16088528315549f413e87ca4f98a8958f69f256f96089dd0494a770f54a944b95a0bb4fa1f291425ebe5822164eeb22b4a154c944ba0654a96425a5591032eed2acd0417a551d6c21d69ac911a2ed422be5f5e95f65be68a91)
(br 148
(k 7 12 0x29c5f14e4c95232d434f1830f14332cf98a87b106f91069f6089d9974f27665afcad27c1848da78832357f2b43ce610aad47c59a56bf2565ac8ad1df69f43caea508da2a5a284238beb33a8b329c5f32d4a25a6923e96a7c40ccba2be4ca1165d94d7d93b2fd7d0f47cae91)
(k 7 11 0x195f2428b346a643fa1ea10bb2827cc3d0aa717a6482b9e55a43c751e495be47eb25420a17c992fd0be794f8b32ec7c9ac7cb2d327d1327c931444f94292b60a9492865a4e1666946d643293e46a6459b264227c5d88d65d7c5a55f65c5e6214223567250cbafcc5f291))))
(br 79
(br 96
(br 82
(k 6 9 0x21a7c8a721a9b9490d78892be42d8f61a5372950d5c1ed424daf426c789ed2394c7c4dc20cf64dd15f221a83548fb1368d0f626e8e24a865311)
(br 72
(k 6 9 0x46c5df30d0516968bacd1b290757c862d5e6e1f317868516965d90b5794a84a59254a6471f2b251e86434f24d494c9542bd)
(k 7 12 0x770b6a71327ca52b314e09665598bb3bd248693a11abba288d28a656282da9c32acd0b110ee1454c87f4299566bd1573c48acde161e28b97c773da841f3115da6a4c45526439ca4a2c34f1928a48f3453c44686950ca55a2050d034c962ef162887a22506ae15d43292864a6ae87c8c496ae4cd42868993e4790aea1a292523e4c529abd15e31742839a8442bc57a9b)))
(br 126
(br 78
(k 5 7 0xbe3daec25df6bd2324ca3e5e87b166bd5da444295a3e442a2aa35f87722e4ca15661ed767d)
(k 7 13 0x2b4324f942b143ed2e1f29b428f948acc1369921c77988f98b8c514e9991aec2fe6217afb12db5ac6959924b622b30b32ee927b0bd92be62e2c4bb2b4222857cb14598bd7c8550ee53be62299919cc1f5115883d936a15f9763e4329ed7a2ec5895a5d95c1f91f444f6c50b31f49b50a3e26cbb88a648c8774c8cabd918629a5594c43f8f2308e68a84cacc5995a65428598f6995d9f4599765ea461737))
(k 7 12 0x1532113ab30ee5097a2cc9b91c5494a9412353aecbd09219522b34c8bd2ec50aa4599425ec565242e1a2151f2ec48acc29546bd4e89194aad26252afc26d5a27ea5c5d473d95747d1751c51d1742cad46b32ede32518a51529599760731ed7a5dd16420fba29dcbb03daccbba29f4a28b33d8aeaccbf51a953a2ec86b145fa955311)))
(br 133
(k 7 12 0x8317a60a44868a524502788fd0e63a922cb9facc4b47d1ecfd3053a222832cd321e29903ecfcbe9d65aec6590e1225db2e7e434f132cdea70ad78852b054e4acad0ad32c853c522bd22256a95667f1fa106994e9e213afd32e560f13da657609d88a0c65cad4abf)
(br 139
(br 67
(k 6 10 0xc918265aec7e9823f45888159b2c78b065610ab32c4fd6497c234b113a78be57609d4caee2213abb2c5fa2f4c9518f90fd7caec6497686ac5966f1363056695853b05227f)
(k 7 11 0x182a5146609963263ea707ca95824ad627f0419f299050cadf2c128ccb52afc5f8f14d87ca9c975d851532bb88852a9c975684bab43e536b117e3e5769d7e8f1078ced4abf2c43c55abd325462ec4094a1f2bb48a9c294f95e9213f55a97659bc5d97a4894a2947e9966fa782468a909e2275faad8f860966910c14d90323294d2d6623e4c9658ca95e2ad3f87314b293c44caed7e7b))
(br 145
(k 7 9 0x125444fd15a64c7c4454a1832987840a6576bf04ca454e788a35e87c8d2a75d92b132bb5f9bc5e84ec444ebf5761d45e96660a4453966c909d8884cacca760aee7e2ec5da745eca450915409154953ac10e64e885284bd0bda2a6a9d7cbf61e87)
(k 7 11 0x304285f248af4b118a2f5fa26ca3608454f91222c97d42bd2c5972b146538693e47ca8c8aac596c9262266224c5fa6084ebf48a9f299a184e9525f3d83ed3c7882fa74fa13a53b261b3f65aeca18b122aa318aa72edfb0f))))))
(br 82
(br 147
(br 101
(br 91
(k 5 7 0x4a42668a869b44a539a2a1442d19478afc7d17466524e61a91)
(k 7 12 0x94a328511725241cbe1a9112254e2e1230d97af44e61a17c578f92913e2e3ed0d97b0413b214657a20b1f60bcc2458224486b05262c4445058fb05e6a7139858919786d2142c8838ca7562257454dc97c352960a1c2465e4bd262444292339858b4a0b214451979895a1b3b2564367297a4c245322d2599cc2d828f14610a4650d4ea0e2e2167510a42d174ea0d26bf))
(br 95
(k 7 11 0x78c5d0b1064fa168f0a3a168f4e88f54899a173942854c2c854fc4420e2e0de8f85842e6690ce44c90d45df32b4992b3ec33ccc50a228fc853ec113b21b0b4190521a4e5e317272fb24b0b4fa8c8c86b16e2a272852727cb068a13efb9492510a9f10b392069da0e1a1d4215397da7c86a0de2b7)
(br 91
(k 7 10 0x1f25f1399dc3479c7c54cd654d3b2548a8f190c951612245cee3e454415230d20a8ad16568f11e7885b1e29cc7c9cc3496a727ccad0a276959cd212566d2158220682d152923e85bc4958b4a0b034190b78c3522a712182a2a27681a3c4f89f47a5481a0e522768f27c306ab2f18240d234d12f81ce61a47c4fa1a0b6712b47581a3c81a9a4f8850b7039c97c9da5a4ed2f81a0de2fb)
(br 96
(k 7 11 0x92921818f995a6c3ce568f92f28cf34d8a3147171554e434a0e1a2724eeaa838bcbdf697095a6d0e26c9dbec7ccad2615a932f6168f04e57b378592b4183899c349054450d3090d47ccf330d3214d894af51f285f69f1e60f327e228fa6c79cec4e67679a2e21b3b45df32ba2894c147cc3486c2d2223f6327643617393cc9d86f8590579cae42a7)
(k 7 11 0x12f2a443a164453e8f232206a748ab485a2213f1147e1a4b51f78a8c4e51953888a3d522629cc2d2513b5660b1f465e2f30a327df61e297bcc51a1c5685b42a7d362564ad468725656a4c9cc2c5a4f190892c860a88a3285bcc1c5464350b3ed0a494891f6714e92f414fb2730b48a7d1ebd)))))
(br 157
(br 101
(br 138
(k 6 9 0x12b949f22fe723e4da28f39639d421c8f2529cc84a36096e2a651cac7cc357e830b71432f948a321437a2d8ead)
(k 7 11 0x274c718ef911f15a79ca5824ac47bcc4bb0643050c14b6629c839cac31df739908989f32d48447ce64b0b13923ef34e88f12e832b45688f31e72fb15a1ede71f60c44246422a2c12bb219483986d498974888395b05f20b241d048d11e5885920d7e9d10628df24841290e4797f3331cb2c1083aa8ad29c834682aadcf932a46730d))
(br 95
(br 121
(k 6 9 0xb12342365254c8d2c6430513a24d8e23ca378c2c1543f9093729e22129369532113f484f6f182c7c2a6228292113b3985c9478842bc6b206941b06521955518a8d216f19c92525290a0d530d)
(br 91
(k 6 8 0x3ed0d3da17390d2436828585b21a41642732ccac2551e07f216dafb94a1b0f1154791594881a3e4a5641a5832924a5452195a1ea9092bc48d42ce61a83)
(k 7 11 0x18cfb47d0d21a830f942d1e22f4313a42a168f0f18ba8d072512624d0b479294e48518ea93d8a90859cc35062163dbee1f1111e4e4f94989312685a3c7da4a7b3a92911e3d947391f221a8d1ec86be62e85c94468494da6f85846a4e8651cad0618c869ee1ec1)))
(br 83
(k 7 11 0x42c90c165686bcc21699216496062361b3948b1481a2a23d0d4a423f0f479412361b39429214e5292730d48adc958f3948a18cd39a0898cac456863ce3e95ca48fce65e0c71725e47a4c87a56b721af33489925686ce61625c8ba1f0d1454e61a8a90f9ecadf2c1)
(br 125
(k 7 10 0x2644bab4a314615b2f4b90f25290ab48795b1147af42f92213647c3e2228c9b23d5ac722e5198e1072f28d2e2da9306963c2d1ec10b631916244be43c81a3c1667227321273294897eda0a990830c5672c71211530f979159cca442d1747e72f14a90320688a2a878c121e8509190c0caaa72a1c54af29112456524855240e730d22e81bc506b7)
(br 77
(k 7 13 0x2228f4ac4367288c3c429e2ad08f276429c90d78bcc2b5e223d52c50878194f8b87f2ce81a3d5a10e7989bab50f3ccd32906f79a1ea922e45e1ef98682ba3d1743cf38f83e4fe931463e4fe24d1e6f0599791a454479030f7ca1e56c12564bd118789b8f70f608c13c4692155ac7)
(k 7 13 0xa311127a799472b4bb048782bc550f94840c6d90d64a8ca4489412350b39122545469088587aa61ab70799a5521ec3dbcc25f293e487a1739958698f8ad2464aa35e87b0379a434a4e568fa8d8242d0f4ac1ed0b92bcc48a1e21c495052ca4e56c124278885c94de0b634d0cf6ad63845a0683079da52f81c9442d0f9e87316d1a15563c544ac3cc32b18e459154e4a992939415154ac7d6e8f))))))
(br 101
(br 121
(k 6 9 0x7346439a648b8c785a324348cb1e728523225b1f43447c2d6e912326390d4651122e88a3441ac49085f106631ae730b5fa7490a162848d888a1868991335fa5e8fca60ac1)
(br 133
(k 7 9 0x851255fa744797ec109936863c550a232994e89960cac2662a60ab42dcc78b88531d0e2be4cb1cde4852d0e642a068712596a651e911212fcc7af8b72bea709d41afd4f8b86b18e6f0914793f23d8e734c823e6663a149d304638de4652d47a450f39)
(k 7 12 0x91608ad4b98e27241656c121aad4986d13a4ac36c0d828313986a329143cbc6384ccacda25f1521a31e33394284a63f0343522b71822757e252c117e9daa87313386a14125624b97e9d1330f9afa32c742982679c82f9eca71f681a1c53b041ed8e39add2240c2168a48d4d33484408e6a709139adc29cde15d33264f6c75687ccb4245f3392a694843a8cc79cc565717)))
(br 121
(br 95
(k 7 10 0x10b230e678c7c39c45030c12753788a074b182464f1428c150896a1417cd2f1828c70c13c4d34d1332311b2981cac6089f4291f78842a7cab94f2b8689f8889d0a7494d2f18b9214451f48d1711a6f81a6c6084ca4c47933034e9252724093925b194e92d6397d0a09621539224bf2b1334e50a96c65e30b)
(k 7 10 0x12f459039589bd7d2f85a9c96885cb51f39a72132a78191f0a18c88ca166734a9de2c514e21485cb49fc0e561cc82a068f3c63eb716e2072b4188fc1511435362071f0d29b2428688540d1f4860b2b42d4ec1))
(br 91
(k 7 11 0x1158895f41460c46668f91f81d6c2861a889115f95716711978b32fe06166c7272b1966f18fd2c8c8c188842c65110bf03978f10f14f9054897c4e52278a563e214a2a72913c44e58e25b3978a544e61a50c9ccb50378a0e2efb10545481c348aa522161a639790d085868a73998e2e4b460a5b1712260853d5d0b0d23e96c56a72b1e2928c73c525085639e3399689916641a1e222fc63cae070b)
(br 96
(k 7 11 0x4bd3731c450b11f4fa170524a4ac8378c5c42ebe4391140d2525685a9e2f391065f94e45d0310345cd2ad10d45eae48caecce2252e3e9f4d897c450312622b114fcddf655d0311f55ea6a795ca444495c164623c83272a726cfb22a24e0b2b9787da0c95a9e2e20c8f106bf0a195a9e1699)
(br 86
(k 6 9 0x9f45c4fa2e85b1c22f394f845e333963a1481a2e8590b2168f5990545c8bc7c629330363a449484989381a1642cfb8bce44f9672924881b1d32f1)
(k 7 11 0x82c8c10e855997f0b21645d0b11f40d8e06548c0c8543cbd6645d0b5fa648b8bf4f88592a92afd2645c5997f0b22e85c965a3c5152468bce491c963ea3047a74855997e2fc8cacc45c7cd156628d7e9d1465f98e26efb94c553e23ca331c23cbe53851a7c8f22e85afd069d06321c469338ca7d6624685a2e5f5fa167311))))))))
(br 77
(br 152
(br 79
(br 121
(k 6 8 0x535119bbf4f1222a2a1a788fd42afc4a9194350abb0514f153c7e0a4a4206cf45888bb2b4c525699a161ac1)
(br 139
(k 6 10 0x214428e69498e78a6431d0a214c78a8c72cde2ad0aa9569221a571ccc748e4a22a6929250e4a48d4e79568c73c58a286959f673145455432912b53c3448d4e48e4ac72669792babbc50ac1)
(k 7 10 0x1377ec6495c541668524ac199c444551942a221e2ad0aa42a1a8ab065221418f4b8fc546090b114c8c131d153c47e9831116660a142b582305769382cbc25532214c10c5608c13f4c742a662215a60d1423f2560ca4568bf60b1c2ce4a56895d5d1f60bc60b23)))
(br 73
(k 7 11 0xa09e71f0f34ad39869e263cbc65906214c109d92a85e6bf0796587979895a768b92579b2d3ab10c105f97b2d3a24a454f99d9e622b2b40e5e9d479150da4292555d8247c0c1b532415824951f232ce49606f310a6092579836a7597175faec9d90549646274859789122a3c60a4ac3dbc5e622b2b979fd961159d9e68b87f25e8f829a582ad)
(k 7 11 0x7325e7ca04608a75dbc4314f9204f15397f230a76092f5992f23d768717e214915987f07f8b888c943f9a65ec7569ec788fd29d8a1b57629d8210a573c57ef311f7e8cb8b8f607b264da3cd15e615b1510efd062c65faf34088acbd1725e24a8d5fbce1a10d455170958d4b217e732f65a1c658a7a1c7f2fcf28cbcd3ab1)))
(br 79
(k 7 10 0xf182a1a243375150d88a2456878a64ad90925214b126442af4ada2c5423d458aa1a17a8588be424a8fc15e2222949f29ccbe1a23f054345691a234ce3c8de8a20a46942398ad3cd1450c36424145ec3522c1)
(k 7 12 0x12f0bd4bab4c10fb4ad7aa317b230de4a45d8bba2a327da74f10cb9c8cb5dc365e2f481aed1e871765f878afd3224697aed1e28a3496297c555a23e5fa2e97c559611e5f92f56ccc92a2a949054be1b211179591143517415761a55b45245829316212b47e8a9b9e2bd4b88f9181de224a4f182c7d82f3)))
(br 91
(k 7 12 0x24296c2d1911e5063e8b8a723cfb0f353c7e0b450a712ecb8f881ce447e074d4c4c17dca48c94e658a0b2c79c163e45c8b9b4859318ba245151f8194d8ba5df6f109f13f4d060af53e81cbcbe17c97bed060e2bd21618df62da145e8f13ed0a89105428575eaec751f297a7685c951e304449f2f110398864c2e0a6d538ad2149894e6d11a348758f91e19293234691d48f97a5d970d)
(br 79
(k 6 7 0x11f3ec79a9c216f9478a779aec7d84960a89216f947af49592b8291717abb8689baf4a785879c163e21a23e0abd47df6c1)
(k 7 11 0xc13cca3086a625f5d90b25e519430d60b2c95a3e2b48bb045d90d60886a8cad5ecbdf62ec21d170d72f86af423e468594a65e34c3526ad65a5c658859e692c0c49616cb5d879aed921f2609194359632d4687125908a382bcc369827c8fb51889305970b5ea3c78a1a40c9bc2c94c1442c358222e494da7caecc512581a164ae0ac14c885a8ccb13162bcd92a7)))))))))
(br 135
(br 91
(br 82
(br 125
(br 71
(k 7 12 0x184750a60ae6d1fcb6cd11524ec127a851397a95ea9358571322c8d36509990a3296d3c2d90a57ce59a830c327296cf50a49d52244a90c635a150e3042d8d6a922a8c89ccf652855f939475152064e62b5510a2da347ca7265059ddca9a075bac9534dd557c87ca16722147f3ce932d4659a710e21864254a2a1c499668610f948bd4549225b0ea35abe7295)
(br 99
(k 6 10 0x239ec870c12a4d64e44e4d64489dce5674951939087598d6a9589344ecc349d462cc6b439c4265521ae421ae2a1d49110e6115230a2a471ea3d4af549ae7295)
(br 50
(k 6 10 0x1112649ca52444db15099aca26a28a2c9d039093748457d641675b38906a30f59ba524dc83ad9f2959ca4420d4644c9ca0cd61ec7f5fb0444906139599fc44a927ca22444af9ca0e6ecd)
(k 7 10 0x7cd151512740ca9419153f8d7212b63592221cb12fc6b42ce41ed2a598a930caf3d5061ea90d3caf358a989889112b31ac53e5a57a0d9b1b19a359133348e242914548aa1493b04245ea4295e2fe77398692f09f3893b41a8c30539429ac6091342afe5257))))
(br 137
(k 7 11 0x4eca0c95053e422ed640e7647466a2b2f2428aa333b32cdc819258f8cd2072559ca47c9292464225ef98a8a71acbf22a1ad0af960857ccd1f0f54195c579ea6b54c3421af93d50a548f9668cd53896a3e7148454bd4d625a851f2cd08e7aaa5671b15e508c12a5ea40c3e4c31512581a443e522cd125819eaa9598123653e68703182f512260a854eab)
(br 83
(br 102
(k 6 10 0x46c59c2c1334355c0c348f9889114e52925af92c8449cd62525394a49691af942cac8d8ab46e221a4b38591b08e8dc2d0b192568d9499d8ab8191b11948aae171f)
(br 96
(k 6 9 0x10a49d430b1870306b4158623cab93cac8d9562ad4221c9ea4282d3d2b47bd45fa0b1f24e9d891216722fdf30d)
(k 7 12 0xd242d427a9cc86c9c47cb3284e686c0c85a762ad0b4ee2245c54958d626f0b20a3593785d6c7ccae4e2865991e8dc667623d1b7a894a1abf11e30d274ee1b2f4162a23d0d1664ee1ab121abf25654d294364e435ea6b9ca1449d4242925436064b5ea3d4a12428ca531f2427ca53032067a90327f1d8fce52a515211ea992068fca60a91)))
(br 95
(k 7 10 0x8361cac8fcec9da5236894c943fc7d9a47c216872d8f737609947a9051aeb6152f514959c7e764ec61ca494c141ad9af9959cc335e6152f53d89c952f51ea1c4958f96e761f2829059d9fc82a7661085b58717c9ae560dac10d23cc30cdc9dd84b6a9057419272d95335a16168f1824285490ac39589c90a10a5760a0e770d)
(br 89
(br 102
(k 6 10 0xaca521cc8f2ae930508535be4399570b095a367353ce24294f20c1067342cde17192764e4852249a1ccab23ce31f2362a5562ae0653c4666e732ae1725)
(k 7 10 0x454911172ae16a910d22226e858cc2d0e23ec751822d8f0b47c31d0b19435621fd0b22a2c5531f25254c360b3b22a5492d1aca34be7212d9ea0a224a997b1e9206b9cc3454c6d0618e852072110b3910e518d71511e29e6b558a3216874144490e6b63aa64af5))
(br 71
(br 102
(k 6 8 0x3faad031532ade62ae07432871914956e763ccd64fd0355c7c388bd216d61ac2bea9cf50b2d7ca072b)
(br 74
(k 6 8 0x2652740c4ad251f3431ea57ce4c315119a183ce327c9865a47c819d43e6861f26f96986729123e16e9e1eaf347c37c2e722bc28bd4d6a9)
(br 130
(k 6 8 0x10d0a94191b92a92f518240d27908859ad5209f30aa4ad8cc639ace31f09990890d652948a2a18729608a4bd53b42d532b)
(k 7 10 0x4352b286216f396886c9c4b5eb39608990e241bd5533d13f40cc73d8f5495561eac7358819ec3ce7e81aac9688954a5e4fd03acc2e6e1ac7a87d4b4a99e8c12a485acc2e56870f554927368f351d0b438939b454d1f7aaa4d62566b4192b56c218f61fcb74347c4468649e3e50c369532b7a9ace321))))
(k 7 12 0x7ace4b1414cd1e685d24428855088d98e8aa72852167a885b1d5ea923685b3513250cd2a532468a9215127109cb1e2a11d9caacc75491b2ad9a951f240ca194823b3435bd63640c2b8ff3b1f228c6b9cbd61a2a50310d81ced2b0e70b0ca950f98a824a849dd0d0d42892a235543552b127e8190b166564ed1ba1b366e83)))))))
(br 102
(br 89
(br 85
(k 6 8 0x872727724a6125a496228f9254e5ea6b54a3492a0a4149ca524d8f87541525819194148c9d57a14f393e5ea91)
(br 71
(k 5 8 0x958738da4454e360d21a4b6919da9c7da76235ea4ecfb3d51220a7ac6c1b45d1a48d2dced4ea9)
(k 7 10 0x1622c53e8520a7a9054a431d7e2628e768910a4b5ea828a3abe631ee261a47726e7b9da4454c9cc2d82468259190f72989a153e2148d2424ee72894a54621d3b0f989939466771b2068fa369dca52265256859534ee3610542ac53e0bd3d68e8fc6d0b11d1a6768583acf48bd4e36a748847e4a3a9ea4960a9123635a3e4953785a355273)))
(br 96
(br 71
(k 7 10 0x1eb534ec7aa0ca9a773706b29ebb3691b29ebb2ac942d9121053696cf54c82d8d6871a47542a9ca1a5647c772f44cbd69e2f42f5223cc0454d22f59caac7d8a9956024fd034051f4ae0a13b2bcb4514db057aaa41eb435d8f523e7ab0e3616c630f242b0e569f)
(k 7 10 0x899ac3b8d71f146112a3358a33ec2254647d3f133b8225eaa30f989a64a1a7d061ea990778fa448f9ea892154f1b0d2489214e5294491320c4490abf4f86950c94c7c1a4b2415298fa4494a154e65089a663e01d692a9272798fa343e9252587cd3e26993b8591ad1f07f8fa454eab))
(br 124
(br 71
(k 6 10 0x21d0a7aa9c1872b438c64dcf54f95e9517657af4272bb4a9032f48dbd522ab2567d89395357becaa1774f49caf4a84885797495248af2acb5ea99)
(k 7 10 0x3d69f1b2fc8dc4c3d4854c92b2b25617a9f216999b8a29eb2b44e36559f4265ea46d03236f55397e4a53717a7ac6c4aafc8da067aa9e575509baf445d22a7256993987712a5e932831118ba9e361327712aa755d0c11a488f544a8c9ca548985566696a6a256727757a6636fb))
(br 138
(k 7 11 0x1f68fa54162a9cad0b449134ad1f1f489a566b2722ee868f90b20cfb374c9cc958d7290a72166b0ee7d4c87e9f51f29c899397aa3e6b4aaac184579a44fa32a0a72794a8af1cc5f9e439a244deaa7a8ab3ec7a4bc8e92152519a9d0d766d4c82b8d67b27d528f)
(br 159
(br 68
(k 6 12 0x13b2829dcac3d439c06173723f29113578af4dc9cbd506094a0aaf4ed4639c7ca0c4cee0de39c7cf553c6c1a4bd202af1c53711af58d8af3d8af15e7aaa4d68f)
(k 7 11 0xa723f2923e7a8ee1eaa712aaf3588d24442d5e7aa54a941c6c11f8ca9d222369da16899dc8ca4a82aaa7aa9d32730958f890a64828ea12c92aa51a1d52b1f3b8912554eab18629c414f55494e738d85264a8c88d7aa657615e242a4a35ea991e6235eaa93594f1dcbd0a99292aaf55a3c5493e06b4a87754c6cab898a95f855a4434a54998ae35aa51e7b))
(k 7 10 0x6b2167d8f625a92c2c53cace73714e95a422be021ae4a4ae0a8f23e4e521505f6478773d49929ce64848297b418993917b4154c0ee514c8835ec855f1b23e478579458fc863623cf60d2a3226a92bcd729))))))
(br 122
(br 96
(br 62
(k 6 8 0x2245646996aa446c80b1c3baad12a30ee282890ae358fef989886aa44bd132bbe506a108995cbb418bf4786b0d6a31f313559372764869e8340497a3a7cc4e3699)
(k 7 12 0x2790ea710ea911e19d1254a8432a6440e42439214ca729108f4c83d91e3f9072128c418ff1321a4795687508ab40c90a6449e1af910e51ce522bd1664194e264f98989982832a1b1311e86afcd227c15d06a123c82a9d8614e9931c54a3d0e85))
(br 138
(k 7 10 0x7c8da324f942a84215f29c84ae5ef910ac9478f94955623e7da2497b258e9511d899f288a5e143a3a77370fb9b93725687532864244d2f1cd0a990519c88f88a2615663a54a190842a3c5986b47b1e5ea9)
(br 124
(k 6 9 0x14f47a7295057c6d394a98c23d2a50a1c8d8b33ec7dcbe729924e10e55cb67a899138d8bd5465e475472a655a548696621df653a8c2bd325e95b4acfb43cbe7291)
(br 89
(br 84
(k 7 12 0x22c22ce66b0e6bf21a4755663a1c968871ce421cd3221c35aac0d75b42d0ec711ba393d41616739285598e871ce221561ad8e8717e739ca345f8c74391223c97c351b5390d31c859ccd68512f2aa0a44e362028f272c724289aac82a271ba390144e3e2373985896ce44e58e50d2b55d243998e831058fc04414998da1a55c4cd67d)
(k 6 7 0x44a8439a645089cc6d328524a8092590853a07214c82ae07256492f24297a1c14f3b8d88763a8e7291))
(br 68
(k 7 10 0x2a6992422bca723e9521ca39ca441ad3723c4a94635b1e5a23e35a54999ca14909055250a11f4992846a7a9794453a6f599c92b47d3788aa45592751881bed1b1f7532ad5e52463d0451a5e4ace50a1572d404a0af2236a1c4c84418957d94f394892524b4902beb31f92c84ac94641897c354e4345190b43b1df63ed0b4bcd7390d6828af8d86b55c45535b)
(k 7 10 0x254a117a4390612abd21d1e20a8f64a4446e2615d7e1f447aec639ad0e444952227d17e2bcc7434d68582889a1c951acbf3aaa411ec95265a5ad2b46c29c50e928f4caee4218e42d2f47cb51d18e2ed1f2512f3cc8691f3bb088f928a746c8f4cc8421c4694321414e61ac79a1d0547c45526d))))))
(br 97
(br 96
(k 7 9 0x42a0c4150a8f08abed12a30a34488fb1cd644d0d4b446c4463a1a8541aa43d88921c43a150d3587513786a1506125246423c9d451492d64d68547a8447a06206918f91b4a43ca3d4219435a0a8f12b3e6ca9dc350aa7)
(br 124
(k 6 8 0x89ac47e8bf44e2aa122650886a52a14191e21c43ac54e850fb9ca523f4565f72d8d8854545790b393f51e95)
(br 138
(k 7 10 0x7da2486a9c1f5431e4a1cbc8fc151ead14e2146d418fa434429f745090b1df6899f512a90754387ecd4b14185f9e46d479114a4869f43ed7e4ae5e89d150aa11f63ee5246442929349432b47c2be72fb479374ad1f1fa5b51d9cbed8e95)
(k 7 11 0x20c20aad578fd50a3c43552bf15d40d394883cd05a4a2294cb49d90dacce50a2850d1ac2b8e637a9c4a4751f4aebf54a2440c91538a758929484fd4a8bf25229294a14e6a721a832424a8fd95a1a2ee4a8f50882a2692a6e86a0c82a52416364161aa724a9487990f612152586afd526d))))
(br 87
(br 124
(k 6 10 0x24442a849510b2167a9792a8f0a2955228a85191e418d73908f438575189935d150a46d2afb11b4290d8a89ac6c4aaadfb13)
(br 138
(k 7 11 0x10521a2772f47cdc359052555618f052548f9dc7c4ee1a27685a558e4343e90620c6b4ab1d621324ec88a3a3ed4d1f37142548a91e55a8311e63a729590bec3f5769d8a11fabb276fb9ba524ed2f868951124752a4ca4a2548ea64897e9dd5713)
(br 159
(k 7 11 0x101474ad91d446361427b5da164855342d1f3709ba14a98d9562ac4ac2e3a3f458a4282d24488b144c049c9fa959d89c953214143aa551e214a9474d71f21a1326b0fd2a68290a263643576089484ef1b9d835882a4482aa4ef1b24254c34f61324a96515341449dd5713)
(k 7 10 0x47907394466f0b21a4be52fb11e48539868778f8429a44aa4420ecaaa92a557dcec4a65a25642929fa435294f92981c4c47e061d447ced292a8775588f2427754e3611b419e442a8df63f442c04c754cd745))))
(br 137
(br 72
(br 89
(k 6 12 0x4ec7c98c518fe7b26a82aa482847e6a929d5055485155da0a2412682a94a4f942c343a8f94293b3e4a2ca606652360f71ba391b232fd0f646c16767317a8f8a12f6ba5487ed150549606ab)
(k 7 11 0x10d20a869dc9b9058d9562a61a6d26e4ee1a3f501484a98d9565149dc842f48fc1636494a2a161a55d043ba4a2161a509457dca6b6892524d5054a61a5587713e55af4a15da062031b2830d0f72942b04266065e8c13f66a4a84ace74546c819432908750c350af9))
(br 62
(br 85
(k 6 8 0x1f2a111f7e8c1818998a8a3c0ca154acc1b482a249aa0ab3548892a4991354cbe62a4d51526af9608991744c9cc504f98aa25fa77)
(k 7 12 0x22a7c8f76b0a959a2b3b1662cd32324b33e542fd1159d93b0b39d976997e8bd276276853d8c13e47cc55f61ed76a10398ef159d8857d9769932cdc1fa8915f4ec997eaccc126af9428c15d89dc04598ef0554c6c3e62a1453a90a8926a978ad9dacca0c543b90aa8c155226a215f2a10d2a0aa5830d))
(k 7 11 0x4548aa142156650b0430485538fb182bb4c821566fb1ed43370454f942d0c3586b42acd321764168b43548f928e0ea790d63d9f285a2bf542730c14288551915214c15088194275176538d68554c34548929dc92acc177353bb051a2eca91ad2a5e8a93048ebf542ab)))
(br 142
(k 7 10 0x1b4589325090b54acc5090b2ac35b1d1ac10da599f3191625086d2cd52285830d132508889d5527c8951528f132548fd153394ab1e2afb10e2551e2563e2848f119434dea70fd4ac7cda4dca714681942fb1fa1fcbb4e5f6957c881a3e5523e7d9d5824ed2121a92854a8492c0cea8718e1926132a8d6691)
(k 7 9 0x12920a2171f28455af64b210bd4595617a8f12a51c7e1624296a7df73908f146fb2a9374acfb9a853a1c1ddf653a8d0a3ed431f7394abe4518fb2847da8d063ecee2ac2aaf475156874791f2154e2568582baf55617695af5328f25286a9e0ac1))))))))
(br 99
(br 122
(br 96
(br 85
(k 6 11 0x36a6c10e3ece64251a747c83ed041e4fb3d28e72911433cca19e7030f3399e88b2447d046e3ea195cba9d3164213b3bc7d468908f9acb34492125a28a1c7941536a9)
(br 97
(k 6 8 0x4550122a07a899ca742726b4151e4e53b41536a51464387da7d060793dceca3a668741536a911e409154e47928d1223e794150aa7)
(k 7 11 0x10e79a2421d129d13a4bc5f8f30b46cea82842c6c8b79a9c5f90e29e0a21c892158a4e88320a5f21ceaa91054d88b12245a9c9d95f17f3b9ca0a8f858a307b3aafc54c153e28c4fafca77993b2729bc2c9789b966769b0b5a669b56e5e2727b79836a6c429ec5b9d89ea5af926f3918b4985afd0ea5)))
(br 121
(k 7 10 0x29c10b43890bed868911e485f65f9ed533f1375480d6a32555339153217d824485adce54e4b52111e438a721cd61650b3912d7d89f23c8895b16e72878592512a753d84e52da4939ada4a8735aa57ea5)
(br 81
(k 7 13 0xb32fc4e4d67d9664451b1660c62ba057f399da0a27246acc2cc7b9caa5930b0b3ad8b395821672c92a676272b385a1c2570b20c88bed524157e9f0893250a9c9f229c958a91522a893e49dce54a3eca74547d936a554b0c283254e456e72a519257d394451254c563eab)
(k 7 10 0x294193152950554a7c599151ad0552c2c57890a74854154ac309d6194a09d61abcb313b48a96722942960a9f54847a5eaf20aa520a9f14a7cb0d0b1b03ed0e53b0c59a2aab4e8979430da8f43843a767b5fc544397e243433da7421c858871ee76bf9ca154a2168710ec320a9f17e11b0b4388dc153e8f0874e95617e752753e468559ac8711abf23f05529ed5311))))
(br 97
(br 125
(k 7 11 0x2429d2727ea54292855192ab127694ab456a3610e35d16224a52d485e6a908328695568fd2b5621634907d476729551c542754610aa358be426c8f8888579962122ad3cd2a1f48508579d2442828a167254890bcc54c46ee10b397c9c44b5e6122af9ca5546a50853c952528754544daa4a5908a92726512d389274e4a9a4a94a4c5546c1)
(br 143
(k 7 10 0x5191147c2c4151f1b09ca8e161fa9cc2c735393b0fd3ac2c4fc151f3f1fa272fd4a9623f546444fd82c8c14eb17e81933ba4bf60b150ea54956538a50eaa7286ab358454d28f1569d9ee422569dd244e4d70b1570151848a8c92a029b1015694a8f10a145af94c6b0d68547a9e0ac1)
(br 83
(k 7 10 0x8da1454abd031e719237012be81842c6cf328e770d182428f30f2c1aa8850f2295154ac2d1e25f3b86cdc808ea798a51f30d9d91155d0c2a4d220a86ced0a0fd9d9a447c0c9d94982a164640c41582255fa6925e82a162b2b)
(k 7 12 0x9dab4b1236af15a8a835aa5832b0d24dc4dcf3112466090b8a915304ea359a44bc64c162a41582855686b4dc414d61a6172b5293b46d0b0d74357a3c465fa0d2c1968454c195c150a25627556c12a48aa0aad20aa5888fd4945693b4bd82a3cdc9797735cae069b))))
(br 87
(br 157
(k 7 10 0x4e6b6a7052ce6b6bf09914739adacc8a90a8da22f92722c50a1664794f2f8abf442939518a556c34518c9272a547911121476b73941451a0a64962fd3d8fd26d571f017d4a7b1bc41a1c324f652ab6724dc51ac41ec8f28cbea5888872545190ec90fa449064aac5fafb)
(br 142
(k 6 9 0x3f4296b688c2c4e6b62b7395995b8193940dfb2514656c3456d324f8589234abf55624628eb73915948d5b9cbf6171f22a14a6b8b91526f113f616fb)
(k 7 13 0x10123e649054fa6c3f52591d6c28d223c91f20282acc82a9480b2453ac44da3e9f4289f2c486a3f0554c6c7e9323f456d624da6451eb691a2aa38faac4463e14a6b8bbec2b5362b5f60a53e5f6a34bd110a3264485328f8a81ae3ea313243a3d4b258589294a8aa8d5727)))
(br 142
(br 143
(k 5 9 0x2726083db043391e5185fcecf73952c2c2a6c17d83aa96169f15a88879609fa13f9ca9546ab)
(k 7 12 0x42c9b1831113608755d0cbf6090b5982fd4af3adc0c7e925444fd59862bf5f22722b6bf29de72d27223d531152c64518a57995a17ea560855ab42fca752bcc4a53952b06070d062b053e2ccc14b5034888893251ac41eca358be4888997eacd0e08b23e42f323628c4d91e4f8f6bf609391394a93935aa4524d6c179cb460c0c5f85191e43cecbe152879bc454afb))
(br 147
(br 82
(k 7 11 0x86903909f2c115214647c2e3e1364790d43b060621cb12fc4ec7cc5df685a8d0b390a786cbc1528f1395251e8514627c82a151f1f8580e6995396910f3910e5b47c2c60aae072501ad0ebf85a3227c53aac09f2da1d1f0b9585191f0b8fc448c8854654e4848ca14a4cb5f6f3)
(k 6 10 0x80b0497a4648d3260aa4225524555a0ad889e48286147ca73ca149588745e86979a5829f22256888dac3bd0d82ab13e55901919f21dd1f0de79a16a714e8fa7c5385f07e6b8faad8291))
(br 83
(k 5 6 0x1bc48a64ad11e45b0441519434de8527221632f3)
(br 95
(k 6 10 0x10a7b10e3da3251cbc23ca18751cdf6854384648717df68523e2249997df6a93dc44434f64350ec121a1ed1e4850d10d42c650ef3)
(k 7 10 0x1827997c4e49c90af32fa8c28d05869f68f854983055587dc44ada1ac143a6c7d8a98f90526e871371b4287b414874c8852455a4e4446167da3f4910e10b0b379c423e852a622274a92447ca16859c97d46b31e6139958c70b3cd464a4a94ad1f8282a5f71126e5b13a3aa150e45479aa52a8f))))))))
(br 83
(br 97
(br 96
(br 66
(k 6 10 0x23c7ca04929eb2f0de4e4f9288eacd06b3d423c65aca7af995a1c1be3e5648947c144e65e4393b82c344dd0e828f34ed058f897cec8aa221953d7ca1d0595847d2b4ee0aa93e61b65)
(br 80
(k 6 10 0x359d45585947c4f6466b090bd66a4863e793aa3c156a4a428a9e4ea66a247a89119a6d5283ca3cea8313a257271e7032a4ea87)
(br 122
(k 6 9 0x49455c842ac5b3cce5151594e63646d1ecd08fb351286aa4418f94e5021a51ea510d0e228a3df210f030c6cd448752243aa1d529d)
(k 7 12 0xacc953a8710e1d59a8910288881244d620489a1a1a24446d2966a263e4d26e0cd4490f03b3a8646c66cdc2748988d0e0222443c0e2686866a7481a729119a3aa263e5b11f4890347d1e095ced1e47e3611d1f94a449488f9da164b636896684569228e528120c5da06912164ed0b8a86b8183ac85055da3d5a1fc9b12966a448292b35a3d4a69))))
(br 124
(k 7 10 0x434f50869448742cac968af9c92d2bc1e66a2765af56687ace444b35462535721b3b13b8ccb419a759aa7296bd50b1b19a1eacd1eaa34e91927b2b2568742c441469d2ad1b8984d13b4a9a4514f248a8466a7a5150e27b459da1656fd)
(br 138
(k 7 9 0x276bf26ea1a572f41485927978bb2ad9a0f2cd1ea9d19a82a96228f12f4e8ce0d29519aa14451efd10a19c8f50e428985dca4a192b47a1b3b979112a48544c47c7e0aad2768588290e4168a852842b51e86a52693d656a3)
(br 145
(k 7 12 0x3d52b4ed054a51b13b334af809ea2569ed14a49932d0859ece48286b948a155b364a1e4852744e9422ad4acd88a3c9491b8293921a7ac6d0b9f929b3864a7494a142161aa911194b347ace656a30955591e40c254f240abd3a4e5224a48fa4b3942882a148d1054291a5154ab42ae4a888cd40e024951327b01649454ee72fd)
(k 7 13 0x85a4f254e5034893a66a3c81ab479a761e737858b18da149d854c1636244850f23d6169d03b8db351e3344299a7f21d464a447caf2160a0d3597a881d0455d248199b2992a3c7a92995a1a928cd2a636a30a127450b351e252cd28aa9428cd10aa97ac4466ab219b2b4ecaba491f40d92fd36835a74913344ee222c48cb35058da1448ab54b3f)))))
(br 85
(br 102
(k 7 11 0x254a5244255f2254f248bd41e64a88a8452479918b123e2a528368cf231eaf91153e6867f07993a3e221eb23294888c57abe63699139272f906f7c9e52a1f28d5888facd2246542119589b44787962be532fd10e4782b90e79509431fd3a2167ccad1320a7cd0c8f4c88d929829394a49b1f24a4a68e82c0ca11329c91b7cbd522c1)
(br 122
(k 7 11 0x2562a790c9928b3326729122a649662ee22091599cc3cce4bb8da6448d92f31f24c8f3314f229642067a0a3b5746e2640435d64acbcd0e282892660a139476372121c1b5124cc16fe1421b54b3d1e66294b21416cac1)
(k 7 11 0x5898a4642ccef138ebf4f30ee8187527cf95090d0f91e4eaa18eb042548aab4f22b53a2648ebf4f9628ad11d90a269d60a6c47513919f24fc89c8cf9648fd40c40c8d7ec4d661251d50593c7c1d64ea12aa929258ea264a51382c0d82910914c98a1230312250c9c2aea19e73d81a1c9389122c86a1e07211330544d82a5)))
(br 79
(br 122
(br 121
(k 5 7 0xa531453cf2bb13a1e505458852730d4d90d5d94f10a3ca6e36c1)
(k 7 11 0x21d0518a82c6c246162cd055d8a92ccbb888bb2cc630f264953058da3c44866c6cbf19ac57c88da449d59a644bd3a1e4cd478794090d28e97a748f3189d2050d24685d5c215024ea1b2f1239596185a3d0e4bc4da0485a5e9d25685a3d3215297c34495618582fd4d27446568f8294f0b71312127acda7a26631368999a9910a3351233532214cd3c8752149b54c1636c1))
(br 102
(k 7 10 0x129414a525685acc26f0b4392b8bbe48a89d18b117ca6491976958bb4ac339330b9bbf45da1610abb4ae521dc8510b2b1668fc2d3ac12523e58a1558214f445825b828f95ad2b20b5312780c8d768f202215125294f44d2d16262c45f2244488d28f0e62529cc5e9e89a156610b170772165a2165b8fd3c9b44d831b)
(k 7 11 0x3e4a92b48aa467ca14f3081102795683ce3e8112982c350ac11f22141965a50a1c7912942c1582911e65f895a1a50a1cbf0d30560a9452966608b30bb7ebe6323ccc186860bcd0b8fc742955a5ac40a6cabaec4168624e8b26cbbabc8d8226cbb1f24ec8dfa304fd1822edfaa112226d824a50d828f94dc9d7ea165e47c94a0a508c196cbe3713)))
(br 121
(k 6 9 0x47c43ac63a26cc509bada9ebb0c54e5224e552c97ac8c475362eca489b9ca048fa9e15d371b275eac12323d6722147a90a9d5f8939ac8b1322069219672f511d9cc3582a5)
(br 67
(br 96
(k 7 10 0xcd246f5036b351e69246898aaa75eb1d0cd9591313a47bd6462748f13a47d1c42a0676f920623e562069d2162623c35a744dcddeb2f0a7a3dea474cd18a50bd66f0b21a4edea4a43d50282cee82434f58e92926e94a1b031374cbd65e3d4428b3378594325a32bd423cda584ca5b28611f3d11ef596a1a850ea4b51532a85f2a5)
(br 126
(k 6 9 0x1673724b4508f598f92cd3b8cc74132bb6290a21462a64e6284c52cc8a90b2f9b84caed3b1312b4c8999b8af22a7caed1ecd)
(br 81
(k 5 6 0x85acc335f2c50a90964e6768586ac44e49191ea96293ac9)
(br 76
(k 7 11 0x2cd77032522fd3a1ac8eaed1f2311e4566f0b08a9f2bba18cd9589b1eb2b0cd3d4f92b71d47aee46166f52c44293a2ec9d31462a3d9af99d83d5528f0a647cde17111f2959ea1f32b4291910a2162a54c4c454a98999b2b948f91222cd0a651221f3133d50a819b8c92162d8d6bf22a44df2bb4e885abc22a7cb34b62cd1957aed1f2f)
(k 5 8 0x26ecd15e42c595f87ac8d2b42c949ea4b5294e6333b59a943358a244855982eca97ac8d928f)))))
(br 133
(br 82
(k 6 9 0x5fcec2fd2f4e839b366e992b48284b6729162a3c5f866c7d3a14f7aa4e6b1330547a6ec1091274e69c882bd50a23f396089ca149905730499ac93f9cc7c4cc659b1b)
(br 102
(k 5 8 0xa3448b342c6c2255e6293723e57a8caaa6f2f25a8fb053a11f37cfd233e4a7b063699)
(k 7 12 0xb323e26b1f4e5254de4ec10b38eb2423e9d518274913a98d1e28c855888dd3c8d91b92d6c5f8c7370da44c7c4151e096854bd1b3792128e3ab34cabc549052b8de414811531b5184bdf25992760cd488a731f10a4e89ec8d2d369122fdf22fe2a4dc82a3c9ca458257222314b39c8a3415821b4f94548aa4a9ca5eb309d25b06c20af9caccc18d9bd32f5)))
(br 139
(k 6 12 0x60c9c7cb24589153e49da36b34cabc8c82cbe65658b343e6568d95a46c7ccad82a504eb3646059a2a91abc4eb3533435d84ebe45799b0115a60c367608566c043255f0d8d84eb0460a96566f)
(k 7 10 0x49c97c4cc524ec12361458a60a6c4e8bb2031b59abc276b64bd8a26d825d95b304b38dbd4578c53067611a7cca53623d762b6f58db344e897a370542840d32916284dc951b668416765b29e939ac9b60a944d8855288546d9ab1))))))))
(br 95
(br 97
(br 126
(k 5 10 0x12543a8421d7a4a822b47a4a336342c4aa1d428f22a7c89cc8c899f63ed1f153e50e9d)
(br 121
(k 5 7 0x253494953709ba52cd5090b3ec7b54a1c1ea7da4b4709f85cdccea5)
(br 81
(k 6 8 0x3e46909d7c9118aa04a50fb948795ea7c7da76515252023e4e3395e92522a9cbee52571478a8892a60a0e2a5434815e82254b15256cd2a65267)
(k 7 10 0x19a892bc252cd9187ac2e2aa11034d9279589d26e8585a940f58a9e43cb354248c4f90f1526e4f94520d0ef94e82f4e29bb34859f642e4e26e6e9d5288a89bbd59aa126e0cefb66a9422c89a390e2baa4f64949dbd494bec42cb4ced4a4ecf58acdc7a8f58a9373d50b24e9ba172b252fb5299c4964627ca4a52a113aa98aa1d0b11))))
(br 121
(br 82
(k 7 11 0x7313685cdd52205820999ca1413f3940b044dd473991ea97a84fa6c4d90b9bc94fb6699c4e9825489b1493fbed9b1713a6086b40c9bc4552214fb43486cfd039d823ca13d840f128eca4d75b13b0b09fd1622fb66842d0d429370925f3ed3b390859846b479374953a86aa5ea87)
(k 7 11 0x92a1aa91526d48c4f90ec113a21d320bb90a84515374350ea93d82ecf29f2649c9329d0d65d93a4faa6461762ed0e4dcdc48576869024ea7d82f509d95c7751841cec4ed464b0f5408fb9d9ec1b5524ea1e7e0f52ba6c4e9292764a879187aa049d1eb37608495123dd4c4d8f737246a35e8bb099285764ddea7b10b26e4a8904e903377ab053ecd))
(br 79
(br 122
(k 7 12 0x10b1f3270a53e64e23c571397ca75332f03d9e426d0b4154aa94788f09b42d1f152cd332514222a990733daf4f22949913315428f907943a84bd0f6996684154a8f5489398c4de1642a1c3caf49390e994ec4428e711dd3a42845a7442cbb93a3c813a93356c5d89b266bb4788b40889aed3b470852b93a2149d5dc8cb9ace4e8652ce8f0cac52866f0b438bb0ca177273aa3c66a049d4c89917686aa60ac1)
(br 102
(k 7 11 0x137050b04f989d1c80a27332263051124abd8091144c44c960b5b10a142fd39911305024dc39905308f3252470147a6c9b923439152af2317af92b8a3444c10bd97be4a9a5f05ad92714360947179992710133b04fd20b238fcac829053e47b20a8588885285fa3e5321d4851e50520482c943bc4c4e8479a47942c0582bb096a1d8218b394282664f11408c14bc3ba8d3b0b)
(k 7 10 0x10548d153e4388d220a94a161a40b048885ec2cfb4e87da171f5192b3ec8888fa764b0b42840a6c8fc2c4090afb60a9426cbb7e860c944ea961613a50cbd110952762afd03ac9d1752b05f71d1052f44550a5493a999788528448eae97aec82881628812d69195d0a9b129829477da95820f67cd1c5d8bba3cdc438bba3a75fb13)))
(br 67
(br 96
(k 7 9 0x4299577133d489885c95010fa404daf547aa4214659292989a8489a0247435cbdea3d61620d254051323a7ca16f55da74ad8c68190d0fecd959030d72b9190d4ae2e40c3e4ff2b09b16d3a40e6ef525220e727cc36763d42cf497aa4a9d1117aa4a0b2f50b6c59ccde16a5)
(br 126
(k 6 8 0x4951345d4708990b2ed5e9932cdc1123da46a16692342d5e8f1767d8fb2ee262061f4655da663a9d)
(br 136
(k 7 11 0x115514f226e7966a84a91ea4a4509f63ecb2736692954a940e6fb1ea85cdc3d92b9793b7dca54a8510a4bd9a454809f69b9ea85328294f5978a585a1452b3502990794c879214cd508cd0aa7aa34c55481d461166763ed5ecd0fb3d6724ae461d67685a1481a567d9254ae4620e763d43d6733785aa54a8f08c9654a50c8a9f24ecf942d4a1f33b27f0b7aa0d014c82730b52a0c7cc051e9d)
(k 7 12 0x26c4da94214d62f5365dc8c153612154b0b25622a59c0d76136670f25151d3d4dabb08d66ca40d68f5da76462a447a753785844b353919af90f22ed9a3ec62bd5251f6234c51adeb6154a3c44e2a44d154e50a3ec95a265754881c94549772b66ca45293b2ee2a3361615e3cc54cd7c89cc5466be5eb370651ac478d6bb9288b2ec259767d3ee262f47c94b03139529f2f541a765e99))))
(br 61
(br 139
(k 6 10 0x4293610aa35e842a2afb28b01494428f9454af374cabc222fb4962a292fb1f686ced0a43552102fb2770d60a9488a021f22967288a05254068a9489b284992966ecd)
(br 59
(k 5 7 0x146214a94cbd49bb342a4850a9214cd9bc2d32af)
(k 7 13 0x15242a6c4dbd4929f67aa26cd19a334f5496a6a288533652af4c8af142f50fb5191349542cd5e82be3a45485304a97ad4c89a4b4523e92a267dca54a226273157aa644ecc6a519a1538a8fd9fa655e0a94cabd3b52c2e6e571363ed5e204668fb13242acd4b29436264951d14a4cc4c80b345e932f512544e8a24b1320292b365347918af0b3668329669957cde1667)))
(k 7 11 0x929769912b3ed46cd2567d8834c92b6083f90b2b3ed46a50c152866a5e9919a3d4a533672a314ac1408c11326694a5324e669ea57cbc3d4cd5e85790b1752a8d3a2f422b255868e4566e1157ad1c8acdd7aaf26e93a951e11eaf19aa313a1828323e6e13a8313aa36690123f2524a8f0f5a4a4b530ee3e47ac551f3757a6424a97a748526ec14189d92b3ee2e9d5193b47a94af0b))))))
(br 87
(br 89
(br 67
(k 7 10 0x13b132bb0a39d88597bec4950a285fa0d75b24abb4c9cc4edf644ca2bee5e3ee222ee4b291420cb4752885a848590b40a950a4bcbb42c9da1632a449da16a17e90b0fa4bccabb4ccdc4ee730d07eced0d40525ad854c444b512fd2b72f7d9252f4995d8a51fa8e8a5accde168f)
(br 79
(k 7 12 0xfd2449d1f7211254cbd45d9379789b2ec1dd3a5150b1ba3c4c45d0b2ec132449de8e8bc6d0b05040ce4c28a8fb09151e7248d5751d0b1b42cee216fb8ba8c508814e89b2b69baed0b0aba6f0b338249f26354d0b3b9018bc6d0a1766546c4de168da24a17e90b10a409174e91744c6d46cd)
(br 139
(k 6 10 0x20536ad06f42a8c3d9224e88123280a4a494f69d6687f2724959a9d1bd46bd092c6cd61f69ba4a856689ca4b1b42c85bed46a51f69b8bb42e4a414414f67cd160299)
(k 7 12 0x4090aa329410a6b2751b3ba648986b9099a4e51149492a031ba38a31fb7715a92d1c7aa4a2149d518f59090182892d1e269909d51a0a3f626bd3b8fb20489c6d0d4de5e7b19a55d1e27a82bd55712552b363623c1ed462759abd125a993a495018da64ee3366f0b))))
(br 125
(br 139
(k 6 11 0x2169d43426577450a13d9464dc954cb3419aa39c8cd19b397e815e434526ecd88c542753728b1b4290d514853351146c46d6264ce54625446e6e4ab3532f91463585f2553746d9aa5)
(k 7 12 0x5e85781cdc4cd1e3249b8b1ae8cd40c443366644a2afd3b9373f60612944c954ca6e47c0e5e870b121c993baa615c66cfc132cd2b88122afd439de6f0b22a1eb113f66e12d564b1889fb3785842ca50d3d48990745099216525292928a997cc9c1eaa2a15f33797a7c2f41129da52574285eb351f112525289f15d138aab66e1194e52952ab64e27c80a6f113f50ec3))
(br 137
(br 126
(k 7 11 0x3e52319248d3261891a4489558919f29f4d89b46c254993262aab33d1c81a2a5d86b2ee8a55a1c4d976274f622a7b2ee763e48aa74274f67caee460c9a0c548926af94ec274a15dc8c669192644e93250b262a9188a8aac944d1d567711b7c83dbe65e21e7622a9b07ba39dd5737)
(k 7 10 0x67094d1d12529371423c9ddf29f1f2c305721d3a59e5286891a6c1e4898a99aab92890d5d472144486193f477cb3636a322a0ee9d4a64649c91a6c51d9a775593f1dc44a7c2529a9dd9af98d8819153e53e5722a818875d9ae5e990ee4854a27cc38a84d99c5e87b649de46ad))
(br 143
(br 59
(k 7 11 0x54c7a9ec51a423f4a32659b0b2b2a28a37a9faab0cd0f7478d91d2229c9fb3b05d47932cd558a346c5196254a43112728ebf446d3251b36173f066bf40a34766a64828fd4959a4aa3c496a657d7751eb69da8d57151395187aa162a557252567a515625160b23)
(k 7 12 0x13a4e6362948da659b0b146454cd4c881a649533aac51a16c3066a649199d5644455aa71506766c8d3e9b05298c5193d48505648a35e95e163348195266a944443cc96828ec549ca4e54a2a1fa892943caa58a294448f3155e9650997ea4a9cc5454933232959a575584fe728a99b254042369dc84cd2bcdc55a168ac9d868f))
(br 155
(br 71
(k 7 11 0x17a5d3341eabd0f55e9ecf222abd4ac2c7ea2251e729f9f21ea9d95c3d62a52d1e4222b474a8264a592a76571ea15c593f4ee8194b4766aac456423e5153c88a91d2a4fc92c0d9ac313f6187ec0e7622a9d9dd035589f92f81c55763e4ac9dd3f15992c0e1687)
(k 7 12 0xa90fab129430d0e669629d186588f566a8442d3e618b130c45d129f031d1562618474fbe4a58da144387b5e8454f985b353efd0c38a94aad02859a578182c4997cb362e264668997ac54888fd214cd8dbe53e07d7cb347ca2a142793e59afd02bbd4a3c94f966a65569b))
(br 77
(k 7 10 0x2ac4ca7c28a9387ab368f255592513233556f54353e04c9ed9aab4362f1524a3243d8ae990572ed329f7a87b163470f6f549c58a4f1727e03231038084e8de7792851c993bc955646cad2a68da46fd4f87ec04669772524b1521a7ebe62f4f)
(k 6 9 0x90a0a772469d925247013d89dc5492a0286c8d768705dc56a62ee7ec31ea3d52a1326d254cd10e908a9264a5669649c9527e99b359293f0a97a99a93c8e02ab)))))))
(br 137
(br 96
(br 163
(k 7 13 0x2927acdd1f4a43d512471f646d4246cfb5e87b3ec214cd2a48f1b7aa0c2ecab4387aaacceb30d2388348cea147e5220a853d5022f4f50792363e7a99d569b115214a90a92f6828294932942cd3d8f57d8429531b286814d8432364b13a1ea0a524ca509ed76454bb1847aaa4309529b132948fda4b355677)
(br 151
(k 7 11 0x4a45050b0d086a529b42952434429535718abb2f8c52844b62a54a0cb3252215029b1662050d4daeece87047a2808e8526e92fb948a14a61b272929492910e23a15150f64db34fe20c9b2367d98cae1ed7737)
(k 7 11 0x19d3727136204be870c247dfa4d9ea1845266afd669dc2a4852eece9392909ad657a969597aa936b9b91f1761d63a94a849babb0c55cab0bb43a043894947cce50545ab95d3622a429535b47c54aac2ba6c5268620505abaecef23)))
(br 126
(k 6 9 0xab1475e9eccd1764d48faae03231565e8a0cdc55a6ebd8c8ab28ebd2eca3b0e931510e0bb4c97b3717640a1e5e2acbb91acc21d7655d6624655aecee2ccbb079244ceab5092f28a9bc557af9)
(br 141
(k 6 10 0x294f92cc7c9dc428bd17af997cdc202bd489523d59a2a45897acd448f552894a028523e5e9ea9d1eb21080ca51942b35662744a68a8517a7ab35f347)
(k 7 12 0x4eacca528f150ae13aab26cef230c510ab34390d828c51f642ace522cc8cbec13a2ba15f7291f28ac357a10e852ec19af94557a21c5da4567290f55e8897d9669d0b32f5f3374c91556cbc55a5a0ee59ca59a48cb317a5d9669d11f4493259aadeb25))))
(br 122
(br 96
(br 155
(k 7 12 0x4d89ba389b7984da4e8aa24990eeab1224caecbb2111e176f342857224559dc2ba0c61a2a9385f30d768f5e9e4a189b23e661565dcce8e26d2b9782b9769b7982a43ca152d9e89d29485aca3e16871561eca9aec408f23aaad1e264bd3cc408f2ab4d885a64508ee1ed1e4daf4479431eceeab040a6c8388bce66cd)
(br 147
(k 6 11 0x156caab21683080c1480a8e160ca2aaac4059a4060abba18518ab19d9a445012ee0b53055205465060b0b95a3c9185a64a154851e60305a99024161a24489334c555a6c3e5499792fa2a1afb)
(br 67
(k 6 9 0x14724a51e02ab0611947192a02bb10147a1a1c5569b1761d485859028688119a9122556b305f20e1a334c5102448eab355875156794cc80aaf0b0791d67a88aed1f2b)
(k 7 10 0x61cac959571f1863ca0b0b19ab320a2ad9a9b121619018f92f7d8cd28654c153623e244cd59aac0f3434d90b2ac9b3ece223e9b80a3ccf471f646cfb139adc7cbe0bb5e9e4274ab46cbea307554c1451cf35d91f558f32727cd1e36cda787909942953050f98d8612ac81a19532ac55902f38fb353677))))
(br 89
(k 6 10 0x928a39ca4482a14479564e4f922636cd0858285f51820536559532ae6685c449c92d4d5f31b669dc4e447957254888f28d9a2ed0b2463ee5f454350a87)
(br 93
(k 6 11 0x88cac24b23438b9bce6e7b0099a3d0cf254c84525413cb351e23ca911e9d12b0f34347b36231513a2568f669394b43bb3636f9)
(br 94
(k 7 10 0x1ec30d277991e890a311f928fb47d3788a3cf315079a24999091b26c8d91f9194a7ca3e72910f39b8908f64c9471f3b8f93cc90a6490c45f6484731127cc9c2245926687151124bca31e8893e4cb39143918a1c45f28a9e51e9d1323d92728c4c8f737418f30e6994d84ec8c4c92b3cc544ae4a8da248d87988be51ecd)
(k 5 8 0x11f2429c887416228909ccb488c151ea554b140f2cd47851a255227482a1451aa54ac3)))))
(br 102
(br 143
(k 7 13 0x11e3baadfb1509bb15e62b71b26d6246c909533ce6e9b5ea244941fc739b8cef34da942d8c38d8404ae791d5560b625ddc79d3c4091b2044bbb8f34069e3ce4eab3b8672a6770a2d9ceef31562ac3ba05e74903b8f35382a521de361dc7955c945e87955c04a9857205e7374db04558acc04fd8d8a3858ab26c91c1492c2c5160254e929bbf4ceb3)
(br 149
(br 89
(k 6 7 0xa7c2c858fd142c155a1c3f4c185cdc2257a50865274a4a05461d47f05fa4a05825dc80be44169292a950b17)
(k 7 10 0xa3938a343ac4518a39385290b4bdf2859baf440a4e30c5ec2e6ec114a46df22225ebe53217a88c542ae225557af97e8a14ccc51fc3ca05829b1f2284a5618a14dc88c9c43a4f5b1869b8a4a2a9cc464f33608a9c9c92a2243ccc448f2809fa1fac37c95d7a4544050e4064ec120293be5768f))
(br 89
(k 7 10 0x26f1b23656c42cde230b05dd4e6e8dbf49988d284855d9568d859236692368982855ab6157119bd644e57aabd3e172504ec948287d224754dc6d7a276224944d91f3342c2fc6d0a54d170858ba5a1ed1788ccc468f99687d2749c8cea3a2e8522e8d88c6e8b01)
(k 7 10 0xa517655be45ea361855628a8745443a4ec15dc945e860c9d5624687183275dc0446df2284c5182ab0a96285d5e9768f0ee3042eaf460aed1e454c155d0e4a05ea14fda7c8c31622f90bd2151e2158a2f446aae86c180a6c6097a79860a64f30a5304aebd8d84c9e6b1142c124ebd858c10bd7ea22f91f231583013cd3630cc11f22230160aac2747e9d6662ac609f261c6caebd1e68a84a6a70160aed1f37))))
(br 97
(br 125
(k 6 8 0x147150bd8891b51be42924aca442af44e4af2751a94293292f54623d01253490f2839383a842c45e6485155e9e66ec1)
(k 7 14 0x10af929411e4e43b045683caa4a5799433cd2b17b1b1430b60cdc2b82baf6362f45e92af908095d7ac15589524a80b057642c48c88a72f93051555911454f928a10eb2c15da1c2230160a2a1425eb05117cc9e5642ca53e515093af48585976284852f4f2c19b90b4048da1737080cad0b60c9e3e8f2422160a53d1f7e94a4162a10b113f5f2156794845d90d428855ea1c2150e4443caee4e8fc15829b))
(br 142
(k 7 10 0xc53044aa4e3e5254350ebb043a958214ac522abb10ec147cdc2c4bb7c8949f30d60a6c2acbb7e8c1142fd92a1ab30fd4456213288aedf22a54a25e4dd0efd2744bca396a456615a62a6c8ba4ea560bec26d824a8b324ec1166a55184552355bf4f3295631f)
(br 82
(k 6 10 0x10b2564dd1f85a3c54a6c79bec9589cd4d1f12b3785851a75062153602bca50d4293b2f3cdf6bd1054dc82c7e164dd0b0a385cad0621c54a53054d8f3106bd47df6c1)
(k 7 12 0x4157a8548c8895b1508588be42ae0245cab203233ce7a3ee5e0e2348f2ad0f38f956422b65dcac2145e9551f010ab80c7c8f8ab80d15291295d9538f97b0d82b0412551b14829e6bd448868fb97af5f210b4165642e6e4dc2ec855ec164a2149694382af6028f0809569492986af60a9b019cf2ab90855d25a99e69b0791c57aab828ab42c7751c7c3c8bd23ec551bed8291))))))))))))
(br 121
(br 95
(br 102
(br 139
(br 120
(k 6 8 0x12b27f25176495370313f4a92d4e6570b14b4ad464e57a5b897304aaa3e894fc043149550851a5d7a262954c8995b8955244c533211329cc754afb)
(k 7 11 0x4c5112628fc85010972253e2a53952933252029894996a044da3e294cb0a535c9432d4a32d3331819fa12d0d28d528cb4e89347c9d32c85f62741cd1aa980d144c62224c9b1365dd1452a627f818cb2ec92c45019083d9126092e1ecc125ce69f097a4a85fb3728a98a4a8087f404cb2ec15d321971f52a6e0729))
(br 143
(br 91
(k 6 10 0x3fa94659010ca65c164224ccb81ca454903206a93692e1fc61a430540d4a8f10520282c85035488d11a11238d24cb90c144c59703529cc4492a32d030a3449830b4c83fc2d4af1)
(k 7 13 0xc1909fa9b10b448d6389365e986a30ad92af15189495c2bbc5360daa35e89b32c4dc043993680996c14f93151529136524cb4fd5d0b11e414e7211364fa16f11e3035299c2654654851c15014ec619522a602fb1e30b44850a4c9f609dc446428589f6592113f0114a18a8913136a64a92bc0d3737099a48a52a454d24e226e4a658fb1254dc973b11a9b14a4fb2c9b996fd88840b0c40af49f2a60297))
(k 7 11 0x15252a4a14a7f2ee428728a9883ed4699099479615b65232cf1929f6a5252a990c149884ca1e420cb43cc5e30b04ca744c64a48deaa10ae61aa4499313fa960609b1cc7b4fc84528c16284fd1e1fd42a5909fb2b2623158210e4324c399fd4b0388840e4b6924a98ccc224c14c53e50bf61737)))
(br 122
(br 129
(k 7 13 0x13a4b929368275971d436ae2a68a18252a1c3593665a5c65a9e42276858972168765a958f2f1399886193f9ca744baa61a2a6462944ca4c24d825296c1266d50952528574c8872644ea4d829b0a752b2c609310fa43a5d32bb90cdc505395154e1cd2e1379ca9449b06161219b899539526d0852754ea510215d42c11862ba5d371f)
(k 7 12 0x12e608f6495371f252136993042de52a98fc142763e14a296729d0be43b049caa66e30426e599ca944faa58f0b1520fa508a13c8bb4e89b1ed53111530d9b8949294ca5c63aa424898a74a59c95260c365e26ea913b9b8735489b4ea5c29d3aa514e1ec9b9bb044b8e66088f12a539cd530507307325cec9b4b983010a51829b53c363f21))
(br 97
(br 143
(k 7 13 0x29c9d3f89b4b95710b6952ce410aa72de5612e53a74a94dd144ba528185ba25298295985889206a71017da5d3a21423497959f67314e4ba75532d2069b8bda2852881a85128f1292c52e53a02819cc5094b0d3683d8fb4b9cc3d87b4b94b0d5488926252a9c974ec844b898a84b714297478475f64da5d3afd)
(k 7 10 0x4b90a8f0692254a54bc490a4b0313a78c2c4ba428289723a9d7ea5214ea514a56d2efb17a1ec9750bf5e3191035487f4cd2e4847893a549695150b0353c3424aa12f45e87f9dbc61a464aca1499aa42a54b2188939069226b298a14a91424e8da44842da4959fd4af18581e4a93164b451451fd361534595c349289d1e2a53fc2c0b689ad89b23ca71fd4a98c860737))
(br 82
(br 120
(br 142
(k 6 9 0x14669232a125e9bcec92a731f12b24c3fa862e0a1b2ccc9db1e6e8fc2c25d524c8c7434859371fa9c0c4392e25cb78f8bb9c4a5a5a9ca562efb)
(br 157
(k 6 9 0x4e40f631ce52f2f07f97c0c24a472265e12a9292c1c6f67b2de3f0511924e6e25d251193fcde5e8fc348c89f9fd6e4666e3ec9bc349bc658f0b)
(k 7 12 0x7f17d1f142448932f87f4e52b17044a7c7b2b2698b93749442a9e5f0d13e4865e254a70e64dc963f0505396e92c7d1734886a3f2b24a25cd29b97c0c292870fe1fe42a729281b1e5e10b3331c63cb66e17c265060d2850fe41a652628c7f1333f90a5f3d8992150f770da3f8c742a9cc18b8852dc3fa553704b3fa9e3f0b)))
(br 129
(k 7 10 0x63c44163799bc84216a94a5219bc944e453c865e183294866f0d1214949ca430d0c195996c797a2e23cc1183294e63f1d08f1ce4a4c87f31c97a17692348b9259b98f2d42845d068e91d63ce4a8ca4494a732e4231e3a4dcc785a653a0a732e3f2914f0d23e436d290cdc53b1d8331)
(br 144
(k 7 14 0x18e32d3b170cb494a721d3a07d4eb2d8f0b06d3998f0506125e5e272cb9bc344dc54c7e2211e972a43083099697478a68e29296e539b4e71f26254b1e0a27424ccb4e952c78587f24d330c2464c11b52e54cbd3708ca5d969b86d53c7e1b3b2160cb4e87f1829339c5df60c14b9532f0c14994265cde1b1d)
(k 7 10 0x4a49d4bcc709d31d962969cb2cc118ea98ec5c65a4a1827f4cc62b1c54c766e14e3998e850be92a762f1124a978494a7a9a163f05092c5d3a0be4fd0e9d10e859b89fce4c11964fcbe92a158e31c45d378ca729d26e63aa63a0ff3712b9fb1e770b))))
(br 77
(br 152
(k 7 10 0x24a53c34132f18292586c844e91978bf42844eac50e4b860c34f12754f03139929961e265a8525339252c52e304f1485111624e9e2fd1e24ec0d4f1f13e54d67628b3bf6224861a18aa10c560a9c1b4d262af44384864a6d2ba642764ab181cdc4dd25428854953a7d8959088524c9baf4fb7883c58aa10e6224589e53a78c960717)
(k 5 9 0x11f40c4de422741ccf24e92f377e90d0da4e5fb1f81c8c264aa47c86903174dd8ac1))
(k 7 10 0xfd1fa9098f310a92ee022ec9d2a6222eccb7ec8c4690d2a8ea42cfd62b043c4c77e8f18685889924a8d4ecc4c181cbc2724ccb5034e84ca7496aae819397da55e22748d11a5520275315831712e609e23053e1e432d8efd5883cbc4c150886a072924b39032d560292a653a31c92c0c478f131eaa62c044954281c34629251d4c563c45533f))))))
(br 99
(br 122
(br 84
(k 7 11 0x6093e4150320ac1979114350522282a7e7e22286a369f9ba0ca790d21ac90d62148d86b0e5e25e3164ec14fa9c0fa34c6d0b11b9b9ee9a1554b505a6cac86921888958da17375281265b29e6b8290580cac4450593a6f1b2022566f0b9fa3c183214f84860aa53064e2430d44496c2c25b592672112a4450ba4c154a8f2228290585a7e7efb)
(br 96
(k 6 8 0x20a27d468313a938896189f5b8a4a4e6b52bec1129f9390d445214149f90b4150d979ad4acb09f8d89f9093123a82d3c82a7e4e294c34144c64f0b4365ea7)
(k 7 10 0x4488985830d130b9ca42951929108193193a7596ab25a20695485272f81e53ac33252e40d1b08db0d3b392022552f85cb449c97b0d3b2144a9c8190d42c979469d06b46a16721ac9cc750508544a9212f35a1453a76730b969051392488f32cb24450344a7642a5)))
(br 97
(br 125
(k 6 9 0x48458a172d11e4853f1112e6094a0a4c650542a951e4b53f27236868478a9296932109f23d4a27d532d8585193ab12b4a2aa4a4a96233f)
(k 7 10 0x82a1a4350a1623055a4146b54cfe221632d4343f8ad2a43290ac14fc466e83090cdc819ed5a1e31925b051e30d2164b60a8512d95890cae4e9bc4482a5e4b4d69bc0d4a8f21a889113c498cb6161567f23e0620682d3c858a5306229f25635889296168f939194348286b4c61686a144c6561832b35c0e5ea7))
(br 82
(br 125
(k 7 10 0x119146f11274790d4167f212162dc7897e2e1e27f42e6e1ac4793f0b9388b08f85a333b16235adcd32d2929b9172f90d4667642c58c650593a145267e25ab19bc4427d6210e9f45c9dcfe422428f06385a7e4ecb)
(br 101
(k 6 10 0x495199d93f98c2d0513f3991986a0a42c4e51a9ba5f0d8e895a1686cfc30a0a274911861b2f9dc8429e5e11e1ad4f2f98c0c4792111f2585921888c182a3327)
(k 7 10 0x103090cee5f0d12d8592d11a85cee0a2a62210d42de33b40e5e3c454cb48ea430314690c4424d328c94f0d2859cc9f54c164f2b2760f70d11a978b64ecf7218187b07b54c86222a412593a3aa92da1e173712a588b14862e41503a7878a4c24b4f35c0e5e1e3371e260c3490c4413935d3e5f038e881c849092182a1a81cbe760b14fcac558d61be570325658c441cd4f27c37a651995c164ea7)))
(br 142
(k 7 12 0xfb216305f6b72569b895808c12ddf72d062b054e9311e53c315832f53c0c608ab358b74ab2c12f9890d444fd9fac4a9222818ea62b05060d624e464fc88a17373daa51e12a25563317d84fd3a4652aab09fa55fa4bca7a5f312733f4eac59687)
(k 7 11 0x27c8f4ba620c54fa9d832b2621829f11234a3e570b13e29c60a7d261233793ea716e8f96c04236829bd2f538b747c0c23c60a7e0222427e02c14c616cb0773795a224975488f32d6e304315830b32d3efb)))))
(br 91
(br 143
(br 102
(br 71
(k 7 13 0x829fd22ab1299f89193858e0a819fc6591b271271e2b49ce06889272360b3f4c91b2ac829ad526d20222e0a197030fe39c1532154f511646c0c46c15528905f1c44cb2e0a0d265a643d4d6a98884e4ae9117c34aa602971294c63622d124851d11a8eca5964a49f30e0a4e4349528d13f050cb93da622a5)
(br 101
(k 6 11 0x25556216f1444828f14acc5326d06f0949e331819293c60a7f4c8f14c5054fa24414e613f0578880a4499255569711639956a5)
(br 59
(k 7 10 0x24448c6ca31f628c938dac41e52aab1224a88da17271cd3228c8d9e239a64858738daa4415324aaae7e6d2b64ee028189f0c3ad93f80a8c4f90540546498d8e62168b1cc7f28c85a7de2892769b95b2033b94899788a9105449222448980a8c446b60e64a4b75749e029f8d875414931ea82a3a990e62fa4ea7a3556c1)
(k 7 10 0x2949724c8b18627244a5c18d12a32fc6c1fd4a304a51bc4b94c45d465f44bc44c89925e36524a9076995582fc15012b62a603292027d8a585bc420a7aa8cbe42cfd928970c654a8e031b4482254625c931b2629c9fa8088927e9ca9616f106d859397eaad2a6b))))
(br 82
(br 120
(k 6 9 0x1170b08b85c9c93a3a49d3b475f605b47a448b23a9d9fe16951124750d2629cc2cd6a31125493e2b3314ee1705)
(k 7 12 0xa32c439a9294c1494a36868495890d51ce4aca528c8acc2c8ec0e7246d46187295160a9110d1cc969124aa0aab3590b40ca493e46c151ea921a21a6b51a0ac111e1164c9acb13984ccc4c38184a962fb1ac35b2d2e0d6732a6cb9391924f0b40c30d1e49d4f05112a34882f8e26b29d8203b868e6559ac4a92735a3d5321))
(br 97
(k 7 12 0xfe9511a236fd4a9e44a9622c50596858d14256b31b7ea1429d6228c90a3d4224e81c848dbf52a549b4206950b128e1629cb182a165a1469114629d0d58a167214eb11ea9524e81a86421dc5160a3d6426f07751a7d52890a313942ac417e3647a55f6970ee509033f4855383b8d6a9284a7908852243baa44a5224351b4a50aa78290143432a3546c1)
(br 122
(k 7 12 0x28280a16951330510194a8c4a85f51ce464855a24979c844ce52d5195b404a713264cb60a9112d514d64e52a1dc2ba241f4d69751aa41cc2e946572735f4492e2541f49512a8d35a5d520974aca493817eb66b2552e25606890738285d256069912e12a8f1ae7ea936c842068925a81a645061a2a499809ae421cca90d62fa242e8734c952a7828992368692d809f546c1)
(k 7 11 0x1254accb908972526d196928cbb2bc52b031462552e2ca6528d8301242565e24c5253689528cba9695d64b2112af1448a760c2c8d92911260c6c44bc4ee054d064a989b4970378beab5ea251e25685cc4c153c1460878a07591e29f9b44e5f655996974a89c8aca55e33125c53b05471d)))))
(br 139
(k 7 13 0x6090b98a9c9893ecb21642cbe46cf14fbec368916583ed2af10f12732d4aa46621f4959f67560c743c458cc6164c527958609232706b21a8dac50a819e290cc54e21a85039cc61686a45960cb2d0653fc8494c9c21ca3a7898c2cbe4f8215464ad3cfef17da942944c5324b94a7329e17e7eab658112a32969e3f99417cfe2627f08d44a8c438fea5a7bc5f6cd)
(br 71
(br 82
(k 6 10 0x4cc871ad210a790c0c256a9908cb4ad9b1104ad3f43cb52227295549e290c2c448a791285618f18590b3ed3e4859705)
(k 7 11 0x44505065b3622264a982c9419682c85321cd4f54bd49e8f182854bd64210e90c2c7a90b3ed0a5ec152241448c6d9a892020bb48c052a909116684899a2ae43472233307a97b054459a6b95848c6521414cd7d891092a6622cd65a5c4cd4527af54150a42d0578a42243030f19089596c2c8588553c15222644cc14169235966d4cc459b31))
(k 7 10 0x222a73ec538a530441c6c2963285bc5f614af123b0111a58c14988652ad9a4dcab609e30b2fd3c446361ea918584050548c6c8085f82d16562430124266c449b9e30b65cfc46c66c444ce2282cac29452a63339bc2d062447a85f41523310f59089182b048585982a954e29466c4466ca4f165882a332914a0ae5f48c6c4484aa5c8948851a430b52bc5f69f))))
(br 83
(br 143
(br 97
(br 96
(k 6 9 0x2067e9e48686b819497ecbc4ea8c9a82ea25ea0f53cc0444c0cfd3a89152c844b91b5643aca52249c0ce4f4515639c85124a52d253030ea4ee2294c6d0b05)
(br 82
(k 5 7 0x42d054e49ca744653985894a72958192d82a44829032093a095399a4949c4db21)
(br 152
(k 6 11 0x13b032222748581ce42bb1b2452a4e893a54da274b49692e9b60611e6d82c8448a422443693b21818912160b2d04ad64f240d3a25a2ae79acc6d0a5241a58a1a607593692efd)
(k 7 11 0x2a482c9c58c0c80848a54b128e1682cb44e922146a97a9034450d42ce42e8f2548734a93b211529c905968a9908a2c152181d6c408fd42842d14f52456904ace4fd4292e361fa42a047e8fd4aa429d4d83d52b212749120a58a3aacbf55697))))
(br 82
(k 6 9 0x58c849ca068292742c38c15e2c52068690343496c2e7a0ca969fc34a2c2376981a1a2d27349e166b908f10cb4c4d32925e4853185a660ac1)
(br 122
(k 7 10 0x10b9ea0a9125a9c9454e52d91b148684ee0b27a289ec2c9ccbe36908489e41b5458285d2827590a25564e41d6367925a2464f050915593b214f9274b539445011319ec0c4ee8a81a5a0d24fc4637051563992d4ec8532c1)
(k 7 10 0xf140c4bc9c908338de958593125e0ac90c91464f90b6497e62c52064850309f32947012369493246c8b4f88b126269d5570593b0448d31789fa0d23ccc6420819b6632111236bf56212590a022b60a971214a8913c490a764a3c60b316489c905968790fe3cb2456c15e22c43c4d23c97dfb3162882a148290598d9c7ea4282cec9d98a990c528b21416ceab10a6292d3c5210c548a432782a7d829b))))
(k 7 12 0xc14b42ae9397bc5210b196c449ea42588f197c0c14690c8cc180925242b4a5a78cc4314c922497378c52fc0c628c527d830148c9c969e290878d3e06206659545090e750ab3c8a3488fd43b15831d2420f1858789ae069162886a1d82a5))
(br 102
(k 7 9 0x4b8f6b1156448ab4b8f6bd2ec7ea02c118252a3e4864a0f24cc8c890c5a4b05fa1ec8908d62b06029b0b4c9e622ae4213aa52432513a3ca3f458885ea5c8928a276aac10cb21808c120423f593caadfacb)
(k 7 10 0x5e98230602cb078a5c895e8c560bec2ec9165848b2e6232c21a9d1d5968760c7444a464e52d484484955e976f1988ad28a5d95a5e95478a4e8510143b15829b0a393a1a10ec12633785843b050d4d8a93c451af4389062fb05f62c49113149c93c65629d10b43b0596a5))))))
(br 125
(br 99
(br 97
(br 143
(br 91
(k 7 13 0x1039ca5b4d0ea23c8d6495a4143d97522244c94483c98c5b0fa3260a908f34d4f846c76735b22a484f225d63370a52a4ea2a5921f4609e5054fd24534754492e1d5830125a57e42989414c62a2443a93e1746148c84a4a327a99315a6931075298ee3da443d8d6b4aa494a143aa77159c8ad27c9c9d5fa95)
(k 7 11 0x26c1de72af0a582a7c4a89f13e4e5229552a3c589215288554c441ec9512a9758bf4123211d51e23c9f829010f282a5c9f54b0427ce24541d582792c66e23a52ce4fd153154a89d24482b0602ad05695c31a7e9a23c60a62fd8288a934444e24a8c9a489580d341b6369cca68e304fd2924ac54454a98d9fa9c9156497ebe4442564213a42952c98ace4256b28ca720851f9ed1564bf676a3))
(br 159
(k 7 10 0x9c95b47abc52952f513e2c4a941c444a88325c9558bf488939909298289f54b042ba8e23c8aa424165a5f8584e6770d4650b46d221dd2112b153f51b64a8c12a8f9d88388885244834dc464a98aa555ead)
(br 147
(k 7 11 0x2bc8f09f96894d6d5e1dc296323e616852027c94aaf9ca8c50d5e40c9c93e47a144aabd4aad0ee2725365b47a7835a951e4b53e244548692a52b153e443515299063591542d2a8911e35a955eb71460eaad206a514b2110134a8c41a03054793ec1)
(k 6 11 0x40d1113e578af2b4ff1b16e8723a028ca489324feb78a83d51f4725a8a9fe369511e4f84892a52adcad578a512a52adc8aab4c13fc845b890821592958aadcfe2144aadd5eb1))))
(br 91
(br 87
(br 139
(k 6 9 0x4f952489327d0f6419463588598a243dab42c66e224be273493588710a6b65a9425a35ce54a20caac9c4c9529cc762a485153c48ace66295)
(br 143
(k 6 8 0xb69f0d6b12622662a1fc6b528cc4c922273154a92c4e54a9894b49cf5a6c2c29a7b3c962294d64548e9ad2b530ee2b4a54788ad343ace52a3254615a8f244f73b)
(k 7 13 0x16c830b12dd4d3b23a19241ac62a13941a54a52249ca3a759090c4451541898c56a733052cb6228e96b8da4214a4cc844cac444932958a9fc8e88eac62b0b086a2b4d4e4a617d064e4962b854c6c56d35393588aa0c2d8f92c48e9d5075b15c474ad8a9aed6434a50852249964834a555b159d817d2256d343b8a52d89510ea535ce61727)))
(br 122
(k 7 10 0x2a4a50893f91e54a1c9088f27c7f8a84fc56169510542d22215156488723a6b147a79bc85a4282a3d4a23435c750b30435a3a85ce55210a5295c950af2129b0b4153f271394554628d82414c14552113b388d73952885a76a32726b5492922b4d21653d3b8ace52b1f)
(br 82
(br 147
(k 6 9 0x53c2169e5f044d353945842a173935c7c10ab12565a1154168e85d363e9f09f8292a1a4416562167ccf67256a14d68f0da2b49f1633942922cb)
(k 7 10 0x4551d22b3b22a88a1632e3a870ad3f92d4fac41ac96a421ae2acb25a9c8d65fa784897c17e071d12b3b0f12465a1ad052c50b4f3f896d8c65d3d3f1710b9c88540c32d23213c6c629a45e734927290a2acba78a32c42175b45672958e91515a48c8417c5496d2a58ce6771f))
(k 6 10 0x22a4bac43fa2a9922aa90993f430953398aa5456860d14aa52d21328c13a9314a82b92da79bc3b90a484d2859968f12a65a7c0eb0b4492e414a360c7e4e91))))
(br 79
(br 122
(k 6 9 0xa313b111159b92785b2c4cd1f8891542d2765afc2b7274fcbe07120e7ea3c163647c8ad1e22a9028cbf85c9cc64848f90b93afcea2428da94792a60ac1)
(br 87
(k 7 11 0x1071b266cb1964c623371212f8890be7b7ea36252829ed971f12121d9620b318f8acb2c65c766e93c2c4da1626c56b2e3e32c519963ad144c90a5192a4851565cc5124dc56a5490a723ab2d4a25b1126f1b32df24c51b23f11112fd14a4eb2cbf17)
(k 7 11 0x45d1b22ec1968304a38bce51b8f9378888a91582c7c8c8878ad1c829214550f0b05f3e65a908898ac5d96a50fd5891b3f441b062e454a92948788852ac4589224b5214e44e50f1552c5d9610b45e7288a944db049c937158fc742958245d0b1631b17e828bf28e2e29616c19690514b0b0c1808c1146a585ce51b8f89108b29263a3891242890eb3985a959727)))
(br 133
(br 87
(k 7 12 0x454c92944c4f58aa4214a4c95e3e192325017c94a6f21e4e1925f8ba8c25a879bc4423e9bc748e95b3b4c91d64bf40b2874e92a245214549d8ea17e7b8b93f4dc48c9d0f395288aab4789233109d9c9e28ac74415213e912484ee4049143c9d32cb)
(k 7 12 0xb12cc65afc428b38f95a28d8228d96910bef510a1270be244af3b26c7c93a14f55188f9ac1a64e0d32782a3c9cafca4927388be47cf59ca8d8221cf517e90d251f12d23d0f378889fa1c8f856cfcdea311d1273a90b3943afc485223d53b9ca3a1d48793a3d96a5))
(br 139
(br 87
(k 7 10 0xad122cb20232ca341ac4809fa56946c90fe5fa644c9462c5fa04b492456731d3e54a6b65a1c0d6834e83ace48f8fe58cdc5348faccbfa29f30120a2b8578fb2d32122a4a6f392b4569214563a2fc429226b9cb2d4a7b)
(k 7 9 0xfd0a32544557e9d58b2c2145f32d1f519669105195a4acc63e214a923a7b5f9929b16247d2a2c56625536438f94ec9dc7c47d225f5181eceb112721ec75a4b057e29e8f92a9713b37a8ca3962871320d6874e98223a873aafd96a5))
(k 6 8 0x232913243a90623caf9bc4401553b1564cdd5efd15e1f3150bf93c7491529151fa3e62a93c7562cb))))))
(br 91
(br 147
(br 120
(br 82
(k 7 10 0x8722c57a5e8308535ab490883b390b2fc830ad429ae2f4f12f418c18e88556c3422ca3214af419455544399b4d48a245fa061d55e22c42e2eaf12a5fc0cde2168b23a5fc0e3e1065f934ad1f30d42ce415d06122752252a18442a25460c28510a51a257e9f)
(br 72
(k 7 11 0x12a42a7c97c0c49c5c429326d0de4bd35319214d4ea28c978494fa56524a442c5e6215e7514666a169a8908fa5f4581a2e40d17438855199a0bd9798d17282554d289206cb0eb391123aa7d2a9717a334ca3366a27d3945d3515e4d07727e273d4350a12dbaa6b4f27c45e173927a9aa252af9)
(k 7 13 0x75404c912a7cc741dcd60bf1749821e5e89a5c3aa24f9a28752b4475397ca54b61395352e8a9d43a8751e62aad0ad4e52e98a2a959084fa0220c8964a143c912454f92247cce50624c98a253e9551abc2249713ec1548c1508a34c4973051a2a4a34e444e8a51a7cc94295ac3080a148951939272971698088d42e72890718e828ccf179cbe52a081d565e8322e306162548545df339049a55f260c7532cd)))
(br 134
(br 96
(k 6 9 0x485121f2a12a4fa42bd428d1a5092b42b0c42a5e478f50f225f2982af53e4bc9f1bd469120a5191d4e4d6a5)
(k 7 10 0x21c4ed2e20ac944abc5894a6d08cd354a588cb2f42f4b1a695aaf3cc543e6562c57615eb10867ca967285055214af2164f91af59c8751c4ad186579eb394b890ced2946e2a214998c335a1640cafadce54aa912e52864cc41557a4bd0a2f69af9a284bdd4a52b43260a52d364201d6b6af64a24973e445a668588951a967291))
(br 141
(br 71
(k 6 10 0x549b45794a61cf47c9395553181cbc3058640d2b1529f52c148ca568e8995d8a980836cc4a5202a9206afa2b344185295cb61394b94a7c8ea9514a6090144c14a6ab6989197cb34c691)
(br 36
(k 7 13 0x139224589f212a50aec93af8f92c42c59a938b851bd5472031737d3c7a94a659034187aa06832068b8bb3192691122c9474549225188ba068328d4b392fcbc19a51d7e82589871f1451224c9ddf24062e3e4ba25c8365929405121468925c8ba944050a5286b4abe672af15e52883112528af2955260c145798679a2844abc8f9267d2954612a56e0a415827705d28d0a5292a534c1294c98297d229f)
(br 50
(k 7 11 0x4f9e43c99a970af3c89f30d0a2959a5b12e49858a14c1418c920d12659b4808c917464a2424d2a52a7e2a107193e441a02896688940483608c1112cd9ca8c8e893af8938b8893d4a31eb4f3788ca528e9929c97e5e234c38f849c5c5d32c94a028923a97ce55e224a51dc2d8c62b882a03454e63e49879255055d97d3e91)
(k 6 8 0xa30914984e5227751c7c9c86d244a32fcbc4e4d66589381836a64913babc4294a1e68a0ee2fa14a55191328c56d1264c1444905609dd229f))))
(br 148
(br 71
(k 6 9 0x4e519082a7d4aa93045fc5427b394bd1f81865cbcf98ca0a9123a3d4ada3ea59c8529834382a02065dae3a618c34fd0e2b21)
(k 7 15 0x23a61abcbf10a29522294c360a7c8aa4260849c7d2229428d5e85106c10f54b51f325472ee26914f8f5226917c8890c189a2a9f61d34514a297d22909832f09f30c4aa5c97a3e8ba94f9488a560ce4618c12154a1dd222248aa155e09f8aa8c4f95e4289f6091f1ea28f458fa5a9f48c4c4891f52c869a182a34867213927d224297e5e57))
(k 7 10 0xa929673212727cc7466a424b9f20eb1d60c0480a9a2ed2b40436922c990c14486763e69b152428992126627df34d8a9214e63a0af27e2a27df34d091ac8af66ce616060a734181c84335831d23a7c92b2ee9a476431529a3e6724e50e10a3e523399ec2d1f37)))))
(br 143
(br 120
(br 102
(k 6 9 0x10a51b04448aa9949ca156691101244754493b1fa9cc5c754ba542592213185ce5120d6850718ca428e9d52e4dd1360a642245569f19488998e93b4744ed170b0aa9fe164687f8ec5e72a5)
(k 7 11 0x22f2f2b7394b9e4a31393aa62951414a43193e8b8fdc2a5d314a897a2f312ce8b1312146d3e5684ac5e7229f2f23281a2f398e91d1178ece676266a2c742a4998ed5ca3c6e26a52529d86ba28819ec9322e6b0d6954b81e68aad1464fa7244d5a64a14aba367ea72959884c9928ba3a32676fd8a84b52b551331d2271b0d64ace54aaf))
(br 71
(k 7 12 0x3aa072f254609228e89f2451d2f829a54a729548c8676a50e21ad21414be12948cb5214e5154abd4a996620a31a447514a54d7c8084498d225e88ea32a53ad4cbe4e4914051513725532fd9db34255223f50a2552e3262a4e52122a8ed4d2b20a8da4291529394555a4f848974335229ca949cab606c31226483599b01448f68a848cb4fd1932133466c56a64e4932728ecbc23a793dd4e06af)
(br 141
(br 97
(k 7 9 0x972b43189f899050f27533602890f6ba8da57a549589728a8925602146891525192942a841b4a31fe2a956482ba5c4283ca560a3aabd3e5f122506029c8912b501ab85728cb12b48aa6232a54fe27280a2482a442d93125a555e77)
(br 87
(k 6 9 0x27280896770a52da7c818954fa4c4b4fd2a53e8187ea42894c5922629f1ea98c0e732f075aa84497d920b7554a99753)
(k 7 11 0x8a922950912153ecb095488854f97c4a9314853922a95a788ab253910a609294895264ddc4f9929ca54bef51194e495035d4d2ecb146609534bc069e4652b067afce4afa0b012fb3428315304a94f9295052204f98d663da45921fcc12823368ab3808c1334a915264c546095266c45010a9528a32cc7b304a948ca68f13)))
(br 148
(k 7 9 0x2bc4d22a6d14528aec4d22c10957a95e255873914d405395798222661a8d0529a9ca5522514c33d49ca9461b0451a0a89a44af2d29a5352b4e54a7a84ba44a6a72a55793922630cf5b1a5c7a93952c0caf21)
(k 7 13 0x4bdeb3909ca452a58cb42552e1ec8b1fc9f2643da5c6092e2666291899314e45d0f7132555efd1394a89932423a4f9f5fb498996123b114e5631513e4b9220b739529ea575031013ca5c4c95a64c5497a2f3957c8424c8ea5c91348f224490c051225c931636330c8babe72cd)))))
(br 139
(br 120
(br 87
(k 7 10 0x9a8ee913343599a244a2a844899a89a69454762a750d69c8f945531648418d644d3602850852469a1ad2e07941c862aad0d62166f4d6623f62a4dc53d378ecbc98a3b397ca541319ca54ad3f844c2c4492a7f2f82b5394a9fd06124ad474292891d8f94ace4d6a5)
(br 102
(k 6 8 0x489fc4490a2cc4997c8948a8c3a875448899d57e9909998881c745d9232d14f3397648ce5f29509687f59d3c8948871304998e8594f926a1672a5)
(k 7 12 0x2347519285262950974687ec544e4fef94ac743fa62272baa55f22629513e25d761d4852b4ff4589a448ea724ed463e51d28c9ca55132269f0eabfa392f4e42b65e6f2269f2fe1628c9726256a7285359392fc4884ca73032863a870be418d65f83e672952d91d21cbf1f28ca534b509392fc9cd650b4f0b34894615597a641be63394a84cc757f3b23a4a6962651d909314a450a071da291d96c4cfea5)))
(br 50
(br 87
(k 6 9 0x1290cd49977374344b5394899aa52429ca0207efd9ba1a94d345152d4889566881a72913354a10b3986cc44744ab367233662163398686d0fe7ea54324fe36ac44a912cd1764994b219b890c765315)
(k 7 10 0x12ebb1fa609424b9fd0d25a25dfa484fd1424a9625fc563a8708190e7f5992d4e5f226b213f494cb44b444c0cfe304f95dd16269106d276a313ba1881a431d949fe2a484485393fc0c51a8e858ff2d488a32fd82a514a4bd2e12eb11129ca94fe1314e4de162932fd3e36cd))
(k 7 10 0xb13fa94cd0ea4a9470be6b12150a5a7f528449bc2c5265f66d3c80a7253d372034d0d6a51374299af9a28958e8cd25435a9662af0ea304a94e54a25c852eca905d955223a90a52ce55e32d3b2be2b0d)))
(br 151
(br 120
(br 137
(k 6 9 0x26286d149509998a32ad0a58c93351652594a51134510e5292222447a2ca6074712a12256c344c90a56cc442be68ac90a1265f23a8439930311bbaaa2f94a84fa84af28ea2c0d4b1d)
(k 7 11 0x514c333452672a50af3295a4a94b3119a52857a54a598c2c556b2668256075598c6c17a3a94b2157852c85870d12e2455a1fa4fa5485988a12444ba629ca1448ab58629e53ccb3aa645d857aed969ca559a0d22657a57a0ca7d1c4aab43a8fe98a7c2bc85a784ca16773952c64234ad2a856933313e4ca304ea4a409699668995790343cc46695e40d0ef94a92d4ec57a770d21aaa84190e9998c0d4b1d))
(br 141
(br 87
(k 6 10 0x1133e53112a448a933498bf6a61124aa44a9262fd4f866d14a2a444c512fd81d5425ca519af94c8256069114aa994c74334853d69a484915a4a29eb4d3a86587f9b964478d6f54c895294912165339)
(br 97
(k 7 10 0x9125a7aa5436a24930a5254fe4c4c14989325a9506d49a26aa1241fdeb5f9c8934a63a5f2329c85b4865282a22127211827f7aa0c3f97628e57e726307f7aa0d0a465290c7590c1ac9d43ca24bb50894cc48910a50b05268f)
(k 7 12 0x264750998ea9427882a45214f8a2a4c6092954d5494c74c92fbd432cbecd0ea4a94a20a47a4c4ca0b2d0de47af44192682b2d9a1529cd6c244a994c15eb4f1ea658a5245352227a99767122f931848b04a93356644448ca6063f51132cf54f87aaa43d93e91648335f25498c335f29915d28b0348ca63b13)))
(br 134
(k 7 9 0x64cc42ee22a907f5295221d2339094a46baabad230e72c105e8eb4511254881cc5930557849c15864e46592e1fe06912068e9b49da568e8d22b73957aa54a4ac94a8494a7291272c11260eb39adaa5eb21)
(br 71
(k 7 10 0x3058666c446194f66c6429652296231d03aa6539669862bcc38c93b21c32a6459982752563afd19a2b5551f298ce55e2b5861bc989f260d863b03272819399d8934e4bb6688cd4c5d9319cc0d5e0fea524ca10952955f39618932530540d397a843acc7ab044e6764ca9498c0e3b21)
(k 7 9 0x28b1101fd4acd88cb4668998e851e8b1109f2268b3117698cd626fd14a47539578977a8a5668a53d49894a133319cabe0721186528a58ca261963a3042f94589a445295e609134895e062bcc3272f514a60c764329)))))
(k 0 0 0x0)))))
(br 95
(br 139
(br 101
(k 7 10 0x8925d3a9f1765891d5090112ebb1292662b1d4ea1c5d94621c0934548576934eb349683dc7c6b0f943aee8a404bb9488585b1ad76874e822a5922abb43a7562af0978f67cd1672139a2b3494a3224c484b2874c8438fb159ca744982ca4d2ec18e84b902c11279ca143e8be8a8a3d164e90a753ea5)
(br 126
(k 6 8 0x13ebd08e9ee92a120225e46897a5d3f4589899147153063a9d1768089927d2f0974fcb6262749522a998e8a12569aaf4476264aa659af1)
(br 96
(k 6 9 0x11d2ec788ae2ed01499454853e9b13a89838aed0149b3424c9725a90a727f12e499663a2267b097a4a4cea4852d146a2893908909469393d249383c4f71f4bc4d3ea5)
(k 7 10 0x4b496b344e49caed9b4510a54ca457824e4ea538896c76269d28a1d54a1d49f2ed2a28b1d89bc4428a92743a93e85528bb4055e4b5218992d2647b2721134ea657680d159b110f12b95e6690d274f105f44d3a90a2a13a939392724f3978a953ea3))))
(br 147
(br 96
(k 6 10 0xf1146a522a90a1a9c84ba963a808486071d9790d3349ca96169311a4be66908a35144093a4e50b0d7a93324c18e6651d1c51c2d4a9f)
(k 7 10 0x13f192931d1763e63a1f29f89d14465134e91d90ca42168ca96721f3038e9134fbc49c939618cd42c7cb0e0212644b0cf51292f53a7890aa50f98584ebe58647c8552ce53ea30a5518752eca286da3a673b0a59c9e30b4391d1768ecbc14b39869e30b4989d434f128e85a1c4e53a4bbd44350a272754ea953ecb))
(br 151
(br 67
(k 7 11 0x1455d852ced3151673110cb4ea1a177529f29932e8b1d1135153e28acd44d762067cd1445967578ecb423a6d2753214aa92551e10d98c75972110b13e5dc6481c752a27e264742653abb133a3a3a9f65bc44ea3a2ee264c498c651d13f4f9768ec4de2fd)
(k 7 11 0x3f44a63a7ea6c27de3131362655e89878a663a223394758653c9b30cfd10b5289f8985ea8d86f1a399c276a526c2647590abe7213b5293657d4c58a2e3a2333b2bc608c1909e266cac17c9957aec668f12ef29242819e33b52890a069957c75264843ac7490d3cf523a1327d788f17ec4d3e23b2d23b2113e8ea4217a9f78a8c3a8754e846513474eaa10758ca26bd78bf58697))
(k 6 8 0x3d946808a565a5c909fa14b390996695efd78c2c44490b2d2e32c52a8c78936fda3a7c4ba022931588850a3c2851e770754788f4ea5dfac3))))
(br 87
(br 139
(br 101
(br 79
(k 6 10 0x1e6d6a9d14fd04aa05224e89d9093925dfa2762b1f07ca45153f66e4561a24e8a8a54bd219c9653b0b0484fd9a90a29a552e21443a443ba7566bb)
(br 100
(k 5 6 0x992748aa8a485154c86d224a2be5226f09924444a2a9d358912628aa757687)
(br 82
(k 7 11 0x1ee524a4f94888706b3da167ca465a274ad8a99b55091949f2486c256898c8490c543d90e4ab35331d1461468510b35a4440b34de51491484b112d48512cd3d89088112f4753a429668a489ac868919bc2d0f39)
(k 7 12 0x25aa66b25a9c90134891a9a3b1f42c4baecab83cc7c4b53b75a292222a9d909ec8aa0248848cde164a49d06d4a967375da1c28a51ce50a475130969ee5f4528d3a1766d145474ca9d908a323b218a9151431d0fabb6695c4c8874e8950f69d418852644d4f69d80822a456626d4ea1d76b1))))
(br 126
(br 138
(k 5 9 0x12aa4cd4476923c44288951d25933b093264c9909624a99b39064c76425889ca659b37)
(br 89
(k 7 9 0x4b52f4092f48c6480a24244818c8872c8a31e31344a7c28d2210aa33789ccdd1d438812244dd1378a44a2a153ec9051c7c572ee8a08525e655da1e6e214a380839c7cbb15c9d10e42cf61d4652bcdc42bc62699)
(k 7 11 0x20a20d0f4524301137a2843d169ebb26e4de02264b19cb349c9015e882cec80d15920954999c46d2701668bd122335129308da4d3b8089f2c672850d649976994b89ac04225228093e2c672c509bac602cd3dd343c44495a80d15264e4971133dbc53e1ac8317c41bc420b454b95978d5444d2178c057a2143c68a4e53d4294689648991462548949c059b3f)))
(br 86
(k 7 11 0x1529314d4c494d15e2bd1263c4499ac5e93e79a284bde2bd24d2212f8f976bd27c404d69390a5c4be8a516369c89ca8de213a244ae9913a9f90acc9c939908a325313255e2a504993e3dd0e4227cc9518a289327e8632673219b92b15)
(br 81
(k 7 11 0x20c951069d3342f922275072d12a2f506f125a17e42669e31d05f0be9da28c527642262893e5e2c9113485154fa031119a4e8c529464c561a274a5122c50bec9948cd3144cacc4acc46292af9122224810be9fa492a20506a578ce424d224f85e9ed0624c9f4a87f15c62a7e335127c8c5254892fa4e031b)
(br 76
(k 7 13 0xcd0b38e99293d152d28a8ec843e68b391e28ec4c486522ede2952723e5391f31d9683368a570f653788a2cc459c7643370cd8aa423348aa429f26266aee6e484bb89a03110ae888f6134574988ea4c9f2ed2a1667cd16031b)
(k 6 9 0x3e49bb24514fe255233927a668cd3e4c927e8b010a92768a2c466a96721fc4ed1489c853e514cd8083fcb441a265152d4566ebb08327ca5a28a5106b13fce427ccd8dc050b11))))))
(br 147
(br 151
(br 79
(k 6 9 0x5149926690ab441b2c255224c9675190542d968909cd9d4612af15684295d0b65a9412aa2aed322548351be4648bba28f110b294143e90abd5192912275415965f)
(k 7 12 0x28ccb869f339085499f2c9186ad10b518a332c9948847a64cb5d841a8c9932c28d214998643a3d9232c0d6934293265a452123621e1aa39c93928af14849756cfc10a554c936a4e363c443ce61a1968707cce4c9428f94c95a93a29291e295126ad32e4303))
(k 7 11 0x10121a872b41de66cb0914a86d668a6a460a3e4912526d1054f91e41b25394287ca7d1d112c94043e6033951850a772128c94a2a78a4225672a556b0c27c773d49d90f0d13ef151878a6424452ce67e870754494a4549d2429cc34f1a6a7d970b))
(br 75
(k 6 11 0xf6fd46ccb4ec1fa90af55a8ea7240d2109181a42a565819d9b39474ad4983cd1539049245332d3c4264759cc845e966fd4fcbc4e50a4bd1e277012143aa3dfac3)
(br 155
(k 7 11 0x32ccd4ccb42cd32fd0cb7888995dfa174ad474789fa90b253914d265921e29b5e9391756667979ecaf93b2b8325129893ca29397a8c998c0e5e93085ce4774283ace4c940511478470958a9dd5ac3121888672a67b7ea364547ec2d964452d3c52127298842a726759bf65e9f)
(k 6 10 0x3f4f11d5925e932b324c132f159c2c266721929d7e83daf444c3ac04957ea65e2444fd46d3e27294a8c3d9554e50144c6c2449512a8f7e9018dd5d8677)))))
(br 82
(k 7 11 0x10e5e885588429fd2189c444e50a255e2ad152789210c32d4e496a144b65243a9f153c5663c424ca48d9e26925a8a9e2f95ea8c21d1d49d464545192758ce50a10f2d485392f52228c1c54690af453c2fc9e728cac53acb0852a47f12327153210b63fbc62632ca79f22fa4e47c78cb6263e596711021f2bd32ce215c7f34a0d46c1)
(br 137
(k 7 11 0x65a745d97a568bb65d144a5222f49b5268ac11761667f2ee221763ea745da459620462a45832d0b3314bb888911764ba759626c47d22c560c8428aa35e9765681fd0a2ad1582f10855998219697accc15d8b3304e62f4891223990a19ccb5daccc1222658b13f8911ce3e5bc632b976979b8bd2ec5d9667d176914e85e9ecb2a3b3723b2f176264853156660cb5e2fd)
(k 7 10 0x2f4bb3c4255e29923659976850a18a9e2ad25e4564282b044c95a485822ec42cbe4c84aa2636bd0972257acb105808651d48565b0523271765687ea3665ac62a32cb17c89d0a1588a143bf48f94605f51c7dfa2ed1b65a456627475142c515a62a6d831d)))))))
(br 129
(br 99
(br 143
(br 97
(br 91
(k 5 7 0x42c2452aa522a56cf6ad079415522455a589151ed2a77)
(k 7 12 0x1929c97d529b1224e4eaa721627436a463642c4e9231b57890a727520a9110a8e91b42c6b48c954a8f0ea4752a6489557879254c95584b8953dce425cee53b2562fd09b1368f918274791ad5f451571d0be92cc4f65283ece44d92ac912aa98aab456835a94a924a5391ead28824b39529ae5215a8f0a3d064215c23cd7473c8a5ad26b97a9cea0ad1d4be790f66b558a929c53a4454ab60ac1))
(br 122
(k 6 9 0x1662a447ce54b0b2361ec5fa967229c47aa44e51eaf97a4cab075414f620a4e4d6a929c1ad521d54e4dcbd260b4ce6832141453936244be7955b043260a1ec579dd2ab7)
(br 87
(br 91
(k 4 6 0x912548d90585a3c488892627f4c91e1fd2acb)
(k 7 12 0x132cb0cb5281d596734c849662990bf4c8916593947a94c70b09292965cbc65c5cd632e0a485051221d5254dcbd9258865c14b124a8ec2c495362c47965c5c4564298882acc1e4ea9ba4827acc278f29b92875475972f4c9ec858754d898a6c97a168f9289c9932f8d92f25f312631d7ea4c8088dd7e4a23b254d84e9ec91a628e91d4da65fa0ea9924698a2a9d11248a9433a5596ab))
(br 82
(k 7 11 0x12f42cb70c197a165b885132c107b4bd0b4cbc672670c15388f928c132cd62dd2a9120a78892a6e5e4e49985865d1d560f6ab2730b132cb8b94926439932f15bab403f35b042f83f35ab4a0a8e416a6cb5581d4912ba9c931393a8c68f8588f5bc9c5b83aafd82264c16594f26c30652cb978910d6a9252c1252f19285fa64489e2ad17ec10bf608751ed3a25522cb0f658ade731d)
(k 7 12 0xc12dc929973d0b765cbc559315ba543052610560890d7d965f55885a3c2552ecb5bc9c4bd92494950c30509992cbd1756a3a3f4a9a5e8ea6422e97cc51d92b043063aa94983c922ad19656d3482a4ac10cba39530ad65c5cbe1224cc147925482c8c65c5e4b3118224b23304f248d154ac75569b)))))
(br 151
(br 122
(k 7 11 0xf932526af1869b12b49986a72cc2755e0a315549864348911595a3b2512b3952a3c23a9ca1cb24a44390b392829cc54ea0f64e4deaf0d685a1d22cb11e21d054d836a6c36a454e4ac23c6b3aa9d8643421e6f39087959379ca6c828d6a723abf0329d5053d93923af943b2d4ac108dabe6e2731b0eb0b0a99dd0c54cad1e14b3b125b3a1d662243690a48a9596b7)
(br 149
(br 97
(k 6 8 0xc10fe358929ad82a50d63fab4414951ad4a56a3ca694d9ea2221488a7ac119d265644f69a515318299d36272a515236c549eb04d6a7)
(k 7 11 0x18293182b70cb132bf588bf2468aa3d521969959a1c54898a649e98ac1182a949a6c4c8998596e30453a6526132950dacb438b715294929608bf4ca4c6093265a1e3a164858861fd5a5b0594388506d25a642d896c149afca710a2dacc4286d4c905608389647543a6e76a5))
(br 134
(k 7 13 0x898da4c46d31499ec52898a2a56abc948e2a53d8ad24c9da16a515ac39ba3c53c8ea1d4a3255eb315e52afc9c99218293418870fec30759c992939b8c323a930b49fcf6c992a6c3052624d5e305361ad1d0d642983390dead52842ac41924f4d8c135d3d86a71225888eca41d53a1d50a48ce54acb)
(k 7 11 0x8f09957a6c4ca9cb332c1524e9eccb152b75787b1ac4145d4ca6c4ed670b14e85b2d235510b2cc7b196b757878a654a0d6a725254a62aaa6d86ad0f630d4e0f6995983dabc0d7313dab4b34db245287b5790e296789ec7ca62934d84dd469e28a913044cbc5971d))))
(br 139
(k 7 13 0xb19bacd4a4c51d4d9fc0d647556a72cccb488324795693165aac3d8ad2663a7f4d8ad0f96091d4c88e963392655aa710e58acc23a6f53b2d4b4f14a26cc132e3abf0474f949966474f92c54f1b1667ba78c510eb32721ee43319b84c51d4994f3da6cb32fc46c6b49a9e8622a59a633912a48891528914cd5448c7596af1564d9965f860d3cbf8e83e8f73748c9c858c6e6e5f996f92cd5f01)
(br 147
(br 95
(k 6 8 0x1323e442a96222561663aa560a4c4053665c8c15e52c9532608929254cabc4ae22928429d672a5478af2940b29d5889c964216727552a1d970b)
(br 87
(k 6 9 0x24d4e4dc6c4c6164da64528a561ab44391b42d264444de172520b1b61a3c47adc10a9980898a64484e615cd62450ea585875245561624aa243990b43a956ecb)
(k 7 12 0x1ad96ab0ab0c3a3a471b539bc18265a4616085b05ea4051d4daa5261224963a609968725629c954963a93105434de9b84e52a829bc87959051223aa1d970b5284e64a952422727535a0ac12722551d0d69192921254889830595a9424485528751ad2141582ad6191b1272b202568c113182dfe570b1221d49152b2d6e8f)))
(br 122
(k 6 8 0xc315e5494b0b15e15e52b0d1f1b17e10b48522af55b2c6195624cc310b52a1d1e5fb042427524443a16a947865c2c52c845059685a555eb7)
(k 7 11 0x29e51e424aaac55a1cbf15a2dc91242ad3f8ad1254895a9524a888ea48a1d1e2b54f12a4ee428f9888891143ced0b5fa9446e8246e2255858c6d21a38cb496464451b16ead0b746d222dd1b6487b0f6b756c967624cab51c3d9568594742d968724a2950e9090b4a88358ade62af14e4442954e254989e536ad2dcfe46d5e4549289dc9475909e4871292427992898ce5598da551ec3))))))
(br 95
(br 91
(br 128
(k 5 6 0x43460a2f1d1824ed0b54bd40eb4512b8fa5d52c310b4492a23e732762264e8fa3d52cd)
(br 142
(k 6 11 0x6690d4398689a2c1e27f89cec948c186cac3c4454f94c532cd3fb2c3e525a2a52788c186c9c4eccb399e31719a24aa57885994acd07545b04f1ab825d52c3132cd196a5a288f3c5fb1f)
(br 149
(k 7 10 0x21aa7216486764c410a7f97cee5225321214c1216a98692f03f92e5f210c6436d64e676852b68faa68aa5036c356218c7312e4b50843529909b439a154a1298f9cca2c3552c307f4c9528f861cbe8a4ed0b152c39b8c314e4c48f2cc4c964ff2f14d61c7e52cd)
(k 6 8 0x13b49c42e4f0d13b97a16cd0c1264a98aa5e93bd48f90d85a760b2c105986a149da16f19882154a29d530d1455490b52c7d861294ba941654a4ca144cb0497a3e85aa5eb39))))
(br 97
(k 6 10 0x2148ab3656a124e42c42cae6ea512a4543e63af148542136974dd27529d48fc040ce7f9592b25727033a9657374051f112269c89d142f19584ba744ba3e3efd)
(br 139
(br 101
(k 6 10 0xa51315287c93258d14fd57ce4528c14087309752b065211f94a94528775792543a653b1d0cd948874e812d3a878988726c4950e9d58aec94a8a49446d14a2d553b01)
(br 96
(k 5 9 0x9d53a1624b135da1c5db3478885085495766d2ba6c40450aed9a2ed014da4c369219ca3aa5)
(k 7 13 0x66c044e8af58aec275622ee26668bb44ccd42bf42172557925529310f19da16a544d064543c67713226fd0af21c989673b42d3a4ec9b78c963a1667ec7435abc409e29b8084e9e24dca1131978f1a79acb31293696743578f14d89b8874fc43da5e26d66c944145393725988f17c9661948124a9d24af143c4d7699)))
(br 133
(br 155
(k 7 11 0x304cb097aed3265b342a43390e859ca9404caed5e4ad4a8f928262bb4cbd4a5608f5334af25622a92a62995da1d966d2725299a2bc95a72a54782bd1f2514a4ad9a7acbd321154cbd44c8bb43b35967f2725d8a115e50a62932659afd)
(k 6 9 0x182264cd29596a713a295e20c132e72a5869ea2bc272853054b0d14a27b2b66bc54f2f0a92bca5478a5272a93061a7884e54a8f1255284ea1ca5658a560c3465bc64327))
(br 73
(br 151
(k 7 11 0x1113f50d0a5429828f921305eb391367e957334f13f4f547d3221b213f5831d09d3c532608a70c153c75362747889b92d3a990f1aba8a85059ab89790b054a07543a9478a9d9b2b0999596209543cc43e53a86c9d3621a8511e99578871314e942608c11426d4cc959abb)
(k 7 9 0x2657693a3c495554e84ea951e10d5296d0a2028515e449f252a3e6f112d2ab83d53abb406422024063a26ca586d5c478594e90586c864ec11824e45db344e92566a6466bf44d99a1ac5952b06ae1ac4066e4064e9b0af2b8c193aed1f23))
(br 67
(br 151
(br 93
(k 6 9 0x4448a8fd3292b1d07d4eb3426ccdaa9232cc47a6259d5c23d1a78bf63b2509d3c63a415155144e9e3312cc4c22b13273319b8196261946b92a64494dacb4ea1ab1)
(br 142
(k 6 9 0x26c2d8d690b04949e244cb24a52b9088313d2ca9c91c944e9e313a2a641626d13255d0d2ca74d60da59538b13fb2c24a994e9e2fd)
(k 7 13 0x4344c89d2bd97453f46685998a2a183313347ca5288a625905b5299a75ab852b2c4e867164ae99a2949334226594ecc5fa32c2c5963c5fa4cc4c659154cb343c532a53f83054a263114f5325953cac1fd4a14e8514ec116215e42964429254acb86921242c115e2b8fe53b2deb39)))
(k 6 9 0x90cc66ebb083404ae5da3c2ed322ed1e29cbb93c4495a025d890a1aa72ee4ec110143582474a2ce494c050d658485ea9b08f19d9b2b19a7ac04478d246962bb0f54c6721ea9895cb15db2e6f23))
(k 6 10 0x2ed0d4d8cd29429499669827ea6e3f5709b609fa294cd2bd960af65a942ed5e4da665ea70a560a1a8087aa657727)))))))
(br 91
(br 143
(br 102
(br 128
(k 6 11 0x10b5044599647a835f2f5172562bd3f8d997292165891b42d5224d0b32d5f4d11e15985a374d1124890b2953847a349155b04449224a51a85839a9b0b5489112554a3556b3)
(br 142
(k 6 8 0x115294b31964ca3c5290b32d32f1095304f223cb311e59d055232ca5304529828ad245391e3bcc532ab2620614792548b2d4a29c8f6096729)
(br 72
(k 7 11 0x1251271e54e558a2d552554c14528655983aa0aa712546caea5448f51d5052944691e8d85719d56b35488f14e47a95332120a29ccb17d5620aa54481b4e67710a3687f1cd4aa723d333105391f314c9052acbe415122648952966f114e59ab60c6a72ce3629cb3558a565859a2c46aac494d2294b346b2ec6504c32365658d2730c4c982772ee54c8db191b93986a717755acc2654a59b2eab29)
(k 6 8 0x197271522c6cba4c544c9122ad1e1128b1cd4e2a489235672114e598b329b5b45956294b365ca48d8a3a5e5920a52b0d1e28e8d2430b153415592f0cb46ddc53b0e532b))))
(br 137
(br 85
(k 7 11 0x2943e9eb0115e243413eb24548892555e304608f55989565c8498a831511a23596fd3e8a732d4b470791e260d5cda1e4993f8c97ec7460a9a8e8a5534c1a084aa5ca5658732826725c236527f598670fc2e9127f11d9e91aa70971ed2a528a527a7b11a3d9e68acba389498430a7a98c743f9292fa362e91)
(br 101
(k 7 11 0x3244ac845688e9fd331512a11a792552efd0c925c1fa7b56992855087318d3218d2aaf0615a62a90a940f3452488bc84a2ca4ca2147507ba2ca43aa64a53993112a8912a972cc214959497a3a9ede291)
(k 7 12 0x90ab51d15a8eca45a522f125278d1c4c5e225c8d2543ba46535b1293c68e14a1948d489872912548bc4afc36b68b2521223c52b4180831966971ed9220a7aa2a992446330c4a912415227b12239a9c448a1294913dace8f1b)))
(br 97
(k 7 13 0x2a485a3679094b25525155b05115af8ada68c982ac4245123d672454fd23694ce4ca950829ce561cc1e4852447f9c8e64111242922570953a8a6a422d9bd221bc7f649b6361cc2ea72498e71b27290c3616a724256828ab48aa7213992d6642809d4f21d4911e52903d4a294984922947b488f3394a8858a514b0bac92b58e52911453cab60a8f)
(br 122
(k 7 10 0xb31824e522a72bc50932284996089929c4ca52b348c844c899908996095242d411474be42992a459a4a4bd4f29488912a5930514e2bc2a72948a9cca325212a453539378be915588a9d4969524b5419ca451e95)
(br 87
(k 6 10 0x4056285898a3a6d55a641ed0b82a44475569528e0f2989ee3651d1d5583d8829ed5b3112b1d85a3c48a4219256a660a28436a64a29414bc7b49cea913c8a10da9958855a44ad49c4b91e3fc752acb)
(k 7 11 0x3c4c14c41d51e538752acbe790963d8cb4b9292acbe9528e4961615665d1465953506172590847652651293692e8f1418da1625d96f114e47822683255348ece4beab4a8a0a3c18e3630556a721a25636225e30b82c9c39878a45122b59642e4e1b456bc4369e2911399495678c743a9e2548cb0eb3948c9d2a2b5391972747562a5))))))
(br 151
(br 71
(br 149
(k 6 10 0x42d1d0912a4c12c90af50a72a4c649b342a5764a5221b4c12a49121a8aa0a857a90b29c8552882d859b3b0761bcad459763046096456a1526c3)
(k 7 11 0x33429d2548bd48e9255790d458912b47aa624861b1d9d8912bccd129938a94386d4555f0d5dd0c244ad9d8ad859152524ccc576176af30e1a22b3923685a0c9da3685a45eb372162bccd246aa0378b33145532cd5d8cd3c63a24e91122a510a52abe1a0998e9b441b34851f2336aa49e822527ca1c9996a45eacb))
(br 101
(k 7 10 0x14a8722af522b132229086d1fe2aaf1ea5295e0ff13428f525b1348857a94529669108b2154a224834c95d9b2919a0fe4b49c4c53741abdea166489bc6309645491319fe271b1923c81254a57ce50a15f214e5230d0c9989438e891142af868bb324568ad10aa1254feaf08b1768e9fd32cd0be50cbb29cde12498a1a495423b3fa4626f1)
(br 89
(k 7 11 0x91257131124688952922cd1221fc6d2454a112a56685094a7f29dea0f67f89889dac529222a59b2b0da548a95299a48cecaf2912b7a89c992a79d87b29c7f89c6c48a3a152429224697dea29ca913942952a507f2ea46765553910653bd51d43969324c12a43fa46270d)
(br 83
(k 7 10 0x1925da1c3697c2c9427f186669ea8991195882a2691116a52aa22662cd2bca4418c39586326250a0e271b11d458cd30d7622c46931b2aee26f110a5498243889112a930495a7278a14486566d6188510a890de6d272c148848a2448657294e54b0d)
(br 137
(k 6 10 0xfa50c6c3787d284f60daaf07b37a461abb0c6143152442cb36524551d0fa5d2263613259112a1788f1869fc4348eced1b0fa2c8fd50a1b2b3f8f12623ea44952842154232529564a948c35765f)
(k 7 10 0x1fc3fcc43f9630d176aa89998b341930d9da36858a10925d334fef51319d9764c4ca42caac6dea455113c41b5265dc843c511a2d5427a5dd14923f8f548ce61aaf0fa2948aa42f50593fb365224c2b926294f53f92e362a4c1152f52161214e676b13fa961b2b))))))
(br 139
(br 137
(k 7 8 0x1961ed76af1fc57ca46594e1667b3f9cc8e8a13f83babc509667f3d895244a1099669233f2d23babd76f1059c74de578730e637a454e3346f2bd76284b3091334b28d1424c53252c744754a2969192be4feab)
(k 7 11 0x1627f0f150a021ecf92c68a564b148662af0b1988bb2ad9a334305565654b49d2246c48aad4a122ab2ed9b439fa9c3f81fd22ab42d1d056d14feb15284a4fe910ab468559fd230166acc08748c75270a74897624602cd9f8989319bc2c50aec48c055ecb))
(br 71
(br 144
(k 6 10 0x13707555977430bb24501b5a16cb15e488cb4b8495235f4144e64a86da54a435823c50b21705989647890586a86057afc36566f)
(k 7 13 0x579393c5232528e619f23e63b45214788a5a29964ecc314b1d868ab923012730d10af18585d9b480d14959971d02ee4a6d20292a466e78c2c295e24750b2ed524744e54b0b48c36b2871313c4da1764754e913c5f22955714a46cab1570b2ec42a9df2919c894a448565a5418685a461a244f511b0da1898b04915165665c144488e82ca66626d2244ae228ea9596cd))
(br 87
(k 6 9 0x4850d0f9499631b2422c61abb10d5499a535230b122a3844d1d564a4ab435771303ba65122152e5284cb34da2241b532529644a88352ac6425653d28f130865dc8443c2d22cb)
(k 7 12 0x10d1dc8d9565d8a2c6cfa1235b0c9add161b130a952854bd442a954e29596445254347a8c986a9c2ad1b649771319acb36913335674dc2ec98d1e26770cd95a265f2862a42fa15124f513414b1398f1868889648966a9c66b2e8a4351321b6721a771562263646d39494b24e53d44c9da170586a9c5361643505958a123692a0a590f1438f182c354e156cd658bb8997d233f))))))
(br 87
(br 143
(br 101
(br 85
(k 7 11 0x324faf13343c8f69d09d3343a99b15a39fc8a866a2a98a663a336024c52d13315649b45292a274998093122f15093a660a7d64c842849515c973c9120ae9d64bf44749d1968a9293d44cea2532526485ce5134854a2828ea5d2a91)
(br 139
(k 6 11 0x101101428573c91d668574ed1456c8437a448ea02b104cc74ada2a729081ecd696ca5210f6949294ace522a501b4fd2468a8137885274aec9)
(k 7 10 0x9c9e2529d45093a484208f34506d1e68b690d63cd4d32c90ea82945245214c82b8d6994a456c147564a5c294991331d48859a64b125e2667a3260a19d37589ee8a4e482b25fb231424e91d4a8256729112321528754159220a8e91d6695c48a42668cd789212b848a94c6a71212bc9d330b)))
(br 126
(k 7 13 0xb119a93028d1d1ec308f1de8e919ec2f4999190526492af4989395164aada032317b173d866cdd2f162494f28e99b1749a6c2b4c94990112280d64c961c6c24cf15393d133594c636126a7132499ac4caccce2cc773d8992f41b68ec347c2c8e8c98d84892e6b09764a6c2743d649dcf609b589424892a7923a991628ea26c93390b245014749899a336924a8cd80d1d1eab)
(br 86
(k 7 10 0x4093b2f4d8914be466f09ca9522324b312247a96430b1e254a2e133173f8a51137892f45e8abd48892a5d0b14b17909ec45d364152212529d932f4168a515272173d90a4c29e7297890a3eb6486163d8274f34524452c8636c3)
(br 76
(k 7 10 0x90b255f06695d3623d563dc8c24d365589b0d6b33dc5c3d92147c2c193532c55627a82a44cd486171b2461b523498928ea573d878a6c630c935a4c19d667ba593922659a44484f68994ec98d86b29c90ace172f)
(k 7 11 0x5ea453912e2f66ec924c9c99219b01324da324bd415230b0a79c9920a682a9d22c3242538ab4a90b25e932ac56e42c39c849d7b0b0974aaac1764214a959cb0d22282ab42c56d4d9099ac3808486730b12724f3985af44da5e486169310166a42202486735f8d93948616c326e33646a984e57a52a449527280c84cdafaae4a8f)))))
(br 139
(br 137
(br 101
(k 6 11 0x25a9d03daed9a4753b45065a2a5a911012b8f68ec840f6bba28571ed3ab123a36a421f2631ed22a51124c90a488ee9483e50b451629d438f931b24514fd6483f5f31d358a2b349114b213f68eab)
(k 7 10 0x26cbb0a590a0228496a75767b1921acb327b3b1667b5d82ccef1d324558f6bb9290116653aee229909d176f1978c62ecbd1e2a53dab40b34cced36132b30f197be5764dc9d25abd137888ee993d8a198a5d9ed56fd))
(br 128
(k 7 11 0x569326b0997899c4c86b315271b0a29f44cd543db16369b058c6c7ba299a2aa334f92c68b1b3e8932b4671622c4cd4d9ed8b371924c81ad26852651219a62a6cf7430b3a668a078d150a99438852759ab31392ad227ea4226c9d6689d0f93c89daaa6490b247ca96b4ac68acb)
(br 101
(k 7 12 0x274cd23a6d13b210d6217394a4ca21d3a9109d568cd8e937274668f2274f62750f450f7215d835966650ee9d48a64a29314e87ea863a254a11423ca7576b11fa4ea162630b48945334fd1f285a463aab0b14293a276422c51d7e859994ab27522c9)
(k 7 11 0x5894a49a144994aad13a3c58a314bd2c5767b23662a625593115658b14cd3d878a649893a931f28eaac6698a7ba783c44295cab4ccc4274574989955c542ac9d9889caf4fe12257274f1499ee869b19258858ce4bb4284b926c91e2a55688ea16c90592366b3790e21e6e10e6da1aed32a710a25d5a3353a27457488ad528852b5922ec9bc2c1e34f359ec3da76858655da1d32b3))))
(br 144
(k 6 10 0xbb14a5926c85939405565d8ab294b20aeab4dc942c53b4bd0b92a642961623c54922a726d2614ea561ab44354a58899216a52469ba1ab1438592c4404c992c2d56cb)
(br 72
(k 6 12 0x4bcd682a4c828631767789b0c55986216870754150a4393b2ed0b9bb0c82936ab92a3c53a024bd0b92a269914a415260d6a744d86ad13252886cbc52c2d0e2274723a6b42d56cb)
(br 54
(k 7 10 0x19b012529ba1abb04921aa95dd14499921929330d5218649aecc90935da0264aa6d31b20224a952f576156bb5491166861a145da031119a2ed0e1acbb618cd55c968a8f03351f2544d76648f94bd0114f5dc947c96297c4e8a991324e99a3350d0bb474c997d150e064ac53b45132b4b3556cb)
(k 6 10 0x226bb05da9d86202a749c6c448ee46c91aed4e9910d97a0a89ab44bd05335264dd863589330d7624acd55a3c284852752e449394754a43646274cd2c556cb))))))
(br 143
(br 97
(br 126
(k 5 9 0x22b4712264d34a3a1697a42808979c9d44895a64c1440460d64f22749724592ab)
(k 7 12 0x94a72750ea3365282a44334509e4b4a5291a455648490a7291858079b4d1e4248672754044e5219ea16414cd93a46368f10a4e8a2a7491918915289d28a289e62a5151554ab416cea5690540494a3a92a0aad2aa4be4a8e88ed05010d7293688924cb675ab84ec0447ab446d1246d2646d2b42cab51d1e75908790792b26f92aac8092590a727512f3583ad552566ca42431b23eb246d2f94c1522c1))
(br 85
(br 102
(k 6 8 0x1e647253f423491949013cb2c1b475948f224a8ed65410da3aa3b2948b042352342e563f4cb2ae7eb063a164791d52299)
(k 7 11 0x23a47592fd1230bf31474f248d454c51d64ab4ac8469e4b1a283f8f2ad1921e55b2598a3acb15aac8ad988798eb04314c94c8a0a42486727560bd44e58a4c95a6585b2526d44d0524e4590b3ac8582a51323f592254a544c85a8f270991e33d898c94ac7596132f547452a265050b7aa3b3d23a2ba4248505a383a9e5211330585c9d8291))
(br 73
(k 7 11 0x10166ac49382fcc5361372f7a856bc4915282465f1b11b414d24cbf59ac512f494c52b6628e8c521a90a0b270eb1d4892f24f210789a66305528489373d4144c8ea48a0b0b1323a88d9d6424e5232f7a9292b30b27b2f2523c4eb1d152428eb0109ecbe361372f94a459ac1)
(k 7 10 0x182f515a60a94304fd35b34569fa335829b0b14d8c12454a4a4992c59acb19a3f427592ad14ac14d8c118264a444e50a6095348a9458a52cd0a54898d971713d24246e0b27609921393a9052726f48b05ea0e66289123a7311d789bd82996684cb1478ab42658a4851d24339272916095c478916595a20a8f2458223ac132d1b182f14c9bd4b0b))))
(br 137
(k 7 10 0x80ac41f94ac114aad3246b182324c1316769b122335322ae3e4b397a64c143aec979372767e0c996922814a4de31b2c245324c55a2b4c10df3fa18569834f339213e51d2026494a668f94746f48cfd96ab)
(br 128
(k 6 10 0x1454844c95a62843c953d5558265a4448a422cde2569fa21d823f4f91554995650d0ec1a793f65c7448cf96296628b1b58844ac5fa075aac6c0eb5549522ab609450494df3f48aad96cd)
(k 7 13 0x3e4b3166fd3044eb2c7c96621d823c5313e4b310ec1a78876585f11b13d7cd0d326498a1331b2ad826f93a4432c30526f12765e192a28a9b25e24e9bc2b5829318a23ac9568f9475824753165aae9e9b10e4c89c93291629592424f1f21375597a3a87609272b493a44609231d65a9460996236789574f33899156b32621bd2fac92f94b052210e50c5593a78d3cde3fa6576cd))))))))
(br 99
(br 122
(br 138
(k 7 11 0xc119632d3e648225969f3264ea30a3538a93251e59d969509f7c95229d3b14ec3196af1662548530457a7596879c847a55932f27232d1d25e15e63126479d4434ea32cf9434ce32cb2879bce54a24e49d3af92a53ebf)
(br 150
(br 96
(k 6 10 0xf649aa444aac13f27518a34163e272a52a66e8f25e30d462a60aa708f21d5255acc24e7d5195628c872153e25f393e54acb02cce54a17c4086942c9c54a1d3ebf)
(k 7 11 0x4f8b2a513e9d244c9166a6aa4276725480d73957c7c224a59c9f2a72722bd92b342c6c6484ed932f5992f4e4a95f9391673f95848a02890b342b24a90c9428632ad2229a5597d53398fa8c296568f96623c43acd2227e21e6e8f12a29b3935c7c8facd52b71123e52b10e5fce54a24f4111259a7e57e7a2ce5f393e52213e8927eaca5e0b2a55fce53acb))
(br 147
(k 7 12 0x29597493e45b84494b1f518a5658a31924f63e65abca725ea54288faac65cbd3a0a37ca74389466585942a957f390a54acbf88835adc8fa8c4dd1e28d7ea59caa45590514682c7d374790120a7525e82a4444922ab20aa50854bcf22a60a9f538b49f43a922a7294ab0a3a08ca828f29f6588e837a3c9310a879ca944e869429523ca7d7ec1)
(k 7 10 0xf9101b48892449f4742267b01ae8a74049f42b048fa6e0f33780aa43c92a519669789da8caaabc57cbd9617c608a547b0c428c91e4954789565abe6e0b3325462952b3b09d2a4a34494a1e582c316e2ad5f518792555223ca34e879166c942abe3f39))))
(br 97
(br 143
(br 96
(k 6 9 0x29442875569e50510134a8c3f875909462145651d9ea4e753c8568ad3cd64a982a9c3488ea72a5288a511b25558fd49d1d3a8a9122808fd56d660a6b)
(k 7 11 0x444202893bc6c478b15b86b56d461ad4a10b5924b3111ea58dce4988912bca54791932435ce452a4a9ca44295224c592852b28eaa546153055bcb44a95a4953a28cb713b251924f93b5ba5475448ad06948a3d4b2123a9185927c1f67211a791a6b21493cc950528ab662fd))
(br 83
(k 7 13 0x27c56abc13f2d4150a4995e8f4fc49d1547aaa4851598cbc10542a965f191468d9254e44953947cec51abe4e455393c46d0eaaf22a9ccee5f0d1461ad31435824f93944496abe82b051e2b2455468527a51a0ac10c149bf4ac94a454599d957119f87890a36a4c78d643f51549cee5f2b0b186939988a94e4f112b155682b2859c9e2790851ce5a216728aa551e0932151e989e58337)
(k 6 9 0x2b4a50c1569e4870af296728aa54215824e89312a69215464547e9821473b8a9a42f9058a8794158285568afa9a511d50511982a142b69a3a8c1829a54b2b)))
(br 142
(br 143
(k 6 10 0x35aa55b9ca941ae725053952b041965fa958218a2ad2a910b12fd965b8990d6a951a96732d08ca5499658750f657a544c8955197ea59cbc412ab13985fa64957881d532bf18ab125672fd)
(br 155
(k 7 10 0x1969511e658cb58a9418249a949ca4a45622a947939304fd18254c456616660d647ea2ab165a1c265262dc871e33d479113f4995989d25a8aa94951fa8aac596af16222b11548fd24a989669913a4cb2d5e08f54c444b6229cb0460a2a0ea9d9cb2d4abf)
(k 7 11 0x10d494569824ca9492abc305253f50e3492532492a655eb32fc60a4a5fc9ca4a7222b553c532868a512af18c9390f14cc049c9e31924a86c9eb6cb1272a64278a5a928bf7e82a6033f17cbf13a4c91554a3c4554e2fc549212fd328f93a96221213f4e6255e28acfca484b54a8f4cc9d972b)))
(br 147
(br 82
(br 101
(k 6 11 0x10d48490a2b4925624a9d4544ec853e23e1ae4b2148a244895a2fc48460c14e62da3e56992422fcc12d2a0c863e21c60afc4851e8f9cc56d5e5fa3e6b92825e5f9d53a429236923421cb248d561b39)
(k 7 11 0x4295f0dacce495060a4c82a144293256abeb6214912b44288557a6f3986a9c88842ab4c1aba7e10aad3053e4148710e82adcad12612d82b0511349948896e2b4b607560c15269947cac10b39569824e6360ad31a8c928a99ca541cd3249553054784788f608895b9d48d982912b428c42ab4c65588f3a96f3935c7c88886cbc216723064a8f3a85b2a492a140ea34a3d26c1256929258fa8d3ebf))
(br 72
(k 7 9 0x3e4789b48906b31526c115e28cc149c346089515e8747cdc2dc69478499bc82a7c414d28f60cac28d562ad6e2dcda13e55a8cb7448828f29f0c52ba4c8f14e0fd566b60c7c55892a64da20227e4aab4490d13f6511f559014353f351321ad564fc9582cb)
(k 7 11 0x6347b24ad19256c35011325696e21c0ea998095a64cf51f3703e64a8f132a380afc5191e5b86493e5f10a47933252de621394864a8da648f156495924fa8c478d6b744c7c589324c6724f88911236a64918ab27d129d8088aa655acb)))
(br 152
(br 87
(br 143
(k 6 10 0x57421491658858d89527445e7a859c864a1482a464b2d13e244c92b6ba3987927673210514a98a2655a214954153efd07d214954c84c95b219789506753861aea94c59c89f0954cab5faf1)
(k 7 10 0x4bc991464cb24568ad6491b4953215ac9192931269997a9cbf25a9093e5682fa7cadad92d4851510a4894e5fce62e4e49cc8456bc51597b2c6589cacc7e9e29cb2d0e2ce9632496a2a56672cb588f115a64c54b2a928894e59997399782150ea52657f37))
(br 101
(k 6 11 0x1224649151d2b4289139cb43089139c844beba6087d1ad3a1f28d4650a27c92d648fa7f3d0b2bf09f5886b5fa742fcb2c127a919688ca443ea7643390bf9b842ab49f9f83795b3b0da4fa1e5f15)
(br 143
(k 6 9 0x4e92542ce43049e46d254285f244c10be859c858adc29e0ac139cb427925308671367211f252dc4c8d2c139c846095a29d32484a32fc2de2e304b728d57630e6994ee72f1)
(k 7 10 0x8524c4acb51145c3c5154acbd372722c66e23d1b4467e21478d8c8acee5ea70ad11556ced113492529278ab497cac8ba7e978911650e05943cfd2f9dce50ab3222494a4b044550f114f89d30460a4c8b90e3388897d3b2ca1672bf))))
(br 82
(br 149
(k 6 9 0x8f2fc5b9821bc73658bf29ccb88cfc6592fae8ad9c88f54c845f89347bc44994e445664153f4bd6e518731bc2ab194e5112ca1d964653928c968bfaa9552aa7543c451f15)
(k 7 10 0x10a60a9c92afc90a4ab322acb1255f88dc3596484f104d909e2398fce453897a8e216731927257c95664e4f11465391f218f847d47392721ccb323e332d0e647e732165a443c63e4e48fc85155388cc54f15980e71948c8442c5596ad))
(k 7 10 0x2b5210ad53cbe322b64b5b15a554b34889ca464a2461acb22a3c5223c4fd2cd15568495f28aa3cb364cdc15a48d344e5fa324ad246435b09956922cb3d9210fb391e224e429109cbf521adb25123c5211233911e51848c84fd3db25671f)))))))
(br 95
(br 120
(br 126
(k 7 12 0x13709f4a9322f4cb4e96610a9f62862cc51d508951127ca74a1142993ec4c4c57a4750112d4c4ee0f6759ec4d32af1398b8bd958b72f45090598a66261e5391311a53e5ba2448495aab3112a2aa6ab2ce5124f582998fb3428626c3)
(br 101
(k 7 10 0xa324e9f0bb4c8bb4e82ccad4226f6107b30666854f8c12763a870bb89a3e22a7f9ba4eaf131898752749510a4acc442a86322669cc741b543199b890ad24c6728913551b064e04cc86c226672890fe518754e5264fb063ecd)
(br 151
(k 7 12 0x14f12c95a1c95898a0e2e9bced272bc3d9697ca6220d4a2bc49a94a727e3e12d3d20b2195b348aa5a8f8585693ec55422ec3ec545dda66313085285864651f21a8310b3927d4a5542649f5ecc452c7d9ab709f429423e89d23ea727ca16689f4ad3952b0433516958cd256a54194f49ca7a4ecd30c93c4d3ea3)
(k 7 12 0x202851422628ba4f3342a7c9322a969267d24e28e5acd12d4fa1a19c9689393a8e56a52023a8a1618892659a49c90a5a3a8758cd1c449334dd2742a7d4ab711f6690d47d4a30c4c52a264958fb342f41869e9dc7cfe4350aa55b82653b2f656cd12d95a9413f2b66827d7b2b52c5c5995b2ccc16689f2925ba4e6752c7d4739))))
(br 134
(br 144
(k 6 12 0x65a9cb71826594e5b95229e725dcecaf16ec30b76193952c7c2bc9ca964a17aaf15244b0c88a4a9ca954622aa92956e1e49ca74a565850a1c9ca958327)
(k 7 11 0x2d236b2c88aa432d3a1969d2154a11e5ba241644fb2d3a54c8d42a9666274893e44e90aa551ce414d889ea9f294a90b4a7dea1654b399984fbd49ca9546c107d152c3294f55b87ad54c11134f842a94bd41a8e5e2a45054af9928f5284bd46444cfa7a8a352be59632c999473b0a565946af0b79bb0c5b9461fd339bbd67315))
(br 155
(br 126
(k 7 12 0x1114caed390bb2153e4c8996288510a995995d22b474748aa3b315085dcc53a454bb10a5d98a9f0a18a90a27d76990bb4c84ca1444b2d3e9d3ec4c8aa025d833ce4bb988b11768aa72998eabc112935794e23e9521422662bd4f942cd)
(br 153
(br 101
(k 7 11 0x125988997acb44750e2655e1b5ea21d274e54a9d0a14389f7a94ac1182429325891d2c29ca4b314e91d50898c4cfa274a10ea995787a8fa50d25194e433cc54b15027673153e827cf23ba766215e5721d42cd)
(br 91
(k 5 8 0x854e452b041f4a5a4a229cc54444bd4f91152b344752752850c55868f)
(k 7 12 0x1ea872bc5494a474f5439312cd5e4e51561a3c27e62598a524e9f272809274fa1ca614a4e4cd13f154394d3209f98cb4a92627a8f52bd3315338285eb1515e2b90ecd3d8a5131579872d1275295e618a4a729d284a50af3ca64a97ac551f1101958b110a9889431d4380ca8788a7c4fa859a096a3d5250a649898a13a3aa1d1e2626550a7dea222831524ca2f1d0cf2b29224e8f54a7c7a98a98ce54ac1)))
(br 138
(k 7 10 0x263112dccb23c5299a0f3314f9111323cb2deb5524a11ef5888792c44c5ea66a6596bb2624c42a87998a3deb3914a669ea98931b4931127529ea8f928892648f5b88ca2698a942ed32f533414a4cbd6aa15e43ac44791743a657769659b430c7d588cb11d65ac47aadd421129cadcc1528a1227690a5285eb1114ac14084cc44c112b4e622266d32f15e1647543b2d3a29ea51663ba7eaf06152b0d1e7f)
(br 150
(k 7 13 0x32c619ea52a14a916e27596cd1317a93166b044c8f514b276599a54d54618c1334c319aaf98a4e10ea50ca338f6997ace43d4cd3d8f560aec3d91e3356e3d443b35830115949cf50995dcc64a3d4a5608a53d489cad1d0af27e98a1d32bb659b461a2649452a4b39132bb988997a9312953922497a6412631ce55e61a3ccb4e8bd29452adccb25e996688ea1c4cb34508cd2ed394cbd4959069ca95827f)
(k 5 9 0xa514aa90a5478531f252a3e22272a565a7419c99888a55b8a565b34c109d14a60a3e4a6d)))))
(br 78
(br 147
(br 169
(k 7 10 0x991eac115e1eb3907527ce241c443793f2552a3ca4a4a9c87aa65062f47c8f95eb36021131f24aa5132f54fa8c0ee9924c80a4a1de6216e3e9f66899183397a82cce48ea8e28d219c98c49512495319ca7d4acb)
(k 7 11 0x25e9922230ca592a3cc1098b34f53b8f514298c950143b2c1768f9298224a87659b414a8aa3e4a28567059438534fcc4b38871de62991128a92b52a3e221dc3e8776694a9f20227e6227e2a262779ca1d9614a9f24a958fa49501b3a6250a1d8333272928bd30e02418f91153c8cb449f2630f2bd0f53ea653e20c17c3ebe5ea224f966a7ceea3))
(br 139
(k 6 8 0x3f47e92b9c92520d5e13f2566a8c8a9319c915484aace59a454b12955ecb1964c8cb4f8cb1827e8bb65c4d0e25e9910680a8c45532cb5784e6d32f12d2d926c11318a892c7e72a31259cb2d4b61)
(k 7 10 0x334f51462f4fe7ec4c4c97aaf1ea3d47f227335a62a2626199b2b909193d5130da4c513b4c54336327aa27330a4cae624c626fdb7a1c518994456928e2a4ad3190a9c30c65b34a5908af30dfa13ea33f4ee1214cb3422546c312165a954f1f)))
(k 7 11 0xaf3d4cd0cd608af3359717182889eb15085334ce60852b044fb35961f2cd14a7ab048a8a560880be59b11085529014ad554c59b3951c9c959159895e455862f651c55ea474f52bcc315e61c841a53961bf63e2a410d2128d829f2dc5b8b7549f449abc429525b882a432b608a92431f18254cae22214f59c8c12a45b85b379b444952b4a728592a964e8f)))))
(br 91
(br 143
(br 120
(br 82
(k 6 8 0x4b44cc745651396853a44b1a629f132ad90cbc90a3249e5a4152d46531aac6c264bd2bd1e264ab45c44acd9a09a2fd3c8eced4622e6711733cc5270a34cc74d739)
(br 102
(k 6 10 0x9519653a44554ea2563a9913920a36a9d2229d32272792652b31139809318ba0a5a44ace4ea2421be629f0ad99d2a4281aeaafd3ace532890892029ca154ec113e469122aa6541522b3)
(k 7 9 0x25465c4c4752a44e0a6d1695060a0ea55a56722550589a249a90a0f6ab2f5174aa0b3112d3f50589acc1dd0a509130eacb48847a4482ab44f57a4c8cb82a142f4d29ca566212a690ba4292a9113282848a735d4acc512af)))
(br 141
(br 102
(k 6 10 0xec671cccb122449dc8ca426b11a4f87348acc224918283b93e999889f0a55399659a46335505f9f8ee598449dcb3518af90ce44f94628ca92b8a34853f579054b4969ad82123594ed6701)
(k 7 11 0x4165a9ca24968a3326626d14682b0493a426092751d524ec25552489472726672a50ee659014b428d4b39938ad27cc914b3998abc4e4a9538c92448f1d8c11d4938a9306b3054f93924248a246d3bb0c2460225b0154901608b31ac4c952194c948a543593e264a9244ee2f49959a8e72f5))
(br 126
(k 6 10 0x73122296aba64aca629139c4c898e6af20226662224b39c93115f3932b344c498d4c4aa0b3f5786b27295415868f29628c13331a5c4d22284991124ace55e2629c9e42466260a659aab)
(br 144
(k 7 11 0x2552515a64abc1ae4e54a9454a62122649b5861235d4e4a957d84192a9b08a595325153610cb92c9d224c4a1264224faa9202951534789565a455e0cb8c984359cca6a4b272c33909557aa54a1234d4e4808913695ea914e4a996928752452bb0a659aab20a8983eb046d61882a255e0da48c9d392a54b0d)
(br 150
(k 7 9 0x18695186b13044aa4448a3a1dd5ecd182548994890114aa95885b0b34f9fc8b97a910f59c89198a659a730f5294d62a45ea452a192852460a8f0994e5ea4e54a20a4aabc28e72f502dce4d651a95522bc224df2728c98c14a69531348852c64590b61dd46a91829904ca9ccb528a76087359a459aab)
(k 6 9 0x1ea52c44488a324a2ad2a51a451212258cdc51c354b392029c848cc465a9452ce556cd0a533556479053349214a66a7d011b6d24c54124b5908f92a03694e5222d25a6029cc3546c1))))))
(br 151
(br 120
(k 7 10 0xa12770d0c33f8c34f91757cc4465862be628f14f2594615a5129586668a513182b0e1aa70872f90d10b315789f4c59acb091968af1a4b395aa535842a952d16134c55420bd7ea54a51923257a5799705057a65762f4994f95a64c5662284acab448b261b13)
(br 134
(k 6 10 0xf549c4194e95b04579867a96914a48b2e4f39082cad8657857997392a54b211523e893a26bd22693b2c2163254a733b528871473b61851ad31327627eb6cb578c91929ca8deb15)
(k 7 12 0x5b1133d50a20d8216683669fcaaa565d9926d232988877ca444e53130a223e499324da30ccd2bc30ccd2950645d5e7f0995d9926db4c546693545626fd11561a562d315989ea3d45798627cc95ee621926d7ac54fd9ba3ca78b39d95e0a952a0d8613ea732c42922b366828d9a54923553241fe6e29eb351ce5eb1b)))
(br 147
(br 71
(k 7 13 0xaaa5b2b182548a92d842b0495c94da3e5010855fe572548cdc4ac77489530d0a586bc454898c950112b96be5227885486d2944ae9af948cb427cc97ac54f1b3a54b49226592d095c951d52aa42491d36b046092d9c93910f2d7c85ebe4c180a466e101b4b045290b39868af2029178cf48da1a304911970d78c14a794a57a0295925a08a532c92996a6c161a32de321)
(br 101
(k 6 9 0x4e4cd24419b3148aacf10cd1e3212368693178a44bf3f1ea46cf16690d52878a24a548a7c4c92a52866a96ae2ad0d9984a9134cc544cb34da3c452c36421dc559e286a1d22af)
(br 83
(k 7 11 0x5244e61af524266857515a6a866e28498bd6362944292150a449cbd61a2022730d4c52285285e25f06d29a919b829a82d3d4648bd6361431378890d353915260a431186cfc334ca33499536d2294cd24931488a555c50a463644de214b210c12260a3ca461a9f)
(k 7 11 0x28533244668bd489dc2a5ea4e54a21cbd48cfc549314a942528cd4950d36a662f48748abc5899a1d54a254b11f23ea62cd99a7c4f90520b3f20a6f242415469f86cac50a624552d22aa14c69a2bc24a7e22169a697c5a6425a52188cfc448a342882d3522214a6a44ee2434d29b1141a7ca68895643cd36424442f95b4d5494d48abe1a1422467e2b486a455e0ee44a150d0a5419222450aa14fd35e313))))
(br 87
(k 6 9 0xa14347ea2b1d22a788612ec7325b3912af1accc439873285fa4b4358bb50bf5568692121b3729b2d4c5e31319a4e69e24602988969f4489fa8aa8419aa539cc66e1fa8aa84992549ca45564561acb)
(br 137
(k 6 10 0x4294a7f07fa69944fe6a13f4b07d2a95b3f39bf46594217654a97611924c5232d12266bf67eab4349682467f2d7e896a628512d4f8ad9fa969af1)
(br 102
(k 6 9 0x27e126ab13b80a631b3c69ea71e2245569f891214244bd9b9cd3e1a4911e28514a4893e245e2bda7acc4e49f13f5393f018d84897c4a932489bd56cb)
(k 7 11 0xb3305151fa8a994609522a4c1acaad0d27298a6e59bc44354e2546d65a626083f8759fa1c3c69ea359a4413922b3b42952b19b843b049ca44f12368690d46cf198a154e162829cc9f4fd1d10d42a724e62a4dde29fcec162829fca38a8bd46e422731920a909473178d3d6645486ce49c90e90a4596a5)))))))
(br 87
(br 143
(br 126
(br 102
(k 6 9 0x2023389f659e424cf142828902674ace449877098ab33733acc8bb2d3e891173384f84292af19ca24ee46c9cbc54e99)
(br 120
(k 6 10 0x9f2f46493247996254993b939324bf2317a6485e95d173593d4784166289af489b24ee3249f659ec8989f658a4cb44f9233d226adced928922e8297a146852249da45921948541532b3)
(k 7 11 0x3caad1b1318da9d3709323ca1254d22625f11e7b3c858a26acc05124c489a4282acd327315a2cd3e27537649138889a93796c4e022b49f98a145e891648cb1dc64a9d174e88f32c9899c9eab27745d5618b2f4766f39)))
(br 144
(br 101
(k 6 10 0x2b44ad744887b4e92b390c913a4aaac99a394ef1132558894fc9c5593222e82a253ecd13e5691749d22a5)
(k 7 14 0x202648951394957a9111301324d61129f0bd9ca4444c0492b24ee1174f99289139495929159824d1301244c953a8c789921e3396681ee4a9d12af146cee25e3c672cd538754951b3c566990c9788c94e86b1dcf62724cbc54a3c49d1329159ab44fca51392a4f12bacc4e64b3127ec3a38122639ca9493262c930d4e07552c4451cc9a9c964e8f))
(br 120
(k 7 12 0x5f1eca52cc6b2540896299b5b3b88bb34d6324995385f404a759a8c4e51e5393e146a71ae2f2f13e559923d8828d653b2427d46cd448951ac66a9d4a28d05146cd59c6c4292a224ea828a1224955589aa74ad21475415921eca993e8914f3f2cd32cb)
(br 150
(k 7 10 0x632f42faac808c92cd4e49ca745cbe9d14e8087755b343d4cd4c8f547cbca9a2e538ee2456622499324448eeab519012b24c9529110ac947c94668a59384fa8c7b294a6c05ea27c9116266cdc64a9e62085649014cbd451b35671b099808a34f88da8c8f6493922658c0445d0a92b249ba2e93a7d3a3249caac2952a89cdc52932a710a9cc5c4fc9d22214428ab45d033920255d4745d3e890fe4fa659acb)
(k 7 12 0x6788880a25461129f65b3423ccb2d8cb488a5214cd11252a7444c35473923288a024448cb247ac04da405221928f32c9d24a538f59b9014944abd47acdca7429fc0d68532d123d8aea554a1ad66911019da4a29432d3e5f93849a24b353a8e7227d01132216026d0be44966112679c8b32728980a8d9b1b)))))
(br 139
(br 101
(br 155
(k 6 12 0x48ce4cd092cc53e649315da72325130ce3b8bb324db31428873e51d12b3144d22263394cd9b2d1622ec2cce59b151f2598b33e626fd)
(br 134
(k 4 6 0x113052ac53a1dc6b21d233916315)
(k 7 13 0x1271f2591fa90a2a7ca8466acc2953a274ab48a3a66a43191219da4e2aa9f2759b01085529214e9222649524466a429d2435f3b89d091afc6d4f310b17c89119ab39c852c84cd98915284b32428d84c90e4f87764da64f314e88ace4326433122a90a85564d53920a7d09d9c9fa1131b2759b5580852a76334f14a5092d59892cb43bc9e62484225932d142fd1f24a92d4cb355713)))
(br 137
(k 6 9 0x4b429d3217ca751851cc52d64bc44ea1a28cab90931146ab96c94334fa2ed426289ba14cd9f8990c980cdd66214c92ecab7c81ee7f2111259cb5e2fd)
(k 7 12 0x15a7e88ab25469d0a598bc47c8a32725dc84cd9887c9ac49b16031b0a556864913393c51551c342ae41a9253a8de27ea361e2324a79ca8e1a3f52143490a0a2433116942ce5462159b1b92acc49931419664bc508b1336631b25eb34c93908397bc499a5f15568a13148ea0c4750e66acdfb37)))
(br 101
(br 79
(k 6 10 0x284ad1393aa4486a14156774e8f5414fa434f14150b3114152531436663243e9e43ea654690c542ca947aa62454f1495215084e8ea1323ace5316696c91484b289)
(k 7 12 0x4862a1e30144901369dc4dcf19fa1c78a425099a28c78c862a4dc853698c3a891a2a9891510b31929dd3224489a0a90a6482a1531454c6c913a868a3486624dc3ba429d4362a1b5374350eb109da4a42869370ca50c367e2c4829466695ea6a513952a2a274cd13264c54ee0c9245133514a9299a592c6a60a59c9930d26a3ac067eab))
(k 7 11 0x6347c9480849a1466a65eb1b3c44891e2253932546324a556c342b431a8c66a6636788c9554a131464a7464a3e4a14a61a3c58a8c52ab497a42518a356b261b5b0da4881fac4cd1624f9231b4192546c8d9b5572453255c91262955693949492a1c788858083c96c919c8f992cf51f372663689f4b66e869114bd324dc485930d3c55a19a770c95084fa0c7798a743c9127c92564c344fbc54713))))
(br 83
(br 143
(br 102
(br 141
(k 6 8 0x1192326d3f444c841826fa3a44528c344885599829f1622c5125dc55ced6613e8924d83010c12ceba2cccb304999f85999d4614a5999e4339)
(k 7 11 0x4f89330c9f39b0439b2c5898660997270609cd3e3052630532fd19632d3e0ea9f0659cc6b96a65820de4f8eac128d869d0da528339e4997e8aca44fd4e43f52139a4e48539aba6582119264e6911327f3f4468918c93321122304f32765aac265464e4b37e9052ad961354b50a9f10562a4c7913d3a926891573926a9e88596a3a9ca6582f1))
(br 97
(k 7 11 0x146244a344c6c2154a51827d0b6914a9128e37390b3a44858d89c9929d46d472d14a254912245743444a75463244ea248d9224e8db310a148a951f212ae519398689ca449f13f3796852a748f14b0d90896c04568f29ca4282cfc5743ada4f290927485012a43fd660a9f8db049c823cf2ab15b1b9894b1cc8527ec93694946d82fd)
(br 82
(k 6 9 0x264264b348c6c42922cb1624e8b32552339091628c54c95a0e69165c842b58af12c29b921416364750578927484f1a4892cc52746c8b92213d2795c848ebc53248672c1)
(br 122
(k 6 9 0x13925a12646a8e72c50c92665a1231b28e72b31564f8ab27eae24d31405394894641482a7c4f93948a64ab96939272910915588549c0416c735a4f282a7e36c1)
(k 7 12 0x11b4995678933311b4891274e4f19892746cfd3692744b2478a2646539146930f151b24999891b3f4c936b14518cb197213c44c992fd89acc4f5560e642cf53e8e9590eb390f22428093746e4a793a91b82a7c82880da492d64f29caac20321a9905959050e6794fa664ec1)))))
(br 102
(k 7 10 0x852864ac10932858244d2b7eaac8aa5e28419d222acff2d6093b7ecdc2cdfa25b2b40449cc582f10931be9e21442b0442acd3e0c13169f3b80c6c17c98c9d3e4e49f1fb3f9b93912a489bc1d53a3c92748a7c484fd398f2404da17c6f48cfd56564a7ce4828b1aac0636cb)
(br 82
(k 6 9 0x4e462a64ad2362b32b82886a143fa8442d5d2f4392714998a3a96bc626c113e56a2a13eb19c89f4853a204850b290a2a9ca4e87608850d643a43392729093986c9d22cb)
(k 7 10 0x969e32f28c90b2c90897aec42a7e5a4c462cb5e2c10e6428f95d86098a5dcb5e2fd0c5518b37e89d659250fd3c542751fa51b15831d0bb6586597e6228c9fb2d6614262d6539608cb196ab166518bb659832d182599f2fd059cb5faf189897a64ad324428c936b145690a36912cb262929258d89cd7d0510b6986b064e91))))
(br 137
(k 7 12 0x2fc94cb98a7465b346593ac10f9544509976960c344e8b32ae4a1769108948aac46566496629d6588124b3160cb498966608a51f596224b332c246c2c155c84262a35e9762955a4745660a52834d243490b5962cb582f11228f8bb3e88d2932d59830a24f91667c9f4609667ca44cd5589fc74599f45ea3f013e66e0629ee7f2118a448c5608c51230559cb5e2fd)
(br 102
(k 7 11 0x46cfd1467e892cc44294359608fd465374969eb3092a329d2aeb24fe6222b311828ea62ab12299a3a496628a9fb37438a348440bf4989312ce72226031ba78112770b12eed2794e8798d892a725f30557314064ecb)
(k 7 8 0x51af434a6ec1058a155a53d46b31394894f21d0a2c53a22a6960b2c60886af4890a192a1ac1092ac53a1633986a9597271821fa24a3aa8582875988aa7450b04232b14e8a360a9410f395993960a45971d))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [105, 104] [] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2)
      (fun q hq => by cases hq) h3 h15
