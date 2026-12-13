import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H1.R1.H3.R1.H1`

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

def rootR117 : Nat := 0x10200040000000000000000000000000
def rootB117 : Nat := 0x20000000000000000000000001ff500000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val ∈ ([102, 124] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val = 217 ∨ x.val ∈ ([104, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 122
(br 91
(br 76
(br 148
(br 107
(k 6 10 0x2870b14f85bcc9bc0ca7c8ca5a6e22e7322ea311765c0e3229f0542d1791a3479a4648e1a33e0685afc6594e4dc9b92b2f85b4c91a1a2048b095a79de1625b4d18a49bce2eab)
(br 72
(k 7 11 0xb534c2ca86a9e594eafc96a360fecb2fe8632cbf86851996bf34d0d3bae4868bf2ac9a11a6f3b477aec8cb3cb29b24e235198d93986a9c15d1a33d56234ab53849a5d9614655a9c51a757e7d176274cf5f853c15a614e8d9f5563cd2345d1b34d2e2eccf1356a8f)
(br 121
(k 6 10 0x4f99e33d8b1305cc5455c4e4e28305435139b840ad48d8ba3c1138bc8d374691345d3727e9bac56a55a6c16240a3d6a4bb2c4c616899131312067e96c2ca0c0e6ebf)
(k 7 12 0x10522f2311b58877c1642970735899eb519ed326258a0a91862bbd2e6987726d6a0ef18abf89849bbca782c842d58a25489b3cc55fa0672671967794e29d0b0a99886b23cc3190cb8b94177c8d1a5a9173bc91986cb4b9a640d1329c989473be8623c7d97a757e9f047a269b11a55a9e4e23ca716a1bc9796b2e2e2268d25ddebb))))
(br 138
(br 150
(k 7 11 0x26c3f8eead17e717d89d45c5f8c74b3e83b6a69b3cc31d2c6f478770ee4d8defb2462ad36798de8f06f9ba2e7dc0a447da861de5b1bc379e74f0713be1f434795b29d563ec56a1f435c85a6870f45e1b4111e5c99615afb15a8f4593eb1)
(br 160
(k 7 11 0x12e2b49f3fae45f936ab0fb48d2f5c893bed561df231572f18a378ab4bd3737b199c2fc8fa1a2e1565dd0c2ae26f39385fa044895a779b88f97a745f93617e6b26c8f4f8fb32c3ece2bf26c8f4887111342c47cbd275f90c9b5688991f2779a2c538771f62e4813591e431be1e32ca714e8f4f8bf32de6d3)
(br 156
(k 6 8 0x558679bb4c9792234e43550fb4092f459a63149144636b518a0d387a5e715591e25e7799d11246368d)
(k 7 11 0x11156922b521e5dd341acfb23da6226bf34d3e44de65dd14a68b946eaa8c94d5151a1de4448147a2d1b5a8cf43cf369cac58943909612c521338b555444e374d4855a11b5ad2423e374d48cdc4d97e19c8991e9f468c513e8f5a8d323446cd347ad45892246cd347c669a2b45a91a3e91eb111e2c63691156314972fcab23d1669c86ab2f))))
(br 118
(br 140
(k 7 10 0x4fc9ba6c7dae4cb22e286b993a7c4b62e274a9a3e4ebb1729b92da992d4dd6a54da62e52f2b12d4dd1a5f90b6991725a69c9d56d71729b85a9228f2e67e2d5372acb99683bb5cbf29d3a3ec6b2fc4e956d714db5837b5c91a9a3da70f181485319782d5364c49365cbd2222669cbd3e11e9ba6ca6a561f1b)
(br 150
(k 6 10 0x172538914acd72fcc62e4a1c8453972c13b92b0f2a64692e0e6cb1968f5a8a735d5717091879375397e2adaf0b)
(k 7 10 0x558a246c4c4aca25851b0f1f644cb90a2a72c2712361f1b236244a28918dbee2f3121e4bd314e5f64c4bf32cd76991b12f7d893a5f43878cb35da745468fb43ccb2fc245a68f5ac44275f65f91314e26ed739c3d1b698bb2870f22ed755847cbc2ee2629ea1db46994f6187cd42edf606b1668f13698710d68dc4c28e36a787d151b21)))
(br 133
(br 107
(k 6 8 0x22d0d274778be539cc968bb4ea346290345afc1c53744937409354b497cc497c653ad30de498ee458670e28b6288b1dd3aab)
(br 95
(k 7 11 0x49ca0aaa8c8ff2f12240cb49ca2234e361567d1ad0d93d94165022d2a0cd5194b572612228c88d4456911b50d2287c666a4dd2349d2fa090d09f48a8343968388fa3b9176b09f518ad4587161cfe629d0a33b838ab51616b3915a79d0502c5)
(k 7 11 0x34c9393e6b14121b394b89d55ab4a0916c51722e65e4be262466e46c4f922b944c588c52c4ce48cdd1a4bc86c4c5e889a096248cdd6a102c555a6c4897644d3e87887c6d1a4e4bb45c48b3c9891b62c3d5619e911373e891aa93f29e9f9de630f2369f69a9c4e61a43d2d5c89fa5b3743498c6d6a26a8ca5ab9274554399470f98a5a316731b4691b33c46e72c528296ae52eef)))
(br 103
(br 178
(k 6 12 0x4c52122612648626fb3bc8f4b88794381c9c51c4d7e4ac9597f0f24295c4da645c6bc9d574121a34d27888d74dca726f214ae1e2acd34ac275f6559a7218984c5567dc462e510c523e2e23e22b5)
(k 7 11 0x4fe07190b593c3434e4f111a61ad262ad3612639aadae2046b21c9c9fd7e2f5115349cd4d4e0ce4eaac9327e7308996a4295a62d33bc3c17e69cfe422d4d3958bf2d46293aab0d6d3938aec3d3997c4c16491274879ae73468c55a91314e9d26290b155717098a6ea72fc34c9340bee1e2fcfb17e53b4cb58889325a738b88d3ecbf34c5f8736996b110734697e1ada721898fb2fc95ad42fd2b79cb61b47))
(br 163
(k 7 12 0xa721ecb35c538955a92e24f3944c3427c8d53a7446c9d2e4c64588b968ef1229b2aecb0e6d729e0a0fe7dae52e0a765aa43ccd6658ef4da2d1a21a164e69b5aac4116bf89846c6e1e44d1b21e44e4f414e60a20493da5414e49197ec186848e4f0d0b54093b1709d3bc3e621969710333a1e5da343198689afe42c5)
(k 7 12 0x13749d172732f21e93a2e9786093b0f35cbbb59e7050339ae79cfcee26f2b35d168d1194c61e50487cc61a4ac1de1f318d832d5b3123687a273940ad444e4e1ae79cc62e44c89ab44862ed79789b35ca72629093a48453cc636415827787aac4bd032a697c3e420fa97aa70f8c8ab22c81898ad07751c3c98bce36bf)))))))
(br 98
(br 96
(k 7 10 0x24235ca79a90f3ce829d2364086b94d18e1e67a6d0a45c1fe1e6341445b3c93a46979bd3afb1f65388b8088121a82a428ca2dae79afc1f44d4fab321a43e6a694e90f16646d4e479a4598a0c3d3643d4e514287da830f24e8bbcd02ab)
(br 88
(k 7 11 0x28c8b1264288dc3cd751916fb0599f887a8e360c78b94f0543cce4144d96482894d3e47013cd168d15a2e48187849bbd1310ab33b4c3338811c485119428e30108f97ab51623c76a2e2b5f72f202ef186485db0f8da5c6384dca4b225665ca51211e6331c809e68b18e26cb245d34fa20279a4d021163be3701252f31265399d0ab5)
(br 64
(br 86
(k 6 9 0x1173ec459218b9210ff397dc14338289f43fbed3a23d1741079a2644df63cd87414e8a09f70545afc60692a0a624ad27226a5cbea2236918cf3ee5e439c88b5451eb5)
(k 7 13 0x10f12919f1323d6b0113149d2b44d29a2849c4e5e25267d1424e272f9c882ce449ae5666710f8b8f30bf4590ad7a08d77da6c3ecb58981dd264699e1e22c46d1eb58088b45c47ad5e66baac2fde66ba022430f17f0117ed73ce8248c80d04879ae5454179c5c44e1e6bbed1a5047da83610f3a8961909c60a9d))
(br 92
(k 6 8 0x43d46fb12187a5c176027988b9752e7da74485f640556851211c4ce29c4e8cf4125eb09178dc861e798a6a9ced29a2465942a2e028d)
(k 7 10 0x1c5390e29cd4422e6e8d9461753b21087c84319c52f0ba38c153a6f2724a47dcdc43dda7dc6d460c21dce31722638bed3a8d042945364c55ab519643d391972f1f71b90845849d45f6ad09d7daece20fb3b637391c51a2626727443cef4bd3b21067d0c63cbd5b5113197a1e77c6ca297)))))
(br 54
(br 118
(br 96
(k 5 8 0x122ab04fc9caa91f0f69885245f6a71227dae489a42bf)
(br 72
(k 7 11 0x6bb2423e4e8baac479174dd56639275cbec6590f538d764cfc49a523250f222fb5c8fb63843ea69bb5c81a26a75599c19653cfeaa648a1a269ba3d5614e55a3c81b3df68b11e0e355126972ae3264847a86aaa6c55a9e1e25f55535351964d98c5c94ea30cb978a787a4df71b11993a1e2ae224649ac3e3665893c450b43daed3)
(k 6 9 0xd7858fb8b93927e373112e46d1a46da72112a1314aaadaec906f4d61e24288c3da627d2108f649c57e22ac926e53c6438a22552169085366f1938a22d36baa4308a8a34e207346c3e22b9)))
(br 103
(br 96
(k 6 8 0x45afc3ed2224e89a457eab20a8c8bb0de91a082433748aae2e4dd2f2561036590a330f7da6c21eab256d3428d34a893aac7dae489a1e90a3228d1382cdd22a7)
(k 7 12 0x469c429d1a22d2e23df669c8454455c452a11f1122e638935591f5156b24879e63ec42b255643d4e324ab17ea72228aa42226a2fb56ae45a8f311ec95c917093a8bec11397d451eb556a044788f35e2e44d4e4dc4d88f55cbdf61f44d9bc4697ea79f86f14635d567d18e43d174bd56fb15355a9cce079cdd3653c14c9206bf14e4790542d176baac31a06fb45893a1e88a9da691))
(br 93
(k 6 9 0x7d9bc33a5c29e524798e8d1392f662b5324538ef26294c5c648a75588f7dc9c3794f3f21a443ecab5384f50f13d47c9d56a74892ac1)
(br 83
(br 96
(k 5 8 0x10f232879f44153e9cc344dda6d721a47886944bd878875357e69893a2e9143d573d)
(k 7 11 0x4696b391a65a91b1b24e9195a6b898ad4bf2331117ead43e3624c21ec2a688723e230f10fa6a22d769aa4698bf4f8891119ea2a69a361e56ae4858a38d845a3c24ca28dc3df621a9492982ce449d7244c93a7f0b94d34415464a4e71b5f88ad35291464a6627dc6c7dae51a49ca6c5ca797e4561e671399391e8b27242e6e8ba1f1b5591b4fc95a8e1af0ba6a23272324466a10f1b2ae629ec3da691))
(br 133
(k 6 9 0x40a1a559dead0c18b96a9b1a6458ab8bb5c19256a2c94b0d7e2b4a96b9fc2d55a25c8ba34b54d8911318dc3cc916a8ba0aad17a82ce5de12679c5c8b34dae89)
(k 7 12 0x16a9b047aae2ed707da6cba234c922c47a1efb3890f324b51aefb9c87d974b527223ea2c9568b516b1316a9b13e9787d4361ecb0815abbc87bec2ac9bb262e7db5c44d376492745df655891a6eb52acfb3263669a3d2645cc324efb1868b8fa6b8ab7d8fb326a2550bfa0a2e618952b5f6671f65f95612a56becd723d928b12a5cb4cff15))))))
(br 164
(br 88
(br 90
(k 6 9 0x222731ec3cc94cbc97c6cc68910f20b2fb084f9df15a688f45d0f28b3f4be227d15125a8da7e913e91b43c8544865224a6a227d4db2c404fa449222224a69a7d2528da153ea7)
(br 100
(k 7 11 0x9fc5ced0238d68545bbc8f24e9ba1e9786322d26fb10218242a4d1ed70ba195221821af152ec5ca8a361751660bed0208f33cc28b12b458e6c122e19e8b9ba36913ea6c1fe2e0fe7d9952225a49e2a4562e5d25ac14091122261236910e649b04fa0c187cac459832f11f270b923e1e31cb98bcb4a3c6d0ab322a618459c6d224e979de9ba2cc30fe3988b24ce23e91540c5ea2ad)
(br 75
(k 7 11 0xef12b43cf34791b535df17226ed0cf46d2287bec31863175121bc5d489024bccf43cbb29a8da45f6225da1650126e67bcd169b22a9691b4b48a23cef45ab43f91725e2ac3c8d9f643d17968f3a8974ad44895c142e92f45d0f24cb50255c96a0a8ccaca3896c3dda654292d2364525e8dbed22b3)
(k 6 11 0x4bd230cb89a4659d3c5351ba399f1730c89a462ce36a713a1267f16631a8c9d8789b24c4994733d36811fd2232d7628c11f1759a746784dd1ccf5c94e65a4427536bb35cdefb))))
(br 64
(br 103
(k 7 11 0x6b89d5f9a7274ac2760a649a71320a8b05fc9e228a86bc3d1311e2757e6bc9cde27487b04fa2449d56d0426d2e43c89ab482b5d5609b3be5a5460b2f22b4d64c5c43d7222a916b85362e3061e6325a60a4d134d887afc8ab5d3afb0f321e1ae0279a8d7e17e899ecab1de9327e45d1596a3d5ab5)
(k 7 13 0x2ad229b11369a0ab32fcbaa0ad7048c5d055988bbcc8bb5d566996a9312245ca6bec2e95b5196849c9b2fe1e6ba742e87fa692388a4424d56ada084dd16ad23679a9a931867da72a6895a4eb322e8f35de67f648ad11e49e2677a4d6b1513a2ad5a48c79c9c87cb4559a7151054e9be820bf8dcb434d234126ec9415162fcef29a43c3d862b4779962b51e932b65195a4a9ad6b01))
(br 72
(br 83
(k 7 13 0x5ac5d05172cf0b646cc2388ca8711722727a6887a272748e728daac86a268d88bc353746ed6a9847a371733c8daad2a6f26e8d94d949374ac5991e86c9c4e61e23e4f53223230fb2ce4f1b43886ad62e54c8b9f689cdd296788f24e9aa2cb311659c6d566916a49d1b1239ba37555f8bf23717237054f9665d)
(br 103
(k 7 11 0x44c32afc32a6c31a064fe268f13ad70d7558c12ad92304d35e86b97e69c9d13a79f4818bf8a86b97f2788a2c31c773bc2ea3d5a4dd295fad42b6260975695713479de17495a274d4453611ec90d2454a9cbc8aab6bc5c22abd1745ec453a44d1743c9bc555643d530ca9344d36fb)
(br 93
(k 6 9 0x1de939746532cd708a05d4da3d9235d5635ccb37c5c194305366f8698e5586b9bd3afb04d9971721b0f22eef9691744d0d4a67eb5)
(k 7 11 0x268ca8b5f9742acfa2ccab8b92f174cb5aa4c324b55e8c925cba17e5d0bfa0af53a3ecb307d4ba7c329f65a8a6a6cf39693b0f11b5abbd262b4970fa45d3c5592f1712efb3fc543f85d4e8972acd30934b9a655d3cfa0ba40d1354d233fafc3ce4ed30bf9b879a3cbf9396f97aad1626c65888a37312367d4da4d6b01))))
(br 96
(k 7 10 0x1859e9e89ba469b2ac2293749d56a780853b4c11f0f45d36c90a793a2eab76a1428ebf34d9e34e0234d7a11ecf40592950bb8b92b4bd2d678cf21d7e2ec6333c598d74399ed31014390f67afc53966ab3486f0b387aac59b4d7a9d)
(br 100
(k 7 11 0x851f59f1110a4452a2b430e5693a46a8a54d22b44dcc711661c6d5b5144c042b6022b62a45487bb672045bed36892364789312ecf2ed569506b459868a91767ab6a271222679120c79fa5a8dc04ed2e50a61)
(k 7 11 0x19e972d43b67209d37bec56a5c5eb4ea271067a2e9d414de6996a6111b5393a15a5d2f52e2749caf5a6215392f56b0110f256c243cf34287dc54ed1f643476a3cbd879e64555b411f67995b513890f2548512b8cd4622b9))))))
(br 175
(br 83
(br 141
(k 7 11 0x2267b30cd321ea33044d9568986f69946910879395a9ec7344af44ad394d5da0e6b50ded307b898379ada68d8095a10e37b4c4e4dea307d379cd22a90f61ec46b2e4617f23399860c14296c7369a7c4c5222acce2026f10169d4cab9390177896851234ab9a89122672ed08996a629cc061eb3)
(br 136
(k 6 9 0x2cc98cfc9fc4c5590f4fe631716634eb627c47ad4bf2ac4fb4e2727146274b94696a0a29f1728d21f5369cac5a91a4e6028a855c5d0f4fc23e1e43e2e9f9948ba367b23)
(br 156
(k 5 8 0x12b1a61f6b3252d386c9c4de02948d70ceef8ac8c1bcb534e1a2ac8ac352221a47b4d522ad830f)
(k 7 11 0x1374fd0f12940646898b12464c56b3f06f489632d8b869cf61e5044364f3d24648d2b87cd48693d4ae1e8bcb493a6e95a031960d5c9589596669c564e4b459c9c34d732b8788f4c442ae42626f51894a15669127e30c9fa5b53478b594ac42160a2cd56c18b93508f5a9a72b0b923e7e2e44797255a46a22e491698b923cab60c9c2cd22254b33389169ca6274d))))
(br 118
(br 92
(k 7 10 0xcb50c87acc2fd3a38a3c598e219f4313e6b0d667a3c1ae1eb339a34488fb32497c6459c3eea14631d04e289032a4495a6895a268f32c51bec2344ab24aa44d2eb397897a571526e97c4c3588d2ad6647c3e8643d2712e1ccb346cae227f)
(br 101
(k 5 9 0x44c2d49780c6d172529b8974dc730868f8b85dc5d8e51c4d93e438da44b1)
(br 107
(k 6 8 0x31bec112d393c5434e4f1115627469aa45598ce254c4d9566325eb38089d2ad2b0f0c92183991ec92ae9a2ae2317)
(br 95
(k 4 5 0x899f49788f93c0425b014eb041c62a23626c9)
(br 89
(k 7 10 0x4a89789a031909189b4c95a72fb2260449bea643d6e36c912a4b63211e3fa45f64bc4291a449224acb48dcc5931710a449222246b274ab23d2a2741fe86ab0fe18e568f80860a9b351453fcbc9ac6e270f)
(k 7 10 0x43c9f2270150c909434de031b0b53ee3646e1f390fa4fac433937969114e8ab137398e2432a68995e369110a21493a2e8da4556c112f207378a8a1aac8f878428fa3892b4d8b855d8c3ea5f513062628cada02632329ac4e36c9))))))
(br 103
(k 7 11 0xb912218d3abf26e6ba1e0aa4ea06269b1137999248840a8cab6b864cac798f380c9c256816bc3c4098248993134d824626ab26e77b1c55a055a1565f9e669c9c5f8972ad5b13a79f454626244813bc44d224488516d028f568730ad4064e89a057eb50ce26c956084a9032b31d3a54c4352a4e9732b13aa9cbcc61732b4be0643da6484a2903a8cbe26fb)
(br 93
(k 6 9 0x16a8f11efb047c3d6a13b0f7d8951c439a5247c4e2e9b09d1868f87a260c147d362eef22687847c3d6a7d92929ec712d489628f8bb2c276063188d2ae2e2adf6d7)
(br 88
(k 7 14 0x23459b2422485226256b944d667f0b959d1d2e08f358fe59172779970f2444d96665bcc535113588897cfed7469134ac4d91b2e5672d14559cc46b966778b32e65a2268f31cb988cf423e6e38888acd731564c5c0fe42a3d924bb0c5366e194c935c2048f6b9542053647b048792b43d666ba767a0f6911ae59a749ba3bec1de7d31880a26779f53e22498a528f059a3a6d96b5)
(br 128
(br 97
(k 5 7 0xbf1922549d91bbc12e8112e9d59844a5d96254ad28660a751f0f)
(k 7 12 0x79a041fd1a42ae49121e898972448a8c65999d364650f44d3e89081a04634d91e27c632057e25e9f6b897ae487a5e8959a748990235c87acc43d965995669a44fe26cad448814e827c8f64956ad0d34f956d711a6987f1de639ad2ecba79f423d5a4e4ad11b46a5d9649c82a144ae2a87a37394d88d0c2852b4950614a91aa912a4e53656a245693e4aa04d6b5))
(br 138
(k 7 12 0x9111b411225d22e7d9c41df0fa0986244ef5a8d77dce423d6a2cd2ead0ad446ca4dc4d86327d7e2e489a056627cb36b9be8235cb3111919e64448159a5c6baae2e2245fa05864854128b1b06991a8f95c45f69d13a599566992f1c41030f59ae481cdc5f889204915995b13a084dd92d70912e65a244b95592b0ba56cbc5cd351164ace2e0954ad92b32fd8635d3715a4a9234d25691c4434e1e9bce5f67f)
(k 4 7 0x45c2e6828b9869f2822ccab8ba44a0a2ed7))))))))
(br 43
(br 186
(br 151
(k 7 13 0xb320a455135ea24202b3898b36ba744d9962b4b12248e3bc80962cb988416032340cd322a80c4d1e12f19324378814bc14d3115a7aad66404d36ba2c77a5242d122fcef678ef32d622145f9554da447797e65a044d99689246818632accfa9a3e02b508f42891233014a84482ea6d2355192b335d7a0955fc0489a465226c89a3cd767bb41c54d3192382919122bd76856c645cb4d0328a9cc4d9efb)
(br 147
(k 7 12 0x172448cf47c4c2769eb30a9a4602d727e4049fc4d1e19223da655c05ae21b13101918ab79a3c23d56d71621926f8991eb3a7a2c33ea6798b140536b522644c44d9f674d84b9a655c4d1e444c904b4e288d3d19a9aac44b4daeed1234890a33c37c152311f0f469031bd0f48d6a30445966915589d2349ca244c4ee4c4de912566b93e246628569a9c22a89d3d0fa6a4648c91915598ad89d3c31c3e8efb)
(br 135
(k 7 11 0x246ab011f6ed2829c8a79ec8c9f9531db3f0637dd1eaa1e7471f7539e87dd4d3f077809da4354e18df747ad858a4cc354c48cc380c14ab3ce9f2d15a658891c48147a4634cb5091aa9f66b8d32d51f4d13653af6a612a5cbeca9a9d9f2b10a4687d986494a8d73bccb29d6227467ad4589e6c3408f346c85a8f394485f9deb519ea3bec8299e55a9d2331)
(k 6 8 0x53c8c4465627cfb29e47471034ad136792940d135f882c8daf3f2524565628f2989919324a712d4c616b58d8b528261ca49cc1646ef))))
(br 197
(br 151
(br 118
(k 6 8 0x40cb32fc5fc4c7d88f44d2e44d7e631134b96a5fca47d97e244895a88dcc41c6a31564af4879ae64a6244d2ecf)
(k 7 12 0x58d5320ab319647c8c398c925cab499114548caab0b59880aae467d1662cd726492311f134b8488d2b335d562cc5ea2411301598b36ba74de2b7011125512e559928b304879039ba0213ebf89a74fb41101478612449ba249bac43e91e2a67d5548f9bc05365f89320b2377823c9b58923214ad44c0596b52264b4c68289cc4d9efb))
(br 135
(k 7 12 0x25a1f64d54553c9c479572d60d5c95a46414246a6ab9689f2a4910ab76b5c4fb2c48a9da60faa73ec76cb453c8d833926234e4e2e45ed4e562ae4711044ad602768cb29d0b08d9cc060a1db39217315ec6c2b6264548a9869d33d7e34c58cb596f3)
(br 119
(k 6 7 0x30c25e9b1514d8c93f94c2c94c4c8a90515229d2229d1b299cc8c4de029485aa4c464c9a7ace1608da7ca6471b)
(br 103
(k 6 8 0x81a5629b2b89cfc34e1634cc14fd398982d6570d44de73712b1db134789bbcd36122d353879c1445946c92adaf27)
(br 147
(k 7 10 0xfb1f6d71ae9b9e691a3c3b91e404ed6b894b4d4e9f0ad3b93620276b24b534d1e14d37c145366e91ad429a934fb4d4e48c76b24809da53b4daf3f0fb2a68f1927d956d70b15a956a749894a9d11918ab324fb1928c9f69513e64ae437956a759845956d7172b305a917231bcab808ab8aa3de74f)
(k 6 11 0x9492256c2d13a692944c8089153c8e7215a9d14e61c06361033e9869d2070179cdc95a464ac79a2323a788aa334d21a8a87f85ce66e40453c8e7ed7))))))
(br 151
(k 7 12 0x34cbf3ec58ad45a91944d2e10253d55489757e2cd2b11276b5c76c4da72929e5a92d7d8b08b3a79744b9a65aa4e522fc34eb65cacc4eb5c274b991bbc2c9662449d2b4fb138588f35c7d1125c9234117e4d9236592347ad603052267d83eacc244fb1335cfb4987da44d74e8912d45f9af4f80aac40d4f56d7e7788f04e9cc9b5f8c1559a67d89848aadae4645cb4c485730328a9cc4df6cf)
(br 135
(k 7 11 0x82c8c969318297a554fb25a91a3d835717e6587723e26f314f90a4e4793f6b9f62ac539f69d988b954e57111120c67115647a4481a990d9f8ed15248afccb0ab48a9da630c4a92242a9ced12afb60ce46594e3bc98a9e16123a7cc44091339139aa91e98a9c2a68f95b0e0254c5ea9ddb1b)
(br 147
(k 7 11 0x44c8099279a568f1da4b837cfc1f682cf89a6c4ad13a0acc4fa464a56a4e4899bd238288dc049f91f394a5a655869ce59ea728242c29da70d9c891b2447b4cab88b5c25cd6247113cd1e2d505122ab09f829572353893192f348c889e6ab6b837c14588b137b249ca229715248a2260aad674f11348e9efb)
(k 7 10 0xf31e630623230b0a234f91d1c17f39899399593991840646b52f414f2316697122bfa7ca636ef2268da3244d1b6496a20b1337894ce479a2264b5e46256a70a791b5da627456922a73b49ca228193989b3d7f3f))))))
(br 32
(br 186
(br 148
(k 7 12 0x204891961fd7e2eccf478ab6ba445c9120ab3f994479665f975228b11258846e8f052ac48afc4288d48b4ef2127429274fcde91a0a9c102bf77b0c32cd79f891458d732ca7918bb2cccb4b8a735d571711b489562a44be36916997eed)
(br 151
(br 103
(k 5 8 0xad15a8f12651956d70ab479ae46448d057e8b3b45697e1cc89a028147ad45697217248d4556fb)
(k 7 13 0x5ed04a0c5c4b8bd28305379052f56b010b346cb9828d712e254deb38bc2c56813516ab5f8891568b13d26a27175988b167178a85f9132cd238289153d568b809fc599ae8a84b91764a0aef32c8c9018290155accd7458569962051f015a9f6930b923d261ae7d9c4895e9114662eed16a06f5997247c650f2d48cbee9a11ed721e7da32b3232cb8b9173ec5cc660ab1))
(br 147
(br 83
(k 6 10 0x2ce0a919a74f122bf2633f11a599477dae47d854a3437ad62e679010df5182891c14cf69a3c4293d608851bd22ab)
(k 7 12 0xa7a2ced358409395052e6b56c4c3b4a6c5572fb1f6205628793e10a46ac42a662a8a7227e8289378fb14f379167dc4cfeb31f6698c91bc69a2d022ec4ab3d56d710221a506268b45445c04ed3f84abb4b511a4892a8b67afc534a6a2f3d12622cff418a88c898d3e462ac35bce8229f2382a2c829e649ad6025d95310a4ad35170feab7691714355a2ced2d59e8f))
(br 145
(k 6 9 0xbf23e02b530c5ea9c559f623cab53b5c405154596a16a8929d7a5153982bbc448a70cba2cc5622eca79ea2b17)
(k 7 13 0xef0a72d60229ddb0f055c3d3f85829e1e77c2e362ccf30a2c2ccf0f053997051ae59b24fba290d87d1c43d973f16629e1f1b8bcc47d91b45519415de12a2ec619da7f10a58a4ca7a68a75ed4e1e0957d96b0d29aa0aa68f0fb34d4eb9679154345890212eb13cd16255834520a7da8a98c6e2f2b)))))
(br 96
(k 6 10 0x29cd724c29ced80a3c2fd525594e498b1479f433d1629cfe3b88f29cde29c53aacfa910d323d3e2730524e8299ed3538809dab324ea755a148099e538a733da633df646c67a3d9295)
(br 105
(k 7 11 0x6ba6c04f30d67d91e10b4fa25660a935c057e22c6b20a8f1666f0de9110547a7d4f27079c54ed29e56454489134127ea7918930de4f91e890a947956ed11e37a9e4ed722a27c6f23d391ac7f808952f4ab7689cc04ab53c3c146812457e2e488a454ecf)
(br 141
(br 83
(k 6 8 0x53c9129e9f13191ad4fb091c051e244de16691c9d3f0508d808405168d5c922bf046c2e629aa730f)
(k 7 11 0x51c9ba7ea3c8c48cf35495b4f15240ad41bd226495a325051de48d974f0c635ad4c3808a312e3250537ace16890cb2ccfb97913192b332d3e3cd2916b0147845a2e973242b62a80ad5de9316a245f62ce1e1ac8f2629cacd92ed15a45cad7789327d9627c4b8df2f192ef0a325e8b0f598711cc5a98c6f15d2d51791937799ac5aa4d1eb1))
(br 69
(br 138
(k 6 9 0x9135c53c8c97a467995a9717a679e63bc8f4889ba055ab522e569ae67bec33d022a5ae2055a48afc8b99e9186344c67a3e4e44c67a3e6e19ebf2ccd723e5ec9)
(br 156
(k 5 6 0xaaabb0119f0d24e4bdf629e471114e4fd2f2fe0313)
(br 159
(k 6 9 0x9f0b9202cb35e3232ca791a3446511489118095ab511348ec245c2560319a695a404cf88b244bd4d44602445da4459ebf)
(k 7 10 0x4bc33e332b20a88a7a94c8c5f9de13eed4065f130711ae8597864ac69a7992388c5c3b57e1f682d452397867cc52911e79cdc94a7b2f8bc0c79a026b8cf648b911ec9308b140480d8476a0271548a6a22ed2321568f10248afe2301ae9293b4919e688c043257e6bb3ed215a829f72f2fc67c3435e5e35e9b191568cc46a327))))
(br 159
(k 7 11 0x10a48a9c918659729fa08cb35e2e1accb35d0f769132229cc3c9ca232353a349ca9a11e631cc6b5688ba46936582a4d68f1cd4eb515a3b8937785ac04ed47858c5c8bbb5aec90b58089523294aa5da10248a8d9e2454ebf)
(k 7 11 0x9aa630f14d4097294c5440ce41af299ba5615a504fb9cc4d111db1597876afc5fad4fb93894d3d471da569e60ed5fc4c2a4d78ca3e9a9ccdc768732048913e7723d6a465f72f20a3b4a755823ddaa92457e4e52f7dc9c8751)))))))
(br 64
(k 7 12 0x224276266b2268f0cf4d898c3cc91628597c64a1e955982b60acf4a62619e9716267b25de2c5971712a47880bbccb49825e02cb2b51223d6212b9cc4cef2fd9eb50c92030f5997e6584ad31a6c3d0b45ddec3)
(br 72
(br 83
(k 7 11 0x23422e87a365b428a2731a649956214732899c2cd3139974898cf3be564ad318793f3ecab2630f8b842acc469de4e1dc779ce3665098a1b3f518a3c3c4a4ef2769929898d38d8650fb329dc35cfb28a56a66f)
(br 90
(k 5 7 0x67936ab25e9391796b1c5d8ef85c346597f2921632e8e32d6221e77a6c87b2d271b)
(k 7 12 0x2fccb35c8f2e46591e6ba242c65a434ab9e90b546321fc65ac4cf9888924c43d666b9df0b2ec25d667f2984492ad712354d76cb37c5c45d473f8979fc65d1d620df4f02ad2b2da9c3d76464d344d9efb0c72ad364a56644d5347855d4c8ba27292c87db1c69ca5122ad2a44c95c3c7dc9c3ec674bcbd7226ccb23c34e5e4e61eb327225489a3bee36ed)))
(br 68
(k 7 12 0x4f9af2f12b4d8c7659661bdaef325244d8f390ef29ce642c5a9f7473ce1a2349714ed32d65232cfb63a37310ba12d8da3223e1e9710f9ca36d3769862a453923779973110a8f1524eb5cde25f2924e97b1c87a5e77c6c43ea6aba9e97a3d6b0125687846d15534a62e27e4630c65ad5e61966f3b443d96b53ee5e1deb511a5ac3c4c596779bca79de973ee36b1)
(br 88
(k 6 9 0x9730c6bbec4d8fb598fb165962a54e3ed728d0c33ed5a0c33b61e6b1956619494a02494785aa7d4e85)
(k 7 11 0x26c8f5ac048d11767a3622e5d99eab16647c6e222ac34a3e02950fe0fefb13e799ad1a4acf31f69514e76a3485888a73b48ca5a9514e8580ae44689d13a769a4539da8d8886980aa43ee7aa0a5a4acf34bcca29cc319efb176678c33f9652a14e55944a38a72ce169d29b3d4046993a5585947bb50ac1))))))))))))
(br 103
(br 96
(br 85
(br 83
(k 6 12 0x1212433708989baa8f33927a071f21e22285a27414167327105488934455b17042c5d1f629a62b5367711f49ce24e58a0859cc9da68b1198b91323e4e26e3e9f)
(br 139
(k 6 10 0x97a22868ef133ec89a4e4de328f22613248c65f649c3ac651eb909d23c536829356b1449e321f465968c949c4655a64cce22244ad27c4cd1339b265e9b)
(br 147
(k 7 10 0x9327c4cb144c9437695a40c8b62a0c3b60244d0511701629494dc9cc4d0156a3c18a8697e1e1da5f1be721bc9920287bb4da10fa1bb4c61b41ec63a1bb53e9b20640c633e939404c94587521f651414e4aa67272c54c896a1e9ca6487a75dabf)
(k 7 10 0x7dcbc2a935434e24d50d62c7c13e4cd0e42137439684cc4c9ca1e465134455a26d92fb9784cc644c94149b149b0e24650d62d5e3e771224d91e1370fa987f0c989a3d02226ed15a435134d98afb278d3106c5458ad09f1f0993b50649896bb5a70f1361929b3e93276c4cef37))))
(br 92
(br 105
(k 6 8 0x8b0ee990ee9321e44e8e3ec9321e812268ca666e286779bc8b2ca9993a6c4288523c8cd5c47c44ea1ac8f1dd32a7)
(k 7 12 0x409229b29c4d83ba6c9f4c83ba6c9f7686d27d4e10293a6c93a7c49d366f22c3a98aaba9e0a24c9f1366f22c4f8c53ba64274c52e86297532314eaa78ca0c464c54988992182a1b3710237c5d361071908362a2d4efb05da3c1ddda8322d3a0ed879e6814d9270832064eed4f8833bc7f1e693a6d3222c26536831ed4ebf))
(br 134
(br 95
(k 5 7 0x41a753d87cb44595a4a88318aa34c8c544ca353c7c35d16274b5a8d3234d114e54f27)
(k 7 12 0x17d24c5d26e26695a74c52c6af3523e95a4e266b16bc444f94145d36538a3a6cc51026b98a56d04c31579aa8ea741c3c2c536569134cc935388f0f34e9629b29cde26c4e9bc28e4e8b30c09d6292b38cceaea741c144d89b58840a6c4b68e835687b314446671953bec204c52554643d2b27430e1e950889a53a4aa7d4ed3))
(br 78
(k 7 13 0x1dc6327ed33518a6b9327698653c8411e6f2d24e316ae2b66e27d4e22c9f6bc6429dae6293711cad23c53b14938a790a32d741c144be2621e9b9682edaf4390832a6e221aebb222a78cbec28276a6c87b154643d1913f1153b4c93831c3d1310f9bc7e6a47c28d023ecc64fc3e5a22cfb106ed2644c9db2f0d34cbce424bd1f0b22049f22cd328263a4c9e221f64caec5390e4c93f0f1164fb5e32bf)
(br 71
(k 7 10 0x76b24bf1a644d7e379179b92aa31ae1868322e8122e6f82831b5df608118d538b91145d131ccfa9b64ac44593e24e26a9f89a0c6f829f6257194445ad3f1369a9c61911465f64151912640cdd0644cfb5f831c4c8cbec9bc5d92ad)
(br 155
(k 7 11 0x6bbecc939899c1420e5afb11796b24f340a6c618465927b22e4852d7da053645c45d928149ab4465065f9176486292a5f9bc4892ac932847c4735ed70f24e0aebf3263f0b45c5fc4d02a322e44d1f35e3228f139c88f9af19ab86b906859a72d0df190d387a168cd5ccaa7)
(k 6 10 0x29cd78cc2c4fd4753c4c146c96b9f71708bc1499a2ec91498b9aefb4d8699929b192d723e13276c3ca09db39939aebf5188bb24fb2fd5a81)))))))
(br 121
(br 90
(k 7 10 0x2521029f9389f25e3e6b1a60ba4cc9d3e42c47e23514ba0c8988182a2a8891a69a3c418f2969112a896c7c9ba0e16ad094a050610d9ba3e19e2681498b151863ac4455324555a8147b146991a51d114c85ca34d3488a3c545192f1f12e252a321c979bc2c4bd294cb149491597b4d02bf)
(br 95
(k 7 11 0x775ca742444ea066ea31112224ea054623c910c5a090b968834ea055a7d09d9b8a3137a0a748f9e486a6f2d56b0c47e624c65225285cdc51c7cde27434e5290ae68e13a5cc7c4e9730b23f0d13a5cc3c9f8ad3ba8e27c9d4bc4e6a22a790454f2c51fd5a1ac859a67d1c5474113669a172d40889c84274e2504794dc7e2299)
(br 92
(k 7 9 0x9713a9b1364f8419552e26e89a3f3546a644d8c74e893a3c49d3a9b3793709795c3426e6e10a97a1c85170508aa229b9988aa228fa6d16c912b3b90d4b90524f1147887a2a88c9c88a66445332b4dd36d3)
(k 7 10 0x13a9126422e6ec9132d72664caec07199a060a4461e42d1544485cdc8fa6e8b6482048b4dc158a222444fac96bac4275324dd860774da649bb0cf227e4365a44ea244d8e83106c38292e31c89a3d92ad))))
(br 136
(br 105
(k 6 11 0x2f410193a8d6a488b513993a3c4fa7532bf12b2fd32a7080a3d439394323e662568f45887afca3c4ca0cac8f4c88f11e995a84ae8e977d92b3ec95a1495a3d4eb9)
(br 140
(br 92
(k 7 11 0x2644ccfc8b07d9ec4ca0c6211e4baec539328324a74a0a6a1f68fcfd27a68a1c9c10727a1a268fcfc379067d8fb4e91733aea44498a74188393812efb29d061c52648d766625e2d64f432570d256fb3d92b10620e4e20e57730ed1bcb50ea3494c488e234a0e4f430a2afb4f27cb593c4c488750ea555d8711d59295ccd1f51)
(k 7 11 0x4795695027cfa5aa66ab31ea2ad0a35f89d0c65a9134fa67511ae8b5585396aad63a4416a611d45dbb51e1767505fcfd7661868ed5584593ebf4ea645591e12efb20d3a2ac832653e30c99bed8e13e86ccc7d91697047d44994f89d23d17272665454d51627174d87912239886ab4f33315647c4c3c922c722d4e4cc26686106991068f99a7daeb1))
(br 100
(k 7 13 0x58b5c58a6c5a88b35d621e55a8f23e1134fd464e0f3275a9518b8a89dd177d822e3f570fa45c9d7e06327ea32725e47c5d3623e5464e7d1334dc5c9783bcbe66fb1228b6baac4883ca6c4192e47ad42a2711e536fb56b1c9388f8f842a6c0df4ba8a3e2e50d1f23d6a07547a451612697a667f0ce63cd463a6df6b9)
(br 125
(k 7 11 0x5892213a83254f2ad0812455a4e87b28ae42c47a2e4a22c4f20ee265aeab2c46389d4bae413ac74187731d5645551063999329d4b86b8eeab31cf2ada19c458848cd46514722cc74ed05722449f88131d3a22e23d8eb9a8d0426b2fb09134ce1a639e55a7f083568ad488ad2ad321162b6a2812457218e9121a55a64a2891a092f25e959eea2b92886b91eb10f6b9328ab2ec63ab45593f86ac4f29b)
(br 135
(k 6 10 0xa716a4cafc1e562d71ae23ea72fcd7338bf0b5b18a761c7cd70775f9af433caac256c3419434d94e29cc328c619461fc71a1a657e9d17e20e5613a14f0b9f8ce8313633a4e3e28299136ed2d686b9)
(k 7 10 0x9b0a731e3e8b90193ab419c8b9395122e3eb935c44d8e5388f22c2028fa89557231c4fc33d45064fc4ad035147ae696434c724e535518fae448a9e16b51863193620c712e68647d2f097a0d32d78589b1167123c16b0140a8c5593a5cd0e4e1024c8f74717213651cfd0215a4eae4c627455c7c4e9567d23d3f278992f44c2ed3213277558995cc7c106b99f8b516ab931c9e96bf))))))
(br 86
(br 151
(br 90
(k 6 10 0xb92ac5ca4c4c9133108f2a2935c91913741c2c49bbd930118ea385c98cef49a4423e2628d7e20c9bafe1623c89a3f390a312641c063e8bcb431d0651927157782ac833c88644cce8f15333a4d8a81)
(br 125
(k 7 12 0x8709d2acb99a86baac9b408c549c1419d565c92162c7c2ac939087f26e5b0f126545364858b1713524d3a4d4933255645c18e6649a5d73192a24cd3f0f60ee7baa89b64d466a12664d4632193513167313)
(br 76
(k 6 9 0x9b0fa6289f24e328322635cef44ce627d0649a5c2062613e9d22ab90ce8141afc1e44e8793b8ce45daf414b50231526ab)
(k 7 11 0x9b04b562532e92697091499134b45460a26e5a44e825340aac1464d91e31a089b3c89b1029323c51879205364989326c8f5594ea2c90934b89318e49aad2226c63a0c6b98e44d3eab5889b98f05089a2f518289d19e8226e5aab20a9690f44c9ba271fa0afd0212d8092485a1e89ce48089f589e4398b147d1744d1e40c26e267745c41a021625589a7d5620c55c4c9f10689a3c8ba269b63d45927d))))
(br 161
(br 100
(k 6 9 0x26c8123e20c9b8c89789b1c899414d8b144d014faac808638f94189a3c8984798f518c89ba3c2a271204fe3ca6e2afb10b466621de31a3c478794fb1c3caae0213f0b3bd02b5)
(br 64
(k 7 12 0x4eb0c4d91363bec438ce7dc14618c326df67924221e8fa4e671ae3146387a269da08fb82835c9b413ec8fb0cf20ee63c7c3bc3d2796aac82a5a44c44c634ec7e820a6ab0c533a0d3209d90a5b0f44df625b0f0ee1de6f1f61afc19d1e5595119d461375fcb431e724065b1f8584de3f392a30d21a85a032d266938a3a5a6e96c55de21cab10a1b45d3c8ab33a3d8ab5)
(k 7 11 0x1f69b23c2451eb5122bf0779b98e83172132b18a92226efb2d4f69718e82a1e5896a484466a28a9c48a8971e632b17dd644192e5f8830b94365a9721a89afd3220cbf619511732d43d130e231d221e52d58c55f60c54cc34b9122c75ad1c488832ad621dc1de328304eb5e1e2763297091485722ed3abf0671de3e879aeab4c9211564e9c441956b16182c65b0f4651313f99c85f735)))
(br 100
(k 5 8 0x389028fc2d0f1031322647e1623e8177ad426c31d374d9c62a31c63a6e26fb)
(k 7 10 0x23d863bc8f49cdc878c3829357d853926515ac347db1c5aa5a47896c9d3555849a6b4118b3186a64b59264d51e558fb1f67b2ad8e910c77d91f23e67558939aea324e8f99d7e17f3f113a799c90a26fb828ab132bf11f5f90f47d56c30fe4d906fb9685f84d55b142269b62bec3ee2a858c587b0cf214133c4c4dd7e8984fb1e3f0b22649e1a31d0d12651cde3eef156156a999d2647d1323eab47b156a81))))
(br 81
(br 156
(k 7 12 0x69b0c4052676ad48793729e1676869c4d0f17e6baae421353b57e6baace299135a08bb113a989f9166f9b8a72267d94afed643dda9108b3b52211f55a2c87bb4e2c921e26f6b5a95d11f4ab0c468e226f0b43d1f44d153ed044b4d34fe1eed0d387880ca50b8f90b0b2d39b8ed93ad57e81)
(k 7 11 0x22cc50c94daf40d7b5a0c6ba5cab4c887a6c40956d721e629af592a69b8ab4dc716bb262eb10d740849d1f6499c8ca3e4f8bad745871254455136491f80a1e4550f6ba05da3b4d71025d09d9a9da505029f4cafc8088ac050226441883acac58a1614c61e1651f80a057eb5))
(br 85
(k 6 10 0x43d130e24e49f2aafc87a72c535c85a2e89885a26c59c8b911533afc988734e6821dcf25ab161e42c8bb15ae810915c83bc3c3bce58a45dae93)
(k 7 11 0x136d321e69bb423cfb4587313e836b91321e7d97536b1081126771130aa9340a0d8a08aa0d8a10f454ae8369a057e20411544cce8162a4c98922ed47ad4878ed3bd474890f4f859314fb13f19418ef20c77a4d6a44c8b26c22c7f3b8b533a0d7e43c4ec4c48a1e730ee930fb3161e1549d899358585517632834b823e6a1370f4095c4991e6725da6b9)))))))
(br 107
(br 121
(br 139
(k 7 11 0x9b88f4d854a3d96b104c8bd389bc4c97c8f4988509b50502ad264714e8bd2a446a0457e668fc8c49cb5621024ce63231269188f132569e5034162aac8a95a0ff452928f263375884f55ba2a6eb1518afd1515598a59c5372b447aa58e2b42054929e479c62a4f53147c98d3e1693040a6c9e2f8a947ac556c9)
(br 76
(k 6 8 0x2c41469d8fafc246b19492962c1499a521564fd7f23628b12ac4e54162afe3f0d08d58c448285ea7da627296c7c69ca57e262c5204504ee93445570b)
(br 153
(k 7 10 0x136b117a58a5c8093a27c3793e9d5eb4c445016091e4558e31d5a1fc8f22ac758b242fa3e54c77478b14f8712a4d31930b0a79c58e93086b1ce29d086a2a7154b14de44456c2c930e29d10d454e223c2163f4140b1516ab)
(br 69
(k 6 8 0x2b48589f09f85a2a9d69af42ccad85857202a38f8c78ab2449a221274f8a91597850e832f0756488162d3e1650485926c91021c485a0b163eab)
(k 7 10 0x49c44c551f09d6097a64acc1c493488714eaac2757e5684de16ad64844a7d7a062a062b2f13a6292f49c9c1e64f0b1264e98b1f558c92b4639053251eb11625f90b64acc48c41c2e0a13b0b5f9a69f12624d119389f9188108133ca42ccde2747934d3f2785833c5440683272032d8faae9e7d)))))
(br 96
(br 100
(k 6 9 0x37926a94d88ba5481598812553f0b1464dc91a3d530112622e7326a814d917519174f91709f8889f8bccd1eb1)
(br 79
(k 7 11 0xb140485d142ae85195628f95785c3422ca72888b2c897d7c77cecc242d329d10d4194e8b8a74345994e6f29e9389d8c891d5e1a838586f42d2380c148090d08397a7616bf08691f27087869119ec8d4e14f2380837acc58497c653a86a0c9513a1075786a9e16d3)
(k 7 10 0x11f1de5763e3bc6399c8c99cbc818c653d2f598651665da75df0b126216834c88724cb3539118bc3c23c9b3790b18d0653849d44979be2f0511e4f5473d8bb11ea713397a6cde1e44798c8149bec29e4629e2e85a0a0fb415629b20aa79b854a4cbb13249936b11f62c3455253d91a9e1a3ecd312742e821672f90c153abd)))
(br 101
(br 79
(k 5 7 0x4550320b1721a56842984993b440529969453cc156323)
(br 88
(k 7 12 0x23c99bbc5167f11067a2a7f170999db3f0ce26676a3e7e8d14e3be66769e6464b53f3b533038a4e9a4ce23518bc64264a791896d1c9ba5f518bc148691e40a5e22a266c28f4364612d1464999e8a8d24659840b1526798bc3c2a4c7539462de99cbc9fc8c5451a18d53174788b9179faa43c846c5e7e8127e8692d0c5328f33fa998d26fb)
(k 5 7 0x1174caecb321e6989b25263a354e0a7919bc48da67d88acdd0d87a4d52bd)))
(br 136
(br 85
(br 105
(k 3 6 0x99c9c4cc2c933b4a7)
(br 60
(k 7 12 0x1bd633324e99c5c1d65e4562e14ead0ea998f847a4c37932bb1664fa9ced1230193d042a2a1c7ca0953a7c04ed9388bac423cea51447d45630d99c6447a2e97bec2ce3e54d4314eb393853acc126ed93d4eea09985926589172cd4f314bec70f08f2f5262ca995d93d22a13f2799d2442d323ed1562504bad24379494f61e5f93347d4c4194f38a9345768bd27d4f23)
(br 69
(k 5 8 0x99a866345c489da4994f27132324912b49931c2c97bec47d265393315327809db19)
(k 7 11 0x2648b932933b44293627cfab111a4caec2ed2247c7dcbd5a47d175192f04fa44a98c99327276a9864a329199c5d1e11e9315a12e49dace247ac4bb2ad4424649ea6ed29d2229e8faec51646ed4c8a9c3c85a3f1913211b457694f235891726218e422829ea6c98a7b0b91c3c265261627d266172f046ac61e2c632649194cc7ec62322468327162504fb49cbc378fa53c7ea267))))
(br 99
(k 6 11 0x47aa53e26676a3f3b0ed41cbd0b14f1758c644988b8f93315a8b858ad11eb18bb2411eb129e2efb)
(k 7 11 0x16654b24768795da648c898c5d2f878538994f9e44193653cfe46b1091a7d7e28a8d0a2bb517468ed3cc3cfb58a0413ea9769762b59218c9f45c27e6654e2ec927632479a989ed4e2f0f1512a6934ce5e4fc39d462efb0c62649f54c8b93f453c829e32235db450f26491b3d9fc8d628f07b5f82edf6995e8999e485aa25266613f3347d0b41c644cc650831ed4e4d926799fbed630d)))
(br 86
(br 85
(k 7 10 0x2a31f454a7132bb08b49a460ce3cd0491c1502c52468ca3e0c63ba649191f40b161e28281325238a8712a73718a8b09698c9f91a66174308b649514085468248c2c3e88145c5526085d051599a04994e9154cc85a641cca36488149c5cfb5883b87145a4cb1893a88f2b108b0ce2fa76824850b22f5182885c15153ca058b2f)
(k 6 10 0x25c20616bf1327d91743cfb9789f29cfb4bac44998e22c5193645a0445a4c1c516c78a845a044d93e27d16c78589f4cc598e6499471726e5191e63bed62c9))
(br 81
(k 7 10 0x21e9332476a7c2a63e1db0f47d263b4995d8fb3b487a3e9962aac4989d45c69bb4c95988091547dda9f5f84ca749322e12147ce29348d32c55592947c48cc98aa322b68724e1eed10f4dcae2b70f4dd2617c499c5376487155c5c1571945ea24ebed632f)
(k 7 14 0x485a6ed31476820e462168382a7c42d06bf4eaf422d0291840a470b4e88ba3e85a669c8e66f03c93a770e28ba0a4c3c90b2c717a089cc2e0a8104f18e168fc8c878989c616d362aac1e51e43c6f20c8d266fb398919bc9710b82a0d3e0e66f24c8fa172309691a7d56b1)))))))
(br 99
(br 121
(br 95
(k 5 7 0x10b3148598b2f27c5c8ab38a744e98a26eab859f42ed3eb5)
(br 101
(k 5 7 0x12658cbe421632f89c1423c8ba5ec5040ca51147aa562b5)
(k 7 10 0x10d16215661c8602ad236c5097c55115a897c559207f568b562ac66e8f08f4f8b14d50b4599224e405064bd1e9f5a85aa7ca0a6e97a6aab12e47b255a094a5e9347ad41be9e16a9397aad8b13047b26825a85d8a92b62ac908a9f4fe37aae9e02f922214ad969fe9eab0478ff15a7858aa34f9685dd3e62c98b905091a08a0c4d15a7840b156aab22e809012831385846d545a8ada0c4c498fe8f8ab265eb3)))
(br 101
(k 7 12 0x4649b88ca448cc065eb52325dc5c3bd121264bd1744ad5363ed4e20282a4d52bd1051de464ef48a8f1b4986503cbb5268308349c141f423e3277a970108f46952629de8349ad65e11aa72225a837bed1a53499bb63291047a343891f4d8caecad8bac4047a4d725696276c6454854ccd1380883266899bd63052fe5e163050939486f24d119985c9633376c662e9f)
(br 86
(br 100
(k 7 13 0x21c9f30c9c88f27ea211efb11e88b0c389028b3fc544593e4dc61c7e722668b30c45c5686889174cc3ea5c99a2cea27d130b1565752d8589f8d83fd3460666a7cb65e42c895a87f2ac44c8f2a3378a847c6d1f969123fcbc99a622ae8215d3396c2d160fe8da3d870110b8fa5e42dde29289ace2e4bc31c5c3f9dec34784bd1541c7c5463313113419f53eb1)
(br 97
(k 5 8 0xb19aa222a49aa23198da0c8f97611e8144ad49b9112063eab07f4e88f9e48fa0d1efb)
(br 85
(k 7 11 0x459f71f0afc6e3ea723ebb1419394f0b0b53ed7622d3a53c338e636c7c4663e6953c449784594e7dc7c59cbe6a2268b29c4d53b8fbee22b111647cfb27d6224e97c044fccc9b9f645e5a1071144d01a0c7d3a16689a2cfb3f91f45d2f113a08bf8d9055065e9d628b32fc96888a725f406831f4dc888b59c87f274c5a0c4e1681)
(k 6 11 0x8b22e8f29c43a0c1ee5e232ef8594e46499c462e972224462efb10644c8fa220c6b11f65e838c840858cbc973ea2f130a3c6d06a78288129d6a080cbd0b3a9028b2d454a9d7e9f))))
(br 136
(br 71
(k 6 9 0x98bee2e80ac45c97e2034344c8bcce329f30c166a1c9c4f9271f9d85aa4cb1979861525ca4c44d365caec8995f11b515cac62ec9)
(k 7 10 0x10164ad49788da447d96ac98faac8088daad22404a3bed6225eb142c558ab41c7c8fa5f0164acc8b9f61671726c59d4f598b58fa4d92b913e558bb40499a3689a7c499566193f1f8c84e63eab30df6a7054b2455bb49fa5eb53ed3617680c64fb5383b68629ced41c9c76cbd7e7b))
(br 66
(k 7 12 0x4890b80ad4c3037a454e9f18a24c8fbb442d0147d2676acc41880c9e9e4f849c2e3ea748aac4b9f6598c3538ab27e8fa5e77a4c49d1d0624c5588d49a9c4b9f618d56b310b8cbbd2225f2742c76a171916653c14b511f53966ab8093eb11318589176a02404ed5588bac485a6c8084ccd6ef23d62935c842eae5594f3bd26b112655c0499a3e768b917cef85a4566c9)
(k 6 10 0x202b51da97a2e2d52f49849c650507949ad602b1162c314e4be0258841ccd1314f3b30e3244c4689354a9e0a5fa7c30e3e22e4fae5da27cc3808b3588454c240a02b52c45a9da8baa526c9))))))
(br 95
(br 76
(br 118
(br 151
(k 6 9 0xc14c448c98a22b5222b941d1c909028893785ce45853a1a7372b88309d31b4d0e2d48f22260ae4f70f0b54b50247c69a2657478594e911305729f)
(k 7 10 0x23f0b25a40c3c20e46cb035a9e1e2d30f11e55a1739939551e63e9084d4c64d9a70f26f0b96b045a8b5478a755841a74b9a388f2ac419725598d76464478594e90b2eca7559495cc8d3e2e5398f943146a1c7c859564fc9ca2a3e1562e53e6711e4ea1e8623c47b4c34d1e79a4c8e1f11))
(br 98
(br 121
(k 7 10 0x278b5262a99fa0c5aa6c4d5396093551d6b48e621855340cdc94a3ea3902671821866222b23061a0a631f3185a98485a368ad4d0287040cde164be2a2170f0a9419834708185a8f378d8aaad29cb0420e1e2d7579bcc44fcf24555651d063e77)
(k 7 10 0x49d2f2ec93a268fce447d279c94f4e65e21f3114f218d893ce50f2ed833525e9ba4e23e8599c50616778784d0ee33d0485c16728127222d1b305392ee4e53c8c2048b91a3e51d239090f0e31f0ab54917232461e5378fa067256c4c6aa9cc2c40c3c989314866a4dd031f0ad3c96a90d1e36c3))
(br 93
(k 7 9 0x246cb2461ee2650d0d8588f2e63ec11275190b8992723c304eab923246a764711060c8c4fc44aba9e3e12996ce49aa464f8c6c114354cc6234794fc464eab0b94d89d4b89d4385c9568d0ff47172970e24aa1e3ef3)
(br 83
(k 7 9 0x13e46d87470918dc8c1567993c44658914c6372921a60955244c11363784fc3e6a49caacdc4f8df4f91cc6362ac4362669a7c8c8ab0ee4fa76630f88c2c5590d26cab608b91864fa749c939abaae222230b119305069f2ac909198889d38b0e371f)
(br 78
(br 143
(k 7 10 0x48d5661cdc4f9869725e61a475709f30c81a094355e6a918559434fa0c4fa8d230c68c92ec388c3c4192344c97982834f91b61d1c18e6a9892906341cd6d22c2b4cd5313c931469319687f1c4bd11a9f131568e25c98c234631c66a4fd2d859de82f3)
(br 133
(k 7 11 0x5752d28e44e4e9bd94a092f9a91b3ce6e21f118cd9cb08798892d4a54179c34415022ac8b27c9a9dc87488876090f4d6221734722b3713e17c831c4c70fa0d0ca3a4e51d2725ce225f472b61e6228dc9d061dd2f2b4699525e896d7469daceef39b9df31)
(k 6 10 0xa2c4c4fa8f1b226234a934e6ef303fc3e4630c2b6c2b8c8e3608f91d065e13f2709798c9fa1927a4c3e2210f1b2832f236978d3a0a7c88a36c3a38a0c8d2d147a1947a7cbde715)))
(k 7 15 0x246b90ad9b8ada390247e22c31024be4649e22ab23e47d2ea3bcc7991125a9bbce1a13779a8c96a2aad409115c891cdc9191388c9d5648ca0c4447d82988d31734188a7c978ab28e722bb315056b7988da7e8e570714089f568812724c64f23227115599c13e46aab1b2ae62a0845ae45486f5193f31246d62e68e4b44fcd351d05022ad41464d3889dc4dcef989224650d8881dc831c682a340a5ceb0b))))))
(br 97
(br 84
(k 7 11 0x25ca726e13a62c6c4b8974ec7ce2f3064a563e47d0f272755381d6371f4b901314f30a720275b588b08b809d64664903399ba8c454c529e1a47cc513e43a6a2229f21e3ea78d91b2629aa1c349314fd358da9d3a21a9522c29cea34a74988f68aa066ead26e2048b25e0243c5687587a554ecb)
(k 7 11 0xfeb323e42d019b90b3b48fc065aa3096c2cc50ba25ce31f1473779a744dd467698ab525a3ce821e52d47d370fe91bbe2a3be0213f88a1c283114ed1c50547378588a9e5410504ef018f88a9e4b59ba3d8aad2227991b12f1f10b388ff375193726f0b08f46e3e9bc055ac9))
(br 100
(k 7 12 0xa315a48e228b24efb091558489033751854bccc12b419d223faacfa20456ae43066eab26e5698230440ab4da7545c2c26e93a8d1a2ad234bd4709741a5e88c2c8590e4dd571f0ad53e5e2a72748e227f28e9b9ad17011e62ad2212aab7daec858818788f0ea810571d502b99792747c859378785789cd582ed)
(br 85
(br 83
(k 6 9 0x88c7c714591f15746e3e1071b85cd522ad2363164648c91c2ced4349193ac59b837a6a911dc4e6ee8b27e4e24445ab448ce262d5c4443ccd50689c6e3ec1)
(br 118
(k 6 9 0x80c9c8124655e3e27447906a91163f88d5dae64f110ee0a9b3c8d0e21d0221d578f84e63e4e646a92269d9b8203393caa487a025da764ec1)
(br 125
(k 5 7 0x18226aa0c7d5a9d1355055a47d0f15b2760b1456a2224582bb)
(br 69
(k 7 10 0x49c93c7c505234464e4e4ad3066f0b0a318248e230114188a4650502ad93939102ad10680b066e7f1278889ba4e815685064f0b47d829d1015191f4dca0c9d5a47c4e95a40cdc48c42e9f055067280c9d82c5)
(k 6 9 0x7f314938a330527858fe13f275da444dde64dd2747d829d08899d2260891304fe44415ce2f310b40ab418e82134a0c4e3ec14e8275e62829d56a0489a1e8f9354e92742c919030fa0b058a7d)))))
(br 94
(k 7 12 0x14e76a02a9202768652354eb91da404ed27288880c6cdea79189729c87c44ed858ed4f8878a71be032311176c2c49d16445da9f5c8b922c4fa750b48a8c25e6f5c95246ca9116b9809da1bc9f53b2c2e52228f1f4dd3a51c2a68e47e230b3e89ba456af3)
(br 118
(k 6 10 0x2d45d217392c2809019caa447e022c2a09545d40ae43d9234787521d020a385abf274bc3ac8d73110975cb2c10b96a05724853524e909945cd043194385cb53ac1)
(br 83
(k 6 10 0x2e448e224e89aa224d51f2890134a0e361b434a0d72ad11a43522cb2462368340c8dc8cd622669c2c85a7b23869571573a9222a55741ae49dc342aa8caa50689c6e3ec1)
(k 7 10 0x49e0223c65982655da445188122279a460249c65a3576b91e63ce2229220d732760a7428cad40851c4450502ad4e9f46095a2b4c15c9312468f18256c7c9193b48e4e236c132e8e6b80893c442e31193a8c54902ad2168fb053a8b094a054659ca3102ad8d851c2c8fa32a2ced2388881798f308d5cc4576b5))))))))
(br 119
(br 97
(br 101
(k 5 8 0xaba6e2b4b14de468bc1421c8f8a88aa0287918b1314ad8bad44f8b526e8bac51f0f)
(k 7 11 0x91cdca712353b4c80902b520a51e1a9b851cce23c80a748143c3cf2225012828aa5a10f1562a056a216812028f6484091f374342061e7907744a020ce8f10e3ba243bb1502b532672ad13e51843aa4a3808d34e8c95d848e028f11e9b8b186a0c25b0147b255a55c64c7c4e88f43c3c64c5d6623c85d150d25a9aa1a4f49aa46832a655e766f47c3c4e92b48d1e86c141239ea3e1e86b4d4ec1))
(br 101
(br 79
(k 6 8 0x5cd1d1511f191264cc938c82bc05a71b0b91f6022e47d2668f0f0b1948b18688d5c8bd2b4b14385cc545cc052f2321e919234150f17242a5d264f44346f99c156206f9dacc828994bccd7717)
(k 7 10 0x22a870d38da1e930a33391540480ad50e11b2e523150b58d973014bc8c4b9662450f499771710f25e8da1f374988f1bc8289922ec246d2b4795c9ea2aa399e4646499c145153386a328a91540636b543849cac37926bb166919270f13351e0a46c915aa1e2eb1))
(br 105
(k 6 9 0x11522a404952e646a312380b045996a60b2451899acc80ad44890a2450121566a78d8a3acc8d89da5b1b309170110f48d1e48e1a405238da9d829f)
(br 93
(k 5 8 0x2b45e91723c4354e4790b28f2721b1737c153e06f8ba3d92c1)
(k 7 12 0x4650f14e8ba1e204935aa7c499175888724e02c90935389748a02276a745e1e1272354f1914e8bc3c53a02b54f899ac42e52f0b099a7eaf0164a1487a5e43e2e45d7a2d44ba0a5aa37174fa8c46d2e4096a4ed3545d054656211f53119588abcb6031b64ab485843a9d178791724e97a2e6f8286f13b055e8a722e2768f2771b53c3c9392f8b88f53c153e45c4fc04237174fc2d92c1)))))
(br 83
(br 135
(br 101
(k 7 9 0x4351b0de60a37172cc549360df0d91af41e58a304a3c6d52236a95ea4c3055246891305a62a45491a305a7018d859919499154f6467934e1a9f27a113018c89b9e40de7980c6d5206f479e4990938d8933caa58ac3)
(br 141
(br 97
(k 7 10 0x1da9508e27cb3808b176c649c8b1266622541e6626d9b81c4f33f1394b5829f8f8c159c2c2143ecde4387d9bcea9560932d3076a8e8559b148291f4d5378c93119447d33192689ab4c23e993988fa649e832169b9f68f9be7e34c971bcad0754993747d0ec128e13c978fa66aa1333118247d333510b4cd148098288ce4f2a9)
(k 7 9 0x4f9464eced4051e8d10e49aa424298c5d474988b9da9aa149ca6ac155b145889f122ab25a9a95b11b4f98ac50a4b5392727960c2c2165760848a1c478e24cb143786d479372bb0526305532543b4c5609dc4889160acd563b48f085a450ab31394d52d76b053ed3))
(br 136
(k 6 10 0x23cbd11e9f2ac4e89f07985aacce518b92ad8245d3b54d1eb30713c8ab4c455c7e16099a7c2c4c9571f8c8790f64191f4ca7552c308f4f89961898d6d56d3)
(k 7 11 0x4ac8c548f255b0c2a454b4d86a317227c406323b5a6c34791f49c9389f8fcd45993f2d5589f2f44facc3898aab09ac7c28e3f378593726f0b4063226a9d54b0c4f95626e80c644793f2d26b2b61b4eae4344f8809dad361a3c2ce0262923568d361aae72c1))))
(br 143
(br 97
(k 6 11 0x994ba8c9187f2a5f6264ab2a30d23c030a7d329d0614cc35073f8cc4412f0b96856aa5f625c4ad52834043c8ee20d52ad1524ca7e331b15186a6e29a9aaa4478d8a9465f60bbaba370b1fd56c1)
(k 7 10 0x4f88549858a142c50a80c66171b047ac49f8c8937dc448593e24df6c11234c9820b946c8c4c91f193053ebb0ee2c4b91e48f091a653e545198baee2206516ebe2629ad55398598a858d87f236808699cb1440c8ccceb255e6a09f99c6622173352329accd2d2ce5e93f3991aed82ab))
(br 136
(k 6 8 0x15a5daac4d95227a98aed1b2313f4aea211abb176bd07f59ac4abafbec25cab9388f4c53f768912b461aec23d5632e8a0eaab86a7e6719)
(k 7 13 0x4dd5713e5d9bc5d95761bec5450b3b65a4350b21623c23a7e6719316aeab16a6182928cc8e1a94ac4be182c312395ac51e10a8d4f8c12445eaec2ecb346a7cde4acbb232244df370b15a8b127e3329094c653e27d628fa6b2c619622c460accde30c76a3e5606f54966b111eab48855b0d5a244b12ad232424d91a85c153f1b))))
(br 79
(br 139
(br 101
(k 7 11 0x28eb121abb2461493cc6e8e5dc1421a98ac61e21a8dd1e0aa92461bc4a9221bd624cc34b95da522e5db19126465da5e826691a6a229309948a22ed5c891a329115c9910348cf34ca3ca693288ae5768d)
(br 89
(br 96
(k 6 8 0x1632742c56cdf0524e5256210a5c9be162af2d76aac589da20489927a4a1495a28a4ac4ed8db2429285274b9254df19)
(k 7 11 0x1194141fdda58a17451224b96b29122a8881244b1a6ae4a4972544ed2c69a162c9234adc2d46235271624a522246630b42c6c244b523cb94992d2170f2d50249c1575b43d4140c2d0a2170f1025cad4baf30812c5562172d86898c2c55992b18dab493976275560ceb9047aec42ac6bf4546d9225e95a36254b946d7c454f25253b278792b23d1f3b44e95a1e49d47cce3311))
(k 6 9 0x1328d47c235198f9193b889c6495a268d47c4447b045c90d182b909fc8e268f889132e50f2265cad5e69b047aae3ec3)))
(br 101
(k 5 7 0x6091ebb12d80a2ab90a9809627d0ae5c8bd5888f25ab98aa642a602c3)
(br 89
(k 7 11 0x9da3c408815ca8c27572f32164097247d3ac1091798c9568ad4453a2ac9d2171b23c8a91b3268e85ab43b8791069d93bce9e7d1025682e64ef313b80a3d2611f113cd76b52364791f06740c2de62364ec455a13b0160b0c5590156c6325e9ac4e360878fa235f1272f478772ce7f25e28a9cd6d438dc2d4642c7725e4188332a1c4890220d3a5cd1d82ed)
(k 6 9 0x9923c4b88f9396a4cbcc23d32c10ed4788f608c124e992d5e69b16a2d60223623e22b52f450d56c176b4c4051e13a4a911418aba36830f28f80a1e3ec3))))
(k 7 12 0x2b5111564d972f3048e86ab56855c7de72d09988917265e69d0a9256b11628f162a326a8ba8efb8db0c8b92d2e61623c30d1e79117589491fd865591e9d888fb324931268890b455012c592ab56831526ed1da21e76445871f10e4998656d1cab9754885ac455a59d4351c2e3609d89a244eae44e9f45da2a50512b527a85c5c8589520e3ec379acc2a62a2ed015e8a9153011025991b54b1586cb)))))))))
(br 101
(br 91
(br 128
(br 135
(br 130
(k 7 11 0x163a7ca52d1131b04f8ee7989a8659cbc216562155a25c894d89b2b458aa49fa79f459869a37212cd124ad233dc388ca48cded346d52a703b95a81228318ef1b07d2b52681b1ad446d523c895d152946d12c3)
(br 94
(k 5 8 0xe2890dea91fe1f573150fb44a943e8ff1668d9ff2d4489b5ca141dc7d48912b5)
(br 148
(k 6 10 0x214c50c5b1966a509b0af4f16345328b92c50a629f4589471a745548b31dc8d1a659ac50a21a772cd4a62a9c28aa92c4ca6294ac310a9688909b4298c8114a629dc5eb5)
(k 7 10 0x166850a73fd0a5acb42d52e4d853a153f0d08d9fe792d54a30cfb2d5621c47d2d49314a5aa2552294a298a7d13ec30912a4d347bec4891e4dad6be630ff2e65a2c4a9a28b5a5e8f3fcb98a8a724c53bfc588de2b5f663428479e44d94e8d12b40a5d8b4d))))
(br 151
(br 125
(k 7 9 0x5ca5c5ea0aa911e7f911a29e4272a59e92123cff8e853642b9828871438e8812e62705a2a2c2daa5408a5a285da9442ab5fe4148ca15732d1232a7134595359851512a916f47a94c60ca4f25c82a35271b)
(br 90
(k 7 10 0x4b43e95244856a2c638618da6c4752dbca3ebe6311e0bd364652d4b898a257e4b51d464b7290ee24cfa5493144af423416cf242a3c499367d588b09f4ad40913050bb25cca5687d2b4c54087d26d620c74b9f4398f731a3d1287)
(k 7 10 0x459db55454c5042d551599bbc6290e173155ec8c99aa68d84998a8b3b63218ea0a1c2258e5caf646970fe55516295dabf2861648f3162646c98a5ab99184bc551b12e37c4d233e8a1c5459c6c4b8f2126972fd162ccc513e7f2ecdf13a091b2268d889308ef1de8b27d1b5f18e5551b231724d95a17d120f6b945a5c44889529364644f917133d94917355919be6705)))
(br 127
(k 7 11 0x34c5f94f2d4ed698b2a24295134553453926afa1df739126127735a8c35f8b569ca429d49b3858c647dd26ae1f66b1f6a7a18f7186a71a693a7cb42ce8a6289f97a932828728229e5a5b27e9c8a796d7d6a294539cc53b0d7f2b13e52a2a6282b4a935a2c45a9d7e27ca96985690f150bd8acf415b574397b2d2bf397d89cd8c5692653a1d6b23)
(br 119
(br 145
(k 6 10 0x21c7b0d28b11e328e21c5122d55a430d26b20a416869e867069a3a2c798a8bd54486a5243a2c8a9e6669fd8435e0b390c54596a2b95f26c5b998891524b9a5193585ea34a7bec5e93f43ad5271b)
(k 7 9 0x4495b5782c74416d6554b3afc644163222e3a0f68b24c585271da392d1e496c7519a9bec1031d5a97e4cc90d7cc382933063a9ad4c38ccac309f65a9192fc1ad0eb5399662d4c65146f0b330c64bf10e2949b31926b5035a94c6214b149beea71b))
(br 123
(br 153
(k 6 9 0x10a52d7c4b8b316697afc649f8f3478548974089b6397c40916639bebeb512ea784b9fc639bebf050a93285ad1505408a915248d7e1a25c8b1bc7f5c8b516a82aa51ed3)
(k 7 11 0x1455acc4af8978c94f698b55fca446454c9330d2f2d4169e25c61840d152d5a94330e0a11631d1461cb6326faf845c4c9ca6222c48a9ce75312e45b0d7f1b14f8288f17a8ca0b4f4b8478fb4f29da654c2ca9d7e34c698d3a797c799a68f1a679afd6b2b))
(k 6 9 0x2a66324c37c4c26cbe4784d97c8f43c8c62a2608b4f9be0a22ca71fc196529f10aa2cfda62bf337d84a54e90a7c2a572a993f4f18a4cca714e8569cfe46d7))))))
(br 140
(br 88
(br 50
(br 139
(k 6 10 0x2564f9e499a4416693338ef5d9c42cd265d9224fa1427c873cab43890a779335460a1e55b2f2529686d316422b4a2b5c94c7462caea34d0d79ea1a57d339696a0f299b5e8b11)
(k 7 14 0xc510a2cd21488b346d547d88f26d6a4ac42a372f7698c4ad334dc81a373f3bea62d4ef919374ac5a9f7531f7237f91b544619f73d1fe8dbb42cdae77ccc99bdebe35c999eeef46c52ab65e870ed9f90f9691b2d4ed30e5622a24ddad743e6e46c47ad43c51b49bee5f4d10a2cc9f3782a51a5d1fe8790f4fa154e24424e9a42c3d862444791b97847d361e635aca42b4ef998d79b88dbee5f05))
(br 90
(k 6 7 0x2669ba449905946861428a723e5623e1ec50992c86f19c9a25678a64da091319342ed326d4392b0db1d43e6e89)
(br 70
(k 6 11 0x21e7311d43d668f28aaa9da8e899878995dbfc49932c710e4c8b32a60a166792a54a891155545997d226bae431cc20d63fb1cff2c8590a77f99e5645c53a2eb387853bc5aec5)
(br 105
(k 6 9 0x13e439e4910d749932828934294a7113236a0a27c538574f9e4911aef14288795c4fbfd4a8910a35d32b9)
(k 7 11 0x45cf53356a144890f8a88982845a658a244479c422df68952835d1f572249924425a7a9f0e643d664fa9d0a6f13352852aec47b5c5290a214a59e8998ac3ce2414878ff31df6a50933190f35d662cd3e854484fa1443a2ea52369b8e63dc27eae97ccd8f055684394e4d8c74cab418de247b5c4c86b4993647c3d8a79)))))
(br 76
(br 98
(k 7 10 0x12f510d73b98e7921e5d9aea88398fe8d25ca21532358ebb096318ad92cef0f11643ceed73ccc410599b1d766b90f11e4fc47bdd8ebb35e6211e639ff1d11e4cd234bd8e48dfebb11ad7a898487976116d743cde22d2f21)
(br 118
(k 6 11 0xbb2444f9ae27cd76992e850d32fc7918e9738a94959e2b5069a3e6234e3613f3dcd330a3c97bc427e4b78bfe3a1e2792368b8631fdfed34f8f13fd7695)
(br 138
(k 6 10 0x12f0e24dd2f30d0435c8417e6998423e5f21449214aa7c9092a2349710f86895479fe7938aec3c90d246879fefb3888b90ab4246ff7d86f2fc9747897869721ff0d12d87bed5a91)
(br 123
(k 7 12 0xff12b0f2a6bb1fead1512255a5da563fc732261f4306192631c3cad8d8ad398ad639055ccc42d505308871c51209169a94b50d38e97705268388d330c7430c3c49aed2a8f17687a562fd222ec5acaea22ed0f4ac42a46530d)
(k 7 11 0x852941bd1f170f131d0d5a8f11e2612265a3c92f29431cff3c512b512f789fe25ef10d6ff29a8f3ca56a2bb0914296a34c78c3d2a21a852940d6548c230cf30f988ff43de29553825ab5309e2890c222f313c896a6a7978a557729)))))
(br 72
(br 138
(k 6 9 0x236fb2d45f9ee3dc937787dc8d1b7f89346c972b65e871da5390f6187f236a717e2cd2e892e9334ddfb2926e3ecbb1f6934b83797ef72a6a724e3621e656185aa4cbb0fb7fa9d5b4d)
(br 118
(k 7 10 0x10a529f6d7063d7d2999847ca44aae626097a9d3c9a86faad7e36f71a67d878a54b5988f74b859d8c7d94d308b549d56372f0a53887ea947e6189534c4716a69a3c69accfb0fb5396a528f14ad5636ff30225d0a176974a8328c7888fc63a5d4a4bcfd535330c68995599a3cfb4c56b17)
(br 123
(k 7 12 0x2be948ad3f62f510fd2cd1b4112e308de6188d53a149e8de0fd37d7d33aa8c329e9a4f499a5e94d548ba671d0a77f91f4d3492d5348691e4ce2223e633d22a5443d339e8ff31cb321d1230ca70d29594cd429c69ccd0e31c8f4362e2248b184c3186a794a941a50e21cc221b175348698e47a1ea229c86a542e94a65948fd45c6321d12b5)
(k 7 13 0x186f1aa99444ad49a93f43869c362e1953743cff26e7fd349b9fe8708d34d0a3ecd34a94b179e8890ba2ccd7165faa51a634c6f2cd128507f9ae2ce1f751aefd52886a86ff43d6a46d5121ef1aa99433887c6cd342a9a5291b34a5652a718e4382265ac74362e3fd1721e7f8fb978972362f2d12a529e67a18f5f11b171fe95086c5d8ea51feb5a881bca7aa99453a9425e2e53a542c8ca4aad652bb))))
(br 84
(k 7 12 0x8d30994952d4698499947fa5e90a253e116711f6499455a3ec8b6bc5423c4f9ae6f8b834e2e6507f9455a959e90f1fe9bab4d74162a1ae6521e9594a9c1852a2cd1234ce21135f126479124a96729534af915a6a2e714461e22e829c4449264b8bf459455af7)
(br 92
(k 5 8 0x1173b412af73162f0f35c1168d8a88d2367fa2e9576a7c7d9eead)
(br 68
(br 120
(k 6 8 0x9f9ea9c878fb5d9da95166c50ad6289f7698c539ae3fd7656a1c99846d0b0f539da35d0f6292f3fcbb43d6b29)
(br 144
(k 5 9 0x46c76976ff0959aeed1fe63aeebe1bc8d34e66a512ead10f378bb4692f45c8dc3d2ec5)
(br 56
(k 5 10 0xed4750f2ec8790a3c895ac2611e495d44ce6b8c718efb5da9429cfb528fb5f863bed2ead)
(k 7 13 0x174879ae59a34429fa3f5353b63626ea714ebf1167da5d5a2b437a6c43d6663a5d8a510166635293782d050a16b2b11f332469587323cef35e66872561bcd399acc295af370a55d8b34f92b4dc8d34daf4111b317e8a727c9520a12f43daf6394a9423ab54565235e0b3722a316be21f5525652b314e4a87bc74d71febb52a1ec261))))
(k 5 7 0x35c4a54f0f1763fd0f628ff27dda16b87a9ced94a549e9765358aad)))))))
(br 134
(br 88
(br 90
(k 6 9 0x7d1265151e12379a528f0ef998ef91a1ec2651261270f538631f4398f2592b654e8a6547cacaf9379f89c8b2791f5de45e229b)
(k 7 11 0x2649fa8a2cc22bce7b171318b898ab6661ee77ccc9613e6526cdf0512d9e8a543cc5099bbdae5310e48d333fd1624705246c53fab4f20fe8f2443be66791519ba731b1177fa1f2d32bec0f2ad828ad428852667d9e51b6290f13d87b0c46d0efb13f6b91b77ccccaf111610a3fd4a711f67a57d054cc4993f179588b9af3f3fc53a4443df621f451fc87b5cfa43d4e9322e3e91753a7ccad3))
(br 98
(k 7 11 0x10a31cf221e793b8972563bad423e5656aa622f0528645de70f3b9e6629908b2468787f56a56970d7828ad7d839a86799de1e794c9c40a09dd321e6778b9e61e0794cc3c77ccc2662e45cde772e60a4cc56a1f1b0d74c95b517d895a54fb1dc4fd370fb4ddde7fa1f5b49ab56a811023c887a6c9f936458a73cab6462b64ac3e36f1)
(br 93
(k 7 11 0x9521e14c29a552e3bd0f414de21ca57d8952b5295aa041df2d8b84f4f24508bc54e26f29e1e194a778856c548a8ef9ecb5517d8949dc9b22aa8a526510e31a54ad5aa4498a529fa6616b1727f230de3cc3d360f743ce29711e1e4814aad656246ff43d5a99)
(br 83
(k 7 11 0x6ba1f3d1164a88ba562227a652b4d743c8bb4d0538aa4828fb0e30f3c9e21f4919e4789fd7e991f626f3f1bc32b4e2e1bd5f2570f2a6d3132bf7b8954d47b9fe3fd3f91a1c43df612b3169c5e7a2a661a46bf17e991f65a8df178a8b534c5a94a51cc3328348dec34aafe5291)
(k 7 10 0x990f354896c3d3271091986bf9b9fe1e4619332d87a445c90f4c8fb21e9734ce23ec3ea56568ca972d5220fa255330f1324290f3e8ca9734c2550248ad6529312e4c92a204ca11779b4c4792f0f9e8a921e79a657e12f0f2fd5a296b522e2b6669713d4092222e795989925ce30f34d26414548a9245864ad330f34ca1941266261e69995afcfef7)))))
(br 125
(br 98
(k 7 11 0x2b6a2812a25cc141624098f3982c8c204c79cc5c2658e07956c8dfe5c83c916ad35d631512a4c92e29b0f20b37338d72eea245c45dde97ab454e6e1326f8ba5ed745c843fc32a2e42a88ef12fa8bfd320feff31c8b588ef43cff161529de2b65e8b1de25e5e7fd45031d1de1943b8caef16aff8e89723a9aa4e1e15b4592e55526ef26aff4bd5b1b)
(br 86
(k 7 12 0x10f7890f48d177fcf47785a913aa8959ecbcef43de263881246797faec12d3fa44429764f49e414aaa0b2d3fa4cca46d2d23648d0f11643c6ec3354c422e8b2228752cf4f2b10931fd22b08911fd620c6555261175558bbe3626458912ef6388b08b25dde931052666e879fd7222c91a9c5888b07fbcd552265122b5091444b19e84c90f23b09e5ff15)
(br 92
(k 5 11 0x49b5c9aa442b64a8ff47132a6d569e5f8994d44ccb61e2a5af1512a9a88bd3e2a4451545daeed)
(br 74
(k 7 9 0x8791e789febb22e8ea2278bb47f93243cbb888538ff3746c3fa36ff48c541328121ef15d8979ae9945c4789197c6c4bcbf89bc5db3109147819e72890fe917f86735c479e27fa45da2bed70d72451f171e30f21e48bfd4e3fd773d)
(k 7 12 0x2c4ed0ef35e66414b522687a0a8ba3c5abc48bb1d7608f6ba5f1346c31c8f4296b177680a74bea2657fc7410a8b6b85298cbd97c4c48cb097b37778d323abd0bbb08879cc8dff15047a94c63fd7b0f18e19515294e218f311232d4850a1948aaa4428bb35ccab11163fcf23fda6a59cc5e7a89)))))
(br 119
(br 98
(k 7 10 0x35c22a9956a5c3fe3a47433977318b830a64b18aad4f123a4cc22d631509745c865624c9cb0cb98b88b26497132d71163c4f2ad91c1429461a651e1324086758ad48b8a2ad4c35893509594a2b614c532794991748c49d8d1b11759bdd2f0f)
(br 123
(k 6 9 0x2fc5a91b5fc545695324cb3448ad5c8408fa44cc56b171334ae3a224b98bc1458459ca67a4154528a7d22e61a566212eb324d730f)
(k 7 11 0x1214c88b26533b0ae45f96a1946bab4e22d523491174b8c35f85ed04c345e1f3d1174b8957885cc8e0a1e44288598a244cae4187313ca561e0b09e61e31d2f3d12246d2ead0ce35d1648856a2c99256639f52eb98aa4c9886bc55722e494a2a30ca2c5e7a79878792668d2b445ae60a21e8dae482ab5e246d1743c7d5aac4828b58a88124d05262b58b84c96b310e678d0e1ebb)))
(br 137
(br 98
(br 120
(k 5 6 0x15b3f0a7af8a79fb5c1e5366b88b4f55b2f16a4143cca54f0f)
(k 7 11 0x99177170c722c7f79826d32c70df175d8409e5ae8d1518b894b5ebe1bc569fd17a789718e949728b22a4cd8e4c6527915a948bb2b58f510c31b97c144c84d95ac718e9ba26824dc31d761cd5a999891d12f5da5c97ab50213653964671374fcf747bcd62b509323c7f5884b26cad0b9205366fa08afacd4e2349711b31902794c84798c4ccc44989323cc6b12056b0f))
(br 92
(k 7 11 0x979af051330f25e2651a4bc22e5f4182854b5da615a7f5f869d0469a661f1511e3f8998788b08b4f9be0a20b3378818dae7f69ac44884acc5ae0cf471fc45a7d7eed262264aface524a498c3c8bcada6091328994aca44acc57ef7)
(br 86
(k 6 9 0x31c264ff3727a8aa370f10597a1e5d9ee97097b1d767b92f43e2ab50fa3f83ea7b375391b7bafc2d65e25eb52c68e57c97c16660d728a9e7af1)
(br 74
(k 7 13 0x26efd1a65fa642fc1e5330f8a9da2fea27117f1126e948f729e36910b55d8d30c30f7ba04a8869c5cbd3ce4243cbf34c9194869b5c9147869c5d033d1a63b57e3b4d31dabfaa887a9c69c5d3311e5fbb4f217e0f230ca61ea745d3317eed4682ed328f08f43d76815acc4878992d5764c5331ae46e1f2910f98a2243e525ecf54e1228e91d13329aacbc3fa6231a524cb5ddaf1)
(k 7 10 0xd70e31722e970793de822f451cf32953c3c14f373e879bdd1ebf0bd45e8a45c8aaf66e16265076c86c29ca9448962244b159a1652d3129328a73b418dda2cd4e45ac50af10f10c7398fe8d4c8a709987a5c7688f9eb4c5393276bc50a1374c8abc3d4f294ce0a57d171eea3c3ca39515d9db2f10394a6612c9176cdd6a29c2668af7236264b1a2b4c265ee53afc1e4d34cd630514e58ad4fb31)))))
(k 7 9 0x45c5c98a2b420652c53cc3c2c57222aa0a527962c14244810818ba1e899e882a651508ba0526b15cb4c0ce953162e23a91a9cc57885150a4a9731769897c7453d4f2317640d8a5cc5e0a173171e2a71322a9720f269a9c698f2994aca4379174a48b99d1a2529929d173cb161f31)))))))
(br 79
(br 128
(br 105
(k 6 11 0xb31667d1665483a9451fccb29435622142d99582a713324e361628b1f43ec3e8e2f46f1828b1f646ef2521f4a7868224459da53996534789b5c51d162f4fa065608aa995195892d5ec6ddaff)
(br 130
(k 7 11 0x11322c23c7d8985ca2c549f69e0fa56aa42a4c25ca6c5c8b147c6666c713650c8d4be262e41e56260a9e46d717a54972598b30b12a4b9a3a474f3e8306469b23460aa54e2a5870f147459213e98628e7d30e1e08b5cd3d3330e46ef)
(br 95
(k 6 11 0x5b06732d3489d1c19552c706b1233a9238ac7eae28d1348e8e25f1348d1963a2c48891778891fe8d9dc9754b0c638a52e63e3048f9fe8746a32ed08912252c8d3644d034693b1d4919868199552a7)
(br 135
(k 6 11 0xbd113a6ae411a77a95125cacca391b4b88daa4ad0852a479a3ac41968a8aae69a234ef599f43042b69a79548ad294ce2a52ec31479482c4ca56c6494a6ca9a69195988daf4afacd1aa7)
(k 7 11 0x5cb5c8d849c6e5eef1da2e5ae35d522e5de3fc8d9febd1ae459dac11da90ae47f8ed60a9421c5ea9dfe3bcd75cc551b232365982e4b34b9bc8b30dde182a51826512360a3c3a88a8eb333788d11fa69d51648ddab96b858a15152944ccde22a52ab516214a576cbd8e2e4c1534b321ca7186438b92c4a963a0dff19)))))
(br 140
(br 139
(br 118
(k 4 6 0x12125c9112e69922b32c4b9)
(k 7 12 0x2cc5998e2cd729708b5c8c72e52e1734d12260815d2ac14692eb394a4c30e5259886b060a1947e922b3468d709152acc1226505955d0ea52149560c35a6a71214282cd1a61485fa0c746a9c534ca6f48859a357220b2310348d1aff08d4ac45322cc869730506f48d293fcca2cd728d60aec818654a56621b3324c434b999c8e0a3fc53c34868aec466610ec12154d94995a6b1))
(br 83
(k 7 12 0x5694a32c8c1053c9a6b127ac12b44495a21ced4f460ca4cb3f91b5c8d92363856a143c9326095a9578821e1a63c8c8d95246cf2c35fc7c86a2a3c67a26a52d7e522525150d9eb0cd3112245111a6c14a8b13051146ccab39dc3c4a53d619662b423f3d569d42da4643a522b459a469a6527e3fa55e215b0330c48912a524661a557e16d2121c992ba35c0c9311b48acd1aff)
(br 118
(k 6 9 0x14a1852b2912af112e246978fae420d625c821ccab10ca8aae646c70c73c56222a651d48a9542a8ea8ac8d72d71720c6b92c4b6a6848accee1a6b32c50e09941ac4264aa32ae58eff)
(br 97
(k 4 5 0x12f0f3fc25e1e7fc542252f1f)
(br 76
(k 6 8 0xff48de2ad1219aae425d727f8ad2471f15aff1235c95a7f63c5434dfe1bc790ad8a90a836392310669ccd1f6bac412a8d7f88921e8fae52e4bc8290a4fd1f454ab2303c4b65544bfd8ebb)
(k 7 12 0xa50874ee221d4a560891a1d3b429956220c755cb5c2255220d625cb1c599055c8a90c75f9668910f33846a4e36b98a8971825cb5e3e17211a6560d5c2951220a655cb1d760932cd729708922ab91730597b1c588b1182b93a858d6260c8e522c44990690ae45cace76d7999bc31cd75c81951a3aae44b8b96b87fa46ad2958e898f84b98e4bdaeb907f98e8928ab62a3fc26656a15e24148541b1d628b))))))
(br 134
(br 83
(k 7 10 0x26c32936548ad2a4b4a7a9b9196cb30a98b8a987c14918fd13d4dc8dae126fd1fa2a27eab537238f89ea6e1ef1091305365482da44244c1a3a6c10c8b16d79a3aa6262a586bf2461369eac4c10ee9eace1e4f49e87d4d93d35ccab1136958a494a659eb062ed3)
(k 7 11 0x96a442a4992e4ada0c3cd3152608915c8ad45856a5cd38b917618ff1723fcd73e987353f40f317879174bbbd669307ea4491a3ec12e533379053f499966ef8b863a2e9b043d1d3677afd32bb1e26989b0fe77936f1415321e248da68723e54b1c594ca9a8f34d92377830a6c651e6919f5a6d79984e4ad778934e5370527a95a66444654d91122333266b33eb4e2eb1))
(br 92
(br 119
(k 6 11 0x971473a91f2c4fa4cc3c99859ca61e4a53391c14a0932879334be0a3fc51cbd7e234571f53350499282909329716137b5e471524623e9309996aec91c552e4cc45c560b17)
(br 143
(k 7 12 0x991671713576a2a22ad722c4558e99155639aeed2d92d3f42dc552f23132969824547d3388a9f48aa652f0f11a1d53651c76a55fa05b25dfa76a24449f40b64bd5512990894c9da9509baa9119e844937551833d2d9d66af108b1fb21338fd4b95511340d33352824cc558e18e995d896a6cfd18231de335455dabf)
(k 6 10 0x20b2345c8a9da4b915829e32b22e3b5ae2ed1522a76b5d174688acd48ab5d17828fd1513f5dad7789350fb3d0fa4cca428f4137933158794709b4caec4d68e4bbb57f13)))
(br 86
(k 7 10 0x111878fd5fc7c4842a682908a953c7d7eff058c1453afe262232314ebf8fb1c91905264a73f65631cd713635dfaa78993d77853c753d0b7134444741d4f33d53a6c4cbbc11258a149e8ffaa9d5160b6819fe49a467553bf63ef1)
(br 74
(br 152
(k 6 11 0x46c08146c5d77230c38f88d538a70f2995dc3c45dda5eb4c5d91b53894c7ddabf077ccd665f8995d81335f469fa69c4d0f0671e4992f63e6bc8d4e226bf35ddaf1)
(k 7 11 0x3c429e1e14e6ba2eb304b94b05a63b4a75f8a73b5e31307f26e1e2369b3f57e040d7e752f5faa717aed78c7c22ebb24445d7653b051e3b4a735d1722e61a048797e69a4443cd38b88fafcd353b06521da53afc8bbbdfe4cc2fe3e44daeed07ec8cd60b33ca3489bf41d4b6d3a3a9de33d))
(br 68
(br 158
(k 7 10 0x45c2a58e2ec7f86163af51b2322e3fd4e3bd864e56190853a349492e4e62eef59c3c8a8ed29c97b1e2629ced1db392429a8bd8a8ed52d8431e0676bf63ebf21e2c42c652d709ccae527face2e14f0f076a5f2959c5c479214e652d789b4c1d6721d5fa1fa779a6b342821429cea42bf6071f14f0f1a67ec4d62f1)
(k 6 9 0x2ecb10fd2364623e76c4d7e11ab38788f9dabf132bb789d4237353be1e2c487a2eb3698879ae779a6b378a140f1a3a9e1e8b88baec87aaf29779af05))
(k 5 7 0x21e78c7c63af44f61e34e2e3c463afe3ea718e8b97eed0f23bd1731e0a3bd1746da6b1))))))))
(br 97
(br 119
(br 95
(k 6 8 0x2a4949fe0ff56d0e6e8908b548409224a513475186b2427da254b01081568815494311294d854af7)
(br 67
(k 7 11 0xfb1222248aa1ac54cad48c90d21b372468ba570521af10cb191013c93f27bed26b10b113758995f621a8cac4c57888aa3e890cec510248d13015aa8c7d82892258c542c527059b8b10b148a0c314f740ad61a2470d41486b15e2ad)
(br 71
(k 7 10 0x45e7a45e1e24e32b323e8090121e60c14de404c541a9415c938792b0f28910543d8a4e61a6527e5854d9585987c666e4e4798bac44089bc65128a90d22e29a599bc656223a7722e0cf378ea1e8914d8b8b10ae999bcad8a43d2b1de02b5)
(br 59
(k 6 9 0x414f11fe82aa445c4858b3782a94435ee3fe0262ad4405f610d37c149bbed520cafb3c55a21b3322a62cad1711d6286115a918acdd6a9316a0895ac544556a78b166e13762ad62ea3)
(k 7 11 0x19c79095598ff27691a5b0d56bec2470d58832c74c556bc45a53d879157d8829c4a69f42391933994995890f3ec62c155212b3d4644a889339954647515276304ea4ca0c8ca2a7921a62bc44988b1e58a8ac155b3708caa4ad8289cac26521a829c4146c2950fa4a4cab121aad29618d2910279a3ace1ef7)))))
(br 95
(br 84
(k 7 11 0xd686cdc2a28da8c9ea329744c7c47d463b91b0713a9131f4bc04132958f94d13282ab66e23e651224ac367e2628c9d4133157fab444c04f225494cd426aa39fe7539c7c1d52a4a55521b3f489be36a72362629ac6c116ff35cde322c22868325ca1895b09fec70f1354b90645c6c2553994a368ca6337868731fc244df3f1324a8ff319292eeb1c367e8325caa9118e93b80a2e3ef7)
(k 7 13 0x812248fa321ff197ba648689bc641c4639aa322332b4bc7d1223e8ca25da24602a310d123197b87bc7c3b8917bc65123de02a509b9fe898a87fc66021227104ca461a7f13240a2deead10d8f9fe3fc3fd2b1f04ac6cff8fcd4488ff5288fc6c7bbfd2b193889508ca565291129489947ba220de9548c3487bc4fe1fe8690d098c6d0d3ad543a90f198fa45faa7))
(br 123
(br 140
(k 7 11 0x22c7f81e56248cdd16ad0f22bf0d4dc9bbfd06a92be4a63e1637fa0e6e52c7fd0e1eb30918f8912656a245624fc2d5269aa231f56a1c4044a51baf8c526eb37fa2f0f3ca9c59a368b88ba36914069e1c438a231d11b4352925286c748dd5566914063e50d1727a88ace1e97)
(k 7 12 0x94aa4ad2523cacc2cd29afa9c5852a4482052a1c512b3294a99e98a971126295a224c54bad4585524f5662cd5a162549be0a21e7e91f43cfe9113d48a9c43ce2a502951738cf61ea94b89118a992b4548992058a975ac3447d665292943437c6e0a0df1b47cc55a894a4c44a9c528895998a2231b1672954a5e1f01))
(br 127
(br 83
(k 7 12 0xb318511166a1c54b1a873d18a959670125a1fca959a7e3b8951fc9eaa5124fe322f49509ea469a3a9fc91a2e4f67f193149ba7260a364f67ea93292d4d44495a4a9fc80aa42662a2b66ac51668b888a9b3d9fc64f2fb15a628a1cdcfb3144892942ace32f1)
(k 6 10 0x652327dacc8c8489828bc64ca18b3741a9407f418cb0d1e2c512959c666e232798bac458a0216317089265263c49176963378c8b10779ba658ab5))
(br 135
(br 83
(k 7 11 0x86c7c1bd1e868bd78cf44486f47c0425c798f8f19ecd43389ebc582194f13c88f3c44b8df0d9a9fc1bc935883a9c49ea2a94995220eb5f45d120df3b22e795285118275264488f24dd0d60cf51512215c6f60ca52b1918224caaa0294a5c8c9126f8d8890eb3125224d459ea2b190ae8dab43a8379667544927013caa41bd1e0de6d49849c6d524653209354d049ecc4515194986f47ac44991f013c4f2c5)
(k 6 8 0x1521951b0cab38ca4c0feb38f8b38c88fc6d528903aa26324a47912644c6d53012524f5027883ed6a52a04ce19473204408e2a50de49902b33c881102a52a4a3a2efb08954a8e36c5))
(k 6 10 0x8f8ca5c4751e5486562bec4065286917122b314d0a925d7e571b8c871167199690107f2a5122a4ca6283f9955b371124d53f5693f8cc6df71f))))))
(br 88
(br 99
(br 140
(br 73
(br 65
(k 7 12 0x3bc10e48a2a671e51b76827a1d6b1f16a23dda264b516b3f77843ad4ed2663e18c992026bc169f2322a3bcc5438aac6dda4454d58c62a1d6a454c54c8852d442a660b2f1de62838a1dda0e31f31532ff)
(k 7 10 0x10135c53e4635e2e2ec3c90a328e2d7979bc448796293b29ced32bc46284b32845d4daa995220e247bb42ccca47ce21951f175d847ac28890538c8c76cbc19471a6a23176ba340f24a48742c058a26f3b1014751e8717648d34ca4bc2665e8bd4c3f6a6870658ecdd12b5))
(br 127
(k 6 10 0x41acc2d447d1b4ed66fb52a1c0ae37a2443ab54a8b15a1cc819fd760fb47e464351f9daed06992a69fa46266862866f48a021e55aa7)
(br 139
(k 7 10 0xa5244ad059bb63a6ba3c5693348d4e14a48c743cb5c91aed1e7b1da8895a10331a46446771f1672f1ae8f52a1c5986547885264fd5354e0634799497a9b5548820751b7a668f14a3169aa76b897b5cb31129923d766f)
(k 7 11 0x3bcfb22220dda1226bbb4b53ed4b1f1434186313241d0d334786f22c18d1eb504798e86ed4cc76acc4d4ed445328343cbc29c991e51e1e4fd1ae8f9b856a9c7f0c218c992aa3e7e3ec992c28b7784cd3c3fa2c829154ca3e5e1228ea641ae9999a3c4fd32bb20a35e6e9fa9cde25e778b58f93347a9420d1f4782acfc9aa2b1f5da650f23))))
(br 125
(k 7 12 0x194891de8fab4224ad3f8afa7e7f53898aaa8690d9e93f80d7d1e20c62a029e8ed1fd128b2661c4555da3c1ae43afa7ea737838cf4652249f87f3163e16ddead43c8c1db55449722267a07b9ea9c3293d6ba3d520f6a721c9c95a8b62c5c15a7b1fc73538534f4778fe8927a9691b9aab51611256a650625a9c9d48709cc04de43c6c9cc5c8688b8a8ad9087f96ced66ff)
(br 120
(k 5 7 0xad474498b931453932ad7fc7c7986b9e6c549c4c28e938f8a7194ae94f3d11653ab6470d)
(br 90
(k 7 10 0x24c8f126ef32c34498654789377c0412377ce52625e405fe77a3e9324648de610f234dd2665b088f22680a9c419e648c9cc160293a7b144dd264749bc55de23c9b9e69389846c5c37927139892309391bbe0289)
(k 7 10 0x11fb68719eae44994e3cd16c51de22e9329d8a651764998a1f5173b4a79e893132539d4c598a249b9de0ef5c98a99978c511747c3501246ef3284992353b141bc933cd8b130c524e46ef054c8cde4581be5ec5246ef49c069e0fe77a2c48cfe77a655b05)))))
(br 107
(br 121
(k 6 10 0x7f0fa4c8852a62e8f24612b3fa4c8f4cc148f911043cfd5f315370d9990d4cbc45c92b3e93221a5f8b88bcbc4354f959fd36d3)
(br 139
(br 105
(k 7 10 0x4650d089a98ce43a8c09e40cbc869051e502ef4393146499c34de9b08cca44dc34dea726e2a46320672416621cc94996321e42a66e6513d2f8ce81628829f44cce2654461a0e63e90a38cbc3392242d341969a979224cca6cf50abd0be82a057293)
(k 7 11 0x1294348cc0cb314d4a6324f58a9314e48c814d91e464c54985ca4c86a6c86982c5464df0504fe1a875190d5390d2e4869e48c92f43c4390d2fcfd8a2735177995264f41967aa90549967a195db1947bec28b231f6a52cca2a2a52cde7241662071318b28f06f608a89bca8a4e9a26745889963219cc10ce51ca4608ce8f09333a058a10a33a4d728d))
(br 73
(br 151
(k 6 9 0x414d321e7884198e0a0b9988b98c9bda6990ef788a93bcb38c9a7330632ce32789a6ed0c1369526989aa7a8c97c8f9f9050ad8c98af127e4665a69ae4448899ea320e71932a3cc64149fc65defb)
(k 7 11 0x1de82bdc0db1977bec868ca5c933445e31f11e3bcae2328323d323bdf61b54e434f11ee4a4b969bbcb337c3c1fcc526a62c7cef7891111577cada64fc999338abbdf74729e34c6513243bc4a90d33b4fb43a04434ca34d72bd9f81fe0b614447897a40bb65647c37d741fc8f9fbec4667eed07d2b9022427f5c92147d3cc60f3150c2d321abd082d44fe17b0d9fbec3c9a699069c15321e53f7dce5df23))
(br 67
(k 7 10 0x46444632832326f34c629193788fc651a69c8c11b3f27ed391a9c8c8d39d8ef1de47a34628ef8c8ef86bc44050d9f90d77b4e4733101699378c9e2ed1de1fc8f3bc8c88c9945d9e61b3f9185197669c1456c44318bb78c665efb)
(k 7 9 0x2649b1da7daa62453f304792ee268f07f4c87f4d899478789fc46af54e21a5ca6477862a655231a3c4169e11b293c48f81a9c4050d29f05a991923e4c69e264bd99d86061153c982435a73377a6cdf23)))))
(br 83
(br 127
(br 125
(k 6 11 0x11d3047fa1953012428eb142a4599fcca2a496a3b4327e65808794fd8b3d1524768643c3f9533923b439ea2446d0f9aa7a22e8625b011670f9d9551119ec3c96a7b019fc644f67e3c916ad)
(k 7 12 0xb51fa5698af112b5ac341fcedaaa2a628a92cc514c59fa564ad668d8793950ca2aa4c55ac0449895d54c578842b156a1949a9359da7b1f11228ccb430fd448853888532d544ae768b90ac54690324c8d093628a1a1a62cfeba31636b5548ad2aa2ca342cad51606542bc43dd1b9587f3de3a4ad3d2bf43145afcee024ed3d87a356719))
(br 139
(k 7 11 0x43cfb1f6d309cad5123ed05112b5549360de8969cc4879f6ad0653791e4de3e15b1b7db1437a568791f2b50f27e8fa1e659b91f16452acc95a1ec51821bd0f59996521459894582cac498a937c7459833acd270f47c642729b378c52b5197d83f66e91a6c7ea23195a849aa42144d9e526c51661c4b349c661e23a871362163a165226f0a949c3da70d)
(k 7 12 0x4fd464dd1646d67193ec4de327d84a4bd7e98af13ee8e93232479011fb1940c3f632b59492b26d198681946f3f9370d23b190eac509b1fc42bf4c543ab5e32321a4349382895c35a6f70699cd52434da112a91123eb4c9e46433b1566314992a4bd18ab3a390d21abd20286aa45486d62929435a69311f62a024f61a819be470f)))
(br 119
(br 67
(br 125
(k 7 11 0x1c4434813fe3ac50811e52701041d848bce61a474836290d1ff1580cf426e8dc75462671b2668ed853986891a5e8da8e026527246e3a9887f91f159e88abfc8ac6e028925e8d9019fa2f191060fe9310d9f92f4fe36a3328f2ad)
(br 139
(k 6 10 0x131314529ff1909b9952b628f719632568a386c142729b8692b628a309b99d2651cc5128cad420a899889ca2424ccf3d1272b628658c91d0934dce61ad3)
(k 7 13 0x11943434c8391c147fa0a3fda6314ad78a2c8087ba0e3220220d012b4f226d8245c8c98a020cb4786a32f782856c15190a4c6d6191a8f0d7888c9121847d32a4c3e9012ca1a9b69ccc247054484988f829ff1d093329fe47c558a4e51f266a29feb0c751511591c6e023148da720a3d16469328ec2650fd586469b868789fe47a24a699632b5)))
(br 71
(k 7 13 0x1195abfc08b3a93982cccfb26427f1d4e63e20e666f9190f25632a328319d263c499232b523afb7fcdc21b455a91906f8e8a9a66938cc165ef713d3387bcc460cf4434c5499e61e2244688d448cb3d7d90d21a9b079a486f98a241767919d272b82889049cdd1224e56c506324d370d5a887976a310f37acc5a8de4bd2b2cc7bd4d4a9198c5d88d2d47933a4e3317)
(k 7 11 0x48e0a24de28b01655d91b4d3614f5760b23172628fad31330f1159e939544ca56bed265722a19c83829463d8a37f83c9a6832b451e6622b4d415f6470e26749cdc698434b92b66f0523286b4c9dc3d26f7)))
(br 123
(br 71
(k 7 14 0x44d171e6c51375487f88179aa74b4de564dc344d87985b9798ca9a5c04315e6434c54c8a94bc8698aff08162bcd6a3162f0f12b798c526e2e126b52a66f80c14319064141225b5a98ea620e6606fa9ad4ed1dab3438a6ad50526441aa6632cd262648b1dab37f8930b318c933fd2b2ed1a5ad2c244c65b1130c7538e9766f15259c3e2f19)
(k 7 9 0x45bcc41486b4de69b10d9a9324360a2567d06599c35a611620d0559ae4ff8ca4c4498a2229b808fd31457e229b8691546d0d82888cccff099a2e6549840a233f223174dc35a616737137769cc5a91b769949483295a934461b1710647c8b498ed59bfe3287))
(br 67
(br 125
(k 7 11 0xc513f62c046981fd4743126d38088ea8c80a3a93629941e4e245d1d69851d0cd3808830d3545671d62cf4528b38aa2e273176994334e0212f8dc758a892362ee7e4592f46d3b5988fc74bb4462f190799a8fe27f3d27a22e769ac551f13f1e67b178c8b32428ccfd1b1e58aad)
(k 6 9 0x62bc4b504756132ad428ca2a4e7b1769c343156a4f424cca44ad48dbb5a7010712b51622d6a27e95a4ca322c4d53b4689169842a948ebf66eb376895acc59aecb50938eb4e2f19))
(k 6 8 0x10d18b014645a83acf5f63ecb5868ed1464ed5249ad48ea1e20d16998ccdc15262ad61a2a5f6146b5122a90bb1766f24eae87ace3317)))))))
(br 94
(br 92
(br 73
(k 7 11 0x34c7992234e0287a5c7890554b1c5450f3ec43eaaa28889d488a34718ab4d52d70fb468f121a428fb8aa4448e0b0122e91c3c3ed52d73791b4550d1290e355a0a6248c5c378fa4c9fc3786f8ab5da61e30f262d727a94a2a912667d8fa42c052eef)
(k 6 10 0x11f4047ba2c698feb313711676bfd7ea322e11f9bc8c80bcc9bbb57e1da80c8d17639ee9b0215df0125a699fc6b88580a2646265013b4f647cf722a20b338084cc54fd8fa25e697))
(br 128
(br 84
(k 7 11 0x2fc6bc8c1ad1f7b94e34dae931de538b53ec8786f3edde8fa5c87a9d271b0fe5389b6b8d716abf798d70829bcfb778d30cafb6b94e7149c3416b2f16b3f0894b94e6f918977984bce3051de8f91f5565eb549b1c2fd1624cc77d8652354e4a486ce56aff)
(k 7 11 0x3ccff06f236fb7797e08d7d9a6872fdfea31ae6381c65afb77a941271b24631e5eef4b8bf1e6973dc9788f9df234bd26c74dad43bd463bd4a10b0553b04878923f9a6236937784924631d26ef5a8f71e69721c43b1d3608fafd8e6ba6c414de46c7f98f2d7d96aef528931ae8d89b0de5f9c58f2309cad47f46bfd4e89))
(br 134
(k 7 12 0x17e990d37f8a96391f2cc1a71538aa5ae0b53b936990c71a6d738aa45996a3c51538a45de9320a0de7126da62452e5f87fb4c975989322c9b9f482893699c5521e69b12e49aa424cff3b97e24d36915abdc1f6951de7da95824cc3bd2f171defb06f4dad5223bc5a8d737a6d32bb0956085fc8cff4c8c17e8610def12fc78b05360f737a1f053ec43e46f1388931113a9ae7d049995f6829c552a7)
(br 152
(k 7 10 0xe628f0f78bbcc73b443d321d552a71ae5f9de29c913980defd9192387a9cbf3bde2951de415ae24e1e34e2e21e77a4d178d8bf0b32ee2e49bbc59b5c43d262726f16aa98ba9ce60713f646a721444cde23b133f4ef498fd76ad58e89)
(br 158
(k 7 12 0x10f918a1c7dfea71ae34c7f4b97e45dde3ecd33bdfe2fcef78a44698b36b9de3ec87bc54ec1053bece245cd79083a8ca6f1de1bc576ba4c4b9a612f1724ddeb31ae54541585de3b57ea508fc8672246d7b0a9e6e2fc2457e69c4c2168253c3c25cd7549de272d769c5e5229c970f389afc7783da354e45d52fb6387d921698b0beddea50bf31df6a91437da9dfe89)
(k 6 13 0x1f61f691d45113063e87a9c29e1e2456a69bdc34ce6d724679891d44914463e46df6bf22a968fe7e876afc8aa9cd37dbfc5f887c8c3f9397ebfd4ef1))))))
(br 82
(br 98
(br 96
(k 7 11 0x19cd323269a1c45cff8c9a645c4ca2f1906f97a2f0504c8df2f8cb4d1ef711720295c14d322f0f47891a2f0534d0eef06f4d8f345869c5d0e1bc8fa5e8b1363bc5c459965220a87a6d023cc45e1e931a687069c5d234d90f499be1a4151943c44e0a8ca1f2f0819de6f99c8c4991b1747b5c3793d1dd174987ba1e4362e6f8287f87337a548b1fe8f87737a4df604653d479b646d71270f10e37c5da6a7)
(br 64
(k 7 10 0x20218e6f6b9de9707925d3225e2f0f1ee23dfe4750f45dde434f345daed308ba2d8e0809963ec70ca3cbbc4fc795dbfd0e21d174bbec0df017b88f4bcfb0b0a9e6f97c058e22c8b917879631f6874865ebb6b890cbc4592f2326690937a8c5ddf05)
(br 128
(k 5 8 0xa7b1d2618e7bc151e6f1057b9ae8b1ae63bec0717798f233793918e7d9c52697)
(br 56
(br 130
(k 5 8 0x53c3c47bdcd709729e9314fa8a3e267db1c3791d18e6bc867645463c865e23cc79188f4362eef)
(k 7 10 0xc70ca13d86b1cf215aef8da5c4b91e48d4e9081e5323bd0d8ba4cff1fe1e61a6fa0c3c8b8978688aa268f22f0d6b87f923869bc9945dded31ae8f899a47157792f4ee1e31ca711b454f2877f8a721ad709715a878d91b48e1aef14e45d1f1a633c551b43bfc4b9174551f46d0ec7a08ef31c29cd731e768b8bb35cc74399642fb))
(k 7 11 0x26e3ccd74788cb1cd79791748ddf0514e6bb4c7fa768290e0df1734dfa26ca710d6ba1e4be0a6f22ad34cd043ed0e43cd33ec9bc15177786523dae2ec27e875d916fb6386990f37906ef25cc70d337a2ed7548a735c29d7645b1c6b88b63c141ddde6ba0c6b94ed30de3b8828ca5d3321)))))
(br 128
(br 127
(br 67
(k 6 8 0x599e63218f193bd7f410c15f820d665f9c632ed088996327790244ad44e6aa9e912a183098c186aeb32bec727e46cadab8a0c7d5f63a46320c639afc49ab48fd1c4fe36a1b1ddefb)
(k 7 10 0x4291249ad47b83a865464c6fb608890c62ccae499dc409124a552f75aa3c2256a76863112770fb4495d460ae304c7573dd1ebf1f6112b5458a91668949b1c31c932b5220c1a1becbf3888b14c934a48ca1e0df5f9dacd1aa7))
(br 121
(k 5 7 0xd709723e0ac72fc54897102bf14b555528f7b8932244bdee9fa3d8eb5)
(br 67
(k 7 10 0x7d88ac6e333b48c16b238f90546444936b597b1c31d3f306464663e7db5c2672f828b330459d06320cb19204895abdc2327d92931ddb238f91f112b524630606ed232fb97afc5697e2b49186182b066618e1ae362149a912256a1c4ad0ad4be369128a4fec24fca2cbe3663a25f6ef)
(k 7 11 0xef04d95e8e3ed2ebf12e112b547bdc478ed5db5c50d6a81b1c5494e19c7d9da9729d7e778ed305ae12f2f23c5391e3b65ebf1f6ef638a3afc9729c26d0214e8f60b5c389124cd1e53b1cdf231199da522a48ca9e1e0caa929c415825aa3dee23329194246a9c65053791a8f6b8599bc56bec9da0a48912b577825e91aa4ef3a9192a652b506f38c158e93))))
(br 134
(br 83
(k 6 13 0x2fc177153c92e711f64b84993346cf717f3f43c4443ab4499fe379c6322322cad4bf7e8bf69a4449a2e136389be0a27b197d89b246875f8931ee6ba1c4653d37c5da6c1)
(br 93
(k 7 10 0x9b021d7e618c8bf4dc446b98e43cef4b9c47b9fe43dae1f69526d7e12f1777a046b8fb25a87a5ce20837bad5fa31d0f13f6b93f63c8c638713792f1707bc45574389dc458eff8c887cecff0de25b334bc5dde911de20cfb22e919bdae1de7ba644ca1d7ec1)
(k 7 10 0x12ead0b54792e6b84b9c58ea92323f4d30adabc65fe1198dacc4bab5de2b5ae2d58e9111f6bb0420a69a2c3bda7175988b0ef4ba655a43cd33cc418ff69a3c8790645d05464de45da69360826de6995f82335148bf4a393b8e92d79c443cd1e2c2959e68f2fd022641aea2fd489656af7)))
(br 140
(br 127
(br 96
(k 5 6 0x2351f1f1f608e9594a9c45d0e1f69553aec4386324cd34794ef7)
(br 72
(k 7 11 0x15a771f68731c6388dac6fb2d50f1f15a22432acc7dab50e2ccb563a4c47d1e10a8759832acd8eed10e0f28763aec10669a3d6a10635a1d7623c8b90687598995f89956bdc81953398a6598531ac298e71b37831ccab32b526a7)
(k 7 10 0x21e8926453932bb0997bc4408f59bdd522d43dcb2bf1555ac745f9ee53c3d1218e3f54e18d613f50e895d9841da835983398f1f132f712b4394641bb41dd12a75f8bf24c41933153dc5f8f2a7568f71668b8b318df6871617db1c59a9c2fc7943879538fb63a657671)))
(br 139
(k 7 11 0x87982f706f539debb1ae768b335cad244c153cdc4c8b32ecd77e8a71ae7792ebb1ae53a1e21ddeb34885dbbca735d83291ee4747bc3d12488a89fa8944418dee768853f512915a8a7019ce31d43d1af760a3c4c86b25c3ec6f3592e25e5f55488a76b84689e9234cdda9137897d551f4b9c443966469f61ad2f3f4de895d82ed2e912255ac7)
(br 145
(k 6 8 0x3048f183291da5d843ca63e47e6ebf10e23cad49bbc3065247b5c569ae2463e35dda2b4d71bd4e23e910ded7498a89c4a18796bcbc2fd0e3ecdf3f112388611f67143c7d76c7)
(br 151
(k 7 10 0x23cc735c63bb463aec4b8c16b8ad35cbb63834d1248ad482932c147bdc998bf35cc78f87108dacd22c735dda5d871166611da5d95a5aa443a93230b05ee871f61f677122870e22455a97778c10714bc7c14b32a450eb30895a9828f7b8949948f6b88f84399566912ec1c51a1c505378416a28a9da714bb5d8e93)
(k 7 10 0x9fb1cd73bc1fab0a368930859cdc6b976c70a756c6ce24a488b1c3b6c629cc7aac6d2260c7c46d666095a2371f15a60966a78783ed0e4bc7cbb77877a1e22d298f9948f6b8448e22ec915a8714bc7d8e93)))))
(br 86
(k 7 11 0x7fa9c6bc146b91b8791746cc78fa5c8f8ff1fefd53afc126972fd3225e2eef1765389ea9dfe29cd731c8d88fa1d8ebf22a5d96110ebb29cf247c2463c98d0ebb29d7eff9a83cc54455fe5f8f33d12e448973886548a4c7faeddefb)
(br 74
(k 7 9 0x29cfb1fed307fa9e1e3fdf6bb1a66b87db5d763ecd353b045391511f514bdda1117fa9c454e27ea22ed8f9154d4d37dafc2354e0df173fda6122873bca77d87fc8d0f117779fefb5d87fc7c979211437fa063eed10e485117fbed7e1f61f7177797ebb3dc5f837c3d1769a9d833d)
(k 6 8 0x205ae10f1f638a7878ef3fc3fd0ec77daec6b8ef8b88ba354e31c9abfc3fe2a8bbbdf63fc3bd0e35cdf1769acc8f8ff44dda47d4e31c639de698672ecc6ff0ef8aa0669a1df6bf)))))))
(br 76
(br 121
(k 7 11 0x11144d7e4aa0af718e0759b92af75fc3434d1e6b88f63b143dd7e2fca9061445ee9b8684ad028f08947a1ac762ad445481629a64b837b1462a3d0d6388fa34f734d7e222b534d0513147c40cadeebf4dae48fa2a0f2829fc86a5dee25c4b9fc315153fc358e3141d63e976b87f0ff0d4542a52e4350f1f1523fbdd7ead)
(br 92
(k 6 10 0x25e2f190b5499177d92f04d9856a9114f3de5e3162ebb8cb1c25cc722b3791afc2c28323d6a5f9157d8bf3c47b82abc58e831ee0c28363aec7b98e918cbfcd7)
(k 7 10 0x62aec62b5c465febf0f13ec7fafd2a1febf31c3fd76958c91f3fc9723ec734c2371d7fbec9fa3613f63aecd790c658aa710e21d7e7b8ff0ffaaa0d8e40d133dc8b8838cb1e6247c177178ca3c4747ba0cbb4788778bfc918fb47c8caed0e7fafd2a44c47c64989f64748baee32c701ddf7618e92f4ec5da1c18dee8f8cbfd8ab5)))
(br 90
(k 7 10 0x80a249148c889231723e22e7ecc51245c32a463223efd12e8bc6572f71fa555726285dae4891552ce2e4c4b3979118fa46321368ccbc62a32316471f80b1c8f91f4758a0fd44bc42cc8e918c88729e02ff)
(k 7 11 0x953144fd22d73048fa2e7f8ff35d2a1a6c560a9c8084a98aff7d91f2368fbfde21ee789fe4547ba158e4bcff23e46cc7979ff5532a4632b31462aa599fe837b92f23e8d3c58e12f7da8dae4bc80c7c115599173b8f935464c597b5c0e3158cbdc5d92262c5d2eb9)))))))))
(br 107
(br 136
(br 92
(br 138
(br 125
(k 6 8 0x13b45d3317f2312e33d562a491a66ab478c92accf24d5a48c33d17335bd3c3d90f22e8f498afcd44d14f3f98c8ba3d6e12e7b22c9aa4d9f2b)
(k 7 10 0x27ca716f0f1da87a5a970a348ddabf2a213e67d7d16c91e653897a4e2ed313e1c4458faa30a745ab55615aa928271236468786f0ce5195a8b64c7c4f89f4692223d5228c3ba3c4f92e43d234b5574f3e820e86978a38fd041574f93cb51621e69c9c3e91b2d16e6990327d1b235392d2acc934c5599269ade6701))
(br 154
(br 88
(k 6 9 0x34c47d2b99b2442c7586cb428c998f93395bc481836a9e1e53e161614194667cfe3e2dca4a46671925e08fafaacb74be662dd2fa38c94644bcb59efb)
(br 103
(k 7 12 0x55216829683ed0a48aac9f648204aabf13f4092b28bec869f72d1f6c90998fbc6ca4d0aa9687d255e22548989f959f5921272f0c649cadf751055a1e7d216828c895215e227e7d0f142a2d933d05519c9e8ee8b558ab264a913240d4345a7d7e1f70d968a92444c906c11564f9528b8c848916ab6484c9544c9169f29de275)
(k 7 12 0x9f9161dc9fa268b79aac4be671943c4f89f7987d0ce5190a8b558ab4cbc45b9194f9324653b3cc0e74197a1e43e9eab25a8ca65261223792d34d321e66f2fc8ccbd16ab15a22d7e96a329f3ac2c859e211a512656e08b4fe3e87cf434e7a4cd1f42e32569d556a712d4288f3a85697e8c9345697e8c9d5324654e4bc97d45f6bb)))
(br 162
(br 66
(k 7 11 0x4c50d5844b4f1869f74f1e2cf26219ef1869d4325233c6c2324d30de539966224ef186ac443cfb21e7daad1a504fb49cafcbd9233c771266796e235574f96c04879a642cb722ed396845a5c45aac96a46a74688b8c449648cf19ea778cf43dd0b558124eaab9e831adc34c0fed647bdc92ab80859aad4f45c4fcd399bc56319)
(br 74
(k 5 7 0x16117e78c3531045ade663262f3d21e1be5a99c0425eb733cca33d7efb)
(br 50
(k 7 10 0x14e4b93f34d2628c7145aa4518a728cab27d161ecb71fc8b1da58a8d262ac9333c80bcd2e7d0a998a024c45595301a08ab33c937da043a94f3dc5ba9e7a27cab76893464378ff135882b962ab30455adc5064e99bce028d)
(k 7 10 0x23c9915696992930ab80a628d08d80855cb4f1869042c5a623ca3648d3788c114e5594d1b3d156435a6879e228c99969dc2348b558ab5187d146ed11a85a2d3e435314cafc28c7b4f9522ad322667ba16993784fa3ca8a656319))))
(br 74
(k 7 13 0x15103053e6f99a2e5461a545db2309e91b7576c3c76bec2eccf868fd2ddda19f3311a27cab0cf1f7e96eed9ebc4809da2ed1a1ee1627ccf24c8b3b4992350b1164c9f676adeee4f47dc050a3ec67a170d09f2dd2260c04df2d)
(br 66
(br 178
(k 7 10 0x163334fe7ad33ec42d5669d0442e423dccf7eb248f92719ea0cce1a4fc34d3f53c8c33dfb1f9ebc448d17938b36989342d924350111e4f67ed342d5615701156a706f3ecc61be2eb12656e0c7271927d91755adca1c2d9f2d)
(k 6 9 0x959272de9eb12671923229c31aacb7a7c049392b19e5596f4f96885855d2666b18cc34558d31a697122ab998a311f78aad162ac2cd57192468ca1e43ccf96c2c55adc9f96e43d3f55b4d4f3d))
(k 6 9 0x121a0afcc926690b4cf10ab54a166992778c344ce1a958cfa1878a7cc921a80aac81a86cf9389322c9117e998584cac5a72d))))))
(br 134
(br 74
(k 7 10 0x29c998ad2ee2e85932ab0bb3dd0b4cafc23ea7a4c4caeca755885d3d7f2309945d8224659a7cab09a48e7ab7538a72468fa642d96e55c5d762fc8baec99add9ef11335b887137172ac1fe9eb75d84fe46bd2ac53e460de3fd3e66b7808934ac5ba7f130710ca3c917475bccd9efb)
(br 82
(br 83
(k 7 11 0xad47c42c7155cb453ce25b9365689b18e714bc8c9f9364cd6efb27e9992324d2e1c49188f998538f9669155826b0421e7e5993eb141c6409b91a1d8210f335b821cca79568ab2dc2ae6691b1c8facce2f10914f56e1bd1721c22e2e4fd17439658216645cb337d7d3f07e5ba7d62d3)
(k 7 12 0x1571715a4dc8c919f6b125a789f61e69b23da611eb1a49343ec2dd7685d041fcb75d8b758bc55a28299c2c69bdc2675f699f6b132c4c7b9193ed76588305170b116f72c4ca832468c9e21666f85855cb519266d37b8ab0a7c8d17789f67f24645e3210655a6455c5de31f1192c6a8bc63e3ed23464f14b69e6f5d88bb4c4ce5afb589c448e8222d339680ca9b9fc8c5bcb5f701))
(br 154
(k 7 12 0x33d4ef134c3dc7bb4d665f94e1a6a75b91f232f72ec4ba9c858e24c54e7555a44559a67da322acfb38aa40fb67c4d7e2827524556ad1065597e1f6b7126679762330b42aac8590679a26bf268568ad5daac44d9e44e16bf3aa649f90ba2820c714c8cf53a5c388eaab14ed327e1d48567bee5a11e1ed06539a67519e69a7e938c119ca38f9f5e2b1)
(br 162
(br 66
(k 6 10 0xbd1e2cf538f12024594ed34fb0429d562330b418fa9904fa9da6267011c65a1f4b32dc29c7d99b4de22667108f34e6685a0c0d73f1672745e66157337b94f85a9e32b1)
(k 7 11 0x5f946216ab33ce2a910b5597642d7e99093d3d2e6989722e9fb4d3649cd322e93a6de2216994cc559a71709f1e469cfc7e20c7b2691ea78cac427cb71e622d6f0b16e55c048c97e44c5bccdf6cf5482f49353c8c8593629c8b9f5a611e67a9ea74bcb423e661c62e1a71729f2316e0e243a0d1f3342d4f191235389f3ccb723e6614f1914e9b8bbc56265))
(br 66
(k 7 11 0x14e4fb04990a7559325e9d4558ab29e461828b09f60a9da62ddf70111934d173ec48e165b84f90e798c89f13f3f69a9cca14e7929f2d3ec9c8f29fb4c8fa671938ac4588b196829cf3334fc15afd42e67411322656e2cd3f9389f266172d558679624c86096253d7e66b77d8a70a79683287956b12a799adc99bf433e5a29cb133e93277883ea7c4ad4eb70a74fb044ce7a04fa1d4e6525a7d9fac5a765)
(k 7 10 0x29c9f0fb678f13f50b26d568117e146479947d55a4450465518bf3ed5aa9097216ab568ad5d895a26cf14796c2d7e9927e4cd273c9f64cd3f6981367e9b34ca4c9de210615a9f2d9fc3ccb65993e9b13e9fb4e5ab1))))))
(br 128
(br 99
(k 7 12 0x26c5997a4f8a0a323b46f29e5a850e31555a44195da539274f42f46393d3c428e2ab9686523d9207976838aad4e858c8a723df6b12466497e0f764c544f8c9799951ea9136539334f5458c88f3ce5a26ca7558ed5f849cbc47c9c26d0a1bc9747ccc32a2d9214f4fd3647c8df6a5)
(br 85
(br 74
(k 6 10 0x3b450e1e93891adc5e9c69e16e93a1765a9cb4a912d459f6c929e329365488b47c6f4cccf64a5c2fc93c3dda0ce3caddf681)
(k 7 13 0x4091649aa44bd333e847a7d4e42cd343ddab1162548a92c68a750e229c9ebb5223b52d25b0b0ca38c64d3589274fd411672d0a71f5a6b1b2849e1e09f85bb4a71f65a0caa724e7d698a71f632b1a2a14549165182688f328faa90ca910fa7d94e8d1f84d9d48d1c44d1f47d9952e1c44d1f47d9335b8fb58995031516e2148b648a997623cc333176fb3b4a71f8a74b851afc4d91a268ca612ed02a5))
(br 71
(br 162
(k 6 10 0x3dcf352afc3ed4ab721e25e8b7d8af9e66569869865a9adcf30fb3292acf5faa44ce32468fb4ccd6c10bf52893b3d5221e7d93e85089b3cf332aa44ccd6955bb2464893a9d338c849ea6a1bb61eb1)
(k 7 9 0x53adcb1162c90a73ecd35b826d6e8564d945ba5460a5a304b7328b73051a3cd2e48d2d25d9223a96beced5fa940fea55f845a956e294b7648a0a947993e67994950a0c8c69cce2a4aadd5227aa521e7dc556361))
(k 7 9 0x3ea66b726697b0417ef398864ade663250f19efb97aa443cd37687521e699954e53d334bcfab11621f6955b876c3c4756efb1dabf528650de97a943e8a949ddb0f16e09b2169f32bb562d317629f331172f5bbee8a81))))
(br 140
(br 162
(br 50
(k 7 11 0x2dc3dd4ac919e0b61fa954ec116e8588f22cb73059ea924623c919ee7119e25c8f27ebf139988f26671059d7e7a24c9f23e67138b823d3f2721e919534ed238bcf448ce243a9e2accf27659a7e4e2dc55a3e2f3329f0b10e0fc6f27c4f9ec8f55bdd4eb1)
(k 7 11 0x2acea990eaa90c79194f29e6685891b1c18e4bd4532ab7ba9453e1631c63956a77b8ab2dc558f27ba3c6395647a9cd399ac426467956a93a91342c47bdc4f8a326c9f399560fd1e7509945ce627d1e1bc34cf73791e632cc34cae9f55a15627d))
(br 82
(br 99
(k 6 9 0x9dac4f6a70995d891538fb29d62ad12f4ee3e7b8ab4bc53c7d0b156f79a853ccd0b266f79692f12f239ee3dc47ccc53cfe475d143239337bcb5da71)
(k 7 12 0x13d13e2a49f99ac40a9a8c8d7e27f2327d62ed05fbb6462fca7a9bdc3dd1e4194e25abb14e8e9fb1f21e96c2c499762cd4f510de545322cd4ef70f77eaa2287274fc5b91f33aea5aed38848a4c4caecf726a45a9d5aab0e247408f2b62e9f53cb535998a715138bf5358f89f2dcb30ee5b97e599c5daf1))
(br 154
(k 7 11 0x216b71e2cf13242aac5b9561767baad32549344fd3329f0b3dd56750cf7b90b25a9fccc99bdd5629eab4bd1f42c55bdd8eb10b19999e33dee0eb0b07548a9ccf1a629d139fa5ab10634fec64fea61628523e6657d3f89bdd5633c8194929e1e29c479993f8fac5e27d2667b8c912eb16387b9d40c4ea991333ded2b12264fcf753a4556ad)
(k 5 7 0x4d3b42cd561e4a763ac45387da0c4ee3aa68f12446393e799ea9d6265))))
(br 86
(br 120
(k 5 7 0x14914abb14e1e5f689ac429ea20eaa5117a489f2ad4f657ec7c44df626cfd2dd4e1565ba9d2b3d)
(br 85
(k 7 10 0x26442d161d53210a328eb2d53d94a0a1f3522a7e8b10ea8a9c4fa24c49b251650d230eb414c83c93e45d049ea2b2353c7c25c8f22e660b753cf64627e67bf47e9d422ca79ea94a8897a4ca745a7f35a0c4c1131c59296cd5620911e67ab721e44c951c65f355d864cf44fd37650ce368b120491318e2b0cd59e254a726691d862afb)
(k 6 10 0x795b976fb1767bafc16eb11655b9e5f64b8f75f8fb3dd920b73cc3cbf0a89947958a2afb162c9b0a3c9687b976995f91523e89a2d921173fac5f6c7)))
(br 74
(br 152
(k 7 11 0x16654b245b833e2eb78797e0f267addf68127a679da1e48d5d8cf3b57e8f28a7b88b6787bccc8ba673d14e9983cd3e167bd164653c67c5c3c966a7878cf22ca7153b29842dd9e5d9ee85a665a2ec3890f4fd335bc3ad1592cf7d8fb2ca0cb2742c1be2e85a66b716e9b48cb5daab)
(br 158
(k 7 11 0x3047db243b5765f96e3b4b787860a941e57667addf6810bb2de462de1e3b57e648a72a422691c5c863191749addf68f19e14f17918c91928528e3e0b76783badd768106767b25f6ab0325f6ab25e99add9e08799e9b5bbed76146bb0ab33acc89addda2cc48cf2b716e67b054ef1)
(k 7 9 0x2f4bf23eab0ed3c8769e63f0f1765b8cf2ed5626c5151540adc38aacf2fb0b74791f15167bed56c902056ebb33df62663054f1f19e16e55cbd76fb9a85dcac2fd9e5586152853dd4eb1f7e92b23e2ccbf95dd45b893a8c7b40d95daf1)))
(k 0 0 0x0)))))))
(br 121
(br 139
(br 105
(k 7 10 0xb12f45249d6097a950589fd26c52e44296226e655e81332949adc2ae16bd4a8bd28a935c81bd569362cc4629621fc4f93a52a2412ab72953ac11464fac65a14638aacb9ac4609726f0955b89b589fc304b1a48c14aa7d26505312821264dd04e31513f0b07f4d93e1f4b949ac57b0d)
(br 100
(k 6 10 0x8f1bd2b312060fead15b3196ac404d9575f5ed14599572d98c2c27485aae7a13a55cf54a0ad4d9faf12e42e4ad49962abaac7c534bd5c856aac7eae63f15)
(br 120
(k 7 9 0xad254b912d5bc342de632907f9697226c42ade1ab109ca95662955a4685894a8eab49c98258c353614944accad126b97ec7c1023ca6cab988b71398faadfa06f3badc99aac958ad9b8bfd451e2ae7e931465053955c7e1ac5)
(k 7 11 0x9bac495162274c75e92b310a38fb149ea2ab918a9e88f56848a833f8682b67e6529f2329e9fd0662505152c43c824cf281a0b169212658c3485cc57a42c11eb74989f859630d9692d12a568fd242a8d5433c5572932628695a9d0674b5262b433a6e46b1042a6cad278204ce4e4e256d44ca0bf3f262a893ca8c56462e6b91dca913986a2a81a0b163eab))))
(br 76
(br 134
(k 7 12 0x13347c56cb44d96e26c3b8deb794847a4c7709391a0c6f629ee4a52d85c142156267825e6ab98fbc448d0a42e5a2822fcfc31e474f498f1217412c42048b1de82c58faac1467b5052b62a1642e5a08af71ee62cac96c2cee3dd0b5e8c54d52d2a28114a910831dd2a1dd8ac11367e8319354f9abc44da163066a18c7762d063ebf)
(k 7 13 0x788cf3157f3117234cbf6285cca4f7246c598c142f5a626f032f57e1729340d212065ec9e0a12a25cab56c9e5b0b1720a327e6ab97888115af127428e6ab909b262a394b157e18b410b9aa83baacb9a09fabf4b6171f20a5b97a5f85eafd2a11a850b742d5678a4cbd0f198bf42ad260eebf8fcd424e521bc9f2fe17055c89312e5f935505571f56837c14505168faac55afd8b13))
(br 153
(br 134
(k 7 11 0x9f15a58cb43f8de4f95a11f7ea7d7224c47cc29b315625bbc44b6be030a6d0a26ce256c8e7e037b150a1bce323a781dc4f78a82c52b43b935459c63eab0378834fb054a0de8510ab9558930853ea7d62126529fc6f24622c7d184ba255829f5e85291e8b06b4acfb3f2aea49235e8912c43eb047196d3d6ed3)
(k 7 9 0x11f09d5c8ad8e858a6c4d5729f8fbc4988b90f12755a9b8fb242b45cb3c6f6493b2f5a696c2c2e5920815ba54c52e5a62e43151622d5aab8fc545897a40d6e21c8aa753e2c4274c796af52e4851f17a2a58e22d6f15648b92f4b125a8ea2ab71624b56e4557a9f6994913f5b90a53ce32d08b1927738c7d5701))
(br 69
(br 160
(br 143
(k 6 10 0x5ca2686bc480815e6b373c55a2149d26aa32b572c9202214fa22b0117b0d388498eea322a710f79ea1a80a16855c886a2a7142d5a0771bce2a910d3890ab90e242a0422a5f40ab58aab)
(k 7 11 0x82ae42b481ae4c59388529f453142f69f05156414c55bca6030b07117b619393b50e5f152529682e59e9718ad33c6570d049d930125e4fc2c55bdd0a080a2ac92acc5abcbc55cfd2616e9f1524eb24859ee49aad7b13))
(br 167
(k 6 11 0x34c9bb242f66e5cc1464852a14d32ae7a24c9caf60b010b94060a69ca427739828f11eed395c34569722e5922e5a6256d38684b60b271924b5572f80c54202ab64859cd44f87155c35e31f)
(k 7 11 0x648ad9bc2c26e6e0bda1c164e20b27153378e8c90c99ec9c54a533785c0433e6f0d0f75e9260932f64f013160a18a9378c4c468b90b93390a5356138b14ca20491568c196852ab49aae426a86b054a55b15e213785ab4b9405931f)))
(br 62
(br 167
(k 7 10 0x828712057e6984eafcd35cc54a28bd15739829059484ea4d2d91824d624b5572f1a72709f2ad7a27527238ac0427445506b95f859ae59213f357893516264c043895b1555c7c5f95649867867add7abf16e49b4c67bc6560fe4eadcab0d342ac43f89f2ae0227d62bd202a8956455a6939189f13f91a5a214ada0aac2153e55bc63f0d)
(k 7 14 0x4140cf27d0678ae4559e2ad18ec549856b3c55b1515a48678558a9eeb95ec4c4b53d93a460ab42cf44997a2ac93a7ee7058982f6c327172558ab5ecbe2b01252898f712e5f9e2cf9593f91c344355a3244da16ab4285c983210bd27d7e788a955c36aa09f5f8a9559830d040b3d7e2269d6493f1d49d55ab49f84fafcc92ad5a60ae66a089a7e1abf056a7d7eb90e21c5722055aab8a9153c43baad8b1f))
(br 98
(k 3 4 0x11f4087747d52ab)
(br 92
(k 6 10 0x9d42c064e90c2d0d12f27d266784fa4c8299ebd4e8bf27cafaadef13093d5e022340c3135ea76c249d2f4069a2f549434e31510a8689d10b4fb066a2cc2cd2e559c62b1f)
(k 7 10 0x8589acc5490b5b84ea5b0b25b1f59cc494a5a274a92f62611238c56461829f1825eacc2cce2ab8fc34275121dc9f22a91a4e9b5b8c90e221442c15129d59824cca9125a8f92d47ce29d558750ca93a274528e1c69e4ee5e08d5f9929d2ae3e1a65d2c27193c555301))))))))
(br 126
(br 143
(br 120
(br 85
(k 6 10 0xaea670d27a8ccbc2b523170ad25532254ad8baec3e93345d2a26433a549ea1572cf14a3e92a5cbb414b193892a2157227299c5d5aa71729994e7681e55a532266728e2ec5)
(br 103
(k 5 7 0x13560ae425532244ed2657e25582a3046a2d0a2e58a25582a7)
(k 7 12 0x44a953b1922ccc128cad176598ca568524c6bb29228ea2b344c642263196d76033ce5126f599470d0875d93651b154b170c1539320ad2a2898ca965e0534654b33232993b67618ab911d1d55ac927254429ea289196320ee892540a679a8accc1868609125b568c11dca362a962e930a7568a760856982a73b6ae2b4ed15a93978b92645c97e8b305469f)))
(br 100
(k 7 9 0xb309359c6427693458a32a260a4e2ead1662963213e8b08b90c5d5ac714a33ced3dd221d4cf12690c5c2a27149a2d5aab15110a9114614693126ab42c86aa42cad27c76aaca39a8ab156672b44991276a8e2ab9)
(br 140
(k 7 12 0x314598a9638a70915999ca3454c55ca4c314652a260c34c74981952260ca449b1e5e3062ea518214ac18689963860ced173b5155ca7c24d7211a19d26b98a8ad26ea92e58acf18a24c90bb4e2126459c4499da7d11538a34855c885294041cded75729e6290b15321d4850c6455164bd1759a4c429155cbb40a759d44e256a9522ab)
(k 7 12 0x5fce251a4499a8c3426c8519d66951518a915b08539da6728e7ab912122641a04ce51851aa44084099ca345ae4ca26536c5116116934c859a4d221168ba4ccf0678b916c540ab442c5ca7c8687119d72cf2aa1c58aab45863a1a5ca7c5c89ab061acf18e3061a555355cc2c434914c6d6ab4c8ab099132ab62c84518a32ad32147555ccc5dabf))))
(br 129
(br 140
(k 7 12 0x1c449cdc6f20c3798ea717263b249b8c529cf229d1a03dd4512f123cb629c19d12bb1e227b4f53b14de64c5c1bc60a0c4f54a37c5d4e8aa7c1e31722f3d13f468b59954a82ca54e0de895d9338a8294a73c899a7e22e6f1744bc44cafd8ab71325483069641a4c4697eb70c5549bd1e122a3264a90ca6098aa7948a32dc62a9de214e5d27e3d916b71069332572cf)
(k 7 10 0xc517262cac5d98a53c5ca7e1628cad094af51227e835ca9d9f31044932c55b89f26eb726e998592714193c4d9ebf0cf22e29f2b4dd17155cb2416e5fb3d1613f5b85b94e9567cc63a8b8a3a7c9fadc1bd6ebb03d9262fd17215bb1626f1))
(br 94
(k 7 11 0x183172fc5f95713067853b3c82adce663a262634c3298e13e656984dd4e651ce0a8985cc469a16828d3324950abb09c482aaa17f2b4dea2918a816e8bb24d32feab13908095aaafddb1308b12aaabb57e16e8b8288b265a70b98ae41c68242c44d13411136793185a657e3dca7c2c498535290bb5893216895bccc50512858489832916f3349c5da70d)
(br 73
(br 140
(br 157
(k 7 10 0x3054e304c52cc62cf43791663c56822ccacaaeb0a2c27d0637b06662ec52b1c909e2c52e5db2714a62ae62ac4fbc4b9a3eaa2ec569565cb3c538ab5cb16a22b462ae469a9c649a6ef9e8cf18e8f18e5c9addb17)
(br 171
(k 7 10 0x214226ab479df5304fd2c6f22c18aa937b064ecf1e23c4b9608a91dc9f2cc3b93eb97b8bb2e4ab15645572b3378c53b45696655972f74282a49938972f71e276d4c20e82768834cd8c45452952c5a0c4d8f2f)
(k 7 10 0x26693d4c8991531462d4e4ecf1125c8a5047a9667513892920ab919eab48862b4d8215a751da850f233d12c518a3bc6f44a95e3171e24289112329073226ab48d460a3c4ad2a2769c54a2243e9323cb058b2f)))
(br 137
(k 7 10 0xc708b55d7361161409222e6433d1518b916ad13f868a94f58a4bc318eecf19e62cfd5b4109f99eab56851d4f314557211740d2c6f31d8b0516e33c9b88b55ccd17568632ac4fb3d170cf9abb572c91498b82556eef15a6096e9fa3837cbc1be93175d86f4bc1be931711653adc4f65eab6295345c5ccbddaf1)
(k 7 11 0x2b462a63270b762a3b2b0b929c5cb24d395c543b65e4fc2c2e5923141e46096d1e2e4ad978ad2e53f497884aadcc525eb9698c52e45cb2414a56b166e1e45b1be92f134ddf1724e0814799f51062dccad9fd062e0b7a793f0b0915b97227c38a95831769851d4e33e67270cfa4a5615b491566794c1bd828f0a76283cb1465216cab799c5de30d)))
(br 66
(br 157
(k 5 7 0x42c324d395a7b171418b862c5da633de30d14e4f94a648a52ecc5998a52addb19)
(br 171
(k 6 11 0x10d1da2949f18a2833797aadef190a74f8f12ec53b1427a89464c578bb423c8cbc5dad35b84f96f3d2ec3c56e50502c508b4cd311929fafbdc98a32ed55c4c4be270b)
(k 7 11 0x3dc14ecf78c343c5da0e248aadef1913e4140c6ed789e4c90f176b4d6e27f3d2ec40b14464c59fbb4afbdd56102795050515ac967c4c3b59213d67a446788162d055627eab14e378b64cd56c50ab86b3ced788559723c56f333b412f99bc48155b15a717)))
(br 59
(k 7 11 0x45c6297245ced788ad2e5922e5a72b0d325eab85cc47b8718b9a6156c533de30d0a55d99e2adda2ac9f4189f33cc9156ed5c8bb77c6454e3215a5995719979194565618a2dcaba98ab4cced9dc664e1da9f14d265dab70bf7b92f5daac4153e2fcc9568a0cbd56cf8981db4b5b84aadc5da94b60895da94b337bc4569155cb245193e3b56ed323227f0d628815d8789030d12b1367aae2f49)
(k 6 10 0x1a7171724f9e22e5922e5a72b28214ec127cab698cf78c3417627cc567d0427ca541946a70ab45ccc314b967bb64e1573319e52956648b976a8c53b4e2f19)))))))
(br 96
(br 134
(br 171
(br 103
(k 6 10 0xb11544cb153524c28ca741c3c42d2b53c149588328c938f89328e4e1ccbb99bc44ca5693a3ebf2562de6626f1d4ac37c6526fb)
(br 91
(k 7 12 0xd343e5234e669d2ec99b144ccfb4a86b2474742d334e8d3194a51a69992b9196d4e1054ea3c991f6955d832a9c7d3ed632d132538a7828b13143993d21d66a77885898df621699a74b11234ad0e82a9da6851f63ec0de9599b4d3a5d905116fb53af412382a3c8089962c3cf21627d25694a0aa73eda693)
(k 7 11 0x10f23e518215066f5d871314d35388f28c1bd0aa7588a75ec8c2948ca650634cbd598851dea511320ddf0534d4f0b0c651c53c3c8f3c84ca331f2470f0c68f41858a9da60e25c98c529dca71e287accde93032ac5e223da648d3337869a750b458f109d3ba328313abf4c885152651def122691c1429439a14b24a93b0e72332b4d4e9f)))
(br 94
(k 6 8 0x33c3ca4c94adc21653a0cb226c24cde41a9ce227c9b0f242906a732c145ad364f9174990124d6ed3)
(br 143
(k 5 9 0x20c9328ed6cf0a34385898b3b0a362c5d264f8a718ab128d9ef12164f8c52559ebf)
(k 7 10 0x1f6b70a77db3c4f8a3aa6795b8f167c9c5898a0c5499e5f62c449a66c5788b1315a7170835d94e518a72cd6228cf12fc1954ed34f853a0ca36786f20c1dd0614ec53cc3c67bec3ba56d31274ad8af149cec8ba16414539949910580a14519663c4fb4986b69a556e2028529e14e6f8b9f695678d34144f9944991e5993e8558878a4cd320234d6f0f28efb0e29ea52a889ea9da7171a65fc2d4b2d))))
(br 140
(br 171
(br 73
(k 7 11 0x166710b39a9f417e6a82ab423467974eec50e22dccf3e89f33d5a2dc7db3d8a730a5998a7678b333cfa568a699efb19ea762bc44c82d9c437b154a568ad0f2c5549351bcee1a62dadc56b3cc62b53e8f18a2650a2348582820d4e458de7511b054f837d144e952c510687cd437c159eb9)
(br 66
(k 6 9 0xb312342d4aa7085d3499a1d054e9321ec8b1ccb310142e9a4cb4c93a170553adc479e222c99916652b53a08e8314d414cad33c54e9f)
(k 7 13 0xa74cc99b3c5393f0b14e59a46438b9106a54d53e3153567c7c29d3e5b865678999e32314e9f053ca53f3d5290b0decf11e45add8a11f5f97653c8c29d729f266b708327d3a07541a7d730b0ad3169223ce23150620d4e116bf11e4593e8d13e835cb3e6a2dcbb1762dc9f53ca429e52cf14e4fc2e0b030a59789d984994f93340499b14bb5b8830debb2b4a9206399524cadc4ca7d9e77)))
(br 151
(k 7 10 0x135314a518a29576808c929535999ee850fa5c8d362885294c5ae95a932aa5298a5694f12642a669f9e8a532480a169f0774e9724793e9382cec908b93c6671f09f5885d2dd9e2b49f13e56a4cea1730b9a899a162eddeb727d0a3ec418e35d2668084fa0e165dbbc78ab54b2d)
(br 161
(k 7 11 0x15acf13e10e91c056e8519e404a7c2c4064e9f42cec2ec2a7014f50aa75b99e43e172d0b38592342d0e4a4b94f827d727767c7c4f82654f6b2a6afd75055b81be3e878829be9e9d0de1626f5996e539ccb91055ca7e1613e5495a6504fae4aa56cd422c995b94620c4793a6f53b1494c159f03)
(br 91
(k 6 8 0x93b1442d0a4ad1742c809dc8532cb442d014290129c4ad3f53d54ca2753782937174538a79b9cd8b03)
(k 7 11 0x13626d3223e7353c2c4298a40c85b589b2d6b3103216d647a9cdf1714e1543b9d57229d5a11e1a73bb5a9c479bcca9f22654d133b837995051595194ec513220e9e1bca7a0d4f3581b3c2753e47e2e089a3d5a7740d9ec91e24788f9ce1614e5991e85414539e247b162e64845ceab94f84c9543e88fd55355c95a754145397254b159e93)))))
(br 128
(br 125
(k 7 12 0x15349810b4d3197b535b99f2d04996ea48b75ecf65f130429268f136a7cb60b2325a5e90506382a94c913653af6460c526e0b2f4990329b2d10b0513abd5b80e74332a9c9b0a9479729367c842f65e1434dcdd9e26c7f1363bcbcbf4e83d8c72309b18c7797a4c214c682adc5489b9bb3d1f1d)
(br 83
(k 7 9 0x24685994a5252bd2d6cf0b7358b7779e44292d23a91a153e10f96a3a855b89f49b4c4288f2e5262757a16f0f09394c2c90a5b23a788513e932f53613e50d0f13f232dcb42dc9f93a4685106428834eaf4cb05)
(k 7 11 0x2168f994c52168fb3cb710a62842ade264b616d32168fb242f4855b9434f9264a61689c1481890a52d30b9274a5908bd24e5305858938f85e8c558a6c919a613ad324e1eb73ed3c4da7a26e3a05ba3e3a42c4fc4e7b5705ba553abd13b13e44d6ebd9e9959226c930771953a47a7c44c47c750a4b5130614fa471d4aadda733)))
(br 98
(br 130
(k 5 8 0xa73ec29cf72b1f6772c44e9722048b9ba2643d390a787d5d2f33e569325229e56485f703)
(k 7 12 0xa48b712aa49721b54e9387cad132772112647c938587d14a6796e2a4959b526a78782dccf78a9e0612681c3cd38b89333c47d03a1a942fe06b790cf45f824d4ecf7889b3bcd314141916bf858b716e47d9f410b7778bb26c9319ea38fa6477893698932dccf78a9e1e234d3206bf89cd429d1787848e06995f9a617e40d36498a4a6e9b2648d5ba042356e1448d67a75f71d))
(br 92
(k 7 10 0x2651722613545c7e16bf2264d63ef12169592989c1487a0a6989ec5c8b8bf8993587a0b294e8854154e4b51385adc44d1f5f8fb2fe4212f778ef2ddf71742c4ac3e5a24c47e0647d0389afc4c94f0f9a8ad27c22e064290649a9e0acf)
(br 86
(k 7 11 0xcf2c30517614e7b24d620f6a71028f26c9367bec4f88fa273511efb67afc7ba1628d9e3ed263dc89a2ecf478fb42d1744c8e867c3d139ad248e91f3bd139a8fb82d853a45c7b42c47d3651b3c8fa1e5362685a0a8b9133eca8c5d9e939bb240a54dc7cef12fa89df558b91716254526fb1435854a1369e96d3ea78ea0af1)
(br 158
(k 7 10 0x16f0f23f0b0b7788932dccf898214bd77b24d385ccc10ab724da6226b733de2a717a25f1343d260818798c1bd3abd5b8a6a5e9cc3ca4a071367bec5e9265b8a733c90addf616e9313abd699921f66489369d251f16628df669cb65e2f4bb192cf23e47cd35297aa70fb34cc93991e40a4e7317)
(k 6 9 0x3266b2333d1d0b733d4e26a9348ccf8f9f70f05bb3df61475296f2d7884dc7ccf6492969c5c45cfb8e8d32fc67b266b13))))))))
(br 91
(br 151
(br 94
(br 128
(k 7 11 0x21e9d10f44d3afb2ac1931343e7a13a44bee3a154ef96a54224ca2757e55a94458a9398bf948a9254855c9575508932445afd3a17f611164ea666f5c9571517e4dc9d4481253a6f2157248e9e2e4ab24249a4689a75f705)
(k 7 12 0xfb4dc4294a584854ec4c649f6ef09b9f713a39de9513d4e86989d27c9389a1e3b48b85d14ca4dc459332922e7d9164ca760a133292ac8b9f68791342d929d3b52b31266769266786497eed1a72989849b3ced87896bbc22e8b318589924c4493a22d330b11649b3e0a52c6f4f449889afcd34151634d054ed862ab9))
(br 150
(k 7 11 0x216c91495cc1415b498bbc419e89113179e95a19f1719f0f5cbec5c93342e6a26e892a20eef199a16715293d1565cccd0b428296a2bb33d0b1e22157333267155690b4cc67a66f12a6274b93c666fb77c6433d923b57e7d90f21e7dcdd2912a8a90ab92a9233244793a5cbedde2e54f28691bee0b01)
(br 164
(br 66
(k 7 12 0x3ec80c3c80b2499c6487c1482bc4132648f2fb27aab8982ae26cf2470182876c9c275923c90155cce321f73d1f7011e2ed87dd487a460ed89c3c4ca67233c88cb144f626cf405573f04ca2e82a24829f56213226513131e31711247c65dad3)
(k 7 11 0x202fb1013b444aed4a62a0b190ed33d9252de2558a37dc5c0f264a2476a75f620b0112a52932ed33d7e27557130fb5d99e1e58a1e5da1db139f8bb2cc7890182992a3132769cd3b0f055c4d0f9a878c5d131017d8f176c3d2a45c8cbec4e9324ad630f1724c91744d02ab628a8c5d2319255c4c62d752922694a030f34e0a93))
(k 7 12 0x3ed311055c8f319232d309ec3df6988714dcef2664cac22b456aad052668298ae4f18ccd4829a648d1934e66314d34c8f134c3189d59c3dda18c9ea3335315057dac491a161f73d1327dcc61e282ad18b1d1e33d04ebed7622c99628d30994498af176cc62623ac913a18e26fb27a7d9db0f04e9be2644d2313a897d923a7c16023ec82c04a6932ed1de80aed0b13a2ae265689977cce3285))))
(br 166
(br 129
(br 98
(k 6 11 0x4ec14bf26e405362fcbb136794ebec4c429d6b989e61e1e46f0f337829211363ca05f628c40a2d7e9906722e539e61e0f337828817dac44e95a4c519538bf1f68ba6cad408fb0f29fa9d62f1)
(br 128
(k 5 7 0x54d148acdc4d8fa1e54f0f1199b9134851599b240fe85cdd16bf13a2269da384dc566efb)
(k 7 12 0x276164de2a2151522a4dc4fa3d6242d3b053e91520a8aa444999ea909bc15223ec8b389e29d1294f6269b9f6b11225485d1e27327d62a732c645f8cf2fc8bc3e625452119e204793253b317da545f9357d8588b13cbecbf4789929c96a2b0f1133e916c910b45afc21c7733d764788f89bed3a29c3cc2c9aa0ab12261fca73c91747c566e2263ed624f4b153a145dc15e2ad)))
(br 94
(k 7 13 0x9d9087911376b26622744e89d2ed573148a5433c2549198bb5927d9a629ccf13a4a922ed4a42fd9e9ec86264f4ed12329878ab08b89afc22c9998b4e16484aa88b24c8db09c43ee8e918aae42444e973338a84aca6164ccfb172d313abf0bf8acdd3f8984ea7f2115fa9cb5374a61f01)
(br 150
(k 7 13 0x4dd622c5e23c487a2eb145692ad1da949058b8b18a8b1122788773790a2568558c5c58c3d0baaae49388512abb095a8b3c0a285568712452a9d04cd22851dd2aed0855cac62e594b1878ab254195263b90ab985cc432aa2948572661624424cca3ed5ab18ac649b8318ef6b10a4ad4c26c953189b59d7e1e26e574ce1701)
(br 73
(br 164
(k 7 11 0xfb4649392b4cc3bcf269cdc998d395ae5f7151f64fd373ed9249d3f55c4c2049d7d89d3b482ac5156489fa3c4a88a9c4814d94142b3d561029527e8aae5a6315e3170c99593fb59734ac3c64f5b253638b9352649aa449aa042ab244ab4c4052a3c429a04b11632b629e6a70f)
(br 178
(k 7 11 0x43d9240913324d33ec4cc3e62951165890f2671322a13a8f89bed922042090f4fec31319e2761f315587da63172c2988539f6859ec4de2ad26e204b10954c94f3187877a263ca05f644c0ef0f3ccc48ba1e43df608e8589a055614f0f263171622628156c4de2c50ed649f633d5613d42aacd38ba1649c7da572182895a66fb8aae406555cfe263161f01)
(k 7 9 0x58b150104eccdf7150fb9589f2c48593c644f9372ae7e2c458beddf131194f91977c2c3c9f67689e8c58cbc429e53319a885b1429de33d0f18cbb501428b907123cf2c52b4369f42626d2cd4e7d8319671976995630f)))
(br 66
(k 7 11 0x4c6570f18a9ea6280c745898a9ea0214e671762ac73539e45398a8b1da588b943d4ed30c532a6ea98ad78a7663130fb58893a9de229c62c4c53cdc9389935bc5da8093785c644fccf1e29b88f7d9e44664e6f2be404ed9fb4c67a7eab8986f0799cbec7692b58b242058a76a6626693cc59eab13a2e56276b4cf18b895a743c9e2c5079589e33d119589e2ed4061f49)
(k 6 8 0x24f131db0f10f4ea03050d33ee268b91710169d3c80ce61e950ad255024a522204915cc54809171173cbec54cf30f0b995c15022a70f45de2c5))))))
(br 156
(br 94
(k 7 10 0x1122ac296528948cf4539177690b29ced1a685414e622eed55cc416685c14bf34d120cf44c14ab112d3389152ac26616bf34c1f48985c15230d1a60e72311a69c3ebe08b67c151507d82ca45f9a70d12a3e87da79365faad2229491c555301)
(br 150
(br 128
(k 6 11 0x4a4918b387d7c91a3c0a521557532bf0593a462536b48c2ad0a529df530ef4a87d3b4c659d7e1e2b72751ca3a6e5785a442cd4e769f6b1)
(k 7 12 0x244f108aa168bcdd29448632156278cf42168aa44b19b9560fb5dc5de2ad1371daf12caad4288f0ed5397667aac76bc52a2be951434ad9537878f113767ab60a22e768bf4caae17311053ecd31a67122ef14483f9271505ae2f3d698a54a6a6a70ab3eea6bb1665597e2fda70b4890b4a5322cc29d171bd670522ef13ec38885a151245d5f3eb4d630d))
(br 73
(br 164
(k 7 13 0x56c5c4c9da2048a98ab18b94754d1733c4aa3c817d90f44d2312a26d8b177896b28efb1622c58b171f723829e433d0545d0a2a8fa22b175688ba048bbc52ac90e245c8b932554491545d053e8872643b5e3174ab4c9b834cf186d4e4e27ecf8996b54e1e43c80cfe463c4811da62a648aab49ea0a8aa462eab)
(br 171
(k 6 9 0x44d231157d8ab869054dd230794790577bed63510ab899053144f63a854d61e3150191cfc4dd927d9568b20243cfb42e1ad3)
(k 7 10 0x64cdcab3c42ae2623ccf22a33bbd0f7dd8420491559e220487bc52a0f2fb21ec921ed321ef144cf429cb1878817d881558fb0fb22d131378b1433d3f558cf7d8ab85867aacd3095315363b50af18b89ba4e9fa9c62c5c56bee0a12ad322f3f87cc49ba4629ced8792743c45cddf649d3f0af0f69867c9d0f09b1f52254cfd5701)))
(br 66
(k 7 11 0x10b20262c4c89d8c27b1d878ab89a473f1da42e7a26685a248589f99ac61a57d0580b4c2250182880c155644c7dc8c679622670d629db17788fb27b172263c53d2c4ab8bb3c112b18bbb5923ed0f0fba3c4d1d0fb769022048f1127358899b144db3c99a9ced78c5c99a7a80c8cf24f44ce1ab10f18bbb493a4682c05a749)
(k 6 10 0x12728e5da022659f1311db58ed34ea70f047902797da0a649a612a4c902cf558ad2249533ced26651b15e317)))))
(br 129
(br 125
(k 6 10 0x62cd5e25c9370ba4053d449fc204954eb3cf75f044c14633f84753a899ed9f471354b61e4149d17a3160a7b11ebb93dac13b1d1365dc8480cb61f53)
(br 76
(k 6 10 0x5acc546442d5a6290b878738c9e485a1e13a3897253dac1ce1f0b8ca34568a72eccf988bb33ca78cbc45ad8a18b191e24ea8d9e22e16bf)
(k 7 13 0xbd414789214660ac52330b0718c946cf20a51c9b86fa3a2487a6e7f8a8c925a4e9154b4ff0f80a1629487a028ca757608b9aa2aa917245485a4a743266aad678bb33de34121613abd07f5c93b5f33d922536b2335f33de33309f994c5145554ca62976521ec8b679372c4b913f8cdad0b82929414cf78898af498c14808671ec736797b530e69693a3cc2e1ea7)))
(br 94
(br 92
(k 7 9 0x48442cf498a53450a79e84add49ea160276c3c2474598a5290a5b0b13e195494e88d1167d22690a154e4cc142260248837a749114f553883f9f45f9a68917e4cc7f69a744cda6951234ce0238a36c315)
(k 7 13 0x1130ab38ac315242489412168ad844ea15133d21643d3a42d0f4dca9a4687a1745328731161cc8d1bd4e7d9329d828999c45f9929d2ad0f14e999330b4acc423b614593634ca99489b10f4da2467b2445a2aa939834cfb48d0f9e90f96877bee3b7512769a1e51cef7da47150e21f68932c153a53c4162691cfc1224ea6ce22ecc942c3d5701))
(br 150
(k 7 10 0x5caa61e3479991d4566efb07da26024a5538c9478ac9c0c6b9a3a520de588fb3f94eb98a86f1c429d3e7796c5ca160323282918cfa98cf3b63a17341085809532ad2a2ad66a723206342d4e0225572edaf84abb5330f1de2e477a6e87cc487c65330b)
(br 66
(k 7 14 0x1a6648f20c75f78d94649e255cf43c54e91d16631313d33d0b48e6a33d2398c3c7d9e2a09720e64148e0248e630515a628c5408c52b56241453c3e623b4cf09998a2453ab5e20c6fb48e031d0b354e1e93887d4dda2475f24705808ed405769989f1670f85c6411279a2a6a1db35878ad4ad23828d32ac80c1476b243b493c068a798e90f49d832acf124f014ce3349)
(k 5 7 0x1478acac25315a3a7f1314776a328ea2b2722a8099e4c878cd5da09976cd6a70f))))))))
(br 86
(br 151
(br 150
(k 7 11 0x5caac649568b1e3171561324d1c58e265730b03d926cf09aa46b985a652e2830b0e659927176485dc5de2ef14a22c64c5c994ce422642cd26ab18e55a9522157330b3499924dd4b1712699588a51271f1262454b3378c641515c8e2ab5d8b9588ef4659efb)
(br 143
(k 6 9 0xbf324326baa0aac558ab2e632a0c8428262aad162fc62aacf14c855b24f199c4c99a3a117556495578c5c26d922e4cf19ebf0813a9419aaacfa2265cafc4e93e4dd26c9093388c92e63262aad1715)
(br 157
(k 6 11 0x10f058aacf13ed26555922c54b19099bc42c52624d9ec98b8c533c937dc7445dde294519575b0fb56d56936283e916b31729ba4e161de937bc142e63224e6f15)
(k 7 10 0x2667bc64324c58991985a2c18c99aad6262862aad7667bec828b12ae2a193333c6323249aaad1614b8ca26ab4c89a9533d314548c58ec4c08f5ccd6663c4b13be7b19176678812c58b057da4caea822ae660797ba661e4fc558ab49b14cf0ab49a9f511562cc93a7bde0a19f0518af116246576679136289149aac24d621c4ef0f29b67b262f49))))
(br 161
(br 85
(k 7 11 0x2671927a62c4c62c3c1931d87b3c8cc2c33e1e3153310f4ce6acf89a2b4923249cfb8a919858c518d191f653a144e98a5d899679de1f3b11533df629c64b3e1e85cb4215624e9553a8b12766a2c62a1414ea058a1024650b64a742168ad04f140b151648c91c740c68122c9a1d4c5274ef354c822d7219d621170b1171948cd463916a509b314712798e4fc8d4f1f)
(br 103
(k 7 13 0x10f2261ce6e0ee530992c63e734e813b350a0cd61631cb63e7320a4d65a7b5ca5c4b42ec0ce627496ae4734b9360635ccb44391f035dbec13a5cd066a2828ac7d0207f81cd47b4c82e66a18d0221c8139c0df6bf0e64d9f6c9)
(k 7 10 0xa7085538857dac4c926428df6264a716262a2afb5288b22afb64878a9c5460a8abee46871024b51f25aef2fd8e264a7132975889b03bcea8563896afcf68b64c2c6397244c8aa16b95f885163356482e617418288f9ee85afc22a82ae5122270322685a153ac94589aa0a97216bf4c94e9f)))
(br 73
(br 85
(k 7 10 0x11587c3487a7f1319e28ccf38c7c4561e6796b19e3e9b23e47ea29e90d1f653a1505588b18b83eb248167c9c879171dc8b14e4c99c539164cd5e3f0b0713b8a0c7d164fc3e98d6208547cfc44d1fa091f44e2e33df6670a09e31f2fa2d02c5)
(k 7 9 0x1c4fe18d1e14782cfddeb10b13299e27c415327dac44c95238b3e1a9722e5d832c4c8ba6c7da2e82c9c3ed1742a0aef5887da2eb162bc49a867bee0a19f131631713f67bed1e4148f88f22e2b1722e8a91e22f0545502cf9b9173ec295558bc7de2c9))
(br 85
(k 7 9 0xa50e448e3e9b23e8a9c44b5f6244811c64e29c8fa6616bb0999a8854d51541502137173ed92cf0fa1f5150fb358f91329c7114e7dcd453c2d0ab10772471f4c86388f31a1562266989f73b11347a144d93245c7d02c5)
(br 103
(k 5 9 0x810fa53c1429c9b868b147902fb113478990fb42ac61a9728247d024c9f6bf09b28d0245d1ec9)
(k 7 11 0x1e31f18afb14e454c57dc8c2cc7daeca723ec53c816ea2bb1464dc7c8fb15e31721e434c74b9134357f0b12e78826e2ef10c659cb4b63ec1df057dc8d0b08f3cc5d0ab10fb43896916c716651a2447d3651ac62e23e9b1023da2e16c920a09929e471f44d8e144992c458c147ba16bf869273bca70ef42ac5e29f))))))
(br 81
(br 156
(br 73
(k 7 13 0x45469cf4fb10f9ebb4264fb44855c5c559e2ed156fb4aaec2a54e29c7d92d2acd38bc34e22ac3eddf0113e86b4cfa3244fd4e8ba347da2e8122e405da3b52e4d61e3c42a91a8f7d98c76a7c7693f7daa48b93f7dbbc97a2e2061e3ed177793ed344ac410d4c51f3baad321413b88b32aac3b4993b88f2ace232b4d5209fcddf6651378ba34a8bc4ab10f768ab8b9f645cfb0e32b6998c3ecca69aa562c5)
(k 7 11 0x2ec891dabf1178f8cf294c944cf467c342ad763eced5fc04528bf6791f558ab809e2c50c50ed879f68718b17528ed648ed4f88fa543ed174aaec14b413b63e2831f4cb155677101098b4e2eed5990d26476b3c43dda3b602ab5d8ab27a156fb3b6023ecab86cfc45e7a808631c53586cb445e1a49d2380b4d622ac0caab9f8f169ac58a85))
(br 73
(br 92
(k 6 9 0x232ed3ec4c9f631487a2a552332d76a5c5048b202fbb088b45e7a45ca8bec3aaa4770be8b8caac76a2a8f8ed405614f64e26aed23e42a2c2a8ca9f8cb24315f6d3)
(k 7 12 0x254264fb448558ef78c5ced112fb4aaec8c891bb418e02fb329372a234e6e4f5e2fb09f2a51e409e269bb469a651234d011e2293514b51e1565f368d34fc64fab108c8eeab4c83ba2e7d916ab11e38b4d52065879e2ed45cfb0fa38b4c4c9f638aa47d9da1a65f3e9b562c5))
(br 66
(k 7 12 0x19e8325cab0879ed06315569d0465727b33d062031955cfc2247d9e88c9e2b162878ac5dad30fba398a09d58bee0222680a32b1768fb232ed27aab5d88098b0f67d5c14b0f9e8fb80887c051976cec9ea32156fb3b6032d25b1f)
(k 7 11 0x172ed45d054544158afb22a76915314bb3260b191da7dc045ca7a1da52932bb8c8fb3b6032d2423c4c92e4ab1db019688d25c5cb24ab8ac7c1c57e4658a1da7d8f65fa254a404768ed5c9ed923c4bf45c99096c7d724652d47d7eed4f864a74bb3155677))))
(br 98
(k 7 11 0xb122626f358caac95a46859314ae1e8982ae265ccc444d8eb18ca4c45d1924d4a0ef3145c988f73bc151346556156465a64151963a4d634920a41482c66d6414559dd4a43d19768fb42c98a570f14f559de2adf695c149b89498c7731d06415731949cec8c9135f91948d3350513475571f)
(br 92
(k 7 11 0x8f927190d3aaa1e17f558589f1e2ed24c558c749a16332d07724d564c51a69898a34d3878712352934e264c61745045a4e6634d1989a1e11669c652d858bf13b192332d44e3f350d3498934b57627cb12ec18e3225dde69a4e521a69314189a33571a691926bd4b6160ee49a9f312ae1575749c65ef05)
(k 7 10 0x43cd32fcbb17638aac1e5768110a8284ec157a2162f61e7d9a7550379cd7a1cc699b52705588bb1dabd4acc40fa9d26a828949ef053ea4d563b4768a596c2ccf47d7e23e2ad27352467ba9431d4a895d87898e1e2d31e28326aab3ea14448f12ac632a4c79a8ab07d5591e63048d44fac782a4d6319))))))))))
(br 119
(br 94
(br 92
(br 126
(k 5 7 0x8ba4c53afcb717e8284ccc5e29f1294a9334a60a414bf8aa44c9)
(br 91
(br 138
(k 6 9 0x1612aa112970fa44afcaaa36829f112a6c3c1bce2292a0aab1b1272f4ca444489520a7da248da467d8fb99a36c2254539f63ee668d1f69b01)
(k 7 11 0x499f4536028d117649e24c543878f186887a64a711a64d6c809a445eaa6491b3ee032f96a148b8fb46cf186880d344cc87a46fb809e2852665a95262789920f14f89d64cc6261c54d8b885cc61e4a8fb1e30f1e298b250b4509d12289baa8a96a564b4f725b019186125a99c0437a664ca46521124ec2c1cc938bb3ca0bdd2912d91c065f05))
(k 6 9 0x17e9f13625da65fc1426d7e69c547d8b14b917455a60ff151330b5fa8c24da629d7e28c5f8bf4f8d395c553243cc90c7919fe26cb36489b28cb329e032d19e404914b90133da634ccf78c350b1b)))
(br 74
(br 96
(k 7 10 0x2524ec3c7d9869483bbedff1f064adcd3998cf2ddf71b06794f578b887c066e0c350e1e8bcb53a14e61c3cd3948a714f0f0b748d4f0b78cf445d7630d0622e6f27a4b53ab70de5bb3c51e3e8baede2035cb56f01093a47019ea9c2de5abb236cf7d899a7c939337fa4701037c5d3ef733da70d)
(br 91
(br 128
(k 6 9 0x4ea5a8dbec5dad49984ec75152a31b2ea42cb5f626f1d2372d2c2a8a730d5aa248785ac6e5a236fb2d63ac9)
(k 7 11 0x193330bb7d993510fb7f9170e2fb4ea4485a2642c9cc4d0f539f6f11f61bcfb2d49d1f65aaed220bb3cd453d25a9d78c342ed6a4b51d3f4c246d9242d0f21f0d10f94a1612264a6d9f1b2b879265290675189ec749ec3c9f3ca9c474913263626e2ecf0f6184e2264f2bb7890f3ec910fbba922f114d8b94d7db253b31))
(k 7 12 0x4c5290b54fc04788699f678a4e623ec49ad60240592cf04fa2493326621f6ff32602b30b5a897e3c41f65aa4d9f1b98a642ec9eb3d2e6984e9bdf6618468615a92d19f1b19ed378cc532a3132388d32fc9cad522515e20a367cdc46d9ebf11b67b4d2317616b1b6791b51d2353bc662fd)))
(br 128
(br 96
(k 6 9 0xcf2dc46d0d699053256f3302965b1b5bbec4350f9e9054dacc186a58689b21b3d14a2870d46cff42cb5f62869d10b3921a21c83a1ca60aa7)
(br 91
(k 7 11 0x18e86ad45ac6c1bc7d8288d9f56a46df72f2cc46df65aafc1951a16a919cc46a8d7ea903ee3b2f0fb428851f56b1b4d88da1566c91053ed3a21e535d8b5399054556625691a671514e99ab70521a26eb6b59c87dacca092d7da94b512e5f92d505f65ac5636105454fa46df69b115a091b7dace5e89)
(k 6 9 0x49922b5324d333c7d8cf5a962a7097b25361bc9f44acc46da6678fb2c5661fc7dcbd1b1c43fd2f7d986915f93f46c9f8cf8daa54ea3)))
(br 134
(br 96
(k 7 10 0x2c4c3292b0a366142a7c20cca9d0f2274594184f5868327afb083389232dcb2f1428919648325a99883389de0a1762c30528e91bc53e8521e8713a13b6b3789f2768e30d4a586468332a9c5ba46295053789c9226f27d2333da611f49ed6a3b3d0621f1b22ea38de5bce4ca9b)
(br 126
(k 6 8 0x113230a5388caf11a63291711f45cceb544acc45c44adc5bc8d6a2825aa2491698b11338baeccf78a6c549234c4f11fd32186f748829e474128e91ad512bf)
(br 141
(k 7 9 0x10b11541c8c28d6a7d87328c9378b3c38865788879cc7da4d12b7099919156987527d9e12e19d6a8916a915ba6c438f723f3b4f95312e505ef174984fbc61642d4627491141879f6895bacc859222a44e682892456e33c892944de46a0c5532bf)
(k 7 10 0xb10e24f46199562a714167867b4c1fd3219e3fb4d62489be2e9b13248afc4e932489122668959896a4699a247d931879c421532f1538f10f143d4e4d9c4414b54d97e910854561e5f94142c85c4d172a27bcce0a42c915aa2672b7))))
(k 7 12 0x2fc588bf39824ca782a65e2a3089afd9e53adc5399e2fe16324b1a2c6c3ec19df76138a722fc96bed4a5050a2828d25ca0afcfb8a85f977050b3192cf1672d18e6787db3d4e24d0b59d150b1b0679c89b21ea7388fb0a78790f7d993454292d19e5da17455a8cf2ed372a2a2a5f29073539f697a760ab712334c95c6e8a246932dc6796f1b5a9331235399428ea789a467382bf66289)))))
(br 73
(br 126
(br 105
(k 7 10 0x918c92a45e1aa711b988538c947984918c89186ad42373123678c64919198bc354eb1098a64815a899538a727a1ac78a9e564ad12671124bd1b95a0d62c50c5538aac148da32cf4888c9558bac592b9)
(br 120
(br 143
(k 6 9 0x12e9988725c675acec25ea225e7623c679b8959cc5c172974c91905697255a8a5e2ebb1621d54e12fb1a1d3b5a932c70955d8c929c4aa7d72254b9ae4c526a1374acd61a8ea249daaa8ec656acf)
(br 98
(k 6 9 0x4496f131122c6e7174ac679867516667986832268baec4151722ec34093b1861fc978bce489cf562ad)
(k 7 14 0x8cc5c8c9192da46b706f488f2c3165438eb3d045ca730d0b554f55a2aaa3c853d5c8c331cb30aaccd673b8c95348d4718646d673b23256c5e1ab1047a24955b9864f48ec656729098c751995855d1f2f26286d1e2623ca4a32b34362ebb0995b846522c311944ad54e09ba261a22632b54a90d4645563286c5c98890d96aa4f93564c6d72cf)))
(br 100
(k 7 11 0x2cc31e3e0679db1c8f16e3dd8e46cf7479f49d9513dd1e20b2f29f3b639c413f552d63e4cd2f4ddee6559c641f56254c23e678bcdc486aaa093b8cc6d6623d8623d1f11f40ad440a367d67ab46396e919516791f091aab3e364cc55666cf45e425544ecc63dcbb0977bace2e852d63213358c6499c860ab9)
(br 130
(k 7 9 0xa72ccb11764ed668912931d4e224712c51e244a8a5231c8f58ced671907d33cb39b88b915b0a04b147ab427d6644d17116975b86745d764c51744d3327e8bd259e29315155489631926691cc5eeb90cf30d2b48ec230c54b3cbb2e4de4c497a631348d8e1025a8f2b711ec331d62c5)
(br 140
(k 7 11 0x27cc7162b71622dd222365c8fa914facc8b8b937aec19e9127c3788a4caed7221486ac51f568912dc42ac5669707fa1a995d91b1bc7d0c23e852c6d4f3b0fa53bfd666393f0f247e7f27065256527fd5cf731d86831121768919e33dee4ec5cd363f3105da95125cd44c226cad08fcec33c5e1a8d9feb313767ae52231d62b5)
(k 7 10 0xc541ac45684cd5572162ad8689962adcc30898d847c4c5559f1b11ba4c555a293156282dee71716e26a40ab59f1b86858b1c8e8c58d858b144cab62a315498badc98832a263a419314552246c3e832d463e910f78a88fd461a8156b3e6e3146296186a62c317262b1e46b5))))))
(br 141
(br 91
(br 150
(br 77
(k 6 8 0x12940453932f113e1f5224a4cf80a348090b11b0133cfa515552562ec9262264c930885cc50d4888780ad46783c99c918a867d3e02fb)
(k 7 11 0x434b31e2a721a23e02b523a2b59e534adaab1d80bec43e1a19f2b5c90d44899484f18c8fb324b556cd44a8c95c83eea6958089521eb917301328f742ca6c0448ca632594fb1e418d729712a31ad48b99ec9265123c4973ecf72ab0b0fb438b53ecc7011015a9f6cf56a1464932202b923480b2566c7))
(br 164
(k 7 14 0x891453eca453c048bb14555721f49987823ab4b38ca5c449726289d2c48908ca9c9b489131516242c043594e3b912c53c887ae49122a8e91d4069a2462eb132becaa99e62867ae487b166af122e7d8b12e68a3eccf9ab24489ee2c4892462a22458992878084d59e9110e1f62eb110e89538358453ba048ea5645e1eb110301628678fa45e1a910ee67a055ab5)
(br 178
(k 7 12 0x1012b499a0aaab943c2658a4ad725051228289569391631d43c5059e5c9614093958ab44e5622c69a4dd9f0132bec4a9725698a10f539f6872831733c4aa661af12aa33e6a4dcfb8a90f2b44c99f2b2c2195631d628a2a248e87787b14264813393e224812661e9598887a6f392469bc5433e6f1d80ad4679722e4fb33e621f66510a7d0cf5a9377dc7602c9)
(k 7 12 0x2b50d21ab50a6becb58eb147da6f1526e4b88ba523ca9c7d879921f4c55ad148096a64b1c5858a254899889bad4fb80843d8b41868cf19287bdd0b192289f62d4fb318c93ed9f0113e8087d29e1f29a2a142244cc35e26490b4a61e2c4f121f29192cf12256a1e998c90f324ad2668aa648e922648c956b3df735))))
(br 103
(br 86
(k 7 10 0x4d41166b191025c88faa48922a42a6ab94bbec5851f8a8b99a8974de1a1d486a3a8922a96ae60225a8ca6f1f097318474dcef550c64d4eefb4890d1178696d2d27e47cdc438cefb40ad4aa8fa23b015a880c75f6c9)
(br 92
(k 6 9 0x202fb13ef10a980b4c4f8a996d3780ad44d53a2056ac914e34cfb0c278ad4ce4d5554884fdf669a9cb2a1a54d4196ad60240478a7463a6d92851354b9355a8b50b595cd5151a65ad552299)
(k 7 11 0x1f6264b0932d321af153b148ca1a28c4761a854489fa248f112858088108544902648a6becd31a71d4ccc44749f86bc4585922053751864d9464c750b014a86991d9bcc46990da08ce5e46795a0444bc41d54640c058ab5)))
(br 99
(k 6 10 0x10126441b15625cc8c29d0a4c812eb9aaac49948a031920221b2318b55405195889111301043cdd8ab142932b510b59885ace3210ab510b54d0ab38085aa924ec7599a1572c9)
(br 105
(k 6 9 0x11508564c04224652771911d27d0b0d1454650b0153ac48094e2029764ae45387d932970a2a14ca95a9d62c5)
(br 86
(k 5 7 0x8725c52458c362ef112e459498bb2445cb6338813c50164ad44b8ff54d0e4562efb)
(k 7 10 0x5890719162fb22ef10fb29a9dc6506a91e27da2e464fb21f17589e42770f405120fa3a902b94fad43a8b5a6aa616b019da2ec923216a8f4485aa3e0229d1710e8bbec4493b2731786bc49da1e8093548c6562202b522f0f21a4abc41847d29e52a69279dc653e45d1947c8bbdc464b94bc2c2249da9b19ab94d4ec87a0c059285))))))
(br 151
(br 91
(br 150
(k 6 9 0x17278ab480897325724548556937203234d9f44daa69b93d16b0191a3c46501469176490b58c859f48ca7b174bacc4f62e2e4f18c891aa69b21602fb)
(k 7 11 0x3245c91e2533359c6456c141c51645e6246480c14fa4547d5688917263c148bbc58a11742a2b1959a5c8c880ad63a202569f46295b052642c5016295ab58acdc26680a163a3153d0c58ea0ab189882ae4f127632fb16a405f64d48515ab58c83c58a4c99e94a5c314b967bee2613742a8ac926eb53c4fb8b847a244cd92b9162c505ac06463c55a19278ccd7248d8a730b34bca60b49))
(br 86
(k 7 10 0x11e78a0cb50b57f9727898a9709d8ea322c62e45e3e3c65afb02762e82ac52e0e232ac5f65a8a9a3c19cf7479213dccb3764acc2743eae52e4dc829f59222a8111e4bd4c8987d47d2eb9101969ef375a855d1e5cd453f0918ca429d2a6465175ccb5f6cf)
(k 6 11 0x13767ad40f144ad59e58b145a92e7d9a6b918a16147902465e24558ab526a4ba2e898b534e2ab967825d22b908e94c7720e0a23b315ab158e18f191f69511e414de47d2e4b5f6b91217db157699)))
(br 156
(br 86
(br 120
(k 6 9 0x8b9054f616c9085114ce19d16b111782aec7d90d28efb8e93d41646163498b91796adc4c91223ab52167521ac514944c148627b0b10d40b150a55486b1420d5b36c1562c3)
(br 100
(k 5 8 0x2cc9ebec859558b87dc142c60b5561882c2d6e45d9f3719e3dc8bb3d0216e61a15628f)
(br 90
(k 7 9 0x2642b72d4cc67c7e1a890ea33c2b9fe39945130116e679fe1dc6725a8bade1a9108690b4350f3f10f43a5a33a3d864153521e9b9dc10ea296bed6e4ad1f0879fbec8fcdc8690645e0a7d99c8ba3e5cc833ed5b86cb59e81)
(k 6 11 0x2a271405611224050a416c2b70c39fac4479f65d99e4155528e809ee4edf649e0b0d3fc58a3d8683058d556e6784162eb111782aec99a5a2c62eb70e2808e6cf86845bec33cb34888580cb5fe97))))
(br 91
(br 98
(k 6 9 0x16a8108d0cef1519710b533917454ba24205f687863dc52e10f4aeb64a976815aa647d8fb10b4aeb7058092b48d174fe1e45d2b2268bbc43c4658bcdc22ea7d4e5630ca79fc3cceb1)
(br 74
(k 6 9 0x48e624552380ad48b9314c91746885cc5015ac3c91a164c61e8bb244a6164a62687a6625a9b1130d8bbc45450233de2324672ecabc4d0f9883c62e2661f2d8684dc552343e02fb)
(k 7 12 0x13d26cc721e31e0ab108d3251e42d134b48bcdc196523e9868bc3d6611b15215f62168ead49ba463de1f4506523cf1298459ee7da2c16628926e2a6a71369910a58c5e1e2c49ba1e8978933163174b94720a448cb1d4551710a454894ccb5f62c41f5629b0fb9ba16895ac3410a46a9e1e534cf7d90f1f7471670b48e0a4550f48ccf25691c156b01)))
(k 7 9 0x34e1a8911e32ac458932548ff43454995f616265788990caa969b0c67976262809943b88998a02b521a24ecf4a602d361a545a9a67883ed52652d42a4ca47b4cf16184154e438ce651e222e6332b4d62c5)))
(br 135
(br 150
(k 4 5 0x46498a54ad193011f645529a4932b9)
(k 7 13 0x18a56bc417329a087d13a94a54c52e6628093d173192b5e285026265259e4388ca676288bcf48bcac94a62655c84de2b2b4d55a262651294dccab30ca8f2b442ae47d8cac426280b252a2032b28e95a7f215685a90a8106533a7eb162d944087d94e47967195888f2649d38898a742753722b293cac4fa1c4812c55a0f25aa043295b3cac58a2529720ac95c9314a5e349))
(br 125
(k 6 10 0x2e5193144de3b01484404ad9b8b915a5cd9454cb958d5e57150204796295aff8e878d1e261630110219572ad0b1809e446a762b330958e8955d95a23a952b499ae6032d)
(k 7 11 0x9ea33170ad4065a2e60a15b1764ccc828c9414ab2b2160fb19958479e2ad25b191e2c58b8416571d2530b0f162c4c649e22e65b170c922eb195c648f7318a162652542c56ac58e92d416024b458c75191e240ad55a4645aa5b1764cdc8ba023e90122ec9117358fb2b5c9372ed0122a82cad8a115459c4c510a45ce2b31f55a97)))))))
(br 66
(br 91
(br 150
(br 128
(br 89
(k 5 8 0x10b09b3590b46d0f44d0426d19358c23246f20a31a5d13330ffa6912fb1338c8829bd12a7)
(br 81
(k 4 6 0x28efb2d47da541bd22a71f6b9)
(k 7 12 0x4851d5352f46c56c2c7daa685a6c1365164a0a7d9ec53cfb4a95a20a7db054e2e43054e4a9942e6be8910e2bf4397ab51652494d3c3ed83391f6aacbd37230568cf4db24fa23456b251619ead5a860c14b5539cc41427cad26e36254ad46e46c93e8a7c8d1629a1bd234a88f1f55a2bf1b4db245c91237a5e6620489176ad044986369b5a84ea544499e5dab419f1b5352fa9a6df663)))
(br 68
(k 7 10 0x78a630b13d2e6be42e0a4cc3c87a823892242de30d21a3c42171778cc48b9f678c352b3913e1455a45d921ccb35391994825ea686c5c87a66164c47118431966917b825e622b61a6321aa367c6c82a2e9e87d26631a3cfb2ce332f)
(br 78
(k 7 10 0x1e21f6bb1f70f60c3443cbb609923c42cb054e21ec159c641870f0bbb2bee6260853a2e9f789171578b987311831964a54319172c9213061e1434c6672110b416668bbc592b90c99088cccc61c2de2ad)
(k 7 12 0x5ca045992a5c9845c9e2869178d8b97b88da9b192b61612a4ccc43ed830d1e2b9b290d43c78a1c9cc5e7a1830d0b387ae42cd8246de31994a9c7da9a5387db049b86845ea73123cff4a499a522062e4cc352a2d45a9f68156aec869170813c4c63c54685cc50d4a87326d2b22ec95c87da445a9337da055acf))))
(br 171
(br 140
(br 89
(k 6 9 0x2c5fa8eccc1354e98e6613ec9235ef5f29e4f94e808c113eb13c6164d52f7bd342e5ee29cf79893d0b958d551d99c5c122a72c6aa2167d1831730c789828da9e1e14f4580846bdca74ce3b29)
(k 7 11 0xb164a2c404c94e9014b98c4e9cc2461680a8c3c4c14e9163ecb5265763c464ccd01116f71f630666bb318bb1e29d51860aed0b0c135bdd869507d3ecf62c51616a891e29d399134047daec22c8f589054d4f14ecccc611eb161ab4304d63c495a7a51217051e260ca4f60c1948ccfb459294f49eccc99c5c99c2c4750f7896b5339880cfc94c6d461bd0f22e85a66f13ed86a7))
(br 130
(k 6 8 0x1452268921e8ec04275469985899489306270d22e2569d29ce62c4959929d256a78990f4052b51ae43dd378e8c39588eccc7dc4e5ead)
(br 135
(k 7 12 0x12b2c22b5ee304f795cd4a38a2a9cb326a9509728d8a4d52a63af9354c91b4ae9a186c5186f74f62f3116262831becc345e7a2c286ce53d0c34acc5ef1d03ca9ce626460879112f1304f639a9e26132c52364ea9d463148929e7d29e3067b171124690b1759ed4cf2a7598305314a8a7629e58729)
(br 125
(k 6 10 0x7889798e0233d2f9c8316c222c9d8694d8098e671d0b12744aaee621626298c998ec4c1774598c5c8e91d868ad2c31d628ad678a321a4c53316b2f8e98e031b)
(k 7 12 0x2bea6cc51715a98a031b18a28d9e80c748ea2e2027328e370d2621670133c56cd636202254ad04596a9599c06be6315acf8e91d4f42253dafcc62ec927a8e857d4f3104ca766653c7429e7a4a98b298984a98a325133513e56c34869314495a67c7462ca636272c5524a495a8ea730d29e44cc62ef1)))))
(br 140
(k 6 9 0x97aeca72361e4c15d864b04f14e95348d2f58ccc7884890f32acd625d8609e4aabc54f2924641666a68874a6370127a2d4c226701244b15687912258ad54e3257215394c6c4bccc5891230cbd66f7)
(br 96
(k 5 8 0x2ec9ea52a7404c523691880c6d2386bec2c4a733e1a62bc4c9)
(br 151
(k 7 10 0x315290c92b59e62bf45a9f70119228b015a8a2c05f71d0f12d5623ecb53c58a256c54c8c5948c90893d936fb67c4c3156a19e4493a732cd924cd2978c5c7b8b344899c8e02266b133c91bdd7233d0122e91bdc78ccd5b05)
(br 162
(k 6 11 0x81404b1202fb062c5cc322ea7878c523b017d9e440512194378caa758973050b14488790f45e56b16291b47602b50b14488bb3cb15c859c6e02c919e48c91a2e9f43d4e25253c3d8af1)
(k 7 12 0x26523172274fb050a73161e829e45899e62886c6c569e54ef1133404cf3e9862b53d8bb248695a8091748d2b62ad489a2e16262c4d1746d6a19e53cb5afc6c4d93b176491313918ab5afc6c94c5de245d1b7d853c74b5cc52b4a61f5b172388ad315021925aa25222724e636fb3260229cb927a33e1a890a787b15e269)))))))
(br 97
(br 126
(k 6 11 0x6548c653ef70ce3c852ccd237b87bc660a122418cb3f1e5e225248de31923291a2e58c35a6a70cf3dd6a29da6951628296a6493d0b63ca9de2ad13150523868b1699e2c5)
(br 96
(k 7 12 0xba8327c0fe4e9953f1911fb587d9a9fe49d4d4152928b6b294418de3ecd6ae4f493a5a1a678964a63b843e4e91a5365414cb4386a9c11e8cb253e27464bdd6621afb08f8c86f27e1ad353a543f89d204b14787b53919091cf51f0f11f053c89d24652cdc4d5235894b0d41886a7ab110d9990f48e7aa721a8c91996a7b0b788f708bcf51eb11279a88727c8f9ea7592ad)
(k 7 12 0x2d4d30f19e962244b13293d435a6a70f12c56a435a6c511f41a4633e6e7d8792d47b962c93c62e5553d858324fe810813267a8f0fef18784788f58d84789232cc8f58d260a3c444a447d9e2b11e25aa061a324f10f19692d326430b1ee314329fe6e29c5a9923cc7d1e0c98ed85214e9e30f19e3291e2c5214e9e3051620a596d0441512910c67d93982ac5062256a27a4ce93272172d78c3686ad)))
(br 103
(br 86
(k 7 11 0x8348a02ff0fa1cc83538b12b620d82a79a9030508ea5aff809220654790123a8d02b521a8e8539370d31e722450121ac196848a427b242750f631d0623c9731ac66a1e42c4a6970c1539cc47aec484ea58a0dfe26a4ce5a9b40bec4b880ad53e47c60d24809f49cbed36c9)
(br 96
(k 6 10 0x2023ed2abb0813c48d12280b4d36b91571bc93a0e1a0ea4fccc16c6f9c93e7313549e1a837891312da3a027321a837d85ae732726b130c5436724e6d65253d436af1710db590d9ac6da6a7)
(br 126
(k 6 9 0x11b3c4bb1e246caa9e30d6988323a4194653b4d8ab11122c61a13240913314a8a3cc48fa2634e2f394758ab51e28291746da6415764853d22e8fa6d92b9)
(k 7 11 0x6396ac51139aae43c4d358858b4d8a096c05029513958b149a8d39c9fe895aa8c788436d69ab4c0a69729df62025328ca769b15620de8911234d630d05b698a37fc049a90227c4fa6481326620a3a2a04c980a542c4f12052e2c54e2649abc43aac50151b156a1554dcd49a896a5dff2b09b29df65a89728aa769c0414d16202858b1998f65316280b4d2e45c7d84f99b1c974db25731b))))
(br 79
(br 89
(br 83
(k 6 8 0x4362ed322ef11fe3c4ffb5a771906720c7385869a24418b64694993c66771b03c505b0c34ca21e89a2ed33c67a4ec93dac9ad5c93c6e32c1)
(k 7 12 0xd32324351960c9c649a6f70fd9e8f14a88d9faf11fad38687fb044cec6698c97bbf6331723620a8cb064e232c140449e3689a08c112f58c644653a951a67893342e36898b9bc4888d8cef143cd325c6f4491b3c48dc2d01236f7649273dcd323693d3c3c68e7f8a2bc505379a646d9317589f480842e36617b976b5))
(k 6 11 0x2468dc3486bdd0113b8684ee1a5b8dac40b247c648ca36a388f46e47011454e53d526d69187713d2cc64b5996770d53b04649824c90d5a87bc64829138cb054e13140a02b53252abb))
(br 100
(br 89
(k 7 11 0xad3f44f51f3ddfa112f78da5c30562464897ba3c5d88fa7a97589bc8b98263898a02a0a2f1b4b82c4895ca5cc137c2c93a2e4043a93331c9c8fa7b174791b2b58e47d0b08931c049ea32fd10131ab52eff2324cc9cc5c8dbed5a27a8c95b177b8c128a3ec9e7fa832f1192b5fe464ad9dc6e0287)
(k 6 12 0x9ec5d62b926c85842cc68b0c69706385a6c58936fd5c8999f6b1404f7141919332baa0c8d165a9f68708cac4a1c0457d624e8533ac7d16ff11f163550c74345c2d5ac7182bb))
(br 88
(br 89
(k 7 11 0x97994d314a8f0f72ee9e9ea3256a5c698c146d4e25c8da9cce11f19195766f0fe46cad4b80a59dc6636a72366091b7891b306335737c2c638fb4b9193054e0ea80a5d17236fb106f125e4063647d3b7ec64deff18a1f6ff808fb21a7fb4cf19e8c52370d328f7434ff1f47f996324cca394a7fc5c3c8b0ce51b32bed5a87)
(k 7 11 0x45c32a1c3f51b48a0222f2f0678bbf4299234cc6d8a971fa8d94346c8dd264646d0ea712e829f67e87fa5cfb56aec6286285353c8c14dfefb08fbfd07198d82468b4bb144187511f8c8759e91937a0c7b91a9dfa2ae25d4348cf629e41c64f17fa2c3c5194189dc8cf6a724614c9d8ea837fbed5ac7))
(k 6 11 0x53b0426e02c710197919106c153aec8091221f0b13b42d4e7ba1c8ba170d07fa24de43c06364341bdfe897eacc3c844bc4fb0f6a725d8e20c7ba5d76ad)))))))
(br 143
(br 97
(br 96
(k 7 10 0x10d29a3aa54abcd44a4eea526a14a8f9b9192565210e2e9944089926a54a58688714e4aca49aa3cf30f0ee5994e0eb5525aa5478ad0ee9c84054677a6bfd3d4abec26a9d13a8f568abcb47f96c7f9dd2ac9)
(br 126
(k 6 9 0xff0992954e27aff568fc528a55692a5314e528a5489628f1614c52a262409628f6282470da8ac28156931244b18cad4c9)
(br 86
(br 161
(k 7 10 0x4391f37053a465a404aa4edef0d22a96a4248491a6a40da6c29d021ed33510e3fc56c228e9a902879b8a6c9cb0a1d37479e445a5a0ee8922e1a2247fb3d2221c9f0893150e4f9a44b451cde2a4b4f7869dd020ba871527510e4f867cb4ee8180ad42750e3f91e31e167f8478b52958e4ecb602c9)
(k 6 9 0x4b4b5c348f1e41ddfe25b15638875188ad85011025899480901349e51efb11214c4f9466911e519dd0223ccf2252221c9f0794b5027780ad44f91ec9))
(k 4 4 0x3149518a1dd2a650809dd2ab5))))
(br 103
(br 81
(k 5 7 0x8bbc4c12b4c5112314ada088aa5a2261aad4091d435e2b5)
(br 96
(k 5 9 0x2ec26cbb9985c92abb0959ca9ce6f10e689bec5d95a4d49544d36c91625691909d62bc54e83)
(br 86
(k 7 9 0x5b40ad40f2992994331a5c2e90218cf20a65d4b83bbec9ad04198a646cc73364a6c2e87fd0e5a46c5d204ff44df610eff0bb010a1a36ff43a44815a9cc7f8998c992404ff454c5202954bdf6324405fe91135436764fa056a83)
(k 7 10 0x7891a64ae43c4fb324a63c4c93ecc6b10c61e248ce50127ce6b50b54a839906b5628a39cd72136b12d51317227d6a738da6426c3feaa835897613eb917262ac4435194197220d8aa77891926ab96486292b6112a11ebb5c84ca0d8a770f13252e538bb3fd32474bb3246347a24174c999c656afd))))
(br 99
(k 7 10 0x8c8835a8f14654e2d54a0a52c632b564bf414d2f458838c83aa9de246cff7d8a70464dab145a5cfb5285aa6c2ba2c5a89759916ff2aa9a85b459f64056a8764ab46293b22a7e9f723568b929c9b2ec528a57896aad85829ab425cc6bb15a7323248cb52258a3c51956a0dfe99)
(br 93
(k 7 12 0xa308f2e4a58c9923151978bf48697262b045299225d3207725de2a5568788f17ea95466322e5895a29d8215a9729d330b12e464f17e8a76088b8fb4bacd621729730592ff172464f18b96a0f14a8f125c4dad5732f4c8489728d12a99040c55315c8b124632b5172c90992a91358ccef17e90143432acca71329a899235e2b922e3c54e4ca55829f)
(k 7 12 0x3f4c12b44788f25d5a632322ab197e89ac6582ff03ca2e3fd2e3fd2f46d0ead305f618afd2b462b05e24d1017f90114e5ac3e765182b91b43bed17569faa51fe16aff45dfa12f0b0f23ecfe16a754bbfc8d8892d5fe4e497a36fb202b526a1d5a11eff12a6f21d82c90b531886c66762e48945cb55185cb24f10958b848a554e276915ac65fa324f12d55a4646f0f1324ca4ac5c328f14aa9d829f)))))
(br 150
(br 59
(br 91
(br 97
(k 6 8 0x19260a5426463ab62a2b6164544c95a4ac2e72891927d88ba3d5abb2563ec86a56bf9a878c2cdea7)
(br 81
(k 6 9 0x434a7216b90958094e2248bc3576fb0954a54e50d2f12b175dbc4204915062a28efb80899859054a485a654ebf10b2ed1220602b5)
(br 57
(k 7 10 0x4eab4a726c216b94069a3c4b58ddcc4da173725e1e2adabd2c648648c29b8b8ad17e64a74fa26c44ab56a21f152d53216b0f11243d0ebf53d4c678458c999a74995c8b54050b0f13266685a74bb085a456a4cb3d5a264bf43d4f43)
(k 7 10 0x13a5ac043ed369114e25f054e9c4c10c95c8951f69d80d341e5f65a8874145145ab4868bb8b8b920295176ada68c92ed012e43c5f6ad9788ebfc678fb43d77531766495a789330ba194c0f29b8094d2645c8d7170d6fb50c16de26489b2b5f7334e864a747da6d9e2443c62e5a9397da545352f7dab57663))))
(br 96
(k 7 11 0x5f8a30c92966e7fa1aad61c042550d6989f3fd4a1fe7dc651726a4aa870d61a9c2552f8b9921bca712a1466f5c96386c5d3e0fb8ba1a951f678a1aad61aec45d36435174a8bb22e9f25e8da6d722af191f7170de5f9f6405a71b1321bd2b0d53853afc435764dbec23df6c320d5acf)
(br 86
(k 7 11 0xf710da1c2cfb0ffa1a9c47a3614eff12f0ba1b1cbb10b4585a9433dc04ff08ba1c2d8ec903c61a834c96a3c54e9f2862661a3ec265f71b50e42106ff0b5a1b26022367fbec831f67b16a31c8abfd0699488bf17641ad45d91b4d906fb40b3caa88bb3c9bc55014785dc5d1526f017d8833c4389128aa649aa449aa061a3fd0b1fe2461b350b5296028689108f40ad62a85b1e86c3)
(k 6 11 0x2d49f4045a9759eb907fa0cd3086a0e36a55f84c59e95186895a8a3b3c69839a56b19a6cf9a9ff1b5ca643fd0b2657e02056a435334785afc2e56abb4f8789bc94b4c99216bf23a85a2e4ca5586a3))))
(br 45
(br 91
(br 86
(k 7 11 0x7b2048aa0a7d1014ccfa3d902fb202489e28f10d3ee0a534c345d2a79132244f1aa8f147854d0b8da45013c4f2a70f6409173ecb51f61e4814dcccc64842d636912042d52240a035339b3c244e63d8991e2951e28f3c87da6ca9a3d02bb)
(br 74
(k 7 10 0x2466f09f3cd348718729172388992d50248cc380898a64c2f707b489021e26323b173887ba17310c9998a798df63258701a683ed2337c050b07b7891964ccd829d2524e62e24659987394890d4047d89f78945824ca9c1ec63266865343db044d91e991e23d936639989f1ed86bb)
(br 92
(k 6 10 0x9f26e9a60a344b88d4dbdc3250248b3c2cd234590518ccf7d880c543293695c16669d034a2cfa17522414245018ac6c4f966405174d46a9c67895a74a7829512462a99)
(k 7 11 0x990c60fb4d61a741824f9230d0ca8ac648aa0b014eacc648911231505da358248994b58c8cf05aaeea73986832b04195159787d45465a6a748a92f82a4448ad6029b0732cc328bb431c454e1a80ce5224d486c143290d82a45821052cc3532a7))))
(br 86
(k 7 10 0x18e168b2cc414b5808b5063a1a2e16c713b42c85c6e1a1024596b0b29e8659a7c4e94eab93d404438ff37216f11770d1764348953b1e721ee7f27c42de28722a9b85dd04c186cd429c99868818aa16c7a1b0ca9a6e45d1e27c8ba3eae13647a0423d0337216c718227c8f26d030d9c81929b8b8c1aa88bb24b54791930501205f753978648979accc3c90264a6c48902648c94d9559a9ce36cf)
(k 7 11 0x1ee4654eb306998f015ab242a93334d6acf12a13e3fd2b195d8891865da556a27c85a2a3ee32bb07334d9f1b5ca6427d9e2fc8f26c9998626661a562e9f5d90130c464958ba7d661a68c85d868594e9944e8ca2cceab917e2373b21b1748da69521a55e323ed3527a86a326f4ab0c1d57280a7242d17ab8aaa027326ad38db3d4ec1)))
(br 86
(br 99
(k 6 8 0xfb14353afc97863a1a5c4b93a5ab242ed2e274bb7d96ab712e286972861e666fb3d9394bc649157d96b433992f0818ad0d06cf10b247159c88309141c54b532686c3)
(br 154
(k 6 8 0x29cc916a53a7c3d93ef71924549d2d53eb304ccbdfebb12e5a8fb4e94e2d447bed76b70ff2170d9c885b069a3dc7fc2c8ad241fd0b29e8260c3686c3)
(k 7 11 0x1e47314e619fc6494e33df62dccf5a90d26f4d61a1c4f90d67a0c529ee28e1629485b25665d85a9cd6e244970977faec50c914b97e2fc977d96a7317e4356aa367964264b5858a5325660fb97bfd7655c42e6e27dfe2ed1e1fe1b3910b7f9273de1b43618972d48aa744baed6e1f65a98c732928caaa465f7530c9479f6a186496e7328cb230c6191e8328d0337101a693d45672a1bfd9f4b)))
(br 96
(k 6 10 0x4fa7452a7a2444f8d320cb2a532a9c296160ca9f2954e67afc5b93e4e9661d469986678fb5b9946196e30e0a9d5386f55d1b2fd4b0108b53880a756e1026519e5d9668d11a4050542d0d45afd3eb9)
(br 91
(k 7 12 0x2e52f151e28ea5e8da2e8686321e02952940ca9d8087d98637c052a1544b94e4f93a25ca327602650c24ce02955cd3410132a9d22455125a91715cf109f408c329d2278c345f887b0e9e7dc052b391555c848c54a52d46188951a56324649c9e2892fe1a99)
(k 7 10 0x4b9a664b3c3dd924653eb30bf2ee5e6188c9764050b5fae69a2d45f96acf16a2166794f0d4052ac39ca8c23d765383ed76678788977fa8e1634c4de16a38dc6414b0b33e370d5f85fa7c8caec4fc6d7299))))))
(br 59
(br 157
(br 97
(k 6 10 0xb534c829a6a71e25ab147da1a2ee3246482935699f70d53b0418e4066f0590862bc62e18f053c53708f80bee3a4dcf13f6321f67ec5c0c1226c33982833a056a78c9e1aad)
(br 103
(k 7 10 0x4049127ce669ad44357e5c841afcd36283993569c6d6a990c95c8c954886c5c27ce669c6c419a699c656a34d4efd21a5d919435522370d1a7174f91921afb1454362e8db4d4ec117e6497611b53afc48a0240ad48bb248ca3afb3991943506ad)
(k 7 11 0xa1c2de24b9f6ad286236c5435063dc3f8f2c50439cd8afb24220c738da9d5a10e7310d53a0d82bf03c61b177e982bb085ab58e40422e16ad5f976c910d4182d480a9e1a8314e735688d90d41a9d821e29528699ae499b0576202b51012550d53b05a69f)))
(br 91
(br 98
(k 7 10 0x1865aa04f11825ca9c5f8797d82e984712060a034ccd77172a70f78a743c89b9860a1e50540897c5c87ca5e246d0f45d82a517e7894a5c9052d512a321e43cf220a1ea8cc35f90f1471b1154751761a056a99)
(br 83
(k 7 11 0x22e4393353091329354a54af10489331343e6a244ca21d2952afc4889ca462a244ca45d4afb08aafcc395898dac4e9732ba18791124893abf13a6f898f13ec4893a6f99c1422f0d07367a2f1b48851a1d12b5)
(k 7 10 0x790c33ed4abf08156ad42942056a82ab513011e2828c943c52bec7dc1602414bf08133a0248bee2a2450117256c144f95af10ad82b26669d10f8b917122633789ca44817d822a456a43cc304493b338bbc440ad55abb0c95c93213948bec8c89d2e62e2e626c94d8c92fc2367348ad55acf)))
(br 97
(k 6 11 0x132a7132c514a1194197e69a643c4d386a454e17e2056a9962bf434e1a1f6a58cb044de328e9191374893740c5656143488f70febf40c545f8815a843b15e30d93840ad4c909cd2d7662bc62ead)
(br 103
(k 7 10 0x34cb509153864a04a71e245d929f5c8911ee8da04a711e26697a05729f5abf434e363ec8db4d8a2fc7eb4d7243446ce669ae44551740b156a9913a27c4fafcd35c8869a45d2327522ec523689a333553b04554e2489061c43da448182881106992564d636a75f91313717648c91329111b4f97641a056aad)
(k 7 12 0x2b4ff02052e315e2fd1e27d8dec18baec8098a182fb1fa21d82a714346e2a20ca362a65febf1766088b20a4750e7fb1d5ac903ea04f15682e62b2b0b93c54e7bc4dfa44c29e4f0d6087d2648da86a77fa5e2d422f0d489122d440c5d72fd1193794e434b98bb0576264b5305a69f)))))
(br 86
(k 7 11 0x2cc2ed0b4bb1c858f67d841c6d4ebf10b6388712e3fc2d66c909ac6c53c3506236a73989d404b559a7c25ca62fcb55d8bf3248ebec8ca3a20636b53991d23a8cc3506cf119aba862ecc53dc4eb050b4666a40480b049d090d0cfe4391f3731e0a18f05465fa1825aaa3270c55abf42a30593ce61ac3)
(br 96
(k 7 11 0x3ec2758630d3eb30699f6cf21ec33284a52332b0e0a1f73d4154aa720a20cd3528cf30c4a5a6a53289f5982c8a732a7c4187b20d4ea55fc3453887aec46acc434e6bf4fae429d7610d4ca0ca75f87d90d69a9d9ec5)
(k 6 9 0x2023c4c94666627d4eb3172cf17610669c657e5c8bb4758a31c4666a6285320e1abf8da64619762ec45d195da7d72294bb08f52952c362829632bb33c12252a0e32c310d6198a5cb4d4efd)))))))))
(br 125
(br 91
(br 136
(br 92
(br 138
(k 6 9 0x1330fa36902268c931cac14da7c04a4b24b08c9a7ab666ff047d2c64d26571729e24c49d3e564ac2652659d3e5b0f)
(k 7 10 0xb2b3c43cffa68655eacb0128e6787fcb6030d05ea1e4cdff2d809012744ea034f15a80d945954796c359e4cd0f11795d941659e4be028794f48cb5da95099a5e9d67a1e43c19d0a116c9328ab24c63a7cbe03450a3a64ff43d620c6ad32449a66a8caca89515694f48863969e2136631ec319169364d1c81c3d9f35))
(br 86
(br 138
(k 6 9 0x11713a4b539a9c3c67b1c90a5a8b8b89c43c9929529e66ff08b1e66613b0f14f99bfce21439aa570f3fd4f611266388f2752d87857e731b1399ea86045dc67b5f1034da7ccdff01)
(br 128
(k 6 8 0x1514754d0cf3fd032d11324e3646dfe4b61f652721fe872ae5aa50792063a144678ff33d0a63a065ab5)
(br 103
(k 6 12 0x63a368bc4ca7079324ff9e92d1923ca5b3db29331332d86a54498931764991449a14e25447fa364d2668191d40d33318811c52686a752a40c93539392368698f4789cd44c92296aca464a744ea2b5)
(k 7 10 0xf3654aa1aff0789e61e4345292d4e445cccf33d7fa9c0f2819e951868952d51e26b5111e4e55678cf49d9792d079b2a761e43411e9529cf33d7faec3fd1747a26194795390d4b4968ff3ccf54a0e24c8c72f3fe6ab1))))
(br 95
(k 7 10 0x9d8784ec3e931509d3c52a3c54916b1987bb46494743cc99a96a8ca1a43c979493c61e6340c1ed929ca8f134ab3c8da262732b7f82f6a72d46ca782f54b6da9cae1e13a206a29ccf4ada9f2d27a54e5aa52d418cab53d3a3f90367d165f01)
(br 83
(k 7 11 0x32a4e570106722c9b4aa74f125699a270d236958cf091b7a3e7a514b51764b522959884f646bb4ae3215f2967b3911ebb2a24799f2b86c5c406364f41963b0d0a51e56f458b0a2cca3bc06664f51943496a369c8b2a731b30d2a5296b0195bfc28ad36788f9e846cf1a3cd48acac24d9f311477892d306733d4a89ea544b5dab58c854e5b1b1fe21cbda98d3afcae030f)
(k 7 10 0xb1122ed052a6b4f5890f21ea576c6445d630d0917f864d3cff0fe49c3c7f89d87d262a0fe2331b9791987a45da95272499531fe564b49cc6e8e095454a59e8ef3314a2ce931fd0b2b7f92d4f496a7a9525aa50811e4c624c7f55d14516be55ce65f01)))))
(br 94
(br 92
(br 138
(k 7 10 0x912241f48980d844861e1f5229925686ac225691afc48a6c4593653a2445956aa7119217e224cf37d244999f554888911a1bc69448fb6180c6c4051648837c052a28280a428d0da5fa5624e9e91aa848d3c48afc48cacfb4d)
(k 7 10 0x1bc64cbc86bfca711764a1e3250f9091b45c44c3e5a45c26d2d48c6c97a67218292d10b2b86b3c979225162e19ec98d91743e5aed07d2265a1ec43e5a90d352a0de5fc9c8db3c46e829087d1be5b2f828486ab2f4349792f2b8ff99cb50b01))
(br 95
(k 7 11 0x11d3fd0f071a494e86949434ff46d131504ecc6268aa1eed25e3c65a1fe9125ef123a90a267a25f1d44c4d9e30f2271b98898c3d2b86b3c4e92a0cb41548cf4887b1ac8b2631334ca0a8eb344882d05311232d3889527489a2a91a68528651dc7182a7444c82ace365d4a5167054ea265f01)
(br 83
(k 7 12 0x202b3177171260f29ebc49eb0445832a4e36891e24cd830d8e91b2273780b3c8a8c18ea7a2a260c761a07122465459471d4554d2aaa1a931b80bfc4346596a5625459926859e8c10ff44cf50d09527a96a15830121a4e9e255cc6864c44b52b42c069a131436ca44a4ced08996c06370f)
(k 6 9 0x1bd2f23a86bfc4e8ff44c5425f31262c94a93146d12ed14d085498a39268544c6e1e46c4cd2b42d35fe27a85295050de25c6f4294a1bc9d82a265f01))))
(br 129
(br 151
(br 128
(k 6 8 0x1133d089a9cb419e89a284e8c667a267b1329aaa862a068b2129a2b51e194794e85da3c9d4399e18a812b5571d)
(k 7 11 0xbf1da45e7a4c45263acf5fa2443e5a8ea7a1125abb6629522610598d1c89cf56226290aa278a543f8ee5451f135d89d15198a544e847a26a31367ab48293541562135a8a4c648674992145a259e09933e1f3519e8bcc5dab91131e23c93b0f9a89bab4bb4ac2e6a355909514f4a8d244cd84266a260aac031a26df5138a424f54914982d850260a763ac5))
(br 166
(br 135
(k 6 9 0x29ccf27a8ac645f94759c044ea6e4c56a9512d40901478a1a6f1526f015585d94f3d78829e62b0c745862a993c53aad09d304799389d0e253bc66a0f29d9588a9e66ec5)
(k 7 10 0x29c9526ead232539274dd8a49d37569742752a80901192953f8951e24e9748982e94e2b3756826d77274dc4a9320be99274ba7f62d7c2ec5d8f14e962ad9384f54e9127abb27a8aab62e8f0c97683cc7445ab58abf1154758a4551331d5a123314653d3149682e96b5398ab62ecf))
(k 7 12 0x82c648091733d2a27a9d2ad8b1d0af95b153d9564146289d538a8ab51e3b455b157f1d51e4e13ac50f6ad0f71304e9ed5a22d73156784eb1426c56aeea6871725388f5d821a9c47a5abba985ca6e8e990fe0474e9ed5a3145dbc4439214d4c69d4d9722ed1f5f0672428c85998bc40f31d4eab4539354b48eb93db3c8089b2b62a404953144b68298a0278ab6ca2028a9e52d5aaae1f43)))
(br 150
(br 86
(br 103
(k 6 9 0x3ba64255225892f3fe022c495a370121e9795c4be031da998c4ad026384aa04ee122435029511e2dae4c7331121dd222d4954c886ccd0293)
(br 128
(k 6 11 0x23b271234164f4f2fca99560632cd0b1b02ee9ea1ab66342d4e9b0f15723b434394353d561dcc714331a6685a6bfc16b1d4389b143a6a14a52d4c60ae85558b34cd2350e0b2f)
(k 7 10 0x8ccbc86bfc7894399a9c478f11868f8b822633530958cbc65e435538793d7faec414e21fc8798d05328571193c9ac30d8e1fd66652b608f99cbd72634288295b1fe2f4f26e4dd1b389732f0c659c3cb6b1087c345fd44e222e8f2fca9a1b0f26e176694a87722d4eff126b94884a8e30d2e5021c45ca32651721c4b9a78b38796d6315)))
(br 92
(k 7 11 0x998bd3cbf11b76bfc22e8ab4c934c8995950a236d310a632cb3c978cf8da2e4a82c4b74725f3382897a8eb105898e3656e2ecf428aad3448d322aa194c74fa696e2a9108504749a559e14d32d249576859895195034d8ac3c3f9224492a5352319f2f4288520a28d2342cbc9789387d34ae08531956ff0c629936415128ccbe6701)
(br 95
(k 7 10 0x1323fd0f3890d3fd0f408a9c3c53bfd231522a4bd2b8c84c9c4c187bb410260a74890f134a54c623a4152218c7787a749921ea721e3c49134a55a6cf20a67a7212aff0ca102771a52b0fa68a3c9c9b8d92315b3ba8c21d0544ace5f01)
(br 89
(k 7 13 0x45c4152220b479384e5127699c5892647852cf4ed4554d3fa462f4f14e8da324663a4348bcf446e32ed11b4491b8cc5522ff1399e91d8ccbc3067214932c345388ba96933d588a6a444488caaa9338ac62a063589834903fa548da9d2229c7158c65db0f09ca37470a4c6d0e55d4c4aa934d878a9849913538da1cab119429194ad35fe4f4246a69b4642950e82a265f01)
(k 7 11 0x22d171018d8951012252293112d39b833a1491162254890fa4a88b44ce442d5c9ad38bb3c2c7399ea322c739448c1264c32462654624586692022573533a4c76a669e833ea71b53602854a899165392331d135499464f5869129a42c04eeff042d4d4d80845cb6d3087428dec3488894c88b99e4ca1493608449e45aa4448cd45da8c2649110ac126b4cef0f)))))
(br 73
(br 171
(br 88
(k 7 11 0x62973170c6598b92ecad8ba3c8c94d80901555354155a4048097d8a465350c7055ccbc3298a1955a2b5328bbfc22a9a98d3a182631358d881609ad8a5c8991949592b4f43ccd519a98869e25b0f1435193c9824f8b9b54e04f329e43e915554e218a8cc5cf25b0c5608f14e8713c98d670f)
(br 66
(k 7 12 0x8ba1e86b3c82c04a090f475392ed0208f0f7892b1571d0bf196084be334d33e02c51017f86345e1e404ff1314d636cf3588ea9a82c049d47ab4474a99014590195c6c2e433a566234e73176784d636f130422476a46362649169919609b61ea7055c743058a76c6443c065e1e21947e670f16288f8098c40636871daab8790d1db191e2489831d233017f895a724ae328eb14326628cbb62eb3)
(k 7 13 0x22a4a8715c9054555a3c48162a7486b4c0eebb62b040ad8db144e9723163678c665e17278c651523a48817e5644a44c95c91d628a756c6d9e2ec558b0a058b1d23a8ca2a55636ad7f8989e2a714e2b4a725478b14ef4712a0f2f16294f46572ed18a2755b3d4561f35)))
(br 164
(br 151
(k 6 10 0xa3c3e6a82ac45898264bb44389ea328555a0b010c94650f9aa0ab91512a281236b18e8a8a04f15da0204f3c8ce9b10258912b30e2789624091c788b5409de1e1363bc748eaad82c5)
(br 141
(k 6 9 0x8a98b1723c474918a895c758a59e02ff1394ae2e2036b9b8792d4f11226510278982c52569aae68ecf26a26491182950ca892e59e4e4a3cd58a51e030f)
(k 7 11 0x25631448ae59e123337fc548ca2a173151135597317a791747862c74bb7fc9c3058a9aa620ab4f95862a2b5b93c3c8b88ecdc4891278c5d9e214651e260a55fe09578d1c4ab4c4ab061e0e2329e4428ca9122464a540cab10fe958b8409353ca55ff5110a4ab056645c204b13062f4f0c155867409e2cf0a3c9de2256813c4ab60c3d8b39)))
(br 141
(k 7 10 0x192568ab282a2c16028bd3c8e9724555a2b72729f414e602ff12a4498a256c52e4ce2159253c9cd1d378089ca631753c9ca67474dc22681a3a6f3556b3c112cf869314a851d539ab3d5a5049bc853914ea3a6f356287915a571479cb16030f)
(k 7 11 0x53c8f1731529f1312a2434f6283291eb13c55a5cc5c4ce2a8988ec4c80c566e23ac52b4b9173318bb3c404ad8a83c982c52b63aff09d568a74858a48467cc52a4ae030f117628a8cdd5a15b174784062a89cdc4dd122b66317678a71e2950b145516ad405fe4f531404d320226eab62b061f39))))
(br 66
(br 171
(br 83
(k 7 9 0x101202b31128c8c19ec5c699668ba3c8e8809dc959ae3621b2b1da4acc53d8bb3c3d89e9dd564ad17275464d531232ed4f586435191833d098c5cde950ed8b9324346b679dda6122698f28729a3062e559dc6f1e2afa2e5599d670f)
(br 98
(k 6 10 0x60c74bb22f4f0c18e860c74ad2ee332f21a8c9195d8991c4b13063aff12b868c18eb3c274c12acc661877518178ef4759c3c3d91619e9728aa6a3a9d31895a334d21d665354701)
(k 7 10 0xff21e7f91ebb2669788b0c68fadac44750e82a5e898a6c3ca1a7aff1028f31c04478e221a8dcc52a4751b80b3c3060a09925f058cccd6253423e4e18ca397c16024d5172570d25687a2e86b4d9eb925e8b85ccbe8e29b2f04ed365e534871de1f478084ea372f45c8da2e13b0187d1dda0898ea32ed29a435194392f31ac43792f2028ebfcc61ff1d55a7666b3)))
(br 98
(k 7 10 0x22e89bc4c19c99c4091b588409e49eaad831d0e230cb3157414096246c51e373527b19788ab136631569eacd830f2c6389632829d408a726c990eeab60aec4a8794e92f4d859a5c458c6a35884d98ccf2ad8301)
(br 83
(k 7 10 0x8f10d9c9018dd7c3c91e5d8ed4f6728dc5c28ed38d86b2728dd1e260cf392369cb4e2ecf2024064e9991d45e720ca55c0636ff23630d822252b4f51969840636913c4c12652a33cab28c4cb4cee2733d27aab0f28da1d670f)
(k 6 10 0x20ac919232666b1064c4d0f9a91b82a1acf12f21e9c9fd3312f8ccf5622bf27139af956a6c3c8ea328dbfc3ca324393d1fd5644d1946e0b2f8091325f0f2631713397c65dab3))))
(br 98
(k 7 9 0x21c9d1769ca5414a7938897c651b45de2890ce4be3a879550ab97c14559867938a644e89920a78a74b227461a64ce1434ec3c8ea2f2f5da044591924f0d4753a0f30d22ea52052a2730d0ab51c7532c1)
(k 7 11 0x3b40ff809e54a8922e5592f8290f8a9da294ab416029d14787881324914e94743c34d0e4750f4cbfd122332f23a275932709d389e260c3dda2570f10e55c9c10e82a72a55989d2ac44c15472f8092f21e9791643da69d2264c4b5255a69967afc4e62e51d7e54c272a5598c169c5cab2661e0954c91248c4c272912289ba728b34939224954cb4d9e45465146245869516661a95fea7))))))))
(br 103
(br 86
(br 136
(br 154
(br 99
(k 5 9 0x11b0fe8189d266997f847cce7e47eda830c93fa3281ae438a068ca9c9f9031fe8f13)
(br 83
(k 5 9 0x13f2369f92a55a6c3fd1b274794fcee4a9c4434ff3c8819cc8196d3a55d0f4ae361e449ad67ea9)
(k 7 12 0x4ea0c9112647b244191e49ae4c613a8311b64a4ce220c648b941a4e8e670c64789316a638d8937f8853248dafc9338881126ff435063fd0d4aa1c5d899618c9498995585596a3ca047f956514a89913a4da04914190d192ab21a8dd1e2646c3cc34ff12a648992d2a8a56aeab389dc558937fa36434ff41873236914a91b2372f51e2644c419264f0f6419272b0934ce5646d2d4ce8e4b4b5b198d7297)))
(br 138
(k 6 9 0x2ec264eeab13a4a8f2a70e62c4a63fd1b31a5cc72568b84ea5cff0f36125ac7a19fc4eac24b57225b336394112b4745e369b133b0847cac63a373980830cf2ff31e7aa9)
(k 7 12 0x4042e5372d4f48e8ff968b930499a7420d0b2da391d1732d638254b999c36a245c648f2c71723c9937121a639727f0ee8b98eab1022e4c955853c0582851724b6364fd5128e8bcb61a954d87f98f3d27e99c349ea1a9554d945463aa695152c1a5224cb1e5a544750eaa891b80c7552b5)))
(br 73
(br 141
(k 7 10 0xa7304609935128286a3a544b52af15b08c94d9515063ea91158f8a91c44ae2b1fabc6418d2e13f9895725ea2a908740922635a840a6e4a8e28705cd5cc6262b0aa3573899d93350e21c5121c50121c4fccaa71211c66a4d63e97548348e2776090144c4056a870b5809dd02c5)
(br 96
(k 6 9 0x1050ea8ea0aa92022e6aa23e8ba3ac94a889cbd172273782d445597220d2a4fd334be0b1913a408aba5e7713f4ee4255e5e8f99d56c5)
(k 7 11 0x1c4c50b55491f9a84056a8108b99d02ab62cfc9acb49b93745c674088fd5d371931747889c7c4dc5d5751071559728c98a2335718a9ac0e7e26b57172172970aa7719e271f11e1dd565cc0ea2474c51138f8c981cd48c96181c153a2e44850f5ccd45ca6c406a65cc665b2f)))
(br 129
(k 6 10 0xab29c8f0c94d6322ac204c9559dc9693a870ab9aa9e1e1c47f17263a0c4c4ba3150631c5d3da9e8f4310e1027f11e5ccd576314c90e23251d33cd5572f)
(br 150
(k 7 10 0x1fe86a0c48902951562c52eb91379c9179792f9a85c964a391d7f9028512260933409dc202ff4de2ac7a19fc8d8c111e2e52e6331cba2246384531a4463ac66a0c66191541a44b111da183b8c61a52a91a6c041dd2ac17fc64254b9318b90c691172b19a8b931c772e828f1b86ccc50e1a63a0d029b)
(br 143
(k 7 12 0x11d1862a5fe29c61aa4c526d8e12f61044d8f35326d69b03cac66a40b15561829b13589aa51f390b94b8ee1573989cbc1de6e958c74666625c630ee63ad60773c9931331a6c318813993f31c6398d0a1447118a813baac134712550e18d1e1cc5b53b0e6b1b)
(br 157
(k 7 12 0x115434b9aca6a7fa5c53ccc638850aaa6a8a9c480b16867729aac315359c88eb265e4543265f19998539351931d3bc3c62a6b21063b250e1c53240890964c734c56867312b9aa3a868c512b193489ac3c9ac64182c587a2b371578cbfc26481a19830d3b9154658e8321a8a9398e848c544c91e772e862c55024550f4666ac3)
(k 6 9 0x12e559070d2631b07729e8e7f9931d0b1162649c63a1ccc30953b8c916cb12451e638dcd44d55641841ac5014b94ec5)))))))
(br 96
(br 83
(br 98
(k 7 9 0x951398ea64399a641cec9e9214767623695c34698e71daba148991b3986755d071f2428e89528e9d9ec0c2e48e9ccf61e33d1732b338f10ceab9c839c74789732b2568fc66ae144ab1e49b4643690a2d8493ccae3693)
(k 7 11 0x14541480a1a9590d9ea1437a5444506488ab2567b1564349fc04f7434293f164b925a2f4939b8939fc060a17a6f2227b24d2a9b0889270d4a8ea127052549ea426580aa42152616265126479d49688f95a3685808959d42a656935c89e8ee6f1e247a1a2570143636934ab4c95a021225daa92d11e8dd64ff1528fa4c4588f1529337d14ea4fc4067e938287b0e67506f869dcab87323e9a1d54d8da4d2b19))
(br 98
(k 7 10 0x11d405470679589ea325f0e29b91c34c6f878813a873809dd52931722c6925ac5ca4e3e9b0838ea3e23e4991e6e26d1340c06738ce4a62a6b9ce4be4da4e2e4648da1b0f26e8da3e8bce413b573789bd5d2645d574ddda7fc7447d3746c04eeab)
(k 7 8 0x254868751928f8084b1d48eb252aa9082c0e320aad3cea82c64eeab101245565251f21b2d4d843e5a43d018fa6cae09549c649597f47232ab3384ada6414a98ca4c41632ab1a6555054892f5da6e2eb9)))
(br 136
(br 92
(br 71
(k 6 10 0x10325c8cc5c8c936c71265a8a198c8334d2e34d4e8bcac11595d0cd34b9195398f01143319a626d158b83aa6d8ec9)
(br 66
(k 6 8 0xc6418a69729ca38c725ca60a69729e573506795814cc72b4b94ed31927890f2ecc9a294796945176a3cb4f186869cb6029b)
(k 7 11 0x122ab51c34cf12a5260fe699d48aa45371708332536c721e204a98090f25e3c48b479a92b0fb410fb2d26687a02959962a2a42457a9b13b194a8809231920248aa56a9709d22ce227536404459d552a708324c97879151e335388ab31c972fcfe12ebf29da61a71729cc74d86392e7122e639fc63a6d7699)))
(br 83
(k 7 10 0xb51863da544062a1630d2566a122588eb3509161a563271119589190639d67f0d255329b0996196a58b4c1d632868bf4a83296a1d52b310329c4eb0d23a27f3d87c6445a3626240e5665254f2254659fc04f64648ca445a93f32c051ea9)
(k 6 9 0x324c661a2695122b50978088725ce225c774aaa44a864a55565a8514e21a52b1d12a89b241459da1e0669c05528f0adcd4b58c9138684e516559dd13157031523fb0d2a99)))
(br 141
(br 66
(k 7 11 0xe6bd30c2558658cd48d26c2548980848a558658b4c538298c69707b46a9c328a6aba1863b244989731a2418d2e53cae6a43c559e2750a725cc79aa44afc044cd4563b253619c9b2029726aa769ae412f35435363c56a26c3c66a909dc299363bce51d558144ee5ca1b4123f2110f4ae6a4ae1af1538ab25ca758818cc74d8eeab242b909794d2e53ac602c5)
(br 76
(k 7 10 0x126752925e9524dc348fa1e4ae2a152c33ac64548931dda65ea543fcee5e8a751e2611f9a9c48faa5862d4a394796a9da6bf08f469366987318e9b8f8a7234d326d7a12e53c649b12e53b4d26b9079389573fc81558ab2056a2ac9b137131cc438ab3bb0e3e0abaa8673c8ab2a477a0879b09c412ea92ae821dc3baacf24e52b0bf615aa0487aaa8fc8526c5)
(k 6 8 0xe618f1961c7c2256a55d3f40552930730e2c334eaebf0d39589b50cd3808634ac63b243198e80993138f86714f010ce8bb2526b9)))
(k 6 11 0x40c98c4c9a8d376c648b9039091345c8b92f197681fd76699371717e4dc3d1996824e3287913a399c89a1e979aae47690f55d1f21ea3c0e6a2c43ba7449aae3ac5)))))
(br 95
(br 97
(br 136
(k 6 10 0x51cad15a4649aab49a9c443a563e9d12aed232244a9275a64adfe464a98fc04294348ee438fe51a552234d320f62550f1d26a8aa6552a7)
(k 7 10 0x3b4c524f01151316031f0ed315019390112a2a602ff8f9dc53838b1486a9d019383fa04a74065a8189529c4792796c063ead24e539278081e68e9962853c9c93c065a49c1c523015e8a3c042b6031508756aa4a089d29e9b191461dc4aa1d5a28c974c89512e714e81dce29910ead53cd4448875688722a774cb163f1b))
(br 85
(br 143
(k 7 12 0x1665dc442f52a5c98a4048098b39938a518aa91929d25e2ecc988893952752ecc59ca54eea31da539030c73894f238c89aa22bb29d72444bb29d2a4bc28cce3bc6d8a9908f1dc91a1d76455270812452a8986715c4c9dce3354e8918a5399c54e28c91c4480cbcfe13a811163ba658aad202232770eaa7aa881c9ca70738c9dd4a4e453cf422eae9da5e9cc758ac1)
(br 136
(k 6 10 0x4392f3fc04ed057569da1c4870e24698c19243cbe6a950a8a565e775dd5c2b57680b1c4ca02595355690387829515569c5fea7)
(k 7 12 0x1030eec51da6284753d81cbd7618a80cbcee202404779c9fc5c85ca7a8099e063baee4ea30bd8098b1b0fe24e7f8094e204991a58a07797aec63c065a2bea8aecc5055a9c5429f3548ea214b278098b2f81ab41fcc52ee4e22d4e1da6288123c629bd7727116a781897aeced25e4be4f0127229e767fa4e5250197b14eec1)))
(br 127
(br 94
(k 4 6 0x454ed34c7694e1528b2443192faaa3602a3)
(br 100
(k 6 8 0x4546393a32a323280a2b3b0ad3056615c3199c25676319dd471f0ad10ea52a4b311615d2a15d1aa380843a557711)
(k 7 13 0x119a485da5487ae65a095314cea38fcbcc10b380889314629c431a72950c69dc040eb1f3b4c53889d0e32d46c93ce6027751838bb438aed1b146246875da550d23e47e36c54c8a7233010ce3cb145d873538b318ca5c66032d087398c5518c521d661c478a550131c7d5a1c5012028f02764f011474ab15467709539a9d821c4568e20c69721d2abb0e2a712d5163223a632cca354c0622a5)))
(br 67
(k 7 11 0x11f0a9808bb4a88cbb481a76a991f91c054a152ed15218f2352c04a73dc4431a06698435768fc46460f14aaec2ec9d34cf18c92aed3165e990c5398c559901889153168640d1f91878aec8fb1418a732ce37019792747c8d90597c0592ad)
(k 7 10 0x28f115c99ca731c26ca3a3a4e5398ea505cc7c276032729d46bd080b1d4a404c764864c0622203115e8770eb470898c95c889fc516223bb244d91241572bd078a8ceec513b5182562280ced4a25c87a04f12e45296a4a973114c8f12e499173115ebb65e7b)))))
(br 99
(br 86
(br 127
(k 7 10 0x8dcd49ea1b27162c527b192366283ca964e8cc04245392c61a50c4e9a62b3b22a2c636071b5cf64e8c855c548cac4589155591561a9c21d4a61838a9c7f55c06872d1063886753a024cd392332d1862c556106ab30d4f358dc7c2ae2a4044f54e80cb5153f8c35493d47c8fa5cab132274bb55962832e41e4fe50c7155a9e6a4d63311)
(br 143
(k 7 10 0x25c8ca3c1fd8a88a944d91ec9111466762328f9192d18b1740480c451b5289cacc47cec4d88347c8d92870fe898aa9c5618a95f809130a62cccf174058a4f5152e6b1a2655d4f3588853cd636ab07f3894e29d2d8a893cb60222aa94644e9191e54f358884f29c539dc589124ea1cafa3e36c3)
(k 7 11 0x11715643c358a8a93d455012c4ab22e9fb0e5a4b48722a9692781aac2762a2473f96b0e862032d0a791cf4899864f647654d486852a9e7a14f3d8ac5e227f14e809116495f58937193012ec8a881c9d1958ced0e222c91033d91131ac62e2231749c81a2220d7640d1945c8bc454f3d041cb64e9bc5493c05868f)))
(br 136
(k 7 12 0xbb3fc8e935294e31f08f58c347fc047f87f2a4ca0cab11565e962529c4a99e84e67eab4d847cce8daacc321a991ff1d156528714caee322f42328514a719faacc30858c952294e2ff80a9c3b45ec04f68f85ea6c5262a9111926d32bb3262e1fc53464bd324539065da65feb9)
(k 7 10 0x549370d1fe30e3f1922e8f8a72aa53a3e5ea0dfeb913915541bfe3ec522e47c8c9198fa9d868f162768ff809192830130c4899246602ff8f864a744d97b010a68cac57245c8c9019fa3eab20240632ff0ed44a32c35388b84ca0dfeb10a4c75017f8ff8faad8a85)))
(br 83
(br 127
(br 97
(k 7 10 0x2543b92a712a41de5a49c798f95221495a1ab480a1a4b4bda183bcb44ae0256c7cfe2555225b0147e32c115a4ad1f17a56cb602405524544c966404ef2d26a50535536571f8c8ad133490ad9aa571f62c6ca284aa649faae6a25495cd495d0cfe434ad405524048b8952a67f3d47e3311)
(k 7 11 0xab8fab452956c113f5592b112f4b5a7608d2a67a9590f8ca3c46562a38888c98ab12f44ee3262aad821272b2245e9155553549956b915617a931dc8946953011561e48549b149a94a54d2655c6636b3))
(br 135
(br 97
(br 96
(k 6 9 0x4340b7394b4bd32c04478ab2f54a2f4ca194a58688f4343d94d2f4de654acf44a83aa54fe54ab48f88525478926752967b19)
(k 7 12 0x3153f26f2d0954990ad312a4fd2d3f98a5493514a2568e854b686ad12d4f5453883ca541c556ad9a84c93556a755211f016984eeaea9a3ca2aa40a99ed4ce6958cc44768ada38ed15b1f9a92d0969c4854452aed26a9f935afc7e3212b016988cbb4264ad9ac7d522b4991da85119156ad9ac7d8b1b))
(k 7 9 0x4651f110b188b4c2a51e23d4760a3617311172c10b18dd1da6931460ed8cc4424d8b1b0c549b05662325cc44485db1b1da9e862c6cb949b05a7172c2234a19c67a4d847ad632098a16bf198d9824455aab))
(br 143
(k 7 12 0x5dc442f566c117b231e23c6228da1c60a4c1fcc591a2e1324d4e22663256d5c8b9666712a3295a8ca3e222949e9fc9b2b421475aa94b190ed4e4ce0ee8cc76aec5608aaa03198daac254a93166e0f31723c3f98aab56895157352a51988895055ce603272a51960856cd44560256aa456b1445682256473169a214992c6912b423cae6a0859aacd2bafc6636c3)
(k 7 12 0x34e7a8cb0476c6c60af428aed988bb9ec44589566193d186ad08561a8e7228c7b1722ccad52886ce515589575f889fc4f582888ed44486a3230e7ac1488ed0ab3b6aaa4a1ac50c3519833d9c89e89943452cf4958cc442f4ab30e7a2acc38cb05760ceab27a5498a444fec356cfc8da2209358b05119e88d2a5197684992760a233d22319618ad21455986c111a13d81aacc38cc45768f))))
(br 127
(br 89
(br 71
(k 7 13 0x55e32ed2770125b1f01632d8ba3f6b9e8b18695780ce48ea328f8536332d808809622ae3e8b2032d9cab4232758091f0ab8095b1d4366e4648e91930e8b0110155c364e2331f3b62ec129221c63202ab9994d0eac318c8723258a02ab8f8b90ea87c6454ab4abc05271b1260ea9dc64d380919232569e4d34388a956464eab14b94943454cf48fc662f11)
(br 67
(k 7 11 0x195630d1631912d8c9a7010ed8c8b1628a2c9cd33148f9271980c6c0e2ed2ed922156217abb2c61a11b529dd126294727297e0c9592b11347b198c29452954d34191934e9262cee02a311540676454a949eae2a5018f91547d27968a50bb2c6ae794b622404398e2b123e889e45d912808aa91d632d9788aa4c49c0438ac42ae3e2a48549b1636ad)
(k 6 11 0x9d2c4b90b199c344acf501202435014f562d3203190b15c855c7e3229275628ab80c6c4288d0ae1d562d35ea8c8098a18a7518a4d622570399c63e3faac27245a375538a4d62ad)))
(br 86
(k 7 11 0x1572aa9ea032d10680c7c51c9c96a3f2f06341a331109d498ab14a63968932ac9514a638f8b92546325b1988a5c47d2324f3f2471755a3caba5a8883b90258cb5118a927106244c14ac663e4648f926304ab3b92d31c9e02c3)
(k 7 10 0x11522a24562222bd80a5c4c93f55855b064e233118b8ab0ed8ca6429a569aa33114baec47c89464465264863e975d88512b8f8b52c50ac38d822636932ec8d8a3a028fc6d0a9709523e71405867751982c5)))
(k 7 10 0x55ab428620263a9aad5b2d15a9d15a46496cbd1b428ad18a8ca15118b97a173191da8c91762c6c4ea36ad498a9c051f11f4063247c44889012c526ad55acc3b5274650a1da808b147c662208ca663e12b4726b1f42c6d8ac3)))))))
(br 128
(br 95
(br 136
(br 90
(br 92
(k 6 8 0x8124e7527620c7b3a9e65b25a4348344cf60ee75519e70b09115a8f3a91340c4bc2c4591ea934d02cf)
(k 7 12 0xb716e67a3c67a3a474ff262c7434cf3aab421b0b30cbd2950643451c7d164799421d6e67a545b95a3cc8f26c47b4c67adcca47c79acc4f99e4d8cf5ba3e2a14a6b2ccff17ac71365b91956da68f9685297a5b94c5b97a9586a445188f28d5228e1623c8723ef3618a942cd3216f34f84b9ec548a969a3c1f91f59d5b85a8d9e1ac51b3cf35b879aeccf2dd2a21c3ce5b0b24e85b0c54a16cf06b79add5a81))
(br 118
(k 7 11 0x3fa164dcb5725491a25e107679388f46b0485a5e2764e156a32de62b932d1413d9f86b49ea3191e4e22ac651ec3f8c721caa234559fcce8f408a29ac55c7ca9a4654e5a8f60a9421ccf19e97478559ec93a3d0213d8cdd5511465b95147cb57295)
(br 97
(k 7 14 0x43c9c93aa40795691f2706147add3a1948f9e5521942dc9a9d11e2a5278fab5022dc5b9e49396e8f48c542464364e21b394ee3e5346cf3568ab29ca93d91b3fc8cc3c9889d86c9c3bc7d464c52b096d6e4e276566321e873cd6e21e8fc6487adc348633f8969a59f2747a542f6564ac3591f2d8788cc6d237b94513a6b0d63f93ab30d63fa3c91a5b0d93820479a4c9ca92771d0a9a0c363ea5)
(br 83
(k 6 10 0x69b0420cc754ab456aac6990d54b3c34d3e21d6e16e67995521642dd733146d1416e4f8b279b38a348e3f1526248e1a48ca38fa548590e558ab5b843a7c43a5582a5)
(br 69
(k 7 10 0x2ac27d8eb90caa915631d92ad071559924695231d722dca91530d0c94e91a2ad533132d148f8fe1bd3a5e94525a8cbdd56679194b51348d6e950b7598ff4bd1e28c91a3e3e16e55a062de468f0ab91c7e9f15)
(k 7 9 0xab07749d46a911eb91520928f5c88d1929d24e868bacfc9d98aa4cb4524e4bd275992723697d6d1e48ca309faf9473def6f38fc543495223c55add021ee8f2168da470d0a928e2b1f3291f23e7b92335a3c97a3e23c877facce2a5))))))
(br 96
(br 118
(k 7 10 0x3b90344d1faa84f89f85cb469a26774e9943591e598ee34c4f9670b2365a1dc97c0d1f1374be064e5298faa6aa7510e4781d63f3955881a8c8faad1ac50a34690647851c3c47c4cee1ac8f1642ccbc4f8b25b9370f42e5a18b290ae21cb262cbe0611f2921c94a4296cbc4a4ab4188f236463fc7751ce63ea5)
(br 83
(k 7 11 0xd3153551032391f549a6751a6918d39dc14819a695236aa91f3a891cee0a0ee9d62aac3a8c5438875683ad5505488d34ab3c4e8a49dd033298a4aadc27e3e0e641a7cd23fd1f1fc41b1489adcee2de06a5)
(k 6 10 0x46d0351cff0ee1bcea56c77828b762c9c89a1a236aa2a4ad2accf3a8ab0c95596e85cb60a33cb762cdc468a911a54d54ea33d8b1f2aa8f95a0eea967882c9d3e47caa87f8698b37558c54b56f4f)))
(br 121
(br 97
(k 7 11 0x15262c6c5e96e62bdc8ea1a1672d1a6bd16e62889314a9699de361525694a770eebd4a42f5672d8592d4860737102559464e840993155689dbdd474dd4a4e51d28315549390872cc779b85195a77a3cb6162548713747a058b1f)
(k 7 11 0x7bc6d23192a49dc2ac85a7d2246d0b16f4f534714ecb49ba2b0321a554b325e226731382889a46f71672f8aaf43a8f751c7bd7c2e49da389f09238aadef7b8a8ab62c7c4de165b8b9152309725b0de2a4ba4b502cf0a92ea72a58f9154749b98f2d2de060ba26c7320c7b19e59256729114a4b9394d89b3d9375ba257ab5))
(br 91
(br 94
(k 7 11 0x21aa50b38d859a24911fe270511a4889d38859cbd13151121747126259cbd39828389131312faa88986d3e2a4352a8b1155351a414655487f26c86a2caaa1a34a727344a9c4b53925a43d13a6ae4aa90f24313a6b252a2aa96a242cd133952bb40de4dc6c97835c6d0d4388ed566f6102cc6eaa19662358d386ce512b5)
(br 129
(k 6 9 0xdf154c4ad0ae8595a628732059eb510e6792933e62ed08f554c59f8ed97829e26859949545461b166f4d)
(br 150
(k 7 12 0x28ced2cc5292a42dda194ad0e24087744a94408ee11e3bca48734a55862243586b2da056b39043b0d2a09559c3d2b1030b2d92b43d0b3bd3418ea6204ed59a6c5264e2d6b62ac3bb3e9e224912e8772cce246c8f2ce5e1a46192a5aa044bcf78d91b988cf4791b42e1a919c8274e25c877328c34ac6c9785b9bc2e9a6f)
(k 6 9 0x11543c93ce45985ac3ea622cb525267bb6272f06b33d6a16a61a1ccf16a34cb3379862ce5f0544845294b50cf4be0a5929a4be0a679bd231b))))
(br 86
(br 97
(k 6 9 0x3dd0d105939dc598898691ea5cb4629520ee45a8c8f868a349c1fcee4f91651c2e5b1f19e49cc511252902414d33bb09370d242cef41127a0873276778cc549388722c7785cb63f1b)
(k 7 11 0x282a94662b1f40c139939731f3a88fa04fe2831f62aac3ba060439574197c563ec92165486946d562a41a52b1f314314ee18a55c4ca38fc6d9e434c51fe8590e55c7c398ab48c6d4aa711942c47e5b2f3a84be3e819d55240c31e5b0b4082e9fe770912e9ff1f40c81862a5e8dc552d8fa059eb5))
(br 81
(br 156
(k 7 11 0x47e4ea531433a2c4a98aa7095b4e1e9383292ad349c9bc2e5a2a48590b96a9485a54c58fb0c29d2a628969c64e8590b2a4c58fbb44896a23eff42dda21654ad48fa16ed4f87fa2c2563e54bb5563fc3698aa4c9c4b64e2548914a91859153b55262c7d8677095458d31c5862d4c329c619da538ff459c552bd)
(br 141
(k 7 10 0x49d3e652944a98a47c8fc2c4692acf314ce8b12247d52a708b9ba5a21693cb63ec31225c8a95a854ad54a13a62d055625a95bfc51da68598b37091226163895262c7d867717250434d2ac3488a72c2a6995520ab33d2337d04a70a548b0ce2bd)
(k 7 11 0x67c0c7722abd22b1f3148292721737818244b9276269f3b9051731549d7a2ad8a6f0ee5c9522254a6797ab512e23c85ace5a14d4aa172d8f9278187123e859192a6522e4a9a6a7c4a8893ab24ee13147d2ab92a57aed)))
(k 7 11 0x12323f132b64ecab8facc9399ed313647d521eea94f891a548f9ee4a9c4a93155667a2c44d231397facd122771f548699dd1f4f91334d9eb50c52b99e14b2734cc526ecf3b9410a5488b529513191c45ab163ec3)))))))
(br 83
(br 96
(br 105
(br 103
(k 7 10 0x47aa43ba261a4489de37550b22374f3788dc45627503bd0d2249c143b89393f4de3623e56a949b1446e8e5b91b3790d43c1469e4352d25b4f23e571b49a549693923a88cfe262ac4fcef374a45b9da5ccae1e2ac9e96b86a2265111435164f9e4b5953a194f50e5253d2b47cb44b4ca55e1b05938869e48e93b4761b554149ba9e95cb63685)
(br 123
(k 6 12 0xdec31562ba82c8d3e4645565291a3a1664aca6324ae0b575ba144353e4a51d48d873b10a30d2a4ae0a93232157194292309fa2c9ccb11)
(k 7 10 0x1111dc49a5423d0e17232d96521bc8f55a144990d1950b050328ea9f16e95968c30ca9f348a4a1c95414a38959da7cab3b89ca8a9694f82aac414872acee2bf2d414ed59adc2768e436360ca86d3e0a9f428a298a6d254771728290a23d2a48d3b51d8b4f17220a8547cad270f)))
(br 85
(br 130
(k 5 9 0x2141669ebd010a6593ce57a31676f704da9f395e890d0cc59d94353e5b0f14f50e5acf)
(br 98
(k 5 9 0x1166526c0fe3e772b424d9f1b15a45c8c27e778dc3c296369d83ba74750c22ca163b19)
(br 82
(k 6 10 0x3fc46d2d3892d4ed1146ccb0d16e8f1ee7f8f73fee661889937554b496c66365923617ac38791b0eec37fd0c96a3256a8623d871f)
(k 7 13 0xb6b10ee9d0bd5886948d54246aa2f51f1dcad3f8a2d3c67cf4ad858774449309f1dd868dd5632750ff42cf250c9b42d9e46c86a3a90a4e8dd956e11f3d4351f14993d0ca18655bd96460ca86a8b1b8787f9c49b2068da468790f5eadeaa49c9b14d8fa870b085ce66e49d0f48e9ea187726c9996591d3e36b79693d23f4d15b431fe3dcffae8b38dd144ee3e7fa861ee879fe758dd563285))))
(br 130
(k 7 11 0x4332a142cd7a6f16e4983f93ec39d848cca2149d94d0d7af709d5e86f598772f4850b3428c5499e56e0653f8e254a5a690b747a4c4e82a67294a0ccabd61c3c8596e23c831bd2610b432dca1c2e5a2157acf)
(k 7 12 0x8fa949f14a8fb0c3a98acf17a27ca3a4d0b598bd25224e8a7513e1c57aa5618711d450c2bdad36852d6499dac5678ff21c35a7cb3042d7d2a6284f8ee650a2950eec59490eb710a4d90d418c5498c5215dacf1520ca9f14a32a448fa8642c7fd0c4fc64a223f0b23f193aa54b623237a3e9549b0cf30f))))
(br 91
(br 135
(br 94
(k 5 9 0x234a1a1a46d0a254ed9cad446824cb326eaa8d26e44c93a789ba1aad0ab90714e60a2256aa9)
(br 136
(k 5 8 0x2e4989263baac6784acfc9f2cebea4d0c1ccb9af9491a75f438792d59f2b)
(br 129
(k 4 6 0x33cab25a8a956ba98b4d)
(br 150
(k 6 11 0x9f2cca6a861c52a599a459891a19dc4f89f498cf41432ae4ee9b16619495accb6b10434a255d4da6918a334c779b95353469d7e5634c82a7c5160a55d26862a7492329585144d7d6685)
(k 7 13 0x4a4cf34cb514334ed7052a69499e5ae0a9103b93e27ca2829ee2627ce651851d6b98dd43499e2890e950b69f6991921c5118a8d1e5661623cd3469a1c3c89569b3c59aac3ba52514ab8d8b395a4705a4a1455891166890ca95ba98a1449f2cc0cb054f966b1ab8cf414912c69293)))))
(br 105
(br 103
(k 6 8 0x41636910913b89111b489a52b2d21a4ae36931434ae1a85877898359272b06baba92778da1422e4e8983ead65711)
(k 7 12 0x4a44a912224912c4ba4fc8f388ab0ee58912b50ee34a56732d0a4d84b1a78b515695416729328a86a0a8e88f9692d5156521caba4886a3a8295fa2d5ca2d2447cb63621c76aca4aca458c14ab9ca14959724fc8f439571109f379721f46558915254d22333329b2b4991d4652712d86a332b105a1c8c91839d5ebf1342891abf4302151665afc4e22f7))
(br 85
(k 7 10 0x50d1b247110a190e36692329688f3fc8dcfe4689a14938ad9fc0c88a9e29b0314f3fd4b112ca2c99a4e50ca1c65feb30594588ac44889fd1a40d114890b1ef132324fe5a91c444cd239b8a2cfccf898ff59c6c2b64e15b2d7fd0d0ab9)
(br 90
(br 155
(k 6 9 0x292679fe7740c1cd12bd1193b67e81882a268a40d0b0e651bfe5a851265185e9cc42a8c9367c6c44ced2524399e95429293fccf3b9053fccf49895236ed2a57b39)
(k 7 11 0x16e8a8e91d96d0c1bd5f968244794ac46470d091a7d2651c6c40c933c8deafa468f11348d0d4297a22691a14bd24e3611332d7d2388bdc8ca169589cca486cfe261466f16e4e17a49cfc9f8ee6f16e36cf2369992d91856c44498932d85b96c6e562f439cb4112854588b8897b5f48e86ff))
(k 7 11 0xa793e24cb37ba143891d57d0a55471037acebe858d8f716642bfe9b2d28a6293f67c0c7f87bd7e8b1114f3dc4a90aff96a061ef158887fd547fc557b2303da7c8ba294611f3913f57498710ca854e49ba8630d23a79e4a7a866f9686f143329727f5e91b133b596c6f05ca1a8521abd9989f2cc39966852f6375f0852f687237b8bd09bdce369317b431491bcee5ec4d9f05)))))
(br 136
(br 105
(k 6 9 0x1669fd7e26ab11958a7c9d9568f1626184f966b113f1e686ab4289f0b35caacc347c3c2ac8f11ea95a813e65a29271173f55a1562504a1cb495a3d72cf)
(br 135
(k 7 11 0x11e9f08f439264facc3f9152967643b0ccf17647d5a30c7f4791959aac3c97a2ac428e34567847cb446cac52c6566b108522a8d55855a144ed5f4f88d55a3d6625c9326c9125a4da159eb91622546510e796185156b1b115569e59ea9)
(br 140
(k 7 10 0x49c5982456a52d0e7eab0afacd5661bdc9385acb676a785985941cb411e5ab506558d168630c61cb656ff13fa68c73fcc314393a6631e7eab8ec7c226a18a9479956223d721e52a27e49e869dc7414644d4347aa64f450c723cb56acf)
(br 145
(k 6 9 0x30c8aaac55986f70b13a8655e8bd8f91f26c5eaa56a1949fa3e194fe4fd368510a8590b1fd22ad127a7a3e5291f8a9c556c7)
(k 7 11 0xed13b4fae45eaa4a28650caa30ca8f2b552cf26253e362370b50e3e4564e4782891f49cd2c7568ff11ef710a8ac7c2ce8a2ce2b275caac194712b55642c61a5c2a671a7a86ab93857e6693826cdf1b4ce9eab7b858cac5e87152987432d4a78b123c1958e85162639c4244791a47163ab686ab7f87915a244795acfc55a6d9f2d)))))
(br 141
(br 66
(br 103
(k 6 9 0xab41455465588935ca34234935c9569b16a829fe16b59286ff39882ac4b551c2ca08a3ac56a51cff24ced87b143b52a24d12628a4cfd2b2d6a3a7d624349bab2a39dd72d3)
(k 7 12 0x24cb5466161db1955c7c4f93b315264655627cab11347119224925ca4ca53b6170f0712365a42cc58794515da1a8a172aba689391e932d8cbfc859fe232ff1670b588ff5e93e41447d6a82c2c2c56ac52aa529da62a9a48c9f82c652620a918964152d939c47fb144b50593a1647c52cb6321db1f4da4556c709dacd3e16696ae5563b42ac8724cca44a5745156b327d62d3))
(br 86
(k 6 9 0x8c88334a7cab09f23ea918a778aa1e31c54c3e0a18f1f1dd56c318631e5a25cab348c318ab50f6972acee314ab16122b1f54ad526cf)
(k 7 10 0x33cb108c9bd668d162559c467b4c277197f99e232b355c7c11ab334d3e23e46ae5561cd1334d9e29a9109531d22710534a99ed331586690c72cd6a06159ad5720b338c64c5588c734c1bd194dd6a8292b69b3d529312b588ff5e84997a18b2b7f8629dd2b8fa5c49b4d86254a93145489ba561d63ea95a895d851f62a4c2d51a0e30554af59ea3)))
(br 86
(k 7 10 0x10b82885c154a4fb1c968f23dc93b1e0ac307987a0a2a56a2d52acf2164d8696384da169522c3494ac78f92320a4161662a149358aac918c7528b54f91f31cff1533c93e47cd30f1630561862c3d052d48c92e5a92c8a98a82896c0d6a5d093a161e47d3f8c84bb1c9596bfd9e2828cc7c3490a27f2d638c722a96ac4b98fc8c8f814ebf1f63a949ea3a2c4671c65a3b8b923e5965ac734bfd5743)
(k 6 9 0x54af45ea5ac30935889361b4c1943b9d495315871f076cb5623b4a95e84acb586ff0bd3152d17a62cfe1e314bd8282f656a9126895a8c51628508f95a4da6cf))))))
(br 89
(br 91
(br 118
(br 135
(k 7 11 0xbd2ad29089113394a92950495cb44ac648da5e1ccff23e56c942dd42ad4a4a49eaf5111132d22296ce52a0de2f1567f0d62253a55dfc4acfe1368c9122ae231bada3d0b5f09695496a551208996a3285255a65585165a23e5697a1496a55934911a5c88523582c5)
(k 6 9 0x48aacc925a214b396785cb52e21442d7c8708555636bd64cbc0ab42b246995644a572d8e8d310ac90d3a18ee2668525e572d8d91b0d25283e92a913248942cb632ff))
(br 97
(k 6 9 0x49d3123d2d1272b087a498b3709399a4e23e6e878df051624492a3fd0f4981fe1e9588a5c2be878939bab62a24e0a1fc9f23c8dbdc1e54d4091f0f0c6a686388bfd2ac9)
(br 153
(br 127
(k 6 8 0x63c5422d128510a9508529622182bd9b8772b65aab111112bd8a8b088d98512bd4a91d4443e8c2772368942b4c46d2111230c75114288ea229b9ac894a8bd1dcad2262ac9)
(k 7 9 0x64a3c81d7c5ea22444fe34d4940d114792925ca2b25052922757a45622d34fc9c69a0a96a2234c649a6614f88ea328dcb44a94b111562248ea55a62559282af6bef705b2925e9be0a2aabd41428a0a5ed7c8297a6f648444854ac64aa90e2aab92257ac9049c4e922257b054b86298482ce496941889055ebdd572f))
(br 160
(br 55
(k 6 10 0x40c55d434f88cc0cbd22b49b791b112b5c4ebe62c9c8c84d409722f485449111fc5ea24822948aa0a9d20a2f50a52a269262c3c9ea325145e95715293054e8a517a852921057b054498b2f)
(k 7 13 0x26e157032f65e2acbd938ab4d92d25eab63855c9de71521e4bd0f9693743d2f4989b24e97ae4895ec1446c46523490fe2e4d75f4b8f72e55625a9387f9590f46d135f525a621e7fa372d5159285172c515f2ae4e525039b87995682c9c3cd5393aaef74788298a8d08942a5c5eb24828ad5298a23d0aab9789b94aab0aba1b1c6995664a15fe8b))
(k 6 8 0xfe464c94151f2717a17b05314fe3150547cdc8c9454664e49d194b686252968ad8ea168ca166eff)))))
(br 99
(br 121
(k 6 9 0xb546c07f6191521682c92d51f270c9a08819fc3fa3d861268f5acdc2a4fa4298a568ad215156488912d64ab56b2f)
(br 86
(k 7 10 0x50d197fa5d0529426d6a0ea31cb5058588aa865aa5dfec918a4144eb165e648c57f83f98a85c7c1fcc5a0cbc2fbfd16204915aaac93864906afc9d1e4448d8c92d43faae872d7f88a94aab08f52b2418d2247ad63ec3)
(k 7 10 0x64889324ed5aa4c8fb0c64837a9425cdec985825e171f192448c94d9053b6332f4981dd4ab514b191128c94ac97f84665b2f0c5a094176c7c3b8ed8cbfd56850b1296325a91f27b2f14aff6492711909a9bafc7c4f6825acbc5064e8c92d5048ca2cb5a1bfd5610ec90a926c9ab530d1f11)))
(br 123
(br 97
(k 6 10 0x1764e9f1565a92d64c7ca18f21e63e0b1a19e72d14387c443c9563fd931f3f83fcf2649fd3ead23eaf91b46529095a29e61e5588f9269564a0ac1)
(br 90
(br 121
(k 6 9 0x4b4bd1125592d64c7c4750a23b3711255d063e8712b4dd2f49843c9d2f9693709b55d063e52d2d88a3ca091a5695f2222ed25432e5369f)
(k 7 10 0x52bfc18e5e9f2c2ab1fe466a693192498a517a9723262a1dfe4bc9121c48a3cff5588d26c30c653e851437f95625a8faac409572f0ee8cbfd0e43450e32ff0c2ab2053e0c94393f2f0ee0eb438cbfc549a63b936184758caad1f1111e11f2f499fe4f89b31556ad))
(br 69
(k 7 9 0x8d25c56b2497a4ca1a3634d0e294444eac9479190ee4650ac956bfc466220ee8cc6dfe234c511f99c665e2a4c51ff1912fa991f4be33114784563e7f9c47f102c556aac17b3725eaf98b415592f8291f0e23f91a54d0592f3)
(k 7 10 0x315198f9feab2329f19247c9f1fd571108da959213d27b195292b1155a3c4451a27da627d92554a2a14c555b04558c91fe64aad0a1d43aaac5e96555a162217b0518a1fd2647e22ab0fe548492ad0aa2b25e611ec924c44592ff1066989734d0a56a7c4650a21aff6095a4bcff88aae667d))))
(br 127
(br 71
(br 136
(k 6 9 0x1191193aaac49ceac91a615a756488523e755586f324ab52d044b55625d2712a528df5f6483aa7cc969ccc49d56c30774ad1a549458c9a6b5)
(k 7 10 0xc912e85192771925a92f1f0f230e1e1568b30e3222d920773cc551d5a8972d4ab4bd190ab3fd0e5aad15664855d3ed30ad8eb266625a7725a8eb249bb4c958ef0f768ab12ac961b04438d32acee12d95a5c50d92225a75799896ad462c3c7693b5ac652610e8324e1bd5f43ad4c90ee93aac18d921dd8618b612b51955a5e3f1b))
(br 96
(k 6 8 0xd30ea4ab0c11b42b4ceeed232568ab429372aa568bd4ab24314eed3998215932b0a96488555885699dc69b15da87)
(br 86
(k 6 8 0x4f9e49718aab10ac910b4652e12a5f5588ca142ad0a9764a2c5587f64b0c25a756488ea5ac94393eb5)
(br 81
(k 6 10 0x6f3243bb4c698c934ceeed0813bad42c5a6648a53268220c42ece46c3c44b24a1b4dda2f4c52256a8710a6483ab24bd5a91b10b9690b464c58dc7dda97)
(k 7 11 0x2bb190811fe5a4e8b54cda677141559331568b6492d4656a16a99a7da68723e8c8c934e663268222d6a97145448fa4656a22461133699f4b53b4ee2d4d324ec90ed3161e699567716a49d932b16a315db19438893251912b2265a22593330fa559934111262ad495bb52f1b)))))
(br 79
(k 7 11 0x224b93bc6c4467697a3ca30778d88ac451e2168123669d1c47c4546222793255a7d28a8d91f24c499762eebe2351934e7711478859a67712ac9040c2ceeb95188156ad48883f9e48ca166707947c9d5a274ad08f93a5582c308cc448d1de362235f4bd1e11b3bb4c4452d8ccbc5ca370b518469d44d8ab3ba1582ed)
(k 6 11 0x324930c956a22ab2225e9926f23644842d2fba99c2b65e88cb4859271b649112b556b50b3cb6164ac8599c9d888ab24c1350b0b15649b1636ed222c3))))))
(br 98
(br 91
(k 7 12 0x43c37c144aad429556c11da119459dab14b89b55886a3a8f14647ac56a43c2d54f464de878972fc4c39858ad4c68faba1455ab6769862148c9e4428d656a056a08158ad4235e677958632c4f331c8b162ed11e10a55e734f4ac79ab502b5898b1304879e40f33755a1eed2d536932ba67a461db3755830652ed8783e8f29b13747a056b03)
(br 103
(br 86
(k 5 7 0x2ac11eab40d050511ec311e21a8d9d52615737207154148791b9b8f38291b8aa4d02b5)
(k 7 12 0x4daac4bad425c26e9376b4d525889bcfca1a2c58b0c9ba76465378fbb55620431956899871f14344d37559a68526e4dc9bd849bc7cc754a4d6a8f16234d520c7256870ca596573747a4d6af3095ad50a47c23d6b030b5358b547a4d52a315628c9341424e4ed323e1de6eab4584e51aa304da569354b4c08b32a3c9b23e34e36779baaddac1))
(k 7 11 0x4788f6080ed9b9333bb05568f6991f11f8da3d86ff04dd1347a149b9dc3cd6b1f5585a88b1dd5b1f61bdc12954a3d6a528830ed8ca5c41491ad5268f588ff1dc9b5584650545ac48188b2d63eab56893048d2f4de9e8f49ad40de654989389aade6c7)))
(br 86
(br 97
(br 143
(br 90
(k 6 10 0x18e87324488b6296c72248143992630cf11631a3cc74486397523190876793e27d8e102cf3b8cf31e1b0b10d4f835a7d8e1e44de2a8e9dd9ea9)
(k 7 11 0x9f23c445274f90d678ff2947b99e9b923638cf535fe27cc78dc5632830814f91e33c9f2328f10b969dd2a1dc8f31d4a1dc48c643b91e7f8aaac47860bdc46d3e47cb52a23c47b1c63c754a13e3bbfc1ad3e50ceef70fe54a362747f0eaa90a91fd3e459ac770fe8fa1b1e2ac9))
(k 7 10 0x16acf29a2972d5abfc86a3649d9e33dfe1e67f3fcc70774a926cf9ba0c2d43fb258e41448902b52ad9e24e5bb24b5093d2cab888ab3bd0dfe11595c649ca22446872713a5a94d3ca86b7878b50ab3ba5a678c9639fc67864cb50363c640f21a479a6c543bc159224c6b5aade6e8f))
(br 90
(br 103
(br 71
(k 7 10 0x96ae45c8ab4894b50c4990a8721a82a5a5b40849a23510932d6498c968f24dc8e8c796b25121564398d23190ba4483b9e59210a89aac5b22a3ce5b3740adc9b8b2c6d39049cdeca25e8fd2d372ed462a1b60a23e52d27512769bd763aa9)
(k 7 11 0x24c47526a91762ed2249adc3191d7fa1a50cff8c8a1c641de5b0b9ba0c9ca621263bade9240c3ea4e2a50d318e84dd02b74461b1310e3253e2e52620c51a04499569116c46cff4889328d028712d41b24c61e52d1231d8c8408ae77192409fe8309f40c36161029f08135a8c1b6a22a2a09d61a8ea4d531f))
(k 7 11 0x3fcf710347d5242c4196d723cd0b07588aa48135881558898ab8fa5c9f08fc8cc679a3c85897c542ad1b8f88f47e5f2d3aa6d92c7049bfd0f43a0a18e40aec414fa86a4c4bd2687893559dc4b91d4167e216be4fa1e6b8987d21e6b21a1f47749a45360ba91126c92063b90a4b52f3dcb648c88bccd626ef323a9692d4164e8549a0424d2d64a251eb7))
(br 69
(br 99
(k 7 10 0x82a4664a7c4f879a5eb14b9564443a94b2d4544f9155b897c55e68f64d0c418ab21679b24ee23d0b371564bc52c645293e23d6f052ac979054f8b747b250a326231310b4652e22b194f94a1d40c74396a9427c87a192344ca6ccc7f156483ba14a524e8c992244b10eec9a1c55571f)
(k 6 9 0xc91925589735c4c27d2f8292f64a6c214c64b4f74dde62224298c1945d3de2af3648810f318d02a55592d025cc7579394397a160a8f))
(br 130
(k 6 8 0x9b25a26cc68527e1573f318974fa4c43e92999dc324ab2de664ce263243f936ab27c428ab3bade9ec72da969021dd6e292b74989b2dca6a148da4c16f0d9588393847adc648f29b8dcb69ecf)
(k 7 14 0x10a27c8f2168da6e5ac91364b8f70514dcb592b729e878479361365720d0b2d64b3c1dd6e4b41fe86c712d3191e3bade9e18c93a5a7f11b64a6c4db1ceaab13e4b88ca0ca7a5d9e26c4da5d6e4dc31c7c9b08118d063b92e4f9260ee7f18d1e4dd3c3b8814dadc8f867a05362471f89b1d5715)))))
(br 91
(br 77
(k 7 9 0x14d1dc44922bd10246923111822049512ac928a8aa36220c68119e97b2467a350a8b2224291a2159227447a143dd0aab308951dcf722a4ac448a92a1760abd37ccc4b50f4449b9039794d3061f553282ca3287c452aed)
(br 71
(k 7 10 0x15710b2d4444acb618d0a3cc679ccab88d7c40ec222af38888ac44de184464c63baad0b4108c99295888c934ca0a9e9719eab42a2c40c87c452aed0216331108531cb52e4b442c448abcd9229a850c72d0f779c45a62229522685558958a18939bd75558ca1448e9e95cb60b33)
(k 7 12 0x1330bac3dda99b242168299b4c28ca927e8225e9e324d325c9f999da1054b8a7bce469f33d0f498854548d29e999da4ce2ac926225c309be830514f3799ed35e893d7c49e8b1948c5068a4f545af99ed38885d305110a32ad0a4fd2f459db7502f53a6f8290527d926992f55cccef13)))
(br 99
(k 7 11 0x232838fa7c3b52e6496acf152465064649b648a95aa4c5e88f6490518cbd11945ac45ab3d2e2d48f16a8342c8291f58c65261ecbd16a9333d368508f14d8c97a67a152e2742c5164da159232447a7c42836902a947b3d6b1111e2748b4dc4ed3c4fc2c47883a797aa98288f0419be2647a75924448892ecf24e4191e9302ea0d1189a7d6af3)
(br 103
(br 96
(k 5 7 0x93aa893a2aac4d90624e0a6991f1073755a2c2353623e8dcdd56ed)
(br 121
(k 6 8 0x1369313e4daf412742a2d36c9111478bd12ba0c4536d311e10593a4c5d24e95c453e2568547ca1a3e95c452eb5)
(k 7 12 0x3b5372d47c6496a09b8ad042ead52e26c691dc5355d0c649db13136558ab4155258417553755aa4c4986d3e89ba4d6ad30898c649ad52e05369d3c699dd564da14559a62a4d35a840922b541825e8a7d3b4a392e4354593ad62625a93bb5364b44b48b938eeab122859a6b526d0a136752144bcb45344bbb52b1908545893a27453eb2454453a7a560eb458c952b525649d2b45893c4d2b5ab4d1f11)))
(k 6 8 0xb50775ac44c109d88a5c3063e3051147bfc2ad1e6084fa349b79855a3c47936f35abdc222445568f7f855a3c4451ec111147bcdeed3)))))))))
(br 98
(br 143
(br 95
(br 76
(br 121
(k 7 11 0x2749b21aa3282278699f820eaf3581cdc86a6e2ac434d2a3ab99c8a840b05495463a54481106c19aa6220d1309d31c5440c3682f7102ae82750d319748161840cfc408c70f46d15034a0d5231c36828710247535608ab9884f23a30e6a1fb31b5d5e6e15260c6c2a636c3236a3115a8a6260aaeaa274a32ac5493f46d3a519570b13a51956a4c54184859465595a5141c368277)
(br 97
(k 7 10 0x1347121b511163bd05212168aa1b390ff958e24a4ff90a62fd14e4388f232aaa0c9e0ae27a0c9aa8e34a1e7e0d28321e5625c87459151fa8a838cd529485ff5524256a571928e55547418811447156d04ef1b)
(br 85
(k 7 13 0xef2f1faa1a5f1d43c978c7a1a2651ce414a7fc6eaa14e63d5486d06721fec73dec627277518ff1dc2b49d304eea707fa0c77aaa3a9cb1e8629cf731e265326a4d4ffa793118e3b9175556877879514c48994e418eec18e96326a76abf4318f130eea39cd5c2072f206ffab94e44dee4bc4bdfe8363aec4565e7e8a330672071b59daa0a2b393f5ee53898bf43fcbd8f23)
(k 7 11 0x1843bb0431a1691894a730b21a8ebfed6790c23fe423fd8355176146ff908bb28c91a16831dd831911331ca198d762047fa5e6323697a167f9dd061dd47411365188f7b94e43d0e4e4c78592124260a8dfeed081276064d84eb044e9217f9411e502ad25e4bd02b541851ced3fcce379a546cf))))
(br 97
(k 7 9 0x2953955440c3c7f9318dbf41dd2a1c537458751a43a8d33944a8c4dd160d29d438a1a36831fe8d9c51204d438ef430ee257414392745c6c47487c6c9a9ba3d02ad1314a8714389bcc47103ba8cd3414489b826ab471a0a749507f9ba3d02f3)
(br 103
(k 6 9 0x539122256a1d552fd1414d96af3121768b5504ed348459d552a316a21d4e0834ed04b540ab40ef355584daa4ab28e8219ca90cea3458ff10f3baac478e29ba26a97684fce68713a8b11b3aa554ec1)
(k 7 11 0x8386b047e8859fe951433ba1d82a71e238a724849cbc5fa42cff0ee8760bb4272ed7e941798a7568ed0ed8ea1e8f0ed3ba8c0de71a0bcd520ee13a469c682f31414e8795a4f150516ad408ab9ff352aa9c90d798115663bcd4fb4111a9c88d8e84de467526e93a055a8b050cee87528ff4e848ceaad45a9c2aa718e88f1dc878783cc75395287746bb582ab))))
(br 103
(br 120
(k 7 13 0xab1729b043d57353b4a61d4e649a9c0933aad4a71272b86a3c08345a1562a30769dd56588b1539171262251e51ad4b1162a3a9cea2d4a7232b1051a256a09e8b5894f3914653d1d06fd0ee4d8835889b24e83272879dd562349c94741a2c955189310e49cac5189ac6d4749c3c5acde49a8e10ab19a9da8309ca1e534ac779a887cd6327553b045061a1826f0fa3f50d45ac5362c444ad546f3)
(br 135
(br 96
(k 6 8 0x8326c55d0d559dc418ee0def34d8a9172559dd2651d04a395746cb9498ab20c5597293136519061e4388f27749c36d6a70b94d88d46d4620ca726ca19439c9dd56ed)
(k 7 11 0x712c42c54f3f07330cf24d4939f9412c61a505214e89924d5624c29a6c418b53baad02ad0ad265362649b0794ca4c14d32ab126b53b8ab24c428671c5273f4ac3992677538c3126b529c2154eb113621c8524d4e24cef418684eceeab29c498ab90a64548e290a8ddb1b15a4e84eab4a9033a0d02b549883519150a929d0536f3))
(br 140
(k 7 10 0x2644c8995c8b931c31e76ff58bf49495655d7253b0412f1b4c8a720d4621a8360cac0ab29e62990f23aaa413d061d42e9e54e7fac5fa28c830933fe2eab09d55a9d831d0ab11b3ba5d324dc4b9433ca9c1e4c74ca0ca207953a5c264ce31cf2835883ba3c0da39a9cea3ea4c157354dd0d0ea7753a0d82ad)
(br 90
(k 7 10 0x2ac9322a8326258a8c4751e1d4673b931204b141bf45862a102ab31e62ad04993947a24499dcea28c9887723d0258bf50628c8f14665798770e61d526a90ab3b92616d1e5453f41a055b370679c93914e7542833ce4499872b22a834c9391072b5184191e9928de61262ac9724cee24d4e511564988da4c9b9568f8993b41a055b41)
(k 7 10 0x98bf4c111e51982264c14d8c13b9db3926222d621fe7760c7454531ab89b31d620279b526a76083ca651711ec340ab4608a306714c773890d20c298ee6740a6486ac24d8eec19c83891b288f27709353a2e434eec108322e8f0f2778696122f0d9ca055b41)))))
(br 99
(br 86
(k 7 11 0x465398b94e14e7986bc45a5162cc39a9c265fe838c88ba2ca778ac4538a73a81de72a75289d26c4e9f4b522d0213559a2c45a9d6248c505029b07d8c8794d4ffa093950e46a711b50ebe97902545410e234da64658521505fe831027f9dd32ab)
(br 126
(k 7 10 0x2a4991fe26526b11261c54a106791392991e8b0ff4c8798ec65629702e4cf31498a714e9308c9350e10e6749a0d62b514e20ca71122764399d069358822ced29ccf3914ebb52bc44b91641976106b14288108349ac4ce4dc7fd5491a6c3b92319d4e48cff3b506246835dc6532ab)
(k 6 9 0x8315549a3d62b50b19caac2c506162838c88f26c7f88958a0d6a22b610b1bddff192724663a771158ea6d563fcb51da504a0ad5fe204719caae3699)))
(br 83
(br 97
(k 6 9 0xee13aa913a479e61e1e4b155ab4988ab1e5622533148490aa43fcab2568ea3cad3cac632fd2aa1dd5a0ee991322652f2b152ad8c89fa9e568618ca5699156768a38cac61f1b)
(k 7 12 0x304a51265190a214215fe837e9821478da4c8d9830b8788d982ff0879cc2c9cc5de2b108710f0f10ef160aec8ca1e9c858ce4afc3d0a2e478842c7632b12edfa1dc3acf4995688c86956a3c7721e43c751e4788758ca2c9358855c2cd76331d43c19541ae8f11fce487c6d0a4eacd82ab))
(br 97
(k 6 9 0x589322c51e2c5471b0bb1fa7946d56544a0c6d6a264b11e424258cae331b4bbfc438993b8b52ac4088ca0d6238a5dfa20cab1620eeb540a1d5a13a4cd04b526a598b33fc3de6f7)
(br 93
(k 6 10 0x2650e4b80b5409335147aadfa2068ba3d82ff1e645d8225c5aa3d32182505e6770c12648116a8391891c5e261034179a3d56f7)
(k 7 11 0x10a815a95aab3b415628d06870f1465da978d91d15652843a0c9758c6421d06f17e88caad8227af107f4392e8baacb556bfc8b8b12d5fe798ff21c8f1fe9c8711fe76ac4478ff9ba063afd22e4c56a25e8ca2d1758ab4409fe7687fccc7fc5ced438ff45ced47b0445a2e2056a0e260cd43f8714e49aa151e81a0bcd56f7)))))))
(br 137
(br 129
(br 91
(k 7 12 0x2c4c18bc74afa2ebb1761cc8156aac4c5378b937af87e937a6c5e7e2b456a3ca7678932ec894acad97c144793f1026f5d8ab28f3756962b503f5366f29a9fa3e2e2265e49c7ec5d2f56bc467a5e0b52659f2f8e8991024bde28b56afc234794789b23c7f5f81ced7430f14fd6220a3c68e6760d354e0e699204b59e447ac42066294bc56a29d1d0f2f1156a6c8418d364986347b05db0f)
(k 7 10 0x14f559fb1726e2b4bb9394ebf0479271722eab7e88f26c78a4c22abf4c86729e4c9fd5aab97b1c264ce5398e156ad12651c3cbf9782b52624d4f050c798ad42055aab2fdfa43c8ca1e41a8c8baac41afc24e3224e0a20c9387a9d82cf))
(br 73
(br 103
(k 7 10 0x10f1130516e8293943d5620d3916f0f16e8dcac29bcc8b90f0bf375b90f52ccead5aa04538798784f15b4129d1755b04428a9568b5798a9225fa11e5598f3926e87c6c2a61ef3988991330f9088bd05391418d94b4de727ead49c9fa2d55b050ce2b6365bc3d0365)
(br 99
(k 7 10 0x107570b12665e2d51f1b05dc5d47a78a728e831625a956679f833c642c56a4ca0c2ace2295e3499795720a7891d5acbc5a9e31747bf44fc8f8e85aa3d76b704e54d58ad51e11ea0962b511e97bc51228258aacf19e837aad0508f5aa0a8102e4a69982847a656a20440a0c7155d0441449e92b547ac69ef3)
(br 91
(br 135
(k 7 12 0x2626088f5a8b51e53229af13054e27af127ac176a144c96a59bcc5a9da538b5408b53b48f318a6bb566b10c63ca6226493ad5020c659932539da7910246c9b23cc6b55892912a47a64a73b447aad8220482a9c22652ed78d241e2b53b5122d5020b33ca9ced10223cc6b5589212044798d3365)
(k 7 11 0x3cc5596a4e8f33c855a16af171052ae725d84e55148502ab56859916ab79855ce42d4ab47aec55ab44a50d5a8609032955bce2f4f0ab9c8ab1574d5d8a6ad414c5a97d02ab568b2aacf11e2a4ad5e62d44daac55ce45351ebb0815a847a0556ad10d5a88f1025f559e2f38bcfc55898902b53c4be2ad1e474ad23d6215af10819bad458966970c12063a5d88156aae932f))
(k 3 4 0x56acc478ab60a1ea7))))
(br 171
(k 7 12 0x2c4a0a04ed48dfa3b582ab25c5886f27a1da8f6095b172470f55a9c25e56c2c4195b233cd624bc7e9e66f55b1c29dee2253d3dde65d8f30e645cf64b97e9e1bc1ccab3395a37a9c2b4f65197e7e2ac518bb4b97e5e30455ab45a956bb4783c5da46d6aa30e6558c68f14639a9c55941378b1305da07328d4cab53ace1eb7)
(br 103
(k 6 7 0x5b9474116260a9c29cf24750f3284dc3cada0aac5590211eab29d8229ca358b4c2666223d0218e8914e47cad62b5)
(k 7 10 0x29cc714e45c4bcbcf363ac4a09393f48dc3d4e2370f2727e9e67f1828da9c2b479d0502465622731760a3dee53c91cfc589e226481a0cbd8eab1da4c8992053653887a048ca1eb14b9410bb2b6828113f43d4e2ed1e20536c155826d333108f9595a8110f17d464794eb15a85596a29b29768ab53c3c538b540ab423d16379295abcde2b7)))))
(br 134
(br 73
(br 83
(br 96
(k 6 10 0x8eaac474ad559a7173fc8d8ad9ba328292b7888dcada6cf22e4ae7652434883369410d2f142961524f3658d869077339c4958de589b495a9e19cde276a9a2f194ad62791564a8ab59a16af0f)
(k 7 9 0x8bc14d32769f9a70f0ad8b917828b34fcd387ac48bbc49ba466987948c3fe57195889fc9cada571722ecf78bf4568ad15ab731e7e18eb13c51e4dc56d04829c495bc59e2a4791325491733cf3312c27114745eb6b114745ccfadbc61f1b))
(br 89
(k 6 10 0xc313a4292e3ccfe1e6f147c5c478fd3ce6e46c8bbce9ec70f1131ad9e4a9ce43cc6c1e6aec130d6f0f0ad55860c65faff)
(k 7 12 0x1e6ab2d45c9325ac3c4650593a2ecf31c33e362dc40982cf5691b878b5186a9c3cc715a8db3c2595a6798f179c87926458902b516acf0b15ab1de61e41e70f3ca6458ad48da72c715a265e6cf4d87e899609e6cf236264b579b1d07371fe136589574cc3c970812c51eb55b8830798b986829a62056a78ce434d1e2830f34ecb1b0b969878a0c5691f375abcd9f2b)))
(br 66
(br 171
(k 7 10 0x25d662cc8ba3d8e21eb30ad91b1d4eb1060bfd662665d85dccd82ff11d3fd1759bdd1e0b38ba3c29f17609bc46e6a91c3d4eab16a22cb54788e9e62b6a09e4c1879bd66166ab3c4518ab59c3d4eb716a6986f26458ad4609628b4ad063c4b50b58e95b370d35acad1e45d1b1065acdc399062c5470f22e8d8a395bc44ac8b58887a573560b4d4ecf)
(br 157
(k 6 9 0x2acc318655bdc59856acd56ff08f2cd621feb355b1c43cff6090f61869a3246e1eb30ad91a32c758a9c49c618f35acad061823c92ba0b4c3cd1b9bad495bc51e237375048d8d360c3d4ecf)
(br 83
(k 6 9 0x9910f5599f1b1c45b8fd4e51746d9ef111b2b49955841c3cd3236f167b0443e3248d0f3c55a1539b9e3271670f16a78c5e7216f5f2ac3c55b1743c87a9e56b3e36b1)
(k 7 11 0x30c55b1c304ada19e6cf24667861adccf938cf7b9fe30e1e15a79adc3ccad5ab3c3fe663cdee2b59eab0cf788ab16a55ab50258b0e6e8f040bdcc755879bc4b5282995b94143c3cd02d32368bbc59e9b12e69a36799fe1393cd1747bdc45d357bc3cff5584bbdc7ebfd86102ab1870f24e30e1e2b4f32b70f8bbc56eb3))))
(br 59
(br 157
(k 7 13 0x16b415414194151afc538ff599053c58e182309465047930506990439cc8360a9d7ea518e53dee2b410305465418da6429e4e7bb057e26440ab42654ec187860ab5feab0a77b87bce4415195053220d3729d5b1b11b4c9eef35fb0c3cc41986ad9ba561869918620506ad0834cb044c952f35f8fd21e46cfd546323fe82992822b4838ca1e69b054ecf)
(br 96
(k 6 9 0x1273cd7ea50991418ba05ee46c46d32f35f943474ad7faac2ecf38b9fe1e7177884d96717264a1a9e1e1ff1d43cf35fadc699e20f34dbc4bf5b95a22e81265561070f21e5f95669c6d4ecf)
(k 7 13 0x1866797452bcc5594afd23a8785a956cf2fe362acbf79a642374116e4c9e61e166559865b99f1b0b39cc5e0a33da671047a1e15ab38b8992831779aacc37b87eaadfe1179caacb513755ab59e16717264a0aac8bc14b55b90f49c87adc504f2f314161861a6461ab59e265e71b5fa0430c9998655ade4e28ec328e879e6b70a7a39e6cf8d8cf0812edfa187372ce72204b328e998ff3779ade2ef1)))
(k 7 11 0x30c51b3cc7093a6eab25679b4c55bc59e294ad3c58e8f1822ad8eb30c74c887d84fd308958c756d0456c14e22ac69b3d82a7106538cf49cf19c88b137679868919e61a3cad282998d8408f74de3695b0c91a5648e829979867a2c9b8ab2a4a541a6445a9d82bf))))
(br 129
(br 96
(k 6 10 0x2ec14a6f24e1e295fe3fd0f55a9c7f94e49d3710645a9d56bf12345c8b94eff8e87fa9d7626f1729e1eb723a11d21f35ab9fe9953d7e126ad22e9986f3fc41976871d10649c3d4e4cc53d3e56cf)
(br 126
(k 7 10 0x1213c4b115645d625d986157213c41e566b153bfc9b9264dd5629e9b29ea71e258a3e2e1434ca9dfec722e5997d1335357e6e2d656b7090a65fe24699558116ad9ba656e1332761afc538b52c43083aa2d62a72fe3a2c55acf)
(k 7 11 0xc72acff055a657e4789a9fe9911eb153b3c4491d2ecad99887a14ad0cf589754e1ff1d2b50f2ec2ed1a28c8b5fa247fa1e734c895a64f114eb15a8ad29c2fd2b4dc3995a5da9e6290a644790f2cc8f9b92b2b49f8f30f53ac69ab7)))
(br 157
(br 95
(k 6 9 0x30d1246c67986f134a8c61853b3cc3289e2ad18e7f84a8c6518ed3fd0677978ff31c1fe7728ab44d4ef0f8da6429dfe504a721f4f55869bfd9ec1)
(br 83
(k 7 10 0x1564ecd59f0f3fc63ac4166b17f8ff26a58b3d5a163350a6a664258bb61f1b0cf2a499908ab14ac73fc8eb3cc23fc599fe22f1d2b58e8558bf42b55629eab24e1e7f8ab20c8db4c9585d8784d4daab56a4d9ec1)
(k 7 11 0x11b30c618ad499dab3182418fd23d762c44291f1b1725594a58bf458ab48b8ad55b0566ff1fa56852841bf5631d2ec58ab51e1562156252bf458ab566c71821514c986609dcc75688bc74559062c4c19bab51e3b4478ff41ab449b0656cf)))
(br 164
(br 96
(k 7 12 0xff59a9c2cdee1bd2343cff53aac2ce1eb704cbfd7e45cbf0de4d48a4d532f723a56834dee8f3a94a4cbfd564ac8baeca7c3d6e25487a3a20cba9d13653ab4958f787a659e77079598ff53827b4f879e42ed32ab5b87d174539d41d54e7921e95a659e93)
(k 7 11 0x294b9112a30bb43ec25cadc5585da9512fd1fa46cb716efd95a1e5d8ff48c95bf51b23a959772fa8a6429d8655855946619670f132bb5ba142ad0a2ac3ba95fa3b442a9c4d94ebb5b89eb0d5a0bb7fa1eab1facf10ab75c85fa94c3146cf11726e59bb61eb744bc415ab731d1e3fc45adc7fc6d4e1fe7bcbc568f787adc5b9ff1b59878c5c3cc3c478a8ade5659cbc639fe87c6d26b1))
(br 66
(k 7 12 0x3052a5cadc132ab3fd8e831722acc230cb7789372dd8213756adc4195ac758a3c618f25c8ed5884d4ed55a3dee1ee8b90656ac58e10656bc4c1172418ad9bac5fe0b1568793061f370ed7898295030d0433c5e1eb95bacc42d8e123505fa990b730c6388745c8dfab1176c17b8b13c44fcad4ad62fd11d559a6c18b810b57d67353b55661c6c3dc779897216679788a32cd62b7156174935bb061ea7)
(k 7 12 0x16e26e8f20cb967cac2e56eb318e6791b87a9c6798e5b8b733e562b43cadd661330f07987adc54ab54e5112b29d4626aa6cdcbb5b92b7e8c32dd5af10c74190f0797fbf4338f2b72b5662b4c715b170f242d538dc3d4eb11375992b0fa254f2b35b90f20c23e2ea7cad9e1a637c5ca9894cf49ba9f35858b18bc3c2ad5a8e9359593587b3d4ec1))))))))
(br 95
(br 134
(br 136
(br 123
(br 90
(k 6 10 0x938f396a6a91099a489f5c83cd02b92559e205762dcbd53d44244f6478bb28e834c92d79984899e669856a7d660834fab45ca661675)
(br 74
(k 6 9 0x1772d85d0c55c4cf30bb4c9e62ee322accf2dc993ce5b4f09f2668689a9c1fc9d938998f8998c8b73cc569e6810f330a665ac3)
(k 7 12 0x1a5713cc5c94154b3c2e65a172f3a0aac49cf3106a19e70b96a645c92744c5cc2c5c9fc29c45ae6169b4cd1430d3a50d1310653cb5194c82ad3275132a490689d1ca585b89d5589d4c93f13a0a5af33e841a269930ca756cd42750b464ad4c881244992b58626626232912654ea5)))
(br 103
(br 90
(k 6 10 0x26422632a7ca34092a4c984a194679a262e5198f856a0ca7116b9859d49591f13327a4879538812662611422a3a692f52a08a6923e9a9a679a044c877479d57351)
(k 7 11 0x9d1474c87920427c9a99418206827d27ea3a66261e228f133cea27d265720fa9d1e44653ab90fa5c95a811e644cb92267f958b9458b73ba648b350519f4ad408a0c4c8ca9d5213e479f447a2c56a9d7229ca194385a0c2ca8c4b8eef328f134c9d44b68e798a8c9e1642ca344d4e23e95d0d133cc4b4f1a1a2679a7493a86899e70ba789923a4cc658695))
(br 143
(k 7 11 0x33a944ace45292af31462e55a4e5322642a4994197341799d41024aa7d6a232568675c9d491a26419e64d027e8e4d3390e954caec2e4d23cd3228c992b5561954a232a0a7c56aac3c5722ac6141a262e45cbc5e699232c39a8ab2f421c8ec9ed28cb0d2a9d21643a462657a305191824a95f85c4c339fb234f8c112a9923a898fd91ab5562828ca44528614aa6586a7)
(k 7 11 0xff132898b510f2316621e462d421d2a99a3a7c31caa3191953aae4e49c18d332b7faec2e42997299a19e62629989828ece0993aab43ace6861d453a94bd1460ea63a1a64c3a3cb5fe30c13e835a8834c9d420d32bb0b5a58b5a28752d4a72a2c356d9c2acea09f98d7cf15383a9e4f14c8755ac4c568995d81d4b5b8a7cbb4c64609f3d9d5350eb3978d3e4f0b))))
(br 94
(br 126
(k 7 12 0x13748d4e4ac7b5aa243fcf39b87b94e5cd1cff9593731c3fae4a791a641e71b4ac0fe839bc8d134108925444ad6162249509544ad59f31049d1f3fa6420d4e791d6161e737095a3c9c4cc7d9ef107fd456aa092349cfe24679ad4f18f89930c1066916e3da629544ad6162dc9930c9b937949472de92b5505ee91)
(k 7 11 0x33c9d1070b2a48599e42ca791a6c0facf0eaa75492242ccf27532264919ca8c26e85ce5120df134ad234c8b91398292a42d6a8919e999890b132cf788b52644a8b544ce522b715278905488a91ee8aa242dc6f44ce68227ca51a62961691044ce66ea9618a92444d89b3d89b5ba256a5041131b9bc2c26d12245413c4ff1f04dc6d1fb58a926e8e4c4f15bb3c4d8a91fc9b2de820fe9b48bdd32f3))
(br 143
(br 96
(k 7 12 0x54a9c53aac54b3c27405189a74fb410fa56a9d5622c2269d229f4a767851cdd130b2a72e41f4b94e95533350409dd9e176f30836789f5d94e4d26aa39523f9dd3295143a4895a6c3f976954c90b106ab21c43a7c3f9dc4d88739a554ea5)
(br 121
(k 7 10 0x9510278b3c9c95aab0ad6783ece4ad55d044a8f734828d1269528613c48167ad45055220d370fe95408449eea926e2e8a50ee95569fcfd48b0c5a87f1e43f96c774a81fcee5c9fa9114a5a92d2d4b20d2b55c986a2152770c6549a4339ee3baac2d89a1d4ee7fa08ab2822e66a630b99abf49b09a1d4a53b9fc1463ba2672968611d41dec2899aa55e299)
(br 126
(k 7 11 0x2944a956b90a79a9232c7354f9355d8b9172691fc44e6a95a3831bfd2314ec395a64545fe2d616166954648f28c994f89923656a9d5612a7f3dc1d465aa89529632a761a44272894c8a314628d329512a28cd30b4f8a54d55628e29e6a95112b505592a839aa659ef1)
(br 141
(k 7 11 0x2d4419669f272ab226cf10248b0c2a53b42d3e2049112a53aa5865588112aa967a8c14e692048ca16f14f877152a70d243a444aa058627448a9c5c93a53c2d5629cb944c8996a61a059ead1521e24aa768328d3e152a3679192a42276ba89e335137415585592a2547752a0cb18eea3858955046114e4aaa58699)
(k 7 12 0x9f14e4ab0c1fd32ab14e6791316a52cdca714e95859a44493a27cc3264ab8a9131869513e6195667d4419e859de269b97341408a70874a93f53b0c538693faad2242c1dcea53aade204caacc33fa0c8595667c4c30c85aad2278a9c5a8f76192227cab14f0b78a5672ad)))))
(br 59
(br 150
(k 7 13 0x244f10918a99e246169916e5285b94b0b4c86b1867f2eccf3dd0b409e2ad053aacc393a1642d4633c858a553a44f15b86199e7f22ab7048bfe86186b79bc2d33390b73594e132b7a385693337858997b8ad2659f1b040ab4fa0fead0ad9ba24294ad7ba45860cf3de567f26f0b0f12461667add32f309f51dfe879e62a6a1adcd3539760d38283ea04619aa74990de1e4811866a79a559ec1)
(br 164
(k 7 13 0x1153dc3dd8727081264c333cfe698f793ce4a084e8fe918a90f49c939e34320a78c4d4e099276870f1031367adc3dca3b3e2616e61a44f193bf41fcb74c87d0637ba6626f328e51e6e27679a7c4c902ab0917eb0dee0993094778bf4274f3788733cd02b70b7449724e502d367c6c226a512a52ca54e5d84ca7c2666aab7b879a6434e369d19434d4e2dd3240a559ec1)
(k 7 11 0x50481679ef0f0c348a83150c7a89e3271ee8aa163dccf42cc34a867986a924f0b538bb29d0b51ce42666e14a61ab45566e998584ca0c9b932c37b8ad15a731322b552c334d9f1b141678cf1522455af7618678957baa4679ee7f2364de530b4cbcc879e65d89f2ac2a47f41a65ee12ad353879aa5192321fd3253cd42555253b4d9ec1)))
(br 52
(br 150
(k 7 11 0x913c4990c37b8c7858f733d02ad16e788f167881166b77b94316e61932409e33785ce478848ab4999b88112a6f67861902ad26448addef1b061933378584cbc42555a8167856a045a84ad243fab5864ca45eef31724de162dc859a69f53822ca74ec159ec1)
(k 7 11 0x2055142ccf49c93bdc858c37b8cf42d473909f2d4a730d5a4d4a54c82a5069f106ab1522455ac37b8611325c8a334d2af127256a059f1b132133374a6162d4a5236c30c25ca65ee0a937d0495bc44a56a8167bcc5c843c6d27858ab27c29506997b8459959e1fca919e52b4d4ec1))
(br 96
(k 5 7 0x43c7faec7fa9c2648b3ce6f0b13a13a4d9f48b40932cf)
(br 121
(k 6 9 0x6194a8906996ec3878c32cc5aa7dee9111b4adee2866996e2dd5ac387859b0cb5216ad9ba04136a7c6c18d064acadee26c6312ab7878cf3dc63c2e6e99)
(k 7 10 0x1fd030f156678a761c9c9bc2c30cfe5d94e51e4e7b8f785d0c1fc56a9d2249d2b43c859eead40843cff1529c2e502f71164fc2d3226412b5330cd353a4412af742cfe67a0672b728e2454e2656708330d5a20cc34ccde1608155ab4b710b41986997b89918669a059f1b))))))))
(br 140
(br 136
(br 74
(br 118
(k 5 7 0x5587147c750f030ad6621ef3155a6450d315d8cf2de5619e9787ae4478f64c92ef1)
(br 97
(k 6 8 0x1069d87c2c3fd1b53821e1f3512238c753b1f1224c88da44993b92d5153d34b3c274c62b59e0919aab47b55855d448798532f7)
(k 7 11 0x24ebb26a8d95af713e5593513187d161647c4fc9d7626ac926464932ff13231adc4d6a6ab7b8a2a6b132570367d3c12e692657629a9a9843088ed0cd35167ad451a064f6461470f4acfa0f6cf0b23fcab9aab4878b727dee2bf2d4d59f1ba1889b3c40ca387c2cf72162ac997b96e621569ec3c789fe55c752328e3ea7)))
(br 90
(k 6 9 0x9f5384fa9dfe78c2cf709f1d55234d133fc9abc522cf07bbfc7fb3cea29ccf3c8b733d221e2754cab41ee1629c46aec8f9ee859d442d4d4cbb53e0ba7d3b447932569d59eb9)
(br 82
(k 7 11 0x3b98e35966bb09d858c75d9355153f10669c3ca198ebb7ba6447d3a2ac4ea65eec32169e8ab7b8c38f94347d8ea71523b9661233de3a87aa51e13f4f5ef1d24ebaa5b0f559236391d10e61cad0f78bb4968c75d92d4d5ee3dd862872d4d47f8ab63cf54ead)
(br 154
(br 58
(k 7 11 0xa7053973434f8a1d5ca755c7c17225d3204f41d0cd353c3d3e25d930b17212ea91dc5ca7d4f3e838a44a92e5160fe549a67725d32143b394347ed70f11b54ab54ecf19e44cb35589933cab156c93e8ab1928b13ea710689a655af7)
(k 7 10 0x50e1e1670f858992744cab5eeb7029d3b0f8584394e9d8f87f93a997bb0c132549730f4acfa186912655a2b41dc638794f959f53acf1925d847a7aa90c2996789910f324e2a92b5ee1f460aac4acfacf0fac910e08343c3e168f90f2b4bb7ba644c9923dd5a38b0d3a55))
(k 5 6 0x4caec29c9987c2c4e8b94f8b9558bb27d32f71434c5522a454b24fa3244cc3d72cf)))))
(br 129
(br 126
(k 7 11 0xa52d45296aff1411fd6e8f89f264b526f417fc5447d862633713e6186755c7e46246a19d4a515691c549ba87291639e8aba1c7dfea711f558c127b1f919414f51f1832714f2b7faec174539bcb716f299f8554c9559ff4d4745aca63e2d4bb11e78a8a3fe871d3264ecf)
(br 96
(k 7 14 0x951f45284f93335919571f1372de6a52a0a4dceb0b12725532bb2ae08d559524e8995c8754ad0f324fa1d55b570fab79a92a1564e9728b82b3c569293e8cf286ff15a2accfab82e59e6b156ada1cd4ea4a8ab2dc4a8ab56d0d4a04d554ad9fb3e0aa7)
(br 91
(k 7 10 0x1330521e43c56bfd1243cff1522a56932476524a6d615a7355a9c1e24ea64ab87844d744d516ad7fc2c788954e95622516474c922b0f14ead399312b4913c56acf1378a84ac2c56987154e88296a7d16a9e8ff8aab461894c9d3798a554e29c5d0c93e853a455a7312256ad59f4d)
(k 6 9 0xc90a7639930b0a752bfc7f84ca263e3fd4e3fcc785a7c3f89d8f864a748b266165d8b1c2ca50712461678bfd4eab09d1326721c3997255a9e6a6489d1c4455325aa45fecf))))
(br 143
(br 96
(k 6 9 0x4c8ee51b3cf715646d9e50dfe1faab91a9c4f8ab27e865989f14fb1a86ab14ecf3bcd429d3e20c731324f9359e9513213e2ac9f268ef4348d4ea5)
(br 126
(br 97
(k 5 7 0x48d23152d49094e29522ad1228d91d529c43fd5a48cff4c8f70df1b4a450d4e67bfd2295)
(k 7 12 0x2d4988a578bb44c976484b1bc5da9f0f72953212a52d0d4e50d3176aac294b59b8ad19e7a2d463bb48997889254ad0a5769c566112992d4ed29c3195677518a513e529322d699448ab53d444494e910a75591d52bc686ff0ed4a96a53425de32f16b1da1b3c254b50ad2647152956a7a88c9264710b94f95d55a449b23))
(br 86
(br 141
(k 6 10 0x55a2c991fea730c2ad4e4c8690b63b9c586952d44ca944c9fe3250e1734129c4593253c853e27448a9d561cca36783ba24678893b9c47b8874493a9161cd421c53aaccf388ab295220e63ba458715)
(k 7 13 0x32496cd44f87555a2c1d4897fa46992d4678832e4ab325165a8ff48d33150cf2ae6a8a833cab87cd4a514b150a7aae2b5126a528c913245aac3bb3e2b41388b52642766a8a8997fb0c4aa2aab15618eab538a73dd86a54885c94e6789129d56619333526a30e2ac913253a964229c29d2a52aade343))
(br 141
(k 7 11 0xff33cab2766493e55acc679922d43ba951213aa538b0c5296a2accf5352a13e61a24a79a90b27cab09f44b0ceea321e2ad0b3fc85a2a484f19a87bcd556454b5255fe52d8d06033bfd1253a54549dd460eaa90c2455529514a224f79a9c58699)
(k 6 9 0x64cdc1e2952e5da9716a2a44eae5da3b4951da715286f27d92559dc155fe768aaa8c489fe76d8e422444ba86ff0e24ac744f98e18c9f1dcc24ad8e5a5543b4b1bfd0651a5e2a99)))))
(br 150
(br 96
(k 5 7 0x6b43c1ae5250dfea71febb15a1dcea4ab3c458d350d3f0b)
(br 141
(k 7 13 0x1e21334348a1ea707fa7d321fea7388b52b6c3186186777fa9d23150254ce915545a88328d4e59166c7b385ad9c59ceea334c5aace5e30c4f8593ba9c26a245ff672dd3e16a593ba661e16661ab4c99bc2c6493e2cd6e2b448acd560b8a7e16834c9551bd86f71a66196a34d6e0de955189f4acad92298c3d324d49aa455acf)
(br 151
(k 7 10 0xb512eed0c9769dc2456a1fced42ccf4badc3fd213c5da2430f6790f0a320cb2ff5d89527cb71fe789dc4fb1c2ece23fe4248955255e2590ee638f14f9f616990998583fd330b9084cc2ccf4884cc2de2ad)
(k 7 10 0x14a911563de6b0f26a559355c899639e30b1ee31c778590b78bfc54e4e14e67a446795af17f890cd61e1dc3b8ff45ab45c9fe9f0ee4f9729115af185818ce3152d4264e21869930a540c30f6789576861a462a3c5374fd0f859dc5a861a44614a9a69ab7))))
(br 157
(k 7 12 0xde9f324a514ab53b43fe2a20aa58599e76a64858b52662a2ec87b3c90c2c1c5372c890c3e6a639ff15a1ab42654e53d3713e6b14a122992b4717fa9e2a30c38a94879fe52a64619fe30e6a29d4aad8589f13569a649a8e661ab59f1b0fa294ff539761ff4334d9ec11da2aaed4c8599930b82855aeccf25e90c2d5a1554ca9cb394e2966e29487cd47fd553232459d4e9bcd55b0b21e64b3e3669)
(br 96
(k 5 6 0x1f47fa9c97aec378c92ac997fbdc1f53a568452652a4ad2f15a8dcd4eacf)
(br 120
(k 5 6 0x16e7eca4bb10f5b9facf05292b0f5b9274bc61cadfaed)
(k 7 11 0x1125c97444992a30449754d4f992b70955c90533d12fd13e7b89f20d124a89f359534bcb29911233cc37b89bbfccf2de2a22a7ecdd2b4bdda176a52b41d53252a3c568bb3b54ab3a08ff26f531db2fa89c42ee5e11ba7933151faa70fd4f932f77f856a3653dff1514394a9d6e14f1b0fd46d4eff1fa264ad8dbdd8626446d0569adc5b951456862de2626b1b61ab47f8d330e3689bf59e91))))))))
(br 92
(br 143
(br 121
(k 6 11 0x3dc9bcd47bc54304fdaa825c836793e55d066a13e55d062a7d1371dc979a9350c63bd062a990f731897678973dd3eb5)
(br 103
(k 7 13 0xc9444559365da6425c4093e31a0cab9a9352062a2ec38c553220cab53873454635aab49ba8e5d898a22832ed6a6494323c9b8994b9553f15639c6c5389f18e8e67aabf42342d8ef419a81de6a990ea9aa9c94bb6aac1)
(br 85
(k 6 8 0xad15a7e9da9526e264c12b54f350ed64a4697c5448cfe265762af31305da1dafd7b83b52332bf49aab49ab054f55)
(k 7 14 0x262fd1fabd05968eaaa8d7a2b476a8d930b097a6a8ad045dad449e22ed5191125f1523691a1e46eab354c8889d43aa2ca712354c544e8ea3181cc6728a74aa9d516282aa98d325a8a953cd55a1db551da15b419394f35608455354597a3c48a92b554ca244caec60a9c8883dcc35598bb5fa9f))))
(br 94
(br 152
(k 6 9 0x990ca82adc829051e745a0c2c7996e4cb3c2de8e95a1e2dc85a8efdaa8ea3f60aa728aaa93288827d13552aa957e8a0aaa78a7ca2b256eed)
(k 7 12 0x11aa0c550512a283478aa0a9f112679ee76b244be2a90bcc516525062a33ca782d2448497a43153c56e7992328b2f88cf43f99e3cdee2823fadc5b9fb0b0504c238c556ef745823715415124551ab70a399642fd5382a2559786525652b72a2fd76882ca4678fe6394e3b4b3154cd5442ced29d4614f21253050614f86f48c556e42ccf3dde619279d16227d))
(br 136
(k 7 11 0xa72ec3e96acf28a07da0992cf9a93419f413266a9d28e95a5eed0991d53e799562ad237b8c95047e9a6b5679474bd2312a3ecaddb490a720d9e7b8a2906f7918a2a2ced978f70cf95bb51e25ecf0f33268af73ecf429cb55d95f2833f0b72653a325453ac9e1609d154759a875a2d04b56781d683452d5ee0b733ccb450ea4c8fd67ad5db31)
(br 129
(k 6 9 0x4544caeca7132608ce9394eed176539daab0c18287f0ff2f8a93545493a1f295389387f97cd4309832925f3176adc609fa20a19e6aad26ac13f64e0ed979cd6ecf)
(k 7 10 0x1fac90c118c5dcbe4e534994145dcbdfa9f1827ea5eab1eef30989c6862b4f346c22b066a26a99305a626f351232f0615a9db317eb3c4c8fa1f4939123fd062a252654154e1946093a9f13255c3ca6956c97684eb251514e4893b051941f69e76a559eb7)))))
(br 86
(br 143
(br 103
(k 6 9 0x1064f8ea4dc7755cd42c281a0c544e84e9de6e5d95699051982759b84f9ce362451155a9c445329ba364dd02b5)
(k 7 12 0x116752944e88fa794a27e8318c8d9e24553a774cbcc788a318c4798e78a2c45a6512454325419a82890254d062a8b26a8aa653a236a953a7c3f82cc7749cc7a0cd5154e83bc2c31e6a8e85518d929d0a0cd515409fd160f752d4463aec78a82751419aa749393731c7749e83154c8a1a37354449f0717e8ff2326a88c2d4eab))
(k 7 11 0x53a7c5da2a4d5eeab132f30818aadca194129cb59891e3f448adcfacf1565b8f32ad764d497cf42d5419fcc61627cab324952944c9933513e5bad5ee23d3146c951414789d9884fec28dd04fa274ab53cd49896147ad59f110a7cbc9398ebb29d5625f155b93526a992d42749955adc5b8a1cd4b755a9d9f03))
(br 152
(br 94
(k 7 9 0x28cb71e6519d45196e4ca9c4b9224cb3ced19e2dd6a2dc78a654e1565b93efd0f15bb2425e9f78a65da950cf5384dd4eed3d8b54c9e65049b90fa2a9c648fdaabb422d4e3f5da9519e22d4e4ec1429c39b3e6e85ad56e89)
(br 129
(k 6 9 0x991464ca7425532bb13293bb4a70992ee5eab12a2ac9bca54e4dc4ccbddab70b52d6a9d05461f49543d32156fd5384ecbc9f87d2553aa31324aaad6ecf)
(k 7 12 0x9f33cb720a990fd6796eb51fa2456e1d5054c9f433c78add4e2dc115fa5bb3d6a26478adc559e2fd76a542544aaaccf7e9e628335554b51f44f8fd76a55320ed4f956a326a76a643c53e559372ad9efd0954cbccef1f0f729c54b3c0b32ae82f779a74c99a8993268a5a85a9925b3b52b11)))
(br 74
(br 164
(k 7 14 0xa38c19bb3c23d1f3cbdc679927889d3dc88aec5ba2264b3d1e3cc5eadd663f4c113e455569913588982c93c63f4f1357e8ab1477e8778db3cb738823a9ac6d9e55bf4b748a220f68da7cb70f63bb3d823047b2acb778a9c40840a22f72ed3229d7a29c88bdd6e2641edfa5ba442dcee814459eb5019e55adea2c93887726502788f7544b51e493a5e95bc622ed)
(k 6 9 0xab122648c95eadc33d8233e062dd7a13a7b99ec93c6227d0f133cab7e83d91678af56e13e67c7d8213ef188a9c8197aa89e22a290c0c5ebc56e16e67957033c5fa1ee8113e5bbc622ed))
(k 6 9 0xc90ed81a729f206cf0a09db2f33e0629c9d282a5121b08e29c9957ab717a1471f2f4faf319e19f3731c4fbc63e3c43c5dab733e06fd)))))))
(br 92
(br 134
(br 91
(br 105
(k 6 9 0x10b3359bdcb123682a9c44666539292f5ee3f4889fe2e14e850a742926c14459f2b11e5988519ec13e88dace2e0ef2d24c466928d8912c42db06ae8553c3c27e8b6787bc451ef3)
(br 85
(k 6 9 0x29c3e90a9309b11f134994326c82a8288c4d9e415151e234a154ead115499132cdee26d9e3049127a94a154f0f1139f894c5447bde9e4541dd323eca61ef3)
(k 7 11 0xbd14e850519230b3b8892457a9f0cf3de363dcb1a1c3c428cf5ebcc27e4e6785899e9b4c88290b2711b42c3d4e27442ac4a7089598bd89a7c5899f0f13a26d9ef337bc47b8fea789d4144ebc53e67a1e2672b256878f71a55b430b156a14678b133e5711222f347867916850674490a48af48b9627b8f367c453620a5d10f33922799c4fd1178787d4890f79a141e70b3dd2a244f342c456697)))
(br 103
(br 121
(k 7 12 0x2a4830bd1831fa0a6c9ba2695885937291372b418bd11ea91265ea6cdf0503b86f45cdd3627c970979a84ccd53e770990ea4a9bc9aa2e6e4ba6e3e0e28325c9b92e9b95bc44a4ee2827708b3baa656257374b853e6695bdc49917374db4c0938dcdd1e3f5118983c52e891114bab63e222a934e56b5)
(br 136
(k 7 13 0x177511768515a5d9d458d36135569369d42e860fe852565612a428ea9b55cb42ecea4d499a552e2ec4acad071928227e7553a2ed32368b9479384ccd4498fd41d1c264ea4aaee3e24c4284e98d2a971279aa0cd395bc45d8d39589aa7cbb23e8ca5a24e6aad23e69a6b2ba8841a648988334e569311f3b8778984b482ad1ed069f08b549a6a7020d455a8ca5669a3ceab5)
(br 126
(k 6 9 0x47c12751306aaad132989021275156ad412b1f5d91f24d2e5a8ff16260c7d071934c24e4e1273b2ae53cd453a7b478f84996a16e6b1f4f85a8934ac7d76f1)
(br 141
(k 7 10 0xb514ef10a7498935a85a9e285126994b89726c40a3c9369cac5a95644c9b4c840aad829f054c4d2e2331f44d264d4a9464d35382ac9353a1424d2d47d56994dc3c13596d44f64d532215624d48fc652611e4da04478774c8772154f350b8a6c97a898293559310950eeab9ad44989315489bcd6a29312626e930c6aba8a056aad)
(k 7 9 0x2644650538a9c9693e4c962972c69f8819691fa8aac3ba622169bd4502b504ec14d208b35102789a695414ee2ec539328334c93a52ab4285393e1766f49bc49a8bb2b51e1c54eab12b318ab27c93a4caa8309395b4eaec1)))))
(br 99
(k 7 11 0x3f48ac6c49a228fc8c215fa88bfc8ca2a2222b6372d085c6d231942a5c4b8de465270521615a851164794e758884592345cce857ebc43792e0a726d0af1888f17eaf4918d247d2e1a4755a9052d45a91f8c91941936990838ca0a5a8d2ad8d8b50992d63ef17e9191130b69ac7c8fc2ceaf10d226cad3aad6229f0499eea942e0a264b142de21ee830fd49a3c56a7d6af3)
(br 105
(k 5 8 0x2c5fa47bfc26c4bac4ab7e98223de6f71177e917889263f51143d56a7)
(br 93
(k 7 11 0x23e971ee2644b5054650b174bac405050a6f2d4ef1f4b82d5197ebfc889e67ebdd1e232850858cbf41d6331123e1d622ad1dd4eab01de870537877558f745c7884ca6d6b1f7988c8eeab3c44c9221dd02b57e8478ee53aac232758bbc44c9024647711e9b3aad6229f)
(k 7 12 0x2bb197fa3c42c7ebfe328288578a9c3f50b3fc465231722ef342a5c444fd53885a15113f4f34baf48887e885304fdaac663e23cc123efd23f117b92d23c48bf4c17f858a3cf71ee2154ec18788f8fd24ca0c7d1147bdde6ab10f3dd17479e62ac3ac64f114e7b91f42c47bdceab5888953c43dd02b57e887a0a8120a9d1e28ba55829f))))))
(br 103
(br 136
(br 140
(k 6 10 0x64cf42ed2b76d34575da256eda6ad457cea25445cea8f0b14f91e4993a4b9f593450fa0fa5ab251e97a5735)
(k 7 11 0x1454d49aa7c154759aab41551e214eebb0a92449a46ceaa8854cc68a7687b8fd33a7ca29da9718e7b8ce83085aee62959dc7995a95a3e96b50f73b88f638fd514a7cd4fa8b84b96e0e6b74793d4d545a79f6be48551077558fb3513a3ed16820fa3a87748aa33507748bf56ac90779aa562569726c95a9cca4f42dca79a8754da7b474ae8213d428fa970ea1dd3a8f26d9223d6ad3))
(br 143
(k 7 12 0x11b304ad15b4109b8674c94f3556855244ad7e89bcd58215a4fa9c2b66a770ef378dd544d5322ad4e15646cd58204ba6c775584a9dd1b358d89f1366f26a9979c3c2a96126233cbd15568851228f16154849aa4639aab63612e892b433c55e6544a8c543b91256977317ead445437a2a76a6d1e1419a9f4a8a2ab55689326c499f456a2ab57988bd545456b1526658456d456a76cd5fac9)
(br 129
(k 7 10 0x324ab2d455a9c1ee1e6481ce7ea755adc41841cf53587935558ab2dca782b041829f24c648e6b787864adc9ab05562d45aa2a9a8a7b04ad82aad1e0ef0f10563ab43b61e82b05072f055c5e324cc3e96a53cd451d6a0b641d1d4f318281deaa930f633a7d92fd)
(br 94
(k 6 9 0x11b0994dbcc264a746adc555fa122fd4d90f2456ed309b799217e81bced488214c355908ed98a6d6ec91365384f94f317e849cdf4179879d044e93653cc44da456f05)
(br 164
(br 59
(k 7 12 0x13111587cd44fd513393b2f12221467558ed15a4319c9d6490f51c879920e70f16582cfd234d69adc50556244ab8c9195a9470c24895b190c248cd437ade0a43c4d94e5b915554b54cd1da71b20a64bcc8ca6a23c9ad44e22d4c9414d34088aad4c94141f4b564c652234c9b9a6b541662fd2322aa6546535558a7cd5a6c1)
(k 7 11 0x194a0aac18d2b9a9fa29d3132b4c9a9a6113317ead41569111b559bcb50c74d9866ac912e4d94e0ab9fa3c8ba6d6e46c4dadcfd63856a3c8ba6d030513f5587d22a616488f2748ca0b3f9790f2d423e2a23e6ac908e5391e2056f05030b251e18e61246ab198d9053244bd479aad5e6048cde2ab51024891b3ea2ac9103050e255523191375a9474fe0b317e84ac649aaad8293))
(k 6 10 0x2aa98d04b5262c913349d3f98c1424e2b553415a93164927828a928e9bcd455992b7266ab1b132648a0c9cb0cd56af31355a99282a7a4d464c86aafd))))))
(br 91
(br 135
(k 7 12 0x59af45353a1dc44acd7b1517af708540e7a46c9d306522f425d66559265ed15ee1e69340cbd093a497b4f8a9f40ee9d12e939493112b197b8699f4499ac49a068f8aa645e8ab262bda2898bdc2f5564c51b29157559213c57b3d429292ad039a80c3498dca60a34c9340cbd8aa9c558b119255d2526324ab13255c5529818a0c557aed)
(br 151
(k 7 11 0x16276c44325da4eaf47899255c0c6493e98a4c499033f8ed788ed64882a249f1da2f5054eb24de32556770931f5173b52e1fda61fc3e9da970feab34d2225c2f4df054f85ec2c45a4c214deb117aed64acc948ad3266620ac9192b13b692192b13b62281855b25268f)
(br 79
(k 7 11 0x22f032162562f1107ea2aa71fa8a9ad7a22f3d88c8c4453aa7a2e7b8afa2e45d2b118ca5c3b479a24485318bd54ca22eed4abc40cb452bf3517b1503ea4e9a5ebb64e5351124659af5ee1da25526485fb550950d67d13357cca9d2c623458bb249997a25d030f1a08a798af64e3f449d362f05)
(br 71
(k 6 10 0x20a9734c828854b8588972adee8540eaa9122e99a2a7b9153dd56ad2222ad262adeef30a4c5d0a2235f2ac4e9270510a4ec5e668a893768535178c9451233d88a15eec9)
(br 159
(k 6 10 0x415371da2354e23bc44d88e7b9dac91317b9da10b5511642ab54eab34c5690548c53a451a14e91699567f0ab4297a42ced414ee444f7798232852331145a7442a8c4e9da772225ea6d926f)
(k 7 10 0x2cc459669d2c4ed29c2c4ed649e63b4a75e8b13b4a788c5c539e64c592f7286598f71eebdaa89d3dde62669d243170fa2c567273dd934f246274f74b911699032f47bc4488a9c24c77166fda4882acd7a464f188d3d2229c972ad5a7f))))))
(br 99
(br 121
(k 6 9 0x162a4859963494997b2f08b0d69320d3a5e8933dc774c9bc4c9620c92d6a2bb13d91bde223247ba528aad5268f15a2b69649e0a49de23c4b51e25ac451e0babd16a933dd069f)
(br 79
(k 6 10 0x1172d49b16a78a0aa712346c3c5128ccbd060b5a3a5e5b20c4565e4c52f5ea23234da645aa0a4f5fa09d49a0e5e23efd27b1191a3c649e2205354c56a09d97a0e062d622ad)
(k 7 10 0x56a5c88c2c7e8f1889bc8288cc6c82bf6aa12f8ca65222331122efd5da4c9e885cf5e28d891a0d324bc29cdf237eaf44bd1f4988bac48ca74b33788fcbe3611f45c5c8ba6c598fa414672aa9ea162e2156a937e89723e4ea6d5a0754165e9308ca7b458891f3dc937ec5d1ec9)))
(br 123
(br 105
(k 4 5 0x648c95597afd07f5599311)
(br 93
(k 7 11 0x4f893a3c47c6556c12569191748e3223c9f989238fbf42a7274784f91747d043f50b26d3f315a8b51fa9ec5d921458ba3c47a7c3794528b174789923d3f318c8a711a539369f09f13e9ba28ab193179ea3e47110a09329f918994b822b41939fa8f55849cfd47c5d92247114a56af3)
(k 6 9 0x2ac9f13e5155521f1955b044989ea32915593e23c8ba7d92fd16a16a9f8c84653d8ba3d931122a22ec99ea1e222ab2d488b251e45c5052688ad53ef3)))
(br 83
(k 6 11 0x1a75705e90b559085da46ab27c9316aed8cbf411a21556bba28ab698ed5ac444f89316a9f7887ebc4b55d8f112333982bb08b19dfa15b3560a375555c7c23e76aae3627c91aad830f)
(k 7 11 0x3cc769266727424e523ce3e76c6c79aec518bd24c456829ac7cb57989aa5e799dd823b49d2642653af30ee11b3576b057623f4d23c993cc1dd5682b040d647c66a241582fd119a29194a8a6c656b1120a8c9e628ac93c4b54662219c19e7a444938cd45fa60ace2e9f)))))))
(br 91
(br 135
(br 83
(k 7 10 0x214bdafa242a6499e6927111b236ab42a443c92256d532369cd7c8da8621d17a9d2494abe4662f574288dc5d26b110a15646e2e2aebe853e828a14932f52a06f968855ed7ca3a534932b0455d0a24cca183572f67af1)
(k 7 12 0x5244b4e31507bc4d2d112bdaf88123656a44c1a48388c14a97b5f0f7456728d8c145447ac423c933cbdde749a79f421526195622544b4d3a9a5715095526a65b656f726e54e92b19c8a4ca4122f72c6932d4dc949459887b93a449635f96d6de61499ca5a47bde37171475894f7b83f891286897b949292891c56297968f146d26c3))
(br 127
(k 6 10 0x1ee852571110258838c546506344a1495488512451122eb156cb44dc9ca234f2aa654652225a48a4c88a755aab08b1627d488bd45d3ed3)
(br 123
(k 7 11 0xbe38cb42f93ebd2668bd244e49127ebea70c34f89faf8a48bd2252a9122eada7949446321f4715260a9722e538f389927085489e656c5d1e0329fe729112640a22ad07f8bbce9eab113089429631749e9e95a3a27a8b85ea2666117a4ce69e7f2721f50a88a3d2212258a15112f445d2b0a33d49d0a88a9d3ed3)
(br 139
(br 79
(k 6 9 0x9113a4492b4aa04b112b1914958853a24b19cc148986f8584cd39524ca855885899437a254ef113a04ac2e726f448852247d588afcac78a5aa4d3d4ed3)
(k 7 13 0x814e4f32b48588a3ea448890a2152eb108548a9c30491a4856922854ba4c42d6225489538adac4a72f63a3c489799bc2c60a7889ea45a6304891a655a457a22a3049114ab12bf4b9ed3c8acae5a3c52b292912b5fa4ac22a489832da7aac85bc5e60d342ac419522a71634f889fc4e9624b4fe122a755a0a2c45893a911272231358ab5e28f))
(k 7 13 0x2ac58c6d0b0f158bcc3054e1956220a9d20ab120aa7478c316212a42cf672959053c4bd44a9c829a6182a70a778a2482ac6734f3384e60a53c38b0c82a9de253d567f18641482b4cab53a3d2209d2c45b61bc496c144993aab568f108558912d34143053a44af42f60a42cb1699f496a0a78b0c3283c9957a57e0a4a50569a9d3f27)))))
(br 127
(br 96
(k 5 8 0x4a4f72f455e2eb107f29d2243c913889f244ca4dc554cab12755aab13a5e832a1d622553ed3)
(br 126
(k 7 10 0x45ce242a448aab41c432a3d062147119522122930beb156cdc3dc85224ad99a5615aab2f66eb525627d12444930a8a0d4a21ca7555571f137aba15222571126e47a4c53a6e22ca2bdd068558c642f5061375597af74889122e894f91746562d3)
(k 7 11 0x2f4b11630f10244ad444962d30939c50b588c38796a454f7075abc2c858be38ac55627c8a9ee878895ab0c454fe4eaacb88fe30e1e8c9271c556b1a1ab4859ee0f74789d56c7d5616a4aab425d2a2b5066329e2c68623cad559fc2b45469e959d56229e9110ba1ab556719691f42c5263f2724ef71eea90a73a90e2146514e754b96b2b48f5592d2ed2b8bac63242c196668bac4a18ab47bdda711)))
(br 123
(br 121
(k 7 12 0x8b45c9ba3ec317a2f6822a62e27c4b51fa19fc9a9524b51f38a5d870f1625e94f458a1c3c8792d294ff3761c1489838cb488a7ca5a3e2e8788f07f61c3e6e042d26264c52d8b9fc3e9112b9512a62e8fa793530c162408c3494d8e32d0adad67f61cdc608489827d4d8c154830cd4e3418faac224c24d48f91efd09ba4a14ad4888547c9710a49a3c47d2b7ea7d0208fa7cb622b5)
(br 96
(k 6 11 0x94abec30bd24e2e50c43c6d870f0a75ec145e895222a74fb4c13f1b55d0a5063e14f47e32854152615f5fd3e47a4e8fa72658890f55c61c7c3392247a3e55d1b879f4a789f61ab66aab)
(br 136
(k 7 11 0x14e2162eb130c9f1175891f6193f19056b0e3e4791757d0b09b4650a47a453eb511315b4f33893a2e28313232a7afa1458ab53e2824f53547632852b63e15b4f2724655b1747aac19e2685a2e47889a150b15f42c5d3ed3)
(br 126
(k 6 8 0x8fb0c5e82b5231f61949464a492a814fad445d7a10b174fb4c5697a44d1747842a053e52c204ce2b66b5f45e3eab)
(k 7 11 0x24cc32ac2329155c7c4d51955844cd51961c3c244ee29cb52ad054664e2f51722e41c3cb507740aacc29f0ea21522878b525d0f0714d8a4ce69eab8ba3c12f1758889a37172d526415172d53e26a4d4a5af852d7e1e82d0c2460b1b081a1ad58623c9322a7f11e3fa4425b27428718f8650fe7149ac44f887a4d2211e9358c6d56ad)))))
(br 99
(k 7 12 0x9124e8c947a7ac412e8ca458658830a45571f0915aa2e45d622d482a32b120a8ca45868f08faad222163fbc5195891f0f158c5c8b9198fb0d1e46452bc44e63eab38c443c447de2bb5285dc6419d0af158bf445d0b7890b0a523de24b8f188c5d621fc20d628f16b1f61850d22889fca7a22b109d48842cd51158c7d56ad15f3c6161274f588b1112b508aa527fa7aaca78969fd6285bc62ef3)
(br 135
(k 7 11 0x9f1a717093558f12048bac53ead13e2a54e1528ca9c29e76931369da7c5892e26b5f53aac15f38a9cc2c38fc6c19432d2446526958b986156184712525b0e26961cd438952930ee1628727cc332d1d4ec107d2d6ae5b62e224a909d13a7f8f9f444ad5171359e8894f68e8fb0d2ef3)
(br 139
(br 79
(br 96
(k 6 10 0x13a58a0a78a322aaf134e2610a40ac49d2ac44562d3a484e90b42bc4ab16388c644891146d0ad3539942053a24ca4a04a7969546564daf4c2205a695)
(k 7 11 0x144f1216812c440962829e25a8892c5a6a31362144aab61669c6c5582e994a52b5e223ef14d84295aab102b523e15a44d6e5a98bc616f30815a8498678fa44b18c852d042154e9120442ac5a624f0b08f89ccc1133ba4a731f78bf429cb1558bb5a84daec4d9fb1f09b226539fccab17889d12a53a44998be1954eb18c81f666b113d42a9da711))
(k 6 10 0xb12acd30859a68553cde47c6c498de24c6f789a64749155b041fd620fe915596a0c32ad225d9fde24acbb8c9a711044a956a0aac7e3291558894ac4991f52a4452aede229488ac5a6fd))
(k 7 10 0x444fd30412efd49a163053e12285107113f4428ca4ab058719152245fab503292ac11c4fd5e8bd4989f157c1a86870853c865608e2bd85bc4428b1244e246414a917891d8c9c622232b111155632917e82331d23630cd4e2852aa8899582ab))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [102, 124] [104, 106] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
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
