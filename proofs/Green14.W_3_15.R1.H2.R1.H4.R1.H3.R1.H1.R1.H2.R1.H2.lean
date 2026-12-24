import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H1.R1.H2.R1.H2`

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

def rootR117 : Nat := 0xa00400000000000000000000000000
def rootB117 : Nat := 0x20000000000000000000000041ff100000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val ∈ ([106, 119] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val = 217 ∨ x.val ∈ ([104, 122] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 120
(br 98
(br 100
(br 87
(br 97
(k 7 11 0x2530f07796c2c4a61e870ab13a55d073e89d35ca6164ad250fa4d4592a50e0b29d35ca61f3d1fa2c256d1c2149d3e9233d879291963d8cf472dc234b0a468e77818b0c5c568eeb785835d6c5dc822cca41deb7170b655c2e0f210fa498ad4f49354953184858871fe1f3d2a53a524328ee38a92430ee7f0919dcfa96d2c4e8fb0b21687a4654cf52305)
(br 139
(k 6 10 0xfd2b44849cc14fa48505568834d5214ea5a6112e2525d4e50f53106698d34392334e4248c55a0ca3b4e0a7720e41c8f59883acd0e1477fa16832c298a0eb31477fa0ed39088322e268d)
(br 69
(k 7 11 0x1290b791cf455aba94c0c0fb4d2b64207db9967290489e4b11ad6f239ec3c9496e27b29a389e8ca56ade471309e8ef2310f472dd221f55a29e44d239e9f56305137488b751e422460a58877234a1a365bcf490ab69f0b)
(k 7 11 0x4f44f5f3131212b5265582ca46932ae7b0f41c4f642ff2268284198c13b3d9490341c97908912760a7b858909dc9755d3c9e85592635cf646486061267d838a5d1c24e8ef9049cf449ab5ae2b56f23898598911f5a60cb48d3a7d087418d6918dcf5fe2629d0774ea442467b4893a2469da59f60b25))))
(br 91
(k 7 13 0xfd12d4a91a48a9e24ccb23481a1682cb48bbf5123f4911fa5546c998b38b8c246cb60e24c87b2c37916859e896a4a90d84b156a5c52c43e533d25313b691b42d1340c811642a8833324291b0eb214f89a2f2d2267ca2f253489e9a41ee9e4bc69838459a67a6b20e22e7a9510b44e5a30d0a43d0565a2443d07929238b9de6227a6932c65a243c91743d0e77266496067d869458fb65a55229d)
(br 85
(k 7 13 0x1dc8b9874d08b3ba0efd0694588b2ecf424d1f87893828495268fc3d030de3ec1c9dc142169f0b23e41d0b1759a5c93a2e438569f71323e4f6764c529abc3d170ee496ae44cf7056ba7411f448ef177e84b92724a524fb473bc8d130ee25a871de8f1782892a4c2249d828a52750e4acb60ed3)
(br 89
(k 7 10 0x25a37a5425b174a91eff13d41d0a6594a8710794a0a24f05619fe8b90b14a34c5d1e27a34cec9489ec6d07a0a4c3fe7b1f43aa445a0a414fa4f50f4150743842a072146c3190f1f7f89490a49a2c429267d8591f29e4492d83a162e97)
(k 7 11 0x45c9347c2431f7fa0aad0937ea0ab110720efd415264144388782a5d5a25d051bcff092c8d2987897c960e4cc2c8df2582a4d52cb03bc5e5e24c4ecda42d079693b7e9de421270520a4790f45d0543a755a43c21e9313acb9e88b2b64f0545c8590b41e422b44be426d828fd45d0b1fb05459dc83883cee2e20a4a67b3b87a1d52c3)))))
(br 86
(br 124
(br 138
(k 7 11 0x186a10877d94e61a4c21df661b2c3cabc4385ea5c9311f32c6e87102a70873c95ec320d644991f4381751661a1d4244d1211e2dc8745abc9987b2ae3e973c9544398e578ab1571f24ccb448ab1571f12ebd10e4bb2c3fd1a618a5bfd0eaf3c9f43c9260f2a331e3e116c75088f9e55ea5)
(k 7 10 0x85a27591f43ccf490852c845183cdb4a557d2c20d5e29443d2d660f27d0f2a551c7e2e31cab16ea116e55a4c5b89cc7c46d2e2e45e46af89c9421d5212643b0c3ca5cc722e5387961abc820cb126895198e6d15e49a74fb05))
(br 130
(br 72
(k 7 12 0x7b639235792d5b85ec5523485875908712643cfd861c46557892a427b24a90a4da6a92465392624cff42d1748d5e2048b98c8b9ec93698571166321c48e4a459ed8e16d1712349a9c1dcf228299c852545d232da2d6e0f6ff24c0ee6d3cadc49c8d8749091a9d2621c99c8d0b6394729e8ba070b578936983dc8c4fcb293618baa7e0ee5b45964908ee40994619e43b9b49dcb56f39)
(k 7 9 0x49b4c91a2e618579ec8730c36a4e82a907923d8e5b85792643aa5161a60eb2b48d5ea95384391e7912643aa5875912612665ac5164ea721473fd0e48d5610ea358d24f22748ad45414e432cf225c49b4cda3fc814ed25127d))
(br 138
(br 84
(k 5 9 0x30c859fe484a38b9ec5ea4c30cb328e8e40a5e514a2d2499a5f59858c729dfe87)
(k 7 11 0x50a1c589568b2e2911264e94248bfc2bcfa2e2af458ab53499dc58634caf2dca6a2e2bccb43c94699964955e7d0ee2467a1fd462de96c37f8972dc85a2c18cbd7f8a120ea4cb4af85b0c3190e2dc975ea46fbac9e4558877f92d85834c9128cef498b843b2d172930b0d332e5ea2a7a968659a67d146c345e92ffb892f146af828cf2cb43bfc4bca33bc5e8289))
(br 146
(k 7 10 0xa31470f1ae5256e55c4c30c448f2b78185b8d34999769186a983cbc52a5e224792a696485130ee20672284438f6af54d2e8e2a63f170a36994919663a1c5162ea34486d29a8da2e24448d4657a947d8fd24f230c90a4c9da427b1d51718e57a1d52ff)
(br 150
(k 7 10 0x8785a2e912b240891c4d170a730d175190f0b48ce42ccc38b87fc5c1dd870b5191752626890c38188b30e0e918b7099af6b2fb20ec37f8c710748a46c3858a09648fa17391025b94a2dcc37fd262e79)
(k 7 10 0x12f45c40923031230b1265093d409222468b2460615e7b29c918589153450922ff13a2c54648c2e925911642d868b89dc2d390c31f5fe85d269a0b7999870b3fe7a79103918af858ff5383f8ef033fc438913bc2d860ff438af3d91f40d162ea9))))))
(br 107
(br 130
(br 83
(k 6 11 0x1269125632a84194518f72b509134ad2328c89a46292abca53f3f65691499642629d50be495a1e1eca32ae2652440a8f398b93f3043dabc4a9232d156254813da764669)
(k 7 11 0x449a62e7b28e871393486991b3c24c49a8cfab108a7c90251cfa2c41de4612258d1e722349d7c9ee2e22695a46589f4a3a2d26af03cabca32749e89329a464a2bd1303bd2522a38b844a8c44a7451889bf48d57a4516b729e1f67a2bccf24d1a45c1bcfb4f4e851c5c4e99e20d3d421f5622927d25c4c62e9d21e28e2e2849389a2d12ab))
(br 124
(br 139
(k 6 9 0x10e3dc7c3da844eadc7e9234eaac4192a48e4289abc304ee12c5d48c2aceea58f8cf0c13d85d43d1d231123badd420ab3e9fa4e9dc3dcad5ea3)
(k 7 11 0xaf28c51ca487146ab266b70559e53a274a350849d5ccb47d52cf06f22d265b892c7d572f1465784ea8e5212652d418f9e557230af498a79194b2c2a7c847da3ea309d9a92691cf55652d21196a9a473d5bc3c5489351851a2c6093b235384ecf425229c7d3acf68e93578274a74288b57cf44a53a895b88d0fa9d2a44553d7d893a0a255713))
(br 126
(k 7 10 0x4cd6f2126e2accf93a571515628cab2959e28d6f1b14633c935487dc6c4588b378897dc4d6e2251511346d534113d89bed572f14f4186344d6e44d5e20d13559494a5390c12bcf630489256a94387722557472521e4299a4559dc89a4a94a78a1246720f2489de9212b2d1423b90b4944add4717)
(br 129
(k 6 9 0xb799c844a867aa67a51c9425cde4f4ae87da6a7ab11464f64aaf4999e13a6f12a4b5221ed3a51d46fb1134489d9ea2d6f29)
(br 135
(k 7 11 0x1f4a703aa4d5255c945595e2bd47171539a8b78982bd471748c5196293113448a3a7aac518a3368894eadeba197232ac28d1a1dd3ab7146164f25496293a68a9aac9da4c3e8cb3789353c8c3052a0f29515e5946879126594eade7b29)
(k 7 12 0x12315691cb45596e2254216254cf52729142292a33b82ad3aa302ca769aa194889a9c89aac3d90e51d56224911a56e4a54aa396c5c519135594b2c59e07751d3c44d3a895b82acf22aca124d6216f1b07da69e54644c55a8d3b49079558ab51cb45494624d62cb9182c289968531428916e77a4a8e2f15))))))
(br 135
(br 97
(br 158
(k 7 12 0x49ca422e52448b713943af4f2a3093041166528d3c882ce49a8872dcc610e3ca34b21e4439c4835eca522af1234151218cbd1465b9645ba2424d660b34741d5e18c595b97a2f4b7ab9e65221c2bcfa79225f29d216828af1e483aae9d9485ea1c98a4c5d15382a166fbe898be43c90355ccb4eca68e32c584f32717a51a9e46a9)
(k 7 10 0x284bd1129d0a6a925295abc113479285e996a93e62a091aaaf652790a18b865a24a98a93729b2b0ab44cd444cc5f24dc8914e21ca75ecaca887d57a9a1126329e959653a244a1194a75ed2e52a30a952929284a9ae895a0e7913aa9a6c84509122855e4a444cc53a27e9308aaf0b24e8dab710794a72bd488870fe53c8c4fe52a0a4c4c53a20f2913b315e9bd5305))
(br 91
(br 124
(k 6 9 0x4d4a58a34166e4169e29c8b10a45d3c8989ca44693b210a75089d4488925cc43c912918d214f29a289d55e633d)
(k 7 11 0x8bcc60a45c989230592a244f5229289e97a9182ce41b4489660a898a32bc1c5160ee932ca44589460b153a4d226dae8c11e4590a344d82589b69a44c44a953102cd1e276d0de459263ecc665a453a0eea322e28df6790de53df6915e89524454c9348a74819965e93a6f12a58851a451a4ea2c165265ea9c5e8aa28c9d3489d48bee7b29))
(br 101
(k 5 9 0x5ea5c2c5164f5f62c283d052513d94bec4155277a38b115258d0482c964693)
(br 87
(k 7 11 0xb31668b0a31dcc621c770ae2c6bb3d45812d468753c2c4a4f99ea0e1952b0875195d8dcf4828aeca68f074589eca44152f239288da533d12932a0e4c5393e5299ed1c4a67a5ec8d4e9313551d239ea0e25c4a66a91879a39de9e0f2b0d1ca3cf4252a3a39dd0745854d1c49913a3ca44b9473bc8e4aab0ab918f912c43a348d9dd06294875987714a55d3d2b26295be42acfa0ca4c4a747468ab5ece54717)
(k 7 9 0x891025298d3b079a7af447d0337c2c5067622e7928d7a8711f85a2e10ec112e43a266a45c8729c29e5307a3843aa54aab162494fb1f4f20ab3d1f5121f6794e8a741d1b14f4d2742392e4ec9724a83a36872ecf55293)))))
(br 149
(br 87
(br 97
(k 6 9 0x1290754a542164f34703aa9a794a643071969188129a43a84274932c9e5f3150797c847946f9a5c5c4fd3929e460a953c8e5224434a862b05)
(k 7 11 0x69c968f05276932062460a20657048c14ef47458548aea3c164a3e42cc4c2c4a93ac154e048c0d05aea2c51e0b251f28994782a9d27231f224d235381e4a965cf454c164aff1a6518d3259053e4899ee9e414a90a4a8dfb29226699061ed46f92e87c98c47cc6a31297e9498295145451d15f27b9188fa34bd204fd4167317))
(br 97
(br 84
(k 6 9 0x45493c145722a1e4d3908792473f20ed38289bcf4244a590bf5161372cc545ec5c1e60721519dc51a4220c48e7e9382a9c7ea5e7ca2e22a94af494cee0e17a6f20e97a4e0a87)
(k 7 10 0x4142623e52faca74918aa1c0fa3b9e4338913b8a39650ea18a84e529489dc878ba8c45d159787ea84f90fd3b9e64219c489dc244ef1740d46a527a3e4414b2a14e8f91a4949290d2fd8aa0a59519291291fe7e9a5471741c2c9261b549494d213a5950c1522a7))
(br 103
(k 7 10 0x29c548a725d631512e51869539520d25ea8e2ef90534b8a3538b108996a8e2eff1f612e8b13aa990c0c0fa1e62ebd51917125498ea27ebd489bc4ea2d521b4bd11545d467d588d30d32d0694186951a841a546bd24c4a98211653252a325a8f34c8d4f05)
(br 99
(k 6 10 0x1030509cd4e32d6229d2554c1483a0b3b20a0fb050fd277055891354d048192252c95272f28e4154e25ca92942f60aa73d8a740c5496223d4f0549c8c4143cc856248481c94fb548a4c154eff)
(k 7 12 0x1170bd3790549aa40a1225272f48dfa828fd2f62eb128e8f90e0677dc54458fb054991f28e8f9bc878ba8ca78b19c8b1416a64b5491033943894c7e463e50748c589254895223e470549a9c5054612e9311525f074149749a2c12597c1d05498fd2f5034164610549c95fe6f549053fc51894c1c165270545a1d62cb)))))
(br 72
(br 156
(br 126
(k 6 9 0xb133cc306545adc30e46af0af818539876115f3d91c143ed234156f130bd588cf5183790243b4c40b0d4e0ce33e5aa30ee8b5b889d1c51c7d5f17)
(k 7 10 0x91a9c94adc4a5135388d28f2d5bc5c589215b92530c4f58692c8d5f030fa4697a2c4b7252a72e229e8b29c5bb0e52af9e8650ee32abc5b8a344d5f1714b4f55e45d46c312a33c4aca67a45e26a796c2c22d8e24cfa18e939e8a121691a269322e89a172d53824d13031dc50a3485a772d5b845e8e45e172d10b2de262049591cf55e15e7d30c6394645d5e5b94c48d86186798b9dd7b05))
(br 163
(br 148
(k 7 11 0x5398e5bc4c284b7b6a4b1510e1968b67843a843ba2d8648d6e5792316e8912d576434f8bbf463946284935385797ab7898cf31c45abc25516b70a1678955ba9d2591c1422d9e5784ebec5753d90a268b5b8b5cf587031621bca71962c5262c6068b5b90324d5e1525b94e57c845095e97a1d8619692a4c578af43b0da707)
(br 84
(k 5 8 0x934fc909074164ad31a6578af8aaf4438979466516d9e1dd9645c30e7a1dd3d90c8d5efd)
(br 68
(k 5 9 0x19e8a9fab104a9ec8aa26829cc8b0a2a34e88bd25fab7)
(br 60
(k 7 8 0x5048fa0f2d1055b986678fb30d7b150cb5b857bf51620f2d3f587210bd5196e3f47d578a32dc7fa2e91abca615f3d15f2d15e5bbf4ca30ca508aaf586a320a8584ea8e2eb716e43a2e2f4fd61abcef49)
(k 7 10 0x216246b7246a782cfc2bcb7a78af242b79ec4c10f1716f05539175792741493a9f174bd46fd08fbf6622f44593a57cf62a1f73d1468ad3d0796844c89cf53a274af5ec5445d0b438a551cb45188b579252752d53c1428e2a89a2e22ea782bf69269)))))
(br 177
(br 68
(k 5 7 0x8b67bf467a2a7eac454b0c2b6a3a488a853a49e4459bd3a5048bd25fab7)
(br 84
(k 6 8 0xd3276c310591a4c83b2c8ba4621d138aaf491853a4c8da2e1de468b67883c851727b23618919dd96fd)
(br 60
(k 6 9 0x5845195e40cbd1f73b5bcf47da064860e50d3d41e2acb0bd4b94642d5e1358b9dd86186775b8b71dc3b9a44b8af6393342d6e530459873d5784ecf56f03919032368f87724a870a6b78abfd9749)
(k 7 9 0x14f3d0ff9092582a2e7715e22e6f519254851761837a8d6f4f23e8ab2c2dcc62bca70eeb7298b1162b781c8c9ea629994e61841e5f156593520a7ecc43b98e28d6e1facf53cf64645c9ec948da0a4c535859314b5358bd3c92b2c28d3a5ea5a1dcc7146b729e7a1dcc782c8e9269))))
(br 148
(k 7 10 0x29eb70b72f69f170b789c146798630c45a7b135bc0c30c8b1dc8e19ea730ce610e379265ba9c53a6eab96ec39e8a713ac32dc2dd3aaf16ebda7c2c17a47498871ec93578bd25a5ec5da621ca91a696a9c90abc90a958629c951b430cf21ccb637a74bd5b81f5629330c8d89d99add9707)
(k 7 11 0xa72bcb122e82a16b721622eb7829dc23f317e889adcc30a78dbfc3994e61c2e5a45d0b3f485a0a77a49a442ef6399964143f5871747d0b3b844d6e619fe30e172d4149992f41d0b6193a266b730dfb21ac9e434e0a45d7a30c116c32be430545dfaa9)))))
(br 156
(br 51
(br 133
(k 7 10 0x18eb10c130d4222d174badc10ec12f52a2248bac458af52eb30b745853224bd17ab317a4b4d2b78b8a1224bd61a8c4b897194519de2e11aa161abc828974aa260f48d20abd508691f4bd0de5ecf5620ca7d4f41c90234cb582a7)
(k 7 10 0x978a12c4af90c0c578a3978fb032a869a51d0ef929ea38a7a592d37889285f7295bc4c818b789c1461962226a125d6e10ed32f4224b18fa5d662c4588fd40b4c348fac15388faf4c117ab10ca2dceea11624399e619661a56e895185b94c23696909dc40a8f051420f2a35887740bf55f17))
(br 65
(k 7 11 0x9728c5995e2bcc71dd562bd269512e5384a9dc618a730e4629cc385cf55e8108757834a355645c871dd4653b041f6421a4af8ba1622e69b086921624ca3829f4ca51d05045b1e272f121818af7ea0b2310e4b94f0b9eac415f21818a323ea3be490a5e51bf62e14e61c8c98c5e0a22e53abcc385a847e88724c85a2e975988d0931a626c75588bb3c217452ea1d4689)
(br 68
(k 6 9 0xfd27a25dfab120a40d0b5b8551f4b74b8aba831342d8e4148bbf5a6ab11e216ab3b92e24c6d43844d0336d7485a073d4b48bbf56ea3)
(k 7 12 0x50962691f45790341582186af15e61a8c5914669509dc8d814d8e53905a3aac558a194a0ab78986f20494adc6183dabca76987ea14b151d1e2e2aca70bd5ba8c5e87746abc3c9629785d3c4a97a2555630d5e17aa7408ab0b74aa8ca760822e530325e12e4595e7b34ca791bf5050fa40d162bcbd53c2d633d))))
(br 65
(br 163
(br 68
(k 6 9 0xc7186a90577f9866389343acc609314e87ec4d8eab1560d317678ff226fb45d0ea31a645d9e4bd86a5)
(br 59
(k 7 12 0x27448515aca8445cfb40c2ac14428aa2e9248b9f682a065950ca45798224b452164862e30cc4579554230d4af920a304af438af4a87ea8546690bd5085e986a1348274fd8babcc3529e4494fb29d8e14c7b5791742d8645445c1596a9)
(br 50
(k 5 7 0x18e57ac458982a707d58a8c40d9e45d2957986a517a15e9328dfa17a15efd91a9e7aa9)
(k 7 11 0xfab115e40be42bd2a6909d7d91621c81a92ab24cfa7915e154695398645442d5e81c869e1869d2f4e625f1565aa421d4631d5615649d047fc94c3578c318657a1cc754849c4d0b0af1a60a126a9274857ec8d4e1626914657be4518af2ad2a4e8af529e447d2f17b238aa1648e2ea9b0833b3cc725a2c57aa7206898f98babe9e53))))
(k 7 10 0x3e44a9a4458d24849a927293e9e41bc9330e5e85aa442ca93e63e294a98b8579e442e52b111346e5e85aa67a44cff42c428a95e92957c5e9e530935794e519054a5621bc93549294b54a651fe46d0bac885d655210a2bcba30be482a2e30e16a998885a2ea122e85aa4d240c7cc5c1e4a98b94e61c2d4a77))
(br 84
(k 6 9 0x8722483a4c1dd274d20e41e62bd242a2845c86aa20689a2cae9a69253d0798bf43ec8b949274a6b230e620fba2a068391398a4d7a3ecc312660849c8d5ea713134a420f72389a2dfb3d)
(br 81
(k 6 10 0x3f4a4cb407a693e45eca4fd509dc908fd4b485a4896c16534f10b5e8b74a857a558210e40d172958cf48b91733881a0a7ea16ab3b8c11a66d4390549481cf485cb48bbf56e89)
(k 7 11 0x898e6c15ba84458a7a54f2a4896c144aa0a22e073d20a819dc2847769c1e524a54920e82b4c948aeca4fd89a16c744aac9193d85829aac938987e9f31741494c1da64f4b12847ca5582a712502cc8cf6a710e1fa7741e42c35088b0d39ebe422d6f294a926af)))))))))))
(br 86
(br 133
(br 97
(br 140
(k 7 11 0x4545094a31cfb2f08b5b8fe45c09659479d55e2648f0f996a8a2ae7a896387f0b28f4e9e43a92629737127334be2a2bd4e8712da5a460ef570893ba965e4747d294529261f4ee539ba8c3b899818b3498485267721d42cd)
(br 158
(k 7 9 0x10e8317a1fcb2ab0ee5e8a72f62323122245f2445122cd52444bd2bcf31519a5543ba3d2231cb323d12648f92f447966430894891ec73ccb45e9522a42a67689639115644990ea9324204891bce4b31d2720ab38a45f213aff0fe913c992234793248895f432cd5321)
(k 7 12 0xb897b2d0794c9527cc54309124e99a20a8923cee1e5471d0af2f63a2f62a28ca2a3a7921e2218e993265a444af19b2d538a316e43c453a45450c7497c4410e66d757163cb5134314b0f3119685919ac712daccde3a244286774c952a790d544899224646123051e41de971722ea3968499132f8883fccc1dd0e285460eeab1fcf32d8a87529d15245110912c9523ca8e4349)))
(br 99
(br 83
(k 6 9 0x73246458992f4e65709cc7439c842659b2da1a6616266d0c58c7e467b2864442ac7d2d8991f50e46ab)
(k 7 11 0x15650ce455942f90c655b2450e42669d4242978ab9ca465988ac4254cd44c6696e5a508b11571388a249693923f518e94344e2a19b2d07b66c75124549ba471d5883acb51d0c93fcea58c86aa8ca64a4a424f63a2c455e3a798c9199684d98c871151d48939a645b9666110e4497f185628b5087b26d7b33097c4515a48c92a67a0ff8c859cf622870878cb3512b5))
(br 91
(br 90
(k 6 10 0x89c74448c92248b23d020e68f5493b2ad052ccf4439138a848cbc23e7a3bc8e0b4923a23ca14399b19)
(br 83
(k 5 7 0x88a5a8933450cee2d855d552691091c4516498e648cb6a9)
(k 7 15 0x1025088c9cd1e11ec949a74910795997a58a5c5e89c8a1969ecab898cd2243b9429d398972f56717057b24a92221e6428ed54548f349a191e4d91120689abcb24b5036682cccca4c8c54943649dc5255564a33030a91650f114e8a4d0c4f63a8cc0c2467a4ac451210e89a44474912cd542259a43acd2655436acc4f6424f63a47633030eaa7c45628b)))
(k 7 11 0x9327282a2651c5c8993649a647c9322272354a9c147aaa868b26517909212d49907596c5e261174323c8ea427d82b245892645cfe1624d24d2e24282c5c82a4d5e1426325c46539589128727a21c9799844c656a936684096287132af0ff444f258847672b14ca5d7ab3))))
(br 138
(br 140
(k 7 10 0x408b5c9d3749b0cb707f28cac926876196f530b713ac3508c3499961fcb732df32f14a4f5525443c9474918665cf5f32308fd2e5a09332e9b27079579972347e7a24c30d4a0af3f926c33edc66e1428fb1c264aacb0fe14b4d49b0e5eff)
(br 164
(br 124
(k 7 10 0x24c9d146c318653b1c6188b2d4c349843b1c28c876598e7d3fa844b96a30cfe0fec32a90507f31a8c31b2cc73e94a890b78b8539ae5191855b0d462dd1714363a2cb529c4cd1ec3438c726691ade2691091abcfa2461f5fe7f65848e7a89a2c9d5b8a312252cfa9d11e59947a19fd8679)
(br 127
(k 7 10 0x244b7043b2cf3251123c9624dc439634348d962c58e8b06995e7f3c89f21c631234f87f2750e796598e7d0b163a9c5083faa450c8f69a2450a460a194a15189f23d372cc29a7428e2e93943a39fcf2c3)
(k 7 12 0x12161c9c4988761cac30e422f563170a730e5a8982dd232d8b8b716e63d1c699862456f179987d1274745c88926c39584d95e286915b98e8b18e5ba9c0736ba256e5593e49ad42451ec30c7408cb588c332d122f4c33c9f64705)))
(br 158
(br 124
(k 7 11 0x32cb71023cbec57cab44a2c5ba9c22255449021fcf2c30cb30cea29c1fd0efb388c7186af40843becc33cd6463831b2d122bc3fd0e28e872e2ff3fb2c4e8fec33c9f421c93658935b95611249adc3f926cb7d89331c49b2cfa1131131c43b2d16226b75383f98c5c5123ecfe790ee57a3d8691)
(k 7 10 0x8623c871fc91abcb2c30877d986bd08765893444b221d0506746c9d43c456940a24829860ff3f966c35787fb1e3e1fc93079ac9d43d96e6196705658fb071b592389a9d7a0f23ed0f1d16a518f25ea0a4bcc343d6622a9))
(br 146
(k 7 11 0x28a9f21d9645c1fd0e28d5711a5a2632cb88cb43bfc498b731e2221d976997a2461a4631ccb7f87f90ec7126c31fecb97a6448d11a5a2630ca724c889d452d2f88a1c2cc7f10e51a9e228fc5e8a23d1348aa45593a30cfe0ff613c87f08718c793fb2d4645c3c87d24449a96bb475054d90849ade264b4479422453a49adc146873f84749b2e5ef9)
(br 124
(k 5 8 0x7f224790a73884cd96619fcf3590796186187f9ba568744eda550a361857a64a72258ea5)
(br 84
(k 6 11 0x28e538fe49b0cb710f1118632d332326e5bc5c0fec324d4623f1d4450e17b2389bec2be3e9b8d3519379088b978cb25ec3196619fcf2ff)
(k 7 11 0xbd1fe898cb58a2c5e9233fc873fbec43cfb3fb0c899111fe26eff48d4697a0b792c8a34bc49c14da8918e658cb499862c4935ea2e162bd9192312665c861e19634d7b47196618a19fd7b230af9ba4c9097a9182831cd33faf5211866598e5f058d0c58a433765a2dfe99)))))))
(br 143
(br 127
(br 105
(k 7 9 0xfa2327f7db2c7daf466a642a64a4c88bd25192659a1f73d2932564a747da2e8c852a565a19c954be4a0f631b1c1f53e63b2e7a1414cc951966a240eafb277178893b45e324e47d0799cbec9cc5c9ca663ab1)
(k 7 12 0xa72429eb244b9621451394bc74f2b15e81f6795887d9e48cc6d2d44a1c3ca5a5893b1766acc4192f334c61e44393231cb5661ec4cb354e1e4830f27b58b1c578f22744ecb5322322228cd153d46d124ea1d6a09d9dacca324e33a7c2b9623fb1c13a274f33d889638ea32877d8b1a1c3353e20d8e19c794b51b2c737236b1bed0e8915590923a4a764acb))
(br 139
(k 5 7 0x1254b44090ecd2c49d17a27d92d315e4e84eb2459b365af9)
(br 136
(k 7 11 0x3e4cb32455810f3f49be59634c21d5e930f6659a655a7593250f9558872ad3a10ecb49ad45ea9c16b3b4389f2f5a624c3c93a33a7c2f4939787b24e76970a0a5ca3245124fd1b4993a876593d2c4a2a7a58a1ca89393c9132d73d9faad8efb)
(br 124
(k 4 6 0x18f3d43ca38cd538a3abc9d31e4b13)
(k 7 11 0x2b2939e8335269769c644b896a249d12e4eb250e2c492aad8f03063bec66a66060953353255c3c3353255c0e4a4f44f58efb8cc8c6998e34c55b1e7234c4b93b43b2c9da46c78c8cb13d28d5e65a4c1f6b1598cb162b34f8fb4f433899659aecd49cec24dae35d972309727592ab878a318eb11121033932596870cd6593d51d3a1f465bec9958a7c132cd6b95e930a0974c9294b163aae071d)))))
(br 88
(br 158
(k 7 12 0xab2c8f3030b231ccb3cbfc6597a2f54e32cbd7f8c912acb12e4faf5f60b7458cd155f6891f73981c7428f270bd3ec8c6387d69ccca7a2865b253b050d3458c734c63a2e7213b4f90f492f490847b1c47adcb3a4a2c5ebecf20ab91a3646e7669a440ab45d76f21a6558b68ba4955122742dd3afb23a27c873ea2d93110b72ce223fd113e8cb12622c9d5ba47039994e27488b1c27479438aacb335f719)
(br 153
(k 7 12 0x8bd2561246336c3032728b865b36421a72f1a6639221659b210fa1654f230d35ec5e93051420f2d35e8c9658b724cbd142166795ebfc1433db1cb32dcf23253a2dd1703b0c7453a2e09d5ba4c5b90ecb18e22c9d5bc0e3b19)
(k 7 11 0x3fc4cc0c1f6068bd248b9ff5544408b649b4459e68a17b394892344c89d052166890a64c9aa890b34166427d13f91a42a719a3364317a4c1450d167d88b8987d9fc7da741f69332cda8b6482aa2c8b94e6714e45cab459b5121ec21d96819266d1a6a19fc8197b134c87d899819b52110e4faf4f22f44993e43c4185769bfd969912622cfb65b26ab1d)))
(br 83
(br 153
(k 5 9 0x415072dc10eb78e9137c88730ccd7f95526c4095248986699660a9312363913246a8c1552bd)
(k 7 13 0xff48c7c889a46b78293f31cc37fcb423aa3c3c478a96b9f7130fb7fc6c0aa7554922668a982c8d6e2442c9f6a912254c158693082bfd8e41c54a467cc3c48d530561abc82a3a49d2310f239f71d54af4144878c9f221ec30ab21e72b70899c55643be522028964e6488932056ab713a5189d43b0c1af1355b1d1218e22c932556e7525650c8f91c14bd0931cc5b5b92b61a1d5311))
(br 101
(k 6 8 0x1234744664630c9f2dc2de3264a1e3b030d392a33071422c864d24593e9491647d918610c3aac9e420b7aa9663b05)
(k 7 12 0x81a7c89a4c1362cc1526d307fc0d3e2268cbe526b325a45dfe4851983843a84648b2938288c8f24f8594dcfe4712152cf28299c828c98ea1e06c320a2460e245f6415193e47d92ea90fb898611660ac94991b2927cc5c8bc4c89c942a4556b2597f9f32146444df71d4154220b250f254993214640f76154961648cd1373d8cc7606b7)))))))
(br 80
(br 140
(br 103
(br 142
(k 6 9 0x16b3916f2f33428c9d618fb27eff588a32669d5b88b2669d1ff3f5a9646196a9783aa6ea2b0cb551aa4499561e4c725c8b94ea324665a756e34c970591ea2c99a756295)
(br 107
(k 5 7 0x21ca6a5b2f2c458b345189d28d6ef929a8884e946b72c65303)
(br 149
(k 6 10 0x5a8c151d2cb127e5198e515828d1233e62a9d0a90faa31469d618ff3e58221c7fa8d6a18e4ebed634d07fa2295146f960cb48b833b1e4630cc748e062d4638b2c32c5fecd)
(k 7 10 0xff1825ac0c4e99a33586534cd4bd6b0b16a4685a9627da68c1968b148d9a9f0b551888b04b5a586734d620ceb731cc14683398660a8c146b5409031030b589f69a12ac1146c31268186951ade5a48c5190661a470b11f5196a54586588b141bfd9b39))))
(br 133
(br 142
(k 6 10 0x13a611463993315f3989c5c48d464cd3f4ea9c5893751a26b5033cfd234a93f8991326e9fa7622cb2b15a8116595896f6105aa4d635799b1c9b93751b0c21cb229d2a29c676385396586cd)
(k 7 10 0x22c992d4948b2a725a29c874e8a766b0c33a262dcc70eaaf3051a18f210756198e7da6844d6f17081a5b0e5a1266709953b1cc366ce48a8c33e9374e8a315943946c30af909295185ad65314eade9a55d4d1454e53f53b0d9b0f))
(br 138
(k 6 10 0x2bcb12ac28d4b87b0c3edae2761eb7099b5d0f5b894a9a5349daccad0f61be432cc31fac7958b7162fb6bc8c52e5aff0b55b81f69a93618c39585abf5af2f)
(br 143
(k 7 12 0x13b48c9dbfd170ff639828d05acedfe166ff8bb3452cfb7f87fb062f2d15559a5e9193232c1969f19e76b30ab9da46c77d863c8d4e276ff48c24d8f2f5a8958419f6aa4bc88a8daec11626b833a7cd759b362efd0b10af58a6421d62fb25e5886725d262050eb5658932ac2ad6323162ff16b2f6388ba559b1d)
(br 148
(br 83
(k 6 11 0xa32546f25a7ea1c7ea7c89aad232263f458b5e46c710f88907ac9453f51d43d46c31fa8e8fd6088d43d1d5183985989946d74753ab714555549838a4acc19d66a58ba46042d253f0743d86cd)
(k 7 10 0x35caf2ccab0d643a4637b0c7da4a3ec26cb259ccdae44d17276fb30caba5e89cce3ab725e1f71d3f53e35e462ad8e3f499a2f49668fd4742763b3323afb5bac44cc6bbed962c481a1ecd5992f22666c958e23a9d31d2512f4ebed6e274638fd54cbc93a6e21e5687a8c27e0687b358693))
(k 7 9 0x1f71d1fb2325a669f22d44a99ac119ac309560addfb171868ba5621c3ee5e8b8877caddae2cc40a06c32b297a26b78ea748b86596f2309f5bc5dfa16ab732ca99a62dd2f256a231cb716676fb18e5bc0e3ab1))))))
(br 146
(br 103
(br 130
(k 6 11 0x2d45ab3430cb72ca74468699689b8e840ad4c166ce45b8914753a608ce938c10d240ad5168911a24d2b4753aa90c12dcc38bbe412f4fe3ab781826d8e3ed746ba7460b364729)
(k 7 11 0x22e12b2b88d2c4756e699862569d476232f1a65a986cd16a5b89b4ad4616f479084ead4b7978a307d27546b5146c309126c8951ade2e18693d946096f471827d27ea3a569d88be420c9b8ba3e918a98e8c12dd2a2c699adc3ba56c39091d0b2c10c747e724e4b2b566bfc254cd8e8892a42dd466692a4bd531da88772246bc8d1d8f89d1826396f2f3365303))
(br 138
(k 7 10 0x52495be46ba924bdf24d097dc5f25d0f928e7facc7fabd963fc439266bbe58e2bb2f14f21619f463946485321865995e599488d9bca714b4bda6c322d5210e499aec7122b77ca344bca3bfd9641c51926a3888d24f931a448894b94c3c3b936d75b8a3c1d2b129959574b12b83cbd869d)
(br 143
(k 7 11 0x8ba52438fac131c8ba52cd09db1c9da52cd5996a9307d334539569d608484cd7fa0648d4789a4d8e770c73356a2d46bc8d173fd3a9b030a7d2760843bfc3fd0eb5658a3c4d2f3fd8e31c9d9fe8bacd9a89)
(br 148
(br 78
(k 7 12 0x21c49acc439665584d9bdaec111219a82c8c2a4a59650e53c46562a488c14cd83b0c43d1252c49834a548618c932c8d751ca3a4696611bc82a26a73b82cc7481a0ad74d851e270f0a3c4eba4aa460eb7)
(k 7 10 0x22283883a2e0ac30469649728cc261adc1532b81a0e4748b89859d7422eba8d2571d82b1c878a3c3d66cd22e8785195260adc41d56c7898c7091d758e7d1865bc760a0c161c3c27d6663833922a561c1d9aa7))
(k 6 8 0x196b51feb320a4160ec311d4490344d1d4153625e82a460eb702756f477ca0e31c41d0e4cb35fe27cff123498a9265fec70b2274d260b0c5493a60ade0aa7)))))
(br 170
(br 103
(br 130
(k 7 9 0x17a911865ea0cb702a656c34e832ac59b2125e274bd9389d0f253af42f6524eb0e571114e1632b17a54a6e664a427656a961c744ac9b999314dc98a6e164bd9ca6c1ec9d5e9632b518c11223c834ce5824eaf5064458717)
(br 133
(k 6 7 0x818cd619dc4cd8e5ea6c26d6e5e87761a44908bd948c32d4ee484bd4da0c459465a986334b519a90b0cee16f174cd371d)
(k 7 14 0x28ec395cb4444c32d4fa1746930c51922b7968b5a224d96f4b16f2f1113a89b94a8d7b172362f4b7066cac9b51883183418fea35e96e09d34d24bd3e58717968b130e4223ebd14e8b83e469a3cad872d888b51e465877106bd5aa663aff25230cff4a64205e9e5872d889291dc197335e86f0f25491d865acae3b03)))
(br 133
(br 97
(k 6 9 0xb724294a9c8ea52475294b54e4a52d474ea651064a66e4851d24266cb4a7ca54e4852d474ea7712d8889697a4ecbc4e97b05336522bc2e95219d9a4453a8325a668674ea464307)
(k 7 12 0x875393a23a875a88eac5054b88ea435905399d2658ce4438de529272966acc24c995996a2654e5889326d7a14f29489214a45ad3488af424d0753cb4ea264a92c45396a771164c96a9b8eb1c26d3a12265123073084d95257c4c730ee4da8c4a63ab1091a4931475520ef1d2443ba0e6194a762e47434cb48eaa44a63a911524cd314b4d294a754e44454c756ab7))
(br 88
(k 7 10 0x1a68f8d37f96f1722705069cce0e31cb70cda4d1e0a0fafd20a4cb35fe4cc6b89f69b362f2129297a4295a3f110b54ceb243c5abfca3a0a32dff2b1337fa6d331d29e9589d31cbd33429e3ab78289d079639a64eaf432d0e8b93313345cf2b34fb360f29)
(br 83
(br 148
(k 7 9 0x1211564998e28a5bb057b1328e2dcee3369e334bd2ae88b0e570f21e16e6509d5596f4f89888b0e570518e0c326c846396f139682cb0c48add3a3049d13ab7043b049d82b0cc75e842a7ca394a37b0d9b07)
(k 7 11 0x2425bc4c6684cc1cb7132c390bfc5ba623fc6693f0717a6199a993e65a1229693ab730e43170c34c866a65ff1d1134851d3281653ac395965037b0cb74ec860f0510f8e8872f45ecacab8892b4e49ca5af9257118b92d2cc49b1dff1f))
(br 78
(k 6 9 0x11d1fe88c5c6999624d661531d45c90c1d8644c26e268bcb41ec631365948c851d5bccc438cb2cd26558b341d118b848c1c2460f175b80df1d81a1e88cac978b7908939bcb74460a66c1d8729)
(k 7 10 0xb30c77faf423ac759897cb46998e65c757a99097ce5fa18efd888a8aa63ab518e41cb31a641d8ebd4c85bc0c5996f050c75996e46cd35ec1e662067706f08ec78e95731e0a17a87878bd88cac3e86998e795ec1d8729))))))
(br 152
(br 103
(br 130
(k 7 12 0x41a5c33a8d7a7d18e4ac8e8fa9b5e87b2249b5bccc1948935d3993a162f6561224eadcc10c11a506bd91a9c26c4dc8c56d124da8d6e26c95936a3060936727ca0d7b17123419170c647c8cee3351d44851c5d2313b1595ad491a2e1127d9c8a92263a30437d6c564d3152b291ca656c3)
(k 7 11 0x4b44ad46bd146c30d7318d751adc4756e48cd330d9a50ca5ca62afb17a13b21a6851d2b51c5e5a28e2a2a6a19a699af41a57aa34842757a5ba563aff1125662a334bd3054d14e8b9872d9c833586772245ea6e3b0b))
(br 133
(br 142
(k 6 9 0x63a64a945429cb55b8932dca72d58e1524cd6cab619dc5e83aa643aad58e17ab55ba6c558ab5b9862059a89)
(k 7 12 0x66d956d0b730cd27c9132d159618a92f56f1510e28d4e338cd448bd8395e0ee4bccd4499c8a8cd4b49d90c1d862748917b154b5222a48922abd0c383cb441c9a89d34eb470af3051a6697a53c9ba683ed3430ca7b2b34be87726ecabd828c722ca70895996f1730e5b390aea9a136caa761851d356e3346196f4d454ca09d5396ab73b8aea8d0510261b35130f))
(br 138
(br 148
(k 6 9 0x51caf11d51d563f48d1f526c70b5a9c83a74de28d1d10efda3895c14a32572f49b0c4e8fd13ad7a4837b5d0f15144c7552b71360fbc29dc4ec1e8e41e1e30c61a9c6192f63a4e56bd)
(k 7 10 0x2875f2275325690a263eeb34716e265962657a186a917a61a65fb2f17a20f214bd8621e83aa451a256f1713254887b68c34e84d969fa0d383a1c3ba8d7a2a44bd214cab277152146bd4ca6c97a263aff0c30febd4c88d11a65986690fe34af6b23f49d2f4890b530dfa4ad7a69a4895a345b9869d07f41a26bd0cb45bf55305))
(br 143
(k 6 8 0x3fc2ccf98b9177fcb43356689859a261e0994a90ec71a629ea24eaf5ff1d0f9a3a7631cb5978a3b1e4616a5e8a34cc75fefd)
(br 148
(k 7 12 0x1ae5e95e7b15e871666f17aab082c8c6f87a0ec31fa829133f5056b8a344e1e0b230c6f1ed52891f69b8eadc6185593ec12f452e1e83b0c55b1e8e19a9f22e879123350f83accc716b87b0cde33495c4cfd43c6192b63c164644c7eb5c7dc750f41d6ea70abb0c7ec8e0a2dcc789861cac619be1e16e61c3e0e93)
(k 6 9 0xb789be4ff0bd4b5f20b730ec72d83c5c7f8ff958cd44c74182c39596b5960e23ac323ab744c1446d217f896c1e2e16f137c85bd1c565872b828cb30c9b19a82a263a9d))))))
(br 138
(br 107
(k 6 9 0x18e19f1729cfb5bcb45ba2e2c6467c8cf82a748b9374cd6efd0b191844e5249d1c82a9b23639052c59e7d)
(br 149
(k 7 9 0x22e3eaf42c45aa4e8e2d646cb20a91b1c3e4a31161a53b055a8948f27d588910351360a691a63cd145196a4889728cf27d5eb3c8889d7c85e93acf2b21a62287a58695145e8faf922ea389188bf5464444a622fd9089309188ab35b0fb451fa888cf29e462f453a0e9dac9a60ac3)
(br 163
(k 7 12 0x698f2bd0f32d2747f13a2d4ba4f8ff6d1294cd7a195079686196eabb695416a61c1d0e1865a9dd074991220a588f21dd46bd1075e935066909a1753ea516e61a0e26e99adc90b0dfa32cb730d3a5ea442f54e5786f5998e4f913414b156c5998e7f32833b1c50e42c33b8c32267eb1d1230c69ccc3fcde0e7d)
(k 6 10 0x32c28c9318d3ab730c679863eaf4678cf5e8a722e876184498c9d2f56f330a75b97a41d872d0fa3f4bd9385a96e61bf45a905619f4488793eaf6662dc5b9865d2f65a9f))))
(br 150
(br 133
(k 5 8 0x122b72cc122b744827522b737c5c63a2c0c1839368e44e72a70911d4ee0ca9144a0ec3)
(k 7 10 0x30cb31224bd2345daeb720e2ac598ee7daddae22cfb30d272916628c770a359a262e2f4cb31cb37dc7c4151b7fa462f4c313f07194828b330d9a898b833657178f91345c8924266a0b470cd22616546b744b5c1368f0794a9c335822dcc3818c30d71a54e31d8723828cd3e44ad731d546ff1f27f88312933bed4ac304f994f294af46b83298d220ca9151ade2ecf))
(br 130
(br 148
(k 6 10 0xbd13eb32bc3bb1cfa31c83966cd4585e99b2317a66c1d4f4708b5895e24d8e19a3eac4bd678c717acf539230a7ae8a77e93f5e93b1161cac33d1619b234ad4ed7)
(k 7 11 0x66c8c3ec443e85966c848b88b9194e0459659ab190ccc4e83a9120ef5d639f48ba46bd9cc2c574fa0fa3499c795e8b530d475444dccd9a06722d6a7d0f2bd11628d2324663588795e986cd8b8bd2742f4fb2f16a2c57a5f4ae9f53b2b8883489a9d06558b3642cf))
(br 126
(k 7 11 0x14f171865b94d45d4f2125e334898b9179085998efb09135d0e4e8c749ad43b9121825ea8e56a788c7c7d9111574716d438baada83a1e8ec325e90828df71b2db176badd3a22cfb02a8ca3e9dc4398f2b88a0ec349895c5c5b87741d2b61c8429f2b6186f2f4c32de2ea30d32ccc38bb354f29)
(k 7 11 0x10b19ecd21612f448ee6727c58b5d9e4e57b1111144d0b41d7a14f0766883af4186a783b365640ccd6bca43e94e8ba0e12b6196e9d2468b91783ac66618703679391f6160fb328ef130ef030cd258c33bc1c24c63a9cacb0e0e126c724649b0ccf81cac7d99a4ae263349199e7d81b5e534d)))))))))
(br 74
(br 158
(br 83
(br 94
(k 6 9 0x19a4ec743389231caf2c842d23579656242d833918e24d5e3ec5b93e5b60ca467a1688a4643d235b895a471143cdef9)
(br 96
(k 6 11 0x10b33c89a17054a49c88da26b7949f244c3b86b9ecb72dc16460b73985cb444df23e59e0b6754a4cf9183ab1e171f2bc5b86b96cf6164de4383d90e5b1fa6f2088733cfb11)
(k 7 12 0xa922cd30a90d28b91c4491956459a6850854f9fe49b3407b54c46462a5fe2a6160931527b88c8c4752637c2e522cc5921691ca44747549aa26989357aa60a22cd31238f923889054451d499a6a9678459a4751bc7b55b1c4a61e858ab41529899298d8abb34879aea9498858f991a52cd0691dd465590b48cb691968fd22c1a61e8e89fc4d1b48dae1237ea2d22a9059a470f348a32ac5b48a7622b7)))
(br 125
(br 103
(k 7 10 0x12f290713cc44464ab87b81c743890f1163aa4ab2529c9296ba322a53935c40d234ea46220ce9d0c681a440de2cc0d168daa49da225e833a752627606798eadc94a3646d391164ec0e3a1228b23621916872762215245a1c8ea7632b1)
(br 88
(k 7 11 0x197230b78d8d731cb78991b32c8dade1f2918e1fda632d1616e9340ccb548cb19644a2cd342865aa46b96e65b253b1d10e4b88765848b24c16b83796643956433044edfe5590e8b6385484348c6cc123a164c93488948a2c94845965929d5bc4413a876593b276872ac4395683639591a40f63d4590f277574ec756f19)
(k 7 11 0x18ea913e20c8727c42b25feb3192ab0a35e88728e9db35660690ba34a1d168daa56e930cb5e9560879e5965ea4cab2327c9129f599134645487b55e3264c743250a3c86bcb54b46c46cd30f3d97a2466752c19e5b132baa5adf0329f1b10332c870f48ca56e9d)))
(br 146
(k 7 13 0xa90cd4f8c9335feb3192ab08b5585b996abc74aba3c8eacc57516d710f64c7d521e440e527facd9a93087c7d560f29f57894d1cab19a9f13eff59865a443492665b24d72071d0f22968f50cd73d887b351d1beae52d572074321e89a06d748ca56e9d10323b1154835d470360848c1448bfc9c8a92763a6bc0d6ecf)
(br 153
(br 91
(k 7 11 0x1fe6b962858bd8eacc164794ea4c828f948d0533c64c2e5a3e4cf5e86793b1d1ae9b05edad5f8eace064750511d54b3d966f1968192d44d0525a12e699dc2d926b854912274b12cc0e3a27448c434e9239d9a44e9624753935cd30332d228b)
(k 7 11 0x3e4cb33c24c4991d81b3d8ea907fc7c932f5a62467fa0c7b152416ba93083c66768b6384d9fb1f2f41f50623d17036791d41cfd2470565ac4474d757c8704ebe4c93ea7e760bd8da0e9f0932259a5ec744ec8558b25fe206ab97b3910e55d8e25d7b1d0ab9bd0a22c6f49b2616b3))
(br 69
(br 167
(k 6 10 0x2acb715e43cb328a34a6248abc5789d3484748c456f0b06f65883a22ab24291a32ff638af21e649a4915bac4549564e465a44d75b831c6741c44cb40d62cf)
(k 7 11 0xab206b710f35ccb548559670f64a4c3a96663887aa466a244e87744a456e244888771a4488d31191926b712949acd930b0d7222658919bcab81a456e42c9332c489af1154b3c444b22072912e63c44fda2881adc5babc2de1e5848988b2d22222b7192cb25231d5640d9e5d2269198e10711243036788365bf4d218e5916663a2265b24fab1))
(k 6 8 0xaf2ac222c92f4fe0f25591b2baf55f0b0b22bc9f18eab9489d956c78c84f8d355a143f8d34fb2d92b111146606445292361e6229f5e9564a433c6562cf))))))
(br 140
(br 103
(k 7 11 0xfb40d0b206830fb2673f1f67934e3aa9146498f227449a06cd13afb25e40d334e865ccd161be7ea90cd59e068b8499c49d7d9e63ab714a9ca5627ca32de0629c34d4f2b20c7d92334d4e9f3bb04458819f53a034a0e3e889975512e444cb40d1669ce5fa3ec25cce48d334e93712e9d69c7c7dc444590605bceea29d7dc0c7db2e3ab1)
(br 133
(k 7 11 0x2658e0b72ccaf46d148bcb582051c5d1222f2d3aadc28a6924d12b366ce4a288b94f455791729c53d14a7a2e9d5b91729c930b38badd9b0f10e498b3c0d3b55c438499673f94956a715396832ace7644ca30de274d2b3abc5d6e4e44c8de55cfc25e7659e06184a72526f025accde99abccd8f1d)
(br 143
(k 7 10 0x24c4751253bfc9c87fa253f170fb7f93913a7e8ff66a7e2e14b1725e29e461ec9f8bbf41fa66c5d3eff698a71fb1757b043f5621a6b12bd3210eff10eb17db2c4c90e11d4e53255c8c4e532ff538b32c52316653962ff2adf6c7)
(br 153
(k 7 9 0x1174f89f42b047e88740cfb8eb2c2071d58b1c8e8cd20ec74990747455c65c9d074eced3e20e9f1a4438de25883b353e858bacc7e99a14ecd0f640d9a9d4f8b10c23da74a7037916b35884d8c3572aa7b4ec0c2768b5887b55d3a53bee3ab7)
(k 6 10 0x15345d3b4facc45d66c11f640cfb8e866c94fb87adc578fb40d8e3ed3a28b2b7e9171515bbee3ab1044e3ab721e4fd5743d66cd928b121eb77da4c0cd42a2269a7d82638cd474888cd49c3d6ea7)))))
(br 146
(br 103
(k 6 10 0x81a224fcd38eaa44e5fe294cd3e4ff414ee104a51f27d2762224e6ba8e06c10ee7c939475fe24ccb829292252d1229d475238883349d48ca4545298eaa41174313afb8ea2606b7)
(br 143
(k 7 11 0x156699971d54b24978992a5fec727694b34132ff638699367d1f32d252cd60a9c658a93e5821234d8eeab64a7413eff6087f88724e3aa92ad8e44455c4d3b45c6393e8e992ff033ce4c98b9390a6c97fb356689)
(k 7 12 0x13eb3121475fe1619db26061fec9838489860ab71fe829057c854adc7fa0ac749a9c4feba2ad8e1f582578c9043d072cd7482c7552b723a34e0e8995d2ba7d2571d82b1c87b352624cc10cd2253e49accaf10344cf20f2772246fab93121e6b9a489c743cb34f653887c44a594b55cae99c0c518a6af05b99a06879f6cb48add3b29)))
(br 103
(k 7 11 0x1fa4fcd38eaa41cd2334d4e45d464b4cd2a50a22e82b4ca93bb0432e4627665aaa6bbf6361232d8593b1539c8d7245f32d8b8414fb94a2449a761bd96a98eadc9593626d2b948a722e85a8c828b794a74d23ec51937177c88e9cc3f64669a7c5e5fe2f2ff8b86785a8d32bd)
(br 133
(k 7 11 0x4cc7445aac66a3e4e4890ea999688ea65295ea9c4e8cd2748942889264693265a0c1324cb1718243d1d44a9e3e4b51d33463916c9498995eacc4594e45c668a9324898ea2e7614e8bce4f9266414ab5386744e2e8909b225162262ec99684ec5c60a9d7ab7041ceb2d1371d4c96e1332d609293e416e3a87a657aaf)
(br 143
(k 6 9 0x11d3e4166894c8ab2cdf61f3471565ec8d4efd15e305121578eacdf648d4f0f17a5789d225662f42d966c753bfc34d82648a72f444acdf62cdf317)
(k 7 11 0x1fe49865a253eb3136839125488bcb5f223aff41d053ed92b71824156e069c5d234cb04415177cade5a152b731d261a466a64f95ea9c6586f26b17122fb5e8ab64889a0f3345c26d7a65bed6e304c71fa8e8b328e1eb72bc9190f60af54e32cb74ac35cfd91c1422cafa2c4c2dccd44c3c43d6e5e95d64c1d2729)))))))
(br 68
(br 158
(br 89
(br 100
(k 6 9 0x971261fc97276c14f87d10eb5558977fc7c3e85d1f58247c936690522282d24668fb3542ac41f48b20ab54d8c72d55622c8dad52f0b)
(br 79
(k 7 9 0x1e4faa31273eb4c2154e0df293eb341fe7db2caa18c6b3e8a3be53b10337ca44647d9dbfd9a2af03125828abc0e3b3314e44465d1c81ade530f10719cb620a674292965c9d869d28e1be929a9038282ed1622c1)
(br 107
(k 5 8 0xa919a54a4cab266252a92751615260c44379568546c2162249c3d4eb7)
(br 142
(k 6 8 0x552cb1c3fd165393b7db3428d022068724d9ab51562066f2058620437956595ba74439560ba6f21d861cc6f5b865b0d0630c948939d86f428819e46b2eadc96a9)
(k 7 10 0x2224152958adcc31296686f28ca760911134cd5ac2c0ab53b0449b36162d687415fe4ed0b24c94b0c41d820d2c15398eab08d5a98228a819355242d9a87a3a0c12e53b34de222b54ed0e25ccd498444ff0721c88a9d562a433a744ea3c54a1c8890e24d9aa7618a29292a85d4591b22cb2a921653b0488a4a94a629d09d29c9394b356f0f)))))
(br 107
(br 90
(k 7 10 0x1375f41426ca38f9969da1c48e92889960ce66a8d6241491c454e4ed054eadc454fd416929d87d45445a9e2244cfd8faac8e8779aa4616e51c6d1f7e84ec760620665c8e0a1464710e51945549348d8a38fbf622cf)
(br 91
(k 7 12 0xcd30488a0646d96a90de7c85493b1d81ccc4a56246c79518518798cac59a24694a229b28d822ac35a8c194863ca4d520f6cb40c53087adf29204f65590c94a8d3afb226304a9888ab15651d8c9d428a949a9c89834d8d37608f920729474889154465f6310f49a07375499244c476066f22651aad3a8b)
(k 7 13 0x8711f1167da7592ab13e10f116788727c88b3d464448d9f682841a8e22cf21e88a0b2353b04878972a4852688ea530366860c0c66a7cab21e6599a63a4c87a06889034a4792ae82a33e860c154e18219311489748899632c4d9564fc459263982305467d152658872ad8e64c7458e6a164818eb35f6b1)))
(br 101
(br 88
(k 7 11 0x1430cda0c7c4899a40d0599a3c0aafd0c97ea865d0aacd3584898e6f16c3f523373251e8b049a46fd3589b28e3e3250f19248bf481a1ecd47ad4339222d59220e913252621d460f233a0f631a6870ce69b253e7d09f2b89f0f24fa448eaa41bd221a5928b5b98e27ca3a8d0efb)
(k 7 11 0xc90d6475f61152222c31becc34f882cccfb64a741d4914988b08b4f9228f13e2761e8e9ac1553e878949ae3a48bed6e15c772dd3109d3c89d949ac4551d3b96efb61aa4479fa31833b0c930ce63518670fa8b82867438ff0c93392e63a4c9d8a37fa1e3e2dc2050618d2264a1d3a40cfd23b0523a48aa408a9143a7443881414fd33a8d9eb5))
(br 83
(br 102
(k 6 9 0x1272920e464cf918b17fd247ea1e233717f9395c6168e8c32de5259252a487d23cfb4988cb3e3f352168784a5230b44c49c3d6ef9)
(br 88
(k 6 10 0xcaa908f9d467a28888d38f9d4672a87da3eb53484446f54b3c1ec932ab1e3a4d0fb4982c816eba75b1c8d2b8892933c8c9fe4e4a988a52758fbf419467518936382146767c45a67d)
(k 7 12 0x9311a24d114394648cff21f1110b4ac47c3e22871112ca8d3ac304d214479f6933291a0abc74abc3cb2ab4eadc499114755641434a1682d248ea163ed465590b8290e93091478ab22c34a8c877dc456e24c47dfa8584099c6988a8c4983ec8e9288c159eb50734a56e2dd0b293231493aa724fc455630c3aadc85b3d462dd0743c8fc2ca3a561653a43cfb1143840cb4bcc460ac1)))
(br 91
(k 7 12 0x32464a3c4e96464922244c12762242e066f10b6484fb045254f85b250a44d0b1824e89d64c8e2226e4ea168f81a2c445224459220e85a22c99a88ec0cb2b51491649f3e53904ecccc6678b31d3250a16a4893a475471b2ae4ec4c1d5624e9932333e222c69127c4cd3b1d81866992910ce2cad526fb)
(k 6 8 0x1f7111f71f64ac44393e32556c11064f8fd10e4752efb1f63ed0f1158b3c23e7d10afb6488f974439564759efb54842d92632e242d9219a673aa4c27aac8ea167f91d888ff64a1d6ac7))))))
(br 146
(br 102
(k 7 10 0x6489f65adc2dcff8e9034facc1644ca4dfe5249382a9c10343d3acb5b8935384f96ecb09dd5d3e4750f5bc0c3260687a4d672907fb2d6a4ec8e8a564c5c5153b41860ced3e2769764bfd671f0399a661c5c619061dcc71665a46d268fbfc2ca9249c154ecf)
(br 130
(k 6 9 0x4facc5a9665bb2c49a9c2a586234819971d5b992608c3206b72224756eb316ecb4eca45391d5b88d274819971d5489fa4c468fa8e91d4eb2d6a4b488a6d82cf)
(br 137
(k 6 9 0x14753b044989353897c7c9ca8e8ea9d56c729eaba964992f99a2a3e48eccc549824eca54eb709394aa62ac5751d275571118e93a3864c7e2eb3)
(br 151
(k 6 9 0x47cc133c5488ec7d6a33c81c7d56c711533e2281926b71291f6cf618cf474c907dca53e4887dca5929d5b8459927d1fe67a7e8d2a240d9f1d1865b8ff204913250e67a756acb)
(k 7 14 0x48e2249adc4f90e5ab2c14743ad59621c9f2ad831f1174444e9831f0cb5ac75fe81b3c26ca75a8f91a7115498231c53b045293653ad4fa0b732cce7cad447ccf9faa465b4c8fb051a32452b1c913065a324cf30c87992b71925bb2d3a2a427d66304c755c7c27d662456e9d3c888a0687a7413b116191143d6e27ca3b0d97151971f19681b3d474b)))))
(br 140
(br 142
(br 88
(k 7 13 0x13514e7da2e99a17391339a859c2d339cd4c47d4e47d0b5a88599eb54ce6b3f1968b8cb4596a35ccb1968b1af1711e6ba3ea726853b1cfb4505a9234cd2ecf31c63acca38f8b335cfb498fb658cb14e20df6c7196b5409031ae599944196e4d0d75a9337db2d5351)
(k 6 9 0x3ee661524ebed9eb723e32d9eb50b5276662a4b58584ceaf0b63c4c2af0b3eca75b98642ca2aa2cf5aa8c4cd0b1654e0b29d5b8a55986d4d56acd))
(br 102
(k 7 11 0x1172730b1f641e2e7fa53490cf5abe48ba9248cff1626b967178f8b12d42de2ed76785bb5e524acd77cbf42c89f1aeb30cf4cdaeb77ccb414f33163589671f7d853c7c9da2eb385833df6b10b1abf1f7da9e5641d0333c81ccd1f20641d03999178facd3e30c8ba9eb347c2ca3e12e53a1453917ab9a49359c2e1e1270f40c116b77d96b55e07330cf81c7daf35)
(br 126
(k 7 9 0x4bda71f162cb0a2ac666b714e1fea720c539658e16243ad5972b11f33d6a19632c91a9d9e6d18e6988b34d9e5b56a8158ce45ba22304a52dc5ba8e521028991f44546c119e29666b78b867ad44f99e51b04274d252ade5ed7)
(k 7 12 0x53b0429ca340ad453a6ab10a7608cf5a8c758cac21ca7859870f27c5a98228cb19aa2ad70d76389f2ccab6090b5a881b048fad4a5518a5b2e2a0b38b9f653986a922632d46b52228fb068a8d14e146cf5a93361867d2d3e05b96616a38792f23e67a8dae13e6badcc32467fa5ecb8aa74618a35984fb0c6badd3a0b328d6e61a7c44d3328d6e63b5d4a1ff1f2173914f2b35d832d))))
(br 102
(k 7 11 0x7726a9188fc8d0b3789f698fd4150b6791d4d448e0b490fb8ba16771f32d21e85a4d86a712f09387b2cd78f89329e1642d0510e37be4829f2931fa82b5d9eb519e5a9337d837b054e274829f2cf6b8cf0de879f6a73b85aa9c89a1ed74984eca596b70c982a3a1bcc92162e27ccb24e5224d3b45e3e32437a1464a4e16b3)
(br 130
(k 7 11 0x1826189d5b8c319eb549d5c489921474ce2667ad5fa0cf5a891a2ed75b9dd3b49117475673b18609aa7608d7304c95b8c1325672d13330d3a16e7fa756634c16ea3c55fa2de3a8b1298eb0d52147499fe5bc544e9fa8eb3d6acb)
(br 137
(k 7 11 0xb5123538a3246a76bb0421d3642d261ae935484c8df0b2524ca4d4e25e85ce47ed1c378a9265271d1238f926d723ac955b1c4a47cc7d564751f4b62e4e51d25ac98591d10b41d56c749acc8a93a7e82a4ab538a929c9d7dc743e666fd4288d3f51d324455fa8ead52645d1511764c2e5ab7)
(k 7 10 0x11523e96c2c3255642c46a3a7ec7d6a3f51d16a935b8f945467a2a8fbf5ae1862756e5ac55972f1fa30cb78aa161fab530c7e93ab742860bfd151830b96846a9cc319eb54987ead43fe5a7eb063e1feb30fd499fe3fe2a236fd67ad596a3)))))))
(br 140
(br 62
(br 88
(k 7 13 0x10745c24d9ad31821b5a648d3a518871397e93b1788b3c272814d6167fa460fd99c5d23698ff2ac217578ea4d8e34c4e5fa85a8c5a88f919394ad1d518a369c459ea722241cc745cba55e3a276fb14e55d3caba2317878ab10e3354e19d8f0b13b41bfc66c5e7220f6b40c93276ff0de9a93b7fc5d3eb322e1339d84f95653c8d154ce9285444937d84993f3b14624d8e2534d66c8c2d54f51b3e06d7)
(br 96
(k 7 10 0x21eb310f5987b21cb323ea36ba74445061234d606a36bb3c8f90b4a55e2d5398884390f55ca488c2e2612b4e59f11216af0ff48dfa9ac7d463e430e1f351af230f68598667956102b54e50f119e8439354ca144d50e4cc7d9aa7)
(k 6 10 0x23a24ca76bb1c4994ec304cd0a49a7d6627c19d078786725299c1d3e7911151a9d869d0af29d8e09d9ab34909394d546af618930f29d59a6421e7a8a93a6b94e21c49a56a32228190351b5d9eb5)))
(br 56
(br 83
(k 7 12 0x679865baa457a6419efd5493230d3a30c8f90ac113e30e1e222abb0cb78eaa41d6164f96e67ad67a6b10b63899c5c9ec8d0b609154a53d2530f1238aa52d71531d5bc4c23a7eb0cb75492d3f53d6091d1fe8ea233d5aa1c8f8ee23e775289ecd420cd7378ea4f50ef942932cd)
(br 107
(k 6 11 0xcb8e9fb294555232ccd4ca4c44d3e658fb4952f44d6e0a589a7cb513e8bacc66903126fbabade6626466c5cb58f891a5eb78aa745483c99afb19b034e8fb3f45494a66c0d823f47ea06873356acf)
(k 7 12 0x9933e56c70296aa8327d9ec1040a763ab72d44755227d4a21e8eaa49921ecd4984860e8b9fec31fecd23e998b730e7a4cd1f55cd33feaa9f16e669131873d11785b36ae8ac3c0af27cf3576185d3fd6e266b78999b1d4eacc8e95e30c3ee7a475fe6187fa64c34facc87a3ab74e8978fb30e7a930b77d9324cd3d61a744740d63cbf64e9f61b3d521ac958a98eb3d6acb)))
(br 88
(k 7 11 0xd72cc59d3c85ad442d26a745c32e5232d9efb0b3858cb10f27e76b30691551e28cc12a536d77d88305547b2c9b5a90f35d4f3d22e545f6998cf418fb4448192e57adcb54d8b72169319f1118e69c7caf538fb0a89e5f6276fb27f039993b8badd6634c8fabc4993643c9fc0d1eb510e59ccc4984f53b54a3caa21da6fb65c74948b385881a6ca732c4fa42851e67a10a26c933c9b63acd)
(br 83
(k 7 12 0x31caf099a7b1328c878e82be474d45c8733dfab503b95e873354a12d4fca496a1c3d9865b93e43cf410ef99e8f952652cd42b0447502468a21af2316e61c2d1d3a88dade524750b67867b1c49ade422532342d17049ca61e214936ba3ab789849a3f31088a52b787849adccf6ba3b3d51aa442d8e25285b062625ac12bd0e25a989358eb0d4699)
(k 7 10 0x30ca9087a9487a3aa959c2c252cd5998610f2a29ec750eb35a8c311da88b335e7b3b07ed651d659d47d859a2d6e2cd87295485a9aec730c5ab2c969fa44e3ab34ca4c4ac7da7d82047c75524cad59608b1f67947aa426d523ed035290351b044c9524f44bd064bd46fd40ad5aecf)))))
(br 146
(br 62
(br 83
(k 6 9 0x9d113499fe8288728c4989334c14f967ad45195e20a5920af95a91f2529366a4466a3e30d5e99252839290ee4dc7d4621cab8992306916693113e67a0ff3ba659ac1)
(br 103
(k 5 6 0x222206a36bb04828f95193a48905103519a482ce5aeb5)
(k 7 12 0x18e47d3d6bb255631c55d4789a0a22687cf63ec95788999b2920e63a9457a65664f4cb196912266690f9eb256a930918a5a265994b255e29249a3e414932262caac44e7a9f57b24b5305ae10ec92224091f4849198683cf42bb4b22c15920f34727b1f7fabd964a4d71ae948d727df224cab27cf33d26c668ab24ca3c3c4469240d5155e529f3cc1d669d)))
(br 83
(k 7 13 0x2224463aa9091aa4f93fd5f4d04d54b3c16f0f548c32dd3b2921e8392d2be2e2a62209aa99ea1c2ad177c8af4c88a9b55245c8ba22c34ec8424c5a9264caad8e48c9193a2754b2914af960888a7460ca46093af909194a2249aa56f130692932913351e5a57be53a25ac74c824d1d949b430e2257a7553050d248932cd)
(k 7 12 0xc9558c95796e931824cd6e9d1525589d2a56e335034156acf048d3217482c8c9954b1c64932af12948add261aec12d47c87cc166626729aaa3a415034cd156badd3a304105a4a75ae33522b767a6c1e51326463a94474ba1767aa9192cd498d7252a399a22729878c32bc550f2a54fc1c5b9176ba6d3ab3)))
(br 83
(k 6 11 0x7ea8d1312b34c169244d057cad49c8a334af43e56a3e4a4b0d9a91083c14cd61a3e20a48cee4165683b0d5e44c57c1443e52a8a2aa31863fb357a9912b22683d1c15f239a8995ec3e52c1)
(k 7 11 0x18264aac6493a14985b2526b5216499a6244335154c98248a8d9ebd22e41513498fd45cff8f9173fe2a122bd304af92390a0a41d1789b2616af2527c8cf4c9150677fa0acf518ff0c94f905919fe4550761a755e204693e4c91929d20a46df2cf5ab2c2f457a6485a0e334b59eb252627d2913ef92653ab3)))))))))
(br 124
(br 98
(br 96
(br 149
(k 6 9 0xa123e48d42d712545d42cf20a146872467b5090567842c5c5090f45e768720acf69a9c4284298d132724e50e46a8c2360a7350adc1398ba3646146b7878236467b2b28713346ade0aaf)
(br 135
(k 7 11 0x9aa74828559dc46abe6b6d053accaf85869a9c42accaf4382be9f35558a111359a156f4d1414e62e15e52c5d0e4d5232967ba9451a0a7b9dc829ef4f55894a8428d43392156f0d16e55843acc91aae762ae3e2ac8b153410b320ca3a59529caaf1729d5f3d)
(br 107
(k 6 8 0x52cf651abc0fd519962e49646a10a122ca713951542a38b89ea9cb728e1afb14e22691a9c8ba4648ceea32465192339add4242d1714246c8d5f05)
(br 65
(k 7 12 0x1ce3f3d3dd562aca16789eb1e47130fa1f4de11a9e9a47d9189eabd4b17247050a38b87da0aa767889a0aa76390b21d6610f0557d1c42c87599464f41f62e9db4d055389e90548e76690f247e269e9237ba14469dd562c30526a4f646ab5785d0bb054354339)
(k 6 9 0x166fb27a5989e9dd4628626d314e5994228429a355f05091a4b053b8a72ccaf0deaba78a320aa72ac55abe7a2dc2355e31caf2dd430516610a46a856efb14610acf5390d50b4ccf39)))))
(br 144
(br 86
(k 5 10 0x1264182902105921ec872ac9d1565530d43591323c89d649f40af649572515e65cf4f2a5)
(br 158
(k 7 11 0x1ae20d1aaf16e14e8ba355e29cc32dd3b0f04bc5d9610e8bc553957b4c3aa2e559a62bc57b0ccb15e65c8c55662932961ea911a2dc9309357a361e4ec22ea33eb5d5624c7e95246abc87b2da6b913a07754b0c4b926b307d3c91e85a2eab9d84eaac5c952b38f88ba5c4ba948baa5962a45ca14a514a45d0a30a34308b2988358ee6152a74294f225d3a2e451429f55ec9)
(br 126
(k 7 10 0x264d3262a1142aa8a1a79d45395e416c226252aa4ca2ac5520b31294ee8328e5b8a38b91755849c9c285471782b5c2dd23508c32dcaf061a85464b95eb98285ca4c8ab0da72b0c3548855089d284c314a196d39bc5ec2c9)
(br 166
(br 100
(k 6 8 0x12650aac24d1f5591f21566970da16f133fc298ef1746abc34e2e32c7724d86a912b61887a2e775583ba856e24a3e9872b117699dd5e9d)
(k 7 10 0x20cd70579b4ea1547d152329173bcc5061254c4ee9d6b8a333cc332c61abc4b88d5793ab795c14554ea2bcaaac298aa48ba850614e54cec9db3cc30a92e60a9395b4c126558b324caf46a145796e619566d5c84ad4232d1b45069a34dab9b089916e538a757a341948d5c8408dec30d361a4d526d0a93b8994687750a76630f))
(k 7 11 0x16164c948ba0a8f90535c5b95e69b264a7714292a0b2b10a325263e8d321e64abd1a1f46b89387a7436857c3d1ab910f34d0536aa45855e4289323d522bc309a7614eb24a62142ccab2e4c9429f4214cb5c9526d328559f43e94a9d1563086ba5cd3368af15f0f46ae435d56698ab24e1e829054eaa416e98c3c87a46d74ea841b5566987d161529b55e105522bc45d42b720a2be2ed34eb24ef5d)))))
(br 126
(br 100
(k 5 7 0x57a84558579ef6154857c4c5b95661bdd43171422a45596e57a767b05)
(br 130
(k 7 9 0xbd127272c20de5bb0d432b1395092717b2f16f2ba08ab2dcc705bcad4235d7a6f98c4c143611034995857a4ea8a067a35c57d1c5089744ade8214e5495e8115e2aa86731716e28481539313a840d449ca846595e52d3963cc50723)
(br 105
(k 6 8 0x284898a18d850ca62e204a18aa0c4c457a0491a86262245794e81102a3a46a18bce489897a4c2bd0252d42c38a85c94b512c28114e52d0452cf2147615262a9ca862f2b)
(k 7 10 0x2bc57a0c504a0c8c9ea368bd5506455171278a8a38b854cf627416baac8990645d136b8a3c3415f4741a561bc8b6bc54318cb2bd064acd716e57ce547179b857cc425228e8298d1cee8322e89ce4a5857bde72898a2a8cf78acae46a1))))
(br 138
(br 80
(br 86
(k 6 8 0x1811474d22c4954d34b0c439160ee5790e6961aa44c8a52ad162dc519dc8f16eaca1d860a58b9568b16e558ff2ad46fb29251e724169aa094d414f79bb0c6e79)
(br 149
(k 6 9 0x15e2e50a8d19e1bd8635d260aa775b85796e55105a69a6c29d0cb34d2625ca3126d367843a7434d0e790f2a36184b9466f5b84999633d4621c43a8d8625ca35b8930cec3699e6c2bd)
(k 7 9 0x30d5e10ab77d91769c34449a6bd18663a721e457986552945491769855c3461af4ab393ba0c49e8a49c2ae1a5ec8e8215f0515f4b16f139488d2f42dcab2a8af3dcd30d9cc3c1ee4595e61468ab0f2970932acf22adeea95e94951449df628c69919dd3ad7)))
(br 64
(k 7 9 0x44c5b96633cd7499e45b9861e51349c3c2c8d763c142745b966797d895a760a14f2b69d24087274f2c3878ad0c32ccf29d31df643cd74bc7c6b917469411ae972348b83fab58679878439dd2b6993d4e5334ae0aaf)
(br 160
(k 7 12 0x992e435d560d73e932772f5465791f32ca32bd5a79044af5060deab6b95aa915a42852b4caf3c8bd17b452946590e32d2347d2655d570f0932ae1a2263ca4d7ad719e43926ad549c42ac991475eaa5060ab28e46bd2bc51a7acb156112f74f5871f8783c9eeab054946f714a7955c7c51952cb03e91b2355abc152cf4bc7b8f3234baf5ae61)
(k 7 13 0x9eae44e8835e9127913244c1415e53ae6d21a65794a8d414c220cab106d3195524cc8b414d3033d0ead35d52fb15e5ed1434d2622e9734d9645d5ea53c857b4c528af0c649b4e5683052952cb3790e4995747d562756f0f10e7b891c5cfb3ca0ad71f649d2f828a53cab6a271))))
(br 84
(br 152
(br 100
(k 6 9 0x3bd1422ecb3791f24d862bcc34ed347ba168b8f7a79173bd7447d6612e4591f176595e618ab2bc9fb0d3b3d)
(br 135
(k 7 11 0x8b8b0b4e8e870ae859ee8faac4c89eb4d4e27aa78fa4c27ad33dd0a498f74188b20a7ba0d5e20a7ba0cfe50c50a8d0ec31ee44cf75591f24d6624c49af5a62ba8faaf3d04eaf6a30523ef761891a2f3d1a645ea3053dd966f)
(k 7 10 0x2ac46d7a14661ce61aa121a45d134f48ba270d9cc1430cee2848bd55562569d146bd1135ecf50d9190d1fe4090a2f4cb37c5da645c899138682aa857b3982a0c86851c5d4245c89d0485a1a899137bc8d56d7)))
(br 134
(br 156
(k 6 9 0x4142ae3e35d1247cd720d0421df6829a643cfe34cd2196fb6ba0469a368f8ad2089315acf30c37aacaa29cc345d5d53c49a1e1ed06772b4d2a1)
(k 7 11 0x294499f64195a196579272915723126618af3dd571f87855c7d2311f899ee716bd044191f48c6192643ca61e5055aa11297d92341923568a394a2ae462d123558579fc8761d2c27acb919bc24caba094161c7e1e49d1715649a2f0f252fb0499e6d651c8daf51))
(k 7 11 0x14d4f40a71bd27135e8d7226d343e9a196aba8b0f9e9c4959ae8792b44d7a2974742d132270fa6a84a286baaca2b26163ec5162ec94084117b45a089585795677649ae9d08335eba2168321689b5e8abd11744cd72a8fb22ec3349170cf7dc4ebaad50c944e90f9493d20c9e8df0fa080aa835e843b0c6956a867224cc34a41bcc99ec5c2d6af32c326d73b9ec8ea305)))
(br 78
(k 7 11 0x46cc48b8f787a628110f45d5e117248a2b727a408eeaf98b24106519ef171930b3ba5635d2b43e524ac91b5cc90af2acc30c63badcc30f98a8448cd31e457b262e297354f48f8b72bd933187857a62c90a79ea62d719298c5c48e7a14f3b22e37d5cbd98c3e0b51)
(k 6 10 0x1470f28e89a1ed321f0d4c9933115e33d4e0a746cc69a15e48d0f53a367a2ccaf13153b4e1a812563b885a1e6994689cc69a1ee6985bd6d4787cc61aa1)))))))
(br 103
(br 86
(br 90
(br 136
(k 6 9 0x28d138dce5270a925e89a467e20def2509c9f512555133dcada5e1e5574b4897335146979f625693d2525a5c54aaa3251a5e7b8b99a8c320d2f106f7638690ab41a4451c6441d56972d)
(br 80
(k 7 10 0x25c408794790b4651522a8143b0c86a2a8c88ca6f15979157b9193ee262728a90c19e725982a4c1e51e57c455034b3387d4b95d24e4ba972d0eb390fa18ca934c550ea312d4b92525e34cb519a591747c89cbe7205b3ca7e2a83)
(br 72
(k 6 8 0x8bd2447e1624e27350ee42c2dd1f17a4917aacb42ac69449270ba734ec9411e8744cf7928cb24c1cd6e49dc424c318e743b79a43caae9315)
(k 7 11 0x21ccd0cd86855c4e3e5b0b643956619dc21d46cb21a45c9cc365a16e2a454fa5c88b8538ad248da5a9a8ac94c4992d2dd6e3f0d66886b341a4cd44ce4478c358c51a763e3dd2715b088fc5d050771a6924ac47cdcfb4986308f66b0c97a4c34a8e3f1523693afe8b8690fa34a8c20c4996e829bb363f0d12f8a8c320ca3a592f52ca395c66a281))))
(br 102
(k 7 9 0x505fe99186499c44ed1f23647ea2933884cc7e421e424d332114e9196a5c4890230e5a49c141cc8330e321e430e2e8aa448ba3626e1a819691322673232831064389147b0e3e4fd1b4548ca3e8da2b51236a8915b0906812268aa4526fb)
(br 72
(k 7 11 0x7d30c979ee1e5213dd8715117445156188f264a74bcb42267bc953d9c861cf64244ca318679187378a89929c0f2c745d2788b0e5aab0735b82f49336ce4b685b926bd9ec54fa24c20d1f2d53890a2b5924d870527a44505a8889a36891551e6233d9c85b8e64194b61c5caa87330c53986839ec465a25b3d11e870ab21d86791418fc4e2afb)
(br 84
(k 7 12 0x11543b0c47ccb90847cba175965bccca324d2e10ec350c645457a242f71e596126c350c149e850cce4a126204b716ecb1729399c6511a8834a051118624d1330cb634a867211e8710e4793626ccb29812e71acccce6619e40f649ccd428fc4e2afb)
(k 7 10 0x7d95647932c7172266a1ae6429722e44444a8450c842828750c5586444a11fe18d43154852e1027f90da88a1445f621688a3d872d639e4416a2908559f64bcb6224141e62afb408970fb15043c55f6c725a20e4a4b64e24c8323c95a669b9373ee8e15686878ab0d429d)))))
(br 92
(br 107
(k 7 11 0x29c932a4c1037a148b12b44d26913054f0522a27d8212d2333339926a766913445194351554bec8a9524552d28657626c13d93345915232a949a844451620437b2e661428b3184d51196d0c9688fb36333339886a232d3ec97a420a98aaa27166c645d64e9786f216570549a5ca99150952165b11a1897bdd2644c8a88ba565b4f0a19cc9396a2450ce64993f3de273d488953dc3de827dc4d52ab)
(br 79
(k 7 11 0xcb44c9313349c142f47d8a88b29c3bb0e5a24c89a9c99a2c7bb0d5220a86ccd1325ac360a848b87f8a889c5d5221aa1444618e72d60bec4a9ee9a854c4e22ab2664448fa2219b1b9ad54e611c8b1f4fb49a5c899133b92d3365622c6b24c4b9dec61dca1186810ce19df64ba4e9a445151dc414cd99c641d5272b2363391b939ee3bc4cb6b5)
(br 72
(br 170
(k 7 12 0x4d422c93a8cb48299a89ca47ea5a2ac939084bb2c93a8888cb4ea2275d3352d949294847f8ab8b8ab25e232d20d3c6192e19b2d5a9294860a1054854f1709790849a9d9b1b44da67709334d9a25d1712f1196cac445133f5567d9174a5218287312e8ba173324e5a2d697c5c669fa5ec4c5392e22e6f668a72ec6c3ac45a69b14e3f60a0a74297b171361754f1169888c2c539871f45c8b9117bc4d573d)
(k 7 12 0x499872d14e49ad44b6228abec4d8a726ce6485270516b136fd8b853bf53d88b4c4989b24e0a4d5157d87726a7ea7aa769c4c4be2a4566a23685d0d1f9682d59b350cd22e663f8fd3dd571511f45d1b66cb6924149691b7ed3c34d057e8ab96a248291b968d3415fa9b98889c1489b4c29e3e89aae7b6319a8a866a2b498293130441469b36b660db425cc669986959688b92d88b4e7b2b))
(br 149
(k 7 11 0x14e50c5429e2e888a18aa1416d4e29df61649d8964d50a49a9da6cd0b7508fb27ad34d821543053ec939054f50a2659ad353b0414288b4d363dd263ec9e99ad353aa4153053dcc3478d34dc8abdc34cfb6699d2624d131a649b354eb50c620a7da144165a46ad498a3e545157db35264152126a49b3442a85a697)
(k 6 9 0x1134355243515444338ef135aa4c1272d44d6a22cc18292d19a96a25f622282c9c66a7b1748490c4da6a71427d92f3ed9a14315445214bda69b)))))
(br 80
(br 90
(br 149
(k 7 10 0x4fa9252d074525e89ce49ca93152628cad29c9198ad34b4889c95059c841c5d13a287d24479236699ee89c962abd29a4ce4a45d134c441c668a0f248d24acc662a9d12788a2a4546998641c469624a41c444ec5d15518b7275157b84ed2434c5441c960a454a318213ec320cf251d2e332d)
(br 140
(k 5 6 0x4b40f2ff96d2ca6915868c30ab2f0d3978d3a5a1e5a9f)
(br 68
(k 6 8 0x49482a5f2d09d2667d92a1a4968a45c92c450d96d1c49492c14fa236874bc69c4c3c90b33c157a19c89867829a61b39)
(k 7 11 0x27c899134f889c36724bc8124e79969255b50d0ce810de7d1e62a9311112f25a28672273342e72444b2c5e5a34c791ef254b52f8aa0c0eb5d92a1a1864994624c31a5e9e75968244d297d1e2a651324e44391f254b447b0c8f8f78d8b99f73989a4cea51d3a2449927226e9344d23498a897ce44c433c957a12faa9765a19e1a6126252c9792a7496a4a97c550677))))
(br 96
(br 140
(k 6 10 0x4b420d1b451f43fcb74693a968458c28d24a9d18693cb6b217441a3449cce41a768a0b7a5d14fb2b0438bb591f49b99a264183ed948b97546d7)
(k 7 12 0x5143aa5e93c444bca38b89b85cb4a28a751cb789a422f62245c9986114f295ec4e0a2571125ea585bd2c4da56a3348478ee61d2c850959d546619064f48c5e5b550a33a89a28c4e4f7519bcff266b7468309ef4510b44edb390ee4dd74fa2229f122b706189a22d310ec329e4fa728312d51656a32529b5e8831ae9b051ade964b533939532b4ec94227293b84147ba274794ce5064e52d272939553f0d))
(br 94
(br 138
(k 6 12 0x959a4698a334cfa791f63792b1dd861e51b1aef73ea4421cf74b9463dc4fb4d5235c34cad3a1ee52ca33dd2f31a272b25e899ee771ee89a6d23250a91a6793b9370d)
(k 7 11 0x1171950d2668bd5461906c714145e56a3113698aac4d174960a52c94a5c41947171333193f9293345eaa6120a56cf7888a38b9bc524eea791f2234b49e56c396a44419134165645d136b91b28c52e569522f492566b9229989f985072596a7498826da7134164a14e699875f1ee2260a17c9b1eda7339c889cc489c9489a36494c369a7c89b5e8aa9))
(br 91
(k 7 10 0xa311522b2d5195244c49696a324ca593349642594ecac8ba4245e5a4b62a27e8d54819e969f957130fb8aa4c89a2ea34eb5c46aba4e827f5d3ece5218287b9f5330f27b9331dd2b4ed262a24ca306f8aa2e498538df1751d2449882a2e8acac9b31cce5a91)
(k 6 11 0x3c90b392728a9111be5a911a626e6624d22a914618f2d3c87d117446aa4452b98cb420a7ba22ab9cc350a415152aa4ad3f257552e9572d4891914996a0a90a2b2b4e88ca749c8f74fc3552c3)))))
(br 74
(br 96
(k 7 10 0x4ebec4654f1f0668defb2328691b96b4d4e122fb5b9dc35cde41922868619071744d11435f60dea744c4fc35a6850de22ea341848a6c3d986194d739a9c33886a4b47444e69f7d8378fb171ee9cc9441c3412e4a86a7da6bd)
(k 7 10 0x435192459afb0cd8ca1a1de2ed319648931245f646521245a6a92429c93a5492288aac668fb2327db34ce22ea941425b0d6690d44552fb6b9110ab319472d32d22b710a4c5fa185a61a69f445251271865a5460b314e8d3262fb6683f4cd98b4d320df2513d4c5471719a0de9b27e5afb1558993d25b318bb4c619251868bcc54626ca35bc1522bd))
(br 68
(br 90
(k 7 11 0x8da4c832228ca1ad310da08869a65a8ca8c51d4521b397d8959231b2b6a299c43622d3a0a331324a9887d0fa34c34339a642e5b319c919958fd495230507520e822dc9c913419a66f236414fb89a4e6216c8724e32cd0fd4b6228b87b94717145a5a5b114164a1464bcb632cb)
(k 7 12 0x6993d4950d7d922a909692b8ca0a9d20a45d197d91769b354e19afb22286a32d320acb54b0c668ce3ecab4882160a45e5a1cc3bb36329d1132233d435f632e32a96badc88a4a336628690d6b89989192a1aa92268891b44d3d49553450794b9314453a48cb41af1398a1acd7d92d3f44f886cb4859278699d4ecd1ae27c898b739906d798a7449aa45b9ae91828910ae2a4992da7da6bd))
(br 62
(k 7 11 0x66bed05132d307e8f2c74caac414cd48adc27cd38a8699254560a9b48af4263474e498cac8ac662622693a56938292b0a5cc656a36583bc147bb2c6692b22677829973148ad45581cd3989bec4f622d3539ae34c9e8a34da0c53b5e1a14f2b14e51b5e32c1)
(br 134
(k 7 11 0x871a451a644148dbed19186d34faa441b04389194c8991f627da68560b34106a31ee995a87d9869f54b2c2ad321c49f54866a9ca30aa34d9a9f60a6c5591312665ccdf607199aa57a1462154f0520a4ce2626ca766bed82d7)
(k 7 10 0x20a35d565ba744f49d7d91131da64d9aea915247d361b49d53b044e89b548a726d8209baeb060a13e48aa5a6bd063a9dfa668cd29d825a865aa45494ec12d53e2dc126d332d86a91526689d2a441b354ec10cd53ad65613f49933458e2a90a932b05af19))))))))
(br 123
(br 86
(br 144
(k 7 9 0xb908ba5eaac922a3a9e4494a70f26487550b0eb2126975caa48a89da2f230b753a2e47c7961c3c538a7add26ab9ea443e9434b956508a12ad8e584b0c3c48a0c8fa22ab1378a8834dcab92a8586222c34f5929d)
(br 136
(k 7 13 0x30d0f27443c20d4e2de2e61c8e7a30c6992aa45ea2e2dcfa286b731d162ac8d5389caad8611a45cc33ccf61f150f216e972ad2232cb70f24e90d5548f4894e2e18eab284c91e4224f2a52e432cf64996e43a2e31d56914585ba454e1934322e93c343c8c74ea85872d24e13ac921ea5a24919a8ab196619574b92943524a5c95358a823d1252d3b508a5a1cab48c944bc365ab5)
(br 80
(k 7 10 0xc3918c32dc935a56b250cb459860ab92a1a8948ce431c8961863a2cc34889f30c5ba249392e935a8b731c63b0d3b2d0ab63893659395b89f24c49add6a28e3029d244a39e693373023ccb43cce58715)
(br 72
(br 168
(k 7 11 0x1331513253cb424d964b4a724d6e0a99da2e43cf47961c3c878c345e1a18ea745cc3968b731cc347c930fa61af62aab049d565a30c4395693868b72acc324e2ab50c725ab70fac39e91718727868498c72de662dd4e5a83fd5587231865bc5e9305)
(k 7 10 0x4953912e5a88355cb43c99a5a839aad0b43e5a8924a4965a05b964d796c960a9d13516a61cb61a51d3728f239284c94343ad49b87b91aac91c1693151155a85aa244996a4bc2c5396a61c54528c35bc5e5a1870d1331cc935b987251862bd6f170b747c560b71))
(k 7 10 0xc387a1a82b342bcb732d2e558cd828b722ecb3cc5421f1f618b91e62a0f3155488bb2c96adc96a1b050935b91747d86c966d44648794162a41410f1f87b0d9a33457851c7d864d5374bd27155a87918e66c1445c8bb0d9ac90cd9689312661c7c519863c91f498a8b732c9689ba871f4b62ac386ad6a281)))))
(br 92
(br 97
(br 100
(k 5 7 0x50a1449bf43e90a5589f969491573d7ea441dd3eb5)
(k 7 11 0x50d471508551a848a89386ad428e221270d3f56a0ea499dd4243482cf49b8ab9ec54a4923989059ebf6c63f52d21a85a2f4f04b48cea25b0b414de16b0b47d26770a322ea7699573daaa449192d454a90ee86b054247d235591523e93a2a775aa7c4b54e4b4fe0dea72ac1fcdb6129860ca49bc542169f2d3289bc548fa2a5ac348a90b2d44898aa4913052d14612d42d7d4ed32ae7b0f))
(br 91
(br 100
(k 5 9 0x2bc1113ecf482a2f2b4bbf44486324d3d57a1427a612265a1848922f3d7ea4441526cd)
(br 135
(k 7 10 0x29e7d15d91a2c27b112be4627a8551c5c408a342842a8c489ce2e53d312daa6cac5595f3d3e8cb2569eabc91a872d4598425d165188aa4448cb556890a34291a28d4227a9155a9c668b220a55a2c55a9d0a93)
(k 7 11 0x850c253a444cca5c5d3e0c31795a5c0bd449ac8897a7d4f94111317488bd45c5789ec5e22153115ea7c4449353a451a2449b22a8bcad432307d9e88bcb491a268bcf6aaab22a9984da7a44cce2e19b315247e95260cf646121a7c2d2313d91a43330c244c5d224545186f1429731c5c183618bc8e5705)))
(br 85
(br 107
(k 7 12 0x4447310bb9a4c4f52254c8c4f51e244a9a0c4c8a9fa1f55e12396a2a711495062a53e5b11262a09849ea9f21429130bd37d055211597d04415154465f4f1137ea2b6b4894c4465e14c919dd32434488af309f682a3)
(k 7 10 0x9bc54fd2630d14f3d13d4be2227b238985e9bc7f8b911137231369357d5489a469f22258429cf6460e23e94d26088a2c6f29a9c429172c90d4c4de7725a91a768f69c3c504911f4a624230922859e836c8410b3d8888f878538bcb44451eb512f88a260fb3d8bbf5a6c9))
(br 105
(k 7 12 0x27aa315582a229117b2b0bd51c3c284913252e1d4b5a443a8fea30fd1f5314342f65eb5d552264a5ca68a35ae9221e95a16ae4c49188a9cdf172c2244c998854cae4228e97cae2a27a913262232e1a1165a94f7525a958cd98a661e93)
(br 101
(k 6 10 0x3249712e64ccc43c8aa5aa9cacc2534eaa315e519926309125c265478acdd4228f0d444a3a57155a86b8a195c546bc860a16b114159221a98ad45aa645a9314cd1e1e93)
(k 7 11 0x9b11a5a8aac8c978b851c8e5614d926327a4d92b51a7c4d90f22a912984894d2e24481122959f49690f51ca6456564d9d56a1043e83ec852d24288bf5054294d92932be10abda18a7858a314705226c92868a8a1a9e0a8889951c8d3e1f48b29c42a2a29abc2146f299235192d97a5c4ddfa4ccfd4552254a842cac229c97a5d0a0cd91a9cdf0520a12d484a68557b2526d7))))))
(br 80
(br 134
(br 68
(k 6 9 0x9f45c49ad44b61620c1fa4556c7116519394296a50ca48aba0c5429ca3ad9573948837aad52c313e1a43eaad2221e1eb7)
(br 77
(k 5 6 0xd32dc20d564f9fc6396e42c9ba5b475aa4c5e98e44488c2c65d1d6a75)
(k 7 11 0x184f6af137a3956c730cb70b760855b1c5189354b0cb53a849956c7126184934394ec32dd22304b52dc5b8a19863e25a949866619e4ec34f8b532c29e52b723e96a2a214912a435b0652c3879944393e4ed2645d7a184a3ca4d36088709348c2c49d1d8e2a496a44c10d6244a949ca44894153927150a31ecaf489434f8429ed06610a1c54a3bf4c21bc93489522bc37a4455a14a99c9d58677)))
(br 146
(br 94
(k 7 12 0x1e485b040b520b1c42d0ec30eea30a35a9529ba39d44b92628e93699234151513a6096a595bcac6096a2a58648c5d1525ac4d11455a69f1153c93354891a7c9b608ab26d3ad7030d565a4e430e2e85cb49687726d2b91c56924b66691)
(k 7 11 0x2bc6196f150af2564da0e8ac10579d49f22a31cc283a2982b51476389b51c438c29f5a883222919d4d760d742446b906a96388aa456e53c5b9ac379d4328af95985828d22e122ab6394f2248a8ee44a9e9161845e562bd3e7913644a456e13e7753c49cea9b22e8acac22a30d1d061a69b4f8d32de564d5acb48a88713643b04af0a949b1cc32de8e3049192d8b92182ade562ac9b20a91b05ae9d))
(br 170
(br 126
(k 7 11 0x12b4897453986851944ae722acc32de427d25a1f6421829b8885a9a4958c14d9f6ca4d18232cc72acde246c1246c7539174c4498b643c456a45d8675126618c95b8b730d170fa23ec32dd2298d7c30cb748a63333285aa4cab45cc30ab6396a61a0cee22ed332c51d1799ade5661)
(k 7 11 0x2534f20a8bcac88a6cb505b98721949115a8752272960d740a755b1cb742841b1d520ff29192889d45b9bc2ae9e95985828d0b58895d1231bcee2de564dd1652bd0af2f4b78b94e22f4f6185bccc5e96f17117a7b0cf215ec931c53adc45c753b911a7b0d0a30c770c32de1e8bd3c5b864abcb78bcacc21114292e4d246499868b89b85a22750ee4469e959856b2d))
(br 152
(k 7 10 0x9f43cc93ed74a3a561dc895b61eb52566b8b722eab30d922dcc387a744693b051ae648649355e4450f6184d2566109a895b831abc0c73330adcc3488772bcc70c24ad4e4ac48a6e2eb722e87b0d3a09330e9f0f16f2b5acb41066ba4c44d116baad8e22234d13a3a1c32cc7a3a4c9f5a9112831b44c96a23235b8b0c8c4ec4586fd)
(br 126
(k 6 10 0x2de5a64c6ca9c4c205a610eb56594761939031cad3a28d132d5b81cd12b713944aac4eb0d931718e51c932457a27ca3a4d6a49d8620b2b5bc541f491a08ab1568b16e7d30d922d5a711)
(k 7 11 0x48cc10756097a4ec442f673050b724eb5a39ae16e619e4b5b6849cac6bb1c95adcc34e92b35c4fa56b516e27da661869a7cd73e9e40d517378cb5a84393e892469b9dd8627cb71fcab35c55b0cfa915ec542693a2f44fad495adc9cb0e2a16f33122a72d43bb0e160c6a393eb530c1e459958b54fadcc90ba32a462f2d))))))
(br 74
(br 97
(br 100
(k 6 9 0x2744eadca6aa44898266829a75562af311439dc84cb47c8b95643c455242c96c3d1110e45c5d6f3d)
(br 135
(k 7 10 0x242a927454b344b53a29cb766d3c9692d66a244e63e29ab5a72a93342bc66d84a62f4cac194889151a79134396c341e53a287214e52216e5e87957d2c5e95f390fa1f68a85608a508548982a72dd9a2633907a3cc8465b35533d)
(k 7 9 0x2a6632324685a1a88a0c9f13d91a162a2aacf52d88829cb61a910833b87d4297a304919292d988aacec4faf4294a348cb61ad31526081966f98aa50650c4ea2491b053e49d0b5acaaa622d6a1d467b2310a57add2305)))
(br 91
(k 7 11 0x10d137171225328c5ea2252d451233d4c62e4a48895f172f51b231119ea5aab1451f5319589d1235e95ec14f89ea148ba1a4e64abd2bd23050a9469561114e9ecab29c89a2c668fa93a78888531ad5e2be632310a57a1a214af98a8e2f0f152669114e89344c24e2733262122ab9692344e2265c5e7ac9)
(k 7 9 0x35c98c5c43e2eaf19a274cd388d7276222bc45d3ed32ac0f2d38b8d399cf415e972acd396c9522bd0c94153e519235392b26c51cf48b83ea1b1741c3c41c155e10ea7047a7c4fc354e8524a1be2e4950d4faf5a6c1)))
(br 134
(br 107
(k 6 8 0x31c4984fb349182824d227d2252ebd12782b0424c9dc7d134c9415483e9e4852a4379123ea457aab)
(br 101
(k 6 9 0x1a67d48af41870f4cabcb70c3878d316e1293fa0d870f38aa43b936205061944b547499de1e24c21f3b499864b5318b9dc49a6d22b5)
(br 77
(k 6 9 0x935596a91156c109ba456a24c2d69348ad6161118da0c8da4556c713e2ac3066705266b548adc222c11220899ca46d688af62ed3)
(k 7 11 0x2dc608b730d22ab0ab2d52244cb499866a44c1aa8cd112a90ab6190b6396e910b2c19cc140899692766a449da22a96189f29e44a456a1868310a30c873b91749e7a9107142885328913ba7d82d3022e43a265ad35a97a12d24d6a66a2498aa4915b82771f32aa438a7a4ed1f32a449da3e50e5a896184ec6561c7c1c465a98d39dca5830f))))
(br 68
(br 152
(k 7 10 0x1a64e488a26d732556c708bb4d050591b59a20d0554c3d4ec310f2af0511a4b9572d4e95210587aa59664adc122936396e246223f48b96f2b06f559264ed0e24d6f0f539051931114743993171474996e61c3d96b5)
(k 7 11 0x7ea446b911698c91224b4a932622d755b1c4e91169a0a274cd2a61e20aa965b0c55a9249847a465a1570f3262243cc965adc274cd1053ea456e1f5a621ea9659115052d414335870f5386f24682a7c1e4852a44551337a4682ab0a933682214a988a9daebd15625a82a74912a58613b2d5b8a920aa0a9c559a6915e9114ac4e97a96a456a2948ba0aa922a21e2e45e2248ad59725))
(br 62
(k 7 10 0x32cf290a646196e9d22a6598634d054e84689f6b957155ea441369d17a2ae931548ad424556445a648c91ad48bb4d4e28caf6bb041de0a5b891137054e9390d34150f53b0c65abd32544fd22e0ef4d878fd95b2c20acda8875275fa915a8912d59331)
(k 6 9 0x45522ab23ea915ec1091559a6bd18222a9d48adc4549791896a45562446397aa9122c182854b0c82a2ec169a9c919522a489a75566088aa6d052ad7ad7))))))))
(br 83
(br 102
(br 96
(br 105
(k 6 9 0x1494f5230a586a9221f1914b0d9da1c9da268b96b48c5993d2ccee32276770ca938c29489dc8e7a8586a7c2ae6f428a58b848ca59d86f2965b3d8687713b87a5211e9f99a1632c3)
(k 7 11 0x94a670d464535052f56e30e3e12748e1a8cb0c96ade7a4351922e45cbd868d78ccf4defb09f4287dced0b27a09dcf50a651c6c3236b92929e9ec8c9ec7d8627c8fc8c2af1f29aaba15af0b09913a4c9363e47cee1dc9f29a9a9239ea1657d6b4d6665942b0e3283))
(br 72
(k 7 10 0x21e7da0a931231be162b441c35fe13b86ad486c1526c711b5186522ab512b3bc169248c216469b034ab56a730de46a8e5a4a4998fb43e8e8594991c1526b713a338498ee449bcad0ce20e7e96c360a4ec43a772d25b0f45c96c7c56a1b157db0c27c44a4e1a2151721a87a36935c891a1e8bcc42550a499232962f3d08999849ced492872d9ec3586d3)
(br 92
(k 6 9 0x4999c4c57a859270f11a5aa7c428ad4ad337d8932f445cb51ab708596899a4c969266f7d86722d1a0f70b25a45a4d2ed721e9183acaca3c3d26d3)
(br 84
(k 7 10 0x1a6c31666190c7f890a32ad3d986c72764a93b4151246cd3908752763ac6469a546b8b54650e82a24c243c85c64d318f051a663cece29321e6b9f6226fb4150f1f687b5e6218e4dcc48d905a893f46e826ba246ba1e46d067186af4126b330e1e30d157d8226830d4c56a126c710e49acc41b0e331f)
(br 76
(k 6 8 0x378974987191cc419d064bc34418185061c5af239889190b48e5a7b11547dfe8356b1c3093121e186470d2528aaa319339310c3194e88b89387cc44a85927e668ac65a6c3)
(br 152
(k 7 10 0x969db4d0a9f24c1d65a23282a0d3a43c4fa75a6c3082a14de46adc8590e23f3b22687a0b472770b49887c2d6eb528e5ba5a16e8d16eb5096c2d1346b5e4645d134ac8ba26d77d830aa29f4ad3912d4e616d782846a7a5313d37d14d70c38586f2dd67392d630c49ade7e4e93f968b78d9861ebd)
(k 7 10 0x2770f4149da3f1923261115435f6435a6434ad96a0a2cc30d06ad16ed78c89f20ad74f4418b72cd3e2ddaf1930d4421e1a9e86196d5a48d1f4cc48ed73d5e842acc266d786af46392ead3889f09f24d662f5870f0fb246835eb5c9d90f35e3f191ae469a65452d5ecf4c341)))))))
(br 130
(br 91
(br 80
(k 6 11 0x850a4c8e7e96a44a910e4890d42b044854595a1e246929d18225a91276930b13a96c540c2735a8399653a0e68f21c856085b24c609cd2333)
(k 7 10 0x2d49d16a4fc9d37a4485a2613b139887313aa313a60b0e562e4c1246662e491a4a1422a85a3442e7eab488855488915a438fa8126286a456a93098ad5124e52543582254ad13f919867715a930e24492a854881945d2d8ee910c1879ae4f47e99522855ccb44c4c242cce0d739cc53a5c8ad07344d449d54842a5582bd))
(br 96
(k 7 11 0x16d334fb4c35cb34ce5a4cd7a6f25a4b5a64fc77134bd3790b06f5eccc4e9a44ea44e32515e42a566bc644f4b238855cf41574f949274ed579e9c5230d18627e8e17b550fd274d36131c3f68b199191985925061c8eaa654ac186b59bdfb1999a84969192330d998751225d216522bc55cde55a167ab9)
(br 97
(br 72
(k 7 11 0x257154cd0b0833495e42d155090b22b0f49ed65d0851a5064950d5253313f3d6984a9a4855592d0ba6727543230c74192d246fd5090d1fa86ca4b59fb3d69a4c22471ab9334851514995bf52d5c95d434fd1fa674b54225495a853a6f)
(k 7 10 0x508d34ca8c9c942c72bc34cc74c9b412d3f5a7314c8d35c8b58fd91cfd2d1190f74591abd428526213187d445152d98985122521662b2b50a749f89d4182f61b3f0715ea74de2629d2824e6633d2730d6993343c830baaf27542a9))
(br 99
(k 7 10 0x91379a747071548714886750c4c35d4248a26ab21a6b95a28448942933386ba4d1e2b430a623886bc64ad9093a990833895aa93dc8c4c952508992a433a867225a90a64a16b8a9569231bcab12d92a1a9ea4d230b)
(k 7 11 0x489f45594749a24518855793a3f45999cb50d7a88a886f48cc2d798a75120e2ad54833ad4a90876ba7542bd09343d162d65a4b449a8c96a468a92d858a3a4d46850fd50a5a5ac89bf526916b8b3087a849748d0a1d4ad549ec28e6bc8c42caea3c3d0a256854b90b22a30d1d6a93578abd1c4c53342dac48a5b2309127a8aa161eab1239590d1533d4561e1464b6630f2c3152aa3ea6321a3a4da6b9)))))
(br 137
(br 105
(k 6 9 0x2844a942c1152429225a90d284a4a1a50ca4204a5a492b55e233d60c5c455115c8afa9294b053f231722e50d28582139a48914e622c19e891a862aab)
(br 90
(k 6 8 0x5ea4ca6abe5eadc22cc15b8a0bf633170bd499334e62e919571f28a8ca730b0b7a690e4889f42d2310fa697ab7508a690e5eadcab2be8315)
(br 96
(k 6 10 0x7d94a7a4cd5785c649e85eb5d3e4e5295bbec4950d4f83bca56e2de1e4fd3942c4e97aa493992a1b299184393e5bd148bccc99c2e32a1272858908bda2d545ec3c2dd4339948912af0f4e67aab)
(br 99
(k 4 5 0x42c2f4de28527232364593a13d22ab)
(k 7 14 0x45966a921e1179ea53212a45152b51cd73d9271591abc54a2a7ea1e0959af1542952af91a8454891b5e2afb116ab1235488a9ec24d5208d3dc8e2b0f5788d0896bbed0f10f48daea14eaf45c85ca162a445522a49d42d172f6461232913abd8782350a9d0bd948bd99aa455d522353a24d222757b157d88d93a4451691559152148daa4455298d88aca4ce912668a94991a1e43c8aa66d78ca7542b7)))))
(br 144
(br 92
(k 7 12 0x2a4b321e4a646af09118461a1685aa92b9181de9b1f4a515878fd1264f8a9215874d25a6bc2c48d177eccca6c5632a107b266464990b45d661332342dae971ae4f58212661cf442eaa9e95b4348aac45e7a44517488a3a769322ac39588cc54244a988986147474ed2655cf61ed3)
(br 96
(k 5 7 0x859a72512d8f92d2764aa11422465ae773da289ea149ec9d4a27a8521e6bc9cfb19)
(k 7 11 0xad15b0f4642b5232d10b92a6243c4ac8e7aab15f4291b5495d3f41ce672d4892b2569fa67194ea844f55a0c29d13a56aa63227a4f55a915589e9f41533d87a544c9154e953196994d4b4fd24669847d0baaa165a7721e8acac8a95e2bd0a549274549fa3e8ac3d3b1950b0c4e9a62acd39286989196c944a4ff2ae3685d554222a9ec8cab56828616d72b632c7)))
(br 81
(br 158
(k 6 9 0xcaa90fa4891221a8544552d315246adcbd25a45c8887542b0c91a5243e9a9369ae41ec4a9393e92d32adc274fa4a8cac37d886a1c6191743c45a6c1)
(br 133
(k 5 9 0x9b2b4245396196e56c8d19172568b92b63e1524ed84a2a5a899882848f96a53454d454cfe330f)
(br 138
(k 6 10 0x2f43d926b91f6244d791adc568a114950b0d221d485244499949710d3a8caa1102429474992b61b4d73750b7409422e42e5a64349d50b0cea05d27542c3438b92857b59)
(k 7 11 0xa91fa4ea842ce5a45d1948dfab925a7f84527646c11723049d8c848cb496875a6b04ca29a8695f39232fd4b4309193ab0496a1e4fe329d50b0c254a2a6248a862e182a1182b987854a847e93ac31fab90ca5c942c18c8a13040bb234998243d235b88961a461b29))))
(br 74
(br 96
(k 7 12 0x2f447e5a5e9950d1664a587190f64cd6e5992d215861372322e889cc2d90a86a328897ac32663e90f4443ec5c82b337cf44b4ca28b3343e3211f42e5b2526719aca8410a9f8c82da7c8786a5209f91c344f93b4383786b1bebe8561c3c244a59686fabc5e7ad3)
(k 6 11 0x57a1435e5a50a74215565092d284444a121646ab48849a22fb28552b703790a2dcf65a548a94e9514b44f4fd4e8ad4f65a91558a90912151eaf2329d5080b69199c3445d0f4e9224350f54cf5a6c3))
(br 67
(k 7 12 0xa92328790f508fb2630f548fb21b0f48adc2855e2b440c648ca853a4c4fb4642e9199f93aa134d524348f9567dab44ea1aa148b0c455a648881568610695687323298a1a9387adc87a76a3b4d1234c24e1eb750ad423e95cb48fa1725508650ba184594ea8632c11562053a3ec44686d35492d11a187437daa57a184812a47da1e915b812252c365a8c90d87aac8c8a5868652567d88b4d833d)
(k 7 10 0x10f8c8d33ea7413afb34d8691232459a61865bbed0f0c741c6421f1944586d338aa45493b42d232a6320fa48d4d32c3448d6e49c5490b0f61c65f621a8ca22c369b0491a1e9692215f0f246d72452e4a4a3a4c5490a44522c315737c5da6b9))))))))
(br 133
(br 107
(br 96
(k 6 10 0x54a3ca10a18cadc4f44c8fb23233133d91941abca48c94164a1165e95e959e83790ea18c8c9464a78c91be7a9510e464dea13f93ab31328284a8fb3d6487d2f542192829532546443a853a9b)
(br 102
(k 6 11 0x24cbd15212e9922d5ac71214c6662948512f06f30d5e66938c917878812f445a4e0a0ff1f0de852af2d2ae4ce7682a4d92b311719333968186628d5e87922c64ccd26b7)
(br 99
(k 7 9 0x25e90b2496a4243a0aa1050a4e0a4165a28642990a18a84c95b213c824d569b25a21e2aad488a29e4af548774649b2427d07b24642ad22a57a853b250bd4989d2bcad2a6321269d2a4ad2f52e214a913d3eabc90ab59213b254642b49d8cc54569194ec84ac919978912764255525113193ccb54333)
(br 91
(k 7 12 0x26c4d9565321e4ce5a82a2c82a5a4552d3c9cc8b916a90c21e4fa254b922a89a0a326427d57850af41e48657c955215a48c149b854a5479a7aad169310a26285448774884f47d2462e4864b053c80c3315ea251a12a3cd3c9696689c5c54c95560464fb45a792d92c14225231764891a6f1522f2d226af03ec64e64dccd429d)
(k 7 12 0x25a8508d45aa48aa428baac44cf65589749abc414a927542223152232d1269d598790f24ec942a49192a4c4b64b115592302ad2a611f5221f4f33d133130611267d488934cc155ebd13a5488b2af2d13d4a912569e422c9da4e7aa959921242929e4484fa9ea5a910799eaa446521a792f8b92192a75562728f105509726115a8b1194953a4f67224a7b909f55ec9)))))
(br 97
(br 86
(br 102
(k 5 9 0x21c63840cf4a3438a310e63d0cff2d0c93f89128d0f1f24220e5a770ee338915a8754159293)
(br 138
(k 6 9 0x2328709151aac246b2888af44546b50a4a7a8f2434348c149093747921445661dc558874ec4496a227fa19e41d49d444478ee79a59434dd4653539233334b60a50e42a1)
(k 7 12 0x445210875593d90a442bc96a854646525888919ea749ea224449aa3288d456a1434b28c750a1205261e4ff44ad4889429d0fe23ca14e94b31d1f51d0f44a465a284c90ab4953a91909cc4f4509d4893c8a34147510d88a256a27aaaa1c2cc149e9565453d829fc889461e67a2aca12d44996f0539a25233924a247114344993d47eaf19a886944444a443a912a19c8a120a50a4642a9)))
(br 80
(k 7 11 0x4b424499c550f5929a2465b211392a51555cee2d4915b8a4a44c963c1420ac718287328af19c878c86723290cfc489054656b2d0a33e91996851ce61aaf3b9d48a848a8d05ae8874157a2a451c544fe964fc6782ce61a2445a9223cd2c1dd230528e5a8910e829462dc478ce4386b5bd152d4545ba4282b26329d)
(k 7 11 0x194894f41f4895a957390655a8c1829122a6328310533420d3a21cb754cf5121525d16a609f4478793396e9d13a49b36330f11e4152627acd44b242dc6f48843a455621c559525323d0616f4f19482a5a8915e23cae2bc8f8b855d0c8f438579e56f3d15716f4b4e83cabc856089d548b766c661e12642a22b31824ea3c14ccd549dc4153ab764a540feab2d5221175596a8f2de1e2d592b9)))
(br 99
(br 86
(k 7 11 0x242792a488a745ea0a55a44559121d642244a18a8a11e53a669f40a14bcb4f22ac89488a14e8910874ea862a66a2c1fe52a5ca14382065a909d491a74f245490902752469d8283fcee9766a6415b9c98cac9fe875082ce96872aaa4cbd13888a4a440c6878aa8445693114e8889cc55c4c409fe436228733512b5)
(br 80
(k 7 10 0x1e48530497a268287d0d30d44ad4225662a44552d3bad5262d5362bcc14cc428f260a6444913414ee43536b59c9d42d4e6292774990d11386d75151165acb512415315549ca370d16e55c948b126b54da4490a0a13b054b666484a907546b052d0d689a0a55a764ac9)
(k 7 10 0x872f45eb351144ad4558ff12543513115a9d4578991f51a1f52e24c5e886a4d321e4fb25558cd1f497a0aa58ab2f513250653a9130d5aa4416e4653d57cccfa13a54c141e4faab9283064a44d05336627d096b36624955d4b622895ab24328de26c46a22895a8b5264c11827d08121b1121a3e99a675aa26724b41851a6696b191824656a7d08d4b56a15199c653166a2592b3)))
(br 91
(br 68
(k 7 11 0x33421493444bd98ad4a125a4e492a2f2d5593945499cb54221c5e8aba5c4ccd5a89ea6285156bd13693149ada1aa182a444688ac44414e691558bd24c8ca5b114b87d50848cb443a0a9320a5252d4e4e6a129611536d2d57115aab4668ab25b0545898942a30bdbaace2e10e5199b195ac3c4f672a2aba28a9d929135a8852844d879262cd399672d8b89d33448a145a9224653166a4c4ea860ac9)
(br 78
(k 7 10 0x829f495292495154da8420b31465174a91950c3c8b8918299a23298c4448c94246663bc15174a813745898e7171253bc1542c90b51f4cd4092d2be425247d079a4aac10e77a4ad52224a1dd6a7924a5aa1e221f44152625b4939ad542ad)
(k 7 9 0x2e448a84549220ee91324c32515a10a66c159228450af43caac428cd1e53705489f44a9050af8295691325722a482b349156a2c4352220a8110e82a455a15a4da1c2465e89af48c873244b24dc1542b5)))
(br 89
(br 100
(k 7 9 0x4a942c120a57ad4cd152608cd25a4b60b473f882cdd5e570fa10a95285821f488926ad5a99a671824491f28432b0496b34fe5b4479362a4ae7557c5c4a9125682e6433d0b99e91744cb50a12b3d126ad548b9224ad4156a2324b48b9e9a44c5128516a224ad3a91982a4d9a97)
(k 7 11 0x2d45a926cd044c968a8a89b2265a21caf1826f13a6693d60a0e0a13626d427525e518ea33a244dabd6b471111114bad51208943ad5421130505ea2662b56693717b171426706592a7a7560ce482a5a16a8112e5aa4d9aad2626686099a6719a37a5e9e284b908744cc43392e4399b195a84f51966cb44b5724658285284af2f62f0f))
(k 7 10 0x264b516b0d13d415227d13a0c32d1464d9573948a541f49348ab45191a45c87418ab22e7b25b19508ab4db0427a8513a973e9050c2304fa750ab18e4a89a0a9d508a90b51e52e549d43da7482a4d5ac915a648899eca3a388d2acc98b89194789d3ca3942215933312d454c689946b52d62267b28e8e18d1364c5cea1f4ab13d42b24454aeb50c935a5d26b9))))))
(br 138
(br 68
(br 80
(br 97
(k 7 11 0x17b452ac2b4ee274ad5bc6451cde2a502274548f2ad043a4a456e4943c923498881e68f2b152489474e98f1f12d86a330f0791f655a469299c9eb28706734c793e82a50e5bc3c5b8ce918690f2453a1229b9dc0792ec9eb21e68e88a1d5aa303e9e49ba2e5ba46922743eab63305)
(br 91
(k 7 11 0x63569e456c6c8b92b12d2a9230d465f7751454b456d06324a5394b61b5f03ea1433ad67217b2b2b449a7c3ec7d51b5cf21cc56cfaa30a5a6ea38ba463ee26430fa5aa4d234913a5e8b5274bdb09490d30d9c812c5559a5d3e274319e47d0d2b55689d6b889c341ff4b43a268287b7dd252333)
(k 7 11 0x51a4c519fea3a5e870ce9787d3c8875a93a0451f5224ed25ae1525ad1425cab309a4309493c9f5a6bd09f414a333848d5a4bd669f25e934b88289f8bab4bd6b8295196998445dfa792f48894648ab42966f444a58b925465fe2f431ab65eb543b2c25a69a4cad928d78c891a4cab8991b51ca091b50d6a2b5f6998d3a5bfc34cad928d78ccbd0ec7)))
(br 136
(br 158
(k 7 11 0x166ff45c5c8a0b5d7a1ad6e2751b231175984ea356e21d870f18e152876189d28c5493a875b8972a4912757afb18635d6e4e91f4bc61c5d0eab10e559860fb46d147d5e94143d175990f5cb4c21c87c5d4a3ed5a12e47cfb1f53ecb1523ed3e55b5c23e97208d33eacd7a166ab0ad559af232828bc3c8b8d7958569c49d91bed6e2f4ab27487a1c87acd8679)
(k 7 12 0x15143ad4a5a5e47e829a9e41965b987233c83cd2d6b4909f246d74b96a69897256d315ab52ad46b90c72dcb34b8cb2cd6a55827696b516e3393afb0fba3a86274b529492308b548cb50e15afb2acb52742d59659cb54621c3ed3ebd0fb43ab4a5b0c15ab5a58ad9189d2f4ad7dadc7dacc4f85bd2d5aab3c81f69b43ad443acc21d36bd07d5ea7c21d6a5ecada725))
(br 72
(br 101
(k 6 9 0x45cb72524f96e0d66bd04795ec8c2dc8b30d17186839ec3c2f4438f2ad928a92f4ad10632a945b91721d5a2dc8727d7a799ebec5ba5e6690eb5)
(k 7 10 0x34d256a7727a86a143983eab55616b0d3ed36bd1562d4ab86855ab43c9569b7da4c558b72ac935a8972ac1a50eb556b1c828cd21d6a10e772f4f21fcc721d5641572c315620a7da7c1f70d22f3d3caad7a0931be7b052ae4b46517a79868499e692fb12d4283ccf57a49aad6e3ec49a5c2929351aad72d7))
(br 64
(k 7 10 0x2dc82b349d0cd6196eb50b556866ab4b92d85a93a4f59ab3146b90c711ec32dd6aada8cb445c25dfe3ecb5438fb15ab50d7c0d062ecd598b51674735cad6388311e23d9a15a7751ad5871f061d055234d722ccc75a91934cad07dadcc356ad50e2d44bae45ab353235c5859ab316a4dade0a93)
(br 56
(br 168
(k 6 8 0x156d71ae6599ab31524e87db5d9ab709f7d86bb361abd19ab90b74b8cd4c85b926cd459051e4498935bb35f6ad)
(k 7 10 0x4f552c72dc29449aa506b3196334a95b82dd1766d5d670f14a5b8a2b4d7a116a95ca7c5b9566385bb350d549233357a33572d70cb3c83cbec8b2e55216e7916e49a5d9aad166638d35e89734c4c9237db359623e6599ab30cd4e8cd69af44b9a6b9308ab19a9d1968b13d33596d35489315a21493abadc9e99a27aa5335660874b88766bed5acb196599ae166869f6a2a7da666af4f361))
(br 48
(k 7 12 0xbd066aa5073d21f19132214cb24cbd3350630cab45d3d19a2deaf19878a50fa1f5a6bd1a68cb353eb312e5b8c32dcb333865d8c4b96c4bacd3eb92324f56e558b731d1f27acb54896a7c3eaac548674b8fa66cf57a1bc4152697146ab5cb5c30c41ad63e5e8619571f2f69624c9f6689f23f0f1415ea0e7a24c4996f0f8c90f1669f17b3d658ab1568cacc24e32b72d64996e9189348e1abd6b97351)
(k 6 9 0x86ad41e4fabd0cb23e65ad4faad04fb4cb75e84faf5ae2dc30cb735d533d658c316d3d09f61c7c3ecf23ecd78c88316e979eb2d5acd097659ae35d3e32d6e30cab5a832ec69f43c5bab445b5d52b9)))))))
(br 73
(br 80
(br 164
(k 6 9 0xc328eb5244a09a6790b59c877488b96b937568b52dc7e86b34cf2c395a8c2e5ae63848bed6f130b79984ed1d338986f1af479585cb5c5a89d2d6c2b731e4705)
(k 7 12 0x12b2570526e1f656a309ba8d13415fa2a4d35e8b52755b6125a7d8c32dcd72654648d634ac91a7e5e2dcc78984688b5693b379084fcbc4da1c93b0c4daf41072fa3b1da72524ea9a8e2cf414dc264876196f4751947266b731e270d25e829054cc6399696cbe9e24a4c8639a6835acbe9a4cc48d6a4158683a28cb30cb743ca69fad72b68319))
(br 92
(br 107
(k 5 8 0x44ccd17a25b292f65e9715e45848a7cdf0501f52230d0546ab065525462c32315251d1d9afb)
(k 7 11 0x48d050ceb520a970774dd6a2bc3eaf52e48d2f828b755a442ddf6102671dd6a4b82be6eb52ac2d63e3ea5ec6ad16a4151f4b8975792f6983ea5d6e20ab511ed3618c320ab77dcac459f6245860fa7dadc82b0cae54c9099b352c28cd05320853eadd5f0f0fa4595e0a937ace0a41465b3419ccaa30a39497a10b6182addf61dd4d265052261f60aaf5a8af27a958ee7d14666beda747))
(br 86
(k 7 10 0x32ccd19666c84619328884cb347dc4ce2a904bd1e89a1c7dc156a28c5aa1d861176120c4bcce0da33a3d8626e91d247dd856eb566a04264829f55e12f4ba64bd21d96043c356a105f66316a559f7135b8b54158691)
(k 7 11 0x5aa0463889ad4fb2ad6e2d5960af3caf5ae9118e1137da456e2ac54adc898f2bd6b8ab3ed66712422cd2154887acd020c754b2cb3388b32dc48cb732c97a46cd38aa5af19075599ae4c819a3cb2e8e12366b2e1e51d5112366d05aea93889908766ad5020af1e4fabd2dc5a9234dcee21cbd9eb2c2ddf6558af5aa6d230d))))
(br 78
(br 80
(br 86
(k 6 10 0x25e20dfea3a1c59839ad4861022ea6c731ec39a1e8e1cc638554d9f4fb99adc5b91e127a69e64218f232de0a0632066eaf51895a668fa4f5915b9b91799adca4c44164f2c0d1d0ec3)
(k 7 10 0x31cb74dd1c5e91348d335bb5c579335b8b729690946af61cac26e99a6d6e10ebd31cb718e5b9de8e15626cab91af491a663baddae2f451a262146b3c87328dae28d22b70a3579591a67dc450e2456ec395d2426eaf102aca1d861aca2ab3335b843b0c948a330e6e96ade1e48cab08799addaf19))
(k 7 11 0x204911e4b507b6396e2f47d956b76b86ba6d6671087accd7408c72cc6badce31913e33466a0a7b0915aa1cab6383ecf3111f65aa043e9f60fa7955882a27495aa456e1e51f0b347cfb15943ad4d22c2fb66a044191e1e45650eb58f88290eb557a444395628d6a4f5493cc4586ad))
(br 92
(k 7 11 0x1947d519669720a66947170ff27c636595661a446598655ab46695e13eb3828a32cc82a2651abd421fe4faccc37d8a128c66a6c51cf5a74706f6595e4f4b3142af8b866946cb2cd3e4148ba8d5648448c1493a2e32e6ea361c3c828a37d82f4d6828611f59a9f09f7da8e461ecaf142b328e2ed7)
(br 86
(k 7 9 0x7dc7c459224ccb41f542106af2ad22bd1214c8a143897284fb7f956c71f6509322844ca7e5e22c66a42990cd4ca7e46234918a34866ea114248bedfecb0f220c79548af13e4393251c7c6691f3cbed020b2793ed050f243aad22c3)
(k 7 10 0x15665a64a90ab488e2bd0ab2a58e6186ba1f1715657aa5662644f98627ce2a96587d1c465936915ec344c8c730caf1aecb54c644f9fe48cff5788ca1c9083f5373943bfc97aad8e28c69a7cab1325491348a6d7aa1))))))
(br 78
(br 143
(br 97
(k 7 14 0x12d4fa1e8919a93a1f192224940f29120c9fa8cf49ecb5f64b424642968af224f33d87842a4f3d0879eaa5922bcab9469387b43c3c9399a9f14d54b26329525a48422287a5bf52d95851c8445c88a1e9664bf421e4e879932d8ca8452ca3889270ab3267b110a949e7b19a8850d5739a4f51302a122e91969110f30f2849ea4ec90a151c66422430f25a90b2490c659aad)
(k 7 10 0x92a54445215692545d42c908bcb52524aa15e84f9471924648d46a16092513655c5d92d71fe12b194f956233170ad51d267fbed9a254a124a988d266a257ab31ae32444e62b5464fa24455b24d744898a5ab53ec499567fc9519508b53ec3c8834399a3251990bfc325fe919f67b0b588aad5ac7))
(br 153
(br 140
(k 7 13 0x2bc16e8525c60b36c6b3043a4e8ba858612d669644b8c1335f6950fda583f46b61d2c852625162e52ea6732ca856f2b07d5b95e0934b5021f68560add2a10ec306161abc57e8a9687d7e92d5162e3ee0ab750b241f50230cb70694793b2bcfac9909254b5424b46392d5b9c59aad18e2b4b3668b321c9f10ea160821ccda9cac348fa66a53571364992945ce643a856ed7)
(br 86
(k 6 7 0x335254843267a2453d12ecd96c5c334a115e50c85920b750c95f71322e0918bd467a0b748cb64a49e4305)
(br 80
(k 6 9 0x91c5c7dc4c9784292e8925e9b8bcb4919f70518e4ad6e8b8a59f6b7898b718e5ba6c619175bcae0b3109b9085ba6d2b8287dade2725)
(k 7 10 0x17a69c4c246af122b74dc142de2615f218282de0a5a8b72bd929b989f42dcb335e2e8985bc4d0592864859b4cc966c5c13ed32d57a3ed6f1316e27d670598a24648b317ad312d5bb262e544428b32dd7ac1829211931304f96ebd60a430592848af45996e334978bcb459849d3e894ad8627c915bc1424c82a2f2d5bb266295))))
(br 80
(k 7 12 0x28e8f172cc2ce2ed71473d90e5995621c599bc51c8daec112624e4612713a3b1c297179189387a8ec314b8ba261f68292e45cfb30e96184b3451498b91941586fd4865648d19089465f690c4c91a5a90949a5c5dae2be1eb7)
(k 7 11 0x6b1e51341427a89c3d66126a92dcc16bc642cc6bb06327d0915b882cc4fb5e91725a3357a9f23298c3d6631c96adc3ee268793182af5ae8917a23282a7c98c3d864c4cd5b82be564f53187b0c6badd5208ba7da65590f61af48b91743d86af12da599ab7488fb34c69a1f2d1864192292c145990f5bc658295))))
(br 143
(br 68
(br 102
(br 97
(k 6 8 0x2669f879abc646481fe8279879518ccf48c8a09233f0772455b515ac3443cc95296a12ac90f23fa7d66077298ff4121a11f578bd455b2d)
(k 7 10 0x13d25a87a7c3393e7d89f4bae4232877d87dc65174bab41fa934b896c650eb509f5e8969929f5cb5c3ecb59d8991cdfe2d526c71411463250486ad4fb9d8fb28243d6a7dcec5a9f747498878de43cc3414f8fb0835a9f664d444367264d05fe16a64d444b896204a53fcabb24c612ead35c97aaec9a093935c7dd1cc998cb62eb3))
(br 126
(k 6 9 0x518a38baac55af455b249d97a12e51ae62ecb27225e4cc65176b82a8f31764acc89b1c3381850f1964851e6245d3b0c24bb26328765841aac44d27470b343b258eb5)
(br 150
(k 7 11 0xad142c315a0558baccab648598d750d657a9714a7d986c71665e8c935d722858e2e450b0d46850ab2f61a2e4c98b86f3ec4b9931713e5092ebd2b5963ed8e2844f8952b8ad43c3cab8ff1761a4459986558ff22e7facc7fa2ecb22eab143398c2c343832567171931997845cff43b2c438ee4dc40a1c7756b0d46b5)
(br 90
(k 6 9 0xcb2e421f31ae9f464a34899461f6a8a0491119c09231143ab4518a322f13559134cd4b2273f46ebb25088ce50e272ab44c4e54b9da8e52dfe876386150c569228f0ad43a8d870d)
(k 7 12 0x50b1cc921ab312e1e50d55af410ec38687d4f59213d7da1c55b1c505565093d3cb0d5a1870f186a0917435253caac86a857a91055b1df61e5864feba22eab08324622fb1870f049a5cd745d96638550ab0f0f2ad61c66a21566d15655089b1cc39fa375d9282b279a8af46bacc244d730b1c25487a72a35584fd0ea350b0e1aa9)))))
(br 97
(k 7 11 0x27296a845092254ab4435513f552952a29497a0ea56ad41d65a1d529baa84ee16aad25a7e9393f52d43e8ea143a8c9c8c97e8f20fb43ab5223f4438f30f07921d06fb196569fac954cf42b50e53463bf63215c51a1e1f2112d1e52a0ca3bad61a2d4658794aaa41856a54b26324f519232fb25a48ad487b255acd)
(br 90
(k 7 12 0xb915a508a913c6122230a1c3f6223099c8c95a979794789856a0421e326166acc334ae334ce17a46676cd2232f4b88c93c5095aa3232fb1f64bc44324a18c9850ecb0fd334a3a4713988918689799ac98c9473fc8ccbc91c4d42c7)
(br 102
(k 6 8 0x12f99932b921a25c4392efb569331f48c95afb0915e932975cb2c46552c7172324793e88330919326662b45ccb4a3cc464c65f6b3)
(br 99
(k 6 9 0x4644899224664a427154c9486897b5e32990911e5568c8fd649f444d339ca427e8fd3e92d2468cbf532a1)
(k 7 10 0xfd1faa1097568711f455ab489a85ae911420e30d2b4a16baa47e9522ac2647d90a5d5e12f48c8496a32fd266a96bae425d56495523f45467a569faa9599251479e9fa15a8751e427d57b245095a5c8a11aeb909ebed0ead488969faa1242991214cae44f5224bcfd5c92d3f542bd0bd48ab52e0fba8c8d3323264a1e572421e6464665e970f2436664464a43d194cb5d52cb))))))
(br 80
(k 7 11 0x618bd4b90d63cb42aabd8285bc151386a42555050c382c365a9121a1ae5b98f2f8c8308f31916e63c8e0afd20a2de2644d8e1aecb2dc89d8482a1a8cb1e660d789a0abd435f6097c6d2e6bb2c8c92382a268db1cde459211fa1bcc75ec1586a9)
(br 72
(k 7 11 0x8290d69af41f50d55b1c3e9f6b71255e8ab2dcbd336262f4b787889aaca91f64e60a89af43e952b706f1f57a5bb361ad7035d133d87891a1f3d21ecd86b2c12d91a4ea31a6cd86896a8d21132cd878fb2ae260df0f44cfb06fabc3448dae1be1b2d1ae69b34fd4860ab9)
(br 92
(k 6 9 0x43c1a72f414e213e28daf191af0530bf45791915f0516efb4f8af878fb25e51c650f15f136baa421ed330b342ae260d366cae0a1669712eaf15ea93361f21)
(k 7 10 0x3f42ad8e4f5054c52ebd10543d666186baf4b72ccc2cd25a43519233057ea422f59a990d72ccc2166618c8c348461c3cd708335c8630cde614a8fb13e6b9bcc309bb2cb331d0619b0d27a7e9575459b196b985121fa86a0c86a32d710d6badc21b0f59b0c9e9057e882c3e1acb1131970598af4e2a9))))))))))))
(br 136
(br 92
(br 90
(br 103
(br 79
(k 7 11 0x13d81d8c3e919968a49dd197e91b48ca1a961c646fd2ae4b9af039e9ac9a903569fa2072d22afda5957296a191591bf452eae6bc0e7a7908f27a913986749d27131153c84d2927d0f2ad4f69645c3e8b6a5cac6ba8f2321c144b92f08b388f236c8e2a4b450e2b23218a4a7a40b0e96f7)
(br 73
(k 6 11 0x914347bab40797ea1a9e99e72958793dd2d08b1de9222bf5223dd5b7906b9ea0a2068e27a869048992b48e0b493b89c89e54c4d4e257054b90d1fa912b5ef63)
(k 7 12 0x21a27ad75487bb5d4a1e55a8f24648e0a1232309f91e7591c1450d1b2448f3ac4ce61d49110d3ac4c49c4fe93234aceb0569a9c368735684f1e4f71dc736b90d105a1b5d160ee3686d3cab43ca0a41479063a48da54bde4689b5d1e11350d3d6b9bc3de7a56a3c829ee525359ea2c0e65d23e7aa948aac35c91558e635cd64b48b2060a1ae56c8dee97)))
(br 123
(br 97
(k 5 6 0x24c49ab441526c907782826a2b6122a54cf4d69f)
(br 85
(k 7 10 0x1f423cda52e1a7510f12786a3ead324ee0db0f0b64ed2d4bcdaad07527a63a48dac947b4c22cde1528d3b893c346d4788b0db23539310fa569131dc7d98dfb490ee2272d47d2731c345768a8a851c365a6d21a9eaa512d7)
(k 7 10 0x57b245550f539ae28c53b4e2e6f0c64b5af0b0a38a891c54d624647ceaa36ba7c244811d487c56622065a2ba8ad249e95a819195d45425e5f6324e0ef3b4bb25962b45b0cb8f8a4c54a991a5f63325a693)))
(br 133
(k 6 11 0x13d4b5929702ad4648855cf592893bb0c838519dca5c1ceaaf0a324c57d4b43e7a8690d96accea4e556a703a9bc975991353837a249686d2a4eb2f10d1133596c4d56d7)
(br 83
(k 6 11 0xdf170b62b47527aac49a8c498af25698a4649956d30ad40cb60b1520a0673a9ae87ace2e2cdfe102699667501765b0f59c15261cc20b15338e6b34f8b313ca4a2c3890f59c15573d)
(k 7 10 0x9b25c6ba8c649ae7facc51b0c8b8c93b92e1673d44cb1a8daeab28a1f6ba28d1356869cbd3b11364aadfa4fd274e455d1d138687fa8e6713b6995677156979ea4c34c58d46d721e6bace2e34cb37f897a3c56c158612e58d1ead0a9829470f14958d465260ad7558d32ccaf15e59d7c83946ab24e1e60e12f63658a39dda648d2b57833cbd2759c152715)))))
(br 83
(br 84
(br 130
(k 6 10 0x87b4c69d1487acc27cba2bcf71ee6f34ceb0d09f2e86196e911829f32bf48793ebd0af34e2a20f0d90857d1d0f59a349083ab4d3da2893d0cfb23e2aad)
(k 7 12 0x2bc9330c90ac630e166b9ac619aef70ee95a84568cf1bdae9709ccf4fd8986ba5d471915a5191728c23662f78a894a4cbd45c8395e359ee8d9ec3c1962a0d6c31bec65983f66228672cf4a62648c3295ab722a9491256b0deefb21a43459a362e4a53b49846a7b0f2522367a9111246926ad61856c359ed3))
(br 96
(k 7 9 0xb32ea247513d59a147b8851d60a1032d10233ce6fd32bec42d21969297e89127e1aa127a908da25b2111245c168e0b342cf61e24e894f81b50b231171312136b0c3686d2786d42ca4c84ba7348aac828ea4f4fd2962e4b442cf49ec3c1ce7a458f736a455616487a247ba0a8506d559029161827a819c99c4f60a751fa82a459ed3)
(br 72
(br 85
(k 7 11 0x1050deb10de39cf44a4b1869412367b2127a2341f73b284e65d94cb515226174f7618969fa41d1b90974e69f0ad398569cc398e23ac4c9e58a2c618ba21b393f45559f2d89939454aabf430e16908d330d132dcb5ee505626d)
(k 7 10 0x30ccf25d2313d61c3c9e8cf2565ae1ec3948cf0dec3adc144ed266789ea1473618734ec2c5facf1ee828e6c3adb4c1ae2a24c94b0e1e4b846adc37b0e0a41517102379179ea52c36994c6989f204d32868d415867f22619efb414a1399464545092f2d05994c3c7ea5a4ae2afb1293f515389230fa569fb2b90c1526d7))
(br 66
(br 107
(k 5 9 0x1ee82a4ca10bd859661627baf47ba470549905246afc84f75590548c82a4d9e970b75092ea3)
(br 135
(k 7 10 0x22e559947ba346993da9a470522e5597a4911515f3d828b342d4615659204bd0b23697a497bcb45193d58826cb43b94344a9f6d0ab2c8da5ed542dcaba995eafcf5ee08126cb4bd17b5515e2bd673d82ce42bd1a9688d4b6aa2ae7b21)
(k 7 11 0x51a843f62e8299ed309db4dfa96a0a41642284678cf49966970f7415260a12362ef711305618b11170567b4e726710d5083d8bd49c8c3da855e4f41b50d24cb44083f967059e91a224931ee22d62ab22682a7acf86ce5a675)))
(k 7 12 0xa09669734c2ad2e1570f69bdc378d74b9a6a301bdaf2321e56c5ca1a46cf1ae50d2356aad2e10755c3c469d422c9755ab5a7210bd5091a1026f284af25c6199ed32a891a5cda1026f2849724624d2eaf0978b93b277054987d20586d39593e142a315647d4367a5daefd)))))
(br 97
(br 103
(k 7 16 0x244ad0b61269645ca1bdc4b67b6791a7c49807fa5a5f51224c12a5158b9e42a4caf74fbec1e48122d3e21a8f0f29f6081ee938aaf52d48a841b5122255256831a3c4164e4711256a2e5707f97bdd22ab0a9958a120a7baad221ee91122484f28f0f754a4d5ad3)
(br 123
(br 63
(k 6 11 0x2aa82ce52d45522ad1f61b61ea91399e9124148fa96c93ba2a43cfb4158243ca1c14fb54a7c48e9227cad7d8a0ada5e9528a9e61e2b43e95a44ce48569a8c0aaa448f5b122fb97836ab546ab)
(k 7 12 0xa30d325ea1498454df0511249b4d469120a5590d47c54a4da6ad12648b2454896a7b0f21e895187daa43ed4654ca42a676244a4a7a56aa6470549adc225f65588ad853d24c893c923094cb4fd456c2296c943e7a6b055af62a8948882cf4896090f2469da5f053ec55a1e829f68920a58cca4150d44891c150f9e9ad529f))
(br 73
(k 7 14 0x3baa4478eed319287c2c4f4fd4b592879f6324fb2430f3583ba0f21508fb12d3c83eadd22a1518fb43d5228c83aa5a72909e9e53e455423ec7da1e7954885a2b2343cfb5184a5153ba8da6bd0d33c90a16ea124e9ca4296a7d221dc46adc1e53f07549234bc97d5c95c9c27cad5487948c1e2b05)
(k 7 10 0xab192771f66994628d7a1e4a35590f9387908b27cf255a442b5567da8c51b4e2f1507d93d64a7c5061aab4890f1dc518f29f5489121a9f608910489e4a35bc3cc9858d30b77d8a9879a624556791f66990b55a8c525462b4bd488ad54c162a89))))
(br 125
(br 103
(br 75
(k 7 12 0x8513efd0bd8a9557ea448aa724a5153f4a94f849cad3b4bc4550a54c8dae2aa4abf4bd1f5237517a22ad7428d75491522abd488829ee24cf29f12f819a69114397b5dfb4915a2a296b5cad9792d9592f2b4a6124b722c2c5ae26cb15694e461749527691bdce618c950fd3c916b10ad556a2554ad96cbe062b5a66d)
(br 84
(k 6 8 0x5eb4c9cc4c69939899b422c933a9221ec9356adc8690d9c83792932bf52225e9b097d25fa654f95af711e4f897bf51644d2321a44dfa71558f721a7e9e526d7)
(k 7 11 0x2b4f712b1e42b9ee853a95a9b0893e8b15555a22426eab2913e34c954d9566d969032240db6120b4944aac988f2aaac4b192f6991b4bdee44d6e9b7e903149918b70fa4fb5e564b55b050d71fe464ae06b11438da46f78aa4481a264592d2c6915594b1166bc0c35e323f52d329cd3e036ade5a4a5fa910738b9237ba7d36c1)))
(br 123
(br 91
(k 7 11 0x4f44aad224ba86630ab26d0a54a5226c8ba2e7296c4c298c6244de2b52e1949c992891528aab51610ac10fd9ca2a914dc8c8795a4b43a95697ce491c552254a4c135124288acc52f23697a47392296d0fd9cc8c42915369237ecc6c6a3)
(k 7 11 0x28c2a4e264a4c27296a44ad4b84495b3b1226495b2f49b4c1532f15a7ea8d2655496d844bd2658a248a952ad4f82367344a5a2c47e91b86a267248e2a9111e1fa86a24dea91629da461522c4da7197a5d56d7))
(br 88
(k 7 9 0x1a75d1a65596e6bc3451d6e6b8d716da3adcfa5555a1ae34e2f2986a4428cb3122d38b8164f34706d649033c8369e436b2652915b8aab4c59a7d2efd1a613eb315ad38b8fd2f4ad4b83c9315b5227d07948bf4319052d92ead5b83dadc9f24cab17a9703cd3c3ccac3cd24fa56a8daf15)
(br 138
(k 7 11 0x1364bb4c3f93eb30c681966b70b334e6215a97292b7286a494f4bb5e461478194749adc27c9749b5e570512e6b8f635d3e1fa9686d98a9265095d25fa795b83e8da9114917b5d5613e59d1c27d67170f64fb5cfe29297256b735d26a3)
(k 7 9 0xcb34c57079214a92465e97097a5cf24290d1393cbf489a5f2d488fd54adc2924b65e973c889c3497bf4868af2d489453f552d7122548677e8ad5142ce5efd4b82b55227cad4bd1427e2e1398baccce4e455a449f4bbf5131f)))))
(br 139
(br 103
(k 7 13 0x7b4f9363789b4b5421fa9e9e4f71fa7ba5a91122c155c4c548c1245362c2a39969f2929b22cf215248a6c8b5089ea1a4f9aea925a369fa1fc733e916915581c4fa45a3665a7c39a442c4a626d1f39ab52f23116568a14888689c9dc571fd0a5542bcf50d548da7527a5ea5a47d557ea443c95248ab53622442a852b09b2848a3ea448fa1a3eab52ed3)
(br 123
(br 105
(k 6 11 0x429226f0ea1fd229b116518c94488a90aa33faac1956216253296afaa61fcb1aa90db19bc434b129aad2214d5a1149ec84569fb491fa969b59297)
(k 7 11 0x2444bb243899273091304a91b6623246d1567d12e48af439916ada4c8c569364594225a910de244e6459d5564b59313123a486d9896343ca4a620f26b9ec8c8a142752466b90a8c1bd924b8879bd46cb0aa8ea53558ab6489c99214e5aab898630ee4794ca48b129a268b16e649ac18e3618c6b5b8ab234469d4ad29a6e4643c1ad6ea103aa151590aad46af))
(br 88
(br 126
(k 7 9 0x28c91abc5b9666f15ea1095c8d5e2329f59a5c5789ec1522ab0af08a95a5cce5849ec1426cfe4bd5522d31561b4428dab34b84bcf51310a4652b9ca7b235789b1424dabc958114d659a167a18c6f8fa5da6c9)
(k 7 12 0x5982846f5b9d4d7518a125c29aacc957886992976988faac2823c9fe1ad306b9bcab27a98b4e8f050d322e7ac948ce4488da12ed3568c91224bb4e7b21055a448b149b68a35697a7916d3c853558795eabe0a14251956579f44d92ebd1364bab5a715))
(k 7 12 0x1570d51459956c1059d2d1328e1aa2b4c4b8b335e322cd920b39ca5c55a444d95652d2f4bb25a6fd12332cd72ac55a1eb312ed33c8d351852552cb2ac55b5ca30d6518a36bd8c42952524f2b312ed382887942a315627b059190f284ab51abc2a4790de55ce49f35e0a87acc9e93117a7ed249094b59cf672878157493ea3e7956b4cff15))))
(br 69
(br 174
(br 103
(k 6 8 0x58a7c27cd736cb4a11ee206953de5a254b191aac25e8621448aae06555394ae461f4fda4c142a49ea1a9b3a8b148a56d3)
(br 123
(k 7 9 0x9732458aac2c556d32466992355c5448cc957893698af1a70f24669b244b626d755882a4739146a186591c3cc95ba14146a1b5e5e06526d5e9f918936991b50c57c8c9ea46d364bf438a2627e0a2b61e2b6462b5a6a9)
(k 7 12 0x90b25230e250c14598973256e20b0f3255e8515e1aeaf358d32843e8cb2151a44435a6878b34360aa912b69a1e16f2343cd3358d328e6ba1eab5186b84badc9f95bf4246af2acd32ce8e6b9fc3e8d74acc614251daf2b7ea4e0b1516e15669ce61a0faab34c5785b43d2340d6ec9488d3324da28eab284d31a625d5f050b795825d5f48d5e859eb25fab1)))
(br 167
(br 103
(k 6 7 0x5bc8c152b7919bc91a1a96a841f67a3de5a8693d4352d6baac9c8fd25b351fab14f81c5fb1910a7ec149592136cb5ae97)
(br 123
(k 6 9 0x43c12f3b6591357a4c145486872f8297328c8aa5a2c47590d0e1e22649abcad1faa1a5d92b70a614186c850b519214e4c94b626ab)
(br 88
(k 6 8 0x51d5e43cc95b90527ac92ad233909720eab3267a12242c142b52eab86c8482843e0eab9e8972ad5b15059a5e320deb72bc97828af2dc36a5d92fd)
(k 7 11 0x9ca433d057c8e430d0b3838d72448586cb48c859cbd928285492eaf91bf44b8499424babc35ade4613e4996e7928e1e13d4b50f839e4a355891d24a910f51a5e7f8af919567f16e6b9668384badc56c8e920b725cd72316e4b8976bcad5e9382c545b95a25c1bc859e9e5ae2ac9715a214a9454eab7918156859ece42467b2164851db490ab40f23a8d64a4ab49adcae214a30b3498ea7916e6b57cf61f0b))))
(k 7 11 0x2b455c348396e2dd224b89721eab42cf40fe794c5079683f9e493a474956891c3c41da624e1f5f1478783c922812a65f050b3818a19674783aae7b15083b4cd7246af4991348c9d890d0e0ad74f89728691c3c4b521a1c144867ac95b883a3490cb45486bcee433d15f8dc3556f71821a68da471515669c867a1e5351a627cd74bc846d9681e65a90c0c35d2f1b48e1acf)))
(br 62
(br 167
(br 96
(k 4 7 0xf751adc85abc6ba1eb333c489ee2459eab)
(br 72
(br 85
(k 6 8 0x1aeb120acf05ef71eec912a9ea1f0b1ae2c83fcf6164344b831a4d0b3d7b8f741c57b5d6321093578a098dee262a4a43051af415887f24c5352cf315)
(k 7 11 0x1512c482c5487849c5646a3242126c95890f8a9eecb14620aa344851c793de0aa3588c91463c8b17ea2b23146589ee3ca2b0f146828f27ba5d26b703db25622c487a8e16236c92068ac8c4f5299c8798ac3c94a5d26af0793f52e27c930e649a5e0acf))
(br 87
(k 6 9 0x2ac49ca464893878c9236d755ac4499622ac97368518d755ac44353d6b8b14f5929342c8491849b25ee126c958bf4127291e61e25c25629b5d267991849a8c49ac4499e55715)
(k 7 10 0x3dc589154f8d7498b13dc91c556e24c7ba1690a2ab7879e45990f5b87ea4daea11ae42cb121ea0bde422927bb5e2aab2a2429211926bbf4f22f464aac325666b95721859292f41fc933cc145190f1fc6ba4cf2ab8a84bdae931154861e64adc8a8d742aadee1ee829050aba4c8cf31510548d3e6bbf59e97))))
(br 138
(k 7 10 0xf29f0f2d72461e556910ab488f2ad0f72c60e43d0748cc42c5215584999e972adae2dccf0cf9184bd8caf55a7c4bd1f5596391b5c15ebd91c3cf22c667a5c97c1427c933cc3c48d5e98879242f7b1aad233d)
(k 7 11 0x25e7a79055c3642911560a344d570d489828909ea4cf224c6baaca3156a3ce50a23f0d192829a635c9ec1d572148ac44351213e559dd0704faad2e2ad0b3d9090d21a1926ba7c972ae7b214882433d3a90d44aad82f71054887baad82cf)))
(br 103
(k 6 10 0x2469b20a8690d7ba4d2b03cc3556d7156c105baf60a55a440f2549d47ba453621b21414f749b4c1b47baf5224b4bd435ae97)
(k 7 10 0x4f4bd1a651d562adaf0d06993d879e60e34c4f9230749c558ab3f94754d270f82c54518bd4b84bcf5153c8bd21eab16ea3272d34293d20a55a730d22abd48ac48297a3989724482aa596136bd20a4351f5ea4da626ca321e64d7c8794328e5f050a396a5e28c891ae46bd5b847a145ea1a9126286a244346da886d6491f27b55434ea47d3187b4c5ea1e4f50d2f5224353d54b5d56f7)))))))))
(br 100
(br 123
(br 86
(br 90
(k 6 9 0x2de4689a2c9ea9223e26ab0972a50e4f9568307d4f916c32ae2789393d556ba4f349350ef610ef3d3091d54a4c0fa772928f55818469aaa7aa49dd261571d0f3451355264e309f53ed3)
(br 84
(k 5 7 0x82a4c8761cf4554a10f71f21e87618a8ced394f5f71d)
(k 7 14 0x272b09849711e2c4b0985164bb4c458af07d4fb4e2e27a61618ab45c63b0e5a7916e558cb5cc6396f430e663c8c24cab97a4e5253d91b4c5b91355d3d1622639adc3b93ed38b86388b2467b24d6e6109f699cdf611627d063d98434e5e27c7b91869965358e9cc1b6aa19c79a4c9d860ab4f1a7170c21ec6924e87a1942c3968288c28b2929196ba1b0ca489727e2e0be418fa9f61b4e429d)))
(br 80
(br 164
(k 7 9 0x8925258c84910ee1dcb744b041562dcc360a24216d645d5e77a2a7444a42225223ecc3548fb242c34ec7455831c5d135b84889142adc2ac9332aa5f6226af112ab458699dca7abc53cc6b73e8429dc949949327586fd)
(k 7 11 0x47445e4245cc354bf4214c123aa92755622d17578a924c7ea3a61619dc5789d4b55612a909f56e2bd874f0fa0914fe429d13f4bd3b5490a4fd3b4ec742553a2ad0b2d61c1c53e724892d16e41d869520e41c935d4e853d0761a743b9135d60883c755331))
(br 74
(k 7 11 0x13945b1ccb12260829a5d3ab711223a899c91d4b52230d3aab083b0e3aa912d488c730d8230c1166324cc34287b4ba756e13944a141752d44a44575168b8737d829a147361a75562dd170932755615643c756efb26247d170fe3b96f232b8a8935062ad0543e0e484ab1f6878eb0d533d)
(k 6 9 0x14f5b9629d0939392e13cd3aead44e891305625595d27496abaab09365a5d6a10a48848a14975756aab030a2d6e23c931264f126975ab2e7a89))))
(br 133
(br 97
(k 7 10 0x14a46b1c908a99e8a52a652930c755a24968ab4e894a4483a7642a11522ad3a11a47b1c890c631d569d3cab41dca5b1c4490f49ade7641c20e369bd662972d1b54ac713a274a949ade52214912755695)
(br 90
(k 7 10 0xa92951d12d4d92d599627122658a6a2ad6e136b16b84ba4d667d11315f319573d6390714a4f51d1b556c725d662c489a5b1904f575364b95d55cf5ae8918e23d661dc8f55822d8e579d445adc5b89d3b91eab3c87516e47a5a9caae26ad)
(br 146
(br 85
(k 6 9 0xad0974acb42546b9164a9f642911121e4fac10b32e92a44c958eaa42c82dcb2790f3213e86391651e272150896c4c2c9e43ec855a40c9b2444b9033791625c8c937033eadd2a9d)
(k 7 11 0xa913623c3aa6c9da4d524eca59d52d2a44ecf69d56b1c4b8979687903a9bd0f6b92e8b5484a9f483894d2cae8d60acca2a5a276ba1670f5485689d3e9e6960eaa94b6261d43da7451d4b2973b30ab449887a96913a8974e9f642af12d4852e1ccb3a58aeb04a9206a59135089b244819f52a9d948a944c2a48b569e48195283a548992a116795692223d133ec84eab7))
(br 69
(k 7 12 0x908a94a8c758ab4276425883a93b210b74eac55b490d72e863aac60acc49a46b74a85b98e8926d6331055b5c60acd1213aab16e0a69d2a491558c15995c0de8559956834a87d2dc599aea956cf44f456aa456c852e28490ab55e13b230fab30fa48c9344d3a464ae9a49136a5448caba2ab56e15fa2cbc5255556c84428af488b32bd82254ad54cf5af4f)
(k 6 11 0xc113d48aac3fe42042a567ad760acc4f5221b43c83ca6cb236d152110a4ba553a2549b0f2ab60adc1354a53b454e62613735575622744db05399e8ad15b554f642af)))))
(br 88
(br 158
(br 74
(k 6 12 0x5ba74c105bc8e8a9c8b37f882abeffaea2c2dccb4891b22d52152cb4e983170ab8d94745820dae6396f1b1966396e4322d224e91b5d48b23b5116641d755245c4db5cc709c9f4b642add82fb)
(k 7 13 0x2144d91ea9065966a54748bd142956645d5efd549c4338ff4860e8b89f0ce45ce46093da609a98d6a2466360d2d395b8916584e536c1598559364fad4c16b9f41af39428fb0af98dae2ed745b85b93d96fd4883ed743f45b8ca45cd72ed75364f2158221448c935b88715d49add962469b2adae4f25d6a8922e5455d1168bc853aad))
(k 7 10 0x1218e95d22f212a290d253a23a2bcb726cfb217ea8449cfb6093a47eba28eb50459a7477dce63b31182515514ea3a0892947d599b494aa5fb1904d9fc978b927117b0aaa7945893a068b09f69c5cfb47d3aad))
(br 143
(br 126
(k 6 9 0x1a67daac6091731cc17dacc639966b821cd79da95661e48725c5293d56b516a61952126d714944ace5e274a924c5a8b544acc4eb0d0f1913a2ac3facca97d854a7586a1)
(k 7 10 0x69accc1036acd0eb509b5a883579172d5962d44f69690c5da6032d3e47d2e7b1761a749e9a631d6612b3d4884f92b5d27aab6088f26c44d8eab0ad61861031ae93d66875a83b85999c4f6a24f43ad44a9a613da8a364f15ac343aa52613ead10e56b2c3d90ec70ad2968f8b98e43b0c44c29a558eab0c34389f24cc321d5a156c710ec34aaa53afb))
(br 78
(br 80
(k 7 10 0x10e49b1c4587721c6f22cfb63aac20d56438ab21cfa8babc556424a8610dea920e959292344e2e5145b68a5910ea92ba957dadc2deb649849e966316418e0f2120ea94383e97c419bc3e8df074a88ca1c9588248692b710eaf24296c1cd6c3)
(k 7 11 0x9198c8b0f243964244793187352d0328b139aa420f27315d82a423cc8d032cadc578594c56ecb08f658fb558214fa6310a592468b11631bec7dc0cae92545cc33ee964b8fb81b2d6e8918e21c14507378311450f3161820922fb0512450e0da870da571bd8ec35584292e7d07d91d752521e1ac9391b0c8b8fa2a5870727a05198a33454293154bec0fb5d92c0d6e95))
(k 6 8 0x7d0fb54a42122579f60b5d1221867da55533d11923252a54a161cb445956598b77d85b986912a54248cfb2a4529532f0a154c1632fd))))))
(br 84
(br 86
(br 103
(br 105
(k 6 9 0x9724425c9ba2923171262253e4bbec23cf60f69723df653b1c4f82d8e69f47926b513e1dc97bdd26c3)
(br 125
(k 7 10 0x40e567b25e29c9f23e467324a2b32513f34c66a25062a27c8f24c8724646e5e97136619e68a466726d0938d93a46c9d4a95127497c6d0e46e2640d130a8ced2e4f9cc91a6c4bd0ec33c88acf53b4e5ef1d)
(k 7 10 0xa5cbd0ec312648d4648ca38b83b9ee930b6a5a1d86a123212b234153a48dee28c6593629c8e2e4154e9709f25c8f08f9faa28da1ce6296876188925c40a3cb086d1a48e1352e1546d1a696875190512e7b8ef631ee0d3490d23bc7542478751b48d9a61a4fc9fa365b236978fa1d26b5)))
(br 123
(br 97
(k 7 11 0x43d0d3993927089276932fa592145d2f41c143fa2e5e8166cf3d5241fd224f4d24ed560b232aa4851d0e290d0c3c9667a50ca11664a4fc5de7abd11daecee3f0f093388939098e24c419a441ced175393b4bc4be771d4fb4c4bea29c93b27b232772513f2f25e874184f90f2f4e427c9312a3caaa7b1fc8fa1ea29ccee3afb)
(k 7 11 0xa653c8c9b24c53893878937db5c23afb4fb4c1ee466994e1c4877db1c25da64ed0534c4165e9dc944f4e2fb49b2c24e5e8b873121476aa93059a1c961e142254693d8e72545c1651a4ba2e4622c899ec194a18e90e937dadc2771d4f838a2d6e23c82b2c9da5ed342d2631d0eb5))
(br 133
(k 6 10 0xbd0b7a2c642bd7b0f2461e48787a2c4696e5e8b7878b78ca9c4a8f21e50643a4629cbd1618e8794767a5553d8f81e4b34392a328787b0c9d8b73a8a743c488ea53d2d0eb5)
(br 138
(k 7 11 0xc318721186a313d7da1c24da634cc345e42126cb2ccc314ed351897cf60a2bcc716a24c9d509f6c343dac41487638875ba3c0aa9f65845c0c7348cb35b85b2cc876189727c21df6b716e4f90ec34e891a0a7db2c87a0a7db0cfe79)
(k 7 11 0x1053ecd712a829fec7090a4c9090e8b46adc8ca1e5149d8291728b056989cc75f6c31a64156e46c8b0d29343ad491a2e5388ca1c935a845e731912651ad4d36183c9874b1862d51730e8b1916a24c9d61b4dfe34c0bd97a76934bb2c1e4f61673b2750ec713a3f84a946893b98e45cb1a8d4e0831b6a29328a5441ee8a9c9e63a8928a9d43b0df71f)))))
(br 80
(br 142
(br 123
(k 7 11 0x24d8e4ed235ba9c91a1e48ea3250a711348dae6f5e89333c870deab63837aad6f411499787b9d8cf0afcc636ab638358be3da8c9306f558a397a256efb14633d1642d261a68724c49b3cee24c49b4e0e2472f35d121a6871a6934dad427d3b1163993f37dcea2292ab8a8cf2aa6124e98c54ee2ac2ab2f0c24ecfd0ed31319dc3e0e0ba8713997bec678771bd572343d12c3)
(br 103
(k 7 11 0xa322cd3097d464631da7251a61bca8a7e3caf5464364228eb731e274108f499a69783ca7e8da4e261136327f0b1121d6328751ad40f265224979de466988727e8914f5127632c31159589d4a849a0669a3c9caa28c9e65e46c92d140b71ee1a89a3ce626fb)
(k 7 11 0x1634fcd324a7d8c734d6a751f65a88761d44438af34cea17aa3a8a9c6396a28d2f619fa28d2f7d8c710ec32a87d92655b1c43b0cf2890c77d88761a747d8d3518d348e4223c46df64d11b7da1e69a8d2f98c5416f0f9289321e91adcbd538a327f135a88948c21e7e9dc65870b)))
(br 134
(br 72
(k 7 10 0x13f34c8b3ec91a0683b0c49887254a341d865ba9c3794e21d6a29c8961c7c30d0e30c30e424ab1c5195eb791c2c24c379f6ab638fb5b951217290c219495a88fb949dc379068927e93a5250c30cfd2990c1d865a445d0b928d393d456af7)
(k 7 12 0x44d9efb23e85ad416ef7988aaa70d242c7dbde63492bc1a52648d294c5122d5362d494a62fbba85b9dc818fb55a24378cb5aa6e920a790adc3cace0e29d5f4710e41d863eca730d262333914e5a987598f883b0e160d343956c11261bcfb55b1cb51124a60ec37ba0c539134863e46d3b4e55f678498d68dcec41ea294a4e90d1c619822f4c355ce5ee272cf0876090761bde629f))
(br 126
(k 7 11 0x2444891b49bec29e4629c9fa974718e2751b5bcacd77dcc429e5629daf1905793b3191860c5cb514e20d3ac38c88cd149128e8d9824ad3b317dc7c1868b2bd22146fb0af30e570598c5416e61ce47d9963ed6e24d6a61d25221aec72dc8b0b791a9c1aeab63848a256efb0c74993e27c915b8832dd0eb5055a529f32b0e62f7)
(br 94
(br 146
(k 6 8 0x7b43a0c28c87419ae9b1a63ca170715d8fa1620ec134e5210e8343d3a10e4fa1ed38acc482a3e678fb41483a892f47ccf699512531541dee91)
(k 7 11 0x913dc4aebb2924e9193e95861ca5231521649c7dc7ccf4a53e12f6791321e52fb6bd14a393e44dae3ed3f44e3e43e1608720df74709344df6d743e5227529828c328c67b4c8d9a7291a6296fb41c83b4d0e519362b312a2245ee9493a1870b16a9b0a721ec3186d394c1e8b55))
(br 78
(k 7 11 0xab0fba4b1c7dadcaf1f69b04394f2569c1c928cf19f05ae841d0ec38a8aeb3c3ee631518e5ba0e57c94eb2b10e599562ac8728e7ba466f29c919563dd0efb639251f6936584560a7b9bc8c905839eeaf20aa7069d560e41656516328761a0c5989365812639d1e4b072bd6e0f687232af10e90a0a10f258a9257bc1d870f)
(k 7 12 0x187212cc2bd8630d8ea7031ca75990efb448fb30e32224af92c7c6191283a3241c538eaaf92c2c83a62574890eeaf2bb0792bdc6396608f43b1c699eec3419055795d83822cf78794752da7070c37babe4b15))))))
(br 74
(br 125
(br 142
(k 7 10 0x32adcc30879ca8eb104ea1c4eaad8e2ac4ea1d871f0ab27687638894f56e27a44cec4352544a7a8761bdc86a629e8a3cc6d24f55121c9e86fa88f761962710b29daa89e9c4f216e7128a8b04b3892f4ed0f5127632cf)
(br 65
(k 6 10 0xcb15643b1cc319693087618ab1ec870f65590e9d63c7c51c9d1bcff13aab25644a3287638d765ac4658ab2768763844a1d86f7)
(k 7 13 0x7519ed724662fd1191236396e6588759cc4ea0e6876b8c33f5233d2621565b90f316b8b127f2948c34638fd4f56e31c53b3c1ecd2b716e59a1cea32cb7878b718e5bcf45bc352219e225eefd0f79888926e530d0de43cf5af5f0d794a0a2566bca51f3ddfa09d678c1949ef5d92859ca5312527ba444fe52d70cf8d89194ce61a19f2b43e326d)))
(br 140
(k 6 10 0xcf42c67a9c29d668f99f1720a47dfb2b24a21caf0af58b2e2e1fb2b1fb1f0879ea1b0b61a0ca293a12628e6259a4ab745c8f8b78594e4eb0e7b0f09dc2c55b3e4a2162750e8313a67aad871d)
(br 130
(k 7 12 0x33c91a5687a9c978af9190715f2353a2e16661ca61e30d074521e30cb269053c1caf618c37ea4429cf710e9d6199e1b5232514e0ab67d747ba0cd21eeb709dc85397bb0d230d13a18615cde41cf67210f53cf429d1730e1e45cc341a74cfa2891b3c95922a71ee67a560def741b0dfb31)
(k 7 11 0x13a53b1c23a8b58b3c14d22b724230e3e1ecb730d4e7b86bca429d8e5b9d6168d0de4589153c7bc5c489ae3de3b255b88593b1d63841a741de3a2249d41bdc50cee48b3d86ab061c2d3a1870b4687badc8584eaadeec38e85b986f723e8595d7ba34859ef1d0f22ae3a9d9292529d171268bb2c8591a4eaba5754e2364a8badc7ba2e1ee3d43843a74f75584d0f483a42a8a74f214f0746b0e7b0f))))
(br 68
(br 134
(br 107
(k 7 11 0x46d173dc89946cf2771f19e7ba2e226cf29ef78d91b5447ba27398faac45897216835391f33c9cc2d6a4e62f1911b8b84bac4a35391f07939946cf13d8dc2d6b23047677514fc43a2f3910f1b589394fe5221c47a3681ac49fc4d9e19f3f46deefb)
(k 7 11 0xc127c6096b3920a48d569c9413ee3a4fb3c3dd566983ab3df621c43a16475eeab5ab1c619a6106b50fe182fd98bec5b98305a388dad4d346460a32830fb5b9868c883609567207f82b0cb71265b90eb548867a46b5139898fefb23e93a7f198ea9c7d96a98a724c4a54e50623eab13f85a3f192768dbee3ab3))
(br 158
(br 107
(k 7 11 0x28d0ef716e3dd0e67bf48d85aa1deeab14e33c5e99e55bdd6a2345291a5ead6172316a2dc41a9c299368990646ad61647ccf0878da26a77ec642baba2acb7a08b72ac8717b0b5aa2f0f2be5e898a76c12f53e2bea35b9564aca4c8d9e09eb7276c70f70d71b5a91a475453caf50efb)
(br 89
(k 6 9 0x29c8d26c514f269a1c43ce437a16559056185a9350e52a0c43853b0c87418c325298a1e0e20c576530752c3c40d1b5588fd15390c355cfe3222b4187846d56c72dc454f28da1df71d)
(br 101
(k 7 11 0x43c87a3c5ba2c2f50613ebd69c5c87b0c988d68f91eb517a16a910f269a7c7b8f73b98e83a386197a83878b716af78ebec61841ad4c398891d2cfd50c7ecc4d61234149448ad51e02bb1c974999eb530e3e31cff27ccf30c818a661addf763206699861ec9f30d069d)
(br 83
(k 7 11 0x31c61a34518f7235870f18e20d871909d5e9822356e09d41d0c8aa733161c148e88e92c9198891478f76391d67ad45a98e2742ea1d8245d0f28620e63052630761b4c1bda633c87398678b543ce52b1a69f246ea1fd153f44393f4518691a4887304c713a7b90ec34194119443ad49d8c32a9164ec663afb)
(k 7 9 0x872d49289ccc62e5a89728a877daf46992334e2e6084162ed35e91334c7bb047b85b4392ebd475f6cf11f559a68c8930798faac8f906875a879079a3aac194793a9228eb3c1feb51e4ea1663a41a1df6c7)))))
(br 146
(k 7 12 0x34c55bde1eb518248c14a28a5a4657ae869c56562dc8290ec30b6cb12951e0e52ace1e32d3e31cc332c6090e52acd068d19e8a843b0c7bade1e20acb30d3e31c82b0c52acc3c9ee82b2d069d0d320e3e7d88787843a0c69c549f0c343c3e624fc67a3ed322a5abdd22bd05a8b33cd15f62acb512fa8bed9e4645a96651c3e161572343ca8bec2aea2276fb5ead5ef1d)
(br 140
(k 6 9 0x2cd4643c7d0b1861868787a75050fb29dae22ecb22ed78f851a26d767bf45a8fb638876189dad4c385881ac4ab0964fdaeb530ca2a72a8bed9f1d)
(br 130
(k 5 9 0x1153dc9d09ca8b134fd9e51652252d38aaf444d232cd6e65939065bad1d9e32deefd)
(br 126
(k 6 10 0x33cf71162354f2311b8aa3e4759e46ccf6b89147455b5deeb51ae2d45590ec72dc7bb2c97a262d5eed71a8cf3dc31cb7438ab2ddee512342ad066bad49a35c35d9f131ae5ba8c304c76bbdccafb)
(k 7 11 0x27447e82bd085b5d7ab51f6878518b343bee3e48cd743e168d0657da1e6996a4e84ec3cfb0b343b4c28c935b98643d9631daef74684d0874193e87b4d7b151ee46cf7918b11962ad86f78791b3dc3de2a4d22a2dc5b8f655b1cc37b995f619f1328c6bac41f90b49bdd6b1d)))))))
(br 134
(br 56
(br 107
(k 6 9 0x33cb13dc6791b7b92146d62ab27e908932368314c576825aa6d632322644d9e4eca8a6294cfd1b5893f46deefb0cf29e7e14e5acfc7d94e5aced6319)
(br 142
(k 6 8 0x1627bb4c247413ed62cf0fb58acc678d33ec47ad5623edeecb11b7d93b08b58b3da644c46d0f3d1a6b113b69bdd6aa7)
(k 7 11 0xfb16243a9c24d176589fa769329d862c4f729d6a6909365986a51a60def75596a2acb56385abdd9606f7b9f64f52969b0cb7538d31565ab1ccb0a893b9eb4d865aa9ec6910b16999e47ccf14ab16587bb0c61a32d353a7c418654f5f619e8b5a88359841a2c6788b589eefb0b145ad5961666f18e65a0c0eac733e4a37aac246b16792363bec3dcea58ad53747)))
(br 44
(br 83
(k 7 9 0x10b253210c3b189190cf45bb5c6188731cc341c649f9829c88343861c9d2326d0790c145e8ff6388b6793d61929123679873d0ca8c936b12d8b730d0efb1191b50e24ccf6393d12241d1b214e58627d82d3)
(k 7 9 0x2c4f733c41c8c41c6430562305ee33c9ca7eb147bec22cfb589ee6784591eb12d883c147bb4e42cb156698ab34d6267867aacd3929052ac45d620eb39678cf45deed3378cb33cd34586bac45590ef70a7c4e7235e7e10f3d8db3df69b))
(br 89
(k 6 9 0x24cab0b745d0b988694c68e2169722c7da4e3a750c74990b24cc3538ab3eca70699cc5d628309329f0b45ca314e8bac632d7)
(br 83
(k 6 10 0x6999f1341448dae26caf34e3a35c83348b748ac4246d75e88ca4d8e48d3b45da63dd861d49f246d767d8c1d4832449eb5e460839ea76d74e6330b18e5b99e48e0a33da721)
(k 7 11 0x2d5627bb4c7b8b585b1c988fb5763a4fb3c31d627b88ebed236789b23c5ba444fb3cb61624fc14d390b2c989ee27e8f678f733c90ac556047ad59e2d5625b42d2191898b3c24d6227e8f26d9e5b7d82d5172dac440c9b58b3c5ac2e32d7)))))
(br 140
(br 50
(k 7 11 0x4f93f6b885a945899e53a7c24d661754f0f20620e16d7a887d966b123e91a0a8ba9c55c2e733d09b23cd75a9f64ed4e4e429e72fb8f89dad4c3859274fc4b94e4d8fb40d1f5167c7431d869483fd1730d064f88dced176bcf46bca54e0759fc749da7a9fb5d9efd)
(br 126
(k 5 8 0x1872b35c419ae31d1765841ac56a275871f16a61917658c3538cb4fcf46594e2d4c38e9aecf)
(k 7 11 0x5393e2c61f4509f67a172516a618b530e162c4898a758d1458d459f1d18630d17658b530d4e1a6cb0d35a96e34d86a74f88facc8f99ecb186246fb67a9e3a13cd31868bb2c5b88761a9e1e0b77db2c8fa7e25acc918d39fa9c5393a30c58b2e3a8319e1ecd323cfb22f1f658d32dcc353a7c17526588d34e9962dcc353c3ea33d)))
(k 7 12 0x2dc49956c70b567c741e526bd026cf5ee1f669a0b290d68f96a3dccf20df73d12b20ca69d6384e91d35deeab2d46793a1bd1d7bbec47cfb4988767887245eed35ea6c33df6698911b43d9069d8287bc7424551828cb3d1a63dd0682a75865b84e9eefb4157a19e6989f10e8326cf421da667c74bd5aa9c49883061a9c938395f0f9e90b8e8838f30f4153ab3)))))))
(br 96
(br 68
(br 107
(br 134
(k 7 10 0x5b93e5389b272a758867a0d471904f946cf8b9272a32322691a0d4f0519e1be0a7b8695881b676831cd0e25b0b16317163234d891adc8b931a39ee8fa1c48d024b5233491346d1f43b3d46b507b899462368528e4ed474fe530316e9d88328ea38bce56246dee1629f12344d060f71339a9c1cc8591a6d9efb)
(br 140
(k 6 9 0x3ee7228c9f81cf421ca37e96313e5b2cc879ea9c599471f12d7d8a728dfa0faa381b3c4d53d10eb54d821e733d4b54f0b)
(br 158
(k 7 11 0x28c53c3c2ccde458732cc8ba2691a0d4f0517a2f4f206f53adc5891b7ba7c328f229d06cfb188513940d3e1051e6732340d36b10cf2869da7c9daf5062f646a72dbec42c30a1d7a10ebd398b7458875987ba16632068710b2b90e3790b31af536162b72c6cf10640ebe87a1d46b5)
(k 6 11 0x11a5ec8c5ec3c4697afb13914f2924e9cb3d7b052be379069192a5e9137d889ad6172d20a2baf722651b3d6a3dc37936cf7dbf47b97a2f4fd5a8a12f433ce681bf5f749))))
(br 89
(br 135
(k 6 10 0x25a8721642e6a7d061c16528f8214bdbad2d454b617312968f94b85c94a2887ba9450c62f4de2edd41bd567d1a50a53cbab0d170c32ad4efb9c843c2e073d)
(br 79
(k 5 7 0x464828a77dcf48c91f7d90547d864653d539044e54e20a7dac68e49e520fe33bee3f31)
(k 7 11 0xb7156698a5c2d6a8714b928b59e93d82841e7b3f4a65aa72968594b14f051e46394e6955885cb497bec86d2d8628214f298290b96d7420ebd92a7a28d0786d2d0343a0c28f1782851c5da67d9564143eca42ad6e2de36296830cf050b730cce20c41a1473abbee2f3d538d30ab9ebec45ccf0d8f8bd17b3d0cf0d083868c798cb49d8a73a841a9d0e55c661739)))
(br 83
(br 105
(br 67
(k 6 10 0x96ca45ad2936a3298c14576622747d92bdc4c68e95bf4524b21745913a2ecc49c9f4ef3d12727a94c5c41cee730d)
(k 7 9 0x21b0513d43563170ea435621d5ee13b3113b3d1224e4ab0d82a7c8b84fc5dee21a95a1e6f2529f82b0c41e7aa481f4b73d9c8b1415392267bd8d2213a92bdc2e8b33d878b111f053dd3eab25a2067a5884d6961ce7b477e8b114628627398689d2571913a574db2525a7e8814ecc444d279cc360acf))
(br 97
(k 6 9 0xf72528c931244ca51886995eefb27a4365a8ca1e4e49ec3c8b91f9c93d87d05eeab17a436960e61f73986965464947dc35eea122e9388ca85250da5eca53d958f749442cf61e4f493c367305)
(br 103
(k 7 10 0xab0d24d8ab29c8c10aa13d8479b49109d3da7d57131135a9f62273143491bee0a247052ac4f50d89ad672730d248d4b3a90d50a8c968a127b2d466724e492a5a57433d8d399ec4df62524c67f2b2ba5ec8ca2a7e5c498af696ae9194f673138291f3ec5bd4b89cc42d51f48cfb98d8dfa0b128e468990f4727e96d8ca192db184168f6753ca189ce61a83)
(k 7 9 0x22c7b28c4d923399bc2c5134583499c7d9d5464148710e44d7b0b39ad419c85898872165927295af4e62728596546a1087398f74153d9c87e8da4f10e734892387aac2f47b9ccde1647520cf60ba34c4c3f626752267b90b9e834d8c34c4e1b3925a2767a28691ac51386a4556c7))))
(br 80
(br 134
(k 7 9 0xf71414b50ec72ba4b50a81b3c6185b9874b8583990a93d25ee21e52911864c59e30c911a661cc5ee9f051c5da618f4b61898c144393e3ecb541c4d9e1874b859410ab28e2ed320a27da641b0c8b8cf8dbedef39)
(k 7 10 0x838fbada172d0fa4ec9492d7433e5a1069d92895a74fd28e95c96ba591863dcc333c89a067ba16b7ae84ae4f254e82ac9f69c7c13d27a393ef77ed245b9868fa1627c89cb441987056787bce45a9f62d5a6fda48831cc94c0c7bd047bc9e4abd))
(k 7 12 0x418679ef0543c3dc7915bec8341d869f13e3b88367a8c3dd8630cf246886bdc619229d7dadc6399e19efb5b8870de3d85ace50ed31f62d491bdd0b9cadcce33c378b1678f6d310d3783dec6651e5f63dd0b5aadc2c5a68393d494478ded37b886ad58e1e48593d6eab4882d451e2651d237bbed56c710d34e4a379163dc89b1cb17db3d06246f70918b18dd0b1710af77db3c5e8bd9388b42b4d3e9b)))))
(br 80
(br 103
(k 7 12 0x244959a6529d061cadff2d0a327c87206833c879186911f652bd01d4b24acb4bd9c95d0fe41af6533113a1069d28a41af65325091ca6ba10a16606771069b24e21ca381cad3a5157b4929210e7710a9b948a50f3490fe328f2262529dd4f42937294f89f20c94869419dc1f5069b9cc3427a065152a4ad3a29681cac61ce4839688312a3ece61b19)
(br 123
(k 7 12 0x94c94948619cc344887f4f8eb491f62ac9f6998628e6bbed0f2487f08386984f2146870538c33b69a7c9293e0d23e9d69241aac9ca5292929a488330b0ee67718e06141c5c7b5790f44c87a72a31cd6e43c3f93a53a444e52986a0d562345393a9143c5794e3ba0d874f07b1bd224f8ab27cfd2f47d3f94920d3a9b05b92761a755d24e30e52bdaa88d16e618ab30da69d1a6bd92898a4f4918669ca61b07)
(br 133
(k 5 9 0x125524a490352d0f9289ca9e1b4f1ae9685b907254ea6c4343cd1e5b0712a6ba72928c396a1b19)
(br 83
(k 7 12 0x4e49c9dd2b04fa55fa12a9f4e61b190fda492d2f49d1254e97b05292fd20b0d3b8598b3898aeaab2390c343d886867aec8c5e434d305a78496ba5ec1434e96123bad2e62fd958874350f24289a1b2d0ab2dc34b0d3a5ea1b05838fd05baccc38793e954363329)
(k 6 10 0x30e57492564ac645990f4855621e48a556e46433cad0720d8649c1050733906611865ba47032489081bd561ad872183d552512295d24d329)))))
(br 74
(br 140
(k 6 11 0x11f16422e9f23ec359a0c5990f27c43d399eadcc77d8c741ac45b89f6184f9cd66167171d4958c387ca49ca570537a9c21cb330c61adca787c2c4352b3792b27c9d7d84ec5cc71dd06cf)
(br 60
(k 5 9 0x29e1ae2babcb730e7b0f0c3828a31399eb0e1e13e5bc345b96df6f727a27df6cf)
(k 7 11 0x10d1ee6794e3dca733eaa96cf45ea1a2c4cf29c6794f5f16259a0e7b0525a0b6b186861a9c5bac4b39ebec6198e23440d5e598b3618d72dcc33dd1b3d0b73dd1b318781ccb35388324449619045b99e33d235390f6192530c9331828a32dccf0912da9c416629d14eb30b129cb629d6613eb3236f22cc2dcb6599948d98925f729)))
(br 62
(br 140
(k 7 11 0x274559a65bac44e48741b3c878ab43c43a2e4d957395885bc3d3ab319e44ce64293b4a4fd4d45593b43c36963eca594b94bf65630ca32c41074b4094b214b33d8790b08385ac4519630d102434fb2ccf672a70a323e85a4e42e069b58820e1ab116e43cf44e50689c2d4e10627e8389a9c20d629b28d9ed7)
(k 7 12 0x1aef71ee678fb34cb5538819eefb0592cc7ad32d53b490a3a6cd77b8a5bdc9d2cdf652e1f29095ad53a0a726da65958853966fb1670f9485390f34c7d96653d54b33d9ccc434cab588f71ee43a72cf09ad2d274a6aa1e4fb2d68e1645bad4fb10e67b4e72b14d9074f469ac4692447dca420c597d85567a5969ce54e19e790f246c8c2473d539034e52958bedaf0d))
(br 134
(br 44
(k 7 10 0xb1162fb0f74f946232cf5291913efb58a0c414d33edee13d7da142167aa567849e2e45b4c98bec6bc6428f17829561231719e8b698f751df73958a6c195f64e519419a64e46920a859ee15657da622d07399ecc50a27ad31a6419af1952893ac48291722ed32ad059ece522a7)
(k 7 11 0x2529cbdc51d4a214a54fb3ca393e2dd172ad294886996e919cac4146831474e6629f58acc989020d3391052c63222cd285069a4a32a541843a144a50b312953e0d24e67a1a6279a563492932948a9c29cb12d458bee7214f050f74d94e58bee520b196643cf50a52a9ccf26252ac632d7))
(k 5 7 0x87acc4db5c419394d88559ac42c4a326c4d906a56bb3c10f0f4e50a10ea52065a205faa7))))))
(br 88
(br 90
(br 140
(k 7 12 0x34cc2a5a9d3e34ccb879036b8891f428c418875191649a9cfa819ccf44fd0fb792e81843a06721a649d147f957398f93b31e161170327e29e7281cd441912112a365939539b59f1d2a28ea72679399ebf429c9dc7d3e4f46bcfd3b13f4b15623aa79ea769713b8e93b6bc9ea245c818a169b3c4eec655865cecab49867dad5f519171264fceda71f0ab538ab6bc2e730d)
(br 68
(br 134
(k 6 9 0xc714e4d8c72ad03418c748d1c8198e6792725ea31d23628d9e33da633e06122c708b53b4d57391239f89b28c9216f3f14131c6d2225d27a891349c89a2e8dbec8ba368fd0672d7)
(k 7 11 0x246d7a2af44398e5b88b6787919c975ec7448a7245885ce4da04f3e8db5d06d438afadcc655c548791b22df7398e81350648cd49ca05fa1066ba7248c6c4d9266719655936d35ecc4244d72068bae88ed445b916910a327a2a81b5e9240cd714622c9353a067235c95a7225d034e5af49268b70a74198e40d1c8290e2beb731cac40ce5fa19c19da69b29c19d4e0de9125d5642c8598c31c8d034db5d7b3d))
(k 7 11 0x28c9329c9b1961954e4f5314d8d72441f646a592e24ca726cd793d4692244d724e9b3c91d46c22ea36bd3c1356e34cd29b0914d818d06916b8a746c57d2cd33489b3c996730d21a0932de7643c7449ea30da494b23a8392727115959155e824e4ebd8ed248ec34f2524195553caf456d0ba787940c694dc3672a1)))
(br 140
(br 126
(k 7 10 0x27494929599e4a108d93afb167174aa5ca091d09555a0df620c3da521ee0b233fc41aad4ec711613b41b1cb77d94b49c6995f398bb2c4350612e834a8a71647da563a2544aa5c20cfa20d4ea309591a068b0b253b4e72cf)
(k 6 10 0x11708645bec50a9d0b11610e55c7df64350b41441886c6daeab53b1c6396e678c72dccf308a133cfa4a49388330b2c25d2756b3e2e284b326c551a49396e7d2964ba4f1727a8ebeea29d))
(br 125
(br 126
(k 7 11 0xcb2dc26dee69ce4428bd488854e49182865a44699632dd230526a799ea244ad8e5b44f8c79588b9c9392dd22274cb25222cd2c741cf60a0cf31e7e33d1626def39aaa549c8245ef39aa8b31225994c89094d1e0667a6cf30d0c72de56215122dcc722cd3136f79c8c74e61aa1)
(br 138
(k 7 11 0x9114669ce487ca4368ab122639963a2457a0bd58e822f60a91043967493e87d658975e9e67a890448f3234ae3a5e86396f2b4e8309f4bd08343d2b94a7662a105459e5b9e6564ae6a020d2ebdac9e67aad)
(k 7 10 0xad23aa10fa0a4bdd8e4c59e898e831dae59a241068b63a567a22d1b3dc4a4f74a92950b1c4a942cf0951a5ee2ad8e2847934d9e89868cb20a4167a8920a555059ea547f895226a75589b4147ba36650594d8d7449e56e22e6565c344ec8b5588b438c72aa3ca1d9625c7b9e56e1e434cb35567ab52339)))
(br 105
(br 83
(k 5 7 0x94a0a93085508ea56856c8522ab09ece4fa2426d2455a1a485868aaa730d13182a25facf)
(br 139
(k 7 11 0x1664dce4488bd03ea7cf248b2c4e4f242ace7a89048a6e730d2ba4c55541d2b4e9155ea1a4adfaa1136488a4c549d2724f415cfb498a9e53e2452e22490826c9f3ec54f212e691f53a485234907d3c82acb35548ce59ead)
(k 6 10 0x19e9b13d6592748d370d2247b98e44ab44e91256a1a7ea841e4b30f29b11f2cce61a033e730d4da0e795088b4549ca444f99e18f4745516795693927a1e55b1528e9592231d474ae7a86bf51341)))
(br 130
(br 83
(k 5 8 0x10d15a224ad36c542730d34912850b7958348b295256a19c912fd15a5b8a49f441ab59e91)
(br 139
(k 7 10 0x1fa48a242b68a909234c43e95a509ae2751e116ad19e5b9f4f32b8ad241e5560fa795995e27a6b13191d1c91bdd6e27a6b21a98d1cf721a5092aaf6589ea2495106ad21a284ad91a5c434fa43512435420be9156a8d9f39)
(br 69
(k 7 12 0x22444a5c8689ca2a91569e405391a27474ac4353d3f4b3394a84ecad42524a4ce49156b1c7e9494e8fd378254d2c73fc9f4190d22aad3cb2c50e4e25f3d122898184e4914acf47e922892da8a9234f9188a9f450a7656cf)
(k 7 13 0x1fa1aebd48a249c922214ab0cf55a45122b53d434f213655b3cb709f49c3cb5cf76585099cd73dc7ede451e728a9ee4ad236bd8d9e0aa30a844e491c569248e1a795ba8c4a506524f228e7bd259e1e56e9d19621a795babe9e7d))))
(br 135
(k 6 8 0xb3146579f51722aa71174a95a10345ab4f24748ba7542b7091274a10bd9e9e4fa0b7569e44ea2aa145a2ecb)
(br 145
(br 80
(k 6 9 0x22d131d149568f719e8b29e3a2827986c841f43e95a5e9e6931512b678ad0ad1f69315a78ad8ba741172715f176589dd04a72731721b295b8ab22c55a9d8efd)
(k 7 10 0x1facf19ea70a75eb5c4e9fa22e91274fd9ea54488f22556e26ca7679fb0d10d5b98e5391222cf2ad1174a897245ae1fa890aacf5224ea54348f27ec345253a0fb494362e53ab59e224246aa952b41131d112d74350a7e84c5131d4f4ad0cb0d48a9d8eab))
(k 6 8 0x12259224435ae5095a7921a56a061af6315b2151826b3d7ea24ad48b3c538a721ad744883c750d3f54222d5ac7))))))))
(br 90
(br 140
(k 7 10 0x2749ca9254497ce5031d1869791d519514e49ccbcbad2d02fd0a8a1e7622ea39cc3413940d155a27ea344e3a4fca32732f1074b14b4e95a81968a325a9ca1e1b0b085cbc41d2e5a4fd2f8e813cd31e68aad09d81c769224a28c794e68aad1063a881a0d3a20d5b2d4088ec9c9cc144b53985a8e1acf)
(br 68
(br 134
(k 6 11 0x44e3b3929634d51ac851a272d52e162b51328c938a39faba969845192782d459e47469ab46196e917b8a5c2c51a2682b3e72691274ed3f22e3a24c8b2dca3a3828c83accb61703)
(br 164
(k 7 12 0x34e5e89a0b39244439ee82b5c419229d0f752c7b99ed3a28a310f4b3de2a544f74560aad1ee15d67bde461871f08b97a26cf3ddf71d1a66b8de25e7dc7c9793b6bbdd0e44d2f41434e5ef74992b09197bdd6efd0798e87bc14fd4765e48c33a1739a2867a172f16e59c4c95a4620d9f053ddaebd)
(k 7 10 0x20f2d57467a1635deeae93a1ef5d8ecc4a88fd988155069d07d1a6a2ad92a049cab282a2619f0544dae06348c54858d38ada53918e598935b9a64e63efd9785e6a283a448347485c0c4185ba1cf78792f44cf78ed164abd)))
(br 60
(br 134
(k 5 9 0x18e3ac2c938830834393e4998427da727a8bdc9691d5264e2b67223a56c9c41ce6a2cf)
(k 7 10 0x8593b1d5157b99f1d2569d12740d15499151359e217034553b4923a3ddfa22b4942c5262a22a3ad268acf568a3a771d51445493d155b490b78aa0630cc793c953a8114b4e61652c5193e41d27277b88e907694e59e24ca5c2c8ebdc41a3e475ef59928a5c2c27c659a69393bdc1de7293b3c49e0e30cb756cd795c5692bd))
(k 7 12 0x44c7e9495ea1b1f091c16931517a898d72b6a29dd2b43a9c0fabd4769286b3caa95aae885d56723dca71f63dda682a4c3bb3c4152634d4b4159ead08b19e77aa8871dd5a9da488aa0c3dd1fa882dd5a633f62a9305bd25faa710624c33a8d5acf21e4ac8ec3e4a20ab4d255a9d408519591514e4eb4b43c2c96ad215b59a8889a0a7714643ab672cf13b1a72724f59a8bde1a69))))
(br 78
(br 140
(k 7 10 0xf2a89fb4916e3f586950c312a5b4b2b77ecaca58b730d2b0f1f661863bec2b6964ab0e8a23ab3106c37ec7c276a5c956e23a2dc87a2a5b03043a0e8a96d2d870b096a0d1d61881cb51d5b91d41461d24811068ecb43e98640d155acf)
(br 164
(br 125
(k 6 8 0x103206fd1053de5298c54829fa30c92af494a4a91ade2a9105eb3e5e12efd455ef1d06192efd147155e903206fd0f2244a399d4682c556f2b)
(k 7 10 0xad45b1c25d159294eb711256b0c638795b8cf61c0c2b5165391d2451729d7a4749145c892b56e0cf2ae2aad61bdc3eaba2f42f536484f783d55064842dcc33ec56563dcc30cf61c0c9592b61c55222475119f214555b051661eead2cd1622aaf2cc5192e3dd0e3daf62e33d4e4ac21c35a9def0722a7bab586d3))
(br 148
(br 170
(k 7 12 0x7726d5122e61cb421c93248d26387bc1d8630d662bc899ef07262209845ba44b35d18e19c7b5b840e1eb73b90f8394b2970f13b83c16a21dc8b881a45870796a54156a76396645ca75b92b28621f03a3c1d87212a21dc6f0f35141a0e105078b94e4ac21e0621c79a2c1d86bd)
(k 7 8 0x10730af46194f4a8615ebf43ecb23ed7b1516e2c92a5e8952f5fb2b15e2556e6197a29ea3a96c310e51a96bd8ac3c7da96a8841bed07ae923106fb8a85797b159583dabc2c9074ab0c818af41d2ab72a2a2a9e1874b4194583af61f25))
(br 68
(k 7 12 0xc322a92adc1f725a28c71ec318f6b730e5aad0fb9685996f2d18715989270e681a4f45107159296410e5bd6df6458872d2f76191d087a3aab2cb0cb3087bdcb2b798893a06c329687adc1bd565989119e8591d7bda5865b9664b5d0c35988aa3a4561f694956e24b5156a045398621e21e7da1e3b5b308c34890f28a831869147487c9e4abd)
(k 7 11 0x1552cc2dd2a2ce2a4b521aaa9c579663dc85a8e7bc1d2321618def0f5bc949595a4ac3d90ead578ab34c21e2b0f4160ec311d7d9454b447e8a96a043de5aa2a3b216191712156896a42f783b0eaa2f4af41c43d6e6393683c2c2ad8e102ad619075b869987075ebdc5798e48d0f3dc90c556e454774ac43a2b075e8c71ee51e0eb73785b95f4f10290ab47ba2b0761d664a79)))))
(br 72
(br 94
(br 138
(k 7 10 0x1e446e5245cfb20a7d0cec344cc44194641541378a3246f724633e57053e88da246ba2f290f76bc8c6bcac3ddae7d7d8cf24c3c9eeab61d243389692f1150e893194b4be520a3c8e9283ca5ee564f70ea3fd2c7ba7c6b41cf325)
(k 7 11 0x7e90b0ee56bdccfa89e430d2d08bd26a30567852ceec38590d0699ac7f1d62e61d25ef3925a6184392e5b9aefb1079694641c878283c8c32d97b0d2612f2d18e525867707f8ba4a7da6d077b8c34b59f290873dd86828ab34c829eec38689892f40e4acf22e618c3868899870792bdc2968761c2e5a4bc7dc7c93a1a5262e7dbddfa89))
(br 97
(br 68
(k 6 8 0x1155690f8e9251eead96dc428c7dcbe3a3e8338eea322a96a1d5b5d1f6828a0a46f704fbdd567d20aad8ad24103accfd0e4fc637b94794869c7d0b07b55bde730d)
(br 103
(k 5 7 0x2ab21255072d07bd262b1d1153ca72069339ee3cc5692ad)
(br 83
(k 6 10 0x20f0d10649e0f2d055c1e1a3e9fb4911d2c92aa492daa845e9ef77e825469a89de1b3908d3f4b23f4d315242254fa29e20e7234d23909dc56d4396c1e1a434a4c849f246a5a0a5912b7da55fb29)
(k 7 10 0x56a424acb4fd25b0d1fa3f4adaaa1b3904541e5a7e8832bc96c1e1b292524f92907b919dc25b17a5a1f4f25b07579ac2dcc743e16293517b9152b50e4560a3f50d1968d1f47ea5a20f0d908699f70d7ba965293))))
(br 91
(k 7 12 0x15a063ada8cfb49086c84fa525f60f27d07da4bee2a9322a4a47921e96a4c8992c2c4b51592831a6e2e21a7e9bc7da794f21a2c663a4a6df61647ed3d072b4c229e4d9f42ca1a24715a4bed262b45922a09e2cbedfb491f70d44bdc139979497ba264e52afb8e9173ed5a4e4829291e62b49254facf07d292fd2527bc34e622682a427721a7e91a594990d234fd10d948d2770fd94a5546a7)
(k 7 11 0x2429307da1d2715092a5a7dced26f7117969f6cf10e0c7177babc458a77f90e4552120e41d164a4892530753cb41ef498a93642c8abde0e525131d1168f88dce5ee25a83c9616287494e44e43f7ba250753c35560c65590e7f10e22d56890ab7db3d5ac7))))
(br 126
(br 123
(k 7 10 0xa73ec978fb5063683149a09f6d755b1c1e69214f499c8fb4f8a73ec7da5dae246a7044a5e5efb8eaf4a4a724b89c9654622451d3cfa4344b93951d262e48d4e2731348c9723a2049525e9196672a37dadc27c24a4c5190a2bc92a7106613b92f2931d29257a7ccac3)
(k 7 12 0xb728cd331c59a2c25e975e8975bbec3c83ca932b20d8e4ad46c31a65985192ebd156c77d83cb1ca361c7c518bd3fa722dcbd4492712b8bc148bb4c24d7a24c46d2b1e48544a8d6efb20ac3a4c54248c3698d39c851d56c744821d46c38c90518e5b86961882b0c8942861b4c93498a8d305930cbd43966a30c3050c7918d3a4c8652a7))
(br 66
(br 97
(k 7 11 0x90a1f29129a7ce41f6ba9692d86a3a43421aaf41d3e72610ab8a8ab4148e8f7aaa1a6120a5591f159c91d4349cc2e324847d2332d14a296421f6730d94a9c456924365223a86aac3ecad4f9cb3ca4855a8ca4bde3a968518ab7bce61a89)
(k 7 11 0x6790d7b8ab10e22556f733d1623b1f22a4759e2250d5242ca9286ce5eeab7d88cc2c82bfccf12141943436722332d6b895272f74863aab53b1c1467da4a164543e90f7dca445ca4a1afb4d8611d69f390fb8e8fa4e61a897b845c89bee730d1f71d06ba8e727d679191f50d05a2acb47ba2a3a92367c754eb7))
(br 60
(br 138
(k 7 12 0xaf1642bd6e61a045b87b946b77d8ab2bcd361c7413e44926b31053ee56b713ec30fb5b8f761c76927d1072bd9633d8630d0230d259083fa2c67b0e92ad0cf7d91707ba7c6f24e467d1ae35e4635ccf95bee9235c5b967591f64a4ac87a57250fe5259ead518fb0ad61827e4e8fbdc91a4e95d2cfb4928a15b4b3ec95a6bd)
(k 7 11 0x1ee4ad9ec3030adcc734cc37b820d8e69b0d9ead2162b455b1cb77b88b67c342f5f631d8631c4baf48ca0e44b0e1622eaf06f24d9651af44e4615784dc5c839bcfb4badc156fb9cb1caa883b0883a79128395ac37b81f71d4badc7d946bd05e92b1d20df6c71198e91d20cad63b0d9f2d))
(k 6 11 0x5196e6195f2d474928c32dcc744a535d2b430c92adac71467babd1a18e57bdca35696495a7294a4b2107bb1c98a5d1212e519044b947451f469cc652bd))))))))))))
(br 126
(br 100
(br 98
(br 144
(br 158
(k 7 9 0xcb3ec1c4e90a48b0c4b87f5787d558ab5b85b956af89c8c2756e25d662448525d5e2bd86ff08532caf2ad3a05d1f56669a5d7213a4b9612c46f45b2c4babd4a15258b2c52b0c65adc25da6418a9458971068535cc62a48561abd2317)
(br 176
(k 7 10 0x25d6657bfc274c2b70cb2bcb72ae462bc48ade5651cb303b9ed5f230eeb72ae068b12709395adc28f294ed227781893a741dd6e1dd5e91829293fc57d0c23dff3315e4990e55d1e0ec3061a849baa49d8e842a2c1e566975c8a112ecb0c348ceeaf5288b11630a849d0ee4cca6976983790ecb11618c8729abc45adc23cb729a0e51d3b3bb0d2317)
(br 164
(k 7 9 0x22ea922eb32ac559fe8babc48adc45d5e5b8c312eb32dc8babca74f13b3fd964ecff57881a444b942b95b9272dd872b0b72acd3828ab2de0612254c145490548c0d862c6af2ac52d7354b0c55b4e2e77)
(k 7 11 0x8b9865b86557a440ee9d559662ccc354834e2e619dd5e410871dd865988724c775b89d579640f6b72ad3a1dcba2bcb716ec315e5586b51cf761c1c559473dd8677428ab2dc55abcca2bc3187737adc10e8b9dd0a1dceac348a848195697897166997f87d1264b9e416f4f578ca918294f1de2eb9))))
(br 148
(br 88
(k 6 11 0x932dc4991722e6d59a5c41d264ec8da2ecb4389308b429266d4bb4c5ba9e83a7a1472deba4bc8c95c0d1b458ab20e9598c31ae418c8a2ccf62eaf23e83a3647e2e46d174588f6591b45d5ea9)
(k 7 11 0x14149a2e975984913da09e48b9b43991f4b8da42b4d562955e2373d0c39d95e45d85527107720e819ad4a13b4388b9ac8745b0d520878bcf45864661c155e2366d40c48e0aaf5ba44619a6548ab2dc21e2e0d7493b8b254b0e5e2bc2ddf74916441c8761aa60aa1))
(br 156
(k 7 12 0x12f0af2dd020c3b0abd222a54232caf2dd6305082d85020af82a8491a487b9dd6154c74142a9558a15b90548d5f130a155861add220f740b2c55b4c4f469c7d021a71f58acd2e2c40ee5343899c15133dcb5ae26bcf4c6524f70d320ee33d61a4419516a157830e8e32cc399a2c2447721d86f71eea98ee18681186919eabd5317)
(k 6 9 0x2931b15f131165b9665595e14b3d16e55bdd2f172262dc42a92ab0c35092240abdee5852b2056215e45d96b115f1322e6587758507558cb5cc2ae770761bdd531d))))
(br 92
(br 88
(br 140
(k 6 9 0x97a4c9f0da42adc1b5164cc42c5d669709b2ae2e253330892063e42943174bb4c998da3e86d12e55a162eaf)
(k 7 11 0x1f49ea2c8115e7dc7c25e91a2d6e6995f130854583f84d4bc7d66658a11334f42248a37c7d0a976988f1ac7d0fa4794c9ea260fa5399a2d5f1708527a7daea3e8d8b309e89a9769c7ca132c4ae466992334e7aaf8bca44169e40d233fe662cccb0a6af11f4bb4e2e4ac7d1b42bcd3828b74bdef4f0cb2bc9b82ccc5793717aa86595f4f4cc34e3e6588f1f440a5c4b9568557c5e7b21))
(br 123
(k 7 10 0x12e2bd0227caf27a57aad221346150c5c22e8b5595e2acaf22e9723e83907b0986a224c6d09f2dcab8d8af2ae2f4948895c5d1f0fe34cc25906198c6f42897336a22ac9f1ac9330d234950ca49791765849a856e0eea10ee9f6191730d5614249adc5ba2ecb4b84ad261268599c145853d4b9554f50b230919ec5d5e30c9322e9712e284ee47aada721)
(k 7 12 0x9b27cab13e558cb2cc32d2e55b4e2f61136558b35a89b2ada64f422e2e9356669cbd2e12e4facd9b510c335cd30d34c9864aeab210815a8d34b99b19978910c2509a647d232f12250c1435d222ccd350b3495859cdd079998609a850a1459326504becab5cdca791f35ebb5f489f69222cc39ec865293)))
(br 140
(br 88
(k 7 12 0x4ccfa7dc0c25c3f92f178fb4c549033eabc10e4fcecff8194f27ca94286113ba0916a9498fb19b171f70308b1167db34da932da85448ab13f0315647d3346cd34fa144ed0e5b94f63a4cfab309f3091b1338ba2caf548852d512cb16d22f1f13a66cccc20af22ed399ce45793b5140834e5e9183e99b558bcce42a1)
(br 143
(k 6 9 0xc122f2118e6595e3ed5611ec70f693a1d86a10ca9e8b31c459a0454a865e4ccc390838acc30d52a166a4c1fe2e638ff4bc50c5d2e3ed17669175582cd0e815a8978b57f89eb362eb311743aad8289)
(k 7 12 0xc119620440b2d03a8982b70b72bd02909827d186579212046188723aa29cc7b308de35aa4475867d8931ac87309656ea10b72067d609173ecc31f4153335b9561ad872f0fb05508ab19ab30b735d9aa90d75588540c975990557887549c42ca4e4b91d54832aa60a03bb0ccaa966a852729)))
(br 80
(br 164
(br 123
(k 7 11 0x2dcab30c1f4935b9571b18649cfa49c5b9564c8ab3ed4c24d6efb8dca42acc33bc1422556152ab3784e912ab45844aad321124eaac95a2649addf613b0761c7420c4eaa63b98d5e13a630891f6a6735b8429a689558651dd8717)
(k 7 10 0x49c998ab2ddf60e631adcab156d38b852e2f2b20a93c1d862bec33ec54c6c48953050ca8db342acde4c9862acb749c5b986773ec852729044ace5e12e55982894c866acc778b893a758645c30cd397ca5f71f))
(k 7 11 0x838b254bdc7b857bde2e8f88bbdd53390c3578958d6610c2631656e3fc3bc5e3e45c4cd3a8b1164cd3a31caf22d3342c7442b34578936396e4d84e95f33839f5620d248adc828ab8e9bc5895e55a2c5b956918b72ae3a2bca7adcab829f4474549572f83b0c3bc5def21))
(k 6 9 0x8bacc8baac47ccb8bac45b95645c930918bb2d634116283835d22b72ccc1166659f6b18d865ac4ab0912c596b70853356219b1f60ace2f29)))))
(br 140
(br 88
(br 79
(br 101
(k 7 10 0x28483a0cd316e838754145bca6666f20eab8a1939231bc8334c93a869e4ec83a4e5920e93ca6668b09d5b84ecee4efb2464ccde28df647c3c90b332bd422a4af1531d0892850a0b33b54a95061842a92b52d2c8e8ab3914244b35a717)
(k 7 13 0x8d92650a5c498de29d064b84b97485184b59fe7d29d42cd19a81b049991b0a59dd5d4e4a957276a7498b53fc971fe5299b17246a78f8870b699c5c91a9c2d8c290852a473347cb2cd50b4c4a9570fab525d261f45cbecb513625d67338186105b99ad542b714629e4648da64ec41ccc53c8cd32d89725606cf08b9656a5b88bccd1f16a99add424a894a474f4cc509571725d72af))
(br 142
(br 103
(k 6 10 0x48c8334c1f7234b90669a544b89d34ccd2c952146699b4a9538a925c91a74d34ac7c22c9d7dc0c1f68b549062a56acb)
(k 7 12 0x24cfb9d93b81b1c7d841a946f8bb2c54a56538a18b8977d8a13ee06b720650854a25260b2a7335a62bc53ad454a063c96a10ab34ba244ec59c0caf4ba542bc9d2ca856e20a6f49c93a4c8710e37c5c5a942b765ccc0939dbec4b9431714e2cb4d9a3fd230932cad49da46fb6389dbec2c952b514669c5d971f))
(br 149
(k 7 10 0x254a92467fa2eb910e0b94ba4e5e23e9729e464cc2474b25cdf1f8bb4c2851f0831654293978a707dc7d4e7b1428f8952848f94a4e4629dfec705aa3c285412d526c7919fe48ca114b330834795e21d471f8bb2c0fa759185aa865e29cb92a44b91729d4240df6950f27d84e946615096652172671642e4ce2c8af284cba9ca45799650c5e66b7)
(br 156
(br 65
(k 6 9 0x49cec69889a4d8f2f14e1a6872bc699bd971714145d9629d4119653bed8f2324640ccb2d4a745e7a29d178fbfc2668b34d4e334791fed38fa0628d96cf)
(br 51
(k 7 9 0x4d9f449a06255966f1965b88b264a76389929d5ea125e2862e22d17167335b88fa06b90d295678a757a5c2dcff8688fa66a1123539f50224ccf142b7102cb246af2cad49784ccdcc70cf8fa9e4647c5716aaf23e997f8af0a75c89565ccc2054ecf12e256461474b58d3b7fc7e2ed3)
(k 6 9 0x47c538a766b4c49e4610e811a66f8b88b10eb515f177fb2c539fe12f2328c5392ed38fa0622ea365b3c5a84dad67e19689284f232c67c0c32d9a224f2086895a92f33458952855eb7)))
(k 6 10 0x63bfd4f3b246af02a54f3b6399a9332c4bd17699175791765ccc6387db1e462d42658ea77f89da8ac132e2f1f08a2c8da4a836a9c9514e4aa5c53b363e45d96cf)))))
(br 96
(br 107
(k 7 11 0x1464fcbc4d96651c5cb5a2e16ca145e6627c549bca5142b794a742865216eb31332850e839d85b2bc28ccd2a65219a6f2de66a18ba9c5ad4645c29cc24bce6669533344cb645c399171f72f4dd4ca4c4cee2e4a51f6b728c49d3e51c1606cf)
(br 149
(k 6 8 0x5282a4eaa15b850a5282ade6605931c8750b0e3e9d186578528735ba862e294cd186ff15214295a599b238f8cd0cd1434b5491f2bca14ac8c254a950ade52a7)
(k 7 11 0x45c2658f232662a47d8b8a12bc549331f91a9c48d362749953b3c7f9a62a4cd8b90316e6990361a553a2b25bced2305c99b1717266c8d43331fe254cd91c7c8f833c7e9627ac35488fb4c9da66a166d8d4e33446ae52f0b997d645c8b93363e81c8d9e9f)))
(br 92
(br 107
(k 7 12 0x44c4ad6f1524e89a06cf0ab8f86f4cd1f4993324d9f2f14628c40cf45b8df3353951204cd2a48b67c5c9794666844a7cab29ccf03c9165e932bca938866a3449a6429cfb22caf49aa6620599f59a9329c11653b352f49aa54329)
(br 79
(k 7 10 0x3fd234bc91a5f3930c81905659170cb4bace3e8909730e5e25e760c7231872f0af2dd03058a8cb2bc45aa410599dc52e6120a4155266a865293129509864156a184a166a9c918a92544a99b513081e4954bd443c96a4bdc5024f55127a25c8b94897a8dc4e21868b9e4cd24699a5e42cf)
(k 7 10 0x117132d32cc34dfe5b84cbfcc33fc54265fe16e8191859a065e3fc5a8974c9a72f8fa4c23ea8a053230dfe0b3a06471524248cb740cce0a15e9e8d38fc84a114257a3e2ce7a818ba9c408814c921089d356a8153b3c28e2e22f1f658fb5b82dd03234bc97c7c5199a4aca52647cff1238ac148fc5c66ca54f2b)))
(br 80
(br 138
(br 107
(k 4 5 0x15251adc4ad6f050b7998c72dd272f)
(k 7 11 0x5795f33adc5b95e358fe2dd26166a72d453b0e3eff0c730c33add0222caf5485b95ea790c8c126cd5986722c24d6a55b4d8e0ce69b1d862664999d6f2f049b1e4618f2f48c938ee4392929aabcbd0563a4cafa0a91a9d86484909d454ca44e95e0fa98d7ccf0506b24d6a24d872f5bcac6581e56a54cbd0529d8624c54a9c5a9525d16a4b9ac1f526792bd6e09394a5e4bd417facc9395748ca953b0d9a9f))
(br 143
(k 7 12 0x2762e3ec9f0df2f3fc4f9ae8ec5c931fe0ce895462e94a9d9ab31fe7db1c69a4632cd37f834e96ff0de49c8d4613e43a9c93668c72ccd327426e676985963a4e5eb5094b34a33b8a928d0e2522c8a941cbd8e2bd2715240a1c5790e4bc93a8c878e9644398e834e84ec74638594e9534b13a4e62f212468b84ca54a98e91d94b342729fa97233a84ca54812a49fa72598ea8d4ec3)
(br 148
(k 7 13 0x59b345b83cacd9a9318e0c754a4c548d319ca548d9aa761891a6651a069512a40cc3549d435a665928a978fa13aa961a4c1ccb21ccc313b05548a952546a75bcac6194a1163094ecd19a97b1c9783ca559a31c9f22c9d0e665cfd52c3498a91f69987d14654bec31ca32a6bec34989d2a54f05146599f661a6630d272f5bc7411759b354e152cd25ec749853a8c3b89fa9ea5984b29d1260e6a353aa56ed7)
(k 7 12 0x2d48b92745e561528749e3ac3152338b2a989512a54a26750c2399662e2a4671663a47439cbdaeb7069c5d2309f1be2eb3668cd0999089966c8ca585ceaab1c8ca59099b170b25793a2bc9d54c1586414204598b9ae3ee3a9d236474d74eaa56ea7))))
(br 103
(k 7 9 0x953491f66cfc116a722432946cba08ab2d49d84accd968b0c3ab8b799a76631d1969f2360de899887332c1be668b3892f4091b45c4fd1e4fd26277034cd1665045a4ccb989034cc89cfd1b2664ee068ba0a256ed7)
(br 83
(k 6 10 0x12947d1b3fd26b30d79491d09d2be0a66a0e4647482a0dfec722e40881a4859ca4469f7339d8208d26ba348d93d9fad526b713d4a5f61d51a418834e838a0d5ec3)
(k 7 12 0x16665a2c919feaf27cd712f6b8b748cff658b322ecb1f6c78fa244c9f622465a056a0c31d32c438ea956188b2bc65cac30cf257a0c29b230c238c15969f116d78a86184aa64c36384a9856f2b05999661a833f308658fb4ab0ce31d0639415bcfcc238b5e529323e2de6612ac3266b79584cd6e2ad2161a54ea1237db1c7f9961847f9452ac3418af106c34f8c70cb98addae9d)))))))
(br 96
(br 148
(br 107
(k 6 8 0x46ca592716f4ba4851b166f1712f4f89b678a35b87320c2de5a18ca4add42a38b89f2067bb3c81946b786bec33c6f2dd8b05)
(br 149
(k 6 9 0x31d1722eb714281c8c12aa76194526651c6d6efb0b7628f731c629457dadcc30c54197a578aebecc750a9e47051174ed235391f246bd4a8c329d7223e6f21d8a043c5d4ea548d42d3)
(br 163
(br 134
(k 6 9 0x8926c4d972ab14e7ba84678bd285ee58bec18a53adcc350850a9c28e962c606b77d8b129d569113b18aa952d03558f730c53a967bb1d42296bd4b4679873b40df683)
(k 7 13 0x28455b1428586156c733c2257250a7df71f18a50ca1a9e4194f0de5ba4463a0eda0ee5794e3ed6e91b0b142857b31103549032bca73ed2b3d91c145c8d32ad8a2acd330d4307069a54b98f85196e8fa54b97d8a32ac52ca955a0c20c9ed362841862d7523612423edee66d254317))
(k 5 8 0x9129446d172971f698bd47c86a62777da548291f40df6b914a5b8d341d4ea1))))
(br 144
(br 80
(k 6 13 0xc3186999a4a9086a62a4d2ccd49d325490513e995c896c5e3ea71a60ead38b83796e61ae60a0c354d5646f70a31cd035b95635c872ac63956a5458b92a54e2467fd2c48cab3a94ac70a3a3b5d32c5)
(k 7 10 0x2bd2a2bd72f71034a881a7d72cf24629e1a264266468ba0d8a29ccf0c323f176794e9f5caac57857bdc61a06cf5c84c8ab29c995ccb454abc0f65b956b9458d731cab4cc0d8b05031532a709953ae45c9a6761a43fd2a1dd8a99122b98f8b921a5c9a44354e29c48d4655a658a33c30d22a75c9de964ecb133c8bc7d9ad3))
(k 7 12 0xfb34c7bcecbd0a0addeea10fba398a1f6bd67c4c699864dd4b5a95951df71f23e46d1f5a91f69bfc998bd2be8e1434716a578892a543335b8812dc26ca71aeb744af59f051ee16e892649e2859a236142cd99a7a8fa9c57a3ef74f858cccf726c2a67657cf51312a5495e5ec14549724cc7eaa47c44af41729596942578b109b6796e895ec14679624f54b334b19d8c533e5b0da38314b1a39ef0547e5723)))
(br 92
(br 144
(br 105
(k 7 11 0x47d054bc9ba269ec8c4c9474999e14c9b58bfc26e3e264c53b8c52c5961948d16279578c31024c9fca7102c52c54317066c148ac8d2f4ec2848d18479948a3a76a7829652620e9329d872b1074365224ccb2bc97588a330caf13297628416722652e932ac414eec37b8931dd9e2ac4691696a4c9493267957230c33b8a3a772b41d2705538cf29c1ed464bb1462962cb18aa10b14babe2e91)
(br 130
(br 107
(k 6 13 0x14945424d16c5206cf15637926f713b51c9949cac9582847d1be8e97a4e2a0995092e37a4cb76293b7b99f4f27628e9da4e56a72926798b17)
(br 79
(k 6 9 0x28699994c2cf12e30bdc83a9e6194e4cd031272ba4ca4408579351a1dc3f927073e853d0c9587f9fe674915f3132c5450a066595e4da0eb1)
(br 72
(k 7 11 0xb13141fe2a62962ff18a7b0faaa98a93083d1e2a589ee2c62eab1425547d49899d2531267555395558949207552843ea5c509bd8ab72922cb553152622e06cf19e554617ba521634ae927d8a849adc24caaa10b73b926509bd8ac3)
(k 7 10 0xb124c3798a53b0c539ee28d621e4a162adc4996e5994e678629eecb1e4628c37ba85464cc91bdd2e2644996e7fccc4696262c5c91a9d5e24c53926af18a0fab13169e098b16be979994eb707962b0e5667))))
(br 145
(br 79
(k 6 11 0x4dc352b94a4c57bdc3fa9c819963b8cd4db3c2aa651f5262c55e25293658cb67a5c8a8f74ca5258a8444c57cf5ee26d624b5036794eab)
(k 7 11 0xa714eaf1ee57a5c58a528aa844b88b162995788d16262d3d6e28450abd4e4545bb14a761cac6196e24cf75789330c8b26497a6d9e4f449ca51553853cac2bccb8b90367d552e14fa8aba45449c0ec3472072b5084994e29ccb6114e9b25a498c3818b11631757cf55691))
(k 7 11 0x2dc9d932ff03de67472cc4ce8e81b5d2624ca3ad7335bca459922146c56bc5c4ca2e4bc67c5daeab0a7122c57f94735e52244428c328e96a707b6bb162e0cf29e2ed7107618a733e2e91558678cf4c94e8ba44998b745dee45d9e9f13340d9e97b5d2f2d))))
(br 148
(br 107
(k 7 11 0x45457c5c3352f126f78a8c58ba8412f33cde9aa5e3625c4995691868912862f2d13e5b8245130d4a91b978ab1374ad27151561228949c35ee27cab206b70f21e61a9312624d6ea151bec98851d1cb725e28e7995a4d422ac5e9bca39039ba5e2bb4795a4c81add2305)
(br 79
(k 7 10 0x8ba443890d2651748a5c0a783adcc37ba842a4cd98879334f74891f11f8bcad2e47c224b151d1d562c430e868fbdc2bd622bdef2b50c8c4ad26267312868e0b72b5b93d19657cc4539ee24cb157cae4705142488519ee91a4a6228c91c14558fef7b091f2ad0343452482d86063dd5251d1d121ee9312681adca94d84b95228d7a28b15079a4c6d2681ade56fb)
(br 72
(br 163
(k 7 10 0x29c7919e5b94ecd3dc9191796aac5387bc547bc5d9e1492f4f31511a3cc356efb08b3362ed30c32dc3faadee0a337add8a4dccd4bc3ee2a4de1af74994ea11562ac7da4d03678a315e5497b331f7035b9814f44cedb3105bb16ba5754e1645756ebd7dd864705)
(k 7 12 0x3ed2316e91cb48fa843dd16829148a8c38f8c334cfb8696c2be2e45d5618cd3678509ec6f34c20a7f3dabc65936cf0af2f9163dd42ab91845abd1f1ee57c550d4987dc544b59f1707da8d8a589270d5bcdc69986414d34991714ec30f61170549abc508c382a544bc0e46207232662d94f91c140f27bd262a28c938d95181bed6f2b))
(k 7 10 0x6526e126b38fa1a9716d8fa1ad327a8f817a9726e2e796992382ac44996e17b150af2dd8a2bcff179ba3e2967b1bcc324cb786a8430cb782858addf612653b0caf2363dd5257add421bc53b0c82885186625887729d429369917186524bd5bc1440c9309524d42a35bbec8b8a1618b112ea15b850ac4a757c8c588b15088b3798620a7110530cc4828f2b11474be2aa149b4ccf2b))))
(br 130
(br 138
(k 7 11 0x5b9ff330afa3c4d2f15e2ac7ba4c51a2699adc5196e49956afa38ab126cf1f699a5eb720ec3b1a44af83fc1cf7266afa98bd979492f499b2c89a66afa3a7c55d2619d6e30c5798693a98d316aaf27c2dade8e30e5f2b1131f653caebe146f7102216928b10aafa38932f65ed7)
(k 7 10 0x1966988557ac4c519e4b54e32cb129cae628a757cf44493633ca712ab72bd2226c65a24b14fccc48a564ce764ac4f92295a565af7048a256e1569325ab79e8d32f4af58837adc9135d8a1ae339a6891a6bd1225acb59f13))
(k 7 12 0xcf3dd134551f30c5b986a10c37b88f9271544d9eb5049946b730dee26d9e47c669ae5bb3e26fb08da2a939584bc6d22d314e67a3e3148f9478acdd4223ea35a82c66f152369169bfc5898a1ac952c4cd679ee19e99adc5899aa73dec633c9d95ef74f866a9c62846cf4992ad4e9119e588c52c5234786857ac4c533c3ee5af71ee2253d53c7e2723))))
(br 88
(br 148
(br 80
(k 7 11 0x22f390b25ea245296e8189722d2669853b4e8f071a6578a329c49b1cafa38af31c51a9e4628c16546fb29d6f2b032d3629e0e6f05e9860e932de3a17b2317b1517a69c1e8e0c27d9a7471f6b748e57311a62ac9f22e5599a6f0fa66a4c1e4af3e9f6b79c82de6e91abc44b1c63b368f0d)
(br 130
(k 7 10 0x69b2c3ee0634d9629d5e9517a6584fd2a44c752617a8919e20e8569a5451926698892a49537b2e8e2544cd966f5b8892a4952bcbd16d999f6cb0b4d3e8b2b91cc48e834e5e41c899dc752619687206cf0ea41912ab1160f32b63883578959131569a4e8e2243e9e4cb2bc1132b4f5167dc0d6e4dd3d103b68c720665a2c29e7aaf418af15e58606b748d1c4b88f22c93638348f6af5387d2bc915bcae46c5)
(br 105
(k 6 8 0xcba0cac8f91765cf49d95e65a541e536136449e6730d09324483838a4e569928e89a088b94c86a2483c744f4a644a0f4709da1e8e918fb49cacf2c5)
(k 7 11 0x11795a550d15e224f22be56c5095434c5a38c58e8bd28ec58b91729cc74c50d079418799cb16461265797b3124626e8f0d11241e3a1179ea0eafa3b1682ab03c906cb8ba36112cb1971b9893f22c65bdc4d84192253659e61a46d2b0b795c749d91d2457a2a44396e9165d0440e7218e832451d29819681add234747512206b7959e58afb))))
(br 80
(k 6 8 0x23b4145c4de2f5509348da63fd2324d8e4d8931a74702599b5569bfe0e991265b8c72de5e7f8f79192345c51adc2651769b353739)
(k 7 10 0x27665b4c9d85965c1457a066399e23e81b3d565a53d1178f997556982a4decb82a54aa86596682155539965319667a6e470d2562992622c798183c94d5e2473d23b075581e96441d26990918b93b49828e2f39578ff45d96796996115e65cc4698b78183e9e4a95787d126792a5972b15e65c1e0ac5)))
(br 80
(k 7 12 0xc706b8d7aaa7666555eeb7115156f76386bccc1cca382a46f75b9bc4989d3dc9365a2c06f41c8c91a4d8e2743992651bdc34c8d6ea70af2569d4a4a4c540de9120e9e5554983bde0a4ac2bd4e7b9de46c30a72568330e0a1d64614e28ed628e8e8714eff11653a4c8b907a0aac2bc932ad16378af53c8c8383ba0e933fc839be0a1eea39de46c38e89306f3a83aa9c498ea7791b0d22c5)
(br 98
(k 7 10 0x40c4767681b3c8e91d52922cb1033d926af038995078e91d2e67b995074c8a58b8650ee751173287bb0d173ba0e46082932bc5548bd263a774f507a0aac209061dd3b2bc3b8cb2bcc395a0e6230d3b29293187031860e240a2cdecb25620cc33b85d156651872b25abe3a24d0309340cdec32bd2305)
(k 6 9 0x11730c7b8c316e61abccb40e7b230834ea52678c32bccb7bc144c8cfa09861224fb2c4d92965a4ccf27657a9e470d))))))))
(br 130
(br 100
(br 98
(br 144
(br 78
(k 7 10 0x24ab71ae5ba4c54849533a59f56ecb152af0ad6598640ca155848d8456c0c2c86b23ec2cb0f6a15b8570c62bc944090e2bd855e6107b24c1b47d49ab59611e4ad0ead619032855727126568932b5961ec87a4a5264651d273de7651e2ed3558a3a172513b51da71757822e4661085d0e4a7312292c0d6e77)
(k 7 13 0x29249aac24ca4a2eab2dc45c9ab18e8ab04db0accb996a5c3e962af15e1f52ead25a32da6558af25d621264b9f55a6d08b15d3ea4ca15b87f40c6ba0635c418ef03ae9b4a494918648d4f3d8c74b292b1ae9f55e912922cccb2bd170ee49b0e9a1ee8bd24579872b41caea2e12a5d619de3a24aaf10ec34755aa9))
(k 7 10 0x40caf0b7489072263aa124e1973d1dd6e21e4f6474b57cc4509622741866f3b861a860f1da892515e438eec322eb11661dd8643c47c5d966f98aa46995e5085851661adc41c6d61abd222bc2546d5593d1dc9ea5d6e9d98cb42ccaf4082ba7d49942b70328ef1d1e858d74fa29258ac35d36abd220cb8b9862c6ba6d0de4c4ee9ec74408c350ab55339))
(br 123
(br 152
(br 101
(k 5 8 0xaf2c4588b745cc357a1424f215893d3ed6e9d0fa1071747ad48e8da27542a9)
(k 7 11 0x11f235aaac2728524da624d8e126c710a27526c3548fb23a4e62f5712136921428774ecec9daa68b9872d558c304b999f63ed868510a1b552935ba542be422acaf9693d06f30cba2acc34acb5224f426cb56a34c4ccfb49add9ab912922490a1494aa63a16f1730c4cd172684d61a165a16f3345cfb1f693b0d3a1f654b1c4eb0d9aa1))
(br 144
(k 7 11 0x8b986a9274ee0651755222e99ac50b1d0b74be5630e0e30e4e2bcee9daaa842a4b2186a950861aa430d8e6157849d3a54965960b7a192669d3d1730ec21d4b112e589b49d18ea9a4ab4061a149b61968d30ab24d6285244286af2664bd350b553e95ab9)
(k 7 9 0x2ac49885559529529296844a44a98e858b1cc366a84284b14285595f3d4882469358add9ab922e618a1548b731c61a843ed26b166ab425a913052a2ba7d1531d0459266561b344893a065a8c7552152c730d9b495089109548cb4126b15bb357329)))
(br 133
(br 87
(k 7 12 0x23a4f566a92ba968a90b354c763271059936b5276a22a258ad41ae81a8a763212212f512053a5aa6e6209b4ec9519909f449529107494c321ae890a7285116b18e89945c839d65a092c0ea21deba909f41dd566130d3aa104cc558c659c5c8b42ce42467249ad67a0ea2ec5cb596ae41eea25456a2ae3dd455209340ad4476a250aa6721b4a9126611522653a4cd25309ee42ad)
(br 97
(k 7 11 0x18e912749e98e4c4eea9131498934eadc2dd524c92a3349e99a96a06c14487149acc4b522b90cd11e61a8a42ad12d839824e89d13a935b8cd0cd49dfc27f218388b24e3261638484fa9115aa913f4dd2f49b34eea1)
(br 91
(br 73
(k 6 10 0x478b2ad13aa10cd2b5522053a4881dd3aa119aad30c94489314959a04dd252339484f20c7a8a43252ae4bd3d3a7d03eac5661627d4a8cd569214b448666cd5ca2c9895ab5)
(k 7 12 0x13a952e4ad12a488a9458cd4d9121ec96c8c4c65b132ae48902734e9dc26c9eace324e460c648ba66a4cc5120ab89967172628ea2c4e9f52a4f499cb4cd5ca14485722e6920c14a93a7b15a3e9728b0854bacc9b136b58c8ad16a668cd60a242427d3ba764b0312d225225489b0e630c1d822067d242516321bd563d9853aa1))
(br 99
(k 7 11 0x2cca4a84255525081f672935992156a6424d2a10a8b24d6227a9516249c65660a949a6c90a9298c1c8e9574e89322d9b195084bc0ca156ccc4986693b0319a4ea4d3613a93508274fa9b1213c9224ea542a91660a5a4ea855628466a4d662da3acb490a743d87b4eb355b250525373115740d3a49c64fa5455ab5)
(k 7 10 0x10345c40d214e840ce52166ab41de929691981ad49689390845cf450c8444cb5222a298a24b15a92f12a9107790aba4852d929eca7a4a8cd5d3aab182224b1428b549883c74ad14741d273d09596942c105c9bd4249b34fe4c49b24a428379fc8b50897a2c56c9526cd2064293240d2a33542c16b8b108b66a845cc842c4a148526486061c4a19693d2eb3)))))
(br 88
(br 153
(br 140
(k 6 11 0x1842dccb4aaa493a061972740c865a89508bb2e3a6554d444d95a2d42bd1ea91fce40fb274ec84c112e378429426543926214c14f8ad246a163854a42a4aae9328aa8c0d6e214aba4da6cd)
(br 152
(k 7 11 0x30445d4249a76cd0cd5c8891833b598a92d49d1125cb352627542b70934a883a7491b3542c712e27d3b2e427d9a9dacd0a15266a6cb949b4c2d6725089ca15215cabc4a9214288ea3d6a54921214a907d2ac9d3acb)
(k 7 10 0xb92b434e5e0fb5d334ad9185cd74cd2b62f491825685ab2d1215e855ccf43354216e69b35732919615e7d1962bccb30a741266120e6f22d8ecd508853357208b63b341b49d3e8b7116c734d9aad093428af4895a22c42adcd366ae69321)))
(br 148
(k 6 10 0x1726ba4c50926c70b331d421e526cd0a14996e232936b9969d27290abc4e84dd147d9e82dd26b92859a12b3e93a66a8416f2b579032ccd366ae53daea2c4a9422a2955498247672fb)
(br 158
(k 7 11 0x1233ed17304918d32bccb8bd14b50cb2b4939f53a32c891f56a1642cad4598932caa4c11275a91315ed38bd5e8b192a68ba2622cd74187d9171d1f4b96987d22e45ae6920fa8b12269becb54989323a224fa9f12aa90fab5658b909189122c9f8b9150a5a9f55f39)
(k 7 10 0x9389a2e91b351d036c75237da2ead0a16695a8b95d16e50b34ad91845b34ad8ed24127aa9f493a745998ecd509550fa5255566a2ca4c5d5a2155d554ad07d599a634c81add16cd5cc842428524465ad4fa3ec4a87d658c732d43274e869aa7392d42a4aa459a6fb8e86389f59a8435cb77da4d9b31))))
(br 148
(br 78
(k 7 10 0x48491242d705932e6248a42b72a290abc245ae0e67740ccb5ba2421c9363996305316192124556103929dc488c360cf432e6681bed6e950494c29363887579490fb4f1528192340ebb251223dbed5612340eba7d107466662675d9298423b03a8a8aaebed6e152af12647b1c87256839458c984639515156efb043c1eaa8cc9d86a1)
(k 6 10 0x5c9432d1732107d5796e1f5ae09b5b9f5422427d5ca440b326ce319328b71514e4eec3509254c5212852a254daa91660ee6531c19ccab3508d3123495746b96669c8572cd))
(br 140
(k 6 11 0x4c42b47dadcaf1f6cb15a57b4d021f63e88f2e8b731d9aad30d4430cd30d2cb568ad30c844398e3348731c24e7b43aa586579453ed6ea10b74a81ed0ec32dd42c1)
(k 7 11 0x5bb2c619965ba546195e4ad0726d6ea4883a564dade4a08761c964ea10c32dcc718663c9d422850332cb233413ecd2c98424da620659285861647d65c9e4a1f463b3692ad039a4d6e57840d452111eb52dd96196b744855e7a83b0ccb0969231bcc360a167a7dadd2a30caf2dd4331)))))))
(br 96
(br 140
(br 107
(k 6 8 0x20657a050d15ea710386ca4102a72655e13b21509392424096f3b16f3781c2c28427ab940a469f14266a8e06cf)
(br 149
(k 6 8 0x30e8a9d16ecd22e0abd65429d6188195950a756f33061484a94685949c618b2a94e83d946a955d9a13aa12e450b3606cf)
(k 7 10 0x12340c59cccb1037c5c2eb0e6630ccd05d6199aa10a93dabe46a710333542cf12a16eb340c4aabd6249c2568a2deae66a141752966a854e33491c0d9e9f15e206762e56e55ca1668c32dcaf9e8af2dc5b95e81cf4cd588b32dc2e51e86d5c5cc0c29e6211a55d07454a88f2cd72af1232dd1a2de1a1064ca9d9aa185855d3eb911a30d030bb3320e1a0de20eae8966a859f39)))
(br 148
(br 91
(br 80
(k 7 9 0x2a4379867d8a92cc92a7e675d19e1dd075384abeca762cb4489ae29cc3908959ec519dc494a9529d09f9986793b2537899c95f62254ebd0a3a450f6299e27c917d887a25860b942912670aa5ca7c2ea454f0d)
(br 92
(k 6 10 0x8540d5d30ca90cf54aba40caf99a3429cc590840cf27d8dec533d2b2d24240d52cd122174de3ec4aa2cf2206c533c4fccd1a3dccf0619670f37a9d0b0d)
(br 98
(k 6 8 0x9109191946399dc4a87945abc274894ccde2aca32246ba55f64584e9466f08951bec57879b089d44a2d2303)
(k 7 10 0x10348d74a913648af435d9e1f665588215227153c34388799282ba0e579c68a29cfb1ae9b1f653acc5393ac32088697a428b0a74cf819bc794885797b4b2a437a1662950de1f661966175533d06f2ad221e46f4f859a9cc387c350a30cfb2a44e859d74da2cd9b2504dcded76686f48c36062ac612620ce9b869666f09b2cd3e26cab48bec48c732ccde55a9c26df653b5d7a89))))
(br 145
(br 107
(k 6 9 0x1851aaf15e1ec831bd3ebd0bd285361427b5790328432abc7751892bdc9d4fa64285361eea1af53e40c4ea849f51bec27aa196e5a578950de41a257a274cd0993d88941af542a7)
(br 99
(k 6 9 0x17b251222a64aa7083246aa1bcce29cf62bc910af9ece467cad1e9514e1dc83558489ecab14e8357b146791e26d22a38bd9c8cf23e56a1)
(k 7 11 0x2f433a6c28e7762aac494b13dd2a9f12551850d1c50a455649493a2c2f5eefb4fb3c4fa722853a28cb92563b87720d9ea19b84fae450d3ea17bb0c5c9424d9622562c68e8b6281ad3161a54b9285eeaf0a950a5a4b44fa861a1ec50a8d7a50d2b27c2461aab21b2d2bc4a91255af427d9e1130f19a5ecad86a1229272f436ce45ecac968835eb3df6a7)))
(br 163
(br 103
(k 6 9 0x13e8b95c0c4e8a966855bee0629c9cc943ec5392cf629d06a15ec4c938a720c284a7419369f99939272bd898ab0b9458b97da7e070d)
(k 7 11 0x5198e598435065088362abc928c522532b316643d0d419a6a79da1c459f620c41d66a1112d3538b934cd70836b8fb59ac45090628483a156655da6a725886c0c5eb4c5090720f0f5e90d81accde9f04c46959ac4a78685ecc4988bd9288327e1ab34487da4a9d20ea75089688586a9d7252cb11bc40eba9ea5a7510363a0d8aab))
(br 172
(k 7 13 0x27c55862abcc735e162846bc2d9e8b13b4f8c510743a86162f489906a1678892e431d06a155a9c2859efb0b343c369525ea0cd3538a7050accd353ced3e314968da5ea9d560a190a1ea76185094ebd6782859b254f498a7a599870f1662655e53b5e164b21e43d5619a5cc8429cb35e84e97a66a9c66bdd430f6192b4b495c0d9e3153d24a13a66b0e1e6ba849b98e6bc0e166f)
(k 7 11 0x458d353a1c18aaf31cd7458bd10ea153c2c31d8a7d90f53aac53845a8444d42a741850a2ca748820d42a76bb3c878ab868449eec31aecf1ae87a746b99e43d86cd1864890687c354220c2464f3935c28441c8986a62a761c3d7a30c4f6ae93b3c86a7ac735e066f)))))
(br 156
(br 98
(br 150
(k 7 11 0xcf42c09aa78b91755917678ab2cca7859bc578cf42d4e8108309ad3538d333d4645d5e0d2870a7859bd661a53143486ae5574703db5c8bb3d462e556495175786d1314ca548153c8c53d2a44a6214f3b488810a32ce2e7da543b8b226c3572b7)
(k 7 10 0xa91a6b308324e6586a9c434962ea46ab14e5b88d435567705596e63d751a2ac51906cf0489ee26518e6b786a840ce6b8939be4acf518c75982648d63d1c448eecf55851943592667dae4494fb51a456f03054cc69a2567a0cb0b1071707943891284f61428355d1c4092545cf2b7868690d31716e4090b48cd23c98e8b12b349851aaf))
(br 92
(k 7 12 0x2dd0a50b344d93b44c342048bace5a57cf445d8608b2d459c5e7a7557891045abe7a755b92d3349695f3d4354e2cc4cabc2ccdea76bc2c30c26e66b78b8c32dc86aae763350d5083ac84435471711a45ca79ec8d5ef7131267550b247cf62e49e1a14e4fa053d2544fc365a2344acb4cd43542116b72420f7478693d91a7c869239eaae06cf)
(br 80
(br 103
(k 6 9 0x2268b92b2d09acd2be26e660df170d32341af44683b93723107175e84d66d5446834a0d7a106690aa8966c940d283a882e964851866f2069f2d64cd170b713a3a0d130d)
(k 7 12 0x4ac89a266292af45552561b34378693355716f3b44c346689953cca334bd4d9121329503ad74ca4d9128d2f46189b6b94ecd9286f29c610ce61833ccd6e8986c2c267234957a26c1ee46a712748c2a8cb2553912c3668309125d0612e689619bc44ade1af7))
(br 68
(br 134
(k 7 12 0x1335bc5c67c9cafaa6a396e54d47083539a45186f20d4ecd678b32aca714e8116747186b785cb441883999473fd17588b727c37906a70de41a6d9e51c5999c5994ed72de162ac34cce6ba6c4c92dafa6641a9cd21a69f2acc32dd222cc5b9272d71737a6c41a9d9abd0205a641a9e66106a72acb77b833906b32acb785cec6792303)
(br 158
(k 6 9 0xb11bcb716e539745b96628c429029b2559e48d0b44c5652a409354f2d09135d9e30cb72ccd785c0c998b39389b13ed70de4196b6190b44daea716b8b86785acc89adcaebd)
(k 7 10 0x16e27cb329e76cd1478b9024a8c328ea9c5e172d2468988ba6da644d175981be2eb30de41a4689a9e6614f1314e1bd3629d0717678c32ac438ceb30b559b5c8ba260f75f91a9c5aa66b785af442e062170346826a0c489b45b94e59c2e5a05b20d4f3b668cf2dc5b89f20d9e9b061907433499a28ea7c2d3398a9c1a4cd85acd7b25)))
(br 74
(k 7 9 0xb33d11a1049b969032be7b0b0a9818795eb3c20c859e55e1ee5894e595ed1427abd7b85bcf42dcc39eaf59e538bd58a44588b1868b12de7a29c7b94e43562859d853c2ccf9684dbdc83578a7106cf2c57b31)
(k 7 11 0x28ca919c48a6cd71462bd36f709104da0662a916b55d3b4b66299a88690d2812467aa709990881a6c34a9cb39389da6662b10cf2c53e3dccf51849d175ebdc1bd7a1165bcf50acf0409221bd9b175eac53626442a6c1de626117ab128e5b97a96cf54e59))))))
(br 144
(br 92
(k 7 9 0x4d25a669d430d2243d4e264a76b866c1ceb0b11a5946194f3b86bdc5391626e6609b2b618539ae4f9347596832a7cab30e06cf0a140c81abd1a0e681adc5596f0f35e1a23c2aca3378b32ad3223c409354f4b29e4cc0e5ac5)
(br 98
(k 5 9 0xaf40d2d14640caf86a44699562566bcc451a465a20cd7508ab81a64a683ba0d3a0ef3b2be62a9)
(k 7 11 0x29c53a7411f034eaa440c3aabe16679222bc85cb662950ba256c36684ccb453b34ac84c9d51a29d9b25858757b92d40ccd19aa967895ccc25687c9d8707256878c31bd062b32b43c37a0e4a3dc40e56cfaaaa53aa11226b8a104d4ccedee43cd7244cd0d2669345090f9daa54e679313341a4913295e244cd81a65630d)))
(br 84
(k 7 11 0x13aa105391abd3f15f132268b845d5e63cccf7918b329c85d442c55f1725e1ed5f2317a4355f13a3a0c2dcaf99957a291e5164633d5789cac5097248d3612367a84b9aa8852851e2c42856f3333e269f10a698de2bcb729d3d17a89858a12bdee6293b2f445ca741abd630f)
(br 92
(k 7 11 0x14e256762ad5f3d15e5152a8d1ae8785ba474b2155e21493d9437b149da26eb0d14e9d8a72cacf50b345ba7a1a67113eb30d38bccd0227c2bf0f35d0a2ecf61a14e812543a96e61a449e91266c3c5b94ed78582ad6e85256750914d93e814344f9429567837c9ca3a566bd2d8b2d)
(br 76
(k 7 14 0x13ed32cd12bd066a6cc709f5eaccaf58826d1741e5a868831bc66b4d122f4cd50d1c3a99a4b5432b53ccc2f4c72bc096b383cb68e25a9525a6697a89878af2cc9182ca0cb34486f113234dcb5af0b28e19a86a9c959d95e33542f70c735e1a35c599574b14e5590f599bc2050da594793b1e5ac5)
(br 68
(br 94
(k 7 11 0x2cc59a7c9593eb70b79591348dae878b30dec38390f44d2341841d1d2b99a9c4d86f4f893d1d0f5985393e59d1daeb121e6185ad0a66c3d4e43d6e2dc5bad452d06a76bc2c5b8832445ae46d74d889dbc2d8cf2b1133992341b5d4e44d590ceacc8d3ecf)
(k 7 11 0x10d6791334d3e55d1c66a1ab727a668b733e1b6942d5c1ae5b90d53c8e964345bda50a1a641a9ca166cec2dcffb88c32de6630cd72e2b78590b28e6bc8c91c4c89a1759a5855b1462b3e4e29d0b28e37b3cb70d7858d727d9f0d2059b2d))
(k 4 6 0xc5284bd0da5ed4412767af54244d2349d8b2d)))))))))
(br 92
(br 144
(br 102
(br 105
(k 6 9 0x3fd32cb12e26596b1246a71311f48f8a847aaa9994897999332c32b1633b09b54c8d4e930a72b65a26cad08f95a9d26cf)
(br 103
(k 6 8 0xde9309337891a4d4f3f09b379234cd4353cb44ad260f647a86664bd6150d33968a18189709b3a9bca187b2066750996928b)
(k 7 11 0x45accb72c237b5c1bc9f5989f2659625cb735c674988bb5c7f8d737b2c2ccd7266c22ccd737a4d1715083a2c99a4d6e25daf0b13e3384ca4dae45cb732cd7166659262ce8e673792e35c5b9be7e1d41f53e27cdecb2dd16b112e126d750893126a114924d666f9f83aacc6bc2c83ca65aa7)))
(br 86
(k 7 10 0xc342ccf2065785399ed3549d424da61e52d1165192eaf8596515f454b5ee266d340c4bb2d2d679848199648ac44b9a6579032bd2222cc33c83cabc2a5a6506062666157a3c3cb5e3225c8f1569107b204752c516618ff1a4b13e9e69315)
(br 134
(br 131
(k 6 12 0x49d24b729c42c93469523c956af08f24d8624c15e8b26e663987949adcaba3a4450dee998a9a3a7c2449fca4f75b8732cc32cafb1a4e8e3dd870f)
(br 77
(k 5 10 0x99853aa6d619e53aa4d3216af40e72751529f1ee1feb7998b78589334ed691)
(br 140
(k 4 7 0x9f18669a06918699d49f99b3c539af0b)
(br 59
(k 7 12 0x19e8b30c3e8c32a8af468f230ca76990c57a1629cc362d2c48862c3d966f12337a1622c99085ce522c3628d327cab42c4f922c37bdcc48d4e1bcab2a48b11a55abc1d56e9135e1634cab42c3786f48b0dee0f722cd33aaa44592e856788b07b559a6a3a1ea907b579a6272a12358630d6e10b9cb0cb737a458b4f)
(k 7 11 0x2bc9f0d73dc9357a64548b748b0c2acb342861a45421ae5999c7b499bc4990a1bc7919e5b94ea9156af34cea2bc4295ea70794995ec512624cb757bde1e19e971bc796b855a144edae2c56e1564baded693126a396e91abd2253)))))
(br 150
(k 7 11 0x42cf70c2af19e43cd7948c2970a12ad5e16ef733e562870b09a156499864db0bde1e1561952b49bdc91b3dae851ee19e7bd84c23a89ba9f0f29ed70ca6bd26529108da59460df0f35d2e30c6ba4ca72dcb0a3522c5)
(k 7 12 0x9f57849d2437926c513e28e2bdaf4f1650f49ac4f214f0b1aef712b6b8d78cc548792b25749217196bac50a1262928b539622c4d75784ad26d729e24cb795d55ee850af949622bd8a11eb5c5429d1641d5f291a61a67737b145b94f559a6b1a4a46ba7d19623315578339192167bd54eaaf42819ec329e7e579d51554857ca429c22c633abdd5f5515ea92522dca734caf6292920613d5ec5aaa46ba8d)))))
(br 140
(br 102
(k 7 11 0xb334c4996e2dcb34f8a4a8448d42a76bca4959ae24c53a7cd7508ad26250a7d53151af0b0714cc95a668ad25262a48b0e29327e062729312949b5c4a4f224d2345a7d42cf25299849997339c89b9230d73ecf2b795c542ccb74f8936bca425c795693f33a48790d3998b785ce61ab1)
(br 138
(k 6 9 0x50aa43ea0458867ad48d4099c40830a04fb2b102284b115e813e8af142a946a7c127374ac13eaf58c8cfa2bc5a9f457a3502d7057b4c7d9e4679a657ad50218493bed52ad)
(k 7 10 0x2046995e458ff48d4e34c48e6eaf8bac420424cc369c354f331022dc8b94eaf8688b0a74087d43562af6bc2c15e69ccc4090d50c2c86886cfd42cf9c8a7065a3516cf4f8fb0d32be660b7819967934d9f4156aa44f9ae15e59a067215a9327e6655c57a9cad0a740b5e160813e840d969b2b2b4baa7e45b5c3090d5087d0d337c345393e49ab53d40ce59eb5)))
(br 148
(br 102
(br 91
(k 6 9 0x891e4458dea91464f952611962f4c33109b49893538bd33c3ea4e6e04ba4e1a5ed3d3385a4422d2e2268ad243e93945c34f2b1)
(br 103
(k 6 8 0x1ae6f117230de1bc67116d750a4c28f131425eccc8b48a6c7b89348cfa24d2345a7c34e1a958934b4d3898a125686a925b91a16a7)
(k 7 12 0x1bd63230ea9589987a4c37a461bcaec8d620f24549a7c1139c99c53c3d262240cf47a0a0e791f41fccea74facc858459322ed1d234f85ea16a722691a7c85accde29215d32a848d539336112210f44ea6bd2275d525426f0fe48c44bdcde3e94943415d7a86a934f3cac526d709b25cb129e460c32b21f3127287c3526d3)))
(br 84
(k 7 11 0x10f1ee5789369a9ca38cb2bd6e988af19e0fe65579873715f0b4892b45489a9e48d0f9b93795a0f5d50a3483947488af3dd3e15ea73dc2146f34caf48a4cb586f8389dab70749d061e0b79d8b72acd349a0629d5e910a726e85b0cee24d36a19cc346199e5396e2dcd330c508a17b89357a9e1e24cb70c349a840de933896e2dcab30c7f50bdcaf4f8d316e699bcfb14287b0d22bd)
(br 72
(br 150
(k 7 11 0x4dc6bcf435e4641cc514e5d5bd849e8d71af2319e62adec22da9ea4c41eda29e7a2358ab7b896448e8e1d5ae19e24dae6f13ea72ed247d98630e6e30e16951f63edae9d8cf246c350a1e2666f136fb5baf455a1641c9b9bd86206aba3a4626d3742c699566b9375721ea3c1d26272819268b1124dbec51942c3071279332ea9d6f0d)
(br 138
(k 6 10 0x3dc3da2c55abc2dade8e6bd246196e14258d251624cb757d741ae5b9876102ae6e9340ec28b26eafaea346b95e0ee9326c55926d70ee33b0c3e986f750a1e3143c95e7b9f56ebd)
(k 7 11 0x22cd32bc89a6f6116e186539a6c5498c3818b748c8b12b0b57cf424ccf3deaa09b6990f5796f554f4b6186a12dc61c3e6e53d3330caaa66b785af440d8685a8e14eab42cba2843dd86bd378d3136af042d6d124d96c459861ac5326d5f370de6b89b57c2d2640c499867da07370a11bd86998afa7c2d6f0d)))
(k 7 12 0x28e1164b8e30d5bd04a492a4ba841270d17a2dc83a4e1a712861e095a4e1ebd087aae9f0d07726e1aa105b9232dd1653abe7a25caf29c59c3d7a1a6ab33d4724c44ade1ab19ca14162790f26bcb6920a1468fb0f186ba1ee4b95e699845883e98a97509e57b15))))
(br 138
(br 94
(k 7 11 0x24c9b1329f2a45ba8cb593e6ba5c499466b89328d6e9103ea8c409123eacd9a28d3330d22184a31661fd4649b342dcc661a46c6670c2215466685196ec516f1348cb4319662147d49887a9c934689145d56af0b30df638b8cf24e562acc324e1ed3)
(br 102
(k 6 10 0x33cb7029a6d9e5ba04679a66b83789f26d02cf226b7a49dc3787f4f88bd25ae4b499a2c9b67a8435cd35893623d575493328e6bc4c35d632ba4a4c2dc5b96b37c5e9223d52cb)
(k 7 12 0x34c699ae8557a0423d6b48a8e8785ba44814489f43c6195e918388118c8f958af32e7a7d02459e6bd5c5a92224eae246daaf40822c659bcc3b1cf5528d07f926a12c87a09b474292215e6714e8bc3c9f10f5395e4fad49108d1955e69823eae9b678f4af8ffa9a2e34e8e33e5651d178785bc3c9f30935032d)))
(br 102
(br 103
(k 7 11 0x25c9310a4b926d70a724cb14891345d3e2f5ae651a61266f34e26770a714e679c8a92f522116a76b93e8929254a722468b4f897c8c1dda7131ee9687708abd69c5d229b12e6994b25a5b34e26524204751f68b654b6472b)
(k 7 10 0xd72dc6b88b4fa8433a7e2dccb459bc4994ed31965b84ba45a627c4ac9196adcd353ccc14e4da466f21e936984d9bc9365899c5c26d0a0eafb49c8d6ef721e14e4dcb50f2765e93396a456e09345acc96a9daf0b))
(br 90
(k 7 10 0x1bc8990d9ca569327c559269d90d204710938689340ace5a4b5391029357cf42bd4e15ea79c87720e4dabd222bc40cb61e22caf1132d6bc2c46857c8e7a8688d52432caf9ea068a24c2149b490af9ea042161e6ba8f0d96bdc1dc890fb2bb683b861959f44da6844e72772ae89868b1c4c8bd5c35d2ecb9e8429134914e4f8ba8127a4e4d744c365acf)
(br 84
(k 6 9 0x29e959128d18abd18a2267522ec53b9361d455215130d2664cd2623d965791345eae2bc998d38b94e8142cf49f95e698cf0eb0b19629d5f3d46885c3d7b45)
(br 72
(k 7 11 0x55d0a22625cab8bc2d5f3d0c53b8854493322ef742d369ec34a7a2e99869c5d9e2668b9558a45d3f22eaf85af42d90d9e8559649e93643d4783c3487881256465b15661cddee4ccfb23d172667da2e2dc4d9e0a326d2e54cde5256ea3c5c2f6c283b0e162f45392361d2c5e9862556e538bd519bd8b2d)
(br 156
(k 7 14 0x10b091de65a86bdccf059968af26e1a752253d045d23175ee85a565a2aca72be7a15e69d342ad5f3d8684b95f0b33d7a610af35e1615f4d24628cd38bcb4699370d7b99e1a65396e5799e85cb4bd29b0d3088599e37cb44dc34ea1ee57c5c57ccc4b9a61948d57a9e7a8110f9593f22cd309740abe7a34c3dd2e579a74f11757cf61a19e6711755abc25c9333b4d7ab1)
(k 6 10 0x2046109a89a4617a719e8d348c91addee25d9f2b21a4a97a509232dd0248cb73091730e1620e9ee042dd462ada66185949985ef0f1237b9178599ed7))))))))))
(br 88
(br 140
(br 102
(br 73
(k 7 11 0x18e8312e5bab42b5a649d9663856d7d6e3f13e49c869f8b7459a6a70ca284b529e5648cabcbd06116538fa8916e794f8b334d5a1e453c8ca0cbdaf150ad5b8672cd8e55c22eab3b4fd4e1fc990a89b676a76bc2c538b332c8692744a9c44ade3a32ca731d0625c59c9ca714e3eadd3e11228c7f3e8a79f4f3490f29fc3449d3f539b5af29)
(br 91
(k 6 8 0x45946a72663ee76b31f623d1628dae3ec56ccd663ed5b4cd0b4dc0c3ee469489f149434fb56a2c4d88b5688b1846f4f90e66cb)
(k 7 13 0x12f22681b3c19c8329ed750a070b0ce8b917a4a0629da644c8340d9e65881b3c26eae81c2daf6b099b1c94a9c9f9d8a742cc703393a3ca0c45d1e33a2c2c88b34a8e92cf5084f93616acf51b5e0631c9f23cfb35c35ed72912745d1e639174fccd972320622cfb50443ce49f032cde728f658a325691a0c47c0d9eff)))
(br 90
(k 7 12 0x81adc24e66a728432d9e1232de9a7d8acac16e10d1353a042dd26593e9491642bd4e7d9e833a9cd32662dcd39d9973119e5b93628d3334d4e7d86ce42bc2cc0d6e34c5b9a68513f23cb734cfa9327238abd4e24d2313949c2ca8adca493986b3d422749b05554a3c890592a51ecf09ca8a4e9651f3365c74658518a365a06cfb591529d0b08f19ca35088923d96cf9188aa069b11d448a7206cf3ea8d6ed7)
(br 91
(k 7 12 0x4342be633d14e28ca7858af99c74579f425d5a12e579b66229b03214fb2108b1234ad3781aae791aeaf3e89756c54868a72cc459f653a4c4ac0ccb2be3aa9030ab66627cad10a30b5c598b89f142d7988fb103a8cce3a2068ac4cfa9d)
(br 101
(k 7 10 0x15e69869225173d1318695b2107d9b47f9e55b1519e042a3e6339868af12a32a3c458de69d14698de3691234c6f4a93308f63bec4ccde20d1f1732d463aa91f645cfb678795ae66264509a641cccfb49867c8431d1633e2f452671d918d320c9919f173edfe9d)
(k 7 13 0x4bc2af338e9af0b2664ce5e23a3e95b3385a04868da286560fb2f28a90a733b4181b61aa906f998a785ce63a42d21275156ba4c2851629d264e4d7206ad04595e9fce50a54a9cf64cc37bed1e24ca197c8c5150656895216728abfc454f249c6bdac4865628dae813fc4ba2b234e89523c3ca5c3ea8c8b2a44cd427d94523b513e8fb6ba7606cf)))))
(br 148
(br 91
(k 7 12 0x36a1a3150d819ee910898ea1a7baa41531d3dc9d7d8a915295314315264299a8945a5c47566117134a85493b3d10a5495122c9b488599168926d9b0d08b48b160619aa9659bc26c8522cfb244818cb35d039c9f42cc9b8199645853d277f3e99ecd86886a44116932be7224caf8ac74519392db15499f58a7910a2161a115a4ada869e4fa0c3333ed3aa1)
(br 145
(k 7 12 0x932bc8195ea31167b48b1419e6b9e4c58a842a8424caf48b16ba7d07d9c9533d069b2d2a4ad429d1962450fb5aba18e7d0c713f6ba4caf62a46430d0a14e88921ec5548b0b162a13348b1672bd1962f5ae3e843da6a7136cb0652254e29f514fc4993679b5b5e1a13f2719cc70ce4cc33d3ca74193ecf2ba1eca3538328aa4e8f361a7b5d42cd)
(br 73
(br 163
(br 102
(k 6 8 0x699ae8908b29cce2f49f22d960de7928c4c9fdae0c28319c3c8cf2b63a840deb329cca1b47d1e536116670f251b5d130d)
(k 7 12 0x15269a249506ba46730d13aa113d4a8a7a75422bb3d2268194e1ac70f22243dd06c734d0a2f40de7d9fccb0d5489507d8a8c27da853acb0af86a7a0fa489b44e4f31d06d48c36421e45796d3c9f444889ae9b42bd223caf62a15e651167da72659124e54e550cb0d06b1c5a61e58e5794ebd1f6539b552c5))
(br 181
(k 7 11 0x1453352114e62a446691362845c2e7a31cd31f444906cd14e63a461b3913a6995e11653acd9a4dd0715f152442a9076995ea9628c52733d1ee4861b07638a120c93b4c508de1f699a7506315a72f65c744359a53d0714e83b4d8a224838ca7f65c3c5e98a2f489a7a868bd8ab15222553d4e8bd52444cc41e4fa44c359ad7)
(k 7 9 0x17a31c8ab2d3a0f27d0f2651134865f4966a848e89d658a90fb155e8651f41bd961b5ae8966cc441ea22144498e919c93b909271126710ba79e44eca7c2dae65bdc53b4d9b0d07d2f4b69b62a4750d18e57c543ea3a5e8af86ce5222721bca787af448a1f0d25e83c7552c5)))
(br 163
(br 55
(k 7 10 0x66b4c952cc2147d6787d4358e136cf4e82a66759a7c99a26cf66a8435d9a638ab67c0c598a15184299ab3a98cd22669a6c6289d50a8d9e27419c25d4d9ab312ad34f85f1f68aa1b512850f55af44f4bd434f20faa327d0a18abd1074fc355243d0709f99d2487cc483c359acb)
(k 7 10 0x142cd598a1638c55784aabca333596871661f6956984cabcd32a59622c65b4c7d1661e5970d1333c916a166a7c3e9f6419a6544cd2854623a8699aa145866af44cd1366a854ecf0959e91340e1a285036787d4346d15ea9628a3152fb29d7aab))
(k 7 12 0xcd0cd8eaf423a9cb157ad318a50b1c7bb5c1a6852a63a35d554c59acb08ec1d4240d8a244508967d9ee53c744eb5d0f5eaac40d9a16681b35ae40c8b13d81acd8f0b0a1669222f4cd4f4428fa2859b0d9c89d22681b35aecf)))))
(br 164
(br 86
(k 7 11 0x454cf13234a5c196499f4b234a8c165175199e9d23a3486598f231a663bfcb70ff65a8cfa790b7498c733cb722e06910a733893698491666394e6925c25ca7919fe49b4ed21a69929c2867e4589729da7332588b29d175199ecd)
(br 98
(k 7 10 0x4c414c5948d7440d4640c6ba4c95a06a33c84995e91ae9f41ae5b95e1654e6d15e34cc729cb74990351995230d13b4bd2345c4d4c840e7697955173c863a651709929d2681a444ca2e53aa4ca2a51512234caf3ed76571d)
(br 80
(k 6 11 0x11d10740d8e519f42648b29e3a4ac793e91d35cb75191d67a145b8165172b67a7427cd72a92e51cce196126996394e45caca3c1c9645c29cb34725e91a2ed75186929c9b1959ecd)
(k 7 11 0x41d4e852dc28cde6983dd06a34e90acb0d3538836584b28cb2cd0539a55232cda16ea748835d264f9e4913e93f0d332ccd076682456f4f28e7f89785899658cd1234f5399432c5ba9d0a66c1c963fc53c8c4dc2d460d2a726d9f0d))))
(br 134
(k 7 12 0xcf1ee9f8f3473fd0b133a39fe31cb785abc7b879a383cd1e66cb18ab08b20b22869e7d0cd34a9cca0fa79244cd56cec244de2bc6396e793e89b1f46924517031224742b676819f429f3132a0e852458e1ee851e59614281ab449b5c2b68ecb66a643499a1a4cd418954886f26449a0657d3cca24ecb4d90b51ca3b2e0ea9)
(k 7 13 0x83a728510a7d2744fc8b9cb349c8cd4987d13a994e434d32cd658a745c1e49d638cb8e903488d732cd366a66c2ad0993e82dd0b1d2744ad8e7d9d87d5789cc749d508992a441d320af3dd3285136a94ac749d2564d8d32149588383a75327d6593b09b41da613ed34cb2c24c4f916cb35d32a166cc42a662ae84cd74fa284910d340d22990ca95a0e791032bccb95a0ea98e8791f481a455ac5)))))
(br 84
(br 144
(br 98
(br 86
(k 6 9 0x7b10e1a67149a2c0a67b30d5e25d961652641053a2e65a483b99f490f62e927554ec7467843a8586698d30c2369ec36a1d5e34caf19e5785969cfd2691)
(br 142
(k 7 12 0x1ee8ba3c49917659bca7055bdd165262e53abc5589da9cc3218651d491a9d8e4bc17d32539872340c45a1ecb378c327ea3a2f4907b459960f7aedad87371323794e1bd8743b99dc918cb6798630c618b29da68c397cac174ee1ecab24cc357897a8e9330d9707)
(k 7 10 0x5518649837a4da62555e91083ac8659be634d0cf498a143a1e2046107b21cc330a632b0aa7741a7427f0b3b8650aa7741c41e7f31a390b081954ee1e69e4fe634741837cc61e40c1567e930a79d926d30f649abc5395e2066f0f7b5d8cee83b0d230d)))
(br 86
(br 103
(k 6 8 0x165a6c30871ec7761a8434d4e2849361d243c89d9282c9427961c0c2b28d25dee4e8566666130cf2cb)
(k 7 11 0xd318669a4c1ed8eaf097658972856e1ed8e0f6c712650b0c69955284f6cb93a7416f6b998a730e8a2848f668619fc93286a716e619e431cfe4994e8fa4c542bc970ee8b15e508ee9d11692a4ca75b94907749a44a7618579ec2cd5e4ea64334f648c94c329d8f0b142165262bd431270d1552aaa4b4d26590694993aa161853986772464187920d86af2858e07facb0c931268eadd96f7))
(br 80
(br 97
(k 7 14 0xf792a3229c1d55f0b27ecf20ef7aaa344a8154ee679d6920eaf70f73aa4c95b3c5daac742bc16e489d4ee1dd4e83cfe161d49f6796b2dc56686476d6770b59dd273a8c3077b8cf3dc40d6ea18f720d391271db59dcb596e155270794c34438553b92f638550832acfd4e2323ba2d3f2345567b348c893c7494c3e0e29cc720eff2dd152465bca43db3e569d)
(k 7 12 0x4e9ec9f08d24c9d126cb3788724d4eb30af469078e8794fe1a2351d498958c31d1470d7b83a9228d1470d049cce571d6786145c2ac947f839cce56594e88e90c8e8839561b3f21a24d1af70e69d53adc41d2624d0616e7320c2c8ea1ad224ad1941d06939985550d94a4c8ca0e0931ce0e9192c2c49b3ca4867cce1a46bdc9588f41d069d378919bccf19a8e92341c4ad1e839567e4ed237ba4d4ec7))
(br 74
(k 7 10 0xc710d2dc41b0dee30d3a4114e21ca74990b10af73b90b29c86bdc95a758e18677256aca52935bcec23286adc3cb1e1631cc367892b1c92adc33e56c34ec0c55a4610693478ff838859ef431267fa1b07618618c7499d47ba456eaf06f698932dcc34e898a3a932dc4191d37b0dee09d95b0d9ecb)
(k 7 12 0x679b45390367b344ecaf539669d19e19f2b0cf65a7d3a1865999683668cf23424cb7539962067524d66cd32c6433c3aa4c4a47549a658e20e710579d4cb0b5985921e839a6712765b986f733d9646431cb7489647b8c34192369883ca434d9e30d2334cee75388b721624e661d646c732d24234b72c8c7328c73ba333b0e261abd4f0d)))))
(br 80
(br 138
(k 6 9 0x11657a349d0c714e63b0d065645d0aa32855194679265d3cb0d3ecd1863ec67ad42750e49b0cd23fc2e98e8727ccf03ca1cba6793ac324d9aad)
(br 103
(k 7 11 0x4344e99b2b27244a524a4b5458b530c37a25299f899a464324e4ceae14ec39f9bc49b1ea24cc21c7b61cfd392c89fce4499465b8a761d44eb1d1960ee93ab95122d6a9f0a35a8c2618c319a61a2451933499867e30c81946619e45a8c72dc877d98643a887b26c30a4c43b0d3aad)
(br 133
(k 6 9 0xc72de6613ac32d67f1d0612d56e2dc871dd86ad0b72ae53b0e3a1ed5b4510e23a77ab93f5386129d8e2b4448c31d5bce437926638c721c9fa9d86cd)
(k 7 12 0xb79cc341ec9f95e5d6180b4c3515bc7424d8e4fd86cd2561452eb0cb73a8c730d13418cb31c43b0c8ea8a7dadd5a9d0b753a1a4ad3a06f29d26c71274fc9d37883a4e6f31cb5d149d49b0c4fd334e8619f69d29e8ab78e89310e25e8349b1c27f074ad6b48d4e20c9f49b0d9b29))))
(br 152
(k 7 12 0x12b27c459a73913a30c2762661add4e0b2cf12b2c88acbcff41b1c476521dd9e11d2e99ad353b0c6194eb749d5c42c9d638934745bce56618f1d049a0cd32de3a95cfc459a62de173953cec106c35992916f0b4a8750e2830c348cff41b1d4eaf0b224d064f8b72a269a4e522dd2b1869f1c62a13345cdf1d0de4f939454b28b2759ecb)
(br 168
(br 86
(k 7 12 0xa733c5399eb719641d574ec67b2c6790b33ca761dacba4353b187032bc8a99ecb918cf10367c3465acc6787b21e66fb5b869cfc7d9a69b499c42be1632c9f33cc319e2247b1fc8b61dacba29c1ed8f032bc8a99ecb9189722c4cd0b33e068f26661bed6e1f647d642de7e93b346794e694998442e3a33cd24d90b274a733d8e81)
(k 7 13 0xcd067b2c43acce2448b74a849b0caf1f6b719ecb1265bacc8640c9fadc49a9c49e06b3038ccd9ecb378b34d8cb2ccc706f5b98e59c2c638c730e0611e431bd96cf2460f6c79d840b1d2657a9c971d038926b3668ff24c499bd8627483a4d9607194a4c91849cecff48ccaa71969191d4aa758e830b711238a4d4e33c4791d275f68909d619c5969f))
(k 7 12 0x4ec545b96665a2433e728a8cf27463c54d2ad069b2cb73899a1573348599adc6196e94cfc2158618f3b0cd38b0d26d3186af53849da69f936184a299ad356a4c6687b5b866a1cb79fc0c2b68a51516cb6781953ecd1277f92649eb21f6cb267031a69366ab62b41)))))
(br 102
(br 89
(k 6 9 0x8d08d8593e7fc5424e9f619fe85a246b9869d1fe6b83799d86474d74393ea70674be1632d2f8a89f24f1d12fa4b5e5293)
(k 7 12 0x31c831649f1064cd0b4a4b33f22a94844c2d299f8c727ea26712147490cacb29d0876198e21c3fa7c3fd0ec724c218434594913e43cccb221d3a48526c38a88707749b0e1609f10e593c88710ec71653ac367ab41658627ccb31d2618e938591535d4e23c95a3a8b0ce63a0ca4a1c93a6691a7c3c951a483c8d35186a4d9eb5))
(br 138
(k 7 10 0x12fb88c30f2b79584bea2810cf95d25ae1fc63a4c5b845a056acf256a7a69f430cb7b198e2566bb1d161855e8d15e25e47845484cec72b2596193129f591f4755b840d3c2dcfb4d6ba747d89d618c74582fa056a26463984578cf3c8b331c594eb0c33d02b53488112b48eee27642c316a5793a4dadc4eb1cfaad)
(br 90
(k 7 10 0x2af1d4ac1cd6ea70a72063a6b86116e7318e0c2c7399334bc74d7a890d0770b2936187d0b31d4356f5713f8ea1aa79cc2c5689d1863a27481a4ead40897a4699a4ead12751a46d712e4364f1da883e93f34ab4546931d24e9faa28595199c3672cf)
(br 78
(k 7 14 0x30c5698e14e83a55865bccc22e53c74d75b84dd471d61c2c618b099d1d35d6e31c8156b3c6398630d9e24e81cfc5996f3316e4b861cfc7dcee074918e5ba0425c9fa7699c0d6e29d0349d862ccce146b341a563a0fa30adcc31866396e2dcc72eccca487d40b3d5a2dd0b1035bb3daf51256568a72b42bd6ed7858939335bcacd70c210e6961ab59f21)
(k 5 8 0x16f0d28aad023d8ec356b3c5ac57ce5865ba5210d22448d5ea76191d14f3f186af5bce61685))))))))))
(br 96
(br 148
(br 107
(k 7 11 0x9b27c2967b62abc678d640c62d2cf2b718a67a8c8592d40d9e2de96206cf518b10a58b8b129e4685d2c4ed6267c0c40d3e5399e91852a6ca785b3507190b315ea38b87b28ca79181467d589e56f0f03b9ed462f54e2069b0f6a325a24e7b5ea9e460a581ac4f74f9133dcb1226a71ee9b6793b11328e9628e732d2f45199e0de3ca6c1b4f27b58c0d6efb)
(br 135
(br 83
(k 7 10 0x44c2ac9f9db4c2de26519a62dd660f73b61a84559062dd4627cab2dd662bcbd2855314241ced8654d6b077b5ceda62b10e27d6619b070d6a55ad23618b144c9093b7bb0d5654d2313e43ceda6451a64b452ced8652c42af52d12a59ced6efb)
(k 7 10 0xa5a6ea390ec313e44d568b8296769f6983e9f71328d6e2f4af2e4528de276b7358b744a8586f716e3eda645c4fd1c3e9f6b759ac4438875988521d5e1fc8f246819a6771a6870a3a3a0c28cee438de14717113a3a468b578f5562ac24aafa5a0679146819bc51e2644d0a81a2c28f034592d28f0351bed6ec5))
(br 79
(br 105
(k 7 12 0x49d3514f23162162650e2509754e9101ca154e1234cd7a6133c37a9d2a29c53c8d42cd14e4288bc4c8ca9cf750a9429d423ed7a050a254ef79d91717b27378679e44691796a266a0cf4da854b710ca334669bd12254a7226762541bd9a895e91729c66bdd421e45e9133dd0a66a266b39)
(k 7 11 0x2e64e484a3a3b3c6794e33ca75297233ca766c6420ecd20e52b0c89add4e18641b3490a26a56785999ecd8c890a9c19d2729e42cf91a8429cf733cba2e63219e53cb66a44d033dcb11035ccb68e24ecf2c4a791aac25a5d898b74ecbd2852a4e48b850ccc33c0e8f13678a528eb3206b758820d425cd1ca50bd2864ec317a18cc342addeefb))
(br 72
(k 7 10 0x31421e8e91837c8d8e146c5146a75b87ba24528a1ad72191a9d86a11625387ba7aa7618a11164e50351b144d98651a9c2729b81ac56efb0a17b87badc63863a85ef47449620b742d048f90b551212790f2d18ea153aac26cab3f96248c334de1dca3334d2c32ac4ce0e1436b8b9492864e9da1d4e4eca1142bd16245d46558c32ac8753cd672d3)
(br 65
(br 163
(k 6 9 0x43853a1d5e6389099aa73dd86485133dc448ee48d36cd67a84449626796644c909632314b2d539131a53129622e06a56286790753c8453c4cf750aac2c5133dd03559863dd1311355c0d9efb)
(k 7 10 0x45cc318f230c352bdc91942464fb48cfa26ac348d9a0ef493ed4aa71234d94e508a1349033e8a726e91a859a23e96a7673142850d23c8691e542cd40d4acf18e6192144ccd6793755917699f622445d4653b4e6b39))
(k 6 10 0x51c619bc89a2e30ca7a5abeb706f6190b5bcdc29d866781a50362a8c9b29ca58b3899eea15bbec26ca329e2e29d9e6184d94f1747cde1629b22ea329e6ad3))))))
(br 156
(br 127
(k 6 9 0x61d2c5193b4f84d94717a5b4c509130b2168c96a7da9c30d422d4fb538a10a66f34d46cf1367d88fa7cb322e8fa6da6b1)
(br 133
(br 140
(k 6 10 0x9b2cca71362054eb50cd3796ea11664d932a58872c56ad71465094e14e852846195653a0650df4de35c51b3ca714eaf4094b2c453b366a83)
(k 7 14 0x26c8f9175bcf41654e35cb74dac414633acd0e13c675386f63843a9c9b6b92509b33c5d6e8916e4185b8b7a5946891ae26ca35bac56a1949b29ec50de45d6e8919ecd0de92bdd433722ea388944d6e019d666198e5ba1ca3a5a268914e378a7a3826a9d6f3d5a94705bcf54e28c45d6f1344a45572d))
(br 123
(k 7 11 0x672262c4c5226c6830a14ed06cf30cb71535193b285870f14e42a761746f508b929ca161889986850b6a15bbec5e94229c5ea6e6628c42d5c44af442844a6d7b6b3785ca8c9d9864393bbea26b5a9c27c453da6d022acb1a8c42851994d23b912a703eaf56211abd44a6e6ad3)
(br 103
(k 7 9 0x13330c8313ed31425ea3e34c41a84bdbaa8c2256a8c9f614e7d17a9b69ac48c9f65ada634cfba68a320e6f3d0835a9560ee26d43477d84dccda71313e26cf21f69ba254228ca726c224b1a566a40a7da6cd)
(br 98
(k 6 8 0x16e1e55ea3079a392d9eacc51a2644ca3a8d6ea122651966226a75bbec2af3d5993d47c98d1d06ab10e558509fd1f518ab21d4ed3)
(k 7 11 0xf6a314252ccd379194faccc32ac3351328e6ad308328495336322046f21c348decd10f1369843946b52acd31724a9635199b198f8518691f45ba250eb52a689aacab90210349b5b4ca494796bee7aa70d32d57a578a72bd6e2bcb714e4d9355789b5bad42d6674d8bd4f88cd253b53b4e66276fb2ac44d4e518d7418a30b7132f536b5a3841946b52ac9ab4e3eb1))))))
(br 140
(br 107
(k 7 11 0x166669471719a1073b9e95e3363e20c8fa8ccd8ba9c294851f69a29c9f9d8632653b15e40ccd4fa0e665444fb363e24e41ccc57d462eb126648466c7c23d3e11eb52428351c0e46cf20696896a66962047921cb15a89929a4c9126790358a6c29562af0875488f10aa5a593b4b55766a9d070b)
(k 7 10 0x11714a6692128c8f95eb1162a533646a70a152a06668772850333646cf1868b8c36689548490c7c1ac9591cf447d422d71769b354e4cd3115e90a9447da6cd58893a5aa533490a0620d17668a193c8d9e9f0abacd0a9695e508aba14a12bc2949966cb54f0f))
(br 144
(k 7 12 0x17254a9cab1865b8872668e51c9e972a72c5569135c3354b5399e629a6ff156639ae0a1a494450cec50a64ab09f698690d29113eb955cf54e264d324e5254eab5885b94e4ca441dd565396f0f35d8a22cc31e4294ee63a64528d26688533532a705099e8e9383ba854e9f35d9f23)
(br 135
(k 6 10 0x334992e42c90a37aa454ac42c566698a951b141133b619a6f725a5e92d428bdb48afcecaf5c8bd5493235cbd2bd622bc5bcec93cb58b23)
(br 107
(k 6 9 0x9922451b144d946cf25a679622765e93b54cf454a26112a725a9b66b3c5e8cab191bec2e67a2261614e4fc4ca3679ee26c215064da6442a2562b5)
(k 7 12 0x1a6cd4f4b1314cf0b77dbdc2be6a1737d96c2cff1364492d5a4a92e67a85857994b5588c76299f2322e91a4e96a7e0b15bbec214a144962ab8982d6671748d2d41d1c4aa2634d9a3ec8999ad33fcb1c8d124b454b4cfb152b1c8e7a0ca5ebec5497ad3132b558844952b4b4c58beca3cb446c675391328cb13362e44e8f23678beb4c9d96ea3bedee9f)))))))
(br 92
(br 144
(br 145
(br 107
(k 5 8 0xa0a4c428aa162a7579333c84cb14b129ccf8da5c5490a2655e127413c848a9e36ab)
(br 135
(k 6 10 0x13d07d14d6e1dc53b5d3c1e5292659651d5e4f5271515e30cab34e4e4b85192e55d04358a74f5b8659566f264eec528232d5ab10b11bc8d284ea4c8852c556a7)
(k 7 14 0x15e02ad3586a32bcee4da842bcf65b877518772baafa1aac6987726d032552e5583aade161a657a5c57aad6226450ca49e936ab538571dc34cc64c9569708d284ea4c93d2c556a7b18a72bc3ba8458aae8e910a12ae8e0659bc823b93729498ab5884db34976783baa433632a12ad4e9f12e6995634cab498b72ac97858d326d9e12667b4c48aad4e0f29712665b4d62ad)))
(br 127
(k 7 10 0x29ccf14eaf16e28c9bb0cee2653614ea32bc8f99c29e3e9f8c89f0c69183a845b96628299a4cc5318932cd322b59e971334ed265893b48830a2a932c55a23f3949c8a98a7715b073a89b19c61ab59ed3)
(br 133
(k 6 8 0x2b4d70b74b9569104f558ad35d2ea710748b0c40926b596e2aca7a668a82c59f3353a5d5a236974cdaf19)
(br 105
(k 5 6 0x49ed683b0c618ba3792747d3b49ce429e7641d870f)
(k 7 11 0x27cd70cf0a928eb5a466ec33b8cf4d866848a4c48b0e6f4783a847ba4e33cc39b96e83883d043ba8c44d0750e82afa3851d1ca3c1d3e5ac12653ade274f26c40e8f0748851c7d136baaca794e3b90383840e0e3cabc2ce9eb5ced2614f3d25a9dd3d07558589072762147957d3d267d1414994789a0640ed611a3ca4e768b276a75b8b75356b0a94694c549573d41d870f)))))
(br 148
(br 102
(k 7 10 0x58adc2c53e49acc16f0f16665a7c4f99e91b5ca20f29f43c7b8f2d75889321632c931e646d716249add229710737a2e41cb14f919498879bc931073e8f29f5982da7d9ea122e49829cb19a8b137c5c58942cf9c91710aa724e1ed3)
(br 72
(br 156
(br 105
(k 5 8 0xa5cd42f6d628c9b29c8a6f1ee1fe2e1754eab26a37b0c1e5622ad464ec7f2adee93)
(k 7 12 0x10b45c9da4cb70c38583dabc62926b708192ac53b8937bb0e6ea114628ccb4f8cb11a3cabd2628c51b1444d0345ac4458a6f729c1633716cfa53a4d6e285870f03ca252665837bdd862849312626e7981a2481a6d6efb14244d5e4987baf4930937babca63dca70fa9312653adc4dd0ba7a2eaf9e94112645d7a790ba1263794e5d1b56f2d4488b9f653add36ab))
(k 7 13 0x55942a322c49abc5ae1ed31428590b518972acd314483a85ef5107bcdd420a64da06b77d8a315e792ae83bdc83ac55617a65926fb15e2f512ab6b8499563787750a8cb114635d26659e49bbdc49912a7d5c24cc37bc1e1f1521645d966b9a63dc8929d5628299b2cd32ac7ba7a89b5d26283134cc44e2a55a2c89946a75b92318a4494eb751e8640c9510f4990f5b8c3a3bde0f2d))
(br 84
(br 80
(k 6 8 0x3dd275126c30def070de3dd6e49937392267ba7c30c939b9660f65babcee29d4b8c84dd2661bde0f0f)
(k 7 11 0x46a32d709f30c6f15e69a4c51236bb0f0d38788796e79a588796f3f22c87b4d46156d71170f08b24d56af34e262ac55ce455a7c11ac324ca630cfe11e6120eb5853499c5570f038a4df608b899266f55b5def4110f35cc234c3ec65a3e6fa0855b5c9f309e6960a7a5944216539bcd78c8d727e9661518a3aaaab34c55a7c7db5c24cc39b8c30de9338c3def51))
(br 138
(br 107
(k 5 8 0xb10b11124995ea3558b14b984a58931ee972261d4b7a5a8e8214f3ea4caf26691a5d6279)
(k 7 12 0xa1142f7142b1142790c22c4f207757984b15582bcc27726d42a31172dc4dd56f71566996f13a08fb0ead35887916e8515e599fc519ee899dc5b90a9b50ce45995e079104a1a7abe26053e835349abc29d864995355b4dee1574b2323b9bc0995e8d34995e61a7d042ad6b30cc48c8b73ba85464e425e064655e6d15e34e0e8c984818ab2de32839e5630f))
(k 7 10 0x44c698d33f94f1d556f705bc3d2e55845adcfb11229aacf225ca71566f4d444a4da6b11a6899ee51c57adcee4da8424e721ee618787bc3d420d7a59ee579173ed46611262cd4652c38bdd2f411173ba324e49f4d8f783a84f32d)))))
(br 140
(br 102
(k 7 10 0x25ca7276d32dc9f22a4ed1f5384993e7925d62d7162282ad4e62a13eb334e3eff0b334ca1538d726625c8f9e4a1599353fc8f9bda73958c5c7f8d3338971266112e4d8d3499c44bac55a237234f849c8daecf0930b14bb3d5a1269887958a5daf0b)
(br 88
(k 6 10 0x15e1d5a71f0b312e538ead38f83ab4e671716e14e976bc2c3fe721323199e971fe67b4c35e46ab368d70cf4b9a6ff1a64b93e6bc8cc248cfb4cc08b65ab4d791d04f315)
(br 138
(k 6 10 0x4b96a9f43c5a8b585b5c5353e2b4a5b5e1635e4642d4229a67ab42aec6a5b5c67bfe8279049d34999b8b729d270a1a68d3a0cdcea4f9375689ba82ad14d2ae82d7918b72b616a3)
(k 7 10 0x2062f3d2822bc3ab4e2f1f1466bc2c8f99e28c51a9ccf8b851c5c2bca38bab4d785cb48fa7a2831f33dfe8587f9bc3bb0c6bc5c3a92345d46a713e569176b92acf0cf2dc93568796bc2ea2a914e29e2e27d2367829c8f40b5e162ac9315a6bc2c4993ecf3c86f15eff45c50419e728929dfe1033929e2f1f22e538a77f88156c2d46b5))))
(br 90
(k 6 9 0x1ae23e2ea70d791b3c126af4892d2bdaf0b13d8b92d678af29c9135e1713126224ff8a891a5a7729c8ba8eaf85a8c35e161d4930ee9f10a3bb5d9ecd25a30d226b84fa1e6f51e2ef7)
(br 102
(k 6 11 0x21e4facccb33c448eed71ae35d9f2342c16f2d2449f1670f8b90f27a44b5e46971076599ea121e29cb133c58a4453c3e2ed3)
(br 84
(k 6 9 0x45c33e469f1563ddf614689aacfb8ad1c286168b87bc5df669ce47d95146e46d706f62834d0a32cdf3d0c3428cb37bde2f0f)
(k 7 11 0x91917629ef0f09528e4685b5c58a269e8fb7b93d3dc6f27b6b698fb34dfe4b617391a62ac87b4ca1156205a73d518ab25cd3285622ac58d46fb163519870f34dee142a312e28df64dd1769ce5fe4dc5ba8eab1334bb5e1715069cf4c52c432df669bde2e286161ff3d226254a344e2e7fb1437a8e5b8e2f71365088bcf48ba6d075592f0b968fb1ae30d430b146589ef1714658844a8cb18baae2a91)))))))
(br 88
(br 144
(br 140
(k 7 10 0x99b1cb729c53b3c5b94e9f0cf368cf08b52b2cf232cd30fe41b3d9aad0cd2acfa1f4cd33e82126c7334cf25e663345b99a8524caf53b5c265960f2ad27e9da0d8e505a6166a118e6593b53a0cd3668ad4e59eff0a11f56e638a16684b99acf418cf0f2c70c75092ecd56841cec5b99b4f276afccdaf0b)
(br 105
(k 7 10 0x9324e4ccf79c88b29d533b14e33542cf0de4988b29e7614aa167ca45694e314a72b49b498c529d5e19e7908b1fd9e94b35422527f2672711649b1d97232aa509222859a4eccf564d24ed4147445d64f232d07107a0c755223f4133c67a96a0cee72ff)
(br 80
(k 7 9 0x12948c94857c753228e5296f2983a1448d9e48d8e474ff0fa4d95b23999073fd0f0976796e116ad63c8e9e31cad41c659072b58e610ff6596ea31362655acfa09e49da167fa524ec41d32ff2524cc8d9615b23638ad15a4dc8d9ecd)
(k 7 12 0x8b264c529c9b2b44893d8e95ac7236314f2d70d71e58aaf0ca629ae1a6760f2d72b606cf15e26432ca49365856d0457853b356665994659e67618a568de3e9e440d1618a8b29e7d3cca56e24caf0ad3cadc3c8ad4cb2e470f035d0a41d5f1da08914742a4914a91b6b846cd28523691538911e55b23107164658e8a7488852cc8db5cfa56d058e4748ed04548f21e4539a50a81c8d9eab))))
(br 140
(br 102
(br 156
(k 7 13 0x599a6438a72cc871ae599a65a8d353c7d273b0cb2148b2767999adc28d3334e3ecf053b4e6628e3e4cca132c51c7cde33e6a32ccf05925d164eccb3cccd6f171966792610e8bb2d4649d1f4ed17598cb21ccf1968fc5c4b99f3b69bfc20d4e0c69722e29c8b34acc839d84ba2eb322ea38f8991ae20d4f3b498870cea745cc710651b3d430b)
(br 168
(br 107
(k 6 10 0x25cb324652a0c5989f33d0b0cf234191748d471f19e85a462dc4d947237dc0c27e765b89b1f65aa3c38a66468bb2c1860618c99919574ce16265334b9234edf693)
(br 142
(k 7 12 0xa0c8c418cf2dd167dcec218d3043b4d4b17126fb9dc9c31d3224ca110e49b4d4e24c38b2ca15acfc8b917659176996e34d1f5387b2cccb0ca3db1cd323ea72dec229c19650ace2e8599e6f10b45a9427c9731ca79da16930f213e25a24ad45adeaf33)
(k 6 12 0x2770b21729053c6d8f2308da9d6391869966a132e2e067c0c9332cb73cccc112d3b58b781830ace0f3b19650d56529f13e6598e5396e29d9eb19374ec5b94f33858b8b4d6349e2ead)))
(br 138
(k 6 8 0x296a7cd491d0491a36196832851647c4fb2da66121e6baa46596e6792748d294fa1e19f411270b4a5ae79)
(k 7 12 0x16b2722f0f0cf93a668b0d785c6c35d6a419433f34c8199614e65b4d3e266cb27b0309399b4c6590669cfe3a20d1b6baa445e3e85a521673b55d1f1370322ecb1f6939ea6640c8b859927277fcf48bca481c2c81926659294d493ab8cf2dccb3d8cf1969f24da733b8867cfd4f3ec9a96e8595f33e4620c5ba7cd794ccec279))))
(br 138
(k 7 11 0x5bccd27266d70598af51d2c57d4d6f0f03e94a611965b9e55a5448518e6595e610ab578fb52aa432df63e9e4aca9a544c65591b5459eb56bc8c938699846788b659e55a2d467d04a0c7e72ff03aade9e33c2d4972bceab7998c7568a74cc57ad5af0b)
(br 156
(br 90
(k 7 11 0x438c732d273b2ac54e1e8193b57d3721c458873cbee66b72066594240d6ecf19610ecb29da62a699b2c65b4cde34d339a857a8c27a9b21ccd6f171262859e24d0306921c819d536435bc2c2dd26518932c6836588fb2c659061f46945b3e0647c9b32da6ff)
(k 6 9 0x13137b2cb70b798c2c98bfc3fccf1f6b7b38fb2bd1f2664ed277dc0c8b88b7d9a6cbbac7447c4cd273b638fb08b7dccd6e2bc4fb4c53a66b78b869c7dfe25c99b1e1685))
(br 90
(k 6 9 0x13314b3b48c99a4e9f1970f0a5658834ce160ce51c7caf1362a52747b2e46d713b48e7e998519a71f24c20d1e2668f22ce2cb5484d89353ccd2e47c69a8463a4c478d343b2c49aae4f1d)
(k 7 10 0x1233fcb733ccb10749d1765a7c3ed2a34d4e2669526629cf66d418a312ad347d03679332cca7206fb5b8751b495194459264fb4c9989963a2e8365c747d8fb498a58b9175bc3c40d9e6596e4494a2bccb24d3b2b29885bccd173ee3b750a332d9e5b8f4ca1976b10621ccc6796e4989365bec4d9465b88365c5c4999e5ba9cdad7)))))
(br 102
(k 7 12 0x1034e55133a7e7b994790ca5067e7b832a0ecb0b7448fa2de9e8baccf30f10741853c2d173389345d9642d8e4f822e167ba0d9e19f4719e9f9191741c338f28bace1ea112317acf0895e997174d8529122253f17598418fe44c7c4fa4643d3944a1444a4d4e33c3c8fe9f16b67a468b10e0ce9f33c8744a0ea72728793e27d5741d4a91c5d42d3)
(br 138
(k 7 12 0x10f34c878af919a71719629f4b29f23578af3dd2e1969120665a2c5e996f77d87b91635d5e7d2455621ea569d044d91233c1f682d7558224a3a6e06b709f244cacb0cf1124dade065e89305f2dec26565b5df622539698cb07da0c1c81a261e79099a2f6b698339167b98e32d5e610fa13723579e68e117698797d9a424cc22bcb73c9f6722dd39107659848394a32cb73e9e61ea1)
(br 84
(br 174
(k 6 9 0xab1970f1566796e3dd0a1eeb74993d27e7b99596fb2466299e27d96d30af2dccb878f713f6b8f75ba4c9f9161c5eecb7d891abc579ae63a4d5655c5994f6b48c9313629b2da741)
(k 7 12 0x2aa0ca449e5af2311712b33aab4c32cb32dcca448699954ea785391241af469a46cb8bc3c299364489b224f235d5532bec2acfb328c53684d8f46d21e69a94e20d749bdc819266d44d046798a22cb2448ca3c8f7a088b9948929c57b1449a2ecb1662251653ade1e31ccf24c4a966b718e6787922d6f0327a1eeb732b2df62ac7dd6433c4daf4cbb59bc32ca79da4da739))
(br 72
(k 6 9 0x49abd8a0fa795b8651e5970f2822827d254a763aac5e881aad8e2143ca4c3149b3cc0d6e0f2146872ddee6565bec4a9172557a22e652559624c37c5d8ad3)
(k 7 13 0x2dccf19e5ba8c67b1caf19e1e4a16386f0509171340d8f4718e6ba4e82ab48c5b99622ecb0fab75183ccf507132538a348e2e6557c3c22cf75b99632c22e06b75183e91341112a107d294a6449e58efb1563eca75645d14e32df6932967626232d0e4d8d26f0d3352962e224a167a46d3)))))))
(br 84
(br 144
(br 145
(br 83
(k 6 10 0x34d865b9a4cd2446284a522c53ba32a1024e36c74b8c333c93698c72dc628ea24652679dc4fc65434918e31d2e0aac3468774654219e9569cec4684ac6d263d893194a16286991a50d0d86af)
(br 98
(k 7 12 0xc70cb4ca5c328ee50479418619dd43470a3d04d327a998f2a0a5ca619ecb2bc6595e679fc99c0ca0aacca2ac8b18e67956991a64fd42c33bc74658994995661c3c1a67b24d160f2cb4c8d328586ad08f0f2cb378972ac49946659e455c6d32d7)
(k 7 10 0x1160f2ad4cb2cc715ac308b5b875136568ad26cea9963846ab43ba85870b0ad5b8a132c94a0cd70ea46d42659ae6f1566592a6ba658e1a69511a69ab48a87794a858693136508cb0de45986a18e83ba853e6b84ba649f8775089369b0d5acf)))
(br 127
(k 6 10 0x1869315e61b141dd86cf085a2a67d649f916cd5691542ccf16666a9c9f9968f95e47d0b418cf50b0e731918e1d5864ecad18699c758a47461ab59ed3)
(br 133
(k 5 7 0xb716ea713f50b0c57986830a730c61ceeb24ed5966ab457cb79989320d4ed7)
(br 142
(k 7 11 0x8b94a4c99b3c6299e7b856d0ec51ee49ca60ec303ba0ec54c9861365096e61bdc50936cf27a24e362bc9383b1682ab15e6185bb2c4ed9650b0dee28293282ab156378afa088750b0d8a1433b53c3c15649b146298ef713e49a9e7649caf049ceec50be4fd373b8f6f7b5a84539ef3b61849a9cc34ed9ed3)
(k 7 12 0x41eb2528f7b5b0cb70f70f7591ee81a4d865bce424cf73791615e819ee7715e255ef0761d1cd70f733cc54c86ba942858e91a08a518a509ef3912a628771ef0750d1d86ab19e294930a193dac49c1d8629cab33c4a942c31bc32e4e8fa76939cb4c24d9615e0f29929e769308b52aad8a27641d42a75b8a332cb75aca10d3498a17b904538a7255ee12a8d579a65341d870f)))))
(br 102
(br 80
(k 7 12 0x3d951225264fcec8713e44c5c618ff4389f14e0fc695aa4cc39d84fa262f1f14143a47151518eab24998e24cb593faca1d870b10e499234f824eaf5114149986898eb3c2d6870c78599e6f16b37b0c4594e61a4e3a21d3e24c49b0e1f29)
(br 160
(k 7 12 0x1031fecb12381859a1c9f146c38fa242ccd31a6c38fa9c46d3321e9f9a68dc7d1530859e473315a6ba1e9f9a68dc7c91c54e213f55d06699865293069a6681d5d398e8b54f9232ddae186699dcabc0c4fd1b26ed330a4d5acf)
(k 7 13 0x85d644fcd38fa164cd9f1d4a44ec9da16ad216d7ac84cd3f8f8939da9c9fa669dc2c99a76cf8e861a0c186d39d89399c74d79490b1268b8618f6a733cb724e46ad12616f3b85a2ed70cf9388fa9ccf9f90b33c539a71f9d90b0c34ca4c5b926cf08f10cd38f89949a9e671d38d444cab234e5233d2342c67a161069963cec6ba1f2949894a4d9731)))
(br 138
(k 6 9 0xcb2847928c478cb2dccf3cab42d537a88679e45599ea5a0b5c91891d055a2853150429d871f9cbfc5655a295594c5af0b0afa585bd2c5ba8daf29)
(br 168
(br 103
(k 6 10 0xb3a8428546254a161821a856e1c4cb0c32d546a11869525c745196a9f14691ab22545ba1c91a8e3aad16a2b4f24388fad546d7)
(k 7 13 0x276919fec72dc0f52a1dc8751b0c4ed8e5b89528c41a8269a1d86075265866396e9528e467f8b730c20d86870a161a8e529313b43856c8cff6381bd1f8ea52871076994295292508d38fa8d864ec43946b5266a15ba9c0a39fad451c5d338e84a9471d568a59e4876b8b514ead1265396ad7638a114e4a8950b729e7ea350c74564af4392a8310e51ab5870b))
(k 6 11 0x98cfe3a569af0b27e9993151a7acf0b78b9fe2dc5bc5cff9e89da4c408539d48950b0c30d031711750a82ff8f88f9fe8ba8d3d679312861739)))))
(br 102
(br 97
(k 7 11 0x3fd2345c432726b4cc1cd1e21d471f23a5690641cee439470b0ee6387731d322250e8a89fa1cc78592731e529310b167293388ea2e874851e23e724cc41a1f3b8391d47d0b08ecfed7294290f47546a70834751e4fc8ec9c85ce4ce27d1d1ff394591d2b546cf)
(k 7 12 0x9ca82ff45c892529329d0b33c454a77fa1667926c706f21c9f8f830b2c2263ac726e91c55260b69327d1721d4e0de9921c938590b48c858d320dff39126ad2469f157116478e6a20aa8311e33a7e9328d131d67ad419d4e7f88b9fca78591522e7f91d4e6168910b4ed0687a9d0e1072676b94a2e890899d8898b833dae52a74f91f3fc4195a8ec2c4cd96506ae27c67b5ca526b3))
(br 90
(k 6 9 0x755bc2ccf22a678ad16f3985893b3c5399e8abfc8aad68dc2eb28716b499379189329dfe8b89329d238a88ecdd3923ab78584ddfe9190bacab48ba17391519f91f22f759cc759ea3)
(k 7 11 0x47ca742c5bb3c8fa528581fe8961c7c225865bc2e72850c31865bc8d4e2b4b767856b1c9cb0e17210c36998e5790a18ead919338594b43c939419bbfd0b4384ddfe91b2c938ad43e6ec32dd461417f867ab646cb0a37d8a33eadcf315))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [106, 119] [104, 122] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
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
