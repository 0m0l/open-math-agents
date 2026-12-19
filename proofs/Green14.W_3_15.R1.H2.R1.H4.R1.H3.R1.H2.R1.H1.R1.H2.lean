import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H2.R1.H1.R1.H2`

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

def rootR118 : Nat := 0xc00200000000000000000000000000
def rootB118 : Nat := 0x20000000000000000000000003ff100000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 118 ∨ x.val ∈ ([105, 119] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 ≤ x.val ∧ x.val < 118) ∨ x.val = 217 ∨ x.val ∈ ([104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 96
(br 122
(br 97
(br 83
(br 149
(k 7 12 0xcf28c4161f1120a28e2a102a306d35903578488106f0f29f20486335f28f87d4c3cd573f842a3e1e23cf311e508fb579091340c2151f0f085ab9e709484daab20a898abc4c47c16428a95711f2f848a9a3ca31476b085334db5787d14296669531315250c464213a42ce43690acd106378d643aa61ed512f8a847cbca3848a38788f11e9dcb444d0443cfa799089d2143c99234a3e0ac7)
(br 145
(k 6 9 0x64c343ab55124e96c147393aa1e809926b25e51901152ad4e854ab50f3261a0fb216aa6c3e88121498a1a89298909e4819b51eab)
(br 137
(k 5 7 0x4452508f5dc852f084d1d5623d76471090cf21a3921569575dd2c92840d5c8f96a5ec9)
(k 7 12 0x14227279b1cfa1f4f38691f2108f4c61226c107314098f4b8a8832b45550656cee222069b09250d2c9c9393ce433b86cbc92a424f5217994f4f4a487d9ec86770f0a51e5e61b43c8da8f112484f2f355863d5c96a7290bceb62249b0454858e54902324db5715a3aa8c2129c9d4c935cbe9643c9ca1290cbcf323e771f))))
(br 80
(br 67
(k 7 11 0x16b0312b8885a9472308f5a9472b7cc5411f2f8994595c241ae5640e020f33721b3f79847ad49d6783e8ea7733c20d3a3ec468f210f91ab2189a1a43442a3e13331114268e434d52ad3e64bdc848aba08abb49151532d308f7153335180faa990d0d3b28b234ae230f)
(br 59
(k 7 10 0x1f255c54a32028a88fcde12cd05aa3e2a13599a3e124252dabc4c5587d798569e4559b59e1e73f08f809e7572b83cab46d1567d5d87fd5c8199acf1374fdfef30fa36aad122ac831465da3ceb210a3c24c942851aad1235506f7)
(k 7 10 0x5d906f70bb9099a20dee571064599c1763cc8436906242f32bb366e534f333c89a1495936893385d95709224837ba7c878cf2ee424ccbb89909334455f284c4c31869678eb211157ca1288a4226284af59a57a39034543ac242ee2267c846790f0db095eb366e8f)))
(br 86
(br 123
(k 6 8 0x4443fce5569d18e4e93955a8c9ca7c91a4a4beaa15311277092aa3cce63e4541e557210511e693113e88fa6f1127699ce49ca92aacbe1a9b)
(br 99
(k 6 9 0x2132f08f92888a129ca3e5644454c263f0513a1e5161a4811f4794d8b4cec34c141d4cf9c8cf819e51f2125e23c47a2a84b3e561ec3c9043b91f5f8f8a920b3920b2120a54c2422c89a0c5666a3)
(k 7 11 0x27c242814f82ed9f21479e427c84a3e262acff23c3ccdc11e799bc441768f3cb3e4257097c452140889a67217f88122633e42ffa384f9e66e33d37064d1e265188582a2c3ca6c90aed1e6713644455a1a47c26262131f829461d4a307955a7c559023c8ab3ea1a9b0513a90226c7b2ecd2448473ca3e4277)))
(br 99
(k 7 10 0xfaa92d49da6609e828f2a98fa0c998a940c548b53cd2e3f0109caa41e4d2b58fb24a3851d349c946bd22a92a1c54a7305999114e52d486770f087448909f488a4297a04aaa1d524152f027cbe62224c947a1d6a55c3e8d76b5591516a3cc8490c44409163fc254b2b)
(br 123
(k 5 7 0x6aaa45292121b3354a0c919399d8aac8c86ccd0f0f14a4095644d116a92f86a7c8693abb)
(br 67
(k 7 10 0xfb218882d51f472aa2d51f378acac9087d88a1a4345911e86a7e2b23246434da90880a3d6b032ce13a6aaa44faac47ad68e2a486ad5931304ed56721ad4d95847dbe762768f9b9234de661e681139444f679aac89aaa9d0892757a5aa3e8f0f)
(k 7 9 0x1ec5d99af327c878512ae428999a8f09f324bb47852b3c5a9765d908bb2a59b3716a4154a43d7a4cd137f890c4daa48513354212515297a8fa381fca2a516a5d04c642f34f9e42f53ecd9b99c5188f434368fe41513abaad0a0ab9bd1e1fd56795a95517a3690b1f43479a1a3cd02559f55277)))))))
(br 79
(br 141
(br 67
(k 7 11 0xa71dca3113ad8ae53cd49bc4486a1e564a1556120799ea9c4c6b2a121a80b169a0fe5658a485433788bcc5992d4c5394d49c9354e6867fb3a4eff26296a725987f658c940ca195311152648f30114f399e887ce496be44ce5a9e8799cc059a1e4a9514878ff430f34f90c8c4b428d1190a5c5ac9eb618a599969799888b552d0f94468a5ac9d4e25d151677ccb4539664db54ff2f)
(br 102
(k 7 11 0x20284bcc404f996bfc131425e69b2b89195e7a314a13bcdc91831cbc318ea39c8d661dc570eebb508890ca4065a751fe9962a5c3c90920345369393e52242479932c551c9c355554b484d5c31c9e5e1cc9b49e46a7)
(br 81
(k 6 8 0x113131b4a5aff18aa921a21a7956889265662ac44aaa969d49962a5c4188327289629092b444b16b629aa9b163f27)
(br 60
(k 7 11 0x80a233d2be79c8440de69184dd64a92ee2226e7a16a3f9851197cdc48e7a2aa6d15e5f271527ca224462622275222f3266420ff1115f1fef32aeb3215692365a5c9c8739aa468991103b1ce2280bcc4dc8e7a4448993639d6439aa65ea7)
(k 6 15 0x3fcaa87cd54c953cbc2852e29d032d250a5ed62641d52ea15d8d512e939391cd275398c02fccc915995a9749ca79c89988888a9df35597884cd496a6aff1426494e446aa96cbe265d)))))
(br 149
(br 106
(k 6 8 0xaca82a190c0c539f2314a0a8643130592a4790cf3c952a190c4489946439ee21ccd3dd4244cf721c91b354f0f)
(br 85
(k 7 12 0x10f21e84a6e21f4151caba4f113cc84658ee224ac9e4c95389b1dc648f2a7368478e6a714e9b4c8a92658b051426283bd1ca747c4c2b4c54b8ad3151f18acf93a8c628aab2ca1316b632cf33f94f57c848f2f353913484a4c550922a93c468e8704d8e70949482a1f39b794754eb2424a3c8552f7)
(br 78
(k 6 10 0x10544416ed6516460b705a986f1f33531a3c88a731f22a4be2219a9982cc48896a48418c7bd4cbe5548f34ce60aad127486224452124e43ce60acb)
(br 155
(k 6 8 0x111109444cacb22a7bab4aba5e19b09485e64251125e79c84caa12221e697c2443c44ca1e7092431139b148a89933e42223474cccf43933115426a6bb33d9a45431c25ee8f)
(br 162
(k 7 11 0x55c33627472424be2a84a1f6b0a324e53b34f7878f7848cd1370f036b260298a732782d4c4568e21d1353915272cd7bc8c4254229d1e6290597909416a63dd15273059181e4a953c1509799cc8aa268490e44e9a3e47cc55096793921213653c3e735382939425e681)
(k 7 11 0x10f24ea3099947278485dc9ca787b34ab9330be3a99b578489b2ee1e4254e26b0119a3369b31153112870916a9993333d473993c144e60a8a9050bd414bf0f84bdc979275190966911266ab89b262cb9394f0921e28e4e53ce60a2730545482c25ee81))))))
(br 101
(k 7 14 0x22a79cbd330798ae19e8e0ee3cbcd773790c0c4c99232499808a39c8ad27486a5ccd9087f147110fe29546f914a448ca3cc862a2449b867a3c860723084bcc31d4d238299a3cc44c8c86489464852f28b531394468a48886cd54626e4323ad9454551109d1e55721a39051b49109d79c85761395164627331a9c1441440b36a70910e4bd7a54c20469a9ce4c982c366727)
(br 93
(br 137
(k 6 9 0x21a4d9332ad422224cc6da6c9d1ecf25a90a66ff07ca2345938f992814275b0a3cff116478f69d2ae4347)
(k 7 11 0x3fc4d54150936f390c0c4868e485e653e870f0f39b83cd7f1520a9b905a3c85ff3314247921a385fc85fe26b0d414bf1054ed1c2649b23e0aff999211414450abf21e55d1e8621a6689b828cd0993dafe1e4351136a14629437b99a9128a21a84d0d22495311524cd0e0a4e5152670966a3ea614150d43211314d98b050ff50b35e727))
(br 85
(br 137
(k 6 11 0x5054747c2074390cd429e9ea19214568f252222a61e8aa432312e25ca99095f84cb421489514b5112a3a69255ae6a35451d0e82286f928a51537119190924284d0c36a8aa91695262290b568f27)
(br 145
(k 7 12 0x1032aa2a51f0f21e79112202892a4a19528f438d550cf32105a8dac92665a324a949c939530f80898a8b27889439089b2035550c49d4e399044d9e450eaa478f2879cc142a58aa30892662223c88a44a31370f9c921137395492143c4dc45aaf7)
(k 7 9 0x1098283b9e6431f096a434743c3c1cc2b9e60a224795194750847c14a3109a3a1d8b270a1c861e414a31424d90f1cd4e798f8570898294626cf31f20284a421ce0aa793bcc43cb5c9c87a3e799e8b993623e87270a9cb66211f4384c7e0a47c929225ac9dee282790996aa83271fe79cdc21c9b47859b56d7470773c99e1e45991e87a3d0e4303)))
(br 77
(br 121
(k 7 10 0x1234cc9ec9c88cdc9793791a4f5510919e2bc8490c466ea110540d1597a6640e4628b053349099b6b3564f3103fd6b39554ba48453d149b99453952813fcd53c899272a966c7c91a5e5aca4a94678fe539e452aa6430d)
(br 145
(br 181
(k 6 10 0x649f30d12215d6a33cbda2c44549124c8cd67c8415c525219994e79548892728713279334cf1513347a1b0f21e8a854a3ca117f4535622f7)
(k 7 11 0x204653dc88d6cff14e939eed50e67f921869aa1cc9bbfc44d214cb56f62b6b3bfc44d32d5bf99c8aa6645521514d5a38bf33493c16a63fcd5ad9ec414fe4dcff4393153881a2b373fc4cb54ce355ee242671aa86c9cf7adcbc29a406ab271124c59221f259cd1e0a1279cc1451e4b0f6690f2629cc14a39394866f117b833b3436836dbd3330888a1f470f992a7288dbcae67a1c90899354a988bdef68f))
(br 137
(k 6 12 0xff1fe49c67933216ad1c538d522a4454993c36b72f2661fe679790d354ffad9ec87a42121548c267a3d0d242d53fe6617a67a3d0d2aa1ed9ed5939454351549e5f6b)
(k 7 12 0x43d213dcdcd511f82a42ff0cd8fa2a12e432f12f264f22657e23e98a642251ebd66898c9c336631f82d4c0f70f45505479aa19a8f415154359e2fc84a2a17a8f87b3419b578f89cc3480a628f93c16a613321054c86ae2d3314955b93c15fe23f09454939ef0d9784091f27097af45f9f2cf93c3466a1a23e4b0f25e3fd0e33cf266c56d733))))
(br 69
(br 181
(k 7 11 0x4dc3e543338abfc8aa4303087909e70f10f4868e21cae44442c359e43486cd433d4d86c26660a16ac850926a97c360629c7f9aaa11aac579c9c9099a5692721d8a24ecf5f92753c8c568a124ead2b8ff9990f49d2f53927454a2c443351f091fe21c996ac84a0c968f13)
(k 7 11 0x25e9941433b3d0f0878abfca3a5e47c4c90f157fccc1ccff8fa664251597bcc8894582a2a29c878789ba87157fc8c90a664265e29e471310d425350f7119390f1ab031ab27088c9e8a445216ac4e8e4dcd5090a730593c344b5aa4261b139785aa67154843e62a90a8489a2a49e0a1d50590ab5fe2a48910e1d4c5274d233ca332afc1e54aad0c22b8cf1d912a12228692797a9e475b))
(br 181
(k 7 10 0x12f20687c8c3290d5683699444932d550850b546562c9c425219385fc9c43c861e4546a9ff218187f9aa4ec844e8a16ac9e2747091c3d0e4d5150f99ac349b9023351f0993850c55fe23d553fc2a51e7f93a485ab4789ccc48622849550b25a50b4386927819214cc4d5115561a6ac9e26cf26623cb39784e91e87918204d52cc449bc244d511426aa446d30d938a0c9c4793a6ad1c4793a6ac8e26f7)
(br 98
(k 6 8 0xa3a5e7fc843b90e4b911415ef2320a7b8e67fc7c8289a1aaa2c4509aa87521d0552c9c49e4649e8e4bd23869217f92351dab13)
(k 7 11 0x1c46506d529642fa4e0d3054e9217f899a04ff2c817e668120a9d20282a42ff8f82fccc40c3c898812164ecf10554a744bd2121ef70f32726a97867a0c4cbe8986ab42250e43489a75eeb319a2f8994cd0e4cc6d528a2c4490a8b27184e644cf721c44d7a798ca890d243b3e1a0f999c543cd13217f91148496a437521e90a6486a4289ccdaaa1))))))))))
(br 85
(br 124
(br 137
(k 6 8 0x12102bc6d924ad3b48e1e87122325662372b62a5cab92b8a92b2ee428781b5933b8da9c51543878a7649351434111f2b2eca6b259f27)
(br 144
(k 6 10 0x4bc8c29d43270ad966228ace43150e49d094554e0a19ba4f114559f2b14353e4610e7f0f2a79dc040799da9e3693aec21e862a42ccc5ad94f392ee760f28a9528709b13687adc9c56d4f93a9e470f)
(k 7 10 0xaba6f0948ca1a1b2709b23ca79592791c3c9184e54f238785dc3425e5693c544b84c9fd365093962c6e96791151399ec3e564ac3cce450b24314f34b8d84b5354e6b31b7f853c9c29d924e60218a79a5c6c2ba724b5279ec3e762229cc3c4049cc6d153cd2e4687096c0462ce63618a9722a8795891a1e1e1ac1b47d23a1acf0d610e651b47d809233ab164ea3)))
(br 106
(br 136
(k 6 10 0x792a4910f254cac57e561646d1e6031b0f228f13142794884853659a487554c9c22522f70519ef5d32a1a54847c84277558da4e873dcb20871eecf1fe76593cce4938599c843b148908543a85530f)
(k 7 12 0x8fce45091e10ea123cea2852210ea179c849387721ca7968a91429918a5091e18a50a1c8f2ccac29d329190c4c4488fd04539ef3b9c81e6731b14228683217987bcc493ce5930d09390b133dd422644cc9c0eaa14392351d1ea99089090ea715228cf744932c59cc3c518448f2450f24396451a4a6d8d8a34f61e0b29d28426ca723cca1cc751f542991321cd8a10ea78e759509e64301))
(br 61
(br 67
(k 7 10 0x49d090c793c4493a465991162ce45091144947848b39ca44485238183c9b451b1636314571ac628a347276a3c464f011124e5522c90d1f4599d889112155527d22259a38890eaa927711599414442f6227924f0912351d112baa5430f1372470fad859a39230d7276587f1530f0af2750880a129c939aca231b18e51c9d8af321e28f0f3de2644c36c6c54c3e7a1ee890a1a395e4ec9)
(br 123
(k 7 12 0x19232511a291148c9c8f884a452154e4f030c9a08a4c968f1322211faac252287992139479429127287a6ca221f2121e64856a6e731fac89b54848c4443e4288a7484a4a88c7c86a222aab4a3e3e5254f11f1f87ce4fb3b0892662240d1543e7264890a730f3255323)
(br 99
(k 7 12 0x11b4351f0cf938ff8fa8c93a3f0512214a3ea5c33e72912c851d051250d1f434f3211054e8a3a77212770548acc819051ad4793b2c96927809928782bc9d1b43ca59082a4d652d532cc9ca3a962a6a71f15264cee0a10d93a0687d24f29b05f242ff4ee3e4ec80bfe3607956a0297146828f28b2264ec5)
(br 75
(k 6 9 0x2ae7f14b211523cc04848f2910fa42b24242579387941480c8646cb0e209f4144d052c99224e9095c47a1b493cab407d909647956976152a31ce02c5)
(br 59
(k 6 9 0x2b451a246588950a743689d2ee422130f2ecc92b6264e479aa44c98a54e3f27519f441513428554e891d1c90a0b273cc264a92b8a4a6451e46a935c3cda9b)
(k 7 10 0x19f210919fe420bb9da3e7a67888cec48d031530f8288f90a6c5993640d1147c4e8e57080c8cd628b478991f0a0ce676bb0913589e26ccb3cd1e42286809e462aa4879366d02f4ae7956a460a0faad284c511636a3c908da518ad4891ca284dc04da44d054885a5055068739277019095d9f27))))))
(br 160
(br 43
(br 100
(k 5 6 0x1ee8fc243de3f0d27a7bc3c91a4a50e4e50c2ed5e5b13)
(br 132
(k 6 10 0x12128650e430f1053dd221ee244d75750d4a20a7bced1f1f14b5ad4328679a1e7a4f5371f447c7d4390862dbc47c7c7988b48cc447d0e0a245ef2724ea3927b591ea191f51eaf13)
(br 156
(k 6 11 0x7d08f7ba144383ea3dee91091ab52e47d0f435432870552c86a9d221c42f90e59479e43dcbd26f2188a0a50d37818479ef1f1e73711f438784ee967bc7e1a89)
(br 68
(k 7 11 0x23c93c443dd0593943819438990344c93c468e911059394323d230ba82c9ca5aae93a8f1390ab407d3cced6b21515298898fe43a8686287274549097b1147c3c96a2a44450ed305939431f49ba3e50c7d939e642f3)
(k 7 11 0x2949f2111f133dc1b48587a1c11ea17b923878bd0daa1196590975699647d264e21e53996a50fa9107f2c893de5494588fbcccb4b91ead2ae21e771fc87a191e49de6a19087b8f382c9c5d9e7034566279)))))
(br 34
(br 98
(k 6 8 0xbb90a1e7914390a1e89051a261e47e1b390591c46d528875090f21e8988711f4793d0c28e4e8fa1f390a393bcd1309)
(br 164
(k 5 7 0x15796c4d151ef0f21e49d46899ef0908f2c90f2ed4a2872b43c4d94ef34494312e93a8d5b21)
(k 7 12 0x2ec33cb33915a5083ec84a123d7709226c914384a2a31d218183b8def38f8872b4c98988f1dc7991ea19bc3e947a1a1e1e8913b40e4211f2118ea33de3e0f3539bc8f1464d9dc22686878788950c4390f1d4bb52cef09326275f14298852e4293887819697ba44a1a070f10349e42f3448a12244ad47a1942750a6a868993c3c4d942f38490d3dc5392747c4d926d)))
(br 98
(k 6 9 0x242974e421f39909e486851cea79c9e2225d2d3dd278992723c9ca1e1e8910a2b436a94e221c972c83aa3ca321d420fa5d30a49de64ad1f9c89ba1cc7a19d51309)
(br 164
(k 7 11 0x21e51124ad14e79976568ea711363cccb4b8909d46b3dd1e29485196754396421e1e4b626c92564960616a658f351ebab4c464e878cb2d44b8fa47a1aad9093749e2a7911364864a1ebd43884a1f2b10f3ce13272863ec84879e7154b50249d090b31eabb2121287a272d1e663a1e51c54ea89)
(k 7 10 0x3ebdca321c4090a3e8a723ca13ac242d4a38a88f2269790847a9e1e7911f9c9130faa1c855a12f1f7983e9dc8f0ea8787a244855a14a3e95a79c854e23d764dd2d11f4debea390e7d10f4344dd44d9423cc751e6a184832d0e3acac43c3c3f90ef344887285926d)))))
(br 169
(br 43
(k 7 11 0x15714244bcccb88c9c3cd6a3fc549d927496029c8639f463c04cb98c6c47d23818c78d88923c8190a325529b87853c6d0f3ccf408f808759ccb64623c7988f80cb44ed1f098f891314a72762fa3c2255248c8f9ca6e1e29c809529b0e63cd4e4da44a19e665a24a1943889439c89b0f22f6724ca46021926d246628f93c1449d964ec514fa48c9d1ef7)
(k 7 9 0x2454e3bcc464a723bc344c5391dcc78dc0493a1e49e12a32464b463c263e23d0908f26d4e62ce61e0de4c53953a443b8de4c50936a6c929358484131672246628f93c1495a4e988892469da4e8f21a87a4672f7))
(br 67
(k 7 11 0x10911f39047c860611e84ced23112a5c464e0b5449532308f449533b8dc044e943849596042c9228f448910d63e91e899c82a9c4509f44d859479b5530f06b17512328892a4da284fa284a9aabcc50cf393a362029c9f646c9)
(br 123
(k 6 8 0x64927a5890c3c87ce676326467d1924ee121f672911392a4889927d91843d3254c848fc2448ce6768f)
(k 7 11 0x152711362a46d4c9f43253923f093ea44819019383ea02f38da1e890da3891b3cd12224e623d4a2d65d9f48d87d79c444c9121f481b1d2249d1f471228084c9f48923e1e2248f50c8cd61dc489427d142bb2ec84878a191f47242f311f3b8f9219188f2645691e910c61dc809aed64ec369234347a264f05))))))))
(br 103
(br 77
(br 82
(k 7 10 0x10d25e79c542ecf3b48d551879638c78a92f1e4997bc443562289a1a4dcc711ef713788a2686d24d2354ff4c863aaf4118e86cbc959e6d53cc8479a5624289946ad2ed2ba090528ea626e63cac868e6ad0e686bce5f09)
(br 86
(k 7 11 0x18ea344d0521a84bdc435ee649bc519ee9090d3c8a3115519ef55414799c9925043ecbe12811058f82b98f2f8a8869e486a030518e86a8e4e11e691644358e79908a3c84b3a8f0914d5261b278992f0591f6924e52186a133b1394861b3344dee7b)
(br 80
(k 6 8 0xf71dc7b9b47993351a1c5d91e2272d485157f9aa9905d888c9869ee2645da56f98a8bb1e70d03fcccd20cd999fcca36a3e12bd)
(k 7 12 0x3e4899a4354c78f90d25715102639aa3261b27b58c947c349ab2bab86d484c721235532911094098e86b265e21281274d522a90c35e6a715331c9d938c7274d5959111ab133e83db1e3e1133944e1a1f3130fa6ac444b89763c25220d588aa7271331f1ab238083c91284a048693a6aa9c97a1c7f93a6ac9de6a3))))
(br 83
(br 69
(k 7 12 0x16334993234ec52539244f3349f29d256939231098f9ce82485114265e7c9231e7274bd0e23ec9079d264f1145495a3f0940d142133b8f8c940484ceca49025293134bce4e0972f204a5115486224be121929cc9e0a6995b1c2833b9c890cede621c7d64c349593b4ac44d2e4e49e1ad5)
(br 149
(k 6 9 0x105a9c9c4292166893c26a66d09d9a612455f224e49cd70914715a9a042d8d2455137ca740d625cbcea2124b4090952812e234b22b2f414478d72134b1c1221a5432188851922f94b4a5c8626d5)
(k 7 9 0xd54c8999c9d4409396387cc4daa91226c921a435039183a9ce3ef320a8a9278482270948a068a47d2763893c4428e9990c4dab4b23e8994923f0944d022431144daa107212430963864c9c2052e439129cc861a48489c244ea1a63c0cb73b)))
(br 86
(br 93
(k 6 8 0x212831fe912744452134915485fe5047b86a5c0e7213dc50e0a7b83ec36267b2c842522424d2f71e57a8f)
(k 7 12 0x9081f5023496e568f1fe092909a61a4bd8e31e569706924e6327450553939097ba0412e5e113110eb09a08a0c2479897112430534b1e56a303cc9c49e22869117bced1e18f27484869ff3313942511938999a6435b11f203276391f18b2f39850c85ff4b139868793de2211f2f848489642c9e4299066990cecac869a4834c361251593134b92712e93bfc9d20422b4f97a3e2127d2aaa08f34393b1d467b))
(br 80
(br 93
(k 6 9 0x1e70903dc4df29d0ea4259a28e7b89909264a1a267b14190a22849a5ee8f1213e62a89bfc243272273322649e127d3d9414254b0d)
(k 7 11 0x63047c84d59590d799ac1e46abce428b0cd1d84ecad062128acdd0d1f2ff257453594522284a2b3707d649e70d3daf407590bccd61e65b121799ad0e24f0103aa5e42f33d8d545afc7ca2284893c44f9426aa1aa9a87ba9c9d238091f25c45a1c6ac9de61a47b9d4872227ca748992788b5656a3))
(k 7 10 0x9581a64f1143435c251621355212639ab2b4ba944255395a1a2434b7f897222f71224488943517276a882a233912e1ec6993c243cc43cae124e4f352d2b88a247984bc2656a563a8c4ed063fd1625e7ca0c4c881a228b349f2bb4e8328d60d63da04fa99518485aa8313735506445091fe4dd2e43c85e66b1372b8fe59490a1b414baed4abf)))))
(br 121
(br 106
(k 7 11 0x638ee4392150a8c90844932a398a6c4d97e0d6a512335afc4b97ea190c0c43877242264db1b519210b4ced0e9ca7a2769990c6d4f01021d8aa30d243a9e7249c50afc9c952a790c3c326620871129b8da8c43ca33246495244a1e36a79c8791ac1e54a1e5529b152a127254a9e430d)
(br 100
(k 7 10 0x4152ead1094c636174878690f46d76a113140c35c242b52f0d9788123eff4360a46c0e23ece4aea96688695cb543a6c26305424a9c3d0243d8e40434a1c84a033d26213d35936132f8d90f2731f2724387d9ec6c8483590f090fb398dcbe1aa7)
(br 94
(k 7 10 0x23666a842367f888a131b3fe4e7750a8c3c91b1ed4621b415160a0f282a5ea511563a1aad6590d455115041ae132f21a7fa8c2662bc6e12cd50a5c668cd454ce27255d5393a8c878a93fc8fa635393c148da1e8a850c6c8184b34ee0693287b50502a324f052368aa12cd1122a6720ae40934a584cbd2e9b)
(br 82
(br 132
(k 7 10 0x10d5393635845b1e0a31d4626f215f9a4484bf0ca879ba1a27aaca5c878d90531443b2cbf639ec9b850a5c90a9e362fc3f8d697296872364d8a6c6cd60a11d92e96a7868a314e5f8d62926b65a5c5f9331ad968714e35a2d8f2f)
(k 7 13 0x29c29e3f050690c72f5398e4389b7fc6c8dc343f9462fd8f1510d5388b6384ed2f0d116c72593731c9b98f0f2770d1163fbfeca10e19650a64a9197494bc8c2fcca5089721d0d31eef3b1039b9fe63d1cf60c69731c82a1aa7053d261a32ca76392c63c9c525fe86a8e5f2117e51851c6c6394682c9c51c549b8978688b638c70a13f97f37b2c84d243443a1e1e4a190cdcc712e638a143c6cf711))
(br 61
(k 5 7 0x1f5365faa43fd7e1dc87236ff62a8c889760fa66a5c878d88acc43a9595dc85fea1)
(k 7 10 0x11f49d212236f121818bb8785a9432188cdc2d53648436cf54f1b0fe335364557e20b2747d0f21e4c53d3cc6d4f531364b90e16b215f890afc43d5335976a74e83b90ea30c69710e9b1214d4f2a78d9394c451c7c28e631b4544d97f217f9a45a9fe82a2a40c5086d53c6d159893714f1b13621c9b5f8a126d46ff909371421941b4c6a153c6e132f))))))
(br 127
(br 100
(k 7 11 0x26d532d4e459cc44b89731d661332f02bad663054dc7c4384dce63e09cccc574dcbc23d5a15d334da630513650a1e4f0d0879285da8443a6e5b1309b638cd0cd7ccb466ce5314b89c96a9b136a125a9c83fcb53930acd0f1b)
(br 76
(k 7 11 0x59c8420a51a5f1f25f1b9889b28cb390a441f277518a31f2b54d83ac844cd465ac557e2fc909464bd229721d67390bf46e625ac4b49d1b0bf25c96939ee4211f3346c8a83392e4b90c4df2bb152938ae28ca93d84d89b96c149c9aa49cf6a38f9230b3296a3829ecf9356421273b92ea31f2870a3438a14bc863701)
(br 94
(k 7 12 0x46c890a1414d2bb20a33434cc63701136518a5a1c65a3626c4bab51ba5a8c51966cd26705348a5a2a8711b59b344dc14ae12e43acc339052b91543a6e5f3909728c599365aa1c5d8a39cc96364e449d1e3faee2af9)
(k 7 12 0x5244551b31a0a4557ebb15aa39761364b91626cd222c9b3cab45052ebba48bb54c8432e2a236cb489134849dafd76f915216721508f90a17ca8d2210e8da8c21c978dace7228c26d0e1428759c6e02d5))))
(br 67
(br 151
(br 100
(k 6 9 0x8d98e86a6c8489c86ba29f61a0fb0d63aa43e6264c61a44c49e1a32a6c8f84a8443636057a2a370989851613132131b9eacc4268a6a85ac9e1a12c2a4970d4f4424da5ac9e36a7)
(k 7 11 0x309471b8abe429e4e18e6b1f254a9e364edef1111b7ca443e62a9091e2269ba29119b89b1964da958e44c486b6a5c45ab4721212e54a125562b119b89b1424d9ac7f29e3642454c448aa2232cc584a958e06b29e37116acac8a87cad66e0f951a9d3316696a445996636155418518895aa3cc70b544c34ce9b111a2a1a1f636b35e82969da454e54c342ccaaa9e362a441922a79dc45ab39))
(br 145
(br 124
(k 6 10 0x2748acdc8785565a1e459ad6734b25aaec86031b0cb8aa224891595890c6e1ea52362748f518a521a47a8d960999cc6d6643d0119c8f27536bd0525368f87a1a33636c9)
(k 7 11 0x2d45994e911364ea370f26e2969fc86370112187a944150d989372629ec6e02a4b240b2bf32d3a45454c45019b91143d018d9050b581a1e26ccb82ce44e9398dc057a11f0520a86cc48dc041ad524d90d23d4f49649a49b90f14659c063621e828654cce426637010fa8088f54c457a48487c454a0574daa43a90543e8a4063686acd927b1365194226ca39c8cb4ad0f21a795294511f0f4359341))
(br 106
(k 7 10 0x10340493c3c89a1a17e4d9e622222bf8792744d0d46d0f7ca9488895c4542639131131143536a90a99082a4a1a38eb218189b8d8a125a1d642a987acc2464e868c94b5218990d1528f878f915586ce50f0c532891226d2484f950939aac049a9f2869664e5025493136b2636a7)
(br 124
(k 7 11 0x23d365f94e14ac7848c986c9c90c4c529024ea1a27493a957e5994e29a2d539a3a669b29d1e07b5f936a563c3c52883509960ff0f2ab012663fb25362024cd936731d6643c91404a50a98999a93b254f1b)
(k 7 12 0x14332c9d24e90a1e8f22284a7287a031b080a6e4e4e5018daf4898a79389b1fca78db243dd1e4ea360f788a1a50c9c3fc6d7a44d1b64887c848dc242fe1f11529ec5ac2b94e8f2960614b2784a1a42463ce4436129cc9d2187829d0709207392429cc3c26ca12a4ae14e1b56a574cc0431e663f94ec98dd949c8894d90950890cad0f0c795a1e7924e136c795a1f095288f43489acca121a47a9d9341)))))
(br 61
(br 145
(k 7 12 0x1f536a911e2a68f7bacc4889b8793a27226e03278da8c23d2214623c971a47990d255a096c9cf72a51e9b13686afe1ea50f7598f70a1328a94093a774d8770d665c9c2a53688bdd1e3e454ce450c0423d0da4ab52ebd03ac85034468e1eea940e721dc50afcb387890acc1424da664ea380b5421a51626a12b52e44c80b343fab4435059988f15e1ea94d88f3dd66c9)
(br 100
(k 6 11 0x7f21a2630d93a5c8488d87d4787d86ccc3eb1d36a921286817a8295e663fc352e44d092130547893c35051164d91f0963ab4898ce7b84dd353b4158eb3)
(k 7 11 0x212c7093b1e134d0794b97e0f27bc450963cec47d0d63c143aa0a152f71d50588888a2a757cd546385f98f09a6863c260b47093b2d1e4dd7e3e4142978dc46aa2fc7bacc8da8e72991f21225192799a5c4db1d06226b31094898e9ba3819d8e54a6c3388f7bace720baa08f249c9b17d470d41449ca3a088f31d4582c244b91f26d8e49c4b936f7a4c455abd)))
(br 106
(k 5 7 0x539445398c242a7878a728e227521ea50b390853be459c861e11b90a9c4d91b93a8e0299)
(k 7 13 0xb54d9968f2aa3c8a332eee29d1e694bc8791ef9080afd4652d2b53966658b529c3e56a66a3d3753051c064e202b34b8f927290a227ca4426cae7cc3c2b9f30153c6ca0a3624f1143c87c369241443d4e5f9964da371121e8dc853243c4dc85522571546d0d14f0f7ca9428a86a36ad4b88f0869f5014bb2d4623c46e72809f297598a9225412024e60a69122938cf2f14547a22f70fa3f86b47be536bd))))))))))
(br 98
(br 102
(br 79
(br 141
(k 7 14 0xf911aa0c2501044d041de8293d4c39cbe12808777f8fd10646c05e71f1761235553880a12f39b83dd5e4f032524a5fa7c88914a4cd549eaaa658483bd55fe1294890a652527ca3602cb129486060ef55485fe0a39389121473a7a4329106a980cb47e8164e6999083baa60216d4d1fa2147312b369a6035d07b16c73ab9fe87cd41de032108936aa6525648bcc4aeaab290e608a693b913410ee95cd612a1)
(br 127
(k 7 10 0x49d218490a2148ba42779695b24347819274051342489ab721509ec14932c5d13968a3a4e9bc860645c949332122e90c2542bb2521fa44ca63e4a4fd2472d8b87f22e891dd2324e3b93733c0e424dd4f1dc93a3e9ba2612cb)
(br 148
(br 101
(k 6 9 0x1171fa81a1242450bf62f7706515e2e84a1c25e4684852d3d7ea12809962f4f2422260a0caa3848909960327)
(k 7 11 0x405090655dc3c7c9fa898851e61e66542aee1f491435364253dfa8992744c2d8c6258e72b848652ae4787779aee1ea12124262644c93a12416267bad8484cb094069645c79c3c97c4d772d0fd29709404f345890994486127395c7c5da6e12353a2c7b4ace61dc9b97c3ba5673bb8a727a19cca19d13478992114dad9ec484ca1267a5faee4f03))
(k 7 11 0x25a32e0a4be07211014252bbb905b1c7d0f10543ec723049d9739829278091f49e135325679a2e3f4f98992345c9c8857caee1f45099404919234cc86063e458ca190bf62e54c4ca2e79aee1e22465aa72b087a3a5e2ec34a2cb59ed1f1e72d32e2e651ce1337))))
(br 103
(k 7 10 0x1e7091e61ee03293fc95884cad4221c84a06835fa9420a814587c88dc04f6772852ea911e8d91b7f88923cff46e3e3cc0f7299087b21e370110e478f37fa370950a8c48d1320691a2c425173b206829574e6132b47884a0755206912133921281cad019493906381869849f32b12da99f225a9d9a4f943c0636a7)
(k 7 12 0x1e62edfebf0ee0d641ca4ff5faa42fc7c9dc3ba44a4bcdfea313bb0a5246e2e21e7cc6d0ea721e7f9e69588f22ea72121070996afcd229e060b9a9ebb948f30febb849948490e79cac3ccfe45d093ccf643d0ebf508ff20a2572f8492b8ba5c2067fca4f9424ca41497c26568f65a9420a19c918ba5d020778ba5c244eea71664f4849f26553996878d84050e244eea3082a767780a5dfeb1)))
(br 127
(br 86
(br 132
(k 7 11 0xa34bcb12928d89dac63e47e5f450a323cab4dc51d264e19ea30b33d99705146ab8fd04aa8ab479769b8a34ecab32cbb8b8b18dcd48289d9ed7e0a91de971f32d47290913d81ceaeab46c559633b3b8a3a775d4d549818ab295421629127d9721)
(k 7 10 0x153250d3350f228cd34946c5291e41556197052fd3e2971f32d4625d2f44c9a952a38d89f5d4294b34692ec72ba9181832d4645205fb2911a3d87947897077aca355614329142a94f81fd9611e234f31f3baacfa25ca312eb14889711a32d3f29142659e54b21))
(br 95
(k 7 10 0x3e5130ee21d43211464b82d676992a4929aaa143c042861245d46f3017e128508bccd4734cb4ad8a50c254a4e6999a84f6525210d252cb5f69f0484c621a84a427b50a952e26484a524ca843cce61cc6d19cd28d0d281a0445cd284a153ebb)
(br 68
(k 7 11 0xc74cacc52e4284a8c21d214251a44e82ab0cf5188710a9758a440b09d4ef1f32d4658882ac493a8cd22363b8b72d156a10ce424c228e4ecb43a7c49c658b7315890508296e5a658fd50a1d5607dc5e92253278f9a443a84157315264e25b3121349a59dd46f3)
(br 59
(k 7 12 0x849ed62971094392112546e428d24249d1b35a1c2c4909e63e7d808990794a509a5a0a8d79aac424694c90e1214b4fa99286999562ae968d99687808877986947c25e12b124265a3e9948a8c8f96f0f655997274388710e990d21152128efb129484eb4b8fa4546132505e6910cb93a1d62296910fb949a494843a066221c9190a642c4f6559970926610f4355e5247aa60a9f)
(br 167
(br 50
(k 6 8 0xb30fe2358eab090b2d8ea307ca8479a355632d46871215d858c04bb4286b4041ed4abb50a5c90858a1490aee2e44c96c5c5099681c84ce2852e4b4558f98da848da1290b2d0e9f)
(k 7 10 0x28c559660c6a52ad767f0909f44a5e68d558992a4cb51b1c12242cb62e21254cb50332ce244d2150a7c2cc2ce369f2ae5a0ab96a7d4251cf3147012128da7d9687156234915188515651b2d0e21c828851472d8b88db2d0e714f86b2c49f2ec58a152e53))
(br 50
(br 185
(k 7 12 0x10f492af3546d2d10e21d3e5d91b9abe482897588c725d464d52d0a33d95665c9d1b43c24479663e48d559014b897518910cb51c04f34392744c349743d92ea30a132e4e3cc50c0636874fca41429728d2223443a8c9780851d46a52449916c93b2c4ba849ba8f034f88f26e93a7c50a5d7721)
(k 7 9 0x96a65013e45d9664f881a7c81a5e0a19679a031b43865a1c50a5d472913e14b4fc7e0a4c52d4bd4b25d4616665c5c94a631b43c24a5a0626497808730ea4c9429740d3e27c4fc2427e0665a65222649112e4f89e65a957721))
(k 6 10 0x176992445da9446a7c5588f25c8fc254a2cc90a3d3245ccb1fa52e4211b4b84c7d034fc14559032153e4bac432d3e23cd248a8c1472d3491b4250a2cc4064296c8ca5c5c4ed3f80c6d9687)))))))
(br 132
(br 67
(br 85
(br 121
(k 5 9 0x549431b07d968ee4299610a7f50c5c8da5220b5b96c3c1aca73b90f429421ad9727)
(k 7 11 0x12925a3de23132024e50165a231b10a50a22444a123eb6214a0cb4a118f113588510aa116242c454f2b085286864b61e2843ac46262152d286a144657470fa27d12968fd28d1b1472b50cee428aac4cacc6c44a8e53d0ca35094b256f765c5c1148d28af91f2599588949c478b2850892ba26589eea9878aca34b180844952468b32b24e54c3e0a3dc8da56448b27f256c71623aad48288f7bc3e733b))
(br 99
(k 6 10 0x3cc95cb449de62aacf8d8cf14a54962f395c44479063b869598891f4651dc975884b0ee7b11e5b5494b3b0b19ca562c4a59d9e6cb)
(br 71
(k 6 9 0x1274ac1a4a13da369592b27d972f05098e5627ca29592a6aa80a8636cf05b3185b5496624418c4595a95973b)
(br 57
(k 6 13 0x1134ac2535b2934b4ad1b8889f4289f46c8d8bf31cad42295972f11189a36cf0cb2d64e2b253a8636f314e485521558da9cb34c85397ea112b2cb2d4b3b)
(br 43
(k 7 11 0x12f45d2c5094a7b1424fbcc59cec5293e79b2c51d2f898a15ee8614788c4cf3ad92f3cc44c444faaa8087f79a86961525d4e4899d997290f3508a7284a59d8a565c343b912b984f62f5514ef38882da9e7629497a7d971b)
(k 7 11 0x27cbd332770f06d3d94345997270b3468a53d9f24453e65dbc8ba5e3cd4245d2f658a7296770d10f25f2b3cd422854a25e3da852e4453b5987b22c3ccb72b15b3d8b72d11652d5b3dc453e25ea52c4998fe9f65cdc3e52f5394616d3e2724bd147989fadab33d13e7cd56224bd962cc1b4562da9e771b))))))
(br 82
(br 101
(k 5 7 0x31cbb45c0f6ad4b91eab116f3093a0d6225c23c83a9c9d469f)
(br 80
(k 6 8 0x1763dc5c5387f23e42ab10645b3c97ab228eab33e4211eab22659642cf959ac2b4bb3d99e4ad3e1fc8f55bdc4a4f3398cf3ccfe13e56577173ccf6bf)
(br 129
(k 6 9 0x25c3da7ca4a1a8b1e6559164791b1ec8b4f9b46793e911764a5054f93d4351b6788d55c841ad2e1ad1e2b4973d856a3556c7)
(k 7 12 0x1465852b45b3c56a3654c4b95a7c28ec252459569ec5187999e28d3f5518f659595a4a4c71063993e554f7375f82ae4f49292ad2269dafc9d91327655c7d2fb18bb90cf4479561fc8b1cd8f2b19e458f75593e276835fcdc7f1115a194bb17645a9e2e2ec45a9c5192b45b1de61ac35a9c82a2c49cca5688f0e245b1e56a3678548652568f93a8cb14f894a1a9ba0c1e67331e569d89f5da357e69))))
(br 57
(br 85
(k 7 12 0x2369395c95be431c77799768d0a127ca1ab52b1423d91b46c0652143012b49f46c4fcadfa49d772101de8e8b2243ba365608daaa53030f32ed1a77112cb9393b0a94f95b29112fd8fc144ee3e93846d5ca9b2e56f70f95392e12e46ab59e53c7bd7c53cada1d1d3f13)
(br 103
(k 6 8 0x90ced1e46c2c9ed2ead0c74baa445a9644e7648636277214ca9c15a7bad8bf1ee9610a46976369f)
(k 7 14 0x40d8e31e72b311e59aec5d94ef31274bd769589911a71077248e28f8292728aa707b52e534714b24e7b2b6a597695cbcf3948abc7c9597727a9c144ca0a214a1a597654e56f7209370fda1aae3dca49591f40e0b53085538a2c455a1774f252ad2be29e532b50cbc9389392baba8453c0e5ef32e93724289a572910a828bb4ae532f04690b3795bcd7e9f)))
(br 72
(k 7 11 0x63acc5396646d47173cc4ed8e2cc8da9c4ee361dcf6978b881b1de6b11035d8bb4787b0963da14a3c0c3daee2611f2b1ec4dd0d81aedee1dc3ce830d07f1de364dd1749d9665588a9a1b2721a47e361d5969751a7c4f92f27d4e23cc77b89792744d2b34a9cd6095cb51193b1c50a5d46cf)
(k 7 12 0x4e4bb237170c751bcc29e364ec22e4ef363ac46391e0d6c723d5211b2da654e46c1ee3ec751b3c95a3644446eee772161e283379387b5045da344ad2ea39ae4218f3925aa923e8ba5c47cee65c9d4627665a06c729c2891a775891f1622a6857c91a32e832b49c95a22ab8fd8f8be87f46d253112e2a51f559ccedee1525d96c5392f0315a87a1626ab)))))
(br 82
(br 152
(k 7 10 0x3f5034151720af3574868fd958fd13e3cd07035fd242fcbb9d8fd4354218f054359648cab12241b3c4354e63bce06790cb829e68d832e571b17e34c45fa11a4f8bc7e98e4f9c45392e0cf134f88f2358f2b1062ed3ebf81ca43f45f98f03a4843c1482cb4fd408fd1970512b63c0e4299)
(br 137
(br 136
(k 7 10 0x51d2c94a5c5d92e1ee832b486aed7e7b083244489cd4e2a5464bd2ecf1761665656aac6aa8a34890c5c8f548a3c8432a367524e7ea8a90c5df21ec90c7c538bf419525e4d20f6bf50d2e529f24e5893217e55c9cb23e4591497ecac2cafd4287)
(k 7 11 0x27a9dc0c869aa21a8d99e55d04d53c8d54ca845f92b13e439aabf29e21d7f0d1aa5cc4bcee8b2150be446d2d21b2143d4227c7b8185fcb413f734acbf7c95786a84538a725d9e51d3f03a587b2ac51a7d3d117558973d87b4fab63f29))
(br 147
(br 124
(k 5 7 0x3dafc28c87a490f27cbb5f94195c4421e8a9088727caba79219589f0f643c39d150d2ca1d7ea1)
(k 7 10 0x10f4986a848292315b2f86b2c31cf64f8c73559e1ec2fa34d555c0c5099647c3890290b2e0a13e799a4a18781e4bfaba844fb2c8f9430f8684fcf4bf20a568cb9e94727e42197473cc4bab58e7b81ca44ca521e6871963dac4a3a48b128a519a55a2644398ea9063ac4a3baa43499588310241b3c5da7c86937a28990fca190946639ec63a1d7f11))
(br 124
(k 5 8 0xbf21d170978b84bb2d0e3dd7e83050a1dfa8bcac1e4bf5562ebb156439522fd770f)
(k 7 13 0x10d43d0314e638156ada5b1cbb0b2166f2436929765887d0559509e43ed0f509961ec5fb56069908f2fe06a90971fa87a1c20c9781afe9254c90b1c9ebdc2c8834ad1b97a1c9b98ebf4c8f72c48710f2b10d41afd53110bb86a1e31ca7818235563dc845598e40d4e4ad2e7182890a9c971e68312388a1a7b5f888a1e86a844860a86b2d0f29)))))
(br 137
(br 67
(br 136
(k 6 10 0xa92427b9fad50b2ab1622c8599e8fd5f82c96254cec285ab4ba3a0c2ca7a28c9744a441026aafc52dfa16485939951621a6523c93a2e52e8ed53da364b47c9522ccf48955a7c46df23547caadfb2b)
(k 7 11 0x19ea721ea9099538595595228c9f4152934cb494834a7d2b43c95a1f3b7ca149490f7c84ee4294b547caac6a8994fa5223655a7df265a7855d1c1fd569f1570f448d5292fd1494edaa5591748d3b2ae8af99592921f0d1fa87b557ea1))
(k 7 11 0x35428daa7b0f9518fd236f953847a04a946d5acf06ac0e42224a9112548b32b28246aec50512ad8882c90b2b7caac2c52e23c973d88ba0a40e4251c7545d0588a24889216aa6443d0a51e0628f0327afb5383292c7b5d8a5c449392f1f51ca53e1b48127c2b52e53c6c2654ed514e1cca34fca59e91))
(br 79
(k 6 8 0x4a43d890c0d115dbdc80a0a5092b2568b1ee2265a1c3b8f341512b1129828cf54c80bcc46ea679ca63e434d523c95994348da32a262206594c0494c3596a3)
(k 7 10 0x21c909e643a9c203354858ea31e645cf31294e5173b4381de2e7b08988a1c80bcd46d510345a7613b90b1c9da5cf60774b9ee2e28c4e48aa7798a70a728cee959131120286b2d0eb10164f6975683550e90c049092135c0c31e729492b34c154e1a49491f63c146388936c4546cf)))))))
(br 86
(br 132
(br 164
(br 88
(k 7 13 0x30c2ed361a52e2568b9dd1f1173baec972151b452260a3559f64e07d4d99426cee8d8bcd42acff45cf32f863c9c619e733a0917077a1aac95bcd1b1511a13e65a2b1740847d8e434ee8d618771567b9969b3e89d8818b9e69b25cd35514e22f1f4f917a287f25c49d969f9b893bcc45997177f89722d8e197551966518e42a361aa5)
(br 95
(k 6 9 0xf345c29d163cca1959cc428236770d398509ec4d495a5f45455768d3eb3c19f410c72f0c79d9ed2e0f665a04832153e514ff31c9d9770d468732143da5c959fd42a5)
(br 81
(k 7 11 0xcb1fe31cf618f2b23e8aa4e899ed9e25c6123e95a4f5311e6392e8d24e8ad05567d07f3486531cf64088a9a48d2059e9b22e31c81888815e863a4e4365e9b18f2b3491f1024598596a511350d392a54b979392aaa0d6d4b8f840947559dca711e4591246b1e5618e7b22c0ca777fd2c4786f1dc8b63cac508753baae4ec3)
(br 123
(k 7 12 0x1364b89b5a49aa865e7b0ea3f6962ab172f65610b2f16b86c5d369f12e1fa9725e8f5d89f15b3d9214be768f3981a61a1a5432f4db3c308970fe8d025d9647cee3e2365693d4cfa1435322e9f11123e95d5eb28ba34e6ab08faad3e1a432956850ca814d8ab28697c351a26c4da7c3baad42c3)
(k 7 11 0x142cf30c79a2297a2e8d08b26c8f61ad40633cccfa2cbcca1a6821244b976694687f19e9750a946792161895c5c95cbcc3a283dc5c136698ba7c53b0c34893d54f697b3e1a49c1ecfe4fc5ca708f25d4a50c1de87174695950e820eeb56193d5713)))))
(br 134
(br 157
(br 82
(k 6 8 0x2b9fd0f0ca4685733d43212ba4be8a32c69aa929509555151af728a46aaa30e82b111a1f485242999ed2e161319a506bf)
(k 7 12 0x8f1edeeab33c5599e2adee5fa3419d437bb0c4b9229cac4348ab2f4bfa09130f63e8d2976487b97e7709b679a51a177aace48da3e97987612a65898612e7746dc4cb4522e33c5562eab286c37b97e3248d5886798658d5424563710afc4ee345328a9aacc33248b844a2e777b97e8d2acd427a1e2849ca6aa2a35ee1ed7e04de2f71a2a6a61a345392e46d05628514e679133dd561fd133dd86b5))
(br 101
(k 6 10 0xf33fa6c8b9e6971361bc7b4b84bc5dee3fd46bd1177b9461333da5c835fa943f8aeab13628d4a9f1150fe654d8850ab9a99522122655054ab1)
(br 129
(k 6 9 0x4a42d64f3508b45448a16522165e4dd2731c61956f733e6a411863dd56156f713655b1cc22ac9b23e8b58897226ab67d7c3dc639ee5d9ee5e26a26e5ea77999e83)
(br 94
(k 6 9 0x23e46d1f5889b4cc2fa0e5e16367a5e2741042da66a2273547cb0c5c2eec32fa2994978f79ab2422f3323615d36194f65dcbe8a5166aa1)
(br 143
(k 7 9 0x27cff08522eb622e96c318621ec34288b0a12b9ed4b2909f2c458a26529ee9629a9494b4b0f7134dc5c142a325f134d8a30f6399372f8db3c3ba3645e262c4afa8c8babf4b2be8bc4d1628642d7d53878216872950542ab)
(k 7 9 0x9784da7e2e67956f70f645afc9a91aa0ac43ccf645cf70f6bf5287b9dd8645d273dd561173dccd1b14a45464a8335514f72f6788dcd47b99f2f26a4294b29065214f652ccc519297bd4c33cca5a8bf529a6aea1))))))
(br 170
(br 143
(k 7 12 0x9490489927518c728d1b2267b9475794897a29c419695d7d3e28d9e27cc305198e8b246beaba185713e732ae2f5d11e8d93b5586793e50d873382847a7cc32adee590756195614e7319d9e8b84dbfccf2ac4d8750cce69f8281d4e61ec9b8ba7cab286c37b917414339167158899bfc3ab3cc310699a2a9cc5d468104091f050b6734f88d91f3313705102478c73da8d9e2047331d86a9)
(br 80
(k 5 7 0x2562fe823dca32fe535d08f679861cceaa91566797e33d174a4ab7b867c6e2735)
(br 101
(k 5 8 0xc73dca32fc4bb24798918bac41d47d4b922ab0ea1654a46c26e671726651c9d029f)
(k 7 13 0x5047b2821ee9b2448f3db3c20536478faab11e3ea347ba26c302acd4fab107f5d9662cd22102b119f134d8679652e3dd1e6911a3e95220a3de6e1153ec5ebe45d271471b0cf4edef3720aa5cad0681bc8c31223ad748218e2ad23270ab1133a9029fafcacb31118e95847b1e4e0b53aa3c4f9868b09f2ac54a3dee23d8e8d11a61a448223c8997f2b46ebe16a9f11e63b3d0703))))
(br 128
(k 7 11 0x58cec58b2e2e1176584bace76b18d94323c469a4cb1564f92b61a86422ac9f30cc909e4ba345089746a8c7eac63f45050a069f2069db0e42b5047977378188f938a31626491a7d1569bace2e2f410ab15591f3b878c333c9f19e6193c55a1ea32fd4335)
(br 158
(br 143
(k 7 12 0x163411528d17a4085e95cb21174d95ca58e64bc845598642a0431d86a94682790a9b10ac364d144188b2b91722eb111af728d02584a09c6425e8573dcb2a507545c9b4f84f9cd9e504206275f15d5616455a0586b508b1ecab146cb244679564f9ccb0a6d021cc9713e4d95647a157a10247a7c16e8a639cc63b0d5305)
(br 89
(k 5 7 0x192bd41440e4246caeab2063dd0a25ef72fce69f1622ad33ab8578899615cc94157b17)
(br 71
(k 6 8 0x10513667956f718632461c14f742cec4687b9654a5a92f4ae0b110b5898ab25ecf7b85b82c0c0f6164aef73283d8e6f764827c572da160abd)
(k 7 11 0xc326c30d164f8216d3174da0497b1c6494a4fc6c4be8a17a65c5cf322e93b3e6e638ac8bdb4c5c64bce362228d326f27d1625e8cb2f54a2fcc70bf52c5cf62fcc708b58a9de624293d04b12342154e0aab1234ef5f26a908b25e95d560ea852068b22249d965e88b2ca953e4a44a52b20b273bcec2052141c4455a52638ca1568582af58743))))
(br 143
(br 130
(k 6 11 0x2964ed2fa29431566787f4f9463dd674b9493b3fc53d0c6799e8281296a092b12f3ba2af42367651d438180e62795e8aa54a69721)
(k 7 12 0x17a652d45e99e61c552913b468c3479035a8a104d95ce68d52c844ba2e28aa0cbd294f85b46c94a5ea084f11a739da6c8b93e4792e7b67877276a76182362e5392f3b55c4c4b9362d2a5324f64ac3dd2c4d8972f54d3e45c3dced564bca6877a2ced86f725e6793e3d95618ea96186125d4a30d395a8a511a3dd875f2362969699d062aa3))
(br 161
(k 7 11 0x17e82a7c8f28c5391e0f68f5e88528490a35562d494a148aa0a5aa430320a7baf53e73117828a34148d2265755a44a288f145408b2859d8bf13f21508bf28d216590513ef728d7aa503ac854211a3bc86763dca31ee3bc4d7ac3)
(k 7 11 0x1971516a8aa845a846ceccba2c841432f8a8679873b90bdc40ccb4f83f9213da854abf186519ee276812f5218292945423632af59e559874516a4ee8b2150cac97a3611567c6c90aac0b6bd8aca5421ec13747949032f65e9f2ad662832b187332562f667471428197b2f0f7558f76792161ced1f13))))))))
(br 97
(br 136
(br 164
(br 162
(k 7 10 0x49c3488d79c84246cf3ccd231d5213b4b93a8c26c93bccd2194b2b123e918fd11f63c3cb69084ee3ef39b9e4408bd144a1428451642355655448bd23eab11f2da429ba4f673c94b2ec19c7b4bd373b127b3942cf34837902a7136bd02b9dcf2274b2ab1123cb3cfaf7)
(k 7 11 0x18ea52d49296a43cfd18f21529e490a1e2958eb10de3d91a3487f3f4fa4864a5abdc2a8f78a858b1cb529695a8cd24845593a8aa8cfa2c4639e43ca8d4b270b5939212d60648d2949c4ec94b57b9fb131ee0d2b590897a52691e5fa47c112ab31de7274ae2b59))
(br 65
(k 6 11 0x48902f71554161a21a1fc7390a7cc72088131d626918e2ed274566e14a8ade50218f25909e4908bd92a023dc9dc9e1a8902ba7c40a9cf24150f7b8f70f74d9e58ea9)
(k 7 12 0x5743de4a90da4909ef290f7aaa0b390f794c4c2f52baa9214564b5909f4a5ee3cd3b9083caf4a90f77d9559dca43ee4b21878909ef5b2427bbeca3d2c4564b5920a1cdfa4e4a99089b7bcee3e2aa86c14164a155936f71527e90d908591529b7bcee4651523153250ff293f42a64b2189a4e57)))
(br 128
(br 130
(k 6 8 0x8f24293a9cab90d939dc6384a52244dd64ebd1521fe639e455e8b292a6422f5214a53506911677a194babd164f1f)
(k 7 13 0x13ba28a12f5472715222d034e49a9e45ea6afd5887d929a5c9d471f0a3b1ca124e63af5460d281cd4bd58c3c5391e24a5acecee49ca285d93a7ccf1dd420ee8d0a75493b3b8fb52d3e790891a4ee509921dcf335079a5827a3e77250a9509922a4939fe3ed2b11c2bd2e8a9f116c73c9d46484d53f372ac458eeff31cf2b58f8a711e9489b23d8f6d0aa4ee4a5aa460721))
(br 144
(br 129
(k 6 8 0x7d2943383b26d8e3b867b1c679766747d7c1f49b6387319d3e2447d538790f2510ea671f469479048a88b23d6a25e3dcc79dc94508f731d1b153e88b08f288b14688f33d426718e539e54b49)
(br 80
(k 6 11 0x52cbb2a419d4aa2d247d8ab7b87b2edff2511f49444cce3bd25fe9b8296f3a4bfe4e2aca4ca5ef1515647c3c8a96a33d4b0d)
(br 143
(br 84
(k 5 7 0x1fe87a1b4509b4ee1a7fc94458ff31d463dc7731d1a0eeff3cc5505)
(k 7 10 0x4964e8a9e43c9cc828a0d262b432264ed0d9c8ada867dd144153a5598f598a96c1369d1cd4e1f64f4151e14a5aa2b434093e28e4aebf1510647a8761296a189b1ee770d639a423cd2524c9a2939489131a44a4c982d1486a0a91a194b49c1cd25a5c142c8ff3c8554488f34c56b23dcff15f92c34afa1a4695f3c9410f35fa4c54fa77))
(k 6 10 0x246f71564593651d1eff0ff3e91f1328b0d07d7b94b2a5f62460a22539324a915f13e4a7d2461a09d5dbdcfb23c7dc3c31df609e5dd851f0527219e4e548cf15c7f478a51530520ac953c34d33b))))
(br 148
(br 123
(k 7 9 0x40c2f62a89d0c2a61e81844a7c40a6d7afb015cd264c4cee0cf0f0b7134fa84558a2c1513a58a34bdf6106c71dca950d2f9dc7c3b841137335ea924cc508eea39393352c3494b4d0d25ea3f4389864a340ff394bd3669272a88378cec720a44aea96770d)
(k 7 12 0xff26f15052a15025489ba3d7b0f1425e9272a4a118ebd878ff23e5e87750c9e1aa31427d94e19ca78783b8892baf415c67208a11dd470d93847820d5d3e671227710d33a9e071311381a3e0771274e9a51f3b09d47c0c39a4ea1c7e6a1f73b15534c0c93a1f1f5489caa23b8d32747c4894b49d3b63c0e1a1e4af8ae419a428c86a6d8e0ae86dd483939c57b05))
(br 156
(k 7 12 0x3fc7b858c0d56246f75ec3cac87718f4b26e3b98f1f24a9b8c7aaaf5fe4be0643c47eb2c71555e81f4f323a4d15ef1507faf5034ee4a4ee3e4d53b9391f49d462071517a9dc9e5e49d2f28a153558f86f14469069aa9ec63a364b3b7bc34959552872349463aa67623c912a6060ab31d232502c8f44548d541e53e48d0c8f5e93327f031ef3b0bb99a062147724429d06699dc9e1b05)
(k 4 6 0x136c7112a781c944be070d))))))
(br 127
(br 144
(br 164
(k 7 11 0x8988b1ec3da6ccb2ac40ebeb13ec948f9962a942286b22ec50a6cb11361e5969f3487b0773ca343bac4fb152be14c9ba595b52c3f8975899f3b3481a8b12a9e42c6770d079a5c7cee1e44fb24399233ce2a5da359625c7f0fe1fd1f3baac47c571fe969f0794db3d434508d8187f509961d4810fa40da4a395679c9ccf2c89b0f64f8aea11174f9762bb2cf249ca332c2b8731e59e3fa6c4baecd2a5)
(br 101
(k 6 8 0x51ceeb127c648a5324f61fcc74687f4f9040a337916b1638ef5f07f4d83fa6d92528671fc3c8fe692953e57)
(br 80
(k 6 9 0x3fa6c1ecea970a33488accc913d84b8a92b9ed36cf11e2ec8d3f88f9f4eeab1272a68a1d42ba6eb215c7f24a5a9598acccd29f08b27c6943652a5)
(br 129
(k 5 8 0x2945594a23c9167961468670fa775888f25c4baec63a6cd35f19231d1a23d9e19d3e41)
(br 143
(k 7 13 0x4fc04a90f64694b0cf4d4f904234794b956202792a53e1e4a94dd148288d2c602234679ec9caae4a912942c45495d362ac9f07b234b19d88d1e64a9b2a89b0f64db2444c79afaacfa1394d9461ed2eb1489dc13eb314a4f9e6a37d858a5ca327c9619ca3a4eaba72a59e6572728092719252a5de65f2268da67250fe4959e528670ae9758ced3631c3aa7c82854d364a31c979d89f3acccf669)
(k 6 9 0x8f11a9b136c921a3eaac869054352249c55ce4fab105724eb11927f31c7da1acf4d8a533d1e2ec86b3c2cd625295c868bf1e4b192ccd2e69))))))
(br 128
(k 6 8 0x1f4588cf51d0c2c5f7251254d56228afb52d471f26a2ae8a27c679a54627c695f9391569dd15630d2521e66a0ee5ea4463a66699c865c3479a871fa2c14495335191f0ef3b2f45ec95631b)
(br 148
(br 164
(k 6 11 0x21b33514c711f63c0c50a3efd09f1c5e624e1a4fe9fa1c5486cbc4cc7725e2b1307e9a53e24ecb0f69752afc9387b23465a944cd2352d36659a62aa3)
(k 7 12 0x236a52365fa273511a2a497af5431518e488a1a971f7e8cb25e34af62b050cb8ba3e0ef13142a38da060823daac0ae7f28d3334a7e6a2060af2746d96a5127a2a2a6940841226570a3478fe9f11599cbd7b5520a5197e414bf28d3e46d032068da7e6a0f69b11a2fca33db3c51a669f5493341447a8c99cbd7b2525e899462fca3414f334882c9cbd488c715daac9c5e8bd3f98e51c554b0d))
(br 156
(k 7 12 0x25ca21dd562449b5ec6c2f4fe23e659e5352f523170cb2f636a32fc4bc63ac63e0ee9131c2f666a319e99afcad8852f6672f93c345a855c7ccb2f4fe266bd9789f5f87732cbd08b8b97b332aa1a6921f5565e9fcc7588ab52c2acee2ab172928ba7ccf34c7c48c8bd2e92cb2bea584b98e999a6aabd51c5450c698a865c5c5ec56aa2769989dcccd22f5332065ed6d23278689d9435ea453340e4b05)
(k 3 3 0x2c47ec4d0d)))))
(br 137
(br 148
(br 82
(k 7 10 0x1ee4b88ac365e3ec5ebde2e7b1ee4352e50d4e24287c34f72baac7d9332ae1a3ed0d14f033dd0215c39a5cf75eb3ca487f508bd434266f75ed8443e074917aa4a1aa1a6887a6c81bec15d06a10fe81a4e87aba1ee8b1f3883c8d31f293030731fc8b2490d3ca86429f)
(k 7 12 0x1fd170aea914597b244691f242fb4342f5f628a772f6aa2a542f73d890bed0d2aa92bdcd2cf03bc3c8d504aa5068aab1521c4a921aa49e4aa07f5e9058f9c41063ea49e4929473de2aa1ac846c54d5454c963e715247ba868a22e10b6b48dee5b1f686a4a509fc3d94991c3cd29f02b92f2f1ef173d87b206812067baf59e0fe4ba348b9ee4b9ec49d0f868bd7b95d5691))
(br 136
(k 7 12 0x48497a2e5054520693a42a54f9170af5f5592f25e5b4859f0d11e4f88fbdcfd55a36909213487b33c9f1257ba42ab2cd641f5560faab92890c96b289082d153e28d215159ea919e4f92f1629199e49d3ef7a284f8939a59f45097d14f6679f44bccf93a42a586893d143f6b2a29e481a4e7ea4a24eb1a29f44861a2ca955749)
(k 7 12 0x11b40d0f19e33c9aaacfafd1352a96a19ea919e97a2c3425d92a49458b83995317117ac9178fa0645e92a54f90d294284f612ec946922529454950d34cec22f6146df62961b1f14b03679252d47d0819564a5a94a7923e50d643c8a140cfac92b2a281dd63453e825e065952d255721)))
(br 147
(br 82
(br 148
(k 7 10 0x41503146711961ec9f81c8481a0a87af47b91140c692eacb0ce519c50227c38c144785595d2299bdc3ece2a35ed549baae26663a1686878f74bc97d7465c56ab0d2425189f8790f31c478f72181833d461ed7e97d561b49)
(k 7 9 0x17a2eccf868593dd0d2b867c35067926e1e73731c25d9650aad0d3cc8463865c8c508d33b8684d91e3cd2ec72ae061ecb112ebf1e687937436422c4bf63867c354669073a289f33e6e558590b222c8ef363867a8c91a5e4bd9ec715721869e62349))
(br 72
(br 103
(k 5 7 0x92c84165ee92c4447d39446aa17b3992c144792150857242829ed8e18e47c157b01)
(k 7 11 0x25c1be2e79aec8689b21a88a0294a5e2e7995c8290d20b019184ec152109daac444ec040c6a70855d8f7779cc362e2430179ac4414f663894c14b15385557a4a63f0511720a7b85f10a6f58cee7220a429ec31d4e530d23e414f618c6f58c06ea142486224357a791398687980ac49ca22f710d166222245942894914715ec14aeab))
(br 103
(k 6 9 0x908a37bc441765e4cdee2aa7b142792726951a430d069638348f31f286422346951c04808790f34588880b1d0a56438d157a21aa321a80b1cd305)
(br 85
(k 6 9 0x3dd2920ac91e443501a287990ac41cc792153e5388f9ed8e4110a3dcfa214f79490d40442c1592571117b8c9588868f6c73dca70778787d435152474590ac4f349)
(br 79
(k 7 9 0x5548f43447ce242ca486a8a88a4221b3394bdca28a2c36d64e48796b11aa8f317afb4348aa8aa1949747b8ce24a551b92945cf321b05879494356a1e71f111a2c349490286d254e7910d4848ba04f2b1)
(k 7 10 0x9d81e68b0d88ac4408bb3eaf486a925ec8c7ba0a8794621b2f6387ba0aa92b89d20479165622430d13b2f5294861b2f24217a8f28b0d91c15927b1468290106953c8447e0294c159217a3495c32549408aea714988a4223f45809dd62f3))))))
(br 148
(k 6 12 0x1034345091e869a47e8cf31ca748e068788f943113ed0f14303908a731d0f14e63abb21869e42f50d3886943643051f682a061ee1e43d2186afc4d9564450d67847a047d91ebd434f6f7)
(k 7 10 0x8d9ee25ef746c4bcdcb20b20f72ba5d7b370bd7bc96d27916924697d74f248e1e4ddfb490979ba362ec82a5c8fb0897638a118ecb19646cc7282ab92da4f21e4ab1faa298f1143c6594212ea132cf208f6394e7308d7999e9734c3433ca7868a75589b1ecab63c0e9321)))))))
(br 80
(br 95
(br 82
(br 79
(k 7 13 0x6319e4b266979e6fb32c94915a494986a6618cf390aec3690902b985364251312d77293384de92fd1b4849271b6525243f8b93745de6bb05dd5c424e290d1d37949578b95ce68d10f4ce1a2664dcb30d446920f32eccf0d1b42ecc70f94a12850a73986107cc8cce574d9331d4338c65765a1c1b4a3bf451d5b43c3cf7292ac91743cff1ef1310e7bc365284cccc2227491fe89ccc39a15767b)
(br 44
(k 6 9 0xcf45d0f2ba6c4359e25e797f890bfc42c35e697088a42677988bc34999fa90bfc7fa1af34b9ec9587b1e64bcce6b1213f692739b9fe0d679d2479cc5aa4849dc3e1a87)
(k 7 11 0x4b90f2b13b43c3c6781fe9f29212429ce2e33c42c5e1a213493e52110b0d7faec88a1221ea7ca488cec7ea42ff1ff09a488aa13333f48aa127f212819fe6ac866227698d244390b294261af3039ca62e868f353857132ff33c3fd0d33bcd366d)))
(br 79
(br 102
(k 7 12 0x10110a1fb2107b8b9e70122b0932cdc8a86d9290f44d0a3f503454853991343cb5aae87c0407346d0c22bce9315069a4887aecdb551033f50fa484dc3d1336c94cb2907b93915424a4a4a89a388b10a309ee660f242b2cae26479034d24ca44e4a8b23444e5284a1576ff22a7e81ecb71322efd15789c0c3dc3e524cc94c3e021019499642d5)
(br 127
(k 7 10 0x21c84c9c9394b89a4224226e62995262a84d1c4c559425162d83d8b6753486a8798ecc2674dccc22f2d484909a5f62343aa1c8565833a1c3ccce39a341331398933263575165284a15365712e0753499c94a2e45de67346894d14a4a5215d33314250abb)
(k 7 12 0xeaf90ea42ca44bcb629d161f34733cf6d50a7458f70d0671cc0f6f7b6a16521ef6d1a61a55cf7514a3aae7bdb5aa246f919f11202aaca4949cc4296a485113e68a34c341ed9ed5939030fda4c44799cc1b4ae3987315d0b290da3dc6d2d6ab9e694ccd0a1a56b0d0852b912d598a6c4553642810b6b1ec42bcd3737328851ec87868f3149979e6bb1e68510d9790a43a2e79ad4e709)))
(br 103
(k 7 10 0x92c84ea972028b1763e5fe2ecff0f31ed770d849f4356564041ae42f37f82ba2a3290a4ad6af384a1c212850a34864ed5808572357612b4ce63151372bc25e69b12f849036a8819ff2107b7fa07290ff3da5f095d83d865274ff3550f15798ff242849947fa532508d90b5602cd)
(br 106
(k 7 9 0x879ec93a2e1ede69b202149137338bc04f611598a429921e7b79b34133150690d6994bc85e64cd0d0d266c8602ff0fd3d8f9525fe0b28bbf489be6564ee1e49c87a2ecd21a90bfe0222a1d49d1ae42ff046d262a87898869a498c5990b35e687)
(k 6 9 0x809e7310f606d2ba6de64047998cfd5550f090849e6852b885438852ec8abcd9b2902bc245ac841ec8da488798c55e64853316b09808670fa9722c44eaa9299a3e9ed76ff)))))
(br 77
(br 67
(br 128
(k 7 11 0x93b54196121331b10a32c24fe46d0935546263112631b4256a46d17425fb4b21e266bd1869d9291140d092065162292c3c92a8b1b3285766293c6daa2061846b1947993c441e6631b5ad643ea4a2349d3290349d6a4ad1b0ff27d2c9740c2b93b276ac841e652428948c94a64abd32844c5daacd)
(br 134
(k 7 13 0x2d49d0aed50ae3f8f749ca0cccce4cc338af2347927658a926656cae672127f978b53544cd1b49df3450f744e924ce5331059a4a524cd2746df2a5b888dbe52916a6923697a4e54d141e430be6663fa9509aaa7c99899b0e4e908c35184ce27299289dc26370f21e9d8b38a99bc85fe28e622ac3290a5a95e12f321e998998ff3584a421fccf49e8a4cc49cd23ec85aac9)
(br 146
(k 7 12 0x2ca979867ca7489a06165eed5226819297e93723cd520c24e655e90a23d3a3f54a597ccac32844df219c5b7fccc3e54afd3099e266852421237cc56667e99cae1fea5094a927c9954b151f27fa147eb34fe9f09dc6c3ec862644c4ceb31b227217f9218187d2746511732b35fac919a89a2e44d56252cd918918a999bdd870f)
(br 152
(k 7 16 0x23cd511e3f53a559aa5916a4e9aa830b62245a9851e40d1b20640e2222b297ea36351fa8d915ac88aa1281a2241164cf6d0fe5e94a2648d9a56b552b8855585a9fa42494bf51b9998433a242468f4bd1b2d8ce571fa848578d88aa9749889fcca3fc896aa7c3fcca4e9595581fcca9f1654a6abcc909218183faf612c9)
(br 170
(br 132
(k 6 9 0x7d2348da94b51334ed4a5aa3c1f4feab146679ee1144b9987fccd2724e6493f1313343cb5accdcae2228d9e7593583099a9f324fe65)
(k 7 11 0x8785ac4e363fd0f46e5a4ac8d95713065296662b8feff8abe43fe2e40cf33fe2a2f49d3544cc7f4f903649944193e69030a7cfea58981a5869d0ca8daf4cd1e63ce927c97aa587ca4328f2308b243d234bc1961e1e4695acdcaccad8611e5586b3293b0f0ca6aa8c3c8d2b59385a9847f1aa830d57ecae2711))
(br 50
(k 7 13 0xd63fbe4bd0a2cbe12889fa591333f62a454fd94a2226e7fcccfd849120d25b22c672b8ff2d697c4d09213113fa7c11f2d0c32ae27157c8ab4de122b7273365242466ca5fa425450d72788c3c669157f9174545299b0f948909465ac9e223f4a584bcc878fd43e520d63fb5642c9)
(k 7 14 0x1153544e9aa43e8a84ad438a9452992879e615ca5324f37f8bd1643f62a89a229f43cc9478851e47f5593a45c528d31328e2765679c541a68e95c45aa3511a4294a21479a95fe1122b8b530a7c5a94a42c3cc9478a521e8aa2284a1556444830a22c8d30f3253a4a489a6693834be65679c5489a5e93a57116adb46487b324f355884a2af37f9134547999321445aa7d)))))))
(br 79
(br 123
(br 61
(k 5 9 0x6511486a4a51623270ca86c24228cacd21a55a14564c25ea2ea50671645da38592262e1759ed5)
(k 7 10 0x11a4a444b0d235e832ca4d524e66925989ab234c94b4cc49d33868cd6adac949255244ccc5ab238b99c15e4e455099590d4266616c2acb62f4ce4517a2d9a43697a5ae5244d5657a384a64a889141d8b669292446623364a5791a3c84a6e212bd45e8a4953124b47109b5cac2ba6755948cf15593a63176a94b0bda5d8c5252993d561b2f))
(br 102
(k 7 13 0x2bca415c99456621aaf39086535477086354618f890995766722622667989534c66e1b4655551326a8acc68e1b5310db559395e53030ca09998a536f2b879d24c92642662b29339aa23725065a286515e4b298bbf412933db50a1dc7f8a94a296aa4c4aad64c94a4cb090798d857949174a50a4954522f1b1e68b8c94269b371498b839326aa2f64b2932844c5dab01)
(br 137
(br 139
(k 6 9 0x61214ae49d3386dac2aa6594a1a6a9271fd6b2bcbc554d51b9ec1f284a14a5949253f492c85fe16a2ec261a4b5211e498975aa67)
(k 7 11 0x4c4ae213296182669b315042da85b8aab297f90d264849867fca4cf5705b479562d48aa1f25ac885549aa514a5495150a4dae5247dbca90ca2eb54ae354294d53c8a53548329085948b57f88aa42416aa64cf470ab398309ec735e96a33daa30c5e96a613b85dc34d517729264ce122771cc4892987a148aa8a6aaaa48d2f86974af27))
(k 7 12 0x4d433c54a289998ad486a62d510910a39cc4ae22f090bb0e7158b9ab311b8ff1297f842aee130d21a81a3e4251540cae212855dcc4ce0731b8ce122bd132b52b9ab310855daab0d93cbc4a4d5338454fe770a53e5498a8a59099dfe46c8dd5d212064be2a9099c5a90d8aa43179885d9dc86a5229286a03332ee2e4c99c4551119f0d1b836aeccf2f2028696a52c864e79))))
(br 103
(br 123
(k 6 8 0x121455090ae518f6830f992a624845193b3dc96260f7252962f64f5588a129104ea1a5f27657978434da8d2651ebb)
(br 75
(k 6 9 0x1454ce4a8ac4ca3115444668cb0921290c35e622e8db352180866c9485649ec959093fc1e65f0d5d9e6a5)
(k 7 11 0x2027b11a21286b24f3404f65f25e23546234809ec6e2ac21b2f1a576a51566aa647b3fc5c456621930d938f30bd5d97479c36120f7090bb3266636923278987b234d506d3fa96424851513710b1b5d9924dde70924e8bc059a570999f22ac8f84d1e262aebb0f93251a3d8d29d0f354b56424544a637012ae2ee364787b32c259a77)))
(br 75
(k 5 7 0x3262657146f324279a94152f36a845d9b012125190966bcd7a3544350397af5927b)
(br 59
(k 7 13 0x9932426a8a95c9966bcc329921e6334f7929147b99a655e826602798f34ea8daa7b17a5a8bd3281948d1f692514a48aa1a90bcdaa454851942f62a5a9a4c210d1f9e66523d7651d57484f70915e9ec6a99af32bb0c8081ac5d436127cc3c4e90f42b262608a8aa4a2b8fe7d11a3ea74988793eb564228a3e88584c3deeab)
(k 7 11 0x5eb244cc84a3c4c489920a964c4d21246cd2b9553550f7b9ec3d8bd226294d651944ce294bd16a528db2114a5eb34aec30d651c15281d1c86a4a48a032736c84ae0f6469234ecaf0f06d3d9272ba45eeab06a99d32242a517689a64ae28c6a8d52ba648aa5284a4266a95e6166d51e6a510951a267b90f3dc94a031766af4f644c246265722a9588548bdd567f))))))
(br 149
(br 97
(br 67
(k 7 12 0x3546ab3c4dcbe9d1f28787cc550343c5ec251e11f153f50f40509a287ec550917a7ea430343d119490343d012aa32c24524cb119b819d277cc55130fd80c44afaee54c3daa6b21e28e42848d51fa87a2284d547ea1f25208fd48442a3c90bcc3aa8e92ab)
(br 83
(k 7 12 0x1d4d519c529293a9aa2c875369ac6a9dc4265e668a535642730d53b8cd3992922a87b54ce892527ca1244d0936a1e85146484cd3983a9b4d628d2112139921368a584b34c68f1154259a1d5299084254a294c6cd4787cc4d214e9152228999afd43c88c85aa83)
(br 59
(k 7 11 0xb51944fb54ab16a4787d1d55620224606cf11e6b6ac84116676a85dd5d5609f21aec6b2de6a94d93cd51f1322a13f29329aa2345ea126918d1ecd01279abe62a48602849d51e57cf322a90a02756a9091ab011d556a3)
(k 7 10 0x459069f19a8f08e798e64181d5126b1cc1ab3589a4218d9a4747c9c0d6aba4f2120288a8daa3352117c19b57948cd9b994a391399893c4d2167b553e1478acd48acbc55e529a91549d577cc4d2111a34867d24893192155d3794b341152755e26908bd24e7551845176679a46366c251e67))))
(br 102
(br 79
(br 106
(k 4 7 0x45444e5290c0c94a430f262a4bf43290b01)
(br 50
(k 6 11 0x11792c04406b23cd0134d249893751642c90734de9264915556b3092ba9097a3cd5d4843f90ebd9990129aa8ab2b0c9425d54da3f50308f4dca9d2dfa7b9e71510e5d8c625c3c7bc4e9329)
(k 7 16 0xf2870452d95318d767714a830cf2d9150214b71394a2a90c0d0f10b0122a5290b09b583dd9e5b918fd43d0114a42c26a6114539b494a12a5214c68f1297ea068082f5fb2925279c862a237012ae134ff094282f896268c32909a1b557aac254a73)))
(k 7 11 0x216529925284a9453b544e9326a82762abd2521fe12a53552ef31fa80a12274258d71b13b274b88f46d411fa84cbd4e43d0123709518a4a1e3ce02a31177ea1e80a9daa87094aee2a7d81ac638d92f1a652a7252296428f8186911746e8a28e4a8d809350bb9ba526511a3490e19d4a8f84903405aacf))
(br 132
(br 85
(k 7 10 0x51c7511e3f94ea507d3b94e1553e9dca78d9552951f130fe454753b922a3155318d63f83fa14cb398649467710a8a9fcfa1fcaaa3d4af71f24c443eb251d56be21428eaa750ca429113aa7cac91e5192179a341fd9651be69287)
(br 67
(k 7 10 0x115294b555498865a7cf928eaa1ac2d9169f9b8518b52f4a3afcc4a59353e6b251d56366509d9d4655e92f3e54a28b2f3cc79c6d4e2d43ad5446d4e65093ad6b2f34f9cc3296b18e5e0b635dac528655a90a6367a768f)
(k 7 11 0x14e733244b92f46d4ea528c294d60eac907349e42a5538bd51bcc5a94a17a25e909ad4a970d252a9c25d22a33283587bd54c6751eea547b3c1965e16aa716b2139897aaeaaca4a3a3caac6e2616c630c652a3c18e5e5562e2ab172af290cabda99cdee9f)))
(br 137
(br 85
(k 6 8 0xfa52d24524a94387714a8f7ba341ee5b47a365b5229f19e14f497e93148499525eed528a8d93552c855552229c871ee8f529252143dd468dcd4faf9)
(k 7 12 0x14af90fd49d4ed51f297a364bc4451e8dbe405952e92fd88b554e3dc4ebe43e62ed551a1c3e62e91a5e2aef72d697821a94ce659492916fa39ee872951e2a6360974713394a9288db5454c41f24153a447c88b53a95aa9f13e9793a21c970d631a9e3628e94a451e2d4a5245aa13f290b62a546d57b8aac6c8da7457e2a4ee8a8f22a99a4218d46a2b543293a6a8d546eaa9113a22aa36a9f5f2cf))
(k 7 13 0x4443ce222ac2d4f243a7c79a66d580d64c915667853a1cf71aa55a8e2e52c92887a2d652180be429dfa1f297c450e4a5ee25d0f10e6a95692c0e422d487a1c45d3e559ee1458bc950ef913e678d579957219390314e46d9e2068aca44b94f1b4f95646c3ce3703236559ab1143d2c21c43c6e0611594a369f17a88a36877ecbca3a3646df625c872ae072109f33cab8a83190f298bbde62a5)))))
(br 68
(br 102
(k 7 12 0x43c98a7c5e85ebfe92f304bb25fe4ed1b32d0e4059e324252698fc050f618405fecb0db1b4fc944a5928789f326622369f21ec3808f3069a4a7e2a202c309730e02bd2024dcff9088d9ff21aca92101a5af6529f1492c843acc9f9089f5eb264a6507fa0687ca509097014fa149287e9034f84d649e7499488abec4f91f79bf6620cb292625911a4f8fd8bd2602d5)
(br 97
(br 128
(k 6 10 0x4a53725288c9c5150993855a772787923111a285ec450d4896b27a5a1c81a4e12740eb245928733fc8f24e3d9277989bc0d1eab3a96b2114b3ba461dc87998a9878a70c68f0ba771aa55a1e4ea3)
(br 134
(k 6 9 0x484a720684a1c89a4243897becab7ba7c19d0e19dee21d464ed2710b29848b590c3c3295d6ab24519294550e2d642f3)
(br 146
(k 6 9 0x28c9f115a3c4c93a2a90946fb121a38ab28c8327e2a29c87107471569f88bdc4851e2ad4e43889aac9bbed3e29c6b21c5593a33c8593030a94391621cf75588f0f251a9df70f)
(k 7 12 0x24e99d1cc989851d1c49d46f38a893a0642dd434c554587ca4818a3a1e750faf38a90f5ac84454d51ef454f9151467b90f4587894c55e71107b8d737146ff0eaaba3842a3c49cea42aae1e28c55a1de7090f7888ab21e12445034242f62a6aa0e8e212819944bc5b5ec542ae267ba14455eed54f90364884cd4d52421aa7751c55e731))))
(br 127
(br 128
(k 6 8 0x9f2362d6124d545354b5a5a1c21cea0dacf3492719ca5a1d1a46daaa309f55c4fbce6a2ac9f25ca992846e8b771529f3a96b21)
(k 7 13 0x3ba8c8f282426928710e4959e21d566aa442e8869e46aa1a40c8592c4d21488659fc5b0cb46d1552e621fc6584af449c673d8b6753550e9f035af49f979094548acc45ac350e22b092130d109a586d8da2a07b3b90f156acc54629655cd4a487f21d564fc54b590bcc94a4a869254350e434505492f65a7ec94d58989392f4524e4bc9642c9))
(br 132
(k 7 10 0x43d011ec5e94e51bcc808a379922cf10a9f1e622651a1b0f22e93a42f3147013e89a914751ee8548aac559463e9470ab434faf38a859a34a2a0287af4ca3f4730e651a3c879e63f4f339946ab08fac8ab27e53013a9371969da3d1b4356a87)
(br 137
(k 7 13 0x454514e6478fd28d56752d440cc99492788b548aa6a27cc96a8fd3250fa2994165aa206651567eb553e64cc44e91a23655a7cca23d2946c4fa82ab3a93b2ad036ac946a8ab1ab3b87945355930d15626aab8783550eb3236869aaa72424d485a090d6aaad927d10a9a8875a8fd6a88712ebd146cf1033a90aab07b46cab3a90a9f3564a35414e85a09aaab11721f29428856aa7c9a8ca6ab261a91)
(k 6 10 0x10310a5a9ab1112181a1e10e4faf47baae23251aa558d54d53e445290ea1157a5a95d4d5ab594389ab55461652baac4a51f55a7e43010bd4f9211ab11558850455594b43b565215721355930d))))))
(br 59
(br 102
(br 106
(k 6 8 0x4c9933111746dfa8189f87ca48193e3fd0364a1e79c849288d9148bd265246d3b20c2c93b34d264301)
(br 146
(k 7 10 0xa387a02649771720264bfc404ffb290123681aee9e252bb7bb3c94a8e40c89a07295d8ff40d9211b1f80b0c226cf3d8a9c3d0307353e871719294c4d7615767a0215dff5919ea787f916ae8bca6369f)
(k 7 11 0x2134908baecc943e5245e62236cf176057b9ca6369f30e0219331149349930910e4f8f36491743cf3a488d3691744c80c6c4fc3d7b29aa9944d60627e1e192bb8492932494a7e02851868789485eccd1b84b3c47839a346594b0d760ca7b08da4a122868d143286451a6926594aec3f6631b4f893a4211a6594d242663694cc5e715)))
(br 97
(br 123
(k 6 11 0x22294becab088a13271cd0348907550f6355462127555d1c24298b5442aae262ae121434ee42d586b243a88890d94d2d354251a2867541888cc494c34488f9a2c950abb)
(br 137
(k 7 11 0x5a8909d5ab4726a6ab24ab86547aec55c7cd1c8e51c5dd5d3f250ba1768f4f8d55ad544a5352ee4f0d1fe2155755890d1cc96a929aa835b5464976ab9292729cbb14e9a8ca6ab261b4f0852429fb55925bd3faa8ab2144890ad553921131aa8a9215032ee4b41192175773b1aa92903426ab29ab892a62fd0ea5ac8454a922143a9768f7c8bb484a394c5432a2a5ac244a5318a92590b568f61)
(k 7 11 0xf31e71116b091225ac0c0fcab808354b5809e727888bb3ce2a40c244b5889298486b0d743202649227b86c9d0f4b1f284886c9d222971f07521e932723e1d613338087f9566ac9de6a322a114d60d286c5434c957624b0114e55b244362af3156bb3e8830f35486935a3440e0264903799f5aa51c6786b43c056a3cc47c0d0911fa38c981c942ac7f93e9693929548ab3548f81c04eb21)))
(br 127
(k 7 11 0x1d4cf35432626bd04295c7f3187f1d6420fe2b98ca3bec5b1ee261ec5b1d40b5acc9e365743a7c3cd1a44d0a202649151d5e72108564c4cfa292fd13b210f351e7e4864e6b43aac424fa438753552221c3d8d243a643a9f2ab29248532d5808a09f4484d2990d2bd152439214cb55e6a3)
(br 132
(k 7 11 0xa717abb28c4c91a3a886af546f31ee29c8f2361f4f6bb89b3c5550d1767389889a4ebb176737ba7c1763ccd66546864c4d0a0d63f994bb1d42a4858788d1ed7629f5543593131e63aa8c4ee1e5d992f73eaac0ea32af4f609ad556b59202bd8d90d4a494a1b3b3cc6794b79842a66771b5394605728c649866a8a9f4b98d68d214a2896a930faa90a519d55687)
(br 137
(br 62
(k 6 7 0x1ab171aa87992871923254e1ed76cf09abe61e214795d842d0490b54f91fa4d5f24950d90dcd92ab)
(k 7 12 0x1aaa325254aac2768d8fda3b554e830f6514fd49ca7085a2a62f755a7c6a94e4f87c90492d247c87528e35a36936155c3c1f29d2d6d55383e53a6528a7525290a62d521e8555b2422e4b9772924af9324d53d8753544edaaa7438fb2365b1ec8baed3e194d52068885dca494a6b1b7cd54818bb7b8f71774f7cc959e91))
(k 5 7 0x1ee51c5cf31aa1439d9e6d553a1c2f6965d8f312d591ed0e21a8baedee9f))))))
(br 50
(br 167
(br 67
(br 164
(k 7 10 0x28eb329c5b1e627cc913e6491e261d430e0264a76b6324849d4879927f599ec44d27a690f3264a43cc9426d6518a779aac8791340d92808c92470143ed630cce226c997859799ac3de2e07f7fa7c4fbce2a3ce12cb)
(k 7 13 0x1034fc8411b4f9e70398d6490b2427dfe87a1b292364551b92a1af919e51cf759825cec43e86ab25286a027c93b84c6d4e212f7658b310f96a06592f4d75f0f3404c91649f20284af4f60b69f28e3630cd613f2923689be4a584b9da36c91fe97a77095987cc55014259733101425964c5095989f678d51017cc6d4e2ccd699))
(br 75
(k 7 12 0xfabb2f48da5e80890c6cf945c5e9332f5d98c66845cb2a5044cd6a53365ebd5d9ec1f284c6cc628ccd8087b0cd3daf44892f5293345d1b4bd9a635db3c4885dbfc11343697292af31197219988ba267b22a90aeccba4a94f223665929424f73307f1ec630f6695dd259a9f)
(k 7 11 0x28c7f91b52e126687b99ac91ed6618c669ec3587b899154259acf5d8909464850989c5c8489189bdd567f0e63d9214262e2147f1ecce1130cf2139a34852be2ee66912e8852065d87519c732ee4e913c9314a4731175da348513721236913a4c5d7648d967f66a7c559aa2362ad1b939e4671f22acc3af8da6b1e6355566187944ccd4f9cd22226732649f4289f2acfea7)))
(br 176
(br 132
(br 67
(k 6 9 0x65c566694be43cd463257b3114b9494b57e5e57e762aa79ca4a5cbd3b17a51c5e670d1338b9654568e2951515665c5de64b61f49)
(k 7 12 0x975eaecc91164b8fe3dc5c3359233576518cd28d1e0a59099abb4bbfc264a55389799aa52f52ef308994717122f73f8913e54eab0f306b3faed4a1163faecc966834c8522cf1160ea670bd66cdd1e2529da5e8f2154ec316a2eca7399292ee5e29cac97b470469ce8a1ceab1728e97a52618a739976264c4485772f2ab297b9334852d32496a6f594a59a9f))
(br 124
(k 7 12 0x10d48487276a591546d2122a34cccafa2e97a8f454f94524afd4859248c9a90b3b879234bc7128f2108b4f91587a1d4b13027d2e27d0f25a285da8e9ac4dfa10ea307da97478986115c7f2b68da973343a7c25e5ebb8a89712e33a2ebb90bfc28a8724afd11e43cce2687851e268f22c91a2687a1e2ac3)
(br 148
(br 102
(k 6 8 0x43a345d9e67b10ec313721d1a21f494854a9f1134faf45d843c55e68790f3cc3ce2a9f908bb5e9a48da06929aac9)
(k 7 11 0x873dc43d0f3b0e227e421767f27c4f9a4678d54d53ec9488f70d291147818679ecab7ba7c99a42c9149a3a770f43c4c4b99e5186921c5da94f651c59aecc90675dc84a319279a1d1a2428ad1cf30bd4baecc99791722b471214ca662b9743f42dcccc216c8b2b92d4851b11b153fa1d3eff14643d0e214877b853a748189f7ba1e873262613f1343c539ee43c56b2c3))
(br 152
(k 6 8 0x2ec8193e798ff29577211761468b1fc8779c5425ea3c0cbb89839aec90a7c2b9e6877fa647f913334878188b9ef1340c515766abfe4227cff30caea9681a1e1ac9)
(k 7 10 0x5da1f492646a94a45c87176cf03da1e929f3488ac3ca54c8d527c4ee068764c4c5d8d527c6aa1c5da9425de64f89f25d7669a486b2ec1cd3e4b9a487176a54c86ac0c45e8abb64bfc528bb43c9f04767a1e25de643c79bfd3f493487b2cc67a7c8710343a9d92cd)))))
(br 164
(br 102
(k 6 11 0x438ff0fef34f8ff45c873cc3ce6e1fdfe9f3488f29c53a1c7fa2e9f64c843fe2e8187b8983fe971544d7680821d273da7e1e43c234e63dc4d9232c87a4e9f79ca47fa6e097798975dbfc8acdcd309)
(br 67
(k 7 11 0x296b57cc9d032770f0a793bcc9389f3ce2a49c52e4f0124ef38883ceb28b4ee1ec324e29679cb62e2969f3ce2a52c2b8fef390bfc23c6787fa39ec93cbd3e4a461c961e24249e8b254bd931312128d5624f3b8792122e93a4343808ab1174be1a9ba2c3f98de709)
(k 7 10 0x25e4229c9f12f4f9e697939e42355633c39aadee33c93aad4709176558bb4792e1572745d1512e1a4a54fc84f249c3da5d46ff12f49d3e5391e5185150a9f7bb0c1fd4e2ad1e8788f29d922acc312e7b0977f88f61d5c39a1b2f5d85d9a422d1ec30fe3d92f3ca953f13)))
(br 128
(k 7 10 0x26a94a7c4bbfc47d274f94ec30799e53e848399769f25dff21097848977f986a31569991725296c6c28e97217f8a5a6727618a5a671749d1b17b290ae53c86128704f9e4439644fc86b229c99a7d2164a1225ca70e665a1c7f9aa1b533aa849d4f1ba2a7e52cd)
(br 134
(k 7 12 0xa52464f111fe43b240bba2a6b273dd1e4bca2a2f1328af74f83fe669f4b893a36572369389395e8a5c6669f127a2b249dc3d0ef91133dd8643cc93cd0e1870f3ccd2117a5c4ca8aaaff1562ed3e43c9d2213e5dc4cf70fe49d3e27cbb3cd2e791e68752ca428d16156f73f855c84a33dd1e3cd2e4cc649fc87935515927995d0f09)
(br 146
(br 124
(k 6 10 0x11721c1e53e2ad17488a5a7cc92974743c9c939273de2ac31462b31b4393351cbb90bfc538a730cab1eecf21d2223ca721d9225ccf5d87dd1ca3d2d3f13)
(k 7 11 0xc31ef2713f130da10e9f5e848c9c5153f1311647b0c81a1e872cd644f94743cbb1fed52ac45d478999a15cbb7fa7eb213f13176ff4c84fc4c398fe4f90eff10e3fd174fb3593210a728c870854f90ef76192f7f8bd2067314ea3a2e29d172090e9f0da5ebde2621e6d2f59b29))
(k 7 12 0x25f1347d2d02d49f43c6e273507bc7d862664e1e45913e993e62711079a1cf79390f61843c5dfe40d0f6687ba947bb0ccd0793353eff8f87bd746d0fe4790ebd3e428d1b489925d91b12e439ed3f4b1452975d4f88f1fd7a36c7c21c3993e918dcd6272919a7b9334d5294386d33455bde3e1763d93b4d636cf11e4a50ec31f29aaae2709)))))))
(br 67
(br 132
(k 5 6 0x7528c9f11a1a56a4910a3a94e4f9cc42851d54eaab)
(br 152
(k 5 7 0x242324f38d87f3ce2aff16a528ab2764a3fc9d8a8f332637030cf40d494f8a3799930d)
(k 7 13 0x1869d2ad1b3546493eff1867ba1e2acc38189f7fc94355521f47f64c342428abfc8abf68e35592455e63cc79aae1e30cf711b4fbfc61c3e4a157132770f0bd8da2affaa86a8bd4f8855989d2f485619ec619ac64a1e79aac4295659cee1b291924f890a364fbfc4ed1b5ac4cc3398c3166619ec598973b19e7fa771b6a893c5d1346c9aa5a5490a93c3d56f9)))
(br 83
(k 6 8 0x2642ee129f30c2527561a74799093e59e20c7f1558499a734fc6c44d0f359254c636d5103908d54a43e90af989a12ab)
(k 7 12 0x4a50948a8c25ef75da0c355466708b9178abcdfe6683fcea6ab24649ed661ec7f99c7f87b899154959a485293e46352c5d760bb9085dc84aac26271721224626f7559fc7fa1246e5e33e4246cd566821275355227b2127320c2ac488ead53d906479392714a84cbc92c849687fc964284c4c0ff217fa12cd8b87ca528499e911225299a7f22698a4a44d4b2ee1a2cc669edaa39a14ce9f)))))))))
(br 128
(br 77
(br 102
(br 106
(k 5 8 0x1923cac458cec58c6c8da146491a03cce4eef3588589948d11242b24794fc7c21e764856303)
(br 130
(k 6 9 0x30c65ac4b22c5522c47b64a7430c9f8f87732c4fc7e4221ca2a7e1e0bd6199e4f9935393a3c4b6461ac8f9389f11259af61e2f48d30ca2927a5a7e3f29)
(k 7 12 0x6488d3688ba344eb264227c4eac421e069db255213e731528f4a430cb29d22c9411afb3b99630c9f22e79ac63e29ccf23ec327c65903989177da3eb10c33253a27d12bd9289d0a384917649f28d2f44e5e610e598b84e62f3b47c4eaf61e45d1f84939424f947c43b2c7caf636b1aa9944389bc5d291931b47cb328e2f6a691a3d3e85)))
(br 132
(br 90
(k 6 10 0x12b1e7272a70f0c71568f93a3e87d1c54d0d17a8f5564e54e3e515314e636ff08d2c61a55c2fc6e628fc5c558bf4c8992250ea985f95d1a10d44a1d8617a36c6c556371f16b44c35633b)
(k 7 10 0x3fcab589f421d9245c4d5559dbfd625e9171631f1673b05f81cd51a551562ed624c446e768bc3458c7d1a156519627d20645e77310589dd0346c366a21ca31272eceeb110e5f94645c5dc6d1f58a36aa6515623d0e0ca59a1a87a7d7e85))
(br 147
(br 62
(br 106
(k 5 8 0x911b481a3ec723f2110e90a9c4446e3694e5246926490b2447e8a793bac48f836a1e22a3)
(br 66
(k 3 4 0x2ac8710e3d9f33d)
(k 7 11 0x65aac15d8632d57210791b5565488f7ca1c27665d146d2b93a2446d55ac44855632c9d196ab58cd41633b3b8b111e87888b1658b117b0f3e66a2c49916317222818b165a1c29e425890ec333e4a552d2aa843877559e69621e3e58ea28daab9e8b5a4aab908cf0a743a42992f5465146d26aa2935514f228acb2f6aa8704ece447e768baa7699291149539aa8648dc64d54439e4bba29dd6265)))
(br 50
(br 152
(k 7 11 0xf34b4639465aaf4638da5196a1a4594ec4427415d6a993b8bf21b0542a060a3349929d236995ed443260a2c5564e4828b15ed5d1b7f9338b8852f59e1e45897afb7997c2650545e72132ff04fc150b1733cc3ab86aa8de62d443a8e228b29641479a9a2e22f219c91140cbdac88748532267052c481c859325)
(br 134
(k 7 8 0x9d3e4791254eb244853e1e446b24ee2d4a37c9542754e274795888d1869d519a4b58cf88892d2c65dae2e20a7118655a7465b26a61633917e58be41627721d3ac99dd144e5624a50561888d2d174153e4a488be55691)
(k 7 11 0x43a640a6b143a7432d1158a443b8998189908758d26221a4995e9ac0695ece5112732b276a9c960a236b528c8d97b3d15665a225ec16aa8f252928cf296c35184ed15352773913bb4a7325589454a494bcc4e844a768b11036ceed325828ab33cff1562acb192cec27d160f2b19dbce431f0519631f41455e3f217f93b4a5056191b414348ef21798588b9ce692770f64fa1494af62efb)))
(br 38
(k 7 12 0x156f9a2a3427d1a550ab15d33a294b51d3b1968fca44195b2bd164213f5728b1127739868419a438ca47f91e63a6494a6223e72895ec1443cbf2a7054f8f94f44358e36c15568518e36a42265461e4a29b562d509941448ac4ae7998617c571aca2899989dc15e0a8f558a4a731f155451333127a9085ece51182a3cde2229e9e44c993052fc48ac53eb5)
(br 44
(br 90
(k 6 9 0x8521a43672988ab31e7abd0ab86b2c37858a9d56206b115646e1aa74f9e44360a30c9f10a579ea3c30c9f2acf25f88d8ab45d3b9c9dd6355)
(k 7 11 0x2c52511e23e1e36899639552ec8f48c14324de438c913958d566a186870ee43ac64a10e690479bea6bd2ac21cd221d7ac324a1b491aaac60a9d079488ab2aab136843d553ad5049556c73c84f90f0d5f898d4c1e53e4c5454e5570d828c91567913ebb13343a3e7a85))
(br 68
(k 7 9 0x40c8520a5aaf45e9291e6da92c7c949253489f428b54157afb2422f60a156cb21408a36d4e0abd9283d9562153ecb10536af67a8f0b59d90e558d5414d220a9f09f3c89f82aad0a1314f6d24ce73052d57b0d)
(k 7 13 0x10520b310f294c7c949922d5054786188f4fad485355f73d030cd2a91b479c7ccb06b23e72bd829592c49e962c95a8b11a50347dab550c93e51a2a4f94e87caac3c97e82a7d0a11482a157b2511716290cee4a13e79428a72c5aa0f258b256a13f2932464c942f4cba98588af5b9dce60b0d))))))
(br 127
(br 141
(k 7 9 0x4c44392f451556a96a948b51941f596f916abd9c836a1d1f10e63b2c2728732af64b5911fa28872ab1731e720b25ea5c8731e6231e5b4b23e9d86392f1f32896d3c3c9762c6af3b92863ce56a1347d2cc3cc7dab21)
(k 7 12 0x262c70c7a596a25265157459352582c7c99827592678abacd1a3ed6202bd5d1a4bacdab3b34898ccc48c8b8f34b6ad244e952133395a8651f4339e635465ab9e452c9e5492eab935633b3b8671635748c2ecfb17658fb24a6a96a2c52e54ccc2368a3cd2c2d4a92c4ae2a4b13b8b133826ac4d54bcee3f21))
(br 97
(k 7 12 0x1210a74e98e3b9313f6232b08296a6acee4218f0596c8c828354ee4ed4e63d2dfa4ec2acd53b89d3554e2d58f4b0793e8ab469aa5ace44ecfaa990c7c5193d5656a194439f41653a1e4fa5b26a908c74360a699c8a75d85528b055483296b3d11f1468f1f6725dd6463c157b0f0ca6a8895a8b53545398f4b3c8929aa5ac4428e8facc3d0e2347d0a79dc943eb54b5908ab434652d419e6eabc956303)
(br 141
(k 7 12 0x8bc94d5276b519e31c5a9b55629d3e29c9d9fc32bf4c72d43f4b59db550f4b0bd3289f21d0a0578ba1d6a165ab3d099494b55e8469a443a24996aa8c64a2e21c65c5e4a2653b45d6a19229c874ccedab2126e0ca6abcd172f81957b179281dd3a2d9646d12e3faf45589d438aa4344e9646d2f4cb250fe29cde1dc6d43ad4538ee164771b50e4bb5676b1)
(k 7 12 0x2246918e990bd31e4a79aaec9055c165623c21cca5aa0aab31e471124a2ae4ba3cab31e0b1f0d5958d5918b51e667a8c1e4b5559aab18fbf41571f45e4a45d3522f252a93b27717162495571f3282ed929d8289f3f42ae3e22eab65ce56a2d7171626493245cd33b11a478f39ba971f6ac844ea1a484b54792123f534f93b0b590d1d561fb3521488ad45f96325918bf47c90cd45fa15e703)))))))
(br 95
(br 102
(k 6 8 0xa307b4b9165550e46aa44e9464ec892154ed513a32c91cb44b53b552c89d214791174153a591966aa26621175da15669f)
(k 7 13 0x81bce96658b59dc34c714e31c8b8979dc35626515220679a342d64e95a153e731aa2a51a212854f95b52c85162549673b13b84cb4275275893ecb438429320d665a1d3ab120a92aa4ab9451b5969f09965a8c2c4a91665da767628c5da759721099c5d2742c249da4628c8584cb4d2ff))
(br 101
(br 102
(k 7 12 0x12345ca303b98c8b95ea63da744387721dfe1dc874eac48d8a19ddfe49c774783bbfc95a3c0ef3982a74b22362352d8f9d4850f3250b394859a3f2149dfe4852747c151225b234cd1b49c3b9233fd1b43a2e1e4a2ca494aee4f432362929d939075524e49d071f10e48d1b7f84cd3abd93a3cca9f)
(br 127
(br 68
(k 6 8 0x8f21c2d50eb32c490a0a0fa77166564da874689121d62ab16282892984416b652e8f2743a7c21d1a21d621433ee8e8fc9d3ea3)
(k 7 10 0x31c4893e4396423546234854f9c431c46a1d562c48d5185dc5c874f84398eab18e43a8cfb4f0915587f21d464850923690ce52d28a90a93274f82c58e2c48d43aac43a8cfa21ca34799449d6224e42ac53e0fe35a3449cd6870fe7d55834af41a53a9f24eb1065488d23ea654677))
(k 7 10 0xb510ea318e43ac44f443a24f621d62ab21a4e8a31e51e11b291e4e2448872ec4366a13b538fa8c3bac4ca9f10e45c4ed1743ad532519270ca5ac84a3044cee4e8b9173da1d561173aa8c7982b9962e874f9273cc55cec5a8ca2acfa1945743c5d6309)))
(br 89
(br 127
(k 7 10 0x31c4ba0a18e4bc7d22669344c8aba7c870d54149a97469a44c86919a82a7cb148af48288da5d9a850cd8ba3e20a47a5c23e761a4aba9a4d7dc7e4225c9089a2d58f1f2145899abd8d816c46d2e693a96b210d24b90f052768d8975e8574fb365a89)
(k 7 9 0x2c42c61e8faac47d0f55d1c3a96248447894a15570f0bd2167a2d5131b43cec2ad0a5189ea146496abd43c5c438a710a38a1e7627c4fc0cbd07346d3e85059234c942b567a21525414d5097648c96a88da5d7b1727c9d8d5819055ea1d12cd))
(br 97
(br 68
(k 6 11 0x334252cd4146a92e5609d90a3e93c1431b3431a8df6691aa3e8d5258514f27d0f393a066d55925334639d4d57d9dca192947df6434d521f6b21296a1f4321e7dd5e765b)
(k 7 11 0x19a43aa423d29828873351147daa4152125af93a8b1145909599a9e4888eef93e90f49c849dc334d27ccb493c442c4cd228a30d2cd388cd2dc7c6687936c0cca9120652d3b8f81a61f2d40e9e21e8f96c8f93b13b7db34bb87a4e6910f033290519a49d0f0321ea5925668d54964224f252be65829a6569d))
(br 102
(k 7 12 0x69355126f0632162e044cecc7176aac43493b46df205b32ced6252d2b1fa16e1e09daa9dc85226373b6aa1c245393a88da1c46ceb532b847df6243619d893c16568f4a443865489453ed1242c6cd225a4b50b1b7c91f224856ab3c459175d842a3c82a74d59593d247278d88b0d26a92d49d1f2b0f31b4491b25691a3e48e068b2361a485458855dc9cca9f)
(br 132
(k 6 9 0x2648da969db3c3e90a1f642ab286a58b52167616a42cee368712179992438aa9d485679a45a88524f4b0fd4a68647cac79c6d0e9f03bced034890a46d172aaf32acfab1)
(k 7 11 0x10ea995c4389aa4265799a428e2e4ed0ef90892b8653491b7cb3c4152110b3d224ae7caac358cf5188b33cab3cc5a5552ca1b3b43b541dc710d2949326515689112949214c9060a22cb52561a5166508919606ab43903222b53ca7c4296a43888c5c44cee1a242f3639173cc1dcc73b6a9030da35a1556b1))))))))
(br 134
(br 77
(br 100
(br 94
(k 6 11 0x1f6120fa2eccb452ecbc038c9d523ecbcaa24f4513d9c9fc9d32897a256a870918492725c408a9388cf3e443cbcfa5513a65a289f21d6b13276878919385a93aa2c9e620a9244e244c9e7305)
(br 101
(k 6 9 0x4d5250779c887938f35dd15627d079a2e77262875892724f2155a7445cde15727267173b89d1c50eb5)
(br 129
(k 7 10 0x2cc5dcec873cc2c879a5e61a9cc732a749c855d6289ced0f9a87b18eff12f5387b63b0c58a2646c7b90aac3c92189a1e4a7d2ae2c52263891156589f642d50b12b89f538ab6393b3b884a62712250eb5)
(k 7 11 0x9d2268290eb310eb12424844be93453e93aa718e5392743ad4a6a4a35652416724a539878899f4b5848d516a468bb588a76a99453d5757e4a6a9f64255cc711eabad455d62514b589c3c24ed532857e77253546abccfb21a49dc3e913879279484ed63279c8670a254a745398e3b8f33394d93ad43fc799573b48b5423d2f6194d18e2c4ef3b7f93b5589db55e67d9087d11a652729391746ad6131f))))
(br 121
(br 132
(k 6 11 0x21c296af212af330b590cdc42a430f05f8189bcf428d2f675e88716ab19dc6c5d96a295294dcce0caa5438428b3947418a8cabd11a584caa54b903282b4a154f2f0bf428bb16ab1658a32c57b17)
(br 152
(k 7 12 0xa8922b4aaf0311a40e0a3e835515416736b12e3fa9529329a44ecbb32a0a2fc8aac4294cb21a4964888655e90a215aa90a2a23569414a781a244ce0a40c99d262a4d465a07153e843aad0a2151117699b2ca48a736c0d4a79)
(k 7 10 0x46c4b8f221c9729cb254c848787b08236d5e432907729e3e88843cee52177372722d4a529e065d9533b90b0c5892f8a8aacce2e11217e9fab8a536923039493912f5b48c4b8a4a5eaf2f2af330bb658a4a3606354ef370abc15625a869162792a5aa21c9752cee42ff)))
(br 135
(br 97
(k 6 12 0x32ca41c54a1c50b0924e0ca5a977270e23eccd7a9dbe4a916a948852d61289099c4e532511f0a3a990949ed6bd99a0648454c14338853dbde7739)
(k 7 10 0x1291032f673054242f50347c9ac6e2649ea6ab17a5248197b2993c8c4293d27c872ec10f6b28e73335e85f90e8529216a89a6af40852eccb3d5ec6e131724e8b8f7273052727c8f784a0ab112163a2ea53d890a4f093e42b656eab2758ce44250a9c8a554c6d0e3e47bc25030b1849f24a509abc9c8f929485eea92428287d1948d11a857bce5573b))
(br 93
(br 97
(k 6 9 0x13b2525ea7737109484f79ba661dc3ec443b8428fb3333af64f6b1134850593a3c818e20ce852f61217a7d2c88114e33a14539f5532f)
(br 103
(k 5 7 0x9d2347b8f79791bab87ba9676850fa2425952c444e4b225ea58489d7c899a8a711f552bd)
(k 7 11 0x20b114c50924e8d9313e50965a947b955588a982af48292745d962fd0527636c0c36b2d4a2c458939829bc3e8b6488fe575ebfc4e65e5283ca1481996a507bd5d0a4bd53818ff0f32765996524c449ea62a65e598281c47a829053dcca852457a2127ca34a4867659e44e60a05b42d24cb444f2591394a54942927515096587ca12855e9962e9f)))
(br 156
(br 79
(k 7 11 0x1097b97f4107f43899c5dee4cd7e6512f3de62999e48b89193c14489411e50a3fc429133112755a44cad510e55d338b9568d11e414e23dc6190530ccc5ae2e7f32899905a29c5522134110aa299499a8b05448f741522bd0a73546797a3e8d8591e421ede5f9864e16242964589c4939e62eb5)
(br 72
(k 7 11 0x1f4b519449e2265d4d62414b55e86aac4f71707ca8d7a17a970d53e8ca770ae3fa3e99c5d62ff23e93893d4ca5bfcf90a75882c95def3b3e8596a88d9fca7276f78baac8f897a9d05156f70eeb19d8b52c4a78188f224711f57ac3)
(br 65
(k 7 12 0x13b3363af4999aa49d7a1f49d07799994b52f4d59da1c5a9051468d2d45aa135514e99882aab332d6768703b995053566647d467b588aaa0a5aac4a30aa837a2994b3c14b599a1d7b1703eaf546cf1052c4f6222415335ec9ed60b2a735453aa65ec3)
(k 7 11 0xfa44af45ea061625ac9e768710e236621f48296a895e9331094c6667b06597b333dd4c82909aaced63171520faa31f2875e91f32d030fabd0f2aa9055e9334685b1dcbd3287d6a91749d6b3b58bfc9995393a5e888328e2194fa194b544ccd7a31e062146a90a3eaa44692f49ccab12d676c3))))
(br 79
(br 170
(k 6 11 0x29246d53130b2515522954512f3cad6932714b12fabc0d1517b3389848aaf037f9332464f291968d85e8bd99c4deef92362c50317e43b2d4a47c8fc5d6b09)
(br 177
(k 7 12 0x91a5f0332c48d2f8994993c443de22658a78192324f171235a499aaf412d6265919e8b95679a49270f7a4aae852f42f4cf0344cc444d334bdee2925256b112f64ef92821ef3347c5ac9e9aa985290a6521ccf1524488519ccabd978214cabd08532a3f2f085b4d5e2f09)
(br 68
(k 5 7 0x81b547b97e3c9034cd2755e0a8524e52dee19493c14cebd)
(k 7 11 0x99aaf31294468872fd0233cff26b5f54c7247caba368532e2f090b54ccc248be488a527c893a371110703988d5196a511193ad692791fe918ce6a9578b892a3446a94429aa529e6521973324446d15f2282a522e8d1624391b8bad612710cb40e6214b458883dd331fe628507921666a52d69248d1b1965e90a8bccc999225ac9df21138ba6a44cbfa0a14a0a945fad61259))))
(k 7 12 0xf2349533b24a97c4c97c0c9dc6c679455488730ccfa4c9c349034549dccc4be6651c9d4b2911143853a1e362662f53b8da1ccf8989da96f71ef3361be4938a98d88d2d4650a38f8b165a962e6199f0924e8b8d522281911909214464e8924ef91f29da2f09558bd5a50911193be58615661855c4cff8186a9c64f29156618ab8dbe440ccb55c26aa91)))))))
(br 95
(br 82
(k 7 10 0x888a725c8781bcc7987ba7cf3889ec129819953e79bec33d3321c25e4284a52a7798cf21d0f12e53bcc7b41cec908419664e1029f0799f69297242838189d8da879650abb2764ce2e4cd2724e42666654f821e6294a126b09721e13337991727628b2f4853379a5c8492993a7d76cb)
(k 7 10 0x4ec592770f0f629c7ba5a7c3dd278893b879767d09da0d0f43844a1de640c539533b3ccbb6785da14cb4fc240fa42b3d5251865a743e86b58a5ca37983ea2c9d25d763ec1ec8b3ee665da145dc0c15cbb32b2d3eff))
(br 101
(br 82
(k 7 12 0x45c3fd3b949f228e12710ff9092717721a48bb091a58869f1e73b1494f976ff948f72ecff7c8f32ee120bb9dbe47b9ff2926621e5e3cc9f2ee4309b09944ee4e98890cec5d8654fc9e522edf246d2745c91117aa88725f6332a7c4faec8bbce133d)
(k 7 11 0x129087589561953f390874e93e55962c90ca28d6a1331fcca9f42855962852d426b714e56265488a31921633d48aacfb0908ba7c48a8ce211ec90b148aac48a8c3ca4258a4e8b86d488571fd0e9f3281e51a0fa9d64aac49cb148a8c938a32c48610eb12b9373fa7ceeff))
(br 89
(br 127
(k 6 9 0x10e9f14691121489762449f122c713e87208c725c4baecc93ed3c9c9562127caacfb4f89f2f57622e43a7d92651625e86921d3e1f44bc0d9289)
(k 7 12 0x324f910a818913257a870f93267a7d08d21447d034fa46522f4851f4917c840d22a71229f649941258190a914f853aac9f17a878784bc7c4baf44ed0f0364a248f97a47d562529f09f326068710e4faf65e14e64832ac522ab0c95a8d24287d1957a879d8872c455a771f13e13d3291287a7dee11a915890e85064976973e8b544af62f09))
(br 68
(k 7 11 0x4e62eb1206356768727c589aa27c572690aab06ac45564450310a81a453e2ae1e3547d19e55c7c558d51a50f3b13b4392f2accf3ec0d93131e63cd9e0bb412c55615679ac50a21c43aac7993b43ac56b09049e869f4e481b24f30b642a070f5591124e97c0df64253905597479ac50a6ad044a61e16c2da1e859cc142d89c96cfa49d396ab2676c3)
(br 50
(br 97
(k 6 8 0x1051ad1ea50ee889094e63e81a4487a4e4e63e8887d21e069d0d294863923277c92f2973b84863c0d1f09131e9631e0b3b9c9091ee588873ce7b492129ccee1e85)
(k 7 11 0x1570327721445391ab292229dbe481b243e556648649f294a7c40d927caad2213e87ca4f90a1aad3e87d249da06c943c4c818555633b25e9dc0d22206ab0aaced0348ac4fa1137caac7ba7cb121e43e768742c2448a1e525e64ec9da4f2927627e7b098f8f98884f9e73113f290bb52e5e5567709226a7d2606a5))
(br 59
(k 6 10 0x42aaa8799284a1c3dc874150ac30b54f9864e5aa9113e8799211b45d3b43ad612618b530cc935522711175890f898b18489161913186550f9505315262725355927d)
(br 41
(k 7 11 0x14a4b33c2769d6194b1f1870310f899134f99e23eab33d3b415865250e8510643891276a5818ab27c358f282a949da0ac32928742d3c5a86d1e5035284fa44178b6c31e687879b1a943ca7e8742cf419e8584855a971f618a310664b3e2629443b3e761ee58a0a6790548e4e85087294c367c0e9e122b511b2ee06a509f489093e54a23f412730561a167a71)
(k 6 10 0x2441166d10e419c606a512252a122444fb0c48d274bcf339a9455916872ca1452a06294b114a7921d0a7d)))))))))
(br 68
(br 152
(br 101
(br 90
(k 6 10 0x4dc5c31d361ef090b184c5c7ea133b4192264a1c4d9923dc37abeb148aac2f4a3588872c52223ca3ab61aa1c4d92747c1592ff)
(br 130
(k 7 12 0x13e55af406d43aade60daab649213f4518fe90a64a5a06939b4206a5d1c7f4697a49d0336a1d3eff09f16445d3e799b5560674fca40ce9f1abf4214939b53e8f5ea6c519620b394a049d28e48d0e93a3d3ecd)
(k 7 11 0xb11fa3cdfe8d3248d8f39084699266c86062ac66c7c55c6dfa50613350cd819fe19a9f2c47baae12850cd7d9fa13647d9a9f1234daae0617a235633924e215398d9214e6069f25e49c855890390b25ff2510628e2e7f95631c58a5a3fe96ab7981e68d43bfc428b14b57a9b1e6818792ab353f15)))
(br 83
(br 102
(k 7 10 0xc9132cf30c326526aa369f192679863f50946c91aa695c153e42432c165a5b19227caa30e2a1cc9d8291545cfd192fb6a9dc4f8997d8c31578da7e1233cc30da9f82a142c48db250e11b2da42c9679054ac94b25860b69d26a414db2946d3f03)
(br 97
(k 6 9 0x25b1525b1109dce4b70520a23cf396c0c8889c993258192b092f38a9f43de2228cf73ce2ad509f2d8f3638cf1eeab273059284a4ab3ccda63c0c2acda2cc267685)
(br 77
(k 7 10 0x4bc9f3243490af31aa35562222d56788aa065b222d54fa2c899fa46d132d8cf236ab27e3e2449f8887ba0a9f428a9a7ca9aae07250d2193235a6062ac21e06c9928ab828c921c2c992ab5a8f32ad0a3dc4386979bf5ab3b)
(k 7 11 0x23f0513e21cb2ae92536c445aa4a4586f15782a42571b5570312724a82c0c853553e24a8510ad5558d5192cf1626aa5664aacfa2462ae0b2d0ab3b91b2dc447e90525ad5959933b0a09624b5933b2d87328e5b55c0d0f13135678b155935455e63ccb133c9f1052c522ab4288da1c4ecd2cf2ad6b09))))
(br 89
(br 100
(k 6 8 0x2ac27e2efb05897b258d9252d642ff23e11e9b12e42bfccd96c1420acd4f836c1489a36b5439294958f03)
(k 7 11 0x20651a1c4ed0e669173346a863a64d52f4f69b2765e8c781a1ccf3918e4386320a7b21d7a21c7b10eb123e88a0622f0520b255e95d569123612ea32fe4a40cbd21458c952240c828ca92af50e3dc3f5116a9055e90b670b1207055e90b254d88bc142a626a6e0b1f21282a1422f5382af44dcf79188545505a3c0d9a9f))
(br 95
(k 6 10 0x4bc6743a644c90e9b0d531d0e7f92e4acfd3cc4ed03439fe355e65b4dac4354f67f88b96d11678c72226aa6c3bbfc3bb35e6a320a9290e4d9171dd9a9f)
(br 94
(k 7 12 0x10a08afd92823cce9f09719d6266bce2b4109f8988f335138a840d0e66a7e4b2d10392b24799922127ea06872067eb353e44436c0ca2c2562650677f8999333299c8b90e3f4ceff10e19a911b64e49c87246cd33a3d3e28b2723e93a2e5725652d0349d3e799b5570518655849d1f052c4ae12782a3cde46c479093f676673250eb5)
(br 90
(k 6 10 0x16225a642bb243dd1b4c9aa27667325fe2c4c98b9bc8188f82b0c244c94785763aac20cc92da0687)
(k 7 11 0xcf35431d9e618f36ac7c354f6439862459e21c97799a431d9e10679cb50e5b079c54cd1e682a069f08146e223fd1b81a1cb628af327c9a1931f10f116aac4968fa3ce2a27c3264a8a9f47bb549a31c4fd5c1aa9f3250e355ee8f11731e569c9931b0fe43bccb623c7f1b42b95722f257ba7c7bb1d0aab)))))))
(br 146
(br 127
(br 100
(k 6 9 0x2729b1395243ec8536b1105658b244e925257a20693b2e42ab1138da0625ebd94903a48b117b059c89da36976687d45c234d2970978fc0c4ec4d4bb3642b3)
(k 7 11 0x59aa461913a0aaca31563356294a4481a3699828df715a387f0cbb1c7c5499b3351e429f10e21d462c458af52228c91206873353e20a48aaca09624ca8c3f9625254682a4248d1b66a7d9640d330cea30f23291a5eac4589564c93a46c84ac8bd48c15362a496996a320a3ecb154946672d6659667da7d7f39))
(br 97
(br 83
(k 7 10 0x47d131570f29627d0f55c4410a889651f4e9274785b274ac9b494a728555c143351e18e5e0fac92d8c74d83c8da0db0544d0a8f55c0c1e4cf4153e334cf19a93ab305378774450327290b34c6162669934911f2107aa33490520a48592410b6790ee2da8ceafb)
(k 6 9 0x9f23f150ab8f89c995415ec3ca394591a762a4bda5c445e88fab86d4e5212229cd4e4e2b22f672ab4a5ef051562a4879b46a9647d43894a72bd478324f6ab63c0c588c7548673dcc74a57afb))
(br 102
(k 7 12 0x192a72cc6aac441672354911370f0fb5385ebf566c98b9bc0b32fdaafb4167217a9b13717878b3649ec658c97e92d2f61e4ec90a7529828485522c54f2b43c5991b53b260687105518fd40d052368292946dfa48606c953b3c89a9228232a3cb35e88ba529b8f88d9294dc7ccb192bd129659548b8cb2d2bd94995fa25665a3c5ea3e65ca60a13655e272911b67c86069f)
(br 137
(k 7 11 0xb145c46b3c8d93a9f0b621e589f4ee81aac0a72a682cf27e8a4ac2156291042df5454d8a5bdd0348a7d561274893ef70914fc0dab1122a958f740c8a91f28a852f5ee55e069b4f82153e6a97af740d2221cbd0fba3a7c214bd4d922ab87ca42155627d7a0bd55a5c4be065ea1d6640c40d0e2acfb4119e206755593e58c854ec9)
(k 6 11 0x9f2ac8190f02caad0b052762c6a70313b8295381cd67240e4227ccf2ae22a721e40c1ac8fa9c16724146932c55c0e422450f1566b47c33d22879f443c5ea45564fa3e229b)))))
(br 132
(br 90
(k 6 11 0x2c48d91a4e65e1dd0332d6225e9b5ea1c2f5360ae9b21ecea1bcc23e732048753b3c43c599d50e21c8190a5ea4423d7a42c3ca1bccae47c8f2cd1a123431231f58aac5588763837af51ec3)
(br 130
(k 7 10 0x2f4a925eb30bd438e622e9ba9a04518870eac3538bd4f8c328cd633cc31369f8f8872a697a7d67290da32e8621e9b32e3e44ca3c7c9cc5c53a2e43c3d66ab0c35593e468cb0e643accea2ac87acc43a7d7a8f)
(br 66
(k 6 10 0x186a714f1b099598cf0eac3539cc4d99a1b50f30c8fa7d4e4dd622c4879ec66a7d66650cd4fa3c9593e7989f2832b252f32d8fe1633b4887f2cca713661a3e1eab)
(k 7 11 0x819973512b27d0f3cc2ae3f39a2a3427d6627cc333cab8f8598fa8fce4732d879ac49f658589669b1e69727d7a14e5996cb389f43d66bd25679b2e6a650b627cc396a8211e9f12d506868faad9621c4b840d8f47399222354143aac43a7d6675))))
(br 102
(k 6 11 0x13e11e9f53966192598d54dc7ccb1971b7e86d14e59cd42269f59b560613e2369f30d4f1f17a27cc353a3c46d3eb316654b561f290f31dccb03aa7d6653c0e6a1928bbee8b21)
(br 97
(k 7 10 0x2ac8fca45e9aa354a29d54e90bec2a4b616cd52f42acae3d94e8594c3c6a94e18e539f4752d64303047c3e722a49ca1ebd08f3ec96a8b1f3aa9e53051e615cc77da424e4a92161e0b5a3a6e571aa8716ac78182ad0b452522f68b0508763ad4819529cb55ee0f3a292d9d93b87a142e9ee87b554f11)
(br 137
(k 7 11 0xee43e0643d7a4ac8f966355477da7c2f68ac91455e89f1667b42c3d362069f1564fa148293e21f0559af453b55232923e13e911f6062343ba3e9f2c68a23681a1ccf12281aad6b210876aa8a14e51956873a8ab356563554520a3f5aa2367ba168a9b4f8b108f82a7c5a86d82aac7d87baaca72cb552311)
(k 6 9 0x5ea6d210f3639561f69f949aa3cc5e90b294dc3c878d52d522244b590c0c17b451562ad7a919c8799b479c3c4f8da5ea465305)))))))
(br 146
(br 62
(br 127
(k 7 10 0xbb324438aef90bb1766f2ad2e12e54b250e2150363d3c6497651c577c84855651b1c9c99287a7864aac9ca8ceecb133518819e5622ac93a429912e93be42654622e819dd63394885ea5c898c3266422f4cb5895d761531b4bc43893c5ceeb1176589f60d29731e361ac3cc7cbb81c840e7573b8a948d0e2674f4bc4d929b16214652be42965aa913232d4654ce4ea152a507b8bac42b8f64ba6576bf)
(br 124
(k 7 12 0x12b48441bdd1b07f28af741855a1d962154e0fe83484f75fc5ca392b2fc958ab33d229b88841afca3a564ad6936a42518a32c47948891485929b8bc9c2f45e99c5ea0d3624747243373dc7bc9c9392195a9e22c315952656489920c32c994c910a4da3c324f6679ce8a0c9539dc5989b7b89b93c45aa32453b3e361ee5924e9b136bd214515212c88553cac2b99e53b255713)
(br 100
(k 6 9 0xa719f130399dd4e33d371711b2ae2644e42fd19625e67957130cf8db344d52f4858e4eb0d4e10f2f2a6162a79daac16d564dd2f438ab5392114f2f21d8ec319a98c8d3703)
(br 156
(k 7 10 0x28acd136c319a26d8629c2c4f667a6c2b87b4e8a76789d5882654e596ab362efb13646c58a74d548d9a10e5597a9b61c3c9d99e1ee43cec4898f234d863aa4b12ec48cb21570fa98f72c4a910a7963a9d8703)
(br 136
(k 7 10 0x45537310f62a59f130ae3b9520e7492a54ec317e538439569b9892f2accf938d52ae261dc87a1c572ec4e8ab96556a761c0c4399e6197e21e5dc85362f44da1c4db5435536c316265936ab3c81eccf4dcdc49cb12caad322fd472ecc313a6aa1e5da6e9217e93987372ad52f7)
(k 7 11 0x53c0c65a072f04d9375f9a45db2d4a4dd1b5889b6ac5c40e4e23e5d94f0320626ceef789aac9e8d540e563b8879446a9a431dee79156a94db0c7ea062947ba06b12363ddaa69186790c73d8f767a653619f035f8bd206b109b81aac19f03a787bc5c558f72bc4c1be46979232bc0d36994884da94b1186559e426cf78b99e226819ee9b619a433e064d9375fa657731))))))
(br 77
(br 124
(k 7 9 0x90864d15395e92196bfc67a5a28cc75e85ea7c4cd275eaedff1513a42843cb4795285dc6d6623696a42ff0bd51a43277dc5c4693a19345428a2a3d1b0bb2951e59bf454a9623577219d92728228c5452bf42a682288bb3288564d157b13)
(br 100
(k 6 9 0xcd20644cb110e8bace928d03fe928710e9f59882a264552556851133499aa908a3355221c2baac43a7d0abd)
(br 84
(k 6 8 0x11330c61a0c61aec82905899fe9f1562953e61c3c2c487976694e8cf30cb16684191e692767fc0d4b2118633cc3348ab30cb14e8ff4157a13ab12f59b39)
(br 148
(k 7 12 0x27cfd13f1b43e3e4c6068d2946790f559864c5031ee0f34589c7d3e8510546d0f4290f8f84faed0f819b427cbb46829d3f035288d2952b19e61aec529030b6f73f51a9f0f761c3cd3490879790f618873dd3e30e0a14667227173dc33c14d2bd)
(k 7 11 0xa3969fa4893abd0c34e8b319ebb4689f52c842c4a52ad1527d218f86d1fe619564fc8606790ab4e93158844dfa90d052d1454a1768d0ff2acc781a946a9feb13c85293b550f7478b17fa7c3fe263fcf78baec5d89f5293b30d453545dbfd1b2134d240572caac7b8f21c8d29f42834b0cb14e90519b0f40c668f728cd34913e55867a2ebb34c851a26266976850f7415869d2c42c5fe7b89d829a57b39)))))
(br 95
(k 6 9 0x4a4d50a32a4ea2c57610b6b0699690afb20642aed3eff1494e952cd04fbee92549f23ee7621f294284a59e439fe6b1214b9274fbee06a5)
(br 89
(k 6 11 0x1032f4b11927ca14649f29104f9a51a2350e21ca348821e527c8b134a7cbb32451a44caff065a49522f67245cff19592cd)
(k 7 13 0x2366aaa49d25221e69a49527ca1411556243394a53e6a99210b177c89f35447d034f9ab29324f989a440418e6fb2ed3e699082c53e3cbed03a49492271f1fb3b0bb9dc0e5222e3c88796a15f2a51623550e2a539678872c4a964b34908c97e8ab1525d90b297b893a15f22e27eca466b253918ea927321828909a4a90657dc7c94a161e13f3121c9ca522c8c7908da910cd9586d1774932a3e06c3)))))
(br 132
(br 82
(k 7 10 0x2ac349941ac872c5e63ccab21e56cb08dced0e28d9e276871eecf2ae5612e2bbfc7bb3d762ca819972128c65a1c65ac5e69b1e65d8e621e224285dc5d961ed3b32c67aecf39b86b32c2b9214baedfe20665bcd8ebf)
(br 85
(k 6 9 0x1acb11620b2859eb2413242cf4ae103215233b22d62a70b14893d2c5e61dc7f15cb164b2c799921629122658b26769b)
(br 83
(k 5 8 0x2bb249d93b348653265e3cc34a5f3b639155546312f2d992cf3cea69908b46e2e10b1b31de6b1)
(k 7 10 0x21c8b90e9b10e44ccd21d36bd0854565e8b9fe2fc8b9fe9d995152b85fbfd76990c75f8873fcc75988717664c5c8abcc8b9e643a041ee2e4bd3b439454dcbb0ef55799944e4bba2a6a8abfd36b1087468990cebd3284dd4c658ff1b8b8cb2fc93a964ba45fe31c911febf679415552d25aff19e23711aaa5a651fe63afde6a3))))
(br 100
(k 5 9 0x44c0eeb12ec554dbfd030a753c8da6e073504bacdfed5)
(br 76
(br 138
(k 6 8 0xff26c6599a32d7e45c7e99acf4da0c8d98e8b8bf26ccd679572b22e26d9e5589b196bf7faec97a56908ab3fcc7658cd20665bfd7e58c3b96c874846ab3536f3)
(k 7 12 0x9b979e60ae912ecf31e65555c0c7990332d76ff0bb7f8bb3cc4d97f2f123959e76581a947fb5410e2b94e5da6e363fe264ed1b0a732a564d8a766c7ca7a5629c57335365f8b32ec97a9ccb039a8f3236bb25e25ea72ec574d9235fc0d4a44c3296652d363cc67a9d9b1f6abf440cf30aefd5397e0a39cbcc53c0c53bf536428bf4b42ed365fbf54b11))
(br 60
(k 7 11 0xc32f4a71fe5388abcc81a1c4d67645c8abccee3cd0eff4dac47fa0632c58c0e6a4e545888cb40cf37e8b12ec57d36f38aaac40e9e1035598f49958c721421c91bcdfa29c699098f030e7114d87f8f363c0d115f855cac5598ef32ed96a5)
(br 52
(br 121
(k 6 8 0x2944b656117493285193b1544586a709745ca2c454abf22a4468a484b19b921163157f9aa0bd51c55219c84b53b15354484971fcca4dd1b96a96b29b)
(k 7 12 0x485aa9b06ac4d7e204c710a5662ad5089a368733dfa524bd8ad549d9f681ce536831461aa8733d4e2f47ea1ccf4d832ac431e06a7619212f51733c29a40e76a761a2e67d254b2b0c34e94e0df171febd30c7bb3d3632c242ff3de2e67a6c678ff8bafd4abb))
(k 7 12 0x2ed4a25cab598bb3cd4e444fd0f7889fb550659bd625e99ebb0a54399a45562f34d8d508abcd36b108aa22cf45d7645490c0d1179a957e1aa4388761a9c7baac3f6263550e514889fb5331cd55fa945562ab1958653542c4ab2f6aa0f33dd3665a284dbddab1113a558c35397e33cc31eeab2f45d87f4ceaab14dc567259))))))))))))))
(br 100
(br 126
(br 86
(br 103
(k 7 9 0xee972044bd044b91b42a3e102f79d91b236bd1013c9ee25c8f89cece70911e414186274103da3cd3214b88150462c8556ff11f9288111f27c848525e262969ca044e5fe47e126122684a160a10aaaa033b23a89d2484a4280c7cf29b)
(br 89
(k 6 10 0x23b231aeab0c21ed1d288751eccbac84ba0725314faff22e3fcab4b8ab1164bce6416bc4c849536b842a7cc72723990ad74084bbfc8fb5e430509f0e6ab848850853da7cab6bbdc42936b1)
(br 145
(br 97
(k 6 9 0x11f4d90547b1c4ed2945bdc3a9562c4ee10a777b855ac5011370324282abc82943909633b639ec4851e7b92126c90a268f11649bdcee10a8b0fa8fa6c90a3d8e51)
(k 7 11 0x156b111e50c844fa8a485562822864361515371313f408812849e2055d589059481f60a81065c5d3e559251f536b19c95d40c589dc4db1c58a0650a5e8240ccb2844793e2852ec590bfc8094527b390fb198289fa05418986392ef324c3b8f22a9ec62a329ebfc4bc4c62c7642af))
(br 75
(k 7 12 0x1130616ba12711fe25ed70d2ff30c843882ae8289898cb44c308d250a6c4ede6af25e32c97945e6d70776b95f4141a60b5b8f98a2b67550bfe424f156399172ae262769327c3893b90aadaef723a35c5e997092c8e235d094742c97a0ea597fc4c71a084bdae1a5ff050abc7dfe27d2f6bc94558777fb16422430913eaf809e43d82ae731f28536b1)
(k 7 12 0x538eeab14e79abc94a822971341642d70909ed5e44d1b464285ae6387d3bc8556ff282908f35792124244e82ab24dae20a58c65217f87b9dc1dd5663bfc4bd1e4981f63f053dd130a1a5a7a3bc8556d7058a14ee13b051164ec84479e5ae4ec4ee731f63885252a1226ab1194860a937bb0c282ff89919828ff90abcf73f)))))
(br 98
(br 68
(k 7 10 0x12148a7c5ea5c428a143aac2c52e22e82ac53e10a9f2445ea5d663e54112e1ece6296819dcfb2155bfc252a1504914f96a21e8bce4f92849ea268dd044f91b478a11dcf625d972155b5c82a7227d39489421f248ca2c5d0339588b10912055d9ec6c4bc4e824dd29047a4e771b0e64ba0646dae89aac4de0656c8f4bbfe42af)
(br 72
(br 103
(k 5 6 0x4fad43294f4f482b31619089dc7d1b84890c6e26a7)
(k 7 13 0x21c5ecbc2c4eeff13d2427757897a763548f61a9caf3692f3fd2f3f13d57827a775794e2bca74ba04579b4bda08a709da9e773da7aaf9485395e58cf440ccb13b3d996775894e25d0357d86432307b22e1ecfb9da1c918cb32a7c8286143962ffb08ff1ec318f6411027fac49d9962f47fb2cc24edf687a792f4ec65c5c8dc4c43abc2bcd6588cb43bfe7ab3))
(br 80
(k 6 10 0x1866ba4c870618ab21cc2f98ea5207b6b91d424e6ab2ecaf9099414ec39191d242c3242d72826591e5050b097c88725ed74bcac1f3095882832b7cc25ee12e2ecaf32c749b8ff4bc264277)
(br 88
(k 6 10 0x354871037f8614e4849fecb40cfa1f31313d7cc244f5f2ff428812464f5f28557a7c2adf22ac55a1e122043e90b3d57986930e2425261ec873553d1dc3da0429a155e97)
(k 7 11 0x4250e25daeab2bc1fe61438d77b8710c34189a7c0f61dd2ed75589744d5e8111d424ee9c90a12b898b0a1def1d4088f5388108567c24c31f2af499012cccf3e47f9393e4cf34843acc5795643be63a814fad4167031de4210a5eacc1de42cf8487fa5ca707b0ff3ba5e42ab12e42accfa42467ad4a710142acd0e2ac2432b23e7755a5dae99)))))
(br 80
(br 106
(k 7 10 0x90891c863a525210614e92242be626ab01fc9790b36022148ea5c90b3632b123224673247031191dd3a48a5e421dd21464486332310af98991926c8e865526524fc91c06421de327b2764da329766abc0613ec662604b984fb197f87f25c32a1c97962858e89b07f996420cf218bd2448d174dc043d9531853e43c659ab3)
(br 66
(br 146
(k 6 9 0x44c6191b79b355e55cfc1419bac457b366b2308735c21e92ff979198996246c7b2528ba7c524ca87292ff66acc55a5e58817655986c31d0571acbbb4d14a0a4626f9)
(k 7 12 0x22e8715661bdc1f68b130875984daccbb10e4d835be4eeab89843acc0c2f93b9ae1847743aac4edf2c37bc7447d0f45e5225d7659b348491d0ef095891d1294f8b38bd159b011662ce5e4cd3b48c7faccbb2ae262ecc3246ab7b840c247c9f56319))
(br 50
(k 7 13 0xf946c559667f987191665ec245e8ff35c4a49fd263a84a3287598f95dcbc5d8612eeaa1767b19e6a0c248aee4a23735848156773993f2ccc2122f95dd545ea467cc963313021d5661977495863a948ab2ecb38482a697b5d7a5992f5d93f55d5632f70bb23aab9a8f9122b392c841ecbb30e02277090bd918af123a9af4f659c66aa0f6af17b2314947cbd4a497a1cce48421d16593dace4acd)
(br 58
(k 7 10 0x43d1744c90a130121e8ba2680d148da123e50930cff8c82ccbb7fc665e15351d2f6bc64599f3097b88dbe4618f955c248493a488ff1867faec4391eab30c6627550ee2f52e2acb330897a26bd485224bd1309789af6461ff2f2362edff210bb308599574b26c7748c4df325)
(k 6 9 0x11b3fe427c9f46ba26bd0f943921658ba44c5d3b9451625790e185f31d3d8f932cfa9d0fa25c15cf6af9f93591844a7c871c415d0e7b5989f24c44accbb11b1ecbb34a5d7acd)))))
(br 128
(br 102
(k 7 11 0x3d92e27d12af0555022cc8d5e0ea890cf92a157a04d3c912484fad5588f326e8f8bd47c8d6a9b0bd17a429aa898b8852bcbd9188f3542f50f2317a429ab1708742b3d362468dcf49b2045a91a42964215627d10a6aa253eb30cf48e522cd2333c91ac44851224c8967ad63619efb46d2b12e5999e2bd133b15f2324667ad51e043ced6624e468d2c421e7649a25aaa7)
(br 88
(k 6 9 0x10ab30ab2760642b2c21567091124b9aa0fa48cee9d22596af30c204aa1ec974e8895a84bc7447c7d919664bcedaa9b)
(br 144
(k 6 10 0x31d25166579d419e8bc2566109949032ee6f354955e8d1762347b4951d578ab6b9869d16640c21cfa9713b1d578a761b5461a3a21d9e2641ab174da356635d12b5)
(k 7 11 0x42accb51565ab5cc30f66a91748d6aaf08ea6cc3112d7558d75a842c3c9dc6d1748c97579e44691d5a865912ab2ccc245c8bcec2255e5ea771b3985ec6d2e46c9fc7606053cee3611ab38bb5c2156633d6a26c8bacd7b09a5842acc1cc974251a42abc619ae84ad67a87))))
(br 140
(br 68
(br 102
(k 5 9 0x8724d3624d1b3554eb5242af06f5a93e6a89f4295e5045aa4a915eacc7f9aab1)
(k 7 11 0x6d48c142cd6a2acc79c92f2120a5a90ab115627d5e1f6915e88f0d59dbecaf5389108f48af4af0ab48a1567130b64292123c13e431f5a97a2444e96b21578d50578fad5621215788558c7c5595e0ae875aa3d9615e65ad42d64232cc35915e6590a551f41ed5e21d9625d0a9159bfc0d6914285ea444ad3b55c860a2054109b2ad9647897d34cf21156438ab9fa456ad7))
(br 62
(k 7 10 0x6d1665d9134155e810da4b9761ec6aa5d5e1aa7dabd6721105355020d73baacbb07b0f6813b9f6af90a7423e428857cb5d56204973e47cb5d5e33c6d3e47c99f1b5395327266c7c8b84bcf5fe4f8ff82abc594da2adf28559a44414d59194b7c8276cd6a9b54e0f74fa1566b1)
(br 56
(k 7 12 0x20a9b13e4153666a145597a2f566990ff35d7a538f91b4899aebd558cb0f943a1412f39c14cdaa91735c6b19e873364abd59a4432d1f164bd4d821dfe54dae551ae4d90f1d19627d0b091aacd0bd2b93e91598bd122a767ad42cd0ab1)
(k 7 9 0x10e9f1667ca6c26c8759a6465a742ed362eccb7f85d9ed5e1ecf96b867a6cd72cc1ccbb3dabd33211ae5d86b90e855987b10ab3578af20a2cd0a9b5e853be4cf13e32d0e57acd6a810af1564855ecb29e460a72ae768f0d755b2df219aa7679393345590e55d3e851172b90e4fabc5590e4fb2d6691))))
(br 146
(br 68
(k 6 12 0xcd226668cd13f295ea448999a44d56226f95785991e51d5713166cd5ed047f90327ecd57857819f598195e997f9542ae261d5fe912062d95ecd59c843fcaa1ff39243033e9133e50a3fd9ab1)
(k 7 10 0x1410a72cd9a3366a4d6820eea59ac4144df291077558ab4b8af7c89b136ff2649159c849083fd969ace6461565326d662bc85156215fecb7cac42266baad4e11a66ac4bd19aa7918a76784dc0c6693685164474cd46d24668cd35c8b9ae3599a9b48af56610ab32f45591b5384d9ac4f50a8759a4442ac5f271))
(k 7 12 0x2d92642996913fc1f25b24c8bb2d222450ad70754899a3fc9b35c3aa446ab34b611748b5d961564fa450ab313626dfe6b941485225043cd36538ee49c859ab510a2731f16acb2727ca15fe272d566ac4668854e4f948882a3e2062f39588853351326b1ba087d1d4b50ea3fc4c8e62cccf1b5ab3642af)))))))
(br 101
(br 132
(br 124
(br 139
(k 6 13 0x2c4850751952224448a6d6b0d00c73d9ca4485598911ac42a4d5621a935a8262775ace49ea15624349721a9f5da544a8911b6aa42a845a8ff24238aad2a13d42a7c1e67242a4d621166d21542c5)
(k 7 10 0x4a98a50a1b2f10e5582ed2a62cee42ff09bcec4be6e875893e28442b152155cac4f8b52c49f276ab9b862a421ad2aab4b84092ab5214254a139a7216250b14f5428bd2852e4b0ca868486c2aaa858a7a9850f1b))
(br 89
(k 7 10 0x12ed7091254b16bc6c6b842b5d622c4215af058fa7c4b90f3b07323dee3ddae04b4aa5cd74f90d2771b23c62a7b2943cbc57865464ad4f4fe2b8214919ec6ca192981cdd0e0851fd5b1f16a4653d48863429315553d4ac6daeff12a4891657895091a9aad2e2048512235d0ab112e4cd0a1f4915da553e16b4b2861853da59ac9e929a1bdc6292a29ab0c34ca8c82bc74b5a7cb19eccd0f17)
(br 75
(k 7 12 0x7d25421d8a4aa847984f50d978f53ca0a7d23694a2e24502954faec4f87d284c58b87d0fa91285e6af2661e4ae1cc2865e7995c50da4fe1cc9f24c8094369248611e642ad1310e33d3c83ea060a07338b148b9ad2aa28993143cab4fe1ea7d07ba0b31404fa99254da0fa9db143e8f2ad0d6959081ae623ddea7d25522ab)
(br 152
(br 54
(k 6 10 0x23ca111eb514d9390a24e819c54d0638d9057fa153eb110a489424143e9e532af093a3c8521899284fe46c6bc7d173588510e939ef41498850f7414fa99284ae254439c44ad3431a1562ab)
(k 7 9 0x7aa442456227d769524e509625784a9e556c51563cd3b4bd222acf2bd16241493bcd3b142ff5789dc7c628af2755a145595e0ee555882adea915e85796291628bb2bc7f8a140ac50a1622ba2e43a6c9308f3c87148aad6a5f))
(k 6 8 0xa112193942bb0a1428953caac80942af0aa27c933691942881434ab4aac4588b1484fe1ee7f2bcc21ef2115f2715f1f25e8fa4ed73c87f4cd0aad)))))
(br 144
(br 127
(br 93
(k 6 8 0x9512b3b24a98a3233d1c2666249433a54c53d862a44b559cdc0958cd34f616a9b12b1998c9c598c57c81e52af92cd3f17)
(br 90
(k 7 12 0x1224c5327c9dcad12256932891325692a47cad2c512255f2ab0b2137869ae771ae792ce6b9fe4647cb58f3310f2d7448268f3317ca6c3f83fa549da65ae2069526451c7f4a8574cd850eb30236026292a5d21ad51374f6463567699ae89ea546ac648ca267215c2834d44c7e4e8f)
(br 89
(k 5 6 0xa1254468734a9335d0ae2550f0310d32903929034a87340d8a91)
(br 87
(k 7 10 0x628c55155a7b18af915a40c4f9564a8298a8907d49d03928a16a88912593a067b62a442b5aa43501202ad11f3e95b050fa47d5ad513b93a07253d898c144f89f93a072544a74328992260a17450d34278a139a076162898a1a7721a2769162d844cc65aa6d)
(k 7 10 0x4d274829033e64a435aa790ca1fd2a62a4a1edaa296f948e2e2732382a7c3c87f918d749c92a0a8928b230fa23f4d3d87f91a753ead0a162925264225234fab4c513d6b8ee953c92524e954887f21c51d1f93a7c17e1a4047d4343ecc60a4a903929dd3aab)))))
(br 107
(br 90
(k 5 8 0x1051670d11d479673b21a26c8ea6603232031723282a0248e1af308fced238688f26602ab)
(k 7 12 0x1274ec144cc5c20a80a1a7b4ebcc919013e62e45c1f53b2382a7c27d5e46d0d21ac53c8979319da470d4887b2469f24a791273f4eac424a79093cd4ca92a74c58086d24a910ee92a74c527691a561a27c99254b113e589e4404fa49491c344492b313ca529d82aac80a1a8289ec352ab30f63cd3b15679a5d2386897a767b4a60a1e69d8ab3cd2e516470d24ea49124364627d2f4bc14f2ad))
(br 87
(br 139
(k 6 9 0x2744ec948da974511ac511d4cad42746d98830a1d661b4794bb545986d1769d2d662fb15648d314e94558c141567d9296a12e812ad8a0fa62a3491285aaf9)
(k 7 11 0x10d3ec82a1b2720a224b320a6293b3181a7ca3a764b86d25c4bc06360d54968f0128f059381f4b5316634781aac1ab1da3856b14d54b8d593949156949459bb1493c042a96a112ab62cc6064dc438d598d9c4ce9b2786898a8b4749e0b232022c60a25e1a12f1f40e8a28f0324b0d1620ee7d4ec14d598898c0c94a8a4c5236ac0492a3298c164ef3))
(k 7 13 0x80a1a9d12ab31aa21b3912780b553ab11234c89d8689caac59a658a3e5034352ab51667c8b348c55cc60646c2cd0f2f48c1deae2ad2e2ec977bcee1a09f3cca3aae630310e4ba5e356470d93a444a8954884150d4064e7b202d521b1d4e90309598c344364621a819de629d0d580a1a13b254166279588434f3230ab4ea5d5a1e6973e576101478534ef2786c8cf9047a260a2ae06356020b25f86cc56a9b))))
(br 90
(br 124
(k 5 8 0x21c40a55ff190914c52b170ab9ba2e1121851eab26c3d531429313d6729543c6cf7)
(br 89
(k 6 10 0x20a8095f171ae12d2ba660a2724b4fed74abfc3dd2212a8d9bdaeab1fe7a844cc5013d6068b93127635e824f6630d1234ed33018d8ab1fe62a02992367b87f9ca06958e87b9847b9ff3d3ee3287)
(br 68
(k 7 13 0x10e1ae2b9e497a1dff310b1584f59188fa4e8baac934bcb12064bc8593da421cd77f9561ae4d9151e2be2f3998c144c64e49c79956af156d78f8d71626acc62e0ab9e9e46bac4389326aa1e37010fb8d8d77b91b7f84bcd543bfe5a35c8f117579aefb23e7d92d6b90547bfe7319)
(br 145
(k 7 10 0x3f85743cc44392d4e5274ac741dc8723e4f191413084d9564384d9e4d549cc64f0d08f2ac817a83d50226ce24295e624f4f511f1910e2747a95d1e2c4574d817d1ef549cc64f050f58288f26c42aadae4384db5c52d025e846bd4da878d82ad1ed71054c90547abc24cf215c932fa6c15dfe1b63686a1e4f010b14d95e4c42faacee4043892b310a280c350f03)
(k 7 10 0x4344b5ff1915e23aab6b89dc6ca1a371d43c042555623dfe40c15d1eff11d55bd50e3fc46cf72c52a47aadae26449d5649dfe8f5789d24e8b8bd0e30d43a6c489367aa4c7fa0a8b847b5c878da0615c9393aacbf31)))))
(br 150
(br 72
(k 7 10 0x9f10e4faccbb2bc10b3d3592a7baacd51665d8ab1aa7cabcd627c8e939215f2ab0da52df2af2723d50ab34389e891a7e4eab10e54c8b89f6b90f3d42acc2327b479174faed2aff24a7a8bb2cc47d2eab4a87aace5e23a7aaadef03)
(k 7 12 0x4c480b5c3e4e28088f98bfc7a89541536bb1ae20a4ab5c4a9423593d3fa1dfe11b355324aa1c82a7c264956bbfdeab314240c3b8daff4a901131aba8aff9e9ee1f501132368c647cc480bd60aab0ff7aa0250830902ff0d7019e9014c440bd60aaf2628e95e11d8ca842acbb4acc5fe1ae5583b8c6369027d579773182945031aacbb3ec16029d))
(br 78
(br 156
(k 6 10 0x1fe958c895868954bc48d5e6bc14f756a042acbd4492a8ca1a9123a1af270cb3f86a322b51924b0315aa2c1646b120626c8182a1a125205565ec151214f26d193dac43dcb6afa3aab1fe4baed2b31)
(k 7 12 0x20a7bab449dfe21e067ba847b91b7f85ea5e58c9606829610bb97a0a9b86cc41e6573549f1ed5e1af1b12f275591b236147a5b564eab438892b60a49c8183eb564e6d07726cad939ed63010918c93147425523197f88ea325597a8780891c0434c6426cfa26d2b318288ccc426e622548735e32ff08eaacbd43c063614345245011423e92a82cc42ad2a588b143c760751))
(br 72
(br 156
(k 7 13 0x4c446d6257966fb10e4a89ec744ac656217a893d4559ac7c9125597a12f7aa1566870d5448813e4fab1127558d759a5636ff2523e62e4c4f95e84fa5c7b1ac4b9f287578973e44a90f275589f2ac9da1d661f298c5c3292a870ab59b5c98c9d630d01ee1aaf2acf22f4b32ad2a23aab112af21a4bdeab343891a6a3ccab3fd2b251670d58c0c86886a328710f175987c8f59dc3556f7)
(k 6 10 0x2bcb32622ee4a7bbe408759ca42f4ab1aa877acc421e6292be636ff0bd928f517b2594897bd45ec9663032367b8c540e4a236979eef510e589eec50fa62c966226cf53ddf30d))
(k 7 10 0x13111757bec4392a15a40d142acb3439fe36ff1ea4c4f59785b1ea989fd2b0311759956f70ad246ab2cce20d791ab42b4b334c6459a46f5408bd2ccaf0e2ab98c143ddf22560627d5e46cf912a55c15ae22e49556829f29f23a3fa55feb1)))))))
(br 106
(br 102
(br 89
(k 7 10 0x8189d9ea8f11a50abe8e7b121818a73ec8e89b90c0c25850c65f70f9da1c7a91b8790f1ea29ea71b8084ac850114226d132911d484f697a368781a7c1fcf64f89f0fb3fa84ae1431d1f7190ae35c6d0e14c8b4ec449ea8c94555d219ec6d2eff04392f3b909218d890cf4256431911b4a9120e3334295f317c845cecaba6c9e90f0f11254d371b808a127650c3df717)
(br 83
(k 7 9 0x187313d43d64644c3c21ec33024c6731944bec4492e5a9172d33b3689dcfc9dc8e1e22e97058a4e766d06d2d527238d9174ec46c939dcfc97186578b1499432390c048c8898081667623637015792748425643131ea16e767dc3d86f9)
(br 87
(k 7 12 0x4fa2ef9226f509f919233e62e4849888f90a04918f65979c048b91b79839c6c5b1ac405e69b9191b1198d92135bfd2e51c48e4e3ce370123258477127a3a46a6ab71990bfc92a02246f5948fe28e7d1952390c0c1de027a94d8cc3cf6a1)
(k 7 9 0x206f52429f9197c83d8d67dc3d0e951e644d0fa690f43a46a10f98c8469264fc8c8dbe42ca2602b52364588544881a1e7fa1cf63cc40c6c3ccbb21242ff4b88ba37312d247cf21e6360caa11f643011239287b13f2380c0d36b1))))
(br 144
(br 127
(br 89
(k 6 9 0x132af12b03095b0a32971321a48d87f4dabd0356ad43488f09ba69327b57834ab447a6d2e2364d8993dab4348f69563881a54c504f4da850ea9)
(br 86
(k 7 10 0x6187f819428b07721b032f9429b20623cd226c8f5787713e4da84479a43cc999f9451d455a6abd5227eaf4dc2855f2731c4794252e3e774e9ec2bd1e2762be664ec588af49ad9e61a1dc3cabd8a15c56cf69d5091b13b348fa7b1013ca6e3e97)
(k 7 12 0x26449c9798a1a910571ecfa9d0fa434973c93ab12a41333147e022069dc8e1ab51234d88f9dd862069f26c8fa5d62951221dd2e12e619dd5225c8d0971ec8f3baa420835a5e621073b1eca5a466bb0a455ec50f91033b9ec4da5c247010b749494f6296f9296939ecad8d6978c8f91ec974da755e10dad95b2b89735825a5e3e7704eabcd3191254e9133aa6d52a1)))
(br 97
(br 124
(k 5 9 0xa10fa122a72a52a6292b1531950c3c5495e0aca9b1926e4e9d14d8c83bad26992aa54313)
(k 7 11 0x1012d440e6e43481ab495638a10a4c0d1345ab5ee284af14257a3c0d7014e922a714286a069b101a187747aaca32321a49c91a360214e1dd570d0ee53c052a21a9110348abcab21aa9629b447c7740d2a275420d681a443b93aa1578818c71dc9386a541dc874960627e872461d67e7786a84142af13f9da46778687781b15523dc89da48195e47c9c2a8824ecf3aca3a87a061d4af89aa447e02819e55a7b))
(br 87
(br 121
(k 6 10 0x27a3dab493a844954225d2712f4556c0c40c733d8a79188f284439f52e4fc56a7a4dc8e4e12eada2c041dcc721cf63683cab4549222aa6d2f0d136369231b61b31)
(br 129
(k 5 8 0x314a115a1dca95098b4725c28676b303dd255a0973dd258a56d274760209b49cee1b23)
(br 128
(k 7 11 0x2850f3b45c3d8d626cf3230b3439371b098c6e2e1f27913c7c966619d8569e44995426cab310f62746d1851e314f31d91d7421e1a4ed2398917a2d2c57c2b52643c6e761624dc6e2e1547d11f312371d91a5c5589b8b8aba5c629424dbe67616cab1ec3ca6c3dd0e4727)
(k 7 10 0x1369d1371713626e2f3112e26e4f191174e87727cab45e4a17491a2e55a7632a127a4f62646ca113bb0a7aa98bb143692e18e7b1b456a5c3d92e62942ab11b53891284f64b966879d853d0c6b15b1b26c8d9369f1365091eab2ceb2ac22b49b2a9ee470d))))
(br 137
(k 6 8 0x770a743cec26cee53c8c91850c8c549ed3e23c629b43b891509ed56f71663dd562a54e1ec92a448c936a950be426c7d558a3a1d6703)
(k 7 11 0x1422aca929c97142b39dc345089d29c972ce770109da5ea7c350159c0c13b369961a2770d21a81ac4ab4a84ed2f03206b113b86a9d8a21a1f3254364eab50a449d9422c51f04b9dc3baae624c4f948e4e9d09998966b580823676b52760f2ab0a93d9273b91c7425e76284a6a4e472786850d24919670125e91a770d12f3cd2e4050d91c9e069b)))))
(br 90
(k 7 11 0x3e49da5a89226043ce64e8986a4449d1b80abc5061a4f43cac6022370124e9cc366223e0f2598da070109393897b1e070d449134640939da464f0d0798dc05f29b202579fe435194c6261fe215f71915e46d2f81c348da070143acc7b91359889d061a44e3230c8ec8e02ad)
(br 84
(br 124
(k 6 9 0x1271b4b421cd296c64a0c341ff2d3892d48a547f90d619254f51357b140ee49d37139292596a32a1035cb6324e61a1572d0e24652d50d6423ea2b0cf61e28626f5)
(br 140
(k 5 7 0x69166f58dbfc255ea59c3c23a7fac52a7ace43d966284b38786d31c44eae63acdff2d)
(br 148
(k 7 12 0xaf56984598972ce3a18f034d90f40c2b4c529e1e0f69386cfca2c8d867110f21f2d2090316713a28873dc81a5c43ace3aa12068690f0ea5763f0d40d2a10f0d2272325d4208793c344ac0d1362a4408e3598b5138825cd6954885592e9521cf75089586828453d865b2314543ace26f5)
(k 7 11 0x4b45990e23f4527e918dbfc28495488b30872e8eaa12b68b030f659c3c40cf7498f6314971feb343844cf75092b0355c744fd1d618c30f79dc761e2451d8dc3448e062b5fe4f4979eead0977bb163a15a4a9671b12a3dd8a21d67031ee3d9670f7a8f34ec7bab47fa769515a4ad349998e7a9031dc9dbd4c548a5c579fe7aace1b39))))
(br 78
(k 7 12 0x1312864f131430f2763e49593c047b83ba5b318993624703227314a823ec793a6e022367c91d8192949d1d87a1c61a627cbdc9883bbe68b1350aac98a3246c9b80881a1e7721f192328dbe48c8777cc4d42af2023fc4d93b7fc649fa46988ff8cce52a3fc2bcee1ed37011fe87c6542b10a4bfd623dcb18ea522c5518c945186950974dac602ad)
(br 72
(br 88
(k 5 9 0x13122492a62c510362931207352564a31421cab4ee4e8907b629133f4c61b39)
(k 7 12 0x22686a52989b4970f993a5a47e1a4e5233e61ec31422865a1ee938db290a791cb5ea272952840daa79183dca791a5672f5878a10c725d298f9233591f23a6b9ca560624d0324e11bafa553b4ba62f58688dbd4869394f5eb0f10a50c5c7a82bc9d43137caac25e1a7c8c53c898a1a46df2a12628789d9ee1ac543925314f54a5310fa1eb2750be44c5355093162cb626af))
(k 7 10 0x21e81898a32957f88ca1c57d2ac740c43c3deab30ff4a831d2aff8cac462887a26c522687a85864d81f30f4a9c47b92389a85ea091bd626a1578629312a7194aa7aff12f3589731d2a46d0343d0e1428789bd5672d)))))))
(br 121
(br 103
(br 132
(k 7 10 0x11e3baa480a1a9b09712e8f0a925d1e5d3357a4650d1743ac8432931429eacd5da843aa0a09145c9c21d5218d3d48c6d8a18a86c0c869a440a562064ef55aa9c484d25e8308e72f7a87aa767904ccbe7673539054850d0c73d9f44bcba46d01484f2734b9054983ccbc232612064f0521a50c8536ad)
(k 7 13 0x12b253145d98a4f5190ae314d32b53c1413b2112f1b5d854c8451521568a9245455ec164e9b0915395a23f0525a82c650d5abd421a8ca54c524e9b54820a7b4b936a908d9252853b3d9a52e1a4a11453b9e4508ae12a2ad5ceea94dc855a5a86725c93a3690a6c8c84ac649b90a8576ff080c6d421018da85764056acd))
(br 75
(br 132
(br 86
(k 6 8 0x951e48507b63d6c1552a4860a40caf2f68a0fb2f7a97427b013ca0a4a88f35ca1909cc2bc3b956024052a2b6f51c4a19783cd6c95909630d)
(k 7 11 0x4351925ef50f53eaac8dabcb11210fa91578cd2143ea457a244486024cd21869eb4d549629b0fa26519828a92448da2e97c35013a88da4e7d4bc8d857a5a5e8d7aa9c10e6b0ea7b0f58d8f53dd343dced521772745d5f14e6d5581dcab3143498a1b032626ba15629511722f0d12236c652b4a88caec8cac50a2ec870ae8db3447cbdeaa1))
(br 129
(k 7 10 0x4ac50c94488174af0152642156852742f4ae9113a559772198a6c0fa50c949cc352226c892b68a28456cf6495312ea6c4ea4e59d2747e8aad90abc24562435522c4a99094220a850a92564a4e54586a445083a9761a4a847ebe792ee4b214d9290a91f4add163f2156bfc2acad4289520a97a9ca1488a711f48a545692a9791b2940552f5)
(br 134
(k 7 11 0x2f49ca62112912c68aaf04e676a934856d157a514b157b5c4be724e552f51421dc589768fa5447e8a1fd1f3e856e767b26cd2ad17656a85fe2ac47c774aac48fa6612c7b26cd249ab5ae0794d82e9dc9b224ea1eca91e55b451123e89b28a7b56c1414f5f8da668fc955f21)
(br 130
(k 7 9 0x4da444da7b010914dcc41f4cd98856d16031f18e1f42ecfb514e863d35524c523190f554956122af16117a4acc522ab8fcb44d89a2c5122ec498eeab07f9ec574dabcfa0b12edfe690a93d962774a83e8d21f4698fbfc514f6af292495194eb5d5b21)
(br 128
(k 7 11 0x2bcad8d9634524a7aa8a0d295494a5bd5458daa435c54bd52a246d72be7b2d1694d8af9685d93a514ae9b8b8f52bca915e5887aa857a371624a815eaef550924549624acf5509b636cd057e4a9d9885591f569627716228a9dc7d5a6912558a85fe0fa56d14b2963255788f89d579ec15fa6c7d2ab16b83dc94bb0a192ac59b21)
(k 7 11 0x12512b2d12a5095a27295145429233d152b13364a2a4579425699a54ca457943317ac6c495362bd12494771571f4a827537255087d35c92a844aa4a56e8b1f56c845485d1f4a08f5a8aa6362449d2a4b1256722966b152870bb36a565a15250c945491f2c4bb36a564319))))))
(br 68
(br 102
(k 7 9 0x12521ef510513247c846b90a47c0536b511b20536b1093cc5218288dd348580843cf680a148ba1e3fe4222f6911b9fc84b32506d8dbd5424c49ea6292c85011030ae93c16620f71b80af44c60a1324e4bb1f46d0f7aa0536af)
(br 144
(br 87
(k 7 12 0x13256954751ae14f3b8693b7dad42d4a1a6a4a105a6a4a9d3d94549453c14ba2347b4c861905514f69d09dbece6b556d2c4f68a1dc754891920b0d4953a13247a056b392324f44e8da23d6b4d879652d43cab44fd3b25808b5063d353f4ec95fe2b5194953182c9c15c98c9c98d1d361ed5b03)
(k 7 9 0x206ab09d938795896a9b15a1e44c91eb54d91f15b0313a4a9dc92a8556ff1278290da0877284f624d050da95588285569d568ab16c4354e4d95a695ab5c26d6224f1f1dd560da4e9a42e9dd4e52c2d49d8fc9d5a1274ec95422c4254baab28426cab2ea9c3b8fe53ab606c3))
(br 156
(k 7 11 0x4c50d81a443ecd29d09512a81a0b314290521a4960682cc53a4153543415c93b5e0abd0de4390353a5522ab13d2823dc3522436622450e43449d3a42cc49aa1a24e49dae5d5ea460aaf21a47c2ae4b034a94915663a550ab1206878c33d5270ff5167a7ac8e0a27a58c3cfb1025e92aff0ce255fe82bd63221eb10af3d6375b18647d5640cbd1a4f556d3611badbd54e710f58da3e1ab5)
(k 7 13 0x103a091b9ec041c50e3c96249c5690b1b80886a0a29e07311032be9682c053a0e681c342155f290afa590a45d05938af2c4a781cc52345048a54237312450b3d262428c248d2d565a8b52542b6f55a89548cf61e24a7a96a870f5a0a62958181b5565aa544d9ae578d75acf60213d58522ab2bc2f447a9c93aad233101d5ae85558851855e49d235ac060b2d))))
(br 61
(br 145
(br 87
(k 7 9 0x1211224ec14cd1215160a869f423d521630343435ec29cc1522c516290892994f566a84a0a022a60a31cff2872721aa1d142c29d82b5e42ad0416ce5793890c0c90c04194ad948f52b68b05a3905101a3c85ae9b)
(k 7 10 0x952a46bab45483baa43b9af215684aa440dcee9d12aa91258192180a0acd58a6c48877908a126e4e49c96a0650a1c35a3e909dcc77f893aa49e9fc771424885754a1dea2f4f520b270c7276021ea9182cb450c85aeab))
(br 152
(br 87
(k 6 9 0x9d0a9c164e66a3c4289d0fa918289d5889128e8d2764248455caf1b66a6c2161240c21e370941492a730d48b1496a12425620819dd3b2590893c2415d363ecca2ae577ac6d9aa1)
(k 7 10 0x12d4243bc8481a12cd50aec274855084ea1d2a24509242849dc424eea15d84e90a24d039095584a558e12a912721de4e81a7490a36cd4dac4484ee20a85485398f90112a629370509b2b891485770993835c7aa1cda9521242b14a126e362ec369ac484ee43a843bb143fa6e06ab))
(br 166
(br 80
(k 7 11 0x21e93c644350f43887a1deaa925e40d0f1524aa1f19ac823d2a43d0ea97acb42a50e43d0312b0d09d928774ad65864664e12721c774ec9455976957f9012326d6bc84368873a84cc7d54a1dea11ea94a9290eebb42c2492890c95013d63646c5d8cb55236f584890c944dd1b84bd61ecd)
(br 86
(k 7 10 0x11918e81c0421a9b8291e4155e1337aa3d8ea90549dcc77f8c71dd8618e93a3c2b9264151ea928a434fb638611744f3ba4e9d5787715efb49ca49e5af2103bc3442b5d361dcc70fe42b5d2a1dcd749901126a920a7a9851f09)
(br 74
(k 7 12 0xa092735cff564f59683bbfd270798fb5e421e46b2ee12ab1ea13a86b0c908ff80a1e93cb5033d50e43d095048fa0684c045591f7f8ff86c84ee232c30ee1dcd649c2411f1b80bd58ea908cce41b4ee63c85860db216b93d435552ee12b1)
(k 6 8 0xab0669b4853eac42427d8c81dcfb218681f55f1b80a741dc82a1a80bd552c50814846bc055e102cd23280a1a9d58880b357a334439d447e1a4050daa84ccc305479f421cea20487985013ebd5529b))))
(k 7 10 0x4044055e1572d6bc14a093d2b4f5948569eaa9336031b092a84ad618a1668a17ac3c1dcad514f554881b0cf5122c509157b5e730d03ba761a0ca9d8083b8919e9f556194499f5620ff3bac4b09fe80a1aa923e3fceeab4a8af0af92b34152ff869dd4207782a1ac320a86b5c1ff4b49d3a1ff2541415d8f0d54abd5b21))))
(br 54
(br 152
(k 7 10 0xc34ac848ba36cd50aec1dc87618955dac45892161858c258a2c41dd2b215089526484a427307750d2c414ae4258658c9c4165a23e12856baac42921414cd478852458a10ab11553291b7ab3542af12740d3a40d059688d9271cdf65dabc4352a82b0e423d49522e8d8a1979cc284f5978a118aaf0d29791af58dd2c2bcf5286362855631d2945c9c588d6459051625538855a54ba4cc0e12a7)
(k 7 11 0x43c4a8879ea43ec2a96290f334f550ca43b9ea94c34132479624a48f66abe3e2bcf515e55b5c57b3637011325596216a54a3e1a10e30cee2a5af0d4052a4041867f974ef0d50c84202a92c5ae0a190b5c7ad04254a17f9216bac5564347a99b011567d10547b1466a855e1215048d2c676af24e277218692d2771b1572780b5ca0a5a4055211b46c0487a1b415abd54f23))
(br 145
(br 40
(k 7 12 0xcd08f24d5b2115e1c4ad538bd1c48528aad4dc143e8b535863a660a27462aa47aad50e16a54a6d9a2545688f2b55e2d49d5384d1528f4dc145796a2bcd756c84cd34d945495a086aa51ed724e485aead04ad85ea90a1ab54d8f549c93c0c90c354f2f126569ae0fe2850e3bbfc498eed75589c95293b5d4e31442a855e2a43f90e9d24a27602cd21a808e2b516a1af0d3fe0a3349d929e536b1)
(k 6 9 0x1215684aa449d142cd5885745c93a3c8692a875aa6c4887a92a911fe15c877a9aeb5a08ff1272714249b5d62ab1052c4b62848f24e36244a124e8f2c5560af2719a58c5d36af))
(k 7 9 0x212cd10913b21236cd50aec425860853fa8576498792449d24a1760284a0acd4dac42ed2a2c4953c882af4954889505d9de42a14eaac46881508b148890922a123e938b13362e9b2e866c6c66820576912760b274782c5232719a588b16bc6c4d9f71731d0aaf)))))))
(br 86
(br 132
(br 103
(br 141
(k 6 8 0x47d444ba84142972a53624c86c0ce721023676a95394514234c852f132aa10a9b40903214e240d1f9091f297032160279)
(k 7 12 0x7122e1c4819388195c149998e434e227c9d9cc850f242bd502f7276498c724c538909cd2e0ec811cd273b258930fa8f14e21af74985092740bd51f3b2d85713b30a3c3c90a8131c4348f227455490a639f42ce9623cb3242c59d9ccf61292bbd48f91f6143454a1a711523d4f242a0415d5242a849d9421d47925e3e86c848f97a0ba61102797ab1d372f))
(br 89
(k 7 11 0x8f9c48bc143daa68b86155bdc46676819172ac63cee3eb126e2bc552165247ea68b88bc1442916b17f863a2c47ad47f1ae8555d0c7fa261ae7f8858b9fd2a4ed030abaaa8434a5c6ba15631b2528984cd2e9b22c4b98e4b17a577f858c6c3096a42a6d3e1525719cf735c2b894a6cce7b9fc818c2414f554b1cf72f)
(br 75
(k 7 11 0x55d3331c8ba76558ff23f3b3d9c4515575598eb118e3884f90d55d153d808ab8987f1fe55c052a0f231285352065794245c9e45cab3cb148fa564226cd758c6c4297a0fe9b0c2589424b10a5097a577f87a8a139c6c315427aa2d3e15c4369b331fc818a950c843d4bd8d9330fb1f9d8bd13330bd6b6c73d8a1415212c5272f)
(k 7 13 0x4ac353d3d458de48692a255ea710f58da3f01080c348f28480d74759a91f1194091990a3e0a30caf20a19e5e4347d7ba7c89a5e7ba3c4365e47b1dea6113231c638ff6b9fd362c50108e6b9fd3e40c388c2f51dd1612b0d35c2561a94a7697a2c909cd265507541495618899eef54153e3d505579133dc498c290c1495478868951e63e15e5e9b23d8ea9057c7d025891b47e022c5ae2c54285))))
(br 144
(br 90
(k 7 11 0x8f21a47a6c3bb5c47926af11649849d0cee2bc3ba4d1ec32869d8c58188f26d5e1eec32bd265f050ceeab6b95e2bc86d649319c49a3c23d238087bcee1a434ab5160b4311e49cbd868904d87f9d9a5037f85593f1f6b81fd362648d15e36ff1174691b40a7d5eb3156cf)
(br 78
(br 103
(k 5 8 0xfb0238a6694b9ecab049cbc6986a2624aa123623e4a697f8fb0b2a567650c363a9b)
(br 75
(k 6 9 0x46c40d0520650c8cf655a6c24c9f8d8f6af09d9ec932ae1a0f7234be0ad726620b49466b65163e2764ed36692865e466360d33347e4aff)
(br 145
(k 6 10 0x434d713655a843fcd712727113a19de8a35c7782d24498ab24d621aeab8e84db1c5593649b5cf641430a4f4361cec24f436193618c9327e361271de8b0d287053dabc31cc2938ef03)
(br 68
(k 6 8 0x9f06940d3e63bfc3d88296d3e49ca12867755b5c1745b4f90524a82bfcf6af2729390510547cecd223d42495055787d14e20a7d93d3606c3)
(k 7 10 0x113a3a5ed718eff21a9aa4a828a19059da3e4e0d28f7db0c3ed0561a8e4e5257fabc40d8e1ee7d27e265792744c3b9f64144dc364f3b20a7dcbdae4049dc3d132969dc1423caf86a064951982c9c579ee6b827abd8efb618af13e57c9cd70831f55e2bcd2c709e2a82189eaf1364f98f33349ddff4d)))))
(br 84
(br 103
(k 5 7 0x479a4f6972cc0f275a28ff1270d4a8ff829054343d91eff1fe86c4e4a9b)
(br 89
(k 5 9 0x8988295d5e7b073aba5e18f031a4de1051d66691a6c50a3f1b2b82274792abc30b1cf6ff)
(br 75
(k 6 10 0x828d70f2af8da7c3aa0a9d8ee50a2648d5e7b0f68d9ae930af3d83aa6c7b0ea690c53dabca19983a89a9b27cab883978838d92c308ea7b8f84dabc2b7453aa84aeff)
(k 7 10 0x20a63b0c9da8e11a4c942577fabc18f3b4d95e12a7bc34af11f40d36c7618479a4a10d22a9dc628ea24a8f284aeaf21a8f83ea6d5ec77fd34458574d897a6c8b6188295cf74f843505a19dcaf11e414951d61a9b35d26126c326c40d36c728a1dd8a82abcf723))))
(br 87
(k 6 8 0x46c9b08f1f6c7619254153e8911f18a8f98c577f9255153e971014158628705435019190531426cc7a6c95fe7b)
(k 7 12 0x1aea19547f986c51fe61c14559864cdff2508d136b17f84bac49cc75566790561880b0c61a9c63880c6e469b031e8b0d4db3c82a029734cec4b8c725ccf4d86391e4f9a489136cf0fa4950134a5dfe27c8daac4f9494d9ec558697fa5dae3fd05404479016394b4e54355a25871f0975587b21b234d89733c349254f90d49536671053152e7d7f862c8c539fe5258e55a258703)))))
(br 90
(k 7 10 0x1ff3d4bc5999e23a33dea9540c3433e4e8b961081b09a440bd6470507f9ea95416720cf7aa5433deb05408f709f5791b4bc617aacccfa8c64899663fd13678ff8c855a5513123a5a2629ccf97c0c2adae2accf89c6e1b411fe559869199e3d491b0d2a30ca2c9e0a13657cf47aa563701)
(br 84
(br 156
(k 7 9 0xa298b0d3fc33e1a8ec0c7f8c723b2f818cf86a1e7910d3fc7fccc53c3c679eac738a5486a1e1ed8612f3da770d13b3dc3deaf708ca6e4e525197f9ea19ec71233d87b93abc63a46c306130d8e87bd6a305)
(br 162
(k 6 9 0x10520a89c0d1b19f2f2268d881c4c61c14f5a89c47f87b0ae9f30ccf89a8486892c0c8dc365e4a47fc943797a30c7b3ac348e91b868a11064acf89d04a691b4b99e49e0b01)
(k 7 11 0xa112a3ddea50c6446dfe35e1a2561f4113d878953d6370113e7d89f99f258088cd4d291ea6199e91b1e0a2531319e33e5f1d23ac781847ccc8e9862cc7b7aca4c77b84593630c89c8cf659c961e2bcd744c67a06216031d04fc4d1997bd63751)))
(br 78
(k 7 12 0x61c4d05186f74bca10ff2be36618975892782c0489a32679134760635c63c660a1869514393c1603511191866bd260a2548691d81cbc8ca1a43d0d6bbdc1ed5e465fe24e879ec559261f4f7236bc15021053fd0f55b5c2adae20a86a1f3b47d8ec310d46586435056bd3420a81b1d8631c777f83b9263dc15af2304d9a5fe435056ba5d6339)
(k 7 12 0x63a5f0343c6b9fe1f72f8e83f8cf63c0d0f7aa5448e3a8c849cecab465ae31d1d276205570f7abdc31cfa7a8639fe6918e7d1aef5389490af35e476115e6b8d7b09a44cd662928f50c7b9fd3335e4648e1ef540c143e8c724ca1aad863fc499570f18e3e949a2c15aeb1))))))
(br 141
(br 76
(br 122
(br 132
(k 5 7 0x127156d73d9675312719c9721cf73b0a93d86286d18542bd4b89f14b48a1d672f)
(br 128
(k 5 7 0x59a1c59976951fe9190e1ec5390eb34a843e473daeaa498a7a8e843acc43c8e5ab5)
(k 7 11 0x9735cd62cd0e4abfc25c87508ff4ed2f54862882b348c4c284a78185da85fecd0615992225cb325e87d75524bd6a43c488af12ebb50bfd9b1904aa14fe224b35a859a1c59cbd221ecb319a5dc4da9cd79ec8e1e1525ab5c9719a3f8b35aa044d8f64b88712f2f59a45ff392969792f4894b2465a4bc59a1d6a1769f2bca766897af42cd2a851665d9232d12f2564e0da796b85743ad5ff31)))
(br 128
(k 7 12 0x16685438ff35c9f4752b2d12a2565a4642ae857fa773d2762473d7fcb4fa8eaa41e44dd46624f63ab505eb150e176559ec13e63a6ea646acd2a15e7517a950ab6b966850875999eb59ec2418b3b1af2312a2858aff3d8b542459942ff16aaf469092ae8f942ff35caf4f87340cbb16667aa43c93b54b144da0621c9b4995e9dad63b21)
(br 132
(br 98
(k 6 8 0xbd4faec6baac27cbd9893126321958932f67a9708598a421ad223fc3dcbce60c24f522bd43acc509212cc50af6621cd212765ea1ec209154a4c48af67acf)
(k 7 11 0xab16142acc6796636881cacb313e9b9a8b3428ab10e2ed3e31d1ab31567b4acc40bb97a16ca9a8cdaaa842553e2266690ea112663a54b39d8cd27c6690a4a9edfe126b50a15d9ec50a5c539ae4a85daf67ab397875334b524c2d566bd2859f19))
(br 127
(k 7 10 0x5e8a93352b250a93352a508913364a08759a444f522a962ca49c8c52565a25a81a556b31152598cd5a89d21492aa450b344399ab52b89d2a443a1454a545095ecd3d85a9744296a872542ed42cd4fc645d91954881a1c954f44fc656a534579668d2ae9f9282252f032846bc7d8b21)
(k 7 12 0x5ec4cd71263db36332f12166890abc2255f579892108757c7567171212863a8984790eb526ca129d9acf04ae3a8989790a458a1233933433c314b3b29ee7721928215662cd6a870fa33cca598a72cc53966cf27d8a9112144abc10e7f0ab4a8f2c74292548a4248d3b5aa6c33d3e1369f5d95e49495538955ab366303)))))
(br 66
(br 122
(br 85
(k 6 9 0x26e4e31c80b5ea631c5a8f2877cd2c9188112a912529f475fe54e1227c5ac7410c6b15daf5380cf42452e4ad354ec9749df313)
(br 89
(k 7 11 0x1014bdae639ec318a92452f0f6956385099a4a9ec4f52a636bbfc9499a978634b86698dae9f09cc74631ec474f930c8c63cbeb618d234bc31e769b0ca7b9994b0ff404f73d11a9ecbcfe40cf94047c96b57d1aff4bcd687)
(k 7 8 0x3e44e5f2c70a119a977f89512a50b353ebb11e4988f4383e58e932627ca1d362632335c4a8cd6b98c4798a6ba1d3eb519a1e48716a6b90f50b3646252404eb3d12f1312e43b144b87b1ad0e4cc6d66a85feaf)))
(br 128
(br 102
(k 7 11 0x9b0c6d723c4cd3e33d3612e8ba7c27e8a4db3d42bb13e2766d0b636a7daeb113e43d361f7332470f1b542af12e35c7fd5d174f8870ff48e7a9719e9ea7ca64ecabbfe323fccf3ed12117a9a7ccf4dacc27a26acd3e21c45d7649d314759e9f4a84c62e9f21d36b5)
(br 88
(k 6 8 0x6ba54c512a6b96998ad4598c5578a17f853194896bd1417d3e2855e438a6a7c4a942ab6b8a131455a552e4f56709)
(k 7 10 0x495310ce2d50e63cb42d66296b5c9daca27e9b092520fa4ab1e5a2ae63cb44da5ab5988c5284b326c2acb54d9e68a12a6d12a7f0a1314b333d0f4519ea2ad6134b13b3fd0916a54c750e2bc59aa41ad1eab044abcf29f6b8b32620af5321e12bd08eb1d9e4748ea1d66a926259ad5363fc678f6a906d20d665589f5acc419f574ed6b1d13e2acf64b8d73fc8e93f171773b59c252b3d)))
(br 140
(k 7 16 0x12a59b340935ac9c59a1cd797bec5e858b5d564c4b325c479422c46159a1e762d45e9b427d7a5d9ec9713e43ace5f0912a4b9ae16650a1c2773f58b5cfe176950b31acb1335122acfa50858a0d2a9716650a1c19b534f56655962d7488a90b32865a549ac55a5454ac4589765995ecdab8af2cc1f67eb11664daa58e22443acc43a6c588c741a556aff)
(br 98
(k 7 12 0xcf4744f8b34395f29044ac55e12a919484f89567a4458abe630327a2a64a4744b90e4aa4652112254a72d2d662ff092a6244ac55e12a5890f317f84aea31d4953189be46b92e27c9721df221d9e13e2bcab6b97b310ab4ba2e43acc559665eb3e7a33c43d8435cda595f235e6a5ecc4ca27c91256b113e5596213e55a5d1721d6667cf4978bd4388b92e914ad845995e1c53e5589f58cc4a709)
(br 146
(k 7 11 0x2c5130916796243a8433e261229721cc78ea544a93b89a6c4c5234f8b3438bb2cd9ecd066acd318b8cd44d9efb1622cc9b389422c512334b213e66ce496cc57a08748c43b3ce250a6d5250498cb41625326e821565894c96abe9b98d444cce24f4559664fd9d224fd63394abfc176913fd2a244af112a2bfd62142cf4ee26f9)
(br 152
(k 7 12 0xcdabc5c12e2c4b54398f1d4a86522542514cd0ab4b98e43c7537030cf26d391372d25a4dad52aff12224e4ed0eb52cb3909f5d96627d6acd2572d4a86524542048cb52a51562ff44c59b351216a96a5415f452d59b1728a4896b134dbe4244bd9e8bd4d899aec8b89ba99330d66f35e7ab30daab0ce22e914b90e6bac44f92745cde2f50e0fe8ba7cab26daeb54a85d9572b099b353e5590e6ba6d4309)
(k 5 10 0x8babc9548ca40a948a5652ff1626b8ab2c52e23a99a824cec2812c2911c46bac56709)))))))
(br 122
(br 102
(k 7 10 0x131036a86122a6034d16a59880be54e202a715253be5273b252536323d8a12cc5388149ad6132f24a7c8a914eb30999eeaa2048db0a9aaf2329892d10f3db0ad603230575093e5a91f4cd5e1579ea0248a5d6613e952d44ba443da8576ff)
(br 90
(k 7 11 0x1ff3115701131406466b0d7558731f2ab9d92735e4624ebb7fa5411b3b093abb0d9895d26c0b73f54d8603239e851276711f27f986b28713b49df3132724e5f223243acc2a5274088730be6a21bc9f14e871369313e499cc49c9e632f)
(br 84
(k 7 14 0xff24701046a5dfe2f529406466b0ff4258a1239e9ad7b2f1616281239ea04611ad844f461a8a034d2460c3597c9c4da0f93887b2ccf930d441ee7691c04fa2851a8710e25cf95e83da5c877f87b14e879d83e92736d349dbe5571310e31d2657cb0aa29cc74499b55695)
(k 6 9 0x971e55612e3caac879d850af4b397c245592e27cff5d843c8d0d0599ee77091539684fcb652254a9af672ff9e8ff8984e53ebd0f64f86143ace5e91))))
(br 102
(br 128
(k 7 10 0x284ff4ec55d2a1949b50b3c4864a4ed523fd3b2ae36b3d3d0cf9dc652ab311a4488948d4d3288705944bfd2392abc5093a274ea19eb32741cc929f4a8af2849d2675113b9199ea992af447c9eaf4af7f8932bc93af64626c29d0e06b233e527619d819d7a2ea4949a549d84949a9d9eb5)
(k 7 10 0x9a8bb4b4932f52a112612456b190a6ad5261424896b195e8bd17a53aaf1967bec8c85993ebd262934a8554cb4d17b3133d430908f97a959e84f942bb24244abcb39289117aa117a908b333eaf25166122692845ea7d7695038a457a57ad632ff))
(br 90
(k 7 12 0x6b90e998c567bfc4ec44aadae59c8943c044f9563fc62c259e27cab4dc7c7c99e3146513b7c99f094390122536932622561218e33e4e954890d0ff49d23191f6868917ccc5014250e4049126271272894d86d1364e556896baf43c939909277f89cb5d275584063a652c29cb14aca4e43431e62f99ca250eaf)
(br 84
(k 7 9 0x2841eccf21d429d09b50a029e8f9122cf89af450501439195445599f418985590f3b909f44050e89a1247c84a4e7a1f2ab33e5619f1325e53677092422eccf4884b9ecababbfe329515e1ec8733e1248dae5854119e1ee77212c22be822be42ff0ab21d6624cbd67c267a10ef92261268784b3e56c5)
(br 78
(k 6 10 0xff12acf19f3b24c6789b7fa848992a19e954892735c1f67b9792767c4c26e4a54632ff50a02bd0b0c042846af9439014364646490c95feaf)
(br 72
(k 7 10 0x33cbb09567a5a2563eb312a494752563eab084a555624e7f93e5599e955da843d9394955648c869f2ab27a175398ca4aff3a89ca1c92bfd8aaf12733e2644c871feaf1099eaac12d97d54ba19f1392a84ea252ff10e4f99f09628ff15d8c89f9ec2412f3d33c33e33277fcb52abd)
(k 6 11 0x35c50a5c7faec3fcab508a11567fa258aaf14e1ae955588690e919fe8d579e41373b21d660cb0d404c521cff5797a2ac4996624d566d4a8732bc3a8cf629854309)))))))))
(br 76
(br 151
(br 132
(k 7 12 0x12647ad4a707f50895549194c4c50cd8ca85767b1ea24e30bd542142bd07a9ad22a962a5c538a72d6327a81b47f7aaf5422d4a917a54ca4548a15ea3d8acf176388bb0e642a06c223e7f98f05214538b55da5426d0aa19885ecf45a8e76116b3107381c842f6622141946b81c84bdb0a458a3fc4ed6a9b98ecf05ea44b55d89dad4950735a922bd47d4e324ec8f91f531429892d52d3148ca5eab3)
(br 144
(k 6 8 0x2244db3c8eacc6b8b566c64334d78f866aec62ca4c749c144882d58f314d867aed9b0316a5d966136b509ab38f8950b598a4ab31662cc7d5db160612566aed42ff)
(br 129
(k 6 10 0xb54744dc7ec2f51521124dcb62621c9b8e867966c5488a1668bd2a44b522b37aca431d662f5224e89b14e4daed9a21cc73146391d43acc15dfe63a6d6b31)
(k 7 9 0xab922b394cb45999a93a261222d5aef74e435d1eb0b3632fb1ea9487b25cb38c8c718a2ce3291336a209159bd44899a122b32d5eaf7b09391aeb53342d5267a8c75ec9e630523a2d450aee3218a48d36a9136b504bd85ea8ca76b32261427b25cb38caee5aff))))
(br 144
(k 6 11 0xab33c2ce2e4050367828576cf0c721d22b37fa3449e0287a26166548c782a022ee07659d90119b036789b2ccaf2ec57beca3c4d031673b7f9ec45e6e1668bc150344d561474ce9a7b176972cdfe9f)
(k 7 10 0x3dc3d032444a90b1d15e8185ec150f6ba743d4ff1eb2333ce217a4a93b039883d9670f40c4b9664f84c646bd3dc1523391fe7a9033fd051ff194889540c639562253a31523051577f93a26d2313988639fe98af45593e952746b9057f8559fe91acdeaa980cb4949f645d2327c919ee0a1ec53c8c94b3e061ec94c8e1e2bc50aedfecd)))
(br 144
(br 102
(k 5 7 0x8950b0c8cb3c3d966678c39dc04958b39d8af4ec1433c4659ea15d87b579133ec4bced66ff)
(br 84
(k 6 9 0xf91af2f2ac43505404f644d66157137ccec20a7b3b8438b3829f536136870b3a3a3eab898b37d94d0f655a5cf92ce76ff04da84fb436262548d2444a9a5fecf)
(k 7 10 0x25461a9c44d3b3b8c34aaac3fc80ced1aaf0f96184bc7ca1558ff067a54d33b598c34ecff2627cc9c9757850bfcc34144aaac868b37fcec4ec7fcb52acf5da44508439137ccec1ec974dbfc232fb93b0d5e0a6c664e3b9ec7fa5c7fbe44353649d47898a17fb3d769d)))
(br 150
(k 7 10 0x2859a7f19e255f2910a97a93b9e8679873b1371f66c043d4cd958cda987b19ab3a384a88754bd421d36cd91c3c19a711feb1a769191838a144d9769d0ab2544daf646919885593e54c988bb7fa7d7a851769d1fe26d9a48c9f7aaa603052762f495b0891558b32ac33d42cd0ab4aa44a97a8a92ec488b32ad0a6695210a48cc5775735dff13)
(br 135
(k 6 9 0xab534285869d1133d545a6aa448a72891452ad2254acca282f44aaad22f59c8d744c12b619cbd5532326a2c95e5e8bd51cc33d9664ac2f53e3d90e6ba6e46cd)
(k 7 11 0x3fd0517a0af2f6b3137c89b4c61a3fd0d0a79fa6267c16729119e7c91350889a6e62187133fd05a8895416029d21a7fa0a4f50580a9a3fc8f8aeab4b889d05017c90d28a86c4d054059ea919e30d197d8914c60a2bcbb285fe2a43fed2bd17a54b3e02cd)))))))))))
(br 88
(br 132
(br 141
(br 98
(br 124
(k 7 10 0x1269ba1a77053cec7749842ced0f0f08786aaa4dc1c50f553ba0c98a1a4be6e4361e8909da2e83988854861e0f2bd2baaacec4993ecb9c89cb2c852663b4f093c5d2645d3e1dc42a9d5619649c5cb6851db465d562e6507132c85afaad0f2b)
(br 152
(k 7 13 0x15f52c8bb5c506caf304cbfd3b13227c7721d9688c5eaa3fc5ecbd176b888a774b2825b14e4f9267115e88a768779cf420e762662e0cabd45caacee720cdaac5c12667578933b8ab4394e0ca831564394d2f3b8092f45dae0c77e9b41273b9c8a32ac9f24ca742c34aaaca952f5e74f0992f69e14e6bcbd3e8b89f31c36a9cd77995122ed75587112699214a0942bd22e97b2c5ec450f2b)
(br 173
(k 7 11 0x991ae59af41dd5a4f89f4389f578971c5aeab0329f4c649c5f498d72f4f6272894f4c724242a229ca1a9e9950f2f1324f84ccf63a484ab2f55a0f6976b94550602ff18e53911439455042bc87a0c343b98e222a327dae5791143cf512f3)
(k 7 10 0x25c45d22639ec3faac5ad139e8aba08cb47eaa9f0caaa87b97883246768727624caa9ec446aa9f8b843e7afd27aaac450e5550d2233d7989313f1721af356a9479aaa9e9373cd215684cbfcab1569f19688a764750142a1d661fe9129e9ec74222872f65e7fb5c4d5fe24c672b677550aba09fe3f4ad9dc052f69))))
(br 86
(k 7 11 0x42b5c10aa16baec4ab1c638639ae559a92a35c1f53e2adaebd42a242f5421e691868a6af5ae971ae6382157ad708525daf2f4f84ba64348ae464debd7f842b5c48b1c975584bccc509fc4b89748aec88997558bacc284933cd178692721a28eab17658ff3cd8ea523e0fe956582b2a15ecbc93abeab14197bcc5e95565c5e1a25e7f956cb07d35cf22aaf63315)
(br 140
(br 121
(k 6 9 0x86ad41f62abd22a1dc975d9151dc975e824e9aaf1553f5073b63a542d485ab93157852ad676a7044abd6a29a3ec557ad714a1dd0a12fa6c557a10aa514d97927a0c556aa1)
(br 127
(k 6 10 0x4c8998fad47eaf44eeaa5d8bb428c72ed3b4ca544e62a5285dc54a53593913e5d9c49da5662cb2629da6a80976a1132428bd32d3b4393b32d8eb30b52cc55a9f15658ab4293119a50cd532d7)
(k 7 13 0xd72cccb0b58f9974d0fa6b966990a12d86515e9a6b966bd16a17687abcd74290f9aaac658a14c8c725c51942875e84dc7c21cc749b2c4399659936bd9c84ca84cb12ebd5d87b196871352a50a1b56a9905731d322153e3daf5af2f05aaaa8310a334c73dc3c4ac04bba68c7044a4ca75956a24eaa832729112ebb988bb52832c9921522ab0c74c8916590142a1d673b)))
(br 128
(br 90
(k 5 8 0x856bbcc509aeff15617b537f857d0a4cd94aab2e2e4f44cd9436d567731)
(k 7 10 0x18e7d1fe52cbb8ba76cb1960a3669b45359a7b19a97aa9940bf311e67fa5ca6a825059a896b94d2625152ebb5083b90f412845192645d3e5a4ff4ed0e5f22e9d93b2acd7a091735e9a89658ab45d3b3fc11ad717e2e17d417f8489569729c879dcf566851227e8653f50a35c244ee6b9ecb312213e492adfa244fd42a5d763fca08afaabcd8e95))
(br 134
(br 121
(k 7 10 0x3eabc4baf48a87152881a76715aa9c9ca76535153b8a5272a0c5531a7975244819b4852d67a9505799ca721e9e25485454eea10856b8a54558e0ceaf21cd70a7a7b4d9da9d6a8914a2452e4557a206509134d27238c556a9b)
(k 7 11 0x16650af4509156bad418e2e4f956508872954e45c8baadae16a9f1130f13e43acc4b841195661570f44b5d7a245412d48bacc45e9e2ad173ba8455b5d76850d7559263e41e5268324448946d74386bc5c24d065d91748be4ee0d74a842b5d3e2ac9f21d22b310e4fa967a0bd4f9ae43cbc989f22d50f3b0a52d66254c938a85ace4bb0e29ba769cd55f3172aa27cd73caad36cb))
(br 152
(br 68
(k 7 11 0x79a6b2c990cda9a142f50a334ca468f92f5153c842a4c596bf172444097a4a99d6b390bd18e5e932931963e95f49a1e5e52c215235f558b510e4fb362f2b143558519788526a997f885223378bb5c5292a668954557af3)
(br 74
(k 7 12 0xfd15427cb6194fe7ea14910770854b9173bced032a88bacd375e9173fdaebb12b35d320839da4de6c71aea08638aa2bcd72492229aa82adaf2b50b2c579362144c99755418cb215224f92f2ab179587719d7627c632ecab32c42a65aeb5)
(br 80
(k 7 10 0x45cff1969f081194ce4b8eebb22a428816697af31553b94d594cad71fe8b8ab26466c5d3e2d49322e5e9329f5d8ab132ff26e0dab5aac5dae17b15295e69b12e12e992f53e1dca735d5625cbd798335465a97c9b5562e14a42b2c8bad44baf50f2b)
(k 6 9 0x18f3917a9f09f3390e63d3c9d9567992b10a9f66a9c5e9761f3451025ec56720cabd1facd4fa6ca29154f9763fd3b2ac77aa89a94b559e9350f2aa97715176a54d8afaad2f087aac5e56cb))))
(br 158
(k 7 10 0x1e6c735c5ea3e215ae970e224596a52065e825d764f9af411950a31c48a1c20b5d96b30b5a695b958bd18eab0a78f8853ecec1ad6a2154b1787840d22951f5e645cff2768bc3d66272cb2f465cd45e93250596951fe5588899de61971719651aac53bce9ab507b97a2e2cdfe05b4faf5e65055350d174d50f55a15ae89)
(k 6 9 0x1ec5d9e67f25c65a1c4ce2a3cd763e56a771175064e998cb4ee6f4f1e63e48b90ea565915669154d4f95aa6c3cd4a2acf30b5518876593288c5e2a176ab45df32b))))))))
(br 121
(br 138
(br 134
(k 6 10 0x18e6b83890f49145535375f15e5089b21c7765d562f33142285161ae4b936bd10e4ba86b612e53c0cbda597606e3fa1cd731d972f)
(k 7 11 0x4cc7f9562ec8b31d5b270e20feab50cac5d94d2147199a5628c518ff2b5585b28c4c90a38ccdfe31c5d9567f8cb63c9c6b8c738cad5b4906b1f4a0a845aaac5abfc65b1e4e17a505426bbfcc7978a3aac52b1e57191764d89526cb6142cd388369f68a0b651c9d17558951324286d25596871364a9454cd7e1b596717f8448993e92a8706d2554949a22818a511695659c58f31))
(br 152
(br 134
(k 6 8 0x13b03c8db4d5292b2f0389b54a157b2cbd0b1918a1e59614a50b2d0a2948531499b2e6e196a517665a163317)
(br 99
(k 6 8 0x8932c2bccb52897594cb2733b4ac651118a2544ca22c5558498fb059588b12a629115354a4454d36a4d9727)
(br 127
(k 6 10 0x2eeca294951b5972f0854097a52cda10a4bd5d2b3b0bd8294a508bd2ed2a629972715e4b90a2ad7a628bf284955d83ca4c4aaed97170bf127659f60a32c50996fd528991969dbf52b21)
(k 7 12 0x4455b3da7c97222bf1115f97a22f5566a6c93a425e92abb10a45d1922e8cd354a22265c9c6699717aa865c446689b5d8bb65c9e0a2668515740d114f91265a948899632e2f559b8cb40d1110a5e9965dc5e8a811571578298b1148656176851769512617c6d3ec141e4b61ad46554dac59394519685254aab162eab))))
(br 82
(br 134
(k 7 10 0x26f1d4bc32e6e9d90312ea124cbb18ecb97ddc50863c86066585f196651a52222e63d74c2ad27a25c97a9d0f15a5fcde3a54d334ecaba932f8ca143690a43d33909338b8a132c31cf25a9432114b4188524ca936c665f4d)
(br 99
(k 6 10 0x933887b22d961972744cf43f8f65248945996ad08b4ac3eced265788b24e6b65c6427b3b12a54a932f21d378e887958ad07b22c87a4c464ec5)
(k 7 11 0xaaa8432cdac5292284cb8cd344f8a12ed033f92ead09f2d4a58a1819fc97a498b1122265895a6f1d5092f4752b0438ea9b3724e5f9173f94eada485f86518d4e4f8bf65ab48199657a267a214af2a216b2fa6a84cb14916b4d50997378ca048e832e6f1daa8c526e909338b89f93ab6924dd1718a56c9c2eccb3ec867a197271960ed4950cbca494265cdc59542aacee32ff)))
(br 75
(k 6 9 0x950ca196024148544880c0c80a32bd4a9ac9b88131c9ba9aab93a5e2b656d712aaa8aa9966e4dc95555fea1056c752f45e8a4cc50cbcae93336d352a475172b65dcbd0b0d)
(br 68
(k 7 11 0x1569bcac95a6e9795225428e1ab59c8ab3fc53c350b191223396a32caf27911548ff276c727b370b59dc36063fd9b21119828a329d6aa285092a5f996b508708765a4c50a6d6a659b90f48443c8296a798c8429acd79e93da1c9d562072121f1949d8e25453a1e35caf8ba149088724d43136a7979338bad61b4d)
(k 6 11 0x66ccc4f98e1e4553350236c9eaa6512f1572735cc756c1445d2735d5a1033750865977372ae3225f1986a1445cd73f90a214659b9370775dc9d561b61a0a91b64f553f58e95))))))
(br 101
(br 127
(br 161
(k 6 10 0x4bc19c20b3998d5d27170bf07f8aab66f1d09b9ae63c54a089d9fc91aaacc63a955a554c735c63a967b1f1059e882ce4a096b019883b8a1264935fd54ad8a87119489126bf14663ab54b27)
(k 7 11 0x9894b194549cc5c5290135e6213f317e9159cc7c4f95b5693180c9c5d97e0891b4aebd4f85da7e4e4389b28cbb6bcbc27cad18f398f8a54c64e454bd13f2709941922c723a4353148a1e5f0310e638c7569761670114a59ab6ae27b1f4c45d8bb20c65fa465273e412ac78c9558bcc6733b))
(br 85
(k 7 13 0xc7296d744c7c222d731e6235df32b04d9fcaf3dcc714d9ea62d78f88a92c5f1f22fa443e5159ba6c17c890f22256a3690a71989f2d7958ad0be48b1caf0a1a24a19b69a1ec7717c5a90a5798b5c214da1b51217e3e9f93d4c62891988917c8f731e3e15a48a264f3b093a4d6f4394b10a36ced5e4549b56836cd442cac57c7d3e10a4492b3115598be5224e49bc54f922a7ca9b4b05f49d0daf17)
(br 99
(k 6 10 0x52cac48c9c2965614b2bae889112911f67222448a964e930ad529226b83cce51d2943e4899ca4e9110524ec53cb5d261313e4f3390952961a2958a8cc74518933cb5c2264e81865254c59ca450f2f)
(br 134
(br 139
(br 161
(k 6 8 0x24cbb2444555a24d7624d4abf2be296aa5564e9f27a4f4a1244f6af091328933b8a50a5aaa4cae87)
(k 7 11 0x314b59ccc4a9aab15139afaaaf909f2eeaa143553691510e498f66513e56976a53c88335cbb5ad347ca5e1e4a32d45a8db550f2369465ab5c42c069a1e48525451922b3032a6cf226d6a19547150f25a88712221d6a9b32be6734b14a579765153118af915aa53c90a2bc56a9492404da10e4dbe45da956a3e4b321d233b))
(k 6 9 0xa6c7ca697b271552964e14b2743cec1669117a9b7b849c9d7e2f48c97b274f89310a3ca7dae49c9113e48ce423285529f31d09ba5b5d0f2f))
(br 64
(br 169
(k 7 11 0x256627c8ee2edae930d78f8a51b64e0853363ed723219a428fa7798c9e0a9f1265185d923314d8bb2249389b36912214bf310912facc338aea54f86d1422d4e24a913311422452af91765186748acdae232a53e44fa245092a44cc55f17)
(k 7 10 0x4ad1f13d1ef314387d52c49aedaf2f03ecc60a2ccf9aa96916652ab435ed2a1428d74ac24dae2955f432022ceab3b5d8a11715554a59ab42856701a5c5c4f9ae1fc8cbdd0e095989f215d7e3ba4c49e3a49cf74191948a1e760ef3b0ee9b09e3e4a52cc8933a1c2ec9333b5c988957c8654654a4e4d744abe2f37))
(k 7 10 0x49d15474314da5ec443f8ee2452b43cec22a933f87f11c8f98a3735d3e4753d3146bc650f2f136454951b52624c9b5f89b3b8508a133a6c454f2d74f85a93e488dc629ae4f155a68911f33d9c92b8899d0e13e89222a515550c555f17))))))
(br 126
(br 127
(k 7 9 0xc59dcf412abb9dcc44bc55cdd8b1d0558f7376289311262abc629673b9ec5c515556289da949dace7a0ee4489f4bd474dd2c1eeaa5555d4893d2249caaa9b33cee631f15a4c57a10e5ecbd422949716a4a943318f85d95b5b2aa255773115a5d88742ace7719)
(br 99
(k 6 9 0x43c618ad55c7c2261e07b8fa0e621393dc7d0f62833a56322948facc9756cec3150e2229da1cc3988871124a98a935284a93b62a1d2f2b)
(br 85
(k 7 11 0xc54648c93b9e9552cc5e98a7b9b8894f4ada1c5c9084ed0a89142628fa44a8e9f2ee6313080ad4c54487d12a91277019891714f3b598952b4c54bc7c5198a2f4c54b8a7276aba3e952849d9864453b43b16622aa952846188514ca343b15f32b)
(k 7 9 0x13d05dc4e228fcc425cb38bc048f863126bd21e5e0ee2255e4ba4c428b333a1e762cd550b3a894ba6c6426cf64b96955567018bcdc4dc77262f725d264648ca3f054f83ba54214eea12b5861133d12e528bb59c644d92e4ec9b59c062f53))))
(br 136
(br 99
(k 6 10 0x4ed034bd1f4ac2d506489ae95cc424e439af2f3d8d75589e92e44966872725a63aaa9ee762ac8729656c51ae166a59d91525645a958611a44c543ca56d724556ad)
(br 85
(k 7 11 0xb32ec95a3e59842cadae10a9110a2157a1022fd0d6ad798a2498aaa147274c52b8a8bb4ac5dcc50aa116616b2b7c8a1a7a4f55595be4b387898d0c49e8687a249b947899134387d1f2852255f3d1f228d0f2b4f9312428ba4ef924e15f8ba26631306d9892e053d7eae4f61e85126a37ccadaec528a8290a21442c14c5448d73152e215662042d9374acfe4ad2751d262aad)
(br 64
(k 7 9 0x2fca31174694a828d75a8b598a241e4ca2fd4a4554652d2b5a85d9dcbf0d74f9864550f2b0bb5fa573142a848290a448855981fd7e4fcdc6185dd265e8bd154a4dd2b24e9588b9865b22e7f9bd262aad)
(k 6 9 0x4f512b51662452ec50bf98821d8749508870b635dac9592b9798d8a850a525d264ac9b4f98622e97908975eab48b8a51f3559d86d6188525c509e57a185032bc9da5c6b93e5157a851aeaa9b58a7b))))
(br 86
(br 151
(br 99
(k 4 7 0x2f44bcec8b2064581a61a8fa5c48ace767b)
(br 134
(k 7 12 0xc31aebb05f94ec3a5ab65d98c15742a965f284f645936295771710a14e85448c54b83187f308611946948d744b97745179a2a154a0bb2b9fc671221fd0a5dc5c9759cec30c9135cf6284914d8b345448a5d76bd)
(k 7 11 0x5dacc429763dcd759d2429515618a12ccd75dd4c4488baed660febf22ebb52a2a2ed1513e26c49a0650aecfea50bb1fcf64facc4f86bcacbb4993b26cd73da5ccb371668a85fa9415cfeb318aa2a5e764f51f464529664b9af498288aaed7aff)))
(br 161
(br 82
(k 6 9 0xc311f49dff05126525024851f49c3090a2164ec3869fe1ed8f3b03f90d42afcf6459370df0d09386d257717)
(br 89
(k 5 7 0x54ca987b9b88511a91868d71bd77170fe638c7488856baac5097a8ea2e35c63d563eff)
(k 7 11 0x414639545da26851765598ed7142184792163e4364ec317a18e49d868b122939d8ff8280eec5414f31f1494285f0f27762a0b275581dd56829e40fe93b0d5685a6a24408c78f8ab156ff17a5dc5c509562857ac38682f8f65dc5cc70fe28e4e49d8eab17e63bfc5d9fe1e4bb28d5663b5c2acb649e9a176bd18e3f916ab9bb0e9315)))
(k 7 12 0x4ec4ee4e4ee3eab1194149dd564e8fbfc62a1a4164e3fd0d2eb3b8c89da8a0faab629e63e890c320a63c0c2acc78caaa5561b3b9382ecf67d35e2e1e497186514ab31e767b8fd349d93b8c8ff4ee3e2ec0ca7b2ed7a0c2bd55d2c46a0a18632aacee2eb322e0775dc5e6622e7d35e562669592b3cd2495c657a818559e41568b3db0cc70795ea8e3f15)))
(br 81
(br 151
(k 7 10 0x126892566ba841866bc7d124ac4291798b5d42167512f4619aea18cd4c62885488c510e1958a4daf67256e3a0f75b26c3d90b4b6bc3414262a64bd339052f52e22c9b52d0e098a663f4b6bbfc6b88f97a7b24e8b628d70a549b1656c7)
(k 7 10 0x30c44a031724e2f6560f6d717a9b8bd4c87a4e43c2f6a7271131f6188b26c8a8d726df34b8bc3461b1c21e772bd1f5a9153e4fa47c08787b5d132b05ec164e8f955414d78bcc435e2e21c49b5e56f962aac52e3e1f2bd4d93347d66ff))
(k 7 12 0x22a9f25c42a2abf11540d0e5f8f94fad44f887598d72452e3db145992e3daec4490523aa1a48950bf5aa0c9116922b6b81a3e9f988a14ee322449f0f71d628a59ec2856a9b6b842d249083e92b038acc45e91550a77195dbfc276832452b98a322cc8b149277378e9ec43cad8a4adaec7))))))))
(br 124
(br 101
(br 127
(br 138
(k 7 9 0x4bc1b4b1986c3371439b842a1c3fa7cd791d2435e4607f4f9ae9ca1e5f0d1ae9a8529fa9f35e6e35e5f1912a1e4fa4dc9cc5d474192f1f73751c9b887a3d0d3e5d937041b48ef4329e1fca3516c60ee939fc8daf25)
(br 126
(k 6 11 0x2fc31d563073743c8c4746390e3b937552ee62214bb92c6c18b219e82868a8511a4a82c9e4fb392aa50aee4b1723648e7a9f8a3d2e6e24419e8e8baee7719)
(k 7 11 0x1314f49c99b370c566a732314a132b510ea5a584968e6bced761c49966c6491898a4b391258caee764f45dd849ece6971724a10f3146442c7498c04bb5a91d098b1545a5c048baee4221444ad45d5225848942c9453c9dd14fa1546548832a1ca9acac742841926c70fb44a1c98aaa7d9dd6b019c83bc749087721e730126a43c659b1b)))
(br 102
(k 7 10 0xa6c55af1906284fb15fb3726235c9f62a03458ba043e85aa262e22e9311d4ae2e871558ba7d8a27c98a720b38d6aa939da1c6284fb14afd14ca24c9b5a9310933b8ca4dce6ab1780897a7c9d93b32a1e331b)
(br 107
(k 7 10 0x4e65f0d0c588a32092a9522294c53ccdcab8bc8407d4298d3e4bc428f32343849c94858b94b14d3cccc51a672f09b3e8b0a3479a2c8e1a10e1f5460fa872f52723639431472b0929b450a168a2563a5250d06d498af253ec8d5715)
(br 87
(k 7 10 0x9c89cad4858093e2442843ba56b2454fb1d2729dc05571b11d4056a9c863c064218b397e8870faab1431d8ac8c2d6725d9392ee8a4f5197ea1a1dc3baec224d64049522492870775da7c27cee44936578d8914043147d2bce48e9ad5717)
(br 142
(k 7 11 0x8da7c49b1c63cec5d8fd4553f1728e24e6e435ee2ec4de768ba4cee46445e36654f9173dd56202854e58e9111b2ad0d5a931434fd2d6720b586c5d7626e8b956a18aa6c236991ee8dc456a315fa09fc056b1b1ee31e32fd42832a1a9521a2b70d979ee85095868634fd8ab518afd9c846cb5214ca28c8555a862a87)
(k 6 10 0x1252544aaee2f2115612a612ee36fd1762ed398688bc0556b51fa8d818f237ec450d12297c6d0e16b1b177218b841977210f246d0d5a9fa5151b435228731e76a5))))))
(br 126
(br 98
(k 7 11 0x13f231872b2761de3a95c3c4bc4c0ef1d4394a2aa7b5784999c9f66c5c9189dc761ec713d4ae26147450a761cae1e0968ba1e770a3439872b8eaac24a98a5d5e66a1e1571333656142a512b88863d3c779da1c1e52e4ed4f428eeaf15e10f2b499171273b3bb363b1b13ba3a2e8d8ab0a192c5d1b4f8991324987b43d6c45c873bc6c50d373baae3aff)
(br 80
(k 7 11 0x2f4852948e88798ad423b1b4ed315788babd762329598c8761a04438b54d95e21d862bcc35da744d9860eec35daac8aa3225c3ec56aa5142aeaf314f8429dc8d8aa98536b512ebf8e830c7445d365fc942fe268dcc42967698c6576ff)
(br 74
(k 6 11 0xc3226465fe0ef1343c55c658685048aac9b9889d2ad8625c2ad86775dcec3393a2ec6b08b9035546576677f8318d685558aaa3227e62bb8dabc48848aae324640ee3daee268daae62bd)
(k 7 9 0xcd59a145f9665d8b34289dcc526a51862f57e464bd5989d176932f5372511346eae46ca555676888c715ebf9294b33417f3757c54638c759a16327d11a668af5290a0ff9c8af2f6b2792364a3fcab46c5292b4e4915ac4662262b52145790aa51fecd1fe55a463289))))
(br 81
(br 80
(k 6 10 0x30cd706ba764a1aeab0d736bfd8b212267f855c9c55cac2ac9d6bc95871509d2628e9952f127aca62204652168a18c818ec6d0e21c5550f1b7f8809dc32a1d86b5)
(br 98
(k 7 9 0x8bb5c93b0c3caa44e55e61ad45ea4a90bfc579236b91d35cff548af44642c71694444fad64e4ad278788ea1e959af1190923246af24e87b0c3c92745c3ba570f42b5e72ab1217f8653fcbd0b532a2711438935289ca14405310f339429dc2d672895790127c3b9fe4ad555349ca1cca930ee44abd9b1b)
(k 7 13 0x4351b439ae6191966a9c21cc38889d5ea6c6b9fe66a223357ab3055a1493157116b89ca9d86214936684ea6d7a711014990d6182664e932bc7db0d8e19519444669febd599392bc43c44869febd4d83cc553921a8c863957690871dd8e7922b19a4a141dd196391966a4c48e4aaf1278688755c45ae7d0a711743672d7428cd30c22ac733672d749848d56d7156c32d6220878da9c246ab63b5d5e89)))
(br 76
(br 141
(k 7 14 0x4f98eff16a2d6aa43e762aa8aa4a98a72bd2722ce033b7f832a844289095cc75486531d6ac58ea1c0febb13998ad52a23a48662b550abc2ee2a49495548a6c9d3b2849cc04555431d242a89679c8572ee761853988cc56a9b07d96598aab015a94e40442c65669107d4296a4ec42a9e3229c9f08bcad4e3ba4d8acd)
(k 7 13 0x5fbfc4e9223fc9db49ef170c79da264de2e2275727211949956026b9225dcedff2122615e552927d7fc5424e428a824cbd8cb5d3a638c5284549226696b19098c75432108ed84438fb5550c55ff2f22a5a9221558ea62b54d9ae0fabf4e8af2629b10f2a58ad75582d6767db1491112af10a4c4a962b5d8f11))
(br 136
(br 61
(k 7 11 0x4642763f529193e9124758aa909b8089b4893a244a126cc58d844a45ee2850187d145f8ca065808fa44b5d0a0f76b9866510e8d2a58b390ca528c72ecd7928a962c849387d195ae0bba4c9d1d2462ae4e4766ec326e55b5d4315)
(k 7 12 0x4894a57c5c86901466368723a3e922ab156c72563dd0f9d90e2329155b0c4394a89acc2bc1968a27e36875a94545586a109fad497a7b3908ead556a292b8dc4d0e23a9ec3c0939bd16c31b57843956b5272f726ea28a755c3d86c50ab8c8c72a2ab939194f61e4ecbb112ab2470f3de8a15663cc45957593c050d1315cd2b4f4ca45c872569eaad1ac59c83eaac50d5663c962ad7))
(br 98
(k 6 9 0x95a022c2b58ea728705a8a7618e82988ba76b53bd16024c5370c71e4a61e48d3ba1e72af27280939273014b91721d4e4e4b0a629cad53ecd)
(k 7 11 0x15f395a49c922654648c922bb13e4749ccc50e2a29cc34156534e61b1d2733157ad4436765592744d3b2948cabc8090119676875a87d0fa9f0fa5348732c0443a771966a9c405fe11b0d4969e44886a4a91334ca3fd3b26a9db3632b314a13eaf14e0c7734fa1d6aa1)))))))
(br 140
(br 126
(br 127
(br 157
(k 7 12 0xd5083389762cb2c25d065da54578774d9394bc7c334ee4b90ea112245c975d8cd24672b31479898e2bd0a668c74fcb330865a154b798cb2cd222ccaa9961ec458f66720d8e59a56720ce1666f312cd764102ca26725d863ce43cc8363a14bb4a8bb5085d95c9cb1d665b)
(br 143
(k 6 9 0x13e6392f4b097143472444a99650a7e97311e60ee4f95747a5cdc48ccd658cd8d8a50a5569232313e254cba3cc6973d24619abd12a9945e9739)
(br 101
(k 6 9 0x20c9b22a9f0a11ee8e872ac2854a10ea510ad598bcc79a7a59c5c9fa7a98c6c23a49aacbd2baf39b895164b329f3163859cf4a5ce62f23)
(k 7 11 0x12a7d0da17679a2c5f4acc4b31639b8ad0f319cb29b91a3618e4bcbc98cdc9f89598c6eae9328e3ceb65d85d9f5363cc9fc6c5d92f574aabc25cab9f89f25e5e3ce6e1e7230da4b90f2f14b79cdeca09779cbc79cdc4bcfc185aa5589510ad579cc6aea123691821d3620d2a334975096751978a3977511514bbce6e4bc4da96590cd449ac4d8d7232ce722150555662bd))))
(br 106
(br 102
(k 6 9 0x22e14a879d96449a2e22e9b5784fd34aac5e3e24c872cc2247d4990ea79d8872ab17659b4388256418ef3b34d35422bc9f07e2ca6cb3095d34da59a9cfb21)
(k 7 11 0x1110b2b52728ab2c24c879591f44443b2d3e06d5fa151f10e63b2de61968712f2b13d42c3c53842a9d8e24c8765bce76a51660b39d99687428959c89b1c4a12552f1d14209f50afcc28a827cdabf13e9542c4c32e764ec8b89b79afcfa1644bc854248c972363595665a152aaf))
(br 99
(k 7 10 0xb332c214974e6769510e12c874991111648d26cb798873ce3a12e691668514b4590ecb12a65a4e76a51e614e4ac744ab2e46254538f319d2b399dabc10b23454a556898a3a3d96b3915e8fc548f92661041cc4a2474833da152ac3)
(br 85
(k 6 11 0x10b010fa4aa44bb16a2d49525d22455e628ef3197231e65dc6d5f31059d65311f53e56859a152245d3b2b43ea85771310a5a84b95ebb32d2b1d0fa1f47756915215420f73b1768e9dcaf4a94ec3)
(br 78
(k 7 12 0x196508bb214974aabc215115f89f6587b1053b92f7ba4c1973b41a1c4a97651e2a2f45eafd2ef34d93b48c91a3e8dbcd5f310a52d5024e4972c84bcec27c9b59c5c3b92ef313965a1d2b1d2de0a55f9669f4292f8a88327cad4b89f25e7b5dc4c4d95e2f57e26cad15a41afdee10aa12550ec3)
(k 7 12 0xbd4dcbd233cc27c4ca6c872f65e91b345090a5ec4c5d99a42866a256a2ed4b3b06732d2a2850a14743b2c196677986f8baed4a12e498fb0512e5d92295079c453b5d87999c8765a94a38a721e7646cbd32e4647d1b79abe6217695294b51ee12e939d8b38b8a525de7538e843cee263dc3d8f38a9dd8681))))))
(br 138
(br 121
(br 127
(k 6 10 0x14f29f3117b3928e9cc7c31cfa31e83230658dc6596a790fa5aaee83270b50da5aa949392e2baec4d98625d77735083e9366d1467912ebb5e8978f9270f252a1cd731d972f)
(k 7 12 0x1470ab28e9d5e9475da6caf12ba3a5ecb14151d3657c7c1f5315e9962745aaaeaa47ccb3c97631cd50bb3ed04274c74c9ab315791b2745254265b545788b24d96c752c9c8780f74750a1d274e85668f0f0fa98c9d564be1a2544297aad63b0c3ea624c47d55865cbc65c8d2b63865d1ca394f51e5651e66c746df64c51f48c2936753e47330cb2fcbe1ad7))
(br 127
(br 101
(k 7 14 0x23f6149452ab49baec9ba7ed72623489966ce49ba4e19a43b5467a38676b8639ec3485fa766266a0ca39fc9792fa3a1eaa2b4d79f8214d53ee8e875289ba149b9fd762708731c679c86aa1cbd146a54f9234fc92a95ae1b47f5d90409643c6d0628efb12a4e99b550a1669277da36794f89fc6c28d9b236b9765b)
(k 7 11 0x9347c19d7a7f31c56966334936b94b8fa8c2971f8289b5e8bd5684fb34bb0795099abd2971f4ccbc63851c8d563eca3a6ebb247494c8bb3ecc72b45994256a8d7b2509f509f60b29f8991f23f391428fa7cad4cb549c9ae1ae6d2bd564d51f4c93f4bc2645b98a6a9f0a331cfa66ce4bb0fad72b57b1b))
(br 151
(k 6 10 0x6597b2715ac30a32f443926cb2fb5c35d3a86843b5d8e569325e8a53344990d274a5b1d0ed765bdc1aea32b49399a24daecb4e8c314b65b5d8f05)
(k 7 10 0x354cb49ccd24e4150f57aac668fb6b87da764a49cfb658a524e50996876a898b2caf082b2e56d744d57471476b863a1aa713a55aeea3b5e7243cfb1ee87af42577751cfa2676b49b5c7dc955ac3196568bd08752b2dae31ca333428dae2ae27257b8cd0c76bb2e0b23))))
(br 144
(br 101
(br 102
(k 6 9 0x91c6c2ce7691a2ed5236fb1234ecca1dcd738c14828fb2849a9643d90e49b5e7e35e4622e27677254144e93e43b55661c48da77253554aff)
(br 82
(k 7 11 0x13b3cc9d9e6d70d78688b28e8763c143cd8e8b92f4ed176bbec0c251d953d388915689d9e7654f5aaff1e61272f48c63a1af313b176b821c936b9e6712b5ff5d25ea3a2e4367625e9345dae4dc4967619de74708324e76d729655d259dc5dfebb10e499f61ae569232f868ad2ec92a4427ad53da774723e5d9262bc87a3bcdff27)
(br 127
(k 7 11 0x355e6a3cc42b60a2656a6a9e44f56a4be6a2bc876acfc598d79f8f224a4aa7444ad4d212a9d2ca2fad6621942fa762ce4aad112b5255233920a154929a492a467e246462d64ca549cad44f9e6d598c9c2cc55d2b31b58988d791ad4f35d1ae245661322fad43693257a5662bb)
(k 6 10 0xc73ec1dc879da470d1238689d1272ed2a2ed6a6ac36629b2725d850b548fc14fb4364e48c8bbec4ac1662af092cfc9d93b1059797d26bb4e9311324dcec79a8421d3a509225f1018d98e55a256ad7))))
(br 106
(k 7 11 0x12393c3450854c3d2312e98bce1a4e4972472780abc9382d4a99dbce1aa544c2bca1a58ada5c50d2de616652d1c52a4e7614aad2767994a9d6393129452a6c52a856a29452a54b354bfc2ce769e8a72cc18e7648e7ea1a690127c2841fc6150a1c979dacdfecd)
(br 121
(br 82
(k 6 8 0x1945f9ae24ce29d21f1b0e25693b43d260893dbed5ec725e4bc57d5e6229aaf24dae18654d345d88724d52712b6770d2969ba764dc3dced5212f1f24ca1388a15253b928835255aff)
(k 7 11 0x13b3fc5598e4ed344c48fb0cd786848d52bf2edfe1af23638d707198afd3a0979da455b0507b16d4724dfe2bd8e152894c58615e97038932ff2acda1dcaf4ecc5769527621c4ca4dfe18ec349c53b5e9a2bc49d42ff112d70899da4646b5))
(br 86
(k 7 10 0x30c1dd1f2abfc25cab254143fd42a505d9f45d9a5fe29691a767b0faab126414f6bb6b8551a52361a746b9fe61852bfcc38f8fb257050ee529565992eff1259387b22672c31ae5290d3fd2e59aee7691)
(br 81
(k 6 12 0xff2ac61966495aec708da967b48c3eb0dae509669d0979fe4995ed763a946b8d7868a135dfe093979567fa267248cff1fe54b5e36b50599ae65829238d8932371f2cc10eb392a85fecd)
(k 7 11 0x1174ec5f9669d1420f67d6baac35cfb9db1c28e5dcfe260cd5087b6bcfc1a576b39dbfc126d74e83d926d76384e93b5a99a83166910b5335429f082a4e767db5c6696a35c974985992e6bc1676bb7fcbc2d5ae6684a96b3b80835cb39dc945da546b93935ccd44ad5ff1b))))))
(br 102
(k 7 11 0x7b3e8bd284499014fb5c2ce730f51891c041ecca38c141fc32a1e5e8bbdd969d1464fca3929050933b89343cfd230594393ea565bfc539ae2f4cb4393b08765c8e02555352cc3393f3b95b43b2c4389f5e89f21d965189748d32d77fc6c5096627665a1cb24189f06d338b24fb2c4fc6dfe26ccb142ab917a48876585b9dda51b22e9dce60227c9da9c1ec50952879dace1ed5)
(br 156
(br 72
(br 89
(k 5 8 0x43a167647d1132def1d0baa16764ee024ee1e48deed7032a1d965e84b98e4398676ff)
(br 68
(k 6 10 0xca4a90b0d3fc4295eab15a434ab1fe18c6b55dac87a367f9573f42af4328f34a8932ac558f73b1866ba76631569dcfd0ac713b2ae3619de6b5063956d7809ee31df62ac9335c8716a92c9dfecb)
(k 7 13 0x2143fd2f8d89d9d9f4cb1354e9fe5597a2ad0a8289d1562da15059dab430e3e49cff658c7196879da5432d2a1945aa6c79a54cb2fcc45a8b39af3b0cb5a87d35c2bd2a53d9eca1eccbaac9e0215a9d0f6ab1169d8953db1e0a17a9b0bd2bd1f79a545eab4639ae5546b93b2dfe2f5117bc8c3294e0b29b5e880cecff1fe6387dab698a1576f34a86395727156d72362f55663cec31e765ebfd5a97)))
(br 90
(k 6 8 0x49cd71364abfd1d17e4d85590d4d9c5964acc4436763ed0d9392730cd71aa519e70d0599d91f35e36ffb68a32ad671868b2767d8a9d953b7fc6e6289)
(br 78
(k 7 11 0x17663c9c5db5c7f863cedaf3f27631dfeb318e25465923999469b938569ed864d47d29a9fbec4ec65c8e37016b8971462b4cb63c8c3ec773f9462a32f19723196419673b63c6dff6d06bb1d2e918b3878972cd237bc745d92a2edee137111febd0ff79a56aa1e64cd5d331aec728c388c74ab2c888d765bde0a255ab31)
(br 84
(k 6 11 0xff919661468695663c9c51bfe0a7d0c75f87d6b853b0c63b5d12156d73fd668510f5593b27eff1fe9912eaabcd8e9512a2555e255fed5)
(br 107
(k 7 9 0xb315a5da5c2f5264c4cb4f96c48c80cec4fbcc5dbfe367f15640859c9445e1a7f97d96a31f68da4625c939d89748c82cc49a21a7d071988fb05494f22cc971fe4b97ca39ff254ee7ec703ed36a69d9124ed670f)
(k 7 11 0xfb29cbf1eeb31eecb1128ea621274fa2e43b2d4614e829f73b48c4489598bcd8e1f48987abc21d965191d1f5314fc6595a7963865cfcbb28c659665b2621e4d2254fa59b1e36ff01f4ee1f58ea35694e434fb3cd2a29ca331c5598ef743d12c3))))))
(br 90
(br 168
(k 7 11 0x9f196d714293bcc6a9e627655c36227bc7465a441ae858d9aa434ff1762adae710e25965cc47f95e6b8ff48cd2196873fc3561a7f9117bc8e3a3dcd51fe35deecb0d77d89da0cbb132d77fc6e626d14249e1a2863626d4610a4dd3b88b5c4bd42ff0a910e71216770f14e08332c45ae204ff50c9de60a779c34ff21a3fcf350c9c9397e4ed2750c3daa1ae8710eff18e40a0a165fe86c9c8bbdd96a5)
(br 180
(br 141
(k 6 9 0x50aab3b0a71964aa1c43b5e5e0a597c9de6fb02fa44d7918d54f67701276404d72ac295073b6584397c9894b3b4d8f335d122944f8856b977311ae5dcd542ff)
(k 7 12 0x12f152a317621ca52ee3a6bb2c08b4754244a65fe1366513a9ba8448a02146ab6ba262224c9da4624493a9a753720249b1c448beab11221e5eff6585097c10f3731caba6a243fd0a31c32cde22a57989b17e4d97ca50a3bcd4aa10ff14d4394efb79a25ab27))
(k 7 12 0x4ea8c4765e1774b98c448b95627e878e91722e8ea1d4a6bb2c7f93228424512ab09145b1c5d922558652ad470d8889326e86a1c7fa2c4990e24c48a1e1a639567f97d961225f18e7fa95e7272564cc508e242cdde70f1426b8be24f4d528d75588749d130cb2850ea510ed7978d705f4882fa45af01918d71116ba95e626cd70cb559237997dff1b)))
(br 84
(k 7 11 0x993dc63a5e274ab31e4e18ea587c44275364294a31d2a18ea587bcc6b879b1d133fd2a3fcf352c6c222a5799051ae10f1d59a14d51ae5f843c4443a1566a5388f30a30f711246f393c146394e0ff8d9ef236b821d8e55bdd1b59a1435d8e4ee3643e22444d7276bf79a94fa1fe97b1c9d9ff1b0a5236879d9f67fb552b51)
(k 7 13 0x10aaf29676196a52465d4529767d9da15af0d0d797bec918993566232cbd978c710ad79dbfc4ba465286529456848ab6771b10a2454b11868cb2b41ecb651856bcd8e851969512e9fc94d57d852b2cf326432e7f250cb4fb55fe35c3e9ae9912252c945fc443e8e224c711f5aef3088c8d22ad06d4c8419ae6552b2e0b271763d9665293b295e70f))))))))
(br 128
(br 126
(br 102
(k 6 9 0x4fb2cc526cf2242b544d6425cee4d9122d44bb167281045d2e91a6cf22469d83ca6de71f14e4d967179c91b47c4ee73230b59cc5d12d5)
(br 97
(k 5 8 0x2731f09298a7918a7b8181e4ee5d2d5398fcc4639562ae0610e9d15a314f2ab31e7323)
(br 87
(k 7 12 0x4393e0bba7c6de731091629ec9718a48daa17e7b29e9e97f234289b24a629aa6d1367b8192307b91b152e19624d8a314f70325eb279095a797e51d3623b2317e46e9e4f8bf91cc4da1aabf284f62852e9924251c25d36f30f63152f3b8f87d31431676978b8bf0ab4a8ee4dcee47390f645e8a2d63611b98ad42296a42b2d562acf30f665c8d8e89)
(k 7 9 0x55c8dab1107725d3a254b555867112b56ac7c2f64a4a9aa0bd2b9562550e895ac6c5f8974d8b312f4f27e8d93f51e06871aa9b4c89f9670318a9712e17f3f81a1c5d91b51e06598254d22cbcd174ba6eb31d))))
(br 144
(br 106
(br 60
(k 7 9 0x5fc9c142bf578a17f9367b17e244ee4d83ba6ca7a8f038e826cc5a4d743ece5fe1f4629423eabc27b6965a4450a1a9b93c8c7f89b142ff065868f350abd7e22e1de76910aba78514f73b5f8ab3babd8a97)
(k 7 10 0x7f8ee9387749d96990d3690bf5794648e4e49caf0b24e5273eb2ed21e652d0324727659a5429d0ff4b9039181967293c8d96196512466286565c9c93c0c8198a97b4a44408a74882aed7314d83ba6c43931262af5f8a5a4f314d9b532b52d62be464ec9748d4e2d269093c8d36596593d26d661943f9464b897958973b9a542cd))
(br 101
(br 102
(k 6 8 0xb39d95f534b38bce448e0a4168a9d10e2cc898b8c591c6c34882c8c9ea0ab39c9250939cad448d5b9cc1512ff)
(br 90
(k 7 10 0x871e65590e4cb5c3c9171fe26e2e599c91b2ba8dbfd33310f23fc35c9b3ccc4919c83bbfc3babc50a6c910fe3bb5c46d5e7f9ae6d4cc8c31cf3132ab5789189b9dc6cc714b56c5f4ee72ab6b898a6424c59988937d8a32adae8fce5fe89)
(br 60
(k 7 11 0x43aac91b1c3ba8e24b1b8b8f356d0d20a92aae4e9b093cfc4ecc64a2470d31e0a46cc72ad8a28f3928e9dd6d3f1768187b9cd368aaf1e6536768b86d1ee4a1f60a51c55cec98c5ca6a732362b5c4e60a57d352ae9da8ea7c94ada9f05316625651b9f82b6730531646ff)
(k 7 12 0x28b1757869224997f889265af4b0d72bd5622482a65ff2713651d5f031324d9ae1a482a65febb2d22b4592651a48cca62a4432859077579fe992866a1647f8ca5086b9fe4f49cbbb49a435e9681a4e3291a99928591ae990ff35e4635e7635d314cd2c48d5e52c388b259cec3ec8dfe6bce44e647270ff8ba4e0ef3b6baee0a9d))))
(br 121
(br 90
(k 6 8 0x13287284bf15ed71fe26c87a38930e2879d8af33455946d79fa2450c9b579ae4ec5d265220d72853238d263a2859b23)
(k 7 13 0x31d5a791395f95a8d0be274795f89b5d88935d9a652764ed4752c46d9a8902eec7379d8cda3a6ca5a8e4eafe621765fcee7e334435429d19a8912e5da06b49e4a9a6c94869fe618ff265761642eed2694e8c72ec654891d54a545797627586246d707d91abd8e4fd470bfa4c8c548975dcedfe2744e93f27e897fb5d9b05))
(br 86
(k 6 8 0x4fcbb3494541462c6d253cbfc348c70aa82a2462c8cf2c317648e062ad1718aa1c8e4e1dc931664bc7dfe4154348d8691)
(k 7 12 0xdabb2745791f50d3b6baac2be8ec7036aecafaae974fc5d92eb39d898a7f577dbfc6b89b35e762ed3f7f8d73fca94a854bfcd72458a4c4285fe4fe768914226e762bc9126e07235ac6c35ccd328919f45dcff48cfac313a7fb360a1af2311f559fe895a891b1c5a8af3caad8a1534d18e315574745c20a8bd5d3f7dbfe4a1546527eb51524cb14929316296b1714262c8e36a3)))))
(br 102
(br 141
(k 7 12 0x122303252d4244b236b5512263252d4c524a0db17a6b2c4f9960db4d4d8a14bb54f3590973286aa6ca732c4bb14f2166850cad544826d5ef313629c9b6acec4d93e4cd0ecb2c8629362d512af1e71f087918892ce2ecb11259885354c54bced021443889344a14428aa8f69b2152e8794665079a6d12b55ece48b97a2d44b912d70793db15e6a9)
(k 7 12 0xff23e918b31496b967538b92326cb34e9ff391595263a18a8527b75514829056b98b39408b49532511f22e9748d37394e92524a9f9dc89315fe26c6293b1d81bccba9492268a45c8bd4e7245c3c9ed234e84167292a25fe4748ebcd2381b2c798f3196165436909b285e7498e8aa8cb26e47390ee1dd96539311e53621c4d94e5b44da62e3cc658a1919671d8183ed3b44a46a70879dace1ed5))
(br 156
(br 147
(br 145
(k 7 11 0x4f8775198ecb2fc538a36586b32d7eaf11b0f282b1e7ad71ae5f91b31d2a6284d9f60aa9065d560a30c7d56863b2d7e9d1aa1ae5f9365f2866ba26da22e2657b3d14665c1662b5105ad9552ab054d95b0bdbaa0b4320a17d7ac5568572645a94e4d8f33552aaf40c2ad0a2ae0a5aaf4449025eb2e7a91)
(br 75
(k 6 10 0x2fc8b9e651676af11b2aea69db5c3cd1b3fcaaa915a3fd7e3cdae3cc374d98e9d11b5591b26c8fab5fe2f4a993727f2547e8282a55e6554c512a56aee2e2b42b6ce82af4c521e7691)
(br 68
(k 7 10 0x9520a55ab4254d5559e6c732c82af44a8f328e0aa918e156c729d221fe55d8d375789f2accb11179b1dae851863fd4721b3b438cb1969119651b5d560ab82d4d4721aa9bfc65a0a21c6324df717988f31aa659e6911e6d70831dd5eff1e69da1e7eb5)
(k 7 11 0x2ac5189f65c1432d7aa9bfc4da2226e0af318a555961976955455597054e90520a4942895aa627666cb3c8951965906b51996795ac5c35596415364158a4152a12a5f96c87095a3bed3721a4ac150a197174143ca6d3a2a46b95a9d28c4395232cd72b53ac71e60a375414ee9e8c756a467e7b))))
(br 141
(br 107
(k 7 13 0xcb1f4652f45ea540f4f64ed2ec513b2f64a32c3da4abd3292a9d1239292a25d8aa912543d560955d97a7b2241c51ab38b86292a4925c1e58e5f17a8979953505fe32c32af4b2a24658655ecf64622569125595222268b4b9da1445d0e0cb6d26c32eda21e633d91851bfc5385b57bcc358852469d96cee2149937aac16c778897a65a1d12b5)
(br 127
(k 6 9 0x2145da444e95242b1c214be44ad44c62e4ba6c638855eab42c98e31d7a1e45910e2d62e812f8d52f46397a850938b98e3ed0eb544b2c6597a32c9b4e95225cc721d0ab3)
(k 7 11 0x13b0b23ca74919172f8879dad425c8979a2e10a3c8c588bcc21443ad67b2318a25492928be4f50a4e843a24429965f5ac5e6221c5aa9c214fe4896a12a9d2d6b31708317c976288725d2a5383d92ec50be4ba54a73282d90eb544d9e76af)))
(k 6 9 0x4949d2d40cb3dd1c0f747a2bce3e16a63cc646af24647de647cf6c30f69da462767b48d862471122e91a8daf0f)))
(br 162
(br 84
(k 6 10 0x1aeab276928b31ec1367b55c96064ecab2fc9da5c82a2e438d755a264f1118a2ad173fd4603bbfe7ec510ed7224439ae7facd0b1b15e46dae5f8531dc9b2fcf62fd2e49c5ac6d12f3)
(br 68
(k 6 11 0xcb1861164ead0cb93b54216362b4214d54455679b1c8b95643b2e4e4451b196d581da43ce062ad173cc2aeb6868559b465a06d24ec65bcc1973b6baae93110a748936d593881cfc6aa0642da636b5)
(k 7 10 0x7b57987030cb9fc9c93da4328b3628972cd5a91127889276a88727644488da4b327658f33556b491fe6a8bf79903093798775589da4d4743c9d9623ef332c4d97f1115679c0d1b988cb2849b2b46293631d5a913d8316768bb549dc4456bcc4ee2279c0c4d9425698e4ed8a2b4c5acc6d2e79)))
(br 90
(br 180
(k 7 11 0x32e63231237999648dab1d0f2091559fe854489e8858ec8c2167a89798772629b17e4d8cb284bf0ca9b3c97ca4824d96c708765aae62898888126c26e467926288a25ab27087152d78e8489af3d27a35c9b54c76469882155e489439d9fe215af3d14621daa26ed742cc5131b)
(k 7 11 0x11b0799e6b3273fcd709921cd73c9531d13247d1722e558be81c44889331b3ccc415663a068ec444db54f20ee32d0e4d9ae6d13635c50c7481a3731369e4914c8f3122146776b9371b54c8c63a064c4c70a398aae4e09112311559ff276583c923273fdaa5646b9ff411113ccc63689))
(k 5 6 0x2acc735c42c9c888c58ebcc225ae5985998f1d4a93b0be9dc758b1b)))))))
(br 136
(br 68
(br 107
(br 138
(k 5 9 0xaa3ec8d2b3cd5663d240a395aae0a4dd1b45df6093da4daab46c95b1de731)
(k 7 11 0x434f743c4de6286c9c4c50d828828cb0d628c718f491ee4c60abd0933ee5e939178dc350b392923290d8292752843556a325c4164e24d2e9162c841418dd143c91aa58686394621ea3558ab46de74162aa443d56145799571b42852556c51562ae0b310ab51c364e4c433a2e878f38dcf43ccce28e2f0d9c93d053c6de651c3552b5))
(br 97
(k 7 13 0x10f4e4414c59ca1ea92449ca0a2ad222ae1ea31224565606f29d5745878bd31c62aac14eadc164f0d9ca1441556083a297ac72ad2210586ce50a0a195692ab8aab45264e2a49f9590aea99bc0c98a9327a291f0438eeab62c9e725245395e3b98e819532512755c1447e1ab521a63a96424c410f0f92a622154e2f46d2a5490b643cc64eab15a98b1e2af3)
(br 137
(k 5 9 0x51e8aa90a726c913791b25648b550e21556b5236869572112b8d8a390e3e95ac55595d40daafd)
(br 147
(k 7 10 0x484559aa7921aa926286ad42d482b150d9c8794f86391555c961e22b31121658cb63c94549495ab15e6af292436422b4f3638c7428f3257314356a434b4b1552a5169a280d6f3638558caf3a2da64a28abd5766215b82ce61a91)
(br 87
(br 152
(k 6 8 0x91aad1b7ea7c819fa9112217b153c867196872ad6a2d44990ec705d5eaadfb390bd236859c88baad1b31e2a4e43697aab246c746dfaf3)
(k 7 10 0x2ac92c0d170cb4fc8c40e7a92d1c559fa1fb239e854d571b45e1b390bd3d851b15568dc3c9187d2d465d0e4232e3e293232371f62891c84a0a471b86840d96ab15281a1ec792bcc7e9963f490c0e8e47d490916291b42c367210b3d11b2ad0ac587886a4b0327a8fbf4868b52958f210a5314b5869219ec6de73b))
(k 6 11 0x236cb31c9103ed97219ea1ab50c7acbf4515227e96b032145f8879e67b63aa4959fa8a8bf32cc73c8cb21431de69d8cb43c0d2206d559e440905354da3cbf41e6569cad44157a5aa453731))))))
(br 84
(k 7 11 0x4fa0a4c9e6bf0f648d156b966ab0a530cc75f85f92ef34144f9e648cb387aacd54d89b14ac76b9c4474f33ba7a4b85a85da0d4a5310a5a9ddae4f566514a28b21ecb33ec14a535445c26a1d4ab54d8414f72103ce427b529657f0d079a07454847a48d6a2d48e9236bc6d0312146e9a2d5059f8be7a2d5211ae9728290a96563cc57cec9705518e559b64f05091146d791ad4ee1ecf310a79c3452b1d7ec5)
(br 76
(k 7 11 0x1212428a84dc56621224eb2cbf3d91b2ac9d599f42bcda9096a0af14b36a6e63152d6363f44dc5556a11154d90512182a4a972cd2218e5992e82c85aead044e431b242c7438972431b0970f72790b1d224845e92246c9da46c790a5daec5)
(br 156
(br 98
(k 6 10 0xc32bc2f4ca18d1a1ed7e435861944f5023cd1786a35ae5241464f994f659c34d2850818e97e434bf98ad4598ad057a367a24d5a7b086a36935684355b3b3da5c9d90eb32c90d4ae6291)
(k 7 10 0x17cb32ca742f9e426cbf4153a26dfa2cd22811223caf43543cad5365f89107d42b5c42afc6aa6cf610ad726c24e90abc9b32afd2e1949b35d670d2761aa595583d92e5912f0d9392325d1d4d8c7214414b29109da5d23a290d28b4982851557498a9e5ae2f4ab145a4c14a48ca5250a4bc516932349e0a7b0ab20a9d1a44e8a735d5679a4c5586ad))
(br 60
(br 164
(br 138
(k 7 10 0x35c21ebf1264ad0e2bd274fb2d3a26c6bb2d566a9f48ba46a98650ca7b24ecb9b8af0f69b17ec34e88745daa136f732d560cb3eaade6a124e0ab79c9d362467baac7ba742adef376193704fc9de69594591aadaead)
(br 144
(k 7 11 0xcb1ec971aa63a945f88ec8d366b865cf45d84392f3b4dde69b1e6bf52c3419665a296a1ec21e3a976a9371e61ecf34d97f0d13b45d369597ed552a84829aa18e92a0ac335cf635d2e49d032ec515e73713e32e4679c349da2ed512e45b1d4aad)
(k 6 9 0x51c7793a56cb1030b3276597687a6c21cd54b8cb40d0f52afc48d86ad1361c6062fc91a6c20c9f32a964e21e6bc8c2fc43a6dee81cc49d90e79c74176bf3ce4e81a9542b5)))
(br 180
(k 7 10 0x2f49d9ae1ae59529566ac844d97f3113e6ba3a49de627cf34764a28cf33545ec944de2a2ecd75acc4ee1fb3b30b370ab35643251fa4e96b314d94544d2f49d1d4948a8bb474f39b8f34ecc57ea112e1ec974e88ec8c977e841d0c8dcbc619ae2c97b378a88aaf42b86b9ec97559aa63c864aad)
(k 7 10 0x4e8cb55c5431e421c435e56354ab4d9662b2528a4c56a908bd4bd2b1566ac94798f38d92b26d57318aa847ea4235d2e3f521528275866bc962aad07b0ca971270b29b2fd3aa5a29253544385faecd72b67679a96424c4658cb529ae27d314d9c44d84fa6c4fafcf352a856b0d)))
(br 164
(br 52
(k 7 10 0xf335e0b0d09b52a843e8799b4d5508c718663a155b1504f976cb1215160abf3e89397e9f8690f2ed421055da6c8a8f6c356a746b97e4d90349d4a4346b92635d0ecb0838b895c550ed502fd02a59ba1af350893d4449d0f4392379d158ab5)
(k 7 10 0x17652b2c6b97610ea56585da95e70d06bb14f62bd3f65aac4d94ad505ea842bd42cb2b66e1968d1967d1ae61ab5561ae11a8b61ab58e09b559aa7d0af26d56a136c5421d4226c8ab0d5a2472740d1520693a6221e2a9b22aaf0c74990549d3e414476070d43a95969d))
(k 6 8 0x15d18a1e6b5275426d0295965984bbccbb50a764b2118a0ca50d153a194a114af39086d0d79d9278b90379a956b0d)))))))
(br 164
(br 106
(br 127
(k 7 12 0xb3059264fa8693a434f2bf079869391e49389f8193a668f2593eb2c548f2c50a54f891afe3a4e88e93e7766a843dad21a5421ed5f45c4b8c73dcec4ed4a45e468ab2cf2ad0a51c4869943b99a454f27d6590d25c4561a795f845b1c4f936cb569152fc4b93e2c93f3bb3542f3)
(k 7 10 0x2469b24624655a862a54c4c978ad918ad9d893cec368f2938794b89b54c8e3a0f25a952a54c44d89b25ca991c75e70d0b30b31ee3aa14384d2462863a7944d361b4474f2651967d11d4bb1449e3a2d5e6a157813f473ccf621d66a16688724e4750f2f11d97927a6c8c1ee3a284c59595b3b1962770d5f8c75693b2d4cd16b2750bcd4b03))
(br 86
(br 78
(k 6 8 0x7b34bfc919669b22632dfe8195440caa4b8d72d2ff59c942ad174d9176b943285862ac5dc5cafc95ff150fa166cb2ecd21a41dd767d6b87d1a58705)
(br 60
(br 127
(k 6 9 0xab8188b2acef150d21dcfb0506982cbc40d4a1767d9f9038ac948fab63293f9287d828a1528a1089619de2af320a9f8551453ec14c59193b2470545c6393ef352a2acb)
(k 7 10 0x22b1722ad71e6c319650d2f819e6a509d89779a96068acdc4d91528b056b90f28a62c0c40c772ac550561aac4f9564553612345536cb315ae12e5fced05197231969f2766bbcd4b0d20640ccb7990f0694bc15ae28b0511252c0d86c7))
(k 4 6 0x35de70d186ab08b3cd8665bfc6194ac7)))
(br 101
(br 134
(k 7 12 0xc52d43693a3c8d252d394553f17ebb13f928ab3ce2a793ebfc455fe2ee76285e63ce46af1252d52345498aecb222b392ec9b937439573bbccf29b16a4e8829dc8aa6cfad723a24f2f276ff5d84190e594f438961494b29b6b89b90e6b9b42cad424cd731e4a35cc7a69e5e6a5)
(br 127
(k 7 11 0xbb1e5361e57e4550520a8a9e672177054c88aa7ef31773b24f03929f482903928a510528f153ece49389fa8ef38a8a581c94f20f346c950506757946a566a248e9175d9039285da7e6513f7dc945ce4e9fbce2a15e19d12cd0921664a6d0819664a7952a8445d054f9ae1174153e6ba2451a659a35cf2c5)
(k 7 10 0xaf294d710e6b95f378bbec334fa0ee7d4e89188f9f5e6af18a3eb5d563ccc51e6a50fa24ca562b5d8f050a526c31e62598c752a1e5e14a8714a6713a63c744ea6e9f9193715e52b1de6091a8f313ca6ca3a3a164a10f27d79abd5703)))
(br 121
(br 80
(k 6 9 0x8690325cbb7f9b42ec5d9753c9f5ff1504b8cebf14ec38686726cc306125cf626c6b2eccebf7fa9427d652ee1e22451d3fb089f9dd331513f3b89f96513257fb34389320ae43a6e1ab5)
(k 7 11 0x4fa95365fbfc0f2c7959372ac19d76ff4d86d145455fe791fe995f89b35c81a2ac7036aed155fbfe4a7d16a334b581a0a14a66c3c5a94b039b903414b555852c3d03639052652507d132555fa3454a94cd7fa248e826c89548d71c4db05152262a735cdb251234d9af153e854a24a715219d769b29a2364a14d99abc63a4cf6bf5281b55e6b94aa72fc2c94a9b14a51a24528a54d89b6b9c56b0d))
(k 7 11 0x62a073731c2ecd73e98aff0d755882b5d8e1f49b0fa4e99a8327c66b5c6687b22e6baccfabb7fc9431c63b5e0a415fe2849b35e1a0d761c3427d8a315aeab15e618154f2c5256a3a5e7d6bb1c8993e142fb6bbfe4a112c32741e5056b86b9ff151af05639f4829fecd035d132f86ad448d056392f86b1672a3)))))
(br 84
(br 98
(k 6 7 0x8e9aec70cd81c6c4ee7e9788e9de36ff12f48e1a46dfe434c71aeab0ee44bfe3ea30779d9032774148903256935287b3fc1ddff411063b9e55ed5)
(k 7 12 0xff1233fd2b1b354599461371517ea57986bb1c4e9564547b2958e4fdfef33552a28f0f1870317eff1153e903529e41fecd6a826cbf7f89b66c55e74118e7fc14e22acff18e7fa4c558bf7f89311b879f6af11a3e94b0363bcd132506bb0c6bcbcff8f8a7276951ae11b614a9dc31dfe29d86254a52d5ae8922a8292a528715aa6c224963dafde6077a0a544dad5ab0d))
(br 76
(br 152
(br 127
(br 80
(k 6 8 0xcb069234615fbf4790bb9a85fbccd72ee4a206bb1365fbcc51d7ecb8a9b40ce9b5d8cb136bb28f038e9aeb5)
(k 7 11 0x35c82bccafccc5dc6c2257e2ec6746c36bcc30977574aabc225fa7988dad4c56b844ad5059c8369667d16a955dcec4a91213e9523655b5d6a2448db5d8b1f07d195053696a224639f5661ac8e9e6931373eaed7e31c82aec5dad52a0ee5993e9162c0c2065dc9436b54b5ab7151e62fd77053e90511a35cbb829b44189b6b976b54a8b51ae79628f335c9d9264ee8e6bad512cb))
(k 7 11 0x558a16ac4c2bd56639692d44a8faa16a92309b979e75725e79c7d3b8dbf44e8f324a4a8bb5ac5e363cd8efb09b19649b5c3eabd5609579abc4a84bceccb4ad26d763c142ee5e2ede617e7d4e84da6e930a76690e2d5372f16a62c8cf38d851d96af12a5aa6d56254276930f649c8d8a9112a44abd8f03))
(br 98
(k 7 11 0x878c77ea26870cb4fa3a1e4faff0c73d8ff4b8895ab5c6588da4e06354ff206c73d89da461adff032363fd051958e3fcb29322e31cd546e764ed1f7f9dd2e2269dc6cc713b6589727e06ff59a44918fb4b8a30a344a7c3ed3b3f51b3ba5dfecd)
(br 146
(k 7 11 0x891ec9705dabc4ba455640d0f6a84ba458f272361f4b3285aa285571304bd3b82b1cbb3d863c152e09d65a770559b5c35d5a5091f25d030d227c1ec9e9d3e922bb598af24ccb1222cc6d3eaee7e5449cd1ca3d662aff0e211aff448f353451d3f7993e454545e66bcfceeff35542cd)
(k 6 11 0x26c4a8bb82b5c2cc97329aa23ec723eff82a441aec723665bfd5a206cb46c22636ff3285dc6c57aacc70daff4a850e3a2bccb6bc8c46cab4d8f3578f37f8ff6b8ff66a256a1ec972cdab3d))))
(br 68
(br 101
(br 127
(k 7 12 0x40c92b342d4cdaf8454aa3c96b3157907390ab3cab4495312a8fe31cf25a88a88781cc4da66bcc3f57909f66d858a22a81d84414f226cab24d6b3922a13e9dd1e0a455e6fd988911e4514f236c9c1575753ed30309fb4b349b9f64fd4779c564a590551793ca949117d3b2c27eb358a1221e5af230ad35d4a4899b690d791ce67a2c2d713b23f175ace6635d)
(k 6 9 0x334af35c6bc6e2efb1159891b66bf44c4af0f2d755c1443879a8eab4d93731cab9389128e9f28e48aac4968a63bcd5e21c51d0e82a7c9bbcd9b03))
(br 121
(k 7 11 0x434434f2a507b1b61aaf15e36886c55253cbfc2ae4e829fe1b61a146770f2a7284495fe2acdaaf8a8952945693d2b3257f9e4b49b606c321e869fa3fcd749893c3c3cc34fd4555e2629dabc9292a28635c96d29124a2bd4a7981b1c2bd3b06757c9e1e47c937f89b296064544991556d5f3914e6ba8c2733b3489b819c61ab50fb1430f40e6e1af3d15950c963627e594f5fecd)
(br 86
(k 6 11 0x31d1313b2acc52abfc2adfe0a155b15ae2854a31c3b942ff15703619e4638c730c973b8c707b63bfc5053b869fe82b0c18e7b26aae3e4350524e236ff4bb152627655b1c619fe63b160691)
(k 7 11 0x1130f6314cecd0c566c6cab08733a762766757b1c2d4cd9c8c54f8c7314668af2458b473d89f0a59e9054550398d1c5fa7a4549541482a76b598ce42b6af27e8ec533bfc6690543466c3cff628c733482a1e66a72c56b86690d6bcbd170d74be1a63b0c6baac25d224fa7246daeff8f843bfd2b43c46d8ad7508559fe63c9c92c5427dfecd0d7638639e4fd628ab3fd0d5a8ff66ce55ea3))))
(br 156
(br 152
(br 101
(k 7 12 0xcd46b143fdfa4e9226b95e35caf8287f2bd1a9502ee0a9d3e89d9fe9127421cbf4e9aa63da46389f2ecd74ec152a10e45a76955a9a42449524e7d8871365f9f6d29d2881ed367d2546b85117d369d828a28ab8aa0a7d22b0d0bf4393657a551a1fe772fc9da6c57a564d97e955a9645f8e23fc5fc944dc144d8bf53dff153e85597d8a79)
(k 7 13 0x8d7fa6c7fafc206ff8a8ff829f42be2a1251a4ec19d8e695a8c709b2fcceff82a543cb144d97e4e8ca2fc9b1054da744db34e20b23b8f69b1053093a454f2bf3e8912741dd864895e4915663da44897e245766522a2a8c32bc928d0774e861275268184957c152af311f2bcca334c726cb33e857c148295e8f9e58aa305f9f47ea54a2122ff3296ad5))
(br 44
(br 134
(k 6 8 0x6a92a4bc3b95b3b62a449d9264d8d24ecab18a934884ea55e69718630cd7798f30f365b5e5e354f30ab9b8f397b2dff15)
(k 7 11 0x2d4d53f412a7b32e7e136ff3544a9ae15f474dbcca38af8b89b53dfecb8a89da06ff3544a882b342bbfccacb59c942ce0648c63a5e4e4d91522e9dbec92c15ae3f47da3e9122e255573d0f6458fe2452e0fa2ec9348cee7e40e2b257f9052764f6072323e2ae4b1561ab4122935690565903414f613b65a44cd5990545cd73f52ec5))
(br 56
(k 6 9 0x8ea544eb5c62b0c25d8acd20a1aecb30cb5868cd0ff35e0a9d929a4414b519626e97b2daf158687d4564a0934bb5d8a79)
(k 7 10 0x2cd0d13d8e922354ff16b0d34a5448851414d24ec6ac8c47dfe6ba5cf2ad04b966ff10241522d708d8aa0ac35688d11a5a6768ba0a916287e996af20ad71e63db0c57a468ac743b9963cc59b2cca25d032be0a914a89d0f36b9fe4161a950ff30c7f98683288d73fe2e4947fb54488fb4e8ff929ab699d89d13ac3122ff82ab4d361))))
(br 60
(br 172
(br 134
(k 7 12 0xd532cad23a6b8ad26cd7a68cb43cbc569156593f6abfc1267714a9b6b8652d4a55d82957f0f6a8d726c508d29718aa556cec6589750925454d53b85292e8aa62adcbc98cdc8fab698ced361153e94325276d55f850a3e971af152955af3)
(k 7 13 0xee4d9035fbf48194a5aa2acb11579855c0cff65a842068bb2cb21aa5594753dfecb8a8c728c4d97ef318e558ee5f8ab4d879a6c79a8ebf7fb2e621366b9dc5d92e8aa4c14ad53cd7e3cd3703389151e69d12e3fe2ad52363cdaaa51aa46cd552965422845091765a9434a3e50a5c8f9966a8cb7fc555b251aa31d1b7d94b15e977e865cc42acee5fa9e2855a977f8c73fcab156cb35606c5))
(br 86
(k 7 10 0x22cab15697097629aa52a3e25ca7a464fa96073d12230cff8a92e22c9b25c9f13ecb52c9431646528ff4b8a525e3e35c91bfc6ba4e0af272edfea5658c51367fa5c6a8597f98ea581de42fc97528972367fa964aa1)
(k 7 10 0x28cd522e9d88baedfe4148abfdaecb0c726cbf7e8274a7bfd772513efd65cc414a5aa6cbf7e87f9ae52b2c771565d8ab14aff659aa9b1aa3cdfebf92a841af1b495fe3fc2bd3b4ba071d7e8ff206911fed765825d5e0839da4d4a4ed23030cb43bfdaac5)))
(br 134
(k 6 10 0x2b4569ae0c71d35c56b0ebe3542d5aecb43cbc658cb3550eff0b56b9aa294972cc9d56cec8a85f9b43ba754214a50b544d9c56af3)
(k 7 14 0x52aec974544ea847e9aa0bf2ecf34e9fe63bf44e8fd639fecb19431c9f9fa5dbfd96b54a9372071b11b5a8b5176bf658bb455e6ff08abcdfed550cc44a95a164ad4e84ab2cad7f84a95affa083cd7665a74cd3288d9aa2edfecd1276583bc549779a742cc974eab54325)))))))))))))
(br 84
(br 106
(br 136
(br 98
(br 122
(k 7 10 0x24ca3a29d449aac38a72a292736a1c0ee7551849c6c7511eab3582c93f3e4e31b4393b4e5ee3d28a30cab10f49e8e4767687b49444b8931ec4b9d64228c4fa3687a1489a4693a1e10e51d550f8d9d68aa1)
(br 97
(k 7 10 0x122529126b28c5794e1eca77bcec1ee774289f44aac29e2610b1d4ac81a44d65188b13e8127a9190851a148923a8b1161ad46917bb3c244833d87bcf4774ad9e2272149d2b7c887d147ba1e36cb51287)
(k 7 10 0x25a894ac10b3d5992b4b89ec6c63bec7da76f767c741edee285464388727b031f621c7b9dbdd9e21ca30713d9121467b56bde4e2469f11253946cf89a444850f9d9210e3454b67a49d214b6564b512a509f2ac873b81d6ab450ab214b67a1ec4fc4d5aaf)))
(br 97
(br 86
(k 6 10 0xa31eaf70f251a2414e8d908f226c639edee51c8c7d943151ee5387b8f79095e639ee7e4844d89131cf6f791cec0a3499a6921ec909467ba4e3acf)
(br 80
(k 7 9 0xbb2123af71f244a9c90a32af11a454895387a9ed5e4fca42163a2455e3dd3eab23243dea244419233f448959a51d8a84890f7a883c1d1c484f741919879233b7ca1c349554f8f709b2ed55220ba4350a770f69b4663acf)
(k 7 10 0x7dbe490b3d191223dcb28f8cf0a3c968a877da246790e3e4592252240c48c9eaa164cf8e8899cc349194b2d33b48deef5246678958919dbe48ca1a90b3ce248cf97a8cf276f728c869452450f7da1d12a7)))
(k 7 12 0x56c4c464a143c746796649d1d4d8cf10f8eacc43a9443a3693a6e321368749c9592313449194ad1d03bb3eaa910a3c4c599133b4750e44d1d4fa6d42126cf1269b56ad42432309dc9d2146e3acf4d84353727388435364352327448475364855e7b07b07bcecf71d4db3d5a0f98d9361f2793de769325e434f79d966872367c84490f0f59aadeac7)))
(br 144
(br 98
(br 122
(k 7 10 0x6d0de3d87b18f3b43a443d91d43c835293b0939dc0c46e3aff4b82be8f132770f7c8af23c3a87b56a5e46790ab1fea3a5e3dc97919ae0630cff4ed238982ce87470a543cec7ba36b0c8e1f2d0a2ca4f63fc2e2ff3dcfc89a1eaebe4aec8ceaa1)
(br 127
(k 6 9 0x2768d8d69313ea127616d1b4f8244f6af2b69d96e8e2d31b8ecf4a58f933c67c0e8e8e9dc4b9262649f19e938d8a0a4c244a23cabc47d5b33e8a48a84f6ad)
(k 7 12 0x879595e25656a85ef13186528c30a1a2abc49a95f30f1230f250ced5e19f410cfa094359618c30a19fced234881e55e49a770f5284eccf8da46b4820a94f29324655a763cabc4ed2e9199ea18ec349192d5a527143136789f24c9d87949cf44f9265586b678f32b5287927c3ca76930f23d91e3baad5e1ec50a7c919dc2053e19c774987745b3d8703)))
(br 89
(k 7 13 0xff43c18f3b7fa1f1913647447c3a8d6af7fa06cd9e8cd2bc5793b46d06ff8ca5410f3b8784db3d032be3b0d21a44c1650eff43e3221b1d4da848195e2768d8693db1c23d3623269284f6cf7fab41d5fe0af473d881a72ff43d0e12d236062721d461a3c0c25c3e768711a3aaac26c7b9985a5199ca1e3621c9c95a7b9dbfd8ef5)
(br 97
(br 80
(br 103
(k 6 10 0x136ff40c47626474f3136ad7f88e9e6770cf2b2b607491ee2b4b5cae0626cad2d72b89c9419e5602bcdd16f37fc6426e9fa76697987726e3b0d)
(k 7 12 0x19caf1dcf706b1cd4e28cee5111a2350e2b50f4acd226e673fe8a08733c0d9a0eb498e886a57594744d8eecd79c5489a063d63a464a3bd61e435e61ee5712515af5899fe81d1ca49237aa1b1d2524367ef33b903474f31e7191e72523a79c34a39e691bd4418eead579ec3aa561dc9b4ae26089d34ea95a1e698c819e561ec67a3c4cb0c3deaf9))
(br 86
(k 6 9 0x87d0c498255eaa728c340f29b8fc541a53644c9d93b8e9e70d2b6a5a771f3b8489641dc5fada771f0f346c355e7b01e5371f7f89f818499ec40a6e1acf)
(k 7 11 0x13f1f33cf90f37fc6448cd68fbd49792233e7249d3719f3b8e87b276cf79c3448cf97a91d246910f34759e71246f586a9c578ee9592b87863a9495b3e062bd4347c57a3f0f23a8fbfc9199e1eece33e3f039e8474f363a470325614c7ba3c4c21cf61569db1d4a1adf291c3dea20caf1fe879e7670cf3cdff1f8c84394e514e47aa065ad43a0c74528933da460f6c729e770f27e0d63db1d4a67bce1a95)))
(br 99
(br 122
(k 6 11 0x4ee1af312aff25e79a3e47856c7dfe56c9b24c4dbfc4aaac56cec2767b5693b4abce1a9707987b1e67647498a3aacff28ea1a1af335936a521ef9)
(k 7 11 0x819fe9b0246679e4f71d4dc3447452c960621f2315e488559270f3cd4b3b20648cab5793d1de764dc761a0d68fcf4419e7190b63cd4b358773d9370d7fa543d87b8687b0f6cf8190d40c0f71d86b3d364342b62bc3d0d3dbcd5e28c1a61a1e63e1dc83579ec3d8cf86828d1b1ed9e798fa6dfead))
(k 7 11 0x9b0ff27a8cced0e3fd260e63b9372579a5425d0e43cf62353e0f72526c3dbd5e6a108f47dfe4ec912729b8690322621c9327ccf7f99b190f34393624c8ea1d9f0d50827c938aa6c5193649849a6e2aff11b4989348b3d5ab5)))))
(br 124
(br 80
(k 6 9 0x11325224a7ac4c95c6d0fa2b1410e7fd061a27c43c4c9692d4fbfe32b515728e5a86826e4a8cc9e2628a519d4a2a7c339472b8a8f722a4563294d847aa161ec3)
(k 7 13 0x10d10f8c93b86a9c8ca1ac70cd96a1eb321a21a9121aff6380cf2d7dc3c89c944552d7dc644e6770d618cd0c77f94a8559a2443e324e420e332d2330f59899907192730d0af868a72bccd8c86f4665b0f61a5459853c3d8646d0f63bd48b857d0626276619eb39868a5094cf52629e76c327aaf3d61ec5))
(br 80
(k 7 11 0xff10f1d1f63fcfb3d99e5661e146f51f621e1e43e267b0b63cd1d7fb3e5a1e6a3051e1e872ed641d4ad51a1e25699a1d4b4bde6698ab0c19e878e88ea1ccf899151dc4bc979a5598aa1ccf618c31469327c59a1c4990ecf7fad421d1d16a9f7f84759e20d1d43ad44550e4b59ec37d8236b39da1c9327c1f6873db0e1ecd)
(br 64
(k 6 8 0xc718e9694ec30878ea264b51d7facc898b37f8869f6556194a890cf619fe899232ce3aad14687859bfd8ef5)
(k 7 11 0x3ed0f134334ff2bcf55990f434fb6193b46c8dbfcfb1862ce770f63a544355e2cdeaad11d2bc4492a2550eff15ea563853c3d156184ac7cb32bd9a21caf2948e94a87b0ccd11f1f6936189531d5ead08757accc341087528f53fd8e43cff27efb618ff5985a98eff8a843d671d0c72ce1aa50572cd6a3cd8eff1fe43e1a33df6c3043e7679c358ef5a88a749d3310e679feb31666199e7fad461c3d9a71))))))
(br 98
(br 136
(br 122
(br 130
(k 7 11 0x55c8d2725e0f30e67b27ce32993d446388f2ae4604fa3d57238788f2ac95a5c54d264f89f55a24aa9550aab2d0ea68698e7b93ce40a34492f2b55859ced2b6386d31c1b54a710daab9468994c248f89f30e564ad8e4bc3d9873b48e1b21)
(br 90
(k 6 10 0xf92cc3ccd65191b08947cecf348d0e9308745a3621c997ca7c2fe76798429cc8143b0c3b8d61f28f1ad0212127e467ca3cda15cc327ce228c8f3cc61b5d12ab)
(br 80
(k 6 8 0x899472710e499873f25e974249d94351d3e2770d4a5861ec479b5572112e2fe5e28d0e28c9da372f49891afd3e1ec4793f1310a8728d5648491c3d8745)
(br 40
(k 6 10 0xbf4bc499567990f1b0859ec3cf7043a4447c3e7b0925e5f861bcd0f43d14156872fe4e13779a3a878d9ee2443d986891b64369)
(k 7 11 0xaf25cf71323da1e6e1acf70f68724695a4ea3558979469325697a1d8e1e625cc73d9ac4993e31cf6a31321b4913d8715198e878d8246973d9ac63956a30ab5189da5f1b28f273da1e8a1ec25cf63cca34993e1ed0f1b10e1ec9ca8d26c706b3dcf61ecf3528691c5263e53e4ad3b0d230849be4e31b43a3c23c93a72a33e894a5691a4ea32468f3688dbe44b90e28e732338aac7b55)))))
(br 95
(k 7 11 0x40a7c1ed02cf067a7ce70914727e8a8687b242cf20493c363a43c3d9e6738487c8b31ee3a9963a1c3dabc2050f276c74389f20c96a1e63a1de6224c751882a8b2723a4f9e6a2cb4a32465a523938bb9d94757c8493a3a79b1cf6a5112428a50f6870f68b079abd4a89079d167e5145b43e52853981567279a249b9ee4753993a161a2245153ecf1167b0f627d9e852569ba1e4ad3796bcd02c3)
(br 86
(k 7 11 0x2ccf3212899ec5192e798a344d092bcf6bd2120819dd05055780e72f4ba472128dae930971ed23a2851c6c7384850c850557816e8a909ee51a2451a5dae9f23a3d817cf727519452462605b3e945244f68f0f6c70913deaa5aa0a7384b3c9390d4a505908814dc82c85ee28b2128e9a28c9322c25277909ee7b918f709dc84b4c9c81a2974a34482d90a514f740a7c4360a1f67304fa2a06429328d9ec3)
(br 68
(br 132
(k 7 11 0x3cc5799e599ec4f92652a2643a7b1b08779848a1cf67307b3cd4a46cf31472b67b1c7b89f899e615e6798f4710e9f3ccf621cf3186d720a9f33c95a7af951aac4dde63ceb627cf32ae861aeab27c9390ecf3e6561e667d053923e8990e9bd145593e67cf63633d668f)
(br 107
(k 6 9 0xc32ac31d264fcbc4f9571312d55bdc4f86b49860c9390be487bdd568f09fa82ab27e36f3079a3d3e23cc74991b4ac3de5a9f05d3b8f743d0ec3063d06429cbe556a3)
(k 7 11 0x978f69309f4789f3da1c6389321c7b6790d23d3ea306b0f69f2ad7a21d2110f478f70513e879e695a8d2611e3da1e76a51e607b49c84ba1e687a3c9c9ec87be50e0553dc84484913d9e7059387b1473dc84879473d94b79a1e8aaf17a558ab2e9ee1222e90f393d9271292ae4e87a1de649c3cd0e1753eab51b0c6790e24e4bcc381d168e1571b9594128451a3694cb45190ea3d153f13)))
(br 59
(br 97
(k 6 8 0x96891a5a1c968da5a8cf48bdc4159ef3055c9d0e55c9182840a4c2ea8486a464223aa1245ee7b23e50c91d6d4b9391f0f67cc9c6bc8d56a3)
(k 7 12 0x931053dd7a499ec4394628d2e9f121499216787b27c91a76cf7b89f24d462ac6393f3dc51559ec2aca223d015a942f908f95a427b88f4fcc78db3d0f1d15615673236958ab31c8f9da1df22365f1ef3b2367318e31e368767c24414f625c4ed0982a428f559054f8559f28f051285567b43abc23d564984f92655a8d2111d55bde461469323aab1469f4b887a1c4990955a8c91bdc50c85f2d7))
(br 149
(br 82
(k 6 9 0x40c6bcf4872371328c8988f31d0e31d4709038aacc751d046383e8e2ab23c3591ec784c146390e0d6ab15649b1d32478c718e47d85472d)
(k 7 10 0x44c79b5cc312d4863a899af232362864246e2643ca3619216b84f90f1b0a36b90eab0ab43a3e12f913e242878e92146c3eaae2627cab3e61223684d552d23c55a8dae972265188f18e47c752744c1c58ea34881c4a184ca48112d4863a93a128f23a1ae12c7438812ad86cf))
(br 158
(br 23
(k 7 11 0x6b485451066d1215589f8da8a7d11315e898af43cfcb291055c4d4a6b8c335cda48889a36ab3ea8c679f23ed1b8e8831f6764a51b898f96ba6443867c2682226cf5a86ba2661cfc89b3e5a8510e236cf2947d9568da1e3a4ed1b0e69dbe6121ec871f29f25221e1a8db3c3e53e4b90eab898f70f6571cc43aad8671)
(k 7 11 0x21e8713e528f727655c3cbb98f1b43c744b68a25e361ec91a7d2225abd528b51572d484aac6d0f1309731cf64bd1b0e647ced0e1cc8f22f1b4f88725c8baccf9559132ab1b4ed9f091222454a1ecf912247a950e2148f558854fabc46d234ed0e3ec91c6d3e46c42c8c7d2363e4f791a3d56d710e2d49142843aad46c3))
(k 7 11 0x31c8f1ccd70930c96a36d70c313e5a244d730d6b2113e2ad3b8489daadae2ac9161bdc4f92f48d1b528ab8491b10aab6b986a31ae8e89dbde1e35d1d11d35e5f458d91d08f8ead64225f4384830df73f18684d2c6ba3a84d0c186a73dce6409564bcf747cee5a87))))))))
(br 128
(br 121
(br 103
(k 6 10 0x46d2b07b51ab51d0a32fe5a0ce43a8e36ff08b81851ab64ec307723d378e8778fa0611f2b938478f72712719c87958ee9324e43a8e36cd25631cad19a63cae4e50451d2c4dd395047749b363709)
(k 7 11 0x414d233682932ac1ea958ee93348cda088dbfc96bd455c9d3f230f58f894bd4ff2bccd21e363363a1eb1f45c5054b4b5fe18e43a8dea25a50a7d9b1ba68414ee56c9c20a772fe5aff4745fb3427e524fd472d327968a32cf059cbd6467b))
(br 141
(br 102
(k 6 8 0x1dc94a9a919f2f507521dea1dc877f8f98ba8c5a906534fa3d4f92563b9eb4d47a7c9fa6e102b5b0887958751ec8724d46cf)
(br 144
(k 7 10 0x7f9ea810ad4bc747a94d7fa768b9ec579fe48d3b7abe4958872bcee7a8f56b8ff3d51d3e546ab12e7c92d129a1bd6469f050ca5374ee121dcad7fb3c8e9f23d443acc8eb3d6a07d3b93eff27612e7b91bd44b96667c765a99)
(k 7 12 0x10e932ac4b6464a463d059e4f821d9f418492d4951f2b4968cfa0d3dfe6b8ff07b96a73237a896c8d0912d4fb5c9684fca55aff18e6b93e4b5fe05f23d3e3dcb425c5f498f64f838aad0f3991bd6cea316a679562ac6798e993c829d9e9127eb519ec716a63a650e21c9f252cf19f0911f4fb5c9492333e5aff1fe17cf955bd5474b)))
(br 146
(k 7 10 0x33d1d23a7cb5c908772fe5aff1ae43d2747d860939f97efb7f91d35cff63896a46ff14743a4ec325ad755a8c35ccd918cd9d89dc84cd3b91d13e67b36568f09333d4620a9327d5e33c3d93f217f92324248b3d86ad)
(k 7 11 0x11733d0935c8fb0c7a893b3e568f24667b1c4391f3b9233e5ae33e120d623e7d1d4bf237aaac61824dfe639ec918849ee52c333d4649e0a1173da4c3d6469f23acf1233d89367b0e421eb23093bd60a15b91c157a7b0f582a4c12982bd6469f14b84b3c8f8414a33dca64620a9367b0e72ad))))
(br 124
(br 141
(br 80
(k 6 8 0x4acff10a4fabc48443a8ec20a343d850b1d11295895a3aaaa1d4627c879468742c24b092984a420d29321c28a7543aad4627d0af5)
(k 7 12 0x8798e51a1ccd256878499eb2f3363a51043ce5ea23d9ab523a4345859b1d13e27d0af54091d11d4394a792261dc938e84999e334873bcee135508724c9ca3aab3c93b4beaaf538d4489a1e868cdb098e4ac679843b9c61221eaaa570908789af54621e95c4c958cf2acaba7ce30942d0443d3216b6114ac721e95c25262ad5e21e8ea7294a769327c5daac1c50e4e556a30f25aa65eb21))
(k 6 11 0x4998e4ac90bd5570f093439af1722e93c343fd0d3ed2b498ff508ff44d095e9091ff217a91d2c3091ae63a563fdeb214ccbc11f13a0895c4c55a8d421427fc4e4325))
(br 132
(br 103
(br 121
(k 6 9 0x18e879dd0443a8423cc71170d97a6f1d1fe21d8e11e873346b9bc9c97a824ed0e3349f23e6f1b1224f9164385199a82c9d1e20a930e2a325a9da1d8f2b)
(br 141
(k 7 10 0x38cbd3d4843a88f348c73dd04639465a866a6f61436833910e4bd213c9514856a515420936392d1349c2851e87a0cac43a429593b2d5219b93d334ad2149e99b3ba0843cac47cdd431d276a09034ed6111e28ccd49d04e21ac9da1ca348821cba8f2b54355)
(k 6 9 0xc71c47ba4493a3e49cab282c795a8c4ad1e1235b09325cad8e16a909cc4b4b5b08b595a3c96a7695b1d3224c47cac31d298293b44e82509ed5b2f)))
(br 89
(k 5 10 0x11b22e11e1a58e7b08f31e5a9d9ea87978ad9769dcbd1b7fa6421e1eab)
(br 173
(br 121
(k 5 7 0x91049b1c94a5a877a97e710d655a5621e7721ea3949394a46b90e9b88786d063689)
(k 7 10 0x94a0a9324e90a0a47e8294b0c24e8faad4627ca0a0a94b0c4f98650556a344ce44f9261ac7b8689306b3a9ed8e30c285169f2529307349a5c63a76286522849bd057a244c74860a7b568bf31c5198e48a42974ccbca099a484a147427d0f35d1213e6ba8d2f41558730d6871ea5e9427b23a9c8a3a0a4e5e156d7475ff1b))
(k 5 7 0xa0c3c8da56a33cc9587955443d27418d87ad4421cc796d85e67110f31ce221cf5488f546e4299))))
(br 86
(br 97
(k 6 11 0x24495a4c7ba2c3ee1e1ce069b8a09d54d15e49ced05869fe20b572d27dcbca352c41686af94a2494a064ed295361a535fe434ff829ec3b8774f83ee8a9f4092223b0d3fd26cf)
(k 7 12 0x7ac8c4b92f15d66ff206899057a9251ddfe7b14620aa18a38dc8c28e1a24f2982cbdea13b86d0491a53055787da7691c35ae27e7b13b3ed2e2ec338defb6bcbc4ba822825067a978ec6dfe9315e0c2a17f8579ff4115e6ba85054490522e35d1b94a852e142d7236af0a1948a1ca60af591a7c4791b498a724c3fe0a7b077284f6f70ff3da8d22cf))
(br 81
(k 7 10 0x1050f5828f52961eab15682b1c4f9ae8e99e5047aa3f3961a461868e8fb6ba4c47586a11424154af597c34a58d77d86b93e9fbee4aff22e1431d35e1a2844fc7c31e9e24ec20ef739ec75fe4bc87c8c27e9e9c4998ebfdeb1b)
(br 76
(k 7 11 0x31cab33cff206898bb7f9ec2ac3bbfd2e44d9e9f11d35e2e3344b4794b98f1d8184b69e9ec75fe23a3dcec27e1f2313d4fe3aff7ac6c2462d59f6149c5fa943d91b4a59ecd0bb5fbfe061eca5206cf19a82cad2626eb0c8c93c143d86ba4d2e25c8759bfdeb2f)
(k 7 10 0xff103416767fa4c2bd76505aeab20a435053fe9a9f0cd9587b48905335134fb3c3d50e3d4f62ed1d1762963b0d2770f3fd261fe6bca4509ea874f8773d48ed851f1fe9f2ec4f5fed75584b4a1b0c7431e3b033fd9f1b))))))))
(br 102
(br 121
(br 128
(k 7 12 0xa6bd5429f11eaf13e5ea6cbf146479273f1423d446eaa9b23d7a619234fd7e7b08f1ed5e1ecbf4f92d4947aa0a7b24a82a7c4966e2d636414b547d057a4dcff4a428cef1f0ff4a6421de3f4d61a245f8bf236f54145a64e9986d4cca38dc957a9712a2053608f939258da6d7a2048910e955a84ac750342440cd67d92550c857ecf)
(br 132
(k 6 10 0x61814140c9d1baab3d6a4cc1a4815a9872b2560f638bfca0a3e67498aa8490a528d89b91e7b0f647c9d2916a5ec6e9a46c5a871a886bcbc509af33b0a045e9335aa3e2af5)
(k 7 10 0x1298a96a52c3c4a62a52893a3d6b0341406a776197eff12a508a54487b2648da7d361360f6872bd429d15e0f73f254eeff619454dc4cdf6ff5fc9415d1e23d26285154f88d1369f1427b578971ec81ca5370f648cd6ff0f69f5f887cfc2847ba3c5586f5)))
(br 81
(br 141
(k 6 11 0x6bbfd091264f9324399f1910967a843e50e35d32f510e3e62e47ca167c043e51f2845390f0167acc7a847c8ccf8088733cff21f0912e3d4f667c0542bd)
(k 7 12 0x424a122a90a12f516a0c32fcb3aa9d45f96705166b580882cbc8fa1ec306b5f9666bc8deb3913e1ea50cbd0e4248f87195c059e21ccf59897a4c80b3d7a8f10e6b88fc051923ef59ca4a3d45f966509ec3d6726b26709b58d71861eb4322a7a9ad7e6bce696127391af25272f927e21d1d35e5e24c4ab0e73190bd92c05f6ff))
(br 76
(k 7 10 0xf911a5f96b2113624d1e1fe7dcb43edff215f85f9371ee8ad8536715e8a5242af0cf4aad6371923216b0917e479ae48c66c20f94da3c9487b1f5febf90891424b088ca6d22f909b29cd7919235ac8636f50978f69b2fce24890f35c9f13e20c9f7fafe4325)
(br 146
(k 7 9 0x21ca0a424ec6b9372380a4ca38572be32475212329123296a3e58446a26070167acc19cd743d3624667a6d2233c7b2563fe369f07aa1e6d4f836a7d0f3da6d42224ff05744a4c7b1fe9f0de35d2626d3e3dc8c4db3e02bd)
(k 7 11 0x87087a72958c90f7a826e46a6bd60293232b30a14f88c9f280a4e76424a12127cbd4509ea3e677192770143ad414a918c88c91a9580903424a10ce4893f191022850e4f88949c056acf050c25ea43c919fed70f954dea9126606da6a7dea14d36a7ccf5aa863228491939a9953a6c645049f919f267ad602bd)))))
(br 94
(br 86
(br 132
(br 138
(k 7 11 0x97a9251c444de9a5465f191e649d2fa8a230504992e4dc34819986bcbd0d21a8d8f333c7540cccb624e815183da5c67a3c6199e9b63d049ba5626c5b20e5e5654903dcbe265fd8435d494369a9b92f46cb741998c31a47b24c33a0449a3d46a1)
(k 7 11 0x11f46e222fd13a0d143dc889e53ef511f0511b47e225093b1464898f2f7a8c72451182a5c0a34bc51c7ec3410f628d2ea1a28c327c79a5e97086ccc97a8c5fcdd0f50901206327b7ad34244a3a0847c8f2ba931121b4123615e5ea1a28ff31c4ae8a7d0c788c7c2da3e0acf))
(br 128
(k 6 9 0xf69b33cc3236ff2526388dbfd2e49c9791bd47f9867aafc618c77a92321a47a5c63a1a47936cf21a4785d99e85348bb214fa2247b0b39eeeb237ace64f05)
(br 136
(br 122
(k 6 13 0x127230a349cbc958a38da7c49912c304b95f05a298e514c73c97e518a38d84098e2bafc48e8b05878c71869795c9ba528698f3918f5d7b9ec26e7b31dee18e7b5f87b30d4715)
(k 7 10 0x63a725507b33d0b2521e898c7618aaa1a912a6a8a1a92ada8593c147ba0a5190557863d65866bc54518a4a8d054d897b3c46cae7b24e8da7e2611b4fc4d2f6b8570e6930973ca0a7b0573ca0a9f578679772714942a045f927829ccc7105879059395d8745))
(k 7 10 0xff46c44c3cf7554489231f47ba450b250f3938af30cff0c74364e7fa4673050a34892310f1e9ed02126c34bc89d3479a5e97a891b43cffaebd46b8c723ea24092f5091335cff272a68f34bea281137619ae899fea13e84d8c77f9ae7111e23cff1a8ff3ea86b20f69b27c93126a31ee5f8c7979468114643cae28f1399a85eb15))))
(br 80
(br 121
(k 7 12 0x19e33d1b17e51cb5fe87c94448c367ad46182b8691f4ce4bcbdfe136a5cbdaf1525e5194d938bf878b0cbe2af51867a97f010bf619ae28cbf7ac4423c204ce47b3d6a12e5fa661eca39381acda8f97d35ea4bc1072f338d726d1eb50f25f8f6434ba26d1f3307ac9cee204ce4b86947a8e2b09)
(br 81
(k 7 10 0x157251024390167a6c3a9224390d236916789155c4c5587721e8786b0c51e321372580bfc4be1a12b43b3d6a055a1ec288cae2b091fe406463e5019288728a7b10eab30e2223246e235511b43cae5ef5)
(br 71
(br 146
(k 7 9 0x465231320221ca39766924632ff08acbc8a9f3130d28abdec2d726687888c9d034565e245332467ca2ad77b8cf48c67cb499a1f15444f989a6c3dd26438bb3d82ed0f3d92715d3f132465468e1ec9f88bdcda47c4050f3da6c8af5)
(k 6 9 0xff233131fed71af09232849ae33e26404488cfacc650943ad47c93b8989f3e52b35e5ef521228a9b35c43a45095a85593f1313e2ec9da470f244f6f709b1ac7b22a1deb11))
(k 6 10 0x43caaa1f451ee43a4a9128a5162ac309b4884da5a919281f4ee5f8679f35551d3675a2c4c8ac2425c9f21e367b9012ec97947439ee9110e5fc3cae10e97a27452450f4184dbdc9727cdaf5))))
(br 107
(br 121
(k 5 8 0x50444c2412e6b8d9698684b9ac9b8a8977d9151414489b4bc344b93247bd6132f)
(br 136
(k 7 12 0x26c26e4a1ee9b869c44391b4f87b9b47b8d6f9295567d13e8689f21aab89891aad0d7b863879a2a4c8da7c27c3cbe4a61e68627e36ab9ea243dd4a4944b9f448d36f5978c77c91b4fa643e4f53586b07bc8df21b4b531cf797a6d0e0809eb0f7ca1c7abdc879ef2312345536868869eea58c94544895b1deb2f498f710e4aebe236b5295152bd049592b48e7a898717bbe55624c559f625e578ddfd3e8f)
(k 7 13 0xab0d2978aeff133899229f14144c2444c0448896a95232824fa5f153888ca44267618a945899c5f243e0248c2baac91a7c8a9f67acbcab96a2ec574085748bfc4bdea4bd5325f4144c243d5567f88943c06368f05a8ff10e7fcb51b08f26c8724e5a3fea32f529c63225f19425ea4948da5c96be60299)))
(br 95
(br 136
(k 7 11 0x214a524f458696424e92d65454d9595158643c15e7689cb52710ea18d631d457dc954a710af21a836189b4f8af09b99eb226f25a2b0d0979886d150913e798f363896a4b433ee1ea53da247ba4e0f6225e627ce325a2879c941274ee1f2d52c666e09b93ce4f3869f44f840b0d4648de61e48792f639d47ba1e26d8e7128a4666e869f4f6f5)
(k 7 10 0x58626529157f9c4f509d3fc52b1ce3251eb0109cc650219e6198e3ec6b0d7397fc64e21c40d67b9ca05ea494cf0d2ff30d09246f580a8c21ef506b5292f8abfce225aa521ec325e2947d96bfc4be2af5408454a53ea044bd02f504bcbd02a0c361222e86c2602f3))
(br 128
(k 7 14 0xc72d64e7ac443fcf56396b1b11e3d62248ccf42447bfc5abd448d8e27dfe8493b7a96a878dcf404098f553a96b2311ef910a92b3e4e21496c94b57fa123fc8f91f237aa8c6788f91e3e9237ac3c4786b33c1ad2259aaa1a2ab237a89723c15d1eab434fb27888a323c23e5b2333e4a3fc49555a99129189c95cff67c9de705)
(br 136
(br 122
(k 6 11 0x12725e4f87d7ca6428a63c9c91c3e0a1b4c7123a3c3d0e27cc72450f7b94531c63ce497a46913ccd67b051e1f23828af246799ecd61f30f27d0e4ec4fc8dee8f0f621a7ba727b979e620586a3)
(br 134
(k 6 8 0x97c4c3392e638c344cd627d3943c0c4dd3ba8a72f720a5a81eccf38d568a14675232852d4adc167327)
(br 140
(k 7 9 0x5542732782b3c7c92767d6420b55939f20c793c159e912268da1e44e5a5552d1ee31e0b5d93a942266b488c71ef0f52a247ba4a49e0a4151b43cf742893c167246cab11e44d57251ee3de1e51a965a7d)
(k 7 11 0x146122d92263851a2a1421e1e63a945590f9485719c439ed0fa291f051f647ad41ac63bee8a0d6911f70f3d9e60a34525ab4a451e22649d9e4b5f29110593a2a23d0f28cc79686b21ca3a2a94e249c2aa7b89d141eccf9391328c87a2a3c43a2643dee82aacfb25))))
(br 140
(br 121
(k 6 8 0x12733c48a5c4b909283274797425cf54081c4817a9ad1ea31fe4bcff848910fa24c5733ce3515064f05)
(k 7 12 0xcf21a63b0c91bfc91bd412e813a87c99e71272f54884b54a3fe2a3ddeb6126e15d8e7f9052d47c9ee7fa94e3514ccbc1ccff31ca325a13f133fcf58a91533c4f89d87c4c51bfc8abd6a28f388cf28c7ca4649d2d67a3d23250bb245fe123270b55546b4899c97256c7978ff1feb5106c743c87a050e21c4b90f2f3fc99922cf899233fc48b3d471b))
(k 6 8 0x50443c9fa09228f1412d444c3e3616a25e832f79c345193223ca3415e6f5049ce33910f4494138c6e1a0e31b7a85125a911274794646e1a23ca323623e4f4589d064af9))))))))
(br 136
(br 86
(k 7 12 0x26c47c8c6bacc8e87b8af057a9ae1348d91e9b1ee4bca33dec2a4b5c9193279bd62a9f1494748ec55361cc8f4561248cf311f0528c2929b91a76f77aa4c2427ba0a774984594449cec86c14ae145371e68131e2a21a40a2ca31469344b0c24e3e5991e23a9348840a7c398f740a4d86cf)
(br 80
(k 7 13 0x23b0d46d0ea308cc750e21dea5342ececf30f3aca3a873dd2f4da3c25e89c6cea245098b90e2451d868877a84d85b0617aa6e46874784d97e7ac55e69f11e8da1a237558485191e42c363a27c9321c3b90e8f48b3c439e6405191e7551e6f54089f21c8ea8c90bce1ac3)
(br 68
(k 7 11 0xd730c23d0e91063bec89a3c439467bb5c9aa50bf28d8630daf0110f5990f2451e11e87122cf2ae2624c39b3cab28c438cf3388748a3e1261887146c314a618a505f21eb70951909212572351eab6bcf424d364894a202a33cd8621cf30ae46aac51b0daf0d09da3d0e7985125f05276c714e43bcca30f995a1e809e68f49851840a8d0ed7618f32cc799228f13d478f7a991a214a361b5d56f5)
(br 56
(br 122
(k 6 13 0x5589f087a42571451e992ad361ad7e53c8c15d0e7997e50d1f35c439328f4f89b55c5427e3611b799ac3dcaeab478c735c8318e2ba1c10f2f4edae7993e8f4d821cd73731d7ea5)
(k 7 10 0x55b5cc314e1ef1d478f76bc8c6ba3a55acc8ea3693b3c3cc9f8d8ab0d743b1d3631c939acfb5f8ab43c4ed0e55cb51b598572764bcf76b8fc87a4e9d8979ac571f655bddae4d47a9430cd7476464756611b9e97f1d30d9f010288d31d6784663a870878ea95664bd3b48c2a2a58d9ef191ddae27cb313e418574389f47a95370d))
(k 7 14 0x3e4b333d45244c309b9188759b5c295365397e09153a4c5f9aec327c5fbcc359365382895ca76b966870d63ddae59aad0a21c439e70d2ad46136d710eb31ae59aad3235c9913628d4af323695887a0243dae9b919e64bc4d94ef99da1c54cf94bd369308d8614dc8d0e799329f1011213de46d7369223c8f7a99234f91a7caad1ef5)))))
(br 121
(br 128
(k 7 10 0x4dbfcd71425fa431d23a49ca721cd7969611ae9990bd43d4bf439af3f1024689b21e822828723c96a3e7ab5d5628c90a1d868911e5f847c84bf848ad15b052552222450c6450bfc4ed7e0e34150c244fd2a484bf50c750e10e952b44f91643a8586cf)
(br 140
(br 103
(k 6 8 0x5289561c7c2454e5689da1d2a69122282ff4a8732455a931163fd2227c8b61823e6e4ee37092128ea770d3fd0ea1)
(k 7 11 0x474d724e24e42ff08126642f50d214273142878489f2044f9a440942877a8419431b4acab6b89528586142284d2ff1594fb5c4b4e250c24142933496125f4d4088748532f536c542b885a088711e40cbc4888f7f8a123ca384d05261bc50a1c5f8a3535ea19d428161a244394d266420ce8f11e8738842a3e434d6712244488dcbcd6f56b840a1418e8710e8135bd57ea5))
(br 132
(k 7 10 0xa9aacc30676190d43a8ca08872b6428d08fa49ea8690d3d5561472149d874d22e5f921242bf7aa9425693d255a18f2f86845cbc9392fb0a0495a4e23e5f517a92f23c2ea1c97a4e9f10e93b0d431511b4389ba1e9224c7323d5a1164990f214dd331169d9432f035a9ce643c6e1acf)
(k 7 12 0xc335c4d8c7619ae33c67c7dfe26e63b0cd7a4ab44a97e24c619af152953604d91a9333bfcd730d1229cd722452a6ce219e63bfcc335d5b0d11e3888f4c92f14ead2ac8d13f1c50ec34484da3c86a9c6baac38a7c5f89bd24558af47479ae9991869234811363fd16879465a51f39127559c4639264f8c746ab4559fe998a8419a4812929ba1a5f9ae2fc4786143a6ec2711ae5fa654af5))))
(br 141
(br 128
(k 7 13 0x43cec7abfc43a768b82bb5c6ba8c8f55a2415c894889b1679da5a8f285fe1564ccb5ae35c4ca6c26d1e5195a5f8e829d3e8714615d1e1ac576baac4d8576ba65eb2311d15dfe3d51d4ed0e0d6872643d50e8f55acc156958e81dd1f211424c91e87142a323a957f89d94642a1c47946ab10e23d554d88759a65eaf911e5992a0f2ad23e1249d1d1324755b212552226450bfc508b39dc244a8a350c750ecf)
(br 140
(br 103
(k 5 7 0x11ea17cc4c28d6647848ced5a1468750c240d2959c8a324d5aff)
(k 7 15 0xff0205af2f3e5ea871ea1ea84d34849554e4a3215ea87978a11d447a1dfe2120f243a8521205ea26c43d02f57c94a8f2b6769312f48d5a518811c48fab47ca267fa127a88523daea1a68ff12314f4d47bd47f9f291a850e9f0d71670914a59bd4f9978b316624cbb4abe676918bb4e4952b4b312f5d8a52ccaed77fa64436827c9322652a5989f2ec438ae914795327c4245742d05aeab))
(br 124
(k 7 14 0x2722452a2550b3b1362768b90f09b088ea1d462153e21ca32159ea109ca54958514ad35264f95111597a1e4fa3b610814fd341448149ce50e0d6915584386f4aa44a142850a1cab5184d94355d1e0ce8759c8532f5)
(br 132
(k 7 11 0x1d4873fc9c94127a5745e1e6bd346b8d75186bd351eab1564be062a681a7c935688726449d45ea2b449e5e8990e9f50c544edea23d56b313b45e1e08738a2e9b8682ba1d2f7aa9421e7229ca31768ea3e1a555421269109f23cf2899cd5acf)
(k 7 9 0x9ca3a265aeff0bb35c917f9038ea5481a266b8931af1319f1f13e33cee27e7711e6749cf5fead2268e9ae35d4633d5b0d1394989ca4e762473914a714392355887c8cff1aeab5195a1aea50878782bc3daf2310f43acd32f5)))))
(br 86
(br 103
(k 7 10 0x4f90d3fca11ee8149b0c829ee9111e1cd2621aa2a04a31f6408fb23abb86a4d8628c5d87719df6937fc844152620a5b47a3a11e518fb49ce5fe1769305d9cc8149c844094649ce587012569d85da4c8f08f12e765d9ce5f09)
(br 97
(k 6 9 0x1ae35e5e24e87210c7a1c049785185f979d542414810f741cbe325aca326e57d4d8698f4321a6b8d77f8752ed0263cbe43150d73fd0d07790a027517e8145875205462567da8d2689)
(k 7 11 0x574dbfc6388ca0223d2f909bc26c8f8f9ea577facc7a9ae7b9031ee2bbd6423d6024bc97b5cff3d43a92f508ff45d2f2fc248691e6b9ea7fc862a9f22a4890522b2f7a889455fe48c47a6c1368f50e464348f97bd49f97626d1e11e5d99e5eff90943226025347f8818b88f97c561293)))
(br 81
(k 7 11 0x1137abe4508d77ac251920a126f57c829e56f535e13531f223a8729632849ea6ba3c284f9143094863a30d0913e61c85af0d050d1cce2850e3d5090ea43933196bbfc7f8ab186818492a19e8f0896baac6b96624df611267d2e3eff8c89b35c348c31a4818492f90d242255635d871f86886a3e3fcab919f267b0c4ca2e55b5c5596667c26021f3231af5323c61c3435e668f926ff06b6baadeb39)
(k 6 11 0x2126b86ba3ea619f099b89b638c723cfb0af1f14a7dafcd70aeb37f843a3c84b1c8f9265dbfd2b191f22049da3c4d9666bbfc4093b47c24f9b086ba1c9f24c4f9273708f47d3621d666bbfe42f5))))))))))
(br 124
(br 106
(br 72
(br 90
(k 7 11 0xf744c3b852c6d1765a1c8bb344ad27439ee27c878d826dee9f21e2e26c1dccf6193e5150f2b8988da1d1325e21e267313189861cac9b88d2eaaa111143c4493150c6d0e43d1b26ccb6687713b26d26508ff65996430124e25f273589b29e2629e46ceea12824ee7289438a8c9def0d)
(k 7 11 0xf726c8db2c20286a6cb2484fa1422467fbd4c221cfe3fcd71b0d63e92a51c9b50c5d96af043a4e3babd2a4ac98a03274344ae0286c3c5790b13051429f69da022773189b354e24a52e03270a3c964f130a39390a95c3c0c74b92aaa53d2b87cb44ae221373189bf48092792c8542c3))
(br 80
(br 90
(br 82
(k 6 8 0x1212aa791329d8bf61a2e22e9d99d0f2b17e17f3b4988f4ed8625a86961216333b43c3c4bd2124ea590b373c833a04aa927a49e47ba162e0fe399942572f259850e9f)
(br 97
(k 7 12 0xa5c65272566066a24e959e6931513313e3a89b43c9c1d4f243cae2a2aa6196a435925689a22223272572180aab45067a388899c339472195845a1e1e6922646513c092708321e26fd25627e332d3092b257134064331)
(br 127
(k 6 10 0x45e6667d2c989213485733d024ecfb52ca5c550e282ac92f7e94d9095996c64eb4728ea5a9a242969d423cea2ea1eb2a2832e04a5c846198a7c2cb312362fc9ba5d164301)
(k 7 10 0x834ac41a571710618e56cf11bb9955a285d1d4a3a5e61aca629f106aaa564652187cec4064e98a5e215279d9274991751cf74cc99a5e7f28a1a875b6c9c42cc53e9b21e8093232c478419671914e778d880c6d973b43890a269b2b25568a98c6d3eaf))))
(br 78
(k 6 10 0xf526c6790e16443c4e5645c1f94721808af87afc90a2a1472d2dafd2b2a6c863229d064b51514efd2ae51a2a93c86562fc5369693c86022fc28d7f210fa456b31925a50d3790bd61ec3)
(br 66
(k 6 10 0x26c4b697192628c9ea3fd138a9fab31fe57b143d61e14721ca787c4c87bdc87a8e2a43d4b21ef7232988a795c4dfac3)
(br 60
(br 126
(k 5 8 0x464c50870578c92fa4a7e264bd212929f7fafc25711aa895c56920ea43d1c4f8ee43d2e32c3)
(k 7 11 0x29480a1ef51368ca02156f562abc49d3695a022974d8c8a2d2c1d6262ad3b87d75eac30faada6a13f47928ae826cea67c9d3f4715d9dc3dea2ba695145767691bd602bf1fe46d234cd3e293470c63db3c293454fbfca2945959454fa6caf21e4850f4f9f44fa1ea55f851dcd4d24e9ba6628e5621e8f250a59987b2d87551d258715))
(k 6 8 0xcf3fc27cfa7f87f52afc32d0f5fabc3e94a23c87a1d5e2330f4ad46c32625984f90f133fd7e0eef725698afc95a8d86fd)))))
(br 76
(br 128
(k 6 9 0xc715e315eaa38d84397ef587ce45f89b9391b465fe46e62b50f204d65cc56a12665ad5fe11e5992b810f2659f44696b31578c50629e646bf2cdeb21)
(br 152
(k 6 9 0x2d45995e5ac5c22f2d48489bf57e27266a256b2b089c8495a26fd5f92d484fd59849a6c7ea2e899398da256a8312d484fd5992133489bf57e5a8cb26c66a555e9f)
(k 7 11 0x528b3294af3352b190cd8a8ff0cb8ca1ea50959f6a78cb36a2710fd15ecd9e98a22a5515e7d12d65a96327aa040a230a8c2ca2687abd9a49caf17e59bfd13928b315e2770f599a45f95e7d1962fe564ee1ea506b1f57e1ec8ba770f0fa9f57b36323fc65a958a2cc13c6127d7e09b4fabd9b1303dc8c4994e59ced7e276bf66c3deb21)))
(br 68
(br 90
(k 7 9 0x2947f98652a0449cc396c443fc93b0e730d1fa888cf21e264b62e0bf30cb4fd23689a2ecd958499569b30c8d827a6cce8704d99e2ecd9ccc421a47a1c939389b1471b7f828d7f27618a7464539270f10e4d89353c6d9b01)
(k 7 13 0x4e5131017dc3c24c5b248cb2632d51afc8b8cb7ea363d4858090145e724653b10ef52161eb310122a88a02879158c91143e5aa761896cc50105b61c441dd3ea35f887c4c80bfc9888ccee02cd22229cc7808c787bd5669d03cb2d7e335156181e68a51843cc5fabf9591521465b3449996bf2224b51594b0d3e25a8a99ac32764659ab30874ed2688afe1ea51561ef1143d862ccab3fc3ca95fac5))
(br 90
(k 6 7 0x4393e4ec8752acc9d94aa713e7f9864eccb5284fafc57a9cb30d0936180fd3a49afd5e554659959b01)
(br 82
(k 7 10 0x61cac4ad870f1477f88f29c484b30f19a8361cec0969f17f2b979151164d9117d8f52bc964659783a38bf18a6599a83083578cd598cd5fc3e768714765898b356614b90a2a831969f0af2cc3d7e1e43cbf58b17)
(k 7 10 0x117202899314062e4b53b10ef587acc27e260d649c063619651c84a689b1ae7a1ae73014c62eaf1fa1867aa154e0f32127a98bf55ec523243d137a880a6c44d014c59a955784193f311314a90f45457c84fb1915e908cd87c049684fc9e2228aa193f218993b87bd57e0bf4fcc4456264fa1f190bf579217f84dc5d9b0110f44ebe1ee7667bd5669d)))))))
(br 102
(br 101
(br 76
(k 7 10 0x12108710eb527e56242b597c248c891c85eb15097498a3244af10648ad50e4fc6c5a95e254c5948a512aaf15e4faec5f97644ad4c54089f2bcbb10e44ad45db1637170fb23e32628a3389090b57ac6d022942d4bb8dbd5222945a9766bc645796a5dbd45ab1642ff)
(br 64
(k 6 9 0x484fd1377eb145ac045a92b23b2f3fd4b090894398a10eb5499232bcbb4fc6c21d6a2ec3f5fe90a62950ca4851ac54f8389fa950bb38cc4388797eb154b17)
(k 7 10 0x1319c88745e02b51fe5f96609ca36431711757c6d8a9f18a21d3e455ae22a8c9aeb3388fd4251b45e6221d2b09dc65ff4745c57b5e42a523222a7ec651ba091916b172564fc6e6216b1b80af41bc978c8328ff4ac5d3e08f8ca956a0878bcf41fefd46d0f191197f9193fe2e1318b98e369f599013fc979ee15591a3cff7ec6424e2e255558c871214b58084ba4c9da1c9f272ff7ac6d7a91)))
(br 126
(br 98
(k 6 9 0x2945196a93242af11347a522931d7f824eab1d8d82ee771b9889390a64328ee529662642931746cee9f1318da2e935a83da36891dd5e81)
(k 7 11 0x44d1b126599414855e17a2f68b1346e628917e5d90a2ecb39d887a268ba055e44c132935a89f33c4ca4d762d467926bb9d89327d5e19448927555ec6e629515e35cbf2bd4a33c47a4d6a5048dcc57a14a5d97a7112a1c54a23d1b5acc43fd5f214c84aaecb52cc5d8619269b29c8f5a9673b0b3b696aaa88f11f554aaf52319))
(br 141
(br 76
(k 7 12 0x27d1209b8bc749f4aabc539218baec9c88727ccf0de5195e4d93e5dc5d2ab513b19f2d25687a4d2a27c27ea248a6d7a2664da7d5e13e479519394e955dc6427d5e2bc8f1ac90a629327c90a629b5a8ff5dbd44e4aa947314854e27c438ee930ee5dcec9889f90bd56ac5)
(br 72
(k 7 11 0x4654ecf272f509f8c847a7e027aa144059e13f1914f01429eabb23213667c05199681fe9da259f0113f19428a312e4394e857aacc4292a12e9b8e29b07fa8e5a95053cffbaa565a85083b289b47ad602095296aa71216322a698ad5190718ca8deabd)
(br 64
(k 6 10 0x9f45d4610f7aa4d0a9509f0cf27e6687a152abb13e678f51764c59e9f4287727c98c5ccf51ad42255e4288510acf8093315deab307aa7d6a21e7aa4d5e2cca69eaaf0cf469511eb395aa7d0ac5)
(k 7 11 0x43c21e8f498a367ad4af2f45797a5a89316abd958852bcbd4fcc44f9665a97af52726796612149c3d5e28c852bd3ec512a4f8f5214cf598872148f10a51b3d6a2bc9f1f69b19e4bacc21f39429ea5aa3d7b01))))
(br 81
(k 7 10 0x912248ca12850ff8c884a04ff49afc4a88f3fd12b510949b142657e256815abd41ff1948af443c80ad51e4c461c053a4f45ac05fe3d47abfd322030f1eab321ebd4884f55e5aa24499663fd175785a97e57c5e6295186126b52be2f010d78a86bc8cc387bd50339)
(k 7 10 0x84ca5212424865a26290a95267aafc8aac2478d77f8484e72923c339aeff4a909212ff4858abb026d4a4ac66a2466c23d50998af4314629eabf26e6e242485eabf242c57f84985da4e32953144dbd51eb5)))))
(br 98
(br 126
(br 80
(br 132
(k 7 14 0xbd0e68724c5193345dee4de4235c4b90ebda789315645926a7097a43434ddae5da3c6ba5ee66509fa392987865af44866eab6ba2445e964cd177b88dd0caea8f37909dc1cd4b9b90f948bb7fafc52832a5cd71cd2626e479843092e4291ed716357d6d979cd3e047db682a4a8b2f28a948af1717b3b438a594b3390a51ca48f6187313247aeca287321dee8513e6b8a343d2d572b)
(br 142
(k 6 10 0x8997e2375d909cc23d86bb0abb985fa4cc32ac4987b5f964e6256bf4b9e43fd4a4f9613fd8610c4edef61559846b8a74388744c43bdd3e4ac43bdd561944c5494093b55bdd8685)
(k 7 10 0xaf176ff0bb89a1e52d2195b0c44e361e65248c6bcbc6198622690af35e2e87855b5cff46c4497f13929234bc91a5e8588d144acbf92a221ae89d745fc964246d0f12e2fc6baae97252bb213c843cacbf22697d2435e6e4eec3210ab899618b97f2530a94559866b890a972b1fe9795f90aee3627cd716f4f9865bd572b0bb7fafe2731)))
(br 64
(k 7 11 0x194c310a898857facc216266b986a722612c9f2edfe23a8561890c44214f795c3c3c93d42c5c4c50b136baac214ee44abc5d8658895e12e48576651e596a5242619fe89951223552564acc37ba274909f30def618e8979ef111062bd3e5dc6c95c4e62b5)
(br 76
(k 7 11 0x11d11b539562acef0913d8482ae57498e9845fa1213d42bfe264ad552564f8855dd5c31e3a29d773b8dcc45396a212529ae792376926e438bb7fad527212565f86527b3b4c54a1568d92c7bcec90a5e09f32cbdee7314b4ed665556a639558da1e122947d2aa95c6e264dcc722644d2110aa395aadaf11)
(k 7 12 0x49abc88a6244529227316baac21c43af4bf4f8cb33c93518658cb4450e9f43c4ee6257d2b8888bb2c930da4bcee42d75592144461529942bc4ed0aab89a3608bb2d3b6baac6ba72af909e46b94633c899fe9f5987909f31d7a615287b21e9ca1c87a369327d5e0974dcf7848973de272b2364ae127fa269f13d578215ef2b84a270f2221472b878bd2bc8589b5d57410af4992b22684c3d56b5))))
(br 90
(br 76
(k 7 12 0x222bf46c84a362863a2eccb0f58e93e5dc6e62ff09397865cdc4fc6e4214b98c6c40637217f91b0ff65a37211266793e63cbe1215727899cc32e3a8493b2134323c9c9ea4e6132f1178e92f45e12cb9b843cbf9d9f71132c4be7665c258e3ec8ea0284b2dfe444ff22240677311732e6934eccb9a96144d0a63c7487a3a9c89dc46ab0923a4050998a42297014ed2f9cbd63687)
(br 101
(k 4 6 0x11e7fa1c84890c750943a844e6427b912ab)
(k 7 12 0x1eaa789c9c61bdc89087b4a12a114213f31405fe27c89aadea22e499569544d5e24c9f1134fa850f1b15e10e9f7a887aad1213b2ea9a7321c7a8f5a6830bd57343a7c42b3d422269f10a4f89f55a1c58642c32bc212899cd3e49d9e2131b2369da5727439091772161a8495849957273de1e2ae728988a3c8d8ab2bc55a1c87b0e7215e9321c87b0c424f587aae221fe43c9c3492b46d0ecf24e47b0d42a3)))
(br 132
(br 76
(br 136
(k 6 10 0x87acc5f8979cd673719e97c6c15559ced0e67b1c508f72bf133989ea4251cad434ddaeab0bfaa93e5186b9444c539b29941ccd732cf45191789d5556551668d8f728c9ec4d5685)
(k 7 10 0x49d176baac4297a24cf53887f1fea331e62909492535d11d7f9848550cbc25e7b954e23dd420d75dcbcff908d721c90cdc5dbfc5189f909aeab8bb2c9c8ab2eca32a96113b3c9c6a22aa42ca44385d95679215eb355089dacca34ac958b3aaa0c89a5e235469f266bb989371572b22e1ce770f0f239aee431b))
(br 80
(k 7 11 0x21cd717a5599e2acc20e72b1570f36857a4e4b9b4559854615e43aad0b1b2aa2ee364c47bcdd271ae5dc85562ad462ecab478d72567ba4e8f156a3368cf24e95b0c35d464ddee4ae26ab42c443995610e9f35c38ac242aecca1338bb5d1224c9f28abd07fa58e652cf742aae56cb)
(k 7 10 0x4fa149591a45e621572ba0ce4242ab8793e15f39518678af4f90f55d050b1b1569889f2ae8210eab9586baac518ab3ccc62e156d72829f90b2c17f6b10f1b23659a3d3e46d1311b49a3d5e23cc75194122e4ad0f9e9854a236938872362e9f11e42843d7d1751cac2af3d484afa8e5657e26d70f74788dce52751c3d5711)))
(br 144
(k 7 12 0x2bc7a8f511b3d52c445791752b2c0d788a8c959aecb5584fb2c47a3611eab889968d57a2444d766b8bb7a9610bb7a94a57c6c35cc33d57711478cf30c61901579aeab518d70d755abc8ba9596a10f555843d131b578732ecab33c55c954235d0f18eaf056e72ab87bd46b99e6192555a854608daacbb7f9ae31d4a9309b9febf439ae5754aa105dcd636f54c8af176ff09eaed4a14a5957c5d9679)
(k 6 9 0x8dabc6b986a345c2acc351c3c5586baadee2acaf35cc351c44194c75988ba224461eab6b8a3237111470f7aa647b8f25395629c7b88ecf61eab6b98629c8da1eab7a95e81)))))
(br 94
(br 80
(br 126
(br 132
(k 5 8 0x1134acd72ec9508789a947f8e65dad43a92b1772f21e95afd135287323d6b49)
(br 152
(k 7 10 0x1fe9515d3ca9491a5e0fe32caf4b2edfeb502ad4b4b9194597c444393e5d89f0ee2752eff0ffaaa5687a58972ec5da945296a9b97c6c5a861a185aa443d9473992e46c7b30a7c1ed2e30ceebb10e3b93230cab4793b3db5ede27d7f13)
(br 137
(k 6 9 0x9b5147f88f95d241e491aa92fa2c442fc8f16a873c84ea8c8f1e4d25288bd5523193025153a52cf221cb09a41eec2a5308a0d2c8ba6d2325)
(k 7 10 0x232953dc5851b9294b8ca1ca3a567b92b8894b4acf78c87bd251987b0c21c55c54558b09850e2acf317a584d97717464a2c465e5252925f1525f1125e18655a96a7197bb5ca4a520c36126e4a177258d9450a32fec251c97d15372526e99d262a2fc525554dcbc274518ce87c08a53c95548d2e32ff))))
(br 132
(k 6 9 0x12b0f524eb598a6443cbb2e90fa68f50ba8743d46177314cc6c45d766b8b52929928a8ad8656cb16a978a39594735ca50e61e576b59892f0f6479572721f1b4adeb11)
(br 138
(k 7 13 0x9da4c9cd70c21654b3cbd4b48176565af254d9a446ed2f54e96a4946bc448d895a372f88bd4f28f1362948f46e264bd1b0b5979cc8f7a8b525e0fe2bd56369f25e3caedfe990ab439fe4ad8625e7f9845aa3ca29069d4d85592e93cad0f7aa8c5f8bf21d6a10e26cff4727cc252cf23dc3fcfe61111a4a4a8c9e5aecb)
(br 90
(k 7 9 0x27c8713727122bb11b3deba3dd7693c443fe324b5313d6222d3194b421e96aecc6369923630c9b1eb1bae81ea4b6626143c6e9621c236cf43d2c1850e9b93a8c8b87bc4426e37314393110e8b83fd2cbb8ccb5fecb)
(k 7 10 0x434cb26228dea43451a62f538c6c26e265189b28d171123b88f28d370d7b91352c4ba8e372524a8699625c22c9d1e3dc2b91e753b91328c3dbdc7b8f789a4e754d94b23ca343c4ba965dc6deb112262ee3643c92c9d461769b17687b0c26e4a9121ef588a7426d1112f3dd3725478c324a9b518aaa32cb1274a8a5254e31b2aa52c44658d749cff47889156cb0ee55a8e9623cff3dc49d1ea34dc95232d)))))
(br 72
(br 74
(br 126
(k 6 8 0x2ed2b968419cc67aac6d131ae4b5557f8ab3fe2617759177410dea5937558dc9455aa2166833992e2acff3dc479dc3fea3175d855aec419ceab19)
(br 101
(k 6 8 0x4650d1318b87ac6e1b390ab4c4d78b88749492a725dc5d197fcb44b662272f58d89cc6c9cc5e1b09)
(k 7 12 0x7fcb4968ff84855c9d173fe4a1570f262559ff170ee4d9277ac3672a319e2746b33e4e1fe67cb52e1dd192d50912593cb5761dca8aa6f59c824a98aaa777fcb41fe4f9570196a7267c9c7aa5d4608f9696a89d949da4e7f9273fd315a83597667c9c53eeaff96c04b2c644ed6b0d1fe47976169a7d9d4b9cc950b1b)))
(br 101
(k 7 12 0x7ea5b2510f194340a321cfd8c9c421e5a7ea254b3124643a5e8ca2e45dfa435eed724a4bd258c855697197e8894946390f1916a51c0636ff0a5888b50f2429f6620b59cc5d1b86c2425d560fe9daccab438974e54609388d144b98e43ce65e23cab2a69d93997c6e12f5)
(br 89
(k 7 12 0x8da14226f7a2847a6e5a0f4146ff969569b38c9438c340ab88cb67b0114b4383de230d494ea1ef11424fd14b92cb54a27a6b44c89a8a92a1af7428429acf721d6a8925a2772d88851bfe4a44ca316a878d86743cd714192aaa717ec6487851a5c8c9115aa1e36f5)
(br 107
(k 6 10 0x84bd489a720879daa68f45e5b252265150d24e7ba3d3e25ac723d4a2466b44cf72723593b439098989ea32897b9ec43d0e899237ba3d57110359eebb2ae3246512fd)
(k 7 13 0x24a86a327a90d3d4b69f12747ad447a362884bbf6325a84c527a2c445164f1b232fd051939fb2511e86ad483131113f4ea4e42747147cb4fd9290a24f114bc97c6dea46d2f5a9ac444fd8c8b58687110a591f489a3d0d92bdc096c9d1e6f388aa9eb2f28a7ac6c2888f96c948093128ce4faa3)))))
(br 76
(br 128
(k 6 10 0x31d1b579ae12a51c6dff2d0d7929ea9d08da6e4e2771b4e52d7f849d37111362774b43c6e624451b0a3059d9d4b91a76878dce5eab5)
(br 136
(k 6 10 0x33ad566a510a24d6a9b35c0f319529c409b41a72b59892b43cd7528b584a2446d0a84a2a7d03593647c9c27e9a2eeaa10f4b4be731b5a8bf2732f8a8b50b597a268f0bb988b59cc6e12f5)
(k 7 12 0x1e49d8cd454a7a9c49c87d9763fd372f5a816aff65c5e5a4e44a9472d0bb2cea244955136bb2561cc9b5dd444bc517fce52a2ec57d0e97a97397aad63612b511e44f976194b528caacbd3627cbb4ac6c6b93b8d94b17f551369f2ec5db5dff137e846ca296a544ac8211ebb0bb7f9452ab512f8dbd61331)))
(br 101
(k 7 10 0xff45c405fe6b94b2d03cc65ae504611562ae22797ac548d84451b3ccc54a4c5fe2967bc65aefd097cac97a7c42c5e6227c1fa63cc4f2a507f9589f97bd62309043c45ea45c3991e55cac21cbf4dce66226e02b5)
(br 126
(k 6 9 0x272ff44cd74648795e46c95aac8f89a1222a52c65af410d752c44579134da720a588c8c30c4d1b4f88716a9b10e33a96560791854aa2c4daf31)
(k 7 11 0x12d0f31522b3940452913a08425372b13657a9697ce6622bcff8089593f311c50147c6c57a2a2ac879aea514a455ae9f3c887a94f520287a6d3a44caf1eea509ece68a8494a426269b1364353e1e51310da2bdd562acc752b5d0a454791454c50a7a8f55ace435e261e487a167a2d455a56797ac251f11))))))
(br 101
(br 85
(k 6 11 0x3de62485eb2b09bbd6427b84e5eb2109543bdd031d10e15ea303596698d2c52e6223deb3944a1e3645c63a2e9990c046388c9eab31111eb3959a2448d1735a550e1538ccadee91)
(br 73
(br 127
(k 6 11 0x2fe3a5da6421e362fe2e8926e98a424487ec74bb4088748c650d23a8a93b9088731e36f526e2ee2e4750ea104e6ce878d96127e0ee48d5e76994e64301)
(k 7 11 0x10143c6c4dcc790c8d2f0ae39c5c4c8914bd0e484878b843a362fc8788a844dd1b4398f1943676a51ee2461a11b43a6418e9990a460211e8721a814a84565e5fcdc4d89b43676f745c9d9159789b8ba1d431d2428d92a5091b868509230d97840a545d91d4ace61cd1d15939d550ea11230d8bc2431c9ca0287176958d826e43372422448dc06ce879187f04f4188948a1c48b1e5ef5))
(br 76
(k 7 11 0x1dcc71365f8771ad5f1711b7a86146d2a1951b50850c75093d48d9ef3b23a98a128dc5d064bd1b4ec8dbd52231c639368e8854e5ea8ba771b80a1c84a2a1fcbb23a2fd76a1226624bd2d11527721a3a0d1d2448baee3246d1511d3f8aea3977217a84c52d2be9dce50f1b12363a8e48d3b51cfe2469dd6c9dd1cae5dc8602ff)
(k 7 10 0x31ca39763a85fcdcc70a32fe33472ecc6284891e44d906bf2bbfc509120989be8e895fc5c3a94b41a1a106571adea14b7e90b19222f5488328c2fd0ca408573c8914ed1d30c448ca1a85508fd4443f6328a93b25b313d6234711b989421cd1547cad1287))))
(br 76
(br 122
(br 141
(k 7 9 0xff13e559dc9783b91e95558951372f4fcdc536228083bd2e62213314052a136572ec930ae5da7d432724298a024f90f404ff28c42a7d420f3011424fd348094225e9f30d55362469dccc24501a595ca5a72979ad6687)
(k 6 9 0x2acff2422fd2191a264849dafe1e1ac35aac8f29aa9a844993e6786b4093abf93c4426d1e425150835f93647c9ea608f4dc566e16c466422862a8b22a908aaa850e24f19143152ba6dff2f))
(br 80
(br 127
(k 7 10 0x147474bb23a5dcb41cd7634d3484cc4a5976137818ad541a69a27c4dc748ca26bb988999338aa6c1fd374b25e12e265faeeaafd11d09f1fc8fabaee628085cd2a51c5c9a82b9ccaf28e961fc8f5dd5ca5ae69da1eab1b)
(k 7 10 0xaf15e27d3648d3b22b2f43a3c93a623dd218e845e97558487ba431d14ba4c2444647317e8a52ba8ac7452e930997cdc4c5015781de429b4988c931485133babc90a265565e9b4f99e295274ec8b95d8e93f3122613e619884d9863a33d3b84d548ec050f1b))
(br 128
(k 6 8 0x22eaf136ff093d2d3626caf5fc4443896a3a872aa4e485b29278eabd2a0bba7a7721276489534453b98d2d371b)
(br 74
(k 7 12 0x13e5dbfcaf2362edfe6911e3fe5f1d0bb8d94706734aedff21176599264bd1b4391d46d5e811564f8bb4bd26106cf27c1dcbf9c8bf8ea4c5f92d4faec5593e4ed2d5d8bb499cdfe4bc9f1174f9271b0ce46cee0eefd46e5aff13eab4d89dbf48f0498c2839dbfc3fc7fa6d27969399dc6d0e3fcab11d7fa26fd1218b8871dc9b8e87f4fc6d5f31)
(k 7 10 0x49c843dd27310ee47a44176ff96898cdcff122c749cbc176ff9685724cbb9dc6c3ecf78e88f9391b89861244fd09f309235d98c4448a369791b23691349131fa8da1cf71ac7baed0a1ee8dcbc4b6968dcc53b44e22b3096a9447c9d13888ff4bd1b9084dc441350e1355e21c4984d31d0e674d9173fd7f3910e24c8bc6cab4dcae6289)))))
(br 81
(br 80
(k 6 10 0x3fc275097ea364765e063b0c6c8ac262e3edfe87095a9d277a94b2232b23b1b43b3ca692b6784799c52e4f014383392b3aa3c9d3fdfac3)
(k 7 12 0x8510e61ce49390e49d871111310a873fd671940449cd649c873288759895a368708712e56cf53bd42fd194065a2accf7a89f618fb3f48b93f1b2ad5e9507ec65fe21d9e61833cab89987191267e90a20cfd2ca42a970988cc48aa3688bd6563f421cab7ac461e0ff30c84a4ccf311fe618ab45d5e88c34619566789b2cd0ef59c846e2e55abc2be2e4e4858dbfc5599ef530e0289))
(br 126
(br 80
(k 7 11 0x7721e32ff1ee8492398843cc636465fe9f1fec318610232a1c39a4c4da564c6969f9b88709b2ee5e931578986321e629f8d843a6c4db0c50c3b8da960ed369f136931134f97ebb7f99c1946126d0e424a51ee9b3fd2626c439474dc7499a568dc24a690f132364d976ff4f87fc841d4bb3b89b43c4d868f)
(k 7 12 0x29452a9c3b9864f95646d4e33c85598cf2deaec44772151e9109f2acbb7f98646d3b2ad5e1565dbfc3bb0c7fa372d08ea9d26559863fcc35dcec89a36af9892d2bcc315e1ef2b42aac44ceecf15e23d86215561fe9d99d9f1948a542ac1ad4a5999c528ab899fe10aab48a3e3224ccf2ac276cf2ad228f10e12a4e6427bcec4da1d26236a76799e6289))
(br 71
(br 136
(k 7 11 0x12642a9ca530c4fa4249e2629c9f2accaf524e7b92f44cf725b278ca021438da768727c95a26cf12789aadea910930a2c333c13d394da1cce434ea30c7baac51d392d95e2bd3959a1d2249c9d99f1b80a24318f52950927697a6d260e6938a78998c89d34ad8a53ee8e0c25b26e46874f89d9772109f4d9f68761889c9c18d3e9111d425262bf1b3ecc6872421772789b0d9ea1)
(br 80
(k 6 10 0x26e4626e76872e20e62ed274d9767625e7fa765d439093d48726e9a93242b88f5af861174b9a150e26cf524e5dbfe9a9f1fe8992b4664e1fe4ae128ec548ca9b272150ecf)
(k 7 10 0x29e770d4043b91d4290949a54a5055c652aaf1fe20d0e14e8749891a1d3e49c54626852433955bd449e322ac87808cf3b95e4350119e4ad1955a550a0ba9c90a8725e4e48543a7c54d219c95154d1342aadea91126579ea44d0a2469da1cf587833a1c43c3443956f59c82adeb3921e0289)))
(br 141
(k 7 11 0xf544c21e1a80821cd689a05eaa708727dea2ac87435010ab43bd522b30499569b3c8cf10f53aae26891ea80931405560ee4f966ff2128e8ce4fa1c4984fcc4ee8cabc5393e29d56f540887263171664fa02cf13e33cde5389dcfd0eab48a542cc87a3a808d50e3fd170c68ba54af8f5a6a2f2f097bd69b1314a8988ca946a295130ae63b9a1d3e23a80a1d9ea1)
(k 7 13 0x27e1a8098615719435222456644d3665043a4ccf19c9f97a264889f2ad3644d2f59bd48b99e3dd8631c31d36f7498f755a247b9430caa2a1b2f43923147329eb2f0573ca5e26def3722643a5e45def0d4f8910c6424f540a1a876789f102cf24f1313ef713fa1a1d86a1)))))))))))
(br 128
(br 102
(br 80
(br 106
(br 89
(k 6 10 0x3f533484484b32913b90921a489f21c52d338ba1e7b94afc3fccf9084fc6d2194bd48d9699287b21e52a4a242433b9b8a6c85fe4849dcce2e6785361f3b4cc9dc6d0e4842dccc67c6d3f19)
(br 95
(k 7 11 0x1254a44a52e9199f1d1333d99e2c9574a88933e931925612f2b8ea4626719247298bbf43cc4fd5d9f0312b4ee5224c9f13e4399ca34489dc64ad9579dca4f70f08b1fd9e194468f61eccf2cd754512a32d365227638d36324fc4ade6970a31eed61ee9a12f4979c8c52c8e1fc8b91b3cd321)
(k 7 11 0x87a248e89551a42cf149466465248122e8c902874484aeb2a4c743289321e9303126439131b4851967ad446d277984fa6e2e3d44fa6d199188d9968727d2e4943ce3a908b35910348c93cecf38e9313f5218bd244f9367a84f86110a6ba7924693b87726cf52cca493856e774d909232cc64f6af)))
(br 121
(br 94
(k 5 9 0xcf40c4b99f1b5244cc3fc9d93833a6cfb9ba2f6992a241eacfbaa2e25c67ad41474d7acc63709)
(br 97
(k 5 7 0x484424bf9b92594cc44864a89094c764e4a6424ac1032b5ac9e12cf)
(br 103
(k 6 7 0x4dc9d21090bd64f0912e4793b2af4f3b8854dc6c55e064de123d52590afc8d840c265a9081766e9f1098da1e3ab5)
(k 7 11 0x53c9b23693bd47aa3c475173487b84869426364dd4f49d17949dc23773494ca46dea97112b50899091d84921095a692f097f815c879f92f1d29a7ea4299c5e52bf0854d84b995962671710b273d8999eccb7f836a66852667b10a898d9495a8919338bca499bfc2d8894d95b3dcdd7e1573bc6c92c5c93884ca5378b836a6cf58dcc43b890bfd7e29b1b7aa5d769f))))
(br 126
(k 7 14 0x8da4625491c94d22328bad4ae8725244891c6491a7694c94ca2669dc65094a9ec25c4bc5c4de2ebf0f6bd32884aec84afd2a2fc8ba466914e5fca48bc258a48c526a646e82895aa4c5797e5e85e99485448f62525a97e5ecc41dc9743e528c97e2557b4d0cb8f9198dacea610999a6e0f6c594d349b89594ace2e4dd1918b2991a7c47cee16a9b23a8f9dd194791d47e8a47c62c8c18a87919ee52c3)
(br 101
(k 7 10 0x49d1b465093fd1724abf23248eeab512524685949238d842c6492a25fe1ff4d2622324dc869b175d8484cb4d4957e2143690b1959a7c46e3294929a6815e5aff11e43c6d6a09f44a2e4b633534a48fa4eff1264386d4fc6e4abd)
(br 141
(k 7 11 0x147294242333b4a4dabb13b277232251eb51235a94d5d88ea9a53487a0c2491887a087faee9b190611155e1eb3105fa9d357628af559ca50a9f1fe4b8694382a68926e4a535eb291fe24d3391c640af3b12e95a6c251ebd0929b44652a915e894a126546427e4a9b5d89da83092241c46da0c656a2f48ead484b154604ddd5455d967291665ac250acf)
(k 6 8 0xa3a46c317a61ca4186897dbfc27c8cb3d7657890a248fcc52324e81a42cf6192b2460dacf93a1e9b067986897d89f4dc7d7a8f))))))
(br 68
(br 94
(br 101
(k 6 10 0xaed710e54cae8f043c8c7ec5d2eb311b4a449d2d7fa37654291b23646d237fcb459c64659291b12593c65ea13a2751e16d3394c9e0a9f)
(k 7 11 0x1229f10343d3640d0f7dacc15fa08ae93578cf59919505294f9233fc232977f99eb310a48a7c21d36b547c6c47c3da74ff12da68d2a08f71b5796b3fc3da7493a3c9ca5a23e831b4fbcc4994123d0e494852b9253d83da143da556646c8ca3c21d37929953e1371b1473cd174d95d6afd))
(br 90
(k 7 12 0xfd28ccb1028f1965711e8d91b2bb3c409fe33c06d2da9d9e8f8d85b13926c8f33a4de61033965853a431b11f3745c8ba3e0ae2da9e36cf7ea347f9021027f91f2147de6c318646dfe7999e33c33ace2e22ecb438f330c9345c59a1d3645c9393b8db3c9d9f68723647d0f46e7691a4d4ed5)
(k 7 11 0xfb13aa323e53450cb73b3ee1ed51313edaa0cb8bcc43fd176a90f61bed46bf11b0b63dbcc82a4a4152534902cb4f8fb06a8d11ba0bf4851178d9fea31362831f3f4850adbccb6a38da7c7db0d2aaf0ff45cf69289b7e823ea34a9eb7d8d8ff22e415ae9d6587da772128c8190afd09f428a32152b1b6791b1ecff11a87c5c8ba7c3d90e23f3922f692891f3d5034691f0f643cecf58ca55aab3)))
(br 89
(k 7 12 0x46cd22bbfc5067a7a88dd0632871331ea828d72dca46b9fb199187ec662e7b11f0bd7fc6c32dfe32e7a4d8cb7ac8c4dc5e72236ff4f48d9fa9b24a658a9cb42ca3636f594891c9491bf44ccb2cb129a98f591c6e329f23222f3951829d0b2926c5e83daf4699dc66364a44dd3b5ec65facf)
(br 94
(k 6 12 0x246b523633c17667c6e72f319e39bf52a2331b1fb294d8949278cc8c8c92946636cf4788dce44bca447c65969f18611e3ea7d962664cc93394a44b88f47e4667c652aa3)
(k 7 12 0x48c7e9298da5c7ea7c5188f277297e869243392824794642ca636cf1297e9aa0a394bf494b56461a4a308ca3d298fbf44a494c9d218fb559ec319661832cf58dca5051578da4ef345c14de6628466431765a5d3e49cfd2368510a9b11b9b9033d64e8f67aec354cb8b8d509b2553e29ca339466462369523c1c539466366aa9d9eb5)))))
(br 90
(br 68
(br 97
(br 106
(k 5 8 0x1dd3d3c88f1dd4610da5ab2a1438670eea35fc9c878872fe4e8f8792fe4703)
(k 7 13 0x21a4cdff050776baaccf0f21dd4647c9dc9e1a4ec9328ccf7d815651909dc3d4ef050eea347884c7d230559dcc723e3e47d9e3d647211569da0a416462859f27a1ab42acf25f86b27249eb28709b93c151e1af231eb0f0874e956297454094b86c9d471125647d119692b4ec5095f4b9091f11ebd2be720d68f21e0623c4790ea11428f88f93a8d9ef3))
(br 106
(k 6 9 0x559e445d3b3b98e9a93b86a1c8f8a321e3622e799bc930f2ab11798a1e4e9b17e51886a8aa1232cb438a30fb2cd9650a1e36ff)
(br 70
(br 132
(k 6 9 0x6baacff33d17156679172ae86ad09da3d0e2648f3986790f3b81c6c5fa9622ea5aac9e47d172431b39bf42bc7340e425063621d9ef3)
(br 122
(k 6 9 0x1664788f47d5633d230ab8fbfd473927224693bfe42cb2721646b2068f9082776590ce63ef30873feb235c8759c52eda15695b2c8c133654acee731b0819ca3628b4b4164f11)
(br 107
(k 6 8 0x2b2fd4b4889fa8dcc43b95e4d45965ce48d87349e2215f1b9c91f2232728a9e895436731bac88f9973944488851abe724cc6c46d4b8fbf662ab)
(k 7 12 0x2d92665ce5110998d8a323e2221cab7e9973109bbecb323e7698a3646c5687e95b214151f3b147174989395545798a323c49d1e2ca3ecb1462468fd1c2bc9d170b636a1d973155abc47c9311f45df6af02d8cf175789b8fa8e725a42d9261555f397991f049cc62e8fc9c5689dd653210eb34c51f9cc8596197392b48ba4ea3073aca545788f9689965a1e36ff))))
(br 43
(br 169
(k 7 11 0x2ccf508555b5c2f51e9b12615a47997093d43d51e65b5d567913233887a6c55b5c2449b3d55727478ff12655bd55a35c35d57277982ac55a3e4ef5098c9d1e9b047c8d325581eb39ada62ab93b5d97051febf)
(br 160
(k 7 11 0x7ea6c4dbcc23ccb438ad32e0a32d7e4ecbf196879188290ecb7f90521abf08747c0d2779a4c244426368753b3c849ae938913d4af2468da4e428f346e96d73c9092f4f32369387aa6284c0d279ea3c91a3693b2d0e1e71f0f54795b0f1435699679c9e0aab)
(br 67
(k 7 11 0x52e370906b9eaab38bcc369097e8ab8893915b2290288a773d1277f86d9dd66368f2364d8712ceb7903a3a4e8f5589ca232749b2c6ba1249cd7137313d66e2473135d8e2627aa133d277591964eeb27a93b84d2e3699)
(k 7 10 0x23c849aefd12648ca5c5c939af3b55b2c4d95b6b847a6d2623c3891ed755bcc15a65a4e8a24dfe19649de6d70cb3ce4ef555893126ff15e32dea32daeab0932ad5e5150f28b274da3c9f0504dbcd326789b498911277995b8d8f332e96d7559ac24d5e3ce1224dfebf))))
(br 160
(br 85
(k 7 10 0x1ea9523d43212fd12735cf28289cc650ecb23e3d64693bcc4d95e6b89126caf15ed73c842b5c84d7caf4a8bd1666bb2c32caf2f6b28f43c6c46cf332e1232c9397dea196c729d36196c749d5e3cccb24e8f24e17e3ea36b9192632b22251c6b659e7272123fd5f98a4e6bc6d0e33)
(k 7 10 0x47a6c127479bd36f318e4ee362847ea729b47847a6d96871364c53b579fe23cc73fdea09b88a368f28c7f8ff93b2d0e3fcc71e68da9c46d4e5fab41ad5e4d8af26cff8291b26d0e8f050c9d0ecb22a4c24ca78494344447d4ef328dea41495488f33f4a311e51c6d0ecf))
(k 6 9 0x4798c23d366f14e47b3c8d91b5689b0a77a93705478c765a4c8d9e66591e32d36196792561212a5691f1b24ecb3cdea2964a8d68523647bf49f91e4fd0af313d3593982b2daeab))))))
(br 76
(br 103
(k 7 12 0x96c6e3a950ee4b63a6ac8462a7a27a9ba771b90c249e88ebcd2a4ec47bce42f52360eead1aa813c89327c638eead0d67aace429118e1e6ff4684464f374f8c712d11e50c25219b98ef33f63a24e286071d6a8ff42436885284934ac763687)
(br 89
(br 67
(k 6 11 0x1367aa3cff1fe9dc6c4ce369f1fa65a371d23a7f832e43479db548e97e46deac513723ad59d9fe5bd338b89b44438b2e4617a36d65172329e9ea4dc8cb79373b8d95c8e846a3b238d9aa6b)
(k 7 11 0x9b35c1968d9bdae1cd5f1713626d8e15c8e9bdaeab073579ae32c37c6e3a46c28f21659219cc14bf2b84d8e7216abfc3d4e610f46ea6474f59199c46e63174d8d546d5e35490a3e919578bce51b7f8ab46dae9f))
(br 54
(br 145
(k 7 10 0x6aa3d372717e6593647bfc4d92765b5c909aa4b62212a90a7aaf2ba486cad72969b8dcc443936284956b8d5206f35f88dc9e7a17e65abc5f86565a1c659423549e9b23665b5e431d23a14993a7d1d7984fc3e2223a798d811f056bd84f310ebcc6e5a1af61149479655088f4749f6bbcc3b89b23d0e6bc6e42f5)
(k 7 10 0x57c5c84a4246a3aff0ff23c719e8ff7ad0c14b57afcb5a6e42d529681a5b1111e3588ba7d2a13ea11fe9da2e9557847946ff06b4a91eab12a47a7dae5641c597174ed0e4ec5467a09a9f15e97534dc6c798a123c8da55fe3545584ac6dfe17ec779c755e1fe7aa34aca62d51e65f8931ac7165c750e11d8dbfc9891b8eaac4f5218ebcdaf3f))
(br 142
(k 6 9 0x591fa8da549389b7eafc9b8d532e8e2b4a126c7ea367739a0693c849e8b08a19dd8ecb3549b98e6bbce4349)
(k 7 11 0x12124448c9c4d89b658878dcc45583bc8536d70592050521cbf9c855b2c1dd0f1b90bd47a9fe2adae415365fd4c49cfd9aa5a15e7a93d2715e739092d08f2ad9606347956f579c869211e98a6c4a8eeaf0574d97e1fc7765a3eff17e596422ad2af50b22ad2ad79ca3428c56943210d6bf5786b164359421ac7f98c8536d5)))))
(br 80
(br 103
(k 7 11 0x3fe4e4b449d3f214266ef30f3111373fde68889f25424c9f2e95b218d819493acc9daa910672422ee13371fe408b5a77190c6ad47c9de61e6221474b40c8c9191165729616d24499171d3cc9daac308552e4e8c92709bd65eb2125a7f91d3d447d64ff93c64958ff93c25e60631deb31d0ae7fc64a085ed651e5190b098d91d2072111da48bf06b2bacc9c0ca631deb31b23693c65aa87)
(k 7 11 0x1ea931fa6a8fd22ed55f842a227ea7c88b0cf221c57c854fc6c4393e61bf613311aa10e1ea4595d3e5f1e6476226ad24f209f79bd44989327de66aa427e89f13ef58d97e33232327f97a3f51b424d54387ea548ca1c6aafd3eb3))
(br 103
(k 7 13 0x10f091e4849ea20a439ea8f8cacc8190942893c64329ea798892113b8dc25fa4f52127a31481cf4653ca3327038c0e430911e4848135bd5e64f5aaa710a0c68cd04854fa3a4748e9ea93a7de6464c37ea541028cc9e0a20cab30c7aa3a61c652a2348f11ebb2acf2ad)
(br 89
(k 6 10 0x5721c35cf5a98d729c87468ae32cfd1fe6b90f1b15d1d8c838a1c659ae12ab0ab4a97a3d4bd438a735d172128ca1d0a1eb198886ba322f51f45e12952128ca1dfa9f)
(k 7 12 0xfd13e8f32cd506baac9f479fa6a996592227e9114f9e42ad1e2adfa65c2449d03175e665881a3f1d15cc35682fc9d038889e8ca9b24286ab5aa24ca0aac23c7aab556570ad55a3490b542043947d2a628ab15e255eb1b6ba7c30d2a1344788f55986ad186953c865aac27a8f5595c65a34c313653b54b2519c865a4c6591e6b95e2b4ae8eaac47d2a6b8ff3d4d72232747a7e3323))))))
(br 94
(br 132
(br 80
(k 6 10 0x48b2c25c949ee2e31636fd2ea4c82837553492977987b2cc3087b27c92977ea5426c73434977987307b8bca5fabf117368ab46c8fa362ce2e46d0f4b308990c58db3e4e45cf33fca0c6d2ea3)
(br 76
(k 6 10 0x1eab321cbf14610eaf448a34b8ff59895a36a3679a41315fabc87a8cca33cf39691b4d459a5479a36f58c9ec17f3743cf6448a34b91b67867c9d0f9688dacc7ab3e329f)
(br 68
(k 6 9 0x6d2bc850da4790af312755b2c488a0aac488da194929f659fa871fa0f6af26c4da7d0abf1564fa52167195692d215e6157531e646d57411222ad0a7b0d745c57d1d1f55a7dfa95)
(k 7 11 0x8d9edeaf332c65acc6291e2ccc57e89f22eb365a1c14193a2e5f799fa0ab4ee824ee331b11b47d568bbf446e822ee5a59e32f34b9192824ee32852b43d93e8bbf566951fa11e7f97d0a45d6647d1711e63863bd5e72718b1b678f333c8b9ec9f12b46d9e79d052ea3))))
(br 126
(k 7 12 0x11265113251124c8998da54266361a43d8a36792a99aaa6a46e4b4b142bf047b152244821cab48d052a04fa263695132a32fe62af2464a66247c5191943c8c28e3ecf48b0c224991fc578d848ace2e0ea62a4489ac844aacc309f30e622ac27d1265acc7c4c53e089a0a1e76225e71b0514488959c5d2ad7)
(br 72
(br 150
(br 81
(k 6 9 0x26428494b149231532252953148c99e8f4f8a12543bb14d3272465992e3ec92a6c62c6cd2ff0c522329918953159ec3)
(k 7 10 0xc307b42aacb3094932c58d84cb1622127559ec559fe9f6587facc5593ecb9ea1c3ba5612e5999f3b8c8af15eab2827fa7c9daec7fa772927a4f6523fe328f8d88919f1979a542acfb4ecff49d122cd320ae26cf73b112c30ab9d89f0f6ab91b5c4d847a7d8b278884fc8c990d74e9270bed755a25e705))
(br 156
(br 130
(k 7 10 0x7b19e8f0f55593e6285f1ad37110895593651d3333cbb4a8ab35bcc5d956678f61863d83dc8d1f752eab44b89b9199e19e8f2ad3e18acf618ad21a9b314f6a30d72b46ba4e43a3d1215b5693727136d709f2ac3da8ea6f5918f51113db5d670f)
(br 81
(k 6 10 0xaacc421deb233cc2ce36ff18ab3a36cf1239392e5998a3d68225ccf2ce329f1364643893a9b0d2ad2ea56b164e3cd5343d1b0ad26cc593c8dea7b09531646254ad3159ec3)
(k 7 14 0xf535cb30d757966445ea7b30c5691e638ad878cf1ec9f8d8ad23cf32ac09b63b3cff568af79867d9d1e6910f46dea46dae11ead2b6ab939ec1dd5a48d1ec32894b0ff8d89f0c347abc45d2e67a0e4f678ca541570f4651e3162222447aac6288cb3d1e9f1129e93b3fe32445eab38d87a8f5a0a32b311799a828ca7d9687)))
(k 4 6 0x5096725264928a9a8dea4aa0b19)))
(br 78
(k 7 13 0x43b5c3dbd43d4ff5192565823e4ea32fde6692b2889e623c91a1d46c323620b6979925111b4c16621e665afc0a35979a5415e5b9393343eb21e6479962beaf271fc65cce63050cb43835cf66591f6943e0af59ca242ccd2197051f665afd3e2fd5e28cb3166bf7a81eccb91a4e87c15ae99)
(k 7 9 0x2bcd71fe6b85198a544c53657afc1a4559f4b687c148790f4f94649cd713eff8c863c9cd713eff82a64416621f4692ac32e0a5fa7dfe2acff25455a5247c14bf5789515643d1f056b8918c746e620878dd9676af1e6414f65993ed70b328cd21312d98c4b966bb4fbfd332d)))))
(br 98
(br 72
(br 81
(k 7 12 0x869ed5ef31216a932ff236a58f33551b45e9e11af37a8d530d4f31088c9c7aa1461bf493c86524853227cad1ea7b9cc8c4a5264c8d58b884a4d5a9724e186651aaf5a584ace49cc246ac86560d2849b495486360c31e65721242c756b3c7f90912eff4f87f9ed5a3fc91b3deab3)
(br 130
(k 5 8 0x9390d9cc444e54e48c21cf53dce55ef3097539669907b4999e6188d18e3c9ec67b0e42ad)
(br 74
(k 5 8 0xf32129487b2ede72d0fd94a1295a84959218e966cf1e624667a3dfac312194a72565214e55ed5)
(br 67
(k 6 10 0x49d1e2773f6a90a6d06ac865623c21696a2bcc88a42d59393f111166b3278db3c3546723c853694b5644798f3924e7ea4248672d53d8cb3552eaf12d4c8909cd1a1218da65eab3)
(k 7 11 0x23afd53b3cc312957b54918d52359e59a642ec849aa9730ccf568c31fa798469c636cf5384e4f6d5578618aea9e9cc8c4e6467fa2e976aabc45c46c8d323f59e61a9c15c8da3a634b9233d86387b57c8c3788ba34c63da5daa618c71ec8d94e8d07b4bb5431902c367ab64279)))))
(br 76
(k 7 11 0x3db5c166ff0ab3db5d2a0f6d7518ff21e63a1d7f2d0fa7a8569ccd73d4f68e856bfc3d9232ad2e2ad9ef56ac84429665f85191747e9618642772ec46d569da5daefd07ec85563f4f35f87fd5cfd2fc8b9fea31174edfa4ee372121d2e1cc65bfc45d963d63687599573f4870fd949febf29695a36a32764ec2ce76738dc859f09)
(k 7 12 0x9528c88afc2bc5593ef594855bd4ad47433d5ac312325c43b3e3a21caec8c0c7597f90e972861b9432f90ecf7ab54f3210795f82ac798ec8448cf6bf5784fca452d56776b91f051cae3f3110e4c6532361bf46585f9b5e63cd1b17e9f428909dc61cacbf7e91b05d3990efd09521e367ea7d2e10a8710e49d465fbcd9f09)))
(br 72
(br 97
(k 6 11 0x12b26ca113b9082bca2950ab296908ef3b3cab672276953f4818ad9d9432194c8c5086d88a1e819032068f94640cf2ad9ca2488a3a8192740e422731f4750325227694c7cd211f030af1f3cc855acf)
(k 7 11 0x1e43c9f41e6420ee29cfd0e5907b25e720369f4f32325e42992424da849192e25d460ef2325e42ad0997f91b7989b13a1e46590a8c95918a726c9512b291964d9e481843c9d968914632e42995584a8af32e427b24299132ff0f240d1ba28990d2434f27b90bcc4760624327658897aaac4451f9394b2560611f030f31f90b3d5ac7))
(br 80
(br 126
(k 5 8 0x40c32a5e42af15e1ec7989991a2e9b0f39fa1e3abf23e8c92b47e622fc28e427729e46c3)
(br 144
(k 7 11 0xcf0faa28ad514f64babc5687ad0d4d918953d449d1e4d906ad67b0c8e9ea56c91d747fab2a29eb4b0879da47273d845cf35794d515fe6913626d5b1372b79c749da464dd3f1373b79bd52e5354521c5354534a3ac311d32a6c4ee0691bd59ebf1662b42c92734c655e0c6ff12e9309765a1c3d4af26e4632d2ef35f8439ec23cae23e4e53c8d869d)
(k 6 10 0x10e2472751abc919128192387b0c799266190e3c89748c79a470326b0f3481133b439871108943c5d0343e8abf)))
(br 76
(br 126
(k 5 7 0x2431d0c740c854dacc10a81c7536bf11b79859c84499569514e4d966a39191748d7eaf)
(br 144
(k 7 12 0x9707d3b88f4e8ad29a919e4f61ad1f2752e11b314fc23d1f1ad2f5f0fa1acca468f323092c9d1f1936abc47dfe5587d2742468f3c9ed5ec715e24667bd423a6d1e646af358970a34d8b5c8d5e6d98afc235fe3fcaf5f88d4d8ff8c8a725c33e964bc65ea15a7b27c5fa32ff3d53ab3)
(k 6 9 0x46d192b55ecb2ccbf055a547b0d61ae7a51b2d5e3fcf559859a6caf1f7191662cdeb0f5f83b90e51abc15a7b57b1cb31ea25cb357afd3b39)))
(k 6 10 0x1fe518988790f28cce5eaab638f53fd663fd7e1471f28b11055c7c5fcec5f9a4f59cc3c3cc0d869d))))))))
(br 132
(br 80
(br 94
(br 121
(br 102
(k 7 9 0x11e23d9eb52942d64e29b27479272965dccdff1526a2662a25f6109b4cc9d1e45d359b8a514a9acde373106793747d042651e23cbb9bcc64e24e98a568f8a95b29b1507b23ca3a6961144ba4bc9f296574ccc636f5)
(br 95
(k 6 9 0x12f2f1159aa6225c9b99c5c4ece64ce2a454738b89b4bbfc33cb63d92640d6a21a6140cfe224a50ae7b398fd2544f8cb978f6a53d52f37)
(br 81
(k 6 8 0x10d4c48db3c46cff23d9f2707f99e8e4c50d1367f8b91b3fcab2367fb3c5256a8f93c5447a3613731237197f8a6a5f1b7a897bd61a97)
(br 74
(k 6 8 0x2327925aa50fe574fd3c87b3f523310990925351f333c89f1ae93a3d6a1ae49264ff151224b54d1eb411eb332494d465fa97)
(br 151
(k 7 10 0x3d41ccf54788f67ad43d9314786767aec4366a8a886ccdea971762649b3f830ea66799c5ac9d1e1954907d196a5369231911524c346791b30bd52e6b0f5478bb1eb314553e26246dea2b61a9f21a7f3088c9318da7c8ca923d6628f9388f177372631b4359e434399945363286a9486c54869278dbd52e79)
(k 6 9 0x19e3dcdc990ee22a6595c2f9ecfeab2563fe4e8ca62869494c5111074d2d49899f359ba7c868739b873329314354a8a89ba1a7b505ea97))))))
(br 86
(br 60
(br 122
(k 6 11 0x1fc9135cbf28c16e5e4bcf60c288a4e6bcbe369f0a5a82771fc8f2b93e49cd73daac4490647b0c8fa6e958a351423e565b1ee5ecf)
(k 7 10 0x13e3da5ccf19e4bc4f8f697d252f4511227cff28b4d4b99e750775587b4b91b67b145165e12ba4d145165f0d2aec6524a4a335d097c46934528b0d9b92f176659572743519a6a948ba221868fa99274ad5632dfe4444f98651cf655d0e6e1564cc7f4fd0d1b2b2c0937a0cbe1a1ff1b07f28d0699cbe3315))
(k 7 12 0x296a52ec9704365f33678bf23697832cea3dcbe2b3307b7b97efd4b90d19f1b22eab12f8a8ab9a9351434dcaf153d652f7093979294bcf6bf3f87facc8db3c7ba4e8b88397a3620d2f30dfe55c548689333e367fa5d46610cf7a8ab25cb329447a36cf89833ca19edeb2925e6187725e732b8d22872919eb4cbcf7454d5ee33c33dea62a5d4691))
(br 101
(br 107
(k 6 8 0xcd12b18b533caac1ec9f4a8934cd0e2665acc59b172364a99a095b0c5443cc696ff18a1b4b5a685dc656646d618a89118a6d11e43ad6620e6931ed2f2f)
(k 7 10 0x21cab232ff1264451943cbc889fe999194465e4dd1106e4bcbe3e21a7f9564be667925e88a464e9f1ee2327b1fc8c91949a5e5e8b8599fdfe0918ca548c9e43287f8cb353ebb19a4797e5583c95d3e1cc7ea8a933dd0e2fcab27c4467697888ced2f52a1c28a3ddfb3b43866cec8daaf2f49a5eb61eeab0a355c5c97c662a4bc66a5e9f2ac5f99b170cd8b87f97a1e632b))
(br 126
(br 152
(k 7 10 0x12f4d9569f2961dc6712a9f3363e5144faae27470ce2ae8e4b8479464bddc3394b4743cac7fa360c26713e2ea5e5e13f1b668971de26bb0a5b0cf244e6a4ad2a3fc9f30cbb5a8438f74b2363d9772f44d8ad7)
(k 7 13 0x39c3d2b2ec958899ee73879773512e5988f1eca39a9d424cce4789f59ad45593e44ccd4d97e47d2d1772f3284399c4399a8f95a9412f5dd352a45c872833710f470fe4b8975da6427d414bc4fd4e6e8d8bb7f99c4b90f1659a8f5285f99c8f12d0cb4d3391ea509f33946b35ac6423c7ba7c30a1c95afc33aed4a2573705795a1d2ec5))
(br 136
(k 7 12 0xbf136cf16a8725e563d4b56b8b55dcbc4c56a629310db297aa7c26279328bf21f49528bb236d78a8911224bb5cbb629130734f9e427ce655a447b91b97b5c50dee89aec93c3dea7b2262d64e97a561365dd1515136a2ad45289f2ed6b13988972267b90e916292b2629392e46e2b2f286f714567a9b137aa3c31515a3a1e3d4b51ea5ab3c505ea972a661c5656a3)
(br 141
(k 7 10 0x43497bd48a8ff1772f9893726ebb6797433d0e25e67cdd7619a43bfc999772f6bd843999a33d6a21ccd878cd3fc5dcbdaf4d0878a87aa4c874b89399c9721d9e87a8c53d2e439318b8f52247aa5d3e26a874dd9e1193d59a971fc4f8791fd9eb55d919879173fc59a663689b2ccbb5acbdae99)
(k 7 12 0x25c1ee9b678f626d0f4710e3359e24c874b847d862b2b07f2d5360e67b22a1fdea1fd6a9b4f843b3c4f89326c8aa3d9e4bd4c67a2b371eb29958369ec1b4735aa6dae33c8cccc4d87fc54a58c9fc529661ac33a3d3767ad57699)))))))
(br 102
(br 141
(br 93
(k 6 13 0x464f55791e7b1ea970f68c94e12a40bf5214ba94939153b8fd4ba4c9b9271dc939332d4ee814d69a32c7b598a56293745c4cad4fd486628c88a8f64bbcdea9f22e9ba4224c938ce8f2156acf)
(br 89
(k 5 7 0x11729c8ea1e870aaa3353659171ae8ba535342a7ccf)
(k 7 12 0x35c9f126970caa526290a6aa0a3a4fb3c87852d550f35e2e475fe10e998a5bd4af317985f1e66b93726317999eca52b63ce62c521e4c5e6891e6233536594d4c50a2a6f54c95d3eaf057936578a8f321d1209933a2f2b43c8bc7451bcd260ce499e68f21c8ba9d4a1af5345c35e9a8b9326d040d351e4cc544790aa54f897a6aa099d1d1024990ef3102438499e4aa92749a051e2047721d3242a7d9eb5)))
(br 121
(br 127
(k 7 9 0xa533c24caf266bf8a88bafd4a0cabb11d67ad44b8cb8eafe6f5511e4592748512196a50573d9dc32e2e5364e49d338aa255e1338a87f529276792e655d86926f1d10aa68658f66952c5c12ebb99c557f49)
(br 155
(k 7 12 0x87d35128f085959369f1ea27d8a1b497196a533cc30cf2d86133cf69f3283fcc4891363d8f525a5c3f8cb35a94cf40931224972425a63a184439646a2d29734a94e6bf10249d3e3d4c31ea9f4c4f63d4990ca7aa7d2e17c730924b8fe651023987b19d3ebf52899c9c7ac859ebb2a69792f505266191d1178ed554a48420cae4393e21c5da3c959ea9f23c9d9eb5)
(k 7 11 0x852944cc569249c4dc5e6249deaaf0fe1ea8957867cad3eb524e454cf1948ba6c679dc65a5e924cc4ca672745e62bb098c565e8788aaec2d5366589f2d57749196265335dcc64e0cf93ad6564745256a5dcbc2964296c3c28f1533d6b2bb0a3c0ff152955e45d7614a679478acad7e24e8babc4ce9a49d172daec819558bafe62294cf4c58a13690cbc26e4eaf0954cd2193aedeb29)))
(br 101
(br 79
(k 6 9 0xbb4ccdd2914dac8fd534d223aa54c4b4d55024acc507b99d56531725247d2745d02132a6c9c4b8f629503175d8814a440c5d67532324488bd3d195d9370ae5dd2c49d0d7e092611b47f21566ff)
(k 7 10 0x4744757e465772f1158e9ae1ec975dc5c2fe3a6b88a9ed76ff1760fd2bcad1d0a495c618ecbd0e2524cc879bc743daee2e1434655e5fc745faedfea51539586d4563a4557e3dd271ee4b9af2f1295f8814bc5c52bfd7693))
(br 126
(k 7 11 0x5d9872b12661c7ca4c5c978679d887afc8b89797aed261671f21c47ccf1712e994f89dc3c5d9665448ed254a62c5cf7370bb4f897ad4bb4985a976939d87b0a719e76a561a3c13e9723a87a56a54c58b2925252d3b9091d47eaa214c51768ea969230c97aec24ca55dcee32ff)
(k 7 10 0xb50870cecf478c51eac394cac16acf47a527fc7495b5c9596933c4c6572918a56e3aff5f836b3c6b8cf26d1f531261353e0a896d1f2b67cdc8cbfd6a242a512e4dcff5293767d244d91e949039bcc43d89547915294977fc657699)))))
(br 98
(br 103
(k 7 11 0x18643cac95a3d0d2425aa5247a64489864a50d2590d30c913dab4ab92b978f62146d948f715b1324f2b12b90c0d1e0fea510ac355c4443a26518874de3a28ca510a215275aa1e560973ca9451a455b1b14e11e8da1ab524e4a50d33b0c94a3686a9e5e10aa71324288fa4a1ab54383d4db27519293fc9dc357ef3)
(br 152
(br 121
(k 6 9 0x28c5795630ca1aacf21fc913f4d74387fb0c93aad474b0ce4343290db191b7a9b54e0c64f995772f2527fa1abf)
(br 126
(k 6 10 0xff0bb7fa644acbf97a1c06d4bcacd71aebb97a4c47cf7484ee5f83391ea595b0c89a568d9114395317eff4c887254bf94a7c899761963dc7ca9c6d136b830cdad727e56ab)
(k 7 11 0x12b35c6bb0c24c87958bf2d53e6b8b526e7fc8576991262d4bb177294f9562ad4635c2ee5e9f4288b9572b27cbb1fe8b8b597b5d331b09327cab6b81b556d74484ee429321c9f2ae56cb25e7ba6ea29560d751a4c45dee9f252c31ee4acf76baacdb11)))
(br 82
(br 173
(k 7 13 0x5250d4dd130ab659fa61622f71327e9e42edfe2ed2624f1d43cbb5593f211960d5e64c921246227ea1c26636484619566b1228788847aacc321dfa1ac7915687798ab21d972b09f3cd5e222af43a244c87921de6f52221872b1ecbb7e91d3fc36ca5e6bf15e4bd2e30c9f2adee2427b12990a1a525217fa5cf225cbb079909ed7ead)
(br 187
(k 7 11 0x27c21e565dafc4f94e4389321c7f0febb5fbcc4f9127a97e2ec89176bf7e8579e4952227ea1c1fcbb8bafde67b10e7b91b90ae622d1213f1b3cdea24e6d2446125e568f13721e920cabb908bf1fa972c8bf4aa643c9ee4388795912cb22e4b855a2e61908c327cab7b8731fc7b5f8af1ec3da5c17d564ba2cf2ad)
(k 7 9 0x890952fc92f32c2cb1219683590f21488f536c443f97e1ec979fd76474f2990f21e4f79b90e2ec43a7e423cc9f448bb2267b5fbf42acc230c9f2adee2ec799fc909ed7e30cf3097a4bfcab26e90994f2ad)))
(br 75
(k 6 10 0x3c8b27f9cc871967f8368ad7e9cc8717656a465e17e489ae5d95b2f0f24397f3bb4a4c1fa47d138d9965d9491b32d0e21d320e6ad25f1115e4a90f1b32eb69f)
(k 7 13 0xbf21c5a90f0e6ad3cd7e9311321d5e9f13b4a43a81ce42673192735cae90a6794cbd5a23c874a62279b0c7984cc3cad3cce649c5693f113cd861470f3cd5e4a54125625a949dc5f8fa4ea3222f72ba9a8fd25711a4c4c3c9968d9290ea2ed05fa88c85ae43ca31e50eab)))))
(br 103
(br 141
(k 6 9 0x24ca313e5392623c8935a9411e5d214ad9a85691ebb90a444445190b4140a6a2768120642c35e640c858e8671332752c4ca1b5908193a8eaa87)
(k 7 11 0x95d2cbb2b41fd535d90e1872b518bf2569312633b0cbb56a0424cbb56c349d83d537a8a8b1540e565da3c9594bab8a4d2e5e44d1f23f3b15a5dcbc4f89f4aeae4acbb97cdd024549dc9c20e7695c0c61aed1f1125697835d2ca393843cad274785449dd6643270c34393e0ecc345d2c11647c864ebb9b91d4842ee6e4864f197f93722a5dcbe1af3))
(br 97
(k 7 10 0x11d22a7508144b5c3dcea18c479d65e17e47cbc31d3512ad13189a3e93840afe6e1125da3e7606b4ad031511e8943c44959762ed1e35dfe19c8f52bf4318bf28d022050e28c87ad85d99c6b2fd4a10f2b1af2f0bb4bd1e7fc9e2af3)
(br 79
(br 89
(k 5 7 0xbb08ba6e5ead176a59fea9bf44d9771122e4ca2235d17266a71b)
(k 7 11 0x42b5c31a2f1112f46dae9910e8b849d351e10eff1ef532edfa22e49976818897c4ca2e45cbe35c9b24e5f2665e17e17dee2b4f597a043d65e8f8887326cd745c8709b47a2e1cc9b4c9ae6d0d7319113aa2e215114397e362fd2f12f398954be2f5314b95c442e92a0ba5724c4aaecbf2779c544d9ea4790e09b43a3e22121398675d995fa21aa4cbd2149c9bc44aca1c88afde6a5))
(br 73
(k 7 10 0x48d5428e2e40e5f2b19697aec2b4f3908f32b65e3ccad5f90f0979cd7ead11ef3938a0a5ead17e4391ef381a24439fa21cbf4c886c9c3c91749ce6bf6585390e7bc0c36c9d1ea512721d9623a878d91b23aa31ee5fab44750ecb8b8a8a651d11ebb0e68bab65e133b3a1c21a87349498ec5c7fc9c8c9fe1b48b90e81256c286cbde715)
(br 82
(k 7 12 0x19c338af29cbb2fe92fd17e5dcbc3cc6ccb0bb7e9962bcf226cbb5fbfc7f9218d91b0aecb3fe822fd2152493a370d8e84188f26642a4d1c338812591b88cac24e819969286c765e871764788692712deb2f53833aec3fabc9d9539590d97a9cf229c25a1a7f5f87aac2815250d2aa90a9286c750ef3)
(k 7 10 0xd711b8aabc57acc8ea5e2771b4bd124746ba3b2f27697c6d668711bb2aa621e5e2bc8f17e5721e2af31761e67f2ec574744d91e5f90f2f8a8bf21d531366b9465f832a050f2f4491d4bc572fc2ba1d66ff)))))))))
(br 72
(br 98
(br 103
(br 141
(k 6 11 0x40cc69da9c0631ee065ea5d5a1c49da265b0c649a7721539e45a84ad2721538a7a64a7599ac2ce762cc93a9e224e57a8723e5e8932f52e4d46d2f50aa3)
(br 121
(k 6 8 0x2769bc742b4a79489bb0c87478bd1850363cac21e6e20c875ac4297b4b9e8a72f66227c9ea0a8f10e1c4ad828bd51b1e5727)
(br 126
(k 5 8 0x3fc8b44c3490a3b8a35e937132339471f458b317aad3dd2c12ead29cf244d0f3b)
(k 7 11 0x8ba570511ef72561415ecad8ea310a10a5ecad1e4ad8e0653d5675d1ea9bcd49b98e0d703b09ea95c843c8b33d4f6584d6bd4c8c31273b103a898e2ccc79d92c5987bacce6226bd4783cced8e7b56cbc9d85995a7b8982ccbd97a64ad1ee6e2cc35a9c21d3e992b41cd66569ec27cc3a5a8e52097a8ead3dc4c5e8b7a1cc60d69bd448b61cac7b90f3b4793b0d617b3951cad8f11))))
(br 152
(br 76
(k 6 9 0xc797a2ea727c5e9ec45863cbe4221c6b23d7aa51ee638978b8c725dfe237171eb2f0aa1a57b3b43821cf71e9ec7baeccb14643c6d3eb3)
(br 81
(k 6 9 0x23cc721a31d7b391115790d3fc3291b1b4f90d3fd863fcc75e98422e43b2d3e31d1b498fd22f395ea5c3688d10e8bacd3e6184797d7a85)
(k 7 10 0xbd2524397a9f15e5390e10eb35e8874fa141ec875e86b254715284921d3ecb0955d8855389541487578438f2829c54af315e59a267b93723cc74386b1ee45a9c30cd643abc4faccda1ec23cbe9f0892f95e599ac224f60f6b33998e24f2f30d3b47a1d7b110d2578ff3cd961b4454141b54f2f485262bc1cd4e7ba958625279c6c82c7c479ff2d12b46e22874f89719687226af10e9f25e7facd7afd)))
(br 89
(k 7 11 0xfebb2643995a3dd4a254f7479030b0bde06996391115abd0ae86abe2e7b0c765863b2cd65189715a575e88f25d32ff143616227a87b46d7a4e59646c3f511a5a3626596658b8fd23a8bb2d1b7f91117afd222978c74592f31cf6992663fb2e768701ecbcfd2a69791f113d8f73f44792f45c83115d8a321c12ea34c97a2f4f543cbd530a35797a88c5e364dc9725b1722e05fa9c7d2ea322e7fa1d969f)
(br 82
(br 173
(k 7 12 0x2be7afd1471107b51ab45da761ee3e46c53bce060da6b28e223ccfd28c6b49996710ad32d2e0593dab55e30dee3cc478f6fd32d2a1866501eaf51e57a24d73713e7f8fd0a73991f116192f4ec25d47618f861c449382c8412e93cbd264f8a71aca379bd42f5324f5fa15c93a3c5e9ce2287)
(br 187
(k 7 11 0x4ad4b12b17abbb0a64518e210e594cc6c21d3240cf527a7ad44e226e439cc3d4d6bbb0bcc44a561ec9b9ac8728ec225cbb2be7afd06d0974c8c73d964449eabd3591b0f69ba374b25d0e0c7959ea31d132725d471110d618af22c2bcf6c72820aa2b8b22f9ee6ebd3c92731c9751ab424c7b4b98e47c4f87b4baed2a13e9724d463d457cdcd61ea7b7b8f324c95bdd0ecb)
(k 6 11 0x46c7abcc3d6e290b2c8d8ff4bd962ed3779d841ed2f9097a12e6b21cb29908747c65b09294dd3b7a890d0d3724ea32869ba1d131118618e25ebd32d2e30d5f373d47f987213c85ec9c3da5d46ad)))
(k 7 10 0x25e7b32c3f511439113ccf6af087579469308f439e647d27518a316c1e6767b11e3ba2d5ac30cb28e52798cb4450e2831b32c8d91e23d0f115ea7c568a3265fe4385dcbc56a76cb10e51c6d2644451c6ccb4f85eab45ebfc8706b97a3646d5e5690d31c5ec6d469304aaf6365d99651a7eb697)))))
(br 94
(br 86
(br 103
(k 6 9 0x5290b6151d0447d4a794644f519b39190b7134ad1e1163e45d1f1ef2f59c144ae0a7b94647c63cac899ee2250482cac4ce0b197985b26c2f9459d9ee5ef5)
(k 7 12 0x10ac30f6af20a9321e20b5308b412f83da558e2151eab1419a9194286f2ac7b4a88c9160a2833b282f302f0eca349cbdea45c9da6f111464a9eb1b047d067a8da324362ef30573ca6a4286f1ed2a47d1982cbed29701ee861ee5f057a9054368a10d47e6e799e90d25f5d08f97cf6322ac9bb0c21a575598679126a3a0a943dd1e6b89ca8a4eec3058b88cc15fe1ec7b95d56b3))
(br 122
(br 121
(k 6 9 0x23c93cc467cbc6b12e67a8c2972b1419e93f273c92797b2c88879414a5a36af20aab98849e82794152f4bb5c27caf2ae724f53946493a33414b94a119ae9766295)
(k 7 11 0x8990f3b13e529672f09b20a8ca62b397a642ce721f59e20a6112a498fa9797a8c4bd664f9464ec98898c14f7a9aac2ed6698a7ccf478cf12f3594682cc4a988f97b5c89a3635cf78f9410d739c165eb33dc4495a3635cf749c8d9674a92751a7ea62ac950b39ca1c5588f52bde7624c43acc46d2e12697408973993963d6c358fe4e52749cc65ecb))
(br 74
(k 7 12 0x3fcd7435e62324965a7c79abc879e67e93d65aac5063627d9627c8d915e61e642d0445e3627e5e45de769868831fa79abe329703dd867a4b6327ea947f84ed0f42d0447ad63646c4fc5d964bc42d04b5868cb13b65a3685133659473914627ea6fd8cacc5193b65937799670f3b3a5f19196b51e7059c8cb1665da3679cec5f4296d1768f16a8ca0b5125e89a3e5f26aaecedfb31)
(br 68
(k 7 12 0x14116a8f11e23cd6f305aa3eb71122633d1e41482a3de67ec644286b79c344286b5a89da3e0b3111b2ad0a1d4b5282853cc2ae0a236ab428af10aab5ac44979e70dad8578f33f5570508730cab47ad44fa1662d71394383199e6b428679564f92d10fa0a14a5414f640c8747cf622277317eacc2ad0e214a52d65e10f4b14b2f26af78c8b30f721c8ab511143a944b8a5438a53ca7e7acb)
(k 6 8 0x12e52a3c4bd36f316a4292e10e8552b2c429663ccd733c7f8999793521636b38c9114d497a2632cb323d46852764e51159c16627d)))))
(br 103
(k 6 9 0xf30bb32a36176657eacc7990a5982ba9d1e8914bb08b324e97a562732f9da3e222049da568f79bd47b8a72ac932c88da4c2fa36ab8f8990c6ab0f5215562d90344576814791f0cf1322297bdd66ad)
(br 89
(k 6 8 0xcb15e9915a4abfc4299615c97bd532871114d9115d88722e958da7c569ea15b11a586b4448dbd6722643fab60621c43a34328fe3aa7d1d428870fe43c7596ab)
(k 7 11 0x26c950ab4d92afd22215cfd445568f156cb1fa4299656857cf4659fb310d78286f4a9ee1ae7bbf6635315a414f74288523e62575584d95e88bcc498634588f55ab586891219e89ebf43591ef38c847bcdea2143d5032165ef3868f710d8ea5e6b10d8ea1d96a5)))))
(br 98
(br 152
(br 79
(k 7 13 0x5e9ec16d7acf0de398ce1ccb6b320a1425e420e3490a320af6fa4a4ff46c7f1fe8da8c8da5cbbb383d5aeab459545e88b558ab2fc2f6d23fe0b2f3d873196874b8bd2ad9e17eff1cc65a1d666111b7f90e398871cd9eb50e60c2bb2d51e1353bad636cd)
(br 121
(k 5 7 0xc71fe63af463a9c4686ba54f6ab0739791722c93b1e9232c7b14e4798e694a85fcdd7aa5)
(k 7 12 0x24251a5ca986397b7d4165ea50bd8d8c752e5ecf0cf53863a54cf5a93b2372f2371759ce4638cd21d178d90529cb51eeb3a988b9fea518e4597acf22221e36b33488dacccf4688b16a31d1b59ce44154a25cc75396b2b978b311f7f98e8da8cf68305ec443d4fe90c6c499fefd26e90cbd4a45c8da5e5f92eff59aec3fd6a22c8d5592f4b81c52a1dccb90aacf6d7)))
(br 136
(br 103
(k 6 10 0x28e5628de65253d2933b167378e944a3a769b84392f399843f66e85a484593e5e954859e9943087a31c5fcde935526e639564ad1329687226739089f5ecb431d0e44d2f3988e8414f9ce42b5)
(br 89
(k 6 7 0x18e7b30a9446cab429f46393b18f475592f0bb97aa6f74f9cc8b85acdcc79792f8d8850ceb543c43d5530b1e7687)
(k 7 12 0xd72269f42aac1ae9f55a8c24c6baac49cbe42b50ab9b856cdc3990f49978ab15a7321e7627c2caac3d93e5252155b5c2b489a76ab908ad2acbd7e9cc87ada5c2c8ab31c5fcde924749097aa58bb2fe6e484bda1cb55517b3d08f25c872fe6e1ec359471d55897a5693ddd8f492a85fa1d1b23c7992f43b1c27859a99213d832a5b218eaacc2a5)))
(br 144
(br 103
(k 5 7 0x13307b3bd2c3da3b3b2769592b1173b4792b948f523b3b4ae6f2f077399033349dcde3a336571b)
(k 7 10 0xa308b6b865b1ce6ab2364689397ad489a3646dfe2ecad9d91f15acb15a8fd845d95b499791b1973b0ee8e93d8dbfc46dea658ad49ca349cbeb697236196611e48b8cb7faec7ed1cf646ca189eda6369325a3fd3bb4b2e3a4dd1b0c2b48ad19649aedff490972ecc25188b1ecf514693bb87314465986d36197a9431d564f85da3b3b7e8ff4ee362b43e89f1ed3b39c0c8dbd65e2ec21e771d09743a7d96b3))
(k 7 12 0x13721c93a3621e3b6908ba367b4be6e4bccb438878ea942c8879a97a4e52f0e66696d3721e92cf0875562e25f695563a1ccaa92f65a76878dacc25cb20e63099a5d997614a839aac6b99aa30ab4aad463946a50cd5185546d8e97146308f223a32e5f494bd46b62d43fe6663a1e518c743ca3bb91f13b45d9628e5f2d308979cc875ad856619a8d1e4668f25ad245a9659e71))))
(br 102
(br 152
(k 7 12 0x12a7aa8c2553e6b8b63cdeaaf12a4daec65ad44f97632d5e19e4fcbd6a2fc4faec3d93eaf25e4fad503370f38a85ea1e0a1ec9f15e8d4a92f026caf2757bcdeb290cf4f81337ad4e4ef35788c8f37a9eccf5d89327ccf1124f99e49cbd6a8f232518f519f194f8d712a7aa2e9f0ae235122352a4cc4d95c937abcd5e2544fbd47ac84fd5d8932ec35d1317139499766bcbccf27d6b1b)
(k 7 11 0x2948f91ea491b08f659af2f40ad45786bc6c8d5ac845a91a4f8bd2ecf62ed1d2423c9ed4a9515e196a509332d4abb236478bb23e479aecb7f99eb5388b532d2f19633cbb97a3c9d8bf1aebb97996ff0a533d7627d2f33d6b1b90c6433d6a2fc4f91579abc9791267ad5021e6af176970bf79b3e42f5))
(br 90
(br 152
(br 79
(k 5 7 0x2fc8da229b25446d114d9fc55a363892f46dea26cf51cd76b317ecf)
(br 151
(k 6 11 0x1365fd2c43926276c75f9666785f8b2ced368933c67acccf3907ba6ccf21d1e45c878d8cf1124aa4d8f2b19e5992abb11e26cae1ea572ed6623e2965723d96ff0f765a1d12d7)
(k 7 11 0x33c9d99ec72425d88f32d436baac4e48335d0e90c6c2cc8ba6c599ea45d12d79e8599963fc6591eab6ba2455bd60a35def530894189cb1d1b4984ac6e2e46cbf678cb16651b5cbb14624cbb4ad4dfe690b38d8d75599e2ed2a0b24ace48b99e55cac2bc46dea7755b5d128d)))
(br 103
(k 6 8 0x2229cacc1772f28e5dc844bd1b349c567192224bd1159bd42ce4225e8115613e414784f59c84e6ad)
(br 89
(k 7 11 0x11932c6592f11e43b2e325255a2b4d71ac4faed2b610bf3dd762acd60cb8c95b173fcae1ccd70578c8bd32d124e4d77aa1e5e2bc57ab4572ed3e8108baae8613d208c7569d4579d865c5d2f27c6b93f1b13eaba58f50ab639eead8183d4e69f0cb9ea32ff5dc849c91b6b8ab468d7978731022d8e69f05739aad5a46d3b4bdeb11)
(br 68
(k 7 12 0x50c55c7c8f35c455e66b9b4a1a3e6ba544397e20aafa98a1a1c23d96d797a04558d76590f35e3611e6bd6de61fe8d94335de669bb8ff286ab0d618e57c0d1ef34688fc6cff23e81a4ec70cb7995a8f0c73495b659ead797c842bc57a3c55b5e92237173cc55a36d70e65789b8f91e2bcd62adaf530d7adcbc479ae8d9e893236f32a64692154c8d6baadeb11)
(k 6 9 0x47a3e9f196f338c64ad1e613643a3e5e4bd020f3a4c9d2b4be22f511e1fe55c7cbf10e47b2ce223c932acf308f79cbdeaa5)))))
(br 152
(k 7 13 0x27c3725caf0955dbf4c71fc329eaa30af8292a146657a9843e92a2ecd73cc3da369f7a9e4599151b47fa36853e8612ec30a7c7b4ad4445d6610e63cbca39589523cb345c59b3d764bdae17626ce72f0953d4ca1af2f82ca4146b33283ccbdea1e52b1b0f28f4f893a3cc712f52cdc519274bd1e9b92f28c798dbd5e6331e60977a90e25e8763cac25deaf307f4aaed4a2327aa0b392667eaed673b)
(br 136
(k 6 9 0x2cca5167052929ea5e3ca2a294974bc9f0f65b2ce0aad09dca51b1e7533d8791fca397849c36cdcca478798dd9c59c3d3ef5)
(k 7 12 0x87ad2b35243c8cf2cc9ea6a7b32a0aad11733c82d4c65a94414f7a9ace321e505568cf3cdea5242ce92ad14a2949bb39ae1ac572ed67190b34a8959e65da94419ae5dace32569050db197ad865e0bb3ccd7b09133d04566f493cab4479ae8787d2d879a966e15ccf0d797aed67190f38c88fc1435cdb19b0bd4f681))))))))
(br 80
(br 140
(br 102
(br 126
(br 106
(k 7 10 0xa527689cfcb314a598bf30e5667186832269991595a7c618348fb4d4194d0fa994fc847f90e10e675f887a1d6620d86196bf2bc54cca30acd3e950b330cc209da1e562524cd5d3f6d9887b10eb3aa8891ec5f93b5789d95ca761a944cd2f4face9259)
(br 127
(k 7 13 0x254bf2d497895214f64baec2b91d07b3f87b32caed75993b4755e5f8a0ced2f08ba590a4bcb2570d7a593717f2f0cf3b2c9ed76a506b92f3b5da4c21c5da665e32c5f9774b9b8455774b94a7c2ee9a52e52c308335cbb27608365d466e57a99374f9861af1b083a5aee5ebd)
(br 97
(k 5 7 0x1a4918bb9da4c2f54a91a76670ee246bd33d4c2d895a68852545ec550f29)
(br 79
(k 7 11 0x51d1722b2b17b2329a525518b9514c57a6506752a2a1666725ebf45e969191507965a945fa14ae48c3392365c54cb292569184ccaea64bd230b6658594dd4d7a4bc98d4d768f29aa7a6223e49ad44caec33926bd97a471b)
(k 7 10 0xce65a5e8ea944dd0a5f847a54855d8bb2bcbf23a2fcaf1aeb394c5d4a17eaa8675d8bb3edaf2f1ae48e53175e9ec8e97e5a91d23b174bc2ba3a1655e43c32b5c164cb1d59ced4a0d233cec94c5c94a372f5ea1c65852ced1e4ee3626f0f5f82bcdc9735c455372f45d7615c8b97745c32b5e767b136419225d925454996bcbd7a93)))))
(br 106
(k 7 12 0x30c8d8af93a429f15e5196a15e61d2e2a15f4b1673b90a368e80f661a6d2c2ccfe5ac545ac9c264cb918578fe7ba5c8490966264875ac6d3eff19e28d0e25acf21d6a6185930c4998619d0e19c4591e5967ad65619f570a533c9a33cb21652abf14a21d9eb51173d92f43acd278ebec2242544fec2597d9ed7e3ed660f6bf498af2cd3e2fc9aace2e1ec49d474784ecb2895393f4ed4743bed870f)
(br 101
(br 127
(k 7 11 0x23cdad72bcbf08f6b83695e2a2548524f153daec9a8d78a88aaed7e2246d5aa4c5d8d746cb4c9cda17623cae499b41072d2b9656a23c874889115ebb1662967b5db5e42a51ae0fe479266711e3f95c96b5ea61262b89343a0c3faec43926d797af4a6a425364e1b4253375d97a7f8a86d1fc48c9d21918911b4b310eaf2ee369f)
(k 5 8 0x5d8d75ecbc11e23daebd3d825abd47cbd1b4384eb5c7ba4e585ae8baed26fb))
(br 141
(k 6 11 0xbd0f69311e4ca7c2ed262d50e2ed3221cbb35d7a23cb5132bb67bec2f4b34880b7579aa6443a9a42932b52cc15d32bd4f84ca7cb32f5ae33c369ec9727cb51ae4b93f211324fa144fa3d76ff)
(br 146
(k 7 11 0x176cf30c2ed1e9f05da3d3e29a2f6a6a3a3d870f12e4bd3626d3e13e9b5f9174bccf5d92b19e27e469b0a3c4d9ebb47bdc10e35d3b49af4a39227b9135db3c87867d5d47b0b0d1efb04caee5e1af2f7d847af67630c9f2ed0a27c8f2ccaf16933d32bb2c844bee4e132bb17630c4faed1e598a84caec5dbec0b2bb4ccee42ff)
(k 6 8 0x1865ebec5ebfc0fe9b09f4dad447aedee254bb0cfb0ad5f627cbd121ada3abf14a5aa4e12e3fd2e2a14ab54d51590aedfe99))))))
(br 90
(br 106
(br 82
(k 7 13 0x3cc2774d4b5f67fd2c27e96790f27f92d21f3379afc2271512f8e831a1de61c4794fc9df621c717ed248989da2e799cc7f9e63ee92855f8f25913e24e9dbecff3cd0e21c21dfa96a4efb3fc545fa8aa4ef3978875a44f90e7989896bec8abcd7e8124e52cbfa88bf21d0f3ce2b0d10f9d93b7989f4344fbfc9d9fef3a594d33cff3ce2a3ce4f21)
(br 103
(k 5 7 0xa3c5527083a3893a2de72123a7fa1c21c8b20e5a087a3bee2a4364ec3)
(k 7 12 0xa3a1d132621a559a39e64c55921e799a50ec30f3579270f39094649d7eff4988ec9c57c548997f314f8854558627c4fa15270fb87a5e7f92779c550e5f12628c49afdfe0817ed1cff43cf34391508f1dceb2717f0f17ef3020c67a3c55277d92779a1e8761a2451a96658af1fc5f95dfe236af11342a6d3e13f312aaa3a1f1312d22721a3bfc7da1e7ec750eb3)))
(br 141
(br 79
(k 7 12 0x132264cf2f33c7a9ae0daffa586749c24e4eff0a724e4ef535e5e29ccf8997418cbe3d64644cff35c579fe6bd65313d62a1c4bd53449ccef329a855299e790cf938993cd5e1dc348f32fc9dfe2f4993cc1a4da598932ecbf4d7aa5416d9e49c97a6e99bd4ce33cff1fe7a94a67bce5a87)
(k 7 11 0xbb35c5d8bb23daebd1766b867176d7978792ba647a87aa8d123d426c9193a3cd75e8a74845d86b12c6353cbd4af30d29792f43c444aed75992f19689222879116bacd7a4ec6b9211aefd9d9ff4109b5e90235d672f52a1c19e5e4383ccda43cbc9193853a4f2f17a875285dcec2bbcc8aa4f2f7a85d8f59399c771e6877fa4c25f134892b2ecf3528a352c4991ebb1472721dfecf))
(br 121
(br 138
(k 6 8 0x12f099d86b3472a7270a321d2fb0b5c11f41998a0ccc53cbe1af50674b68e0877ad06461365299c8735e5e52c24d965dcbc2ed064eff)
(k 7 10 0x4d49390bfc2664296bd4568854465ac31ea3fe4e2fd7a1ff214b4a99ff2761d347f89bc745ea42a5bfdfa0cb4ed26ff93c8c49d1e538ff1374fbf43fdfb2f1fe86c84f23fd0d20486902436b31d1373fe5a1fdae4dd0daca7d0e2b70f0fb9686b2ee1e814342ee4221c932ee5aff5fa947d94b2edfe1ea4dd3b61c34519375dbfe4208143cdc4ec61d2d1624c8f5dbfe4ecf))
(br 126
(br 127
(k 6 9 0x4553f2429b242cb1472f537131214bce642cec59a4245c4854a6789aec3a8ae5d8d7618572ed7a4c54d13665af5120571668e165ae9b17ecb2265faed4b4b)
(k 7 11 0x21c8ea4c4752635cbf21ca36186747452cec8ea769314a4c51391a7c4c4b3a433b48cbe4854ac347d84598af5289b2952648c9797e7bcc4d74f825e7ba04339aebd9897c978ce47a9587530bf4745dcbd4a4bc34cec9da5ed708152c750e4c452c75260bf97a47311159592fa5b5d3f37))
(br 101
(k 7 10 0x11513797a1d17126047a24a597b5d1d43bec49cf72444757ea54984be4e9114b1d43c348e9122fc5fcbd7a10f2f49897a1c49afd4a0bb5f95c5994b1d112598931028752cbe5a14b4b14a498aebf0d2a0a1c2b9ae20cd743cbe2a2ec5715a9315a15d766ba6642ff)
(br 136
(k 6 11 0xbd33c4bcda4095d5e93f534dc429369d8c327e970d1f62fe770f13a44d2f47cb44f9ea6b98625ecf18643a4ea34e92f54c4dc8c918bb89a4ecf4791d4b66e1874b49e1af7)
(k 7 12 0x19e8f4552715a26c6793e43936f54cbdc5742ed329d9866bc846bcb51e1aef7a9bec49e3a3d47aa7ccf0cf7b97ec356c342f4ce439ae27c935686bbec4494b4b1ae5994abb28e6b82ba6c26caebf27c4f89b2bb5e961a4b30bf2ba944ecaed75dc844d91226cbb52c9c27d1621c554a5a595d361a4a55dc5532ff)))))))
(br 106
(br 126
(k 7 11 0xff47412e9f12ef390abc26d3e1649b2bde64ad234bd3f117524b24aa1421d2a978e8a4a1c2247b0f230a968e9f12d4cd0a4ce97178994748c3d93f4b2969194b25e5e214979bbcdfebf24252a460ce53c8c5f93f439eca5428a39e67b13e53a96964ad3f4bc21d02292bf113a4a1cb21a4578673cce67d29643472623e8d252a9e2ac3)
(br 138
(k 7 12 0xa3c4ca3bfc4854a578a59460a39849d93bce42af0a590946ad7fb2c93a1e10a294f347226cf7d92b4bde628c1967990a7ca599651ab44392e91bcdfebf24e5794642833d5a33e8f2104dc9d5aa37f947075a395aa37d8519ff470a4a8df72779853887a3bec5064e56521a3bce1ec3)
(br 144
(k 7 10 0x79abc5694aff1278694748c87ceccf21af37a8ad14a4d59f470a533e961ad5b4bbcdfebf0a5878750a5a5d3452e8ecf19ef37fb0c6194749d9e878b30cf0d6975fbcca4a9a32cf65992e1a49b67ab5fe9d)
(k 7 10 0x17e998cf518c37995b2743c33d663fccf03f28d9e7543c4499e3fd2ef35f8419e74b21e255e72761859bfc4b8ff3cd0f528ff4a851bfc87bcdeabf05fa271d21e89bd4f63d51229c9f4cd0f52b0d0b2d))))
(br 126
(br 82
(k 7 10 0x9da2644e2a27caba59135d9fc438bb7f8876ba26970bf11f13929b4479764aa444f8575f8abae83f90eab26e7fafc7f9319b84195ce69fa583fcce9f2ac9326e7fafe2a1ff712272b25e7fb5c9ba767fbcd2e79)
(k 7 12 0x879ece68714b2ee5eff07b3c976c313a46c3aa750e0f27512f4bc9417635979e7156b81acbba8a5c4be2a4ae05fe274bb0f24ec8c33c5586690f335cbb4e8899cc4f90f4b10e973c83cbfcc34a8798ab27e8e0bf1a95c9d97a6c2fc69a984d92ef32ee5e1e53eff03597b5c3cb0e2b312967f8518f74b26e26619331b41b4e7232cc97aa85d8a27b27cab45cff30d2a91))
(br 138
(br 60
(k 6 8 0x52bfc658c33d697252266b9ea35c51d4c9f7fc6c3fcfe1fecb3684f94b5dbfd32282f599856bd4ff51cbc4bc55d05ea43d276193149c3f94628e4e2ed2f2f7f9aef3)
(k 7 12 0x732acff0d728ef53fd3626e268f034d1dfea31471b1fecb1ae1fd1b264a37a8d72ec5da64cb28dff2f0977f8f52e8ff5f89787f34bfd46f3087979e63da2628dfe11e3dcbcf36b86bbcd861fe61a6d1b1273fcc33aa8c35dfecb03ba8dfe619aef33491b32c6bbce6230ca9a8e9b12b35e5f1b25ea328e35c9797bcdea9d))
(k 7 11 0x65a367989130e235523665a54879f6899ae3cd1b7f92761c9492889cec2b946ff4be364bc5da4e879ecc388897a5d2743de6f515979a6233d2f89834a8ccb19651a0c4951ebb08a2fcae988bf28cd2f37f8ff3dc7f9ef2525e7d9eecb3cdae21ea34442bbcd860a37fc6c27d2f7fb2c4abcd1114b61a4e8988733d1b19e8f7d92f33de64fccf25ecb28cf37fc95232d))))))
(br 90
(br 76
(k 7 11 0x3d5312629f22619f3b7ba431d1314d94a6b9157acbc7a9ee2fd3135c79a94f540d4c3cdae49cd75554a2ecd79885dc85ea165938bb6b9eb21348d71373122a90bd53e17e2fed2810b37ea2b490bbb088ad849b19e5dbce93218ecdc4be4e8986794a36d56b20db558e84dcacbb474d71369f988874bc978da9f276a589f5dc85eb1b)
(br 68
(br 97
(k 6 11 0x4846a88b1dd5a204ce1e51f3b17e22cce5186b4798c49d15339ae35e26bd11e418ce49c40c855acf10d48898b5c917d93635d4626286a0c86a45aa870a5c9e2a969613d49bc3642f3)
(k 7 12 0x6a996a517e484bf52bcca489dd854b409e6122631ac9b478a094597d25964c48f25e1af2f98b2d7a0928324498a4e3f65749435aa871494352b6a92223c40d06d53cd4a2d32723ea59e7217ab3c6591e6aa1a26c7ba466224467c7c6a90f47a6cf39390f28cad28290bcdea93))
(br 60
(br 164
(k 7 11 0x4ac4fa6cd72469592b988639bb0c439371e72728a8ec8c4097b314f83295a79a0432af5865f0cb23d260754da3d3e17a8f3cd866d17e958fb1dc6acac79afe3a474f3103479aa7726f2b0acd2c854f8ce79afc51502ad61b3c9597ea28673cccb26cbf093bccce3cd96659b881a4e9b20693afe1a27c9b2fc24d0e6793e33cadaaa5)
(br 172
(k 7 10 0x354cf4544993e67986799b417ecb46d4a6792b8aaf45ea3a2564dc6eba23c29687958874dc6e2b3117a67a1e17b2f4ae2a33d37908bd21c79a4c5e9e69f8dbd43688725e93a7c43b2c4de42f35286aa9479a1d9f0d)
(k 7 11 0x659aaa50bfa593624cc327ccf8f865a1cbd33e074510e679e71d0872469f33e2627c9321c439e6a512f2fd0ecf8e82ba7c6d0bb5f936a533e4f0d09f09f86a1d3619cbb10d42a7d7f311379184f9871f09f2f51f237b879cde4217a9f2869bbcc24d3a27d1e2ee1acf9383190ef32f44dde69327e36f5)))
(k 7 11 0x8da4cc3519b44f92621ccf2369bbcdeb2112f47eba30c9fa586b28c27d6667a1e3618679d2e423cc3cd0e3b936718184da94cf93c343cd4a136f72fd3e67879a7ca326c2ecf79d99e79a0c28d9e79a2d862fc658ce9b03bab59ec349886bcc6707726d2b4e92786a8c49d158e9e6cb10624ebf26e3a95b550f49))))
(br 94
(br 126
(k 7 11 0x892647993e6501e53f3132a8a2458b1328a12e896289dc7dee5145152e650f643976c50611e6631597b5ca485f9e662262a49e68a0da308f3318a848ca58ac3091448612449914b4397f2962843cecbf09fcacd72ee76a2cbc97c4e9222627d0e4dd7e611130b28744a44338b6aa68dcbe561cc1ed3e79a6e655f9e662a5)
(br 138
(br 122
(k 7 12 0x35c927b94932f728c28e5e224f6225869d11b4c87b2748d8f60ae871cca5a6e5e7f28e526109f2ae4e9787b2ae464be364bc27cc3bbd665625cab0be3990e61a3c97a1e5a6464be367b2c8accad1b1463daae3e17e5d9ec518f6cf2ac51b0e9625693d4c93aac98c6de679)
(k 6 11 0x1451f4a2a743e9841b47f28cc33112b2fcf21ee6d17e55a4a79a1e7993a940f69f4bc9b224617b891bdd2f3cb5c3688f28c7b515314e88f274224ad2fe4aa4d147d0ab20d5aa51129597e51cc4f2c3))
(br 78
(k 6 8 0x2b298a6c91044c9d220f72d4dc941ec894886790f2f1ed374521e79843c0c67c9c479e72d9283da6cbf1968ac311b49ca39788910e939ee21e1e793d8873dd86f5)
(k 7 13 0x1ee57569270cf93a468f82b8db2747cf6f70f751cf74b7a9273d465a1c58d4781cbd13126559961572740c439ccf640c3d6a72747bdc3dd8a12e39bdd0343e4a2964bbdd0313f2786d651249d0f29689913569134dc0c4d8ad5286bcbc9f30e4af725ea592f1233d93e49a5cbb52e3625cbb52c5da967b7bbd65207b0f6ab147a9a3e4a10e7b32c3dea68f62a265a91))))
(br 106
(br 60
(k 7 13 0x4853f271274f88b93f2156abc4990e679270c64389b67c762a294cf2b4f710e6789b7bc744d94b250cf8ec342947b9d929918aed1d1d67bd64209f25e87a4c7429693137eafc33c2b4f65299f030a52cc9448e1ef510656d268a51c590bf7d8bf2b5ee3dd47498a87b22a52d25fa22a7d1365fa9467ab48ac945292b6792329456906cfa5bd642c3)
(br 68
(k 5 10 0x1645f15e2661ab44b4fd4fa1420c96a8a9f618c34e9137e92430e2a7e984628f718b034b58691)
(br 148
(k 7 12 0x30c2be76524616192b1866198bf41ee21cf77eb0c4aca3a56fd98afcc52ca1a7aa1426c878cf2ca1d7e57824a0c34ab44acad8a99e5961a7426cad578899650d25aa2c858a1dc28cf7569ec908d67ba941ac87819217bb3d8691)
(k 6 9 0xc30c356b3e429d02b642cf61a446189f2a224c752b5f8b319e61ab4619235f966186f72fe2a2bc67b0e42594e808797a15862628ea157e590ee30e561861650f1d14a9f5f925fb49))))
(br 126
(k 7 11 0x22643a052109ba9642612146d11d90de48e93b237134c54a2044bc85ae991212ac9f579316185dc85af2926225e3a57851dbc4fa5cbb1134ae62ab6b8851b49597f3161844924610ab30e5635d13211122431d30d13959ac870fe4b84dcf643964e630afd4b49)
(k 7 11 0x26461055bddae579867a8814357e49112568814357e7ada42bd1210e591b652869290d67b8651cd0e5915a27c43b0d130da2a446b9862fcad529ea35cc32946b92ea589f30d76f5948af35c40eb240e8ac3294a0a8a4ba96f54493251430d1f372065dc6c21d870d0bb3d92f1ed261ed9e47d4b21d3e40d0d61ca52321))))))
(br 98
(br 90
(k 6 9 0x659371f6c746d6616163c859f1d089a7cb0a7a89a1d6611d63903b0c859e9124e9c8bf27c8dacccf40855a2421e36b311d27e6ecf90bd4558ab938f328cc724246aad12d7)
(br 126
(k 7 13 0x2444092497a2c31c972eea6348f612b2b4e6c725c664f5ee4bd0f3b1377b94618f2128c98a6ef72fd4a18ebf43c742b8a58e88fd257d4f8ab17a53b3c9f256878dc4c9e9465d83f1dc8555939568ad28c54ce642aad121772b8f649956bb52890aac3dc879d9ec2b4f618f21205262b57b2f11f5591b5ea7d2ed7)
(br 72
(k 7 11 0x53a5ccf2cc0cab3439ee82a0421ca3aa8b31ea7b82af429497226cf53913598898a533d0ea70879d8b0bde3a89acd024ec7bd4c89acc4387b90f3b9e93b44d66519ec478ee25dae89a7d7b2d07340d4e20a50e46c72ecf622e47526a72b52e1ee938bb6b9eb2f2369b98f1d0c7829ed4a3d427e272d2b59e1eca1a362ecf79b9434f58f1d27a8dc4c21e3694bd56721)
(k 5 7 0x16432a04bd44c18ef755946d70b32acb240bd417eb34097a46cab898ab2f5af2d))))
(br 94
(br 79
(k 6 12 0x7ea2a8dd9d250bf8a96a82843a0afd4551bb3a4a9b10f214b54d89b48c9c274919692d46d6a46dfb1309196898c15fa5ab5c2ce368784ec8c48c9c439225ac6c59c3e7246c3eb2cbf23c4dad62af5)
(br 151
(k 7 11 0xb53f47ecac91166bb0f2498911e4ae3dab48a8bf7e840d6b394549c8ca106b544bf537311225f8b54d95b272325a84da443eaee5a464ad7ec4c244c78284898ea5968a520a25cbb52ab5fa26cbb1365da948dacc4d8c74b51b2633943a256ad724e8d846c494ecf6910b38dad67215a792d62af5)
(br 61
(k 7 12 0x3f54a4b4fd82a2b310d77e922428274919d89d79cb4798f76bbf54a4e49d9e66bbf60b19113295057ea2aad13b7ba1e43e6e28e364e8569e44943e2af517e2245dace0a1ef2d528734ecaf1229c9fa0e2f38aa6e62244bf20a9b07987922ad938f70ad38967056b83ca0a5193d7ba442ecbf288bf2b48f3cc55eb53)
(k 6 13 0x1364155e16a5999656c1487afcf752cec21e93a94b3828a52cdeed711b43d6a8abd41fa96a2b053dcbf52848ab64e25a8ac1662167056bc5c1133122aad262bf57849e0a896b85fc55eaf3))))
(br 122
(br 144
(k 7 13 0xcb26c529126791c33d7e6b47c22d3b6793e43accd713635d965d87bced0e48d3b4988d475e622cbb67845b3d3e8f07723cb34684ad438aa4667a3cb3246d78e93eab29624cab27d3633cbf27de632d15a18ab13e79a6e3e0ad918bb79d9479a3465c749f4782bbcc15e3aab2ec9f6bcdc43c59cece62b4b3a596735c3b92f6ba2421eb68face7235d771b)
(br 64
(k 5 8 0x2fc2bb5c28cd7a989397a2435e36b313ecf0873dd6652d7f15)
(k 7 12 0x116a5224cf05dcc53a4792755bdc249171514a2ad1259c3c438896b8ee4f88759c6c5daba2ee962748f15a6b93eab156479ae89116a533e4e23c6b91ea5224b387893d9c938bf9ba2c7bc3e2b491ae5da961e6cb09f9ba6c6b93e8f11d27d564788fa9d764e48c54d2347556d7246b38796723b3b1e64f52f6b93d8791d3ccbb10ed79dd763626c59924599364bd1e55a6e8b43e2a6d)))
(br 86
(k 7 11 0x4e692aea42892cccf19e2255e102cf48c9c5593e449173dd662cd2f27d9f131214d8f35787bc7c5256190a3e4651d3731c4dbdd664859f1d1365589b2acae23c97a2c486b2ab448484f72ba3aab27d66d7)
(br 68
(k 7 10 0x43cf31592361e235e73d25e575214be7aa512f2fd4a23d372712f3aa571315e1b5362049b9c8cf15d9dafc4be768709363a6d07310f34eeb2566a646cc73493918e8dd765e081a988d55c14a988d55bdc9cabb2f9895d48498ce440a5a186ba206735325a584185eec746eba206732f2ba9ca367ad7)
(br 50
(k 6 11 0x15e6d33c4ecae31e5e2267ba428f31e3aa52fc3cc7ba3e358aca1cae49c7498a7cda9b0830ae9127e622369f8993721cc70c7438ab4dbde3ab31274854a3dc799ac35c749f1ee57368aebdd66d7)
(k 7 9 0x4eea644d3b97a3aa5079c9c97cec799ee63c754acb023e76a52471d23a5d8ab23d3f3136a6ca9a5e5789f9884fa3cab46e264dc4dbdcc726e8d98e878eacc4753f25b3136879a3cc72ad4a27d3746c46caec72ad66d7)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [105, 119] [104] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2) h3 h15
