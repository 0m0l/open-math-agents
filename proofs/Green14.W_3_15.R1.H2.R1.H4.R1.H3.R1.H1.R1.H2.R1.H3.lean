import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H1.R1.H2.R1.H3`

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

def rootR117 : Nat := 0x200c00000000000000000000000000
def rootB117 : Nat := 0x20000000000000000000000049ff100000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val ∈ ([106, 107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val = 217 ∨ x.val ∈ ([104, 122, 119] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 140
(br 124
(br 102
(br 96
(k 7 11 0x46ae413e6f5c8fa4cc7c2ccb7998b73ea74498712dca94d837a742e69e9359c2c4694612937a0d4a45c498deb34e932bb07d519322dc7d4e87154823526a911a9f5cb3c3785b13e8524de221c9333c9f41893146499664fbc467a164fe4648d3e831f95333d233ec4993e6787b08ea7a6757858aba7e468335a0aa7)
(br 92
(br 69
(k 7 11 0x89888aae2e948a791eab27c46838a3d56b799a9caf89f9d93324e5f1525a265964b4559329332cc22dcab25e9332ce20de8d27aa988bb4af9112226fa786f3b4892669397c2c25dda3b8614865a2ac970eaa98883f667611bc9f8999c65efb498a927e06cf)
(br 168
(k 7 11 0x29ced1f451956568659bcab54a3c38841984fa2ac3ec6f2a8c27554a4c3789f24d4e1bcb724df60c29f1f6a364a240c29f1550648ced23e3ba4d569913e3986d13e37a3e7318848d115d9268faaca7338932cc7699e1dd7649aac3793276a7caa8d13e678c9444930cf288e2edb090b2ac931da9f0fb49b3e962a72742d2304115671265272f37846a9c33ca22cce27d24649a663e97)
(br 150
(k 5 9 0x1171664fccc8bc7c37cf45192e4693242c499571f38bb4166ab4290b4c985210a7429db11)
(k 7 12 0xf6a30f6971da2648d5daac4c4614863e25e5e3b93b1333b52f2f598ed19697aae6f54a4c3f5218f8a79f430d062a445da9f093d05f647c42acd4e4c8249c5117684b94e49c54264c32912f8aa1eed0b329c9949859a9d173b52155c7ec66714e2ac932ee6608330a4e521063b95293192155069f0a94989f53aae3e0e249a349094e830ee8fa221dc99aa526ab678a95051111a2ac83234c9c0cc5db3f))))
(br 84
(br 86
(k 4 6 0x2de2a67bec4393e67845b2d26971f61c516c9)
(br 56
(k 7 10 0xfba89169323eed13a29c931569d8a8872ac9329e3e45ca7858439571f4442471fab91e97a4ddac725e9d9171972f998979bca745e3e206889bd1725e8b29e164bc8ba5e87ced1f445dab326a544ed88a0645596b7)
(k 6 11 0x1170b09d8ea4fd5661999f64bccb45a4ccf0b745a9c498de294659bc936390332d6e40d1724c27e3e20e0627d9649b1c14645b3e061ad96b7a0829c8b9499e31e769347c2cd265bb2e6289)))
(br 76
(k 7 13 0x4690a48e3ea725e29e3e931578f849a9cfaed14e2ae3e48e1665ab418c9190b47ccb379273119637906610de368c7510a54393af1449335450b24676cec25cab20d4a436471f08352c0c25cc62af2342d1f4bd8e9314a379268faa245ddacb3883188f98d269723e49aad5abb)
(br 100
(k 6 9 0x2a27123ea091f30a745193e206610c27d4eadc30aa212e71968611c51618445cfe7113744cc28952acc4590b8888923e99a74a242c499171503fa6c9722e1642d1f49d44e2ad)
(br 68
(k 7 11 0x97a2e6f0f6438713c483379dc45cee1bcc61dc6598cc21dc6378a94415173791329d3e1e55123ea8c5c8b8499974126e5399751469843b6768bbc54ab31138188d176999e596185511154cced318ed3b9e4e24a43f90a3c917333b5e24143bd241be632d141308e222a67d060b032064ce5a1dd039ebc53ab713e16efb22ce21f68727c5391647ccfa8a4d2e45c7da2f3316b8bc7c5bcf5e2ad)
(k 5 6 0x22e94aeced0ed5b91759a7499865a662ac879ebed76ad)))))))
(br 96
(br 130
(k 7 11 0x5793a9313640d6657c2c26c9932aec40d5e4eb3c42a9c2bc9dacb1424f455387f0aa9324ea794830d2c9ec9d03678a7a2e53d1616a1126508a2a36161422ed5e1bc8b49a365210b579274b40c6f0de4fa347ea8453a167ab9)
(br 53
(br 125
(k 5 8 0x29c6f29e87a4c93a7ca689394adc2dd8a2dd760fa5ca5b2927a2e69ac549cbc87a264b65ecf)
(br 153
(k 7 11 0x11f21c578932bc57c0cdf2304d9fc8f3294e1bc8f27aafabc2c53913274a747a7c24caf44e52444afafadc23ea54d8832e53e23e8353bcc4b4fd274c5196b20de7120c57b154a2dc4eaccaf3e8b327c24d5e4fa0d732f)
(br 146
(k 5 9 0x8727e073b4bd2312381ca440d0646b3c9194ba7a4210637cf446cde064be5b0b)
(k 7 13 0x47c6784779cdd232763cd0b28b239ba0c087a5e574690f4bd0693948b748d2f5d9213f5271fb2f16e4ed270f628a5a068312681a359e2a25527a86a9446ae43cd239ea5e909f63f410a531532294b724cfa2468590367a0e42154a511a4f926b90af9b8af4193b42c41bcd4a19e85a35728b13624c49bcd4a1bc834e9f43cd0b48d06a79e8711265b966579f44f96622d26b91e685a0e5f4f))))
(br 64
(k 7 12 0x9d1521753653b14146bb328bb274e22bd8a55051c5c8707928e2e4c90e835d887538f3136419e43ba1d8aa518a6794e24cba16e9d29d0e14f1f11a2bd06cf519f43151a33cbb29d0624c3ed9e9f29cba20d46b9)
(br 42
(k 7 11 0x3f4418fb3d1fa093a0a867a3e8a11d420d4ac533c9f210c5579661ed76132af678fd1f74d0fb3d12f999f667975262744690650b3d3f1318a11a4cabd9e265763f450cf450db43cd2f599f52621a2867a932ec4188349936c5529e433c935098a2848fa5e93598a9274995d886a4c4db1441aed4a871421e697a8526265178f84cc8c3c90341a94936287920c8d24d761033ea3481a0c2ea859ea3)
(br 31
(br 185
(k 7 12 0xc524ca7324378fa538a72ed0b27a0c8599e5d8835390b21f294cccf498a74a441ccd3f13052a6cb76289b27d9e13b2666644df6411e62865262a94579f52611a1c526a926441a9576791763ce3e4ed0b998c58b854a848bbc54e8702958b1f33e2e314bb7d8a11f54ea3)
(k 6 11 0x314cf24cfa790a185976146a1678b728c41aed8a3149d22651b3cfa4f4a35cc5c5289326e9b13e833c8c72cc9f4389333c9f89ccc28d8a28d7644d9efb0bb418b349d4244c3ea8de2a7))
(k 7 11 0x33cbb4693a10ea70da46a4c46abd8b4507149976538439b4791bc36a0d8aa511f6396e5188d2955e2dca34e8992828715ef34988322621e7af153889abca3679f44f9264c84c99e4993e831764999e8d89946b9))))))
(br 84
(br 144
(br 118
(k 6 8 0x4e8f2bb11ec70a563c7c9294e1e48f9c6b2ad0af15e2ad0a3c906b224c41c7caf52b1420885d64cf09356adcd2a1)
(br 78
(k 6 8 0x20c6b4cc818a59dc94998f32dccf92cac2845d99e71ac8c533caa1c54b4123e579422b45ba84d2a7)
(k 7 11 0xa7d8caf8ac951718a57a9c24ca76388f5d857b2542204930855594e45d0d7245c9f10f9da4c5cb3d964cd4129cb1a7e4ed1757c94bb3d19e45d8a33cb74ed4e1969333c9988bb2d4ac53c879ae4b714a5cc5420572cf1568b90332d9ec54586798b41067d3d171512679a9d5efd0f29f84ba4d5e8b9322dc5cc5443926c54593d08b49a5d4ead)))
(br 81
(br 168
(k 6 11 0x18b1729c419962ecb7538bb3eca7166cb44a34224a75b84462e8329d7645ccf6592324ca562855c5cfb5cc3433c6299f3711a64b2cb98b9f61a4cb27e9353ab42ad72ed)
(k 7 10 0x1f676c545b99e224ad5d945196fd1faa114d5162e7dbc58a142b7021e275778b15da7916e2dcb9948f125efd62862c3dda0ed78942c56785c9845b9925c9068127665bc4878f32aebe9799ea18aa2c215119e92909398b14cf22f1f1426498a5cbb5fb3f))
(br 137
(br 126
(k 7 11 0x27b270b753cdc445568bccccf067a6e97d062a19e97d0488c5e7a45ccf2aea6a832f7691722f6119f590cf2bc8252d066681081a3ccb282af9988b2764e3ccafadccf19eaf9b8ed14b4111578a82af02e5db579ec465e6b0bbab94e444276beb733e6731)
(br 120
(k 6 8 0x16b498a75bd353328a29e9b1512f1be4a458c725ebb1164eaddf627eb753cf455926568ab25e9314e24eaeaf628891126b2b56eed)
(k 7 13 0xb75399ea1049a865262d3433e0629c85d5c5b99f0338931628934cd0b266b7126cf50a745ac9e0df6b53aae29c6788753cfe233d13a7695a24d031722355aaf4085b9573d2349d3b443c648b930cbeae9321e5699f030d667a9a4695acb13a38833c633cd028d5c95aafa088d2745cbb4ac8469daaf5cd0442c9333d1a21d3a5525e7d9da45ab54315)))
(br 67
(br 83
(k 5 7 0x40a2256aec9d893a28a127e9398b144fd42b71fa2ee3e2dcbb8791f2ec50ade7f59)
(br 146
(k 5 6 0x97ccc2a93b4b22f4519e1e73b97c543b45ba84c52b5e33f)
(k 7 11 0x45ced11f76a2ead12659a8499933769453f6821db2f2671f8a84bea2bb1f6cf45452e2f1f050cbd661512acbd26edb69c44e91747dda3b49d638fd3b447c347da2e1fb173ee5e895d887a2b3b0fd999daa12828b932505db1f62a0c5b9038aa3e3cd8a1153f58a93679034545b98afd43454ccf42eaf3d99850cf4c518ac92de2e2854b3f445d8e678a124d6ef116649d45db37)))
(br 60
(br 151
(k 7 11 0xc52b53720c2cd1a3298a3ed5acb0b78bd3463911246af5698aed29a3ee7a0a5aaa9aac93d2b76bc420dda5b99e20d8afd18a18aa5a0a662dcbb4ec2aca524d8a5dabe4a2b4bb768b724c33d2e5d1b48d2b59715)
(br 158
(k 7 12 0x1db3b48d2624c50a74ed558ed4961623e2ec7117418ad92aec859564986795649a3c498ed5589367d5e6e12655c54f192b1437849a06892b449a866e2b64ab713e23f3b23e9ba7f23498932ed6e314a2aee2e45c99cdd9ecb)
(k 7 11 0x26655dda93126b708f5596e47cde434ed49aec24e7667a2a4edda126bb33e3f6d2d63f50d9988f2de2e142ab16e9376cdc8f9262ac935d94d0ab309030d22efd628c7315da8313a5094d6289daec55ade2a252b722ebb3144993e5796eed78c9462a4615ec5798ad0c31f4f8236528baed6e151999f6456830d3f52622f4d2668bbf59ecb)))
(br 53
(br 151
(k 7 10 0x504628835dbc44f91232d1e3b49f4194d0de45d4a4ccfb49cf463a7688bb4ab510b9768613262a18a67bcdfa33e7606f3f572ed33e2218b3308d2b5e71565a2c2b4c549863a4c9f9d841b1e3e9d075999da7e8679c62a3f4a0c559224d23788a0bb4fd10ba7996918b94fc5506af)
(k 6 10 0x17213f3b529fb411fb3112747cde49d1f539da20d038b899aa6b70de8fa670b09f63cec81b3eaf512664cd172268a42d171928bc8c4ed1799c7ea3110cb48d264f93354d235b95340d9ef1))
(k 6 9 0x1251f73d3b426c63a4cb34e85992725127413b55e314b32b33b15acb45c5433ce224caf22e6e2bd72fd)))))))
(br 78
(br 80
(br 91
(k 7 10 0x1a47d9153e9da45cfb25e9fbb6da5f20a1e5da711e2938871e55a82c94262ed4992f8591567c4c438a71bce624c732f8733f52126667bc66245c1cd4e871257885d53e2acf348fa81038d2e2e5966e20aa714193a2e7faf885c147fa78829be5e29c53bc61eb3)
(k 7 10 0x22a8708b8aa8c798811bd0642c813d946af10e518fd4851542d3345aac92902458309ec185066f0f2815794919f250cf518ac9846943a2d561eccf1564385d67d642e87343a054ec52cc5994e20d0229c7987985accde47c3ca272f498378999852679559152823246f42837cbd1f8aaad0ec7))
(br 100
(k 7 10 0xed34ab49691f106afa8917116ad16e1ad5e7d909448f8e681881a7c8fa069b28ea228e2a22e6b3b4359f55e40c8aab48ba0a2a67da147da4d0ec50d6439f56e8111f4394640d6e1fa8989f998fd8fa1c27cd6af10e2bcd6b73e88fa1c428ee8fa8c28e06b71462dd1735abd8a61)
(br 64
(k 7 12 0x11f85a2e24c6f97897a9f157986b1067d5795ac712fa78e64be463d90545c4f62e40e0a6f33c2aa1d121e55abb29a4ce2e67a0a40d121e55a414873eadc978833c87b3590f42c41c5c999f692a2641cbd0e21c3c9e34920a3ec7d67a4c3cc0d6e0f66b05d79a0c40cf34d906535050f717359bc359f55e1e55a0d643a1420d0f1f06b4164689878c5ccf4188379abd4ec5)
(br 68
(k 7 11 0x15106b1e58e5996e7d082ade07450c72ecb796aa3310fd4b51544c529e58e1bc379e5761e4854b44b5453ca0b035b9c43b63e3c93b47c42a0d136286f5985992c4bcd61dd0e829bca55d9052ac28e632d0a3468f282c0d6e61041a26ab6281dd57232626f295761ac96a9496cc56ef1)
(k 6 10 0x15abb15ab722aa68a5928a6c5cfb14b253bb140ab126b3294f2711daad639232cc791e238ab57648c51505a89848fa069192652c858a99)))))
(br 120
(br 98
(br 80
(k 6 10 0x7929c469fa11545bccab1f62962e875689fc4d4ec70ed2b4f224eed2b516a319e20489a467f33e4a534fd8b879c4ca3538b1a0c87a8d230fe53c4ddaaf)
(k 7 11 0x12689aac4dd2eaf14592841d3dfa24caf2cb2376a9429af321cab3e8ed4954aad03cd97135384f64a769e453c4d5e08b20e2e439e6fd1498b90eed52843a945362e22de643b1caf56a042ed4a10e8344d564dd1332d5a14afd07d9e95afb0f243ec645bb54689))
(br 86
(k 7 9 0xf2ed0fb22e2a27b31538794c427c9957955dacb052a1c811f691a262a1ad13538811742be2e6b22e872a618e76978734ce2e54455cf6467976b1c7691721d4a2945544891a95134bc6b12f4992f32dda874c8872942ac44c5d4a5312e11eab21caa1dcaf52bb452a64f2bb)
(k 7 11 0x224a73b4498794bd1344857c4d4e2247976b1c768f208f2d3f4127233cbb4e24b4fd44aec3b4af6588fa4ca715e2acf245d0eed638559b44bcde91a34a512665bb44be5a294937ea2421e9fa4ccb7691f40c97a4dfa14b174be5a655da6444c3fc8dda3cd4e2349ea4a5d3b59e0972bddb3b3cd6603e9e5571f22a7f11f55a4c8b89ecfc8b9e6af89a9d8e454a7262ed1dacf0899fdda67abd6ea1)))
(br 126
(br 92
(br 81
(k 6 9 0xc514b554c22aea31f1e6a71562a261648a15384ad12c908564c8442a858a2ad771725e9384310250d2e2e156310abb19863eed)
(k 7 12 0x1333b427e66769ac799218f876a4e5e6799c8f99e5392f76cb424ca733e421274f33e0a13e6b0d69333e5e8b1059799e0812cd1aa70de4bd2141a962e09f333b51755aec1268325e90a5cfa544ed46819e8b27a0499a2e8d2660d6938196b24e2a7d19e5da6489bb4aa20cf322b130a73e933213688b8a790ccc45c90bcd4f3d1424cc50c5e42c51134bd4290c550aaf))
(br 80
(k 7 11 0x3b48f9da53c51c7d1765acc76830a2d4ec522e0ff137694eb723e45cfe53d2f47c4565eab4988fc5d8a45d0522f1353b1c9991f0ff1376885226978fe8f890a144292e79999bc4847999a2c42bb58a20a6f0ba51bcd4eaf)
(k 7 13 0x2abb476adc76abc519310a38fd44988c25f0c28308b98c4d56c50cb3c8ab3083b4f2ab6395122e97956615d8710a330a24224c238c5430b15924ec2ed068714e4f5760aa2429ec7d2f3395ebb41c5c5398af340a9414197a4c49c7c2771f45e422be5eed638970933b51f6389347d4647c8fa4e42ab6287125e89a0a6f19e97a5c0c293978ed29481a062e8312d938af8b9218faad7699)))
(br 138
(br 80
(k 7 11 0x2bc8915e968af469f62bcfa7f1f642cf321cab45b146389f1c48d315169687b42cf357a9c5bbb4828872ac932a84fcf4ed1dab33152e16e5ca8e5a25e43a5c62c151627c3f85d6795418a67cbcba97282538b73e8a2a7b4f46c155e611f67693e45849974ad5987d916ad6296e13eed2dc42e7a14a8b56b14458fa76b3d5e79)
(br 92
(k 7 10 0x16322c58cc341076cbcc3511165387d30c14428da1e64f13e6b116933e95b2114a5594e33cab4bd5112f2136aec206262c74f2b64222697d35410a722e7a25c933ec850a3b424d0da0a143ce422434f5060a7d30abc40caf215024346d141b1aa2126ab579f42be82a8bb4c2a3)
(k 7 10 0x1264151345a9c3e8c282879c94f21e46189abc185460c6639168998556890f24dc89b14cb31cc22ec9f18a5d96e6312f5d8795ba1cf340a94176711f6768c527643aed4a813cab412e51984b70e230abd1a1465589eb155e615295ac9)))
(br 144
(br 60
(k 6 7 0x67976628af2edda990b7858b76793d62833d96af2dddaa116e67925265762958a2bcb731cbb32ddaad)
(k 7 10 0x16e5dbb42668bb1592ad0ed23e67ab52e0e2972ad769909927a06518995d82be16a715ebb15acf3152eb9172859170ab5c9f58a132509175cc7c16ea153897c5d730b968628c748c3cd8ea52dd4ea108ba8d8a1468b499762bc4996e8b1e64ba054eb99e8639763e8a6aad8a99045a9d8a29d6e4dca6c4c8bb2c1ed8aa757a85da85))
(k 6 10 0x17651a64859dac909ec44d651ae421e1628d4e28ddaa11034458e52d2f185171f69990645d97115d824ced6392f5d9c53242cbb4455a3b485852c2cfe49b1cb71113b55e5bb3d4279)))))))))
(br 84
(br 118
(br 80
(br 102
(k 6 13 0xab23c8324ce233cee3f89339cfc4fd265a9e483a742e8f24ea5c27f3b42d0e4f8872349d5599f1b)
(br 92
(k 6 10 0x46c52dfa27cab296933ec5b95649bf67e22c9722a4bdfa93959e48a853c5dfa3f515798ab33cf38dc4c5596e10259975fa175e6a3)
(k 7 13 0x2dc9f24c839f68719e5b85b99e53bc50f1b9f8f19590b9092b07985c842dccf29de29590b90c6c835913b45cf328ea20af545498ac2e4214653bec8b8a39594ef111753bf58a3ec3ecf328d16b567842e927328c39926ad11a4fd0f1b5b9a4578a315e2d6a24f29e2e0a31e5f7510b73c8b74ebf65624ca733c1255990649d2ea3070935184393f4140bf67f1d)))
(br 136
(br 92
(k 6 9 0x22e6f1177d91737cbc2192f379e4a3035d3cde8fa5e51ce49f90b9eb342dc5bcec4989345a372f958aad8c93a668b2be2e52455a275523f3d27aaac6c9ea067efd)
(br 86
(k 6 7 0x10ec725c5b887639e5390c74396e8e89fa1cc72abc4116b70f287ac8972928994e8734885d2443946a744e3ab5)
(k 7 12 0xab1628f29c8313f8988e94b4944c8b23a53a273f2266b14e52c6d6e1269d9e49ca669fa1c1553f46d565f27e156368329d8e8927e0f2bb2dcc714a8ead65e16f1d106a508734a3ab5155624fc5d843aecb727cbc266b7a4a7f137884fd1b63cbd137e93f0832ac63a5ea3250c722c49cfe9246d3fa0bf59a71)))
(br 87
(br 92
(k 6 9 0x10b27aae8a9e444d1a52cf312f44e133f3cd0441a7a10b3cd064f4541761283d065e1ac5d22e79a3e2681)
(k 7 13 0x156538bb41c8441ac4103098992e109409ac29aa0c250313213216485b975131ade2090c2626b721e26cc69192389aecf2ad1027890626c83a589b23c84a16835889fbc62622c8f0fd97a04919e649bc44dac513ab8418ea425213c902932127e93d11e45d4c6f24277429213aaac498fd3a902cf0b141a26f3a0890a4c89a042146d41ac54ec5))
(br 143
(k 7 12 0xc72c4559462c59a504f113d2c5565f10e3c4b15590749cec24e16cd63a248d93f7e9178492121c5597c21d662431b5588ac1d273b638ab6794d5848b957070a790c2d9a7114642c9f216876391508b9c50e51c252164ab42c521858817e8ab0a3958ee28cbe97848b1109a0a4ca0a6e6e2945515651c2428e134141849a5c439624ecf351a0d4ec519a41c55a5e51c26821177ecf459cbc7ea1287a8d02b9)
(br 73
(br 171
(br 120
(k 5 7 0x3caec97b1c4fd095b9074258e8927e5bab44acf21628996c799f887cd612c5)
(k 7 11 0x3c8d666a2689109468a364ab421a6b3c915334751e682b91564b9fa4be1227efb10f9ac2d9a4349fbf416697978c989c244fdf6cda092b4fc64a16879f72f27e85b36a2710c54394631ccf0d689ae51a44c42cee47ae4f221d1323a44e12ad31592810f24fd0b0ab4e8f31513f83a1a2772b4fdf751388cd4489b8be53d458a19255d4c890a787855d4d3f2fb1612b1))
(br 164
(k 7 13 0x2acc927e4fdfa4be124ad3744ccd8a844e0f1513f668d60f2c73352efd2964fe2697c26824fc8aa56794bc9fa5ecda890d14f0b1e63592efd909c4979722e43f67ec531d06026c265ec731451ae52e1fa7da1cad315928102de9f1585893c560e3349d54453cfdf6224b59e697b1612b10c5938819fa5e18b3f7d8f333d3f4be124cd270f33f08f9dc560ef1)
(br 157
(k 7 12 0x838f187cd420471a8c345c8fb5187166cfc2a2718386297266bec66902fd9fa4203c946b91e94b2ad452186d043ed07589e243cad9087922c52cf331cb1389735186c5411e7117cb97e8712b49fc941e51e2f92eb97d8f187cac3f4fb6788b87a7ea7)
(k 6 9 0xa7044e832f848f127297c261f35137a085323ca34090958c3456856bcc89c26821550953c8443d6e4264621f0967909545212c5e63f4506265cc265f2b))))
(br 66
(k 7 10 0xc72dc5598e2ad6f210a54256e0a2a316f494f5e21573b06b524c628c731ae2e9dadd62890b19a9410a79fd34439633526887212b1868b121c5d90f23d564d2430d9d85b9ac3b9f6872c423d761558e1ad6e4d09f9dcfb439622dcf390c36927108f5d8649e3494d887a1cc9518f12c5414185513f8488f9dd049f91e9ba2757558831bd4ec5)
(br 157
(k 7 12 0x2cc449e2a322a9f897908ab20e9fa1ca5788b328d03490aa146fb48421c811e54af162c944492f43d8a8310620cb3978ab2dc55166a5908c727e87acccf106bb43883216b3669c42aca51d4669c6a2a0897acca340ae42ec78a8d8a0d643947514855a116438874bacce24fc669468b0cf5a91e468cf4bd4572484b111ef321d062cc8321c51a0441ac442cf341c854e69)
(k 7 11 0x33cf2fd12f3ac2412f2f849134ad238aa7e24f1519efd24689a5f09a092b27e872122b49727cbc978cf7db36a27121612fb2b1612208bb27e49e82ab25ce32119241d09176fb9786397709919091473f1464f2132b8b88f2434f2121064bc249f2f858c9798f318afb4259e812469791715b2f5b88b92b79bf443c258a27e95c5d231174089fc4d0f2f5d89187197bec9589797c259ef1))))))))
(br 126
(br 139
(br 64
(k 7 13 0x2430324e97a6f132429ba8c2355e44c796785095e65d144796e2bed7490b9a48cb2152d4e2241cd6ea14e84d99653a845399657a0ca495e65b258b3314243899d24274c5b1d365e0659799765536422e460a2441a9aa29d4a151c7c88882194d21944598a32b2c62a0d4a15ebb33d7221c4fe261429d3069652e664ce76b715e438c151dad4f3d)
(k 7 12 0x33488a8c19244ca15bd06668fa7a9d222484cd3788b48446b352913a459833d5ba9c44c26caf64c84de1bc99abd1f55b14658b7398c14467a1cc658e68d16e88a3e262dca7c44c166860d353751b3c4863e2ecb929257cbccd998cf3148b18e6598a9d0c541abd4a13a67b2caf48499a52f15b85188f6595ec5648b9276cf27a67a2c9eabe226b))
(br 121
(k 7 11 0x25e4fb04cb29c43a5ec513e3a94240c50cad264394f5192b3149397ca44cd41a4941908cb12b40d1620e36a3a78b54865f15099ae64249e06cf21a30498b14b521a20656a75185acae5e126b929e431f)
(br 151
(k 7 12 0x11b5aa1295c7c2ddf62b8d68a850ade6613ec12ccc78fa740e235d247dcfc5ccae524241d6132b8f93322d2b8aa4c4c86b379f61bcfb60890a571f848ab57aec898fb1de924ccfb9d94229295c263e0a5a0a673f212524b999c85562828ac8440cfc898fb5ccad26c50e2425728993b1731124df62bc9326684c7e42cf)
(br 148
(br 102
(k 6 10 0x40c5a93e5ba241835347d03379321969f1bd0345a4c27f1b418a1439264fd1b5ba9c60a3e24d1f1571b9f8c12e606cf)
(k 7 12 0x19e24c5bace770d2770326e8dd4c47ca532e76304cb2e44c8cb7dced2624d1f5599e33c7da4c959ad6e0ae8faaca09f693126b708b9faa650606cf9e9e48183592f3b1265bcfe0e2d4316d667a9e3e47c538891c483276a7accfe368729e9f8a78f846d4f1f43845ae53e1423ed273f16b1f558fb4dc95d3d3f27ea75b9272373f16a45c0d9ea3))
(k 6 9 0x19f3f07125d9f0305a94f3f334a39d89316b0367c7c13f66cec872ee664cc2256a19a83146931065aa1d4f3b8f81c59b3340c5a87121c57e2689998a79ecfd9f11)))))
(br 132
(br 133
(k 7 11 0x183579acbc31d03928c12c66a12f2144d4e40e2a9d14e52457c85039288d2ae6b21e6a2bd4940e2aad20629d152d453ab50e45d499789316e97a2eaf183578985cc7c878af24e9e8fa9e42136cf2dc9322a9d15e819266558d342dce240881304aba3e4f11f5aa9d0e47c9b97f33d124dc8362d5c40d1e9b994aa89347a9d631d)
(br 143
(br 145
(k 7 10 0x106659722b4c34115a5ca04f1067d44a8c76572f2068b8cb86838c74abc34c214e65a045392e86a259eb108bcdd125389fd6464d055a1972b4fd370b12fb263a2a23a9633f075a5c5e9a075a5951102752c67f4d14d57ea2accde1aa3)
(k 7 9 0x4bc0c2ea8eb2296a349b3c33c96234c64991b13a2695a32c869a50ca586324ea32b8ecbc5454d978979464b14d9794663408439d4206a32f23aa6ac443a6e5450d075a5d3502a3b5810751979622c5471d5359317))
(br 138
(k 7 11 0x46d2b1031630d999139ac1c57840cfea3146b1af91313a65ac59e4aca0c34788ad95a1a544534fe5353e67d0606a313a4dc2be827186ac69f231134993a10e319e66b116cf063359e693ab94d3cc45b3d962ec899729327418cf33599e19e79ae49d2b527570977999e1d4f333c9356b2e572f)
(br 153
(br 142
(k 6 10 0x2bd0321c8b88f16f3f3cccf3eeae4fd176597f20c67a7ecb81ac4628ca0e2b14946133cfbab9611518b9aca88fbabac5972f)
(k 7 13 0x89832aaf3597a4c45e26af40c818b19190332e2e4be4a40c5bb2c57a061e6972aea61972f2adf644c65ac59e712261e66f24cd643b166a9d02ceafc4e83038b8578c533e9233eaf2f9291311733e2643d044bc866aad0cf90865a056249a6a0ca53a83212422bd033894915e67d066e1971b9f8658c257acb514c49fd044d91247b3eaeb1918cb2bc23c8365ac62f0d))
(br 103
(k 7 10 0x12f25e90c8c28e4623b4997a4c8ba5e49849cbde623b2f48453ac646af23a28e2e4bde614690ab49d0b19fc7423c979bc3646cb17d21b4116251cfe468bc0c2c49d0a786a9b219192348465a73534ac4ea9b4b8b839949102cb44cee92a7432d365f65)
(k 7 9 0x1170def32ac4864697a4c871e643926ad22e2646f2ac4dd6290a4e470d1564990e32493518cb9788340c64b2c95a5e9358c742de7e9589d2b424d974d1564995e65c765e2bccb11b0315e65937819bc9595e6593781ade2e163170a7a6a3b5f1629095992a1b4f1964354d90943535622b48d51cfca68cb0e3498ecbe46bb))))))
(br 120
(br 125
(k 7 11 0x8ba9c37aec45e265b21c89a5e8a899cbcb19aa7445d234bd764be668aab44ccab4ee2253e4624cab99632d272f48c33ca743c467e16e6544432c8e0627cb72ac62a1c5b99662a766b3d2066594e163034be664ec5bc0ccb948546068bc3c65cbd761970345d9f1d)
(br 129
(k 7 11 0x28c32d3e79889ccd6e9d0a35baec8b9518eac458946cf0a8ac5138e8b733e7a48ccf9285dab5322c49196ebb33d6b5725247e4611d4793f3316b1f7988ecccb529a8eb2c51c959f2b15a2c420d622dd7649ca492996cfa689f2dc4954f3796b23055928b522d96cf9e89316e8baec8b9178993365ac438a4a28cb165b3e3a65)
(br 131
(k 6 11 0x1332c4a9c4c1746f24cb7928b75acf48995a1625dad421e7655cce7b1118a15ab52dd7617649d342ed6e49cf4ca4d62b2f1154cd8e45642274c59abcc267135d9621768d2b49e534cb17)
(k 7 11 0x2d5762ec20e7eb59d8cb29c5d92b65c95264749d1119fa24c55589faa68aa53250bb9fad454e7a88a52a75b865946b51356295324ca350c9495893a9a2224c49cfd538ea9d9e28c51b14b115e88ca4444a151b3e2f0f))))
(br 134
(br 125
(br 67
(k 6 9 0x13ba8c3c9da064ec9f9519ddae1e4fc62cee0f29066ccc932eca716a2d4e253b3e7f1118a445764ec9fc454f17)
(br 56
(k 7 11 0xb70c12de5293093a7e9394899c443053e5b99f030b54793ecb0435b9965653113e87c74da93a88499e4294f28dc8e2ab114e5b89fa3d562a34f1573f498a8a4e2a2232324d0315149c548192611f3f11b2dd164991f5188ccd9ecd)
(k 7 9 0x4fd26a71295b858a4e762c59e8bb2c5d8b12ec6f8b860996b14f8b12469fa2ebb55d8c304cd49813f5158cfe4629cbb11eb114e33572935b8cb31441996bb29e2e32c44936478895389fa3d96b13359e5b)))
(br 121
(k 7 12 0x564932e6a260c2c55926c516aa0c542a28f47d8a67982870a78a8a78f830a0c30c7d8a23e5466eb56784cc7d82a304793e8115e60a4d064e62e1069b83f99f37919275115e8fce53246caf126c119e975391509ba3d975123f1b5aac491865b3c0de935cab31fa0845b3c5c8b94bc7d4f21)
(br 129
(k 7 15 0x4dccb0cd4988f4388eac5210f22a982cd4fa0c4388727ccf3c8c532ccf57a5c19a909632326f0b16266c46be438b1336522248f32d9e29e32ccd8fc8cb7196cfa09bc454c59d9155b815c6f4799b4f8585c9969767a2c19a4bac4bb31676062a5ea2b1484cd91890b2d9e16266d5e169908b5b88710e51add763361619a711163367f41127458879fc459e4e420d3e27cd62c32342e2a4ecb79c9e562b5)
(k 7 12 0xc5a9a66ab16a99adc10665ac59a11141ac488aac5d8bb3154a2d466cce22872dc45932358834385999436a656293a88cd2c62b3b2424c8b14556a2a21beaeb90d24554a5cd245888366c44a4906484611bd72af99c2c2063e9e99a166ab2a283588cb20c4467a7908327a1c296a2b109b32d6255b366717))))
(br 125
(k 7 11 0x8ba8c38ac456a3b2f27e89a5e21d9a4ec9fa1c47aad1d58ccca2ca444c66a0c4fd1e49b2c296928989f65a25621974f4fcab2dc25f75aba828712f4fd0ead5d89fc5d4f3d2369f821e8b3f99892a1ea227697d463a40cab8b553cfe7a28a752c445ce28e843cfe4b514f59acf)
(br 129
(k 7 11 0x24acd0794fe669a88f1bc38a7caf16b3f8e86f2d5179eac444d0e113338e95a43d5f2dc8729e6f2d443c5e7abb13d3369e19b2527a1bd9b4fabc2c92a6622c9f994a127e895a88b142879e93d27eb55681c4794787145ad449a859acf)
(k 6 9 0x14547c21e6a8baed0b2a28fa16ad1135a858ad63e496171d0de20c8b9be660ab63ccc439633f0832ae6717a8855acd0b2768593c5589f17a2cf49a93d4d44d91e5590e4f4cab513647c5d62cd))))))))
(br 134
(br 96
(br 83
(k 7 14 0x48d32af2a691c4493a4c21646223531124090b233988151926fb0f31e6a34081b5053353e43a244fa94b63347d2044391b48e0a89888a520a679e6815786d0aa16282a24db3907d58a0a612164fb352648d174150b09331c9f9d916f342a0c3cd4a33cf34088543881518f307142a7c4295e815891108127cb72c97285a160ab5)
(br 65
(br 73
(k 7 13 0x1844fbed0910a9920a264fb425622659a0859d9e64c9237da12b1414736d0b13347d13e41cf3589866633df6848c72cd33570b1638c74ca121239fa7df67b1665793347e722bcb30fab13083e9723d3f45994a1f55e55818b14152333d762c479acc8fa7d0a27d9b41)
(br 103
(k 6 9 0x90962811dd76a52426696257a6c444af40846a2c48646156768181a8c5a87d95f33b785890e90cce726693d1f70533438a434f13266c7e069f)
(k 7 13 0x9b27a66a7c919098b88179a8c2bcc79189b11f40a8e2e23ea32bde622f6f089429fca599a81ca4a7a0e7d903336468b840985e7331395463a52a1266c7d3eb1079a06a54d91714af357887116f351b144c8a514a4451f5187b57a062e0fa849327b24282962669be46bb037a15662048b4d88122c5aa2e45a955f0b)))
(br 92
(k 6 9 0x2344151699879acc42a2e8279024cdf0b8299a99121459261dc935da9408b4682dcf34b7dca52620a8d1e682ad59e9f22e12729a59e68f96aa3)
(br 155
(k 6 10 0x2bc9316657a6440caf28c9913293829e43e824e827d5787d3154a20479b1c859e65b926b3a58b317667926af828bb33c84a2f1f0fa84a4d468d11f4d9462068f26c26e3ea35899eb5)
(k 7 10 0x2ecb313e893341cd33224b34f926b10cf46867add6a7da8c5d99e4f8bb52852ca5948a5a09e42949f94a0a8d4988f20640ce659a7c16f037da6c7d8de93589c43c99a4f83ccf4cd528bb315460da9b10a9f24c3e92d5299a79588a307d22546cf0714f8895189f4dac56b49)))))
(br 88
(br 102
(k 7 13 0x4c8b74553652515499e449a6624c6f4c93b10f3f33df7512068894a8b837a9c3c8c637a3c97918a78591f25d562530542d26c712616f03a08972ae6624cb742d4e8bacc2d6068b95113f4196b0310a8b96a446670721a364a45ac451702a27d2a261419973b12f5388ccc4d933052c1cd73b0d72341c0c1273f94c14f29f)
(br 90
(br 79
(k 6 10 0x5244295e27284d3487a49f43ca6c2dd3b3ca5a1cc4d0f25b2bea225a81ccd1f33e12711174eede2bc85999074251b8f9094b499a46af25a53e770367a0c49d1fa89333ce5a2668547e12a7)
(k 7 12 0x4399e5ba8c9b21297057a0ccb9c8af11ecba895142444879c24e215f5142506cf4b82bd9f372a2cb04490665d459e47112b75184fc8e5bce4276471c4b73495e1c597510cb47c254e8108706f55a245da3e834c87b2128daacf35388fa0c21e3e37a252e2772d0fb512a221e7691a160cb52d4491a6709799c43ccd63ce668598d1ec7))
(br 66
(k 7 14 0xfb21c9f9d96e2e5573313e559f71722ef31661e58f0b1564b855c6c3cd72972aea7b1c79956af308b92cc9f3cc544090b45d6615f1d65825e167997c49a4e29e227690320df73b6384ba048eb1d8a14637853c2cf34ba0485a2e79956b35c90507951bed6f3912e8280eaaf5c96f4f8589bb1c8f93357ae5e613b63c7c63bcddb2113e5191724699bcd723cd8a45cb35d96f09)
(br 60
(br 138
(k 6 10 0x2169da1c8f26c40a4c1965ba7d237d832c939bc8e1276a8c6794a3ce1207ecf3cd7220c76966b9348a5314b949a5c848b726c83314b9408849dacb0dab91f53eaf)
(k 7 12 0x48d0b07d79d041729731de7330c779bb45c93624c67a6d7621eed47ccf5184d906cf2e52e45d662724cc7aaf1e69191f48d9e974f917266f31764bc8d8e21e8f9e628c51b2caf8bce4798c728e470319e33de691a5cdb091f64c95e276fb518f314f41972cf4b8b942481abc44572974f884a5c49a168baed663cd0b45c4c827e0759196a57dced8f2d))
(k 7 11 0x4b417267a0d3eaf166bb09941956c7062d7e46678c733de696a5c20d1e528835189f2ad5e1c4ad27c52b1cc52e52f1512642cf3579563cc612ac53d4b30a5e662bcab25d4e2ec5d93b5ca5c41972af7692914f4bcec8dc8df62aced14e558a73b506af26676aec348ed29d4a48cf35ca5e422467990367a0cab0a5c5cf348d06af10655b1c679e631cafb1481b3c99a6f1f91a5e126d)))))
(br 92
(br 102
(k 7 12 0x9928c33d2e519115052647ccf42d3277058c7188aac99add4e1bd2653e16126a71113eaac9967a2c29d5623f114150b49acc26422c7981d04a232c9315781d04379268ba475130a420a27d05b679e6229f)
(br 81
(k 7 14 0x4f9572923e76c5d23062a94938f8a53b56629d1f24e6ef31e61dc8f9e6121dab512676a3f0913e5589f919e71530d043f52d24d123b4fd4c96a4550b3116a7e9232a3175d90914d05d9eca7a8a0dfb17025d4f517e853d456af38f88fa0c87a3e9722e4f91f79ad5da14b8495eb191fa8c8c29d060c7418fbce2a8125a22ebb3b51f5a827d0655c7dfa27cb759c4447de721)
(br 144
(k 6 8 0x1e43cd024f8f327c30a05268318a6788545526ab03cd3e1691aec11e8dd3c99c1e1642467c6e462831f23ecf27a678b38fa9de697)
(br 130
(k 5 7 0x11740a9c45ca740c2c59a522ac814fd764f59e08b9ca0616b5)
(br 60
(k 7 11 0x859daab24c2be1679a2c49acc9f1564f9e612e4f926f38ad043ce2a7e867a7d6a81085a2e5a2ac9f5a89333dfb1109723e3b61620d76ab2528592e933b85da949726684a4d66145591330c2934b96b293b53e3ccb723eab12e931564b8f349acc256977695f2be2a20d6a9fa085da3c849da930919e6af76a7c426468589379a5d034b)
(k 5 9 0x25cf312e8511b19f1f88a2efd067a5c8b2cc9f8889f3088b15e8f2162151f79a9c47a7d02b5))))))
(k 6 11 0x54440c7e468baecc533c4f902ed0cf3b56a10a65c5d76871175d85da044092691d459e0b5a5c5ca0841aecb540c8e3e32c658cb5da048b9973176a8c3b4cf07963b1442aee4721))))
(br 99
(br 88
(br 132
(br 47
(k 5 7 0x45c2ec97afc2c27e46798afaa7398bb2c4f8ab4c8714553aaf0618b89785a471f)
(br 168
(k 7 11 0x45c55cbc409930b25f231064c85abb47d478834553aaf041a7cfa25c41a7cda246972468f2469f568ad23c859e64fa46711e691a0d3b0303cab4194b541bb47692f37a466d4c890902ed478328ed48cf2ad0de7da461c5066d4f9230af4191ef322a81a7cad4eb2c26853642657687f4bc97984fa20c409c53a4bc3e8e29798483a7e97d4cda93)
(k 6 11 0x1331db530af1969f24e9e1da9f9f89309d41abc5793ecbafa3f2310332d3e57bcc1febe1949d578932ae9729e3f0b12f858a6c2c2061691a3e0609d41bcc4cd069f5792342d2767)))
(br 118
(br 125
(k 6 9 0x2229698c226a654d3f42aac9f89fd259a2ae23230ab29c8f6693f8895396c5c18d1e539564fc43a3d073b08f9189fa9c93a5a9caa218d9a8f8b84e8f25f0da4ed453ecb)
(k 7 13 0x39a2e559e61272d12751388cd0ab4e99a5ada42ad9a790ab3e88aa4ce35129a59bc69211d3ccb51516a2bd3b510d24bc49cecfaf108555b350613e2249d9946f49bc44e87f498f13353e8365c1c66a2a9c951484e215e47d4447a72578af23e5b5322a96cd66e1564ba144b9569d05f9ca423165a7915147ad6922ac47ad54f0b))
(br 120
(k 7 12 0x13e20d56525e622641a7cab3cd6a32cab0454fcec6587d335064b52655cbc2292d90bce6614247d2499c4c40a0e2f0714d266464f5e612e4fcf49d93ec127a8fabd6a09f41cec9b997230568fb3d4752d478a7a0d3ef399887264a127c57e664b537a8a3c50a0e2f031336591d27f114d5562accb1352053e839d865a7c3d91e4188f27d974f129a68ab27e7b3f91896a8440d462efb)
(br 130
(k 7 11 0x13953a1491ad453a16205825ac74316a23ee2a8e9b4a4a1690857c8c9f246a113b53d5e938a86f0a79195164a7ca15a9f49186d8aab41566f22e379fd0b24d423247dc8d5a48ca7a2e9491785d152124e5d88329f3781d4422693a09f61268fa7c54fa9d2229192625e9308fa79f7238a8792464ed234bd267d948a724e16cd)
(k 7 10 0x33676106cd55ccc23d9b1711e42d2e1cc834f956b519a08336d44a125243b34de2168f19a50a7d6a23c9f25aa11965093e292a147b362f0315f2ad179e9514756a04e50a899ea7d820a73690aab0834ba073b45e5a10e4b53555ccc8b8975593f43cf59afb)))))
(br 96
(k 7 11 0x45c4d9428727c448fa1f55e3f47d528555093b40c97bf5098fa4c358c213e6b8192f207178f897c7e1282a745089313ab511aaf84823526af2860b0b12f44de22168d284a51e282a4d5ec5216798859e6931173ce7a94a7e261e6fd9089927a62a0449a860aa7)
(br 80
(br 83
(k 6 12 0x27b1722e79bc48bbf410252c5dfb2109faadf647c49cec3996655c5dfacd1320fd024f420ccbaf94913a66c869f231670b12b4089ead485a4a42f33788da0d3e2149f12394cfd561e6fd3352705)
(br 73
(k 6 9 0x14989d0490c94a4a431f1e27e8cd82a2625efd3c497b344569f05a488ac16426f20e57d4f79a1642c4de2a99d7c79d3cde1154e9154a59b0522afd9793b42c7ecbe3eb3)
(k 7 10 0x2bd0b05166cd10591a16149a7c148779c5497a4644c87798ab1e266c5d0316a558ab2062efd8f8852d616890af4088320aaf11585accde4386f4548bc2cfd55a747888a9e28b7990e0f152c5c3c502f310248d173fa66859bd5e3c4788f1456b252dc49e9fa82d24416b291c8556c5)))
(br 100
(br 86
(k 6 9 0x27e0b230c2f33fc544260a26f093599b0b22645e1640c8f986129d10b5a8878aa1211e9d42642ed)
(k 7 12 0xcd20a3f59a52a4c8a86d7ea244384fa1e4242d05669129d14a0e2a52127ea6526216799c49b19a930937e86590a65da45445d0e22e55c7c41a4e5e89bf4cd44acc84a2a4a4f3294991fa6b41526265da1021ee426b4eabc4092f157178f88744e221843e90345506814e89b9066108741a041ade64d93223e6b4f8813ec8fc250e10aab156fb2768fbf496aa30b669c5dab5))
(br 120
(br 76
(k 7 10 0xa5334438ab2be266692f3363e9319aa7096c5e4247ccb9783f63e81c5c84cbd0e48465206499f48fa5e8ba46ad3c90324629e2f1f11f32c9340cdb510fb2966aec9695e14b56a05213c859c5c2b65f0922efb4391f22e55bec23e7155c1d9aed)
(br 68
(k 6 10 0x44c5587e84bcee7b1122e979e69dbb50eb51f63c87ed265e4554920626a522e9792f528819191f0799da5e84d2443a5ecb7692f15643cf622ad2461f68776929266839f7355295acd)
(k 7 10 0x2ac1f652998949c4a8a527d5d836a92909f45d9c5da3ed3725e90c94578d71362a949da5e13647c462e918f322e79a9490c8d8a2ac65a7c65bcc2ac9f8392f84d252176ab42bde65392f14e4dc5c97a1d76134a71c5da21c4f9ac4392ebb22e44de6a75a8f311e26c8f8b91743aec8b9e6a712126f2f8b9174f8fb43879425e6ed5690344ca715e8994ea507d9e64613647c0e2e11f0379ab58a81)))
(k 7 13 0x4beb240a6b6f12e579fc82a9c55a4c40c9fb2e460df030decb8b84ea4c4392637b2e5ebb1e68b8814d6262ad2d0cb8ba469d908c5196bb0b34ba4e5f330bb12e4e9768148c5592e9397c7c13a9348c9790324d2f82d44e24d6624bd1309d24c30abe6e24e5f05408c51f491ab49d90c2c544e2988bb2b50242d1712e568715a8cb5dcbd0e2ec3989e5daac48e9e2b65e1672f8fa5e42ed))))))
(br 89
(br 133
(br 132
(k 7 10 0x2048744d0511f53e87210eda4a6a90cbc18526469212af134c8829c482a42ad4b8751ad6ac9112768a4cbea24d6622bc970d67d14e49a342be26ed4089724d2d90ae456887a5f2d3b5724e94f43ca1c7c8fa5a525272f5dac44d91a4e846a1e3e21c3e9726f26c37a9c37a750a26c3ea648d57853de69794e1633540eae833249aa3526c1)
(br 118
(k 6 9 0x2c52d162284b12be93150bb58a7444d9225e772731111340abd7220542b51925892d5454208b49ae425d0a4b49d49ac66acd0835d99a14a89b35421424b99a6344d9321)
(k 7 10 0x4d942c117625cbba4ad458982cd043c96862c49ab369f030b720ecd2762e206509931712648466c5d42819bebe32450a742dc9390b34c12422e450ad450a7692324c1819be9e18266962a1050a764a33573212422856a4ed265e1262d51540a42b9121429515ab2453a0690b055f05)))
(br 121
(br 118
(k 6 9 0x2d4971024853a56932f10f1a49137e91f90a84b116a15f498a94f4bc89abe1225ca30af40943170fa50d2450c85fac926a28c49cbc97abe122848fa5e8114997a5caf08aa055e50a8dfab9)
(k 7 11 0x305170af5c93a2856a608a129e40ae493b052115e5c983177ea9c608b914e40d26c1206c97e84eb2c83a2e9f2bd4f78ca493a9e49c5260b4f4bd42588a7a2d2514f4bd1a4bd5b0925eb5648588af538af499f4415020d68181a6a8d12649d2b4854efd5cc544f6926595916b3d2c45ab2e061732f18228cc14c820542a35393d28c9ea9d6b490a34c93d5ac0c58e5e18240dae7b17485fb1f))
(br 139
(br 118
(br 132
(k 6 9 0x13eb527453abc54d5e90854d925cabe5e6b132264c9132cb5aa1c1950f196834c8cb2b5920c6815ca8c32442a0d4632d76b1)
(k 7 11 0x12531a8c5894253adc2e4324a143d452d5a899a7f132c5e24d44eccc4fcfc3f91b51292648ab589736d065d44da6566c1c5299a2bd024c84fa0442abc484caa33359229c59484539493fb341cc9ea1596815085d99a710a39c97666c44a104c99c8b2865e57865a5e6f5d91f51a0572fd))
(br 83
(k 7 11 0x88ca4519964fd6f0914221d8210e284c166dacde334b906766a842bcdecb528a110ec1156b9888b93044e946a15b8af04b65a4232d0f3307f51c7c214af5c8338b31316e5d16e5f50cf502fd09f2bc4eadcb115e7e96ab90af40b067b05)
(br 93
(k 6 9 0x1e287a048d0c157a6c4195e991fa2bd0f78a943c5028893510687c454647d0f4c81fbc54a8708d609622d6b14e832bc54a4250516282dac4295e7ea0b2f0b5aa71d84b2d326f)
(k 7 11 0x1e428596870f22649b2850ec12121065cc4460b24a50b55c99641a05faa320e1bca5182c97eb34266b75082e8de5bbf50560841e92cd44c2de2666ccc66c7d2b78a7482856b26127885460a78add3a0b74e90947d3d4fa151113647d465b96b3793f036092d284ab09b3793f0306f448653f96b41e664463ef14159ab1))))
(br 151
(br 132
(k 7 9 0x793044ea3a2749796ac42a2992b5962349711a87d4526bb0c65d92610e25cc655ac66b1512e52c64a5ce265849bf5722ecb1126c11fa1f526b9a48632ec32cb46483ea4d72fd90c7c8f996498ea13e81226ada682053e49d357221483274bb1769758842aec5a9764bb2c5790a1d69632c85418fd18d2e9f2262ed061fb2b4ba4d32ed)
(br 126
(k 7 13 0x4cd3a27cb7768cd49a8419a4456b498f9210fa4cabccd498544e3490a325cee4295e49a04a4a8450c85dac913327e9252533242a4c7cb74e86126727335261bd76c104ba0488983498f81f529a48610fb1590d3c4564226503334994f4cd762229f1bc25e3e37a0425e225086f40d25dab9)
(k 6 10 0xbb2d4588935db04cd14958865968b90a4d459250a1d6a21cb12e62a27ca117225d63350a12c52f4966bb43041f56249b365207949c862a30452521378cd3064a4ca4d7705)))
(br 91
(k 7 10 0x41428511a99fa27e9d3060aa727e8493b13b5f8195f17258b36233307f9ba064dc9f53e764ec649734913aa10df03afc54285fa29de232453ae43e8a7788499f60ab166853cfc49c0c3e8f136d244688978cd5821f482b045187d494a782a8440d1399a4a53bc53b2919211d9fc4ca350846b3572848524deb11625c8892ac58b2692234c92ae7ecd83858c24429354492150bc61eed)
(br 85
(k 7 10 0x15b211da84ac48291376ad4499095890782a4229c88bb56ab91624a54e236a17682929ac4666b1038a15622357213b4950bb60e2431f127444fa9094944572a708fc85421431f11a49cfd72ed7e8b92851529e53ac60acd)
(br 157
(br 79
(k 6 10 0x2c53d2929ab349e99a1f5631104959b079483eac623031965c83365299ae4fa28c9d4c96a24ec114260b354efd0c9264b594a2a10288c6d4f05)
(br 73
(k 7 10 0x4d46738b3432cfe10e668cda4dac13a9776b2e3efd0c12e4cb494ff052be8788ac169e4fcaf4453d45420ab99ea2b4fb583f27a5fabc0c6092e3c4ed878b930460a1c3eac47eaa28aa7f051153c562ed3f8794155f07)
(k 7 11 0x60993050c9a0c0d0713281866907073f66601f52578a957707948132f15d8b12859b0776cfc2d49925e6a264b5a484bbc44b942cd76899292b50a52051150a9c5293225d92236cd25d42ed7ec7c5d96a538bb789351425dbc5db0f)))
(k 6 10 0xa0c1d330cd9382c52e66a7f1b223278284e96b271fa9724a27596f13360f291965c8f13354b89a1216a78c4cb12362867e32d1199b360eed))))))))
(br 129
(br 64
(br 126
(k 7 13 0x60972628875dcec6090562a2a99adc27ac1518af11621ce61cd421ccfa4dadd1f4e81ec7f4eadc9b91f1ed064cd3d37abd8a266f114a57946b909e26c8343946c15dc5c4cd9223e9ea756a15e4dd471f608935c899a2e82abd8af305abcc2764220d4717788af28c24299c5c2ccecf341a94439467d60890c5c22d3e4bc1572cf)
(br 120
(br 103
(k 6 8 0xa326ab1234518872c4a39aa74589e68b84189d62c8ecb4d1823ec7d588a35a96d4e8a11f63eac43ead6222c43eabc5355e4ead5e73d)
(k 7 11 0x23aad3049ea2e8ea6ab715a5a8af2d5e60afa8ab31d4f43a87d79a2ea360c7c4ccfa8ea9a276799f67a226fb0ad26d3b335b899adc4754d4f4eb2316af365ac44cc9ead50e14aad2762d67a99c756e29eb11633316a9f8b51f44e9be9f3d162519331f91857e8aa34845693a90a273326e4dc4d93a8358d462ebb13a5d87b5794d4184e9bc6093ab7998275973d7d93d928ad27458d362e1259eabde6c5))
(br 132
(br 86
(k 6 10 0xa3588a35c96e28d9e23c9b2e48592191a6576791768d17685913414a367ad42bc9f44d3a1472315ef38a9178f850c498f73782abe16c9)
(k 7 10 0x7128e3abb32467912b511d518a35d882abe161468d13e20d474d67b044553e47d4644c85c151ab9093369762dd6a6089bad4835184d92e711265d96a608832d5467da687d1824988fb053e4b9c48fa16832668fb2e3ab115e5d9822d4971766f0df533ec5b9334fd3541b3d622d4b722682aed1226cb50cf51b0427caf648a32469aa0d9eb120a9fa26b728660aecfa9d))
(br 130
(k 7 13 0x2c445d730b07d5885c9e55b210b95b82bd9eb1324518f31f55eb9a7c546786f5788b9f637d451542c3ec6fa28facf5b8af4fc57c2d156484f4ada2c5cfb16e1bd765155120d9e7d58a742e57616f372ee2a23c5c94258abe1613a7d0fa1e4a32bd5a24f454ea849f91a56a7ab967ad45da161069f28d9e2ec5793ac542e3a1464fcf572c1)
(k 6 10 0xb11179eae432e7a1733d5d8b915eb18589a8de58cf59eb511a92844ccd0b8e9132768b91743a0c236761f56e8b90ebb14a57d5e4dc2c5c8b524ca33eb3e7ac1)))))
(br 54
(br 88
(br 130
(k 7 11 0x9724c7d86520c93a6e6f8baec12723848f30de32d3f23066ced0693a7c54136b75a89f93eb566ca45d96e2dc8929e9b1263353737136833787d0b53d8de4996e9b1c4a696a8b96da7a0d5f0b0cd27e834453e0de5b9f4834e92b49d2ecf)
(br 132
(k 6 10 0x5a9829b0fa3255a608ad3a8ada8a7c13f67a75064990b0f32324cd6af09f3ce2a45e3e112b526a91a0d9ea30b931646798c52e6161070b2160ca838ec7d9e970fa4495ab7)
(k 7 12 0x8596a44cb6a0d821264f9f59b3515e20c79669333356b4516a8ba9f2d0a33e843aecb75687f25cad4d91724c8f98aa32468f8de9b25c56adc4bb3c9a28c56adc99a7e2610e79a8c9f18a9705a8fa3f4f8b54bb3d062dc8eb3c4d9334f99e2b533233cd96f1)))
(br 96
(br 130
(k 5 7 0x44adc44a4c4c912bb3145b88f4d8992355f0b0714691256441cfd3acf)
(br 53
(k 6 9 0xc542d1f2d491aec47d2679a8c0f68349abc7992794a3e9f0b5222b94f93553521519494d4668c51c696f10fb9dbf54acf)
(k 7 11 0x9f28c2953e10f3342d6e47d469d14628d4a26ca35bb145b8de336524c90b43aec898b520d46264a5669133366acf0cf5785c8b93d8b541b3d3e112629073318b094989910e9d106a55d849b144d652bb109448993e92141b3c918b920e2f1f518fc18aa54d89316a3f572cf4f8cf24d5e3357624cc51517eaec193177ec7c5a93541b3d4655)))
(br 120
(k 6 9 0x48d1f14a49b144e88909d44a8ccd67ad4628c54e8b5133146cfaba74cd448c556adc1f4c55291d48c3dc5d3a10f172dd5a15acd4493724c1bd9a90c8c438ad3f91e37c5c484e265b3d32bb)
(k 7 11 0x11f42c4bb3c8f99e85abcb50849233ce2a8fa8c8aa7d5a18aa320a216999f6429d5b84ec14415267144410b3da74fa47d0b4555a10b56c251762c855ec908b9e6fd6489f2659a19e9744ccd3885293e830c55193ec9216264fd67a5e4245d0b16a2a29f66b3e22b9))))
(br 79
(br 103
(br 96
(k 6 8 0x1c41e626892848b8fd4f63e831421165b275121595a94afd38d2450a0b2104e9c56a2249d41889226712e51b35)
(k 7 12 0x38bc5323c52150abc78827e9e9760b594444460a8b0592a93f44494c8e0a8350ad45a93a3c9092bc84ad49a8e69d3889d2d45ab34a1898792bc9d658579843291d23b092e8fb528af3e9e491a229d942b520a414e29d29eab8798892382b3506b126a424fd27ab516a459113cb348a20a2c66b0915ab522682bf4e23f4265fa9733642b9))
(br 88
(k 7 14 0xa9db51f8b8cb94cb479cf5152125a93a66c147895e2dd3a5a93d6089ec5c2747999b2c9da0d9a5903cccd9a8e8a89294ec8745cf2cd3067a2148a917a8a74b507991a52cd828cd19a892b47d788305e73323a8b8de47c56cce467513b512de13492127893a60838b04b99d8f10fe3e8fcad5b8649067d0fa65bc59b351962467d82a124f62f21)
(k 7 10 0xc22b642c92465a8ad2256ef10d641a4244b041f6fd2929ab35721c489285356082256ef120a22c35a8d12c14eca448de26499a0d6993255e5a8a12748ba1289608fd5cc7c5a96e20b3b48d9228489a0a714d482c857315)))
(br 69
(br 103
(k 6 8 0x19ab5066bc56a9920a908889542e93d8891749cdf055aa845199a2bc41a8cd624e9fa752182b0412646a860a4b452bf6422859ab9)
(k 7 12 0xc115ab71e2609055b857b047e99ab92dd27290af648a12bd72173055b882b24b979c5450905609e23055e14a242cb648c1284de284f6af14a649353da8e2e0af82a8457946f115ec1799213042962ef12b430983055bb1441452a3d822b5055b9211725094f90c155f0b))
(br 144
(k 6 11 0x45c1f55e45d4a10985a5c930c29d56b2420cc94e841c5d4ac10c91e683518a52b52642cf32129314acf4bae485972a090b9286494a5bb14cf8ba8448c51c5d8a13a5cabe1613a7eabc8fab59e99)
(br 154
(k 6 10 0xb733c21667ad4cd5cc442357667a12c116a16ec108947d3a2659eb50894eaed0e2dcbb112c13148f9069d5185aa2ebb11744adc11744aecb74eb3d9af1)
(br 164
(k 7 11 0x212b90b519e975c8af2d48fb35927110b3f4cd19eb55cc444e99a24d725a90b0de9d22e37b155e07d21494aa29d2d67f055b89d024a7457a0e0ab53359ea105a9f68ba756e1e45ba2ea36293b48c5694a28c5ba74a544c5d7629416ecd8ba744249d44ad59ef113f5b93f498a315e6b628b727b2314b172463362e6f5d81d4992ba8c51bcc3353648ca532547178f82ec933ca944399a9d1ad9ec1)
(k 7 9 0x3c464a74cd11f8ba1667ad452912bb05acf51228c9d6485ac1542b716a848bb24ccf6689333dfab90b70d6af6489d2bcb52dde20cf5ac154222ebb1e71f132528bb24c9fc153acf6085a9465b95ec915e5a95a274ad5bbc45a8c542ccf579055ba86e259))))))))
(br 79
(br 144
(k 7 13 0x56b2c45d3ab70cb999e68bac40b78ba5e4bac65a12557a5ac916256b2d3a2c4c930449ae432cb427593178f896ac49d2ac3cd2323ead588f315b235ca5d9e2b45bac42bd6247caf3e95ac976c245b89d45c33542ed648a714ea16093345420e6624e12cf097306660813290684a5d9e53bcc3354267c5d72fd16e498cd32d6264893a5e930c2ad33424d1615f233ed3d7253827596b10fdb2ae466a859f05)
(br 154
(br 132
(k 7 12 0x1922dde23cc8524d829d19616a711e265226c915eb9b38cb2f86345d6eb10995a83096b135c8932bc4491a4ed95820fa07e8399abccb58b3c5b96a2349d2b5924b4b52bd1328d7224caf32c388cf41a262bd7228c9d65cbd631516a32d322bc8715aa31961848157c4d9225c2055e1c52e6b0811855f1304b9fc8b40a8d7215f130835792eb90aba99462bd72274856597c2d4c62e4a38badd62ed)
(k 7 10 0x11f0fb336685cac4589135cad443a265c857ae4b758c541068532d62cd76c1c4f4b133d6a05ba1563391632d768b929eb18abec2744459eb512e4e8a32756e65ac5f62d4cd13ac10932f842b350665ac60ef1))
(br 139
(br 118
(k 7 10 0xf14490965ac47ea12c90cb2c6a5c7e1244447d0647d92817eae444ca4a8d6e2b592106cb58a740b9a5cb60e3245ca043e86d5cac612204a17e85894689adde2af0e2568714c9622c4812b48f913969c59229ca5b3d4223e969c438c44a125eb28af47e9a192fd9ea0572b513f3994b0b13fcfe263c4c92843995665ac4b9998f107f5ca85facd)
(br 103
(k 6 9 0xb10a132e470509d9685b14db5a0d023051f08351abc20d3acb91c245c9822261650651b054a1e2b522647caf41857a0d46c12e502fd19a25ac17d9e2112c12e5fb11)
(k 7 10 0xc2c97eae4cd032506fd51b040c240bf420ca38fc259252441ccd1f608a4b043badcaf16e42ccd1f78a7420a414e6a111189a0ab95a85c9131cd42fd66829542fd444445fa2851194888902fd9ec4c88942cd1030560a9c47e8a968832ae6630429d83394b5f611299adc4ce26cd788898fa64ad49d3060a0fa5ca3aaf13acb172609925bcb4649723252351c7e12b1)))
(br 130
(k 7 11 0x2d4c114e3047dae526fd11158923538c1292b92c526cd1295a8b5292cd5c8a327266c8d11588889b449a0582cf15a16a25d262129357a057207dae52e45a4c5ab3ca7508fb4246584995e1e69a7d2b49d03e9e646cda4d3d6315)
(br 126
(k 6 9 0x126c90a17684bce2ed64ad44e9122bd42b7051bed263ce66113498f8f353b0428e3e2128acbcf312f28df7294994e28d53146f322212e40a8e3e05d38a5c8149cbddab9)
(k 7 11 0x25ecf293296085896a60b3e222c451adc2c52fa4831b3ca750ad458a5e4b5462856ab976bec32d1f7684bc7e3a28cb112f65172196f117281518932bccb15b4958c5428d965a8a35c879a4ccb58bb42b4b5324c11dab95187b32cb90ea4ca8ccf58c7e462d4b930458c74a5a92326a31f11332d6209749a0573151965b9495a8cb58840a92975cbb65f09))))))
(br 139
(br 64
(br 93
(br 120
(k 6 10 0x7ea94ad19e9d14a4ebb41350f5190f146fd41cec4d83ead54611344bf44dbb54a3b5625155b111363f506918a49ee26af23a4cc838392125e90cccb1a8dfb1f)
(k 7 11 0xcf41843a0d471f1133cabc3289a4e95a1c451a0ddacb16a0de9d11eb57685aa8c9b1969d828af13a51c7c568714eb2e12b120a908538cb47946ed27b055a8578a365bb48d8482761aea26741a94a8a9caf16a41a8dfab91f64748fa748d8488327b111234d88d41abe0a0e6899064f1068708d8fa8dfac1))
(br 81
(br 103
(k 6 8 0x2742bc835aa84c11825a8ad16a56ce55e2d4ad65c242bc8895e8360bf48887d5794d3b54229a4eabe1226eb530441abdfaf1)
(k 7 12 0x5bd27a8a8a10a57ade73050a12e49d0b750a224795eb53060a10ab730479ae5faa714b16a609931d2974d84853ad41924d0f679a0d122d48353b045093720ca8b2512b97ec7c21d6a7e843ad6122722a2cb5abec658cb3295efd23e2a2b52c4ad65c259218cf31968fc2415eb795ca71fca5c7e9a64bf572ed))
(br 87
(br 120
(k 5 6 0x41a0e898f325e8344dfac51424da462c4fd48d06cf)
(br 66
(k 6 10 0x629966f48c1da629bd160a153c1450bf43f542ed1730b3dc4c5c962628cb3147ea85da630a7104509e4def3)
(k 7 10 0x1073cd210a141ad43067a67867ad4c1898a71825ac2c6093acf41c145389b588433cc834e88d26dda0ed3da648d1829b27c243f59e27afd18305539da2a71d4f4ed28484a6d622d4f32164f562628a167c144bdda26d63091925c94e6781be6653a858afd27ce415a23d72b5275da23c64a648d1069d848cf08b539324ec4c6320e0a61)))
(k 7 13 0x324f1078a859e33d96b10fd226f162a9c33d964eccb648851cc3989b0fe539ce66fd508cf1fb3378adc424fd67893a72a8becfd425da10999ac50b07b50b3d6e47c116fd89a0a589e3111629e845cf572851133389c9e267419161337eadce6a104fe7afd27eed89951828ed29a76c2562cb53ad4629624e8c51e31f44467adc88ac5363f4f11f64389ec4c877ec4447e9a8e8fb9ea154ec1))))
(br 120
(k 7 10 0x146c1266b726628c876085bccd9aa72a689a6655946538ad22644ca7a989d294ada4a256eed15e908a7284285daaf898359a434adc50a5a1adfb2915a44942ed51b1435a664ce424cd9a3147ead5111359ba42af28546cf)
(br 96
(k 5 8 0x14e579470919f1133433cc5578cf88cc45b98a2844194e90abe164459f05)
(k 7 12 0x76b2cc50cb7699e538cf20aa78893d18a539db134146299e53c855e0fd30b1430bb54616e266ab88a9c88b3c3b9962ae22ed66ae432cfd9985cbf43f52d518a8a8d962b505579858a226af097c25394855f05858cb2bcad0d6669c49ca123ed9b310cb5793a56c85dac919e4b45399eb521721242cd768272af99b143150ea77e84e9fac50cd9ca430b16a66b3e0aa1))))
(br 118
(k 5 7 0x126ab2bccb07962840b161ef1052bf50b62996a110f18a995595e42cab5088aa270b4255ac9)
(k 7 10 0x1825b972fd1fb1514240a66192ad4b612156578ab5cccdfac50b92761230484ae5facf1823f5962e54e324b98a8295fab967bcc83a4e32cc53249d8a0a4e5e24de6b98a84555eb919aa167c14324c119ab9978b91829d12564824cc2af5cab450b369e2acaf0b74e8af56b242bd0ac1085578932b52d4bae6130b))))))))))
(br 134
(br 96
(br 90
(br 88
(k 7 9 0xcf3dc518834f90f67c0c518854fc9c2245eca50953841ca467c253e710f620c8f5794f0832798e8953c2c5291e538888cf81a25460e27310a424e6a74fadc246889ed5e3793f2bd6e48ca8c7c18cfa444f6af10349d51919bd7a28e5bce41e506651c53e9b)
(br 103
(k 7 9 0x4a53940d1308345932af0b74590e20410e735ea26262e45ca042de5a8890b12339add7a8982a9c7e893ce4c20ee8d49e52266837b8b98283c9353cd1ab99ea7c2067a14b29424ca13957a228b0c29e9134f653033e84ed025b9a47ec4440891de56e2dc8143c0d12a3)
(k 7 12 0xb308b2de0616e9ca23034786f4f4878fa6c439e6a3030a0cf3578f34d8f351844c83949e74b49c94972614fbdc415364e4c24e47bae6a22f426d0e5ba8c93a165bc4c5e93ef74165209f3cd361661620a5e9656f3909f4887b21c52b1cb32f48997ab73eca47e88b85840bf53eb99e8f31e68120a6f2167b88b519ec43d160f7138291151adc47d46399115988596e735ea1d12a7)))
(br 125
(br 103
(br 77
(k 7 11 0x5457a969058d88b9398da54710a95e8f94f50b3731d4c8ba0c66a0a2ed1a3c87baa45da347b99a5b12a389e6569306f14737af63a335f22a418e8296ac432b34419e4328f29588ccc5248329c5ba567a0e65d9531125a20552bd589298285ea24992a43c85b54c459b23)
(k 7 11 0x252fd31526a50b92c6a217244c45297ea7c0279ce228989a7a6686562a9c23cca2228f4f88d91f3d3351620688a3d7612b3710f4de3a91b344ce824a66ef7226224959ba34448e23b83de5271298f911195b351e7949aa42152a206a9478a73d8a5137548854a91166ccc6693d3354b034588991148c9cc7443e27293caa526b7))
(br 91
(br 98
(k 6 9 0x1399da8c9310a1294a916255370337d7c4991a32842c8cdf4f14e49840c77b5ca5170f294ced470f)
(br 88
(k 6 8 0x1332124162296c8c26cc6948892529582c0c8895222681c1489c5e7213f2d13e3d91f0394994bc933a489b2269ba24a39f6722a438a7e5279)
(k 7 12 0x1730f27c52e1e02da54b9b7d1d274fc0c9e92743e26a5aa41c53e0b61363722ce29f81895a553754a344f6464a47c92a66ccc9483e511afcf52945c4ca332a9c889263e50509354ca489c5d1e079a4a6f3d26e3894acd2548ba46a3a78f945c8192651ca61ebb)))
(br 79
(br 123
(k 6 11 0x37ca412a388f451ea2792365282a4c1261367b39d1e52bd106272791fc7e96d2624d473b15f3f62641e661fa45a9842a34a93f67711)
(k 7 11 0x4d8797e90512a5c9e64e7b1051e67e93a3d071272a4fda591aa30e6449294d88989849c9e0a25437a24398429533129506659ea9c267119c891c25394cce681883ca44b4e64467281d1eda48d3b1094c57a9dd1c4eccb2927242539a3a660cb3b94d7d521bc832365b083a4e52710a944af4488fe950bd9892265a889dce4448f22f4ca1ecbd0f29338ca64eb1))
(br 73
(k 7 11 0x7f252fd26ea90fe2fb142258a8d29c26c44cee46a8cfe20a5e99a81ac41f2715e892c1e52a90f93369ebb20aa737d1c518a33b84d929549e45d9468d478a929c24ebd2489918cbda8ac45456253c1431b34df23)
(k 7 11 0x4d9fcc527e47a9c2a440cbd248abc0ca7af6a217b4966ac5362a466d3d76212a8a0a49e7a66d7d4e6f2a21fca95182a57a669bd360de9b0f63ba8d8a0fe629112233924e62be67a09b3f52b112f652650e621eb1419bd4e0a5968b1889fc3ba5a19a58d462226d7a334b1479bd7717)))))
(br 130
(br 55
(br 83
(k 7 11 0x3cc9312ab3093628912167a22257a4462a646390b59a4e9e530858589ebe48598a99918c542de62169959994498b92cd6e2bc4aa4d8b2b0f34092a25652245f22f4af0da934ca6c27c4fa4eae2ec5ba1459929a9a46cd5e8bd11e48e529f2165bace5a26c91ade2289)
(br 76
(k 6 10 0x26c3f8a89349549d36b109b498af79bdc93936bb04dc0d6240c935988e90798a5483ae55f0b013526c758976c5)
(br 77
(k 7 11 0x2547b96219ab12c89ba4aaf628b71ee6798a794ace4216831173719e62c951a2ecb124ac548885d2d2724a58c0ce233c42e7281c952b290bb968f72eccf5e88ba17392ed5ef919e1769caf45dc462e3347122e83067b357a81cde8289)
(k 6 11 0x1270b0b72ce7249ac4589768590b2ed724e491ca41e976b962818d032cd1b2910638b1459916b949892ca4f914f41e164b494d758ab94aabc91a4e41d27166b75891b49dee9f))))
(br 70
(k 7 12 0x2ce969318aa311e24d5e25af967a6c246c5518cf4f9842bd8a26c5cabd7628c5ea6d9f171722be16206a396e49a8c57485a265cce503a389344d035babd8a273311264fae59e8b16642d5e1fc3babc9f2168325857aec57c2e4699)
(br 65
(k 6 10 0x2c448d1144a7c2f6469924c3f95e4589f4c8f309f3e67a94c8d4e4444fd2953c8d9e9b0770997999f035192d538b1136815789918ea749b148b8af4589b2cd322244b5f25c9137d24d4f0b)
(k 7 12 0x2dc49c9b49bdc939365baed0b0b7518b70da9357b1433c579370b315022cc58a7c9b28e8e28d13146535b89b12abb12acf315f22a2bb14625536cf88c5c2e44492b615b8af85851a2495081add5eb967840d6e49a8c48972af62a2c3dc59aecb1938bb2553628e91abc958589187749a8d8a99))))
(br 135
(br 70
(k 7 15 0x4edf222d0906da5818ca920c262641d2aaf1095bacc254fa44a8e529322e3e44ac252640c849164aa4d6e22ef916e49c2546c513222651c256e4f4f912a51c264648cb328e2ebb051d0526f714a11344c24a0a952644d6e2543152984c4c958ee92a12f757849652a0c0c628faf918a44c2546cf)
(k 7 11 0x62a64a712d4c94e2a4c5a0a4c629461bd761bd4e4843ba7af918a505530949c8c58891d457662c5c12aaf252a529ca39a8a727281a8d8acf1259c8a32cc5498a93126cf0cf81ade8291a2e28c8b99ea518a54ad62a47bdad9e930954c8c592c8c2c52615449c9606b794923153293dcb5a4612a38d462ebb176b71465496ecf0cf498935796e45d4645c6d52b15f279))
(k 7 11 0x2a4992e45ca4a12baec952a9e9254dd472915e2659e1473b54652f30a8af4a8bcc57c2c254c2254de1475d3eca52615ea51bc5c89585a65762bd8af913e0b72b5796eb3a3e2dcaf628af2dd762bc4f8a9574cf2ec6392ac557d1c4fc7e26224bb3144a69a9bb3c92a9a9bc7d4709)))))
(br 124
(br 130
(br 102
(k 6 9 0x6f5dc5d232568b8bb91a6c5e85ca45265445396cb35d82e4a7b5a4dee2e453af59f270a748881123a8a457613f89a248167adc4894f52c4997b519888920444a46722b444b3e5b0b)
(k 7 12 0x17685cc57a8910b2ee6242d320c3272dd0b5c820af43dce2990412dd7a4cd04f32d12656849c9c57c2d7624d6e16e939518baec24a9393bdc4996e57c2d7a29c53ab44d849ce2933cdee2be16bd2d653849c9dee2be16b905b9388babd0fa888babe16bb14642ca791ade5a91))
(br 125
(br 102
(k 7 11 0x27e93136ab116b708b5b855916b748887116b754cf421ccb21e935687b32c935c81e6a2a0aa57a21e935589125a22c795ea24969967f0bd3c956935bc541e4fe9f9560bda884d9bec64545ed44e34f17a55cfe460de444ff51147278b9512045e8bd37a248988aaa34f918b0a22a8d3e66795baec2ae4b622b99a8bd4d899a4d11266bd5492d07995a4d1309b254f21c51145ccd6ecf)
(br 84
(br 136
(k 5 7 0x5d91367c5c7691722e91aad7644d9f3f27a57e2733)
(br 101
(k 6 9 0x9fa6e254329293cc4ce29307129c3cc568e9f266af87f4dd0f94adc9e837d453f5d86f62c5c45ea24c67a1c484d0446cc626cf)
(k 7 12 0x1da62976ab0bb55844bb4a7afadc95b3c33cb6439415c9516296e11e43cfc43d44254a355ae448e82c521e53d0f55adc92825479a9d453195b3eae9314151851d4455d0e24c8551d058a11e8363cec5d9262a2936789333ed624c89aac4ac9351e7e87a1c9eb3eae5044ce83090713c93343d456ebd)))
(br 72
(k 7 10 0x499fc197153b55ac70ab27c49a8e2ab90ab26c27ea2938aaf49fa4643c87cd52755896c9c8897a6591151d462ebb1294f54e095a793d87cb4a3c244a99643c6f5ed457632dda0f33328ca48ad6589f5ec4e2ab7)
(k 6 9 0x2dc4caecc50992e576678569324454abb3ccb4295762b56e14a71628611e57a282a35c852aec5db14b940c545e9722accf629136389faaccf10a3c8e240add762e4a8a8ebb2dc30b154709))))
(br 135
(br 72
(k 7 12 0x539dabb10620d7a2b4505eea96592d20c545ee8d5c838972418f29929d9a9319615e539bc3b95246a4d7215157a4d7a146ed106991da4c9ec44ccdab9bd772314e2bd2320c65a8d7717066a9cf715eed116935c9532348bc9c4495a630f74250a498712555ea95d8bb2252307120ea293a4d7aab172458fa44c89a24938a865914a8c24899bd76246a9cb4335569332d4e22644d1a3ca4c89abddab7)
(br 84
(br 152
(k 6 10 0x3dc4ed232de9eb58cb1be2f512469da9620d0a15f23378ab2dccf15667cec428de93328a727e57aeccf3dd1b5d19e9d93d8bce4498a8c8d7648d8a7b846c4d9f09)
(br 160
(k 6 11 0x1966f24c5ea2449ae4c221c9314f5b526f72af1338ca416e67b2e120deb9a68cb4ee732b0cb28d2644ca35582055a62a8c2b67f1367c7c5594e1e4ad18a5b9976155cb65456d13f8faaf13334e323)
(k 7 14 0x9da2ebb11741b1451b3cb71179e98acb1766799a5b9969da6a7101268f4a96cb323e234799da1d7633d174ed23628895e8cf45d23658678a355d5d7233c8ba4683146650cb518cf7ba346798a5b996794093b11e5b9969513b21276d356ba59e41e5262e4bd47d56212931272b67bdce351)))
(br 102
(k 5 6 0xe2a72629919f4114e558cf968f327126504f2b7)
(k 7 10 0x28289049abd8a811324f4f75c85d9c4468e25bd04f32d14a14e48e82975e8ab28d8a2827928d6e0a325cc3415c87922e5ba945388b9e55ec51ee51861a0ae503150a36783caee462e4bb2ac5d89756972cf9a87babc7baf445d23a8aec5e92b44d72cf4693548c57a6a7122667a2e52c51d464731099308af226ab428ad2bcf224c449842a9e48551d058a146891028d0e2409e56f09))))
(br 85
(br 72
(br 86
(k 6 10 0x27a669ee22691cd52705f29e47515d891a4e9376cfc42e22226a73b56e445768f1125392613d1718d76246bb0fa935e8889db3319b2344d8f1f)
(br 68
(k 6 9 0x6fa0aa4439ee53a2623ef744d52c7226216bea791714f2312688c4e7eb70950def796ae47b8f79687d25cf2bd)
(k 7 11 0x93126832dc48e7e1bc958faec3e90617a63a4cbb38896aed2a42c2a51f38b1cbd2a28aa8224d2796ae5ee49c8f89348e4e711722e5eea91175dadc91c2d9b4f16e5d93517b0b13f47d7665418f73b48b9dabb4a8931ee49af4fa19ac72dd4e33448d1747ea33711f8a88fd45ef411764cc6f7b94e45e172d5ccf44cd0b7b96e3dd7a4449313f5ba9d9a9b)))
(br 160
(br 84
(k 7 12 0x1c449ae4389464fd9b2315e2bd266789bb3c8897a1c55f5f7b8ed224388ee444ea91dce7f130a515f336286f23c47abd760cd99c459f170cd91889af95f48c7e2964b9e4f709325ce2cd296899ee52e12055448e373a88891c6ba66dfca60b93167f13172f71721c4b949b35e63141dcea30ae5471f)
(k 7 11 0xbb28c28cbb44c4c5cbdc1771344bf409728e3e8962825ca38fb1431546b98a85d9471717b13265fa611fa5e90922d8a26ec5518afb1cbd1394263ec57b8c518b1323ef74c857e2a3163ea318af75ca143f58e5d8fd2dc4de3e7ea5d7a44d1f3dccf2ed322dced33c47ea2bb569150a58bbf48b8bb214972be4628c973b43ba163f09629e447ce223eab9848f9c422cfa42add72cd))
(br 136
(k 5 8 0x5441c4b91e666cd09ec5d7667a164cdee3dc42b35732d)
(br 152
(k 6 10 0x22433d33898af7bc24499365c88d44bf462a1628d13678aba14af24deea90cacd0bb1764110a549769528e124cd9b2317a12642aeca310b49bdc85b35321fa85984f728c544e248d0b30b35732d)
(k 7 12 0x28c953dccd0bb4aa6ea911f6291f638931bd7a2ecbd96895176a391a246691245c51c7e7a2a48aa8c14d269eb364633451bf65ab922a1e45da5612669090bb2de46a912e54a1c3f69654a2a14b62977094564624c8b94b5669ebb969e47e8938a85ce528fd5cf3548bb10b4ed3279a66c71337eae65af722e3ce3e27e931731f9183de9e18cc71de3e9996b36a271)))))
(br 75
(br 145
(k 7 10 0x2bc6592a51865ccc38bb4f35115a42d8e0de91146995d81bd2a91112859e57a1bc30a54a35ccb4309222b4a92ecc504f9f522bd3c8bb2a2a093eb931547151761c58a2e4bb314f3122bd4a84fa3eb92ec8fb1547091765e97213eb92f4fa07144c7c2b4893fa4e38aec569730b4c87118e5ecb54ecd)
(k 7 12 0x2f4b92ce4e1dcc72cc48af63e9305c97a599bc28d72612663e13b51ae5ee9f0a75e85e95af70fecd4c895334544fd99bdd72cf05ea9c1c55ef733e56225411c45797a918fbcc2f4cd538f733532264a714e4caec4caf45eabd223dc2ccdf5f0c659c7c88b3d730b))
(k 7 10 0x16e5d8b72ed473f2bc3c830abd2a51d442ecf2176712b453cf4a348cb448867282af898b72a426cdebb0c5408ad1267d4889338abcf232c57cdd47150bb388612a457a3e96aed2a24c94a2abd18e5dc7cb08ed314f62528acacad49976af8988fb154709))))))
(br 92
(br 136
(br 125
(br 126
(k 5 8 0xbb3dc24dee66b3c539772b129518a3b3e2608f558b56793f3308b67c6dee89)
(k 7 11 0x894f9fc5593e8d05b28dda0da7958adc959622dd12851461464f9b56227ccf7b8a7aac899629133e6a05b48ac4cf5bcb4539564f8cf9aad41e52d588de156bb2c496a5624d5acf9a824cf2b10ad3cb3d6ecd1763782f91e37a25563b4f74f88b06f44aad9e2dc4fc4ccd12b66b3cb62b45a91b1564f8ad678df33a8bdc15a937b856a575167b34e2a9))
(br 130
(k 7 12 0x272a713ef70fe379214e4913347958828cab4594e9106f1e69ecd2d6521e45b25c6f153478deab16a9f7b824e9ecd1164fad59f27162678a7156cf42855abe8b1f494a9cb1488499e43cca449b3d9ab7)
(br 145
(k 4 5 0x4f442ccd3e857c2c66b3d6b03)
(k 7 11 0x12108914c770898d9bc51cdeaf923211074590737933544a67154bdc5599e0ae9c5564cd9ea92668fd45eeb515e2ccbd3787b9bd3e14f5f85845c0d2713d484f799bf499c2d9e2268945c9ea9c3f52719f0b4589f53845cccaba8f0b2ba92c9d4f37bdc459661ee66a2c6f99c1d562cc9f2ec49d0a379274fbdc9384793e792143dd16897eb3c598f7479075795767c2d6b2d))))
(br 144
(br 130
(k 7 10 0xb120f2913b5581be9f534ed26f70bd40e9e92b3c08b499e6521e59eb71265b8b748cde1565bc9441d5641d265ba2cf2c505592ead11e57c1e4a0de8b14e55a4440d1e8393b8da5c22d06154de0ab391173b3c93b42abe9f0b)
(k 7 12 0x2127949b3c53e0e54d5f84adc818c53b8a8c24f32325a2068b1dd07a386f13383bf53e109a9a070f6791f26707859e60ef5119e33d8b1b030ab52b678af53bce469716e57d277b9fa2829325b3354e0e20f4120e933f5e633c5d94f67aa4c53ce462669293383cb616ab))
(br 152
(br 90
(k 7 11 0x10a57952a70debb1da5d95e15eed2ec57a9cf617705334df1714641442b354e146669dd7611e57d4d4720a6f7b8f72bddaab2462a69dbdcee1faf757a7c1dd2d32c4291a7eabe2620465c9e0a1966f24f0524eed7b89a9dc18e4e7ea159acf1ee2ce5a117050def74b51e41440bdd3b4b59e20423e26829ee770f6ad10682c1d5f0b)
(br 130
(k 7 11 0x49cb71162a95f0b0932dc3b9bcaac50f722d172accf938cf2c56e53c57c5e1685024cab59d1ccf9396e45c2cccf4bdad078587ba8f272dc5b92345c39adcdec507747837c5d5f0b48cb458a464f99e1d4851c55633cf737848ca455b3d6e2f437d2c25d0258913390539bd6667cb616cd)
(br 70
(k 6 13 0x12343c7ea120bb3b5573f15f569fd0f27d2222c44bec29ccf5e88149c25521fa1c4772b6125d57c4c4b4fb7e867a2ccb54a54245475588784fc1df6914984f95691425da2145794e48cb6162bde6f7)
(br 85
(k 7 10 0x28ccd19a9912948eae5ea54565477b8859e693669c43dc29a0e93948859393d41e169115243cee162912a45894ecd5e94442922154850b142b1451ade122245d0eea30852bc9379bdd5219e7baa59b4109119ecd5b85192ac53ee4641c215228f20eaf0c26687742b3e172d)
(k 7 10 0x12345ccf0b15b858af4cb4f97614f17668cf13e53af4cb20e918f7a0a4d522a4a322e6793e891264fc1d06fb09f33e5279a160f340b36461461de1266c8ca23dc7b9bcf345491a1e214c5588f37bc247b9e6cda092712a2f46358c2441ebe67c2e5a97)))))
(br 132
(br 88
(k 6 11 0x1272917b1710613ead3c92f2319e0bb37c8c48a7ccf7d88193e1b49f388514b4c7234b8bd1846d2152d15e429c557351f62bd562accf12a4b541256795ec8d2ec514d4a494a8df6b7)
(br 160
(br 123
(k 6 8 0xab152cf1524f957471163b88b2be914685acc3371f64b9567154a4c4ad9e2a4af1dd1f55bb415ea994a56f3)
(br 137
(k 6 11 0x46956b70ab2d59e76cd42f5173cccf548ed5b867a1f6b46e6a1164fdad57afa245a91a3cc27e3eedaf9150c248aac7699eb59a88a9da8d2ad6ead11b468a957d6b2b)
(k 7 11 0x24c9f09347d3e24d1f558ed24d5e24cab12676a7ebe8d13e47d5627cab8b9294ade659d4d544a6db646a915212ea912e7755b1445d238a98a76adc2d62e3b4f395897077a69fc4f926a92dc25ceec59189327c4f89749956a90ab3bb1455ade96a3)))
(br 168
(k 7 11 0x3cc4883baaca22ed0f40c5c4b93e1dcad4ad032306f1ed2e2f48f9dd5648ced4f81ed5e55a456e2bca921eb314f4adf69f21e7749ca42dc8faae522bc579970f8b87698a97156a913e5b956911263d956bb91a540ee7993e972aca245c5da6e2de564dd2b40c8c5592624cb748ca4f248ccb2bd1f5aa8c1474b99657b3c768bda3aac54d1254c95b3e1e1fcafaa42357a911c5f69394894cdde6f7)
(k 6 11 0x11711a5acd49a8fb0a7a0e937da7c22d269a9faab051bed0fa590f4de26b7949294dde62d496c3e2e91))))
(br 88
(k 7 11 0x971124ac894b9b42986f1272dd3e5ebed120714f96685a5e0e2bc5ba2e1265ba7df6a32662f5f6978a9e4378fb4152625d0591a6a22e6f24c41df682a7cfe10796a5d05858930af5e9bd8a1033ca5afb5ba444ba0a415073f8ab25e161e56ecd)
(br 72
(br 168
(k 7 10 0x7702dbed2676a7c4f8fb5b88941d569504fa4df64189f14b2aa4d2e55a8c558cb1dd6acd083abd567985aa6ef37682be66a9aad0b0af5abccde27c9f8af1bd5231829abd16ab1163b88d54c3c3797a1c48d549074fbed26f7)
(br 160
(k 6 10 0x6f5bcb49cbdc1bd6ecd05d3dd3e2bc658f651a7caba38579969f7689cabc2bd1a8b25683a7c9f95e0a683a35eea9498fb25a57c156f5f)
(br 184
(k 7 12 0x2f4cd1ee66c3c65837926f77ebec0ee4f9169393857a4d8a2be16216af5b8b766c148b8ab27c5593e6f11624efb4fa4c37956b7449170934fa9e7a58c4f9169340d3383cb41e657a7c77378793dddab5)
(k 7 10 0x4faad1721eed1461e4f74fbec4fad42ae5a468cd5ad741e52629e9f7d87da7d1a0ee9f5a9ac31876abcf615f53558bd2467da5a631dd2648c5797b5324677378af0fb49cb47dbdd3e9709f14f230ee6f0ee27e0e9ca4e4e14e79a4d8a29c83a9eaf858a30fa45a4d0b29d6f05))))
(br 160
(br 84
(k 7 11 0x66cfc57e265199a8b2728a99a7914f3c99b5113e558ab3b8cf65bdc458ab4993f19a8b5442ae3e4997af7448cd14725ed63de7283d7c1f69f24cab126f3a59074ac559e7377bd44f2610799f693a888f12bafd8cafa2caf8989712b49b3c49bec4fad4ae8930a69722ebe14a932bcbd1e71fa8aadee71)
(k 6 12 0x44a8c7b8f709f2cd2e45d7d1a0de7722d8a5b8af1fc22e9e9bbdc3dcaf46d7cc52de2a790679dc9f3cc79945ee4144f9e44fbdebeb516ecd))
(br 56
(k 6 8 0x2acbb0ee7ea5a9724a769f6a911f448f395a0e3bad446857aacf29689baac4fbedfa14c6796354d570f17a1e526fb548ab27c1bd164fccc1bd164f88fced0b3ba0c478af4593ea5bcd6af7)
(k 7 12 0x1f6fd2a425dfa23d5221627cfe3edfa9721e7d956a93cd2c24df6418f312648d2d4fd2d2e23ea93f556a31fa5493e2566f679e685a1e0fe7e86f54a4df625b0b3f42266ea955bdc24cf29190796b34449663b93e1524fcac891dd462649f6688919e859dc41a563ba7deeb5)))))))))
(br 88
(br 132
(br 90
(br 91
(k 5 7 0x1ce5683a3c9b13628d0255c51abc4ac9ba3c0d3e7d0a34293f23c51b3e0689)
(k 7 10 0x2ac9f54c32c97408af40d3ecf0976790320671478af23c9f28cfa19e8f11733d464f9f6562aca31035192ecf4498c4294665851c5cf327d0640c1be2e4ad9e79b2d1e25c9f29c4ad9e81a3c45cf31e72b47b2ce247d0312e3cd4e1bd56bd14653891a8eae45d238f8975e94181b3d12a90cb5493e1f494a2e6f26e6587d2254f2307d4f89f91bed7a9b))
(br 125
(br 145
(k 7 11 0x5195218a5b8b7549beae32cfe32d8f5f15a5e98a5758e17a5f5acab27d52535773f04f91f036387f1524b98e6f6282255225d8a4d9bc9f5e8389e56f4f13659d5126c1e57ac54b88f27e8926c5ec6c4b94e479375732d52cf)
(k 6 11 0xa932c49825e6e9fdad075eaac27e0620ea95ed1c5e97632d52cf0cb12b034895227ca93cadc658afcdc499375ec3d561fc112a95ea7e8e071819e56e0e75732c3152e0c68da2552bd40d9f1d))
(br 85
(k 7 11 0x999ee97a9af48ba0e87aec42b3c5d99e7119e9b11e4a8af2468ba3cca24d1f449178389341c0e2af4199491a9e83a54896382990a8967830a4c9b09644c5fa9a257aa920e48d2e25421e851e6a6975e91f13679236949e626ca323e2e65136478831d4479125f3284497c2249b9bd44f32326eada9e54e0f0f08f24ce21e46f44847abca9a4cca2bcea29e83c3d0b415494112c899e6a0897919858ec5)
(k 7 13 0x18ec527c44b3cf314f47c38d1d8e2bd4f1511e75f3295f569127f0935385d44aa437a6d7a57caf0c694c7c57a3ebd12951a4c26eae6f6282265b3511e1cd12a90811e55e9697a9b292ab8af5495746d7ac567c8c2546598d761fd7a2f495b2d5224d8a26abb196a90a72bd0651b162e29ca3041af66a20d8a9709728e5644aa59e1f4ad1267111349a256f0f))))
(br 144
(br 130
(k 7 11 0x93b1c24e5285b343cadc4d90a4899a19a9b0853cadcfb411494899a15f0b0914d867d3e17493486909b2cb349194a9c20d2715f0b3145784d9fcaf799563924e31cb340e166fa38839f4ad2549b0ce7b947a7c9c48b142be8e3369f0b498a48c54889b66d7418b494889b42d1b66d3e4699)
(k 7 12 0x15f53ccf19f1b282264a932abc37871314ad4c949769e4889ee19453ab5e6838cf4d9236294915a83a647ba3ea785cb4265411e5265b99e0f29314e52b3c3eade522664676c3c132cd4d88394e33d332d858991e58a4a4f348c87857c8de683a6414688a0c8f329367995157e0f410f231471a0bb552ab))
(br 136
(br 90
(br 68
(k 6 10 0x51adc51b3c31882c9d9e858a35ba04858cf42d2e42d4e272a89bd36bd0a78b95644d2393839a9d1f246afa3e16c704d2accf7b84c4be47aac4ed174c67e872dc39b3df654646a9)
(k 7 9 0x13949c4794f0b11eb72523489f3ca6c4784f99efb2da16a90b742c4fa6cf227e5209f4dc145b936fb9c9f433cc74b93623c9f13e9b3c89f23c3dd4a970f29b948970de43a6c1e6667ba3c3351e53d2b26e3623c8326def5d1337b91b4ac8eccdf626c4fc868f91d455271))
(br 150
(k 7 10 0x839c9e4a710a1127f26cb7488418e253d3c9b669bc2cc42cbe89254669c4de48d0b33d4e9713642c71308859369113638b34de244388912cb354eab0e2448894899a22444a524ed173fa44cd9a88329c79335363344f95753cde910914f9e56efb)
(br 102
(k 7 11 0x8f26ce2a948c1371b136f75493911e2d88f13347d451b3dce2a93289b19e19e9b8da7e99aa448d334ace3511365488f26cb3393cbec137470799fd46460de3cadc3e94f279c86f2acb32468316e4da9e5305)
(k 7 10 0x9b16e22e9b1138b94f272dd23051ee428652248d8bb8ba44793f93614753e3691059489e56efb08e9c6a22668fa3671ae881d464620c6588f6799419666f71965b89b112972ac91a666567c6c8b9562259e19f1b2765b9e4b65047943ce427e5b328870ca9113e679411e50f1d448692364ccf24edef1d38d45f6a9))))
(br 90
(br 91
(k 5 7 0x96a7e890799f95e9b09fc0d0e1e43cc0d1ea913627e3ca3c38a6e0626d5e9f)
(k 7 11 0x65a3c678ab37a4652a241ee65418fa12ebd0a325d9f0344cd433d5e2965a196fb13f07a88a72649723c9f939c433caf15f235e82bd227d23c23d4a40cde8963c2c8f92d3795e1e42467926c0c5b4f893903a99bc8f8de4f95f235ea6c5e838a3d961cc870679e6cb38a3c819e691a0c81a267e20c9b23c6f106a513e4d91e6b08727d0644881996cd4dd1cf21e71f1124daf467b2deea9))
(br 102
(k 7 11 0x1270f2a90fab708926dee5052d4c94e9720e29c7d2ce1610647995521e71f24c54af536ab29e2244c94f230a7919bc1a449ca6a79e4fa933f853a9f2307f3e912a7a4e16264a709f3ca4c81a4e679bd362cc9f53c819bd6f05)
(br 84
(k 7 10 0x3cc8a9e4265ee546461ef5d45424c6f7b826a4e0f51a0aac20d0757824d33073c84194e932a64caac44b3def0f2821bc3fa4c47926b733cca127419f8ab33c930cabd19ecb7b84489338c74498a54193b27ccf08744ade0616e5299597390d24ecb752c54f2fb)
(br 138
(k 6 9 0x19e6d244c504d98a91a0a5c2265a1f4c224ebd31d22ab0bd31dee25c3898a4d8bb31cb7449b453c7f3158e164894fa465afb1366287d45e1e4b8c52dccf0c54baf449d965ba7df679)
(k 7 13 0x81c3c5b86398a5b9e6060ca63314b765bec31c3eaf45e8dac5499035bc1408f9398ac77d82f5f6891c4c54b823d8ec53489718e4d98a5bbed4a16354e1efb10f7da5c20efb4a844ed6fb44c9c31cbd2c837af51229c65bec6f4a9fc4a97a0de951568963c2c4a9962a6939bcfb5ea6c81853e466f82863a066f4b8879bc937db1482840ccb378b6950b69f7dadd232d))))))))
(br 84
(br 136
(br 125
(br 56
(k 7 9 0xa8cad1b0b594cfc2ad8e5456e5d8bb266b767a548d87f16e9f0f2cf9983a912cf3b67f1313f4996e4cd3f27e22c9b999d49f8952b48f26e675167b340debd498875acaf9bc5da3d564ec8daf53e27f1309b5e88f1128b5accd9ef7)
(k 7 10 0xbb1762ee2e6f0cb899da4ecbd7ba7c112bd0dec77b8771bc8ba3d76ab0cd4d889a2466a2d6a1568f5d88b4fc47bdc9565b3c1771737865c4d3e48ced2ed6e33526524a732c24e8e24c8f9fc4c4793656b359e5b22e2f53e266a73b499bdebe26644deec70831cd4ebd15611f138baee7e14c22d5181a66b72271b266f70895acfd9e87))
(k 7 10 0x8b93d8da9c8fa2e4fd6ebb3b48391f4495f1c53ef71334c6c656903266f70f74fd1e51c4d1227f1333432e66f738b3c27e4fd1313678874860e23c8348431d0e20cbb909642ecb5438874187723c6f1fa8789a244ee3e2262653e3614d0717a5758e8916a9b999c5eeab0678cb9099a610b733d2a32e42669bc11ecf66ad60723))
(br 144
(br 85
(k 7 10 0xbd08f995fb290c72dd22ed17af3137849071074996f099493b76c3c998c7315da16e9333c3b8cabb0cac518abd84c8c6789323cc224d2213231cde931234ed1ebb11ecf208f32ecb72c8919dc43d1f3ba8c24e1e2be2691a3c76a462653614641bb5233bc6ca983c9dd2549c1d8a47c47bdcfd1236291f76c6c5ea3ef31269985ea4ea62ec938e89379c1ce341)
(k 7 12 0x37926c52f4cb196cf08f5399ef317a2646f628cb1966f6785eb3de6769e467c6c658afa9d7a1962b4cbafaf59e0753cb3d8b0911b628424f240b3d96af1165383ca8cbb768f75042ecc532e82793b526038a4e13293b56e5050940c5ba12276cb4bca44ac951dcad3cbb59e5045d96e07962996990f32925276d352615e4fd969924c9767c26470f))
(br 160
(br 123
(k 6 12 0x5e96a9f147419363b883328c72f5120af9bc751f62822699a2d8a8524c62abd1f38aac2ae895a838aad8a4ad133b9265797a12932bec408e2b565b3c4cd5e3b8772bd8a5e853912bd0de67b2d6af3)
(br 137
(k 7 13 0x79aae9329c8f926c72ec2b69ab71150ca44af4cb5384ce7eb75d89f9ddda166539bc8727e3e2245199763197331da3b56e1dc873acfd9eb519e4dd5f94bec3888f33c59a4c4991e45b14ca2eccf0eb1f3b8bb33c1f7335b99e8527e57eae932ae9f93ebd2baaf91b57ceb1f44aac23d572d8e21dca6cfd578f8cf2c6abc8c14665d7563b6abe932563b8933895f2f512b7948ab12657adc57b3ddb0f)
(k 7 13 0x7da073710a5ec6c819e72b0b35599f1f1765982dc8e922acf31265d98b234190f388f312723658cb112246ab499c56e40c8ec1d2b157170ea1c47555c7c5e9268fc3d0f4b115314ab8ba460ab8ba46bb0abc8d6a55a1ecf156c54289bbec5b98b230a75b98b0f4988927ebb33e06156bb156c58f89327c204754b8815ab3d96a3)))
(br 152
(k 6 9 0x11712667913133dc127135b91367a2f0f05bc4d7a65bec6796e1c445922b7658cb1131343e2eb50bb468bb31467ad4cb5188d2c6a9a9611a93abca433ec6abd1e2723)
(br 168
(br 145
(k 6 9 0x2ecc520d49184cb17624d6e26493659c46288d144ab5d8936585591abb5ba541771f0f25ab2e9a18b0347c67b2e6ea3)
(k 7 11 0x17b171468bc7c2f65279bdc518cf08f1bccf65bcdee45c8b8a779af411ef77996ecb13e55c7e96b50bd20e93a98ed0e3295b89315a4495e4989365bdc4a53565a8d9e17a65d2ca38bc3c16f032f4cb208b596ebd40d1224ccf2dc4dd336796ecb38895a66b71262f53f4712b197337bb3e3afb))
(k 7 11 0x8b8f317a8fc5d12949da4544ce26ed4a56e18b473dc7bccc6595632d265b9474fccb38ca5f645c5599e314cf498715bca61e17676cfc9f92a5b1254696a4fd3317715329128104ca4d8a4a56e2acb74a85a96f471db3f899c64761))))))
(br 132
(br 72
(br 98
(k 6 10 0x41c44c2ecf2a39488316ea38bc3c26ca35bbec5796e09346ab4a711aaf898af2dd2a2dc2bcf649a5e422347b0ee932dd4723)
(br 91
(k 6 9 0x5ac5c4a8ab242bda3890af6a223444d7aab2a299a26b58baec469461c43891256c4ca391c54469f62424aaec895588714f135aca444d1a55857c4d6aed)
(k 7 10 0x7d92ead0f30973d91b235691f2bc9355b1c2ae2e26c1ec93234aba8ab646bb12e2ed1a08d49977235788912a4491b2312626deefb4f8f71133dcfa2a2bb24d5a8d094bdd1f44bf424b473cdee9b55af432dda0818baeced438768cb5397735176fd8982257aab3b4a99294adfa2f5362f41c4df2d46bcdeeb5)))
(br 98
(k 6 9 0x2345d9e42f59e03bb3cf32191a5c919234b92363a9c11b235da8c1e58e29625e4279498970ed8fa8c2c71f29690c8d2e793b88b12b314dc91c850aab)
(k 7 11 0xf733ea27696657b2c4684999e874844f99e79bdd2ebd0a744c53a5e46246a77d88f985130937ec8489a829b8c223e619cbdd56c71f6678b328e2e21447a0eaf31d5606598d5a791032f4af4aa344c52a51cd49b91aec5d99e3dc33cfdbec4d1248c89b3cf7089c8c82ed988f7196ed112fd408ed20640e26cf0cf65aec5dbdce2b5)))
(k 0 0 0x0)))))))
(br 124
(br 146
(br 86
(br 120
(br 98
(k 7 12 0x4394647d273b15623cafa5bcc1f4f229c7d57c8c458cb2bcfb2f2467996f032061f64705057adc6595ef3a592f7d879274479273f13f79abe462851f55c4c0a53ca8e92136519fd422de062ac46a6c4e87d3ca8e3e2ca818529e547370f74b11e4d879469472357c5c3cd5e2bce228e1d65e9321d522668fc8c8f8f357d1c3cd5e65887a4cbcf309)
(br 91
(k 6 10 0x13d2a444d0399a7445d520b6812444cca679b290345cab0a6794e8899e4919eaec51e4e51e269185594c8b9792f1674b8bc5493a5e3ee2225efb27eab8984ea8458d139fc4489abe2eed)
(k 7 12 0x84aa429a5a8491657838a12a949c5493891a2f1f4d931425529d0a92be265251f2be2eed2468b8af1f48b799051571353890a5f1108d2be9697c5ddac70ed91a3e0873e916f311f79a9c4bd0eeda1844de6a71098f9098aa4d52cb08fa1e2e2bd3f11391a3e4268e1965e9322e9fa3e97a1d52414990fb97a1c91a9e4465e222718faae86bb)))
(br 84
(br 125
(k 6 9 0x7521c9faf4cf18b1713f09e9967ecf99c4421d766293f678bb3b4c533e2f3922e4ed174783c9b53e21c50a759f152462f49fa3899aecc597881a359f09)
(k 7 10 0x2dc439ee126f79cc2c33d5e4853962c5c998b7579da45c544fcaf3deba8483cd8d093dc446da85abe2a444314afa0c5432d325e8f7455e7094b86597a6296e4994ced50c8c858ed10ec58b828d8b1742eba4c642082791429d16e49abc47cf24e9215055eed22e2a1d43ac2d150f357a7438b1612c9))
(br 78
(k 7 11 0x10349c4252185aec90b1496a12b718a13f035bbec4147984849c2c628c549c16429705dbdc79389216285b24cc7126b748aac21cab6392119e578ee59c556e19efb0ee459549bc858aa12622862a20733262af8491f4cc4babc40b1642c9)
(br 72
(k 7 12 0x85a847ba170523eab23e8590b7b91653cb433df682a4619e49a850548e162dc8fa6eab908af0ab5d94e40c7d9571167d0d272426794eb707f2ec5dcbd1f298af4594f0b96cf47d9238589391f89a6eab90bb45d85f498fe47d4e2dd0b578bb10e7f24ca71e65ec8d2e0c643b1ccb0bda5adc18d6e930facf50863c7c9316e63a9c504a78faec968c6cf5591722e45d6e8f10e89b3df715)
(k 7 11 0x2ac970bb2ae228d12e9922a242978598ac922a0cf858bb1270b82c84b94b88aae5566d14b416162ad76325da414295464bb24295425e8a53263eab6291104c9fc7563891a655f0b2ee5a2ec4b9770b20657a42c5848bb3ec1233ce86cb2dcfe3ec7da2d8aa10813f92162818cfe6294d2e2dcc542c5b94d5e31442e6eaf45b262a79)))))
(br 77
(br 80
(br 78
(k 7 11 0xf11277bc84485e647e470307f1671f2de8e314c979862bdca3919232bc5b97a639672d1671f978a392d97974f728d9f1507928e4e2a50640ca95783b6b667adde228c78bcc8ac8c3dc0d8b1724625e5a4b64219e4795f2d11f218282eaf50e22cc12f4c77b8a2b149791e57adcf30b)
(k 7 11 0x54cf367abc415033dc2be5b0b6396e0755797478bb58a79031e2a859d48ab3d5e05d414c651b3d6e21667c848589ec143a9759f2d19e90c544b92382a1625e2af75ea4443926858c77b99e24c858878bb1454e2e8595ecf2e8c57691133cc519e62a2c8abdd7aa91238287b1f443af6164450517b0b4987dc4496c2c468835ec159e2ba28a358ac1))
(br 98
(br 96
(k 6 8 0x4255d2bb0308d84a06fb1234be1248caf14691c7c51c0e2ef113a2355e28c08fa7c2d1aaf10b46ade0705)
(k 7 11 0xa91322acc954cc4548f282876aa48fa069d64c842943ccf2af8a8f33ec3cd5ec9207054e832e2e81b25528108baee7e4594922f1f40d3a4151715482a2e79a755e2bc45517a4a068f879a055e9d6491f0df230df1723eab29265a06b711f4687d297094eabcf2246a0c7c97a3e25f1f4ec244e9da48cf328e3f1722e79c0d52f1))
(br 56
(k 7 13 0x3c55e23e93559213c5da3c54a20aaf2ad3a2528a9b49d22a789213de22ed54b1c1174e9034ca364645ccf2232f7d88fb3c3794bb6c5c969174263e3b6232f78aec1e5e22128ba0af122e55a0a45d0578cb43ca0b034eadc78952152758585297457a362a244a976b2433d0b35a0a7b885d2cf7416523c445ccf78a54f74153ac110b6087baa5562a4c1275157d840e52c119e9f8cf1be4e81a760abd)
(br 74
(k 7 11 0x10b3b5925b9767905d96f05325029d1f627592a905d95e81c145ea065dc253a2ec40d3ab7156458cf37af65a910f32dd4e10f2f2dd175d99e25a57c5dda23ec919ebb2464ce122be2e81add3af10995d90b2068ba75924f48ba749788fca6466b788498bb5ed1d1128f1733df62bd030af4bd76678cf2daaf85cb4678f149d0337a760ac1)
(k 6 9 0x40e0ab74ea0490876abde2991053c4cb579055b894c1482d74559f7155ea447885595f0b3b52229281adc8191f78abd3ac914e8599e7b8f73ec8bbc6523c53ac1)))))
(br 149
(br 98
(br 120
(k 7 10 0x9322e126c197a8c97897a4c875481a6468f212aba066f4e849cbd4abb0f345d423cd96a7082a84cb5390940ccb54b3c25467a867a2042d8f29322aa53e90928e3d22e2062745226518933cc551a1ec829e6930a9205263dc8d3aaf)
(k 7 10 0x3ecc914e57a85130f315e6f48d4219651a8464943398baa4469f66481e547373ec2748d57c8d431513aa48b7818c957c248184eadcaf64836af45192681a760b2120651d5e5089791b097d8519234e50957a3484a760ac1))
(br 91
(k 7 10 0x22f3d06b2bd7b151832925a498912a491a5ac15386095e51cb59e45c81cdc8ac8d3aa11034553a2a5214551776b2421224ca38ad1d174f9099789130460a12a91422e92a9d67bec84884a5a50a4436b054e4a53a15ec15d85792d50a44578468de9536b0450a759f05)
(br 84
(k 7 11 0x3042129333d82fb3245397628a939e9094e9da4459ef10445dabb2f5f609327ccf4eb0425e9333d3a0f237c45dabb7899271212425152528aabd1a454ed2f5f6b91ee7698224d7a33cf399867b05e229c9d33d5ea1)
(k 7 12 0x50909454975c982f7172a7172bb33c7b94e33d2e4549d20aa75e8f733ca76089d5992f0df2333d76711e23dc78b3c7b97667a3478a7613350bb47a8e1768f8b890a2ab92f5e6082bdd224eaf43de424b62ab91eec14f84b5264ea8450a5cbb12d509764552d4bae4379e252c6f50b059f27))))
(br 158
(br 120
(br 98
(k 7 12 0x9d9e66796e57a844595e8d0d24ed163ba743cd23579f49fc14a3aae55e5e274abaa67e51c4ecfd49105420df2f1533f6596d1e73f4bd5e1436d0aebcd5e539567d8fc4c1bc5493a579191f798af2a59e2756f03)
(k 7 11 0x2acaf2744eb042eca733d3549d8240c2453b134156e25e918932dc87a3c4c4396e25d9f0354a5447d666089302aa4c9f89b045b52653b1ccf5484994ec728e67b064e4bd2340c97c4c28d9e33c3ba74ed48d0c89db420b13a3c9d6ea1))
(br 96
(k 7 12 0x1bc3dd5e3dd1f519f47b976b922e81b142e5765b97a2068357c2c274cf819478585bc0c9ca66819670b9b8b72ba5754e4ed0c81a2ec52525ec2e46a113a2dc50acc2475d52cfaaf85b2417b2f49d264f96e889278b889d0d9e4bccf0a15b94e275471762bec1649115e539065a24d2720caf5084f95e2165dcb4de8d5c8a30b9aeabc81a758b05)
(br 84
(k 7 10 0xed27593211f664a4214b15a0b14a088d11b1111b4191ae489a168b915a096347d271214e6a7170c52de2f030f24e85d579ef0b9b8794fc88ccc45e7e8327e45e5e44d9ec57d93f3dc55a2f3951427563bdd0646a1)
(br 72
(br 92
(k 6 10 0xab216c909198d13508f7558ab2857a3dd1b1522a8299e446468fa061574340e4e2471740d6e2aca707e174f61757647abe172d)
(k 7 11 0x20ab70935590b57b242bc7baae2abd0c99092717a25d770b20ab796a5422c9d8585393b2723f0b6383f8ea6331d5e33c7f0cf4b93e55867c0d1544d27270935599f0b5e8a733c3cc5467849d9f1719f0b969471562b4925a4b49dae8cf27cab330774e87767881a26cb3fabd6ea1))
(br 78
(k 7 11 0x57b145b91f2bd8b21064adcfa45d03454498bb3b95f414858a8113319e37a467f5e9662f44ccdeb393834af482acc3dabc47d8e5997a538582ae467d9dc559552112f33df61ecab91d158a45c5799f032065e93752c3c9bd663bc54898918f3498ba07452168ba2681c856ea1)
(k 6 8 0x314c90a3558316827d4bae4315ee2dcc5518f749c59c2cc54b846b1420cb32e9ef0b57a848591a193214a857a0429593216288a98f2725a2bd2163c2c3f9da22a7f57adc40e6e2bcbd8ab154279))))))
(br 167
(br 130
(k 7 11 0xc12756f230b92f49d0dec193b3cf709720691abe1228446abde216e2465357a35822bcbd24ea723cf716e7b9dd3ac517a24416f5d3e8daaf2f6422cc2aae4bd16e2ad7a910c236830a0d2219262d746d2f482af848b72ccbd15e5996e5e8af2ccb72f612774e8a72bc5988357a3450882bd275830b)
(br 123
(k 4 6 0x679378a8bd3ce16a124e4d4c584a223ce16ab)
(br 144
(k 6 12 0x18ac90c5648c578c5478c4419e55a75425e8ed16ef188c9c8a93a7686793a2acc912af176d4cb35b8ab2ce4e2ac5e9423ba0d8b17115316760a578992c58b85dbc59f030ab2bd22156774e9db0b)
(br 151
(k 7 11 0x18af14b52725a1424bcb45796ef176c440e3235d99e2468f9c4325525ba553a23e989832323ec90af468ab9dd3af162c243152e176a90774eb15e215ec56489125c4bcb462a2c6397a5996e9d0cf2998aaf508970af548af62bc42bd8ac9358bb17b2717a50aa424caf2f4e224d42b712e156774e891db55ec53cc54798af26457af4848bd3c93aab919093045995e8d15eed0af3ba75930b)
(k 7 10 0x1c478b16470927617b277985dd0cb717a2f6065b4eec591c545b92d5d850aa459add3a768a114a579568d0d69d62c5c3151a4e97a488c9608b7304bd50c2c848b79690b3b42ae2f2d22ef10b79690b4b49d2f61323b382ecc527647090b72bde20b757bc4c116e9d40c5c3b5524ea1260c2e9695)))))
(br 176
(br 50
(k 6 10 0x172549826d2f4529522e4c13e88fb05094685bb048484b89755bdd72a95e9845c97a0f750d744262642deebd549352462f60b0b60ca45b84b9b48d5c8859f48d2dd4254c542e4a18a9e2ed)
(br 59
(br 98
(k 7 11 0x15215f0b40d3a1972f47e12c9127296f358e5e1e72f8488314b57bcc558af47e96a38b82756f1747e06f104697b2f8488d285e22358214681c5c7bc9c57a5e47a130b4ec1428e2e14617aa9a9c265efb0275468290540d1c40aaeb3bdd5e424f71824253b059f87bc2454a130b17b159785594c84a54266132f12e8abdc3c4fa769924ea8e3f23)
(br 133
(k 6 9 0x31c2ad72bb0b955932af11a76aa41c4a155a744249d8f9151429d97af4309da25447a26a14eb245e830ae4bd848bb2dc7b2f44a95738c253b05)
(k 7 12 0x798fd2c5e93a4fddb130bb7d9932f3dc4e87ba74aaa109d919e295246b909d296af33c678f176cfe263ee5e2ec5492a50b3c285e2ed1922bd42285e29d8b84ea544993b2914297c5646b703691a76aa4c12762619278c7e0735192609e25d9057b8fb3c62a11378c7cf71f6788f150c553b27)))
(br 98
(k 7 11 0x5493ac927e17a972ae3e4fd1747d462f48aaaca17b8bd23e5ec241e57b1597c8c9792f2971f8a851c7c20d3a46abca5a5e27546a18b92128e06f128e9d8a38b8a39f99e97bec264fa14257b051a5e8a39038b9039392340e7e7b27e9da46a72f53b05)
(br 80
(k 7 11 0x2dc67c2d8233d0b2de2a7d11f42ccf4a55220a9322682b3d8228c67a2caf8aa34454f247ccf0fe67add824cc8354af42bde22bc9f9ee5797552ed25e899ee454a0a7e21caba5c7cf7bd8c719ec12ce4e2cd0528e9fc4ca495f17267035b83c9ef3717b23416169d)
(k 7 11 0x29d266d11649bb457976991e22a4f176a945b976578af60a342ad52bd1765b95e5e8f113f5ec154e415669d15e3c54a3b5325e90b33cf71f729608c12ccaf192b74e9f41f46d2362a0fa3697a97146b723612235822f4444937697afb0daab1da3592389a3552b9)))))
(br 78
(k 7 9 0x324c10f264a0ab71f6122b73060a305920d2a90c234adde29508d1e6462f481add271665796e5ec2e0a2ccb716e790bb246b7a4a55e27120615e788afa5c5d6e25f1540c5596681c7e863c64e23d0548e16a1)
(k 7 12 0x788c13de4e1731520af733cfe45450b3d6e324a1859f42eccf2bb1f42cf7548679ef053ed821831f22e97a3ebb33de22e4a0aa47ba8450bc62a8d11115f0b54905608f742cfb217058484f95e7da443c9eea18aaf448d5e7b8c9908b91665b90b57a847b95ea98a8bb226b72268b24689abde2ed))))))))
(br 152
(br 80
(br 126
(k 7 12 0x51cf7076ae4c77bc440ab63a6495849d5e7a2a4b72be8f4162831d57417b91109dafadd479981573327e4ecf6beb71ee8fbcc20a9f458b74e829bc53957d1d4e22cb74dc2bd8a27e91274378f63b8feaf5bbc5db1329697844a74af899270cab931dee4cc31e7aa71ee5bbb65a2bc6395e990c7af95e16727a7a9e0b0b)
(br 120
(k 7 10 0x31418e5bcb49d53c8c63899a749992d27546cf14d908739792f51bb56e13b0510e828652dd474d24229b210bb4551bb58b1712614e5353b295b93d1f68badd9e24c20b6b6796e27646a70a74194d51c5d8b0f079a355e568ad07f4fabdda29c23e51e7f3d53a34ad638fb29c9ea669d0432167e1ec7710a7f578774ebb56e3cc5bccc275122be5656c5c2765631c8b2767aa71161ecb72acad57bb58b13)
(br 84
(br 162
(k 7 11 0x33c256959993d53851cdc51c8d8a3ed3328d9f1724625e6f94923147176284598c9328d9f0f1162dc8b9561bc7f1cd6f334e88b96f331965ba4687cf54e0babd12f37cac318cb37cf58a24c871bc7727a5ecfc9d0fe55abd9f1322e458832bc8b2791722d7a48d0f21e8b2bd4f0b)
(k 7 11 0x43c8790f8bb1417aa791a2622ca78590b878c548c57c3e2e226cf7dcf4536662473329e1642ca78784e8b78789d91cf62f2108718aa38b937898c518a8b2bc89a761e15e9fc7c64a46f709d649f691c5c4194f0b09d999ee29d179189d196cf7dc4c7b9162f506196c91ef23628f71665d57c3e7b5d))
(br 78
(k 7 12 0x29e470b45c28d8b0f1335e9335b86f62c4c3dd058585b98a67a8c67a172f4162e0be8916e7789e0424f1719f0f0a7af99e50e671319e97c2d7a44d1743d236292f42d0f414378f63990e4a9663b4ef135b98433cb78793d26c428e6b749e2e45c4adac5ba3e172d0cf49cb73154e18a5ba9e1e4cca716e53a3e162dc5b9eca718a5b9844cd6e7320a87862a9e47278b899cf487d345bbb62721)
(br 72
(k 7 11 0x24d16ad1058599ebd22410f5ea2c8992aaf859ee1bc87a2c44d6efb678c72dd4f3d10b16f0f9e857b249f93742d1357adddb21049d6eed24ecf0c6a18c791a4ef78891f246f72865bb3e1e24e5ba9c9393328d6ecf24e12b335bbb62e15e9b8b97bccc37875225925bc5c2ac9363a9c255725bbb6172d)
(k 7 11 0x10b44c8990f48def5d15f4d03dabe162bdee43c8b9f6b767899c4d0f15f176282cd1acb0ab8590546b1c57a1ec52dd4f3d1170f72bd4f231925bc3e7a246af15f1315f0b76c84828c79e90f445ee679da45d3648c7bc447b99f0fa1867ae4b393899946cf22eed5b8b72e45998e65063579ec3dc1bd573d63a9e172d))))))
(br 86
(br 120
(k 7 10 0x2456f1744c63889a1e935b84fe7b1343d96a714e51d05848932ac7da12b789853cf61e07f2d96f2d15146abe2ebb2461c4a78784fde68b8989704b9b52625d9689848a30e24091aaf8bb14314a98994748e124844db362f1f0939783198b2f8f8bb28d1f25e51abe2e2dc5b8c597a4d1f1462dd22cb07f4f98a5babe26ed)
(br 100
(k 7 11 0x10b3a98a8b10b43c39c5ea23b6429d22687865859f623e9d15e65b162ea909b8587715651c7d3a44cf70933fc2d167db34398ed3154625e7b9c52e2a248cf33fbdc578389ec754bc2c1563190e8fa5ce2c53692f42c4990e126cb798eaf710ec554854abc54c7d3b09)
(br 85
(k 7 11 0x2e4629262eca35c844e23351ef2d4487ba0a89314db0920a2de5a415329d0a2116513a88b38838a4d32cd0934583de5a33e0a71a88fb22ca79e909414415174464e3dc8785899c256f2d44891926bb08bcfcbb96add3a11384c4445a4dda91)
(br 75
(k 7 10 0x48bb466a643cd1f538b331cf319b1f4ccb43ee7266a5b1114e4c89113a66a64fb918498f742cc591a6643051114393547c2666b2f498cd24c7b92699918b929c2e52699858a926afb1269967c3c24d0b0c61dc639ab3e1e2ed0b3dc244c64cbb64617667d1d1f09f3cd23af8f3a1bdc3a93a19ef744c2e5a43c90c2ca38c57b85e9126d1129185c8e0b09)
(k 7 11 0xbb16ecf222ed1770927a5d84793e49c4d0967aa45b9265d91744d1167b348997231cbb2648248d0b147171770f1ee5399e5dc1432d2d5d887c2d1631d2d53cf4658c72ee12445f6ed48853abc4cbdd0927a26517a882dc932ad361233c9b94f0b2271f3dc3dcaf538f742d173daec3c6790f44467a73139ebed528d)))))
(br 98
(br 120
(k 7 11 0x2348b8a29d04f52a3b9a53aab1171171346abc3786f26e2e2268ba756e25c828c722e268d2754e0cf53c3c768933cd4e1e6a795c4c26d1a5353b1757a042128ba8c9d5b897c251f08b3693b0f1db17037b1c97a2d2628c49b1c9d8fc4d568913a4bc658aecd4859dcf51633d4e274af15e3cd968b13d499e6a78992344d1f24697a761214657d362ea9)
(br 100
(k 6 8 0x1da9515e45ced90a1438828a8c857683dce2af46c24212952887324284a156e4ac772055e9d0cb1c6128b90915f454e913196578af4ec5e9a42c1968145c4c8f95e65c5e7aa9)
(br 130
(k 6 9 0x2657b090c222709448af226a7408770debd10b44d275592e934cbf4424ee5445d8b72cabb30c257a22ebb22eaf15ea7408931dc9192b378895daf5329d)
(br 135
(k 7 11 0xab45ca6a9d724c8995e8bd0a746a04999ca140caa34491f0a63babd1a0a28912330a657b0912655849aacca45e9a5754119649a2e7a25e6f06f4b957230e242482935eaa45e8bda88a92f6124f42dcbd30953451522f5121c4ef09a08af2f5514251a9d)
(k 7 12 0x152af2745c9522653a265da5ec2444d5e4e91f0eeaf2262665ebd84a344e90e7b8f7486464844cbf44991e45aa47e94154cf45e9522825ed153a14442d3345994279265ed05fa898984492390a1491a74a0a46a98b854a6caa91f2f51a890ed8f8a92257a6523e1faa91263b50a5ea26274104bbdca3448655491f4693a13c955e91315ef723ea312e5790a9576c8e12ab)))))
(br 92
(br 102
(br 130
(k 6 8 0x6f07ea64c21fa9348ca42ca85558930de46af4aa9168553b3c112a72665a45c24e434f45c2c4c94ef7)
(br 135
(k 6 9 0x13d11a24e522ae3e2ad9e670cf8fa5245e7b3f16e1bc234b759a9e7a48e3e29c9985cb44c8ab24d4ef7)
(k 7 13 0xf717a29d419e8a72f43794f1f13d939fa933b4ca1c44190a4c984eeab1764fccb7684997b3f67bec7b84696f8176b248f8ed93848c9ca97b876c9e5a3dc968a99ea9c46956ed91855bdd9225acf11a4b56eed7dc444f94e08553994539bdf6214cf3b45d99e76d3c5e859cb50b3d25a77558ed64c5c3dd4e29c67cb52e0ed328bda7d44f711147ddb2307767a3f2d5588b25c498ed48aad930b)))
(br 84
(k 7 11 0x10b17b0922e14f455790b7b8bb2bb13254f784a3444d9e23f0945c7e97b13449092660ca9384bf5ee28cf7918bb33ca33de82ab1172dcaba69451767a1757a29d1706f8b91353917451766788b35857a9c8b89849a9c8b7bd745b8bb33e5e29acf899ef0946c3c45d112230919f1346844c4d7afb)
(br 126
(k 7 9 0xa3c7c33def1123e678ee4491f14ecf9ec2c51a262449528cca0de76926657b87bc2d1f08f995231344844c452747c3b47323e894a88f7bc2e5aab0a7c2d3224f0b15f1353849a1442984859475da2457ca61305)
(br 132
(k 7 12 0x2aa329934d09f7b8cf5b8bb1263d99e9715e33d2e7715650d2e8985cb45b848aac9684c984910d64890a8982a5e16bd097cd6464b616244f728c2deaa2de5a955584ba042ae963987f42d2e9164bb45589e1ee4d428919666b255052225599e42d262acf333c93b99114491f50e56f74b83baac3aa1576214931e6f741413deeab15e77176535557b92982d3c0bd2be536d82a5a3252d76cad228d)
(k 7 12 0x216953dca31ee4f546310ab15685a9dee7128648ccf2de1e8b82be0b6b8598410b2dd4f0f22ec99e829ccf87d0c8b94f0b9689386185a5d7a2ad0f17b0b1945ba2e1329785cb440a16c936c848590f3291764a0a1da9528c50c55c9cdef70f791c142253d5588f9ee9929e465b94367c3c51a4233e0a3267b170ab2dcca29d1245ced2bca79ec2e5a91)))))
(br 68
(br 94
(br 130
(k 7 12 0x42cbb17625e1739216fd156911f63788b598cf4f90b2173927e33d0b9698493a2e91d454ecd037a468d1168bc2c558deb71765ba172d3f4c23f52243c5b8df1713e5dc8ea29d0ab156b73089f2ad2248ccf09394a470b4b8cf42c9110b2dd4e559842dc6f16e61268b74aa757709)
(br 150
(k 6 12 0x9d1478fa168b85da761e87212297095d8ab28e9999e87a1684a5d0a27cab4884bc2c55c5c1ed765bc3d3a951764e9f619e29e3e978588ba4685a9c85acc29ccf37ade1ecd)
(k 7 12 0x852a248c88867cfe26fb1170faeaa44692343ea29d21613f538b74ec4df627ea716e9d87b34424ab918a9425f62149d2a437b361e43c55c2c21887cbc879f71345aa445df642e1ecdaa88ba1e2de269d129978fb2ae26a90a92de261bccf87b368221e14f2343c53c2ccecd04aa5c29cab898b74aaecc216e872da28e67db4a71354c2489a464391348c5bc3d9a9d46d144263e09f1f06fafd0626fd)))
(br 91
(k 7 11 0x10f12f4ac5c33e1e8bbec93166458ee12b1743e5a1e282c4d170b353c3d966f0cf4991765a348ba1232e1e116444cb3d33484a35f621e23626931455d67a7e90946c45560ab89a4c89b2de2a90cd8291748d137895645cf12af051e233d46ab4290f247050ee8d0a38b8852ee1eab96a748989d3361613f275e31309ea465a65c5ddac9)
(br 93
(k 7 12 0x3c447ccb78a3491838c8e1e12ca38b8872ce0a24c5512a8585cb48595624de21270b82bf43deaa788a0aac438bafb09389bc67a57488a1c8b8cb7d95485bdc48d1742cab1477da1e23094687bc4cf17eaa421df68b9662548fa1c85859cb62e6f53b347891743c45de31f4382568bbc63e811e2419dd9e07787cd523558fd3c47ec14a0a0a852462ce1e4f4fd78c7c42d176385320cee59cb4de9d)
(k 7 11 0x1064252665a3466bec8b91f32c21e7a7ea4e26f11fa27a7ea131f5493a47c76a750e1da96c248fa26fd2748891184aa5ee1ee246166d10b2172d4891378bb44d91385a7592ab11f13b13559137888d11787aa5963b4f16484f9e6828ed64c4c829930b0ed11b1f27c6f78896bb496c7d93170938586f8bc3d9ab3))))
(br 100
(k 6 10 0x4cd09096c5d9b0b15266a4c3ba1647d369d07126e4610b093c438b362626e2e50e16ed0a90ce45b36162142d90a85a26cd76acc13645e57334e88489d7889366c4c65c5ddab7)
(br 84
(k 6 12 0x216b708babd0913a9eaad7627484a356e66c8c19e8d65899212ab14e0db515155e536128d5d93d274536128d5b99b0f13d5388b6793a4450927576fb28a4e867a46a73ec0dea75bc4e7a32dfaf1)
(br 76
(k 5 9 0x53af44695633de2af1fa7d9061092be1f353b48586357c8d1a33442bb4428859691f7e99556bb)
(k 7 11 0x26e0a26de2bb0af828b316de2b71da8ba1e45de245c9d7d88bbc5660f14ebed6ecd043a749eaac7d9e225a852bd56ed10e23d56a75d83291743e5a4ebec1db2d8b9172bc772465b4ebc41371743e5a4cc33cf4bb2ca9eb3c49d0b45e5aed4285b2bd3aab5b90f3ec45e1e7dd544b8cf7d90b2ed572d0b7678ab2dd7619e6f4ec157a91)))))))))
(br 125
(br 98
(br 138
(k 7 13 0x51d2345e7a0b991a5c5596e9d82845adca90a99ea9c43aac2749b5d89b5bc0c1c484d053a54af45598e4593d10e554ea86be6f0891dca132c9bc0d6e143051422dca381d7e4629ca324c879d882c8ca4942a309d5b947038b9fc4f445c4c50a8d6e21c18d425590ea39d8658b750a8e2f0f1425c9372acad3c8870baa12661c49b16e93959e53a21c539973d44d52cf)
(br 132
(k 5 8 0x33d294bc448ad97c4c4fd468989d1275732ca0af53597838d4494b060b23)
(k 7 12 0x116a912fa8a74558bb29ccf95bc4388b75088733c50cf4389432f5480eea35bd2c769972f12f4989d5bcf5e209340d6f4d12624d035bcf583290bd40ce2508659c4769459ea85522dca312328e7aa127b03608a314551a850378c5c055126cb9ea855213a5495f43d2f50cf42a4c722c9d9e9da8978831d4281cf582196a99ac4c9184e5433d273172ba2367228ca72849d9ec8d8305)))
(br 92
(br 138
(k 7 10 0x5599e3b4bd2b5536114e2469f3f92b67a4e5d87d2b45e895adcfb4948c1444888a7e56184329b41fc9f9186528656edb08631027f126a956a8c9aa5a29f2d8884799f4b24e91a6e6fa8849a452b1265b94689a4867a5c6724e2be8f33e575107f0df5f5b95667a2ec2cd)
(k 7 11 0xab2dd131260fa935188789f5b612934895d2f55244d0522682a4d832922666a0a4a52d8b9054b48499b3512a66d4494aa5264150921e8bcb44d59a3365b1155aec40e6a5465a4be524a460a5e669495bcb62e0a99aa5b2f25e4ae6a96b362222284cbc54983290ad5499b3589b3c2de2245d134d412667a2e5ea8889c8d2fa2c4552584cb43c87cb49fa5e99a5696c459aed))
(br 86
(br 158
(k 7 12 0x912745494166a5b0f0a119e53a465b1727266c4c669524ec3c85bcdd13afa6703408cf2065e99f1325a49a9c45e1e1059ecb488b731c99abe67cdc5ba1e3f93e67c4c48cfe67b2d431517624699b2e2a26cc719633d4f2d22e33d9715488cf25687122ae8cb2aa2b33548b18b2912a45d887679e4c966c4431c97b2c18d6e5584acbd0ebb0ab2dd2254a9e2224c89b1cc922296adca7a1e4fb2e2af1)
(k 7 13 0x27267c14ed2228993a22289b3d9b35113499274cd232073744d8e13b0311e1272b87a1c4ec148883ccde06cd15f81943135b8a75e83ca7d1713f236581c4f32b0a3aa62644ccb3c99b3367c542a29109189cd4122cb91c251103c9232f888b75462e87cb57626a96b345465a8ba269112f44d222465b116789144c4e55216f2f78c45db55))
(br 80
(br 158
(br 91
(k 7 11 0x33c88bc43f91333849a7cf3150fe45d0f769265390324c87a2e6367cb44b5da24ca7878f14b4fea308b92665b3c33cba24d7b153caa48784fc4c9328d4e1270f207170f71367b04b09270fea319f038b8f18792989889a0651a24a389b1eebe8b974afc8e2a9d)
(k 6 8 0xa909d5594ec70798a849c54cf48843a348a99e9b4e824e274510e67c4448e2624e9333cf31554af426cde252a909f89c9d2622e7b20a9f2a54e2a488a6d9ec1))
(k 6 10 0x11513ac713a13e2447967d0d278aaf413f139499ec11da1471796929608a5bc5451472d44c33e07054e829d3e5d16382a267d1131f59ebd28c37879678cf2254f26d2b40891db5273ba762ab7))
(br 74
(br 158
(k 7 11 0x21f2d09d4b61e2442ecb72f5230513a818bd444a56e13ab789bc410e895483cbb4489523cb3d9a244cd5e85b96c5492f788ce96a1d7664c444d87d5b89b2dd3a21e82a4c2f91e44d1145cfe0c66b87add762dc9fc8c45cfe4f91122e852f56e6521e1ce2e6f538b729281c4c40d6f174459ec1)
(k 7 10 0x20a668cf48a22bd109978be6789ac45093894f3f8cf4daec4e99a274cd4092d44c5dc2496a530548829d132d44d0978867b3466bb622b719e5d96e212712de5609d4a56ebb16ecf3b867d452913b0944536c1))
(br 94
(k 6 10 0x4be46378a72756ecd0a92dc7d8aa5a16ea929d9a4549f2744e99aa72a49b99643d4eb7a89844d86f548cb22a66c4d6e9116e428f22dd220f2872455311)
(br 91
(k 7 10 0x28c4b55685196889e4538651e5969111332d22c919653a268b86322c8128e918ab348aa2611713499172671522b370f2459e3138188b1373c6531345d156592b48c3c85546a1e22a912d144f14288ba2b4944cee10c82a2ca30f3492c3373c4334a24092278c4e069d)
(k 6 10 0x9f21e2a88903444cb8b91329253a271155b1c1969798c66a5b172ac8ba7e87a5e8752889d5c8aa2e418cf89c0c4991367a2ecb15667844cf25d22e8d43c455241481c5c97a1c3baac89b3d3abb))))))))
(br 137
(br 86
(br 120
(k 7 11 0x4244853b3347c4254182b142bd926598a18d6e5584f96f5f2ac5bd2622192a90e2b790bb424c5095ec711a24d52cb14265845cdd5eb7b088f87d29e46c52dc459db27a4c5446a4e31caf6284dd0f4bd97150aa1e6af3eb151619a890cb5ba444996ea95385ba44155965bc45db3d)
(br 80
(k 6 9 0x1129e953390b70cf95aa5daaa84e926679da919ec842dd3a5784e95f379982be5f3709327e4e97d046490b9bccd1619ea916e3cd25db15)
(br 100
(k 6 10 0x274c515ea4c5424c9d66862a1721126cd2931545ccc31643170205536190bb43b6c242ced316ab09)
(k 7 10 0x8b8ad050922a2de42ed1398b82ecb740923158492709d678cb2bd278aadc84b1683050ed0af76c3c76c45522ed3511fa08edb0c3c48c161215e3ca0419e5dd84f22bd2354d0415f4122ca79ea462a8d1355262a2ec790e29d336822e4bd0a35cc7e4226b093362245c53ae4c70b733509318b745a4c769394867b112165ba122de2a425764248b49af522ab))))
(br 98
(br 158
(br 120
(k 7 9 0x2a4af09d5b9573302c9029357844b1d567d0cb5492f27e97bcd5e0d29d2bd6e2bc348f3492849793a3ea25568b0b718c8b5195625e932ad522349522d2157bb45793a1e7474598e48c8705b3ea4cb7608935491f2bcaf89d82c8c9fadcaf95e8fbcd02a7)
(k 7 12 0x11228c9d102c715e2bc8517ab930a2e2a082c922aae8aaab54d045144588b65d75524dc31c9d2be2e2e51653c15fa19ea931ca0ccc47d8ea728e3ccabafa1e504cb97a2e2aa119e15eed3c85797ab9558ed274a913a51c7c45d52cb07d45d4a22e855cabd9245ced15245dfab90fd57a95432123e29e1e12a46abd03828518f71709d2345d24e0a8b0f6208ca91a1e24efd82a9d42c1))
(br 149
(k 7 10 0xaf16d57b04849da049abe12c146c3c15efd2768240caf60c142051e4856e5189ca9a7ed055ec928a5b672909338a9392ab2111e978a94e55f417e9daa111e43c7990949a3d461da935d853552935249c9e64e6ae27692a1152cb539233cca3d0446c249cc5d5ef1)
(br 68
(k 7 10 0x14a2154610e5baf53a3b4bd548a92749309d3b4fdb9a1416f3f47ee62760abd55d041daa99486394645bf6724cc5ea2e2aa12121275d3b65224ccba088d3f49d5d8459da23612a310922e929d5b89798e45a7e930ed94a72a10fa4cc8b7e93a76d248ba7e63c7d56f1)
(k 6 8 0x9ba7f211526090f45ca460cd44e54a548a740d823f4f1304a9a092915245ce5436d050ce535609397888fb1c8b2a4fda081166d5cd342ac9322e669fbf64355))))
(br 92
(br 158
(br 96
(k 5 7 0x1fb050fa42d168d09f7b88b4cd261f59e27d0b2dcfd2a54ea1)
(br 144
(k 7 11 0xcf0cd3e90b3f4b7428615491f4447a2548524c889269122cca093669f457e4e33d6e850932095f3a8c2a90ca91a0aac4994e42ca3bf55e19f2742c4986f6794eb728efd4887f1564fbdc45a66930f72bcdecf29d52a11ee15f0b99a2ec9)
(k 7 11 0x14215641d0450935a0abcc229c4194227d5615e7f156b75e89f2bca71564f95e8b46d052315055a2d4210aaf22e76a45922bc4994ea10a7b8a460afd1225385ea9e1e17a8d26a429844fe471109f4fc7e91558455167bd047bc4592cd0f72be82516221262bd6e2bd9f4187822caf15e61ae8f72bc8b8ad04a0c45562be93d7491c44fd14e24c6f43d160c66797b5d11633def7ba0c5542a9)))
(br 176
(br 130
(k 6 8 0x33d0b027cc2cd67d043092760861132c166ca4668fa3094e578850e240b3466893d04fa614587d2361315)
(br 100
(k 4 7 0x109498c244bf444b342be122ad9aed)
(k 7 10 0x1094a44fcaf5499aed15f151154a4ed91876cd494a3526304ed4556e29c30652252af848af8aa359f0f061908c1949da2caa3a9c937e8fd3b4184faaf2a62aa10653697a2bc76a8e2a12a44adc679265da361222aaf7e8933f44490950526bd19e498a18a8bd11e6d3091117b4144d74308e2444da2abb55214e1c527150e288bb448e429a83dc8b3ec5535a09859aab)))
(k 7 12 0x2442462a66d04454ed919153f656a109ba5691122bd8a84ae2ab742e122dd9a7ec143b48a8ab27d12917e9153dced66b241fb11978cf3b66a2a487a44c1948a94243b6127ea444264711449115043f67f210fd90ccc2ad5215260a1290d7d6e85ca44fd5647c66bb5925ae1f35b98a90a16790976adc5059a445354a582446128d0ed64bf65755)))
(br 80
(br 158
(br 91
(k 7 12 0xa38fa9d10f57caf121af9be2a7f24c32d223eb3c1bd523f92f4990325eb34e99f330af4a5332be57c853a4e42bcf651cdc489524eaad9f171224dd23548f1244ce28a7ea431710f5190f39cac3783ed7e1eb34e9370fb2307b9bb3c5989f398bd0fe42a7cf75f43d82a703ba8e9190897bc41deba91338489532107fa3bc4f24a4214c226ecb3fc855eed)
(br 96
(k 6 9 0x10b13a67c5c4e9268b15e0f6af7b93a3cc873f90f17c28cf31fa8e7f4999e7d10e4f9392bf230cf93c161627c931a55212693c15faa7)
(br 94
(k 6 8 0x8b2167922e9992742e4257d271273312643d5f3fa2e2a9126622ca7217338a92742e429d26624ca70f7a0a66ab298a0a669322d96a9)
(k 7 10 0x438935484f8f353bc445cde4f89ba826f67aa429e2e29de6fd57b2c276163b49122c45a75fa5988a93b0b10a4ebf55e3dc40ccd1715eed54b2442d178f915116fd2765e25ef345c379170b5784ec9c8f9417bbf499a3e45c8b57c2d5628eaf4bc274de85ccc14d3b175483f5964edbc57bcc9327c8591f7eaad4ec7))))
(br 170
(k 7 12 0x1212be165b9827d094b3d828d08599f4554982bd0fa3dc9cc7ca39833330912fd1e254bb46092953499af4ed54853ca421ea930652cf0f194bb56e16e5e98e57ce6163dc53a731f22e32430adc9390ccdfb7314d19e5154ebd3b552122549824293982b3ced5b8f73b5fb2b)
(k 7 10 0x22afd2f4ed27422c7230526304bd3f88b22ac74e9f4244c15e8751e32924f153e91522a93182757e893c549396f294e83c9e2b7769dc3c885c16722dde231c4eaccbd2de2a2748b25ec71118fa5eb313a48af499a5eb77ea24182cf28a82a7453c54ed5b8f714f153b5fb2b)))
(br 74
(k 7 10 0x22511244c910248c14336528291f4cdfa2ec44add2976bc43362260854c455612166bb61e216b32acb745c2a48fb3642ed648539177ea747ea44c1828b74bc2ccab6695213e79bf4a960855a14cb1970f0f643a0a55cfd6ea70bb32cb7488b7428b77e8318cb94adcab66bb5e33d)
(k 7 12 0x2350513ac9156829152dd92910f722c83878bd5585e9661e56f0f3259a2f45ec14599235e9035bc3c13b1f6396e1f4915eaac5bb262a0debb122b710a49aac2456e55b25fb412163f40793de66fda0aa556156fd64c444dc855b8459dab72ad922ec42a06b74e8bb31c32e521db2f88add52f1))))))
(br 143
(br 98
(br 120
(k 7 10 0x2acfa48d4f3d126155564b867a0c14e7a93578870eeab33d46ed27a90a6703176979462daa394952a8c5495e51bb65210651a94ed556431705494b41378c728cab0f2af3e8875387b20c871072f48448c89a8a820f244a947da4a8e2f150af2a4ad25eab3c8bb5645d95256cbd0e324a922454d0444d254625ca72acaf10e9792f94aa421cab3b8c6224aa9e6722a436aba8994a8ddb09)
(br 100
(k 7 10 0x27476aa426caf408579471750bf4504de27a4eaac32c839e840a6c8397abc504c218d42a38bc549989d0774eaac81abcfa15f0b768cb1529b05319d06ab13d52a8e2f2102b48ba34e315a88308f2af27438aa41dddaa3a0828c9354d564309)
(br 135
(k 6 10 0x933b4a0c24a0c54609353b50e9183bd04a1559353b59ea30ed519414d6461519a8a19c83e93b61a0c8d56f70a1aea6a285da33d0baac844995628d4348e8242d232472b4fd4e2a42a4a352c85db3d)
(br 145
(k 7 12 0x27a9d81d44409433910b273179eb040a925dee51aae83090a3468813c884a5c8d0892e55646a8c0bd2748d30aae1211aa38b9e6a206330952a30c6468b9172611c556f71460c6bd4b8710fa51559e682274af28c2aca553bdc1be8215f9eabca38b9e54315)
(k 7 10 0xa94e48b91713651cbe5214b179ebf43b5554f62f210de53852a6c8328e2f151122262a9a9179e9513f444c24224f27bc54e228c8ba12a91e5559088bce52122f15508294a9439460eef37b84de7a56a94f3151462f4ad3c83ded6a1aa4a376c2682ab)))))
(br 92
(br 100
(k 7 12 0x3f4d63d8aea2b3d3dcc63dd269f1ee3b493a787ebdd122ba639eaac88a7a8a8939086f9684acb5da1db153f5ee13e49d34632ae12970768fa917e8859faed24e5e13e7f24e422128d12679bf5eeaf088a7a96a25fa3f6124244f52257d02fd76a8c0fcfe4987f27c3e9da9759859a4c3ea5c18c93a78a198e7a9155896bb546cd)
(br 85
(br 102
(k 7 12 0x235414b459a2e85d5496a824b541486aa4452950448cb490d569e11b1511aedb09942e6a1994754890b0c6910de76aa50619c418cea74683f07e911669719c49a8cfa2831145d0b3d222909219693549c339dab32228bdccf325b43a09dc0ef2d4c94e5549fd04faad)
(k 6 10 0xa7ae6194774bd54428a19e6329bd233d0a748ab444521425523b44b513094b89156a548a8afd56123ce4e1bca0893a6c241fbb55225f094b5faf71da22e76c55093183bbb55222e84a248bcb5faa3))
(br 80
(k 7 10 0x27b1110f29c81a235d9eb049ebf47687993ea72474906327e7b417bc549b8fdaa8fd2170f9ec8433d0a1fa85cf4c20f6851855e13e679266f21642e7aed29d2227c49acc2168367926956087b24d472d)
(br 75
(k 7 10 0xa8c443b622cd0ce2a55e1f4a7a894627c636681c53e31d05ef152821eebd8ac2424c2a67a6f918cd4850985915283213350967c3c22612245da4a4991fabd498309da631da44927099794113e20729468c6910f7336a27191866d041dc819ad1a7e8ed31a447ec859e29c539da91486172d)
(k 7 12 0x4d4a90e217a9354c8ccf1213366a15f2133509aa9213365a166a79ec2c96a12182454fe9f04895260cf4debb358425265db052a1525d8548e69faac24a8a7b157b8b08ed2da7c27d06498cea7668a701f996a99497a19aed9da4c3067a29d9b0b14e4a8a766b3e1e8d)))))
(br 86
(br 158
(k 7 11 0x25a4b69219e9b13a54ace6e65a844e99a48d22ab13a5484da7490a227f66b24518cd3c53615663a442858e64a7464b3464bc4be2442bcc648cf3153344991124c1e62a9f3ccfef1659f40c99bd755232e42048955971178bb418e8d2ad221268d10e4999f0f548cd24427ebe439e6812a5e2a7)
(br 170
(k 7 11 0x10f324818cb87a4455992cd05dc5d4a1dd9a45d4229c2aea317488cd0a3529221fd9b1778cb47999e14ecf878a53262e29e991931729e172109cbb5529092f32de31119e46896c2d2333d2e2427bb1c38922bb55917788769e4a92967b9c59309)
(br 164
(k 7 11 0x84d0479085a65093888592667c24a748cb43c8489273cc544dc26821c485a128ba465aab04893b179683ea443dcfa769e62aa113a3b62a1371766b24638cb84855c241dca34dc5e5a277431762ecf34b19227c6365a8e2af1)
(k 7 10 0xf29d13a27593210a195341536123c42a93a54b2642ed10b4695619ea9156cd8784dd3acd3b59335109549562a51a22e38a6e48d96531967d3c8548f27109d8b9db37152cb5087f25e8929c45ce253aec4394179b2de315))))
(br 80
(br 158
(br 83
(k 6 9 0x60d0c45e5a184912962a2ccc778a348a851b3e1e5b62ea909494ac19ca4296c2c3c52d5988bcdcf16098efd)
(br 118
(k 4 6 0x912a43c51722efd65abc9684b985fa78952b3)
(k 7 12 0x122a19fa834dc469527eb2c32d3e4bd6681a2213a0f31548af44eacc4e91546adaaf0835e8f765aa487854a4e9333e06c1a09bc639213f44f956c706f27cfecb33d5e454f1146fd18e79216af27566123210917b89bc9cf3155e893a4ccf43c67c4459c2c858b349bf5827d0a32be2a608a34e8911fc79a748a8bd4893b6d4d879c84599e72d858af2ba8adb55207f52b1c2966ec11662bde651b25fb17)))
(k 7 10 0x4392a519321476d8b8b325e4c9da9b85cb44e9362cc3eaf4f219eaf2cd461233eb1c3eaf5ef150f14b65e7b8a331c45d8e5193ab3122bd06f2949394b0696fd152609e28890f42e4233d2326467c3c978a33b4cf4dc5c6385295f173b4f231cbd48c2e5a224f724cc90c7304d245ced48cb4498a7a393345d932118264c45fb55))
(br 74
(k 7 13 0x29d232d21288aac969174459a55859ccd1760b2429d9a1f606137174265a0893f936b37687d156a73b42259a51c815d983177ebc4334c1878ab182b3649e21765e983233c4335922acb378c466625a9722248aac4e99a489025498242d670f0cf3343a90e67b0622f153866833b35e2b3325da2ac5459a55951275522cca360b262f3d)
(k 7 15 0x9332ca70a76689f29d5229d3abd09d378a96589d53aec59879548a889bd46831506f09f2349b65c0e8253cb454c457a9713a48d0b53891aa4a08a988a9d7a19a8714f0b59c3c0de8329c9d14145d06a95d9411da91283116388ba2a4b515a098485a2e41a447b8a93cc457aab10a3c87e9853a18c83488fd21445682456227933566c907d3f49d648247033794e9d5d89d59863bb4a724552f1))))))
(br 98
(br 135
(br 73
(k 7 10 0xa9246f11e2c112a53642173213060b4f20a19e4d152a7b29059d8529e48513d3caa597410c91e4a1548c9286424dd6d2543892abb28ca778bb4648609e2951e2a31db2141646282a9d1451cd4a0a730567854d445495af1304bd13556b2e5f09)
(k 6 11 0x8f65abc17a295962bd72bb0bd3993d65a9e466f0e64ed76870a7a1a0665b3c319162bd091e57640c539cd3a40d82b712a32596284a7439411970910a50bb59e0d6c911ac11da53a856ea3))
(br 130
(k 7 11 0x13aa78c1538b729c48c93a794eaf3e812697a7bf573211724e8f3102185215c9f55e1164ea844e8f357a054f15093a8dfa788af14d52542a38a8af07d57c8c648f13ea8e731715ea0846abc9d28e8aab5e20de9d0afb6a35822b4fd2f64309)
(br 132
(k 6 11 0x7b25e932f44c832cf26f5e87b25e9338d444c8c65ed040f3615e9db210a329caf308bb2bce228e7babd828d2062a44bab5962748d50479a5e7b9c52157b2446a6a45dda29d4932c1e5e651abe2af1)
(k 7 10 0x64add2333c23c6f91d3c1fac12a4319e651a4739508cb28c4f542af648a32bc2ed4a518a35092357ca5e31714e51e668b890a5c468af50a9c2bec250c5e464cc5253665879d455e2854717648cf07957bcc67ccca497648d5e284af525471712991a2e28de648cf3578cb67a9de315))))
(br 92
(br 100
(k 6 9 0x5199a8b1e613ecd28e2f5111a669fa9990584a4c87a2a23479bf612f722e12e03f40a7d9a51d462a25c49a8e12ed)
(br 80
(k 7 11 0x10f414126a92de1e8893d19e8d82b048291722f05679da7bcb420ab72a54e2a5057b8bd4b487cf59f211ee22f055391176bf408d45a2ecf0914696e2bdfaa7828a721e91bb54648cf31e63f5274f3b5ef15)
(br 75
(k 7 10 0x455111ee9f24224e6388b3c3b62219a46952a72c2ed8a851c545691abb09fafbb42f65e57bde132314e679154691593879a9c4994f211ef097ec145d8668cd38a9c38aecf626a71116538b3769054a61257a34a949888a5b4140c389092bd1a54a4d9f0f)
(k 7 11 0xaf2ec4f5825dc9c53adc2129f3048aabd2615ef3538935dbf419aed88824d52ed15e97aec6090a5497657bde122ec5d95ef716153b362a1772314e5d9ec669da53adc45a06cf091306ea4a49506f426a2f757a4e1e0af8aa0429d1766d049e93d4a682910af7b99e5db060a8d))))
(br 86
(br 132
(k 6 9 0xbb27446a0a78c5433d364556e0f2bb78848a6c4bd76679c52f49038b25ee32478b2dda0cb76a23170ed31953230f2b75d83c9530f24288a5d9f55)
(k 7 11 0x324bb33c3dccf90c1415266c8c4fe7af1538f176c445496e4b53516ea75d846952937b8489523c99b41679112233916f2102ac4576f176c3c7899a4e4cd9e8f10b767ce60a29c5b91a879e2bb222488a350b3e5b170e224e6e43d962dcf3a48cf142b71c43cb2c2de0a78d24fa3cc789f666146c9152cb2c2b7192324a15ba7451b3c28e1e78aee2e1c4a90bb48a345dbc54e3c4648a378d25db15))
(br 80
(br 158
(k 7 11 0x51d054450f24c87bdc8793732e42cf22a88ccc88a2a599155e9234450f548c17e891881a98398cea3afc3d6ea7096ade1eed1965e89128d6e25ab776897af4b32bc4bd6fa495e2cc7399add3a2f41bd5e49d82fd196a912296882dbd0f4e8b321f4560add4e24f3314d4dc9d5ba8d9f17)
(k 7 9 0x28e2e878b782a9c5e8af7e8bd87bdc445365490f45d1160896a44a1936c12a57a2830f14628e5b175bb3c87a22ed078ca4a73b49392d5bb3e2e888cf192fd1177e992b30f21e4cf4e94f27c3eb3d22bd14b3c94613a67c5ca782ade2b49))
(k 7 11 0x8b2a44ea04f12f424e1e64887d05115b9414457a2953320b175d934549335d84ec144eb256e5f222234b72a61e999da4145d99a48c7954a34c98bb2c2062a8892e20467a5e1e0c29d2460a78a9c888ed177090bb33ced4d8bb7ec5de2445922f4bb2dc67c5e0a19e24c49b3d522356f0f2233316e234a919a54acc2227935ade1eed0889ad6e4455217679102cd222a90a367b051a3060a64c5e7a95))))))))))
(br 120
(br 98
(br 129
(br 139
(br 81
(k 7 10 0x1132d4e444ca49696d26e6518c7b43e52fb24228ea2a96fd948c915efd9c84b04b419ec4ec8c44a7220e92a53265a13b754866b1f139348f2549921eca523f392a4c9a793915e7b294b715ec94d8792a446b255b25)
(k 7 11 0x589ec3ccee44cca2b51341d1648494c1c4e479908692060b250ba2b673133dabc4a60e19e952c5f615f478992520f2113a56c141be52294ca2751256c4d16b71524e89695a7927483abd22122ad828409ee261073eceeb71064e9ed2abb2422c52137935485291bd2a163297d87b2c5218f85496e12a4e502793dd2c2a457b24de5b8f7210f656d6e64c164a9b))
(br 121
(k 6 8 0x4d95e51c7c1bd364794651d5f0903fa6cc78291f518206473d09383d2c91840c8e7f055785792651d2d5325)
(br 145
(k 7 10 0x19f3316d948cb196a36789515a67ac4234ad64a8c33d624a4cf51cb63f09135afa5267bec5b8a92b4ea2bcb715e5bb3d674a92933d1f5184a96d8fca46785d37aa67a2b49faec2293753d02af15e2be7e14e1e93040cdc3cd3d5e6f12948a12b70915b8950d28157b3e0b25)
(k 7 11 0x7dc3d072661fdf64ad0784d1c4841126faec4d1641e1206f4acf64a2549b22c84a0e7f09d22c9da8eba2ba4ea567b0f7dadc2c53d7da4a147098fb3c2bd4f678b789894ade1215a9dadc2530f4fc34a055e5bb3e4b05))))
(br 99
(br 132
(k 7 11 0x44d268d0cb79926950fa768794a83ca4d0544c20de648c3ccad0749a551aaf1132a63bcbd2612f8fa1ddaa91e648cf64dc65a3f2f45ced43ab492a2622ea4c7d5a4141beae3dcb4ed4a8256baa4c7c8f92713449131272f3b552ab2a67d8912555e1daf307b5391f23658919ec87112ab8f91f2d2a9caca9c1d26b1)
(br 130
(k 7 11 0x24c55865d052549c1c15e2bc6f53cae2af303790651d16af19657a9de625e29279a087992abc2be8ea7498498691f479a3abd571303cab43caac14f5b5235d9487f24cf2af92846a84a7a7e592624dd5e4f67e25b31a79a54f2325a0a7475084c4f7475785692c2ad4257d4e9317)
(k 7 12 0x3d9572344c58a271725e14f2b79887152579bcab1424e54a2a68253bce2610e409f6833cc286722ad13138bbf414b92aa4b17683ad2c484f258892bb5529715e45529485622a2cb549be5e49449457c4e822c5138acbc388f21cc6f1ed2a5888b1f49590a27295592106f55ccc1bd57138b856a2c3b5529306f3f8951e5161e4f644d2549abc1bd26455255084a9be5a24a9357aade707)))
(br 84
(br 139
(k 7 10 0x49523262830ed50a8c3cd1f4d9762bc9da3f3304a9dd5ef344d57070ed5094915aa38a8a307f51cec55946a192bec4bd2b3b8ad226ed578bb12f3b4ea9b13a76aac5694576a8e3f0923ea0852a8e92146fb284af25e799471f948c92048715e6f11357a9642fd)
(br 132
(br 118
(k 6 8 0x24c8fa26ab33c8dcd447d0e525e6253572528f86f25e932f0def349826b4b87a4c51c7c24ca391d259f2b)
(k 7 12 0x9324a24ccb95bcc67956498cb24a9395c8c3b9831948fa932b498cf11e33c6e9fa4d972f25e7da4a95a0e24cf333d97350ee48cabcbd264bd0e24a0973bb2e5e1dde60f32f67a4c8f8544975252725979e687958933cc379f6838eeab1e6679492927755cbc41c67cad263cc92a932f3ba1e6a9d1151932549a462bc8715e9fa4de6ad))
(br 131
(k 7 12 0x13b0de1bc9eabd167d93d9d8cb02e97c6f65a2c1755e26b0f26a9727a6f65c9492bee5e4ec9da7f2924b3576a4c5064a4965223f2f9088b3ed259a8a3c9492cd5daab0ab44dda1968b8a837b2c8faae4af3)
(br 135
(br 118
(k 6 12 0x256932bc0eb3f4ad27232ac9fa56cf27a15623e5549cf67e33c52d13aba5e9395ca455897cfd2613b4399e47d5624a97cad2745294f22accf4ed16146cf2ae3611e97a4c1de82ab33d5f21)
(k 7 11 0x121a78c94d67aab146909359eb3c95895a269315aaf05d9899ecb2765792b44c9ab3d975d45829a753d0298de9365cac32526ad92895a6a9332d297dcbc4999e4fe3e2569d09d3ba7a33c49b2e57253792b12b94a4c9e89395b3d4f23))
(k 6 10 0x2ac27a4e9be461973567c5414ef39584b92b769f72f23eab1f64be6290b3c988a72be56f38d815e6f95cbc454a7504ed95bce26fd)))))
(br 139
(br 74
(br 87
(k 6 9 0x9d06fa3cb4fd1da57434cb60a44c37cadfb39262958a34adfa1bcab83ca44aca2db51a4e84b48cb12ac589bc91a26b79696d2c428d135ba45db09)
(k 7 12 0x4e529182b120e4c5093ec67a6e460cf4da44c60f650c1e26b70848a147d827b958f34da9c44e8e4263e6794eab106224791a6762dc8f1367f0f2772269791e6996899a26fd247098faec2ad0a26c2fa1e67a3e893488f9ec92adc47d12ab3b8690fd34ce47da562dcef295088f9dc4290f494fb3badd92a3))
(br 64
(k 6 9 0xa111f5d892a6289c14fd57ce43cd1320c419e69b57b244da2a2dca72ec57cbc4dc85137e8b7256a704ec8c833baec20cee5688319f234dabe0b49)
(k 7 14 0x524ad12299adcab1fa2860f210ab41c145695625669538a742895a9d431319e328fb4d8cf9587dadca54d452d24c9a78ab20d124ac33ca74932441a2676494fb0fb496722ad933b1315587f7dd24ee16e890be47a1ec94294906967d1ca4bb542a32121ae52a490790a0a19246c1506525e608d48c2448b243c9921934f2b61f2521282a1f2b51894a136508d948ada497456ce626af)))
(br 144
(k 7 12 0x1223cbb51324a4f41f67b295389d95e911232927ab29e4c976c3c4b54e122591e4c992c142dcab6493394c1c157478982b5932516e2459f1b065926cf5395f2b82865a7649a44a1122ed1da79076abcb748943290b7498ad3b55e15ab765b261e32caf2ad0514a32c49abd2250ca60e8b)
(k 7 11 0x57bcd1315e2be763ed25978af79c1c33e4621c2be4a7d94e76a4c2bd2629ced51b3e530f09357879a46afa781e526bb147798919a59e1a4b69e526af928cf06f96c8c930af1bde64b4af276466953c145785d96257a4e5e15f47a3e49aec49a9c4787b4bac4658b120a7949abe4611eb129c24c6f94893a3abde709))))))
(br 86
(br 84
(br 118
(k 7 12 0x1170c74b93b24df6514910ee525265251f4395697072465ba2f0f13b95897c962e2b28744e931515e21cb0a4d925bc844ee2e2768727e64a4c90a2e9dade1f1d095cbc44cf3171252cac33f4390f4bc0e32f48cb73f49845ce61d4891c47931a7c8ba1d8e4fd1715345e4b0f3ed6f112562471357843aab2b44e2245e3e25e8724c57d3e47d0ec711397ade9309)
(br 138
(k 7 11 0x89a7c932dc49863976871f6939d883c856f110bb27c2eccb84a4e560cb49a2e432f0424fb64a4e5690c8c24e425a94922624e5ecb84bcc8495e4848fa92a323e4f95e9d64884a8c8fa22875d9374bcfb1674b4256f17)
(br 93
(k 7 10 0x40c7d9098fcbc879092130f27efb97c444c95148d1d0879fc45f628c89c452304c94643d46572f84a4c4be1e8ea2224b2f0a73ac8c91a671384a424852327a89c7606b70af979095194705b1d6131f2428ea4b032265464b1143890c0c4ce27112622bd3389c256f17)
(k 7 10 0x44d3f0321224b090fb89c7606b72122427f7992f2071d5b91348492c243ee271d4fb2c43d26213233cd9610f251215b93f43cf622a7092c251d14f110751969984c8d3e29cc98b9e644425e230920625e91c951d4c92f84b25271f))))
(br 91
(br 129
(k 6 10 0x3c993210a6c4e2f092124951364c7445e66475f644d09a488ebee7ab116a27e9695e9127a92a06724944a98487becf222f2d1f71d44882c9489d1c4a91789cce12bb)
(k 7 11 0x1097688ad260a9d0a73b4b222c44d16ed3c866ccc8b15eed64c84539094e976589094ec84d2459a92ed2469691324689c2692bb3b8bb0ab99d2491bec64c9426659267095d8912ed6252497c25db13888988891fd669d5084a898c2626ed0959188189aed5f17))
(br 147
(br 100
(k 6 9 0xf322ea4845c8452547173fc5423f03799560b6494e68fc0d3e9d2228199644503999f63ed138bac4518c7a4a3e65bb44e9054f8cd5993f27487a2e4213f3347e0693)
(k 7 10 0xa710379c7c28e0641c99a2e4cc4ca74f8889f51759ac40b24cc8482acd2608b3c9332123e8aacc26c978fc0de626676a224560b2b0b24c9232c49d3b4f321079132cd27563034fb2c226a4a262a415115387f2925520a88cfc3f91744932a4cb48ba3a82a2290a9279588558cb79c1c54d3e55c45dac7))
(br 77
(k 7 12 0xb112583bb427e368391d4463eab12624d3e1625d9324cd9249c1e420ea83bb58f2f0cd4f82ec27ceb1f3b52b0914e5dc158e24a4fccc1f693af93f3d0c98ea4a849254cc7e072322a49495c544c993218384fb2cb3848b1125485931f81bcc4154e424af07997c45da40d1120e88c7d9a40c4465e10309445238f9235798d76445315242be2a204958fa74818a38fac4579098fbb59317)
(br 70
(k 7 11 0x5193e28c8b498f3539db2b40c1469395a068b828c8b49a7c51c5e2a045cc62a84cac28d1357c5ddac907988a0a088d45272f48e1220a9359859212812222be5a1e499426a2958b8951258bc7c4f67259095a8a4b0981aec8892f84913204c927a97a2684a262a1ed133cd4e11f55c4444d572f20a5749555c8c4263e88a0620695a8c5d764544483a8c65590f3d3cc448892f8fc25dac7)
(br 161
(k 7 10 0x4465ec71094458e3cd671f15e599569d0f363a9c5988fc245590f1163bb421263cbd0e43d1125e4263e2a2769e48988b1d56bb0ed5998e3ecbb8189fa12c7918cb22a76a0e8facc898a4c560ec7097334c98fc0de67f)
(k 7 10 0x41c83d2483a4c23e92c44ed83a7c83bcc88a3e54e0e14931b2c9fa2a2c61214f49829ee4679b1c8e8cb2553713f3d918f313f230f24caee4a196991332327a66bce3f031118f94958842562334b14496c58a84297032ce3e769e58e1094087b21d125b092c0d324086314e924a9e5763348391e45b1caf10e4452a4facc4c5498a9da8fa8d9317)))))))
(br 80
(br 84
(br 103
(k 6 9 0x27b3f88a2efb10e5592b6584967aab11d2233d45b2cc624a95b05260b09fe631710e495832b51c3c8e851ad4256228ebee7a484459973d28e4b03)
(br 118
(k 6 10 0x14f1dd3d51d1b1494491147521496c248421ce6318632ae362ae8f3f9ec4c1fd2551bec24f13a484f246228a859926692464b07)
(br 83
(k 6 9 0xcb89a7c43e7eb712643d6f2923e4a53e3f50e49487cf56f1113d3a8c72742de1f3d94c8c7e8876087ea52a35bc5c90a52256c131e62f3)
(k 7 10 0x15ec7092a8e2eb70fd1471d31e2e5a88badcc78aa244458e41d1160889a1f293cc89a0e1bc2ea7d0f95b05163cc2345d83b1c8aadc88a3a94b064a3f443cf33d2da28e56c17da4c438935992924af365881c7447627171f640cab12ab337ca44964220e73242b38bc556e9d))))
(br 99
(k 7 11 0x43c5c8990ef320aaf16616a2ce2efd4393e3f55614955c4c45cb57ea1e2a8920e899258f925266929fa6f1fb1f55907226839138a9fc8e92588c7d669309f2adf61294463eab14789bcc9099a89c5dfa524496463f65729123469137e891ce52993cf60aa71e623a27e464b62efb22f07a8883a2282d3d173ec1f7034167a4f4cda4d44414fb9e85a9f73d319173ecff3f22e4a8a38ff17a4cb64eb1)
(br 89
(br 91
(k 6 8 0x24a4562e769fc9294e76c3c415174a54ec121e22b0724b0f76852512a782841662891311a4fe4c4df498b882a0e41ebe6f11a3494f41cde7f26292c3e529d)
(br 102
(k 7 12 0x2c48f8fe1fdfa87bb42931f43e76930a788a0a24a931273eac47ea9e522530776a7c0939be0e87ca53a47d3358905252fd53887a0f2976aac37925499620de40ad5258f9494a41fe530776bcc524817e8ab26624a8d949bd3a1114da4f49588446935f12983d44242949fe92fd7692727221c6fa4bf54f17)
(k 7 9 0x1da839fc07f94bb5fb1f24e47dfa4ec83a1f294153a9323e4a64e24dfa236fd768ed57a7c236569384f6522c63b1f818495153fd444f8ff278392945494c7c89bb5faf313e3f62e44de64e87ea1c9f3cd4e40c87a0e49e272913d9da8f1124a53c148fbcd26c1)))
(br 129
(k 7 10 0x94a3a3cc874ead40878fa8d3a23ea308b5552594a7d26c124a27c957d9252545a9f61664a41d2b294eadc9e9134f86f15ef30fa4a67a26d5e9f6592d1295a9114a44ec75f73d5bac446a3e20a8d9292949492a3449547276087f07b32df73d589254a42064b275a88890f9484ea563b3d05d2349db09279ec956ecf)
(br 139
(k 7 11 0xfb1fc1cc7f1e6229b12726e929f66ac4589465399e1494fa9dfa4dad409594a8d3a1ec8719a9f2543d8cd4f92b27094a5444a7e92fd538cd41482a7c319469521e4f92b2767b0482962266ed2c5361da58c1ce63b4948a4cfcaf769ee2620a9d494146a77e9314944d8e64c547154ed250248c94894a75db130cf5793aab0fd1954e0ef494a5da67a8d2ab7)
(k 7 10 0xfd03dbf54e67ad467845929398cd499e6fd53b0420a636688887d57b2d36b1046c159e5892927413f29252f37ea9c8892982b3d829520a1ec539daf310f45b3e8611376a7dfa33c2bd9693a7d6241d251297e923415294ea9c5262687bb47ea4a5391376a7d6f21))))))
(br 74
(br 158
(br 84
(br 118
(k 6 9 0x638c733e7f1116e6791b2bc50d5e2bc698dc846796f11aec3c4ed760c788d752610a57a455644c63222b32456f071076399e08988c4d6efd)
(k 7 11 0x40c6096e67c44608b74753a40d9f2516e21e1970716f0faeca5262220baaf4449ab2e4b0f09792c0d9e8b16e4a494b3c498930decb67c8e1e2dccf88a9c6584fe22bb4389fb2c17e5e879294467ebb2ae17c8f1be5653b0526222b120e8788f9fa4c9fb1c4fd2688aed56275111170f46c2527fa3c0d6e32c398b726acb49c3c28f4355e3b0317643c459efb))
(br 100
(k 6 10 0x24e6a0df073eced4daac4948b4988511f338fe42b350f76acc304878cb839fc2760e9b3e90f7689d1372b31df6b110f459f616648c1c9d8cd2368559c3ddab7)
(br 96
(k 7 10 0x9a96f291662cc8ec0d6f3305bc76062dcb3888b3274cf929bc3f622137119c818e229333cf250d351674f949f4125662dd3a16f0367a2c499761fc81a6d62474a3ca56e13b0367bec0b69f919e6445364456e415290b34acde2dc45faa7)
(br 88
(k 6 10 0xfb2bc578857db3c769f6bb14e1770325ac77d9da20ec74d4b223afb3b5127f2063b60e33df69b14e768ed838969294ec0df6b7)
(k 7 13 0xcf27c4facc89a3e33d36bb053ca642414658f329599492675911221e6f1e64a20e87a45f72981adc3c8871123ca4c87a06cf1fa3caad7622220eed1e6529f21e07f3f50f76a250e1e53f3b2ac49912252893f5daf359888a5240c84838a73b61eb30afbed763ed9e0df2594c0d6ecd)))))
(br 146
(br 118
(k 6 9 0xbb2de2e09996a23174d8bb95bec5d96645ccf579130a5c5d534d4ee6b5bc3c52ccd6395e4d5175d85d98e9907f66b2566149899e448b256e1475d96e69294639764ed6e57a455307)
(br 103
(k 6 11 0x4ac8890303a19299a936bb02764651c5d0334adc8189b9c88d50d3526e52c10c12bccb4ae1e0cabb11aaf81a64274ee4762213549a4677246889972b8791d25e06a9)
(br 93
(k 7 11 0x20f4711195cbc15e0643d0995c8c578d23c8af48d331720e9183d9e4998b9fc43e564ad0e1dd57430ab4e840983179ca123365211b0711b2b4ccd4499059184f2bc81a3e878ba6c5789da524cc8c252654aebb2f2123ee0f474991d14e9d2350e1f67741d56a929240c276a317348af40e52205294161240c0fea31372340ea218653173c87753c4ec1d52b7)
(k 7 12 0x992bca918e2a582772464be1288a6c60953071921563c9329b12f95aa58e4ad074753520b6d608a926c2a6db075b843d672b66ca426d664244dca5822ad9224c55b24cb5490940d0722e819051970fa78af4d90305b81a460f295ba741cd825b8a96584cb1ccd19ac11e649aa494adcca3cc2bd832915e8d222499233cd96a99589fc8d1121288a0b2947d36a7))))
(br 152
(br 118
(k 7 9 0x176192a344d6f171662256e2249989bf44d98e57889d1cf345d662572345d764bd1307789993175bc248b89dc7d8e31d5e15f175d819ac9318af89c5d6e4245b82dd972966a24639769923e6389696c8566b256707)
(br 103
(k 5 10 0x4b4c6b713560899946a95bbf495895ca53a6685bc5c50ccb4594e7da2ea98ec3c538c12be2f05)
(br 93
(k 6 10 0x95c8e1e2de0aa725e8292b1238fa5335878934bcab83a64474276533587bec16f2948d5e4be3e4d53a48e5b0921243d059d88f1fc34a12b7969098f882a5e83a34ab24689add5f17)
(k 7 10 0xab22eb322eb724616efd8e85bcb62ea71825990722e775b89a966b76588badd5e113798cd91844acd6ecb5391326a9fa56aec248e9665cd6b3366a2ccaf2a52f95c3c848a916f13ae93a7ec1d2729156919235385591a9699a9915e59c5e0e18263c8c54cbc6099317848256936098e990c179a9dfb1f))))
(br 118
(k 7 11 0x166cd1772b0a35b97616e693366a0f2bb146b794851adc5bac65afb0771132d7ec4c2958e668a92262619ab3152bb9581dc9b5d96f1707191b1c2c4a9126795dcadf71112f5b850d2f54b1e3e2c424d76a995c24166cd8ba124bc59d1c5d8b13dc5e5a156c72cc24cbb95cbc5496f13065a2469598b35bb36520ab388ab59b1c45e669589b10943aa65ebb15d319663dadc3cb362307)
(br 126
(k 7 11 0xf345c41d135ba2e9d22644c97bee221575123c4cd82a892d449fcaf8baec888608e24e9dc40d6e898bb3c0eb113e855c454e51d110d23cd44889d45d9829d0de40855a8c37b366a30622898bc7c176770d69b176598de898b89b19a895388b1826f29c448a7638a760977179586f0915b9268b16612259add3a13c775dc5e0e18f3f1772f0a5608ab5d8a35bc5c18ca35bc6df729)
(br 150
(k 7 9 0xf322c5897667866cd466a6e3f1722e44d4f0526648d178fc245ba5e79849ca516848b31669d2c44da6abb0f6589034cd76b78bc1c898cf9190794816d2253adc41c9b5bac44d8fe1fd6ebb0fe4d83bc8d035bb3e2efb)
(k 7 12 0x44e0f2911394963114242469796eb184883ccc1d4b1848fb1f888c91177da2683b0483aa483ade535d045cf2bb33d1f8891341e52cd1f622e9d22ecd83841c9b2cac4648c9a8860c1e52cd8889192f41e2e9d84cd4588839fc9b94833d3619f2b36ac6ba1fc67a6c84add3b05)))))))
(br 68
(br 158
(br 84
(br 136
(k 6 10 0x1531f7030874199621d4f3f286538edb68a7439547693f7e91327ea743a444fe0e89a6697a4629cb518eed8f876a7cab2dc2e9da872a88b1168d91b43bf52349)
(k 7 12 0x16f1b44ced18e1bc5bc3d963ee471519e5b996898ed292b7116930ab76c7c4996ecb8393519f1f0f23ed82458ed9fa4c4fd2622c45cfd6ecb8786796eb50b789a1efb81ca44ad13afa5e67a76658ed4dca71f6cb1db3f8782ecb7899e4c119e5ba744eccc67a2cb505ba74cf65bee071d))
(br 99
(k 5 7 0x156c909f3cd4ec11e64391f1fa45a7f1355ad447e0622ac983864c1d03939231969f3ccfeb1)
(br 89
(k 7 10 0x2d66a7ec7c3b61ea3066a347ecee3e22ced87a4c1dacd8994e28cb133494a6a9d65a7cab13a43e82999da6584e9bc2ad3a8b3b62644c8ea529aaa70f53adc8d853cae0a818b509d9ab2e0e4fd4989865cd45ad24526523366afd0cda086f5ac0e3ef3)
(k 7 10 0x7ea9c32d36b11fa4a4c123e3e865a45f6c9888b719ab183cd4459f624640a75761464fb048e88793efb20a51d5d89a2e529d5b88ebec6683cb2cfa44d1d7da7d6243c4b9464dc8c8fbcc9a9165188728d3acf1464a51d4eadd6b03))))
(br 84
(k 7 11 0x4742d6770f47c8a848e131f22a932528ab2eba45cfb8e867c6c45c551f7ecbc8aa1e32c49a361245c45a2f0f8e86599e8fc6dfaa31e68b89332e523ce2a18f1548d17196304c7498cb5bca6ba3cdfa24d1f2569fb2e3b13)
(br 89
(k 7 10 0x13b8fc1c304b58e8b59dc3c27e368f84fc5d1f8485dc5c4d676b787a8c5b8b7a3855bf4b78e849a2d0f2de5247c64bb5e612d4eade2f1313b8d85b8ed4fca44fc5e0e45e1ecd1265d81be8ecb959158b85ac1c5ac4c544b74ec5e9305)
(k 7 11 0x1050fe4da8ccd14ec109b5199ab520a29c2e83b9be929d898ed29c7f43ccf51867a159ab708aa756e5d8b710f9aa8e762ee3e811369a8cf1fb1f20a3f59aa76092911328d0b175ba7c0a1bb6127ead50e2d4a72ac5a956fd8988bad59ac7))))
(br 146
(br 56
(br 84
(k 7 11 0x19e47d0319e5dcbea247c9325e84c462a21e67c0c3bd74445435d9272f0b75d96d49c4e526d11f8491f8792933e064ac95b3c23cee329114d91195aee5e4a4a70ea94aee271d22e45d6e21e8a83ca4e56bb20eb797883a06bb206b7908931264ae46bb20eb789a748ba5e8992b47e1e5445d9673f2a68fa76499e44996e2a293a4d8f2f05b9de93138388ba7e45d3f89a42bb09f24e5ec72de22ed)
(br 89
(k 6 8 0x4a4bb19a335dac9176b5066a4c5462ebb3c866a4d92a514e7688195f175da645b8b7909074ae2629281ade0a0ab8bd259a9d)
(k 7 11 0x182a713ab707dcd4b74e932bb1924c92320c994eabc226416429d5b8cf5a890b3d5e8b083a2682a4d5e10997a0acf5a84ec1d0944c67c1582274a73b4935ba7c4f882a7d6a44cc127464c7d5e04dc16529d5b825e0a66ad4af13ab76784d9174e9234cb35770314a41c8a9078faac3e9354687d2268d8fa2aaf49866c1dda25284ad47692f44e52a512633606995d84cc4ccd13646c154ec7)))
(br 77
(k 7 10 0x1825d8bb8f8b5324c1889071030557c5c5a876b255e9f12f45cab0ab97a4e0e8484a646a72ee0ac70ed838ab888bb454ed20aaf141a5c7d118b9e6b31824151f57864bcc5a851a055f234e85720a6f1359488124699a8c5d7703)
(k 7 11 0x1933d4a42bd92146b32bd32ed066a7a915a982cf14a4890725e66cad32bb0c7558cf274c95a89d598b3304ed1464f982cf31c9c64883b1c9093ac952827d92af48863abd322ccc7609fc3243b53264d866a2bd093250223e3cd9628cab5d88f95e51c5d0367ad42bd8e59a6457b24b28d)))
(k 0 0 0x0)))))))
(br 132
(br 98
(br 94
(br 88
(br 75
(k 7 11 0x47d0711f6388ec1d0fa9aac18e6e9590f9492b82b3c31ed6a99536783cd4c7355915143a4a5643ea66f1334290e3ed3767cd4c62e4fb21f5331c269732b49cbc24e0a968a798e1e4b63f0b135bca9224c6397841cdc26cc7496790313663d263e09acf253530f637b1c4d89b28a8233e6a53e5a1846d2260a639884a9726f33c4dd0c1e52633cc72f23e17279579ee5723)
(k 6 10 0xa93290732cf29306f4d8952569363883254918de9b05ccacf29357c1448cde05f39cbd261064399e9b24697a4d5263bec7da7e17ea6292fb4d847d319fa9e54e0e9326d5e23e83a4d8eab))
(br 72
(br 130
(k 7 10 0x9b2bc4d89b20d5ef30d2cf0ad3d92e12e6333d36106cf1364198c92a627b57c8c979363cca7937232473144c44d9e4c5219192522de72b579bc87a5e5c9250fb3744c975688306b959f4a7a261f6567957a4c1cd123b8cf0f649ae4775793728f2544d5a0fa48ceeaf125b7ab49b4688196f95a24772262ee56af24681a6cdeb7)
(k 7 11 0x1272f1270b25e2bc9b7b898ab6261724aabc31996cf12a2ee5e96cc4a48f23de5b1f1764a8a48cf9598dee58429cacad3cc952f2322e2bc979192f49889ca50b5b81e5265bcbc49c2c4a95a95c8e4a2ecf715b1309d5d95e8310e498f7254c6979ac3c44d9e2551326d6e1bc1ac7992a26931164997656936b79781ee634bb3c4b9366f24c3c92a27ade46fb))
(br 84
(k 7 11 0x2ac83262973dc9a9139885591b50d0787cd6426521e2572f7d892a061be56979190f2568ec8e4279126359ee90865cacf245c89b3c47d314bc8c9387837c8c0f29726ca2cf7d883d2c498fb184772e4bb2f1233ce6ef74840ba5f292106626f44c4d5741)
(k 7 10 0x91a5c37a241bd128311a2ecf20f3212161cd23679852ead0fb398c207b30c148d20d3a42c469414c498ac32137c8d7648c0ca30cc6470519e4c647214ba9c1860a24d2390818e5f35105a092f98d4c878fa1852a1852324cf32155931020a7798aad2a14131cbc3dc79a0c8d2e6112a1568549895282850f649a46794bc855eb9))))
(br 84
(br 100
(br 101
(k 5 7 0x2b458c74af93a4855a2663b2315e47847c7489bf4df171264e893569faf3)
(k 7 11 0x959e6a3262878779faac9193a7da4a8988f24a4bcbc585db0f95887c1d2524687cc48ea4692a273f0e2989632baba4c24d233b84d90643c5c4be2e50e4277558504ef2f07755a473f1264acac4182f9dd5617cc71751c7c476425891d51c0c2c458c5cc622c9b10689c5cde4c49b2268b79889890cbcea23c7e9c6535349838d4c7713197a2626d633f25e58a27170fd329253bc8556af))
(br 85
(br 160
(k 6 10 0x44c428c26f0be791074994f41d5e71091c7cc21e4f7389dca487babe0e22ea4d2cb13dca38fc74485174290744d262427bc1c83c4d5efd10a5788f126898983dd213ab1c0ee7551cfe3eed)
(k 7 11 0x27662af26248e7f1f1362c6461ddf74913f92a2a7ea3a1234ec74eda884dc7d07292ed58a427913a7e8ed5895d3f64245ca323a91bdc8b84295e9d28cc48e9dab1b68a78ee4da6eaf2467e92350ca38e8b176c7c9e44cb10ef4923a544b191cfc879ee0fb44a0f0f58cd6af550e29888f24e422aa935895324c9abec9fc7e3a4a531485fa65))
(br 125
(k 6 8 0x25e9d09b8eac42890a8712b40c7f8e94f15a2fcfe464d4fd1e48e9965e9309ba4a062069765865c4c504ca3ccbd26cf)
(k 7 10 0x47cb12064c9bc4969e2c432a8c57caebe26541494474ed3ccae5e28e3e9315159c9d9aa3e28258a244852677126659e431931ab9d6561c64acf2162bccb2430b45cde47d0e1daa3090a572365a5d9e1465890790a5c4ad2f4119e33d5a8e99433e565064233cb14863a5052125e1c59f2b769e5270f))))
(br 99
(br 88
(k 6 9 0x20c53d0723047c8e566f13f8995d4866ea786d1be569323e48e0648d2b4bd1f41d26970da2d9413b44b1863e44c96c1d1f4983ca4d5eab156fb)
(br 96
(k 5 8 0x3ec4acde930da4a9352275d1264da5426c934a89190349c9513aec151aaf)
(k 7 12 0xfb25c831bc104f72324c9a865a073748e0a7d92147c82c2c874bab448e3e123829bc90a5d9625d26a706f989234fc4965b2f3b9232424be8257646778f89544c82873899c497a0f2149aac48c818ee6f24e0a1e68fa34cb14f82a4d4e0f7033ec414f643a5c918f74bd139aa3e81a355a1063d8c6f744c1254dcdaa4a43233d824b23a7a6e496567b3787d2351526f0349c155e91)))
(br 129
(br 100
(k 7 10 0x4bac45851d8f85f24a7f1631f91a2e27f2579a8c2553a4953713b073f88ba5224a7726e0a919fadc388a327e3cd4795c15224ac2462f0709185c964222671484486ba44d1a96a45161267117225c3da7493b0c842167b4b926b122e2dc5cac3232c2f395a2652d2d83a44daaf)
(br 130
(br 88
(k 6 8 0x4744b96f2d22625ca32be6e33e561132d27e9bca6da09791bec12f4757849d1cde28c9767cae926d)
(k 7 12 0x5792d90ae44ad216784acf6bb0c6525213d99ead07b2364aaf9188994795836a366eaf37867ab495a6e4ad131473736abd262c236cb43ba74ad0fa1f46d4d889a57474dd3a6f095a6f6127f252c8da8d5ba44275761e6831479ba349311acf5189ba7428c9b3689b4aa356e126379b437a5494a4a858939ba355ec1))
(k 6 11 0xcf1212546792ab18fc2c368915192a266421bccf25a4ac7d6213760a8c0d72560a551b231628e809d9f95d2260a8c3f89b25cdeb191894a3a2544dac4df5f5b889adc4bac59efb)))
(br 74
(br 149
(k 7 12 0x29cb70919e6910a39cd26c15396e3049196e49ac55f0515e25276c3c51cbb48c156e79176578a324679811f293ccb7230de38c1526af60a340f6b90f6b191a5c969da2a2ed26c975895d3b52d12642a744288527a8d6ec9)
(k 7 11 0x57c14973244995eab1625584cbf60a4b5924bc57c2e4a3263e9b1564bc48933233f60a4b4ed6490f21f2f099aea1e64a5b0b92876972ab12f55b263e7721e13ab764864d74fd1ed57071765791f2bd8215e8d8783bc7cbb2144c5764290757ae4b1558858b748d772d44e0a098a6d6e911471f099add2251b2d9317))
(k 7 11 0x12260a62a30852be26ab19643caf32c579973151856b2c4e52256abe26c9064a44c1518af32cb1946a9848a8e2b2d988c92dcae8c124672af32e27050af2b4f251c6f2dc938284999ecb13210b2d3f47949ae52e3f483cb44950742d43968832e5494292544d0749a655610b929dc5ca145ca4c2456ecb03d9855a4281d49f5d48abd9321))))))
(br 92
(br 84
(br 125
(k 7 12 0x1153dd3e5b95667c4467b2c6792f4a494892d965f2b035b3e5e89cd5263dc8996e2227c454feb733e068d0f78896e2227549892cbc9ab2d031261d6267bc459ead12625ebb156f725ecf8882de571132e52fd04fc4c329253ccbd2627cb75382dd27131164f86b4bcbd9e45494a5e2aca725c9f91c95eebd)
(br 135
(k 7 11 0x7baac4bb3c7b91f2be165b9561029767d346796e33d26ad0cf4a50b24685c7e96222bb42ccf9792947e2633ca6a4c49cadee8d19e498a733c939091f33c45927253c92933e260e64592355846d7527257baf44d656839135782365f2b8883baaccf14667cae3eed)
(br 90
(k 7 11 0x23c9f07eaccab44888a347eaad7611f39d2c79cdc359969fa572367883c4459c7ddb2f1e63b5561031f4fa8c23cc60eabb29cde11e3bbb55611a92a3d9e1fa56b3ca0a3e5055588bb53f1324a8fa221dd4d0ef2591876b3cf348e56f7)
(br 85
(k 6 12 0x3dccf53445e228d0f222493899257baf451a26ed22a4fd4949890c5d133dced53c9aa2e909955e4fd172263e0f2484ca9311f97a26890caf75ecdc11183cbd133dd1a226933dd7a47c9ac4ddb41)
(k 7 13 0xed19e3deaaa68cf569da9f1da0e31119433e568fd055a93112504d69092b495ee19e8acac3dcfe2051149c94f2bd0bd9286797676a065624cbb3b52a17633cbb92cd53f03ca05114983aa4e3e445da06e6b1e59e5dcae5e29a92cfc0c6af9bcadee161b2d35153b42b69a2b457caeaa752ba1de9a42ce6b715a95c96268d)))))
(br 94
(br 75
(br 133
(k 7 10 0x15a2c521a3abc2be462876722e0b4f0b19bb3c126772429aace63918309632182cbc126652cd620da4d90c3c1e64615ab19692d9083dcb6071f0da1e62a1e481a465248c908f30f4148fa5e56cb4c325)
(k 7 12 0x15691a5eb125a908fb4dd62cf23e4a422b2b3ccbc4a65705499295383592bafa6b2f1614c6570567891444a8c95ee8d1054f937678cf0c650d514fac43ba071f12a829ef25919fc4a5119687bcbc97b3df63ed1b0937bcae0afd))
(br 87
(k 7 10 0x2549494e20d9e8592b8ac4cf712544d9e2529333c49bdd1a33d6e162831e6170f11591895bdc9ba62cf469297e9130b6cacf28aa4c1e526cf5b83cd25250ee22ea9a14cb3185c143ba9e0ee617b91324a29d3c428c26516e7ec1d2642d62ab)
(k 6 9 0x4fd1367ab444d9e2251533cf2b70fd2344ae2ab7828fd11649adc679ee8d7da7c3f489adc5bc2d1247d2f0f28b0de2fd4c5b8be8fcfd26037d4d4944bf5ee2b54f41c98c2d62ab)))
(br 129
(br 70
(k 6 9 0x85cb48aa4a812222bcfb60a544f96e8b99f130b6cad3e12b2b4dd5e15f5d12240db62a48d175d85916d95a4a8167a1705)
(br 86
(k 6 10 0x3cc28e4619e4cc8d2e147231471764a0a7f0972d576588972d59f3520a5889167992b72469b81855f3782858a5e3f0b)
(k 7 11 0x19eb725424cfe5ba8c4d55e48d294d5f6b125242e4a22a454b12be8e2bd9eb795c14369259a893032cd6529f2dc58b3df6257472de0a20a4aa3e9323e0c6af2de56b164d741fc3aac68e1ec449629f1212c52e2e8b183a4c7da26cf9a94733c83a8e67bec4990758b256e07b4bc7e172d)))
(br 89
(br 133
(k 6 12 0x9720a93037a64ab428993b92620a3bd2449c952f2f1057e9053b9268887720a9392d3c92c3c20a4acc497a273525b213284166252e26993babc2be5e2ac25d12b5a492d326431f)
(br 91
(k 3 5 0x43c2156276b24c1)
(k 7 12 0xed25276a4c23ea325593170b164947829474be5a768c925b470b14bc44a4bb55629cb13b5e74314e2acc9588b5324ab3e82c60e9f12625cc72f0952d53e2d4c717162ab96849c3c5894657b24ab1133891340ad5db3522276a5e8295679847d2e769265dcbc95a8898bb4bb2542ee222ec9341d5f139aa3444dda558ed2ec9699282a4e5e0d64f946ed2eca741451b2453aae2e0b589bb5e6fd)))
(br 79
(br 154
(k 7 14 0x67b04af12f998ed1622eb3d252523cd294999f2b91a5c67845c4e5a41d13888cf20eb157aaca7a5683a2644e2a0659b46548902a341c4a865205473108ab2d2257c4dda0daad44c319461f55e4bcaca595e4bc1d62c914615f3135a264454e4ac9595b1367ad45892f67867cb464a8c51a0e33e5e9749889ca44892eb112251c5497a26cf88848ac4a7c544bb3d96fb)
(br 144
(k 6 8 0x10747d171972309791905538ab25a56a5d62252c94147b8f756c8cff430b164adc4449333d2e2ab1f2aaf7648292977bcae0afd)
(br 139
(k 6 8 0x4451f10544e228f8ed33d5e8d028e571582865ac444d2b96996ed64adc4b59e2c32d7692d8385abb656048bb481a5ad48988151b263efd)
(k 7 11 0x16a3dcb14bab464a0b5d28e2c4f791cb491873a58f752d6aed25a8881c64657e5a88bb4e63dc79a04952622bcb24550540839b052b5f49a348a8488f2937d81b47d57ac451bb5922bc15e6f236bb290af4089112324d473e95a79a4c560ab701c481a5bb56a297293dc97a52ed649117da0afd))))
(br 74
(k 7 12 0xb1246bb0a6a5a651dcad919fc578b124d562bcb0aac559de5a2bc9712e55aed5b0b0ab2b61658adc0ca930ee83aed56fd0b15b8b155847d92ed5191320c5baac18d0612d32c2d56b114b55bb55e42d0f15e8d15143cee195071dd5eab5dc5c2ed2e3b4b164830526af468fb25c49abdfa0f2af2c4498a364bb56f2b)
(br 69
(k 7 10 0x19eaf2ac4adda1fcb78aa8c1572d12d3295aaf85857aac65b25db1319e2144b430ce626af85c1467a162dc7b99efd15a2155f0b82879bdc57c2d921ee6d089add0b499f43090a83bf449ab55642c7eaaca70ad496160f2af7ea4c7eb3d2f21)
(k 6 10 0xb711f46932bb16a2570520a5ac4e222d63ea721e6496a418bb0f25a9ec64a0a632167ea0d223b4c9217054c91311353a0c82a26bb46abc768ed648c93f864bb49b9931f7e96ea3))))))))
(br 86
(br 100
(br 152
(br 84
(k 6 11 0x4bc498eb0b065a9a9342c4f92723196f3a88eaf710e0d6899eeaf47c7bb2d029d043abe9397a161eeaf32de628e2f15)
(k 7 14 0x1c40e33532d1f97a421c562b328c8b1163f9214b962c7026a5cc70c7919e67f7b9170e63ab1c638c73da5e1624ca31669707f47b1c40895a4ce28b8a83fa8c4f93542d6628e85c4485c7d8e97589b48b93531dee21c8d1967105f44d5e65a05dab50b74f87b2168fa5d8e24d1f0fe5bb2c36a7cc75889b0b7659cc8bc55029d))
(br 146
(k 6 9 0x16e4bd2354a052d1e70325e31d0391c7c918b8cae5e4be231517135a2247c55c458e0fe57d2ca78814dd5f05818a5abc52d5e15e614b9ee430b)
(k 7 12 0x8fa8d052568fbdc8f91f09354bb627411ee8590b8fc8444e1631c79184a97bc442dd3e5192b47d2e0958f9fd8eb11522271f85891a3e3ce57517b8a932c89c7dda2564ae3e97589c40e32b7b8714bc9fa56f7223218f8a90af89c2c07b57a64ab27d8e54bdcc21e68bcac5bc4c54bdd0b085c0ca940855c2cc31f4e9234744e8c2cb0af548a990c4c9f863958899465f8b87f42c85984a990c7ddb61)))
(br 88
(br 75
(k 7 11 0x42e5a8f98d0323e4992d47e16b31119a91f81b3c7994947e463cc8fc8c3d9234bcc64392155c468620f2d4bd23222ab9a8575499190396c7e16c713e679364b60e287410cf85cb63e33c7988f98cbb919fc48a6c0c31f33d0f9686d2a66182c2e62bd)
(k 6 8 0x2ec4788897b314fb1c6390f90867a6c5dadc2ce162cc9f5bc4e927908bc2d764d50b10b4893f1115588888d552d85c7d8e17c47e16c70a4aa65f85aed7aab))
(br 84
(br 90
(k 7 12 0x1153b489b3c3b56e97a2e8599f4b2165b93e25d9f2312b27e5e91a161672f44c31a8e2e2ec40a8d9f1f112117a0a1d764951324aa367c0c7988b5b88928c9767b2c8793e1da630edafc4d6e21f2f2ab138b8769772f25f1f11276c4c2ee5efb2c298a4b0f43840a3c9724689a7c57e2640c9a9f71339a1c47931449021d4811e49fa570f43a8d9f11)
(br 125
(k 6 10 0x93010e737bc453ec712f3292f4553ecb10f49915222f74faf440d768a91507f81aecf2b7222819234551d12397a2731039c8d1b255e8a0a6a6522aaa9e596cf)
(k 7 10 0x13e49a2a28c938f890d547967b2c445ee9086b48682484f2bd13e24a53a266b4988f27d8e49485c4c4a90b89a4d6e16f1323e88d549a9322dd4f3113267c95768d1ee5e8498939089395b2d9e21d0b24a76a16b7146908ed898a395b3cf24bd0b45d1f1668592f43a2f11176858f749af44965e4961676adc1ee9344d5e54489cc57a8fb3d1b0f)))
(br 72
(br 94
(k 7 12 0x4145dbdd131434d57649496cc6169702fa267b1cd767baac177319a85d9e442e96979ee8d929311497b976678f733cdb2582d44216972165baae5a2dc25e630b82a24525133ed6e081c152691cdc5ba471326e4d62731247254692b25e82cc491a174925e0c67950e4685c952e44d1f1179797d5715)
(br 99
(k 7 11 0xbb4ec2cfb1da798f62eced018d773797cd50e23c43c7c3dabe16b51da23ebb23f0b3b4f612f88a24ed43a5c8fa0657881aec919e6f7a886344c97aee2a4dd2376a3448e3e5445f1da44d218f8bb978fe22ab)
(k 7 10 0x43aec5dadc4b91f4448889345add57210e644c5ad2485a2b2d19e76a2a3b627115b91316b1f03ba26b75ad2447c5bc4556955d84d845ccd135bad5971723e18e4679890c8c5ac5d0b2a224e8e8ba17055d83fbec85a26b5242496a25262a85c156e24a8fa5c89ad489a4b050b782bed9f03)))
(br 90
(k 6 8 0xb30ed25cea3b4e6c719e769352ce9631c679ef354b88712365a3ec75d91f2ed0b33e06710e633e065d8bb318af40e1681)
(br 75
(k 6 10 0xb331cbd10506b9bc8d7a1ee82af4fe3de6a20abd40d1f091c157b31859843de6a818bb5992f24705639c42f4678eecb9187bc8e8621f251ee679db319a8c713130af61721)
(k 7 11 0x2ec63a5631e4648d76116612269bb1c40a42bb85885abc3b50b4a9614097abb878bb7d9e4216599857a081cde167da466163891cc40c69591c7c59abc91c0c33d0b0d72330af5768d0935d89d1d427f237b9da770ed0c3233bc7d8eab)))))))
(br 146
(br 74
(br 100
(k 6 8 0x2dc5196ec1129889822231f8eaa447d265b89b305662231d54c2c26d562accb10e49b055210260a4ccb2ae65aa460a6685c0d6e9d)
(br 96
(k 7 10 0x1372917a2f4af95bdc579370b1034ad525b89796ebd0c72b57aec11a937b8bb2a64624d6e17a6585c3c4f92f05eca54e9f4d893549332225ea07295bbec14e49d74bb40e52274bb09f5784eabb235ebde8612629c932ee564fe07295b84da4c4da42af13632af40eaafa7c0e1705)
(br 84
(k 6 12 0x12324c5786f4983cd268d08fa5e9f9ddee3cd2f49aae467db1c43865498f221df61f72f42d231f691c451a27430a228d55aec859f62aa932ec2ab233ba75564c449abd0321e91c451ab7)
(k 7 11 0x55b1c4161655aec3ec3b95f052ae9643d052ad7641606b709f3f879a5cab1569d2ed361e50540c52d5733089c1d56bb5b8b725c21e8298d5e5b95355d3c2ec7f2be0a9b85af457824e167910b2ccc28d5e87b837abe17053ec3dd5e0ef0b26d26ab638832168d24621f4f26e167912657aad7699))))
(br 56
(br 84
(k 6 9 0x9333d5633e1e16f1116e937d8cf5a9b47da1e6492b5a881d8447d6a24cbb3cd46960ca5aaeccf97923304b57bc742be5e1f655c4c3ec9749956f7aa8fb257231234c956bb2dcf29d)
(br 96
(k 6 8 0x29c64abc9f1ee52d4e67a06b516681863a4c67c14f75790533c4144dc8d5ef74fa3448d3e2dc5ac2cd616a9f7b92d14f85c0e0a9d)
(k 7 10 0x20a9f20b032ec949e682849c8d7641c9b22aaf55b1c67888b3e6a1dca4abd8e12ebb1e682a749ab3e06b520613a7b9053dd26ab13ab510b2d66e1368d40e4655abd8e4bc5ac2c91926c7247035da640995995657b1c5990557c0e161e4b32bc15ec727cfa910795987957a3526c9)))
(br 96
(k 6 8 0x3245d9272f0f763849a357b2326acf0b340cbd998b516b0367889c0c2bc825aaf652b70b38782ccbda5a6d6a485930b)
(br 100
(k 6 10 0x2cc1fc9b4891aaf122b70b70a1a464282abe062d4aea2682a42af63881264b559c2c23f21558416170357885c844866685c0d6e9d)
(k 7 11 0x63aec4153e81adc2756e859133de6a22aaf32d8e19e85c1606b50af27d1a5761e1ee9f7d8454f2932ec46936f7558559365baec5b936cf29e53d564dc2c678ab26e166d82842c9b8a92ef70af468af8596ecf1564daed6abd08198e5ec2e0a2ec899ee2be0ac704fa170594af52243d0517a87c2e4299)))))
(br 152
(br 74
(br 100
(br 118
(k 6 9 0x1fc6593a9f25c1cd26c71174ea6c274ee4988b42aac9693542d2e47ccb518a342acc518912784b1dc55a8d0ab7)
(k 7 12 0x304608824ac4129a7136aa4609234bd4d54c7c1671f24eba1d4b72ce5b0b11a23463d355221ea918e549d556f7085c451f32c9322e6fa78632de561268f9974f12665c1e9a41c4cd6f2b0c69f85d60a6e5ab1079c1d0b0de9b5888fa6d561e697db479cac11f2349d5c4d8ef1f32d524cc1dc94cad2665aa56e9d))
(br 130
(k 7 10 0xbb0ab2de1618c7b2acb75daf43dc36a5b0b216fd63857c2d7a26d0b2f45ea34a3a5e95bf576991fa44d0f48cb75e89b3f42be568ba344ad5eb75d89d12b57a34fd7b887cb44b4fd90a2eaf0b32bd06bd85b045790b2de9e2172145d364e88b9ee5da6cb7176449370b968652a29b0c2b690f96c2d7ab1)
(br 125
(k 6 9 0x163111ef2395b044451a7e846a4e56bb0a2127294686317654a3656b7058aae2219696ac4afbde46c7246306524bcb75d896a6d62bd)
(br 135
(k 7 11 0x45c2ac55aa43bc2d3a42e5a4d44d5235792f8884798526a946aec45e9a42e5a3dcbb0bb95c8d1742d1ac113a968bb09359c2c2bc9394a16a946adc3f96e23e264615db051a1dc1845db066a654b460a3616bd)
(br 85
(k 7 12 0x11348490c7c8f88357c5c498f727454a4cb13b55ec710b4a48d54adc0bf3558af411e57aa51a45ca94e8af1dd177685891f23f0baed5454a3454a742bd1f1b5321c562ed6384e91aa95b885936b15ec8c2dcaf5d91f2ed0b5e90b1eeed22e76aed3222ea99130b26d632d)
(k 6 9 0x15ebb12618c935d8a3256935baa42ed5e42c5797abbb3854b1c5dc5c2bd772b3a85e95ebb42d6ec11e60b38fac61603a9e72d58b1c4b4c6bb1761364be6b692172d58af64697))))))
(br 94
(br 130
(k 7 12 0x13f2322e2ee475112e43d515da34454cf958b3b3d2909e4f99e5dd464633d151513799ebb8ba6c33e5e13ecf89bf49191533c5393abb958bb8b8cf468a75a956b728e48e9e15616abb2ac97318b725cab3bc8e5e16a4bc8d9e53ccfa99131676b19e10e8197a1ebb2de2f0b)
(br 88
(k 7 9 0x9121e26e25c9b4591aa430428a144d9a90f3ec3a8a2ab54d04368cf0a787c2d0a5499491845304654d88fa5c6585cb44b831a5c87a9e1624648ccf4b935150ca25c8726cd5524b5230634d52b54e468b9bd36b5)
(br 137
(k 7 10 0xc114e4f96ea916e9d14e548b74eaec29e465b8b711b3567c3c4388d538fd4f8a9a6a8d25e67a6a655488d5bbec859417e92d5b84f099a3e5db6d049a99552ab11a1572f33e161772f33c67c2dfa22ca7082ab21d521ccbb116a9087a7e4f5da16ab0de3d8e645a9d6eb5)
(k 7 10 0x1571f0cf9ac3c8fa1f0b26a25e1e33df6558a919e13576fb115549fa9701dcbea92eaae822a4cf152bb1f6fd3285493a26b375dc8c3ed0f889375ba1d1a42c6354cb3067cd577232dc8fa2a1057625ca9408bb454fb28b0f888cb5ba1d6b2f))))
(br 84
(k 7 11 0x25cfb16eab055c4493639948f9963ec8faae822dc8fa1c2de267baaeaa9d1233ec95966adc3e5e31cb719f0f8985bca4cf24687db6ae2472b4fc97947178f85f0bb43a0c5544d43966a310f4fd7663bdc45e4648cfbaec4e228d14189a3e18ef78882ee5e33e2631def117d8f7226cf1031f2268fc2d2919e33d2f7b8f721cb7226cf7dc456afd)
(br 99
(k 7 10 0x6f21d3abb0f77db040bb20a76263f48d25a6d25a48e3e9d7baac1bd3a7e9da08776b2e6e91842d326f040aed3a872ae2615685bb455a164b646bb7bad4919237d86d9690b1114b4daab26a4451f85ad5dab1)
(k 7 9 0x4153abb30428ddab51056090b2dc82a2a9d04f89946ed5aa2c25afb2ac6596ea325d621ef351fa53bec3f4de46a2f0560a7c42e5a42e1e4b60a414ed4d59612e36cb4ed58846c2c8b91321e16b522285c1582b3)))))
(br 130
(k 5 8 0x2f50b2ec224f75e9231fa8596f1316f2b5da445d88917a9b7d89b10a57ade56b1)
(k 7 11 0x79a16bd25e79a16b1031aed620c6f742d1f06395ac57b231522f42dd3a5e9db234b51218e5ec8c3b87726d8f5512f2d8f84e976912c60eab0a95b92360855aa44452348af44ae3a978a991b05ee2a260c745b957110bd5b85ed4557235d842a9a246512ad3a27c4dcbd7b3507f26cb70b71269f95d568e1372f04eaf5372325f2b7bc74a389b978894ac2ec975ea6e465bcb562fb)))))))
(br 136
(br 92
(br 125
(br 84
(br 56
(k 7 12 0x4fd5127efd0f2bb03ca4d7a24d5a0f2897eb3c1ad3e5b87949bb411b4fa7ea715d44b3d7a569337e8aaa4b3f76c4c5b847adcab20695a4e2a41d2b768ab2565852b1cc5262b4f99a2c9fa5622b4f4ae929367b345584bd3337d2526454fd4f898bf42b65e224ad91d5456c967ef7)
(k 7 10 0xa78b9bc08937a2ddab714e4fdda0e6bd7ba7c27dee2068b6693911f3f89b3c4f8a73b56e1dab744ccd4988da5e24e7f131034991624e56cd6796c3f9da5d8de28c4588b9fd47151138b92b51bb56e45ced10676c4c51bdd3e53cbb0ed5188f1da6f8989f23c6f7ba255625c11e639fbdc3f4ca2f4ed262fd4495b1312e47831cac3c8d2408ea5345b359f63))
(br 94
(k 6 9 0x33c7baac398b181a7cb70ab27dee67bf424d6e3dd5624cb13dd3f1519e3dd1546851d129f4bc9988997bdccf7ea5c878ab7b99e24c975893f4ad4ecd)
(br 129
(k 7 10 0x20e9f96a44c1051cfe56fd07f1653e2dc51dfa930ad1b5927f51856adc40a4d9b1509549aec45d1e0db152469ab345192e4acb4fe25a792453e1e41b4569e62a914b44991ecd5bac425d626686d0db2d12ead3346696cfe454b516aad0ad49b34e20f649ab4c109356b356e12d82a2644a7dfacf)
(br 139
(k 7 10 0x33467962b70c1245063f4e6a714a53aec4bc8f7e8a13f8668ff155ba8c16e324fea38a8b712f7ec4c7e96ea314e4ad46cd7699e8b1fa19aed0f645b3d6e64a5441891306263b54626acf3b451ac67216b351da67bf4e64145b9fa1e4c93fa8e2a9f)
(k 7 9 0x3b4bb0a3335da33526b719a3356ecf04bd6eed9c85192eb133e5a18c7324cb128e2a14631bb4a712997839cfca3c560a937e9551927d2341b5621b59f2d14e1949767bf49491367ad41f52251d1b51c566a9f)))))
(br 130
(br 126
(k 6 9 0x14e59c9c45d7629cb28ab20d4944a7b1767c4c51825cfaa322d3e45425c6f8ad3d2645d760b62ccdeb70c12d4912d8c1244de9f0b337c5d4f2b)
(br 91
(k 7 12 0xcd122669f448522609274ad3f53d2f57d9a8b1174852222e215673d608b34ad9aa710a27a7d29d2d4850325a9ec5d224acb329c4fa2e5388ba7cb337d1d9ab11268187d4292b2b4458debd12a1bd7b2d0ad95c8522608ab23c9311755a2d9acf1638b8911e41e526af2be15e9315f5d878de8b0a3146812cd6267c5c48a9e560fe49af4b307fa19661e5268b45e0f15)
(br 147
(k 7 11 0x2c4a393b4fa2f1503da5c718189f282973194149b3c33d226092d2d494b36c3131154f88b2d59e15695b356619e8b29d7a25a66ac4cf167158bcc47b85a982cf3dceb250b3498bd0f7a9c855622cb5454a18b5a9bdd3f07)
(k 7 9 0x10719a8a9ee48d1353af50319a14f45a4e2a5d8b353cac1c495ace2b1703354ebd9185894ebd14f21558839fc4899a244cd3eac45a98248c8d66a9c22d2590bdd3e24a45af52122a2bb2b496062457a22d25909c59f43))))
(br 135
(k 7 11 0xcf9285594367867d0e172590855927255ebdc15caf11b5f22a8b4988aa4cb15b83ca2cb5678b70792d48d8baec2f62a19b2394a4c24d7a50d3d3ac2c4ad4390891304a94a89366b3e4b0308b2cc4965276aa493a6a3dd52bd18217a798a8f7458a976ced261ee8b2a654d26bd0eda19213b4f7a9aa42a526b355890a4a7912140cf266c54334fab115259bb56f07)
(br 145
(k 6 10 0x284cda4a3e2beb529e7a19a569c64a29e4227caf15ea715629e7f1f22a5792e27cab668972ac55cfd53255ebdc5b8cf5a93d27e42cfe5d8b567b364b03)
(br 150
(k 7 11 0xa716acf3b4679da29cbb9ec5e262d4972ec4bbb656fd10b459431434bc2e4a33c578deab1561bca1c2d2f255ebdc21667a0c8599e97928a3a2f1542c66a5618d254bb3d1642c6688f26a9f89b3d6b030ab15649a5d665e858a84ab8b8cd0973ca4c25e430b15642e42f7458cd1665eac4334a1a5d622cd2585c852b0af166cd58c5cde12f2b19a2eccd55c5dda40c55acc7ba7d6b07)
(br 100
(k 7 11 0x42cf70b5147178f9eefd0b19083cc5c3cace2a45c2b4cd92c56064f5ef4109f25e7a5a88bac59a19a6f2d466ace2a0334fa9322e898fa7c95825cf21f59a9309728ea2898facdfa4f48393d41cfa9f22dee454b101f53ecd588cd8ac1c588b14fc4e075f)
(k 6 11 0x45c9f3dc5d84fab454cf449c3ecd53ecd67c0c5e93f17a495da7106f9ec855226a9f2cc22e793de2abd1da4953d454ed3c9eea912257966459522f457e7aa97b97649d3d58c860eab)))))))
(br 80
(br 84
(br 125
(br 103
(k 7 10 0x40c19b3f9893f40e7b5f20619b310ada88871fd9b2507faf90f3d9fccc498793048b32e071d09b21e8a21d5f348c12e92f3de3a2ddda25c31a2c438f27ba4c46d0e475ee9b5e8bd0811e4715ea4cab0715ea6d9b49)
(br 123
(k 6 10 0x3f45590e27c66aad933d0ab66c9419a9fa1e7a3364a099cbd0e224deab136318e69f25e494fd454e293a4af411da98c9919cc9da0d3e10646d07318e69f2bea79bd56c7)
(k 7 10 0x4fd933d0c960bf43893d3ca264fd0f43af45188bd6cafd250e18e8716ea30c78bb34fe21e8728c81a56cd49c549fa2e9290f4fc8ba8c8e9fb1344887a7ebd254a3126cd9589fa7cb7039cfd7a5ba1e7aa713d438519267946d6eed)))
(br 135
(k 6 9 0x4999e24c9ec2c609169f95ecf92c0c55a7e9893f92bdc3b56e27af7558f70bd65a2c9796f253b52707)
(br 145
(k 6 11 0x2d59e22a9342c51b3e4b0315629d26318228e2bd06f1c53656b36921571d3b67e4fc29e433d3b62647497abe8ed766224cab23a66a6c8a8716690b19a71aeb1c544cd228bd156cd38cfe4af7)
(k 7 11 0x1134ac8bcf44ed2f8dc54668b711d5baae26ed08ea8ccd67c0c438c74988723a798a821e7eab76c1c4189da0c9dd2553107af93b41cfd0e4fd9e0a9a666f8389e9be2644e4abd13d494c241d1337b1d56f70873360e25437b349ea4a75858cd055304df330ad43a072520685a2d2606f9eccc20e7631d0e1fa1550689b1d2647441a273d55d05eec9))))
(br 164
(br 125
(k 7 13 0x17b1513e4acbd67ad41e57a6394e2f59ecd0c76683de3ac7609fc0731fc798bb35625a8cf60855bdd8e25227e46f709f58ad4225eec13357a9b1038a81e53f15105948cf24cf2bd4885386358a7c27d6267c0c2248719e798aaf56a19e9509567c0cbd60adc1da53c5c9f5a8931ee9f6089514717127035b822556f70734f956a76384ba2a93112a725299826a244b99a9397bdd7afd)
(br 130
(k 7 12 0x67af42bcb32dcfa45c8b5697b1516e19e1126794f2b8aadcfa8506789f8aadcfa5689cb3c33e561fe0e1fe2f155ea445e891af4b13dd362b49f19f032465387b67af56eb512b5388b67815b23a8c951313e8bc1cfe45cf725692a4c0f32b3e96a13e37d1c7f1e62eb107f2529122d7acf4db341272b167178a913539eefd)
(k 7 12 0x2873349cc10f223ac758c845796a2dcbd3cc541e5622dd9f0318e16a9b16b275ebdc4f52f11753c4c5ebdd120c744c4d56fd22a456060b1909f48b85855c85ee1ef3d48893a4d0316645c2c63bdd821158bac449963033dd9a1169344c07f8bacebf1f7eb243043793d5396a1fc9b66b1c538cd388cd2d53614ec1244cd2d6262d413e7f26d2315136cd92af5ee16a37ac45ba4ccf126858cd67c960723)))
(br 100
(k 7 13 0x10b3dc910c79ec5442e5ac109f3f8b349b348ba065998e928a33dc59ac50a48925608599fc13f258198e42d66930836393eb166d742cd3d11711a85b1e7a618a828d66617e86393e45d0b599fc45cfeb16690b3dd825911f0fef71170b23efdaa87f0fa59adc3fc5d0b0fe47d1349bf47e8a0c4d8e42d16f79e883b34931824889366c2e4b212165b859c2d820decd2dcc13f89e9647d1f6cd4987db1d6295)
(br 148
(br 94
(k 7 11 0x13d40caea0640d6a8b885a449740c85b367b070cd9282d6bb1327f257bc8c92a061ee8b16a98c9c6096ab783c3c53cb56794e2d6261437b91549d268b2d60e27e60a9cb5988b72468793f81d464b051255a92b8a88a926913051a162b519e92b0536206c1081b3d0e4dad56e4bdfafb)
(br 144
(k 4 5 0x83adcc111783cb445e0e91a1f3d)
(br 74
(k 6 10 0x2dcc7053cb58e2173d4b4ed5ba443ed6e3ed8efd2568194f4ad0516efbae90796840d669350c7d8deb72070b9e90512b40cde63bedfac11265389333ca76090742c85c3d66cd)
(k 7 10 0x9b3ec304b54d923668fb8ba7c679624f56a26d25608b52c59b0312d6090b43c539270566acc5a88bc1c4da173d969234159ac70af658fd2bc4b5223edfb035b8611e5663ec82c54818a748cb4fd63858b1c83a168287f87acd9a59))))
(br 156
(k 7 11 0x1053f4818bd7b9212f617131fb1f067cfd2f45e26053aad8e29d7af791a1e2c49333ca71fb138285b9629516e21eb7588b12dd9f0319e5389b2dd63170b129e2e45c589ee634f8b14389b1629555b1df73d085a9c53c8dee33c5899eb502d967279f89e91a5eadcfd95a9c2f4afb356249cb75399f178285b99e58a5422b5f5bc5c3f54e5885691a4d8c67ea7c4d9faab7bb1df731)
(br 68
(br 94
(k 7 11 0x7bb1c89a3e3ec9730bf48587f42e2a7e92742c7ba3efd639e48583cade2a7e89b42cfd418f720e7d9ef153f59642cfd89a447ba3e414fb0fb2168b898a70fe5b91713acd75039e8fd10e3ee275d49e62c110b83a3e42e2621cafa0e819ee6f13621d966787353adc89c2e7a10e9b1f64fe0a89add0b23e85bf662b5)
(k 7 12 0x30496a2b1716a60c0c40d82b31ee44e167db1c2dd0a63882a06b731d2240cb331d6a0bb3160d743b43f523035b96623a7ea7c859fab307ddbcfd027bedfb5d4f96681cf5821ef231ee244c1aecb4589ee8a8a79e9fafb639643b43f663690fd9ed456a81))
(br 60
(k 7 11 0x25a89b3cf712d589ee204bd67bec899171ee95216bd3b60f550b3669075e84b99abd498b776866c0d2129e83af61633493af46397b217bc94304b71f6b11f64abb44ab3e561f6b113d4959af742d8e125599fcb70fb40ac440c2c16ab742e7acf818679ef1d0f745ab456c94ed908b133c2d45aac6aa22a9392c9c8f845a669f839153de4a7f24a5a8b5206fb67add7b59)
(k 6 9 0x334c183a0ab309ed7466cb5ee24ea7828872adf6c712621d6e334b5588cd858c1334b567c0c29eaa244c121e82b364b21))))))))
(br 100
(br 86
(k 7 13 0x5a81b4ff318b89f2dcab15659c5c5992725166b5838918a3335272581865a8cc71529313633606196a33366a4958e7f7dc548189f7d92e13e55c5cfb63898c5c9989b8bc1c4993f033ed9ab10fa2cc3a956c75a8a7a1f21336070b03fb34b516afb267214f828e769f07544d164d5f69316a4d5f687548b508a9cd3efb19a7d8ab89a2d8ef7)
(br 74
(k 7 12 0x1e41f60e81b044f60ea933454859952936099b1f20e4f481b04fa2075d107a3cb457d2d1365bc152241d8257d533d8bac49889ec85033e91618ea92dc87acc96aae4b0b18e4f89eaa4cd55866aacfa15f89aad16f715d4f5522ac8e81bd26ab9eaa5ee131ae88ba6cb79ea442ad513de3a1571b5455d9eaa418e3a13e8ba6c42a2eb79eb0562fb)
(k 7 11 0x1155292d4896a42d5210e5ba16a916643cfb54a4d9a304cd0cd819670b3ec945187dac58e4e4b30fb8ea5ac7428b11622c62e2c58f2d488828aeac5f67ba7c58a2682acd8220a85acc559f644e167bb1d6a28cb72ac214839157da45621137ea456e13c9a9848560a7c2350b5a949575822d60a0b530497afc7dfab32be969825a844e16ab7b8b1136ab7d8b52aca57eb1e7a89)))
(br 84
(br 125
(br 86
(k 7 10 0xfebb17a930793f83cc5d1e07f66c5444e2eed4587f19b5149adc898a38a91731dda1cc0f2718eaf5ee9f1ee638a70feb731c2a32f2a9eebb4687f18eed18ef727e8788ed454597aecf23b4f727e45e1e495131c65ebb13e87a7ea75aa1c4d6367b9512266696c24597630cda8a2a71328971028f27c81a5618e7e46d3f39a1d6a5151d11343cf426ce265d84f2cf)
(br 74
(k 7 14 0xbb117589bc932aa2c4ca3b4f2b70de08b5ba249b25eaa2bb311fb554f4ca137493cb3c5d84f49b8bac4de2ec95b052618d2317703256935b96c5d899c74cd5b9620bb0f73b93695b3ea31d334fd0fd4feaa3cbb6922acc72de4a71176588bb2367bac692928ab1eec727a7baeca227e2a72f27a76cfdeebb0ed458ab8dadc3b67e7bb1eaa2ba7baed1a87)
(br 68
(br 158
(k 7 11 0x1975f2620aa8363846cc455609315ea7ca3a9257e26ab0819e596898b51fa79a4adc48d9689913998792d692cf28240d178a8a895181a7f595e88badc4ce069faec2ee7e7b8f2bd2f84bdee33e374128228c55504be791462949ab5a49174fc9fb1c8d8533caf50640c2f6372f0bd3c9ef5f2eb3f8988b9bc5114641a3439ad54e87)
(k 6 10 0x28d1b5b9154383ba1deeb50b62ecc743a3444e7e4a6364a49499f13a2a2abd28e99a2a2ecb513b54d3e57d0ec77bc744fd4633e26226cf97867ad45acfc44d3b43b1deefd))
(k 6 10 0x4ad0743c5459e2f44ae3a26d7b515d8499e4b776cbc949db1312f33d3f5d8ab3b58e2a28aa6d7af70b56784989355bdc4fd2b5ab3ea243c4db3e2a31ddacd))))
(br 135
(k 7 10 0x3b4ae846d75db071ee2d6065745596e8b16e55ad4ed83a2411a95455165a94153c5396b6350c5acfdef310bb42ccf25e0650d2124648d5667cfdee182932ac5d9dab78385e8cf66c0c499535596f0703bd0ca1cd4a1a473f5d97af738c9433c4997621e1625caf67c96060b551a1c92b3c4d64a42d1a937b85aaec658cb2cd1a9316a2d62a76ade0ead)
(br 145
(k 6 9 0xaba4a4ac704f99ead5a8a33345da1667a547192c0c89a165748d2d66218f3d29ced4a86397a8d19eb55689b2b45595a20c9b15d4daace2c707726c5313e18d1e41936b538cfe4af7)
(k 7 11 0x3350719e33506f70875ea3a2671321c8da26cf7e8fd08b4fdfacf7b883a06b715183a065255331dee872267ea06cf9ea245d96308728e2666cfd9e176b71da5da1e0ead1da58d137b87945c67c6c4fd9e22d1b9ec4c3f49faec469fac7988a9abe46d7463bf443cf626f72a259847d0e58cfcf798c1d12ab))))
(br 96
(br 68
(br 152
(k 7 12 0x10f17a4586d3f4b30b73f65641af54e16667a544d8b35ba9c832362f0514e29c37a551713ec722c33d16bd4d91a254368ca46c5c1bd4e5daf56e29c4f84dcfd4e5daf47bb1dfafb17a216bd418b3518c72ccbd067c4d055ebf54eb5)
(k 7 10 0x2f43cc7419f033cbf45ea06858b328ca7878bc9671722c2dcfd95a9e0a163032cc0c63d903379357a9b17a7ba162cdfaa75a9490c753bf453936bd06faf96e678a714f2b10a30af458c0d3f6305ad24954d8b14f88b99e9b18efd5396df73d))
(k 7 11 0x81c8c1ae530f06f1e4595b85eca536fb20631d038588591746a4a14659a3663291292ed0b3de4a79878cf45ca71ee94c948b97a26cb79e853d1453bf65331828b726c59252650b719a9b1ee67bf6927911758917126fd5393d45c7ba3453bf53e14e589bc292bd7b94e4f54958a7d361272b15f5397717163035b96df695))
(br 86
(k 7 11 0x31c638b79ca4423d8ecd1762258e2ec9690b44af485b1d222cc524a748b1d9aab12167a06599054b58e2065e92d63a4512970bd4b8bd13e5ea9f051665ec3cfa05bd262a26d9a2ce0e334b789c162e156c77689f10236c0cc72f5f679)
(br 74
(k 7 10 0x4147b95621698ce61e2ddf617a9ece60a07f2dd0b98ce45b8c740e160fb3f96e85ce6628996a142adda3b61e16eed0cb2dccb3d7d8959f531262bd4f453a0f218290b1da8ba5307089a18bd33d365bbec4488b96e4e33c7daf47dc5d361768bbed6e85cc65a91)
(k 7 12 0x31cbd9690b18efb414bd9c85ba2b492f4f20651e56e65bed05156859f6c708bcb60e8591326e0a26df6bd488b740c85b1c4ba160cb2d46c3dd8c27cfc7dd450b4daf56a4b50516625aab26afb639694e57a8525a2ddda10b559f6ed2172d63837cb48bc14fb5ea44769274d41ed4f0b6386342c8f8de3ee7e9b5ead66289))))))))
(br 130
(br 100
(br 144
(br 146
(k 7 10 0x276752dcb30ee2766330abc3052a2e43aa55232d1032bcf6ad0b35083d9f450994ad49b341226f4a89321f035b87d5784b9fcaf23c81c3d5a9d172568931bc3b936b71035b88189b45d755e7d48810556950c29f91e8b077579370fa795bc0d3ac5)
(k 7 11 0x5b9627ba545b9153ddfab90afa5e87adc5087d5cabd16c50f72930b5097262c1c5b8b73f52650c5b95f4758a2a172fd7b85ba542bd2632c57ae56e8b628a12e4f71670b31424caf5c92f65897b2eaa4a42ce5f0ba49f60e274ad42cc50ad7b85cb36161966d4b58a8b98d3c284e696a2a5252d8598a26c91add270a16693a56c5426cab398af418b12b450b34335431559c2c4eb166317))
(br 152
(br 139
(br 98
(k 3 3 0x4b496a744e94715)
(k 7 11 0x2729b10ab707f0de48cfe95969972716651848ce41bd42cd4d8a2a5a8525acd0654092a32cad254db395b8a992b2d32e4f4715a32c2c546b70cda489f2ce5a65a6d121029b2dd3a17257a0c2b457934b940a8c5c89b22d5a1273789f22b3542b33fc540a15895a734785a9bd365b847ad4cd12a9122463ac4255229d55896a1444ad422441cde7f50b344f4cd50b056612258ce42c49d408a159c555f0b))
(k 6 7 0x62a2a8b13a58ad44e5627b88b3dc9d8abec669624b42bedab58582174944ad62ab30fb919154d879c547dac64e2bc6099a4ec940f6af56ad616c7))
(br 148
(k 7 10 0x1629b13a285624949ca2afb49adc142f724d72fd049add829522a7e96a1272b1253f8a49f526cd5092560962b32a2858b32c52a19b491fa83d7495d3c27556fb2172550b1c5b8b97e90f2bd8a5aa2648c1fd46930954e84aa74feb70fd5ca7df6216af2dcb530428526cd09f9dc9ba8a764b03)
(k 7 13 0x8125a658ff1717245d5a3ec9310a7f50d241428f2be2e07d489830315ec70a16683eabd22255827f92c2c7e98ef7027cafa3adc558a14795f0b0b79ecae2e2541727f5193632d6e32d3e4ac5c56c0c284fec77dac425a36add222b4b9254a12c41966f5088b23c7ea6d02af0a35b86f10689a055e918b83f54258a8c3f46d519173ec3ec956e91042cfa9192abe06c5))))
(br 96
(br 152
(br 94
(br 68
(k 7 12 0xfb1325396b0b11a27ccf5096b130589bcb54d9763ed3e0713da7d4f230a0a0cb583853b3cb78785a9f6cf51e273f0cd4d9fa3356e26d6221e6f3ed7626cfd1425a92337add4e48d1312629e462d6275f4759f2b0a9a47394d89f2cd2706f48ea29399a9b5892726d9e1bc8d15137a6d7644c41a6c58d06bb0fe87ace1642c39b3c37aed6f17)
(k 6 9 0x4a433cde1bc37cac5bcfe5229c3f936b112346aed0b4ca540d27f2de72083539a45386149a6616092a6cd3396790b21691a0f450934ca0f2728a7ecac5399e49cfe52a1))
(br 144
(k 6 10 0x67a2c0ca66c2cfd31572a710b969fa5c89362a644c98a5c8fd57820f4b8598a991078598ab9969bc1749d5391d334c59c845a4ca7166753dccf3157225a669fb0b1477eb1532a1)
(br 139
(k 7 14 0xbb336a33b0ba2ccde14eb35b92707b2dcfe8799ebb4acb44a8955d8a10da6f20410a579be5a958592d62a645194e598cf4f90b9d90b08d26576678b385826cb72309b2d9bd62224b15bcb4af4a9272dc5794e6388929d662dc53a652b0b0b22dd2acf50853a0c4acb4408c746abc4492aa162ce45b976678b313d57a04508831bd5e958598ab9)
(k 7 12 0x5da645dc94b512644d295ba9c379f68986f538f716acf0b2a7508a711b235c843ca1ad8e25c9bcb524e7e894a856ea7598af99f2306f6296f0f16e91d3c7ea5a4e646fb4acac42c4988d1bd5f291fa5888d3f5ee1be16994a83f52b290938ea46f727220e954cc2d422529cabc3686d204d2a714e50a658ac7))))
(br 144
(k 7 12 0x933dc49c9b45b3c949fa5ba9c499ef0724e5b83ccdea77e90b24cbb83ae415e2bb615ba44565431d4585d9bca14c88798e93067499233991663a854e24ccf2dc9929c6f5c8a12bc285322e4de9383b145e93a2dc9d2f539488f70795bb1417aa134b3c838a72cc81abcda2853b0bac8a706385a859a14f0b0dec53357325)
(br 148
(br 94
(br 146
(k 6 9 0x2745b8cb5d19e499233fa862749333d36126611e56e54d0385a849f849a473fa884fd369333e064fd032368193753e47510932cd239fa06b72769bc2eba71)
(k 7 10 0x29c469365bbec2269f4589b7d96a42d4e2827d94e29d6b2b0de5a9377dc0d6e890a75cea624ccf8192709393d760e43d3933c4f99e53d0c3dcde9192667a6c53ade5619e24e168b13640d6e7ba162dd9eb512612667cdd3640d6efb2165ba9e7aa1))
(br 129
(k 7 9 0x44c33e26a10af45b1433cb789ae462a172513a3f5722268b19efb628cd2764a4507b27cb74e89b4991349467bed8a6d08937a261728ecad3213643e1693137859bc2e51a3693b2310f4593737ade4a11e37a4c28d269f09349d3e44c4f4f695c76beb70f622d6e9fb3df695)
(k 7 13 0x1262856f2508d2dcfd5c8cd1365b8937ed754216e2dcfd49ae42dd4e33526a1598a28932bcbbb69728d12557a6c2bc29cbaa11bebac50cf579261be4a538937dadc1bcfb8ebf52b2b08d5787724c42d265389342e4aaf4a84ea4b5d1258589f539134ad07475269550837a4c379421bd26a706d9c8a123485a466faeabd8ac7)))
(br 98
(k 7 10 0x8f1bccf2bc1bcda911465b86f57ae429ca35c8772e52a29c7da56a39d85d1bc5b946955088d0b937a544da049e8811bd732b06540c4d5f1709d9a49304d17526a153913216919272514e22c93899a55ec709908b9ec5e261bc4aa3ab716ecf7d8af2dc4a93442d2b1d15e519b45d8570debb91837c8d265b99e2bc9b85a364b03)
(br 146
(k 6 9 0x50926950b750af4a3a468b8795b972bb18e1429348d7af70b72bcde4692709b5e9a54223572cf1424d837926a1638bd122af2e414eb33796ea18b8af43c57d3c5caec50b3e070b)
(k 7 11 0x2be89af4f722e2561754f2d5990b4dc8314745d6f13476062d4af9068ea9d7a1ee16f036789f16eb331d4e590b522d9e4748353af5420afade56a724e5b8b315f0b23a57ade27172be2c58e19ea18b85bac445d1d5bb3e06fb4acf411b0311a2556f2b679ee85857c8d2debb2b0b393857b3d6e284af85c5e7ab9))))))
(br 92
(br 144
(br 146
(k 6 8 0x66b3c30bdc2b4bd7bc9ca199ab717a3a8bd15a5e984754890753c488bb4c926459859b0b08b0df5d3e85b926919685ba457ac5)
(br 131
(k 7 11 0x12d2f458adc1e52ec50ab1629f2ce8e244af5b84f97a7927e4fd3e91216af49849adcc5a09f4a39ee5d837956f7938bb126f77e859abe1662a64939fa24e7ea4e2a161a9a4ca0bcc4fd0c15eaed4d26fd7b8bd0c2af15e37a4e16286ab11557adc4b9223ca4d8a8b0b32ec0c23a975061bd66af8598b17)
(br 149
(k 7 12 0x51c5793ef71e6a70cd45b3c1be8e454f74f8f7798a719a8b67c9c948af1bd6222d9e53adc1165092e578df4f8a89f11625d32937b9762449da4cb715e2bd2e37bcd4efd05b92679a688b968b71233788b29d9e9705b9bd2225e933cabd7a0de930de53addfac5)
(k 7 12 0x17ac517a42d9a51dfa6519aad1239695a19e08b32abe16852162dc6f62a457a4542f64ecf08124c6f2dd170b66837d1c45c54f71ee2647b204931bcb74588b22a8516e6f57c2dfb4f0852ee5a16e8518a915e95a1bcb71322ac6f45c2d9b17))))
(br 152
(br 94
(k 7 12 0x2bc539322062a4b4c20a740c555efd1275899e14f2d22e168a8b121e8bb3ca98838bc2d1557a1445d9e22e556288b45e1651c2846f5bb144de86938551858a1bd6ecf0b78bc2e5a29f0b7e8839e68b3ec1ac71378cf7dcac39c5e2a9103dcfe4e19c8b0b787cfe5244c1fd17071f653cac2ac449bc8d59c5e2a24ea125c8ba7c2c50a19c398c48b44a9d9e57ccf08b5396655c5e16cd)
(k 7 13 0x1627b99f2d2d44696ecd3f44896a24d163f6922dc57a347d96afd40c54428fb969fa9501e68157a9e7a96a165262a42d1505bd7d3b95a2685a9dfa16ea74fc29e2629c3796e8b8ad259a2ac9695f0b5aacc0950de8185abe7a0cf5ba16959688513d2c61662abc2c8c516e2dcaf37c2d2b2d488bb17667c9c2e8b3378af40c2d6a1168d16e56d242bd1a56a062a4544586f599032719eb716645c2d9b17))
(br 94
(br 72
(k 7 12 0x22ac51f6316569721667862a167b91889a56cf48cde4ac14d2b9c92b8ab1481c2cfd49abc3f5f60f6978fb576bf1354cde22683c9c7dbf52653d2516193a86fb91a7c3edfa53d5385aac41cfe22c7d0b6fb49852cfa9311540cf28b1bd5e0f6c5206cf1153e8677da4d42116934fd56b7)
(k 6 10 0x12b22a22a93a09621494acc58aa84959f6b14b9e41e46150bf4539562256e1074f9fc85a261ee56a712e42d0645b3c49d0b89a56935083fa0f2742d62cd))
(k 7 11 0x575225a85b66a342c6ba2441f5235d8a87916d9ab71425b8a12baa494f4ec8a9149bf45756e245fa951491172d12650bf4f20af539c4a15a9254ac4f92658d7458d259ab322a13f3d5a8fb7e82aa5a913f44fe4acd216b5b88fd16ecd22a9699a3edfa7919a969fa91a48a3942fd030a4ccf50b340e29f2859eb515e2bde62bd9e15e8b498fd227274f84f95f2525afb13e46a2d6e91ae83ee5a7ea452b03))))
(br 144
(br 152
(k 7 11 0xcd4e45e8c7569a44089b42cde918cd2dd0b2c8b748c6697b630b7a3cfc28d538e97aaf9cc5c3699a31459c2c3798a6390b5e8711bc73154ad66d1c5e99a9398a85c8e9e20cab20e65895399666f24e2eea262c8e2e99)
(k 7 10 0x9d2f4cd13a66a6ca3c9c8eadc0cd38d1d32ad0a14c94e284cf37837a546699ea14d85199ea11bca75bd243c8639e4fa5849513233cb737d2449a9d22c517a4e99a336520cb49a655a2f4af32c1e4fa2453293629432dc858599e56f4f0b7a09bc3369e254de5450b49a6425b51a3a165bc5e9307))
(br 91
(k 5 7 0x11d1f56aa12541f53a66acc13a669be925a8912d49d1b44ea55f703)
(br 145
(k 6 8 0x19a9b25462893cf448b15f70310b49d424b50b1277da752a206579269162b1c4f6a6a494395850aa29b49df61122764f534ae621e41bccf7da458abd)
(k 7 14 0x4f52b6397aa12540b525ccd4fd4d7a95a0654c7dc0cff432632720663b1446d1313662cac284cd8d92746ce631627535e9273158e0c7509e49d262a4b35661fc9b24f3d316063ec89b3c39a262ec489ee5daac89b3cc75309d33692b30a19398a28616c727b03b59bc8389d454cd4d8a9af498b1d03938668fb5313a66acc5260e53b1d038581e55e48af428df7031079687d8ab1d8a93)))))))
(br 126
(br 100
(br 98
(br 84
(k 7 10 0x32e2f612268589fa8ccb2be2e911167d91310f3f2be2ea10af21c8da3ea34888b21c1d62e21e3645a8d4329049c760e2acf341e261e7134765624443a849e8a189aac1d47f50a8c9ea26af099c4d1e5793d44cdecb8bd048fa7641c83c752f3b52641c76c4d561db1f15f1385855936245471f15f1308b52844d22af37b2e2f21)
(k 7 10 0x25eb9032abe1676c4c5b946215150de50ce55e12250a8df616e8532caf0cb2be7b211965095f39898117134eadc10b3d44e8257d37143139cabd0317226264fb3cc8fc5c8b8b77dca546276af42c26eaf99adc20c839bc329373757c5e4303))
(br 92
(br 144
(k 5 9 0x2be7b1704bace3f0b0f34be2a83a3e42e9e2568b12f5792f66acc9f99a4c8993ef7)
(k 7 12 0x11312f4ec50bce5681c542bca14d63e81c2c8fa7a28c063afc7d468111f4fa451214606d51a7d9657a4432d3e3ed1f5195e8176c5c9e99a0fb7bcad1b0f27b8a166c1c8f8831ad1f978919e87da3e915191f2859b174f84b8939792f23ea3334c35114624d9aa15988fa7c7da2e22f512863ea316e4983ca971f4fb360729))
(br 80
(br 164
(br 144
(k 6 10 0x244489f44898ef72520af269be2e1bc991f61642c51c5e3e7f0aa3a89133459b04fa9305b8c7559bc8ba088b998579bc658a9204e689adc45aae2e9d23a3e99aed)
(k 7 11 0x28e49c4e3aed09daa4ab8ebdc7d9133de0e769e64f43fa8ccd8bc5445cab8f91385828ccd8bc550b3f91542d26156c72a5ef3910e5199a2dc2ddf68fa8ccd818873dccd4f8454f74e99aab3058e28c264eac1335661f63dc7b94cfb489d55329))
(k 7 11 0xf71da4adeea91178f8f754ce495a26458f345e3e24cab3cc21d3a55c75ee22e41c7c2cc8b99c4e17210afc4e5619b158b8f342c0cd599471f3fc5e72166638fb54c6d0b087174752f9960c2b32bccd2c8489d47f2755317948197413ec1c2ccafa0a66f32670b1225791f3f941454914ec5c19ab38f8af9268b27c8d93eb709366accaf89bb6433d))
(k 6 9 0x182a3113a4adca4aac5bb2c32d46810cb8ba26504915591760a7c5055660b1c408cb4551744e8247d82b3))))
(br 92
(br 125
(k 6 9 0x3b4cf978cf3b6268acc415293958b78184fcac2de6f035192b7b8a90f7509969f19e27ccf7b844a7cab2de5ebd8d8819969f0ed4fa8c304f651adc4f92a51a845ecbe2f29)
(br 150
(k 7 10 0x5e85aa6b0b59963182b3156a30e65989551a862e26467942b58188bc0c25d7b2f15640d2e9512ef783ca44f966254bd85cc483903948b7166a7858b70de5287b5bb143d830d853d89a9e2e0af8590bb0a7a244bb83ccc6794e5dc5d56093a3c1c24e0f2f23e24c6f51d0799c2d2f21)
(k 7 12 0x7993e32c53a862e14749142a90673795685acd038fca467a167b91f1830b598f744c76c7d3f3107ba840f651b14a750c5c2d66a1135111254ad45196614eb39ea862e2d6071f94833d16b54fc76844bb6264ed2f8a8af52616b3266628cd53885a268b448652174f50af662029e3eb322eba999944988b53a533d065b091f2be7b170937b94e24cc5978456c222c99206caa7102c58b849c0d1794a864337)))
(br 96
(br 125
(k 7 10 0xcf44c378f75092f27cc72f4cf44c745e96e1eea1292954f867b160627c50aa4c709f7b839a7ccf2dd2a4be62bd8d8a30f250a544d9069782e9eca5142b751b1427d465260616ea15492d13a53a843d86f4894b034acf62f29)
(br 90
(k 6 10 0x9bcbc1bca58fd2c5ebdc6396626ca3818a70de40cc727e8e5296f4950cf43de523de5e252bd5b8c78590b06f85b1c858b79790b09ecf0a59cd9eb789af51331)
(k 7 11 0x4cd1f11f89bcc49d4b29d8e5ec2c1670b3794e29d0b14ac54c8c513a62d1e07212064854e4f43996651d2c9ec0e2e12b3d20693d260f290b7629ee3165e3dc54a9de60d24c8b7548a99ea9cc58b8932dc8fcbc51e268fbcc4c8a72657a14e931bd8f0b9891f2ba2dcc704fa5a7ab32a69281c2c66aa6152a72dd4628d8a254a951cb59bc53a94b79ec5e5337)))
(k 7 12 0x19e5dc5e7a650bb27acf57a444d88b4cc52c5cca12657c74a51dc9b4f41167157c1e82c50578df473b58a4da7a3dcc58389ec5cf312f1eef345efa6f0c7146c54383dca737af5e631cf70dec555d1c504de2f497b151653a4c1fe3a274de8b94eb70ba4f56e62bb66ea1))))
(br 100
(br 133
(br 144
(k 7 12 0x2bcc64797c59a0c2bd664d08b57b142fab44e99a488913189d12d55a451e950ad10648b1552638589529b27aab4a8afa5a4f49aa12b49559c7c2a48b9e9662a4b7478a91dcb38f8b0859916852a67aa13148a952ad57c4c8991f254b718ead2a4f22a454c4c639527957866a54a11ec4aa465a23e1cc45d0d4249aac54926af2ce1f25)
(k 7 9 0x63a2eb14543c93d0f2ad2555227b1731c95488ab2a4b3166b966c94335625a866a268b5b88f33447d9a9555841cbc4dac51357857ad4286a28da5acd25e4bd6a0fea16693544d5f15598558cd5992d2ac66a4d62890772be2aad13a2cd9a96a558f31))
(br 131
(br 148
(k 7 11 0x5ba449d16ecd1224e92d12a9d5b89a93d96a45721432d4555e1ef515a82452aab2dcb9156a166a7c6692a5a95ec70b95a857c30d44fea166acca89512452a628aea7b3f4ac9f9518ba441ee8da7e872e859d752b1d09d55b3542a9)
(k 7 11 0x2d52d4548a821d5b1d2e56ab3115568ad92b1c4eca4aac24d3b43ab455b163a92aa421cb1569274a9695456a2dcb3143690c727d621c5562556e12a50cfd671d6685a99ab312ac745e5a113a3a5e15f139a9338ba7c5788d26d6a2e48923e96a343fa859ab30ab10a49ac5122c4f756b1e2b31))
(k 7 11 0x28d295493d156c59084b4cd9aa7ca90ab4a8ad93828516ab6282ae7aa12b4c554c862613e4ad525c89f31ca956d2444c44d5b5f2532f4f8b12acad63cc62af71254a5524a424e4a314558b795a8652a9878629634932c0eea39d9972505bcbd134e96a1dc51ceca166cc45484f6e6a95089f2dc9d172b565ca62e2622e4a1958b917250cae929f24a3366222451ae45499aa1a4c5c55a4a56b1e2afb)))
(br 144
(k 6 12 0x2b552508c518aa9055aa58aa18982b552bb055c7c0ee47d0556af047d473b4383aa8d9e55a8552c587bdca48af638c596a1e0af47e4b0f548b3048b164a23caf91aa5430b)
(k 7 12 0x3ee2e42c2ae2e7dc1d9a4b4fb1f73516a5899a85acc33616146cd7dc5e2a22a878b5504a144c8f89395c3d52f701eea195c553e1225aa844895344d16146914fb2e2e25689a2a93146a79738b9171471595a8552fb0cd19a2ad22953ee2e226123133362f2d16afb4f827c8d89ad4cd5987baaca98a15b83c850d75ef3f4ad270f0ab5092f2ba8abdd26fb54c1e52b9)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [106, 107] [104, 122, 119] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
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
