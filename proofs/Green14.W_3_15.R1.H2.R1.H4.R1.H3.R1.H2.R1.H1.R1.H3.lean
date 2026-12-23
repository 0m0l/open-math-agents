import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H2.R1.H1.R1.H3`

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

def rootR118 : Nat := 0x400a00000000000000000000000000
def rootB118 : Nat := 0x2000000000000000000000000bff100000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 118 ∨ x.val ∈ ([105, 107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 ≤ x.val ∧ x.val < 118) ∨ x.val = 217 ∨ x.val ∈ ([104, 119] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 100
(br 121
(br 138
(br 134
(br 88
(k 7 11 0x4ecaf53a249b0af41849cfd962bc8c841996419c89ccee627732a743c454ce4821b479988af84a340be7f4998e27e5f32c469361fd26653bab4418f64fdf61a63e1b4c71314e92b369fd262564dad4959594c67e7f659170db4f2469da66ff24299c7c4c53a5493136cfcee95)
(br 120
(k 7 9 0x979c45b9524bca357a3415e89a68a92627792a74958ee47c8f9ed5623f4f5ba5426ca3a2ab248d170fe7bceca2ab31f3b87b92b3f1eeacc7c4a88151cbd264848ba8c4098f2f5783d91b3f13bacc7c4b9691848d45cbd96ad)
(br 144
(k 7 10 0x53936b50af478ab658ff4bd1f10665cfcca9d11ea90a78f95e14ea6c7caf5a8930ba5f16a4ea0d7a890bd0ef2316a54cedfe28c9332cbd97849a2451cac55952779f844954412929fdb45ccc695a7f598fa5417b330f625c8f1fcd33b7f8930c2bd2bc45b2e5e1273352541514408c62a55f3ccee3e2ce2a493a4c8e7ead)
(br 152
(k 6 9 0x15679036a8d5e8d2960ff51adc51aacf22dc42ce2ab36a542567226c28d3e4a9d14f4bd261dc932bccb4e8f74bc85a5e5107f29d64a4c5cf2ad)
(k 7 13 0x4ccb50a7a79fe2b55f4b0af4693b3fd1f61a8c8fa76f70ab2d5094a8af2aca308925546b57a8a7126951fe8fa8c4a8af53cbd5a3d42f4ba8912e458cb979250ee5f51ab4c21465ba54bd0c73084d8ed593c87f88122e5ef51dd1f24d46ad1360f6f5518254d212f3fece817aa8c8623ef555ad4254ee56895126ad4baa4e341)))))
(br 122
(k 7 10 0x4be3655cc484a52a11466685199a8f11e28ce32fa891f23d2950840b0c28dff519faa466a5e3351e136cd4bd0225636254cd558989a52f7faf423d5225c8f5686d5389791ea9438af102ad1fe9d93f3fd2f1847fa5e71a8aa5465243fd5656cc4429495ad052ac7)
(br 140
(k 7 13 0xa5865ad4ad9dbfc11ea3508810a33dd1e8fa5e712c47ba3e97a86562764bd3b50bfe42a91421c521292f755a3627697c85febd057a3d3a2d4b10f74bd1ea9388b52ac2764220d46af2c45aa9d12069b7834a3e9e7fd244152f4793a51abd5ac7)
(br 146
(k 7 11 0x31ca089b4299aa908f54936bd09d33556484cd54823e367fb357aa11319fa162772109dd7e433319a59e633f7f83f9473f45c558f151b1e9e45d214d8b118f213c6569529226278c5d2a504a2bc55212af12c4af1314a88558d258e0ff3ccc57a1e49fa922557a2755ec7262f123e97a7e14365526661dc4da5c4da3c8b1627f1964a98e7b9dbfe42ad)
(br 152
(k 7 13 0x32c3355e58c5c2bd3a42b1c46cc7579210db0555af4668b142a842ac58c5cbd0ab369e2c73893346c13ab18b97aff146c79c836cad170b13691799c6c156b18bbfc3d96ef10ff5589d8772fcfd62c742a5499a36235e21dc9332c3b851284cb45bfc11f2f92a7724ccb45bc64247d4925e8b0ffa4a562e15497a144ac6c9788b2b8feff5e80d6ff458ff2fa142557142cec2550abd09d8287b51abd8ead)
(k 7 13 0x11727631d333c67e8bbec24d1f32de20a34cd1e3fc25432b0fb7f8ff6684e642ff3c427f210a79dd6e58ccdfe2c5e214e5e90a8908f549dd8efb25210ab1638b178cad2a18729063955ee1fc9f97d6221586f11560819dc85fe0cb90a2c2aa54a978c7d5b49))))))
(br 75
(br 134
(br 120
(k 6 9 0x4ac9b2c44ae7e7725e95845cbd0556a4c24695a567e2473f2b24cd2145cbd5acb056aa65eaf0f2828892e8488552452a451227b5581b4d248a556227a92a0a7d27f59049154ee54d155b1f)
(br 132
(k 6 8 0xad15a2a4ad5e954578478b3455e8af18471569d4568ad65a545693d47933146488db2b15a8b2362a4adadb1e5ef5)
(k 7 11 0x950ad7ac6c5e8912c501578b14c4917bd141dcfa2bd7a2acb14a81dd629515e7d4e8929f48f91f3ba5497bd553390794fc9f9dcfa448912a459224ea13a5913a5ea245395e7d8284d93f3ba744893f549f64a1d42ae930529c5e95e3bc9447d2f82b2c638cb23f253ba74a2a4aa95688926c54ab44fd625595b1f13baf8ab276a99f81a55258cedfe1b4ab2b4a98f9dc5693abd1255595956b2d2b21)))
(br 99
(k 7 12 0x42c909e2069a4c8442bc55b0515b0915a2561625a958495915b3b86f4fe572d0a49e64278ab60b310ab2c4bd2924297aad8282a4b13b85ec855b5f17a56cbe172511e2b4bd1fa85978ad2f525215ff191274fcff558859dd520ee951e285588429f442cfaa95ec0424454bfd018d8ab2b497aa61610b47c9d2b14e4ad5256cbe12f5)
(br 94
(br 128
(k 6 7 0x42484a542765b0523e1ff1b25a7ec7ea61571f1ea44c6e7ecd04793e6a19aa127e669f64a1567d19a89828cd2752b21)
(k 7 9 0x1214acc4a9a43251ee90c6492a32fd1ea8c856d144acb66223289254525313c87fd24c2ad90c145692325f1b7a87acdc979fe8325ecb8c82b4d35f15a24d432f95c2424456bf64a3f63e0ab56c7d3d27a3b95b259089528433543252928da12f5b482be4e2b4479569590d7c55a0a274ab66856aae431f09d49cbe630b))
(br 84
(k 6 11 0x1432156c94f54642456992a325251902ad5e47a3e77adc96430b0758c847cadeb091469f84fcfb350ee4d9d41dc9b3a99a23f4d4fcfb250a31763e0bb1f3ba564301)
(k 7 12 0xfa44aac858859ad265083c65f0565ab4968b17892d07aa455658ce6163d4a12beab2c4ad8488f2851f112959094050b24a0dac380a171f3b90923f0b65aac959054063e54c80a4a777f88d9e31f31892a93050aa3dc067eb11fe85893a4a95a3f051313cc2d09acab64295)))))
(br 145
(br 134
(br 120
(k 7 10 0xfe48b2c4a9266585f4963eab1266581a9f60a28a779289b24c4995d519dd8a1365d12448c952ab109e2ac9b28e3e0ee4dd241a5273b47aa426c3ea3cee26c3ba747f65854cfc658f67f49ab4126ad408911968d3b8634fcc713f8f9dcf645d3f202ad9dc56b1d12af)
(k 7 11 0x2bcbd504a0a02b525e4795ea90cb4e89d5783ec1562244af2757a2f45597a734a8a70be53a24950a7a58d56a0ee4db2c519365391e5111e4d8774e9f44aa4d5a1d4b51261acff3ba5553211622d4af12ac7978b12b497abc578c5255626d1565888d578935697eba196a725ea325e9322e3babe963fc535ea8f2bc499fe579d55309))
(br 132
(k 6 9 0x32c5895a2c60232e2e17c7ba3c469627f95a54298af3b8ff2be324bdea13c3dd427aa3e56a925e2851e3fd2f0cd479ed361ed564c45f4055ebd17a1f4a78c8b528cb107ba7a56022bd5ac7)
(br 130
(k 7 11 0x13925e214911fd62f12923c455bfe622d4b180c842d5365782451eab202af14f3dd1e4055e202ab9fddcf626c4da36af97af478a5a484f15692d0589f4952b4f6f19283ece453c86321a478a5ab10ff53d2a4795e7b8084a95a2fc84989632d0ad58bc656c7)
(k 7 10 0x2848caa44853655af4524a38cb1c4b53347d562f458945371713f5883355e5aa34909e2b18b869242589f4cd27ef5548b516a9516ab2c843db357a2824852d58aac7b14f9697a0f6890f68f57c6d8f01))))
(br 68
(br 134
(k 7 11 0x11f2031b17a202af8d91b39d14958bd2be5e23cb79f8b529c95568579273f126274b55e829c9f2f57d343b97a57926ada5c845e92a3d48b1dcc515657af45396e558aa954881dc955bc7caf20a2dd2abd4e91f2bcad92abd12a31902f50af2f6b3215ace446d6e4ac51c5cee1c451ab52616c9d1b49128c3686d244be13a569fd6f3f8f89fc6c2b45d9fc7d172b652e2e7714b8bb1d5ef1)
(br 139
(k 7 10 0x1a497a322bde25253d90bec5195619681578cd5e8f1484d20fb40abc50af65efd10a5e8d248563011566585255f29485f62dc2791f2faac9a9a48d19a25642b180cfc93a72968ad24f3527293a5642216b71f680abd9a3ecff2bde331)
(br 144
(br 128
(k 6 9 0x47c66bfc578e62bd9abd11e42d5e7fb1c1b49d4ccc4638952acbd7f8b72c63f4d0ab31c8296a66af4ae2bcd205f8faac3357aaf0af2a99ab53d85aa55633f)
(k 7 11 0x41af4957fcf452c733c52d4acc48f84999493a9666cd43ca56630b13f959e21e32b1567f92b399e295a48274ee4994e65ab44e88fcfd561cdfe2dcad78a54579562b4f22553a3682691eaf66af6630525e829fe41410665bfe96b57e897d2c4ec166319))
(k 7 10 0x2ad233116b3915a55962f113196a730b14547953578cd3f4a2a5b0509d969fa4b59b018f9354fd2b0cd7ace466cc48296a7e99a3367f018d82149d98ce47bbf632bd15e2b4af2d5ea262f53f43f67e9387542c06360ff42cc42d5fe21663393f632c7))))
(br 152
(br 54
(k 7 11 0x284214af2c60233535215423c58b170af46873488734e853a349d78c3421442a0d5e4148558893abcf553b1c23e164e89d1ea80a3cc55784299a8f5587ab3542bd18e8b850cac7a942c38495f47e420932b78847a1a7fc247fa4f213343b91b3ed0d46bc56e0d71b47c3fe121de42c325a90a9e4b5218f88547c2d5645c32e2e8698f0924e4ac7739c856295)
(br 61
(k 7 9 0x3c8cb4e9e2ad13a3fd3f1e31f558659e49d3c55a9515a2be12272c52bd222bd3a13f49ab497abde30d10a5093a3353624462d3c8dcfc48c7d562747910562a44428f30909d3287956c8480b355ebd0ff5588510a955889d24c4693a8f57857c6d2717a578af4ec8449e870921286bc55ac7)
(br 99
(k 5 7 0x146b110baf9e2ab0f5afa9c4693a42abc7b95e2549d9095f2be124250d45de2ad)
(br 94
(k 6 8 0xa12743c90a5093f24e90d7d3ab719a49d21254f24e8f512a7ad7d22ab0854784664e8f4e92731522af)
(br 74
(k 7 9 0x45c8489d3c61b570f15392d424cd22ef15b9fc10d58a0c8f94ef15b90923ef155a44848f186847e563c51ab72b4ab8ba8c3c9621fc3fa3c4e8f13fcfc3b9e56e2448f9e493a3c589873f55839a927927497bc55b21)
(k 6 10 0x8d11757a447b9213c4ad9fa742bd1a11e41526f1568579e2ad4e8b118aa713a62aac7893a6698a4290b32d5aaf8ba043c61a908a1314485429d5588bc2425e9fa4e1af10f1408cb3cc855a8b))))))
(br 159
(br 54
(k 7 10 0x1e2509172a58b29078c152a45cff334959ec84f51ea548af2f67a4b4cd2a63e2848d4d45a8a366cf62e0b2b35563355e255626507525505559627790c048087d156950b73e96a1dccb24d2b4b12a14961a54eea99082556e314b092526b116e4ad1e23ceea923e6592b12b1f3baade30d)
(k 7 9 0x3b95b2540490878a54ad2f60b1f27a8092515f0115ef5638ab2bd2124afd08f57c057b1b0b12ae722d6522b50123e5e95e7ace6362545a89d579947712a49a96ad9089ea4c274918faac1f67a638eeaf08b24caf8f8af97ab5e30d))
(br 134
(k 6 11 0x4bd4511f55963390b52b448abcb197c242bc588c72055e6504f4da544e96a524f2ad978954e63f2109b3f8b5245ea26c97a3d7a4e41f5232f579398fc6c8d863abc63ab65ef1)
(k 7 9 0x32e5e7fa3ead25e405fe415018fa544848f9ee2bd5397bf6320cd5595f1b80832d5347c647ac9c2bdea80c6e12bd07d2b64a80a124dc1f55e5890956cbc11f054e8af2b927278c847c6501254ad09555946f50917aa4a80abe36c7))))))))
(br 126
(br 124
(br 137
(br 80
(k 7 10 0x87a5ea3cd49a8af2ad3a488ab26ac330dbc5b87d244f7558914f9551d4c57fd2c978f6859867f98a972aa17aff2acc24ad254653b150897f83bc2c4093a7b5794519c278c62750e7d28b175b9614644093f3d1dc6195c27b0f0a63bbfd1799a8c15e3a8493c4747da4a329ebdd5685)
(k 6 10 0x3ba743fd9657a44214cb5596613f3d2767757bc45e9c427ce2166ff2ac4295e7d1665395665488911565b95e7d4ec64484f16595e4286105ebfe2b210ab42a463289032e42ab2bd12c5))
(k 7 12 0x43c908a30914250b3d8790b2f48ea2a2161eab7ba8455890a7cab29e1629ca387b140d67124566558915e848537155087d11a7116e57c8452cd62bc822ccab38a442f68225c27a749190a8617250870e2a3428a18a8a362897acc5092f4faf42568f10a62c3ea6ab7b88532ca1091438a132dee66af4ab06b4e9420a17bcdd56062a26425092337142a9cbd7b4b04b9fd6655cedff19))
(br 89
(br 128
(k 7 10 0x13f354743aa6a4fd3542adc408897893f47d573b16a1dd0a204f1468cb4fc5c1cd6e0e68d8b84c84c8f66144ad489a1556237171033b16a50aad9b0f1560e630cd5121d419ccb47d12b5908aeabc5790b1710b0f9e8448af10aa19ec5c5ac859b0b)
(br 140
(k 7 12 0x2ae7f3b065aad3f172568dcbc2859a28ccd5b83da1c40a8ccd9d8a319b1d8b851a14995045194e810f6910f6a197c3c19e1e658a31ec3daad3e27c286967b97bdc19aa12169210a9928c40a85160ad51d253647d5615aa32847ba45962145acd61edee8b0859b8d6ab1424750a48b2e2627b211973f0bd928a313e9165d4e3610a48cbc40a934125ea988a9ee431f12252521a08a319aa13d9fe76ff)
(br 146
(k 7 12 0x5047fa2ef11e29920a6686b334f19a87fa176190a447888fa44a0a16e203b936ff42d2e66a36922361de0a915e9c417b513891328c2167fd24d63fd4661a088b25caca644b8cb309f6424ed1704f1aca33b88d65913414a342bfde2ad0ab8785d336162f636525fe244cd948972364ba447f90b3fd1b32b3642a1)
(br 86
(k 7 10 0x1054bca317a32d394860b0b10b4f956f70f7a48f75087fa8d051534f9fef7b08714f4a4c15e20754b97c8296acb16b3d20a3fe2b4990c7c2153d8b8aaa866a1025857a285573508798556267157fd2682454b50fa448ea9746c4b93f3722a4bbfe422dca4a42ff22a42949485133b45de313)
(k 7 11 0x43d0b29c85b2c6582bca52219ab5909e31f0ab9a81ed9ab5908a4c15e31322a42946668b7978ab7b884bdccd486163dccd2168b90b19b17aac249aa2b218f9352570910a214ee95d248b91b9aa42204486767fa5f1b1fe973a90942cf626a1)))))
(br 94
(br 138
(k 6 10 0x232ab24a9f2b2669133ec26cceff90a2425e715144d92e479a6a22b313a091922692a335990ab492a925047fc84d20f64d0db1912f251262ac9b23e8e5563623d1642cff4b8d59aa1)
(br 75
(k 7 10 0x212c51431f25e32ea719082c855a13f216282b6431b9291b4ec1d47bb1543538cbfc448ab27d8a07362a7cff508a1141559fe6156c4c515550775a64266c95422247716d90a4b696288498433927215688fa9e7722513336030b)
(br 68
(k 7 9 0x1218294142ab44891f9c90f46d13a0827cc3615b44fa4642c5034ad64209ab52143690ac54884dad59a4e46296d5ac842d642cd1566591316e4fbfcee27df6919fc642d61e2d50b9089f9cc4f9849aa16262bc9b27d9b01)
(k 7 9 0x90b1427ce213e71286aa28423d3e9162c6410b134f89f66c042d6422a666ad4e244d4246c66c3c27df6214ef1380827e36fb44d8a4648ca030f1018da4213f2f8cbec13efb8c8732146156866c85011573b3bc4e7e7b))))
(br 99
(k 7 11 0x2029d06d23e7fa5cfa484484f73ec65014e842c6485c0512ab042a2a9d8c90b80890c648ba170144abc388810d2718a84ecf73fe82132ff90c651212185a2602b51864667697949495fe297197b9f6504f116b2121e7f88fc86175b4489dc94496431f24a909218fc2d2e49519216af2431f2768294311f51cedfe416165448590b95a77217bd262aad)
(br 79
(br 138
(k 6 11 0x2748990c6442d1765a822ac7bcdd293fe9245c94917559ff493882e32b7b8ab89d25022931329317789190d21551240d2642ad2267ba4211936aad9aa1)
(br 159
(k 7 11 0x509971923e066d25572b8cbdc32e36524cb8c842abc24d5e898bbec559015a8654e878d1d8a133210c5a3bc55a09aa3e6555c04828ab42c6448b14da464cb080a329d3e98aab14932de2564559f642ad4b94116f0119a3fd8b2116e56bc4a08858092d215e2909019aaad1313)
(k 7 11 0x10b1412855b130fa44942226896287f8c5a3c4d5b2108fc06260ab2d5ef190f144c4e5644c89c043e85bbfd13052d44c94222657955123ec7fc4d22c59088f996b71e2af0b780955053347893580a143c54642939484f157b162f4d)))
(br 139
(k 7 10 0x2bc3e90a65aac4294665957010fb429965b91d55a8457956c5196558b7348b7978519564056f531e32f9f851ad432d5f5315f2f15657939484a58c30133546272909a48d65cfd0289066a4b215088ed24a1292f148442d1da4a055b15)
(k 7 12 0xad11e15b159b8ad78adc224ad15a44d1cee4548acfd4228452e767b8faac558ad78b0c2d4ad9f96e97bec5a88a98aa124c8aa26c35692b1431312e8ac7d56f709d5b95f02f986ae27c7d5611f44aac49942ad4ba2b0b1325587b5a8ab3e91332c85a26ab2266589da0d1320a4ed3651b2e32b544915508adc7c1ee77250895587d3a9329dc4ca107b8ab2d5aff)))))))
(br 101
(br 127
(br 89
(br 120
(k 7 11 0x4c9de7f01262a49f289085496028d20a266021053fa7c991f244e4291929f427305456622a67f244a348435d84ca10b132424fd2189a362162b3144892a444f8911b50e3791b3fd5c488db219ea54458a4a7a18d05a9a54fe51438c4d155189ea544c502a307b89a2e42ad)
(br 138
(k 6 8 0x15a468439844495ab142a7c4487aa151a4855a2348910aad58a8c4856a0feb5469469507f8ca4a2427f569194c4da46428e7e8bcc50aa1)
(br 66
(k 7 11 0xde43ad426317319253d49ec667f3923a13248cfca1ce632f71312452a47d3146d42495014f44f5f24d2992521689c04ee1f33127a82a2701448892624fcf948a863212b0b48c25616f909f246333f7acb45692a8b9f309)
(k 7 11 0x39a5456942459461b4734ac244643ac26aa7a8f99291b12a7acb44f52b2113d4ac24e6163250b1929942f6367bbd4959ca444c92a84a424c55125f0910b44d324acb446636404f596986de25e82a64a325448aa221c43a8cc31b0c2f71461752a2555a42c4f53b8098498a3256a02574cc86ba10e90a649087f40a8c378733fa5672b5))))
(br 124
(br 85
(k 6 10 0x24289123495e24c5254f642951124549dbc52aa30f16291e1e3254752a44c1dd62456269ec8cb6213234752d21244def31368f751a143c4e2a68859ee849e3314650a484f19290d0d7253d67291)
(k 7 9 0x9122e91a164c6122862a254c54e51518b5d90a7c8b9094544ac857a24485a128aa1542b70872447f4a878cec3f9e49ca4a914d83f9033b10a2342fa162e5710a408464ca8536a1d461fd5951d2f44c27e3c9fee3230ae4b515a3c5d3eb1))
(br 94
(br 138
(k 6 11 0x9513a156792149d2d8ad27cfe136575a81e4e242a7c9d36cc44e66226c894a87956c843f9454c4909a53a243194c4daa1)
(k 7 10 0x18a9115a50c245095b21136214775587a98a910c262a153f2305acfcf78c8a12450196a12265012844fb164220a5a9ea99274a118a85989b416ef521662404216d3315a9197b898ad4913de7204fcfe32914049c8ae122854fa173196895263050f248b142964bce73113719a68418af319c9314bd0b4cad64289))
(br 134
(k 7 11 0x55ce423c3bd2e62b516a24a774e88b5689d2c4ad0eeb59184aa74488774eaac1953a2752ab11364a8611f4459453aad13a4d95a2b49b1cd2ab53d89d2544e92aab1464e9611cd2ab513fbaac2b136c845595a2556a25eb531495988b112a4dad4ad91c244e8955594d0774d9c4a6a556a234518fe9f1460f67f20a54308579883c8c2639092f28a2d5a26c9d23456a7c4e56a36a556315)
(br 139
(k 7 10 0x50a7427d6285314b5242ad095519564fc8c4f8b512258cb4b0c867e31438a54559cc629628d89f2c61285989b494a622d60224448adc98ad49cac65a2d4b72c4536962b5059ca7e4289058a7d122c5424848eaacb50ab26d6ab14a851ac44592b3112a45c855b15)
(br 74
(k 7 11 0xad3c939273314953a4f49c917315a9ec56d234c6ba273494e94d58498ce56a890abadaba6d15a588770ef3f559cc2b4b72c292a7aab9f89f2b6ab23e19eb6b7988b12b646f10ad4e6623ec558b19dbc64b15)
(k 7 11 0x449058ca744e9328081cc6a26ca38ca7b4d2333923e3da5e9944ad4415128a8f6ad105449053e892a4429b01448fa9d558ab41562122b16283d9fc22a6145915224fe1fc309ed3a494f35913a3c8799c94549505789f55a9f)))))))
(br 123
(br 85
(k 7 10 0x3e4215f3614544b90f0d2164250b456565e93b2628cc2df21f30b0369229799c3498a9a24295245f313af9bc8584bd862642d15958792d436a461a4244bc3425e9b132724bc2d155e848c3478a2a3c49186cec3c90a48c2df28f16616612eb3828789227586d8421b093ad36a60ce25cf637c8482878a429786d8425c7b86ce6771f)
(br 133
(k 6 10 0x97cc51513a2d51f2106f4889ca2a9358890a5d5a5ac343c879244a7a6e436769358be48a87f05f95cbd2e454245f28aa851ebd0572c225672633fa5eb3)
(br 151
(k 7 12 0x62ad437ab425cfb4ac479e3319084bcae124ae2a950da22c6d4547b5a828e7e4aa1c328be4aa4d620f11e26f45a4d5b0d04ad158690da6a4c0daa32561a8758be44b88aa850e45425e128aab526bd0aacdc5aca62a12b092426d12ab50da99833a5a72918690d17cf6b3)
(k 7 11 0xb12425e8f17cc4c2556a5ec545e93f4556a139455473f58c345e9215884ea54bd12a5eab62a0f9b0878a2af913a950fe3c4be379b65603f78cfd153bac43f9312f9314862a57d1f1572f8ff3f78ab61a93))))
(br 133
(br 144
(br 71
(k 6 10 0x379e44fa4413182a7d3a4e5274552ab70c57cabc495221b4796289c925939e44ba4e914aaac5093225ec2263093c8c54891912a48ccb3512332d853abd12f46d3256672b5)
(br 60
(k 7 11 0x1014f4316633915a4bc943e6022f49962a5e1f25eb16722f64a2464ba2a9f56d142b6923e67a2d31f09f5692a0df5362cc6723e515059a789f8fa5e4aab2023149598c6c4892e15ab14fa3e4ac4bab65f0d)
(k 7 12 0x25c398af2d556890653696a990fa3296a4c58a911234c458c553e9d2029c87cc645ace55626292acc3f9229f25e36254918693422a9f5e8a1255664555a2655e1033910d59a5447d6657a656a24a4969e73059c950d3e96a2bc9f6292b3924b274898c4f8e60ab4fb14954b827cf627d2e9d0ab4ba464a51c56a3e4aa5ec313)))
(br 138
(k 7 12 0x4acf55048da1a21a4ea7e2e558f52b54f10d23c9d20c96cf312844f97a5168f1314f4ac4ec5e6305024aa131a0ab3a392b0e655be45151b3face9e13b0d5784962f1b22f0d098a0e2e9d11242aad3eb11f2254a1435663e42361ab39d898a7cb38290d0852753e4a8515553993a8936cc62e0c34113a5a89f274db312857b2f)
(br 132
(br 124
(k 5 6 0x98ac43a97b2f1394a98a2544aa1663170913989ea54c54b9314f50b13)
(br 89
(k 6 7 0x8ba4448cbc9ba5eabc4c25e8125f314cc1457455a850a48ac4568ad989ea9587f3d4a7cc498c7ea622e8fd4c9793e3fcdcaa88531c6e7a95)
(k 7 9 0x4c9b4829628511b42cc455a5c5150a488ab2c442cc4da2ad2e2732313355d56974acac0ada2a7d0a4882c4c54fa14585569536c5c5691e23d135587aa4462a3280a153e2b4284e6b727c488be4faac4e64e4f505a784c9b4852d65e8f988a105f9593da9aac55a7d2ebd)))
(br 150
(k 7 11 0xdeb52ad6f47d1715e58880c14952c5564d51712aab48898c4c80c149525698ac53a9f061404a12452e1225aa3c80a74afa3eab91842cf45596a2253b051231398af49ea327a8ae4149b8df5f142112995aabc8ccbce647cb50c63da3e9155acc978954789ca54b15588bac4af15e8f12223d2a58aad0af9)
(k 7 11 0xab43480af44f97a86a035b2025ea1b230ad435254e8bd45d6a0952060b170b582af458c3673310ab58a0a254488f29f8b84e96b311564fa5e1a2ac55901448a7cf44353a5acbe628f27c20c794fa5d7a0fe632622152f0639ea542561ab19ca444c92297a0a4c4378ff394aad5671b)))))
(br 125
(br 138
(k 7 11 0x3f98df25e8535627f4fcdc86c9c4784abc48f7c898ab49b9e258be4428f2369314eaf53f4713f23d2a2bcb5126ad0209dc6d21e7eb18690d126f12bdf224250a3d7b3b0a721c9358a9e57836a54a1262892b53f17)
(br 124
(k 5 7 0x13754c4091f3b4bc4f857b150229caf39c5c2c65e12f4fac4af12f4aade26f1)
(br 144
(k 7 13 0x9f939e33126e3c67e46d375bd4c53e9a53e62162879fcec5081273fb0c349fc64da09db0994ad04fa74fa6292a9895b050ad2d6629fc64f64c4414b598a7f1944cbc5a93a1624fa9c5e862d85629312b313686f2bc94cbc2d502b10ad28d260ca792449d53a7d1317)
(k 7 10 0x4145a9262756e4faf427c58cec8c9632f3d86d5ac1b53e56cf61b5272f98c348ca1a16a27d232944817c6d4f9269d2d66317047a5eb75e84be626d2029ca253e05e93e9194a028904acbd3a2250a2bd6b318bc6c0879789f588955b9b49f93b9384fabcad979ee1af1))))
(br 124
(k 7 12 0x4dd6113e9b92555d2c5e98a12a62a4b5f55a5c5ba4631439a5427caf9ea162e145215424acf45892b0d12e42b165f0921a15543495569b9371428fa38a2a850d97c545b95e5854d4f85393eb105b478853b8779d844d7cd61633d53aac4aade7e12ab32c44aadcaf0b14a815d66589f64a4958a9fa388d112af0a34384a8fa874fac4448874aade5ef1)
(br 132
(k 7 10 0x4ac90a6a36a7c4fa5c1b6beb713e2449512ead8fc8c9ea322148b2de8156859cf4a7959310b5abacc8a96a22a8b25d5b410b14397b450b51b52a2c4f13283da548b25d5b4d86cbc29b6f36836a7e4e0c54faad0a2bc9f91842ac4488c242a7c18473b7cbd6717)
(br 128
(k 7 10 0xbd22f4517a5991793ad44b9234281acb555cfd662ac8da7c9d156b55ecb43c89f2c69a5866a5e8b127ca6ac3354e9196284ed84919232ce3a995ac840b1a3a467d29a919953e62891a349d869052340d6589dc899fa1566f1)
(k 7 11 0x9d25429d339fa3ead24a4fd2b1d0b3afadc99892ab5618fcec4fcd60ad3e93d5850f3f1229f538ad13e4ad863f230f64f89f5789d27a955b83ea7c955883da548b27d5b2f2a25a88b88bab68b31097c5d0d98ad64e044a762f31968b1036a7e8e4ae5f318a828d5b1f25e22aa2cbc368589a5462b68b474fcac98a4628b238f93108b25d5b4597c35e305))))))))
(br 91
(br 124
(br 133
(k 7 12 0x42a868a4c672091484fb2d929cc2be2b0d085449425252a224959c8af0fa4a9434992a7498a1a12748b35ea52531122f54a8a9122852749392d999223fd4f90a564aab12a2a47aa449d1eaa113a952e915254a11eaa93884ac86c24f5194c50a10b31434a4a1a98a544a95225522f59c8489524ed142a49d3589d2452b2d14315152a5c864abd)
(br 125
(br 120
(k 5 7 0x22e1953b0d08589a2a5262e8922624b134550a4989c9de2e95)
(k 7 11 0x539134589a328f2325162e9d17a2bc254c6f59c9172f53a2c5530d21a20345232854e89551535126f521a435eb2f5489510b1940423e32f56690d04eac6929507154922f59cc3c494954e89547880a4a9d5785494d4ea545493b25508a125448952194954ec957b212328695e23458a242149d58a56922a4892557a087a4a154d13a7fc95423fd375040fe959ba85eb15))
(br 137
(k 7 11 0x7fa5455b344686d4abc43c69a92a7425444bfe2a0fa4aa74ab8783ba5451a25e22034511935c3c47c24224d6f1165226663c4d6ababa149b9154e90f4be8a1fe8510e9d3d89d2244295c4ea9d56a10894e83b8c74d3d87d10aa10da8955abc43c95c54495567fc86b60612253e5493a8b11628531a6a4a2761a44aae66089a293a8b13aa29ee8e4244e880a752a92c84d6bd)
(br 127
(k 7 10 0x8ad6c8722a2f4ae4b4bd3d48aa54fe8b11d456b6ab10a5e89292d4252a7724a80a1438a021ac44a752abd45878a548517b0d035b352a42c043e93a428ee152952748aa14d72555ccc8e8bd869158c850c55eb4b)
(k 7 10 0x1265797b0d0914aa028b066cb60252672ab10e2757a095548954e90b0111ef5458cd07d5152d23296b350b0112a66bd5574322a33515163394a88510942a841ad3947956959e897c549799a3352f9ba16321c49aa444aac44aaf61a08942aac1c5521569542d649ccf4cd10e5ecbdeb2b)))))
(br 89
(br 127
(br 141
(k 7 12 0x912542453ecd0fe15b2515b3140519428a910b155088ca4448b357a10a5499a33523251295490a48d6c51a7a66c05eb3f0f12152a1e27f9288980c5c8cab689875808489527d19447ceaa12b64a03fcf4b6f13349eaa52b21)
(br 133
(k 4 7 0x334254b18a9150ef0f54d250d054d5e2721)
(br 157
(k 7 10 0x2530f4543d9172112a548ab488771a52f4290c86a6280a4a234459a6c249492a631542ccc92a0a1362b1f0d21219ea548aa42a13d8cd1431522af1469fc4289fa15063b865464771fcb647c8aa72929fcf6b1)
(k 7 11 0x7f44c4551d3f9494163e4c50d0a966c0447d12952b66607b3bd843da24ad899051fc8aa5b13101254899692d0ad8ad250a4544ac257b33b5a2c4288547cf55488aa1e85244f6087c4e9285242bd3d42bc7d175b23e23b5b1163dc7e8611642c7666ab))))
(br 133
(k 7 11 0x4544491342897c55421232f44ccd5e8f507fb7925a7a5f5515797c4e8a7315242922264892149521e8fa4672ab1522767aaa62b0d11a2359a19af54888522ea125ef50fe25439b353ebdb58951ea98a02851124ab349e95a7aaa429f3986897c35097a8851cc9eb36629126846b347a8f597a3ea91ea3f87fa790d978612a4cd8fa46ab1b)
(k 7 11 0x4fa14e258c54cd25a9115612b2146d5212b210bd2153b9fc6d9b0107346cabcad0d978ad45d0d8fc244f85492277202859f9012550d20a8da244590aad8fbc47a831aa72b398589b44ee72911ea29cb19daa61a0f5ad9ec202a131c5c868a77a84690ea9216033b05ec352a3348580884a843d94e3fa45017ad4e3610a9533425552213133350a19af548d044050a50953489ec50c75570f)))
(br 138
(br 122
(k 6 10 0x11b1ace250bfc97847aa494a55f62861f2b047b34873895a335122d52a50af43fc5692b1b0515ace6621b4539465351b4a885cc65eb52a4e30d)
(br 86
(br 94
(k 5 8 0xa29c4a290d7da134107f0a28f0ab99a54f242cfb3fd0b3108f3c9124ac84a1)
(k 7 13 0x479272113b130934eac48fa9247c93869255251f24e428b1218987f98c49c16ca43490bfe3e414ff14582c2e929f09d7d9e25044eac492c847f89ba1a7f23cff7dcc43ee2e86bc6762570f21a558ab4353743e730b02a9fcee42bfe921628b8af9de42ff226f18fa54a493f43549a081cd1f1350886c4cfb7888fa2ca48791a6768f0ea9328642a9))
(br 80
(k 6 10 0xba89f4ad1742bec2162e5ebfc45cbd858bd7fcbc8488ba143ee56952f6622a4bd8cc6c17b197da134d08ba569d4a88fa757a484fb3fd5325)
(br 74
(br 149
(k 5 6 0x29286ac49ca4a4ed0b86c8442a529794f4bcfb9ca3731)
(br 167
(k 7 10 0x99bfd390ff9096223c90bfe72fb22ea19178d94922efb0ee8ba42ff9ccc42431f13f3b8f6b17f8878ff1748617252164e5f6518fb2730b498a5bfd1b8f89d07b4e9057a4ec4cc7f58bec4cc35d2c9dac5fe45d3b7d93185ce42c5fe85c94ef0d)
(k 6 9 0xff3ec7d9ff31078c5df643e1645c58cfcafa3e9dc85ff25156485fe7884e9570b1e29ca36fb17a2f4e24b4b147e7245d0aff988274f134cec2d662bd47e1a89)))
(k 7 11 0x27c4e83ba7642275e258c344f94f4ad5227ca95e84faf423df685835cfdfea98c83ba343b9e2a913e46ac61a711fe10b2f0ff90ce6622c52106d8ba42389174290545e73314f82ace24284d0854fbfe73315e8a324c45d5e49a7c4e841c84712c56a27490962b5a69dc8da625a9314eaf61a89)))))
(br 68
(br 94
(br 144
(k 6 11 0x56845dfe44e1731434cb4511e274ca85a033512213d3a2029d66a5425f4b2031b7f95b7d93123e170529a156ff42e723fc7f9f72f11b98c2d32b5)
(k 7 11 0x8ba872789cc4414f594882c9c8598a44a0a0208b98cbdf685901879412ba216d33127e98ad3018dad4123194c5fe8290521687a14b580cb4236c0ac23fcfba6a463242e8207b4ea36fb2370b9890b49c85ccc3da9b0f21e5ac6e02cd2621ea912b7318d886a444e90a1fd9a3d50525522134691c48299a4a9456b31858f521b055061f39))
(br 134
(k 7 10 0x98a441c54daea362b42be6258d364eb52764995e8d8772bc7d8777fd2c3b9cc2bc937dc9e9b21077828ab24d2a24caf1dcf50ee8f9ea9548828a2e95098c5d2a7713eaf4e8ff42c41c5d1f2b233bd4858a329e768b848c3dea8b11f7f851858712c53f2a6588cf5b87a2e775ace427695348ee5788b9dc5364e27e2e9322e4fabdf6f1)
(k 7 11 0x2329112f85cc50125ef121e7f87fd362627499536022747fad4d249c844e616048aadeb398793110a46d9b018b897cc5e240480a747dbc4b095a596721b4cda6bfc80a1642d56788cd10b45e628fce5fe7715678a4e429509ac6df640480b347fa0b2d3c6264161619b1b0af9a92afb12aff42c2bdf685c16423347dc847da029d236ff23610a24d5f317dbc62e9f)))
(br 152
(br 54
(k 7 9 0x127133210b58b882b357a7107fcb509429135ea8485a3642c66c6d095ebd48ba5649c853c60a46c9ba37213c5f64848bc6e162141a47790bc5fe950849dcf54a92146ce63d47116a4a9eb4d93853c5c9d255e30d)
(br 61
(k 7 11 0x18c42e4e78c144e9420f30522d5a236fb1570b3fc13b5b7fbc52b210939dd6a1dd3a11ab513e3ba74f15681dc933d5f64ecf585ce449c9c89bc52b0d14593a5a90857849454b52111e4f8ad57c6c2b495289222d4cd38ce490a7a21a932764f2f8584a9429d2a71b13a9389566c85f6bd)
(k 7 12 0x2165aa448ba4e78a74434ff45e364e4f114eb51263ba7450a15f61e49d244a2a144293a48c16169f08bc756a47cf59c99a126fb1230b9387fc5e5a45d0d4ae1242c3c8ee4f09d85c9c85b36421ac90bfc9e8933bbede2951562549d35842cec35d2dfe2449d10a931224e8f3217d8cd4b52113a48a1215a7990cbc2544aa74a23889548ce616bd)))
(br 159
(k 6 9 0xae877256730d20241501a184299b013d6b6bd17a49c851475eb360215e3bc35e31315b3b9424861aff11b236cd8c83bbc61a4340d72f5499af58780af3d50c841de430d0a98dbd48da5a90c65fe6d)
(k 7 11 0x58c4c20289a74fa44d5a0feff4153e52525405130cd47a528dbec3b9425259aff4ac8490901254a1142ad848952b4a11534899af510a2555366c061e2031b16a4050a66c3c19b538786696b1997c85f6bd1064a91f9d92f7d87fd2e262b49544e121eafb8d87aa54569cc458913b8b15252b398783ea74951f689ab42567a416327aa4482891274ee23eb52752ab193838ab456c4de30d)))))))
(br 86
(br 120
(br 127
(br 66
(k 6 8 0x3fc548284ee8aa389c948a905475310f61ee762c6af2559cfc8a93f8e94925e8ea0b3f92b1c44e4a234b19d93118e13f3151c969317)
(k 7 10 0xa912551c5c5192e0f69b3facc4b8d628c973d8a325d5619c7f15ca4a4a9c915a19ed36c722e9d9f617d4922f552563e136558954558f1f0c728c4a9562a22aa38991544d1798d268645ca087d588f7210a38b83e8f6594c6431f20a89871242799887545c4f94713a2d264a77))
(k 7 13 0x45c4f850e3f4928b3f5992f25e9f8bc145195646d3e45c1ee7e47cec5193e55c7cee27c27e5e7b57c3424d3b90893097a4d3f239585268a1ed8e4c6432f8f891cac287231054f9465152f2f95c7e1224cc30934ee632f8a8c38989311d3892a619273b045d2d3b115a6a0b2b49cbe1af70930af49cee1a4ee2e03aabe5e25e9fa4e770d3d81629315263b0c7b92cee2afb))
(br 132
(br 89
(k 7 13 0x9f2470f1218d89963c2c98bfc9584fa2e7fa8cb1a18ff4a65e13f2310d3dcbc3d50d919570f12b87a3e97c2c435218fbfeb65f12b508a32c422dfe55bdd058f9c417a57a05212532f3591f23eaba15622851f2f5ef370ab9597a4843a8fe429c4812c63e10a817aa5427eae4852345d0b5790d45e3e53430af52b45c4f92e458f65e87b57c365f13)
(br 75
(k 6 11 0x2f455c4aaac8f9597a47d8f0b058c363e5ebfc5e8932f61a908bd0c55ec84a39590d17b2b898bd5145e8bda2cad218592110b90af5fe0615ec2d8f2f15747d3e2f48fc84989ea8fb1e162f5ff1b)
(br 61
(k 7 10 0x9529a988617abdd130a117e3e898a147d1345893c7d2b211fe918958d92f09f97abe270d090a7e4615f2f48e1e0fe9f2bd150fe90cc61627c4fabe26bd12f879fe27250d2b1f918f547cff8d91f1eb1509ca5e7957cc616c7)
(br 47
(k 7 15 0x8ba84639523d52aa710a1c52aa314242dea5ea3c8f8a12f51eab17a44cf715e429530bab9ea204858fa7c558852a6562525ecadee11f2b2f49ba8b2f85a4c9592b2f4a1b1e3252d1b504b18692f42deb150815a863bd4bd3c9174284ad4e51926951268b12b89a1642d269f2f51711f6397a18f0b2f62f392268bd0ebe11f8ba2c458715a91742a7cbd6289f1458ba4263c2d5f31)
(k 5 8 0x5793f131024a898c2d1ec7216a1a3628e5f2b057a048f24c4a926bd11e499d65f0d)))))
(br 144
(br 127
(br 80
(k 4 6 0xacc94495169d08f25d8a8a87d1d64aa9)
(br 94
(k 6 8 0x525254bc23d5625e5f12a894f93d3149290b97d248292a2a897a370b62cc52e7913e455361e47522a929852ea9)
(k 7 10 0x89a24ce478fea3079338793791e31cb33fa6c54d3a59931639529709586a3221658a56621174ec148b85120553150a24e8aa54a56921474ba1e2ceaf0b4cc3d96642cb12263ea752e42c4d9a44e9ec4aac62a1366954cee4a7716a4552a09d4b9531312e7992844d121ad2aa311b2fa4a9f26c1d55f4aa2a828999dcb32a45992a5cd24bd2522e791662649598ad44d9664baa49b1f)))
(br 133
(br 141
(k 5 7 0x15f0d03cabe7a970af86c8c54acc2bd1f5a8bd25e8babc4fc7cf331)
(br 151
(k 5 8 0x53cc44b9344f98e5a886c8d1554895c8c2a52657c3457b1cc28f1316386913ebd2be1a79)
(k 7 12 0x2bea3a9f1504aad44aaa58e4d0a72556a1f4812555263019eb689868971ed1548e921ec4a92e67989e41461a1e4b54482ef4587cae4629f0d8a95f53e628f08693a5598e79ab89d3d90528a3e8d22f4af1a4a193d7d1e13e7b24e8f12e22c8f0ee97299e66222c955984592a3c99c4e98e7b29e1e68a63a3e2b25)))
(br 125
(k 6 9 0xa724c2557a50a7c29c9531e76c3125579429b8a16189531c9292a939d89f2f43791e95979ec50a2e14ec324c9b98f4308f1fd3f6193f3dc967715)
(k 7 10 0x2736107d24e7250e2b4947c97a4e2acc324e730d13a59c94ad84fc150f07d4553e87c8e561bd0f4548ac7c8acc43c89d2a58649c367622a4ad1f82a7c143154151345b0c41515498f62044563e87a2c4c62ac761cee8650c86d6c988299ec9386cec2f5150bd3ec153e17c972a51549cae5ef7))))
(br 138
(br 152
(br 141
(k 5 8 0x22efb15e4f9664bd8e254795e87f27caf8bc2c21455a558e5ea2eff)
(br 151
(k 5 8 0x4acaf2f44598e434c7a5a5631e76f722e5797a4ecaf5a93b2f435abd8f0b21a6397aff)
(k 7 11 0x21a11e8563cec4ee5686bec3c85adbd6620a7bdbd8e3de5652cf75661b0b276414a308b4ed0ac7a4a1a4fc4f9e57aff2167d8fb5890b4ee0a51c5c5e8bd276c7163177d9471875f4edee14749276c7146a4a77172f5ff4309dc35177d94545c1dcbd2bcf30d162c78591731c3ba545e93b8ba140a39d9de1a27c7f5e9e5ff25)))
(br 160
(k 7 11 0x31e5f1906163c948991b4969e15f3b2f65f0d2329280feb1a18612a546b3a494910b25125a4c7d8e154acc7d250972cc9b25e92a8e766986bfc9a892ced8e4957a2f45392a1ee4b3b86bec5e90d4943ecff63d0d2a434fb24a186921858e4ce1aff518ff0f6185fe85b1c4a94e3883dc3d0b3c824eb70f18f0b30c365ef5)
(br 88
(k 7 11 0x12b45c95494514499043c9a6770d0918c79d9571f2772b7b88ba1a599fc3b9265162e9f43c42b1e161664f98e4ed466918e5164a869ddff4907fd253323e3fe92a34f93b1567fa15662b29d1494ed599fa158f19)
(k 7 12 0x3d5190ff10af7216519ef0da28c72d415d497fa8c28cc742885a76c754bddeb392264e5f631cc22568b98f3b2f4e242e4a286f7a492f42c598f728d523dd0f5e90b3dd8e698c8c315618ea39d856cf6c797c3c4acf24ad2b0b04faa44f9858e18729a1943286aeb1c2bcae5ef77ad442a6267d9494bdee3ddea2a44bdee1fea951bd632a1))))
(br 90
(br 152
(k 6 8 0x12f18697a2efb12a828c745e5f0b09f5791f13e59abe16215fe18eff079256170d7ac6c4149dc349e9393b4150a2a31944e86f7)
(k 7 11 0x3dd1b46486a0b390518572be0b1b9cbd47a85994d97c3c2cd522ccc2f78c88f8717a92aff21a1a4f59f87abfcab598f5918558c73dcfc82acc7ac8ce30f9cd8444e0a3ee3a0697bc8c46e16215eeb38c8f742d0f0ab87a16b37ad44255861ee5e434b355855c8c25636b38584ee327acfc7ac35ff41))
(br 84
(k 7 10 0x28dff1b2164794e519270f0a331e3294bdc7faa21025792f498f547c2c5191eff9c944435ee4e4254931b31e16147391431b7fa5c43c3592b1b0d64a9ef398592943c858d7450d63d5ef3912e3d4ae37c6dfeb3)
(br 78
(br 156
(k 7 12 0x21687c144c6163ec48dee2ae5f40cae0a9f09d9f6929ed238791923b3126295163257f9251632309dac6baa492a92cc6162c32b4652512387d247bcc60ac70ff9190598c5c9288920b3f4088fbdd0f20a558929dc959dcfc4a8ee49a5d6224d174944ec937bc16630d)
(k 6 10 0x524a12164958e46e1b411177d82be1a63a2f2f858c745d0d8d84acbf0531d0d7bcc48da2e46c8db1df60a4b1e4b3123245e631b8592548e1f51))
(k 7 12 0x27e0b1b45c255052c58e918b14cc58b1e62162b3254bd45c9888f359624ab1e370b040bd458c958e4a9255ebfc098c2d569db1e3a18eab2f632095a8cc7a4c64ab92b166959a4f551a8a63c8e0af71051572345d2a47c58c9420a574087b95682d24c2292a3589ec89639254157a1571d0f655bd455cfc1ff1d3d52a45cff5198d670f))))))))
(br 81
(br 141
(br 127
(br 99
(k 6 7 0x42cc420d0b190852a4e32513a548a98f92d166a942c044053196835cc454c050a2cd314563e951394a88527291598b30ea8322a3a9c49512e59c0552f5)
(k 7 10 0x16a47c048923ec51428f96a952024aa5a255431711f62850cf450a2e9b9292325e023152310a50cfe3212e2fc05eaa92020cb194050a2a5150aecd5084a953250bf017a8a125450c949dc062e16b134c444ccb194942d5130113196a3e9512566a8642b3))
(k 7 10 0x21247e42c325e8f93f80aa42127b97acc57a3e25b2b23f3582847e8f2180a7c1e282abe5e29c890c31ede32f24278c7e770d0898089d18444ce61a212ab2143d556cd4a9013d44a9eb391ea48e02856393b45c61bd44f496a7a6d8087121b09405eb235490d4949dc0494a1c404ada1280bd646979ed670f0a927c4a93e7b978a929e632be2e2a454a841030d2556a54bd586fb))
(br 146
(br 127
(br 89
(k 6 9 0x13f44c4299a5492a1c4a12c62a215e36b10d999153c6aa2933394a6c509f25487f4a898a3e4da84469424c4cab18a83fa5642255e33b)
(k 7 11 0xf9314336427ca8422ef1485158f8654282149d7cccc9182a944f9999ac788f18aa431f3b9ea951394e850a7489a7e857c842b153e11a42ced8eb11564d8952149b35847cee7aaac86a42435699990d91a6d2e3341ae9e4da544da84f58a8a10c518e8f3b2324dcb48abd5f2a9))
(k 7 10 0x1dc3babc4f8f6558ef1f13e4aa1a9684ec343d9564fa55e30515e5084295eb1156a18aa4213e4a98a852bde2f918e19a9531c559eaa9918c78a8868f563a1c8a99a979ed670f117486c27a89da5f0d31cf645c9d9eb4513a63c842be5e27cc3898af8bbc5f21633b0a15895f170414a9ea50b0e2afb))
(br 156
(br 125
(k 7 12 0x8329d621dc815acec3dabc4ed064554f191fe4ecc36391510e538fe1eceeb5869c41fecd1fe45d8e85588ff45c29d0230cef0d5a89327c13a42d253f1757a2427cff5a83bc3486a1e4ae2a152c73fe434961a5445c24caf979ee1a4bd3b45de225e2be2ef17cb1431d0e2a4f91530d9787cc3c4092b1561898c548aaa5fef5)
(br 127
(br 122
(k 6 8 0x22448883103494299ab30a5a04296818a9c61ab510616681268b538aa48ea1a2ccf9287238783393b2ae868116a2666b559c62a95)
(k 7 10 0x214b58b881485494ee2b3119a1668309b4942840a0d6a27683328b32a447e2eb50b16393b598b354a14e31905aa2b4b8f841a7422a98ccd1f3887b1a506b59dc3426c8ba46a7aae929687cc5c2156655c56760f6224d33b8682ce2b492465989dcc62b171498ac849d8a0ced4b8ac363e95))
(br 135
(k 7 12 0x2ac498693e58630cf955cac12305958102f9559872b4acf4958a912a38aadf2c52769fa2a31d67192d624eb63e55647e561224e96a2449d2d67e31458c16b6892cc2558658c548a93a1c58a30c812452af99dc3424e5608759a064616a549230d08759a04c79d87c98e7114e18d2a816181adf244a544aa4417d2a4561a22a95638c51334acd6957c9c556f5)
(k 7 9 0xc79dc542ae564ae0a4c455cae2a95043c8c8faae5682b1431c91cae12256639569518ea98abd423cc7274c5958c511e7155c643e55627c49cbe562a4538ab44a7455a540eeb1789222ac87256f954b16770d))))
(br 125
(k 7 13 0x38a7c951425861a7a8aca767aad4a9336320cb0d27649c664243486bdcf11424ac86626d1298b843986b586857c35e216b0d22c9f1269590a24a29e210258a62b53c61a4644fa24c528495909ec8c917a28a92c61a2329d11258b34a91530d87919284953164245c953142c52657c35e2f9)
(br 127
(k 7 11 0x7aa1a8c9c4455ea95187130a92ccc72687abe50d38897152674aa6c428a4accf95089b1314a62ab3252a97adac1314a94262c863e25af909a50c863248d1511654d361a31cf911654c55eb4b0e29892a44c9523c8340898a564211942be444b1d620f9455370d1518abd420e2a8fc65521ea870f989854a1e1b3321a90c7d673b)
(br 137
(k 6 9 0xada569f252b30c34ea529508f15261a8657091154e8c512395a763da868af922a2be130d25631462abdf24cd1f2be1af1)
(br 123
(k 7 11 0x8f232415193d62b4315245566638f92ce3286dac50a0a8a863c25058fa1a22ac7435eb5b08acc6427c8f56381ed6a58a0461a54a923e8b16254b1e1b3b102638a7458a116a2162a84bd5663d4a1548455eb292642550a7ac153e1c49514253ac5272b)
(k 6 7 0x126951157ca84849f2c508922a71315f3190a790a2a18ab112a62aa52657c34549f22ccf940884a2b4116a1c55361868712543da447c98643aa58ef5))))))))
(br 76
(br 141
(br 89
(k 7 14 0x1e29584a96b0190a7c2bd1f3dcec4c51984cbc429427a87b21e764048488780bd6464062e42519232f597c3c828aec0525909254c489c644391d63c050a215420ae4052530a7d7a1225a9533f7abfc8ca621cc85202a94a824a4fa9e87ce5ea47e329113d5ac060a3d5190f54896b319788ca030510a95638a74041527d1955e1f58e630959885acf60292936430b)
(br 94
(k 7 11 0xaf3fc48457cc4973789b25d0f2f1233ed363ed016384fe272f579ec1218092f98a3c98ab680a255e0f5479427b31c4858a44942634bc2ca8890cf51984a024643dc265e4048f2841850650a5c66a25fe4942032144d6c1c4f5928718ca422552180c8c496424a8f53c88966cc6164848ca6280a3ca1145a3a427b225f69f)
(k 7 12 0x9527c8b9fe26280a158e18a26c9580a14f54fad41b47b42d2a24b213348992a80a141b59aa126af54f9014143d92f2112a256028563aac10b90b152e48d0a27f2325deaa92628087da27350974160292c849b226908adc2d9aa11f680a26894f84bc644bc049fbd5521ec908909ee327d2428907b9083dcfd2382c058eaf)))
(br 151
(br 89
(k 7 10 0xbd286570907b50a324960a7ac3c98a324a5ea3d60a11b2b8793e20b3129719252f53dbdc4262611955e27099b955131484f64d63c2c2d50b989ea42e322327aa1c7a9be1e1538ca45512865a4c519849252628ca4abd28642ff)
(br 94
(k 7 13 0x24687bd4898929ee1f290e2918334e2f73eec2508f70ca20a9f24df63587dbdcf73f06b7bc8ea31908995391c66a218a9722723b086d25d4309085ad52a27c97628ff3ec1ac9b7fc8d3f8c885a5e4b211350f649cfc49c5df615e4fd14c785866a2517464ff11e49e8a7f89563c2e421ac1351e509064ac2c25e7a93c4e1331)
(k 6 11 0x25c0c57fa6c2132b8784ab1e16933d64642cc53d52ea918e4f8ff27c8cb1d0a7aad43e94219a5abec90c2d121197da16f5548fb14244c2d3e23244c2d8eaf)))
(br 89
(k 6 9 0x42c44e666388d18f0b5491342cbd48bfc9c9220d6ff4050b54c3c1edfe31e172100aea93e9dc4aa15fef1)
(k 7 12 0x54c3c559ff5315263c744b4cd5e95225457c158f0b0ab4f9210c7484ee7aaa4bd7f83892280aa43d6624c47d244cd96af4c71fe14cc528431c9f3e94231cff3bd6eae2aca12bcbd47c861697095638508ee9dbfc334ef0b90885c8448616c75792113e4ee42fb43c0f28f4855e0c32d0cb214fc2d7a7b))))
(br 141
(br 66
(br 89
(br 137
(k 5 8 0x7fbc50109f789944fa2455e7b1904f8f72f1564f9431984cd48293e27d572b)
(br 127
(k 6 8 0x30a62f54643089b21e7b0117a4c43dc049a13ecd254c75312a1fc9d98e4a13ebd08958cee03170989e2659289527ca127a89809258c88946443cc4548972349f66c05eb3f)
(k 7 11 0x22e634ac252546456c953d93b4391d55bd437a464fe7616246cf62f01039c5d3e09f8bcc427e2e44c04156919c94f496a22ae6280bd49a2bc8299a9f1194c52258a0ac71222460a3d5194953166931465624c4f523a98a133d4acd42c4cd256624f48980c5cc70b)))
(br 94
(k 7 10 0x10931412f0bb08e242e8325113409231564fcfc89a24c548885aac9f38c6427dfe2bc9f7d8c5494cd08f5593e9585cc49e92a25c87aac4f4894a99a9f12a1132d8289f66a3ea626cab27e2e27aa9262b509523d564fb367f01)
(br 99
(k 7 12 0x105282488e24a95e5484ae73352a47109ddac9dcfe729558c940da8ea544aad44488a994894aac5fe16247d569585cc43fcab3590e2d60a20c7fcfd63190894a89f42d5e24471254895595210eb50d6a98c8af2ae62f520a2242265a955584492b2d58847a7c3d9129b0ab989178ea556a11e4a9b55301)
(k 6 11 0xa12bc9b22e25d6210e224df1755a54829f6143090b5669314656249450b3447a55564660b0b16243a0afb9a9154052d24a1b48980abe2e9f09f3d6021fe9f8c90146485a7ef59192b4649fbd62aa9))))
(br 94
(br 133
(k 6 10 0x54ca9095415225498c9ea421230515ba3a9f213195b0573d52325a9abc4e43c9524f9e8918281e4a927cf64220292892aa69e6b21a92a6253e7b5ba9aac579522bcf6c70da4e8c51b6628a9129f)
(k 7 10 0x109434f72f26a86a5619a5a923059faac8493f8083dc265e9f0f61ea2bca19e9ee5e0a9334af53559250f643c06470f04899aaf3d8808ae6d2253efb1564ba7e0a931a5ea62b618b21899194c4e22747aaa4cd809b44e92266a253eff))
(k 7 12 0x18b0d31ca91865596a9590b2ac859fe80ad53e414b5638ff0d24b90b63c05532d1224a93e6389513e4e61a9155898a5421d054f9314ac34939319c8958ab1d6a18f0b3fc66a7c27d2f8c9518a90f91a1c6692aab0ff9fc0552f5121618914f8955584da1c534da9f0daab54a84a6a768286316b0585880c2d561ea485131e58a4fcfaab5492f20a2772f24b21203053dc2d8eaf)))
(br 84
(k 7 10 0x35bfc358a30b19a4acf5144d70f05ea429b7f92b31c2853a4ac86163fd9a3ed0b285eb150bd4f90e0879987d316429b0429eb3335aadfe514a2d3c9d8795ed1c4065a6b13a6292a53c5ed1cfb21859152c3213c45e9ae26f9045a766f0c599a6c7aaadfe1bc3e9222447d90aae1697)
(br 94
(k 7 13 0x27c5595f15091c3c5593f0b9c90f1571342e4e18a508754d5570b4ba443e531859131224f889a0a7d4c49155c2e5a878559c62a85020c84ca2452a41441617514860243cff2169750a744161e2bdf625dfecd)
(k 7 12 0x3c4c311561c3c484f17c8f52862afb0f925d224ea2b0b0f1454f21f23e65a8ac2d1343d0a43d9a2147fb3542284f522685a7c3c6268792185a544b450c861689be522ab1568582449d90c2c1d4f6244c655c4df225e7b3ec4153a1ea7b48c2d8eaf)))))))))))
(br 88
(br 124
(br 101
(br 127
(br 138
(k 7 11 0x894edf67f14726efbb0a8412646cfe460851b50f610f29b97c34668c725ea34ed4a4ec5ea772f2950b1909b468a32c28d06d43a94ca21c7f10ea55092f123aacdc97a473f13e51d1ca39239f9dc509264f8c752d3c3694a48cf29b3e92109b9d9fd2b25)
(br 120
(k 6 11 0x9ea540d7233e8919f6729fc944fd0a4f52a0fa4ad86421f4951664fcf44a9de4b130ca122990b327e263ca1c892b2a12c292aeb3f428851264fb358b19)
(br 132
(k 5 7 0x3ca2e50a14aaa5424c9b3c8730ee794c91742b148ba470d)
(br 144
(k 7 11 0x4ca5e314a5b0d2c9fa267324a0fb43c653d10643c954a14a4dc948e8a155e633d4aaec98939196021442c8e65d9964a8ca44217398093d2bb19528a324d2f628164fb391422854abb929e45858a8084cb1632cd)
(k 6 10 0xb31de168ece406d49cbd358cb346690a98852cf64a2555512b3114f42c063a09542cc43997652891d3d3d42c962e0ca52b3450a4a1569f244439566d12252b1c9a13436966bb4fc9132a16332d)))))
(br 123
(br 151
(k 7 9 0x18b0945431612316233104ae8a7331e164dc21ca33ebc4a7b1e2b250794390226487788852448aa958f190852454e26cf610b394542fbc41b4be1b4951fd342447ebd49895840cad0b3929695c246387951961464db150c7498c7a583292b7326e7610a7d254a395bc50f0d)
(k 6 10 0x3c62a3c62625610a4abc50f3f1e35f86cec438928918684a9de275f37aac16955c943355719095928a9a9c4a922ab112c798d7cde4944566e73204256628693992d7cff0b))
(br 125
(k 7 11 0x4444f4da48c5c8589ca95258b90b04d8ca4b1742b1c4bd262ec8cabe2e09e2453e57c5e6e42c6294a295231763c84578929fc9f32819547178688929ca308c9950a3e9129f63c543143ec5533266214952447d92c4d3e24a4fc4c44d2a578954fcdd6e27e939d81f64a4ec8762c44628fa4e52a5553910b5910a3ed84cb0d0633288118caca7d0a21451926cd62c665ef1)
(br 133
(br 138
(k 6 10 0x143250da4948ca153e24caaa1c630c643a7cfe0a1256de7f2bce73726e10b194969e53d3757aac4f8612365e276a58cb1c0f29f2be6e4cc46b1c31caf46d165f0d)
(k 7 10 0x28a9f19a7f0fe57a2e978af9fcaf9b9cc668854f93757aac92a32496724951942b1c2629126436a86be53d5f233170f21b5434540857d4c4899a145aea72c53cd3d56405254645287d9292f629e58f21040a14958732166e95a4939334850bb3290aa126e959e85591712fa29ccab50a141ce6e4e556959889f26e73031a7e6eab12f44b1d8b09))
(br 120
(k 7 12 0x48cb716eaf29a2ae7d91a7c4952a254c54944aade4856f318954956f59a1cb73f87d2543e98c4aadd5e24a8510a44b148ea7a92a54515219e93d5264a0feabcad25b69f53f4715e2541f4fea743892a34912bd5621b33495230438f6319f47b474f90d284a1a24955bcfc1225098cf628c3c97618d463543895122519f4215424492a21a929b4a33e8d53e21436a84890de3da556f2f)
(k 7 11 0x91184bb334132489435f5b9cc4f95e0c5aea7cc23989f66cdc1853e29e7e578992459aab16e57861334854f90d1455550d99aac446de9f2669babe2e284950e6c5089314a139d14314f2514cb0d97c249fa5e14e5b9fcaf27e6e4fc2148db0cbe1a4fd5715))))))
(br 91
(br 127
(k 7 12 0x96a4a8524aa11337d9dc2550a2149d508214d74b0934b52abb9f8a114f10452c64899950b0b5987b52c898a7abf3987bec9ac2cee8724a89919a5849a5424c7336a8576464284931de6b0f09550c840fa32a143ba55558e841d4c4aaaa7787cb5f64844650a1b48550cbc96c9616990934c4f67d9014c45d895214777dd249e97b98cb6722ec50e2a9095396bee4b17)
(br 133
(br 134
(k 5 6 0x951114f9945113a2355f1724e0f34d9b9274dd338b8a792a44c5d5f15)
(br 78
(k 6 8 0x4d49bc548aa5a9512b310bf1de4e284af908772fe5b01032d366a07da4d362b192422d251d0e5a62f15a4846450d2e2e775789f0b327eb319176770771fed652afe5b25)
(k 7 12 0x92ce50a66d5c21672668878ac446686d264a2ab298a7d0a232834bc7f27d232d1094b5134c92744e9a4b6aa1313689f48cb64a13e7d224428daa18a9111264b50a2655f3109f4292d08513e79a48912a65b1709f4bcaf96a64fb250af0ca9f938af968a4c5e1f010da1174f95e97cb498c250f42a868a73)))
(br 125
(br 120
(k 6 8 0x10a9f13ea724a24d1132c344885350b196681bd3f1718d4a8908ca7a85ac89299457cc68ba163a27c51e4a6352a8449d2f868a3c952f898a4cbd3909ca5a7f5fc962e95)
(k 7 10 0xa122b11117968cd88a448a9155088ad34a6a4b1796915336227f1018790f45c8798e5a8aa1424f25499152268525b0114745e2a45e5b253e84999443859525318bcb52a4c487242969258e92198c5d429d127a89112a44a95e3ba7418ebe8b91787a16724cc791374ce9a8bd248babe2b0d))
(br 137
(k 7 12 0x20257d2f43d128544444abc36898c250f42a842143fa84af3d88ac651122a454e6a195cdc1664553f193e8654a887925a2d24ee4943dc6495579254543fd1459a2e2bd0f3b9ec3baed429d22a4e9094952f25e4ad2f87a13574292f1771757a230d13f4bd0a88895578224a1a68af2fe4b4707f50a9a8894792c5c27d124a9432f3d89527e9787f8ba8576f1)
(k 7 10 0xe29d2ec214cd3284b52abb4ec045794d0ca3ba55770d142214a122a66c644548a99a858c91521542739b9454548aa5a14672950cd29693194e836d355f12a438c66b0369f66e1f4e2539094aa4e1b2b)))))
(br 81
(br 98
(k 7 11 0x3dc0e31d31c3c7b93987aa48b8852be5f090895793e247117b92b404328f2196020ee7195ce61eab13e91a5e2333b13b40672ab8780ca858bce5217db1c4be1a27c3dcbe2243499c443190e9da1a21d3b88cbc49d2197835d2e4a0fa9f2569da5e639cc5df6222632bc214af31cbc428579f64a25e3f51ca2a8e8920e229f89bc4508fb428fb44d32484a931e7615321242a2bc64aff)
(br 102
(k 6 9 0x3fc78c4d3106344de210a990e244cedfe88c645162e246143a2c462e65272ab878ab0ca3bcec32c5dff01)
(br 99
(k 7 12 0x21a8c925466469f2772f14955820c71b9994899d84488532cee5e085418e253a233b8c896a226522e91a16030f14b4ed2f868418e33b8c896a1602266a1aac598e23ecee4aff0ca3fd1730c42a2f013e857a951521e5253125b3d8ba15124b4c34ec4287b57c5c2667d4283ececeeff9284fa1e65276294858ba2622fb)
(k 5 7 0x1dc44de2fb3dc4561a7b8772851189cfc5261a19602202ab88c3c3b8a1125429dd56ff))))
(br 136
(br 61
(br 135
(k 5 7 0x8522aa11374299b190ca15663cb4cd27655a5a8bd150b01)
(br 133
(k 7 13 0x224234a12264e1327d2243ba9a8131e8eaf15618ebd2b2ab5364e404489f484a2abd109328509cc44b1caaa8a655edac96884b1557590ca0cb2d4250a66a2a3358b4d9b866b14c728a514ca2258ebda3a7c9da1a18b094566e4247963afc21313398284895e98a730975f9662f43161242a653e19a5ea7cda659b9398681e57e7114a42a2484b158f2f)
(br 125
(k 6 8 0x112851944fc27e6e8942b1c31e4a4dccd62c841f49b2866f150af27e6e3349090ec597890b143fafc628a544b1e2ef1)
(k 7 11 0x27c4f98e314c74c8c75ecbc25c8926cc797cec62a5e5f8ab27e55bc63228a63957151619fbc64b2311228a62aac62bdd9a2952513d50b16422ac918652fe62194bf2ee5f450c61554f4cb374f956c58488d1544b93e652140fa6d0a12257e632ce760febf2ee2ea51562bcab8b84b9fcaf12ebf12f2f31893ab74d45cab4fb15e313))))
(br 76
(k 7 10 0x40498a02424f1aa99496a420f23f86327caa7d78c944c52540616224659b9e2559012258e85031a7d0a1fd0f2429f13627e1745398a92153f12e26691bdc1f927a6c2d0a9f06b1dd0a54c3d5643c87aacaa95242c2c90bed8ec5)
(br 135
(k 6 9 0xab156425433d0938e8a713d8499aab95b145d8651dc895590b112932ae4e19b3d9193731c57ca2d4d3b9eaae5b010cd9b90b25b3b6381229edd6a72d3355719)
(br 123
(k 6 10 0xc585885a7d573115642d3e97c3413f55b16622acf19290b11aab276f1869dc5089724c1423ecce4a28626ab78d849883998f314361643496cc556892a29690d5d93748d6b4fd5719)
(br 125
(k 6 9 0x284619f48907f6193e650a727cca464e227cbd4ec9ec5d12c745462a5e0c69f0498fe7ec3a683e98a44a4e7630c4367f3b06d62cbd0e1269cb1444b1e2ef1)
(k 7 11 0xbb30c9f15e4faac4f45793ec555c2413ec510ec3958c39d8af2669f18b3f55bc4928adcb6624088ca4a2bc9f80cb58e44c43a9431ebe6325a8c912af10944d59b58a54251529a7e6e29cc712244aac44abc6387e0ca3f5e92529a898c65355a7e4e44c0c7575158a4665a8acdc32c3453925464e26289f1bc6344b1e5f0b))))))
(br 146
(br 120
(k 5 7 0x4ed2f12a429424b43ecee32ff0bf3e8bf4a94750c5c1f4af2857f13)
(br 144
(k 7 9 0x27697bec2ecbf4e98f1713b4e9571314296897afd3a24c9f2bd56314968553c9f45f9265e9958f0b1520f2c54ba5a2fcc5ab969464a9cb41de1757498972ed424c432aec25df654d7623296d1d2f858fc859cd7aff)
(k 7 12 0x202a917e9d0af469422f4c7314a113abfb4c2c1dc5dafc918996924616f710a17ec78b8ab2ecbd2bc9f15ec718ebf12b3c8bd328274fac75fbde173909db1df62a49da45fe17e9d0a65f8bf3db1c9d83ddac3dd4df6ff8b83ea149594238d144c5454f9949d12f4fbfca29febb13d46456e7a553e8bcae28ca44cac70654eafe172d)))
(k 7 10 0x6395e89096a42789f55f1909da17196394221689cc5555e994424f14c5125083ea74ff3c4c78ca143985da15fe4251744de29512b85a1e27e2651495849858bd55e27091f7210e70f9b88caa45eaaf0912e548bd3cc85fe4248ccec3c89ea4e795e90a8cc2d8ec5))))))
(br 132
(br 121
(br 134
(br 145
(k 7 11 0x17ead25456b145393e29c56cc69f6287b5f8559ac558ab4fb143dafe928512a1744aab455d1a855f85f5243c4921dcbf5762a4c1dc7d0ee46a24a7298448eea8d3eb617536af12e17e85292ad3087912b4d0f2ad141248be853baf414b49cac9b0794f8fead30824485a0bfceecb)
(k 7 11 0x8eccc57c6c44cac2d46296a429246290a28d6a5f44cbc8b81ed3ebd2969983f94e894ce9eaf8d8a58af13e4baf63649051ad632ad8af8d9965f97d3425d7a1b52a0bd32d222f4f2ad12257cf22445e9e65f39629334bc15eb2ade9e97c6c28a5f97cac2f91a4cca33c895a676532e331742cc40a757a634f8d8a48af32eab17998712f4cb9582fabc4192abd0c63cb2e5f15))
(br 149
(br 138
(k 6 10 0xcd27cbd31c658a713e63b2d1217ca73e89f31ce319262a48f10e288c6d3e46d7aa1078d253e5157a2240ee5fa4a349763ab45a89332d8e0bfa4bc4c695)
(k 7 10 0x1052157aad0639797e9513d2f9115f93d27b1b4453e8917e2f8aacdcf15089f254c726e27e8a7889763d255a3c44e60a5ab1e322f45f8fe4fcdcab13ef10894f8935f9513fb1d8b232aa27e0a3145f8bebd05f56a068a0859b69e9f5592f8d82f4ca8928a82ab413ecb448dac509f26a558f31))
(br 152
(br 99
(k 6 9 0x554a4c5445512bd05f0f297a2a0a217492f4cb8aab456844b2c774c9395748a09a8895a910bf9ba16995e893c44dac50da3092d2bccb2486d12e36a5a490f65697c9a95)
(k 7 12 0x32d5b050c6951966688d97c55a24196168d956659b50a122449144b50a4f6226d62888d14a2942852aacd32d02197370fe5555f1b0cb42aaaff4ac5c42e0a0ad32e5e8b9ce8a0ca1947956d144f8fe3c8e6c59b84492aaf0889b5123d90a284ad3ca7d56254a798b01156284794f95f178d837242970959c93217c9756a44850854494262897569e5febd))
(br 128
(k 7 9 0x63c6c9c8952f66f1723649d8e2bd3726eff536424e4a48f1a1ccc216925ecde2e890634a842c9c4ac6d7a15585a4e8da558e9726e215fe26f491fe31a56425349bd2428765555fe5fce62e28ca79dc53d5f1b18a2bcbeab03bd758a5ab2d8f23)
(k 7 10 0x50a4e54ad432d0a19689153372ad6a292f13fc7fb2e4717056cbe0a0bf2bcab44ad69a53d1b1059cbfc17c7f62cde462b4ff8aaf43fcafa88bd266af2f89713e831062254eaf8d88920a9728e97c56161c4ad16a8918a56848926c5aec8c44c5596c7)))))
(br 101
(br 127
(br 89
(k 6 8 0x556af1f1194ccbc465222028cce6c610abd2ac378ee99abc8c8ca02132ad176852aa9598c6c1fd2a15c919fc2b692f7b585690b3110b0126899146cd27a9514648ab6ab43)
(br 145
(k 7 10 0x2ba8c9b24cbb0853bc342ee2e86a544d9260de9b21c938b837a6c338de2fa4ea60799ca4ceebd0b6a284dab96b27355488935188fc5c98a3256af50d3c8992430511236af4fe9f095224ba454e2112c5254f14c9199c8790f2ab28d5ac7)
(k 7 11 0x2431b17a4f98f1f0bda989f2a6bd8f8a9a54bd119428da3ca7e5e17a4f98f2f8584dea6bd31c2146d49c5e8610a9f272c72f51718e2153e5f1175092a45ce225532429b637310a1cc62e1424a95b315e898c6c4a95b4363851ab45ecbe1b15)))
(br 133
(br 99
(k 7 12 0x7349caa8a95f5a98c2d4deab1013e8ca12757a256a2aab35686f0c63dabd8a911123691f5595e47d669912f47d8a93093aba65448829e55a0f6911126d628ad8aa7c4f859cf53126893dbd5f2bf2b47eaa95)
(br 85
(k 6 9 0x139122509134d098c5d5e950a1142791225f8faf42142fa463eb3099c9c95d5e263143da844f4da7d25489578892a295489452145691744c149ba568bc54f29f)
(br 141
(k 6 9 0x15f3105555f1798a54bd0da21d4216e438de854c935555222ab314aacc59816eab17988a2994852626d0cb3d80a329f)
(br 64
(k 7 9 0x18cb7a1cfeb307f59926bd09e1ec8957c5c958879a8a69b5691862e9f1014893145d2615a854f8bb14d599698ba1543451120be3fa4d7a17caf126538a12548957d362e284951558fa456649ccd04fa6c5c3f8da1fe72abc153f53)
(k 6 9 0x1fd26bd06321cfeb31668a849334aa0fe3c90aa1336ba1fd5a9f22a44a56454284653f84494331a2a4d7a03f5092a6d24431895439fc5b8ad4891f4bd3210e4bcc68550d156673)))))
(br 123
(k 5 7 0x15f066d36a71f087958935e85f868988bb9ba1a87598892628cd458f2f)
(k 7 13 0x23e9f042a246d4fcc486abeb715e078d5cff374f8ab87f28d5ab31664fc363f2313e578b31dc42a242ce3e4fab68a4cc5dd142255e3353f37888ad0a122495578854fcdc15f370ee23e6d9ed2c66ccedeab0a34286daa8579dd6b0da6c5c43843a848928a489ee2e0dea72dcaf4a97a1ec871bc86873a2d5d665bc0b3318f76f4299a8acdc27b6f95c6cf10b310b4d9e82f9335ba143da2a7956c353f2f))))
(br 91
(br 89
(k 7 11 0x54c4292b0d23218e1a2862e29d1910b0d40447e1a9512b55a9c6c43d2d4294d8a94b4ae8a0f7177894b4be1a47c82a6a55e1b2f8dc4c1318ba851f8dbfc4451f98a02154569431515b05036a8487d2436cc487c049a25eabd1626853984a84d42a65ff0b)
(k 7 10 0x10b13f1b2371309f25637211453da3678c5c29cb51dc224775aa56360c68f95f1b0915a93e2d52a7b89c3416aa12b61645e362430545dfe15f352aa57c5c9091b8bbfd2a0bb4aabc97aae853fe1b3111b8988dcc62e46e5646cff548237318bbfd2a0f31f4bc5dccc97c4e1b15))
(br 86
(br 94
(br 137
(k 6 9 0x4a90f428fe48acc20b0f4a90522e6f48aac82a2a4348ac6cfe266b307bd1486d5cb65f14597a364942a7c256739b95618a9f8d86f21a8d98c489ee5e97)
(br 74
(k 5 8 0x18f2f46c44a9286c3c86842ebf5d1548598994a4887aacff46d0b05)
(br 47
(k 6 9 0x1fe1ecff5993541556912864ac9596c1ce6f0b3fd0a9f1220c597c648598d0a25ef743cff5da4c0739b98f6b09f9b8938fd5c1ce6f2f8592347c5dcbdfe97)
(k 7 10 0xa298e8dcac4f879285ff310fe4b97627c974287b25e7f91155d2f85a5cf225c0bf3db1cff4b9e49b4922a1fcbf27e461fcbf1429f85885878851e51210a8ac2c4890b6b0a13faed6648d110f72f25e1fede33873195260f2c75fc2c97bfd2f37))))
(br 89
(k 7 11 0x632468593348dfe87a2e1570f3fe8642c789ff0545c8798c87a5e8b9febb42d24328ab45e2a0f1a4c4cab04fcbe931742a847fa2e3fd17a18979784bcbe163fc415224bc2c4baac244f655a558f1f2aa8a92b47c87a269182887c5c519054f8e645de255d250b11)
(br 99
(k 6 11 0x4ac87c8c4bc2c55d0c3195642c8da8c1e6168da7c3c88d254eeab2f856d434f84692a48c2d565f2470f3d92f1f091c3d56554c5858ae91515479a4c2e624c497315054565711)
(k 7 11 0x10f3fca4c5c55a2f1b0c324cc65587b0f6850a124e92bb8ba041272b5f855a0a85078cad0a4bafc7fa2e879373c4aba189797aee9216c9125c61a470f8fa543d87b1568a45e2a55d0b2165b21628b493c50d899ed0a1ff0b4b88ba1445d1b44c4c91750c8cfe44d0a7b1e215655518634350a891578587b97921889598da5d8a9f))))
(br 136
(br 98
(k 7 9 0x2266d0f6224449b5571726e25d568d9372ad1b89c8421eab4485fc4c44d0f55cae46a91494c52b31895cdd1b12eab8981ce1644e36974c8a98892ae930b0aba48ab8bc4cf6bd05554944aac2fe927b1472b9184cc2e62c7)
(k 7 13 0x5a9ec5997a8517a0f6b563ab64148559c3c9593e5e8bf42c42cbd660859b9ec59aae2f130ab8b90b132b56384297c4896a2d53242c4d7b3116a2144cad6562ac8a89e97e5d9ed6a2acbb4ac26ebf3d97655cc43dcf50a818b885a568bc5443d318b88590b4392b21ebb8ba048bbc4aba4a15664c5150a9a2e5fcc53d3dad57aa1))
(br 141
(br 66
(k 7 10 0x97c4d3e13e55a85673d1134f8a159c642cd154f8994165e2ce1f2b04adccb28b32bcffb9a86622cb3111291a62af80c5c5984ac3d1344913628c516a9598859c3c2ce1e831154f98625c9f97c4e32176ff12b0f13d5dc5e02bd23e27a44d34bd9784a8ab2a6c344d34ada9f232468b95b55ace1f0d)
(k 7 11 0x61c3c316ba8293190bfc5598e5353e8babc5a966a1087b1498b36423fc85c3d8e112c70c744a62955784bb1413465909354852b36ad4b30bb90a2e59a569550889a5c2cd42414cd1fe57ad497c4d133d16a628b34192f89c642ed423fca2cdc8344cca27c7fa5d8a15439a4e5dad52b310976290b4c5235ac057a99))
(br 81
(k 7 11 0x4c482a2f2b44c7ba2f5318af113e59bfc8c98a31656c70ca8a86327d1721c499c58a5348babd6a27cb307b3deb6a5a565f2570f42c34638854ae1a4aca94349891f91b1d8a16a890ada028955aa4226b70d11248d8ac712b63ace1e4042d6328aa63172623eb1c52e2b0d2464dacdff39)
(k 7 12 0x5e89f5aa8444d7ac510f284894284fa84895a88d28498ad52a12ebd2164ae269f628b5227354845dacc89a629512e43d139e8c52d6322165dc4e62bd32cdc2a632f111925d522329889750c853e42c1ac9b2ee47190911b53627e1625577315e850a624d0bd8caed66ff0f798ad60c52261e93958c54f46292b310a762c6616c7))))))))
(br 140
(br 89
(br 127
(br 101
(br 82
(k 6 8 0x25a9089d8bba9c862e829ec0e485369174ed461b4328e29d908b748a0c21471368850cb39488669c48a99a9c9954687)
(k 7 11 0x22a6d092bc55a911259093941502277154148e9948ec9506104f14e44564a4c672bd414fe49478ab46548a74328e21219287b9c994829c4fe2768313f32a1d42284a34486548b34969ee28e2a0e32d1375be931525a9abde261fc6f21d7621c439fc96935788a131ca38a90424a9f5e925285565b10e89bde7e85))
(br 141
(k 7 15 0x24449483406729d3c49ac54a90489ee7ecd0a99f905496424fcbb44e6a69071224ae438875b935495332d2ba3c4cd9a93b52c7c1b62a276a5788b72ad3a21d9aa113b2ee6a12555d5c494da40a6a54cee7e8527e56932bd)
(k 7 11 0x5e8bd8794335243051ee2ed1387a149d89da74ee5089d2457a4b5134fc87aed0b252924d89fa0c7114b394941fc4564b473db3676a31494ecee4885dbdd0a2eca50915dcbc5d93b48c9642214ab2f53b8a8246761fd4242c95e2ad09d214519224e9153c5421051f429ec4e53a4fc9ca7ea4a1aa542931415225b9d8a510f42a64aa92152cee16b7)))
(br 123
(k 7 10 0xbb274c70f1898bf9189d31e5e25e9d31e172525ea317a5fa3e26442d24bd9784ed24bd8589d214bd4f82457b2555ab43c6463365e4d878cfc86cbd7654c52b1c97c36162a4cd23e8792344e7e8555c443363e53e16090a74912f9ec294da48891868a563a1e5ecb)
(br 133
(br 138
(k 6 9 0xc70c74dd4f43e92ad21a4153a0ca879690d0fe9d9dadc4e89d4f8632743f8da9f9b84ae6e8693a6d036a1d4ac7978509ccab2769ecb)
(br 144
(k 5 8 0x2dcad1224e97666b2c2757689c942b5226692f5dc142756e5086d0654fa4441a7596a5)
(k 7 12 0x4bca7976529fcc729e19688c3535978a58fa444fa9e9796f53d2f14b1f9ca749294a31d0aa91314f85e9972f47e6acd0bb4c881528bd2ab3b488a54944ecbdaa94b394e925294855485d94a8514ab766c3c4bd9625e650cab732e6a17f3b44e4a0c61cd764be267d176899945657689c950a32c429969d0894288565b1d4b2d)))
(k 5 10 0x13f1472f6685696e27d976928c8d96e51cfc51cbe2b0516e2acbb8b89ca16770f))))
(br 99
(br 82
(br 101
(k 6 10 0x2745690b3cc9f0f79c9bd4e911514f89f56a145389f1b47922a9690da8a14e29312116b390ff51c54e2871fe1e6859ff39488f342cff2f824e728ac2c37bec2151549bfe7689)
(br 86
(k 6 9 0x3c41f65b78a7c1a4f2970a7908f1888a78fa44b8842cbe9f29d028689dc35498a82f94e811e69dc35e285)
(br 121
(k 7 11 0x1e69292a4cd6c525a5787b256358f72549886cdc4b4da54c943ede242e5a276a3a17518ad250a7d06778952428932166e0b59c93b78c44852fa244f9214b43fe9315499394b442926a4c55121498aa151110e4bcb496a42277498aa4d7e7112624ce21ad0aa7)
(k 7 11 0x27c8910d85a9c9c8fb5f9171273b44838afcaea5a42cfb4ee7278a24f71113b3dc8fa76ff9c921277151532d0874edfe87ce4e2276ff276a3bee921477d9fe7ba147fa4e4a24c7d0fb25628ff10a236ff3ed527113b7f8a3a77397dd2512a3))))
(br 159
(br 101
(k 6 8 0x53c5c9287b18ea68ba7c97bdc1b5153dd0e2649d0d68713a4897d5651c38a4a7f4f84298b5149462a2a1fced26ff)
(br 86
(k 5 9 0x47cbd3d8771ed56f70a7619114fbec9d8244f65190b3b2f64a286ab4ee92ff)
(br 81
(k 7 11 0x4b51f1ff3b2bc4fa2e7f8ff9d82fb0d4e45d3b22a48c3d1285093c164252e5a548ff3dd054b50a4d454a1a43c5f9aa1429e76214bf059c842bfc7b9477d9ff491f73b06d429532d92824cab95bdc9dbec48c91c96929dbfe2a7d1177d853bee763ec55bdd0a3fc8b9399dbec87a76859684b9541fe974ca724b53b92a46423dc8b8879dbec92bfd52c5)
(k 6 9 0x1e2c518a4fad47b827cf7170f73b7d85e9052f6a629d86fb1524957a9dbfe36852364bc7b0891ee22ab7b8a1aac4187b20e4b3b17b1b7f9173fd3b2366328e2933b888ff4ec9cd1cf7929edf699))))
(br 60
(br 152
(k 6 10 0x10b1b065a760a3fc2fbdc2b596538af2fc150a23e65bdd8b3913e27ca78893249cf765ad429d3229de62759656844932cb5a8992b47fb2d8b21)
(k 7 11 0x13b1e6fb1531b04c994ad8298b210b5328936295a194711e2adb68909e2652b4c5ac882ab43ede2c548817d0f9c93b78a14216cb48b14799963cccb48ad51246d270f34ee4efb12525ec590c2d2f4d24278888a7caf48856bc63a0bd4465e57c6e1624488db51d7b842a0a92ce418b499794979c8462a4af117b1b7f9214e490a7278bfc31672938ff78a459723))
(br 170
(br 138
(k 6 11 0x274127a4a4a7b499f42f94e8916a5753a0fba7a4e9f17a9dafd527111f24d3b2467f90f9787120ca79dc347f8ff79d24faa3093388b544b2c4492e4ed4932d3aad)
(k 7 11 0xad4ec6c3fe363fe76fb0ad4ebcc62c2c8d8fb9383ea74b518a4b8b544a467210b4c8a744ad444aa4314974c83d92efb5188965a465a2247d3dc52e2e4ec4bbce4efb78d3432d8a568991c4ad15acb4e8911f6991323893b44b2d6b310cb7f8cb49c50ce256997394e8f754853912f32029932d6b23))
(br 49
(k 7 14 0x23693a76fb18a42c2c93853e5b17197277d9473ce3645d1f1394b63f5715996d1e1629d0f1213c53229e8fce5273c50f489ec859f6979dd3420aad13985b152225b3b2165f4289929d1b5acc42bd4f8d9ee2fd2f46d2185939484f165c8c276fb518fb568850fb9da25960bf4bd1c498cb4fd3de715)
(k 7 12 0x3cc51dff1b18a42c2c909274ade2112b534887a1a4993e3dd324e512853e88b9ee3ee4e9f07b8b91b49de6242969ee16af0be9d9ef1f07b8ba169dc3d234d1214f97e858bf47dee0cb9dc84549225250a5ace5ff230799fe42d4e916288143436cb50a3fd112656b31))))))
(br 94
(br 138
(k 7 12 0x224929f423e9784e9fc4dad67699c350627699c341c4859dbfe922369f26c9d12e3c93aa11217f9f64af313a10d3fcf29327c4d9564cd21499215653e9d3889b0cd7fa7c1b662ab4491b1269d2ac3f90e4f9613ee7eff50b2c4b90f1769fccc970b699a7d0aad)
(br 152
(k 7 11 0x27d9686bec26ec54893af3085b16726687f2bc9f13efb08965bfd6b1b11b16a62b2e1621448b15e610af302f9c56a27e8562b2dff2d1f642e3627c8298a9720a5aaec5a98b1b7f8c518a91568369c48379821df62edfeb5050d3e499c4ad3c97705073858797fb159721)
(br 145
(k 7 11 0x3fc3fcdaa94848da162adee7f832cca4cce3394e8495e7335489d133059084d8854fbcc3fd36cb26e8d9fe995adb4448f346eba1f48d932c52b6a213262bdcff9c82256af31123fd8acb1133fd8aad90a4455a420895793f1b85892957117b890a369909f8db2dfecd)
(br 159
(k 7 10 0x24448ad446e0a5ab343de6e1f6f786882c4d56314892749299a9f19a4498a978da142427b8b8bf4bd3a2bc3ed014ba1c16b51485f69f8d843aec1f721979218da5dfe9912e55cff43d0a26e7fa4c499fe972ad22ad13e558274be9313a9f7d81b4be932adee214b5126cd12221cab27c93669b5fecb)
(br 166
(k 7 14 0x3c994548cb48b14156919c90b44d1b2ae5a24cab87a145f95e32c4e4aef34d857bcccb48956b509f8db343c9512fc3eaec932369f2ac3dcfe87ce50a1ef3948479d653a05793f1b2acfa9ca148da1a27ce6c54887ba6413efb8d99626c50a7de6690af26a456a13ef70fb3dd969d2ac2acaf27e171b669ec19a2b4c548c6c2455b2185848c6c56c85f631499122ad7b82764325214550ad92a45e697)
(k 6 8 0x3ec88c2c414c590890cee4a1232156bfc4be42859252b4857fc6c429554e9054883c99448c1642f3))))))
(br 84
(br 121
(k 7 12 0x78adc41b148f97eb525c5a92b2370d62c8c21512274bf0d2b5388a4ccc999472b0ff9d8b78f95f213ec541363b8684d90e4f9f48978819d365b2726b7f89b25c932147f93eb79b84d90e4f8877f93a7d9290b3fc3ede27fc5c4dd33a891f243374cd6e266f14e447ec2a6c8442c56770d4189b2dc9f2768f93e5fa0420d7e4fa749ca2e20c4196c9390bfce2a5)
(br 91
(k 6 11 0x276494853ebfca691b05148a1f0b3c4789ff3f4291b434ff5aa2424c9d859fe4356d2d4cd4484389d9dc2c43bfcfb1510e13f7fa1cfa2170d3c48b93f9dbfd061fe28de2852bd12a5)
(br 81
(k 7 10 0x3dc4ee7e7dc6c5287ba1e8710e8ba256a62c3410e7d97821df72f47c4388791a9a9f45d8af10c59f83bb151f7b88987aac8aa4a4288927f251131511b44a959a22a91a7e7110e55a256a2653b14a91a7f1b14a9192d4ed179fc958aff)
(k 7 12 0x62a4c7da7cab1ef2321a78a943ee2e126f19d90f55a243e89fa0d7657887b0c9fa1d4e2274d0ff2fad53e3148955c6c2bcfa4ec9f2bc57aaca72fe4a17e559f50a5a888bdc90a370b24a4ee36ff918cd1564fd210ef1b7fb152e99))))
(br 79
(br 144
(br 101
(k 7 10 0x20a5662a7924a8985697d259f85912671126ad8aa74988ff17c78c9522c509d859054553f7fb347d8a117e2e9b8fb19b0b8d84990b3ce2a791b4918689296449906714e893274911262a7398bd75fea5)
(k 7 11 0x1fe7ba167b1fe85a5c8584d16aa17fcbc2bea24c5426291366c6c7da36245491335111f8d9565f1e32562847d568dbfd9aa31e214d50a95253c8934e8a562ab42b5253c93a529234541a5065f096a0cca38a9491a2a49c8d9fe7152a856af31052d4f2899051fe31a26b598a7e1fefb42c859e72b8a8ff20b1b1e72b14257bec2d86696caf41c2d4ab7))
(br 134
(k 7 12 0x11b24ecb065cfe6a828cb5289894b5716e7f0a56596ea342826e854494a53adccb48ce47993346d2788a72444a6bcc79c6d392f91b246f31ee93c46a229531222a749d6eb515a798a32369fa14912941b54af36284dd4b1b3ed6e0c591bcd96f115a5194923eb579885d3495a3ef35b879ccc7fa8d9715)
(br 139
(k 7 10 0x2d46696aab2027d8244f63694b6f65a74369561134e9eca513a6593779cc6164c45ba4aa57d8b749429546295222152536b2c2bb4f0f75352d4af37fcb4938f69192b52891bce022952314991c9452d4af37f848946c52dc49d264b54b3f9ec62cfc5685f495465ba95f6f1)
(br 149
(k 7 11 0x2dd3a2d45ac452d8d94d29aad264a378bec4fcda91a5e1fd5a51bdc26339568cb4c65a2dc368774e956cb8ac2c2749148c62cc432d3aa59c8972746d1969298a9118b312965a14d8d93a40a956a44523295e216e659b47f28c294e250ad62af3)
(k 7 10 0x5bd9632e37050faac8cd988b1a274d968b706d558ad4eb2e2b0b22a32c65a5b4725b2f8d92f1973f78bec286262867e4551b4b5464e49fbc5153359647ccb2262b48565c560a29296a3ea3146454cd3c4da48b2d56142b533466a7f2d3c532ff07faaecd3c64a27515568fb2ad46f7)))))
(br 134
(br 59
(k 7 10 0x8aa8c911e65ba7451ad45d9334b8af489154fc8951a142dd3a12f394550a43c9b5a9c44898643d172628fbfd4604142a8c42a456e2448594648a1451ad6221e2c52151579a0c215153ea3a4ec9dcfd1551828d0af1146b58889fa149310ba6a756e0f24293b4ccfb1579d2448d157f88aa2e933dc2ad3a4891549bfe7ecb)
(br 101
(k 6 10 0x27e78cec2d4c5988ff9fd442773f3f9214d93a1363cd1757b15227b0f14285dcc41c56b3f4e83ccff45d8b311fe8bc8c438877b8ab7fa2f3f4897c4884fcff4397d3b45e723fea219e42a5)
(k 7 10 0x18aa723ea488553822f399da0c43a9d6aa313a8a8a329e3e28ca74285f27e3166244ce4f145526ad1175287b6282f92ec5428a728d6a122c52767ba2ea578c4429429522c59c8af3dd23266a8a72a55a848ad45f85fce4978f95ea59082165e5fa9415f4d4895d52b15e25242fc7c518855392f47d8617c528ba835fcee2af3)))
(k 7 13 0x244415969d1462ad962bde6b50852267228d6a106a34454b0f083525fe29429d22c5568a115ea57989154d230892856a42d8b311f73f09162abc2bd3fa997c489762ee629fbfc42cfba98518bf392edfea565c843ed5a4fe22222a515d52891a6b15e6f1)))))))
(br 120
(br 134
(br 121
(br 84
(k 7 10 0x7d0fa9185ba774544a149184bafcb79fa544a9063b841d151224435d1646c5085448216674947c929073b3e87d22ea7a5e9f85b9db1cb74ac5414cbf419213489ba5e27cbf9993b8fa0cb613e5797e7d25489318952248fa6c4453647d1195afcce10b2f47c42afcd6a5)
(br 68
(k 7 11 0x628f40c727c779fa447da0a144f8ee2b653c8d5e8f88f9dd0b45122629053147a31c8ba574d23f5ba28c725455e7e4f98e45d1f3bddc63a9d0b3914a31cc51e862d145f93e8aa9492455234fc62d345158b113687dcbcadc7c3489763c8d0b49)
(br 156
(k 6 10 0x194851221e65ec520a274ca24ac74281a50a9f24c47cee91628691252b3f042b1c42afcca10b3f1f63dafd2a9718a5f87d0d2c54f8a710a7d638911252aa5)
(k 7 11 0x1374bc97095978772567715276444859ba942157e6287d2158e274c53b91d4852b3f0c74b8bf31cad12f63a5d0a12b4bd96598a88899497a3e2145b9bab4538fa56b1d4a629e426c975655a07b1ad0a27cb6ad52848d154fb2c45d4a0b74f2b646c73e83cab48d1b4b6a54197052b646126ad8a9f4b21b426e5e27c9b918619b64a27c9da669b8a9f45f89f4da9413e7d5fa14928772fc9242a54d349))))
(br 123
(k 7 10 0x1374cd2f12e5f9133b0ee44aac44e7ea9a5e1dc9b18e8912e52afe767b089559336188ac7e7613b639f44f8f6c50be8997a8c829116191f44525559590793d9121f64b4924a4ace6760bf3927f49254c720a9f97ab42560fcee56a4e7e0f33f5585f21c569367b4565ecb)
(br 125
(k 7 13 0x12f5fa2e4f8da63a9443a6e9da5e8bb14998c305fa1e5f5f24b3b18f179f848a9b1730e3685044b1d158b88913ec597a8c4994d113178895927e4ace676ad24e9785653e3d90f2f03b9b5273b9fa2acb04298d222b442a269a097c44c68ba7d4a49d37293174ee2ab7)
(br 84
(k 5 8 0xc33149d956891871b12b1dcfa4489f62a8c2945363685448bb1ac47caf1bc779dc6d2ab7)
(k 7 11 0x28c3b95e5354542adc8298a52855d5d4124f4d42c44315568ba5e454a55b9110f6b712fa6a2acb4f86290b1128c2454a4292ab712a9d93f5349597b2cd3590b325e765589727c44a94f6518164fa7714a518ee5993f1113f2f5689d09f44a1427d12a525e955b93d27e25646770794f83fa7c820b29f3eab59749)))))
(br 128
(br 121
(k 7 10 0x46d1d24a47ca6c94938891f67f054f83dc7d1d11f5f98c8d8fb5fcfd2b2102a50a2652b3f8e89507b628994a9390bf493e87d65c1646c712120549226729287da7c3baacbf142524ee4e58a2bd8e485253ed7e7b12a90a267e12a62ce49cc964717)
(br 139
(k 6 10 0x139031cbf3dcfd2317e63ace4a9914f9c9124e5259193949566a307f2452a4ed1b0a942d35124fd3917f3b46d66b7)
(k 7 13 0xb38f863c164613b59c7d215b9390ab8f83da6646c74fc598b35189dacd3f4cc864a20b2304c93d4e60a7d22646c7082a76898f8336730591acd9632c349128512a9913d42aa428e9d9f4264ab3d26d664fca3a7eb3828a96289fadd2b218dbfc9690512d44a159609ec6d66b713242b2e7e056e37474ed2ab729a62b2e4313)))
(br 125
(br 138
(k 6 8 0x26f2126f1744ab422e9d9e6519f5532514628ccb4f8596382156e1f5969f508bf4949db2c908c793a564ac9b2fe4a31d2b42bcd2b49)
(br 139
(k 7 10 0x5f98f2522290a92147499cb144452162a24243494a84489f31cf71110a88bcd8a18b21568850ee5fa644853e638955f9ecad92cfc5b85bc8542152a4a72a348463939408da51c458a27311113215684fc3d937274fd24a498e4ace4b4aa64aa5)
(k 7 9 0x4ccd42567a4fe4b210a59098f1d0c30c63b8cb9fcec4ee4aff90c4c1128528cf36283d9f49295aa50c697b16424fc890874ee7e13b90cbd464fde6c5548aa94a2664aad1963da669593f9d84894a54ab33f79b158f11)))
(br 137
(br 84
(k 4 6 0x850775ba542cd325185fa643badd2b25146c5)
(br 89
(k 7 11 0x7f96e20b3d659054855a4162289065a42ff9e91d1231112b215687fcf4771fe4aab4bf09156c5d2b065d1d3b7fc864a990a110a893d94625a82a22895b85928441656950857f895a3e96a160a88a259632d434841262aa2c1442c44514aa889438a87d9284f92f45829655b49)
(k 6 9 0x28c28e9305132315471107f9192d44b2c4c923455969518a0f7479292524a559254cb2dfe32c8d9255b91565bfd2b2120a0959f54656d241b5234ca564a2b4c52262317)))
(br 127
(br 146
(br 84
(k 6 8 0x454455e6470b34c9e651c5c48c8dacd3211d9f9dcbf7989fa1c831dd6e950a391891a8c9fa1636c5)
(k 7 10 0x2953f0bb348b291c5c2dcd28bd242ee7e9911b6591b55a0a4c91f26cab32d1b9093f48d1b8ba7c1267b2b4cb3e88d21452a7e2b646950956589f25d5a599c85927e1967d156ad91d24f215aab12a43a427b082a54ad91b2d32c7085122cb4a92119695348ad12a25455a455acb2c81dd961f55a591461dd9669a487b32c8e9398fa373519682a373f27647d5a0f73b63c5c20a7d2b6760faad8dc8532b3))
(k 6 9 0xb34142dc44932cb5993b1159db2c528f38aade929514959a2e13479264a590a8465a0a12aa4c55398b8b34151522acb6388dacd150891e692a590ab48b9498291b32e42c5))
(br 123
(k 7 11 0x56d246598a24ccb0b33ed255b21092428b3658f332d8a0f22ccfb4956c7c264f390923132a4cad3e23e7b2943ea560fa9928cee5255b236388fa932359c94524256932b7980fe8fbcd2b496592b1e60731e64227cb6f395d255a0d24f96663d246392131cfa51aa64b150558ab9db1d5a27655b1d8a12359a64166ad4cc846383e95b2359d245f83eaac9b62aa64b11)
(br 130
(k 6 10 0x111264a4ab427f1f49cfa2953f4ac94528cb448cb07f2c9453cd255a2258a2ae4fd153f8cb90d2465ce448cfe90a652b2b2764864e0fa96d3d3f91862ce49fa9e2958a13e5b4855a164694ad2656c7)
(k 7 13 0xaaad4544d95aa519a27ec555c5c9faa422a4294a9f5080be2d8d6c727e9244a9416e921e48990c555a52431e92a51968914aa962cac2c85692e99908528fb1f45c8bd144da5727a483da6452d258e14abf27e20c4da567d52b155325))))))))
(br 128
(br 144
(br 121
(br 159
(k 7 11 0x54cb4274799c8bd1b53254c944e53a1952d48952950993e8994e4ca0bd4893b3913a36a64ee448992757e1949c9dc46d3e8966c141526d41891264952867a10e3d8e6993287112b3907b1ae96992a57e1c42ad7a6595e51ce463a6512b5)
(k 7 12 0x29a7d0fa1b543250fb0514244ad44484cc157a13e57a72894a88292b492367fa929936831c4cafd2b2d5481fe8982af4a920a92a7d9a26487136910575493220c871ee7245ce62bd8e895a9344487d2257a4e4652252a12abf0e62bc9f3297e990cb39a24da4949554854913456684f97f235a98c26e0a41482d35233e8c723a272af48c8d6a79))
(br 101
(k 7 12 0xf2315224e4829c53a770d2535253c892bfc9f4c89f10d9dbec27d425aad3170d2494f224c9f4cbfe7e6d13a4c93e13fa998f177d85169f3920a328c53c8c74cd3616265250995ace49e939264ca3bcfdfe7b15e4f85099a9fa796189862d24ae9769920a3287726d6b397fc8c27a992a84c9f47f9de0ab31270f339a2a0a414915e89f28a8d9ff0566853cfc55af459d3253b1d6a89)
(br 91
(k 6 11 0x27448a7c2d672274b55da544e89b850ad6d3175343cc153e16b3913abb4a9ec415274f952668a95a9272d4a94aa24416724b5524a844c159a2fc829dd3ab3)
(br 81
(k 7 10 0x4c53f5ac34c718f1722e1947719a5aa24b39d93b91c3c1f44f966134eecd8284fb34ca2463ec55449dd6aff21e2acfb15259cedff250c72cc6293a4fa58c52d6721dca14b88290534ce45a8af82a259a0ff96c9447cf248e5ac52460573bbfd1f44ad5531b)
(k 7 11 0x639ee2efb079558b34e8bf1ecb363c2c17aabcc5762fc56cce42eae774b885977575987325cbb3dbfc284af4a882ce4792543ba758e1ff250919cc157a2f413e654b9dc796288f89f5e92357ce48789f509cc4fd235eaed6a3144a98b2d2d5531b)))))
(br 150
(br 84
(k 7 13 0x2145bcd48890b5363679b1c46ea63fe6a444a30951f67a21ca7a794f3fcee43cff44c6c92bcd8f2305562946255e69721e3ecc7226ab8883e91289aacff5196e2541de4aa591d5f9b48fa25e73f11b5b88dc8c88a36ab236b78789512563a1439ade1623699276a3087858779daddfeb3)
(br 99
(k 7 11 0x24e85858858d885a162279855a142f50b1187a2442d1146ece2164a2228da161e1e68da545aa244fef2a49a4a4c744a90b4fcda3ce93312490b46d2543c8fa1646d0fa78b39b49732923246ff3cd0b3bde522991fe27ebd9287b2cc891a61e254919667d12a2fccb314e88911b7fa16995a8c315d8dbfc5764653d5d8dbcc5eaba9ac2c4c8bd254f6089559f73551c3d2339)
(br 89
(k 7 10 0x2ac5f8494289f48a64214cd5bd2457e72274914c89d23ecb9a89d1564eb2e930b10b12266adce61327b17eb74e885265570f1963342274965a36854489a8894f57acb2741467d2260acd09a349052ad12859c892afc58492a490f9ca14658ee5e9399aa4532ff)
(k 7 12 0x21644d3a48dfecb0ff44adc214926583dc2c3dc6c0fa38c8dfecb24617e7b0b232a5ea626f1119655c7e7ef39c8b511343d5685087aac66a7d0b1b19a3344b93e55a14b5a985aaae7ef30656682da369f2ad0a2ad6acb4487fce47fa36492370f0ff98ad40f6b549465c093998a743b93609f7fc8c7fcfcfa26c9762a4532bd))))
(br 141
(br 84
(k 7 10 0x1454949293b2be3b4f18a469455a9dc5a9462d50b3d0af8ea4a28c859e85a8b59ea14bf230cd2f64a4a87727e3ba658a9723e2d2ff1371f9292a21e7f8b721cab9fd04a2845e8b0f22eff9ea350ab316e4fd1a4a8b721a9fd048fd144fe8b112228f97a0ee2da8e7f395a93d123410bacfe8231cf3390f21570f63d144896da082acc618e7e919c8ab0c73fa2ad50a89)
(br 156
(br 94
(k 7 10 0x28a544bb141ec897987742cb34cc1416471828971ecca9d0712984c9444c8e23ec14ee25c124f64bb1cca2442460b3b1570f44a144284d1f48982a662748926e1ecd1534d84d9645d936993d81bd22ab0f363a2e9fabc3350f8ba6d12b5)
(br 134
(k 7 11 0x11b0512e449949507726c95234f6c51663b8f38f831cca7b579969d07b25cee5993b16745a08b312a59a460a4145320a65348c51ec6298e973c831d042bde6c72770544a144a88ba762c9dd220f3114ee620c71de7f111e71f22e4fde60b73f9dabd12b5)
(k 7 11 0x20b3b196ff22227465a44328f2852f832b3512274cd08a855982d546af0c5668895ac442aca727d8a59a147f857ad5122743c8ca912d4becb4086517677274b50ca224bb829655aa1416ab7214be1ac5bad512af4ac5c4e8af32d6a3150f0ca314f25f4289d1963d89944ad4328c53c9122cc8987a16ba11242cff8fa152ac7)))
(k 7 11 0x196c716632c5963a643fcee448b30451b50a898b836a6489638c52261a91111b4a62223318698e0db4548c2f4c7aecc532283590852658f3113f63d14988854a89fcf531263112157a15e2fa158f6944ad40912c9ec1eccb3c9b4b310a98a262e10a5aa257acd)))
(br 135
(br 91
(k 6 9 0x16b39061a4f3b45e72951fe0fb48882a14b53bce61a4353f45d528921a7f873217394885761b3b42d5224a9c9dd3a13b1f4959ab3)
(k 7 11 0x59aa47fa4659ce448cb35483296a890b53bc3445cff21455ad512a910a22e85448ab56e46c72b641676b39ca8c51891136cd2d4f62ad230a35aa25521227b112334f73709b224f6ab5e9052a422f45409568510221556cd598194b3225239ca142250ba2aa491ad58f11))
(br 121
(k 7 12 0x6696aab22292892b363e13ecd98d4c4293a1123ca7d9a0cd3ca7e8a91c5c216162742163ca0a852753e2149d57ce66217a8895e2d4beab09f9cb2e46c70895a8cb4e8ab32ea607922502cba289d33422672911125793eb55e82766da29dca2a25522acfb32c7dace92abc32e725a97d8f3f)
(k 7 12 0x11721643455af4448af4cb1d6a2f59acb09963a1a548a966c945597a33466cc4368f61ed7e0beab32d13458b89fad42ad122ad53458685ad4c548895ac345484c9ec4c8de3da256ac785c440b52460a89af986a3851cfe7614665cc42254607765ad6630d07b578891ed96c78b8c71326389aa7c5ed4c5bc34c744d6ca98b532cb7868225494f92ab70815793ecb8b8991ec2167acb63cc45f98e65c8e1739))))))
(br 136
(br 134
(br 84
(k 6 10 0x2342fe46599452374144a144b9454488942b1420cb32997e5051245d213dd463ed6e17e791125fa35e6a52464744f93723136a5388ab23e5fbcc8fa5e8ba8c8dadd12b5)
(br 90
(k 7 9 0x1dcbf26c4f92249d4b5914a3de6228c95a7c27e56a526ce27913e5f88ea62651174f936713d879a7c7152ce4566ba0c797d75ee3dc3396e7390855bdc5395e5f96f0b9385b94e672fc5fbec1031f338a55fbcc1dd317dc5e7289)
(br 144
(k 6 10 0x112c519505089829b49288928aad1127d828569e6bf0f67995f21d053cd964156e9f14e3cd7e25d5a44b1d4a79)
(k 7 14 0x579378fa5f0b49c4bd2744bdc59912226aa2b42b68a5918e895287b2244b912650b28d62856e5ef78292f0c7ac95944cdc2fd7a6393e1e43298a6384931d7e97224a5afc9c07d3ca7e6e2963e3167e02f9ed3f3729d12f30f39fa5e31e2efb12e59893a3f591f4ee414639e55a3ec27d319bc2c5252e52ced7e23f411e50544bdd0b39))))
(br 99
(br 86
(k 6 13 0x10b2fcc43de635d12ebd079858559e5ef49262448b34c8b7898aaa52c7eba95c2c98bdcfb9ca44415254c865a95121f685c952e2c2a541442d2ec512e25d332548c8446882d24a4a250b15)
(br 98
(k 7 11 0x8926e4caf498a924ad315ece42f5320851ee6e65cb5124c444a56bd9ca449e9321ee7db2d13212920fb2f8651f6bf3da7cd2485321219ba923dd96ab44ad492a562adee17e4b67f2b798a5092ced0e1c4894f92d79cfdf6a9)
(k 7 11 0x454990bf529e42a94aa916a294b53d90a575396592110a5ace5e625a8512232ca79fad49b9465492d42996a57d88551442cb4a486f2bd964b54eb50c63d8aa9b59715272968b49b62af31175a85395e5fad65a4e4498abec428539575d5a82bf37a4c2c32cdb3b8abde6289)))
(br 84
(k 7 10 0x39adc45e36fb0be0aa991e6b7369661664bcac9b2fc4da174538859a6490a7e59bdc9fa2af30ee9584bbcd367155c94a2925a9a422044b912ab95844aadee25c89204959559f8992f4aaa7b3f4f9864fe2f1b7d92b0ee2d52d95cfca52362ad1b4ee3e4b65647cbf0e29f9ba25e6c5)
(br 94
(br 68
(k 6 11 0x31498c540e655cc62a790f65683d9967362a4489a161ee42e1f3926218d131e73f62cb5159b848abc972269ea7e364dc96c4d0f55a1442e8a514398ab42a467a236fb17e55c2e62b5)
(k 7 10 0x2b4a107d8287d9e71550b342629162882a455b3909f2468aaacfa04b9964acd1599597f1528a668bf3ee62b550882931415569122a9f26e4855624aab99885d14aba4a5d5a7922644c91c95ee3348ba472515a4d9971f7991f4845ad2616214c50dab50c5968799f6979087b5a9966e0acd55315aa8482ab44f90b4bb163699))
(br 89
(k 6 11 0x11b09156a4b0f04c9ce5a9ca2a455024550f5589ba1f15a488da944c8cd55c96430b1254c9259091517685a1491b369232c4bd7665a1731a99234842ed0b499b82847da4b3556f7)
(br 79
(br 144
(k 6 9 0x79a941e62a66879a051b52840d248da656aa109b873a2957493cab43347da5de62b479b34e610b3cc5441532cd55c9426cab7b87346c44aac3992e99859174dc8bc6df6c5)
(k 7 10 0x46d2d25a9ca2a454e6455024b448b2d570b0da8a915314b58dbec668cd2d4564db2d9b898b34b51132d19a5ac555622a66836d656aa12b4c52ba96cc636f308949d560b53d9cc8aa0492931968792d4cd8aaac4de7a8a8cd98c6de60e66d16b1514a8a96a628850db15132b598c6df717))
(k 6 9 0x2b4c544c2256a668a50895a99b318d8629ec892922267aa59083d95b378abec3366214a5ac8515a482951a5ab167224ea2ad512f3)))))))
(br 121
(br 134
(br 84
(k 6 9 0x44cfc359e4fb1505bcfcee1155f98c22ab73b97f3fa0a54494713ca941e4a51c5362257a12a44ade3eb5)
(br 60
(k 7 11 0x3ec14a52d45a94a1c438912bd295262d4a54957e0bdadc1432d8ea50d7153ece4928cb0ff9da7e8f9dc38af62a47caf0c2cb19657b1d4a2245e9c56b591121124dc144dc54fa2249b5a87d2249b2fc810fa5f912c75283ec14348fb152955b49)
(k 7 10 0x2551511538ad427e694a93f3e94a12e9529417f3f2cc14da254715ad2432a82254a5489150af25626e5ecb5295b9fc153a254b0a564d9c44aafc0f6bf9f883529656b3920a414da17a57d2c9da3e47c51cfe931523e47d5e47cbd2beb22dc9b18ea55fce56a89)))
(br 146
(br 127
(k 6 10 0x569e53915a5096919b5b268ad3ca5c3e942328cd284959e8950fb3925c50b34a93b849a5d5b3f0c72567254a945052a504d252463a94b21dc9b5485e89f524fa50afc4fab4f315)
(k 7 12 0x8d98e792362bea63693749cfc4e4794ea362fcad63cc42753e5492d63a942f4f228295ce4792a53a2b69fc7d566382c952c77dc543e8ca1e55a2bc4a8975493f1f8d82b53e792953a1329f2a49595a6595e2b63e79558592644baa42bcb21f552a517e3e85ea5d5a7963c2c4acbd255399f893a7ea6197272bc3cc7c4acfd564fe361642b52e99097569e58f05))
(br 152
(k 7 11 0xad15a4b4cb0b14228456c2c5095aff4f8ff25b0b13d659e465ab58ea5236a9a5a2754223663a961606d50a5b3f295fe95030ce58e7f9393295a3351227e52bfd420caff04fd6c50d24cb7fab4f31519a13e559c4992444c9b4cd5e88917a32cbf63a643fcc73cd255a2bd49272910997f9b45fa752b05)
(k 7 11 0x4151522a82cac4b94a82a2b1f2167f90b5a84fdf6ff8a8c70a595c2c4fd56638ab8fc149b93f63bec2a54a0fea515244cfdf6ff4a84edff1f14a3fe2a09f25e8b2b829e55b4913f4a91b1428115ec752820457b1d12b52362d58e9509f2bca10895793ecb4088963a9616112b513e3344f92665ce5121e55aa527e52a55ff3d))))
(br 101
(br 127
(br 68
(k 6 9 0x3ca7c98b1c3c93c98852cc4f2157175ace49cac31511362b34ad94a8a9157da26117568a59c9e44ca72b598889a7c4c8b59ccf59b5d18e8a88dcf5663146d2d48dcfc5e9e66245df62ac66ace2673)
(br 76
(k 6 9 0xa9c95130959e895929b45693a314828f2ad6392a16aa109eae89b399769536cc42d495b085a92aabc4c629e44aaee632315a494919c93f44ce612532a1d76b3)
(br 156
(k 7 10 0xb509f4da94b2126a54fd1532c348aa0a33459a747913e14a65598b33b93659929f48a891274a2496822760a4553d4c56a9512a13b45cd2144b33f2ed3a294918515994b5f48852a449b2b28ba7cf2ad)
(k 7 9 0x2949f94b4b27e5a43e94b4192c544f942cd091a6d2abb1152d61a17650a544aad66213b8ac4c2b566bb928a51f48aa84951421f4953b9372505dc945dc153aada49a426d8a3150dba90d0ee4dcc4e2263053144fa9515568bb13656c564a79))))
(br 125
(k 7 12 0x2168bd4c85a2ec70b51e65f0d03295b2f0a74e50e49cee1a27c316c29305f499ee2f3f16a2d4e2494b55086d4a89956cc42b62e1bcaf4a83d8df1721d8e0ad3c984a48ad3cc9c4e8652b4f3394fa9427e4ea7821e7f0d31e7627c4fcdc3e92a56b1e2f1520a8b85793f179b89e84a95e9fa9e63178d80f29f93c2c98a7a968f25ac5d8e89)
(br 123
(k 7 10 0x12a63cec4e8879b92563cbc54e5615663cee3e2628126292a7495b1e5f0513b2be6f55c4caf89ca1c3d91549c7c9894a126a59cd7e7606526ca39d93995a1c17d3a488da1946f3ca4e5f0d24a86844b1c9c9fe62504b0cc44e95725a7859a745392b4989159c345390e1948949b1e5f0b)
(br 133
(br 68
(k 7 10 0x639e4b50f25ace52713d63ab6245667316a5298acd0e6558792d58e31ca54acac5355625515336c31319a3342962e53ad50215f8b92696d1497a9f1b39905314912d4aea2a9c93993abd564b45298a7913b57ad58f31)
(br 76
(k 5 8 0x5144e893a7d56254da2b58f3113a59d8e24e9f898c795c8c489254e976b3)
(br 60
(k 6 8 0x529314f69aa10935e898a448fa4d8ec513e8fa5e4bc27d4b5f9cc3423e3fa4d7a195394553e2958f250a5315221eca54553ead)
(k 7 10 0x7716631d4b2b0bb95cbc52886a95764ae2b610bb3692b1dd3b2509f2ed3aad03bd7e4a8d98e2d5418684a8779285dc155a9d082a755b0d14a56b1e926909156830945054a94121a27663053884e92252d848fa1a713288296b2b20a8fab456cc48fa9e2cd3b252828296b0d3484a8b34898c498b34e9254ac8296b314aaec5998e4f882abf253295a24c8795a94b339))))
(k 0 0 0x0)))))
(br 86
(br 60
(k 7 12 0x2fd1f5252f0b3fc62aacb723e508c5296928122a42e3e3fd422664a2171f1fea15ba7c24b0b4b8519dc859fe979d90f41446e621eeb607bada5e4aff1122254e4953e294c54149887badc952f0b8fb1c55925414894f886a4a4365ef725efb057e4b1f4bcce25ec75fc2c82a5e4c636131afd151592bfd2ebd)
(br 78
(k 7 11 0x40a4c474ca2773108198d260a770ee3ed054997624c772844ad23499432dcee5dc1692590fb1770b2171303bc4cbb85d269a31c495feb30f67d949495ff3f167130ff3d87b3fd66bb9d8bb3eca18b84ad0d4c5259dcfc98a4abb1fe1dc9f31cb38589d8f6f73fe7e1dd7749829a4638775983db1c3d8eeb3928fb47c4f9663b9273118e598ef490976387759c960a99)
(k 7 12 0x1250f7a1d2416e953b97a4fca54987720a932c8c70f5410972558f0534ce431499ab90231c879257f9dc9c9326507fc950d9c8c544d048988bb1df644d257fda6762770f44c0a2c7afa830b0973b8ab25ca563895133252dd66ff8f9251177d9ff69216226c544d057a26253a4a992628687724cbd92ce60a91)))
(br 91
(br 134
(k 7 10 0xda59c9427cf22248754c548aa74454a98f95ea505d9dd2220d1f24c9f9dd52176913288aaa43ba7682950bf9c9522a63e4ec8589d15244a56773917e8794947e174d3b89c9948927231a555eb50ee2bc4a8fa779c89524c27c6d85abd1305)
(br 127
(k 7 9 0x54976416729516a52932265422652a24c8f96a959ccf44151b122a4aec5da649d89d28a0a20c7747d6b394acc42fd52274a92656622a21d4aa909d3493214b2d54accfa2cd422751509932aec5f88da773f3baa52b25)
(k 7 11 0x237251424495259889a544acc41dd7645d052653e5487728567254e850a94950a5449392ed2b310ee2ec9f2cccb258dc2c4c57613998a2b174f84f97f252841773998a553a28452c5c8bc94176a112aaf8bcc636fb)))
(br 81
(br 127
(k 6 10 0x52b14fb2967da773114982863a254918a5aaa6770d10616a77266263354247d136284cb16631b0b59883ec5422676a51313ba3eb586ce46698e5987726c1f6779fb155246e1f25)
(k 7 11 0x27233567251121f4316b6939cc3431d8a18a4faac8ab1e4a2ad5318e505521f4a51053e94ac7316733b0b52a43d912c79d88724e572f86bdc30c62943178d9390b53b8b5548a992cec5298a5acbe1a1053ec34c5494525253eb0c2958a44c5d8efb))
(br 146
(br 89
(k 6 9 0x2572f44c6397a3292f0eec7969430b0fa4a87713b1f2f4ca2549712aa90692749132aee5a0f6bb50bfc5d8774885e8ff1f4ef3f2ed3b05)
(k 7 10 0x11b8bbed0513a5597e1e63663c2c0cabd25576ff1568788dc5df646e0a12abb1431b7fcfc42cff5d8ff5f885a0acd4f85f93e39beca3bdc2bc9f32a364ec2d7a1f44e994859fe4e9dcbf639ec559f627697bee0a334bd2845583cc7e36c50711dd8ac7858bd2fc1ccda66a845e97e2d31b2d25d3bb15fe97))
(k 7 10 0xff18e0bf96aa5fe951f604fad5434531e1616aa120a2fc26cce5faed6a957fcc49b898c2d8e0915e9529747c24d8e1e57b317fb143ed6a828bd334474cd4fad5421f6bb0ff89a7e5dad491966a94a82ed2b1704fa856a2ed2b0b05da856a0a13987f5dad52aff988878a14f89f1ec978fc2c9697a508638f3318fa26ff0f6142ff4bbed8b1b)))))))))))))
(br 94
(br 124
(br 76
(br 127
(br 146
(k 6 9 0x808871acf7489318b83e97ec713d80a16172d09b508bf17f1398bf42a4972ecda4cc32e8f134ecde32c388fb0b63854ced3721)
(k 7 12 0x7dca4215f63ee1e8ca172d424273313294a4a9eb210a12a3293d61e28626544c5091a8c3c2746d244a152cb6320fb3294a4a98b310650bb18e93a59c6ba62c6415324e975d8cbd6432f098c5c2454b19968c58485084a9e66225b2f8ca94126a53cb14f590b2c5f862c2c4497e22445afcc2254853bc4e6244c1373720c1fd7671a9a9490b1632fd))
(br 133
(br 99
(k 6 9 0x10a3f54a3f4aaa7d8b310448e2a53165e2952165c65011394b5213e87ecbc9c952f723232c851e4b4fd4843ea5c3e8fc32cc57f25)
(br 78
(k 5 7 0x1fb2d465010e2121b0a3c90a96bf32c9497a4af5)
(br 71
(k 7 10 0x40431643313d4629eb4514a7a9014655240491968a531498d16424e52118b1144c97a6e486a7317eddc7a848c95fa5914a13132aee4a49462c85536101b662a1329314a8a91214c5faa1628910f311285eb09)
(k 7 11 0x1310d688a6227ccb2513ec5212f5131495fa878f536a841e53e495451fc508f29f7b895262224c6859684fb145083ec44f2f5848af0f2b787850a54c57e896a1e40498cb53e85079508988c53d6232f4fc243162244488a7c5b555574c2444f2bf98bf4cb37))))
(br 135
(k 7 12 0x143174641c5ea294c519a54bd47ad14872022ed5d7ac8d1e45e6e4650109b3ed52c563c444a89ea954555542071a8bdc32d563246511484908e28caa4424f2a16288499aae949a285724e6f1109356d37aea8b217acbc7a8571fc429ea4aa4c963d4485ea21602554590128494a542849595bd5763d4852a64ea5373126485ea80955f6b7)
(br 137
(k 7 11 0x23292a748cb3492a2250d149293751622f70ca4a86d2554225e88d1450931444a14fcdd8b0918a13b17928731fc6f0a591a3c25cca9f65892994334a931a8e8f4a43e8bb51d5f3287f50d14b2a8b375bc848c877147988bb5565f11a282fd6e9dcc4b298b2112f4ecbf989841e4ca5b54a42aaa2fc21516214f69f62c466efd)
(k 7 10 0x94aa63359621cbf9289197cb44c525a298e18ecb1232f2632596c5c978aaa4b2f478854bccd9b98f1118e2dea63d4b6c941b64b6124a9d97862847adc9f7acdc7acbe2215e24e655b9acb08de2757e57a4c316524eaee2f2119625b370f24890b4531e224cc63cbc3899b230714949baa6c597bf632f7)))))
(br 101
(br 80
(br 126
(k 6 9 0x8f19498a4b21126558b0c9616f703c92e9f0ca7f9b88486148a7d56079b7c451f132c24d827c87a3d2e324862607962c8430c4e62ff)
(k 7 11 0x4444f52f858a5a1c957f91910b47957117bcb426e4a46427cab899194f5258b8629754d7fd2cf217688a9423d764b8ff4da972510b3990b479562ec49d2dfec536c842c27d9477fc66421ff1958626445697b842cfe732acff3094d44495d5495c9424aff7dc64f3150c588ac24bdee3fc369617fb166222c8725c5589732a7c5866e7f0329e46d9ea3e2709))
(br 72
(k 7 11 0x7f4bd0d12d47a9453d1eab09e99b3755a1a4f52163a7c23d4a4353e3f5091ac4fccc99cfd571323222e85b1e4242cc710b63c853efb089a252510b47c650d529254351922286aa643513af9bd56f709b0f590a4aab2892512a295133d3d4f214a42c834acc45bd0b4ac950196852a24710daf71ea92c843bbf632ff)
(br 85
(k 6 10 0x7945e133d079a7c849f89f1114fcdd578493f25e42505114841e4854f8792153b9fcc5fb1320242489bf6620a58c8c5989ea7990bfc8a8fd48626484fd4547fa1442a9632f7)
(k 7 11 0x3790b3f9317f8f742d2eb31133fdfa44d173fd9a117909fb29139909faff0ff49885cc5fac73c87ecc50aa5109888cd25cb0d74fb90862c25150f2fb949154846690142c4c898f30b47911465314f48cc8490bed8e3f436895294f262915336327ac843365b010da254f5424fd3c92d42cc5fe9f))))
(br 91
(br 80
(br 127
(k 6 9 0xa927a27b3390a26bb212909fb4b0bb22e8cd2e5a52e42849fb7324a083b0aeca6d2e4284839c2c4a94b4b25e89aedfb31)
(br 125
(k 6 8 0x485150a5927373c9940babb4884aa4b21454f245436bd5528f122348771e52623c96a432f43cf649499c851543d0e9d)
(k 7 12 0x13d486baab2327aaec3f4b284cac2427ea8a8ad1ce6454fe15c2b91e9108fa3a74a3915b59fcf64fd0f11f335589d0332e9473da3cab5dc4c262797e9253d489a97150ca7ad14e64244f525a2c847a92a911274557e7924a7aaa51e1e5272128a86d90d3c90c3d562551509110e5fd168e14ca79dcbf98c9497bd53b0b)))
(br 84
(k 7 14 0x56435b34aca141f68596cab1ad1e23c1ae5eff41a944b5154792f8588cd85fe0d745898ff119b0a3e4225b5751435a8e85c857f252a24ce2a87c34358a5c2c42caf471166b929372ad0f3fd0b1166b8c9f4889118991343d214454a21e968cd48a422ad2d88a9487a43158c86b86a241f64242c042332f90886a332712f8cc85f64ad2f42438912b4c9e160fa21d131125e3352f379c61ef5)
(br 72
(k 7 11 0x95a4e20c71978bb89c347e855c4cde2ae9725112899014659a22486c4d5e0fa9ea3244c4ccd55a144190d24266c64e20cd7da17190cd3f633471f61e6168991744d0b66cc512a509d85a1e848fb296ff9090b43d0e42d0f66bd41bd3a1ea2ae7a86dcc4953b4707b4e9567fcc4a249c42e62cd1219290986aecf226317272156030f055cc5124c6563fcab9ec2e5a95)
(br 125
(k 6 8 0x10144430a23150f321121444f219b2d43d0aa521a47abc4650d3d6825152d98a0214a4acc50115ba1bd6429d)
(br 133
(k 6 11 0x11925a3d68a2bc86cbe664b4fe87d04968858487f9ccc44292d22e93ce59b012624563280c842bd0f558652153e1e496a1e8552c442543ca5aa555662fd)
(k 7 12 0x4e89d4592155d748492110a8aa54cd998854549d2969643d4b12198ccd56435012623d6434b35bfc4c5fa1b4618a8849fa8b1ed0a242cd3f50d3fd2a45488c841e46198bf54a51c8c88aa43194068e3f6628b22a909317e9aca292f8aa1e909fa7b4e8989115289d4ac85150854ac242963298bf55713))))))
(br 126
(br 80
(br 137
(k 7 11 0x1848713e5d9fec26513e4389f3fcac7f88b21d57191560c3314554b7f9dc42d0e3f898d2d16bf0aacbe2227c97194889494853130afe6e22f3f43d561dd3a7b109368ff13a3c994ee0ca791cc6185fcbcf6972ee228f)
(br 123
(k 6 8 0xab2430b10b2a68f2ad8b092931512b3b93b30cff3487f95661528ff274b4a3c1fe9e5fd2c4b91e4e8a530d86172509d99a8e136a5cdc9d9787b30caba989b52dff19)
(k 7 11 0xbf22a4ea8b2f2428f032d165e23ca9b16433125e18423e9ea3c86c206526e534fd844ed3e962748f1313693b4b5fc9424c8797847c557e0ce47afd861365dcbe330f16d019e970bb6b164242c14c8f216a9a76679097f6112f8aa6e4a169455372f12e90ceca490624e6e244488f2a538d2e32ff)))
(br 68
(k 7 13 0xab0f23091e4f88f55b1404bdb66f2113e4b89755c458b130a5889220f652cbc4465e9f11eab7b84bd4a24cce9dc85fe27c4fa3c48a744ee42ff242208792154a48aae2719041a943c90a41b16320599ce8a2958f2f0c72baff62c86160f6b30a5d1d16858f69f1cca2a745290b4fa3c2156614a42a2d0b4fbfc13e855791e2ab3b9f94323ca18a2857faae2731)
(k 5 7 0xef1329e3bc2c294ab87823d57537b8b326c777fc641fe778991729e3bc2e4a95)))
(br 136
(br 71
(br 80
(k 6 9 0x92961a294a3edeb21121859ee316270924a12e5dbedea514859f6f58a889cc5151064ac834de1ef5849e42ee424b5094861628abb30e1e4262649c3aaec3da5dee911098a9454258a1b5eaa9)
(br 84
(k 7 11 0x7ac04465257ba267d0f786a4a113aea96323ec8cc3dea711197b87146626c52464482aeba898c8bf336020e2a54345593348ce325156c57b8931269f7d846576871169f21a8098a44a32ab899614648c9c48997f0110d4654a89212c517e3cbd6177f2027d8cd44d56585194051327a8c90a3eb1444d5649a2616af)
(k 7 10 0x1eb211ee89c2480a2a13f2f43cf79c90f3dc13d571384a1430d0b45909988f624d5e48484c4c42a2af723230deb0f559e4336268590d495ee20221ccd7ac3c42a131321a8ca4af755855bd5013ec7aa424067b0b2131357896a24f54654a91)))
(br 61
(k 7 9 0x216f54548a8653d5154f87dbd515529e484a1e43cc7979377ba26850f54f82bbde1a4dc42d129f0b24dd0144abd8e4dcaf1193e90944c4c4fbdc66a027ac3d569109784842deb0906d7ac547ba428992216498a27093cd14e63dc4dd2785a7c48893a46a9a6ef53cc3d56a1)
(k 7 10 0x899ef0d18e55a1a710f744d567d24a44cf7868af2ac8691343cf78ca02573e887a1c87a1a63cbd131138cbdd8aa90f22bc797d8a9294ab8784993f3743485b1e5e4b4a2c35ee1567bd1427a9f9b89f55c262689)))
(k 7 12 0x5a44ed157f839d7e260fc349ce163ecff4dc847910b9687f9ee9b8a8fb44cff0d239c2c7b9fe9b90a7490a1a2546b2ed217f9ee4bcf74e52d27a12a27e033d969454e5ee851eac7858a0c9d2189a444fa4286a2a40450c542e8d24cd3b368fa3793b4cd37217f90d0c738a4250c55ee1613894315486260fa2fc51285eb1514a348fb211613887148a02852423e92238a027ab1e16a9))))))
(br 128
(br 68
(br 126
(br 133
(k 6 11 0xb494b9c895909a48b8b590a448d89ac5d1f46d2a23c8fb1d7e4b53504ba6cde264cd3590c2426f179ca42cd05119432d552a15d9bc4d219a95f2268f2bd4f15d908ab2de2666c7c4dd1e63afd6b31)
(br 137
(k 7 9 0xb31666583ed5f373dc5c233475053a0c27dd74cd9b9471414299b3f8dadc428b52748526a610859fc44f651d0f2969a90b3fa0aac1f73710a2167e8faaebe424cd27442aae2e4d48dcfc5bd4b55cc68e9f)
(k 7 11 0x9d272ab055d956a2552f21073ad93abf27e4f931a9b3499842afc28a567227e96668a5c84cd9fc5c2ab314b5414a8aa93f315059b1b2322bcb71474aa7e3613a429a44aa44cd0bf126af0c242a7eb227d2266cfe2efb09b5a95622eb58d8812831b4a9175f8252958dadc94c5d9b0f)))
(br 121
(br 144
(k 7 12 0x811ccab24e8f369521b447a74cb3509fcb5224e87366a544789749caf2acda49ca98f64fcfd3a27246e7e9f66c149d8711ec99268b73191b276ff19b37478af918478ab388414c95c4899a7b9fad491a3648dfe236af27d1f0b59c932ff2688dc7c6696aff0cb7fa6e8da7cc61273693a66cc49e82799b47b293f234790512e1ed5e5b9054fc6e7ef5)
(br 102
(k 6 9 0x9b9ff090392d463a98cb9fc7c9f93f10b4fcc6a72713784c5c5b84d95c7b3ed1e56c7b20c9b4f89b262af27e2e4e67f1b)
(k 7 11 0x82d0445d3f3986b2550b3d0855593f4aa0b2710a5a863a1442eaa9d2d52a2ae9d13f55a44b5828b50c742891d553a27e913d56a9513a1565793f3f48857cfd6b058dce42ad0a4fd6a47c48c6d2a2548523e2dd0b315f91b3fcb4aac98a74b524618c8fa989d222ab3fe7e9182cb4244479b447a155623d6a2152d246b54a84d8d7230c785835a14b5a5c5d7f09)))
(br 101
(br 102
(k 6 8 0x1172dc8d8ca42a0a9f0b74ebec5091f4e890a729d4fc2c25a9c95ea6859421d49ca5a85236f525a46d239cc153eff)
(k 7 11 0x216f54ea1c8d847c2d3b052164451b3fd0b4383ea14918990b2cd3182cb424e9ca3e1646d0b438ff11f1b10b47c9e0a2dcab46ca49232d89ad4479fe16aff16b17438a6cd44cd5685156b589c24558974f93a2ac98a7c9d8284ece43689f4ec6dea3fc8ba267b09b23c9c93dff531329cc2d6b21))
(br 91
(br 141
(br 125
(k 4 5 0x2a4a988598ad45a95321152cd)
(br 34
(k 6 10 0x96a1225415e7e2ac9fadc167291091829054b52a8510590843d55059ca7421e7212a4395f39ad891282889852115f399fad42d6262d642a9)
(k 7 9 0xcd10b3319a4153a54c8466895429530f226668cd42921232cd7a90f28228aab0b4a82bcf64f8cd484af3f82a448f9fe28e7b5050b19b53adad43d50524e9ca55222baf5255054e9522bc99a1e90a74a91ea27cea2cc831ed2a91668ff1539cc2c51cf6a092185893a54cda9d6d6b7d)))
(br 133
(k 6 11 0x3342a57e2a491898a966cb44895266c847f9135588547c2449d6a2fe5b1116a2a4852d443d0a5aafc8ca4e2762ecd13b05b5905262b52a6cd2685aafd0522ecdaa86b2fd2121e93c151f39)
(k 7 12 0x1571f1570916a596772110a4e99a2429d3d89099a5727454d3a8b252478adc84cd4e9ec9992a445439e94d50e42abae8572aaa4ab6479ed111163d95b4fd574382c3c6693a549212d4d6264a914d5492d4ed0432a0a9f4592110b0912d88ad42ae87d3652cd2425361e93a74f62d50f1232d10fa6c245aa9b2155c4c3fe2688917938b53343369b5d8790553642fb)))
(br 136
(k 6 9 0x44cf515e4fd5b0af535587321eab1564fa3e5b050bf44e5a0b38d95355c3e0a851132fd0a7aaa4439562aea646c8da5b131227a8913d50e5fc3cf611f1343d862bc96a728f18f0f25b132fe16b5)
(k 7 12 0xcd1d42ba5493a5953d36bfe423fd9af51531759ccfc9ca7caf488af4e89f66c145790544e4e44ca0a16875482b95e913d4a3a9e6b18e9fa1e7266ad43d6123d4ac9eb054e8ff21c3f95e479ec7f95e4798f0b5aa64858b53a85ace5414b485cec848abacc3d2a25b3b27f4127cff899695052d0af27d2227eab27cb642d1e4fc8f87ce60a2ccaf3ed9a85))))))
(br 84
(k 7 12 0x9f2fc8f19a4fc443fcb2ced0e558b2bfcb2aad1e04ccf5ff194848c919a3c4ccd4fc6c237256684f9dc47afcf590bcc11e96c4c6697f0f8884fa6c9ea14358b2b149eacaf59099a8f8d89b156485368da7de72304fc85fe243258584853ec58d88dbfc929ea4251312321628c555c2d1e14d9aa4b190ea4fcd68c9f492a8435bd41dc9b929eacd25a464a190afde697)
(br 76
(br 89
(k 7 11 0x46c2460a5715e5f9ec2759627b478da7c3d43790ebb8d93a46c9d1198b84ebd646bb3dc3c8797e424fd9b887cf42130f2d67a9525a9cc1487a3f218d84851b43e0a77227193d4215fa10a775bafd3b0b05fa0c85308ee24a2edeb2109d65a37052fc4882ee0b1b1eacb9089cc8420c6d6a57a988289d12a43ad6fb1b10acb4f8abb2c1ae7a5fd4c65d2446d395ac8616ff)
(br 75
(k 7 10 0x123236ff3cc7d9052fde67b11e4843f521358fd484c68f0fd2751ebf579251e68dc2421cca23d7efd50c2c50890c14830909fa7b5f994424ca7aa84c21fafb07d63c2cff22690c6d8a20c42cf35f9953a9f)
(br 61
(br 145
(k 7 10 0xc743c42c9f43e0a9118e23cc748cb43ce0a11ef37a9053d482a7d23210c7464639953e50c2418e909953e3d4414f5909951e9d1766391e2bc9f176484c785a3e3604d4d9eb0544c0c327989eabf8886393a8da7c88a7a93a3de6b5)
(br 159
(k 6 9 0x12113a8d92d236b5236fd7dd1c8789d89a373b272495052864227ca17e87d8ee5fbf42bdf71b22682a7a5657f115ac5c2fe3e1375fbf62e273058d88d89d4fc14a10ca9e97e7aad642f3)
(k 7 11 0x11b039c853f1343c9c89d21ebb908774445793efb7e8a184c5c9c9132fc919691318e9bafdfa11ea1848c513a4123223719a7a1e8f90c2c3f53e46c89bf5217d890c9c7e84fcde431f46de61274793e222b55fd4c4fc6c4aa262d4fd5fcdc3ba7a222b55fb1e1631cb516b1b4249bc862f31)))
(k 7 12 0x11b79abc2d51e578cb49c2c3f51b4c62e1215fcfde60653d5763cd6b2112d48663052fea6246414bf79abc5f879c85eaa1348f52bc8f20a5fa4c3d5095aa1c5a890a0aaf236b547890a3d42484fd3cd7f31858194a139bec3291e3d5428b11396a42cb11146e163cd3620a7ac850965c8c3b88da16730fb42e0b274785ac8490c153624a9b1fa8b5f83d4c25fa2c7f50cc53e6d))))
(br 80
(br 132
(k 6 10 0x3690b13d90bfd2e5d095336a74d1662ee9ab710b246ff2ea9acb0cd2fe4646c9aa83232e8952fc3f9eacda6bcc14f5d9dcbf4a88f91ba797f0b07b5fc4e623cc8fa6e8dc2d2e2047525566fd)
(br 126
(k 6 9 0x1132428992a2268f2757e693345f87b6684b92298a544d4d321262bf7dca43167e44cf34b81d5664ba1d2249459ad59b19)
(br 102
(k 6 9 0x13e6d0927b948970ae7b8cc6c8791e948969ed6a43deb112524a4859ff199290b232ff5ab2c3d64247d212d692f3)
(k 7 10 0xcb3cd0f46c87c94266bf92c642265fadcf33485ba54316271948cb444e6221d96799313d44fcb3489eb7510f198d95d2331325a93afe22b50a39b4978c84f936730da464f626cd2bb12217536978d8948832929d349ecae8734eacd6e1a44887fc94d319658f52544dcff4b91e4eafc9187aa752e48c3d4da975fc65e721))))
(br 140
(k 7 11 0x13e8724a5d98b2113e2155e62c4c929eacd1562142ae267da3c9399acb4f8cd15e20b1155893d1cc54fc4c5789d314934fbecf73f053e428f3fe368889d10a9393f54d9aab2269099a9f6584fc145793f2179c8c4fc4d478fa3ce661e67d3153e3cc859ad5e9713f5b88bbf44fb2cb73b88d9573f88865a229f2bcaac7e161ec33aac8703bb353ab78784fd4c418cd2badc38b2dfeb3)
(br 132
(k 7 10 0x2d47f90a2d4c57e89e9eaab65847aade66b07fb2c8f4f92e1fa9f43cff59a1c10aa6966b707d4fb2e7a15e4fa143d96e4fad4ef1316a2a74106321d663dc3d0a26c4b89f3d9ddfa2ec558f7310ab30acd6e13f2310b1fd3e7b11b13e47c9e8296a5de695)
(br 148
(k 7 11 0x4b4415370f02ac9b3dc3e222acaf19a9f2a63ed0f908ab2d4fb9f9ec55a5e368f10f20c9399a43d76953d92d20a4ace44aa0a7ab3566b713e25a9f7f8ab25cb32aa9698a9f89b2c2d59a12a7b25df6fd)
(br 156
(br 89
(k 6 8 0x10524266a0a774f4f510e558bb3f466a0b113d84ebd56f0f10b27e7a414829052ccf44fd538dbd56e19a90bd596ff)
(k 7 12 0x7aa3ca98d261a6c47aac4784da55e6af27a47cff2a70b7a87aa3c4fbcc5593ecb9197c4151e1dd2a23d5620ac54f87aa7a6b5784fcaeab27e4158a9f2bde60cd4148f2567a15deaab26c3eabe1e7b11e08f31a548d91e6b578fd19acb4f93f23dfe3d40f5adc14fa3d52a9f0ab4aabde697))
(k 4 6 0x71314952cc828e2628514a9dc909fa9b)))))))))
(br 132
(br 80
(br 137
(br 138
(k 5 7 0x119149a686d2d447a567fb0adc49d2f8c84fcdd1f4bec2cb143a484793f499989f42cfead)
(br 145
(k 6 8 0x5aa8b0b0c27b2ec1ec8f5a98b1107712254c468a27c97a5c93a228f2ad8aad10e4b91f4f91e4dcfecb)
(br 152
(k 7 10 0x42d2f1771709f4bd0b4c9b4b0a36951327e84c9b430bf4cb3516e2927b2dd7e2927b2dcc324f0b479112648f32c39adcfe2dc23e8e8b9175265e7b5dad41e46d6590b46d2f4c87f24461a1697a2e79568a49b62242ca2d1c26e61aecbdfac5)
(k 7 11 0x124b72667a951fa4bd1b4c95b352222ed3265ad48891b4bd0b4c90b30c7e895a92c588a251e28e9f30d0b4d44f8c347845d0d5642d2ec556d6c3288dad443e529b92f8dcd4569965b95615b4b3dc5e7a07f8bad5358c817e7b1273d99661a16895acdc3aaae934d))))
(br 121
(br 152
(k 6 9 0xf51373692224d2f2f083a9a6e23cab62a2a790991fcc24891b7ea5452c4fa5e6ebf0feb28993f66a8a91b13e478ff5313e3c91b47cddeacd)
(k 7 11 0x8da7cbf0e666a3c46d2a9712a27d560c35d9bc8c2ae931526a12f4dc2bc9cf24dd7eb5a6827cbf1ee8f17e7faeb144d97e4fad6461234acad7b97f491eecb8ac643351e54e5e29e97c6d062369748d154a89f11b4f91e9595b90a5c49ea74d25e4ae821853324c7f4fc8e6ef5))
(br 127
(br 152
(k 7 10 0xa6d4c4bc849528a3694b2ed6a2d4958da6442c54ce74b5aa2a2d4955dadc1e68a24454d2e7962a2aad02f9e46d628b34a87f166a9c2c97a7a57057a9d2c2f8f297aed6a8ab2c9792146e6a54cbf48485aa62fd2c97aed6a14b4bedb2113797a4353628a99944b9dc26b0b30afd2afd)
(k 6 10 0x4b459cf51715a5b99612ec5255fb491fa2d69a598ad10b62bf52f2112e3142cd06b546d322cd155b91556859ad4c57e85ad2ccd16a5d8874d59ab3135a599b234559719))
(br 123
(k 7 13 0xb53149502eea67b919534a4478f594c8d3e0f59490323455860bb177379aa8b2312648a8a972cca2c565ead0ad4f98630d234d92f48d533d87b5585987badd4c91923a9cddeb111560c585cad2e0f69f10254e332f0b5256930b59bf4123538f8a5ab61eea695a5c8c90eb34565e2cd1511e25c8f97c6616cb)
(br 133
(br 101
(k 7 12 0x5851f2b0194f2974f8b546e9e8b93746e4e2ba4ad2e798fcf42628f9385ac64a2ac27ea3731a78c549c62a5e3f210629cc4a98a8f488872de8ca568f5a86d5bd5746d45454f25144a92b62a442e893314f26d4bcbc5a84c9fa951373fad6622d632cd)
(br 126
(k 6 8 0x25c25692b3090a5d8a18a792fc95a4c7c4de6a47c9ac6d2a47c8f23f3746d6a1538fd2d212372f2fd8b31)
(k 7 10 0x5145f8f33704f56a83a295143c7a9b45dad66e9927a16b319b86d49d154785d8b53ccdc254f2ab24e4c549979279ea428fa6adc23e622b4b4a7a8f45e6e21e4f9748c9199086d25d4d9ea3c335ea2cd6a99418f54c42d6628f2462d47f988bb59a652b1b0639097e524f24f56a484bf6286296abf09f66d4e624c4c5293159584dd0f3db3422b519bcadeb11)))
(k 6 10 0x2d73726ebb5ac643352fa9bd420e324bdeb1b088b0d1645cc34d89bd0d5630cb74de36314f503d4bf5356aaeb68919a8b84ac6cab5b8b71ecbb97acc56a3e12ba2ab48da55eb23))))))
(br 72
(br 152
(br 137
(k 6 10 0x16e85055c44fd82893aad6a156b742a24658615b81ed56b7428ab1ddfa9509509993a3d3ec52be15cbb97919416de1ecb7116c32ae862cc8f95e7b2ae2ead)
(br 127
(k 6 8 0xb52143f60a3f56a4150a890bb25cf282ab442885658859965d97d5ac50bb5a890bce5a2b4b73ce0a95)
(br 121
(k 7 11 0x2b417d5b351120bead35a144f91e9792f11ea7aacd623c3d91e225969f2bca5893d4e86ad3cbd423c5f97856a72af3cb142b431d5356c9cbe49d070508f2147b4f89b46d5e2ad162bc85a7c8baacbe2ad6e95)
(k 7 9 0x27a850cb478b757ad408fa9db5fb051324796e49c4fcbd96f50f29a8358f32f7a89797e0aad0cb8f83d9351e31c8f2f83d8c68f2221ed5ac757882a3d3ec50b513f67658ab5b8c71e5055691b47c55cb5fa95))))
(br 89
(k 7 11 0x4fc6e26850a0a150589adc5593e7fb2c898871ec63879390ab89a156e2171f07f2f27cff65a5421e8fa549ec4e822964aa7b1f27b1382ab441a2613eab3fd9644c9920ab73e8f744d0556c6443a2644c4ad1b44d0a955b820a55963dd132555b0d12a32d1ba78958f91b9787b2ac870614aadc12b233d90ebb8789912f3d956ad09797b2deef5)
(br 145
(br 86
(k 7 11 0x9b996932ac1be5e49d0b232f74795e8f893a3c49d1eaf898af2550d44e1e7b1ea3d46b1e423dea7fc84a9bde6e217214bd962167f99d2a47d1121b2f89a5c43c9521a95cbc3795713a08378c63db1425cbb378af3d956f53c889d849a939a9953a2bd60a25f3506f4b91e49b1485abe325f)
(k 7 9 0x9bbcc5ab2c2ed2a1ac5d21421682957984292e9f2d44da55970d2324285f25537799138884d63337233134c89544d96c52b63de6e0f79bc451e21e4fc6c7bcdd322bc9793f3713e5597c5783f9753e957992f0ab4fbcd96f5))
(br 75
(k 7 12 0x254ad1964be3646de70d141859e6f526a7ac644299679831cab4fbcc47c4d120c63da5485a3e89d048588597e3e42e27055684f91f0b07985c7c56c4d8a4bccb25f1b2560d72f8dbce1a4bc9a8ad32e570b09f9588dcf65ef37ad6c3d622658ad46dfe46465bd61609f8d8ad97c349b84fcf53793bd5e769)
(br 68
(k 7 12 0x1414a90a32d1716e65d4c2a6428bc4d6b3d0ea1966b3dd134293732d1320c89abd6b1915644c95569334bd17798a0cdc42a54938ef138dc347b8f712765c2c93bce822a4558f665bde22f520a0f79ba175319624d5b210cb4fcac4f91f13628f70be479392153ef315b0f061c6d1e30cab56c4e7a2ac143a9a165f55ab455a16cb09f8da42f37a8a0cbc4be1f1b04f91f419589f26e8f8dbce1b5b)
(k 6 8 0x113428a49aa271912145e261061a952823c8858cab456e5e47c3c92b274be1649de652c8689fa9c9c85aedeef5))))))
(br 84
(br 138
(k 6 7 0xf30ee8f31c44d1e1ef4979a045b899d2497a0de70d10b8896e1064bd1e812571179bd45262243513a091146485a27419989b5058ead)
(br 145
(k 6 9 0x1110f588a3c4448cc841ad2f3744d8a25e8dc3c88c2dea990899b8b52692b11f376289bd045ac861a24c40a6488a4266a3deaf3042d8ac74b817dea818c89727c8f31ca4a6ef310d49c3c47c4e82ad)
(k 7 9 0x11eb511b428b75ad042dcad3a96a16ab789c84428b75a8852d6263ddeb1111b1571388889b150d4451e222f511ba08f52d6430d7987ac4428b2b7992b858c311e9f89d055b5b1fe3d61631418d8a7ac2e2211985bd431e5e2c32185b153242cff1fe85c8418616c75691925e63a430d093d252b24288cdcf28cbd5e697)))
(br 152
(br 133
(k 7 11 0x23cf6bb11e9797e9717e7facc4b8f53ca7c2fc9f46e960ae8f27e4e1fc3da3d76b512f5a86392e30c155a1843d9e4478fe49d76b54ad441cc479ed8a195053d512254895a817e613289f28abf3c9ec414c218a7aafcf297568fd2fc5a857a2cbc97bfd668b106226af2d5122a6b51cc2bc9f5ac6d2acd079659060fd428411456a892b4e6116a9ad45aa5a957f824e517a9b51eb7)
(br 121
(k 6 8 0x2b4a988b6393422d8e9524e126c797b2c328cb51505568611e4cd4ac84458fe3c92e2556e0cb35254c54fcdc4bc289fc972a8970653dabc3da7cf22b6af22c8dadcda4dc3cc6d9af5)
(k 7 11 0xcb15e5f9ec32cf71715a479052b4aeb70b723e2211e894589b9841855a7323cf665a369f0f214582a24da0c51966e617e859aec9ba54669173991b93a256b2f26e32cb7908b541566116b52dc2d52a82acc196894595a25505598955bd4cd222c22d12b5153185fa3684595cbb54d6ab314b82895288f22a6895aade5e1128b16a4192b1b16636b2d3eff)))
(br 136
(k 7 10 0xb789a1459c14798f697a16b511325caa4ad1382ab43d889cbd0b4b84590a890654b61689a5d3ec513e978329ecb32eea6658a49ec4dd49adcbe1e13791a4e7b0979ba7de60cda6cdd3d27b2b0ad3c8895ad2616f5)
(br 144
(k 7 10 0x5b9e63d91b85ad41e692950953c96132825e932b82ab427d1642c25ebf25e65cb4c29f4b84fc4e46c52462935b97891937adcbccb7b85acbc9f2bc9793e970a4abe5e3353f2379bd42ec65a26895a865bcd0b5352e2274b1ea2256a7325e7f8cb46e169707fa5e655aaed662167fcbc5abcc3de5e27de68d9773744c3c8da5a88f66b2e4719)
(k 7 10 0xff0a31b59cf482ab444d3791b14226163d9052d5660bb5aacc8283999b2f5aa267a166650b0c8e1659c155a4dc89c2cad1762ee4644ad40bb97ad5063dcff65a26b38c923246f31664e5495ac2c48de648d1985d85ea81)))))))
(br 84
(br 136
(br 133
(br 82
(k 7 11 0x10f4392e5793e7d1ea4f9193d50228b2f49d2186a0c3cd2e438b72161a06b439c58ebf17e18e8dcf49ca8b0d4282bcd70d2ad6e890811b58a2fce2314638d6899ef190e27bbd4278be338ab38a2644cd6890e24850f21ec51699da24c635afefe1ea6b2fc35a255e8f)
(br 138
(k 5 8 0x5252b0ab15e8f3e92b66c940b531e6e8f18e1e51ebfa4a56f5)
(k 7 10 0x47d1312186a26911277bbd49b90689abc4b58a3148fd553d16b0d488bf48513a282d6732f3ddeb5b0568eb0da287d28aad92863c854518e99122585568f62863afccd46c47bddea970bf0d689a458a3e89327d13448f512ec54c84898e971ee97a4c484e663a7d5a24a44d8a7d0895a88762a4a89a449289393e27452929ca7a5f937585537bbd51f23)))
(br 121
(k 7 12 0x978fa2aad0899fa461e63e11e8fa256a52c341f62a2b46193e7d4b94b2523e5794a23caf9f93f6193347c4b9324788929523389e53ef52922961a2964a48dea3148ba6f1914b259694912e4798f253d62abf22a15c9192f411564ba7e4a0ab46cda4ba7deacd26e3155648c529c4a9a5b378c8972946296a4b89f52c7e1a244c725c25d564da7c3692252b0e4af7)
(br 123
(k 7 11 0x21a63a1c44a4c52912ab1253167619b49316468f0a50bb47bd5262327aa3d57530bb26c9fa3d0d08adac8aced234db1d0e2848ca1a9b136295f6893d49fa2aad49cbc4bc529136b4795b868479ea89296a6484c711e23d4b33039cdd1e63c8d3623c44b1c23e6f530ad4b91252cbdf622444a26226468f55a7c6287d0c72ae7a8913f43d56c51130dbf88131c22d21575ea8908b27e6e63c555ac3)
(br 125
(k 7 11 0x4fa5f2116f0f16e618494fc6c237474f98646c2b64a15b253d6b72197a5c23d6e24c2251eb7a0843a050d1268f12186835a251eb7978bf6188f48499c6d3ea502ed1f2f4382bd5a47cbd2608942c6c97a361b436c6e8e499cc485268f106a3b1d3e08931e5a21e368561cfc4996e133a3a2ebf4f98715)
(k 6 10 0x932ac66adc224bf3356e5705291548d1e9b112c74385746d6e26cc71e4509234db35272f17e4d926c3)))))
(br 144
(br 121
(br 134
(k 7 11 0x24c7aa3c27d064987d204919c51e22c9326c830e22b47a9c6fe8f28c540c3251e5193e83ac955a9708fcfeee56d451c4838a8712dc8f5a89327c276a993e724d20cad85ad667e919c5ea8908923c9a9289cbd433a250613e4789e91a2a25f4920e9b1910647ad44f9e4e2a5)
(br 122
(k 6 9 0x4bd1512e0a19fda64a47d374ec54e6e978a5cdd3bb4a9452cd7238c84ee32830ef5b0f22b4719d89f91d24998972b67697c962aff)
(k 7 11 0x2d4266fb7fc54526161fe95d262aad16a29a7d04dd4dfe2fc9f23df69195342e9a71528c711e5588f639c483083978b2a7238a0e76ff8ac647f8127195095aff2b623d4256d5b0b4b830cb51909b7fa1671528a12168f0faab0e23eb1c3895a7dd143ece211ebf26d425a4fb5693b8cbfe2b25)))
(br 91
(br 133
(k 6 8 0xf2ada267527a86ad456897bfc668fb618c93b49c38d3c41ab72f8692f53d470fa56d2e4b1521a8c91549447c34e21073d071144b535c3512a5)
(k 7 10 0x9ca373b11252d4c49ab72f0b586a3620c8d9f48912f8d9ea4bc9f868f528218e5e4fc36b671528f52b44e93b47c962afb23246c6b9291b7a8a5c648c9f4a114b97bd45d91649ab62a0da8317e86835a3c7d8bba9a0e3223ca9a0dea7125a1ae327d5283d6a66b2760d74b8684595c9f8fa274d10d232529eb4b3582d61b5b7dcbc7aa2641c6d12ff))
(br 86
(br 138
(k 6 9 0x10b0697f93761a16671ee145fe85a3c27c674592e498ff42d1f2509b2528b619594f849b0df62469f21e7db0deb43125ac94585919495fe3dc4dbfdeb2f)
(k 7 10 0xa29d44f88dd6df627cfb46dfe5242fd6e1689b1456e5e2b72f7da1e1f72f46dfef50a4a270ba28ff44e6a0bb1266b26e5eff1264f91347c2d8a17626e5e26c9f8dbfc4d976525270f7ac8c4bdf62369f8984fbd44fc944d92318b69464d67dcbc7a89f8989f92c6dfe07962a5e8dd6d13073adc961697))
(br 76
(k 7 13 0x12325cb502ba6dfe858359760ae91d4d36ff42cfb97841c2d2f3ea944b8f712e4797e4d84dc6cae46430a6e5eff42d4b25216035c665eff083b0a321f64a495198dc2d2e1367d89b2ba2966b0ce9b20e9b197fcbc1c5450ae4651f31bfcc797925466370b52b141273f97826c9352cbc24d368dc8e1e2949f0833495348d364b93f1b00ae9b5ad6d4a3ee7e1ac9b91cbdfef5)
(k 7 12 0x22a97a76f70a525e5e4fbec35ad243eb64bd2e8a8288a9a6cfb38a944ecee7dc54288d297b2bfc3e98e18d2e52c2c5d8388a586838cfdeb2f7d889cf451c51c6b38d954a44d8b1912e246b2c64e2f51690d297232a5b2c95fe18ea520c14a71a7c347fa9e52c96171b)))))
(br 121
(k 7 11 0xaf49c86c54ff10b9692d49c3aa4b694b8478c723d2224e8f409ad4a9192526a86a0e2b2f0ff5294224aa11f64e9fe14f7da3c83639c442e924bd3b42d06818aafc4884d4952e1ac1b447b169a81494a8aba3684cd1e6bbb9c54a2a29b918c718f250d24fa16204715a90b63d262af7)
(br 91
(k 7 9 0x918dbfc50a830f25a3361f0b2a697889a44b525a359258d9b5ff3f1f62261e19a8310b66a25220bb1aea6ff0962fccda9c2c1ae5afb38a94878258ef613ec46dfe7d94185ad485a5e56c3ce246c7fa4a8dbec478fb0b3d54315)
(br 86
(k 6 9 0xf511348d7444c7fa16f748a5c7f89f54447ccc9131def23045926c317f0b4be1e3ec2fd1e8da5f0b998712058f15)
(br 76
(k 7 9 0x52c2c41a267b86d14ac5a8cbc44dee27c52cbdf60af5327c4b88f20d4b2f7f8418c747a948dc8e1691066ad4f59788dbfc92a370b9187b9f7650577fd4c7b849937537f89fcb5f72f10e498c747c2d4a71)
(k 7 10 0xc327c9289f388af27d070b10621ce2ff048cfd3e2ac369229f7fc4c7b8fb9fa462847d8a185cccc78a891bdcfb1f6a993f48bfc528718ac2cd6156f73ec48bfc48c2d2e3352f0713694a4fbec4fe5e22aa1246ca08950923474f8791accda9bfc53e6e26a4f18c9f31efe0d6a520d259ec2e368f)))))))
(br 136
(br 76
(br 133
(br 99
(k 6 9 0x652fcf6c5224af0bf7eab41375fcc512b50f22b46291287978ad1c5259087f23dee2243f553318fd54cf73710b251195a9c57ea5)
(br 169
(k 7 10 0x11f15f2d23e48c41a961e790c5958c58f88f92c847a8f52d52d8cbdc2627b5a9fa18a85089339194c4f53d9e6b540895a62fd1237a84398a4eb547afc27ab550838ad63243e4a46c285264fc8c5f95e4f9edeacd)
(k 7 11 0x9752923210919e48f8c597bf48527a8f97e07abf27293a3c18cb3979cd1243c10c9e39cbd277aad693450a2a849c9391ce8a24e42d157e893d56a294c521452ab4bf7e8cd25e5f99b392265f99b2d2924e58afd95cdd1b)))
(br 79
(br 123
(k 6 10 0x32a5c7aa2442966798949cc8f31e469b0c24487354c39cbd2efb25aa2a42316261427f314e224a89ca438d4c15b4bcbe423d6a73732848b151e47d373ec42c958e7b)
(k 7 10 0x1452532d16697c6c225164bc8fcdcf62b5198dbf43f6621fb313088512d4865e4b4fda3984f618e7ea15120c590cdc9086399cbc2465a224c5285fb474bbec1fb2b1eb1b1259fc9c4f6367ec7e0a18e7b25d7e2d44bc941423d9ce7e286461cd2ef59085aa848dbd59af3))
(br 151
(br 61
(br 123
(k 6 11 0x26ec52b6f515b47c94ad87316a31a3e47490734b8f53ed5b1c4465eacb091336c32547cfc5d8574bb2bd0e8a5266eb31191faad4b9053149ea32a53d48c9eab5659193d5675309b5289b32d5ac7)
(k 7 9 0x46c2b4e6448abd266e2b3198dbf45aaaa3364a19a9327266a6e2bd598dd6deb0f16a2d41c56acd87866c5c23d0e38cfe5a0c550871569cc3353150ad43990a897e892d6c928937ab34584bf509ea56a5e42fb))
(k 7 11 0x12d46c5d8bb9b80d6972ee32878dbf41fb05568fd628b3296323364a2cc8b10e9b19a937ac3c578fd988b5448bb3354afb0bb14a8b1765845965cfc9baccc74393f31d26f724a7a87aabcfa5091b3f6621165798afd2147da8a575394fdea98ad5121c549257252925b632fd09b5abd4a28af22cbb7ec4c7e90a32cb55d865a859afb24a9f925639534fd26f7528528cafd24a7abdd6657))
(br 61
(br 169
(k 6 10 0x15a92c143c905176479e4bf9199af521e43c3e95a5a912af2fe2efb15a32dea19a5ac642868f5d966f591bdc1fa90c7d360fea11fa47e42ad4b87aa7f1b49d1e25a1ce4325579174dd7ef3)
(k 7 11 0x7e9217d8fb19b1915d2ee4266bd61e22696a3c7aca4c77bcec236f5878b30e2599cca4a2644c50ce2f527a3cc77bc8c23e429f8cb638fd4863e0977ac866e26e142978fc849bcfe36f305fc4dfa1fcaf2fde624caf2fc49cfdf717))
(k 6 9 0x1253d60aa521efb08fb2d4af7105449055285a90a8920a2be426697ea57dc5c2fccd7a8bf24266cdc669130f7dadc3d4a166857bd67e18afd214a289fc85057aad512f3)))))
(br 60
(br 121
(k 6 9 0x334f512e668f52d4cd93a3c9ea4a7a9317e91f295313d62a294f566aac15a5a52f251594bbd6427e89ea95252a6f566cdc5b83f4b8fe0ae3a8f7594783366e4653d27ef541d653f1b)
(br 143
(k 6 11 0x24266aac8aaa622aab46e427b09b9574989bf44f852ab58609761d6c5242bafd864bcec25e763d6b7533d9961dc9f55bdc49d1b5a99a16a52d25fa22497236b4a96430b)
(br 44
(k 6 10 0x56a7aa52a6f51963de4a3dc4fb2d4a27c7ba1e3de7e7b7ab344b8ca98889a245fa1c8324c970ca466369f52bf433466935f619a5fbee621ccab15a95a3e4a0f6f7186fb4adeb15)
(br 33
(k 7 12 0x5b452c4c2fd2f98a330b129aa8b58cbdc8d96aa290b8aa323f48dad54545662fb13e42d1e3d88724cab216619533da3ce242d06f525689887d4d1b859ee1fb2946c4391b5b8cd4c51eb52528b8979093f45e622047310b30c7b5aa3c39afe93450a59489fd14cd4788f2fe63157d830d1e7121687a0deb77)
(k 6 8 0x4bdfb317dd14908f732d9a525197ea942debaa28cb17e7b2de922ed5d42cfd9885fc2cf7aaad424cc347887b3443d764bc84f6f5)))))
(br 68
(k 7 11 0xc51e6f51550fb494c4c31512e98a42294921132fd8b3107bcdd133fa94c2fd1f67a87b30cb78985983093d367b30dee0f590893152d2909cc3990f2632f30e5243e36614388fa6289a6e2044be8a989ce927b28a3dd0b3ce6e89a3c42cfb3d8e6b75fad47ea42485ea3d50b0e64bbed0e42c23c5bad4c53992efd8988f2accb12f212b625b279b8ab65d4dee91)
(br 140
(k 7 10 0x2171314a62bdc2458a12e5dc4ca9976aebdd4afd11e0af2f2fd1339a4e2dc7b11e40bdd76b51ee2465867ef7a3847a7ef74b87b19424a7e924f66d0fe23c47a1e8faad2271528b310e1ed1e495a8971b48d9ee8791b9f9edeacd)
(k 7 12 0x1b41ee6da294afd25e4f848d6936902f743cf63dc8a1e69f8a94acd17e66a3e989ea2948a98427e426d19625d3e3d4e6910bf17f152ec92b57d86590230b344ba443d6a23088f32c929ea496d23d4c27b6685144fd9b3d3da94a9bd522590ab4bc9f47843cbd9647c9296a3354a8ad84296425a99b3d0975299abf137a9a7ef53d925ef29)))))
(br 126
(br 102
(k 7 11 0x3fc7fc5c7fcbc1ecb3389975315651d1b4f87dd1d1b3d89f1f72f2a6ff4b8949b4a9995672508f899f644d1f5588d95c8f2ae760d65e27c1acbdff150f79495343d133ed1e27e3615c7b5589f8bba4cbc9f0fe3c90665a9246ccba688dd864b537fa943dd1b3ec46df67b9793e545298b92f27c9d8b38d95dfeb5)
(br 82
(k 7 12 0x972362dc7ba5a867f1766d2d44bc1fd3e2bd2dfe454977da1c1fc920fe87cec3f93f4713f172591b7dc4c23c7f5a8ff4bafc32cab9f8c351c36cbed225f297d933176710b6a2c7ba592e5dcdc5588b7fb2ea6f712ea59265585fbcc2ba3655c4c960bf0ae9fa5ca44fc6df679)
(br 152
(k 7 12 0x3fc79cbc7fa5f132425fa5e484bf7d9217f93b0fe5bcc34793e5fd1c9dbfd2f89c544fa425f82b976839785be7f3b17f474be260bf4b0af3f17e2fd660cb41d2cbb2fd4dfeb525e5f8a597737242cb7f87f92e26c5)
(k 7 12 0x7dcbd21087133983fe423dad4c5a5976314b524a1ed6a629cc17eb5b6d2e7e2267f9d49d8f3978f744cff9fc952e2d279cbc619e697bdc1868f27e8e9da5f132529da5e90bfe2a690f752ccb44e7e0e74b2ec97928870aeb71f67b0fb39cfc3dea6b35a8cb21d131fe32ce644cff4bcfd8a91))))
(br 102
(k 7 11 0xa3a46f703dcf72fb0893a9bec4568e4bbfc2edff1b10f485fe42c3dbec5dbfd6a6047d9ff217a8859eca51f685890a95ff472161265da17217fa5e4a3ec4f976ff13f0b8da64979514b43fc549aa4a8aa744faac8f93f1b8591546c58454cf6b50f72512d484f6b0a373597a3df62a73f07f59cb45aa6a92c8497c54a9a7e1c4599fe5a2d5354964223c7f0da9f8ad1c4f85747c6dfecb)
(br 138
(br 60
(k 6 9 0x1f60fafba6adc7b9f6a6b2c2de972510b3fcfe878ff908ffa488dc2e66ad1ea55a3614792cec15a579dd25fef3)
(br 90
(k 5 8 0x4bd130ff97a3642cff3d69a113a3beec2b716e7b88f4be164fdfecb0ff9081ad85ee5257ef3)
(k 7 11 0x7fa17131ee485fe4f84bbdcff9787ba42692925952e172510b3fe425f87f9fe26b725e46df624b217f92f11f0b2acff7bb2c7f89da8ea5bfe423fd7e29265d847f9563fd2f257bbcc6596e495fe24af7798f32aacb2267b895bdeb23dd0b3fcf390c94d242cff2dccb2425fbce622dc38bcc978b79f88f1fef390c95ea9d)))
(br 90
(k 7 12 0x26c8f21cbf03d9c4837d8b34c6160e29b20c737f95c85852966577faec13e599ccbb8585db0c2ba7df652cbb7f89f0fe5dbfe271b2429793125a90d341dc6e1623ca5a4e5dd344a64e23d773114a89c6df62434b06d39c6c4c51e1e506bb7fadc0969ee939ee5e8f11eb77d8908b38d9cc47aee1610eb30af2d21721131242a52b87f5bd2c9682ba66427baedfecb1ee46c859fe91c84e646e4ef3)
(br 144
(br 78
(k 6 9 0x4dc5bc4c3fd0b3ecd2cb32cd4349f6878f73fe7e598694bc947f8c325e4a4dd255b92f2fc1c6964bbfde6f5)
(br 54
(k 7 13 0x9ba949bbd412f48eba5dbd4e29b85d932ff89c6c1fcbb528bb9a91b3ecff7aadc25e6a49c2693297528a592e25ecaff7abcc7f9ee236fb12e5dc2c49976ff528fb2c30b176ff62b2c79a167f85dbfe8e2174b2162cd3f7faee363cc47c2c7da161fc934c89379bfd2f25)
(k 7 11 0x25d32f512f3cc98a471bb288d9fea5a694d928f40f39ba369925e8d91b1eab54a2b485b2c85c6d8a46cf37ad7432dee798f70bb978bba9bec316c30b1277dbcd1e494f35589298b0b176fb8d87a98a52d2c6596ebb12d9295a79a5dfe91)))
(k 6 9 0x1550bf38bd425df6859fe8787b12e8744e37250b73ceaa2dccb3dcf3ac9139892f2fd1327ef75664a1d52519632e1624a62b2df68719627f255bc4c9f9e64fc5298b5365bdd232d)))))))))))
(br 102
(br 124
(br 91
(br 122
(k 7 11 0xa5a444cc84a59531504ca465e7fa4293a2249d2128e88aa62afb0995d83ba4c910933ba655613c7718c54d2f38a22a924411f5390a22997d92144408fa9a66226b95c3c3fd521fe3f4889112f269fea92750e444710b387a455610f8ca45311569bc45330b)
(br 128
(k 6 10 0x85cb442d1390a66cb10b93a1f114899442c2cd570f1572748a147f82be42fb8ba262ad214b6160f689242968a79132da6a737309d449ae1e95)
(br 140
(k 6 10 0x9f2ac7d9e2a7968f13f59665153151124dcf13fcab4887dbc47d4ca140fb96d3ce20f18ba14af4480bb42d5396bfd22712527da168b92122efd7fa2596a5)
(br 152
(k 7 11 0x272f10b2bc50a15699578ab0f24c84cd1ceef165c4c0eeaf55c2c2bd3a24caf0a7a2a15e21e29528a28a51ab8a2ad71706731d5de2850a28babc3991e1328516528a55e2cb8992d1cc12b1757a761689)
(k 7 10 0x429970b09114b21879218bbec484f157852c844cbc5971308915f5122761308cb196ff0a257a5aa919624cee7f94396a664244c87a172d0ff8b87fbf626cb4885595e1e44bca28925251e429965c4de222e89a647da267112f2972989bc69295)))))
(br 101
(br 85
(k 6 10 0x4f5333f52b13090c2c37a167b87735c4d2a13f9e93f45e67131314adfb0b13d4ae26f762a0422e6b4a898a55193d6164dd1345cff13f89a568cbdc8cc858a990308eb0b4f8f5465fe91)
(k 7 10 0x47a1642dee90a647da2685a2e44c44c37c2d1762a0462838c844b55538a4632ff52aec788998ff3fc4d0b147174084a8faf126f0b0f5466ea78bfd2246494a24859ee81121448fd484ba906918cbfd4ab303ba5502129a388997a55e245e16314858818ba254a46413d78a7d2a3c5213ec4c2069a9b91990c5c90895224f540c2d32af))
(br 126
(k 7 13 0xb32bc87a7610e499021768155c3e924ec2ccbb7f9027887755d244f93d55abe269509f15eab8991115640912af85cc43c4ff21532244789fe24d7e43c85599c43fd6657a254b1922610f9588589aac194f18888f57a950224c1e29f89abd1242c2050b1322685cc47fa6e44e6290c640de87aaca213e7ba1eab8cc4532c5)
(br 136
(k 7 10 0x5f966f12ac6552c6408559c3d56515530101e502bf2ed3207b59a4429d7699558ab2a443d569985811f2f57a65f6f507d9373b45d5e13e47bdc3b95f47c3d563dcf12ac78c5c55a1e7ba3d4a0e249c3c5588ca4c8caae1e21c9f2adee8f548a921e8ca9c81099c65ee4661e8f13e10946cad19898a2a6713267197b88d11b2b27a4de9b1987aad32c5)
(br 81
(k 7 12 0x1133fcf51124f81f4714c94b1934829632712627da55263fd0f2a44652187a65eabf0fb4a8fb7a8789f4954c8204f13dc4cfb44abc8991e2433b3d444a42fb7f88ba4caf78b1424cab4a8559c58a0e2488bf40a4c488e240aadea4ecab808870818788197a4c4e8c578c5df612695404242995fbd5ff39)
(k 6 9 0x11990a4cf50f742e62464f590a9c296326289512a6d499217aafc126ff529494c52a1fe9362aec909e214598c2c43d1740bec3c4f71344898a4278bec4c4e70b4a890a32fb42deaaf))))))
(br 84
(br 91
(br 128
(k 7 11 0x7a95f1b2369f15f0b23685c5c24cae3fcf3458f33585713f1f11af50ea43d1aaf8dcfc23685cb4a0c7c8da1f1123e85a1e8dd54ea13b0f25aff09d234ee2748d5fc7e4a11242d7f2d47d2a23655cec47e7623636ff42deab3)
(br 122
(k 7 10 0x167530892ce372f16687a2a2cc2b8d73f8dbfcfb055a45670b0e30921e4ec9296a44c6c52cd62d5198dbfe7e2771b2372f15b15e36ff598a5a7697bfe2b210d64ade61c48d4663608f38ad48d8a846cab4893f46c3d6711)
(k 7 11 0x11efb29a2cc8996bfc7f9570911f1dc937f857a96164e51b24cfb1fe8dc2d12242510ee4aace1288cf4283157d8b315e20ce2a58591f24d3d10b4a8e22cc6b34afc17c48accfa4fd2a777f9152cc2950b558e67188c942ac9a8694464b0b12292bfd6611f59d05218a80d6ff92acc0d72d47dfe20e16a51f6485fe48617153891b0d622a5a9de36ff3ec244ff15f1b3a96a52c2d1319)))
(br 121
(k 7 12 0x14a8abec858a55fc948abd45f82ad47236291b1434d48c23c9f5acac16a9991c85eb0917e5a8ab08f23556a122a4b94abf9288f2bcbf27c4fcac5593e27e571525c5f91b57cfdea1573f4ac95895aac8da7e7e6d01c51f2b96a958b1117e4d8b590815e8f298c53baae7e1ea9f4492f01)
(br 76
(k 7 10 0x1231ea859fe2956a7107d9fe85a5c7fa16a562a44628817a8c54bc2448d6a1fe85a94b58c83894aff2be4a42c7fa169711b859dc4bdfe1fe974be169362849cbc1368d946470f11b9192f27d2eff7ac8411e55a16b58c826ca7289ee85c8c977a88121687055bdcfb8e8f74f8b0a372185a5c409ee85a958b11)
(br 81
(k 7 11 0x8dc5c62c442132b479f69318a46e029f13f316023d49503ea3c959ea879194ac587aac9c8b5285399e889a3f1b628931571b4e5ea47c9327cab928ab3161214d62c6c4491b388c5a5a762249d8c6718fa9492a4c4958aab8c897236498f555c8c9c98b3f2ce02ff)
(k 7 11 0x7b9fe9f2947b9feab052afcab7fc84485fe48e1f010ff404f5109465014a48ca034d7fb153e4244b8a12be7f010f51ea50cf4771433f1ea8ccd58aff55c6c8c98a24652b152614af74f848d8b09080a56c511af59188d8a94b0f08662bdd5711)))))
(br 89
(br 80
(br 85
(k 6 10 0xff42c9d10fa9a9c53c243de7e454a58789fa3ef714f0f23e3de7e87c648fa1f0942c443d925454a52163223e7f93e53a1612fd1fe1ec7b89aa35fe73948858489f122871fe4fa1632cb)
(k 7 10 0x42c4a65e4a62efd08785c6c3d8878d842a1d96ff07b07b46e32ff7ebc44bc8cc5dfa0f18c923949edee85c44808ff8ca122130b14e84a2f1b0fe21c526d7297ba167b889172248d90b4ad028bc247fa2f19117899194a5ee859edfa25e1fe528bc24808a6a2e818491b8cc2c225e2226324050911319429472328712189a47293fbfd969f))
(br 120
(k 7 12 0x464890fd95a362374714944657175187f244893d89120a8965a7c4a91948aac32c9f8c894a7682d24af8cba6a7682cfc3d89d9a49fa69fb1744adc8c94a47d96f72367e93d658a332e0213f8da2e4f65325146414852556e21597010ca55865214cb4f8a99c54b19488528a542c6c4654afd23225a858995b8f9130971f465059d852c65018dadc4a913465014fb2d12ff)
(k 7 12 0x45c8b96c858d9fa242ff20b176588529290c14859218da1ef50a69453a42c7b2726b13b1b7fa556e4641ee1f1108cc461e4663efd23e4fc4667e877fb2c4667e27e7b889fa465293fc485fe8bc6d461555043ac6636ff23317485969f232277190ae99c6dfe08a4ac6c8caae1e47c44a144650a82964958b842cef0512996a541a61ef590add2301)))
(br 79
(br 120
(br 91
(k 6 8 0x7fa2e9107b48c0429636295fe89a5423e65c063632c90a031b7987b2031b32e2614942c4c536267b46e2e89)
(k 7 11 0x28489a2e8532c3f50a8899610a7b2b280a2e6d50aac225964c81fd42449ee2e415090fe4498a4ac5c88a2f25236286223148982c7c5091b448509ec3d936898bc05e6af02334d519fb4b7f897cac4485b52a3c45a644ac8ba3efd44a8c8b9ee26092c865e8b9ec40512404da45d4a9b14a4960a4c61288cade6bf))
(br 128
(k 7 11 0x252cb2dc3dad42d63642dfa2167fb15962fcb579a847e9e62524e93f8dbcd5e3ccff41445d6ccb1fe79a0b1b0ea82c2d6e891963d96a32c4a9ed6e46c5f8206630917e5d36bcc36846cc68557b2c4651627ef33f5115a8858fef3578fd5f9ed42216fd07b4e89b14e36f328a4287b4eb2c79afc1974d7f8cb2bcca42d1b0f6cb4eadd1317)
(br 80
(br 136
(k 7 9 0x2fc6296b091964c9570b2924244bccc29485a4bf57e1b481103370da40d256af313255891b161218a5aa66164949fbd4bf27a56d377aad5e7211373d83dcdd4a4accb18aab1ee121b432e629e9294864aaf292b507b9487b9bafde717)
(br 132
(k 7 10 0x1eabf12ec52d455917242995788ba14995ac6c8583d95713226bf2d69a17e55c4c8fc2e62fd099c5e622924ac5c55a528da42f55789acdcf522a9892f2b5f88acad6af315642d1312962c84214c626f0b3dc5d5ecb)
(k 7 12 0x90c2c5aa42ff04552394afcab7b8ab858ab7fc942bcab16a9904d6296b21858369134293290ad5ff1b0af8d87b559fecb16a5f91b319329792155847afd2f54cab7b8bf2adfe18a6d48462cfc7fa962efd)))
(k 7 11 0xbf24a46e0b190adcfc4bc7cb590bd44090b9081de42ab4bb143d5020ee9712ef58885abd4629ea7b11b20acb5b90557a248c9ea0faab62a5e4208f82adcaf0399566d5797e5aa542fde6f526a268aa2e8ab30b166309))))
(br 139
(br 64
(br 128
(k 5 6 0x32c4454618aa179afc26de644abc468a126cda16af332cbe314889113baec4d8c550abcf6ab)
(k 7 11 0xbf1969b2ae0a5ab1427ec52d45da564da969218a2d4cb52d24528b53da65f613698a7aaf2fcc579a842fcf62d5120af65ad442d5e42c7b5aa56624dc9bafc1fe62bb1769517e6587b3f97632d12b5222658f35fa4c2bd76ab50c244a94a2142bdfa2fe22a51e62edfa95a48a10954c889255461f69579abc4a9461424abede6bf9883ede67eabc137492bdfa2bde6a511a3daad8af1))
(br 74
(br 120
(k 7 10 0x27e1f68957bcc57bf448d467e88d2bde6284bb3daac1393f8449fd5efb7993949453d393c8d244d25faa51361f6895789fc943d890a4cbb1fdf7315fa6492823512fd29e7fc942347b44c067e224b29124bd3309112224bf4cbee62b7)
(k 6 8 0xa4c8490c8c2bcbf9b885abe3624ccb47c85abd57310fd3cd7e23723237314c9230f357cc556a123e5b879afc0eeaf7987b5ce36ab508af2522be367f8694eadd1301))
(k 7 10 0x7b1a53ab715611faea42895ba442ecab2dd220694eadd120d2c50695ba254af10bf2d6329f8bf2d6622ad8a0cb5acc44bd315bbc5129917e25278956fd16b119f8f1528bb1e2bf17f3f2ac79996a5a38b51093c532bb1098891f79aac4cafe62a1)))
(br 144
(br 74
(k 7 11 0x1295351b1fecb3f457bcc48d463d9e61b47b659faab216799315587fa247b9684c4f55d8f33fd7e7b17e3cdea4bcf395c8d4242c7a9ec46e173126211e3fb2e5625ef37ac8d6a991760d2f35f8af44894bd43d8e2929e623f0b7ea85561ec8d9fe4e8ff3d8ff85a256f0108957844abcab2de0226480addf611d4c8a3a76691ed12b7898a52644954abf24a4a5399e8ee4caac4c94a264899faddfef1)
(k 7 12 0x1eb01465561ed6e3154a9107d8a589a0af12165187fa8d6a3d53b015ba2442cff5d87b28d7e25efb42cff3cd4a444fd42cf33fd56a1105449427a888a3ea13d56a2fcf32dc16aa10f6c53d62224a65bc6332f7d862a841a512b789855b145d956a11424eafe1612e8296b1913d5b96a8917e32d4a25e65c656aa10bb4bbd5fe99))
(k 6 10 0x10b98bf485b2d1b1154dd295fbcc3f4cb8fa1eab2dc5b956798ab858b717ef32bf2f42e622fc43ad487a16ab91a643ce1232e26f1)))))))
(br 98
(br 124
(br 126
(br 137
(br 85
(k 7 10 0xcb15e2569fa5c9ea559642a0445c5d8e64bd7cde19429a224f42a6445843bfc8ba7e964f51711f2b8488493f98cf445d3e47cacae93b3fe631942a8413f4b22f095086f212a5a8c09f779fa5d965789bc648887da0cac27c4f15e8628cc50a89)
(k 7 12 0x9ea564f52b479e27f89723c45bc57ea1078abd123c4a18f18ba14af0613d93723cf145afd429f043a5c7b996bb408af32c610bf50a5d4b9b8cb29614b309ed2e5da85fe2eca3224959165d9864f9131105dcbd174ec862fc672767ba5a844ecdeaf78a941ccbb216222ecbf50885a141ec8590b47a2d42bf9b850aedfe99))
(br 133
(k 7 11 0x2845568a990ab2bccb3c9533fc09e7b19dff4b50c8418649a3c47afd4213da2a8499538509968112e8f5288f132509969f09921484a867a26485285ef0f55cac49a6212b978f3450f748461b090a8f09924d76ff121186c242a96ab14547afd4325)
(k 7 11 0xa14f9572b04fd7d562665f1114e5292f4f986285534ad57191762ed4a214bb498a161852a6f33558852ee7608142a9c43aec2ee2250a94518e62054e285769314a1cc852ed42c3139519112228917642a0430e12a19e88110285212a14edeeab95c3c5083ba64998559e45598696a18e85fa85179284c49bd2d3b65aac4dd3b55a6449813e965da0596a51569d9494dccba5a8632ff)))
(br 101
(br 120
(k 6 9 0x53cbcff1114665e7f87f2141ec852327f50912af89a7ca58892c898a46a70b635a7733429194ac9fc4dee4649f9257bc4dfeab)
(br 132
(k 6 8 0x9092b7b94b215fe45c4de828512f1189aac7f84295f133fd3e1e4889b4988af27e268555a844dcc7858c78b90a42d173fd7625721256f70974fc4c1e4aa42bfd5699)
(k 7 11 0x55c2c32a3214d8caad1242d1708298bfc89a168b9fe9f1f689a167f8ff8ba94a58e6ab5090b45c4dbfca7042d17a99bc4be16c753a6448e26859292ea9ca062e25e57c2d8e2332f495fea506f8989293d4ae735f13937d3e1604f4cd7413e9b4b7faacf321)))
(br 136
(br 84
(br 81
(k 5 7 0xf713e49a3c43e767db1c4f89f10f2f7d89f7b8bf24c9f8bbc48492544dee284714ad194061eab)
(k 7 11 0x55c3c8c936448fb42d173593f2f12f4fdf65149b94f3d87a1c438af559452ad091455462e43899c652b4f4a6f14fc4c998da8790f558f103f99aac85b1d3ef724287a8a4bc9b14519409210d713232f7559193dc8cc2c90bed8e99095c8c4d98f3b439234852f498919ad215583798ebf17e9e9014f68b0f4245a64b21858a2a6418d16426169f2ae264ec8723299136266169f1251599bc647e87aadee8f))
(br 120
(k 7 11 0x2ac379563da944f8a35289f578a32bc49e8a5189f23e668555a2418c876195628e3f9ed3e27cab13345946c31e89f13ec32acda514a4a7b0930c5164e9fa66ab42a8490a8a45c45e8a4fcbd5e2fc50e2f2108157cbd4a10f2f07f89abd0a4bca151bec438c62fd422fd3e21d3b226a324648cea438bf9d9ed4a24b3348c5088f44c4d56f7)
(k 7 10 0x40a654e1028d558ab51c3c18e9953846cc556f70f5449253d5454dc52a5c47aec7a976ab50c846390b44d5e11f371434ad470f3dc5795f4dd4142c4d5610a7310e8f22651927368f71174de7b1342aad4223cc729c47aec0bb429466b879ee23c4292e9f89aad3309)))
(br 81
(br 120
(k 6 11 0x4ac4fa56978bf4952f9dc3427e8e27c57a965e0a690e69498af52cbe1afb09dc9632ff13e1a52615ea514957a26722fc49abca92864b1715e2a50a52caf2842a5864c47d55a164b13)
(k 7 12 0x10155c3c5784998e55c3e720c7879fe933d5323fcab1fe618f7559b5432115e3fd42284f54c8ab1563d455cace30f9cc244290f3fdea508435eb5b4ec8691f2b3fc86bed262262ac934edff219284ee1af710e2767d9557a9172132f4865671405262770d618214e32b40438a02f555c3e72a9))
(br 76
(k 7 11 0x45c538f7558a763c2d0f12e1564798f0b0635dbfd262acff50831bfc38b1c7da9c7f8a2bed4ef510f42e8a1fe2bafe9643cff4da865f210853d54e42c11e8b254f2bf21ebb50c2442e0208f8581ae33577fa4e42121859f61024ac3e5614b218ca4c2570f44d19a887da6d2b466433b053c661e28aff04dbfebb1990bd65ea9)
(k 6 11 0x3c8bf7fc4c27cab514a51564f94b5f5a4da42c2c285fe12f5f90aa189bc414b217f89f2ae2627aab3dc55d1450822d3d5e4f85d1b5451552652c8616a9))))))
(br 84
(br 82
(br 136
(br 81
(k 7 9 0x11b2ac43956c70c32432f45e1a27d8efb11f4fd5607f414661a10f2563bdc23e4e4fd1f8d88f22486a0ed223d2520e324ac4ad1f2596bcc8f8bf4bdf64850d7b9254351f23e4fcade64bcbf1f68da7e2ef1)
(k 7 12 0x1198698ef708321de2bf2423cd3f2172f136499570f3590f1f6232bb87cbc87c2c8795c85936c7438ab31dee2aa4cd0f8ca0443936c75fa643789ccbcbf4861e17e87cb421e370d09ca570f43843c3d2d5fb1c43e7a44a5621a92da57f2185863c6d474fc96a7ebf7982fc9b929eb2111655cfc3c5191567988755e17692a8f126f1936c35ee8f))
(br 120
(k 7 10 0xff097c651b45df647c97a9b1911f24e4226d238bc95fe24d1f86a8c1361244f97e717dcb45f9f7258b88f29292a8c1ac9241a4afb8c89527697a0ca49c41072f4995f4d11f276f72764da7e47e8b2f1fc961af3)
(k 7 11 0x3fcf71fe4e443b1e1689c6c3d50220c499ad22991257f8ff7a94d49539a08ff1ff1320d22a308f868f74086b0d68f11f2508751a0d22f3038a4dfe24caf858ff1258cabc559197fbd6363fc2fd2e55c2c1363ed238ccbdfe31c63cbc8f85a4c2a69b24c55c6e1e1064b92648d372f7fbd53245c30c9f92bfc5589b2365b7fc7c0ee5e3ec7dc95fe931f618f2f106389331b8788ca6447ce31b7fbd54721)))
(br 145
(br 76
(k 7 9 0x23a7aa36ff42c3d52f46ec24bd1ba8c248993d2fdea2fde62ac4db1dee2fc96cae171123642d2644cf72270b88847c452f3fc15e224ac268f29b978a78dc3deb2104795709157117b890cbc2b7217ac6dfe4250112d95c444bd2688c861697)
(br 85
(k 7 11 0x10f13e27d13133dc7fa024967a4052b1b08ca57137893d085abe1a2853b4b6027ac863643c7aa1721213131494f5ea465134767ef788a3c80838c85017a87aa030f9c8a28faf1929091131f0fa1dc894f91ef72127a8f58e9870f88a8c4fc84d051d1429fa593f47c4467e8f9ff414743b91e44a7d4614309445eef3)
(br 97
(k 6 9 0x27c87a1c5f9ee89a762373f43c443dcde3fd364a53e1fe87cbc879ff2149ab4878878d84990f0f8689f3dde20809e294c94ee9b24a7ac6dfea3)
(br 79
(k 7 10 0xa144612425ef2b088bdd1e56a6c7b8ea438f73190d899011213dcc618e5b43c451e0eb0907d224c6508eb2156c2c80a32509259683895b217a91944447c844461a638a129e5b47a1e171b1093c4b62332f10dada8e36424bf21288bdd36f3)
(k 6 9 0x12b31e172f21e0d6f54050b88a3c78a2242c95a130f978ff21a8cc2e42ad1014861a63a7622290a5f09958a1cedfea310d78a1213f95a3cff51835bfe9625745257190c68698e95c265ef3)))))
(br 75
(br 76
(k 7 10 0x27d0909f27e14d134faae22f7121243119791b3d48d93f4865e3dc7bc86a651d8f114fbec484ee8e848cb5091ea9d88ca4df721978909dc2b66325b1d27e42f58dbfc21d1b25af748a1246e0217f2d31e222565fcb43fcc72ac8cc6e3e4d039cb54d5a64a3fc3cc7e367729e1e63e7f8ff97a4e430b)
(br 86
(k 6 11 0x4fd19435e32f21212228c36430b035a2428c76751f685c9642ff085a27092172146c7da373f388859f43fd0b90a2271a688d9f67194957111486163c494c85f72f1f6a3226908f551c6cea9f)
(k 7 11 0xff44c53569908a7c855f0b1fe40453d5f2185c6c4fcb4a7f1d7b857c8617110f19788c9acfb495fe3c5130773d5ff1b1fe7a92f49a22fb4f827e52fb13b47c84a432f46ceb0d12b8991b444889272f7dbc47d89b928f527f291427a9218fd3636ff61892889a7d3f2a69dc7e22f7090cccee1dcf58dbfd56a3)))
(br 68
(br 97
(k 7 14 0xab2269f07bc343d61a8d9570f44c44e36ff909138490d46d1378a8c18d3e0ff3b9ea49c8494c24e2434ff1219dc3c90c2d1b2f92925ef124278a8c429429f89ab43790e2ae3e4f9133ed2b5f8fb17e4fc4d4613e5fc2c8fbdd0fa689327c55a14a4a26a39fc4420e32868f727cbf88895a1b090f74f97f11ad83bc3428cf74f8fb5fc467ef3)
(br 79
(k 7 11 0x10d3fc78a72fb1e31303d642717d88c942adc8616425211167dbc626ad1424386323e423ed4647c505e2852bc849094295aa189c6c46420ca09c6ef0d78838cac439471b84bcc20d465f9373d6162adee42e260c64d956f714697bec9791f0b1f685c6c5f9eef3ad831956f7117428832366363bec2d9463ed7e7bbce7f11)
(k 7 10 0x504849e32f3ec359f6ff0f18b8fb1f6ff51ab47a92f28df62d28f85c44968a3888574bde244612f307ac8484d061e3c52150490a130f27e44d1e42bfc4252147c2e3621313038bd5467bd4c909094fe267bd04898714dd1356d1f0b889094448f12b8488f1ef5b087accfe227121a84a55e6ab)))
(k 7 11 0x27c7f9eeab1134f87da269f2ade280878a028c9eaff1fe4ee02ab47c6c978914f956434a48fb92bfc7da369f09f21e36c32ae422ac2d4a6a53198da7e02a325e519f6063438c751bed3e28c899ee8f27d5611b43bec4fc4cf721a8d956a361c448b88f8ee9f24e1a2ac2d52d5197e9f808f50e32b25a4b65646deaa315955bde22f3)))))
(br 120
(br 79
(br 68
(br 95
(k 7 11 0x10b2f04352147a2c7b898851edf71122e45df60f647a2c8589bf4a592b7b88514d8bbf490a1a95c46264bd0d44c24e9b17445f6a30ad9ec414e32b22e88bed4623f0d1069bc649fc5c8fa6e95c450af3)
(k 7 12 0x2bc7f9ee414ab20af38f9f65f15f1320a7f9f652484aac55c8626cb1464bd1326a4aa0af35790944495a3f052323f4cb8fbfc79a22f71417ea231355cb422256cbccb24e7fa8df641442a5486a56a379a4c3cd164294947d1114d88c4d462aaa4a9aa3c4c89a141ee26fd0fd2152af3106535f60f655d3626a35784ddf7214144c51f2f94b4ae92a32422165e27e51d25555154d88c4d5b17))
(br 80
(k 7 12 0x48e268b91788d14899318ba2205f9edfb171ee5fc46926922229490c45f6485fe0f652bf4458fead0fd458fe36922f38b895b2c24ab627290af1fc85236659b67e32d2e17e7b1ee3f57e6d34832e46a748879996ff22690bf6620811fe26ad17ef30bf56c5c4795b2152c6412a2e90b237991132cf325e5625e5fbcc89c8e2f09)
(k 7 10 0x1b48899642aac898f6658951ede6af065c4d5e4287fa368991b8b926624c4853dab48d9fa7985f9a445e267b97f19888ad57a9420a949e71138852bcc46e228f24a232fb2fa144a9f6069a69b52389b2d4e121899eccb262528773da8d5e91)))
(br 99
(br 82
(k 7 11 0x47c1a6770d23244c44112bf0ae578d23dbf41ed5ead0912255ea38bbec126799291f465fa56bfc9286995892bf412b2d12a44ca52557bee2e102af047afe92539a6320bf17f2f9c9e4892461ee5eaf08b24489a692b45c22d3baecbe7269869190bf8ca04959467b97e691ee3ecbbcac7b5fa2622f3)
(k 7 10 0x13b7fa2448d1e4351921282c8e5ea70813d912af1258f9963f48fa46cb2b492a35fe0f61ee46951318291748e1a2be128d79846596ff2228cbcd0245c4ae7b094449fa2f0d19688bdc7e9e647d1965bfd12ab))
(br 134
(br 82
(k 7 9 0x55a462729397a2e47d16a303dcbd175789345ab430d12292691ef1911657a250311112928bf226921e45f95e699c8a483dafe731f1ee5157f1111f8297e29a831ee5eaf408f71ee9fc449fa5e9328a9fc7d16f3)
(k 7 11 0xaf232cb28c40ab451a2444923084cbd1f3c9b54e0f60b73f44a055e1318ca0438a6e8956bcc79889518929167b1ee8991979a0444d163b9268956b0c46c4ad2acb2b49d93b8f93b9291f4fd96f711b4ad179894f2bd1f919315144ad667ef33c91105f3b92af305f9fa4c51c5d12ab))
(br 139
(br 82
(k 7 12 0x1123dbf48f942448f2ad23ea30fd9791f51bcc7f9f64a492a529cbede62fcab1ec44949979294e4d24a539224f7777ea545f8ff1294655e88bed5a47d3905d94c9b3485799ea62ecaf979133ecf7492ee9794b157773392f15f2115f133dc65fa11957bec8f95efd445e681)
(k 7 9 0x1e63f4f6bf1fa1b52379a9c7e92f2fde64aabc17f314aa8c164f64487b22502ad11f98a7e07b595e7234a898a54469b442479cc4fd4a9ed4220a8da2279a34909fa7b4085197c425e67ea547ec4d12ab))
(k 7 11 0xab30c5594a44c444fd5a0494ba8456a245195b199792f1131152bec2b48922247cf6a15587ea842b4b22fcab44c4587131462fe1241513529290529e447c9e37a25e70519679c248d93f659fb135587d87b89879225fea513b6592b1417ea262647ccb3f525089518ee7b7faae4295)))))
(br 128
(br 76
(br 75
(k 5 6 0x42cab2421fb215fa7c48490c6dfe1213c9f48fa9e16c7)
(k 7 11 0x84a4295121538a3425215589b2431d17f0b5ab1c969222fe12246f35a8a3244156a34a8bf98c244f9765f8bf9fbf493a1246e62194772fe7eb58b885bf47fa8c22cc222c953caac22c9550aec284777e89527e3665ad6421fafb3cc84c8d210cb3c847d0b96a550aab2421de0a4a9173fd0e5f84a90f1b11f3b9115fc2e621363bc14950ff65c84bf91ad58e7b))
(k 7 11 0x10520465c84485970d12165b1c2427b8b882bcd8eaf18ea314e518a728e1ac311e659134288532e462224464e8f32c3ed0e89a14da2429cc14955791b3f44660af32221dd11438774a9ed6a45d231f66d1ed469f1136585fcb42fe47097988dad49488997e9f232ab9fbf48d8bf7982153e55bcd1b91c262e4644784c61295558b54fc6c409561566d4fb2c46d296183bc2d56465094a48da52974fbf642a1))
(br 132
(br 76
(br 99
(k 7 11 0x22d0f2531f216498b565c84658ad9c890d2448a42cb8c8254f7398fc8c9797e858ab08b85ad44855a42d6acb44843830bde6e0c2ad2fe174910b5696acb0e2558659c56a950ee498a18f2ad2d597213dcc455a362fd1f17f110f2cb0e288996ab0cb232484f293978758fa9e1697)
(br 79
(k 7 10 0x2843fa3f1711132e27210851ea619a8b5154938e66526e7f956226a132d5a6190cc48993598841a84cb9091332cfe0ee65aad463fc44626ab42a243987ec44cb899ee5f8cb227111c55646c5fa84919a9133fc89c6ccb11388996ab226858184f6a17fafe4297)
(k 6 8 0xab2268ba1632cbf19685a3e5f21113558ab4bc445570b90a249788f2ae16970b590842d572b9188523697aec55a247f97e155565d842976ff0aaab8b9ee6295)))
(br 80
(k 7 12 0x42c43a52c31fa88a62ab157172562167fbf662226949fefd46c8d9e72b6191732cf3256fd22e3ba572355a5479996486224855a4ad0a1e68da14858f393a3689ab44a4ab1ee5fbccdb2b484444c20db119388997e6d4450b179882acc2cb0fead256185962d55b4b12990a2f270ab3ce8232c55c44f3959134462e85918fd21695c44cb3fc56a431b4a52e9f)
(k 7 10 0xcb3fcaf2b4a31ff21196234a31dcad2bde70d1e607f2f23f0b3fd96216f357b1c085539472b4a851c7e1ac311e4299652c4291f0b10b1b32cbe444f321442b2e4646c8dcc48884a9a6627b5a821b5b5190d4abcc5190d3d90d65c4d5e9f)))
(br 80
(br 144
(k 7 11 0x2b4369f67fb2c5dbf48587e99647a947da1e3f62e85a66a622efd9b92523efd55a2c42e3646d324dc5f44d5a25cfb3fd962268b8977fa9497a261564ca9b4b7fcc5fa9f0fb5d8a524cc32ac17f133d86d0da8152aec3dc922663a30cda97458892644cc6c54c48cbdf7290992adee14b1f85c9d3f11)
(k 7 11 0x43c28de655cb4498ad0cb2bd74bb529560f21e6965da9502fd196131859ff133dc79afd0a3dc17deead24e91bcc1ed0e3fe271b5a92f2fc23d4a98bdc5fc4c2467e21cbf52c5dfa9f09bc4cbf3ecf3968a54bcbf17e1573f4c549b7c4dfa46c429772d0bf96bcc5289f428a55dbf62f11))
(br 144
(k 6 10 0x5595a8b15651a2463a943d9ccbb2268594a47d5623f0b638fb44d3e9705dcbd0b1ed161ee7da94971ed0b6393e9118e3d4cb1972f0cb63c2d121164fc4c5f8734fbec7dbd4f6b5)
(k 7 13 0x42e92216264bbf4176fd528b53f556055d2512fd4f843a2682a445fa5e4f8f6b50b522655cfcbb3d94afd40c5c27ef7558975381ee72f71eea748855d2425e8ea626110b56ce485a49ec18672a513e85a5dfa1ee5fcdc831eecb2168790f8296f4e4134f7275f823a619f93b42e636f7bd256ac7))))))))
(br 128
(br 89
(br 76
(br 133
(k 6 9 0x1fe284e65dc8443a0a90ce49ba8a21ebf63c441dc2061f3d2fea621c9f2bc21e1e1ed5e892fe6e45c1ed7f3712a5fc7d8efd04aabe7a0ef0f2bc98a731f90847cef052544e59659e5a87a1d8f1b)
(k 7 11 0xcb2751b23eab2227e86f1de3e444849fb175797e7b15e8fa7a8c97f1d111558618da7c46e4610e37c6e2e50d1b559052546b1fa9c9773b0bf5dc5c2ee363d623233dc3c388ee15d1f3d85d28c4a9bc3d4a19091a2863a8725a269ea5090a9f1528f90ac78d88ea8c91c149ac4d09039d4e0a5191d43c6c278e613e7213d7623e9f93cf62aebb8ec8596ff))
(k 7 14 0x13d3d6729490b54e1254e330f2128cbfc1ae7a90a2626cf54aaa41dc871be1e1bc877fa248fa7e1eaa91493da261f110958781ee271f0f61ac9542c3d12fd27e8f8aec6d21425397f81bc7327c7c3789e43bfd12cb105255fe89a222331742dfa45c44e371110985bf5429f))
(br 68
(br 97
(k 6 9 0x48cb723ef31162a63623e2057e7faa5e628c318ff43d16f50ff519de73210638d8637987fa8d1b3b92788c3421e223d5e6c7)
(br 91
(br 84
(k 6 8 0x44d0b2172743d1b24e506370d129236ff3ccae85c847f8a098c57458f3359393cc79a27115589095ca98aba09147aa36373f)
(k 7 11 0x127584711468514693c441ecab4c6760d655c3eb628c878d9537d843a74adaae17392169f8859dc85a151186855d94ad9fe7dd4c55932ad9fb0b1e6f52a64e8ff4cb2e428b1560879ca74a486327e5f8f90b47e6284aacee3fdea42c42cee37aad5e1ed0b1567fa373111b54d563d91b85c350a95))
(br 85
(br 99
(k 6 8 0x3dc2c23e579ee16fd0af3d9321e487a550b1b2223fd0a46d217a90b216730f27b57bcc21e460d65f9f91b21d217f8870ffb3c8616cb)
(k 7 11 0x3cc9928c3b84fde7492d9ec47c8fc2dfa47de68b10f3d8917e9110d64cabc3795e858d85f0d64aabd46214af79890d1509121ae885abc5f93a733165c5c56e1e4e51f146af085ce676858d89cc7c8fa2e9fabde60eeaf0bf3f08f85c9e230d0811acf5878899bc2fa8c3d6428f23f3f8d889a3c4fe1e7aa8e222b6429bc2ba428f22247cfde6a9))
(k 7 11 0x48cf33fd0b0f332c659edfe56e168b090b2eda26d1b32e12214a132c871dc3f4f679afc4e52160559514f6af9f88fbfd1110b57916cb0ff5195f1b98c5c65a467f85fbec8b32de61e6bfa9865a6c56de6af0ee95222242af79afc3b996873d8af11695111479160fdadabcf6bf0ae8e71146cadc3cee65a1e16c7))))
(br 145
(br 76
(k 7 11 0xbb1e6bf32c508ee4457e7b057c2c3d88f50aec9d95f178d81fdea7b15e50c75e6950bf2ba16848851de3a2ec2ba1e15de7217aaa48589ea4282a6de60abaca7a9cd43212429b8d91b44447ca179cd47a95e3cd43213da7c49ca912a859695e2425f92aaf7990b26c4d8f6bf8889b2431d20a3fe427b0ee9ec2d96c7)
(k 7 11 0x428f52be163d9e69522242c7b65b1c88b0c9c8be44c5f42a220ec5b1ea2154e47d2aab26c7b79a7c38aea51a22090d6cf62535d48536297218dbcd3ea11567f89f10e21ef555a3c7fa122f90f4fdeaa38d8a32fc96c4e2212b1d3d4559214da7de6a9))
(br 152
(k 7 12 0x1391094fa15113f4cb08a468849152a3ed3eb71364a90627c42d179c9fa59579ec204e2888817e91711b8b9ed6e45c424e22162f1b2371123694bf53ea11fe85a2e3fc90a1317a1a222acff42c9f088a7caf328ee4dc5c4ab1e3615665a369d91b4edf623f1b858cb1422ed2b1b7fc84a388fc6dfe1fa88a4e7fa3e7723e49e22bf85b1c1dc9b65a3688c5cf699)
(br 61
(k 7 12 0x27c951fa8b8fd1115662e186531b14b46e3a46eb2476924f4bf1f6a59fca5a366194bcd3ea111b32dfe32ca1255e61fb470fea3bec28636ff0a18d8a12fe3ef34f847d3e831765793721c195e68dc853ea125448945a48a2a1caf245f6771fa798af9491140afe2e23c7711e3bc14658ee872544462e79afd8e99)
(k 7 11 0x11d3d4bf79aa47d88514221511a29297aaa6364a45f8a17aaa5e69f02abed3e3fd96156a923b1731c5598e7da7e3613f2746d211214797f4518e90829c6d3f5923627e42f50871ad59484ca2867a2b2a4c85ea5fc75e699))))))
(br 84
(br 136
(br 122
(br 123
(k 7 12 0xc7479330b1028698e18e5267f3b1494dd365da7f2342d1e8708f5288f918a54588f31ca5455f631e169f2769b851cfe520e2a50879fa261a27c2967643a6d8ec31664788f4488f21689454a4c8ce2ab)
(br 121
(k 6 10 0x11b44cdc9f11b389133f12b8f827e36832244191247d267ea311223a55c8ca5478a54f8b730d15112a58f841912b711d528959ad6e8f057389429f9fc844d871528c747c7dcfe2abf)
(br 133
(k 6 9 0x12b10944cdc18e7195c3c20d4a43d665088fadc29e3643e468f44cf44c89935884a2b2b1670d2928a9664491538b1d0f2f0a586823ca4a6e8738a958ebf)
(k 7 12 0x4d94f2f484ada5615b2ba96360a79fc6c4cd365da3c2bb1e760715d94e8f46e46871123597654e564ec35cad1e565214bc18eb69fa244191ea58dadc45489459365191548c8943b0c247499ea4228d213885bcf413c4dada8c28eb661c8512ab0c7236a74f9864485ba3cc716e4f89fcbd0f1b08131c8f3889b31cb730d13215289f11eb70a39fa425fb0e2afb))))
(br 86
(k 6 9 0xa2d250d17cc327c476563cd2b3eec2484859e6bf1ef1fa4c543dd13378575f881518859cc7da168f5ba2423e899de16b3)
(br 80
(k 6 7 0x42c8abec7dc6c859f68f22af311b2054622a9f2fde6c3084c6c39c2cfb448959cc95a3c95d562ab7)
(br 68
(k 7 9 0x18ec3226ab0816191f21f0955a8c7d8c7859568f12b859f6b711355ab22dd222373d10e61a162fde65b11e639e618e872fe1631dee4d52c644396e2fd860ae2fd87217986196f2f1865596f1f10e899565ba3c4796e2de4ebf8590b3cc1e6578f8de4cd274fd1eab11f51b0def0d)
(k 6 9 0x3dd2318e27c8f9f85fa3c21d7ec7858a32fde65745d9573f7ba945589ba3663a64ab85acc29d3e23c9b9196613e4bcf78ca0c2ad3b7b90b15c618da568f1f64bd334dd3b7ba6d4b0d)))))
(br 140
(br 82
(br 122
(k 7 10 0x8f0699c841bfd332110e264f3358b741a441fea34192f46c41bccd628d128111e4d8ab3ec21e1e7dcbc47e72ff5186b2ecab176ff06b47bec43c2d6e2dc7902bd865e85a1c7f93fb08ffa8a8c979f621c997fc86362a227d2f8ac3425e6b4790b43b1c47e1a7fc85e671)
(k 7 10 0xb723c79a145181071f7fa8cf32d90a890bf4188d8572edfe831123fd0642d1e5b9690d063978aeff1f68692d7fadc21e171b0f72fc85a1a6ba8bcd0a46c559feb71215b93e4d85bc8556f313e7b9154e51713615d07217fa8e3e71))
(br 89
(k 5 9 0x1130f742cff97a362171b3b8899dd5a2167fa0dea99)
(br 68
(k 6 8 0x408a6c24eaad11b0e2ff3a87fc4d02a31fe26c4d10a83378a12057ef30ff42d13478ff4e5460853d4e26f1217aa3de6ab0a153612488910837f91ea113f7fd048ab7)
(br 138
(k 7 10 0x3d4388f5508a110ef5478408e2f551c6c7fa16998f742e92ad0f5388a720d422b4a129c286368321bcc21d4279827e5f8da854611317d3e8122d5ac30a338921205eaab095c2421c8f95a42f510e693884be569fc6cff2524fe364853f7fa0c9f8e67fa1c21e362ea3d42b7)
(k 6 9 0x1421fe8f215eb1b2ac3d4e2991422148f21c993fdeab72361429b7987aa3cf3558485ea714c82ad1e2850ea31fe4ad1b4fab4bf23)))))
(br 132
(br 122
(k 6 9 0x5f899978525432ba6643231296192330c59a665ef71329796e8dc2c43452ea250a5f2b8a96708f0d6bf4c93f2128646f3)
(k 7 11 0x1568510247d1355a8c3ba3eb716e598f31135ba3cc7089c556e79aae9205f51aac991568aade3e9504c98e711ee85a2e799174be2681a4845d3485add232568bc547fa16b38fab4479e623f155687f91f8da8c4ae2a44ab48abcd8611f1342c8f8f346c79d8657155ba843ccab9192f2268aadc91bce922ac46d234fab456c40cbc45d351b618a0a2556a32365588d957418aade3f0d))
(br 122
(br 121
(k 6 10 0x2948914b1f16e2dc9f3889fb0d129181ac9a41ce44486199a3e4bd1f4fcd67152c344bd065384194e7920461a243fd6e959c8c723c7fadcab1564089b52a7ce222c9f11644add5b15)
(br 127
(k 6 10 0x1669b23cc327c53e664ee3ea322a9fa9615e768fadc388fb52e9e8f95a2b641cec44bed6e4ccbc48cb329666266b630cab2dd1211e43cfca52cd762aca51022ba8c44adc4192a999e851a963f1b)
(k 7 9 0x61a8cad264b727225ec35696f150a54f8ad6196e2de2afb23661852d0c52c6d6e2acad0899cadc5b8bb4394a59c6e761864c9573918656c951c5562b6574cc6e4615ac322a4494ab71232048f359232ba665f0f)))
(br 134
(k 6 9 0x14d85adcf30c35191b569e615b15216892956e236c33ccad14e2badcd33b0ae8593e6195627d5a2ac9f11227ce2a579889294859dc489164a9a56f1f)
(k 7 10 0xc314d187397fa8c4e5feb7216618771ff1f475464c90b0eeff5b885a6461956f3156b7a4a547da16618ff5187fb0de622afb3fc9fa9b3d5ba843ec8d8c327ec3133b84fa26f70c73bc2e922249b22c7ba2a9f2dd4211561bdc59c2c459368a88b59bfe3ead))))))
(br 80
(br 132
(br 79
(k 7 11 0xff44d4b46cafa532b45c8892b5b9212172b4c9112dd1b8b9b4444f395a364451b3ccdb230a4ab62644d238b95b0899ce7b4b2524788f56c9e4225513484899138ba143fe628994d9ed2cfe7b25ea6a367983ac4d5a4bd1b444f3959311e72b8bc543987bc56224c442c953992b45d0a817e8851434a5ee535174a6267f568990f64c90a8710a4ca5636b3)
(br 89
(k 6 10 0xe749899ee3dc5743cbc46d0a21ce62bc5c97916439028d91b4282255f132545151b44a1e8739c2c3b90e2b885a1c9095ce6ff1131f8259ed7ebb)
(k 7 13 0x1230f31e71b8aadc949e6c31163cc1ed192163d92f32caf3145bfe9642cf39385f9ea07147a632f3fd167b5d83fe62bb5b822ce62fd021e68b7fd2c3cd1e3ce6e3ce532725e91844e9b0f3fcf6bb61c846593625ebf45976196812971f07f5fc4c2fe26bb3d865a252f1965708b4de5e8dc2c85a3639a4e7b0953f97ebb988cb26c5197e4a9ec3daee4645498bfd6f17)))
(br 136
(br 89
(k 6 8 0x12f45c8dbd425f293dbdc21c42afd028dc2c97a2e7a83d89b91d7497aedee0fd9b90fa2d24a4a3f2185a6414994a6dee4644863e42a66169f)
(k 7 10 0x3ee5e7b42cf30f6859e6a50d294a4e1e6f58a91343d761cc8f42cf53cd12c3131455f6799295292f1ed3114e5da262edf679a95031727a979155f8851b4a5455f649d1b14afd898a4c543f4f33d22abf79844cda295fa14b3d0fe53cc6362fe2afb2368a852c6e7a5fbce2e524f50f53ca9479961899eb231e60ae53bcdeb2712b11794a6efba48187377dca4f37ac56429f))
(br 89
(k 7 10 0x42cff11b2048da1e5e2062e2042ecf7217fbf421e167b92121dfecb05da27177e84dd0f2f7b821dee96a432f24243d0f1b85885a36834dc309ee85c4c4b66a90b2cbb7fa64485fe4de167b8ff03dc4e86f756895cdc95d4d1325717136ff7e843a430b07f7fc4e369f)
(br 79
(br 141
(k 6 9 0x7910b3d94a14f598aa1c988878a87f7fc4c07936a9df689cac4bdf61eca585a260ba569fa7521c9924652bce9721)
(k 7 12 0x42c40a62fb3fc9394b3ed0b909217b9ec42cff90848532a48bf437b87b9f67fd0e2aad01ee6e8aa434d85890d3445e436124e8aca5f6297217fadc5fa4e7b8ff908bf49cf71ff2152a463dc95ca420e6aff8abcc7d87bca656081245f626e5952481a5cfd311f63fe97213d8909a62a23c3dd2f7d9e68104f186527f87b40c5c79a2ea98f745cf39b94b7fc854afd))
(k 7 11 0x3fd0b0cb0cb2bd2dfe8910b32ea69ba360f55197f4b0cb2797ebb7f9ec3f45da665e8588aa3de6264cb12f4caedfea52dc949fe5696e8d8f73fc899fe7b454a57e88929441c55e6c3196859e6225fa0f6fd9b8659766947432e428925a7e8f332cbb909edfe5b87eca4ff5283ecff90cc4485f67f8ff65927798a590aa709ebb7ea950317)))))
(br 132
(br 76
(br 89
(br 93
(k 5 7 0x1be5e8112b2d1028797f111191be5e2b453e42a9c65fecb216f5)
(br 122
(k 5 5 0x55a144e64646c4d97c3c4a92f6591110f39a06930b)
(br 140
(k 6 9 0x3f485d247f8ff8d91b859212431f32a0c9795e55a3713073908c7a491b43cff42c278e6571d4ee7111f20a89a42af8582de732b8ea6344e5e15350ede54e72571d5fecb)
(k 7 10 0x1fecb08b9cd02a4c446590ba5c842fe4632e2e46c6595e7397827cbdee25f1332d670c75fa5e8b859392144d543978a313ea63de16cb7fcc490921204559ae9245d2f3fc579970b15e42d9c8b8f797a1642dfe8b0cb9795e6b98a5485a262ac9122e3e44d5e65845d24ff15e889971722265cac2562e206931f9c88f9c457a544c5511d616cb2224bd9625f4945d2157c4ce6ad))))
(br 68
(k 7 12 0x8125e196ab85cc45590b43c41ab64abfc7fb2d162dc8593110b7e84d97c7c97b2dfe8ba590b43cb72aca99e63d65e85a2e4f210ab3b99616e09ecb45d2c55c9e42888ab07b42e26af14642d5ecb408ab216af14657b2c5797e2bc579fecbb38ab5ba543d9fe9792f859968b98c5c40a422fc93c8455cad5a24f214467a196814863254d2f32cf72ce2fc97a551665c2e62c7)
(br 145
(k 6 8 0x38b2c57ab447ce27a9171113ac855a9f11f3892765838d251f32d5ac70cba8a1e2373121ef50a3979e72b23e6595f17358f507b3fb2d7695)
(k 7 10 0x18ecb10249d8e47c77116cb909c42222ed96818b865c6549639491971922e49d3f1390ab4f50e247e429507744463b2ce22569f42dea08dc2e4e511c44f8cb46e167f4a8859fe15ce642e4e2fd2f3fc7a9968b5dc847f8cb0e6939275fab49585b1c31d96525110d6cb196bb5691f2fccb17ebb4ac5cf731))))
(br 89
(k 5 8 0x27256c7cf54441ce3e4e5fecb0871faa787a14255fa254f54350a9f)
(k 7 10 0x1769530c458bb4a98eab11e5b9174350a9f12a639864f856b1c95095bd5e69f2fc8c4f8cb639ea15caf45c3d4ae57b1d5a3d4834a815d5b1f2467b9e6f532caf869ec90a1a47c79bd4af32c1be1e854a8ad2bc9ca4ecb6384455a1973d90893c4cf5868ff10d93c4e628b0f67f9270c68555a556e444ad4342ad5a5b8b742a542ad5a88b1d8689)))
(br 122
(k 6 12 0x14ab7123a991a8eaac97a467b15b55bdc5bbec32e7ef342c3cc7d9e67b1ef2390a7c2adee1572120c8590b3984d55d261eb3)
(br 86
(k 7 12 0x15679a16892922fe6e6590b4be267b0aba48a49ee42039abd968915e48a627b40c5c45d023de922276106149e274990a7c3dc5791f0ba49213dd960f798a05214dc13148ce35d7b9273dc4c67293afe17492427bb2cf62baf70f645afd12c708faac9f7e8829ec82aae1e4bd130ae9858ebf145a4c86162ac4f8ab4dc65b1cf6612edeeb3)
(br 68
(k 7 11 0xf73ecf317f0b4653123298913ae87321eaba4a422fc2427b89abc4855ecb40c5c45c8dcbdfa0d297c661e5752f2adee2052126e21e73a2d2616b31e632e161eccb3ccfb26e2732f5bd0fa495f5bc39cbd970b4383cc7ba4bec9b8a2c3d27a4c2d7e156859975d10a42ebb1910a4ed0b0c2cbaecc5eec7)
(k 7 9 0x1564bc5f9ed031722e45e469f881484f69f081484f621f053dcda42cf71ee9b2fc859eecb52b1c2edfa8788131c43c9faeaadee524c785acc2167bb2d8e42caebdd6632d1726e2baf765b1c32d13ae865d75eeb336a4265)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [105, 107] [104, 119] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3) h3 h15
