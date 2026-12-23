import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H1.R1.H3.R1.H1`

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

def rootR120 : Nat := 0x81000200000000000000000000000000
def rootB120 : Nat := 0x2000000000000000000000000fff800000000000000000000000000

lemma r_bits120 : ∀ x : Fin 218, Bit rootR120 x.val → x.val = 120 ∨ x.val ∈ ([105, 127] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits120 : ∀ x : Fin 218, Bit rootB120 x.val → (108 ≤ x.val ∧ x.val < 120) ∨ x.val = 217 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed120 : ClosedState 218 (rootR120, rootB120) :=
(br 104
(br 94
(br 126
(br 98
(br 140
(k 7 13 0x408d2831763cd373717e4792ea4843aec79a6e6e122af12256a5c4bd3b2f92a13b4d95e6e8f176871374797e214914da7efe3523e44e8e27c89a5c879d9072cc4d9a4f927e6e4b1064d86741d2a0ce954f8564f233c852e19d0e09f4a89f4899c9ba157f53095989211f2959d85b26e6e77)
(k 6 9 0x1a48f8f989d1464bd47a8831669108da76574bab6b20574b9e49d20e33a45932128e42c674889798759569e62444aaaca105faca7cd244df331))
(br 93
(br 137
(k 7 9 0x8ca72751665b92e812620d297aca2c98966871961fc8b5b83a9fc810da348ad256b28b4b86b4c4b34392c4a9924cdf232642416620877ca545bbd6726116e54532648a7ccdf2254f5908268eb452545992ef59c86516e4c8877ca54a4c16628d)
(br 131
(k 7 10 0x11945c8ca2e8746c16566ce5354694552e5f1f09598887106cd0d24ca566a272752553590c2c4589cb350508334c852e132b34388312a9713a59a3c479668746ccc21e16618a5da65e264a112e43a54d315)
(k 7 10 0x43acc8d8879184a9a662cb15990847a1caca563a8acdc32cb3328cb087b2cdcea1f2cb0f9658f91a537514a9314bd378ac642553e4789b08d658c14552a9f069558690d2954f8c146a3cce4148aa546b13eb38b866d2439a343fab25f11a6b142cb06b919821a62a955b8c911a3488d35c84a4c142351e59b344089f1d4818c9190eb5934a552f1f)))
(br 133
(br 131
(k 7 11 0xa152cbfa4ccd2f01a4eb472b6ca0ce6913a99aa8af0ea8f64c84aa9557ccc447d26254f5309210f597a4293b28953d53a47d55156cd08f91a3ef53ace44e8ea12a4395e5fd244988f41ae68e48419c934893a244cd3ac7e7335)
(k 7 11 0x4544bd268f19acb2cc8e9311424e933378aafc4e51d4c4ee4744fcc50e2ae3aa7c9ca62b71d87709d98a7c9c8eab7288a49f3311d57f1304793e671dc3aade724e66a13f356092110a7ace427d9a5fcd56627c5ba265fc76631f))
(br 138
(k 7 14 0x3249095597c64a4c4c8c9534bc3892a65a7e3e28e7789d1420eaa26d9232d1f44d3e6928e5691332d3f3105b9dcf989c7427e924749f4c92f64bd41ea6b26d32292c92655a3e51d4aae42e5313d49892f7a87ad95735541889a6245ea2b93e63a47531132f54f91d12f4299647ae5929d0bf9b94b32e0e25ead1969f8f8ad27e628e8790b78ea65ea5947cb2c2563f1d12a42ab57293)
(br 143
(br 78
(k 7 11 0x4c4988f332cc9909072726497297978c12cccb4fd545985cab6bf44d2e244b932e0e20e91122b98c8b341e43651ea17eb319707489e6254cb4fcd41c422d2e47ae4d63d6261661d52f5b5f92325cc14a9971d)
(k 7 13 0xb727caf23c4bafc60a6c304ea27caf32d241055ba44cd3b8995f9364d2328ea0a2be0e27d827119a2c921336325f035abc4fa325f91a0e2dc9f60a5422c4895b535b9054c42559ac14fb2c428af17e460be9120aad83846c1446bd4569949ba152eb9))
(k 5 8 0x1351661e4992e51e2cd7f1d26221d179c8b9244753264307085b2860c75eb13))))))
(br 138
(br 131
(br 101
(k 5 8 0x176202693fa649524c4eafc0ea649774b9783fa64a1276a626a751324eaee1687)
(br 178
(k 7 12 0x34d2452c650910a17e8b2ad1eb905ca74a53890a1263ed3a3f9741fd4a710d285aaa0c55845a5d0a0d6694ac043a8693f94a4a8a6aad2e23d3ac92162428f61885c9c4abec499213fc64c952847956459fc935cab42dd16438a121699a54964bc1a6428290f3313a50d2ed215e43d2c389313d4f234c85f6bb)
(br 46
(k 7 10 0xbf1772f2629b88b59d539785fa028f17687bd9b442d354152f4791354c419921f5772f438834057f330995d89d1f6bb479011e434aed6e4a4791a4993255f210bb2ac8b1865e0afaaa0c1f69a94ab4bb3261629464a54af2cea67f)
(br 167
(k 6 11 0x3c9fcbb0fe25576b70264ad35917054b9215bd4c458c95b845972ad3255610f695dcbc254b95583fab4c909534aed6e19cbb43c2c4187d20d7617680c851ec3)
(k 7 10 0xd65fa2c508b94a9fc22e0a908c90fabb978bb61a5c9097e2fc957d8c94049d5ca3c5597664a1c4a87f2ed1e4dd8614b9a9fc9fc861613a556430b9789d116bf25c4392aab26b0111e4b87155b243151e4b92f42cfead07f21e1661aeef647)))))
(br 101
(br 63
(k 7 11 0x2769f44d01099524f93e93d1dc4aae51f471763b8b39e8955c85d0a2951a45e4a27c9f53f370a128a7aa621b63a993988991d988bba5a6435a26a1348809922146d35a64955cadc90890d3d678584f992f59791d406861423ea7cbb475018988e993431f460a84b39ba1c5089d266021ea8fa649d649452e49bd4d0b11f49cbd5af7)
(k 7 10 0x554fb4fa1427d7e7b90e9d20a2649d4389d5f8a98d3270694790f377b927116f72fc42916b717687978f729a8ecdc5dcc42e45cbdd1e22c8f5b91d13ac92ed0f2fbd9b4265925689f2144297c3ee3a5693ec1132569b526264fb0f23e8ce9f0953385f1b526b70599f532875dd144c8ad7b89f13e794987d2843e8673ca7c4aa1c3d4e2569424aadd7613e9313ebf10e4d880906bf5cd353b21))
(br 141
(k 7 10 0xbf2dc214e217e7da15069f32427d0b0111f978bb4060a16e834057e20297a3cb70b997a0a214ad89a5ef66d1013b9055ca7a45c4ba034f4d9055984b86b5bd4c1c60a26d2a9f12a5ccbe3e13e771316090a4049f2b6f6970a127cee474d627d66b7899fc7da2627c6192a4f9dc675fa2e474c312a9f23f2f23f0529e1dd3f13075429322653ebf4b83bc4ca50ea47c8ec4cfe3ed1f49ae56f33)
(br 151
(br 137
(k 5 8 0x4d90626d3e7f0fa10e9f9eaec4d92e5d89b4fb0426d3e3252ead1761f33d2e4feb7)
(k 7 12 0x992b52108b5687d5353d5d845a0c5c8b93fab6868f13e4dcf73057625c7f4855a9b2424853ebf17223d926089e9733726e8313ebf06493f373f9ee9b4cbd41fd561a47d5d85c67699aee7a5f8712544aa5c5dbdc3883f8e290ab434aecc94aadcd61fc6715c90864932953fa7c3255a9708b4855a4853ef74d835b241ad92b71560c67f484d63dd214dab5731f))
(br 96
(k 6 8 0x998ee8f0bb9b8b727e66fb08f9b966f712e3f89f1fd0110e4b9f4a65bc4c7da2609547a4d5a23c874151329301998ab186ad20a89c748e9863486b2cc9ba9c04ff43)
(br 91
(k 7 10 0xd6978eccc2b51632494ab4f911f64a035335bdc406a67c84197e971b63a9317241834c7d924ed3554c698090523f4b157138e9fc50d1e13e7f5989f5f84ce12810f734a6499a16021ad4b08159bdcbf7a87f1013facca11928e885809ae264cc5093e56c2c296664ce026b121578852b5729326a5146d9b86999aedf74d)
(k 5 7 0x28a4792426dee172f7479b44588bc14f74d9fc2ac97998954993d27b1f44cff1d105478fec3)))))))
(br 122
(br 96
(k 6 9 0x8591f42d3e1970b12b1b0994ac7d773114991a3e18647d1b4fd6422e663fa66730113580846cfe47d37abaec27eb74cc045da024ecceb206596f138583ac4e3e7f12a4dd0e89cce731d)
(br 101
(k 7 10 0x2ec4ec2c13e918589927c35a460221c9c9329f4e8484ce9f21c38932b75dc8c10f019190b274bb1333f8e85d93f80a66422644caee626d0bb9487f2460242c48c05560b32926b012fd3b0713949d2224446d214891b013f82ea4498a3a246530b10ebb4f83686948c043dd1e4f5292770143aed32139264ae8f139264ee4e4fe3ca7d3ab3)
(br 91
(br 128
(k 6 8 0x11f0bbaba4248a3c2fe3627e6b8984fce63e972369f9279a88da267f17e89a46722728d2a69990c1c4b84b9aca6a727f468554c8176362169dc7d1b9c9fd22b3)
(k 7 11 0x13711b4bafcfb11b3ed23070e24c9724f8971b63a123070755f8d6979cc7c9c8a514a1de0e5fa444191e559426d9484c4be911326d4993912ac90b341eaa41d92185072ce732916689c74ff0b21690859a2c6b8f8c911b3927c35c8626f72164f63a4851d4189192f391ae3e2631b7d923142978993542c5153f3493f859454fd3946ca60ebb))
(br 131
(br 76
(k 6 8 0x10b26290aec2446d4988324243bec8d5dca49097642c832ee6a20cbb94a7430c21d76b32493548434acd1701)
(k 7 10 0x1a57664cc44ece42e63e628b29a577210c9244bba48bb42c5dbecbe11b1b1212ebed0b41849976494aca44892a2d293aacba0ee912369a1a51f4a5271224eae66a13352d5669908559024a9245d95e42d3a335565908d3f93a4d4af2aceab99cc04124c357891125561766293980aac5d98a80abc5ca7642294828d62ed2a43aac24d864fe1652abe5271))
(k 7 10 0x2ace2809726d147a49f617f0b25264b149d93972a51274189d5c891484bb1fc2e8b29d80acc4198a20c955d8cd4f51d4e54f2731f80a5c3392e8589b7b8f79e8f70da7da4e522449f10b52a0d3a12e930da23d660d7134baec4f897498b325d772913e2cd13262bf9d99a9d1432751e4ed672fcda274b39ad664bc063699)))))
(br 130
(br 128
(br 131
(k 6 10 0x712b4aeaaa9904a9a6ca2e49946cfca18af1271c5224aaacd21335d5951a15a57d0d872901fd1eab34860aac994698735)
(br 96
(k 6 8 0x11e59ccc2ce7e2dc5990f5199a648f87f15750e663f9a6b3350874fcfe998ad11e8fa7eae16e5b13e5b9c41a50a46ace3729)
(k 7 10 0xad09ac7de62dc2dabc23d566da18bb126851b5972304cc74d6123290db1d5686b2fd1f08f8eb242657e4ee3f218d92123b4326a124ad266431f79a5c4b932474fe48c0da5748ca51d569216581a6933b4fc2de671d0a3a7d229391d0fe9f3b89946ca4489762b4853fcf636b3)))
(br 131
(k 7 10 0x4c54512f5c9845cd94529568d9972914552cc31968d988791a444e8e9f861ab66731b28af2b248662ad308419976908f2ce4665a3652bb2b21e4ad9882fab64215b31648bb2442ccaf489c448ab652c5)
(br 137
(k 5 8 0x25c4bc6c5992ead13f48cd698adc55e624bc46d5e52c116e27ab343b2c4c5494a52ec5)
(br 98
(k 5 6 0x14a950c9599c44a531ad84dcbd1ba4ab44f836aae623254af3)
(br 93
(k 6 9 0x3dc568c1252a2ab4be9709f47adc23de627c8d5b80f2979797cb356d2426433bccb791864bccb72b52e26d829513e7b96ecb)
(k 7 10 0x1ad2e4d95b2534959ab42b6ad14ab735890ab49f4dcbc9489b4fb042dc2b4b790a5cd61c452c8536f332c2f85c97de61b59625ead06d8eadc5b93ef316ecb91885172991435cab61452fd6c90ae4d6ad4b81ac8b4a55b2f15a79c7446e529f5287726c9497c27e52711294fa544fb2d8293))))))
(br 142
(br 128
(k 7 11 0x1e65b9212fd329715a27ccb2dcad9185f91ef32c223e9ab72b52e609d459890a5cbf79821d32b3658a5d5d833501a4b9b0a3de65b93224248d755a1241fc6b8dac2b7092f30c92a891aeab52e14355652492658295)
(br 93
(br 137
(k 6 9 0x50adc9f9f2cb1f29189ea5e9756875608651c4509d47d166876589ea2ea13ec91c7d6f4508da7c8760860a1d960d7450be911fc359f260891cbd392fd64359f260c5d6e95)
(br 125
(k 7 12 0x26e97d5d210f34b9667cccc11ef32dcadad8f32b66e7c93719b33609d416f33ad8f32cc3ab066e4bd3765d1426ef3092b7106994b8cb59cd40eaad4b8388874c9972f2671b7c897a6f450634b96e4fccd8295)
(k 7 9 0x12f0cd60acc25536479673728e166cd9b84cb356e263530da7ccf4b343b2c9e9663593d16e6b9784f64660a3c27eaeb3668b7050a7cce5bb359623cb71964793313f573396f230d61ae7256824ce5e69712e1e49b1cd3e5bb052b1f)))
(br 78
(k 6 9 0x7109b14a718fbcc4588f9f6972ce6a1731308f45c7c0e35566bed4a9911f918da19b3559b2c4391342d1fab90b44c32d9a8992b1f3f89cb349512afb44e66c1)
(k 7 11 0x4bc1d4955b86d569371369560d0c1d582cb07550d6e1949512e36ab452a665e256366589560bec6697e2fd6e11532568959881b56e6b06b5b8b765b34658af32eae5ba56463ec3f87f22c4b9ae5ead19a5fbcd4a14b2f14acd03fb2d3e5ba55831f0b73066e65852adc4ab04cb8f8c132cb78981b56e659942f8fb60a548f9f6a54987da26ad226284ad3691f44cfb52adc4fcdacb0cd8f9f689b04eb0b))))
(br 154
(br 128
(br 96
(k 5 8 0x5d92365a975714b83ccc2749f479964d87d13e851fc4dccd66f708f47d3e95)
(k 7 11 0xab42cea5d90b35a3c4851e8f97e2434d7da5c358fe2b6859ad0ab311a4dd1f23e4d9553e26e4ea542463ef722e8fafc34a322757247cfb4cc852ef310e908488fe873dd2159b2c23646a9a6610a49e16af21646aae9615e2bd7626687559a423d22578af349325cc2d2a0459672785a448591f45ccd7e2525663291024a3c95559664eae44886b16e47aed2a690659fc6b2a86549a664307))
(br 131
(br 93
(k 6 11 0x11746c1426293b693ee5e11ecd618a5a1c7da54254eacd85c64468fb42c8d4a88f274992848d1d49566ca424632949391332b98646d64f212ea1252953493321)
(k 7 14 0x29495264b932c4687510abf61ca44c8918f85fd6cfb32c8d083669474e57ec394a742944a99aaf3f88508f26642294cd949fc90885266aa294a12cc8f9ca750604799e7242c64932726112729132498795fa752228e17e8f17ecb488af429820be6592a5fa44a9a94cd0a2b99cc6408b48afc5fb36ab293ac2c9b90a46c8cc2c59a152211ebf2ade6c5))
(br 140
(br 96
(k 6 9 0x29612677aba369f0ea27d3b1f0be3352f9b8876583aa7d2abb08723c3aa7eae2cc2559acb3fc2c2ed0b47847aed6612abb27c4ebcd360fea12cd96f7)
(br 121
(k 6 8 0x12f27a9f05ca5cae2453e9d09f9191f4dc954baec9ba4606748afd4ac511f0aa9b4f8bb26c4dd6d2e22c47eb66b09fada6d4af7)
(k 7 10 0x5c9069d08f08348afc9498a67528629768f59841b14bb1764ea642cd8a4ea152f1b0ea4f88da7e5217c599fc8f8fb17e854e54a7585885a3c85afc85acdee0859d69a8f47c1d69afb5dadc5b89d4f8b75d85093eb70a127e162628fa7d3a27d77573dcbe4f41e53e43aec4fa7485bdd66cb)))
(k 7 12 0x79c5c5282553f294e8f362847acd771b05fca45dc856e2cd970b0f72169560866d5d961830b09fa4996b38d9390d2970eab90958da644f95b10b35972a52ce721394aa5d76b71392e4994b8b952bcc59b2e431f))))
(br 158
(k 7 10 0x1014b89f25de648c41a5d6e13a1f53f231194fbe5967507f2ec6b5b9e644c8f32e46226b72268cb2df2950b309f59c4e521ac9d2bcb316e8d847be4b365a7e3248c27c9d8da5c3f9968dace02850e220e3225cb32122ce529f13ec9428c923e13e9789ca447d2e59c2425cb341a2644e861b4359ee910da4bd5e5f1956817f5749cbe1229f91c65e6c5)
(k 6 9 0xd24cc1c9c9331f1510f983996609d5761d49f16647aec9cadc7cb2def19083a18b36089521596176b730460966cb8f835adccb1965baee26142652544aa360f29))))))))
(br 82
(br 98
(br 86
(k 7 11 0x15f150a321097102c75089157c4c479664dbdc52d424995ecd0712ce4b091363352e08d59936c720a97819371371f24f073ed26495210fe26d8e4bc4ccd508899ad1b10735c9cfb57ca426d2e23e1ad1f92a5e060d69723d5ec9)
(br 121
(k 7 11 0x55c7c8da1219a49c260e18e4397e7bd349d8c8953dccd13abf8fcd42fc2da7e3f0515224e8f21cc73687f142c7469033dd3a23cab668438c2a989b4ed1ba69b44ed1fb49175a52948b344d92681a757f25)
(br 96
(k 6 9 0x4a91e6d1254657e31e267dd344788ca4d7ecd17e899f606982c7d133ed1a3dc933d53a0b692afc8591b2dc7c50c4d9a9f)
(k 7 11 0x28f4d0cd48866cd466c153e64c7c4a64e2527120e8e64bd4324c23255224454a33273685fa4449a7cc94e8690b340d7e9103493a39afe7649e369f6689f3251b2523e7a8da46529a683d91e25529484d6af66882a527111b2524a9d15258d4794a334d23294a3ecd4889712ef510e47905484fa4eabd9307))))
(br 138
(br 86
(k 7 13 0x11318ea118eaf28250ca1a5d921375350e3a059984fb949731306b1ee0e286c98fc150a1332105996e50d8e61236a1bee53135091b16635d4c4161223cb394992610998992afb579fc4bc59d0d42264b9286c98fbdc3de6e7d8af8388f41cfb20e7d87da7e1333107a99f67f608839079791f3ed0790a5c41e0a50d1f7b9fd7293)
(br 142
(k 7 10 0x5f84db1d731f17e5cbd45fa262c2b92265fa65eb1b1ea29afb08f4ddf6af020e96fb4c92f5cbd43ed2a3ed325cc7cfeb70755f8bf44d424241f4fe2fceab913331d732f8f863aa43f88f2fc8f9f624cd6c73aae5eac1)
(br 100
(k 6 8 0x47ce307047cbdea991ea3ed138d86b2cc93a428f9282ccfe63bd41ad8e167533ecfeaf83d344c890a648f5787b9fd0a9d)
(br 79
(k 6 9 0x2fc89889a257ea11253d57e8f0f544caf448b73facc2247f5b8bf60bec2fd0a3f9f45f9131172dafe362a45fa3d829d)
(k 7 11 0x494710af24d7e990fb1b57e5ca3c9d9ea1fcc78fb045c86d5fa74838c730df624a90b0c7aae51e4bc8d9f6c31ea5790e41d270b09e2e4da3ee2e7b182c75fd341f50a499ea13a266427ba5c90a3c90abd8646c3fc1d66494a5a17071eb1b5f844afc1f73342adcaf0b32dea67d9fc1ee7f5987f3dd8624d7e5347a9ac3d5727d9fd6e6d0fe1fe362fe0e7d089265861c4892657e10b4d5ca76aa83)))))
(br 123
(br 122
(k 5 8 0x1665c86d17e61a7533250bf85835ca6261318592989d34da123292273946adc3a93ec1)
(br 130
(k 7 12 0x2fc56a6c2b4f34d8309ec9f5fcec5b95a2b536505434ed7e0f6912b567030b72cd9a305254f9920d20c2a99b4f6bf324b91728d17ecd798b31667b28a92932949729b25246921979451726496731a99ad5b1f)
(k 7 11 0x9b226599ad3b09d9fc45cff434da4c478d659a124cc0c4191e4591347cd623e81a34819ed66184574bc9f2343fb0cc70853d93eb34dca427d825b9134d63e2074d0ada1ca42dd1e5f9661ae3f358c863264f316649929595422ce067b11f5b8ad59a2c27cad8490620c47a7c7b5fcee4acd)))
(br 133
(k 7 11 0x2fcb30bf4c9821ad6f1f15e12247e72892329c9d56efb0915b97e06b4a9d4465667d9194a6aa8357c1c669665f8cd24caf252a693757adc5f942c17d86396e2dd9a5fce63e28463abc8fb045084cce63eb789c74244c79792a1233926420d329d5f9920c7839f72f44c083aa9d4dabf0b79c9928d16646c41923075fa765206b8f9f6b71396393f5bc4c27cc7608918dafe3af5)
(br 143
(br 142
(k 6 11 0xad82a5c97b1c4a53e0ea6b6384d8757da7ca2a5c35b1e5e2e45cb1c9b23e0ac111e13e8f60b344c835b064e5c84fb044bbcdf6bf19a5f92f3340939cd6cd67dafd322fc9f6087dafde69d)
(br 102
(k 7 11 0x20e7986b5b8c12b5272917e4e85ba449f4485ba44ad3cc45a7c9791b4f98446d3e5b9668d94c942dd122aa8f26e26afc4c97e5b982953a84789949afc8dadd2216f3b1824e8bf2ccb744c6d3e1164fadc24c8da7d12bf79cd4a091e236913cc47a7d7e1227991b4fafcaf1e64fadd1305)
(k 6 10 0x484b909c9d49127cc9ae890897a6672bf0935fae42657e9111b5f9829f4ebd42645797e6712264c1cb712e54e0e41d8e5c8f327d8293ae838c242466b4bae55b05)))
(br 148
(k 7 11 0x7995f0715e23d3e2fd222fde7251668997e3ed5f1d09989a0e41d1359897a64619272153f1b187075fbd48e98e47482b0c2066792b351e043a6e3ac10c12b413f099dc951ecd9b84fb051b4749d9e68d87991b4fb34c3251274749f8dbd57e1e615ec3568c746c14236425f8234d75b63bd60e0b2a7d2ac113e8bafc46d1d5fbd5f693)
(k 5 8 0x4cc94478b95f8bf13ec17dc749097e18659c84bf83a2624ab9172c125e4b90e2a6755fa663af5)))))))
(br 100
(br 98
(br 86
(k 7 11 0x80884a6e4a26d0a8f24a3f5173dd0a9f082a6e4a234a1c14f79d84265e1d6269b4287b2ac9083791ab345e261d60a9b8f90544c3f890a267bad87b2363f2581a5c3f47f8aa0e0ef253d92f0ea4152f4095c3f66e7b4d92f4f50506b839d43b9254866e1d525839ed1e4ec20e3615d362272f359d41d64241c9ec4c91c7dfa7b4b92107b929fb130b326e3e27afd89c153eaf)
(br 126
(k 7 11 0x20a48c7cf52744f92e0fa34c7cf54790747d3aab0854f8f52152e27c8748acc9b8979d8871537ad365e8293727f1347e7a226559087b26c9f20a6925e2d27589d164a4dc90a7b1f10a90a7b134953a27f132b691a0f25226838758f91f47844d6d0733c8522af)
(k 7 10 0x2af3d5344f52eb3113a687f9eabc828b30bb1527b058f92f41420ab3a4cf5ea0d24267aa91668d17650d1f57a764a8f0a6a3c9754882a3c42a5d6625c95274389274051ef5558a91f4908484d63b9ec8f92a755f0724a09d92a3d5223d0747d56f3)))
(br 122
(br 70
(k 7 10 0x404809eea907f3584f4da44a661647c5b27a7f8081ae531347deeb72162373d1965bc4e022531342c89b2deeb30978991e11e978d89f3dc9286d8ea1d9606d8db2c8dbec359f71347d6e4fc4a51e43aa4b38382cd2e4fc4c44cb38ea1dfabb)
(br 74
(k 7 11 0x23e8aa3ab92368390722a63c2cea41ccb44aac174998a8c710b47d223f8fb47d8e4d07b7b899859b67a25cc71fe3ab710e4f51e8d88f21c2463a3ea7d961f60e4c4a99f71d13fab89fc750e0daa948cf56ebb)
(br 62
(k 7 12 0x7ba0ab31055da16af17647449d973d85aac8593d80865a270b19683c055616735c04f759882a0e2cf07a69fa9ec8c7ec7c2ce6725e7b1b27f1d5da645d812e6b8088f5dc6c46d767bb2e7a13765aee3aa9)
(k 7 12 0x1b47f09b5c9050d71359c04253135b835c8ccb59bdc20c8910e619ad321152e9fc9157848d1f46ea6859ac85a456625c65a3e358a9a166b59a6432e2a54e029b5c8cb26c61a169788f2dcda6b54cf423eaf2ce1625e898a0a26ce6b26c4192f35adc89acca892f10e7fa6ae62afd))))
(br 126
(br 143
(k 7 10 0x2448285b92f3d48acc3f84ccbd3d27b0544abc829134bd6527a25c9ba4c1512b90979289727d7627d6e5145c890a269745d772559a3441c19705a283d957655ca3b153fab45ca428e88ea429741eaa48d072a31d0ee91a0e0d72f0ee81a2f134852eb9928bb2ac8eabc8bae62a9d)
(k 7 11 0x35996af2cc978feb915e6590a3aab45c95e10eb92acaf4d842ae4a1abd1e65a74479965988f32d3abb167579435c8b95985b95e758591522a4951542a5c215034bab4455253baac0ab3bd0e2aaf4e8971969f2cc1ed5e27c8765a7577131255c956215130af3ac86160eb21494cb5d897a6447ab45588f5c99627f211732f57a762b07))
(br 130
(k 7 13 0x1ac8fa02b923e12e63a3b1f35865cf512ab02151235c4c449731f0fe5cb2e7a23e7f8eadc5b89f12ef31724fa3cb78fa0e2dc1f67a9f65aec45d722e5498d9695268632d312e60e54c57972514fa7b11e57b0c619363e9254a51d5163e0754bd4c7b4293d4fcc74854557899659ac99a761f50a41d5e27d431673b658b947445d53a1d163e7f808b332c2027b4b93e6589725e8b5cc7deead)
(br 86
(br 138
(br 101
(k 5 9 0xea9506b39a6426642af1069f0b90ba3cabd324d85d26d3e08fd04eab74a9ee7f)
(k 7 11 0x227250754aa2630def430b9478754ac1c2747f928f7a1cec368a1a0e6b638f73f85ba26751fc89bde76851321d49923d6e22ca1a36979ac4853bb29ed2e0d74123a7f558971fc89b1c2b8c73d93f2546c4b85d1d58f2f4dc7c15b92a5e9d09926c8f5ca8a979d6421ad8e2cc4793a4c9aca19438f8998391b0f73b92974feaf))
(k 6 9 0x2545786b6587f4ac0447ccb4aa742ccaf32cd62151f4a89da8ab347e4223c596631f09b3bccc3d8754dd431731f4b8af839fd3b25))
(k 7 9 0x26e768f41c23c995cc7c12e7b90e7f5ca144792544c43a5eb94c854e625ccbcfe11f25075479330790abc4392f5789f1dc87558875c8b912f5d956873686b1e48710e3baac3a93243ae4fe21c43aacaf11d5797255c0420e7b57aa642cb))))))
(br 91
(br 102
(br 76
(br 143
(br 68
(k 6 9 0x3d45d9232ec9408d35a568a4bc8d27e4a5a49f27aa2aed557aca43a91a22e16157909a43b9968d799295a47f0fe8d42d762552532d3f351ea6583ba35e60ef2532d3f05)
(k 7 10 0x2fc8f0bb22ef3a0aa626b1d54eb66b1260b6bb24d1e2ec7ad055311624c97a9c750b35c8c829050d65dc949a86709a6b0966d8ea56a21730517242c5b1ad2b352261dc9a5c88599c4096c45aa66b4ac74ea4948f1dc338fe3b8d69594b040ee759a81fd514acd44aca57707))
(k 7 11 0x929ea9ba3c23c6b929eabf1f2cb2061ea6b8986b3d60e1ea92ca47c92983d548ca4a2365248e7a6b6589bbd465c647ac1c8ca067a88c93f8e9b4f965cf51e47444cd49523a45e6a9eabc8ca3a226f99eb2c8dbd5f6bb1ea3d4cb9a88e90b1341c94bd4d61f2cb0cb44bd4659eb07aa9210ea7c83f8cf2144cd51d7dc2c32e4a1f2cb8c8214cba29eb290cb35c9626f7))
(br 86
(k 6 10 0x59d149fa464ba8a750b3949234a881a3c9320224e6e8990b405973f039a4c499b63f231268fa5ceb1d1075d8cb7b89727c4baec4a646938f8914841fd0242acc8fa3aa49e42b33f8ea42a0ae60305)
(br 74
(k 7 12 0x12527292c044e4bb1129f8f85dc1cfb0d2226929cc7d033523e359070b71f20e9cbd49f90a9ccf6ca42d072162aac148d3f1f9a8970cb47e8b071071ac14d234fc7d1339304ea2242ecd244c9416e3ec146ca42a634aee3e23d1332e7e23c1e556116ab202f3349021ac0927e9a4d6973ac7e4623c408eb1f60c743486b3ee167b9291354a55f0744c8bbed76f9)
(br 72
(k 6 11 0x890973e47c91382a257e3e4896589715b9ca0a898f88fbdc252698f9ea05f8c9d596bb11b32cea8ea0b0147880a0a7f20a8959a7c1d63e1d50147c8e9f2716591f0eb01478f511a1760a7ac0566ab)
(k 7 9 0x9285dc963e41602ab0fe4985dc7d1e20b01598bf23e7b90580a3c4050b3facd0a494f520b130811d66a496524d43fca42fd060b1f44a7c7c8f907a9ae028d4b8753cc60c743ac2c7a92623f253d4d63d49da67253fc0556b9)))))
(br 86
(br 130
(br 128
(k 6 10 0x57894d1491a4c1c8ab2c578b94287324c85286af8392748c91d0d966b0734995e2450a2bc246928583a3c485159da86246922670717315a086b117a1c54a1a6707a2c7c5163e28a8d6590a3f922b3)
(k 7 13 0x5d9317bb2cb31662bc8aa62cb5dc4c24745246b68d99614b32e8a98972938a93f524a5abccb5dc1c4c86b32dee116cb5d8a1c95491175b2428f20e164a9ad97c2a69222eb66b022906828e916cb49879264930996584aa2665d16c632e42bb578b32b62fa4c2faed220974552335bdc3f521988853f6462cb492ca65d060e45d218aa4d731f))
(br 142
(k 7 11 0x10b47c90ca48f8fb0d71f2527d9238fc4d7615e97196b380d145988f9ac659b4b34c899197291968faee5e1331f89c942be022bd7649a54898236266b548af3c88f24cda15e50cdc80b2c42d4313085a86266d9f90b404cb143130f2638c72f8db1f918809135da3eaf4b9d49492650c90bec5ca524cc4d5e28a63aa44992ab9242638fe2e4da9965897c24a0ae4811132a6a09ae867e8b997a663f15)
(k 7 10 0x13d489215cc7d0113d8fa0240481996f7a6a6444d2f57913618c384848cbc9f1ee35b0d3223e65966f71ee89b0c898cb11665acdee9146ca44c87926616fd2262267bd95861fcc757907143133eccb1f64bd97093a823c6b579548f996b91ee898fb5787365ca47ba26659861ad5e32c6b5cd353315)))
(br 126
(br 74
(k 7 10 0x27d050da17e4660c749c88d1a5e62460a8905d32df24d5053e53e32c4cbd45cc7e3b1508abd532197231223ac1c55932244eb1f9a9137c8ab2268f9d45fa268fa663b0b23a2968f9d6321033515e839968fc151220e0eb1f41eb3350758f81aea71f8cc74d244c8a91234c7d074c8a12bc57943132be43b2df2bb)
(k 7 12 0x48be47ca845f8f335a0a3d49f8a8bf22b070d65fc7d1385a64508f32451d415720b990bcc79c151247c47e6a21c6b47c4cc4deb391137ac761624a8f0d640cf54191f27af547a647a845cd71f32c8bc1e6a8e9077c8f90f98ea4b1789a85768d))
(br 122
(br 70
(br 128
(k 6 9 0x44b2c21c7f4cc1c1fcee418829eea965d0c41c854c91316c83c85526b041e0aa92d8fe4ec83c6e428f26a90899a2a3b1f11226444e8a15642a9358feb3)
(k 7 11 0x48c7d0b0cb2cd22f723683a3e10a284993f8a1639232985859c2d1f0a7c856794a9b137bce43d92e368971526d8f89131c4c9fc2a69a1fd326d85c741b4d22248fa2620d1344889c954d3693f83ca54244d1f16c7f2448391341d1f3596740c8ecfd1e2b33d659b53212983a644750565a26838a99ae3f2510616c6d479070db1335d3552bb))
(k 7 13 0x46d134893e5d13f150a99482891259ca5151b5330b1524f86b20d32f7035967574cc048d93f22616549022a60a113572441f683449fc5367254d0b809346d4ccf423ebb828516469fc95391010a2abc7f31e728994a047ba025d93f0522a1fc80c2c9f448da999e84fd023aca4b09299284dd2f8fd6582a906d305153aae48fa1635863aa4949b5263ed766905d3f880a2a7f6087f10e931f6bb36a663a95))
(k 7 12 0x1770744d1f1761267b2fe02404bb898f31525055e4caec91a2a48a7e3f3d057996bb898af80854aec4babc0b6c1aea2ab98fc74838911224ed414f57244bcc48d722e5831d8f8658cb8fbcdee41c3591f1f32d761fc6b164850215526ba4c1c3f8b941d260b6a92e50a8f12129b455487f48572cb2423068a48935505215c8c18ec7c1fe76429452e4910919ae871d8f8b948454d147f65ace028d)))))
(br 97
(br 122
(br 76
(br 95
(k 6 8 0x80a4c7b9013dd2e42d01839074bcfd8a9d43de2a3f52f3ec4fc6d2e24292ce48b2cf2910680cd60e9d)
(k 7 12 0x2751522a8dc047ba6c80a2a8586720c8f5d860a2a47aecaf2e90b26dee66cdc1dc449f4a14f8809dd5e2e4bb2027b9dd2f130368cd4bcf63646d13948673061646e2afb0834e905486025d820e6a20e52bb6690104f469f6829334a59abb02ecd53ab947833513859d4485133e92966aec3ba424ec055f07))
(k 7 11 0x1571b05da3e367e847aeca12a45d9392ec90c051e63aae0e8d15e6684b9d57e234494ea5fa748db351e17ea90c7559528d1215792f4784790a459d57e9d08f4e942cd83ca412f3917f294e85d9b4ab25c9d5c81e52e9d11eb97e825e267560c7447811e8d5587d235530111ebb8398305))
(br 98
(k 7 11 0xa18cbcc509562fccd4055f0722610a9d5f85095657c1d9a4f44fc4c83b355a2267988dafe4b3d22635ab45795acd3aca423de68392508f92bcd075587913f2956a3441c1dde683a355654880afd13123075789292681a6d1309157c1d5b0508f928af19abb838bb27a25c42a7e265fa85faf9)
(br 102
(k 7 10 0x26e81a3c92a7c47aac4f8928bb9b9f6931073aa0a18275415270147ab42ec89898839fa812264d60e4d5f6994b823481a664a7d92910246cd60ebb47883a0449512995fa8420e815d87ca3c9ac1d3a20282937949ed0756937495132267da0f0b24a898919ac8f8394526f357daed32af)
(br 86
(k 7 13 0x909d43ac4c808af40424d032bd762be027bd35320af83cbd1308d14d849d53640ca189bde53250a1899ee484f744d093a81ac793a92144e523ed13a6abd3315093aae50a3cafa195723c47a841ecf2af9b8754c4c114290c55f628424a9d3d8a12662aaf89c745d83f8eb0350dee08f4995f4380857c04bb898bb2365da4c5dabe0f05)
(k 7 10 0x27c4d9f64dc27ae51e5fa0e931825f85fbe51ea11f24c88f3f88f24a9990abc41c93809770505095f078591341d762bc40ca12ed2e9b1327cafc5f9338b84fa3b150f950aed2f1310628576214bb4797e17699176f957c1d3afd)))))
(br 85
(br 98
(br 124
(k 4 6 0x508a160c4c25c877e84c52f7eabe0ebb)
(br 130
(br 86
(k 5 10 0x3c89b23e4a8383e99a970ea1fd029f2343ea3e3e7711f44d2e4784963e4a626c746c0c8fa0e93)
(k 7 11 0x1073f48391ebb18247c34c4dfa9f0ee1de3e83bcc424699291f79834d760e2248fab2697ea5424a773d982182871e65da3cd20479a541809770720e8fbccfa4948da3f0113ec12025dc1c40e4a83a3ef32eaa41e469808cd2025d9a64a334668d21c54d3cc04bb839130698fa7c83a26bb0f223f354a4d3016089b18f070cd3bc7de68d))
(br 70
(k 7 11 0x242f5226b3a42668791e6cd226669a6932505999b099290911ebb0d21a4ba84c060e137252130747de621223e692ed9b250439a6b284c058335066c95136095a0d21666966c94ad24a31e26c123e7ac1e8e46d2521244e8a668cd34b0428acd8f887335eb078089b10e66c1c41cc166c7de729)
(k 6 10 0x17627603072324660e274cd8fbcc4e99ac12023699a2742bd3abb176cd8389d2eccd6093d20ecd79863c4c3b91ecd5692f0db4d24a26d1f79cf44994d48536ad03ba5c8f23e9356b34eb29))))
(br 102
(br 93
(k 7 10 0x7e9425c95a36a3c08d4fd5d4b40d1ec123648de6264811a480a348b47a5c2662e1ac459253f62f1f4bc4c484713485cd948d7a90e06b7ca544d5254a4f635a655e142252697aa2c4a9355c89550cfd1f07)
(br 128
(k 7 10 0x23cb31ea92b2c196ad3a88f32c65bd492b051b2908d2b4f3099a5c8f3ab063e49c5ca3449e7e7565c741a423cb334ca5821dc9332d5a13347ccba09f43d51e91282751e6609211fd1e4847f65a357305)
(k 7 12 0x2364ac132c2655e0ee8199d820f346932b90229ad1a3ab04828eaad4bc7c1fa778996619c4c923192548e8439f3558c8c18f9d4f56584d5551dc2666aaaa555e7583c2c11b3ce6a26b5b8ea4a776087723e7ab06263cd253d438abe0e09f8fb05253d566166859dc2ab2983abc8c892b04859e70794a1d969d)))
(br 86
(br 130
(k 6 11 0x14341c266b61d6925cc7c3a9674cb2c31e925c94524b430793b9fcc114183b1c90ae63e0fa7f1364cb1d970105c83e8bf570fb6381a5e3ebb20e5d847d073aae5821ac5cc1d2e93)
(k 7 11 0x26485977130911fd7223d768084d8aa23cc7489731f17680d3532254849d44898e8d94c94838c7898ea172770c7a6a845998e5cc7c3f82e9fd8ecb4cc5440d722e4c74d9662ec4558ea1898b3182182754557259a3c9292a49532304ea971153f860c2ceac78f8454fe44d012270b3ab1d971d))
(br 122
(br 78
(k 6 8 0x11313246c1c4744864a89a7d32b31322671307789aa4998eb044a49983875474ee42c85d5c2cd1c90c9d3e12785cd51d4a50ecb)
(k 7 11 0x1821967554c748084591f075dc1459907388b313d8193ebb89889b04b38089f13e3ac2c1fd213ba4f0165a642bd3222a8f8e88ac741418fc1603076391d23b150fd152488da8ac74eb0b6581a52e8f0d24c973075da541fa44a5e3e1b60222421d524b89721cda358ff015990b2170712947616cb63846cfd8fa5c1fb034ba3c4a9123590e47c1d768d))
(br 126
(k 7 12 0x3048392eb905ca5de631d3e891731d1720b94bbcc9f44c1433891838c744d073ac2c24a4884f34a6482ae63e1ac87838b925d0747aec11533c7d074991523e0eaaf83c2d9612f3a93e09b33997234563b1f0754763e83c2d8e13591a2a8f23a82a5c25e3f130ad9a60a4391e25f052a2f957c1d769512e23e978987cabe0e47d0708727c8e9de2b136091f09ad5e3e9f5991f10e8d475969d)
(br 130
(k 7 12 0x1072244cc5412f1f79a0f0112f499e60f647cd30183b1c7993e0dac749b2c4546d25d1e898870d22bcba4c9f60ebb1963ce0e27c4bbcc8392e32d8e18f4722f1d60a4e3e0fe8f11e9320e4bc7c8f87f5243f92f1f8d91f83acc26b434951e1a47f5992626a929dd0725c4ba2f1d8fb041b521938ce3053e14535b050e2e494a4a9ab04fecb8084953260c7d070b96092e83a3d768d)
(k 5 7 0x57aec2be0e13f1f59a643b92f0f9474ef1399b044ca3acb)))))))
(br 79
(br 124
(k 7 9 0x10ab32bc255965f87f42c9da6685a75660cb89a3446d7e2bca18987522698a1d96955dbf42557e0fe4ea15661324a48f4aaed962ec46ccb42ace26cd08d5d8fb44d258d8a1034c4e4a8d24a9d10a89b35822cc8dafc2ce773726e5997f2510a19d1710e3da62bf50850da4a390b2eeaf3d57c4dfac5)
(br 86
(k 5 7 0x82a6e3e126957db04336521fc4dc7e0ac519a33460c9e3e0fb0533602cb)
(k 7 13 0x6593ac111f82b147e8475831f6694d334814158abf19a7e8fd8c8cd19aa18e8fd08d9bb153624acd1256698a9318a66a857e22e8e974bf12e19d1725e3a950f74d85b304448d2fd3dc974ac14948673dd1a3f42dbde0ac520a415ee20af79185099d2e26a82a2439a5582cd8f8c17d82fe3b1f26e808678fb34406464d460a341a5fa958fc1596bb)))
(k 7 10 0x10123b1f0cb80a3e8d23e47dee2fe0247d0711e65a3576a906944a3a105448929ac92a36bf4ec7d722068f12f1f14240d1f4eafd76fd24a25e6a8e897499ee23f354741ae3e41d7e1ed97255c825c8f8f90765cd4359965f91f250973ed079a88ea3cbf2528ea5e4aa15db3447e0a12550890d04f781aed1e4743de3f2520f050f79290724224e0640cd71f82ae47da0e2532509aa9c151d8fb352e3dd8ead))))))))
(br 98
(br 125
(br 99
(br 79
(br 121
(k 6 10 0x24a4fcff110bf2b456a24ae1634f3fc5453cfe2fcb1adc64a5a7e4fc96d3cff1749c2766928441af62a4f62333)
(br 101
(k 6 9 0x226a9044ced5e1f552f9109928c19683ed1cf92173f438929f4496bb3d0f68a9832d2b6764b4ad94ac48c87d2842c506a98a87d4a5f2bd)
(k 7 11 0x409f2bf28c529194a8a55f885588b156852ced474cc52c7d47251625e8bf4b58220d132432556899be4c12b4ce294294babf25ab12b4f642c524f95c6df3b0972b6771f0c62fcf62f52e56ccc529224b4d34751c4456a5aa692d4cd7a27ea10898bcb47ca1327b591708aced4325119a68571fe2b2d4cc1c62a4b58252c7cce14b1f0874f552853d841cec428915ed1c8aa4a3e54988ccc60c7d46d5)))
(br 106
(br 86
(k 5 8 0x14a53522a31120eb5936aba5493d4b5195ea5c4f64a80a269b)
(k 7 13 0x7ca84494d69725a928fa4b4d2a310e59843a5d6221d520ee3784697b354b4ae691179aa5a929354b6328751844a5444a8c8c8872135d519094bac6aa831278485196252d248914b0927e8399ea9968589dca132e4a910c12454650847e6a92d75624cc25d6250cd57b0114a14aa6852d36771924a1134d96c5c5ea7614234cce9e14b4944c5546f3))
(br 94
(k 6 9 0x9726c4d92e39a445c90648a8c4b93651c1c295462268095d364f43c95c8d20f0b12d50ce6b14bab49da8e8095a2460e28f297cb2c45c4acb5275790716246c5546f3)
(br 88
(k 7 11 0xc132c92982a30f60d34713b8cc9546465154949da8c5991143d1d968325a9292d4f6221133d4b494a5b0742911495464945196643cf421d6683cb5969112d6083ec9443cb597010fa4a51a2350e2355d9284fe4a4fe52af232a39e820e215133f3f99eaf22a83982a396bcc196252cb9e83b95c88a527b92a45661bc9124a37a95464ec4467650e533d1429d8a53acb42293b1deba2333b90c952ead)
(k 7 10 0x1729b284a910e9115f07304232814392a21283ca51af30bf60860cb54609596895494f707112a348829a544cc999ed0ebf24e9da8e4551199869234d6a37992911184a5222529909c490885cb6321131150e53132ba506261eca0aa69106f1ed5eaea257e15b47d5e8990c955aa5)))))
(br 79
(br 139
(br 81
(br 138
(k 7 11 0x27495aaa9ac912a60d645e844ab55e2a48961d147c949449527d0c17c94f2b5925485747c3fa6e8fabc9344a9415d1f298aa9c501584a5a774953c88cdcca274a93b8889f35523688a9b49147b3c951269)
(k 7 11 0x46c9bc4496c7c4ec4bd8d4728f2d8891925a89325aa92acc4e91246a4a137526528ccb54ac10274d21bd1124d4a5155d3ed1e4af927629452a242cd0a3b97a91232a4841a266a2ccbf929a452b068e0a592b244294520cd23ba24fe0bf1914ac1276a5a25274d))
(br 121
(k 6 8 0x2972d4d4accfc454c12952a49460a7f2d589fc525254067ea6a445d8a52048914ac14a8bb24cb1c7d7f45)
(k 7 13 0x466425fa9447e42c90feb105fd1491a3a3e2c4fe1b5211fd5a15b130a5498ff21338a3cb48997f45252274ad8fc844e94a4dd622955a7f3dc443f9253482565a7f5288d23e4a97ea5a2b049aa5a14b2d192671ecfe2323064a9524a96a3f13081306327c91f3dafe8a1ed1f40522d50e24aa022c64a25a9507d2b64a9a94753e5ab13f92d1554aca501495222b6431b)))
(br 144
(br 101
(k 7 10 0x19258926246173f17a7cc6c9492d1f51213b599fc9eaed924bd0b27a7f10244aedf2871292f67e15b11495662b4274ad6497a551527d8a87f2bc585119e97a5515d2f62a495119e9f5f33727a569250fa94ab54d6494d2b57b27)
(k 7 11 0x549625f8a116275bba5c588a92e8a5968933e8f54ecdc7ca9a57825632973e57a7a85eddc59d9cf90a52f522809934d8d838a168725e2f63e972c661cde221b49d574a0c5499926f90fa5292264d364aa317a14a3a9429794937127ada6ef597854a5c7aaaa27aaaca512126bd5493b64cde221431914a893269a12744a94b107d288a33bb264aad))
(br 124
(br 146
(k 7 10 0x1370da3e93b471664f55258a1451d0e3b8a94988d50b544a97e2fd3a46b044bc7f2ed0e28a871527da38b1163849451627f3ecf66ecb109ae92e97a6614b495364e224b5ac73d9b865a34b12a4c3232448ee5f9a488926a508517e691de762db3b2e2b6a1d4d888b3659f68ea3)
(k 7 11 0x12927b0944d19155149a3a8e5221c3baf666525552aa859ac6c284bf28e9ac12364ec41d1d469b8b114a9ba8d134f6660754ec648e2bd054a16e687a2a673d97c442543ba8c51cd47da389ecbc33ca419e520d27f1b4671f66b47438a6ca66ecb2120715e864d15339ecbe2210e51c9c518a12f50f338a84a99651ceca6cbc2f9454ac9e32d5))
(br 154
(br 81
(k 7 10 0x1a566912a443911a69e6891662fd124555263046e32bd4b899c6d11598bd2224657ab3588b10876aacc51e234d44d545989116669a39e625c1a50665d1c9e9ea44cde224de4a2f46917a5f19489a6ca442d1f2f92a42529465621f42da0d522365f24aa696ca38759b95c2da1c4a97e2f99d12a5)
(k 7 12 0x4a50eb109548af4122b35ed544382f523555f89fa1c9faf5295888710e4bafc4dd479484b4da1b4fb4743ac4f7110895f93f0cea5534a2224a1254bf318b1244a95e897a2497aa42ec83449531524b0925e1ec36cbe8f190bd5d925a3c6d0ed512a2ed0e21c95939094466ef31121a459a452a1aabb2845d9668111242e7e59a450e2f4438b33e9fc21eaa1f4879f9b44b51b17b27598439b4bd9fa4562cb))
(br 94
(k 7 11 0x12d25b1b26627b459689797c4432d451969196a5f1927a968cb9b84ac6cf399c544b5115354628e4b50b1b354516529692d9ba4ecb598914448da9a2669798622a32122c632d54b84a4da99c6c54962d524ef31624a8589b50ecb11b648851c48892e7d54a8e2b490a3a1c9797933267158d899c6d2f5688ac6c11e228daa497c65aa44493c55e6153452265885db250e6d24e3b90b43a45973f)
(br 159
(k 7 9 0xd50b1928851ddaa2c62251cd5439ec21442b550e254b194c6c3552a4b5295886d125649fc910feb143b2c32e7a28f1192a261963ec9432e533d1824cdaa65cb44ce5af358851cf711176f31063d8b65d9154451b99b550ea9)
(k 7 9 0x5352923628e873dc44c10a3c565214b4792836b269a4cd3729a9ed1e22a30a35149194a4a534a6ca64e1b47d58b2c9b9372fca3a68b109d939eccb06d528b13ea8e7628c7f2663fa144292551d3749d96889b50ed5)))))))
(br 94
(br 75
(br 106
(k 6 11 0x5096251d248bcdc84a5450887549095888ba1d462c428e3279aaa0c548f2ad11525f193caec49c9fcd63301097cb55247d2d4d61291)
(k 7 10 0x1734740485a5e0a72d4f494c1d6229b1ba7a445f9458b8c33b8b295d062cd1723e634892d80a8c90a2ea98a32fe764dca99214a5ea754ecf24f44dc83498c72f083498c70b548909cc9d91996a45621063c98c589dc42d2f319273f45c0e6919ea5a24283a2d4d42ad))
(br 67
(br 106
(k 6 10 0x3b996a313659915232aabe5468322e28e2a1664e94251cd6330112a4e9194d52d0d6419362fc544d4be38c1cf954aec2eccb8399e91)
(k 7 12 0x3244bd4a3e52abb27aa7a4426cda4059e599337c84da5ec9166918882567ac91199ea52a7a460e85027aa2ccdf297b262227a99b260e3e48aa7ac922b018d8a527af91355c87ccdcef0709eb25f2b3a3a8c3689797d76404c9192a3c1c51d92f95190b22a968b91e4919a9297cd1c48a5566cb))
(br 103
(k 6 10 0x9b2fcb112264a031b1662452625a5566a2fcb125652913250b070854d9260ee4192b354b55ef30911e6a949854bcd0127e8ba4536d5)
(k 7 10 0xc95289eb25f259a8c909460f2915289128d66ad28a5189fc9c4ac5d4af30954d88528cd6254c33b84a9ac2568a54e6a9ec7cde1ac359749aa5e2b6a60d6ad3ce7e4749c1c2b5221e6952455e525172cd0711541de695166915184d5ab011338392d8bbcd360e2ad0b13ba2ef307156a94f91177995a48c1d26bf))))
(br 124
(br 100
(k 7 10 0xd5214889331fdaa4f4929fd0ab309d4f5aabb08d9fd66cb0556228932e2a14759a349d928a39dcb314759b2e7aa310a09592a1566cf26e8d99628ca911a4e89d519de4a55d214bc9088d2747d92c1ccb13a59a8e7aaf)
(k 7 10 0x284a509290f3d548cd52a4c1ab3d54842cf4358eecd5881c53588b354a9710e142c32957e304b130c58b34eea30d532d6644459b2ca5355460cd528cd58c444ea7a5994ad54b8b32c4d5678a51629715e67866a5d628532c25d66d50af2cd4a10eb319a7758a8eaa83222948934264a24c334c6976089761849a5c4f53a27aa92752665a1daabb))
(br 89
(br 100
(k 7 10 0x22f1307b235960ae811eca52768ba355b21127468892449da36422362ea322283b3c3d53d42a0e11b2907d9ec859645ca9484175533d888429967d19680844a8e2e8d08532cfb3d9288aa7b271159dccc9e8a9998953f88d51c95aa87)
(br 106
(k 6 9 0xb112acf0929b5522241e4ae4664b4751a1c8b92e2a454c44f524acb43aec0fab14d8b14b92a10ea31dc43a269b468bf4ec045897ead)
(k 7 14 0x51d0ea310e334439475f99b113d8af21d469110943aec11cf644894c5c14c9b95c839bd132157ab4222875184468ea36591128c4b8cd2328da0f2d4f4a3c950e85216a3b2d2221c21e4aa30cd4bb049da8ecb808928ee9124292822623219d89112d37b362e9756ac4469624b60210e58887224f6918884d56325252255559aa14469c60ecf)))
(br 84
(br 103
(k 6 11 0x1252129fcf43552e43cb44b5358381ccee318b19fcf62210e4acb5aa91183010919e89f9ed36c924a21e2a09b6aa543d91b465256aa1c1747b43afe6af3)
(br 67
(k 7 10 0x125122368fb1109183a7e850278bf2d4960e1f62aa312d24497aee0e5192d12957c944e93f96c45e6a512504d9ee233d9f9113cca38a888a433d13d276221ad5f2583b2448907455e626f150be92c1d7606b545772d28a51977158b89124a4cde69b13a16e7a1b4488da3f96aee7ed5)
(k 7 12 0x3cc839e620e97c8441e427556ca490917358bb110f68390765a020939fcb5e6b10ee2b490a762a07b92a6c9ea460ec90c98389520f3f45de6a522e41c819a88bbce2226d62244bb24a33bcc28d2228b250f72d799771752afc28e528887a89f9aca32fe5a7504ac1ca396a454a44430c913b848cb62ea3305621d445e5a912b5aa97)))
(k 7 13 0x2ee0ea5196b13248099219eaf29441922b12ee220c942cdc29576649c60e14abf0ba33512af7982ed7ea52c5824a48a91952992af5691326a968914bac413b350a57997648cb6924d44d92f2d8cafdaa3041225dca60e4642bd1b297983ccf646ca582a512548907429820852457e57cb5e6b13243264a29e33d362ed7e2951349968bb0d22ed4b2d8cb552b17)))))))
(br 97
(br 131
(br 94
(br 71
(k 7 11 0x5789b5da04aaa0237936910bb408404d72348c6444d5a4f576379e4a394753602b91213cc40942bb0f291ad89b1230b2ee6e1dc4664281246020ea558a385c0499956f35ccd48d976f92429aa2621572159359e55a488b9799210d7371214089acccf25f1c47cc4d773f)
(k 6 9 0x2450146c85a8c2a6a3808a322a28e335379a6c54c27c2c56ce280c6d262b699a6ef30d540c0536bf0de46d2621693244d62b685a44eeaf00ee435b3b95b0ef0b26d2246d0b2acd58097697))
(br 124
(k 7 11 0xa309723d464d57e484ada17579e89723dfaa10bf8da1693071ad8fd929194861623c8989abc5593d2ae2229a55c451e484276b72514792bf4ad92355cf55ec9044c440a66d18e7a205faa14b9111252e66aa119a50a051ebb)
(k 7 13 0xab1014dafc808c94d97621556970ee2acd6af1ea2c65a42c9b48913253212c4499eb058084dbd442d567764824d4701136f312224e031709b488934b6032167885a5d212441259fa6a45e5a49ab9132ed0122eada2856a2493909054f45da172d20aad489ad5e24a750f685c0412599a6f114dbcc54c519d68e4b44dd34b12060256c844dc5d7ea9)))
(br 137
(br 79
(k 7 11 0x5351725d3f3e45f8f9338f94bc6c418972997e1569745d0a1478ca94c908550be4cefd0bf10a20cea5ed1e36105339ee895d9210cf370eaf714b4cc8d33c5c54af536d51213386785956284c90cea94dab4469174289992f1b42cab4485ea448ba148890a895fa8c20a94a25763d4a1908449a4a1215f23e47c97b0b2ac50a06285f25eaee8e26c88aee6e8f)
(br 94
(k 6 7 0x46536ad1223e506af13645d06bf1723e67a98a5227f0b26c88aee6e8f29a2e8bb2462246d0a45d4622e831369110248aedfa97)
(br 84
(k 5 8 0x4e9227b13a48b542864248ab4226ce7ca7e2262e83088a2e7b56afc648c945d4697)
(k 7 11 0x9b489762bc449fd5b1107b57b54325194bbf43555a4bc9b9ed5e5f84454d44a52ad22294aed1e2ecc908f5dc4464bf52e2b4bf2223244daedfa9714a294aba3882a2529568569126f20a94a6d768f36c0c5894a1fa97508972255e15e3f5428f14a2528f509291fa6345c8957a0e8e156851fa88a06972bd9211741abc28450a05fa971034e942444a140a3d76f9))))
(br 95
(br 128
(k 6 8 0x52cf346c568a16aa7c4a6360cf8ccdc2062b1779aa433d159b9278591599891455177988accd2d0a9ad88120c8f34cc636bd)
(br 122
(k 5 8 0x4a47ea168d8a54184551e7956af420d5aa92663566e28a99c44fd858216b75725c5ed1e369f)
(br 155
(k 6 8 0x4443b97ad517aa30a5c45524457a9106742d1e42d466aa7c8b85351e6b8191542d7aad0a3a5ab64fa2e2942b4a535d6cada6e0608f35936a514647b3d7af3)
(br 173
(k 6 10 0x9116c569ab21222275e656aa46a9fa23cd53f5064fbe44093e569577992535435ab64f030a16a898a524845b9ad5c9484288533a445b9ad1e362955710a27daa7ea5e5e214ad15a4fb564ebd)
(k 7 11 0x49a8f1b42c4d8a3d363619e16a511e6a9fa79b3c4fbe452e5e28ecf8d8d52b6174f09749c773dd7a4a433e97358bd0cb59271e66a9fb17a585ea4c0cea525d7a354fd7cd1e360675ed1d2f0d55ed3e168313626a53e529f252a909fa3be63725)))))
(br 155
(br 122
(k 6 8 0x2424a6061023ca3c2a62a206329b5eab41e48f90847ab49f146a910233cd65189733cf2bd8cb549489b1aca3548ad1728f28d7b11)
(k 7 11 0xf92f4549f27b1524f89f5eab49e95a5e82750254abcd615ef92a454ab44baf4f2d53cc6a8bd5d83f8bd7ba7d5a2f428d7acf0bd295ee9f79a6c3555a07956bcd027c8bb4f851ab4f30f251c2c48828a4479568a533de66b06a9e67a88aed7a8f0af6a9e633cad3cd523cc5db553e4544659ef311534a128cb557b01))
(k 7 11 0x14732449cd624ef32b5562aca395b1b7a8ab2471b1730580af4799aa7e95a3ddf25485d10248ab4f30cf7995af75e87c99e33eae770d52f576971763559f170bd5690325ebd79bde9e15abd7a89727c1de461dc35642978d867a467749c6aa5c93a463566af7a1af4568cf548ad1224b8fed55e8d52b4569aaa11e6569aabda7c5e029b)))))
(br 132
(br 131
(br 124
(k 5 7 0x4f5174951b12588a7a2959a5eaec51d1a4945ec9e7ac9)
(br 99
(k 6 8 0x25a9e9ec9b32c6a865cb5624d57b012b64d87b32d621ec9b32daa575562ac9b32d7aad13d9793512fae8bf9aabcf624d962c496a54294bd4a92f46d741ed2f4a89ea4a6b46cd556f3)
(br 94
(k 7 11 0x1e6a78c94dcb9254b2a94bba5cb42b28d2c45d936d59b8f31748509721d76d54ad142555b32e8a0ad8ca226b26c64c6c64b2e7b53236297373a834a8cb11421568f349625d2ca548c61a51e58a14d58088d3546a91e5193665cdde623c44542599fc4b91e6a9e4659336aa1d7735)
(k 7 11 0x67956451aabb19e4954a6abcc6a9015887540451bcd9f371568d86b26c34aade62c602355768716224b1b678d52aaab32e0210ed55dacc2b48d8a880a366a4ce5a6682c4fa56c543ecd45f8b19186496359998bf1ac64a6e972d548d5135529926ad7447e2a404f32ee6a8d14acd03392ebb469295054a24460bcd6248c692c48d0e242d2d922669b2ec579374b6acb52b17))))
(br 128
(br 94
(k 6 8 0x133acc6c5fbcc2b4859db2cd516250d372fde650c58d24246873dcff5365cb459885918872cd23a188f2fc4d9965f96d377988b8a7a3c9b91a45ab35)
(br 99
(k 6 8 0x2b447c7d17f2d608a156891d74929832d2b596b124a8fa462fd2248c659f5621371f2bc48b2d5ad5)
(k 7 13 0x2b42ad5a4552d60866a5a8765ac44a95a5651a48d3b19e439f4ad58b5403bd5d7ec132d621365fc9426d1af317ed5162cb4f813655d43439b48d1f5820da3ea1d96b112a10eb13e91ad559cd446cf31e656ac4798af56b262a1664da86b1234f39a8b1246af0b12b4bb8f8b14d8ad5fa7c4a8b13e91a28d4556acdab17)))
(br 143
(br 94
(br 106
(k 6 8 0x8313b36a3ca2ac465867d253147a4433cb326e97c2ccba2846e9265ab62a79047c54b325cf225c9bcc522bb)
(k 7 13 0x41c2c9b10b4b99e2e49159a2a122b38299222a9eaccc951864c550b1b059a7c48a3e9227cbb08f4f977498a8a323cbb1665dd4e7b1111e598b107e338af2f4d8792340da911e693052687b963492930515359cf45988d2c53618eb155d0c5d8c94dcbcbe1929b25ebb1931b42d06ad0c94783696737253274f848ab58ecb))
(br 99
(k 7 12 0x4f4418ab0a527e77292c64a5253d88a8c5589b4fb048289dd7459a4411325306ba9f58b2cad889276a919655676b1235060f64d9962c4a332cbf85d7465cb5221073b26c9693baeb2d3ed507588a0a20a88d251a20cb31ec599492ccbeab42c44922cb588832cd0b12e56d7e09b3b419667b26c3d8894fb2daa24aa4882a4489599ecab26d4aad)
(br 129
(k 7 13 0x3052532cad33c33446ab64aa512560894a7d964f49ea4a6d56ac433e7a07b48a94ab2ec48a7e4a28e5b1314953e6d60893a7d960e29f1fc6d262a4a949e8b3a4ac55b0509b20a9f6584d92f051054f9054bc955ac913717665cbe4a2c4b30b12ccee7d17659a34b8ab4cfa28a530412e95b08972b47baee932333e5ad5)
(br 139
(k 7 11 0xab12929459ac65a828ada1b0415b494ee0a13e8d04da7e9614b499d89f99ab62b1115e5f83066e774f8af2cc48a7c4fa8c25e866d1668d13e2ccf6ad9d84f967550b159ab45492ac94d8a917eb311a96a5576d5)
(k 7 10 0x15705222414f75699e8d20a929055690533622a513b5199619f25444cb4892520acb305114f8b4c447b92eab0ee4b9437bc155ab10ee4b8305465f9633b09744c153e5d83c97e58cec3b8b14bc155ad5)))))
(br 140
(br 106
(k 7 12 0x166858a295224819154f98e2769f59ac42ce8e67823cb3a3a5467ac4b65198e10eb313665a7c4793665bccdaa90b331cf228b0322eb3196c75895954ab415a45d4737a28b328e6a2b48310e9b06b20c6e20c9b51cdc5d93e1b48363b2d52137a2841b3e5b6b12626a834b9e562bd)
(br 94
(k 6 9 0x27c8326c6393e27e16bf1354790b1b05d2153e5db2c2769bb3c4faa697c56c213ecb09f3dd1e5f96d3742bcc244b1968a9d6d3748c58acc2f8794189f31d9659c56b2ad)
(k 7 9 0x175252363364aa30a927d1e2a49f4d8349b45d5fa5af313e3cc2850e9f4d8799b47d5fb0459946175e61e72d608a4accc7568ad25b0309156b1d961972f1e66598e59cf47999660cb6ca1360cd9dc9566a3097cb48db353ec111b31cb3aab2e6ab1)))
(k 7 13 0xd52c41de9e56cfa669059ea7c13d43a44ad2462b676aba4e9ba7d621129f2b5aa64acc6a8b3246af5899248d2f49c66a7a94cdd3f030ad978ad445054f8f34ec4893e79a249da5e414fa96d3cad91579cf448ab56213e79aa427e9e2ba9f3cd12b112fad9eead6ab1c588b14f858a7c4d8b13bb24f73e9372ec0ff3b3eb267af9)))))
(br 139
(br 131
(br 93
(k 7 12 0x2f44694a6aa543564648d05112cd44cd53dacc296827c9aa26a3e696a5354f66b08d5e9aa9b1f2294d52852a1aa955e8509f3211730514acd998bd26c7c92a508d55e9ae462acbd89a5c4a952184d557852a046aaa6221c4d53e57a1f2c1354bd4d83e6671132457a22d50717caf56687296948d2a09651841f553113d94b7c89b12a8989b25697193e5aabf)
(br 85
(br 121
(k 6 9 0x88d04b1162810b624cda2c50a9512a254a608d1e68a4b6af1f1fceeaf04b6966b5194b17b594a92d49562c7)
(k 7 13 0x4945ec4c96a322c6529515e21d7a4d52512a46c14eeb9222469622c57a225194a58ead0d26687b0d252cf73540857aa4b913a5c8af549a60a47caf2829a9a499a429291fa28d228b1f66ca490ae51a234ad129a2b3562266a31728d0859aac57b0109596851b3c7f9894b4cc89a432510e898854a89551cb457bf6823f4429472d589f2c9))
(br 77
(br 100
(k 6 9 0x4ac944a4de4a454c96aeaf2863f50522a9599a971f151999337c87d54c44989fa262692362abd14629833cfaa915a81b88812f4fe0dea30d28513337b552b2d)
(k 7 12 0x4948528cd524a6a93347dfab11fa44e321be52bd2322357a465aa2f562ad14d21502244c12e43eaa60a166792e529469252b5622742068aad6a8a5cd41f487349625d534852b4d55ec043552a5882a622254a996ac50e09d8fded571626a92a548a95eccd7ef3))
(br 141
(k 7 12 0x579465894a54c94b90b0bf6429aa52968a52e64a952c24a894a564a4945e9622f4b194a56aa912b235552949292a64aad20a9491528325589aa1525ccc5295ec042f4854383f9524acb44aaf45ea1d4628cb11465894c96a544aaf52e24a6b101358a3599fd5ec9)
(k 7 12 0xb114c354b14bafc495626a8b133cad96844a4622b305496267a252231c813555a80abc2b4a95899e3b8cf49901354cf1f25357888a3ea521c409528fabc2952a7ca4d7e294a12f4a922244d0158992284489932d67895245012fc64a0248b3d7aa315a1195e9f2bf33e6e2a4f34a8b1232bd80a4c9b896b552a14a58a25222f4d55692d6486ac845e9ab3526b2380abcd74b)))))
(br 137
(br 106
(br 77
(k 7 11 0x5dcb5112844fe2244443a8eaa5d843a8c4fa3603494644f976f90674fb2491a621527cc9454cb5317b931809310a3549932d2f4a4c44f9999bc31d66569193e57a3dcad1ee43a330151857b244f99301468f924b491f3450f97bd56227d)
(br 93
(k 6 9 0x27c07f194388324a98a767ca1d7f5715223235a1d4a4f99c2a4b34393e27c9d16654ab55e204911229f0b634a557e7b)
(k 7 11 0x18e2245ea0d0e146875988fa8c875f8670f9225314650aa34f829a7c21c9f2fa8c1ee5f4385294d3e8909fa1d068085328d3f191f251d334393ebf2dcec15283439015982cd3a445fa8914b191527ca32851fa56a853e27c53633372330147d5e284246222249f2d6f751d2452e9a7ec645195e0faa37bbe57e7b)))
(br 126
(br 100
(k 5 7 0x2cc59ac451936f91f2af09b2ad6210a8926df2971254450a5687ca6cce0ca4495b3b2ad469f)
(k 7 12 0xbb2b4f915a5d81a62349176b90f6a3c66ca2bc44a8f49a088327699aedf2a5242122a38c8b92eca3464d224226e66832edf2bd1f2167554883da0cbfa395ab115596a220d2a30998f6bf34c4692524524b657d0451ac4968afa08a3a4c1499a423047b28c519773da9693114483da94bd0ce3d93b51ac43daec9fd1e3226f190f615e509ee4292d1c0a5449374988ccdf29f))
(br 146
(k 7 14 0x1f4bfa39ec46b04224bf9da8c51c638897ba3e9f518bf15e2bcbf4893e2cd5a6f47cf6464bf0f6c106f59ab57628cbb06d235829f18e4fab536a518227d46152a32ccbf0a33e99a5fa7c59ab4f63e460a7cad4dac447ca8a3e9b5189b0674da7d5ac913e4287b4493f32536112235369f6086b518b12cc1f52946b1c50a7d5aab)
(br 136
(k 7 13 0x2c55b49163193e44a55a8ca7c1536d0bf2249f3d95b490f62b5561521ee92694f9934d99c14568ad5d856acc5f88e2ed122ecf78ca04a93d844ab5564644089159d5444ab5622b57a2b428d668964897136ad129aaa32c1156266c14d99c554c19d956a314d5451225254a96da22529aa87f2ecf78c9ed3f2d)
(k 6 10 0x40e630509f9482b55640c694fcc60a234bb05fd5d76a52c4528ac96c6958a0a23652136448e333136a5a6a7e5ac1)))))
(br 143
(br 77
(br 121
(k 5 8 0x234d5033aee6e9f28c3f66e4b4fd4555eb113e4ebdc574fd4b582294d52f6622762abf)
(br 126
(k 6 11 0x13b484b313b6793e33c9f8289f1a57a4ed192e562277196ad548297a4a54a46451ca562ad0674f833d4d3b465aabb0b36a85299cab8cf054f89f205622f546c9)
(k 7 13 0xc90f25295964c542f8959689d5d95a808b116252a0aada1b04589764b48d4f8a5518a52c55a41521046c567625c7791a8d93250bb9985d9922eca5a4cce0a9289f09a54ab44693ebb15522546c98ac449988095ab3275219da9612252a76865152d8c89727d922752120290d2ca9a46bb15a5daa448d439aa5b1916650e2a98b24de554a50de679e427ccebb03cab68b19131828b390b24fad5)))
(br 93
(k 6 8 0x14aad3f4578a52327b4bb5441482b54f6354fe2f4d54b87b9ed3eb3081888ad126c124a7ea227b1114fbcd4a3cc599ec3d93e4bc65aabf)
(br 85
(k 7 11 0x22a32646414b1324cd56c940faa332444ab62b1113e808ad404fa5c90127d9ac115a46482a2491ca53e12eb11469f64bf4113453f55e518fd30515589296683cc8d1511a64cc5eef313b4f88d19a9f60899a769f7e82f99b334ec828b166d0d5ab3)
(br 157
(br 61
(k 6 10 0x404ad0a49735d2b5622fcad52c9417e4f85556c554a2759f11105529192e48aa0c4893eb358bf44f95e569011129f0f2ad59898ab48a9f57e548ad3f632d5)
(k 7 10 0x1598a85cc562220cb31225ca8c519a49f7eaf45682b62b1111a56c95460ba51a7dfac915e2bcbf4c4cf418409929727d662cc1a62a98a0d46d519e27d8222a234ceaf0ce9f6a89f22a6790629abcb37e85f8fd4fa32a52ba669fab109f4497e54a32d50776a8779289f7eb25465b))
(k 5 7 0x17e4fb04294ad27e2b1119e2957e304a54fbf44f9192a55e2bc57b3d061fa96c657ed5)))))
(br 128
(br 95
(k 5 6 0x26a81182cf0936095ab11e6bd13a48855244f23054d13a5ecc4d251632d5)
(br 89
(k 7 11 0x9b1195884da35933b1924149d8a2d950ab110a4d95ec92f686ad0cda1869828ab26c3e8d25699b3b58b0467846a8cad6497a495622c59a1829b1dcad8289f17a27d627711a4a53eadb3c6c9d84e9473b3b87d4d84d9544d91b3b9627d3c87716282a6cd21dc484fa9b0a357ab59250ca29455894d90cee32d5)
(k 7 12 0xad3cc2be9627ca30bd51b3e765db544091a82851d359e3cca32b59228c9da4ac12b56210b151eef30c98aab57a147310a32c4d233cf32303b9f562569355ebdc3e99f1915e4ab25aa32492ac4bd145326761629fa497ad51925e9866e162a31025096264ab44693b58b04648bb4f9627bbcc4082b4b1a49f4ee4288150b548a90a569157986399e7b9a5196aaf69e9b)))
(br 95
(br 121
(k 6 9 0x52cf7294d4bd07ba3976d51294d44d94f5dc945da9737a6a942952a2ee5a2966a1ec4f90ebb26e6ec112d5297a2edab31)
(k 7 12 0x52e6a0cf51d2c295472d418b2a8c52cf6294bd28e9f51cb5459bc444a95a255374f825a95aba9576c11223a8ad1764fb0496a8a90982a19ed4a304ad589451455db044fa8df32505897b4b968bb07ba5d1e6e50c126a3528a37c99f4b94bf428cd24ed4a4ec9f26e98aeea205b2ed0e0d32d2b4f609f3ed152d41cec41830935534fa7b9bd2e8ed5))
(br 89
(k 7 11 0xd50f628ebd2c458b3d461621f4a551d1dab3b0f73d89da94b12f5462c5fa9112a0b74f928fd354c1ab89099b473dcf6125a39833b51a7c5592350d6214a28daa58cecaba388314b257bab44a8ad5297a17a81c85aabb)
(k 7 11 0x4fbe5fa568b128eaf27daa1517ea8af95199f3b0d53e68e5782968e7b4f8a367d2c7e97a21ca512e579edaabb29693aa2496522c5e6569251625ebcc5354aad7b827d76c104fa94b192ab45297a27cad5899efd0b133c9f2eea2d51fa5d8fe294bd2c5eef3a78f3176679866e9b)))))))
(br 146
(br 124
(br 100
(k 7 11 0x23c9f0635793e6709f428692bd1206f5dd1e7a21536871032987eabc1f6361ad5685448fd215034da5c2ac3fcee2a81842bf41aca68d2ba35cf50e1dd3dab8b12e44d93e9e9f66e13d43acc1f51ea91722cc7757829acc7743a8c7e93b2766921d1a1627f10a54c4d1b3ea7e8ecb04a9523ec6d665193127a7d55831cfd2327e5068f1b578559373f27a089559f69b338889b2344aa1d9707)
(br 93
(k 7 12 0x9f3546aacc3f4d2275aa274fd52afc4d8fd37823d526f558672fc9b17e1fa89234ce4d94c1fb3b339526f4f81d53e6713ef70de876ac4c4495211a34d1c174d528e8d44a1d3ecb0ce2bca62bcbf0ce5f9854a2bc5793a52985ab07)
(br 79
(br 101
(k 7 10 0x554fe872de46ccf570751b54244c9ec8d12c72ae2258e6f0aa34a62611452db139e88da76897e91319ca14683051a6723622626989850e28d1b0ce54c4cd34707f5986721c7722a9ecdd5e518a34851b0a71324251a3689ace8e2275d15d475493715d9e95c1d66f5b22656c579dd1d627d)
(k 7 11 0x31d37368a531d377ea6c2c4d52a94a34acc4f49d9d829d1e36bf1213dc9da8d664ed1b5f93b26c81afd5228ca3bf5627d11e9ea3214a34acc34aad124ed7e0cec70ce2351ef74d8690a94796c2fdee7b11eab26cde0c752b04295fab1069999eeab10a3f8a13058e2c5ee9b13a588fd1b542bf298f714626d5269156549628528e4dabcfb13))
(k 7 12 0x2942c4d55791f130f628c930fa1f5faaf8dc1c93a269d87d294b18dafc639522a47d1723ea8d62cb08f8c97e19f270af59c4cf618ed50c72cd465fac45997e519451f5aa1f4fd5894b199d82997ea50fab18d863a84b32a41fb3b24d723eac596284cf0faa519613b7ba8c4db2cfa23665a1ccf05d24d7226cb331cfb3b7eac6aa83))))
(br 99
(br 101
(br 106
(k 5 8 0x3eac456a4691464838f6589662469b0fa8d569e4368fa5989f56a242266d2b522a9)
(k 7 14 0xb3a24ad2a50504a94e8a284a91e64f95a898884a89b27cfaa982879cc428e79d05123ccf27d46aac428f32b512548ab1fa8710e9512a44a7c932a88712a55146214751b53e27b294a94e8a2268ca468381e47f6351cf39e95b3ceba6d29294a343789da527b59ab52212afd23448acc574da7ea8c91a0e935c890a2490879c1d2ab915679aa42b6274920f350f3404ad9189383c14fab1))
(br 85
(k 7 9 0x10713e56c4c7982aa6d3e2849b2255b11079c1c7993e7d54c144bde61e4a12255aa50a53c8ad222f344847d13a0a242831fa49e6793ea342b6261e73f8389f3cc4b912ad2a9072cc908da1e7294a94e8a2b42155b131e690a6b072ccfab1)
(br 77
(k 5 7 0xb924475404185821f4a11e55aa514248912206579ec873c891224439e4fad5)
(k 7 10 0x354569e6818ad57a9456907a99e6b1162465aa79a0e930ad11148accaf8383f56277162ad1622c5262c55f070af6a93516d2158879a4caf52afc20a9158881ab54a2b5aab3ad9ec6a9620fa56c54d5162cf41858ab49f1465683ec64892b5aa83898a3146b107d518f6d514a28c7b58a441edaa28c48a3e7b58ab5660894f844ab4968fa56c64f6a509f608911ed5ab107b1f5122b45895a7d8cb557f3b))))
(br 129
(br 100
(k 6 9 0x9b2cc5883dd6e4337089197235891f909dc55b3c5693b2631f4d889a0b3165882c7cee56d1f938a6a52cb9ba7c2450a7e83d8d75b5688290591b54598eefd0773d8b30dea94d8b14852f55ab63e97)
(br 79
(br 123
(k 6 9 0x2c51314d2cd365f9a4828f319b499a81ee7711056dc6de9fd3626890ada4a7a898faa915b9b87b26cf3528ab3cd6319)
(k 7 14 0xb12fc6aa0a58b2c589aa163492623eaa60a15ab194c7c4ed7e4c596071486d254a333b2324487d54d342ed7f29898d54d44c6922627d54c14298ad4f48a38ca63e6711b5f8ab2ee2617655a24a94a63e971aa3057e0a982d6d962949e99a2c4cda487d54cd63f27152948334b1ad9ec294ad3ea6c4d9aabb09b58bce322a4d51e694ac59737))
(br 88
(k 6 10 0x59a14d5014cda831dd2e599ec2b6773db2c2953659856cda935f8243054a63e9117e1eeb64d84d9bc9348929529b44d922b34bab414a6114a7d4d8cb112939dd5e678931eea533d7ef3)
(br 106
(k 6 12 0x15e15a5517625d5e1ed5a911e6499f45fa94f226c82966773dc52afcd34917656852ab5668915e599e612e9d5d92124d5a2ecad3cd4b1919615e7b32c368ea9b13665a455a49c4dbdde63dd76a9)
(k 7 11 0x66a267bc445d95a3ac143dcbb2b60a3dc973acbc9388fc14ee23e53596f37b9a45d9e68d0f61667b235222bcbf79b3c5f87b5d84651e913ccad2fe4e26eaf0ad55a3c9b0f341833e768dd951e2ecf34dafcce17e912324d97ebb2528fab52e0f6912ec36ab42a5365fbcdeea5)))))
(br 89
(br 100
(br 144
(k 7 11 0xa0c7c2465b4723e246223bccc2448d438f62349139889244ee11b01354f33b1076591214659276494689dc7caf10e9db2cf26f1125c8d5057a260f2d528fd19647d073d8ff2d489849d8ee4d9aa276af5691128e55d479eabe262365713b3793e55a5c5583c83c8c35d2ea3e76778f8af26711153506371f8388f21c2b661578fe48a7d967d)
(k 7 11 0x97294ad25a89196b10fa1eccb449134284b9f55a5916241e0b5d0794da7a25b338395a12e43c4ca9c14b13eaa49687d42899cb60e41d969508d8aa0a416461f49d94d0e4f6ae03494d1a3e95b1ba393d9393b2544689756ac425e7637861489723ecf451cee3f52f058f8a311a3eb2c9728e4b88725cfb3d1461f50a28d2e9b1454bab62749))
(br 106
(k 6 11 0x176876585db2e6a890a527c52a1e265893d4a93d0fb1b9a88729465ac643190659f68e0fab111b3e8b61467d65a253e25c32cf2448d2875d8cb28a3d94a7907d32d3e4bac55b4919656889a1d76a9)
(br 88
(br 86
(k 6 10 0x8532c65d7407b82c6d3b2accb44a33210794b848a5cbf1f62225cf74287b20b1b0a349cf73b0f73eaac3ea6cee27d9749)
(k 7 11 0xcf1527b23633e76a30a343b2c9d829a1e3615c870facf51883a3229a1c9aa92524c2414fabf1493eb3cf61ee41e8e8765a441f4972548d6091b4b44da323bced4641d3542851a1d970107d88829a366d255822531b1222254a3eced460ab66d24405494d4a7294286926a1bd12cd08e144ee43a52910a394c77a49f5969f))
(br 82
(k 7 11 0x13b46c2be323dd7e7b13b141a3c6c8f9ed124d4a30f72fe6a7b8c9270bf3dd1c2be370713b18e3641d212fcf71f29a4446c7b8c87f2448da8c51a6e939ee5b2363dabd129f0873dc22466a4622bf3d8549ec267353dafc4ce228783aec464a491b4143d8df3b90a241bd1f909e55ead)
(k 6 9 0x2e54110e2a535479a41a4cd949054d5215ca344860a1ef490973e9413cc851aad09b11365913888cb829f51241488bdc9a8cda4b04d29f0f65252240491828911075cc051acf)))))
(br 84
(br 62
(br 88
(k 5 10 0x83abca320ecb14b3514a899969f1075793e2221544f3b95e2ebccc14d8771e7071e6a3a7d973f)
(k 7 11 0xbf26cd265c145d8cb9793fa087726c47c1c4da0f3f3483b93669242cb4f847aec9fbcc4da2665a7e22ab13f82b3c4d5535f8a32a6bf418bf20eaf5d8f741d3f0bf3495f2f10e5797f53798bf26caf4fa940b69b8299615b1105b4392f3d89899cb42ad2e4cd0f112ae48abccb8387726c9e87b27d3623e7b3ba3c4f84fc7d2ead23e21c8f888ee57c1c838338ef5b51d1f28f133db2e42c9))
(br 144
(k 7 9 0x14a6797627c775587b2c4d511e52a7d371f0cf3d8b1558b12b488b2537070b13b8a55f84da8c8294a64a3cad8f84a922b112a48b25973b087296221928f1aa870ce9f2d907136d52b55e354b132444a7d9713)
(k 7 10 0xcf2944d9969fa69749391f41e666d09b2fd079385fa942229b79c1e669d0cf3dcf632556163012334f4d8ad3548c8bb2ae7a4d95b118983b9ecaf088ccd924b5e6ab1116491179a6e0e2c448c1c6abdd973f)))
(br 79
(br 144
(br 100
(k 6 8 0x6747c24e6f33a6c1ee6e2b67b4dabc11e7ececab8f9dc4c52a18531469312632d176308aa6744851488a3a3e4dd4729b3d5d9ec8f9315368e19d1bada24facb)
(k 7 12 0x3548a85326cad8991565ac426abf26c1c94d426a8bf4ec9dc4ccb0f65187d24536898cd245965958c64141b488fad9dcfa8993651ca39f4ad87da3c44a3ab7056584dd273dc679da371f0dea087b2ee231326d4a2b6554a53f6d31f28e569462ae231310e8a86693f3eced05adb2d6289))
(k 6 16 0x1dcbf26c91982590b130636cb11a16d9a2ad3a0da668ab2ec8a1565794a5da346d334b62acbb23cbf4ec141e6bf4ec6ed2414829625d95ba3c6d9689196998a3b2cbf8dca46595b32e3719))
(k 7 10 0x41d7741196448cb283075cc14224b982b3c41ca0bf4f22ecbf24c51a0eaf449412ed72a50b2294595da32d51225c8ab33d05464b97e9aa24596b1087898ab838a3354cf1568f8f89d9074dac4a323e83aacee1565da1d96c9)))))))
(br 62
(br 153
(br 131
(k 7 12 0x14a58ae4c91622c41dd2ec92acea19e55bcc43956bb0ee58c066a1722c4ef2d3d4588bb3cd564f593119faa45592d64a6a20ad51aabb326a22c59ab3101549723ccbb26296a22c99f84b9014daa4b91664f5114db26a61364392ea91464b556b90ad4fe5ac93aaf44c515a9a6a16242d7aa311254aacbe4144ab5455bcea22248592e405564daa4b93ab1c53622246bd0979ec4592f9)
(br 137
(br 99
(k 5 8 0x29b05454f9105295ea2a57aad1627cb0485936a48ea0ce455312fa8c3f90e33a6e762f5f2d5)
(k 7 11 0x25cf72628a9ee192ad4ba7c4ecde5e9564f835511a3cec4f97d0e445eeb30ab4b864a14649aaf54450e2e42e2c99ec455223c1ad927bab44fb544392e4f87b92e8f64c457b3f1ea25d7a2c44b93ec97e8b111e4bb24ab2f42ac56b252e66acc3257a9f888b316679325ab21043acd0610ab327a7ea3c7ea5d920d53f6628527b110f725e226aaf53ef9))
(br 143
(br 99
(k 4 6 0x11525ead30417e59d24f640536d5)
(k 7 13 0x7bafde6a52c479b3c889aa349113545f448938eef30be25d071154a7c294c98d9fa6a83252f1b19255c455244446d05569fa162528eb4917e228907788aa4c94fc84979aa7b8f7318972fc648a533a6ea615b1b193110c94d956f33b869236295e6136a525e22a923688b253ebd20a13f119d8ad404889fa9f1fac93b846af42ecde64b54355768da7c6095a2b51a4faad2e1053d8c955c45eeb3))
(k 7 11 0x5ea3c6a84f8d5438bd4bc16368aa6c2c5822f48720a778d93b2f5aab30c922a8daf4c7a18a90c988af66e1aac71465693ebd09f8884fab57aa95f8ad27cc90f254992831aa85a2a13e3557664a1e3612e89064a5d27ada7c55992f788d248d97a649216ac0566f5))))
(br 167
(br 143
(br 99
(k 6 10 0x25e7ececbd0754d8ad9db54529aa63041ced464db3c3f60a27755146fd588c12c4b3112ad6a94a7b09b5689b6a9057e8bd2c4892a5969f0aab2d3e41e0212dacac41e643414155aab)
(br 129
(k 6 9 0x98cbc4c5966a983350894f8cf47d1c27e0a172fd589926a9dc3259660855a3e5e0ab98c15e66abdc156ad3f60a214ad5e8909312db2d82ab4fd64882d24c9465aa97)
(br 94
(k 7 11 0x9e9479692d4ee0b1b0c67b847aac9b3b93ef325a25cf782cbc5163255e0a9889f25c3ca8e2ad52624667a1aa97a5c7f13665a8e2a26cbb32e5a2eccba2d4c3b85d20aad4b8f725e5e3dd962168f8390725c4bacc408973cc65ab2121626c4b91f0b2ee0e27cbb7988f27d96524859365dc65ab35)
(k 7 11 0x3f4d50fd649056aa5cf70c13ccee2e4a35296210b80c1cf3679073556632cd50eef34fcd42e54a5887518daa3559220ea52c4c95484d603072b4b114b559fac9354ee20ea52c4838f76595a4ec977eb244bb55661aa9727655a0acb09db25aa7e9dd3f21))))
(br 140
(br 94
(k 7 12 0x4bc9f3e45ca8e5da02405374d17e4b90e4fa144d89f5290b5f8bf28e80d3636a314a217012ed1e42cb12450b0708da8c9ba98c7978855889b2ed3ef306331e5e0c68f8589b4f8b328c9b27d62ad12a23d5a2b4f3518974089f28c36a6d62d5)
(br 106
(k 6 9 0x13f353e45896648d3529685cdcef4916631c9f588c7348b12b456accef3b0ad6391308740a0d66f529a10258cf54d9d89b91867a94b1276a3a7cf313b4baee6a4f45dbf44f97f4d1365dbce6f03)
(k 7 10 0x31d562ed3ef3156c118e1ec598f3639a65a1eeb331dea51d0b18279bde0651cf73d5070c7968f781bcc2175731e06c19aa9418e4fa167a18f3b1474fc0dfa20e609d4f3969073066ab116252852bf50608558bf53ef9)))
(br 137
(k 7 12 0x6390397c143d549598cb196568cb80c8d8e2a2b95648dd257a10a5e87f31d969f7cc5482941528b340caca0ac75881a69b490f756d657a25c4b9eeb320215643b2def3f40d932d27aa3864962859f2bd838156c727d5ab11624faf45350e51d3ec907f5353ef9658505125c9f2a5087638cb4fac427d9625e06c97e93b1f33d0873cbd46390e21cf227a59a1ca3a7d927cb2c31d467caf5ab21)
(br 131
(k 7 12 0x1567f63b2cf5042d1e4398f019a8f9a2af44066b2d156043d9e022a4b93267b315e9f31b19e529622ed6632c58c042a55623596f3638a32ec519e4a9a1658879b1e5ea911e519e6b95ec54a3a025296251d922c4ab05dcf54764a1d96224a9294d57a95b51c46aec51d5b2ee5e5888725e16a928e23e02b911a97a16c93e57b21)
(k 7 11 0x2cccb42c31d4a15956cbc54b2d7b15105528b36a84f50eb3648a492facc542ecacab4f2548cb64cc57b1b07b93f056591b3f54a46c56863cbc9f54b2d7a15a52887599e5ab211525ea6e0b19a8cb82aa41dde622a9b6a83fc14518da8765af40eb492f5aa41596c79181aa879894d11f0596af63612ebd1627a97ad50bd3547f7b842d926aa3cee4382c5053baa45d8fec94f87f63b2e4301)))))
(br 124
(k 6 10 0x1aa831fa6a84dbf4d557897a36894c50a4847ecbe22111214fd44c2d4765a7c4445991e6a997219e8af2cc9b15e59cf5fac9222658af2424859615e599572188cf465bf59307)
(br 99
(k 7 12 0x1970b14952c5435458b2e47012021aa58b2c2a5566a96301046aac9365bce2a0be112ab65ab47590865ab4f326a96c0647071824f889568fd196609fa8715b05196609fa09f85b2d5b3b5881a4a92163fa25969f404524f23d42f8fecb44ab55648c4ee4279225ab131061630183844a7c82c048090ab16598220a79113448f2b1112a55691527679225ab1f)
(br 89
(br 144
(k 6 10 0x558c99dc443b8ab4bc6c7e8b111e56b2456aae22192892b5963241e57e9ea1dab131fa22479568fd529aaf51626a95647c65cf59307)
(k 7 12 0x6a8cd416370109193a5a2c5058dc1c8da5a65a22354fd44536156975692d7a92d83c4c4b53b8a851c2e4e4564648c234b1658919e5ab1516266a0b1b809153f42b4d58ac8d1b2ce4b9ef2d898608ab658cf8dcb41dcad2f856a226a9b4589fc2955a4fa8e7715276968978dc163f4917e488ab4153e5d893c45ea33c6aaee0e0eeb141c8a9233cb560335))
(k 7 12 0x3546a9e4b93247e8c96ac4c5d8ea5c993070b18f8f53483ce922fc44d50f32ad6988b2c8891165bd512197133d465865ab48a865aaed3118f82bd57110fd4394755b2e26891fa6a8ab5690b51d964ecab8fb26429f0b944626444cb414858b1a29232d8383aa94ab33c65a7c55aecf309b65c045d96211ebb3cd015591167c1e6a27b11156cb13d8895b1f057aed56588579973d64c1e42a9))))))
(br 55
(br 153
(br 131
(br 124
(k 3 4 0xcd294b917a4f622c9)
(k 7 13 0x1925c9d4cd095222b97987a8d3052c602404ad0ee359362ace226daa569d642484324b13b9732d192f527b119faa42c59a1a4cd2c4d58091354592b31525c8b980855936ad15623536c99f86b1722548d64a6ea6152518909216aa44c94b9ac58aac588c9234b13567e324b9a9a6ceabd16228c48aa57a2b4f35281c5112e54a51bccad3d86ac046a94aad0a551926758582255aa5095809a556c7))
(br 137
(k 7 11 0x1fa973dc9f0c97e8b9336223f4d543acc5e9ee3245caf5fa0b32a5764da1daa1929717264af47a8879eaa6233f1ee12eb327e7a1569f7a864acc9f2f5fa21c4d9d5ab21025c876493e8510ebd7e8bd6a80854bae5924fcf622f917e7c8a32f4a52ac2fe1655a7e2217a910f53c912a556829a5f1d4f951c2daac7)
(br 143
(k 7 11 0xbf1dcf50f779a740cd82d5d826a860c1482c9c3060af7798cd20a2a5ee4b97c6694a8388a7c7e9aa27a56c4412e754db55520ead50a97a9222b4a93254a66c44fd4fc8427d5625d763f4d5067a9bd46a9732114a6788d4bb2536bd0c13548299256c464e444609fa2b49f88aac6a8b1568d564a6c6aaed2eb3)
(k 6 9 0x1373f4557a63d0c4be424557a4d454c853e1114895aa563afc485aa858fd8a866c9c355764f9929715a64d0e22b3242354f38a8b11155eb548abce9e31e8701))))
(br 137
(br 99
(k 6 9 0x3f454b2c1ad461129f7e95aa52224b496a149e97596225fa2528532d5ab1057cc52f4b4d628cad27c2b4a9a6a4596d5196225fa2541a596894f907808811e452a255aab)
(k 7 11 0xb944443996889aaab86ad5e5a4b5fa1fb312227e901aba0f2d9facc112a57e879325aa2bd1116223d92cb0c61d55e4f50ed554883a9456ac443b545790e25cbe9db256612e7bcec7aaac1fcab448ab64bf4d519aa3b2d3f210bb7e95620c6595e43aedaa08765c54fd27a448d5112fd41d5e3f53d65c8421c9eabdab3164890a623368ecb25f1129ad517ea38894bbf53ef9))
(br 131
(k 7 10 0x912e4c909d79a024467e27a912da65b2432daaad90aa419e4b5630b48e023f52164accad8b1858b1658ab1aa29556711217ad6c6a956cb568af28c1c5264492aab798ab9ea659b4548b194ab4559632d80b1c90a5215e65c8592f9)
(k 7 11 0x88a2acb19721027d1256aad96c7060996325fb15243119da46294c985acc146b331c63c8e162c4ab31c2fd5263bcc5998ed50852354711a87598b15498ecb8ac04798ab33e160a9c151254bcc3051155c2d3e1dc9755c336872d051c567727222a1cd56610b1eb5b4fab47bb2cd51920a5b6ced123342255a64ced661573d54c46431f))))
(br 124
(k 6 10 0x4c42249fa48871429f55642166bb069449369f98bf41fb559d88529ac10876493e52bf69221c4da7d7b150c927dfa6a82aa7ccd88cf4518b94459227b112f57707)
(br 99
(k 7 11 0x60a2248c7c6089141623133d46a89f244a1a691341d1a47c6ac4d075e8c123e89c46926911a4855a41d7a304f31eaada49e4468ad5289da3f156a852c7c56c1c6a93e55c4e22890f35296244d1f3cc4dc1d7ab9)
(br 94
(k 7 11 0x4393e5997f1b09b4f97ef317ed522213efd13ead4d8fd444ad3556610e79236695fbd426d7e3f83cd9e9b2acee24479136c925e429fab94b88d88326de67e9a47e8a588b253f1f0d53f9114f89f09fa4a14a4992ad4b8b34553f1931113e59a8c9fa2a909ea4d84fd257efd3550f1317e1ab012ed0e25c5da1cf225c870871dd367564855a5c8094254c3baac9b3aa1d7307)
(br 89
(k 7 11 0x10141c41e033519a2262656c4446834a4622cf2220cda4c44d213b88c7c889faf54f8fd41d7656a94304ad96a2224460a227ea7c44692ad8fa0eb11217a8f5448872ec5f90f0134b543d62a968f544e223f49ec447ea233ba492d3542b52f1340642c9)
(k 6 9 0x2031b41c52962fd3545f9ea334a52362fde626cbf888bb4045fd2582690cd5f87b9a5565d94a898f8ad3f5110a57e8a5888fd1fa55c46267aa2489b26429f))))))))))))
(br 122
(br 94
(br 125
(br 103
(k 7 13 0x15730d1d4fc9b987212965f9864863a8f15398a6a2453394863cc529071a48c9a9cce2a26a53e529102666950d65293888d30d32bb90c1c5145fc463e244bb8c8bb3262a1724a97f4b8e85d8b99bc1e42b719a4651d4ab042969fa0cbb8c8a10a9a84b3a7cce3ad5)
(br 93
(br 144
(k 7 11 0x21c4bacc4ba844bab41164fcde2a5984bb0e7e8f142b70b343894a7ead142994b93d4c56f1b0b31664fcfd0e5b811e5baa6c3159bb2c21cf22645b90f4f32d1a2669fc5535047a86b36513753d3f4790e4bca4d24dd3f106971299fa3d8707)
(k 7 11 0x237290b78f85bd4e373125221c4aade3a10ecb5262b3704ca1c564db0746448c6e624dc9721c2466e8f32d1b12e4789b43c1e533f11f6a91d65852d2ccd888ac99b1f838cb11e95166508a927a99659b456e7a66859a1d964aa46373522a9f982598ce1e4cd24e0e1aa79264609aa95222a4c4ccd4b91135445c1c4c8996aacd0e35444c8747c44898974ac6d3f33))
(br 78
(br 142
(k 5 8 0x1668f28ccb1524b966d513345a64389aa2fd326091f27b155bd4c94a366596e88849add3321)
(k 7 12 0x23ccb354c11725199641c8ca4294a3ce217259a3ca310ecb8882dcd44392e65967554c854c444bc65aa8310b4ca422365ba0f1f42c599965ca666a4bc59c6c59b2ca38bf32eab07948a52169790b4bcba4bd97071475face2220f494c5aa910834c9821e6224cdaa1c499147389331b3545992e2f8e3115f825e43c466a93c2c2cc55969f))
(br 73
(k 7 12 0xb9099354888b78cc2c5b90738ca57e5c85bcc51916f2965a441ab3f4b9721326aa457e65d1c8fa2228b1f8c8bf28e2a122af25e5213222d72a50832e65e9741c88c5497a0e30c4b8db2faaca642ad2929aa3e8da42165351831f8883aaa31f8c8a6a22569b45095a971218894d525478da965216e1e51e51c445192b1b32cc18aa7c36a368a833a7e662642657e972966a4bc88c56431d)
(k 6 10 0x5f996a9324b90bf32c9fa489f25e7f2f29a536922930717e4fc4667151334f6a69ac7412f3f97a6b1909f8885bd344fc45075f831c8783a8c5193ea96595b29)))))
(br 97
(br 95
(br 103
(k 5 8 0x42c47883a2d32485aa42d5348501475473722a1367520e421aa4cd6e3b33)
(k 7 12 0x11ea511e45c1c47a0628cfd9aa5c13256c54a5a38a5147159b90b099adc6d2e45445ccd0b252a9c6e0e931262950642d1b47827e2b113566e2e426a8345a6485b552e0719087194ce485aa64e5168383a744b92125daa4c423d0256d3190a5e3644d154844a61622b534d9351435b242899a517332ce26c408da9320ea71b83c044f9392731314a88ccd43518a1a2d5a485aaf7))
(br 77
(br 123
(k 6 9 0x12f1524452f3fab44ba222863ad512e3e8ee27cfec10ee99a8c3543fb04a64dd3351c4c88a264d6323549ab06023048ca529ccfc94b1d5b43)
(k 7 10 0x1151830133c0eea380a5c4565ec72021829d18301182bb4b860c058f1322a22cc1808995d92167888aec142d590b3c90c042028b4cc54ba4546092f012024bb3d4737047ce53a242ab87722e668f1292732199b1e023049ea36486664cd574fe268f5d80a33ace4bb90ccc486025dc8d9f07))
(br 92
(k 6 12 0x22d4628d8e20d2f1309363850a2d9f071078d916236559173348ca5c844593735cfe2a24c9c89ca74ad9fc4c9ca6b0785890cdd076784993a55917074d6028f)
(br 86
(k 7 12 0x12f4848a8c18091504c9ae97010f251c2c2351190aee6e8f13e2329cc2d0126f154a51e23294a73230608f28f264ff152728a983013b897a7294c2d016389f0d67f14650c63a84be35a2def1306b498609323c8a344cb30b0a3409824cc043c8b2bb47894a2c45c2d8f07)
(k 7 10 0x97242cf12167b54454cf4044e94b4059e8b0d6354f251c2c6693f2972188aee6e8f18e56d9e2528da43393a88b25c8f5d90b27e4fe17292a663c5466c6cad9762ee372141891cd433cbb23d339a8ab63c86030717640460a7e83a744fcda60a0ebb478819d4479169d1164fd064fd1ebb4b88b12e419d4419ad8f13)))))
(br 153
(br 89
(br 123
(k 6 9 0xb5a2c89c2c525225c99213e8e984c951822d226493f5b4cc4423e57458572acd609b42cfe5727cc2ad22223f358087d0fa80a863ac1)
(br 131
(k 7 10 0x3243fc04478fe0f27d2650ebb13a679210fa972267f5d83fa1e02a112e4e89d55888a52618589723c875db341759e455554e61611a858ae254d2cf4895a2646a9a48f2924ab3c875d89926b0b246d507f43d4e028b)
(br 67
(k 6 9 0x304d513251913608a107f9ca0444e7269265ab0110b7e943518509331d6ab3c255824751b6a8d51324da3e26bb)
(k 7 12 0x4caec45a76268f2fc1aa609329f23d3a23c9ca8cd567c9c4049f3f81a49f51ce5113f4404d24fb0425916994e899679dc42d46264c95687d608996a8c927c568951a5826ac050b3f8a49013351334b04d5116994e89111a7926a8283ed6e4289a64254fe444f244cfac1088d24f24cb5447d1337a3d7697))))
(br 95
(br 103
(k 6 11 0x4790620d470b10720f39a9a3a9b013a3ace64294c1cd20d24ca527ed5494ce61622339143216a88f2847ba8e3a8b)
(br 78
(k 6 10 0x41d466ad4c8da7c418ee4f89b24e0e444528632860f392629f51883d4c9f6a9849ca2225dfa6a9494d42e8911d672693560e8b2b68a8d5989076685ca0c9127d1699)
(k 7 12 0x5243ea94a9a93151423e8a92b51707236568696a85b42ca9a6c8b8390b12f1b0994bb549a9aa15a91284a9264489325095269a9c1cd70113e22d5a47451a7e2218c9f6a90b2b4adc454af723646d3e28cbe28cad1749f8a8439ee4f9e47b9324fa44c75288dd6c6a95a4ccbd2e23645ab44066a264b9a9974858c7485535082b4d70b45ce60e93)))
(br 77
(br 131
(k 7 11 0x9faeca99324a97622b5367b246391a6a8991f6a7010c94067e33ea6455291a52f153519642958f1f308912a417622c93e9d454e7254959227291119cd4c63cbc8d27269308aa8ef2117680cfc80d4d32a10d214329264ba4895a54c484d23f51a486a6cf9c88988f908964399e6910e8d246d55d84ca1c3486d22ac143d4c91b56028b)
(br 137
(k 6 10 0x1150a9609ab010bb27d4a608c711e9f8ad245c9524749f52a2b2108aab48abf52f24231e2a9f356aa5643251147aec2a4b947a74f78e88f13e8eab45663ac1356033f)
(br 143
(k 7 10 0xc1979ab552223063aa52ae4bc674f897b04d54458f530ce3b87d1fa771fa8b4b8a5638c10c180a3c19c998e8c14fa95ef350fdad94a679010d54b94a67ce4d23dc9f548569fa610c725e5e8b5c87ba951533d3321)
(k 7 11 0x117154e48d8cf8ecd4455928084aa0a9721e3b3f101146cf8e856d942b48b649762ac725e9cbdc54d8254d217e84b9ee8d08b9cb54456427ba7e222d69ea1caca542991ef703099c9919ed511533942c14386145498b3d47530a93e8fd2d6d519ea3296444d5b5a3d160c3113f42752e67b543699e9950c863b37))))
(br 92
(k 7 11 0x45a169728c4381ae2aa363822d5a42d214c9ad2f1308a95a8b6381854620d333509120d4622d5a1268a9072f4cc852e1323f4ce8b67c7c8d956455162024d6728b8f89ad1cb28cfa98752766b391330150c1c8d9569f84d61635a5d324547ba9480c1c4ea5c7ba0e3dc80c1cfeab33d168f)
(br 86
(br 71
(k 5 7 0x405151bc404c62ecde8b142488f72ecf24bd52122bb4cc84359161bd773f)
(k 7 12 0xab0590ee7d1bc8b8387d1dc8b89815d4313035a2cdf0703b917593c9521072f4cc7e420a9324ea3242fd662a50e031308b2ca6b37c1e7e9708da0c4c953218f8770ee750c12f8a6f789a7c55897a5cab358793251642c17cfeab0ee1fcbe8b22a5590b4b852652491e4c9459ae2607d359470b06b242753eaac244244726b202a1949293ca2e0ec7))
(br 144
(k 7 10 0x678cf5193f113f44b88b67b5445a3c9ca367e89f14a67ce62225ccf6a88327c4baec3552f014cc7c4f84fd6d2e52a2b132b294932a393a2442ea0c20d2e22cab2fce5262b6489068b679354a4a92aa9a9a499132d580841b3c45a3d7707)
(k 7 11 0x27c8ab3cc71165d91b31ccf4186a982c735c7c4193d4560220d1567888a2a456026b1119ca028b63c1c88a3617759898a393e41d135dc56c21826ad6529066a0d014b91341d76992c88b354aa92980c1d8f3f04e6227ea2cbb1824c84b9ac8f9ca54266b65d94a67a0c6a855bdd83018f9392ec595619c976952d2ada364a61623ccf5da0cacc060f35)))))))
(br 76
(br 174
(br 91
(br 128
(k 6 8 0x48c8ea7a98c6c8e95a41c9da4715659fc46e0e1a57e1066959a8c4164689a3e44e7e4c51d466369126e2cca9b2e4627e7641c21cc51f2ce3721)
(br 138
(k 7 11 0x1134bcbf4c49d8bf32e5e2fc9532e62430559781fe6f0b06d4988332cff2f5693e44ca9b2d764bd4317e47a87378ed845f89523d7623d9222c35a4c5da3c7f568cf242bb1721ad967f41d2c2b65e4be7626e6b2ccbf0649ad163fae4358fe325165da542e4fe5da0ea71f)
(k 7 11 0x1194749793f8ebdc28a989ae5e2ee3b1f23e989394bc17e9165d36324be224fe3b0b2428e9137b889a6f1d4d432e468ecc6162729b93941afc48d5f9ca5490a3a4be72b912f90a6247673798f98442e2612c22e3e1dc7185a4438a7d7e25f1f1ee22e3f1d5c82ce324be630b65a7441e428da3e2ce2246c8f996f7978f70e2bb4f841d9659c46173d)))
(br 102
(k 5 7 0x973dccf1ee4e90b839392a685c649dc859ebf13e7b83ea7d76cb)
(br 69
(br 143
(k 6 8 0x13b3948c5f9ee0d2bf83d4c9ba22185157e861276731d13647849ab52e5fcbc33c975989d20e67a457f0b17e3dd369f)
(k 7 11 0x89c7459c8441e46246cb2cd0790cf48c90720ed5909378eb3c97a468992315b19a191d27491cf51e2271d59bdc465315f9314d5670b1431ad7227d965f91d5986927d1d11e5f8f765cbcde13741d76691ef2f0f733e6f1d1ee9f4dc5420ebf8a94323ccb41cfe0d643c8d1d46491c1d223dc8acdd072cd4627c91b2c6789b0fe3599e8f91966d50a3c4d236ac1e4301))
(k 7 12 0x47c47def2f42c5999e445217b9318585997e4a9733513e2b4b94b99e59c863e612464b92144440c9543c6c43b55663559f3d25e56ccf4c57e44c90a0cb95991b48d214c5969d26e85823dee4bab4c9978bf44d3732c4dd7632cf74dcfe9b4fc5435646147398fa2a8d91533cb312e59a362627f65a7c9192e6795b59b564301))))
(br 167
(br 93
(k 7 10 0x15344cfeb727e4b8cf45c1c6699e0c239cfd535ba0c4067e4f820f21809a59e8f020dab214b8a991a6b2a6835b86f2351ead06320c4767e1f643134b88dcec83a367d242899139eb550eb307f20c8e923a99ac2b6424acc44f4da8aa3d6e02dcfd03478fa6d30494a6a6aa7645acd0ecb)
(br 103
(k 7 9 0x6b23e8b1034592124301456a66906b8fa0e2768322ac959a344850628e0246435c7d7e48566d50b7a591f23cbf2cd171d13d334a34188728e0223eb726a8f5c8a2b549abf445879476a681ce57e1dc5197eb714648a3a873dd670b)
(br 78
(k 7 10 0x1068710b41a5c8588d42e0247c45a168f8eadc38a02529030d7214b92f4862abf1222dc9f2448ea7a94a72598993b4189710b22e3ab75cacc5f8913dd1e202459b4c14387bacc9ca7e8aaae90c043b91e3dd66915b8b31c417f1d25f3585a528a9653ecb)
(br 63
(k 7 13 0x11e8986322c8f44dee096b78ac744b89fa5cb78aa0c41a2620d138aa7c184554b83bcfd53608a336c0497847cbe3a4d61625c4ba0eb780890a5cb711b0132454d215bc762ab9047643018d86a92e7640e164f820e3a1851b1511d90907a9c0480aa70b5bab43353e1456e305ee2ae90adc5bc1cc1121459b6020f7a9a8c9f2528ea8a476420db61a9ade2acb)
(k 6 11 0x22abf1215092145a5c6088aae5462351d90adc25c8aa2d7e165964551d23acb42d6635481c745b92c22ccb2de3a6a8919798d5308b2de3a8a93594c2cd6f7)))))
(br 103
(k 6 9 0x6aa1622e868f11a6aa6c6a880d9e16b313141e461069d406322cc4dcdd078ad4c2fe522ccbf8cc0c80959405664dd535f86b22c80c8e0e40480cecb34dc2ed0191c1dab21)
(br 93
(k 7 9 0x27e90a5c21d2a091486368780d9c909213dd1e48d31262c11679186ac8676b343823e3a8acfc16d1e35c8d6ecb25228e9fa7b1b0d59ec8e430722a23c918e8cb9188332e160878ea322de2acb22a9ba98a116e83107456968f16e4551e4fb2c47915439154fa6e4337)
(br 78
(k 6 10 0x6b20c85a028f08322e72839019895b4c6062448327c22e0f013de42bf17e042e3a6d2ca1d6e4c53e48d312b29e90b9889ea46973f2972147b2c809224f93b4188327645c04de244404e6b74ecb2b3)
(k 7 12 0xaf0da48a3cbf2dc5b9314e57f5316e23cbf36a2a28ed52fcb3a1cb75985bd4c9eb560f2108b50a862dc876589f4d91311665cf454e2b43598972dc9ea6e1114559248cbe868f1665fd4c4b91e4757f032469b8a3c74d589c84d6f7))))))
(br 69
(br 167
(br 143
(k 7 11 0x2cc9aae48eb04ad2864787f31d82166f731d462b294c85355bce48a98e1061931535ae56e6082e58e7f035ae62af756cbc2fcb933833a27211764ec0d2e33d8e2fc89ab4952769ca6ab95bbf467850e52cf48846c857642d0648539808692ec83599394a55a4d485ce57307)
(br 99
(k 5 7 0x2b50732c90a5220f214a6270116e4755a6a97e65bdccf)
(br 154
(k 7 10 0x12f0cf2cdaa65c0c80c1c678658d26ac1d760d5a5c1e03230cf19eb92cd6e60901166f7658cf08f40943016ac6432d761aa479467908f7eae59e355ef1d1aa7e89cca60e0ea8f5c833e72b735494bf57e3550717294bf47bce5670b)
(br 55
(k 5 8 0x2fc679dc59996870cf2ed1e971465f91d4bcd5478177215495b1565bdc4a456973218099f07)
(k 7 12 0x4651d4a4569971517e355064fa748e9924a46156bdc1473941cd5419922cd438eb3c899668391d4a53165aec98a328e85b99719475215d9190c3211671d7b8355072eecb210c1509471d6791d4860216627d9723173374c52f8ad8421e024546592383c04fe28c5cc1c8f0ea3588f23a6b5cadc4753a8aafe160ad2a596b75d8ad11ea5197157b86b20ea116e7e91d6aafd9f4b)))))
(br 143
(br 92
(k 7 10 0x22a8e9c4ad41c638a55b9ee8ec4423c33cd53b48d9e2451d49bf424d4a52e0e0ad474d69323a4447164959569fe2a52cc924231c9d9b62aad7b849bf4ad91cbca1ab69d8a5274d241d239785bd6d4348e3b39)
(k 7 11 0x2dd9e91107272cf519074e9a47909788a0ea90f731d4619ea3489012ec9f608f719f3941c48bf4808c79cb04d22447ba8d52304a30c738bf5929b083405022dd221768f1eea33c89141c5b93b51ce4c13484aadd92b30c7388fd4447bd0c7b98f2f408978e50148943057a1c649cc749cc4448d157b977593c883d1425e5f215488a9fc52e3af740592ad))
(br 89
(k 6 9 0x90a17394d543202989138ecfc1a4d51ab4790cec6790b438bb4b8ad122408d3013256e0d30183901324b72b5ef23)
(br 101
(k 6 10 0x1378eb048ecc4549932341c2b6328ebdc486263549f26ab70d30791c0413ea33484fab4f223a1fcc797ab57227c956485b23a9793e3c8fa1acbb34c847ba8d5315)
(br 95
(k 6 8 0x34a270715215311838932744ec66630b242f725e3dc9f2b4f24742b5272f5c8909c4751ad531508ca3b3751972cf)
(br 77
(k 7 11 0xc931d011aa6498ecf1aa4665ef7028ecacf05727d5af715a60c063259428d826ac04f78e8b92a4c90a9204ae4fab44bcfe51b04349724bd92fd8acdc2e4a98e95a1528f5d847ab48eb04d5809432228f0d28ea8c54b55ef131211ab238085cc84246ca5da026ac8d9f07)
(k 7 10 0x8cbdc466168083cbf52f8a90147cdc638f731d024052218f0b2ec3591ef73c89128d2154c4c4c61680a2a54c1c404f7097b1d5a519015b9ae264560e0d28ec044e5012b51d8992fa1bdc9ba0e8eb3d1eb9)))))))
(br 101
(k 6 8 0x1e48a9392727923ac93fc2c28c559fd1e2a4649fd3f010ab28c48992b38e8b390bdc439151532111b48d1d64a1d3ebb)
(k 7 13 0x2731f44c6788a9fccf8e91d1a4ea808975db046090b1ad2e47d9ed5106858ab8099e5dc1c8d99e1bc8741d7613f0b20ecf3dd4621cc9047947398ebdc43aed8233c13d909e52ebb6aacc25cf733d460a38c90b8eb3daabf04fd64f24751517e22b49519d6161464b92c4767297aadee23685a8c54a7c23cfeab12e6b808476262447990a5c46a3d76ad)))))))
(br 100
(br 129
(br 103
(k 3 4 0x4aa645b8953dd32b3)
(br 123
(k 6 9 0xb706b0d6ab0da2acfe8b8f8534da63cb52989ab42867f459435b98250c534da30add32b3023682b3046a1d672d89898adc3faac4c87fa7ace3acb)
(k 7 11 0x4142b6634f0b7a58a1cb626668992ae5f4119a22682ab4a0a0ab32287b1ac8b2ac66acc579569b2c83fab4ab15a9708b3f922b731d2b2512f116953344b532b98f92922494b35664c49f2dc9565c2c8f9137e8609fb130ce4bc7d360899f532415aa970992a34f8d9290d5929331b1292c9ee26875989941446952a3a53130ce1f4a8a52b3439315ba5596bb)))
(br 99
(br 89
(br 103
(k 6 7 0x8d2a292a548890507da9a560e850fb0d68b4aadc49485d251a2bb4349499a7685d254a1bc37c952aa3)
(k 7 11 0xd54a91356d0525092a560e1168510e956088b568ad255ab330c1354ad0b94f4f6959984694a8713ba1a0e958a89116e83a5295859fc16f251f7071f69da8e2a2563e41cd528e1612a4ecfb46c551f1fa808fa6ac2e7a2172d0ae1473b46c9446830a356e4288b56ca44ed0b9693b92cfe2689050d2ab7286ad226a1c451609560d4447d4388a2e66f7))
(br 77
(k 7 12 0x950ea9d9575d03a9566b28e925291a41cc14a843ae4a5102ad172458a1ab5f6953fc545682ed7456cfe3a2b43eb04d520b538f856984c32824164a7d83861cb46095b332673f89c0452a864ccc212aa52e51624b073e881234b9305f6cf)
(br 92
(k 6 8 0xad22a529d4891ee4962a29445ab4b79f9ac5192a8099e85c1c518975694a0958aab4a514a4ed5b5d45c7c5288aa555a42c44c5546fb)
(k 7 13 0x1fcab0c2619ac50d3355933494d70112a0eb332223acbc999872935c2c7b9561dcf72aa17d161867755a24b225af7404fa1127ba028acb453d162348b20eaaa868961ca414151b0c7d3a8a545ccd251867ba022667585cfcd71324a3e8226768297d162766112e7d044cecbe52a2ebb1f1130ea9585892a8c85a2a9544d12fb))))
(br 89
(br 164
(br 103
(k 6 9 0x2349520a2459a4694a22a1fe0f254aa3c42dfa49533244a58894149466ccc4ac2c33666fb83a144284ecff254aadc41e6622e462dd119d899c1e16a3)
(br 123
(k 5 7 0x3341972d89a227d1961655a16e659b443a8d0a11a2ad5a42cce228b)
(br 93
(k 6 11 0x27c3e99a8f0f61ed1f0711a6088d6aa5c3f4b20a9378c28d2544a9f51e2343eac2956587d255820fb332671103cc948b99c4c164fa37c6daa87)
(br 128
(k 5 9 0x4a84b626ad354da5192315b153fd0435676226c1226d54591306b4bc6c25e3655c1d9b33)
(k 7 11 0x25a2872921c43ceedea31564a8fd5352d46cf4968853682d94725468369bc8b5696f5049dccdfb13097468cb29492a667da150e21421cb7b79259183ed0ab78dd9ca1a670751846c6c65a1c7dadc2355392a664f48d7dc1d2a7f1464b4889f4d59e856ca499cb62635420e854b96e6b2669d8a594a8c969078a8ad94a54ff0b)))))
(br 123
(k 6 8 0x56cad3044758244e22659f43f961164a2a156e1734344e2244d968b13e478bb0b27b226cb25a9ec2c922271110ecb45844e8a4aa2c89b2c1128539c2d6e99)
(br 103
(k 5 7 0x8299a3ed2a8f0929f67a66c448599a43bf443835a2d2ab7)
(br 93
(k 7 11 0x4ca7c2a6268f1f60da1f5524aa3e262529ea3b4f24a88bec469521cc914a92d474db13ab91312d89b2c3e895659824c83fc953d6ac6ece870fa2267d255822374f6a8899bd1e970fe1ed1e2652e07f929f49909192c4c3e8959289566ccc94a4a0ff256abed0f07)
(k 7 10 0x6d4ccfd12b3d12d3f683130b90b28d2950e495073ed2a7f1225c85ba0f2966855cdf4f2dc94c1d2a0fa6a8b74c8d52652b3d25b1315b20e9594b35130b216414952d91322c8291699368a6c4c25c9566c1e6610ba2a64a1a362349983a5c5ad82838998d9968708545885d1532b7358cd0cd99a4a8509b439f44399a8d12582ab40fb1b4396e4cd2583a54ff01)))))
(k 6 11 0x9735c1d133ec4a5f625a6b5bb2c5796e2b47d4d9962dc44eae23a7d2666e83a6c47846a656ecb35c048996e2dcd6116b765bdc1f51e3ec9ea3ad51f50e8389f41cf72dd96bb))))
(br 106
(br 89
(br 128
(br 76
(k 6 10 0xa306daea334549cac86d2757f330778984baeccf3c92a2348ca27454cc4651bb3a266d43cfc4397e4949f23c20d538d9169dafd3a1846d2776713baba5c99a47075d883c8d9f21)
(br 153
(k 7 9 0xad0c643a84292bf4e8876088750964272a4afd3a608bf31c87509a44e8c7828c615a572425259a9746883c14bf09b56b1cf63347d5344ba4f054f83ea850e792265259a25c46d2e3360f49828cd44d0e89)
(k 6 9 0x799dc8412a695bc8c44e7247c9ca7667c8cf247c8fc4d13410b23481aecf194a839087b3a431927e21c6319acf909a5424846321c63c1431cf643c64f210746cdecd06d13a5bb4c153531d1325)))
(br 93
(br 67
(k 7 11 0x12104d69f1930b043349544d822671352a248993d8d84f47e47d3e66254839351611a490d3332b2899b5f6a923a89913496064ce424fc369fb3b0cb495133684d2068d90d1c565214aa27333091b237050da81c4d1251426a614accc89bf440cca3e8a3aaea7c0c9a4ac867a99)
(k 7 11 0x1254ce0a9da745fa42a530447aa44f9054849287d1a64313478832372515b8da261ec839dc857e9929a8295e25482a24a93d8bf52848e9289678246af9e9255fcd489a464f547579335f92367c8533070cd4493524b491254ec844d54966a251a4953f10746cd627a7d5fcd44cd1f0fb3d9284d2bc7dadc853297))
(br 103
(k 6 10 0x7d85992863a2cfb4aa8421d2a2ae4ecf64a992423c91247d21464792254a3ec9d9f7470f3074e9071f48e883986433306190c942948c9e66a4667efb5087724251a1c90c1d3283)
(k 7 12 0x2dc9db1c63ab44a99a81a7c56cee4b93b1e489a089f27631ce4a99281fca39c98df609aafeae51a432504b90ced32018e4f3908b83a7749408834cafc56a5c92a264ba4e1ed1b829329f99a7452913508592653a0979da743ed6e19afb43a244ea650619a31a043d8c67916e4ed029d0b725ac78991966a245fa655b0b))))
(br 99
(br 86
(k 7 10 0x631ec4aa26fb20e6592a89919474f21867daa496d25393a888c1ccb12afb0a6cb5171344c2c8f9034e47f928c32928b1e4a92682fc6b5291f3dce4c21869b2868f9527b3a8a684f96e8b9d94d96c4d1f44bdc536321ed4d13665cfc5664292c1cf24651f44d1301)
(k 7 9 0x3ebdd0111d7b99e80a6c7b93e2441f672f75fa9461996a908999844cee4a4f5137d91330c5b913448eafb858891365fa94226758eb05ee41c4b9254ccc360c74579f60230c9993992c7c80c1c4e51d5bbed9ea1))
(br 129
(br 93
(k 7 11 0x48e428f01be9a4ca3def132722268225c8f4cc7c060c951f3b7b8a093225d87212cf251217ba7a8f9b89f09fab9bc82c944789f55cce55c8f7ba663e9b15a4891f678484fa47e4a795281b4faa524a1bc369f6ae4ddfa9d6088c93d23e4a12f5b33e433b46c90a333709f6092e25d9f1f4cafc569234e892cfc5bc8d2210e9d2b49f44848a2d520da3d9232bcdc3693d9fa1c47bdd32cb)
(k 7 11 0x46d12b706b4c89952afc27c935f8994db04618af2dd9622cc30ad9b91bada64a514f8eb057f0b0f613e8ea6d82116ad14a49521476269b6191f08fab4f66188f45c4c22d5a54b2d6e13b90a8450a648eb04245219c86127532a55fbdc2de3e1228b12a9c8994190b1ad1f48a944a88b929254888b8ea857ecf))
(br 84
(k 7 10 0xf713a85bec4f87b93a9b8eb044cd214e890c4dee23af74d90b226f756b0c122b77bb2c7d907578990de7dcfd1e1328f08e9e4759b9211b5ee9f13d4c91341d1641c9ecfdf6874d9473dc255133dd2251c9dbdc9eadd0790a2c3d93e4f51e990895ba0e9fbed96bb)
(br 144
(br 79
(k 6 8 0x2ec9d90165a747bab45f986a110150c64569862957e32ca55d9e426d862b5963dc9d92e9d5f8809b49d87d4bafc4d67a0f64712d31a3b2d7699)
(br 69
(k 7 10 0xcf13280889a65ee65ab4166021650156adc4c92e8384ecc4568ad4cc1e0256c9d8ad27533317b87ba644edee13bad9656e9d23a4e4a5c059a1a53aa167afc5685f93647a74d20b267a74a50b2ad9c87b93b4bab4f23dccf25d071075f91ecb26c26e89d1d1e23dee4b82cd1d0183ab532bb)
(k 6 9 0x992026599eaf20e4cd3a1433320e998089dcc499295ee1ec9b67afc3dd0133cb23dccf404d2b70fa1847d9c88d19e529847d3c88f11f4053d83abc2fcc2a510e247074db3d32bb)))
(k 6 9 0x17e9d202a11335fb04608a6a4c9d5f88fa36bf236cb5d9e413a795d8a12fe031916e32d76890cb57860a757e2ce954053d23ef71018c87b8f8958dafc8db2d7699))))))
(br 102
(br 89
(br 103
(k 7 10 0x8589cc85f7073f4a4850dfa8b94a450107e9299ac2e724e54114945a4b29488a49231253dcce6b075da028d15628699a4411234c94f69d83850d2348a2d6e14f50d1f45a4547050bb4e8928fa51df67b2ed425047b24aa0cec9fc2c5250214721524d256d252e43e8b234d24f7330b74ebed2311)
(k 7 11 0x4bc049a87d7b88d19683c86027f0ad4b8889826f0851eccb889f53e9d09f96535488912e4898f81ee0a91185ee48448913058089a911415ee4d61644440ca42e53a44c163e9108f975122832940ab49483f9233f23f2182c05164d4aac2df6b7))
(br 129
(k 7 13 0x32c23dee42d972304caec4cbdd1e132f765b04449720a0c7d5a892e60a0cb50c82c95229d08965a7c8f87b1258f87ba18ea8920652ad45885a26a1a0cbf0bb3689496512cb0bb2265229a94c4dee8f2529aa8291935505831f4cadc094cdd328f5d9291ee081a6a2653135697ec30c10c13f51623cab9dd414cae4b78f8c12dca11fa23e85add225da657ecf)
(br 144
(br 103
(k 6 10 0x1a434a74a783d986759ca6492819d32bb2fe0e272bf0d21263dcdd072eaee22a104ec1e0a4947daa7074c8990d64dd1e8f9f67588ae47e8892e41ed76990bb99ca60e95)
(k 7 11 0x32c5dc1c0b95da5e2608d5caee0e8b176808bb7d894aed3232c448b2ad01467a9965aec4a5055693b17f5b4b94b54e0f1f11f48e0b0145adc4c899898892660e11341d32bb1329750894a844ea657ec3047c44995d8236892665313082a2d131f568995f88926482c044caed969f))
(k 5 7 0x1831f15512b1f2852e27492bdd0b60afc2264a2648ca36895d853cb2991f616cb))))
(br 96
(br 99
(br 82
(k 7 11 0x1f4c37ba6c50d36266f789867a2e3e7dae48585092b132fc3e9869b7b8951f6b967ce422d0712d26b1d45c7c23a9545bed7207d292fb4b90f0b0e21acde3ea4d7e751f645461bdd36292fb3dc92a4d7e9f0a0a557241ca6957131132bb1f9ca9275858bf0f6998fa2734361a6deead)
(k 7 10 0x27c7540482cb4599964dc7426c809eeb332e3a7d1023f939117493a94944ab4459f6203051167dc752ab70ea5c82063af7405361167d9d40ab44c4e167bc4480c155ac307dc754207dae50a4ac7536cf))
(br 129
(br 126
(k 6 8 0x23aab2942763a990bf4f95a16ebf8ec2c5c88ea83130fa43afd4a255132fd32bb0958e85c94a4cc757ecf)
(br 54
(k 7 10 0x9f0b94789d1970b24aa6bdd3e4b45f9ef3519f4d5da644651e47c4dbdd3e42cf756843a831312646d1343afd76a509d4f8ab27d5a47c56c95ee6791328292c7d77050b74e88f2cccb1273aafe1627c8f11f4714789a1cb75d8559f42e56e11e4dda54b251254ea64c37b8b925492a868f2fd9f1d)
(k 7 12 0x3eaec479022a4fa2dc4cb3d2b1d1022ed4a61ab426cbf2162fd9e858e8bb2947bc74fa29444a642ac3aa95ee2fd9e33ca55d9f4496822fc5fa7c5faee6a27c8faee0a9d03eaaca50954f984558bf4f9d5ee1527d255766786794c5f9bc5599e7d30cad96665972994ec76ae5b)))
(k 7 11 0x1870b1253a9564cc7c2ecf752a6c3a932254f70c30b24a28666bb52822cca69164994eafc2653acb11d2e4ad20a8ea6d8608ea1d36bb5293330c5292a2fccb3ac741d4bb52932619b42fcea808bf5d9f445a9e9287d196993689b618809770723c80a6c4fafe669d9aaa47b9012022669f4ec148e93380892ccd3a275013ebde6a1ee95044e167b965329d20a7d87ba269d4ca7c22e0a1469d4cc056eb3)))
(br 99
(br 82
(k 7 10 0x14d35936f70b77db3c30d367d91f49821e268f9ac9b7b99f1d0851b69a19e3ee168fce65a22c9a8f6fb2867d88b8fa8c095a9a6a8b8f90b242cf7dade3a75146243414584aa2c534d6282957d9fe2a59d072fd1f12afb858619466b0a28fa2c50d1629b4361a6deead)
(k 7 11 0x203052342771f82984519054a91a1d435a355a8b272888ad4762a23456a3a7585bec8ea0a3a8a31153aa6d5a47449a849b04cc7f4bcd7433ee2aad46b0c7e86f22cc323afb8889b82883c152a23afb14347e3afd1059cc1d1acf))
(br 129
(br 97
(k 4 6 0x997ba6c4791d2b4b77bc4c4e8f75299ebf)
(br 76
(k 7 13 0x970ee5993d14156a252f1f12a4b99659c2c1b51e25f1f23d2e59bdc918416baa0a551259941859391670509fa3cda59c75eeb72265989797e3a89d418bf5dcd45d8b74ec74909768e8951855a368832ed3b418f8bf4d5418593925f2125a2ec8fc853b4125e4fd4192c75eea52325063e47d438e82ee3f410d62ed7e2cdef1d92813c6b2b2952fe3f3523e5fc75facf)
(k 7 10 0x105059c7596f72ac2dc97568b312f1f5d8ad7ba942ed4a82847aee3acf1fa89875479665045589d2acd247c7ba3ead3ac74a196652e3f055b89d47447e0a47d438eadc4e91afd678cf3dc598cf23ef741adc485ee5a42de83218fab48f8cf4197647ccf8ebf54a8b)))
(br 89
(br 82
(k 5 9 0xb74545ba2490a0a9d0b745a16f71167da0a13b2d90b3c3dc10790cb4fd3089536a1d32bb)
(br 103
(k 7 10 0x2dc2e9211753b1123a1ee0e5b9334291109145c1cb74ec14808f75d892c148097735082aee667dc860e41d1d7e89c94f50e3a256028b3ed6e8d12755cfd9a8b72ae7ecd50a27a80a150e0ee9d11db8a1488a3a6d7b85dcd45da3b331762de3a6d1768ebf52a5051d1063da3a9d0a3c1e82aca028ea364299)
(k 7 12 0x11a4cbdd1d105429214693301132468829329d11a4cc2c4cbdd224548989923445853c966d24532859fbdc7da0a4d4368d68b23e53e16774ca763a494174fe1ed3a45c144aa6a9087f1679fa426b45a34519411231d4d50a2426b46877147350ef214ea6602b7)))
(br 84
(k 6 11 0x23a428ea46a2c889213dd018292125e3a4553522b1d7dadc5f91e4d5f647c8f4fc2266b47d6e2751e8b13a90bee3a5da941069d3d94610a56a742166a755f84151a42cf73ac749ac056ec3)
(br 69
(br 82
(k 6 10 0x11d19e832ecad106568fd41d763f507678972dccf14ba0c1e3e265252b5ef2d20e2b5f693036c455a8e821e6f113f5075d9137b9111f707679114e48d20f2d08988bf41b6220ea4922461a0ab63e67)
(k 7 11 0x15667c7482883c158611f050fb889fb1d67a74ad056c1d1e20aad6189ca229d23e8e9153de22ad5b84e53ab71394ec1c2dc8f5fc459e7505da0335444da1966d33e3a2ec4de3acf7e9011f64bc7441cfb2794754d4111e7dc757ecf11e23cb7358cf25d1352d7ec34e883a3c44dee5063eb70d65fb0d5a9910747d564046b3ec418d71f5b8fd0c33ed3247cfba091f82c1d9e8d))
(k 7 12 0x6992c1432cd64551e8fd04fb0f747e0a455f6b70fb5b8fb09d47c160e7eb3c1d48311f1d494bb3491d7d9394945d8631bc31926618fab682a508ebdd365f95623af723b151355651aa9a3b015b8bf1ee8aa024563ab7519151f654e3e2271fa0a255e41c611b4438831ec875fa95761ec5dd4d590bb83d047ec759e99)))))))))))
(br 101
(br 94
(br 125
(br 138
(br 99
(k 6 8 0x11643a844f8b0a7aa143851a0c5ca2c87809d4106b91f5461e65b15b2145895242859f53e132b91f435a8ea12550eb1)
(br 81
(k 5 7 0x774648092a9f17e24d3e7d1278c9275fae41729d0b98cac68e0fb370cf4726327859454652687)
(k 7 12 0xb109d47916bf0b94e942870a11474dd627d4f89bc4d1e28f311723ecd57e464b943850a3c0af474dd273eac447d274583a93ab947afc2624ec04b9348998ca1ed26d11e2553e2a48ea84ad499370fa4aa7c4aadc4aa1d7745056c1c56c9d2624c1e6a94993b27478950bb9b893939f53e2848393a9508b4e926b95b83e92ab12029d20293099388fa4aaed0f21)))
(br 128
(k 6 10 0x5344e93e27d2263893cd546850d284b542fea608b5fa64859a851c2469265aa0b9536332d35421cc78ccd67e6d146589212ec55d0eb19a91b2368ccfc21d63276aacc4b4cd47896a2d8ec1)
(br 93
(k 7 9 0x6527e59cf419ab3a3c649a9223e895166546627d9ba7c17e6a569aa4a835522831221949590a2e0e2649113d97a842465e9ea55f2b70652ae8dcf496a621632f9ebe4948589f33d90c1d2a2747c93f51d6699036d14d54c9c44c962274b18395759a563287)
(br 88
(k 6 9 0xa3c1c5565a8ebe42549124f1d8588ca8d1d2468eb310e26a91242ad45845c75f2bf0b33e50e26a6d5092a2cd5a9f23a42d19117072aa20c858cbe44ab065a41e6ac7)
(k 7 13 0x871228f0c66390e6084398f2d7ca8c465f260a7c4863227cb716f1916ebf16e90ab456b54da2b4b924435522b78389f6091117f2d10e3ba7f190b9245475507ccf5229f27e41d3f90ab51d858aa95a911425f30652931312cc5f90f079a8a4a7b076a848c2d213242fc8783983294a8912aa7993e48cb51d0abadd6613f85a1e0f35146d58c883a2c8ca3cbf17e27f2d2325fcd51e4c50743c2d729d)))))
(br 132
(br 128
(k 7 12 0xc732cb507142c114d9689b27c4c4b33065a4c4b39e98ea6852860a3548875654d509a45f90e9f0f721e76b1a482c50e6d09b41d0e7b9fc1f53e41d2724ef743a8c98a7ac7a9c548a84cc567616751c8e722fc18f23a6a8e62d5059c647b8fe51c567618ec127ab34c507938305425993f5731cb3907498b3a3cfe59cd6a310755d0e1f4a163ac64735)
(br 140
(k 7 11 0x1455945b98e60c74a9b544d54221c79598c71e63eb11359799a9888712acd6093d0ee4b4d543ac5670b12a2c4439d5822c53d5985692b235b93d83aec087509d43aa8a958e88f9a93724ea1d9454e3a954d566f70931fd2a2c4c71ee1ac6920d8e2c4f73fa843f98e95798b73dc3c9fc4c9823fa55761634913e1e4992e56e2649563d4d5b15)
(k 7 11 0x2dcc73047bacc4b6a7150c78ea0a59a2ab90b156982598c10ad5b98f23968ad2ce0a2544aaeca98b727ec6598b127c3f93f119bab62b4913e638649fc1fcbec7a98573dc0c695284ad3fadd673d1152dd9249856add77312c66aa5224e8fa3679cf56226aa10c294a7a9527a875d8952a6ad0febb05c8fac797bce2b07)))
(br 76
(br 167
(br 128
(k 7 10 0x7f16247d5c82adc4d53182962c707f989353567e0ff3126a485ab3f438d57b8829054d56323639b45892d4d435a2ca1439055bc1c1dc87828f72ae879a8509fcb163b041acee7b8b721cf710f3520e5b92d4d5ef7b3f87d41c873dd4621c9dbdcb70fe5d96f079085b83ea7cba2ddee439fc5c8fa43ac58f15)
(br 140
(br 138
(k 6 10 0xb713e5da1c589769b16e4d8b343d141e67f1e68f7b98e0fe9f2ed0e5513e569e64e8b721d77310bbaa8799fcbb508f32ec9a2ed2a690fe638b731eaa5693531de6b9)
(k 7 10 0x474ca9d096be50e838609f31d63ac420e55df2654396ebb0c12cc8ebe5ee0dab70f954e5a875d8609671d0a1a1cca286874abe563450b37b841d574a8cb3d5d84396e654e8a11434b13e10a45accc14389f63a55633513a48cb341d620da59a1d76d5))
(k 7 12 0x9f63a431513e5dbe42ed0eb310b137153f9ee216948f99e93d8a9fd3e22ab75da849e93d4a6465987bd64b0c84588fec78aab43e4b39e89fc76164b51d7b8a31f27f31d212421fd8ead242c98aae4458f32b4c13f91e22abb0b98abdc15a6d9888e95ab98a9fd6e0b71424aa7c258c6ad8a9fc454c14fac58f1f1624546ac2c98aed0e4d45cc548aa744a490cf52aa2a6a284878aaed6f07)))
(br 174
(br 128
(k 7 12 0xc110e7b96e638c72de0e18f233050732cd40fe69b390e5b91f63853242ad9dd661dc9b1958254cb783c141dcf79d8ad1dd0721c8f87d47e76f72dcfe48c9ac7d4729a59ed73b908439728b0eea387d7bced461f450ca1c7cfeb70b147686989438fa2d8f1514663898c4c63c8d1617f152468a9dc59a2a870ad0fe7d8abde76d5)
(br 140
(k 7 10 0x3e4b90f958c74589667c8b3252589eef932d144e9622ec4fa749491d2e53ab732cd427d9a7b8513052633483add7622d629503e6aa7f4f88b2dde641cf70d2b721d7631c5da2cb74a83693e58a6c85a5eb7568550589b516ad0c745bcd7315)
(k 7 10 0x1fc8a890a1d66bb0958583fc762a10e5ba55773112a82a7a7b8c71367f8aae44f52991a625987ba2c9893145b1c3f972b78aab45662a5988aa6cbf31c5b98e959885b98f2313d5bacc638c93f8c74d86d5fc557218f232cc4dcfe1fdee1fcb95b8b11559da42389fd8f1556c7c6684a59ab75d80d2bb5ba566235515569351263fc557307)))
(br 128
(k 6 7 0x11d25a4764e90d541fcc79192310ea3c1e43052469388ccf51d9f8989b44650eb327b0790b540fec791856b1e4e3dc4f562c79f9272464664f3d14d83cfc56a9a9ecee4315)
(br 140
(k 7 12 0xb107f58cb43e6ae51cf48e885a747cac45ba0ebb96d544dcad968c1122f911d43acdee2469faa63ddf33d08f9e88f7b8b3439948e8b77caa6955d8a114259a7cbf09560865255668758d1411da3acd0e20c8f166878589ea3c8393d59a1d76d503e5eebb1ee939a4b947879977310fead1063fae4798955d9a56e12abb43898cdc164aa98a1c4a9a53f15)
(k 7 10 0x91ac4f745442e463566227d3d1ee9b18e7b94b51d373fab62b2105f8a163c75620959ec75ee26d3d07d9ea7e2af9090a63450aaadcfe5550f2d858458836390eb110ebb9e895176a14c555948bb0f32b516c70d25cade2b07)))))
(br 69
(br 174
(br 128
(k 6 10 0x1a58f233048ed5431e4618f232ccc18fcd431d8227c772dcc791c144c62631e46d50a331cb1348ad6487bc847ba8d5218e464bf1a8fb4d0fa3a8daad5cc542e4a9a98a94691505dd2e4735349ab07)
(br 140
(k 7 10 0x244b91831d15afd1f26089d2b60e1e48ea049d32d543a9292c47556849a04a932d145885daa460a74cb3518e2ec3a8f25c8d31f838b1598bb2c582950f3242bb548792c4694a8a91e55a2c4a39d45493a58bcc1e4ae58ab57315)
(k 7 10 0x2ec5da549ca8e28e7f31e2a475eeb918e5c9762a415d62b98a85cc55eead22a63864c5464cc4324695baccc14a8a9324484a354993155685b98f2309d5bacc4467a31d361d4b10b136c757e162bf2dc908e2c756c55731f0a98a82dd76694a915568fd17c9d15a79c557307)))
(br 128
(k 7 11 0x15a4e8fa46ae42e456a456e63c8c177154393b7b8439fc6b14391ac58e5f22a3b86b1f5234c53f438c925a90ae48e8d590a333f7b85ca3343639b42354658915355421729d12234aa56e4a58f072d23ba0e5a44d68ea3438ad10ea127c3eac58ec1)
(br 140
(k 7 10 0x3cc9f1e621d3ea113e5cab43051543847d2a9106b8fae56e9d04a95a489ad8e0d2a14f8489ac304b34a9434743ac41429f9ba0e4c4b34381964248aa4952b56ebb0b92a4b1142bb0c797bcc58ab62a2b45da1d661d43a92a9129a97aedf2f7)
(k 7 10 0x5c85cab4ff150b9438b92b58eb11669e8ad5baec8e92d1925c95b1d5985cb2437ab62a3552917250c75f2f70c92e62a27d82142324f35c86f56c55ee2b49f638488d2b30b348ab4598909fa6b4eae56f1f15a7985cadd3a2e47d2851f28e8758889a46952dd7707))))
(br 128
(k 7 9 0x1152ac60a7e9b0559fcee2a48aa3aab7ba3c4d6468a8b1162649fcee9f1561fc859eea32f89b27c4faacda14951c54519633560a1c488c126a69246d510e8398291ac5461fc8eaac874d89fc4c54c8d3ec7)
(k 7 11 0x7cb1d472ec8ec2c3f9762c43e63a4f9fcbb4384d93e569fd8f150ad8a94d2c65a40d211425ccfc5c89b2ccab9ebe63af70bb9898227e2a15a7f23c8eb04b37b9151fcb118c5888aab4fe2c4beab1629f63c7c3fa8e8a8758589b5d88a92155ac58f07))))))
(br 106
(br 128
(br 99
(br 86
(k 7 10 0x8145a84163091e4fa9f1021e4ea9b1213cc90d34f23cc6384a4429a9f3e8a49eca6add22890e63dc919e50216ba2c9d251ee5fcc4da1b4f712536ac67e4c5250f22cd63230ea92c7eba0e648ac44fe0e3d9fe4299)
(k 7 10 0x24e9aa626d0ca2692121d3d1d4faaf14643acc3ec93afcbe0babf4487da1c9959a844d64648d3f928893cc929f64c9367a284fb27f194243ba2a919661439f9dc45943494eeb336a663a28b2748c4ccd421c999ac944fe9f1d1158fa7e414991474f91d7421d66838873cd124d5214ccf4fab1))
(br 89
(br 76
(k 6 8 0x570f2770773c8349de428f0f209d3ba8e6a1071dcfa6b1271de764ee4a9d90abc9a8bb4d68a4ed0b518bb23ab10d644a0e8ccd4da41d190d68d0bb839f64287)
(k 7 12 0xa107992a74135449ed3a8f20a9d844cfc48cf28991366d350515e3fa8e49509abcecee22428cb1484fa4950966ced0593a7c568fb508cd1a44fc69458cd7d9fc45c853ab722651a421123e9b4368faa3588b116321233350f28c89acf48ca36cd44bed4287))
(k 7 11 0x226f741c5093f3e8a129e7d0b2335423ecfc335423ec1d0eb10c93e8be3da26ad0f751e2614226d331515b319dafc0a2594e95ab71762fd422bcb7112bf4e89d13a9921d621fcae9238290eb110ebb10e2456e15a79326ba8b0f68c8f22743d9f593251153e93a5f8329b48aa467d5889fa63575d83e9dd2756a66429f)))
(br 146
(br 123
(k 7 11 0x22679ac45fa84226912c9151ecf24cab45b95a26662950799f5622655a2dc3c932a6ab4f610ebb2c42453a50adc19b055ba9aad44c0c3e9422256e28496a249fa2a7d5885ba447922ab1109488f27b07b3a87ba687b9d9e689113245161b4571ed369956b1c089a688945a456e24c5b9261bd129126d8ea922618e7510640d1348add422dc47aed52f9)
(br 93
(br 74
(k 7 10 0x2bc464da3353d3da7c9884160757919f2672269e91936912226622c458c6489237510614c9133d598226268d4f5f28711f8188fc0e46988589b53d9f8917cadc918993188f8731fe7f217989ea64f95f8fb4f4754156e2744e8fab14f49ebe42351b3ee8e224619eacd0f07)
(k 7 13 0x1667ca4223c8ea1cda9916e27a9947aa45886d8186d244c908a9e4c9ae9152cac426f213d85fde56903dac4cd9b90e5936a653e2c49d1219ba7a1b50e113a2a1e0e99599f45b9f2092414da875989acdcc90fa599f246e6a1099acdd1ba8a2a1f29a92c5ba3a1c66add3e27c48add528916e2de062427b13d48add522341ec7d90a6566ad))
(br 88
(br 99
(k 7 10 0x51ca28ab3d2124f8ea27a8948844cf5e65d095419e64fc44c550e2475d51d226d0a110e9559c7415d164fd072cd2a15d472764768e8facd3251c918f64cc7d22ad0b35e4aa293073c91213e49c8d0712a4cace3e4fc4a932b3a384c8a4954b29f133472428493fa4bce2a7d)
(k 7 10 0xa39e7071423ec54464c983a543ca7e4393f48d321f43ccf6cd11f56942292593ec56429f0753cc6d448892556e20e9557aa450c7d284f61244f96c799fc3e8d6914489f2dc55d3e1ed6f238fc0c4e9424a83f9dc5724f0526451d1f418fe51e0acd4f87d23a4f89564cf41b4cd448cd5087f3e8c923a7f4ad1d0eb3))
(br 138
(k 6 10 0x59a743e8484fa9f31d5e10e4f9928959a641d58e17457a34908599fdf2639f53e79a841d4f350912a904f9fc524ff1324ea35987f16e1e498b24fe49cec4fbcc498fe999088997e3ea258ead)
(k 7 12 0x10706689d828414fead91a256f030ad4e8ad192b79184f4cd9ba4ead04f4c69d9a99ab744a7c4e825522b744aa4548b7126a393ea90114c67f1ec735b93e4cab512c716e2b5073c95241c57ab5322268294649d0566a7c2b59ab707b18c990f67d56b1d12b3)))))
(br 125
(br 99
(k 7 9 0xb72cc9f25a277094b531aeab45988eacc4fafd425485f94d3ea255b15044a1c43adcb3508755483fadca356c2c41e5a5088eacc838a98ea543e922899e89ec544252a4fd3248cb4265671d568ad1138e95a34a6493a76f31478ea2a42d3d9fa1e32b1)
(k 7 11 0x28c918fa249d11114512b70fa4a88aa328744aec4648cc550eb10b14f8bb162915baa441889649762769b9fc4c5124c9627713a58c9d3e2c4cd5b8a128c649fc28ccd44c2c4b69228c649fe7a474cd216334892568e6d8cac40db31465324748e8da66c652abb43acc438fe51c48a857e21d6e166992a41fd0e5f96ea18a8a92621233d5489ea1d328923621ccd8ca5576f9))
(br 140
(br 132
(k 6 8 0xcd162ad22a19ab358cd416699132ad85866cdd7610eb358c0c5991f454895490b569554744cab562c7)
(k 7 12 0xa12a4ad18e2b4fe3ccd63cc8392a87a3ac4589522c4a9a3a0e2750e07190a74ad0d2a95baec5f9662ce1658a0e24242e0647566b109d33642819f21551d2a69aa426d59aed0e2b456c54a38aa8e95ab1638bb2c427abb4a9622c436aed0eb327a4c4692aacd1079899b3d5d8cd8586d27457ab62b21166938b12ec85976b343c0ca38af858cd12d3355f075dbe6d699))
(br 131
(k 7 11 0x176991669d04c50e995989131d5289091588bb45859a74b13e91f848af2ccb742c2a5168483f97e43d4532bb98854992b1262918a9909628b1927d15e599624d4f906698d5e43c8576999ea546396e20c63bcd32a12168a88b2bc7f5987d1621e4a93ce2a8b0914581fc63b399abb2755e9990890a651f112485314cc5496a4298c2d8ead)
(br 143
(k 7 13 0x2cc589ee9520659ab43cc1fcb12862b214f856c8e062a69da7c4e88293b90a7d5a5759844ac4588752c6723c912ad639f44c53e2fcad27c2842c27f9ba4ead4fc564248e0613a9f1122bd5a575988a88359cf4598935f89f44cc40e6b1598574eb618a88a9fc8998ab58e990bb2dcc79192d335669883351258a7c4aadc19c48ade4626567030c23aa2a22a59d25621d45f98c9944b1d5b09)
(br 76
(k 7 9 0x23b0b23a2aab1908c7859217b92114245b1e2aad1f221d213e4c7858bb2b5ee2a43e95b2115d56b1e2b3105897687598892cc449675d6388918e5dace0613156943150b14a931568b1509ec5887d21d76b39089f42cf709598aedf33d)
(br 69
(k 7 11 0xc791863ab5664fc9db1d133d15a9882dd123dc0c0fa7ba3895439312b56f2112af99eaec2ecc94c51251d424fc3f96f21112c756c5440cc74489dcfc63d355d5693f8e8f9162a122a3dab6422a45691d54d7662f7)
(k 6 9 0x31c7f11259d1c56aed150b14abdc42c4fc54f7508f92244faec63ac42c50e63ace7a1218aa7c9ea2a7bb1d5a40c98a7c43acc59ac4224c95982c50eb35dcf428e9f112c756c5458bde827d)))))))))
(br 102
(br 124
(k 7 11 0xb11769907d4f96e132b75d8ab475ee9527a3de3ab913206b4ca557607535a649aae5630712a27a955d9212aa2ee6a8eae562fb0bb4f88958851cb7589ef4323c27ca3ae56221453cee75859071d5775504fd56162ddee096d3eaa5ad1eb75da5532097a6a954caec26475aa89ea8e870ee999aac5f719)
(br 89
(br 88
(k 7 11 0x2024955b294142b64a3eaac9282772548ae44864b0103c9fe4a4860aad4eadc48891808a3a7afb28f250cb191478290b01518929f71d0fb4283f9652192c05428711f5688dc160247d013e882d249ac65018488988990a93654d41135d9ea024451ba3a1c938a11647da3aac2256e938add268f0528e224a4a6b5712230add47b785980ca64a9f)
(k 6 9 0x20e90a364a82c0492a748ca022451e49456c7d0b0fb133fbdc94a0a0469fd2afb858911194963a952b5ee2b49a839cd63e9113e5696f3dc8ec7d232526a56a3afb4e842a044864a8d0ad45c1602b7))
(br 129
(br 146
(k 7 8 0x2bc9d17ef71eebb13a225769f0ee0ad36cfc56b05eeab1228f82b5326d7b8ad15a995d8bb3cc4e91f4fc147b88f5d89f0db238fa6512b713a4891260844add1621c2b532b73693d20b5b252a10fa1b55a4a5053cd1260c7d3eb1)
(k 7 12 0x4a45b933350a4ca53f050b120a894f49bab53e2c27ea2494ab4990f34491d56d044155b095bc8c0ce45ab53ec11ee0f73dab489112995b9451ef2d474c158c4c2527556a12558a28a19aa2d6210b3b96f5515a535123dcb72ecb136d144e9625d8b15085ba0cbb27d133509f112bb9a95748cc18ea553319))
(br 144
(k 7 11 0xa12e4ad079c7cbb448b920b0110182a253a202282898fc1441e3e9956adc8ca4683836ae482ab44d4aa47e0a895bac4252bb83956112798a0a25768d475292828e9078f89aa3a6d184898590794a656e9505da652a4163e26a998c94516253d130580911284990ad1de8eb11320995bc7e0a0f3b291f51d272ee0b5b58a264a9f)
(k 6 8 0x3049ea24254a15d820c8c4f646a15892920b090ad96d631b0672dd2782c7d13251320aa3aac48f0b74cc7d1221251e4a36ac54319)))))
(br 86
(br 100
(br 129
(k 6 8 0x51e83293dc5b9ee0faf74260a7ec7c3f8b11fd6e41460ac458cdc90c9c93abc4483d9128b5cade3f25)
(br 144
(k 7 10 0x13ea2880a7e0a7d04dc053e203155788fc1480a625cc556e99058ade2a53dee1ee5bc140ceb75cc563e1e71529f0580a2c5996e0f345adc2755229a891fd3eaf8abec2628f9ed3a265661164a9531511659c04339525986720a7b45c7d6e13b2ac550113b2ac7c8a91258d148093b311052b9053393a28eab4156223747809f53f25)
(k 6 9 0x2dca284cc056e6b274f70a2c54fd4489f254fe27d622647f7b8829f48b1fa519153f87d58c9692b3)))
(br 92
(br 99
(k 7 13 0x111404f70953a88aa560a468475ee8b10192a0a484958a9fd32b712a4c87509d9b64a7da0c455f67b079a0c7b92a4424506995b83ac95050852563a15d4fcda990d6a3a3e959291f41e0b6307ece491d745b93b37cfe4a4507b41e4a3cc998aa0b21458754950520b0745546b1)
(k 7 11 0x45516b74688e9fc44abc4948fc142ba3a46c556e8b4c8498f6bf1e68291f4c9157dadc8e8450595bcfc79c1e4a23a9911af38a90122b1f41e0a8b58c84558bf5884c925418894c516f70b18487f4c891c944cd043dc74448f70545c7d6f03))
(k 6 10 0x12524b4940c4969281ac41258fcdd629f07d20b0911b2555889a327da3e858848fc37ca50559a549291d45525519f562c7)))
(br 126
(br 100
(k 6 8 0x599f27d0b12ed1f45ae47c858acc43962f95c8b30aa9f136b9468bb1477c93eb13e8b727c4388fa256e3bc0d3b25)
(br 92
(k 7 11 0x22a4e879a7516b71074390528e8741d1f6389ac7c45519439e66b1073e50e2771363d1c51e0e4d5218fc1431e3e4851d4644ed053cd6e0cf3b4158f1f4ad75164ecf34148d25482a7e1dc829e6b712a20a959ea1e470311f488910c2bb43acc1ad228e93b5d83bcec0c3750c2bf2768b4aa1e8ef910e829e622c3fa4d1a20c9ca8f05474f34ab1e4ab1)
(k 6 10 0x2ed2b251153e91d27c9d92aac31c949478ea1d2a18e7c9f431c8727c899491d8c854d0f477ca564ab1)))
(br 130
(br 92
(k 7 12 0x404b713a2022932558a7458992953f946b3246599575d9ee8985f8952756f5713a5988e992b74a9fe3f0312d8f8bb11f96ac60e0952a51259bdc7996222d77071e65dc7c265662c4a7add170146888a2c991323cd1707139458b34cc043248fadd124045bc7cf623ef3838b759c953b210f71138ec544ca356e48c59c7c8a9671341c2469559a3e454b3898f383a3562c7)
(k 7 9 0x13a9f13b032544f89d8190913e3dd0f032128eb1d2b250874f91624e9f9286522c4fc951a63c0429a8b0fa21d161947d4fa660220e7d0fa4593f31928a79f416e7f486623ec96064947d22647e622c4bb1765996e7f92c0c4ca0e112bb0fab120e9d92c852ac9))
(k 7 11 0x101202991f4fb0c936aa45c89f58acc8088d798bb4045dc4406d45aed0192a1c2dd16f358880adc8f9010dabf588b721de68b4c895262262b74584c56f254a9444956ea911e4c9254f843972991e64dd34176872de772545c059321)))))))
(br 125
(br 106
(br 86
(br 139
(k 7 12 0x2f444431e72a19291996ac42f66e988b4992b12fe4b150ae334fe3354529aa2a05424657b0111996888a32892af2d0224e7450b139b1c66a8ec739598154a5336332d83844afc19289a294755e73139889711258b1ca30a5649fc5b9465fd162b1f)
(k 7 10 0xbb19a509132c4cd88acc588915f96e17e9927aa91e439ac49e93d5d9624f51d80a452e26288a2a8caec58a7c464f24a91958a5e7ebd27a4957e4a89527713ae8a128c52afd13192899fe2a0f25f9c43f896a627744c4c398ee5ea561612b310c63ad742628940a84a6a7a98af6020a599c542f6668fc752d13b27b1fb891f4ac949291f4b53b3b97b5d2328a84ac2ca52465a444a192cfd62c7))
(br 80
(br 128
(br 94
(k 6 10 0x4d439c548da2e53c638a6d3e67598a9374ce3a5666a6927a8e8b333e6a17e9731ca38aa640fb494749fcf64e52c63cfe6b19)
(br 99
(k 6 9 0x22a8ca2644c2a99f192ecf43180fd499c9128759867cd4448875999f3d589f449d318b867a3f5914b67c666b1d)
(k 7 11 0x29ab710e8eafc474cd5884756289a044e98267a556e0609a54648a749ac744a8a6ce502cd5fc5c07d3b90f3d6792510f196682fd3a1659b2547440d34668cd6788cc4c2c902cd3fd162e232cd4548d9338a91b44e628cd3455e4e33e373da49190fe871574288ca3b573c9393fb3c2ea3a28cb7146634eafe6ab3)))
(br 142
(k 7 9 0x2cccf1826793b31073ab8bcc7e8b1909b4f59e1ac5f49562256162c4cf19e67232b78fb1c22a87598b71e6bf2f5262f45b97ab34e91524a8cacc4b966990b33ca32bd58919232790796193d2456ea916eab8791b8feb327a588f2c767cd42aeb3306728a82d2b3a3c656209596935a5c646697e18e3f9656216719122bf4ace59f17)
(br 121
(k 6 10 0x12e5259ebd1535257b1f20e2c4bf8fc5c5898f250b18b8b125a9ab3d7a15383cf420d2d9db3d8f190bf8b9524c4296792c4bfa4ccc4ba92a35e8a309a3eafc1f64a2f47da4ac58f15)
(br 79
(k 6 8 0x639132fe5a9ea2460af492a7a46889afcc73e8bd13b7c97abf498b73fc5431e7a14ac79688dc557ab1)
(br 156
(k 7 10 0x60c7c5f8b725ab12fd022c420d4a48adcbf4ab3c5b82267743adc5184ed242ccf522bf8591b45d3d2362462ebf67be44390b2c56e4451709d58a7a66c659eb3117968b725a48a24969d6160fb3d4b56246525232589194acb48fcf59ec7)
(br 163
(k 7 10 0x1622c50e0d30719a7721d9eb31f25985d274b14b88b9658c96d9ebd0c3448969a47d12c875889ea32464f2bd0d23eac59ec701f546bf7c867b0d522661f547150e72d12e5159e7ccf46797e23ecf25e8a3049751c657a17a3ec5493cf52d1f23ec958e751521279ea5a46d2567be57e27b0b13d88b3d8e13d7ca744f526972629eb3d7a91)
(k 5 6 0xbf096b1d131f089968894442264ef99ec2c45d3d968f919a5fa264acf)))))))
(br 89
(br 128
(br 94
(k 6 10 0x22b494251913a519573985da269b26abf348bf848bb2744ed5ca38ca043ea3a2b284d5e6a2367328e7a46ca326b578cac446e662fc8712a73ab94699)
(br 143
(k 6 9 0x28c45d1246b0422469ae91733e3a95135469258ea6431d324f9364d52509b6798e7dae94145d358eac44d4a20b734afcc64e489d5e2e2fd329d04b83b8de31d8d3b51ce62ecd)
(k 7 11 0x28d12c11129aa6495125aeac428d125892acd1195b925233355fa74899626688d146992744e53a3eac428d62cd8b8792fca317e51a741b49dabac66a18266a343689f13ea33eac42fccd26b570aea316e7f8b8cd1fc34a8cc69da49dc4667e17f314e62e27485a328b8738eac66a29b154644ac5c19ebf8b89d8ccd6760fec104f9f67ab127627cbf2de9a28c7f8ba744f6368cb369285)))
(br 68
(k 7 11 0x6967a54928870da6919ea596ac43486925a851fd4a21c4c9a58f131076784d43cf42333b58828c4ad5e5b1985a3e14783c942968f1967b342fd3d05bd24f942c4e2a4b53d5884eaba9ecec99113a2947178fa7c4b92544e662c423e92bf44cda2c48f3f88f19f0713e334ff172d89e99a8f1fc972af178f88713392afc43c4d3d88aec9888f91f5191f89a34589f64a47d9a1f33122231d0a7d3367ac9)
(br 74
(k 7 11 0x11f55c8323ac917a18cb7273172f63a4fa749692d838879e8638d30792841e5ac78c8b745c8ca14bd4f9256491928f2d1328bc7cbd8eac48b8349331f4960e184b12f632133312332d1575b87b63c7cabaf63acf22e1629723c36b3c1866607eb136a1cd223c7f25c19a634b8ff178f91945d0708783ccc4b8732626143d5d7abb)
(br 140
(k 7 9 0x92a26b105fd1d5338a7426c995895749d174e9640f299678cd4e843a8c63a648e86d5e99a9720e438a3639f5628311f1f53a1472d47451af428d7a7d58a7c2649d2c4d20fe4fc5cb62264ba04992627d11e4f899439c57abb)
(k 6 10 0xcf1135eaec4d8ee51949264f95fa7427d3a67843a6c4e9524c8a943cf44e94acd132bf5d852932bb33c2fca34c8994fa744f8c74c93d3249f9d8c98888b90ebb3249fa4ac4fb25)))))
(br 94
(k 6 8 0x27c26c9327d6238c6449907464f94e88cc1d624749167a5428e2a49e7a13f1d1331599899465091331515758922cf9a84e9a44fa666301)
(br 99
(k 6 7 0x3e88f9f5828923e1a5830125a7992247d3ea509f3e892cb448cf51208942a7c26a5e0249483cf48fc74858f383cb52ab1)
(br 124
(k 6 9 0x9d29416d3a295269f14a255460cd96a54ea09d458ee8913a5265a9548c2ccf12f14a4ccb45289155d3b2538855cc64f99aa508fa4831d5e4a88a751246443c2d1b0b71724d2abb)
(br 139
(k 7 12 0x34a742769289a2424562679762ec894fc94528da1465293a4fa244f9c63e26c9722c9f5d85893a8b67c6414b2d3341ec5bab94948ac492a0e2de629d8f9311074396cab8d35112f1f5d82c6af1d036cb4d2bb27213a6913b2da4a459e9512a13f1d4c93547562244c1182a6a259a4e53124429e6998a8c42d5c2bcecab91551c7d3b01)
(k 5 8 0xbb0792664a9d2c44ccbb1114ed6cbe1635d1b49d92a2416d76589314ea541b56247d3b01))))))))
(br 102
(br 89
(br 103
(k 7 11 0xa53242468e29495ab843a544ac0421d2ac913d4050e9142c6c0f719172119a39ed63254e89297539102855094b112c6a99219b91f46525a39114845296325998bd24aa512af90bd4aa3d764f488c94952229a9f28f1f2296227124a1fe6a889f285488292715292b2564c1c1fd724d43889a3b8d32548841a24389071952891324438853dc6c8e88564c94348c93e51d42ce52ab7)
(br 88
(k 7 10 0x20c914d4246772505dc5e4ac124a28e1e63e47cdf258bab423311304bd25a1492a6a15b4064325173359d8c9464b92b44ed4192c062eb7125405112956e4e53529480864c45354ee665aca541e8f255185ca44c924a8dc050a87)
(k 7 12 0x48ae421672952b4469f28912a928959a925464b947d178e95a9d1178ec048c95a0695ba829124a8bab45b92229b2156c2d121068911f48c653a21cad5da942bd1f2762de2f254485250aa324a495129580843a3d76c92322dd222e5198e8c146e0221c4aa3c4b5454bb0576bd)))
(br 94
(br 92
(k 7 10 0x5f8bf8389d2c52e2159f4704c946b17c8b767d5467c042bd622544bd374cea64062e854b83a92ab72144aa3c25c4cadeab330caa7cdd9f1d1191e69d0911199fa0d0ab14b84b97e479e69d2c60e46447c6d072aa555198eadc9091a133558ebcd9f35)
(k 7 10 0x23a710e23ac2c9d33c839264e88eadd9e9529a2552267c044046089527a4acd60ebb4797e27b1d3cc9d2c4479822667a28a1a66a31d3e32bb183014b8609322667a4663a9504191ebb8391d60d1484a324c8952234979cd59ea1))
(br 124
(k 6 9 0x11317622444c2d4b190993057623ab767a54428b1aa8246362be0ecf4a822d0ab111baaa665566ecf8e90b27e132b7aa976b123a8388c98c5790a958d85da65072fc488eb1988b3e6ab9)
(br 139
(k 7 12 0x41d9ebb26a24297176cf92ac483890ac52e41ca6c056e272b74442c5132524a9ac1d9eb923a8085cc7488a845b5555c89192a659ebf14a5889932492ac4909195ba963e13f92ac4c980ab415ecf162f328a9aaed0150860a0f1f4055a810c91271d608c9838b71424397e18283d25394663ea5325768091d132bb304177354c99253d198eae4528b72ae998eafd9e95)
(br 74
(k 6 8 0x20ebb26a8e9254d5321331f2ee0eb70935fa163ccb7112ad1425fa6576a50b756b24839074c8408d2f32655e4744767292a94995f864c9479a4a2be3683a6572cf)
(k 7 10 0x294889e683b3c5d879a5c5db3e4a52ac48894222444a029d5b88914292b3d32bf10751899aa888a0eb1216225078fadc47e7279a0e88b3e6a2348f99e993242252e2dd9e83ac64ab912e1268fa644c8755cc456e1122332daaa5c22541133114bc95622dd922228faec893254aad))))))
(br 94
(br 138
(br 86
(br 88
(k 6 8 0x20e8b0a34ce360f28cc85e69f25284a324464225494cdd214d836a2d215ca5c0e6994644bae642c7)
(k 7 11 0x9b25c649736504bbcd1625d6f1d12e5ba34c313d8e8a331d33ac8a331c5ccce9a2e48e93facbce424242956f192e494a33070e21e454c84a34187928e6e5cc46167512e3690713f334a89912eb928b175f9292e54602be7f0740c645787d4b8e69902ec1c4fbce8aa92e642931379e92a8989ba26c325cb736889a5cb79983ec1c33a0e4fd3759cf2af1321f4f2970f222c459069952ade42bb))
(br 92
(br 167
(k 7 10 0x96a6a6b18ecf26b3313a4046720d2e4dc5663a64a033335d3425c870b6b79891706b8bcc5461f287132215f2972b25fade671b1466796228cea4cd3164c1c5f9355b8bf10645ade6641cbf1358eadd461628b0b199a8d8ef3)
(br 35
(k 6 10 0x992c451e629da4ebf16222c8e992871325ba0279a5c9f93a4fcea8fbd9b49d8a4aaa5388931839272a658cec4dcfde72120e2556e10a9722de6c7)
(k 7 11 0x25d1b23cb723647a6c4796f0110e18e854db242dc97908934a88f24d7e25d62f323a8094310b018c9435f8bf1364b96e565132fd1e6d12e4d8b75fccc5f896a6b478ca8e362c4478e2519624aa6c4d5464eca6c9e4220c8563c644b85b9e4714987518d1e2a68bcc42d98f35292a998f3342afde6254a3146750f22148f24d7e5188558834962854abcc3c90e4c546292854ab260f65)))
(br 80
(br 121
(k 7 12 0x12113b90c6452e42519719e8a5c8632831219a84ed3f4b98f212fe6223cb727c99a429731e7b5b07390838a7a4fccc3993f213c94623c9713e935f89758d249e84f92f3b8c8c727a8cc84d62b2995886926c23d8625cfa349745b98f4f518a6a041cd2e8f5fc040b73584a320bb2dcd5214c41a59e9923a4fb06b21f49f1cc7113eacb069295)
(br 128
(k 5 6 0xc70c7a79a4848d34d2caac899b1c3ea8e9ac10993694d09760d66665356545d471b)
(k 7 12 0xa30739ec446792e4fd1e21d470713f0db1b4451e4f51930c2669ad3ec2691f5462323ba5c30d468f609d42fcb65198e6085bd4c51c5e365351b08f889ce7b1d16e24cb111f3d88860a54b18da7c1368f09f47cf62227c8f08f99a5e3622c8317c418954599c58a429727a1a6424aa3e0e08d99e9e83121a7a5c9f2956ebb)))
(k 7 9 0xbb19e588b14f91b08738c1d77191626797625cb7998b13243488f21ce2bb83a541a56e1b4a316f338dc045291b4f95327de60e2f313e2c5e7193e84f9471b41c4749f3c93226562f34a821499368c351a671b1176196213e8f5489b4cbce02bf))))
(br 154
(br 92
(br 128
(k 5 8 0x1190858cd3451a425fa7e2fc4deb69fa9b214b91f08f3a91a30cba4cc859ef3)
(k 7 12 0x2fd331d44507155908a353c3cd1e9b2431911e485e70711110af34b8f35294783afd3b1f0975ba0e1232f2325fc4447923074e82fcc752c44b717e2971947c1ceb0b1669f8978d8419675510b48a8f3f4c88511143acd460ea8783ac447858c1c61963114189521658c65224cc4c85326cb311c8bafd0a47c6c2452131c8f118e84ec642763a951868eafc4ce3a20d860c361b2c85e6cf))
(br 80
(br 76
(k 6 9 0x972948e93eb123a12b1d08f20cf2c379b3c97a428c88fa3a90cdc466ae999567a2dc47c1d2abb10e4853f2425197e9733de701)
(k 7 11 0x232cf2ecb11762ee0e27441ceb0b518cf2ed6e0f2bb0c38cb3de645d190d2b780d3412b075d94633c294f2bb5b84b93d3c92abb2ca4f4f24ab3de653428c954b89567bce02490975d883254bb8384b96620c9583d1d0151849a7c3c90620e7abb06942519a6c056e19f592a5090c367c6484a330179974848f38c8bb23ce623c4b94a9314b8ca7abb2c53f11))
(k 7 10 0x33c1d61623cf31d4a5679631911b41e528485899e918c898a0e9d20eb133d0a33d329512222e973492122e4863e9733de7011075d88eb3c4b90e47aec51a3683ac63227c4cac448b3c4caec4893a245621a443a6577074aa02b3)))
(br 142
(br 124
(k 6 9 0xe249d67190b197899a74bb29e5fb3e3660a54274994a8b128697ca4cf8c888d145b85d9472f4ca567aa10429956e2664aa644bd33aaa156221499a5511058d566612a8598c6d9eb9)
(br 144
(k 7 12 0x33d323cd4d33cea59c041e6cf2cce24ca5467a8a2cc9e9e6cf2652a52a844da9e25d7e589313cc5b8eb4d8087544616021ccab78dcc42deaa294750635bc6e9f33165b0a233767ae42ecb108595f5b3c901549d42ecf25ca55454b9660eb0b0b74c8b794aed4aad)
(br 139
(k 6 10 0x1452c50114349a3e2b57680895262a1afd9eb719e948a1ca60228c21602bf17667a56631b1318f93180bcc44d422c442c055a253014c42c4cf49d31ab8cfa1c652ac1)
(br 169
(br 74
(k 6 10 0x10133c7114a678cf2cce2b70b14b9663cd1b67a145d96628a9ba6663bcd1b67a645d9622ed4a59ab44dd3380a6255d434be32c1)
(k 7 11 0x46cc12dc21d6e6093da29191195dcbd4aa10f3679195b90b202858ac99666b72024c59f1b43885588a512e4cd6e9d10ab197ae45152e16e5152ebb3c89ba5c20d374b841a956ebb9783aa5d62ad26623285142b72f8b291952a4c9d1e64c56ecf388a533c678854ecc44e9632f1e6978755b8ad12e49916b7b2ccd72266f30ea42c6e02bf))
(k 5 6 0x3cc5ba3e146f309567ade66b90c12530b3a894a664ab0562ad)))))
(br 74
(br 124
(k 6 10 0xb95193e51d3d489829d021d67558d93260ac44f519058a7d7f559784e9623ad1c58d560f0b14783a36608554ba45d0b07059a16ab1b48b3c5b823c87489c60e46c98a7aaac1d321cd5546582bb)
(br 96
(k 5 7 0x67bcc49a7ca4a0e55c5b8caed01058d5e0223c9f5dacc31c9b252a58c8b140458b1e12ad)
(k 7 11 0xf31465b8a32dc84bceea2c50a2e48c972b156a5c4ca52232ad858b712e5bab576a51222dea64f856a5d6226576b309117648adc85266362924cc6c485331979b3c132bb97875858992b56208d1a4c23aaec18e992b6aab1ac9090bb3490b569631910a3a90b2c55ab9b28555328319e58a161a4cf42cb1aaa4428443a44e24caec5297631d45123558589158ab65307)))
(br 86
(k 7 13 0x5868aa942428d0689c644591eb92325960e60838c649925eb95294529498a0e60aa50906b41c64aa94a486cab9858c114a556428314a60cde529320e4fc5b9c537978a292952a641d60ea99088f2169714ab789aed0118e1732f4652e2ab1959863a0cb2ae60e31d82b1)
(br 92
(k 7 11 0x8c84651ef90b2a8d1e5fc1ccf3a897a745f94628e327552d1c4294a0a51329797a0d3a13b112459e2648fa5e232f941a15620bf2de3e18f1185a9451863a8e16f9085a3e222fd6ecf3ad541d519a685b90b530ea42d363701)
(k 7 11 0x28d3e4899e091439c41c51343a64c15d8c128c46d3e8558c642c5830110b44c7c89f51d4a3cc7cd5494a952609127d4b554e9c6320b72159f1b19ef380afc4061230444441c1cc1a3a4c888b7488eacf13d8889705d9e8ca8f838478754bc4d821d4652456ebba29190bfa39e6931e6cf292908b789aed4aa1)))))))
(br 86
(br 138
(br 100
(k 7 11 0x12a58b1c4f8c713e7f4d9dc4f9e68389f8b84d44cb9242a50a3529411ed370763c7c4f83fac4a38b8a3172b16393f16e4fcdc4d8c70ff3739cf418e4f96489a2844b1d4b2518eb990c4445cfe20492a7d4644c3a89dd7512a36382358e549d456d5220c299ed3e9d117599110a58fc953e106398f6359558e8909f9b863833c953e5d9d8c727e96494f30eb079f9fe42af)
(k 7 11 0x13351461aa44a8a55f852a54fe30ca551c5c618812554a444b358b1c28c5285bc447f589b4a9282aca562e1325894a5494116ef341d2a93132af04ba94b11623f926b745c46422349097e4aa64ae92a0ff1190a945562290ac58eb9))
(br 146
(br 100
(k 6 9 0x3ba229f2bc948852be020a54fa8c9502953ea344d163f1707758859abe0214ab32dc1ecfa9f0892953e07b2aa2566af8fc845155789a7a4c4b91f4a5908af47e020fe60c447721562c7)
(k 7 11 0x294b1162444a50c225cd6b149a2c5b94a484b72fc7f588b7294b14ac5c47499c456ea9222528998088558b1c45d3e638bf2ec4f92b1f31d4a1f44a94a1266d5f849a953f1714a1b44a6223bd740f71f45a56c645c459473b27e52987292293b2547d59b1d62c1))
(k 7 9 0x2e4950c94596f5d14a609d46095d64c0455cf3446664463e22675444888959cc7ebab116e588ea4a8c70fe33916935290b2bd93210b33056214250d3749b0652324508bf254b149b060225cb3294f30b19688ca5545798c9126a59cb063f17)))
(br 82
(br 142
(br 92
(br 99
(k 6 7 0x11f53cc1243110bf3ac2c43879d3d164d8f344642cf25a8f89cd3d6e1165f9d4cf88835aba90ccde6b1)
(k 7 12 0x42bcd1119e8cadc4b93a5dcbc25c8749a8c4b88725cb7a9afc8d90b33d6e79a724b4678875dd5d3233c934455224c33d0b5bcb44ba6e4dc45172109726cbb254bf4c933223152ed0e25f2d0a3a1c8f114594f051cdcbf88c544397ebb31be49093a6783fc450e33cb15bacc9698228d6218220c8b5bd2c36afc25d43216789b2fc3ce42a111b3f94f51cb62a28c29f395bc4c9cd2c929394aafe3f17))
(k 6 9 0x1c52525424d1f9291f3e88cc7c38a6259632934ac5c4ab1c5f91318ebf0a2ca632958b8bf4548c9175faedf2a104aac64ac9))
(br 92
(k 7 12 0x2829504ea8d7ef90875faa451b1c21df2549664a8f945d4616eb128d212548da9a88acc3e84a9fc44a8e5af9aaa0c4396611b2fe5af907f96a553212b173e582bb22206d88a1df24a83f947175990720e8d63b245189733c9326a9dc664224a4cc852a234b6a145f94656e4311549654d4439134d11a44c458ef3)
(k 6 8 0x9f2549292a5d9252553ef903aa553ec70f34a8bb11a9f7c89f3cd8ea11460a38bc951247d1b11e3fc1d2ac9)))
(k 7 12 0x4f962b304a692b159858c95f33309f8b91d27df2a33240a77b588b13f8c92c5461621a593251630723244bcc5ee2e838974757f119085b90ab10a38b90ac94a85b9831d0b79997e1e67b23c79ade43115490111acf146991015b91146d072dd9eb1598a311e518a35f9d48da231d2366089721d1ebb22226c8992b25f2b9))))))
(br 128
(br 86
(br 94
(br 138
(br 97
(k 6 9 0x1331ee47d0c117335f836a0483b051f6318e41c89b1e5a08f51c1c63c4cbf99d344c88b5fa264c447cce0f2111e11f0928436a65aa22caf23e0e23e8737)
(br 132
(k 6 10 0x3053e2cd63490599fc4789f59a8e7627e662a7339ed645266e599324dcb358b5418f5da1a7b1d09b23c5d2ce9bc8c9f518a1a6cb316647cddee1ad7f4d)
(br 76
(k 6 11 0x4b4aca843569b3b1624d8bf2c5728b29a0d71f41c9ba99318b9fcac9132c67627d362dc8b5cccc478599369f2bc5d8d68fb58576771f798aed660e29f3f1165bccc26dab3ba6c8415c9f35536c7)
(k 7 11 0x40b54b113635976a912e4fc8d2c556b90b12a8d52c4fa485523cd4364863d0ca1ac43fa35722043ccfab11e683946a9286c907f468a331cfa3a8f7594a1c74b136ae6ba8b116304fa11a8e93e8b648952c40fa9722d1a58c845e69aae845a3eb216e8b469633f0fa46d4da7a47535cccc2873f08d35cc4254a31ae871d649071439fd64498ae46cc4a1d357317))))
(br 130
(br 139
(k 6 9 0x16683c8412e5d60f434886b5c91341cfa07f2b86b17d629159ce422c9b4c94341d924fd2650d072269b1165bdacab358aba657731)
(br 97
(k 5 7 0x485132864e55731e272330423655a44a9a494953e4307)
(k 7 11 0x5f9b454cfe9e93f486b3070b154d22b30fe0feb91214b96e918d8b73590731d3641d390c1359073fcb44c48f3f91d35cfc265aa1ae0f21458b112e6b1215c8971366d4c89f649fcfb4f1438e91d98883a868b9e8b95c65a56c4dd3c55d1bacc7cb6a5b07908c706b98afc22e63072cc5da3a41e6296c7ea61526d184639ee2c4a983a2c47cb37b85f54a44649f69333)))
(br 106
(k 7 13 0xb309fc4d1baca6418e4b9f4c318e992ac644de2e5f8a1899660d67bc8c5fc6c4e4bf98c5c23e265987f839ee5f9591f441ece911373135c853220447bdc2457f1b1762ccbf3dd024cc5e124846b28c8b9862fc909ad32550bf40c26334d1868b8b11b67e136ae9668128618e6e91a461226cbf12ea112e5984b9acbf36a2d331d)
(k 7 10 0x10730c91a0e61ae431eca9990b53448cb33f9835384a14162914588b6489f9439190b83a2d722cd074c463a0eb94c9432ccc141d2984a544dd1f798c7a193f07f9f983438b8c1618b72fc5197e6307f3dcb112e5b9ae9f3f0f79f828ecb43949332b33f4c6271742830ae42651e8f8c7a1c8ca19221fc289ac1be86615c992970fe13f1f63936c11924cacd2b1d))))
(br 99
(br 106
(k 7 9 0x1367d0de3d8ea8b24709091a6313488754db0c2444d3d898d14a2a6616204752a62724d3aa65371f0fa5b902618b1262811311f503494589930e160b38ba047526536a120e5985fa64f6264a18aec8e3e754d8408f69b20e951393da44d6af)
(k 7 12 0x2544b91f3d9170530c61a168f95e9911f8e8c382b0444cfaa19661150b2cd0a42455c9482a2a92a2c7d1153590b484f64e55d50d16b98f942b113622c9b6193330e0a157430c31f55685c1c1f5561874345c4ca1881358ea9b969431f45c8fb0724a458fab320a2047b358ea9b42885acca19aca1a4a9b5781373382c1c56e8a26c7b2ae2b4320a90c963ec9))
(br 139
(br 106
(br 87
(k 7 11 0x11f2ec5da6c47d19919ac4d89b5d891358fe136bb1ae8b071362973716e66a8b073597e2de3e7b1368987b26e3e9f091358bf47d2e2ec2668a6b83a544c8c93f96b102649331b35890a341ee269188498c619da0490913aba6576b3)
(k 7 11 0x9512e3f8f6b309766aec3241bd1ab34ba6c5f85716e5f9ac7f8da3e07f4f87f4db24988918fadcbf212588fa47d9a4d8cd136b1a28feb39d9dc1ecb15f866d342c68b490cd58933214f890a8b1f2924ee8ab126d665348f8bfa5937451315f9671d07fa6889a2b3502a1))
(br 130
(k 7 11 0xc32ac46d66b1296c917e8994526e86274572c44d9fd673b1825c84fc4cbf05fa4acd622cc5492ab95b8b32c51d22659a7d92851315f9310a92568698ae60e9306b8398644d072cd92af0b127d122a48aa5483c85721314954536aad8241c8e89b4ee8b43495931f)
(br 138
(k 6 9 0x47c8f8a9282954851a48457a3a954cae447eb21dcb3a49434ec9512b1f5cac441d4352cee2869b2ce761ac79941566868b2ac4849f3ca6e3e1fc4d8d7211664fa8d5ec9)
(k 7 10 0x14347ca1a3e30e0e2dd4359a04a19433b93f508c18f84a63e8b116559de0e50cb2dad3b59ac4a18d68f966c91465492a50c50a62bf131429431308dac4c942aceae26ea11e68dcc424d7260d0c50d62b3b2852d3342864d2d334a84dbcd43a2b063f1d17e5c8b9469322868528693284a293e3692a4ee431f23a2caa147c0f277b2ced9ab358866acc9b2424d87f59cec48566af19a90c7d9325))))
(br 144
(br 106
(k 7 10 0x3ba3e5097c47d629714d4092558acc50a4a15e7d285871908b116b70d6c33b88b2dcb330d4230d5e790b39293b1174f0f2c3098c7cb39dc94ee26d1f276b357b244d97e5989f2ce3e23cc32fd262cd4241c9f276514d64953b5dacd5e99)
(br 100
(k 6 11 0x79c550519a5493b3356725009ba4c151599c7de622a1f49b82cccc38384d967330aba388b26ea71f0b111e7b27c538f85559cee4a770d64f96627715ae93741d8647c6b23e9f0619dace4aaf)
(k 7 11 0x126579d44588b5b87761c148290596a3e15e491855954c7b4752a99096c15158f89d89dd962a4b60b1f45ac461a8a8e90747c47d129f08b5bace0a12f1f145415258f94307082a4a898fa7c4e549828135130592acd62cd)))
(br 89
(br 164
(k 7 12 0x1452dca2ac48da664b52aa2b249d93b4cc55885a6a2d93151333b96e0839bc5f4291b3bccd6222c9b20e8db35930501eca39da364551bad8fe7712748cde64abe82286664541033ba298c46d9a0c67957d3612d5)
(k 7 10 0x1020999dd030555b3442a5a2164a2144ccef0508ca148a214a136c959ab113b8a93b8293b928cd0fa287454159b330d62c44ab3666414cd254ff2542892d14829fd5ec912566936495625084caec1e4c9929fd5ed5))
(k 5 6 0x8e9715060ab708b3b90527cfa0d6494d8929ac35d155ec9))))))
(br 89
(br 106
(br 94
(br 76
(k 7 11 0x10526ab126abf1134392a213355889aced7e9ed5c8391e10a695f913438bb21c36a6d3f3326a1a46f1ad1b0d23bcee2e2bc971de461f53ea3036a6c8798a3a3489eabb3b19e5f90e8b38810ea36792e6910e6110e4b955421cc4923a614a84b9ac36aecfb21)
(br 132
(k 6 9 0x19a519f41acbb9aa5409a9b5f8851f44d4248db495f935462ec5dc752a8108710e9b1769f3e92ab1)
(k 7 12 0x26c4dd36839f49507d4f8532fc9b33421d367d9c89b26a82c1c5b931839154d4ba26b0791d6425c89a1d36254615fce4d33307d8a93b2ee6a2436b2ec5192129cec9893190c6cb59318d9219d9cc33d134d8971fe0e19e35c6cef23348bf17ecd12a509f446cee1f53614681214955f9643b89da8c4093451a26a12543f8b67d4d82ca74a12557e699c81f5024de3b6b27e204679a69b3b11340aee3317)))
(br 80
(br 139
(k 7 11 0xb144c5189b90a268d2a2a48b72fcb14864a09cd9d469097f3b9aa748d93b46ece4ed1b13a3ec1e4227d0746490a7699a6e2613ba3a66815fd3426cbf4ca331d0576790e2728ca14b11479287f51c6ba2964f610292a248fafc58c66764e636cd)
(k 7 9 0xa6a7acf22627b0b93a468eb1c2359f2109b2fcd22fc5fade7617e691f4c61212fe27392368a94989a250e2fcc74cccc3e92a13ab1045dc4b2cd0cd8ca0e959f8a32fd390952c67f199a8668e43eac44ed4d4e919669a446a664325))
(br 87
(k 7 10 0x66c9549484335135dc5c67a2e2fd0740a54335390bf9c9a444d769dc662e1fca326a90c94334bfab93b90947173ca7418e46e4a958e855d219eaec9d89ccf6ae42d8e4d52351b3cfa10f35117a2a544a90b0533ccee8aadc84518734a90b27a4d8ef3b0ef2390b3d1a28c928bf9dc853a99)
(br 143
(br 76
(k 6 10 0x47c1c4b87d0ee6d67ac44da8c9c936bf17e4f92e2fc97097348faa39dc5c25d76678cf13b679a49da6c4b93e6d1f6ba17f3927d3b2109aa735d8583cb3d36c7)
(k 7 11 0x90cec27d764dc5c669364f88ba0b5d13ecd449094d5051771746b044251225c9f26e3a19e891128ba5c45d129f66842a7cfab122e26c7d058a5cc7369a6ba20a67b1d178e8632dd3b33c4b8fe27d771766a549c8f223705449072dc4d9e4918972fd07ac8bf9c9a482a26660bf34a433992939089242694baee2e9d))
(br 66
(k 7 11 0x24685a653310e476822373d99cfc476660b167c8d4d1825897f1d84cd44e6264d91d8dc5c336829985fc266a2c42267f608bf33d334d0bf2d946464fe9d0954484ace4cf5fa32cd8bcec27d6246827e265fb069a09f589f67a1165bccc2dcbf2d9461a4ff174e883a0a9ec8d192462fe6607b27d123ed35459dc5c1accf51844c153d99c6d9b49)
(br 59
(k 7 11 0x45c8b91760a3446d124595b46d9a26c8da7cfab120a48d1ba088919a592426916e7f8ba743f83364a19a9f19a3ea8e2e84a25820a3449b416e2e45b344f9467d5881e642cf1465899e7d2ba27c8712d122bab12fd21679b532242690d290a64ad8ff4106926643250ae14c7d22c9b3fc5d3b3b)
(k 7 10 0x5fa8c97064a8d1225c22d768733d368d0a34b852512976688711744d3743a6cfab124a2c4cfae9214651719f2566a5426d762eca31b5120c221d1abb478894b8b3ab26d2324dc859e11baea257e992324d89b4b82552192c656e4cc8ca42990e645c5c4c88b58c957e9d)))))))
(br 94
(br 131
(br 138
(k 6 10 0x2434d1721469fc6e2e12b4384d948ba1217666b10d25c91628e1221233d329b13faca0a060d5561aca0a6999a2ef753)
(k 7 14 0x1091c448e66852129981a427e9134c2d175d25291ccc91c252b2d232848b12ae2e1fc28c858ba12a99ac8b86b84a3484ac44a89546962bb9182ee468d2a6255365597669116b199847cce17350714697244ca1aa72334891a34b154d324d49a8999fc8450d565d8afcfd4707fbbd0c2dd4e37398b855a46b5949668711ad6e8d29219b39aaac4438fe669492e49909b3945d4e6705))
(br 96
(br 77
(k 6 9 0x1133dc8485f8ea549987d58946213431423eccdee267432668ba135728d2b352122562e254b112e4fc4e6649d1726ef751c544692a458c907f34ce62e095439ef3328d3305)
(k 7 12 0x41443a6428e2a7d0d65889f3fa144ce2a969179a88dc5e3a95099216c20fa6696f3322a82a2eb6454b0c1676287172b6a1c248ea6a8aa0b335591d33451845cd23ed66664ca13151328bc1636771320ff090ff17429151ee47947353e89aa3b5728d2b19))
(br 91
(br 76
(k 6 8 0xd2414e2464e62e5352868dc542e491adc14ee9d0ee4752a45c739a851ced1b8ab3c4153591919254adcd4a1a3715a9899d6c3b97f1b8ea166b)
(k 7 10 0x10b4742e67a8ea548590b488bf3490b5ccd464973150694a9398f84a9a4308d2b99a82e66b4d0bf9ace41ad0a1a52b6199a2c23a95b085c93e1fcd335172584ff059d8911fc9cac28d07fa1c7556114bf8dc5c5f89ea3417e4da6a062a146459acb093d9c9fd2a12a7f1726b13e55831a527f9e8955f9850b09))
(br 141
(k 7 11 0xee4e52f051731522b0912e8b9391c47d077a1c5e0a1732324ad4e4e5346113e43926cf0905d3bace5fc5e2aa30a64d97e1f4cd2a6b93b951334bf438438ef5327b1d11a58863a9c561226c3f9567759cbf8ba142673f45cbf8e91d4a89e8ef331363b89cd6d7f5323e1dc97adc844fe43178284ba2f3313e2b8ee8ba8e2a99)
(k 5 7 0x15345c8ca128bcd45747ba53099693b1ee9b42e6a9513603f97ed69b8b82d7334dc5e2705)))))
(br 102
(br 130
(k 7 11 0x12119e24425e933345d0b1b13b46e3e46e9219267a268fa24bf8ba8c998779286493e892fd1f8bb044ee420fe58cec5fa1446a771f8b8bf113a49612c6767721492c7d16b712d214a1a671f4599e28d92514a29339fcb446d4622d0b4958899c8499c7c4e62e2743ea34b199d255707)
(br 146
(k 7 11 0x8fa5450b3cab08fa56520594e8b73594c8ba427741d5627eb912b411422252b2967a346089d9649d9156e41c839b50a4ed1b10a89465078ba42b107d2244f9468d22e852c88b9dc2ecab4bc1c8a09f5b91e51a245b91e51a364214c8ba3e892a6b2c1d2ac9)
(k 7 10 0x474b71931b41e6623494a8284ac48d896b051b41e66c9a494341c589936b4ec2ad82a1867d0e371d8ba1483917679655b8a310996a3eb727a23eb733e0e60ca51a22ecf11734adcc18e90945ca4a7a44c6c2672d44b0496c1d9295)))
(br 130
(br 96
(k 6 10 0x18eb147431d92515632d26644eba929254ce5a23f3323f259a89b16e588fe772765dc7e2e8d2664ca4a16e4f9627726cbf8b8349729928683ccd2596883ccc5cc9499c5e3e9d)
(k 7 11 0x12e4a93a9928c41e6a0d3074aa141fd1e25d3223d2a1623fc950720f351223fc5d0aab0a1c7d2a2551e2a70746d0acf0fe8f84cc7c2ad164c9dd1a174992c41dd164ccb44cc7d3a41c2c4b635a2cad8d69942adc2149945e3618f2d11231d371f9291f24a5755199cb60ec9))
(k 5 7 0x484f7a6a3490946990f7558f728d1a28d32c122e41cb74c8a48839a6b33328d82b1)))))
(br 95
(br 94
(br 131
(br 69
(k 6 9 0x147049eb735618c74d49ac7ebb0b13584849cd62e26a691223493254c2cd5aed2c8aa0a2166a6a8829ab1727a8ad4c349324795556d428fcd4ba14247a3f3518658c167333)
(k 7 12 0x1a4a93593753354b1069519394897221d42610814d6f646c9ac2ece42d8e22a5d4e6a699162b2a2a6a84dccc31d2e6b0909b9986b1465c9d51e03aa3c839ac2cc606790a4f0b126479071bb3854a0c99a4e9b0d5455024c5071ba9b0c456a614335414d599915155508a1554d735a5810f5357eab3914d6acc63717))
(br 103
(k 7 11 0x11f45d3b26b0b22a8b916b28994244d5322153526a9545ce616b71164dd1722e91508264af370de4dcd717518156328aa6423e6b091425b82ca04991426951c5e760874c916b111630d22a121261932a385b544d4d58c884d6c849334b8e884c644090a4cc567626e3ef328e35447b0c11f4f61c84ee2d73114648d544989baaa62c3a994f55442a2a6acc62f1b)
(br 138
(k 6 9 0x15b35ccc84cec30e322061219c22d864da8c4ee4236a3d32d522e0c7ad9ac9b9982c5729916749963099dbcc28e9e354b184931618c327c548874c89721cb75cd4e664cc2e499aa8934acc62f1b)
(br 75
(k 7 11 0x15329b3b25a9ac2c08bcd69b334593541445e6b4d9d9654d49aa9e84a674d85adc2428eccd09358c345d36f3030cd284ccd3647c475162c4a135cceb647d194242869b179d89909990a334d23223c61d6e428fce616d50d58487541450b558635423cea285aac30a16aa66421225c86b34d5450a6220c6baaa646aa621335baab0ea629b5510a6acc62f1b)
(k 6 8 0x2648ba144c90a47d179a89982bcc1a53a1169f4cb54829095b93347517799171422671713550a2d3a69425aa5f)))))
(br 106
(br 99
(k 6 8 0x2164dc7c44936c1272af0f645a16266932c899a4cd62171d8fac426525116858532653648cce7a25c9ab063aa1)
(br 139
(k 7 11 0x98cec4dc7cc15189d9dc4c8ee67c7d626d1329895e1095da545d93e998fc742253e1648927d221771f4ab344d8d6988a31318d9de925a45905934cc67620e5920e6b2555e1329ca8c83d2c25d024faec28d029b8fa74051d1c44cce9a8110214ca341cd28b4e8bca64304cfa5c663a0cf41e968b14d44a7c8391229b3967a059aa1)
(k 7 10 0x609425d126455199d84da663e6d276244bb8fa7413b3ba64da66919264619328a9653a335422643689ab104d349072c8599da748e82cb3d9a20e591a53aa145931143070694e99a33633251319d926588932c466b3d428b09b1a4da24ccf8ea652b21)))
(k 7 10 0xc758cb48bc7451562162c79688fc5e3ac11624853216e47c9741d332108b1ad6f17828b129e92a669f162165314ed1f82c5d829d09f3a92a33e3a28c9d93ab715b44a7e0a1e62860e810a125de625d6e24d1f2858267c742151f2056e224c14fc162ecd)))
(br 94
(br 131
(br 154
(k 7 11 0x4cca150c518752e88b285329b18658aac5362e848a34590a14358a2d334b1870b05b98e8b2ac429329b348852651a0691b5169958a173f21208b3fd3d333484ca6c84aad1a1d4ab13a3aa2d8622d330ea51b0e168f)
(k 7 12 0x2a685a548991e9fa14217714a84790b4a90a8b30ecb2d099a7a492149888d30cb1a7a66b22128ba16ca4cc908b709e8f9988f61c4c486ca26ea68711e45c85b2aa623d86a3a6c5416e45a651e9f8a5c853f96899a1491a667a45cc32a622e2e8503fd4d169998859e364da648b226c304d91695126ab1fe861169b2ae63170a38d916559f430c61a643f99e6990a3e7305))
(br 121
(k 7 11 0x23a9da5c8ca424fd4b22e3acf24629f338a848a673f8ea3218735090a96774fcd645c766e8f155174476668512a9a90b374b9374d4475154ccfd21679370eb2122a82cfd1e9b04da5e664c521829334c523242cf9a84d5331922e486664cd0a163334848da8d32772aa4790a5548f4ca6e2b1f)
(br 91
(k 6 9 0xcf23a8ad6d3b1339fc2c859161ad0922e868f22a9a8cf0cfaa9acca4d5158c882c8c45e0a8dc548493245b3cef1f1053b8d6216830854153245a2e6b4b831e9a8b0d23b88d35a662b13)
(k 7 10 0x41454e5a9a85f23d1382c8c44d564d505254854d93585a5c4152e42536899339f9154162e48c49a5c8bc55461213b8d661a5c25e2b1f053e2e878a895127a9a3b5510f1567a6d3233c9712e9519f05043c549799899c544d92f054ccfd1f1b))))
(br 102
(k 5 8 0x92b245b9e64160e23ec90a32de3e1436583ac64a8b03ba0ac1243258fa0e3248fc752b17)
(br 130
(br 99
(k 5 6 0x33c5bc4c92c7c98a3e26c679628b9688b19e499ecfb07)
(k 7 11 0x2dc9b41c4ce0f1f28630626839078fa748fa0e47c3e8a7c8e5a8fc1d1b211166181dde660b3c45adc30d825bc4c0fa92da5339fa428f16e6194d4845b5590633cb72acbe4851f0746aa448e86928cf2de3e505718389b44c5bc1e7e1324c4cf92c7c2bd1fae89996c1e422ae3f9924ed0c11b395b9831305862b435b822d6e7726d831f15e0feaf47d1a2dcb14ec1e2e95))
(k 5 8 0x4967616ec92c4998fa2c163253ce3e83842b252b17060a34909a56ea9)))))))
(br 131
(br 86
(br 94
(br 88
(br 99
(k 7 14 0x1211467d30c9192394a3e4a6b649d134646b56c358c3adca49e929aaccd1fb188ca535523e8c9294667f3d2295b179464d68fa443c9f48fae6428b1192f847cadca68a9e97d490fb05bc88d0d6911f642ab05ccf43ed249ca5355998a3292aaa2d870b)
(k 7 11 0x484a49843a8df17292909552d6a786f91d26528ca2c6aa2a255670922eaa8a9c245550555c5cbe911498288b8a92145c7ea2e3eb905f489174b89154c8dc5d2627294d5496a3e94c644ca7a9c8fd8cd4c1567a297455555bbc8a2aca9130e32415154b53d5cc844552d52d0b239059cd2516bf))
(br 93
(br 139
(k 5 7 0x67186831ac6aadc44d423c9221226b468a4a3279265aa97)
(br 144
(k 6 9 0xb71153569e7d11535494ccc92354f22dd528b0c27e89585929a2899cc60a1754f0fb0b2362a244972bdaa99142488671ad324f53f3ccf220d5ec3)
(k 7 12 0x2dcb3166478d50d542d2f15a79f425582489520ff153c88d11a85a26fd35485c569e4a45baa48f9e6668b12323f3397a2a1e43c9d5156ac244cd3d11627c4d0527a7947b0c232913cc9791a6aa6d1644cd54146acf4a7a67153e889cbd0b253052164c51b1513d8ca2ad54c8596269b22af32bd873f)))
(br 133
(k 7 11 0x16635a94b90ea6a8a491911f49b8d3e2a7d1fa1aa3ad24f2548750a53a840b1e2b5d8c8950ce96926a59492d29f155ca2c14aa14b95e4582ea0c6b5b8b8cf44a4bb551175d49a645788b5f885284c128a792e447a7e3babc1728f31916bf14645b1ceac3)
(br 73
(k 7 10 0x2b6264b97ea2c3b95b1de4226ea617cbf17eb945ccca59ab0920a3f6971715618705ad88d20ac38dca4a5a126a88b46d862b6425564d9172f212d52b68db0cba22d17149466b68db0c2fd162148b61ae6cb15)
(k 6 11 0x1650b9b2a2c1bc409728bb2a6c54e124c8fa42447a267d11eb955864972611f415c6fa9c24994d929424a9cc4639471918e7d1e62ba6cb945cbc3e8ab22d728d15e5987d264d64588126536d5)))))
(br 99
(br 88
(k 7 13 0x30adca306f4b96e61d6c889178f8266971f90896a2218715a4d0c619ac7d0c23ec7d92599ec455052b68ab54ee296772cc6b22a949fd33969254b49986b79d25424bd2945494a2a7f15392a93338885f4954912c92a0a4b62ea495b90ae63e8b08f914b3928b3a489564aac61a821874913f49cc32ab33a4a144ce925cc44a18a9ab0b)
(k 7 12 0x24a3db2492992ab0f6d520a46871529720fa45a84996a8af052c4455c7d2e24b111023a94b1f267494d984255369964861b2430d42d51328892f1334b649aa7b18652840a85aa8b11a10a0be618fa943bb0d92ab44c545c8852943a9f451b0c996483aae406b428ee57d04de2553228c6b61b262a112770a4a2d433306b45b0c5f8af4aa65ab0b))
(br 139
(br 138
(k 7 8 0x4144aa9459ac424c8b58afc255365587f30d6e26c6b0b3469fd5ec91495f95e526e22fca4ac48894b57aee8a1930549446d6645d24fed51622c56e2c57e5485dd2423f4958d944b5635911247d43b2d052ab9)
(br 143
(k 7 11 0x12d1720975d95749a2ac42cab958992fd14b9685dcce82aa8418d6b70b922666a5aac99aee9232464cce630504dd4e4233505324a29664e5454aac6472504ea922bd2a6b5b8832557e1fd3628a4b692a0c8c152465494aabe5b4b0cd26ccd76d5)
(br 148
(k 6 9 0x3248dac4588a55f992fd0b73d86b618c3928b3284af5d86b28a9290a3f54550a2c8890a525115bacc8d949559dd62cd)
(k 7 13 0x3cc5054abf186af29620ca90d6952cd5ed5090c45499291b9692a23637956cd599114144abf445a37252968d9732d5fac4589111929d29215677aaac65a0959ca5a0a13ac8539aaac5fa324c31315cadcbb08b1dc0be8b668c9b6a8b430571bc7766ace92334a4a1493aaac60a1fc44d1458a85ab33))))
(br 144
(br 106
(k 7 10 0x525190eec919a528935f90b1193aa7abb57a6424a9d5796e0919ea4a98abd761769306b85976af61aa41fd9219a9d20ab137840a74bb2c4c93e8b10494955ebb4cacc588c38590b2ecb141458882d257679176a988879a74b15082c4d6b72324cafd268b)
(br 102
(k 7 11 0x57a64265258fb244942e4999ec2c5c8a4c144cc94b2bb8889929542216ab22282adca58f899a172d4449988992c7c3ce4aa112d47c96d54eeb758a2c8fa1655885a3e895290b648a5133a4c1482c9562b3)
(k 7 10 0x2945d86f8a95949492adb418fc144cd258fac41fd2611ebb8f95e9910561aa44560a4c9622945dc14b14989929492ac4225564b4bf2695b499411774958c163e2ecb11e71f1624cd768fc1452905588b12f6bf4c9e60ea8f55c56228b12e548a55987d14a2964ab38888f87d2e667050de4c9871507f4d9134cd57253b88292f92a74455253facd5ec9)))
(br 89
(k 7 10 0x85888c2d5652b34578fe3f496b3616c9026d927f8a86f858af5db544c9165088b6689b1565524437956cd92885a228b2656eb113a335562ed4a494cd414ab0fe5594a494df1516f0b6484163e89066c16669d0bf45c2c20b338895ebb6a8a3a3f250a2ccd9a3348dadcbf92ca49282aaca8566aac16e368ef33668fa156cd37c156349)
(k 5 7 0x4ecce0ab70932ee0a57b0c4cc26e67051864dc953ac90c38a8c385861abd76d5))))))
(br 92
(br 94
(br 138
(k 7 12 0x10907f12e932c636264c385a844b86f5f8fd1b4bf588fe4cd4b67a2c8f85594d0e0cec322d7e1570927ec32c28b478ab15685a8c30d1630e16255568fa788b214618c345a3c8e7516e29e9b2ae2e45c3f9c485a666207f46a5e85d3e7ac909093c9528c9ea4263ac4930f25892aa78478a64ad248c92b35053828f24acc6f6cf4588ba67652c5561b4a30cfa98939fc845f99e53c9f9176547ccd36f3)
(br 133
(k 6 10 0x8b1f49919247c90cccc39c87cd1e62fd0c952864a949896645d966610a830a3d951e7561cb4a483ad86720b723d164c88f3ea4423e8e75a78832fc4e8473aa3c28d4247ce58735)
(br 103
(k 7 13 0x4a92d4f60a5ed3352e8e41423e6a7512148d1f7e88d30cb19a9270cf2382d6c595fa23e6a17c8323e0b4b9c846987350b191a3e23e430579a2c23e6a23e0a52c45e0a4aa45fa214a525490bf4214c21a62f056488d30c9088511e8b99c15e69b15e4991e599353a9214b43a96223d87351863e96647c16722ca9eacc96a0a9ea6d931b)
(br 88
(k 7 9 0x7755966852725ac42a2c2cd0aaba3cb451c95968c325672fd1473ce922224288b4ca444ce3ef39e91346d170c761cf48b8fa59cce7305142599fa116fd8f8932cc6192c28d223a8ce8b10e59aae8f35)
(k 7 11 0x90a2f6529651ecaa52cafd13d99a373512222de70503890a47d243360b3911ec98d83f53190a23471657e88f8288f5b66b3920af3458fd1170511e23df2c914247a0af34d89910611f3527b05489e68b1fa3f4de45a6e3e9d)))))
(br 102
(br 89
(k 7 9 0x8fa750b2ac444f91570548b3c67a0a1349291b829dc55a1522b113512af9414f61433546962bb02459e58aae5a17622e8567cb52a09155b3cbb25a45c42cce92b18288d956b109555b3c1a52e4aaee4ac9)
(br 124
(k 5 7 0x25acf15e106af67d1c2567a0ab9ea148599e9596b249e8999a899969352551ebb)
(k 7 10 0x16e55c7cbb24a2645da366a2760acf25a272216674982896a22590bb33ecaa147e4a47d33287472ee6ab10cf0cf4ec962211f559428d222508f342d538fa666a22250a3f3508fa5c8a3ccab255881f556bb2c447b3c2ac995d95379c7e0b211473cd9e33d7642c19c759c9e6cf08f5793d5088f20e3ebb4c842e5a8fc859295)))
(br 126
(br 100
(k 6 8 0x18d4b2d1762c4cf3bc942263e5899e8582948d4cc7c42932cf4db1ca48fe1fe4a33d4a524f91570b2167f20acf22e46cab92ac50ab3)
(br 93
(k 7 10 0x8fa64b109b4b89347d9e8d126508678fa945260a58843cd48fc1433ac51a2854b17034aae0a1a434cd54a4148ad653207f21d336723e8b58867a342347b8fc144987b8f942a515e24caf3e94219c7b8fac62e950954151a4d4954c94a28562b32666188f2c499b3e4a133678b358c951a19f2514249a2c9e8932bea2992a299c5d2a24cb32ca22c63a7a925fa854af9)
(br 72
(k 6 8 0x2cc9aa642cd6e22e52e42b78f83da543d8fa47d16b367c144984ecd63e2bc82c7c22e8e2ac929ee3f174a82364a829dc8559ac485842cf449a66a3c956246c49a372524a58a142ea559ef9)
(k 7 11 0x11624d8ea50ab4a845e0a90a2d4acf10a9a8a147e420a1c7d564dc5d2a56c8fa2d8eb122e6783dc5d6211a52b3c8291f67896dacc38bac5161870b0854c9258bac413cb145885a5b3df24148fa2cc708b31c13a9582c5d9e08f917474ac5d0558d2c4a8a559c2e7283))))
(br 130
(br 78
(k 7 11 0x4cd471319987f67a3e91122bb25a499e61627d23e92126bb3ce6251c4caecf38fc844ce6208f34b3c96b24b19291f1ec3489c9d4bb3db3cc92c62e951161ed9e26c8b04dc7e4244667257980f72145b3cc35daa48d845b3c2468b67877446668fadd221333db3d76b3)
(br 70
(k 7 11 0x11659ac4adb3c292b39e88f22c1feca2876545c5cad9064db1c22eca9e906b367ce45883ac85562accf54890ac4486924865a8fb3d16156b133d67471268f91f33c9345844c5447b3d5208b3eac43d916cf63bcc9291f2bd324c51f8b93347c49a228fc85162429fa3d5224699b3d66bb)
(k 7 10 0x47c21c85999467d11f3a97622a5dc4447c7cfb210f38f926678439f576a919e5887f2c442b3d925dacc1ec9b6487d79b1c4c847d16b123e9963863b3c63c7cba51cc907f64c54528ea484c73486f45c59a2cf6cf25e2429934867accf6bb1672c8c9133218f86959ac65a23e9eaec92899accc79eb3c679e626577150913d932116c742ac4fa95)))
(br 82
(k 7 10 0xfb210938ba549092644aa43f99eb30da11e9d2927d9091f4b52a2fd52752969087d2648fa3699c5d2a444cf0871ecfabf5488759aec4a899c7c5f9471154847d333511650d3414cab45c464207d67a2c9363bcc968429fc4859e214fe6d0da1fd2b2d5987b28cb309596a6d8ec9)
(k 6 9 0x33c9916626516b122e54986679d44c91e1326d26b33133216784ac5cb31669958aec16d4397f338893112a6d28e2e2c49905345c4642f322ec9))))))
(br 95
(br 94
(br 80
(k 7 11 0x54d4911e4bb0c43927170954584aa2d621f4fd1468d9371709723c938d89718e164db0ceb391861c52685917678c32a69aa2c47c94cceaa253554986b26c8b67c5cba45cc324c26c8b8b88b61b3c25535459870b9ca444cc84c551727a4266a1f62b5b3582fa3e8ac5d36f3)
(br 74
(k 7 10 0x2969333079265063e499c2e7279a4c8f8711a6161a5295253922e66117474e4f32668fa462e9d10a0cf0b5189126d0b9989b8b834931576173913194a323e48ca2f5342e729145b3c12d0649859cce164e49122e45c9990bcd360d283133a39d46aa4516b1)
(k 7 11 0x13904dc55e69cb3c146912aa9d2a4ea8a84ea94d545532275290b2ce696cf8b955236932aa9c9e61d636cf26e274339d68f0b61854a2c6a8911d6168aa4c54906555354889b798a329672cf132354854986d2453645ac4fb19)))
(br 106
(br 93
(k 7 11 0x1330d21f5622c6332528e9e831abef6992224987d58a2c5789d4494d274b1aae8989da5cb6324cd114584b9a48c9653107ba5c7c30abd2b17045e5a99494e218c494d288a751252d1b24c849328babd2af928e25a8fa66161321a4af4ac84b58953d933578d84cc948f834b3e92951259a85b13b1122269a4a2666b3)
(br 121
(k 5 7 0x2c48925a8aa84678a3c6499588b18ba5424d4224a90cf562c7)
(k 7 11 0x8b5893315e9950a544b47d458b107b5895f194ac5c4a8c34951750be44c91922cf90998cacd3a0b326c8b399f56224c3ca744cb3c8b84b22ce61a5091198b9748ca1273aaac52a3f44aa94214698d89985acc589f24b4cf0d33310a8fc6c99c2d6663d55128313a525626784aac44e99ea14588b08b50b3df212b1f142214a14ab3e2e284891330b0899eac58e91)))
(br 102
(k 7 11 0x23e8992a9415e75858a1678af5da64618956790b24a6930c47d22b74e867a548597689444858955bc7d32204c31769950a2c1538f9868b4e8a31324a8b7489428b678cf0f64aa95771708b42d3a2749aa543d902a16791b42c4e95367a169121221e224445253544984f6bb52acc4a8aaa2257a644c92222caf44b0e162649d2559e254112998ca9576f9)
(k 6 7 0x1767d07d5dc5cc71175d9e651a742764a3ccbb4ac142c52a12aa52c4a17c858a54b312a50be576fd))))
(br 100
(br 74
(k 7 11 0x3e9ab3d16592b344f5aa1627d0fb3d8290919e559772566c7c42d8ea48c71fe4a22423e4abb11b92b3c679a40fa85a48851a64ab18290b24a9eac443aedaa2168911e2350ebb0d245d0acf66cb442e52066a36361f616cf13238aee7a216a32ec859fe2abd)
(k 7 12 0x2a65dc142bd3d5db5489a42828c1415aa0fa85414cd07d4d932d59ea2452882a942163655b359e2949eb5422e974687f21d4acd5d89123445d1a2148dabdfa2c50523e99c865aa505b1a53652b5448418e3e0d2a3214af67d263625c3dabd76cd448ab20a296431b1563f90a548ab63ac47c96254cb18299acf1fa66821e67110738da46af6aaecfb25))
(br 93
(br 106
(br 74
(k 6 10 0x4cc2c52e1b44ca3422e666143933679a44f44ccd2cf478694bc7c3191e0fa7f67845ac4611333d43af49e93d0c2a8947678999edaca0a7a9f98e3621c7385892d5ca0a7b632a29ea6646af)
(k 7 9 0x2c4a90cd67a9457889cf57a9922e8491317b3d4c843a945799e4f50ea908dc855e99929c44792e21c5d10f13466220f69d22691a655e10e4792f4f48c438c14b933315e9f43354a44ccd41466b3d1e293052c4cd1498299a694b8b1264496264153d99c450e89))
(k 7 11 0xfd21c09298513173d889254849c511438875888c8b192a74a504951f29349f29511146c92c8499c5c5243ec949599cd4f6a167b34133054551a8586690ec110689a644d5154c899589f44c92342e8a22eca52a2a718c8486168319a7122620c7d4ca5d420c697132cf2527c9091f432a2c99a6a7e9858227af913327b2342e5a8b4ca1c2653367a3d2abd))
(br 72
(br 102
(k 7 11 0x46d6ea50f65e895494272bd4a91192ccc55a371f5ba742324aadd162acfb0b1178c88b16f1b2ae4ab1029692555499accc55a36aac5d421f4652168ba963207b9ad24a523646616bd1174284790f1b22d7af94a92d444b11ed490588d34999aac23469a4929464a9ce48a0fb4958c6e4acf)
(k 6 9 0x82b3cb119e588cf38c649a94a4e93567a8416f33348fd4f5f20c29ea528b0b745a76161f27d45c8b6788ba1245a1d6295))
(k 7 11 0x5b8f6b109528666254a10b19292a15d433345b3c5093a13319254a10cd4f5433367962bd1621429291733678998c73dac42849286990a2e66cfaab542754a6a89528450a757a294691f4a12f4928872f6321336aa1d42cd58c6c4cd9e1a48c8b134a2ca29318c92a3494a990b1aa915464f9a7a727d5e85897a3e4bd4ace45ea73191424a499b3c5ae32bd458b1162bd3ed559b0b)))))))
(br 95
(br 140
(br 106
(br 93
(br 139
(k 6 10 0x38a744b4d2950b112ea51e6aba74d244e222644ca744c8f34e89d56a0443a555f470cd134819b54a26d4b3cd3a3349d1b5124c444583373e93b1827d206b34c52b5129654eae58c98d4de71f)
(k 7 10 0x9296c16e1246c36cee4a1b45b9aacc2633728e699689bacd5e33c12e7d5993125acf4a9a69e0fa9f19e9503ea655e16233d3b4734ace4b210448e29d92827cb3a386721ecf3b08711227d2a67b3cb427cb39da27574cbe49e840b3d3d9d8fd47d2e19e592769ab04ada3619e268fa648d8569368f2cc609f67725ab88f2e29aa9a7d0fa2251e0ae9921d6660c942b68aa6c266f03))
(br 103
(br 121
(k 5 8 0x49426f5353d328484bcdd86bd1323b85b46d0e4ecab9ad2f03)
(br 142
(k 5 6 0x142c3217350831428b28e95a5c5c49eb625e1703)
(k 7 12 0x1034b8f90992dc0eaf3b28628c972cb579d852d951fa5c5c0ef17a5858a2cb31324e96252c5e7604cbf4d266a54296a161af428c5b50be43e9423349751c5ceb470992c49d2843e93a818b84bac49d2949290245a86062649d5989930c619d419d421e562335467d5e90308b28a7ed4d7a2768b90a06216679ad3c818cd90c949083caf54651c977e87e9a47d146cd3ac5d2b39)))
(br 133
(k 7 10 0x96c8420e5af940c7ca062c57a1d481c745ea06ad369490973eaf5462f44ba741dd3228d421f52e750ce2c45ea06994bab6434f0da44858ab69215ab15e858912834742268aad818a5254a3c74ad63c245095a4de0609d284eb477c856c54f907550a5d7ac3)
(br 88
(k 7 11 0x22cab0331c4ca4a2423cd8f25ada5c81a421ae9e18f131719d9e64ab32864dd422f5211257987b9db1eb613f2115a4fc5c1f676c75282547d2dc5c4a93b3eb1d8217a969b4c722e90c4c4b4da90c6c2b84e9f6d21b45b4f83e94b2131d5b3b59d1c608992f545474fdad88ec0cc78489b4ee2f1f1662b4369f57a12f5e9f64251cad3cd8e07d9db1c28e49cecfb219283cc9f5e98e7d2b61315)
(k 7 10 0x31c9a89781a421ed8e9912e56c35896974ca7481913090a32a6f34d84f95328de69b44c5c5294f4e89d2951213a16542f9186bd3a89da3e7d0bd3e9429313b3e98e46e6a1dc93285f2894f8a113b210fabd052ced12c7798891464c986bd0f6a4b1c3591649c855b15)))))
(br 94
(br 138
(k 7 10 0x30c172a361c6c61bf431d322656e4254f1b4a38d84eae4b11629930dfa8303ea8c58a665e1874b7e84ea64c3163098da7c24d0b2862e65eb1458534fb0b07d859ac3e92f45ac69e24cb18487ba2d0b09351a4f1b61ab4588b71069793e58d3d3233cb113e58c6d2f848a3c6d86f3)
(br 103
(k 7 12 0xa12c4fd162f3216618b130d0b46d32424991424eb0de7351460ce7b91d38a8c5763a57572b73f51603ece6964e676a30d222e3ab78b81c672a314b9bbccfd619d45b93230de62a68b92961bf44e98630e061074b8bc74e220c3acd4266068bc74b293afd5c88f28c830a9519d4a99869aa3af33ea948e8f78589923a1d51d25a8e9a6728b5ba3626c51a65e60eaa98a3c5df240c8bd2e3a58a2dfa95)
(br 88
(k 6 8 0x42d3505cd0d168dbf422d5a21532142999a8c37ed6c8d932255fa244a1a2c852555ab318625532f9)
(br 123
(k 6 9 0x44c529670b2162e49545adc246b68596622e757c89106b48b0d1752c44ad856e8b1d2cd162cc8ea9452c44528eb4d85ab445cc34d84d6b66b23ea18c39ba6d4af3)
(k 7 11 0x9715a7ca2c5691e519f24bb0c1c50a4ed1b13284d6d2e26c8ec24a8a654a0ad5292a9909ba19112b4a30957ebe6971712e1228dab4a5a367152b0e522b49a92a244ad52a642152e28d4b091f24dd4a25f5b4bb0e169316e88a2e1c51109f4754aa361932294957e89cadd113f49a94a9914a5ba2279849936a57ec5e3e122a6a72b744420d1d52a6a992225c9f228e6e4bb0e169d)))))
(br 102
(br 124
(k 6 10 0x5ba9e6187d11b2074f67976b94ccd45d87d225460e248912a36185daaa992227d4f9d46796e1ee67976c114394bf62e33c4f834a7eaa27d1ebb4ca545992d7b8b35d8f7132bb4a8c3176993f512a5)
(br 82
(k 6 10 0x2871d2845d9ee85ab44a52111e8fcd5120bba6a6a6122446e6a4d5868bca5429f1762eccf81828d32899a892c0c3dc5e5295091308916787b2b5764e8a3a172122f2916e46d0b51cd512b3)
(k 7 10 0x59a75110c18184fbde2e75085c0d21a688da7e6a23e9f4b84763e7ba169560a647b89f4b92510385cd49a91740ceb2944b0c4d49ac953223ab70e244a8cb93a92d28492cd64212548c748ea845c90642c859b4509728b8e8929b576998189d24a51a856607b42e6a9905b9474b8b8b73f4752169981c752acf)))
(br 96
(br 126
(k 7 10 0x14a2948fa5562c7079cdc8fc744cca52a12a995282966f2992c0c968b1142a50955889552cb5762ec81a871d6787514b8ea544f92aa50a5c752a52cb63e15a7512656942a50a1a3f455894f19f438e8cf2ed4a9594c5c12a4fa965227d3a51c2374796a069558840e3a95678a3c9450a942665e8ba5576f9)
(k 7 11 0x27c4f84fa8df22849dbcd8e2228f9f49f0bb4cbe44987d58b1ca78da23e6b0998fa6cbbab8b142d8f030933dc4a9731f3d91f4d91f2068f86d50da45ca3e89d5d77178ea941771722e929b44aa2a4a53b92b1d6217757494495ee5dc5c0d69758b1d4aad))
(k 7 13 0x99146302754c976f915214725126832edf21273b638cf42d1f3e4548f336947170da14354898bccda6b26c4caeeaf0331e3aa5132528c7035d0e0663d6d62262f747c1b53258a621766d52c0c58b1e3a2cab1162c78aab42556252823f1d4ab3e2e264116852552eb104cc75178fa941631d4a91d2ed4acf818a5296adac58e2368eb3cbb45445d621ed7645d9e9528e4bd315da95f2fd)))))
(br 94
(br 88
(k 6 12 0x8aae47c807925caf1d7cd5515508f90c741c5572992925244fa8566d50c727c97099d268697a2e2a42d1b1ee37a2d66ad)
(k 7 12 0x4541f4c3509292a55a5cc8430cfd528fd2de2b490fd35586f922a455aa0b74a94b2d3552221645cb44851715568529f28aa8c45adc50b5418650ebb1545ab4eaf708d9059c90b7e9ab4959a2a2ccb727c8b16e6ac5e6245df21aa48a2c1b51e4592ec316e7e8b33e5ab175084588526445bf5069710323f1741a94f9106036a2dfb218ec55729d))
(br 106
(br 124
(k 6 11 0x2928907530d25a3a845089e98e4ea86422849d98c2c4e83e87548cf5422949d09d9d84fced4a7d09f0f64d9d49da467a4ea864a0ee892749e93aa198bdc2433d4a821d3a8f1174eace4a2be62bb)
(br 139
(k 7 12 0x22c3064a7b08b5084ed6650a8d11a489f28c50a6c4294234a2e62136458f6a158ccc304f64ec9ca6d3a13ec11373144c7c106ad13b59c944e91230cc6ae13244cc42455ead23e98a54f6bb132275122255a1ec3d936a113b50ca1b4c954a0f64d9764fc958212a254a14c9849c88b2ecd22ec8b4ca742ed3b96a2662f7)
(br 129
(k 6 9 0x8b2847d0ae2dcc7adacc9293209b92b05624152544c7c26e2cd0e899eaec133410aa56cec56d364a132ad9684f93b264c34d977255285d8994dc9582f7)
(br 144
(k 7 10 0x528ea7956bdc52830a94b34a8b322d5abb09f22e62255662b49524ab33c89512a92accd29d13e4592a3e834a5422e76ad59ac41ec757b8b34e8a52cc8aa2d62a10599dc5dabd5a18ea54548ac7c3e95a4e834d5d76b3928ad061598954ed3e45aec1dd6645a766214af72c54299)
(k 6 9 0x1025bab44e87d4f8b710ba29dd5a890fa1f53e1f48b56ac43e9169b8a52550ebb14a4c8ea0b34ca543bab5621625291f4f91f4b5325b448c1043a6d0b3e89f45a24455253e9254b52f45ac692c7)))))
(br 102
(k 7 11 0x22d332109f45892a2d330309f475163dc5c1671f25860888c852f1f45a74448ea4cc2c88859a2c569ee2e1224a51d36a2e06f713a45d03207292070544b0c5b8de4e86f1ed7642cbb1765691f449429f24a37ace422ec27cbb92bde0627c929ec378b3296a13daee2ea51865b8754c8fd1325bcf52a3dd72f9)
(br 92
(k 7 12 0x81a3b1f82a5418c7b20a8b8fa1622deead1034450524281c74f945a7445d0356888a2d1740cf94eb0c15b8fc955a3f52a2b456bf62e414fd0957e8414971f56a5e062b58e2b4953f47e88b56b1e2a13d287254abf5f2b10634a9f22c47e8f78ea6c3790e7e8929b44abf4f6bb8b89b3dc3f50ebb8190b25c58a16871ee8ea6d8ea5)
(k 7 10 0xbb24a9d092c753ab70fd3e9171769ca3b033e5494aac418e7d588a10872d8f7253a89d1621fa5b30a54a14f8a113e4b87d43c0c4f90e2547d1faa13dc5d76a508b8f98e0f71f8b88b598fa31c5dc5d4aad))))))
(br 94
(br 138
(br 86
(k 6 11 0x8e88f0ea47d96664669e51cc76191d1364b9847148463b0eb2090c76c230eb34f2c3234c9fc4851663ac4358469635d30e86f7)
(k 7 11 0x28c4ce368f13311ec3b2843a8c4bbf44c946c7a7831d3661d944793251845a5dfa2c49796299276a36384c9a4f942d6f4faaa0c21d3651830d3699639335444ccc458666f98d822d2f4f15e3f90e27ec322d2e9b2629093748df277136c77e86b10ba7a0c771213e69e53d61aea2c908a607f25d3d233ba656f1d14d5b84852f557e8518a4bf51e29e6b1dd6e9d9987e9dc9b48532c9))
(br 123
(k 7 11 0x29e8bacc8ba5c9508ba8d4a759c829add922dc85a3c3b8fe47c8c0d73d4695585962971864783fb0d0b35a955b2d075478b322e8ca95460f925d875515a599365187547a962221c7f23c3291e8b096a734f4fd164c9334fd398b9ad6f1d)
(br 88
(k 7 10 0x8eab496845a5cf92ce3afd1664b89c9672d475464744bc65fa26e45c8b8fa5d5b6518e116ad1064c95b5b4b842a8c8ea644cd0a4ca2efd5984c92f42c742163a2328541bf5f355091116832b52e1164ba648ba8d6705)
(k 7 13 0x4d95c22f05599dc23a9b528fd7ca1c22c64a6dfa8d89ec1497987554c88b26c830d645936c947a5c3b91d598961f2c92ca3ba9e27f4faa93f3e67b1d3594b1668545adc8b91645cee25c82a5a8eade9e2648b9e86f12e8b45d371f0994b96e444b70753ec863a04fcd6599945294c775b8c725caaa62b756ccc528834b87563b0e5a14c309dc990ca52b0c9ca3b4f13f25ca5b2ab4418eea7a75fb0b))))
(br 130
(br 99
(k 5 9 0x4bcfd30c8eadc418a32d89ca2a5192e774589716ea5358a3a14254d6b728d66b1)
(br 129
(k 6 9 0x11d3b91697236b308b0d6954488b1dc6b4b84ba6432add673d0fd22c8f2ce7298859ac4c39eaec598a54784895a892949689d92b242664a45ac52e157171569915a9e891296fd44a2d6f1f)
(k 7 10 0x2dc61a744391ebb04c9dd115b85bc74c98a976264fd236428f711222328eeb7588a5146334f61ed76c9146b110a8a8913263e1dd62b7a4acc889fa1fa950a392a22b35882ed12b309d4d8b3449a4aa8a530cb7a48952cd62850b312a7b5b8aaa5c44692b3589de6613a58ab453e4b2d25afd12a59abc2b4d6304ee2b44e9fa569ec8d449232cc9558ade3f17)))
(br 138
(br 124
(k 6 11 0x1065dd74b9c744795e1868528c994188f5da3a28cb714351a1447a872564a745882bd1ab2cec22d2ea530e8e2c5612be3a21452899a4a55d250a890979d95e4cd253ba759212a8f116a12bd76fd)
(k 7 11 0xad16f1d1768ea9416f495054a21c99589762dcfd8e829444a35fb4964acc528af56857ab499142a0a945b93a27655d955ab10ad33b264a29457c744eeb24ecacc7d1647566b109d524ee8f89929566c97ec84595555894a4b51f0c135d3c47d329b13258bf63a1219d92124b4944bf59214d61a3435a941de76b103ba2c3b9be761ae9ac90b747cee57a655ac7))
(br 126
(br 88
(br 146
(k 6 10 0x276b2a2c50d3b48e3e4ac5c2871f4b93bada7f030c920e76c70b745d225d81567742dc452c859247e3ab305b90f4f508ee06b2cd0ac90cebb9e8c71164398ea118eaf09d9d9de8ef9)
(k 7 10 0x6d0da9709ea3e9736c0c0d71736b1c2675536a065562eb30b399a322671daa817532839ebe4818f9484b72423ea1c90a3a96a331745885464b759835b24ad63a944b67e2be462ed662edf22ba45c8bcb503b0e163a2773f24296a3eb30c745d4f9f92d22f1f59c748b85d2be4255caf8ebe6aa95))
(k 7 12 0x18ea5125276b331d17a4855d9642c922212b2145d1f8e98640cb3528a55544bc7c8fc5d036489147452a4ac97ca744c992528a54a899294a4a42c959856b0d8e1322ad135518683242c97cc2c45c13b034b89745d66c927a4ebe64a3e52a23e1853635a2c9509b8184ed370359a1d4abb))
(br 102
(k 7 12 0x11125c96a3e13396d36aab704ea3e976496e14747cce9758c948e91f4756e2ec85a3eb72168fa5d92950b14b88890af747d6e4943dd6f1d2462b52ec94a91f156f72aa4fe4ab13bc5c3dc495eec155860c7c1b516f75bc0c445ee44411a8b7b93a3de2f1d5b8850895ba545dc959214945d2e850a34bc9445a2e1173b45e4ab758acc594f788955116c95b8b711ebb0afaaac4aa899a156e88bde3af9)
(br 142
(br 82
(k 7 12 0x4e9ee8f222872dc4396e859ee5daa45088b136b388c84588319acab2cdee24af750845966b110ebb11e1176126e669bbde22f91823dd6e1192b4d659936f74285bbdcbb508ab0c14d95a9711655ade3f170a7a1d7613656a5cb78f89099c3069e8715a7f2dc8c936568a7a2cab26e4a8f7bc0c3044394f45adca31464451f45ab4d645c569d49913133a1c264ce3ab0d360c3518c35b95a6b58856c8616c7)
(k 6 9 0x2dcb11553a92b210855b97625d62215ee4c4c18fc5c3a9925b8991d61622d2325d62c7047aad760adc963e975888f4c44c92555a5c55b05ef03))
(k 7 10 0xb71ee47c46bdd6e3dd871123e7b92a3dca0c7e2e13b1f3de0663a64222f747e2e818429ad1f63a948186b26d8e12e3d9dd1740d3ac91162dc22e3e973b91f0ab7b9238f9de2e23eb711756e3e97818133232433b3ba2c8b9ad8eb1)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 120 (by decide) [105, 127] [107] (by decide) OMA.W315FirstRed.r_bits120 OMA.W315FirstRed.b_bits120
      OMA.W315FirstRed.closed120 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
