import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3`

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

def rootR121 : Nat := 0x2000040000000000000000000000000
def rootB121 : Nat := 0x2000000000000000000000001fff400000000000000000000000000

lemma r_bits121 : ∀ x : Fin 218, Bit rootR121 x.val → x.val = 121 ∨ x.val ∈ ([102] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits121 : ∀ x : Fin 218, Bit rootB121 x.val → (108 ≤ x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed121 : ClosedState 218 (rootR121, rootB121) :=
(br 128
(br 100
(br 69
(br 122
(br 124
(k 5 7 0x15e8fc0c518a940854c451e638a924d57271522bca997a6663899aa55715)
(br 129
(k 6 9 0x2244fcaec10892ba2a46d82a318223ea344adc2821ee973f9483fa350b23f4140acc5091f23f2951b3c8b83890b414087b948a30f685a2636af)
(br 139
(k 7 11 0x97c6cc71124988dacd1a2be165b14217a2ea24c14d863c9c44c6d666f126ab22a2f51517afd4490b5981c52a50c54b355d0499a7e608448bf3f7e8fd42e37371122f4a32ac234e2af8a8af6083fa243f975674b)
(k 7 10 0x2dc971fe8d9270af1bb291b97b043fe3652c84a2a8114b2bc6cff9facc3fe2a55cb53f5334be364cc1fe6226c8f67c9c0dec14d9563f5671ba992f0fd8fd4c88a3f373fc998895a89b2dc8f2bdfb1b9faf44be2a8d88f2acb32d444abc7f9393f425150b547a7e57c6ca7a128acbdfa2be16c7))))
(br 77
(br 103
(k 7 9 0x1f29092194896aaf1f4be1aaf2427ea5e0575e95f217dcfc20566254a110b09496420655ba14af7c9051fb370ba318b62ba3d7b27057868a9296922dcb3429424fc4bdf7211530d578af5242ba5e85c84a0a6ea683a90b492bce24854144bf57b1b)
(br 87
(k 5 8 0x166214714b90d7c9d43f4ca3890b0fb7e95cea1d425e99c850d60994de89)
(br 63
(k 5 6 0xa14386552b044085b284aeb311e408de304aebd)
(k 7 12 0x5b9d45ba04608c13e56e9d0bd7c842add12599825713a0812f66eb7358b79987716a8516660912bd2b877214bd9780bb335ea763e4f0b6508fd1fb1f5e8a52842ba248aad4284aeb32e8b50893f502b3388f9224afacd6e2069999432a242d88fa5e659085ed54950caa515f0bb55978597cc56669d609bc15c97a2b335e851e365066697af52e4bd4a2424351599af5f28f))))
(br 68
(br 91
(k 6 10 0x282fd3ec9511540cfe05ebe6befb9089e90b90af5450d2950de7da147cc56669d1f6435215c94f26e86becae2150321a4de7a27441bfe5a69a988ac0c2e9fb29a08d320c96a6693a6f6b3edf2a3)
(br 87
(k 7 11 0x21431d4a195827f22a8ba4ea19c420624ca590d1411e42c746d0a38921435830b127486ca4cd17979218588690d9993d8bcbc1ee430baf9171495665f0d2ca858acc365f217d92946c5a8aa812f494c3682fd)
(k 7 9 0xd31fa1fac78aa0aa111522e7f42c93a6e97bf58ea5097bf57a428c7214505fa85af52eb5126a690a4851721b1f69865454857e8fd1fb031213d8ae855a86524e1d5fa45da65760a8c2d97a42d0a12f7e8e26f0a58a97a7f3fe2e4a49687f8fec78ad0c6385540bf682b3)))
(br 158
(br 80
(k 6 8 0x31c7eacc2172169a74908a33f5379f8639945c9ecc137a4c8aa4a8895e608639fe473dd667f10b49d1b5ea42cf)
(br 74
(k 7 11 0x17260acc678b33fd0c5a8b318f2d4ec34af64a428b360c9c638931fd662ac3faccce2cd0a1fd8210a8dacd9f0b17a126b93054617a9d24d56d30a2468d2485f24fcff5986f29e42e1a7f6092746d9eb7)
(k 7 11 0x1569d08d5790ab519e57956a50af3f54a2bc4b94a67a156a8f0594ea42a8d1a19e85146af5a90b15e7fc5d2552acc2d48d5183fabd4a0fd1fd4aaf14a40af51e6507c9828d126855795621a7cadd3a0f63fabccf5a9f44853b0fa468b74eaf64a2bc45d2132a4dfa0cf8d9f44ba362249d1b0da25e66bd11b4bdfa85b1c28c932bd6717067bf4b7b2a172111345e4e90be50ab9)))
(br 59
(br 167
(k 6 10 0x8a946578d342d566d12742d56579ec267155495e4b5272228accd56f9266938fe7e93a2849d2554622f294355ec115e49d8e3dc693e50b55a94529524a452c355ecf)
(br 185
(k 7 12 0x2dcaf0af5085d2cac127ecf5495c9088ba3ed35196e9d14611f81a434542945454857eae41f34593885c9d5e2430b2162b9272711549bf65e22a90b4c909417cc9e3e4b5151b48aa3f454845052f4a526fd9f94528297a52fd7baac4b52185838cc53f1fcaf9390b4265ec712d2bccfa39298b91345c89cb5211a67eca67e1fb3b25aa2a2b418f85d1c42bb050b0651d55252bf65f0d)
(br 176
(k 7 11 0x4948d05d2359e33caa51494a8ac125290a8a92b3cca3fcab252fd157551217fd145991f4bd9e7cc34eaa917224aa94b9f260a74548f933d6e2a4b70a2c15193f3e484a264ea5d56950fd4b622908fd42e1a0d2a942c8fbf52792927485f6a5)
(k 7 12 0x22e1fe8d8accd2f2668b92f4cd0b90d544fe064265e858819a7454362f310c74365e40e2e4cdff2521a2350d8a90d97899a5f15266819a7179892f1fb0b9090324c7eb3c9da66859ae4b6707fcce2a15f3b4cd3f4be4245d2f4cc578cf54cfe4afb15e7f88d9fa1215f5f2a5ee7e93f4ee422133f9690b424fd97c4cb5a1640cfd3dea634c59bddfe194a52761a4cd3f3dcfd095aea4c69a75571f))))
(br 167
(br 41
(k 5 8 0xa53e4c71827cadc8f22a6094a1f4b97cabc1a6f742d5624c7f579ec549423e454c355ecf)
(br 50
(k 7 10 0x2852f1461fc93579566d146444bd559034355e7b0f6639462bd062acaf5087f15efd15ea947a9434a0622e7f508950d2a92f56e4c54522f294355ec114a4556e267112671f55be417b270fd5ec6d6e1fb0d10703518a297241c0c41c355ecf)
(k 7 11 0x1465b9562dcb62a4a53497a182518e2751fd5e8325a9d8a927454a94b619ea92757a2d4a90fd3a8fea557a3c1255eb3d523e556152f916a54b3cc1579f42d946638c15b85bb053a2dcfe18e6f0c13e56e7f49881a8d9e95)))
(br 50
(br 185
(k 7 12 0x15c7ba7eab09d25582b71465b93c5a885908a57e8fd5149d09d90be56e2944be2a98a858e6f08d34d3a25e484f9938713f67eab4997c50898af58e2f56e7f10349c4ed377ea8b1b5b8a105b91b2981a0d46cf0a931c7ea12306368a91cb59f9314a6068b8b92849f8c185a5e472d6422a43d99e609f61aaf)
(k 7 12 0xf91f2b72acc719e4e9470314a33d531110d3e43f64a90b3c9d5b9252672118254974549830d5191f559a42acb74a890be4cf5ca4ca08cf4fc52bf452c164208f54b3e4abd11a5488f52921435824952125e2a4839dc359e11f4b2ac5c91efb10d67a0e7eaf))
(k 6 11 0x67ad4ab1f21fd662dcb323d9ea91827ca7459a94558972cc8f33d5216e8f4e854a3cb3529a4234a559972931564b99e5291e59892aa4f924b4d3e9255caf44b8679f2599d5524696a23d4aaf))))))))
(br 90
(br 77
(br 89
(k 6 11 0x11f2bc5191f8d87f23e6f8195f0d0b65e8256227acfd4647c4b63ea3ca44b5093fcdc4a4ff3f8186f07d1fa89339471f8d8a3a5e8dd6d234fc8d27ea08e2895795c2f5412a697a83498f93f1d52eab)
(br 94
(k 7 10 0x21a8dcfd5e7b29486aa61cc6718c599fa5c8189f9eda654c55a362148d47cfd2e6b2a64b88f1954a2546127e591c4f67f15e69a7e25e3ee7e6727eaf8d8fd4853d329154b44ddfb210de57c6ce62a286c552d2148a92f90bf51e89)
(k 6 9 0x41d154fc7b10a86a7e9712e48486cfc194a2388f3033d9fc9082bd948d8190a890753188d9571fa98136227aac4889d67e10ea325c8da3c4793f329fc438653fc0d4aa9)))
(br 89
(k 7 12 0x23452cfe9706798f0b0f642d0a7f4a86b42c7f4b8678ff273f54612a7f25c8d972af08dabcb2a346cf44be760e29755893a8c938fe953d893a073b1734b46842a5c9ec9e17070850d68d0a5a34b281518469ad2e42c20546cf10a4952349cf631e167f4abd424f1518f2d3890a0f6c75282d9c4b9216c74b82bc6c1ec3dc6caf2710225f4b4dc86a37412bbf54689)
(br 81
(k 6 10 0x3f44bc7b33dfa44abc0d6f5478af3d457bf5131707eb3d025c8fd44c0c4853f40cae4683d9fc8da42cf9387b235a6951254b5038381b51b3f7a8968a532c441ae7ef54781b4fe67a352aa9)
(k 7 10 0x8897a7aaa40e31110738af54a7b10620ed3478d333d2ab710d5e8fb638711fa224fe28a92994e2c7478bd41abc42e1a548a922485a057a11e27e7d2549212a7f40af4f628258a5e7fc6c358fe1fc96c2e0e1ac7f7a9ed8e970bd2a4858d6c72e52e3d42bc83bdce206d9faa67569af420e5720eb1889415e8977aaa51e5047b2dca093f3db4c83c2d2aab))))
(br 125
(br 99
(k 6 10 0x9d0fd46c9d1fd1ea5123939274487f4eabc58888995524cc379fd5e8313a27542222a942d2aab1250ef337f8b14797e1433f08aac6928f266214892babe4e11ea512757a25faa3)
(br 87
(br 139
(k 6 9 0x274890fd47aac455454487ec34ee224469a6225fa5728a7f40a8c609123047ea257a22af9408fd858449f2813fa6c9fa4a4fe62102b95164221b3f7e83f57ab95164e93)
(br 159
(k 7 9 0x89274558f6a524a699fa8109b0e2d39989b34e420fe1b5274593be41ed1e558484f6d34e87c98210a5744ccc1fa7b8db3d3624afd2ca52a4a26cd382c8490a66699fb0d49af455892a8a869dc446663f9950633d364549b21aa299526a9)
(k 6 9 0x90a372f17a53d3d7cc9c7e89b9789b5484be429d1334499e9b5e92122a23c9d2268b277c93c8a9159390b067c16c2a2cbe42484416c22268b277c826e427ecbe1a77)))
(br 81
(k 7 10 0xda16315a492b170a5608999dd62224772556e2e4c11332433f3bac5a625ea57ec343b97e2fcda20c9525e93050cfcca5fa35820fd869dcff21a7f9fc4ec934467e8f11abf52aa42a4d39f8699533f4beae9d93b48c222d39fcce2a25e9345c24e6305293150924dcb72ad0a60cf64ef9)
(k 7 10 0x5b86d549faab152484fd1fa6b5ea6c0daa955867aa419f214cea2224cf7eaf53673077869523e4a4a230d5890d5f8935b8b1182a91173e526b7939fc0f937b055222e0ef3f909fd623e48ba1a7c88da2a226428f5ea742228f7c89360aa56ed3))))
(br 132
(br 122
(br 99
(k 5 8 0x2ac59a547ea4e858fea115646cab9389785ac45184392e47d56360a3a6c5d5355a16a9)
(k 7 11 0x93a47291467ec6c9ba524dc51ca5361b4a3252fd8daa44be4a9389b91a6e106af2cc9b1ae3602ea6cff2746ea6bd1664d860a6ce62cc609669b3f89326d1b1622f4a949aad5e16681296a911a409526151c5c1fd365182c4f660a6ca39b840936af28c26ca340ac428d02a117e5ba545b946a9948bf27eb32bc9b0ae35a8e3703))
(br 146
(br 129
(k 6 9 0x2a5262a5662a45fa35466b18e53cbf11acf51c6c1fd6629e932748d57927519ec679670b2a6859620feb127eaf3d9374fd669b)
(br 94
(k 7 11 0x42c9ba6d2e6987b4bd0b57c845792e4dd9efd24e91a167f0fe42d26274f6c709b31e8e25e67a6ea607d54aac97a6e7e3fd2f54c559361f55e26cff3f31e9b2d0499f439a545791b4da164227e8d27e857e923434ff3f8a12558f65)
(k 7 11 0x2c427e9390a5448449cfd2e4fd9ea90934b8fe2e51b3fd464344991ab957acc508651ed2748d0b49b1c0d390aad2a4cc3f8ff41c9b2ad473f1fe6792f83c855212b0d5981e4711f45d54aac7b165598953dc2d8f2d)))
(br 138
(k 7 13 0x2ac55bfc57c6c7f86d11a4dabe36b3136558ab7f84dcce36bd0a12542b6a7d046155a36a938828d52ab46e9ac7038a4d8e2048d518fe162469c4c15789525e63a4c60a34469368f1367f5ec5c91a66978a926cc1579314f57a136750ea1dce24bd36a92746984dcbcde9596c345463633c9b2b6bf53e820af4da9e9fc34c7969170a333e37419885f9466b26e6703)
(br 74
(k 7 11 0x4cd2131c939fd7b3d16e5587f598ab42d8f2d27a968c1468d355c34e4263cb503a6d54368398739f9fec1908b7123869feb33f90763d940bdba9241fe7e59a2e90a167a2cc599246092f3309fb06cb2113642d7e5b8ff599fc859562acf62ccb2aace2c7969145e92145cb3428b3608712cac18690d40c4b87b818c169c842acb338b1e5a6f)
(br 66
(k 6 10 0x8d9564dabc8da4249d1b45c8d9fe216b93fecb219ea5ab340c4b9531953612e4dd4e7a25c25cb7909faab2a68da6ecabd)
(k 7 13 0x9d57c344d9564988dcfca0c355ea90ab5087b49b1c4dc0c548a92c61a11b9fb1c609fb170b1a69827ec8404b9c49babd064694c355e2cc58b1ca996854a4c57a74a31669b8185ca068d16621a7163a06b12f45992632894d2d0b12eab3b9214353f0ae3f55eb31234be1acf4daa6ca75))))))
(br 139
(br 77
(br 105
(k 5 7 0xb111a5883890aaf5ea243f9561bc7f5e915434a7d155ef90fe37837a75f2468a29dd62c1)
(br 141
(k 6 8 0x529624f17a1fabd4486f609cc548fd5e9666711e1ac4095d7ea316610b2daf5121734097a89a09214ce46af)
(br 129
(k 7 10 0x1e43ca4292afc1e46711a44abebe166399e4af5fd147e8de2794614abd3f8278ff3f1e5023e489304e7370fe2dcf247cce4de7e28c73216795f88948d5e60ca49b9122fd4a17aa59284968b5f1134148e2a9d)
(k 7 11 0x2471517e9bbf4a29464347f24a2362260d1446902a3b19451f2609cc8948e4227eb3225faaf1825f8892948aac44553abd21a4e8fd4f49d4357ac13f844bf4204a260a46448fd3061b1557ccc2791e07940acc7ac8cfe3e4609457cd3c3f5028948d5f27))))
(br 85
(k 7 13 0x152c7145429525babc4995e23c3d50e4c54f3d526c711ea354847abd6f1529e23d7e23dea167415b89514a8585c6c3b8af4984a91e5742c378532e47d57a4e9e4945ba167a2542a5628f15e937ac9c0d6a54788a94aa325e2857ec722a52abd26fd0812f47c9f52649440c548550921266909148da4e1c48599a42369bd2ad3)
(br 141
(k 5 8 0x254a108150912af18eb310e428fd2a51e2cd1a0bf7e96f5b2cd1221469a2459a34d6a3)
(k 7 12 0x94c0c4bcf95e82acbcf952927588951ea8f54b1c50ce246952909251c64eaf21a6383f512c743526112c74a50d3facc6088d57a8c1523face0608f49aa4fd638b714a5fbf54b16ef90bf818bf7ea3546699ac4a89d28489578c70a5bd4ff2714544c0d6649c515127aa9e1fd7f030f92257a3f5ea2ccfe3d4de2949d5fb1c5c8bf388a53287abe4c13e94549d213f512af15e27a44abdf260b4d270b))))
(br 146
(br 129
(br 77
(k 6 8 0x952bcb7216bd2c4274de34d5f3f87f5882757ad30ff23579ec2561a28c1e6be7f07b308deaf4094149d5f0ff370fb3f2bacc154fe2c4589fcca2a43faf53aa5)
(k 7 11 0x10b2844e98ea520e5299ea907f4eadc4693a236a12169d4185c8fa42cee9d07f40a84f6af0b63f8c7528cf2a4af31c9498e7f5090b242cf107434de7f4aacc0fecf2bcbf19ea796e7616cfd19ea934cd61eab324e7a8c7a7abcf62fd4f1ea5facc4dd7e4369ea585a4c2dd3a5494a2e4a53d8af2fca91ea83acd1aa3))
(br 99
(k 7 10 0x1fa90cbd0716590c9c549fa6b1213f9fa162579667f939ec27e939392f2833f12d83c84578df275492f7eaac508835e95e7a93f938f57ec6c5895e25497a5d56162972556649c5fa5e57a5a51d4bb2c85270b)
(br 144
(br 178
(k 6 10 0xa5097126af11b28a6d0a1954a25c699fd42bd2163f8931fd4a236ab27a83ae50a25caf3eacc294ee2857e11b67a3c9320cca1acb33eaa49fa3625d3f26d076992746c4b9263fb4cde95)
(k 7 12 0x2ea0a9d216a5083b4c8dbfcd23eaa47f8ba5291b3fd0a3fcfab329a46cd337a545284ba6d02236699bd2a1365d5482ea5ca32bd1b59c7c13669a5c699ed3a5289728caf408bf2dd2a2945d0bb4d5489727e5fa0c52abd673b09d4193626d333f92f0d3331fe67c6c9ea0e205366f0fe4d9f52e0fe95284a913f3da75a61369d1728d91c1ee8e9da160fa9b97c355e12e9f9f4e6bd))
(br 134
(k 6 10 0x13f3ba74a92542ad5e518af28e825b93f25f334d8952768f9dc8fa6da71523e2955e1a73b2f4af999471b09b2bc975e82e8fa972cc579418db3d524ed1f12ebd2bd4afd)
(k 7 10 0x25caf12e57bf47f28c578fe172852942ca34815198426cab938518a355bfcaf8afa0d162a47dfa47ca12bc91bd63641d272671b057b3e36fd3eaa442d07bd84d8c36993a360d32ea5e6619c33a5cd312e67c6dfa136612361564db4caf1fcc33309b8dbf67ebd)))))
(br 153
(br 55
(br 99
(k 5 6 0x88a2aa946c989f252c2c4b50a548a51eb2746c57c54e2ab)
(br 129
(k 6 8 0x8d549ad0b2dc49d4f29e9385abc52839cb48aa757a1e483a2a9d5b8f95789d4344a9ea8a9cc86abd829b)
(k 7 10 0x3b93632b042ea943bc545b8ab4290b60a543f556506228a89b25c96cbd418d89b908b725c41dee41da63f52eab0a5304fe398a54ba6ea6bd038abd121562f536752552e27426ccaa91365ba558226c699527ed062a0e2ab3f49b0fd558bd1fd375312e579830b52c3423cd65c8d32ae96a756e13a831a65b0ef0b578d321a435154eaf4b72bd360e2970e24d8eeaf152f72428a847aa48588b4d56f9)))
(br 48
(br 82
(k 5 7 0x85c0c4351eaf216c7236358a95fa8c4990e3e47b95ea947aac2f41957af93f843afe069b)
(br 138
(k 7 11 0x1f2b7284699062368f6389d2357ea91821724ebe50d2da36af15240c7f91ea93e4819d8a931e36274812a4f92068d35a8c13f96cbc9fd055224d7a14271639f2ab015f558dcfd7a224c18688d818a291a4eb05f29b)
(k 7 11 0x639f32724663c6c2ac55a369b5ecb463a067c91a4f57a18e26d7a54c1c578b9519564dbe454a36c13a857956304894daf485c8490be50b5515244832aa58206554c45f3450c711af95787f2bd7a10b83ca4919827cc4552f5)))
(br 122
(k 5 7 0x20663ac4638f91623fb0536a90f940d363e6162f4c78dabca998e2825eabc91b4df2ab)
(k 7 10 0xc70a969adcaf12d83aac9b23646d8e818c71361ad56bd96a145496263886a069d1f2608c169aa56e4342249769c6d0b5786d0bd9ea5c90c1c90a3ef95592123646e5a4bd0b90af45b95e60c0c448772bcbd4b8bd60c3490be5375511bad8a931d2e136819531115f1b9f9112bc5b95f0d6085795615f274dc45f345))))
(br 62
(br 167
(k 7 12 0x939fa9b2ac3689b7ec6c4f64e26c4fd36af1b63620a3fe7f5796af46089d0daab09a5e8c12da6c224cf30536af8d9ee0c14daa5fb0d1054b42ae234593be4182a90f9a2ac5365141ee8b2d57c0c1263d957279187b2ae36c7)
(k 7 13 0xf915259bdd1b40d0d4b446e1a96903ba9243e4b393a06f517a549662bcb37b84d92b0d3d6062a4bd3e4679f29b2ce4e7f2367b9024a91b548f70b32d867aa4b357c6e1a0af26c3aaae23277c867adc4e952af1ea4a952b31117c91249d3f0b71f4dd669b81d1485a062ac2155f0b9393f42ca98db1c57a1a639661367512746d36b333d52fd))
(br 99
(k 6 8 0x2ad527ec5425f15549fb1342c455662bcf62bc509124aace16217313e51555c9c579523d8a11529555885a544aa25671b)
(br 129
(k 6 8 0x4494f3da6c225363e4cf54afc4dadc498894e9424d89d2a68a7eabc8f8248bb1f9485b124fd8d826ceaa92561ab3)
(k 7 10 0xf746c1377b2d8ff1522a33e36fd11f7b8cf938fd8dd4ca292a7b89512a54867aa55f458d825d52718a89b25c57a24678754baa5fb0d011a7157cbe2a2a43dabcab7b85cabc57a6c4aa5a8a9ea194953d68aab93be42d8fe7e90d3f55e1f24916ca4a2a67bf494972af1fe4e292972bc44a1a5b10a57d145092e57bf636b3)))))))))))
(br 88
(br 90
(br 84
(br 77
(k 7 10 0x2471f20c8fa1c9f1fc3f95f4dcfb4789f95c86a1c7f27e8ba0640d0e40cbaa731b3dcc68f91a2443491a231f11138a3cc62f511a98bd0735e974595ea0fe5d5ec8c1d49a23c7f32893a37652363f38c467e9713e3f89fa5c9f11140c9fa072d1f9fcca07e819964b51b2d9c51ea5)
(br 101
(k 6 8 0x34cff1127f11aab28e9f947a79117a93f4b4f710225af738d3d4a31c40e5a5b0af4b22a49cc78ebec8194763c8d128f)
(br 85
(k 5 8 0x27c5ea228f11ef511a4f9b41f491338d33dd3f438a34f8f747c1c444f5328e297)
(k 7 12 0x7f47cff19c408814ba0e52a3c9194a14b1b88a7c9388914a4fdfe678d85b42c4793f1b81adc448834fb4c23d4a4b912678cf14f51cc68fbd93e2765b0894feca33d3fa0c6e3e25c33ca55863693a3d0708f8db462226e8a9ac5269633e830911e0b68f6786b44cb44f89f23d4a0d68f4482eb2352e9e8f0b68967c6e0625c8d8d6891124b9494964765445eaa3))))
(br 99
(k 7 13 0x3c879688fb2c857a95127b08aa466321d42cb02d90ea565884a5cf6559c44fd4b0719fc6d2e5793e09696caf52a3c2f4f547a5c9f3d841a843d87b18d1216c2d9c4449554a8f659572713e5292e0f6af44c2c20d4222acb1ed1e1ac36c6c42aac15e41c9196926522231b2be72849ed3ec5)
(br 104
(br 77
(k 7 11 0xbd2365d0ff4709240d1b3cc44818338fe798897a6d1291f4869e49e4f91b34c47c0c33bdcf623e435292f67e4f36c8c4fe4688849444ea970bd9c88fc8cb7399230bd27cfc5bc7c921ea25d7b472dc7a89fd85395e88ed86072347a240e25b0712dc0d1ea5)
(k 7 10 0x96a370325c8394a4b885c6cf73d8445067b69a7c27e6723c62a7e3647d3f27da61ea714baac8488da7c2fcfd061ad1b3ed1213991c6c3d51a42c258a4a43ecab96a373912d4fe767d9394fe368910a819eb099389fc451f27ea0a128507f4285b8fa25a6a3))
(br 94
(br 68
(k 6 8 0x2bc9713722b2747824cfc8f8d87b124710b616ce225d379ca3e8e13f24a731b434258c6b087b98ce2234639ca3e469b)
(k 7 11 0x34c4da5a5d1c41568d11a388c7274783aa5ca38d313f1b3de467b4d92450883c9d1e234509ec5791e714d8ab27c23527479069712747abc57882a6f3f938978d93f26f2706b93c6e469b11a5793e24717091398ff3f27e919ed36d32cce40fa854f83d902a14b84549733e7a838559f4a0a05eb272351e4fc0ea9747d1c1d51e1f48d92a73230651f65a929753709))
(br 79
(br 77
(k 6 11 0x8ad6411f034a44911b5095f399e9392427a9764f2312339922434f2b727e06b3dc9a791ee49a484d1961a34d0b0f337174db1104966f03434f2a5)
(k 7 11 0x5d21248cff2c9ec819212da361ac35c6d4624265204154b68f3d9572720e4850346d424840bb292059f0341c2c2062965a9f95f3b15e83c2c3d62a1e54b1b41adcb09ea46c3d59e8391148ca5a6e813dc0e522c2454cfa7c6e7213791c0c46d0b0d41cf584b143c94f2929ccf6468a87fa227b9ec408ff3d8591e6371541894a727b22a48cff204f74f024c44ff26e90a16813dcf542d3))
(k 7 11 0x244658c557a3ca325c5189fb4d5e890449cccb11a7b071272893da955e0be17c3e9ed5e8d08d20ec557a3d561f68907dabd121adeb270af44b4d47171254f50d91a6e9488352937212949094a6969bb154647c9b9fc27f1b24b2991abd36294b70e64191d4953d4a491a94f6af0cf8d87b578cf84867a0c895ba8d0303))))))
(br 125
(br 99
(br 87
(k 6 9 0x27e8bc548aa23330f67f14f20506448a547aa429e8350b150b0f94291e1fe462ac478e28328c829ed0223ca31ed4b27)
(k 7 12 0x49c7b0853f8f73f3fc3167e13b1512ea910ac57faac44444cb5fe1424b4852868f3f93888a5a3b88568cfc999092a65aff62a8c4b521344f6554a549499907153886302dd1d49284c6a3147968975e9eca38f60c6895094acb938918449f2650cb15a386528e5b52cb432af41962b1108ea244467ea79554b49da3c5499a7251e5aa532b2d528f))
(br 104
(k 7 9 0x11162bfc8f11e9b24e4d9fc9988f548a3a3d2f1215ea233f4d93f17a8f11eab93a5c8da0a24c23e36a55496e4353f085979119fc6d8a594a547490c1423e467c9379fcb64ea312627e7f4d886a6e8b9fc90a3626f2d88cfd4624e90955416373f10590bfd2ed3)
(br 124
(k 7 10 0x13727f0d27e698654b54a27ea325e9fa5c5c84d9d556af26ed3aa84dabc2bc934dcfcd382c8414657c8e7e27a9cabe2e23c3f8554e28157d3c2f49332ec286840b4c9e93640d7d5f3f99c541dc1de0a96cbd4651c9696182cbd2e4cd47276a487796a8d1e22a828773ca5a8f0ee9d3f9154149ea9e14a3ecf6c29d27a456921266da7aac98ae55f27)
(br 94
(br 87
(k 6 9 0x99aac3d88391a744492f3b8a92b288b4e7e9711a2ad528f2666789999f49434ee8b89086d48636cf29284ab288cce7e9b036c542e60b210e21a654c84cb0d9fa2e93)
(k 7 10 0x67a6c25a90cfdfe4db4c1154dcce8e22b6f247219388f1dc8da669b978a988accceed37f80daa4db5371b6788949c41912a924e2446da392114784c94acc566612236c6c30646acc859e9b126456b22a4b988933a3915494ac983217fb4e7e97))
(br 84
(br 138
(k 7 12 0x4ec51a3699d1c4cece15599a368f53c5192e69bfccfbdd04329ff2107f25a328d249a8e8e24251a3c24d2e57c351b919210ee49a8dfe24caf07f4eb2c43a8c5192e25d564e974126972be6632c933fcfe0ba7f9dc93519c68210e28ecb1b14191a4a3fe5b6188cfc44546126d3282a37f888a8d1e3f847c847f24d5f17)
(k 7 11 0x2be631b13b4fccb212629cc443a98b410af6099e4de4251d239f89f8ff1fd064853f57d94ea15f210fe1fc5b57c351152849b04cf62cb4449361dc1c52e67a6c46d5e89aa890a5c1fcaf448af4bd2e67d54ca0cb21528c133d8b1d088cfd474b94a67aa67f92115e6788da8d21b2a233fb087f2bca3a22579652bd119fa5c47a7e518fea508895e659fb3d3725))
(k 7 13 0x224a5b7abcd324b270d3294c5a4a2224a6295d5f1b1a6236a3146d3a48a334e2248490a72a357c549f93f578931419fa2eaf8a8b715ec58d8891944fd5e9b84921225311059c90590cfc45d5e0fe57ce677156991b0ca5062a52a0b391e49992597c24498ff51852d5d3357adc5655f0b0cf4d8fe5793f4550951b14454afa78306428aced337f84bd6d331598a8ca1e52d62a0a939fb4cef0d))))))
(br 104
(br 105
(br 79
(k 7 9 0xab26c90a2e205118d92d1ff210f31b9f849a8c9b919ec3d8196423fe367b41a5c194a29e5059389c8aa829f488a4685a165af909716c3d88da8cb665aa82d9968a16d0b05baaa9aa2c6d0a48c91cb52746c4996e7fc860a89)
(br 75
(k 7 10 0x41c51c814460e9386b17e461aca49ec5f8dcfc448ee24d2135a360ea99a42126713694677558828eaab11a408ea3f4dc7ca991124c8da427b2167e1ed094ccadc6c32ad2194389d6aa0f73b82c84eeff)
(k 7 10 0x7f8fe9da16930a93ba661ecf92d8bd47c9f9fe0e33f8f9dcda23e969dd3a17cf91f22f8909dc5f36cfd26ab0f22f4388ba77368339b482a263e22ef92244a4ea9298a24d118b9ecfe9b096c1e9e26c969ec6b18a4851b8291b42d249ca427f2b61274b56cd60da935588511b118d97e7e41c909b446d0a46c85a289b46c5b82a263ea3)))
(br 85
(k 7 10 0x13f469361ed3e23c8d0f636a6ccf1b2664cd1b4683ac843a9eb330bd9fa5f1b4d92d3d43a8ca96c84506f71b5492f2caafc7c51d33469113aa3c24eca4952d9c9053d6467193a5c25cca48dea51438cb49fa0f2512646c1427e46235f2f59384686d49cfd2d08f91c6c499ea1f65b0962a8c13e5a24e4e24c9f859111fe930cb2d3d55222296a7c7fa4d8ac7)
(br 130
(k 7 11 0x1373f052cfd36971261247c9e53e1233e4f293638b312627cd74b4b89f27e4f9ac359371f28f9686b9fced462527ca8cb492347a5c794dc9c4f8a49e53627eb7292c52928d51851d124fa47274bc6c1fcc74987f1e53e2965b46c7b4b8b485ea0494c449297126a689338a4a23749889e536f7)
(k 7 12 0x11b0f72dacc2749e14b3347a6c9495218a9b2a63e314a94785f161359368f9387acdc359368f8485f0c52d90a225ea8f8da8c4251b4688496c849ac889eb1b54965237550d68dbd64e17a46deb3f47c555255e9337aa3d3624ea313a27cca478c718ea548c63c9e965b0a5c8e7e838c7af824d8e4fd2e4e6b0a53891a7b12397a3e4f94a93c6c444aa11f237a81ecb28f11e7152a6e5a97))))
(br 62
(br 105
(br 79
(k 7 12 0x8141485a8282c6d212424dd1b848652428144d34486b21e6228294914641643393d89b2729099482a05133f090d54c541454c96c221296a8d27a7836c453610a7926692ce67b2313a3c9524954d514da21acb3f82a67e46e2f4d27254a766643455aa546494559ff3390c54414a2c2e4e49d214b515999391e490d562ef9)
(br 87
(k 6 10 0x26e6690c5490a734509b888a0c550540c34434fe26c933692590c0c424894d8b949af43b91a449114daa491885d164e28b274862e1964dc552d1264dd5666f9)
(br 77
(k 6 9 0x792a46d152a322f214cc9094632d11414da8717a8191148e2e1b4aaa5ac13bc7c36911117609de1a0ef3345df24946091282c357a7f)
(k 7 11 0x17cff1fc2673f3bc342457222a90c5c90cfdfebd29e3fbe4304ee7c83e5223f9dc48a052654adc10733bfc9e8aaa060e5f8b8399222457a3697e7e27493266908db1f0da99a424cd21839331b5219fbfceeab08941e8a5cc88bfd1f8a90523f15099bfd1f8a8acd552d50436c167e7786888c6c4dcca409571f0779fbfd520ab2aa6b8bcfdf2a3))))
(br 130
(k 7 11 0x17249d1b9cd749ca04245ee16e918dd245b9367bc343f87bae522bd22a858932051593b1c7b8fe2e5395191b09b488ff3f2e57a26e1a46d0742d27638b341c8596e49cb783ae64325246679ee28246e929123657ce57a28a9cc9c4091f49d26f77c91515651c6c949233ca721ecab7cc9d8f4f)
(br 85
(k 7 11 0x5e9523b8a93150b4f8c543485af436aa4548a0c7d36b333c6c3e64e23c9f4d98a2aaf90a0c552533a446d54bdc46d093e58a26ea0c44504cf1f09f91bd48a9f32d54a8c5e9263e62205b40a1a5e95315a08a31f25e953334843149b2350226d7a23d5317266909469f91abca98851e45f246408f549abe4e41cf91029f126af8589121c96bfcaf14641cba9f54832cda42a7c36a2a7ca4d8ac7)
(k 7 11 0x28c48a13031ea8abe43f88151acc3f9362e51b57af446d5e1fd66047c6cff8aa4a5b0b63fcd64ce36f55189fa067f252af65aa44d9464f89d3fd662cc9b1cd7a1272716683c2d8e50c27dea5c867a8e37271ea206af27e369b0cb2151593b1e4627cc713d59a1431e1627cc7a789f2ccbd485372509b5e93e63bd66ea1))))
(br 132
(br 105
(br 79
(k 7 10 0x304c511b8692781994434ff428ff32cf4304ea4348bbfd0a32cca1fe85629dc7f9150ba3290a7b0933fcee204a66da78652167aa10653d94d24725174da60a6c32d4d9091b8690d53496b04ea4350a24699bfcada6629c6e2a89)
(k 6 10 0x4d84a4da40a6e064dd7a25ca32668ba469b869fc494ca1131b2e57a4f45c9338dc562e46c92ca6061124dc8ca5a6691c5e1aaf12645542658cb097999de1a24c559dccb5483ba2e93236a9a5d7aff))
(br 85
(k 7 12 0x204b322ebd10b26d7a1eeb31ee4da16bd298ff17c9f0714dabef66d25a658715783d50291abe2e12e38a6c48d5ec586809732a6e7f2511a8515e4b91ef55eccc2bce2928714290b12e4955e9b0da4baa4ca194a911e717ac8410a9f6286554a8c328b37a819ca3419955212e499947512e455264512622bd4e232c36a84f521c36a4d8ac7)
(br 80
(k 7 11 0x1291269f13ab324aa9af431527498afa5e9385b1c3d996ff0f5a18b346c42a4a2f49f7a9ee4e31d8a22e2147b81a7cb324a629ea44966c78588189f9957b252061753e19c5d5ebd4c54dcdc40d5e27cb332cc7a188da148d98f150f68dbd64e0da9f06d65b1d8a15e3fa2a928db030fe67af4b327d3723)
(k 7 11 0xf64dabc51bd4578897aaa44291b7aacc5988f24aaf4daf4328a4a831b8aa4a628a94dd1b7a83d5128f0f54950236abd370317a5998e1129f2ce9618f278d91b7a859bd486966454f54967ebd4d94320eafaa45e851cfd53548a906b32a253e275674b07524299975525984ce4a655e90d91a6c51e4263c2e5a97))))
(br 139
(br 105
(br 34
(k 7 10 0xab27c358ca3ba4c498bd2443ba4d56b90409dd3a22a8d55840a750e4f4909223699446a827f9dd2622a795053ecb05b4f92155849c864a10ecb0f2ab8aa840e2948f27ca4ca22a446be4508ca52559389e4da04fd7e8a79235829b)
(k 7 10 0x274a10ff3b85f47cff4686597a5f4888150aac1dd23559115093aaf2665058a1fe4096c204b74122a429448a995121fc8d9fe44a15429f09f17a7f49c2793357a36462067f40836abc36a7c94a8a8a9fe229b))
(k 7 13 0x3d653271365c84dc944795ef594c0c2f48f4d9462669b57c6c9e91a62a4e49e5231ca37f8af3d894abc4558a24e4ec76589298b0349d36314579334fa6e360f6494f53153627e17030c785c6e6ea1085a84c563849c544852623c9b23667235791117a579fe514c529f1588d0431667238d826cc551cffa0a471b0936288598a8750b1c24c818a9212e47ac9c456668d91abc8aab))
(br 105
(k 7 10 0x5b942af2ac9b2227fa5c11b4a4daa15788fa7f294dc0c348b24a4da4e491868329435990a7c4b8a14f9360a14ba0f5948c3b8774f91b4ed2eff9c88d2444eabc2771108555a76ff9fa5d72bd0af2ac9b8389f24457a34da09b9fc452ea9)
(br 85
(k 7 11 0x235225924e8d8c57ba048d89b315ee579b41b6d63dc58def4109732cb62212623e2257bdd1b91aa47b88d11b91a6cb9246488daa99faf41e58a1e536222972cca0c552354c342bd267f89d46cafac9532124e3c92f8587962857a4c83daca086596c4457c8d52c7)
(k 7 11 0x172bd236a915d2dcc5948af5c8cf2cc5299e8f54c0c4d85857a9b7b89f99ea98d8c717a63ce44d92646d0d31e4603f9967ea9a6e22a996a5c25cda4dcff4a4fe136f746d7a17294c8c3f9664fcde06137379092746c59c2c91b2d8ea10fe4e4b948894a6dee8d9614dcff54cb946d7a26cf7868af136529267fa5c7f96eb990893296cb1973922252ccb49ae41b50624cf2c50cb5292749c2d8f05)))))))))
(br 94
(br 84
(br 90
(br 160
(k 7 12 0x8b27c8f1564f8b74587d204714451f4f106bf042d3e379f48d3582497e4d22240994ea9711e046a3ec638c5446c97248fd478e35b37865a5c65a3d0225c378c69b1273789796c713191a8f91847b2c1ad1ed30e24de7e8b5ba24448e22051e46d3723c9ba256ecf)
(br 136
(k 6 10 0x49ca3aa73313f3f5744cd3f2849f9c63a2473f8ad4426f1b4f89733dfa8a84fc8dea8ed24919a648cfe67ce43fcab106c78388f1163f9954a136839f4a991d27e7e42c9f358fe654b8839f59f2d)
(br 184
(k 7 11 0x7119efd24e91891d266646e7697c547e8890cafd1164d82b9b4554788f559c6ab1d089ba88399e7d0b746a26c2224e32d04f9f44f92e479568d0c74fd532351e45a04d618e7fcb463c8d373f90727efb4dd9f25)
(k 7 10 0x13908d33e73150fe48cda5287f9fd2e67c945b92e1d54a4499f2d044c85fa2943ea5c6d12e369fc8591a2368f2dcae899c897136479b64a3908f38871225fe0cf479c445a256e0b7aa994468db251c89da6e3f9fa8f28445841e4e699b47f479c445aa218ecb16e8baaa25031d))))
(br 122
(k 7 12 0x93a0663a7e9327246e9a89111379114987f24c8b4fb044f9269708b99e364598e4b88b49df2ab1377ca4a848974bc99be49f5587f9568da7d4224c6b46c999f223e2eab206cb46c8c2744e92e652364a0da8d848339b44eabc48b1d56102919b4974dafc22327455214591b49c36c8d21848912228a848d1e6b81da450893b2c864a2368d42c499fe9f4fc8dd4c46a7e306a71124223cab8abe666d3)
(br 146
(br 82
(k 6 11 0x20c9fa6c6386932cb47ba461068b3dd23b49271ee6d4cd2131eaa1066915e7b98e7196aac32a5a52d3f25a770639ad1e4192645996c2102971028b4dbec4891e2067ba0412ce2409fd361fd06bf)
(br 103
(k 6 8 0x2428bb087d48c814da5c53d074595346d36a127e09fbf4cb61458a3c6c40942484cb3f4dbec409ee20636bf)
(br 75
(k 6 10 0x23c910ab8f9fe504de4452341d3e7d088a3e662fdfa2ac9992d23267113fe7e8d037a3c8b2e2909fe77349029d13613e37c4523659fc3b8209bc7e8819fd84ca93)
(k 7 12 0x20c4f91e49b4c4fe5aa0863d069eab1564f8eea111e488229c506bf24652d0b5f8f722c41b1d5606ba9a3da631c31d072311a34afc88b4c1ae6620d8eab1ac1c17e3bcfd564dd3617e9b08ea057e698f734d568f17e9f1564f9233ec99b4d1e8d3586593723136bf3f89b1eeab050b1ca640cca2ad372315efb08f27e6e0ef3f7fb4d266d))))
(br 138
(br 80
(k 7 11 0xcb27e9b2ac8da7e819a68b2d29f94da488926e4623c9f6997f3329b091124d97e24cbf27da71719e4454946aca27698a924d8ebec4d97e1dcbf5c8bf5584489b67a449f92e4fd1769cccfd8d8ab24c772fc2ea258f41)
(br 70
(k 6 9 0x22c93a662367fa269228235304fd2a22cc467efb099b4e3622c3f67efb0db175cd543045c9fecb918891accf15f337d8b93fc2da3da60d64bccd567d)
(br 150
(k 6 12 0xeb0d057a7e9323cab2fe66458f913fa09f30d7d9c4124c73a8f92e9095f88693e7cccda64fd1d18ef97da2441824c34ff23cc74b8a0c34ff23da60d73f15e4ba7f331224bb1d567d)
(br 160
(k 7 11 0x31d96890c61d4812767e9b1364cd164ccfd5798e3f53f0a68f13ac713f4988999abd062747cc9caf08a4ecfccf4bbec419264593648d1248d274793f12747d3fb09dc1d49d4ba6c8f85b5793e49d3f47a2666d310220cea2bc45388973b89fa5d36ab0ea17475488fb33d0226c7d8de91a3c3f389170ea269bc7d8df47083bd9a7232dd12bf)
(k 5 8 0x11d3e48e94f7caac8ba6645c9fa2f338e9174cdf2d307253c8f2bccf4fd024cdf2fb)))))
(br 82
(k 7 11 0x9b286274cf60a2ccb2d08f45c8b48cca0718ecceaa08b328af31ce33396aac3f63a47438cb6223088f26e2ebf0c190832cc5fa0ca63bf53349e3a48460c76aa24427e7f9950619469244ee9709d22506af1336087c975128b31e5afb)
(br 170
(br 50
(br 125
(k 6 8 0x12112746d124992724733236cf38c74a39264499e1a58234cc77ccb4978a998f0b9891b2bd3f25c16e8b8db3e8222449a5c5bb3e3afd)
(k 7 12 0x3e6ae63cb440d273f91d46d2748d8e25ccf7ed0491846e777129a60be65a34d231f2b716e3e5267127efd304c22372d2368192f90d35411129192f1d12e5591d69be4df3319e8e846e9b3341cc133c24e669796883c84fd5591d0f9476672169a2c508fd5588f2068da6d7e06d49c75a717))
(k 7 10 0x1124dc6e82fb2fc3edfa909f24cc4b99efda0c3434cfb3b97e0da4b924fd4d8831dcbf5c8972fc8d98215e811ccc77ebed1216e8b24c2bd1267a6c458f949936d32fc4d92645aace31d063be5263e4d32ad160ae39ccc39bec7db1d12304c718e55a762acc7a7d348695663be4fb2d))
(k 6 9 0x3f5f70d0cf224978e9fa65234224cf3885bc6cbf33c977ed04224f917e67912572e863a4c9b1568b0fb63a24e21f44f91b3ed161ff3f4b995832d)))))))
(br 92
(br 105
(br 87
(k 6 11 0x4cc99a3c2d92324a541bd2a891473d87b918735b933155494f72137a742d82f9d47d194890b68f216662250523a9288bd553f3d9964227e8ba343d8de65225fa93)
(br 85
(k 7 10 0x2448b1219f92a2348f429213f4468fa4f50b3311a4cd2ad14b89f94c82b45226b1694cd1a2aa45ccd214783791f3d489d48f8244bf17918778a8773452e24e99d3df22dc4b9dc4b9ac570e6458d14897e7e93)
(k 7 10 0x22a328ee4fd2e1ed7e9322e1967e24b3f3fcee112fb4785d24a42a4c46da24cd3b46cde4fdf68f5f834a3e1a5fe1dd2637ccc1a62a8286992c852e1bcfb02fc54ea24317398613ba4c485f2475254160e484a09f22891b338aa2d6e9d)))
(br 126
(k 7 10 0x85254424934b9943292ad129ea10934a90a4689350899bdd562343da541ed26a12ae6e2146395e6f14261346aabf0e64592e10a40a5c8b24c40a2249a367e2fd4214f45a5432a2e24a8d9fa4c22d2a45d3f49a255efb)
(br 91
(k 6 11 0x22b1b3988945a7c3984849146cde8b82824e999bd128b7d97e9d122244e608f93a36914845062b3345aac10792c860a24c679128b7d84fe46aa89fa362b334840b630c54659986590a4d56af)
(br 70
(k 7 11 0x454f711648da32740c48e7a156850f7b4c7539aa8fb8a89f13e3dd566b929b4216ca49d1b2a23ed0a24c76aa15e2be9e4fe132324e2be7efb8a8af0af24e82491ee93ce60b571373ec2cd3b1b2465fc0c32cab9fbde4a19e8b19c3599f1b272f7828f749d1717f0324646e2e1ee83aacfa415162ac972fdf73f8aa444f9154953a4b849c8cfb579561233e526af27eaaaad0a48d254559733)
(k 7 11 0x14125565283554544999645a2aa13ec3ecd14b94222d3a50539344b613a575274163907126fb34643051661eccb22d42121449229f089459a29718e4b916a1829f66308b31eaa9288b46caf558c725c448ca3dabdf624cc723684a5c40d21498f6af5f8a3b1c24d0224df6af13a4587dc855f2716667c6e0b0b)))))
(br 68
(br 90
(br 156
(k 7 13 0x1a657a4e6524e69a3c69bfc2bcb7398ca2dcae26cb70c6d347c6cc70638588f2bc9b18e93a366f2b857a367313f46d174da3d1a3912e578af3985b95c9fa2eaf8d8977f857c9d8e511fa1bd36284af23669a6e9b2b85793769c5c63c8c84c9c19caf4d8af69c6cf7591165789b69834ea68f938cf06f4d92e5796c5ba4e69a3e370507124ec74dd1b9f853e37158b84251f2746ea634d532364b33e1b41)
(br 126
(br 160
(k 6 9 0x4dc47c9c38a6f1b26623e4f4719e4749ba671bad899c348188b2ce931b31e2a6f0ce3f832a3cb35087320d5e1671b42ccb4ba044cd2711b9fcdd36b7)
(k 7 11 0x12f27697a6f210fb243374d89d8a527e9b9bc84f652cfb0de408af26cae13667c6cc72bcf7214565f5910231d4a18ea524e97a6697ac899d4c99c6cc77d84b98e4fd338dd645995e4ccfb4ba04b7aa8812dc40d241166531d4a4b8f746d3f4dd666f1d))
(br 66
(k 7 10 0x11b0ae47adb212b2aa87ba49692db09a0c343a8c6147908b78da6cae29448e1a2be369b3d90946cb7296173d1362469b31854d6e9b2b891a6ca53d90d31d092dca58588d98f23216b7a0cb431d4a24e59a16634b89724e7bcdc819ef0d246528bf5bc6d371d)
(br 56
(k 7 11 0x4742b9ff2d116af0b7236af8e8af968af1fd024b58e4742be4ea19ed1ea525a8e9054552d2ab1d22a8ea47414787bc74819ef4186890a5a8a8f78ea3c699ef0d08d3395e234de2dce619c5b18d1e08d1cd1cb72bc6e9208f909218dc140968f2069f95e371513f4dcf648e823de5f0d2c24fe1a9b93349d518dc76b29b)
(k 7 11 0xb32bc9712f0b34cb704766e1bea76996881a1b719ea924bc9bc76b224e81a7f3711740e469fc6e829b0f618ea514a7b3f91a69845a956e25c50606a9a7e1338698d032d92315e37c6d664f45bcb51d9ba6c9361)))))
(br 130
(k 7 12 0x7b9a69b1a69f05b96a72af1ee27eff8a9373e44fd4e4e5245ba17398da2c2762a1661bd3a9bc7dee16b44c8b4e91ef9102205162ccdf539385b1a6379495ba4637410ff8a84ebe64e4dc5b9a7498d89b10b26d16a5127459a6b709b978a5136cf0d386a4e7eaf90bec4788f8e8a8d26360b38fa37417b9510918dd2486da65a08ec6d6e9b0ca22d1ea501fcb7ac9948f458491945d2b2c169a7e42d1)
(br 125
(br 82
(k 6 9 0x242476668f4d847c9c474f937ccd6e26e650ca8f7ea2c16e865ba16195faaf063939fa3f50b5791d42c85bf516c7)
(k 7 11 0x2a68ba6c6791e242999274ce3a7c9bd3a8b2362167cd56421f3338ab4c13669afc7e9a68f8d9fe3f58ea12424fcca1fb3f8a82de428bd54908b799c553a25f210f99fccd0b266b727e8bb4c97933a0bf61a19e99a6d2727e4fe9a8b933acb4c8b9064cd16b71599fa662ab599792f0ee45d25171033fa0bf6360f696c9cfd42d8eaf))
(br 105
(br 79
(k 6 10 0x12145c96917486aa9d3fc90c3493a42f51217f93a85996971ea4788499447d1684bd66e22e6522f1586cc47a9214e4506b2751a29513342642f5be824a545365aa0a14f5a48fd13a4d9172dcce2b1b)
(k 7 11 0x42ccb1fa2831f4865a485ea1fb413e62a8b031d4e6626c938b91b3fe2a17c7f3fc54e128f7aa8490a1226e2a0df3345d3a4cd0913f91a3f41137178681ea51cb74946a17332fa40d1b0912a1fa8d4dc5c86a7e5253f0de9b22e5b999097ed0636af))
(br 95
(br 104
(k 5 7 0xfd4b9d44f92d2462de373d4da140678da6d6e9516e8589b819ee25b033dcfea5)
(br 132
(k 5 8 0x27e36fd13eb72364ec2c8d99e4356530a6c5b92d858c746c617ea543d91b4688693b5f4d96f15)
(k 7 10 0x455369d31caf0732bd364ddfb1b0b62949f358490b7398ff531ee4e95e8d4dccc8aa361fd1a0ea4ac0c3a92b1b21a8dc55360914dc0c3989b48c6d6e31cf72bc5796650c6dfb4112d7ba362de2a1431b7e842c0c26d0a86c6c63a3715236fd8b84298e9f2bc85a4c86a5a8a88d95e4ec56823f515aca6e6661)))
(br 80
(k 7 11 0x9b22c4dd1665881aa64fcdd37331363f4c72068da6e6f175044d89f26d273f63632c65a35fe22c4faa2cb49cfd63c543f87f8b88f24e85b1ca6a3a475368594d475fb3745a949989b8d88b2352742c819034866646e2e2374d84a6c22e7284917a0bf66ef5)
(k 7 12 0x26e04f9fcce36732cc3fa7c45d338a9ea9d11e424a093f84d5c4fd174dcce36af0cb4693642c9b52485be41bd36af9688b18e9311a319366f0b3468b34d87f0cb24a3459a6cdf23a088d99727234235669b02da7cb3a59166589d23d3685cb61211b230923fc96a831b2750a7aacda297)))))))
(br 124
(br 104
(k 6 11 0x2fc16da6458fe34c8b99a7c828f74f9cc3dcd34f91d0d63fcb50552a3c216854f8972fc82a6cd37bc340b32d4b9f63dd7e4b5174752369a744aa0a25c8b11a6d1eb331417aa5a82a464eab)
(br 96
(k 6 7 0x7a9054d8614aa7c4cc3fa953608b69ccd3e651f67b84886f4aa7da70d12e26c651c60a22c9992a9f69869addf69d)
(k 7 12 0x2acbf1278abec31d7e1337ba6cb75590d3d5a61573d16f157d9447b88593a1a34c6988f55c9dea31cfb16ebf16e38aae2b4113a558459eeab8aa3410d4fb4c973ec7d8faab4290d31c2dc939ee9fa6cfa4fce2ab8a8d32cc69adc48cb79faad2a1573317e1c58efb52cb42ace23d493a6c34d3e3dd574f3e84d13e559f47145915137210ee4dc9df705)))
(br 132
(br 80
(k 7 11 0x7b11aab26e9b0de7fa2c85933494f5469032673f0f691a82f526690c95369d1a67a8652fc9fa427ec94b58d3479fa5067ef59b88aa424562ed37f8fd13e5fc2d8e9309faa69b4b881125175371b3fc4d90b7acdd1622d0b5ab3c11769a06a622c9695f27e46cb6384599485afcb52ba40e9a40eb325127485177ea7e48d1ef59b88ea2a929828b32dfe7f)
(k 7 11 0x12a4dc5493936468ff2765a972364e89b2550d57bec1948d25a46cde2352d30a553ed30a25f9a64684dd0a1027f2353abf11a26c8d91a5a975988d9cc468932765a971237b92ebf07b32a5a24e91da491cb50a25cc146b4d3e1fa49d237a93327e9392a34458fd1fa6b4ba5425d369d558358b33fa7c24a429ae4659a6c1ed1d3fcfe3aa5c11a479ad564ba056ad1))
(br 52
(br 172
(k 7 10 0x2ac5bafcfb24ad30712988dadcd33f57f410fe2cc45c1e4e69c147d89f699213ee0ac11f6828b75f83fc14975983dd273fc14434a0c6cea3fb4d3e0918dadd2712293a6625642d306b4bbf556d10c74599e10745a7446d3745b3e4e127a992545e6e7b1fe638653d66e8b10782b2cfe4943b9162428b4b88b47a747a84b3fe4a8a9fda6a1)
(br 156
(k 7 11 0x1a68b45c5f9a6559168bd94134a62557e47d237ad04699ee10769aacde34c7145c144b9a627ca52760ac10b33792731e2e22a7ad0446a4e85c151645c8b698b30cb7f9f424f533d9966f093a0f05a9a6e595057f8a54550563a2cfe3dc3da5c59c6c40a6e48636595057fa2d9ea1)
(k 7 10 0x8d0b734d2b2d166454bf3d557411167d9a7051a64b8af27d1ac117e10297598d30b748e36475fe8d1a7054f85bc6c51cb74592f273f48e92a7aa5a82b4d56d10fd5591625c93a2d9e11669bfc22d1e7f98ea5414fea1)))
(br 156
(br 44
(br 104
(k 6 11 0x46d0a4f94abf2d45aa4eab07b4890a2ad1a971361595a9ea9155b4c4d8b50f6d34f9fc3dd7e49d5623691a7da69d)
(k 7 13 0x17e55915469a7330c748d2e2355627da6ac89b33c5593e4d9bc8d9ee5382c9426c8d11a9d5591b5f89f69c5c26c9f8a89b939a611a7ea169731c638cf271230de91d453626c9f938a585c6c41d3f55b4cd61671b67ad413a9f69b044fd533f88dd4ccf2a67f378c734c4d89b699fe2e4fcff31c20f0593d4c8db3d6aa1))
(br 104
(k 5 9 0x11b136f7236b509127636ab093a089b13655d047b40a5c2049525c9124c504e29d55891d053ed3)
(k 7 12 0x27cb326c2352d3e8a0c9566970debf12a1f62a0a741929417aaac27cfa1f52a2474192911505ead309f378b31073791a69a7c2ba0eab3ec14859fa31c6712f1b939074fc9b6991b67ad47f8c749902a995334eb246d53a0834e7f3709769bfcc70c7498ff4f9fc26e36cf3e84ea3721282939fac7136599251074dc9cfe3dd2746d9f533787ea16c70e6d318e1dda69d2163d9360f69b699fe2e25d6aa1)))
(k 6 10 0xf711b7a87baae2a8d22a52cb44f93f31d567dc148aa5a829153f50246d271a6bf1669b0cf8dcf449cce48dee3f63715acad425c4fb4e5ac111b2d59e455171027ead4fea1))))))))
(br 82
(br 104
(br 150
(br 124
(k 5 9 0x1fd46651f64ba74b311e22c7da8ccab70fe4d8444d68f13685a7606bf2ac5f956c7)
(br 148
(k 7 11 0x2fcab15653d063dc6c2fcab2068da6c2fcab99adcba17f0328ea787f4cea6698889d12e1ed7e6560db43f92e2d4ab63a9a0ca97608b57ba0743153828419ac7f272895a8c73052e54d572724e54e362acbf63a070b)
(k 7 10 0x3291e28c975590b639ac9d156c517e8da3a82862afd8e24e5b9acc5559a42374d4e57e4e88ead482a368eafd1e0f685afd8e892ae2377132890a3d1b0d63f9264bb1c35aacd205d63d5c42d2735869389963a2344f09363d5c22d8a22c8335926126711f6693f99622a9)))
(br 130
(k 7 12 0x9b2dc2fcab34a5c4d96ea3216c711f5582acd2ba974a293e34c442766951b065223d1223f7530431ea31d12642983457cc9c276c518b4934859983270ea234c2b742cc59485b9473b47c4d88d5bd25131b24a449f2106c12cc59c9c2ea2260a6e52f7)
(br 90
(k 6 7 0x890f792ca51d18e86885b1d128509bd16367bc4406b9296652514a2a4b2918e478cb1d5490b4a48dc751303)
(br 125
(k 5 7 0x28c8b116b713a7f86932b04c71177c8b73067a194c18ec9c25f1d236920b7314a99c9ae231b)
(br 95
(k 7 11 0x651524da5c2a469aa8b72889d9a4a9276b732a8c85b1c8f89151435a5c42a3e88a8d1a47c8f89b42d0a8923a949298faa48eab24865269aac6c92a460f64d91b3b8d8931f29b8f83fb148d11aa988bdc204c74f50d3e44098f0bb48a8a24a918e5488d976530b1294798e693e6aa252c50d28eaa47f42c9311d6296ea33291d2047ca75371527cd14a4c6ca2ca51b03)
(k 6 9 0x49c7494c0c0b69d3fd66f716e13ef75993311e4453e6b51c6c1369d60a5c15285b1d268f91d08b4fccb1112f1f48e4e44446c7e36ab))))))
(br 125
(br 124
(k 7 11 0x1fd3f1269f9174fd46bf0fe26cbf4eb0496847aa596c720aaf14612d3f93ac109351afe7e2aca31fc23c6588f88d3d16b712e3f89b4eb066608bafccc4cebe4cd8b3f27e9cc5d5e047b2cca53e5aa924699b158f1515621447831994ff2d5b84d81fe9f453ba758220c8911222a8db0a3c28cee1027b44a74a4a7aa7aad5e07944abd8f27)
(br 84
(k 6 13 0x57c6d270ca5f96a57828e5a2fe3657994b5388af7e9832124e499961572746d5f1712d518a7a4e99a3d96c713f98a3a0a3479567fa3446c5c8eb1e2a2d4a9cb45fa363711)
(br 99
(k 6 9 0x24e7b1a420b114e52d3db145fc2c10eab2723ba9e8b62a844591d22a969173f9ed5e2bc4788557c764e14d578cb2bd6a7b0af93a6f1d7e84c5273dabe1689)
(k 7 13 0xc11423fd828b0a35f95e2dc4155932b05166917e578810fe7ea3c0afafc752f4799e7fad41bd3a4751e9b9feb745a24285563f889519110fd62a848d9fec116e894591b1392368ad34acbf5128157c5c5b949146bf62a163160a4fc5f96e0f6bf62c6eb20f642d17055245192e1dc83195166912e25493578fd459e58210a8b146bf1464cd1b45adc22e1645d1b7eabd130d))))
(br 90
(br 84
(k 7 11 0x93a052d0519c5024798e2d33b09b1fcfd43297454b4cb03032a5cea358ff1eeaaa3cc744b2c90a1a46c9fa72929363e17e4dc9419696fd8184d9fa751064592e479ac7ea25972909b3a907106bf4892d09b86c744da0663c2ce24a52543446e7f1d13631d038589b20d3e5163b37083047d3d371fc749f9f88b1367f23c4d9069f81cb4cb11)
(br 68
(k 7 11 0x9ba064a49bce44766efd909032be1a6523a476929ba0616c4d96e7ecde1a2c27ec76428f2cc5991728cb322e7b578f74859615f4921759818a132c978f645d0d85abe7240c8ea52cb14281cddfa81057bf51605b47c9d961ac42a2c4fdfacb8e8872bccb22e16127aca1465ce4fd23aa1a4e7ed3cf6c7)
(k 6 9 0xbf8698e5985ba0c71819967907ea7c8d13e40cc75fc2cd6117032cd9e59136598cb6384088b32bf4818b37f8819ecb34098e793f842cb242e068b13e40e167facd9ea1)))
(br 139
(br 95
(k 7 10 0x9b0f952e2a4fd4b7ea8c49a428590d07fa5a42813d862a0447aa556af15e5095210a3dabe16314a98a857a2449a1655a85fac7062a858e52d554cc554f70b57c6c3f93a42ca5a167f6384e8a93e6a27e9ad4613a639ac2458e4dc5d32c2d264dc7ca8c21479275124f1f23c8f94e9fd3703)
(k 6 9 0x4da530314657c54445464cd5f1b18a3f8909ed5e7f8af8d8cb6389b2068dacc44b1e6ea118e0caa331dfa11b112863616e31d8a6915e8d15e3791e2bd1aa924214f38b1caf8abe646ab))
(br 146
(br 84
(k 7 10 0x4351131c9f98e2365340d1b231364fc9b8f8c73de220ca4d8c746ca73f918298a3348d73f0777fc84244a30d68d9fc465aab08d518870fe951c56613f034d88dcfc46d464dc0e523dcaf4447bca5212221c566c71221acca2362a254715982d8ff114a537033784da5c96c6c8d88d55abc96a22c708d3f8715985b2527f4dc0ca6bf)
(k 7 9 0x59c8c41d6642d8eab10d27d6e6385958490c1c166c28394d670508d818315ef0d2d296a0b2116994c0cd20fe62c34c72368596618f0b498d7033cafc489fa4a445bfcfe15e5f9a6422048d840afe6f5909b5fca6060fe499e4629fa85ca58ea1))
(br 153
(br 95
(k 7 10 0x7f12655abc305529483caa622137533f849b055f0d0a9359378590b49889102792a537032162a556c722a456069089ea5a691028698e7922aa28a9a6ca9aae5aa98891b222ab22260a6c9089b81adc86c2c9bbf65261)
(k 7 11 0x11e32d8ea921a129476428b5488b7c84daa445536f94eb04638cb2530304dcdc629369d8ea5a2762af946c8c8183f643295787148ccb63a8457916868a114271116c563863c44869114853f31e3b2327e9085d9486fa686188cb5520f788a3e53d0d4f6464f21a514f71ee63c8e22652445798f150c748cb5f2ab))
(k 6 8 0x18303434f91113e64e8db1d3711543462a7f2d549f2ab102a9a921361a506c18691f4542156e57c9c93b05f305)))))))
(br 85
(br 124
(br 123
(k 7 11 0x13ac52e4a90855cd14699362a57e910ea3298ac711147d8a315725493d26d2248cc56388892740d1488a44c7a79f424c5c92311469a65486f06d8fa044c446a06831162a2c48ca2c451a4d8a6c452d0ea32d55521bc47c45a632c19646a0c7c4686534d415c832c754d54c458b33)
(br 147
(br 104
(k 6 8 0x314a2a3ab2a4c2460b1f13a1ad2b2d0714e50245d1f49a462456ef508e88b34e8ac54683c88b1e683454b52b11)
(br 92
(k 6 7 0x24ec2af2821260b1f29e4790557853e83058fa1434e668a8a7cde8a2342393e7553c2988b32c568311)
(br 84
(k 7 10 0x89d04fb34c469a644d73a0abc15e75a08c569c441c55e8f845cdcd388c748b9f64468a09238c7c578753896711a0c5418f4f8a91f3ed4f4a8fb2467115ea7c44eb2d153699233892329e4fb4c63cb4fa25b3925a71047b166f1145a2ef5)
(k 7 10 0xd30e21f4fb1eb1749abc4aa3a272d3a2a2a2727d828268fb058f88d252a9b4c99c8d0515e51a6663d05ea9d0da0fb413ee8a0cb1d4566610b378fb4522a889eb33699454cd1628282bd58ec513e8b85f4591f3d4935b87d29e7a9c58e91))))
(br 138
(k 7 11 0x136b082a546937d8c7a7c8c638cb3d416cc754abc659eac508b578a93158e93a0cbc0eea322e7f1f0d34991a18e51a1c8b2349ca5e9fa4d524fcc734cd63d46389fa5e7157d6c639a66b18e6989b57a4c28e7f1f40c5c8f8c74884b552c729e2a67ed33592344450d272f47d2e16e6291b3f53c578af698fb9f857bee9f110ee4d89b91c7c5798a69bd50333)
(k 6 12 0x14f9193f83aa44a93ad10fb578f5698b734d1f414f54e9053d41272d4158f0b26c99adcd348842a2c82abc42adc19657c5e9ad35c848c69a4eaa48e5a750c734d965365a652668bbd55321))))
(br 130
(br 104
(k 7 10 0x49d1b1b48d8b294a8c639a68d92993859c6c4a567278f88da6c4b58f0b34c27d672735834cd3211672749a4406b7aa23270409adea186231b0d34891b2d948888c534e931b23e7a88d8891facc9cf2b516e47da61a7118d92520e11a934bc7c3cc464eb9)
(k 7 10 0x16e16b3f0db4f26da70d2367b9271eb1b13686bde4a26c234d69720e4dbdd6a3fd073d516b31267a8d224d073d48dafe16c7090a2c93936f7598570de9316683c2c1f7391232ed262a1279ca2a8b838ff3ec8b36b158ea116a5b8b734c40b14f786842a2caf116b734e42b9))
(br 136
(br 104
(k 7 12 0x8b0b53aa5e3f3f07e409664b8469ac750a93a96ab3a08794764618e952d44ba365b27097469ea50493c8d2a08d59d0493c8d6a282691fa5b9e523266a2ae45366e2ce8291aa44b826c8d3c9534159a46b53a93906d9ba833f48d8b1b11a3a84688d48d3f49994a29d5725a5390daa96291b23a469b427e7b4d93f4793f468811d53f2306b4793f96c1d6ad3)
(br 84
(br 89
(k 6 8 0x494b51fa8b0b59f94122cdf2722e1fe5f9d6822831f3fd6b1b093a5a5d92875256825ab1c1fe5f9d45fa56820ba41cbf46cfe4a26e26e831f3fd6af7)
(br 75
(k 5 8 0x7dcfcc72d46393f5a974929f65aa347a845cfcca930e25048b3ee7e6390726d6a75)
(br 54
(k 7 10 0x22f1b3dcc70f79298a4d88d3283f5acfc638b59f8ea3d4d22bd3f46832cfcc70659fad63a4fd2718a7a8f55ac6c4767ef74fc8c4fe2a23636fb0530a65d2367e18b3f998c511b158b89f23c4793e46cfd6ad3)
(k 7 13 0x27d411021947934847c8d3e3f48f08d9751f4f0eabfa0c5c4756a16a6297475a083c96b234b41347d254711ccea314bb41a785d0ea5747441926459a49f328fb0fd439757f3f11d7b8468b58ecfda601f4d65a974754f8b546cfe5b07))))
(br 92
(k 7 10 0x1235048b11ab515e9393326e6d1ae3628a35c6c2352b155b91b08b408af22d1b1562824cc5408db377e88fdcc8d24c750f68396a62a2a8169c5c5a8755b8b53dd8a3ecb57e8b527e75085989419f9dda70d)
(br 80
(k 6 11 0x4cc7da8299a2ca0a8e2a0da4a9a434e72817eb149f88b495eeb308a9a45fbf50b49845a72592726d09f8aa523f5159ca0405d4092b414b62a15f4f2fe46839a58ac7)
(k 7 12 0x8b0951268b9fbf43d51691c9c204955a8955f8fd234b535c6c2d5024fb4c2d67e09f4d96e858bf349d6367b840ad5a70d2825a9fa4587a97c9f9391707ed24eb411418f93e7fad63611a86c943f49b94ad5eeb30f23a92d3487927c9bafe16c7)))))
(br 142
(br 84
(k 7 13 0x22cff24d8a4a9a48fa0415f7347c24ee73fa089322cd24fc38abd1f409944ce2e9fafc69847b4d6e919fe34d233fcd227ed340c1c9b91f32c13f69a3d9681358ff1467b9a71f12aaf13646b2cea1947fb1d266d1fe348cb4e8cb41c7726cd13a85c994770ead149a5c2fcd13a8b545e2a1fa5acfc639eebf47e820ba970bac725b1b3ddfeb3)
(k 7 13 0x2042053aaf09534c843f5161b4fd7bacc7eb1c4a846e2a83a2c953490241c8163b141a50951849c242de5a3f63e499e4359268f863c8cb7969a52a24f1f4e8918d72d5ab444a8953a91a126859ee853f502314d3868851fa811d64211659a4c7eb15422148d10a752849f8ee4550d485165987ea344bb4da293b28629a6126d38ba0457a7c7bacd961a7174344fda693b463eb9))
(br 148
(br 58
(k 7 13 0x10d0b728c919fec754cb4549a2f5196a28b331e5a7a91746cf518e9f9233fc6f20e4dad52e2d5672d5491f091aa4b734e42f56892463a2e909174857246cd318e9f8c74b8913fd672d22ef554890a4d1f3d5a34d0cb1672d3d52224ccb5c834e8b1f12ecb18e9f9071dc9b4b84dad5672d549742d61a4fe2e17e9332cf55985aa5c65a3e7a9415facd52fd)
(br 70
(k 7 9 0x1252d45aa5ca28af9296a6d0fd92a125a93f4587ec94b57bacc5095e4cdea247393d64e0f691abc2ce961526b91bd63632cf5166937ec5c62836947094991b8f90748c41da68bc241666b316964cc7fce6471b7a8859660b65d5a8b35b9ac918f634b1459a4e5ad1)
(k 7 13 0x10b3f4cb0a334ccb3587ed047e9532f42d26650af47e16524a32bd6e15f175150d3441be2e68d35a647dfa951a624e9f07b93a166991ecb35ad442cfd4890b2dd6a54a4e2dd4613ea9638d16982a6127ea4f1722f0b4985b9a65d4ebd46393331e629f8f59185d246f59387a9a66d0a6dccf58b9edfac5)))
(k 7 12 0x1152d54f0fd57994456667e9dcbf1fa5a8934b87e9dd162d5092263fe2a8da3e8b1225a91346dfaf7a4acc2e52a0ceaf47cf523e7a95f2340949292ff22c9ca122d572950fd578af65a3ea49ea812f8b93fc950d662a04f6236ff47cf559c5c25e4e46e9249dea2cd1b8f831636792a65ad1))))))
(br 91
(br 130
(br 104
(k 7 9 0x4de162245cb0450616f945c9c93890a4e894592d49e16d310635966609722441d58248a2d131b0c122448be64e11ac108d7a8575250a898da6c2365227c519087dbe44893b46ca4811f6b9938488b33051b292e446a2636a3)
(br 124
(k 6 10 0x13a34d3e4dc9c57851a6e4e49da67d15e9f90b6989d2046092142ae4a18f59ba443d437a253a24c38c7cf5488855cd0427d724e9234f93a2c579a622c9b28c4e9725144d98b3940abe4efb)
(k 7 11 0x27c458df4114603b965225ca35173f0852758242c85a2c9f4489f2cc48b044f97e22ceeb90d328caf3e8a30ee91458af7d88b5aa26370d2369fa162e4fb3b8b959894a44b922420e855c91b2d5131d23e678892e55f0b458c1057a0573252d53f21)))
(br 124
(br 105
(k 7 12 0x4cc90a664462e07f81a671d07f81c5c3d64e99c56d68b13340c5fcb4f54e896cdc20c859e8d129e917a8891f68b2725b334f92114f3ec9d3313d5554f4ac5d5f0b0853d53e4848eccca7a668bd148ba6715115a7bd552cb04a9829d8ea1a8588f9b9379082769f338a88f03bd3d3a2048f44abe4efb)
(k 7 11 0x628d17a8af8a8aa98a8accc47b46069b0b981b2c688a0c7c3f9263450737089126912762e3141e50295245a29b81afc5782769f1504ed3e2a8f28c08f2069ea90ee9d8a9fc45abe662748f2ca1965a4e9fc42a8ca79122351e26d3a11b455cabe4efb))
(br 70
(br 104
(br 89
(k 4 6 0x11b35a8c1ac3d54135c6d46bf)
(k 7 11 0x34c22e6b0f535cfe36a31a60f59fc6c94c0d361174fcd662ca54651028ca51601acee532d518a2911999aca369c1c8d93e8192616b031cd3625aa2a8242d1ba6aa5a64a4328f5359f63d636a917e969f669a374551a240c58d91b91d5cd3399337f93327c955c8699454d9e4b28d31f669c6e8aa90d3a293eb98884b5471b147031360d2c551c8c0b69f28eaa13e5b1fca34a8650b71ba2b4e52c1))
(br 129
(br 148
(k 6 9 0xa933c54a5a9b9377ea245a91f19ea32ce361373face1616a8930536bf19e2cc9fa8c51b3e3616a8912ac14d83fa7c929ea811663d512a965c8c4a952254a22f86525582254a2c5d092d512d3)
(k 7 10 0x890b54b6368588496a894dafc5488940972146cf8dc8c2f854ae49560b4c2cc8db0692266c12cd52126d3267235cc4416a8109b408b5212a38da55124548b27ccf2cc8115e2d916955c85fb3c514b528cfd8d8d32d4fd8588ab4cb565a255341))
(k 7 12 0x6b46c8b32c24d168d88f1dd962d4d6d30a334cd634cb58d8d365a2428cd3358af26ea334e3629f1145b048d916cf11646c8dc248da4a84c8d46b30af32d1206b4da8c7a86b51c6d7e07ac9e529b32c2cca91acc5888a37a89b57c6e461125c8c18ec9c5189b28e2257c6df62a45c944255725f0889955247c934ab044990b578a965a25a717)))
(br 136
(k 7 11 0x9fa6668a8c4f94649552688929a2b385859a44c14dc0c26cb32a4de27c51c8c5997254d062e214a9255a31b0b933cc18d81a5471b8b8693048db3d52236c168bec688fb21a68a8d720cb919829f48847c1c49b043ecca811264f88b8388714568a4c3c92932a6696a2d827554b4c1164d9d53e2369f41da227e6508332a0419681cb4eb0708145b3d52b5)
(br 142
(br 64
(k 6 9 0x1a2a31471b0b685937030be22a32a2c5f8caa30ca8687e9962eaf44bec8599611e4d1948ba06b98a88515e95274bed31a61962a2f88b24e81a7ecb090a2efb51abd12b5)
(br 52
(k 7 9 0x1126099e8b1334598222d9ea9041a252a33d52af1164a8ff549a22a44352145a24d132a8c0b3a0c2e0612a4eace361121131b4ab4546bf20e091b45469522a459174fd034aa757224cb0a9e83a55522aa75214aaa7582d3)
(k 7 10 0x18244a2c21a8dabd1295344146ff0fd45abd122bcff6099ea91462e4a9346360a9a0c5c54b4606bf09521a4a9169d12a45a8d721c44d19435a369512b07548499161c445926b9aaaa47d8d68d929968f29560b4c868fb4dd46688fd21c8b33c65a2552b5)))
(br 105
(k 7 12 0x42c44a7e8a65123217073f423f1740e174d379a295282848a368bd432d0b44ad43484ac6ccb4f8d12a4659a44a933549a30b83845aa41fe8b519a4a6a3e5f95f0b042533909a34d859962049d9973f45a7d12116a912145952689a50b0954b61611234507558da7d8275)
(k 7 10 0xa934485a2428c65a2481b3e8233e160b63d4d7234fa0433cb31eb230cf51967418d82d6831b12a4e98a9b1418f8b39bc2e0628c59a0e608d10ce894d941267170c1ae8c19996b3785c0c919666089f2a4b3379235a8c15052368c6ceabf)))))))
(br 103
(br 124
(k 5 9 0x2bc1028b5995e22c970f68591549d2145abd73050a981afc24d15548549025cc855efb)
(br 89
(br 90
(k 7 12 0x8dd2485a84b9216a91460ff9090b2e9ed42244b94fc14889464882fd2245c45527512240d522a416d461bd5e898d9fe1292ec0d728d1ea1fb1ba492547e06284a0c0c81d0c83824abc9ca867a48d4b7ac9c8195f0b206579eafd9490b09e9eaa13c97254d062228c484fe5043dd4e4e85a860a81)
(k 7 11 0x455471b2373f2365cc0c5c8a92e607254244a8b946cff928ff2e51b888ff24b291231be365c93f3dd1b7fd051a23681c953724a8a9eb4140a842a6064a494a8446c5d8190246aa64a2041531b22a7aa04ff51a3612bf1ee8d88d26d1646c7f9fca311b3fe43252420ba9b8d91b7f87f5244d9ea85c85028b50886a42af22d7305))
(br 84
(k 7 10 0xa304496cbf51c0c5089fa07253157e2848185750a8d6a22d1b1259197e0b6a35ac0d1b291f65a93646846c244491ab515e9b918b5236a37f8c12e49b9fe45a844592381a3457bed271d1ee2fc3f516fb0299d516b58d88b13745a8451afc35a365f8970a68dcdd16b50af228c50e2af2fcea1fa8b34bee7e22c4792d0cb2351ad45aafe0711)
(br 129
(k 6 9 0x1292bc424b657ae43165228c519113dca55e24d72a11fa859424a446c2546bf0bf52485a52a12e53e05764f115ca7cea14689246b9468af0ba3da7ca324f1110b10a8b1ed3e1ed5e424fd51d0502b5)
(k 7 10 0x82a2c51afc20afb449024a9052132950abc5f8fb5791d508af15e508a1102af85a2e0ab9085a5ca31ea50a7c4fabd0210a46d5e8b2e4a18e87aa84b90a32bcea40a24409729f82ad43ed0557911113056087515e815a8810bf07b88ad5058d9ee9f03da056a1d4817d8aba9f0b82abd730d)))))
(br 130
(br 104
(k 7 10 0x8db4cc5093348ba1751224d1146b04146573fd1246cff4681e5032714b3f94b4688696d36f71365251b1b48acc48862a171b3dcd34086f3fc811751f0ff4690249d1b0ff3f2ebd4b221669c6c47ab3270ff4ed5992959428d341cb31a67b88bdcf2b50b645a362b31b858174c75948c51c7c7b92e5191623582930b6518c145c464eb9)
(br 90
(k 6 10 0x1664d9344d9ea7d31462ce42d84d9fd0a1a6204ff217a964478f55990d4d9e4204fe22d8aa106b63a4246a16454458f73f41d8ab9)
(k 7 12 0xc750abcb306922642244898688d275f2c111b6293f30460be64e3de0eb9049d0260be55e236246cb93b1d722243e58250912af12f7c90b8d911182f993ae5174f0c51f489222a15789389b7b9498da44449426f5980f66591b88a058a85b1d0d1ee2175993be573412421ee90964948c64d91a3c9f5661027f9fc3f97e57c8462a165fb1d4246ca3434628cb24d112064ec70812a88185c857325)))
(br 124
(br 105
(k 7 13 0x1968597486a6f1109b42e4e26ccb3de6649d3342e9e6f196859f44764e85927040dae673788a2cd120626e2265c5c26e2e688cb22c446668326d52c110b8bafc1bd3a1f55232c7b0f61ee4e6f24e7d0893d93665c5d02af)
(k 7 10 0x3151722cd12a44e92751a067bacc54982af206345ee32e2ab9196304a996865abc4eacc8aae68232d2d13a5797254d04fa2e516085a5accb968a5c819ee0d73f22ac70a9314d6858479e4c14dc0e2e315a2bf))
(br 136
(br 105
(k 7 12 0x1d4a0b161a8ba44315158ba8426e2eaf08aa862e18a8d68b04a4a1a408923c8da5748146c4dc36468a86d0fe81508812367910226d1b3cc8da2b516a1a475196816288b92550b147a936b53692e13645a1a32ccc5f937171453ab4582a9)
(br 90
(k 7 11 0x20e3dcb49f881c1e5a3147ba6e46911492ea843d93618b03968fd42c3db163626dee26c40b154210b316367ba05a2491363dc7f5991e21a639026b254f62054226d0707ec6deeb30fd7b9eda2790d19390785881d7c8aa4668c9cfd42cd6435150f73721a51881d6cf72362ae43a8ba518653d49b9188b26c56d1e5c98e6b136418da3dd5b91a5b1b8a8f70d62d90e85cb60e0b956cd68da8d2ea9)
(br 95
(k 6 10 0xf7236c7153030d685846b05363f4c12840ea8323582a930ccc284859e4b92a606136a12e4a97bc942a4599829b8189b2a4469526b146c58dc5c6383aaa44a91a54b16363f4c52a5eed1)
(k 7 11 0x81a3717344af11b28cb38b862a8da2c10d160aa481a365788db44b665ae4929825c87d22c63b2d52236b90ea46b05a2494c13448698e68aa65a970fe1feb331d262a58a206b307b929eaaf12581b1440d8ab903dc5d8b1b053e66c565b1e461fa4fe4ab924a49536b30f63051646c8b7a8c14db166ea1))))
(br 142
(br 90
(k 6 10 0x35ae42ccba7fa46d11fa2e90a2065d5c9a2750b9314ba345fa3f4a318a5d1ec518f62a4c52e9fab98195e1fa7b174838a9924f6c550841ea7093150a81)
(br 95
(k 7 12 0x2a6068d152691522a58a40e1669a046385ca4e06126a12a5a62e440aa4a717085a4cc5509523146b1038d8369470335c8cff216934689321442d24549a64fd334da170340c240e6a12a427873abb06062a50d7b9231ecc1698a9639bc629fa3f52e1fa936387524da624649a3469a0546d1)
(br 105
(k 5 7 0x509a48d10a7e9a28112554abc254a18ba126885091b150ee689d41dd423ab1552c1)
(k 7 11 0xd12bc1fe126888b18ad15184498b1b4355ec111531582a915e6585b0d6504b709819a2b91521ff3313a7fc25825c8c168849c8d84b0446ae42e4c1494b63590949596a917254982d191a5c2ccde498b37f89318259bfcd2408c508d2543d9952662ae4c1136b39b8b33fc3dd665498b1b2069090362ae48d8a965b1e46a1))))
(br 148
(br 70
(br 145
(k 7 11 0x1eed140c8ba062d64e62d2c5a8309a2a30b6b52b8f51a2c50b6d3999ef1b1829285b5a9ea0c168a8c60c0d8a3045996b2d05d5985d5abd64e6b16a3dd665784cd5e95315829b22e45da63d46995e9fc9606cb)
(k 7 12 0x2cd2d0fd3593685afc5995240d723d5a2b515e5a91734582d30d12f8d34492e83903598bf2072d34d822fcd317c579a68910396c1c81acc40d7e40e5a69b06d66f0c542d7e2bc59a0f030b335bd56a3d4af0dac52d5a681172599829684dbf50b5f885afcaf1a212a62dae2ec169a4c7b8c58d860b4460c5da6ff))
(br 64
(k 7 12 0x49c494f565aa44a8fd26ca91fe4a2bdea22c46cdaa92bd8aa1045d258da13034d87ab1c59c0e16274368f71b62afc1ec329eaa30caa298a7a9757e22f393f462924a31427b57b4c314fd2d8d685916599a63f4d3518fd1fa6b1427f15e41e067ab14f62e4c50ca5fa0f0328462bd4bab5)
(k 7 11 0x68acc12b2d849a2c10cb63982194f53443d64ecb91aa435a364d8a96288b983038591724c549826f7eafc4495e2368925d5206590a249534447ccb3286596aa582d3069c0c4d9a662cb50d9182dbfd23549a240ca4a4225d532d2e8578deb32a5fab5)))
(k 6 9 0xb9172549a2ff1a232d73231465796a688af24703345725f0ff3599668a5c518cb5c82e64640b2d5e89112688de344f791844b453a146bf2d4688f740e6e3de372340851c6dfe494b532d72b3)))))))))))))
(br 124
(br 125
(br 138
(br 92
(br 87
(k 7 12 0x69885a4eae22c8f3682aa711a68f40d8446b068b2b11e2aa712c288a3d023255b33045a242251693b088d11a64a269224c4d23e9e145b0a4c609344869a28b05236c28f95c9c938a351657171625599215664c86b60a34493ac92ac8d2b8d32be8d2ac5799869ccc939a6a30ad54a4e69c85264cc46cad9f3f)
(k 7 11 0x28c99b3c099a2e7eab62863a3d6267c4431c4eb4d1e2c29d4595616267925114baf48b85591f33a78b12ae7ecb026a63abafd4625656b3c56aaa67d3e6617f2b45c95a674f698548559934951a3e4e08d5e8ad31838ccd52970489c5560b0a5ce33367a2c249529992b2fd6190b4cb0a5634c54aad1e5fa8e7e93))
(br 134
(br 153
(k 7 13 0xc728c2c45bb06aa32ec2a49fc2c6aa2dcb1b0a3c0e2ad499494d92e0e2b0aa516cf069d256212669d25822acc126a2a48b26c932accf38996ada08549a69309362d1c24d8a1c4cb54c8c65cd6c33f0af418bd2acb72b5220d34997a5547957d84e2525620cf459493fadc85abd834f)
(k 7 11 0x18e16ea32bc4fd462c4fed31522ad62c78bcb445d5e152bd2c4932bc314d2578c52a526a32c2525822bd92194ad26caf32d627f9f832e8ea9112c514a32d627f63c8c4898234d622c481578972ae47849ac4c59fa8c5b89358b4c589022c4816992e64abce227e9115734cafb889315f3f95ea59cb052b2b))
(br 99
(k 7 10 0x9c996a51464195e65ac4579522a57a0e24cd029d5593f092388bb2d27e2355e16141d7d1f3311e23ce229a8116147d1d072758bd4649562bc4cd5664bd44b91755388af898b165ab43d53a4591a27e4587b1c55e8d1337aa75022bc1c55e8108b46c454a12314641c9d3346abd62c5)
(br 85
(k 7 9 0x2442bd271109fa8d034908bc8d2b578408e2af99858d342c50761051a3d634904d1e55e53ca312e51ac51e7193bd4519162c4cbb0ab44cc206233f45824d633f5188116244471409b4a30e224c8d588959ea7140ccd5ec5)
(br 162
(k 7 12 0x294bd17a65adcaf0b72be2228c40abd822dc8116e2347957c442dcf22bc22a4ccf48d1a648a339b0692950255027f24e7e5f84997e7113a47af55234c0a9359028b34d1f275b8548892a5928f27491a4e95895a8271305924ad9e8157bd45787ab056e3054a2225fa943d49345adc419164e4793d93f12a22ce32b679171e4a4a6c830f28b5babd02c5)
(k 7 10 0x2dc9fac4bd1334867eaf09354851cfc17c833f93f51c9c32ca325e7e4fd5f3358bd440962ad22617b13448932bcbd102608af44add2a09560902534a8db4e2930935492b1fd3340abd8a117499475b17a3052d24f414e56e9526622eaf4ce9e4e656717a8bd2264fc89a04b757ab4459524fd022a420e668157b141c4839389351e6617b3f91bd6c29d))))))
(br 147
(br 98
(k 7 10 0x6f14a589fc5292624c498eea54e972a30d1429267a94612681093ab9ea9d3fadc859260e25f3685f2927a9be6627e4f0b127ed1498937a97d46ab14a51889a16a4a1437bd556c7216899615281267120ec2814e8832c5720f6a5638a8a82712a2a0ae449ac449863ce61699a0556af)
(br 133
(k 7 10 0xb11024ea6cb712eb905c9ea5f1727a9bd16ab14a55b1c22c9d5692d3d56209db2a4d2d3d56e22d8e7f13d4492a1e5ea2244acc4ad12641945268933cbd53a10251662952ae1246da7893324f2f55583dab43da258e4c44ac8b31e82a28c798c144989a1136189cd572af)
(k 7 9 0x4f45e95f312e4d11215e956f526a346ca2adeb09068a12c796857c8cc92929b8ab31e268518e56a2e2be26a59e9311a2c714663ae60a12d389069d05f84a2e42666ab099a8c7f84cdc12e51d36128b84bc2416d1e83a3b1deab1)))
(br 144
(br 103
(k 7 12 0xb712a9b93749ab45651158bd44a898a556e2dc2dccaa95ca2c13788bd5621269d1533756905222a9044e7f654cd2688a0b3542d729713f4a93d414ad10655c9fcf68a9509b9784da0e7ef5408c927f052273d25a27e819ea5441d3f44e6a82ab420e0e20e7ef54e88988b85d54c941572af)
(br 133
(k 7 11 0x1a663afc555174091744abc0e2bf6988bd4c828bd3268a7320a52a755e2bd8e34c4be8a55abd2b310fe4bd2e3245b9929d5787f156bf1053788952992af63ab4558d320a34eaa979785e926d35f9350a5cbe6209b5795c142fcad2563244ba65168997d555eb9)
(k 7 10 0x27f311359fcf455bd434cb7b2a5a2b4b99a8af2f4ab7ac1c41e6225a65ab4b90cb56c1eaa48c91cdd2f24707025e7e47d94cb117a847824ccb1332cfead16e18e8532cfe2dd5e4dda6890979f95e11e32e7f1145cfe5bbd67ab1)))
(br 132
(br 103
(k 6 11 0x7f9f8b126ead2e6ae97226434b921a16c82a6aaaa2c469ed732bab85ccac498ff139fabc5c8b98885796f0d2b44995ec52e63b33)
(br 98
(k 7 12 0x24d62af26a2af054f432c3526a30a32bd1a28cca2bd565c86997e51cfe9304f9b8b73fbd4a08f2af86cac5b82fa4c7f0609a29386afc434f597ccc0a30d429ea4cc2fc6586d45273f518930869b5273f4cd5e32caf63c8c24eae063345272f08b3fcdc97a6f4b51897a6eb1699234dd8e2dcab0a397a4c3f8c7a7c445b956cb2be671d)
(k 7 12 0x4745b84d871305525bc36462e4d18ed9424d2d0e240abe1a68cd42f646f521a829ea12b2dd0a96c35466982a6472d6388893632cfe699d41fd5e2dd46435a6850a388bd67a4f464c3434e5a8e8652dcd386a149195f0cb3f95f4f8ed54918a6cdcab31e22f599ac44a8af31e6a4dcab31dea31e5a4be270b)))
(k 6 11 0x53d175bc34434869ea98a756e12e45d22254fea52a4344712562e9d5f89d106499130d57c2c28c730a325c8ba4cca7f275a21224449351cfd2f146af2568b9fc57c2c04d92e75216cb3f88cce1ab1)))))
(br 105
(br 134
(br 123
(br 153
(k 7 9 0x32d2e7554af40de9b1a2975e89b0de68a4d82a52563b92e4452f1552232d9fabe7f4dac454a5a21471978b925a97b2c713787d07165aa421572934b51147aac549115e8611dc850d196c45622168312b49a54294a92a91140a6d829f)
(k 7 10 0x4a44fcbc2f54f978499b44bd565cd06567d12b3155625e95d057a08514e5e95aad728b05ea7c5c871214da7eaac4d93eb1978428fd3886d3f51eab15726c97978feb11626097a9f95c2409ba4e569f5e841ca52b2f49da5a24c88a0e6e4de56bf528419ec38cac97a6c3ba5688a7d62d1))
(br 138
(br 139
(k 6 8 0xb90897ed0453cd624ee64b52ba89c428ee64fc5e9fcd6b12664989528c4da56fd174b9a564d9c55e811331fd2a2ca952e526133498fe955e88b2e65fa4c5894a40a6e9227ca2a4d96c1)
(br 151
(k 7 10 0xb10af49a04409268b1965e855bd5020ba832e47132d6228c9b22c4a8614184abd5029f0b965a5d833305c946936093d58c2432d521f45ea55823242a5264eaf4e22a4af12ebd449720e27eabc1827151bd50341)
(k 7 10 0x6b1246d1fca33f48b4ac4a562102589f47a986c232c9b4ac8b16e7d60ccc3047110260a5460ae65615e8124c1f68a369ac2dcaf4096226c7d255822c4e27f918b109e8ee953f8a51bd362553ec10771855e4ed495889f60a06674f)))
(br 126
(k 6 11 0x2e44098295294294afa78244fa449a29f13e57d3e562ac68af4af978658952257a9f17a65a9440abe2f0b1124082be2e815592f4ac498f3331962bccb3cc5d4ac5)
(br 132
(k 7 10 0xaf2dca92e44ab044f8aba7d2624c9f6589ea67753a89bcad174bc8babe918899688ba9f2d29f23b2857a4c972469faaccd0ab10af449823055227223ce2a93455613952d374f9746595f2325e344ca2bc7f3ca4d62c5)
(br 88
(k 7 10 0x10a14b113048532885554a5388c144426e9f889d453eba2233f35a14fb3310a267373283f90b33389121d48506ba2c2c888ea1ad0b333e89f26c9310b3307d4fa4597171124e8e242c7d1c60a0fe8907f999c54a27c9b90638a8c4de568b9fc20e624b88356cd73342d0ad1)
(k 7 13 0x16e5110a5f97a6116e714445ba44988b738a22a92622eb2413e851c57a5bb44344a94f97a0de1bce29b2fd4a1ac35a556ec10a524c8b916b7488a52dda20d232a94294c295041a95a29d60ca49b889a0832cc238abd2f0c14fcde6612aa917e5b89557a245596e2255e7113e5596e2dca55fa44c18b848912106854157a9f2ac5b8c12dd062449b9fc835fa95a30b))))))
(br 122
(br 138
(k 7 10 0x2f406165ccd26a916e2dcaf6498253d5207d579829f28245add034510220ccb548a95bca45e96e2de86304584e212a9f60af666204c10e260af44098238ade9e9d09552502222a6cad49388c912a810c584a667197893a6625592712924a88d49d3338a069eab)
(br 133
(k 7 10 0x654fcdcab040a657e5582ea2481097a66cb449312052a995790921268933375bca426ec11264eaf53e27468868994814487d4ea7d6e0892a5064a8954ca04176664ccc23e9329d5793707938b14324f294a542727162b455727)
(k 7 10 0x5fb4457c8533050d15b92f2fc4492b4aabd322bd53090998289934455851ed21befa91c857b3383a742660608199a7c13e990e2a9999a2ab8888f28c54888aa66e264a994a7c146623888f888cb1946d444889c5520f3394447168aae12c5)))
(br 152
(br 98
(br 85
(k 6 8 0x1231ef070af93c2c20a934d64e4ac42a7e470928a848af99c5c4090a0ee9f4c89f13e47d7d3f32838a64514fd26a045ca16822bc939ee23c7717e675f4fd1b11)
(k 7 13 0x207451094451f333f47f28c28b1147b2cb91451fe067e946bf111689320de8ba055e216834dccb28a1966f1154a7c23c8ba7e068891112642cde2227f6890b1fe2f035f9110e30b1031757a943f9332224dccb8bd149b909659fd36445054254645c8189984ca5374f9174255eb1))
(br 88
(k 7 10 0xca65d15294dc2427382a6442c4cca60b09054d93099eaaa0ab32aaa3255557c5e8a2bc24c9728e5e4ad0b4a55f0982ae44749bcb54a42c94a6e5cc5eaa09b8188596c5c0f2659f8654fc468a12e515365593e4d126428ee5f2168312e51ae60ad1)
(br 123
(k 5 8 0x42511085a22d152afc41532212414c28532c196121de0a9311e9fc4556b9)
(br 133
(k 7 11 0x27cbf0e645d563f49994abc12965a056e2528ba055e7f24206fa2c9e8215f458b8bd2be6645c3793f6b96a7429452a753e4dc1cd7a65d3d6e13796c5d091214ea657e0f753133309328ba745162e732667eca55e8926e255560952266e9f5b89f206a52757ed1093a4e9e24293a4e5e2a49d5f93317ea78a29c6568ba4c24e12256934c9458ba255eb9)
(k 6 8 0x7ea657240da30545c5f95e688fd4bcbf1327eabd2a2653312a828caa33f5730922e22e3fabc8bafe064b45e84fa565a26cafcacb957c5e669d)))))
(br 131
(br 98
(k 6 8 0x111206bf32cb928c9aa5223e22579332bd96a51332527f65946204b957ac48493316238c255e27a9ac25961439aa7b094ce22ab)
(k 7 11 0x22ea52f445a1665adc264a540abc8b902242cb4243aa6652b10ab0b6b72bcbd99860cb42be2f2185860a94ab7ba54999110999aa7a82abd218585784b9470942cf428eaf4ca2e99d1490c15621629711d23a88cf52937929475054451eab7bae440e5213aa525ab72ae1617a4b5115fa95ee2527f2943d8b995a5c4b50aa31112faad62d1))
(br 104
(k 7 11 0x17f294b458972f70fd6283fb141c4feb181c742ac8eadd2a5c89f7b80b69547aad8a2e53925a71215630902acb99ec24fd498b15e81949d3fac65b170b99e88f14a58cdc2351eab62c442554f3f84e94a8714a4b53a935f9560891f6da5f055205121fa552227ea04fb3713a3995640a553f0b)
(br 98
(k 7 13 0x1725894932d57150c14f91555a2c858fd88d04578b909f2bd02589834928ecb8a854a3cab4dc57ae6233317e4f8a4c760a0ab40a7cbf85827e4f354f4a0bf6229915e2e4588e22e5834917311172444579c556cb8a8af2948109f2bd02ab2e5fb171722a4c14153e2e5353f44295e659847e816e9e97a4d1e579c44dd1f11558a324c4dd267f15624d72af09382a7d6309)
(br 92
(br 88
(k 6 8 0x999114ccfc10a9328c5e90a9784cbc212859e909aa90b45e8a45c468e309093aa933469f62a264a4c260aaf)
(br 123
(k 5 9 0xa923a82a640937ec265e2040da8540cf4fd10230923050e240c551eab)
(k 7 10 0x1214cc145f95f170817e93220a81102951d55f0922e82a745f99223c8b5b8c92dd5e22ec9518b72f53a0fd579f43091e57ccc2bdfa60a23170af9992f51c25271501965f49aac979784b89125d26995f8892749925c4e8c2455213f4fa27a82c24fd48532730e60e69918512425172f915213050c24cd54e25148aa4355243053ea4d5f0b)))
(k 7 12 0x26458c248a902425634914185a2a2dcb124cbd1fa40abc40d262e8497c24c855b9095e84fc5d0958cdc2956e2055e45c9b9030958b2c7b884a04126a340b062a0d69910b4c98499a124cd096490b4cc848589d8ba44424995f885d053345c2fd263fc256e217092132122e8492785d055e8107f8ba12398499971714949947091ee85a65024cd174eb067a95))))))))
(br 100
(br 132
(br 122
(k 7 10 0x51a667116e2dce30d0a938b1c4191127ec14a8ad3898e7f09b3f89b5783faa4544fead9b8af49c57ccc4592e579d55626e9723438a4d8f0b15e26e8d5190d2a33756b3c4790628c8597c4b95e518af23e667155891a567f27e9ea8c38cce1a09b9993351cc40654d9fc8f99aa66e1275b0e2ab0714bc2d8eb1)
(br 134
(k 6 9 0x183654d42bceab101c552751822e6673595b3c1c4950e24adee561413acadfa04eb06af2b4b438a26af9abdc0af54826ceaaf569c6822bd2d588b71fc9b20c810ad498ad579c428d265ea558315)
(br 92
(k 7 11 0x8599f214993557d547b897d5d26215215e9151d44096233d0b90a155e2172188cf4a5a6b0706d28e2a456aa19f5119f119a88d2147e8cf2c50b650bfab8b18891515a752155e7310af79ecac3a92a13f4bd2733926b10b133d6e2be175342849b1c40aaecf9a92750c90a4ecf3dc4b94b5789363c2e0b31)
(k 7 11 0x4b6162adee098a2c9755c2c26d562056e05945946b760a74409312051155bde7a950b19687b962ab95863abe263dccf24d034b66e0f73ac4d05b09533dc4eabcc71561027515e7bd6e565f0959fd0260a2295157399ef370cf18cb7399117bc4e7a1539ea548599e26e63cb5635515e2758e4dd9e1fd57116c77bcd49b98e1b93744d27678a9abcc7858939fc4dd26717bc1662ad))))
(br 139
(br 138
(br 134
(k 7 10 0x506b6a4a6c4d860a5452536559c4b999a2c9ca821c5631636d968bf266fd26e92244b12b49f9c44995f3fb05eaa312258824e172d22ce2c709b23cad226b62b4893f49ba494113649b0416d36b138972af)
(k 7 12 0x14531c1fe92444c1458ab8fa5488a925789b2ae3e63ab4518fd2bd562dca32b47e95aab45849ea288a2c88abe56b90895786b51895a5e5f88d919c53628d2a26c8b1164dd1c999ad1e1742bcbf57ea2a09c43892ac140840a924cd272bce29314657ac55650d5b24f49162579462b516559c58ef5))
(k 7 11 0x81a5b314349e85ca26aa21a2bc90a8d13557e89d2e49bbd6071f1039889b95663ab65a29657adcab26c4d957279ea1a31c38a6c99aac6389ba6e63037aac40ff27172af0715fc0e6214aaf1565c844c4cb957c9e7a063a255f3d2e5fa15a4acf44595a4a8e649d562bcad63cc65a31c52abe1a18e255573105fd14c715a459373798c0deb0b))
(br 69
(br 138
(k 7 12 0x44c1658244e8a4f5569502a29338aae3e8998ead0e224d5a44405b57ab6a288d3e562ccab282889faa314144a9e7ea22b72a25568271242a8943a0ab63eb915ea0838906af9982055a4a8e293558af2ac38ab58ef51810e333489490e256abc418aaabe7f33d2aa4ccd820fd42d4f388aaa4e265ccbc4485bddcf5388999c55a0caa909b2b6667160c7e830d)
(br 123
(k 6 9 0xb915e1fcaf56973310b982c7c4b55a2e4ad3a8ad9e84a8fd56aacb98fc4455898d15722e55f1315e568cf2bd1313d2b65b11858ad0ea7123e959fc1fd6691548389224d6231f0afa0cadfb0d)
(br 133
(k 7 11 0x15aaf31c4f50a56ae55d0c756972089a0abd2b47e1afd1379a855a544aa269bab67a2049d31c4e956950fe9092d63ab6620571bd9e319fb4f5c88131ccf10263875559e46398deb2723e9b89d29f454de62106814ddea47c4eb3caf5cc0c156f5435062747aaad0d4a8214712b55f2b435721525689d2b4955b9fc7ab3e6f33)
(k 7 12 0x2ccad3293d3d513414fd558ad1c5378685462735415031115b89ec4420ab66a82c849a895d4521aa92182bf57220a812670d0b5a8cad4160640d05908908ab35415fab94484495b3516f214150d16e56973034ec7c4dc9d262909fab98f9311ea4e871215053f5731f8189ea542de6ef513d579657eae6220c19ac7e1acf))))
(br 153
(br 55
(k 7 9 0x7aaa4b713a27616af22a81972868a9358b91065cabe169304ec0e3e15f313d6161eb3788857bd62a2923f95f1586a6c6395e1dc455ea86b1d264c44b6168aab50d4e81532da78714c6bf11056cd6220919a9c61a2e4ad7ec7deeab)
(br 48
(k 7 10 0x51adcaf0836084db04e20a52a4e29308f38aadee08fcdd529b19ea32adfb0d22a1cc608e27f4d88aa3c1fd829b5488aa22b1102c15188591e4490b38a4ca48e29b0814353685a0d5ef50b74e816e5686a4d5e41c95c550d518f712b49abd56b9)
(k 7 9 0x2e45cc2c126af5cc445c9064d8972bd5626e071f0c7919212c3239a84aaad499687b962abaac1c2be06106af85839a6caf0b157aae22f5136558ab4b98e2ac9b57885abc959fa256af85a4c47caf388fd47aadef0d)))
(br 62
(k 7 11 0x2e4f588c9cfd17226d124ec0c15a5ccd4f515a7a973119391f81b3c1554f57321578af4858e2e4f51eb1f8193526ab90fe5798e172af9acf49b98e55bd64f0b172858b9888b98981ad5255c7c549fa3f55f2b86bdc9590d2a2b98f82e59f110b92d936415571f07eae55f0b9385cb3c3f551516570b05995f355cc7e064f51113a5c85b44448c15571f054aae3e15e9cc2c579833515efd95c35ef4f)
(k 7 13 0x97a3f1507ed8d4b3d62a45521858ad2241c5722049356c5424d7244c86262e50d3d5158fabc90857c4c2761a7acbe2ac70f5678cf8982b5733d0ad2ad8ef58a857ae44a95a274af5ccf42ccfe4b4afa292d2bd8f3116657875558af2b58ef585c9c13aad256168a8ad2bc63c55ea16657a0440a6c56a763f0311f5f841c355210b3f47586a244c616b9578489c43890b48a548f91593ae556f7))))))
(br 130
(br 104
(br 123
(k 7 11 0x9b2cc9b8b9379069f096a06834dd4abf0bd9b8831625ecdd3e20442d3f375984c5269f5cc9c638629ec5e9725b4f89f59847a6c4d98a2f4b3469729f0715289159972bf9584f936b1136ad10a4898eb308546ae6632309f2fc52cb45c97e2447f41a4e1626a5ca5c4ca6e5cafe570d1371fab917a5ca2d3e22c8d045d451a9125286a6e7f3f5660b637c345297a27d222ccbd7ecdd371f)
(br 129
(k 7 11 0x26c7f2dc26e6ebf03994663a3e4628c8f1067f94ac423cbf28cc79183fadc424c19b906a313751afe524fd2b8eb1418f2d9b8b931e624dc4c94abf94c2c17c599bc28e92bf948568bf499670b12214a5893c91505022dcb128ce69b9b849a8d731f)
(br 147
(br 143
(k 7 11 0x25c25d17290a88f2859fd6651858d027f28d3615a5989f2256e81062ab53e314895b99517370379227ea269313e27e26c54587d0e23b8fac527e40ac546ab0d627cb15585ba2430ad2488b0c75317ea4d16102568fa58aad46b9)
(k 7 13 0x459569dae4f511655c4c968c728c7f44d2628c7f7a92b226959ac9ba3ac495a6e146ab31d2b4dc948b2a2d5663c4d262c44dd06a32adeac516e5c94f5585e98a568ad409222b4bd7ecdcab126b94f853d072916e2f4ad24c9b20d3e59cdcfe14a8b26e932ac22d5a5ca7d8f0b))
(k 6 12 0x972564fe26a331c2b65244c56ca54663ac456956038cfe564a62625e5f93f579ba4c4fd1af55185895b1363b1449c2c27ea395863a4e2624e1605ea6e6e225720e731098a6516c555cfe3efd))))
(br 132
(br 122
(k 7 11 0x98c9c41a6f2131c5595e2069fcdd46a38c71635193b142b69b97a569b88f20d3793b3c56883093aad2667ab5021b432d6e579fca317e578cb5bc853251d430c53cab44fc9f9196e4dca78c64fa0e4e9958ca4102b72bcb1ab98e2ac639567102c53e5995e9d2ae9e8315622d3e2dcfe2b4b163cde4f0b)
(br 152
(br 92
(k 6 10 0x358b72750c588af16ea3132c73f527290a327e066595e2bcfd28c32b1d26c50af40e422bca595795a5c94a427ea2e4ecf0af9392728ea5abe4249c1965e932fd8f0b02da7cab31e46f7)
(br 98
(k 6 9 0xad2bc55ccb948cb9badc1172728cc74987f31ca38187f15ac765a6423c9f818ab579032bd462bc7f28d260ee32a4d8eb1)
(k 7 11 0x1ee85a6467acc7b9298590b102cf27d3aaf19e85adc25c9ba99279b893cde16bd2869196e499024855720649a8e6e2875719649a6652b109394681498af40c2bd2696c9c40d2d32d32c785832d56810af2fc932f8c7388c765a65ee15e499035fa059e20665d0c24e974de8e8598f2d06d948f749ca355a4d62ad)))
(br 137
(k 7 11 0x51d5652931618599e16f6130652af0992c58ecb102679634912f12657c9cc74d6161fa972bd9e4ac85cbd3507d5e87149a9b278a92724ea331c63b2caf94ae42c46327d462e4ab305162c58e2b59609d4fa24c113995ac55ec5)
(k 7 13 0xcf264559c40fe51afe065785fc0cafb08f76583dca355c56928113a2749767b049b95665847a5caba4ac4658a313a51adc5b97e992ace20939ba349d609374a53926e24d574958b145792e0af5592eb1a48979a894a3438a5c4fc0c6291af726b2726a204b1a48972c42353e4bb049aabe53572d8f708b25d262055f297e87e96f2905867ebf5bc5449b154615e4fcaf2fd6f2933ca3c2e42b9))))
(br 76
(br 123
(k 7 11 0xe265abc57afc38a6a32c718f8fd1365598f230bf408713f5571fa48ab2fc5f98e559c455b2e62ad1272570b1498f982fd9494547e8249ca2a4f0b3f662b918e2571d3b9318199626ccb1faab8fb142bce220ccb0d6458ad65c7d2b3f8579bc9bafcab0de559c42bcde1b556cb162834d87732d2b0bf3fc7d8a1273717e832e4638fecb065973454b89353d564dcb95fcae170d)
(br 98
(k 7 9 0x1624dc834f8833d4935b9fc3d50647d56a313149b1c858a349e560ab4598e9389860ca451a4f318fbf4918a394929524792fe5627460881274fe4ad473507f5b97e5189b2febb298f91f48c32e3f5727e31eaebf13e32cfe7e87f5f8cb63d3e6303)
(br 133
(k 7 10 0x2e425263abd5a262af5cbf420d6e4a55e15e639bc63a5ca0aad5a13a49a5c3796e29e6f49a2c1bcf62626f4987753d56af5c8811c45bcdc5ba0c5baadeb272562a329486aa55483242bf5c8b72bcbf18e9b873274c73797ead13e5789f4197eb9988831069d4dc41c9c1966f122835b95e5fca5eb03)
(br 143
(k 7 10 0x5195e282af55bd419655abc639a96eb917a5f95e2bd5a12b5794f2b51757242895cbf44093a1bc972ad5a20c22c9b57a045191628d069d0afa793a58aadea28c3f5214489749a2c458ee58aad732726e2f5062bcde2049d5f8cb0cb379cc9d5682fd466b22c94a6e9b7a865a0c4d5430eefd498fd35afd7303)
(k 6 9 0x1232272707f2bdea4bc845690398a1a25645956b77a83d64f2324e81add62060a42b995bf42e57e17ead2e6627ac0c156ad988834dd4f7ac9d2729)))))
(br 69
(br 167
(br 92
(k 6 9 0xcf1692d9230b2d24c5231f2168fc0c4989398a1c4c25b24556f70c12d86124556185613042b692918fc546095a33d152630b1574fd6e5688d60c7d3efd)
(k 7 12 0x9d2b4a999e49c5eb3e6e24e7eaf4b74195365cc413b275b9c46590349cfd4f8a557937454fd5b9845b94a1267ac9c47d96224f541abc38aad8a47c85bf51526f2756a045989bc9d6e07185aadea2ae1a31c4de4eb72ad5a9126e13a8332c819fb376289b93b277aa1ac1))
(br 160
(br 92
(k 6 11 0xc533c244c1b988933c9f958af15a60a7e270b0e2568b7308ab5196d48c7c9584e912838fc0c42a1a2463ef713e9f947157b0a4e5e584ad156a32463f152160af3898244db4409565bab63f21)
(k 7 12 0x13ab7216bd1562257b0d16e26f2167895a6f2785871304112b79b9021665ea0d3a55c9c275062de6f038fbd449cfd5b8c73f5561029f24c2064e7eadd121472724e9d60b14609273c842cc59ba27274092113793a048fa4489a6e939e56e2164fd264fd278fa0556ad))
(k 7 9 0xbd244c1048c1c60cde4226ec12461610217a834eb0481a42918fbd4529293f48989b3d66f275b9391c4f73f5561374a63f0323e8989b9bc9d82c50c148451840b143e985fa24c9d90d863e18b1f122cf4844a52740bde0eb9)))
(br 62
(br 167
(k 7 11 0x9d2b4af2067bcdc5b95e611ee57b2c4e95e454e2274af24e7baacc2b913e569564558e17286a3eab7b8f715b031eac74e885a568fbdc7a9732705b5c8ab8fc5420d518fbf55e811ee23f03156f75c8b32ac20d67037a82e4724d8e2ab86a448f98e48d1f8188aa1a2463e8109b42e1a937b95122a9cb14b926e41bd64eb1)
(k 7 12 0x24e90bd48fa1abd1518fa4e8a9fa388f590ab43f915519fa63b1423f031069bc9dea31c8f913639faaf6284e98e7328c4f97eaf56a048aa1a49ccf24f0b0b72ae4e2753720e071f7aa448f8af0c26286157c4c51c7e4e1466389a9855f2f055986c3270ab519231f8a90b049aacb757c7e420e2490af4993e5598493a1655a45eeb9))
(k 7 12 0x81acc81adc44d3aaf1570d042d3a245371f818cf0914d9571f0c159956274915bc2e4ef50f731d560714e9368109d4f9fa8957b1413e813f521578ab6393713665c7e060f231d23311571f16613a3fa04793053e2ad8f3712657c4e4ead016d272f47d5e63a420772b48924e16af13a338cf42cab15a9357c4c1255e2d8af55c7e4e09155c7deeb9))))))
(br 95
(br 123
(br 104
(k 7 11 0x9309b8693ab311a435361ec86cac4dc7dfa2772917b2b12263cb61662a7c2aa9bced0385a3e3148d0ca46d1431c8d9da3f3589863c8e222726098a1062452739859961a1fc4e8fe63c1c4acfe20d370d08698f073fc444889bc34fe63c2e5aa5)
(br 132
(k 7 10 0x2b4b94fc0c93112264c1868815552d56cd45ca46102ad07149ae6561032b86c5456a2260860a4d117e82e616931ec9b4c83f9fb2b48d115e85b1b44acc2fd55a54224a94f888a3c9d31d322bc54c4556c5)
(br 76
(k 7 12 0x2054114b3125a445139a9fa8588f204c718f2d3d848cd556ad08d2630ba2ae485838a6e7f3f4409730b4987f3d83fa05361b444e82fd55a540fe95288a51114c5fa953c81ecff1d07b85ca49acae964c44de17110ea52a465a28a75183351fa3fa56830d28235a163d91f40d3626ea0c4556c5)
(k 7 11 0xaf09b8faf44492a62898c2d729f24657e260e2918faac08da4a5aaa82beaa935cc54409823052a24d730d9582462a88aae3e2e4c50b9316220b648aae2b1f1155e93e514913f4a2ae4639fa88b1557130934b61613e9b2ae3e3f4af95c36827d))))
(br 129
(br 133
(k 7 11 0xaf5ccac1224e8feb7126999495d514579452e69f554b6631726a41941091304d196a543d68283948f51eb5d4844aa627a8a5255a32d4e8992aa935cc7c3f84ea631f18b291a27ad444ed1460a122dca5689332d4d8a0c7c688d13f8f5489fb29418a5274910a53cb1460a126d15a4092d689fc4cb1d2737)
(br 77
(k 7 10 0x2553122ef534468a949b895132f58ba4c84894c5deb1504cbd4609414ca54489824ccdd2612137d0494a6f1712a50502994489512b310812f682f54e93716e52ca452a75a31f1a253e2a12b318b8d14a63e1a2345472929e4c62e1e49d68d164613f68c441ad463fc5c304792256e4cc266ec5)
(br 53
(k 7 13 0xf54d47f1eaa91829a9fa93093aa8389333125ad152896a829d7a9fa1314e972999a8d11353f526b995c7c5c8b98488ba82b98f88d2a5eb15099988fd10241d3f47cd55a484949331f7a972cf0999189dc752948e0e45d4b09d4254723988990e30914ad19584f622445330945e6ec5)
(k 7 12 0x4999e62a6462b441fcc5252938b87d346765b09526ab98f91f17315a791f33cc513a5ca5226a7ea549d135a08a3aaae63e2758a934c89aa4c4a95a146935cc54989154d55a5cb3c94a6e4dd26c58483fa94b70a527546474a8cc4fd49c7c5284e8e6951c53751b15a32b))))
(br 99
(k 7 12 0xf51562adeb09172fd22e09949aae2645c7b1263d51121d5224d114683b8e2934caae12c513b309525c92224484aa471081ad84ea04a9a5c5dea07149af462926ab11a499030989c5425298a4d114c911688bd2be2e2267acbc126b9a5891204717ac5e2a0935e95f1728f41909474bc62aab3128e97bd47acde122648ba442455a7aa635b4dc264a5989ea713465b0b)
(br 87
(k 7 11 0x1410ab7a927170bd2ae2e2e4992ae831f0ab9681ee7b4b8b8aaae53da0c2c24e2e1214aa4d32262998598a12b1726286c2c8bb1682fd23e85a562168155826d0b3f61a89216b918a24d7247c8fcfd02aba08559eb5b1562adea42cab86d8c60840aadea204c186d2e2f151564987ea4d2a24dea254f58583fc34b9146368e21ea71408a34eaae2a55c98cfd8b09)
(br 81
(br 132
(k 7 10 0x13f9a87f4fc95828cae6b574aa4c689171333f49bd42dcee8894b48d2f7a886b049a92344c4acad6e8112b5bae527150ab27a1333dabcde222dcab26448da28d7a894a1b1710d97a260e323556575707b86a264a50d95846b45573f095d5c28cfd2a3053e1573f13f5768cdd26c51260ad49a233712b49c366a1032b4362a44c1c6af2b4458a2b6a5cbdeacf)
(k 7 10 0x11f33c126952267a26b1f5c9077aa6452ca5a4dea3d63f1722e0c54c93f68c4c6087134486b058b174989b84ab4656c588862c5cd122e18aab4ada3558fbf424e5e4bdea151aba7e938981de7eab8f849aad0d2b6f5292968a4a4e1a7ad2e2f15))
(k 6 10 0xf64da571521642dfa44c5ec34f58ad2ca5a161272b2174b7ea64d103fc56561ea934547ac2c13595a269356827dfa932f5727ab3e9709))))))
(br 85
(br 123
(br 160
(br 98
(k 6 9 0x1152266f065c4d333515f2310d2dc7c32c9eabe2652489a56af32e1a09ca14718696e3e810c24683b93e5b10a39ccc99a2d724c41cca3333f4c74c80e67598bf44cb1d5311)
(k 7 12 0x2261231f8a9137e8fd21699842c25112d92f2bdfa811367ea467a3f457c2c4d4b64d5fb090751855f1198a544da164bcaf7e838abd3a2268513ea7c443e8cafd126888de7126d22126fd0fac74c8cb265111c44557a910614a84ace2af3aa2afd0af1dcea4d4fa24437a4ccac754c34216124451a26485446162530b0859d66311a291110a88c2e1a14993c4c2492238c7e2ab9))
(br 150
(k 6 8 0x41e929111142d3248cc41c58e0df0b48899a6d0b58ab45889a89f88ccd2211158ccc4ce222bd4a9985899267115488896c4ce22c729e29f1199a44e30d)
(br 145
(k 6 8 0xad2e4c518a63d7457c1c234713168b11262172c59e856972254b962a7cc783ccc205314a8934455a525554557244489a5698abd8b09)
(k 7 10 0x15293c745ca62fd262116811be3ac50ad45828ab4c54ccd432cdf0b2562b45ed3d164a462c751f998629e45147c548639bca2cb18e9591e934cc34409261bc95d249311d4091e2e4c737b2eaa23a6f0decb628c715a98d5c388ad40b2e6b090fd2aec58e8ad93a9e316121bc8f27d0d09f2891a1bc9f23ccac59986d27a9118afd17226d5a4f5274a94a0f2ad7e84593e22cde6562cce3f11))))
(br 98
(br 160
(br 126
(k 6 9 0x10d086d25028522e22cc7978639470d15a68c4e7e9332c5198e132549172b9f868932a322e4f112569e8fa44cde44c27e4f3122240cad52af)
(br 138
(k 5 10 0x1c4b61f5471f22222ce2b911103895b272dc7c99bd5160e31f3d55e2b47144d8e81)
(k 7 11 0x2673147c16d3331d02275a2f523e1e4d17a85b5787acdd8f0b04595268a8cc749840cf55e27c68a8e3f1315e2e4b4b4489abcb6345466390b1a313a2847a2c9905f2648145b45eb1115e08524e1a888691545f1c5ea8b222428e2af9987a9272f2229f12f4995e4293d88ae4a951838c3453d2625e732467965a658f09)))
(br 145
(k 7 11 0x23e2e9344468a228bbd4446661bd26c70f58b8abc1cf599abc11b2b47d115798e0c21029f57c7c27d5ef59983d4e258a8cc78bc541493d6960cb1799a3c5256288899292b1345ea9f2564562244c47cac95b45273f5193f2af5b15236a4ca78f598ccd5e2bc20c794cb2c2ab4f388ca68a4d8f09)
(br 132
(k 6 10 0x88c2eae4449fa4dfa1a2f5446668b09fab8195572fb44abcbd2611e712c446b45ea26a1948d9ecfc474ca46935476b69f88a8c264de13137a65961bd2610e49ac432aa4990be4fa3622c7)
(k 7 11 0x23e7a98e9923e7aa2c13e8b8fb443458e2047acc427dead145c2d17434185171ea99345461bc993458e344ce15a4097223d52650be2653e8d45c44265170c23e9331f13d4cc45462658e4cd0b0652fa4c408811c55a4c4cb1f13f4cccb114591345d0d47423aad45c7c6384a932a30a2329ce7e47c6545c45a2fd))))
(br 88
(br 150
(k 6 9 0x133389113293685c3442c712652e1c54649d0b63ab41c61228c2a55f5b47c1c553339182bce317146772cc57b1d26f510b49cca5349911f4b946639c5ead1)
(k 7 10 0x4351142c31e2285bd4998934454663846a8c38a16c77ac2488911a28d114d4fc248f8d129b0918e794fc45eb2722e554f5998329370d0a999bd61213368d142be0e2f4932be273d2125253e8ba7a45e52f593838a22af21a2bdeb3305155e717a8af5c8c756c5c1c65656a1a7ac262b23))
(br 78
(br 104
(k 5 6 0x31d2d2f44dd8ef525a7a88bbd66613f2d25a7ab1e162550b44e3f27)
(k 7 13 0xb7282af16e910a0c9e3e506168b90b999354b613311214563e2444ccc65aad18e0e2a92dd35998a0d8481244ad1462f4a7cb58e4b541579c62b0d212909214c890a2aaf1373328c99a2b272342b51715b0b63cdc15e63c2e4e42d33848952b62b414088596f27216c7488af15f151418ac7c2be82283278f896b1c96abe665062a4d091ccd5e639e4e2f5))
(br 73
(br 138
(k 7 11 0x5193d16e9acad5e8107e996824092228c974fc969229fa9ec71514b54154abce30d11f53e22266af4b4e21c45191757a550223e969163c9c522f5059d052d22d22ad1094b93f45d09519111574fe56715784595ab0cfc22d5b0d146226a31c4ad4595e14677116ad93c7e82b9)
(br 143
(k 7 10 0xf517222cab972af9e9eb41262569ea4f6172d04a9726895b574589915aa317256a2c328ea4ab467efd0d13d4195727a95a2b471689bd1617242a428b090dcd16bdc2c688d18588b4fe273509a3c8a368845a4616f5a0845a44abb465b27)
(k 7 12 0x3f53115e53c19e8254932af93bd412a50572af93c4c4c67e57a830d04085148d5598abd2a2055a09937899b2a2c972ca97a8caf5c8b9255a22dc20a42a925e4789557a04d17ac249384cd095ca5c89a5a22d2d7ac9c212717a8991c5a2c797895d048ba0497a2ea7cc50d14152d4f93bd44f62e95ae55f0b)))
(k 7 10 0x5c91f1bc445729f93a2c99881446122644dd3f1196865cbd1f5644f8998fc4682971ea25a99569a2204a51ea659be5e1ea68cd5110cb4092d25b3788ab53ec70338e2812427ecc52a8691124e817a911132815c8529c43894a88a665aaf))))))
(br 75
(br 150
(br 104
(k 6 8 0xbd84a751f26e869364349d13abd59bdc1ae4e869430a3cae4e8529a28f27428e2f58490d4ac958a54dcde22b1)
(br 132
(k 7 11 0xaf10b32d8e67ab42873342cc79890b90af4434f542c859c4cb57871216c7216cb56a64869ea3dc63c2ccf98aa467a5213e9bbd53a2669d09d9aa4ccf86b0494a6e6384da17554555a1d499a6e1a1674b26f2b27e93a669b26e63c2deab1)
(k 7 12 0x12131c7aa1ac105798263bd62a15a60a74c74c4275665798ef585851244a930452582cf10b4495225582bd86d0442d112bcb13067a42c52963075691113a63a6f0b988b118258c55ea122ad10b26d22bd13788aa44993a0de9567b04b186ccc9491e2b441bd53a2c58e11e63ab6224c4ad3d456a622d7377aa744c53732d5ac7858a91c545244659fe1a99)))
(br 132
(k 6 10 0x26d7b0d09b32d7af505c95a68cd5262bdeb2917a5c8b32be6af7196222ad1267bae6561729332e1a305ea2e4f54357b152aa2161a256b91370d8a93713fa1ca5eab1)
(k 7 13 0x31d5a5ca1a7aa3e21a63a24b95ec5456972f724e4fcaf47c3d9969f8a85caf5ee7d07aa1abd2c536659074348fc5411ef58aa1abd3eccc49a562e4d62c4f66591341c94a22f5938ad2e5ee991134e94544d113d5625144f9673526b0709ba2c45eed1)))
(br 123
(k 7 10 0x4ca1209b57ccc2ccaf9ac2662890c15e96641d3d4ac4ca6c525832957a540b69b5887d31d5ec513249860a125b4f84996d2b57857c2566b905b28abd111a2ae53e26a83a069113508142a0e88d153e5b598931ecb12cd8ed1)
(br 138
(k 7 13 0x10322e84a8c94abcc70499462128132cfeb72f44ac9b40abec2256af1cc959fc95ca58295206589035b8b12568fb05462131307140a128bcad5e204b163b1406096d3f090fb1f8189f63884a665b1eccb47caba2e07149d5e132b57ae42757a212a35b888a055e197330a3196af88c5d0958881946b32bc1750248adc8ba7ea795e4fd4f2bcbab19485783fc246b26d6e810fe578a311e57a6ccb99ac6c2f5)
(br 129
(br 98
(k 6 9 0x13665a7cc713ea305b0d6734fae43f868996639e50947ac4399462d8a2a675f0d14cce73f47d361e47f65adc4a5113e8f584865937311964ecf465bd62eaf)
(k 7 13 0x2dc24a2238932af4acc44f95eb909b5b94ad11095b88157bd4a289b9993345cc12667a4a53d5c9a2424991c4d14cdea9d1a28ea7a2644ccc44ad5eb905b31c8890aa347b468a1a32d42484a5b332666893732e2f3d11e1eccb57ca5eab113d4a93d7a9a250499345125888915e5056e2bd3260a54d11a22bcb14cbd6521373d282b0bd4d14e8cb4744ccd5731f))
(br 132
(k 6 10 0x5b9a25ca5a2555f292aab1051adc449325b502af9485188357ca562f504dda2934451d5198e1732b26d1d5786892958a8c94abdeac5)
(k 7 14 0x47cb1314629f45898a994cc63b442c451b15320b14d93c6313a9f31e661473368c1c3442be8af5588a328ac11453eabd8b1116294a3e0f665936af6282cc9d4487b26d8a2724c983294a972af47ccb4467a968c50af38996b14dc9d09b32d6e588b12e8af4cca5eb17))))))))))))
(br 132
(br 88
(br 104
(br 105
(br 79
(k 6 9 0x25c9bc8c428c52151256c18a93abcdc42cce470d0933291146d0a1ec9ba66791fe5447b9ba368591879236854bc9429ab2a22799292982824cca2ea258a2cb0d0f6446173746d0b31)
(k 7 12 0x10e1f48d2245c9232fa1448cbea1518bd4d93110d113295197d261ecbd1f68d98ca39ee2fd4c21a85b2855a52938292192cad2f2f035c5c83cad46224496068b9ed3624a9b8e24dd0dafcad2e7f08d5592646d252362bf25999dd2eff))
(br 130
(br 123
(k 6 9 0x2cc932467b1372e5270b26cc709f1fd6627c31d66938589b9fe7f1fe9f1114f926c73d8b52069fca5372510b3153e4987f9b4949fe7f31d664a5372b)
(br 133
(k 4 6 0x27c59853d6737819fca39424f87f27d26c7)
(br 163
(k 7 10 0x11a5b936731664a5374d9fc9395f1572796817d572749a869725a4b4f65087b4792d4b8ab23c3f923629ed26c725e90a5225f49899292be9fd265618e55c9c2632763bed2508d63cad3796893d3c9398b2f18e4ad2594cfd26a3)
(k 7 11 0x1fe1ed2691c9491927311fe479364f9263f87f23cff8189faad1b24a91a23375184f91f2303f9b64a9363d6c20e864c66e0e624d464c4fea112696a5d5a2634f1061276598cfc3f92f438891b26ec71437fc0c3d9264d92b3fcfe26cb740851c0cf5286b4abb110fe639469346cfe4b29))))
(br 125
(k 7 11 0x18a5f3fc8f11e9b0a6a233f4d9fc549472b64e0931de67552d4f538897ccc1c56a222717ad1d36971479690d25b4d2bf115950a1119fcdc2233f9ec6c96c356a48c8dd654d27eafc44a693f88cf5ea21a7f26e8d92324e1b2f26e8d8accb61a26e8dcf6233f62a8c8885954d1de8f2daa888a5c8f2856a27f112844b5119fa8d8a11f470ab28e4f4d07b479434bc45eac7)
(br 90
(br 145
(k 7 10 0x2dc972363da7ca3ab60f54fc963615740e8f595461a1ea86a4b3f21a92a568f0d240a7e52a30f5478e227c9723d522f445e6623e52f54685b25a92c4452546f562aac49652868f54343dcf7254793e9b)
(br 75
(k 6 10 0x13349d464b46cab11a444e27b06d1d4a69c6229b102a39ff4b24e26c236575f257430851c65655c9e8e44c46cac428ca38d0c95c9e232d)
(k 7 11 0x479479ba6c57e6e4368e40a8c4dd4628f374d897a372544c559464f91b4dcdcf74d129223372529b8ec5b85fa5c6c23b0d25729a59ad4643436cdd3655823696c458a9f15951ea251c57e5b1162a8c7b82b8cf1b2367bc466e9b3dcfc1ed3e28e86d2d4611ac728d5707)))
(br 145
(br 122
(k 6 8 0x4fa8c50c93a23214bd1c4fce64fd2e29a9f53d3f51ca44d95611a32a3c9f15645d3f4697d4627d2f33)
(k 7 10 0x519274b8f72d8ff2ac8d4985f5090b552368184696c94a6dee2dc13d1a9b2ac4da5e664452d26c47aaca12068d91140e528d51855aa423e0623d4211494acaff49a358f250ff46ce64d87b6384dd0a4997c969268f5184dd1b39a7c47a8c21e56c75084792d3489f97d2623d42a31114391a21d4249b1d56c5))
(br 150
(k 7 12 0x9318a7b0e61fcc53da6c16dee1ea9d1eb29444feb32563d9364a64e4dc83ca58aa31ea46a4e628892ce16c70a949c27d473d91151e0ec55194710b439262cc7b46c942369a41ce2f511a8388d3db158eab24a38a220e3334bd364cc0ee38aae5e930ab8389998e28ee2b2c9657472a69b98e42c46be4752f4a47a8c792d1c3de4b11a187aca4f71369595663d1e4e97)
(k 7 12 0x554598f6256c74684452e59cac7ba067b3f840cfe63ace1651d030ba4793f114dc9417cc746892a232b1ecfe0fe63a7e1649433d351113e5d4dbd40dac74992b519361fc2f86d3fa8c9f3db145097a8889728cc714663e3c0e64fccd2e5189f63c464a4c42fa62930da8ea4a98c458a31c0f6655198f3125deaab)))))))
(br 134
(br 105
(br 79
(k 6 9 0x3d9968da0c989829b1063a8a0cc50ac51498a9f49ba062165a22b411e692214790c19b9fd96ad15a6090a46cee0813da475b4ac55541adc6d4689)
(k 7 11 0xff1fc628ca5aa24448ff3bcb49e92399ab655d028508183a464a512af0810fe1948999af50a15b23928225fe57aa4a79fe7762894d2ca7c8c2b47d1c4ff2b15e1ddfea7ccc9ea6651cbe2a931964997a24d2312665a04a79dc3e912bd3f9310718b8c91c65f151030748d5e9b12baf95e4542bc9332aa499af65e2f47d9ddfe97))
(br 98
(k 7 11 0x77498774d9fc4fd26af27e1452d3b8ff24c49aa4caa30891ea5792d7fa0d46c713e3dc91926af9985150441dff2d1322672342a7c32aa54632c852bc933684fa1c418ee65a64918da9363aac4d81ea714393944a8c918fe9b1968f5488f6387506b34a648da153eb5)
(br 91
(k 6 10 0x9332d1d594f3330a91dd06af13351ceea30a39692b26d5e81836ae42b526102af4d9c62a28c57a6cea19eaf1267f28deac90cb4c93e41c8a99ef51f4a38d68d91d7da254627d36b5)
(br 77
(br 90
(k 4 6 0x1374bc38cfc8195e1f441a257b470af51c8cc9)
(br 100
(k 7 10 0x98bd47acdc2be4c6daaf22b03329ea8307d579374fe072525e5788f2bd4645c2055e3bcfcfe25ca32067f098bd495c56aeafa382bf5795a3655d3f91a4aaf67892abd030cf25e82f50a3cc6ca19475a0aa496aaa25c54b3e82272a0c5425ceb2d45c96acb25af9de6671)
(k 7 14 0x1527a8ac9757acf1374fd2f16b58e0e9588b4719f231532e85d3b97b333285d2b4713a85d114919d43aaf497a56998f23a9473dc95ccce277afcb45e9ea1c52e1b44bccdee1c52d48d5eab12399841a4b3f04b8ea71b6ccc968fb493b93f4986525d7a19e0a938d96669727e97a8c4089f9c4ee7f7a8f50939993f91a0c919333a82a647337a9238a9c49fc955efb)))
(br 84
(br 90
(k 5 7 0x20e7aa3c9f1324b838a5d1eab0ca33cfa4488f226067aa8ccb)
(k 7 11 0x1150e27517a146998dc25abf4b4ae5a65032a8e46f508f28e2a1d4a0c54e231caf27c971257f95e9320e17a96c94714ba3cca1f45791e717aaac579965e8cf19e4b9c4893a8a3149aca828f2243a92d4aeb22254fa09c62a11eab1fe2268ea308f55abc47b2c5193f57a4cca14999c8d477abec8a8713a8af23c5791e59a4cca0afa8f65989c5eac9))
(k 6 8 0x1eccb15e31d2e1f53e2bcf551996b519624cf551892cac196833f578971497fa8c4aeae9995924b659fa4cee2bc47b2d8efb))))))
(br 122
(br 99
(br 100
(k 6 10 0x2628d11e4b9c4598751e4714bd744689397c83a682fa8441a5cba56885c143dcdc8388f8a92e23d3f105313dd7e4a12647c545f1267b16a9738a04518974788f25ce2a9)
(br 125
(k 6 9 0xa0c550b0fe2a51e4b8c52ea17591274568226f2546c3ec9e9a2be168113f4b9314548d87d939ed1f4714617c7b4688a8f683d0c32a0ea94788f152a1cfd2f11)
(k 7 11 0x27c41a5c858cb11a5f1c62e1021e6229f22a51cf6af939154a4a48e27997aac235562172f4fc2ac973987b5ad1c9611aab2864a495d1e4e85a5cba15259aac29a9f93a7e97a5d272d0815589d2349f2d4f642cb544849511a8854c46bf2b46cb5a9a2ae2294c9c3895a3dabb0b4bcdc9592f27f1ba8865cc4419315592f479387b62859a628128e9789f9ba4e1705)))
(br 94
(k 7 11 0x469064d8ff250cf4b88357bec418afa592512149507474460a20c4967e24a8199a6df75305f2668f4b846d4c4ce4a9b092996668f22a83a467d57aac5789791e9b27e97a5c4cd524dabdf6495498285251e57d1c4f855d251e525373391c6c4d84f91e9b3988f12691a7e0626c67cac54a7c445331332eb3d373f4b90313e659e44f5334d9973f0b525d3665a3cff37)
(br 84
(br 90
(k 6 10 0x9f23e9212b4fd498da3ce31529a28d5694c1c2469ba6c8da6ea31034cd1ecba6a2446cc64f8408e28f95838a3c8326e7e97)
(k 7 11 0x2bcb311ea314742e6e9489fca490c6e4697091abc97998b3194479c64245d0725d46ab24a4be4246c8da6432b067e4fc8dcc52509f95e47c6e4721b28a325c9b9fc468caaf11a4c4cb3f88bec20d5e25c46cab24c9738abc10795c94715792e8f99841ca43053737091cdd36713f832a6c1967e830ca8f07f0868f999c546c9))
(br 89
(k 5 10 0x41a8c2849790a7416c9720a91aae7f24a41a8d0225e432912e519494860a51e471b1494852eab)
(br 79
(k 7 12 0xc551aac42ad448d065092e28d575d01f6564dad66e15b4ce46b58d92326c8aa46c555d2412e39c2c9b9989b4ac7b3f89728c99a4f415583fca44dcce465250328c4961640d3f949fe0a1467d2845ba0d6a8107d2368326d6a1fd1b039975061fc739ba6d42088cde4f2b46d2e48c9726d5721)
(k 7 11 0x4fe3694c1426ca322b2426ccb5794628c1fd4737508a311a4d9214cd2338abd561367f0e226e9b60a8d922b6a4abccb099899abe2a7147aac9b93338a8d6a26c6496aa30a315f91a6cf6284b5449fc50a0a5aa3ca589b266836494d28e7b3060a51cb6a4f2991abc419270835ba4f2951b3e0681))))))
(br 146
(br 99
(br 86
(k 6 8 0x2cc4451efb12d47b241b4fe315462468759a841967b4c90b0dac543aac2461fd3f3fdf743888a688a7128f2712197c2e5a97)
(br 131
(k 6 8 0xa122281d7c97a5612f6f9386b32c3eaad522ad8b2d1ee32e662a58b2304b91f6f9594d938c92bea9c444bbfe7e48c62c441dd5651bfe66fb)
(br 149
(k 7 11 0x21c9362aac5190efb2233716a6491a1f68d5c849a5b47444e211a499b58a7b2220e2aba38b9285922233f28eafa3df7151522f4af0a293468289967f5097251c3dd5e7b15e50aacb2a0a289729338865a1c9323ca11563d8a3d9505499c58b230bd11a38a4d722163f8e29350a5c55992468972357208d91a0a6d524e25952742c51a3453d6f2d9fd42b3)
(k 7 11 0x85a5c9f9feab055ccebe85b250524e9fbec57e069b93748c2a4c591a0cb38d8c515f2be411951a62d6cf649c3cb14b5137065888c3233f8499b58aa1658cb2bc93d241b4a4bfd1aa11235253f7f87b9ed154fd5e710cb524f68a95d52646c555d3c88845154c50f6599f45992e659682ad7a8d0cba6c9c59c2cc59b87b455595344cb144fe2a4ba85f73d))))
(br 94
(br 92
(k 6 8 0x24c973ec82c2c0f755cdc3dd5723b487dabc4b95e25d1eab99a343fd265a5330ee9924d5e3fca9a57334852ed3)
(k 7 12 0x8593705234829264daac559fed31fc236af7d91b3fda64ad531ee2a49b57cfd57331a682c84152ab478ab0e63f9a7372471b1a6ff4f91b4dd234dad49b89746cc619c734693746c671374f91e730652059e1ec8147a5d3651c814148889782881a5d4c5989f2cd3f40e7a32cb32a2939596b23c19622919033f4dcdc65bfcfe2569722291a7d1b13eab13e4bbfda6a1))
(br 129
(br 105
(k 5 7 0x4a537373fc9484a50b4c9b572af1fe2626d2521426da69ee6e9f)
(br 100
(k 5 10 0x15e67ae49fca4ff09b296afa4694abcf614256a8d9e81136a90ff252cf518ff08150ca4feb3)
(br 90
(k 6 9 0x23640abc3d8cb54a3c6286515f49d9e7d4090725aa5b3d52a30fa216a1292c53d8c526f0b2969bcf50741a7caf86d9b91b4a6469b)
(br 130
(k 7 10 0x26c7f890c44933fd3e216284fe9f28c9b409ec4192b2b546cf25250dfe90929286ff4dcfe4fcff4a546b32361373f9485b92b499464d98a7f09194d546227f5098a9f9b95f4dc4696e24d8b3f50dfe6d)
(k 7 10 0x629b4a90feb31fe9ba92628814dce22ccaf5ccad0711e57a6c1eea67f88f1fc3fa429f0a6a6cfe445590810f7113fd353e6d2221027f5643fd353e7face6e1fc3fcfe9f2528d862a7e6e7f9b49b8af2cccf4689f2bc7f4da0646a1)))))
(br 89
(k 7 11 0x2921ff050cb9fa92ab2469b9fea136bdca49492169f2227bcfc7bbfcda42d6590a5c2749b0ca4e9fe7d2b60a648ff25a4e9fead4b921205531239fca42046d95a43371490b72b7bbfd427f20a26ec91363ea4f058887f26e8da6ca38fe4dd9f2750895a4f373fe5aa3)
(br 84
(k 7 12 0x559974f26c48496a8c65ad6cb2b0ca32d6a6d1fe888fb2ad5e659533fe930707f2bd9241c2dcad6acf09695e88a5ccf4d92d8389346cfb0a32d4579b69e3fe0eab13788926222fb25a7dd4c1b6471b57a6e7e24c7f8a321864a3cff4bcb4204cf24df648d2d559a62cb3364abc28d6a64836abd566999e15f534dcff4bc4656710a35591132d6a146d312d518daab22265ad656c5)
(k 7 11 0x1b47f10299862abcda2aa8294996b1546ab25a4169242d729726616d0b4dcda0db373fc4a4cf82a04fea124608aad4b87d23749246a136b4ca4855a3749216af3e94920542b514d5697242d563fc25e2337508ac9fea15a9112dcff42e0a46d373fda721))))))
(br 98
(br 99
(k 7 10 0x1154ac5262aab036c467e8ecdca483dcad075a8a4c545492688cc50755cb4a49491c6562accb11256c4c65c1c1369265855aa4e32b969378ec8c3695a293230fa3c91a7b27213e8724e926d9587912645038cac3729e9f93f4bd293c94d266d98c1417e7ea483c8da4fe92774683b9066d50850a5a4f52d88cfc9e841cfe5a4cd23a4bfd462468915d5264688a355efb)
(br 84
(k 7 10 0x10332c7fbec4fa527fb4c98889a0e714c67e11e719592ba4aac919a632d6a34cb583867d25f71d09fa8dfe1ff332527fa8da613238ccc3889f9c4a283a8d5611e7129295c8c156714391f07146890ff95b3d6b2d)
(k 7 10 0x28c44435ab689cb546ab292b529265b4c1fe5b82929146b9918369cc228da7f28e6e16c999cc42abc2287ba4a8c829b55606b55a6e8dd256a1b54910536a52cb06560cdda72b2924a433cb74912922cc60a2bda62635d20a2d4d395844c166f494f92b52531137a484fcde630511126c9327da64fc9f9bcf4db03)))
(br 92
(br 130
(k 7 13 0x5248590b2de569f0d3a4af424da63dd6624d1142cb72cc4b9ee5b55e93a1669af6561264fd244fcc6065b1275993181a8c1a6a1d1c3992e2255f0b988a3c9cb712ed31a64b94355d5f0b95c847d8939587d93195c547d87b24e57479389ccac57c9f0caaf49cc616c7)
(k 7 13 0xb3919a6839f6851926985e89759aac25ca359b2481893256975eb4d0b3d1a634cab57946216654f842bdc3fd0a9728d66324918932bd927d9958f5509727e568b92b13f4bb245192efb63931818a30af648af7db1c25e94ce5424e55e34e232b051b4cab578d388c5c95a7a98c0d022cc31c63abcb723657230715091afb14681b4e9248ca4bec579264bb4d7b15))
(br 86
(br 130
(k 7 10 0x1fd9620449ca469b2d3f2b27e9593765b1c4fcc7ab9f69b8c765c8455ccb40893368811ee4467e6d59a424dc990329fc9f9b9b6060e290cb58f3112e26dee6987f1367934e0628c7f9fc3fe867925cab5998f49)
(br 138
(k 6 9 0x1fca34ac34e23170711fd42c71a703065a7e5609f69c44cb8b84b8fea163a066d0a31fd23638b325ac74b84da7cb312e93b1d563fc4ae367fa7da749)
(k 7 13 0x12e7d956648813fda73d0a325e7a1fe972ae92b30c9518cb29296a7da7171969b99227da7032926584dbdc919fe7f12b498ffa490b96a5c4da16ab11d26f2d02dc75ef4926e1fe52cb95b4d3e0b71d032a066e4a6467f9fc3f99e7fa8c49d4696b2436aac0cb3748d3e2ad1b9f9fe9759842e432d09f55b2c42e9a8eae62172196843a849f659958f55)))
(br 80
(br 158
(k 7 11 0x11332c25c7f9b9a62bcd365a7c32cfe4b946b31565362642e6e4e54d65b1c42d5632da64dd113fc2628195b4d3e34d37818a393767c9d0b26e7f9fd6685069a0469d24cb8b87f28d66819494b43288336b24a4996fb638638ab2d18efb1fed35ec543f95e46c85cdcd33fd3e3eccb6389b1368f1361ed2e26d1f111a6ff5e87b32c7d9133d863abd967f15e419970b0cb40d5e4fb4d02b5)
(br 170
(br 99
(k 6 9 0x20c93938af89a0eab24689a8693a0ecb22a1b438acc91aa2cb3f882d1d1593915115afc151b2b105988499667f27c65d7e570b)
(k 7 11 0xb50b55794641ce2266ab1fea32d6931508148d5e204ff3f9a61fe8a87f8291b5ad247fa164166e6d0ba196852d63a55c659fe0a819591341c7fa0a990fe85a16429f0409373fe925b11d429fe6d7b89f3fd2e121948909966e9326ec91298a865c9e0a24f059ba040b6f795bfcfe2529b9364fe567f064a471b4dea226e652748aa064ecf3fd46b3))
(br 152
(k 7 13 0x9ba7cb30bd95881948c9445178d8654b43f90640b246494388bed8f152522d8813f90b369531537ba4e444819fa927f292a35983289f33eae51a04a9a6e579534f9b606111a99fd7a49c64d4d379088d1479692b32d272709f49c2d8f05)
(k 6 10 0x1feb31a659c7431e3ab518e1fcb331e263dc88a36cf2066389b67d7d4395c140e3335797a5992b4f893c4c829a72b8d82f5a7077f92d48d2716638cad0711e3191a3f94f4ad0738bed8f15))))
(k 7 10 0xc74843aaf44b91b578813fd8efb0da4f81d62ecb455021fe851ff155eb4c699fe9b903408ff25d8e18e97137a3a6d7ab511b31d7a204bd698bd15234d7b370eac796849b1c8197a40caf2f636d309351e7e5e98efb8a86d484b3057a4d0236c0cbd17a50d03530a34856624e7f5e85ea3c9f81cde0b31)))))))))
(br 103
(br 92
(br 69
(br 125
(k 7 12 0x992a51129e4488aa4a7d23c899993a49532bd22258486cac895ea5c7ea7e4bd1d236669310d4d6662343896c7b15e564442848daba673583890a4c3889a6285a8a2897ecd4389fac99784c926fd0ca8d31488aa67eaf)
(br 100
(k 7 10 0x2f5032073316e85c8427a3089332d96422172114bb2ccc30bf57a2bea5cccb52674f81c947e816cafa0c6d6f0d0ee4f57a578774e88d1c41c4b6af5088d16f210e24396e26a869c55e5b498428e25b1b5212d52f2b)
(k 7 11 0x8ed5488c9495a9f353144b840a7c998188d10a38a0438a655e4953d45454ca462a65424d4c52a48589f2a6573788ad45ea0627dfa42e422069089d5ed8427dfa5ad3e4a1ee8d2749f17aa4a5c3053a11a3898a93508c14fd5c4bc844453e22a8150ad65705)))
(br 89
(k 6 11 0x2a50ea10ce13f2b4c52546a0a2350b648a127d6b0305b508fd8299227d6af709a96d1a5a9491fb6113b2529685cc40e327234b72b8286d0f6850b68d0fd2434b3d84d4e25b95a4d92af)
(br 73
(k 7 11 0xa991c0c2bd3f1dd7a1fa90a5c49505908759a96d3e27c2da342f4c94a6672581d2c3f5275e91349d3e819ec919ee17ac957893c85334b864abc2dc50a353a49c8d4b8416c28d57af40792ac164e2af2310260c151a62a7c4b90350aa4b72b055d93355789aa3428288a3a5b959112367eaf548a93f42dc8d958652a48d9fabd7afb)
(k 7 11 0x14226b0b5790b88a7c49c18c6d9aa430b3f52e23453e0b0b3ed5ebd091a34c549d3e24e16e469f358af27cbf1059397f3185c0c0c67eb255e21655d214ea5c7e8c946abd7a324b581840e52b54145787d4b942204a15a85097a975fcd449d2b5a84ad6a979b895c9cfd0fac582c453e7b))))
(br 80
(br 94
(br 77
(k 7 11 0x92a5c82a4a7f105a4890a668b2a67f92a3c4fd063dd3f05d9fc849587f9f86fb78fb4b6a73392a7413a7b4b824299a3d02650ae15d1e6d1ee2a727b5933479bd1641427e4254e672511e9fbd4ff371357da6e26245505a49352e4fd234dc9bc864b1b)
(br 69
(k 6 9 0x7a9f73d4c454e6224e8f7aa0c3fd1b8a91b5a88d82d24858979592712f2b42e5a2d60a0ce9d23c8d11ea9a584fc47ccd525d04d54ad5f72527a1fe0a5a8a91ee329fe4a1fcb591f2742deb37)
(k 7 10 0x47a363fa7c26a6a2369b9349d8585fc4c4dc9b2b3fa5c4d52713b0b4ba0c4b89d4de4e1832b495032066746889c5499c9552194f527c9b9ec1964a8a9610cb254e925415fe26725266f59bcacfe93092a4f373f84c52b494fe9d46cceb3)))
(br 89
(br 100
(k 7 13 0x494f51ea92d44a5cf4556a29e9ee2575110b3d458610cb5126b3d51cdc9fa6a4d8f64de16115495029a9fc4f66a7a9b6d245440bd485cd6ae19642127329ecae9529aa348aa0a9a9ea92a05472927a214719889aa8e6e899271272bd94b2c864b1b12b3f821c7f51c9552ff)
(br 64
(br 130
(k 6 11 0x17ea326e7f8a4c4cf6459fc46d2ba99735265e17ea346892c6cc622c2fe267b14f51d37a5cacff3504a656a39f97b7b9258da6c989119ba269284ec95eb2710325693bd56a227274dcff0b)
(k 7 11 0x89c54f510b5a92b8a848cfe54a170392841d0493a174b48deb291ea9189b42c9fc966f112262253d1129ed4c92ca6962565b08519c7195c0ca30cf1b5f8ff24b1b9185b16a7b1125aa2c5a90a1ee22abbdc2b87f36a8e6f35))
(k 7 10 0x7fdecb528ca8a526d095c96361ed3a7fcd49889fbfc9d92a6f2112b7fa3627f259b8a4cac85cdca5a4693a17258e92344d373fc2764a1fe6e275379593790c9c37c2e0a6911b26b295194926e94a2c2da52af46c8da53033789fcdc1c66a9d498a32a40e25b40e568dcd5fe8d)))
(br 84
(k 7 12 0x64cacfb0815ad244756a62cdc3ed5e29e1c65733485921a494a056b251138a9fe26f3545525648959f69b92b3ec52e5645cde3a6962a4c478c59b8af2931515f2540838cd51504b9163fcfcb2cae6690c95929b10e4ad3749424c6296b4995843b166e92c74d244d37236bf4688890394c949491aa0c544ad138a92992ad5020ad40cd489c543490e4087f46c9592a3)
(br 129
(k 7 12 0x2475b11d4a4d24a5932b3fa4c2467f40a8c4992b09ac55054690562a2d46c111e46c8f8890218b4b45883ca485a050626a629fe949ec1b6528da64939593fa0546b524e22c7b20e4a204a59ec4ae4a8b21683948389461fcf6814e8b516a8b0c5a5a46a38dabc16c4e9575de521ef293688d409fe564748da648d08dcd68227e5726b2b46a0546bf)
(k 7 13 0x59482a244da165d27a26aca2e91224b0513f4dbee364acf594abc829323ed021033d41e6a27a814dd299392985ad422e6e4de523145253762a2c57a6e0a4a646314af1fc9b26e8b88888a0b374a5260ab96d370512ebf0fe3dad5022fc2225542d16252813fad488a468d89b40abe4215e9b22c45a3c3f97e26c8591648d363dca55e8117e18d6a579362d53745c6e6a9f)))))
(br 100
(br 86
(k 7 10 0x13509fbed264dabc4d95e0fd94cdd46f50995792e25cf7498714d9dc4e88151892a1a6912556d02389ed270311b0e32b439254441d43acd51538a4aaf4d9254dc0e27586d0492cbd26a910220471439374343a89bc44e23d502a32528d90d38a4aaf4d8f721a9b9fc4bc7b4092386abd26b3)
(br 122
(k 6 9 0x2de5299049d068194a8c0e29b57851cad6e2056b0d0fa116b74c88357892850523ada061aaf4daf44d88d14b24e835aa0546b3)
(k 7 11 0x5497a1265ac0d022f426e66a92d622236af116329263fc9fcde22a905fa354617ea32d53246cff54c0ce3251254d83d8389d430a53254dabc1565215c26916ca0e365206573aadd32102af3042f49aa0440c955e9b1254d88124a8b3eadd3a2bd030e2970e2995a88a8bd928ea9b0752d682609f41a449cfd379089b22d821364595e622cafd306826504bcae9b57941819c5530d)))
(br 96
(br 95
(k 6 9 0x2645b8a39aa04568992821c66a8118a8d51c0c4ad1b828f6349024d47abf4265124ad1b46b15469f15a8698a44536a9)
(k 7 11 0x2a4579264daf47d0932bd3ec51525e88aa6aa9568bd22a32aa49b868bd7a84dd135ea249a8899d552ad3d4549355ec365a9726e4f841a8e062744fcdd7a262a313524d1a9f6282765a49cad0356851a0cad89f204bd41a7442d3e274895ecddeb051120fd9b906895b8f52bc22caf62c761a1128b11226dea08141a6e1aaf5e88ed5486c5449b1552fb))
(br 84
(br 90
(k 6 11 0x44c849483fc8f8ea6a7195899282718692112352e528192c0c26e0cb51a5c94fa44af4859374f895a8c8b349373888ea5a89937a488192a8d5a11f2b1f6a48e29ba2d8b11)
(k 7 10 0xb31f451c9456925434814d892ccc44c865a26f0d25b255ea5c1f48945935236fd1163f52f0d0b73e937255e84c90249ab48d93b250713a91d504cb0d579110889c516af0434e3338e84fe6e6588a4d8afb11a032cce4a62c444de1a11e6592af53611531692264e22648d92c0c2055a4b64a62c4546bf))
(br 90
(k 6 10 0x89444711ea20c9a9ed0b81a04216837a9115698a9f0831c61a44529141939415ba3dea25a8195f2112990bd4282f5418f54b66e3d4e30d44881c458a8b08f27a837a8f511b2b91e44ce72120512bd)
(k 7 10 0x9f1eabd0929f4893d57a970449ea24d2d079abc6e1a8b5b8282fd4b8f53cc355e10a92abc2249b57bd57afb0409fd265b8a09fc92adc838193e11b98a244dc3428a623f47f86cd5253d57a504f50e240c0c7a87aa226b62a7d46bf)))))))
(br 98
(br 76
(br 96
(k 7 10 0x2a49b1038288b509a69f10d40d060fe9f22d0346adc24c3fadd2a34d3e1fa831067f54afc3d61a3d5038289f0ff27e6f03468f51fc444f58da7cff699032067a9633d4ef1b1f695a6eff0933d6821dc4d96c341066b4fa757e2e48d9fe1ee6e1fd3795a549b97e7fc0d42a3)
(br 131
(k 7 11 0x17e69c0ccb1565f96a56c5f9470332e3a711ea658f55f9a631c8198e8d18ebf34e6b312062ac3fb2d8e0f67fcb4d3257234a8c72064f98f5d0de4acc7919fe958e85f8ff5187fa8d56951724cd568b0f5398fe9f0ab22ce2c79aa847f838a3cff5a8a35f88b1524fa8d5627d1717294c0e464ac2fc7f95ccc54cfdf60fe47a2c0e28f5aaa5a6038ad5166593355cb40de8b56bed8f11)
(br 152
(k 7 14 0x51c14d32fc1ee3f947415fc3428e0a698fd0f524e1a5f55a2c5196e4d449a5694a22fd0772fa8d56156f719cd31fc4d5118da1a94a8d7e952b6445ee4a4458e6436836b2dc40ce7230e71199929415117e8a134c28adcfe0be8d34c3b9ea88aac8da563d8f5444d6bf51a7c4f9463faa408b9aab5426149325aad8286f0de4449f1bd967b1119f93e2233f3b9965f5583ba8c931263baac499ed7ec7)
(br 145
(br 99
(k 6 9 0x1463dd33559c441a563dc0c0e27b5f86f21a9a9c556930b515b05a881ed56ada0b2c2fc7ba492b96a3a32c38cac7b95aa39ee4b110791fd7e6587f196ff9286f2fc7f7d8711e47f1ce56a1)
(k 7 10 0x2fc279a639ccc2adee4ada639ad4949fe86886afc9b5a8cb5b9fc4352b26e8505f5597e93a087f2fe224ac4fcf63fafd42a30ab1a639a6cde21c835f8bf5184189d35afc9b32cfea904ecac82cde066592b1470d0a386a14cb10d99bd68226e6989b9ad463fcac1ed299f8a8c0e6f252b699bd6222b67ba66730ff569fd429f))
(br 68
(k 6 9 0x2fd0d0bf5a8712fd46950a134cfe26ebf51a7c42c7b5f85fa8df6c713e27d0631df632cc71fe5b98e659c56a11b51a7d0d0e3030ee49b1d7e09f9b9fe4758f491164f8fb63cd5433f)
(k 7 11 0x3f89351a5449b1c4349f31d5631d7e0ee63aacbf9a863aadfe610cb146775597e197353fc93639c4479565f92a28e06156f71fd3e2552614751a549f7fa84196b52ad163ec4ad464dad43888b28cf79baac28e36bf4a8a1106236519bad422c57d3551d6cf79baac51afd3e2d438a6eab02ccdc7195afc2fe8e3fbed8f11))))))
(br 91
(br 104
(k 7 10 0x2d45596a2548924683ad4d31d0a35f851a555620e24a8ea8e46695ac4427e465691d42c8ea8c51a7d130511b3991646c8f1824de7e2533746d33919cd3611d4467ea3afc5f92b9fca448c99b04899593f52c2266f2b9494f246bf1ea88cfe367351905444444db3108ba56bf4fd47230bf51c1d568d)
(k 7 11 0x88aac24ca0a22ab579164f84f96e068d1461f41cca28d2253f0509d8682253e695f92b09ba7cda51c0c81a760a11b256ff518b957a54519232fc5fc4d079a89544c2d8fe3991135cdcb995a7c959372546d4d8398da9b2669ba8d7e4dcb9085a0e525ca6f3182c0d1ac1))
(br 85
(br 104
(br 136
(k 7 12 0x12a7312ac72de3ed2da3a2c3495a5092a13ca38fd1aa303491b25829b420a69a84ba414ea144479b43988f368a331cf66146cc41575fa9e44d259fa8cd312a4cd1ac7b2855d4669d6c7aa4b334fa3b2313f518a9b4d1e25b470be4fccd160a331ecb2d474754a86b1a75b1a651d1c9aa4a28e7196ccd1b07)
(k 7 11 0x1251c49f9ec49ab61272599c8c1464a968717ac1c9189ccd4288f636c95429684ad47237a854bd4eb290a12e9fe2b6a114663a4c9f92696cce4615a389a431e4aada860f1d1ea14647cb436a4d5a3d4934c4988937f9b4a38f5919fe7b4692731c20c8d63c8c468d222ca33d8639147f9273736cfd4305))
(br 84
(k 6 10 0x41c7ecc44ad3f388710e232c71a79fefb8a856d467183c744967e24b3f10e504fa21c8b23ce25d27e518a8fb26f3126f3f0f54fc8cda3ec96a7c9fc760f11)
(br 92
(k 6 8 0x888af24c83a7a8ac451a8b1310daa14685788b2be568d88a542355e6586d415421749aa0a750be36a36229f)
(br 99
(k 7 10 0x95c8c4ac1ca49079a89336895a6afb0db3f48d0734c444390649893919134ae2a27e89a57152269ba7e4193f499b4d3050e619c388ee4c4e63ed130ef0733cd4a220f531fe4f6233f07391d743b9115fd249e8735f9ea4ce0f352f86917e4b24cff27e25a467f9270512b82a462fd272915e4fa7e7fc44da8d)
(k 7 11 0x1152ae51a67071ee579472315e45c45050a21463aa0a520daaf22c3da8e228d11105d3b8df333f55e24d11235464cc839a451a6657a3517170459a63a0d27b2467f9b60a22d492541cc8b9ba0a6d889110a4cce228b222af8b81ed5e459a4458b607b95a0ef742cc35724683ccc3de469b931698af3dd5782937889b66a9f)))))
(br 130
(br 104
(k 5 8 0xf73da845083d9a4a191ad4988a11469f9a4f6ad09351a241d55a4a449a3546c1)
(k 7 10 0x26a7f13f45893349b41b6564d63612644d5e06bf2469a9238dabc4d4f64950313645cfc1fe232b36ad444c3f8e72b8a898a2a8b15acb36b1c4ae2226a514e8514688d50912b905ca344de526d988891163f89bca4daa10ffae8da24e260b6935ca36562fc51a367fa241ccba4a51b3fcdaa12564acbf89844ab6a39ba343f95b51a7439895d5cb651ae66ac1))
(br 70
(k 7 9 0x2524c622d348c4d98e26d1b39afc1cc4996e46b905139888c6c7aa226b518852366906b919456ad11a634d268a95d146d19687f28c96cae825054912a28da32d17e698ab9471b9bcf62217303524d10d646cff4a86b9b9732b8e89b9338d9cc91a36af116226562fe364b4931fe9bafcd6a30e61ccaf91ae66ac1)
(br 136
(k 7 10 0x12ac12a4b90d20653aab58214498a6ec10ca6d54b4c56d1b9b95b8387b46e461d4a4a0e691449b9b5524dd235cad498abea08874747ba669fc94f5918459bc9891d4d4fd609cc85ab67b9ec7a93f929314fc8dd6e6a6d9b8d348c2571d9198337196609541fd264dc87658ff1cc7ea3cf6ad0d395a26116c11ee6e91c6cd2a1)
(k 6 11 0x344c11a22b582d31a2608c16985f96ad11418692d32e6e10d42ab5a6c11379fa2a608cb46e463fc89236524cb56c549bc8c0feffa49961164989a739bb06561fcc722ccb83a84d31d)))))))
(br 123
(br 100
(br 134
(k 7 11 0x1293041c55fb28af97cc42bce24b8715998341099a0857a645795381ab6621524aacc2d94f4ad26ab126ad1314c96a56abce20ad499032f52ab32bd83350af40838a5c408e2b3a089360bf4568712544aaf40db2b97a4d56d3)
(br 152
(k 7 10 0x26a9394afc9791e5faac456562bcab1fe6aa910b4e8ad11ab926e569730b49841ca441a74b957c0c9a8952e4ab2d8bf0a9569d45f95a4aa6e2fd569336832cdc3051a1ecda3295326f0b5692b42d2b293facc54d35898951c5562b454aac48d5a7bad83da547123456cd449956a9959151432f1561b428aaa952e526bf13224d721327b2be8b56abe16c7)
(br 92
(k 5 8 0x1fabd31c55c1c9c85790ab34a5fa20442a8459d067a1c456d462b2b)
(k 7 11 0x4ada6ab03faf48540a2260acc3d8c75582cd7f350ab9fa6ac7898b2a82fd13a94c147e8b342983350bf3066a950a925652255561a50b2358f159587f10255cd489af4c711359a6a55cfd1fd0a31e2a1828d34c1ed7e7f4acae7aa10d631cf6558fd4b4a90ab59cd455916c789894aa6252b328f1585d54609023f442a2a4de6a7f5089aa858e4acf656ad))))
(br 94
(br 104
(k 7 12 0x1ec8b4ac204fe4484ae6e7b5093abf24a535238988d3f4d625c2366b2311a7e8ff05958c18584bad5054590b21a4466efd0892866e7f3d89b9ec48e6f2b2570d69a7c0be5f9ec8b125409fe6e7f8829fcb521a7fa153e4d48d0c646ad43fe567f20a25e5b22e6efd4b88d25a7f4eacc12e91a764a14224d02204c24cd3b259b89288997ad61a9b)
(br 80
(br 146
(k 7 13 0x13d25a31e0a2a3114d51d9bcfc1b6d27eacc1373316c95b1ea3232b2206d263c544993f88a8e918b34fcaca229aa46a3d44598afc75359fcf66e20ecb63859a2c4de7ecb7f9fc4fed2998b37e8d3415235c87eacc888ab9aa3b3f9b8cb24619e7eab2cdfe41455c8d8e61097998858938eda448e069fd84ff3f8ab22d8e9d)
(k 7 10 0x8195c548eaca4b51d5a8c1102b348c5fc4c63c1e6a1fe4d0c3238292d127a0a6b130ab31eb240cae2b4924e34e3a4b6224dc9f2fc3063a264c19a91d5662a9312a5a94b8aa04ff9585aa2b41444456829bcd6273d))
(k 7 11 0xb53045a840ad67a26c8d34d82951026392a2665ac4553251522fcd32d51234cc2152bf0b24488954ad4d340826d2b4a9129f60c340fb254990a4c89e863a4e0b2b4342a5565f9a661a08b3216bf23a06ba8c951b2322ad327a868c78ad04699fa3f69292c150209f98f3748d1a82c9622b9)))
(br 76
(br 134
(k 5 8 0x31d96968c7a0aac8e895a08b4a05412f6a5a57313066abf1122fd032bccb40889544e2b5)
(br 99
(k 7 10 0x125959ec224ad4dd1626aad4dd96a12164b41c64aaf3dafc48d07142ad143319a92326b07075969fa48e6b314a8cb4b438871499432392aac3d99607192871569ee464b471838579ec96a2c8e9379ab2d12b50ab2227b157239286597e55a84b907b5fab66305)
(br 129
(k 6 9 0x20a69ab450a0a69ae448d420e26587136cc52582abc1fc6d498418b94dd2731858ad20ab935892ca41b64b374dafc4b51db0838d252d4d60e2848110288c1e7a23cff2045c8e2409ae4ab5)
(k 7 11 0x284d312357ad42bd360fe69a16a1252af2e526bf142989238ea824d4fd34d0b94aac5f8b5568ab8382056a28557139e85593aaf0b59bc443fcfea1928bf988bf414852625acb42e52e216b955abc9285fcc66a3f60a4d4a4c151220460bfcfea195a7c60865ad55a2545595b3598891abc1fe2296afc1164d9573f8888165ad64aa9))))
(br 85
(br 80
(k 7 10 0x2a494a7a9885fa36461fe5fa3489a56a90bf95c2e2ac718e3382dcadfe1dc795facc0da7ec144291a57cd53e26b0723a2fe6a6d3f5522356648d0745495115494bb110db050da3888333a358e6109ac1d524d4102bf3fe6a5b598b32a48aa0a5764a8d24a9887719d662048d83cd58e9d)
(k 7 10 0x504814447e8fd9a8c7196fd948fd11ac788cc4468af32d0227f330699fad4c788c942e9614c5961674116a718e87eb2d354741d5fb412d5030d22a4ad0d2cc7ea1aaf166548b340b2e5210da09d421459a4eae4fcb3658b311a6d0a93aad430bf692818e824ce240ace0a4545ac94234a920afd9face22b9))
(br 130
(k 7 11 0x1379a8d381ab45790b5f85255b3fa056663a845f850ca481609374a4c756b447e8fd3591640e16b909b5f96a0fe650f7293fd666386b22d0b5c83fcfeb318ead08d49ae47f8d6b568c94598615f95aad8612cc30ab66e17e61928611027f26e9b1668d3f6920fd9ba8434e0634eaead6089ba4c4d66f5715a5acb45995a5ad25a21a240c2c25c892e85b60a34144a5aaf292ae8149bf5732b)
(br 136
(k 7 11 0x136b52fcc723d311a626d6aad17e698bf34d5ac113726e7fad8ad2d5164a4c713d9acde164a44c66b374da8422d0b9b8a991ae4929314f53512e235663dc966e4dcb331c3298e41d134f4d6b59683d8b54dc9646d1)
(br 70
(k 6 10 0x8905d4092b17682b9123579721270b13739a6d7e1fe5b59a843f4c72157e5a89d3fd6617e5c96a5d94b449aa7a1fe9340caf4a93522a9aa7a4aeab293fd4240c5fa472b5c85fa4669cd5a2c1)
(k 7 12 0x12d2d460b4c5c84490abf34d8234c5f9ecb31163dc1c34cba4de4615a7f3f4a97f93716725255272b50c745c826a92ca51d3facc3f9525253723509032849a95485aa450a6d7e154a90b9549ac55d296885b2572922a8b13d2ca3a44d25949ed427f5a84c66a8aa842b48ea56564dd2b868aa9359bab6064ae92c12d5a681))))))))
(br 133
(br 68
(br 94
(br 122
(k 5 8 0xfb0d393d4cc720b1b050b1e5e25d3545cb73f8c718e932dc1fb27a08c7a68c79a9753f37)
(k 7 11 0x5d57a5c4b98ebf07357b4c82c4c8abec5a8b59b826572af27da61a6b94dcc75f8b50815a8bf90a5c5aabcc7898bf2bcc77dcf41fd3640cd346d7e4fb448d87ed0431eeb4d4a91b31cd33ec5f92a63cb6ca2e51b31e2a12731d5efb13e1fab957b4c69a6e4bd378d98ebf9a87f40d211277e94351e42b90b33f93e49d5f5315393cde0b31))
(br 76
(k 7 11 0x20690c144860a18e57d6cc19aae45f8a3c85722d4b91a681afc95abc3d926c7add542e66a908b92d58e34c95a428babd030b53d926c7ad88517e57a542e5a73560cf45a96e0d394881b4e375b5784ecb4a12070560bd47a89f2fc8dabc7f3f52a2558e15e5fa54f59485798efb09f5b9724a51b2e55ed32368182a8da9363afe6a0af5cc8493a6e2c893abcbf408da90c0e0b31)
(br 91
(k 6 10 0x7f08b5c92b4d502af1ea68ad404acc572af27d1a137819965047ecddea9f262af40b4c69894a6a5acde06bf13e579378193746dea2bcabcd50315f215c881afc69a7da305)
(k 7 10 0x752348110215a813d4469022b58f359ba849698e4c53781afc3051a253554545698232caf98cd424e9bcd54156982f540b4c46c81a04975997e485351ea55e26815788144c9490331236f5609a212baba5c1466a40b2c9aabc9ac0d7305))))
(br 63
(br 99
(k 7 10 0x3448a92ea113724c4b892a7a979bb2d42bd09e97acb50839b2d5a1f651e0a24a82d7d7aa10cb4b89bcd5424b60aad126bf98a6456838bd5252fc56a2d420e2a92b4bf15a24ce2af988a92d449ce249dea88ab49bafd2e147929bc9728ebf4dd66c9)
(br 78
(k 6 11 0x2cc9705b97af509f4bab43b97a41afe629917a4155a2f6627ab04167372fd021944de4a4d44c7949a8415556a4aa18a8b70a95787b81ab45f87b57a86624f44b52a5097b3160b242fd7ad1)
(br 148
(k 7 14 0x22e69a6e813d90544495a7a7aa056a26f031034b5994d26b152cc34d373694b34d373d881cdcabd2d668156a84284b559b4434c90a6a40c155a415a24549bcd493c1542c10b36889560adc5697e609050b7a7b4c818953d62ebf98a649b882cdd424f52a40c59d3e4a45c9714b8b84ad3e4eb37a8954dc57c5c4a95259d3e62c9)
(br 155
(k 7 11 0x9ea056a24e27e073d5ea846493e2a4952b4d15b8d30bb035f89f1035f93ea15ecc44ad52284ad4f8c92a488a7c810d39e9114fa857a9720a9aa2e27d5a1429f2f45e9177ea26959e9172568bbf5ea20a284ad69a7da2c1088b444454268af4c91922f49f509a28193813488cf5025ea844c525a796ac9092a84b55eb4606b3)
(k 6 11 0x9f2dc50abc5b86f2a4a1579f6136af6491769cc4379f627aaf254f56484aa7da6c1089a7ab5a5acc32d6a5989ea857a97)))))
(br 78
(br 99
(k 7 11 0x3249f102689322b4a164aaccb15a06f49cc4fb5c8ab688af649ec25471558fb2fd7222c49902103558ba6aab50939116a12e4ad64c542b5921932d929ea26424d725d2627a973390b92857a2e532cb978ad2a4b94f8b91c57e970d19c9964e57eb3)
(br 144
(k 6 9 0x5cb244baac95905988ab2cc5ea5e4b2f1562565bae60a9f098a4a5ca7d2ebf0992f45087b5cc143db26620c998895b264aa92f49f4b966af)
(k 7 11 0x2f4d11722e4a15e9a327095958c98b8b95eabc9aa0617260a7c0c95c943152dabe5617b152cc27d7ac17a8c117ab368d5c2fe2e819a22fcaf5e9253d4fb15ebf1f6b915e2fcaf8ba6a5ea845c9039295ac98a87aa7c5497e4c4814fcac7a85fcc5722fd42bd4b88ba066f25c9f1924bafd8333)))
(br 73
(br 99
(k 7 13 0xa10c998aa4b912e262952648aa84d155864c949687164bd4d1548c91924ae0a975c8a13444c5254f4f537b25672f13182a6e4dd52097959313466f055ca7c2e60a1c47d07b32ae592af049531579c51a4a9a20fa9707d3dabd72098cac4e59315389b48a8e297508105959b5422ca6d4acc532bf)
(br 92
(k 7 11 0x689c5562ccde0f61d583054fa2c1829294f98a6f054f97f030a9344de1024a97a6897e5e182855fb4c5f93317a40c153e1053ba56bd2ccbf1335f95782a7e6a26a4ae0a92cbcbf20a9f90a5c324d39e95a5fa2e262bf8189514753e4efd2beaa94f2b4409c62a4b8bf60ccc8a9660b7157d9a6205153060b57959292aa9ed044957a65032a066208e8559b241c6562af2b60966a69470cb4b98c1642af)
(br 85
(k 6 10 0x8b13164c5cd122e689674f1162f4da0c92f9b5a612ac92f4a98a8bd4b91325d672f2fc4c87d5e8f554894cc52aaf)
(k 7 10 0x17c30552599bc989666092e20450af4d169afc34d05254f5608599830317a4d51198982d324e88a6a204bd103359ea5d421828b0bd446621424a9cd82d368a7c6984b9a6ad2424bace5e166a10ad6992ea914224f055692ac14f8c114260b4c4dd4259a5d7e1024c952f51a6226c182844e2e7353d92ad29e69a555f29))))
(br 79
(k 7 11 0x18295096a5d05988d325d524844d52f0527ad360ab42049bc44c755a0a6989bb4d52237050bd2a4952b66ed360bd48a982958af40cc79891140e6e205034456a26aaf18253e630382ae42227b6396a8284f4957ab05a6d1)
(br 87
(k 7 11 0xc109b25cfb1154592f1364ab43ed0531cab4c929117ad9071b2acc764863bec4caad2b3108896e4459638aad5218283234388f659a6cad92995a5d922528d89555cc4c14cbd4257154c55664888af488a6260cd460aa51a2dcad304d315a95bed2a19282cc532b9)
(k 7 11 0x992a4b72cc9b088a2c4c868bd4bd4a996c798aac2f52a3255a31dea970f55485cb05324c4d14d845b256626636cc4b3166d155d3c63863ab52e26c196f554a5d7a0c756a5c9892e9b0952b4b93d5164b98eb3648c9192ad1666597ab912e638c765cc41c5520e3152cd3164bd45eb45572f)))))))
(br 138
(br 100
(br 63
(br 134
(k 6 9 0x7b0b728c5da38e257cfb4acf7310f627428e6628cf695b2b041958234d5a30506102c14a8832b67a95f17106204a957c8c1f64325eaa2a497152c1adccce341)
(k 7 13 0x81982ad2067d8c14e495958bd4ad0392a8411a4aa8656444c10f6ad08ba56c150a2281a566248c88cad03928a91414ac5c5492a235414088d27e7b50c0c548f624ab32851a34d2b2b7aca445e7a2ccbd07b56c0e4aff08d2d438aa5ea444712a4408e2b34a88b07aa3d02388814a9ed5a04538d948d2cc57bec2cce256a2d42c7))
(br 73
(br 99
(k 6 10 0x106af2cd1a23d52f511a445529512a40857a051ab90c64fc1a51f2b54847cad1aa12823d8ab2cd2a2e49faac4be56bf5092b284b917eb32569286d7aabd1a24a53e1a7aaac97cad5271)
(br 134
(k 6 9 0x12f1c4a39473889b34cf61375752c5a69ea5b4e5f310b734d722265c984815685996e51a5451aa44b9469995ead38d04568a34a84bd46952b4e2c1)
(k 7 10 0x12515240ab4a112a5684be2ef52667aa5436ab4e211397a7e8b152a3036a3d2f95a2ed350aac11aa1958a90a32fd82950da25e7340ab6624fc51c0e4a1426d1468115a51aa481a4e4ada651a55eb2912e4c6062cc6995757cad032d91715f031a62fcaf5baf6664ac8b206811112894240a5546b9)))
(k 7 12 0x1425caf45e952af40c4d89ea633507b4a95b2b16f031824d89b22d6f0da390d172bd40cd75715a5c90da085115b412366223455aa456a4a9b5085f90d40cde9b2dd833315e284b92562e20434b04af0814aade1a204579ec8d0814aade06a308b11643906ab50843a84869428354883a0c7b1f695a06459463dc9450ae51ac7)))
(br 94
(br 80
(br 63
(k 6 11 0x13349c51d5f99a4e2046969cad031973f1827aa4a4750548c3d99647c0c40881154514993391cfec29d09a9f91e2bf2b45c24a88d7e573f102414d28f4589f505051274fa4b2365b1c65a4aff)
(k 7 12 0x49c65c0c65ccc4c596d31ea2cc8f2fc9fa486f27d0623c9f2fe271b11665899b4df6ff0fb4588f27c974c4a965b1c23e4e26c9718226cf747ab8ab17e4792537a6e6623c55aa44591e8d63a745592e0baab2e45ca5e4e1368f3fc4f97eb98189b136731f68b15297998154f28f3fc81a567a88f559fe6d0be5c8b09b42da5679479ff336990544cb59259fa26ab08f469532b06d9388954b2d8e93))
(br 96
(k 6 11 0xfb41426ca92de5a7dc34ff21a9312e4f4953d50d2da744342a61b2d4b87fadcaf7d82826f869fea911b44a7da7331ea34dfe4d49ac8c4fb4e1a7f)
(k 7 13 0x46cab2d4c789996350f2a096a4d1f42fcfe6396b2509aa7d2f988176269ca26830d1f69187d94492a366220d4d16b2540a22f51059894d4084fccc0d5524f96d4d12eb3a0888a5c234a23090211195abc95c9c9389f2fe56b7ab96c398446563196d5e12b2dabda62a4d3658ab2fc2f9520b72b57b4c57bed6f3308d5fa0ac7499252fc31e0b3112e7d90d17e7dccc3a8c2c75491a2fcfb5bd053ab9)))
(br 91
(br 92
(k 6 9 0x222fb12b8eb4c7d895a8c8eaac4ce1a8eb4c8692b8ebed26811660812dcad3e2748920627e568151c142ce065793a20609557d5e565b22240e629588b7dccd268d)
(k 7 10 0x1a49f26286d042d53e0b5568fb44d2682811f62d4fb56c744488da53314a8814c5ea8d0ad698953d55623cff7d85a97f2b32cfb3fc44869ea12650606bf0815193ed310340c149e95740d02548a33fe928d4481fca3a0afc40b4c2be367fa352ac1))
(br 85
(k 7 11 0x1024a88d8ba6a8696c86a6a4d51b3324e46a8c378e24d51ac7038d1d5e0e2af23acb99931196612047111d5050246a858ea908d49d4669a2e1a48d598a49bc0d33f88a0a7124a7aa569a9fe1dc369cd7e8d6388112f47502710818ba1ad30d394a224ae2e25d668d5c898a1a4ad722e55f5711e254b912b45d3f889c55f330ca3aa8c4a8e2509111c48e91aa196838cc50da0b1d5293)
(br 96
(k 7 11 0x4155e5b22c9d0a9234b66b26a81a262745091a5fa0ab995a1a9313a3995e458cb4ad0d4d52e9188d5f840cac7ac35a733152968a95f935828a4d553d0ff49a551a4b4f521a9369a8c468ad828d31a6ad2569aa86527fa1a7f)
(k 7 14 0x1314747aa3434cbf448b556856b4c28cadb0c8dea8116a49a6216b2532d5a48deb1105f926a940895c8e2224d11468988c7352228d82ae4204daab96a6388b2a4d32bc56dbc459966d2d465b1cae0a92d96b0325c5aabc95a6ad331eb61358da56d322c9b32e661254d92e45c94cada6bf2cc46ae448ccb54b1d2622681102b312540ad4ff31c63a0acb2563fcf63fd961352526b1340ab4fea1))))))
(br 78
(br 153
(br 100
(k 7 12 0xb2a6b0d0af5497a63a072513628454a6b0d419355c8512cb3120681156a14a895142c7136bd0b726e432d0b75185e97e57235370392c1c5697226c2b4e691cb52a254a12e52b9a825ea9aa49b39c8454936a10a92bc952e642256a917a9b50d964a1a4578954957a9b4d61a971355095a4d61a25ab297a7f10d8197a6f1264dafc24cfea305f9fe5b3b8d60b28b37add2ac1)
(br 94
(br 122
(k 6 9 0x13f23d374109b509a2ab0ba1ad32bf1821422e93325a38c1a09252666afb12532d524d8d226e822aca91fd3e284d12651b23)
(k 7 10 0x4b4a11f6c1136d1095989a22fc60cb4499fe3056efb9e8a91a260a6c254a260ade1b650fb448fb3054208d4ba0efb5c8c112d4b97e55c1c46beda21134134496b061b350d14696e142285365bcb45ba9a9abee0e0caa916e46ae4638fea1346460caa92e4658408d2cb3f936a13452f25))
(br 76
(k 7 11 0x2de433d1523ecbf5bc342ac569fc71156b7909522bcbf2a45f956b786d545f8972fcab32d5a2fcfb5c88320e38aac1848191a0ebf0e2970a35fb061b3517e27ca9196c7197039185597e46cd60e2fd2d156af0fe2b552cb4bc94506422ae4e2bcab2fcc19a91a1565fc1c144cb90a5627e6a9730552f5)
(k 7 10 0x30432d2d609fc9aa4a7a91d658c196aa4bf09a9c49b4083d50335475a2143250978e9c427e0e2055e1ea811ea92cd492c752ecb54aac10d45b063a5589a8256aac126e06815fadc40955494f5548a114325152f50d6919f6b99a896b04b904bc9526429eabf0ba3892520f3526af55faada28d))))
(br 91
(k 6 10 0x1733525525132f515a7a92154aac146997aafc32d2b988cb28e06196f5909215cc144092a918255370383b244a840cae9564849c0ca312651b257e2e60ac1)
(br 63
(k 6 9 0x11b2334420e93a5e5ac14143d465ab52e196af0de31d2ead829030ad49cad7e9912a60860c3481c95524ac60cb4838f703568c740d171832b1363dc1c81c95422565f41c95c944955a639ed5ec9)
(br 77
(k 5 7 0x549a3570ad7a8ea82c84a30b6519262a54212a86b042828151afe06284ad1399ac3481c955ec9)
(br 84
(k 7 10 0x43486d5448d2d83cd456bd48395eab21ac921a9a80cacb4ba7c81afc958ab83abeaa17e25e4fb2d2e997ac8410391c94f58d96612f2b4992f0d69f285963444b5a20d54335196951235092365c9465bd556c7)
(k 7 10 0x304a12fc285215c93160c1431e0a5fa6463890acc5052340a0ac7509a2ab172568ad6393126283a8556c924e2cd5e2cca109f9aae459bd455b46ae0c145966a13d460881c953510683966f55fb45462e44ae6a3d55d0ff2fcd556a1092a852d26ef555b458e8d))))))
(br 122
(br 84
(k 5 7 0x4baac4bcb49f8972cd1a4ae5ec91461967f9f88d578cb4fc8c2369e4855e4dccb4f90d4865ed3)
(k 7 12 0x28d1a5f9a6b72acad1025b88b31c45eb681579563f4c7598b325e6d25e1fcd33da055a1663da0431cf65596e514ab246992734d5634c7e9a6a35f8c92acd32fd6e204324bf2ac9b34d035b4944c55669a555e991364f98e45cc755845cfc4192b270fe2b53f0331d66344b31ec9707b8ba8cc71370334d7ea1))
(br 146
(br 129
(k 6 9 0x20a64acd3348c2cd1a3d84ccc746ae436a661ecfe63a853f371665b89b2364611a2e4d15bcac50a6d7e1fc50a8e0a166569fc32a8c59a343f9ed933f)
(k 7 11 0x2a4c9196b911a34d521e48d6488698e69cbc7b4ccc42364618eb98299218eab18f0565a0499a56246b9638c91325cc144c8c75c953239fc44698fd28c54ccc4fa5e91b4e562e4bf1725fa7c4ac6d9b8a391aa4192fd458feb39f891b2c32e46ff0a94b8a9919672b63a842674b4dc518ab63c8d1a28cc78285c96e8d69863a8451a6663a349fc1499a7f2313746b4e22d1))
(br 130
(br 152
(k 6 11 0x6d0fd10657d5d7255d4226eabc8d1349d5b3524e13f279a87f3f67eb312f27d024684fa048d2566d50b1c4c8bf508509029f5684fa044fcd573030f6978b9172ab4685c95b4b4ad3ed1)
(k 7 12 0x20663ab69fafc81b0463acc5098217e5593f3f40ab62cc7ea7e6e34d96ad1fa6389f1fab331c45ae815f6daba7e6a0af2dd3f5728cfd1fac7408811829fa2cc72cc4b96e9f90ae45996e1468d2dd8256c5bcdd5a34c971a65b31c5ba8d72d126a598b9638a5a7da313))
(br 154
(br 79
(k 7 11 0xc10b63d996458c795ae463895a5546d113130512569a211a555ca5a9708d5c846a8d2abf10d609314a896b055a2b475255a2d3127b69fe3d9a64dcd3206abc8e5649d0331c93a0663c8c36afc5fb4e62a1)
(k 7 10 0x5c9a2ab132bf132d305fcc532a121a25662c921a15aab6892b509a4146955f8ad2e50d698b92ccbf0fe69a5542166951665fa84ad1a6b9649ec6091216655cf54231c889832b5c84baac31d7f136882cd565fa84d118e31e9e5f95eb90c1649562ada62ae7e184609b57e48cd357a56628d))
(br 74
(k 7 10 0x3f5650d37eae4d11562dc46bf57e6482053ec169cf48ea9a284c959a462468d16e46afcc923a23a814fb4d83552ae578a96391719321156d193c4c18e57a355650c81add7e2cb27649032ca65c5da67ecc44c9922bd3609957aacb2b256e7e8c9305a70d)
(k 6 9 0x90cf4182d39ea5a89b45310a95597e648b969c34818812a52131e261565f9a71d95864aa4b719260b4e1a18254a24559a664ab4b90b92a556648ad2e5a70d0a923556304b969b44eb55)))))))))))))
(br 122
(br 100
(br 88
(br 129
(k 7 10 0xc708141896b1e93150a37f85ba8c7f5998e22a7b07f7fa3eb3146cf40c941fcaf4996e4fcaf07d60c7d370d1664d89b8f89b5799e514c746c4dcde2f31102a4a1a0fe9b28ccf13617506af99856937491464dcde2e20c44a8c9b5a89fa0d234dca8d244d8b333cafa1a161cea28126e91aa64b29)
(br 99
(k 7 11 0x45c22f2f2be630b16a8b897216b31eeba2cd53111fe88947938b354a171b1061419f88da4d7d4b252176925392856cb6a59fc2d88d35a8c9284538a4c48aae2e2928f11154a1a17692835a8a88a99fa8c938712347f2a67e8da3c44854cfd061fca947abdf715)
(k 7 10 0x1314a498c6c4d95614560a6cab5787dc9410ea2609c5471515e106a35b857c5c1c55efb4d8831c426d5e51c5c28c3cabe62fb3b851ade370d2168ba5226c8f2ae2226c1f6af4db044456a978d8b526c468fb328654dc944c5f65a886bed114d9c45a88d4cc88ad488bee7e838aaa41ff3f136a5c5d462832522f292ae4e52417d471712e51c9636b3)))
(br 103
(br 129
(br 148
(k 6 11 0x132a3083458ab9230b1064aa2d32b71421252a246a5a04951233f946a111f4583da0c9195e7e9192acc598399ed2651ab4498a49034114b48d032546891c954222c929ed32af0939faa340922b5)
(k 7 11 0x7316657c2c1068b8fa4b5316e85c342562a2a3250b742cea44851d464b1f07ea0d465692b154081174916a45a0546205422d48b4ac55fe0c2ad16a45a8c16e9328eb62dd06991462ce1612b9f9fc95a8c8b5ba561b41))
(k 7 11 0x14645c451520a859fa8a9494fcfd0b54d5064452a41d11a4c9e5208b9f9faa37facc54e6226ea0a049bcc6164dc92cc60a151a0a3e224942a68940ce5117e8af27e5a89b579c45996a953fe2abd0972669b5794612e715a81de8271568b50e260a2d2a23e5065eaf2824463e5065f3f11626d5a2827da6c4bdf69357860937410c19b9068b51ccdfb0d))
(br 133
(br 63
(br 99
(k 5 7 0x2d48a97e22a7154a4c8b126af22e45eb64a52a45d033f4a5c9e4ab3)
(k 7 10 0x2a42a663031524557a2be2e45531819cc81892acdfa49492c5e2a49d159c88b2bc226a69b2a6b30af8bc545997e4955e34cbfa985095b512266f0398a047ea2a2bc971fac112d81accad8ad99c56822662bdf62bf338b8b32be9f15988d34ce230d20e9585ab4c56cce1a0fdad8a5c564aaf8b834e62b722abf24e1375b297258babe0622f4b22f272829294150d4b8bc0d6729))
(br 68
(k 7 11 0x95236a0af56a9b08b116d38fadc4192e2630d4a60625c5aa54838dacc5680834137a5566c722e3f52b2631726303133989fb53408b313299a2f318d935081adc5c08137c5eb641c0e52304306da102b5102fdadd0499cc61a24d8eaf)
(br 73
(k 7 13 0x2f5690a9698ab4595e39cc493b042be4eb30979385f698454e3454a55f2b055cc529938c1103154c42b62a98ca55f171258a91f2fcaf1cc5fcde622bc7394c0c17e9799847d834117f31818a912ead6987d1024c97c54a0c98856d042ff55a0cce2a7157c348a91555952599152a44aaccde2cc8aa857e2cc7d1c55ec7)
(k 7 11 0xc71fb0d41cc10c781a367eacc4d95a2f90625c912a4e2116ad3052b1521a5998e0e2af95a2a22a83966ab15ec7938c78dc445492a2555a132af31e0e0bf99c352e23441aa4458be912229559ca42a4b72cc45cde2f92eab9388f8b72ce9e8b29e5f94f09ebf86a64559664d97f178d841adcb3106bf81897aacb3038a4556bf6389b1325f1334d9c4468fb54a0d5f31))))
(br 138
(br 73
(br 134
(k 6 8 0x9ca44c11f63da5f31081578af3ec8b5b838912bd15660a547d91622cc2ad699170815787156ccc9d91615a6fadcbdfb41)
(k 7 11 0x127282458a97dcfc929f72b13f5195e48cfb88a5e07157af45195e810c151a56831722e2f4951665195a1855e81a0c0c91859d064e1167dd952f9583f5162054657d062eab0a90fd59a2e7e1a72522e564bc5b95e8d8b82a481929173f0a12292a2bcbf46c5e07290bd256825264e22c88c96562834f81888a3457966142fd55d062ec7))
(br 63
(br 160
(k 7 11 0x45bfc22dff492f426d7a2bc7da8cada6d0256c305465bbed2a524a58afada06521f6a32cdff1712a26c45a8d02244a112349254519665f95e5ba06522dc5194228d2ab37fc0c5095a24a8115b4925566102a157b1c409033791f4ccae3d8ad2bc1348b25582a35b89b08b51a24b516a60a544d8ee4592aad698a49073b45c5e89b8b8915fccdfb0d)
(k 7 12 0x24a4456b2b0c199a6c55666958ff14329a5a2c8698efb1668688b63845b1e226915a2bce24a89129295d446392731d2b115a9031664fe07293fc409224ab1e4a2630d31df67b1221f73f7f8a16388bb1e622bc52e4ab324a059a8d2d6a45cfc5a9532b14b92c0c5991717948ff2cc5996a459f73f4ac2f967170af7db1e228d))
(br 160
(k 7 10 0x14908b9fbfc22caf0ff38a8d021fea34ac5c7f857a3e7fa8d022dca34ac0c4b95e2bce647af451838af48ba055e2bc7d916a35b86745c2048b5195f2f0c1518fb45d5f337e822d2ead102af136b51f65a916a369c34116715a850bf495598519c49522d5a1ec99bed5ec7)
(k 6 9 0x51c347e91ac70a32bd833345c3054657becb88b32f4c7a8ad45b95a998fd12a9b2362e1ec8d25446a047ea456b2911a9787b4bd1615e51a362e45d1b4341c55a57b1df731))))
(br 143
(k 7 11 0x2ad6626c9ba2e7e95c9c2f64f0508bcdcab88bf42b456b068227e34c4434b05fb0d08d9b848d5e59982811661c44d185830da0891c948d091a055e59d065303103a0881a5498af4306830d328fd1fa8d1fa86ce481cc422c9b28c8d1166989b57d155181d050222c82c9c22cd394bf4579325a9534a5379884c96aa31466b0b7b5a2c26651b061a2569a9ba0c0c2cc959489998c6cae89)
(k 6 9 0x27e468f6918b32347b93c4450420682a7acc978be57a25fb1725e25e8bd2c44ccc888b32b6833f7ec341ec1673f7ed061a48c6517e9115e5fd062f03))))))
(br 104
(br 88
(br 141
(k 7 12 0x216ab3ec4bc9f26e7dcfd364453116b29628ab31c9f859ec42d219b89b28d6a27c398ce9b14da8929524835ba8e0a13f0bb31aca9aa37da245481ce8e99a3d3623c20b495649fca58a5f518ff26ca35b828d6e54a4f291522a4414fa42912a362d6c4458b334fc8c5b8a31472951e4626c6731c48cb794a8e0ab304fe528fc15114d8a3a3f119392325292bfc23c9f91c455297)
(br 129
(k 7 10 0x14926e28d1f310b64fd1f51ca49491e919239283da8c478fe9b9ba845b8358f7290f72d5193f1479b94d96a248f91f234dad44a53620c3f91f1fcce23cf29b2524de3ea3448930e63f98f4748cff3d8ff31c8512992893419fc8fa8d6705)
(k 7 11 0x13f2ac4a646b58693f88855aa4b783951252b782a8c1c53624c4fe53235492324e0a153238385a9f6a97f83aa6ca90e24d832c8cfb54cfe229715934912948b5414fb1fe3fdf682d44fe2ac88ad47f89788bed52c70b748c91957298389b98f310ff298592311e9ba2455a640ff3727e8324897156a34cca60a0a319c795597c82956b30f24de561c4814d91f23e6723e7955a5e2327)))
(br 98
(br 85
(k 6 9 0xfd09bce6222d451a0e531b12950893c14f25489aa231b23622dfa24e556365d5197d333120a0a34c91a4f0a90f69951a7e3625b051274fc45a72311a4c88d20539264889c64f07)
(br 91
(k 7 10 0x10545c9c3048941c6c08d81846afe3729369820b582c0d1b2068da0d129b08d20e4e2fc4693185c16062fc7f849ab9fa41522838da6449d1b5a841a260a252106c18dafd3224683a0b2908917e9f9b48317e53032524149cc449fa3f292f90544c6d1aa3)
(k 7 9 0x4a6064443dc6c94a22a969afc26ea120a46e2283608fd40c81a7441c349188360846c4491ca482a235b3dc6d7ea31324151169886a2285b4c3d939123293988d222690d63da65471b5f8bf08db0622d35482471b40ca4939498dc144de7246cd254c456a9f)))
(br 133
(br 85
(k 6 7 0x5eb4cc71225492763acc2a58e698c7253072ce4e2cc2666f318d9d4938bf9998e09cb1e6b278391b28294b1d669d)
(k 7 10 0xc1819292a49d69afc2cc59ad64e8d8bf63844552c169a7c34c274bb274f90349c3f96646c93a36d34fcc5121fcbf26288a7d3217c7f2369f13eb52fc2748da253ed39caf4448fe2d5022d65222499252b509b9d4a9988b394afe064c52941482a263646c49c7cbf1257ea5a304899ba527f08910336a4e3e5faa424e83255824dd2746c8fa36fd44a7da6b7))
(br 78
(k 6 10 0x9ca828d028c35b4e0f2146c69a07415fa6441d5624eab5989f20e81a3440d1b2ad5241da6995fca4939378da062430d1570740da64e4699079caac9190d69a7e66bd)
(br 73
(k 7 11 0x10325c5e9fea1132938b32de0705182434fd9fa06bf21a5497e20a89222a922282881d05fe995b822e0686d048d1fea118244a7d7ad30972cd059383caf5a6ab04fd6e998685fcfd238882667ebf2ccb78292308d27d6e20d67059380cf2346adc5bafe0622282a8c4f9214ca1a1b499236221128d0ae9981adda729)
(k 7 10 0x50a0a69a8cb52cc43505699669f0a0a6ca31469f2360a1294da344694151c156a2364dcff45a6483a1a2360aa31169f69adc3f66e5b9660379c56b0d0714dc8d81a37054d83593745adc45a7c81a0a86a6da6bd))))))
(br 96
(br 136
(k 7 13 0x2f49fa4c4fb1490b3c679624c9529ba1a8d8c546d432319e47c4c99f21283159f90b0a386b3c1ad469f99845d3e4cb1636bf1164c867a2c999384cb1637051522a5fe067926af5eccdfa08126ca99fac47e95e0654a906af284b19fb3e4222ca12a450a644d89754ac636fb17a2f44ac4ccdcea9f8587942c4fc7c5e95215b334fcdc2a63f0d08b8fbfd26081102690ca40aa6661431b4ca7d8ad3)
(br 144
(br 88
(k 5 8 0x1265bde4939529712e4d9265b90d4154956502136af0cf4da5d7a3fc57cfe1ddfe57ccd52fb)
(k 7 11 0x34ca094169c7c26cb74486996e8945c14549a61fea12fcaa9fad317e698ff50d04284be16e89275061fcd31269b26c163e991424b90d3fda61fca934d3e26c1069ba2d122849b20d330509d4c8aca6c931fe9f9990343682d38f8a1142434ff4fa82d327e34c977f8436828957bee2abd1050898290350af682083348a1a6e8344c151622c4b9050ce49c355ebd7d851a06bf28532cf))
(br 156
(k 6 8 0x13585a362fe1a990b3938998d899051a66369f6299f052161170b82882c2c4c92334e669d8d84fa822849f99b4e2abd)
(k 7 13 0x11711f42da7410819384de164de3e8b81c1441419e49bed2aaf04aa4da69f284f210b9ba848fa4f0513e2071f21b15a08aca7e66d326e8d96e1cd532827ec351b57bed1247d1713f0b48c8a86f27e66d30af85bed52bd12746c2de930d12e1129b57af48aa36a97dac41069d9388fc9e0a09717a54a0d3b2785a2e47cd34146997e9d2161a66b0f27ec2e3f3781862a16bf3f61a47cc52c496c2e3699))))
(br 136
(br 88
(br 141
(k 7 10 0xb522e27d6a7b09909b9f91ea95aa5c5a85f2be2e27e9724eaf5e96622ec510d62ccd3e038ad52e8f12e9f2bd5323149599295a89f2f5330512e25c57c5d0212e9b5e84fe92c5638a4a3c1065f4b538d467e11f49a3a5d52fb)
(br 147
(k 7 11 0x2044bb1c4c8c73caaca48cf4fe4233c975e89fad5521ec972d58f3717a234b51e45ea3c3caae9212e57945a3af53227caf4dc2d52e8f11757aad520b554cfc5253e5789f5ac8465c5e532317a15e4baf5324865305)
(br 144
(k 7 10 0x26454ad4fb1523f847aa52e16a7db3c2a56a33cff7da5ea3331f61f647a527fa884550747bed52c709328d5249463952fb4189b28c7db1d420830fab74fa8cc70c732ca321aa56a0c741ad4992b2a1bec7da6c2ca6b26d6a5445a88332d95f6a94bcfc2532b8289922f292a6462668ba3c4c89354cfdf6af)
(k 6 9 0x5798f171465793e5e98e54ad445e6625232e671757881079a2d2450d03290975aaa67f230f21e53f0f2af5e9332bc2d48620c714b8a325dff3f5486291b3f0af46d244795e11e651068d9faa58efb))))
(br 76
(k 7 11 0x41490b4c699a44fe434117e15f2791a0a13f28aa5a7290af4b8bd699371413aaac4f97ad393a370b022e6eb52fcfb9f9a648c5193726b05459a69f1a6a99385a8815f95b4f9ec10d399a7334fc8e36c51462d516284b712e20546bf08b4faca3889ba2d6eb59f84dc8cfb578a31fe4fc9fa428b9bad42896a9bbedfa15e5ea844dcf62054623c486cb3745ad64ecf)
(br 84
(k 7 10 0x65865cfd6e8d10665a7cfb0754b9157d8fb1969bccda70b12e1179fc5432e532717a57cce46216908bd2362b2515e11f155eccda627e8d42df693123116b5348b53ee160a332e7e57a4e45c418a250cccadad6372322a21b2327f1599b4d3ec5)
(k 7 11 0xfd46cc72ac93a369caf42cdfe22e95c8e52639565ec54638b313369af445b1e722cc4fcd38aaf4f2246ab18e69afcb394a4c9c9294e5023f47ece52963846e7e7ecdc698b54193f16b279bca44d5060f6b531e6f394fb142cc3f916bd9f84e56a5ecdc59ca64e13f23cb3459a41373dd0d275aca642cf))))
(br 88
(br 144
(br 125
(k 6 10 0x27eff2929b2dca48a325c5192f3f46c1c512afaca041c44da655ebd0af12e7fac9fec70afaca462aca312e8f09fa5ce3657f89d22e2a93a8f3fc5a897accfc5853f91abe2aa9)
(br 90
(k 7 10 0x4892ec712582a0431d2e4f87fac89f5b9a41fcb71272e96e9f1066587b2accb93b1ec3290675e90a8903fa67234d8835b88f49c83857d1c39cce469b5ea647f87111e46d06ff4b93f19e2a4a60e23683081a368fa38b2a3e66711fe8b87f23e8e25d1b99a6646a9)
(k 7 12 0x51c9308f99a83238691b7fa6481a3613792c0d0745cfe4dc26e6f1744856a4e4dccc9b937179484d89f9b92791c0cff4ca849388bca457a653608f83c5c96c9415e51cb60e9954aac599122ac979285ba0cab25c5ba7c46d064baf53305)))
(br 129
(k 7 11 0x5922e4cd242de4a15ecb8ba0441857a0c3face4a23caf65aa44964631c3da066ea115a10b41c35321664fd9e812dcff16f2392c14a4a4a2d86b1ec266921664a9b918919fe7b9b82e964a128696a36990ba794182ea7d8e27caf0c52dd3e57a0ccb24ea340847d2d0711e1fccba6a2426ccb3f8a326c44b2d1e20c9b4fc8d52b5)
(k 7 12 0x10d15e3fd8f172924cc978689984918a592a5462a48d63aae2f2d12554a1a0a955942a38bc8c16ea38b897102a32bd3e32c9729a41a4aa35488113f4199692bfc62a165d63ad432d495985ac2d8e2ad238bc9c409522a5fe5247fc5e5a1328b8611f499a493f92aa64624ab310b92b1e0b1b)))
(k 7 11 0x12f2dc32e0e9f1561a6b71a6ad4fc7d15107968972acd310669afca25a883b4c4bafcb58fa642fc56b4ccb4f95617e69ab4b72acea2ae2e5a85f9570710665a5c918cb83a2e34d26512d533290fb4492e1329f9185f9f6565353fda7531164d95634c9765cbc9f8389d2244b8ac96eb544cdc16eb544a0ed38f9172848bd5523049cbce21c4a2508a192b4cfb1a634ccb978459a49f3fad62abd))))))
(br 126
(br 100
(br 103
(br 134
(br 160
(k 7 12 0x13b40d464da04479254daa42bd3212f4cc2bc6d3665057c6d36755488f58451d3d6a7103aa4a9b1367757815e9b8d9d55225d6a7d090a2d1b5b96620420642751955e2bc2bd1b4d9957a40c59916af09a4baf56a8903bb066625ca39f82a546698d89fa4e062649711538a4a9b25e89a4d5ead)
(k 7 11 0x22a814a415e593a89b994b94584c88952a0c1276545cdc97a17559988322c26e2a810ad30a664a15f3d0af409032bceaad28e9da5285a66895a91b0bd4d9268b15a448aca265eaf7dc84595162d4f68589713d329728b8f89b136bd2cc2d4a5349268b9b822ecb3f0579736545c6df711))
(br 146
(k 7 12 0x10a52cf49b094cfe764a55e44d1ba4885ca6c22bd1b0ad126659d95f3fa0a42a9276a48b94fd163fd1f51842d26361c48aa0aaf88dd26828157acc45a36578af1662bc734dc6e822bd72bd122a584c926ad908a91027f8bf8d9c449ab68303)
(k 6 10 0x14189acc506229491f44e6a4dc50527139089b46ca0c4e922d513599334a606ad0aaa655e224af5a961112af7d88fa2c44516899217dabd7a22e0653cb544d66b9)))
(br 123
(k 7 13 0x5caf42d68dd24b914215cad2e6235d45856c456ab3059ab56a2cc8a93d2fe6aa1a0c4c44d155090545572143372362d62b4914249966b9948af0af4d626a1a0cac4494a8a8b517e558b559a445995ec1948b508324c6b1a52e559662cd175f15222d5a598559273315a8b529491673d5acde222a49583b9f52e8aaac1c62a6089724c81126c144abc12657995524491118293152af3e8af5aace830d)
(br 133
(br 68
(k 7 10 0x2f49ba36b322ec726a8ad0415ec789c8410263d6e6a20663cde5247cfb18f1390ab420d1357856d1340abe2e52c6512e57a0490c6d662d4b32fc458fb409173ee42af63cf44d49ad8495a2e81578b0cd65218e9925c998938b88b24d617dabe42b91a6b08d35845995ec1948aad1c5ccccfb9089b09722d26ad0bd4d92eb52068d90360acc4b9138a9152d43b97a55d0273ad845c546560abe830d)
(br 63
(k 7 11 0xc726e63acd150a58b9275998f3d22e9098e4852920669d6e564a63e18f110932856652983299bab42b606948ad2858e31d2e1392428b50b1d4a20450d2c5450215a6124481286530312738a768195e49d42c759c94388a92b526489364b8a3c8441c449b92590ab431e227152888c0c81a2c889022af4138abd664d5332564ce2b4122b2106552ca5830d)
(br 73
(k 7 12 0x12e6395eb31525e9662fd8e18e8195eb3a09c48a9038888b9091f2c3371032594ab445941819a622cd35593d20669c96525053d49457e4a6f0dabf63a849598e49642116a14a481a2f51444568ad57c862a25c4e521afa9e8b2428ba9eaf59ae414f599bc90c7cbf8192e1665c9bcbf63890a52a0c0d8229447d2ead69888a947d2822064a4f51150626ad07d8891540ae4888b3304a795b15a09c55f0d)
(k 6 8 0x2571515b9a8c79ec44305618fca48f8972f90625caf31e27211324888b2bd362448326c9095e8b52881a441c4ee5e87157a2d6616a99c844cebe46d454ce6f1125e5f88125e7157d052f0d))))
(br 138
(br 68
(k 7 11 0x15e63ad495c5cfb5cd443ed8ea1091205723061b290579ee1a15e518aacbd070d29a47c2bcd32bb2a5eb999a2e28c24d16af292acc345195e15ea32b9273db1df7211174097a292a12b58e2367faccbd0ada48bf24c90abe7ac7898b50bd5a85993692206b541a6c1a52e22d26ad14b8ba6619c699d88b498b581a8c259167d8578d87dccc99c6e9207346d2e31d266f0ce8bad6b62fc7d9169389abe1b41)
(br 73
(k 7 9 0x45d1ac70bf63d043ec92d068a49652ad1a64588ba07259485fc4c594ae46c958ea11229093f2bc91a0892c842fa2640d055a22e99cbc116a9978af182b3a786995e6956d04e30d142488a10959569a813485964294c9445becf621b3345c2be2f5108b8b82a9236592c865e07d9c55f5112945a847dc451ab9)
(k 7 11 0x90bfd2931d3d0b72cdfe63d24a4cac16a8b63bec3da821165aa2f291a45a9ee567dab4909032068231c8b97a31cff81d04e259481d04486caa0bfc2ccbf46ca5432504955b333ee421c456c84d240c94cacf62a4459464dc0c40abc9da2e998be92ab481a2e12ead999c6830d)))
(br 143
(k 7 12 0xb31c42064452145accca24a2ce0a5794834cfca314ad355a842cc8122e6e22d564be52ad069196ca8ba065e846a7e8b40c95abd66b91565f89bc45215692e15a8b40caf5994a295822ee972eea5304d21a699a4b213065f0d166458ff0ca5aa0445ae62e4be1a09fa37492bc145ac0c69c5c2d4af0d948b91466921a435069b92f10b654d451ad573331463fcaaae516205374dc5e4289)
(k 6 8 0x4148287b569055cc44296925cc5c2055a5c8b31ed4325121444c19b94f1032524b033d8893042b67f25a08ad224b93052524260a965f0d))))))
(br 104
(br 98
(br 76
(k 7 11 0x111414fb34c49a22bf0ff5088b1ce22ab0c7518a0afca0c156e8911114222d2688d055618f130bb1b0778d90324d8e175471d07ba36853dc457e20685c75116988b1ccd32fc40d6e51cdc4597ec722222ca31ccbeab82cc4505310d349889110feb711b88a8df6237414c481a228f8a144636a3829a620cd326288a8c14711a0c3469bfd7ec1)
(k 7 11 0xa4b041a67eb5146bf2621434960b4c1a434afcfb44adc2928fa04f2548d23daac1166960846cd3375a88d9317b9ec50952c15f931142c1698fb5b8c70b540b4c95a360f6a12d5595a67e692160d3379faa55711292989824487926e25693a0881cde62895b897a568da3f49045a84509b6933f08ea3f499f8a1989e55705))
(br 123
(br 94
(k 7 11 0x88a268d9ed42bf20a4166e928895aa6c89a368888dafcd3415121359ba831346c44899b49730d4452e26b1141486b4d829f24a1134109f8dd256a11b26d24b913725e3e898287fa1b2b0ff3cc9426a89a4c6d7eb3)
(k 7 10 0x1131b17e5ac4c0b389d256a13154c6c5f96660c4d1b351135a8b3236bf11b598f6b59b84db05a71105a93156c7d25ac88facd1246cb52b44ae3e22636b3a488fcc5115cc1422298ae60a236a107b89a37410b98fc148dc457e99))
(br 133
(br 68
(k 6 9 0xbf34c599730508ec0d7e7d9a61372e51669a7e0ab7081afc8dc148d88fd6d319aa0ad35ba645a87f598b53ed6e4153e2822e6630346d7e23e41662b72368686598a7da6bd)
(k 7 11 0x5ca7c88aac4f96e5f98e27c7f173271372e57f030ab3c93217d72d31565fb1d2613ead2ac829055b95640cc75fa64a93acc42f4f24083aaad16434a92e6062ac9f2a6361529363acc2ddf640d7e0ea24d2ab71373a92a9f69847d3f5926e8da6490ae60ac1))
(br 68
(k 7 10 0x264b72f42cc3791d5bab29b5ead44c97a09951ae65617b374d8990338e7374daf636bf1825b88dafc4a91b9badc2891ab94c8b725c9f26e40a362d61a9b5eb4c2663626c992deb689851c6c5e9665ba2c4c9795ea6e6e1169f2b21a72b46c8baaa65720bda99351304d4d917371461268b4fae66240cd317a5a9a6811a6ff17a5b8b72fcb34fc6c1328b4f89727e8dafcd351ae69305)
(k 7 10 0x206b33041b67e49d66222690f2a88eb1d1728d4baac4767e1e5664b8992e582bf13e3989f9b9fe558c134855cfc9726ec14c8b325cc1090a5e7e4858365182615cc1428c82aad722dcbd1a49b95698a64da15650af4ada7695865045b2c1556b94b8954146926e9908d134ad82ae582d3)))))
(br 96
(br 125
(k 7 12 0x9091d09595c452149ae50d21aa5011a8b9cc5757c6d120afa0a261abd242484a9152448a9a255ebd988af4444c89541527215c857af41954a255271186c2c2661a8b84ca5439903492e656c52368a91b26f318891b22a22b598d854c6d13315e83c915a0af41ec296ca8b8dc461a41424d5b371054489727a8b116af4ac6c12a895e94b0d22282ae642cf)
(br 105
(br 134
(k 6 9 0x15a1bd174a91762ca45698b112522253eb72920b6194d27f037916794aa4c254cb8b87945b1652a509ba4912bd)
(br 152
(k 6 9 0x94a7c44af44f97a6f0c53c847e0a8122abd448cb2dc2168144a7e525ca2c8d94a2168fc151246c47d6e5fc2d2a255035c84fc0d8a99)
(k 7 11 0x29209f9ba658b112e422d5a22d8a22d174a8952e56e28485a92951465fb142557eb94c810349309329513252a8440a2e45ab44088145932c54fca4284d24148baf5125c8566aa952844a92682ae53222a52d2416940d253ead31445ae622314569425ca4c3160b4f1425c9694a89f62a6462a1665849ae4cbb4c5e531f)))
(br 130
(k 7 11 0x11267c0cbd12956937057af4e62070b33d028919650865a0513299884de624de5303628252814fb14889355765290a4c11b314fb3d728b11f4f95e4de065e885a53315088590b81cc5215c898c0d8a99)
(br 95
(br 76
(k 7 11 0x989d485885c0e6295206c50a08cfaac0d125089b3dcaf19ea34a841c0c88a8d8b1b08fa8d2a2372b0f73704acad3751ca58aff0aa28c934aae431462a7c42d269588828d2681a545a54681b143149549a074b9488192624d5e950fe3b9262371151b16830d)
(k 7 10 0x4353744446eb28e8a59092b1270d21a25486a9437b160737949031272b14a6788762aa4399ee43462cacc29f88ccc5250d0c551a07379493340d1b13e54b1623170ad0de951262a481a556f293a81be62950a14f9a4628955b99ea9888a48b724e529520654857c6d0337cc51b41))
(k 6 9 0x1354752912b1112a991eebd1294f9ee524991174fca526a51168b895832aa4ba8b08b34c5e2213e45c452952895a544ac9b88a7d32c5)))))
(br 92
(br 136
(br 103
(k 6 10 0xa927c0f6952a52e0738d9ed3e5993d13e9ec3516b509f5a89f45c140bd3dcfd2e1263dcfd5e2d4a90c51531557d3c9099516fb)
(k 7 12 0x5589927cbd4b966434b35acdc27d6698c145e9314c84d52f1f45a2e2568b2f495c5e2a14234e2e7b042a2c9f99a5c8bace6e27c45accf7053e568b9f94f5989998ca495857a346f23e95a7d1715828d32bc15f4f45857d3e568b846af67f157da4c3289f88f1ed3e8b26299508204a99faac958caa6a7d6a434996991512b55cfdf6264c71159584acfa4882dcad0315a7a7e0ac5))
(br 148
(br 130
(k 7 13 0x57acc6287f95f212cd3f02da7e2a59d3d268b045502c54fad45089390a644fa4227d2e22d9e2445ba2cb559c7c678a4a4c8fa1695a05354f8af31c44c0d333112631c4fd27039884fd8e934b825c8b2bd021e54248a4d6615eb310248c0d9f25)
(k 7 11 0x499429886392e9392a3498a4a4aa645990344814242cb67b40a7c50912996299eb512a22e9346886cccb510d8a98b174088591a895b93f49481cc490a2e2173181da532d31326985191659c7d6a28413e8195c2c4c8815ac35ee13331166a11314c9171330b5090b45d1b3516634d0d40e6220481cc454a5c29acd432549899262ab0b545d024cb4c1ec8b2ad024c532a16288fad59f37))
(br 144
(k 7 11 0x266bd2640f50b26a85a5532d3057c55022bd320caaf15f155ebec4bd4d8f8bf116af85ad48f8bd42df7052160af15e817dc563a0f64ba853212ebf25ed312e57853516af7d8892bc4ca5da70b081699f650c557a1a45784b9128b69cbc9f0c22bc57a2df70b27e2aeafabd3f45c560a93132057d5516990af25512112af3297ebd7d88b27cff23e8195e810af4f8a1cf516995a92513eb508b57bee0acf)
(br 130
(k 7 11 0x8197b0b13e13e895ec7c4688d2449f2857a15e9333c579424995981a7d031512b0d645c0cabaf51231d030af34d7a2be0689859ee10669c0cc762a64859ee6788131d8b2515e2bd126382aeaf95a7e44af62a4559efb)
(k 7 11 0x34c2be162bd9efb0fb1a67dc2c7dc552615efb67a34448ab6286f5f90369857c2c95a4ccf7dc745f9f66992612757becbf206d317e69942938584ba06bf67867cd4852167b99e2fd12953163a991a634cfb0d3458972bdf64cd447d97e699861602fa2d42d325634caf4fd7efb8a89921642d32d30af8e895a5e93abe16fb4493312e9908aaa5164b91527e652368957bed9ebd)))))
(br 136
(br 80
(br 98
(k 7 11 0x22cb25d252578249ed6a8112b5aa2e414bf256d3117379f92b8a9a49baa47d85253e694584fe72fb6381b4d2455033913f36ca62e45c9fa2f413ed52ab1160fe691853e2fcb24dd024a89540c5597ec798a644ac5934d374590322c45b1d324ac24c8b27c7ba4951948d39ccde2e2bc8da731713945b1df6a5)
(k 7 11 0x8a85ecdd674918e59cf4264a95f96617e9963cc42d4b39b9a62525f98f314c8b55e895a07371032ce6f291f6c75289fcdc4f8975e89f09fa4c15671f0c74ccc5ee34c2d65665c1482a94698c795a62bd18efb8a9fc7b9314f52a24e9fa2eab8a85253ebf1164caf5a62a442e6299262598bf948b39ea5427c8b2f6661164fb4c56ca62e2f485b1d32a59b87bd0423f493c8b394a2c8fa629982855c55f693))
(br 84
(k 7 13 0x11522a584bf67ab42ccbf7b91b678af1173f0c78582559f578dafe2b310579fe9f97e5a9d52e46c8dacdee0953ac6c8dad59f0d09fcc52b558bf67b145684ccf245a370d8590d10d52afc5252986ad5ee4fcf706586c6c56a1ab567832cfc958caa511b13635cfd9ebf06b9f916b562cdc25e1a9889323455a3663cc4ad8a91b2b4456361d44a8e3159fcc41d516594d285c359e25632a948db3d8afb)
(br 98
(k 7 11 0xa38dafc0e7418694163aacb51a610d9fa3646d8ea35f8c720a811f6a0a5428a5694c3446d3f55c7386cc55621a7112a2369b9853e4dc7163903495a9ec0f6c75f8458fec77d9a60f6c782a94236a340d7e2048da7c8b40d6acf)
(k 7 11 0x14a4ba267dab5314345f96a69a0b1f0fb12a9bafc2b56a5fa5e1a1f65f9a6ad0c77d89bc0cc746d7e9598c2c568bf17ec798941056ca66eb52624c66ebf86bdc9889ea54ad8684d67a952b44f52a56c366e2b451a067b87b28e369507b26c9728d3e12a4f93651c6e830d5f88da54bd16a0f73f57a662bc5796a7b0955b96a8b8dc35f6cf))))
(br 103
(k 6 9 0x2f61a8b2bc3792f1b16128f1b92d2c1a4bd8dcdc9f875294992f636bf10d458595362ca8b44af6362250d2829f8952cb3f45c6c5e94a499029f9955efb)
(k 7 12 0x86a4aa0aacbf2d4fb1665291224abd5093f2a65193f1b5a8a52f57f1f0ce4595e16e5297a7f0bd9f8bd3f99c86894cad2517b0da58bd44a2d6a2f45297a672bd7e15ea52f44357b41156638c71fcb0a4d5f1d7dc5445a3621a752255e0bd86a2c8fc6d6a2631b132af5f8434ea2550d49886af4a544abdf70b)))))))
(br 130
(br 104
(br 123
(br 92
(k 6 9 0x26431d2634c38a3eb496d2eb10ba49a4622cb5889112d4aa48cff04496cba4c582934451a4acb330430527294c6169f)
(br 148
(br 88
(k 6 8 0xf6419fc85b1c4b92b1ed0b3facc3d8833f96a0ee419ed2ed30b525cd324957246b59b8185519fc35062d41dc939fda64a9b)
(br 82
(k 7 11 0x10b4c50710b1828d81cac4ad3e46a1615ac74588d18e5fc2cf631cb51b488a16369fd6627d0b07f16d83570dab54dcdc23c1248f36a6d6a2347b34c4693e9b09b81c2d7e47c42cda930bf9f903a8a967f59c944461a9288d96c488fe9693181c2d7e0911fc930b5990b41c4d8fe0fe4893b52cda9385c358283)
(k 6 10 0x83043cfd073fc94245373720f0b2b4245360a123483609fc3f85b4d85d46a45661823784d4b9fcd3568444f73f0ba7f91f5250288acc34c49a488311a6b92c8c16d1a20cfe85c1d6a9f)))
(br 164
(k 7 10 0x12347d1b0de6992e31462a2d8ead1226395103f9ecd2c5568d32227b11b0718a6388d1233db1636695a8a2a6ca5a4a959fc95bfca89131b59a7c2468d9ed42236134718fa25360f24c9348398491a36894f9650d23fe4b510ff8fa368959af4444f60f6b56291b18a4f9ec9363895d1495bfd1b31d66204ff081a283dc95fe976988fa233711e2063e88d149793e8fc6d36b1)
(br 76
(k 7 10 0x1fcc70fe26e8924a1fe6f594faf44987b7f98e1fd2eb113e6084926e7f5f85f9fd8a10d96a6e929ec9b58845c1d371163dc958f1109b4093717c3fa7d5a2469f0e69b24d6242c0fe36a6c7b9ba857e24c42d16ad2fd8f31)
(k 7 12 0x988939d6221a64dc449a418ad222b52f64a9f0978f92747e22246ad44449cd326e22839884453e42d26c7126ff92ac40ae3d9fd0b5993634c41a4a7f31c4d85d1d4feb309b9ba4ab52f53e2cc23c8b62a944ad1f167372a32520cfe20d256983fab4c10f6b562a7cd35909f8d84dac462a3660a7e1a2849b8e29b2cc26e6e9f13649ac63e13752afc41832a948d9bacc8f8934291f54c8fb4ac66289)))))
(br 98
(br 129
(br 91
(k 6 9 0x1374944493f86885a242352251a666f3125647e6e47e3616c837fd2422c8fa6ec628c245361f5468d08351936b19b88d2c531162a511ac12d89bafe1729)
(k 7 10 0x3053106f1fcf663ab423e5f1fe6e4fd311c42bcdd7ea30b621729368fe1fc8d5198e52451ca456c4dc7e921373794a344fc9dd44fe4a53151c7498c2d7ea51373d89b99c989e5260a533c7c8f26e88937a488334e527f4d93126e8d91b8fd244784d8f7379f9378fca546b1))
(br 141
(br 164
(k 7 13 0x7f94a699fd440f27b5887b0daab2dc518893eac67e25ab191823cbf348eea331d4b4704fcbe4783da957ea309e2f91eab123295115187b5aa7cd20f6bf13f5197c8f0e69f50831d562fd3f4bd46fb3b852afc9f1564fbfcb75b1565889b28d121568b0e23ba8d4b1f)
(k 6 9 0x1171f4f83b9428fa8d32c116a51c2dc9f96d6d1f51a244795647d3e2b6306b2a34cc4413f5b13e51b062648d3f92851a953f11651b063f29))
(k 7 11 0x23ea5a49a48912251a6444c349fa5e85a3e28e0f2907b11b0711e45a94d211f38a8d32ab1625a85aa2cd34f8a9cc5114789f93e9326c528abb053e09a49d656e8b23ea39b852a8cb52627908faa25f51a65561e42ad0b98a658e15685cc488a168311f546620ae4f96e8b28d8337126518b72a64c6969f4583ea8c8b55c4e5327)))
(br 133
(br 129
(k 7 10 0x1295996e6f07b225624a54a63834c8394a956e242a7c353726f29599fc52932264a5458949315cb4d264dc94a9438a6e890de389292266ec14d8949225acdc4a54a6f59c7c2521232949c94b98f87f03fca54a8325244a6c949723f92d63a4e6ebf)
(br 141
(k 5 7 0x9d9622fc9b27d130d182599621364f933410e25cc85131f)
(br 147
(k 7 11 0x6f3fa6c3f9a69f13e56566112b309f2deaec10b7265233145cdc4c50712641b053e2b46720f2d126c15984fb042e95ab323e49add1669ca44ca521e4994a5264c5a6ab059a4d5641c48526c14f845a64608be9320eab69ae44f894ab54a5587f2acb15983facd26c7)
(k 6 9 0x264ab089ada0e1dc898fca4276a527d1224d071271f94856ca4995585fa642651260a4d7227cb111641e52a52e4284b945956992522fd325ca4d8f21))))
(br 88
(br 148
(br 105
(k 7 9 0x2e5072771f24a294972263f1b1064c92624a7f0a5226922964b1f4dc0c132898f85bcfc9f9ecab83cb424e7656c36a4e5e56c939f815a4cdb5273f9589fa8c1dcf695a5cab8389b14a36a4c4ca263f21)
(k 7 13 0x1072b4419569950c8f8a39fa6cb712547d464948303da8cb39b93792907513f9371461fd424956a41cfc2a8cf1f4d851cdcb9147251124fd36b51373fa7e16dfe835bc0c8f91f9292512f1f4d89fa8c4dad4835bc6c166ab48e260fe83146ab8383fd0c9304467ea35599e6327))
(br 143
(k 7 10 0x2ac9b039444a54d96ea3079408a393e1f5469955890aac55a8d732705ccad462345ccad660e28926440a1a794dc0c0899badd460cf374d9565249b49d2f1b1368185f20731147212b6b48a326c93909c5124c455c844da367f8971b556712361fe43254c8972229b204ff0714b81dcda9390aac528a3448674b52f1ba4881a42930852f91b48512a31568d87f9268990a5d72d3)
(k 7 14 0x44525524a4aac2e531524d31721ecb33c937969a711958a4a628f91c0c1073112688c4ed21571109335957315cc9c2572d44a221470311e5192f115c851adcd31365b9a67d25e2d4c747cb6931b10a388ffb48c726c2dd46638c7a88a331e7e8da0c93a869724eab4c87f9573f40cc746e921cca32aca1a5d7246cab126b903a8e2ab2e52f2f1fc2769392bfda721)))
(br 143
(br 68
(br 141
(k 6 9 0x5991a69a5c9b8e213471a4a6c4d8d3304bf51a642cca326cd3a4a944d8d305da4afd4628d1ab70b706f5bae516234b75189b16c2d96e5ed25a69f)
(k 7 11 0xb70d2524d5242de92869c44d8b94584b8575f972992944dcb95fadd461fe993045e96e5f16e2de1a2ddfe710458d6a34cae5a7210a0a06260b6b30b7408bd2dcca8b0c140a6e6e12ed31a62da8c4c8d31bd6e0deb74fa2d732708d519a614ab311a5ca4c5ba8e56294a31a637a6e5cadd160e68d17a2fc9baf45f8deb7268b73895d3703))
(k 7 11 0x2aea23a8abb2a645296e4dd1360967292e415d32304d2305724dc9713228e52bf13234aac5bae67e2942ad5a690ad949fe55a64132694b83ba647560ae5a72109f1a4999b8792655630490acc55c4e52156d32520d24fc8aabb293e970971cacc4f9464b9a6c15cc9c8e91a2fcd2304919a6b7146bf4c85194abf2cc69a3a46ade520ad69c8cc12cd7303))
(k 7 11 0x14ac12e61b2f48d2b44c3f9365b85ccfc2e676ff0836095a5ccbda62dc2657e5b5825688ecfc3acbd72d395c84558b32dc9f9b9063048b34d721829f89c9c609721fe9fa6e7f599512349b34d7e27ebf15a2fd33651fe2fcd32ce7f1d18251a356f03))))))
(br 100
(br 146
(br 88
(k 7 9 0x19e7d4dabc85c6c4c6f6519222bcb715f0b13f8fb4e427703fa6c26e52af3d90d5283da0cb715aa367c0c0ff21938792449ba527f81a362361fc9b81a443fc84fab32064c495c864e103afacc1f6be934bc49abe16c7)
(br 103
(k 7 9 0x44422c9d4d8b9b496abd0a8a8c915989b2d57b1b116286a22444b8fe2bd1b5987f42c9b45a86ca1dc2dd1f5ca2c9f87f26d425caf53b210bf5189d28cae1174349cd22a33f49cf628490a7459a461703)
(k 7 12 0x246529fe17e5b936459fc2ba8e7e26caf3d85987f3dcfd27030bd939514c6060ab4b89124e6959d964208b26e63030ab26e0e26c45b4d2e34d4b214ec7c868204feb30599fe0ec709d1fd7a63cc64e8d8284918facc2fd22638c74e91f49d4f3fcc606284a54344b8912856652b1c2b4b94b863d44639356643450b1d4a9317e41d315788b40cc717a63c1c6397a22e3e97aa87722c5952a76430b)))
(br 125
(k 7 10 0x5097227f0d2e55e17a9b15e869728b8db3c24c44abcc79884be1a5097c34d279889dabe1a8304c926bd5798e4bccf45ae6430b1425692742d72292a1222b95e90b2c43fd2485ae41164eae64298ab58f15)
(br 90
(k 7 10 0x88bdccf0ae31c69063c1cfe7b8a8c71c4d37b840acd9f49028d6669c7e4234d117b88b2cd9e08b25e3f2185ae48da4226c8fb4d621c51140cb767838848acea71134dee15b0316339089ad85ca253256c86170d)
(br 76
(k 7 10 0x4342e58eaf21b0318e8690d81a5e9321a2632746d2108925645ae663032b92197c7ca4a624c55e5e9074c58e2ac889ed2f86bdc638c75c8b915a5cb1e523050318339869070af3e91b40d070d9083f95e63c9c938832e63f030ad2bcbf81d3e630b)
(br 69
(br 167
(k 7 10 0x10b4a4ad22a0aeb32acad8fd248a90b948cf8885999f118fae42e503679ee40c2b50255d249393534e06b98f8514c756d2433d0349cf64d65eb98a92724f3717ab926e33caf5cc0e173123e6787115a38972d37b93117a5cce6170d)
(k 6 12 0x6096f3720e42cf3dc599824dd9f0b09b2dd9f490834de421365bb3cf7a4c7c7b848c445bc859e48481a427bacccf8fae43063e1c5117b99e485391c4528834eb06170d))
(k 6 9 0x2e5492bc48c6c48bdc7ba3e3dd4288af4569728fc0cc7038d85222e49d1ee9110b7b8cf8dac6723de230d))))))
(br 92
(br 144
(br 133
(br 125
(k 6 8 0x12f5795abc2752e25cbf6989909940a5c9357af49799e09398a864d19e938751328933eaf5557a2c22d5ec7)
(k 7 12 0x1471a64bd164555e67d544b8cf579a609ac133d1634caf22c2dd174d0de4c91697116b3116cfaac7c4b966679823063eac8d32bd6e12f47cbf4c95e970de45accc1a3c342fcad678d311267abe5623e8b34c4c8754fabe0e2242052ecf86ad49597e838d30beaf1162855ecf308a3c6cd309925e8e5b926af5894b51c4f99f590f64b8b7598b38191f1072767d553b25))
(br 103
(k 7 10 0x2bc5ac0c5092f27f2b47d2e16aa123e9757a2c126af5e8579bcb55988941d1646c44a0e8b3ecc73512b9289724a95abd6a24b61165a5c1c3889327cd2455025a8428e311063348aed94e29311257a2a814bcad17270af274b1929f60bd37a7516b7)
(br 143
(br 105
(k 6 8 0x504ab2c460a642bd325052658a044492e12eb12764a2244993a2246b58a5d32bd09fd053212e99282b74e83053f4c9a44baaf2f04cb06562651256d05268b)
(k 7 13 0x58c0c32d325594149962af166225164fd561568b12655abd7a146991169f08ba093e9331cd4658a0a24026d9656694ba4d161128b13a4bb2d7a27f415584494149526554f8af49455a65632724a495164f8c12744591b5f84f916af37a26822bd62b7))
(k 6 8 0x1272dcd324e5b8bd69a645b93f2be4e69c94938c141c60d056e16e49a2da729057adc579fe9fa4c57b1c8892b163271a73fb0af5f715))))
(br 136
(br 123
(k 6 9 0x2c4b3162bd1498fa62928752c6868d206455074957b2721a12eb15eb4c2ae1a2d53e27c83a2d8ec5)
(br 138
(k 7 11 0xc70919ac7c2f67e2cc5794f51a7e6a28e0e24c9f10346cf69113ea3146af959f44097a2454f9a862d3e062c2bd0c5a795b490912369e2b53f358f8cf8382aeaf4988d11ac54f99e5b2ae568b00d6813dcad3e13f2b67ad446e6a0e2919f8b195857b158efb)
(k 7 11 0x15e45acc45a7c245664f98e0a39fc9469a660729057a34d30fab38186387b5e857af4b33ed1c25d7a59c7e4eb107b41cc19a851cfcaf0f683a2d8e24451a64132a32d6b68fa7ca3b1e36147252d492c8c27d3f34d3245cc44c532c181b145e93e245662569b9ec9f4596e02dcad6a9f6285acacbd0b557accb297a0eb2b154c54fa2e4e1264fa8a0f72b489f420d2227cb68b16645927256c54fad606cf)))
(br 152
(br 129
(k 7 10 0x4fccf15e4f99e650f667d3cad2fc7b99e42c4fbdd2242d276394c5693e28a50b3c8fa4a45460c2c40b169e9f2d88fadc2dc6592b3c2058292a7d2251a2c51d5e4f96e91849b1ca3508f710b4fa3e7716e518a34fa25062bda61a6931a66b0d71f3dc9ba9e8fc2d7e99)
(br 123
(k 5 7 0xa4b3d16b3122a289f2ad8a69c3491865a658a06fac97e9924e16c7)
(k 7 11 0x5923e810cb8589728caba2e3f3515e9285b9271f14228522cf45acc24d62948205969f099acabc4953e57a4e16c71f64c88b6788b20eb595695a463e1f64596c91116c70b64898e3ec9995a4e16bd12e578af5997a4d4bd63867a05490932842d956af40cac608164eac1102ad4fcd40d4579c4b616e388d522bd0ad9a90b4097a4e47149b1d162442d9227131df715)))
(br 148
(br 129
(k 7 11 0x679671f434509225195a5740cab725693aec7d0d60a2c6290b314ba56827e565d2b59eb50d39f98234e463061628cb510b40da523146c18f85fb061a99146498b131c16d6e26e9fcad8a9f9194342c1265b4ad22b75982fcad4083dcacbf50ad48f9ee20cbf9fa459f25)
(k 7 11 0x25ca30b56296e85abc5bc6c2d9225a88185bdc584c141d165a8af32c85c1cab9424888b60c7e4e4ac60c7c9f99f258dcd47ba4e103412c4c1a286796e8b21642def25489463dc5790b49d42cf5aacca0962608c1ab96a27e93489a70d22a48c2d6571562883bdc9ac56161322467d5895d49d84ad08b2749ac2d3258c1e4ec7))
(k 5 9 0x45445517131352062a7b88ad3d5d2858a3dd332b22a7bacc12662a65ef0d)))))
(br 96
(br 134
(br 76
(k 6 8 0xb123681c2c418834d89b20d7ef716e1fc44d5f0b4b89f12181adc4863e81a8d0647c8da070b3dd7e8909f2fdee4c453c9f2fe629181898c0c3b88381afd46c5)
(k 7 11 0xcf3898b3912256ca4579665b8af34c9ba3e55e170346cf74f90334c8db3cf75ea2416e858b74dd9f21448a7a744f95e8911241b3c2dc9f28caf8db167214a692246795a44c84529963166e44c0e528b05e8af4996e2bd9f214484ea9452b1457b3c25cafb79264b4933bac672fb))
(br 98
(k 6 10 0x1394a44dc9d93a2a8d865d3c839a6528b11b23e7751a644491332d379ca5206b51afcd3285332b137989379484fa3e4dd2247d3751ca413f37518b7122bf40cc53303)
(br 86
(k 5 10 0x103069a264298a7c85890890b2da68a93744e17414487fa9e9f94a2cfb)
(k 7 12 0x40c0c49d038fa2abd13a28d0247d0b275294dd6e485036787319e85d4c65a269d24e8599f375ea2c19695c7d0b939ee47d0b12b32d0b4ec9d7a908a354c36947291473781a645b99e19e971a6b712b85aa6af5ebec7b9352cc4f916369470394844a7c8daf417a898f8a524e5247d074dd9e8b0733fc949fe938fa664240d0b33cf701be827da257a9d16633c930da9981ca662a1))))
(br 88
(br 148
(br 146
(k 7 10 0xb31421fe6d2952362a16c7216698cb2a29b1970b0eed38687f2b4a15a47d599071967f1270b63bdc42cd3a5a861a73b50dfe50e3e2dd5d0da0da53598c52dc369fd5a4dd466e0f67f2dc3db14d318a69cac6296e69ab41e4a124cda1b5061f49391893294265266d69a6e7f03)
(k 7 11 0x16f0d18a42cb786ce4434f2ad16649cad20ec5638a89069b42cb786d3ca1a224d826ccbb0865d851195c0c2848f958cb2ae0ec7628d353c69c1c5ba3c20c9123e06c52165b9f440cf22ca6c81a261ab50919fea19082249b95a6d9f86d91d2436cc60626283a4e85a8493a16ad24698a0ec5638ff1dc56b1c9b2dc5bc2c41996106774da16f72463149b2256a1dc3da6c8941c0e1a99))
(br 144
(br 76
(k 6 10 0xa325caf34c98c0c2851e4b95e40d1b2bd3669af44964ec713644844c6cff5090346d0627e6d5593141c89698699ad1b2ad2f1f1564c525578976390d31d2627d6f0b)
(k 7 11 0x7d284ad047956af5089756d0c27cfa1264b93f2556b4c3f91b4d96e2dd472945194a4bbfc3ea7da618e7f26c5b9a6839370d28e6996e4dc956a7d9642bc9b2170d5a8126d32be170d7d84d966839f449d42cf09d93907639a649d3e678a3a0e6957c2e4b3910d6984b9464dc356a42c24d5e69af5f689))
(br 76
(k 6 10 0x47c0c59ba7e922c93136c0c49d033de4a40d1b13665bdd42bd11b263275092756931495ee41d392367bd258ac72468f96e31d23629233160632c369254b60e9b1364fd0655b15ef0d)
(k 7 14 0x36dad56bd40cc77bc94989664fcd39592313f2d58b2b638792f4b348c25c9b86a46b503fd3e599ec2d61a9b0b3b48d34896aab156c79fc95ee2d5310f25acac9f93f4ad9e0f73b0ad2d4f64dcfdef25818a1256c5256fb16a4ad4627da627c36a6c4690d4dea27da8c95a6e7da44b21669b2dcd33c9f6374923698823669a4ad44ae927db1d8a2b61f68e2d49767c6c4d9a68dbde1b39))))
(br 76
(br 98
(k 7 10 0x11f4c445947079ac9c91c6c98a0ef70bf4896a2ac9f9dc9f518bf2ac4b60eb57bc345f8a7a4a9ba7e4624a379a67f1234ad254dd3eb53d88b1ed4b031965186f4588b5a8a3cfc9f5592b32c5a9ee064fca4a4652d1e364c52309f9c55665c1deec7)
(k 7 10 0xa1206ad0b781a370d09fc944d96f0d90c7c17e5789b5e87b2ad8e719285a89b5fc0ca8a0e92af4988cb83b1d4234c7f1960fe9f92c0c32cfec7568559c435883458ad2fcf61bcb507ba8ab5967f0ab36a822b62fc839dc1d3e0b59bc0d1b3da6e1af7))
(br 98
(k 7 9 0x7ba374911646d6b291074596a7dce42528b9fa4e525393ec9ca520f669a4ad6372b1494a64a204246529f5ac0c9fa0e9b8cb9591b3dc46e7e91d447d88d27e5715a488b2d65210755a2cb515352bee72c7)
(k 7 13 0xb331cab26250457a2c63ad69292a7c31e92bd18e156b331e4e818c723f413ee2a14f59a2c4dd3f4fc9652930b31153f8c21eeaebd31c5ead42d53e5ec1e92506622a23fcc3030ab3fea34913f48ea2c709b2ae7e2cd03196c7a8ca64af70bda088daccbd3d91b4f9212072534a721167bcdc7b8959fcbd45bfc2f4b33194127d371ba484956b0311627f039287f0fe7b5aacc45a4a46d2b5aa7e52cf))))))))
(br 123
(br 105
(br 94
(k 5 8 0x4b9e45aa244fc44515334b83dcdc3dd6d254f81ecd6591c48952ce4282854952eb9)
(k 7 13 0x5aca4609521d56b1111f3148f8c596cd67209b8fda4b5045b14d2315532d8889b0694fa0c3d87f11e4f96c9b0da7b9ba4a0d23dcec4889fb4a670b41afc8889b23e4ab594a94444b5858792d85b098c2e22835285b4483f96b292629f95b4c66f113d8531fe3fa0c568a0a15732b222949ed2e0fe36a7294cfc94984949dc9992d2d4799f8978fc4536b1))
(br 95
(k 7 12 0x2d61654937290c526d6a26d531124a314754197299013260d44fe54ca4d24aca931442a6d3e314b51293f9362458b2d3d9394b44e6569292520e5b592664dd552d67652c4990637cde064ed334de5b292d21fcaca165b1185a944ad662ccfe24c24672b38593f1124cda44cc9536bd)
(k 6 10 0xb33f936bd136b1020d2d3d9a65225c85acc628f24b50b949ee2225c9483a8e29788a6d621072d14b81c944d8b3349594b553115282252eb326d7ab5)))
(br 129
(br 105
(k 6 10 0x494db2956a4cbd11162841a6ebf858c52d444adc106499a50b9b81a66e9fa0c9b9fe4abf94a94252989299f9b489498448249133f949fc4492952c7d36b1)
(k 7 12 0x4089b3aca485af40ff594452985a940b663aa51e565293148daa5462943ca3f2315f3c879a083194cfd36b1172549360935b859c9537418f892a9452aa49b0651d526b79488ea6c519060d2a30ae9b9ba644b49ba9696ca4d28ea958a2641fd32499373716e49b042466e5eacc4969e25b112a224c9b20c4c9feba4b467306d219663299ba9616bf))
(br 141
(br 98
(k 7 9 0x25b394749da3e26291ac427c696997ea596d642d4d2548895b95627c8f136792a428d6a27da689588c728c97cb4ab18e182691dd1f51afd334113e5284d8854f91eb12967222c8f548c717c4e68296aac6387b51afd3311)
(br 88
(k 7 10 0x8fcb42965a29452d1e228faa42951e295365bbec4b51f9288fc961648d1f0eb1154aac14b3923e47a25361129b13f9c912a35b89b25c9f2228f54ad42b642a8c9b10a99a5e5e4441dc5fa089788cce7e112a326caca22978f8a296a792624b88552ce45292ea914a5055942a253ed3)
(k 6 9 0x5e94ab52265cafc27d7a52b4c4d5a6559325289b13e5cb4d7a1573517a52b4e3e9d17a3a891275664b54a17ab32949f5a8608bd44a7da61068931cc118e2965a888b95ecc57f0b)))
(br 144
(br 105
(k 7 13 0x2dc2e55a930549727549c74172ad0eaa949c440831823dcdd7e9394888afc349272f8589315b948d27f2263ea51125c8692e44b8d64da263e27ca585af44bd294cd234fcad23e5ece6aa1129f11291a6c5ea3e2a622973a8b9106a9928349124fe529347c8f89fa0c8949994ac8ad94cb54a11f44a8c41a7c4fe228fa6d6ab1)
(br 133
(k 5 8 0xab13e1fd4ab5088d1d4abf09f0b196cbc2765ea55589f112a55a8931269925ea3a957ec7)
(k 7 12 0x9b2942a5271d15622536bd026cb7558b75fa4c2fea3553a84bcee3d8fe4dcb40d2ab54936935296b2917a294a92dca317a52a4a9b5f851a94bd5a834a833f1529d55c7ca0aaa4d92924a8884a51132a0d4aa926e5a26c528a932a8c54b1c3a94a4d8ffa8a5df611e49893639251c48f4b8eaa9558a527c52a8c5592d47c9fc4546a9052a0e44cb49588535cfd46b7054c44bd9fa6d6ab1)))
(k 7 13 0xb7126629a41130b316721075f9070b0719c89f0651c6730b2d8d2c5ac827f5934b16221fc3f9a42a8d6891261fc893487b26c8926d6c27c56c2c569a4fe42cc53dcdc24e5e13e5fcdc60cbe168394a94296164e89f0e31f1314fc2d12bd2828886154489ac9255044fc4552214c52942958b570712258a8fa8c4494ab59c81a4fe1a506a51235198a1ad4a5aa2652b1)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 121 (by decide) [102] [106] (by decide) OMA.W315FirstRed.r_bits121 OMA.W315FirstRed.b_bits121
      OMA.W315FirstRed.closed121 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
