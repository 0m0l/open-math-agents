import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1`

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

def rootR121 : Nat := 0x1002000400000000000000000000000000
def rootB121 : Nat := 0x2000000000000000000000001fff000000000000000000000000000

lemma r_bits121 : ∀ x : Fin 218, Bit rootR121 x.val → x.val = 121 ∨ x.val ∈ ([106, 132] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits121 : ∀ x : Fin 218, Bit rootB121 x.val → (108 ≤ x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed121 : ClosedState 218 (rootR121, rootB121) :=
(br 107
(br 87
(br 100
(br 98
(br 124
(k 6 9 0x12f11b2b11a3c9532505fc8e0e234235ee2357e7195d445690a48d2f41c7ecac7e95b135489d25644d168d30d0438871468899ee711266d5495d428419b53b31)
(k 7 11 0x405130db3110151c544694715b3d9973f3dc3dd473dd2d221018aa628d0f64e436d2e622e6a78cc9b8aa45170d1014e87b5187bcd43dd741ee8f0d48880923154588d13f80a2c1237b9ee029d12b5f8bf8090120d6293172658bf20ccb48dea1ee7b838919ec9fa2ccb46e1a9136c0c83865c1c6d11e459765e41ca28db3125683a46262452341c48917317b84d9d426c9383c34499b562a9))
(br 128
(br 134
(k 6 7 0x4ba062d47fa5a6489a5e9984bd0636fd22645a360f74f0f61e5175fa591b5fa346083e9dd620eab35a91a9b)
(br 129
(k 6 10 0x129133351634d0f249dee589f4ae88326d4624d7e7ba3452c4952946a4e7b42d262343aad440ac536cd0b23e8ee20d1a1f43c9bc4b9dd369d)
(k 7 12 0x655347d27e1f5824bbf4304ca4db347e8fa14ea3469733d49b66829c7f8da8c53a2c9b16246bd44c93a4db2d031710a0e299ae889cfc42cbca195525c7f24e7f277e8972649b44c793e8b9136b56683364f4707a95e4f4117e66a972915b52d272f0f526caf2309b91c5c52d7e51cd51ab3085b35265a849d2336d7439a4efd4c83d9fd3ac7)))
(br 88
(k 7 11 0x10b31ae51919af509124c979589b25c5c89738a064a25d5d28292a05ea13a8112e499b6330307b126719287d0fe9d8c95d0fa66a05eac705d968932469b25d9a4b4658c8269d4133919c53625298a466541b35eaa928e9992645440ccd1e1d51b20e36a4c20e6547aac20c773291ecb54866b04970cd1ed474723238c5430497a9aa4ad845a38c13e9dd370d)
(br 123
(br 134
(k 6 10 0x196a90712a55625d972911a0c2651c448a428b1f2458eacb549fb2f15613145a3436aa697130fa184a74698908fa5cbc22e2a66d5ce22b445a9c1d5223e5164852ecb548750eaf907d49b05fb2b)
(k 7 11 0x2052112325ea2711524a4e361081484713d89765c1c3e6c3131f20ab93be60e22a918934bc0ca0a16515415551a485517ebe656b92161b4cd235f222675066a0471a8845b34ea4ebe44ad0b3d916c70389b65644c714587f25c8b65aa55b31))
(br 133
(br 152
(k 6 8 0x8bafc268eb2d12752e2631c7f5fa3425cea22d4e49d261271354ab426ccb40a7431d2b24e8b9fc38906757a889a2c4d87b4c9fc3da749356890a4d72cd)
(k 7 11 0x15148496d847cac3130813e60a5f851eaafd90838a4240a4d9a0cdb0acc9abe626b92428192d31d038a85f99ab09c481a0456c8566075489f48d27440a42ad7cc948297e908acd1c81d3c95d462a4b489a35831920611abf33466892afccd308ea41519a8a056649ca8cac3087d48c95f24148b926bf27296b3582f5))
(br 138
(br 134
(k 6 11 0xad1464ad7e12540cac8bafa3452d57958f24ac652b59aa919a9b4645493622d1a2a48d2b626098caebe8d08d8d8c195c6448a6d46a70ada968111ac15188da34915f845aa449d6c30481ada6d9a7f)
(k 7 10 0x5acb41fd52cd18e819f23e54e8d06694703a8846b1c369c44994e4e99a8109322e261fc9366aa662ad07125631a059a33466c0cf9469173e52b53ae4469164993a6397e29cc751840ab4899468d063afca3468a356a4c9d95849afc3f92620cb9a3a8e0719))
(k 7 13 0xf91162a440a5cc14dc345ca322a46592e4f8686d1169756c8425645cc4da435823d4ad7ca8c4d8bf8c8a91029b07f40b2d5a9d09b2a55a1665486120a7141e07251351b51a488cd54bd40e26d818711514957e61335660c2cd54ab45f9466692b7e88d28ccdb6c344b87e9e4cd59ae52644c1fab395ae42a55b3149445c7ecacda54bd412ea93f4ba11b4b51c354f29)))))))
(br 145
(br 85
(br 98
(k 6 9 0xf728cdaf907946af446a7c30a822f602951ee1c4f9a089544cf7988930e29d3dea2a9086a153e63863a56869852a25499926792157a1eb3312a4996c4ab1d5224c1dd2a499c4dab1)
(br 88
(k 7 10 0x13e5ea146d133242868f736ae53e32d274a8a3a6439a549299a934641dd2b27639c44cccd4f92a1ee6524e7d2557a9b22608721419964cd218c86588366995ea4cc4e926c710647b34e21063b87792b1d2aa9)
(k 7 10 0xcd2e486972bd12b66aa449d3225552c70c718f3338831ce22f537251369392794bd5224a465c8463933669c44859a63863cc6669554a7413b276384e9269b5e89f2fc2265f8f35d38b1d3222e53e1a49a35730118e4057a24a7140466a54574cd38b1d3231c334afc958e955489f1f295a344764295aa572f7)))
(br 101
(k 6 10 0x2a49d09f9999eb10b13f94e2044853eb167c14668242f52431999aa53a2a54e0298b69f204e2b90f246642a967a5c11938a64814e94e2643fa06020c6816788c91993b1c538fe38a0562b5)
(br 77
(br 88
(k 7 11 0x7a98b4910366c9492881d1dea0dac12d6bd8c8bd4359e8321a2042054e634a899aa59a20451d3340bd43d66653994a3848bdd3331a557a46480881245eabd02ea06ae155505023cd9e670d67a5c4fc635e84b15e0615f46501314db0318a32af495b4afc92a0249d3e43499a8f1909693c057ab5)
(br 96
(k 7 11 0x8cc544a894da50609594da57e17f0d2551a93026af5ea25c8d12f2128c40b361acf1f21f290a2f333dc9a4362a94a9c489324689116a7d254255268d24849a359b0120a3e4955f8f92547b9f24a96d1ac5)
(k 7 11 0x22acd17e0e2ad19b310cd38c95ee538716787b946cf2fca3ad6029904ce42a707166a42cf4baa41f281bd481c95012553a25492c541d49d92bdc5f8637bc057a1ee82c95016785ea06f712a1266d1a57abf1255e84ec94f581c158a91)))
(br 61
(br 98
(k 6 10 0x2347928d05038b1cf946b0420693368bf8680da373ca4d7ab1146899037b856a9e959eb03256c7092d85314e9eabd82838b1c7aaf57e91)
(br 70
(k 6 11 0x435825ca4ca70ad48849c358209155e5681a043cacc82a9d73151665185cacca5af6262cc935f8b32f48166c040e2992464a40e022455af7)
(k 7 12 0x5aa9c80bdc3347924572264c120a59ae6523353a44c49d8f05538b52fccd808819b45f92e49d6a811269f1474563293b1d6212b63c9463c042523ca649163ab5ee712327a87b8de992455a4351914719a814796701122ad5a89323c3895a911ee31cbd80a657e7f)))
(br 141
(k 6 12 0x33c9a98a16d1b5b2321ea8caa53a0c64fa8f1958860a348c9eb33628bd17a62aa42a4f54e92a3193eb11193ab04fe2f4c12c4a953a0c549250ff198a94e49c1e68f19808a926456a9e2da359eb3)
(br 45
(br 149
(k 6 10 0x1193143dccf1ee9560a341528d67acc8c8b13058a2e52e19a59913568cd4aaa4910cd3887bd44a2aaea8c550248ae489a0a7b99a0831328cf7334fa2aaf7143aba7f294ab051a93)
(k 7 11 0x18a67ab68d08c89732ae4950cd5488d5cab53e9317a6299e1fc4999e8d126a90f982b16c20b97cbdc45d1b0126a5eb3e0e2f50124cb1314cf7a8bd13a6296317126146c112662ae4b11e6664d59e9f8ca0c434b9152ad4662a23446ae60224c3c99a8d2a59eb3))
(k 6 11 0x52d1b2929c4cb3c2e632628a7152ad152b94b84a532609625c9c4c55f863aa41293c99ab338ae42526d31ce2c146a4c5a8cf8c98a2644ab051aa3)))))))
(br 130
(br 163
(br 149
(br 92
(k 7 11 0xad1562d8e6bd262cd0c14a9021bd4efd115305318585e902932be0f2935eb3cb62d46796d668d15617e4b8b6934095d1157caba8d12e7ca2aad3f47b99e17c5b49b351625c790b68d335667112a12a5b0cf37a457ac5)
(k 7 12 0x24a9d19a5fab42761613ab33e4e23de821257cc2c92bdca79090b18e4abde62990fa5692a2348ac2d8e089c555a3ea4c4aa757a2b4f51c49b67931454819ec16d7acf62a442f54e38837a9dea3dc26cdea70de934a86d2268d12637a558ac10ab4a87d0ca3eaf6320fa53a4abd05b1cc6d60a55360bf49956c713125d7e60a54e2126c70da951263daf58ab1))
(br 137
(k 6 10 0x2e4c10b1315563053185b1c217155691533d725251533d8a8ca4a2ad0b0b1316a74b98af4628b911aad3169617f2f494a5cc616f9)
(br 140
(k 6 11 0x2361573106d58d2616c704bac6364c4b919e1354ec10c14c6164d8f655ac6a6bd2962e426d7ab193822d2ecf8d8b33042f6973185c8416267ae64f03)
(br 122
(k 6 9 0x9b52d030f6122cf3151612b31163254d863ac5572712726d6262c6c49d254c57a2cd313058e8193109163c95f30b)
(k 7 10 0x1372152c538bd3e58a296b598af9388b318a8b2427ca6c48562ab4a8b30ea388de8b1ed73271275e98e314b97c94b1623a8cd3297eb91726697e4bab6430b0c555936316962f42c556c7137212d6a58c54dbe64e0fe4dac4c517acf8d9312f498b1cb318e5f9025c8bf20c9b48be61725)))))
(br 73
(br 149
(k 7 11 0x9b0b6c518ac1048af4b690ae4254cd30490ae6861626d33cf93058a095abae5fb2904e58a5cb049ca92f9ab85cacc3797ef90953797ec1a7c2c17a9156838a458a42c4fe8a0e29f2f44fa7281ab96ca31493e95a17d7a915cc5433c679c64a0c22057ef93052a26299252915689716c8d2867108a9836fa1a923e4c1a78f9306af0b1299898255d4f7cbf572f7)
(k 7 12 0x62ad7252528a9ee24a8d0c17cb1519a5cbc2f5213e55a4a921194ad5c8cf12225563297aa322c4a5b3c819f2f792c9c92921988c708b52e6252e332129e929eaf99788b0ad3dd17212cca7c0e870b12763837ab485cbdf20c555c567f13))
(br 64
(k 7 11 0x1ea8ccbc98a3252c9b929972725e92c6c93949958388a746cad7244d2708d5ccae6240c12eb96795f5654f2b8cc5440e3250e4a9888b0c1819bcbf9584ebe4b93d42b6be25c4e9bea7319384652f570b559d2c4ad721722e59e8b5e94b5988b6385ca5ca724a7aa75f37d97c2c85a4e4c4a5cbd439285ca632709712e8b5c9152fc5ca5e9219b5398c2c4ebf656f7)
(br 55
(k 7 12 0x7c9c4a7121599f249e630b24a98bdc599f23dccfa08cf24f0b3de623dd0b90ae418f4d0a6c9d8f310ad63972f98585eab4b98a8a4ab4525f28aae4a692b52df3254c5ee257156284dc9cf517b3144c2f58a2f4c5458bd4dcad9e9124242dea42e322e4953dccf1224aa9c3691a4ab1656c1)
(k 6 11 0x13f29cf712759c2c8cb047b99e254a70bd56c548a8ad3d4b97ca630b15a5c8f992a62f71727ab3d223d4b93147b88d85a55825d)))))
(br 140
(br 88
(br 73
(k 5 8 0x95c3432af438a74389b41b45fcad038a94b8383686d32af52f2517e4f92b1573349d7a5f)
(br 64
(k 6 10 0x7d29c3da3c4554e4bd9e2730345c8bcbe1641c8d9969f20e67a746099e9b9990b1ec389529d19e9ba3a0c8591510736983034dafc8d8bd40e164ad0b0e3473d8bd434a3c0c36a9d3697)
(k 7 12 0x9892e9f12ea9216bd086cbe2a8385ea0d9e4550b05e952834e93625f1541d1e4b1f93349c67cbe3633c6d434a90cf0caa793af44bd9e2a42d9eabd99a165d4bd64908973044b99e790f655a161a26c97097275064dc0cda23cbf20cab638cf18e60a0cab5491b0bb0b33c4844bd4c4bc0e164b1ec4cece25d1e9b136314852a4b547aad7b47)))
(br 96
(k 7 13 0x408811eabd4ba9c22d9e1028b53a168310204d4ba048d6798a9b0e23e92e102bd27cc741a4c4590626ca9a2d2e14e4993412ea720e5aa69d6160814b9064d106756783f4ea3ea5e03211154093e2cd321fd0133d0b51c4d48293468812348099e9f2969341c4c1d49910d8aa056a26c831063eb3c40c32a2e6b0110686b14b346a8c4c98a2ccc70c28aa0526bf)
(br 92
(k 7 11 0x812f4a6c8489a421034d97c2c1022ea5e42202b32565991715898832cd46a70a9a385ecc616c528e5350220c53502799789914b59a36260f6991fa8b20c4c8da408813c8812ea5e42cf1667e8852057a4bd0b19f212e854a1a714045e93386d0441a045992e67c84f25182062a80af57e93)
(k 7 11 0x31d5625d969d1215e97e25b2f44c4bc84309131c53abf598a5c4c498c22cd3abf98c2c37a964bd2e51d7e44c25d965ec8499a96bf83c0452e8e14759c4cde0de328899bd4b38acc3c9021ee42ad5a865c852ecf1968391324265a5c25d96b3858c7086cbd96790ab63c4e2a1e50708389cc58a2cc26e5e90840c84408f32f65a5d9ea9))))
(br 95
(br 88
(k 7 10 0x4ac7b1470da8aa4d8eab2361c4f67f1475ea2e102a7c96064545d558bd31cf625a60cacbd22a30b1c4564aa7c0d270b0855e92246d0b12d36a0eab4a8455255eda526c5242818408fe4852baaa5a9525abd1251b65b032588118abd256d29b)
(br 98
(k 6 9 0x8d08aaf5366f038cad1b42d8e44c3d67f355e9ec8587aa166d17c3cda57a63a4c48889a1695a552631c951263d9c44a98e7cc2d1ac1)
(br 73
(k 7 13 0x56c54236970b038c94f52b5f226d0b81838aad0b63856da43687d3088aa16f92c9032fa357a9110d4c4a1c95130fd90892da46138cadee1c425d0338da47ca62a30fe494e2619487b26e0251c598c73e5212672b53eaa4c65a61065204979287e97a659894f7ada6169909b869ea2160226ca0a532b1134c52b96c2d2a0952ce570d4051ac10f93883e4e32b4687ccadfa08195a96f90f9a7c0e16b9)
(k 7 11 0x304990993d9567112b38a34469313e556245312b4f70b12a21695059c2d2a8d608bd1155ea6c568ad5e91b639ed2221640e029b03354b98ab4f5859174fd1b52e027b4c9fc3fa564d8f54c47aa0e161ea811f22f5038090b7aa34a31015e9029b0fd2347a975062f4f94d8c73e46137aad22235010406964b3b94f37c2c80a8c989317caad329d))))
(br 90
(br 128
(k 7 11 0x713f58e598c72ce1a5ed1c5c9362f53a334c740d0d388b9599bc5992e49c83c4d225ccd41c4ca4d465c9e0e8117a32d0224425cfcc122a60a344593e7114793acca645d0326abd19e8699a710de28d027f3289724e8ba5e8ea05471134693a13e45902f73fcd60f4b)
(k 7 12 0x67af4b119e4b52227ca3b1c81589c4489211c44d907454fe91305ee0f637902c1538713059e13e7110283d2c2f68e9b58c3438a161c4a5c1dee20440b2c3dacd9e204455163dcf6c733d22ad2428692740a162a244e2a8108da5acd4e12b7bc3437903272264ad9b35206598ad908b38992713e44d1b3583866cd4459668d95d2d9eb9))
(br 85
(br 150
(k 7 10 0x254f51523368f311222a4c231ccd388910a983d1c669852af712a1c5215497a244951527163a4c63891099b3553314a890aa44cce248b1c4c66685b2dea9d0cb4d854995ea31c9b2630b4a854b344c926c738ac40de499c60e1071b68ef79880b6bd4786d4d93141d2b4713f36a4d62c5)
(k 7 10 0x951217ab1c8a84dc35ee1ee9b80af44e9310cd38c35ee13141ce2c780a64334c74cd3a335ee28e7118e909841c59a20f332558e9386aa466893a54936390d334328fabd4d84b92a31ccd38c3552b108d12290aa5ee27d622f448a2c669c4959f243495a42f7838f73362aa949ae4288c23890d44c1c61a3de6289be43c92a12637c344cd165d3893b0754811f4724e1a713d562c5))
(k 7 11 0x334cb19666bd430a1642e42ad1ee669c486824e66cd3881447199b34f7988ad12585b34538de4fb2c56b3e42a919e7b92a0eaf729c56b3d969114e3359e216757a8a74ab047a8f6958f58592b4c5250baf519e12a3894f2ba3c3536b1))))))))
(br 99
(br 101
(br 88
(k 7 13 0x13b0124697c5449a622750333166316464dc62a332341c147f88c86124444aa4ca3cd6444a049f8cd4cebf234781ee47631e48326e1fe7e1fe4e5b083ac88391ccd3efb2322a62a4495b4ce461532324449e468953ad43167e464369125d18a2cc82a326d928bd1f438a748c9b6a266a4d23978939ac4191949cd759083309f693c8d3eab)
(br 84
(k 7 13 0x91cbcc54545393f948cd8a81d61a92cbc4ea5285c84358e2948718a93185b365a2469d42c536168acbe329709525c489124b974175133548c398f23e4cd233513ba4e5e29e4950d464c2932244bce24a912f7092cc52ac53788aa268911335906c54faac2b6167b89125d4e44ad45587ca3c315128aa7e2611f1542d9afb)
(br 72
(k 7 11 0x18afb29c3c8a7378afa5f0b4bab448e4224e9d13125ef593ca497a271521a127134ec04f73883c9253d65b2f85aac9b9f64d50742c8a9233ee6a9d13544af60212e7f8689d12753ca50b3dc43c555ab5)
(k 7 12 0x7eaad8a19afb56838a461c66aab12e335f61eefd55af421c93a053a24637cbcf75388711d408decd4bad602892020df0562832bec97a5d4e1ee8598a6f0f25bccd37bec4e87f20a719492f85a5d5a10142e5e97599192426689aa629d9491321a79809ee71056a5a4c59b2f37c2c3787d434ad3c89f17d3ac55587111938ccc1fd5a44c2c56912f724649c9d2f50225e874bc056a99))))
(br 122
(br 133
(k 7 12 0x19224e7382a9c66aac3ed2a5696212ac946505599050569ed928c8ad2c64e9724ebe7f2b22b60a3ecc925d628f11a56cb33e460893d2562979684492e29d66a91494bac4c18c8ab09358a5c55be458acc2ccdec1828ad1525688d56d4e575629715256be453b045588d254de2328d90498a026d4bacd932f12e4889ba5c494c12ea4d622444693a48ce4cd5584692a4ecbc4e89dbd89d1a28d9cd1d66bf)
(br 98
(k 6 10 0x162c1096b46b20f34123238aa444a5ad19788924d62ab112548c112268cd5464a54758bec9888d2ada224493588911069d60c1424cda55855c6d3a6087b3ec4de6b1b4889124d62bf)
(br 128
(k 6 9 0xb32f45192f25d3ac12c458897283274e99a27493a25fa274b18caac2f49d9a88da75fa1829d8cafc3fa4e6688ca4e7d09793b3562c9)
(br 88
(k 7 12 0x8ca5c8dafc3fa568db24a0919ac992fb2323249393952ab1523ecab49cba2fc5faad26345430e26892b2719aa964ca41ed2e29df64c45f5584b9e47da3e321924197e7d889559cc3050655a74959f617447c36321ecab93a5ce217e5553749d194bc6c4649646c53c9cf6fb3f91918225c8359b24536329baac3f91e55bed5347)
(k 7 10 0x8da0d831919afb22e3466a28e367dafc2432748871485522fd2f24da2ab0973059215f7da3d461524ea5a972ae421572d0ab7c982c90978dc665ea71f62fc4d64eab48893aac2ad1abf6889f0d155cb4fb5495b09564acc234fd49e5e3357eab12b6482465b2f55aa5261569124e2ae5a82b447daa49394f51a0a25aa90da54bf52797b254f29)))))
(br 94
(br 128
(k 7 10 0x2369d13eb11628d921216b18ca5c8984fd2744c4d3e23c8358bec3d8fd3ed1248848b14a39270b58afc24d8a4891317f0b2369fa4e22c970da4b9966e18473236972629fc9e822fca6cbe32fd44aac4b93a27441a5c3da3d6223c839f4bf4883dcb13da3c329f6834c87bd451942c2b72f37902fd0cd458b10df1355c9c49d23a4866cde3a4fcbf9abed12b5)
(br 98
(k 7 11 0x13ebf3ec1868244cbf98aac14f052fc2fe6e8322cc244c4e88b30c14bf98a647d8932268955aa42566f116ad82835a7df627d7e9107b4989f7d891a3c1dc921b64a935f81853e4996c8c91b5fcdd06224950da3c86d5fa4d56b1)
(br 88
(k 7 11 0x4a923569127b2631b1569292b3ecab98c9c2acfb4190d2d4ab15f1075186bed12a91122d44c525a3c14fb4793724a98d1d7e2b49525a892fd5641492afd270b056a5cf21153ecab47098a9a8a9568f0b478bf3fc9f28e99bed0625cbf42d2609f369528912e549e55719)
(k 7 11 0x10d183192546095230633210bf8c92a9d09323c46a9d5213e55a4453b04fa2455a15246c351915298b34bf16a5f8a9558a94d498c9df613ec18cc4d1315046c960a0f645c356a15a7b5f83e95a9106f9baa556f716a1224bab60a25d0544e322329712209f3746498a333544aac96a0a8ca4e5e2d44aa622049156c144b9531910282bed1e2b4932ad7f0b))))
(br 129
(br 133
(k 6 9 0x2b48ca4c498b10c992ab52e495191125acdd667f12b51c3dcde0a548d124a8085d20632975888940492a02404b13466e7b5aa3c2266e16a0c246cd5122348949cdd66bf)
(br 149
(k 7 11 0x11abf0715f89f23c9724c0d6bf60a8e669d1665a95a28ccd5497f150ad0c9304d15fa8d1a54bdc2d4bf32527388b53255228e79344918499c62a8f8cac41fec151891344b13060a244791b49692d414da714dc24a9d4dd2248c93688955253760a8d7ec5)
(k 7 12 0xbf9ac0425d5f4d56a15a6f25d9226a62c057f3307f5885fa44b19285fcd60222ebf62cdc649294b5255a87ba0244ad66a0ca4484366e9768ac48289764ab4334f75691280889344ada1ad4fe23c56c5448d5af74680dead9bc158a7b07fc656229f2529e20e8f198a89f26e56d3751afd8a0b52c6329f23228c9f62afe031b)))
(br 73
(br 85
(br 95
(k 7 12 0x1a29d224588c568a026d162112d12c58a731848098b15119404da2326d404e64647e8714e91ad14050d30862cc51943458d25011c62b5104e9856618a9523482a5a912643995d4acc2b1368910fab18ac947e91a3f48d7ba2a4de162247111a4eb458af9132cd)
(br 55
(k 7 13 0x8941c3452f2122a9191283bdc454e24aa02cd038a55921124b90424af9434e27920e953353212e309c480c9d224847118a98a3292c9c32a1a92a3261548368c29507238a744493ac5036d952d92aa5a32f09d334e2628689b552454cd46468b16d21e4549ac345013aa4a9518a68c1480b364f4f)
(k 7 11 0x809f4712543ea4445529388716292aa919a24b05505733b8a929271316564b60e1e632b129262919314a91fb49a88c57ca24226167e927574e26286d29c95a32710fa2a482a32b136d243e8d757a8836c9c3ba5c466ca96aa64a1124eb15f2d1)))
(br 95
(k 7 11 0x404c50731856392ac64650cc58384e9632540458b148098b374ccd75b18225c4bc95a27e9158c8c11221b473689833914960c558a4955733460c5566454a4a5b250970fb1592c640fa6d08a7739a2ac558cac89a322664a97a6e12a6d2743464aaad1ef612e8ac943b8712252e8ad25630b)
(br 100
(k 6 11 0x1ac9537a9c2666f869a2255571a24a9bc54438cc4d1368cd96a3e560d719254d185aa44690b5492b09545c2c8ad3cde42cfeb3068aa5199592d858389e49d20ea90f6cd47868c2cfeb1)
(k 7 11 0x29c7f8fa4a8732253e539662547bb45532b0d1588b329c66aa4b195849e56b112b549630d19a182a3334b186a242572558b465a9704bd138aaa4c114e8a86d274b2a5b2558a5e5614ec12a497ac4182b324aa997a36171918a4a848d1ad113742cda911a224483628734ab054e12185a644ab04d1598194d162d6c1b58b2b166293194bc2d6305))))
(br 150
(br 45
(br 88
(k 7 11 0x4acab2467f87fa3bec1951e4a8ab3ed120ff4491f47959a2a915a92a525244492b311f695c968f2725611f2ba3c644793e3ed0620c9f9fefb51891a249555b142fd2e2e6adcdc4e96a4ad1cc94784aafd570b)
(k 7 11 0x286ad88b899137db441c55a435122248994766cc48999a71548a92744e93e54886a34a9465468960c54688988e2c913ad15684aa5d524c44c52ac92245f8bf44b45570b09526238ab592274b50e6ad68bdc2355a13f39d6d5617f5b17f47608a310e4aaad52c5))
(br 52
(k 7 13 0x3fc42d522a5620ff54ccc54bdd0b98a547e8f71f695a9c978fe3edfeb154c344b864acc9754885b266212ea91930b908939e485b24ab0a3cc549938c985a5d62ad0835392b1fefb518b155b147b8f7244a93061a1ee414f72fe1731568f722446a9da2f91ee3261642e4221721093cad2e55d244b91f0d58b344a8993266216a59a64c938844aacb54883f5468960897aacf71564ba9da229c68aad8a8b)
(br 133
(k 5 10 0x11a334de6492e548488aa97589575f01752eb12acb3a3afc569a22acb32c697928d12c6332f)
(k 7 11 0x41cfb1f6d121a2acfb4ac25cab95aa5190a4a4aa37d89555c9e8eb1060a8cab449191c53a0f64391a91568959ac4fcff43bec38aad52122ad15a86a243d9567158c545f947455165496217e4fcff2fdf74725617efb17e7b91d6d4609d989521b56268d1c3995241d2f688bf2465f58d6d56c50a31928b56962548893141452a6293144aa41cccd4c9154489d225527112362ac556f7))))
(br 88
(k 7 12 0xfa3699afb232315f68322a50eb64144a9a2a8a8693bec0f72b56c668e85a5c2ce4695a1610b599b441a5672398918a84be3695c64368ba97c2d2ebf0a3c9c25646c59f825e0b471ef2397885a557eab)
(k 7 11 0x1f5031951b04414bf48ab410e38becaba09131fe32a920a5f844a6556112bf56840840d365e893ed530b0998c8812657e25c5fa6566224368ea9955c0433448c560a1faa35f899112a955bdc5f845522bf5695248d271233ca645fa9e48e7e4e65e2564ed114197aa556c5))))))))
(br 90
(br 129
(br 128
(br 77
(k 7 12 0x1371834f2368ecfc5986b27d82839274de4a08f91b4486b24eb210fe47a8c2f412f595ea3c9f3a8973252392ac43066a47527a089f23a7527f2591bdc4dd3fac8bd4351d236464dd3f1224c8f746c8e4abf2464dc939bd4717b234489facd92cd)
(br 81
(k 6 8 0x5990291c749287f33cca1824c9026b5f8a5a6e8b44cd421e9e49d9e224c94689f23cbf22a7f4e84ec8d274ce3b19)
(k 7 11 0x4fccf48c21d9e41d1ec310e119a5a2c8ca1d9eb308ca6a85a0d7abf1121fe4622483a3d862427f59859c2c1febe8da1656d0b9aa357e9d03594349deecbaf93526af72c67e26a6523693a4689345196794b46d0b5fa5c8c84683aa35734b2d92311d17a8ec96971949c29ecf41e4a09746afeb73535848d62a599b4f41c1ad7267c64f63048119b4f26a6505ccd697071825cc65169f)))
(br 103
(br 140
(k 7 11 0x1968f0ca56a64b9046a2d2e2cb234f88ed2c99afd214c8458eb2108ba5a1d527128e56666a08974144bafca34493a125a5ab4710ada0ae62a8117e2fd3a0ea45ae491a0d3e1167110521c6b45ae4834b851cbe890be7d20d46c10875484391b65518715942932ba3887999d52e2fd251475648199a0c5f9c53ad10a3448a33e8e24cd0b41899a0c688faa39294f49d96b1)
(br 134
(k 5 8 0x12d48c51cac51e56658b932c710719599647a0826a4aa332e46a90b911666a268228d8335)
(k 7 11 0x4bd244392ecb29225ce265aa465a442a50e296a9458ad2a51e2828148d354f8829ec9088d82a2d2eb911624f491ed2e2932728e91aa546d10e20d62daa491a49960e652d16a92425f99b355c8a968c1c5c89aa7cb0a5c9a927b0a6411761a5aa4e22b52742c52d5315275020fb2b25a65247072964792ead216bf489271c5620d69728c2be5d48d46a949c59c2da325)))
(br 88
(k 7 12 0x25e164dafc5192e12e65af51e48c9b4553e7513e4d8bd4789f1235e92336a6ca33e80fc9727cdabf12325d5248cff36a6ce32503fa25464559628c519973351e324dd3f48c9995b4bbfc368908f7535ed1c4bb25370d0da4b81fe892dcfd231125a4e23aa5c4bc64a3ab61fc97a9c344fcf69192f254d89b09b929fc92a3d46d1)
(br 123
(br 146
(k 6 8 0x1272e461aa4549732109728cea4ea04548bd4d93a2b5070ea979387f2751a2466b5ca442353a26e9f9ec7fa5c3d93f57d1b234d87b2468d4a491a7546d1)
(k 7 10 0x226928148454a4f6122a2a49765946b9094a93052b2a3cb446c8d362fd46d11225264230ccb2828b5c9a307027d86519ac4b92b8a9128b11e4bb2d5234450656306666f07b4784b3f8306db2b37d1c4752b4b512504eaff4d860ca495c5445a266b0d))
(br 133
(k 6 9 0x4949089b25c9d60c646091259b4449d5aa78b3167218c8929ec92acda27f12548a4268a3c1a292a747fa780deb34eb444eb066ebf)
(k 7 12 0x41c914944d94624a8d5fb449092183848ab471928659c426b0632091c951aa312e4691943a6da333051d5f40953615c84799a5fae60e1468d0a3a0aa4334e29b8685f8a0ae5468117e22d362fcff51b06320bd60c653a1c417c7186856a8cbf92a042fe4a136bf86a44ff15))))))
(br 101
(br 123
(k 7 10 0x15a9fa0e67c9c64972971358a9325c99223ca713f3f9fa9740c348299e588912c49b8692703fc9d1335266978489744c913350a725e6a7ea064f4180af44b86f4588f08940a5d7225ccf11e2052eb99288f08b97a57150df070759f87597a5697137478814cd2b4bb3e1aa9)
(br 75
(k 7 9 0x10119a1924ed7e433310b406bf271254653a21ac90dea95392b2ce1621a8b1534d512bd24eb380cbc54c92a3321549192257a1524d4818ccbc9aa4327458869c4812f44a642a995b3c9287f8a8669d489081669fe0224aa921c5c90132a5656c859f3f)
(k 7 10 0x10719e83d4c54cfc29c8f1254651ecf5489b08f67c641ad1258a7e29d9f015e93f33c112b18c8a72469b80af4b33fc9c53907226661927113f29e1a21d5a918a844e6a30e671526a99c1c4493a3fc873fcfe02122a70719a9218c892a026b2064e99086a065e434b90fd206671990aa59e8b)))
(br 94
(br 104
(br 75
(k 7 12 0x2fc4ea42a707f4889f4d42b263918639a91b1fa46d2cdf2f3583fa057f01040a0c4d2260a4ac9188d9acbc92a032735827c8146525a5a0d7ecf23621433c967f9d4a3906818ca4e21a95a247f9d536b12463f5359592111b2514f27459354344689fc8ceb250965f8691d43a98dfe48c269136937cad36f7)
(br 123
(k 5 6 0x91a7c9592b48d0aa7296938fa4dc34d2d4e8b246224c148e4e9b)
(k 7 12 0x4851333c5386b4f93618267c64fb13a5399f210c14f827a9d9f4b45ccc1fd665593e1fc8b538ab26c9f08d35a9c1fd3abf136b114e4f916cf9c89b0de7f99e3f916a7428809629b12380a7caba9c53b3ce71b1051f4a59ad9e13799a02a3b049bb3d4e1fc9f09bb3d16a759829c5f449cc4e9122254e8b558c148c92c2c7da4690c041f64651d2344ac53727)))
(br 128
(br 68
(br 154
(k 5 7 0x19e8b0de31a5c2ccfe0d72745c4c33cfb0c659a7e8d4bafc235274d89193d5613b4b4dd16f7)
(k 7 11 0x12f25f594e499a3633c66cfe4e19e8b2cc93d4c4ceb717378b340d049988b2cd479383dd36632ce4608fa0c9e2e0c6972ac7d8cd3de469b9fc548d8f725d1a13f5fc6c33559a888da0c8d364bc9ba5e4deb244cbf1374bb36831b7ec3446cf79791b3de6e26d170fe7ea164dd4e6628233eb35316633cb3ac8632ce4749938b323645a5cab1fe91a6e7f1d))
(k 7 12 0x1ee8f13ebf1257ba6c53d074f8974546b41d561ac91c84f74d9f44f92e25d66274970fa8b5389d09256535459ad2124e91bdd36c11361fe2627c41e4e8f08b60a4648e429b2cc47966973589ba968b26e1ae469b7b84dcfcb30f64dbdc2c9fc42cca975fa645397e1254f97f1b23285a5d0642d560eb250734c9944e4cd456367b925939f536b1))
(br 134
(k 7 9 0x1213048994e4089b17e7f4891360c544d89f2669b3f847cac4dcfc4da33331564da252eb10b17da561f48945858a569708966a2e662cc4584d4ba2458a9e36cf0f62a4b15597e3054e2acfa14e8b1fa46aad124cc53cbd2b122589132d1623d8a8cad1260cdd36f7)
(k 7 12 0xab26d0b29c49d3e5395648d054dbdc2fd2b4bb3c5593e49d373ec7bc8d36b115233ca925c44a9d0229289c543f92f0b0fa8588b1ad2199a9c4f826481978811d66e99a0d2e112970fa44a2d4ecf6089f26c0fe89539561f48924a7f4dc9c5387f99c7f4d88a99e7d4fc6c318ab18ea62ae5620d2d13352d1f25216a685597e5a25a832668f92d4c5385f968a5a3e4b2b32a5d6319))))
(br 66
(br 104
(br 150
(k 5 8 0x8727e66a70a72f9162565fb2bdc0f695a8cbe2cca745b3c29c9b7ba2449cbeb1)
(br 171
(k 7 11 0x28f2b11b2f1ef23a28f712395b3c8913e48d4649c2fc8d1b019adb45899e48d27838f742e261370b8cd341fd664bcbf27c648d6a3a6a97809ee22497216b35389714945c9d1b3ed9efd2027b99e24347aa9332574748ea2a68b133e7233cf722451c066b0d)
(k 6 9 0x9a934808a327dee27d9e27e91a8d621670b09acf3dd0146db40ea9b09aa7858756781ee8e97232a3589137bd342ce162b29a902b3075ac90297809274ad137b829d172746cfb11b2053e51c4d9efd)))
(br 128
(k 7 14 0xa31822259e8b2b23791926c7f919071f4bf4b9029f19e27ca70a297265822fc3f546cf33512b314633d4e4d89b334fd07b22d9f354f85fcd44d8fe224cf1aca726d160fe871acbf4b91926d471d1365fbf44da3acd59833d3e539943f566891464f88959afc9a92fa39fe91a6e1b57)
(br 134
(k 7 10 0x81113573044fa3254ac44d8c14592e5188744ca3538bf28cfe58c5445a6627ca329c599168913ebf8d88b2563048945cce5a1c44f9fc5fa344588906b91a56a751aa4224bf8dbf6aecf09b99854d2e5e4d48ecdc4493626e43330ca449372f2a22266b2bab890aa4912c65af7)
(k 7 10 0x29ccf5b41bc97858a767acc4adee4ad4e2568b67aa44ad4e20f21304678469fb2b53a051612f0b14ecf5990b0b395a9c2ae5683bdc20516cf54d2427d821f44089f22d83354ae2a09759a042e69b210975986f45b06162a499a7d6319))))
(br 45
(k 7 11 0x9f2cc12b4ba6d6267aa422a67a7cb36089f58c649096642ccf5491519ea948ab451891305162fd331664fd2cfe0fb4b87fa2546a95892130454ac59e1c48aa449f7bc344b9139388b1cc4693e95a5e66036912a95187dcfd2b4bccd6285854a2c469351ae723992522d524a64ea308b9b92349e4a4d52341a5d9e19e9f19e51937271239292752d1613a4499f3595a5deed1)
(k 7 10 0x9733c4d99b0d1ee5899e538b13dd37251ee6794e4b93651ab44b8a925e4260acc548f7276421c6321224dbdc8a982a715260b3e1a0cf45546c144a2c33d467b889256a72c4cf4b84ba9c4d92b4bbdc5192ecf03f9b47b4d87f33d2eb19284d92ef712e448be49cfea715224f47538894bb3d16d1))))))
(br 102
(br 88
(br 100
(k 6 9 0xa31334c5ea0ff3f3bc341027f4dc0c8184ba3c81881ccce29b86813c8f99860994fe9b27e60a8deaa914f4dc80c9cfe40c809ea4de067f4d92d17280a1b570fef54b83fc9ca90f540a6d46b3)
(br 85
(k 6 9 0x25c28e49d273f4bacc23c975c9ea25c938587d4daf4989ea52456cc499bd6464da7c4991e21c9724c4ba3ce20e29728deaa9)
(br 75
(br 94
(k 7 12 0x7f13140a6c1d447682811475059e3f933479239f9953701132498cf4089fd1c40ccc92b3df62cc51d3333cea0cb470cb3340a6e46f51523fa162663f0da99cfc4b6668f1fc7da8282a5acf4da24598f62a695b3e16b9)
(k 7 10 0x3d4891dc99898bee8e28f3f4bc418f24bce32d3ba6c5687a893569732b93a7c1273f96899cb64a1f69307da568951838974754dcb61a4ad3f24c28e5e51e7efb09e958a31fe7e2253f237aaa426e9251dea24e4627e3fa6d4329294895d268f2742e5ab3))
(k 6 9 0x48e4a7aa6c49af47a833e93234d8f53fa7c494f5818a4bd4feb31253fa164d8859233fc0dea830ee5497a494f51264dc34fe1943ba6c435127aaa546fb))))
(br 128
(k 7 11 0x234fd4b8fd26d7ebd1033f94611b1b49d0d1973f4b89b2369fa5ca327e9bc0d7eb317a26d662f4a493f3f94627e06b3469f62347ea165250346acd7ec1016e068d0937eafd3e3ecfd519212cccb1fa1ad2324d1abd55ae4254499fab91024aa06bf51895282f5559212425f88b9fa4c3f9460fe8d24e3fa567ef511a4d8859414964e7f4ac0d66c9)
(br 92
(br 103
(k 6 10 0x12b4cc2da7cb31273f53f053ec24d0311a734fafc4287715b98a1a3f66e49c2da36569f26690a560e3337daa52611b3548c958811331b66a8e9fa897daa57a97)
(br 123
(k 6 8 0x1074ad1a5b02dcad1a4adfb050a1cac95bf50b49afccb06f11abd28849be449aa4e2282f908b2a5f2931f223d52cb246a0af4c2ab)
(k 7 11 0x1169f20a2cd7a27d969728c484c91f227e612faad160fd95b05214b8c9263273f4a95189f2fe061cc608b327e629712baba062cc9f9396c3981bce2ab4589f4b892c8cfb54ccc5f99215195a92f92064e204ab1f66554a8e2a930c9598bd1353e52145a4d56242959132f4b97f0b)))
(br 96
(k 7 11 0x8b8ee4984b8cf51cb44b52e7da4d52146bf4152942d660de9b2cc4560a9f07f8589f9984d67a5d7a1532d19228d7f2912d59c2cf74acc444826a97448973fc55661029b1125f9929309b25a81a257ecf518930bd44b3c1c62a09a8967cb4518fe4982069224ce29b67bec49b25530d0de519554b49f4b9355f8fb3248287f6497eb38590509f449065fa8d9ef5)
(br 100
(k 7 11 0x12a932629d24a0f71ee7154a4e1a13196ccc98c2c4b662f70da90898bdce2934a84acc4548f938a4deaab131485520713fc362a2063fa54819164b892a05313fbd616b315222c9faa449cfeb33092d40c96a07334e93126286a4c5464b038a87309337a2c98931496429717e4b9271ea496074f599fe161355fcad0d1163f953312632d40deead)
(br 84
(k 7 12 0x3f8cf51acc4989b3d426f41679ea266cf98a257a48492cfc90ca515658859c467cc438827e5198a257b3328c56a5267867c96172196a5c194fe4fd2e09fa252e2251f3321623c525126f99a6c24a814d8971164ccfd4bcc512cf5ebec7a890a4d1524a7ac2d66ab)
(k 7 10 0x33dea3092333e62bd07f3d60a0fef58190b3f498c9d2e2fd1533d46b317e32d2e19667a5c1b526bf38ab41eacf598939fca31eecb3ec4ad9e8590b1fdee44d1551afd5a810f97b8f20def7559290e2f742d2e1fc40cfe0e2f94ba4c3e47ec35eeab07ea4e521370d11a4dbd59ea35f8f517e26e46cf0bf86bdd7a99)))))))
(br 96
(br 95
(br 81
(br 129
(k 7 9 0x1724a9132b11533cf786a028d13a1030d7ba029b09a4d9a21668d274938a89d29a9aa360246c3ecad9f1926a4ac834a8771ad224ad1b26e6b4487726e4ea0c8c9f5321aca492a7ccad2626b014647fa6a49cdd1ac5)
(br 122
(k 5 7 0x11727c8c868a6e46cf08da0d3e2669f488f94cb143f5324a93b01)
(k 7 11 0xfb1912a4cc0495bdc44922224914f932c505993e892362a464f94344ac9f4493a46b459e2544a91ad119e48eb60d68920e669f62cb44561a2668ac34d18c896a544a91b0d10d476ae2565ad14558a1a35b2664fc8cccda2fb22a1123e9a2977e88ad5e322ae6b2549bb451b2b2f823656d108d94a2b0d0f795bf4959134ace68ab15f293)))
(br 89
(k 6 9 0x13af505b3f6564547ccd48aa03193f696233154048a88d80d24f58d8f52427ed2e169721a4662a26f1926c9aa360229f2b4861703)
(k 7 10 0x973dc0e72b7e92b46886a2481157398ee388d68d4ba4c2d8d623527032323dd8a42c96a6cc54a84bc644d8f785a56428b842a5c4a8a0bdd3e49b14266f54091b0fe4bbed2a9b8684b93e31c644ac2c4f9054b52ac50f58598a9318a7aa1a3d44a8da4b12a404db6924a6e06b1)))
(br 100
(k 7 12 0x2c45884dd754d80acc3dc5f1ee6f9595d9f8b38c8a322c4b88b9face0214e58a5cf70a94aa8e1a93099a2d5224c548daa72c61a49c13a58a6e43332570b14e58c352b2d10b599465884ad46f71520e24a8faff4dac61a09b4d67ea380c0c4a8f922d173f8f91371722e5e2549792ab30fd9794f1352aa78584d52aa310a48d2ab38084d87f599f41d5522cca74acb44d93f4b93f3f87f99c3562f5)
(br 75
(br 140
(br 103
(k 7 11 0x8920c4865e958fd484b18d9dc2ced1a59f64bcd1485274cd161c4b924268a9c448faa395a4c4f858cce1af52ae7e8a49075714e4d9073310222553acbf4ba1069904d5390627a064220429e5689828812ce891d562bd1721732154962404689f440a0d4703)
(br 133
(k 5 7 0x9bacc5497b5f17226a5b485525984d1029a98d7b2f)
(k 7 12 0x2572d2cd0305f3290b0d2d6bd0834fa5e1072f5e92b28c24cbd318bd24d172f538a940cbd10d5191b17afb41a7d633317a1525989f24d725896c5e96653926ae08b8697b2f10e5890d3ed065ca7e66434fe25b2b13f490813b8ff4bd270d0937fc0d471504ec853e1fb4b0fda4c6d6611a9310e85688136969f818a4a6a6b2965b2b29accca682eaa689acbf44cc8431ac57b01)))
(br 150
(k 7 11 0x2c4a4acc4fc53cad4658aa43292b4fe0abd0bd5393f4cc93a67495893185a54519661664dcbc44a8e2a57c26e4222e96ff1122f5372f5392f28c3ee5e896789783bbfccfafa6d630d12a59875548a71524fac666224b129d9e2a4b10feb385bd41ad3e538b328c83a74a79485193451a0c319164d52795a9d9ed1)
(br 130
(k 6 9 0x8583f9fb2744af408d4facb2b4987142c8d81ae42352640c4dd4ebd67890af5eed112a26c7f5e84ad4f2767a16f5)
(br 125
(k 7 12 0x3f4f913eb91fa5c8933f61aa921a22418e66505faa77aa02bd0a2b3d33548f93464e8587aaa4d1075275ea6891280af5fa6b10b7a83fcc6205faa75ea547a9312164dc044cd27a0bd57a0ca9b86ac4808fd10d44a34d149886d053f27deaa3)
(br 77
(k 6 10 0x8d2c433d62f519e99a02406423fccf589eebd27e4547aa1b33978f50f558922bd67d9c588892747fac6060feb133dea099b3deab121a95a9c7ba66952925353512244d26fa46c057a4913a2f54ef9)
(k 7 12 0x2a4b92c44d53e54a0c3451aa32cc818d1434f519f035489f4ccf740c2f4f54f99f679a9014345251a4d48d80880a361ad11ee8089ac0567070b39799ef5a59ac4050db0846bdda2405ea7b19e5e897c54cf869032f602404cf6884d53f33405eb1b1ee454cf146f79a92116c8a99e8ea8d5208934546cf054db57251bdd1b2b))))))
(br 125
(br 81
(k 7 11 0x4554722b4d13f8aa66254d12a468c9c9f9274fb164634468cbc4a8b1869a2434d162cfe8e4645391b0d1522551ac57fcb43e92a3fc5f05f9fa7d1212f99a7e4a5475364e5f68a4c91854cfc9c9529f13e27e464bcb14099666f5)
(k 7 13 0x9519eb14d81be1af5202548a6cbe321bccf7eaf41ea95133319017eaf4a49497abe4df27538c52c4771a229a99c648d8092abd13a5892f62bd417b15489fa11b492f4274fd1952a58bd667274f9cc24e261277abe54e05d4f89f4989f13f7aa6ccb0d589fc0df0b314cf18a954d8cf4cd1311ab922a1271324e6b80af53e236f513e67af44292b2668119f477a88c92b335e9954e8b))
(br 130
(k 7 10 0x4585b1268b8184aa4d7a9f09d24cff458d13facc2558a315a213e890957c9372fb45263dccf3151981a8c28da22273f1a2f79883f93ebd8c89fc8d0b0d185c6dea42ccf19f1981a0c3dd724851929685bd44a94f85a2b2b1f27f1a25e9eb1b04acacf90fd95b45265ebdd4e115459193d4ff270d185c0d666f)
(br 70
(k 7 11 0x172a926c4da363fa0640cbd17ad120e2f5a26b16d5c92b2b06b80a6dee9f1012d8feb3262224cf86895a7d8a314cf6884fa242553f2b13ed1498c509f8a98a20d9f0d19e46c6b4fc0606a31663fd3e0bd4fc6c33d52404cf17a49ccd3e3f5668b97867aa44e9263facc22e2a9f8987fb1452e6a51e56cf12b27d123e9a2930c54053e455fe224439f45f4048367c0d4719)
(k 7 13 0x27c18d7a1d53eb10a97a89f13f2f5e8a717a9f35a2c1ea5ea9c9b07ea642f49e9d599362f54e8b97899166a7af459ac4fe2c458bd4bd0fd5365f0117b154fc6c8a91ba384be8f4b4ce5a29e52e5f0113e1fc9f54ccdeaa3035927010b64d917334f822e669f28d9f03)))))))
(br 84
(br 123
(br 100
(k 7 12 0x2ac838fd55946c53445684bcac8b6892b22c47aae1a932564590753df222c1b506388753e52aab8689f891a8e56839d48b6293121695917215688b68cb46292b22e1b0303b91721a68f9968378fe931217ca2c4c4fe90a5d5a4c5070de3e51f130fe48c558a0c59f83a9de5e95a4424c8f9f849cfc8f989b437927070de24c8b2465e3f861133a0b151ef92661b65e9592a56a5e1acb)
(br 85
(br 98
(k 6 8 0x4749acfc9a93565cc43f5965ebe42c50a5ec8c8e92b869494dd7a23a6f6583bc35461dcbd32c97889af4cb37be5fb412624fd317e93145523518a3a473127e4fac4db2d)
(k 7 10 0x1de823892a1dd13491253892f2627ca0e6f4a87744cb425a7ea26624b64a2c43692f2f25e6f23e1acb0612c44bc84592268986af4449f24fcf94989fa4c6f658f92257a4847c90d44a145f4bacb08aa1a6f48a42bd10d7c830be51e21a5ea2c5ebe4de93a09211f28523a932824952290af646b9))
(k 6 11 0x24cbd04865693242234d7035c8b94949b5e868a6c434d17e931858951c4d10ea7740d36c309b909124855abd048a625d3a867cdd2f37890c357a09637927211264a4de9156b2e5a97)))
(br 129
(br 100
(k 7 11 0x972cc59a4c4855a68a744ab14a5a42568ad1254ba0ed14e8f912156ace16147191470d8a89528d8a0ca6294d68c64f5071344eb0d0ba4ec95627f1a2147194362a43486966d158886951919258aa8d8aff)
(k 7 11 0xcf19e3facc43468c959ea31721ff156196624ab310eb9678b30b6448d149566cf51859c2c4f90e51c543451551b1428c96498cb47923247154f88dc55feb141c6426c956192325521658cb30c939488cb0ccb126b90ff5ca1c44856a4d195ca8e2a4851985826e1a12547a6e32465eabd58890ae525146658b132e5b0d11225689588ad928e221c3c8da40c857265c659e97))
(br 103
(k 6 8 0x10d1fe3a8bd8d8b32e51629c49ae42065e52cb2c6e42bd242cb4bc6412f8c9a2754b81d692c3136bd8d9192248ca522f48ca4e5eb92369f91b68b1516fb)
(k 7 10 0x24df65ea24f91ea5c9965ea5c3d5567da32344f54658664a741f6f56188b3ed72116933d593292627a9313d459b44658f91268b5c8b368cdd5603f9d45257a8b93cc4977d8d164c2c5188ccbd5628f3134428c7fa3bec28ec225aa368b267e28e510939fbec28f314fd46505294fd16ab4483792741093226cba0b25f2c5))))
(br 81
(br 126
(br 122
(k 6 8 0xcf10133da2c319e4a4cf2368bc05324c48bc04cf68afc488ab2fda2c514e62a02404c56889927e9395b97c0566c9)
(br 150
(k 6 10 0x30c0959990d7b97c33cf786be532bf32429d8617d7e678254854d656bf7bb448685597f0d9899233c86afd2217e225574713f214be93325a2c5)
(k 7 10 0xd1099869f24ac7cc4da2bf11949da2c513f22495a5d3e4847dcfd1623295a5da22fdf2b902891a8924c95bdc2565690846e1a856786d26a8524e02995f812e42cae0af75c9271f28540411b98bfc935fa443ed12488911f24767e939e52613e3d926bf42b458b49)))
(br 129
(k 7 11 0x12b30c33da209b918dab127e9bb44345632b82b144ae0a62ae43161a12362bfe56c922a315359184092268c8e4a485259b89ba7e913442029b95da28d1254ea0448e4a4fd2380a653624a9910d64aa268a3468a6c6489f489374954968b1656bf)
(br 150
(k 7 10 0x4a91224e9156b0c10a30a549ba430d4cafc4c55a2b48d86b2425c614692b93897226c96189b5880c28d2149d95cd446a4695a6d7ed10bf12258a7e56122bf0c21ce622448b8ab261a1cc2dc9c46c8ca3a6a1a47b91afc95a6244cf644d2b91b25a2c5)
(k 7 10 0x1415c92b0a23cc8d8aab12b62c143452b62afc2e60a08921ab14fb15561dc5c98b2b3459226280c8491a26d126e89c349a931628c54d5a32b5f868b14b94145c8869f28f1129f62aac869721232b4358a1363dc8d1318a9acada2bfa4a1425cab5c8b92b4d1434938d146cad920c995cd421ac99582aec92766b2b68a357e93))))
(br 94
(k 6 10 0x26c8d55a444bac428851558bf4c88d0d6bf48b144d91a27e13fb9d05fa46a25561ac46aac91a4a9b5fc0426c2565626e4b2d4b92525685a4c96a6d7ed1)
(k 7 12 0x12d34468b14c9192cb0489bdf281848c0d8a659214b868cb50309892e7f90b2d92ad20640d96648c968ac46489ab2c62b252a1bcc9315f22147ca5ac54faac2ad3e688324da42cbe952624d55af913685b45262acb149442c9b58cac9aa569f095c84e2254ad98be424e164db465a1c44a8e2679270b0713692a9b4048592d48d36d107f1153e64b0b49ab606bf)))))))))
(br 95
(br 104
(br 93
(br 78
(br 122
(k 7 10 0x8388d8b9cc8b98e6f18a469dc24cee09365d54fa3149b3c91741c44e2e9ba6d1a4f073214872882f9dc49a142ca1e5a1ac4d9c45946db43150a18a6110f629450e46a9c3884d9ccba41ccf136f93c89ba0e9321c4f92643cce5a1cc9493b9a9ac45ebe83be43bb3d1a91)
(br 101
(k 6 10 0x3c8fa67a6c22e31c1ce64b87b97c971257bb3d36810678c7353f4fa9f13b4fdee3dd9e0be8c9c60e4ba4c26b253ec9b9f71d4492e4dc91678cf7f831c660e87)
(br 129
(k 6 10 0x31cf77cd0c49b14315661fe8d2052e57cc57ba6ca1aaa9ba1c45c62cdd3618b2348c0462838a4d2243c1c4ee0e4ed595366e5152d5344bc5d3643843ceca8cddff19)
(br 150
(k 7 9 0x1dd172866284fb1626f71564090a13c62cfd27071124088ca050aa7112408774fcc24cc83b14b220e8553a1c2da2e51c9fcdc89bdd17b68409273712624e26f745c9e53a6c27e6e7b8c583a2e3dc8393e3e58e7149898a77130f785c94ee91)
(k 7 11 0x1de8e4bc8c9aa430705f97a0e25c2fcbdff191073dd3f2f883c8d317cc4c234c223cc52ccf23fc9138c949aa0e27c8753632538839cc7d1ee9b8e219e2fc4cfa912424d60e26c712cc3cb164a1e443a0e4b98f5918b258cbfd2646462a1e43a9c498c9858793258a3152546a44ef3b)))))
(br 70
(br 122
(k 7 11 0x1ec439465398442a4229d518789733d2343dfa0772ad450110725e8645cd6869f72948ae42452e1ec4a8d64da5d4620e41e529110735a1a615384bc3d172030759b249aa46227174dd4621d4e3e49b28c7b3c89b28ca7428a71ed22c5)
(br 129
(k 6 8 0x1ac919fe7107fd16a2b31721fc6b4890eab1378c8809ad22a3067518975a86f3dd172793318242a8c3dc9791ad6da4cc44ad5fe21ac125d229b)
(br 73
(k 7 10 0x6991a5f010e22e8cab92aa3298b4920e598f631dfe1ccc226c695a93125b0d315232520e858c58987dd1e362c7073de464bcf741e5af91ee20319838ca31c5a9f4b93d84ba7cb331c80a4a86ad5fe26c3ea8c3899e60a7d233b)
(k 7 12 0xfb1f76729e27ce6439ff015445387f9453e26ca2a1d66c51137c862a464a770c92698a21c7387860aac3ca1c53a44ee13150e7f6516a8920ec52cc254a33990e2869fd6e262ce9f0f1ee8592329f0f7d8ab10ea783be4d32d09b3189b598911cc39bfd3e09e7fa5c25d372798ea30ca202977facc1547fad4c61ad8ea734818ac148a7c21a9748a9cef3b))))
(br 62
(br 101
(k 5 9 0x21c932049b2520ab3513745d23a8a66fd5ca7c7e93e20e7b97d2633d36b1)
(br 122
(k 5 7 0x499564f9929107b1373097d2633d36b11922370bae9fa95)
(br 129
(k 5 7 0x2428e8fe62c1c99a0e2b2a69836d9b93b4ddff19)
(k 7 11 0x28e4bc8c90c1d0d1fe838690deff0e65f19062cfe631314791933869473de26267478c8c5324b54660e5f0f731519518953150e3153e588b9226b51721a56a4d1367ea24c514741df62d4c18c97d2612e6092b1912ac515151e363f6264bc60cde325f3bd2413f35316468e93526c82c2c30a52588a362a0b5d899470a32d66e83a3a7b1475abfe3251c77245130a38cae61b3b))))
(br 126
(br 66
(k 6 11 0xa32628724c21d0f7d9ee146029f14627c877d848a7d9eb512e498f6b912e59b2427e621eca71ea9f91966c513e4b92605f91a54933d9feb1)
(k 7 10 0x3292f25e34d256a9316248d171f7354dd335ab2c0d2556285f43d823ed0d5acb47a87b9687ba2e4fcb4ba0ee9307743a9c8baac7a912809313058a9f3288927c43b2c935aa44a3862cdcbe7c926315313ed0f3e65a1847da24b165847c5cac931a3933919339ac3dea95))
(br 134
(k 7 11 0x26c28f19499174dad428c5b1e53626d6218c7f5aa045a853cb582304b53f9031832d12681ad53640c564ab2d62a242e85d5383db2c935a83ca5a649753624c7b10ea712d3d4ca9f62a440bf0f4cd3e5a97210ea714e43922b52c4fe304658e625c932fac414e81a8962b98c8fb33c49ad44a50e40ae53628c1dd0ea721e14e9bd3e664489d9952d48a7d8a85)
(br 142
(k 7 11 0x971074ce8685a4c42d1e4d9744f9361749b20e6549ad46084d9756212629c9765d446585f49c056a812162e90b26caa40d723ed822065541cfb6290b5aa2441c49bed1223cfb8098a50c51b14fb60a544b98e26d0bb384bca432a0a5aa26864a45ad460e2d45aa3e0225e83d244fb2df60f6a327696a7d8a91)
(k 7 13 0x4d92211ea19f671073a19561cc914f9852a216650e69526d620e68510b215264bac4498a1a5c9f29d0eb5085438690b1a39cc877da547d8a74284b9f3432ccfb5aa6c9a112b11f2a712243d82711221f221e1f4323c83bed2a13f073ed6b350479eccf588a74382faac98a9d230b2622d5f21f63cac51245d820f2b167a6cba27c9b0c24da5426e7b4fa444d8694a9358b2d)))))))
(br 99
(br 129
(br 98
(k 7 9 0x42cde4de4653c60cad3749a8c41c731f43e8e66d49ac41c4da4490b478fe24a1be56f72770b24a8ba5e6b5189da3496cbd3721a4ee322464aff49a944692b1f291cdc2fc1cfa50ce650d174bc224de3b9263fcdc4991746a0299d3d4aab)
(k 7 12 0x2745893b2914af7156294cb1ae52295ee12eb115626e7d64a949da89fc494d612325a3c83d54b350ca1a562ad2b4ee0e4ad3b9ba4e5206b9295195a949da56a37ba348392e32d4a15665a94874e93747499a6e9590e9d80c6480a5621c47a86a510eb3929438b8a3266a1a9449cadee21c2750ea511b52a4c5554343aac4988f1f53a44a8c4e89d4696a44ace6f0b))
(br 75
(br 128
(k 5 10 0x3ec13b193f533359193f6568da4c3f4d68dbd424c7da1c7da056a0da4ec654acb)
(k 7 11 0x7a9acfb2367d9fc3d92d34927190e67a8438e72b46d26fd086cecf61f72d588469ac469ecb1275ea13b1913b96a1a1ad3b6928c1ccff9295b1ae768d4989524438a94126715290e9d65ccc2759224ccb3ed6a2b68da7695a4d1a1ed3b32cfb0a54ea5a711268da188d0c238a9446ad45285a8c33b46a9c448c2196a538a766b29))
(br 156
(br 101
(k 6 8 0x42c39a9cb512a24cda24c7ea54e613efb3eac443a163f85597c87464ee4fcff7da74276322442590e3b9f66d0ee112a731a7616a5)
(br 122
(k 7 10 0x46cc28d2740c236a949d3f89129c46e7e9d46ca5010ab28d2a2ac9f8939ba8d2226e8d0393687d192aa9b4c35d4b54a1f646aac97a6e9fa8c97a8e9facd3b0b0f25552d5292d2952244d1b1379fca43c91b30be51ac5)
(br 73
(k 7 12 0x10b3f5190b1368c63f98a51d3f398c5488554db0b0db193154a4b2324ee26162fd31432c2d0e488b12ace62367f4641ad3b97a36c5059369194ecc248c2d4a770a58c9fa13a60c644c65a9113b4b6569ba26a585825a5936a9496a445552d95a267362a8c252ab42e26182a32d6761134e8da591f23fe4a4952310b92d7d199d9854a49489a4b234b47ca4b374892b3fc92a56f713b7bc4ce68d)
(k 7 10 0x3ec7b8a3629cc3f9ee28e16112a362a94528a5859ee2454e224792458a14a6d5892924621ca587b14f70b2408da43889a8d230b96830b14418e65293ab10a54eacc7b83da44a58587b62a8c2352239a9e7677))))
(br 57
(br 174
(k 7 11 0x9a8ab46c1c5292aa70933f44d67665a9d2a113469a43fcb4495139d9355465693126cb52bdc25691bf52b0124a51e5a918fe1972b4c5fab11621b54a294a728c5194a28e6d2961f2d348a548c5194f3b3b91311a14a5b51cac9da56ff2d22ad1b07499eac5)
(br 192
(k 6 9 0x19630a5489147969513f9fab1119998659f6a52566b0112dad852c3450d4a4acb452a367612ab129596f704ce330744d267a88cc3487a0f1d9d89ad0d4f4fc53cec87d1e5ac5)
(k 7 13 0x62a948ea1aa709da54895388f11e4abed62096b12aca562cb418b0f55bd495a8e9f8c59d8948a1cee6a8ccb453c3458bf441e5ac5b4883a2650e4a8cd348cc34fd3084967644c1f89a278972ba38326572535a944958aab46a4c224955387ea544660e935882065b354654acb)))
(br 48
(br 174
(k 7 12 0x274b11ee496164958aa50c518ab35288d1ed4e3dc48c2c46922c5519a47c84ac98a86a7aaea323416ca1559aca43e889a4a71125358f68d2267f52bdc2bea592c2e769311b8084f94b1b62836c9616f513a3f4494db0b5884e92536c2d4acb)
(k 7 11 0x294a714f4d1fe4650e89892aac2764a3f47fa36a32b2321f259a764a89c2eca515252324666a294b392a748594312252c2e4a8cd344dd1a8cc3676931624ec52c2d2629441a9e9d59bd45387d12a6d58891bf5194e84869b0b29a86c654acb))
(k 7 11 0x5194e1a58a950933c8da24cfab12162ae8e40893246cb3ea742353594826e59368fe931354eb2dee50c275964ad26f724a89a574713a7b89d65cde1611e3f8ee34cb4f51fe0fa49123369a4599ba4d8aa514e24d1a4dcfe8094750c558f64999737858a51a452bd49ba4d8a91))))))
(br 96
(br 129
(k 7 12 0x127293dc3584367693949071470d6790d7b8979ac4dd264b9570d80a344b5ea436524de02485012530d7ba6c26f4d8082770749a9441a74a367c649f9198b823536559661f5469d12243a4e6e7bc2c20e6d4987b89b1bc939ba35462448d11a9b19e4687aa1a8cc6d373ba4c3ba6e4b5558b9ee835284dd069d07383a248c9375186799a3556c5)
(br 123
(k 7 10 0x25c43502a70469cd362430d4ba944b895a36baa31353141f66a46c4c3f98a46c367677095cd4234cf9aced0b528a704d46a94f612baaa0acf0aacacd68698a8d4da144ed1a52c3f91a4dc350b94889a6d0b07d9aa1a82cee421fb4b1353887d0b3cd6026b46cec1ae0211b1339a6e461f42d66a9d2da8585a93c30be45f9aa34468ab96d379ac348296a555052f9497cbf65693)
(br 75
(k 7 11 0x435029b21a7b12d409272b14a7a9266309b4288127dea1ad2b3ed269d14a4ae6a4d886a86a5538f94ec95a0f3549ca4b38f59f92d9591b4ac4dd678692d95a6ebe2744eece9bc3416eaeb39f29dcae6a13af51264dbedfa136811023e8719da4c5293a778cb3c436be24c9d2770d9a89d8c852e2e8da46f513a937e859936851f68da4c868ff5363241cb32570d9aced1b01)
(br 81
(k 7 10 0x91236029487ac6e1737097b16ae51c629de7e4a496b147aa370b9b984948f5858a718a7ac5c9622f0b4a54789842d02a79d83ec647ccb42965af520251d8a2e54f3b30d2c67a162958a4051909bcb54ac53b88cd1c628bf374986293785cb5eb391134fe8e102a74062e73)
(k 7 11 0x2950b3f29652c617a8a726d0b1714a558b31065995677a3851d01559dc4dace6e53885296f58b8628a514b57679dc256c52033b7fa9c4354e8089d405eb1739c6c539662949d2d8a519e6288599e62a94b739968a51fa4c616a714acf3144d4c542d4a205664e5569d7a89f06b4ea16a50869fd4e7b09f4eacd0b0f)))))
(br 90
(br 129
(br 133
(k 6 8 0x4e8ff252033f1594e848a4cb343cdc80c5c20c9328c4ec6f4794d1439dcb4d6a511a24d1225a6b52a6e4af7)
(k 7 10 0x20ecf24a86bdc8691b499551457ba949735c042945291a43a741ad1a93948a512ecb242958348da25cd68d92a4def4309792892da562435251633745e524dcaac5e0208da2a9323404998da1b46bb386baa84bd64a53fe87252b294a9b0d7ba6c8394a20e6b26d2e24652c5d074e90745c24e0f1d8093b2b6970871029d0d6939dc1d9f19))
(br 75
(br 101
(k 6 8 0xfd26c24e5248cfb808937b8810e638cd4fd67cfc80a660f652a6dee67cac206661373353886a94818084b26def17)
(br 73
(k 6 11 0x9a891ee6920411bb9c35430befb9f9667f039a249a224da24a6b46c94bec9d8bf2b34a341f66d5888317c7d40831a57332ce13656cf34c64428f73e92246c9fbed2b44817cff7bcacd2fd)
(br 94
(k 6 9 0x1ed2b04ae771941b3c1ae029119e59bfc21b174ad4e3ed623ed9e1029ac5cff809cc4493a24a259f6895884d5f689236024341a4634491b2510a3e86946cadee9b)
(k 7 13 0x12910d9bb3c9d936f710d8ba5627e4b21efb5894317c0fd4d6aa8d50e564ae1a9b7b92b3ed9e21b674ac9fa56475f651d5186ac450c8d92a56256a32361af712b8cb3e7669236359f60fd80c6c31cacfb2f90133d0e2334d0fb9aa868ccb429d1a2ccff0d9d8632cc3f5627b7f92b43446a1af71fa86c053685))))
(br 66
(br 123
(k 6 10 0x358f6a70b24052b3592b406aa1ae1aa524689a024a53f86a6c225062354e234fd498a54dae415596a1a8311a3fa4d4a1ed3ecf27648e02485354a43fc362620a9aa5b5b135449a656a3)
(k 7 10 0x33d074fc529371722e4dd173f95719e9f0fd436029b3382f656464fd39d9c808cf95d5491a9a67a770d53c6c19f5596a1a1f63f4f6cf4f87b23489a1acf53c3c80a6e44c52a245e9fa86c062e2323f6576720233e575525212934a6e4667c354ea3))
(br 57
(k 6 7 0x1471969fc1c5ec5c89880af62ea312645ccf5ec6c4ed4e13ecf13a33d12a75e8cf19e9d09167a9d970f)
(k 7 12 0x67023d9e9d658f94946d125859fa5b49bdc5e99606992bdd267f27614ebd14e67b2e1e42ccf24c679267d2e46792629c4eea27ea1737449a54628a3fa94529ec528cf4eb2c4d6563f413af9a28d28d9190d9487f33c34a34b992a4dee4f13614ecb87848936bd1378da4c9fb2cfe42ccf26e932269b99e4daf54739)))))
(br 81
(br 123
(br 129
(k 7 11 0xc904e9be469b42c0debd06f9ba34c9a2a5ac511a247554d98b010a6a4695a766b46813a5e9ae476712b5b4da4ed55361725293b5526e294cfa7a3e16224911234a86f48af44cd4f4de169d84dcde468d0892365648a958b251364dd5f316770d)
(br 66
(br 149
(k 7 10 0x123095aa9499b9f4a50a22c89a324d21a53714b55436a28d25a8288d1a646556a222e2bc8c9baaa4365acf9aa6c5760a27e226b69b05faaa965b0b0de1ec6fa3a6a17d26649655555d54646fd2aa33c399be5a1ed925644d8e65126a6932646c5)
(k 6 8 0x1171fa628d618b5b0c63dd5537231174d83f9379a98b0f9dc342f66a328f24ec96a6c9b8adcfe5b0b988469ec96a6e1a0a2469933109fc2cde64cb456cc93dc8d8b13))
(br 75
(k 6 9 0x1015ed6ca88469844354a552449baf66b3b1374fd179692345d7a9b10d9d9375e81a51b3b2772d2462da6ebd9a89acb43eaa226e919aaf53611ac924c4686b4885f3caf5fb2b)
(br 57
(k 6 9 0x1235ea6c92acf3b0bd9189acec4dcb447af416e5a48d7ac592d6c3e92d628b5cb53623486a63350f6575313193ec59dc4c9a9fa62831cd4fd49895294d24149a9fa62c8d7b2b)
(k 7 10 0x9d29462a5418b3b42d4a7712b42d4a5ca4c9b8c5968959f435a6cc591af4a6a1a2b67b42c29452b16b6204a54a96e5a24689cec469fb2b2270b4981eccf62cb4359133e98b235e89a9fb2b42c899352570b21695b154b2d0952766a256694683ea541a656a5858529dc4ad1a6962cec3598a18b2b3eaf6ba61)))))
(br 135
(k 6 7 0xcf42c34b144c54e8591913b314359e1cc95246852469162af445cf648d3a11ab326b31858c948d8a48d9ef5)
(br 159
(k 7 13 0x7b215121f6892729d1866122e9ba165a2757a4dd264dc42c5deb0b117a78e62f536226ce1f68545c434b342cdc49a5cbf010773087742913564489362fc75232166e5252d25a5ece44f8f637992858bb1489848af41a536859b88326d2ecf)
(br 153
(k 6 8 0x59c59d4e4bcbc95893325231b8972152b2b2648633d647674d895af4f512691a14972fcdc4dcc9a685ec0446b252e06b2f8694daf44d8be4bbd64717)
(k 7 10 0x1174dc33c67af68e1230109f24d22c50c57a9866f5d0cfa392b8b84dd9c62aba7a97c648bd348c91a58a3f8694dd466e8504dcbc4dcde029709119285226026290b9b99e12b5392f2f0915e897485eb371660b39abd4234d2bd8089130d8b17a891726ec533df34b)))))
(br 101
(k 6 10 0x3fcc9125a18a6cc61625692da53125c39c1e6a810fd3e931262cf4dac424a4959f5f4d8671254ad068398c969c66a1ac772575b08f92c0e16a5)
(br 77
(k 6 10 0x1134ac3149e2864f9288b92c9ab3e56a5019f2b528dcfd46a14b4889a4b654c54a932466792b143314a325b48a2c8d1a12a62cad2596af42964a4852355495cb4962aa62c051b03)
(k 7 11 0x3eac49a8aab3e16276cf62a94226a58590b14a59038a964ac59d9dc3984ad9f350d68d067d56570b52a143e92524b43048cee4ac512d5552b2464b0b52c0c42e623593b45c44a7d8a4ec53c4d0a8184494ec509f929ad7ac30f989829481a451a6b92852c94898910819ad1aa592d0c12535a347f1227f9c54b359d9250a592a340c22ca342d92e7152cd4fd9589ba061fe261fd0392a961693))))))))
(br 128
(br 99
(br 102
(k 5 8 0x14b0313acb2f4254b54999627d7afd1f627ecb40eab0b22a36a4223d5a4ea1624dfac9)
(br 47
(br 94
(k 6 8 0x41a744ea5416a309ed5e990fd1fcd3308ff7da2415e4fc0da620d8a42cc58990b1f63ed0b3db167e91)
(br 122
(k 6 8 0x315226d14a166b14abf425cf21fd0b2cc6b64862cdd4148ab42ae8e858ab9a96226ac5505222cd029d)
(br 101
(k 6 9 0x1193f49fa7c4ccd67da741029d2b4c21354e8977ecfdf68909d7d923123869f73f3fa162d43dab5a691036c7499a7e9daa81c6829d07f36ab66227e7f86886cfdf699)
(k 7 12 0x6d4a8ff4bac4568b22ed1b868b1295f6891193f5823f55d25cf22ccda992166990b22a9cc6c9fa6ebb62a4413ebb18aab99a562ec69cadee55d330d6629675b13535d3e2e274226174d16a529194d50b4e852a6a913255a6b2cc146a527d22c50bb2acfe6989162c366f030735887f032ce5fa166869855a7b4c8559fd0b34c216ad3db152218aa32cc1fe6262aad3aaf))))
(br 146
(br 87
(k 6 9 0x1c452871498791c4f6c520ed30f24e9314344aa323cb14dab110d3f8b3388cb13a7120e7f42eaa48d076988f28eb38ca645693ac9)
(k 7 13 0x3d50342c4de0719206c513f2332f6589d7a8a6cbd3781d8c4344cb16067a923465974f095c6596ff206919378589bc0cbd628499c41c46d1ad26c526ed307134cc59193517ac534e6e4bb190d24735206d31230d6a58186d5eb169e2f4cb7fa4495a5e9f88590b489a7378192f6590b0f71934dea87246ad90d95923257071572f8192f41dea15a8925e69ac5960c52896a910fe698fb8c8fb5aa257a73))
(br 168
(br 72
(k 7 10 0x1b41a9ea9d0d6ad3ec8197a19662478578bba7c8c40e365dcde1a7d9fc439f70b246839034482652ead3c9334dd1d1132b1972347b4c28a065794a21c7a9ec40cf55da955a24c359f65dcd53a3d50324c819e43c9a4da03da0e7e479457ac5)
(k 7 11 0x479266d1357a8cafd10e21c8f7a830a3d5ead15e9d21a3693a5e85991e86c0c9311e86b2d4a21a9316686c0c869f6cb4392b48c32ce43693b0307f368714ec54328714e97a2cd5a869855e9917a4e8cb0ab030cb4e8cb13b038e8cb7e89340e1b4f13a86bfd4a14a5aa4c47899c5eaa989f6cb22e434c303438fd196b50ab818fb65ab44c5564acfb538fb5aaf4e689))
(br 36
(br 179
(k 7 9 0x2f4873d44bd37a4c742ee5e9bd348ca524dd224754d43c2c14e8912358a54e612a4ebd4cb438952755efd22a5e89bac491a6ead2f69a25dfa25c60a54891fe21e6e9186b4c23ab149849abc46555609cd2a52532262a49448eb045e9ed22c5)
(br 190
(k 6 10 0x12e792043f4ad658fd435265ea241b56240898b24814e89cbf532af1323ecb3569553ed3a12b49a244ad26992569d7e94724c9d85840e6eb11f69969a1c7d879699391063b8f660d258a91)
(k 7 12 0x4de9ab33ed552624dd3f8e9374669a47537aac2c4c53a4bd37174aad1c9786b2ce6e2ce56933250e03d966919dd33395783ed629512b49a24e6fd1969c90d3f4a3a46ad9888ea735710f4f1317ed1e5623a1267986a447e96a879bb4c23ab1498af11d4c4a3d2582734a9321ec934351527ea4c7522c5)))
(br 179
(br 14
(k 7 14 0x2544b93a811464e976ff034a5c65a64f61b49d4096946481a8c9d2d512a50b14b8c14a8fb34d0248d0314acb16abd449cc4a86119c631dc309ed32af0d6658775da567d87aa066b13a4dd39a6c6d2b3ec97aee321772f12f5dc6d2b7e84eb049962895265a640ccb85a1c7d93726e87858a51cc5e90e830af9fa527b10e819eabb628b11846b224436825aca5a691)
(k 7 12 0x7b23281206175397aa941ed8a69a440c581a8c7aaec7eb2d4a32c2f5063db14d348d3c4a93a13acb528c534d22ff099af5f634c44af6561fa891a691659cc246368590b34e062327e98a69c6dea4ad333f50b34d96870fd34d960874a87b48b1636af))
(k 7 11 0x973fc9b87f2069f0313af51fe22471464fda7b2c294e24086d14a56b2c3ed315392e55af512730e64ad4f1325295a4ecde06275ea55d4f4bd968713a408650fe6d1a6614cabc658ee2acbb3f9f68583dabc4d53af526f0307391a2a3daf58a304891ac659039ba3da691)))))))
(br 129
(br 123
(br 98
(k 7 10 0x454246b213a9921a915289d2466b250a53042bca3649835b9ac5c959699d89d20e6794a9110a4186b48b069614a37a5485aac745d8c95184d546c913a4292a46b04e6234b108d9ab255e2c44291ac14d94906b5ec943595b352b29aaa2a4c752323)
(br 105
(k 6 10 0x13512547849b3c33e1b25a789724c4b9272510249c86cf3b094a6aad26cd652d418686796d4f1cc226d29b47cac306522d4a6a4c53523359281ad2260cd643371762442466aad3585ca3c5cd553723)
(br 154
(k 7 11 0x2beb7a962b66e913244695e19f255a85d844a35375b91a822449b9ba3c1dc811cc9b22ec34e8c35a82ed5e51a343b8a31ad1a3fa75921b49d2355d25c318734851a235366b60d54998679831d4969e3054195895b066f0d)
(k 7 12 0x64a8c4793b86abc909212aeaa869554349dc84aac8c9ba462745a93a9325d0d5567725358c90a3258af558a3485768f1564857624737325466b24295c36a28d1225e90208966c8c1236f91d451e204954751713a5ac8c475174082d6669dc754a20646b9066c8d3b35b06aa13b8e88992d3d2b4de1a9b))))
(br 131
(br 98
(k 5 8 0x23495a4cdac91369110a468fe64922bb06d95a6a9bb4c4750a0be9dcd51ac1)
(br 89
(k 6 9 0x48c1fc90a357623446b259b510d65d8bb4d8fe4ecbb678874ec9b304af276bb46cd4918b52ee6e26c5b16a6b1fc21ecebb0a55ab3e7719)
(br 71
(k 7 11 0x3f92c3faac49a6c439364d45cc652a2e44d974ad23502bb0e65d9253589d8e74b2e49da4ab6899a966baaa366a26f250da2b5025ecee321726d26abd11a3697b254dad44d8358b6ad2ceb595861ab4b59bb4c69899a353626cd309b40d4572cd)
(k 7 13 0x2ec0739da4d6a24d5e5dc6451656d30955d846a655e66846ccd3f6089b1124d9b444a056a254991369d2769a89d649123f13a33512c308d5796a2d443936bb4e99a812cd544e91a15a4ea1c9f11a9b4088d0ab26eaa6d60925515552da9b13748e8214a43aaa6d15a812f6771919e46cd56a14a2253e55a344cd3baaa6d9a11a5ea643697ab1094a452624cbd4bab5a66b))))
(br 139
(br 102
(k 6 10 0x5453f247412834f04796657cd3a6c8d134906b0da4a9fc8123e469f8c314a449ac8595b4da06675515f1129b1fd0b34e9b37)
(br 179
(k 6 9 0x34ccb56c65ccc4763225da66b14a598a3609a6294c94bc2c08135d3d462051e14a630a53b9024b4b852a42489dc489bd5e26f0b2831934d0ebb)
(k 7 12 0x15e9911e5da442ec2be6b5b4798b1504c9035b4788d2d49daaa5c2ed32b30874e857b151ac10d38a92e27440a5c99b06aa4656628ac90bb4893657c8c4191ac1629245a9823053a26c369035b0b94d95ad3358b52aac15988d4fca7d149134c8caaa1373546b058a5f16626c4e91ac9628c56989109152a044494a53c9b112529ad1a4ed54245028f22a52b149bacd7751)))
(br 155
(br 134
(k 7 10 0x6b2acb51929b0a6a44469857751122276932de4d8a3319ad822c6915dcd464877295220ee91d24246bb2914648cd582c50935895a122932c49b1626b2ed2e1220d6914bab4a089348ac49f26e4627c9b13f3511a5aa4d82d3)
(br 98
(k 5 6 0xc924a9a94a910ad48b4cae8518ee9d14648a366ac1)
(br 89
(k 5 6 0x8d112cd16b3524a2b4bd9a821d1abba6c6424acd4496b0b)
(k 7 11 0xbb28e9b190b5a28a3a6c2cd311a2d5219aa16668cd69d549185aa5ebe5049197b25536322b2a2a9a892d616056d351260a4c568ad3697a97698b534c2453e5ea5c56a9a66a940ee9d9ab06f20c28d136a0a7442d3546ad49ab042428d1925ca6ebe85b34d3aa9ac91897137234893510226cda2457b255a8ad29a890ad5d8574dc8da60bd17ad392a259a8f))))
(k 7 10 0x334234c5608a5669dc2cd5585a6a8716a59d1e4d61a970d64d89b6685263635b14cd15e484915da162bc48aed8b673b90b2a29ad050e43424b0b5993586dccab8932be6b4693685cac57d7685d9d2f2f)))))
(br 94
(br 105
(br 139
(k 7 10 0x2d47f18a5ca342352e5aa2462862a6cfe3587f18a9b83891136519acb11624c99a7f989315350d44dac25d021ac7f41c974553216b0d449340fe35a44b11364fa269a2243fc344db14519574d9ae46fd)
(br 131
(k 6 8 0x4dcc4336668f08f3d8973588ad25410c557cd6676715b57a6e2c491abe6663085b584896b253351f2b)
(br 123
(k 6 8 0x11225e3a90cdc4b88925e4a0d68d90ccc4d83b9acc5ad829873ad9ec25ca3ad9aecf230979d8c51ac8924a2161acfb58890d662c8dfa1ac4c9031525c5c9224d8d2cf2251f2b)
(k 7 10 0x1ac9b0fb3bc6c28cce25d1f2b0893193e4c44da248f0a323cce2263767a386b0b3d36631b22a4488c9b52667cecee0c66b266fb4bbfc23d2233d6a33d4611ecf958891126d4f848ac49b1321ecc266a8c44a7cce244b10cf24d229f05148932a33b88918cfd27c48d323f5621fb2b5c9353f5126b0f64d885244993586b26d128f10246885588cd3f5122568d936fd48c352f37))))
(br 87
(br 92
(k 5 8 0x18cda8bc2c0ca937e86d24ca74dc8c9786d1ee9624440c8d268d0f54690d4dd0519)
(k 7 12 0x7e82c8ee8d11791a6e6247a74569072ca4c41e7e4348f1662e7f0d23d8a59a51e9f86f1ec4d8f53dc8ca220c7b0ee4d9eb2346827849cfe2a30a7491a2ef5a0b143f51951919498fd3d91527493478651863da341fcfd3d937231fa8b8594ed06620fe46d2c4dc8e1a0ee8598c3b8de8d0c29359a64b4a16263237e8698c8912158ab1))
(br 102
(k 6 10 0x51895a2e6b24d361ee93a0a143dc4867e9728d368119e33cce26cab7b89b4ba3427dfa11aa38fd9b99d3613786a6dee1b4b557c9f93faba662356a9b2665ac2c59839cbd6afd4b886a5c46accfe89)
(br 90
(k 7 10 0x10619e7b519ee4b90d165173f87f10a3fa8c8abdd36991ee2ccfe42c7f234409fe9a98d2e3dc4fcc6970289ad2e8d031cbd3f4bbed3613653a2f1b0fd3fe5612d0d1fa9abee7e8ba5ce68909b3993f45cfe1ac9b1fdee13624d2f2f1fd1291)
(k 7 11 0x5444b9373ee7e5f07f3683f9b67248d0a9b08db3e8ec31231f612f2f98995194c9172baa6cdd1942ae4157238ba6e25e5e0cf24e7e8dcdc3146b91c5c97a082f86b33ece5946a443591e328994698a3f4c51353f442b15326524625e6a1646b48a366e10ac50cf48d0a3162a9b2e4235564a9154dd8a91a0895a344d861a34912266a225fa6b1368f11548b153af7)))))
(br 89
(br 87
(br 100
(k 6 11 0x33436a647e90b3f59a3161aa5052d1e499b4796295721d170c3073fab430a2a668ee2ed0e2ed2e26eae2edfe296931fcbb8387f27ebb2965dc362e8d)
(k 7 10 0x48ca598c3b8e3193f455e561233b92e968da350b055d0756c64c29314b8388d8b8794647fa364211b2f7eaec1852641c858ffaa8618ca1d2a42cfd4653228f1b14d97a569ad5c4ee0e8b8ff8dd540fea3ab8a6d1d178d9174bd3f5dc8c5a84358a493362e16b3583d2d1ac1))
(br 93
(k 7 12 0x4352f2f21a66a0f3f27e2b4b53f44ba366e2360e294ee484b513497a2e544c59bc3497a6efd1363fd0e60a350a11b511372832f44bf59b4921643886d065e314977f90d0d27b26a274ad8c98aff9b84695b190c962cfc3c91a8c88d3f96b3583cec4c84d6433f48e0e26b4b0c966cfe2ef5)
(k 7 11 0x33a144d8852548d43b04295fa64b340c635a4d1209a852550d1ea4da747abf44d4d28d608f516a64d443d67f0b08d6489344bf59a9719a097469a48699285b36764344ca6c52bf443549528fd64b350a18266cbc4693f4c982246c966c5deaa3)))
(br 79
(br 105
(k 7 11 0x25c67b34bb12e669774918a9a92310e4dd5c5196a48cee1a8518a868c16684f11b4910a66d5d3693242f513b26e1a9087311a9b486462144296c60b34609cc42a6e56f707dc55199d8f755ccb918932ee6e0cd9ba4ccb9094b26eab997232ae55d2733091299234a923485833b86bfc8da5653d7614e4f1769729695bdc8d8cd1cc879593757428b12459717)
(br 123
(k 7 10 0x972ec235827330ccd1765548691ac111a9d122bb9a84ec5448c8c488c139cad8b3b19a28e563f448b14f64d8c51768d1622358273334918c146a6e922eccf28c4850d5da344c50d67a6c918cf28e3a3047fa453786b1676851822eccf388953049da26bb091435219da566b468a48cdabcac86a622ecbe4c59b137e8b5cfc3588d336621219dc4e1b5f08d609311830d66d5d3693)
(br 93
(k 7 16 0x972422367f071234fc8f146c53ee3a1f69b122c58689713248cdd177e8629cc6f10e9913238b051a6687fa5d074984399b4b45c89a37371514889162cfcef4907fa763209d236ceff4dc8e91a2353b079a87fa6f3513748b161b3b13a41d174d88ba7632224a2a44b94cdfacb13f2df130917e99a2453b219b9334860e0ba912349d145629fa3f44b94a8d99d9c2944ecd5235112a60b362ef5)
(k 7 12 0x7713b429ea499fea71fa4d91a3598a3148d26e1b5745c3f46791a4dc350ab513611ac1225facd21a3590d1ad35468236426b3ee320b98c86b46a4d6a668499871b13755cabcc4306af0d49cac24e7efb32dfa9709d8c9372758a7e82951267bf4cd4282763262d5c4d5193f65e5dd577fa5c3066a304b98c98a7ecdd2646c62a33574fc7e93f9acdc3058a35c5deaa3))))
(br 74
(br 139
(br 102
(k 4 4 0x8517623582af11e32662f5)
(k 7 11 0x31448bf43992e51b04568439b491588fd42d2b53b4c21a8148c92bb1a6558fd5394614ed312b69a8eae18a3dbdc4394ed30873baec4c8c529ad3aba8ece850a693b316081dc7b14a732792f675dbd434e1a246776284d6ba34d5a4e83fd751b310a0cadfa48d3648da70d246428c19cb14be0e229d1a8c8a330d8a505577e8a769cac48dfa698a548d8b1b046b04a51daeeceaf))
(br 149
(k 7 11 0x3b88524d4e21a854b846a4d46c112e859facd1265393a09babc8d4606151cec3254685628611cc9d126cd19b497ebdc5888518cfd5388c91ac1498812c433676630a728e46264a73b92c6f07326ccd91982937ba0ed311a69a3a668a77e83de6b5d334214cda09417bbf66234c69c94cd478f72aea0a6c9aa34a0bf4d3868872948e9faa0a32b123a28a3246b058aaf)
(br 134
(k 7 11 0x9f9ee3dd269b07ba4d72cd27626c518a728def3b6083f922770beb3a15773510a504c99d88d608489dc60a1576c51ee4b91b1224c97c44922bb0513bb06925249b9414a5ee9366bf425e661de46136b3ccdee2ed3b0a329c874284f17c8729d27670f729e765d84994f3b30c878d9de6ed306d4698a2ac811fa651565d936790a7a6a364621d4da0890cec5d937237f87e98a559373314b98c4deeaf)
(k 7 12 0xf791cd47ba0f331825d95e8e9fa66cfc20f334dcc628cbb2be7e15f3f668cd3dcd31263f54e4edeea31199da36af13a669373ddfabbb3964246d342c3197683a6e4edef35ae84d976f7274c90af60a369a2e50b34c85b259a4dc4de8e2be46f77ecc43d576216267191a74b83abc34e0ef59289baecf71fe244b97bb4e760f6fd34d9a8f))))
(br 134
(br 59
(br 105
(k 6 9 0x13b157359961626930456b3c2464a90bde76ff0bba783fc8c60ce45c95a60cd6962459695c5c5c98204b2ee76b9126c1538792343f8d28929624d2e5da455a24c5ca5c3c8da3290a5da456337)
(br 126
(k 6 9 0x11a296927329695bdc9708952b3414a91112c11824b94a61a6692a319612f0cb3752a44536368b94b97a2692bb176918b129cf795853663231624cd0636af)
(k 7 10 0x42a64c97b92f5d982a314b578a4992a514a915d93b60852aec9bb342ed4a91266a27f097af956123495d92b192618f74b46c8d9567f2ed5e8d26e648a4a94f713248a8d8211ac1236958f79da444786d5291ac957845c43cbece11a498f66094b3b9ba4576c5)))
(br 105
(k 5 9 0x2cf3b26632c6995bdc91834c8c49834a4ca79dc6ece1626995cdc26ca7ab87f2ed5e25d9717)
(k 7 12 0x8532c51aec5ca26af1266595e3de26b50ad32676658a745d7614667cec9327ecb5a8f745d5e196f7176518568e6935a99657cfc5cd5f17a89fc4ecd20fe52dee4ba4d6a4ec4b9ee935d85cd3497c843d92e2763dd7cdac957a342e4994294f26aa0cfcc945d762ae3dd2665ae59a5a4a323417d0a36ae55e9b)))
(br 122
(k 4 6 0x2756715a46885d753b3123c5193acd)
(br 101
(k 6 10 0x14e23e32274b94d93385abc6684da749713a779abdc4e96a0ee9d2d4c623e324fe162753626d9abb09929cd626497aa8aa9b4cd2b662d3)
(k 7 12 0x1646b0d663466ce1aea2a311a1ad46b52ce98aaad333447576668a7468a52d4cd5182354a0d63da455abb16256b4ccd3bd245c8b113669ae6ba0da5dae51a4e87f2350b0fed30fe69c54bb5687f668a52d47f0bbb3a34aa885a0c8aa6cbe1c4419768db3a744db34b211abb3351eaf))))))))))
(br 134
(br 88
(br 105
(br 123
(br 157
(k 7 12 0x3696a9b2949593720e06910da9520689262ff182a6a2a30497208cb2949318e4fbfe6261095609124b89f0f236982933e8c14c522305157f9dc98a2a0f3212446d4b90352ae4137909dd2b4b8bd4d93726e812953ecf)
(k 6 10 0x9b0a594a5b4b0c7948b99094d8785d997318bd0ca584f8ef035d99640d37370974d82fa4c9b65ccc4992ea0852a0c9f25c8ea82932f8a0a6e93a78493f465d552d504e650448902368f2b933d372b))
(br 103
(k 6 10 0x95a06870ee42a9c4ecbb81957959fe0851b5295c9dc54572bd9ba5c9697a9b0852047d2949b10a40a1e5e2ec5d9f4a526e6e9f)
(br 138
(k 6 11 0x295065ca049f25c31a564fa9c4494ac71033698e1966d2d4c7979495366621e570712e27c5ca5c9b918b952c5c498815a91727e663ec43a958eff)
(br 153
(k 7 10 0x2bc31a9c871964aaec5ea5c53e5a20e933fc4b92b23208a541c57c8e3231c9f0ca931267fa5427e5b2513e4992ebd98984538a543852a1ca6a5e5e25ea6a94a0a9a931265ea6c87838c77fbec488f21b55e24596428429ec9321c974a89126c1e60e9325d7ab9)
(k 7 10 0x4dc4994a7f8a58bcc4245373bc8c24d8f0720e12148c0e6e136cb8b8cb26e90a1e653ed3e247170fa4b9262072348cdceebb1379883fa549726e0e081d0c9707ac84d9830318298cbc60a630f10331e8640cc79b9572075195c1d261b49da56c718487a0efb2e54a196ad4dc9509529caf32e2e40e6e771378181cc7730aec934aae64729)))))
(br 98
(br 99
(k 7 12 0x45503095608455066548853a548ca4cda13781acd0748cf24b0da2373748855c8cf20b6c110e6d2442be564f9c88329c60a46ab14f2b39852accc148e062445294e6d8a9dc3c923a8a722f491996624e44cd449bd66323dca72f4f50874aabe82610f23f915439222448913fa3a54e6fb)
(k 7 12 0x10a49a9d574f8ee126b31414e68e8a9dcff1b0254b747ab849a1c91a0896a0d4b10e85b2c3c8388cd5cee9bc0c0ef3b98937a48489de82f70418f6915e83692c43956614a8c90ca64a94a3a541868e871227b2aceeaf))
(br 126
(br 93
(k 6 9 0x5992919e4bd1cee5ca141765a891472f891578504913bcddea4cd234c5967d232aa81869b47267417a8f74cd9651cac93348d47aac3e5a95)
(k 7 11 0x1cc973dc967d99ebd28e254fe4b89597dee16c9493c3e984978781dd5f5552a979684accc3e9414ad1deac10878692326da392b7b92d2a12e792546d5c92b48d0f0a09ee361729925557470a0cc656f73babc32c9b97c65c3cfa15f234b52a24d121ea4c53726313499f44b4da4b9414b4e61b46110e3da5c55a567d9cc563fa543b9f689a38cb0fe25b31368c25552d39a5439a25eec7))
(br 77
(k 7 11 0x19eb30fb2117245d3f331077d8fa545720f2b94f8734aa443292a25503464da20e792aa51cf73ca326d5cabc4b68e4b65e2bc1965ebb40c81aaaf7a19478c89f9fc0fe951223fd260ebb02694f472cf3340899bd52a977d825cbb968977aa046d67b04949ee11ba3a257a2ec4baf5f6b5)
(br 140
(br 93
(k 6 9 0x448fa9f0cb879dc3c9123eb1c1861e2146199a544495a1dc1f66eb331cbe0f2ad65843d3ba39852a7f10f26291c5c448933e90a214ef37a88b92b47d2829514a49a26664cc65cbe2a63)
(k 7 10 0x10307b4ac3c21c671cc979998c2cc8aa4cfa1dd120fb31ccd2a7f12624d7a818930e64baf50344ad43c8a53087742840984773e8811dc1ee66631b57209ea5a3616e56932ac5c852a0e3b30ccd2aaf12e2467325df61270748c4a94a3b308b7cecfba386d14e2f9f436a262ac7))
(br 168
(k 7 13 0x40c22485528fb49acc87a2e294a49262ba466e7732c156659dcfa1847732abc2ee8e5293f50440cdb37258a7c6c167158d9565d997232369891b40cdb373b87d1269199424cca41308773d4cb7db1c7d8a56787db1cfa2f512b5)
(br 123
(k 5 8 0x932b2324a5318c749cec879039d92c4aa4a9d9ec9f8ad8aa62cb)
(k 7 11 0x598ee256670f17a81996258897dad4195022073b32d2a51ccb2aceeaf1294cd1512230c955645523658979dc2098464a0f1551e7632df6c70ba454b53e9031dca3b1cca45c6094a449dcb314a49b1e2665889126ad126b326e4dc20c3e8e770658ee414893244b1cbe1929722531131309077dccc429079d8c94b64a22e5998428982498967787d1d2abb))))))))
(br 96
(br 98
(br 74
(k 7 11 0x872bc69a1e5d93bab8fc43d3ba5cc4a78bb09293b386d0da8d9dd743ed3bab937a7839976930c2af0c285988b2d3d4910f418dccc9a8af468852be82f70f64387b1bc731b461528a714aa314a43aecee31c599fca32ec2c94e18f3b519cd26428bb0e63690a930c20de6159a34a5a362d8615da1d5f47)
(br 70
(k 7 12 0x9f12620d5ec71564cd471dcc745c8bbde921ee9f31e27630ff4f8bb3b830a0d5e8710e1dc6b48836a6d5624c94c0d4640c3489230cb41ad8e49929818ef5d52cdc2ed0e28ea34d84da965754b24ca42ec9230d1d5eb3)
(br 66
(k 5 8 0x539dc7f887879264dacc34cf7ab8bb4887dd253720c69976a7998911565da1e1e9f)
(k 7 11 0x29c774652629d1751cae9473dc9e81cdd060b2731850e6d030aec7a8f53289dcb4d2a33d94726ca52664d94aa3418c71262daed0e31c773fa642ed0e2ed034d836a1e93558cf0bb3ba1d3e1cc6951a245194a26e35a4c49a9caf036cb4d632a958e264932bc2890613d032ee6ea525219451528a55da9cee26ea326f030e6f50aa29c9bca4da930bb2f8f79b8bb539dd3e91))))
(br 138
(br 105
(k 6 8 0x815aa7c1fe7ba24ee1ee7d1eeb949a8c2d52616a934485aa4d021fcb542a9c1f526205722050631c29c7f8ba0692a5)
(br 140
(k 7 10 0x2ed4a16aaf53a047d87f3ba1424c774690a2d45b28c25ea396ca3b3aed02b915e41e065982f94e7f15eaba767fa8cee2949329d8e7d25eb38a346d03408a31467727cc72684da5c2e6aea331c8198f0720624d6729d4663bfcc629cff1023fc1d7689)
(br 77
(k 6 10 0xf720657846abc8b9eea3a48f789885146af5388d10a2dd0572810855387da152d22eb3917b1a45767b889122b981a7c44cfa2464d067abc4d12b3)
(br 70
(k 7 10 0x9f2cd030fe770fe5dabc18e83918af24d13a59f42068741a264b4be8904b955265dae463a967d89f5d85ca4e5615e5ad2def430a31eeaf408934f849946811269f1dec61dc8d957031138d8fb46cbe931568dabe9a2bd935f)
(k 7 9 0x1945a94625ca3329728116a32972850bb4c8a751851aecb5499f427cb663844cb74115766cb5465aa243288da77492f8992aca54182cabc77538102657bd7e2615e53a0429676c72cc52a765d89922556773ee867f)))))
(br 123
(br 68
(k 6 10 0x2d446984469cccd0aba096a8503baed1a2964dcde3a1353f5765591a778bd245a8fe194b54d84093f2b6989aaab294ad1b3b0d3a086326f559a89b34c9bcd6522d45aa6e3b03)
(br 148
(k 7 13 0x20e066d1064d50a9f0d34893534d0a4c8a52acaf469dc4dd26368fd146579568d6387f14e9bbf455a34ee7d053d2c368c25393951cacbb2d246a6d260fe46aab351265291ad39d88d34c9b819353f49b1365da355e950d65d849a346d2153626e87a4dfa12a3ba4da6b9)
(k 7 8 0x1773114e4acd45c99220cb93587eb254f2b266504d395852b4e77210d39584abf440a6d3b90864cac999419585294946b4e7721b2934296af4ed1a2ac4c51a18c8d9aabe2e1f449946951929ba34a0bf4a09799db4e5661)))
(br 103
(br 68
(k 6 12 0x28ea31a6a7348a325cbb0a33099a399764ad2f33498a381a04699dc4ed2e3f5764660626a2e8eebb1a70343881aaf2b2ecfd2aea7a929bb4d9a2ed369f)
(k 7 11 0x851365189bd55495352e1cc9710ad353a0425c9691d368c8a53bd1c28c319a6a7408535a7372e469a9c95a0d3e096a8d1a14e933d632810bb529de8e610934f906036cd5329f5c87d18cfd10ad35386d10a13319529dc4c8d3428a512139ae51a9f26d945189b4c89f428775286d1dcfa2144f8da8d3f49b0a536b4d7329))
(br 148
(br 93
(k 7 12 0x1032bc698414ed13469dc5389926d6626c53a6ed34fa143f8af7e91a2073744d667d25a4285b4ed033291a33513598898fd34e6e21d4e5d234ee8908d4f8d30828d3bae44fe0e4b68e9b8732343b90a26e9fcc526579fe8643c9b1fc57881a8c3ba06919b83191a7713730a4caf87de48ba6e225313f9550fb374d96e6a13e8509da7e6e7740cb3a0e9b8c293698f943c87abdfa95)
(k 7 11 0x2343191a5f18f131fa4d87f3b8c740d1a18c8d3f5473721e6689f156772fa262349b3f41b59a5ab4e6e8918e5782dc3d070cd51cde6a31c7dc3c51cddfa40caf4d86126ea369a544d9fa40caf0ee974681ce0e951dda6b904bc3ca39d857c3e963243ba9621e77353f84aabd3625d4b12e6394b87a4c50656af7e885276872941852a44a4da6a7))
(br 93
(br 163
(k 7 10 0x126772148c9fa950e6579663ba341174dcb44dabe32810852349a21497a428d5989f9cc7b1dc91a5a4b68628e324d4ad944092d4a8591f421c93bca566a10a772cc958c857acc57a551a1ddfa6110a498934088524d662acfd081a4c6455a34ee89)
(k 7 11 0x13f45c9317253ced2d1674dabc4dc0c9b91934d720c6af5398449a068908d5c88113648d4d137657da142e6f28d2688114e85234c24dc9ba4c8cc0c8544a7c97a765262ea691746c3f8f6971173f8a7398e6ca1cc57a2e7f14f59e6b3f1fa468fea3308810fb4f9328510e9340d1295))
(k 7 12 0x991729109b39a5434d3e850959368da54e62552e1a69f4283f92e324e6951551f72d464e6137174ad2e8112626cd34f89b136d340a16f24d1264c8854f8af28c7a954294f67f0fb43d0720d359d98c42a5a9d83b2ce6b282fb7ab4d020e63b0737abed2a61276638639a66112a639cc974989b27d0a89)))))))
(br 72
(br 98
(br 99
(k 7 13 0x28c518655294e9313791a2a83146538a74dd4a6b096a949f3990626313498d324d0e2f4930a7a766b5293ba8c0e6f2b0839186b529264fca59ca0624c878ac6c52946fb0932beba2f4af8a830abd0e46dea4b4bd14b1b4ee6e7b0f64394a0df378189b9952641c96a95eabb)
(br 93
(k 6 9 0x871ec4ed377f87b1bd0a4dd264de0626f2926e1cc6f53ccdea9f0c95195e4f94e0f6a329c81a769f9b88912fa4a6ea510fb8a0621d3715e52b265e5f13e52a5464a2a9188d144c952a9ece77)
(br 87
(k 6 10 0x26c64bdc2da0e26cbe1a452e4b0722af73daf46185b3785b528a5c1ca543a541bd47296ff276c998a4621e2a4ad1b10f3b28c2d93b64b0d4a51c0c2a59dbdcf677)
(k 7 10 0x94cdca5a1f4725e4ac8c2ba673f0d23b97a1867e12b3f4282d9933b8a8c94de06f703dcde964dc9bd44f73b9078183fcd2771ee9548d4621c94a46775387bcd49ba5e933fc8b94e9bc8d3e0b72d0a77a93749a7c8392b4ed377bc0d4ad3))))
(br 93
(br 168
(k 7 12 0x11a9dae44fd722b47d1945fa4a4c4d9173fabc48c2d8c317698fecb1ee50523838619bc0c19489a4949293371074dee2b9498699944d8fab965846ae5ea41d3781a7c1bc6b8184694af513732a4c9f8438f6ad9bb2cfec707d698972765395e5340d1a17c9ba4c498f6d326e40dee8d568650ca7f2354a77)
(br 105
(k 6 8 0x1971722e95095309129f0fe45ce6438cb3d89521e8d26ead3b865c5c9892f374fca422ead3b93e2947b27d2a4ec4094a4fcde06f7)
(br 126
(k 6 10 0x25aa504acb4a6bd48bb2cc2449371ea65c5c65c3e525252d7ba7c45c2fcdc9699657c3e524b51325b174ddee77)
(k 7 11 0x2c94f1507b5694a95098ca5ea4988aab596c70ad528a3ab52677081309034483b98e610ee89a383d94a950a57a8ee4983dab596c794857994ad29c529dca68cb43992c78ad0c41c974995e26e933d53e26e7d194f56389bca5153b8c94ddee27c4fca443993152e24295e594ee2e606f7a1a34649724a8b92624c523b6a6b29173152253e9b))))
(br 123
(br 105
(k 7 13 0x2e45c86d41ca727e9650d4b1733b4ace642840926b94bd443e6960cb4aa94ad398b942852a547727d2f292969d8a59584daf52e12ab912b378f67742a244ad3e204408ee935c88f27665a5b2956895cb436cec2c8ca4ab2d4a61046926ad4b89aa9a206a2ad8383686d3099495137358c2592254b03)
(k 7 12 0x206a32061dd03a19034dea29315e34a065454626f35545272b15a2b4a6309ec5696a27ca6164d227c9722aa30b2a5819aca58679b89b98515af92118e2960737a8aac4b92b578cb1ac3b92b4ddf29394846af49f9f32d308952ad12fd1964ba2a25d7a4eccb8188bd2c8bc5455997035789baaccb197151564dd9703639fc4ba2a25e0612ea72245ec542aeb3abf3b8a9130351852537b4a2481a7d6a9b))
(br 138
(k 7 8 0x972bcc71073298ec9049b258e20ca325f2b25f1b57a9c4ba064fc5c85f4965b0729d5e9b10a49a0640c9ac1c41c5d7a24c7b26c8388317e2ebd186659dd5e294ab32ca8a827dd34498ad65a1c55b258e7f)
(k 7 11 0x1f246cdcb5083c0d1a4dabc4dc25e6ead8193e030d749740e6ead3bb4c3e859468b569b1c5a87f6389710e498f532c7ab1cd6616989f7e8f52d4186773f65665936af13b958cb3fb1c4f8cb26f3b22f4bbc92d4ed86296a545d0714a83c84b890a9d9973795b4e52a7)))))
(br 64
(br 138
(br 105
(k 5 8 0x12629d5eb525e3de760f7819b4b528ea226ca7051bfecf190bed9e772f0da5ac0e82b9)
(br 93
(k 7 13 0x1ee8b96d3240d465ad24a725e81ae46494640d6a8d12da396d2e65e2bca732459e82b99992f2150351a6c51c18c9b99c1e922d54e4bd47103b1c1c4ccb61544ba15465ad9d7319099a392544ca7978ad21417cb33f24b033260e286f929e2e7f)
(k 7 12 0x4ec9b27695c0c9d9fc7b92e4bd035185cbdc40d72731729720667a8d3617aa31031dd12a51133b91349ab4fecd11a28cb92063265e8d02d8b3694c9729b05f4c88398573194985c9b4146c997a341b4a39d9678da571917264a6d4e324f90f78986353cec53a2f1b26cfeaf0be5c89740c9333ca729695bdc2e5266794f19318538f725d2657a06b9468ad0be590873dd262265957be4feb5)))
(br 123
(k 7 11 0x8d19f3512b48572d315e9a895a9495a6290ae5a66114e2ecaf28d36196cd2d4fe0d32b7c8932bc90aec4cd9a988cb8b83d57a6c1de761de3a4c62e22f7106d28cc33b95b4c4868234e3b035cd444a8fe4684bcb536819170b925d472b6992d0c3035d88ba56d31035ca6c26e5a569fd9a12e6919a7f24a95c0d6a89)
(br 103
(k 7 14 0x4d9761e48569ae44657629c97699843fa324644ccb5032a8978fe81cd441d5753d2f14f3bb8a82a3c656a2667f0969ce5e3fa6d9a25cbd69a2428c730f644a5d1a17a2dc6ca31cc8da7695996978c88932cfe12e51a6c7f66844d250315acb13b40d1a4ed478c83d46536b95d92b2369185ec8d3b8c8a73b89dc665681ae5a751)
(br 93
(br 168
(k 7 11 0x12315e65c5c6594e21e5398e322945f14e65984893f8cb2bd1710a57a9d369922e8e8909374745c8da433b136cb29890bfc69c3c25d5e65c5c43e3a92a4307b890f2469dc1d1710a9d95f4724251a2e32d3b879de324ec319a661246ff0b690c1e06b9)
(k 6 9 0x107485a6b92322359225d3b40d190b645d969db4d726114334cc241df6184a19a618e329716b07498974dc504c30781a2425a57a359226d721fd19309490b58ca4c1dcfe4d89b155318ccb51347))
(k 5 11 0x216420f62e89b1918c51cda3d4ba9b5cd4429507958465725698cf66598457ad44b9ea5790ad3)))))
(br 48
(br 92
(k 7 10 0xcf24c49a8c53abc979515194199aec26213e4215caf3bd1c8b90e319311553f33085294ef515dc64679ee29c5ebdd4612af532d76fd0cf21c7baf52e518875387d0a0ab512454f73e9dc22457a16823caf52619e7b9b54a4dcabc1c4994a24e66bb0de28d2652bdd2ad3)
(br 100
(k 7 10 0xc525c57a4c1f463976597ea32a507f8a8c753877334af7b859995762ccbb62863a9cbb1faf790a6440dee126165ee5398a6d2068a98ab35783e857c868eb35d85dc0c9311b8aabc4a54e1edee295035dc858e8d)
(br 76
(br 93
(k 7 12 0x254851ec7f07f4a93744b341f27f4a966af1033fd3e4dca3c4d66167474aa1c18e0f52a7f234fd948f532cc7083a4ca53fa566624ccb214af7b89f8f58b9fcc70958c8f562ace8f3114731cfe24ca3bd5fa25f3312b478cc8431cc529e7621c99bfc21cff44cde0611a8cacd5e1fd9751)
(k 7 10 0x1867aa9c51e624c6a2c533c9882c87762cdc9552889a6f3b61bdc519ee28c4f946cf3ddfa26ead103a8c54cf0a8b2d5a55bdcfecd12b7e865a954e0fecd0fe878a8419473b1379d9ecab32dee1a4bd26f0362b1c4eccb5684a98e8a9fd19498cb30c98a32f511a8cc854e4c412b3b2d903909fc3da35eeaf))
(k 4 7 0xc734cbb83a945d86951b1422aab639a6bd))))
(br 144
(br 92
(k 7 10 0x16741eca10b193f4215fa1051a77a3aec669195d9a6cf0da5d9a650ca6bf4d326bdc234723dccf2ed32126972ec34c972ed1a42932cf20d445457621467976791b53648c28cbbaecddfa0a5679b45d8972959e21e95499e5a729)
(k 7 12 0x20eaf31c27e4d2ccc7a384d7eaec3f59a5db3c5789a4d92b7ebdc639037b99e32c8d5d8cf2ecca31c8192ef72467fa76a388d4f90359aec9b510fe03cab58e7f1768d208af31c8398ea72064bbdc3c90a0fa334b2c73f8f52bc8546aee8626e9348c678af5d99a597eca463897bf57627e998a525e56fd7b83f94e6d11ac72ec5db34165322bcbb46bf652c9))
(br 152
(br 100
(k 5 9 0x66bdc18e7d4c91a4aaec6395e2ec9326c1f532289fd9b290659b53246c541a67657976c5)
(br 92
(k 4 5 0x2f444b342f54e44a8c3f69225596bb)
(k 7 11 0xe6f70e6d30629eeab39b1c7ba5c2aaec5e8cf3de5a2f4a2cd0a38779ba158a12a857b832e2a5563893579152248a9132d668af0facd1fe7a8b3499965514618aa8bfc6f4f8358bf0f0dea359a157613751d0ac52764ac7fced0af713b32dee29c4394a7f8a98ac70bd32cfe156770a5a7f353fb2dee2f59ecd0be9d833c4c5f5993b1f651d952a19a42ca442b15ea1fc8565aeca299)))
(k 7 13 0xa32eccd2d429d6a3dccf66af45e8bd6788aaf48a8de455fe8540dee1fc40d36f710ecf5a8f729c87638b318c31a6c8713e315665f1ff3b1664d90e9b851a152b0310e4db2c7e8aa628fd94bd5761562acfef7065b1cfa3e4338ff234aaec7ab3c9d84d96c67cdd7a4de068966a6426d0310344bdccf6696a28c4690344bdccf29da606b448cb3e91a9f0aa28cfa469dcae8d366a5576b9))))))))
(br 122
(br 88
(br 99
(br 133
(k 6 10 0x4fd4915b9d8575266125e5e8b82fa7689aee7e4707b292aea4d4a25a936093749495524a18d6932767b4b97445c49aecf62ec43c0d4924a8b89197d754acb)
(k 7 15 0x274819767712a2b55d909841ee4a94bec1862e9d92d4dcfb9281f6711e52e1e51e41522ad105a4a42246ba7d262bd12e81a76a27f13a2763da365d9f6970814eb043ee5aa59982947935a768d9f69708f2555a534fa4eaee8f1926e45d379487d5744ba62bd07d39c84309315d931399f695a3bf4524e62f52d81852cbc9da2f31126a3cb6bac5))
(br 93
(k 7 10 0x14a91c5c296a229617371431f66e838fd1fa87c8c8795d2669bbf6a2a58b84d1c47d14138a7414a7d9bbf6429f1070e23bd1e868c8a0c8dfa282489f5078184ce327e93185d9c8c92d536170f8ba5485a8e233218783c8fb2107da492a7f8381852aa4a94c948e2eb3)
(k 7 10 0x1472630b524a18cf10f268e32d8c84aa5dfb211fa3f91926cfd1670b4b90b5344aa9b4b1fa85a5e1f17232678429232d6292d85c0c4d8fa20f434653a59dfa28e85a3c7d0f6659364cca6cc52d85a062e59c50e169711e1dcfa62c5ca190262c1e0618a85cfc0eeab91849c2c18d029b4bcbc3d89d186621744d98a7b91c5c4d83cd153162c1d7aaf)))
(br 98
(br 96
(br 124
(k 5 7 0x8720d392721fc9ba8d327d24646d239c827e6f1b0bb53c8e6a45c5dc8e829d)
(k 7 10 0x48cd346c5197641e6687cb45593751a361ac711dd769d14621491275771729245dfa22ea33e8498db5d17687cb50a27c6f20e3ba4c91c5c45cbe51e27354eacc9193746c2fc5e6a4de322b70710a48c5e5b0311bae8691c65a44c6125b394388dce49ca5b03061978878b9394c6375d10338887348c3354e8a51267d2069ca7452cb522c7))
(br 72
(k 7 10 0x21e236619bb4c0fa7b2bb319b88d838adc8c46a5aa58baec5d99e52883aed3e22e83abcdb0324648e2e1039bc8da644c3da63172270706d4d9073dc8d5ebd12645c49c6cf607b8b86924e3627e7b24e175d15d9aaee6209f5dcd489a4e0e0bb4ecd446e635d0398f77124cb54ac7)
(k 6 9 0x45c5ecc44c50a5e879185f281b4c41e4648e2e0c3350c3230c24e9c49acc53e41c309fa51a1f174c566bb04698483c0c38a6224d31568711851af957848cc2f90fd4c5322266146acd76c9)))
(br 103
(br 96
(k 5 8 0xf6215763598426e839c5769d102b2838aed3b2109d9689d90be427c1c6aa9d839a685a3303)
(br 105
(k 6 9 0x10f4841f697d95299aa64909312632130847ab490a467724a91a6e9f4889118430a5c9b5caf4a78a5b39232960f0317a26e1b54e2053e6119b294c9214a572f9)
(k 7 12 0x262bd2cc9bc845ea4444d3a28c4c51abd1369f26a85c0d3227c94a5d035cb3459d222428d24220f230e29d0d64ec849493b319aa640d68d3f64221f6704ed9e67072a24c6521f53b379aa453e2429ac3d0726a466434759841e428d20ea3a644e90f53c4d91b3f4fa45f2bb)))
(br 93
(br 96
(k 7 11 0xfb4fa149094d4b62e951f21f290a6acd4aa0e264911234d59a9512a7d8bd942153e27c99598997c829ea1c3e5af940c99a8e1f60e9bcd44d54d4b54a43c5d2a6112a59838c84244e3350e62429ac1d261850e959981f50e952ce169d)
(br 72
(br 99
(k 6 11 0xa52165d1567d1073e54e4b54a8d26a5281dcd5214688751ca51fc7ca349fc2c41e5b359492910e485353dd05050559a861908a77ca36a2ad1264b54a0f9379c4771f2839ad1a0b238be6169d)
(k 7 10 0xa515a4e95152cdc15e52ca51a22f51568591c453d132ca353af904ecd50e2b4fd3d8fd52883cb4a1ab49d7c8a510f07818569fa3093a871fa42d5a7b286859faa58ba541eca58ba0e1fb21309352828ba0f214e8b6a9b0312e529437cc5c276864d8f929b3546c1e5246c5293b2108d909379ac3c9289d90c1c468ba4e87152c5ea29f))
(br 100
(k 6 8 0x16663826a5166ca52b310a514394a56067c894a54544f2a5639c426a8d11b5159823692d76a2a5638a8a35f261)
(br 92
(k 6 9 0x15112325d1a528614ac5c388c24d44a683232962e83c0c388cd30be4544ee4f92903bb4d2a615689f12f177e8850ee4fa34328b23f4d330a559b21)
(k 7 10 0x2746693a27491a362f2914741ca0a63176693f40c5699b0715a7e9414c59b17948a714b3715a478ad27f473fc1c258f9294ff1728e7ca6252a1cc29519a19b214d4c245d350bf214e84bc849a8cd26e47171319ac1e529f12183a2e262234c34513a988c30f0852745790e6146c868eb3)))))
(br 133
(br 96
(k 7 10 0x29c4892ac70ff170a528e2e25d8e2544e65a815992d40cb315e52b1d2612ec745d4e4d12d528a38b98e255664b5032cc8993b34d2ac74991b4b451a631712ac7539848da5a25d664660625a8c97496a3339638b4cd531081a2859da66b194b62e9d)
(br 72
(k 7 11 0x45c9f92e44c659dc32d5b1de630f7c897818a7a264ea3c4094a4ed0c1453b318babc4dcee3092e29c1861e777c8a514b3781b4c1935d988ab2b456a945e94a9329ea21273f137539269722e9bc0e5215a52b2c569eca30da2bcfa2bd7a2354a93308294f92ed744ddf30327e57663391399887152b2d3ac7)
(br 64
(k 7 11 0x8534c4bb1c4b9667c93f45cf93fb3412a7f5993745d462cd0314ef91f30f07cd85313fc5d5e26f033e5a614651539598f9538a756b258e610a33691a3355a2bca329c8b94e668a763ab5922067cb4ccd5cd4459821e775792ecb8b865c5e0653c29e8a31e4b610c7278c753cc5f29d)
(k 7 10 0x19a57accf908f24a7ea4d4a3e51ac71f2b9117334d38184fe524bea2af2525c94ad37c84b9ec52a4d8e711a62bc1fc93579857a11b176688bb365219af9106658b320e8e49af53a12643d4ef90e245cfecd2ba4a95a4689566b1d9331))))
(br 148
(k 7 11 0x4dc81861599517c8f940e0eaf1325c8b33e45187f81cdcc2cd13741e4225c0da6b48cdc569325cc1e060da992e451972cd7cb4c294c20f6a53887d1b4a548b1c236f95792106d4c89f48be5a60611f6919ab258ea71667c8f913e2c85198cd59a22eb37e826df2af09b32e0f030d67d9969c937294559970781b1d229d)
(k 7 9 0x910c2c11824fc8457af44c99248864a6ccb17b315789b3f583172a2484c2097a8cd5921f64d18582c71213353e2bc98b357a4d457d0d1981841d7a8babc26ccb83c0c90a722830781b1d220a39aa7c5195633537170c20fa9b4654703135359f655b1d829d)))))))
(br 140
(br 96
(br 129
(k 7 12 0x63cd43b93b59d0e0813ed6d2ecf2ce9a94114d5198f494d64625ca30c51f66a40d5cad92627462a347d35b1e7715016ca325d369d136c507da0aee6653453cbf354b6171726a9693523a96b3d159d8bb3145656d2fa741f6825b4c5234409f66b1522e9dcb6670726a96a6604ad653643cb4adada224c5b4cd4518d352d361737)
(br 99
(k 7 10 0xfb10f0b113150e64487336b144b89a8a5a3ce58a0a79dcd49d8a58dd262a7718a526165262a5961e134951f4524d7331391c54a4e4613ec2c3688d39b142698a524fb159da4c1344d4fa24d2a61859622349aa927d8a83e90ea525a7ea5417c839aa9296a358aaf)
(br 139
(k 7 10 0xc507ed8e8ebb1a65d8c5998559a6c523b33aba144ccbbaa90f0e64dccc42c2c56d0ebb4a966146951846d0d3a3976771368562cb412aa78583ea044b6ca4b4c2955d885a55622343f68e858775da558aaf)
(br 89
(k 7 10 0x7d0c59ba4231515a490b4bc6c314eea310e24e1642e430f09d0e28d1263b9f67623438a6e5a274276ca96a547d908fd04962a3451d07235261472f3b9f692bb10f4acc22543e90f4a985760fe5d9f62a20e1446143a541866aa4a358aaf)
(br 79
(k 7 11 0x1776710e28685539730f04aa75770725a2d45b0d6a37fa0f150bb43cee55526cf09dab86d698612347706183a6e5b5d82765e774dd4621e1ec50933584bd5ca38a8d30a5aba8cff14621667376284ba4d2d67cac4287ea5a4d5d9621cc51a553a0b2359359f21)
(k 6 9 0xfd1469d29a7ea5a52c97236733b92d3f666b10973192d87c2c4983bd1e9a7e87109a4e9665abb2da9692d2bdfa1267d99821ca59bb4c4ed26a325eaf62896b4e172b))))))
(br 88
(br 99
(br 129
(k 6 10 0x5655192c8d4d1928713b56a4a96a9aa512e25d925354a536471703ed466e2be6607d8aa4c24cfa529acbb9dc1c14392a775b62835cec3eaee2aff)
(br 138
(k 4 7 0xad1599d9f48f15aa511ebd0ad1f6761b5ff49)
(k 7 12 0x12b14b47256fb09555d3b4989d579965344ecfa931234eabc4e92a56b2e42611474a8c242c51cc536d24ee7dce4484bd25e5ad24d6524b38d8952b5499d8fd1fa87126a52de73096294d6d39583d8e72d525f613a44a4cbd15a5ebee662432d0fb348ef49292931268785a5c10ea56592544c4e9c49521ea387f9c53a1ff2356cec1ecff38cb44e92a21d5acb9085a9341e89925c34a3caaad0553b9f692bb)))
(br 129
(k 7 11 0x1211b44bc5c12e6d196812f667070b636a0e0daa521c7d08752c5e161f59e17a7926e5b0a59b9fc9da5a4952d9b9b58ad3056ceece0ff3b28733838a8cce2e16c7f48490a74908fe43ab41fd670b4ce6ebb06a45d073591e04ba19b44daf512137073e82ec6b9dc1d9eb5)
(br 139
(k 7 11 0x5ea5c3d9361f4b99985f43d4b8582d93643d57471073342d2a1dc7d136b93157aaf0970bd4b52e811964dc8c7ea3a96a96664b487a544d85c9ad2ebda38a3a54811029725a4aa9616d329223b490ad40b2ea209f52b2ca787badcb61ebb)
(br 144
(k 7 11 0x12e29d0ba684d1b432d4a4ba0e61969fa48d0726291a0f4b172975eabc24a7d4993e0a541e5a7e9852a095d1d0b369fa950359e4b29b5724aaf52ed31fa48c9725b071dd3a14db2d9c23e5b073084d3f438a74498ee7d4f87fa74950ee7d0f230a9296ab566bb)
(k 7 13 0x7d12e7fa0eaf0da5a8974dd0712ecf07fa6e973690a7727ed64dcc62bc9ba0e3ba4c9f0b935899ae5f6973cb4c3e87f25e5b56acc19c4da5d7a1b51d3f4ff12e16cb58a8977faf55e1b4b53f53726e9506725e5e214979baf5a72b)))))
(br 92
(k 7 10 0xaf27c1f55ebd2060c24c57aa75788915e32d13170a59bc0c44af5a70b036a9c20e8149b4d7a2d4a309740a4c9a89a8b59da05270781c545964225c40c1e062b4972f5a6cf02a9c4614999618446871185fa9f908448892491d3f6a2770c24aabc27c9599881a8b2e2e45d37033cccb54091741d3790a341dcc220e6140ab499881a8c7606bb)
(br 100
(br 99
(k 7 12 0x13b0e72d07b30abc2952e4c551368242a549a062b6b357a3481ab4c30b14a4687f18453a055b150484c27d5292d0b390cec38c0d1a4aaec9187d98891c0caf2888310717723909f4c224ca307d81aed029d)
(k 7 10 0x14e42d3a42c83c54c58190f45c3e95a6106156c54234da42851ee29aa34ad30b1566af0c5184fa1851a0932bd1a61049d9c631dd3a9590856e1f2d12acb8b83e8b3469212553a62cdcadaa3171023e93a12b3312b2146c1e06bb))
(br 93
(br 129
(k 6 8 0x12f5b63c8c4b91518b5b63cec18aff4e87f9855a1030b56e5b37266ad83595b212051da8c5c309334548ed44e21acad9093b25a4eccd514550307)
(k 7 11 0x13125a5b13acb13a45487cc67643c5b9685b43d5e0b67e96a7115a81a4acc41c51e0f2d3f4c226c7d4f8fd5447e84b68e83abd5a6115e51d5b7fa75672112a9090226cadc3e5a0e2b30c2955785693a476a28123a56a55971709d455029095b4c44ec84258614752d3d890d6dff3b3483f4e34913b21498b50e2a547438a74528fb4c51543ab596c7))
(br 99
(k 7 12 0x4dc9d9967da5c612367d89310338abd561b4693ec611c5969d14a275662766211317818a50f652996a712d38a4c499969d08740926894b844a746595ead30c2c40cc2c510e52838a7526658a8a626d13a815797a2be6a0bf350ab32d5f334bc3d9261ec933e87b24d4b3b8384ea9c53cc49697a6597c408e228cb329c38a4cdb49126274c524e3665c0dff15)
(br 87
(k 6 8 0x45c32d2e42c84611465599641e065ea745e84ba756612f210bd4eace1e4c4528bd54662a712e9887159a762f0b04096a30ab446ce24945a9c6569d598cb061928e2932869dc1e0715)
(k 7 12 0x1315458b2b0851858b1748445cbd1078aa1667c0c42c83c54cf81ab5021669732c45e1641e2a67c0ce2b52569084da14cb8b824d7a5395a97098cb62e8197a8922e81a961629c83c0c7fa0ebd8a8772624550290af45aa0f03679234c44c50a30c5c42a7d030c34284dd468598af58ad3))))))))
(br 125
(br 99
(br 98
(k 7 11 0xa314e7348d751d2ba91a3a28d2a43d4e454489633f92851a447311a48c54bb0c12462affa49dc3fc3d9465d9a5220da0b66d8a8a3a54e73f12a48d748a8e6455ff49588954fd4912234d74468aea7f3b4a9cd832d132112735887b1ac51d0b9f8ada173f8aa8d22bd)
(br 86
(k 7 12 0x21f2922653a4b150899891d87c2c12329538aecc61629aaecc5626911242c43a2a42d9a16d769938866c2c669f3154091508187aec9493a85976694892322b2b5745567f0b091aeb4d632d12224616538d358af4295624a5f222481245319a84566b3b838914d5fe4d48aa669d2c4bb2521226f21e2a7f09196aaa98c2e7ecb)
(br 146
(k 6 10 0x28ebb34d0b07fa39a685ac4878448ff152ee7e12ad343c5d93b3fcfd62770539764d485a053a7d4c866cc499a16814490734d0b488ff4fd62cb1324888d34c66c2d1234d62bd)
(k 7 13 0x66922bb42c389a685ac489885a2a9d2aa8d3f485976cd3b9151f2bb3f4d314a44e7f0b968859022ee6a9d26a52b35962169114e733357a5744e96242e2643d4e18266c541b616b1a49dc5890b53af429c9aa74274cd9aaec9fc553213e55a74379ff15489155753f58b2cfa3f4d32ec469a73314e1fb0f65ca49d8cb2f59a4ec58a7f2d87c2d2b31))))
(br 124
(k 7 11 0x16a60c6c52636bb043ad656d317260892a5d6a494b92b5773f1726099a5247f6290b4b95117289925a5c2c3b926c55192542c5cca44997ac56984b8ee8d1124a8eecd24b2d1259699a42d295455acb5dcbc12948cada64b44b4e2409233f16396997235dc1c96935197295c89d1021554ad1d130b19628f0b96aec4fb4e6234c49b058b0f)
(br 94
(k 7 10 0x53ae42167ea492348b1433c4bc5425d36894882a33f4da5d62b514612f0b0ab87399a052ecf5cb34569724c49aa570744844d1c9785813e8948c9409795a464aad11e4b94712f2b4dae59e18483a458a1dc4dc1c1b64a18d724aa5c838a39150b4bcad62d3)
(br 89
(k 7 11 0x1c451a5b0b17666aa24ed2d859fb311765881c60ebb49aa32512d5d93b1073f9075da4d2d60b143f50b4b9472b1255a87e9c52d5d851d0738aed933518a33d6a6691542c51d46c5608b13fc214b1439514bcbc24a7d19ac13f9465ad1c9a8b1a8c1d7749)
(k 7 9 0xcd14e4ccfd42d2e3150b51b043054e25d47588c162858a9297858c510eb124e0ed30b95a8fd10799a543f52eb914e51b158214a6099e525254ba4da6172b518a59d9e24a62a450f53b4c4ba5a21d9632c4b9ff494884bd0f4bb2d724b4cb21e5a996b90c5969969183aee6a9f)))))
(br 131
(br 98
(br 96
(br 150
(k 6 10 0x24cab26c1cc9b8184390a21cc246cd5769f0bb438bb4d88d57acc9d95d3f9120d7350b39d95635d751ac70b39d8871ce562567340d362669fa073b1559ac3d7695)
(k 7 10 0x2ccc73e50312a4889f2cd0342861206cf3ed745985da54b3428b3176f931d26556069d057b1cb3368bb1664d976af4a839976930e65dabdf20feb38a8b317659a146998e5d8c713e4aaee769306d388716389b2ed2a52c9b2ed66af13b3885fb6c0e6a8d18e27cb3428b331e762cc398639ccbbad9ee955796908513639a56ae63d56071d))
(br 99
(k 7 11 0x1761ce068d1234d5258197a61081ab45d9269d24a2bb6196954e22ee6240cbd30a64578731b5264b46d256061857ab108d1cc1c4e614e739d92d26206398714dc9ba5aa8c96562baa79da4cd624cbd2bc5e95f5d15e38c54f64d51d4b43f93f0311a4ea4d7691)
(k 7 11 0x9f3e448c0c4493648af448d2618438a626d495f218447926ad12530836a4c7b38a356606d1865a952f2bd5889b2542353616c8197d264ac453daf522af15e244b110e4b562af9585792a91125499364b52ab1818af7c88192516d5e9112b49936b15eb4c13598a142db3596a453e22a8ea4a9acec2da1f2d07f468879c46196b25660fe649c42353e918181c68a9290330a3487a8a40cc238a75f2bb)))
(br 92
(br 105
(k 7 13 0x196b109b57a9c1cd5e4cd96bb25632c495272b7b84a6cecb2ca94abc57c5d7632c5d95e4cd97170fb2b58a547ba525d8c625c5a9f65611abb578bb256f765be49492f8a84bbdc43b3c2a28ea82f7456569325e21e6ebb3e8cf24c5b26c4bd3740aed1e2c42d62a933dc8e89ac551d40aee87030611e52624c4552544a6dee1e49b678579968305f95a4c3c9ec36a6d62bd)
(br 77
(k 7 8 0x29c22ac1499630311a8aa3a5a93117b2366bdc909f24551d819155e8819b450cdabd589573e49090abd53abc579336581959b214a921262cb4f857a34cd7c91558491a2b6d4949a902cd102a186791c7606bb)
(k 7 12 0xbb27cf912647577032062bd261f218452e626d31abd4e19a60c0d9e334579971711f0308f8e8930f2cb3ea7c3e498a7cb613ecd2b6664c642635dcd44b88a96a9333e061272b2adee103514a45ec5418e564a4633da9d5e29c0e69da450f0989cecb214f87318df2932a24852a545f2af123b696d9aa2a48c8f92c0d768d)))
(br 86
(br 105
(k 7 10 0x95c546195f410389b60632caf63d442ec5d99f0331ea233457aecc719f0394c845d92a5e865bdd1563cc45457606195bdc8baed2a5e8cb3dd8e23a918369ae4af72ec36a4acf81a446591712e39caccb4a88a92b39b2d8e149358fa4b09667a4a73818792069110348a4c7fa5d7ab1)
(br 70
(k 6 10 0x48a4c246528ac0c2f49d957037ba2ac70c72ccf63249149830cac31cc27b53883091325272b17a454aa9858e7b7babc204917c8631514a662c72ce76498952ccf9578438af91a648124606bb)
(br 63
(br 168
(k 6 9 0x2ec5d926334bb6595557be4192cd2bcda2bccb11ea1aaabb40c0c3d9765563a4ec55496bb09daaaae0611e7b5787d4c41f4af1764b185335565b1c21e060e32947531526763255eb3)
(k 7 12 0x3e51740c19b1719b219992131d037b8f940e5245d038ada45999a638995797a45c57c8490c0eaa6108118e5ea46f2598948c94ec84335124ea06aa2aa64ca465bdd15988819292752a25331639667113a4c62a8109dc56922f465b1e6291b493b3349da06bb0b39d898a64913d976af308bd2cc9dc0d9f35))
(br 56
(k 7 12 0x2bc8a94ec71968192d6395ef702ccb67b21d3248aec4e8c716653926af948b34c62a1265918e6b13e63cc5ee1026b1335512a63cc4264af3d92643acd77691764987b977558189531cb35798427dee24cb35d85dacc21d9a5ad5606cf13a2bd4e31caf264815d84a92624e06f71034994eaf12d7ca0659aec960b35da4d0319298abcc343)
(k 6 7 0x10399a74cf2b699861498c9274649854eaf0cb4e840b2c649854ec707b308731e49899e9d18502bb)))))
(br 146
(br 105
(k 6 10 0x30aec7b9767d9092b12657be42d4af36c0cc7388318daf92f41f596c798a64528a58192a126a5196a713330abd8e2257a9112d4ad034a9311ac309f58e4c44d9f57ab1)
(br 77
(k 7 10 0x8124440d2a5eac42f4b34b8bd7b89117ab181ad42f6662f5ee3dc4eb2606cd06492329455261f54e206913253a2f50358abc2748d4488d3e84e9c44c53a817c8cf11a891f53e246484b1aa9f46687d4ecc52a11281096ad532649c44eac566bb)
(br 70
(k 7 10 0x3ea44679ee166af40d772115e678a5a4ca5abdee1921f5229306159abd773101126b5ab3e066386b0d7214c5ee0639dbe463a4c24677035dd7c5a9761f4c96387b2ac48c715dacd5e13a32526af1ac59aac9199248aee0751)
(k 7 10 0x176810a55d9561f5266592357b1c1f5768195eb3098bdc3eaed3229cbb12a9d648cd0c2c72ed12244991293de629518e66976259032f4c2893f88193357a7430e062455ef709d4989519a4eacd5e10f552cc9181aece22f4cd0e2b50819c53248aed9f35))))
(br 152
(br 74
(br 123
(k 7 10 0x64d3431e762bccd95cb4a6a5abb1234b53a6689d25acd7c84b68e91a76429b0bb498c157a344b4cb5292d58b4cae8cb2ed699491230860a4caf468c132464ca4612259a296af192cb126578c965da53b35)
(k 7 13 0xaf256d30c24688da689326d3a2bd9a06187be49f9624e8d330c843099b1796aec8b8b121e9d3348baee86242bb2249697ab169ccc4d92653409baba9c939ad748d57865d349d14e49d747f2358e14f5d235a626a7d13643e6a9d1263055e8d5d85793565aed9b29))
(br 62
(k 7 12 0x2aa64b1c4ecc9638af31e2a2bdee2cc9f07f24596c75dcd46695e7b89f2cd769b1f22c465c558e2c57ad31822c4e22cc52962c72f4fe3e458b1cbd699847c89aaed6634d7acf0948b35db244a51559b052631ca718ef7166bb18f1557848c557a8d)
(k 6 10 0xf909b2353e45566c108d4f834b049d59849a3416e5a9d7caec0bb96a95f2d309ab2d3a2ec9346b1c5998e102bb8b87b99e7f7c90a274a565b34638cf455a6bd)))
(k 5 6 0x91304f72eca196650dee2ecc146a243e9662ec96bde8651c4b1f5a6b1))))))
(br 137
(br 98
(br 99
(k 7 11 0x930c2bd04b5766913a932f6629915e46d7a0e73b14aaf2b685a2abd5185290b51ce44c54b5d4552613a3ea4d76910932bcbd0af41969499b62a1441c465499b4a5398246abaeabc4c506bd30ac410661ae8ae9a4739689112252a1c20e36858871fc27a0c9f9cd568d578831f43e95d4b50f3e4d2234db390e31527ea39f24b48d9d9cd26c1)
(br 96
(k 7 10 0x2bc9dbdc57c5c9aa2e2ec4ee464ee6af743d0a49a7c1a5464d49bcb4a3d2496c5d764d61e06143a5415e8e8ba355eb30632ceba19e730ff0f10ebb0faa323526554505fa9510e2ce8e5262e0c72b7ba355ef9)
(k 7 11 0xc927cf911248af4ad8bda382f68e99989222466493e850c2a4af410a9527d3264cc44293e27eb1cd44ad9e91ce4a0c557a917ba8c468aaa34c21b66215b4745d6625aa51ee4c62ebd488fd24652bdd1709130af562af13a7ea2e09acc50a9926e7ba2e914f8a4d1ca4cdc57c5c2933745d322352d64cc566bb)))
(br 152
(br 123
(br 99
(k 6 9 0x3242752614a9346aeccb1262ad5e9d86693a992442eccdb1aaa8965cd4588da4e99a09366cfe5a0debb574cd9bc2c608731f5624b45d99a9332d12fd)
(br 124
(k 6 9 0x859fa89252449cc468fd235266109346865a25fabb0919484aa34c2af17228ea59fcb99487ea64b93087f44b341768d29ac93b83eb25260fb412343eb255e9d)
(k 7 11 0xb117689196568cb3ea741fd1226c7f4eb344295e48896a45762bc48932bb308c11365552d859fabb588b1304c94e90b4d42be8e51cbefd1facd9590b13a2154626d5e5f15e399572d8da3fb362e950ab04ec84ee49aed1a242bb335367e88a8bb33513492aaad8c13349dafcee6a9f)))
(br 99
(k 7 11 0x92aac39bf49296527649a266a7eaec224c9668cb19b3728e576761c5961c5770f9aca42caae9973f9ac54526b6b1a2e9b89109382c5424e0aaa984554c93e8b2c155518264a56724b55565a744b5551f67255596b113b3365a126cdaaa267f0b)
(k 7 12 0x1151294f92959c3c679470bd2ce8e225facf87b349a9268a8996785ea7f371024497b1785813f3743e6b2945459a2f0b6088913a296f944c2dfaa322a55d0f538b11fb570fd58c3e8e19b290c24b53a58c2e2eaf13fa39374f93f43ca715a2bd9a4e85194acd3f4ad274ef477c93f43c484572667643d5e42d63a4d1c96a93375990b3e444b352d17d3e5355541fd9b2d85cfe2ebb)))
(br 92
(br 170
(k 6 9 0x43c8599ecd10f67b04a311758abc9b9374f90f15e3f4ef477c87708185b2c409f2af8baec928b10655da36421772119a15a7123576f9a19174845797666be6161832b0732ec617cc85faf7)
(k 7 10 0x24af7242bb0c16789512665a7d7735296579175d92b485257bc2c5893e2bccf3ddf2fd09342d463e47ea2eb15789f0af2167e9de8ef919a29b0b3f5f3175d9252464de42fd7ba3c45d5e26d171362d652f91832116b257b8f71ee9f45c24a8127dee4ec7e923493b917102f765be57743))
(br 146
(k 7 11 0xbb21ea72425d8b157881081478eebb2bdf22bd7a13b4ca92bb10f38abd67470811c4915d88a94745562ab22acb25a234499c53251e92bba187d2cca18b159cb616c7162244b11466396a31d63553e848af4f924248cd45e85796b557c858d1d8f0b4792117a6392d9c8f95d896996612ee42910e65d8b55e90b32cbb63ac686f7)
(br 86
(br 170
(k 6 8 0x9aa2451d9a3e576cf3dc468af9a85d95f35308af31c7caece3290b35d8bb63ac457861335ee3e44b50258c5c7b8f98b8b19fc857620489112cd13f659845dac58f0b)
(k 7 12 0x1152ec45c7caecc79489d9c40be7c9c53b214a431ce32d7b8c70e2f98ad0c968a5c5d5e242f945c90a5ab35d9294849f93b47cb5ee1297ca7f050a55d8896691e59cb58f0b038acd760e248d0dee18e918583eb1cb31766388f50dee811ee63a462a18e0f30b59aed6349))
(k 6 8 0x4d11a669fa89176b114b608a5c5cb1579371f3175d8c1182890eeb1122bb63c2c919227c947205823045d98266d0d124ed232474d4b562f7))))))
(br 105
(br 92
(k 6 10 0x2ec368b12ed2a5e92e17b157f8bd87d9c186165d891c0d63370a5908a5818a57c87926c8f25d7af7)
(k 7 11 0x25ea22b4c3210fa454da31c63ab4c33107bbe662890ad949032d230b1c63c3c11287638c72f4f9308a581cde1627d761dc1854a9515a0da6152b1c0f29756af5ee9114a1fe6d988f7959214f92f0fb370faf781898cdc454faf75e898a44918735286d98a5426e6b3ba2424c87a1a6e3dd153b9f58eb1))
(br 133
(br 99
(k 7 12 0x2ef2b15f43169186de11235899254913da0448a4c3ba96bf3b03dabe870f14a98843861489ad315684c92caf13258c14fa091969dc6144cbc0f6910dab1264fa2ee760c298a6440d1256a4481ac50f37)
(k 7 11 0x18c777caec4150e4849111e16b053ea052f03176122a514acd2d6073715e2be865ec3c589221849d25c9daee4219eb5102cd5e8610c32b102b5286bb7c8a7a3c40d545569e23ca525ecf3326a224de5e96219a4e96a893e5024b54b4316230cde06f7))
(br 77
(k 6 10 0x815da5c5da9c5dbfccf12107d4ac0d77372061ff434a8488b12451ebd0812c437a468698a56d267840d02cd2066d2f572f7)
(k 7 11 0x31c31d02bb04ecc5324c512f716acf13726ecf33499a6e9a89aa2686f75e8bb3ddf209712f5140993431773727e123359b857a6457a0444ac686f7818bb454a1ac42c4919484b21ea337040a434322b314c8971852915abb2a315489312474358cbc3346199861244cd9bbdd8e7f))))))))))))
(br 101
(br 123
(br 100
(br 134
(br 84
(br 59
(k 7 11 0x36a3c909fa3149787a9425cf93f8d357e421b4a525dfa2b4c541ca511e499b497879cc8386d1956210796d841b62b411761b51f3162a4425e7fa9d227e92f4fe4212e5062b2f3fb0c1b4f941cfe4a52b7e84bd04812c44b9162c4db318781b662c522a8399522282afcbcadcec58d0e42af)
(br 169
(k 7 9 0xd141d226f11648bfc41d860e2c337a5c2ac4555a973987ca770712a68a5d22194ad345867f25297890a96e616262a4458a9473958ff25c6d295a28f0f63692e20c47aac3894e6f0de979581be56979c60e45458a9448c1cca1ec8b25d5aaf)
(k 7 10 0x1867f8e6911fe8b0d161a5c52c90d66561b5a28f12f8395a0973ad0656af2762bc90a3cca5685292225ce68f097a0abe5624c9494a8f27e87a5da2244a092241abc879fcb98f91ce564a4a568a3c568691b4949d5a297bf92c49869458878df073452224c688ca910ad61a2cfe2b47ca563295a8b0e241cca915792b106d1242ad4b94126648a425d1b490a9452a7e206560fc4b2bca5b999452b451e61)))
(br 105
(k 6 9 0x1770762a444b903488489d50f4aaac41d4eb512a1fc7749848c1d4eb111622d613fd0e1851e1315392e6d0da628c28f9589125c4aa1e0ea50771cd154988a94a8b5392125e6d1fd2ead)
(k 7 12 0x25b0f021ea59dd230752cd425e879dc2630f3ba0ea748b1452bf44791553894b452e1a297454fe20495c0410e714bb466a344f929452aec4047568a5dfab507d2ed222b44ba2a912d448aec45445902979588b5684c94a589b481a44ef43389072b4454ee56d0cfe122f90b13ba9445cee95a5dfa23c368c21851e4c4b118516a50a59ca5a4547741d8614b2ecea7715b55e2a14e966d98a458aaf)))
(br 128
(k 7 12 0x4c44d4c67ea747ea3c389a615e774adfa9705aa5cfa0b13898aaf36852b153a28a9aa942bcee95a5dfa2d462abc93a6a9734d5a1dc1fcee7d27ea694da1994328fad30b12943fa74ee294cb550fe69ab6428b0ad578af15ead4c8af26ac522a7f4e86d27424e6d83a561fcee7d14334e8a34e9a50e6aad4bc0c7e97626a633f4939fd3a49c7f1355abf52ed1)
(br 131
(k 7 9 0x2069ac9d29484535a6b90fe2766a43da62b47f34df24bc6f12e1ccef0f1fc5390f4b86f6186f57ab55331097c85521f5550ff319387f4c49da1ea996809e975a9f44b89325d52ad0be204978789321cb510ea73fa766ad1141548a91525da5410f3faa6629d2466a122578fea940e5ac5)
(k 7 10 0x93ad4319fa2949d5a8a554a3c1b5523e56aa70e211eb57e95297087d355223d3a2ec245f2af3e857c9c485f2fd5c9312549fa2a23e62a93e58a314b526287aa45498a3149d116a998abd5a274bb0de3684c5226faf93187a9da313))))
(br 105
(br 128
(k 6 10 0x18a9b18ea70989cc9b8b898a05032f4245565a89156b1e9e6f08b14f92a42bd31e667f049d22bd558a0cad03095d057aab5c96a8f0c721a90a4e93588589730d2f42e4b5a1c5d3631d5aff)
(br 134
(br 92
(k 6 8 0x5b60e931029b0f25aa94205314dbfc9986d2823cc8494a465e9721e2042d5f2931512896aa59592b3fca0a6240cbd368f)
(br 88
(k 6 10 0x8b1cc4097c45a942c7074981ccca9322d4ac705f41d262b307408c52e6ac9c54a870a545839c1d260e707539074c4ef0f17d98a2a1224dd644da04a5a4e0e7f1264384dcbe2a1524289b7e9de62ff)
(k 7 11 0x53ad48384d9fc4aa5c8f558629946292f5dc1d4a29c359028507f8394b0310753aed6a0a56294b4b65273096a9d4a611073fc0c37aec30a529756a444d84da041bd2214a6541d26c725e5e061529f2838ee9310749a9e1e1eca50f64099a3154b3b1219787787921959cc9b478309363ba3dfea9)))
(br 131
(k 6 10 0x6f0929034dd7e6e7f0fa20448af4a912245b1d5a242975c9213e4a90b1294fa56b1e623e47ca6a7f1f2870fe294e62454e45b1d8b2f0f9538ae98449a9ea906f98926ad9cd8f0f)
(br 88
(k 6 8 0x12140c81bfc9782b516a590a9c2257a1fe89819fc2628a9f48949897c541f4ad9da5f317f8892b54ac7)
(k 7 10 0x6d31c25d32bd266878892958ea90a90dab97c81f55656a6453cda5694aa963cc44c4615685354a6109730ab55217a568a52b69a615cc845688f5e86d254a90f29692f1128fb4af52e314891168198ead5285c95b2112ebd08954b1c449525a94a1eca51bd5b03a6856c844b552c7988b94b47d17225e6b44af5f291)))))
(br 90
(br 134
(br 103
(k 5 8 0x10268a5c26e879c5320a521ce29768cd468bf410738b0d162e526186714b89ba951ea9)
(br 92
(k 4 5 0x25ca53f447aa4a88ea7ea829b)
(br 169
(k 7 11 0x3445791e538a72ed2b5292e6886b29c41d4e4bb466a710ca123358388b244a5a055a296a713543a5da27f12252895a044b50243b452efd091538ad34427e913fcec38b0d2e3e425a5c58b34a50a558cac52b451ea9)
(br 37
(k 7 13 0xfd257510ad3f9414d82eea2812a2c738a649a961a18a71fd032ec3f8e24dc545ea5e8231c7e8e27512e5dd466e071a8aee1e911433f502b1137498855390352841cfc3dcdd361a50312240bf496a6d2ed11362454e2052e244814795a12bac9fe7b28315294e229a7b25c47a95a229c7f0ca688811c59a194d152a3c489022455a2947568a5efea9)
(k 7 11 0x96c547e88f5489768a94257414b8fd11ea95884bccd3709753caea28112ba892120425f418a9434d65252c94cdea2714c840d1525cca52d5a7f20e454a1a6ebb639c44be2a5d92e9b48893296a72940719f9fd0e971761bca54ba6da369)))))
(br 128
(k 7 11 0x4d43888925c9d9a8977ea044b8de49cda49d0212ecf9ac0ca19159a9fac70a79a9433f83f92e66a25fa06f44a3d36bd13f11e97c564e7e8899a9274d45393f4b8972953547bf502294812e41131d2b59f358188f0c63f89766986890972d9f57a10e93c9410e972964e0faad67cd467bf5a34b)
(br 104
(br 146
(k 7 11 0x29c49b3c8789325d9e6b093a9c9752812f2733d5a47439721f23dab4974dd542ed0e3f94e3fc7f9fcbb4d93f26d2e224a529c449fc97a5e4e0da975cd0c529361b65a0973aa6d7a25c85b3ca5c9d3a8f)
(k 7 14 0x9b27e7cd0c529f27d31c529f2a726a7e893cd69624ca509d439623794a550a558a065a82a3c5492714aa947b3c9789b49d1e49d9e9705921e6b1f66a0d63ecd425ca73f94b2d93c1c13f37d0d0e25a6f43d4e06b54a4d9e29c26e7e7cd0c939f4ff13))
(k 7 10 0x24e8aa4454a4e8148490903550c73e45399e33cde3faa6c22ab2990c4c23d527c8f91facf90849aa4af1f60eb91224083fa0440b1c858b1244fe2c536bd448408894888958c0c4b96223c7f52d12bd2a28a94e4b8ab12e3f8912951f4b44aa64e15a7ca0452e067c97a912c448859cd69156aa59e204f94842046b4b91d3344aca5a25026d47aa57325))))
(br 130
(k 7 13 0x971be620974d9b59ea908954836aa45d98e2b4184de6d54be6620c2ad0ada1a74b929a534c225d3a5c8cf274a69855aa99087c98e4e936bb0f94aabc3fa6231cbb7cab4121319855e4dae47ca62679215c88f1fd0f06d1fe07514c512a9408932243fd8f3133d622c449ab43fcf29b15ac70892e8ff25ccf5684ad264b9cca896267a6c33d361bd121dd2ec336aa5a325)
(br 85
(br 84
(br 134
(k 7 13 0x1865782c67ec7669f27127f211132266faf92b0c33b936839fc58d9a4da3ca992b41cc226cc33b9726f9f89b4856304b3e4e290d644da4d359792125e90d6462cd55f410a53b87f898750973b9fd8623c819fd373712e4789723efe44caf226930ea38a5c3154a314e68995f613b899b1cc3266a5abe0f0f)
(k 7 11 0x334478fdaaae44795e878935c8c71fc9ac3d1209d9ad04253358789d44d5437a9b2d83cc43e6824d66243c4b4e657b1c4e9367f83b14909222c6b5cfc914851e30cc53f94f6384de42772622958a44b1c988b92251e4753562cfe1e23c58a62893165b25))
(br 99
(k 7 12 0x24a86cdc98931a095a41c6522aad489254048acc51244d55404454da5693a44d9b311418a87f669230d38cd443d379293712652cb6630b13f86a624c512fd0a54487925a4c61e730de4c65a2627787a9532c5)
(k 7 11 0xef25404c509b3164a87a543f98abd26226c4d4e226a713b9fe1a23c44d014c5fa6f1f2935c88f1fb0d093098cdd364bd37499fe1a6d0fa47af562cd0714c9726284dc34c5819014c44d4ff0d11541e1ab112eb93b8aaa6cfd3149898b3521662a952aaf)))
(br 135
(br 75
(k 7 14 0xb91213b8febd0af3b88b4dd4390818436a2572569ccc39faa42e433d3ac354b442773113ad19a84c67e68984989a23995e77282b954c1c5795a5c89daecaf2a267ab66a3f82bcee912e4d17e867a0e0c3074a867d442544094b2f3099f6132b0c2a34d287213287738abc4094a498a524e0eb912948896ca4e61d46157ab41bce65c94a0ea8326e6799433e6a7161b45530d)
(br 60
(k 7 11 0x2a41172154d542a642b9314d11525c9356889acb58b071435788f5e81628947cfc308ee56973215488914a57c2c4d52257562c50893994a1ed5ea96388f68c9447841d26b12b58e14ac55d88b0309958e25ea53b8399dcb98387120eb967a4c184d13d8264e6777ca3d522b44c92240be41bd52628912066b070771c532cf2a22a59e12aa93096262a955f0d)
(k 7 9 0xa558b442c61acd1fa6295ac720e1ff0d569861630d0b952b451e434d1044b364a3fe1a9363aa40df31548a912254cc66a20450d532107b54b1e4a2e41c5071954ab10817c8409628b8394aa91075886195b593fc8130a461aaf)))
(k 7 11 0x12154d54afcc44c9120d698ab52211f714c49fa067f2562b4a523e062874d9fa446186156c85532505d95e714c9433f42f4de9b136af489370fe3e475489fa7108130c9a1ccc32bcc294c85530d14a5e89356849d5a910de40a6d762444fccf9d8e69310d9a92f33d4a25f0d37b0d52d1)))))))
(br 99
(br 88
(br 105
(br 82
(k 7 10 0x8ec3d2f25f290ad7fa5f150c5224ad2fccc39898ab4734891224f2f43d16a720e8c87d2249e464328618cc361e21b157fa4c12b1943abc628613e8459b479568ad8692708924ead3d8a7337d8439b49ca4e22553330e244c56329f)
(k 7 12 0x4544891657c1c2bc9f23286cbe2a1f4950d686a448b122554caa712aaf83d6444a3242e6229caf83883912a727e02810fe4a91622d4e4f8771565397c30a067f0c293a7d220fa99093c04fa62a443f8ee9557c8c86a321853e9386d2265e1f46d225190ef0d879151cc56d6339a4f2f07386c3e0e931314f93141d2620e3ccbc49c8eb648d278083e9160ca449b47d43a6431489438fb504fa9f24e2aff))
(br 90
(br 104
(k 6 9 0x44a9c21e813fc93c8cfa9d2b244a468f27eb488993a4c1133914d45c9d4e29a40ca99687186ccc40e165486b93c751ea5)
(k 7 10 0x20f513ed0b27e5254a8a94983c9c85aa642c3fcdd0f9390f4fc3fbfdf6891431ad2648d152951e22b593fc57c8c4394d3f51ea538887294529ac52a3c529fefb44c641c51952824c97a3ccaa93f447897a3ce3192588f41c2961e7fc65f70d12f3fe2a7e9730d6ab93893115a1bfc8ea9632126cd1fa8ca3c2d94f555493e8466aa8147c9e463fc328fd44cfdf701))
(br 85
(br 73
(k 6 10 0xb31154c4e24c4f5494fa53d67270e69994993c1c3b901494ca2cda283cfc628d10e654a4ef51a319a88629b4434ca9126e829f48ca0a73928b366cbc42ca992a327a8a79eb5d62836c647741e1b0f)
(k 7 10 0xfb5564e2555262c1c4e92315122548fe890be5793a24e3995f074a9254347dc04858fb93ab52227e54bec48c9d120958c83fd564e62c1c8693f7d98a8cc5443d2f4190eb325d649389d2f8fb49d3e1c454a0d9a2a522131434e27b2028c98a41eb699a0cad9dd5e056d75213ea748699a6287719a81c1cfa05fa89315264ecd56a6481a244050d329120cb512632756a44ff23))
(br 65
(k 7 11 0x3f4434d111740ab2f599aa42b6ba2baa8ab61a7ab141a2a90af919517fb164a21e59aa4c57ac1426694cdd0743eb215333408d11fc9f41c3fcfe462a27f2a492a5ac57fbec23c9d2a66640c40aa497c56b22075b5bc4ecce4621d2612a61166a940d01455ff19)
(br 60
(k 7 11 0x24c9b823a4e5e465feb32326888f24d8b2318a42c85ab456b1454a264a24aa9103170af8598b5d485ea2a447926c515a4591e33526718689f23da213e45a942f94a5e8a55688f24e172111647873295270d8cc3c4a53e27e83a7c438b34792eb23d50113ed113ead408314be8b21c4ce329f5288ca2c2eebe7f2be8f14a3ea7e4608b86c8c8c952629434fcff254b5fefb)
(k 7 11 0x3fc950feb32be25489244812bea587955295fea707f9f85dc9dfe870fe21c99a94da18c62852d264e6b4886b224408f6a554a7c294e6668f5434d1464c2115a4a032714b0b488b348d1512d8aa464754a4cd9b4914b0f2464cd4b3713396a2666cfd528f))))))
(br 104
(br 93
(k 7 9 0x48ab43da7449d223ea7c2555a54c144e89d438954fbec24e911fa874f8911193793f4be6a87568486aa3c9f4874ea5c4792e4e90d4dd074893782848a9c972269d408911f5260fb44a7448a7e4dd1997a5d0eb5)
(br 128
(k 6 9 0x2947925e898913c9faab021cda4eaad4a10e9712f4b9ac4bacd5b191275689faac9fab4a589bec20440acd0e0d68152825cbd1311e49c9e461fb2744df6b5)
(br 133
(k 7 11 0x1530520a5289d59bec224915389d4148121c4bd4e4e91924b2f35a951e4dd2749ad444d22075369129507d9b92d7da449fa76b226e53a44475228913f2f90e9d9a8244da4e8fb2f0e689cfd262424b6273f12b0f06d2329d3b89d43cbd4aab)
(k 7 12 0x13548c932b4528730e7274aaac0e2a535849a4493a964282ad4818f227c874b92707f93c841fd2783a4a4b68621e332f5592724f2113549e0e0e2a58ccbd6a0d69754a7412753aad4a122ab0fe38aaa1c65a82a5d5a2cc9725a4bd133892d3faad3a25420e6b4ba1f2d10f4b92705548939133faac3892735a947da1c24743435221c52752a9c25cfe4fd5293a4d6b29))))
(br 72
(br 137
(k 7 11 0x15ac508727d760c593a7c56a1d0b404ca21ead25a87aa42a5763fc545d8ff0122ac51762b67f0b37bec3f873a183fab4f59395224e435312b65a7d9ce2a3ed430d72713f0eb27a09277d9fe0227efb4de16ab21a29c1fd32bb5690d0fe5590ead8aa1645455c9c23c7f93c8c9fbee02b5)
(br 144
(k 7 11 0x434f51a6a51253d606494f524731939255aa742d4a909748e861dcad2c657c1da6a786824e8693aacd37aca44bda650c7d0ee9d2b61f0b24a2b5ea86896c9443ea30d3d443652ad4b88395b25071196a30d5aaec328f25a830abe869a8a1c764e0be57c1cff0479ad7a56c9da701)
(br 151
(br 105
(k 6 9 0x12514b0d14af507aa1a5d1ea6b528f51525ac35272914a3e87f14a8f449315683c91f4d3e5310d647a95eb0b0939526d98a464a47983837cb47921c538f5479ad4ac5)
(k 7 11 0x56c0425a4ebb0a1c545291256c2e4a4a5ea4a5152ee1b2d071868712a5ea24a86aa6524c525435760dead15a579e45694a3cbd61615a5795d3d5254354a7962c3c0feaf49e0e24f0713593a1a91c050b3c838a747d4344365b599484ebd50110f314344965a42e1e6b52aac26f515d86b17b271f435ab64a4a43f94335c561a10793cd45697b154341e4fe4d4e293c8e02b5))
(k 7 10 0x5698b3740434dfe9bc34404895a90d5d98a1773f3fca78f64b9fd5afb13a4365224a86a5c4bbed7604b9fc8f9b93550e1f258586f1e42bca79194a2be0ed362852a52a70869e61e48d292a5f6bb05d94f417d95d2f452a0f0d69b1426e8f69852c953187c2ece95))))
(br 84
(br 102
(k 7 10 0x13110543cd62ad0530c94419274b93155bd43f91efb24a2adea25cab41662282614c498a2482bd5272920a3ec9189396aa30d3885688f12e9338c36820e255cb4478fe4fd4f37bed0598c5425df625aab044c3d2efb9889707b98a549793187a264a2cc4aaac258de27efb40a5c389561c60a2044b8df3187a4deb0b)
(br 87
(k 6 10 0x4155a4a91f0b15a4a840a3c9569a9c5990b4ce1e20b3341841662712629555a7407fa46989853f054191e107a087798aad2ac5)
(br 82
(k 6 13 0x11d494f50771ad1247c6406b26cb44ba763212e9d7a893869c44363331176811766296798a5485a2a40849912ab98c4c8c8f5948974cc2ae66f54e89d1330d2d57721)
(br 57
(br 73
(k 7 10 0xd325d3f3fc8c8c51b5eb0f1072261e4fca18899498b0f5590f69892a321ae6294c3d2e7721a8c8970bd7aa1a79879212828ccbda6464879315ebd60a611072d61e454c521f315592941d31455a6464828d6f54c52f27)
(k 7 10 0xfb1f66f0713f98a5d82b4df0534d4e9906f34d4e20e98b1556951316291222a62a63354c93110f5dc85053d8611772120a4acc4de8f25e8786f479054d65220b2f43c82bd43592f47c6482cc4fb8581c61b414648cc162a97))
(k 6 9 0x43d2f1c497a7f2112e4a9bc98855a76433512e4cc9753882a5d3a8112f699218792f2430f8c84ba760a9302b663058a91925498c158aff)))))
(br 76
(br 128
(k 7 10 0x2ac93ad42be0ed317a56c64568569dca1c364669820f358ca46ad14391c365e790fe4797a8683fabd5a27e91d74399193fab5564d43ccfdf71315a2ece2434fe23cb320c9722a5998aad8c9a64d48692756a273f3fdf687)
(br 98
(k 6 10 0x499feb307f1ce5e89aacd3087c365e21ea2550e24391589ab434e5e0c27389cc4a487ca92fb466a21198ad649324e8ca56ffa092d2f4612766305)
(br 133
(k 7 9 0x96aaa5a897be4b3828810813f896cfcdf617dab49693f12e55b35f612a774ac37ab60b3111e4c4a5af8ab34d5e414af8decd21e6e09740cb43a8772b6a305262d3978b09128120a2259b310ada1c861f2510e44e2e13a9dc861e2943990e97454a8cc44b93a5ea3c5dace5f19)
(br 138
(k 7 10 0x10556a1a8c984698ab898a0aac2acad3fbed9a15aff82cc45a856bfc2ee1a56cbe324343fab5f64c437ab4ab10eb5898ff0ab939fead4660a2ad073ec1565dcd5f682cc42edf61519f9fd562a27f5ac359a71)
(br 148
(k 6 10 0xb350cfb0fb41cfe69869a4f2120afb1761e64f1338d552504bd2e7741c30ab4fe25c5592e930557d8874b8875aaece30d093aae262b60a0feab4159b31)
(k 7 11 0x1e45ab34938cd98bec5a898c9c9ba5ead82c949081fe7ead1f648d6a7166c342743cab64282897ab49bc350f191a62acd330869986424943093736c660a4c456a0a20e86ab56a0972255acd7d9fc5699a335f65461a710612255a5a921528974c444c750d2b50f195d88919a49e0b311313fab47d905989c4978579c64282c653b33))))))
(br 68
(br 128
(k 7 10 0xff156528a0aacfb568d325c2b69eab5ac9c4d64e0f27d296461562ad0e9d0e643966ad296321cca508f8ca1c3e94a5050f275acbc3f4de296464bd350ff2326b634fc278be4f92315a5acd4ff27559350874e95a52cfdf7130bd938a510e4981fdfaaaa049393a5d6a24eff0875a93a5693324f4952cfdf6cd)
(k 5 8 0x56a6efb494929ea988ab1e4ee09f3e8e6bd30cbc0f2ad7d90b455565ac4c4b96a2b485a95f6cd))
(k 2 2 0xb5216ad)))))))
(br 103
(br 90
(br 104
(br 75
(k 6 9 0x4348ca4e127919d49324e8ca965e6b0fa3992b93c149a9fa4d519979350eb193f66e4dd2b20215a4795d9e4e87)
(br 83
(k 6 10 0x14b48d3720a466467e8691664f11e6323249519a8a52246026ba586b4144722692a92aa899c951334a334b39c9c20a734486b4893514b9392d54c95190d658c35170f)
(k 7 10 0x15a9323c4793a575dcdc22d4a22d523fc102ad3fa4445a75760b32b552bb49c1c2a452acd161fc359666715a3e966474987327435a94464e64ad4ab147c9c52d5a4583991c8ca3cb39392713b19818047a89a4fe2a24d652fb48ab43f5197da757687)))
(br 134
(k 6 9 0x22c8ca1d4a4991911940c852eb925e899072a2ad3f88acbc4bc86329908b23c97388971ccc3a0a265555914a22c9738ca4999375d93f4b93b87d4642a92324c9164788ca2d4eb1)
(br 128
(k 6 11 0x24e654ad0724efd043a052e1239388f36a6422e0e52d0ea5043a24da978e85053540a1c9756c0c224358551c46d43a663a7e85d88757a655ab3089489130a7a328f2ce4e6b4c839a9d62bd)
(br 140
(k 6 9 0x3f44e8af21d5a9940c4c8fd4593714b274792ea915120a35a257a52d0f49c8390ebb5988741606810b35e95a25c9322c8f15b51548ad3f5732108f548a723d7a23e06b1)
(k 7 10 0x554911131fd0b40be42bc8742c5793743c9d32b320e7d92259907499133ed4e4baa425d527c87ea1c59c9e2616671126a983ae422635a25524bd052761615aa9a89072048725ef92f42b4d689aa5220b34eab64207d93c0c2248b53af453aa56325)))))
(br 93
(br 75
(k 7 11 0x242911f24be1ab904e9c5324649b242fd5ca2c4da067c8b986a04528893d443c65323d4809eb2746493bf5729f03ca64fa3d45466e858791ae4ead4892141536bd0fa26efd24e7d26d7220a3c90f370e23c90f354649b26eb3c9d5a26c4da1d3ad1)
(br 125
(k 7 10 0x4a5351523c9633f0e6488a91e61f2f065979351327c9a30b9fa1c24443e52a989854c14344a994c4c478775489f2a4913fac4ca0b943e6a2b4fe571fe8991cf22e47eacc7ec34588915693ad143cdc4f9223f8735489ad2c3455b334387f588ad2973512f39aa41fd0f9790d2f4ad99c64f307)
(k 7 10 0x4d50d1a28cc9c4d6322f5ea27440a6a9f689190ae3bd461b370fe5c893c8438a4248cd5ea2f44cab5358c89d172488fa9f6893b4d4998b19dc6499a6e9dd461b0725e4382cd3a5ec664e13658af426d521e57321136898ad8c83f50f5c936a937b466f05)))
(br 87
(br 75
(k 6 10 0x1190f2ad90a641e53e10f909b4fd40ae41e52143e32a90f287a0a7d11997a0a2e49d2b6422b5f23f4b92b55331054c8e4213fadaa61e26c264815cc64878b61e51943ce22b51990aa65f0d)
(k 7 12 0x83a7c90a0655c4f94b0786ac41f3074891913f0d5885693e59c9c3f9f252d279097249caacd5ea62c1c15a49d4b4eace43190b141d522e48cac4a94f8adaa49da47510ad1c553074cc34f30f040a7d622049b5c927116b34c445b155305))
(k 6 8 0x1191170d21e117278c822c8f8cc9e07050b144e7e162899dca787bec49d0f8c84b4d7252830d9792513681a1f0d24e87c6642224c32b424f197eae41bd8656b460a97))))
(br 87
(br 131
(br 98
(k 6 9 0xb1244267414a83ba744ce629b26695548a927c99a5562ab1525890e152b1488999c443ae45052d43a444352d388a5c350eb14ab4c296a74ccda2c5361b4a94e86d0b152cef0d12d58aa522c9)
(br 93
(k 7 10 0x12949c4f90294cd486c64598fa86d4427d2243d722629f2ce4e4d840ae6329709125cf913548c34ee1369d0c64d9f44dc350210e995987acb49d1214c87748c3552c90915c84390d58a44ee4053122e7d26aa58870ee670d408992455224258d5497cc50d081338fe43ccd2ad3)
(br 83
(k 6 13 0xa91368c90d4a5532115294a544890d58ad44d9f222a9496331548912532129687136b18689921d66c910e4a81f28736a64a52a4b12549092aad988f9254fa24454c84951228726240ac61ad3)
(br 88
(k 6 8 0x20d029f1eaa926695081999363f881255a67d1a654854d6c649fc64ccc7e2a519136d340c34559a6649192464a92354aac4d9524ab4c54b266731)
(k 7 11 0x19a5ac345aa440f266c3556a909186b24264b38c9a66682d50e9895a34cfa99324cd3fc04484e21f5313f848e067f489922acc92cc3355664cc55249531207198a881b245596a8c9c49b03ec0d565a87d649fe0220c649f4484e29f0e2242c94da04952822ae4229b21156cd98aa6669d)))))
(br 147
(br 128
(k 7 11 0xa713a7e9e4cd0a53690290c642425899b23368c52744c8911e53a6687f4c563234faac569725887f29c48ce248cfab14587f0ad91a9c4e9555894f1707f91c0d0207123c974ea6566b52460bb91c0d02264ad33498ac53ed3058d0489cd64614e6d276623f52e2d46d14e62ab4fd15a287234fdfb21458ad274554c59a9b60610e0ff21ae9f44bbf44bab566c9)
(br 122
(k 7 11 0xa516654898cbd0536b2490848b4e6a34d4a64aec09548aeca74b85f25ca51fd564c503485a6244fd0ff031fab31225895a7eaa593291625242c6074f91864ab481484b15285492aa708f54a752e162ab34cc998ccc4b93587881828a940da64fc545024bacc58cc5930b)
(k 7 12 0xc926a90c8cb0a945a992b30c95dae4c5193310c555a0a15a62cfcb327e2752d2b4aba9cc5930b0a9559925ac543ca0a2429f2a5a6131276427d64854aac98b4c54b258a19a5393a970a72c5a62b58aa520a64cc666256970c24e96262a94324ad2427753d5331102878815a92e25d92b3858d33262b2516221d5a4e84153aa96289d13a6291d3f562a52061fa4ed56432315a7ecc66620a58cae2b19)))
(br 139
(br 128
(k 7 10 0x48d0d2133462a6a44d213343bac646ab1214b8c52cc975c8a51b48158c6406540ac6d242c9b5cad42ed224b90e1234d287234c64225d9a085245313bc8c9187d1b4cd98a0562d309d988d3b383f54a8b0e229cc64da044790241898ad434fd14ac52ec1dcc64d98a9d3c8ad2d46d09ad2d4e6314a4bbf42951652d66c534d0e22c812e47e93a369dd62c9)
(br 140
(k 7 11 0x1314a9215484794b2f48592a70a75292e9887923b2f13a56c86a2bb29a5444aa5c81479662a2a6c3e62205318984bab4ada9a56a9c1eca7549929d90c2c25491aa443b24c298b142064656d0b08f9988f85a054a29aa52169997e62b1)
(br 122
(k 7 11 0xa90a999a9ca19367eaed0b0a94cd0b4e87e95299c8d62246b9246b162aac5494e1c4a958838951549e5761227915d2a64652ac58a09998b3452ac6170f26296a2621d13538a89c4a944d7611647a6252cbd131311854a872261b50e916295d2a48115331152ae8a998a9562c9)
(k 7 13 0x15ac912d64b14558c52b43b95b3164c2c1c5294a96a1228769894aa448b4d13071a59a687648ad90fa18cd7e9369714b56d222a6c2244974db2448a5e4a99a2a425d3656aa2810a697a4499a56ced35d84aa66ab12ad31a655887d04f2b908769a442a479479131e516439130da8748b258a16a98a2aff1733296a14f2b69a94959722acd33bc8c47899a2e564d852ca44d923153bb25630d))))
(br 127
(k 7 10 0x29d0d193191623c858c8da648d31648d3162c99287729cb910ec921ab18c8c941454c64246d358c36a2c5246698abcd5038c887192324fe136c914b1958d5c246965aa9e1b1513513b21ab84394f0d2cd6a21c2ce332114e1dcfe29687629370d648489dc8aa4291a7da701)
(k 7 14 0x2524c6b6c542c4c49199252c35622b5250a564c349a87d2b49d909f215b217a8529e61b515d87aa3298cd4f91923c8a54a8a8c8ca558c358a0a92ce4319859dc9984853a772ce161fa38bd4a89fb0d465769722625d2a056d0e17253d414a4ba54b385c6642064b165e99bd5f212e912662b652c92541dc8b64ac61aa7)))))
(br 127
(br 128
(k 7 12 0x3f97b2710e41cfe126871236894b908fb4391d588ad204e6a717a3ed0768887335667f93ad40cb2f538b32f42453e43b464e2334b20440c9c869f6434a5c5d0241da246493bed6687083a04d143a9d6a49d672469884ed350317434b308726d3ad164aec5a82ed3717435620bd93ad51e2429933466af466ab48aa1a9087791923177318b92193ac53ed3)
(br 138
(k 7 9 0x16319127162549fdf6cd21a838ad7d90717b254664e2328781ad44642c4fe29cc548c3592163251631914b43c356a0b126a8783cfc1fc914c66a1629f0b559a1e7f277daec40d0d5a94a40c22c6d4dc35622f493aa51e1f621e62bb25e8299aa924e8c9f686ac53ed3)
(br 98
(k 7 10 0x29c828b132505a8c0c122a713e59922877da0a465251522cc872561b316481ad3e43becc91665e87f54c16a2bb0a5868a524a98a1a21f37adaa51e16323414548bd43563311768290e549224dd030ee9894b0d58d6d3ed3)
(br 83
(k 5 7 0xa9152d10bd448bd32bec8690513759a0e8768ad44664226283a75a2c9)
(br 67
(k 6 10 0xb31351a7215cc1c83a6e3ec58912d34f83eb2452b4e06324b559c941fb1740a43190992460e20eb120ea5699072cc52a0e815ac342c5f66496a20ec924e8cbed3ad1)
(k 7 10 0x3443449b90c34329362a49d6891259c945c859c361f1905497a89112b3928c92d441566fb6886891259af6332716a2c493a6e98c8633171a28c9193461a464d1829311f42f6631926f0d6985ca3252512244464be7968c9c5c87948c1df69f))))))
(br 131
(br 79
(k 7 12 0x30d152c4c5152809622643e855642194ad1f6932791ac4fe1fc99aa5154052e263352a5332c61ecd1223083ed44ee1f4464bf0d5c9253d44a53b2117ad193891068c9d226b12295099d243fb464eb1040cd6663f893cd52211999a053568a1c8c9192f9194387d1229d2f499b464e797d81fc96a450f9d90f3517243c6421e909f43eb353243d21335723ec5edb5222e49d25a91266bd68c9d2ebb)
(br 75
(br 93
(k 7 12 0x255213344896a8749c909222f56a10321255929b1025e96616a969928768840ad6320fc930be22cb343c641f4fb6896727388913243e521b1cc425477649721035b9aa330d4d9172c68b103450e23e8bd1730d3c95140c849169cbc4843ea1b2f818993ec25a8749b445e890a1da2b59f8933344099287599fca8a661294a99b354667616694c8440b464f0f)
(br 102
(k 5 7 0x24287aa44097a21f313ed533312f448fe2e43faa4e3150b32f4b9919a701)
(k 7 13 0x949fc3265f15059c544d5a259c04fe2949d14ed11523249daa496c9da3291724d61a8cc54a08bd2e88b2f4d13583fa328759c065e1f4a8c3435b443e9a29d21a2a27f0e6a92ab2768ca42921264fa5c9c938e2b3122389ae5e9f864b44bd10eb33fc0642b5045ab4bd9084aab4bd3f845ab43252a2c693a4d53290b94597a5146d54c565ed3)))
(br 105
(k 7 12 0x2ecfe8790d9487f2a4c921e294de9162a544c4c58b8951760fe37a558a54c3fa565291868b51f6988a4a061abb315f215335a4e37a4437a6c24c81278c5379cd532f08b087c365291568815a84a95a990fe56e1e915d90d09b265775110d87ca553211014c47d9088126262cbe2e22c6357c4089b5494b54d4d524512d5172f26256e5e9b88b99c3e1ab1)
(k 7 12 0x127488be4cc43a449f2f10e7f0f9344ba899353452a90c3c204952a49d153210be1f43ecc454c34d121ac527a465e2a468a743b8c6910c5489354ea561e152991f248487869a2910f624286a44a259a54fec91233ee5e3ec7c97a54d4c43a2cd13f8484b33ed172f1525e9a2599fe4e22657e427f0bd3ea1a1fc87598911168115259d45f72f5d824297d4502731bc869a24a642435628b0d194ace1eb5))))
(br 135
(br 83
(br 105
(k 6 9 0x1b662a90f5495224a6629545c49d5a1f4ad528ad296327ac84409523d4ad129b19ad224a6424ec6d0f52b522a54a931464488e652ab5630d08119240a561a242bb315eaf9)
(k 7 12 0x1222cd86399bc2330d34562c920a9714a44df218a54c4c68c14de2432525f0d3448c8912661b3b1a3274b81de43251667cb148ba43193d4528549ad324cc3ba26c548c343f50d488812453ad10f553431cb499c34c5489213453a9564aec3e5f624456c864a24f171932122eb18c856ca45490214c94ab5226b2c61a544528acab6a8c35224b49da2b5))
(br 75
(k 7 10 0x7ac5cbd0ad3d67e3d62ea91865ab44869252430d3456a4359b291ea24325243195a8f9204555669fcc444a6250e432502257aa9988b90fe3a9314493ab340bd59b0b1252669fbd616434d17e82f64b0b21a68ccc7c9a286ddcbe4841fc244ff21a88b9335fb0d052c3643199d84a99af51232519b310958cc5c859ea8cc84a88c93a90226a40ae4bd2864b662914fb464ebb)
(k 7 11 0xb118a2c61b290f55490d588ad2240fe7b2628956aa4b921ab194b34488989f719030a94cd568ef0d58893aa422522954142331752ac58ad310534c7aa4a869e4be2a626232225a73b26b130eea59ba2e294d10b329444cd64a8c852d45ea689e48c9217ab4e4ebb)))
(br 79
(k 6 9 0x1628cc0c971728083ec8d62274225fb014bb3412133646f5938878caec295764c5230be3f4ada8a956214ab1628a918a9109b91856a32439854ab18685e95b2115acd2624084d9dd2791ac602d3)
(k 7 11 0x2429714b9791548e028c8689368690d8ca972f4b868c4c5895622a8b25e5f0111e09747d56031993ad426e424665e2332123237c4c40a6e224a53e56f379194bcbd6a44c8714a8a96f898d1406426f16f9b96f3792721a9b4bcbd92bb04c4dac94d42d6aa7ea060225521378a6a86a54c452b145485aa1c4ba059210a3696aa558856a94959932948c365ed3)))))))))
(br 103
(br 125
(br 99
(br 122
(k 7 9 0x1663054e0bb27e7392a455b0515a4dc418e7475384eb4566244d15dc4c8988991e8156b345997618b2d18b29177193c929494a39031924b5d252929478c947899cccd419253f41cd4f0b10d0aaa7a3c652eb1)
(br 94
(k 6 9 0x15244b0c730fb050fa28e8914da3c64e6b106b468794f8a92451e2443cc650609730902a9137a8a460a25c5352d3c9cc4bc2c24a39d1cff4bb4d62ad020ce648a7c53d1939a2d62c5)
(br 150
(br 104
(k 6 9 0x2252eb509a62ab4a52768790f26aa44f95a54c143c90212e4d17c7ea0ce622d4ab10bb1cc914ee7e2768727c4fa0e1f13)
(k 7 11 0x2253741469a321fe972a486a327344ac4105334cb315490217654c4c1025b54b35121531919a54a2562b319a3351244c695487f2a5052164fd0f54c4c2661623d52cd4090b49492c1443d3134c4d2228e5b4ad0d15d9ba7f0b0da398aed1d374b922d358ab44146948854c15820771cd22a70a543acc39922831228a8e61e45b52a2d62c5))
(br 59
(k 7 12 0xa9152ad14e22a993442daa567131fa456324346554869c34458da548a54bc654e0ca3cc2c4bc641cd2ed35688b09141a9c53aa58a274a92329768ac45290d495522647925c40aa27f09738902a912f0b56b345288f25c8ca3a875498a1623c99aa51862c54a2347e9e50e12532a3c8d11a8966aa56608d245530510651da634c529ff194bac54f49)
(k 6 11 0x232d12cc68aa49490d8aa32ad15a26315598831cd4f13107194898694d11238c363243486c656621a52a2c4752246516a76290b31453b4c0daa786c655a0e654a3c8e8838c9fa9768ac44755acd)))))
(br 105
(br 94
(k 7 10 0x1ad264d9054f8489529b58b149b87913e4daa4910c248a5e5e24a918289f09bd4dfe4c52526f2b48a5d62ad20a08e47aa52608b66cdc588b14c59b074d847c94829631946c229197acac99bfc4048da4a89669251369dcad633707ec65022045d30c73a389b9acbd2eb9)
(br 124
(k 6 10 0x1ea82844a1c915a882bd582a70932ae97c3552c5131a284dd3426d030d979478299a4bc40a0aa77a8868a725d1a0f4b51f50e234b52ecbc9588726e5f052568ab3526b9)
(br 134
(k 7 13 0x1c56a55d8aa910e388875a86924d5a0f29313355d0e49d058a504f529494a820e34154a4c2ceab8f22eccd26267417aa057226ca70a95c89b1754e931365398a31442916a72ea95832f13b2a55a0f540a6c7aa5c0ea4cce3415492b2672f40a4d72cd03bab53e2ae772e52e1299bcb483a6e3feae774d845a949b8a916a8ca2e7759097ac9dc4488941c5aaaf2baca154eb1)
(k 7 11 0x31582933d45a9825252d58cdc2ecb53150e16aa72b4c597cd45c8b92821dc6d4b522c5438b92b421d26c597830902b966858c9461c644f94e2ae7761ab430482a45264f92541d374d8c320a58a454e29c499c4546af1d282295632d43b14538abcbd0e21c8ecbca790f050b597982cd49ae656a9))))
(br 93
(br 104
(br 94
(k 6 9 0x8392f4911b4766a85cdc5a9222449d2f81e66a9f618974dcbc4b8be25e9242cfd1129b9bc144793e4b88126e8c9d536b109b9b88d2ca9b1369126efd43cef13)
(k 7 13 0x8799c6482c8c9f8a92d427a768f130c12c449ad4fa26c5ac1426e5e4de0b1b16b191374f9455489b4896b1346832aa432a444de96b58e81dd371323a89cdc0ea775487724d1a5a8b54bcbdfb491525886190e6516a5493644963491862b50e4ddb49a0ee439368b0fd42d0e61c3e6e2d43ca744dac4be26a26c7785cde272d02451b295c92910e9ba8f134e92d4a47ec8d62f5))
(br 89
(k 7 11 0x89c3c1015ad265e5247f292b59f8994b4f587a1c5496226c96aa48244c96846c3dea874c91926c10f0d235523347d589fc43ad69347262435623345c95345162435527f216a8a02b52a280bf6920f2992c57b3729628f0f151a490f2d66b4b4399a0cd32d256307)
(k 7 11 0x1820ef474fc999fb3758c3489be46091348892cfd3358af443936498ee21e7727e8790f4093f48a1d52123257c838882c951348be5ea06f48a6c123379fa3c43d5226d6241489a3479489dc8089b588358ef2540522975eab44d8fd45899a5e9b7c86741c875490710ea90cd99c343366683be4408a5c1d3e26df23f43acdca5c1c7ea1d53494989aa7c5691a4889192be5eab9)))
(br 102
(br 89
(k 6 10 0x5736ae441ac4388ca5a9faa91362025ca6ca9ab96a2936509b9bc05fa15749aa4cf1b0b12253a1fc8713a4491a7724a8ea4d530f)
(br 92
(k 7 12 0x5aab455d0f3391b4cd0f43aa43e499a7eabcbcc125e60a7ef520ebd45a6c3d5fa20440bd5364d55146d157c83f6928123a95a2a712ae999332d6a27ea2552262fd1024c54105399d4512a90a6a0523998b8cce8e0de4290214d1b33246fd07a496e26d9f83291a73202589b48d9353f6668197a6d7a97)
(k 6 8 0x3f67e3ba5c41c871e416ce29799a2c41e6626295a9292ccd2ebd1261fd364b87109326ce63fa05f243c9b0a8c950e9325d52ad)))
(br 96
(br 83
(k 7 11 0x2d65f4925f5725ef921a4cd2fa4a6227632bd1f224cc312d7ac4e1b0f07aaf60a0857ac347eaf5624361e43c969fa5d1f25ec14ca21afd07d5ec656a8b1f2548fd5e82063211747525fb0d216f9136859498c889525fabd2e80ba898c9eabd3e60a0e23f5130d232113334d8897eaf56297)
(k 7 11 0x235167c86f54a4c3f5ea9f09f3e5061ea9f3e47eaa4d63e60a971135290f5483f9173741d3ec508c98a35a941dd1aa9499290a53f917370c387c1d3e4ec54c152ed11620b1a4aae77153378d84cd3f1a357529525d173050869de7eb14582a4f95c975052322cf3386ac52e9b))
(br 90
(br 104
(k 7 10 0x11641a143e8e6bd14755cbd8d88544e1e12987a150eb310e1065c99c790cf050fe54a1e6614b166a9ab99e369308c9fa831a4a89fa85041d9c479993759c7fc669693438a4d4496bf47f97b198288f04ecd287cb439af63225a737ea0d6297)
(k 7 11 0x8ca5c968718ca2d630d08786922f9087498938c88708b34ac61aa92020fa8b08f8c9cd62bd054cbea2808f927e86c0486845a9c97469fa8121a7e91d3f522a949ae425d5209729d529196840c3448be4399514392524b5127f6148aa526ad10d42854a1a56972790a5d44a8aa5154990d42a1d0221c3c88543c6e02b3))
(k 7 10 0x2c519136619630d0c30ee9b11256e1a878d8b130c8ca1e1eb308b9893f25e43a0a8b25e89c3d264c57ab91264d85e926589d6360e6439c4912c5160cb2f44cb187b1458843ccd162ae67149a39de362e41c50ec310eb38787709b2d30c9dae52ed1)))))))
(br 104
(br 90
(br 89
(br 67
(k 6 12 0x176a3045d1c9a7faa415280a0f4b4dd1614e2a49b2b25313405460fd1f48d89d25075d93b56c9dc4c86a5b0787a142a5162a58e2a5769324e8593f1498591a1bd532b82a3242c80c669703)
(k 7 13 0x26e930a795a6f0509f24c808ce4d45ea07192ca80c9e0f4b3c92b82849d7a9f1075d98e938985ec4c4057b3724e67519f447835a0a8b5394929649d0754a2c9b87993a0ebb49891a2c8f81ae49d8a5c0caa10a134d28ba3849b1e2610d42c3d0320644d264d50b96a1ec711391907a5a3a2571396c9cd610b9690b371134de9a4dd1313b2b968698ec9d46a5))
(br 83
(br 94
(k 5 7 0x2168086b8c8a38690b0d647c6458c36b62728ca6b0f49e2673)
(k 7 11 0x1134ac22e968592795d544b9530d0e6535162a50b1164bc6493d9cd612b4b91d3f516b123295a8eaa3f40e2b128e327ea5c45aa61b3b2262566b14645db422e4251d551a2568f25755969370d7137e91b0f64dd170f15b87a8c43d527ecb42c487458f6359475786a145358e5189496483a566921c93a6e95a8eaa31d1e12f4b27689a56c7063c4e9a2af2b90c6c59e9621e5727358398d28d9ac8728e1a93))
(br 71
(k 7 12 0x2ec5d994859eca5244939fe9d8f631d2d52576931222ee1a8513e49d46465764b825e02bb48af463a6e1ef3b4ba4e1460f4b2a77192dc9c4a4da1b54a5caa5265b52d1467bc350a49c48a5d7a28d471fe97096a0e16f70b6464a949b1c49947494b2d250151c9e072b0e654976428bb0359ce42c72965da4e3f8b954bdd2649c1f53ebb5e85d8d72f0e72125b272522956291a96a929658c660707)
(br 131
(k 7 12 0x14b4190a296939f57a9f206172f71725685b22cfb270afbdcbe23c0c1f5ef4b24e464488e6ad81834a06ad1ee9fa59ad1a15b20e06ad116a59f4fe2e421cf71cd5a6b54a4c5c89f3e83fa4c9d0fa9f2f8489164d50ea927cd6bb)
(br 137
(k 7 10 0x24c0f796a254649c341fa8517b27519273dd2617a49cd43f527519234fd25767d059e92875493e1355ec9c42bdd4646ca6acf272ce4ee5a07d9ad9e96f724e54b1d266b09fa146721d4624a11a6b1f66a7ea4c4ad464fa15ee24d8e83)
(k 7 9 0x556170343a8c4988d42d0a81bdcc70e24ec484479d8931a50f4702427523d1e06ff8ca5c42c9aa172b9694b9d89327ca32c87ba4c51af43fd7a28cf79da5c853e89328c4f94f4ed4685162439fe46490bf4589469087f1a5ef519da5e1b37))))))
(br 130
(br 137
(k 7 9 0xc5499d50f12d6284dcdd2710aa75ea8c4f952538f52f443e6224d8a8d51b045e893ace5a17a9b136ad13f4de9296aa4de0b393a6e9314db3937a4c8c21d362b4a4aa4ee3d4a2af451d25674746aec2355211b312ccc59688d7a85389ba9d22c50da468598d7493aaa526c7)
(br 149
(k 7 10 0x12726c25d36bd0bd93a06c50d2498c5214934d8c52e4938929bd0eb381aa410343a3443b154621c54a4ea317af717a974d862a2c5497aa317a9753b043fc3d493a4d8a91538795983ea3c3d50362a0c93a5d62062a0d4653c62d1d1e4bc0d5a08747c0c43a4d52c7)
(k 7 10 0x1eebd24ec112537aa42a5260a96398293182bd8c90f53c85b1deaa7021d1b2554897a4f190a946c95761e4b1206ad10e4692692aa58eb309b58966136a9122c76297a152c708da8aec6098a31c5691abb31692931821e4b311a9b5daf632244b1216263274d98ac10bd93a161f48d112bd4daedeb37)))
(br 135
(br 137
(k 7 11 0x5d87b59a7463859cb459e6abd5da7c968b33d9221f4b35ea8c4ed866289db14598a7588a75ebf5461fa7aa5a5ea7ca5a9c8c8bda5a8d823d48c89d7e8a762ced8e8317a30cb3548a910635a7d823d41526b53ced8e10e122c57b98e53cecadbd42394e7baf54615225a7ab1d463d53e6b1524e95f59cafab6b3c8c814f9dc54c3bd6d652094783acd768d)
(br 131
(k 6 9 0xbd11a62b0c61aa429422d862e487a5a7ca741b042a68a4bcb17a8459ee8d0f756962839db1c548b92f53e21c7d2cd3a0ee4dcb99daa43ba747ba5e4ecee35a7c2e67643acd1abb)
(k 7 11 0x13e464c542d4ac106916e764ed62c7085b165a216c17a85f5e87e98ab10fd4bb048693ebd9da8c25d8221b3b08d3589758bd58e11a2a48d86cec852f44698af55184bb041ec839d9212c5eac72764297a23498c2cc57aa8e6ea710e087adbd5462955b11a16e324366f3b24a236b6f56381dc87adc649697b370b94dc8243a3576b3)))
(br 140
(br 75
(k 7 10 0x304b128c6193b5892f35b1c5187b588811d45e962694d8c7418bd17a9b1dcfa1761626963cec58cb42c4795daf51e26c5d936791068714e41936a32ae1dea29697ab186cdc529720d2ad15a549628f12d0a39dc34d2a7638870faa329c5ea6c81a5a5e9ad832b)
(br 70
(br 99
(k 7 12 0xd249cdc5364629d2616c832ce076715248ca38ff91d6d662a4bf96641c0c54a06ff49e56246bb838931dc870eec31a66f2111e59861a9c54586a913abb3b896a94d205d9da95272f15b968a79d95b1cc53ced2713)
(k 7 10 0xa596593af48186b1dca761841e96439470359aa41dd4a548a52a52620c771ad3e44c99a2c89917274d85ea068324e9b51b045188709b9090f471463f6cf27598296a9274ef472ce2f567278985ea7c2765a28d7a9b12d348b90dd2628c9d1e57ab30fd8995190949a59de6e1fe7909dae4b65ea7c1cc69499fea918643a760ebb))
(k 5 7 0xb12f44997a43852cdc1cd02bd51895a94a381b048187340d5a1273916243c0d3ac7)))
(br 75
(k 7 11 0x63c344358263c8c1a4a7549ee3ddfe27ea308d11b6d4d57af74d93514ea90d235a7e9b11e53c9c16d365ebde5b2b0a751858a9c3f5628f458f70f79dbf50656d760ee34a927aaec8691a7b86951b040de31a354626a510c63b8fa8d7baf43f4d20f2bb1eafd3bac53626c58cac58892a6d277ba3c7bcc42c54a618ee4ad4e418045d1eda6d5897af74dc365b37)
(br 93
(k 7 9 0x28cb91466912f21b2117aa4bde6e9b1379094648449cd2a3a4acc97a421cdee1732f1ff2124e39bdd1e484912b448a7cd61a52f48567071273dd3e21ab3aa498a749f9ee9f3b859dee4f1ee9f0ea9f89dcc4a69fb6709198d25ee774d8b926c549a56713)
(k 7 12 0x26c41e061adee29d162422dc0d66a92564d8698994e44c4dcdc34a9c4ad360d26b26e26f75e92740d66a30458d67bc1d13528899ad5241d131132772b35bdd3e1dc9ba4f2144c628bd89a56f74d83de26831ee93a6d46c10549a50351a3625689a8c29642899034ed46b32d851acd16c7)))))))
(br 98
(br 105
(br 131
(k 7 12 0xa92bc2bc45a1a12260d66572d54a1c4990e17a9124ca512b1234b49aa425a7aa458ea7358c12a496852b04917aa9d1615ef92a448af5372f1324894a0d63da3c8b548245532d2024d522bd4dbdc10f2b53886a9d1606d96c348a93754af536b1)
(br 149
(br 123
(k 5 9 0x12d9ca2a42a8c9f1dc529722b4b980a3c98896a826d1e5626089f141458da2e50a48af6029b)
(br 151
(k 6 8 0x60a4caf15258af49b8932bd0e162a74dd462bc8710e9b1524a50aa7ab8af21d8f0d0bd4c8bd1b572488a729582f5)
(k 7 11 0x162c704490eb196aa45c9055489b58af458843ac58e2c57b0110e82bd4215824894a549011841858e9108330a72c118230632a9518bd27c43b1c7707763a1a5490aa709e14b2d2f5529b5883bd5c60cb4f50ee47af69737048c04c1518a92f5620469226f5eae60a304b1153552954e0d74b17229d2254c143484394aa98ca8d1f27)))
(br 155
(k 7 10 0x25aa918258952c709b519721469b54854a6d62bd093638429724d5229b09b48a8c54d5d4dac57b0125e519f212751a4452b058e1e448d22a35ebd426d7222ca711aa310622d36a56089f29442a9c3c92d2f49e9b5888722cada768f0a722d462c4f799a6d530d)
(k 6 10 0x15249d62bd08aa4eb13dd7b0106096254cbd0e7bc34489825484cc2c8dc049389160bd58e7c8458871c552116a52158222c855881ace226d0ea90a94390ac110ab1adcbe1aa7))))
(br 130
(k 7 10 0xf2bd579030bd479e58eb10bd5897231e6e26e95d044ad7b3137aa42be5681b0424516859662069117ab19592b29c48ac58e18e226572d063cdd0631cf953a7582f517a1368796c53936bd1f293548f9608f92cca709b4f848a6d5211aa71229b5e838aa567271522c4915e8a959d1d5e21c9311ac112d2f51e48d06b1037af437d255a1adea2f4a3bd5060f5539526b49a458f13)
(br 135
(br 137
(k 7 10 0x24cd6a91624889135926c70875195e498c758acc2f5462cc5ea455e2cc59a643d4d691638969ac639f286a4d828d09f2ccbd518873dd5e3d5353e5821824894748c48cd4c21324f97a53ac49139ced8e83)
(k 7 10 0x2457aa30a322d3b86b042c5ea9db1c2c57a9a858af4f912258b1dea28c8b18e54885608c7588c7235475b86a9c1e55e21a7a9e58e0bd8c9ea9921aa9519193d4a914a56e5a07943d6e1a7ab1d62b31221ad8e2968b6085ca2dee116c712652d664349121ab945abcf307))
(br 140
(k 7 11 0x12f17b13034acd462ce26c72924dd079a8af28d1363a0626e9326caf28e1ac10b15e836944611e41e61a5eac55e4d45895e0af4594b5751c345195f036081a4a3c0c3ca02bd5185b2f62643a643d4af40d46c103692d5a35a6e4de46206792768aa06a317aa72928697a99a3853ced2b7fac58e83)
(k 7 11 0x133015ea8c898f79590781907137135e8b310726cb33ccbc16d7a59c4c5ebdd72af1462f5318991348b1c9593620663d747bcd60e3dc4d8d63de77351ef4915ec7898a52bc57a6d130c74dd064da8e1ac1)))))
(br 89
(br 90
(br 128
(br 68
(k 6 10 0x1f48695b524aba93377ea9443493d254acd0ce29235c9e5e31cbb898bb4399a932f44ed35838529ae5e519276693523a83a8f192169ad2d0f03)
(k 7 10 0x23a9bc9c8590321caf4692352c93a4623b67a5abce32b17a2bce240ca5abd1b0711d3f48e9fa715783dabd7b1914b296878188d0b7270f243c65230f643d2d5ead24e53a0e2564863283a2c19e0ebb49927464a0a3246697078183351a9189394e8da5cac91837cd6970723a81a6a90c655eb9))
(br 134
(k 7 11 0xa92e45c986438bb2a62628d9a8915a5c8af8c8cd1f5fa206871525dc4c34a06a30a0c0d527eb35122e42e4a744e82a914e97c662a46cbb24a8cc3caf10a57a8c918a91fe6ecda8a044295e81810ea9a0a1421e830328e4cabe5e4ecaf89850606a9669c41d6323f481c65724ad072322146924c87ad9d42c33b40ce3292569ba9243c498d3379dd455321)
(k 7 11 0x33a923f51990a4c4668e27c939388d53abc21ccd408af40ce249c544fe81087818a59ed5e7119a21cd221e0649aa55a2ec2bcf243d2c8ac4c5489ad2d5e21e067115a54c863220671204a6a3a7915e2bcb62044d50e714588d0e2875dcbc0f62da355f1324a126a4a2cbb296afa6a3b211514094b54b357307)))
(br 130
(k 6 9 0x87b343f692bb08d988938b69348d4738902af24e2630f66885a4ecd11329e4e9d4088d2ec40a42cd5c8899fd0f2ecc71235d98f4920d62f5)
(br 135
(br 122
(k 6 11 0x24f134c41e53a56d0b66a04ad80df6546d2c46d6d0b578a3c4c51d1b070a3c4d5b46a1d76990874688d3c81ae428d5d99ab905da66b633506b1)
(br 134
(k 7 11 0x214bd071061ada3532234795cabc46c11aaf30d6c38a723f441c648d30ced320eefd58b1c9a83b9265ecdc2e5265e95f5b8c81bd0e990ee83ae51abb1722e4b12b6897eb349d9722b44ed8ea3d8626242a0869486a33b9b84999c44926c706d498a54c9dc448ee87093638ad43826a64eeafad8872bc21cafad8bb83c84448871dcaf56c4d1aa9)
(k 6 10 0x3b97acd2ecb0a32af165a590e52c52e27191518cae4f21193c962235533b638a90bd44acb352624c66b3b6689909d2b52d2f627192e43e5122a490d555a8ca4a51d5126b3b5ca357707)))
(br 140
(br 65
(k 5 7 0x147898409b461438f2af13945441d013cc0d320c2693d41f67647c0d62c7)
(br 84
(k 6 8 0x48490d2c2dab489b1ca5857a069252d2390aec92c0c9b8c32be5e29ca8cde430d090a4d7621b21819134855eb9)
(k 7 14 0x938bd9b94b83aec4064e17b3729207b1bd47015e8f51a6432725e89a43070de875d88b2ec90a5f0d6390122680c1c4bd134850d2d822e6b6da5d1c90bfc2369b22aa596cee17c7128f0145c8c80a4e52e0e07980d2c80c4c56e0625a592b4c25dc868e6f57a649388729713368379d49085b52e0e933c855081434b649d4741d37909e576b9)))
(br 128
(k 6 10 0x21aa58fd8985b24e42a6c95a0e8b9088b26d4609ac1d264bd36795cabc4d4fd9b8348af6715e3d4ae12693139387f06b4cc860ebb08b2ec83abd72cd)
(k 7 11 0x24e5b24e2b8fd3baec89a42638484b6ad57881b342265b57ab5520f2af2ec1252dd452957a06cd5cc1c4860641c9595783c8513579073f51309b9b8b983c857648457977130a52be4289aa58e2ed2f18f0318e52aa5470d12798a4226ca3a2d5e44c93a0f215d890abc90aed72f5))))))
(br 92
(br 131
(br 105
(br 134
(k 7 10 0x930f7529262c54e8b077ad8779b88b23c939788f24c8b99aec3066a10e9330cafa8813e427b90e93126afa0cac668bd29281978f512b40abcda19b232632bab92b081a4cbc8c91a1dcf33712b3bd06421ea0ba795792b42a044294157aa45490abd1ea5ea2e669b)
(k 7 12 0x874a46692f51d41aec84a0c543e4bda3a932515e15f2f4695a2429b6689124c9b5ecd45382ecbccd5785899a48abc3c92b505ee43a4e060cd3dabd7a7d19a0534ad1a873dc26c9356829abca89dd1b2108d57b355210a3dd2624297d452957a3457b35f20f695abc90891588a922c8566a6d7b31052d0e909ee66aa4929ee66be6927a8cd2a42d8f64852f5dab4a5818a915297969505ee66a6d7a8f))
(br 90
(k 7 10 0x9324b0314d499034ac5345c9c20c46a4d3f352a491840d2ccd9a83c8bb354994b33417527277c83dc8740a4c388f65da7e067d1521767ba7c5d9eea94983366a710da26b01455028d28222515a5aa51981a3c5397614e8d458bb5485dc84f74987bd06060f7a8a3445c655f0d)
(br 135
(k 6 9 0x46b344983ca7ce217a869ed1aaf1263351321a793daa4434f23dc794688d608a7164908533cc35528b1354f952464a9868a922c7aa7c30652a8a427c95d27751869dd1abb)
(k 7 9 0x5490d4fb04cd2bc6684c59abd4355e9b07d4355e4c429aa5ee4847d15f3166a2c4f99a28b493d6424cd21868504b690a3e06bb1036083caf50322a909525ecc40db214689322c9b3cc355e4cc99aa5032670d0a940d1e86c857719))))
(br 137
(br 90
(k 6 10 0xbb23ca71fa18c18e93273f5f21faf708cc864e7bd9418315938fd7bd253e21ea70d6f70fd3364365091a08a722b272ecf740d25529310d438fd42dee42c634354eaf)
(k 7 11 0x7ea6d7a30552f7098af50d4dabc3b8909dd524faec46d82153471372720d5e48490aa5771907ea4cbd548910fda39ea51d2737be57607ecfe62a90fd988fd3ebe42173f49e62bd57c145393e0bd3d51a9f668bd0f73b94e935484351a27dea775d8548ea94a828d244469ec21a8d3da9c469fa2361a5e87b21cf74fa0d5f0f))
(br 122
(br 105
(k 7 12 0x1ad4f7c81aeb72f86a9c6684d91f2f484cd7c87eb344b99a8f5e85392e4dd6ccd2b6a888b94c861b370bd182aab353612740c9790a34ad0f94db344b8974daf4d640c81a344bab44d89b4baf4484409b52f4db351e0c297334ab94190cbe1b2b)
(k 6 9 0x4da1e591234d9212c44b96297c66570d1fa868fd23290c352e82b042429f4366ebb1165d9214348f4b849d3e57c1447a5e564ac458892c57a55e56972422bc225f25e9029795c1536cd))
(br 134
(br 149
(k 7 10 0x4d8cd60a5c1dd82484a94bc0c4d8b12d88d9083ca6c97a36aeaf1036086d25c4b89720c79abcbc40d061bd2f2157c6429eae22c973dd26106873dc97818f725c43a9d5eb5058a1493ab890a5d7a2064995e87242972caa71354b94a1e437595294d8b52bc94a154f57978204ef3b103306aa266a9a0a4c98941b2a6deed3)
(br 155
(k 7 12 0xd312e34d1e53a24304cd4b8999fa4f22da69b11b4b976698a934ca48972a4bba8c649b908fd2a4d326d9a34c4fa0c9b7ba4c6099a7b8cd87846642c1334f74b919233213f50f5d8b13dd0f0ff468f74a6821d6a321236485ef490b1538f73353757699dc7b89b668484d641a5c469330eb21548811d5164ccfd42a6da6bd)
(k 6 12 0x4bd5f191163b9337bb4c0ef212c52e26cb157858a5c419621064bc84872c6b6af8c96a24c4bb044ba42a92422b5194391958abe1e2c44585d4989b5786b15e9badcbda6a7)))
(k 7 12 0x1a6774644295e9b15d468b534e3a2d59b2b1ee5d92e12146b044ba42cd1215dc649b819b259dcde4225d273de56b549891a332b57a7c334af46a3215e873dc42ece9724e7b8630da8d4ba3d6a10e7b8f73b9f46b127102f756a3da70323213f4ad2e9b6687ea5c4b95f2b1ee8f09198937909374ad9a11f2b7ba6da6bd)))))
(br 86
(br 131
(br 105
(br 88
(k 4 6 0x5250348af463a9c1b4793b848aed7a9b)
(k 7 12 0xcd47c0cbd05a9ad865786199a8f5d8af2ec795e81dd5f2b63a64418f60e656e5ef535823e4f010d6610ee0f34944846c8602bb5e9251ee3c92f5d9f43d840bdd2f5da3c2d74d515412f96a24aa4a032152d1e4bd766b81a44484ee2349157825b21928c74869273151a492d92a44cd4784892b619ad4e21aaf2f49697af7098a1a8157b3440aa22aa11e1a813a8af94c8536a9))
(br 90
(k 7 11 0x40c80b1c1c447c060624280c0caf207234f8669ec90aec1c61a832028f63a6423e0657a445d93e23d8e29cd20e68d1fd264647d1f3554355e13a8acd423e9292c9c43a43190792ecd62347f47c06068109f6188f5d8912ec4092548843aec9f389ae061cc40c8f2da1c2967335c8459d0335a4526a9)
(k 7 10 0x44cb19db1c18e669ec639ad3e1ed5e31cbd1ac775d848abc4fb3446676c741c3c6183d93699041937235ea4453aa55e1065b08129d52489ac9ba567b9ed8e2644dd4b23c619ad02a915213c631dd7a0c28f1de0663c8c7a8a8a42a92a2913bc3d768d)))
(br 122
(br 105
(k 6 9 0x26b2763a8ccd03093f374ae421dc9f2f4f24ad0366a6406151a5e23e43370619b8ee9388340482a252f2b5e835d6c1a64e978ad9ae433720a12e5e49d462a244c9c30a074f35cad8e91)
(k 7 11 0x1228311a29677a3a4f1329c48a6c20e26226812c60a26c9f1632b4bb344dc94a1e86c4cee122484f211a82a4537370773c8571dd1b135eaec42cbb48848c4c44e168f43cf20bb8994e91468912245894635cac4887b58a9d2e26e89a57051359ba270f08f1cd03047c850d3092b4bd644b93b4758c6506c7))
(k 7 11 0xc717abb20ca74ac282915ea6c4d88996c9b5790309b9ba26bd5da342f5762068f20612ebd2bd0395a0d8f1913e4355e46444922973dcc70da4c922235028f81ad449cf75e8c753819a5d83ca6d2eb13bc34c706b11ef74c836a6d6218cbb23d22bd9b8772bc4b99a4995e9f12e57b1c638a5ca4797b8f73b851e4f21334f747c0c25dee518a325d6218c8f48af656d3)))
(br 83
(br 122
(br 105
(k 6 10 0x4fa64939211b65618e90cb490bf6620ba4bd21268daf92162046d4854ac7358529ac93a8c93be4fa1848cd95212144e4ba2573951a261ac1)
(br 99
(k 6 9 0xc124444e762c5fa07d4e912c107e8fa8130ac632831228d1823f5620d6c12c61621e0d73b8ca16c114a1ad0f7e94985ac6b655c58c64465633b10d60b0c4158258c9e5697)
(k 7 11 0x9786ac458af44c828d1a995e84ad2f0d12ebd58abc204895e90b098a8d7a458b125e58abcaba8e1b1917a466427c851d6c8b86c3d0621f5b21e77216f90d64d89b29687bf4ee1372310244c6486c3c225373731af4859fa3e94a163334da2c55c635e8a314158cce1a0c6bd93cad2ec1)))
(k 7 11 0x8caf4868b15eabc28d7a3f50d1368c9fabd4bb045897a9592b07d8ca4c61a56bd4bb1c8e9fa46d3e46e1a1fa474fd48c8444c343e9223591b89a42c749848895a2d62c74355e232859f44284d52713116633eb04458e6236859ce26895ead428d8e484895a92b1373eb1c49c34264ee49c85820fa57b1c25cee46d2b42c3562d3))
(br 105
(k 6 8 0xaf04fa664283aec49c99a03375190721b6552b04132cda390509b672033112251a3e4e48444b34a889180a8e6e3360ebd)
(br 93
(k 6 10 0x4145ed1c8284c9228d5ec9c13a46cc4fd91844d3248a428d4f83bac61a098c8d228d1221d562123a4a1ab144a5d7b3721a2664307)
(k 7 11 0x9b90566af42f52e1023eaf40eb232257a0895e91723868772668b246bd95a5d9ab10b10cd9ba8c2266f27828b13e44cd630d091cc444c3562bd102274506669fc35624354a10d40912b15ecad2ec112382923416ae33513a3823c14aac4e4e102c117a1e4aba327186ac52e3360eaf))))))))))
(br 99
(br 104
(br 122
(br 125
(br 88
(k 6 8 0x7f8d90b51e4f3126649c32cfcacc3e1611e25cab2fc9c329433dc3e8f2d12a4b93a2e94a1530d1f59329)
(br 93
(k 6 9 0x4a5599f88da242fca66e253374d4c993a8c9b93793c14226b29488913e7e97e3613f3551cc993a5427d1a4e5290ef354e89fa8f492b227448a7e6a2768ec5448a92756713)
(k 7 11 0xb694f51e4f1310237813b3f43d46c3528899fc9d2243fc9c26f5944a4f0f55830946a503f8df3f89a756643c87aac87a8c89acc3892a8f54c2c2268d26a9d5589f166875492d26a948879ae5b13528c12a4308e61bd533f26b0f2524b529528ab9ac9d46c5)))
(br 100
(k 7 12 0x1b4b311a4de1a16683a7e6d1c65aa90a1a6e8f54913558a514689a35670b14b0112a255464dc4ac1d522268d59aec25cea28c97a4c34a3cda0eb0d17428c3a9ad52859b5221b445c4d4a4dc5466e93d7c2f9674f262a294f17d3badc3c2cd464a461d7d0f35cbc4a53797a1f1346883aa442cdb311272630b36a3d2aa70a51765a0c293d34fa0c27f07594aa61a4ac7d4b5fab1)
(br 130
(k 6 10 0x2ec5da4e4c616a70b385b041dcb323ca70a723ce6933682cd762cd4f4726244e9a23e7e4ad4f59a4d1aa926249d1e2a50b598b33eac41666d46836aa436a4459a365ac5)
(br 135
(k 7 11 0x8f0ab97c1c55a4e1ed522b72f46a9c9395256c2cd5727131419315592efd0a73d966a9a3ac43290d20e9d3c883967214684acd496d666612efd0e27ea269d097389fab1166a914e29cb3908b389a368ebb1339b92dad883087adacc41d5b46a9c9b94eab97852cb5624b414e59a366a1665589153a36734789b145295258a8656c5192aada354e11b5b50c97c95670b)
(k 7 11 0x14a4491ac515227e4e2c531434c52fc1c90913a78b13150b979dc4e87f3f6022a5622c42590f2f44d8a830952c6622c61a2344e91b132c58aa71124e89d5d883aa4b329cbb949254ed433f495a53275893313789852ace5f0b2661672f85a7489852c4c4ac1cb3459f32912e989278396617459d1cbeb12262c51320f2f458b124e9ba9f132fb15572d)))))
(br 129
(br 131
(k 7 13 0xf23098a8cab43dcf6a92c43dcf6b52662b435ad6021cd629707ba3cc925c649ad520fec9588831028f129469ad6a930d662a0232562b30b323e460f648a3c935a8931fd9212a58d7c9190d6492261cbd2ebb202464be17d8a2521ae66246027f909625444951da8d3c91a5b270c935b0e5eab)
(br 89
(k 7 12 0x40557270932528d276423256282cdc8ca0295a2e0b1316767b0c549cac58a0a6290ebb20b0b9ba3c20c41a3e324dc43c6576234b14158b4f0bba198a26e9dca4bb137618b543c2e4a4a491a0ac520b0b9590b24f2380cbc21a838c9251514693b195d846c158aff)
(k 7 12 0xc118b23978b52a458a5dfe17c5488cc05566f0932c676559fc3da5e3792641556c59ba0c14b2f14af7928a58c87b98aad29e2750ea910eb51052d69e43ac421a20e32b13dc8cb14f73b0f9828439ed6b0b112434c312c5aa046f4b919234c524646bb9b84eaa4b13150b3dc58897528a514a935ada42c4a9498612a4c57bc8e568f)))
(br 73
(br 150
(br 82
(k 7 10 0x11309eb330411ef7227299daa41b4715890756d131ef3749552c9226858b35490b93854cdc7ba4f2510eb325e58a9e8e23492aa492a272735ad42cc97a7f138590d948a314e83cbc838d71362aac2c54e97)
(k 7 11 0x1270d65ac4c2269d5d925549dc4cd564ed52830da12e6d175122770d94a9c2a4a782b142acb1314a94185d9625593b54c4cee10b49cdab125285aa485a52b50795893b54b156605b54cac5a93a3898a2b26d54c94f947a1c2a4b12d46296a112b558cad1e257275393f8984aca4c51564bac40d68d54bde0e73))
(br 130
(k 7 10 0x131314ad9cc39c64316762348711a7d97a4e92acc598c5488b343cdc5a86d5892e3f49898a6d235522c4a9478612a4971829898a91131938977f9cd4e1fa97234a907db2c9d672b07f58835a623e4fa59cbcb2cfe160c135a6259a347d9493b28e4eebb2928f311f259d2498cfd8b13)
(br 140
(br 127
(k 5 8 0x86a9c4c4b39da368309d2c566bb25e41b142752e2cd6b01)
(k 7 10 0xb793f130b35892e5dcec2c69e3144bac6765bc42edf4d89a942eca54792ba7a1c117474edfa166bba6880acd2b8ec9c58889cd533359131bd562ca8d1f576133b393386ac5139dc1c559662cc59977654e96a44c5a8cb07162b345907304b3176979d8a916a41b04970fa25c85aa4da5aacd0e2ae9d13b252021664794eb585d34558a74bc744b98a29eca5ac354b2f))
(br 100
(k 7 11 0x389532b43a0c93a5ea710193894cad0143acc4a52339a4f0729a246a9868f92cdfb132164fe5625cbb11a738392b17655c1e4e0b35d8fd9583ba94599f47f2f1760da7395a3e46086a965e93a9c93cac589561f57707afd9429d0710b3dca93b9513f50b27cde5e1630726eb33f90749c52a0f5f0b1958a92c60e41def230a52c4c221c6954a4e5dcdd1f3b)
(br 145
(k 7 11 0xa52a47928c3994ab112541ca324f2124e7e9521f58b133785dc4d3549cfd2a420e793eb165eab07d1cdfa2cca723d521fb0144e4eb514e4aca7153074a90727293b1459aee5e41cbb21a27e0f29908b30bb9785d9bc959764fa3b144fca62606954a0c1a552a704a8d33b549075da3dee8d)
(k 6 8 0x37c9c43506474fd2530d59a1c869fa5361713089a366a10b3ec4e9a42e3a49c7cc4c877ed24859fa3f6d2277212765dbdc598fb134691d08780bf64eb5))))))
(br 150
(br 52
(br 98
(k 6 10 0x3ec8316649cbb5194e8d11aa50b329cb106f7da949594eab938ab5da2c918548a9599bd0e0e65da8c5da9d1a20a89a3444e7e98a4683a54a75583ed1351a3489aad4b0f)
(br 88
(k 7 10 0x2f90659b248925449cfd9fa5e970ad4b8f20c93d92e950954dd92a554a3c1f659c9cbe3f91e8b1464592e25d372549e23c85a4ea31591f7478ca5c4b91ea93293728e7e8a957616fb41c3b9477dd0cf622c972b611e44d6e1a89a0e51d0ba19cd4f0f)
(k 7 12 0x3ec8f14a54acc05f60bed46295665a82564efb44d568910587898a1aa1934894b883ced5244c939524d24e89858a548454a54276a9978a951c342a6768591655c4e52a714e22626ab4a73983da9c4a5068f20e41c7b53c3d52f715248883a9d1a41cfb4a8a72d44bab4a920e7d95295268122ad2555612ead5a88992b3546c1c28d133e55a2a52afb948ab3ec89ad512bb)))
(br 59
(br 123
(k 6 7 0x30c5386d21d63390c55694e21e8b42d627307b42e4a2348322683b26760879ba26a387aa443a0a244a92747c986a74682fc4c48c1d92bb)
(br 133
(k 6 9 0xab39c3c87acc4665e152a5166871ce1f4320a21e1e43e33370ab52854a1c55a9566166c91624e912ab9fc4c4392a58a0a15c5284a995625f1be262949509544d641ceb64aac61efb)
(k 7 10 0xfb12a5493454a249d14343a4650cb3939273f44b94a15567190da3994aa987893cfc8c9fa295530f7dac49b8b1838ab2ee5e2c42ed0e6f162a58784394b250de2cd572748c55937152b34394a2ad630f27e29452ac61efba3b141774397853aa458b161e1862b66b52cbc539522a57662a544b94ab1838ab1766f4bc53e6a176a9869670f898a91f3271623160b3f14a628872457658c3df729)))
(br 123
(k 5 8 0xb52c51e4f272a514ac3089a0f293155a20c8f589cc4fa0e21d3741d1ebb)
(k 7 11 0xb121ea926e83a1ebb08f87895839cc5590e5187f23d621fe26a527661a86314bb9b9432ec23cb31ad4b2f18a9583893a7e9ba8d0521eb17d9270d74324efb14ab30a941ac44694a2953e87b1441cb3468c544aee27290872965e08955852aad8b3f2f8a514b3710e10ea52c4bf3f1622c50e17c9551c3df610f3daa4ad1f6b10c5225523ed76205628703dad66e314b1958b17da951f0b))))
(br 59
(br 164
(k 7 11 0x7e963470fe7e98b0124e4fe270b0b15d83eaed0125ec555848cbc2a69b133145d8bb538bb54bdd1b230b3548a72ac3692ea512ead80855c044b879a8ab4a95d897aac474aa3686d979fe97588a714b370fd979feb362c6462a4a988bb2a5662c4c59b89fc2c42e7ebb89c14153279f853d3f4aaac49e3aa58084aa0aab24e49e9e49e7ea36284fd56950eaa95d87d10b36d344794a49e9e7fc7562fb)
(br 125
(k 5 7 0x3d92949c86c668eb11622956651d0f51b1444e7e2561f0b)
(br 100
(k 7 11 0x1072a497a1ea70a9ad8fe5389ba2c871fa8c88ca4aff43d527ba3ac453a2659c2c538a783851c3e264dd0744d52f710d87886cdc2548d87c4eea1ec1ed1a4ea9ebe2a41d5523ea449509153929545528d06348a760ebb)
(k 7 11 0x2ec9f9feb114e5da42898a72edee8d14e5d96209d5d9528d7b85288354bdc2a51abb054d6d2e3cac4399222c52e4851aa7869353f4a91e453a36270f07faa5062b4fd59c36c352e15a4e9629713aa8a357610e832358a25e87a3617190975385755262a0c972ce4a314b129c4ba4659aee6e29c39ac458a16a92ee2705))))
(br 83
(k 7 11 0xc5415192322c61e732a49a94a7f9473fe0a51ca53fc89cd422ca3309530d8787f8ff54a0cbb21e7fa2e468d242589fe474aa91b0d87a0a4cc534fd07b28cdb0d58d1e32970bb4692e2471316319a687f43d2f8e8ff50d557e82c52e4b2361ab52624ad13a2883d44619a88d1b507ae9134669a5549744d197e890bdc54a329acce1ac9)
(br 93
(k 5 7 0x1ec8e88f25d5a1c51ab311e469522c52e25c47a34c94ac1c17d2313)
(k 7 11 0x22ca3146fb04abed5a54a3c26e7d9fd4a54acc3254a5a8a30ea3f8831ecc28f568832464dd9248c30b25068f54bdc0befb20d4607341a3d5a11a2364ea30a346a956620c41a3d52c50ff32449cbe5aa9516324628737e952835184ae93234dc21c7b3095283086aba7e9ecba2b48cd350d3f68efb24e20d37308389070d54b251e29443cff7dccc3eca6c655a16647aa61a26e7da0c8f7ed1d2eb1))))))))
(br 98
(br 125
(br 94
(k 7 11 0x55518e6992a41cd3224a998284aa26b68a3b0a6489a09840fa32cfc91bfd470114628e7e51e1e20c44d04938fb234f84fa0dfeb1037ab4b14591514f2fc8c92a2651e4e24e5dd3c5dcfe460774ecfe2a6f2468abfd462ec8925445507379ad3e91)
(br 122
(k 6 10 0x28d130a313f418e287a8aa422620c5f519be7e8395b2531352a444e93e139a3a2d4a03fd1d561172737a7491828489bca551b041129f2e8a90f691a3854a1622e8f2d4a54ab1)
(br 150
(k 7 10 0x1dd0ea90f289829ce7498283ba1d1341552710ff8290f3fd4643ca4bfc8290f3fd476134a44529230ee6f06f9f9cc3593f43ceea528e2f92a53bfd4629f230ca8ca962653c28ce654ac33f256ff82b04a7849cbf4f152599830f4fe8e2baa494912b5d2fd3d3f27e4622c870ca2dcfc3488b2d9fc5385b4583296d0f0f27d4a2a4730ca41c54538a7518a945506691061b5122256620c898a96dfeb1)
(k 7 12 0x29c43aa4275665388321d527115a43cff53a4429e0a1125f3fd46c110d9fa1e28ea7116a53f88cc35feb10b321a92ac67e414a7a7eb13f8a521ab187854c14b10b192a8c4191aa77f8a92ec60891528c12454658c9ca39525d8529771d3f64f4f0c12ed465890b2ed4a24ea3378ab14760922a320248a1c1962ab1ac8a915291073123153eac60b3f12258982224a526443aa5662548d53bfe9277))))
(br 105
(br 131
(k 7 9 0x931263d54e6b14a53a2c3c852a341fd4a8935aac235264b439a4d5218254a4d4e25e990e6a955855aa55e951324894a17a6b25a7b5485eab5162a454a454e10352d3c1c65a7355bdc0e6955591549c8a85f93af5162ac915780f3434dcef0d09657cad26b1)
(br 83
(k 7 10 0xc12c458c644589122d6246852a64a3a4652ac6333b26e378a392cab1be9e4ee1e771226087719562306022a424e6d52ac43eb06329312246c38cad0b58abc235468286d2b70d52851a4c49be5520ea36a4c9108b35a9582f5)
(k 7 11 0x146559ef4f1228aabc21c9f1bc935489f448992a494ac62a1bc43a7d820f560a8c48ab49889360ac44989d9eb0f4393ea99ba0c2b4a54c8f728c319323d4de206f73dab43dabc819eaa54890d5648c9eb2f10e3dbdc1ec61ad8f70f6619d931296320f73b42deb3710e1c62a16e4641449cbcf798828a330d1ef2d52cad528f)))
(br 85
(br 88
(br 73
(k 6 9 0xee5396649c969ce0e1cc7ad443cc949f2f0fa898939f5662067d839fc24a6da792783abc2ccf5ae8b329c27952399de1a4360f0f)
(k 7 11 0x1eb3717a49dea41d5f410c197a0e2f4f522683abe8240cf59b93741c60a0e3d4bf4f2bc22c958388ca2d8222d672f25d648ca1a1e4731a425c365a81898a2a7d254895e8599828b7a84a9dc17d2b1357d1c45453c9c27e26615ea0616c7705f89af5033994f0ee89a0e8b093a325f898ee17c7783a555f23))
(br 96
(br 137
(k 7 11 0x21c35a949aa46529a420e712327d0e68912b3a9124f9791941cfe87a4c1d5260d68722d4a2829ac9c939534f27d394e85f43c35c2ca085f93d1d12f5106528459c4a39ee13e9e19c47958878ca0d1aaf)
(k 7 10 0x2bc97a0a7b9c47b8a51f4879b89d8cc043990e4bdea579031523e9052fbd43b8a97a84f49a1e6e830933e854a4d59438f582acc26e82a649d3b8a541526116a5415eaa70e280873ad94e25b2911aa5359ef07))
(br 84
(k 7 10 0x22496a944bea3190f51c4e63d493438611c55e0ee499ea879ba0c1c495528fd0ee49c34f543acc24cee4c47344873358969ccaf3892d1ccaf7b8969cca08eeaf4ac1c3e50f4997a0f948ca28357887a946927e87a4cbd11941abe6313)
(k 7 11 0x1033d65eb3206938e62f8611ccd67bc1c8797a3d438a4e8313059c04f23dd0708996e0f4110544c5b2a8f70ff1352cc65a44c1273cc1e5e8290f0f23fc9e267113a2cd073cc05262cc4a9ef0722a4ae461eead8387959c060699))))
(br 130
(br 137
(k 7 12 0x1be8e8aaf459a4c48c6f349260c2735ecc45e9263e5152cd5e12b5ea3caf25a5992d35a1c4b4d25797a15f57388bd30a0e62a910b37926919498a829d265797a6f20c1526d4988aa2d0b579941bd7aad98a445988aaf45e92d060db1512d3f4f23eacd2612bae8ada2b574fe928391ac41a65a49849d1d5e24c4ed1dea24cb3246a39261272baeabd1ac1)
(k 7 11 0x4acad12b98af4858c24ea9cb32462bd662f52b0c28398aa43fc935992b454b313736a4c9bc8c40d66ff41ac44e8fd4a89340caf4191ac10f99b96612b47926a71c487a0e6207b37cac8314e2ec38caca737907314887b24c54926b3588418a720cdaa90da9116626e8741a7582f5))
(br 135
(br 65
(k 7 11 0x9309ba457a2c55e8b17a2cd5f1b0c2489823047facc895895b3fe5e4d4ff7bcec598578a33111b56d0e49acd522a55b1fe49acd6221c2a50e9316254abd831910e2a458a9c2261a56a44609622c4e654cb4d2304b12a526232b112d32a32c10938daa55e11998cec7cc6c2453a1126115a44ac4b75b5ec4c609370c19c896126a929cd75b97844a44498a9a3b062612f54a4c8697aae896acc8954d1d62f5)
(br 70
(k 7 10 0x41c97bd45ec4c598695d8a725eb344e7621a8cd0451cc57a991465d8a37a92312657994434bd57662ad3d6262267ba2c1dcbd7b853cf59a9ae26bb83a4425aa324caf8989541c4e68e28eb70d09357c4d66c1)
(k 7 10 0x1434ed5b122bb464f51ea28c8b5e8a94995e2bc4494abb4888697a8b1168f14a499ad63131620f52f55a57a448697ab1458a50915ea3c5291348a4d770710d978f53fea215e7aa1c49e2693a0842d0f2d3d44ed1b1535b86a4d62b3)))
(br 140
(br 65
(k 7 11 0x51a021855a28d4e53c34cbc81bfd669912351d1b578aba372f44c3fe5a1cd7aa39887f9a415797cc5ea8713143abcc2a909f4388186f7ad3c21e6e9f5184fbd493898870a3274a943bd49397824d4789a348ba8e9557b0454a062cd159793b0959b6623587eaa5158dcbd26206a31ccaf918259267f103309528f22a348e624d0f2f2be8e15281cac5487d81acdfeb1)
(k 5 7 0x5ecc45396681984838af89856d464a92389abd66c1))
(k 6 9 0x99244c1132489372cd82a31662ce363053150656245772f1821cc8b13248aee5e2bc48a2c98922bb7bc1c578999892b14e32a0e0f72faf55a8b2ed22256a7abc57acd8313)))))))
(br 89
(br 128
(br 87
(k 6 9 0x1c51948c2b54724e47274cad41fb27335263f47e92ba1c34869277ec8d322326d3f50d07949c8c49b354a42c479fd5ac9)
(br 122
(k 6 9 0x4bd2724eb10ab9384ece46093a2b49d93aac609629797c644792a0daa51273f99a95b2840b34a527e464c39784b91e3fd064ead0da66a548ec9)
(k 7 13 0xa533556264b11faa5335f73f12319b415584c9f4a52b6332f056a5e32294b1335f6ff0fd5596a256fd335922c67d8ca262d4c91fb19438cd2ac83ad4c90fda4c664e12b3c99a1e4cd9baaa2c48733682ab0f224e894392766ad4859fa9399a0c67921cb10daa514acd3b85a9f60ec99f8792c4cd09d4bc643c90e66ad5fe930c99384399ab54783ca460fe79a0aac3361693ad4a18fe30e1693b265f03)))
(br 122
(br 133
(br 135
(k 7 12 0x24aa9146c914e1ec8d1bc5395b29e72449b456d1aaf548a92b48d07536a544ab3593310ea2554e4e832a4aa925428c95ada9c9d9c8a321c95335128102fce53a4493f12efd4ab044492d4c5274a84722482b1)
(k 7 11 0x5493a44a04c112744ac458a5eab16211281544ab0c24098258a5e5f1924e9f89d12ea94084fcde9512e37a758211d630504c4db274789544c2f92b4aa5e7e162cd2626d4b447a27199792f12628d133351a6f57b247ca922040cb47a4ac51e1314a9b549089304b196c4e7efb))
(br 148
(k 6 8 0x12d3ec869317da0aa92b6a18412254155a0a2a4a57dac4554bb668cd2888d2b47daa42c92f8695b413081f5fb0d2544aaa562c9)
(k 7 10 0x5250325c2069e2051212e47bee932719224d064ed1b4b92f44c22627275582047d33693277d9fc6490521a4ec65062330d4b889cbd56524a4cfdf62047b0878699a8387aa41f6950c28d64887c1487c855249c6491949d2e49df67f08f7da1ea95890f13f828877d90787aa44b9277da1eb11fa3351a5487d58b26a2bb)))
(br 134
(br 88
(k 7 13 0x2767fbec48c935585689340cfa776490f32464a1e32606610c94394a2ac55d2da3b259a7738d0c64a1e257477d81849549aac1b5270f1fefb081cac773692ac9438324ee9321e7da24479260c943d26610de8e6566889149a3bec24e0ec952aa42465287d649dc3ca5a1f59222444d6d4f87a4e52fd1fe254ad0f210e3ea4d03309f63d0ca52cb410ea93c843926c9152fb529b68e0a59dcbc52bfe2b19)
(br 93
(k 6 10 0x20e87a5ea51464b94a49b3414f4dd0e8d0c2a794f7fc66061c44dd0e972d5269916a24e1e525f62a2610875a9f6710e232c854aa911a528669c65a07d94c846119a71498cd25e8cc84669c606c9)
(br 138
(k 7 10 0x8c9f6a911a49b2420657a35194c8fb19a53a27414655219a89aa489a34ad649847d9fe0ab96a3264a1e5e1f69915ec912f968932be82a989852b244792e32526a9669c42327d2b69d8fe498adcb51935a365e1f4919268d2467da2626c1)
(k 7 12 0x13297234c90a9468895a9a42a4e244cb44aabc09e4b8c2fd1568192e714c8469044698497a264ba0671648891f48d1433ec844491b1311a21d9295608649c40eec92d6764bd56958a7aad3b87a1c6491aaf548a92259a93))))
(br 125
(br 150
(k 7 12 0x21627e87c2c379ff1554885c4c0ff4793a16cd44cc442c85a24bb4389fc2d152ec3787f5290b2ed0ea98990b0fe4e94ea98283fcfea92ed0b669c42b5528ca0a668752748999a89858ff21c56a4f134144951256b362a8112ac124e8594704d29e8f273f452c2ca3866d1e4e85c95122a43fd52694a9292629292b4721f0b5690f29e87a942945b29269a3bfe32b1)
(k 7 10 0x42c8aa17310fe8a88f1fe164c52742d62ad22a4756319113414cd4947fc662a0fe7ecc52528f19589132b48cc3e162a50b146a7152bb1769f9fe66a243ea322a2a3b343fa167d9f83f9f4cd7fac69277))
(k 7 12 0x448e256a94649f42b54a43d232d4b296ac93ec844b992b1192cd03051a649f6265886491a9321eaf4a99a152649841f526818c9579c454ac64a0c64b5032bce2992a44b91a5aaec52992b156ca444d4956815e718999a2ac66aa563250ab8999a49d62ad96820e765d9571325e7fac63315)))))
(br 86
(br 125
(br 122
(br 88
(k 6 8 0x5292f0f12e52a7c64a4a8993f46d0da89fc9495d4fe8f2714a4cd0d878a525e8f19131ae91e4952d25a98d761e0f6c925e7f0b)
(k 7 11 0xab93a4426a9f61aa4a094624ef92a60a2a48966ccc49c25c899a8939a5f30f5184c5f3278289141c4493e83aa44793f2794a9c334e2234389126f5484690e89cd45451a449054bd1c3e60a226266f2bea548aec938f9224335137cc9cfe0a8be60a89c9d1e22471262950c9308e248ca43249136913139f8309274092d49522a30e240d64204c998b361f0b))
(br 94
(k 7 11 0x2a48d0734088f43cff26f0544d52a70a7518a92249108989a051f0b06f23c89548893085191e44aa50210b89c549292a972268948aec489462448ca26270114798a021fe6d0977f9563211239d34488f28f858a31535752eff0e67fa7da6b1)
(br 150
(br 88
(k 7 11 0x8f24e85cfc464d3a393f0ba206635d85c3c4c495938978c9a68abfc2635d4fc8c9a70d3f82ad750d28e93a168cceccd4784c68f27464d37f8859a68cd4c98d7469c361e6910b2bb27479274f8a3c64939a60e73185d750d8792742e7e5b)
(k 7 11 0x9d22666a2427f478a86f8589d34aa443842c7fc5662a9828b090f86a24a527f0b09f2a67f158980b67f4c93f54c544caec1de7e87c2d9a71105335335d8f923c66c3c8299a226273f8582daa454906870a998c14a1a9e05b54d8454cc67f1327e7f91e11671495133fb362a810b0c3e5244c225470f858829473f146ff8a9152524fe176122b313e421b5944d124ec3cd291))
(k 7 11 0x93a4448992a715b9f92556ca77f840b34ff15131454f93f89544e7e2448cd64cd87c2c66a16698d321f0b4a8ff24a98d753f2a269c34fe49c7fc5632b1186518a39987124428d1340c6457627318a8a326e899fc3090212244a8e6e4aa268f8582332751a0a89a3c204c951a270f20a51bfd4e2171d22aa695134d0baecc4a6c6445529544fe1b447c563243cff69c356269))))
(br 131
(br 93
(br 70
(k 5 9 0xe290a467fa6421e91ced2d3d4e661aa448452c4cfe7fa1e2926b226f5539230f5a8c3cee91)
(k 7 11 0x8c9528f07fc8491a5aa522a50602bd4885ea5b2133532247430aaca65a91c9c0c27752c6562970449dce229c589dcbd0e2f5878b14649f899122691de5a818aac9c2e94b437a9c4be44c2fac44c4d2434cd81a64a092f486067a8b144d2796a44feab102489212049196824642669fc244f64853240a3e06b5))
(br 123
(br 105
(k 5 8 0x30d4f1312c62a30d5215647d6d2b39cb4489154591ebd099244de1ed1f03)
(k 7 10 0x2bc478610b2a9579ec2f4c28b09aa0e7657841cec9d97a579ed52276731163d984911319d8af3daa51b0f122545011c59a2bcc320223d0223d227b8186b122349ed52b51863990d0e630d53319d886a627b0f64687354cb51e0de9da0c37a862748f549233f8a1c85510b331469ed5ec925a29e6f1869f8190325a7325b130c981d44fe40c98a6481a451aab))
(br 128
(k 7 12 0xbd4ac25d6240c58a5cd62bd17190cd3d8913587b11e9957ad412795a5c8f7a87b57b2429c669624bccda18a550519324d703097a2727a089764bd4e21e4cd0913c94a246421f56266c0c58922bd0f21e513a092764bd4feab0d63d4af47933091379fe6bb38244be7f29c5a9926b06b489928f3fc95abe4222a5ea067f3fd62d3)
(br 138
(k 6 9 0x5b24416d1e2050655b2469892cb52213b4bc0d926b08322e3255847a62832ad93131510ff3164b347f92714b194b893cb519558988774661a970d296a3d923fc4c92e45cb5032f5a6b1)
(br 88
(k 7 11 0x48e863d47b1ae4e9707f7a87f818f593aac0613fd0d273d87f1eb2755b248692f81b4c4588ca95233fc5ea2d2e2765e89f81c650612ea71ea8f23296a067aa0d9207353e067f4647a8f52f8f535c9d5609397d564baf5a733)
(k 7 10 0x69a3c245161eaa5558bd282f535cbc309522445e9eaa935a56185572113b3d8cd558cd30c8319a49642aaaae060c9669ec486063259a18552835781ed530f122ab7aa749d95e19b234b96a122f555820c909ed5e61648869c455a444b854c4d1a5a92f64cec4696a69895c8592af09155835aa5a62266112a7164bd54f29))))))
(br 122
(br 83
(k 7 12 0x20c8d22634e028910b829276985dbe494a5d1a25d2726e82aec86c4d5643c46a1a4a65a87aac9792990b4d4a910811c447984f62448f7c8a3263191477ca63054186122443cd2f946851a25a625e4b21a399bd2ea90915592f43c56cfe23cab472952eb110d4b849c97a5e5271127a8a0425ece4ad27478a34be63013692711689962a52560e66bad8a32c61a973081cea2973e43aaa294cc552c9)
(br 137
(k 5 7 0x891275594ab10912c55664ca4122f982992244b155c2c50ca55589aa959301)
(br 71
(k 7 10 0x21e20e321ed92b107b649a70123251c8d0de46cce1ebb232262952c61e1ed930b1069984668f3b58a021526f23448962975d834e024fcc2c920a69a4464ac4489622f52e46861a8da68985cdc08398ccd52012caa9799c65620891552f1934e022c4978c94164f314fe172b)
(k 6 10 0x5592f4bac42328925ca597858c14c99f95f0b0978c893a5c6b6489769c044155214f3590598aa66632455a1e64d0c4acc90ff474bc6562464d3040e3289a18cd34cc998cde0283))))
(br 94
(k 5 8 0x9591e50d769124eb110b5894148aac1564b9b56210655ac51344c64a795e0fe4fcdd062451ed3)
(k 7 11 0x5886e35994a186e35d04a18d6790799ba82ab12f3fe861ad1f1912747847c9e9e7fb4c11e48c54418994794f235a89d20c48d1641c4c3da168f2267b88f51a9d9212a51a9da6af03c94b5f53d5614aab28c97a5c4eabd922bda648d1934c4369e57c9f0fa86d3cbe4650f37418588b141c64ad9198a87b2ee46b524226e7b7bb4d1f03)))))
(br 122
(br 88
(br 100
(k 6 8 0xc12e860d74fa28ec125dfa8112e11f5d8594d93a541ac8f269faa912e25c5292f297e865255530d)
(k 7 11 0x4a97b27a39cc11f31a3aa4a307d8fac18c83ee8ec17e8bd0af32a4c879f75915e609134754a0c46487c2c25489a3bf4e61f495224911829393aac296aa2966241e1a7d885a0f5926641e76a50553f4a90a93dc9e561495764e7b7dd1d1e1fc7ecc495a3c4b5fa296330d978ada172d28e7d91ebd28e17d3badbf43f4a9a3c361e97))
(br 100
(br 74
(k 6 10 0xea911276091e5d841d3154aecea153311520fa6f698fb21b3b3fb049b3300ea8f36d766206b969351360c2c49ce24c55221a95a5d0729497aac5590d41d27699bd23290898d38d9b69b01)
(k 7 12 0x12247916a51f2619168d07ca1a6124442cee23ea66d528949fa751266d548f941ca513136b0d1a6b07d6091e4051623d524a50b4890b0917ca0ebb46c4c2e8fa25a98c2d2936843cd67d91e989b55305026a66c13a84a6632f12f0f08198a3cda1825d08f4c616949b52221a9590f0d72fada5cf90f928a97c2d2920cc51aa3))
(br 96
(k 7 12 0x44c34435a6a0a5a14a4ed6e326b12d2752e295275592769c8440ab2529f60fb4725aa569a544bcadc3d2e24f0f7d83ea1b2f21a54c3d2769a8c1f6a9968a95e93925ca92faaac9d3b051460fa35c665e113671475b8792744d560df2f43c4ecc60a26f0f2ce4ad193e95d3f6632f69882c9d0f7dc2c3f64249c7ea4f5589825c831c53a4a9ac95906559f632255a701)
(br 84
(br 125
(k 5 8 0x23c89929619bc9f13b408f99ac9d071519a881ac92a89c3c235f20e6f907b938e7318292b47)
(k 7 10 0x1bcd75b4ac97c2c25437a8e624c5064ec8ba5f5b0a347c2d2f1920e4a95953d3b2b35b5191320f215d8235475b85c3ca8843cd75b4b83695146904544da23d3a717c89d21e28c7385a049d8651ce1694a4c4ad1e949774798c14989552fa8d12a51c36364ed2b25849c34a7a56ada34d621b2b46c9692f469ae523e53122420662479b443c6f5186f478989f32f35a3616d3))
(k 6 10 0x8d4b482a167da7451a2615589aacd380a244183edf28d5d83e9f7130d637aed5611a9088d8692742e5aab08d5da170f12942e26fb05d21a6b9790d90b4d4a91)))))
(br 128
(br 94
(k 7 12 0x7d13960a2b2b089a687d8ac6c5d8bb1ac8f0aa609f632971fa3f52a7b89a9fb3726a93ac67ed05198987ea32891f5820459f4893fc4cfd58aac41d153e82492e22a9ac4d167d60822cab58c9c2ae26859cd12b52266185891344a3c9f938bb18dfefb)
(br 87
(k 6 10 0x93609210fd435167142d62b514a102b5132c10e232a95fa116f728c45ac4da2d449d264f24eb13e9133dca34eb242654648d074a92b42d62d3)
(k 7 11 0xc107d8c92730e5e46dfe97162254b17fbec1fca794f4bd2a7b9b5322267f5892f14a711325547ea27193e94a7f60aac618939bd8249d622c69ed301167d8ccbc58a32ff4b8f7243270e34f1fa3f66ea0836a94609f6332f558b129e4fb05a63f50d2c486a547ea1aa50c2254b1939f5921071948939da41833589962292b14863a182449cca57ec9d6a93)))
(br 94
(k 6 10 0x7fc65130fa4661e7fa8c95105a890f3fd1386aa489a248290f3fd0544e324492a8110f3fe3282a264ab044493e224a3c661e24e8ac6487c2cfa112a9465feb1)
(k 7 10 0x41c98a3286d7c8992a255524650d58a3c4490716289a261a2c6330f019552a31528cac61aff20e262992a444a0e911124664e2a60e2250d4668eb14788395944a8f0d10254d4758c661e28d051478c88325683a328b38ac5ff2d127a4a0a5750d0c652d256230c3e9128292b273790b0734a854c35634712a898a3c35633b8795d07338cb454c34318c954a0a294c958c55fe77))))))))
(br 105
(br 98
(br 131
(br 87
(k 7 12 0x6d3241c51ea90f90ab47aa4e24882f47714d562f4a93da3c5ea469679038a3446ae5f22ed251dc0da48d2d1eb92b643d5643576711922ea9d528705ed1cb62622ee82614381855645c775da1c4ce1a96cc4267418690f969c5520eebb0963794a5d9c45054351d765b10d4b656435768748a54369030754965b2b4a826e0695cb55225aacaa2a08fca8aae2833354697318689326d7ab1)
(br 83
(k 7 13 0x4ad291564adee1fd0f43cd45490f4ac7458a530d0c12a6561c4c17c842a96c10da42ac49112a58d5e1a931163de1e12254a3e560fe8729e22c87246972f116324eeb18b8368c321e1ea9116073649a46f4a88b52d5943852cc6691ddee911162952a43b044a4ee1de9e1fe9624cc9a08a79b4910ee7facac61b2d1f252e1a296910c1458a0b04c936be456a5a24499a1e8786aa65ef5)
(k 7 11 0x35c0cbd0ee7c9155e8928a596ac6069b12b8e858c349a89b3787787aa65a1370d06b2669b96aa5fe8712d55895244b986852c5f0da715592f5cbd5f20f73bc352b25e434e25cbd552264b92a41b556549c47b92a3dc951566d5cc0454861cbcf75694a91818a989eb92a4549724acc43dd730112a52cf20a940cde9b7ba457a8f)))
(br 123
(br 128
(k 7 10 0x14f0d14e4789b4ad2a850ab478ff1834f29ea722a60cae2e26a98c5c47cae1a771621fb312ed2248d274ec4891b2b6084888d60a6c919832b42a7c246b14d848ab491aad1e48c41936b124423536c14fc0c4884c9229f4553614628e46b9095a069b28a451ebd)
(k 7 11 0x3bcecc30a556a7c1dd46294304e6439dd3f2b0a99896260a5e1ddfe2628aac43bb04fe1354dd2b60922771824c5228d4fa6c5e896a83332822966ea31f252c3d523e46f136ff2957206d1c5532d648569bc4fbfc2ec854f8de27dfe64cc481a95228f11a4ad9245422d6248a965a4d5153e49ab041b51596b24ee1465c9631526238972f93050aa7))
(br 127
(k 7 12 0xa90a558858d6d529f09acdd7a81848af60221c147519d933a58a9ad89f2a5773786a3c051a6451aa66ebd98893a6e9f3f51740d6245c9f6084f95f17162bd80808b233bd5c9da66872ae99896a1e9f172064cd0361cde1a9b0a4acf418a915868a9244438a53066f0d0b18aaf53efb)
(br 87
(k 7 11 0x2f50d2460a548a5456e36b18687753c5c952f57ca9c1b5f24d8912c448a3d03a18a3254b14145893e54c5421d5253a9482be657270b1988912c61a246b1808c912abb26c52963191234ac054e2c486d9d2f0953b8952c54f23172548f29796217ab9192b151c545894ea51064a94153be65717)
(br 83
(br 139
(k 6 9 0x51c435833521a51963230549b6626089513143aa491a4443b049194ab186cb443a561731510ec19a89b919152aac148e024b47ec8c1768796b063285)
(k 7 12 0x2a5eb311eac10bb9a9261dd7214f49c6d3b548549b59212254a8c48a564612a91528851526d0da4a53b3bb24a514313eb3d053b3bc8d6222c770da3ba4c58a14a78932a6b6871461535b43bd5830d0a33b893214519de1a12336aa48da46613044682a4db5d98a1b2f415eaf9))
(k 6 8 0x8714a7c8892a47ab04b141cdc24487868b15287a94b37608449ea60a8c7acbdf2fb087206a54183066a52cbc91ac53717))))))
(br 92
(br 87
(br 131
(br 93
(k 7 11 0x18ca8d2c2e91a43d9c204f2534a3d74c22523a9028d6689993c468d55321076485520e63b8ed2b170b9cc497a428f4694d4d4b9cc59af9162978b10c6544bf2f4883351e3ed1c239412ed0e430329e0c72fad8812450f4868622e91a58a90fa3c8ea9505fa485f1da06670d)
(k 7 10 0x19a909024868f0314d66af44ae865366613721079ae99b2ba3a5417a4a6427b12a8aa6ece52d2f28650d0d94c86061e417cc25154b80a542d62b2f0a1c74abc36532195a4c4a65e2a494c36420da54a1b214da9c4d893334499f6065352a5154d1563d9267d22a536662ac9b1ee8f315e81b5932912a0f22f9ec2f8ba9b40cce1ab1))
(k 6 9 0x93909ff011019090d87aec16753d771786881c9c9099aa7c5e029b1154c6020a38ac042f4cd9891548cfa136c986ac62f2b1463f56290887be5ea21c4d8f932656a30814dac45dc3e1aa7))
(br 83
(br 122
(k 6 8 0x24e2ebe65efb12997c344cd414a61b2120e6086d235f250519304a6a722146d22e832f868a922e430f)
(k 7 11 0x1071070de64bde1b4f0c97bc3c21cf783840d3c97c1e2e2247bc1df2232a32c52f15743963071162052f232b19dc3c839399593b1dc13e5e9b41c7eaaf2b40840a3440ad54af786a14a18d61f4be1d4588c27d27a1e1ee4bd0f23e43075488903ecadef077c897a1d210ab4643d45ac422cab3069e2ae0e1f25594160d3e5653c6314356a0e8b05fabcae5ef707722e5222c305ee779dc3e1a93))
(br 71
(br 123
(br 131
(k 6 10 0xf90de408ee214792a4b549d248ea8291a8e29327559474d925a7849a6c4985d24cae54cb6ab0ba499154750d40aee5f0314953541202a0d3d5610348da440891224de49d0536bd)
(k 7 11 0x14a890bd35897a4d76ad08122d0397a6c25dfe12652cecff569292072f21d3b206ff4483bbfd034dcdc7f94a408ee26cab499155e8a5456074f081324a524e7627751113415e8932048e86136a96072b12110264926455ff0d9d85a53648d5651036a432b4ba3495d057a25c499031528e9bc8e0701))
(k 7 11 0x59d2643499a4ebd7d82a6a33721afb5d87716725e770d0974d89526f1951af602ff12f336065e921246408954868e44c0c9099abd8089522a99a1ea910352d56792d480c852611633495408a9254f916a54c8526335213bd24868914052a6681755a791528d90bd4a38792d43c96a4f90881484a3902b5668990c2a9254a8a2a8197c0d7707))
(br 75
(k 7 12 0x852569317a81a6e5f0d0bd4860226dee2f450c909230d8189b5ebdc2acbe7da4c1170d4991d08b26def0d8192717c40a6d7ab112614c5f0be7d29217e870d81aee5f0709d9de4222c6b26d7a2f449c043b92181bdc589031ddee40448606f79ba6e1a2f49322e117315ea1ab12ee0e176588aba2d270d14628ccd808a49e46d07f5358af5f6ff)
(k 7 13 0x1265f485171154dc0c14677959410bf4312681cdc428811dc428f25acad261032f81d3d370d0f90df0d4287d25e87c352622a3e8ab2ba40a6e1b2f81c1c1335d877808931de2a21425f7ba7836c56864eeb70322a609ddef0d4d84cd7629427a251549c35f6214bb2424cd1586a4e0eff)))))
(br 83
(br 122
(br 131
(k 6 10 0x4a50f24af92530d10d548f912b35aa5921f4fb0309526b319355254145c35832f0fa09195b247caed1e2ed297d8c1186245932986a544c894c355225445a4491a1aa95d899cb47d4358321)
(k 7 12 0x10b2ed2b7cb240da997c8a3cc4f95493106d54c344e527489524dd2d0a3aea5b3185be5920fa7d86b3ee5af92b64d5414a8ad88b51a24959c95b2550a11226a8c9554c343692d7cc2d822a4c12545052b0d25a25a6b4c50d4aa0af914a60852a44c111aa9adc85770f))
(br 128
(k 7 12 0x8f17649c841b5921dc939089321422b3b648934ed832b868c12ec60a1a8524c10a49c35832b4fbdc4c93e0de915d8f752c6f0872c61b4f0de9f6089512341d02b51553685890e7bd547da6a3a27c871632386b050b1726248e425da0e176990bb4390d51b241b592b11675da562eaf)
(k 7 11 0x95a2e2ed2a30d2b26c47aed5224226cfe87b2443cf748aecef2d12b549210ef0d1532b64a4c2ed52122bb4a90d2d52926c4886354aee42af0bb3052a3e50d152b530cc123214ac186a142670d6084890d60a2d6a939784cd2d97c35620c383aa421d224ed865d93b6485192b3b2772960849b042533b49b25630d0c12ec619832986be61efb)))
(br 86
(br 131
(br 87
(k 6 9 0xf22069966c543252614752cff033c92a26d9b0116740d2a23cf22559a202792522060295488484e63da3c51e424a9dd52bb)
(br 75
(k 7 10 0x1fe7710d485161232d3d52a2c45888f0be614aa4606bb0f721ab1969ea07d1ae4301246938809ae42f72c4548db2f81b248a9ee2242fbdd2215d35bfcf72245d91e918087f17c17523af83f97a6c26c6ba989b2ee2e45bfd62bd)
(k 7 10 0x10316248af4455035ea6c30cc92f4cd8a848c0cc90a9a4a4248af5ee30c64bd44c8da408489ad4761c0c3dcda48af6021848b25a7aa44204ee7ac342561a184879de4224c691de920c234c85eaa9121548f740522bd127184a9908cd4bca8c850220602203213dd2f48c0d768f)))
(br 125
(k 5 9 0x127011769722a7786848a024fa2493882a24b14fc54267254c50d588466a6b180a5d7aff)
(k 7 11 0x668ea3bc2c488974daec5dc3c2468ad0d314d890a074322b2b4784dc0c44962bd12133536af8b886834c3592224b12457a9706d5895e21ac92f52e9b064977210ef0d9d8669dd5e1b4892457a8f7f9030c97fa5c9f03bb353f2b19a5e89ac55238183cac53e2f52e9b2425a886b2676112b5819234546d224915ea3def01)))
(k 5 7 0x19b010918299a90aec578952f466abe022428f242668913344c95321a3abd7707)))))
(br 93
(br 131
(br 90
(br 104
(br 83
(k 6 8 0x2267ba3a8b23ab326a468f7aa82ea2e8643d672d04d9687bcee1a23c6b10f550d6b32770d46a14bd)
(k 7 12 0x3593b7fa1c2e47b9f4a63ec819161c49f213dcb12f85590e649c49d8968d1fd0f358711a46b25e1a47127838cbc7f329fe8759a5c11a9314d9386b19d1abd3e8a9235729f122439ee2343fd1b4d4341950e27d232d428792c4588b13e9667f25e1ccb99087d7ba340bb253985d5caa526484f749c93a4493a32233479ba1c868a2bde468cae60620327162909ee49cbe809f57a8f))
(br 92
(k 7 11 0x14e4bacc2f94e2a47114e54a051f4908f5496625e87335036d1524842fa04b34b817502a92025456590acd1e0f33523a44cfa86a45210fa59a1a45692814fa4c23a810fa09e8b2cce32f4b87910da0a467109acdd1957c9f21081a096d91bdc38902cd478b6a3cb30be299f51d43492a3a86c844792750cfa86bdc40b353f03)
(k 7 12 0x80a1480af410f47978a8c644c9530d908a710e66a3c449fc1f6964399a16e271507d336935140921294cd12e2429dbfd0e692143252e43821d1f479099b033891d0ce930f23586b43c0cbd12e64b3602b315259821d2214e8d90aa445d4e0cd8aa3cb6819688924447a049086943acc2ccfb43aa5261224097c59a5c4882da242dc5502264b311a8180a3e06ad)))
(br 100
(br 104
(k 7 12 0x21a12a269de5b0f548979dc6297c254c596c3d3a7fa1c2423fd343fc352d588791ea9155848c34f508d1ece625eacc3d0e48cb55210f244ef3b05bb68f648cb53a8f12a5884bc873fa1e3fe428d59890a1ef74ea5c4685f25e9d4347f2fa4e88786c3cee242878fe8d22e18d1762a44234952761e27487a35227796889a4489a342a48d47a55eaa7)
(br 89
(br 135
(k 6 11 0x429f4cd25ca71257a8a7bd5193165a4ec30cb4f586a1c1524d3150d1850e314b90f7253c99aaf12a9aa4215f4d2775d3e842a559a4b44d6b33b19aaf86ca42e4f243a427a83c90f35484fb51)
(k 7 11 0x25e951fecd0f24a88d2559a8f08d3c87ca6a8d66abc7a830a1ca56292a2ba43a94b11f6953e9010f580a548ca4a1858a3052a40cb2cd6032f468af4bc538e21828db6a1c388933eac47d93b94a561a0773894b0d3d452886a067158c9452c0494a0295669fc4687d4ba06136465fe94a565a14f190973ec9453c348699ab924650d3f52d1a2968d66c055f21))
(br 98
(k 7 10 0x244f711a2bc2be5af748c342bca7469254ebe44793b262a0c34a5cb50e0613b94e8726a8687b9dc7ba273f96a3e1e4bc870a59787143c34fe21d133dc1c4774392d7bc3522a921a10f244ef0d9da060a39467e8bcc429e1e294fe7111e53a465a95)
(k 7 9 0x1627721a3fa5454a3c5888d7c952af04392246be48691a89aa47ca2e86a55eaa712a14e578917aa347a93511b3157b35f24d50f0774b91e9326a1229594bd426c8d0ea4da44ee46466a6d02af86816d4d85fa1cbe1a9719a4d4fa16da0a6a9186abe06b9))))
(br 85
(br 104
(br 79
(k 6 9 0x1234d6a28d1f4a186b6191317caaa86959488d21c95628939f287ca4ef2d099c3c93c85139a8b114393c851391bd408d90c05333e92723522089234ee3ccd586bd)
(k 7 11 0x619dc458ef0f0d62c4ee7f095328795e9273b92f819279f97c0fe5d254c545890cb47f28f0f3b87f04ed1cef0f7a87f5ea9c4688d12ac396846cbc2da543fac446c86062069697a5d21c476067aa5a2327d5eac4aa2c4a4ab4951ea486067b12730d1a1f45f3f89552d8abd3c8b907b2ea1d5248c19479a5bd449cf2bd26a1c4a9a38a1a9e5d1529594cb5228f))
(br 98
(k 7 11 0x3d4bd11e12681a3d2a1865b40cf54fa641f286a2c9f09f96e82955790d7a8f781ae42e48748c819753e25a871eab947830a3c5c9dc4cd0f1de82950fe4b6661de1e7157aa427444dea8b538438873dd1a77578af1ac870af1cdee35c8c469ea819753ec1)
(br 92
(k 7 12 0x11e505214055e8d058a067a97d2e538710e248633030e2f54787d434cd0fa1861b190cdb6a355e8b086a355e334a8c34f947852d1aaf3e44655e2351ea1c0e8a14757a364221af5879dc49e824a51a49c578e68d1ea81db64619b510ba8c91aaf121336870319af59aa7c40cf54f8a88ee8d1743b8bb310ea468614a90f2db412ec355e12b0d26290a34246a22a341578b6a8351819751ea9)
(k 7 10 0x10d60d253e8512d4358277089a441f50d3fb051644c1c53b214f89143c4fc9c8d4abd41ea7f60af416e2e1228723e062420c2b124e9147c0c538939e51ef545881c041fe421fe1a23c4b9fe06b13b823cfeb11154785f2d24064e8f3fa457aad))))
(br 75
(br 140
(br 104
(k 7 12 0x17261c842ca86a4d2d186bd9084693a1f57b654b45ec36672f1262cd0e7f04868e4b11a5e8794ecd6ca204ad2e4b12f61b0f25a5e8951dd2d409269f058d67473f81f53e8bd2e8a0fa59a4c3e8b32ca8534af642ff)
(br 92
(k 6 9 0x51487887acd0e4cd2b3526657c5c58c0c1269f2bc0be93a0a932f9993356c439635187c342bd0f27d23a284f966932bc85a6903145819855a24d032161b21)
(k 7 10 0x2f45ec84435829517a43457c84bd4c9210ef0d11f032f562ad21e43e5e43d0e13a7129c5389d38d1e4209d3ec84234e2871fe23536438751855e95455823fc4d9ff2111d434ad388614a9fd0f5888192fb1a962f6de7f126409fe52e6b4511a5693a1f57a7fc8602b3)))
(br 135
(k 7 11 0x434bd15b90bd41c5622c52a1ea57a54a1aa25456277868a721a458ee71255f2112912c57aad0993066a038a1e1b2d4841c55e2250f35a389d93b4395e991eab1a8acc9a88d7c8a8a361a1f286a2c772cc9f0f92cc9f436a25b6528d5784f9c444aa290a35eab91232065a3f8c30b396aa24b25a9da05234684a52a26e917bcec29dee274f22747d98c8d4ab0c2e566879a93513baaca47ad464ed1)
(br 125
(k 7 13 0x17268a1c4bd3693a545e8979fe8159b34346863e4d1a894b9ad140e24695a9315a4dcb4f58685cd24569372d11e4fbd5f218cad0ff60881225629b5e9230c63d4bd4fc9da3330f54a93f3b92d3d5f2688952c57a3d45e9ea96b453e910f54a8ee29c3b9eaad7c93e3047aa1a54692b15984fa5486ac5a27f)
(br 150
(k 7 12 0x12119a2748960922122a492b034850d58a6c09b60a5460b34b612a66b04434e24aac4fe10db7838dbd5f474d642b3087166669ef31287214c84dc844a97a24cff599fd6210d948c258a54254d6286819fca19e4bebd049e4a4b1ed1ea18b1454f79895950e1a7748ab44ed2261848bdc97a428b3e68612a7bcec8713a4fb0e6a3dc7f09f7ba464ed1)
(br 77
(k 6 9 0x19b015e846c058258acc1f57a525032f562ad1822f52223caf57d62f511609aaf3fcc64bd213b94a1e4775882dabc2ce3a86c0d02b9)
(br 89
(k 6 8 0x8157a54389825450140b349aaa3450b7d0c5ca0335579fe27cff93c84126c13e8a8bfc18d2180c9d9a7f)
(k 7 12 0x304d6a1af42bd2790bd47c97a2ab210ff2be428b26290a02bd4c83d6432717a3b9fd6229c97a427c95186962770afa1a54808afa18a0c064e0d70146af522ad1f23b88d11a8118e0611f034850d0f24a99b35ad87723c938be9f06390abe86b903dc6b48a7e6a23c9f035a453f3b469431ac99a4248a3c17a9135a7e4e13e31d6c428631228d5e9adfed1)))))))
(br 70
(br 135
(br 83
(k 7 14 0xa92548c97262919a0a62a8cbc5e82eaa5161ea89598a3cc653131525ebdc30d3b2f42e90eaf978bd4b53b7bc345e95b5787713594cecbd3d6263150d15d54677317bbe46194f7b894d3ca1979a7cd6260c54c5552cd0a51d2334d74488f742c344a62621def359d9475e9137ab443458650c54686adcbc21d66244a93bd1d5e2a4d15e83595b351663ed1deb21)
(br 87
(k 6 10 0x43d4522770778697a3e43bc3582c50e63dd160e7354f8f70f6435353d6db474a44d4a23dd44eeb919a22c609fc8e3b860994691850e12aa9304b99485c9e6a2b3)
(k 7 13 0x2e4ad3442958a4849156896aa43066a9d689dc5e8439dc90bd4bd688953e49da04bd0ee0f6779d97ad15693b21cf510e10e959d9ead121a9a935689517aae55248c9310f510f24a9652f42e47d90bd6266690f4759a3c1f29aa1ac514d7ca6a86ae44091986a6ad19d830e6a4d52260b144edee44c9521cc32466a2464640b465a122c51863e87d91b457a19b33545ea9f)))
(br 125
(k 7 12 0x204f52f6669f0b934468a5456cfcb3478d10bd99a553e28e5d294a78913465a7acd40893f95aa92465aff43d2c869721729f68810ed13f9235111e5454e27da333a48a93e44793e2054f3310e598b32b5027f3048695a62a446185d43b465a4cc122d199a7c99a9d7b2f0bd478fecd)
(br 145
(br 83
(k 7 11 0x34457aa41acb342862a44d1968458c6f92cd5e166af09aa76662ccfe6b5ecbc2bdf2249a222e4fa64a92049ac04fe1dcaf1f27f10a7aa7d231317a7c9a22bc9f1a24fd243b8c635be522f710d488693450a2b4d19684f1dca1a2cb32b663143459662b55b31dcd5e27caf10d488692bd527f7a84ea6418d5ea93457b21)
(br 87
(k 6 9 0x182c50f7a28f748a42b90c25498a40c775ca3c485325c877488b92f4a260a6c5c94b608792553212aa9061194634ab04fe4bd13a28254b9a18855149d8cd1c5cd44a18bda5c0642b3)
(k 7 16 0x2f58a17a992a46156877266909ee7aa06a95c96f18417292a93514065e8987d4a99a5b151548fa669fc3d6261f4cd4aa025c901979ff21598a90ff2d8a94ad2c207512da672f09da2bdc2b4fa2a4e65c8695e9490d2bd7fc85a28f1220f5669ef6d5c8819ac951ea2466a7c97b13182308f940cbda293548bdd8a2a2992a34509f2114a3e9fd66484998eeb90ee1dd82167494ecf55c96c3b86b60a45a29f)))
(br 144
(k 7 10 0x9f0bd4795e7f86154ab4274a94789bd8dfe0c24b4ea4ed2d5e15e7fa66a213f353fd2f80acc13c67152819015996d1e09e9309f034f94752c28b47b996d5eb926a3f8a72744e8e5350e6934783e8e6934f84fa4c34af5fed1)
(br 63
(k 6 9 0x22e86a0644d0240e02ad05ebfd3243582c525e52c40c5551549012929ac4c9560acc7f8734a84f9f65e27e2614b9dbfd0ed1)
(k 7 11 0x13729268a6a5266e2495e4fc4c4d51e578b3524a94387fa1da222eaf27cbd24d2c2945497a13da28ba3c5ea7c5c92a2953543abe97331a20bd80ab44aa26b304f1de1a59a06b90ffa5a5ed1478a931486ae49790da5acd5e2644c835cd582c526a4bd3386a06b9266498c34ed020d74b7fb453e5b))))))
(br 125
(br 60
(k 7 10 0x3897256aa4b3292d11363d55a2b5f22e4f5548a8a64a899a811627f1191c49643c3d662a4950b12a692ff245a215a552a57a8f10d588f54547ad45664354921af55c82c63b493d47a85f96893a325f5eccda29f)
(k 7 11 0xa4accd10a958840922f92a4bd568878933fac449aa5a21523fac443a54cd59a3c4bd4b8692f7c85497448a1c99a569252c87a55ea25426d2b335ea9c34562244b1163150d142cce924bc48d2cb310ec50873f95b87840a1e66224c548b465a264d10fe488c134666951236887f43e1ab17a82c5363eccd7a9f))
(br 104
(k 6 9 0x18a9d2a4a2a6a56e3a2b49d0f6b1968a92c49d7a87f3147749d7a8f0ee274b110e6198527152489de5a48ca8cd5ea1f45f49c47b0d7a9f)
(k 7 11 0x2c4ee1dca99690d3e4952a2a97a87749d7a8f1191c516185523188c8e231a6418ea2912f8eeaf15e93a6a1c5352a48990f192322747754abe8e21a38cecf50a992abea2b315e10eaf3897a0f52f5328f152870c64990e3b966afa08772bc57af522c50a918a505528f2baada7e1a2cca921a9f7a9354345993e7121ac51352ce820ba8f3daa55eb9))))))))
(br 123
(br 137
(br 104
(k 7 12 0x10b452e4911a413648cb4bd12349358fa10a9b1ad8a9f03bcb5526285693a2f53e771124d5f291a9d1b0f21ea489697a6f2470f5385ea9c9b1f448d7a6b4fad443cf93b8fd12d4eb14be17c3f50d879dc8789d254c52fcb54ec9)
(k 7 11 0x2bcbd254ab17ab508157b242455e479565aab443d4e2251e10d46c3c8688d3f5f2c911e4f83f513372bf2355d24ee1927743c8790d5aa7c435123251511b417ca3d26098a528d7cc3c2a4fd55810df2771f29b1157cab51b23043522469ddf2c957ae47c8915e860a6d3e0af98be4bd0bd489e61e3f44f9532d152af11280af5564b44c61a7c8fd21a9154abd92c5))
(br 128
(k 7 12 0x2b4d118a68b24628b5568c5525a32311a86a062f41ee065ea355a2f446c0c2364749688c92065e9a32362cdc818d1314fd4f88914a60a7cafa1949292d11230312268af4244b9908915e837af5a3434b84fc0cbd037af52e3f42f52f4391b456a9b14390949688fd1fb435e8d112226cd1428d134d2450d36bd0ad90abd1a13e3bcdcbd5588127cd109b44af56a3447724286abd92a7)
(br 134
(k 7 10 0x13eff16aa93f420526818af87825ceeaf64d0c64a1e1fa979b90f0f62f5034bcdcaed117225a5ea24f98783b9a32d2bd92c50932830303ac0d2e25e5ad15aa6c4ecd12f56a1fa2458aaf64862b24204d15aa14bd9b82454ac511a8e88d62cec5a91a628c568a14315a2bd192468c962abe1ea7)
(k 7 11 0x21e7b3e481a5c3d92d11b032f52e2d4439ec97a195c828914b8ad2f56b490bd15a5e9be0a43c871a51ac51121e448be44697a96a260a10ea1be42f51e895a8ff1032f4ae8f4c497848c8cb5a4a062469d484910d237ad65a0deb55ed0d2e9b0ff48d1a5a89709191a1e8d3b88d2d49728662c8e5a234970894dad57aa7))))
(br 127
(br 125
(br 94
(br 83
(k 6 9 0x41495098d45153186f59a8c316a2102a38aaa44c5195260a4aa24449524cca34d818c81a4a8e32c1)
(k 7 10 0x11a4db4444b1452446d44a922491629192673112299d25a327166246d11524da2468936b39b93f02dd256252602b32324aa6e808912c4b3a4b464e8f135544ca414cd49d35448c10eab14d887a4e5f404958c9012c44066a915688ea1b3320a2c537510f22350f4acd4416621e4952c6932725e9390d4d549a3c65a297))
(br 150
(k 6 9 0x122c5115438449258aa1d8a53aa49b9195389fa2a871524492260a7d8b0d1526296229e324c458c95351823058a1956244d264e5d42c50e993161e0b128ccda4c9e2ab3)
(k 7 11 0x254c518aa909f5c953351664cd0e19a46562b34bc349188d2d55d2744ad364ed10974887923443a6ca3c661a2a28f22a8754844aa460a7d8a24ecd12f4510d3347d589fd6610e4b9f4415662ccc14f92e8d26e4392f1d688c52a28a91aa910e4b94e2258a48c97ccd368cc3446d0e4643f9954e4d497c652e162669fc404b13e8c54051a66a8e4eb3062a7c3fac4fa30443acc9746b450b49)))
(br 89
(br 128
(k 7 11 0x93cec26d5ec90ad242d14795e539925a935121a8a6a97adc8c9da468b91715e5a94f2f10e2dcec1468d2d54f231154693b2f56b27b3c644d632629359392715b191469099a8ca369249cb1c6451a4266a3466ad57b37)
(br 134
(k 7 12 0x16a53a2e6f17a28d4f2313b438bd53c3c81890abd92097a3c851712f2f8c8a72a29791947314932a266af4308f2314ca5681854f2f8cabe1f5b21e4d4c5090a5d261fc58a5d0a5ec6490c0c9097a4665a62c3e8e464c505ca8cb1ba8d190c3c9fd24486c64861e932f446c0ea337)
(k 7 12 0x172af053af4b9469933119261051d249546b04828bd96b05469054990543d7a11b05090a0a9721d1a4ec0c4696a538b54daf6a2087a1cf305628871492f53e8b87d3f50f13b34a350e45d2e29262a14bd53905534fd3154911b0318abd9bd4425d5a468c512146d250a21c974986f29b372725366e978186f43ca70f2588792c6b6975ed1e32d1)))
(br 83
(k 6 9 0xa9152bd0a38c9524595e244c962c3418cc52251a2b48d8c89d0f64bbf4c511b0d4288d04ad6d2f192d49898a92a6f055eb44468956488d6884f9a28d2d50a5786326c51a428d22a4492f192d57b01)
(br 77
(k 6 10 0x1232662d4c92a29781cdc64864c366ec5090cec4baf66f012325a9922033b060a7d1a23c895a87d23495113050d24c50d3aac52ebd1054490e15a4ed54468fb19162546430d4bc0e6ed1)
(k 7 10 0x97a8c648911a5a89f8ca4c5451a11b518cc0c8c89323246af55b011238c844a353e3245464698c65522a50120a9120a895eb1480893a7c436a28089fada1423552569a67616a5f0f25a96282a245a93a51d62975e93313a46d44a898b0d1519188d4bc6606d1)))))
(br 135
(br 83
(br 122
(br 100
(k 6 9 0xc115130982b3166182a951859e9a754ac5c53e5a28f1346be43b88d599522a535898914a854a8c609f695998712629162c343f421d8a3ac347c975224a94f56d4b59c515f259c4d1ad1)
(br 125
(k 6 9 0x266c10b34c4989fa8ca5513a3c34308e216610eb385a666214a9544d23350a8cd5318da4e11ab0c9e26f9)
(br 70
(k 7 11 0x1051a27cc4c488b354c843452a908b389cd4484c548a942cd3156e1a688f92cc8915130aa4911667c89b9bd23a28874eeb6d15190d2829abe496a6ad1898872467c89918567134dc599a254d6cadd46437d0c24888954921245f2ad)
(k 7 10 0x3042cd5321226f918a5eb4452e6244895529054858213185a569e0c186c64fd316b62f47ec34d11a2c589aac51d82449474c88caa3212622b27d60af4244894aa66a8c343f68e9ab466e254b3037c6582bd0957eb46b697))))
(br 104
(k 7 11 0x15923a810b346cd47eb24648f90d2224ef312caaeacc598d2c546c4c3159210e552451a0815190eb51f29192f486b68d42c344d46f28ab240921186a316a873161a1824d56691ca626089558893e51a274c564a1c8692e913b89748cb322459b1459c645992362c4cd32d09d2548955889be489a256a081226a2a3cc4c11827c8a3a552f4344d86bd)
(k 7 11 0xa50619a97264accc10b346894a34ee2a45688b46be446acc9a8ad54ca55e232b30ad57be454af58b13172244573151a12a56d0ec56485498248b165a29448982c516a44ca31731946ced0a0ba62853c97d6e326159a342358a11930acc30922c543b255e2bcc55ec3428e77868ad7c8ad464214fa39cc498aa44668225439c4e628926244a04868c38cb057afb)))
(br 125
(br 75
(k 7 11 0x26426e894c96221ab112585a4e8966cb4968be928b12047d98866cc5254485f25632bd0956093f51d6249421e8ead93532f524e4d449ce2f9435ea2257aad0a3c661a7c8915466ab90a3aa6fd2fa4e4389ba8e9561887254b109599cd5ea0fa6193454547519625f2b29a919a3a557ad1)
(k 6 9 0x182c50892b65854a913058a49c989023052261cdda32d0a92249162893a6e6f1673568af49aa4a4d66e3e41f333b3cd462a950e4d64ef5))
(br 89
(br 87
(k 7 12 0x1e4608f29528231462a6256c9e521951923256b168f131923c8c9308c932866bf52e0f26692b4f0f24a99b5b8b81dc6f1ecf271079334ee5b0973c97c469925491308746a5582650c14b8873b898a4343316c2568c92a5133369e2e44ba563261a3c345050e132953061612a64953310752751a0ea8d5c83d96c6554c841bc4aa1d1a485525c8b9649844295244c874c92ac1a381850e3cb2490ae6a2f5)
(k 7 12 0x7e89b9733b2f6a30d1375eb442948746b1443837b44b10f2b9a8bd456ca190f2d1724647eca44cd466e3251d2329918268a3a21d3265adcec4c85fa899abd8685cd0d5b09391b474a824d0a3c913432a28d5c85897351ad904929722e616ada65ea97))
(br 137
(k 6 10 0x8d2a49126a9383bcd49a9f3270a93d9f2182a94340f64d46be4ef4757ae4d10f9938f912a5e97e8e1a3274dd3ec5)
(k 7 10 0x13725c4b8468f24bdce8e162971e6a2af2621dd1721d3786b1451d2e4c486a5e6e1869715b44a6213ac34bcde5a24e4bc943d91249ca38de5f14699aa2c34bcdd7ad105fb68d19292a4349a913172a290a2f3f48c8291af95c82c522950e22c49d24f334ab4485aa22c5166888d4aae52e4ecb931437ab249ccc4590b14d86ccd2a2457a0835113faca2f3368a5e6ef5)))))
(br 139
(br 83
(br 122
(br 100
(k 5 7 0x434c11514a69eb30609674f3fa54304304ff5baf84a87f46ace9ea31667c91e246fd2455f13)
(k 7 12 0x2cc44cfe8916644cd44491328d21599bca50fe26c809a248d3d464dc4d95f5b9085cd044a49d4c9532113e434c53fa4462b44486324a8993fc06272312124226d2a7f17a4a89561a3e6e484346427f2beb697095a7848a3c689fc9f0d13f9354fd6e421fa4893c4c9a2294f948947609fc224a53049e22cbd344ff4b0c53f93e2451f271a24884aa44d14494a315827cdbe26ab))
(br 87
(k 6 8 0x4ac0462a02406924055b1322656d4b5994a17321256471909580a5c2968786a0227437a46fd4b626c9)
(br 94
(k 6 9 0x98a4655b14205354b89544c61a32c15596a485132d4731829b91c04486461353490319040cbe329b4b8950891a66ac3558812249192e44a6d6ad1)
(k 7 12 0x26a52d2c89a43231278ca5c3f5215c8fd688a51fa8960aac5a98a2acb586844d12a7aac44ad60212389ad5a216654502b9404d11325c982ab246069689bcb95994a8d0d15192a978ca14998c162864d3c21e6e1dca3a7d2c5a87321c9b16b4f378c19b8855592f2f868d115664b16272d))))
(br 87
(br 89
(k 7 11 0x668a197321172cd255ea11acd8086f0b637dbc2d9dc484fdb3a9e4067e5789c8c8995b484b7c4cde2025cd9c56edf132564628260a034524721a58254bd80d9d2f190cd7a838972793361a4850d1367ab360248422caf231fa6f09498a80a3536234994796e26c9)
(k 7 9 0x48cc90fd5cc648c8c52b4cd9188b64c045592e2c4953364664bd4629213364619a60c043059af5648c924664c049190d21acd64bd52e9b14a6083d886b90f956a3c289829b9187c88d183213f4eeb9558f90917cae47cb159313))
(br 122
(k 6 11 0x6f0deb318a4d966a50cda1852c8428b35364845cb3566344146951fc629a345b1ca45264e9fc06272312791a5c91921a1856d1260cd462c8e26ab)
(k 7 11 0x4644bcb4bd12d408e2b50bd40d1a40cbd8c96b012268c89b11ab333606b921a4b4bd898a517b3117323136c18c82aae51940418689428895ec4d56c5226206321368d53646123a8c64ee26cb344cf99688c89b9b9375f602166a6c06266f166968b544c9130c9b9b859136511e6333526e809660d6c58988d4dc8d7ad1))))
(br 137
(k 7 11 0x2b49b1212ba9c7a89530572770f55383f8d26f238379dcb61fcfd1eb212bacc204b63f57a2cd0190c6462966122c55e9254c460922f5262c57cc14488f9306427e84699a7c983210f67cbf4ee5a47cbf58aab07eb15520913f51e98ae4c57c9213f566c9)
(k 7 10 0x5c99260acc8c8bd9199253c90c64c94d891c854e3f44a99a8d1fa90c64909fa4859ac959c049199225d2a818c92432354880c8d7a3242a592c11055ea4323091ac57a974d94e11a64b3430a02790c1828cd649fc66bf411b0150e465454782c8566f5)))))))
(br 123
(br 131
(k 7 14 0x12d4f99a116409532d40c1026b81a7caf5a8af15e8d15ea9878a91529d152a708d2a4f6af64ab417aa986817aa937c368214186c0d6a648a9434bd87ae4539520799a8a746a7414f359da5c22e5a11b3512e46cb676a9878a70de8786f43cd6a964b444582f50344a7d566481b53e2f61eab10f9693b53b255221ea0aac4291a48b255ec5)
(br 137
(k 7 10 0x32408d86abd92ad14e304a0a8cc93b8a09bd0f5eae47c97a27d46262850febd5495e1525ea24f90af869f251d352ad533187854ab41533156abd92c51523c854a1c9f29d1a314a529c1aca730a8c45aa65a2a4a329d0a27ca75e887aa487a9d92d1)
(k 7 11 0x2762b65ac5206609035a85162a6c4ee1e558ad15a3bcecaf64a9c3fe0a07f9dd530543c26e5e8ba864ee1e4ed930d538bd40c9d09fb165a1be06a92065ea5c1533b4189da9c1fd529b4b8a764c366ed10af538770c18698a5aaf48698a5ac0e6f01)))
(br 87
(br 98
(k 7 13 0x49cff30acc97a273141c255661662cd174789a0f0f12f254ee898899c43ba829583aac2cc3794f13939ff05056d1ca589a0e82a4480a1a3e48ba0c5491a5294648851a960277958a93e54e45c4c53a1c55af914ea98992d3f50d0791851ead0f2a51013c88729e5e29e268d59847aac998f62da1e55a1c0b68d5989154c4e0ec9)
(k 7 14 0x23d9287c2c5a8869dd1308b8ba3d9301232648c923c38a324cd52834ec1c4a95a415ea0c98bc362a22f0f85881c1c3fc9c0af2b2b64f4b0b6a593a1c4939d56a1c52e2348e9fa3fa5583190fd93a068ba428696a52d5a1031fb2790dcc90a5d4b4c866a94fec980acc21a55c97ccc1072b54c855ac916686c3e0e20c42d2a8ca5c28d1385b2464c1d0f7a8bd2ccc109d2b4e61b490917a5a356686b2602a7))
(br 83
(k 7 11 0x1fc869ea7da5c3258aff1f686a32689317ac3c296f54652e296f5649fe17a86bee1ea325e216f529685c648690142e332f4b87a9fc809eb2144c688d152cbd5612e518a325486cdcfef56484faacfb02561b3397a5e0e17a2f63643432af546fb324255f6969013ed7a977f90d0ab42e5ad11f683a3226b298695525c85cb44ee530d68a1450d0b68af43d87655905418d6839313ecb3a2f3785bd61ec1)
(br 127
(k 5 10 0x59856b360e49c24e894bb34ad2e5f7151667d99a1669712766bec66ad57b01152c5)
(k 7 13 0x1010b98a8818b38cb042ce06b58098b35101316325aa947a842bec9bccda20c920489669310751852a5c9134360acc2d4c10c17a9254c512cd59bee163ed8b0f0b34b8b96090325d135a83052eb33ed9a43cc915a5ead493a1e81881ab62a3d455c0c4186b55b46669f02eb0489998cd15260a556612ac14cda2974e92f2cc819038ca7c8189740d92cd12e1669f15a5c8ab26caf9ae5e66a3e06b58098b07))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 121 (by decide) [106, 132] [] (by decide) OMA.W315FirstRed.r_bits121 OMA.W315FirstRed.b_bits121
      OMA.W315FirstRed.closed121 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2)
      (fun q hq => by cases hq) h3 h15
