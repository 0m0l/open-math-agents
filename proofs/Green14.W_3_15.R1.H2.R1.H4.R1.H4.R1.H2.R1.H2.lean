import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2`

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

def rootR121 : Nat := 0x2000400000000000000000000000000
def rootB121 : Nat := 0x2000000000000000000001001fff000000000000000000000000000

lemma r_bits121 : ∀ x : Fin 218, Bit rootR121 x.val → x.val = 121 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits121 : ∀ x : Fin 218, Bit rootB121 x.val → (108 ≤ x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val ∈ ([132] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed121 : ClosedState 218 (rootR121, rootB121) :=
(br 128
(br 126
(br 95
(br 102
(br 100
(k 7 10 0x619f6a512e3ec979f92b7b95ea10ab8b98618237986a31ae47cd71ae2e61a94db0310d46e5e46d1f7d83fcbd860855d8fea50a38195e165ea8d123434fea109b5d8fe1b5495192e898bacc9e86b2ee9221e06579f646c14a6b4290e28d49448ab3fc5c95bed42c7)
(br 92
(k 7 10 0x9190e285269514251af4242d749a469f23e6b93e4c46ba7e1a3dd7a6f14225cf7499374fc919e606b52629593f25f1d27e28cce6b91f51c49a173f4bcc57afb182448c113e890bb2245e9ae661224a912519cdf4de1ecab2544549735912bda38558f6952429caf41eb1b305767ba7e4717)
(br 68
(br 90
(k 6 11 0x15923e58cabd05295665e47dae252d781c341371b3788d964819554a25d274903d83dcde7a7dd254a2070d49b1c196825993731cf74983382599eb31b26e8bb4c46bdd361ee9f9271d5652ebd)
(k 7 11 0x10d2f4a38a327e46528a3a66a12544aa96531721a4bcd73dd375e865a36c718f0d1ee8daf5422ec9bc0c6ba6f1b5989f1af030f750af6661ac9b182bb13e6384d9cc7f5ea848692a26f29a4a943f8a52858e30576b38b9bc4bd424a8509964c51746d2ba4a958e31c975e92b46d2312e12e9b21e372f2920ff495097b170959c829a4c7d66fb))
(br 80
(br 148
(k 6 9 0x1666b1824dd666f1860f66f30d2a2ad8f470a7c5cd629f173f86b18e599fe6ea512a2ccd62ccc73fc8c35d3e4350346c9fa063dd3f333789731c63acd6a93)
(k 7 11 0x10d2272b0d2a0c8c0f74de826f30d2b1d0b3306d631d4a2f4c7a39334dd1f3c8a517a63d1cd216a34a9463859599bcfe166b5166fb1f66949d24246695e9664b917638bd6991f48c18eabb1c5dee1eca518efb0919ecb2b51174cc34cfcf75e92363879165666f3f8f73ec639a6b512a4561a791a52739))
(br 96
(k 5 7 0x23446a7c948591e4de950af4a87911a529a6922946ba34a394a2be469594c5c4a966fb)
(k 7 11 0x8ba834922e61ca49b91f0d7498baac9f8cea307bc34436522ee922ee6f173ed4a7718622ef52470322ebb3dd560d21fcf31f1870352a54234b25589c964975aaf46994b4dcd32072394826c6b81926b514ac33c840cf591d04794a8358d33dd766f19e46cf735976a506bd2c67cdd6b59103206b59ba2e7bc8cb29f))))))
(br 80
(br 99
(br 122
(k 4 5 0x44c909354866ea70c1558850d6871fd6717)
(br 107
(k 6 8 0xb545c4c86f32445cfea559c6c4e52fb693749c2c8e87926261215322248510a30a1c738baac3253214a98d1c98cfd56fb)
(br 142
(k 6 9 0x13725e9b937b59bc3ed124ccd44c935525370f2448cb3f5aa4c978959f8999a89991abc154819e497498690fe449542ca154e07935d25194de2e13732d256a4d5f6a5)
(k 7 10 0x4bd4f48d370c24b9661848555a6485bec539150a555a1532af2da5754b4552626a8965861304d21969abec999888732451a642ae46691234ccc55e292892927f0995251227efb2daa4a64fe1fc8553aac154794c9394d43cd256a9315ea4b2d4b13))))
(br 89
(k 7 10 0x7ac5c7a9af030d7528d74dc7f8e87f21c0dea53fb5e06b526226ab526cd730e3a7aa5c9889fc5d378e88da7e4d9234cc5dea2d4996ba8c9896a1d58625cb530e3e25e9fa6452ad5ae4548532446deb23274648aa8d9fe2eaf)
(br 94
(k 7 11 0x11d1336b9873926225df64c88bc4ca089722a597dd25221bc91a9d190aa997a87b13248c5447e8e976182ea44246993092230d2e771ed72a30f7488976189c912916b8734552325c195366ba263ab513224c972463a1f64d922309ec8b9cd7212e997a91526245e6a7b25d86d3)
(br 74
(k 7 12 0x30c7b86f1ea42a64fb9f913236f52e64614e8bbd4d71eec33d87bb0d2ea31234c891a2ea09bc99558a528e52a5d86af06f3ec8fa9ce6474f529d2e244b91ae5ca654628c959849592b309f6539cc7a90b6bc0d26c105790e993ec578c210e6149d3d7245c1cd824ba9c43a663a15e43a64a77a81ee3e47cf5a3a5d86d3)
(br 79
(k 7 11 0x43ae42965f1314997c74d71178e9af030854d9861ee2626a7b6bbdc4d4938ea5c43aae53a2e6b8b935d231ae6114e8b9cdee10e8bc744cbd44db5e063ec1d4935a9327dc74f535d2ec1042a64c3988c148c8193693133358e91b47dead3)
(k 6 9 0xa3093afb4c69b0c2963685abc7b94630da657cc429c997b853ae4c3172995191710a9929c8ab0d5f1315e182d328d321358fa64528d32ae6b178e8699829909751c5dea6b8af244a525d8703))))))
(br 58
(br 100
(k 7 10 0xc713ac3099639294bd1b09740d32c15984cb1c4cacc515414c9864ccb6ca5218bc0d46d70995984cacd8211b68ac58ef522a4b83d51b170cb8b9862ad32778189d0c14990d35d563da658e22e3d5868d15f5067e1214bb0d4197a1a91a6566af)
(br 73
(k 7 9 0x8ead4818b54f8895ea445793e35e06484c7539f631d1d5ab0447dee63843c0cc725e3a23a27642c77a84bb04c76bb446893634cd12cc4bc0dea1237ba54b327e47a1a988a0cbd66c7578a32bc8986585b1c59a5c858a335c0dae99)
(br 145
(k 7 11 0x344bd0cb1ad2f0315651c4c429395e9461a72b1462f5ee4bcfc3452f038ea629b17a4a84da9c9ead45e98e4a96a4b5889123495608ab40c4c4f6c71464e503559369514197a2e4fe3eb34cabc25d3230460a9c2beba17c9b4f96699908609bc2baa39b8d335937559374da66060b39092a9912a4889527ab34cabc266428cb062e25da2f5)
(br 55
(k 7 10 0x6b99eb5166c706d948d119e953ca4413a4ac0d0e13781acdae23295245ea2329557b04699820d781a6d6a892068988ba0659a8cd37a8b3167153d47ac0d363dc2cd0ac719e47d3759c0dae5550d21a2ad8f3118e86c54aa956c123646e32a0acd5e99)
(br 46
(k 7 12 0x915e9eb372731f136b11666093d183196b9eb170c12ccf20d681b0632345131d2624dd662150344d0425522989ea304b56bca414669c7cf54a858bd58e3d4912257a13a639231335cf568d1c31c6baf5f64354e618245af032f56a23a33cb36bad48f9ea2ae06c12368eb1da359)
(br 37
(k 7 12 0x24460aac6b8c3519a71f18ecb0b122451a46266ba62bd16a45d22608aab1c60a5532af22e5e9a22c58ef50af2aa8cc7d4e618d32d44cabe1a47c12f3f7aa8c2663eaf598af26eb5244895e8b50977aac44bd5e996384b982f523e97abc8f91b9fa6ed725e4ddaeb523e166972465ec381825cab9f89740e5ec113f8d99635e06b51ae25c950f29d7ab1da359)
(k 5 7 0xa309960956f512e2655631d46d70bd5196ac318225d1512a63aac639ed32af)))))))
(br 47
(br 107
(k 7 12 0x13316b0320663c5c5784a93252b1c2667eaf8b9ec24e7e2f517639331394ec5d5eab094cde0651c81cdd8e4cd1757c2c4cad64fc68cbeb24f44a93a5c8af3d53321a393f4bd92344599a32f8c8688de64a150313264abe8227c2956a7b28c4e93264acc6393e27da2f514d8ba83039bc6c2958e122448ff3f518c711ba3a5e3267ea34288acfd2613f44b1d7afb)
(br 139
(br 122
(k 6 10 0xaf1925c93263982099306069d2cd54ad8d18d95b4dd4f10a50523678189d2958e6b09d1829912394a4606192a342b144fcaf31d0a32457a644eb060624664d6d2eb3)
(k 7 11 0x15e9932457992a51ee40d4617a35a6ca329da611a4890a325630d57ae415b64c0d466984dcd669c0d7255452992c52cd5f4517a32c32d0aa56383da149aa72bd32dee1cc32e46529928516648ca5589233957c4c658b342a0621515091628d644c0cde304b19ee60a24818af2ccee2cd3727e81d55467da6434cd6b99a9151f69716646df68540d4b1d))
(br 123
(k 7 10 0x2833132c506632b4552313e52851e1a68a4d7261891a1a95a541ed32c757c6ca49491bc57a66562d485257494f84c899918b10f69995abd8e224b92b72305aa44b935cad7b1d0c1538bd5a9864fd370912966f1b12252a832b8692362848d41aba9c236aeae8912be829930e6313)
(br 155
(br 122
(k 6 9 0x236a313268aec48d324f98e2357a6b0d3859762644db4636246992428da7cbd14ec735d5446d3e5e962608bd27d333118e24481a657a1825dc75a2c5)
(k 7 11 0x2ec345769118e4b844c6d76a51136891d59859a958e2e4639671d24652993135d91d2e5a61325ac744fd4663864c6d77131662d4b18998da9d8ea5a4a142bb1b0b968cfd4642c59c6d2e474b969898c84d109998a270d2361a2aec4eaeb35da4c0c59fa654669889a3aa334d224fcd35caf48c86b1359585aa4c5ad66365dc369f03))
(br 151
(br 87
(k 6 9 0x1334130d0328227347283314c9864646093234c34abcad4e9506fa096242c9b4c895a9d72bd05dd0532b3)
(k 7 11 0xd112eb30d12cd2e9311d4baf44bc0c3f8773d4e62667d9a2933d52e14f8dd5606c103b9cc46cee53a148e98697a489f2cc4bb45ea1731525c7a9414889b3ed325ccfd7a1869781a8c0b38ed44c11a24f9663bc6e9248444cb9428a52e4ef0d0c97d96a1f6854cacc3ba3a21572d1ab95510f4f2aa10e6ba7c7606bb))
(k 5 8 0x1a31b1963ee262d42250a22596fb52828d0a3d8fe995788db45eb3f))))))
(br 168
(br 104
(br 107
(k 6 9 0x9726f0359b044e91210a991269d59b1c0973dd663e2257ab526a1a59206b97c651d49864c6dea324938189a9ec5ca3a6515b46cf64d88d9eccb374663ea3)
(k 7 12 0x1968198224d6a89032c7d76990f228cbb4c8792d5129b18a32a8217a49a256a912362ee3e1375da344ba163247cf723e4fcda1931f40d12a322e4dd3d4d6462469f67aec8c9358f89b81b069e1124dc0c0ca978f89322606a31334bccabb12665ad63ab908d348c13c88b84b99e8d8faecc15c8a322e8f84b9671747d468d64bd411747e6aa39929725e8fb3d46c3))
(br 92
(br 94
(k 6 9 0xfb18432aaa8c8d2a72443593148cca4c46d216aa1b4858ca64448fb26a91919a3a650a45c8d4886d2448551b4c4c9190ee3da641366998a354eaf)
(k 7 12 0xc308d8fa9c51a642354eaf1562ed4a34caf06ba79aec14c98629426d0e2ec6b558bb52c5c8caaa4493523f232263a26c8f1dc35a1e9e6ba6469b0cdb03026a6dee3ed2e1e48d499ea1ae99818819ea6b9846ba067ac5cfb0d647d22c31124d5233286b48e06995191d2b3352469a9348ea4d6a4bc7a89981cdc9089ba6c7a90f4f9ac7c36a6a47e3a295ea5ac60cd44488736a9523a7c5d769f))
(br 100
(k 6 9 0xc513323f3552bd44e94a4bb0c2bc1ae2e8fa8e6a2bc8b93261a8cdad71328b98628240ca38ba25ae11b177aacc10344a74465212aa642bd038ba95ae1358ba95eac7)
(br 76
(br 107
(k 7 11 0xa32bc3b8f728d0a9f0934b826c7d4624d5eb30da16a8ca248dd5d0a57926c70b31fc67bdc0d689196b21963a975a85a9ec936389357af48b91f47521ad9822ccaf22e8ea32c14d91747d37858a0cde3703)
(k 7 12 0x2cc32b1c48d0a085abaed6651c8dcdc6534d7a9b18e328b331d8a1dc9f2f52227c3b9f6c710a23695b1d2757026acd771f14a4f96703438bb2145daccab85992ca38bc0c7b9a63dd46bd4dc744d4ee639661de3a23c4697b1f15563cc45d8bb91acce223d1f097a9d7a48d5d29d8f3132abc9785548d19662bda388eaf432cc415e699dccb152cc28cd38fb3e6a40d4ac3))
(k 7 13 0x11730c69146578359e54a6185794ac5869dc6b85ad64653ca7cbd08d18b178188ba958e35c3b93e910c58ba948ead4f235cf523435cc58ba9435e43598cb045e8c7434bd538bd7d8b331d1716b3501ae5e59aecc729d4a31d6b4908d9eeb54daf63a0c128e3e8197b330bd206a563c5c5ebec8f98e1bc9126b1d5ead5ae89)))))
(br 36
(br 179
(br 87
(k 7 10 0x9fc6c8cc7c5594e5dcbc608cb4b8c73d84c9ec4ab044ad7a30d2a9725d1c48932264da2358217699599bc3045da5e0663966c905992b3d1224ad05ea244de5a8832eccb1ed4e2cc4c49f8959cc7ceeab0debb17a599ed3323)
(br 97
(k 4 4 0x25c5992eb519e51d2ed3)
(br 107
(k 5 7 0x26f0359b044b89f25d7a25e06b50bd4f8d14a8c1156d13253a2168da14bd40d32c7)
(k 7 11 0x2f4c117a4fad41ec734a94168aec63a0614ec12d49fb44ba13b031a2bb31cde8712e4f8a7156f71a24aa5c55c0d8211fa7c343dcc18f997171ee6594d4e5458fb444b9593250f035d89925ca769ae40c18baecc75583d9821ecc168aecd331d4e14e3593a77166794b88b98e60aac34cc14a922a73988baecd309d2ad83030aa9931f5db44c71175dacd0ef5))))
(br 190
(br 87
(k 7 11 0x2349121a2574724cc98f8936ba5c2566614e4ca54c72ab0397b0425e30c99a3c84619332b4a89d2729963cc44ae2e28ac90f2468ee9997acc469624e5220ef0d14f2b40d175c898d1c434b3469033bd0489ce53323)
(br 99
(k 5 9 0x2d61a1552f59a4ccb19731103292939784ba4e6f1d13af509cb44c94e8bd24d1240cbd24d32d7)
(br 105
(k 6 9 0x95c7c65a3e9f0994fa06438a4a7d0348c74f508d53a0623e993ed174a97ab917a4c85392f1f45d72c3)
(br 93
(k 7 14 0x47c5054986cbc1563e2cd273723f3111224d331d29290a6e2c4890b333cde91a667265855d67373dd2620649a648ba263a26e7ba4ccb98a6c4f8d18e849b44659269f1a25261a7789a444692a3dccb26f1f86825489339ef1f688f732e2e4bd371de06b91a298890b466e344952ce2ef5)
(k 7 11 0x1131317a68a6c5eb0c4857ad717a2f49f3988fb5d1d4b861d051d0895eb5dee12ec32466792f1d2669bb5e06b51ae04fd5d4739c6c345726ba5c4cd31869a24353147656f74988da66d12cdea1ea133558ecbd371219bb5e06c1)))))
(br 100
(k 5 8 0x2346ba644d90310ad15c9eabb0f542932c711a2cc1ec77a0c3532af1ae35d8e35da29d)
(br 145
(k 7 11 0x5ea64d12d42d4f65589f1a2869dd77130bd7b8bb1a2973de3a4352b1ee9f98a6c5e83b92e99818bb8b899132bb68bd423ec17b89593f7d9cc9b4b84f8ef0d1373bb443bc0c9ea26a7c5c8b9a2f75d8992d4a769ae409598cad171730d5396a1b44d8f2630b24a9fc639ec3d9dd32af)
(br 73
(k 7 11 0xf71a6a723efb04ccc6368c9314663eaf2066890347c8197b151a657a071903baecafa6c369e1a657a549f98ae49ba6231d2f9092f8c88ca8e9929cd18fbd47d81955f5518f2118e81c653209da6c851968b5c9586995f2b1a657af4448aaa1e9e6bc0c579aec74c8912e444af4c75a82d50e6bc0c9baec6bb1c359f64fe3e6ba5da31d)
(k 7 11 0x1394653128a9ea7317137598d744d0427491255823ecd144c748d91ba7955504b5262fb9f8bd40c8697a63a9c5ead66e4345d95eb30af4cb1c5a9870397835d7b3314e233032f56b371868697a638b530e072f2ed642454e29cc32655e0a78f9eac114e61a568bb4c26586958c18babd2a30c4b8e6b534caf5e8b51fc4ad36f725da209998abc5389d68bd4558ab4cb5d8f47))))))
(br 179
(br 14
(br 72
(k 7 11 0xbd5193e6b1ee6995e4ece41ae835e86d3ba64589763dcd330ae49c996a497a8914a4f89f29d7245cd1448919a6612ec7a939819ad3227c5293f5913e53ae465a24578a71a66b3ba66fa6511723abd0998bbd435d3b035187bc757645da7411723d8af25c895e867b0c5d8d71d35d3eb5)
(br 68
(k 7 12 0x8d8aabb2d48f8992d606c110a518fb29e856393a5aa94096614a8c94e5a2192d181903344819a2b1954819a31b1a2f75d84ca8ca76984ac6503609595aae460868a8cb51ee2d637574287db1c8d9594e92eb55e852ad49bacc8da8e06d7)
(br 66
(k 7 12 0x294c78cbd4aa8a78c96aaf0591a5aed129e2ec679669a90369bd50e274bb31cb5529171173d967554645187b4e4ef235785195e7b25cb323a51b3c1ae32a56ba645290e167172655e2bc9d6bb242557629da61ed5e324a514e7b5186588fa9cf61332332576af35d2eb9)
(br 74
(k 6 11 0x2c43d4af8cb043d48c906a32eda2691ea6b95e176f50a3529ae619dc8727243976af368c3146d71768730a642655e264d15d847cf63baed8223ea32ecc2b9)
(br 76
(k 7 15 0x609dc3b8a35eae49fa362a8c246c47d1b48da24d4a0c8e2e555d9a648c68d3d82f50d11314d4c2bd5184baf56ac318e7b8f5608c128c978db5c0cabd4ba725dabc4e8c15c87ba5cd361863af45196a4e983036ba0c0d2bb8f8274c168966bb7a89d304d32ee062cd552ed5e87)
(k 6 8 0xc10a75c87731cd2324579aec138a5c60831d038cb044b976c938a1c5798640cc16b8c335d921eac1232d11762ee0665b250e9d))))))
(br 87
(k 6 9 0x117314a70c38fa66454c18baac4cd1f8198ecb048e42774c9922458a1b4b51234c9dc9558c6c4a897a656623cb32562ebb)
(br 107
(k 6 8 0x3dd1b1124cb1c91236c118e184c70e6c125e36f50992444ba256a2168da258ebd1334de1616651cde3703)
(br 97
(k 5 6 0x671231b19eb51468192e9d0b54692246d2ef70b94b99ed3)
(br 122
(k 7 11 0x10312a42b1c53b4c1ecc242a72a3091b466e174a0c8e2ebb03b8f71b518912e5a6345175dd3c4f92e3785ec7d4e060cd572177239cc7da246c5d92e9d12a48b062e73236818909668193768c7c60c5c9ba2f1b5d98e46da687)
(k 7 12 0x12317663a9c2ecb38fa64818a72d4fb399030cb40d12c7a78a312a68aec7b8fb47cbd40d463dd774f1498d889918f7a09cd22196c711b55d326589f2cc266ae99b463ebb25e274de52c0d0f1d176818bb2d6364c44a91b4540d82698bd345ee2065ac6c81b0481b4d0e34c22ebb34d2a15648cc153aec60a46a368c7c34d0e30557032f6c62068d9eea311f40cce21e367baec4aa065eb4e9eb9))))))
(br 100
(k 6 10 0x618616bc7c59bd44c91b03087599035c8b37aaec3d54ac7090a64daaf18e10b99a6ed781a748195e265eac1)
(br 68
(k 6 11 0xc124435d463445290e671a28ba75760b586b5d318d86ba7c5c9aed17b8b969c7c9882d5ef13488975c8246831b3dc98b1daebd0d145d76639316991f173170c755c4deecb)
(br 76
(br 87
(k 5 8 0x46d3321a63d1c263559aa8f1f14e40cfe2cd772f139368ee2ccdf171664d97645cf723)
(k 7 12 0x25cbb3dcd3172acc84438f734d726bce44888b9eebb89936618b193abb4396c9c8d74b848deea312b61b4e3e7711f53d0e1a6871a74f5c9176191b6bc0c7b8f734d3634d722633561846d9eb531c90a36976baf44ba0625c98986364d468a0648d3f3714191c5d7610391cdc0ca911866a51e431f6991b48c81cbc8ca471724621cd74fcdd82f5))
(k 7 12 0x35d669d2c44387b21c7d94e734ab045195e7b9a61465ac6cf714ed3399171967a8a73de629f5d8c133e06196bb40ca29aef723e98b4c378f63ba46af9ca442ae619aeb325d3a2746d5887a9af330957a95f2f1ea6bcdd8319176818bb2bc3798630b4c81b052a2067baec53b4c53abcc14684b94f1f45c69bec7a97a81cdc254bd8b8f734cee3dd3e81c8d22b9)))))))))))
(br 107
(br 100
(br 89
(br 87
(k 6 10 0x24286a644d92f8ca7ab527ab6a2b1703c8a3ae90257939170ae8dd250d97d0447ca096b27668b5519fc24f413c94166a4c49e2649d46a7)
(br 143
(k 6 9 0x42a2a3fc6d03236978b927e7d90a5c8d850933218192f0fb214bb0412952512a525c556929b5ab34689062d4a70dad14b92f16a68cee32264b529c4ed1b3db466ea3)
(br 151
(k 6 9 0x26ca73345a90b24d9a8b26a869a21ac5263686b36829714a42c6b429413452618653a825d3354246c5294f1714e498d7197ab1c56e8245cb53a8a122e68bd4ae22ef53588d86ba5bd54ea3)
(k 7 10 0x81cdc5a88b6093d4559b27051ad5191a321818a3214a18d851a1466a849abd466947038b850c84a322ecd0f245d214559b5f939fc4b8a1264892185a99a22547033d4a12b845b35262d5154845a9a31b14626d9a28ccd81844b3542297417ac5cff3f))))
(br 99
(k 7 10 0xa17dcfc50cbc4592624d4222c7f1ea8f61a949789725ec1236f728d4210b11641c6e5ec17aa9c14944a2d4a0d68b4ba06b524219b15938d114a45d4144d24669121848552a841131752bd65e344484cd5097e7eab12646d273d89f983271471514acd4587b1424553b1b4183c99a7d28556af)
(br 104
(k 6 9 0x8fa352e2748955847897979219fced0311214e359b52f1f5ca8c8191f1ec438f69b2ae7e40c9fc7d2eb5)
(br 129
(k 6 10 0x13a1ad86c111647d214b8cd4fd36b5027a6486a2a8b13217d16b90beb59f86508b44ad4fe4d494a67191824c96b378fa8c19477af933554419d49e0752056a83518a129475116a0a4d9aaf)
(br 134
(k 6 10 0x3b88b52aac459364bc9353b0422a9fa2d96b50895c92f45897a2d2627f171f67b8a50fb44b06972f3b8b9132778fa8c66a2a26d2e27e609cc7ba5c05ccf67679afc544b97252b351626517504eeaf)
(k 7 11 0x9714b32d6b1516a284a760d7c609372f1365acfc44e7e57d1999893d7ebaaf0a4a3f155195e112a30cd44ad451b04173153054666a8452a7e6683fa8ca760bd48aa7ecb146668cd528a7608afcf54f8aabd1717))))))
(br 125
(br 99
(k 7 13 0x264899faac1fd82a513f22556344669139a88b52a256a8514a2ac19a8fa4a948993f43cd493a056acb156538a74f89ba4e6692aab3784388f5193f8999b491829899a5926260a568e10e7d112cd4748a91298a9d0225c9cc542ad0e51a266a23cab116c512aa712a669fd4aa118227d3f44860a645593e894a822c8f50a259abd)
(br 81
(k 6 9 0xb9186628a56088f1fd3505d60a54619728150c5c6281ad4b2f608b513f44ae452b06760f29fae497a66277299fb05270d0895a98221a8ea2489cfc8cad4475192eb067624e9fae486a3a8cb0526d1)
(k 7 11 0x1170a54fd962b28933ccb86a2c9f12ed1135475194b827e898aa2e26bd13e29c7f09f2ea2c95508a7035cbd2e7705ca3479458a5cbd2e9386893688a71bc8ca4c98a325d049a7d17131131331b988a18ea557ac10b54d956524b52e61a13f44a2c0cf1b13f4799e37a2d129b172ab0cf5c8a4a7ea123ab544a5d7acd)))
(br 140
(br 96
(br 129
(k 7 11 0x33c9ba7c2953e4a59e4ec4fccc5a9a337aca1c27ed649ab252835a9441d64b21bccf68cf42d6b253cc323e679f40ea59226b2b514f3da669220cda33da2a329a13657d8d27a38992bc9313e67a96761a233d6b3b4ceb321)
(br 144
(k 7 10 0x13a5087ad54a593b4ba4f654cd1c49c73276974ca4ca5a4e4b8a146d8e25f654544ce76971432745a9411651d2e5e456662668da4e9f2ccbd25e9dabd6a4dc22ef62f4f5a58d12f44c8faa78dcbc4c83e975861e47d68cec4bcaf458b94fccd2f59)
(k 6 10 0x1275ac5084be96286374fa4b1c6388b99857949508de8b14237a6e4e292a1146f5a5c5c379262e93326445936418894bd4eb22372f49e26bd1464b94b49c8fa5cee52d2725d7a07d4ba6526d1)))
(br 99
(k 6 10 0x2942ae5ebd055d24bd378cb4090324ecb52ad48ba36558932bd669912e2069d2649359b445e853a4e8b32c53c6d2e49d2f8a85d0fe97a0497a4d661174929e8ba1c1fd027912653c854aa1)
(br 87
(k 6 9 0x2d64e8da64bd032d03275994b170cf409471028351c0c33d322044c8f622ab540ced1b102cf24d7321)
(br 90
(k 7 12 0x2948da77590a152859573274be2a67a2c32d1717146214a10813f99ecb9385665f218dacc25ccfb6a3a33ca9a26b2bd08108da9e5f592b240af446eb31f598a312ebd67b4457e8e13a35a7c0bad1ac91d409fcacc7d6651d592e62a47c7f1429f1428b13bac83183793e8baf9ac7f9ea054a05b51cec9092128e4e8b1324f8874852e2cc2d9668951c6d9f03)
(k 6 8 0x40cd111740d4268b0c25e8b23e49a7e4222a8318697818359269768ae4297032862e67897a150347da2b3)))))
(br 90
(br 155
(br 94
(k 6 8 0x304b31829b14248ce4a78609acf74da642ad8e156c722e2646d1f2442ae268fcd4459564dc75ee2cc8da3a9711d37a6d9a89)
(br 129
(k 7 8 0x1e49d479ec6692e1953d528831ad829f02dd653e48443d65a266a6c346b24b8a3b4481448a7ae48da254a0a532a7d82a319a408a4a253d528c1224b99a90b0ff2713668c843d8d1a0c6c4493668c7eb2b3)
(br 80
(k 6 8 0xa310a668a726e428b23646cf73d8a7459369f040b351233536b30898d81bd9a89598c119a52cf4650cd37a2516c7)
(k 7 11 0x11744a8c13b4d5725b329369f0994d9351466696d12b3097a4a7226c3da8c97ac93924e4ba3a6f1733516651a04599362054627e8728c2fa76b94bd64b6d113e116cf26c67acd3228c67a2c67acd7227e67c349cab21be920df1b86867a2e6ab30b322d4a2ac9ea9692c74488911291116136b30835047b51b3cf21ed135911b4b87b51ae5a285))))
(br 165
(br 104
(k 5 7 0x28c89236cf2364f92f52546b32369712e45c67c841750e4fd031d51c0c44e721569147512bd)
(br 68
(k 7 9 0x52b2c5191b67c0c478de81c3427e8b6588bb2c8aa8e06810fe6788db3c528cb409fe7e978a3116819bc3794a409fe2eb321a9a86f24ea5a482dacc334de8b5088f8189ac5c5293f40c9d96c712e599591bd564d51d8984beb3151598aa273511612c6f55c75ee23cb309619c65408b337a5d9abd)
(br 50
(k 6 9 0x2e47b25c4fb3c1fd161ee7b19a4554e8b4f93963a849f92e5299e45d0263b2c6192e4fd4623d3f14a7f458996393f3043c9fc2e62a529826b4f91d4844fd172967c0c33d32bd)
(k 7 11 0xcb2f4c71293e93211659b2c8d94f35c0d7246c53c5c6087f8aa7e8b08b52b1cb308b16e2e8da7d421464b99f0332cc70cf24e6f5cacc833d0974fe0622b0322c29542c722af713e2858e1fd672725246ed73f9e83fa7c8198ea52065eb042f48b31c9f2c8f240c9f5cc569e53))))
(br 68
(k 7 10 0x45d0d0cb55b1cd10cf81a1a4bd661464bc0da249c4ce3af713f4d91b4bb357a4b22e49e263dc40d0f3f206cf8e843b1c7baf62b35149639a24bd1b49d66509176595b2931b24f1323a5a64e49e2af710d56d364b966cd5e8599e51b23687136cd819bc31cb3668f711b4bb357a236873349f91b67a8e061ef2724f1322666c5d9681)
(k 6 11 0x1970d19b032f497053c4c4f9acf72c9033cc5481b3c5ea6a4b866ce44f902798a86693597a6d66a10ca4d93d4b96640c81a0cb367a648ba2645d132c893a36cf0accfd6649d1d67c0cf2d1))))
(br 85
(k 7 10 0x112bd13e4583924da23d43db458aa30a15e859a4c45af572cd2363d49caf62e45c52912a7508931121e4de4c53ea14c84e91b0a29d44bd5a2c719a7a8c719ab3948c31eabd489a218e31d66a11267ab44f230c15e49dce7e2377398b1c49acd3223abd1159391b09d98a2b274f87bcd444e6a116491e4ba5f9f8a12f54926af597b1d1341)
(k 7 11 0x117214990322e8199546b909b116204f61fc6fa0a259ab309b136599fc9717244d1b45d1d44a2d9abd22e3d4f753d3245d4e184cd40c53c85161ee7b22c7ba6d7a1bc5d0ba9b037b362e895987b2063096c3dd3645d353099a7f132971038b85d29636336261746590a2d3ec109328cab8ca27d4e8b6091b24ca79ea22ecd44a2d7a504a70813f94137a2566c7))))))
(br 103
(br 125
(br 99
(k 5 8 0x9fc4cc333430586a7182a509face2616a3cacd4a66a14bd)
(br 105
(k 5 7 0x6199a13f9dca51b5cc3425c8da2a8eb344c5194bac572bd)
(k 7 10 0x115172b522acd097c75195e89bc75a20b59dae44557acd9fa5c5397244d2668845986a75e84f626b312ed15a815124662974daf444acd9b1b23a89849d5ccb8697a11ba4a1c438ef5709ad5d0e22666ad4cf1f099a48891dc668cd46a6eae5ecdd6623a9718616a938ed5c1271dab821d73579a84ad8e731f23e46e2617a8b304246931b8ecdda2bb)))
(br 105
(k 7 11 0x2ec26642c127e146999baf45e9871f1220831ee9b4caf54640d5e2bc86a6d62c526e2bc1dcbd588a7abd2a9930cb58f86d09258a427baf40974a897aac863ec328e7b886d766ea7a2d36b92361630d4841629b90c7422c8da767786ae490bd66e1730d077465865c8b12e461a549f4d8609733b7ac863ea7)
(br 90
(br 104
(k 7 10 0x8f29ccb09781844a5d9611f4ba7e81a25265244b94f5948c748f9964984289bd24be3de76a310a49a7cfa29d2313113939137b8a8a36bb8f88f0d71f23e23287939eecb4b88b04bcecd71b11b45a154eb9)
(br 101
(k 5 7 0x5792e25e4f03172908b9173199384bc9e068b08948af49f93d0933c903199391311952c9d12b3)
(br 89
(k 7 10 0x2364d24e11b20c9e46af24ec3127919134ee6ea50bd618935288987b90c9c939c55f1926e0ce9929c8d95d93a4caf40e7a24e932bc4f54393c0e32b908fa06a4c9c4394e33ced4a2ec9ac9d035c8bb25ec705299e93270ff3f282296931b8993f40d0d2369bd2481a8d9a89)
(k 6 11 0x24c8f88f9da5caf11e8b23f0320620e6e242f72be262365dcdc4ee43198fa7c5782ca32af06b50d2657ae45c94f57c351610a8b23e86c6d3e5e849a9458abd8ea7))))
(br 140
(k 7 10 0x68af448cf54c85ec9da2b307aacd3229f035c9130dab968aec81851c4c2ee3eb917624e4e9b68b04598b330c47d7248cb993a9e4214193acccb81abc166f52f50351861c850357829d8629deb2f0a77acdc306971363a0c13981c7d72658c114347d872131d4e32c5d9829b196236a33063ec319646e3e24d03242256b31f60ae5a297)
(k 7 12 0x1ea9ba3e2f5374dae45cb2c0d25ca2d821164da3eaf5e8b912a26d62af8698ea70bb1629b8e8bb14e26e3ec17a89b136bb5cb442657a65849d367a889a4e9b3d57622d572ce89c9d5e99598cd2ec65abc598cd3dd362bccda7a2c4d8b312a9b57847cd69f2cd7627cbd7ba65722f44c972af5383dd7a608c13dd771313249d662648b5dbd48f957276f749c974d94f4ed2744cf75dae5a28d)))))
(br 99
(br 101
(br 80
(br 102
(k 6 10 0x1272b49c95a9f2922e4e47993a562f493a0513411169e91244d2627a44c4cfe8b9390ff3d0fe899385aa04bd4a69f232621123fcfe461128f102a49fe4efb)
(k 7 10 0x2833f53c49df68924f1916a53ca4a25f62ce3227ea7ce409f3f956fba4a24fb132568994f93849d3eb11e64647498cfc9c8871ac79a4c9df62c49cc4c4846b458794f88b1e69f278ca944c56209fcf673230a59cc66267b8ab16629d4b190a6282818c8a53cc8e4eaf))
(k 7 11 0x3d47da1c2e8f544e6aab2f44643099a6509f939e5f6a526a3ee922053549d3f15695bde3a2ac8ca962627a9ca054908ea067e9766ad47a9130792264ef55593f27f135ab4457813f275299a797d83453b2724e9f1264399b3f2463eabd5648c44a7f1d08949b348a8418fa9d2328f91abc9ea729f93922519479394f42cc655ea55a93f2465a840a74a78babda6b1))
(br 89
(br 87
(k 7 9 0x29e5e29e4e15c7f116a791a844bc4cc9c66a27239e9133348999b239584c9032f257278cad49191328ccd9592b44cf54541fd2b5ab367e2574510b133d42d526cd97866a84a091c49ad424cf224d9b5f0669033d465168dc8e4ec9)
(br 122
(k 6 11 0x24e9ccbc2266b170812962e12e8114245a1c2854b17162408a152a9c29d42c397c643f91e57e4e1a3271a31b1131744e7e1f42948f29cba21d131710e49c45a1e32214cd89d04d10ea52b0e5ec9)
(br 97
(k 5 7 0x8f2840ff1932606525393251950c9c4c89925ccd648c98189ad04c90ad9bcd612a6f53c65432f)
(br 102
(k 7 10 0xab3ec525f6113a493d52606a527e5265e935aa242d51749c9ea944ad6a44d13494284391744a960610d3ed043e93f4bd12b549b2420689939173ec772827dcac449be7e1928906f44ad444d26224df419789ba5e91d8c9c9f72744c64a8249df677102293138b881a0840c4d277da24fea1)
(br 82
(k 7 9 0x314933ca329902f9e50afb1134492649e06b512fab849cfd2fa48a4a2c24c6a5528a9ea931b93b249b92b0b3191128cc5e5e9f853cdc2c67efb988892ae9ca464f539526332f07f1f74944cfe260d649885539bc8b9570f3497d9fe4ea1)
(k 7 10 0x2645888c9bd3264a14344895a92764864cbd16930a4bec919932b2267e504a095791caca493940c665ea114224d031378ba827da851240c4fd129312f95a32a15a84c9565a992850a0cfd561a32f6493f055448ea45cbd6a93064cae7e4ac5a9022d6371997a862687))))))
(br 83
(br 87
(k 7 12 0x1b4c123628ea30dec1296564ac3490215459093c84aa1e9a54a8b91a84257192944651695c8d6224c1c6328b60ad44f69e95b4c42d2b48ce625f1b048eae8b89a8b2b8a9690a18d95f95c540e23eac516378b1afb0457521142a345c8e4ec9)
(br 122
(k 7 12 0x16244c5f14a6544849cca8960cdc11d4aa43294e66ea111260b4c46c1746f24c8195a852e1f48f285120c2a15288da972f22f3707258cad831905525d624d4359b54a4ad27227351498c91724f139acbd82c9)
(br 97
(k 5 10 0x3249529e25cc197a6412ac18caf449d2f3dca311e9d8a94a13e97a0d8249c95cbd2ea1)
(k 7 13 0x2d51285060ad4c945a4c2ae460bf198a90d4d5494487f1932f60a847da3211697c4d921571914944ad50a2ac58912b524ec9498958979bc744e65f1349ca4a6a24ec13de568dd3c7d91925f498e89ccbe262972f2929f23212afba49935f9391912b2309ac4d1da5a4e5267337292c9a7a2c938fe475272931397aad42a5))))
(br 104
(k 6 8 0x47a4d03044cfd56192bb2d50a2ac6496a891565ab0527130fb60b0c898c10be899b820cf28923c8da5d92f5)
(br 98
(k 7 9 0x2ac50bd4a7a94a0852a2d4269abc4992b5088cac5ea48d1957a0c69845abcf5091d3d16a550a3c45d622bd822bcf522f190af8cb04995594f1235794b2b3d4919822728b45d4b1950c4c5894217cb12f4a189860c9c94913a4a7255a854afb)
(br 125
(k 7 11 0x1569f53c4d53f8a8ab448a317355cfc449bc58877464a4a25567f2728c9129f3ec4c4e4d624e6b6091d588899fd56a50c15186b4f8a54789d294c125c35a7c3c93a8f93b0c15d165189ea82c94e4ada267e2732753c893788b939939aca4a251e27281040ce516b12acfecd)
(k 6 9 0x23b41093182a337d3cc31a68cabc64a3217a893062e27c5f1165e8c9465834f9ba0c30c9bc5e9623a57a2c4b8af52c5c35b0e5630e168f1564657a2bcc35294f27ca6c649ab258313)))))))
(br 123
(br 101
(k 7 12 0xcd112bd04bae4898b8b92950d484a591e2e52e3fcfc478fe45e8315458cd0fe911274d51d0ff414888e9fd9a895e8224ff132e5a2b515f8985da74a72bc5c8af2e68a971865c95f529354f4974555e8b8b91517297294bb115899150ee979dabe1a29c61a745ca5da2c9025e66b908f95a3ecd8689122a4ae3a2d63ecd29e23a9799ae57a53c4fd0e4b8975cc744bb362ed3)
(br 105
(k 7 10 0x11f43424660a653e4ae2e0d248d329b5ec748fb0c8693e4ac6091a9f8f915132bb256c51422853ec18e850c5c182649dd764349f9dc7d86a709ba473f29f174d8438de9b23a4c9dc3b917435374f9589dc3450c5d4e2770d14f8aa3abd478bb26c95951565124d89cb0d4f1873b3bc349186f0de8ec5cc34ba54559364c89945cc34baf63eb9)
(k 7 12 0x4dc851722e2bd7aa711f5cb4426d5e27d32226af47e2e15f212271715ebd5389dae43053f1368a3486a2e2658a087244b94fa471f2f54eab1125e9434f51f435215c889a2447d2e4f646b968ad42bd1f8b88f15e8f9de1a14b0d6291722e294b9869dc2869748e2e25e1aaf538870775391e8fae5a2c916a3148f92e2bc9723e9d897b06967786a9c14f1f4bb4592c3)))
(br 87
(br 139
(br 105
(k 6 9 0x204c948c4199291c7cbb12322b2b3bb146490247c66d3d76246b162a6c588b11364754595c55234092aa728a9092327e91a0562204a109b40ac59acb)
(br 100
(k 7 9 0x3144192ea707f5aacc47866c8cc125d3621c20647135385053d66c8d66bb12e5989d3c827a2a9d246a79092307542cfcbb16650453cd64727898899ea2828b2828193c8ca6a83150ee5153d45a9562cb)
(k 7 11 0x4d54716240966cb18a2c596ab12e29d822c5962cc4bd2159ae446b0490942cb378cb2ec65976b314e5d87ac859697408c529c59aec20c2c902a158b2d4b19143097a1bd54f4a89b5889b08d5cacd9a0a72cd321545999a6f5ca36262849d1427ac8450973130a79ea8d5cb349faba55c55cfe264843baadea4644f8eeab053c8516a1939392e4b516b1940ac59723)))
(br 147
(br 101
(k 6 9 0xab149598872c6060a750a9497058a95174790c6413f139a85aac4cd8189f0cd5085758a2ca707f29d1629d66b590c8c9f9475662a1fca7918b14860614e61c4c7921d66c9)
(k 7 12 0x14f4d94e1728d89829d724ca35672316626c4aace0690c648994e26e0621c1c682cd59b2446542648c12f4508954bc84c95387f12e5384a9bd8212aa750c645386f12b898f266d7c0fb213351a97b284694a66cf5192169aa832b2393d07d90a5c7f5ab2566c3))
(br 140
(k 6 8 0x16a61acc5196228a9cb0d2b2b1474ceb212ac3186c516a5dae4b3b3c0c2ce5e25d3951dea264b5166c30971f5664aa9e7721)
(k 7 13 0x13f3049757c539867718657d970315944cf59a88a9dd1322625e7721336beb317a6582a290cae2a4ae62b933864b2c32e66b94b846a554e3249930c30cbb4aa9cee1dc908ce272a32c4ee7b0b95e836a64c329e4331058a554e29d7297aab4c32d2e3d46692a971925c8649dd7640d974f3e81dd6240d76b912eb34c859b2d6a2cc954ac4d8cb5892a89c354f23))))
(br 83
(br 143
(br 105
(k 6 9 0x29eb922ac31022069e61c341229cae62e53e1ab11824d89d9dd1530586988c17ac844d9217a98a13249a6c285328cbd5820d23ba645f2844a539464fb50a5caa9428cb058695)
(br 93
(br 100
(k 5 7 0x121544c344c304ef0d1120db514693a3d51391b4497a42277515c846982773462611291cd5eab3)
(br 140
(k 6 9 0x12f30c52acc30c4291ab9a686f6084ca8e46d113a6087ac8d46204a8a965f1714a1519dae62a276b9a692707daca5d8321)
(k 7 11 0x43bd5131a28dae44c93e5ecc4264894aa94449325c8b927cbd1dccac123a434d15c9ea9d92f1a22257b594d85cb449544d5625453d732f1321a28b966999c93b1346c8c2649d2f497305364d5172f5122632f0a4a24931346814b39306271711260af4cafb22e4f9a210313448d12cd72b5)))
(k 6 9 0x1cd2725c2552193893c84fe0bb210e6999598da552f1912ec918245464b0428f2b8da5e32305172362549960af5f6a304bace4ecb)))
(br 105
(k 5 6 0x8150d3c6492e6085f12ac150b0c4289726ac1509971d)
(k 7 13 0x142fb3242f5f69709f508559432725e32284f564b044ba2614a8f2748ca2e4ecb1434b827d4ac17d844b0556242a56487d96b1d1669a9171316a8ca942e56652a464b91d53d135a87f0974088b52cbdf75742889a24c125c25d02c35e8b525cc923d1d1234696a64c4d962944584c9aec64a53d8dc8c49c9b91a5c3050e304a5c8e26ab10e8988d225a245b25eabb)))
(k 7 11 0x5c966b504ae96b35a859c9df7350a18c91f285f6a5099ae45ca5c5caac9ea9f0391b2c8f8c189865ae42e52e8106d5c9824ba9632206b90d126e3a66a26b35a8b9136489726f1518f996810b98a9673518245a3e22d96a57d903196cd1667d858c6597270cb459194e91f60c4c8984da2d1b4692ef591aec5898a2c5964d5862ec91ac59ad3))))))))
(br 123
(br 105
(br 92
(br 94
(br 102
(k 6 8 0x17e47a841b62e4fcde116571226f47848c9447a2d9e9b12247525504daab22e47d1da08b1a2444da64a1bc1f46f9fc95174888b94c2051e7fa2c7d11f4d9be6697)
(k 7 11 0x8f17f2311e495179fa5ccf15711f334151245c919418fa2ea30bf8ba3f334b92367a144d8739f91e2766593655cfc8f4b8c34959e24e496068f13f3286b46881236aa9736c8407fa2d429790826a7e9b1414d9568f11a9088fb49431568f47e8297368a0c7c504da8f1411850242afd4715))
(br 129
(br 95
(k 6 8 0x162619335916a4c92e24aaa8966d4dc8c8a8918e9862469b8b89da3d6a4745acee428115a2b448c753224617e3a0bf219da056a93)
(k 7 11 0xcb0da5aa6c26cda136cda289b5a82d6b29b2fcfc36917488912b32104a8daab3e8359b53261d163e9708b668850fa15a8145b368a246ab102277255064715368559744cc8c814884da05252664222c21cad1259faacba26458c9b2baae466d196815aa3c2b64216d21244ad0be2051eb50911b48a4388b49642979582d6569322ca0a46a1aee0ecf))
(br 124
(k 7 12 0x29ea71369182d54f3ec5466c365614e5d2427d83921aba4c22f3d6093d9084dc9d2b8aa8466a424ae1a33c4795b5fc8c9f97e478a8a3cbf918668da8fb4cae2b3b16a23cbf0ab95b361a9094f27e5f91eb58a931136325574f2424fe8a970814dafe2ecb)
(br 134
(br 143
(k 6 8 0x2fc668ff90a5cc10ad47936448914cc5192339137214b8add062a8114656d2225c488db3f6687fa766d908ff6093b0ab51d062a77)
(k 7 12 0xff33d165aa6c60a9c29cbf9986697c44afc5fb04cf282669153069f6595a4c92a429989b10eff2fe2e23aaca1c5950f4f22a8f095498b540afc9096acf95a842057e22a870b54d92f3f0a72d5024859249a3c485153054e5aafc24d165ab3e5628c2fd9a1de2b250cf458973b840984b55fc85ff3b1224cd9a2ac10ecd4867e9b3693b45c4d916ff8a86d0db1719240ccd2ecb))
(k 7 12 0x107049a858211e67a4c49a859b1d0973e8c14c939304df1f1823fc36a3ccf2fe762bb1d50892ab4838da60d741bd2e929874d8f841ccb2f8da4eca132d2f3f27665a3c65bfc26c8f9d88d47542cf45c843fd365386f0da815f840a6cff136bf5089b19a334ff9c8c9a28ab26e429712e4c4975d93908aa6b34369471522aa6c8536818f8c909b36bfc37992970851b5360da90a6d7e4ba059717)))))
(br 102
(br 101
(k 7 11 0x1bcff0bb2d5125f92e81034a4c81569562b45aa05423fc7f1179f9fe7758c345595a508949fd6222a929646d44847c9d030311d4894211e267594ba84d22c447d174b87f8aa867213f92c7d172d23f87f2068f5ac5512bd05f91f2b4a56af9)
(br 95
(k 7 11 0x6f3e447d031704dd3b86a464a2471f8b89c96499a4a8b986895ea7c4fe1a8b88ba060640c379870d2d31744ab42d329498934088d1f25548d2468bcf512bd4d8679f24a51d2073d514b2914fad4868951221e6669f09734912bd9291d2670d1024dc0d8647d2b1270310224c7b44af440895b3cf23da7d6a1ec4f9494e44f53b6940a6e2ea1)
(k 7 11 0x11706f3b9270d19f03116b108f1fd1624d234fa84244ee19e47da52a4090d2054269040a853e102a147e2e2567713e454cf40a844ba2b1f868a6a6e811bc2056b231234d99e2850d4f91f6920e67a4729819e4247150db254a6068b816a9394cdc6793f2b276948619dc9facc7e1a89095a670d23f174b88fc351ec9)))
(br 97
(br 95
(k 6 9 0x28503908bd9985557a7b8fd6d4b13347d3e102a112e9ca2abd8b93511b1f23e90cde069b24221a0ef1590a044b93944a2b358f890a3b5b08d9a92140a6e073b)
(k 7 10 0x9883fa662a67a6c3789b67c1c326ba818c98a89ac541e62aab26d3f1f23e67a0e47d074e8819e5071564d93f1f8ab1419321176911559a8de4347d64b053b3b89f5086094548652ab4ec4e87760917435221929518217336a55927790aee3ea7))
(br 127
(br 101
(k 6 10 0x2d4ad1153693a5a89b205765fc5c5683bce445c55625ac3424c3fa842d51e47cfe998a9170ff1544af44c9422d444ac490a628a891b4ab516c7)
(k 7 13 0xbd4ca7c2f63ea32ec30532868bb0bba4b062e5ea6c192979085dc8448af51e2443b84fc5542790bb908bd4862a994d84f9ec6b22e8a9155e96a9b17a47aee3ead22a0b65da445aa6e3e04da74919cc7d1d0b54dc557a2b723639252771530444ad61a184488bd2c45e93aa1348b1284f3252d44b97617b3b2ecd227d369990835d2c4faec9c85aa363e4e5152749f508974e5155ea6e2ebf))
(br 77
(br 142
(br 76
(k 6 10 0x2d43c8bd5ac842fcb590c8c47c5ed7e6a4092b17a5a9471f91c544fa42146bd1e62a2f56a7b1965f89891ecb2fe422f48f91ecb2fe2a5a9b48a87990b3c262955f882a549f62942c1)
(k 7 10 0x45e42b108bac642911039192649d034889f50ad42862e24c855389f5ab041f6424e94233c379168f2428baed2214e772f5826908b4e94240c659175f99f21489075a87727c0929353a54a160ca433d7627d6a1bc589431713eb55f9071eccf22f153058a79))
(br 152
(k 7 10 0x65d7576990d24999645c995dac422ebb588bf32d33150995f8a72849962a141fcb1659396290d23e42a7c4fe73175f847e4b2117e1dd1f4fc5d76910cb0debf9091f31440942bf0bf40b2e2e7ca748b89910e37926a745d2a2649aa4650c5c4f4ba86a9d3ec1)
(k 7 10 0x27d1f0857cad429e7737a3e5549ac7d3ec111711e67a3f215d833d32915e850a2c50a7d6aad0bd33c8399f45489393e53a23f356084ca7c34932bd0a79d9425ebe62ac51215897a113555aa3e45d032f4be0998aaf51ecb)))
(br 72
(br 142
(br 101
(k 5 8 0x12e83a64c5a0d142f52e53a2e142690de99afc842869e5f95a23e994a60eb5)
(k 7 11 0x838994799f2111f5d847c0d8f45081a3d1640d8eb5063ab48fa0ebba28bb60b14524a18398a18f075a89d89f9598c18e9327d4329608851a43062f1f5da9c4997a18e5e9ac7b5086b2525f1333b4286f2971713e48652a7398a72652e16949ad44c8995696a4b16a2d6765b142545214c8815a9ae0623e9f45c27cde8b89f5a8814cc0d76bf))
(k 6 9 0x41c5ec7c81840c0d6a2657a8f0bd08f81aee0ecf17a2068f2b57617660c7d3ec51f227e4214337aec4fa862e27e3ea711740cbd2f91ecb))
(k 6 8 0x14283c541327795a0ec112b8a9765a89d8d65da549f60a9c5a82850222cb549cfd62126b12ec47ad532cb)))))))
(br 95
(br 98
(br 96
(k 7 12 0x4fa071f434254e642a071d21a4344aabc8693ed79c9842548d57858a0ca32ed22235364c44295e508d3139c857d15f31721a254910ee858e8af10a50c4e7212242b1cd2295f2a70919ca6a26dfe26b1f273236b82351f7ccd410d2ca0e068fce54ad11366b88fcd66e07746cd5054e9491ae52ce49bcd43fd0a3fca53bcc61a0ee4a9e4559464da84acc163a99)
(br 138
(k 7 13 0x13aa1102868c35ea4429c4094b395091f21aa745c4d57a86a068bb0c5d846aee2e10246aed4e61d25225912229695a76af928244a5d155e818b93b45cc3819e4528a531c6b98652a744e84ece5354ed4aa2abd02f907727c42af5466388197ac34e88513a7724646c0c41489d0546bd48a6435cc37ca0629576234819b46b986775193b4ac9a87718e7695be5031459aa5698c5d5ec9)
(br 78
(k 7 11 0x22e30e06689e430e0e47c3cc0d4a9911798b2492a3644ca0c6d173255e81be48b88bcc451b5c9ac4e4617a81a347911a829a461b44da2f4a14c455895c951729d02af22628e3ed71061a4f228502c37c81a647352649a97d928774cbe426e3e3e55581b454b39)
(k 7 11 0x4c92368a8c48da248d8ed726291abc1469a925acc0c92903b4aecf226b0322e92b1d5a5251a26a9527c57b1d038e8819a31b18e68c4c819a2a08f31f2823cc5c688d19ba3427e68937236b8cf6188d2473589af41773f3689ba0b3114631cd757d34f65345d96d3752c367291))))
(br 154
(br 90
(br 124
(k 6 8 0xb6a348ac342848ac7ccb528bb4553713226274569b481518909651aaf22626f218187f0fe81a8e3ec3)
(br 68
(k 6 8 0x9b0d13db5c869176190d47dfe31c4daf63a17b1d17b1f6bd4432d038ba3a8fd14409221edae6188fb0cd717a91a085ea6c5eb5e4715)
(br 76
(k 7 13 0x11747c4d9af3f2262149740cbb8ec1c89b3c658cb619594753623523151fe27e2631d0d5288f43431d17479424561a7b32d5e33d156188e8a1899ec819adaf4b1268197a40d4a1429f2964baf503618819ac4750a5097a7b6b85da7c4860ebd4dcdc5e88ec0d4a08f5e98e7b5789f0d6bd4d86b15d5e9ec5757a81a6daf23)
(k 6 9 0x46a7c4d8febd8aa440d6d726d3ec11ae528cf295422958248d232913657915618912965224c8127c50a9463902af30c1eda24fa6eb279))))
(br 96
(br 104
(k 5 7 0x95c3424c6b46c7c1228d8fc4c86848aed1aff1219d87ca363e0698fd5446c8d46d7)
(k 7 12 0x13d28c6b95e8d1fe8ea8435e462546ba7e3e61131434a1528369ac7b6b86d4355e2bc7915ec90a586a84fe065256ba6d23a40e1b374d8349429b142ff142d70ee4aabd1a9915e47c4a676899519bc34ca1a42c8d27ca944aabc255f24fa6eaa21b3b47caf6491544c999133fc349d2b2a4c7542a70bb7f8592a31f40d4a4c5554d81dccb0d1b44ca548692a8d5788691a8e9ec5789189a3aab26d4317))
(br 78
(br 138
(k 6 9 0x13b11f5da76af35c2ae06c311264a767c89130d434b1765591f2854e8bc8c3fc8babc8bcc4a135eae474c335e0619691167449921d1924d122a13e63f41)
(br 144
(k 7 10 0x30e626bd5c9d8c38fa9cac9311a54215f17262c335d1364d546b9fe618c94c453be67640d5624576344f94dcdc3feba539a240c35d32539a33b358f935c28a85562bcff1c43249998a35761f2a7143173453723)
(k 7 11 0x98be4cb4ec4ecf31d11a40e8240c65b0c2cabd931704ba0e9922682187671a33b64c7c55586555237f89d9f28f08d9db5c63a2e7c91791a862608d349366b88b9a4a361a244fa2e4cda2a50794fd1256d2e154917cd042acfe3fcb6b5c68a94b69173469a91468adc4cff13268b5c379a29b51c8e3f39)))
(br 72
(k 7 10 0xad284474bd8ad042b5961973155849b2c2831589aad421ecab0f98691da290345e2b4b17b41579fc5e82f683159e99e0da99344bd081a64bd2dd04908c381cdd469b0991aef93451726f1fa28a093229d417c9c62a1a35b3fd134c4818d15dcde428d)
(br 138
(k 7 10 0x2962e61a82890f211a617c82a8798ed05460c22aa258ea1117919410da8d11d508bd40e82a34d91f618651e43f98ea12340aa8d286ba26e2f2310d428654750d3697a46d055e9922e2950d10d4c9b4639173fab429df281a2e8d579ae15a369fc81a3446a8d86c9)
(k 7 11 0x6893250a8c5e93250bfc50868a8e46d724650abc3451a22e68d561aa51032bc8192ea18e88fb0d133fc7f94abb192af4687f987371fe1ecbb57c8d5a2f44ee3a5e91d2f6462bd1a990af468998ea84688d12bd1ac9428ad17a8186b3191a40d362949b5d8d71314daec479ae98abe46990c24c9ae47d03619175d8992b48d57b24db21))))))
(br 77
(br 168
(br 104
(k 7 9 0x991e4505555c9ae851170ff4288d36c8572bb11e2363e6b8ff40ca386a448286d2428daa91b0db216b94d04da6a363e23ed7256ff0f24dd1a82cee1ac1176ac8d7435127c92522f3d2bb1f08e8bc3572b5)
(br 94
(k 7 9 0x9a9915545502b913247c8f5cabc3fcaf4c95528d728508ba066b5c87123d5e9106521448a3b154c8d71ae9124699a2e9588525e7f1d44ad41fcc32569b9ae9e91ab54489fa044fd22999bc4b86b4895536c5d72cd)
(br 79
(k 7 9 0x8910d42a64a2a424860647c8fc5cf24349311b0348ae42e4e68194e11aff0db234c91f2862ec122a4297610a8d4c9f224c2dc544348d8faed72b516a2689333d42244b57c833b0d12247032667c9bd171f23e52650ad572cd)
(br 64
(k 7 10 0x28445d76b923420abb4c91f40caf23ebb5c9b4504b6266065091f1731714a5cc0d760da9922e26606b957c5422f3d14751c353229c1b6824764703177175ca148ea1a4551f15e6591d8fc5c8ec0c81c357291112266535c861a2491ae60630df20cb7ca94a11968186b1cc6f8fae62ecd)
(k 6 8 0x8bb0448d4646a64618bb5289991ae421aa522e8d6085b6692147c8fb350d5a89122ec120a8a8a386a648699ab52aa8fa624ad1f86ae4daf9)))))
(br 175
(br 92
(br 144
(k 6 8 0x22e8197c972064cc46a9eaa6d1173450a24b3110a40d54da214910f9aa9b51abb23a132953461a4344190b55369171fe9913b86a3ed146b041f3554689fd563a9e89f40e1ab5)
(k 7 10 0x4fd0d23691c0c919771706d8190357c548194d8ba1a47e8a40cf92f50d8aa444cd3e48d1f7ca0640d1f23ef92862e45c8bcf50d47da2c106b81848a061a2448fbe416c659b491a08c199c34de08598c8c448f223489368bd489bc1b91f4c53936922818bb341d47911daa9b606455257c8aea3f254f5a21833324b3f45460a2a52c0e1ab5))
(br 103
(k 4 6 0xf93447c93e435232772168b040fea15e9f2cd)
(br 70
(br 144
(k 6 8 0x499a486a7a912954523e508c186c4c1e469176993195547ca18bbfc5098227491285f206d37aed3331)
(k 7 10 0x3440da9957c542f62e2860611f8bce5a235d31515f29d112186898185e942898b8a2c5df2cd0f940d322850d4c62e68b049ca2a4967e22abd8ba1a06d92a4c9cad28124b238188bb3491a4a8bce4a392591c5498d15f25148fa1b3968a445a491d260626466a257a2261a40c89525a245525515f2b5))
(k 7 10 0x1151256691d246d75acfcd119a928cd24646f92670d23a1af25264d115d6bad6470315d30515334409f29d4e542132af32c8aa72a198c5c689ae508b528692304d122ea19c8792ec869ae50b04b54c8bd08150a75f321))))
(br 104
(k 6 8 0x5546bc8c6b8d79188da2a4455447aab398ba741f31baa91b828bb25ca0a368bc0ed256d0335e46b509f40e3646e0a55481b5e46c1)
(br 94
(k 7 10 0xa0a469904fe3a894b824d238ea26076924648cf94893d505254cc99b0c5a64a1af239ead5120918fa2f4105d488db255cb3446c5cc5d9a45d3a27444942cd0de8b93f929332be1a91a0845e9a91089284913787f8bb3457891224a18ba764739)
(k 7 13 0x37a44c12e45a97260d545c891304de8b8c1224b95ac8c51a8a51446ae59a6091511a66cfc5562f455a8992e44359a11345d9649cc68a9116a60d544c92247d830524a9c8a4c7cd78ac8cdaf910a207395152221491a641cc8586a073360821b1f44ae4214b6a124a9989996c4fd274da094d91a459a40c932844ca144293d1228d819c4498819d5729e96d6a9f)))))
(br 70
(br 168
(br 102
(k 5 8 0xa511eaf0fea122e9f0a5285124dd7228593030b54486f5caf45789f0bd91aac47abe2e4dd6af9)
(br 90
(k 5 7 0xf9132ff17a4edf2af17ac31a25eb5c2ee3e5791f4ad964351f9b88baecff4ee42b9)
(br 96
(k 6 8 0xa52bcab1fe6b9729f0da2acee35cff4fa64294ab2ed724c55e23ebb435ff1710d7c8a57f86b242931458fa7d721463dc7c4f90351c6daed1)
(br 72
(k 6 9 0x56a049f06b7faf46bb4459e367ca06958f92f4e290abc8189909935ae64248d3b22f3147df24ec908779bae4ff8686b3fda2bb)
(k 7 11 0x32490b445293e5ebfc359428ab0c4c9a230e2ad71211926d52868a1429c92a2e53d34c98a9b429cd142832e2f313fc53cecdb215caec81836d361a2e57a17a36a6429c7fa46bb36ae44ae0647cd77cb262a12e36ae429cc3529733b117649f34508142848d76b936cc642af)))))
(br 144
(br 127
(k 5 10 0xa539abc9713a5aa0c2d47693064a95a25e9826b15e7b16a1dd5ecb0b91a5a22bc68a4d2abb)
(k 7 11 0x45c59176f93243e4c9538c96896b3b0e616b5729eaa1ce3e46cab12539aee6234465926b51a25a94ebb9dae450a3e8683e62f5547e8a14d8da46a723f254cc559965d92a1ecadaeccb40c5e62af131378912e5024e4b952931262818cb68a7592c31551830d10252993314192614ab50f998abcf62622bc911cd432324c7ca955621473658b93e51f07c9dc7c9bd4e32457996f98bcc57713))
(br 138
(k 6 12 0x15ef940cbd1f28197a6b2850d1417c886bfe731f08f9ae6d20606112cd2e57a2d61a2ecaf276a523ed77cc945585a98cb927aa53351335df20a192cecd7818ff8bc8c6485dbfc5db262f31)
(br 156
(k 7 11 0x3448babc999a28bb048d9f28bb349189114a7fb047ca0686abc5eb363622e7c9a2c11f22ae2ecd8fd341a2b98d855c7d1b668ff5dcdc2a6164c317affb3b449299a106592855ef915e61c0e363e4295866bc0e3e2ecab32c2ac832c8ab50abc284a6cd1314094ac30d65d8912626d65bfe2e9d)
(k 7 11 0xf91fec30f6d727aa0ae48686bc8e7a2e50d35e4b69044cd7b4c8e7a0c9aec5e62c1099abb179885ac8cb4a6698c5e7a22f6922e4de06b992b34558cd659763e46bc0e4a081324a59d93157be435c0e3632c35c944285d94af917681176c9578911228165cc62e325033463f45)))))
(br 102
(k 6 10 0xf916aaf18e408814489bc7c8bcc5f245d92ad18e32606194792261a0454b73b61c7d177ca9447d176490d2f522ab22e45d020de22aad8e45c55c8c4cd1f65a257aa1)
(br 107
(k 6 9 0x10a2066b36a644891b1ed32af1a2132c7346ee3e4d160a9463a84688579ed8eb50992455e08ea7b233da656abd)
(k 7 12 0xcb40d5ac70712256abd21a7c90d31d038e90d21a991f2a71f2b521ad19da941224cd6cf623c45d1e50c746493256cc58e142285331d1326d0f24c992ad8184c93498ab5f2294c1133a5cc47ca063bcee1a23a990ab47a457aaf03bc7e2a29426a64819418fa25461f281ab50d2f5222f4295378fbe56ac3)))))))
(br 100
(br 101
(br 90
(k 7 13 0x44d170a58bcf44b94b0d4543446bc0cf95463e1f32f8a8d715a25cfb51909fc0974089768c5e7a5a61a908959b48b8a8a51ff2114a5c8b935d1715a8897c5d0d15e9d89ea9e264fdff21afa34a5abe29c2364247a94a5a1e261033d08b8a9f28d5788d2bc22e2a7f0e247d1544a5d864344b91646c0daf3511e4b93d48425e2f3f121a18b9479af154581fc9783cd60641c9726a9ea95a327)
(br 78
(k 6 10 0x1875f15f412be29e26d10af0b12da3c57cd4c61febb2bd1a1b4a562c5c49dfe4bc1fd8657cd54181c5425ca7af8af23c8314f5f318c31068b186d13f8af30ca734414e7757d7d1b21)
(k 7 10 0xda63132428da22d5a7f045cf50730822e7a6129ebe8d07d4c94a53825e2eaf29c5393d57d7d1abb14e3e50d5288d15a4847f1e61a0fe79469dc3f83096c7f4851a4352118a7956a2c97a567c862d152f8192f28b3549e2e3e60a5153124eb9a09b55f15)))
(br 107
(br 102
(k 5 8 0x236499293d91545c0c4683eced263d92745be4ab08b8a85ac8cfec7)
(br 90
(k 6 8 0x27aaf13522a8b57c343ea7a4f43d917430ab3087d9ecd55ec714627a46a8d0ad12da68a422362a8684eabc4e8894bb0c83112a322e6b03)
(k 7 12 0x15e8b1460991f4b936d755e6316222c264db5d579fc3687740d862347f25ec520cab45881a34868f936a9cae903a78a58691b29f2f29e2e67a53e5ef940d1a8b57885053d26a7529b58f151035791f40cb118e45606af3f90309e3ba06af468d10ee81c558a9d14e1dd864d61a0faaf142c307f15e639da9df211f61a8c29e909ecfaaf818499465395f352468a8af8d9fd8ec1)))
(br 99
(k 6 10 0x2266188b52d5ea708aa9d5e6182bd5b1589811566a851620c8b57ab445982116af8aa9e86710af3351e3360e688ff2848d891a0eb530696117438aabd4e7f)
(br 97
(k 7 11 0x9d3342748a9f2b53363e7f10640846c54cd3b92145abc5d8ff4552e25d035aae447d4612e1fc97a2c7d3ad104c9dd46116a122e81a355e15f1320668c7c23ef941a0f154eb143b87d25426eb9c7cee8d5d8ad2355e1dc4488d3baec52e1a3e51736abe2a28457943171421f53557856a2b1f3f88fc558af93453a1fc3e93a26a6350be452e6a9392750a5582a7)
(k 7 12 0x2be0f21334b52068695e550ee478909dc36a3d5e25c7ca3d6a8d18214a469b4c111a9d7c88d90847df286a347ca7421a6d52b0411f5c9b51b213b89921a8d1f29d304368fa50d3a274839b51b2157a9c11b454850e29dfe2341aca746ad572d10a647cee689071dc4e916af13a57a3c14a7729e86a2eaf36a9e2ac5)))))
(br 130
(br 98
(k 7 10 0x15ec70d791af4959761ed866bc342bdf22bc4fd7a1dc9b7cb5e469d08fa56a32746b97652586915e8619aea323e61972bb13b8f86da7a56af7c85ea929108b286567cabcff1222f47ca729d50b5d8f150146774cb5e1a14ed77c91d256af639a2c1)
(br 77
(br 101
(k 6 9 0x11d4549ccac12eb96696b0d12ed122a2b4a2a66b96691f1455465f155abe43699e1b4ad7c8a12e4992c51633c5c9a2971624c9b457e767f9433464e795d8a11024adfe8b4e88a86f83a2c5cbe56b21)
(br 107
(k 7 12 0x22d3a4c942c31860994ecda2ed753ec10b16696a1269f08ed75327760c342758628cc30c64fa9d82f906d24c8523ea360927112855ab448a8f948827f1548be53a2361335d346473d4744fca791a3739608378fa494b3390de4fe8289122f966891cfc4f5231513faea6447ea25a491d448fa4715a492706db48ffa8c7449eb3159fa256a244285594e8d1609a4ac98248be424e6f609275aa6642bd)
(br 103
(k 6 10 0x24ef99283bc84f961a441e61a7cb34435155150a1f25e9bc4acb68b6698217a45cac53d2b8abe5224ad3750d2517ac390ae42f4564da4290d3ca86bb90848572931ff0d2f582d1)
(br 97
(k 7 10 0x3f92f1f0a12f8771a2bd3f8bd34466be63e1825ac7c5aaf4a14f974335221830d34448be42e56a668909f2915da7e3e27d0d24e8a92ef95088acf4b949ca4972525132f23e335154e69f6b26e4dc90c1ebe49d15a79514cc48a7e3f595e9bc27e3e2d4c1868c1688974549cb057aff)
(k 7 13 0x990f25a836af441d5e8b4cc84ac9326696b0d098c84914c96af924a21421686974596a50e1a2d53b16b070a0a44de5ac7df2b922a5a8989823b89f428c15ecdc2657a2e53f1f2465ea3e25d23578de214bd4fd0e421831f50e1a4ec90c8c378852f53f431822d6a22be4bced4390c7df2a728a50e42485458f82f643430da2f5822d5f31f9381446d2b697306433724260c7dfed1)))))
(br 147
(br 101
(k 6 9 0x10715e28b075a91c45542568992b56a4e96c5795a2bd321028d5ca5c5a5394e8a10feab2724497297668a0aa295a256a1a4992e642bd04bae56ad1)
(br 107
(k 7 11 0x304b530c41d1d5ca2c4eaac334c12b2b58e94f9c85aa2cab9f85cd0c32cecab90af41429d61828cfa46c5457c8455b357228cc329d8216c4f9acc315e27ca72be767b13d8aa428b07148aad7af92422f45ea9c23676a3608bd28d6ad1)
(br 97
(k 6 9 0x609dc3b8a12be0ead132609424fa9c17743909728385cc842263a9c89590b054ebd091304ee1fc9f19a77568ad2860e1129723e50974b59766f53be48f8cf25e4247c29c6b90af582d1)
(k 7 10 0x83a34234cd2d60e5745ab363ef91259096aad18213aaf132bd13241d728d9088d47c46ae446abdf2a71435aa4212346c84bd538b548456a4490af60e20e7cad424d5983c845eb063ed11f23e449cad72172b56882b642d12e57a2bcbb2d4304b5958f95d8af3e52124247af516b916a5eb460ecf))))
(br 70
(br 107
(k 6 9 0x30447ea2b5115116cd5c982f91f22d507928a4c5424df22d513518f94926466a263624cab91af447c2dc8d1b28d8229c9728d6ad1)
(k 7 12 0x3fc9084f95a6b0f94855e778f8576872183ae44996a9091fa288f7fb448f8b52bf219d8a1a0450e4323578852f4908d1a8c7dfea71a223c83116287215dc1c20c43a428b95abd72cf0c129e1a29d7a6888da422f62aa70c1869515257a2a2c168c7dfec307c9a251642b55c86f0ef0d0775acdef921a47d517ca055e25e95c5455be59a1765ac344be2abd345fecb))
(br 63
(br 161
(k 6 11 0xcd2bc8a88fbe59a68847df25ea749093b8697ac153b0c345062f4b517aaf30cb63440d1acc85158f92529cb591af4f645b5c5e90d579213e47cc556a22abd3e59acb)
(k 7 10 0x57883a859ac709f8fb0c61b444cc609f31b41d5e7f847e2a9924447d3243512c161a9c48c8da64cd578868daa723ed1608990c137a24af08d8f68960a9c6099aa15e8a109a508a15ea6414e8b5ea256ad7132569421154598ea111590a1a485157ca655e107638895ea859a22a8b31cd118e35d7a86a648f9a2890cd8fbe56acb))
(k 6 8 0x20c8b95abc9099a6889d23e90b054ec30a734582578d15a86696b250f645c5445c857ad719a3363e1ae66af62a35c264ad45abe42cb))))))
(br 90
(br 77
(br 107
(k 7 11 0x434474136473d27a46cd50d6099a9f12152a8e948c19a91525c890f69fa08893045563a46a7a1e59a9f91c0c1fd4248c1fc6b91c55224fc2163a9e93f8ac8d821354f51d60cdc47521938279ac9f9feba1ac7f81c8d322071b2a291cd437a3f0d18248ea25244bcfd03b4c744fc9622d03379034fe471544af42252e9393d11f44c350a21a895e9474a44b9134148e06d1)
(br 101
(k 6 10 0x3c9325c9b43c9274c9731517b072b249a6af9066be62651447cfca2be62e44cb933466be61a26b0327e47af4379068b8ad1c459f22f5033e4fec30a17c88b08ba3c9637af5121b57247c37ae5a297)
(k 7 11 0x45a641fe631bd7aa721a7c89f49824c379275143d044c86d469212a30d3ca7e3e294a1a6e2826d8fa1c36a3c3c9072966e1e6469f81ae4ac9722b3370ff9bae50e21c6f0879fcdd120deb923eff4b91347c89c35f250d132a31f91b4410d2dae53e13eb98188a9f24ba2c7c9033366e9f5097ac3)))
(br 147
(br 101
(k 7 10 0xff2e715132449729aa5c23cb64ba042be0e4759e21c7f23d565a4449726d1125ca052f031220e2914c84796c244feab19a27e4b3fa5d12bd08f41d3a538b94bb449f8a4cd45d286ff8a83c8875c913695288f27a8ea94478cd4497297408479271d07f48c54489076ba649a86b9c49a8ab9f9fe3a13cff1226ba3c9fa6a7f9fe2a895e89719f1341da34b)
(br 107
(k 7 12 0x142608a1949324ed2390a7c2d8d6089b4c6d2e1423e8ca44c6ca0889196466b519231950722413f3d509131b3d89f88e9c59e0bb6b83d0517031074f94e618915588b20e41cf68f4c88b0634bb0c9fad222d3f8aaad12bd2065e89733c33e77370c681c8d46d1)
(k 7 12 0x47c7c8a4c8e068f10711ef9498f98f8204be4393f07107a0a468f81ae427e26204b921c949729f8389ba470347c5e88148c935cc1d1ed122e4f9f21728d6897aa70cd2bc99296817c94b26449a853e4dc2d8d72120f0320e16c6ba5a6ef90937ca06bb2061f27d1f2909560e8b5c85ea8c514fa35a4c27d762b416e6a7d49c1c2ec52a4e0e8f68b3c13ea11024fc7cd628415a9f8f9ad72c3)))
(br 154
(br 107
(k 7 11 0x13ec124715206346961821ed429f0f655b1cd191ca44b913678516071f44d1d83845a14bd09ec86b70311d3da866e19e9ec751324a1c63b07a586b071639ecab91a641a2a32ae3e47c5ec8d0a17a68c7d234b865b1c1c63abda591d1471f48e062f4639167f2348198e25c8b2ad7b4117a63c8e2a89)
(br 101
(k 7 11 0x11533c7f1c56310344a1c2ee8a20e449f437956918ac4c2ed12678c78abfc838a392e998a903678cf2268d7cabc3e4cf8188b3e445a64a10ab3fa262a5552ec309121e3a619fe29c225fe8723c7f8991d22a632a27120e21d130fec32be2b494a67a1ff171f31302ca4532449f3154685e9f31508f4c8995ec743f9f268c4d9f4b)
(k 7 11 0x57850c4caf4081fd43130a1a5abd3ecf0899fe8b508142cf41d2d5ec71078187c94313a5b0c0d713498ff1060fa855195d07f16cfa35d2d27136781ad0e28acf41cfb135db445092357915157133fd122bdf218e68912712f576a7)))
(br 70
(br 107
(k 5 7 0xaf236afcf48913248d0d123a4c5512bd0a0ae64a1ee4694c0c8d91b2a2b4d061a92a52d1)
(br 101
(k 6 10 0x1ff1747c344f9a28bd346a3250b9b4aa30d11f7c97a3e53d1f281a2687152520de408d1529ff3d8b853ccd439863e55f17928ff15e52c0c66af453c52d0e5e95be62a3fe1b4b)
(k 7 11 0x3fcaf40b3c8393e40b0c13f1f3593b24227c81a8c7d03479036187ca1a4ad1341e429311621b2b41abc9592150e0f0367ae4439fe23e6b13b2827fc7ea28f5c88912681890a0d079dae4ff28250e7a24e8b1367b446888b1f283b4486a426d5c97aa7)))
(br 63
(br 168
(k 7 11 0x30c57b1cd115e50b5c3fe1a639a2cb05e9fea763986474d112e8a8a725e3abd13b8e88525e368fc35ae25f151031d12f12e55cfe3a8faf4d165a246395e618bd4348690d8ed2d96474284cb8eb1c246898eaf4a58cb3891b47d130d6ba6447e2a6894e25f1548596f9)
(k 7 11 0x1153fc43902cd08f3dc0c455163dabc24e26d10949ed5ea70d652cf644da2cf30c19a9ea7cb661923243032f4a72065ea8492b448aa24f64851545b5c20679264f92067ca262a334ff44c434f997c5696cb))
(k 6 8 0x2bd3ecf1168192357b1c44d9e5db442bcff458f648ca55da9c27cb631cbd61891c5468c94f645516d721a21b2f8a9172b30d05ed665f1527a86ca696cb))))))
(br 145
(br 107
(br 85
(k 6 9 0x1321471522a9d7cb14cd1215c89b48891284489433924248be499a253a2924f5f24fd728d0919f9f29b66af48a89d08550c558ac7)
(br 70
(k 7 9 0x3444da06137157c8f966abc13e57c0d9ab9122244b912548a6e2a13691224688914dce53a27c5cabc4fe72449f29b66af4136af8189b5e9074f49a9f29b4f8f92f451937354c87ca6c13daeae4b648a7c8f93b40d9e4fa8da2c1)
(k 7 11 0x26c669a2b10b640cd6b904489335cd4994f84f937338189eccca714e9b7c8519f49d68b04358631fe76264a7344f6244b10c6a718290b4536bd0cd4f866a7d8e17acd304c7498c5518c73148198ea38d8af14ec113ac519a53af4f631457b347c93d2653ec11033793d0fe996089ccfcb6a674966af536a1)))
(br 99
(k 6 9 0xcd44c89a9c578bd182af89b148385b115899fe66a2e8615e8b2ac5593a44e2aad9a814f2b2b62b133fc2932b8ac758aa1)
(br 103
(k 7 11 0x176bd46a642357721334818456562d2cdaeaf5214d8c1116cd09fa6d9abd12583c0c4ad07579434f460d75332146ae44d89b8a881c5489a654660b141231326d7a08ea2c9b95c5423517215789b6088b20f03136bd66a848984ac4d7644c22691226b946aee422269f28c970a389a0c9093b89a6d82d1)
(br 70
(k 7 11 0x57a449923e89c543b891132c14d860a6d5e47b140afa0c4ca0c7e2a47c8f8191f8b89f10750d36af0a1abc8faea642be271790ae44d84fb05215c823c48a6e731f7f9212544d8d6c189b449794648917226f93453a2f48fa4e2ae26f98a83fe76691226894d5ca147f8fabd226a1a5e4aabe42a7)
(k 6 13 0x41c45d215799b4322e90ae45c9fed10a52e4ff2f527358af22e9115f21a1a9c4585ea6266a3caf3fd1f8b890a2c1be3f175c890a3e81182bd5395b50d1f68a6c538b93058aab)))))
(br 85
(br 160
(k 7 12 0xbb03ebe58ac726c3e596af0f96297a63b5c4bae432cd74693618ed71f24dae47c98ecba2a441f2bb8f97a47cc72f5ae2bc47e726d31c48af5961969923ef962a7447caf2758a0b92463e5ea9c8f836c7d72c55d85cc3462be44e89b48af5ae09b35c7f44922bd1358192f315357cabd9635c44d967f1424cb158f1517a639f2081a6d626d31cbd136f96585ed1c7ca4c5e86f36a6d72cd)
(k 7 14 0x2344fa3e86a06b918248a1a236425ea9c5c85ca7d82c51826686099a6f19a9f5092106f25c7f3699af91765350d6099a7718225cc190891335f2244c19aa7e3e304cd13e3f98a6b18266a6e06274cd0893fb057ac3050c85868995133417a50c4e6aa73f91d0a160c4d8ac713a509722758a224914857a6385ea345ea6d9ad7))
(br 99
(k 5 8 0xcd041b3466b0e1a19aad89d0c0853e6268b90844cd6a730d8335095ce62628e3ac5)
(k 7 12 0xb90f625c90be536bd1721ec9fa6d7acd13529d2a23a7b5e83dc743dcf53e23690a3abd4db0404293e5ea6eae26e4251a658212a48c9c2a25b22d363fc34495223f91b4351d45af59acf0c5868939dcad19e9b9082a93662be441d4e4bc853a24286a344f8bd8ec9c2d92225d03908475ae8998c7751cd44b8ee4d6064fa6d8240d9ac3)))))))))
(br 129
(br 95
(br 102
(br 105
(k 7 11 0x21aad284b5024d593c97244d04ef1f24648c2863a91a056a09b23c35c75032b61c1c10f07ac8bd24c9f918a11f28161820487449f3591264fc8d6b370c1224de1727ccf5374089f0d6508b98fa6e4717)
(br 133
(k 7 10 0x324cf2f146c314f9789d284618f95a996aa870890af59b264a5ab1c4f460cccb499267c969ed70529ad56186a79ad461f244cf5664cc2cd126f09d449f281112948a7cf5f2a5aa8516ab290b3a2c95931705ac6c7c90252c5e7a27eb530d330c1acd76520c35196a50d64c90a1ac992b325212b593c8a2aa35915186da51264a964b37)
(br 77
(br 139
(k 7 11 0x3049eaa27913d48be459848da4f2455075c9122ab2f4ddf28106b1fcf294912514358ff3d7ca94a497253e7a224f92e6a214248903494954114227523290afad8449f2d7a7969afcf6db230fe28a90a0572167254851a1079294553e2a811463f912b3a88518feb313f92a06dac9)
(k 7 12 0x2cd1f30caa860c36da4bc94db43e4b9326a3418fa1c449f25c9921932530cce036d65125cc94449f2c324a59b26a33722a94a46176204fe359e435902892e4285021fd66c99283ca943c95f235a8448d6792aa27a744dd12672665553ac961c1c284f211ab364937089918891668d8fa6f411513c93a6095f333789113f919238da256ad7))
(br 70
(k 7 11 0x29e57aec2ec57a4d7264c9417b174493d27a4de8b072bdf2112811b45164ab3649848b8f249541448cb25e91aec8f8d791d05f20b38d86b2cd7745649bc1fd6b448af28ca10feb364b0c8ba4a8a850c9465977172465dc55121962bd7655c5cb592152b0c44ad6922ec6ba4c9095eb55c83f9960deaf5d957170b38aad5f224c529421fd666b16657aed935f)
(k 6 9 0x3793792a2ea10ad408ab1ac2ce6f0d16665a05427915a30c91a3f414e8ab23ead48be4408f9528a5196a1274de45c86cdd8689097c5cc38a921166274d65da064ac9)))))
(br 90
(br 107
(br 77
(k 7 10 0x107272a09459bacc8eb044b91f8a9375991b9f93d475835915e488439ad8227542454a144cd49b91d0d1304d63ccf632264799287f50a942f51d5894a56c4c8895e9fc96518a50d691059489136d469174dc3fcfc44a6a8cd3c4b8fe57d7e7b23)
(br 133
(k 6 12 0x14a7f26e970bd2d2814b8911e49d2bc55468903254e95f7722e9b8f257da54a6784dc9ea50a5db54a6d60a0c284fe8fa6eb3)
(k 7 11 0x4e53a7f25c5c87f5085733c2253a579fe762761fd3222b3b44a749ba46234639db04d73507f8ba6e2476d2f448cab3d0f260c74b6a3a48e7a750d14e8a51a236c74f32535860b3c4b946579fc474f21fd3a14a8321c976096c3c92341c38c54408ba7f4e82da7c59a5c4493746a8d826b9d8418d64e63f6d28220c6794a6ba7cf4acaf63719)))
(br 142
(br 139
(k 6 9 0xa169a32870d34650e2655e1e4994d9bc59a669f93d4ce3269a041ad252840fea1b4d56160a11ae96abcf417ca1b4cce32a5232182b32eaa19e919518bb1ad7335)
(k 7 10 0x5653534c9acbc9a93f858cf306331f21648d5f0c14486098d7335978b94650b26c6091caf8fa5c454c144b1c3c912274af1224395e7f4c9722be930f3352da4866b552822e6ba90c8d360f260cec2be774b0933c8813453a57a3f458c86b23cb92bc9b09348e82137532e66b1f0f28f89b1023ca4c875095f52d1f2b1325c97a21cb940cfda707))
(br 97
(k 7 11 0x10259c2c8acd44d9159a8b3d5616971728589d5566a4d44ea0632137391374146446d1a2253b454bc7c2253626af9438f9518bd2cca526a8ca36f93f9454d4478814d53a5ebe5a64d51926a564a5516322f6169d2b252c6d2f3722a4647cc2cd3a2834cd62f943152ce6a5f435a9f3d2528c84dce5f29d52c5c206324662a1ad3508d11e35ab44ba74af40c643c93a9b06b479360d68f40b4e8b07)
(br 92
(k 7 11 0x42cd30369029785cbc26cae4855d3c835a5e364f485a6b0d6088110236a1da7371364f5158cc1c8c93f3061a4e434e6f2526f3d17626cd335cd414a819ea6b0b8b892a7b0b0f26095f3515a9ec644350221b3536b4d0f4f10b4667a45c9a84740c644ad0e4fccf40c2d5a24c83a6c5721c3691735a3e97117afa6a85cfc14a6d4386b4bc6caf46821d364c9b424c8f56a05a745)
(k 7 11 0x5551924285a333707ca570b9793d1f29d4366e9701f240986da9d8c82db354ec662b07097858934d48ac660e216b32c412ca52051e8f89d599c42cc913794a2750263849a3465c644086f49b4c9b8396432c93126b34cab68aaf)))))
(br 96
(br 104
(k 7 10 0x1214653d1554392e9bc3442cb23589b42c4dd3621c9746cee1ab913a469394648ca4d4609b2cce436a6e9dc654a13246a8c8598aa511a5194a9b8691b2464986b52a6c126919bc2c11aa32a9720b68326c999ad4b199eb5c6b84dd366e26ec591885d74859374d8f9170d79b89b20c878bc2e7a27642f529235c48b141235162c8cf22db3348452927572ba2653ac5aa89da575108735e9e24699a8cce331d)
(br 139
(k 7 9 0x15d36cd485cf4106c58d84f53548a0e161a42358a4ea9415e4637a4536d714d8c8326ba6d2766a0b35da6c508836b9670b9ebd49ea6642c94b14d306d2566719378bb42cc513d546671952834aec8917644a645dae450c666b1d)
(br 76
(br 142
(k 6 9 0x126a142c5292228daec511f4fa9ed309b34caeb14f23149b18e4db4d4323095225761b4d64853310a36d5d3655d331af5d6284fa9f5731da75506bab951a78544da4ac7e6719)
(k 7 9 0xa19bcf4a8a164de6b0d1218a9554e8b9ae8aecdc8cc1e7a14a64cbc5c8bb2949348cde1b3b035c8c8fd751a3153a4851b42c998554d4f9a7c667a26c46c9b91d3c8d81ad235191a433b86b5c699351371ac934d93b69c84da18b554653af5))
(k 6 8 0x26caaa328731c4d63e908c78e9378cbd42bc83858d611aa14db5c839075291942d7247d197a91942c5189ac644dd468d4f9adae61))))
(br 105
(br 97
(k 6 8 0xb923aa1234ad13225d726d03ca6c369593ccae0e297358bc5410ef912150a5e6e4549bbe5358b890a6c486b2a2cae0e9d09b4ba2e28535142f9142979b84dc7d3724226c6ba2cae0e91)
(br 139
(k 6 9 0x27437902c50590ee999a93f40c7c06d4c8d73521626d7626cd60d6419366d8fa068ab9035a1d3218a8fd152241e422044c86d5ccd62b1d)
(k 7 10 0xf511f7a9078ea448392318ea15788398e21d0731ca69d7a8919b43e66e83c85721265c95e475454bc7c5692a5e945369211429348deb3711f1746fa2c1d23250206ee978f849cad1f8388523e4ee426d0f9243239ba0e0db458fa45721222bd2f1f0da90848c7d9615e4dc8647078e9072362b48d1b63e9117a47d3b390937c86b0dabb26e460965793723839358fc85ea99)))
(br 87
(br 139
(k 7 11 0x4db5c5994b4510b26dae2345185361a0ec50bb9ad068a9114f475324f5f2136a0b5d922161226f4db5e721e48d11b554644cecea7a3ec91029a9934120e4d68291a2a745691a52d3a0daf51971d3289ea6af54757a2347f1af0b13d143357ac8d23210917c93251592193451563254f5dd7d1a56d4f058db436a45af231454eb253628465a644db24559fc4c859648a79b572bb9a9391372314ba2b258b15)
(br 131
(k 6 9 0xf24c8c764c944cc7499a83191514d6824ed338c9252a29ad0523450cb99849ab264b164a2e463b24a2cd6822b33306d92a673b8cc5452e5e9192f12f4cc8c7a93292d2e6a4ce3321)
(br 107
(k 6 7 0x26c3244da64af1b0b31be8213b55266162341b51a6f1f236a65371f14a1270b26d2226c919b41bd06a521649536f94e8a310637c6c368792446d37a6e2b4f)
(k 7 12 0xc524a62aec369669a82764a61d561687081658649371521665aaa64c864a32c2cd1abb2570b4c84ec2d8697122908c9a28535eb392825994b458c8c3628650813e4b31325c9b6a34102646195a968a909338ac650e0c6bb13628ac94690b242bb514c32528a4991d0e3455d99699102143216493ac34bc7c6584eb2e6a22b25628a2c9616c7))))
(br 99
(br 107
(k 6 12 0x465250f228d3b1713518a9d8b85ec866e1233507952c6445522c50a564912688e23f8f962a76966b1375994f8c89922a8362c6c54529488914e9670b)
(k 7 10 0x1351358ac5c544fe0f29d628a8c94d183862c5442cc5546aa546329d8ba944e94f45c50c1ea2859514550748d8a9109bc2d1d15a62c5c9bc6d222b4bd0f9508ad3ccd48b97b19908f94dd0726e7ca0e611377ca0e6f12250a3221d37465417cc5c3e5398593962b453af5))
(br 122
(k 7 11 0x8fa7a99236919415348d8fb44928a8cd62e1269ad063e8d862cdc246a69e5413691b1f9ca448e91a45c8d3448da64da41d1723a6522e4d421d5b194c9a3573c93546c5293f5148c8490891ce483a2ef94889713f3741c4b91f172168ca1d3241c4ba0f3709b8fa2f4118a4dc8da29d)
(br 92
(k 6 10 0x9b0a5a2a353d135a0c348691a0da9b2368a9110d476ae2323453b468d14dd5cda46d2220f2511983a3b1713646b44f3211073c8da21a8ca1441d3646a326d4c83269e8d0d63c88f36a6e2f15)
(k 7 11 0x41c5565e9b8612451583c944555a4de1a24d0725c874ea6441d3242d3a8a935a091741d518c92512a992331752841d1748cf262a642662f21054632898b89723f571131768a75361329724268c1c47d07113172666a1330726b174dd05231d)))))))))
(br 107
(br 90
(br 140
(br 158
(br 103
(k 5 8 0x48c9d84bcee8e49eea8b28e27ca3a7c6c26516518a129e834f9274bb043c87959a42af)
(br 87
(k 6 10 0x14711a454a390307294b33f93a79246a39475993aa324648cae242296167b2469b2c90b14b213284b906a548cc6b1)
(k 7 12 0x52a2c991364bb444592e4db04d614a8b06b68a6cf222c688c145a6e9e6f0a5618d12752e51844af4d14d86f0f2a12d2d1142165a2284b8ab29d3cd7d667f14a26c6b9189b838c7344f2112a541c3fc551626c5ec1c224fe4dc553a8f14a9191541d162c53a26eb3454a548e361164d95c45937330a556666295352f69e4d4bdb59ad829f)))
(k 7 12 0xc151cd54524a3066a304c9276a520e60cd69e49460cd59e0c19a89d3067715ac8af48c8d95ecf23657c5433e6ac108db3da26493560a349198232481565358aa75460af67ce4c122a9d58db433e6a204a10c13584167a66b21f5592b31558af493a6628e6a0c23c95ea516307079458b157b3e8a49c296960daa5a7ccc1295553ec1102afa5ceed31d))
(br 77
(br 100
(k 6 8 0x47d152d30d13a1123cd661aa324a86ac4378fe57891b453a4dd3b86c8425249e825b378939e4fe24675286a39bd5e2bc6f2951522516cd)
(br 145
(k 7 9 0x37b444493227d822735f23da26b08f68a8c5082751ed12c89f24e9ed7cf21ac7f4cc8427ebd3f8552749f93a3cb451e51c31932bd5784c87960cf53eb10579b56249c6d28491948b15a55909f5891d358ff273c8550da7946d12cd)
(k 7 11 0x793342f56249e7a17a8966d1c449473522a27f1546d1f1bd1223e894b91f4fc4751f44b442d85daf927379e567590d11e499599820c190d7c9ec2e8e0ff1b112974fc9e93247c669bd12225a21fc9f2be13e166f3cacc85b06b24948b83fcee4e1bd49346173d43413e795893d43512cd5289fa64892444cc844a5179e94690b066b37)))
(br 133
(k 6 10 0x2ccaf25c3453d908224d1599fc52a3c32abe2e1e48718267a2c495354e4ca14acd458cf19506afa7d2c478c111e7911260a1d8633433512689bc33512689fd6737)
(br 147
(k 7 11 0x1ae0e64a2c48c6b9e99a27e8119e9ec8e3a035b053e1a2b33fcdc9ec8e433b0ca4485f1fccf6889f25c8911235a8d6227c67a2c5c992a32cc4594689668b4acc5792e59b3c27cd64ecff370b95793e13e6b518cf1127f59c8e7b1b19e335161427f598b13355e6492e1fcaf0898e87f0aa3c93a5b1ac9f95e639ea3c2bc9d90a5e46cb)
(br 154
(k 7 11 0x264b913b153044fe829b9379e9072241829f359128d1922753f449fc4fe3acfa5a1c9188b2bcc133cbd474ca2849108f284fe134d69919eb99e91d83c84304d630460ae67a1fcca1153fa74c122e8e87f8aa2d12a3)
(br 161
(k 7 12 0x19eb305c9025291d60d2d3e23424a8ed2cf27f5996c2745899aafa0825e42d19b91d26f219d8578a1204928cd94a94ff1703cb451e4a4795091233ce31da59ec4f41e529324fe44b362e204a0cf4a5a83338a81a34b3c9fccf8e89d27a4f5668aa0e7f33e428b19e8a9174867a1424b9927f3291f45466c7512cb)
(k 5 8 0x5793e4588b99c54a7a0e68c941ae4a32c8b2cc4e9ae2e2cccb13e3052e6b91cf4116b94f95ecd)))))))
(br 100
(br 102
(k 7 10 0x1f49986713c294ee7f58a6c9f98213693b0516a309e5185717d1642c2d941339469b8f83ca6d3750422e4b5f379212468ac5c9fa4693a3f412969ba7e418529dcf527e9bafa0f253facc92a365043f92357d1b253d9291672585894a4a93a429314a53d427f4588aa4292d7c45a0c5164e51e521fe82306666f22e3ec8d36af)
(k 7 10 0x21b0b9084ac84feb307d90ac414c7d242d158a74a29621dca2a0c9b5184e9fc22d8b330c74e8dab10c54d69e1069d8c836d3ca3c3516a38a82e4cb5d16213cb1ae9f4a39370d1063d8771fd961f4774da7642af18624d8e21a4ea6c4eb0e4221c5666a9510d8fc856658886a2a45426d3b179acfc4c93761c7d4623449c8422d1aa32c55ec1))
(br 140
(br 96
(k 7 11 0x136639666f33c2d98e0a541a76669f0da619a24ed338e8a1126a50fa24d4af93467a790cf27cb62cc9f3689b14a9f9998e8714a2bc4fae44f8d14999ea59e8af27cd1264aca857a2b35534427d06a54ec8433cfa475324bac426cb38f95e22d9e28eaf1623a85d1b435917354fd3c162529b4fa4cc7c459a2cf41868c7c68b3d2e1866895424df268a6a3e62a7d26a369f247ccf68a951aa3)
(k 7 9 0xb117a58a5c8d865a36b142a84284529fd661234793e1f69b21589e434566264d15887f2f4494feb141842d267f079599bc859968f50a748e8c732d3a173152767a5345c88d19e7d50c5450a754625c1f69a14a8325d3b3909736883136793ec55624cd170935c9f419725589b44189965a742149d58899132b14baf642af))
(br 145
(br 70
(k 7 11 0x813db14cb09d659733d25462a8c0d69f1664cd2aafa5867b444d89f35a441ad3e57cce7a45c24f293e52a599f44f86b5993a9916d4ec5b67b4546c11157c837a6ca32529f608a31519e9fc2d9463fd05255984cc7d8ad2493ca409b8b8fa819e87d26e2af9578932cc9f2bd72cd)
(k 7 11 0x1271215c9ec19f2790b2c4552158a6c5887b32ebec70d63185b1ae661ada223ed14db04162cb26cfa314b128e2a45c99c742c5967d908cb4e83c9fcc516651c6c49c0feaf93cf4f249d62cb6388d8f6629e44b87b9398a9515e67a8c4f849cf4f251a6d822044f4813c912b3112bd0fa28e363d899a3c3e9fd97270793f93e608339bc8ba4a7f599414cc33da57a27c1fcf28157a6d9aa1))
(k 6 10 0x62c6d0b051d363628e3e42e522548fa8e6a0df1b29f179e91f1265ea7e42c11ea45d5f49ca7c2e7a2f4b913e4dacc58a964acd)))))
(br 99
(br 101
(br 102
(k 5 6 0x478ff270fe938a107d3fc9e46ab11e247273c88f21648e4e48d073fa855eb5)
(k 7 12 0x9d8caac8ba6a8589d8c90746562b513d2c62ed316a21caf10f5114a57ad63227d4f2bda62a319314629a6910d331562af8382ec7fa8a44629429d2bc48c9d2bcfeb597c744ea3269bd44882e8e3074e89d2bd6a166af0974e88f2bd6a51cad27642a58c8b527a7912e5aa7423d6a486a20ab3e9425acf4f22853a911620639e9e54211e12250cf4fe792c56aaf9189f2bda727))
(br 89
(br 102
(k 6 8 0xfa7f1371272393a164dc55d04fea104de1693a95121272742ca595e42cf27f50ad49795e1872f2be161872958c284a592d44af3f94525e3f89357c964ec9)
(br 97
(k 7 9 0x24e6f18249d3a306161129d1830b978feab0cf3c8952bd8226f3d0ff272bd3b1924e2b4fe8a897a249925582c909d9099e4dcfe51caccbc2af3d4aeb3378592106b9bcf4af33e325050715e6791f2b11e3fcde4eb5)
(k 7 11 0x46493a5eb5156297174bd6a28445d253cc844c87f68a740722ecf4f24f6360e28f1127f4ead64ea5091c9d420ad8593d28ead8ca6452e2e97c74274f64381ecf32bafa47275a8b51f4ad1233e8b556c9d92af01bd3b2749490c5e324d592f5)))
(br 131
(br 98
(k 4 4 0x474f51ea57aac7a8952c55ed3)
(br 104
(k 5 8 0x1ae4eab07f8ead40fe49c756a1fc6b55a941414e9fd56f519246556c3)
(k 7 14 0x30cc90c390b4c418cd12679ae8939bcd66186b2b264b34fe4843f9acc369aac5587f9180f27b1ad6abb0f21fd3aab938c9099a4b27909e54a2421fcf253c3f9bd3aab325ea27c9d11eb50f206f939ad3aab3245a8f20d69f23d3b196188332411e795a9927b5783790293ad42ae4f230fe57b259a1567f33c1bcf2949ac478559bc8f3599f2714b92a42f50d61ec4866e226566b47b0c678793dabda6ad)))
(k 7 12 0xc311930d826f2bccf29e9795e34d9ead04ca955634d5ec51ea668ad344c59788ca423e4fa0feab688cd13e9709f90be453e328bb054213af922e8cb058af59ba0c14b1d3d62e93867c74af0f65da96cd23a52b456a69893ad41558633e4f1908aa42ad6184855a5ab3e4ed39590b2944e8f95a8ad9ec6b485a668b0c4e87cc851730d2b42d422b5a6f524e50b366e8f))))
(br 103
(br 105
(br 131
(k 7 10 0x2c44396219a95244489f499106438f6b557ae448879304915c8875a8cd2d47b5792b0d62d6568b61a8492a7a4969630e2a2e423d7657a644ac35a44bb47b0e424844ad2349e7a4d54590a056a142af16961a3d9aad)
(br 143
(k 6 9 0x7761b045c94229a7ace45d95b45b3a4417a36a5d7218b45244b557ac44795e23c489dd86122bd2b5ea155aea6493ad44ae8e4bb0d732112923c4a6827756824cafa09f449ad572cd)
(k 7 10 0x4551d22a9096b470ad90866a42ad5ac9c53d726684b902b9438569215ca5c8aa425aabe8e15ec512157921488af66ab43c8874892e578cd45461c868eb93b849e4248ae44892e0c33c923213364ead28e2649099aad93ad51f2b)))
(br 90
(br 131
(k 7 11 0xc327a90ae45cb34166af334b98a8a51c63b430599e63a6187921d215c95d515211721f28723a795991d65d2d5f351163c86f5782cd76659e4c10cd599728b02799a8b5987f65abe472728a53d279e8d18e8c30f290a9490ae516116b960887484b901c4792a8c34547696b327aa5b2d5f19)
(br 147
(k 7 10 0x66a7c90a5c51b4466a32ad1f21326d2a85b1031948cf21171948d7228c51954519e48b68a3c51a3621c57a8e3a2242d9593e48f1b049c6cb62ecdf1f6693d1a31d14a8b46c24c8e23a56a648ea84deaf8c845abe46b30873c95e0b157d663a4f452a2c2048e4852eaf8c84babe46cb)
(k 7 10 0x47c5991f1566a3a1598fb0cb91971d9a832e5f1506b97c7453e2a32cb38ecd44bd670ba593515f451828d9452ceb332d5f6d4f48a856abe8a1a257d163b1f8ca1c8e95e59d72344a530c22e5e9fae51e232d110b4191935ae63e42d192428f91f8cabc8fa5ec3045cd65e9fc759697)))
(br 140
(k 7 10 0x30d0713d2b4f3270975cc542b4cb29683accf232c3cc1cfe15a235728718a65ac4da141a3acd4612737acccb22aa120f25196568ad23542c390abc83a4e7a822d4241ae45c9b431506a3a788f8a183ae5860da8325c41a8da2c1)
(k 6 10 0x4864ecb1727a85985ca64d183c864e8d11f2cccb8a92741c235275992765927116a183a6642af15e4b8c53b8d18f849caf45a860ec114113d45c1e4e23e1428b83ae42a3258394193acd1acd))))
(br 87
(br 131
(br 105
(k 7 12 0x2446d1968718a10ecb4c86d205622b32545c4a963411728ba4b4b48d1462862996792c4fe2e48709392ac4db15125a2a3a2767a32d0e4748158ad4508c313640ad491aecc95685768e8f9766d494a2c5ca3926b55c9234ad2747c2653a5889d7ad1d972116224a9096a9b6492512a4dc5ca2902b55c91f187472d4409fd42cd)
(k 7 12 0x2ce4eb515a59b245aa424ec64c508a86d2768a45e42971215caae321373324459b04545722353659c842e51acd918314db154844db3592bb13a649331429d8c864c9c9ec656a48cc926636c644ea33451922b3338cc548c93d93ad4f207f2751d9a84c96a4193c8cc914549d3b199092322a90c64c912393ad5620b9a883fcf4b527b3393c8d9acb))
(br 139
(br 101
(br 102
(k 5 7 0x1564d90258ad45a9ea2e4a14d8908b915d6b3d93c8c26e465c9424fd233e502d3)
(k 7 12 0x4e95c468916294f464929dd3a3155b4513af509d2b56a2751564cbc919ea2752234e8a2756b3d0a2b24d38a8d34886f324389a6815a850c6450b4c1b68ac94ea1c56d2e49e4647ca6a2b436983689b3ed159222ad32b6939eb1912250ace265eb2322a93b253b2122a534da27ab534d020fa6d6485091d5ac64c95284e8a19096b273d646b1))
(k 7 10 0x2ac2c52e9194f648b122b210fe5db345d9234546d588b966d3da69b1560f590c6466c8c33536c95d851572b109b2ed5b2117222a91ae536cd69c7c13b459c9821eabd9081ea8db3c84cd919924656ab3))
(br 147
(br 101
(k 6 11 0x13a5899b3f0818f92e59ad416a819e96290c6425e8a21cb15aa42c90b1334da4bb4c5a9624ccb56688d162a13249e81e5763fcf547aea64aa82a9ec58a2ecf3313d2bad64323)
(k 7 10 0x31462b4c8c8bb64891335a71f1f216af98ca461f2b4a4691247212467cad5a68f121335922746d12a31562910dacd4847cad5a69b09528d3a60a4215d46c864606d2467dae95b21282618a09bc4792b359247cc927a90c656ab3))
(k 7 9 0xc9192c512161c64a687b1b6b24859291b4c65956242a2a82cb6488f2cc59b0ccb8ca1c2bec94668a504a0ad59a2ac4396651456c84eec91395a895a294527643196181726da2ac521129368b58ab35a7471414889b32e6615a65b268a08d65d0465c650e3045cd152a5546597256d1465a4a61b4c14585acccb61c664206d3bae56297))))
(br 131
(br 105
(br 71
(k 7 14 0x3347c932186a166af4bb3142664252c5dc841e45d204955d8bb90c9d2225426577217a89ea444dd273c9324663f216187b2043ca5220512c366ab42054b133218e86b2044c903216186d1e4892059ab50bb8ea3e2045b1b4878a8c324c2ea6ea1a46bb1871f908ab246bb6688152c8709e1b63e2ee4e8ec8455915a391d4f64640b356ab9)
(k 6 8 0x32c64ab46585dc85ea7f23a13abb305ea12a7d305155ccfc5c9825889292545e8ab9172f51355cb0e431f))
(br 93
(br 75
(k 7 11 0x242f526b2713a8ad042c5219388748572b51ea2c4c1546760793eb2c689ac8f2425cace4e1163ec84c1162b54dc8c8a98647ccb2cc4ec964e7ab24529212425aa051e11a2d63a599213eae53e1835922aa2ac493c863f19)
(k 7 11 0xb92752124266c8c0f2f530da22357230cb98a8176d69ad05234899aab162204d148848d22ad3444c87949a469b8e86d2058648d9a19a7b242669b4468934d9e572b513a60a42172c11727ac84544facd918a1a34c55589b294cd0794682351e4d966799e88b9092366ae56a9f))
(k 7 11 0x23e3f93647e331d25e1fc64a7643271339393626727508b946b345094759a5e137198f85c8accd5432113a23e99d64b690c653e30424a90d45274fa84c96695f4d445c9c55cbc93cdc1ad1651643190de22d022321031923aa2cd4f2ad358ad4ea7c26e5e3248c9929d90a5d6ac3)))
(k 7 12 0x166b515b2756660cd45aa9424266d44d62d48a96a66a468d4798a484c148c91ad53649c4da4f192322e536b559aec3d52f24f2146843a747ac863229e11af54d8224b94685b508913ccf64f2366b2c3363e1fcb131458b353617691242439231d1127c8de4094f91b3596d3)))))))
(br 138
(br 99
(br 105
(br 87
(k 7 10 0x4ad1ec911e4ae0a990a35090758b1427493649054c91e264509322048364a8c1324b18c93a7ac636a702ca756210f1b23a8ccad424c483a3c23d313dd6c47542989319fc6c5091f2b4cafc232ff3e50e0d212c9fbfcb29d5884c67b172669a92137c1c4d44ed1d0e82882a329d90c9c988b1a1941414fa1fc8750bfd32cb)
(k 7 13 0x132bf17e7da845f9622c4b54cb2c2f55a2c4459ad4228cbd132ad16b0fa34cfd623044fcae49cd6999a5464750d274b543a85f627c931f6a112646c7dccd42875f8b52b4828fb4397e9906924cd6438a5a1d7ea128693a462744c9428724e4e4fa9fb5850a829f142176825aa4e7eb165bfc3255a5e92b1fe6790713b27479ac93a3a8714e28eff7da8d42c3))
(br 98
(br 80
(k 7 13 0x8f0d26b95e831461072727cd3e0abd6b86b44d4a8b14a5797e8704cbfe1a2fc998ea140ba8b21c5f90e9917f498e91314a43afc7fbee1ac10fb4387fbec49afe1a5689ca928b0fb2a9ac898ff7da8c49afd7a9125641ccb99a462565fc4c3b97e1dcd2d79c87f95e698c94f3ecaf055d3d1934b5df29d)
(br 95
(k 6 10 0xa713a991ae8c88ca1d3285085589824c85da9c5dbeca30a37d94e4c9dca8a4d23491ae13e51cfc89ce417e269948af424d2b1ed228c84ea05f2af)
(br 85
(k 5 10 0x459267d13e49b5c51926af097c4cd78da7e465164655e85051a327d57b046094a99)
(k 7 11 0x9d4997a2c445a055f13162d709d4cbfc6b89c9f42be268b589822ba95abc35d139caf45388b57d25224bc05f1fd16915ec4c65bfd322bcc115e5e889a56bd9c845c4c57cae929108b3e5266590713b13196ff5ea64df051665387fa65462648b588588ff51a44538915192b1fe654648b58a169215a871fe89a0a992c59611942ac428c51a0dfe991054f94644ca341a457afb))))
(br 140
(br 107
(br 78
(k 6 10 0x5062644c44a96ae5ed2d1b1425ebeccb24a998a50af55e827dc4df22de5b6972f297234cca5c4c89bee6a7111e52a2665865ccd133ee6a11e52d2c52c8c61917133edf27f)
(k 7 12 0x5296222d12294550a72aa2c4494f1b508931f6852858232442a2444ad44854a44b043488b116931fd4aa126cf4156854496a0bf1b23655abd6214e52a14af24d820b54f8a77fa2d1b126c11567da36870937f95ea327290ac5427d1421168da244284d4f4fb44b06b211b22c6d5395689284d216a8928457ac44192624d421746b4bb04fabd))
(br 127
(br 101
(k 6 7 0x2947da74458b53ed3ab109d2b56610e8b275f69912744d0e578539f69d3483395e1ad173d2b54aa1)
(k 7 12 0xbd2bcfb15e5e81ae274b17abb0faa4c6ece2c445a934ba188524e9aaf5f6a7246126a58d8bb2f4a546cd62462766a852f5f6bf1f616b574983ea14c1a495eb315797a260d21826b3ec4c35a969614b4b14b2e9634314ab325e2c686296970726a56549918c31f4a514a5e4faa7a5c4d160faa72fc348fa4f53952acc3eaf4a0d26364e43e98349029e968b0d29d89cd5f6a1))
(br 147
(k 7 14 0x1fcc1a49f447b0c0c28b3067aa51420857dd246488b7ca42a1528c11822c4c1499422d55e71484fa22cc10fac30715aabd7a294bd06f23d86a119250abd3aa71862854a156a52d4c10a53f99e60a845aabcfa3ec61a84af4eacc484a9a429d5289d0694ea855ecb1424387d4594132d3a11623d3aa16186d528b32d41fd2b47b2451a855ead)
(k 7 14 0x41c286562f447cac50d4f5e92b13b4f50a9c33cba3592157ace5e4bc1ad433383b0c7d8af598af56895abd1b5082aede182459427d2be961567d15ead0ab0fb4b35a84cba7cd60e2bc57af422d6a304492ce7cc6c5ea2d06559f422d5ead0fa32449ad6ae22d5eb315ebf15e14ab545b2c4c89d5785ed5d862b44d5869d348ab9873d2b54a29ea9a2c4acab53dbd1b0af09f41985f3573ea865f13))))
(br 147
(br 100
(k 7 12 0x24c3293aaf0b5214059a4c6d0aa510a5aabe7a16a9307f52abd9ab316224c0fea526a14af9e8af24c49a259a4eb5c9fa361855e60842982a52e8af1a46b95e7f0a7618a3579553a3ecc3112b32ac4ccc6388b340a42226928b24c2cd16558b32ad497d9fd9aa10a3a888b66834a8c1628145b346191631a742ac7da2d9a7f508a1116b323c41cf647a743d91647a9c8394b599fd5ead)
(br 125
(br 80
(k 7 11 0x154cd0bd3099a2e33d2a9a434887204aa3fa7417a8b1c47f91e5515a669fc1c57ac134d6421cfe60a6459ae26b8d26086b2c458a1c6088966accaa156608ab304d33d08b23cd6cd3891d10e7d069458b2cd3fd24459821a4914e8611569106b9eb0448a74e2274d7146c12a8529ac3e93a56a1cfef9)
(k 7 10 0x7f1127cb5ca096ab31625a94e2c44c90b412d5674913a3fce2091559c55a1a4f913a1c49d2884ea3d6a896baf421e92525623345a962668d28b0ca5acfc4399a9d44848ac4528ca1c47f2756a8741532cb))
(br 130
(k 7 12 0xa735c5e93a59b0441caf9e92b2be578913049db5cf54e4f58622caf1c48715e2acbe9d09e9bd3a1ae8b5eb069e4ad0732e66a11422ec7f5e849cac7b2ec972aca1538a11425aabd66126873fc1846dae89d2b642af65a640aba0a45422745595e710a14e8ab38c4d4e5053d5985e95e55a44c102bcaa8b9ea85aef9)
(br 90
(k 7 11 0xa11671b196539424747148abc529ae59b0448d0446caf389ae1fc334feaf658c159c8c2f59a2ccd78d8cb4e8a732c92acc89a7ed7ac83fc6d3f126c1a4866a2c599af1b17a21d969da084e90460d2446cc16bac44fd966b86b8ff4959b36468908f5782c91e9d13a569472b6961ec8f15a7f91abd9644c1c6968759a641fcaf8989d4851353844d127d2b4cd08156abd66f9)
(k 7 12 0xbd1165da9c34a365d99ab313fa0a36d70a0a2ecd44932cb14314a899c54e27491224991f596598b1225ae09d44932cb2cc5e913538cd598cd275ae132af1333f659c682ab13a4899a33466cfc488fa4e99b133f89d1fc1c49d50d1655a9c5589d13aad45c4c4e95e8d94f1dd56d708b5683e5125696e8608b46ee7593e67a214a0b3692b30aea6a909a6b222cb10fa0b234a2cfecda4b2e46a1)))))
(br 63
(br 154
(k 7 12 0xbb0a19fc4c2267a3fe5e17365cfe2615ecb1866b90e89a24f9a5ad47f9ae32cb32b42b5322f4cb44ad4a189c8c5290e2d450d06262d4a16b8a521d130f6558b550596af1562bd96a14c891a83137cafc112b542843ad47f93a3fcf95aa447fa65960d73fe664fe26870f9266266bafd42fb14f83a2e7d855a96bf579861dc1a48ba666152881224694ecf45fbedaec9)
(br 168
(br 100
(k 6 8 0x10e237315fabcc30a559942ff038a9489598a5916af569171ac3088aab22c20646fb50b343ed4248d4a368af17ea12253a08b50c5c7dc8d9ad7)
(k 7 10 0x3fc65b3466b5c6689fb2e82ab10e2b59afb19a23d5e6b8f9264529ae89288489aef9224cabf236918cd978ad2fd3205fc8daebd25e919fecb44ad414e56a44d23eca7b5df23fc32d1f2f19683cc4fb4cc147d907578fb7f8a4c6dae1f6ff3588932cd71fefb438a48af21d331d35d7e0cba7c8cfb059c5c4954940c1e9622ca4b2e4622e9fa92817da259aa1))
(br 100
(k 6 9 0x121304c314e5985890e8b50bfc29e4bd237fa2c3fd1655bed42cd1824e8f6285f645b5c588479ec8b116a5acc45b5d9aaf)
(k 7 11 0xbb44c485498e8225aebd116a1132af8b8ff564993e65e30cd7196ff44c6b9fe89a742b532afa0ad47f8cb6b91315acd5585e95ea7089899fe57acc899fe6689957b2c658cb44b5d6a35c57aac7f93f6b93d57b2c899fe8b1566594f21aa4a24a4ab516cd50c8c35d0a16b3f1622656aff65822c9d7f9aeb123a6b9fe872464fc892b66313043a2e1aa4b3542fb))))
(br 56
(br 154
(k 7 11 0xd71ae44e82ab0ff1aef991a8456843b2dfe32e262f49fb2cff35d12b528235d6a44c32cbda8942ff1664792653942af4c827683137cafc0996594287112bf7f8bf6b80874caed9650cfe26fb1821433f306262fc5fa9d5e0c152c35aec9)
(br 100
(k 6 9 0x30423c9391a5f1316653856a2d42ff1265693f0ff5995a8b50b3424c8b3688b2849366b5c4396224d9aaf)
(k 7 11 0x44c899aeac86b95e67d665e4bdfe35d13196ffa0ad45787cb2e9e14e5e95e65ad4264f99e8ab274af22d5aa1898182b145a9c33516b30999e95a2656acb7f86915650be4275562f56a896bc8c11291a66cb292a16693f27f318985ea9c91b2c20e7e4e91660a85fe060ac4ef4924a99be49884eb2cbd99a25aefb)))
(br 100
(k 5 6 0x1170939fc4c41d42c322e83abc3591610aa5285f6d7)
(br 125
(k 6 9 0xca56a446597e2b4bf5d85ebfd4e990b3428ad2759635d7a27f1313abf288ca21d132267f9aebf5aa24146abc8c1ad164eccdfe28c6b13abf8b93333e7ea1)
(k 7 12 0x35c44d163fcd72bd961171335d46a111d53cd78b8b335c57b2e5e4fe26284cb30caf53c30caf56a9f2f3fc7fc4e963fcd714e4fd123099f1391ad435d0244d421434b142a5196af4c94145c8b89d48e9ea50a165c4ca0a2e9193a1434b60bfc5ab5d12bf)))))))))
(br 105
(br 139
(br 95
(br 92
(k 5 9 0xa311a0da9965942f91425344849a9595f5d84d7dd163e811364b836a6c35a5ca6bd)
(k 7 11 0x264cb14940a849a89d2144ea85024d4225433f5e8790b1d44a19aa663a9b142474f247c50c75314c91b4ac81315f2af17a2bcbd4c91d50899c75310af47c8fa66a18e9e502c31825089d284c19c811b4960a7c4769250a04f209b3ee3e65d14c1448a132d1f0bb5794281099e1f02bd4cbfc608409fc164fe1371f1ac57ca647df67f40ce41fd02795084f9391fd031f32c1fd02a10b54daf512cd))
(br 87
(k 7 11 0x102792641a531515063bb24508f2285620ef2b51b1428cee2acbb8f85acacab2ee0eb91925c8b941c5cc7e420ff4f47d460dab9588c911a51502b966a6c484a3258c92c4a316a588a2be4648d2a2a05472b319215da9c6687fac466a8a7914129679a294548e42994f8908f345335f2cb)
(k 7 11 0x3b88b20536a116a2d28b5889926d76cb0c923e50992cd2f55a3fc9f8fb7faf45885da059a90c7d7233596970995e8b13fcc33363e182a32c58a182909629b26ac31361627f7dbfc44b354212358a6c1e55a0f243a65761b42b4f34558bfc48cff5694228aff58b35969f2926597247c5c8a361a84cb3192107f42a1ccb47d76a7)))
(br 131
(k 7 13 0x4ad72930b94799e464b97fa8424ab127eb97fb2c679211824493305132bf98905485692d49096a998e84caecc532c9096249d334fe0a9b2fdfe113054849995995afd862422d57e99578bf0b5a4a842d57e89668cd12e6693f5f9b44b95e2bd6225d9a32d7f330a16788d2655e4bc8572bd)
(br 127
(br 94
(k 7 12 0xfb13e4993bb49b44ec995f997211328f9f6a309b3ed671968b4fd1e2e4292fb27a3d7e0b946912bf2ce33d1628c9cad63e142fb99a3cce2fd6923e464c17da8c26e3f213bd1c9f85ac651e1ac8f2ec90a6e3e334b52325ca8c4498228e329f7d89d2844cc841cd32b51328ca7d97270d64d9212665186b26e42b98f85cc94c30da8d8d6995f8892b498a769aa7eb91052fccd4490d225733328df697)
(k 7 11 0x1769947c9c5c96a5895b6717e2fc5f98a5da1ece0f2cb0a34c8f2fb9388fafc11993c95620368f35d5dc9d32cb90a7c11636a3d5a5093e578fb518b54381dd731f1425cbec30cb98f827d43337dafd2f0d))
(br 103
(br 147
(k 6 8 0x2e42f55a0b550be4bd5ca3c3c98a53c34caca35e8a32e5f22f44c93ead4ac9293f1f90a6c5a8509728b9089321495abc90a85f2a7)
(k 7 11 0x51450b3495ae44d891ae57e26cb9958cd2e5f6971059585aae5f687029c7723d3f9dcad721dcfb07d508c5579650db4f10e46ad57215eb966cadf219abf29e9b0ef1b3ec578a32fd21618a1669732b5ed1c205866692129c1873b909dd7233461a5ca74f84cc846692515ec39096a335474709b30d46494c390a5d7b1f))
(br 143
(k 7 12 0xcd2bc1f572668bf61a5c589921435912b26e42c9619211a4909dd72a7030c16425198a0de93a8ea320a8cc8572146b9146cd0fb9f89fa62995798616a896689fa32a3187215cd1c0c2a1225862259a4846d0c2504da186435b46572975faf428d8a2fd9a09965abc5fb0d2e314cb938c120a90aec828a190b0d4e9f)
(k 6 11 0x26651b142acbb5c9f207d33526b93145caf6568f0a32d69e9f9f24f85eae482b16569b0c65d8a3105479b42051e23c40a84c6b595a9c1e66a132bb29e42cb))))))
(br 93
(br 95
(br 139
(br 87
(k 6 12 0xb93248faa22e4770ee5c8ca2ca466a14148e3e47d444c9925ccd6b63258a49551334a7a3f5f0cdadc8d3681091a353248d92b30da2daaf85991a359a11e59d7c9cb168af9)
(br 101
(k 5 7 0x29eb913ecd091a66aeff0a514b7fa443cae53f350ff334f24ea469b)
(k 7 11 0x26b1d11a48592cd1364d63a3149ca36234c5a5d45fe0c17f97221d8b671923ee3a4c50d31443936b309726d02fb7f84d9acfb4357351aba143b91a235365c89b6689d26b1d2a2b909d64b34546b699bfe821fe3c9225ccd43248166cfc102ff13646902cd9c866a066232448972819ad8df6183352a2244b99aa660de8d2cd82ff0814db36471f)))
(br 89
(k 7 10 0x15e2d59b1f046a64fb2d63eff0cd2be5e29443b344cabe3e47caf1f71b7fd9c4499248c3150a1b433a15362355f414c84d99b2f3fc669364650f1f5a821d0aff0f93b99a1924c99d3626b3143c7df7570428da9b294af4c93514a4da656b07)
(br 124
(k 7 11 0x92a6afb01b632a55384bad49955d264942e47936ad43c92e9929d96434c521a62c942ce6d4795786a641653a48840b14daa757cbc1dd222d48ca9d4a0ceb5244324b59a951a0935506326d0da236970da4699d6a1b54f3b5c821d8b57048a34eea78995713621d1ab528226d5f9cbed9b1f)
(br 134
(k 6 9 0x1233ec4d6ae59ca79d96757bfc62885ab8c557cbc4b94e2e4c914eafa0c7c276b98f84cb05fe29d574d94b1727fccc4c97260d5e6a3041fe8742a658a9f1418f88fa9cfb9a8913258a77)
(k 7 9 0x4c48fced13035a45325cd449f951132c1aba6c99c640cab523efb3c814522a760898a3ea713afb4488d2144e91acb1f68994b11b577fa1c31531aba6d321944d0fb659671e4506a3572827dcfe3e6d0fb658b52645a93357183338fa357335)))))
(br 131
(br 100
(k 6 10 0x2bcc514e4da3eb9334528af4c89b294ba172972bc4850e57a64a746899172a7368a4a1c25cdab92956a097b1a97172d59ab3)
(br 140
(k 7 9 0x45a6cc32bcff30414ab593acc2e56a13e9d16a8b3585aae44b96ab343862a34bd2cd8216a1dc8f3eae48995e3feae2274b5aaccf33507d6087fa3e99658979fe8b5683fd328d25cb55987f95e7d23c368fa50d1f46a7c49d1a29b2f92acd7321)
(k 7 11 0x2bc62a7c44922bd04d9e48747d722e4cb8b97a26cff132438fb13226338f2b9598a722e24e42b91fe678fecb2f45299a32c795cace96b5097458811b5320ceb95a845932792348ead6923fc5993655d645a91a24687495e869196599e43fc5689f659675993845d7d1a99040a5d3622ca6a04ff46ae64305)))
(br 139
(br 125
(k 7 11 0x127a497b5f2eb1f1623e54a14b2726d0a26d7a8f852d145cd3d2765a7c5982c51eb3cf411a999ea9cc5a48b358cb10972b566cd8f82a8f2870ada591e53a2c2467a5893549cf29f6588913d4dda45199a8d2d57aff)
(k 7 12 0xaf1731f17a8fa9c1734b50d4e2249b5997a2e4ff8f829c46a3dff4b65ad4578af0afa1a6c17a57c8686a70c14f96757acc2bcd2cb938cb19659860a3536af6686b23e9b23ea70cdab93dad89ed6c66c7d1a47d6ab304ca7cafad8d226ca75ab2dff230abcf566538b302053661d7e5e90a9e3e14f62a3c2059a62a6ca5a42a727a868a566acd5e0799e92324f4b45bfc53c77a596225cf24e94f36abd96c9))
(br 127
(br 89
(br 147
(k 7 11 0x8d1454f5259092f190acaa232e8b214c93daea830512f4851a6683cb2e7ac903cae5194997a08c9e50e53dcd96504b9325198fad417244d45463c8514b543b2c5aaf67e324469126488d60a8c64ac427e7a7927a21c9744b3692fb)
(k 7 9 0x1bc3792f47e6ab513262c142825ad5cdf1926a8d89ac7eae544c54d67efb066ad5059f9f620a7da33632d63e50466ad45ac6432519a08c95ac7c17c8cac4cd919592c4cd8fbeeae970894691f7d8872e56a6492347c4bcbe324642351225c8d8cd2636a7))
(k 7 12 0x192a727a574adb3992829679192755e32cb12e26ca729691b2d6a13653b159213757116852aecb7dc348989b13625e6b234144688d90c663e47df64650524e8fbed8a234b510e86bed4e29c90c650527e93bed969f11904fc1532265195ab2c9f9194fbee4e3ed2e3051913244c142260a8c889465f6971464664244a342b29d82ad54ebd))
(br 103
(br 125
(k 5 8 0x43c4cab88d65ae45c8ad5e89aa26ad2e4cd7c84650e1e4cd4dd5d671f)
(k 7 11 0x15e89a42b9086d3d7266d5c06b4fa429965941265672723e5c890ae51f4d8bd21a90ae45ea429965a5c242b92429b32cb3ab847e42b932c48d32b3939270f95cc7c8fa4ecb4bc6449d6615a5cbe4b33782e64eb332d1624ef92e587050409231f7c893c4c0d68d7c93e3e6331f5c88708b5ca5c5c97b2765897a3e8ca1c668a54c823cf5195cc9d66b5))
(br 143
(br 83
(br 100
(k 6 9 0x186224a8a3572528a522690a355e6d0a5469362a2694484d9a47762a7418aa51218cae4af36acc2be470d)
(k 7 10 0x4f9f29122643a24b913a869f25eaac8e8b95184d539b1a362723166194b57c893be54611a5aacc44982bd12211b632766a9cbe626fb0f95c8b30ab4e91a5abe50e25cb5172f92f5462bcc32e42d4979dc9e43191325c92759837c8489112c15e88944c2e9024ba473b286174810d248d0ea2a0c9df305))
(k 6 9 0xabc4ccd468cd4bc8c5c97a2656621df24ccc390c645c848ab57a0b5c9e4299598914cc5c92756a64c37cc143b8619dccb10a46ae5f219a8d19b2526566c9))
(k 7 11 0x2f47c92108d47be5722f49f62c4c628f9287218c848d164fc84f9828f964a6c486323e60a0c53693af964a9c8ca0a64899465054fb2c264cd468978b63fd042b642993c9210ad7c925909e6320da990fea2be42326f0de8d4cabb218281fd0e26c4dc9491cf4f28d1218c9b492b3592b3)))))))
(br 102
(br 147
(br 107
(br 124
(k 6 10 0xa30de2985b3e936af07d5e95e26e669723e47d1222d722249b5e8b9578b92be9f050935caac5188d45d6655857c5d361dca7a4ca7abd16c9146559722ad7afb)
(k 7 11 0x17341116c90cb448815c992b511a1fc3f91fa0a2457b256b4908b1fd427d8915c8975a93312f4109750bec3395e26cb328e8b44ad692bd20a48cb95a92527a285368b64c845789b28cb52cccb116bd44850a2ca308d91abd722bca1162ab0599e83cc8d362cca332d12b507f4d95651bee9222ca31667f1464d957491665594f45881167494dabd9317))
(k 7 14 0x4baf43edfe2853e2843b91ec957ab42252e225924f8c907fa4bedfe2d43fb255eb30524f250acca5a0a9182c4b947c5cbd17a59d25f68b7f8a11215c8f3052ad3e1667922491926b94b8ab1232cad48b8b312345c86b227c919667fa4a84958b548e2e90ae55ecb0c3102b57c87c97a9324a9b20e17b4f48d368b08b908af15e937cad572079235f261c14a115e0ff495084991aaf5cad566cf))
(br 77
(br 107
(k 7 12 0x2f4b12421f4b53ee7e28c7f8ba842d67e2042363f638b88d22ea109f58ad6920a15acfe0a07f50c5cbd7d9648fa468d9252d67e4cd1b10291abe2e2d45995f233ee1a791168d88fc6d6622cb512e4584b237235a9337daf67e2fc5ead45ebee1a266bd117472fc8d947233ee2e890a32bc57a2e2e15e7722e1a27f250a39e55eb515f1759b243262e22c5f993173ee7e15f233ec57b2666f9)
(br 103
(k 5 8 0x4bc6c3e4fa46d2b41d1661c14435254bc8c22e8e2f51f4b85097a8b1f20dab95ea5e7efb)
(br 95
(k 7 13 0x4c57a59a1a434b35a987571f25e967470b5186a1598a116a892e57a9717a868599135948ca55a9f60fb2d54657acc2e56a17aa37dcfc2f4b3a08bd2cd6a524f92f5f667a38fb1f2b51fd0e1126193f7dbe44487da054264acc44972bd4bc7c99c1c0fe90a0542659235e8a12f45e9fe66204971f25c9122e52ebd8d8c91927ca74c105527502a12f5463e4b91f20f27c9fd03231662744793a7f40b255f17)
(k 4 5 0xcb82c1c7c9478ba0a45e46af))))
(br 70
(br 107
(k 7 9 0x1932513d64a2c65ad45ad245785aa2636998892e47d8af91d0c559f6266b945d7e7ebd055af6362845caf4cb45949518164fea106d4ce46b916645b255f1703ed0517578a7c1457b25165063e3ec8b9f6a30fa28c7f8babe462ac558ab57d7e66f9)
(k 7 11 0xcf1164f88fad4fb4b85acad213e55eb90292ff8da252e3255e15e51a842d55eb967acc3fd164b8a1c84b3164b957b2c32d6a2cdf65245a9f69316a4fb2c8b9fe5caf69627ca4992b31f63ec9749be47c89f25cab5caf6361f6f92f45e966a151859b2423e2ef9578bd0bd3e4ee2f62e27c4f956bd33c6c2d5262e57a970c9599f21ec9194aab8babebebf))
(br 63
(br 161
(k 6 8 0x2bc3e55acf083a848bb255eb30af7fb2c27d6a13f44ad57a0c945cfd662d452e2e20b07a490522f2390a8422e428bb255ed7)
(k 7 10 0x12f3fc2d5670717f1711f14b4487728593175f8599f32347c2928150c5daea305e9ecab142869661471f7cbed7e16a7b16a20cb364a2c5abedae2acbf3ec35d075997aa11127cad5973f091acd420b56b97f172470d3c88facccb35c47d1740afdf222ebf116d70e241d5a50acd92af))
(k 5 8 0x156d733c25e9facc59be5ae2b4b53e59e97142285053490d16ab33c992af)))))
(br 95
(br 89
(k 6 12 0x971f601ec992cc7df75745d4612efb12eb511d50c5e369b1462848ea5c50a8d6ad70a126457e8a98a362e4351d1f238a356aaf)
(k 7 11 0x12b46c1fcc55192b2ad5e35e37230a31fe9e44cff538ff2e62f4b0fe31546fb0d745d4625c4bcfcd74990d234d711b17578d708d1f68b9fd4a5cc6c5c9aea3062c5d1aaf3bbe47f922ab8b5438a51370d14af9539ae8b89dccc99a2e5ad2c7da347d88d5c9fe4ccfb6bc652e14a49a341bd2246932c51727f8fb6bc65469f))
(br 107
(br 125
(k 7 10 0x2c48b07731464c9e92a313f4cd264cc9996a8526693458c50f2649fc4bac44d98aa33bc344f8a727c27e7a1433d539fe4e0f28b27e662844f49b5087f0fa4ec9cee24e7749cfc9f51be42473f4b889466360894fa444653eb59388cac666bd)
(br 140
(k 7 12 0xc32d48d16a619f42866628d3a28c388d62858645d2c4394635ccd1a13a468faa359cd430cfa4f49da753e142c313b3345c840fe90a9cc312e50ccc93a6690a6a26e7ab5ac8a72cc5395f1316ab122735484fabd13627d1622d5e1f4284faa303fcf54528ed7275383e93a5e94327618579464bca34d98c9d88d2f4d62f48d4da7c2f53d97a2e66f9)
(br 130
(k 6 9 0x324a31fc2e4c9aead49393609d93b0d6641c4ec9d172104da867e4fe722b2b544af4137430ae57cf457d3e4e136af9785093d26cc54e97b275385e89b4ec9d86f9)
(br 145
(k 7 12 0x64abca322e998a1538538ee7b26d5e11a7d26c7751be412e5d5090d136f945d1a1464ba3657a0c9ea8446ae49ea6d6a9f11a0c69727a3ea6d4229c35a7c9ece48925e9096218c9f1629ecfeb29b5aaf451889648509fc4d9634688d93a8e2e079324fe2e51b3d0fe4b946890a327c35af6b264a6d6ab3)
(k 7 8 0x28490a1a46abc579425ca7c468fe1fd421fc8d57acc938fe46a7212789a7f5944af42361a21a2253a7f1428d458869fc3f8b557a356629c9b1867712e30cb54d85aabd1ab3133358b329c90a8490a5e9b2ea2ebec9)))))
(br 103
(k 7 13 0x25caf11912b41ad55e4dbe42364625d8643435a356a9f0af20d1a0a146c860e46446c15368b0af28df24f90514f49e3282cac82c1d16c50632c97249d3e1c47d5e90d2f417a9735a424851651a84243274597a38ad64624ef90e2bd828a10635a85098d467d0e2508a6a8cb53eaf632a70774d8bd538a53fcc52e49f8bdaba6ca74587f1ff1929c4fd7a9b21a7cae52efb)
(k 7 9 0x5ebfc49dfe9f2bc28446c7d3eb902f4ff274f847e0b072327da0aff4b846b25050ff3ec647f57acc5e8ca28c6350927484908feb33e4509321fd12bd828af03fd2e1a7705d3facd924843f95eb30909f63ef9132509124847f12ea33eaf632a7))))))))
(br 141
(br 102
(br 105
(br 95
(br 139
(k 6 10 0x12244a8cad0bb52502059a4aecc12253e8527e7c86b0d69b5c912bd28a4352a26c9512abb5cabc40a52305121124baf491a04d6a1)
(k 7 12 0x182930810ee9321eb2610778f83b90ea167b0c2b2a11262859eb992825d9ea161c8413d496b28ecdd4230e3e0b294c7cc108167a86429f0871deae25ccf3063e28428572ac98467b0c21e7e33d234fad66f0d0cf2c8d23ecb59f810d34b0cb567d243b83bb3d861ed6b395093913761a7c9bad512146579846f0cf3fd2efb5caf42d68e102a309386ad66ef9))
(k 7 9 0x15a2e57a4f850a5cbd7dbfc3e62e0fb2b1f22ee9f174d8950775c9b45ca5e3eaf12e28495abcee09bd661a25caf30e567756861a1a7910d2f45ea1b1f37ae53625c869f2122975ea6cad0972d61a26c22522975ea85f6cf))
(br 133
(br 95
(k 7 11 0xb93263f2530c4de629f93733c5acfd0230cef0d24261840ce49b9ae7b25e6ba7e895aacc4b8b311277618b34fd6a15e4bc9572bd02254677192a3a5e3e2466e4bc82c7d375abe46ba6e0bd285af37928af0ca44942935ab1c254814b8a325c8763859d2c1ec9b2ed7211a6f64d555e284892e68112eb911290a62f95e840be43789143ca41ad464d86b4bb25eb17)
(k 7 10 0x11f192b3058bd60a24d6a4bc379392fd7d4227b570be61bd59257b1c2b60a137869f25ec153631c378c750c148f8438dea19bad566cf0a13799e33cb357859ad44d9571716ac79b82d53626d5f0d04b88b4db3e72bd0895aaccc7828b52428b916ab23eb3116c721a6389b59abd92d7))
(br 147
(br 107
(k 7 11 0x2d47aa8ca49eaab1ea9f09b6489b91abc2e53e5785ab3d16244b9558b5123415222c56b39246829f64fd6a894daf49f99e143493254514264a8e823264a3262e3246b33c64a6c47cde292a367a256ab32622acc99f89728489292b316671a38d6c7)
(br 99
(k 6 10 0x2acbe2b8d6fb2922d4c928626325f6ad1ea2467da5cab588525fefb126b5448f51eabb0f5378b557a4d9224a9e923a482f95f2b524e3472be505fe932569bb3d42b3)
(k 7 11 0x30c64a0a113457d92b1131f2928faed2eb311f22e828b95aaed669f1058f8bd172f98987cb253615ac90f98285048f4564aed66af256898b52849523ef95685ea845e9f3054d84dcaf11a379871fa2947051494ad46a115a27d722b45ca929ccad420674994647126a2c7d3744ad566cf)))
(br 77
(br 107
(k 7 10 0x28458ad45ebec48c1445cd667865588bd167175091722efb2cce4508912862f2917a86a2e5f848d060a1395063eb327a0de5b9caf56a891661accf868bf4348b91f5aacc45a822fe2e48cbf999f648d1f24619e7ebf159ada466f5aaf5122bc40c5c5a8d644acd9351)
(br 103
(k 7 9 0x1175f26e2f52f230f21f4c37c82457a6f091a7a6e8b5c845d1c458a1a8cdd670512a7c9665e94725e4a0bd50a5d86bf0a89e43cd5c286ae8b598544f228551448975cd5e1a1592b92e890910da47523514bae57a20a91515f2fb)
(br 95
(br 139
(k 7 13 0x892747a8b3a2d442256b6d0f52f5726492e578bd28512284af4ed6c2f4af5c9924e8bd44ccc304a19ca521ea911ea817c839af51213c50a7592571ea2e4f92257a2f52e17a4fd5c3d5025ea8c5e93c5ea5ea248c812943d5025ea8c5997a97b69ac5290264843beeae0b3469bd5e4dd23325eabb)
(k 7 11 0x3ec5e94a3ed021668dafc7c618bd05724d12b35a85d926b37d8869674130c59ad45e8a2a2566fb8fd5c11a51ace820ceb361844af40ae5b2726754512b35a8f912e2d8a133acc7caa2bd7d93f2cc9f9f228d67410b34bb0c2e5f212e51a2566b509711267599f2fb8fd1c598bd1129f338b34b8bb494b525d7216af90899faf447d725da7c3264a618895aacea337))
(k 4 4 0x16abb12e2cd923262eaf))))
(br 175
(k 7 11 0x292894ae0a48592b327c092a5d925ac7c648f55dc5d66af113095abe0a773ed7215c829f67759b3c0f6599bcb5578b39b8ab3ecc31f6bb176af3b864c8457be455af461aae30e6e9f338b932459ad45e966c34b83e5ea48d7aab0f6598d6971563dabc599493b8b9325ea1644a94cb357aee2ebf)
(k 7 12 0x2bccf11f1234fcdcfb67ae445c7a9f68707dd25121b57247cf564a5dfe28282c7d1757957257471425d9473767acc7a942284895195e22e892428bae53e2843ecc32d6928914745d5e30d2e22546c959828d43390979996a890ce4b95eb95e8bd47caf17a193317a8b357c5c558bd51beca2ad5f2bf044a8caba48c957857a0492a2e6d0a38b96b4959867ce44ba243a8d667ae57ad7))))))
(br 96
(br 107
(br 140
(br 144
(k 5 7 0x1450c34cdeb5511f3e8a52744f94a8568d3457a6e99cf4a689bc16b259499d55eabd)
(k 7 12 0x13d139a69469ea9c2167ab508d3f85d4bb0c2167a4e53a368294a12e828f4f3d9350a10b4f162af3ecf41b42869e7d9cd3692c7091a14fa0fe63ad34716227cd7232aab20b13ece69a7a9334bc9e89982d441758739a9af44e4a4a5e9a14a7f9fc4bb3d6747c3f8b34c8cf2654b493b89dc144b93e566ae55ea614e59a66933d1361054e1053e1ac3fafd4b4d428132833f96a28e551f52f3d07f4cc157ad1))
(br 147
(br 94
(k 6 10 0x4b8df598284fa44c77d8af1fcc707f4d96657da64613359112264d751123695acf43ed372b305378b55644a93644da6471d0d1234a116235ad6461fc45a4425c6f45b1c0fe594d912b530e0b39)
(k 7 12 0x2d45ad240ba1754257cf56a16a5d8289fcf59227a3f94eaf0164a19e9fd6b3f91d744f5424f55e1664acf5920a31fd661427f4acf64629c519dc9ea85f7171f627cb311d5a99282a2d0a27cb3146750de4fb0d420b39ea46b50379b6bb050fa1f67ac95789cc1445d5d9eb25eac7067cf4aec752e294857d85267a855a825e3f5d09f9d9eb3d4760ad1))
(br 98
(k 7 10 0xa348c28546fb0a12bd2abf24657453ebb2909d7ace60a2148ea85f62727d9327b22e4ca0d7ec7146579398280f3391472f3bd25f612357c5cfb0836387751a657f0d0a37d894a8e0a0998e834d76524ed1f132f59ca8d7ed1)
(br 133
(k 7 12 0xc72cca12f431c599e67aaf22e639a245cd1418689746f22e7b59afc7a88b2cc57b1e7a2be1ac9050992a726c3dafe2e1a2bf21ac9598bd14e5e8abb24b586acd2e0ff172f43459eb50f58ba1ac9458871a2b31428b0f53dafd8f372721671f9085e96653caf45d1c579bcc98692f638b30e69b10637a9da305)
(br 168
(br 77
(k 7 11 0x28eb310a7a88d34b4490a1a27a7f13c97378d14354b3713d8b89f908774844493ebf86827d6a6b5e8772925e9cc234bd1ecd29768c8c5197e869a20df3d5ebec4fd7a90885688565a26b3c8869a2974491f2f435994731a28687f57642854c8264b59faf41bd230d9cc149e87d90835cf566c9)
(k 7 13 0x6d0bf36acc9e848ce60abd0a50cf1ad2e51c8e7a48e0ad124627cafa586795f23518898289f1dcb35fc349c852c5e7a29aa3ab26f2966e28d2118e1130d4853e5986b5ecf6461e468a8df6294294af3db1c12d4652b4445cd1468deb35f921186bd3444b942791a286a245ea42868429375ea9da2990c7368b9cfd3753d7a2461b3982836a7ab306d5fa7ac70459667d9ec85927f))
(k 6 11 0x21aae96ab30699db44ae82d4d658d2458d757a27f3d27f3917e9ed75a215e42afc44cbe1b230b13b8a52151607f51d25a212e42cbc4fed33d5ebec2bb3d5e83992e42cf5a28684bb465305))))))
(br 95
(br 99
(br 122
(k 6 11 0x8c8fe69ce44e4c9ae9848c90b2927cb1519978c511d62837ae891275f34f034a14d65f44e6ea70f27c992474b34c616474f962c5c359664e61614a48ce58ad1)
(k 7 10 0x16a34eae852166983cd258a9309749a844de1610d49a658a126a169a1c0a148a4d8b13139628ab4288ea15422844de1662c748cc4d26a50935293a28468931aea4c127498ea158a2843693a50cc53969bfc86898a1a8536898a3b5b85a32434498f6a71558ec5d8aaf))
(br 139
(k 7 13 0xc503f976a5629a71d18a69bfc48ca53266254462937491a66f2963a23427d76599366289f69d3469c75fe851a634c4a93b4d039a7d361fd4b0d9884ec85fe0ff69a14699cc978ea844c498a8ab31670d4685ccff0d07f869b43f976b3a88952ce1612a36cc44a4f946d150d4758aaf1662e49894259d4536344b314259c7531858a4c758af5)
(br 104
(k 7 11 0x28cb33fc59bd48698a2cd1d4d90b26c5193ec57acdc5288f8f93fa9457e3e57d76b93fd1a03fcee9a4ee7aa51573588d8fae6320739da944de72f53fd8a771724d8c57a8aaa324ad8aff09faa98a0b942d36331f398850ef3709d0f64fd36b31f2ce4fbfd76244a52142ad4a772aa62a6e8fbd4fea723e3e61a26c8f87747c8f9ae768d5ca3a27452a6dea0b58c86b20aa6c7e4259a35fe97)
(br 89
(k 5 8 0x10d4dc1774546a3aff08d578874d851a6e6e315ff5d12e25d36fb23a4d8977f8932348725d5eb5)
(br 124
(k 6 10 0xaeae42bb47948a79cc4c1a4af244b9369392e5f74d0539f72f1a63598b3749846ae4ee16a8d57d1414b399d85a94f2f4dca38a762ce6270d0d39b9394e84deba6d242a28a19ca754ef5)
(br 134
(k 6 9 0x43a9421d42579bc4bbec4c4af2b8c543a648994a194a1326628ea9c4ed7225ebe137a8aed360a139a9d392658a26e3cc75a69f1322bcfb468529a53908afb2658a29c43ae5a677)
(k 7 9 0x2628d474294fba6829e9b1fa2c644c84d926af29a8e9cd4ec50875c9378eb4c34c734389bcf51d1368588769d753234c8e8d321669c7eba6d136699929d53c8412e8d5ca263149bb4e3a29c977f93114b3b44c4cbfc9b94e9b14e5ca267a84293aa77fc644de3a265ea12e997fb4e429f)))))))
(br 99
(br 89
(k 7 10 0x49d19049ad63a8706149c37cbd42c325e3e4aece64e09d61cbe324655d21693cf592f520a7d9052931d9398a0c37aa744ba734d8cbfc256539869512b37a660a21527465235089ea1a992ba575179ea1592464164439f479498754ccf56aaf)
(br 83
(br 147
(k 7 11 0x119186415223255e7a8d32d4c927264bd4fb5d14206f3fe0b391f3197aa741a672465eabd1ea64850a4450b0cf52b89328461af5324bc1be46978b5679f426e5d4894a15586a13ee9217ab53255f3d246699f695959113692f66e7a833d26284de5296991cdc7fbee931d)
(br 127
(k 5 8 0x1053ec50b144ba9a5154d28a2869a7da143ea5e561acf51f43ea84a4bee7319)
(k 7 12 0x10aa1629a74f2c634e9f4912f53d567d942648972d453d564b96b492863aa5093295424bc2d526cf1420fa36ce52642a96331307d8c9a61a64ece4610fb4dd9e975090b097a5eb3195eb0c0ab192d32f9052558737af85084ece60ac5464a5a7ad3a790b272c51f29ca850529a5354a12141a84a69f5871927ac997bd43160a5a8378a1215072f8c992af)))
(k 7 10 0x2f51934c8c89f69cac61a4f130a6a72ff8c867b0c9ca3aff699294e437a7e4f8ab3fcf4358ff1d93bec414528ab3ec66262321567793d25f61559baadead11a20b12f90e5d24dea13ef515d4e60aaf0cf19eaf458ff4c9de563d4af0b17a95f0505f9baba57532a10af1ea5f459323d5a2ab898910a151bfc50a95f6c5)))
(br 103
(br 83
(k 7 11 0x28b1f28c5e9f286abc4e52f7c97a45bec52d2727b5d1f291485164dc464c6464c595a548b0fa61af546a117a5160a0a54da2e6e24f050fb19958f92f45ec65f6970af31893688449ccaf5e93e1c468cdd2b17b190a59bc2d16b50da49c50b0d1d4a88ecdd1f9086d1f5f22429347e1ad3)
(br 104
(k 7 11 0x44c47d470513e49ca551ad49b9379389dcde4617a5c90a5dcdc8fc9e0a9b0a898a9f049c7482d45769b9bbec47d721cc8b529764864611330d773717221b375da6e0a0fe45a95f67703ea1b374d82e4a5a6c645c9fe3b90d4dc163e1ff1926df697)
(k 7 10 0x5aa7d130c3828f98c84bb0da6771234169e20b0d23aa19b890a847cb4d3211f909f286a5c8fa1a7cb4d869b1f23e50d4c87749c4161b3726e82919414ef2b45b142e4c51f25ea6e6e3fca50ff26d163fa84ee474ff0d33bb0c27a6b4157a9b1457cae52efb)))
(br 87
(k 6 11 0xf99392e8ba6c829927f8972ba414c9a2c9d323262eb3082c7d2e26592a71271fe93c144b86f9388d2644ad1d2725dff191324f52ec959837c9cff1f25ec640da9959b254ec3)
(br 127
(k 7 13 0x11923f0508fd15a25ea2efb18a325054d8f509937c151959a1c5e9056890546566232b32f48cb45f69723e5248caf5f647cbd4b859bd592a720a49e3245c5087f3bc9df617a415a31f25e9092f1ea958a69d49d8fc863223f4517a95ce60ab31424a81fe932f4156620b1f689195ebed2e47ca12f41fc977a9424843fce57b053243d53a28c7f256975ec654ec30ee5e89f242bd4d84baf5f6d3)
(k 7 12 0x9381bd22774d94a5ebec50b0c31536d315614b27214bd7d84acf5922842854afb1464f5eac96192757c436969ed3c5891d4aa14518fe4752a23a5d4fa85a625ca13ec0e64bc86b3050953e44bc84fa4853a1554bc844b8dea35ec6425d2a095484fa86a5d66c921a909f629ad13e5211eabd8c86f28a42d1926e435982992bb12a0eec33d42b35d368f54ea7e4286b4e3ea7)))))))
(br 105
(br 90
(k 7 10 0x7ca7c619fec71267f9864750ecf1274f8af63ab43e55e3e59eb90af638b91229f24e57b1d9e09367ae48287da2887a7abdf2a719e12650a1e7e23aa1246af8b88ba14a130cff4f827d9ec319e8bbfc9ba2f1d5e88521c215459fabc1429391bfd8e122bd0b3d162eaf21a36ae5f2bf)
(br 144
(br 95
(br 127
(k 6 12 0x6125c186ae9f0a130b1c9899e172509852e33c369425c922975e836d9d3e2447963c946784fc7d2ec3176588bb2f57250c5c6393e2ec9d13e6d9899e2ba9ed9e4699)
(k 7 12 0x30c2e450bd64a31d333f13e176910c727d22a109b91a663a4748693253ced72143252629189d7ca9c919234fa65ea143470a14fa1a8161cdc5e8993693a1b4a2a5c5ecc55e254bd125264a7ac9b5722f46d102173252657a4fa5dea15536cc43c89f48b3ca98bda3879555029761c7c07ca746db59768115f23989312863b17))
(k 7 12 0x3d4c356b1c25d5a2bcb909750b0d9f2b0970bb4c825cbb3bae4a161cdd9e9b036a6c4e4bb2e64a619dd5e142bd1922b28c932bd325fead26651e4a5754d2f5feb94b892a64244eec31321b42aa6d4da5d86b967c7c7a98630ca18b8619724c53b474a148cdd9e192c32e42649f5d993311865c8ad48b3e3ea7))
(br 78
(br 99
(k 6 9 0x3d4628a17acac5ebec61837903313e5ea48cf957a9c29e98be5231f33957850cfc53be5ea2848948c34cc44bd144c8f35d0911a57a7ace5febf)
(k 7 10 0xa19498a64a54272958fabc30d318fafc3fd7e3fc40afd423252b1464aa9c4c6724e502bf57c5c1f6977f89cb155e12f191224ba46991868908bb0d123fcf530d2f395faf40eec522e9b20a0c74518b059594d514a38ba9d5e45c45d7a50b0c4e4c5a28952e68148e62af132929311e4a1aebd57ef9))
(br 72
(br 162
(k 7 10 0x1058fabc4aafc49d8a2144d95e61a5c53c9d2acf13e5254e1ff495f840a9d2b18a1773140afd5f17256578f519eaf5694f3d4af15ea4b3d4e0f2ff12956bd436abd7ec70af14e7da0acf5c84c4fb4b9766d1ea2bc935ca357ef9)
(k 7 10 0xcf186bf15e5f8c32bd2767a546297e27cbf5084aa9cbf57c5c6787aa357ef90bf50857a9cf53eb1c6194214f4f578a78f8974dc57c5c6195e7727c98a76aca557e63c342bc61b3e562bc6b15e58946773d63e117a7a3eaf24a828c3a68c39bb3d3659cc71fea7c5ca7959619eb3722e98a76284997acfd7ebd))
(k 6 12 0xaf2fc578b92bca34ab3c5898a2bc589424092aff5f82fabc815cc5c62be445d5e22eaf06f4aafccf5cc342bccf5c8ff2bc99849a5d46b95faf42f57e19ea70f6bf5783ea85eac7)))))
(br 90
(br 147
(k 7 11 0x499f4ad14a5682ba2c6b1f24754a7f50bec679457c8ab1aca10d14b8a2d259e7ca4d2205da4cf51d0ba588d135a4c9ea3aa152857646b157a9c4391d29268cf54a0ff13112871f29286b68a95262b467b0c7ca927d25ea4c745267aa55082ccf51929c9ea33130f243cad5eb308b29c7d14e3face7a0a544d263a4fca530cb3508649433f0a73dc8c2667ab35788ca853f48c9fa257ad7)
(br 133
(k 5 7 0x2ae4bccf6194b21d5eb313f4389f9ecb357afc5993d5097a14a50acd7e2fc52e7a5facd5ed7)
(k 7 12 0x57a9c43986578c9225feb3142fb1425e9265290e57afc5995e5e80f705a7a7a5fabcbd3092e2fcc917e8942b5c508cf3e85392650cf54a25eb35787da844e59e57acd8629cb33449d15ead14268852afcabace433d14e5faf5fe0fa1fca755d4b3d13a25c3eacc61a967aa10a52ce7aaf2729087d4baf5af19)))
(br 144
(k 7 11 0x1e43c94264ab4d120a50992a7142344ad64acc2f90e8e864a155e3e5eabf142284f2284bf4c87d27592d70af15ec95990d474091a298539adabd7e13d57b24132af2f5173d84a9327b59afdaf0b11335c68bfe7a0bb7facc5894ad73e859b0d13142ff12f3fd2ef556858b5c6b9ff3d2f50a17e508f92ce5ef51ea579239ba5ed70b3619a22569728f3992bfd3b19)
(br 78
(br 156
(k 7 10 0x579eaa72e68c9eab31fe2cd5e465eaa12262cc836b841b5c284de4c94ebf578af28457afc418692d986d75e8d1285190b33e543051423e4de539a2bf7a9fc489ae2fc5097ed75e824d22bf1022fdf2a15782060a832ac538a53e5a2bf0a77ca85eac5)
(br 168
(k 7 12 0x9f9315fb5c59893acd02ff17e689f2294ff232c31665f9a2d74b8d7142a712e3c91d50ace4e3ecbf5dd5c6288328451b254e20a56cf250c8d661e41fcf20ff232cd3305464c96b8853e41fe475d5fabc20cfb628972bc50b0d4e2bc8cbfd7e285191234197e99225aebd0d13c8d1285127c8ff564bd204539665fbe632f5)
(k 7 9 0x2cc7c8d162afc8297e3e632294bf35d921f3190d18cafcc93088cacc529ae711f2c53ca143e4d72ce0a3e6320f962d3d7e20ca7216bf0fa85a32d764abc629f25652931462be57e2fcd72cd273e60a1fe8914e5fbe632f5)))
(br 72
(k 7 11 0xd110b498f97aa9c85b5c1267acdcd7858176a5a4902ad0f26d62afc53855c9cc542bec6b8d725ccf03b9f54ef9938f90f97aafcd785c143ed4e2f54229dae3ec82a9c5797ad70ba5eafc344d7284f53e8d75ec9cfe1867aa847a9a250a0ad715e4ddea4dc97a8e9baadaebf858af0d70f6f557a0cfb2844993f14e30d355e29cd17a8d7284af0da932961a0f6d73d5135eafd8b39)
(k 7 13 0x2ed3252accd7284598b12cd562cc59b5e0a7d8ae95d599f5421aebd14e6b97e990a5358ab4397ea1a89fc0a17dbfcaf1665256250b5c2a6ff51df6a53467a1ae7dd24b1053d24faa114ad1a687f9f44494e264b13eb5d7b191ea578a13d4af598f52bd7e142b31624c94252aac2cd4255abc6893252942bf6bc2c7d97e2acfb3e8ab28450afd5e284af2fc232832ad626d0b17d9562ad5e2657e7b6b9eac5))))))))
(br 144
(br 105
(br 95
(br 127
(br 139
(k 6 9 0x579427b05552ebd20e4ba86966b13a3c8e69c91f2848fa54aaaf52e9b066a060e98a3e13a8735b2c4c52a4c49f6589712e81119a9a7e3ebb)
(br 153
(k 6 11 0x13725c28ca124cb13d84f186974d84990e6120e43a6576950ce48cb58384c9ad2ebd04ccc459286ae25e3e24448aed230f55da5cc19ba7cad8d6c7)
(k 7 13 0x1726d9899f67122254bd2c44b99aa112a3bce4d225d073c836af430a55731f0bb30a7233430ce57a33cbb8693f370bb4f8c133e7612e9f2769c996304974fd763e26c6b13ebb2b61b479184bb4a8bb4f95b126cb63d7646990a14b89c9ad7a8693e0e66692e4fd6e3ec30285733b678a119e995e91f48d3e28450a4d8eb5)))
(br 139
(k 7 12 0x103552461875540a8440c7c5cc942ec668814d697075785d8d6b91225546b40b35965ed0b0912e4c1b1cd485972669bc4fd5e1ec9704d1ad766d5c99a818fd1414b83abcbd0b940b2eaa0e70725c4b9733550c740c3aaa6a5cd029733440a8e8fce6160992c4da3e53a66abc27502a10913593a3e4993faf5362344c8975c9b4cd0af4ca75961325ca6b1f08d2750e1726d4db2c47c46b2d0291abd7731)
(br 143
(br 102
(k 5 10 0x999bc4fb0cb506961830cd2bd27eb249a84c1126235333796ab91058392e19ea15558641d6a81)
(k 7 11 0x5884fd75326d2744caf43b8bb368a72644a97a914b82454e97a289d1326d132bd98abc379322d4a7868414c33f266929b57ab907304b4c926bb5693a2767913249aeeba1769d1cc9b4f8b909f4ba73332769c825ced2e995ebd41726d98827d5a7913eb513e5ea459e1e49d2f456656738382457a4fcd49592c4d4f5217555e93e86a052ec3))
(br 131
(k 7 13 0x1b5324e95d2574b5aabc2baaf14eb936891abca14ecc49589d50b0c2e42bcb991a64da1cc53c8d3af533429e3a5c88ed544c9868f0b917691a64da4ecc45cb355e0995dcc44cc995da3dea274f507353c741ce56c3186cd50a545396a508a16585692b48d3b5d09d988b58ed2d5e2b49d7ab1c1857226c50bd436ae64a0e23591e911064792eb926c30abd325a8b513a97618a12e59abd)
(k 6 12 0x19b2b0875a843a6439ad44e8e6274c25aabcf563cfc868f921a976199a1870d0a1a599ab58e835a6434aec09e998ea6c8e95d15d36976a72d6761857ab913b2ec9b4c8bb53bd45ab364737)))))
(br 83
(br 143
(k 7 15 0x1dd2b36a5592c31454ecdab911e5d85d8c350ce49909b4ab253a2ecb104d6ba39a549f618ad3d576992e44ab24db310cb579865d84e922c30c364aed2b0715a26457ac4b93696acf036b0d2a86886a6eaa1229f0f54fa5576c1)
(br 103
(k 7 11 0xae9b5eb2b0b99d83b8dac14d8b905d24e971d04bc7542f595cdc49942305ea09b6088b5ca4ca12be864c48ea845c8a15aa3c368b9468931a55b6b95c9c47582618938b58eb0445ae5260b5a5c7405d35b1c1acba63488b945c9d422866d57850ae4ad1b4284ba36b05eb07)
(k 7 11 0x30cf51823d4cb478a13d4cb4f93148c468da284c92d53af957c9c64837aed221f51d6088ea7d4247448e4e9f658919234e8649cd2336aec91864a746d989457cb2d5f1719648ca132e3a2edea24ccb09560972f51261adea245966337827586a117663bd51e262a2b2cbb16a12ba2ad4fa1924f2ed3a196959f45360b3116a4cd54daf90e65087385891a64915da5424d6a65891568cb4eb1d5f07)))
(br 101
(br 127
(k 7 12 0x2eece8fc945cc5c8b91736cfc8fa2e1a4c91274f8ee5698e9945d3a4948fa4e9913e579771736cc4b389f24eb39dcc74c92731d6a1acbb8bc8c0a14e99ab10a18c932b5126b9458cd296bb5783c932ad2d4b107f4c93aaf07d5aa4d8f07)
(k 7 11 0x12e9f09fa6502232b3cce47271762c4bb8e8b1122bb93840aec91ac59a1bc98c8c9f89d15a6998832942698e866aed6747e8a81262f957c5c5d95a1773f47d722444893f66a849927eb95e8bb1a45da971d232b5a97450c2668992628d5dbe55f0722e2d5170ff074884fa464e2f43fab5ea41c488913e91d0fb275aac48ba0e0d24ccc5072672393a755ec7))
(br 92
(br 103
(br 90
(k 3 4 0x4090745a848fa0eaf)
(k 7 10 0x49c49d420ff3bc35373711d51d275081e47f5749d372b17a2548d2f4cd50c1c1163bb067a568479b57a12a46b0495a6e83a3e6daea64514a14592a20a6120a5d12e4d8f57a0d2185221a51abd10750a2c1be3e83a559a10d9ba568fa5c2f60e8684cd563e9b20e235558fa1aaf36c9417b274792b1770749c4a922234f22355536c7d362f4838ee950ee4a916c11e43497a1dc9b0f2408ef2b2ea5d42c3))
(br 87
(k 7 12 0x7b24c91aec9fa6c9892e19ab57ccacff0ae5dc5c66a2e2f4f61033f22e4cac43b840a6e2ebb3684a94d86ccc3bc945e99a0de9b5dc5d2f1f12e1d59a5d8408de95308309ecbb9187cc142eed6ae9b5321b449922309651ccb11febb3699a950b13699abd9288e984369cc4db343992e26d9ab128629936bb8b849a056b07)
(k 7 12 0x7a8b149c9b5e840b349350cfc5d80eec3afa2ebb4a97b1f03999a9b2ac930c34fd2a45aedea244cd5e892aec5db0cbd8fa3c08b3588b5db053683845a6c7b08c9ea6b518bd13d366d2767aaec98c7c22c934d88b5dc1d1e4ec3c8da8b031af6b66b1ea2657a116f55da3c5e9428688b359769b116498f55dc1c4d9170c6494ef5b3588ba6c61a2e955dc7d2eff)))
(br 86
(br 131
(k 7 12 0x559023488b4caec8f8bb7a942c309d618c366b245d8c3264bb48af48b9166681a4deff335921fe990ff92a2e4ca457a971222f4bb4c96a1dc3ba4411f272ed22bd61b3c3c992516965d89b6683691927a657a0c2bb0775db0c36a652aaf0995e9421bc8f33e4e1ac1ad428b7f81ae4e8f3fc93b3d860fa458812ad42797a8a116a19e7730a643d96a9d09930a455ec7)
(br 103
(k 7 11 0x9128519093a3c8fa4e9f3c89b0414d28f93cad3708e2b8bb1ccef1f48b0c159618c33fd8e27e4ea13cad4575363d491a6e4e3fc910bb4793ec324e08e6d5da6e6e52c7a95e970f24651f27958bb2bc770bb23522bd07940a7c61ad63e99)
(k 7 12 0x66a6c66c7c3d9235d8b51dc49a7d363253119297958b532464b34bb8b85d95d49cbb4c9926d24e8b8bb3b9ec2be8baed224c992978fabc348c32ecf248cb54c8a11dd922d4c316a3ca6ccd4f848932bd14245ceec94b8bb1865d8479cc9f2ed3249c6d64cc4244995e81e4cd92a2e956491726576978fbfc9392730cf59b93f49c7aa5e56c7)))
(k 7 13 0x2bc3e50733c911f219f1f4f9b532bb0af33c6910583be52241ccf20e3988cb3e4e49d075d9b532bd1864c9561328fa8cbd23e8e97a9f7f8c32ba938ae9b5761957a9967b044ac83aad8e19e83a2c7f99e996086693e5f3048fa5c9ba56c724a12e694cb3c3085d17c4b26c35bfd2e06b7fa5d9a23c45b3df225d33075e8cf3fc3359e06367af52f1f15e13aaf3989d4b88f13745b3d2966c1d86a1))))))
(br 99
(br 140
(br 78
(br 122
(k 5 9 0x256a5a843e696830b3ada56970feab1821137fa84c73912e1c459609f29f116cb)
(br 101
(k 6 8 0x41e8a41d2393abc14e690d3075086959bfc508d212e6924f45388832844ca5caad717e1febf3194d1178984ba3e4e7fcf4e2a5)
(k 7 11 0x25ec329695bfc539664f4143398bd362649c53cbd8627ad1284689430714235976bf27a5dacdfe2670b6bd5c13e712858607b306967115450956696baf4958d73d956157174cd0a35c41cb39e82cca752cf4c2b522e29dfe2cf354f5af23a58d710b2ae2f133fc899fe639c859a8b170f659c952b2ae4eaf)))
(br 94
(k 6 8 0x3fc5fabc29c7d588a72167d4cb5c2fcd74c94244cff2267fc1cf9162d73ead420e262bc4ab0c939fe899f4f553899216a11425a9f5aec1)
(br 86
(k 7 11 0x29639976c305f93ea5898cf6192b20e95a2dfea11275284cacc52a85fecb2166588bc4cff5169641cb324acb9394b67abc22d625292f49cc345d6652d9e4951711e65ccdf2f527a33d867f8ff6583099f354f4838b367d155eb5)
(br 158
(br 62
(k 6 10 0x5aacc60a9c50b0c2d4c15389f68c4c4994a5887f509172acb14288b216a15a86b2167f60b5c2ed662cc59b450a2cc68a4c45a856aff296858935a8a5c5d330ab58ad5ae2d45aa2c5ac2d4eaf)
(k 7 9 0x52e2e2ee2624c6b2edfebf15e0bea17f8478ff50c5cd10ff50932b552b2c2c4c14ccd142865a64a15a8c106b8ba668552b5c689861e4b530434a85ae0f2b12d4a1142cb7f868a4c5994e325a285216898ab9388b7fa84508ff5a8b13cb2d4a5d))
(k 5 7 0x24caf294495aeb11ae3fd86a10a789853a85fe2c5ae2c5a285186284af898a77f91742daec1)))))
(br 133
(br 100
(k 7 15 0x4fc4e90a10abf4fe260c12754e57d673d2b64ea515a27542c30b34296a57d8209559962528a16087d4cd173450a1f56b5f2fe7a1625994a60a4e1a4eb5c57d664bd3f25ed72fd2635d070fe45a7eb322e99afd42cd16a2ccd7428a59074f56aa704f838c109e852d67ad73e8294b5a3b5e1a4e86120e59c9c1674530a4f5f1664788f29d6a4ed2d5a35c49afc2851649acd9aaf)
(br 130
(k 7 11 0xd18394921d7e59cfc6593f958a14bd331673f1674b83abc5252f4ce0ec3094a860e256a15989fa857e1432f65b34ac9a233c47abd4e2f437abc1bd5ead3447c93f1ceb2a183895a84a5a56af59820e7f50b3441d4241d32af65c9c9c8bd336625244e9e4f9204264f9929a293978cb2f45395e650f92be4a1670d274bd4c9dc4c96abf3468ed7)
(br 95
(k 7 12 0x2848b8d12d51716b074891743c745e942cd1a214a51966a18b829556a116a9383c4c4c8a5868915089944d4620e650c186ad5264c4f616a7b59abc142917c94a598a12ca6549886a644c96aaf15f173d87c932935eb5c4fe3a1421656a3cc749d5291d23a86a148ead4bd098cbd3f9c9969d5786515e428af5a9ec4e96abd6b85ea859b55)
(k 6 10 0x10722641cf9579a28f20e20e9323aa152a2641c8399f1357a9c5299a1a32744ccd4992724ecd30d13508b5c4c4cab43c9327cc1d5eb30f24c830d4a609673d41d425e83d98259cf43c9354cc1d5ed7))))
(br 147
(br 100
(k 7 10 0x7facca70fe55b5ca10b5a5a564ad4e48c55c1daeaf14b5983ea2d4e5d8a715eb315ed73fcf42bd4e22c7b14253955ae9d10a4988b24c7f508692d4a15781ed5e599fcab6bb341567f2754229c2ccaa538ff4b4ad5ead)
(br 130
(br 101
(k 5 7 0x274b5344988af99a529ca844e925569e43fd3a2f51d13a3c9f64628aff29629e8aaf83a6299)
(k 7 14 0x3447cbd41f267a45163d53a1f2f530d82a72aa22caf3e8af3d53a2657a23c6b49417637956917c8af4ccc55a2ac7ac74ad68857c6f33e6e9f8993e6968b15e9f8feab50c1c334a73fd42334ad2ba929255ad2d5e13aa71393cc94d17aaccaa8f99b84e97a9917af99289f4fc92abd56d718257856d64f22bc9d4c8d1284790c15396559a64ab2b))
(br 90
(br 101
(k 6 9 0x11d2c8f2a511e2655eb30999e8e25d88f498ff3f0f23fd33070f63c8d7318994a53d388591422467a7914256a64ff23)
(k 7 12 0x23a66accd734411660c747d538689f4cd59a4cbd15a26af919e4f89137ca60e95a842855a2f51e2849327a5699aaf598a12f4af538ad29cb335d5629cb35dc8c1fd1e3e4d62462660e7ca3d5e1ac8f6891d14ac109eaf0c14994257ca54e2947d3343454a344fa66a4c9f982978ad3359e3fa841eccf24cf22b51d4c9f21f456a649e126993e53aaf59820e7f45a84bd0f65993383abdaf4b))
(br 145
(k 7 12 0x18245a9c53a6668b5c66acca19a253966bb17a5694e2742955a794c8a568b2c5e95a2ccd74e84fa9c3cacc4cb2e7a24ccb688bd29cb314e274ad1e532cb3faac59a2e22eb315b1319e99c1c4a4f99e87f94f3d5995d154cd274274bd539a60e1433c99a7f56dad1633453a7489966539fd560459a59a4ea0424ca7319f4669294e9c4244ff9e95a790ae95d839f499ab4f21a533669fd96a1)
(k 7 11 0x68cfc1f29d305ea9f17a27452b05ea194795687729da2599fc2755a7a83faac305320de6793e8b838a77adae522644fa97070913c93b251f24fcc1239290d64994ef933cba1e4c14fdae6a13f33cb5c1d160f28b2ac6b60a7e3aa1)))))
(br 154
(br 100
(k 5 6 0x7345c52e0eaf20ec316a2967f3e93ad71263594f13)
(br 145
(k 7 13 0x7c8a14cabc50883abcf22f4b1b2c5f9962deab9fe0eaf4cc7409d37a655d17a22cab579845db3ede2f49f0a13faac5eaee6e156af2decb09f2bcbf5384ccf4ad2fcfea18b85ead4bca84ab2eccb9fc4c6894e2ed7e132bb5982f2a789a2d422d4a165bfc5a84cad4f62f477558a12d596d7)
(br 155
(k 7 11 0x991e49f0d17a9fc2657a21d1335d3ebf1074a4f97a9176b83e4c26b296a708b83b3d861ac9329cbf22e4c94e7f14ecf13a4fc5e9fc9f4587f559843f99e3e54e8589a84286263e861a26a13c850c4cd74c850c4df2b5)
(k 7 10 0x4f4838af44d664f596791139e9664f5ae226cb071284fed783844d66af1fecb56a642b626f902d4fe991763f9e63a2657a1a2f50e2ff19699196694e9070f24c498bfcd74cd447a9af251324762e1e455a660e1fc3f90749ad42a9823fa6483a9e26a115e6b8ad274b589be696bf))))
(br 161
(br 56
(k 6 9 0xf543417a8b7a8ad86a842cd86669ae4dd2989ad4578f9669ae15acb0b7a9e0e19a7f56a2c9f99e116af32e7ab513db78ad9faae2723)
(k 7 11 0x619dc3e95abd3d409986c4d5a27e0e7aa84839a24988b5097a15ecd30c8bb5c94c4c688794fcc215e4cc5e7a8399f1da5ad414e738e8cb2847366850cc43c8ad32d331d578a72b42b55619aad45a84cb8989ead45a9eccb6bc8c428b36698622e3dacca719b075788b1edaec9))
(br 100
(k 5 7 0x45d9abf19b3713a578d12cca17f8af2cc57ab455a859b0719a27450b347f9f696d7)
(k 7 12 0x12268aac17691539a2bf09d6090d35d2305156459963995b4dcc21973345d9aa11565245997e55bd6966587aab232dfea13087b2accb4b865ad4619eaad5d9e41eb175f8cd659236b855bd66e09165b342d59aaf196d71175f856cce0af583be45390520ad12b4a18390d16a9195783c7455a96af5f8bf16a1c57f4b1428b6b8ff17e4ce0b0711d578a12d5fe27ab56bc8d9699)))))))
(br 100
(br 107
(k 7 10 0x45abc3eacc59ad459916a12662cc8b57d0c2d5461fd3b599253d8c10feb3125b28652387f5aabd1655c9c3f83b87f9eacd162768fc94b54cd2e18d171dc49acc3e9423b8a5304ca8b57c2c5781fc9359c9c2cc7b3eabe4a1f4850593aabc8b5a8a4c9c278caaf8b845d5e8115660a5457a2e669b)
(k 7 10 0xafa5e3e2d48f59aec1074b93d41ea2bb1075dc9d66ff08fc5cee839072be91c5d3627452d1f271fd862347f1fe23e4be0e8d2964a4f49b8baed66af06093a1646557c5d7647d2530c55d2e5d8ab8ca8157c5d36145556ae1955e9b15e61be4468ff8b986b3a8883aec59abd3310757b0c4fe3e57c5e16bf))
(br 95
(br 133
(k 6 8 0x13f16aaf1334fc409ed5ea10a325e7e4cc30c5cb557ae461a5e2d68e5d8a11435b59e7e2f6670512530cb59d8a322e5a98697509252d51724a204a18b8b93e56a7b578618d2a13e457ae57b4b)
(k 7 11 0x304f92e4609f219635ad572971f25c8f92e49194aab32e2eaf0af8b892a2e7ccc43e4ee9d4887f8f92ccdf176086f18257c5cb55caec275764fcaf50982182bb18245d02af2c8af0912062ebb7c84993f3051a40aec5a8812ee2eaf5ca6c2ee2e28caf61ab217b3330c50c5cfe122c311a1fcbb488bb2ae3dabd03177c865ad449abc27caf8b86b5aaec45d7a244b57c8bb0af37ccc2bd771740a6d7351))
(br 130
(br 107
(k 6 9 0x42c1bc9d609224a5075086f24ccf287075cc9c20e692b2b30d2af5083b9023ec9cff5885528caf19e83a2c4588124d5f0b5cc945c850ca4b98384596536b5)
(br 103
(k 7 11 0x22cc31395e95e20d072bd162bd86a10d22bc9130df2ad16224e5aa8c253073d64e8b0ff1872b34abd42b313f4b84fa3576136810a68d579374ad072ae7a95e83d0c7a895a85662baa183c9c83c2c95a6e2be0e2bc37c964e9b4584bc2c50a3f2720e1d48d59abd6ab9)
(k 7 9 0x49c4a5425ca5c938912852ec31622cd8232d021028b23c46a7d72bb172285862ec9c841d2e8d5cc9d6613950883a2d732765bfc24ea1598b51fe48c95ace4e2cd2983a848392993ac59627c48e4e8b107858814d8cb2cc65bfc37c7c458fb0746aed72af)))
(br 90
(k 7 11 0x678a527acf6b8af49d3e27cd724ecf0feaf59a8410745c9d9e24e83b3d5e24e83893c8d62af658b30a3939234dcfc2cd0733d428b14a4f9622173d41d0227c0f67f9ea8458a6e46af6b96441d96f90ff1968fc1d766b89711abb09347d7620ea145c9d9e24685b5c2cd1a25683accd7a5b3d5eb9)
(br 145
(k 7 9 0x8d2841a542cb3fc1427f578ab1728d5dc1c0531655e8d5c927129599722532b57c1d42cf04da5c8d8385785cc9d3f0765855c9c5e9625586095e9f50a6daf33060a35661f2975e89b10746acd5e136971728d7a8509769f0b993a5c15727508a12e51aaf6589b12713a9b57827c7aa055e7b0599ca529b3fa85af17)
(k 6 9 0x12e3f8b95dc1c4db5c25c7f8384b8ff277f83053e599fc9e9eb272668ba6dae1729728cc327e1a4b94a51d93a2d9ea1))))))))
(br 102
(br 99
(br 80
(br 156
(k 6 9 0x91b2c23d62fb1f62d437aac2ce0a576468b292fb8985295659bee2e7f2266ba561fccf4fe6e13daf8b3ae9fcb2cfdf70b)
(br 164
(k 7 9 0x3fb2ca08ab0935ab2c1feba8b918571ac559667f7dc4c6b8972959652d66648cb9188b25c31a3c348c68914a6b14a559667f7dc5c599960b28b2d67e578931a4559961a51723ae923a88571ac5994aa89fdf71d)
(br 148
(k 6 8 0x4769682a6f572d63c9934125422cab25dae33c91abd662cc9711e498ff2365827e6e91a2ccb2ae0f5d)
(br 100
(k 6 9 0x1eaaecc48983ecd74598c6b9562bd667f8b88b4bcae9fc7dcfcaf85cf457844accae2ccab3f86f1667f2be162ae0f25)
(k 7 12 0x1971d0df310871bd66618631a46f45cf4859167d88bab8fb2d5963ec7db2e4a274cb8ea049f8c34e88bcf43fc947dc7516bd057d76467d8b32ac4595665c8c3f8aefb8b8fb85923838fb42c7fc1e4a26eb34ac59bee3a7915d3ee16224cf2bd0792925828575166b96616ab3959f757091a2cfb34b2e3b59)))))
(br 101
(k 7 10 0x45c4e4fa48d170513a4fd260e34148aac1e54a1e55a4fc48cf21667ea49fd5623c4eaac9e93a5291e795888b14a7917a9744bec4994a22c91a0e794884789e954544aa8b40847c8c9ea3afba4a94204932a849902539fa5d12b5)
(br 107
(k 6 9 0x166488915e87d58c145197afb1ea126f93e9623d4b138aac11689a48895e95eb516628cb32ae9244d0b499071173facc4b8f29fac5ea2d452d1ea52755ec9)
(k 7 11 0x16a44d070fe8f64abc505f24c5073e5564c51341c3fa3d92f51f6282f58296a0529e692fb14952926b54489313992a2e971493faac07f8e9e692fb5893d0135763fa167b49095ae93d2256a92a4c928a323e2e1e56945885a5c89a163fa2d5a27e6f1fd2af51235194a256b549abd92b3))))
(br 124
(br 107
(k 7 11 0x2cca30932d87d3d936af25cf50579268d5caac5595e7a91728c22cde45cfeb30f545936ab0de44d161468d1fc4ea6e2e0934693a5b2467f3eabe7ac917a1273d2e5462e4bd55bec1fd665c8b9578af0915e9722e55f413e826d5f4f1665597a1f55f13458262655ca8c5eaadf705)
(k 7 11 0x91accf50f511e98c15165a856c15860f547ae5a707047b255a41c838a0a3423481a0b26265063ebb5c88b9ea8d081a0987050852368261b24b559abc0faaf22d720af37d043c95ec35683f9466f22cc3599a62bd4151457ab447caf82acd6acf))
(br 139
(br 107
(k 7 10 0x17e7e59d1c6593632d1214645d1c1ee964d9fe7e296a126c102a12f4fe8959ad4156a32d533578a30815097a9b05b50accfe2f42bcde954c455d2457957297ac8c224b152852ad4b10debd4d9564742dd2546fb0b33f9461fc1833d7da8c60a6caba48b32acb9a2c1bd2359a6d5e15e60a6ca315e518a12d2a5d04feb32adeac9)
(k 7 10 0x35ae52e285865dbec4b8c95d9492924f57abb1fdf6b30fb5d9a614544becb52ed1ecb05e96ab33d57612e55c8d9624615a8148e6628a910ee81081a2a2576cb69a7c4c5a62e4a1898bb478a7b244c52332572d34d85ab25660a558ad428b3f2725ccc502d32665a8b97ac8d96af))
(br 94
(br 92
(k 6 8 0x27c9720a20e6f4588b9fb5c4952e0be35a452325626d230545b3c8392e1073ecad5e23c41d1d45a6d9ed3)
(br 68
(k 7 10 0x415865aacc48cb54bb2c6591ed309730cb511d4bbed663ec8ead469a7d96ff0d320e8b508a10feb559b3c4b88e8ff4113665ccc85a3a8b50837a7f412828b8293f7d84b93f4d89b25d66671698ea2d6ad7)
(k 7 9 0x414cb35c34e0e9e84792ecb8ea84458a12d46b95e4892360c4e7a1428b30c509aefb067c8ed2b58ed246783e916cf50861b041bc8b1fd9ea1599236590b162ab48c0ff3f3e89fa85170513f33d421373f58ad5af39)))
(br 89
(br 164
(k 6 10 0x2ac67a84c91560b66f22c3fad31d50993410ff2bccf50992c3192142d709364abc33cc991c1e7a19e1fd5e79164679ae898ead41e4a13063afb)
(k 7 12 0x48cac95e6b8a1679ff0532432c5c86f67992f58985d996972ac325766f8f93747e3b411563fc932847f99e894e4b98285dc1d93253ec41c83c7d0a33d2611627a8b67d7d4241c3fb5d962275f2be56b3c83936b924a9eb255eb504bd660a2e56a6488728c8fa5dfe2e4b516ac95795723aa302dae55e285170511daca7251449a2d12296af5cad59f2b))
(k 6 10 0x4bbfcd3049ae5a6af0ad126b969b3c47424d715cad41e55a1164da044ba4d730567825d12102af25d73056589c905acc7da69f))))))
(br 96
(k 7 11 0xbd1f62857aff1f63ed8a2f5174da7c5c97a0912d516a18388fae4f527cf920a51af536cf20e27c4fc75f647455c1c51bed8ac719e8fa3a1264e542cf31831c748fcd53e4f535324429bc0de9ac750a175429f8b895232a34141dcf53793e122a12327d67cf5f20ee49885b3c9f50cf41b527050a1948b512aa1a4c7433d42c3063139b5b3e168ebd58ea7)
(br 90
(k 7 9 0x102cb14265a9caf11f56a4611995a9d9e9f2f423c6b10547abd5a2530712650b3c24d62af538874749315f0b07d23d5f231fe2647b57c1d96c7050b3c4388d8293683abd7201f68a8157a8c28a41eba7d4984da567d57c154ef9)
(br 78
(br 99
(k 6 8 0x8f41c5ebec3d49ca457a4ac4aa0b0757b1441d5e23c94913077aab441c893e5ea4ad5ea71fe48891a0eaf3c885cc44d512ab4381f6baaf8293115f0726291ce562cb)
(k 7 9 0x41caf0bb538996293565a7c508c518a9b26291a9d5e176ff0f21f562af1121f4f23fd2358a7d97170992248bc65fe5784d996ff09562abe72bd05ea3e0e18af553823c859de561023bc154583b14165762442ed03454a87d3160a51a9d5ef9))
(br 72
(br 162
(k 7 9 0x2e462a9c5c98aaf034b0d5a2bd72cf0a36296209353b3e3a9f1f62ed3e0de4fcc54e18a9b262a75783cabc58a7d971720a23b3742d62216b165885abc32e16b11623c9f42be0f1d6289fc2c4a61682bd429ccf95a16af10b3cb2d5ac706b28c1f55f055388f20aa710b4154ecf0faa7abd72f9)
(k 6 10 0x63a847a9429520a8b9f21969f196c75585798f3f48c7ab3c27ec733e161f653a862f3d4a9f49ea0a8d08f19e9b518cb5884dd1f0b26a505eb1f4a88f26e0abd))
(k 6 9 0xb127c51a54f923429d7615e509631765826c815794f175ccf44c942588b123255a867ac7097146af33d72bd))))))))))))
(br 124
(br 123
(br 107
(br 130
(br 146
(k 7 11 0x3155e810c55190b63a8485850a75861f4a127431d430b5f850a757a9118e20e5f94663a853a1429d0e26f15a3887120e4da853abd2861d438a7536184970de49c0e16bf29639a0640c1bd5a68d2e16c748cb45795a5e8da184a69d5222f4bf0e22b58727049e8e6924542285865fa6c978ad30cbd2fe762fe8611ebfa3c2d3b21)
(br 143
(br 102
(k 5 6 0x93ae4a88ab488b9a09f426e1a4c4488cb3fd455a3f57299)
(k 7 11 0xd13241429b2e92764b0cb9142c51723154e1725d0a49dd42244855cb258626e4aafc4ae7ab968bf432479508712f4c948864cf453ab448ae4a0b162a506422e4c912b5ca64325219d8971be56a77eabc30e422849145461bf67a30cfd9887ecf54124f3162a740f64d8a78a8a77ecf5420af29ce3518689906f93a2aa7629273148d12b53986fd5c8539273154629d375d08d5189753d4425d4e5cbf5a2c1))
(br 134
(k 5 7 0x3042459a60d446085c922cd14ec149c2c42e5a52d396089cc2d9b2b)
(k 7 12 0x584629295cb0462850b153a1431517321578fd1faa127a24c817eae4c560a9c7e982668a13167218a9d081629723f542af3062b4f50405b9ea8b2360b447e859522b966850b0ccd06f7eabe4e2e493b0e420bf96b46473115a3355612b3d4c55e5157222cd10cd56972579bc2e5224e8d160a4e5218266a6c63aac5cd742769f60b4646262a124ead2e64307))))
(br 100
(br 134
(k 7 11 0x5794e2aca92bd9a42ca93167234454d0454d5c4e54f3b282cb182a0abdfb2b0c52a67224cab668a92049ca6e910af3e98653b044ba72d17ec7c29d5204b9264d0fe959d4e2a9a083aaa430d525595e4ad4e7115653a25220bf469faa368cb42bea723ec3489821565388b1dd5e2a5972f1221dd4628c7754c7e8315)
(br 138
(k 6 7 0x4ac53a348fa56fd19aad1418fa56b9051b0d418f8a795b145c857c4d161175f25e48d5f2b0af31c7d4e49c28cee31c7d873d)
(br 137
(k 7 10 0x2a4a313a549356686f7eaac2743dbf542518628c750bf556bf13d24efd509724e4fd62abca28af9c93d9084f64e1be56af47dfaa7028e731f9a89d1524ece6620bf7ea84b92b4859fa49e833d90b0c4e8a70934e84ecd546bf9c8a712b5fa8dfad1)
(k 7 12 0xad20c314ad3dabca30ad3155ecb0f665b0e6a17ea12b456b0cd196c7c5499a344c39695e4cc4e89d2a55aa70fe5fb0e422ad214b6570b1515499a0c554552608ab66c7c304cd3e9a3239a8142af152ab8f9bc8fb0c5f898a755ad19682bcab3ecf4b915e49ca9559973310b4e84ea54ad54b0e4307))))
(br 95
(br 133
(k 7 12 0x3f4c733430d3a66913948a10ee8181ad4a50a4cab63a4415e8324d02489a22ac1f58e81a0e9350a764b4b18e4e65609d68a4c9c9faa140e522ad3917a2867281a764b372d61c4c727424cab294e22952a2ac9356a44318934e83c9229363a864a143254c58629449820c932552a75a32d)
(br 137
(br 85
(k 6 8 0x123254c4a509d4c9422bca124d2222a911428fa74cd38cd4508c72862ac515d9a98607d50cd49b9bc98a4e82fd)
(k 7 11 0x2946099a3458e931a2304c28a98aa30d17e939454c51a2fd51cac09d50cd450bf52651893142c72444089ad2d269d28e4a0fd49b044d4fd49a74629faa368862a8d865b27290862d062a26461a8495b45fa284910fd489153f543412427ea655e18aa31faa107ea84c5aea649c846ced1f528aecd4fd50b45825059a7b))
(br 138
(k 6 9 0x13a38cac20d0d292a113a51b1446ae63f4105c93b418fb0c0f252a44d6143235589d17a911224ea853624271284c7a184dabc4e94663a858b25)
(br 134
(k 6 9 0x141499414dceccd4b44dd2d48891345fa3444d89b68cdcb5d05822645ed374166c7c26d22277372e4628b93451b6d6089b668af15f41131296c14a9723066e99049db5465cb45fb2b)
(k 7 10 0x919a89b13b359da57250ad9a88d1233528e561a29d334c11a24b67a9127b2113209d2466b5b6192d68a8d371f2ba988c13366a2853196896a442866ac118a9da0824e6ac126a96a75a21413466ac13344e99a264c3489a32d8f89b1362f58a9d13a1429d4dcb64a50c2b4a1ac957350c1275424a89d92a6e4307)))))
(br 85
(br 145
(k 6 11 0x2f4c711aa0b3431cbd92aa44c4a14e952c524254849d432d4845064aa95e9312a58a13f336684ed74cd0fa3099a8d24aa9152c563c1c2e4c58f8c75389b18e5caa4a08a350b164b15)
(br 160
(br 134
(k 7 10 0x25a850a35cc545793631cc39aa445e889b1d3248bf4639225cb34224c231ce2112c731428e3ec39a8611468f06114c5738abd260e232cbd30895a3f5145572912be2f65efd1064cc8aa532f3898a44b1cdea9)
(k 7 11 0x1869d13199aa424d226384997a9117a62a768b251352a527928a95cc8430cc5126b9939594d45c98a4953d2e52251dae3f1518a47d5218b1f048cf64e928b92f4c51165e98a9d2a6b35f378579522e59a1bcaf5ec9c57bf5263349fb1c5094647d3a27552c310a47d3a54b166b13))
(br 150
(k 7 9 0x334bd26254b0c4d953210c34e98e142bd30cc754c942b463a864b1524a478c30a192b1cde1432557c2c44899b1ccd388cd2a6620389855ecb15e2a4fd54cdebd1524cce229e16c723e4f91f5295f53d1f37b0d230d)
(k 7 10 0x5e98666c9c98aa454b1429e62fd18a484a961cd453e5633451aa63e3f4cd12665aa6620195871fa8aa41446554936cd3f5230d18e27945928cb2f51e21a7eae4cd24ac717224ab95492563b2c4e58e252c77ea84df0b))))
(br 145
(br 138
(k 6 8 0x28c5098aaf0bd5097226ca362c7c284c12e450b163e284c111ab931656a71365489b508578c2a1638a95c8b915e1ec9b3f98e51a858b25)
(k 7 12 0xf61ed5e315463142729192af44ccc513aa19ab05371f0d15e952668359bc9905b468839ab4582284831ed8e12595a341353eb04cd2da0c5e99a629ed5e264c524a909252a542bd1339e98a4d52150b053707057857ce662c54e8b9489522bd9a2bc57a658228c0a39a96c9a9ad3ec1688a318a5ea42345825b02bc9f9ed749595d9ea9cd1609ed4313))
(br 80
(br 150
(k 7 11 0xacc941464ea6d8614a1fc56a44deaf65c7c37892a6c26e4aa95e88b17a9b04ec95361bd96a961867cd55e152cb63c1c152cb146c38f83f922bd09b51b0ca1952c792c544c4de26c2451e67974935e9251fb31274123254c552cf6189ea07250de539332b5782bcba18759378a752927251865395257cc58f0b)
(k 6 11 0x60a6ccb27a2a4639869d92c8431e4a6081ec7f24d7a2f5522758f259c8c70c14dc9dfb0b18290845ab46195b2114b13e7b9e9a295b066a2645ca2c304f6314c765916a717a60b45fb13))
(k 6 15 0x2570b41d1f98a4230932264a7488529330d388cd10b54cc44c5532124a1ac934c94e9156b2c5492a0de4ca455a0a74d9971f43512bd131548e22164c61a4c60ea94a91542d0743512c314a41d7ad1)))))))
(br 104
(br 97
(br 96
(k 6 8 0x10b03da7627350a7859370d2762533b53a0e4d450ca6264349e93b350a19abf63f0f21a07ecf64e6f09f284a70a12e90a9b9ed663f05)
(br 78
(k 7 9 0x4941317ea8626142fd8fc3c50cc592a0626cc54d4fd8f848947252273523e98bf542bf062ce4fd1faa189853b1429e1f3514efd8fb245f91719e5397f0b50838d0c50c9c284bf98c2e0e14b1750c30a9f352b254e62fd1034dc9e3f2d)
(br 126
(k 6 10 0x46c264a186fada9e91538a750cb45f851a85931311b538a74d94229e1e174989be0a46c9ca6b5b5f81ad4e916489d895968b91be0a9707727a194eea748b25771f)
(k 7 10 0x434316266594f0f13d52b244361e02a9dd039bc2d7e2173d1421fe3e65c359220a9b1f482af68a9105089786a6e6e13b81c2c4dc357e236adcd4a8842c1448aa303aca6c3f89b8dc9e3e41c6490b5090aa76381229b37c148384da8c3894e4da463e9711f53b25772d))))
(br 137
(br 95
(br 126
(k 7 10 0x2ee3f3d0e647d7613c4e9cc49942613e8932367352c8faed233504c91abd285465d89d23e26542a33e8a114950a3ea30c98faed233912647c4887d30a854615749a853a24c27d23410ee6595749a357731)
(br 96
(k 6 11 0x50c286970b0c5061518a5a4d6a7d9d83d8fe308e68d274276727d5093914a28cfb5d8fcd426b4b5052618b394f53515d3eca54224c3d941499768d314a0a6e3f0d)
(k 7 10 0x14ecb0c24da8c4a4499973146aec2ee8632cfe0b6bb4d8a5a4cbb07aa385ce416cbb2d29ba18932f4a185852c958a0fa931264da848792251c7e6a50c4ec4daee86932f68a9d28a28aaed0e4a4952924a26e535d8689310d294318c27d49d2c1e536bb1360794993c419230f6b6d2d26613ed766ab5)))
(br 93
(k 7 10 0x23ea702f4d691a2848a8a9b1ad822f298d15fa9f0879a8fd13e274ee53a448f84e9dca747e6a8746c3c10f469ac50545469bd4e5154b43d0e0a746c9485c34fd5c86f135afa7c4fc8d36b5087a1cbe3f4ee1dc47e6a5158a1ddfa874e846d148fa749aad43b99626a9ea72918fbf54ec9)
(k 7 11 0x1450ad1f6964d9fc4dd5fa2a1ea7093a1a9aa8d821825ea8e1e0ad4895d46cfb3503ea864f410ad0d6870fe7d9ad2c2f87d3d893359292144a4fb4b41a7c50842cd4a2ca4faa35ab3c1470f129869fa43d239aa85822848508d42a2c0d74b94a4a858850fb5d10633cd627ccf574fb4b9a87d7ea4c52e4a94b2d6ac7)))
(br 92
(k 7 12 0x48d0746aec47c939892712627c87878a9c9ca4a9a539335782cc48fa630d5dbf443c7ec163e43e1a678234fd9ec7c8ba1681a0e8fca42452626c36a36770d5fb048588723e0613653cee1a25292a344951f2783882a832713b86d44fd8f91f09340d1f46ca449852ea2aeca6770d21a81a1624c24d370346c957e41c8388d81a172501a6a27ea4e770d678a2ca494c344ba16575454dc9596b5)
(br 82
(br 95
(k 7 12 0x27b1f16a4e85ad76520fe46ad449a765b070a1d151a96881a34a1cb53a57c46c1c9686b20d5fb4c2d6b2508d1fe5a11a11b514b83e8d62fa8c7b309a426f514b883a58a3309fd6a4ad29252830da87a9c2343fa5c1dd4649986a33760c3432cc946851ce61628ac91073f9361064d96c9385cb53b31)
(k 6 9 0x368369ecc286ad45a8648850f6615acee1aa718217c5451b2d0f635ca446c956b0704b49f0b25b0f12f5765210f5391f2d3086911e61a8c356acb))
(k 7 13 0x5ac1c5384a95b0314981ad4c929aac92a1025acdf4d27ac953c163e13ea7024cee81ab49f96a5c2a91a5688d53c1453b242968f928bd2f94eb583aec4157a415826585660603790f5996c0d6a2545a982a712a92a460b1f23e47c8fcb52e23e9104cd454e48bf60b315d8a10958faec509414152d5da44969264e4fd50a757e9b)))))
(br 101
(br 137
(br 90
(k 7 11 0x4942b6524d4a5ca61a2340fe590fe6b56da64a9128a3e8af26c8aa444393666915489944ad4e4d8fe559f61a28a9b2a573412521534b9282b697699a8a9cd5fa26a7f43c7e8910b61bd0e7d3fd062aa10309a5fa45494d555a3f4549fb555c86122a54d064b21)
(br 100
(k 6 10 0x2fe6317121369fa4f50d11b3148a9c10aa131672245418a82467b0b1175067a8d908912e43a8aa4290245a849ea56c57eabc90a62435224787ea1aa1116282fd47b1445ab55ea9)
(br 95
(k 7 10 0x6126a85ce4234c321141244a19ac5418d42fd052cf5425683fa16a18a85564229e62a17e9254c439c842851a85ce44d6821fd0b92c5522c70952b426c8d36ae6420de3ba34435362e51b41489fabb0792266a4ad3540856a6517156c348840a5449a6aab2e68211a4dc5c44922c31354c89aa45565cd0662cd)
(br 135
(k 7 11 0x66986a912227b353f52a123354855a62abc2455a11eb92648b548914841f4ad3dcc41f68e2e87d4090d314b91533137d055e31caf2a42b4de9153a343b83892335668669fb31264c35484c92244cd4fd3158eab26a10b359082b66a8b8a89a98c8b7e82b66b2126a62c5453bf58e2e483abc43522a70ad57a2c45b0d52a1)
(k 7 11 0xa553bf430d5d868b97eaa4618989fd9a14e4c9fc3367ea79bd8e0cd24a90d7d5231c3f98ea9629311235f2bdfa6f098cfdfa93098a641bcaf42a8491638af2443fb0d522a43ea44618de7166cd682ab)))))
(br 134
(br 152
(br 102
(k 6 10 0x69c5c26cfd265565c8770eaab34d534110f528bf568388fe9706152aac30afd322fc5298eab2164d8fead488ab34c56c3d532d0ad2ad325c8ad1c55305)
(k 7 11 0x26495a842bd322bd432d0879a73d5093d648bf1360a74aa957ed313614a71a887f28e649d4af8a5a398616af22e87aee5a9104da8461b258a34c61c3c43e2e8d15b05a8826d4337136d320e5694a234a1579870f08f62b26ba06113656838bb56abc1d53f56b0c67a6e5aa90bf9ba8218646aa45c95e618c35fa844cd5e61cb61e5045cb4cbf2be56fd))
(br 102
(k 7 11 0x2549bb1aa44dae42acb511f415c8b926f415498454858e3e96aad0534ea21564dae449ac60df2f47d2bacaa6827121e82a560fe9a9faaf172b50753892b5caa6822d45ad05170b59dcaea2811865495a12ea92b61e23ec32529789b5450f8fd8d562e45cccd176985455a7f26c1ad57412164d89495996ab4fec345d7e2968ad254126a528875cd44a0a3e18c56b1e53630598a91fa4d656a91)
(br 157
(br 92
(k 5 7 0x4a54154424cc9a09511274187c5461a66fd0a934e527e8a15062a1172914140c7ca0caea2b5)
(br 82
(k 6 9 0xbf2d4a90c97e854c3cd3a89c45a90f1a72b4b4b5a8a042fcb25689ca34879925abf45fb4ee22344b515bc994699c6a2910c522a61579392e3154f48a9858e0bf319856aa1)
(k 7 11 0xa987f3b99e9721e53845c3d9ea123ec90813f840a5cbf308a12059eb5097388b5489154b54222a82a5a7124a96a2a95a840c3715465a87a468e4b42a28d87a5a1fd6a9116a9e91a67a866a2a287aa4fd2b22b45948cb42567da8ad5022a40eb41549c45aa82810fe7e86123552a11153886350a4592af)))
(k 5 7 0x9bc3c48c942a697548811856a25b530ca4dd4264aa454cfe30ad5231f))))
(br 146
(br 152
(k 6 9 0xd32e469a2e22e85ae51a11b0b9ca4234d170615794715b5f5dc2e5a9114d2b64242c5cb4eba45d0b41c1d536a109a3aab431d4a61a265aa9)
(br 97
(k 6 8 0x2041fe0685a44a1314245562e5218286f2bc41e5a9987b20642cf50aa4409225089712e4dafd7210745aa44886350c2d9eb5)
(k 7 13 0x2a4b51216996a25a91061968bb186bf215fc2c488b51a65fb1d43150a19681523090359295432d858a9484a12425a95262a060a23e911f4c521652a862a204910915f95f42c815a9f4c5a2abc6985d8c2d39088d11a85c84a0c54858bf8ba42d348882ccc1b6831506182c8552234ad5741a6878ba174508da0c5442d159dc856ab9)))
(br 143
(br 102
(k 7 9 0x102bf10fb0855c0d0fa0a5420a81b0955455052a41fcb596a0a81a8ab42a61e12f418a84d84da9e6f54d060ab902a5229514aab2fe2e15e55d8c5cbf44495a1bd72a9076282af31a361e2b4b912e1bd722a66f56aa60b31)
(br 152
(k 7 10 0x10f08545d9218e1e82c84568632550a45d232d18a284c60de53a060afd24243d2d489fabb037abc90aa2c364a5a0de2254b2d14f9695ac98b844a3446d352d2b61e534ad09b30d5b510bb5693661cb60a30d4f06f5ca24a78895c9360de9b61c15faa9)
(k 7 12 0x454539530f2d48a8fd10a7ecf61e2428115a204a950d6448542c982abc3e932252fd21ea0c556a2d494bf4878a9a0c569eb912d0812465a64ab4a19a8254639ea85fa2544f5faa16289b3f43fab421c977eae56a5643254e43c6f20d5ead0de20d5e43d053fb1444ae552c3)))
(k 7 10 0x15d98aa4b54b45550598b345c8b95a8b915aaecc552153316685299b55186a11a6564508c3a394a64ced533196c3c286aa2e68a4f47d17654ab4308619bd74678a3cb45450a554c2555530557ccc13461142cf54b0e6321)))))
(br 98
(br 137
(br 96
(k 6 9 0x57b1c504fa538c72bd065dc3c48d8ea114e4d441c8d8eab1354c87b2054e1a445e72a522a9c9f63e0fe990fd3d8fea550852a5431e2a8ba355ebf)
(br 80
(k 7 11 0x26b0f13151a1ecf26a92b1c43d5e21b0f21ecf5486795e5193d87b0c9a8811466392afd3a2ac9e97eaf2958f3915e1574151a1e6783f98c408fe9d03f954c6a35f815683251165594b2363c54a08c949e7a43d279c90f9889930caf09b2acc39ca629d5f92314e5fcc58efd)
(k 7 12 0x30cbf5182a936bb1021f62abf4e90f30d520a9618b95dc3c23d76c9172325356198eab42847a4630ca92e4deab03ec55464eafd7a2e40df155c90740c3c208e25caac1f5454eafc4551a5e53d28a814e87110552c957d0457a1e18689559920831cc9b0debb5fabc47d122fc53abd03390632055e2fca714eaf9cb253a5745763e5755eab32552152c32bc30cde918c38f95eab2fdfb31)))
(br 131
(k 7 13 0x3cc942f4af92d04246bf57cc461a4e5c8a510f61c7c47cafb0943279a8ab34c5786b1a69bd658634d723f98ea192838abc4ec7cd306b21d86c918663a866224f352762acc9578c38fcc4186ab8fc36a2a90af1a65dae67a046d1646af1a7279aa1ac1)
(br 143
(br 97
(k 7 11 0x504a10a153c3cc91415fa1e14e816490f50a742730d5190d051d661b41558286730d649410ad136419b663518293b1773126a9d852d45398da0e1ea90a350855d64649fc5657e2e592a3a085045ccf5466113d50546a1828832ec41cee1f1509dcc61e2749ea72a1648a11433d09b54cc60afd)
(k 7 12 0x7ecc53a45582a51820813194aa74962a324fd98abc0c1a09bd318297e504879155fa0420a814d92a46b042349d53b24919928283789d64a9e1e7ecc55e2fc454fd53b242354e29e630f528988869be82ab053d4ec9a886d2a6831521e82b042660a64bf572bb))
(k 7 11 0x3f44dd42285a6a910f2ec143153054ed30d350982bf9da946489ba7a5624a3ca84813f4c15fabc2855260905325761472b1fa8aa3ca8a2a285fa60a6c4d9519590f3b8c12a5422832b42a9da6b91a628d421a687a9cbf8a85fcc5fa284698bd82899b3d429b1a66487ea1f4f50a9d52c3))))
(br 95
(br 137
(br 126
(br 80
(k 7 14 0x1354c49592ba091f15628c5198cf64f98648e066a0ab638c30fb5d51cf4254933e98e0fa935ad56422743ea8e6261256244a704fc6f027d9a93d5549ed06421849d13aa7989cc4889918c9e8c2953e8751326161851c2c184faab63848cff3d1341ee46399d55e45cc34c53b3909ca94c9a99214ae8e244a51f66a27b5d9184fa44558c6275213b8ab4f9f68315)
(k 7 11 0x30491578c38f891306929518223f3d918c195893254499f4399762ecc3550991f51f519761768d57cf642b90cd5e8bd309354e49ca577115f4de360c244af4af95d052252457e933514d505272b15345e7a46e6b1f60c3429d1209f48d052628cbb0775da9c6693ac38f9411234684e94682992e55f31))
(br 133
(k 7 11 0xcd27b212ba6682461aa1143319ccdc5e98e1b45768e615797617250c856a15f3166d540ad30cb586a442bc933e85a95d3ea4e1ac11824e98e45cc3488ae98d6aa1948c727411aaf3e8935e98e3ba44488934e8c7126635aa864a514929869d336634b)
(br 154
(br 80
(k 7 8 0x519f4ad0e60c30d9ca444995629ce62be729d09d538552744ecc663d74fac10fe15e3e9863d98cc2b50c32a9224351b11aab0b54fa6f0213661954579825aa94c60ab3f9dc2d94955b1c5196a574c32d9366327cfb15)
(br 87
(k 6 9 0x24209daec844cb36627d102282996688aa056a22a7d488b51418a9f5830d0814c53a244a0a76424c5416689907ea760a54668710fe918a8539ccadc5446aee42ad)
(br 143
(k 6 9 0x30c8440922a0c54528a59091515b2148aec519222acad8a87d26250522952b6429d0918a8612b642b522a2ecab878c39884caae821856a4c45d9574148b3452936244ca454fa29d2ac1)
(k 7 11 0x5da4455b34538a33eb04485465d93a28cbb488c36690d1f58228cbb1255da444789b28cfa98a741fd5acd14ec11213e95a86ad4d33b12228cfa0cdb0aba7915b694c886b054e122ad1830d5a8263413ea74b5262cd0fac910d4c4fa91b288aa4452c86c5522b50fa2b5325ab344a9153eb069293))))
(br 161
(br 93
(k 6 11 0x7311e204de3d93f1f24a2749137856a4a91539dc15a91929215aa4c115486bea709153d24ee0f63782b522a73b8b94fc5452c863e24325499c4244b50b940c863e244990c14853f412d5269b)
(k 7 11 0x18213d6a66a4c7322a48449c553a24d824c59a1259d96aa530c50982668a56396a933f96c508a52b59a2f4488914495a509fd6a7b1218f97a4e5155092123e2da1a50ce4909cc27e3e50c55821262457a5089f2dc556a16c912d45aa4c48af59a9b))
(br 77
(k 7 11 0x21acd19a890af2259b3122a669c42ec5dcc68a13a9bcc50d9c9314359a8aa448faaa51d1b4552986b043049d9c89d2d62aa11824c68a2831b15f3166898a742e55e8f97a2754273046abe625053d8faee4212257c34a097b9ec7c90881928b5274c148cc64fa862b5f)
(k 7 11 0x182669dc33662af28c90848a862a28582122bd5a886a7b1522b2507d0c248a867b214c55e15f31669ec8aa423366249430c8466cc54aab13d908a0c5415a912e430a967b218f8af12a45ceecd0ee57c8662bb))))))
(br 134
(br 102
(br 96
(k 6 9 0x2448da542555e7d1565c84dc7caf4ac5c4de360fe4dabc939489b4163e1371f172930bb7e8fe4da16afa786309a5c9229b1fe7699)
(br 72
(k 6 8 0x2e46192630d56390ab8f9265ebf420c61a554a1867724d5a559fc2565b4f8930c34acb54ad317226e9f2565a2d4b94988fa37494dc96a829511ba0ae57a9b)
(k 7 9 0x9523e9da64b913726ea527d1226449ad5722e43f972991a67ea56826112a077529fc16d86294c2954486f0c2a50ab3f9dc1d4fe30a4c1852aaf4c9733112e4f88318d322e449ad4a6294499514bad4d22625b1a70f4a88ba3eb54dc26e3e8ba54fe81)))
(br 152
(k 7 10 0x50c5caf91285c9418473529655444f1a6730d342d4a61c090b3257629453264a9c5c45da65da9c34c7f52b0d2f2d0af09596b0d2206152cb44da4c95abd3246c932bd722bcb914e46d0b61a446198542fd)
(br 97
(k 7 11 0xa1276a314a5c90250b4cfd041a6418e521fe3e25c9b98e5a5ea24c226e611f40c73730a25424ec4bc2cd30be7f40ad414b2d2f4a1698fd42d5e4dc8ac943f636858699845294244a5e6f2d083a996a4d92d7ec7eb214ca31ac57a0c519dc9b1fc52a4a96b4e7691)
(br 157
(br 96
(k 6 8 0x9513641ad45089b1fd22a70a79a9024d50b499927d0da8a86522aa14c9294556a07732d4464ce51553a948f8a0d45159586d42cd31325aa3652b9)
(k 7 10 0x24aaf06150844a9c810a7494fea1528615cc544c94e504a7143255781a771529842f906991464d97634cbb52a9e5a2ed713245c64a4b54f0b26c1423e8b31b47d5e7f8aa440f6499f4594887b509512a2691fd0212250b4c4babaa8829d1351309a4948a19689b986a2244a18a9fd4a4a450a83150d33092b40d4572b5))
(k 6 9 0x3f44da160a73ba357624caf2edfa9108126d4257869a166149ad42ec9b8fa5620c7d07d49906611cc9123e579b652c1)))))
(br 102
(k 6 11 0x56cec37abe468fcd45152a515055c8b9aeca44a95b2d12d57cc440972b526226248c2e521567126e3ec3)
(br 97
(k 6 9 0x284142d396a442b2a19692d9891f10348a853120640ce23ea634592a748f8489034592ad41f4699c64a5c85ca5c910a192a76b22bc4d93f85a766321)
(k 7 10 0x142c12d46096b291425396b2d1454896b2513d608a15a8a19680c28f389432d92955265411221c47d85c968aaf1419490b17ad32364a2ecaf90814f059e91a4a4fb456084dc9442cd30c136a6e529086d216699f64b455aae45d95d2ed5e4f545073528ad5dcb457a5b4115e908612bc9b96c952213b2b28996c944945da9e5a50a6c28f25859214dabd3b31)))))
(br 92
(br 131
(br 105
(k 6 11 0x1832748c9195d5488566cc4a28989b6ba2154724e9a142c19e8879dd0366ca40df4f142a50559366f29d825aa4e530d17a54847c0ca15ac943e9579e95d4f5424953d818184fa9713d93a3d7b21)
(br 93
(k 6 10 0x5488b46a4c486864d93d2a55611e99242a74951b231522428b13190a9d1b0f15223f3d43582262996688d90c1429e42c906d2da91186529089f2068f2431f92830a4d25141a8c7e1ab5)
(k 7 10 0x15687cf442d428790f8fc3486c1425e1627d36b524243e625064a1760a5048790f9dca51f86aa490a1a17a8b43552234a910d54a2e1e083859f493c848693690aa424f2b4993626d86c113643516cd8289f15e85a0c2d89396d1a54a4c9090b234a99295186a2d6acf)))
(br 137
(br 103
(k 5 10 0x1212a4508cd2bd070f1764f8a5c9cfd498908484b630c9ca9a0a4d1e2bd0b3f506b5)
(br 97
(k 6 9 0x2a44353ec10bb3f42f682a937aac43450c55521773d143317ec3c909278a8a37eb241254a69ea1378fd87835aa42ea6cfd8f88326c4da853eb5)
(k 7 10 0x5048b2648fa7c22d361bceeaf28a7e86f2be42a715e122909dd162428f4c8a0c549ec84a2cc498bf54f0f053cc5fa2629ec9c47e7afd9184993123d5e19a6f8fc9e82ab24a49d25b090d12747a4c469524dc7e82534fd1fb6123e9b2b642b516a6690d0afa9d1a3353d93d062a0a79ea36424f49ec85fac9)))
(br 105
(k 7 10 0x9733c4de7619aaba7a3c3f66222a44cbc448ef0f9d9512d424e52c1252fd2529790f9dc569ea71412862a4c53b4dc49d3c54c96661bd3110e37d3e2e9b0fd336625443f5424ccfd49d94558852a54f57a79150be53821cdaa7504b5478b567d46772b)
(k 7 10 0x52487cec82a6c4150a3255e16a468c9234ef3b11a3269eaf87a9c8281ad6b512772911a29dfb3d87816b51a7a342acb5a7aa45aa6e831f1520c19ba849bad45a983054d860cdd0532429efd29ea99dc3d4e182282489bd6a9b0aca6d15a084dad6a2a927a4f592fd8fb0c6084db040bd37a6e66cd82a1e2768f10b15f5141cad6acf))))
(br 97
(k 7 11 0x5d9c463a8449c93c2d5e1e5772120a206c721e29d56bb96a445090b26e622b2938a1989c450a6e429d09f938a127d36b508f9c6a2414678e24dcb522414ab15ec998b348186793e6b20e5a484a8959909be0a4a420c6b34d4521879924a5550af3492212263cb6b32550842cdf0507322e5aa10ee85b2662a9)
(k 7 12 0x2a490abccd19a142835795124b272431349ad44594e1ce629090b4b4a91525a90d41d44a58419ed5331578a12a442ce654c862611642c7f55a44559494f647510af419921dd573166b1c15f0f5499a9088787157a34ab4885285f495222464e244c798cb428f2598c84558714bb35322a41de46878774b956915389b226913356abb))))))))
(br 99
(br 122
(br 144
(br 103
(k 6 9 0x4150f21e8ca0c5992224e8c9a66b60a9c3c93a4dd0744ca748ab45388cc4d2520e899138c9a6c32d93744c69c94609a6a70bd3c90ac335809e975870f41cdc69a8627c9b9764e174afa5c1d16a1)
(br 93
(k 6 9 0x41d1310755a0a127559c4ada361ea720e8b829686a89c4a8a361ecb15a20f3509d8bd0ce24949886fa1c5c43e62a746afc44d1e495664150f5390543d96a9)
(k 7 11 0x35cbf2a4a0a84568d345d7e1c4c35492734d1726a69b0d42107370de4b90655c1c1168f9b9270d6d312734d165d83a84508838c91746556d799a742a49d32e322a465c666e32d272be3064f3782835a8505152cb26a93aac65b4e0e44c56cdc4de4e69a842b60a19737969a6a994855c9c244c126aa19b933698508a1a0aacd393c1c578ab2fea293c5c4eebe3066a938a11969da44c169c3e7aa7)))
(br 135
(br 98
(br 96
(k 6 9 0x14e2668329d5214e933ed34227458ca7210653cbcbf14241c4e6a9d0a10ab89a74a593cf4a588321e7210e45d4445ce54a14e9321d521bc8722643a7c45a8253a4d0b0d)
(k 7 11 0x20453b445788d95f1353a849a86198844e33411665397f314083ccd5a2185311063ee6f351173ed7e5984f2152753a0420d4129e6ad1a8857941598b5a270553a047d88b3ee26174479a54ea123659626d19ca7427542a2853a86721374ce334b2332f416a228d0515b41997170935195182a9e62a9))
(br 103
(k 7 12 0xfb44ca3096c1cfb23293c4d82a11f630cfb968899f649cdf411067da04379f69166ab444c3ccb54234411a7db3479409a25f233130d1469138ca0d3ab305d28c619ae5a2b522089284c668a8c1f4b32864f0544d3a2162aa8569cb44bc644f4fa1ac8b50c9d82a7)
(br 133
(br 101
(k 6 10 0xf289529a32d14314e688eabf06b99a2e7d9a33d96a4435a2e34d4e82aa41f64991aa9988ad2ad22cd)
(br 83
(k 7 11 0x2446893950a74c10e656d3713a60c64bb2f0b38c3306d66b9b84ecc439cb498ce6b630c39ccd3b04ecc52d34891204c9a2983277da8c0e72dad836cb49387d2e68561ce66f05057ce5020f63ea5d824b53925b3d2ba5d93b9ccc522bf)
(k 7 10 0x1c419b3113ad1adacc56e5a2ec40922cd2b69d988c14b498a75a2bf19a2ac4e9528796848982689432d044a8c1cd12ab2ce5b5b2f85f99b3109aa757f190ea44a7a66891274bb5fcb4e2fb0899682f912a3112ab68866cc52d568bd2a41229da888996ab51e2745592d4eb457f37)))
(br 93
(k 7 10 0x3c95b2d25a29e622cca7a8a7432e5a2ce4e32e62cd16653b240e32d14e2fce289cd53ad107db45130c99ea9e4e3445295acb13a2752d9e94f4f4d117e8294731a8a9d1a2833514e5f99b311271a3439ecb414acb0a546992a79e8a1cb48b94f315fd44e29111b4b52232c82a9e622cc82b2c276a3a4f3182a9ea2a9)
(k 7 12 0x244a0a630726a54a32832329694166bec3eeb641cfb419394b66ea103ece33555b44466b66595b3589c9594352d5486b698a98cd6c48839d655260bed461235112d5092d608a7cb50da88652347527662a91520d74f10b0d60a62d326e2a24293aab98c9e0a234d30af34e72a124e4b51a06b96a95a6911514e51a2847da3444ca538aae4e0d67da04a149da69d0619f73969834cd6ab4ecfb93b067aa7)))))
(br 141
(br 95
(k 7 11 0x4d42353ad119a4e8fb3445f14f1fe5aa71f6989c523511313ed3534d22176989a351464d34e99b2908690d52d75221ad8214e91275a29f9250c966cc44892e5393a336b72d8b85754e275a33b24a879bc2c466a29c9424c489a6f3968937434275a3351424ece582c5)
(br 83
(k 7 12 0xc3217272bc272a19bc4c51e4a28e284df29a79394642a586234a9a7d443d9870b0c19cb166f050d34b54a15e34d4b395088c8af829a68125ad112944c7d2be72a14e8c934c5090b86cb4525a685aa294c15224cc3144b91b5125d5450927291431325a435a68290594a269111a1bd26049ca551a7c1506315a6af549054641746b28eb69bc2c508a55590d1f4a569b15832f)
(k 7 11 0x50c142853a1855222c7d608ab68b1434652116c13458b131512860a5449128489b46520cda89c44a4de3faa29113ad15d8a1252466a29ca7410287a8aa4559462953ec162bec214c1a4a4a3349d2f866cc4d15d90562917578cd41493043aa4a57d992bb1294e5f682b169e284d131468c2e5eb3)))
(br 129
(br 139
(k 6 8 0x548bf4ec2c274cd5fca423cc53046ba7696544c15fc6417f5b358b33d8a12cd562cc64942d71222ad12cb0ea4e996bf8584bb2c2a34f48afd772d)
(k 7 12 0x915f996d109d68cdc415ae23cd19bc9c698d34e8d354850b3e5a35ca28284d14e94348afccb96cbc0bf9ca85a60f2a11d42a51e8996850b5c272d136afd3b3785c942ccbf40841b5c309873726e99a06a223c274bd41b5ccb4946bb0d5235ca109d50c945984ea85aec39686b97f0b33c99b158319))
(k 7 11 0x5092260cbd4f0d0bf509055489112f489433333e4b0706b838a37d9074dc5488f435220e6af509832f538912a59614a7d84ba954e911295384be72a74ea84c15fc2c83892c1c6091efb858305468cbec54983076289ec1c60a5e33cfb51c2c122549830b838c10e68f27df70553825cab326630719224557131135d92d0ff3185bec2b438aac38abe16d72161574189acd9b27)))))
(br 107
(br 138
(br 140
(br 96
(k 6 11 0x49c9792f89a2c20e5e126bf2be267d04ed7e93142833e9054bd174f0a33e88b1526b41ccc3e8833fb0c97a2624ca125e9713e1f65e839d83792e99cbe16a707f528851427f53850c9d3e5197efb)
(br 80
(k 7 12 0xc314f93a5e8b037abcfe2954e8515928c9294f2f96832cbaa757aa44f646998a797829d4a5d14a8d25efd1f516125a394f9aa828d14a44ccb3f93b32d4f3d5798451d5789925a785ed3b52cbb4730c2fe8efb1164397f4fb696d08b2e946a71867dc4cd253c57a8c5192655afcfa9d)
(k 7 10 0x89a74248872fea2711561565fd454a4ed034e9844988b5995e2bd4e29d211c54a56851156539853ac922627497d44c232c96aa26b21c504a757c4ce215e712b45595a9d90aa45389dd3c56b0c3594685a9c5495afba883e8d2c510aa52b51617e930ad6490629e7d3ed7f3b18699a9f034e8418b67d09d41a9c20cc22744996cfb4b25e52e268b24a99c2d5e81)))
(br 134
(k 7 11 0xcd112a9065a092310a4989f2aca75ed05126498418556335f64b4a0aac33682336a2fb548a909354b3592710cb918a919a899c5561fd7e226a915aa712d32d5a549fdf62aca72a4af6492f25eab037aa2ad2968efb11257b2449afe16910628fa8d9189329d9244ca37d891141499f57ec1)
(br 146
(k 7 11 0x15e4ea342b4c557838ced0b4eafcfb0af5e8e242c2ad3a42d5e715f84fd2e7d97e7f1569d56a44559f66289725afb56aa4a797e2755ac927aa7a7e2473d578c510b46abd7e17e53a345f9fca59567dc9c5697f0b488ad244af10e51cb5524858115a91062a2d5a55a1c1de4e62a8c2aebe234ab24e1662afd3aa1)
(br 125
(k 7 14 0x65891a357a610ca42e5a2aca764a4417a890febf488bf60820c5fdb5134cd3a53a3444d3a1826353c9d0b17e7f9ea8405789a75424fd9627489a841fd3f65a467aad0c22ac5eafca3a8842aaca317a9da085ed055220c8b408a728c77215824fc559824f4c30504ecce9e4ce7e87156a32fd42c5)
(k 6 10 0x49d574ed049f97e1fc7ea4e91a9cc3196978ab93d067aa114e618a125e8b4fc22e4eafa0ab4194ad5098209d5098305538c11030527a2aa849faac55afe82c5)))))
(br 98
(k 7 12 0x1a2508d14e57e82953250bf1a283a88a3548a3127370fa8360c6449e0a5f8a09a32f10b4ca2ebf869313453d1a24bd3da0aac2666224c57a04c126229cab22e4ea19e893262a168c144e6b61a33985885a6424d42d198afe261971345c294a1658ab4295214b17a587b1ac68ceccb81cdc20c29d0b5745868d455624c6b0d7490c154526a3a0e972f15e5386896c34a6244ca752a2d42504d155c9e32fd)
(br 133
(br 144
(br 140
(k 6 8 0x1871314252953251424cb2c2f5962a4bd92a4c2ac2ea850a25d52a70a7998a78b87d2964a44c3792ea70aa52c94ba9d)
(k 7 11 0x4b4bd32c5fc4c325522648b6699655626ad17e648167175fc4d433d12e5fa0a29d92414bf50cc42457a5682ad2250852e7a91579f43cab59224cab0e255926af0fa25d035697a795f83aab4498eaa107556aa42867a17ea13aa465a0912ea84579421ed5ac90fa2cc59abcee25d2f0bb2756a0f051423882aebea19cafd3b25))
(k 7 12 0x44cf4578c93ed13310276799ea84d19699215e9115950a729d8292d2744eacd7e564bf2843c97ed10939ba4a43aa499850cf4bf8ba4a2cc96afda29d15e5fb06330312725f394d54216655cbcbf688bf10e4e54b15e57d87278297ea114e2cd424bd565fb466226e97aac609a2c9096cc53268afe1afd))
(br 83
(k 6 11 0x32d051279ec4c284979e89ea84a965c642ac4292e94cec10ad1193419d95694c9e324f62e083609ac55d069ba2c2bd3750b2c4e8a197aae26fd)
(k 7 10 0x9e8cb83c845fa4a17e1f696c18cc0c5061a14a22d4254d2ccb142284cb22d1a206a1304fb418cbf4988af28449d433d90852e9e53e4e8bc65fa0f72320b2504f9ee6e3468a30c5fb467719818324a124aab90c1c1ae4b030839ea5a92a762b4a11c55629e8310617a83496966b81c66669d)))))
(br 137
(br 138
(br 98
(k 7 11 0x2cca97d956264a9499961844293a9913a813e8bf20c5f95a5b22c4650655aa55f41152152fb348a7a4ca90dead2fcaa32c0de872064a2b516551a55e27e5789ec65166152a842cca3468ab4281f682ab14153cfa8d0832acfb1914e4649dd04fabf4983f90f46516a550853e328d14a49afc5faac14e9e53e328b12645a9d5ec1)
(br 101
(k 7 11 0x122a10915aa0a8c89ac8c52c654214aa121a9187a2c5f8fe858ad8c95221f0d21e3fab5224d50b15a2354f191739ea330f50abc4c9410cda0aa47d9565a97e91868fb495122ec7f224a91760a1d755986ad4fb3fa455a28e85a245496a1cd7e93135a087eabc184fa48afe467d9fd433f)
(br 95
(br 80
(k 7 10 0x1263fad4c113f85abc3250b1fd5649892a74265567f5795425eab3f89946cc1236b549a943f926908935a88cc6c85956af308a71234bd567f0ae4c923a4a4d822ac9314655abd3a7d15627e86a92ab9aa1691)
(k 7 12 0x97a74c14941fd0b489830d0a54e9831924b49042c5b40c64fa466361230d9f90d16a21eb7d648dd3d491562dd5e327d60a4c335122ad0b48af42cd3242cb39284853229caba9e9360c64fa1023facd0b5682aca724d0b3eb0485a461aaf))
(k 7 10 0x3e99a57a472f112388715788b2bd421f453cfa9360c3c214bd939198784c9524e9c4a4a043eb05662330f24b3f122bd5688cd2c2a50e465671b07f919234955285a6b3f08b2766a29b474d6330f0ab448fe29ca49667f8d8b514a3e984914584fa9c3e9fd821bc7f0de22ca3878fe574ec9d42fb))))
(br 126
(br 98
(br 152
(k 6 9 0xa9264539522a55e8304be7a934c89ed0512ab15e4f50b45932232af53a844c87318542bf1051129faacbf49942d1)
(k 7 11 0xa50a1528a58785597e932845fabe832f2832302fd42578fb4797857943479384e8fa932bca148c3e95e5c543279ec143e9022a4af15e6921e9ba46a5508ab28449d2f559f5a339181295421f43ea9c22d4952a843e94eaf6089332ca110a54850a2cab93abc30526579f68221493a8419e93a4d66559f5a319))
(k 7 13 0xc912f9ca84c1192bb26f0b0a92661ecf13a60899262895d820a0ca539f6ab3997a84aac844fd374ccc616bf08b21eaf508895d89fa85054de16cb0a14e8991313ba74c35d905157370a14d53155cfc82859d5d053ecbc50a6a276624e4286634b3eafe161670f14ec12329d2d59ed1))
(br 144
(k 7 11 0x859f55711652e16af2526794b85a8449d552be525d94b122bd2bd9e2bcc913b1985ab45690f4651b0c19eaad4e274ad4657619a4888f24493b28935ad2ca5848d2d425ec5c5e96b3f85afc2b42be32508aec3d4348cf54e11a548fead27b195d82b56b3f46616cb)
(br 135
(br 98
(k 6 9 0x11331284d10afa0861989a213b40cc498a84d19ca742ca93a08fb5094a106ab32ca757aa422d4a28e9ab444e546539f40ca6b4592653a967622c28c933ed0445a9d5ec1)
(br 103
(k 6 9 0x9d30498af49aa32438a95391941a845a99aad139508b53346689943aa67619a5496d5eb31458c891274b53066a2d49e83e90ea39ab0542d1)
(k 7 13 0x93a729124e8ca729d0859a8b488e858ca4ec115e4657e2a454922af569356882b95f27139b68d148cd4a950854d04711193eb045a952a11325a8b58cafc6696a4348928552cb498689421a34546a449d1a2b51a24e48550b047dc9c6896a294579267d60c648d8a17d8af65aa54f2902661a8cced664347116b195f8cd2f55a244133354c59a712a5196588d16b1932da2bb)))
(k 7 11 0x15f31064cc55ead1f6122fb6897e0ab414b51825a93aa11821f4915ad25a327948b519a2855337137539662a454acd42fb1f624d6a1673913749d269130d42d1678fb0bf579192fe6224ca5688af4c424d7ea1346729d20a505567d867becaf50aa441519272bf979053ec57c642bd064e526bfa39053ecd1464bf94b058b1b)))))
(br 102
(br 134
(k 7 9 0xcf22a33c67a0c859767196bec24c49b3d523ed4112d879933144864a94678fb4ec96d3e2aa938acc225fa25e3fa2420e767da462a52576244989233785afc0e2915d9412820939dd04e2a9216878b597838c3cfb2fc5f95ab59da462acb)
(br 125
(k 7 11 0x32cb313b8a92742e5a2932733d0b10b96c3e62028eb72d2f6630b085d6c7f96c557e1665dcc452c55968913d93a2a49c83a1e0ff278a9c449cdea8c2d550715d90f6785b06f449024d21e7185cc65a1772d09fcf44c9174f388bb42c7f48c5596ad)
(k 7 10 0x96a6289081a5a5aa2ebb42d12bf10f44b2c2ec64a93279a90f13b0332e5210b2ece35119e49d4342e7a9196864abc2ac9930e172d0c35d88367c3e621162648b3fd8cbb16a47932cf2868599293cf467a1642d5e264bb65cc642ad)))
(br 97
(br 104
(k 7 11 0x25a67bec2edf6a305399f373ee5b050a7608b3294516324667a9d29d0a4344f53a6788ccf54ec1508518fb9ea747d8a127566cf0717daec4294605d50a448582a9e5b0f09d8586793b1959a0f0316610a10b3d93c654efd)
(br 125
(br 80
(k 7 10 0x28e28c879ac3c4f64e8d919031a465a4b52760cf61ea7041eb32d4793146456a332d060a9e722b33729e5b3d87c2c4393d4648c8d39ecb61e086aa42eb4c2a65b19aca1ca7a33058db3c9fa1e2933f05654ea38c88329e7b0f9d91934c8c82a93a8354959106a9292cf69a1d05a788909a699826b0a9245123593b2504ec64699833d5193d82a9e4f15)
(k 7 11 0x9d21e96a448789d93b044664e2332747827512276333b27a2a6328527a30632bd87a8c13a42c664f0519e46460cf61e2a5058a8cf1c443a265ab313d4e97a8d89f8d291122bd8a8a90f27108aa7eb25293d14ea334a04388449bcd242ccf54cc453a7a2eccf1470b9894f33cee11e37aeccf5ea465aad))
(k 7 9 0x8bc54828215430567c6c3094e2648d8879da859f0f053b067629ccf9686b33e0629ccf82855a9d0b10b50b3e4240c43d2233cbb40cf32d12d54c142ad7650d376789d216a99885d847c0d3b25156a793c855b07)))
(br 87
(br 131
(k 7 14 0x1059dc3c49d160879c4f282a4c82a9e77290389e5325496a12145c9d42cf02d4f725a5c2c908284a982c3c3e87d236632153b2c3d99e0a982a9c3db3e1e27467a16a913a0f69d9294f2790ab49084ecc44994e81cee521c4a124a52e632185afc87a0a6997e508ad99634e4a790a74964f055488b29d0326a8c87129e7a82c9d82c5)
(br 101
(k 6 9 0xa14650d24a4563211597c94eb0b030c2d17908a12fcd38a9052fe1a22a90a6423da646aa4908a58a89ea061e98a8632a70fd455424564a43c29430a1d43153f632c5)
(br 95
(k 7 11 0x714994e2047d142b50fb4104e96d4b40c96b7150a2c56b66287d498935a89dc554f0f1034e94e40d8a98c5c6094b4e93b46d4e46d03206c13f58a12629e1f3b0711f5271b8ad3c50a3612260a9e1e03fc94a730a844c816506933eb044987f41a462a236a742c50bf6630d)
(k 6 9 0x22b2f0e2504b5678a353c3c548a17ecc41c61e4154e14264cbe2a25e82c6d9f4f1423060a46c1069d8dc1420d025098251d6e321830f24a5388d13a838a9fa29c30a0d522147d0fa8d60c6566c5))))
(br 82
(br 147
(k 7 11 0x8ba4ab31023f5424f582a705a855cf52d8ca756612d8ccbd4ed118a26685cd52525285cb65e03cd458a9d1765986b53cb44594e28aaecdca735b067a0a153cf5252b6430715a3058a2ec68c2cc518a568a795a7f50c550e1769127413e7f50c542b5226889111669c554208b1fd42c5037c3c9f50a9d826b18a31542799e9312b44dd3ad107760b1546fb)
(br 157
(br 131
(k 6 9 0x466662cccb3144698aa794cbc86a628c98a1ac931263d8e6a716abb94afc464c54e8a709153aee5a60cf40d149526bf9485aa4abf5d85fb44a93058b03)
(br 125
(k 6 9 0x1425698a518c55fc54214a9968b8cf62a0e3194c41c632bf0bf96b453a116c146428d8315628c10c13d92d3987369afd4f0f)
(br 134
(k 7 11 0xc1878c127287b446b97a9c628a17e829d42fd4565e0e315132bb25ea73161eb327e1423ca6668cf61e4b4314d3465431597b2c538126a7488d15a8a760c2c9cb163634ccb2ec60a9c53b161e10b978fe9112529d713091942c30b4c7f5aa8424d6a0fa9353b062abf)
(k 7 11 0x2fcb5858b597c0c908968a169cbe2acb0fd598d3284c153847c0c628429833d53c3da22424f5211c434e7a4296aa18acbc508bb314f24f6664856a2d5a30f6584b4b59bc6d2118296834e5ab5858c162c0c9689360850cb56a304c514e9d68c3cb688116aa1126c1a78930609ad267d196b5060a865a27435b067aa71432597c557f19))))
(br 95
(k 6 11 0x10d14265c3c9d0738ba1e0e30f5d8873451743c50926d321ecb85841c9f0b2ec859075d9c416c9385b453b2d04994265c2c5465abb8382167149c1d3b2112d4c853985422eccb14265a9e32fd)
(k 7 9 0x10b43c96aa442d3d50bf446453a85fac51662cc96a9e1ed10bb2b45da9e4307042d232d8782ee5b0f4390f10f85cb546fb21613d46a44a91768590b48cb61e43dfa34d0f10b234d3838286c6858ca9c5688d8caee42cb))))
(k 7 10 0x13322c35aad0b33c38a92929255aaec55a9c4154e0e29294f2f19e5dc160ed127a5252505f60cf6162ac1ad5651d24558ab51c962a42c9e9c42ac7f8ac955a26ea10ab9ec2c27b2d38a92bb689252b50512d56896c3cee4288793ec150cf54efb))))))))
(br 105
(br 131
(br 144
(br 122
(br 103
(k 6 8 0x99a4e9b0bb2aacd4cabc2f522574da20b336688d57ae4468ba206c34e8c309ba392c186ca931865d5ea843064e1ace6a7)
(k 7 11 0x132bf17a23d863355e1369727ec1054ccd4757b0d425fa74609962a49d948b92fc5fa741bd2e93b067aa71965c89f86d24e8e991521c4954cb2c51d1ab957854d1ca3ccc4689966ae51e2949d0b5cfe523345c8b9239966da381d9b4b195e6391a657e48d331163bd1c879ac10e46aa48ba3a3d4ebb))
(br 92
(k 7 10 0x2f4bf28a9e99aaf1279e8b29973317e57953252d616932ca5754d4f54206d2d69a9ec2c9b57a9c66a7a11acd5783353d5fc0e8606d5fb2c668da4f51aaf9884c5253689966abc4699a9ec0d1ebb16ab2847d74cd19aa9818cd0a746cc55e13248953311528f5e8309533113d2ec9d42cf)
(k 7 10 0x2eca7217251254f497859f48589d49448cf5769509713a9fa86162854e2859ec31768197a1769957b342452624c615799e22e950af3893d27aaf4aa65762645da454e2ec85c940b6b2c2d5e7d19e8588124d76954e90b33c26d9e12e9fb0e169d50cc4538955d8af14a324a8a655e1853d4885d2548d54a9c5494a15e992453d4aaee621314cabcb5057c5d3398aed9acb)))
(br 150
(br 95
(k 7 12 0x7124422ebb42d5e0bb2da95122ec9b176af3889b508a713285cfc25e162041853d52a55771748cc467895a94a15396a4951912b3124a18c8198a853ac321627a94a957633e062632312a911f691a0485a0633d2942cc6a14e891a64fb0c6a760bd49884352245cff0b12a989f62aa9543424597318baed4a03f9852a2ece3311175da055e2456acd)
(br 101
(k 6 9 0x2f4bb10f5d83fa1ebb7aa9c2d5224c898a652a18542284ea15248c34828992467b312854e12266c344c90e668cd38830a644c9233d4acc576af)
(br 83
(k 7 10 0x8993a4443d22a52d4c11224144498250d659e51d3d87b0c829565490d43c95a1e9d26687a0aa961843d0ea913a21e9d30852a2c529929198d233d087cc5523252351d23055d89ec8c5e5170f01873d4a9761efb07f918a3a2c458c73d87a843094f82891116a510f45a143289726a041bc37a5cc652976959ec3582f5)
(k 5 10 0x26cc12d4cf05aa3e1608754d659ec30669c4c12448f132af5d99e04aabd3ac33044ab3d42f5))))
(br 147
(br 98
(k 6 11 0x1c412b334f55e4f54e8115e256af3d54f5124a4c412f2ea3d7b2599a522552529cf50d6bd2630b25f29a28f5534678e253a743d54f05a8aa44d9353d5051163b8a5ab88b205057acf54ec1)
(k 7 11 0x1829d11e57aeccf057ccd3a17af5494c12d61667a84285825a9f63ec891525aa3c5a88f284eaaf858c115221d055aa3c06d4798552af1f62a2f540cb5478989029957b35762ec9316a2eca6af15240c932856a8f1526099a9b67ae42a4c12750e2ed0b16a50bec7d99260bd65e0a92d4c15ca4c5496aaf129545315493a60bd60a1728d173051427aa7414b0f126957d942285057ab067aa7))
(br 129
(k 6 12 0x619c53a48afcb93342fd3a66bd466891252cd5f89791b2908d47cd497c9460cf423e52cd5c92928a1528f9fc95eabb0cd5f9191525ac9572cf2323d44657ec3a88cf26a4968aaf54982c5)
(k 7 12 0x46454b144cd354f63219705949050cb152afb6a7b2918319a2ae43068a9b84191ebd998af28652c319e53822ca71dd1a82ae57617f5d0af6297ebb4e92f17a65c1494d7453882b155e2bd975154cc409145aec5d9524f522a7a28a760bd41ea8f2bd7615eb932e52cd)))))
(br 95
(br 122
(br 135
(br 83
(k 7 12 0x262908c2185319c8c5119a8c6c4c6730b0c218531ae8c54c6726b272fb408908fb42e7263508875da744e616139859dc9fb589f5286d0ae439dc9f5da448d88118cd64b5f64ec8dd3e722447f29ea3a1d76c1)
(k 7 12 0x3353913b190ae92d4f9b84e99a4b19aafa38613349d43a6421d3ac30cd0c1275434796bec26ea3cec874c8a110e9d61821e72a125a9f7db3ca88812867213a993ed82c50489dc874e94a2bc4852d52830a566a2e495a3a1d32bb))
(k 7 10 0x1420e6a72ed83191375399f0d0fb14260a9e5ea3925142c39bc2c33e5f210c542e9e315f62168103058b5d1d9b460a529f5384e9826688713ac39f85094e911429d334ef0b9bc6c24a93314cf29e2464b0b97866a649d0c15287f24a9150c2c60b166f03))
(br 125
(br 135
(k 6 10 0x1264e98a8aa1c4f8c6a70a132e2e4ecc421d422752d389394a92d13a48a854ec31192a3354a56a4a5828aae4264529468996a1a5c8bb22ea327662cd)
(k 7 12 0x4bc97c343365f0b1761030b5284bc2c2043f90f0b4f54abb488a704bcc68f0b6188943451cc412ecb4483fa952abb66c5c5c99a3145094a5cca494cc62e097608875aae42d68ec321acd67c6c408a3ad542668970da5ed1d72224a5204a12e42961a5cb362f15))
(br 134
(br 102
(k 6 8 0x254b92d48585cc5682102875acbc3b8bb43c3c14ac312d40922b585851c6cc3102b567cdc26cfe28caf29616085a052aaf32d7717)
(br 97
(k 5 7 0x2e4529728121ea13f48b88110ea18588127c1866ea167ad48787727e284ef2d07f52c5e1691)
(k 7 10 0x14eb510f1fca78a8a75aa849122a4564a1823fc543091b9bc2c43aed6a0da244c197cb4509831514245502488811b48360c3d4ea5216294bb14e0974aa962f0b96827d2b48895cf50b50a9dfb3109bceea233c2d59f3b6085db061e525572845394b8599e2bd774f7e825ca725e9330d0429d5e28ca72d676810931d453a2e815a89330a84499422d4a79db062ab9)))
(br 140
(br 97
(k 6 7 0x2f4a11dd2b062a7485ad6073716a2970b908989429d968a7256c57ec5c7e82d66f0b8194729e2b0f)
(br 92
(k 6 10 0x33c32d02bb06d19e5da069ab50bb8788bcf606c10b59582bcc67d1b4bd97836ad41dcfa3697b4f87c544c61e33ca79b96a8b89ba4c284c23995e36a9c81b3c2546d94a5e98aee9efd)
(k 7 10 0x4b445d3b2114e4c942fd10f4e853e1e7d2862a4552122a60c3e7a13a5dd3d25142b50c238902608b530542a7968a717717038c5e5a9d0972ed3224ccb2854efd98a9490a5a1f4a116a27aa51f54e818a921176fd9889da9f150bb4e91550a9c1031550ad44ed4f32e2a4c4955da661e4847d10b3e98a812421769d96cc62eaf)))
(k 5 7 0xb906d90cc57717098a465a1851790c2c449422d4909b57315)))))
(br 103
(br 125
(k 7 12 0x26f0b465420a3a1d6aa18a816a875094f59416360a943a8424485508894652a24494a167aa787b0ccd00da7397c65825d86189530d1960a9e1ef51455394526d2e4a81435986aa450ad50e53c244c14997b4582854a4c97087498975ea6d9a24c9da9c9516a43552873361e081a4a149321e5656aa117b0512b49b362ab9)
(br 122
(k 7 14 0x2e49098a20666c85723142bb21334079b2dae4266b0e1ebd242b99ba0c485425d9728f02e52e66cae422e4609732b93a1a9b04ecae421832b93897b061a10d9bb042350535840a758a3152d13db58811f4a131cd58327858315173b09d629861865d2728160c2c272c135d6e1ea7)
(k 7 12 0xcd0c39b98266a6c25635ad4c197a9c2849710e9b276a797c544d8815388da9e6efd08b04b119aca2d0f3b53c3c5384192753a068a29c40d142bd4e4da7447936bd548bd07950952c31064dabc549421b536b91522744eabd0227542a78a8a113624f3d53ae58226d3718622d7209d97a055ea77e83f4a12a54eaf0fd4d8c143c4ee5f15102fd53ae42a50e8794e21ea99bb0e1ac5)))
(br 135
(br 125
(br 83
(br 122
(k 7 9 0x30d2d02564f3d5da444dd479e9196285149593cf5769d15149e6a8c9314344393751d872dac90d13a86b165ea90a393a5e4cd2f868a3861d666e17eb6950c661a8e5a0619da945f28ec30be52c9e7ac1)
(k 7 11 0x8904fa85833d119938c59d824f1950ad4c543849e32c14a84f996bb0852546b93b067aa511624f194291950840a1c8c88cc35468b9dae496931224518c14ac6426252c65024b5394a837a55833d428950c6a31314e8954292d08718e72954889f60cf542c3))
(k 5 7 0x14a7ab04c31871532c6594228586182a305f60cbdeac5))
(br 122
(br 83
(br 101
(k 5 6 0x264c5035aee7a912629790d0da46cc60aa90a8cb52246a7b21)
(br 173
(k 7 11 0x1392aca910d54a42b903098d0e1d9560c2633592f4e450cb616215399eb0410540943394e86b21482a47396090554b1498a5a435314a89d0d691304868959886335cb67a48c304912261b2d4c60a21c9e9aca3cc642bb)
(k 7 11 0x13136aa45da744ce32c10a9305772d0a94e52d6189d2453121b3928f2d5d92d17646450cb6b33342d82950894b5762e41766248cd6bb48885a46c5030a24911c662bb4e88b2ac6b2ed2349d833d0ab2a5925c9392a58a27a969ac48e7b0d272c560c1425a908a19ca744f5024b5394a93e85216a961886aa5215c91b4f43e831cb5430b60843c6d2f4f58b37)))
(k 4 6 0x9ba3c99932628991d4478eebb3155ecb))
(br 101
(k 6 8 0xc94ee7aa72e42ee2e3b9050919ea554eaf0af5db345d85acbd214f54e5c847942629e413277a3a2e102fd484a953a555f19)
(k 7 11 0xa78a7ca53dab90528c5d94325a1c8aa9e9b93cae976456b251a0a770ac94d0e82a2e76a7137478276b997aa49db048a8af28e8a9d1025082ed02af2853a295833d043cc54f5c8a161885102bb578a39dbf54e26e8f1425c850aaefd15ea998850952c30818c905459053bae4aea7aa59da9e1ac5))))
(br 139
(k 7 11 0x19abb0fd9e95713d7ea2aa197827afd43d3d5ea718621c60a5536514fd1fb0d0fd4d8fd3bcad5e24ec10b97e9310fda7ae61a851461154590ab97ea842a6368a9197e8a2bf656af53b1412a9b21d215d99a2442a53721539193145098a3f6334f0952454e2ee433157b2c628a532d764f52d25eb925b3127a1233d4f84653d4093d52a144896aa197c9d4efb)
(k 6 8 0x2744e9bc7d17620536a729a4e8b929e2b2b066a6c50c2c82b165631462cac4aa5e122c93160a12b3d2630595c2d4ef5))))))
(br 102
(br 107
(br 138
(br 134
(k 7 10 0x12d07f1be474107124415e7154856cfd234149aac2e449a3ea307f40abe82102af8bafc4cc8b4884dccc93608970c2a31268b1721c55aafa0b243f8678ff3f4b8cf32c67a5c7f998bf1fc1fca99fa4d46fb)
(k 7 12 0x3ec50592b32828b9f6bf1053e90509320692c945864ccd1701fd3679246922a597418f8af093579bc559928b8983fb2df6ad0af46a2e45d7e22e0a15e8b648a31268b0c92ae4e67abe2622e5256199c8d0514615e519f67625caf6593f55d063e1568b12627f2b67a5c11f2749a8df6b9))
(br 103
(k 6 9 0x43481857ab4b99388fc0c282af5cc9cfa242f543490ae51705089a654612b28e8228d331f81afcfb)
(br 133
(k 7 11 0x649fd362f4cb2e52e4855733132266b964894ae60a0999895b2d41456972c990abc7d9527a97a25a9ea62909fd5a07ad3d17051313d5164f53112af53fb256624464cc44b516ad192f5116b955853d5a1c5ea53d730503791345cc55a262717a8a7a4d72c957c9ca79727a8b91664d55ef56491f2a29ed3c3d4fe4dc5d7f03)
(br 143
(k 7 11 0x13315664c4c4d99232557170579c5ea136934cc14071579469945d7e43451a25920af4c912b982bf425a1474189a7556132a0ab4504fa15e9b28cab4cbd44994155ae60b2720a0c2c9519354b4469513fd05664b428c7fa8d044c8a327683355f90512651b24486824cafe563044cd82488a0abce2f512164ab49095a1415f9f4999bdea9d2825e848cf57e894d87f4159703)
(k 6 9 0x24e3d64305057cad7f0d0af08b5cc142e55eab93c4c569ea4f457cc48bbd64e22ebf2b45fbd606156648af15e1bd7a9b13eab91c1c2be6215eab7ac5e669d)))))
(br 95
(br 133
(br 122
(k 7 9 0x4d52d4a428d0247d2294c5c4894f1231f27337155b38a39bcc5324c49d61929137488a31229d4087564cc62f1b1861844e93c30a444cb066a1f6910977db065a2bcad09e9d1394ab244fc9d7d8a311a9d8ba4428d0228eb5cb50549a66630f)
(br 134
(k 6 11 0x117098af51f5197657bf414737448b55c92d409354b4b885aa9e93224b9a8cdd2245d4f60851cdc96c5e631b)
(k 7 11 0x4b4af11790a5abb10e4de7a21d73030c34bc3c11757ae45d95f317e82e57a5d8409925d8ff5557c5e43130c34a9965c88ba545cc7c9fb2d762649d22e61a54262993dab45a976b957c1c8b82463f3527b2d0ce4e8659fc97126879f89125c568e21973f4a8810c289146993b88159d1e5a224ad92a8112a5b1124eaf4cb8bcc61efb)))
(br 93
(br 125
(k 6 10 0x8b93b314b43b9479694f1724b49d4aa1d138fcd4a0922a88afc7d51262952e41c6a2f54689318245d22f54dc6c8b91358e3e1027f1518fa5a7156813717a4cb4cb868a8a831f1968fcd57315)
(br 139
(k 7 10 0x123152a2fd4c44f65a286712b4b94c643072be2349b659314f55e4853d7ec4ca88609736346d365048f996910774891f4ab05fb0d04dc6e525450f98848a6c32c7148d465a1227f26c8d2649e93fa1c8c4891f2262e55f3d468b9a893f3049da19be42f5)
(br 90
(k 5 8 0x12eb911f90c4c2a32d40a42485730703fc3c9a9367ecbd2644cb98f8a8a6491205970d)
(br 76
(k 7 12 0x1554c67f4709e8610e298a568f3587bd40c6a0c5457bf65e1962828731cd457bf61f0d2422e62a255fa3f49abd47ec4eae15acb06daaa0a46ae4712067e9152465a87d3c369021c5261ea6d2568e40d0f4c42561e81bd66b4143835ae4714bc7c98871968712b4b9276579222e582274af98dae6a47c15b2da8a6b238192313b350fe31ab4b91363f947388989feae2e4f548dae4307)
(k 5 7 0x1fc9b112fd97c341033f1dcb3a3c4c449722af133b9152370d40d0f1f)))))
(br 103
(k 7 14 0x11f5cc54609727ec34304fd8689a9fb3789a8c264793052d3587ac842561a30deb2d3d82d926519865acec0b73b24c7b226a34c89d26586f59a90d47dfa15b2d095569722e52e1c4b52e5262549d59cd5f70f1439092d4d63e4d4b530e0f030a39b84ba4c59a349b7d825513414c4c11464ba6e1b1b)
(br 138
(k 7 11 0xe23fab448e068795eb9282568935c94104c986773fab42be9e07749cd543a0ae68f13048d25135184d5514b9c447c5866b0f389fd5a28c4ba1e935cbec504a0bf4245418da6e5e504c126c2be9e32c89cbe82fd49883157a0c4ccb27e559419d9971f03ba44c141947899f665c3c3ed4ba4c5cff0d)
(br 143
(br 68
(k 7 11 0x139b0a82658619fc4c987312446196acb1222cccb3f8274c3314abee6a7ec3c5447dcc51a26a82ae5310a30de95a0aa30d4d9fb1b12d4d8569e42466a7ecfc5a923631232d1725286d2447f56d459703)
(br 78
(k 7 10 0x43c506272120a8d8ab3261e26b1b43d2d3252b3104abee1e3ec81a44fe2630f4b439c84e2ad1462655e1f68d26e364a52d11a38d0430eaf3546c4689930ce2ab0de1232d4862e61a6e0616c6b132ab0a32ad321c58644c957dcd61ef5)
(k 7 12 0x44c2e47dbd51a4dc6c608ad3696a1853d1dc1fc97909c53232c3b9968dd0455996388c62bca3c4c87a0a64b515a2b49138898984794a972fb9ac3c21ca88deab26e82137414d533030c12e55e24298c6c79415322e56afd)))
(k 6 9 0x10f2bc878c3224ad81c1c9a87f26d22f52364de060634c96a1827f9bc3e2650451cdc4c54f182634c96a4dc9ba649bad54f7ec3e1a93))))))
(br 103
(br 125
(k 7 10 0x21e3e715d92ead09b9991f5d9611619f9832b0a960c7d2eb90a92d61a9883389343aa4a8889112bd47d529710e22b1f26248af52e9b5c8bb26c54a6a1c6a298a4cb6a6a2e6a298a5d5b1b0a9498894552e1eb354b42dcc43d53143aec48935a0a62970719a92d4c552935684392d3f84493d3d4f33533a545066a0ce3fbd44e5eb6140833a0d0710646a26629d1619aa1a9684e9dd0798aa5670f)
(br 122
(k 7 10 0x10d0bb4884ea0e6f608912bcbd0dec1939272065064e815982274193891909bcc35681be832709b50c2bd37273784fd0d17215cc1407144d774137883aed3225a790fe85a0d86107330d64191a995c89a91a93c4c8126a2ee4e6f10b40b0d670f)
(k 7 11 0x26cdeaf30c20d870f242b50c398a422a61e153215a837a0415f57409377e82a6828915751e829ba0636b506f4a8931bd122bd52618892c244a056b0f86acca08d63f50627caf1261dd27579bc99898599768d838af12254936579bc26c97a08a987c344585ea2c4dabe670782852577270b35484ca4d499399c93abca891b13349aa6830d26a818af878af90c1d6ab9)))
(br 101
(br 87
(k 6 8 0x4b48f91798c3c869ea4349510ead8fa0e7f0b98f9ea4860e1fb1f133074b52e132ad2e60a254ad09ea052e1ea6f46ae44ba1620e9511ef546a661ebb)
(br 131
(k 5 7 0x186a99893f0f42c43d1a0b59dcd4265ea4c51f5cc852ebb)
(k 7 13 0x40c970486267aa3646bb15a5c8ad2e50d8a830e6a890fa448895c99e3e3d5175d88d11a892b4b18ad2ccfa27d3213e599fc59a25873d0718a95a4cd419e97644ae423f618a941135b0c552d56935077569667115a912067a16654a24bb2c61573d224ad9f8b3244a922454922ad96c2e62fb1221dcb338856972911523b96671498fd276715dc349f84ccf65a4fc569672d85bd52f0f)))
(br 93
(br 131
(k 7 11 0x11b2324305324fb12112f2d3262e1827f23c4ac3df65aacc25a7d9c45ad26a225a992ac4c91efb988b5819291864ccc61e25cb590ab4478994b91a48d318299223f355a87ad453147c8fa3df613e2d51f2381898a34c108d4cabe1e25c8d11b0f08d4c8af99c14c92d642b9)
(br 125
(k 5 7 0x4b64ead2624f5824095a4d5ea9526a3d51f44a2ab9)
(k 7 12 0x1172821de1e1934f08fcf51a23d560e2309033d64d064e2acc98babc57855a0a64abe3e47caf18257bf61e0c957c5c1fb4f8b92e2b51757c3d670d10553d662ccab28305326264b523030521a3a6d3224f4111b215cc1446972c98f8ab11e1825cc9c57a356623e912bc974dc8c4d972c98b84f8af3bae44fc4c48890abd728f08211ab95792725ac1485318bace1ef5)))
(k 7 11 0x85a5498a245788987c343ee1e4b4389130f01c52f1f938712a61f314e8892425ac7c96abe170721e7d88913187a069d12a3250f4eabe0ead03ed2eb32a61e45c09b4bcb44dc1643070ab1567d89759cd459aa63f0f4e847d3d608fb98c3c64a1e3241e52b0f59abe16f5))))))
(br 126
(br 107
(br 87
(br 140
(br 83
(k 6 9 0x71172812563d85d45889aa596a112b32c9b13d93a2c8ec91054d9134cd9622b1314193c8446972515475064f05959bc9d890a2c4095260a429b99a0c173059592b1364588160dae4e25665c866697)
(k 7 14 0x930a1828c997b1497b3c2771f173274ae0a55d279789b4bd2b5f9f449871679134bc40c9d8a142cb4ac4998b2f1294999e44d8b2737811695cbd1360a4c64a7440b144e91360b3cfb410b93792e559035f8bf4e99e9917e8989ec0c22d4255c9d8b170ab908629e455992a3a4849b044eb24cf0f251b1506116cf0ab51a4d724859733))
(br 130
(k 7 10 0x9b2645c89929d422e4df4f93c2c24c93a9c5f8df4f8583eb14b92ae1bd8a29e399bd72a78acac1be2a15739a734798862d74a3d065e21731314508992ac5c98a8bb58c5a0cf64f130915c91524f4732542284305269512b379565fae53224e96d3c98a6c408c73d2cc3792e1233d29f3193cad4f1f)
(k 7 12 0x8689389b1485853b063e29c999884ad4f1f08ba9e7acb508911c453b061b2d13a28d4e5c917147156292113a25d4f3d256a3048cf54eb925e2067ac58f845656283154e445c9e7aa71154f54eb9282c58987f07d3c946930974d93d89946a7102c586b2486a2695895d544365689d04fa21a81c7c9ca070b4c822aa18f90b869fc50a7450b162ebf)))
(br 81
(br 143
(br 100
(k 6 10 0x1ac8311227ae4629122acc3170a162b0c4da5645d2b99a9c628bf29cd2276b20691ec6b27a2489afca748842a4c4cc6d5267ea8a2572d1)
(k 7 12 0x27eb9136c127e49931284d162aac25da222e53a84d160853a85872d1a229d8629c9ba4eab13199a0d8a28424d421a2934b97c4dcdc50a9c8360821cba40a9c930c19392b99a5c99a0c52926ab5cc6412a936084b956935c8c5142c15382267eb9095234979eb0455b15a24fc4b975870522624e0a5545d2962e2e4a16187b2b24b1593d9748992b82a4da230c68d6606bf))
(br 129
(k 5 8 0x2fcb918a5cc54608935c883142609a33762862cdd7e106c149d9f19)
(br 137
(k 6 9 0x60850b04b94594e285871520a648ab3250a3045597ed14988b262bf22e7f14117ed19594798cfc478ff2750b144fd7ecf)
(k 7 10 0x5098a5c90553c54315925f88f2fd27508a796c5c629170a0cfe56935f82832f9dc559229ccf96c3418a67a0cd197850b162e23cc31261553150b1429d264bd42c119254445cbd0a5092f49ae666324c307f508a11f526c11823049f9bb1413f3334526284c162ae430cb93052e3452d24d921673b4ad42a70d20fac149b3e4f19))))
(br 96
(br 129
(k 7 9 0x16d4fc4162b4f27cbf242284d1969921262e66a9945cd15f8c52e45cb0c2ccb99eb460b1f29e1069b8f93e10e4694a9b5f9050d14dc7c3594a5ca7c3463ebf4986f20c99a0a9f106bf628a913254ae59f19)
(br 75
(k 7 10 0x13d5097299c2ca494e5cc540959ecb6161862cd4ea114eb90b393a5ad182c7c2fd2645468b3e5e187151864f55968c7c4ae3e4ee5ea709e4f8a74997acf93849a94a12e44ad265e88b2ea9c53972cf02ea4d729f99c6495a962333352e770d)
(k 7 10 0x3142e60b1533c26e9b8f84d845cf54f0d6494b22e9b1265e9428b8cccc598d11f52623268acca714e49916b98283d882cacdea726c9b85cc64de20aa73153e8b26e8c89f89827e6e931668c9be0a7f5089b24ca70fe1fc8b53a859327)))
(br 140
(k 7 12 0x29c4589753af448516b9142c38aa3e26ca722cb330c45ae59e22c7908b50c4d8b27090cdc49a0c28642a75e828642a7618a5917370a145a9d8a14e3f99f216588fa5c33e4224ccf43a2d73331966199e628c3116b943861c546197265c7c5cb3e4303)
(k 6 9 0x61c2c47d870d2168f8c398844e62bd14eb922e2628b89b166ea1061c2e62266bd30e1a5c842e6e89a2d8aab23e898a09c61a29697a264bd1350ce489d058ac9)))))
(br 95
(br 137
(br 93
(k 7 11 0xb314e17248cf5a277ab8439669929d5f2f14729d5f0f0b9296ae4c498d55054396a224731bc5c92260a7c6498223465488909228d5c9dd4e105326af3d08787cd4234872449dabcc4246473968c7c4e63e6592f4f53912a5cc855f17)
(br 87
(k 6 11 0x98a749ca2f0b23e9e9354c53d39898a648692a91196a19ca9c14e8b92b39508a745d82c518a5c8b95e87f274ee093609f424cfa4c9230d2e491863528ab4ea8450b16ae196774ad4f15)
(k 7 10 0x1151a31f14ecb17a4863e434a18ac6c1cd9e292772862a4549a9ce3e18aa145429e6a8ac7e1ec113f85a2a1dd37236a7498c50c245e970b455421273f13768b3c9c93651e6245d420e69d1e5a2c51425c94f155e8b53450b1a3370aac2e731726255c3c90a2a538c124490a62619bc6e3ea3)))
(br 152
(br 93
(k 6 10 0x5794f32c5cabe1e0c2a524436ae63ea71261675728f0f578aba4c87abe1a15e7129e4d95e43a5444a9eb912a3195ea78fa64236a78f90f07749c6c156c60ca21d1b0f466a21dc898dc7d72d1)
(k 7 11 0xc34b428e33e6f632ba9b4c8b9539870d1378d89fa8ec387b44ae92e5c9362e54e2724bcdc9512ea7112b968887ce48d9dc8d9729729d871f12e42cc52168da9e1a196a73145ad2f19878b909d50b0c9904ba75425ca9e3eaf))
(br 97
(k 6 10 0xa73162e33d2987c64679462455f0d1425c82a8f221d3aa127a29e1a9157897274b904d6366127a629e52a4eb4443d2d868a768a46b31f)
(k 7 13 0x4c9c448d2b53b0425d4e628919c44ab0577170bb19e15e7d53b04183295dc5c67976d18c91947c499a31b26a8cc0c33c4a54f1f3988ca4e06c107d2841b58246d230d53abc1844995ec19486b55caf9789125e9311a48d22af8685393229c43a94478f64650e9930d44544af9ea4491895236aa1328d25632c10998c87b55ca72467a55c60c3e6ad18faee9eb9))))
(br 103
(br 104
(br 137
(k 6 7 0x10513e53c3c9391f14ebd878c118abd82a8c9387723e878789351c939466f82aec5983ed24834f8b320caf906a49f5464d53949c48c6d4eb5)
(k 7 11 0x1870f04db04bb9393d4c44a9365399759618c312a43aec53986a38784ba9c4bae41829b938a761a8c4f52e1233d9389125433ae662bb828b95ac7c5d8bd12a4eaec378bd4bb064e08fa552ea72ec0f2958fa8c41a758623e65a5c8d0978f897127274d89753b044b8974991a4ec4ee5f5140ad57319))
(br 101
(k 6 9 0x116b90a7c148ca2d7212f1f21e0f31f4bc65861870f89aa4131549731f8289547c25477a394f13878999e499ae429c978f899c1498c8513a3aa632af20a86840b0c12f5140ae6322e4a72be26b5)
(br 98
(k 7 9 0x113304978c122a8199a06af0a757861acca78c83cabca38f8a32bc41b06270f08160986988599bc57ae45ecdca7938c1182b910226cde42c8353abc54b0e3e14e9313698af444a8cc109b3788353abe2705)
(k 7 9 0xaf0712055e61c3c979861948989ad460841ccd5e1bd7618298ccd2e177510539dd533127ac1879191378ca0453d832f5a9051870f304bb08d5389929e32244978919ea62a782abc4649fc56c29088fa7ca76091957ad626b9))))
(br 101
(br 87
(br 143
(k 7 9 0x82905a3a849eb242568e2850e7f1055c9138baec829054385cc14c93e89509ec654287618a132428673138bb1427a954b96a0dea92451a18a9ea05212459220a4148294d1b4f242262a982cac98a6690c644a88cd5c91d8d6643d232469548cf542a7)
(k 6 8 0x1dc4c58a5d8492849153cf429d2b191420e25c9bd7611747629191927711a4891950c5446992509233d53c4c53ca729ebb48632048b267aa72464f592bb19291b162717))
(k 6 11 0x2d4919514863214a4bc6505988c989aec29f195d9862464faee27170972a2a79e82554e4baee6212604fced1ad121a98a2d76975c88fa329720aa72d58617315314bb0b545a9e270f))
(br 97
(br 104
(k 7 11 0x8ca8c24ea3122bb37c144664e20b273991913248c1576ab1421bc651b5224e896a449d5db248c846ea260842cacc319325462b32d2b29dc6c246b2c182a5c12e25e7aa796812795a5d46a711f4baee321428fa8d931709d8f9135d8bb09d5dc7d2e28c21c955d947190bd5dc4c4c44acd63696946143312453a26aab2849760c7d4f0f)
(k 7 11 0xaf45c304af53c3c27e3e176828bb1924ba8e331f2324ee7a23f1b142c189c3d4eb911f11f9890250c4e1e3245d9460814eaec50a8d92284bb2a4648a350a760b1f13a4c5198d82763ec95d8c9285470f538a7c3c4ae2e254b312b50a9e4f19022e8f31878813244594ea193c4c46437907059882a507194091314b3d14a51a7b192621e483b5c15420834ea048ca7a44e72a164c7d5ec5))
(br 104
(br 137
(k 5 7 0x1827745c1dc8787c7c49e3264a46116692364ea14bd878b511a5ac3d051358d93a48b263ea7)
(k 7 12 0x91122a7042a9e32b91031514bacca888511a23593199da9d730f0974a8ac90b9ecb49ec154e06f25e32244c18288289d91a344ea5e62a74d9312760f73b5190f513042a3311824acd4235833d8793d82a7c2ac8d9e8c14c53d8782d54697cd53d648c11514090aa30da4690a1acca26cbc46cf63246cc182a9d731f))
(br 98
(k 6 9 0x5cb054e1524c93aa798c7c5388157c4c2e54e172a78f8af5045ea3ea745e26ab21a45e3e11740d06262050d44c8c88189abc5293a274b940c7d4ec9)
(k 7 11 0x1830f26c53a94878c925e5e22ec98991725d2aaf19291923578608a3a8c8c2655e10e51d44c153c663e14f57acc11a779d85d57a9c25d325a93d5388715e9ea9e9f1f8785ac7d170c18ca4613d4551660cee1e102c941490a631b122c18fa9c48d1a559922ae48cf4a7c561e4650f4c88c91524f3d9187727a6f87a341b522c95389ec8c2467ac98babe26b9))))))))
(br 129
(br 107
(br 96
(br 98
(k 6 9 0x378954f84dccd5e2354723099a6c9f2be7a13e8f9333459e8351c6422d3e5788fa649e91ad151c1414ad12d89aa94da23ed145d46bf)
(br 103
(k 6 10 0x1ea8fa5452c85cf52241cf59091f51a845656d1871f50849d873d5c8a36884ac9c57c2deb0514247d46bf0d14697e28d42115519f451a8692242a12fce2242a1266af28d0620a8d0b690cf57319)
(br 78
(k 6 9 0x9b06f4d84dc7d4626d7ea109f2fc9a2fca33e8832fc5f9c54b1910b13e51c65064843892d4accd2e254a30a38fcfd4242d7ef509728e5a2673d28e321371f42c96c657ed1)
(k 7 12 0x2842a63e97046d353d8c91990accbf2569e83d9072d7a84f507338cabc15f231a2bf83882a84a52e451abc14ad11f46dabafe3246453e32af1a2a7afe162e41f45ccce9f198a824426e7b335084dccdea4cd2a6f10b26d199e85049af59684860a8cbd57a992164d9921373d9189b4dd55137415f93d2fca6c84a38c9f44654628e0a4649b1230b5fb463e93))))
(br 84
(br 144
(k 6 9 0x15e4f92635af47aa4a1e52d6589d3d495618af2f5724945c85ed65971967a5c3795e3f8bd498b932c4ad868c93352d1f92cb59e24a7aaf4929ea0a638a5e3e4659ec34ea844a94224aa14e95ac9)
(k 7 10 0x96bd46190630e6e53cc525acf65c64948c32f6161c4aca862a186a162c949288fa24711124e99ea1619720569fe4b1547d92872464944ec7d925046599e47ccf61a865a951258a896b0e3e4659e2858aa3))
(br 144
(k 7 10 0x2fc56b241598fa859647c9dc948fc2d7e1228ac95927f105488f5464f22170546482a32835c91f5f8b92b592931ea8c80de9ba090b92c7c47d3d40a17175f9190fa3c94b2564a745092582865a6441ae44ea8632cf)
(br 72
(k 6 9 0xfe2b49ea859ecb197231ea51b244981fc9392c541bd3a3d5271f4d87ac5d1f037cb64a9b23e9385afc2e62a53e1642dea1ec96c2c3e9329b8f91f33c5263e13b4f9cc2e4b05)
(k 7 12 0x99254c22967921705216bf3884ccf251b3d432d23251a0a3d5254650b1c57e4648ca0ac503e8f538a729b8f92528b1985afd021398fa56c50612050719103256483c9bc1ee4b394cc45c3dc9672a350a74508a13258a2967f5144e8e25e997338c86d23e7f828c51266104da064a6d232136a12162753681929fd7e2b462b24b923e92895986da0c31f9a92522d8a4cd478ca854715)))))
(br 122
(br 103
(br 96
(k 5 9 0xaf41c645c8498714b895519ad422431942cb920ac541c7c13b354b5430710b8fa424b632bf)
(k 7 10 0x68c7ccb13a25e431923232c91166d1969072e4b332e430f25a4e856b2ea25c92268c141bd220e29d25a9120e26a878fc853225a9d68afc628c54185cc850f172838f9212e4c5838b913a4191a8112d24f218c8c32b741879e5661332d08d5c90f28f194cc84916588fc3c2167f43d672d23e22e0e4652795c8542af))
(br 95
(br 96
(k 6 9 0x4ca83190919ea6c24cab3886f06f96c5cd14da744f44dcb62e25a9512a43a6c908952465a718faec5753d26f2d4c84990f2d68814275275232d8bc2c498ae9f49aa728ca753268a2ec5)
(k 7 10 0x15b9095126d231f14209996c7c9483aa6ccb96c5d230b31456e2e839176284a9224caac25e4a2448148e2e9b8f8a12449724a8ca5b1785a74266826891714383846cf62e25a8d2b63e41ca189aabe831f36a664223246d045168250642711174d88ba1f2d43b453a3449193b48e4a08d4eca52d68c1c94943908a7a3e5b17282256721044eb447122e68a565a254b906d276827190c7d22bb))
(br 87
(k 7 12 0x50c7c25a9587acc4850f50885a851e2850f59a748fa2e83b144f5054849e92390c5c9e88bc86b626ab9141969e43ca569f0f598b9122609733d25a25a9760a543092225583050829bc974d8489bc8d25d5a13230a34ab25d2a0da9723573218f92509b3164655a1f3d21e96a54ad8952e55b43d1a11a4dd1d2e55c860ebb22e2432327a90c5c504914a899828264f23794146d1e430f5d882aa58acb)
(k 7 11 0x29421c85a5e3f0f08fa6d2e4b49d3152154c1c244c39698acb0de14390c654a1373d486462e51f1328bacccb1a25c84b52ad1182b98f826582b959996978792521f2d21e6089d184c13465a9510f488a8a74a09e465a465a2ac48d369760cf44d91e2828d878b95584cc7c9b49460a54cb08b2361eb94bc860ebb))))
(br 131
(br 93
(k 7 12 0x48c97324b5123a4a4a5a89792b2d11f9696a64c95a2910b33151a5a848a42ad4b89ecb5192d5255fa94909219299628b255f8a0a349712343d1a4bacc2468abf4a88b12290a3448a5c48919a8afd5a544a93058aaf1565a855cb4c913b196890f3258ac316a9a8b59292526b0f4650e3052a11a5ad157e4944652546d164209346446a830f48e4f212468791f21eb34b9565fb067ab9)
(br 103
(k 7 9 0x2d44594222c4f632932fd820f72130490a2d6ab909f22d42254acb2c4d64296a85522e420676bf5ab0c4ee6a938a12e456973275a8629166f28a2d676831065c98a1e4b559d2cac8c5a2b2e32106a125493ab445b144696a234b59a88b9eae4508b90b38ca54c5a2b2e1eaf)
(k 6 11 0x96b0cb51a25ca3e344b9608c12d448d151f57a4c4a52a92887abe7a4f44951e57c855a6888cb4492a320e293244a19da3eaf26a8fb0d7e9d0bfa88a2abcc354982c5)))
(br 95
(br 140
(k 7 11 0x26443b444bad46882568796c2d6b3727621e9e8f8c52424eaee2eaf14f47ca7a4abb8a91b11f49abc40ab56a4548aa340bb8fd5d37a78bb8bcf582b923e8b98a47e2a12a4bc7d174e89d17321012f5996cde164d48ba6f2d8f89767a8445d3785a2a4552d8fa056ac3)
(k 6 8 0x11b42c8ba1630d9e4fd760a18bc2c242b98baed5e45c5c99e2e616b568c94282992457660843c95154d56a1fcc504bb3cb9858cf9aad5871f))
(br 101
(k 7 11 0x8caec5d92e1214b84b6325ca5e3ea961c3c8c84bc95522329721d6a46428632242bd12b2d8fa5c438a94b8979288725e32b561b3c2d49797864aecc58b896d645989562d14a58a0cf496a5521a3c3c5d98b178c82859f2b4f45084bcb52a21c4f4712559e972ec64c50ce8b85aa0cab43d3e3eaf)
(k 6 10 0x173171731f30c3064e5162e20b2719228d0f50b0e3eaf093abcc3828b32e40f2b320d0250abcc18cb3c1864f5731f5d8255465a90521e5a895829ad771f20a4b91f60b0c21c1ae3e975aae59ed1))))))
(br 96
(br 135
(br 95
(br 122
(br 93
(k 7 10 0x4d41fe433d0da1e47f26a6d4c9224d5194ac347d88753885a9c50cfba8a7a714886d1d4498f63f9343d90e2164d3fa9d3228e4b90f430b6c354fa3c648fa870b4acb41a335464c53b8d114e632320eea79ab150e9d)
(k 7 12 0x25616871077da822ccfe9318a27e6e1fc3e98d4ea309d8c8a128d9e2649bc6427487688186d2a0a75333562d2c1574f264d13eccf29cfe264fb26e0b330cb50ed11f653c9e31a9e161054e8a39561a99226fb13e559462743ba95064bd0ed10af419262649351a9d8b391f650424c7b3887b3fa9cd1232fb8f94b07f4c94e68cec8cbed9e18cb38c6a725b17081254b396bee1697))
(br 137
(k 7 12 0x1a286a42bb1265c943152728a8d12d8a7345771f276344a10b95aa4c8695e4e542a794886a4c518911f4f6a167829e1a68ce63e156a78a8a711a8fb4577350a71723e8b91f69693948b91f59e24caf5d85ca4ca3a8459abc2cd4216ca355d2629d5e7d8ac6455942498935d8873ec9ea8a9cb445da9d4a16616e2b1f0a78aa4cfa4e51529d5ec5)
(br 92
(k 7 11 0x46424ca72ee32af08cc555e3ec86abc234611b50f1f5dd3c1dc7116a7da352e236520773467a975388313e5b07d2353d8c88d86a5d9e53cd13ee161f449a3424d1afb09346c362a0da46c649ec1c46c35773b)
(k 7 11 0x5da9d1518b071152ee9e454972ed4e25aa15ac6422a9312abb22ac54c8935a81dd76c553c344e897538a362b4424ca71264e94e9709328cee4fc56320eea362bec3160e4545d94f8aa644b8b38aad425d42628faa712e0632cd6a4d69e7d8a89914e951354b52b4f5dd16321153e92a932ecc522a5d8c662a9e1aaf))))
(br 103
(br 122
(k 7 10 0x176939139aa7c89906a308351b144187da5d3eb90979d90e25a90a2d8627c771ae3e1ac4b66a62a4e8b8385ea644d546d109d9ab0e264652d7da84359f6458c51170b4287da3f0b068c4d054189328c8b50b167214645a864e22c45a76618c320e3f0b0c38cbed2ea7)
(k 7 13 0x232a710b9e8bd8c82b2839e9194aa5d42c314e28cfa1071f14545c1d1357b145d8bb8f89129c8f90d122274fb3524e9ccf5425ea8c274ee43aee2623e20d7a9f226a320e7d90d4f53589a844194247d0d4ba9d86d12329aa2a12127735415165dc1cfb44d1a186539192bd6b132524ee32fba6827d165dc1c29cc35095f130ba1ac974553e8589f5dc7e7a1768acf4539a21a28d3bc4e1ab9))
(br 97
(br 83
(br 122
(k 7 13 0x10b054dc3450a5d9664f53f1f3ec2ad2e5d93725a4e4bb4f4ca64c7d133f8bb31cd43f91f4b8328ea992748523e7da55771910ea392113b351f7390a3136365d9f72d8f89d21a4b6b29528c86a3e53e5b0599aa49b87d1429d9aa7247d379684b8fb5d9479ccb67b0b)
(k 7 10 0x899133ec349e85dcf60e4ee1ab9172868a3cb52907d5ea8c2f62a94c4e3212d3f97a1c4329fd0a9512a4f8670fa975e8950fe7d13f592950b190634b8ac98d46a19ebec4b91f4345290d4f5232d34835cb49dc3482a26216839e90544e1a7f4282766a4b6669e98d0b50851a7a690df4525a254858cd657ad1))
(k 6 9 0x2744a9064e93efb12a14396a5dea43425d2af53f89512f070954bbd53ab307da5d76b912a559062e57612a102957daed2ed1))
(br 83
(k 7 10 0x3264e8691f44da29112a8998aa521a62abc7d9134ecaf05d4bc7e7a44d3b86ae4898316b64b462d053d8fc14de44c62c14244a53f9ad5616686c1c2ccff1f13d93bed2e08722e7aa513d38a445289a4b4ea4d50b0fb209fc719ea5592f5)
(k 7 10 0x11b1953d2a86abc12e992f843a64fb8987da5c8729e8b92eaf4abd43ed135293d4147dc4dea08d389454ac1c1c49546acc3d4a5a795646c4d5ec523e255f61dc2e90287898439c493a6a5f2469ac4c9aa54598e247cfb4aa5dead1037c3437cf63e2a30d24e55cf5ea20f3b0d6344ef1f46889aac86a3e8987783a355e4344f50a43532f5133265ea435a31f0b3a284cc7cb39ea1b071ea93bed2eb9)))))
(br 138
(br 107
(br 140
(br 153
(k 6 8 0x15e4ba6c2bcfa8b0a55153e15e7d0fe57a95168313e13e7f5295e11ac52847d51d244d8834587d2964220c8fa5cd64387d51a9c4348d4f90e093579f546b9)
(k 7 11 0x20c419732f093538fb4b87d2e4772f51611a9f29c4f88d6793d414de8b14e4f8b967a5e8a25c3e9728b14ec39087d0fa52a2cc33ec648b34b94227ca17da9cff271274d87120cb9a5852d669324e9b0bf3fd3cfa48490cbc49c4c414ff4f4590508b829fc3ec854eaf024d732f173270cf5092633c9357c4d1f3e8af0ba4e8633ea854e49c95c7d862fc1f5424fc9df6a3))
(br 134
(k 6 10 0x17e3ed9e3f8712e47fa5a5c13653a447f918911fd9208d3e9fd7eaf14e4d86b26e461e5f626c4894aa764ccc5383ea9c0c6933ea364614e656489345d7e096a94ee7f07d9fa4df6a3)
(br 98
(k 6 8 0x1fc4ad1346abc46a8c53822eae8d5792b13aa751c141fd1a45d46bf13e2347955c9eccd1613e194a153c9d333f8a49dc46a844f8770fe7d9f87d5fa4d46fb)
(k 7 11 0x42ccf1fca5a1c4595e3fc4c19e85bed2e1f4febf09b2e91a45c3fc8c3fbecfaa322e999332664b5059398d4e15e51a3427e767f1263f89a41a6e3e25d274cc5f9fc3f8a494e7f93a8df61169aa8c18c8b53abc18c7f48d4e6195f52c7f4589f13e7f7dc9e273d08b25e0a5f8a3146bf146fb3e913117052fc8999e5fbed1ab9))))
(br 95
(br 137
(k 6 10 0x2563bd1c5381dc49a8cfb19316ae07d599fc2d6ae53a8d424348c9f4b507d8c98b572563b8c6a757cbc468b33e853abe7a1f45da35720b33f97723236abd061a29c5295e2ccfb570fa53a8d8b1f)
(k 7 9 0x2d4a716a2ed4f1918a7d85ac6e331f0628faa70b259ad41f54e5ac7e320fe7d07d49ad4488faa786abc16a8d14618d5e7d978af11b1b11abb8f89309da4d2e8d7d88d08d408c6b509346849ad55e0ee915dd3e1ab9))
(k 7 10 0x2e42950d22652b1486ae63e1195c82e47d51c65f71f61a9c2270d5c91f44cab23f0511b1962abc999195a88d41452ca757ad62610653abc2350eb90a15195f1308d5c8b98fa270562852d069729c53c4c89ae5f6cf)))
(br 103
(k 7 10 0x28453ad42be0a284b589c3486857943138c8b944e0ac521a47c8fa6c47d3625d4ec32e60a2eca323f051274dca751a8449d464f94eb589b44536322d54f8694947ca1142774dc4d91f39a9e26bf21a12daca54344b94b94f056189b4dca49398fa9e26fb)
(br 95
(br 122
(k 7 12 0xda435224ed446894e13b211f60d148d454e4ecb53607f30b441b47fa88c2a72766a2649086196a9c51c4aa5c39936a796bee331f07f5990e4b89c85dd4e5b1f5384f25c25d3643cfe6e4dc4de1b2d8bc2c97a6e4bd378c80c2a39bb4439aba5da9e6a0fb3fd1c57946284fe8fa9c29cd151cde72c5)
(k 7 11 0xa2a5b190a75d830a1ca7858a8b44a762c3429c5a94f1f8c89542cbb3141de3ea786abc7d8a726e4bc2d1f0a69b63ebb8c89dd442d4399b536a7053ceea30b25e54676bb86ae45c9a28ca1a068aed663bd1c3e942a7466522cc871265092b57a9c51cdd8a4150d14e1a27f2d53729cc24ecd486a521fc9b94ea39a8539fc9b94ea39cb163f13))
(k 7 12 0x7a8c5254b93d5f6bb1a25ca1a7a882c9c68a1a31535559931323282a1ab91218c854633338293321ca30fe4da67054865af58f90d242f512a2844ab24fb51864cd626908831fc232a8ccdea6f13313b2109a5dcb5ea12a1bd0a48cb5a35904acb5eac982c7d86a71138f90d5c8b312d464a8c163ea71662ce2e4b429e6612ea72565b058faedea2328fa268d2ad8aaf)))))
(br 93
(br 135
(br 122
(br 144
(br 84
(k 5 8 0x47cb91328ba3c579728bacc5751757b2c8f86146c65cb49d25a4ec7c4f93b65d451aa7)
(br 92
(k 5 8 0x56a7a7111622ea245ca706f59abc8b9e8da22e5395e45cf5228d)
(br 72
(k 6 8 0x11f2831311a27ce21c62ebf117294af9e883a2c57c5ea2cb06f4d63e4f4ad3f8ab1bce213a5f4ada8cc4ad9175e4d73d13e56c7d1aa7)
(k 7 10 0x10712a31c7c89a3c9688f18d5a12d1abf23246acc8c9193088ba367acb037a356615e09aaf3793e8d53a148995349e3e41d9e23eadcb43f8e35d5f8af1859623238abc5ce332d2349a9474d55e5048c91b4796c7d4e6d14e0de9aa3246a9cc611ebf08d3586327e3e47a9ce29d))))
(br 150
(br 104
(k 7 11 0x17e518a8afc176a30515b54cde46cf54e911121962354e859ea64087acc7d3d50d2e648890e22ecf52253c27eb31f50c46cf4f2951278f82ae0e4b94e43c7d0bac9270eecf12a38a5c1571f3891aa79e86307139a3431a1d7e9d)
(br 72
(k 7 10 0x958f88b83c1446a1611b472e75121b5b08da086f51cc9a8c7e0a18c4f8fb31c9c7dc2c3886b5287164d467aa70fe14a958587713e27751539ad1acb2860ee43bed1729e160fb38c5c468e215c873b8714fa9ea2bf)
(k 7 12 0x5390b0de8d59a646586f3250553aa44a8f2112a74e992282b313254b2c98912648648df6b56c5acdf5154a9e0a510a9438a090b9ea64be2657e2a5414a8a50d682a82992a5960a321d1a9d13d4151224610f3d414de8d98a64c919247d3182aa54e611962a487538a89e413e6b3ed3aa79e84fa757e71)))
(br 84
(k 6 8 0x4ed149ca4465871232b929d0e2769ca6aa75188fa9e0b510e211aaf4a8a2abd05658a2a5464a8c2768a3244ea4e6fa8c154f31)
(br 78
(k 7 11 0x315390a79ccc429e62262a79c86297c82a9ea2891194c57e23c5050ebf6289ca3498b154e4642354f310b8a9d1aa0ce425c828fb43a354f5144984898fb4f48cc4d4e4c57e4f4a7a89c4388a890b54662715f8631565f9c49ea354e9128229d1a2fc23cf2247455f9c47d8c618e72950359c55646891234875fa9c234c59cc4e6ad1)
(k 7 10 0xa70c586d04265664a99618a2bd1a9953cc44b913518cb18b134f92a53b4448e0e49e26a186d2366a0c93892abf11a57b2c459275450b3693d46a9e6244c68afc68a5491b2c15d98a3f0b3687f8682bc8b9ecc4d146a9e7291)))))
(br 92
(br 87
(k 7 12 0x9e83bcc51b0704593da08772446d1bd4e8d8984c8911b54e8d8388d14e23d1fa08cb8b9b6332117e4141331936afe3e122bf86840a344651b212824d61a236c26d053a361a9189c545690708294e0e89c355629e53c340eeb33494f070413b828ca515458531746f53c4d1aa9)
(br 101
(k 6 9 0x15244e2a236429f25c8389f28a46676973590722f311194b9195acee4211943533150ee2353e9113b4bad57f510549dc46c1d9e41521115869218cced2e8b)
(br 143
(k 6 10 0x11e3baa42266d2a6c2a0c543ba0f21056a9c539dd524d51990c6c9a9192b62a46430952b58688c98b4d2b425e770d518812467a2ac6196b4d4f6421b436c544384713e7313c6b9dad57f51)
(k 7 10 0x839f6912a4869277da264855183ad42ce0e49d317d859c1d9e43468cf4262fb4350e4553d89a2c4648d3162686c6d4e85116598a92d5215397e14ea90b329d6a5fd4459851d454e5fc561a26a628bf8d916871dc27a8a98a8d45a9e2612954516a92524a5164bcbfa8ad60f3b))))
(br 137
(br 104
(k 6 9 0x43a7ca711a6289f29c4ed1a62a1e8a9d0a7429358fad48fa6238851e6294d14274ee53cf51a0774e9173d9390729c7747c53b2e6a91)
(br 98
(k 6 10 0x8d95e13a5490a205268708f54abcaa2f48c89d49a1c20a0e5f830aa44693a818cabe8b411865382fd5e610bf53ce53a193455755331)
(k 7 11 0x45cc42253b1f2f4468b52a61a16a4ea9d4a484951530d57acc4e89d4852a2449d988a52644c94e91126b5869152d43b9269d132af8cafc4f94e3248d14f3d14f0d488990a78aa345387954c344c94e9557b2c9aa52020abe528d989354a56a21ca713253abc10e798f95e8115e2bce221caf2ad04274ee4595e1dca72be1a918a8aaaa446a4432cf229498a451a8d829561554f27f2a4549228d57d7642ad)))
(br 97
(k 7 11 0x47c4a896a563ed115e2551e17a0e21849d8cd665a95688714149562c1c47cbd1a32d3884ec7c98af451c40cf44b93f5968cb52afb0ab152205072624f5031f4eb258a2148f90b2d03167b3126a18e5b598fa75a24653d4c48d831cf5314ec7c41c891531915248ab6b210238a7431a4438a167b2d1194f64e968a998af5f6a7)
(br 87
(br 134
(k 6 10 0x83b145441e6a32d10e3cc54e2b32fc459920e28b548a54c8c92a27148b2c409522fd22a713232cbf4889512ab3192a70ad82b2d5331)
(k 7 11 0x9ea9c1228d53ab437882a344c53abf07721c814c53ac953b1413a36b254e12ea5314ad25a45ca790a55964b498a744080e273ada053aa706da293b4c54f96853cc4a294e714e8389034f8aa657f1919628a995f8909294852d2ad533111627b212432d2f532274b5c84a953c652a0cb98a44aaa62a925a23cb3a8838ace4e242a8afe629909898d3a4886354a9d5a192a70a764935117453c93182aa58b07))
(br 82
(k 7 10 0x90a6448bec4c5f6b33142561a8c8912760e1230d5a82465a1c53a9925a4ebee62bf13d7d98a434908fb2fc5fb153b1f14783947565f645c775fcb66217e9d13a4b43898a9d5fc644c519192c54e8a8cf4a8c645fcc65b0706491a913b90b0d9da9c5f89996b190e30d4b91f1162052196c6496aa30d53890a3415a914684a9129164a9c2455a4aa5c2172d48afe62cb)
(k 6 8 0x1c49522cb508d3ba9c4e8959691f4b67a4f49525aa756bec4c57a105a8d0d31968bd13d3889727d2b2d7d89d4148289f4acb44b52a11a4b9932d53cf63ed1)))))))
(br 95
(br 92
(k 6 10 0x23446c8446a3e812328687d9c492c8596103254355e2bc7110224d04408e229cb59dd448cc863e6d25e2be2e8589fd0e261414dc956d2b41de268d8f88bb2c9ac7df608bd04aa57cbe1a91)
(k 7 10 0x29ce240c650d246486331f0a72663286899484918fabc4c89d1327915a4ed04e290826456ad50e930aa52c7c4e93253abd0229c090d8cef1f38c9447cfb4394e50c57e3f2529cfb3bab4ab996324ee1655e8fc352313))
(br 103
(k 6 8 0x2d42d50e3889111f439231356bec8c8993ecb524626cb23e4be1a52d2715267898489862b56b1382865a5c8986f54a34b58c9131498da661949b2b67e1a5198fa1df6b9)
(br 87
(k 6 10 0x167194346484ca34ab122c947864c85661026486d5cd058b132ae091649c51915248ab5960f3234640dea740c141366f13aa740b258a1dd2304d94f134893d90b2499a431924248c15731f)
(k 7 12 0x1c64f25434c532c48cfb8f996b9091ae61a0852467b277d8710d28148440992c5056becc52092134c4c2261b6b2ad4088162b0c3ed0290a948989d13b3d4492744d5a65a448c91951a7a9086d2a454d0451d45213388cd4464aba46877568972ad2f44e1b418dae63ea7)))))
(br 104
(k 6 11 0x2e51314e0f735899195cc7c8c9730b10b5c845a9e26cb10d49d290fa1463f9f54265cd410a1fd42879ace421d465397a65d162621a972144b9671f1194bb2d72cf)
(br 92
(k 7 12 0x4652f1f42c8f8a8a431f4552628425e76a693b1274d30a431f456324a51512e368611b55f1985afc21aa94652e5f8972fc898f88faa42428b4bc662a23e8ca5c2ce32af85b2c828975f929455f64d52108b939532983815e65c56c232c65d56428d046d84cea9899415442b33b44e82a8aa61a2bc65d0444d5f150bf8685492657a1c8f9969dafd0351045b2d13a6c8632cf)
(br 134
(k 7 10 0x11529c8f94e23293142419fca78aafc5656622a93115408a131a9d7e29ccf65abc2b54e07b21cff391232911a284cb15ea712657a1cff155f849afccb23e6595e8115e4dc873f952a167c4c226a32768d9857e232bf113598bd2bd7e659fe2a0a317a975f9668916665aa444d6625d7e65a04ac8acc563232d1354a859ec3)
(br 140
(k 7 10 0x2ccfb081242932bd5a24cbd2bd6610f1550c4c89a5a3ed5a296834dd2119f1359b0c2948fa5ac34491312e4eb0c8aa4c29e161f62aaf4088594e8acb429cc659abc8aa6ec3053abe2b1350afc2257e5389710290a9cbf9683f92ebf0aca85164bb3d8620456867c84bf96a855ecb)
(k 6 7 0x12185b0c5298654c1c5f8bf2a6521fca967c4c618cf30e0e25232e2a96b0df6584cf1222a543290a733eab210cf2fd0e32caf53c5626ad)))))))))))))
(br 126
(br 104
(br 103
(br 140
(br 127
(br 93
(k 6 9 0x26ceaa91964793a10e9d4d8b91968759a3423d522cc43a3d3ab50bd4784ac0c6b2369b8fa5c21c43c0d323051b4d92640d2e4c49bc7ccb12e43c0d3abf)
(k 7 10 0x17e2967712a8b4ba9c8d8cb1967545865c9c9ba2d0f3c8c32cc45ae51a1dc8f1261ad0d3ba9c4d86b819314ee371f2764ee968db5d2ea911e1aeb332d3a32c731052c57a65a2d4e32d1b08343c0d2640c930d781a0c479ae8b4bad42a52610ea90419e53217c834ec0c935988dd244092646c8b34ced4ec7))
(br 107
(k 7 12 0x47d0249ae42052ea70b39d9161671b22cde22d2624c45c6df624c53b0c1273b0ca8bb2ae52ea924e1029f8d8a9137939a44f840c9d4ebd4586908b34d1c6f11f43a052e2742ca8b3887b205721213a8d2439033b41a5e06b50a9ac8a91590873e907472a2819dad4d20819dc9c1751a4b9031b8f83eb04bf4989d08d2fcc5358b54783cad4c13ed24206760f24ececc1a3a0e06a3)
(br 92
(br 96
(k 6 10 0x9f26cbb06f2049e4fa5c548bb4f86b4b95725d365b027c9b8fd5d76136bb22c9b9515663e978d85dc7e1e770a722e3623f7721c2d8c235ced2e2768d5d89b29c53d964e9317f03)
(k 7 10 0x879e449a8e8b00d2654bcecf229c7d995176512645893a4d3e07349c6c204d6205268b539511972713e1549e196871266b45a373b4bad49989397a4e4ccb111a5acf47d87724e5e4cd579ba4f654589517e5a8bf26d2f3d12eb18d8a392e6b102870934f91a4cafc27cfa4bac6a2bb))
(br 97
(k 7 10 0x1dd0312aa72ec29c8fa06bf4c90347c794a8bf2348117e795ea8c44c93a6d4620c5e8ee4a9029753b045984baeca78f8518e6a717e7da3e9709b4aa2653c9d7a658bb2cccb2fe069d0878d23ad64f247c9b1dca724e4868ecb4b82cc9bac9e41dca734a34ba14e3ba0665d1c8e895988d243c75acc7cdea9)
(br 77
(k 7 10 0x6f8daa49d97a14ebf8fa36a3096a3eb12a2bd3066647c2c61b378da5c8fa8e2fc545218d96f89a366e48c9326e8e9bcbfab85893b3727291a54cb09d91c752ebb0bd608cb3c84eaf444ccb2a8874eaec4997ac1468c125a8fac45893abd32d2f27)
(k 6 10 0x12d1771f32c25e3e93c0c4e822cd6b55497432cbb8f9bca891f81a4c5d8bb31e762ecc73052631c5dcec31cbb35859b1ca32ed032d13b638c12d49d5da4c2549d5db2d0f13))))))
(br 125
(br 99
(k 6 8 0x10b43c46c87cb5760ee991328759c4c4e8216273927244d0a995984d6931b4742752b2d54b0c475134e913598aca272d47562f5)
(br 93
(br 137
(k 6 9 0x1414e48f92d87a1c23f632629ca750e10ea90de46a74ef470279bd363051b498c11671b1232d3f91f0be87cb4a0a750e5948fcc5494e424d2c2a6931b08d4e89154c3cef37)
(k 7 11 0x9bc351f0894b8952c66f1b2369c89b92f1b08787a0b1f98ae425c778d832aae87a1c9ca5e3ec318251cc38789926e5c92b398fbd456cb9aba7254692244972b62646f4d5ea8787852495ab9dc2d52232895099ac9bc934d6ae872ae978f85c92e95152226925c93705097acac442d165265a4c5414ea1e6f1d))
(k 7 10 0x13735c9704163e9798ae48e842b5e3646c35e371d4b8659271d13f1335e72b51054751607598c7d1d4b8abb0c30eae25e3f31113628974d88b5c89751d874912f4d8a3d2516d78d84c5668713e5991627c9723e8798ae44b498c7d0e196954bb0e1ea9)))
(br 137
(br 90
(k 7 12 0x17a42a7c5e83ea1676a324c3fb2c6b8aa4887ba7e48a1435e5b4b418bb8ea241ae764ed2665aa427c4edaea324eb248841a8c63a9cd221cd714e91548cb24c7bced732123e1fd962ecc74989d24435e7e89196499f63a2773f17b0f07d49b1d073910e499664b54b1671b31d4e1ae4b4d6f7172214fb1b172bb4f8b311d3c9024751249d3b34b5c236891a4be296899d9f54749)
(br 95
(k 6 9 0x1af214c5391ee8790f53b0451e9224221663492f44f8854e6a72d7b88523e5ecc43dce61ea325e4b61e4984d53e26566871624e5215053a779b8871466713a77a39531dc0f6999687da4a7deebb)
(br 130
(k 6 9 0x28cbb10f519e449996a913e5398e51889196b95d887976893147521e4fccb3aa35533118a518b30b324ceaa96384de367512d23737549bd7749)
(br 135
(k 7 13 0xa32ec5d93ab3029d66852f5460b630d0b3b639828314e598a591af5518871f576890bd4f93b10a9d598852f4adbd5467921a1acc396996a910a518a76093a5ea5a304bb1825e8a3275662cd7699176b92765155d8f8f758d96a946cc4040acd3af509d5994f2d6392d166f5122bd51827566c70b9598b365aa4132f55997aa32a627dee122774eaed1a0cb54a7c4393b63acc1f5620f6f5598b35ea8cf339)
(k 5 7 0x4f8b94dbdca097a59a8cc71eeb398e3dd3e31c4c5393bbde76133314844cce4eabb)))))
(br 143
(br 90
(k 6 9 0x29cd254bfc4f94e5192e54b5c25dfe9b84d82ae46593732e3a2ed037f9376b833aed031670f5cce44dc6b25c4fcfb058e93741572236972cc3487d2247240a8daf49)
(br 130
(k 7 10 0x112a704cd129b4b826a5e42b90971224ac86b218a214975e9a479a4a8c3042a8ff3398353448892469213e0ca9f2ccce59c9b60cc44292a58c8572bb097248ea0eb2726eff908971763052f670c15d8cb4b9d430d829fc3e62a9)
(br 95
(k 7 10 0x9712e49936b914e1ec6f4c89b35d120974dcdca7b387a91b6bcdca7a883d8e6f530e1ea30aaa5a32a1c43e5a918e895242990999b92b397a81969d438954bd544e92f377f867304819fe32d44a89828dcdc8d98225c27a6c9fa8d54304734fc3d72bb)
(k 6 9 0x173032069889b2ec136b1549241871b539975196a5c5d8c354853966992a5462ec5cac48d9863da9c5d9825c9ac2a52acb4b8b12e4a71ac2752acb27a2cd468d172519e6730f))))
(br 134
(br 145
(k 7 10 0x2f45fa154ea32a44dd325faec54a5c26c7d588bb3057e2eca93066218ea712e9b18e25d6a26ccb549a642ff10f53a6e28c25d32a76085fa6576f517e5488d2fd762a426d0a46aecb51361e67627f377fa5e42b9)
(k 7 11 0x162f512f53996c30a75497a46d2f60b5c32c548cb5c89734cddfe1464b8835908329c4bd6c8dcdeb24ed73216bad49b9867a851a64b56b9fe2d497a6ebb5c8429825d92f3730c2d49728e6ed7262b98dafc32c28ca7ad85da6672f59682ccbf46ae429d122ed32264a961cb6630f))
(k 7 11 0x7baa4bd112c1096a8e36bf24293947052465f840eb72315b32e064cc4ecdd76bf8e8a313abb858b3176bf32c2ed7e31d67431598ecdcad8952354e254b31234e94796afd762fca717f3751ce451821d475b5982254737046d9d462258f5b5399628d391235189b97d76995fcc61ef5))))))
(br 107
(br 123
(br 152
(k 6 10 0x2a41eca96286f6181bc7b27e6b1b1269a93663c2d82a104cc84ac84bcad4f1f6084bc7c9592b8fa8d7305093858a0bfc4dcd6361824ea4e2644c4dd1f9ac6d4628d72bf)
(br 96
(k 5 7 0x93a9647d12b523ebf17a302a189a1b4109b49c975a850926731fe975f85c83aa4499acc7e0b21)
(br 75
(k 7 10 0xb513b5193b49ae42d4bfa48bf969692e5495ec6c5ae6e56444d365a05f29e5a9bd645094e5cb26422d43256a24c6b5cc860b1f0ac9355229d925b57e5e8c95c864cb4bd27e46c8b9ba765497264c856b0d)
(k 7 12 0x186a94141272b51afc14d8f8a6cb4a189a8d7e13790a5a10b214b6268fd6451b240fa4f60a858f89f0fea329e27495a9ec28ca924e54d342fe5a2fca95097b418d84d946b52fc2fd0a5ac163e146bf14e51ad45385350abf5195229ca35acb4648a728d6a07b28d0b2d5fd0464828656a35fce62602bf3b8fae672a311f51afc26ca342ad61a89))))
(br 98
(br 96
(k 7 11 0xa3126a940c3998e418934c449a071951c144d9264f84f9743fa4d46fb0d223f373ee3a46d1329254c76820e6990933487349d32a30c785a3627e26a9988872a31d08b11643cad4e17547318ca8440d3612b39b1d0349896a7f1b4dd1f23e4c51950d1c44a7c1ea4ba5a06990a3c4c8cc7ce681a4d46bf)
(br 84
(k 6 9 0xab12623e89a1cc3649573912f23d1f55cc49b89f8989327df60bb1d089a2eb3392268ed0485a36286268fcc55689)
(br 81
(k 7 12 0x2fc3c91f9ca33470795fa4c10abf17f4f8d8858fb2444e72525139385f23eb649d398f9470d2c92269306d1145596a3a44e8244e735b5fa2489879a491f9c9395249cc7cba17c6d499494e4a487b9c974508be935f89924c286268d9398f9eca4913969428faad933f11b1ed4247c9d23e34a849923624e269393949e3e8955850a3e892368fd6489a3f4723e89a4d7f31)
(k 6 10 0x2660a50a9c4e8969434724e7e12d399a49d09cc4d27a3a8439a666212f9ca4e4beb649e626f069969ea45d1b44d434709f9ce2693a4d12ab))))
(br 133
(br 96
(k 6 10 0x4c424c9a44834a9c892ed2454a4e8198e0ff2731e633709ba6c93a96a7a4ad416653d64b98f86f28450b1e630503fc9d3663bec13a50ace3624d8e20c47d37aca6c90a4e06bf)
(br 99
(k 7 11 0x14eb508b5a83c92b392b24a8d72d1529ccbd5607d47672ab5fa2425a951132f5584b49344846ce53aab5fcc493a6e41493a42c911d3ca42829bebe3d493126438dea10934cc1450ad437951224ee458338f24149b265e0fe475134c51249992a11033a87949a6422662127379ca757eb3)
(k 7 11 0x2ac7db0cc908b378fe46d319b821e5e8b559031fc8b272f564acc1bd5981855c9c5fc0c3ec962b303379036491b5391f22d5640d7f494488fa92671fc45939227493fc9c22c4de729d3797e25b39143493fc0d66b5)))
(br 143
(br 81
(br 78
(k 6 8 0x13959cdcab0ab0f640cde72b51322073744e72bf206ad9379fa42c916a5f982598a1102b53254f19)
(k 7 12 0x1514fcc92f93f233514bae4489722567b50afc1732b8c97e1ec82a332b50b048c96620a9ba32c12cd4223460a056a648c14cc206565986d2d5931b4ba9c0d3496093708dcd4819bacd4217d51559510ab9fa62b902dcfd2ec18289c9ec9caa2ab292815a848d25391139c84da4a849b9555cd457e46c42c14348aa48cb445e66818b52fcb94dc17cdaab9fce59289))
(br 96
(k 7 10 0x8dacc4b9ec90a6c8188da9e9226b21113490a71665f8dd652f2d0aca6c9392ea7a4ad41ce364351b4b85c9429381afc5382652ea7ac9721664da244dc9e630511b1eca9a069b9b84d89795c9c4d97e2fd7303498408ff2706f284ff1b1661ec8195a5d4f19)
(k 7 11 0xab09d4652ec323646d5624289a865a40c4ec6e32b312e4851329d66c914e8189b8819598d9bc81a0ac9a4a6c82aad125248ca7434a9c4e88799905236a7a4b24539ec8e93faca0aab4b82e5272a5123fc6c8291d9f95927622475acd2636970c9566924e5190f7594ec0d66b5)))
(br 83
(br 153
(k 6 7 0x146b54c44bcff8d86b25ea386a329725e26f1b508ff4356a2048325c9310e4988720c8b2ea8632c1)
(k 7 11 0x8da5c4b992b90f54692e1027f50992b30a490a698d889c9d1b44840c9c0df1b5ca15660b322e33270379ae5e7fc6d2eb515645c3090b1b3d88ba26ab4490d2969dc64348d6379ff1b4b80de998c8ff25a8d9be0a5aa14f513b8c8ff89837cbcff8da8566c701ee6f130ba37c6d4203dabe97c4e92695a8a146e0a1d428f1b3aa8632c1))
(k 6 9 0xc116a2fe071d03257f2d518bf608c17ac5c4b8c12f5f64ad379087faa4bf98c6c4dd7e0835192e5f2a68b9fc9f1428190349afd8319))))))
(br 99
(br 122
(br 133
(k 7 11 0xa90be891833718259cbc5587f23d3f54bec1e52a60afc59952c908749c2ad0f2f43d1208f3ed0e61aa67e08189bec89b24bf0c389cbc899567d85f64c9c5399621eb6a1c3d673914e29e6e4dd2f5585884a9bebf274fdf610e519622a4894abec9c912b312a5889555b2c548d21bd3544a9e1e236869966910e2fce57f31)
(br 98
(k 7 9 0x2ac39a4ec10a324e26b326e898bb8789f28df645d0f25f1349d56891465488ba264be3a895597f492365597e20c43a8ea987cc48687d9474bd56891f65face2622429d66811425494e2268955d1e1f39)
(k 7 10 0x69039c4d5656d31097a0b061e890ba46b2446d267f87944c4192f1bac849c350f3fc8d8ff87cc5121665d1f459a1e89a159221a9721e1f73f86a241530d4bc842a61f31a3ac44b4974c4d21653a25d6245cab1498d947939498bbecb4837cb6b62767221cb111b9aa56630f44898c3c98bed5254527059d462e50cb31135b87a272d16654c6d92bb)))
(br 97
(k 7 11 0x43c2161e7b0a12a8559693a2770d8da5c21e82a650a21419d328c9544e53a2650b3150acc4c8d221e8350b048992d7d89690f50aac82a1ea7988a13eca76089ca74a908f7da1e9925e4fd2f37a1ea108b1fca79dab22348522e26c959c2c25d0d10a9693b3153a26034c3d2a977daec26469469826494213b286630f32626f7)
(br 127
(br 123
(k 7 9 0x32498c1434aa4b512134a9c484f650890d2526bf0bf8bb2c5392b5f8b1284a965c344d42fe563ece5122fd822a454a34a132c4989365afe624eca114ebb1622c4fa29cd21a5428b157989424c4d22d4a13ea4e4713)
(br 98
(k 7 9 0x20a93285490a114e59d260a5257f2b17e50c3426427e83adaa60a29d420a189d5c306268dd257f312264c43490ea94188510e49a748186d49ac439a857e14351142c1093368f66953842a6440d0643a4d6719)
(br 93
(k 6 11 0x2766905a9f52e0fb5b91a62bf0990bf38a4cfa0935f90e7113a4c97ca7a8acc9189598966cb021e874cd46b6538a75f8a965c341f672a490543cbf988990995fcc464a928913a2ae6f4cace7b13)
(k 7 13 0x196b51124291b4b83d92f195a9a490939486260fb2b4e52186850cac8dd6e3211345a8455e3287a0c44906cb0671548ca7596bf98849d953b24703035a5e063d84eaa32b0d31b49afc959194c6760f64588b4bc649dcc4d2a712345848d17391433144c4c3c8794c82075146e32832fd2620c6b116570c2932267f508bf20c2a916a125d0eb32721164f92723142b33c91224c8b10a4ecc4b38cb2e7ab1))))
(br 137
(br 62
(br 123
(k 5 8 0x4d6822fe7289065d049a926a15fcc417ea0a852651b0421eb1458bb4f9462fd2616c4fa2d4323)
(br 133
(k 6 11 0x1424eaccc127282cbc64939524a4ad49c8b7aee93a4a8452556c99b93182859ce432cc5f73f19613a60a4cea5249b96528f499fce542bf)
(k 7 11 0x20cab27e8b2bc8c6496a4e4f289082a46573c8a124e322772324d3215c8524d92b308b2b8a30a12ba2c9ca8265aac55885418ab4ccc4be4c49dc649d99739368508571fcf33944d1c918b5292c94485a8de9d12699598b11969d11617f193253a4cc8c24d322d69289a3aec1235faec48e32b1132b342919167052fd26c5)))
(br 123
(k 5 6 0xb5958bb1526b96a244dd4287b04304cb9b850cee1f31)
(br 133
(k 6 11 0x12d41460850d2567370ee1394c512ab6585596a93102a12a4525424c9526f59859a84fb08998a924dd2d9caacbf3f0ee272abace6e4c60b2f13732e6227ecb27f2d9c82ed12ab2cc42a8692bf)
(k 7 9 0x204933245a92664a24264c942acc9d94265912284bf17ecb98d1ca392f4752dad8449dd0f13abf21e2352d44cf66226566bb27624c15662a1448ab126a16083ca4d664b4419565fcbc409273f27696c3eb652450a242fd2646542c11063045f508a15fcc68ec5))))
(k 6 9 0x97afcb332ca489d65a1efb17e59a567d91743c2ccde2a51e5fcac9b88987beeb6c50a952482a3ccb9f97e2c4b32a4bf43df70b)))))
(br 95
(br 93
(br 122
(br 100
(k 5 9 0x47d1b286a3ab68fa2e8da5c8da3e21e1b62e9996acc8b885245179683bc0c81cb67323)
(br 92
(k 5 9 0x19d1b1479088f8ff8ba141a63e8ba36a23fe3697103b393751e424f6372304c99642c1)
(br 76
(k 7 12 0x9d24c25b0f47d17bb92c8dab6ff21e25a89ce63e2b7218bacc59d039b8ff33a2e4e89751d179691325b0f23e9bc0e722751b136b1a271711b2767aff90c8c8591d12e53c6dfe13f3711a968caa78f9672544fcdc43842a74bea787cc445e5a25a4d2743ecf49b9d6420db2d07d1ec8762996622470344ca390d99bfc3f8973e8a3b153d43c3c3fe664b887194752ae6fa3c5e82c1)
(k 5 7 0x28a7443cb3207234e96421f2d4a84bd54214be4bcb5621318da5a953069269))))
(br 127
(br 143
(br 168
(br 92
(k 6 10 0x1352334d2333122e18d4e7b82248d31a9c40d129b27ccf23232466622066b9191d465352068b9b44691d4d51263ada5c27d1a27eaa26632c1)
(k 7 13 0x3390e4652e4d18209942a1c09a554c9829759d2449859a64894f8b5324992344c9c52e09929a7d223dc31a5c6095b54d3340d12674d919305034cc2a98363132649135b4384d9264bac4d3370da2c49d27d12cb08d8c99227a854c88e8aa4c5966327d120634b9133d09731a34d2a7))
(br 58
(k 6 10 0x25cc104b98337aca644b966c91124b966235834911b4b8874dd661549d9193760c64a6a462ccaa2cc4aa5d3a3255b2b64ac8def39099197194e88cd5c4b926991a58225ca78d8a9d2559415ef31)
(br 36
(k 6 9 0x5553d122c911b3dd2e60ae425cc1225729ed24a287d21e5e25d232ce7b190b329c9f2a835c8cb30fa974e84ac8def39089609194e8b914f198d9235549089fabc15ef31)
(k 7 10 0x43a741852a5888d21d3b193242a9239c8f746e628909f449929109f339317bae45c94e56cadce5122c67bce6462745cbdd1b9889d5984f89f98ae45c91b4909f4a91b19608aaa6a9ea643dd1b44983491662549960c6456d125989d3de473908da252a65882a6c9f5ccc43b67))))
(k 7 10 0xc50f74fcc443acc3dd3e59a4c918f798b2c4c89b5c85cb0526173232a21735130643378193148d970d12e59891a6c546629f25c56d37a888731443c4e7ab3ab9472364c53a27d824c51b59d5c2ceb69749826e2e4e53d4bc8c608546468f182872a8a9d44599753ed6d2f378184eaa3230428dab1a89534ecc59719))
(br 137
(br 123
(k 6 7 0x9f2449684dcb6b6890a0a4e42c113523e4ac5e7290c8c49aa628c46a74b12e4ee0ef491372d26a576471f1125ca4d3f31)
(br 135
(k 4 5 0x1cd3ea725a8723e2465a4e98277)
(br 139
(k 5 8 0xa3a9a91a431f1239ca8f5711f9ca9247c489dc874e9824916623f39918cb1dcb34e98275)
(k 7 10 0xef478dd252d10e1bc934f86492687598b13049d19224cc93acf4ef5709d4b4cb9898243491926c54f8c11d48da4651d827d1830d217313b88524c49a6c4144c9932d429268759cdc1129fa6a4613e8729e622ae8759891ce5210ca8da0b31248b1a251b2ccc116691ce49bc848d9492651a0ee306a75782cc4eb1f))))
(br 92
(br 152
(k 7 14 0x8cd451b077a8c3cf726e7b846c3519a8a4d4903da7ec6a8a1e7bb2c216c67b85393ec146cf72c67bdf4921dc13e4c9ec24a2519b199c415192367a2670544b0491bdc53c7326eaa8cc6ece06d13e168d26a85d541a51a29d0a5d4fb19a88589567727c60a1e1f1f)
(k 7 10 0xcb9cc5d0d23a5451b4753944963272f746d51a68f71ee19e07639192160c7c2c6678f8a7cde3626e99d451b4752e40d67053c7e8a9e95481c6c8ba3a0ef6745c4c91b03a7d464640c264fa4a94f46c7c3ea4d8319))
(k 7 12 0x21a8c927571269699632e333725a65bdc226aa0a55313e919b9471ee8cace3ad5c914a957245962246918259d129927d4f1f0ab84f9dd2243d469221ccb8788589125cb3306a34915b44b2e2e4dd170de49a1e3255c44a9c5a9622c44918a552d51209a36acc368ca53cc532112a74e86926496d2449c658287153449324b6724142260b6311262cb4c1a4a463f1d)))))
(br 96
(br 129
(k 6 8 0x62c644388924e931f0476a31f49ae44e837a658a242a0cdd26f508726c5ca322e519a4a6e938f98aff)
(br 75
(k 6 10 0x891a413653913318f926b90b9126731268726e3f1d0b92654e2e63ef512626290a850d7b89f126b9262524992e642f70b9988b9828b929c9d0e6758cc6e3eff)
(k 7 11 0x7ab151f1ea1fc758f81ea999ba8d8a53c6c24d72f70ff2e6326102654e99bd4fe3fc4398a4e8992e54ef5878c504b62d24b91264c862c5c96f514985a2ea3a1f13518a129286a4c292a149c4c49ae5ef4b0f55387aa9dfe45c24d4e524b99fa8c9f85caac50a4cee224899ff4920ab94654f1b8f82263e1318da428fd2542ff0a7a49314849aa434950c4c8f846a0b3149ae5ee73)))
(br 90
(k 7 11 0x28e3e8921a216322263ea73dc207238c8fb8590f28d0309343936126895ca5e3f1d23e538a716629e931f8d88710eb129e1e08342a243e9220eb5948cd25cc841f4a1348379268544d25ef1314e65853c4d1911259c7e3613689112b11398f8b38ca76061395eccd1b40ca8c341a5631913729e728c9515c8b9172a3a7b198dc7d2e224499361a4f6126b94bc85eeff)
(br 81
(br 123
(k 7 10 0x12334cb486a168da46a12471f272a7a1a4e49cd163e2471f2569398ae4539721332d9884b5354e6b67b15baca5c2b269264b98dcc63ec32928683250a325239ccb58a504a0b145650b2d988adcc61e1f442885a089ad6e728909ca44f60634cce53723132a49239ccc54313)
(br 98
(k 7 10 0x8daf457637370854e66e53c7c48d324dcf25248bbec44c7d231d26e24cbd21737273179f83dcfc378f6915094729e1f1310b2f864c7c4cc3d4e24d23324918ad88585a66625f23a4fe269194924664a16367b9b8c91224fd3264d262ef51928b84e63e89d1d179f90b47c8fa1ea706987d1e62c3)
(br 83
(k 7 10 0x4c44c6a26d22689236970850d22caf53652442af57246c98c2deb3714244a4630d1d2668d992f54bc5c2a2855c9316181ee7b234c5eb0f22e2e4c395833aa2b9192c33d84497444b25360c22e4f54b9134d1325c89750cc6360912e4c3b3cc61f1f)
(br 133
(k 7 10 0x113272f517a21ac34cd447aa26930c39ca744de724dd721433f89917127397a9ec4e932899177aacc2570347e7210f8fce5038e87b24d4b07d245433989a2452c4b6731f43e8e24c992e45c984215360859fc7d721427b24d22891120bef54ca766f31)
(k 6 11 0x8ba071d30c8d91b26e4648e2ef5172508b94b8489672730f26d2b1d2629c93987c4c4749fce5311639cb26ce2066529ec9a895b2b6c90979f865b3cc61eb9448f530c44a54488c94dcdc87c4d3b1f)))))
(k 6 8 0x1973948425e731f1594bb0c3990a1372390825a6c93136890a14dc8e731323e17c5126450a262731)))))
(br 93
(br 123
(br 137
(k 6 10 0x9cc7c45bfc2e4ae1829b1826b4ca7c539521f51214f239c82e4de7f90ea70549dd8244a7e630f11248e4212dada2692b5043e3e43cef5b4488722c47c77ada248fc8d4ec9)
(br 143
(br 152
(k 6 10 0x815c91a2364629e6b0f17249a4621cb3a9ca48514ca7dfe5248909b9b87553996a915b4d94e9910a54d322a6999e8995255344ae4de2928915b2f890d6d6753a6454e8a54cb190ae52f05)
(k 7 14 0xff20a1965cce5214b5051727fcdc5ca3c3fca4ae512a764d34829225249943cac9330508d11a4d1dd4ec96189dc8464ce45151b6489dc860b4d5c84de429cb2409dae4c75b90c15fe9715909ab982b048b9ff23))
(k 4 6 0x87992a7242b913790bfc25aa732e1f31)))
(br 127
(br 75
(br 143
(k 7 14 0x1732115b9c9725467a0814dce52a54563230b31ac5cac481a76722751b90b2498ab6234992e410a5559a1c1a51a29d321b4551f459a142aa35726b17256caab1a889b4dc9097c909c4a72553a0b92f4d69f8d827cd72f1722ccfb211459193e9560c644c97219244a6c113492aacc4f8995997cbd966a7a884f56a4fc645a8912e53f218d8b926ca70815c93244acd8305)
(k 6 10 0x3d50d21a435eb1721e91a1a2425892f9e97ca78cacc5e88b232349eb51588f54e87aa554e151274b11f6071910e1d46d58c353627455c8296256d0f038cd456737))
(br 100
(k 6 10 0x162b343427632cb3d4339174ec7c26f398f84de3e89a769a1328b04ccde3e8cd45668723220a226ce8bd3435a7323172b38f92147c8fa24a893a4893d45c8cb365889ce5eaa7)
(br 90
(k 6 9 0x8f23ea711e2769bc66b28711347d194d91f22e93c651e23d134349cc7d4f230b18fa26892328f8b94f91f5385ca2c8f865926818cd450eb3)
(br 70
(k 7 10 0x8286791c7c4495147d829b112cb172b31234f84c9733745ea24645c9522e6a323339194ea3c546621729b608995983048babcc6265447b05b8f936c11524c8a8a14cb9bace322a2b387a1c8693aa8a0a20b51879051178f997193d843cc446e9305448a899c47e327b21a4e63e48505a89b6464647ac3c23687cf55142ae566a7)
(k 6 8 0x893053647d1ea924e47c4c9533743acc5466e49c266a2b1983378fa7c4dd7a6593d49c9ec6e3ea7)))))
(br 135
(br 75
(br 122
(k 7 11 0x30458a3c56cbeb329c438de254ada8cb11668725a2425646658b34dc4f546a74c84a90f3521a2b3771623052b4721ece4b10e6f44cc41948d5c8872551610e9ea665a0bf2321c954ece456e5a27b2d22e72c9)
(k 7 11 0x1671f2b6544952763efb12d8fa4e11e3b913371593ed129529ccb98a449d9162771b0b3438810b12ad6c40da677512064f5598fb06325445466e59cec4d5464388ca8cb12a9358d95951d230ca46cd5831f2a2cb98ae4539318f8b92329ca55f6c3))
(br 83
(k 7 10 0x3d51347517147505eb0d02ad6e5a8e84b55143b25ea4649da3e7ad4572b30772e43bd062611a64c4c44d324491322d93417ac8c11344bd51955b0421cc3245824d54713a9117d43bd44e8f6c31519da3eb94682250e2357213cd222446ae4ef1f2f4255322b2b3ab68744bd55731)
(k 7 9 0x1512a28711321e72f52a2b90c37da261f637a25ea23eb98cb041573d27a8fa55417a87789c8c599f649c2fd5cab9de262e5964dcfb32e662e4cb2b29acdea20df594ec89cd49ac9c589224a9592475789846d4446b0572772ce152abac9021948d9aa1e3f31)))
(br 139
(br 79
(k 6 9 0x1f6c10f59088fae490bd513be9bc30e3e5a85caccc1186978c830e5a65d451f7da0447d135591325c5cacd6a2a29710e5cacdf7350c18c8ab98b1f898a7c64cb5c89ea649ec85eb23)
(k 7 10 0x4b8878e846d4453ea2855c8c112aada5d871913d8c923a79234bd21b19822acc925d8626cc306996aacb50871869740c663b1f0ea5987547e462748948c3fa3ec1558b911fa4a245cacd6a32d2d2be91a5b1f64c4c2668226490c8d2e44c4c9127f23c60c7d56224b31132d0b31b53225d221b45544d0592f5))
(br 100
(k 6 8 0x44d05105619ea9720a25ca4a249d3b8489131b2329db3d348caa27a87789c8c969ea224469125546c8cd4572b3)
(br 130
(k 6 10 0x1bd82890939bd8230d57a8a64a906560ae426cc3a885cd34b38d8951364ba0583190753064e132ab25c6f6191b30573210895c825d324497e5a1671d0d24ccc6a22774d2ce3749)
(k 7 11 0x4f4c9729cc4c26cf530e5a9713234922065aca246943887174449948d5c8a4d649088ed46926913e999689cc4e46ab1122e52e4744491a42902b959a46b50c15586f48cb50d20c69540a5d3606127662ab304ac9464e52a976180ef512cd022cd0a9710a40ad44ed239e836d3523a8a357319)))))))
(br 101
(k 7 12 0x2e63e012eb31f61a752f0f19240e3eff0b39384b5871f4b85992d27662c387a9c2270f11f4491f4b88b59c9d4e2cc4ec0c9f91d21a8ecfc819398fc8d1eb116624659cf61ea77fad4448b19892e8799232444d1f3d90514f0f98898c3c4150f1d6b298c7d2ec3098c7d0f4bae55247c29cd2649532109f9fe93131fe8f94989a2447e4293a5d6af7)
(br 123
(k 7 9 0xa16084bd17ada5e5a2769764a9c30420d52538a72a5433187887aa4a764c4c236a714e275529b4b829e77318793f4c41be420de9b98aa45cab22e4a998b04549722b27b538988b9ac9bcff4da5e0a0eea329c0ee7b53a5d931f)
(br 83
(k 7 10 0x99a3e85c3c1eb1b7fa3e879ec8d91f87acc8784aa7482a421d6b31b8fa5c3786f3263e46493c141eca1b3c3e6243464cad0f1928795b19293cae5a4ac732330d21ac98dc7d2ea3142265415587f206327f91b20a525199390546546a11054664e415193faac90873a4ab20eb21828992548d9d451a0632978f90d3d45e9422ae4e4b90b47d533117a28c9750c661ec1)
(k 4 8 0xfb8f8272958fa5e1e3251f7fa74c5)))))))))
(br 140
(br 96
(br 107
(br 129
(br 103
(k 7 10 0x2d4bf045a8cb544849a94af1025a92ea33e91b5fd245a8fa5f9c44b9334982da7c99a76976184696b4b2665b087486764864e21e669745ae428e8b998af2f48122c9915e9097a40ad44f95e1b48151d3e7683)
(k 7 12 0x13305fd25371733d598525374c96b1b0b5a49732b518b517a51d4441a85371f05aa675f5197e22d05136bf3884f97f33040cf63628f154dc7d062368bc7c13f2b51937339ba748f841a6c5fcad15a78bf0fb15a086f0b920c9b3c88327a90ae4d69f2bc2f8fa17d425ca8c4d8d61acdabf99a4c2a42654749508579e44cc143e93e1f54a4ca8d062649b1329ba4c45d4a4ca0d7ec5))
(br 99
(k 7 11 0x1bc3e93b46d02af07d1769290a848b8835489394654a854e4ec9dc342bce22a437d2e9e28d4f2b49ca45e921508a12f422e9e5a8a127ca37dd25122262d47d9dc842247d2864f493f9494347d106a494995d3d261bc831023ed12bd07120516af242a153c5429493126995f8459334950852a8df651ca12bc8b9f6a94186f15e49a0c41a854ec5)
(br 139
(k 6 8 0xc50ff1fd47628a93d54f4b040952a395851a9ca94d85496caf45ccc898af22c9b142a3628bd17ab532445a854f27)
(br 134
(br 153
(k 7 11 0x25d4e25ea733d46f52569311b418974da56af01cd064bcbd4ebd0b2d265e314cf136afa9a5612e6f33cafb3aa44ba3e25f7d378399524bbd5020fe5b2bd4a2bc7f1125ca5d269f14a28c4fa5ea733dea102a75e8b9324358f251bec97a5d2622b2128c5062a1065d24ca74bcbd5e8b)
(k 7 10 0xa3a7629cb1a2c5062a4bcee5e0baa795abc3ec7aa658a5383ecdcb929d260fe49c5495a5e7fa9d2f4b040a5d6a4c851d1cbd16b1f04fa0e7a989fe2a02ecbd2eaf13d4bcde22a54ced064bd2f1f5392f0a54f8995194e57a0c1dd32bf6287d9cc9ba5c4bc84bf11625cfb408af52cbd9f1b))
(br 144
(br 153
(k 7 9 0xa11029b12e41a9c38a6e1fc93508a3418935c84198ca0cad4ea90cf29dea5c8b9499515253b5288329c57926b9aca7c2bcfa4197227d374e89f106af4bd4e134710f5204714ba9c2ca977aa0c57ae59e8b)
(k 7 9 0x12730c328a1166932bcfa49c3fe7627c8b939fd6a61c542be3615f41938ff28c50c9c95abe2a0b327e4f3b24f2b165548a92cd2f1b8fa9c25c5ca2c30c8b4ba6e4e17ab530c4ba9c4c4f5295065ca2e9612ea71362bd2e459c445ae636cf))
(br 149
(k 7 11 0x1154cc94a3e999b42972949817542735385288b50d2d27628a58ad2449c978f8a39993b524af8aa0449840a5c224b9102a782c9e3e08964d24a495e818aacc2bc7320a978fa2a03792f1f82c9d4ebd14e172934f9fe29c2e52653a2b4b13a628a122caf25d4f1b97a26116509294cd72933147fa9c30d7253c7d46a9)
(k 7 10 0x9715e50c9c12e35c9d272924e264b529e371f0ba4995924cfa2362d47d51cee3e09753abca107da0a4e4f1509f20d9e037906f57da9c7a82ea5c2ea2d12cf9787dc562625c5792e49c9782c7c27caf1029741889205054db3ea6bd)))))))
(br 95
(br 129
(k 7 11 0x1dc8745d3708799951095dae929912eb50aca1c974acce3e0a54bca44acce2f1d25a50421d77179b83ca6c3155621d7624d364dc87359b426d2e9599bd41ea3ec86b625d2a45c8bc7e5a2651f9589b1174dc7c5053221c978b8439ac973eaee6eff)
(br 99
(k 7 10 0x2ac930ee49a94af1feb2839bfc4aa965a578fb0fb0d0fb210f67da55eab107721e9329e53a854a57ca429255cbca0cacfb39893143130ee524a74989550a945094949bfc5293a50bd696c52264841f51390a4d497f8931267d2344ad1b3ea655f15)
(br 89
(k 6 9 0x5dcdd170fe4b9768712e47d1710d4866e935da6c5194947d2e292935dbfc8f92e47c4ac5d76f50499f4992d62a22e951173e8874aa6576af)
(br 74
(br 139
(k 6 11 0xd32bc69a663d697471ea579fe4b47fc7c3f8e6af030a64b13f90e3d8af21ceaf5a3aec5791f2963a2c51f4cdea47dfe97)
(k 7 11 0x133236a71ea1cc53b3dff4b03da3ef53fd4e971ea9987f1b458a7a7d0cf1f1ea579d5323d4ff1ff1f53aec498d36793d0c31f4a48fd1d761cc2faed0f18aa14b4af9894b25abb47dfe14e5dd1c8f99e51d4d5057661282a6ac5eb0d08ed5d3749913509fe21c8ea9e3e1bc51a9d5e1275714aa71724cd4b3751c51bfe964cc7fa9c2949b7d8a553c7d2f2b))
(k 7 11 0x14b2ec5393226572256a757cc424c8792ea7a5bfc25c5d9b54a508bb29cb13e8974cbd425d2614b4b25e6e29dfe3fcb9454978f877284932ec4d9729687325d43311763ec973c932f51324c62a8f88d23e895dbfe1a2673713253c7d1312e5dbd44ba2a264a75dbfe4229d4b17247c43bd4aabb1ea7fa5e2e9f)))))
(br 98
(br 99
(k 7 11 0x7a8957f95f2b1fe7a89557acc2adea5088aa8e8b57c4c2bc6f4a829516a1898933d4af12a6f598934ac1f5271314654bd4254fa45abd074f15644caf10244e8ef5418f50814aabd671704ca85fe12b3e8e655a4c1cd2aa15289d284a907341a05ea1425488b40a0d5ea709524e771134588b4aa854a28f2d4ac53c9deafb)
(k 7 11 0x8b90d45d4efb22e5790d53aac8b8a53fc4d8952054a7fc5d3e1029b294950815c9ea3d63f0d102254818ec5d4ed309b698af0995c89952ced313d5064c44c8af52cec40bd4528815c9ead3538a72e414ed397bd5f620e06cf))
(br 92
(br 103
(k 7 13 0x29d1f44c4b8af1339d92a9727c499764b90f46d3e6b29e619de3e2bc5da6447d2f40a36c30d322d0e47d2f334d840abc57916b50ba35a5c48c13c8b43cec7acbd02d35384ed2e53aae55caaaae977acbdf70d26703)
(k 7 11 0x24c5082053e54a4f1f39881285462cca90909363e22e95a5e90c7dea814b80a3a6a063f0d1428fc5da6a70146819da5e1a3ec9d8957aa5c9d9eaa712f038788fa34a7a1c8f9669729dfe53ca7579031212552ef504f47d4e4f52947d3e7714e59a4225d2a89abe2ebb))
(br 122
(br 103
(k 7 10 0x4bc25e5f3349c2ecee93d4c4dd76938c325e93a6e8b4bc843ed76254812247dac52f0d0d62258e4cc2052f2f7d845d2cd303b98f31ad863d6cd64ee3e9790831ce6832764bce6d30979468940932204712648958a5e1aa7)
(k 7 11 0x2c425d8625d671f08b92eb157843b4c977f857b248f92a9759aec1130d3ed9257c7d5585d1f50628e7fc35210879ba421f6951f7130fb21a3c5d76186255770f10695977179985da8e9dd555125f4d146266a34b8a2a9a9569cac28e66324955dc5c0a89de37474ed2e51c4ca5d7628ebb69c863ea7))
(k 7 12 0x1264554e47ca794f2f45d76af117262a7c3c4bc7d4ec312f2469d8a756e5ec78a89795456d2f3115e538934b9f576ff0b36185d98652c5d3e678c30a58aa858e10247e2e08ea052e9523f1769897c359e9b13b276cf868d38b90f2264aa858ea51520e6974aa2e13e2532797c5ccf0d328c4ba56568bc7cee13f492a497c34879170e7498fa554226463a1e83073a38971ce3e9519e1ce3e815eb0d4efb))))))
(br 88
(br 99
(br 122
(br 125
(k 5 8 0x98d44968a8b26531749c96b3c94a5a1eca708b30953318792b9399f47)
(br 139
(k 6 8 0x3fc14e7d17d5159b2496a52284c91922ed7e6b20497a8a944484b5fe93a9c4b521adafd2e22c4797e65a1c5f9ed4b47)
(k 7 12 0x32495966a12625456640d9e8326e4355198afc51d42544b3649068b28e2fcf644841d456620683679312a2b333d174110f29f1ba8869548a5aa30f29645cbc41cdca3c6cc22cc59a142968b529666121a2ccc254a0cab0c254b2446d51978a9545fe979582157ea525a45a369733e42a7)))
(br 125
(k 6 10 0x8113b4b61e325472cc50c8e2f1314e5f85392a62a2c4a8d328d8b0f9684ae5a3251669a9c254a769b167621ca71fca38818992a4e46153a2c254a787b4d4228e34c8b9dc348e840cf54793c5d96a5)
(br 101
(k 7 10 0x7fa1ca3abc28ea1939fe1fe9324f4795d3c49e9e6997e2855e2cd0d4844490abf7fa9c56493d1d1548d5e28438943150b215542897f88724e8f0354f6864751e8928e5353d408ff90a8451dff0d52ad429d4728a22ca193c8d5e14e22cd3232cdfe27c8b22423ce25448f44ad423e8e224d6bf23a1ad477fb4cad87327a815391349cff3592715e87a3a854b17)
(br 95
(k 7 12 0x24c4aeae8182588535cbd1d2574f5396a5462ea52365597645547959232cca5908a18bc4c4e6622d4a752a2a22a992d4a7879478babc4ba6244d264848345ca7359654b4f625c296429314e8b9acab9eeb62d456d6a25d4f2114f9ea83038d853d4424cfa20c935a9695452153a5b4795889d054f45c9327291c0c98cb576ff)
(k 7 12 0x6486150d3d1710645ca752841a2cad9e4faff25628493246a39267d8988344c46d06b37f841cac559171357937093598d645c4c7f91345a84d32561f62622d5e10f2b2cc498b3819f5fe83a78348db312944c46941bfc0da509a74d578d352859a0dff2b5391311329e46af08391966ff1a62268b50a962ec5)))))
(br 95
(br 87
(k 7 9 0x45c990978d996a722e0e225d72990aa4bc5cdb0325681891cce424ac2ecdb2114790c8d3232c4d997214ad4e27252d1c978ba541b5363d92e51c975a91b0da3da37212721ed0a2e62a4bcad4e09ca64f72325e2ebd)
(br 105
(k 7 11 0x23e659272127c4baf49081fe67214acc20da2575732cc30d4853ea50952f6562962e12f1f09552c5e071d0a124e9e13236d3d1781899a4295d5c95a431f087a7c0ca392f174a8971314bbec995eae44d92e20d6a13e992d6421dcb5869394dc91a6f4119e1acee454cf43a6e4ba64b58184d90335c8ca3a3e5da5e2eff)
(br 93
(br 139
(k 6 8 0x1133d459b245c89092a4ba75eb2321e0aab90434293af5a8a941ac972a3234f92a13a6b25ca88599e95566ff)
(k 7 11 0x266ae4fccc0fb419bc4c9985d64737a0bd419d322d47aa653e1ea9959bfc3090a969960958f8da55d0b4f5c8fb26428f314ce1e4ce3e15d7512b332666e617a93710a3696b2d1364c430c8d3e677fc344a825d2b337a93310e4ba657212b1d0b943d3e1e29e4cd4a4bbd66e13d506368725c48e825acddff03))
(k 5 6 0x40d132364bbfc25d038e91533c8d8e6236894da5dfebd))))
(br 103
(k 7 13 0xb91ea7d96a5d12e25df65aa0434c974c96aff10622d6a34d722664d94e977ac840a334d8a59cec5db2d4a1a6a716acb5784cc7cfb29e4b94f3cabc4d89ba79f64ec8b2bd4ed35c8cb2ec539661375aa2d970f18ad37f89b9e4af2ec3ca5deb0d10623ebb34d7259841a2c5295e43ad59703)
(br 101
(br 87
(k 7 10 0x51c4c53386c3c998a532452a8606266a190c9c2964e14b278190f3fe1ab51a62b2529ea98c3cff86814a5550c9e42a70a723a2aad50222c4d91e50916792669c85a9428b14e5096a819397e4643440b150f18a4aa2c3151634c93ad5025f2428987944e7a51ca793a854b17)
(k 7 10 0x99a1aa5176598bb3d4b99190f2ec8fb4d4b1708bc9d0f12743d16a55a886a42a543d1769a9c0a5a3a3e1e19241c551622d4e4348745d764dc8aa1c5d85da3ea54fc5da622c8ba06918bd22d038a845c0d4a8f21e22b2745a9d6aff))
(k 7 11 0x3fc7f8958ba5c22e45bfc3fd2af54bacc57845abd922cc87a3f334b8f57d8a895f23324599f626cffa895e978bae445d3e43447d4b17538971238babc2629dc3c2563ba140fea26da7c7e1aa75c91714a8b9177fa7c8189520c91a6e2eaf057cc4a514b1f8685095ea58ba9d8ad3)))))
(br 80
(br 98
(br 99
(k 7 12 0x51c8114eff05d548a98988bcdca0a2e833ec45eb7137a89351c4ae8f316b82157e9925665ab7177fa245488b256a75788b0d2fb1022fa9dae32c9929dff1517e6594e22d1729d5f2312619689d1d1632c4aaac8b8b8952928992abf7d88108f398fe459025508b8687f28e8b4a9854ea5)
(br 105
(k 6 12 0x454a586a9c294af034a8ed630e2a4f44f93b45cbd4aa7868c381c3c3d4c3869234f895a06a514ac34a8f528ec35eafc4550d40d86ff23a40c6152dfe22c3ca545fc0c4592a61528a5bfe4717)
(k 7 11 0x2e48bbfca70b94f846dfe7b53b0c65a2623610e89cc4b945cad038ab5c8a895c543263e2548daa5fe7b538a73d481b0c3d93161a549892b45d0391a2abd5f90311f40e2aa96ba8c6b90e11f9ca4ea54a853c4c8ab0c89b5d5222c5fa9c28c53cbcbf8a8952fd4ac3868d724e454a56ba2c4f68e93b0e062fd1349d032a42a5274e626812265fc8c4a881196959389581a962eaf)))
(br 83
(br 99
(br 138
(k 7 9 0x2fc659f73b1465f996af13b1ae5e7db0c97c4c30c44e92a57dc9c4591b5f8a5112485166965bfc8da2628e4e28e97c4c349394088164c1449902a39592724f4b24f2b1023484352c822047d20c8b2e88151cee42d7)
(k 7 11 0x21e93d1cff1fe32d5f232927f9ae89236618fb485ae9711b7f84e52740b2d5e618933241bc978dbfdaeb306ba788da77216b893d3d963fd4f5f90f49df61aeab24efb10a4b8e63fcce6995ecb2963fcd7af95e8b8ba9435c4a992c34b82eb5c2e8f52a8613eb256649e4615f0d21aa49ac86afc4b8fe49ce6264459a71d30a554b29))
(br 105
(k 6 10 0x25d86950a54aafc7a93e3d63f2114a2949f97889187151162fcc34fa961e246978a39d8eeb912e52b0c5f89761bd63f0d08b2fccb5289499632d2a5fa963b17)
(br 87
(k 7 11 0x11b242486362424aa5c909295992ea995bd411564c851654845e7a4ae2a812525d09795a9290952c959b5c4a515958a525c51cad2abf24e1314b9fea924f132fe5647cff2fe1a11621d024acf62e246ff0a54a846cc55259c7c89c5c4593d5989748d153493d456621673d52c9e42cb)
(br 81
(k 7 11 0x64bd493bee3e7f91b45e1e7b2562f50f7dc543fe562371f7a88dc7d0f7da5c11590ae5161032b2241932d1031b95a5d523fc3d552293152ab2566d7172619ea30caa2367b186974a87da57311ec971865cc557abf)
(k 7 10 0x22f1d22e49d7a5986945516ff07325e2e4f5215985262e86cf52145a94296365eafc22a7f94b214588b4f8a49171b24e8d8ba9759845c5482a42975eb5c224e646c8f9fe2561e7b10f3d966670ff8291f4a47fa751b4aa5d8623645cac939172122421e36b311b959152633390a5daea9)))))
(br 138
(br 107
(k 7 11 0x8d93d15e51cee3e44ca393acc9392710e5fbecfe24e8b49b1c31cbe898c72d59628cbf28f1326657b2d3a25ca78b94fa5e8b172a30de5fb1d272b0c7458559fec73e84598e6923e7fa4e7f5a863d1ccb618cb2e43792e3f96abd27c4eabe97a2e672114d414939584596b3b7f8439465b53a3fad4c30b54eabe8e2fc4f68e4f69ab530e3e14657d1e6703)
(k 7 10 0x12e8190f243275788b30c43ad443b4c4eabdfecb1862bcc3a7857ceca7a2dfe0af2f5174f043926697f94ab5658a4845d1ca53f93b277db1c5e8a35c89f2cc30d3abd988bd8988dc0c24da69f12eb316abd7f8af1265ea9290c4c438fa1ac518d71b32d12525130d75b32d1b49bfd8ebf))
(br 78
(k 7 12 0xb3578ff1525e9664ac7d2ec331c192c363bec34dfe639132622a4954b91f59b0c27b03919214b98e49c9759ad55ecb18e2bc9330d2159895a0663a2f232cc971664bb0d2a11d449cc61c0c7d96a61a5c25e627a987335eafc5497a2f4f6204c7186a92f52e186a9266bd31e622a481a4c5197e9b92165c7d66d7)
(k 6 11 0xff5ab2c196b35ab5c1aebd5a88bbfda6bf05abfda63d4b9254bd40c5e966b513e5ea0627cbd4bb4d7e1292f52e47d66a96b84bafc6594f5fa9459a9ef52822fe0695b5d8e93)))))
(br 92
(br 144
(br 103
(br 90
(k 7 10 0x2ecd31a7032bc69a06578af5993e5f1662bd3e2cdff5112e1d8bb2bcd327a0646d524dd1f20657b5d3e47d032ec4693245502af59cec29d379d9fe3fc9bc9d9646d2732caf1658aa7b03165a383913515acccdae8b)
(k 7 11 0x8d9dc6c8b11a54abc4ed0245b4c1bd664b97e3fc6f48c97578ff1173769a642fe361279bb2d1629c47a2da604f4690245a9c49d16cb106659164cb5d5e4c43c95e4dd16cb0b29951665b5d533311a4cc4bcecf28d8d7458972268d5d822dea5ecbc05da88779da04954bc7da6c3))
(br 93
(k 7 12 0x47c4c4af12e46902548469034d4f966a78f85793e1ad2f1f10e4b95eb314acb09f4cafc22d0a7a8a917e9f2ce3e57a9dff6b091b2c8ac7d5e23f315fccc69859d2eaf34c23d962be2659a2eca2bc898388ca30aaeb37fa2e7a081658529ac8125cb39bbfea317)
(k 7 12 0x455fe5fad45f8a94c44588b5188b57c55af33059a5c4bcff42a2dae0b34588b46d2ed7548151409531b8fa5c4595220c973fd0a4992b1671b8fb5c4c8855eafd461154690abd1152cd9222cb35a899ced1b41845ccd2ed7578276972b31540c7da6a7)))
(br 152
(k 7 12 0x15e2bdaec50995784ce0a8b54b3c4cd1b25299a2dae24e546371f51812e898f97abf6984cb5c49c65a1cd799b146b97ea757cac8791b4cdae22d1b678bf266538a74bb5d463fca703ba9e1e7fa5c2154e7d9fe3ed9e5fd5c8797e43df6cb5d821d173b1965eafc5d986ff0ee29d1621c5d92e959d97acf698cf19e8319e2054ed32fc29ccb2fe1e6bccd5f0d)
(br 168
(br 64
(br 81
(k 6 10 0xff20622ec925cb58fb5c869ae9322a266879ff0d1eb174b8a6c8d0f45da653457a0c7fa5d1715eb36ba9c03ba5e770f14e4bbfe1a818971dc7d92f1f40e2ebb)
(k 7 12 0xd704550e8b2cd0aa709f1ac16645a4e768da668786b3c35d3345d8a538b508dd3d338688b32e06874bd9eaf1364b8c55789dc3c4292f8f95f175382d4f24ccaccdd0f0d40d9ed313e23e7fc344f63f175392f3fc25e3e12e69cee1e25ca7cddff0d40c5a94a4f52f598cb4bc5d0ebb))
(br 48
(k 7 14 0x28c972cc599a628cd353853d46439feb35dc5c1aea3628b30a3879fe9712ebf5d8bf34d9f032364b8934f8ab25c4397ea76990f45c4bbfc55a2e2534f4eca6ab67d89759d661e4dd9e166977fa1c26e91bfd3e29452d3ceebf5d812652a7c775d9a659c3c1673b878d32ce3ea708ac7d37a78a57aafc4998a4acc32cd4e0d73748c4bacd76ff1471064b9f73b8ab5d470d)
(k 6 10 0x2151659a9c32e1acf17e22abf53825e770d14f86cf52f67abc24ccf818a733e1a2fc5fa4ccf5eb4c7fa5e12e4f8da25d66872fe2e0da8713299a2e4dd3336afe063fc679377f91e61a1e1abb)))
(br 64
(br 176
(k 6 10 0x12b2cc69a9c25e2ebb33c28d336b99e47d032068fc5d764cd1669a2481a1e4cd1640d175d8cf29da61f4a745d3357b1493867d4d7a35e06082d7c51d1d1614f0557b5e5715)
(k 7 12 0x25cb30d734d2e59a9c535665352ebb0a769a9a81b3c1464bb5caf34c25d5f172365195eb35384ed4f0f3fc4f92f031fe87a4eb3093a5d5e69c5d7623646d765788da669b47c9da9da70d28e93893a2caf6bc0d9f3d19e818cf87899b3d161f69f11f37992a75d91714e56d3d8bacc53a66cf578a509ccce1a81b3da6c5))
(k 6 9 0x33e06b319e8b1174f9035f91345aec1b6065eb4c598b333d6a33c8ba9cda5eabc126679e435d26539762670367a2e964acbb33e26a9)))))
(br 100
(br 144
(k 7 11 0x1871f176ff0a58f853ced1717653c9d5e27422e8f5493a52aec2bc695486552a9dfecb1325289d29cc716689aecfabf13a2049d2a42bcfab311763849b1cc2a5538a929413b20abd4e0af40a9d6a529962ad7)
(br 64
(k 7 11 0x8fc558611f51a5cd331deaa70bb34d4e14e61aa55ec516a5490d10e2ee27175389ea9c9d22691b155ecb18e12e22546b58f98a14629d8e81ad44590d538a75aabca6a06a494940e82a98ab5c5198e49c2ea5d5e1f49b3fcaf545760875dbfc7aa9c20ca751b5c28ea29eabe3e26cff14ec32ae53abc578a7519525ab5e2a0a77faec6186528a5d53abd8ab3)
(br 56
(k 7 12 0x16aa705dbd54e295966bc342bd966b8132975786d52aed7f03052ad62a2bc1269957c5422f5152aed7e35cf51ea57afc415ae3d57f5153b1c2954e2944bcbf53d156ba4c49a9d8e1ae2657e93149a8a9d5e24e57852b2dfe871495398e57c4c40c857f89945d5ebf5dacc3d54e3fc9b30ca525eaf5990565897a3eb312959a9c81c55aea9)
(k 6 11 0x7aa9ccb528d70ff5dafe061eabf1eaa7638930f563a9c14e8d265ea3eaec29d4a29546c5598cb16653996ff0c52ed6631c8b34d4ef50898ab5e1a18a65bfc65b0c8ab5d5261))))
(br 107
(br 103
(k 6 8 0x45b2c40cbd1310222c59c6caf38d2499838a6f5914697cc6370d1022674b389970309b9b8e2538a76188fb0c22eb24ce766565859ced1b32c266cb38a2d6b21)
(br 98
(k 5 9 0xcb20657a3e99a0d4a44c63a06838aa0447d4665857d1e264ccc7099c6d0e1fe6151c350731)
(k 7 10 0xcb29c29d8625c4ba757b310a56190e24cb3a08cb12b498a353b1e63290a52cc894088d9472b988a514e658a761a5c1969d61ace431f14795a6643a2649d3311315ea7a6cac3ed8e276c732dc50249d030a78d95f0d19745a082cd1a4ba9ccb14e29d8629d7a65c366218e61a0c658974588332e6631c97538979fe8b5a9c424ca5659964315)))
(br 101
(br 144
(k 7 9 0x25d1753abc57931295febb0c312761a5d4e08325d869d1311033b4ba9d5f1f08b578af8f8b530c57a9ca3a4e8b7fc54538d24d8b55284ee3e970953c8974ec9d860e224e8fa5d2ac312e46a9d5e2bd3726eff0692962a9bc9d16cf)
(k 7 10 0x19e314d2ff18e67a941c493d250367b0c6399e31ccf398697f8c733d4a33d8621aa719ec31fe6195e266c32bd9f410ff43e1b31aca5445d4e4c4732958e262c55790f3fc4e95ec78a92724f4967c4c22d9e33d862d42758ea730c67a2a8b7f899b148a9fe40d9f410a70dec595cc55f05))
(br 98
(k 7 10 0x3fc936399e8726c2f59ec31862ccdeaf15e53956868ff1664ad06af106a7618af22d9e2bc55828bfd0699106a763cc4679662bc37916cf0afa0b1c57a9e0a30c61966a7226cf0872ce2653b1df63fc53c3c8990eaf14145cfb438a757b1d0681)
(k 7 12 0x22e9b17acf31c47d0f8a84ea371f4b88dc34c767b0c106379fe87cc4236a32668dc863e975393163898891c851aa75dbd48a82553a9713aaf8f9291218d91b4bc7c94abd4e294c32bc3ed4a14e656187157c558e0957da9443d1f7d9ea12953bd4a53fd1a5aa1c242f546abd76564a52b290bfc81a3687b0c6192957cc4438c323e878da1e63bed9eb3)))))))))
(br 100
(br 122
(br 148
(br 99
(k 7 10 0x1ae5996220d434f3ec5f94f3094258a9c25ea7a094f17e53c59d065ea7509414dc959668b07d294af97a9c9fbed630d26e6193f7dc2c5f96616652afd762cd122bd423ec8312ebf0a941acd62294890d65f9c425cd65f952a121a54ac54f17)
(k 7 11 0x146d32cc8daa42cc529668715225d22a35dc5c8196630ca748e3e1771f29cb308358b2c29d2e59d0432ca958c8e2eaf12261a7e5797642ccb1775725e8b9874b4b8a530c61857aee2e97062a454647d175793712e57c5d766d8190b19a4bc3441c7c6695e5dc5d66bf15e13f48a8c25d22af8685fa8c5fa82af81828e1b4114666a856612f4b0a3528a74ba44296a759a8552d7))
(br 156
(k 7 10 0x891ff3d3145f8bf65951598cb20659afd8a31c4beb70d53c3c598b357886a858e2a4b331d762fc4095259abd8b1316624eb3879032cd7e49dae11359897acd4e8124e9b897cad4e2fc61cbd3f2be26a163c2c2ecd3538a32bc66b4d420a751b0c53b4c29cea2267b62abd022ec629425cabcd7097519761065ca44dabf8185094ec313f9d94266b5d522ec6694618ac357a041fd9a51875256a757a85671f)
(br 134
(k 7 13 0x17e772cd2d22c30b1cd312e25d22af18eab917a587d30d4b0af2ea5e1ec11a657916256d72fc8b60ccc9183eb057e2cc3eb052b12e3acb44ae7e60d1d8eb106095b44a9c30912b3878c10775f8cb4b94f0f3fe460c258a5c53a2429d12c1112598448faa72fd833d197338baec284915f9ae197234ac73578a7698b32242bcbf91a4576c5)
(k 6 10 0x32c62860a9e7ab313553b1c4d57613544b04b1166bb63c4c579822cc59912c712e59abc59889638d740b067a32c53b1c63acd620da59abd8a2268f31458912b30714b912598a72fcb360cd57717))))
(br 134
(br 144
(br 107
(k 7 11 0x4dccb12624e7699126182917bd04455526089da0ccb52ccc6591320ccb85857a0c52b2deeb5091b0a9c528b55998216652b1c99966c123e99a82af4984b982af07522d2eb512e30a6ea57b8b331c2467aaf27ac1539f43358228c8aa6c3ea9d6a0d266c54c15485aa3c8b196610a922e66930c12bd16a7529648a94a1963b9852e3dc7b95e8b4cd262bc4ed4657cad4eb9)
(br 95
(k 6 9 0xa714f1f1324894eaf3dc15e594c9225c8aac7cb9146638995dcdec6cd18e305ee2ec3e92260bde82146f761c4c304af12d95b1d4e0a595a8c95a5c2c656c131dee4cca70da3aa644b98e599f576ff)
(k 7 11 0x142af61a9c97a6e4bd4e42c4cc5495a9d5e12b53cbd8627e2c66ea166885cfe26c716231d4e2bc0933d579f576ff03bb4d4e29c69a061373357aedfe1fe971fe89a2d2b14e5d9130bb4bc7d86777bae4698c312e9693b2c53dafa9d5e15f5294d4555f3b152295155a848c555f137b85a9a65042cad55eb115e2949b43aec50895a448b2d4c3549372d4c352bdc456462949ba46915d9377ba9dfecb)))
(br 160
(br 107
(k 7 11 0xab28ca92bc2bcfac11225496660912cd18e6099644ca31233d57a9c13360a8d1206549cbcb5ac824ce2a905d40c935196a89668a71264f54eaf14e4d9523b95e71225231516a29cab182a9498a92acee25ca96591b1024ace29710246d23151159d848a9e3695b055ef70893b87748845c555e24552c5)
(br 95
(k 7 12 0x8d0b357a843ba44488f714248c555e123153dd820faa3ac444982f70ab57c558e1123eac43eb04915dc4c22a7ba44ee22a553dcb350a0612eb11eea1639035d8b10da91578a72c4f72ed82ff0af7b9761dd2224d03126b3448c10ca2e89389c544fe5663bdd42cd)
(br 101
(k 6 8 0x2bc6187d22a911762ee7aaf89c3c4ba2a6191589bdc1164dc8d62284579eea9208bb3dcfa162538af7bcad15162578af5d8af53c8d22ff)
(k 7 12 0x30c30c1f562cd50b1c6987f9ee77285860bea122661aa45d9369589dc554e4fd1508b8aa46bb89a455ec50cd878a7a7aa713d438438ef578999abb22666977175780aa932865f151f44be520933894f2f44e2aaf0af2854ec3038c55524492f1373ea4d035883eca42e94f32c5542cd6386399a578af5dcf42bc5794255176cd97c55feb3))))
(br 148
(br 107
(k 7 10 0x16a276a554d2c5a8a554bdc2fd465783ed7e5ca8caf3b89fd2c1dc5292ecb7b9c48195e51b15523148919681d345594e519f7151467b8a93b99649cfcaf45a44578fa389ee3ec59d2cf708b2ce6e2ce967d49852cfa932bd4e097ced2e66acc2f91652cfb9d83fd2d9aa329d12c1)
(k 7 11 0xf714214aa153b4c5dafc2ee1e22c7b2cd4258abc196598d35cc3d4e0a73bb4ccb7b8a107158942b3638538a1305662c5970f57cec4382952ea97b865abc8fa1ea70a91dd96f70eebf488bf17ec51a60aa775198ea717ef75081f54eb360b0c16250bdda65783e94f29e7d50b1d664fc529dc6198e30d6618e672bc3dbde9ea10779b8a10f63597677a7b057ecd))
(br 88
(k 6 8 0x196f731c47d96af08bb1d66cd0cb5783e90f35acd8e22ea3b1d7f131423e853b1d7e2cd2b28596ff07fa2c8b916f75d8cb3fc9727612e778fa9da629c8b1f44ad16539b55eb9)
(br 80
(k 7 10 0x518a97b92f3dd1357b1430caf6289714e4adee8b0f73363e775cb4c438af8989722c579fe61aa5eecb12f1fc8aa7aa757acc5c8f77f8891f7158983da270b5787ba242e8cb156683fb3444c7f85abd66bf057a96260bf448af25e8b59c4e16295ee0c2a53348999abf3ee2ac7)
(br 72
(k 7 11 0x22c3bbdd76225a64555eb90775d9863dcbb34d4e14e89c3cd30a55390f89b0d5ec50875395e43caf898bb29dfe22a650a55383bb0d5ec52e5eecb186112cd29c9693f8fa06a31865cabceebf0a32bcee4593f3dcc23dca72bc3b97e7dae62a1ee61a946d1163d8418be7722d4a4ac2f972772fcdaa30f7116a32febeaf628519dc53a2d12d7)
(k 6 11 0x32c57b5c12653c550f578fa66accc502bd1f7fa5c57ace7a3dcd3166af62ae425d962bd8a15f3d14e89315ae35c85c5c539862edfe6b8c5578d766c7d6761)))))))
(br 98
(br 89
(k 5 8 0x14e7d84b50e5397f4189aec21d4a54853ae50211726d2b20d0626af)
(k 7 10 0x9c94e2473957c4c48a5a293155091357b5c29da632c9b11f8aa9d7622a91c7c48e731357a04618b9122a307d65ac67216248c5cff091122a33bb0d7e1869c8c336c7c5fa3eaf6bc0c539f68988329c8290653ca4fb0a1538a1578a722aafa0c4d862c4f73ec8b94e29d17578f7256a722aafa0c4d9645c48ca48f92b898af23ea332c7194a948fa562db2b508fb948fb28692a0c55aea9))
(br 92
(k 7 11 0x65bdc48d62af3ec2bd4ed71235d8d37d8af25d9628caf6ba045f915061159a8a25471f6bc0c5788baeca71175dabe262edf611608195a9d5f0b05195e81286571512e66881d44a7518a757c7daeb30cb2bc4997e57a3f0320666946578a34163eb36b8b37dca445606599154cc5a95ef70ff458b357a9c8185193d57a9d671f6b82edfe30cbb7b95e3dc9ec55ae8b176538a36b8afaecd757ace2721)
(br 80
(br 125
(k 6 8 0x54b0c5259abf1493051614666c5552d71156686b8b166a067235c4ed2753a965224f0b0a76196d6b94a66c5692c7)
(br 107
(br 137
(k 6 9 0xa75193d57acca48a740b1ca912718f3d8a89aaad3f454c12a5ef410a5538f73a9418a8f7aa8a31fec708b8a98229d67410af14ac753c5e7b21)
(k 7 13 0x85ce4859ee1f54f212368a80be8b4b58e892da9d32c5195e28d8ea78b93b4dccb0a3af89749d5e7fa9e433d08aabe0a5f86f22d0b4490b4552622a60b1ca97b8a315e175828b10557946b316d399212ab1c456daa953d241371730e4211729e42af408bf41521242149a7afcfe4850553abc4c94ea30859fe2ecd5988dd24f74848bb35531f))
(k 7 9 0x8b99aa31398babc0f7668f73ecd6823dc52a9d41157170c12ccfa66d564222f0b1568a982f70e6a7a4b1c6192157890a9d66048a9d5f2115e61bdd5222c242b14588aa7aa759abc3dc23493dce2aa757aa626cb)))
(k 6 7 0xc1282cd0cda0a92c7166292cd5f9492945fb358efb0b5408a53fd66cb1965255660902204c163866a054111fa4b0566d7))))))
(br 96
(br 148
(br 107
(br 125
(k 7 12 0xe65d53a8418a5ccfe2a93053a8636952968d8cf2846289d926c52e4a151c567ea90bf27c52a8d8a2544f97e29546c5968a307f52a7c51aa45197e5393e9550c5c448774a8a717ea327c22e5aa56284a97e6f0a78ba2a22e955fd1ca550b1c518fe9785a9525388d51d1c9ea5e1fe96a59d8a315222d4f47053a5e5e314a7a5a965a4bcbf0971fd3e45d2c4a8f25f85f0b73b51cfd270d)
(br 130
(k 6 9 0x30d2a5cacc2567a5a98703024e8a9914eaf4a86f255471161bc57a2d2a935c85fa5457a2ca711d63a066f62cac2ea3e498a59b4a5a56562558f31)
(br 95
(k 6 11 0x50b140998ea852749126b90c78592681cdca4a0649d0426d0b8184bacd1722e2856b0396c7c508c79ba83310970f2cd49a064ac81dae822a30b969030fa5c87966a4e970d)
(k 7 10 0x14663a071712a1bc4adeea75483f8df2740d6663c2c27ac34a92f0a54f96624481a952b3d485421372f27e67a1697cee1b2d0de9a89bacc9ba972b26e4dc25c559bace3f3d50853a7c4f844c7d6681cdd7229ccf19f0325aaf14ec70a33dd039b87f27e973509196a966f23e81a5a1fca7a5a961ab5))))
(br 125
(k 7 11 0xb30b930e1a2ec912e523176a58ba7c34e564ec9db0e1a095296931d2932714ac38ba9c22cee276975c853a94c325eb986b3c8f8a147d2a5992f0954b94ea18689747cb311b52c4a8971fd42a5a4c5e3a2844ba1a93126955cafc3b97e1dd2a0773ccec9d8a71de4f2d628bf02ea5516c512a5fa9d422545394aa3a8586c7)
(br 134
(br 95
(k 7 11 0x52cf711abb3bd449b97ca59770f0c2698e627d4e7ba849b917b490f4dd5d26f330ff170994f87b4abdd4251cf722f4920649943371235d85d937373dd2695a08bb47c2e4f29303ca54b9498b4a54b95dabc1dd2b3de6e858af59a869ecd03ed043e9728d4985dc3c5da5691d055e43c42def491ee9507d185eeb912e0ee599f59a156f742cc33713742dee95a9d4331)
(k 6 10 0xc729c5398e67cc49189d976a787abc8791f43d1a14f0f6183bbdc10f2e9dd42a76982d4a79bb4c34cd6418d34d94f2323e53c3d9eb90cd8b8c38788bc8c53d770f579232473130d8eb3))
(k 4 5 0x679035fa64414d395a9c2ed035f9a717))))
(br 144
(br 122
(br 95
(k 7 12 0x26ebb1bc4e93e33d2a3fc81b3e922ed7333162244a51226912ab95dc5c6385da7d72a711f579a62c63633e962364d2cc9f4b8cf6689ea6eb113a285271f0d6cf8189990d1d68eff09e51d538688781933133274b232a1c754fcdc2cc9faaa5b1f07b1d47f4a87b1d53e59c5d7699)
(k 7 11 0x2827986b3c5da3eb30994e8832559ed718e434b34c8274756bccd1f54a9c2654e5c80f337459729b21aa767c8c30d3a47c970ea9eb5cb90d21a4eaa953a8447c4b63ebb5398eab0b92657626cb98f98e47c1e4b986a6d9e33c27d325cc7d4ed3))
(br 107
(br 92
(k 5 8 0x116a70971428b1434b5393d67ad4b0a6224c4f86545902a795c14206996784fccd26bf)
(br 80
(k 7 10 0xb53dc8f832d447ba169597e75988f70952ce3e9307f6393ea79ea648f8c34cc53a673798aa442e8e17f417f8989bc8aa94ff3f852cf4a38757f9322a47fa2cd32b53863a9c8b23a47cf79b8f75fa648e8f73fcbf89d052749)
(k 6 11 0x2664589ec2ccf47d8653a0a0933e93d1d4df490ea2be624c449b367a995fa5449895678695380fb3d26ca7488a752d24995a8a52827d0a53c8d2b50977b9036794149a657f0d)))
(br 134
(k 7 11 0x8992398b1c25d76ff0bb7f829e767fb4dee08b25d37230ee5393b29d3747d36d367ae421d7247c67977374c85ca9c15ec7a38b191a66621263c8d25cad4348a15ca9c5d99a52cbb3367a2ed6228e49d062a998980d29333cbb998a59a54f4905db349a16531589498aa645a94b2ed4e40c4d8d71f14f2b99ae5febf)
(k 6 10 0x55aec4f56acf2462968aa658e0f72ee931727aa70af3a875a58755d8af47d9a994a83f9ee4986953d2424d9a3dd1f5262a99509171265084da36a722ebb8fa7d72bf))))
(br 107
(br 125
(k 6 10 0x44c282931474750c542e4a98a8a7c9e172b022c9744c6d9e49e16334a913e898aaf42a49fa92898a8bf85b1c978c78583357b1b67828e762e68e8d11254d062b0d)
(br 95
(k 6 9 0x4351514257c6c5c8b986ccc3dc66c7d465791f1358fa5c50bdd3e15f0b59895bdd130d2509ef1b089285270b638773d4932be1a99)
(k 7 11 0x9523e9ec6c5497a2a52b0b2969ec34266c5a5a7a8d94b8593d42c5e9531f899333dc8f9ef1311f3dcde528f79ac6c25c8b5e84cc9d6663c2e6ea11328f89910b93a7e895e889a16996385e8de4ba9c42cf73fd2a49d4b50885c9cde10b5ea242257aa74ba645994f29d0242cf70dec54aae65705)))
(br 125
(k 7 11 0x27c2e4c34bc3427d766996614682c9d1b34e563d4d327a7ab0e1ea70b186844a5c45899224c34b845a6d530d53819a9b8fa5c44d1b0d5cb3c8f90b12e66c7d2a47d0f2eca4a5d6622a7712a5ca5c4be1ea717222699524ef4786afc5397e22a995082f61ea721614f0fa3a85861a4a4afc8585fd262aa15290f21ea3ac487b3c8792743d4e0de895093f5fc2deac7)
(br 122
(k 7 11 0x6793ed310f41b1c47d862a50b63a8430c86a3ed37f886b4d9e9b08fa5dfe638c387acc8d8cf8591f95a1a33e4631d56152c75085199e1957689166254655da648faa42ed324cc58ad34754c361e47d2b21f0d11b43d12c769a9c10b53b1cd20ca50c7c858958facc51d764dc5da9c4da0e464cd0b8dc3532bf)
(br 134
(br 95
(k 7 11 0x37d0437cb4a110b26c5dbfe5aa71423e83ba44a15383b9261ef1b3783de267753d051218a44a9cd349099a4caf468f722a4fa9d42b922a2548a85d9f49b336af414987f972611eecd1ee85a5c5069315508f729cbb0fab10499fe7d1968315578ff0a732a5c2d86557aee5a99)
(k 6 10 0x33caf02654ea52bd8eab15222669459134c8992a54ea1112d30cf918a71de1e1770f2bc69bdc13245c8d3689b3d1a1ee43d4ed350ae45d8af21c9714ec387887986579157fa643155e61aa58eb3))
(k 7 13 0x2fca9051976995facc24caf13f43d2657aac17d322a54ea1638ab29ccf050a9c67cfe1ec35c8a48a124d8e8915e7b91f23e50bdd3e28c49aecaf5981ea4c85a840fe91d6d8a859ef5d126579431563a647b87ba852b4f8abcac579435d0a31a58a44a2b4963a9d7f13)))))))
(br 92
(br 144
(br 107
(k 7 12 0x29c548a95293329d2ef726625dee22cb30ff59a8d4ea11024f8d62accb1ad4a2048b09ea14a145a9447e36b30a92cc7fa2d0a22c8d9ff2b50d2d4e08b9bcf59eb51326196a28caf3dc295155195e27d2f3349881ad59ebf0c3256b58a85a9ad2e3dd1547d266784c55e651664b84568e7fa2cb35a8205169757cad4f05)
(br 122
(k 7 11 0x2b6977fb4c25e3e4dc9799afc48d7eb1022cb34bbfc7fa2eaf91845bfda613f3712f1f14a13f3791ccc26ea548e3657c5d7ebb03feb68d2ae46142bd2362f646af13ebb5f91f69a9c29d5e22d7632c992868b29d2e28e51e66bb5f84b92f14b374598622d4f0d13261c0da6cf)
(br 137
(k 7 11 0xf70a752aeccf1175788b29d1724e8babc53a2ef711757aad76136af29d9f2309f5d91f5385d996a57b86914c4fcf59eb51153dc5ea9d462c45ea9d5e0ce579537ba548fa36574b57ba7c48def175d93f46caf22ebb33d9abf)
(br 134
(br 95
(k 6 9 0x48c91a2a931325ab3c24c49a456a3dc679ee8fb4cb561d64428bb4c853abc24aed1a3dd433112e2a25ea9d462c4a7578cf69933197371554bcadee4dd3326e1967d234ce7ba7c99a5576ff)
(k 7 10 0x2eca707f92eb57b81c536ff5d99f3704696a9b5d853abcbb14e264a73b87fa2ca74da5cb567c8c2aa9b22a775391f08d499336592f50cc53b7b84ac7ca708d539dc4dd2326f3b469373ca6d9e12a9dc7c24d6acb186770589761627767cdd1625d865aa6dfed3))
(k 5 6 0x4c4cf061aca5c8bcdc2be2ed319e4d837cc57e2cd6a3dd8705)))))
(br 152
(br 134
(br 80
(k 6 9 0x116cb2cc6294e530af90e5197d4e77043c55a6ff1a61dc94cdd4627d2e3ec852bd622f4af34d4ebf1861ff530c33bd1c2665b87a6f295f82f92e9312b26d16a53fda6f7)
(br 70
(k 7 11 0x897db5d0f0897da1ecf0cb87bdc6785999653840d74eecf2fe1eaf0ee112ff919f624c771f6cb2bc65a6ef75f8bf14e770b329ca6448a73bcec3b89f5fb2c298a73b97eaf87aec5389b08943c55fe3ecaf0c322e5e9b25ea76785ea6caf29d7e1368b30c9da9deed3)
(k 7 10 0x46d9f2308b5396630d96298cb3bc3c1464ba4dae2f42052e9b67bec3dd465d8bb4aafc43c5dafc3dccf45986d33b87fb4c7db5c25d62bf1364592e25d5226c44a5da6cf5e8cf334f721e7d97ebb0b15f9337bb4d9651)))
(br 125
(br 95
(k 5 7 0x44c7c69c2cb10d7499769f0ce6b9152252e25c42a9d4622b4722a2c4898f91f0f73f85a5da6bd)
(k 7 10 0x11b95a8c2354912fa8a926559aecd30bb2ae8959869a2c438bab31a659a254e47ca323ebb4f8166cd4b9a6899fc3c2ad7a4ad464a444c2c2251e4f8a3a78a33365624e7f1554b5c47e6e21649a2c117499b89b10e65abaed6626c4493f1231b4da5c4482a29766c6d154db4d7a2ec4f9670f246524bd85a2a2548787a2c5e8898789b26a930894baf59b1b08787843c551620a66c7c66c6d154bcfd52cf))
(br 107
(k 6 11 0x23e5e99489116518a35398a7ba84498617b88fa8d3e46caf5eafc049c553e59d3d160898f98a61cfc8b3dc2854eb351893c2c9fa57152569912b5ea9d5f05)
(k 7 10 0x10f61aa42a60aaf2ec5744db3caf5eb4c6995e2ed3e59866a0a25c6f7baa4698cd2fd2ebd99986cb09ec3d767b8af2cc2ecaf87b3c48dee28cbb4f8af5eafd3243ca30b38797eaf05597e87c7d3e15e8d59aed4e14e679ef0f10f539eea32ed8713))))
(br 134
(br 80
(k 6 9 0x9197c91c7da6a7246af0cb2cca71de7629c22d4ed3a7c3c43d9612e9329e61916a569bdc919ee13f49a8cd312353abcf7a7853a8caf34deabf)
(k 7 11 0xd310f5993eb517669a1e6bd2c2ee1e32ccf1974b29f0f27d6a53c539867769bdc7aa9e4c9122ec7a1aea30cf45b4cf233cf735d2b1ae7bd3cbf17e2d9269f5a984448af6292635cbf09769a9c7a9238f95e53e1e2474f5faec53e1ef74689f1a6a72bc619968792e44bdc53912d72064dc973dd26bf5aa4433d9a22f235787722da6b1))
(br 125
(k 7 10 0x7a9a6a735c2c5a66b8a11a6b18ba544ad425f99e498bf35d4647d0f17e29f1b22d517ac5d769f11b43d9e5184389397d44b15dacc33d161973f8789fb5ccf1970fa58c332cd709521d059fb3d2227c8da9c4bb5d42a9)
(br 122
(k 5 8 0x11705faee2f37206d30bf33e062bc5788fabd2e244cd46aec25562122af5dafe2f23)
(k 7 11 0x11a9f2a50b49a4442d26a11ee1664fa84af53ad4152f785cdc578de489422568e03cc5516af3347b93f4592e51a8422e2a9149c142ed662d6062ecd30a151b5e2e4fccf03dd873f65aa42d4ce4b98ab316a61c0e1e12e95049b5e7e67c0ca920633a36578af1ae4ba84b13c952b38290320654ad457c5c959528194e8bb16471f))))))
(br 88
(br 144
(br 122
(k 7 10 0xf2cf22e2a52ab321a12b398cf3fe1a692a58ea7057c5d960694ba9cb363aac9b9378b9414dc9b96652a9e52a11478b84f6471794840d372310a7b25d3213794cccb195e4b54b1726e7f9175993114796b3c9ba2f234aa657611b94a9c5293794c5d8ebf)
(br 134
(k 7 12 0xfa5299ac7142ff15e668af14a66a72c750898bdc48d1509b3c9f682ff698276accfd9a89b1c528af89bdc52b3c1a53622cc713d4598e40a849fa2a679667229c9b54bfd6acb057a854e142af4c82958ea70b234ad41f58e0fa48965315d93148d5e99898bb1f4b51ee57a9c454b25396b59142122bb2bcb252c96aecaf98a65febf)
(k 6 10 0x8b8af539310f798aecaf4ca548b96a1f51d166aaa6299638c757a84898ff334246af9c85fb1c16353ce646af9ec4d424cc5f8af5093969a9e62cb)))
(br 122
(k 7 10 0x22e9709f0952a646af8bb2c25aa7869f6cf10d538b321aa7052c5d2a2d68386cdd4221aa7167175592d12e794fc25ccf4fe1b470a12c93f28f1729e9fc6d2a1fcb333ca392f3f86974314f229d42a57db1c4b8ee246958b85289591c5e0612a8f9514b66f0d10d15e95918954b54b175d8a7236fb28e544a152c5d8ebf)
(br 134
(k 7 10 0x53c3c6399f2303bc3e8e43c1debac751ccf91b2c32cf24b8a732da648c538a765b4c29d8ac7508af5a85a9a6cf0a11e58ac77da94918bf49891b4d9632cbf48d5e1ee2957ed30a7248c27db1c2fc24b2e1e32e46af50cc43c852cdc45c8d420499f4ee790f2ab13ed315e63ad445d3e27657cad3d63a8596cd)
(k 7 11 0x294892cc33d2357a553114e8b9520a332e4717578a70a72564629c9f52c5da6c5087a2e956382962ecb0a14ab1e4e19ea917e13ea58bb4c4dccb143270f20d24aa2c7f50ced4ac7628cf2fd2b08eb2c8da1e43e3aa152b1e62fb))))
(br 122
(k 6 12 0x266d731c45d966388f93e65b5d869d18663966166509fe6ba3e45d9646d8f2d4b8af25e46a7057c5d9645cff53956bb)
(br 107
(k 7 11 0x61a6c61cac33cff47d87311267b93327e1d63ec398aac7b99e998692454e0ee4dbdca733c1bcff3a87f9dc9b7b94e716186f12e6395f471416594161bdc998972ce829355875196f729c66acc7ba943fd360ca7f116a7a5c5432b3d6b0d2821ee4e94e49c74ff47d2e126cd5984557b330c74b966a723e3dd1f7fb0e62a1)
(k 7 12 0x5dbfc528a7578a74fd860b59fc550b669234adfec72c24d96acf0f755813b3161c163e4542ae2af712e4899a1eec306195f0595a9e631f508a7042c32a4d6b3f6695ec715e262af30d2e30d6acf0b552a622acb58989f8ee4dcb586f71154594e1eea7508cf3dc3dee63dd37155abfe1acb)))))))))
(br 122
(br 96
(br 144
(br 103
(br 105
(br 83
(k 5 6 0x22d272325cc141ad8e1aca12e5170708b1b5722945ca052e256730d)
(k 7 12 0x19b0d40c20e072b103336b30719a9923e09752c350619a8b83b0c4ea3e23e2ca742693a95828a5095958812966e8b04ba8cbb4a94225d4ac38684a89d4589993a940d21a6b2a545932bb83a6c5291d274b5b34bb3fd070b6358955dc0d32bf13d3343bc35361b5034c8368811b61a9b6190d20a86cac8296714a40cde1a9b13d294b2204a5868cd50c1d16b9))
(br 140
(k 7 11 0x89a9c56d4e5dc3c4184ab0e3e5f9af030a1818a5284721364598625d4e9517e538d781a649a1364aa644ba9d630d1324d843d024ca0c18d2a136650924d409329753830cf351097619d542bd116619366b97e12e7b22c50b1d4e9d)
(br 77
(k 5 8 0x13f9ba84bf06f5c933231725fc1c61c4c9b97305)
(k 7 13 0xd141cd71a2bf03b9070f6887b19a8b5083d9769906b52b457e4145651661a84bf13a52b44619a24150f13e50c1d16b938d0c81863c1c63c4c2468b83c0d421764cc0d7e20e8b2269914b2f4999ba26c32fc9e8bb28c4ba857a4eb44a70cd3467ab987cd443d05359ae414975c81ad1f87a5d4e4ac44ca795a8c29d2e638a7265466b14e7b1ae264b983a2d4327))))
(br 93
(br 95
(br 105
(k 5 8 0x23237a749f0ffa993f330471fc4d99c874a89b21d3e9903e90e994a91f43d3ea7)
(br 140
(k 6 8 0x1414cc4fa9c26c7321efb171fe9991f21e8fa7d4e8bcb426cb3a39379992351cff1bc4deca6da088fa541dca2851f54f0d)
(k 7 11 0x173070b9838b98ba6f0301f54e999ec3c276b23357240c6f4cc5cc5c4f93ad1a19c4265170999ecd52a24c6f45d6651d514d5a27f1374c89f5384fcdc4ebfda28b85cc5c96a824fa659a07d9b84990e991be3f4123e13f510de3ed7e6e83ccc24c879bb441f4c6438a509a992a34937c5e069b)))
(br 83
(k 7 10 0x56d3754c3c8c90f1d5531f08cc163e7f89e93b350b34c97327099868995e93b1987a5c4663e2e45ea1b192728c9327f87aac2a410e9520e8b4ed1c4ccf427e76275795050f5b8788c9195287d4ca544a9524ca7e3ed3)
(k 7 12 0xa93b8714bc3c55c4c5589d4bc1c5583353d87a7c3babc3448699a7738a5cd38f84fc3c2a53eab0a0d0ce29708b1dd2ed383ae42a33721c9b9bdfe47cb957822cf2b141c13a7d2a30d9b8d12f63eff4b845a94295374597a09c9f66e9d43826987510ce93c7d3eff69a6c26517578d14f84fab6993445c9be0a43c3c9a24ca32ff45c839ff491164662e9512a4cae52eb3)))
(br 88
(k 7 10 0x8b2327d24e43c39a5d520974092a3eaf42965e2a68f0d8ca9c31e662bc86a5b1f818a3a0c8ca9e0a06554a328312354899cbc52c7e32828b3232c77fa9d2ed70fa40c3d957172668614e7322e97292079a0d24fa2767d4cc0d3645c9921e7fa0647d478b8710738f9354f2d09528e854c88518e7d53c3632bf)
(br 83
(br 105
(k 6 11 0x12713d5f8bf97c3422cb94ba4e1ad528697e1413e93c732e67b070c39cc3c408994f84d8d69d435521199dc354b1f)
(br 99
(k 6 9 0xa125a972fd054d52712b7fa1a43537508969d50d2a2bd24e4fa760aa924e30d274e92f0952a49b472961b1925a5fa733d)
(k 7 13 0x969658c85492ed113b8caa36b82c7c8f895a3e7328d424ac8ca5b1f4bbfc48d521532d7f8a9509511536506ba3a5e8fa5cff8c91982b5c435173f9172542143fce66d436a29e93ad127d3627c0db658fc3632bf04e9733d9a90d8c85e93b352724bc644b63625e76a9085154b99acf5870f)))
(br 78
(k 7 10 0x4bc1c2a52e4f85093254a5e0ed326e2a60ec7091a067faa44fc652e2a5031364dd52ff50b5c8189bc0c698d39bbfe721fcd34c826e2f038cafc4f93d4b8819fea927254a8420e0719186232834cc15ae1034dce444da299207195f861aa4a12549f01dd9a9f4cafda71f)
(k 6 9 0x9ba0c0c5cb344e6828c9f466a063349ec0d3640c1dc9b0d8ca643f92e1729b81b44829350a14da644dab7410a14d952d181b5c2a60e265724f8818ee7d19a2e53d81a657ed3))))))
(br 140
(br 129
(br 95
(br 153
(k 7 11 0x831768713a51a046793a4d9bc6b98e24c9f26d0a31d0645cc74a88316c6b22e9b408e4a48ab26ea213e83106ab1029b6299e21412e4d9e61a9510a439b4519364a9f5761466b10ebb18e36aac408fa9b4ed5c5444aac63a25440d461a0fa6ba8c4dcd7519ac3990eab07d2550ebb26d3b41)
(k 7 10 0x55c4e92651d453509d23e85a063a42e9b390a38589328d773721e9b8a3247572b70f6795708141a6e4a9f63f4121e9b90f6793785937141868b92563b398f91f96a6423e859774d9ba6a2ed1f13643c2e5b17))
(br 107
(k 7 10 0x266af08357b1420d4a1b55ecf2162249d1b44dcce3e67a1c578c342c50906cf5ec1426683628c30fa4b49d4ca0c61a37378f89d9168fa0d9ea307d648a4a652e4ec4fcdd2d17a52ea29689f13e5799e81baccd06b1)
(k 7 12 0x4cae4955dacc06da8a2e9b06d28cde53d5b87acd760a361c7c1470d47d3645c4dc7d66bb4bbfc2cd7643c87d650520ad32661ae1e51b0e3e9f023e4ba54b199a6c12f0f4aacd76af0c68584de668ba0d8a42c8bb1566c718e19c8725c36abcc741905106a321e9993a51a5441b144353261ae63ecf)))
(br 135
(br 134
(br 95
(k 7 14 0x26a645d6766107d204551b6720f67da052e20440d450a10e2958e4f9ac319ec9dbecc215e2ea7727e764d14d8d8a6dd676618fa9c18453d5666968499f6a2b1053ce42aa5e761ec53a4c2aa5df6cf0b29ad32294528aa42a650610649a043ed268553b142ca993687d9325f2e44fa9d0a2c452a9cfa29ea9ccca692f1f085bc94fb4a5a5b52d29f693fd1d2abb)
(k 7 13 0x18ec510e25e7661b3c1ad9e1dd7627c6792f671dd4658c7c12a975d8bb106c7629331264f92f2f2c59efb049d6d8a2c44bae44ba5576b31761164bb3c3ed2ec323e99b4c9c821da664d4e660c21ec8744ce68ebb0c93ed774b4a822e7254b4c9a87d498934488964b1c8da76b5c7cc5276adb3c4b8de64aed4627657b1cfb02a50f5b69b141aeb630df6cf97856d06af2a27d2944bb3d62a7))
(br 139
(k 7 10 0x62b1c63976fb05f9b895106b128eb628f2d28f277d84a9470b25efb6185ea8c7da5576a715b162a7628b394bb4cd4ad94f2d8589aae4a392e955dacc5593a25c99d2d622ac419034b6294d13b3509541935294813da1429c7b4a8a71ed0297858262ff4f9b5352628e93a56d5754d4f29f4796a5576bf)
(br 154
(k 7 11 0x14b61b3c4f97227d4613ec333cbb4ac7c3158f132162828725d7612a5cc2d86b318e27451b14c73e8c510689a746798a4ea7d32bf176858b3a54cf0c761c2cc59b85da546397685a8e9e2ec528771924bd65769505eb0d5259976a38f8c50da612744e90abb2662148162b1d7e314891f4226d21fe729d2f626a7)
(k 7 13 0xa5204d655afc2953a7dc2c4192a59ac42752acf0519f57e9b854a05065062627d1320df6c513a429122b7332cebc8d34e9ac448bf4e9f4b325a9cbec6990645b15025e4fb44c1b4f645a952a30d52a709d6388b28c44e72c3678bb598419f4fb10645b3c9ba6654a72c32ed4ebd))))
(br 141
(br 99
(k 7 11 0x12722c5ea5a5461aa72a2106d70ff4b97e5afb147868ff3e855907474145fbfc51d0b0d5392725aff0a7408a73d95652d1df6c510d978634dcb335d870b086cde0a14658c3461c148690dadcbd4e7d830864984b14b8613ed0b0d5f8bf4bdaf33)
(br 107
(k 7 10 0x3ed054d414eff4d65a3fd354eaa45384bd868329c97a9f4985acc7d92f8590b2a29ca56a78284cea68325c99bed62bd04cc14bf226160fb36a672f27236c148fa8d4e3ec4f95e51a0c28d32bf10528d06a76294714e999477dd45630d)
(k 7 12 0xdebb12a53546255a682cac5e9673512e4e5053f8971bc4ab25462046d1ac9541454502a3699055dc345e90502566651a9d870d8fabc7d8770a395a5c2a4bd51a9d861f43ecdb2d12e54d4ebd4d576ff14f04bd1e5a3165efb5983ed364cc0ee6767408ee1cd3ea70bb27e9e53891a7e67370aace53254d512549f998aaa9b392d61b53e535035153c7e1abf)))
(k 6 11 0xa73ed9f2b153979fe14f3b14a1b48914699aae8153cbd9e1f653a149514a4bdf63ed3747d4e815fc345f8adcbc21ac397c2d4e7db1c26d9e0daa2c1417b334d8952054ecf958a70a762bed8f27))))
(br 152
(br 135
(br 83
(br 134
(k 6 9 0x57c829768928e9e8bb449933508733c408c742afed65293917e8506f42aed32c520a4146f2b6875d856d12876489db148932672d3093214d24bd05167998c9ada1da6254a34146b6186f32576a9)
(k 7 11 0x2473d13d4c8a144c2c28c42aed32c523aa90bba8843946a117b4523a5e9079eda5122f4368d12cd3a5eda5322741a650a1ca3a8c74bd54993350b1938856189528d7608585afc0fa6f195464a90b5faed3225cbb6483dac432616c32ed5317))
(br 95
(k 7 11 0xfb216c710a67976d10957d8d33161a42da339096c2c5d8bb9b8a541b15a2284bb176c51a24a94a40c2e2e0a3a16d251e725d94b2aea3a1506c586866d144f9062ed2b699aa6486a2e45d76a8827a994aaee6a31c3fc5e16c9)
(k 7 11 0x4fd531f17b0b0cd4fb4c21d5285b1c2f5067d88317a66a666a41c9c99afb86b3c1770d2a454b1e0e33c4367254b1d06c523e858a942c28d06c5638973ec7d844a8d0525cef370894ba55760a1459770712afb139528c542d468367b4437992434d14b8224c98b8a321da30b3158e42c4e4a962b1d0647c0ca892a4c94b87dcfd8f0b0c94baed2ab3)))
(br 141
(br 133
(k 7 12 0x2cc459429691f0a35dc5d9269a9c978a32c451962c914264cbe6e14ec959b1c1a263cdd421ac529664b54e9512d4354eb115ecd64b5c53dae4fe6e25a990a30a3b594a9996a062e45d6626e52a7e6926f39638c735c31d42436d3370bb8bcb5a235c9ba9cb3162214fe1fd77170978b93753b1d92bf)
(k 7 12 0x3245fa9c4f53e5457ebb1926988ba6cd35f8d39e8a91f6d7136bf0d754b25622a269afd7631c9ba8453b4c26ea7348611fc4dccabb4cafd8b0d0b36489729df63457e34c10aa763a2e56ca768932bf628fb14262b5c1532b96942649f6a7054b1c5489fa5d36d77d8a735d92b122e564aeb158ebf99862b44d30a732942fb3246bcb63eff))
(k 7 11 0x11729264acc8285ec2d0750b3c3ecc983a0a07f31a849715e59b2616d723e14e85b3c26e3e4a99e33d1f53c1e5607faa66685a7441cff34b158e31ccf14e678cf27aa791c1c5fbfe1a29c12b1f4b99e2a54e63c1c678fb6388f99e8925a99324a7a5e8faa431ad65287d64a5e2959ec753c2e4ed3)))
(br 156
(br 135
(br 134
(br 98
(k 7 10 0x6f087418a7cddf6d30eeaf23e3462627df6cf13e51ca3c4df627c50a1c81295a2176874dc688ee59d1d32bf0875f851beeb6156bf1ac5f21e6e1566f22c5592243b44fb4184994b5b1174789b1c34d221dc8b50882b4d0217e69a445f8c722e268525aa518e45a84d21fca3146cf06f42aed3228d1321c36c1552a7)
(k 7 12 0x2eccf1515f8a33ed1309f25d124aacca884cd1e263466e4aafd761a3133ec295a27dafd9e47c20ac344d454e7f0a146d3747c3690a578d2c7538b92cc64a9d76a911f045b1d42fb678c719e5d9f4fb5f89db3c4292a2fd05a892f4144a97250c6cc241513330b3c6d02448c32a6afd3d933d0a92547727e9e255869dc7d4ed3))
(br 142
(br 104
(k 7 11 0x152c72fc4b97f1f0a950a9ca882aa5d1225cbf9687d9664f4ee9f2fc9aa5cf2bb0c626abf3ecfecf1f6638a15385f31ca71423ca1d7f0b14e226a329d9e20ca744c89cd4a514e81638912052d0fea1156519e57ec5)
(k 7 12 0x16650a9c8f90b34c89986cf5098a5f8c50c53b8c517f0b43d3c85b0d673f0c55f8154c70b53a86898b320c51ae45d9864bace9544cbf0a32fd1350a9e3f351f65f93534c50aa53d539130d6fb29d9e0a19ba9cfb858891163794f498fb44d4a5914ea917e598a94194e8108329e9e89cd58ac70c76294f8589518b5b21662a657e1dc8725cd333c5cb0c4a8c54cafe3f03))
(br 150
(k 7 11 0x7db3c85895554fb69952a71167d8a953b143ee166287db156642c85acc6998e57b15533f29e5f85998683186958fa261665fc7d1353cd430e3e15e63a0d8a2a4c5598974dd7f031353f97e5395948d3525ca71474d4febf5d8899434d57e295f67f67883166c726e8fa9c529372f93d1849d43afe1614a29cb32fd02a3dc489cd58ad1)
(k 5 9 0x21650a9cc52269d14e8598b3d1662cc85a4ea153af4316265f90b59cfc5997f03))))
(br 129
(k 7 11 0x26e3abf082acdfe4dd7ebb01a31b41cdd8e47457c15ae247574cc8db1cada6691841d3e36d71a291cdd7ec518e285051434f19282abdae09141a3ad729e35da3375fc2c08362c14d3868a148c85c15ae0994cc1e546d16284cd5da635e171d5fb3c1464ea6d2e26c0bf594da5d766984aaed5e216a1122d36785f3249e92a2a4c551a85ae26e48cf4b90d1a8aec9d26f0b09948b4c969064ccd19bb157f1f)
(br 141
(br 99
(k 7 11 0x5497f050555a72f868a13ed0d21ad310d2858657aa60a4bd2721ad39ea9c2f850cb4c94154e56d7e12e29d9282cbcbf6b90d2fc4597ed79bc2c6b9495f868afe6e4bd372ac4b5a2bf8985294f370d129e6eab08512d49a44a153afc1a54ed386827e6e93c745594a8997f477d88310628f1350a2c0f7474e8bf27d42488bf2a49f40bec4894254a9e0ac5)
(br 107
(k 6 9 0x64c349d12d4b99211f9ab261a0a997c35f682a9c4bd3e4bd4e51868a94995f820d4f0d82b140fed115259a5e5a3443facd7e17e22e7a52d2f538a744c359253c5794f53c360b0b)
(br 95
(k 7 12 0xff0bb314a7a924bc2d327dacc3f9a60fea7d1d378584da1669cdd760c2d32549f4f50b1a63b93f3713eb3967649721dc9f50c7d4e3eca38779ba64398fe278ee27d3250a9d8b0d21a4dc9d26ebb21aa74d8539471034d9bc358a1fca74de16d1)
(k 6 9 0x2cd133452b142968a32ed924cc9f27a6b254556ce5552664a8da70d20a898afa9c29e1b2d8fabc8f8fb4154e47da644c9b0876492eb320a64a9c25d6668bed76ff))))
(k 6 11 0x6bc2c67c145f9f68f92b33cbf0a39387d99e97c9d4e5fb1e1631c5c85549f7da56c753c9e0a33c5f9861fca353c7e1ad3))))
(br 160
(br 100
(k 6 10 0xd30a7638bb14e224955d9fd670f1176b8b32fd762fcd30ba9b17e449625da563f031362fd760cd25576449629b8f85faec5383e92abf29d7735878bb0bb8f8bb87a9da70d)
(k 7 13 0x35cbf027536a36b82e5269b5fc7c4dd231bd3655849d1f82bfd2e4b48b8992e63e9b5faec35ca14164ecf0714b89731cbf4e8c318630d125ccd527538519fc45a97350d645c9d9e1729f0892e53f0d1864b97f2d21a5463a51d59969fc5c8429e49922513b4a3a2cd1f2fd1396cd44b51217b054b5325cc9d762ac5599e14689a0a9f5da2408759a157e1ac870d651cfe4752d43afc3a90aa75da658b0f))
(k 6 9 0x17ebb051b5c3cb1df65fb144dd7f0b10b14648b157f030bf5d98a89859b1cd718a1667f6bafe1608962b1cd733c678b335e1612251b5d371231762afe072d))))))
(br 102
(br 100
(br 93
(k 6 9 0x9b282236bf98a548793611b98a557f0d021d2a36a4436d057f0307da630b488989c446e6283a4556c708da081f7079388d9f61e959888f24a43e2e9714993b1d62b3)
(br 88
(k 6 9 0x92acc59c5c598972cd531b08fa6c7f598599471f09fc95667f2be530321e3ecb343d13938859530f20e153471fdf65455d22617279890724a8bacc2be2e86c2c83a6e41e2644e93272a652c7)
(br 133
(k 7 11 0x59abc43ca159afc59b5c5595e5f8bf225420fe9524a89112a159b1c51881b5cc728d6635d52156d7206bf488af2fc8187f59b5c4493f2bd6683b1d432910f598959a6ad26cb3578579463fc5c87acd7e0eaab152af24ab31222cc46abe2e44c6dae05192e48c5ceabf17e57b5c839f60de254eaab2bdae45cfb4956727125146579d57e12a751868959c3d8f31)
(k 6 7 0x13781afc5fa1a24eb389b1c2461ad710f435035f836967036b84bab4d730c4b825607416bacd131f))))
(br 92
(br 144
(br 103
(br 105
(k 6 8 0x87d0c5d886a6eb71f097868bb26c4aabe0f331422ed074a8930614aabca181c945f84dd1ca1838bb0eeaf81a6427f2b1073786840c353613346c8d6912240c141ca860e8b)
(k 7 10 0x1cc264d63d90d4da5c4c90f9a87b2ecb39399c878829ec86a6d2e2fc46c3c59c15773f05693e5dc0d7f5104dc9e2620c9b2360e1c45da361e10651d073d9774316727099d0d2737a6e0aaf091d0d428192714326b3324f5d50c8e0e0afa39dc48ce29715999c1c4b933508af59536285665952983c9e0a8b))
(k 7 13 0x3fd2ed30f62652ebf0af55ac49395641c9b1c52e1c448cda4b89f2660e9b5f90f0995f903579334f91627e2f231fe87a5c828af13f2be8e950da9f4c90545c1c57a4a48e2e45acd1a24e255968fabc86a46bf1fe97095928954c8ff45c1da6bb))
(k 6 8 0x59c4d0b10559b3c69a47070bb91c5c579175fc6c2eda620a41d56bb4f849d632308fd04dad35789ba82bb0d39ba2f230d348c1d7e1432721693c1430932bf20e458a14cb4d9f03))
(br 88
(br 144
(k 7 10 0x67a6c2bd3693aac19f3750a0a25cc720ad7091a8516cfa1a4e691ae83a2e20f3324717a188b45d3641c83aad0513e4b9432393ca48395e24d236b99e15e87b2c81b5c4b8972bc81a0e91a2d42cfa18659aeab28e4f89f9189b1ec9f22d9ea193a6426483aadae41cc71330f1238b8af4caad96a9)
(k 6 9 0x31d0b1415258e48e2f2707f31c92b3d4245c3fa5b075592316648e0eaba4c0c20e6bccea2859370d10d6b95632e0a27c1e64eaf21a23e2e81b5e46a9))
(k 7 9 0xc735c5792e6b9671f0cb8391315e4f8df0761859aaca148e2e24a9712ed713e4bb0cb38f88f8716588f32d8f0523e3591e6bbfc20a8361841c14d74f8af35e4625c469567f27c4191a408f6af65c1e669d))))
(br 105
(br 100
(br 84
(k 7 11 0x2665b07056c155f1f07330d274b8cb5788f41c4b95ead63c2c838af65aec998877f8a8a630521cc357b1482882a175112f8592f86a5d8e1274b52b4bc2d050959cc363e434574c5544576a2c718b0d989b61e2a30f18a434c794cb60ea7)
(k 7 13 0x4e52d0a748c1c23ea7878bb18a3babc15fa7cc5239e88298c82aeeb65063e25485a82949767783a9e5b0d04daec5dc1d2e142408a196a146d06d978c582a455f0309b9f739244ad8584be7249e630b25e06b94d6c94cde5b0d21694c1c1ae0e576622241ae7aa59cc3d4ec7))
(br 92
(br 144
(br 103
(br 54
(k 7 10 0x17a8ecdd1f23e53c3c579275753611e612648fb0d7650c574f28f458af26d7b070975694a20f5d4585dc1d1f23e8f12ebf4c90712f2b12f1f61c0c4d8309dd2e2ec97998418d6970814ba6d1608d5da6ca525d8615140a5d4f0d)
(k 7 10 0x9511f4ad2ead21a9b09329497308ad1366f4a8af24c8f25d7b33041cdc51e072b5e94a25e958779bc35362345dc34a515d8697aa183a2c47c8ecddfe8394240d0752826cbb83a555a2068f08b8789781a0ea15eb0c41d1d0c2ad378a720e8d4589922e0617f0f2568f8995fc0d0508b26e4e818a130c1d7a91))
(br 83
(k 6 8 0x11f43c2466d9ba1e1dc812963f0d11f5488b2a22367a8105dca51a24481a09b429305998af94aa61b07)
(k 7 14 0x4590d54c1c8695e52886cfc2660640c35bfd7a86d6d2e0ee5e9bc818ab4b97e9124aa983c7c48ca9a1a0620b3f8f91f06d46932cb878869b42948d1c46945a1a9712a48d3f369528f0c321a6d4bc7c478a543b2dfe0c29511f7f88fa66064ce1a6d5f8c311f26a8f6192230a5415e5fca6864795d8f94750c4d66ea1a46a3a3d1f81846b0e1a6d11e92986a921a21dfe414569563a8d21a5fe7947a2e0ebb)))
(k 6 11 0x15e5f82fd5a9967c0c33d0f81851a9c2052e52afc8fbfccf1764494b0f8685f99f0343523390fb11ebb315fe4cd5e08948d471f21b0f5390528c9394eaf20a514c381c1e52a9))
(br 84
(br 144
(br 83
(k 6 8 0x97b1c5dc7c8fc3454456d1d7691c3c578e64ac359370d618add1c9ac7d0d10f2bd1b235d835a532f43c4688186abd9707)
(k 7 10 0x9710741abca126cc713f8692f31e0ecb12e1fe83ccd363fd1f0af50c1d8620f33638479316381ae5ec72be0f3365a7426692c9d1f26eff47892c7c4f90e2963eff4d8266470501eca5a3c955f0f11e28e8f458af06d1868e9fa3e4aff6584d92526596af0c28fa5245895999472a27392a3e0ebb))
(k 7 10 0x518a34ac51c352ec309994ac34aa0a40e4eaf1f612e896188f08738a6ca8b2d7630c43bed8aff1862bd764dc7dcbd8a2bd2f65862c3421d7661a254f0f0fb1f7334e88f3ec7db2e164dc8332c52bed8a2249f12e44a4c5192782a054ec7))
(k 7 10 0x8690d87a9c14b0d53afc25c8923a8697ea553b1c8e93729e1ac515e85887c354e29d8a18a53c35035f8c50619751252a9d8f2d15e4b59e2fc93b3d7a4e5273fc879fe8917e7d9fe970c329cfb96818d02a79cb3d8e2bc4b986c723e47e46bf12a1f4c35fb3e069d0c313261ab44c85966eff40d86bd678618c32f52f1f14e9385fc949bb0dfe494c381b3d3b21))))
(br 99
(br 144
(br 84
(br 93
(k 6 8 0x43c8289d87a9c8292d2755187b2c13b2587a9430cf24cc57d1ad13fe0a55c1c3fe2e096a35fea711ad182892887689e453a74345969288d53d461eb3)
(br 148
(k 6 11 0x4eb448684989f619acab83a8427e6e6b996598196971ed26d129e1a89861a847b18627da2ab32e0f2d2566586f839861963d87349e0e2356693688b30e665c1d4f05)
(k 7 11 0x29c53af443d05419568b9a241453c3e5a5eb2c5986bcb51b4b8832ac7f8e6258ea52a5da30d11e8392b26e8341e0a55812e5a972adae414ab658ff4dc8f1fed715a6ba0a55c1c2ae0e11e579860acb4e89384ed6dff050479568e4665e2a32f0556593b278280ab0da8d6c1ce572d7fa5c25e9aa365a21a399acac9ee0a15f0565c1d4f33)))
(br 104
(br 78
(k 7 11 0x19f13032ebebb33ce256cc70f0ab33c3891abba08618632faee6b0719e43d0733e864cccf319030ab83ccccf3fd6450d27818cf89867a7a8d87ce49b8cf32e8693867d0c2cd57278982c66ea128693aac4d57665afe0f29)
(k 7 11 0x236a52cc11b508e2184711651aa55fa442352711a85348a521a8d20f3520b2794a9c4687fa5c96957073caec5390f528949271fcf2b350b3c86886c14d240cff41c5d3c8690ba40d1341d2679a1843e7a8e9e64eb1))
(br 88
(br 140
(k 7 12 0x1674145c2b4bf92a2e22f2d5288f32c494ba659fd2d435660a565c5c53c350a22e92acc35d2e495665d1272cca58bb2d3b4713a868bd2745091e6b97f031463c8d730c352e25abf12f42c354b3313727683569372cd1620c4b9072525659a2d3acf)
(k 7 11 0x1c4a10d72fc82b2e668b8ff2b27fc1d05539a48690d40d425990d5f8ff0f659c0c2ccfb0d6b8972ac564ff418ff564e34b15abb838ff40c458ff3ec1d9679266458a533e261f43cc960611655d060e2962e1a486a828bca425cba41d262fd2545d4a7938d0c879566b925599251571319e41e67375090f2ad9641cb351e9216b83aac49c165327))
(k 6 11 0xa52728182eaf4bf40d2e9d05ea2c5ea0e662b4bd6192b12b41ccc4784ad06af8991359c9459a2c2cc8395916a712516641a2765a5a0623c2dc4c639cb0d3acf))))
(br 104
(br 135
(br 156
(br 98
(k 6 9 0x226894c4cf1425494e21d662cd3155d1c23454a1d6629d9f3514e17e8997ca759a042ccbfad844aae6e2ae26538a748952a5)
(br 84
(k 6 9 0x11b0fb4394a9d13a1dc8f9f89512aa732cf610e9d4352d475121b51d59aec21d3a10e23cda21d3a4dcfb44d665a08f3998643d663b0b)
(k 7 12 0x13aa71354eaeccf1565f94e2822cd2d4c68e225fe9aa744797e5994ec95d889aeca70a517d3a3cacd9e8d0ab4a942166a10599472d44a9446a9d0a146bf1312f9965faac286b698a9d220c353a84599e44385952afc10e89b88fb50e6a8d0ab7d9962854e0be79598b30eea50ee5f5f8e53b0b)))
(k 7 12 0x9894ec923a1075d8633163b514489ea34c514246d46629d089aec9a98c5f9668d4e947588599566f628246e33d2c46787946889aed8a14e588c351d765d2266fb4d05122250bac842d2798a9c226a346898912a34293108f5194f5148aeca08f2b164cb446d76434828db1da890b2ecb1106c517662c34564a8b254e32576629b6ba1635112a5890f5d4e9471475898b0513f99a8e32c8985d665aa9))
(br 129
(br 150
(k 7 12 0xab2a447ac4588b1508cb55a245d92f2d28f2bed75889d09da8ac57e9716947858b24976b84eaad964dcb12744984a66e934889bca53b0b14922e9bca522c55fa945d81a5067f58858afca4b24a18598a42c498aa3fac4c53c82fe17394a44a62f5b4e8d722e939fc8f18b4f18a58cbd52b30a8afd766285091eb10d6659572f13a1fc8d31522bf94c1c5da568384193a3ca8566cf)
(k 6 9 0x94aac2263a20ebf0a19b9174dca0c1d7f5194a7482a3a13a86a844365ec912f59c1652a918a8da16021d06a986cdd562ec59a5f0b6489d11b46aec2ce3a26ea58db142751b9bc2d7f39))
(br 84
(k 7 11 0x85c744496235d8a35e172d0fb1f6ff998b335e17310fb1f6c5a3a664dc59956d785ce49b8c9598ab6b82acd75196337869fe18aa30ff8ea1ab17d8fb186a79feb382d444b62611a9f842cb4379268da7ace0a51cc92946f14a9f4fdf729)
(br 156
(k 6 9 0x2fc9d0ab3264e13564a461a7fa9c235f62357e17e262ff4354e9164aec5f852afe2627cbf2ac2facc5fa95f6c5192325664be6e2cc1ad224ea6eab6b8b303bb16b6a54fd3709d59b5d7f0b)
(k 7 9 0xa720a3ecbf29d92bb1295fb147d90b13e3797e2c446afea2fb94a749e8fb2cd7649d622fc5fb5c5287958912b385885224428beb317ea5628566a262c349b9375fc2e6229efb44c5997e167278985fd45277da14a794d5fa4e4b8fb5da46532d)))))
(br 100
(br 84
(k 7 11 0xa8c647d92d2bb51358f73121a8c88ca8caa9f656c16a221e135fea398c6c8b96643d4e14f1b0a39d54f2d86ac487a0e25aa8c3e624c426d4566bb10f5394a5452d5983795e97a9c29e5ed7125598ad4b4568db5d53c3e622cc98a5425f318da9c599864dcaf4bd0f53cb450c36730b14e226a735d4f968a7568b320e30d672f1ae59abe0729)
(br 150
(k 7 10 0x5595e157175f82692a8159844c5c8b112c350c2c59aec4b92a478ab20d42114956b8a4c9d192266b8bf0b5991942ca4a3252616b345ac41c6161c6a2a0893d04a094c8b589e45f86baac4e64a2ae2ebf8588bc2c42e2ed75885d156529bc98c5d7635c4ba848914f509af291517f8b12bcbf85cc4ad8ab2ee0e5355b9c836c2c8d98c3d4e91)
(k 7 11 0xaf236b1085cc61e27f0b1355d8579f617318dafca685dbfc9b91a1d4db0b9888915d85a6a05197f6585d74da46cc61ea7098c6c4c63687acd762053127a46ebaa185886afc468869fc94a7a86a3636a71258788d8d836d448d06d46905434ff1b53aec2bdae49457c3c92c6d7e35d5b2ba86cdc2a26d98857d76b70f53c2d2339)))
(br 140
(br 84
(br 135
(k 7 10 0x2a75923c4abec97ab2cb12aac881566b61bc9328d5998a9c9289512a897d8c31124ec95661518bcbd96234950e661a8d4f0b09d98844a9ca694acb14643acea2bb1064bd9620c97b2e2e21c81102b3295f62cd4ec513a99852b2c7face2e2cc4ed475993351d4b2d7d92d030c355e8310d96a5d4eb1)
(k 7 13 0x13735c25d42599af251666b821d12d785976c30de2162c61a972ce5e1ecb3a79312845090d4b86f205672f618a32c5ae10250acd5e12d58d1c58859a3577517fa9c53e8e4b4a8aeca8b15fefb12e1966b9670b3150220b4720441b147f89782b2c52865d7c276b27fc94c34bb5c564ff92acea211f2520c4ea5cb35086b9ff2512e5994a7fc5d6303))
(br 88
(k 7 11 0x86d3c7f9512961a87a9c5f9ae5994251c95196ada6e86d461f171477f85dd4cacc361efb0d72ce4a7d8ff4589714a4b96667a2c5292e59c5cfb408a399e5292eadbee1a7916696aa22ce4a998b4bfc9f54d517d8419f6cf24aa8a5ab316625cb3a39312cdfe4b54b1787892acc20d66cf4b45999e5ed46069d)
(k 7 9 0x11d12e529130d113448a526b0f53c2c2fb143ed6644d1217f0d10d2ea249aca54e6282cd2644c2c52b147d8c381b3cf32d067c9c5397e978789592559b3e0619f035e859a152715b33e6a9719e3798703968ab146a74c45f9335ea5c494a787acc598a3539f65049db0c51d66fb898b381b3e729d)))
(k 6 10 0x4ec2c49c14fb0951565f92f49539f63ec5f9f6a58bcb429e0a4b5f6a917e829055453a4155251c50a965b03)))))
(br 129
(br 84
(br 107
(k 7 12 0x8728c47d0b37b0cc52c65a2c4c591b4441996688cb30e5a1869d50c84618a16294f47d0e315460bd65c8d1f908a5166529fecb24244af492a5d631915e8f896acc949a295858af1a225ad152a8d8a12e9289b2ce2e68cb562c9)
(br 101
(k 7 9 0x20a5d98aaf04aabe2e48cc983ca462a1e545fe4a84b967512a2ff82c644bb4411743592af948a511eff22e9190f52abe32b1091abe0e13e57c1e662cd2320e4cd4a9f21e49d179190d83abd6248c43d4a83a7c8790543d239390f2cf238b90f83abd7721)
(k 7 14 0x23eb926c4aa4a4fd234793624a48e2f2159abc688d13253648487a0ad1478b111e439279290f48e2f2120a43d0ed159bfc5599215996aa2ab6888f2bc929a30f1a2ab90c1c4d814682d44a12963290a7c90abc464d14489d4da5e3e47c82a42ff12a414c564a42af5982bd932913e5dc860ec3)))
(br 93
(br 104
(br 95
(k 7 11 0x2e51b0b98f8979bca4649414c8875889527a41d8a992c458aa22f937413ccb44984b8de4dd07499e686264b946846962ff22eb348d372106d9192e13685aa219337629b49733d460c9a8c1d56911360adbfd2e91a6e42287214c8932168725cb333cff13747d3662c8e721376326e5f26e83a4c62c8e529d)
(br 103
(k 6 8 0x32c0b959a0f2146c8c2a3254e8659e65a234a332c4c93a46ace7204bb2e4e79043a65664ea36430f0795896705)
(k 7 10 0xa1cb4324794692d0cb91a764f390b31bd1a51d4345851d33439684c9c48d4ec8465972ac8564f29d3792d64d44235294e8559271fd2eb19692707993aac1e5564ea343fa4e49894c9e469790c1c908b311a9d87849d6721828b3243053250e27490a1a9b24226d3b1f1254e91f90acd2eff)))
(br 100
(k 7 10 0xcb2ccbf0a35997f41166282b34b8cb4155e1fe8b09b57b2c2552eb3588a0a14a89b4598b34c86d529842cc9542ac57f2d10712a9b32d2e11f4dc155e1f52d43447e5a868fa9525a10d9ba3f0b3167241d17949b57e91)
(br 92
(br 144
(br 70
(k 6 9 0x25ca52cc59c948b23e67a0ec3091a1f17598af33d16850cf43d233fd3243d866d20e4c90733d1691)
(k 7 10 0xff45acc11ead8cb3c126af27c4993e45ac4e30f030ea2a1a7ca3a86af83aac3fd0a0c299368b11326d568af1178c9ad07318879276795ecb2870722e618914f90f4654136c7ce214a588b145986ff4da5c3889912e52c5d0a2b5250ad4b89b52c5cf21e4870992b63e14b512be867113386c6446d325451d8ba6cdabf))
(k 5 7 0x28297119a0afc83883a3f4591a0a23491d157e91))
(k 7 11 0x196cf12a48d3a1367122e45a565a972aca0a46a893741c9ba0e9914b1796afc2957e32cbf33c87a2eb321e7f99f0d3c84ba5467af42559f2d5453b190cb495666788f24ab303ea7c8f939431174757b2e1e559431331f24f070feb31fe5793a22cf29b4b89321aa52cc4994a41ccf294e34312e5291725b255990725d22166919f53a9b25a5690a25cb348ccf4ec657f21))))
(br 100
(k 6 9 0x2a22fd430b142c51965f8a56b8a13a9070e2d7498a12fca89e58a25cd732c509ae65a15632d2524a5ae35c36afe165886d17e65cb49397e116a32fc1f693056bce58a91)
(br 92
(k 6 10 0x48d05126bf1664998a2459f3920e49c4da5c26d7f07588b30618ca0c418a123463929194c9ec41887a468d5988d24f2383a2c459074184cc348695440a4a4c91d2e10248a2c9946b2d9f21)
(k 7 11 0x518ff2d484bf106c5095599ae22cc390b3c618bf9192930d6628292accc367a7425aa109996b5d9e48c6ba0e8ba0c919231332d83aad961234aa744d8ee915f835d0f52b2c4bafc41996cf1235f996106d732d9e9d8c84bc6422e0e117434650620daecf23241d5641c8ba5d36bf28e8b9ae5264e8c9195283e9e527838712868c9ae8367b2e42b1)))))
(br 144
(br 84
(br 83
(k 6 11 0x5447b48c96aa24eacc369071ecb31b4c22ce3615f5b41e5a1b52341c57acd3a2cd078f87b087a3a6a56dfe1055eb341ea28d)
(k 7 10 0x4b51a44d5b3caa2b320e46c52a0f515c88ba94b965a7c65a2644e0e41e5a1a26d2cc39c1d3a41e3e11acb196344db3f2cc21c739297307a8a3c839075c84ac8d512471327f1f2a22643291b25a3c1d1e2647b294529bc1849d9289d8ba341e64a8bd4596087a3a64a89326f1fe27443a368f2524665c5d66af))
(br 92
(k 7 11 0x2a26d19e599e4264da3c9861e46da0c3453848aac9fa36976883d2a26d4f89ea3c6d20eab458ad08b27d5f3d1265595a4f88b27eb3511174f9a245ac4f27113261a3645ca757916688d13c90733cb328a910f6678a759a146d3a8839072453e41da245cd12b67959df49d81bcee59a14aa9b6830da882cda34108ba09a2a2a44539a229c6b4594145c4b94ed159a167a8d)
(br 104
(br 76
(k 7 10 0x14e8514e910ae32d2e48e0e7911e2454e9d0ab488da41ccf0b3a391391a341f562713c86b23c5f9c53b430cf17b1f4b49a9e88d4892d0fe46cf50a0d6388c74514eab4ecd45999e51c479673d45848ccf41cf3452ad3b27)
(k 7 11 0x12d58a144a91a4888d4ece44dccb56d3a19f354a84b91e9d156b112a25d6219e7711f070be61a5d3b5938833e6a4fa544b9fe1073e8be43d4497acac4fe1dc8f27a9516655877ada743b9664788f25c5faac25cd633c973b9675b4e84b4ada51a79))
(k 6 10 0x5f967172a27d15a51ccf545968b3f85fc9447c5c41d968b389e433d5a19ecb2b45fa74e20fe4fa0e67b2cb393a646792e45ccf65827d3b2545d7e495172656719))))
(br 104
(br 156
(br 60
(k 6 11 0x4dd271668703baa4950ee7f9f91f44d27918b949c8759a7c3d87b5193e316461328759afc56d0e4d53e44d464e90b2cf274d52acf27a23e953192d1570d12b35469593fc86b2465cd4fe97)
(k 7 12 0x990cb29d328d12e51b2464d7412e53ae51a27ca762c343151211acf15b59a5ca718abf4c89713756d2ea364cb428cbfa88bf628a891262c750d328ab3149996867c4c4b99efb226cb1dc1ad324f572bf12ea7468bf23e1dd7ea32ba9e8899b65a86a9d92910c92350e28c44c4d3e52c59a471311b86a5ac953aa45392e5f889aac9a97e6317f0b14e5fb14be4b51d0bf96d1c6792f350959395246bfdf69d))
(br 152
(k 7 10 0x5898a8909729c962cccb29cde9912e25d622a2bf51b241765a0d653a3462cb53229c5f862afd4620a551125d18a6d53cb5929112d3198a21c9698d2e42cc5558a30a7b4aa27da1d1a3ec4b97e6305f5fb14359228d0cb04d37a9e7a5fab32d4ca74545663fc4693b2532c9693a954783b88d47a0f250ee1ec6f47cdccb4f92d17da590d82a348daa296b254ea9)
(br 150
(k 7 13 0x25d231bed33d2c42fed2c554423cb312e5fd0c3189738becc5b4aa29d1132fd3a41d8a9113e4389f29cde469562c4c34b889a34ab10e974e86f25cab48a244f93a5898a4d5273153212e83a8f4328e379635128f274d421d7ec5b484ecd6b27927a28d122fca7629622c6a20992f90ebf0b383996a1ab6973c8bf28c5fa7a89a9d22c9)
(k 5 8 0x4151a62cfc64a2c2f64a8ea1a7911a3ca3a494838ad9bc43a5cab8ea26a29d))))
(br 100
(k 7 12 0x42d3d4acc519131538c525457ac5964c57f2d15d9893104d49a09a8762a6489a098456c958bac65ab326a1dd8a0b32c6862fd1362d049a8504adcc54e7762a465b0d131545660b13bb2c98acd5e24459c644fd1796916414b157cc51e544a8a2e5752d25a1c46d43946c586cc54ea9)
(k 7 12 0x3c97e613145197f518689517e3ed175995b3cc343fca58ba756229445d1e6594e23ccb29c4395928d4f5b4494a45d675112a3ed0e12a8d53857a5459a1cac8a2a786857a562f3114a2962e59ac55319)))))))))
(br 134
(br 96
(br 107
(br 123
(br 100
(k 7 11 0x28caf4e45195f310c3266935291f186a097c40d32bf0ee7f5185aa0c504c2949f55e0899ccec95a4c3e86540abd4f35126378af1bc994186b0d63fced861952b53aa430d2e25c89538bf8186f07d52afc2f8dea749852d267d126a72522449329d0254a0d5f0b)
(br 130
(k 7 12 0x99244b90c39f885a66a23454b95cc45a881aa29b28f0b4c94d5cc8457837a6e4192a9b0a381b14499722e55f0b4c8b9618a8a6cc52765e86f4992b57c2d4f3912651e060835794649cec40e8e53a6e9ba882e52a6894b53a4e1729)
(br 95
(br 77
(k 6 7 0x7f96a27e824d252909a24ec6893f1ba0a0c25258d04fa12485335329520620494a54fa3348514a51c0d325a969277214e44ba07294c5a337)
(k 7 12 0x13b0d19c9514e6829bcac4567657929529295a9492368318f370935192952b46a27f08da5733172d19c8a8cad3b9484c9a299ce42e5a331276a8ca6962143dabc358a38dd8c5a8ff24d4657d368215141c6c98951949ac4994a5a9ee6e8d1379c8a3a088328d3227247e82a368b14578a516aaf1624c94b03419290a5b491b330f299345270b))
(k 6 8 0x14647c8540d36892e44ca1651cff2a3374dc843fa3e52d5e51ca8a07374d90314a57d2e164ec9740c4b94e4f88357d2e6b29))))
(br 129
(br 98
(k 7 9 0x9913b51b4427c9b28e6e2bc9f5c85c94b3d2c4459a24ca8d0719094a455e28e9bca54627cc728d320cf41ca5a30509b136af3790b14a930ce48a6c1273b3fe6ea34c848937338b683106294939ba8da2bf)
(br 103
(k 7 11 0xb52fc27ab5256bf4167248cbf41491a7a4ed7f3594a344a868c8468a8e46a920b0b05aa25465f88ea245f95e588975a88b29e4718d467da48b138852c2c5796224640a7c975a8409a2555182d48b8ad9c2d47d8acf52152ced0612e8716c25cd6b509f5ac1425c839dc842da1649afd7319)
(br 88
(k 7 11 0x2166489f8ca0c25616bf0638da9357835a4c29f1949c2ca0a329b5f857a4c57c2c266672445b9d94166a6d927d1515f952414bf8584dcdc83476329912e51899a0c4f9c676106af032a5c9140afe161b45b652491233255e4fced36b5)
(br 73
(br 133
(k 5 7 0x1525990516719a79bc4c9a31f23e20b19a7abc5b4913466e2445c8fa36c669ebf)
(k 7 13 0x1534115321243190a34151a48446a8e325f2321a25c9468d4667a4664215e9b5f8993460b510a948592cd08d26c5cd057e19b41648a30832fc792bca33e8792fc4ba8d73410a3b68af3e87120d4a27cbf5ccce331511a6483eafcd14d8345468d08d68c141729bdb6564dafea217f339a8af1471f0519acfa5c836a94b968afe3329))
(k 7 11 0x13f230a3468834dafc4397e51936b50b54d850549afada8d26d46c9136549334f841d3c91bfd4627ca79fea35cc649489727a9b1023da8e32232a32f91913e518834dcf4235464dafc4654705a889b66c7c4d9524651d5985aa6c4599ab3a7837aaeb312eb58f84bacc5aa6d7f0b)))))
(br 141
(br 98
(k 7 11 0x28caf146d108b3454a5c8a7a5f3113e26546b90b13f89951a94204a7a95162954eaf41c6451a3229d2d28e53abe73050a72329f26c1fccf4bd364f93914b2f519de9224523272a596bec4f8c74c8734d81a6721de327f5283492a4694a6114afb0f6349224694ad10d23ba654612aa4c5d5ebf)
(br 103
(br 140
(k 6 9 0x27ca307b9da5c27e3e22c5ca7e765b12e4855225c4bd21a4a2d4a242975c9dc2a5361c4894f8448fb374b8b522c3ea5d4ebd0455467d2e51a17252a2d6a1c422ce23ea9c45ae52eaf)
(k 7 12 0x2247d97f3104d0de955fce41a3233345392b4a8d191c852e25e9b292cd266524b6272a0a8ea496d9a8b7daa40d1969172f3352e0a344ce56a26d7f351161494a912972fe5a29f3982c2c2e4cd0e268973214b85ccf5215a8b1335f64e4898289f1dc26e6ed12e57f51))
(br 88
(k 7 12 0x3c8bf4c9f432853a0672890b525afb9c85a9f7490a78296a26e651f44d5f9f739a8a6c4b54e29c97a5ca89fca8a7df6254a7057cc54e9b64aa45393226ca5abd6a15e1fcafa7ce60a0f6c7254828975aa0463a952125b315f89d8b38f88326d5f392774914e57cc5930b04bd2e6498c1067f28e9f6b988990fea311f4ec64abe721fc3b9e62a9b3e8a32bd3313e20d5eb510a96bec57a9d4b19)
(br 83
(br 87
(k 6 9 0x2a65b21173052d414b214b8812950620ca094a51c2e4c72f40a5cba16a8126547190a5459214d8a54644d916a92e89924546c9)
(k 7 12 0x82a253d484d113b9c99282d3c45841c2e772f0838ca0a7d91959a2e4d49b2a49ec653e10eb50b98cc169e12e9b2a45a92182c2c4196a27c41a951613e831ad8e1746f1ad2f1997a145aa0a4de32414fb2d53e1fcc7232b52329cc169e18e833ec8cad4233234d4c637a5e5ebd2425191982843ce44f90f191cca35a8952a4b31528ca8d92464a08811bca58ccbc8cc146891952c852f1f))
(br 68
(k 7 11 0x2cca32a49787f5192d4dad451936bf3ec26d7e45df7311661a546c90b95f89f28e9e20cb997c645492e46497ad53625c4bd053350a6f095a5a0a7f5986392eb35fc2c416a20cd1035151afc59ad451966c99c8a926c9f1664f8b35ca5e82a5c1024db68813e8a8a045d5ca8e331f)
(k 7 12 0x1e54f3469690ad44d88fa5d662a49927aa541c6457a422cc3e906af9eb244d8955994f57c14639a23442da554a2555e25c9559afc7d97e0a49f4518f283a5a26b5136fb0ee2cafe7228c98a7ab326cbf6487d29452a0d4b0a5418faa30fa52afe3315))))))
(br 138
(br 99
(br 100
(k 5 7 0x14e3f90b57a445997e57a3444d4e24d62710695a962464619f68d5193124d4e89)
(k 7 11 0x4e4979c428d864bd4e45a249495215e7d44d1b231139ca525882cce529538b14bcff29d12b510b9c8499f65227c46a8cb544afc42c51a351228d5207fa8d128d14f0b14e1468d52b1453906a99c8469dc28cd2388519a5132d94bec468a329d1222485236da17a890e24194e850fb418e28d988b528c519622c5069315e1ad7a20d2624d62a73e8c510e3f9267d1c47da9d4b19))
(br 87
(br 100
(k 5 6 0x66a6c38a2c5991693066a6e2e5aac43293622c4599552528afa9638a2d22a7)
(k 7 11 0x24422e5254ccc2268d94c8c40a921234d98a85d24f22ce525cafc858a71027f07fa59f4538fe22e164d96672244a51f4589c65233d72b51164ac41a2d461722ae933ea473b045a4cfa5cd2e8212e52c84a3538918de18d027d14eb925652d3e29d16a55a817e3b4986341cec5895229c7d40a6d2b0e24189da0e96959369f0fa528a5093a3ae4f21068151a2e6719))
(br 81
(br 73
(k 6 10 0x29c538fb190fa8d095c64fabf14ec907f93e894688d089a92ff4496cc9549330779fca58a1ff574ce32fb)
(br 59
(k 6 10 0x205f6a905f9f7573ec64465f6b10c34b97e22d921625d03ed24f2ff26281232a5276c97d9fc5f88924494a95f6c5)
(k 7 11 0xa926c46b3c54916c513e488fb66a24968896482a4c59fcee82256b513f338c88d11aa91128ca7c9183ea34a919a9ba092b8ca049b1f1fe3f8b316b219194b09d9169b3f86526d4e16645ced3144d7d9217c98bfc54898bfcc9459fdf620ca7112112ff7d9928b08d11a3f9feb544ace5a69)))
(br 75
(k 7 12 0xb6b322c64b0c5899e484feb5136335522fc38ac4cd2a4fefb0b5598b5448599fc30cfe5aa26922a45a97f0b0c35993e7f418b51165aacce20b741244b508d2cca9a09f6935c87f16645cbcff53d2c5243fd4e5fcecc647e562c4a74d89327f3b19f673355226c8329d7a26a8c9867da243094b4ee6a0a52dcee327da0c3ed1949ae53e0e22d51941b3c5a93e66a244659e7fa9c0f2938cae51733)
(k 7 9 0x1929b29c2d53653af43ed365387da6d9aa913b26d6a071485073b8c93d126b17da7c52cfe6784d9fc9364866a6c9f7d8a4a944fae45289f428a75ea0c4f86b4d85c9ad4eb51064d94b24d4ec90f217a9b66bee668b)))))
(k 7 10 0xa0c7c5f9933313364ac42a44cc8b54a6d2e5fb3c3255e15ebf12ac999c2c25d4a548a913d9da57195387d192a914a4ac42cecfb1958852a5ea746430d2a1bd4f050de5286f2954eb50655392a24c9eabcfac912a3d89549afe16c7)))))
(br 95
(br 102
(br 105
(k 7 11 0x9c9644a4ca910de89091ca62e950cf24d2a137a09f5173ed12a30839c87db3e921173ed7667d242ed3f2932849ce449a2f294aa94439413ed2645d3e127390f78bca52aa10934a917408810ee9351843b3c3e8c23ba4d42b9)
(br 133
(k 6 9 0x126a3284968a14b52a9915e50ae4448af409378d9eec92667da2e53c974dd178d85cabc9da55ef3926e45d6652d3707faea66126a12be96f74aca43252a5c85ca0483a553321)
(br 77
(br 123
(k 6 9 0x829429909950a244990540ae49987d264b48915cc5c4a8991bd7333b191f23f331f44fa5682a644ac5cb64748fd05479bce45c86f2aa4c56da0a4ca54a96b26a9945c5c8b92dccd3f29)
(k 7 12 0x25264acc378968b36496c8d9464fa862a47d2981a248d8af9f96647c7f43894c0e6e930892e6824cc894c6da113494dc36ae6a222e91a827dd25130b1d0502b98a9372da2e63e8387d1be6f29818b91f49b8952e60e2e6a29990aec28cb9408974dc1b68e28e6f398d895176518b936a6642cf))
(k 7 11 0xa34cca7a2a99a4c51a66cf1120fb0f113332f92914f94c3d334a8991f5035caec4a849a554a176955787b16d42f7067a644ab26622267219267cc5390fa45cb35093b1ec89a9e98aed2b299a8649f43b92a99126378774ca672913351908af1262ad328b8a4a2731325f67712e2274145cfb50ace2a192266722763da5652a52763dabc24cfa4caadee7f))))
(br 127
(br 123
(br 77
(k 7 11 0x9910395da410a81d465621666b90894b90a524a74dcb9a891744e2b310ce256af40d4629c29d126d14ea30de3e94e68a469a28699a566f2264a9f44aa2682a6489972d12d91d47d2b9bce444c2553268cec9e22b3b3193b2ca58cde0616b3b4cd376984c5333726749034b44f242881ccd4140ae6a321)
(k 7 12 0x57942284c2449ec6b0448a34cc56633b2d2a885b112a39ccac8ba6ebb1262a2612724dea2892829ca4293958485a2b90813e9324e49bd4656a335849a8ca1192a52bcf623e90ae42947d2e6433712a449a3355da342644ca8cbb98b142ee922ed724751f23f33177179c8499625acee42d3))
(br 138
(br 92
(k 6 11 0xb515e1f65b4986b3ed4616c635dc6457a344b946d312251a423ecb69b0974981bd268d5da7c8795e28297498359f41ae9f195189328da677)
(br 83
(k 6 11 0x2043ea643d976890938794663840abc448fac70d63ea8cc621e638c735a969628c3eb1df627d77190a331e32c50c927e669b)
(k 7 13 0x176993244ecbba7a664ed337dce40fa4ccee9e4b449cedf719126998934cc9a1266315e5196663a3424d8ed30c628ccf468a331d8a999d8a322e4fb4c4cc0c8393f334d826a64a0a327d12251aa31722e26c8d135329f1328b941464fab35d891aecd327655e46a30c62694ac718f337dd240ef47518c526d5e26c33b157631462bed8f13)))
(br 129
(k 7 12 0x484eeb926c067269a337254a8ae536891a62d49bccd36b114a68b145190e4b8a395b3c4a8c64698a2e53e172991f4d14d9514cc8c8b9a8c7d0e2820fa4d8d6b9a8c7d2e2bb4134462ccc4c9193e9193089b68d466ebb)
(k 7 12 0xd33326645d768923f3913b67a3f19099ac45ab3c3ea66bb69c849c83da54d35889da9c9705b7da4ca31f6d367814699a5cc43ed0aa5c658a12ea50c54ca1c29ea226489b488d12a4fb4e725c84ca1c9f26e9729c53967478ca14464c54c9f626e632ccfa9312a5ca32628a7a8abd770f))))
(br 137
(br 123
(br 144
(k 5 11 0x649ecab454498e62e40c68127d3268cf50a8aa6c24cb6154f61553f2d69f4d88d5dd0d0b)
(br 156
(k 7 11 0x9927c49942d113b2d8f65d9412825b4dd37430be2828b9a25b0f631b254229c63d2e762644fa9cd113f1f296a9a9eaf87cd4a08d108134a9d2247d4a14a19502a75786896c52cdd42c5132538d1126c7508d131c63a86970b)
(k 7 11 0x50a46d226d722451564d04878d1a58538a168d2c345262651757aeed213649ac426d0b4993b52a64b9ae850a1ea707d4489a9f53223573418a885a9c539ccbb15757d4f1564cc48590b508aea85418a87d2d4d12968a9fc9d98e1f29)))
(br 135
(br 98
(k 6 9 0x9128e28e8ad5d3331106518a74995e31cfb106d129d4a2cc9316cbb15e34a9c16d5647d475db450f3911563852d2cb65597628cab2ed4e52cab2eda2295f729)
(k 7 11 0x242bb47c98c54485768a8a3aeed21031f09929d03150b35d8fb2dd1e727f2620ee2ccab4494f398f93105c9ec5ba3ce59e5041de8ed1112a75d83b8c6a750453cc62a2ad1516a9333c6793b53d374994e630559dcb3a39fc1dd4e68aee5335))
(k 7 12 0xb12ad0b14e1129aaecb1a3890877a4d1d9e0a79ace458c863e4dd5731d4747c8fa45311a23ecd1a393751d1f5392f51d8f3962c6c4fc9f4c87f132bb28c5aabcb324229341236993ecfe77a38932ecaf9fc2beb3a09231465dd05325a9f69b25298a827db16ae246205299689fa0cbc326764f8ef1f538aea6485926b514798bed4114f2bb29968c5a0cbd8f15)))
(br 142
(br 123
(br 148
(k 6 9 0x52c8fa2e771054a96920642cccb54f8679729fa8a6ca594b4dd8e126a10de0af36d3d27054ac2c2844aae526142a72d54ad3)
(br 156
(k 7 10 0x8914920ca7a89fc8b8795a45cc14a1a7863a866f0b1422e4de06b50a9410a4d40ae54e14a4d2c4fad32662862e14f4aa64a7a9e0a2676753c2e4b71fa083e9127b126950932154e4ca7ca19ba6c5783da554228250c5c4accc4dcdcde12a9ba6ca54c85790a591a452a854ec5)
(k 6 9 0x854d842a6cc624caf5d94a9915d628a1a8d24859a644881286a2b913340cb10815cd45368589ba774907740d022d55149ae5a721)))
(br 129
(k 7 13 0x41c44c7cbb33c2550e63ccc42d7221e63b4c67a3f419c85461ebb33d1f11243d6228d0f31ea34f1766791258cce324cd0b26e527d0b133cbb2a30710f1f8c91f2422eebb074d88cc7cc78583b9069120e9b62a6442d190f23ea84b99499e067ced2b43c6443c2c9b4484d9a685a0d62b518a85a3220e9321662936a59490b10b52b3c52b150620e932a30b0932728910f518fa6d72d1)
(br 135
(k 7 14 0x112bb1330ef1f9c9694e66a33cbb1a2830ee68a9ea27f016d276b948a7a9449a1d7618e4b8b69329c9b92a53aecb90cf2eca7a8a967615629d76a50fe1ed2e2ac4cdacd12d85b5da1e3e297292c4a5a9c5c85b4aaed5f190b18c8a524e521f6cf0933e92ab129e722944f94a43a54a710e53ae576d310e5789121caf5d84c94e8714eaf42853a4c29caaa505b2ed32142556894e872be72c5)
(k 7 11 0x13d4a55120f0b0b526ea79d907266589f49d929aba9c4f4b25cad52642ccf21694a9d42d327a2c53d4d84de42093a797ca19ccf5a609bcced3315243c95e22e9b96d4299ce58a2e42158ac72922bd4e1dcaf5d831cf298d258b17a88c71735795f53d31a4c5c286621266397c21d2a5998ea19ccde171b))))
(br 152
(br 87
(br 123
(k 6 10 0x1024994aa7117319415dd249a94a5d88593663136bb5389b136bb4aa6453a2e29e1e2827d6392b291022053618c3b8debb46ae424cbb2f8949627d419151fca586340c2d4ec9)
(br 135
(k 6 9 0x8312a1067d2e62a93232127194aac42ae2ec51171f426a63438fe994a8951b4775caec0c68129506518838d853e76633d863192770c5408ed76a7)
(k 7 12 0xfab129c8598a2aebb232a742e5e136b142c9cb14b3aee2f1b1722ed4e524a72e4c98b82cc5c5048ccce0e26e2e5f08c9f52662a0c4b5414c8a9c1e3219592a728218d4e505195dae5022047d28450b245da65660ca2cd244699249a0c2c8931ed3264a9d8f15)))
(br 92
(k 7 11 0xd39993745c40a5e162a31710e9ba4c775d83baec539cc1de6e4de761dd429767c6c2ed36539412352612e8d2853e34d1b23246cbd173bc54429262d845551539dc2d9769f9d8bb24d1a28ca12764ecbb3ba9da70f0d146853b4cee1bc68a94ab1a2a0a0a9b4290b1a741139449574092a34495d5c95ccd0f4850b0508aa4449a08fa2446968a352624c39a7c699dd42f7)
(br 77
(br 123
(k 5 9 0x29cd10abd0505538d14699e852523451a10653c568212939a9c53b460a932929b894cdda2a1)
(k 7 11 0x11702cc1df620efb14717a497c51a0c1647d99499a42aba7d7649a9c45ea252537999498a899977174dd3e4b44990b334a89345495a6e8bcb54ed31153f9763452e1cc692ae4867685538c52ec648fe859621427f62977491a22af3d3ed0aa78b8d129c1bd26bb10a4b8935dccc10abb25ed21a4a151c2c176654fb3e6f1b))
(br 150
(k 6 11 0x42c99a1642d8e31e0e8bc5421e160bb29c83a89fc42c2c34b162f1b192468a318f4745e3222e9dce4bb62c3c4ee3242df642d4e464629a62ed3)
(br 80
(k 6 11 0x33ca71a69e87f25c4b90a30b1e1634d9e1847362c6c3166e25d4e1a6a742c3c215324f5921a655cdc3261669d7652f7087b1e6631df60fe63bee9227c85b1d4f15)
(k 7 11 0x16216576344879654f190d13489bbdd0f949510b3210b3150874de9f0f13729b518d8a78a83bbee1f578c86d1f40e65dd94da9564a4c316363262b490d21ee8aca43e9f6689a51a2725d87720c3ba9caa42c3c4c9a22154f2110618e7d53c56322670f3dc42d4f21063c2e3629d3757def5d455933b))))))
(br 157
(br 92
(br 144
(k 7 11 0x204a51024ca162647b4693669b3c5290b0b63e86342947594db19235320ef2368aec1551a3dd156991f3de6626c9512e9b9417b98c774c8870c6973dc4b9ee9f5a89ba1c7725c8591af768a4c264da11fb5d44634088515e811ee6d4d8f7858a08d293176a5a05a6a7)
(br 140
(k 7 10 0x408da4fa1c5196a204856891f2bcda4fa9c5da3e679dc5aa165d82db3ca8aee0f031125d816e72891a33d07b6794e27c77498b6ad6775dd44aa21c3ba4c3ba9da70f05b99a1e2667da5d475184bb3c935a8b51a70f28d2b20e635393e53c55e9ea343cef15)
(k 7 12 0x8da475116b24dee9b042cd3519346893289185ee43c9b34d0b33ca70d129d3685bde3613c9f21c7729c6891af71125d9267bc3c185ee538eed38f853932a09dc51a1e53a667da8246853b4d6a818ace4468ee33c3ba4c35aee1e1265da343696a68a6d0b818bb24c1a25b4994aa3a6c296d149c2dee1f6951dda729)))
(br 82
(br 140
(k 7 11 0x6394e5a97d68cdc688d19bc0c2d4d19b87d3450653c3c8fa061f6950aaa787ce414ed3978bb28e1e2073d54487dde6e2970383cb424cbb0dacf4c8cf2c56a0dacf688550a6af33d0ee8798f652ca14a6aa21a6590ee51b29b54f2118e5a8c71dd327d8c73e83bc7c5b56599c1e9226441cb2b5418c70c72ca14578af629495b49caa37d21f4d26a04126c7859f54f15)
(br 148
(k 7 12 0x2d4fb4f8ef2f2aaf716a831a641e2a2bb2f41e074910f3dc62c0d324850f3dc8589b42cd7035acdc31e2a87885284c76984f99485a85eea70aabdd213683168e9929cfb9688598b0314b85bdc53b4eba9508329cc5878aacbd074dc46b3c3bb160643caa90ba5a9c4d9433d88383cddeed1)
(k 7 13 0x698c71a4639656a23ed311f33da66953868cdc639ee5da2b431ee1952d53a6d0b4c84d8c785a644d8c785a9d932119e33d153161e0fa5a933159792b7b86299e1a6b13158f1b1a71f454fba48b14545899eb509a8a98a9918a7bb450621f1f42cf70c3330c262a6487bed2a0d3316364ae1653d2b264c98acbcaac7c545153f98a3148369c3c43ccaaa92142d421fd0b64bdd4f39)))
(br 83
(k 7 11 0x24c81246690c624576991ee858f743d8a42d620aa48a062a18c7ba6c7bc2c31c553246c62c3c9abdcd33922a4d45db161e07f357bca4639424c8c54084dc6d0f136958ee2658f153ec64455325085d995221550b26cfac9)
(br 62
(k 7 10 0x10e26d331509a4aa1e1932120f198590343e5220eb3232a4b1e2a93063a4cfe20e63a4e1641d36b11928c883c0c8ca0f15a492948481a1f194aaec49a3e95883254c226d0b58a2a149a0a4e424d46388d5052a93948aeca49488d26d2446a0d92f7)
(k 6 10 0x206da832520c6b18ca5443d294662a7b863c6c5dc0c51a66639231516d26bde9243cf74aa6463926589ee13648ac48ca4d0631c63903151224dac4933de92b5)))))
(br 123
(k 6 9 0x81a3e9b0d14995651d4114e68d34a6c5d3629b1f45c51cada6122812066d15e14aa38197ca185ce4499565d893137a8b45360ee9369868a4caf2861729)
(k 7 13 0x15114233c99aeea224c53abd1f2848bd453621c8fa0477698811b45797ca185ce40e62faa28123e579b439a7d4e27c6d4391f2ec36b3cef1917650926137572ae43a4ca0c7c5aa82af1262ed518f8bb29d5f194089117623e458c9a6a33bc544bd76678ee85842cd397ce48fa2b41282a8a2b194391924610632bb9bc0c0da35a1d7647d0323e57a9c5195e9323e40e6e4550ebb8c8a724c5da1da70f))))))))
(br 89
(br 99
(br 127
(k 6 10 0xd2a9465031530f3ec10ed19d9f681b142654e25c44b256210f3251953cec35d6e5e2335b908adc3c91a84b5112c907f98bee2715)
(br 97
(k 7 11 0x10f06fa795b98cf435ab72f21f1313b1924d978a9899fc4b992474de25ca912e4aa144652aaf276c93fc2c9788cd3c8ccbe7a232153394a519509932f8a8324fa42a3a9dd7caf28e64cbe424a531085224d32d2bc3d93d9a87b64cee1ea7)
(k 7 12 0x40d0f21eb127e9bc2cc509962a422acb525ec98a8b11159a9529329e4b5a2c58789fa172116253c3ca5a467da1f153ec4c0c943a862a414c90c940d0f3ea2b411079d9214550f89ad43892a549191c42d4fb138ad3d2616a9307d50a645087d4cb254e2a4438de95117349234542268ba39270f98a358aaf)))
(br 93
(br 135
(br 87
(k 7 12 0x25c21d323eb248299a4c4cd3284a8e25ca5c64a9e7a11b291e4c906f46ae43791aa93b91f0cb5b0ffad9e44ba56321f4b92aea5cc51d83d04334959893123b19adc5c28e874aa2644c43ae49aa8f29173193c93d10f13335934f)
(k 6 9 0x64868a5e3a872a28c8bd5394f344a794f8c8c568a14a7a4d0eff1034688c9e447da21dcda8d4f94e4bc87484988d19d8fb2435b7fc6441c35b467645468d45fe8d4bae425e6acd))
(k 7 11 0x2e48e9722e62a66c5c12e7dc548ec853625c4f9f715485724849f66c1c4860e8b917918cd11d83c852e29c66c85078291322f312427d33592af0af046c7cde14690c666e871358f905a88b99093714690c7e3297818cd48c439218385f03ec8682b929d2f19131b68658cb2451a2666bee2aff))
(k 7 11 0x82a5dff0313e2e52e19a978fc3c47e3645c3ed2eff8a88299a8da5c334834bc561e7f050c855e10e4a9927f2721f63264a431f8d85092aaf13164a527104acd652648c947c47d927b086ab3ed127f0ba4392a4b844c547f07d2e92a975e88ea3f5534451e7628f3ba5ca50a236a5a1c8da529557c64a5a42898a39933b9491b8faa61ea7)))
(br 104
(br 103
(br 123
(k 6 9 0x24d721429f61c1c253379d89cc3d864ed0b5ca0c4a676485fe18b1b15329988ff152509574850b3182a6c90a521367f28e724a5415a84f9465f20c2a576771864d546a12f61f13)
(br 129
(k 5 7 0x4bc74ff14a7714a61c1c12f3b52a0c10e8d5494a20e8d20cb549835c7d2eb9)
(br 135
(k 7 10 0x50cd48f8a712e8328e624dca727a90a0ca39da940bb3ba7c419f69706b4ba9e76b913b418509528b2ee0e13e4bcbdf60e2485533b53b0c11625c8b9dc854eff14214a5b10a54b0c7b4f94e18b3928e5294ea9518b3cd4a30873baa57713)
(k 7 11 0x44c5388550b0c4ed4eff0ee2154ea508ccf5f64f44dd164bc854e0fb9cc74538a32a3219bcc5361dc4dd3628d4e970974dc54912a751a844dd3653c14fb61890a0a7729c9da5d7214eb509b9b94e137373f93763a8463bee271b))))
(br 99
(k 7 12 0x4750344c7da270b0fb9c91352851c6b50c4c28626913fc45a961e294ff81b14418a32d4418a31fc9f9b89aa0c9aa8e1ea189bdc0baa19c89f24c9ea16ab8989dcbd1307b9da270f2264bd0f9dc845abdd4a15321142f77f842c844b841c6d2150834a0c7b87cecaf905a79394665e1564ba9642214a987cb586a7)
(br 97
(k 7 11 0x2e4d64bc3d0b20e7f825afb9ba0e5ca7c3e8e27da5e1ebb25a22690aac51a850526690947198f8972964b9526911b0d73b4192e8510a50c27a0d3241512bd129518a38c8a354a861ea726651851aa539147293083fcf6a942d4e06b54a1c2f8d69f1769722627cd6a114a548a950a0c4b8d28f8695e9294e442aa542a78792117294a626f2661729b23ea790bfe0af7)
(k 7 10 0x2e47da6c156b98fa9c08d4ba6dff030bd4f91f0a93c9dd0e1dc1de6a87898fb7f87f90a3891a971295451a2aaa94d48d8fa7d722441de3e25d0ab953c3c9b94e11a37ca52110a90cc5722431f7f8870549dd0e8d3fc21d521ac9f46ae61ef7))))
(br 98
(br 99
(br 127
(k 4 5 0x3dc53c3cd320e25aa37d8854554f19)
(br 137
(k 7 11 0x45ca71428795653849a1d0699123509567d8fb29c53a145783890ea18a86b96d3c8987ca49fa2ea7926528a59b947122938284591750abc96a955629f3b2ac49922830912be9e8b10a2bd06a787845d3b9688b50a95f739)
(k 6 9 0x7da8c34a521a672a71ee0baa121e9341a1c50a0641c8aa329cbec9c93950939465a6a79d85591545c1c69895132f750a9e62a5094cc506262ab282466968aa2e0e1524892946562832854eaf)))
(br 103
(br 83
(k 6 8 0x438fb58ccca3052a2ca350c6c508af4194615e831475797252a85170f21e15242cc53622b290e68ac6487ce54a06d43a0b3311622d0e9dc3d72d3)
(k 7 10 0x3dd722632b10f1957a0c5c94a518819ef2b57841e66d31a6828af28682f74d9bc8da0627dee464a15185ca269314189a8e1e99081aaeaf3b8b99b8a52e48ccc498a9e2e51d4c66f1b12f43a6ed34d899c641529b96b4d03131529315055e4a5315449dd05730f83a2c11354c3d721a6a94554a43d194e487ae53e2271b23a7fb4d36fb))
(br 105
(k 7 11 0x14afb1574cd36142a521c9b8ec5c1374f5c91f29e2831f37a6e3a1174dcd4a598bdc0ab19878a17b9574b50715234bdc8790f3dd424bcf734a966228421e329c83d1548514f82ced530f1522151f14aa19cbde3a28c8510ea141c829471f0853794a4ed1f40bdc428779888ca5285b18559767720a8ba794f8f882a2c2ed29439de770f5ca9c22a45172f71ee4b50e6f4d9f6ff)
(k 6 10 0x83a269f2bc57a26ab3ec7d8ab5388ba34ab57c6c8388cc1d5f0301dd730744c7fbed3e2541c4950f2b945c1d13578244ee4295e6f0b942aad4f0f0b92be82264a782887172772bc9ca9e1ef7))))
(br 92
(br 103
(br 144
(br 77
(k 6 8 0x21461a5c8b11619a8b5083b9bca74bc8c53a3e336ca94c142eca512e5966f1b9d8bb7fc643fcee8f8a11fe7745845a849bced1f6188fa76a91526d2954ed3)
(k 7 12 0x34c2344bb0cb534e771f18624caf2869f5ac4c2644ba1e6b12eff8fc6435843c0caf23285a5c2bd6af712ed341cac7f83fcaf4691b549a72b45923465321530511f81c6450b4d86771266195e24da62be16464cd246af43c48e3b031428187749b4d1621e3ba3429516d35dc1c2850b277198d81c46d9dc64509294baa61e152930baa114b311261350252ceda6a7))
(br 135
(k 7 10 0xfb3fc27d12264ef1311329c9dbed12a90ee53b4c8991a3eca707b22d4e771514991707548c320e7da4ca769ca4618d35384fbeca74482855269a9cee2841de2a8d3ec4f8eebb11a2a52a55e0a8b83cc42ee0e12ebb8f9f612e819165dc7457e3e2ec8b8394f3b9e95708b53abc8acee5f19)
(br 123
(k 5 8 0x41937331364f96c19a5b4d98624c832621be529b99c14b514a8389996a939593308599b0d36d3)
(k 7 11 0x11f41d4f5dc64fb20e2830726e5e0b622cfa46c650e1424db4c26d2efb66ccc8c9a650457a771997a26b51f689882cdc69a0aa73ee6636889a6e69a1c971a6a75a8cd44c9b94f231334d94ed319afb989372ae5ac7c24ca12ae77246afa7a772f0a72d55f058cc6c34ca7ad50e1195aced2e16cee34c266ae99c6421e9e25cd6b58f866c8c5a986d32660b65acec8b9ec660f03))))
(br 105
(br 83
(k 7 10 0x4544569ea31432f0931432f90c1c13b95a4ca4898cae76819783786f95a4c499174acde770de2fa929da069ef71293b8859e841d3d42a1e6222ca9b1840cf4f70873b91729a789308927a045190e53e0a8b1263dd152ec98ca50e779dc3c1752b498a32ac4551b5194f4ee1e90a4cee28d0f4ec519ef412d497a0a2770f4554719485031f)
(k 7 12 0x26c45536bb216359862ac1f4ee93958ab2ee0e30c0da816191249cfc359274f1313352f16b4f499bc8bbfd36f722a47497a3ebb9084994a4097c958c383840b0d372f20e6f08151a6690c7dee4845190749c548381be3f214daec47c6f11f448eec34dbddfe97))
(br 93
(br 135
(k 7 10 0x4a4a0883d06434304ca9e9f8f9f615e242714f94e0e4ec4d55f131154d47bd455f4f3ba341131f4f9f627c878394f22d173b94ea910e27d2e15f4f3b82fabc1e4be9f2aea8a9e77839f64ed1f2bd4f19)
(k 7 12 0x20e972ac3ec8cc7d4e0ee8294f8cc7d5f1b23e838a7918a708727c4fa5e3e53bfc16d0e25cab15e4f9e66625ea0bfe43078c8ff7dc543b91921c97090cdcaf21d1a30d2e9b7f8a7d044bc8c4f8974a94130d4f4cd0e90c660f030ee8583ba0f415492141c618af47cde9b1124892142a9e0af7))
(k 7 11 0x839ff1508fa5dff03046a728c96c41a5e3f0f10623ea8a869f35821e9f4686b54c7d121054bc2c4faae0e13e519ac8f8de7fc14112a348552ab3b85a9429f16a40e0a894dbdc46546146a1282828974844b8dea38cc7e3647c2a50b0508554a85ee27c50aa48cc7e1ea7))))
(br 83
(k 7 13 0xa567cc48ba0e97b0c67917162c7162cf988a361a2611254b1c232713258eb1131549368ca8dff151a625e51b0c9eb4e6223a61d7d8e4c51367c6c2324f5a73127231e324f5a73b528a9898679768911367aa467977197f82a547311319ea0e244a3cc5128ccb434d12455515481425d8aa8e899ca52113154a5921749528c4aa16333b095102a38caf5870f)
(k 7 10 0x87a5c528cd498a37f8933fd3ed30a544cfe30c648697fa8c858ff138ab1c4bcc322aa53fda609797cc42cb2f98a6c6383bcbd2ec313663c4e3625f314ec9cbfc4b8d6232974ab0c529271387869a244d8fe9912e49aa44d9374589512aa94bce59acf))))))))
(br 104
(br 123
(br 90
(br 107
(br 148
(k 6 9 0x2a34b41c4da973f26ecf09b5290b13f3b30883ced2e4fe9625c9fa8c859ec9fa6c33d5233d2e8b34cb412d4bcd4f64d5371f12b1ad46458a54d89b2fc20d1e20d7ea533e1703)
(k 7 10 0x5a4449932d096a5d13350a325a8fa5d1225d1f5cd444ad1f081d6eb32d2076944a6c33d0a2244d9d44399237cb606a909da7e5766e4dd3f4bd64d20f6544d3594d881a6c45972a53261641c819473fcd297116cf032ac506277519ba944b94645b255321))
(br 127
(k 6 9 0x1694d91fa89b42250653b1c40ed2bf04da0c2a443ae5366d9fb2c1f5125c8cb54b3c5f89329d9640c81b2d3619e5f959659a46795b5d8a565ae6a22eccf0a69a4f65284dcd29326e8f67b2d5321)
(br 137
(k 6 8 0xbf20c4d8cb549b463843cb5768916931c639fd4b2917624d7e1527f2ec34afcf60febf32d4b210fa5c8692a4a5126b99093b27665c3c52cb652cf)
(k 7 10 0x539b4aec1c818839fa0e42eba20e25d06692967fa8afc2fd3f41a0e08354a175d97b2c43c8390737a8824a0c35b2e5acf12e6397e6790f4de5211e67b2d5229c4792ecb64c84949418fa061371f40d7e15293678679d432ccf54ca48f97e6592b6790714abf32c308e234b3e535115b50d2e10ea50da3892b34a5d9611a972957e32cafaa3371274167c8676b9))))
(br 84
(br 100
(br 107
(k 6 9 0x20c20e763b90b07f41a6f3b49cc461c1c9b88f2367f4189b8de93638418ee8b61a9446d064ec9347d4e97)
(k 7 11 0x3fc24e26098cb5219bced1ea5036a44ee7faec90a62899390b13dc84122a723cdb31295fecb12e41c43c4cd64842450e5193b4bc7c63c4cee25e3fcec6386d3fcb5062529c8af9fd0f90cecad94f4ee0e1b44d316632d20e1ed2f1f5380fe6d98836cc51a43d0748a9c9c87f9487f90829e426dac8539b47598a5d96c3))
(br 135
(k 7 12 0x12d4499e529ae267f88314eff29676c70a77f883a1c6f0779da3e8d5caec539064c453d45213490709734a0c9886983a9e5a14e8d25e3e44d0720e4ba0c4ee6283a9d42c30c752852a3c9d94a975c846a9c8f24a1a47f908c7989ec47a94cf7f83886950b3c5086d4688d83a9cb18e2908751166f978710e33f3fa5d86cb)
(br 130
(k 7 11 0x1bc96cdc4dd26bb25e1d59ecb20e09dc851a9765855d2b499972167ae48f98e658cb4ad9e9893729cc726ecf0419a4589b6620d33767b2e42ff07fa089f33c8307732e3e97ac92923e4dd3f94832d9f3723f3f90883cfc838cb67cde5b5913729d079689bb3d2f65cc4de40ca8b2d1f04da5e3e03fa2d9f3765c85fec3)
(k 7 12 0x26ccb136d709a4dc4ed1a0f75936c84ee4a44d917591373b97836cc44bcdb5965b0c44c7f86f1d43f9a663374d8ff26c9733d961fccf3fd8e47c2ea429f29e22e0e89996cf23e89a0e44ca3cc6160bb59909bc8392e25e3e41c63cd53e2447b09a9708b0c2cb1eeb3072b63492197cc4de1ec977f8639dc3a88b34a6c1a516cb67cdd86a1))))
(br 144
(br 93
(k 6 9 0x26432c914cbfc3fcadcee1eb90c9468a7122c96189712e3c90a36a3573430ff4c4da678b93fd2e2146d1e44ddff035fa6c5c9922629b24481ae57f0b)
(k 7 10 0x44c40c9b9927f528b926e6226c529fc96c2e26bf14e29452a62995f91329d1a28437c144890a81afd3613f89afe16c314a588a55f83cac452afd36d709da9d86276a77f853b0c5697ed709d9fd7ea5a8853b0c6497e2fd0aa5a191314ec31af0514ec91ae2268552afe16c7))
(br 150
(br 93
(k 5 6 0x17e9912e910f2648679e536262bf14ec948c4c4c86f25d2229d92c3)
(br 99
(k 6 10 0x1315f962d7142c30c35090744d3915985cc57ea51ae7913151842cde498449b5933141d4e20707297315689c90794a8453b243f98a24c499468540e1665afd4a91)
(k 7 11 0x40cb9ca44894b13044d4e16628c5216855289708952a1537311062e69ba573b5f89bcc53617a5658b39131256a55fa1626cf0899c89b33e5209b42d7f3f1134dd7ecfac89b07b9cafd4a26c9b95f54d5989afc62a9e621ac324ef1326c448c542c9b9b8850ee6121642a2626bf09b4ba9d22c30976198a1373f33d3113f42896c509b1369ace50aa55f93150446cd41226d2967298b1592d7)))
(br 72
(k 7 10 0x12e52b0c2858e03b9b54e8d3157665c3c47cee538c56b98e18b1f44c87a3e1b596a75db24659422163fa4ccb5289b1ec9711a2353662dc5035d91326d0b31426cc5a689db1663710a7c2d8657e77031264d8c962b5d46bf)
(k 6 11 0x18652b1c8991329d86314a56385ca34c55dc3c5c820e76a50fe4a6061ed319b94ec30cf4c4a5b88a0cd4c542cff132e281a16b91319b937529724dd8ad7518ff18a58b5c858fe2bed746a958ebf))))))
(br 99
(br 144
(br 133
(k 7 12 0x192a117e850a983cb48cb2c8c8afacccb0cfafa9d6a29d9210aa74fd7f3b19683c7495885598cf4b60e10a9da5b2f53b0c2cc264c9b285f294cf2c6b32d9fc4c5988f648b32948f5a854b2459ad4de4b5568384c916b314a1e566931262d50aa797899166932957ed7)
(br 140
(k 7 11 0x14e8516a9993313299a154e0e2b567cec4ec1be62ac887ced4a85538b341c3bcdca767b0c97a768d88190a545272329442cc66e1533b24c8d931958b309792d32972d6762d54a8553b5c658859d92b0f35b2622154acb0a79d8a565cf5620beb329c51d0a98b2d7602d9a4f222d4f3b0839d88381cad9eff)
(br 84
(k 7 11 0x1972d26e295971d44cd720e7f864cec4ee532d6189d926976ba9c8985399643865c14b534d45fe25c4c4d655d1c3aa5a5596b516b92d32465ad54ab107facd0e0b5658ff83d452261aec9ba261dc43acc4ecd2a77f89da3c56dfe89a765453b5aacd4a1663b92d1a54e8d25c29cee29cde29d0a43a8586cf)
(k 7 11 0x4f5933b276c33fc1e5fecf276265867f8991292666f3b20f1d26ec304ba64ac9e4b558b5c588795abfcff510b127a4ca9c5396acf9d89ba444994ab58e8589762c4bb3eacc58a945db3e262532d2ec52b3d8743))))
(br 129
(k 7 11 0x25c16667a1e1f1d20e67b0c11f371263f8de838cb5c929196b9961631995bfc8e879465fe1670b6bad41666794b0f8e85dcdcb3618a910f466b65f996bb256cf7f8c5106b121658b24b518a85afdaf3902d5635b4784bac60e2528d07f64aa49499eb55990b26f293152341d7e224b32ec52952cf6185283fd7d665fc2c2cd264b897528972952341d1e41ca55fac449923518a55fb15af2d)
(br 141
(br 150
(k 7 12 0xc51512c53d8b89bafe162c46b152b3085cde62bf9d854b1626a511222497098a8ea29e912850a344aa54e1dd762648914e3baa244aa59ec31162ad7e21642d199ea154e12ca514742c6442c2c4ee5e4faa5624c43c90a54c8c54a958ad7)
(k 6 9 0x17e58a146299f130be4c54a2a62646462a16a8aa5af570a13250b5055217ea514e9baa427d6227e4fac552d7a88325864bd4aa70a752afc87c4c5881ed4652afd8a85b5e733b))
(br 150
(k 7 10 0x162852a44e4858c8b332d522a58a06b54acd9e232734e45f996912328553cec29f292a54e24459922a95d88d03bd050ea9678792a53514e5dab691152a562c4c34898ced522633b4288908d53952855d88d0871ec899b94e89aa59ec3)
(k 7 12 0x11330c912d410e8962844df68730d9ea90cf315310a5389068994f2911d439e552035a9ccf52c647f94a31438b3c82a9cd230cff29632a9a891918a67a0c5d9622958a3cd6c45a9c1e5522a491294528f35b62c4e733b1222a2a55a894aa29154822d4ab52a56216a54bfc44d52a8a4576cb)))))
(br 129
(br 90
(br 107
(k 7 10 0x9b14a23c529122951ea9519290c93fc6ca3ab69fa46791921b67e918711b54b2d4dac41629ed64f21073944890a7a7f25ab15284b506a55f8459bcbf13d37992565522fc8b2b32d529fd670b02fcfe43acc8b5288754841917194b852ce491a4aa90d21e48b41c6546cf)
(k 7 11 0x8c972bb08ca1c43ae5770713f439694e45884fd129b2cd0ea906d5d66e32c9ba7ab343890ad223d759ecdd1f4bc6576ff09ba0f2d94a1613685cfc659368ca5d078e84d89b8fa4c48d36bb14b0b5c825e32bb7fafc9f9394fcde2a519498872329708396a1e8c88ca0c8cafd2e83ced4a41c5285b43d52872325488f232bf9da5d720f29c8b35493922e32870e25c871589065fa5dfecf))
(br 84
(br 107
(k 6 9 0xa3051b14858ff58acd07190aca8c5cc863e12b48e42b96784b6b28ec7c90aa2ff33d629727e2c7218f890ace1628d8a0fe9328c1d56652a6c36a3e7fa5d62c9)
(k 7 9 0x21c21ea2b95d987070a56590f20a5451b3710543d1e4d846cdd0f59a1d76ff0b3828bb0deb3878975287712182a3c9094a43acc51e4282b2dfe1dc1bd0eb306f43c1c971054592ecb6194143c2cc23c77a8bfe428d0a8a731f3591e2955965a5d72cf))
(k 7 10 0xad2649b20e32d7e91121838ad67b0c4684dcfd7e679192763891b5141c91a0ebf17e0db192352ecf90ae44d8b3172978c89ba2c459b425cfa26c58a5d72790970f29b5889b2cc914c859a34bf10a368791b51a21c8523536975cd4642ff)))
(br 93
(br 150
(k 6 9 0x26498a055911ac927e67cd442a62c515b4c54e4d59ea90ee658c55f87732d4e91098cdd122a59e4b8225229f13ea98382a6b30708d314a942cc54ec3)
(br 84
(k 7 11 0x14f11b53c4c21d66ff07fa1d66838b9478b946c2cea28d53864c4c9113e51c90abb295451ab93bcec5667e5650511e5a8df3f0add44ee798e8a8c1513488a7619135652127e8dd741e63a9081ed1e4f9e423e0eabacd45731f14e679071134fcfd51488468de8b23c469513ca7d72cb)
(br 90
(k 6 11 0x5644f92e7d26a9c8972768da8ae44394e04ed0f511e567197f907087539c49d95153a35728512e47a260974796653d45febd09153827e8d9dae52ecb)
(k 7 10 0x11329c1dd468988725c4f9de7f1f32c234449e53e1e4cb4baf419e999a91a27ca76293744c98a9d862769712e2cd4e8d5c87f4d45396256d2e264b92c567197fa14235722e50a4f5222153d45867c4cf232c29d32c31622cca7122cb079659fd32ff0799d865bfc53ab73b46ae6a219246c8b2144b9e6b33b30c2cc974288532d162cccb3cbfe3321))))
(br 103
(k 7 12 0x12914f39196a90b31374ba0c87968a31666932ea20d265d4539484a945c640ea53aa53550845a844b9192a516cb52c7429c548909a54e8b14e4188b3ed1f3597e979d88b11622e769765ae42a54632cce0a3286733516651aa50e2733523443aa54f131197d88512ea13d8b3242a7458a70b153a2d96ff)
(k 6 10 0xa544cb914a296a229632b12525ca321518ccee0ea7022e32a54791315b39ac64588b9da26a53fd4ecb))))))
(br 100
(br 102
(br 107
(br 133
(k 7 12 0x2a4b949bdc5fc0c24dee47e0625d5eb11664555e1fc9314a89173154889726d2d24d1f0faaf58ce47b8c71fc48afe5a4ccc7266a7bdd260a92e5266f15a22aa938a2c38a369957cc44b9034d863c9533498832b43aa542b4b33f9632513659ad44acce5a1064d9672f09e9d52f1f8d87f1272f458b124a9b0b93aa2c2047d928b999a4c49513568fa5ca655f21)
(br 84
(k 7 10 0x15f9dc948b0ca2cc9738d043b95f31099d8d3f2be42245219486f22c9fbec57e4b2113626caa15e45accca15e8115e7156d062a930658a91b8fa2e26c8f11e4dabe6611f334a5413089723c28e3e81a6d6a2928f26c9346df6b112b4988307198a2d5e4a41dc8ba792999cc44bd0556f7)
(k 7 12 0xb3236a32529314a28297599310aa26d0546061a0a2456a049114a56941579c5260af38a9417d0224c8b38ab4ff152625696a204a09c55e22b4118556f7206253034981dd3156877529c457a049120657a4c5aa262a4b4fb2bc2bd3fa0c0c127159fa66578af1674181d7d629b)))
(br 95
(br 133
(br 144
(k 6 11 0x4fc0992a9d5463f8671dd76454b307f4c9dd5f470779297212ac34963e970611fc7d929339fb1c50863c94204755da565a1d44c9fd5f07)
(k 7 11 0xa32bc7b8778aa441fdee3dd122bc97122f731c929fe2aa10ee254ab7b861cfe06112c71fc6387f9bc0c4cd265792e4dc953fbdd432918e4fd261029724a7f4fd421430745e5a17649a9651a663fa055e45d3727692a6ec78d8559769512e3f9227729e276952e666930c34b89517cfea114224c7f40abdef31))
(br 77
(k 6 10 0x1030910a359d060690c7c3f9035c8970ff175195e117494fb3fa85671511202acbe8315485035c921598a0c0c96c852abb)
(k 7 13 0x31d3340d1f1578798e932e2818814aaec528931ed42f70791861e2ae3e1dc4d254af40d76142fb1024885550d2448a0e2a1873b26e4a8959d9ec5087624506ab7b90321e2cd571f0c74c8895284ccb52a57aec2bd3215f3152830a0d5a45cfb0c77d97c7da5a31d174ecfb2acaa2053b57c9543152525262e0a541a64c39d8c7276953dbde867f)))
(br 89
(k 7 10 0x11b8fa249aaec4b8494b58aa42975dc1c5dbfc5295285887cc440cd50b26c21ce2a55dabc40c45a067f5892112b035d8612c430a248b8694594130a845a91657857da662718a8127313894f2243093b7d9fd43150a538aee6a0c223d31389420e3252d4508e21c6634f49c5432a2e11f157dac5524ec4586f448fe57a852908b978a19f95e8dcc444d25499164ecc34fd074ac8616c7)
(k 7 11 0xd3041d4f9faacfe8588b42d62c715e4c5ee1153dd1e0ef314852e11e4d9fd5f0769898cd4509319695e285f67f1163fac45087f2a662f70af988972be430b63ab44c5ee1dd31579070ee83abe6a47c484eeaf8592110722a90a5d02af4d8bb20ef71762ee0e0daab7ba3c36a42116b12edfe0ef4124450a3f337ba5c47c8f26c5dc1d0222eb112ebb3babda6b9))))
(br 138
(br 99
(br 107
(br 72
(k 6 10 0x20c7724d032beaf4848193f4993557d045195258883538bf4993525622e775f42d5f31156282f7578f72632b539c4528975a89355893538b5126b12ac49a9e1689)
(k 7 11 0x29caf1665794f312263894e08d57d04c2ad0713f92653a42a515e38a42b50c25a896a5c8f15e36a4e16b1106478ca23c57ca4e20654992e71a0847a96423dc7dcfc21c831067f6188f53cec1bd0e4691f2d2bc578411ee713784adee7153a4e62a9))
(br 95
(k 7 10 0x8d1032851aff16223290a649d853cee828d11a5587f59a84c2af08d44c3f87f46ce519508a73fd139088724c3f8be8994f3136a9424d5e818935084c9f653cec9dabcfe28432abc1263dabe4a7d89353cec7dc4e1691)
(br 89
(k 7 11 0x8b0e250cd450a34a0a6256942a9162077439c5522a4a123222cda54ac42d67f219d93148453e5b0f2632f89a9415331484d2508b12d444e6258942a9968529dc389a4234d252a8516ff0a99887f22e4222c5390643aa542c30692a6422a4ad15b44c828cc84c256454c4c54cc4e20a341916a71fc1dd4e418fe43aa542af)
(k 7 9 0xff116911fe69ac48788b7f9dc4fca9898d32a5fe2248991946cd351a9d86a12761ec6b162a77f898a24830c28f1a634a9d8618641bdc4ed067f12b52e42a7578b14c48730ca50d3989a44598623c8b5287f54a85f6ad))))
(br 105
(br 127
(k 6 10 0xfe774b95e7dab42849b28c3b8daaf146a9a08a32bc4391ea998b147b9032850e20e8f9b52e23d0726d5e06b36a5c9b28ceeb9090a355e2d445a94a1438529525abdd1ecb)
(br 92
(k 7 10 0x6586d25e3e1b5318babc1b55e0ee21d173b8785089dd0502a30dab10b52566d9d86d3bc863ea710e0f25a8a736d069e32c53962af98c1c47d468790f2865243c1b4ef4f14f458db2f29e1de771fa094347c458cb438ee2d51e25656a046d1dd4f3b908770ad45b2e62f7)
(k 7 8 0x12f14f07121539ee1eecb196a998a94658a32c5211970f53883a1ea71961be0e32cb18b890c1c235970f53aa662af0f75685790f0723ef76286912156abc509dc4489d95f31409b440942908af4bc4bd1b0f98aa54ec3)))
(br 93
(br 92
(br 54
(k 7 11 0x47c1ca714ef72fca0a420eef725ebf98abc4795e15e8f93b97d0487cc5ee711032bc9115e899c68232c5fabe633515e29c4087741d22afa08f732c4090748abe62c51ee5f94f579f70b21e1328783883a3f6346d7e2066722dfe14e5fa0429d03212c55f19)
(k 7 11 0xa51f70b15e087a2e86af0af41cb699a6d1a2aca321eaf62d041bc8b46a17210874b8f245863235021d44d9e48ca0642b518a469032bd3629c3a8f738936af45837a9c4d8a72be16750973dd4e56d0314c9da5cada067b57a34ee91))
(br 95
(k 6 9 0x2c56618a9926d03133fc90a94264a7315fe4c4a708198a64b1579332c531529b424d032262f89b53abc53b150215e8d42c1ef3153b14ee91)
(br 101
(k 7 10 0x10743c90bdc548a52a64214a8b588a710f7ba2c7ba1e7748abc878538a0aa4913bc3d5e27a8b1225494e777bc4c2655e15f1941d4a1620ee8d2088f22ce2af5490f08babca73bbdc21d5f0721e83836a2eaf20ea77bb15233108f14f0726d522a432a4531628539acb11325aa1e32ff)
(k 7 11 0x23e4d94a10e10e989c536a90be3894f197f8792a444d53310f21324154c844394f8988d3c90729e8ca0f0f20e44d2fab91323283a1e1f31549c55eb30aa152f730c26ca74084396d52ff0459c552afa08a514a40abc7f9ee5388f11e4d86f43d4e8120e23e1e459c55ea998881bfc47bdc97a3e879eea708990e654789dc7cee4d83ba1ca08a63bbdd4e4c46194f4183abd22c5))))
(br 123
(br 107
(k 7 11 0x62a443295a95a9c14fb4a0662a0a4226a46d8b4114e62903389734f48a2c618ad45840922a70bf48b0c48d066a07748b0c57d228b12215e9145d058aa3048d066a22c4f5172185ad415a8b29e421c45195f4f2969586b1473b1469ea707f28e761174909e3fcecee2448b65b0e6220c9323c8b53c658328e3314592e7713f1dd5665c1e82a9)
(br 101
(br 84
(k 7 10 0x24441d22c30af29652b12267f98644cc3a1c844bc4b8827741d5e618af23c2872f9d9737fa26772770748d0422d17528a72b5fe0e256a645761e9595a8b12e2b52b41e96244ad41e1ea714387c5d5e1fcc521e9fc1c45ab58731)
(k 6 11 0xa1d04388791fd352368258a4218b4b0e29a93162d040c75798c5c4ed8ac3489dc98848cc52197a0638848994ad3fa6a186912844ed1348d0455c29aaf0f48cc58a8b032d0489c84a0cd516b5))
(k 7 11 0x24298aa4b905c923413b94e204a0a84418a73ba455e0a39d9165088329d0723e9d9dd234120e4ed0f0da912854f3154b144c54a40c89c2c9da06c5489035c89126a85a042458a53e16776185cd04c310b909623c83fa8485ca4316765cd0521308a321616e76c318a7b489dc4684ccec9da6248a9cfe4c440d063da458a56489a44b90c52e6d2146a730d1748cc52185a055ebf)))
(k 7 12 0xac94624d1f3fc459fe4229e7f266a098562d72424398a2328b588589b49083fd0e8287848a4c7f83cec65bfd7e0fecb2fc48b158608b62a45410b94088326d22bf141308c548a8c45922294913f91949c8442d066586118a912a64ab16babc47d6641e065782e52e44d4f0f08b58abc26d0e538a91591c6328b58bfd96216af04dd6682871193f8892e682a308b2bcff21089518968f2a34dac5aeb5)))))
(br 144
(br 105
(k 7 10 0x7b8a953b0cff10f538b50daa77b91f5789f8af99a7b0706d53bde6216a8fabc8388b2d67abb1765abddfecb12e294958ee6d5389894a36a9e1e23ea72ec5d8a758899ac4db318388f9dc29c7748c1c4b9862c4cb36cc41768f29cda29d4a2048b2be7714e5695f3b9b52f3b7b836abc99a3e97057cf59625d3623ccb2be0ebb0ee0ee978f88f65bddfeb9)
(br 123
(br 84
(k 7 10 0xc305aa3e762c4538c35b08b58cc55e23caf16aa5898589eca57f87b25c5293f135294a9dd070fe41d3153ab586cb099162a730e62075619dc6594ead4b89510620e665a8614599441996459867752861c2c265335048f995064aaac58b2e0ed7)
(k 7 12 0x31c4c6361b4a525c1854a9f9ee76bf089d355b3096acb1136583dafccb578bf6393115e52afc41d225a92936ae57607b29676bf262cb196c33fd0c0994a94f3b5f8b5658262839994ebf32d5e0af9986d53afd728985ab2cbf07757a9c8383babd9640c975fa4586116a52440f73b4c8a545845a949741e66af13d5293d2b4b94bad5af0b))
(br 99
(k 7 12 0xff0f6a90774ac95ccdaeb10a52c444d6b3d187295985897653cecaf44d7f432662cc58b5d6b191860b5afcec9294e9fa62af095cfd073a94ec344d66494a717c4894e9fcec59a7e494a798abd135f9690b53e861acacc54848d767a2d454a4d6240c931253d91649abcc2a50af54cc4494ee15230a4d4a184770afa5c95672f049d266624aafa5c1daf0b)
(k 7 9 0x12e8994e14ea946562cb0a7579862bd3b17e22caf53c4d1a14eaf07729d5ecb54845ae422d96ff30c23eadae4da61abe32bb18626ea55f8cb10b43d7f3b578bf09bb2cbf28e9bace32bb7f88faa44d96a494b554ac43f8c38f8b323e975a8598932c54b4757c2daf03))))
(br 90
(br 123
(k 6 8 0x2e49da2629448b0d52cb0b125d0765865a062265a919a9072c616d709741d7629da60fa7b07d6188d5ca5d0765841c9720689b4cd4958cb83aa5af41)
(k 7 10 0x57acc858972bd62d70a75798e0b17fb2e5ad31133fcaf5385793953b4d7223f194a42e52629d5f415989744c4baec89a9c54a323fd4e2448b57ac5970f18641cb157850496c656646596bb08ca950eb17f8465fe30e5285acd8e09182c2c4b4894b889518529fc974dac5af03))
(br 84
(br 123
(br 107
(k 7 12 0xa55b44ee0e30d4b2d0a525ce20999d5969d9c60e9114eb1052b16c229d63392562daab0c294b2cc50d618e489d5561fc2e824cab25eda713aa45972d83d04588c314e619b58a0de9314eaf14a36b2c57c6c4eccb38857d2e1729ae841cec8b13b288e214e61ceeca4d097388a2752c4958ee8389da9cc336b165b31)
(br 101
(k 7 13 0x15d0b1aea951321e3f89750852d850748b0c95896c1d5e0fe4b52e41618972770748d044ba261edfe25d861943bb1447916b152ce44788f0ee56a9dfe25a316ba8f52836b142e6a3ab7173ba5651e0e44d5b2d0da45c3898b0f3b843cf729569331b65621f2983d755e14f2d5a41dd0796a45331fc3692e2352d838a756c3d8731)
(k 6 7 0x12998b0c4894a3fcafa084789153abe624c447bfda61eca50ee1dcf683d045394241d5e3bcc586c5)))
(br 129
(k 5 7 0x18a59abc6397662b0c21e82658cb5898aff0de57a3e858951fea3628a08b39c98562d7)
(k 7 14 0xc385acc57a164b4af58b5c4b6261c55e5891b4b4af5387f8498b196b1d4a227414c483a32a5a5e899c55eb314e7f88f29ca0c1c2772f44e82b329489a0e9120e4bd0559a2620e8753cc55ec514a4e5197f9291e50544c89a0b31116b157b2d770f18e29d5e47c7b41c588a762cc4658a7618c529ccb57ca42bd9662ce61e4c42c55e7fb2c15983b0d4e4c45653183a1c8b94eb15791f7fb165ad3)))
(br 150
(br 72
(br 105
(k 6 9 0x61bdc5dbfc3ba2e0ee58d053183abc5060e0ef0f3dc4ace61dd770798a9c4f442d3d53c1c5d8af58c5cf79889ea0e4daedfecb)
(br 99
(k 6 8 0x2953114e8d14e899370a7a5976f798c2c7b8388ab29d12f79a8a717eab2c45595e7112f17cbf5589353a2616d7)
(k 7 12 0x82b5c1dc8b6ba0ec503ba06c56b889c2c398733ba06c55f845907659c43b88b9dc53ca63ba2c1dc8f4594a22cdb4b98a0ec557bdc3b94340c89c2c9b4a9030ee29e0ef70a787883a9dee956585794f3b14e45c4c4493b44d4b3915e7fa274117e518bf1dd5e32c7753cc50314e578bf276775283bcfd07a08838eea70eeaf98bdd8abb)))
(k 6 9 0xff35c629622c59642cc52c5ae35c6bc1ca57babc315ee162cb2ccc5579fe3dcb152aec14b0b6ba820a56bc2d62c7))
(br 105
(k 6 10 0x29c17c7747d5e176770eea7879fe256972244ac554492b47d2e777bae45287b21e77578bb30ca77bb14162af879ee3ddfecb)
(br 123
(k 7 12 0x32c8fa36bf17631c2e606bb1fd7e262af1fd974314a1b49561a2665929146896bcd4539173ba9e29d86276a522661cfc588be3a9420dab95792b31e77315f9962aca70ca25c6d5cabdaf0b14e25447d86775f8770be1b57f036b88b1178988bb2d1e6d282999867b0a73b90336a955e40c30e3e771965fa94a70f6528a7a2f3136abd76c5)
(k 7 10 0x538af3bae43b85c9dd5ebf1132be6acb14a5383ba942997e4a51f56cee6d57b142e4ff5f88590b3b8dabf32c30ceec52528583ec2d620aa45a94999b58ad757c0c46d0b508539035da3457a7681c2d7e2bc85c0daec7)))))))))
(br 92
(br 144
(br 105
(br 127
(br 103
(k 7 13 0x5294249a056b3b13b4b85497b5b4ecbb4793b2ed7e30d3614c41c649b458a9152c31429d8951e4469b5368b3bcdc464bf20c6b4b86f30cee25cc34dc7c5499a1e499986a94d8af16a935d93d4dc5e926abccd1707)
(br 123
(k 6 9 0xee6d2944595a3b8bd077b5a2cc34da5c528bb26d2f1f14a16a9b3687716a9b47b2c9ba6622a791d46d12e369f498a2a610818aad676bf)
(k 7 10 0x294278ee54c1c1aeb69703d9dece16b3f4ce0f151964d89b22a52a4c99a457e2fc9b32c8a99b07578bf41c9ba0e8fc952e32d0725d16b112530d2e12f03478568d64da5e3e2bc4a94a5aa322d46d4da1d961264d94b370a53191581a1c81a5d7e25c99a3c18d3f3096a45a4c4fd0ecb0634fe664cd3f92abe0ebb)))
(br 103
(br 157
(k 7 13 0x13f3dd370834b91e8c93f958a14cd7e611ee9b88c9a46d204a523c9191a27ea1499de564a4f706d4b86d21c779f9ef2b034c8cef374da2c5486d26ea94087ba6e6d2851952b0c5287bab5264fd373dd1e294498875288719d42815fad4409164acbf13c8aa2d6a2d48f134af11a771628b36893142469749b91987a1d52a7)
(br 152
(k 6 10 0xa10af4a9192326938845c8c10ea730cba4ad654220e4da2ca4b0c358ba43d5aa740aa422d024a84bd074deb32526e83a2d42cd)
(br 142
(k 6 11 0x4fcadcbc5da3737093548c33b97b45c1c1362fd074ad04de142174754ad26a95396a1dc9b1432b41d17570755499a1ee9ba4e6661af495852926b530e0f03)
(k 7 11 0x8f1dc4b96a50afc479170711f040cce0b073790745a6c97a0e9b9373084a92e07738d05371f41cde1432b2569ba6c50c1d162b450afd6a1174313f47cee2548b8392b21d4e03d40af42ea844092b1f4daa423c8722d42b509b23c3ba5e3e819b58759))))
(br 123
(br 82
(k 5 7 0x29e766d2842be8fced2e4ed7e79054976cb40e3a23ca72fe76b5)
(br 75
(k 7 12 0x65a773f19612236b2e3a6f0bf5392a27e531dc6597625afcc22446d0bd40e568388f659863a284cb98a04af8a1ac7072b65e4fc53cbc3eafe3a1962bb2b53cbc3e94f1f14e5055f30afe76930f22a877618790e2931bd5a08f26d075491f3bc948fa9c48b0cba45424d165e902613e858956379dc61c7c2ae82cb28247cbf61c0cdb59)
(k 7 10 0x29c539ccbb102285163c93b0a79da056a0814790f57d4f3b21c54a09428195d3c93f5484794e8120617d1654a4d6a102a906f29d5293988459e450a060ef055da44618932854ea9acc1c9d8cb4c4de40d3b4c50211547c7c43d3f4391f619dc47936cb17e47c0eb26d)))
(br 131
(k 7 10 0x2fcaf21699a3e495335f92519b3357ac42bc9725e4795ea98592f8a88b2d63a9312665840916cb97861d663e16a9315997c0c30eb31f4785292661196819267d09340ad57e14d48e63332b32557aec1de3e2a542085c152254a4c48952a11222168d17552234daaf988a12a445ad46d21e2ed7e2572942cbb57d5e3aa7)
(br 95
(k 7 10 0xa5928af26c52a1c9799ac48a8de25d034892523f33267313088f9dd3725e976696a9324a2bcb52950e0813694a870da4cd029797830a5e3e24c49ab49b0c2971624d9b4a514ab59baec85836abe2a2466e4f515878a50c23686dacc563e48c6d0da8ac3c8ac7ceea7)
(k 6 9 0x25c1852f3b1251bcee1bd254bd648c919ad9261dca92828c9b6b206d8cdf4a0a32932828cd662a1199d9b4b552a9c0bbac9de3e1dc37aed964ed1f454bb15ea913d456768b22a11b3b369dd4f0f))))))
(br 123
(br 84
(br 135
(k 6 7 0x2945286f22d2ecb06f22d96cf19624d2e126cb67ab457986558af5d93115149d8c22d2ec32bd9707)
(k 7 10 0x12ecb33c9b25632daf070c332cda12b1273f8eb2c8fa56d74b89fa3f5906f6186f24daf5f83aacaf8cb5a865936b5528d70d74992b30b2d2e0ab17a8b32cde2f445a853ec38386b32c379869b1864da762a29b7fa2c35976459263fc9723c8b65ad59f371961166594e6f61846a9c948a195e9dcacc2cb4b90b04b9dd172b097568af95b2c2ec8b9b85791e8b32cdf071424b85095e7537a6d9f05))
(br 133
(k 6 10 0x4cc53a149594e6d12b40ad42155e5d8852d4979564fd7ebb838d70bf999862f48b15e5d9dd4e8520e204775f9ae1bcbf61a44b54b899abcacad59f05)
(br 77
(k 6 11 0xab0792146da084b8db415791d0bb98cdc15e814290725d222bcdb41a889540c3692eafafafc42a0e30cb157d2e22c8567c142be8e529fe2ec528de4bb2caf45903206bf126bb2bd3eb5)
(k 7 11 0x3b916cb09733d97050af9d91625c8b6192b2b596b52761173b3c84bab5075aaec2568da4ccb2ad7e0993b916cb25665c159e256cf19e4ba2acb126579154f88ad7e06bf17e456bf131964acc32fccba8bfd6a17eff17e9b89b94d5b87cec51e1e8290511e53881568ef0f081318da6786d52afe760cf2967a56c3c6794a1bcdabf89d0d768d))))
(br 102
(br 133
(k 6 8 0x15ed70b341d5e25caf6b841d5ea126c8f9ae9767c1483a7e28c8da5c308dabb2be4a41caf28f0555666146578bb4ba056abf)
(k 7 11 0x12eb583aecaf08b828af5a891cac4dcee83a2d4215745cac459dd2ecf05aaee0e081a8aed7e2045d92ebf13f46cde1bd5e0ab5126e83c8d16a110225e360ea409bd5e1c42f66651d0757a0494acaa145c159e9b1ae2369320e8b15e9b08fa6cde45a5c3791b25caf9587b838552bd362869ba6c8d95e8192b2b2470745a8423d262068b25e5683ad59ea9))
(br 93
(br 135
(k 7 12 0x13b4fc8b2bc4595eab27e45ad422d253ba0e7915e1e48b15d29e7a2ae2aaf8988b2be765ad2353456d03599965397eff04cd6c2b88b2cd2e531dee73ba8a348d916539132ba8b494a7578a711a32cde53abd5a24a53abe0ea923e30e622deabab6acd045363ead83ba5c98ab6a7a88a714e65a2c659e62b6b9d89f26eb314e6d0bf32cb3a09e49b8b5cdd968b2bdff19)
(k 7 13 0x47ea2ff12f0720f4b2ac4d857cbe16bf1ff23065a5cbf266af9785f9334bcee3e0bf2be8e97cc60e15f4741ca72fc83a3e9714e83d2c5a89f13e8d2fc21566971524f99c379e4839968b1363eabe83577fc641968fa5d9e15691c760e4dc83c757e0790da8d5fd444ec33d5d7e2831f4b8c39bc65ff03))
(br 129
(k 7 12 0xd710b4ba0e1158ca169741d6a2671912522d2ea96ba4c48c4da5d075f905465aeb120a85845877546561335f65bfd1a1ae551847f9b5338c850865ccd2e610d78c90548c6b835d45fe9795a0e8b1fe82a1e21c7741d424ac95b2cd74bb0d520afa1a160af41bfe32276acc661e1feacc650b5fa1c45a3e216af23c6b9591d6591b5fa5c54c1c25c8bafa162773d8cb5d6acf)
(k 6 11 0x41ca946427e32bf13b27e32a70f62b6766591615e65c4c29453d0c53d7ca627d5a5fced1a24ccb41d523fc2cc9f2aeafa2e7a296a229515accee32cf))))))
(br 102
(br 152
(br 123
(k 7 12 0x1264588b4db3c2164da44516594232c36a6e82ab1761dd9615649b2d530f136116a942cab8a3a2c459026f99a6d9e6b90f09b47ccd97051324b9061dd56102914cd2628437926952ae14522a0a0a814dafc4ce765093310f1765826d024bd0ecb37941162559dc2c4aba0b2c40a86b219f5717e9127665c3c459561846f4accd26d3)
(k 7 10 0x7554b5c2f4a1142af858af2ec9ba0afc2ed7e1474b94745ccd9e2aca3aae1b4719fa5c54a8daefb0da4bd9e176af8b84cd9ea183b4c5d869aed7e455ae2a49b25cbf09b2fc309deaed367826e6e2cc4ba6cbf26e699deaecf50c6c25caf5d89720eaf126bd142770af50acd9e25c57926838a15989fa4c50acdf6cf5485fa4cb1040a3c9557aec5794215afb2fc7749b3da70f))
(br 105
(k 6 10 0xaf2fccf083a3d5622499b3d26f70612adee67889454548eecf498bf33e47410b55d97e2ecbf8781be0e4baac937ba442fd260f70f26a498f7332668b2d59ea10933b849bdc91b3d16b1)
(k 7 10 0xd710ba8942bf19e33d534115e5f89767857aa5af2320e216b56b82da8441d42b5679552844167f0b24683a6d7f03048c1e0a25d962844fa457e0852da859e2d48392ecb14226e935ab3d5225c50b3cbf16217f05488cf508912856b5917e2452e8aa4e16f70a1505ee2cc3da859f0f)))
(br 138
(br 140
(br 105
(k 7 11 0x2be9e872665a93330d2ebf0b51b45196a36afe7616a51a04409626d57a9c4ccc34b840ad41b4b540afcb11621366f4ed02a353c7c2fd0e47c16256d0f53408bf2c4bb3b8872c5173b53c3c51a1e43ca3a093116b2f1f70f4391f3eca34bbfc948ff53e6a1b50f9894f504a0ad65e21cb1165a78af2c4bfa9cc66707)
(br 93
(br 88
(k 5 6 0x972fc2657e4b9b4999fe11f0fa7838c3d163fdf679)
(br 152
(k 5 10 0xabbfd0f085196579b60e55c3eeae6595e6d7f842a2caf87a1c598977fa8c32c57a04dabf)
(k 7 11 0xff0994b8798785390f595acec5663e3fe4616ca3132618bf53c3c12e53c7eb2b59da0425cbf2b253acf1f43c498bf21e5a9e503079d8af1028d86d10f655f95f1f16a3ecb2afeaecf0813c8795ac1c21d16102bf2d69f3c87157c3e9e234459b44f9167914b3c91fa89234bec643d5e8121e22c6d43c8fad50e25c37917572d50f3c9c5ff41)))
(k 6 9 0x147416b99e8b19e87946c3146878bf28e8217f0753cd799abc10f596785fc1cff087acb3c46cafacb5e8215e4f96645d641e465a2c3cabeb3410bf13e59d667629f4710e5197f3b94d461eb5)))
(br 152
(br 105
(k 7 11 0x15f2f085978855fc1c56bdc838bb7f84bbfd6229d7e3fc26cbf7fcec1bcffa0b2dee15e7fa1cbf043bfd96f7b49b41570720eff43841d0acf3fd622824ecc2811b57f330af15e5f9fea18b89dd047fa85eea3107458ee5f85f962bb578af28cbf5e8f72fd9617621d16a714e3b8afa9ccb45bde770f)
(k 7 11 0xd751b146b996a9077488da51afc0eecb31422d968d5793b33c25cab2891a568c322e0ecb54c3c579ee2c60e1693b8af36c2c368ab4bd228d1ee1b4578aa919ad057e11aff2aecf41cabafc7f8ab83a4c8397ecb7d8579ee972acc5156a9053bdcbf4291315d3bbdc22ebb2f10e539ef5b9d897a2c1c516294eef72fd9616c710ee9a9fe37a1cbf57a361ebb))
(br 105
(k 6 9 0x21ea106d5897e5065e878b55050f7bcec2bd6a878b57b8f724caf3085fc8c3dd0730a4e82505623dc979eecf10f5399e8b0a7879dd434f)
(k 7 11 0xa8a3465aa487841ccb54c3ca0ad59e16249abd7e2bca32fca0ad5af030b5a58a79e61e3ed072fc899134688d62853cec3b92657d3ea30f4882aca3afcee43c83aacbf5790f2fd274f147678772be1f13a089b0fb4d8fb859e562bb0379269115e6d8589d9af515a867c4c5d99614257d0d1a4d8d732cab54d1c40cb5a18b554a4e8205dcee0e8995165aa61ef7))))
(br 90
(br 140
(br 129
(k 6 10 0x2ec9db3c25d075d93967cf420e7faed2e6b91b34d7e34d9e89166449760d343afd9f4104ba0ebf498872fc7f8975f9479ece59ea1)
(k 7 13 0x9ba3ebf126538a114ea943b3c4f99e47d662cc891a657a9c25d2625d96bb17e2fdfecf408b329c59916a397e9eb3d422ccbf17e59a4c276814394620e815fa9c185662cd2e5397e22c308712face7627c9dd342facc5fc1e3e17c549074f96661498bf65aec4593e598d64ecff0bb8fa6e47c4f91654a9c5daccfb9dd650e4ec9f5fb3ea30f))
(br 123
(k 7 11 0x6592633d42a912629542d30bf4894b57867d046b9228b65825eb249a460627c8390732d9ea90cf4994b0350da49d9076193f294a7c1da66595e28438abd9e32caf6b8a524d3e14ad313683a3ec333c8392620f4f8f996ab19e8f837a5c8f65b5d5351)
(k 6 9 0xa10c3438bf46d4465830a4ccba094219e8728ea2a910753883a1d9e33d16d31526995e1a6878388d26d0b34d7e34c859a61a68795a0e5fa859e42daf03)))
(br 84
(br 123
(br 152
(br 105
(k 6 9 0x55d3b08f30b2c1be56a310e24d1e32cde26d9e18a9b7fccc539429d9970f0cb2887732cc2628ff24c8544ce41fe7711ecb2883b996ff46883a561865d4db3d4351)
(k 7 10 0xcb10732c1a5169b99b3c6b88f4fc910df33658cb13f3328c65a4586196309b436d6493a0aac4cd9e30c9321513051562bd0746883a858628414d425dc1d9e25c48a826f0a528a2c468af4b8af575168bdcc4bab462a521bc1dd1a50c9457a2cc3a8c1d970f))
(k 7 11 0x11a970ea34d1641d1f32e1e34c6d1ae1bd96970decf0cb4b99e34d0f83d76d65768f4120e41ccb26c65c3d9ea106f83996678a1256d70d730e7e83d3c35d1232cd74b893126d70df4f83d055625c6d18653c7c156618392652a3c4ad0730e7e8f8a528307a79bc4793630c47984dacf6989dcdc29e61112c355c7c9d8535d86130caf55c1c4ecad4b877678c34ecab83b2e1f51))
(br 129
(k 6 8 0xd712e59865ccc8b21ec367a8435cc38f8af3fd762cd2f414879a68767d041b424d5e4fccdae33c5d99e611075d90f67a2c8790f67b0d0e30cff0978cb5d4751)
(br 105
(k 6 10 0x12f47caf2a22a3571f653cbe62cf1076289317649abc9192f4160ea72621170750b3e5223e9da62a709d942877d8ee2251953b3e7229c8387d9b632bb1298393b1b632cf0891131953a8ea30f)
(k 7 10 0x82a0f3f11a82abc9d95a4ee0e48c6f23e89ab50757d04559334a51a41c8d57cc48291a2bc57d3c46cafad96659d9f19a083bd1c8b46caf98ce43c8af23f075587d9b6321078c8ff658b341d5e79a58772768f29d4751))))
(br 105
(br 72
(k 6 9 0x2fc538852557e891867b837bdcee9713322e9fc2cbb5f83babc5dafc458eea78783bceccb1bc50d64a797e8795697a4c4d97e4ecee65bfdef31)
(k 7 10 0xcf45a2e53bdc206a155d9e19e8b7b96c4c57e678cf162508ff45862a6c2dafd03317bccc8b88bc2d7e2054e2c458942a0cfca51fe29f2b82cc5eea31762bcbf588a72c5123dca7a76a714e8b52861afca714e8b1dd9e33ca117eb12f45388f29e322ecf733c5d99e52a9d7e8119e53a2c629767b99e55d3b539de630f))
(br 123
(k 7 9 0x4b99f3317e6d26232d9e62c3c3b94e42e0a5f8813161ebb17e4145090598afe1662a8c5597e41482a6d1218637a6c9b87782c2d2e142204aa4d855aed1abf11306d5f8eebb46c3c1875f4d83bafcbb0d72fabe1662c166291)
(k 7 12 0x50481141147514b97f3b03d92ebf40bfc276a72cd462057f310972fcc212e5f99e4ecffad986a215ebf146621173b2bc4bbfd62470972bca8a9d0215e5394cbf151579dd228d26259846acd4e0ee6d22522c523226e8fa5dfe678b15f826e7ebf488205415d91958a5c6b8bb3161eb333c5f887aec934b8bf6ba455f03))))))))
(br 88
(br 144
(br 107
(br 90
(k 7 11 0x123a49f44f8a541d8e7119a13d919fe52c0ebe9b0a4932bd08f2fcf64bb1e8e29c974090311e5f996c752c2c558a765814a8f659c6562accb8386694a9f20e4bb1c31e5a5e8a381a3c34922a711523acf2951ecb3287f28e7f94a594daa426e8e4eca326cfa45441996cfac91b2bc41a929bced4a2467f9f491a2a4bd64a4a6e5389d9c48765a958f19)
(br 102
(k 6 12 0x42c9b21646d369912d85871548859c532970af4c93318e992be1624c9684fa0c8724caf23e661c6826126552ab)
(br 99
(k 7 10 0x9115a3e9e43295a9709956848d24fabf11b4c94e0969929e5a19448d3e57d7d56a915e28e49a64a74b8a72629920e4ba4e0a15924ca53cc942ce8e41d3149a657f0b046d0655a14214be793e8919f42bccb3092351d0b31196a599846cab25eb212e8f9894a852768d8694baa54f19)
(k 6 10 0x41519136bf0b34c94a20c9b33d2ea91074c5966794606d4dabd56136cf4b89da8e999053e8934cc2c9b5f838823cc23bc949965aad52f7))))
(br 95
(br 105
(br 127
(k 6 7 0x10709327cf3150f230ccc48833e926d3485287727cfb153cc944ec878a99e454cf9c8cb0fa52cde32b5)
(k 7 11 0xda7d27e910fa48a4c2d67e24c9729e2b5921f230da3086918e7992896a441665a8c9b54e292791a41a6c2a4a327d0876393ea126e20dee196936387320c81539656aa514a0a72cd2499c64da0d3252d652a9d233127e368f20ee499976b295290f7a4893949b54e5242f536499a47ba1667a72949230f729cfc81c1ccfa49943c8cf34a843dd021ed262529ea4e0e4f64640d4a679656b1d))
(br 90
(k 7 9 0x369f491d0c3e9422934363a948193d63865bdc83b1ea31d0817b98f1309fb1cf6528cb15f0727e9da92f78e84894af714752b1e270b0fa456b29190f40c3eb1c639654a31c3494acb7fc64899ee3dca51971d3fe069b)
(br 99
(k 6 8 0x7927e7bc4c1ed2691abc2bcc21ee89c94f2a50fa5289998853c1e3b510934893f8984c4f74720e29cf693578611133cc9442a5aa752c2c9882373b42a9d4a29dff19)
(k 7 13 0x26dff1524aa51369741c9da622947b0a198b2e8650c99d4c9d9336f09125d06244f6262614994b5f2663e9334785836a5536f711d0fa92c4cf2264a3c94955791d4c6a21e41ef414dca9c94f27d0b33e9518e8456a667d64a8c7531368a8a7d22994d87b8a544cf32513144e8e25af749a66162953120e8a9664c47d4cbfe32bb))))
(br 101
(br 105
(br 127
(k 6 10 0x9b7b9b424cee6393e7920e3de7e21d07a99154dc3c922669533f3b89f994772b50730c9483891a0e799e852b1e2a2b49f9ddee8b13f41c694650e14a83a055e22c934f58eb5)
(k 7 10 0x1952221e815aa9c27b5f4cc7e22d5ac712f7b89f122a712254b1d4b3114e2a60e2d43696a9b0a9838b552a9c3696a2d67e877b8590b3411074894ab512a3294aa963c74cd0ee2a49153a3e4552309121e762851998a958e5645ac7453cc60eaf))
(br 90
(k 7 12 0xf707f42d154668e91b1c19e22d4f1987867aa5ee1526521e23c8732c658ea5052937571374741d5e41c95a7b4327e83c2c498b19951ea963b3429e7a4fc54c8c54a958e4ad3f295ee4fc9b42c53936a983845952a567c7429e1e1361367f54cfd15295ee4f50b63847bdd9f13107285323dd034d9033dccf31ca714e63c1c3dd1e2454e652067ba6d5231c47942cf19e6921e8194763a9632ff)
(br 102
(k 6 8 0x3fea2c720eaf15e2bc9954c3c0fe9f83947217075789e869a89fd0b63a84838a89327f42c48932a96391f31d071424d95231d074cd1c26d3254c8d5eab)
(k 7 11 0x132454cf45bfc23d324594e33cff82811f314ca6d56f708c99e52d1dfe4c48e8a9989ff050ee0f277a1883a2c83195530f24aa0854cc68eab7babc2447d2961e2a62614aa9465febb2461f66241e3a1e4a17f91327aa10f2564aca63235794a71a18ab4161610a3ca943cbfe322ac2a28ca0d3253bfc495062449526556af29552c7))))
(k 7 9 0x4cc74ff14a7fb1c679368e8bb13363a2dfed30996789183faacd35125b0b639a6cd08e8ff3e94b0f13626d197fa5d7642ca921e3ea171312510aa750a943c83c9f4a78c89929d52ff638348ab25c6554c941c50b6384dcd2a167a2d9ab3))))
(br 140
(br 138
(br 107
(k 7 13 0x20c1f47157ccc4d8e227759152a514b1b09f3e89ddc54a13e4d9d467ceeb2790e285abd0626d96b508330823e768da0e9e20c2bd06659866617a428fa23cd21c55f3b46cab23697538a91b4529514295119641ced532d14b1b7d8891f4631512beb22bcfa8f25a53e3623d5e4bc8765a956ac7)
(br 127
(k 6 10 0x8791657b2c25d666586d5f8cb48df6bb17e32d1643d3b7db4c7d8d32fc5491669bed4ac718e538d31368329d7e08ba394e4398f590f2692a69caa29ea9596b5)
(br 87
(k 6 9 0x8318e8b14218f594c4a569a9c4c96a2d6b22d54a10e63a0cfa1367d0b2a55386d0a76398662bf0b5ac863ad68e21c8b4cd4a4ce62cb)
(k 7 11 0x2fc83b4c1b57e65853c3c30953076988397f330459a6a130952fb15142845d5cc2a71a67db2d8e1035f996b50b565865ad57ebb1332daacad57e8792e0da5ac7d0f53b4c309a65f830afccb9985f9a68517e4b9a661538b89b4a922c9cb4df629c1654ebf15987a5ecb5ab1e76a5))))
(br 150
(k 7 11 0x33c678a72d4690b55fc0e0e22ed314e184a75f99654c3e62af07da2ea12fd8e21ecb2fda634d5232c8b17f0317e32d52d30d3538a97db1c698a76390f1a6cf41d7e18f0f65ad676a50fb16acb528a917e51df6bb98854bec14a8b65ad59e33c67ad6060bb5f8a5659531709a5d8c78394a54bec5f93d4be0e67ad5a6ff0b55282a4a331eb2991596795952ad606d7)
(br 156
(k 7 11 0xcf53abc5aa944ed4ac729ab68fb15eb529d4ad7176698bb31cd3498658a732d8e14ebf32da68513b53853ced7e65ad54a14a98afc8e8851b6622d54acb578cf34c4c4cf69afc2b6855dacc678bb2bcd32a66252b2dff0f14a34caf2d42d57e599970f8e8cf152b30cf5ab2dfe14aaf132a90afa388332d1b2bd4a4ec57a0ccb67ad5af03)
(k 7 9 0x29cc70af9194ad71fe18e45bfd6641cff65883a0c839664ba65af031fe5794a3fca5598af53869cc429eb298abca565c3c13e4b94f2315ea56b8a13fc4995e26f3b529febf1fe4ccff0c6639173b52b2e1eb5))))
(br 102
(br 107
(k 6 12 0x123132194f29325c44ad47b9564b96a0829ddee81a6679156992d6a29b05799432bdd5612e6541c819968f1ee81a6c81a256aa9096a4d568289712d4da956b0b)
(k 7 12 0x156879dc5d936cf14296aa22852d85b1c284a79dd16d319e0fea163848cfe54b3c494fe54b1e0687acc638b57b8568eef724707a88ab2bc20e7f2bd3750956c78589f246af041cf2ab3bbdd3614a83246ab18e2951eb521e14a8f7b8a557995521fc879dcaf077878a58ba7da6cb))
(br 105
(k 7 11 0x45432d22284a917e9f99eb5ac853aa46594e5fa0eb549c742d57e53887c5432e1e33e5aa70932858e65ad6b224a5aafccb29d3191abc2bd962a432cfb50a1672116638c2a10c7658999857e3dcadc3d4e7dcee2a1968b0c733e5e879eea712e5389729d7e10a36a1ca74dd9e1b58efb96863b2c28503328b236afc6394e31d9608acbd0332a7c21c7f50912c75fced6aa5)
(br 123
(k 7 12 0x52b1c43c544fe4dd1ca557855943152958e0cf5794b0f2264d94757aad522a49b20e89a4c8588f54936a55ab2c5a95e4ec7b528a50a53babea22d42d52dac87749a44969554b4b52588aa626153d26af25a40d6aa58587912a912d4cf4dafc0a54bb3c3bafc5fb1ea2555054b42bd5622a935fb1e160612658eab54885b1c65aa4659362a49b32ea25749785a956ad7)
(br 129
(k 7 10 0x41c8796acf16ac70794b58e42c9b5aafc8393f18f2341c9716aa55fabc598c7658a527e911e4af31d7e4155227f0b14acb5ac7442c9b5f885a5c8598a7918a85afd8e33d5232c17e4b9695e9b12d52c2d6ad7)
(k 7 11 0x2cc67b2cfb0793b94a57aa22bc3fa961644c7da4ccb2bd36bf030a84b525a3f98abf25a19f0b3167efb9d84990b488b552cb62628452896b53142ca1662afd5e544af0ab5390b216910da2e8eaa97dcb4448cb548a585ad5aec719632c4957ea55d8cb5781e6b231d2631d4ab309f31cb55286533ca557b2d5223a9324649a444551620cbf53abc3ca958b0f)))))))
(br 84
(br 144
(br 107
(br 90
(k 7 10 0x19c7929681a2c91a9665cfc63a3e31d03378b311e4b966610a559d2cff0b13ea70752055a598959168f24aad1167111e4b916cb81b3c17a8b2acca8395a23c408fe9719e8b65907071ac9fe97196a5196cf238a32ac8309f9fc834b8812aca51572b47b2cc2f7)
(br 85
(k 6 8 0x4cc47a5e8fa7e2572d12f4157a4c9295f378955781667596cbcaf85b1c25e82159a0c1c96a958e1594bc944752e22e0f415e84acb412a774b95983d0586f7)
(k 7 12 0x8aaf453b1c30d1f8584ad86952b59e32d29071498eb0b33d9a256a70fe47a0e0ee7597c2d8e0adac92c6f24ca51362b32556830d659653af425291a394a27eafa6dfe0bb59294ff38b0dee33432e67151962659acf196a7918ac99ecb30c65a2a1267153b1e3297)))
(br 101
(br 123
(br 127
(k 6 10 0x9ba82619ec5798630e6ecf2564ac30aa32530e6230d2b67c142462a31d4a67853b1c3d94a67abcee27e7b15e49b3c499171556c3c5288f6789b08b56c3e2a29429cd32b26ea2b50c226d6a4ed8ed3)
(br 97
(k 7 10 0x1c4950f6378e24ac1c771062ad053b93325a50a63478383dc3c3dc155aaf1314a91a2a7075095325e774ba9c4b96a1374fcdaab27e973b8a8aac98c14b54d883234b5569fc2b51a508286b298c1d1622c37a85360811ed4238a6d2ecf)
(br 137
(k 5 9 0x2bd1515ecf0de15aa39ec51cde4cb3d5e13245a554b0f11e8a87b4553652ad42bebeab)
(k 7 12 0x1574126e25e76b511e4bca09ccded32821ec975a8e6194779dc3c9688db184cc3cd32d63a11ed325c8b21e9911e6788f33ccab59da940931fd6b3f4bc0feb59f92c4c916539dc1be0acf8e93f1a6bb12e50b3e629b0615352e8a8971170f6784c86530c3d4a4ec4ad072b4c34727650d1611a50d1d439288d1bd4f0f0bb56c16624ac4acde18503050ca538a59dc3e3aaf))))
(br 103
(k 6 10 0x48c538a722cd22d54a22d8624a7741d5f0f09757828e95c1d16a112b4aa5c83c758655c9584c9167787d1dff03)
(br 83
(k 6 8 0x91a44116bb489861228d57c3c4b90f8984ed23a8c55fe2841a531598f68d57b1c8393623e83a055ed3)
(k 7 12 0x3342655f0701de5a97668992b26f57b1c28f037f95e16aff0a157c3d07668ff27ecd0ab2e99aaf63c544752e0b59da5a4a6c69710f8abfd9a41c8abfda62850b44c8c91a8e93310f3ca6432ad67643e26a50972d45aced139f90bb1b345aa32295a6ff63a4c52a0e26c2d4d34da3dfe16a9111a5aa958e1bc988827b2946994187d5c8287b4c498925529de1f4704acc51a1ec811fe8d69c1d5ebb))))
(br 89
(br 99
(k 7 12 0xa115ab543c4c8ad5ac7443d9e5d84ed5b4ad6acf2b69da56a734bfc558ab928931fe9d9c56aa519e2850b142cf92849c5449c2c5083d9952647b3d6acd09302dced1b87b3d3242c4688750b3e4a20c8d0694c51aa153abc27e7741e1625415e7f9dc3b9bd0a4a86f51cff46a854e0ee4aa340b6772626f4689b9dd0a43d3743a859ec3)
(k 7 11 0x10f3fc41e16af29c53823e819c56a4661e8729dfe48d05282928ad2346f43a0e12a8d53c3d5ebb2463fc37c74a51253ba0eaf0938e8877f8715293b22d86b58785aa9483c7491a768fa56ff050d6c95a392b83b0e061173711b9bab420e8b3a9c42bd3621f472bea8cdc57c1e4a1dd234ad072364ae7f3745857a1c9ba2d86a128e15b0f4388dab66e83ad59acf))
(k 7 10 0x48d8e264a734d76af14e2161ed4eaf6384d94ed32d57626c4c8d353abd9f1d16a454cf2ed8e136cf11e57aeda6ff1a62d49b136af34d9ecd08334d5e22c9b116216af41984379314f9adee2bd763dcaf2ec2ed2ad321e7b8814f9ac2628169a6d9e08d37906c71310c35937bdd0f13196a3e42cbb57b4d4ec3))))
(br 138
(br 107
(k 5 7 0x32c7154465d0461a1c25d865a906a311b98a8218a49a0c378a55a9f6714388329d46c7)
(k 7 12 0xbb33c6999e4c58e31d664c596a510f31ca7a8863cbc25c83598d353a1e8221ea718a31d6634d4e8798abc5391f2070714f0fac94631c838b363a0ca08c75090f31e62a732e5ec318a41d7641d9640c62b4c1bd8a599f616ab33894ebb13b7db1d0e18efb18e8308121f315d82ccfb34ced8ea7518c72ec61906c5176b318e4c576a70c350a6218ed31a731a0b2e5eff))
(br 129
(k 7 10 0xc733cc5033eb2b3878bb3160eaf0cba888719751678a52cccb8795183c742ce1e638958390710f50a0a4aacccb67b0c5049bd44cb5d861a844ad05a89c496a545460acb67882d449bb0d8aff0c72ce166290b30ccf438c533d46d7)
(br 135
(k 7 12 0x28462b1c2cc37a9ea2bb18ad31515d99e262c7262d362838b1ca893ebb33cc565a94969310e2b332ea226e1e4c7a5d458a05a94287a8a5ab32a29692afb32d9eff1761dc8394a8f20c9508b67a9d8a314cf12aa72a2539314aaed660795dd2c41d764c4409754e67cbd96af0d3438974a90725a14287255f6cf56883a548362850a5e4ab3d666591f098bed475119e8385dc1cb3accb54ec3)
(k 6 9 0x2ccc516653cec53abc4bc50aa2cf59b0c858ab20d8ad723e15ea726ec33ed9e14acf22e5660e45d5e5659f3123e6393767840a855983b0c22f31628fb67bfe5ad3)))))
(br 90
(br 127
(k 6 10 0x5f9970305d6767d996bf87a9c4e5a631c5197e28e877d8bf22d97390635fa5e1e21d5b2fccb81b3c31ca75984b58e69a1ca37d87da9d7e1a4b310e8b31d9715)
(br 97
(k 6 10 0x1072cc5fa5c81859a1e1e20e9bc0c9bb4d7e2cc7da1d8e891f69b9964dda6184fb63865c3d2e25ca322cc734c8398f4f1966998f598a86b0f64590f43accbf0af4392e45b2e06cf)
(k 7 13 0x45a9cd32168aa7a4548aa429ea9d9643df6c708b34d818aaa208b34f03155467a3c8974e431cd3b8a5e31cd3acc550343a42cf0a73193e599378190b1971529d8e266a7266c769afc5fa0e638bf41c83b1e1622ad331d4e18e83053c3e728a90781acccb67abc2fccb499512bca321ca8a0ebf5385fa5c3ed0e52ce59e47d0708b34d0e57b3e071d)))
(br 99
(br 138
(k 7 11 0xcb3ed4f21c53996bf166438a75fa14599f62fd4e1167dacccb0c535a9c53996bf30cec628a55392951d4117e29596a0cec20d0e33ca75997f4f30abc43df621e83598836793b215210d3429aca353b0c458c33589915f5b05f52a2d665f8bf034a8e76a59ac8b5388565887146a72fc5fa9428cbf14f35878a32fc872967691985f6ff)
(k 6 11 0x17e891867f89dc6c6b2fd4aa73141666b262bf529fe61859abc87966c30d65fa954e3fd8a1167da9467bfcf32d0cf29e7633c52a9d5e7f9593fd8721))
(k 7 12 0x454cb30c4544ac1d86c519632e4251883a9eb332cf2cf14e658c342c2630f6189f52a9d7e4c58a29c579fec51fe45d0b29e6229d4abf10b5f88b9ff3117e4ac1d8a41d3113ea553b0e5a33cff90829d8a0974fcccfb29d7ea50fa2054eaf14f5f9162f487afdf6ff21e2fd2e1165f10e83838a327c27e1e8553b0e2ad3)))))))))
(br 104
(br 123
(br 107
(br 96
(k 6 10 0x5ea64c541c2f5320e2224714daf6b2235731f1464c8b914228e061b52683db51a50d2742e7b2914653a9a26ca713e7912b53a657b211125c84d98b1f42e7a246a32e51b31)
(br 90
(k 7 11 0x34c941a4c94bc7c29e3e40e4a2969f23e96a5ce34312353a344794f0b0fe46a428584bcb4a140e4a8324e858a74fc97142cf9289783a2c3263e1121a48991d248fd451a4952b93a8c2169210a1d4b181d2440e4729368691fe91a143fe4aac8349fc6f48e9294c0cf62ca3ac953d47cac92f8da3e24abf1bd1f91d2495a7e8f881afc58cfd1f91ca52e4a448e074924ea8c7d129b)
(k 7 10 0x47c8d0972b57264c9c93893975865451b133231034da457e47d27648ac92c98b2481a632362cb41b57e589722e41a53136b255a132bf2c5362c4ad93c8414e98c8c91a0f5107b1e646c520e98c2e5a1f4ad14e24d624c50756c2e42c7)))
(br 97
(br 131
(k 7 11 0x17e4ba9c4855a27ca75d8a760887d05212428b21e870309132d50d65525d15a608ac9ec90a5a49456ca52112735cb6d68b06ba494208bafa7f3196c2c4b6b24b662cb549bc122bb90856ca4a695b2106d2ec6b948c262cb552c9)
(br 143
(br 96
(k 6 10 0x2e46f485291365386fa686f14253829ea26f285365d9e85d8d69f09990a9c0fe4b8da8937a6d7b591722a4b9ae89b132a72a4b99085ca3662ff)
(k 7 11 0x4d9bcc9127b5927314488f29bac8c564cb42529740d364c44c8974dd64c9a8837a6e4f210a49bd3624e989bc1e53662d646294ec99680daa77fa342e52e9b90aec324ff0c91be9b593d849cde27e5d1beb32d4488d0de6d1960d21a6b6659bcc9a6d44224ba545533787f315932d988a8aba770ee65a341deb28d9315653665cb52ea9))
(k 7 12 0xbb0bfac82fe0759379fe911764b8bf09b5ea5c2ed365fb3d220d24ca9c539315fa8cdb21062cb46dac9fe2ba6d2b44498b2d0833f92e6790318b2d379fe6915aa14d862cb41b49898b2d379fe771312ea854e2433104b551379b6624b512a725c1746f4586d4bb3d96a9)))
(br 127
(k 7 14 0x1522fd8341172136b9608892a5963142d4a9a68549b45ca3583415dc7c6799618a50a6c8faecc732ea223f515ac94234ad5d82363ebb31ca6b2d521455dc7d8331152091348f2972626d4d8bd5398e6784c9b42d5728d5f8989b4c72d41b66211a36cdd9ea9658569429b32c2f53633d97279582e51ac113154b2c12e6926260a6460ae51a1b4ac8f25ca5c5cb053611a37cc4c154aee3f21)
(br 92
(br 103
(k 6 7 0xad056c1d1b210aba1536c114fa1a164ad032830732e4eb50bb25683a4c87a42cb4684ad2665c855aa9)
(k 7 12 0x27681ad44bc844d95a5251a4ec9b49d6a11a97909521373d0d64c5214da35831f1414a424e83275a9822462463e8da290b2a412743a281f4a69f23c49c7e4e8d90c1c46846aec46a5e4201ae76974981ad2f3b5da350b12e2360690a4a2263e9b5a8930ba8fa6d0b049a166b41e524ee422429b276938f89b2ec85a429398a3582bf08d4b88d83907136515694851a47e4e975a81272146a5d52cb))
(k 7 14 0x20eb5092c1d6a9329c3146b29e56a303053e772a23aa9a98a3c1bd52acc9425d92952520bd519322f53e55316b26497ca694d64a9e3e2552529c9292b670ad8f97b2183aec25e42959590df2929a890bdaca5c2f6b29093d94b063e24a8fa5d9617b212a42f6432b67856aa4c10972426f33d5acb06d909514850a47d82bf0a99689913256c9996a44a929ac18f8ac9a41b4de5fa64368eaa990aee629b)))))
(br 129
(br 107
(br 96
(k 6 10 0x17e254b967c843149fa4d7e67ca428d322d4a313750aa29b448858a14dd664242c9b2cc4b936b505b4dd8aa39488d5cc7c17ab6a3ab328cb94998a28441a8d9f19)
(k 7 10 0x42c85670b048cf27b56b142468f3c8972cd2390ac41ad2e518a49e53611941a5c8ca8c8c9197f9474a48cc7e4664a6d620de2789b9e52d3f9129b09e0f35d4b492da4fe1214b4de7f50ace160e211a8b5ca5c93a8c4b9471f10ba4846a5d7294c944ad4628e928e25ca5e36083a3a8c9745c659eb5))
(br 99
(k 6 9 0x5444becea7aa491054b3d66c30a9484155535159bfc33e4e3042856654b3d862a459952cf315ff2b16a6098617e972cc54566bb0b52a566cf315ff19)
(br 103
(br 140
(k 7 10 0xc32e45985691b455c8cb0a29bd0e4bc7d8632c4bcac4796623c8d65d443b91e2b48d5988f22c8d65d15fea9047aa493a4c975c82e52647c9c95a7a45a1c47906977fad44a89325cbf7f88fa85862a572c1)
(br 143
(k 7 10 0xff42c949215cc9c4b959859fe0bb32c6ba1a5d7212ecb4a41ad2eb993ad430d465cb042ecd61aca4a4a4aa1e3a504a493392997511965991a1bd5a15a6b4bc85fe1dc49d0b37a1c4a9969761824e8aad0ada2c7572a9)
(k 7 9 0x24425d7225dfe2e64eb51727f8c32e45ca3a11b517fa1d6612ec3143a8bfd96a90acc2d0e5c8977f8659464bd64b993843a4e61a8cb96082ce3a870b390bfc21d6649d1e4bae4338de1bd0e4bb0d532b)))
(br 95
(k 6 11 0x91242b909b46642ff23e8c8878918fa7f4321e9fc2d194388908ca057649a5d721418fc6c47c8da3ebb4bc65feb504da563e8c90b4644663b1f5c826d7290c7c4dd7662c65fec1)
(k 7 12 0x16665aec10f1d0b960c9d7632cbb61c7ca898a608b108f58ad5962ce9bacc8f2d44b967210b54b982484b547825cbe5cd1d271821528d306a3375993d21d231673765c64a894d938ce15154d344656a515522648d2a6a2b313646b050e2b62e447359361362e51a7959c849085f8cad4c14bc7d76ff)))))
(br 99
(br 144
(br 107
(k 5 8 0x24e2b632b115a5896a24cb525685598a74658215a939ce621575925ac91562156658a4e0f0b)
(br 127
(k 6 8 0x2ca46a4f2b034a36a30711956ac4658bf0fab315acb8c9550fa1f50a2344c9f5975183aec465661272712650cce0e11a49c6449966a923254d2656cf)
(k 7 10 0x19f2b053aad42234389f5270724e2a52785949152cf4a4a4c2e0f1d1072e92d64a5227e98cdc2e8a964c1d761832b256b314911e55cfcba0ef3f23d9215659cfc39a9cdf078592d25a41942ad0e624e8d0f21a47996ab6ca6f0a98e8ad20e3c9532d152a1ac9759ec3)))
(br 135
(k 6 10 0x11d3fcc3574b532c33d872d02855727948c92632d5d99e2ed8a4b49dca43265abb33d870716a60859ca65a11bae867a845390eb396ca5523049889194cb58b13)
(k 7 11 0xb333c12696b1656315f64ac5dbee4e25262b04949290a949b1692cf89a4430532548a88836292b544d2a9a49514f49d8839ead49daa27d8cbfc2844dd2954acc286327fb054e25afb5d850a9cfb02154ea111ab3252fb54d24898a9599f72d67b0c2843d9668516742b06322d4c1182a19484f89ec652eb55885aacc53b06162932301a6ba95cb54650b058ad7)))
(br 96
(br 135
(k 7 14 0x1133fc85ae41dc5f0de4c952a72563e25262c744f94e1dc5f314950d2a78ec7d2227a5e9fc8d3142a4c536927314a92e91a87898bd7f93b08d9ec7d72bb0518955dc7eb20bb8388b53c9d2228c51aec3d9462a57687899fe0a95dc7d72cf053aec54976cf8385ea5a2a31da9a9c519271fc96aa46f4f92e1fca11669725a9e97a6f53d663ec3)
(br 107
(k 6 12 0x4f9664d9475112d51c9c133278fa9c449723fe3acf02ed6546c513285c84969135086296c42cc5aeafc6f24e978fca42142d4a153d9e7a314cf46850b3c105329ea9d7b19)
(br 103
(k 7 9 0x61a844daf44f64e1428b5386b1fe4da852f2b0a76284f52993a8d43130aba5aa93b8a92e66e26ec3232ff2e52efb12953929465362a55924449ebb29898a329c9705f5194e134bd4bd658625dfe24294d744bcf5731f)
(k 7 10 0x1bc9ea44b91195591949d45378244993faac2697a9709a2e8a15e8da6facb0c07f3792ea78f829d7b1914e465214bc7d76ff26e47cbb31428f5d62ca519899194ec90a16536331f5c8bb12146c7cc50a7399726288d5dc65febf))))
(br 90
(k 7 11 0x1fe894a453ae50b08749c42e7eb98f8a925264c9c8fae60e2cc892e4a9059db65a4b64f2989aec176975cb2c83a3e47c8592554a850e0bb8394e919385393e1ad2e27c975d8a959c7c22d2ecb5c8a8b2dfe17665c9c2465a892e465aa465a5a1975d2a72d54ca626cf)
(br 144
(k 6 8 0x14ec349cff0a7618a715136acdfebd0992a48da8972cb064a5ccf29d8619ea92363ca35731f1525c84f94ea961894a2c65d464f07)
(k 7 11 0x2353b2f48e91a5697b072a24a4b946a4f1f1923c8a71e4c96190704f96d8b1326244d074c64e85d646290b475278fa272923e89a62c948cb437a467f91f8e88d997674fd5a32d070f31f23e8993f83ca6ba064a9e770723a29d871f32ea247c44a62a724e64c1c8ea62870de4f99e6486f3250f1320e53b0e5aa9)))))))
(br 144
(br 107
(br 140
(k 7 11 0x2c45eae52522a6787d2857a324b1a6ad420ca714f554e8379865a9c48a99ea129d7ac126248cc14c57a56847ad453c8c3c93ab33e89d9f407b9da3cfab53242767f5a85aceccb4e897a4f4b0694e8fb3b05547cad4ea117a4e93b4ad4ec18a883a56979c429b4756542cb30c3091e1bc4991659d2d5e25cc197a9c5656a4bd074ec9616c7)
(br 92
(k 7 13 0x1268b23e2bd6220e8b67b34305262d52567c0c568cf4553b5e9962bcbd16aad45bdc58a3e4944955ab56788ac758210745ad43c91522b2b518839f56a4ad835d1821c4cf30657554c41073e9555e2b56b257b8305331f494a0a4ab10af9296a2cb2b0a1a84df0745b3d9b2719e98a0e81903929034956a47582116126b157c959b0b)
(br 96
(k 5 8 0xbd0a74e89d33ca75e9a449e531d23e22d9ecd25a216c75e8c90f742eb24c89d64a858731)
(br 100
(k 6 10 0x20ec71ee41d8e4a4b15559aa111f0ff495aab4568954e885a74ad63cc44b9662ce161421dcfa5696627293a766252e0f0b6389b2cc0fab159c7c63850b1d2e838ad0fea112eb159c2d9b25)
(k 7 11 0x264a731c4e90b41d8e24683a659a2bc85b1c5e9233e9238ead425d2341d3241c9b5ab3692a104ba659a53ab463cc48f99e499fe13a9527c5a8fa48af42d45ea5e9217e9d2f6728104ca757e5ea4c33c974dbfdee49c2be4e97a0e4c4b32bc4892f4916698a668e2729d20e7d49c2d8e33d0b13226616930b227e7d9c8a32bc97216c74cd1c4cbfd9b25)))))
(br 131
(br 92
(br 105
(k 7 12 0x494c2ad12230d351d0bb61d14948ea2bccf4898230d744c63a1d498a9d1a4943a9869b1269706f99a4aaf16a2bcc28f0732ec9b8f90b26d2613c5d57a9d5a136cf66aa49f91e7f88d3359e3fccf0fa5697c4695a2b6623ea9d263fc97a5d968b012e7d48d9449e3e7f97e42d5e610f23ec552612647aa44a922254c292abc549229b678bf12266abc2648ba1a5d62bd)
(br 102
(k 6 10 0x4cd0b57ac4085ad566a124a5aa7c92a6d5e16550a6c5e848d37570df6550c9c548a95986f20c26d2d2350abd16cf1233fd1a0ceb5598cb12e9b0ab57c2c3b9961a55e7fa3516bb)
(br 123
(k 7 10 0xbb17650a3e98a6c5e9362d49b17a8b679862b4aea628d5dd0c579255d89794798897a1aeccf4597b0b092abd36142af459861164fc94a0a86af24a2353f1f5d94122cb52bd972702558626c8b67a848f8e927928bb32cacb0e62a9)
(k 7 12 0x12729c65916cf08b6785095e49c5457c2c2528ba1a62cf8eb049891fa1a4e24aaf548238b559c2c30e7e5a9964c6ae9b2a49888b4995d408599174d7fa345a8af32d16ad12712240a934d468af11e57a2e1613e7fa2caf8c9f62abb))))
(br 86
(br 100
(k 7 12 0x25c47d4ea913a26434d3b25018ca3516987b63a9d52af14e5a85ac7e4a31caaa62cb0a72758f2557c9c9984b95e4d9969d2c5a6ff0ac8cb98aa5ee13153aa5a60c28f3dca72166995223e4e0f7273de629d63b0c9996a928af61966106a916a928a12be667f0af92c2d8ecd)
(br 84
(br 102
(k 6 8 0xcb0b36389765861a0d25132cb57c2c929334958e27caf6185793f330ba7fc94c365a745a88795e876186108f26c7337a764acf)
(br 97
(k 6 9 0x29c4d8ee43b3c458b6879a6af18e31d422bca769d640d75b19f2b14e59c2d8e05d4db3c39a9da61374be931d21665cc4358f6458cf4d997597b9bc256cf2ed8e33da6ff)
(k 7 11 0x14e5aaec24acf29da6524a749d8e1dccf495315da4433c33e3a33c8a99e6f98b2dee17692a3c659318fa9ccf69a6c6594e4cc4ec558e27492aec2d5264db3da6ff11d09daacc5961320c73153b2da634c8b0c234e821d6669513245b2c87931564ff69c941768a7f83b98da6a75d81069d9999e7b1ee67cac59c2c4cc99494fe2653acb1233d88d6587b47a9d8eaf)))
(k 6 9 0x33d3119ec33fc6584cc749b232ff5d92724a8cbfd8e49c5399e9b0fa31d324c4c732d16ff698cb1a7491a72509f659a649cff63a659ab1)))
(br 80
(k 7 12 0xff2531d5fb048e98624e9b30c64abc4c51d579592b2989bcc961aa596f70cb46452d6665c2ca58a9658cb85c744ea16678258c74b22d4e2c4a71fc9f65c9d5e12b53c549fc2c95ad6acb3d8633c2748d8c93193b2dfec70c34953a588a4845a764aa9678495930b1929d33d7e4a44ccc3aa8c72be4a9d0af27cc74c92794ac596cd)
(br 101
(k 7 11 0x8e9fed318e5d8956999a2ec7fb1ccd12ad34ccc45d857a549d69a4e34dfe66c9413b31578639a6bd7fc642bc2aa9d57b4c658c829da69b162162ff8f96618c9d98abcc34aaa43e854bdc4ea4e7fb4d2ac9)
(k 7 10 0x5e8fa4aaecc10fa254c1325864644fcde326970b57b1c19e47d3a58aa4c992b343dcd38e82f64ad37f8d329c639a65d9f442d8e6992510a955da666213a99aed82216c71fe9564825662af1a65dbfc2bd8ec91fe57b0632bf)))))
(br 101
(br 140
(k 7 11 0x67c9c56abc22ca956bfcb90a2abe3e09dacb0d9e2b4b123e5096691a7412f1f548ad2c44ba46a1578a92d572cf938b10b38fa2a9d0a15a92754b3c2cccf48e4e172b39baedff03054a9c8a8a798abcb98f85389929d5a23c4ac7d3aaf938a3aec4593193c541534d5ac7dfed3093a862a23498ab54e4c4b3099c564ea14e931588b115a5d9621342354e6350c55fec7)
(br 146
(br 92
(k 5 9 0x3dc66897698699527b25d76152977b8a9679842bd9ab1)
(br 100
(k 5 7 0x5dbfc98abc4e82769aaf9385dacdff03262578b12edfed3)
(k 7 12 0x2859f270bd1ed3a23e7ba4e6d6989d57cc43e8cf4c64e050a759ef74d87d176938bb49d326d69bfc5784cc9d8e7fb3425c2c4da4e95b317b856cc59e15a2b69af715a2cc4e95acf50c9c1569d4a85d9ee610f62e9029d56cc55e2750f206cf13a5084ecc4cf56bdd860d356c7c4d869aecf71a69d56cc431d5ab315a81856cdd2b7bb3dfe42c4ba74579262cc974eab59aa9)))
(k 7 12 0x2a458abcf734c7f96a127a699f034555e455ee25cb366a846992712e59ad4af34d9233cff11553945aaabc33e067bb0d5215e4baa59aad0d3538d33353212abb34d9212aaf334c31864aa6c578f73343097637abe6606f7b9a69b1ee235a687abd4e0def761ab55331056b3d6a2cc5fa5d9a15acf2fc9717e675d82a62abb0615696acf5791517a2b552977b8a94c51512a3dd7a54a5da6b9)))
(k 7 10 0x34c4eb0464982a2863a9e624c4c18fabc5a992c31766984fc7d82b90a78a99e24a9d2f56233cb92c56a19e2553a2754f1b1374e973036085ad6d2b16a53850934ad1f6b7156391533cc124a25d5a494b55eac5a624a9d2c4c112a4fae576ff))))
(br 140
(br 129
(br 107
(br 96
(k 6 9 0x8b19e44b0c8ea645198e9d13ab516a1c63a22aa327ab55ca04a7844db56a6d0b54494138a6e22c992168f93967ad506bd)
(br 90
(k 7 12 0x2244fb3c2b62a25d3d2b59e8109cc5502c913a51d9e15e658bb3d2743caf42e95a4e93d5e9a43f88b6789cb3c4598d025e9f43eae62aa110b51e7228e7fa26d22f4594a51f0fe0f6bd4795f479193d5b4274af1e5067d8a8af3fc92a8c475454e95e8332d9eb1)
(k 6 10 0xb10f6a097a3249936925518bd19ea31626d9c8c9a2a74648a35c851ac4b93e8b12e68315162166918b39ca84a790b1233ed464ab14e93b4ac8da56a11434130e2ac7)))
(br 95
(k 7 13 0x4babcb930c25d5e61d44649325c987150c32bd4225c4552e815cad44d8954389ead53325572c1046d02b55c9833718e5d831d6267ce42769baecb6518b13693b0fa92c8d8f514e8c723f4123ec38a86791b8aa045ea7a32caf46e2aa112e8a99eb15a93711f8ea648fad582ff)
(br 101
(br 127
(k 6 11 0xbb2471515e515625089963a7462857d063e112c32c459912bb09930e6ec5a8a2a55c4591f61c9d9e5052563aa4454cf3882250e47aeccf4085ea3a8f5884595ecf45542b5)
(k 7 9 0xa92d413aa94b86d254a9a3d149996a59856d1533548db1506d4e89717662acca7a6723548a12c56b270c5246b157b1c28aa88a29764ea9618b522a5aa8447666a28ada3895194712864ea9578a38815164ea9152508ad40ad572cf))
(k 6 9 0x24659983270b3494c35489930e2a60bfc5c8a15793a2e450b0d522e582cf1272cd37549824adfec7))))
(br 138
(br 99
(br 107
(k 6 9 0xad2744e8610d23e8691f69f3953a843e9f614e65a3e9eb10a74097ac115a3ecb51262d6724a523a89f5620fe539f4538269a47d3fad54349)
(br 127
(k 7 12 0x7b1ac8b02c4a1348faa79dacc26626234af162bd106a153b14146a79d8b13146b29e365dafc1654ea845689d50af66218a6b15a509fc5497aa79dbec264ad2748d9896213a590a746aa445af542cb1422c4a11525889e9547d50bee4749)
(k 7 11 0x50b146295a99504b524efb1262f4be9d93a314fb4583f93e8b13a8dafc5ea9293bed427d08398840952835088128531648a4d2d6614f899f4a1304898932843d9069d53aa58a29d6d1f5310a1abaa71307b2ad4999c1d7e1b4a109d62931568a750aa596af15a60830ab5920999bc8f3599e53933a4c1d42c3)))
(k 7 12 0x36a46ff41c534ad9d8b59ec7c8387dac4a17f9ae152619335cc7c162b999c1c3889922cfb58bfda62bccf14e40bfcb120e20d8a08f98bfd9618aaf18a65bfd622c462a3caf2fc58946ff152cf5cb4c678c316aff538c32bd66c1a9af42c4b967854abcc305792f454cd7ab98f857b2cb9938d70b96797e578c516aaf6ba042e59ea919e16aa76baf5832b))
(br 141
(br 99
(k 7 9 0x142cf30c5895a182bd539392c44b9529cb3d42ff1626084eaccc15784ba72b12edfebf0af548ff2bd82c50af5393a29c59a469d12e598b38598b3950859a467d28a9d0859192eb5588b142c57942a731462cac42d2b53af582d7)
(k 6 11 0x579feb12e42b59e62aa467854b3d8a33d720b57fac57ebd15e13ba8a8a9ca9dfe23e67b0c4110649ce3456b8c52fcd705ab3d1ab91fe679721feab95e14e978fa557e47daf4519e15ecf6baf656c1))
(k 6 10 0xfb32c629f6274a715e7fb143155e7fac596c7015e9d98b2e66628cb2e4a98f8a2c7cc560826d265eb059f2b))))
(br 100
(br 129
(k 6 8 0x15f273fc0a159abd963357f1f2160daaf6286095f0b31652304cd30cb58f859c2c4fcc74e94342d6a47c588ff3f66ca64ad7)
(br 99
(br 107
(k 6 9 0x2924fe631515a5264b1b0a79e8619f653c56620714c55ead20e7dabaa1256532712a22a772bd5a2bac13351550895166609498aa867219a56c5461bde630b)
(k 7 12 0x12a5450b49c59b35420a950abc588a950b355a45450b34668cd85afc5798622b0b49c2055ed34e813a6953c544c8fe4e8289ed4eaf0f63dd06c354815641a662a7f152f70ab1fd330b66ab6630712a0ff4ac548c33fcfe63155683067a66c9c9383fb369224e54a7454ab44e93f49cfecd98c5542fb))
(k 7 11 0xc50914c58a9d06d53b05aef71ee1872d83b4c669ee1362755e6194f3169847da6a77d87741c3b9364c60ebb04967eaf8f8af83892abca715e4965a4b6570798b4d8a20e7f899ab55f3115ef765aa4216d79e8b920e539f7310bf41caf27ed70d751cb662c18a9131770787861afcfb13193a1f0716a42e362e5294c52593b5d9ab3)))
(br 96
(br 152
(br 149
(k 7 11 0xb912e7d89950972d724e4b63e09b83a557e19b1f5c854cb493c7d8ad30b9409662bca7548bf0a762b1e2612263a9c63972c3054a9d8a23457b3573338389f33c5e90b33d86c70e2bf18e4d8a161a9c5397e19aa967ae5f61165196451acc29caf28d728108b25d12bd1398591a5e8a762b1daf1522a0a2a54a933573331155f98ea78385c92a991694e52a63a9daef7)
(br 159
(k 7 11 0x26426d9e4b55ea910f33cc76297e61c4c152af6397e22c87a6443e3e85b0d66454d322ac311561c74cd22a2ee1eb35cc1c0931fc8959972226895ec55160feb31593fd12bd3dd86d70d335cc79384bbfcbf35c518cf1fc9d2358e35cc733d7a33cc754a8466ae62afb)
(k 6 8 0x11509f166ff12ecf09b99a9e2afb0911b44594e619fd12d724e17aa71fe2355ec58a82a5ff157d8c542dae0bda39fea10409a54e4cb1626c7)))
(br 148
(br 98
(k 7 11 0x15ea910f599a707172fb35c29c8b67811a8b57a55ae0b38eafc47552cf20eaf08bab946d78acac498389428b1a6a7938712544aa2ca7579274ec93a85f611653a4c5762a39952a125649d07ae89353abe26142fb14e50cac50853a76bb156bb1c2bc5793eb90bf13e27d471faea65af03)
(k 7 9 0x21e2ce0e0a761b1df649d0b1325398ef708b30e17036ba5421eb324e9eb1e0e31df616ab32161163f0324e85b1c42dee49d8e42e06956ba8443c5d9668faa60e1536d7d8a919e8f9af1b0cf34d2a549aef79586196b2742e06b9))
(br 125
(k 6 8 0x2e429c956b8d749d42236d762867c6d155ccac30da642d275092744d3b24ea10a329c699689f50b5d8ac7)
(k 7 11 0x17a5fb594e4dca742c5e89333eba1235d53c9d4246d0b18e29cc348c9d2b3d19a2a9154683191b0385ae431c8b9b92a18ea1538a35cb145990f4a88d92742d16bd255ae0aecf64e85b5d422a42be172b5c86ba642853e46d7e142a36795f2b059498d25e53d5793d5089ecb44f5065fa4ca14c893122a1216af53b1d8b13))))
(br 92
(br 152
(br 102
(k 7 12 0x13326cf708fb2cd740c9c4cc99bdd962bc69c1c698939fbed9ea90cf35d165d841cd740d155e51825e7e32d1657d14a39390787acc588b16995e42dae11707116d7678b133d0b87825c8983b4c4fcaf34d26bf15e15f330811f4711be668b838d304d408fa48a5df6cf09fbed2e5789145b5e2abd)
(k 7 11 0x22683aa42468a41ccf43d395e87dc7c2263f2b216117456798abd20f0f54b4c34cd74e52254bdc52566194d3069a4e0e65bdc2cc6f1a659a9cc3838d37da34839f630ccb7b899a1e30ca71be8b0710725ccf9fbeda6ad548a914695a7e6117e25d9efb0cf2da1e126af2a6973083311e67a2d0f54c1d7b15))
(k 7 12 0xc52551b0cd4d99e2d5ae136914abdc3dd22d30fb41e2a5a867a8493a1eb166acc057db577078788da1f1f3ec878af32c5d21f4715a8ea5693a0c1da633c286bb077b94104ce92a183b3ccb66aa43dd9a2462bd66cd8f8a30929ec8b42d5e9112293a16cd1ee1c59e33e4e85ad5af03))
(br 145
(k 6 9 0x3ec9b08ab145098b2763c4c63869a4ec740d960fa3c8dac725aa962abc2553613b252d6061f4ad0fb4a8a1aec9c4887d3ee2ac563b5c21e83a4e9f24ec7658f72cc93b1ca48ad2a29b92c0daecd)
(k 7 10 0x6598aa912743d9ab304cb34b56bc0c7d88ab142cd97278991b45498c9cc56bb1c1966bbdc7b88ac760ed39590743c6bb356615e6292566b5e060a10bf36b162a4543162a7d33567130c58a90b315221f4c557c1c20e81c949bdae1620ea1938368fb1562b5d8e93)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 121 (by decide) [106] [132] (by decide) OMA.W315FirstRed.r_bits121 OMA.W315FirstRed.b_bits121
      OMA.W315FirstRed.closed121 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2) h3 h15
