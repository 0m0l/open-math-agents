import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H1.R1.H2.R1.H1`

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

def rootR120 : Nat := 0x1000810000000000000000000000000
def rootB120 : Nat := 0x2000000000000000000000000fff400000000000000000000000000

lemma r_bits120 : ∀ x : Fin 218, Bit rootR120 x.val → x.val = 120 ∨ x.val ∈ ([107, 100] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits120 : ∀ x : Fin 218, Bit rootB120 x.val → (108 ≤ x.val ∧ x.val < 120) ∨ x.val = 217 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed120 : ClosedState 218 (rootR120, rootB120) :=
(br 98
(br 121
(br 84
(br 124
(br 126
(k 6 10 0x15e22e7e93c4c93a3e15f4595c542974115f4595845a8a2ac9b22e82af9794125f4599c3425e89a2c33d16a39d8a38f91365856c4cbf578a32fe0725)
(br 134
(k 7 11 0x47c498cf65d1495a3e7f14e84893a5a8c4194189895d2cfe0793895a53a4eae1e4419367511e4bd365d22671a2abc2966f9586d28e5e06d97b2c97cee2ad3196979418f909196a79588fa8d16f72464fd2bab84bda7259d9673de2228c51cd5418f86f29c97a6c69a4c256f737a128f1619786f7ba2d9733)
(k 7 10 0x27432ec27d83c8c0e2f726ccb3e89d81c7c23ef73ec44479334d9134585fc450317ea59fc88cccfa103a59fc81ccd3a25f3326284a8d5b2522622c57997799591f4ac89a3e95db4da2ae99de53a4ad1323e8988b0feaf28e4a5d0af539961c6da5b62692d355b15)))
(br 103
(br 134
(k 6 10 0x7ba3c1a43ca12b146cfe0feb157a6c97a4c4a869478a713b34b4526256710699db4495a9d0ea312b47c348b71bac85b28e8f8ae9fb1b9b9a5461bd377b88dcdc8dbee5e8b)
(br 126
(k 4 6 0x4da1d2f2fcd11168fa4b03)
(k 7 11 0x10951d4d2f22246d09a9a5e7d27425e8b95851cacda32d3b150af4d9464bd1624e4467e57a369b084a2caf9788487f4dcfc48abd0358b2cfa17e7f17e4265f334ec9424b0941d03a5a5e1a31b21283d652f4d884d2c84cbcf745849d2c23cdef71093acbc3b94e0faaf0ea7f4d91eb16586b26c92cac8b084a22919d448cea692966d95a9c0d32b1ae0e8481ad4e6981b45472d)))
(br 82
(br 97
(k 6 9 0x40ccebf21a56d25969ee7704464b3333a6c5f9a67ba0c4952d4348d9114352581afd363f50d0ea34cb5467f0f70d65d37834a8cf73f8a321a8aa024bc7f92974ee8b)
(br 88
(k 5 7 0x2221262f2d0a37dc344894611e4d94e1a2e8af0b63fa6cfb25)
(br 151
(k 7 10 0x8faac7ea6c4b50d99bdc8aa1a7e8fd2e8fd1497eaacd249a2c4588b8f892ccc2ec7d360967dc3526d31fa3f50d7d8930fd4349e6945841d1345cda44cd32d05d3b86d4992d34c35a2a31173ed060e2fb4986917516af)
(k 7 11 0x33c0cab0fea3116af21a3f4aec35164d5f626296c35a252d1308b3b93668a8c578869fa83818fe25ad151afe4a2bcab1333f4ce3fa6c5595e8b07f4587f68a8ea64b4fb49440d7e5305fd3c55bde5a2369b929f42fe1a1eebf11e46d173fa8e5ad112d08f92bf546899134550d7ba2eee69))))
(br 54
(br 97
(k 5 7 0x12d40ccb11b7b8d33dd0e32d4e911498a92d9887d9dc524eeff2fd2214e3bcbd0ea3)
(k 7 10 0x2c46940cd11112688f34b4c818b11f72f69a4c819ee1a4b112c878dafc1bd224a8589fc97b4d262566910d69cbd1ecb109978de12d5fa5488a3e3625a1f4699aa548693396a228f7b897a4c379a29521ab29074250d97a3da6ab12b9688f8b92f7d88f20e56a1d6a53c49ab44890e588d24bd272b5384ee630d2a62ad3bb290797cb5a2a3))
(br 131
(br 26
(k 6 8 0x774aaac69a1c0d32d55a3c4a8b530d9625aa6a44b517e97cce4a9b15a40d1f8684891e450ad43b442fcea2fd0a43b0e5aa3)
(k 7 10 0x2b461851b0e561c62f4d051cc55a1fd3b250659fd2f92cd43457d30c3fb2e6211e499c42fe07251263fb2e9a2ac9b11f43a8d2f9ac342465e0a6775887f07f3ac24d15189b21c7fa8d872d1263dd861629106f698b13fa4d9624c1bda62d5ee9525a2667d88a3d5621492ab423e768fc341acab0d74b8b8438d3414bda22148761cb54643))
(br 138
(br 33
(k 7 12 0x9d23e30e7efd11e4992f47d170d0b16590d5182690aa322d86770afa68a714e65d75251dc24c69869faa39785d5888b14e3bcbc6f0a3afa7e7f61cac439174fd2f5596224451a1586bf27e21c9322d3f19632d16499472b978870fe37a2d86ad)
(k 6 8 0x5ad342d67e4951f8b8ad3f656196f72d2d30d249a8e1b2f21ab12661fe761de5e435110fe5fd262e2443b95a8705d698cb24a98974fe9b9f8a734ca310a274ba659fe56c3))
(k 6 11 0x4cc7f4e92f56c9428c51a9d1f4960668829c9428e4b092564da9cd134913979131472b12b51c95632d03ba8e5e14ed323ea3278a6a5e344a7b2a8c1a269b28cb97b4d1e14f6529a28c9b2eac4ff0d)))))))
(br 104
(br 81
(br 143
(br 82
(k 6 8 0x7b224439c486a5a4e9dc25a691ee4ebe4fe2acee2370d2721b4e29287124cb4f6bf08736896a4c96a1ce2ad)
(k 7 12 0x12a770774ea1c7e871969f285067a0e3dce43dbf53a1f33d4b55a4121a11217d2d34d1b0d9188d11b0d11b0367d1411b82cf483885accb52a0e2a0a7b0d1572d3f5122830d4f52d469a440d056788b05b67c6d6e0ae3ba4c9d8927b5fa4417e89c953a20725ae9139e842d650744c54c53cacda92c165a11340c22cbe8d9692d829e55b31))
(br 129
(k 7 11 0x4685ce9b1b29aa5c94f61070d495175284125a69296de45d0d20e528f725af9fc96846cb646405318d87b0f6a749d079289d22495a469da361acf052cdc95a770792852c44d6d872d8b82269a690fe61a9636bf)
(br 150
(br 103
(k 5 8 0x1072a6958da4e92506ba5add1b090d27e8a580c6c4e497c951a1a54b0d)
(br 95
(k 6 8 0x4143dcd3130d28b8f706d34a26274d10a44d173694d25484a2e8534cc43181acd34b8b8a69a42684d34d0442b0e5707077308933891345cda14d7bc4d0d2921ec94d2a5)
(k 7 11 0x24f09434acc5e6245c1dd870d529170a5afcae0e7f0368d246c34acc5e625048d0da469a646187051870d52845eb61e64aad186a089534aae0e8f044c4e9a11e690ad869de461ec69889349273baae0e0d335c5c83a1a7707745e0e5861a899a54b2f)))
(k 7 12 0x1fb170f93f62e262bf89833cbf9ec26ae850bf898fd8b84c44293b0997c949799f2344c13a369dd567d91333d1727b2882c8d130cf91c3489a0a1fccf2fe121fcbf33e1b2baba4c4145f8774ec960e3f434c063646c4ea367bafe260bf2f33c7f55c22e969988f2de7f2fd2317f3133e36691de1b3b))))
(br 105
(k 7 9 0x7bc347b87f82cb503084a151e1fa23f053f9eca54dab41b51a49445c354a23c489172f4987c90d4954a26c7ccacdf4f819231ee1fc8b82a963ea71274fc93a3c4367a4e9172f4983f4f69d9689527a3f65e9d2022629f9b4fd82a2e3eab)
(k 7 9 0x3dd032367b92581afc3d9274cd037c83790f2d40d86ad0f73d8c31fa7b0f69529af781a9c27f1f8d844cb67ec7d16ab08486b256369b42820aa767a2c9783dcfe0a9b06945aae3e105458f7254f6a7092a527b82a6e06b5)))
(br 124
(br 87
(br 69
(k 7 11 0x29489a347b87189ab4869274ae2a454468bb0d9791519e5d9e829e1b2b7b83e8a746cac469473ecf627451274ae2a43456c567a14f1f14f2b8291f14f2b7b9fc868fb20c08f4738cac8ba6d1a2121e6273d2970d05b3ee4e24d17a5c94448e2428a53cc555aa307d45e4a4e49da4b0524b2f065906b25c8fb3d8f9474bd3d4165611256cbc4495b3f15a5cc9e26fd)
(br 64
(k 7 10 0x1254e9bc4993afb09d8989d415133e84ad270d127157d94f570fb4ad1a2362e1f429e5629e7a8d8985d1137d8c253a361b4524a1371f48c8a93b2b539254349f8bf95c55f61625fa4c9b8b9fc4960a2b48924a53cf626fd)
(br 49
(k 7 11 0x2268b8a5214ad0fe7d918ad22e53a947e9f48595a3c5693d2fcad9283f4e2a5214a29fa7d07d1c57e51ab656930fa1e4a356a6c1a72b48d4e47c8a917a2cac9da2eae89da5745a3c948f8a795a473d5893d27e95d1495a7a5696e26256a77b90945c4d8d395a9d468d)
(k 6 10 0x2748d03ed6cb920d3b571364354a33d473dd1b4507da7506659367f2563e84dc7d2b8b90513abf92bf44949b4acab8b8852b43d8d29d849f6a3))))
(br 105
(br 83
(k 6 8 0x4ac959464acda45cbc4acfe3dd163ed3d27b2b36c444ac3fc969f03084a2b3d0fe36a7a4dc352a1172f4441fe8ea788b97c551acb)
(k 7 13 0x51a228f22281a2c4e87ea14435169312f3590930e564351145a3d46b90848fa7f499331119e9253e88bd1452ccc2ecfe1a7f4d917222446932b4952f51ac493a7e4250dab87d04fd4fa69b4fd95c547ec5c4ce2f0da49332571521a42c8c4ac95961fa8513d479b47ba2e22ab))
(br 81
(br 69
(k 6 11 0x56a4d03095d24ee88a075f12b49e2a8994b8b834c56763de228f226456772f11140d4ecf126456824f4ad9289d3f4aea4b0581886a634127a3b95b5d7b931115acab6671f)
(br 59
(k 6 10 0x40d4b23eab2a24ecac389065c82e656fd2670d8b85fa945fa764a610b1959364790d4ae5e12b2b5fc24a88f24ea1213b0d4265e12b5745d2f5fbec2ac8bd2d274797ec3)
(k 7 11 0x10d13b2b22a4e9394344ae931522c5c8192647cf640c4e9a49395a9c8b8792765621511479035fb0c4351195a2e4365e24d7efb033d4f57498ad4f6224ae070927a4e90d2757e292a5c362e1fc4aeae2768ebf7d8fb06d2087342526274d32b0f21a53a9b53a548899e8f8fb2b6ae45c235371f339032fc8ab3c26cc24ac9b53c7cf255c95c0c4aafc4291acf84891d7ccf2fd1f21253cadee63)))
(k 7 12 0x127570a79e92a2dca7828359f6b729e667f24e8992b4cc3f5731544e761fb131fa0fab0bf45b92c145b882a265b22682bf5573f1597e8b72e92b338fa2c44d5611544d16c39d83d916a714f504b613933c3666ab8fbdc48d1f989fa14e829ee5fc7e6a52c2de967f20afd14b27a567eafe4b03))))
(br 129
(br 81
(br 69
(k 6 10 0x10d2567b07bcb50945d0d5785f1ec96a0a6d8fcc453d5f3f8fd1fb772b63e20d5ea50d62373120b1f434ca435124949529e56cf)
(br 54
(k 7 11 0x27486ab21fcbf7bcb49692d22c5c2f95a0e32b6784891b354b60e33c468469c65b0717f3119e1fccf91c348b0911a3d81051a6b11b47d23209ee9e5687f126b1126212cf35a3448c472089511cd27b95a9c43672948acc363623e95c35ee1fc67cd495a470d84ad4404194ad529133723731296af8a59bcacfe7f9171123fc6d7ec3)
(k 7 10 0x14b0b1918489160e12242abcff3dc243492d43562839123f488cb45fc349ac5c2bc9d48c954a47d23424f66107bafd2241d0a43512c325a2fe122127b1361e49d3fc3cd3cf72306b1ee56cf5384e90d849ec515ee84a356a95)))
(br 87
(k 7 9 0x256659fa9d1629b086ac4f765867a3f2521ab13dcf69112624c962d441a44a7658b14d905435251253e846d154e15b055ac8cf68121a43517a285aa245a8b748b3ca521a50d2b32cde7b828a6a624c65a1ee1a912ba9a91b4ac8386a95ee8b)
(k 7 13 0x1eea524c3f95a28a771fe9121a2564a7f58a6c8699608b989b44a916a5a78ad20a569b418d964dc8c45a963ea711612a935c893116c35684591f6595a6d11b2318645a9465b3c48d024a90522cda103057e9ed4e30c1fe4acb1264d886b3d16951264d88923ecf4586d61c156e26c496ca93136c35fa742c445a556e22c13a7f6589d254f7231624a916cf5381be0e4351209d3fc8d093da5536b5)))
(br 134
(br 69
(br 87
(br 82
(k 6 9 0x3dca312b519174ac3f9fb772e9a49594628f1b25a9fc7e0a4adee29e267b12ba394646d2b7b8ad89a34174f215b1f106f72484999e539e5fa0ca2f9e48a99e61518a7a4a7d9ed232f)
(k 7 14 0x2269e9ee91102ad12f8da2e8984b6bf137ba341fa912b6822b440ad449a465e514912d452d5aa346c549792b44e8e226ad226917b95f0f7566771f2369aa774f236244ad23627470ad519fa2356a3f55f4d48d48cbe2a44d1b08d2b4f2234921e5467e96a155232fa68ad2d4208ee910ad89c247d8fb65a265ccf67e7b296979467ba2620e9e1463cc4cfb4985ccbca344e2e890934492f3dc8da8d1acf))
(br 105
(k 7 9 0x24e5e8fa8c4adee44496a2666498fd0bf3f8faac24c97b2e2aa722e5663e45c28e8aacc7cee25e8fa8d261ecf74fd1f0be17c6f36cbd96ad12f999117b92b0beab29e3e4ccf712b55c7cb64fd2f256a495d2b6b282c7d26a5)
(br 81
(k 7 12 0x8f14f8da662675f29e97c565a3dc4bd4a8f03dc6ede57e625bd4f57e2a7f9d9a445c4b5863fcccf7af8529fcf70d22958733a791506513d4a4b62b333de5e772561b4a59991597a4c4688dcbeba56453ed224c69accbc2b25b8d9ef418ac7c4044ad4f2d9b833ccd064992b47cb6cf)
(k 7 12 0x7ba663f572c32669f8acc6d9eb724a99855cfccf7e8ab3dc56cccee2b4ab2dccf2dcb45594116f592b2a533cb6172cf4be667b8369592d8fd34aae7f1f14a6786712aab2dc17d02ad9fa4c47d2f8a93d4bd9e1ecb92b4cf7b88d1a47b1023dab4b79fb2c2367e678ab33e3e4ccf74fccf0cf5b9373b1598d9ee6789b9fc7cd2047bde5f151eecf1599ea565655a4dcfd96b5))))
(br 59
(br 105
(k 6 9 0x92cfd2647c2e9fd36b10cb4dab42c48faf861a3e9e0f6618fa8c3c9074788fa784ccacb2d3a6130e7e4949d28e3eab0308df5b95a461627f4062e13f82c9458c5e3eaf)
(br 87
(k 7 11 0x23e9596cfd0cb1edee5fa4428d2f4143fd2e5a28d1f1964dcbd3f07f28e474b8092b5fc94124a30f69197896ab3070f72fd227b13a46b3e5619e469e4a395a3cd2c565633f91c244064695848d6cabb3e5efb0fd559363ec504b1a3d2d4717)
(k 7 15 0x13d65adc49afc5f956f70bf4bcf21a53a274489d41ec9a3aa4e124aca4aac41d5b454a596d2c9289d2c4ad07fafa9e5fa5f333de5a1272325e5fcaeaf092124e8892969e5f89d4265efb2289191597a2e2948f1fe0f2d4ec9792341e1357089558a4c556217f5325ab113a2ae5b2f52ccc9589592fada9455c1e66f73093b28e8ba5f2d112848bf11252cbe5b330489133b97bdd86a3)))
(br 74
(k 7 11 0x196b71565b91f53c6cf713f658b723eab13f8f87b3fa6e3620ecb7bad441d7e2fd2609e3fa24a5c1c52e0e8aafe2e05f49cbc7f0934460ebf7d888cac8887b8f855cd27967a6d4e0f7a2c4420c7b8f93b46d2b679a56aa31464cca35589332df61333c92b45d2f36aacde06d95b2c52a6d4ed3)
(k 7 12 0x4f4bf23f1b0cb53bdc2ae3e4fc23e56f765ad4659260decb24d5a11f2fa755647c13a4f1fe46cb53b4c97891112f74be268f8a2cee5623c9b5145fa4447d36a59be4a1973d262ad23e8da469b19e3dcad4e27e67a0ecb2ac2a9227b5a89fa6b1b0934053d9fc8d2b16a4f5fa24eb21ed2233e8b2f7d90710617efb499565f16224cab89a262eaf))))
(br 139
(br 69
(k 7 11 0xab28c2eabcad069aac4b626ad9f9b496889aac369474ce92a325e51e26af25e89cfdfa8920230c5dd46697e913968348d397bf63e11a6193347eeea3889130fda988346a8c809fb2f57a945295a5155e0bb1f14ad323eb5438b55045aa352a085618fd4b51134a3c444d2499fc7ec7c988fb46c56d2e8246abd461a71f05d7eabe5f15)
(k 7 9 0x1fc126855895a8fb4c41e4a2445acbca2922bf05b3ec9b46ac62a0ba44cbdfaaf0b53f88f91b88a348aa744494b839073fd5620f4b46d7e22a91cac9b53cb5461c48528c2c53655c7c5588f9dca751cb5a695))
(k 7 10 0x8b24a7b916ab1333dd96a72221ec854d8f70698aa2d5623c0f73f929fc4bc8d8aa2c29cab22e2af765ad405d3fa6d6212537c1c2d8db050cb9ea5a4bcdb095586d25a1b597090e21fc6d65c554ed313982a2a1a433d26a74689cc149dc5493c953a11546d7efb11f4be2a67a2c428d2b512619f1b19f5788a9e7a14a47a2c2228d1a62a34c8fd5cf791834c151167a9e5aa3)))))))
(br 129
(br 130
(br 101
(br 79
(k 7 12 0x3e486a4ab1091cb531a7a1292ab451d5a8b12a22d12a30fd4091233cf924b211f247d9efd3eabc113a3a3e7d5c92d12547ea63f68e7d56a5c958ad8f83f8ad4acf65129a679f64a2b539147259483dd5c53a4b4d89892b3dfa9d)
(k 7 10 0x3fad41fd3aa71725a8ad2d63e9724213a815aabc58898a556a125184f69d53895224b151bfc26c955a853cc523127a691f0eeff988b542525919ed3ab721e29d2a16a89254b1518b91fa86ad42263e95be447ca3cad6a7b4b85794e2bc29a9ea6811a48694f9288b4965622ca7c9453e5a92bf63e7b4eb3c22c568ff96a25462562de627f0d23da2d3a16a750f75a9bd2ec3))
(br 81
(br 126
(k 6 9 0x4e430d4aad9a32d1a27f8b54f95f122bf14b2961cac1a2cf48830922771c46199e4a53f4b1fe9b52c94116a53e66e95848b3c529f3379289129492a7e5224cb7045dde2e22d3ea510644b3e5b1f)
(br 86
(k 7 10 0x22c58a2458bfc424d196898ad525425fe7b087a95161fe9cbd53144b0c7c98625cc314784be422e623d389124e88b986f51a261a9430d7e8fc24da931164e861a2e84a4c989f28b388958f58db0c8dc5d129f)
(br 78
(k 7 10 0x4c42964294c6c618cf458a544d3e18645cc56f4d0f607b489126d6193121294cad134f8a76783da444dc5f6196a53a2669a6ce45f89f919f227c3f9166967848dfe9b0c23fcd2773d841a7c309dd4b25)
(br 134
(k 6 10 0x23e791a2af1a247e4a9308dc8d224495f2bd1f3d962b70892baa5458f75aa7c2256a225a21ea98a2434a54a545b3c4593e2949f93844cb48b14a9fa788b1172714a57cbf9ccec4895b44c6deec3)
(br 150
(k 7 10 0x48ccf1168904da9cd191a5445cc39ca220ef5b26ca793e91c7e4aa50f64b8d15291730c8fc948d8b7a68b2b3c48cf71f92b45224e42de625299e53c4dc7e47254a9343d891a6829cc395891225eb4d08934867c7d222dc9f7ad863613e4a9630945c5293744cadafd2244d2b44b0ca79c8538c3adcae226d)
(k 6 10 0x1a2a52d40a57acd43d66b618d88d9167ba132b9c816f0f988bf27e568b22e8988998d4495bdc11653b3cff17ec395853987357ac6e9a6d))))))
(br 91
(k 7 12 0x7b0ad244f6d1087a4c24d2d89bf5123e55a1facf48a2c425253452612348c94fd8fa6c1ec950f61ed9ea727d161224a9ec894dad47c8531ee4a15a7b8488913757a7e495fe8f9ec92be53627c4fa249f9258fa86cf262a6a4aafa3e1de7e4947ec7d9e7b26289a4a495faf94587f2241ee261fc891131ff31329eeb66d1360db134c4ca44a2d869d)
(br 86
(br 97
(k 5 7 0x26c95a4c296be4969e3da2c4fad41bc309ed161253e9135746d3e9d)
(k 7 11 0x9d29c2c5fe2744c6126d25a3c8dad13da5c2bdf28b12e13b177c8b51a21a325698814e8d15abfcf69b1021ed6a4b47ea5a84a764b48989792abea68bc6d1648c4592353d3d092371707f47d5b3ec95a69f13e3a89f3e8d113f09368369ec36ac484a4a3da7da613e3d8fd7c9c4892464f9f2495787b13e7c9f49893e1f5f3174253a93))
(k 7 14 0x26c9f0952126d5883ecb4959b50d528912b67d5ca5c294ba484fa2949186abc27c8b3e8da27e9b86ad424acf08fa26a6409a24adf29357867a2c9330d4e1f29312b4bb0d4a1a75719e44986295a71b4f89b3fc53b3c4595e53a4c4b916116a592b0cce44ca7c9430d3a19e8b4b844e8e8fa2d3eb90c324acf4ea9c4ad166888fd3c9dc953e12db5a2cd14959eaf0fa4959e23e92bfd3661ad4f6fd)))))
(br 139
(br 81
(br 126
(br 124
(k 5 7 0x2668b2669d95d06d45d566f210af899595b4a58fce44dd3952e3f25)
(k 7 11 0x19f250a533e9e535132d4e45151636a524a42bc4e9a2dc9da4e0e23e4d98c4591f52c8a932364d91657528949ea808852464a6b25a948bf92a021ad297aa2d9f530fe4589ca4c92a4487a9e8ba590149536266bf83b0c448fe4588b52c28e8b899214a5f689a68fb46d3b8388917345a36711ea80a4a6b24a4cdea40525a58f59da0d9e9f))
(br 150
(br 131
(k 6 9 0x1ae26891864fa14346b692a34a7a8e2fd862345893e6ba58c32c435a7c4f99e578fe8d9d8c34ddb427e9613e49d2c5793f3b3593627ccf1ae3691)
(k 7 10 0x13b0634d2b71b23f3913b9ca9a8da7c47cbf17f3b9c8aca9c5f93f5b8d9b49aa2298836bfc186ff36bd44edff13a6a241ff511864fd6dea2fe2247c8fd3c2b4bfad9718fa7e4a30c4f4a5472971f9ca9456e363fc4da9e9a0af27eb71b7a89b52c88a9a344be5c54b5b9292526e3f2313b9c8b0a9b5b2163652e3e7a84a8d629d3c3493ebf08d35b464acf))
(br 146
(k 7 10 0x8315252a2c4c6b667a14989f267853246a5b3e9e47ca54d835a7c958382f9e467c6da28d0afa28498d14693e5f13e8fbe66213e8d1864fa2c9352ab44a646838c3529f21a59e1e43b94e690ee4fa469a26dfe9d)
(k 7 12 0x112529229f30e9a8b4246797e41d614c6bb1b14a94a3e8094d46e6217c46d3e71297012129583a3433c52e9a9c9b51a10b074e42da0e4a5f6196034d4f86d46d3941d869d11b9a93141d1b4686888b19ed14688b0fe2de8d53c6cdb310b54695113f1b36ca69a29254a9b3114a838594489f36ca55af5))))
(br 91
(k 7 10 0x2bc1fa792c5f612a5b24a44d1a4f9f2fb4ea4c24c5f9fd3ac312a535622548d30c7ebe53a3e4175f32111a96ac55e9b2262749f2fe623f54d0fd898fd5fa7c5fa26c344890abc7e8bf92a748d6781bcad899254ebf5f28b)
(br 86
(k 7 11 0xa71f68d9212c4b69f15e5f8a54685794f210defd7c92124a14af97ec4c90c6d3e8b0f9378a506f18c9f14b1f92be64258a6c4e82157e27c1d1b4f883c84b14d91315b5fc6d16c320e27c9d13e9089f3e5faaf899073e4af5f96293)
(k 7 11 0x30c4b55257a4c4d97e29ab12fdf68988b2bc224ae469869b080a4b4d20d621175b33d7e9f8d8c306b549624855e9309f2be424a8c327d7e9b83a145289b30d5230d4e1f29b30c2d4ba9f19e4f9f2af13620c9326d5e0d69305d54a6df26199e4208b7ca9c41d26286894588b7cabc44852ce457a24a624e0e9f8984593629489499f2af1254d87c93ecf45aa57efd))))
(br 127
(br 146
(br 81
(k 6 12 0x212ad23430c8d4da360c34ddc42998695d7c6193f29bba949d89b152ad94cc49595a54a5b23099b0e5a4e8bf4f89f12ec3295534d0f22361213f3b5353af9095a788d12b2d276562557ecf)
(k 7 13 0x236a92443d94d9097e9d1298d83bc8468c4cf6970d1529525883dc84b1568b10f6ad4fb4c5b87f2d4b71a6ad5884b84b9a6ad3f4eb5307b568ad528ad7cd7c274f61ed4a0cead7ccec958b79d84b94aad2de674d9087caa4852dd7e9b067a449d25267a554e2454d4a53e3e41e4d37ca9b210f29f9233e4ea2b47b94ac536cb))
(br 126
(k 6 10 0x4f92e5f9472b028d4f4d33e3603da9d46cf8f8c389cb45a8f64f825d472b61ca46889da8e661ec754b44dccc5aca63e097619ec7cb2ca694a7ca8e5721)
(k 7 11 0xc3a6adc1ec67a8e571102a69a29f310c63dcad9ea3538a714f2b0f64bc4d2961c6c89851c7e4698854891cc4a91b546c309f54a9e9a0a38f87b95a9d9ecb0a8a8d962b53b0976194e5a86d2d4a751d3636054844996f751b0c1b546a7a6c6e5a1866896a30cb551c6e52f5)))
(br 145
(br 81
(br 150
(k 7 10 0x10949451e1261cac3c94a534f74f0f692835a4c496ca2b49da69eda2af14d4ee9e7b8a686b9db0ca7c954a29f250cb4aebf0931861c1e529f1ee0eb09346b214b849a30714e68ce525b88539a33994c7c53e4a162cb06d5892b549ae1214a6b5948d688931524a9d44e92a690ea48ac4496568d996344a6a4b4f35a354ecf)
(br 134
(k 7 10 0x53a4a7f09b5bc3d1f2764953b4fc6c928a7c9492d7cc64954f47ceb090c33449fa68a69fcb713b494f6953449f28a744f88d40493318809ec1ee9a9368abc848d11069d1e676444a2c96561069d14e796594f4ec29e4eabcd636cf)
(k 7 10 0x1614e51b3dc808cf7bd34539f641e3629dee0e3074c6123dd0980a3467901b58c3528368b54f89f61d36529d1ee84868ce43467329468cf2bc4fc6cf7a684fd350923e578a94fca55af529e578a93c84fa1f2b0d64ac1c1ad9ed11094a93b33da301468a91294fa3e27cd157a4d5a33c6193e344f70112a1e4ee33caf68a4d3b25)))
(br 101
(k 7 12 0x29c26d52c303fa74a2b715e53b3c1fd4e4a4ac84dd6652b55b9254b4632dd294f8b529d9e9515e539862747dabd6e16aa79fc318fb94abcf61f7294fc8487825a5154b0cfe5389f93c4a9fd6e122a76794d4a4216124d4fa6310a1f5232521a1f46d9683ec969aa94f89b252409ec494a72d45ad24794d8968fa7b4898c25a6b25a6348b3c86935514f9123253ea7d5eb1)
(br 91
(k 5 7 0x4aa6c495864d8799082da6d2a9d0b1488a686558bed261a3212122464a5aac536af)
(k 7 11 0x13b9a93b968a92d69ac312a9325a30c3c92a4949dcb492d3562930f29b83858a5ccf25a2c69a9f8da149685aa7c485f63dda2afa689707f58894a556a9b1624e96a9f1a23ecb525a3ec95627b8a79f43ac352d90abe0e34d2d2bc4b4fe4f90d57ac4f7889ec7ba42579214d8495627bb4d3e1365493aa7083cb5ee9f618af0a74bac526ad))))
(br 124
(br 126
(k 7 12 0x9dcac618c624e77130a367c7c5f92b24ec34ce271126e9d82eb2d3b33e9e13a9f2dc5cb3e6613e5fc4c9d8a75568f2b61c849fa6628c9d5b8b92fca367857c6f1164bd3d865793e67c844fc4c5793e67a8e7725)
(br 146
(k 7 11 0x29a5189b2425f8ad2fe274d4eadc428839974d2b5521099bab5462434d4e8a9abead27f4d113a6a7666c313e27c93274af1fe0e13f571fc4e9261ed3f21568af2fc4593a9f5186f1162b4a34ea7e673b1964855e1163eb2d522dd212fd3a256839a28d27546cf)
(k 6 10 0x4ac2434717f3b4989d2bd9e10aa91ee4acda972758707111458cf30dee8490f47c9f23e84b3d1a27c95a0ec333d3aa32420c7216190f48458946368fb1f67b2c235463ed4d23e7db3d3ab7)))
(br 136
(br 103
(k 7 10 0x196b1048b2d632506d4f92b3ed622942fd16a91f64b4d04ab2ca3a78a35f84fb2c35a8e0e24c7b0a72bd62cb12a1ed4ea395cb44ed3e5fbf45785156a95658bf4989f2a4a5254f72fd1608b4f8893d88958d1451d162fd2a25b33449626924a45a95470d)
(br 97
(br 157
(k 6 9 0x1529715a3da945492e2b5074fc4c5492eb114a7d8a54b69e22c4293790a272d4fa1ea314a5181bc7b96d3d2e2b5074fbdc20f0d448775284fa14a55492d434529f52ebf)
(br 148
(k 5 6 0x43c96c4c4967e87ac47da6e2953e22e1ea31124b8fd488569f4459c552bf)
(br 166
(k 7 11 0x4b69ea3256bf0a54b9466d097224368b28589947909ee9f0bf196774891b4945fcacfe41d0aa924a2fd4fad9134842a536bf999334fdee12eb113f4bbdc87a8c7b97ea922646d7e46dee9fb58fc4f91b4b69e8793725a92d3c4bcfd0f5893311b48a0e95d1e4251c2153e34d164bcfe2614e4b9174f4fc4dd4683a7dee10a9713645aa57e63)
(k 5 8 0x12b26f2d26ea794f99845c368f2120e3f52d9fc4c4fe5af71125492ebf))))
(br 91
(k 6 8 0x44c2bd62494fb51a2644e7e7b1160a30d5a889c345f93b51bf45897e51d1b51d35f6892127d89512a9b5a87dd1d4707)
(br 79
(br 157
(k 6 9 0x7d2d4851075a92d928892bdf6a311622d46bf14d968b54ce1a0adadcddf615aa592c844965628d7e568579472583c4c86a0e41d6a1edf6f7)
(k 7 10 0x424fb4cc2b627252423edee3ee2615b1392d343ee6e96a662b67b41e4a4fc968a32fe4b371075f9ee4948b51ccee229f1b20f3322725a698c9b96d83a2641cbf226ad92ca4424fb49895c4d213d92d1fb133dc32d172108b9092b0a384c1e5b5f3192b44c89d4495a427b842cae268ba6884a8d2144e5347))
(k 5 8 0x9515a83c4c3eebe8795ea310d5195abf06d435f625c3b9ee4ab114e3ed095192b25683c255f47)))))
(k 7 11 0x912355e24a8b4eadc4b60e11a714b63620e959c48fcb4f59c895c3c5a9a253c6e9a06b83a34398f69d92a8c2752d4952a41d2d9089d0f5538f55aa4a8d518f54b487d342360f2558b2c16b1f3ec50df707908a91169f5f8a72d4f541d2516a539160e236a2d3e29cb53dc7d46fd)))))))
(br 105
(br 127
(br 104
(k 6 9 0x12e29a9f4292527b1b47aa44f5ea2a64a274b3bd60e3d44bc7c9d7eaac1ed2e4943fc15362773141c4b890a5d563f5371f1564850547d36485059dc94ee29b151368989735c950aad)
(br 124
(k 7 10 0x41cb09365184ea8cee2a4b113a9e93d99aac4e8b94267aa342c941564fcee66908a327c9b172771728592bf4156897e85193eb10da428faab11e4288f3eaa67a0b942cf44b8a94d8589dc854f9f44d9464fa364b112463eca6a227d909fa29afb8a84f52aab1365192a1f53eb108f9e89f2429b3eaa64acb)
(br 139
(k 7 10 0x30d5256a6c4a9fa47d5a3f4c32c50aab1fa162855684a92d58a16369f0339253bd0556534ad08521e6252e0e49507a7a472d5488322688a3e8910e3f8a941896c44fd449a4969158882fab64a7ea14559257d9dd3ea3)
(k 7 10 0x12d12d839972512d13f3d9989eaac4b94a9b32e4b1111b32d3efb08da7d0a26d5ac307755892aad1e518fb1621f55725658770fb1106f4b87d12e6f30d36ad0495227761a8c505567d89b1319da268f37b2d5223c88a4aa33f411e5184b9f55b3b14733929dc1f682534a6c55f62447d92b2d3f21))))
(br 139
(br 131
(k 7 10 0x2a49311f4b55256a6c5490a888930da9513aad09537a142566625485a599e3eab054c450e3ec225566b24cbe0959598cb7a4cb6c44fe0ff2b26c22696ab8fa8c12d7ea74913593623486a728da44c613a4dbf4898b93b90aa35587d8e280a04a92a67d8388ce2f92d35d2cfb51b4526af)
(br 81
(k 7 11 0x16b30d3b10e4490a1acbeab272929fa9d88955c7c999253f43f5123f6672d3487cbf50a11af92946510aad276458a69b48555a26224c5238fa7c6891f214834fabc4ecfe4ed1124d3e09394a7d5e09f88838a7d5f295290d7c824edea7824c6392dbe765be227f1fa494fda48a52b6229f07f0e2934fabe2afb)
(k 7 12 0x45407d1b69a9f58a2711093539561a24092644d3eaf09f42aad122be2a08942aaca72bdf215e9f1166752bf42748555852a5eab30d1610a21516531172f4f838a268908b8895ea50af27c939087f58c55f6ad)))
(br 131
(br 124
(k 7 12 0x4b94647b0c44e7a7e88f92aac4792128f259f88f0ab92cfeca9305c8f69726d622569726a6d5295f4bcc35187da1c9ea1a9330d522670d226b68859e9f4b6a1a5b5099e9b55711126978a327e1b65e935885365e935493327e6d27e5f25699884a666d979bd56cb242496561fad10d1a6a0a93978d114482a7a7d1a24ad3d31a4e46414fd24a8492f48cfb3d03ecd50d0fb3d9192528cfd97d6d56af)
(br 104
(k 7 10 0x9723c47c8f49986a911e47d2e0bea349ab42f9653d52d4782fa8c97a5e3eab0d61c52595897a3c44a8d5628f4d54c294919094663242773dabc4789fd6d2b49897123ada964bcc395a4d5a28e2465e7b153a5a5693578932544bd267a81bea67b2572f8fa5c2f86947a8c4791344abd5705)
(k 7 10 0x7dd4cc3048d6d8705186267250a35c95a58c245cb0cef230499972f92824e1aa310e3fb2cb19192d43492a422166a7d19625f212426f92c1556951364ad090decb10d97bed2625f2b121a092f999bc9ac245893f4ae5e12ecb1c6a67d558ab256898e287048a1c5f428ab0da48a1ce33f6188f222aba1c96a6a47e1b091361972110a4bd1f35559f42fb0e46a9)))
(br 125
(br 124
(k 7 9 0x434a38af21a89a7e77252124ccaf2569386cbc5783eac53e2bc9f3d8c327a4f53f4751827e670d04fa14a3848a9a2cf65f1113f49899c551306d1f6433b4f83ccf427e7b131095167b110a932939425459ec365ecb)
(k 7 10 0x4fc498a72b421e1aa597a2c4fc2f94b2f4993f61aa41ee420fea36194526b15486762c44494aa30cb3686d51a7b35a389dc85ee4a421e1a7ea965e03e9b5621b552851225795229a9d9b562cb0919083ecf50d589ec3d9132c4c62248528ab67e9f))
(br 123
(br 136
(k 7 10 0x3ea26ab30c8f8c39d82265a3e95b1390a7ca6a5a56861cec44cfaab32e7a1f4619b461cfdeaa907d55952f908b2a6765393b0a92b6769f0a94791211ea52b516ab9982df3b51a7d3f1161175b9dcbd870d)
(k 7 10 0x1090b7cee1af909f918f922cab27e57051a2959f23e52b8aa1a3443463e8689f959a45293e68bd60b2f1a23462a8489794e61c3484a7cd182ab42542e47b90a2e5e23e97cad0d55829e2a2c41b656a72a61b2f22a27f3d8992b0a31b6572f86aadf2cb))
(br 124
(br 101
(k 6 9 0x12f10d99a7c14d97c554e536660a71f69a7ea7e8f2b0ab99a2429e461334248b51a1e5e2666d14f3f5586f49437ccc4ac24a70ae9994e50525a39f53f3d)
(k 7 10 0x54956852bc5c95f3d1339784f4d14fc944e88b3469a4c509116b99ecbd0a27c42b455ea314a559464f8a330c9593b4493d2265eab4281f64a9f0ab97b455efd0853e91a11f2b186891565492f51cce1a08b1f54a42cac4cd56897e8a72ac4491aa311a3eabca909f2ae1227cab3e861a8cab5ca167b11))
(br 130
(k 6 7 0x97b2c659861f4ad848951c47d92a7c4fa3e56865c8c32e7b2f538a309127e8badc45870d14e2455e22c9f47c4889f44abd461ec61a2c4088157a7d5ad1)
(k 7 10 0x4f9532b11f4961a10b2f1473dabd1f68a8c2be1aad21224aa683ad367a56a9e1acb1566185295aab12fadb0e1a15a3ea5c6d11252bf4a39861169da966721065a9d224ad4a4ccc34488911f388c322cdb450f6458daa556c353e48c15a97379235391661c355311))))))))
(br 101
(br 124
(br 87
(k 7 9 0x19ea313d3ec8c18ea6235095190913e4d53d319f647070cf458558c75308b67a8e56f7242243539793b2ad4627d574fe46fb018d1a22d5aa73d96e0711f552971ee1f67a8f22556214891164490228d0aad0a39d92531a3424b3da287da833d9089da8f257e9f53f13)
(br 81
(br 123
(k 5 9 0x8b12b53a1245cbca1a564ae12ff023e566d2b612ab1161532b84b3c9988b06344bfe26c3)
(br 135
(k 7 10 0x7733c3c8799786327b2b7f8959e44c6568d67a9c4bd2625e7955bec1fc8f95844cacc633898c8c478fe1fd532b256633cb0c30ccf256256ab25693979b67a1e45592b67aa495868930ea3c90b3d1270556c24568d23f5722b5052f9059790518c7561898a347eaa59e8b)
(k 7 11 0x36b0c9598645d1c2b58657d4b4dd1684a7c998438999b5573d1262ae66ad84cbc29c4fa2c4a90b099e8a722c4590e0a73d42c255b1f1869189bced094f95722351296abc265efb1f62158633cce2632525efb30ccf3c86199e44cdb3d12a47d2f33cf30d23e9291f4be7aad84c1c08d2b646fb8a879234ad9289ea2ac3a58a592b36cf48a887296859eab612ff)))
(br 84
(br 123
(k 6 8 0x9ea3c8aa664cd2e445152670d45b3c4ad3d12a47c366623c9e92e479b6124ac25e5689a233d3eaac0fb3d90a2a15a29b0f9ec4d16c3)
(br 135
(k 7 10 0x12333c868739eaac9893355a462423f67a7f61839ccd9e9b14e848de31889c25568f07d4255627b336783ecf586971622a93d0e30d3f4f2242cf27f3b3389799f0d25f3d84a4c3f420ab67629b134844852baf85f0fe5d9dcf58629a86cbd210c649cf59e8b)
(k 6 9 0x19e932129f1311a509499094fc1c979152670d6785f07d31a7c2fb0c3793e1bd873389a2c618ab30c619569da5e6f0aa3ea7e6627cab27ac30c32ac9e0fb3d8fcce2697)))
(k 7 11 0x1f67a44ccc449099e92b1fa8999aac27eab9e93f46a9c7e94e3e8459f64a4553d8493b037a2e5e9327eab0da424e24f4fa9f99ab461a261bc9f21a959989330c254de2347d3f53f335c89344c5590e43477379091f53f3356c1c12aa189595b3d4e29a22e7682a4d5a1337e8fa890fa849333bab41f67a86a55570f12b1119ea1b3321b13558731134cd168721e8990d99aad5af7))))
(br 134
(br 145
(br 135
(k 7 9 0x24c29cc33f8ad4056a26d5e2d467926a715653b0d2e8119e0794ea4e4a2c50112e4d545505469384899d349f9444091b015a9dc4b88f8496a29c50547094990927aa71464a849a9cf34114649cbcb16783aa5c9f9fd86a9)
(k 7 12 0x67c244993ea9152b5013e672f47c9a4ccf2970fe4a91b0cf47e83093192510e2ac87a0c24cf3ca8c96a122a5093cabc14f3d2b67e4ac1d50993cbc56c7c84a7d4605696e8e8fa02b524aa72a49f57c4c4f8679e6668d856a74498514f89367aa67e1dc630793bcbc8da7d464053f122809dc33e7e9f13e67aa55efb))
(br 130
(k 6 9 0x24c95b3cc3055d4d4e25c18ea67b256cf5a89d61bdc578934e89592a79518a35a89d61c1c5788b1170f14e27586a3116af12a30c7b45ad66246c1ed6a61cf44fab52f13)
(k 7 10 0x459524f55f3f0a9a6837d368e8f8539873f9e8468f61c53f4556a5c2aca92be7e25449aa59efb0c62d4c3938fb0874ed2ec39f8a325e4fa5c9da8f2d0ab4ed2f3f99c1c28c5aa5d0e25c41d6a9511ea9558972445195a8b1161bd22a961851a542668b34aa59ef7)))
(br 84
(br 127
(k 7 11 0x1e52d2769189123d23146cfb18c34ec3c6788f1869b4095654c67d044db0cc62527e9fd3f1b1136186f186a6c4e2a67bdc61a124b53d18653d350733e364f430e9a6d07f51b3e1e2ad4d146cf7bcac1a54e2c42c4e6a714e9b6780fab19e9fa67558630da834f8a70754d94e670b194a9a7f618a0a9c1dc91cf4d6ab0734a87353936cf0fe26d4ec387896a7aa7226ab30def3f)
(br 145
(k 7 11 0x4ac9712e4fabc42461cb54614c5b33cab18d5e1872d908932124a4633ea7c619294fa5c848cf236633eabc46d0936a5aa39ac1c19f3313a569119ecfd264fc33e7b1b4f8849dc5f1867f27d4613acf11390a369f8fe67a7d5efb11e2755e2568f51835cbd2e12ea724a0db5d95a6b094989aa4b5d24a9d2424fe5e58d34928c6908af1e6564bcb19fcf59e24c1d54e49a5c94a7e28d3d959fd870f)
(br 136
(k 7 11 0xfb2ac9f12243d26c308b97956619ee4fc49aac9da7cc37dc549793f898899f4424da9692b3ecbd561f53e1c47d44cf761a5c2a67326c97933a9a5cfa13b999fc15697999f53e42495c3c3b93e90a565353da9ccc4f5f73f498368a6a772d38a444d85d3dd2e7d61c1c9287d484319273f9e858d343ecf6564ac519624f8a34f65690cce0e7b846e7a57a449f06f27c699ea2c9ea4df6cf)
(k 5 7 0xa34ed3307d9292f2c69b2b24a43e7a4f5217ebec27e6646d3328ea64ce4224d3328e5707))))
(br 79
(br 127
(k 5 8 0x30c0ff1b618a594b3fc1c8f8fe6d84842b0c358fe7da4a9d1f692c6e42a3)
(br 125
(k 5 8 0xa30fd2447d88846cfb3d91abc0b799a37233f85887d35c8d5e0da0cb294ec8d4735)
(k 7 11 0xad94c8c2e43eaae660fa4cd214e95b29919214cc90a0ab961a5c88a0a1f6424a46309d8492918cfb3548646af0779292313b29848569126d25a849c4969dd862744ec2446cda4693ac39a92510ac390a8c4254657899a126d2127e8711b46f99a5c7eabe221b4fd25c92a12a32be0a30c3686d1727d24aad4b92557c464313)))
(br 74
(br 149
(k 7 10 0x9199ea72667b8735061e0de84cf437cb626ab0f619f0f499053fc4b8693bc3c7f87787c255633c2ae1f233fd4e9d12f8389d879fe4bc4e915564bc414da91c3c3aa0a91bfc504c621e637fb3d4ea310743c25e1eab9e82872f879eeab8290f918a341c319470f67818cab9e9cc224e70f20af70ee46a8dfeb5)
(k 6 8 0x19ea721e48e0e89aac53956a312383883c944cd2383976ba14488aca589b443d1b9193f3dd1b7f9767ab520e7d8558b55bc1c1756a53c3e461f65d23641e2651c95fe41c83c960a9d))
(k 6 9 0x8aa750f0b5618f73d851a4cb730c7db3d1224c8730c7b1f6cf48c449787d274ad61851cbc7b16a5193acf13a56b0def05))))))
(br 125
(br 81
(br 124
(br 87
(k 6 9 0x49c9ba4f5f113a68933acbc3ac8c4588b499372268ad2c1c55b270d6274ad28dbd3f3b09786992d74979ad3aab13a5692752d458691113a4694a56c962b17)
(br 136
(k 6 10 0x97cf4449a489ae4ad1257fa1e9993d15b51978879ff332a32f3ba2e6725e4f4ad2961e8b15212b2b4bcda1fe634686d29d2f2671505942c955b09)
(br 73
(k 7 11 0x4cd2b0eb27a3a770d1259ca931722e172514ea129f13b83a2e4aeae14a849b4494d29d212ad93afc2b49d899278b8671e54b0f35717252a761a4952b84cbc8485693b4d8a86922d092349d9a92f1e497a2c5c94a9d4261b0f)
(k 7 9 0x10f2661ad33979339cc351521a4689f4ec9443e6a8a90f2b7394be1a254ad15a7907986a9452a764a14a9d43c2769a2764b150693c84f97f254bd4b0da49dca69162b48bac90f494aba4b153488b22e9d5c8879fe0eeab97cf61285))))
(br 139
(br 138
(k 7 11 0x3f44f9253fcec618fd94bd46197e0b29d4f92509d4f87761d341dc7f6193efda484fab5eb27116574ada19fa5345fa57250a5a0986fda494d282fd7a8671fa4695a8b88c3c27e9a30c9f7e8fd2b4ff29aa4d3e221fd4909fa6cddeb1b14d4956212b4d4d2ab21a93235160ba0d689559274168877122444fd449ac56c9ca6a4a56d2c359233fc6d3eaf)
(br 131
(k 4 6 0x4f9264d5ea9dd2c4f89aca5eb1b)
(br 145
(k 4 5 0x34435a7c869eb2729a8895e4a5eb1b)
(br 82
(k 7 9 0x494fd0c66187ec44f52bcae24a7ed2d272906b1fe765786893e36d2d26444af14b36bd43d69693948c327d2752445c468f4d1a2494a0bf4ee30c9f43e763f4ad22d1b8889aa52c343c94a6b2709f94a6b1b7a8449568b126d123692a7d5f5b)
(k 6 9 0x11106d488ad1749f3444be36a59b5eb291275261a2c69f88d1c9395e8da220db4d2b4879494d637117a861c9ca5a4f2f46d118682e8d2559272f24268d05fb5b)))))
(br 145
(k 7 10 0x1e49d53c24eae4ea132f202af13a3fe7a11a7f3de5622224b09499fc889272f86a541e5273dd1b9e87bcad5a2128d9fc848878dcbe1aa91092130d212f597877112ab0f7959ec8aa4d5ed12227a94921b3b0512b527274e883ab26b21a4355b27578d14444d54a689564d652af14d8693d5366af58d8144a99ec847ab441a315a49ea9dcd5ee9f)
(br 127
(k 5 7 0x4948494d8dc4492a9a839254e94d4289546e2321)
(k 7 10 0x25e87a4c97aacc314d8da664cc9346a7c24c97aae7a0dab108643cdac30ad928c3b6c1ca4a95524cc8aa9b1b4fcac55a766193e2ac7ba7c3d836bdd3f3b09dbdd3ec39e84bd164fd14a55689f16e4f9874f17252cbdfb212662bc9f9da36116fd978f746c4593e890f74f9b69a22caf0a6a7cbfa3a5f1b27626b478d86d5165ef75293b4bcaf09f97bde0f0d)))))
(br 87
(br 145
(k 7 12 0x7c8f7688a6a1ab14f5213dd3e0f73ea7e227b24a45d1a4e84867e89a7c27e36d1a691127e33d5268c6e7a8509b24e1a26c938b89b2ad293b929086a24d68324d3e26c9124da2b70869294e2427316c8a85b27b219f9ad26ad)
(br 124
(k 7 11 0x25e92ab6ab20e97b3c97846c5d6e83090d6c9387938c345a52155eb72506b1f64b3d8392719f2f14586a2b175b93b21f2f13d9dc8492afd5a930859e887c34d109d35cf56e21f3b2a65365e496768ba4d5b13)
(br 139
(k 7 10 0x1529b19e8b1123f437a95171311b8a99e2ac35a7c97b3dfa09f7e9232921a7ed6c4f91a58c54102b146b3d6e83086a4b4b4860e19e83a2a812748399e8ac356e1128b13f459ac9c91235c85131a2bf7e88aa7c1c53e68a949b90d89a255a93)
(k 7 12 0x344711a2b711b90bf427e21a56cfe5e9307590adc52aac0bb4390b3d1633c5ad9e9da0c9f91b5891b978fd2b47d10a56a4e42295ef5321a15f3dcf4ad9fc4d3e44c56a4c4550a455faab10a4593d3f68649b3d5311))))
(br 84
(br 86
(k 6 7 0xbf27e22f913e8387f9184f667117ca6cb29251eaa71fd361297ac6c88bdd3ec30f9458fe455071099ebe61e93)
(br 126
(k 7 9 0x43c9f89e99e1e9318624c8db0cfe2ac454d29b2767ab0c52e1e933386927c4293e932949d92f49b3d171704d926619fc1ad266199e7e27ca51219993f97b3d1610ec32ad15136a513d2fd164db3e3711)
(k 7 11 0x1273dc7ba1c3dd0e1ee431cd2aab10f86a4c3dd9e088bdd8735838499868dcd4678f930d3b83c953a15649a5424df29dc944fc675589b678f591c6c33cab24c9fb0e1e27e87be4a1a669fb3d1624697aac9f12f4fb0dee30c8aa46ab1361a516cf8dc467a85)))
(br 90
(br 136
(k 6 10 0x9b0fa7b8ceab2de7a19f1b3de1a9509a921a699e7d0c3368f6679fe361064d586852b490a6a7b7ba7c1ed4e43d6e0d30f07b9fcbd564bd151ed3e2425b8f6a707d42a7d9e8b)
(k 7 9 0xcf1724630d238b845b3e1eb70955593626c4fb0cfe7b88aadc5bb3d173b27a688aca9b1b20ef74f88ab4487a37217f8c31870f13e455371b1154d9564f99e8b8ba1483a3646cf72469b2ada246e1a11b5bd248d963150589fe3645ca62ef5))
(k 7 10 0x2ac3e66691adc06945aadfa5688b8ef0f1138ba2d6f3b05cc5c7b7e886b3cf90953f8954f89f3e57f2713b2dacf8b8b6a13397cc3d6e24287c5c455252c9253ea12f956a4c3f87f3dd3e688a4c945593f21345fe2372117e8d849c54cf45bf425515499870f8b887aac4264aad113458c31171387addf285)))))
(br 97
(br 123
(br 136
(k 7 11 0xbf10a51a0e0a58da8c558969c677079aa7c5583da5c9797ea39d93b2b424636535071379aa9676a34f8ad1124bd4a5fa8d170d07d558f6226ab428898879feb942cf4ad0895fc3546f9123a689710a9f1ea878d91346c89a1d1620c7f25c8718c20e6e89a7c4f9466b1157aa2e761b489a147aa5a869c556a9)
(br 86
(k 6 8 0x11322a969eaa911b4292d4e88793e8551b44428a9969eaff13e688773d51705086ced4609f13f3b98a13134550af9)
(k 7 12 0x4f94d68bfc4b8ab428a96884395616e773522668a153e24438b4446d225aa7e0a25c2acb99ea15f30702fc1d0a7a855cbcee1dc8520220e80ced4b354f87743c2369a8d8771ae769f689fe1219d8693d6369f04894a7797a0e1a4f51229f8dc349d93b48896c6c4b9123f93e458ef3b52b460a22683a1449e1a2fd0f83cedf2a3)))
(br 135
(br 84
(br 136
(k 6 9 0x2c4bf4288d9b5474d095db495bd5254393b0db2b49ab4116bfa4a5e52656fd27e9187d559539d9490da4fd0b099589729e363e5173d)
(k 7 10 0x22697a7afd10e458fea31174ec8b21b2b5192b29651c5dfa28ca9a2ea69134853d9dbe44fe7a4ace6518ff2356a4c4344be1a7111b22e1a1e429d0f1b36d35460a38ac5dfa22b1710e49c8d5af5036a8d33988fd28e2a22e95a2aa37f892ccc495139e8be9324a494f54f6367f91845cf44ee7b073f5f285))
(br 104
(k 6 10 0x11b2ecf50d21a9129486a34fd0beaca87568f926299a2a9dc5d46851055294e22446d1aa541429d1a42c8d46f5)
(br 124
(k 7 9 0xb99ea1442bf4534fd0b942cf657110b97e8fd06545adc3ea62424829f4b240ab526226b727b311135b893a57137ea2d0a9d11749911559210fd86c5e762246911e7ea12850fd3c93744d3a84a4e561132b0d33b0d24f66284a14c64544f6732b16b89a56931264367224d130b93f9272b7ecec5293d44c4516a3)
(k 7 12 0x4bbd42b53a931ea3d5560fd8aa144056e5690d405fb3b4ec5c1ac7f51844e1a95a8d267a9150a395a4c2961a4166214120a8c0d29da6cc6020be692149ba86a6adcad21a53c9b80bf62b3b1314565e8292b17c98a24569fa998fd80a942a3374ae5e4adfaa1c5546f58b91512b3687edc42f9726d5293b292a6aa32b8aa8c8aa4a11e569472b1733b9ec86228b))))
(br 127
(br 141
(k 7 11 0x3d41572b51890cb4b625ca37a8972fc20d6e56cbe2fe4b21242ab45d0a9f0bf3895a13638a447f5181c52f2b888712b448c973fa8dea0fd4b52551c5c175134f97e48cbf51d341f49b20d3e20c92a6cceab42aa4123a6a7d521534dab8bf41442aa5ead1)
(k 7 10 0x13d4864aad0d6b722afd0f9484b154c443b9a23d5138392110b137e82ad0a5493d7ccae221dcd10a99692b7ac1c9692d908f58a88589bf4548a6cacab7cc466697085486664b517a5844e9a83a224452d92cce5625a4b62f3307742aac8bd2c7ea4a88917445ea20e0e24d1b52f3396cad5222a44d15496ae8514d26c4250aab99c45f2a3))
(br 131
(br 81
(br 79
(k 7 10 0x3e44d652829572315a1ad3a2ac6b44e5b3b1264251312246c94d72b11244d0a9585b25a779dc9c48e9a2473594a2e25a42c465626b2d0ca9d135ab9ae762b42e51396a2444a744d4f9849214d65a8555ccc44935389171a3234ecd240445d135b7a8d145d0b1b)
(k 6 8 0x971a32317c137232ae664ed332561b557577c892cac35ced1b1eaab68a3c9d926212969338ba15522244488934cb4f509d9d95795a4c8da15a2bf))
(k 7 10 0x13aab13a828bf88cac4f88f27d6a27d531b11e2572f548a925e47aada244c55a153e27696a7f5b12b49a7c52b460a28e9dcfc979633307d5585aa672b266ab38a7c2fe562668755aa6224ac9dd1c1fb3f9da4c2ad0a26c9eaae222e458c95139dccdf297))
(br 81
(k 7 11 0x10a6d2bf494850d27655a563194b1568545be4164938688722d174ad5224eabc2448c86224b2849a48568cbc2262e11259426221b416e96224f91b5162b612714988714a7c9c446e0a4165a46d2d88a24d2445172be9b9253f696938ad3f6a24e93d84be50a9f126868930e291236896890d2a62256d4b14a44cce2e0e244c4424e8b4255a4ea4df2bf)
(k 7 12 0x2a42256e4355a194a57e8ad1fa6906d5b93f56a4e0a24a16526ad126b72be4ac5c9568517e939fa4efd0677eaa5f210a569573f085266717caa6228b1f28d89f90af97e823cda4288b3e4a93ecfc8910d9788b17751ce2631f27b9fcac54afe2297))))))
(br 137
(br 81
(br 104
(br 139
(k 7 10 0x10509d224857cbf413b4d3e53e99cec3595606d1a512935f89996c56a0a2da4c49ab65366669089b79ad3f2d12321a7ea4af9a5856a1c7ea25571f09f2d82ca24498d28509d7c96e4fd2cd620c7ea2556af)
(br 130
(k 6 10 0x10e5f91b4f89f969a42ad0e2949154cf61fa8b3487ea1c2931b9da7cb71f21212a52c9422ce2ad122fd8f845a447ea257e14b2d3f4ad4fa4c24d5a22c835289f10d269ed221754d3f512af)
(br 124
(k 7 10 0x1acbf2124ed3e224a52757e9313d98a122bf3d3f54d5ba143d842adc9ca4a7e9ecc612356d2d0e49418d0e4fab67643492a74fd0f2ad55c7c24a7ea16be27434a6285a68832147b13a42a4e7610644a7556af)
(k 6 11 0x43cacab00f6ad49d5e120931a4d75749e5a15b2d7ba7c42c3c928f79e82b6e27b2ae5a2ac3c8f72586c7c18c97cad261ee832244e54d449ad3e4ec4e95b2910a631ee42a974d3d89c85da6a2556af))))
(br 124
(br 69
(br 87
(k 5 7 0x10d0795290afd092a9b473889320e7a8d0711d52624a849c53e1c47527c4298e2ead)
(br 73
(k 6 10 0x21a7e9120eab91565f9e93b21c2ad3b45e965f56c7c9391749e6e45e969f22e2249d0e2368eaad93afc4c69a8289cc34fd416a64e4fd9d92b5053b4265f0f)
(k 7 11 0x4f451e1b390591c55b2513343e764ce2efd0ad5584fcac892b4bf8bc44063a3c3672414bf9291751d057e851e4e99c3499cf42ae66fd2fe22494f74cc9890f0f21e7bafe76691494969a564449a447a1eb97e89f2dc54a62ab9e93127a92c255a85)))
(br 132
(k 7 9 0x15e4161e9311f2bd3e13a56c1486c5d274b2469791f2bea615b1f2bcc620a83a74ad4f9ec4bd0e2b53e4bc1b55a4ec15262b48523446a7d5e2bf3d88cac54d0a4be222561a2a686a0b3913f254e9110ea36a4c9ea155aab)
(k 7 12 0x2dc43a7c6308f3fcc62753f3b111869fa0d29f4eaac4ad1f558bf47cc6578694e863338bf2bc4ea7cc32521a505fa2755a52d7e4945f93efd9589595afd429510677ecce762fc4366667888a4c342da5b9c9397ea4b4b8f8830fd449ac4698d5f170b14988f95e633d887a4c46abe56a7)))
(br 139
(br 69
(k 6 9 0xad0348ca8549c9c9589f5697e6d21a2bc4995e572a2a4a82697ea62156af29249d4b82a1a6910a25b2736a7e9a892ee06d498d29fa588913ead8f91f52d5ea5)
(k 7 11 0x52a3c979117fa2414a44cb50d22afc3fc8f2fc1ac5fa4c8a46d2e5b071fa3fc52a3e562957e21c935682ac93a5cb60ea929a8489da75fa4c47ea943894a36d350796842bf44e60a4ed1f7ea4a9d424498ad2d89315a5b3684b13944c14d229b6f35cb696444a88849c4889b6b72d9385b21483276558451849ca0f4b35a255e9f))
(br 134
(k 6 9 0x958af5a857cacad84cbc4ed2d2beb6a388fa7d5b2507b458892bd1f5a84f94aad2fe4b052762fe4a4ad4e2c425489558f64fc7d6a5054d0ad8fa951711)
(k 7 11 0x494329ec892224596a4461292964459117f9115a90527282cb4969079ec46126d1fe459055a825d0aff92d24495054e892a4c851168d8bf41e13119e87b94f2313f053fe5a95212212ad9289f9689f1a4a509f9ec262214d96a9dfea90ab548ab156a51ed163f47e86d4ee5b334953e15eb5919110f6b52562c4855aaa42156a92a7dff21)))))
(br 87
(k 7 13 0x504514fa4289d20e7d5a9fa13d3ec45073f52590a7c425258392d2567d3f622a908f2256a9188b2d6230d0a5226225ba0e1022153e897ec5caba428689d5b8988fa1f6133d8384793e4ec1c4793abf035a148f3ecf64a0a725113170ae27a2c49444c5cd64ac6322d266f09f3e97e2262f1f7ebe42d69a4ea5a5b81f5130513af907b3e4fa45cf944c7dfad1)
(br 75
(br 136
(k 7 10 0x1ec2c48b54e7a0f642cf43594e99cb6569507b24d170d08f9592b4fe0ea912a448fa28b0d13d4352d99a247d568fd424909f50a9f084a155a1b4f706d56cce1a266849b4215167d9e83189e4fa7e5ad5f45ccdfaf9)
(k 7 10 0x4fa7f23256ff07d2260a1f4d1225f21239f8b548ea64fb440ea3ecf4b6f956c7c7c83463ef97e89188b4ce5ed112327a8fd4e7e504506a68b2a70987899a126d06f99a1e8b97be55a9313e141496429f7f90911684845cc47d4267aad20e27d5b2509f9286d13c630532a8fa9f998930e23e9131f45bf5f285))
(br 90
(k 6 9 0x6722cf703460a8b225fa1a29d27c8ba2d5b1f1ee4f44fc852b7fa2e851072b53e0739fa1a9515a42a7e360f644c35ee25f2b0d27b2251711)
(k 7 13 0x4b407d8fbe516102f90692fdf28b07d8f926d133bf4498e63e48945adc2253e204689f28b93e5b13949444d0df28b8f8733441f61e810da114597ca2d26ad1fe8b8ad1ee1f61e41d3f0e69f22e6643e133d1172513e45bf5f28521a969165fa7a8d88b2fc1f5f33d8884ec944951e1233e6af254292688d343e50a88cf4214e6445ef2d8388523cf91417c9118d99c8883ea14937c9cc23e817ca2dfaa9)))))
(br 85
(br 141
(br 127
(k 7 15 0x42a7496a7a3e93a5196a06d1f62242cf43d8733ecb44950a9d07388ad4a3958852d427491cb4d2a38ba5424a734292b121429cd6a3d4958a6854b8989ea892144950b2112a225722164b2b51a7c20a27e7af55a8ad3f49ebd52ed11eaa6a5a0c6399f4a4a4a9b12b439c447cce837e83ecb5111fa3e96a4f5a2f547892cf4a69b4cf24a1073f9e8877ead50a0f54b51e41c5c3d62e95ad546a9)
(br 123
(k 6 8 0x1c53f070a780c84538434d27aa8d160d2acc3457cac86bd56b050a77a8318714fad44499e52a2e1b11)
(br 131
(k 7 10 0x28c4fabc2bc4aa8e4a25451a7d6a2bc24aafa9a5c0d32d4a8f544a8da3051ea2a43db455e14147b449711e67aa42c55223da2af318d10d14b8d11a26951cb48512e34546f50fa86a420e26b28da2af4fc8c58867aa4b5a093345485162112d108f91a56824fcb44793ef55189f1124fa8d5f17)
(k 7 11 0x3f4a1aa70527a08f95ad52a3d53d3f553111fa9da22262a6aa5ea57c5c43467cad6a16b115484acd297a944acf552c4490a1a95b3d1612a5289aa7af544c15a226af508f21d4a444af3d512444af67cac4c512444af5290d67d062ea315e10a9d4f52a4953d5493d27aaf688a3031d6d1eaf8689a87da6a1a9eaa49eb45eb23))))
(br 123
(k 6 11 0x5493e2a656b52627ca570904acae13390b582a124f5f2ad0a98fc442766a7c84f8b6cd53d7ca5caf13e3891e4d682a93e83acb410aa925cfa4ecd6124153d27b2109a1b47d47cd56b07)
(br 135
(br 81
(k 7 11 0x4494a6124a790d24954a9d15a4ec2447a124ead44362e2748fa1aad84be44ee2e4241a4ee9d5aa54292aba3f2529897a4b0d84aa43d4693ca1250d394967a1c4871e4898688f9e55a22e8091fa19dd3ad1)
(k 7 10 0x7ab44950e64d449d353d42824e4a792230947aa42a495438ee434d127a82be468886a0b497c9cd5a1dc45cd29511f439263bbe47c9cd6e9d1057c9113d65e424f51527cc451e1f41f67af9428d120a3e9a253be55a971263e41ad3a33cfaa94293d08149ab67d0b11e64b0d47845d130d1013ba756eaf))
(br 131
(br 87
(k 6 9 0xa9434f90b538b44549f286ac4869f2225a2a31a22f973211a23b8388facf4fc9c479171f5f21f5172d5020f2348fa2ea3d5225aa31469315b868fa56cba8f275a21123eb453f4b)
(br 81
(k 7 11 0x23c8fc5c3d51f090774486947b4424a79479a211735ced2d4a94724cee3712d2153e3b8f54b51e22e8f25e7f9dc6e4bcff10d848d196a7d2f3313a86a5a0f2a92572d9289d5a847e62349ea791352fa4a9d05f3d85f33cd20e234a553f2d6884ecd52d04aa3cea4c535504be92c3613571a22d50925ad14789511247b459e42496b453f27)
(k 5 8 0x5f33c68a7c498848849de832f2427cbfc8492f2565a1c55a42a7e6697)))
(k 5 5 0x1157c91f68ab46792f8f892be6ae24af945e66a3)))))
(br 139
(br 122
(k 7 10 0xa731a3429d1a6d4542a75b5ba24a514a3496223c7f29c1fe4687d4cb13187f4bd0f22c3894d36ad4a9a468a91548d4d36a9d0ea911a135878fe8d5bb441b60245499c8c919fe921fd5b10a46c060e9f)
(br 87
(k 5 7 0x26aa5112434895289b46b3c4891218d4ad10d6053a0c8cfe9f)
(k 7 11 0x13167c95153fc8abf441e4a2349f11b078a848a7dfa2630d0fda0c0420e6226cbf92bfc4c435abb25808cf338d12a4ff0734ceca793e54646294cf9592314ea917e428b69f988b11228d071989229f087548a52dd2a46899959ad9c53e5b13ba584393ea92d97e4cc59d7f92d1c20b77b0891ac8b0d66835b919a60f2d29a5352d152fd52a2a67a1b11)))
(br 127
(k 6 9 0x91a632d4f4b524a14e5ac7d119ea5b2b0a6a0a9696d724b64a10ab590a7c4c52b5a843d4c8f98c4b93d12f2d67cad4ea9)
(br 103
(k 7 9 0x4442bd2252c3c88834c151195a5495a0241492c845aa1292cd60e9f0fd8f93d4b6464ae22a914a29cb522cd21524953b4f9a4af918b50b252a2e230d0b657a1e25a4698c4f52d4295f530d25790742a7e460b71f092a54a5969a429512134fd48abe0ad1)
(k 7 10 0x21e47c8b4bd0f54a1cb729a4d4f5436769f05797e6905d1b69af56887acbd0e41c8b0913db456e294b512a435224b50d5295ad115e348f55a8579eb5312a449233b68c1d3f0510f0693d61eb52227aa1ea75492f105a98f7214c6af08957a1eb76884954a6142494ad44b4d22255e29b5b7a8564f5add350ad126a4d56a40480cec2e95b0568bdd3f23))))))))))))
(br 122
(br 129
(br 103
(br 101
(k 7 11 0x47459e5b234689294e8d58a8c21cb110f318398e236c764e9553946c104f9632d9187b963358e81fd3e24b2948ac44fc14fa14658c7458829e4f31205472346abc2c64a4ac4e61a25e9b2782893a047d234fd948af16282c9c5892ab7918b70a3a1a247d434609ee9f9b418d3fa18b7588b749c25e7f4394a563ab5)
(br 81
(br 126
(k 7 9 0x22e7296c7c0b54188b5fd4c2d4d640d2e3f2905ab4453982459b6b61b4d116b5d0d196a1e6ba58c12bab32d45b96ad19dc744286d449264690216cb3296ba8c12d6ba40a0e761132d13f3526b5d106a58899aa52814593525214abf96a6b5b0b594a6a294b396d2c8e93e4051a5acecd717)
(br 91
(k 7 9 0x21445e1296a348b86d34468a565a22481255833b105939294163e0b59392d8fc16b620a4b652254d18ec7c8ec3e96204b5346767b2524c62e4151d47c09e89a6c5eb647d1722e8eafc8ec3e8645d0f9d894c5c82a3a94c7e968b)
(br 70
(k 6 10 0x20c40a9c1a24d23f29aca86225514a65ab30a5c7e524a55e84ad494a12588a5a043da0d5e1ecd11512d8f73112945a04969ad672513b598a5a765a96c5aa569d9ed0222f4b4ec8ba12b12d4d707)
(k 7 9 0xa718289182950c14484ad4e45b052b3519a2526d08b92b351d5f90922c45d0d6a5043dcd4b50daa51254d59a868631e4a58ea55827108eb44879068b52845afd2a2868b4256a2c4b509966ca44b53535c5e0e424a1abc3454a4ac743454a4acb44c92d22d294ab364a7f))))
(k 7 11 0x16645a54bf15ecd13b1ec955987bacd6a123231237ba4c46acd5f07019d2aa710d1179a9438e9b4e2a5498cd4742256b050cd5390552cd40ea3da554e50d6a7145b044a56a29c8e87b53ad696116a713545a52af252b36684ba957efd0af51e468b8955987da54af2763d93148df6cd498a72fc112a75ac141c4834c83491b171225ac9494bf54ecd21e4a5174359a404669434e63b295aa5516b7)))
(br 123
(br 127
(k 6 8 0x11a4a4459a739569831f1a647d4628d2b0c2d360898aa428c8b54cad971d186a68a7cc63a264a70fec396846a5ca923ac114e2fd86a3a883dacc23532225295aa8e871b)
(br 145
(k 7 8 0x8d2cc528fb46abca489f1467b938c327da6ad07b698d38f8a3578c32d480c7469b353ec10fb519662cca0a8e3e2a4b512dafceccd4f87da4ca487d3366a7b57c1c8ea5a14d94ad4fb938cd9a87d881524f72714e7dcd55f1b)
(k 7 10 0x2b4fea30849ec3d9fcd3569829311f16a424b53dc9d8209551cd5278da7c0bf51cd636c307b4acfb6088b3eca315b3da5649df6c124ea88999a9f62d4fba3c6d3e1a649ab457cfe4f8935fa8c17e809529f5189f2fc5fa8d26c19d89fb4c17cbf9da8caf93e2a4abb4e7e1525f126449c5019db04378971bebe16a9712ea99fb2c08d53cc45fced524c55b9ac6d871d)))
(br 128
(br 139
(br 81
(k 7 11 0x2cc22d134d1163594e52e46254cd15ea8a968d599271874b1875152c949a93617f519d9254d697070b1a699a2d49529e3ac10c35282249f35986a53c91d26d5e0d661a94a086b468aeb34591d4d582fd0af2ff061fa9f35894bf51d3f94f19a5351a7ecdd4f1b)
(k 7 11 0xb32fc4697eaf2d44da9a13659aa63a14e7f2d5331b15e5a85fd35520feb32d4af4685a9627d16a8d4d8469629b66c1c2ccc3548618e653aa429e36b543859aa46395e8da957e2cd9afd02365b59a34bf255522c56a11b4692ab322c4688915e8158a6d9ab70fd3352633516335360a57ea2c58a6c9e0cd5b9864fa2c21f3558a6cca1fa66a2c4a99a9b23a7ec6d4ec1))
(br 145
(br 102
(k 6 9 0x13e27caf2c494ad5370704fc6e4ea308714e9527d3614e9f69b042253e27ca35991b5387f29cb54a824d024ac24a72d536b7)
(k 7 11 0x2bc5395ed30fe41d26a91662ccb7698b31f46d2958246d0721ec1548609976d5aa1c34e0e34d3241c4fc6d6a34d354b4599364994f1d27d820f68d9fcc10b33faa4b55ba54234af2d459a160e13ea916a2bd0f3ea6d822a45495e4956a9b27d9646ccb23a42b04af15e9f93b8ead56eb106da68a5abc94a4b0921257d351a1273cd3d1f8e89f068d6d5f0724e9ad3c54c7e5aa3))
(k 7 12 0x14310efd1462fdfa27e7b24a9b1468b60869cfe366591b18258b2e8e9f1327e89facc9f5a89327d8227d4616aa30de4fb05621fd1b28c998d649b057f3b09f608b18d99614afd30451962cb2631b1625fcee9ec3162518a321c3f9465fa650a28c60ac56a2ccd32869da8c8da7eb511f16b3f43abe9db052ab7)))
(br 88
(br 148
(br 86
(k 6 9 0x7f0fe930919fc919e69220e3d9fd029b04a9fc24e467fa3566095afa36a1bfd369713b1ecfe3fd1a1fd86c70ff4d92d424790f6839662248a45cb3513f95f47ca1bfd1aa3)
(k 7 10 0x9f19a7f24aaf05abfe8615e8d2928bb360e45c5d2bc9fa691d07b5791b7fa343fcf623566cd92a8c09b2ea059a204892cc518ff07468b54a8950b53d83f964a359a3448902cd928a92bc2929b8b8819294ecd15240912b5a6adc07f4aad56e25483a34920b54ac743fd6683a364a0fb2328c91aa42be465bad69acb))
(br 143
(k 7 11 0x89212b322e8e89582ab47fc6c296a3968518ad4dcb62f0721a45d05968cd415179a83ea2ea9087919fea1a6c2d90a5aade3ac10c15b8c11ec2142da558228c914fd66b7828a31825190559adc499466b04acb48d2b56e7b0ad334c62b4b73a8cd079b0d2d0e4fd3582a6e461ed1b28c528f29b7f893152a320e2cd466b16a2455e568b5608b3304a551a6e2f25)
(br 163
(k 7 9 0x7f54acc1ee5a4d42bcd72d8bc1c4991b24d2e4758ead12627c93187353182dcb43e8ab9bd2b1d54b048d866cd42dcb62e25a9f11b2d61b3f2be46304af2d45a95f438eadc1fc5aabc3f95f2d9184fabcb582895304a91125aabe3acb)
(k 7 11 0xc3186ad32c26ccb928bf07d5fa1c499366f24a9f9d8549366f61b046584994653536c132e1e28d0710ecb3f896c1c4aa4a49c9b66b04cb4fc8c1434db063a28c3e843c7536c192bfc8e8476869b6089aa9a9b0a34dcb60f17))))
(br 83
(br 148
(br 126
(k 5 6 0xff152c31022cd5269a1c8f8812ce2e4dd4b7fa8c1b459d263611ab32248da7e2ecd)
(k 7 11 0x2550549c27ec38db4ccd1574da0a668cd2374723717152c3a89050f6cd9388fc8c66a7c82b0da6ad0c66195e2724b66b238f89c92a54d45fea31a65a86d2d60a07b4dad41b53e4686d8eb4d2a46c8ea5b1f296ff519491b41ed2b250da4a8b31b51a3d8914fc6d9ab709f5682dd2b3f8e85ba54872bc9f918b5137a8a8dfecb))
(br 143
(k 7 12 0x18251a1c1834b43adc5b8ad136c134c1d47b26d2ab7a587521c6083ad2e5ab751935087b2c959b2316e2dc4aa6d82305fa2b4c12dc43bf6962a4b7544acbf5462832566bfca894616a9528d6e2a335668968898ed2ca5a8c136899ab35fb17066a6d3e1ed6e13f4754c5ad6f358d92734c1d67eb74d48e8c15b946529531471756d464b05)
(k 6 9 0x608c165a7c4c8ad196c14390f51b0c52ccd569461ac43a6c9f6089aa1d972305469aa38ea4a10e51c75faff0a366822d82cd16660a8dfb17)))
(br 143
(br 73
(k 7 12 0x99609fb471464a4146d1949334b4a97eb71825b883abc69ab44392a4955269b043052ab7a58c10c154884982955bd2d4610e255336516e51ca59b2309b839827e8c11823f58e9f5f83053e16e9b91c941233544bf59a4948ea0e1471d7ea26971711d608c12b6ca474c10f6ad44812ac18e8952b4f6b7040a6d5e5689b9f8c12bc7b15e56b4c2b4f68eade972316e28ea62dca3a8a7e4b05)
(k 7 11 0x4b6be7ea8c6f166344b551a1c26ca38ea0e28dfb170fd2d47eb0546ff05065aff4a51d45d460ce96a6cff45d1d25a8eca52ab716e4f84ccc52983827d5a7eca5fe1464dc1c22c9b9abf62ecd16a166519163dab48e9362b4f6b7a195325aff26a96ade3705))
(k 7 12 0x5795269c74cd04694b1792a8c8297e579a649d46246334f67f28c338f73f19a51c5e4a0a3a0c5e86ad1460dad328e3a24aa9112a346869a54495a7052fd5a45c1948d27e2f4d13f9189f8bc959ab7054cfd0e5197e334731f69f0af5182f95f5b66a262efd0d331d2a2b456a7c7d95aaf518a32457f07)))))))
(br 125
(br 103
(br 87
(k 7 11 0x4696ecd09924ce24696e54ca8c3dfb2f0fa2c49341d1a15192a4d9a2a294cbdfa811062648d9192f09bab8c132e7f234091716e7ecbd170d22295a468b8fd1ec88a1a24c837ecbccb9f883a23357ba7c87848dee979c60e16b2f5b88ecbdfad1)
(k 6 11 0x10d4aa6c60ac458996b507ea958222efd50d6a2ac86b0445511a19fab599a2c1629b24d8212625536c186812b434bce6ab1fa6084a98d6e8b16e11d4aadd82938b84aaada30f1115598227d6af7))
(br 123
(br 145
(k 5 7 0x8e91aa39aa7c50e2a27b079a830e7b119faa4264a35484fa8d6a14d849f55ed1)
(br 136
(k 7 11 0x97a375311aa30a352b4cae851ac63a4cc30c51a36a224c75aecbe0e11a56a4c2b65220c9334e5e9f27a94b0e7ea90549a6a513ec19982fe8e4f987358d8af0a3afa34294c199848a4cc39faa427a4ee7e9321c75548ad3053ed397c34187371573326a549a73b8e82da8f998ada988d13769ab6769f266ab15a46b0e52c7)
(k 6 11 0x8d9961631b52aa52b182c7044ced461269924eb511aa309952aa456b4e5e186a349c6189952aa63634c5796a2346d549a73165897a4c8db0c4f9694e527271266194d4f89f146939db4d830d)))
(br 88
(br 99
(k 6 8 0x12b1d45423ca35288d2b62b2513392828d1a1fd5b158bc1c23d0f619fe23c23c9f92a0c479464749397507158bb044fd0a45c5394ac33f91722ea314653b0d1a20c8f14aa310661b055311)
(br 84
(k 7 11 0x45424c8c86ac30716a52857c8cfa2bd1b250af83a2a2bd4b110c3469150af83c4457a37239e90f22aaf18655c6e3a8510924661c6cfe4544562e8357adc9fa364a55e15e8d2229acf488c360e3fd0d8ab2c4348d8a88543418d1e8d83886c6d4aa30fe9983ac467a2468bd261a5849dcacacac2a8c5e3ac1)
(k 7 11 0xb514e49936c116a5b849a362aaf16a568851741fc9b60ab48d8aa8c45d4622ea30a3468af5bad69a5692328f17608609cc608c15b9967f11591abc49cabc8e2a99a8cef0d13655996107175b8731111265bc8e1a2469b24e2e7f60a5411f17939276088b9178d94d43666c13f81f56a9b236146468b9fcb75793510ab508bc364ea511793ab5469f)))
(br 83
(br 139
(k 6 10 0x11b4fd2311b4391b4aad497abc7eb1c46cda2371d2b44bcc336d3440bf51291a8c61861c6d0e44491c6d2a10ca090e469863fcaf91a6c61b1c498812a48d61d2d4715)
(br 99
(k 5 6 0x1faab21ec327a43d5627f3d61c44254cd5698215294cac31ccd46ff)
(br 134
(k 7 10 0x4fc60b4c9f9a72b13fa9946618c37e9a71b13e224a53065f3311b5a95e518499867d25582254c169844cbcab14d2648b97869cbd3ec199c742a67e2a53f8d89928ccb12f33adcc116a60a7e4e2549fc6caf23693a8e2a2d4c128c3fb366723)
(k 6 9 0x4445591e1cd233dad4919fe49b049193d4a551305fea334c46cc6424e64f582445a69f12f4f62227b1b0a8c6e571d9892527b11475822372913f88cf64611a2b586ff27b230ad28d8691cae2aa9))))
(br 138
(br 73
(k 7 10 0x13d08523d5227d4628d2b2b127549a657937518c14a9a31d24e2b43faa67e49d4657c8c9f8792561e0fe87a543f64e2b61ebf608bf57856964458d157a1421895234b21cc5ba250b0f15a3f8c3475525b9fa46d2d4717)
(br 63
(k 7 12 0x28c955b9fad10a34f93761cac6189f30e561a64fcec54b0d8f1113e6189541cc128650cd34aab58e2dda2ff0c12bc8da8c51ade1a0ad4da1c32d3e61cf4a354c8c5b8bf3191d48d3616e954194b2fd862b4c110ab71829f14323541c1a7616a43214c6305870f16e43937254c62151a246854f9434dc44d6d871b08d5b90e21e7617ca6cdd2561d2d4717)
(k 7 12 0xc33fc2dd87170875a93e13f235787ead5573d10f11aff5a89f5688b1112b686c755917117a1a2cd35ba542565612ab73f5a225450d5661b1e2250e464eca4d0c69ccdfe21a7ed045bab71d16ec310a6095a46c43caf8ed0ce2474954d8ad2bd1a25295d255b0c7370834f95f837e95c4688ea548d5b92b4ec5b93f377e9ae2ea3)))
(k 5 6 0xaf34c51c2414aa9698af1fa1b67aa99fc441fa792fd5e534fd2b42dcfd44d2d4717))))))
(br 123
(br 105
(br 136
(k 7 11 0x9db04ab1862b456a24a5558ab08961a941969327e6661ab6770d0cb9f88bae94e8493b618931866b22c1c5493eaac5686f23d56cb99aa4116ff1fe4faae6691acc5689794d4a666ad458850b345ab5562a4a511626f2f61ab676c7)
(br 145
(k 6 9 0xa32b44250560a9c1d4cd97aac559154255a2033b33453a2a84cad829f01d6132b5688ec0515257096086b30cab83aa44f8be212c141d9ab320e51966d1)
(k 7 12 0xab27c55a761829f14e3e895335825e54f56cbe570d0995589f296a721a63ab422c994252a53aae5f1f1a200f73b4a516ada18c12b65ec73462aff0ff2770d0a586a572f51897a2a4cdfec7055a9e2b2b12f2733b30c355a18625ec354966186a92b449a9497a9d8f4b14d4f882a9c9997cac5694613ead3085295b0d405273b608ab156266932ad5b0d25e2147d559fea92cd971d)))
(br 101
(br 84
(k 7 10 0x4cd3b14699cbc9dc3c598b38787d2d61a95aac8da5e8a88d1fd3f23699cbe1a4cd3b52c60967352773f87b0c4265e22e760df5f43c8ecfc60cbe662d53b25e13d2e59ccd5622c1b5264cab4538fe29d2e459f45467e9a92929c8dc56928d61c444b5298d82362a8e98c1fd16c39f93d14e5ad342ad672d4a42369b0f16651c7656ff)
(k 7 10 0xe6ab12624d6253b0431ad449d1d5586d305fe23ab567a8c25e6625ccf1473b8e8a7122ab2bc0cf3fa5582b19a85383eb05624bc7f56a4c2791e57aac25556579621473b4cd6acf93c3420257e23333f95611d87a3457d114a6668d9fd861327d2549591112b1d93ad495a3a8d67846c6c2ae3a1ec8d87cadfeb3))
(br 97
(br 84
(k 7 11 0x20220299ad8ff405831d1354c859cf41f69238ca5161c4a52147f9627d55c448793f4365e22c4fea25465e4fe524fd498a9ae233b04250f9aa644567e1b47d9ab05111a20da3ea7d0f9ac1cd620f3555c8c10b3388a52215fe1d50f27c98a7a4550aff6889d9fcb10ff11868c11c4b141d0f14d428609f471214ff1108d8889987a9e6b1b)
(k 7 10 0xc760c75114ec4295a68c6c889825685283fcec8b56c458e11b3898e1c546a568d0c50e228384bc6e9228e1a46ca36893b23aad41c5994925f439dc458e8d15643c5988d4fc8e0e2ac4fcee222cc41a647110f1fda27b166a78d852c458e344bf17e44844c6cfe21ad131c16e768da7ce2a510f6393e48d1b53a354607f8dacc46d23599f420f3b1071b4fa958335))
(br 89
(br 141
(k 7 10 0x7f5a9a3270834ccd4938af2166a5fd4c5aa6a23a9954aac68899214c117ccd9a8a1a6a7b579314f543132539a33587c8c518d14285392a6d1f582292a31a28546852b4468a368647494a5460a9c6095a42d244693d4cb4552ff)
(k 7 13 0x2ad1514e9c89583a870509583b3c475529ca86ff0f65262233c548c141e6a6b07faa582518cf3fe8683cac9a952abb3828c952b56a7b0851f52e519833520e4c95a149256872b5181a2a1d6d466314687202993da3421e0e41d4d9590755aa61e07f14e8da49ec558950feb53dc1c2127b93ab493895112a79ab059b23))
(k 7 12 0xa1bfc0b522cf68d97c340bea797a4614e977faa47fa1a2fe6a2b5162a44acd5322572721aa95aa7c2be462a4868c63fc153ed120a1b4538e2254a720e229128c51906b58683890628d2a9919aa712e27e233309983828d333b058a1453a64c6cd4fc8e6a2028793d95a642bd2f27c4acad325a8af25e4f9acb127b2b3ec1d1107120c954c852c45079987f9f48e9c43fe3a95958b104d4894b1186c6d52ab)))))
(br 127
(br 105
(k 7 13 0x4441f67655d747e96627a955bb444f49e9164f491a8622e764ec8b99a8c4951a95a49fd6620e95294ad2969d89da8c9512b2f459861869b14656a2c5694628e92ab99a258e16e9568c543593348c428c12159b1b07f4cd0a4f4cd469523048391d8d9ac8b4a88d9ad333f5984cd5624b5330d53071258f8a9254a399b058e10746cd69911b41d2aab20e23d0746cd6a908dcf51a1ac4f6367f4aadda301)
(br 101
(k 7 11 0x9eb0c2648b35c0443d8619c7f91a9c1cd6a53894a3586b12864953b1821e547238784f91a619fc2a48d61c04468a34aa9c25253a354654ac63611646d4e2467f67a5410a7f4a87f29d533d09da3552b19facc12ab53f44aaa63611a952a61e2cca923729518b51fc949563faa50f1074a552a3588235670f15187a8d9f2b)
(br 97
(br 88
(k 6 8 0x4db04305362670746a8c1fd364bacc29cb38d9822cd0a26c96a3a9e88d94cad46a92862155225e45e4a8892d83cad1ac7)
(k 7 11 0x4bc234b78ba8c5485baa67a099bf543a4a6f4b519fc608a915246e0ac10892963a50cda46d4b46a8e2e10f46d325baa5a228c458a54db058f0112b13d7ec6d05688b36084ccbc4be5643e960b77b292a5a7afd8d9e5524bc97b043d8ad3065f2b6392b1fb4b11b1b11a2968d95aa45246b46845e5a8d95b1d46a7))
(br 89
(br 141
(br 88
(k 6 8 0x7d3fb0425a8bd251aa312e28d3b45d1a12951c9451c5cff4325211aa38b8a4b354eb725a214de16e8d53887304faa9)
(br 83
(k 6 9 0xcd087c5d5346a8c3e9534ab0423a956089ead4a991f31a3546a914627a4f6a67f2a68b28d2a22c892449fa359ab708d99a7e52546494a4ca59a27c7b0c64ad3f3da367afd)
(k 7 10 0x5496b3d1062348ba1692a303da2e922362e952b63f505335064f47f2344456a519174298351116b74aa244684ca1451a5445d468d5b953234a30b728ea73d5489904fa14999ea6c51add122dc2556a16a68cf5528520a4b52ac105d45899d448e91b438ba8cff01)))
(k 7 10 0x13707136c11439fa5c6781ecfe58c555a14ecd5b84ac54a6c05830f092a6e661339da2e8d2a41fe4a4cd01494c24ca6cf24ec9b60a8c31d2a18ec10fd639ec54463cb51a4951154863a3e8d7ea8d4e066c44f70f09b2355187a8d9e21f490de953044cd2b070954d90f4fd1a28c8554c44a19112a307998c12b47b8787b0f68d0ab83982a963852a6ca494996a34a951c95632b))
(k 7 11 0x952a454ac40c6b51b4a8b0425a5d52a70c17eaa252d23236524a49f08329e5a8eaa56253c58a9ea5adca5a77513f448c5a95283254ff438a94d23a4688d9dadc2fea6236762351d99d449986d474565614a9128d3fd0e03170a9518cf878cf1a4b116ea38b8a92c6976887ea9c50d2e54ac451844a7c44c7602414953354e23aa958c5c08f9e9ad525a8951fa974484aadcfd53b4636ab)))))
(br 131
(br 103
(br 101
(k 6 8 0x5aa8c2548d21260cd5461f49191a3ecad5e9f095518992355e146955ac3449d2a213231515a9fcfd12d91a35462d41f66b230a391a355eb3)
(k 7 10 0x254b5869a30f0791175bcb52a4f82dd2b2d68a8c16a4c8fb0f49e1a1f52f68866c9d3eaf10f49c87add9a03c95d1a5b07f1ae5a3ccec5891a3c880a36129b51849451c051a9b5783d92a2559a7f1053364aaf11a57a5a45c4150a5291b2d929511332d4aa8e56b3))
(br 88
(br 101
(k 7 9 0x2d47f03f935919f55e51a7c8790548cfe27d46b321e4d891a54fe57933235462448d204415363f96e955ac348787d424b530e5611ac327c3eaae6627a96cac9691a2bd0f1fd333ecd40ff4d5a89f99c3646a9)
(br 97
(k 6 10 0x28c0b599a6c4b6668d4b91b12f4dccd470d1362352eb3033cf43ec461e43d46a92661f5524ac49cec95c5d1ac7)
(br 89
(k 7 11 0x99a0b0f45c998fa84837b1e2e9518e3e88d1f4ab5487d4a5478283fb1e2f251352de4a334670ce910958695a4345ba35527f1064fa8e2f1b04396f4b5193324e9710a9396ea34f880d2d2703e99a56a1c9f4dccc2dc94a7aa9a7c6cfe1fc43ccc84a5449a3e99c94334c13ec061f23)
(k 6 9 0x21aa92469f0c65b9524d53f1712a494a32d53e19caf152a38b90943d1b11e4fccc3ea1b2716a4b84f9f4b557a6c4b51e12e8f4a94d5a90f11eaf3eaa646ab))))
(br 128
(br 139
(k 6 7 0x14151d2c4d547330ab4797e4bd8ec31fa468b52bcfd559862bc9f11a7e93c50e52336626504fccdfa20d4b46c55471b)
(k 7 12 0xcb0f628c5a8b73daacc368c6c4a9326384aaada261b4c8495e234a3658a324c6b6984f4d70f6184165aa349c59d0951983334f899a3628cb5266cd93a7c66abc504fe498ab5348799c3c28d3e304d33f8a3578a30fa46abc3eb061f3559887aacb51661b5569713e3d8b555abc3691b468b3855d9ce254a945ba5430d1b16e6bb3a365aa31660da96a555647d4657b4da323))
(br 73
(k 7 10 0x105494304fe0dec163a542971f51886c261e1f493b44a95793309b999fc4ac3c93a1ea5abd672309f2fe668782fe7695ccd462942167aa91e494a8d0563b0c5984cd2a7f25f0f548b32a5234152e1fd0d25e94aa49f51b2c21b332673d196a35485494a55cbca363857b443f9524261a254a32dcaf68c7e46344296b725aab68c7e0ad3)
(k 7 12 0x6896f2d5192e2049696ed127d5e2549f12d51b4636ab0b79182ad6b051465ac8c5198f174aacc6898e918415464ab456e2ccc72544b60ad155b4c4cc3fced6626697b0d8e2ac9f4bc4bda6c395852e4a2352a7f0a592a7f4695615e8d0837e96e9f04b56f4b20d1a29e9da0d3e7f51c6c51b0e2f15)))))
(br 101
(br 103
(k 6 9 0x4f48d0639e91aa3146ab2468291ab52c49da662c48d11ab514649cb75a84d8c6a72c5829591c34468fd4749507991a35462543f8a346c8c11a959fc7495c156ab3)
(br 128
(k 5 8 0x8d0c33ecf4a30fa60ac53f0a0cf49ead4548b19a9f4318a32be9a9a835cf4b19fa3646b3)
(br 138
(k 6 8 0x25e9311ac32cc15246d465e11aa961cac25458aa6771d2865383f927432dd662347914e61cac61cfd522545354e5ac9c57ade1b23)
(k 7 10 0x55a548d2a6572f0b5304fa0c6b50c6c12dd2a0c64a91b352dd664752f27eb70fa584eac354c8c8e851c758627e60c365e4fc95186a9156b391ccc0ff3d6085356a99c8c30d364992ac18683eb0c434a230c5a986513067b23548ab12647552c307d9e87d8283e986a928e3b3b12a498c35494624cab99c8d66b1))))
(br 97
(br 128
(k 6 8 0x1465b87d608c1598a324a9eaa5a32311b304da304fa24a8dad49d853c9636a3468234b5a4ccd35495fb17)
(br 138
(br 145
(k 6 9 0x30426d822dd4349547170569fd6a24c568850f2ada4a6ca760accd116e6093d28cc14d89f9835924d5a52c1d4794dab54ea9)
(k 7 10 0xaeb1cd10499525897f49598ab2933b638449fa5454d46b1c214a39ea5ea995c44889827e9430a3acbf6923054e047946fd99d244d8b72a4a8a8cd622ca9498a3305113fcde763f4458fe24c54a9c8b97ab45aa3c439163fb047e853aa4d13c89b0be49ab4894590d3f4ad60a8e5717))
(k 7 9 0x2a48d1466092f54c6c519822dd1b3047d54c8c688ad6386723697a6448e5ead548c7136a921c47a5e6b60860aa4d131c9191260c5c48e1a638c12262ead51ccc494b79198214e26cfac15984ee228d63821567113044d8fa26c7d928b73054f23548a32369709b8bb0429d82b3045d4d95c451ac716651819d367d60aa666b1)))
(br 89
(br 145
(br 103
(k 5 7 0x26c991092bd361ac49536af4251aa30a5a361212a5399c5953653cfc46c259ab7)
(br 128
(k 6 8 0x15e7b234548d146a869aa8c0f67fa1c6c50d2626ca92c50e4f5490fb353db043467a4a93d236a34688927e8d08a53a559ab7)
(br 138
(k 6 9 0x93254b115e7b10e29d1721cf214e7b2355ea311a24e4a2c47b24cc209b4389b3dcfcaf5aab492a2e1367b14e875a84d9ec92a1c935686314e8745d2ac114e6894606b53a5582b7)
(k 7 9 0x111304b72224d07f099a099d82950792567a8299b252728896e30511146994aa2410f1b60946264c110ea31124699ab78f8c128c3066a2bd1a7b26b1b19a2a44491acd8d83587b2da5582b79ea9c608932a50a3056e19c2a50b1b126c13e83eb046698223636b75384ab04a0c2488a9c4396e9ac963e14e8b89b43b0443a8c5588510b3543c6e66b1))))
(k 7 11 0x4aa24a72c43da4c255121ed4e2147b2a562ab0254a79ec463e27b4358c1453a122c64a504b1264a316a3e83fcf59a7b88b3c4999e334c10fead5885790f1512529cc6b124acf51c5c8088eaa56253827e953367aa740453c456e12a10e3792b1199ac5019d95311b593348e8c10a731a8e6ab14062f1b))
(br 85
(k 7 12 0x345114751705bcf6a621b2f45e66a71174d89aa86974a952b14043893d3349922aad4d8669465bb3d1505064a9566c04266b5479466695ab18b89909967a2a710cf4ca6d1b13d3354e2559eb78688d90125ecf57a644499ea309ea9ccf272895aadda24f49e93d979ac4792520299529094aa4c23d6a3eac55323)
(k 6 9 0x10d344548a99e962809013dcbc2a56280c8c29d1f86882a9d0168adca89124747eaa2876088ea6ac12a56214a8d11a58d0c46cc60317))))))))))
(br 126
(br 128
(br 121
(br 82
(br 134
(k 7 12 0x305164b9dc4dd1b7d89b25e4a26e8b5384d916c1a992d4cc668fb5fa4c9bbb9a4448a7a8e964ed2d89a341171ba791b7d88fd1c59cee4a7b07753e7644e5a2fe06c312e3492620c935786096758e66a313a4499eaf3b867d3c9b2246789b6094f539a4468cf609dc44a4c678933294e46cfb44abd1608b3591253cb44494eaf24d8f2f)
(k 7 12 0x4fd4909329ca4a265eaf30c47d121131f595722156a147b29942a8a78da255e61c849aa2e2fea62f2b4c965e618ab26ca78b61acee484fec322697a9eaf3e8c326a67a8c5fc7c931f64992145abccaa919a33c3dcfd16112858d94644c7b57acc9787d9872114f2d8984d5126930c97abe2ec717e26a6919a29e968d0fe5fb0e2e56c44d2453e965fcb419553258d8bf2ca2e85fccd12691ec5fb0e4303))
(br 90
(br 129
(k 6 9 0x11f4d52927e67d2c183172531b47eb25ca8c4483d91ab34db34b283dc7caf4b89930c9d9ed6615c689ed9f21)
(k 7 10 0xab1ed2e51b4426cfe4b946b309726aa33d91a12e58d4f566368b9796c5993615c7b3e8b331c3d946d15c851b3d1731c4dacd9a8521a93a3e47c1ed17279089fc8490c9e26cb28e47cf6156554817da249b9794921b2f504a488b31e5f3d48626104b908267912812762348193acd462241ec7f2267e25f0d67a2cc72823d91746acd9aaf))
(br 102
(k 6 11 0x1032cd0d12e4992144881967252b22be9a04fd268933d16fbb2c850ab90af24aa381826e3e8bc95668d)
(br 66
(k 7 10 0x31cd11a467a2e2260619ea368adc2262e63aac8b84f106a32fe062428963abc8d98ea08553d91ab31565f8698a87d5991f17e689a47d67aa49298e4562e28cbf8193d0ee5fd649792f31df68bd3428cc77dd96422667dc54438b35197f1f25f179a897274348979792f26b1f3da8da2b9)
(br 78
(k 7 12 0x141065d4d2f1ee434d21a5492111f5595f0d2a4fa24d0312e4fcf71f689d461a1a22ca792f28cbf999a35b1a2346422ad7f3f8f8519575b4fcc18bcd468881579722a4d1435034bc949798628290a6a695489da3e2827da249b57a0492a660a334ccdf67713f5b92f23572659598fa2e1a2a4812b297c7e2f15)
(k 7 10 0x29c6099e22f4559aa48d9a246d673d14e1a2975483b8539376345c351757cbc455522a49fa2ab33452e0225f72fa292f8ac351757c4c22e1a1831747e6a33e4a09e22499d3d1f3189b45c35178a91f24d031f681a2e20c9b1951645d2759abe8aa3))))))
(br 139
(br 129
(br 82
(br 97
(k 4 5 0x1130fb2126a4da8c56d46135a7a8cfebf)
(k 7 11 0x548bf31a6c9308949844929358bf8d95d4613c5fc84534caa94dd4c0caa39a8a392a344cc32d0c44a669dd364217e65548195475114653cd7599ac742d422a26922b6a39a843a6cb324d1329e67a8c51a36bf54d0415260a0cca3ec6b5f860a6c8b10e49966305176b298579ac9b83890d3d37152a7aa3258d87723707236bf26ab914d90a6a892529095222cfb9a995469f))
(br 90
(k 7 9 0xb7304cf08d5386b5053205b9dc1d3eb3166c30c1538cf19466a263619acf23a66a256e8b09f30e0e2cc32b0413e97074388966a6c27d66274af838cd47420e76af041c74ca4d51d44a2d9e4d444c7582a3)
(br 66
(k 6 9 0xb92bcb78e857a8c5b95b51afe6a8913e0695fd064a172a32fe6b0715e13f8ea8a9aafd522bc4d5168dafd46cf0cf10ea326c44a6444a4e3a41d4134d1a26d1b34d3eb3)
(k 7 12 0x166d32bc2bccaa316e599526084d1826551cd41e45d599522a582296cf136c128ab351c94838898e9071123396e26d822de0e8720e60844a2c9b30d6ebf04f986c113e61c1ccaa39a93b17f411465fb064a9d08ea8a651d51216e26ccf5799428d9e6089b59c951acd))))
(br 157
(br 105
(k 5 8 0x28cb74e9731508d27d6e5595e8913a1fd4626a89274cd4fb04b3)
(br 97
(k 6 9 0x47a2c609fc0935c937154e8c15a832bec27d26b911e3fa6d4aa314629e565369d8a84da2d4a455270f)
(k 7 13 0x11506927e0e1a26927e2aa308d27e2ab327e1618ea5e478852d432a953f33518ab57c4c498609522959a938789f112ab2dccf21a4f91293458cf09f90a0d132428988b66a4d5e15e6526a4fa14b50893493e5a91a43c9f4e81a46b44aac932349f57c5443d165495e49caf4fa94468c6498894fb0546fb)))
(br 143
(k 5 8 0x11d2bc4bcb3294d6a312fa2a4252c59ccd3f8ea2c2cca5998b79faac54d562ae9623a8b2ae26d3)
(br 87
(k 7 11 0x2aca188529481344a0a7d4619b415988d69c6c48527458854bd2755c4c14689a7c8d0a64d88b31d1268c766e126bf09d2362a52a8e6a1546b46e5e22a9d09f8aa6a851564093eb519a89a344586b41946498a34fa969224c9f29214715a0c9c28d4b29136558c113ea55189fd54a549cbc908935f95b24f1513ea551cd6e6fb)
(k 7 12 0x294b5518b5295171313a5a860b0cfe878b713a5a94aa399eab4588aad45055661a9546fb11a2ad3ad305597f154e99a1a666a349d2a82261b1313a54946fb16e51b4cea44c6697e8791651bed4a9313e2b3158d94d09f90a4f151634397e51cd5f64cc51cd5a685)))))
(br 142
(br 129
(br 103
(k 7 9 0x2bccaa30a7328af0a32cc951acd0fb3355e22c5997e995192109fc6d16bf54a14329122968dc94fb5f83355e6094e8b0caa3a7a949a9524fda21172703da246545cee422cc44aba8b6687115222ee665224549169dd3c22caf9db4546b5)
(br 97
(k 5 7 0x4d49d182b50eea514a51c9c4993abf0b54b89d2d58228d212fd4b4f)
(br 91
(k 6 8 0x10e8d2d443a7405966c951a42acc4e96ac105fcd53a13b459959a13618d17333ec994284c90eafd1c56d5f3b4fd6a89)
(k 7 10 0x13f3290ab93047d912a50669468b449a2af16aa683dc7c519168dd3d4a2d424d4a5a9c4896085f90a4dc6c5a9eccb9f8c10a551a434f0f67d885659dc19ab92d4f647c51d3d4a651262bd96264fb518a54586f29c60a2d9a89a3a7c0fe9fad5361f64bd3d4626cd1598b322666cfc688a59099aaf4992519b551662d58361152608b4a964214a6b14a8966d3d3f3b))))
(k 7 12 0x892fc1568b2d4ee5faa424ea6979864b53f55b1c5582153e2d6becb4ee6661c843293b2ae7e4ec57a77415462a0ab9fc7c55abd6ad10a32fcaf8a99e454cf4f857cec57a94cf07f4ea360654eced466992f4ed5e9f29e32cafaf852abe5e112852d4a529f159d99e8b9085aa2c5aa8cd309dc553a9326a8a8ab33d6aaf6898efb))
(k 7 11 0x5996b0f083ad457a95671b15314a9387bec2a69628a929954624a8d669071f62a682bf1264594624ca35f9945997e5d146890bf52e4a9f529070ca264a51ed13210891066552a8c4594628ea344b356b03))))
(br 103
(br 125
(br 104
(k 5 6 0x22a850935588ea4d729d13e1dd56b50ea46d3a58e2a2763a20e5eaf)
(br 134
(k 6 10 0x43d3b044b361e931262249366abc5f9824bd5e0aa22cea990af3b916a5668113212673d45ddc9ea7d2f5ac4417ea925e2d64224d9a8b9992157826d0227b2f45abe36f3)
(k 7 11 0x13e855796a66c8432d1d3cd5233445afd3b19aaf8b854afe0625e5faa42957e9d8cd57c5c5fc0ce32514e4e89fa6689454888a1cde3a97c6c5293a2750a3352633446d0b210892c65366d451557c5c9085fc95352362e26444a9ca50ca9097e9d8ec0d162233346c2425fc753b032bd3eb9)))
(br 129
(br 134
(k 6 8 0x44c84bf24e1168990ad41069f29e5fa2e4ecd05fcfe4a0f73b908bf068d652f4753e361ed213344e8f65f8a324c8b66cd63ef3)
(br 146
(br 104
(k 6 8 0x2460aaf2a448a8c52c8ba0c9da2e8eacd468d24225e0a51ad42bca08f6a72e64229d4622c51c6d7e9d)
(k 7 11 0x2d43ba0eb31664291d5a9174769e24435a36a583a8c2456a52c14305465794e1614694a5314a7741d66cd1322a50a09f2a6966b13e1fc8727d671b52afc5a95223627c8165abca787b32ceeb582845a9c59a7d9a2cc46d16a95f9f41324fb36a22945993eb513ecd3088d94f1fe774bc8414c428f629d3d162b67b07b2deb68b32cef0507c954adc151b45afd3ab9))
(k 7 13 0x2d54b14a22d4f45d3a32c7f9ec44a2d6b2115545a4224d1b09927d128b9ab3422465a74fa2754e4d56a14a610a59683d93f6114558eeeb4d266a8904f9966aa484fcd6aa9d45c14498aa91b9aa0a9d45afc2fca3428a35a852df2859688b1ec5c859bfeca851163dad6421169d146b58e848abca32d60ad107d9aa2e10a931414296aa308551be5a307)))
(br 121
(br 134
(br 141
(k 6 9 0x9716a66a8c6694b1103eaa536345462dc88ad44bae5162948d5996c344a94d8b5345462942766eb72d4a713a52ae516690a313a7b0713ea6c5ca2ee626c4d912aca2d2eaf)
(k 7 10 0x16b21136cd16a4e8b5908b59e8a566cfc345724f4cd0f7595a9212fccd99a5c54d3620d16a31969d88b26d4627644a9444ad64227e8b26d9aaf0b54193656c345725acee7e26d4620c2e6764da5c22b3b5ccfd162244c9dc4984c9dcf61f49ead5073b14e92a6cb1a2d5f2f))
(k 7 11 0x66893a7e8b46d6ab313a20acb57a6653be42d4a52669db08852d67a20a9e99a8b0b59099a2449382abd6620a9d25c8a88b82abdf2b90a35a8599465ca143597e2154735147050a74586b4b86951ad636d114bb280b68b9fc7cb2c9d662e45ca75f228c8fad5a22a49fa4eb315e4689d5cbe62a4f49d0cf6507d5faa42d89b2fd0a57acc548b527ab32e24eafd222149d5cb463725))
(br 101
(k 5 8 0xf92e5252670d14646ca392bfc16ab3878b3579460fa9f11a2456ab38d851be66707)
(br 89
(k 7 10 0x2d4a720a2266ab913da9b443355e54e0a8b8af8ec9446c344853d5c9a211a5b116518cd28cb60fb3d54a164aff26a868b519b0d0fa2d49da1522d1a488514b46905429c4414e2a513b4d4e2cd0b64150a579f64a4144fb3482abd7307)
(k 7 11 0x9f13eb91362fd160e68504750a735f9f5524fc9457a230d0be5391d9288b2bc1174382c7d6ad10b56693e277179292d09d4d912af4461a2a7070d2b5122468d2112b55789d9a49da4448c950b17475a2a3))))))
(br 83
(br 104
(br 143
(k 7 11 0x5bc0c9fc4c1d44753aab89be4157651a69f8983e527478189794659a7f1340d6b05146698c7558599f26b26e071709731c2d52f1b558c746c99a36b5598f910e82a2c414871ed6ab381bfc4156a698b55188b1ecaca0a4ac8b97ab446e5e89a34172ac9ec9a4bd595449ea2cd2b54b87b235664d44f546ad275f2f3)
(k 5 8 0x11741492bcc4be1a12f251d45193f4bab6269312f45e26af125618c37ca2e7983586345c4dff03))
(br 86
(br 129
(k 7 12 0x2dc60a7cc31864fd0f1d113528c33aa4af90c61466b6184b94b214d8b5a1c6345bfc888ff90bcc3fd1717242969e6053ccd459d6ab217c827cf9a4cb60a44ccd116668529b4812a69687036a4d515868e4b5ff058e8cd414c12d6a514a8d0a53593618cd31274b45c741d4a54949bc151633451c1536f98bc7ca39fe23482a7e3e414cd1e6524cd7f90e4b29)
(br 121
(k 7 10 0x32c958c14565eaf23e4555f1720a49e3e4550d65897a7b0d14951d4b212863eec658e1a8bc555e8b24a3a92f9588d4be1a145959d58229286d6444d962571357d162aa91f6304a529f1595851bec94a5e52a2c7d9ec7d8f63ed171557b1c4b875454a588847e4e8b11697a5c8fa8d266592b12d49d16659054be931f24e18c2b275b1a2e3e22e261f4b995cf55ef9)
(br 125
(k 5 11 0x57e2b2131d1722e4f4cd03da5ecd9ec4c22ca997d167e4a47545d8227d29528afa2f214f62b11)
(k 7 11 0x88c5c4151588b0c415f2cb10561890c6c4158639843a0b4345cac959f2a365bfc828c12962e0c71734c4bd8e34c44b1e2e31c9711238a2df2ab8f8ff11b1730c4584496c8b4fb4c2952e4f84fe2f1f4588b0ea4756a52a258eab88845c5d5e22b210752ad1711414438ea25e8b82956f90f93047c9831f5195f174983aaa49f25690c750508aa2e7eff27292892a0a7d9e9594762a1d4ab99be59713))))
(br 92
(br 158
(k 6 9 0x2ad6a2ce0a2228f994ab415f313236639f20d24fad55661888ad566ff11634cb315e8b22a22e26c74691f2bc1ed5ec72361ec8d8f87b57acd6af3)
(br 138
(k 6 8 0x79c7c8d8af1662bd171f79d3c4bc45c7de62bc9389863bcc5189f90c5df689051bee2212ea54988f28e2e2d54f116699471f18e34c8b46a4c46abde72b)
(br 143
(k 7 12 0xb334c43a0a3e44ea2e2f03116599f2f320a8b8b76987b24c2067b45bcc79b4d4a20690bfc45c5c46bcd664943d9162dca31ed3b033cdf26516a2d4a53e60a336a2292aac14f334ca34ecac335057f8b528cb38d9a652459463967557fa2f2143452a0af98991d23aff09f0f65ba2e8e4b5ff050ce5bc5e0624282a6ab316a1ed4a8b24282be5e689)
(k 6 8 0x8ba94599f22265b52bfc898f92cd9a112d352879a249f1feb35ac444b89f3e4b36694a930f95b8f94ad8629451a1c997f82d5557fa2e2e22de703))))
(br 134
(br 121
(k 7 12 0x224c111e3069ea3081ad51252c8449cbc9599644d1b1362a48b8dcbc908f251cad5f1525a4b92d639a631c8b44c1e6ae69cac45c6d5e07d45b2c95abd3a1f4cb23697abd6b3d27a2572f44c4f5594e96a5929897a5cc113af92953614a60a2c4d53d599171b0a5acc0c418f2af0f999a8c52b4cca4f52123645c4c4da8a1a53a5aa8d131f)
(k 7 11 0xa514a3ac7ca28b3296666507d5a92d528eb2b1165588b2ae3e8908b31cea2247d2ad6b3d1965b8a561c0c6092f448651ec89334608c744ad67afb0c39586547c468fa1171f32ccb3d22265cac4996e55a2626f9112224a5968654ac5aa26222be2a294a2a726511634cc755a263f17))
(br 146
(k 7 11 0x4b4cb40c81bcc89a071d10332e26f921e3cd5e658f319aff030c14cd3d9829b81ca4609a6659e62ccd332cf30f9608f6659e7613288bc0c529f2f34dc7c31d56619666585055eb3798c72ce0a0f357997137ccf430cfb22a82bcd134987dcbd171134be2af35788b8ab235f3131f2f30f979d3c79a6e3e3cc3588d304f945937171fe79ccc799fe4dca60671)
(k 6 8 0x4bc5aa0a4bc65adcab7cc4c63bec4f85a98eab8992d16b2b19b1b59846d3f59ad596ff027b2caf5a8af23e6586f1ed5eb55991116b13639150cb57c4c22e3e57a75f2f3))))))
(br 78
(br 104
(br 138
(k 7 11 0x11f558ab11f55abd2221c4f92661d3421c9f5198628d273b5cc4c10e55a4cb3a433b7d9411568f92b4989f2aca32bc939dd46271d1462e493618af2e5a62ac8513e559866989f51cec4ed46931354dd3b4f8935f851aac931469f90abdf71708e88ea2e3f13558b96191d2ac144f643ae5a6ff)
(br 143
(k 7 11 0x12505685b52d725fc95f21615463b2523ab555c4c7c87ca8c7ca6e2e1f29b7fc0c2a2b09ee26157078b892a5cb92adfed30b9519562b289aac55afe7e2b292ab489a4aab0accbd563dad41ada63dae52e24aab0a392ae5f2f3)
(k 6 10 0x9f5c96a1f6899dd5689095a4cb589a0621492c0dfe4951b172b6c35e69713b519a620c9dcd58655897186d32adff0707fc0cf3928879e7352762c2a4c4d03439e7255c9350ff8ec9556f9)))
(br 92
(br 79
(k 7 13 0x30c9332cfb40c9098681bfc52a0e2950724d8681c5c9291341d8610e28e772581be4415257c9078d85b22c7b00cb713d96e8b82cfd071463d8fa4d52516f0545be6063fd0565c7c24d3b999051a4af45e3645c28e56276f94162693619053fd964853515e292a6aab2149c5df715)
(br 69
(br 143
(k 6 10 0x4351710e8ba0a52cbf92be51b1057f8b78bb4c1edfecb044ade0a41482d6dfe4fcbba962e45c92a0ab77cc0c25ed207b2350ecb2de7e5649aa7a4feb30d165416aa2b6b3218a93326637addf2f3)
(br 138
(k 7 12 0x18713187051864cdf2ff0b769987171fe1fe8bb4c86bcd6e0ee8721e7b1f6799fe879a54610f7cc4d2b45c7c94f4361e14f7ccf52b435e68b9a5873b0accee1a13b8797ef9899177d9e6931fe53c21c43b0e433f3fde6cb)
(k 6 9 0x1869dc4cfb0bf6196e4fd0f031a661913475250c352c8606ff09792665d353f86bcc2dd124ad0d30d4b171133cc92c0d6e2072114a92c4c4291332a1d860ff5f12589cbc5964aff43d46f9)))
(k 7 9 0x2668ab4c2bca324a8bb4e3e14aa32769732e66f316e8b9fe1ff25435e63fcf3196b71079ab0cda0a33dbfd17105486b6f31327f828eb73579a2e6d8fc0c1ed3b92a2e49451c5c49547338188ac5c4fd3b8fc9440d1f51ccde625717107276ff45cf33bccda62073545586f9)))
(br 86
(br 142
(k 6 10 0xc328cab7c96b1322e1970581c7c305f622444cfcc1898439567dc84459527dcad178a869c5d038fd545860609b81b0502548b0c4cb0c0c266a3b093981c7df325)
(br 62
(k 7 11 0xa927c2ae267715669c7ccb24a27c7b8fc0c92a42818acc7e1af311260a0e13e61d562611657bcd0324ad38fc5ca4a4b291e689a060938bc0cf38fbe441d3e8191719649892d4cf70308b8191332d2569a7c4960679be63f05)
(k 7 12 0x618a0aacc3898c3658c334c619a6cb4f84f987134a44f9213dc7e06133aaa4b1f4545f87790c0c456830d7982ad128aa2cc310383a7e2e22492c0c86a2a22e4af308b8991399b0df2551e634cf31ff1326707909070d3a4c562e028a1517137c8cb44ca9045c7d2f8ac344b6661171320a45b4e3e3ccc3187498ac5c8359)))
(br 134
(br 121
(k 7 14 0x55c4b912609f22254b2d0b507d26cd2499523ba94f992cec619469097f030b54b982cb05a9653650512112b73b88b165263ed172a47da2e45cee8909b28cd223717ac9655e2567f2bc44e82accfd9715117494a914a7c9828b4d88b659253e57e2d51524b6515ef917f350973e66a8a96b592c89dcd490a268b14af94481ee7e752761de720f68baca943067a3065e5fcd45597e2ac7b57be4fb1f)
(k 7 11 0x1465fb0c99c3c47e4a998af6981dc7b92c7c8955823c7d99a4d87131460b5295365fd2586698c10a344877a4ad45065aa4a962646cd314649bec165866984f877a0a245a89b61965473b04fa8df60b2a369abe2a28c5bb4e3f17))
(k 7 13 0x931e6af152cb1864f83dad4af828a927d7f030a57f8525feab3ccaba5a9db0ccb548a541d3e17eff1822a57f1d8190344c4860683a26c320e1dc9f2c33b52626ab7cccc659e65f8ff1e7052fd5634e2e136b51e6af2fe061ff032acf3156cb5490334c83b2d3e12e7720a5fa2c9f17f030bf9cbcdf31f15622acb5b91f32d6a22665adcab11b65ad5fe196b722aab4153e23ef301f50aab99c4df289)))))
(br 73
(br 138
(br 86
(br 121
(k 6 9 0x1130c134e1a7cccc4b94617e6f579a725182518a36995f1721a54bec21aa33f91722651c9d5e1f2871ad059f93322682cfc519ec8d24e998871ae7ef98f91f16351abe5e8b)
(k 7 13 0x45c7c87ca1a8b51a0acb02ca2ca928e56c31a216d409a2d38bc1c958a0a2e42545a22bc579bc9eaaaa494b4fd472ab2f92855296828b1524590f51b0c5195ed17c8a312f27d462155ed182c4c4ee420e25ccac22d51519a657b463a1a6a32be2efb))
(br 82
(k 6 10 0xb331c4bd524fc5c2fde6f9031cd38bc1c7c91622e56f313efbb691717ef992ae46194917f25504c3898d3182439465fbee2e45d2f4ac9b2fde70d)
(k 7 10 0xa945c89be44f966890af7d9133ec7dabd22d11e68b85fa1ea31e67dabd16125579a6a3639133cd1730d6618669c145193b578af1464ed5f4982c4c57beda2b920e899e67d889abcb39291713e6b292495f3135c83a860a8caf9dc4c34cf2225471716e579722a4d61f6af8988b9f68951bce1a8d)))
(br 143
(br 104
(k 7 9 0x1354142e4ad82b4c146ad32842a1c757c8851d4599134515a468eb258b8571a4225727b3e451456cdb1db2ab60b030ca9284ba34598c72be7e658e8468b9428eb257c87ca8c7cabc3dacc4bab60b1316611346accab16582ab52e1135b172468b956be5460a342ae44b9461736582ab5a6f3)
(br 146
(br 121
(k 6 9 0x2bc559035c95240d0d56a5c518518f6b922e9088d86ab51654a943d9130cacd46acc22cca5687d2acb92fc4f43d9d5164ee7ead4b842ae4ad518ad122754f55ef9)
(k 7 11 0x10512e51a0b0711763b4c204a99f827d234914ac7828af31c5f95aa315e63accc18b828caf9eae45ca34184519d57e146bf5c8a332a94276b3116ab4b8ab6395e7d022cfb3d1d52e22d3d1d5464f47557ab5f31314b948ad252a515ac18282160ab90cd598b3829f2ad5b8a927c7d2721953ead15283946ad9ac3b8b33297e3e4529829f56a2c388c1698f91a663952a532a6e2f03))
(br 139
(br 134
(k 5 8 0x335163e5462253f57bcc1134532844d14ea1126728c329494b512c72bd4b1315a6694ad3)
(k 7 10 0x5195ef3182305124e49f2da899f8554a5459954627d3912f3e53f45a255f131162728b899296691d19b6da5a0a4148ed54cb0320a41cc1aa9450894593ea513f05a4b4c08b56a5685207057c8853356622c32d44b690332a56c710763b4d4a13581a2c194a521516a31e68193e0cecd59abc3e60695b1c63897aeea545b4d12b9))
(br 153
(k 7 9 0xb327e9093f18345116a586c4c818b340d731d09728c1173d9dc3d962e6060aaa2d572f10d2e422ccaadb288b24465aacee26f914a548a32b53d7ca062b451a249791a973045199af917e469f297a961af3)
(k 7 9 0x15a51a0acb043ae63a948892960b030ca3a87d5289ea3469946a55c8d34fc698cd9fc350356bcc5999a44cf334c8284b9c457916898ec0d5a31c79acc5763b035c8a507b4b95e668389727b52bce1a99)))))
(k 7 11 0x1f620b2b87a0e18259c5c87a950520669a0b07a4ab481a0e1670f13f1702be76b327e0b0713e43946474c327e0a15c45474c327d7f0352879a06af20e79a064f996b318e818fb40d3ea53e90f41c799a71718221ea59dd46116609157e1f4816691d82c0d5b25)))
(br 138
(br 68
(br 104
(k 6 8 0xa313eb30fb8babc4b9171ed46b908bbed3623e35c6cfb0a4c7e0a8ec4d5615e1a693130b71f689aad5f1d1f68d8ab57c5d46b5)
(br 134
(k 6 9 0xd322d3e5b9562dcbfa0c4c2bd46598af1419d89f57a8df628cad295a7170fb5194a22cc75a8ad18ea53b8d325ca345c52a2c9aad63e46c8b14a8da56fb07b8994623f134bcceb515b97c5d5ef3)
(br 158
(k 6 9 0xf32443fd3e32cf328c5b972d37cccc1ed46558754155a8b042a0d3e31de6fb141798ff3cd660c122d2e5591357bcd8eb5)
(br 92
(k 7 12 0x41c485fe3e62ed322f2b0f995bcc63855a8e2e3fcf345c55bee420ab51c5df245c4593f211e6f9568599173cd17215ad54146ff4f8518ff69c4df244c5fa0a1f2ab2b4a589bfc52bcd162cc59aac4ac10f3bb2a0b1f5991363bcd6a27c2958ef37d8ab23495be47da7e2f49)
(k 6 9 0x45c3fcf390d95051e689be412e4588b51ccc2be42b58992131c4ed47177dc747c9e646889a2eda22699bfcf345e8a2ccd3089a7da7330af5994627da717146699e62834389a2d4b49)))))
(br 86
(k 7 12 0x9f45cff088a1d079d87c91a4fcae2e215feb30a39d8c72dc51a7e22222a38bbec3ed3e13b54ccd6e2cc3e696a37fb2c2dd3b7d89b1468d27e2e0a39dc948298e1ee428b9a24fc7ccb7fb4c4145cc46562a50528d9646c8532dfe24a5cced1132df6c30cb4343d93327e999968b7cc7eb224ab331c8fc5c214cb6185f32d1a30e0b2b2661ec8d8fc368a2fcaa3e4c347c2fe92908af7cc945fa2eacc354af3)
(k 7 11 0x2d44fa95462d49da9566295a7173fc1f2a55fbcc6183495ea305947caf51a3451a3e28d5e2ccd328ce2a58b834a8c47ccb358cb26d0e1a4af51ad42fe3e2fd5e38a95e70d13e08759887698872fd86970f634df2a34283fd66699869727d1a20e8b9feb318e28d3efb0a38b89dc95fed3023e2f6d959179291786b0d4ab918630c8daccaf488970c38ba8d7247427e2e7facc8ebed6ad1)))
(br 104
(k 7 9 0x4bacc5156ea309f45d5e11b48a8cd35b8b71bcf91ec7fa2e34d1b82a269f5981ed5ed312e25df23dacc0c7055b9458b917236bf79a8d72851e61e69759882c0c596429793d82bcd364151d20b1b116f313db2a3b1355917151adbcc439435583d99de68bae489c7546b5)
(br 90
(br 89
(k 7 11 0x1052351d153829138eaac66a0a54c8d9167b9088b242a9c6e7aff242594aacd5720af65236b287b236231333428cae2369fae4f705a4890c45358689fc149f91b4fe0a46d3f22d4c286b92451666d9466a367af325290a0a228a34684594655ae63b17)
(k 6 12 0x66cd52f45d4645d5665a043fd0d09fd4d2f4755717898b2a7b3f0b0adb535967f330ab9fc5c5a63630666484cd26b3d9fc35e68b0c15186689fd260af3129a98a32de3b1745c0c436228ea06c7))
(br 139
(br 105
(k 6 10 0x3345589f57a949793e27ca33352f13f13a28a32ccab25e8b25e51a7d4a28cab4bc38a264acaba4a7e0aad08d598d626434a5ea5458b322d56b9)
(k 7 11 0xfe52d465798e71146b918e578a52bd562e4ad3049d96c59905555f218eb66b0ea829554294a27c7c97e2d98d5a8b1f220af956845d250d272a8be54aab51c4c19b3f458c156cf95185ca7e8b14aab57bcc358a54147fd2d464744154af914a82a7d160cdb5accad9f2a3036c75324153e52a2d7303))
(br 153
(k 7 11 0x27e422dc9f14aab86c4c898b781c745993b5193e10aa35b88532c22d0b13045ae4914294aa355be40b952a8cab14ad39093d19ab92774913b4fc85663045cc760626c214a55c8a556a8c4ed0a52acc52845a152eab7cbfc136b7116ad182a32aca58685ccd6062ac5c8ad45a8df2f3)
(k 7 12 0x1e6b30ff3cd6669ae459882abcd34fb2c6582964259c6c3a94a2ce0ad37f8750a55cc752914a3aa52ff13e52c16060b97c8cb2e60b030d320b03569962144854669a9440e9232cb325a97b4d0390c1572ff0832e5462e54af3a7a2c40cf35f8c797a26668f3908b340d21828ff414d33cc40eba3ce6a3fd4f90d55720b98291b7facc7fb4d130af15e3da1566f39e8a51825192e57bce1a99)))))))))))
(br 102
(br 105
(br 128
(br 139
(k 6 12 0x16644bfc9f4295e92a8c3ba465991b27682d3512b70771b5722dc4fceeab4a9362dcb128aaf44bcc4a96625481a254e20a8909346a55462252546d3e2151d2343cceeb127d36c126240c81a564b07)
(k 7 11 0xa75bcfcf741c96a4a494ee20e8dccc83c950a22cc141c9ea0a1129eccd0b1ba4bfc3fd2a1fefb5ba0e4ccfb7984e9654abfc4e855d952af392c849289da558282a4647c53d1f51ae43ed12113414eadc48e9e2567e2563eab2bc49460a4b1f3bac5e70d0b14f8b329c4aa7d8213a770f66513f3d96660a556e41c4f94ec12dc21d361f460a6d3e2cca72dd2b259183dc9422d3ab70814dabde703))
(br 123
(br 134
(k 6 11 0x4ed051564f81c4daab4ed0549cbc1c50555c1c1f695a4e5e056a4e669f9db04458ad9d8b10a59dab53e2c43aa44a507529666ad55c441ed5a5882451f2b0ee20e6f4a8a545c7d56f3)
(k 7 10 0x8196241d66891e64bc84be60e48d662568fa06a710347e467facd82951e68ea060774f50aab099a15570721288bcdf22ac55c1d66b91e64265e2ae3a4744f65f0911f97a13054f884a7c83a22ab5987f9eca71295361288a7e06ad))
(br 143
(br 121
(k 7 10 0x2942764b050ab4ae0e951455697213655c1d2a1234eaac52a2e4b171124591b57892ac5370312a5c86d25d5a2b54a294b2ab58241ca51565c9740df074aadc5660e22d2ead27a9c87d9aa82c14e8af116b7097a08aead08b5bb051220a811053ea2e26c97929dd630d)
(br 127
(k 6 11 0x116ad2950715a5ba244a91627645ab4b927725518ad15b254f90755c5c568895bc0c2149da8d720aba4a1497568ad27b294b48dc1512b3)
(k 7 12 0x1494843b9124ec4fa2c5893aab56c5c8b8b12242048ba24b645ab4205621dd3a44b053e2748ba244493a8b5b84592e5893aad55c348d854e369f04fa94b392c5c1fd2616c7f4fc8d5a117a1826ccf23aba4c8d85baba7d8211d56a4a8b15b1b5bc0c256b3162a315a5992a495629b8b88ba0aad9174a9ad1b5b8ad1dc1be2e95172414851672556ac55707)))
(br 88
(br 134
(k 6 9 0x3ec448393b7d9e66520e889d43785b1dc3b9063ec453e1f2b77d87710e8b957118385192e274973b93c12f253b9fde733)
(k 7 11 0x7cc4c5790b07051e427b4f855c1c2153eff59c94a488512582925908ab16e2f134f845e0a9f117a48972928592c1c26713494ee2664ce4b4942bfd66126a7053cae0a45c4fa9e534913a49c9606ad15e2b54e08bd16267dc449e9357dadc82a7af320a424fb157339a855a167b077c89740c55c1c4b48dcf50a28e0a25ca392bfd66b9))
(br 83
(k 6 10 0x4bd23056a2e5e94c5c2ae1a2dcab9e9662dc5295aab4584c9f43e916ad4fc44af09ecbe1a57a221731130488addf28bbec22582236895b89327eb72ae8d87f92a7d5b03)
(k 7 11 0x1114251715e5b855e3b314955b032267fa0e25492ab62e2bc4aadc4953e0be3dc94fe41e42ad8185c95a92a2eff07725b2f24a694ac1c3cc4b50b074a93d608263079690744e7a955b88badcf325b075cbe48e8ab978b77d8f9838b720ead3062e2dcb91dc1bc694a892adcad304ef2d16e56837a55829379c36669d))))))
(br 129
(br 91
(br 128
(br 142
(k 7 11 0x4088b4499e1169daa9948babe4088dc5c4499efb90a1433d165985b28cee2757e28cb3305372519e5393628c9b44ad43d9660de7b26c8b3ed1245cbf4fe3627e7b13b24d7eb39287b13a49d5c2da9d82236b316a8b1168da8d9e95)
(k 7 11 0x234b524a9511b5849b4a8cf5a884a149596a9a20cb32549dc1c4690a1e53e274b1408b529d2a9b92c8c26cb1a690708b4e92a4fafc468792348158a6e4b172665a8bf12a51c1e4a17ea38d85192acf2cc436828945845a54b50b544d0444a345aac536f3))
(br 103
(br 134
(k 6 10 0x1fd7e41a8c4ca4c4e96c2548951c6c4993a495114a9ec49bec12af327e93c44ea4d4538ef4723b274fd3a27ea3c7441bcd128b)
(k 7 12 0x2368b0f70726afb0a73d857a4df647451922832967da9d1645cfb16a7dd5d230f6751f28ba472d21e94a2e79d143d91655df68d85a9f75720c752b310bf0c6258ae894587b132f32cc3cd1bb9ac25f91d3cd1b44a2e628389311d44a2df6b9028c9359d853f4685fc6cb2a2d222fc7722d32122b322e244aa8bf9fa76ca8b5c87b28c3cd3a3ec8b3b8fb22d7e83d9451a52b548d2b25))
(br 143
(br 77
(k 6 9 0x117282469f2f31e64b6463cca094f357ca3a950938e882a74a77cab419c9ac1e46224b179c344f8792456623495608c153840c8d3a282650b33cab56325)
(k 7 11 0x30458c9446856c9562b32467ca0a3e57e129598b91852991c955a9311229d66435252fd072828951c6c79a4a43525328b92548ea0a7c9943aa0aa71f29db08b9494255467ca757e3cc6523aa72cab313af95689a9a431895414b556c748ba0af90832b8d24d5057cbcc94a6a82c6d128b))
(br 148
(k 6 9 0xb5414609333504da9c53a6426d4e8eb066226c3da2c0b6791957e9307b91a9e4a9514d499668388b29c32a0a8ea4e621ec4dac43d916a70b30b72321e7b40a4e4aad)
(k 7 11 0x1073ec49ab44fc892b54e20e832256a7dc34568a68898ba7c929123e55b3f24aff459f648d1721a92a2e91cfc9f9830f4d9073ec49936ad0c17d8b54dc34304ca5c8b3568652b53725588ad0c17da54254b63e5237da8c4755a86a4a29c2d9bd2a9b09fc766247626868ff92a2d3b33)))))
(br 77
(br 128
(k 7 11 0x28c43437a5676c121e438af27e362949516a5893e0d69f2bc9d9fcf72583842c941964a9f14e9560c8c16652c954627c8d2c60e14353a542c4b229d2b2560c5c609662cc895a8c108b2d4deb328a5aabd1a0fe37acc84a4aaf0fe57ad4f60fb452d42bc7f3d94a59c9562f3)
(br 143
(k 7 12 0xc146d070ce2550e4f894a7c4e962304b14f83fab4c149d5c2652a4399c58a8e4a2633509f96a6b0d1632583c8c4755a25498cd60e23aad3045694660a9c9d0c1294a356ac64b1715e5a96660825682b32bcb54484acc459c951a282b32bc9aa5482ab5f2515050fa5ac344a60e528486827d59c9562f3)
(k 7 11 0xb160c944358283c441829d92860c9460c36223e60f3b2225698287886c442c4fe43d472521f07438569822b5632541d3f232862c60f1717e568929fd62f3107568f326ac10a72871d60a54204954992353ab662166f3246c1123588de24ca7878a74f8f30b25455fa4c8d5e7b09f3c821d66b127c539ecb207f32ac43d8af32a4d02ad0f6182b30f64fab52645c878289ed3f2353a564b29)))
(br 70
(br 146
(k 7 9 0x3cc608c13cd67292748f92394a9c3d982598b35cac46087b304b39d859b04a31670791852a8c51c1e2e14a20d2357cf6af0ee1ac7f83acde7011062e4a70fe5aabd162e4c1498590b2a71c44052960a55462944a94af32563287152a52a31e68b8952be6a1c54a5455f94c1d66cf)
(k 7 12 0xe2b312d4a566f325aa316653c4422566518b328e5ac105ab3d461358baccb58398222eaf22eb3798a708b45cb551b3c33d67073cc116933dd6647c45b3d46c14acc48e859b3e6a12621566b188833d67358388f8af67cd5e6b902559f1d51828d2b1d609331099192aa3838b312aa3515e701))
(br 147
(br 73
(k 7 13 0x10545c9584a8e2a35fb3c4a87d588cf5c886b3d7e0b958d1c4a89f5cb3e57110fa4a87b22cfb4488bbec255468b5f94721e28d7ecf95b048f845abc4492ab324ab1b08b32bcb92c656f3266928f716b98ca4f64a54713f1707f27cb62546d434f9379175fdad3b1f2f34594711f2f8f73f95ef3958f92c251e8692c75f6ad)
(br 69
(k 7 10 0xa714660c048094e29e2260851a2456a9e369f1313e4c18f8c1808892027f598573e45abdd0157bcc20d4613e538deb58d83aae5250b253c36224044a94ab3146af798a74cca36084052520a8ed54e231a8d7ecf)
(k 7 10 0x92a6479a0c4a837a247f2c5e629c9123695678f7404a712af307f4ab3cf60fead30433c7f9dc1d1b1625399e494fe7b4facc9491b41e0224ab124b018b82d602af2371f0f62c6567f7988d9828915a404f67f4f8338b58d8a760a2460a5441a024492a7f256224918d82dad4af305093d9c59ea3)))
(br 154
(br 56
(k 7 9 0x598c151bcc28c579472b6088b1f32b79a4c1831f918898ba9c20eb39185395ec1498b514ab30a586abde6f709292b60a4d4a22ca525644a4d5e25711112c1538a724a1ee0e44a5498a1a5964aa55988dc443a8c146d13312ca3a8c146d130d2ca254a5a8c9546cf)
(br 49
(k 6 9 0x9916219eaf13260a9cb1929f42fd4a4f88dad4c1135460aa36a1ac153a24264c15f85ac7c459825ab3d4628c33e5646d0d4ad12c153a544c9262368951844a8c9953842a8d6213e7b2159eb9)
(k 7 9 0x254b942acc16acf4a847d332345d72a30b32c8428fab10937db3d722c43dbdc20d32cf86c444c94628e4627c8b8f8519073da56520b695acc4a9ec5f88b5ca644aa8d9f2513a2ccfa21a9944825a9942546bf23e4492594acd2af3)))
(br 161
(br 56
(k 7 12 0x3fd17125458a711d41512b30c63e456c748ec1512a37f9e64b43e55b0511756c7479c95271f0a725a82acdfe25b1f79bdc29c9323aa38b852acc52abde70120a0c14acc460c063a0a329d16244f74f2a32b14a51afe4acf)
(k 7 10 0x3e5172523dc51926b112a215264cb3d7311088acd2a2bcb380bcc7994a3d880bcd663ec1e74b45d3c5c87b59cac59946bf67c947b8b30f98f94e8b8b894a3ea30f6b37f8f722c9292ab379859a4ab129225517988408c2b31ee4b2908e9f28bb2c7c8fbdd26ad))
(k 7 12 0x424fb518a559c8c4ecfb51c5c5988b1ed5e80898a4ca32631720b1f56bcc4ad4956867a551d19f455cc44499e6255462b491a8cbe063919e68ba52a3838639c427d2645ab4955295b1474b146ff13e11f49ab4b695c8c58bcd6612679a46ad24679c04f61c427d627d132b90a35f92b0f70759a559f25)))))))
(br 121
(br 128
(br 99
(k 6 9 0x14b2d49441cf65a9623ec8b107929f67b529fc2cca322cab428b12ae5a2cc3dac4ab49844a4ca492590a955f27)
(br 89
(k 7 11 0x2544287f10d3f9bc434b63fa2d2b4125a24c0f7273fcb52b0908547cafa2c5c4849396c4845b67a6d1624e9fac52e12a8b52c4d94a20f654ac9cfe4ed1f49d462948d57c94a0941b090728246a6e4a41c9b1362284dcfd1b3d429411367b0859e91792a355eb5)
(k 7 9 0xfb16542ad49d8b749ecb250b52ac92abe4e2bd3629b3329afb12acf5ba2c4298222ca38f897a8292a2d5f170304eeb1998589827722d5e2831f45c2055e45cfc5896a52cceda19ea3112af266770fe51a549f857c6d9e2749560a2d6f0d)))
(br 134
(br 91
(k 7 9 0x594498a322cd33b125458a31828b4acb45a95e16aab13a44a2e7e24c4e982a309560a2e6614645a26371f06549a361127f47d461367711e4da048957ac426d1f5189ba2e7e3eca30937da2e661364492aa32cc2255e1729d2829534a2e36cf)
(br 154
(k 7 12 0x304609fc2ccb94b9165195e25582146bf2bc57859519829b4e8af23651ce428d6a4fc1fc6d66579c457a645185557b05131f0adcad5e47d2b59899afcb52568dacc3eabcc602460e9529ea5b2aac5296a22cb544abcb2912b338bdc4a94a0c6a35f972112a35a852bdc8b112a35989b2e44c8c64d9f43fa245a94a8daca3ecb5449c55ecf)
(k 7 9 0x12a528c13b9260ca52abe7758ccc25c710c12b9f295999491c525578c1224518895795c22e7ef90a56092e518829f48157ac6db1f16245892ac6664249922d461c5255787d22c1dd63330c12c666a324655e3e47d239fabedacf)))
(br 146
(k 7 11 0x9facc4ab1d1711682a2e484595173f2cb271230559c7c20a8bc7d1647c5f9fc4d437d960e9b2dd2a9d09711b8fa8c1092dc9d5a7f5984792ead0935ca34213473d88f1fd5a41cfb2763ac42bcc62756e14707256458b52de7e93c452a2764da571125a82a122562244517272124ed2d83a4ea30fa5292b26e0a49d2b8489d935a5a568d26e0eaf1224da127fc6d66cf)
(br 92
(k 7 10 0x7bc4c598b33e5ee3e59e2cd1758c4444df212a42be6121ee84accc70af848af88be51a46c4459e8b067c451684acc84867c4516f95bcf47b9f2126cf31d213e64e2cc8fbe56f051f2167111670707d27a8b88be63e22295084a2e4e8f884a228b57be42570957acd9f35)
(br 86
(k 7 10 0x1094148b9211338bcb52a1174acb5f29d0b396a424b60e2cd170b3b2cf62216ab38287d445130999fc4da8e2f2d415f31f08b917a4cb484cf5f22127f5988f1667f63ac425a7b5992d4458e18f2d7c882a12c7212b347c6391f4b5f3113f84593355be42bc7c8ae3d9fe125aace4ef7)
(br 74
(k 7 10 0x22ca38888dacc7ca2cb544c7c83894cd622cf22245935559115abdc7b833cf796a64fb8392926651c7e2e4b494a4c9a93555bde13311f6848fb4266a424fb11345be5822150924d563dc4d622cf5a8b50c78892784a4c3e96a24d113051a425113fbdc46c9b1fe22cf5988b4248d90719f119989919f11a08cf7dc8428df64451345be56f3d)
(k 6 9 0x4c9f61f3413ee261f31f8b85b95ef92660a2662bdf6639665ac1c5996a15ec72ccb5468f95bc4e7a89)))))))
(br 125
(br 136
(k 7 12 0x3064a951234fcc14d96f0d172568b786be428dfe2b556c70ad7c848d36ad6383dcfc8d2467f12f4fe467c9829b10f7cadd2b3d16e5195e05198e6ab913599c35f2146b92b58eb1156918979ec41ce2ab24e1af727e9984296a3aa2d7224c4cadc2bcee9b0b74c8995a94a8b8692510a3f96e1ecc11fd376526a3fa4b510b74da6a4d4b7869d41f2851ee8d9ed563f8ab4d818e368b5bcf52acf)
(br 87
(k 6 12 0x2dccf42c041833b22d264056e3dca55588b679011014db3e470d093408b51125ca64c12dd1649424d6e51a04518895b8a323452c75828b80c5c137011eeab91a2ec720e6095a5b9173049ac1d9ef9)
(br 73
(k 7 11 0x3dd0913d608cf067ade028b90c743dd325685293b355182561e7ba659e0ee4588b0c6a3a39399dc9d8243d3115f4ed2ac109587b3d6e0ff334fd2791c348694643d9e08987adc53b044697e4bcbf9389d3061ea380c5c15b1d42493c35462265fa5ea31825696f0f9e92f1654be4ea1ab44755a86b043fa1eb79982e44f4ce9587add9ef9)
(br 66
(k 6 10 0x33c7f96226c8ea463fd16b780855c3d1b22d9f2110f26c16b25a4a2d9e2dc8d96eab2929b24aa4a8e031723a28e4a7ba02c71565b80c7510c7355ca8d622ad9ef9)
(k 7 9 0x45adc3dcc783845b3d6eab091982b7869f2434c75885bc3492c5e02a3095908cf928b133d1316267c35f21830102bcbe02a38b8bf162808b167a6c8099e7baac8099e202c133e1a8badc869f22b52522e2dd830d588ff1830d24a2c5831780a8e7677)))))
(br 137
(br 91
(br 89
(k 6 8 0x28c2562e82a2c22e8551834a2d2b0114b8483bafd169312210a9f3990908fa15732551ac48f926222499944463651916959e88fa2c47dfe82c6d12a7)
(k 7 11 0x8094e45a5457c5c538ad2553a2d49580c344a95e45899ab4954e845a554ef91722d6023fe4a2474120f334952a0ee5fa0e9520e82a244bd4d41cc199a4f018b8a72d49945c8fc142132f80cc4225113288fc75114a89d23e8982b0429e7a2ac3da7757808812263f238688ba54415168920a11699aad174aa745cac445a0a224446bf3d4aa9df2a3))
(br 70
(k 6 9 0x22e7ca250114e40495a2e9360a545c8af3d892abd82304a34f90112560a4e7629d11305070c19490f5894f25918a72e442896a25473d14f250859e9824b60f017f8a341e2eb3)
(br 147
(br 85
(k 7 11 0x1f243622f724a146951f2b988894d4d413e55a9311e41e0213e7ca14839f28f3e88541482c95721469f1468f20a7ca5c3e50a9356ac49291f4c847cae2224d1f0869d4794b8f927d171156a9c7b849ae44ea550a0bf869f4b9126954c87ca748698f2d0a72c62325569548690d889f24ac6389ca0b1f7cab54e1474fc7b16b5386c442fe8af97b9174351b41e0271)
(k 6 9 0x959114161a7ca2e9317e959f2224448b53dac53e2c4a7919011632b202bf8b98c8292b1ee2214e7b14e58c45291095894f054f8416123dd6a4454e7b918ad28e2eb3))
(k 6 9 0x7b14eff14eab24a88896a2492a9dfe29e0b4911149856a9d0155b1c415461470549849a2cab5390780c5c45a0a41546498892acad539eef9))))
(br 89
(br 141
(br 123
(k 6 7 0xcf202ff12d415fe67d0c4f88b67842a7c42b3d6b27222608894288517e715584f95f0791898a159f35)
(br 103
(k 7 11 0x92a3a46936852629ea02474a592a8c2ca7115e8922295518b2cc48facb2507d4d89531cf50b351364491a4952240525428449bc88a9d2ab7101495461168520217f2538a8e86090a2d2b010a3469224ac956eff087518730718692a8095149e4aa33489a96e9126c9f0a392a6a8d2d9254845bbfc92c5c92c14389651f64a4a8955ccd50a2949f26c2d67a2e66a4a53592a355f07)
(k 7 12 0x96a0aff22e2145b7f87f93683a5441d2a292ff415175191d45d36855b90545c14a6f25e860694aa2d6eff44c0449d3e5b90545d0a8f93b48d170859e90d494b999a3f3512551ade1e294a1c945ca0224432a8e4ab77fac491894cd62e5b892a8c47ce34312a928ab8faddfea7)))
(br 149
(br 131
(k 6 8 0x43ad49a9465798f170715592942646f722e2128ba157243c4b9469f3fc2155a26cfa5c9fe4ab111211744c34e245c7bad52a1fc7115e7b5c893a1249e5a7f21296a8c4d8b94f94a1852946abe4acf)
(k 7 12 0x959e95a4d5056087b94a4c9e8af45d4645c8960a9c5192750d5a45ca76084a6468bd244da468bc464ab1162254f6112af51b3c60a2225aa3928cf18e7b0b192b044b672256224464aa3a88c11820f73d0f6468e32516ab988a9c9281664a7b3fac43f946cfa1bfc939230e305292ffa1826b5784d1c84c8ca194f053fd82f7))
(br 131
(k 7 11 0x14b82a6b1710eb516a14a9f25d0f2bcd61ec4d9253dd7c4696e52d274f8b5294953d96cff01127428a518335998a331e2e8491f1466391f87d7c4ce9286c464ab11362949b9385599d098793b22e92cb5095189f23492a6d5ecf15615667a566a4d6120ff490f646cf42550a38cd56af7)
(k 7 12 0x4f49e99d6e60a9c29d095bb3d0d1365b95a28cb74a43d96f3d53824d6e652b42dc6749a6d6227eb74f48895e9b67c9425536445252c44d8b155d0d5a26ca0a12539612b4578ce9b92a4d8226c3891a4db3d46067498fe58c949292b090b655a9d6f1f13641425537256089541424d1f4dc956f011259d95a49444c058224a4a96c256030f1259da8d6eff13d20a84cc482c058207cc1663092d55af7))))
(br 141
(br 81
(k 7 11 0x33c2259e8393614e6798c47d9eff41d6e11aff08d7fa22cf95a5493901253075b8b99aa7c99a3e16323838952243a9164aa6c579c59e48c1c646cf9388fcd447d12631626789f82c1d6f0d15e2e441d6e954366622295538b94944d96f0d58896c1c41d2b3110220e854ac940ea952256f0d67882a4a20e67c950b3b0cf40abe0317)
(k 7 12 0x33c4dc047b99e8f8b1404f7136cf57c3417238b3d6e0e3357ba2c3dcfa5c8830995c85abdcfa5698e4e15ecf405369f1074d9235b91f09b2de7a86c454e1c49b20e45ca72d646b780888a0f357b83888b5b9a44765626cb79ea1b1113626e6626ce608ed0d359ec3c95bfd0122f0731a159e95))
(br 131
(k 6 10 0xaf04c936af6789b58c34568ad0af31ae5621f5eef9087a6c51add3a26a7309d4b50a34a8d9e0cf31cd5ee9519e7b858ae49513d525ee2d55e7d4064e16280abd369f1367b82153e7d2b562c7)
(k 7 12 0x434ad20218f253e894a7b254452a5698c888ad15aa78f99e809c4265179295a23e53ab5f222256a9d0163892a4d1f1438fab48f929928cf0ce3da9e7b114aa6c26e1a8091f5693d13a53c7df221a92a753d4a4cf47c92c052ab7125678c780851a54f95bbfc8895af7)))))))))
(br 86
(br 138
(br 105
(br 139
(br 125
(k 5 8 0x9f24c4f8a34854314b253f857a8ca187792ac5273b13e1646d5889326e9fa264311)
(br 131
(k 6 11 0x2c48d04b52a7f4689558acc46abc8d83fcade62bc58cacc661a8c47c854e9315b4b9448b14aaac055a49dd6212a6f29488877a4ac4fe9b2664cd562044a9bd0925ed1a585197c6f1627f2be5693)
(k 7 10 0x4acb53112590963112663f88b1fc3f9de5a4bc2ac9b58a5f598f88d23f2f23e3fac52611aa357c34a1a3696a7625a8888d27e767f0a1a6d3b3b90ab19282c692aacec27cb19dc944ed4b4151614a7f4d957430b1558b14dbce3eff)))
(br 121
(br 99
(k 7 13 0xde8f2568b141378479d48d2564a23d864ad164147b963091627b9565a3ec619fcf72c676771167d8c316261cee561bcc326292bfd053de928508d21562112ab8384794f3d113217d88927a8d0a73fac6571120a3ed123ed4eaf)
(br 134
(k 6 9 0xf70fe4ccf72b27f3b87f28d5f4f0af7d9162767761cfc9eab21253dc85599d890d14b92762054e45d66831f19649846b2d4e234935489314eaf40884ab32d2aa9f9029312637b2d172f)
(k 7 12 0xfb30c3794e117492db2946818cfea7588f72132f30d532b25e41e8227e93126cb7d91f5392b0a1bdeba92a831f2be494fb9f9110f73b7f87b5063e7712f378f6cb27e5063e47d314965e934588f9969887524e4b2f0939294e495165730d5321)))
(br 127
(br 104
(k 5 7 0x4b9434d9fc4ee4a8393313b829fc154f661bde86770989ec9f9d8f71ee829fe9285)
(br 144
(k 6 10 0x4947d82e4eb3330cfb838a0c7c58cee4a7724a2248b998339fc897dc444ed2a928a30fe9f7d91f1bc3fa7c4e9ed16cb)
(k 7 10 0x2273b1625bccc11b45162a53fc9428e867b8cb3fa2c10a3bac66626c8532d162668b30d533f12e469434cd3b0ea9d9571f2690750c4f667112622c64b3b0c2928752ad171f3b861d0d071259da1492c467e2764ee666f286267073ab0c186a0c4c899ef1fa1a228b09523455a768558c9692c7)))
(br 123
(k 7 12 0x12b0ab27e5683c14a4847e56a70a514b6523cf6d130e87230559171f63a420a714e5ca2d571f1052ad4e28e1293093379524146f45b2e568684ed3e3dc7c27e5685246a5a762770595a4da32f08b48c63cee3e485f711)
(k 7 11 0x68877618af11acb5392f34425f1fa2875a0a9b0d84c8c9798e8498625e4fc7caf68c1431cde4ae1231d86262969ec3d92b97a4c68b0e0b0727663849cee5632c4e8fe4f53749cee421864eca307f9b94f3d4fcac26e9fcf586c709f9b9869dc8622fb)))))
(br 121
(br 84
(br 152
(k 7 13 0x8b98f4315e65cbc4588b8f88b658531266f29c4a94e8987fa4a3e57a2ccba08a72be2da2c46d331972f8698e6fb295c282b3a588b7b86f28caf037c4d16579eeb31467b8209be2697498cb1966b53a343f889a2c7f3b8519fc45bdd0a22c7b9fd96c3)
(br 132
(k 6 9 0xcb27efb44c53a2665b0c1ee519d656f912f9f895d1c97cfee24fd2f658c38892f25ecb17f117cc94a084d9d6b225c3a91a7f2d88d4bd2608b24e5e46d7d5e50445cbd970d)
(k 7 12 0x22c45926f910e45b0c8994e29dee8d11f41e928691f14e49c365e0ff3b1f6cb08b3f94f1f11f3f94f0d7c81167f29df31f0fb3f94eaf11f7c9f6930932dc8b2b98749065b0d3a47caf24637b2cfe22cfb49c34835909b11f4aa2c9088ba5b2cae292c146890b2d8647c60a7e5784a91f89a35170d3ed261367dc848fa5e9312e1d48d45b2c90a5e89abd4f45)))
(br 99
(br 147
(k 6 9 0x61a67071162ad871327628d5efb1464b87b1f66347ac455916236562347b1468b57a9c0fb4792f2529d621f6446127b11a8b4a861cc461cae0a7f)
(br 70
(k 7 10 0x99a57112bc9da6624aaf9793d5251195dbc28d5e88c5c296b33790d52586538a73dd172d15e253134bc3dca357a232bb78af4462e1553196d447d8b60f73f96d661114a9fc619f684ac4a7262f73d8a725689bdd1743)
(k 7 10 0x3e47b9ec558a712a45bdcf67cdb424ab1254a52d84794efb6193d0a5426571110a57bec7d8fbb29112bcba24a612427cbed4b6d3d84adb4529dcaf458fb0f661a943ed868f07b8388494eb195a5c95a2ea27f)))
(br 124
(br 87
(k 6 8 0x7b8f793a4c9d13a257093ed275724a9e92524ca74d8935bc84538a74d8892969325691a9c9ebee4ea324a4949fbee464fc9da2e3e0aa52a13510ab6d95851cac22c6353cf451c964e7f)
(br 81
(k 6 9 0x84cad1f08b52845cb49384a34478fe8fa6c3eca725b092e67a16c7f18653d7d13a492d14b96c249d9289308d2f96cab09749a9e3f27)
(k 7 11 0x6f2caac9291f45adc4fd3345a6c2a84d96495d5e127f08d7b88b9987db2c29e56f723e4f5597d8aca7a9b29ebf330b34a94e30c45a9c37a6e93273fb041fc9395916071a1c7c468fea72563fc25ee2565663e9b2565663f439991f266255134586324d4e5c92d84cf41b54e47e67490a623e9b4e91f539260b337abe9b3fc964e97)))
(br 134
(k 6 10 0x3043ba2c970ee8fa8c4bce228e4a53abc599163de3e22c973b88f91f45a8d2623e29eae791f6458b65ac4c9dbdc9d8b55994b45a8d5e8d09332cfe32d6a24ccb13facc7cb54588122d5eb7)
(br 89
(k 7 10 0x1268b11695a2e22e9224e46a2d2a7f1ee49c4aa6c20a34feb507f24c8496af74684fe8a84c95629707fa0845a127f3d83dd6b490ff174692542562a30519fc93a08529254d9fc892564969290a4cf60a5c5d493fa8d130b5a4bdd1aaf)
(br 139
(k 6 8 0xc14b511136619fc4d8b6a551a444fb93a8c49d464da5e28d1aaf14b4bca3969332347dc86224cc8d4be3e3ec3ed468d4bd5e8b)
(k 7 10 0x25c7b9fc7d95f14b475396b272365a95f47d469b1372f09b3f87f25d4eb1065a9d2e24c88926a7519110fecb5aa347b89b4b87f28df632c889969713688926a35383fb2c26d2e2dcff3f3dd6a14e7b30c551253ecf66183db2c7da82af30e867f25e27e99d94ae61a6c9fa9647e66104b9057ae68689a091361add1721)))))))
(br 125
(br 136
(br 158
(k 6 9 0x8d2da7f29c8791624cfe26c8d51a544588b4d96f2109f99a1e47499c25462dd5ef9075254a74d87ca8c29cb2c346b1c14eff23a8723a930fe4994e9f0873f92653b0cb2a9)
(k 7 11 0x12b484849ee45ea27f22e4fabc468c33fb1c18ef945e6e9485fa2caf31c46cfe4d91d54a8e5615e5496f374fc6196e4fe2f4390d541fe6687855d0d236389531ca92349f0fef95187ca8cc75881fd4663a5431e86f92a57e4ec2beda9b15eb72a64325))
(br 101
(k 6 10 0x24c4fbfc50d164f95227e7f2be46116a97fc842bc24e9a9f93c344ccfe1fc27e3fcee1e9322d5230c9f0a70c67fa1bfc1fe770f519232dd5ef9)
(br 87
(k 6 8 0x9389be489946287213452628c92a4df33b242538f93447b94ec70fe93a7d4648454bdc93a7c89a433f49c8c918e61279d9fd461f2bf0fe46a8d2717)
(br 73
(k 7 10 0x4ac3c9f1f28bafc4a89587a6c68a46424874edf28b9fc5f90d3e5173f88b3e51787adcabaca23c7c9fd3f22e7cc3cf7a1a0ea910d9193312a0c7274ed7e7f2770f7c90f8bb044ec9daa6ae1133b9084268e9d9fda20d18eaa43de4249e1a7f27e464ed470633f97f57063a387718d1e2da92d1d7e277254fc9d0f7c84e9832743e2ea3)
(k 7 10 0xc32ac61cac959524958e68c8c28ca9908c3688c11373f63bfc2dd1e17292ac4873f95618d0f123849fc27686ff51be4519861c45bc4e9a22ea383845c3c58a8c8992a58b1c519867f3de864ccc728c5b936518c111f3f619fe4a287214fc2a67e90bfc1fd467b85890f4e8ff4390c7458a4624a7f6187f51c5c6190f31c7f89d47a8c519fe86146b992be50b3b)))))
(br 101
(br 127
(k 6 8 0x21e3f96a51d0c14b89a2d6f2121e10f4598653d0d46f908d539ee11aa75186348c2d51ab313ea32468da62c33f81bd673b1f21d48798e7f4326e30e961d4a787c4d16a9)
(br 123
(k 6 8 0xa91f3434996b3b24e48445be68650ca7425532f21a599f20ea8b2348982fc3c86cbd3f9da4d52c3)
(k 7 12 0x4ac15e4fa9e4f0d2570503accd52234a94b8a911a54c7c54cbd462dd5ef910930e562cc4b9469f212a99992b2ccc382c1c978a7918b54bd23049c74c35ba5e8b90846982932dc559864996f235984863a9193f97a4c29e7e4ee42b709322e421fc89a4e7e1fd1195b0d5224c30eb230e9b2786849cec99cbca886fa1882a4e5e5ba2c9191d97a9c0c67f5189354b0df30f)))
(br 97
(br 136
(k 6 8 0x8d2c4484a99b9fc4d9565998e2a6470f152638a91eec79dc1c51889638a32cc49a2c4d86b29d1ac72a61f2b)
(br 73
(k 6 10 0x1434bd525bcfd270368ca9f54a8d0713a6084db062e50ca3305f21366720a7f5983e6867f22651a3489add164f49591a9e9aca3166959213e5171354c3c22c8d2a6262347f14645aa676f7)
(k 7 12 0x41c639164688b54c4c50cfe28d3392846b1e26136a331e0e08b5488b46c4c4691322d533b7b9dca1a4282a5e25f3b8b81fe9323928979aca69fc358f93fd5c2a4fe0ff4d8b9437ca0b499585fd0c2fe2f1b15696a9218eb1292a3918b12fe37257f82abe45258e8d08793b90a7516b70ff1f28ec3d164faa62646c4dc149d854afe3663c5e0e1164fc847f0ffa4a3445a362631d9daa5ee85)))
(br 137
(br 85
(k 6 7 0x524a4ad453b1c4fca349b449998e11684a4d46f927e979a2346464952f7cc9c43df20a236be48ec851610a8fa2d6ab7)
(k 7 10 0x5fa2d26f948c24da2116851133b11634676937c849be47ccbd23939c4499094f8ff638a72d449c261a126a51268b12657a9c8f95e49c25f28d212688ff53895a9c105f28b21a47df30923ad149aa4919fe46caf31c7f96f3316e8b0f63fd1ab54492306f7fa34b7588612a455e5691933346769724a41523848712a5a2af24a4ee865ba2d26b3))
(br 89
(k 7 12 0xf92224696224cd17ccec4156aa1bdc15f255288d848d182c1c27743444fe4994308718cfe49d35f228d6218ea59fcaf15e9f18eb183c5c49a1a45cc22343f95735a1cab23a7b5a9a20b54396e8d14a7b24c52ac64a18f43109518a50a5a4a1563257f88889fa4ad42bd26d17bc8c1628511a4fabe2e2867f04a946829fcb1a1a15fe1feb5345ef1b)
(k 6 10 0x10d3441eed1a88d193a7cff04b53b1fea29f3fd0a57c5c638d128cc7928a7344539a29b1f2638b5346871f434514a54d96f25879ee16d3305b68a5c7fa22429eeb510d3451793a8e36ab))))))))
(br 130
(br 123
(br 105
(br 149
(k 7 10 0x23e32e3a58a4c58a0e06d4a9bd96ab14f1464bb463e14f3fa9d0958bcca29a2a7a123454f424de424659f5561cc951b48b23a5161b6b146608db090a49b52e204849b47151b45272f2124267224c1c526d107149c265e9f)
(k 7 12 0x10313b81c7429d8e818979ac7b4eda32301ecc31bd3a1ec6f30d133ba787b24d3b68c846187b12d97c8da3070f38185994345bfcf312f63a42aba78a1c0e120977989724e5e6b13e1047d1465fad9ec9794379a2c97890a5e873b68c7c30d1d819531a2f38f8c39385b0459b6969332e5e0fa7b23eab13e24d72d102da7d12485274bd1625eb949b0e770d))
(br 63
(br 161
(k 7 13 0xd1047ca54c5093da8dfe23ed142527032561464a9ec17c953dad646236572c417d6a7b7facc4983dc0c8496ab37fb2c539455aa12908b1262a7931849ee064243dad5660f6976888191665a9cd1425f2f31965989d7c9a2c3)
(k 7 10 0x9f03ea2d3e4ec7b4ad270312b4992b2d4d14facccb20e988de484b3344ae4850315384accf658854d4f95a973121253cf5f2f32067999646c1ee6eadceccb86b0c07b5ac8d666581e5f3236191f16b4931c1ee3ed12463448b8fbe5e614e61c8c28c8b32c7b79c7e0751))
(k 7 11 0x3cc1ede62b67b32e630310314ef330cda29d46f920ed128e5999651d4616a3aa54f95593e1ecf979cac112a32cd3e2d70332d2614e6d28cb5558a32d5870d0b525d96518c32a60f68b2d5132b18749598459bc9323e54d2b47e127b81887a5c6187584a8df23ccb321243926a330da343)))
(br 143
(br 105
(br 139
(k 6 10 0x50c28cd64993613a2fcfd570713f51551a1c74308c14e88988a7c4595626c9383cbc9d9074bd2b35850cbf23146892ccb6c1d564943fa5536b1)
(br 104
(k 6 7 0x48eb67b50c979034fcf6f30ee9f94b0daaba992f95c1c4a92e4f91648cb7818791166d48ca525de6a7)
(k 7 12 0x7f0f34508ba2c34a191b13165d4d3e4c56e32e462627f79c0c7f9e641d561fe8b9790d08b7fc85033d881b2d3e13179a549083e9ec3ea7e06cb0de5b8f64bd433cd16b94e840d214fb2d621975348c3f8da8683fac606f353d3c0fa52cb48e8fa9d8689f13f9196c2953e4feda7f93f8e923095164de32d3f53989fe062ac0fb4942ac58e14a6114a752c44593e5ca629d90c941829f2c4a1a4e0709)))
(br 91
(k 6 10 0x10f0cb1f30f8989fbe5e68b050e127b498424a73dcc5963e5364c521131b5c3d170308b5599622de61128b093cc53a7b81ad450cf34589f65840a6c40d3ecb4e83dc0d26af)
(br 77
(k 7 12 0x2c425cc7162b387c8c4b8ff519671b15e1630f4a89741e4224a5ac1e1a43df2cb0c79294a24d8216a630f64f931545835713a7c962194c7095a8a74f62c53e12a672bc9d49c964650c0794a903253da7492ac5fe525514fc58a8c275f3438bc0c43451b448b1030325a27a7993be54e29cb54850d12598c0c4fc7d92be53a095529464ec9451a9d62f3)
(br 147
(k 7 11 0xa9c4c44c9daa62dc6d62b332c13a8b929478d84c5259b89d4bd4d97030d124b0d24af989825e87478192112e60c35969319649465a375383845a4b0d1a24f98e345465a8a318e5aa9c8938d4e26ab1464b8a7318de28d5648449accd12b89ea62a72d43facc1fc9d92c849fa6292c0cf61472529d6228c5196c4b53d53a4a7b041b29124e8af28e9353a2c51aadf2f3)
(br 63
(k 7 12 0x3e96b071671b21e7cb2c5196645849947233da3612f53125968fb2365c0c2d67e6893f7c91b1f28b28a529ec968facb81bcc424a57f88ea24a53e4ff0a57fa8c424f6938182be067b22de61e63456548d265b1268b24a84838a4d5e5a9467b5990f48487accf91661f54579c0d9743)
(k 7 11 0x23a5ccac8ec0cf9a7a2c8e91d59a06b516655819dff4551c5c40d961a27ca5d5616b03153819f2cb1e6af45881bfc819ec688cb7ca1d46a721e4251d819494ac87be479b443e5163dc0d2e10303292b33455e24a84be425d233e626d1297172128bc0d4693))))))
(br 148
(br 129
(k 7 11 0x9d24c21f57539276d0ff538a724e3a58d0c46cd132e8e5893e61b4c618ff30c3452e60a4ce25b89f3fda71313624da643c9f09f93a75962127b30de61fe849ecab96b1da1cc45b9a63f8b734c79982639a6518f49f87f9ee86b5538d31a6205835712b1ed5e6987b34c7a7f28c184f6305365bc3d260ee971ec98a3b511fe4251daf861c3ea29b246475313dadc3fb4d3b25)
(k 7 9 0x10f27e24e1f6d2361173f79d0c79996498a74fb4c5256d4d9a683c84519a61e64864e9722679abc5786d60c3d26b30f33f892a5c84a55a61ff2334c27c96cbcaf69c4c698d357bcd4ec712f3695e28c9396eaf1a69f8a334e5ef31e6939465792369c1d26d1))
(br 88
(br 163
(k 7 10 0x3cd0332cc7156819e6970f3928f940e128ba8c5990914f0d8185195163c949590d81a9c12a7ccf6570979860a9c93c95967f19681adc29ccb4f92629de614996c5e0e18f2f4244e5114fc5e262cc3a94942b1c4e8b942a564ad3)
(k 7 11 0x26c3ccb727061be5370f026df309799867f186658f346c61c3d3632c7cb0c84bccfec11234ed667991b212f33f9232cc84bcd3697166868c322687c25f2a30c39d8c324612a53cb64ef33fb1c3794e1463fc95094f9254256625a97254618fa85638f329c49b0e1ad3))
(k 6 9 0x55c8cc3123869237cb2c43ca365bfc2bdf24f9862d56e31d1d21a688ab63cbcc307d889969f69c4c46cfe939a62dcd3868d368818c7f57c9df224e69abd8ef3)))))
(br 134
(br 123
(br 105
(k 7 11 0xc308b4a94a93196295274d097a2e3e65aac1dc5b4f986275566587da54b5aaa17e7ecb49cec27c939d92f30c22d12ab09f2ad1258cee8a3ec8b08945aacaaa5a5dc6f27cc74489f58ced4a11f14b333ee76930975898e4bd16ab3ac4424ccb99903116cb958d11bd2114649c7e76254a323c8b11629d0934656931094b8755385f1bd16cb9789dcb41173fa294b330ee538a545c7e22f3)
(br 147
(k 7 10 0x1174d81a7c659f64c853c0ccba6a4c5360627e9965b0c5199629afb27ecb4982dd6c9fb2d873b23e126719d89d2d596ab0a32cd3e22d3b266cb4984ca2caa94a5aced861d45528c448eab555c445982945528e231355860a9586f9)
(k 7 10 0x7da064ed264ec9cc0d86304b325430e7ab565c745a93b4b606254538f7452d5964ec459472f7dc4449a5e2762cd17458f8578d142546639ec63a9e5af3032d2b1d1f7110ea7dcbd2619688ad475618cb0c39789f96ac365c743ed3e4752711af83e52a9d09746884a4ccb2628b7c8cb618539ac96a62cb12d4c5f28baf9d5e6a9)))
(br 143
(br 105
(br 121
(k 7 11 0x952954149424cda32cff451164cd253e955495725254a1961aca3499d4519265785b45a24b1a2cbc6594e5c8459a36511711a2cf4458b192a5e24cb94967629cd12c48928268cfe8a1172f1273b52c849fa8a1b56512629cd14bd14ea1bc9fa2ca74a822cc2932c54b59)
(k 7 10 0x25ec33b2ad624ec9faad3b1315625c55a9c57d565855b554a59da2627110ea1d425cb73a8c725588952922ae82a525e58c960e156a7344589453ac243a8a3254975893b2589c8ca4851a4d4a163554a94b92816d3e51cec55495295124ea2c588a52dd2f28d124eaae2717))
(br 147
(k 5 8 0x13b24a2fd27030b709cdad16930b14b96aab89c4449428c9d92aae26f9)
(br 91
(k 5 8 0x1f2cb0959e8ea9324644ad491887c8d968988b79892c8c32d331d81a744760689849c4de6af)
(br 175
(k 7 14 0x12d24b0f91acc5185993d31c8e1ecb12e2255e2bc976581f95f454252d21c9f1338890991a4c9685fa294b58c5d4632c9d12a48eca4f49d8e8ea9354c4c9ca4a495264940c73d9d65a2c49392d2e47031a25a93b13acb051a9e8a90a6c4dd5d5e1dc3ba5c49858a94c14d9967f0de5053d4852e3fa2e6648606f3)
(k 5 7 0x51c8c92c5ca28cb48cf93abcc32c7ca2de69d196476061949dd949d1f2758983ad143ad65e693)))))
(br 153
(br 88
(k 7 11 0x294b320661966c720679a5c516262ccc3928b34a94565b044b5f25994a3e53a29ccb20653a948786581c94398fe956084abcd2e9b22eb1a1224c49aad2e4258e44d033ec9b11a4993ecb6088bd547cc953b271861946d4984aa4b2365adc1b54a13ecb89a460c13e8f325276a516e758887724c4ed4b118b8970973b93c32d2d8493f45e8a529fde6d3)
(br 78
(br 105
(k 5 7 0x25e751254981dd3ecb89c744ac5c494b93b89886f5cd952f498496627f4bd96f3)
(k 7 12 0x933ec3b926f31258ec0c4761ecb13648e0612a7740de61e70361879a5e7507597c4c7c81965efb0cb138ec94954989f10f499134fc743fa5ef365aa47983e557133ccee1448988ebed2a6d4989b2be9f97ef3476062433f10f9fc7443cf22e5094767f2365adc44d565548ec947ca3a954989f24aa6c76061e487c759727))
(k 7 11 0x14614a44a55a68dc5c519561475f798a37d897a27252948ba5e7569845c9c2ad162953ed31a6fb2dc441f365879276092e234a94bd0f51897d9451c4497bcda6931865b89f2de221f64dade4679c0c5b9a64b86f27c87608549a73f156971264f90ec18e89f4fd031565bc3e462a50f0755496f137c8254793fd7c12e4f69cbde6cb)))
(br 158
(br 83
(k 7 12 0x182578549ac9516e792c2630c72765c8c91857a222bc4aa5cb565d7d1a12f3aa4cc310f7c8af43c4fc9e46cb5485496a45b2d6e15e65c8c469163ac45a71311649d822a546699235784acc4c10a998a3af90af1f64f23658b54749fa47451823ab4e22fb0a322cc70f289abd1a5b92b48c6895e65cbda6f3)
(k 6 9 0x12a65c3c5154630cfb21248e8a96bcd8e8d21eb7049bedf23ee4727186839117d8cb24c75255e6d3))
(k 6 10 0x972129690245d6681a8c4452d7992b4b52381b1c31c9722e49a8e226589731c65926a34685193a930fecb7d93b4449d8eb2381c9c65a36424f347606b7)))))
(br 146
(br 88
(br 105
(br 74
(k 6 8 0x948b35ba770320e29e07230fe818659fcc740e12f30a1ca6067d852c84c707f94c0c8537bfc2ac3fc1e5a9d8638ff03948839ac9b2ae3f17)
(k 7 11 0x26c3063e932467987f47dfe970c112188a95f610b177f8ff0c72345c3cca6069f123052cb4fe8fc5e0e0de8d11a7f2468bc7e060ee7d25c8b852c452914717ae8a5a4a340f6a5a4a15feb30ff3f81ee5f1122f1f51881a954e44c919e7072764449d92155c7cf21dceaff1fe8fc0d2e2af2b2ad033fc25c61a8cab83a061ec3dcecab7fd250ac7))
(br 99
(k 7 12 0x25a9faa311425032061e6854b86f4aacc222fb47b0c29e2240e1223e29c6b7fc0c84bcc848ff60bed4607d3dc8c20696cac8fceebeff20683a8651c5c40cc23ea12f35994920f2d2670307b7fa1e444a5305f74312343e9248e5a0b32b3ee2243c7f81d45868d0fb4f8fb8b96622e8d20e878857da3d864ec2daf9a396cfb212a39ede60f33ca5c798ee9522e8e87d7c8f344c9f166952aa155727)
(br 81
(k 7 12 0x40c3cc851d3cd170ea4293e156858fbe48b88b87718e12fb1e624d3b45df7277c8a52363fcf384a15663cd234a42368498d0a3ca5c1e50eb325a0c349116a2a5819fc4243ee8e79a2e16c8540ccbaf92d424cb8f98df210f23212f314a60a5a52686ff1033fa3f1759a341d460a041e692a581847abe3ce5e7fccc212632960665c7df21ff1d4243ca95669b)
(br 75
(k 7 10 0x9593e49df2ab14e212a38a78fc9c53a0e4b613337cbcc13b4fa148d49847de61ec6f7f9dc47d297f9e6954dc0c49e3e2acf33b87f4a92b4ecf32871b28e9d8f94755647c7f79c9d0a20e21e073b10743d272316f1035268b2daf86f293294ee86ff21222284cfd03a2bcd1ab3)
(k 7 10 0x10f4d8cb3ccff2b083b2cfe9f20f171e6898f33ee8e44e66212f33fbe445d3e1294f9ecfe0e63fc1c7d986f910f949ed6e07f94c1c91a527b0794fe66f94dc0c4ed3641cff43d961fd3e30e2e3ec117499fdf61fd87277c883a2f27236939337f9fc91a2e45d2a255494dc3d661264fccc59a344a89f2d9518789199d0f09f21e465b8f8870679d9bc39a7cff99a6e06c1)))))
(br 83
(br 143
(k 7 13 0x63c8c8d996ff052c86227cbcc1ed6e28c4d9ec94a7c1ed964d8cb1ec9b3cadc4e95251a1e4628c8eb04a1a962e12eff45c097a9a829b3a93af990c0c3fd171f2f3458af08d689529722e79a2d262068b9f27122e5aa4640cf640cc74b89748df28d1f2b296a52e46a9518c70c7275f3272dd566987fc847fc0c5b857a069f98cf32127554be59713)
(br 158
(k 7 11 0x196f324632caf79c4c658a4aa4af32e470f0b59f952ff0ea22679a5cb521ec14a8d34f92330cff27f13182fb54879a5c7db045c9a72363c4415e2a597090fa4247daec45f615e65c25e62bc5195e65a34b710965aa626f9)
(br 148
(k 7 9 0x11354c3c7d8c7344d309391aa626af054c3c525531395b2c63909548cb14a60bec63bcd2a43c4a952fb979170aba195227d2f69b1e27110ff65951519233fc2d67e2de1f4b218b71f66993f17196a1bfe2703)
(k 7 11 0x3e62648e1e93226919e60755496f137cb2c48d566184fb04a53e5f6294c73e5e631cff1827cbee5e18e45a9452bfc34d4afb908ff18ea5304f989c446182748760b0cb78e893b0c4eaddf253de622c7c92f217f84396f3f43c2953e1828787d2e4703))))
(br 78
(br 143
(k 7 13 0x1133cc4d9a632d523cd130ee4fa0e98b4dff21123878d3838d37989b13e3fa42d37fb444844dc1da717242045c85a64da5c6993651b044c6427b7f8d30d64dc1cc18b84396f410a365a7c4d8875b9a67b9183d9176089916e549368791d2c4996e69c4e3b030b728e2644c5b8872fcff4b22f210fe90a2c99a429b1a234536a3818ab28c3ea6d170a393c4c90c0de6f9)
(br 153
(k 7 11 0x68c3c8789b2424fb4dfe9705258665aa61e17e89aa5fec1069d95e6958cb1a665cbc43cd34d926c3548c312d799fe1ad8697b4da24fc1c30d7e4b84db05fe2dca5b0c54a7e4610e8989f24d7e9707f9bc2c902874d86f21c4fc4cbf54b063b031465592b7993b2acc37f8c32dc79a5e9dc9e0e30cab186a914945ade261134fc9c21c8992d2761aa46195f4fd0e379fe9b27e3ca2627e9b22cb928ade06f9)
(k 6 10 0x3fd071963ed2661c3c47536699571970f54a932b20e879a6d121f1717e0f69522626c8b0a27b4aadd6a24c45926c326c838f6b787843a5c21d8642487c74f74b12661afcfe1ec618ff3da6d4703)))
(br 143
(br 129
(k 6 11 0x16e54df21525b17ea38bc4c56de61d4d38bc8425243ade3a3043abe42cca5b68c128d1a8e9f339152609a6304a551a7e2e2a43f98247552951294692954a8e474b)
(k 7 12 0xaf28c4b946cb15b1ada28bb4c0c14a9291f51d9eace470f1461f33d13f4b94659430b2d16579a7218885fa429728caf0cb90b4e0ef30757ca1e0b61d696f92470f5491148cf30e246d243ce7ea9345211522ae4ef94b87b0f66b152909f2f3578f91f2711f28ba344ba46475097caa54713))
(br 105
(k 5 8 0x10710768cbc27c45d4a919fe0645d2f2a47f83a547d8d183a2ea3)
(br 81
(k 6 11 0x81a2e22d0968c4c7da0e8793e8b89f13f138191340da23447dc5c9592e11661528f7033fd448b8529831781d0c83860a7e06878aba1f2b40e12a9)
(k 7 10 0x10716668c4d0f0455fc0c83a268b87dc5c256a2256beb38784fa544fc4cbf81b0434481903afa343da1eb7899031033ccfeb35fabc4cc5b6133f7d8799967dcfd338393f27e17cb33fa56064f47d99677878a2aaeaf1574fc0c4fccc399962132b91c3e26a9)))))))
(br 142
(br 123
(br 105
(k 7 9 0x55c4432d5661c4c8f92d1171f7f8c38993b44cfb88b1c7d84793245c44cb89c846589912e65aae132b08b48e7206127516c38989f958932729d94a3da7df631c638954ca77390c34f94e3ed275732e6303)
(br 84
(k 7 12 0x28c45b0c0df13659f630cfb9da4c45881bed2628c8b1bc9f24c22c9389b0e9a081b05f69313d127618989f0652fa4e62c39d88d916b323646e26c315191bed0e85116658cb4c8cb3788dacd0e40cb312f91982fb10f1f26f9786f9db2d2695081a7c81a1d4646cff5989ec4503618a32cc4587f59b0d96b5)
(k 6 11 0x30ccb1264598653cc38d9970319681c7c10a31d2b3181bed2b063a0731ae8a32cc1168798c0c60a4d2a196877c83d98630df6c740c5196665be6be8d2567c8934ec51d4d4eeaafb47e0727)))
(br 143
(br 129
(br 137
(k 6 10 0x969828d2a62e931a66b051bfe86698d32d56e7b129498b54e8a296aff28b1716ab7448a722e931268d34c4e96ab79ca2c549a629c5aa34a934dfe29c9d2d56ecb)
(k 7 13 0x34c9b58ce469b2c26d0e9489328c58a2e4591751851c5d268d1a221c5aa64ff45d2a9b1a21fe639ed2ad328a4a96ab79c8599f35f1163d9f2ff0aa96a9d2251628c89258b0adb391468949c5e8615244a643fcb7aaca4aa94626cb74e9435aa1d974b))
(k 7 12 0xb710e932c44ca54689f22d49d4d96eab09354855a55f2cb146638a1a46c716333599292acf96584aaac4ab451769bfc4595613b0f688b732cab9f82dd124ea2c45956a334e2e18e4b9825189da4c89275162a4b710e9da2d96554b755ccc4993ad113a5798e155a1ccca1d453951c5df313))
(br 88
(k 7 11 0x14318e519571108dcf52951b2c50d4a698cb0bf319968514e95b0c0c4a9f240d6e2ac99c851708ba7ec30369c4c91a0616f0f1fd037c89992749a551719610a7393842cf61ef940d823e48ba0650d27173517ca147ca954613e45d2ac113b4fa95a6182a5254a8982851114fb4d8efb)
(br 83
(br 158
(k 6 8 0xf908b4fd53130a94ac3c639a6a286092363bed2a24263bed6b112267dabc4c62623622e7eff9595f1522ad2a91c3c46d3f54bfe4221e36a55f2cb)
(k 7 12 0x4ad657d860be61e930f9485f62427cd8627110f97d82deaaf989b2c8b917459174d82dd3a9b22e422645b9fe87d369621cb56589306f65b0c51bfe561969f43df6152c345cff116b789c0c14b51cadfe898af32df629a4fd1c50e8e50dff2b15e7f91743cff68c4c2deae1968da56a244da61fe95146b5a1cc60729))
(br 78
(k 7 13 0xa395b2c65c3c5796a24d2a65bec2bd0f45d6e45da71309532eaa1fe68a54b59585aadcd3898346ae9504aa6cb7a1ad663030ff9087fbed137c8b932cfb0875bc4e0610aff24268bec5b9722de2665c0eaa32c559a6ff16e69c4c558f955d263e67665bec55d434994665845a56a19f68724caba866f4d83fcda8b2aafb06d45c4d6f034a887b2c27e4e4d865cc450d17135bc0d6b33)
(k 6 8 0x19689c3c44c95295a28bbec28c32afc60a568612b4395836a86a513f2fe8695988b717e57d0e2703))))))
(k 0 0 0x0))))))
(br 90
(br 134
(br 91
(br 129
(br 128
(k 6 8 0x439ec38b045193f8da24439624ed4628c8b4ab3c4d468c951b5184eac487658afabcacc3d1f4fd37232426093f4ed9e0952da0ccb26e46f3)
(k 7 9 0x20c659dc4e8915389f419948393f6596141cf6951f6892469f9824fd12136799453a26d0921e4fb0419596145373f58ccc5891228c65936b1566461964dac491d65e61369d27e60ac48982c7c4493a2744ed650e2760a274a720c895884fd624eb2c8b4a88b0c1369168307b4ea54d108b28a2546cf))
(br 121
(k 6 11 0x1330898a9fc458449a31b51b3c9989fccd1b5891b0d28b67c4419f591221b6b27f8d831ab31b518cf23467982226acc54cf8da7e6945c7c8393d9f915266cf45b2c418b1478ab4488933d16af)
(br 125
(k 7 12 0x60a8c4564e87c5c5183fc9d0f608c1182c348e2a1832743e0227c1a53a405831d99845ccd9f3b2024cd9e4cd1b91b2c1dc9f163178a8a344c3051551a2717077abc8e021a32367abc116899983fc6caf5891b09545ccd9f11)
(br 137
(k 7 10 0x8b8093a771171113a2748945c7c1168dc0512af0ee88b0c8b96243e2a24eabcbc8aa030f3b88b46cb18888911ba391748eb70111315578af275151624e94ec10c13b91145a2e898fa8c264d6254af58845a548aa02999dd3a22c57d2a45cf54ecb)
(k 6 11 0x2bc40499a929d33cee8f8cf4055f0f23e888689ad5e47c68abc27cd157a3f0751c6c2662262b0f9d8a388b0c9989b12b3d22a80a662559e779190509d2a4fe57c8e0ecb)))))
(br 147
(br 101
(br 103
(k 6 9 0x5989531c8c9e8651eec212f612a658c1656f728a2c66a11aa7132469c47b9627d1ee5192a58996c24141ed3b1d2c6570309955966235461cc51966671fd2b07)
(k 7 10 0x3dc4154f1310f4aa2a416022b640e8eaf09b2c92a7f58c8c47c9b23e954e895539474fd1508f43d524dc8c54c1d6254d2f12e3d9671d0ee83c45eeab051a0a7f8081fd471d4153a1dc40cee9b1fc3ecee8f58911116244991d4b13bcbc1ee0a889fdeec3))
(br 136
(k 6 10 0x28cc12271f11727d464cd8647ca941d56b110525447512a32c606cf0cf04ab3e06899ed4633d6619e5994c890ea5887d44c4d562c43f88b37a2586f7)
(br 129
(k 6 10 0x3048093a58a8c518c1588c17bb0c4a9824953912a17d0144c6d46cf13a5898612a23a52cace26889c94512a367c14292a38083294ea367851b3e0e2c4cf14658c058323)
(br 87
(k 6 9 0x19e7ba4626626ab22e40460ac646fb0cf82a2633deeb313b8d89da7cab7d844b3c8399f1b1571382915166cf1475889f1c62a67d644f84d9dc9f97a37019188dc0497a371533e2ea3)
(k 7 12 0x1131f6c11157da8c2c60e13efb1370f60c8c518991164ea8d0709f518c358b066627cb3058b05f63d87db044e9a53ea30a392a36455010a33bac50560b0cfe28d9e0c14153e67a8c2665e1dd8283b0def3b04d49f5989f51c6c55c4e0b1f)))))
(br 154
(br 121
(br 123
(k 6 10 0x11665c5467a0657ab226ecf9dc6c0df4f33e06166448fa5f0dea72b2449c55e4543e8e2af4bc1f4714bb3d972b095318af28c658a9559467522ce213f3ecf459916898882a964a29228d4c9831f)
(br 103
(k 6 9 0x10956495a370512e51905236a38192b2568da8d5e27b1f4ad97530cb4391140c9eb2d2a2bd3d08b46e3f5951d0407d99b2caf9e89da568dabd468d12e4ad464589fa2d9628c38a2d5f2f)
(br 128
(k 6 8 0x2b33f09d3048b99a8ca7a7e53d3f91a3f0304d8fe879f9058f89fa2e5ecb1234fe5e2971747c45cbd46af)
(k 7 12 0xa312349547030fe97b2c53e0665a5e46c99b2d119ea9c4d9a216359c6cc19e93f264c113fb093f46caf22cc1b4c14519828d95e45cbd120cb60d4c22e5e51a34688974fc528de29ccb34a7ec145a6d3b1f1461655e6591f32c65a542768122d5ea319622d5f2f38897c7ccb23e65a1c8f8632955ea308d65a558315))))
(br 101
(br 103
(k 7 11 0x12b4cc25446abcee3f8954b89ea568d0ca9ea567f51c8c439154a8b0c6caf58854994889f44ca22959ebec8f92a247015189d828a728d6303081a671d1631bb081f6375323a3ecce7a4ccb127438c1656f711b3dd2a5788d599314254707)
(k 7 11 0x7f839330e2a37b8fb146f797a1c838b34ce1e47480a3a710632ccfa38c45eeab22a8093f41c9fc0d0f5884f4b1276c31d0fa58c45eec327e525615045596331a9e1e4f45593f4bd0e9d0671de1e478873fac66627a4fd3a58c3c254874e963038f8608e30f8a82c2879fc0c9e8778288d26d6230c6351c3e0323))
(br 129
(k 7 9 0xf70c311258b3c44867a2636f7889ec8092a8288941d117ba644e923808cf828c37b88793e55e0248e3e9b58b0499a027b89d2c5014f8b13dd0161887a7460c7c2953a5798301918711067514e4aa7453ac492c042228dc76de80a259ea3)
(br 125
(k 7 11 0x23c8aa46a3162678f783887a74f751cec4189fc044ccf42ad1eb19193b2ac80c8c8ac5d46af13f9e83dcfc3d9471b15651ccd6220c45ccd9e08f1c5573319e1564f99f339789f8da0c27e5ea30fa44b0def11)
(k 7 10 0x1ef0f1ee9f19e9dab31f0f74f88d2259e33d158babc528898ec4447e4a47d33838f7159389331f19e18d627babc22d13118daac48c57b3d4622a5387b80c8d822a71f13d57b3e36237052771512b57882abe36cf83820b535783ecf622445564459f1b7bacc999ee266c113f22f3358c1cf79d860ccc20c71998711f4898dbde22c3)))))
(br 84
(br 101
(k 7 9 0xeaf706d809631d1ee5887d27eb188b0c809624045191e3fac6bf2309799a2a4be0240d6208fa69944b8ff0722b2b7bbcca691a58851cbc4a9468d08fa6ac6be1a4459461172f7b9d45391eb18889724297a2c4b91ef779851c0cf712a26659bdcfa266f7afcf4468f747ac63acf)
(k 7 12 0x1627baac9799e7b92f46e3e81a644ed1f207099193b47e2e0b14ed2367c0d1f8d87b99f3b2271f97a8c4f56651962276a333cb18bc1c388a31fd6230ca37b8a32cd9e3dc58a02485ee7f1160b635ced2b51b3e060b19dc8458a4a38d249fa361464b9c4997bd048a84b9ee5199e71264ea33ca358d663ef307dcf59e0e2ab14aa315628d9e28d8644ebf3d7b87b8ca8f28d6311))
(br 77
(br 175
(k 7 11 0x45cc308fa02b31dd832326682a46cb24665a2a27b238fc1c919330c199a031d9d91713e58c8ca357851a9d3388bec32d6220e4164b238f8929578eb04cb80c0c8a9032be0240d1f68888a3e819ac29e668f91f2be2aa34583391618d2f1f12e406066f1323d93f589fd2af3)
(k 7 13 0x60a02fb186519961833b80c0d1f13b8fc148790181843a0aa38f899ac48f9254ee030311f455015192a82c3d8247d0f6584fac425d6282c7e0f2310f2bd1f51828e7657c544a962829471f83c5c4967e2bc6595f3f8a844a549d8cb9fc843fac6665f422683210959f93f4551759206224b19fc163ef3))
(br 121
(k 7 10 0x25c80a3eaf2568f865a2e5e899ac808b34489eb2d03678cb22d4e9518e818a76587d224c732d5eb10af32cb32228b8fbdc81a22505458f91f2568fc0c8f96c8f8fe679a495abede112633448b3384ae2aaf47e2ea3)
(k 7 11 0x12f3051140c3de223de0e44d15227013dd82b3097c7e2613eaf7d8cf819032bc8fd664608989c7e22455112271f8ba8c1ef1d9d9010f72c501609471d81b0c40499bed033dd0e2c4f76192b3ecf727f03678b125ef78891f0c13f8ce5195eb123e40d334fec21f481d6562cf0b13b9619ec0646cb)))))))
(br 142
(br 104
(k 7 11 0xaf3ec8d8fb8093a678496a22762f138f8ab33c67c6c3d9571322e1c60245c9b4ebed5e2742763e80c8c8093b170718f8449c4954c446c0636294952128da343fa764acf81a8c87889578af8d88929c80a3ea310144abe2628c7f22c4cd16cf01c547014499eaf7d84d89b28e02891294048945a9c54844a028b4a8af2028b1131b51b3e06b7)
(br 128
(br 129
(br 101
(k 6 8 0x2c44d4c69fa1cb0a4a26cde18e9ec310e18c873d8872269944adc368b7909ee16290a254e3dd214b8891354c9c494a344498d4653c771c47d06f4599552cf)
(br 91
(k 6 7 0x50c8d8f6679943d8956088b28c1dd169567d843da362bdf619efb19e9fc6d168911f5196213facb04894aa429b)
(k 7 10 0x9b1369522e18d9e152a51164ab3e9e30d1747caf4da8ca0a76678a525ccfa7851c5c598951948951b3e862c453c6533d52a30f63793e22ca367a564e48ca1a63170ff3b4fd371b044aceae45c4a946cfa195729c7b9389d8a3255174f2241b833d2aa322cc7619a9334fc58ced4309d9f56251cd48f8de277574fa5536c1)))
(br 101
(k 6 9 0x4cd1b0995b99efb27f13136ff14622ac37b88b12f1b0ab4bbde4218cb129c5894e89adc58aae7e484a3116fb3dd9ea90899f8cf7b829c9944cfdfeb3)
(k 7 11 0xb7304a3182266b733d164843064f1751bec28cc397bdc305ee28c4a88d59b04b789c7c4fd82558a92cdee1525b9372145c7face3623451a36a92de2622c45a8cf719e28c18ccf8dade423058f577da144d5668d846c5955c862624667cbc4f88b5bc848989f205471731df6af)))
(br 92
(br 101
(k 6 9 0x9d3dc4c8c6cf0cf31867bfc3191af795a547f8619570f3fe2a12b0f6792b15727235eeb30c347d3a7b955254aaa5c9fa759f03)
(k 7 13 0x13e3dd8f1109f67abc4d53e46ca71117db3cf731aac8893a46d117bb0c1fe7b8829ee95a949567a147babe360cf4aa42ff44cf788acc3f88fbfcf7598445fe7f4a927909152bc89c7e2e47c8abee6aa3052a8d3a1124ea8e3e7b810ea559c6c7b11b50d1646d2559a659f03))
(br 146
(br 74
(k 7 9 0xab1573d2271f137032562ae7a40e52cb1337da3e3fd961fecb28c609293da6cb781a7444c54c8d5631c4db05f605960a6e061ff2b1825ba470365ac48d89ea571b658ab11b9eacca18b39fb2e1e1172b7d88da7ecb0cb28ebf2907f65929518cb5ba7606cf)
(k 6 10 0x11f23e94c0c519f64ad662a5051352a6c2a381b3c206cb82903588cb274b1408fb32c871f73d27481b3c27cc77d8c132ccf81ac66a32c658c352ac459858aadf681835cf446d1eb165b3d527d))
(br 152
(br 68
(k 7 13 0x9ac6c236ff3de5690859c3e6acb0f7618215670f3fe368992131df76f08b4d9133ed6e33cf76588da4232d1b9ac3d6644cfb6399c45465b3c8a81fd5f9fb2d9eb331e1e033d2b3f59b2dfe4cd1533c28e569512ac77dd0c4bd1b3062a6795e16f138fc5c19f1b32e6a2548d8a7459367dc5d6e1832920a16e38a2c6351860ca53f146634ab3e8703)
(k 7 12 0x10f3ec236ab548fef72563fd0f4ac95aacb38d92b7db3c305f61470f1335bbed3a3ed9e1358da8def3b0c15985ba9c9d89c7c304cfa189b3043b86945936b74ec0c7d9fe1fe7f1661dd56a97b89aa4220cf44bdee8193d1ef517fcac9fa1e81a6d4e2564b1ec871fe81a6c99a06b74e91540c50dfe81cfc8789d819dc9a9439085d54cf45493f3dc318de3fc6dfe81cad9ecb))
(br 74
(k 7 11 0x4d426e1e55cfc4fe227bcac156a733e231b08929d662c4a75496f130ab448b767895b0676136558ab63ac427cfef711548ebe55a9c559365b8a39598e890224c7339ab3e22fb1ee7d90f0b7162ab54c4e7e21e45adc43d6e7f8ff8aa4614331c6d9efb9089f93f16667d4636ff0b33f8b33e8cf54bde56cb)
(k 5 8 0x539fe7bc4c5588a94f435b99efb09ac44c15382ae6b0f3fd9689acc879fe8989ba2653c45f6c7)))))))
(br 130
(br 78
(k 7 10 0x30c137258fbcc5ca4a1ecfacb1561dc4d224b951987170ee30d723ea7c26cb75588497234c6d135186093f92c7de64c52519e1e67b3f892ca51f0ba34cf5372b65a546596e49c8fcd572136c117233d2acb09b27c5863e679ed2ab79887707b4aa6c3b8f39396e182588d24c4911a4f6954dc7c53d961f495a564e5bb3e4b03)
(br 62
(br 77
(k 6 10 0x2da7b818cb53c9432d4f3d1623cc1ee06b1929a22cc59c6d0732c68bce7b1f09f31c33acc2ccf64fabcc383842cf6366588f95eb3345e701)
(br 101
(k 5 7 0x1ee1fcf76189ea254eb307b33cc34bc0c7b929678a7256cf1fe7a19f254f56295)
(k 7 12 0x4959e7b08f2163633cf70cf202f783c8c8091b67d0ce219e7bc1d1b12a68c4e4eab19e0511a52acf1fc3fcfe9f9e84fcf47b8e27b888cf2023dd1b2bd9e71042c6ea610b1b4f9fe0eb32027bb0c3dd6647e0668868bdc3db3d011665395e33c81a9caf3d986639a868bdca711640cf6cf24ab124a68d353d9384b94e6918eb130cfef3)))
(br 158
(br 104
(k 6 8 0x24a7ba26a309f598cf27c7f518854dc6c2bca38d8a389adc1a44fc67c6d23258f81359e3fa5c7b99e3f96ea326d0af3)
(br 99
(k 4 7 0x80bcc3d83dc1e46619e67f2029b)
(k 7 13 0x29c9391ba1aac7f9ee5399ea321e7ba4ecb0f333c7b5187bd4c87ac5967f2364bcab183238791b7f9272b31b1623fcfde69b01a5471b44d2a5ca7c33c898d8a712acf236898788fa2265a54888c336a25ee1868993828d0ab914e18d9616c3dd86cb146489ec9a891820f7958b98d9e67b27d0a0f70f3dca1aa31b8883fe367bd4c7b9ed96953f841d1b3ce3e8940536b3)))
(k 6 9 0x8dc1c83a563cc3fa8da2f72065c8af14a51c0c28d5e81c9c51adda2cf22e0e258d0cb74a90746c2549959bcc7724223ef70c359c3e6acb809432dc518f30f33fa8dee67d35a26d))))
(br 138
(br 78
(k 7 12 0x28cb732c8f8b965bcc7981ee1f233fc0f72b92bcd9643c5192365bfc6092b4fd1f0979fb2e4af34d88986979c956e9514d25725519821f69aa556e9f0b729a92a8df6136c12dcab30c5c92a29a27e4afb3ba8e768f8a6a4aa3112f357c5c237175183da8d36d1)
(br 70
(br 74
(k 7 11 0x41e2efb25e8d89b28cb3838b11fc51966cf92863936fb60cec8b9131fe8bacd831f13f3063ef31f65c8f39287fa76b321234bec31e86848895c8a734bce7b110f307392b3e7e3fc3f93d4593d7bbcc9ea0ecf5992333c7bbce56cb)
(k 7 12 0x12f88cac256a359b3c3058e8b8ff3cc79b0511222287233cd82c79ea2428cc308342bcccb5491b2929ab04cb10a65bfc4948926c4dd767e23ea33de6a9ebcd6641c839dc4d986599473b47c08122de74751abe2f010af798c34f9070f788b0c5392b7bbcd8e236839e63cd96871e71320e889964fc8fd242be9b2b79bdd66b9))
(br 158
(br 136
(k 7 12 0x2a4b7067ccc34c3cf765a3613e697d9e7350f33f83ce12489fe86549743d9565b85592ecb28c9b2dcd21e7352767999c4db0d6607b4dbecab3cc4db0d8e0fe690b130cff43116b736a242cc5992acb30cfeb9)
(k 7 11 0x25e2dcb9a685d0bb1f2be4a6085d0c6b312aa965c3c9298227e3657996fb068a163625582f708dadda222d1b9285d8f91b20e22d6f2109b7da373f4284aaa4a6c8596ff10a2e89129a60a245d0fe4db0d662023fa142eabd8e1624d96e25663996b116663d04fe5d4d52af3))
(k 7 9 0x7fb448da0e23eab979e64bd96710979ee710a34fa4250dee7f5cc44598a34be2e4ed1154895a8d2f6789f44c519e67bcac63a5e3d93e711f62ce0e28d967f5c8518f74ac51ced67070b77fc4c27cab8394628caf5bbeda34d))))
(br 78
(br 129
(k 7 11 0xd1679624abcc0ff90ae53234495798950f6b13fc8389593bcccf6585f1ed2933c4cd1f5ca9479b45467f14e3b9135c8a368a347994632ca30a3809ec65bfd173b8cb3fd170de9192ef32522bf1f091af82e946db2991923799ed2a0c27b1213dbcda29b0ee22d3606945d9e8b1ec91a2e32d9e770f61ec6951c1c8f8b1174693b8de3da6d2ab7)
(k 7 12 0x32c6596eff22641d139da3e26c49d3f83c7de623e5b8fe93c1c5bbfc41c3fc3e460ff077997d2369b7fcad969515661a2620f3b10191abdf67fa7c2dca37d9019d851a7d5e3ce3f1711748d13518a311b7fa6de6d1))
(br 103
(br 70
(k 7 10 0x20f1725484b448d92b23ed1518a37f8a32bc57cac45e964d67b1b83acc4595efb11f5490915f075993b47da2f3095c6dfe0e73f27ab3162518b318ca34acae1e146a915e254a394ace0ecb0779a9522dcf3689312cf0120e22cef294a9614a4b0c0494a544c6528da12d1518770af659f465a556303)
(br 62
(k 7 10 0x222ab222f320e18e1ecb08895f357da7c48c4ad0d2755c5c1fe7a1358d8ff3d24e32cff074aacc49d354a89ab2c49d96a727d630310f0ff9ec6c2c50afb26639c1d5612b075994b23f2f296b37995303fe373d2b8d29521e43d2e43d172f0ce3991b43d032554e1ff1b47ac596a9)
(k 7 11 0x45c81adc59a062c657431e68190341d6665aa4b91667f8a928de62a4a528e06d10799f6878ce3fd274d636910f332cb79fa36694a8ff212f368865a547fa1eb33444a96668c9c19695798ff3cda2b708da555622df6599091294bc3fc8e1e46e0e46dfe9565aa4bb3d)))
(br 88
(br 62
(k 7 12 0x55abc236f34d8f31372313707559231fec111b4dc1d96950fe44cfb57a7c5289b07fa2f1b33aacc383846d36a57988f2ad0f08d8ff9f99d570765aa45590720f494ed861073dabde6c703dabde661879abc91a9d96061db646cb2522467f9e6579fa124a4e60b24051f9ac8cf3579ec2c8c39a9173fc734ab053703)
(k 7 11 0x32d031347d9967f9e632cf39f87747caf8b8aea2e7712e5981a3426cb731df641c6746d563fd23658c7798fb13641d2354aac8391b91b2c4ba5611132cfe9b2de7e63bccba0b7306069b23e0aa849ee06f320640e0e60b2d1a95))
(br 83
(k 7 11 0x79a4421c919fe799ecd29523e2cc54c4c1ee564d87b9ebee221354a936c1819270ce45a4e8dc7c89abca589b3dc0de61233ce6a95247032561e7359eacc2cde6a92467f884a55217992381a6d967d113598b345cd15182be467fa2ea38185989581c8c8189ea5566ff6591b18f112bc44d66cb29e4a901212d151c0de68d)
(k 7 13 0x51865bfc32d863dbce427f09b81a2e47ccb0c35493703799ac57996819034a865bfc3456683857a6cf6f3909475d2063cd170f348ca5a78a5839370310981b454628c4a48759c3c4383fa1edb0311b3044dc1c52a8e071703facca38199657bce9634479c5e5e8d1f6919e60d15cc6e761acf35784d9f45192e1f646a908d5c8a93eacd973d)))))))))
(br 130
(br 78
(br 105
(br 92
(k 6 10 0xf332c991137ca072506b5b9471712e32c41d6e6f928a38ba540f79da068fc85e644c44c7d035b87fa067f12e47cf72165897c4c97bdc8bbfc979e692c7d468b)
(br 74
(k 7 12 0x9345c83996428c18b827bcc2da14c107f83b2e4ab120e6590a23ef345841e3ea38b81dc908b71f839ec83a1490b2c3ba8e4aab2062460e24aff44c8fc0d161ac98c549dc049785b9d95645c7e2eb704c51d919f3255b83793f1f13e2dc0c4bd0e4fb2d82a7)
(k 7 13 0xf655c7cb111e9ebe48b1969e8cb8fa7c3e9f232c81a644f9f281a9c459134fa06c345e628905bc7de67f858c1cb70c15196e8b8b93b16e0fb4f2659692bfd13237174fc043e8cb3cd4e1063e9162ac3e95658bcca32dcef2522e9288b23a592254ec18f88b986c107d9fa3624b3f8fbce020f33e996ab29c4ede651b0c0b70310ecb53b05ef0d)))
(br 91
(br 129
(k 7 11 0xcb11665a9d1706d60b0c8b94e11f4da9e622fc7718291a8c1ec8b3b88b5f87b48d371f11d2451665b3e4a9509923b258f865a9c9391da3a7e8b67c343d91b24c9294e7b32c495f2265128b8f8cb0fe17f254893f87a2d9eb9)
(k 7 12 0x53c348ba2451a54869174a822e022e64b2143423b012e50a27d5f1751c6c10b1b4f8b94051b45b0c22c50d7325080c3d16c39089930c919870f86b2c2971f4054622c911863b893262cb45c3c2255e3b9258fa8e1a0a78795eab23e8b1723b8b9255265781173d4ac251724e25697258fa8df3130b1929016191b4fcb130e1a1093ba8caf24a898b94953f8fa2df2f3))
(br 77
(k 7 10 0x2bc850858088ba8e1b1b091c3cfa53b2c2bd1b4fe1af314e15ecb92a1b0310f65847ccf07d57cfe4b0d7983d996b109fbce4b0d819dc679968185194b0d798609e7010cb4486932e02a361a2c43d968183e4cef3206c110f48e4a43d9e2072584b2d6243c45d0b1b12333d0929e1ecb11f16e4e4bbcd5606b539033db054695)
(br 63
(br 101
(k 6 9 0x1263d99e61ae43cd4e24c7b5c849c2562951321f4b9929fe9f0cf43cf39298619f2529cc393c344f840bcccf07d92a7d5e0f60fb2967c95621258fa7cc32125564a45b3d7303)
(k 7 10 0xa722e892128ba54329125f8ff5ca2c4492a5ca7c2e5322fca725453c3452a463de72b912a295732551c0c28d1b4f8a30436033b87b0434c6d1621a892e486c6d2581b0c1ec8b206c329e6222e4a80909212b129d2a29caf11681b0e1af3))
(k 7 10 0x993044a8998688fc4e4aab13260a022fcb9458c14fb0c53a4a808488c390a2d7224aab4abcc0da87a56561729f1b467c3e0627cab202c329a47e0e2e59f2590841d134f88167abc92aacc311633cc395a9e1acb)))))
(br 82
(br 105
(br 123
(k 7 9 0x2552125e79cac638f931cfa61c1c96a3a2e5163ccc15388961cc47992f4445cbcd1607c9c656f309395b054e0a393a5e650f3445164fa250761c3495a3e8688fc3486b0de6256934b4b315b96b0e0ed1)
(k 7 10 0xa395a0eb90853ec9412b03928f312d83a4da3291073052a4ac30d8e4ac1d7208589c6c1fd2f30e5b0768c545990714ef325e9914ec14a89920eb320ec722279a2d722e43a962950a72c52b1d20e53885589f64a28c49962c1091b1cb1929494fc58d2e2f07060a9d2a2e4c129c8945bce1a4947fc6c2cc51aad1224b0d49c1c25c8b868930daa755bcda31f))
(br 77
(k 7 12 0x1f5010f38f861916f380c34818a779a542163610b0133d1f48c8f91b80c35e6d11014a846d9ef36888b45cd11a3150a1bfe3679c048d871928869a51668b3d6643486c95621a31521a46d0f68c0586a3083a4ca708fc1d26b3918d145449a5b016192547e06c70f32524a54e58c0d2a20622de71f08b79c061ac1)
(br 63
(br 121
(k 6 11 0x1824c898cb54e951666392b250494f6619172d63c042cc8b3e55e18701639f48fa363dd2d31d661377ba8c8f92d4ec96c7dee8dafcf625b1f7c8f72370161b4453982224f723e92c04f67c9870d)
(k 7 12 0x7b4749aaa292a7c5c88957a2c2bd9e2bd3ed10638b140697251f60e495461a2928d163c1c3fccf459a2a3958a8a7c7b1a28520292889112694585790acf10a9f68a8e36b31a24950d8885fa4d321ef311eeb90f733d170d0b3254bf67c944959ed151c0c1f64a68a2a46e023e4c11830118224f118183e97f114b53b2b7358dc35eec3))
(br 147
(br 56
(k 7 11 0x18f011b4639f41174958e9318ea796a3a950a74b946988a792be43cd264048dbdd864ed1f4b55629a41cf396a4d8e09333e0e27e36b309333e0eab578cf153a8953b095394cb51d51b444491340d2644c53c6d5630cc7226af25ea3186c146e024ad1b40d9e2cc51c0c83a068d94660b0def0d)
(k 7 11 0x5c92a30da23455e1a2990f70318649c1c4a94ef363cb42564a68c74538a730dee80883a4d01186f74c8c360c34968c14a8429f4a70fab10a34ab3e4a1f281cb51d0f645b1c45e2a24b2d8f8c37ba8d7244c30676c346c638c796bce024750133c599564b4f761c1c29d864755e51c6c3dd86f368881a9cc315e489868f16646d013dd563dd86991252c4898fa02344c37b8d122d9ea319e588c380b061a63))
(br 154
(br 49
(k 7 10 0x63885255462163619e35254c779b4420ec723ea35c8a330d1b0c35198ef3688c3186f38093440cf353946608c3186f3809b4839017991b10b2515679c055e7d20628c28e069f146b16785792d51c1d03156578892c5471b14657bce3e3ccada3f031e72b1464598628caf68c6dee057c7cf661bce030d)
(k 7 11 0xc363c0448cc383a363dc5452f8fa8cc779b4411b7bb0cf36893e202b3166d1578b330d0310191bcd8e7d26220eab18ef309f7ba2e31e1ec3809b479a068d8f340d263cca3448c12bca3678819e74f16679b44c37b860c8c3452e579460f72363bce030d))
(k 6 10 0x9323e7ba8c6d146b312611b53aad2e51a5429d2e47d467bbe44b47b79896bdd8641cf343c5399f1b558a9a3a3dacc4b60eab578a4c4d1b11757a1f0147c968af89a069311b96bdc8eb3d46d1))))))
(br 105
(br 88
(k 7 11 0x8fa44fb250c7136673e847d232553bcc9292d4f453c3486a5b2548adc1f507436721473e9564acb22e9e93d2362e60f17494de1e72b051899e73d12b559663f8b3a7a2e2ad8f073ea144762e4b53d84886a7a5b31c659fc4ac89868cb23ef39e9b54ec1)
(br 83
(k 6 9 0x5592681a64a325e18f2f498911b63ef30f77c92e264da2ac9e8fe9f59b2c5186d659e647e06b70711b53e2dcf327e3e2a64750d97cac7cbcd264bc9f21af721af3659690de4fb1c4f9b606c1)
(br 123
(k 6 10 0x11d23e1269f95c244c84be567cc249934526b908fa658283996b320e12e48c1cea4e49594f8f92644bcd16404979e71f13e97a3b2b07d3d93d97c1d3224d1f25e7c9263acae12ab)
(br 128
(k 6 11 0x9f2651707b24da2b91178d88f8d69b9281f4997f8de6b0f67f83acc28c44a16362143e8d2345124fcd72d24c4fe1a1b52d68c7de61e46d4f46898e344d32d83aac44d166893e10b1b2367f24e3ab7)
(k 7 14 0x40c929a3070da1bc9297c6d8383a9259ec1d7241d6e20ea36080f6b37f9565bd0d2f156f32625757299069838b92ae5f1725a4f47983687b61519332d55855cb52f27d6ed144c7c7f8b72e4ab799078b895a4e1241c83aac2162683adda315)))))
(br 81
(br 91
(k 7 10 0xd121253acc455f31712d6888aa4c45a9df24062e30489116abc0487a3ea786c4c868122d196c7d157cbcc3463e13f350cf42b467a19e53a44346028aae65a404cf29e1a2163b1b25a3d93e4c5258e88b1a27b091cb51d688f91ecc14da9c6891d4d92d43468c75162e636898f8a726292a1a8b1258eb459f03)
(br 77
(k 5 10 0x2157e60a65171e6d11a3150ff8d90d22cd179c0481a2e2071d7f9e6a714e3cda2cf)
(br 63
(k 6 10 0x117116cf46c8d9a284bcc65881a22a7096cac9a9ec24f64facc4251d8d8a722c9ec25e613e3de3b2b3e50d65b04425968d842c6e028a89924c68a7deeb9)
(br 56
(k 7 13 0x33c93264a7345011568b8ab265178f83496148c7c2463ebf689574ac95afc92b0468ca48ba1268c55262ac9942479b45ee22cd1808b311f44a2b2b3454f2d206156d125668a1e45d2b609035fa4c32dfe4ad82a723643d9634606cfa1c74678c13dc8bb3c8f8c146d9ea744853bcc8dc9e030d)
(k 7 12 0x84a7c1829329e2633de6f922a425ee5399e3cdf22e4bf29ccf81895a4cbf2ada28bcb446e02265ee20665a2d9e47ccb3054f0d067b2d1b7b88fa24a733e071d12321e2accf7bb2c5593e10a9167c6c33e367cbce7a14e8bd2479b450196898bdc44a0267a2d1723660a9e1b35)))))
(br 99
(k 7 10 0x839e6b320e79aac2ad326083dcb5e6a715640cf660892cb5e6b1095c9de64450712653a0f1322a48e0225aa793bcd5641c95a0e1ec7d1b57e9322249de6a7599c4889238382127b59c460654c4f5164553d849ec444f6a70fab1799fc839264454e20e93599290f694a9e069b)
(br 96
(br 89
(k 7 10 0xb13dc819bc8091d2dd268b16ea70b7899e629d2e32cf3938f34accb7bd145b8cb1e68b938b129e362529329cb181831a64588f64fa9dee6d0a791884ac4f95b88fa2e892c465a9c92a4e1a224b1196a7425170de5392349c963b0f11b10179c9e5a29d2b24a95a3665d4d278e81b5624749b1f404f78684adee79c2432de68b2468d996134cb79a9e7a7f)
(k 7 9 0x10d3cc4f612cb10337a6c22de624c1365b92ac4cf81adc4b4f94347ca5645895bdd266d799352dc45a1b0f23a49cb7869b4253254361e9b81881cb43de5612387a6e071d0f39390f4d90f7c891c3e6b3d03fac6569e84f6470f4dc3596a7))
(k 7 12 0x13641c80a16a626c711125894e444853459e63a187b99e7d12b43622a7096c060ed19184491153c9e26ab123338b129e862244253e7f212b129e364960eb30891f27f5989b1ac893dd5658859a7238a4b271363d91b928e31f21a8da4e4dc4447d363dc0d4ef319e3f93609b92b3d562243793e7f598f333c33e5621f2b3890f4daad4ecb)))))))
(br 134
(br 82
(br 105
(br 123
(k 7 11 0x13b23e274b1186772f256c10c33467622cd19792d83832a573b60be43da5e11f739d98630e0e4bc1ed8e4fcec598a763916ab13ec344c445c8b90b949b1c3a9f2ab378c70a91b63e88aacfa112ab13a44893a6a22b9458890f93889360cad4e0c722d132d40c9fc45861865ccec25e9340d732b14645c7da2f3)
(br 143
(k 7 11 0x12309f9db041f53e538ab44c444cd4b07d344ea7b0d1254ea92aae4707182031d5e519ad274b0a9254de9b12622546ab83c5c5388b345461128b09368cee4229ca91464b89d24c8955b4429c89558a724d828b97826cfaa90fe4b8c153a5562f3)
(k 7 10 0x3044965ef318213c7f79ac460858c5e0e4bc979829d0891363f978feb179cb40ab61a3e261129f13641d0e4fb043fbcd631104acbd824fc8f24f2f8388d3e45c9832f18e1f4953fac5e6930fb45e4a8d89dbed2345d8225ea31fc4bce2255829309351abe0e56c4793644cccac9fc98ab22265f2d0954d860cfd2f9581fe2e9524ac783a4c20d5229c8963abde715)))
(br 147
(br 136
(k 6 11 0x60c4c8d8a330c9d8eb033d861936c199ac424c5191253aae271f1662fca32c606cf23624c7b22e0633d6629c9994f13558f909f1fcca4497f1b12253912ab1128b0c22e460a0d6244ced86f7)
(br 96
(k 7 10 0x22f130bf498a322d9e33c4dac64703099ac6764ee3a0f6a3978b10b151a7e4604fc55473b2be2e4ecf71329dc0495ac25fd1c293159dbe42553658c8c29e025362b1749bec18e93899152764dc05461071724d03206899f68b9dd62276773e5eec3)
(br 81
(k 7 10 0x61bdc1b5ee4e47ba4e8e3dd86fb1266199e1869d92c0c7d986808819b5ee40d9f1b1ee4952f24aab8994728f157d87dc95073dd86f918668a1e7d89d33e0e4051533e3723013b3b7dd1d624ec932bd1b496024ad9e1497dc962b17)
(k 6 10 0x2ae662bd2661bec55a2f130a9559861eeab57c6c7d8cf09d4999ebf81a2e19e91c0caf8d861c04f70c722e267d9ee932263ddf6af97a647d813e719dbdd862745893a57b3e4707))))
(br 154
(br 121
(br 123
(k 6 10 0x95a9c07eaf304fa4bd1f23e8195f2b538834049515ea745d3c35895a4c4ea0d8228c835f9110693a91f7c9c5573313a9d8c72765a8d90107e46952b38fb448da5a8186122622c3)
(br 95
(k 5 8 0x405152bc3f9369d08951a2a28cc72be02679332664cda29b4e8fc4ccca274fac1)
(k 7 11 0x1a22a4d11de66971828b25a306023062ac70a7819164058e2ccfe47cf9ac8999a2970c12d9268b202c797a1c8099e404cf29d2e1f653c542a65f016389322ca712631d164dc05829511e4d8fe344b1a364595e891369d8f82bc7fa7c8c61c5d1f1364593a26d825788b30cd196cbe022bc8b14b9db0c46caf7d9c44be2e2626545986c18a88d26657cbd9ea3)))
(br 129
(k 7 9 0xbf0bf7bc6c678897b89b33d3a33e3692a8c58a0230dee28d9ec113a8d8cf2c60e27443d370110f4dac58213e9d47c92c044ca4acf51c8c51d6218251afd9e29e6187f29e8d51982411c446d5e4586197e631fc8d51a25ef11)
(br 125
(k 6 10 0x2667bc1c4c8c73de0e7709911e4cc3d3a459ee93162638ab24cc331def1117e1ed6244488a4deeaf2360b91948d49a766615f2f8088bc6e2a2bd3b2668d88b97c45eea3)
(k 7 10 0x10720ef715e274b39287149546608c728d0f14687b3c55cce0f230b1608990c758b0422e669da56a34991517e518c728c3eb0563338392d18283cec559160fa5fac4899dc45eec319e8f857b3c3f858a2a67ced4607156e2aa357c5e0e156af1666197e44c45ef1b))))
(br 84
(br 175
(br 121
(k 7 13 0xf707d45a745195e45b3c4a8e268a4cb389b9d9158b8cf4045195f157d89d404fa33d0116649bdda21fc4ad3f55a5c59926af28e4a072f733c9d2264ac5460c0516691a2518a33dd664549d1ee4ab3d168d1334e87d22deef917e1fe2a18f2f2fc5f9fe022433b0fa38cb5eec31661fd3626cc728caf7d8771fd8605b3facc8f2428885b24a7f81a6cfab1)
(k 7 14 0x8b91d44e471f1867da2e52e4701246cf08b48c57a4df624e268f22e919036792345e2a58a8c4cc57a4df689833d0147e464ce26ab133898f72bdf69330d322c4cf3dd472f1625042d2a4a6e4b2381851a5e9f116cf1232031d4bce21628acac9b4aa4df64bc809627b9f586c11f630df233d1f91c1c3ed03678fb7b90312651bed6311))
(br 189
(br 121
(br 88
(k 6 8 0x20c9b04da367f32c949f91192925a4bec4bcbf3b906494fec30b68d863578929fd661fd860d22e9fd367d)
(k 7 11 0x28c22e5e5fb0c519564587722c96a0d86f714622d1a7c9862fc6891692a345fb0e023443e9a28d3e48db0c80a2a8b7b9fca389dc7cdebb8f768865254d14691f7c8959c495a546526c809eed197a4c202bf4d8f744d1620c9b22c4ac5b57c965e469f21f4bf1bc5f9fd869d1264587d3ec80b444be024aa2cd228c4be024aa2d1acf))
(k 7 13 0x3dc4db3c40caf46d07918cf3de221267dc051120657c6e3a22229a4641aac2bdf693978bf17e8da5f0125e88bdd869912345ccf24df61f68dc04cf3dd568f1034d89593703088bdca2cbd9efb49825c8b4e86b49cbc418fab13dd86c11820c17da4e2a40cab24c8fa5f2345e0245c8bbecc35891b3e447d569d987111f661cbdee3dc689171b40d9ea3))
(br 121
(k 7 12 0x909464d186485a21f49db445f9213fb0c9af709b28c8d26b3c679253f926988929826f1828b4a8cf1fcf938c541063fafc96a8e4a23ccf1fc939d8c14587f44c99bdca3468bf22e7f61c048f87dab855986f736861afc4198645bdcfe15661afe661f4418fac390a7449483328c728c41abdf61ee83256929fd863dcc709ba6c0caf11e4d9a4fab1)
(k 7 10 0x276271f0932bdf7010af7db3c8988b24caf7da3c8a896c8d178099e22e6558a8c4ec45b3e06276932aecf7d9012c4f76188abecc37c847d363ec0c87b0c4996267bee46c11ee8f8c71628aa8c61cce2e33c99a3e9d242a5a5a99ac647070fb7b9130a39d99f0330c679ee21ccf99bed6311))))
(br 77
(br 175
(k 7 13 0x22a67a8cc325a67c8c11f404f2c7274a33064624d870f1161269527c24cee24d2b0f25e8b609154058e2468bc5546fb10160896c1c13a58c963e49602c19184a93ec188c0c4945d3b8d18189517f036093308094f3397b051618645c5468b3c8fc0c30c38a032f2c4ee6891625ec12c52b334b8c30eeb112d99c545f9824e87758c7c45b3d46f3)
(k 7 11 0x123186a33043c8cf51986095639471f146cf91c1c19e952469f18667c3c8b609016388bc548bc0546fb10160858b062213b0723ea313a4f90f809258fb06470305fb46062545897f03608c1458bf33c58a2a8088b3459f3f1162c52b1f4b9332668b93245c7c45b3d46f3))
(br 121
(k 7 11 0xc312ac11a23d9130eeb10eef761a5c14f2f8a8793052d12b49ccc4b4c1a4c55627bb1c9d8b1959f63dc898fb589ee771627bb1cf614f133dd66af16647d3318257c562e15f157d9863dcb368a8c8f9ee3dca725a7d308b94e8929ec5d2bca292ac1808b90c79287f33c9360a562a8b)
(k 6 8 0xc320659c44638b1454f759987070b12543e92afb499132c4f761b0422f15a58475f6f76387b92d227174499eb38f8b322562a3)))))))
(br 74
(br 105
(br 121
(br 143
(k 6 10 0x146ab03d9829b5887520e4b8ef250ee839179f97d567d17228a41e432555848a74ab5b9bc2de7e2dc95aae2a28d828b13d918974d9391c5122dc6f24d82a7)
(br 123
(k 6 8 0x4cd2f11283d041bca72768b97c5422e761168711e37dbc449834fa08ab3066a22c53a12930fa1d4de458c153b2e5f2b)
(br 128
(k 5 8 0x10323d170da448f629d824ec4e8d653c8d1e2dc91982b13fd3c136b12acfa45d173f)
(k 7 11 0x1823f9f449bec97860cbd96a711211260cbd264bd9632c49996b928225b4f4fcd27cadc3e8b73f92d37b053a31c4bcfc41cf9aa9962dc979f93c4d87dadcee22ec14983ecfd967f58ccc99a4616e589fe2e0b7306669d2c47f9d8b70deab08b51a74b116e589fc28e9ea796860899a96b13fc5c608b9a2cce0de9dd548f63cbc7d9173f4993f0de1833d53cbd9715))))
(br 139
(k 6 11 0xb73045b955525630718252d33256a58a3358aacbe663fcb4959f61475924b49a5a4e0f151255b9830109fd849ca256e27d82126a30a31fd6e16e519ad274b0de9b0ce52cbe37aae0f1f)
(br 145
(k 6 7 0x1150b781c046596e899252c60f1f0b16084dc7d961569d2668fac60e7d24a97a3e4f59632c8fade06a7)
(k 7 11 0x58926c1162cb0b16584f582fb4987bb2d0f2f27a99a0629cb18990343adc2dc28deec149849b2cb716e51b053a32c4383bbdd2629ef7379f6c158cec4e96253a3e27e37b2deeab060cce764bc3793f3322a4be7aa765822b3b49b0449adc0a92446d58cbe7acb7d85b8932ae5f338392f08f11e594e26f55c1c9db045893f558a70de53ac40eb0929e56ab97b2deef9))))
(br 91
(br 81
(br 103
(k 6 8 0x43cab26c34c6c26e460c69b22e6644455d4f91916698dbcc8e8f629e3643d7314746e3a892fd1703)
(br 138
(k 6 8 0x3bd7cab24afb21e1dd4f27df72313b41df61a63717099aaefb24cfe24c4ccee4cd17499157e2364da9c8da2e3ef3)
(k 7 12 0x13684c1c3ce0e7c9358b9313e5176126b390790fef3839f3251e68bb043cc88c6cfb449363ed133ce7aa70f941e5a41e121e73d6091b18240e469b538f32461a49179cb4919e68b9031331345e3ac1089d6e231b448f91565391392c8c4ce271709b53916f34ec7c266ae55c60cedf63045fcee063ed1b8b8a7bec46c893491f4da9cab91f2f91f4da66462fc6091653c7de701)))
(br 96
(k 7 11 0xb616d270f46c498bf45c4c4766687847666cf45845cce224544457e83ccc6797e8b19e4f49eb3e3a8bc3d26fb026a6453ceefb1f693162425671b3f8a2c7d1b0fe67a3f3345bcc4fa1e8fa220b627516275361169d5fccc458894cc7c9989d99c4d97e5babc063a26a2dc053347de61ec0dabf8ea2d9f03)
(br 78
(k 7 9 0x8b3bbeccb0cf4cc878f999c95f693049c961e14f0f6591b7dc8c499236593323e65c748f926f945c4c4d8fb0b7bee0ecb3f8a7c551f33c4962a7c8fb67ccc9d9268f9973f45bcc43d3f4385fa1e36a2d9e21c8f9eccf24c8fa6e4624c9b27e67a2de703)
(k 7 10 0x17e7d956cf29c6799633ca75985b49c3c889094989922b1b24de622253c6d6633c87d848493246d117dcf4425628a92307659fc5383ecff232cc84c1d622ce020ff1b24c0de413fb2d9f030f99ea023e43bbce2a09ec4666fb236f317e80c0d9e8b))))
(br 84
(br 121
(br 154
(k 6 9 0x679bca723e7b99e990bf7b99e7511e197339288b1bc9360a74538cf24c598c66f22ca738845a4c6f23583151563287db1cab3b92f4d8c12657f01)
(br 175
(k 7 12 0x2ce830114f1507f53ac4404cf274ba09b53c8c918c797c26ca0feb333d1a2062cd8e7d58c945880ba7f59ac4fa3dccf136498ff014c87b98e69020b052631d668d37cec1fe4628c9b8a91f06f55bde0e22a265eeab28d7e32cab29c6f4b99e7504da57334b9462ac6f29deef90c14e8c133e0216c7724e2a8b)
(br 189
(k 7 12 0x4bd4f045996ab2e9829d14e3a8459753b1f1f222d3a41cf90d27cd54ea276459dc60932bfb2bdc46a5e4ec5f9369922ca7b289b2fcb3a0c041c426d3a32cfe5d11a7cb04de2347c91a34d3c9b458979f246cac9b53c544458e2cc8f0b33fb2ca289b9db04fa304cb26d4eb10971fd366589b25d4e48c5187f4dafd323e459cecde1f27f7d8f725c97bed16cf)
(k 7 10 0x53c7c7c8bf4eecaf71333dcfe518772fc3fa6ecacf07f4ce4a608283334d9bc8b2ea7422d2324a69b292d4fd3b7c860d1d3b256a722e9da2d1b1518e0ff2b0fe9b53865899b04cf4d8c759cecf90b333e0663c94fab1))))
(br 101
(br 103
(k 7 11 0x369d446c9acccfa3dcfb46d3334cf4598f71fc7da0e7399a06b112b4f5321f4499be664584f5671b2c29ecce1e4ac9d2c6061943048b99cf5f71d12b1664587324cdf337b92b145b0cce1e43c83a7b337dbe42ce1e8187f4c89b538499fdf723)
(k 7 11 0x9f9f67ba0e22cfb132f78e9f21835f23a99978f713f459f63061e0dec17bc74879ee1bcf743d167dbe676058c9cafccc9ecfdf67f1330f91a4c8784bcbd1f2470f4e91b43d620b19dc1c4ba1f1d10f23cfa5053337be5eeab))
(br 85
(k 6 10 0x22c7bbec899ee4991f918fb67a6448e0223f0f6784bac4cf479232569333d4725162678cf519331b162679130cf7d9dc67afdef112361ef117d84bac48da1e51b3e4707)
(k 7 10 0x20247e47034d891c6c58a46c11627bc441f5630759a1c4ed117d91146d07599154054717132202b323ca3929033ec9eace223ee0e3dc3fa4707053c767a476571309b0de4ecae3a14f0f91c0c3ba0e2768b9fc97c3d36fb60a4c888d204d4cc6c588a395a37075992b11b40532b323688a2c888bf8e94e45a8e064448dc0c55c1fe671160a6c9890fa28f9b68f740d0f2569e937578ea4df6cf))))
(br 154
(br 121
(k 7 12 0x809ee045a34ff1511681c042027d3fbdd821bc8b40495916f763acc1d5ee46c929f265ccd3a63aac22465a3e9b4b89e994896389b1362aa13551266598d82a711a348c12fd261b49daa82657e7f268f71073e5f67f2351e47ccf23ef723eb90933f89367b044c8da60afcc6a3)
(br 101
(k 7 10 0x13355bdc55b3c26d56a71154988ac3c7cbdd5627ab367a8c67a4624a87c8ccf4d92324acf5c925024e4b2387a6d569d11549899678f74556610e67a2b2b22a9b031b3e1f3d538919fc7b8f73fa1c0b327cde7f99cec4edee8798c5389b3eb3d62c1)
(br 129
(k 6 9 0x2753ea314626451d7d3e404f71264d8c6b19db0430562146930fb2c6769f7bc4441d324054613b43d3631ac583231821324d0898eb0445afd46cf)
(k 7 11 0x26499a028fc945899e4ec1c45ccf51855e4693609ee3dc454b18bb1c8b99ea31172d89e9fd26c11823063e67c8e0eb32462675b8893a1172db05661ee9948c9f0f731aac8ac5ccf51c6c0bf92a4d1e247074458e44441d3a932224ed1718d26bf1013dc4e4da9331aad46fb))))
(br 147
(br 139
(k 5 7 0x23c14e937d89359b044ee02292fb4bd1b8a99ea3)
(br 145
(k 6 10 0xb32accf4cc405155192d6099641d570911b518b3608b3136c167a644f9264049331c9d559622770124c49a92b160bec3ec9b40d8226e2211b3d097132678c6c187a6d96a7)
(k 7 12 0x1694e582fb1264e4494f69f60c0c1f6c14993ecb089819960a77db0526991963ed4626ccb3ec4f903499f6a36089359cec28df68d89fa7596ab02c6c2f7658a324a2c672c113a58b2e06cf1256798283849a8c4252551aae261564ed26a31621473b49b05f6f92262250353853aacc7276c1588b30bf4c94ea30cb9994e51aadee32c51c6c5854658c0d9f11)))
(br 77
(k 7 11 0x97224c10ab91a2e2fde69d1e64ec4fc8cf360ac445cb1838c1163079189d2c59624b2381845a244bac45391651a75e71f060bee468b85897f334fde7151961f679ccd0f60891b2c58bcd2e32cf351b3c4560e264c119f0791848d4e33c538a78ea7556305630f658c704f9633388926c128df6202c14444056621ec158c8e06182b11630322c1be668f91f599621831132d4e9707f28b1f33d825fa8de75f)
(k 7 10 0xa718206d30526c77987ba1e9365ac429d9614e45bdde61ef1122f071621bc8b8a9eef363883a0622e273b48d1718e4b87d3f9011271545bcd82b322a0d2f353845516f37b8cb25b1f06996bcd9e4f4890fb4989979bdc79b3c8f917116f349c5582a3)))))))
(br 154
(br 121
(br 81
(k 6 9 0x1a68f13347d6f03095a9c929829b2c8609a53144a044786096e5a1825c96e3e498cf81a2c609361f68babcb9305a645d1f13217f3347c8a4d5b9dc34cee0cabf2e5261393dae63ed1)
(k 7 12 0x24a53a6cab8659838142666a91828a8cb53e66d30d355865a64d35c88fb4c8fccc8fc6d6f3d1963448b46e3e424ab2e47dadeae206a911f81adc8ab4cda23eb734d2223c468c1698cb47d6f3d1095489b32d5634d732f998b7123819968fa9cfe87101494c112e819b48a9fc9da4b335491b23e61937035bafc6590332d8232d562447f5783bccc8d91e4ad974d19e3f8da990c39db0552f7))
(br 139
(k 6 9 0x53a46b72764555e17e9911593a1eb749bec43d335b982968878b999adcc149b0c8fa6660b4c4b483ced864cd15115accb467a2aaf8d895c7d3369893a970109f57c55f6a3)
(br 145
(k 7 10 0x19d57333ec0eeb755899a2aa922a999dd970f23616f33838b7182c30ee2c2c39fb2e1f3d0ab32e667d89932c99b048fade062dc2e52681b0c5baae1e8721e8f8c3478c35b8ab8fefb08f3aac3332122ad870f658b72ae1de1e27ccf99a7ecb0cb99a3e4a26667b2c8fa6667c0d0f60ac4609f61266593efb21e5bc0ed609b92a0492932772687727d1e41c8fc95a2a3)
(br 124
(k 6 9 0xb73049d847972b128e6707182f70b72ae6618668a8c1f676c17bb4c2bcd35893333c2c667254782ae4e9310ed308f2e527335b8559dcaf11e2c9a25ca4d46fb)
(k 7 11 0xcf51abcc334c9d93d28d321f5564399ecb18669899917611329d9561f59f2b0cf999dc6565bdc5b851abd32658871469946d0f196f7988af266879ee93162266777bb2d9efb1825b8a31335f8c37bb067632cb71973f06d2765bccd0f2ab050e3dc6196ebf0caada62a34c8c117eb71627bb2c494ca44a8d9f03)))))
(br 138
(br 121
(br 105
(k 6 10 0x1dc5bced1f0be41abccb09dc848b276a09dcd24bd1729e8b22e7798c9416f3b152af116cb328af44d344190e47c8b358ee378a73f8694c546c10cb45890845519de4ab9)
(k 7 12 0x51abd4e8115e7722c609461755e2c440582a316d2e8a34853f92abcee28d169b0ba30d09a68c332c8b1fc9fa8e4da9ea0c94c10ea32cab4d2c84194eaf32c1fe768f95e2bc7f65c944787f4d9165d1414c4fec132aa41313f9955223e57a250232cab8cba5abc224b922a8cee06980a273b47c9fa3ecb27665a3eb90c19d8ee8fa2516b7))
(br 139
(k 7 10 0x9b10f92a4c4db0c2264629a937d92d21f3b6182ea25a6b708da66b7282d38384d89b1dd6e69cec4693648d6e2e4d169abe9a276fb1628d0ee1dd72b71f661a6c5cb4e4aa326630e1e26c44adc8daaaa6c9c98b4d46c1)
(k 7 10 0x60a4aa319660c9c49d96a915e27c7751adc3469a608a392b4c26d4629c4db0d6e30d8229cc324a7765c3c26e4a4954624c9f146770ee4fabd6e28ccf608b749d96fb0b9698b12fdf626cd307726cb25c85cb4e27255184ce9a92c4c99a4afb5b91f1464d92f6996582f9)))
(br 146
(br 103
(k 7 11 0x49bed033cc23c7d58b2c43d3f4cdf66588fc853f06558ccde6194d151a6c0b191b2e1e196af43c4983fac597337d91d818b90cb3f9334dac44dafc4da8de75f23621e58c8d9648c459553bccdf61dc8b1171b09b9097f3f798a32e4770459963abf81adc0b745afc68a8e0727)
(br 143
(k 7 13 0x5bc0c32d525b93b2ada7131a7170b7a58204f2b716eb14d8b75583ca7d0f16e2dd0e21d6303658cb23a35adc83ac52f6989b27c4d9a677345462a4b70a33bb4e27231460bf5ba8e26f91034cd7225d0312e90abca317e25d3f90db5363e41757e89a436d54881947073e56e0f67720e6893f9dc8468cbda6f3)
(br 153
(k 7 11 0x4ec2a4d389b2c5196f03226ab8772fd139d91343d962fcc327c4d97eb781b045253f136a91dd964bc4987f65a7c7726df61dca909e4f8793badc3bb4e0e18665aa451a6c65936b781c8c588d39781aac4bf0bf81aa440a063badc25a499decad3838b91525cb0c3f91eb12fc539a72f4bbcc54d234bda62ac51cec23d6e51a4df64fd2d1522e5a73b798a308f1de76d32de26f9)
(k 7 12 0x1dc8b9f327093479e63cd96a918651996196af28de6b713b3f92f24f3b518b70f67f28e061fca31623f947030c31eca32dc9b8189b1524d96e7765c3e4628e2e13b40e9b2124212e775897e7f13b69a8de701))))
(br 58
(k 7 12 0x10713669a8c206a720684d34b25cadc49cd32c972cb14626cd3838b95b87d9dca965974658d146ccb548539965934483996b993832e628496444ceeb95ba643ecc39392d48da6f91964c4ca29c49c4d1f688af29cb919653aa4458cb2c9a29baf84dcdccb44ca71968994f7b24644e4214ecf989944cceeb95b859344b969bcc678b734e0e344688faa9045b3d72b70fa2e87bcad2127733a6b4de755)
(k 7 12 0x1866099ecb0cf8da0e659827f26c6089340c99a0649b2d9ea918632cc19d8c143b4c32cc322e264cc22e66cf7d822d1260a0f3314e65b3e06b7136698be459014cd6e1830122669cce7634e3f170b112167abcee6891611b47cfe99cec9999e8b117215485d117393049ea661dcd12fa7645d35a6116acc6c4cedb210ee56499b3d3f45c7d6ef3)))))))
(br 82
(br 142
(br 128
(br 96
(k 6 12 0x9dcd47ba267db1c24f3b7dc5c92a8630cfbab9352a451a569e2ae9326aa35f81625fc95439998e518bf48c9f30eaea908fabf2392892c8d3baba553703)
(br 141
(k 6 10 0x2aca315268cb449d7e90890a6c19eb32aca326afd528507daa6423eca1a4ea368abc3f92e4855e30cbf5487f4d889166bf26d0a54467d0c58c9c345865fa6d4703)
(k 7 10 0x9722caf226126af7d89361aa461b1c549a23dd86045ccd531711a2ae9354b462649c2ae32bdd532124f172ae57cd5f6a313f918af1164fa8c51c5c57b1df614f3c8ba63aa426d8e9529e26cbabf0618f49d3b89b18667d3c67afd521e48b4a861a2caf11a30d369d68a8e0725)))
(br 104
(k 7 9 0xfb18e459a647c898cf59abe1e1261ad9eaf7d8bf29ccf1238f8972bd4e17ea96787f4ec96069908d8f857b3c2bc9d9199f1f8785794b49ca5157d8af0fe4da7449a2e92c7c54a5620c6b1c64a1c5258fb3e06a3)
(br 146
(br 129
(k 6 9 0x255829b18251afc5f94627d5234c4fb04a34aca460a2609b94b052aa715223ea35ca745481bcaac14a831a8d72b115212645b052a5889d12a38b04a95f8a925546cf)
(k 7 12 0x2bcc728c2bec29cb4c276d3588a34eccc275471f0a92549f6994613ed3638932ad3b0d358c466645e522bd9efb0b17c8c131c3ee6669ac4cf88855cccc734e3eff05fa4ccf28d662471f6391f0b328d9e715487da46930c128cb191c7d2b0f))
(br 92
(k 7 10 0x1f3130f72adf2c30cf2c6563dccf8dc0c22c3fc0e369d095acc95b0c45516fb88b1c7b9038d831d636122a3e4c72cd632b88b4c8f88dbed623edee2067cc7cf7389153dc819ef2b08b81c7c276063e50327e668a9eefb3f84e917589178fbfc58a2afb1664588b21d4f639f295bdda6a3)
(k 7 12 0x166818b357c6c1159dc3cfb8b98e26d438189b9088bc7cf77c8fb0b340def1b9aa8c879ee639a62a4d31a7038d88b09aaadee4e526fb12f7b90367a65462568bc4c7bb4c6795745d26fb08b934a1ca52626d4e22ca367c0d8295)))))
(br 104
(k 7 11 0x1a6ff1a634dee534f989a4aa30bf48c28e2e91abdf614d80c8dee152698c334d3a857fc6c5994624cab2cc275f625a4ed04a8a7e36a330c9790a24ca69fc2e93b411572f30d46d38b87f25cc72742ccab8fb4dff07)
(br 128
(k 7 12 0x242c33ed1b4945498ec11462ce7e0c199d246198230d472d638619534d90bfc60841d259da8c43e76c1618bf13a5fa8ca6b05f60da4a84dd3552a306d2a69a8516651abe371711a1948926e424a87ba34a35992545c8b24a45cb445e5e2c4579174d32a7412532a0d5e4588b5192559a3426cbf3f87f22ccac354861aa491a66979b4225869f94f9acb58ef3)
(br 92
(br 105
(k 6 9 0xff3e459c6c2c51a4ea572508b7d91295c448892698a3e4488547e9e0b142b1c21516f73e45b4db1195bcc29a3d956ff163175983dbfc588f788926f345d8f07)
(k 7 13 0x953e47cb0c458bf7c8f946bcc236224ad07598959f67bc44235627bc1d863dc4bcf60f6b11ac939f893339ee24d168d79b1c49dee46c3e5357d987113f8c74ad3511b83c5c92a56f996a8c24d3e459252158627c4286930c9f92c5cf9519213e5e69d))
(br 74
(br 150
(k 7 9 0x116a3226c103f946c107126d831f7cbcc798799fcc71358da8c60b4e2f070d36088d9a7078b82e9828b29d1779cc434c51a6cbf7f81c566c734c518a369c5e0e1fc7ca56970fed30fe45a8c88b1de725)
(k 7 12 0xf3539c4838a97dc448d917838b379863bcd1f0fb79a2e936082ccd33edfe8bc1cf30f36388b51c44798f334e2e44cf34592319e246791c5276d7db069228cd33cc45e0eb3166cf1a6b1166699e6a70c707f7db04a318e69bce5622ea334c8b9e6c783a4e4a8d))
(k 7 11 0xfb8bc6c6388da8cd313b51accc78bc1c216425998ef30d328e2e44ca32fe9241d132fcd328c899138397e41da633d47495992d2349797f5d638ff3ccfb24ccf20e7d9e628d9e5d548f316653a35f325))))))
(br 104
(k 6 9 0x172d315e34c419363f87f5cb0d0b1b15e21526558a961842a2eb92bcab69c1c6789f24e2e15e4990b177d82e62e856193613eaf2ac535174992525e8543ae5a6a3)
(br 92
(br 146
(k 7 10 0x65986b734c1fe67b2d6e32da6f319669859596d379a569527c578b7499e616e9f6189f254a78fb4f92ab75192129e48d2aa369c5c14d57d46b78985bafdf615e8d08b8fadde644cff116b71219dbcca31e6899dda6f9)
(k 7 11 0x939a62dc6a919fecb1a6f31e65196f1712b4f5e6f914615efb5b9070934066afb3fd969f1133fcfb1f6f35b9211870f28e2e1bcfb16e69a1c7db3c5bbcc4996e7994628da7174a81868b899f6b716e69bcdf285))
(br 74
(br 96
(k 7 12 0x16ef33ec7f92332c8b91d3e6ae937d8ff3ec839f717698589097ccf422cfb9fa568bcc5e67f09f2dc55ceecf1f33b23a33df2937d87c9629b0f945adc95a2e7c9fde619efb3cd9613e771266f0ee1f2f39e8f97d9fc4f9f2475318b917495073ccee3ce7a4ecf37d96da73309b23a8ba4df63fc53b3c9365c3c213231a626cf6f347656495497c8731d51f102771f669a4e2ea3)
(br 146
(k 7 9 0x26c4ae12cb1e665b4c24df6518a90de9b28de6bf12b41de646cb491f90bcc3ba12cb54843df68512ef30f353b2d36262511a4959f3330f665c8441c8f9dcd2a369aac9190743d966987f7991334ca39418f89b9d94750596f39082ad47132aea4bec9688b8fbcdf248cf323679a46a329e83b4e2eb7)
(br 66
(k 7 10 0xa4b2c3f8cb41cf399b4c24df626de6bf0f32da1ea4845bcd071171b20f0f54887bed3645c8b107379173328da6ab0f9698d343c7cc4c7cbcd1646ccb44ca326a7cbce12282f30872accfa1c746993346ca39194108b479a5e735292f97d8fb24cf3236799f6a320e23a7fa1b4e2eb7)
(k 6 9 0x15669c1c55a8c1fcd326d6234d5654bcc3ec9b34d5633c9b0cf43df6ab54b2c89946699e67d8659e68b20e798f33b8f365bee42525f2157233cc20efb9d8f341e5a8fa8c8fb4e2eb7))))
(br 128
(br 139
(k 7 11 0x4dc6c99a46b709b2fd1b4792321e935b8bf60bec26c895b87f608c149b0c29a895b84dac582d30891753f458b169840ac454c855ef317e2153644860d3c9b2fc26d6e618f38f9943490a8945865224fb30c60a343ed12b714d44b4d3ea3)
(k 7 14 0x89adc6591f25f3b276cb5bbfc32d86f30fb5b861cecab65889cfd8221ec119721196538ab7dcfe462dc55b2c699562dcab65cfdfe11f2f3dc61a66bf0832fcab26e5aab86d14d97ccc589fd9611e3fb2caf26cbf7d9173f25e4d453d34d232d872179aa465a3629c5bc86267d8a3484276a360bdc92a362427f26a93a8d96fb918ab32c6596e2772569c85fe9f))
(k 7 10 0x5b9743cd1d5ba14c120e32d1d2fdf634dfe9f45c2e90a29a42c4c5790afb5b88579be43ed075b8b72ad0a609fe0c35ba14c1798fb1a6ff4f88da0ea31a62bdf6b73cc5592f30d6e3ed074fa145f88127c7751b062f31))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 120 (by decide) [107, 100] [106] (by decide) OMA.W315FirstRed.r_bits120 OMA.W315FirstRed.b_bits120
      OMA.W315FirstRed.closed120 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2) h3 h15
