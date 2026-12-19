import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H1.R1.H3.R1.H2`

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

def rootR117 : Nat := 0x100200040000000000000000000000000
def rootB117 : Nat := 0x20000000000000000000000101ff500000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val ∈ ([102, 128] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val = 217 ∨ x.val ∈ ([104, 106, 124] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 100
(br 119
(br 91
(br 142
(br 74
(br 94
(k 6 8 0x27435966850deb4891a76a32511b42834d54c0d3492da41a491a048992d453afb1024f93348cbb236894d926b5)
(br 103
(k 5 7 0x206712144988b81c949d88f3c4abc6d2681bec3ba061e526b5)
(br 157
(k 7 10 0xc32cc14e4a7d87b1bc4298c48e4a10df6694587b98cab9bd869d13329a4622cb53ecc6599866b0635a87716c6361aec3c93a2626b9951608f388d632d85861947893f32c9435c6d6a13ca690c7ba15f693)
(k 7 9 0x4cc9306f999863fc49c6d6b2d08ba1c0c9988b30e5a13e91a76064ad2322d274d10a24c3c93a37c0e4a0c68512544c0c4297392a4d160f21ad8f571164ec0c3ccb58729116328b53ec8b9582c8d28b30c49ad65a1165a8f17da4c618999ed2b7da760687))))
(br 86
(k 7 10 0x8190b252d4c30612c6061123091d0a274ee8b0d215339987373b90530c54c9419502b549840a6693126b50e631a2d0a8f09392a0a24c9d8c66142acc1032b113333183c8b1459ee8f06345a767626c515253194543a7606274b5484a90ca8296a8113a4794550636909691e2b4d5c388cb4540a1526fb)
(br 77
(k 7 10 0x13afb4993135c9789da6bee066504ea4df7050819499e4e92921c4490221cb29d81c9418cb3ab9238188948e662ae32a74894592321ccf23618eae81a75f68510e8281ac9332a1d05a4ad4275052aa8599882a744ad2f81a661132f8da15f646d3f0594eda42253b5111b39902449034286b206fb35d3a619287111b3886bcfd1b32a148d88dbecd732a256abd)
(k 6 10 0x50c9da5b3348c275f69303ed7a854ea2444840cca8b0c39d97a6b54898995250abd550a495120c6852aa18df70332a2c10e6581b0d3abf1254689354849512975e8b117a891129f0bd44a4d0ab3))))
(br 130
(br 146
(k 7 12 0x2869988f26cc29d1434f9364bd0b4e8a927c99a7676772860f130878a6d9f2d9189f29aad25e42eae9b9988959a144f89ba7ea3a14892053619e8156952f509d5f9662473f086215822630b4bd3b334daf45693f4ed1e08a5e90254dd43b9f657030a6e17339b9474fc2f537339492f1339bc2c5ec8cb36382051e6bc8de293)
(k 7 12 0x22c49b0c5e8abdc4bd5750a2f5833325224c49ad44793ac396c3c878fb2e666948c109b9792f3ed3c4f85326e5f330ad2868f26e5eb508f56b0e5b231264ae8a1eb232cc4596a939f8979dcaea928599c644cd5a1524f95b430978f69da698256ccc23d5ac33b87326c91a8619e7397a2c97beca3885cb6862c460a7e9a2aab6d24a193659cb65f334288b1f4fb0fac3252999867dcbd2721))
(br 133
(br 146
(k 7 12 0x2cc5552a1bd677313abf25c2cd2f07015d66892d2814f82ca3499a0536126999af5717e267454dc0d3a2fc49acd521e48da8aab83bd5e666f0f2932ae87a37651ea4cc57819268d4aca42069528aa1a2d5214c734b896c8d36cf09994cf6499ae5f8a8a5d664bc338e73718e24c738dad49b882839848d9827d18e304e61cd3a204c7274c229e6194ccd36bd)
(br 150
(k 7 12 0x1293c44f9365697b410ad25e4bd572f6aa9b3a84bacc1dd3a2cd5a1854155d367517e555361ac6f59ca44d89b3eaf50a1bc919d4bd2aab0ca52b331124e95a4ec28679b0983294ab0c2f4cf4a95a31cab9648daf536b5)
(k 7 11 0x33d290254b345a16529302ce368b30cb57882a4850de958dd54b599cecba9822163610a6148e6626c1c4b89ae98a15371b5aaf446d2681897c0d9e027dce37339d89d26c65254933043e8f145a668594d14458bd5a859cecbd9884dcfc136b55ec6c8dcc64627f2f8c88b08545d151b4fe52f5)))
(br 145
(br 122
(k 7 10 0x5695226ca93e8a924c9b5a9290c267a3c254aeb945cfc5a98630e9a10ea6a3c4d92af192c3c4f952498d74d87309542a4c9b3e86b24c9684db04959e9735d1274f4593d555491364f52a651314daf56b1b)
(br 146
(k 7 10 0x1751ae4abc47d8814d845d44a9116f14ac6c24d2a1268d27cc399cec534ae14f4d96c2b6ce8f8dcb45f95a07ba6a74cf1f695a4d2a3ec7d86b8fb3f4e95d331ae7da4d37031264d84e9ec9313a186369b208d70d6bf26e66bd)
(br 150
(k 6 11 0x63ab497897ccc2f5af4f8da6c4d8486caad1330615e99f4f8da6cfa17e53d3656c6d168509d18e93a7811b558dccd3616799965a7c6d1661a542243e91ead14fa09555ea6e36b5)
(k 7 10 0x59e375511661a547894153666274fb2b4d716a2d5ae25ea7c6df69ba4a141d4852569a0d68b12a359367d136b50952b44aa16cafb8da4c26c4cd367d112549260ce9d2820caf1b2a1536fb13324c388926b4dad636bd15553cfa1373d7d8852caad9d97a2fc908c7a0ab4465f69b1214dd5606fd))))
(k 7 10 0x24c10a9ba984297a9b3982f4b67d49c6c255530301f495aaccc4ab0e5a16733166bd0b35e8b39d84fcccb313ac3a6cb64a10b490e6494a2a15673b1252d6a649566255872d8c8bf3ec9da5a8b25a4f88b2d4fb4a850d2e7da155a630bd214d613b559984799e85569cc9284acce5a25d7a1f6431162d8e62549727cc73312e6b42ace36ff)))))
(br 96
(br 97
(k 7 10 0x8fab4819ea274955689d50a1c19d423c55a9f23e508872c5ea8f1ea0ca6712533a5357253074fc2c24f195095f5343bca63e41c23c9f3ba531f92823e8f3aab44788f22d42a50ae1e48f83883a7cee9596bfc22c871669f0da1de428f5688b083bfd129f09d9990735841cee651071de426d5da3c4a4aa478ca4ea1d4305)
(br 89
(k 7 11 0x4bc8b49483878a164a9f0570a1b691b4a6ae6f082c1c94d5cde9f99835d07379cc9489f5e95e4b0b10a4a81bc875085720e6f21d2a41c83a153f2d13f05999197d8938952b86f0de952768d839fc8f08d398a144883a84838ae95b2a1c4690a41d7a17e10a7944c9ca3a770737a7e4aff)
(br 93
(k 6 8 0x8fc945089b2859e50c93a0f334fc14509361294fc1e662549d2842b93737a6c83a7e4b0b12539883a848f12583a7e66ff)
(br 95
(k 7 10 0x10ea929454a6c295052c95741cd69f0734f91b4388da1cf6a10ffaa8ff1eb0b5492f3fd0b509bc5493e21c819be6210643aa4d64cc2a50e27e0e379cc21e6642e0e9b50c943b90b7a90b8195a48c1ee467fa173350a2c67a462a431a85fefb)
(k 7 11 0xa92f64a3ec5ec94f72324a3182f64aa52b852c9431903286533337c2c8da523d50b309294141525ec8d3620a94a36bd419864a4a4a1c15169f0ce6b83d55258ccc5ec950e26c6b8af2515a8b26623ead92bfc91a4e55ca1ab6661334ed1ead92c153ed31e2418a14588dd4c92b4d0512f46c39c95af0b0f51eb272b85497b25438fb15246d7b256bc8d36cf)))))
(br 86
(br 103
(br 125
(k 6 8 0x819cc47e3a47e468f07b8e88dc8c8dc75428fa6c43953339ee27af78d9214960a34c3de5e55e6e73137699ee8f26e7b867abc6e3a93)
(k 7 10 0x399069f0c750a6c4763e932461a6851a6a98e89f204c741a3c638638ae978f8a1c148dc7431e5b2334d1e5323210a9f26c938d8216376551485bd68227cc72175d11b4da0469aa64a7d2468e91b28623b434be3e50d2f3aa0d2e4bc47c8d1b093c752347a36d324e7b885d0c42cf32fa2a0d3e2c28da3c9bc7c8ca4b050852366d47c7526b5))
(br 97
(br 130
(k 7 9 0x4bd254b45088f499b4a598e143274dcc7a8a8aa90c7919332672f8c8142f724e5f454b63b4911e2748f0d2c7968529e34310750cc23ec83b4d128f3b9371168f3fcb131c4591e3ed0e9d5089dc9c9dcdc39cbc4dce692a3d2721)
(br 142
(k 7 11 0x9f116c7096a3f4363a0e63052521528fcfe2844fc7d3a588788e6a50da8f49d342ccfe3b93e204788e6409dcb3498fb34c934792725ef727c409dc34e4e8f8f832a3d633b13a498812a64a08f36902935a88f206c725ea1c7d2a87)
(k 7 9 0x4b4f525b431e22858efd08f2853d206fb43c9431e4a7a88709d92c7cf23c4c75291f4dc8fb1d1f4d14241e5a07797cb44793e638d34b4ef4d04793e773fc963eff03bcbe8a24e7a19c770b33ab1c3b81dcea8b63d0d079688326e339373bcee4b0b)))
(br 99
(br 133
(k 6 9 0x1ec23e9e9d47b18cfa9b09b25cae2849b25cc6b30a1a2a5a1668d921a1cb4ea8292512312f2db891d4f44e8eb2dafd0cc68b)
(k 7 11 0x1252d42ce4a5ac149287a92d3d4fb33829ec8f82ba6cfa10a7d25a7ea4b1f13a58a851640d1f5a91f40df620a7d08f45885414fb2d40cf72312e14396a5ce60b58fa5ca14194312d919337d9414768620c96c8cb298e3e8510e2871d31a85164b4969a41ccb54385aa5cc68512f0bf1b4392d4947f31a8566ff))
(br 95
(k 6 9 0x858879784bd0e9d42a2c4f89f4948b8584f9848b7facc18d16214f62cd233fc3f93a085999cc7face5f3b03f93b1d97c0d0efb)
(br 105
(k 7 10 0x13b0a288f9da151647c93a3f3b92849ced6a9f054a8e9dc953f0507b479432847d0fa934b8496869d1ee8f24af146d3f2308f95d1e23e8b4952e10b1b0b58d83f8cf1f92cec928fe45842c94c34d0694b48592c153eff)
(k 7 12 0x13b25c7d96a0d2308db2716a679da3c479e24ec8b08f4292f46d2afb126b52781751614c6723df65acee828711ba0840a4d6a9f05aa4a7dcbc9e0f77da3c4ed1f25498b54953f0520ea089296a67237074f858926494c615ceb5711b31d052f0b12f2ba0e47c6323e574783096a834f873214791f450a2cb50d25092546e3efb4388908b429d442ac52eff))))))
(br 126
(br 145
(k 7 11 0xa12c4b90bd4393eb508cad52e15d7a91e8b27ab54f8f52e47daf536cf08513f8faa423d26b51258f91d7daf5362c492a4d42c711e11e9363b0c5494a026cea35c6cf6a97a82cf1b35c944dbed7a0878d9ee7b0a3b1d0efb13e3d465214f68b30d42bf)
(br 142
(br 97
(k 5 9 0x2a445a943dce29314abf0aa3dc8f31d4a2044a4ee9306794a2c8723c47b1ccaa1)
(br 103
(k 5 9 0x2f4b10e22fc9b32aa4328428cebd92854e6e978bd8da6c97afdf6a511eb5)
(k 7 12 0xc72ec2f666bf0bd136b563839a857e214a116a8923e1ccc78193c928857d8895aaf48ca0e2951247ced668716a1dc7daf44bcee4788f37a857617ab524a45a858e294a96b88916a810718ca3c2f5f65a8718c8fb2d52544cbd669307ba156609b42af5a628619c855ec9c599af3b17e478bb2ccbf2f50b3337869a152f1a73b276bb2fca90d78daf64a0d6bf4589daccd708f6b9956a9f)))
(k 4 5 0x52c6c589527d1625494a8b17a5295325)))
(br 131
(br 97
(k 6 8 0x14a95058a750ea10874a863a0c39a1d427120a3b9ea0ce6b2c49d9fe25b4d496520ce5d2746d82aed428f)
(br 90
(k 5 7 0x854dc2c4d9fe20a8f4faecd30854f8bd11e9f8e84b93e858589727cbd03acb52e4fa15feb3)
(br 146
(k 7 11 0x40cf613385a6d7ac70a627e62484bd1fe3daa499a7cd627d0b1cc398730e661999ed42bf20616496af45e93b318bd3da743da86162fc8f29431906a17f8f14a442bfd034faec4fd1b23e3a13cbd978f146c8f4f837a84bd12e638a1254973791b4fa16162553b10e4b9763fa84254a53faf45345d8ff3b96a3c3790e528699fc6f21d420ff3b07f2ee765b4b8bb47947276bb28e7f4fa15feb3)
(k 7 10 0x7b7fb1c429ea215febb04297ab30a15d8a52857e7b9792f2fc8f2a6854f93b2f45f94d59a14508bf2cd0b0518e5f8509ec855d885598854fcb5fe2844a8f52f536c71ea5089f284c2bf0b39ea32969c42cc5da7e5a57459d5c27d665fd544abd65213ebb155574deb313ebf82a161733))))
(br 141
(br 66
(br 89
(k 7 12 0xbd13d2fcd73b1ee9f04d2ae952f4a62d49f31d362be8f31d1293063a4c6f9285aa5c5c95f63a4c948898e93b928b8ad525a29652bb299e9bc9da8a9ea7eae2253727a1bc813aa5cd70ea25cc62243f57526c7a0849a5c9f5ec2c17192a253e035c6489509192252a6f6385ea2444a7c14cd6494b54498d2e2c4496ce639ad0eff)
(br 95
(k 5 7 0x19e9b0c29f0b24cd253585e9cc31e469b7da9412f67a2c309ee4627ca98d67da1ce6a1)
(k 7 11 0x184af0b0879189e98c5785af41f42d64685a0d62282895ea7c6b9625a8b92c44393eb59185ca5dfed302f5363dccc45bde462e4a17f8b91620eb335ca2c5c8612e2af97a635aa6e162c40f230a6e4626e16b516a998299372d91ae526c706b9f53e50430c9415c738ebed3625c9b5c850a2cd358847523298a494de2970734aa7c8ea4d6acf)))
(k 6 10 0x1069f0a95a8195eab54fc8c24c49c8cff5ab4c5a8929255aa4e46c70899d89dd04fb1f6950899dc94b549824a5aa5d132d2325152544c7dfeb31265c86348d6216c928798ea4d6acf))
(k 7 12 0x12d1fc6709b98f331ad428b2744152624e4647d2314258d2349c759ea9069bd51f474ff438c39d8d331c9f30c938289fa5b2341424d2b1d67ad4509862851f9486193e959d861a85fe27c1f69b914958e906a16787f99e4f8c72752618e9d61a860abb126112c38f8931a761464aea26764b48c9133b21ef58284aaec4b5771925a9d8978fa25feb3)))))))
(br 89
(br 127
(br 164
(br 91
(k 7 11 0x4d5496222d5a186ad2f513151522b4f23ed022a49f2c4fa2f513050ee0ef3f88839830c45163cab51e22c60a25460893497a88a2ced30d2e75056ac456c74ad9ef4145830ab444a5c3ea7e660fea37d819a8c44a5c9790fa18c195a669f76a141a63a12da9a22f727e66223651fc42a25f61c479879a69a511618a69a487a3a710fe4651d35a15da95)
(br 96
(k 5 9 0x22487518ad479d4438fb3b5653dcad478ed4fa1421e3a4bc5727e667d88c8c63fa7d8695)
(br 86
(k 7 11 0xb2a1446d0520b11456863de4e41488bdca2a0a30a7da73325e25a8aa0a55d0cd358885232a514a50cf33b8f318e4794b431fc56820ea7723221d620aa878ea16ba8b111a284492af718e47a2e3213e479e48b9389522d5249c4f91e6911947455c5505a1927799dc3c8957bc44fec3)
(br 66
(k 6 10 0x973dc771db0709712e6f96a3a890a31865a3b61e8ea227f0f346d3d47682999f72710e4b8610c28b0c2f78892d8394110e63bee37190fb14d19438894b8999ef3d0a1439334b94c5093e7788a0ed3)
(br 81
(k 6 8 0x9a589d4548e2a5111589124a8551d4a5a0a2c4388297a573068797869a1e22fb12f43d1941e0a2a4893a8970389fc5596c1d2aed)
(k 7 9 0xa125c9514a4552a891194752aed1124a875267054bb0c50542528fe105619da97105454ee8b5488b186a09da97141458a12229561bdc4b4ed4aa24e2f3157998a925c2e88938c9e3e2a5ee0ba7f2368a9c476aa5e61fc712a4d309538b0c54bb60e1d4790da268b11ee7d82aa43f916a51f661a56228f))))))
(br 144
(br 146
(br 157
(k 5 9 0x1a4d34788f60c9c416b67dadc0fe30cbd5a7989721c69a7d461fcbb47a0c28cad6996ef1)
(k 7 11 0x28c939a685ab43f87f93a1669c1c5188d1fde610ec1998a6ccd3713f3f83dcc2342ba0e955188d22495608c1155a3c2d0a26e9fc1c4accd6ebd095a0f3f1a733a682de569f95d331a65bcdea64dc156799fea2a6c1e5e14a7f0fec10fea305fa14379fc9783c2cd3a3cb408fa89a7599b8234d341d668a3c50715a1fd5583a8493a1e8e1dd070ee23c9f839fca934e9b1f))
(br 66
(k 6 9 0x4ba350b26eb723693896c1e160fa44d553b1172d5bccc97a364ed6efb1e618f1b8584b98f1b8c89f1f49fa8a12f1b9ea24318fe35a556eed)
(br 96
(k 6 8 0xfb3b5460fe99cb43fc7d1e7508b23cea1f6a31da61a7d1220e9f22c8750c145b89f8f887509333ed7a95)
(k 7 10 0x2769747c4b8fe699865363f07020b3b43cbdf621c2563e9720a25d2b2f76a8c7688d11e23aa69a234a914296b0c2a60aed2ebcc454a6a54d20773ec14469d4999464586b4cc8b1fcb6959688909f829f47689722c7fa6a557ab725e79869becd20d382ccc1de165b91626e773fb0e5a1a7151f74513e549a74d8f8a54141cd8e31d16c310e3fbed42ad))))
(br 149
(br 136
(br 146
(k 6 12 0x14351d0f287332868c90f5bcfc79d44999199f9419385ba873f49ed228c8d2549f2a45492a8b09f42b06ba11a5094a2dd3e4513ebd1866089f3ca565a2f452b1cf3a89fc54c41cee4ebb)
(k 7 11 0x2b67e8b3ec96a7e22c459b6822de662ddf68511daf86b15c7f9684fcb6662325bd35517d8c72dc7f61a5454caf97e63998afcf54d7d89f31c799fc8f61a94618a9cccc39685bbecc3a6c144648d9688d2a67a12d93a1cc708738a5d76b5))
(br 94
(k 7 11 0x871fc24e9527e7e1fca525c3fa7e5a21c9727e368512d4756a7d9da276a98ff275464aa305452792a550e3b53ec1031a5c7f9687f92bcc3b50a9292523435a154624a7d0fa44a153e4f40c7338dcb5251167dc752ab7)
(br 143
(k 6 10 0x286a8a9b1d08cd0d5a2324790e4b98e361ee61a3c9f21d8279d1451ca1d050e0ff0750ebe21cafd05e6164810f7459da61a569b2d)
(br 150
(br 74
(k 6 10 0x18c871fcad0ae7b9762da3c4f8ed2d4c6a33042329f3188ec650e850d67b946494f2475163b5252d9330feed42adc2cb4757e36f3)
(br 64
(k 6 8 0x1fd0f4943891a23c42a5cc71b0bb938536c285468ff070aeaa34757e36f30ea4ce0a22d0a1466b1fe4ab7)
(k 7 10 0x2146915a1c48558a5c1ee3f9a47147a943c8fa51c5bd4d0a9f15a6089f429e6a1092954b54488cab4ea494b5468b72c49f1e618e3741286a6c650a2144696223c319250a970612b47d42a7c8b5d20a42827c9731c6e6610aa32842ba943f8571feca8d1474ec52d34c29f928b7465512845b90a9f768a325c42a7d6a59)))
(k 6 9 0x5dc9c10e4fc946da2c645696e60c3c18cb1518a2ac4529458290ec75689292a9f6092f27e45c943b53e43b050710e31c6d0a5445f92e43c6de6a1)))))
(br 159
(br 131
(k 7 11 0x10514a82ca416130a94959695d82c4427e522f48cc467a176852f63a1464a8bd2551a870e22551a69a3c9f96ad4948950c0a56be858e89da545a9dc82a844f94242d5323d2a858cbb425a7f182569a53e28c9f5e8bb0609663269aa27f5091934c4f88cdcd0ebb17a2a69f2292a7f88869ccc1149588a767f13b41aed1e2346910e414ff1118e3fa855325)
(br 59
(k 7 12 0x1291823b56e50e5b0f10a4de9a56e5e1dab720a2ad0ac11165aab6871d1f613b5a9f66d11d5ad74a95681863a855b8fb60c64698a95097a1fcf18785b8575191e5925b5d0d69daa633250aec6516232755aa4a4944190b3aad427c75214a50c2b59689f82cce862153d28299d142b51eb516a2de670515a429e65b88523c42adcff25ad9f711)
(br 140
(k 7 12 0x31cb714a8716e8d1ee7da868f09576a4a21cb79d85b8f747a2c2550e5bc94fb889a40c2ad4793e10ea511eab16a76a7cb20f72b51e4fd5c30a827dc44da0472dc8ea1cf756a3c1c4594396ea30f7ab87d0c2ad88a7eba57c5bced113b45590f1d13e8e9db811f6c14aa144f8a92550e3ec54ab58ea1)
(k 7 11 0x284234875188b5baf47b91b9382c50f1b698c785a1431cb723e6634e4a2148731c1a72d7ba3d6a23df7111825b83b6872d4be1e2dc50d37999dac18e860a845baf46396e8523e3613e8510e63a8449cb742a3e4a8909bc742deae47c950a4f51d10e63c954221737217439684fa14a1a3c4153e3046d2a51e7d0b7ad90512aaecb6868b08f3aad4fb18e22d6e27cb72a4953fc9622ad))))
(br 169
(br 94
(k 7 11 0xa1a6e7da67150fb97821516b73066e26ec112ab799c742d4eda18c11da99ade6f2d0ed11a859a6b551888cb48589721da71b428974543f916952669689727e36855bcf44b88725e7a3ccc1448f30579691669a8c234854fb04ee42d7e25c42a7c952256e26ec10fe4bb4e0f25)
(k 6 10 0xa1c7452a9a50d0f2514b1910597927799338386f18c6b0c6890de8b15a42952878da847b8ad24a712850e214929e52e1e4a1295164cd254ac442b4b7b38a125435a163fa5e872d))
(k 6 8 0xad8f91115b1f4592742d1f0ea42c463647c5bccc56d1c3a8895a8631250b4396a5c41cd256834d0d6e09aad8f8691c43fade2242d0a95))))))
(br 121
(br 123
(k 7 11 0x13f23d1b08d96a224ae531f0890e25ccad3d3a91b44c2368b1f4288fd262a11f408975e952750daa48ab5ea14fb411278887e91b2912b4bd063e1fb494ad152571f9793f22a82caca0a5f490e246cb43f652234a9a0c7c20f3f2b91a4f6831147ad4236bf4bc455023f47f55c7e92c3)
(br 95
(br 97
(k 6 7 0x19c85912971fc42e5e25a7995c1c54642224a18da17370fd1fd1e2a4469fc972e8479fc388ae47a5d131f)
(br 118
(k 7 11 0x4a834ded533f11b2d2065088146d442a27ecde562148d2a260cacbd97c84969370a9479032fa492d958b2cde42254a91028d9fc4c17b311032d9f90726f03928854fd2f90c2c7e91a2345092b0b2ca2eaa67e2148d1e255c2e5a21489235831f)
(k 7 11 0x9b0aa1c4eaa905ba6ea338a345250aa1224a097a3c63e12a3f95e5e23442902469aca991a1e4712e9fe0e2a4a110a408e2508639e37b42d2a7f2ecde234f11425b8712853611e5d5492d8591b073094731d3741c4798e789025e9851325)))
(br 107
(br 90
(k 6 9 0x9ec2c42d8f2d0ae146f52fcfc20e4dcfd49428897a8812ad7b2f0a2a8e5794878a6e8226d2f1463f4714453657a48fd4951109e2fa344dd067f1f)
(br 118
(k 6 9 0x4b5211fc1be36206923f42f4ae9b90cbc2265a1dc4a90a9b0952ba26431f126156778f8832ac9e3f84687f4aadc5ca8c508f5469743ba0e85b289328c7ec7c5193c15c818f9fd133f)
(k 7 10 0x4849ec9c4866e31e4e7f24e13c578dcfc176161e29b3d6cb1f22a3a91f4288523e7544885cbd1f7a84d91226d527508a2ad7a8525e88a3ef53e92746c112225eb27afd4c49ebe204f18fc0c455522154244d24df411e242cba42e4213654d967e2431f067216cb3f4989bc0d071025954178c7c2b8c7419e283cfcff25)))
(br 99
(br 151
(k 7 11 0xfd0ee7aaa447ac50b12b9085492af54b62a7f0fe85a242a4ad3a8fd0937ec6c56c2d0a59c859fb137aa2b410a544895a4c5d0c31bd4a898189317440a25ea08390bf437c2c508b2284308dea59086f4a9fc3c926a9b2c944b890c2d2a1eb254851b54bb4388fd42d0a21e060de897a87aaa4455137aa56fd42d26b5)
(k 7 11 0x27a44a3690cdc9090b93c1c95a163b60e14a505435122c9592d61911454f5a0d7e4e7f0a0a4e361a4b1222c306d46ebaa4ade444f5afd064e3d5114b60e8f2564ae3628423a56161272b928a941c7ac6d0b76894a2296a3c8895c2152a1127aa15270b5a92b1271b1fa96837c9deb13112568a17ac2e833f))
(br 91
(k 7 14 0x137282890428d25ea2d0b24e6e0ee56a2d56494be5048937cfc7a93f5bcae2152549a3c484bd9b9613d447ab44151f2b2e89721737449fc485862565ecdced3f92d47828ca9379ac2a495379567f11e9489528ca992bb67f07)
(k 7 9 0x484a99e25cd4442e4e9092197a3e6707f929e40ed9795e524bca1c7c7f559e32d22a90861a4b271495a987153c9111871518676a4b2b23f21a885a9db2f09b1fe5e61c843c6bf2b968792a45b4ae7f06146aec978bb468f5444aeb50fe2551a54bb67e8f))))))
(br 133
(br 99
(br 91
(k 5 6 0x24ef52522555640c5149f2d90cbc129aba54de255573f)
(br 86
(k 6 9 0x9693f4bd1fa09d43f8af9fcbf4491f4d92e631163fb0c22c6d254338fe45d747247c8dcfc81cbe82ab)
(k 7 11 0x88cf482957250b54d8b54b92b2d0b58888faae4a224529569b1121b55f45a841135f9b8894865e504ed0ea44902b59fa4ccefd1422fd3641d1b4b88d92194c7d3f0ce504fe4849f2f4992f1ea529433f25e286a12567f111194dd419f97e26f572bb41afc6c57d2e495424a52b073791115d9fc1d2f24e9fa224ce5e83db433a5e8d93c93a7e88a5e4fd5d8dd055685)))
(br 91
(br 159
(k 7 12 0xbf17e55d9c69aae4757b371292acbd429111372d3f4ea1d4bd7ad045053705fa2d522f53649d54ea2ac224de9f4285fa2c8190a889bd2a2f60b3307d498399d51a2f4a324d1224c733c4ab42883cec98a42bd2ad2aed)
(k 7 11 0x1fa92c9c49da69f24a76844c9d3745afc76a4b0f1293c4ab15678afe4e04d92aab2f64abf9b896ca4bf282ab05792cde5e17a50d563c94594dd4f187c0c5566692855c964e28ebf2f60e8790725a2532daaccc12f33aaaf65f21))
(br 107
(k 6 10 0x206093929eaa1294b533bf446e1e5f92646c3b8ce45afd564f85ca6efd818afa5e8b12f7697b1b90a1424d0312abd2b84de066f27ce6c1)
(br 95
(k 7 11 0x10a45aac83bc427b274a45289f3b50b077892541d0224a6724a619172f076a6d0b0755db483a362143b60e95186a5788fd46d564f1377e9292ae5e4de362ac7892f55c9c2ae4a7ecde07410812147f23661928f13f41564fa167f0776916bd)
(k 7 10 0x92987212369284957b1b90c3c1dd562255725e362d42f65eed1032551835ad4c34955a30ced609254a442c6c76b042ad0a30888a14de1ad6a112c11568576cfc2165a5e837c14ab0c2bd928c161c860e9f)))))
(br 118
(br 91
(br 135
(k 7 11 0x126750735887aa3d527d1ea92982494735ea2440d29928b0cb5257aa34448863d53b3592627cfe952be2f60e11b531212f65a8da8c9f3995357459254adc8460d251e495415585e92b294945f9122267e8dc85e285)
(br 131
(k 7 11 0x952169249607332624ee32254a9929254650b3f04a90b3312f4acb69226c94a7c3fa5606234af91e8511a42a8c4a5eaa91463f88f42a567e4f14999899a7725819033d42ae4a4ee32859fdb44cd824dea210b5f4de7e8d93b173471122c489234e646c6b428ff5f96cac4b93f2ad0a4fe4a4fc42a7e36bd)
(k 7 11 0x12146c469264a8255a65fbc4ab428852f41cda6f58d893152f563cfc2250a8197a40cfe1271b478a923a959f84aaf5035fcdc8c88b0eac1908c74a49489b2558f218184b8a93997275145a4a0729145958a9a4c1425d12224e61f44ba2572bd8993b145594fa5492a932421f6934aa1457e7e414a6d7e56f507127c6f4a89b428255164b95c7344af6372f)))
(br 131
(br 97
(k 5 8 0x1424a95263897ccc5747d2e713042565a4b4ee7a92d3063e8f)
(k 7 11 0x2a51917e4b4fd5450247c742a49547a063c48fa3e568d2367891eb125612a305533f27f2b9489da674910f9faa32b47cbca891a4b4f146d0a22439a148d60895a6c8d4143f57ab911940e5a4643fd7e7f299788503fdd50a7aca47a9421fd1942c144d9257eaf6a69f10a4f88ca156211f3f19c3ab042c49f9f89b60a16da17e4b8ff530929646142a7d7aab))
(k 7 12 0x12503d51a85af8ab242938cc6c34e8e8f9261275f54d254bd1e1dd4717a4a6332f51819c774d83bd1da685235829f04652a54a3e4a13654cbc4291a9f2ad821871f17a439872f7eafc152930958cb0c27b19498a0c7d56858d90346d3f47c2d63e819860b5216cb1b1125ac7d272f7eb1c9d8a0c649fb4d5634d194f88dcbc34e361131997a7d462ac4fc6c1573f236771f2428d88546d3e10b1349cbdfad7)))
(br 130
(br 97
(k 7 10 0x2247f4dc25a889fd5b27088a3e4e294ad97b1c49d3e6087f47c3c50d1b18f2fa4982f71124393e12f99d252b4b86d077a4a231925a88a927147c1c1d4484fa935883b9272111238887a3cf3495687ba4e97a2c63a4d52b7)
(br 91
(k 7 11 0xaf9119fc6c445628ec9c9d97a12e8524caf86f9fc456217a8921441d2e699f53e4b4a18fa37c45212aabd10a568fa4488537837a257b4997ccc2fe8e224499527d9f82a4939fcecbd8e8891727d4ed3e214812a43e90b2110abd4ac932568997c949b92b7b85ec844487f2c489214bd2cd265efb)
(br 79
(k 6 11 0x23e228dbdc2f5824284dab49daba8d9e255927466a6853ec1c3d61e6b842a24286a67f2f60e2b48f3c4d711e28f2d909279597b073ec9421536699ae214ad7b91926e0eb5)
(br 85
(k 7 12 0xfebf43c588ff071250bf5695eca2fe3a22c63bed634711b9f9ae46c494ff275f82a51934d1e23e4f1146dee0f149c961e1ee8f0e66f0fa2148a2b4856997b2521e15d1eb583d4c4b52e5f8b6a14a8a32a4ab58e2f42a519a4c1dee2fcc741cbd1ae87a4e4a4444da148891128485609fc3fa32f77d86f2228f214ad1ee63a4d6b2f)
(k 7 11 0x92a372735d0f0a99288f5ac1c8a97a63839d4c7d8394954cbd7b8c72426393c54d4387a432b12783af64a2f4a49498897af77d8712044ace3492a4bd5acbc6b91146dee8785a9191192a51ec17dbdcd70b54d8b547b1e5e93)))))
(br 136
(br 99
(k 7 11 0xa19bc611fa7a8da1bd5341494255362b5522ec549d4e2b51ea4d854972754cd2506d1d51e26d0ab597a4c93856d067e49c9b1fca1a168e1c48f8fb22cfe5067ead0931fe3a23e8b3ed6285af830ab427a14528459b55a1854942d052510a568e2b597aac0f541d2e6f15a8b3ecea4fc999f75f165a0cbd0a4ad3325f253ed2ab7079a5838ad4955248dd1e3e2b4b52544a94b291623faae5ec3)
(br 85
(br 159
(k 7 13 0x5baa445ab42dd5235d622dd5b451ae47dee2c47b96e4f08b7bb4c4faf6665241ddee6d2f68212f7ebddf685056985ee35c38bdd7a7d847bdcd7a0a943dc127653debab745897bddf69509f5e8bd528b749c9419d2f41c34d0a9f0e2548712a42bb4ea68f7b834d3e851d5aeb5)
(k 7 12 0x16f2f17f271ae4b96e4fc3c3fc1c2de5a2fe6610ab79e93d97bdc8fa8e504a09867f9396512a3ed0b2f5b84fc9c46e832f16a2bf4542c7dae3d45bbec12e47bd4a53fb0cb5878c30f25ea2a69cce0e09f41e6630cb52fe4e87d4c8f87ad044fad64f5f12734d3e5fa1f470b58e8b50c2857e8fb35e8a544793f50735deb2f7bd2405ecb50a7f83897925839fd7e1367505ecbd26852556f03))
(br 92
(k 6 10 0xf711942b5c494fa0da8d1e56a9f1f6929253ecb2146752668389726ebe85ae8751f4855e8a889595d0743cf3251ee4be3217af7afccc4ae1e97bed2ab7)
(br 71
(k 7 12 0xb5a147da92f708ead693070bb42a0e2d4fb7bd4c5692a54976176b583cec1d5f6930c25a9494ae5207d3191a6992734d6b0f0aea3577079d849d26494b55dc3d071a63e869ca56af7a9a7c30885498fb3a9259488a95b37d242a68299cfebe10f399334fd24a29ea92cfe7621493133459f67526643cfe7310a9f03aafcd3998a9a0885255f6f7a9adc14a4aafe4e8f87f1b42dd262b4a53fd261e5260ec3)
(br 141
(k 7 9 0x870935a9869718608597d250e18cbd4fbdc5eaa623333506764f986bf25a8ca822d676162854fb5c4bdf6618f79988d1f44b8ad3dd167508b1be666192f7da54ae2be9787d3a8bd42d0442a2b3330ce6b7)
(k 7 8 0x4fc51d6f0327ef70b54953e4956e61c3c5f9ae3edee1fc874ed3e618ad4954130d6f2f20e494b5978c120f2520eb54f842ccc27d0a46c956e16f2f43d861469f16a92cbcc30fa469333a8bf0df3f4bc516675f4aadcaf29))))))
(br 91
(br 74
(k 7 10 0x24e7f1b11327236f70d6388d21132d2ae8508146d12bd40cdf3312b49927465074ae7646d7a0bf9dbc4ab81c94031bc51b5fa264e24cbd7b8ab2f65efb1023882b8df2931e061574aebe55e6f6131d26c3)
(br 66
(k 7 10 0x5ea242055a2257a4fc63a062fe37550aa30ab6ba8b156134ad409552b4269bc61aea422257b3312795849cfd27ab92741c479032b9d8932ae06164891857b250fe24c49d7c47cec49aacbd9388f7b856cec810b2ab2f65efb)
(k 6 10 0x81a76204aa0fba48ab819c552485034680defd26a0425cde999f6895e84dcc72aa2c63b0c47bed5b1515256869448892b4a99f88d22456a0463aa5262b4a924c9da26061c4812257b25)))
(br 97
(k 6 12 0x97a3e1fe4ead08f8fa4efd1fa12d3fc9c7e879154318ab2d12a5ad752ba1c7c588872acff2f56b1c5265e24e2b65f497e89560bdc2558e1632f47d2e14a56a257e2b44a4734ab053e5bc95c7d1f07)
(br 85
(k 6 11 0x22c97bec5ec9410aa17e81b48523e45a08618a9fd5ac7071215fad70b517afb9788f2fca98d83ed0a5ad253f24e29a3647d4c9f97a2f4b5a4cbdfaf72069f9a623d6b07)
(br 79
(k 6 10 0x85304ad1824bdfa304bb9384a90ac16ba0e6f28e939ae2f60e28cc134cbd1474eeba4097b0730c941a75357d3b2f50a28cd617a47c94854a8afbdd5ab5)
(k 7 12 0x23c8f91eb50abccd25609278d91983afc83885494b57e90378b5c5f8c123cd731cde3dcc220f3f40d2b26ebd9288f46c95a92f77d8a3256a49ae7b9c4ad0955da15031123dce2bd5acbc2d4fb1fa56a065e29afb47892a04f124a55de2c16b92724a8f3f58e93)))))))))))
(br 99
(br 86
(br 97
(br 71
(k 6 9 0x79cdc938b71fe6e1fd0548cd32d23a829058c9faa113741de6f509d9996f3f87f97a0f11143574c621e221d5193f6471f)
(k 7 10 0x9ba2c3fc7f2868da5e9f95a0c2beff4a8955587fa85062242069a8291d4aebe6b25a2863a888632a60a834fc1c8ea2215695285fefb15f318773a9371d4af9ac7e0ae98e3a8320ea192d859ac22283548ff4d4f927256fd4bc3bd0c358548f29d419f71107e94df723438439066d1e43ba2c27cc69d28624283979fd571f))
(br 125
(br 127
(k 5 6 0x49c4ac64559171f24e5488b20e3618caba1a849587f2a43b9164aade6711)
(k 7 12 0x1030a19fe068faac4d89ba369b50a068fb3c6784d906cf50c149f95d8f847ccd6e24b3f13f23d072b67c445f8f74789b6789b23d3f2fc22b433faac50d064853f46d36cf5089b19e5f95347bdc439411ecfe2829b67818d05348611f9ec49682cf47cfe222ac9badcbf33e0627e9b2327e92a299062828ed7536871259faae3f23))
(br 90
(k 7 11 0x5b91f4395623eab67a54286ff4bcea35896a0c35c4d9e42ccf11d4bd06872ae3e9708f86311e86836790308fd7cf31115383a27051114b60e8fc2cd69f1035265e2ad230a9aec2e3e44457e2282a7c0f2954fc2cd69b20a57d052bf115b905041c44f65b9d65e2243d9d6460eb114b52f0a9889ede644c4fc7988a5b23045205fa25b272228ec7cc683049cf34388911799ed9e8f)
(br 69
(br 143
(k 6 8 0x43cbc1fd19a68532229b43c8c13eae98e86ff2ba576bf0b115a495fae9132bb438e9330eeaed0dfe8594325ea1d247ed7646ab)
(br 80
(k 6 11 0x2fc23b430cb373f8329fd7f23133af8af984af9b62225f3344e0a232b13dc185367f91a7c27e260c69d1fd7eab05586b99a7e2618d7f0b10649d0b18d7eff28253cff23d623f65e14b2b3fa16f3)
(br 122
(k 5 8 0xb72aca0cbc46d13a384da7ea64cd1397c148986b5fc2c978fe16f374bd1ef3)
(br 136
(k 6 8 0x1dc1fde627d36470eaa7879cfe5615682a7e261d47f42d7f3116e79a167f9ac4ac3f9ef4391863267054f899d7c308eb235b8a09847b10a3cac5e68f)
(k 7 12 0x8e91323e462fe1623de7270f34788fa1cbc9792f8e9fe44d438591342de62ad053fc89bce927728a4164a1e685d048ca178113e61368bf14385a5e9b23d024a88cc8d0b2d250c8f30c76ba10b26ca32111326d3e42d7f311fe6b1e68f1ee799fe4bc9f3fe162c47f9ae3b439688f4b4a1bfc89bcc48d273fcc655c744ce325bc169285)))))
(br 62
(br 130
(k 7 10 0x4fcfea290a844be32f516e4d9022dc9b90cb427d2fa892f4d8775b889cbe33491511eaa92a6919332275197d263219e9b2de5a1dc4fd5631a844d96f2d90d3c4fc4ea04274515ba172196820e7f2f42c4195383a7d4211f531073f2044f89f9faa5eb25)
(k 7 11 0xf348ee32d53426c979682872342ebb2d1ff2142d94418838f842c6ca0c4de613e55c4c4be669b85d144f91326e8211f1b11f1379bd427ccf19e8350a06204a98f883083a6957071571f7f84eaac4db3e161570723de725))
(br 146
(k 7 10 0x33cb71428329e2ad312865e26f311ea4b50b4323a41a859e9b07f508ff35afc918919128729a829ee5e0fe7b0f73707a9ecff2f798831e68ecdc33a5b2f48d9e8f1234399e484b5a1690a75571f0ab33d3619e9b10b7aa069f3582468167a6c67a7c4193625e91a6d3aab8f84e867485363f8a091506ab0fe41a7d422dd2f11147cc72325e2675348d3e48d6f0523a48d06cf03f9374bd52f53dbcd1e61)
(k 7 10 0x8f8278fe8350aac1034d414d63fd2f14342c44a1a37153d441d430541a7c4f88890a7aa7e8627d424bd238fa6c444f5979231113d5524dc153e247115b945415150d25b87f2a4f711282978a93dbd5e68f)))))))
(br 107
(br 121
(k 7 14 0x10a8b24c49c2c4592605d1c4de3fa2c97a16935e892bf57ea1125498fd2667f458859ad7ea50889ed1e23d071ac85a252eb51277683e9fd262141e64e71121769fd1eb1242978955f8752c422c862b9272725e5fc2ce22944bd26a17eaac0de955587acbcbf4391b4b87b9fc979bd2616d5fa1c972e88ad2434963112228a86b8dbd453e227aa4d1ea9)
(br 126
(k 7 12 0x851ec5e8224f6bd45842af64a1956a22cb58891b17b5376a7c4982168249c9e222148daf49328f1f76aac5496a2253e2e4a51eeb53d87555843a6c9f2a5da505253b5272f1525e89b27c3f92e4faf4ab152558675ea4e4a08592af45ea4dda2acb91259b8bf27e82bd458970c681a5e9b27d6b0b)
(br 131
(k 6 10 0x9726c4a5521dabf2d536428b517aed3d89b136851ee5e9f2862d5134ce5e26c82a2271142444e24da16a6ab089a167a1bc9f13e2ae5aeda18ab0bf4d87355a16670b)
(br 136
(k 7 12 0x4b926b112e1e43fbecb54da942adf65aa545589f3f82d4b141a7c93133aea8a58926ab8c82c4bd41a7cab1724aa4e4e2d4bf13ebd0bfaeaae1626681a94ab1167d89fc94c2bd23e9793eb54da14939521ad7e0eb33152f7152939788c952b114a2d4e221d52f71fc54a4e468f)
(k 6 10 0x1054bc46429acaa949c8c26c41aa65e136a19189b11931bb50509ba38a3c9e0a26e3aab2332f0b51ecab9383dd3e831063dd42ab8c89f15d334dc8c4d92f47d562848912393a6d1f31c2d0b1b)))))
(br 95
(br 121
(k 6 9 0x9d2222f64aa52221032f1164aa114a2372f49542fd06f508ed4b8a124a76a55570b0889951e23c8a9dc98c444e94222b11222f547986661c47a9e49d2823d4f6859ae4a1646b2749523ddaa9)
(br 126
(k 7 11 0x429ec164c240ca0a064965e1948576af5129f23e7d8e2ab043bed363b52e3b52f23f2347aa440c35af64a07b4d85ecfd0e47c8df6a508ed4d161fc8b23e93a3685475564948b97843bec3fa2e460df250ca428632475d36a2e16a1)
(br 131
(k 7 12 0x8ca1437c4418d1e42818cc24ea3c8582a7c214c220a855581531147984f72f152ff09f4284f984f70b119358a1558bb0f52f6667b206ab97850cf454ccdfe10a3d4bd3dcce172513a1ed5254c5eccc82aa68f24e8c95385a153e07947d36a92149d2aa42e628fa5556ed)
(br 136
(k 7 12 0x4bc9f11f3093f7daac14a50c8d0e7f818d3330a853e3fd2354d2f0c31b55c64294a1438bb4f8509bc929848b55c9c40e4a27e6648d131ad3345c2c2154a2551610b52953333589b0bb93a16952a662136a512aa97d9ec2a4f624e4d818cc33354d4d3e1369d2eca9061529527b0a1294a930a7e468f)
(k 6 9 0x153054bc27d429689f8fc8c82a5e91891984fb2472725e7f85709f4587b7dbde471909b266ab29c2d0b1b)))))
(br 92
(br 91
(k 7 12 0xf51168507d47a4c7d905899255350599834a3c97c4e5a25f133ed7a14f37c4c8f3ee2224648e228f14d99a2250d7a81c1c2f60a889117fbecf61579b92591a3d269d20e254f544489c14889272347a7c5e90a17a890e681274979e44ce0a41d378593750c42a3e4661928409113aa3c9f25e858bd21646cf458a7c6d070758dd7446d272b40dda23c88b3df69b)
(br 77
(k 7 13 0xbd449432f1121e6469f23e83881a431f319254fc2d6632f1239295d5ac7d264451b24685a372520a27e5788bed9e851fa928814865e1055052f48d023a9159e1e482a46b54fa3c23d0b1052f4fe4e91f2f0859bb3c3591e61929052224bd0a1d4b37157488a52955a89bc6d231025ea06fd0bd40e5e85c1dda2f43fc4488b3df67b)
(br 71
(k 7 10 0x4151148c82a4692845bd622cf126284b12762208545ac5eaf320e82a221ec9397882a4c82a7c928851b6228f98e461f450a226d0d23da559f19123445261f711679fc5092333c76bcd624444991367cbc928815ac8d3efd)
(k 7 11 0x41c9c7f13afb05a9112f53b2f286ff4b8834fc1c18ccf1bd423fd3a3fccf4447fc6489c2d163fccf44d1f1fe67a171b1199994320c637f87b18e17074b88fc2c4ad1f88a328349a1417a88a74a14588b20c2ee0e7b20e634b89ba0d134988b25f0785bcc47ced358853e867aba853b423f5140ad52e06b2c516f324d422f5072268399d3efd))))
(br 80
(br 125
(k 6 8 0x2a63acf30c8c9271ff1926d56152cf30d1f1b09b679621fd1926d563dcb1162cf30d1f1103fa14c38e8a92c42948523a673faac47b0e46fd)
(k 7 11 0x35926589868f8d9532acc383c147e8a9c94c383c2c4995613e8f2ecbd308cf27f131570737897af489aad1647d0723e83a3d871115205d9f9fa3f56254cad06186b1236a94789320c5e9628b0379b5765593f5ed06262f4b10693f91ebb0feab0bb4b90647b0e0ef3))
(k 7 10 0x92a2213f0776aac24d0376adc27e0e7e8ed19e8b08b93a7e8d9f56ebd0e24787b23e2242c979ec24e5e8f9292f1c43d93e8f76aa454e361ec9f83847c6c4fc1e0a2dc428794aa7c38a3c5593f1f888872dc7b22444485988fa47a3e9397881cbc3e90a1f48583a7c24eba81c7e16b5))))))
(br 129
(br 107
(br 91
(br 77
(k 6 10 0x133267210c199c751126e91cfca9abe889298587d494b591a7c99899a26a688822a614491b337984085ecdce6102734ecce462049d0de2f5173785afc4a6a69185ec96170f)
(k 7 12 0x11579afe663e87d1e691afe4a9d0fa9f07d494b54f87d0958ebec2f617254e9ec174fe4dc732057e232b997e4aca59e1578ea24449fc4967e85afd3a44485afc7d115276852f63a894fa2c4f844a7d162c49f3e90f14e4a4450f33df69309333c9d40840afcc24dc88a3abf45887a244ab3d6a4450f2fdf6a3))
(br 81
(k 6 10 0x24c94952cf0bf79846afcb94f879ae502305526111f5f92527667afe3a888b2c7cb979a2c446764fcbf91bec9193b2545cc45234f87ec7c1d444bf67e5f79894a0c94d252d25278a2d9eb5)
(br 79
(k 6 9 0x2d50b1625fc445aa230716a22c1f48194ad492a52b97e8b516a589cc254359e56a57d16b9889ec41e523d4c21ed162541ee7e839944abc491865254bf85a764ac1)
(k 7 11 0xb9304a52a460a2217a17a54c950ec19180f67f5ebf424b2937b061614b1f133529bc4b5210de2bc966e1fca09bd3abd2c41e438a2c39cb4deb579a6c24ac191845b044d8b945bf61649460a84a96781c682a911a13b25528c154a0c88a162751a204a9a08a11022baa4282bd3091a9d92a6de6bf))))
(br 95
(br 91
(br 125
(k 6 8 0x11124612af115a42aac255e2890575133b92a763b2712a12a7f4e889a75162f48129a9d9fd4614d98a545c93abd24a814d89d0ae67a54a2a1419d2aad205572f)
(br 152
(k 7 11 0x9d28c3ca6c93a5e9b84493a9b999274bc4e8ff0721737929bc929658892525a91c464e42e6e26d493c442e6f2597a2c4d8a326d1a4bca32168390b9b90b2f65e9b448524ca182a6994b25ed545ec953a2e49faac5950a92bc44d957374abb45684dd16651d5524a5374a8891162c88b1fd526513737a553ac3)
(k 6 10 0x23aa291119f1d42eba8b13a47556ed12a26f454eb0c5591d4ed338385ca8c9b17278a2e5e11242d1d4e85ea6cc24752f45ccc948658ebb4b211a19516a92549d8959795723a652ca758755)))
(br 131
(k 7 10 0x8aaac8aa7c4e9554bd3646aa2f309d548812f439aa65e444358a130ca53e4c41fd431d55840cfc4d91a2b4a1a6d443f84394da89753aa979c9450873548a12a6764a4509365a55154c95e624a98d4c4ac755625249e635317a408a8a6d2798cbd3eed04ea34895188d2528127694a253e1fa4dea2a12b449d5a9d039cdcaba88ad4eaa50ec3)
(br 121
(k 7 11 0x1875590a2b2f13a30d5642de22748d13aa9a0c7c8a876a6c419de3f57045441c95527ed9e5e0ed91a82a9097a04a9928812a6822758751246949e2fd8fa1c26ca976a4a495fa0a99197b2530c5e83fddd53412835f0a92f64afd8f896bb5410f5a09872910610646aa4a8a0682106675ec961737)
(br 81
(k 7 12 0x1167dcbc2a27f97b0c8f8ab97c2c2471f2a5194f9865151967d5c3f516618c328b4108baebf41948137956254812acae15d7b2585cdc48d11085204955dc74a791d7d8fb5dcbd56262bb47d3e444fd145888652e4ab7ea2ced2762757a55c96161254092b2d1254499c3f9123f4ea8b07f8884099c6f92a758615678c94428f192832cfdfa23582ed12540897a4aa15583aa249578a2d9f27)
(br 96
(k 7 13 0x5493a4d8f124a9d4dd170b116cf125979da15d2565278c94ed338f10319dd7645a764e9f24e9b832ca49dab812a5493a5391a3b5723f2f9993b252cf12a54c8d2f9282ca74196529ba8494aa5da8706553d3b938fb09b42bb467a168b338ad494fb12742e6256a2e5eab)
(br 86
(k 7 10 0x54a1c5590f370ce43a6efd0cf30cab8f8ab13e21d861fd5667c964f1d24e9b84195620e83271573792c2c33eae43d0e274ab93c4419ea91fafb43843c7d06021c9cfefb5587f039aa53a3fa1d8647c7524e9f26e1fe4eab13a3fa1d172f)
(k 7 10 0x33c97aac97a1c25e9d4393e67d5c5c8a14c53a0cf45cc557270679cd1626c91a5e87528875092f5586785943a9443a844be7e45a7c97aad0a2ac194b946897ae5129f24a3c4ab7d986a50de2e53e4398609fa164e9bd74c355a84cefd)))))))
(br 103
(k 7 10 0x1131dc79a0422d0660849582777daac3b96e475f61072516eb53ed020ee5bad419d063bc7c4a91d3b8770ce955bbed56ad03bad62624df6284932ad0a10aab24e978ed8fa7dfa7983ecce3ba4c494fa5aa7d5a44c4a92645bed6eb9)
(br 91
(br 92
(k 6 10 0x4bc76c3c4bddb1305ea56a1cbe4a27c91cbd160895ecbd0f76a6c2a27f3ce4a12b2d4c43e89f1fe632576c1c0f31187821526518754d86755a545193abd22291a2e5efb)
(k 7 10 0x22c41d2f2cad44a6174313741e4a42d1642d6b312167d12513f2983830ca65e1572d87bb44be3a799334462642c55cbc4bd1625e755acc442e1e24d4344d37979f536157113cc5a8fa9b838429e24e9571d43c516221454093a870feab8ecbdf6ad))
(k 4 6 0x769dd46b92b41f450e52ed5c98707)))))
(br 94
(br 107
(br 169
(br 91
(br 77
(k 7 10 0x4a44492f43cceb523a949732fca7a5efb8d91d40a2c3ed0f0c7238d8fb22d020ed218cebf21e8d93d568506793e4612d9bb3e1633cbf23aa0a473f4bcba8891f65a1beaa91d3e36214b53d44f636ed1122d4fb2d23640c961e7323a9193d12b2d476ea2245123a6faa90f1064a9d)
(k 7 10 0x8797e8529e919d442a4c33c33e4af31253d4e2474cabf45926a923a48e7a3ec8ea2c96929babb52a1fc76a3a6f10e3b9333b4e642d1d45afeaa2e43b91639afe4a9d0c62149d22e2639876c4ebe13344cca8b11a429cd7e0fa44c6da60fe494f53990a7d2d6469f))
(br 85
(k 6 9 0x10b34c3aa6c26cea136750a64da4d0b110b56986119ce23b47142c4fa6c37b4d0b07136978712f88b2a4d324215e4e8da6cde06742a6d7ef309294a8b204853089b3a926fd)
(br 79
(k 6 9 0x34cca8d87f5cc4422ced20f2550912fd069a5431a16699f4891a69b8da144d91b444de11a42a6c8d9be4a26c8da2516c1)
(k 7 10 0xa9378fd1025c8a939bcd9e971425487f294f621646d52fd45afc9790e15e16678b510b1b8885fc2e0e10e49cbc2a636cf1262b97e24f414dd9f0b7e849c3c91893859fc979bc39885d3c87c965223a6f152578db3d82282cf19e5fa0f2544455666768412a64b2119e5f9414b5274bca48a92ba674f37c6de69b))))
(br 159
(br 91
(k 7 13 0x2548941d230fa4492335c6c234e611313112bf45ae446d134588d91b79a2cfaa923a2fe4a2fc44ccb053cd1616196a9a952c28dd5432c143ba0e5fc95da9d02bbb52a1da44d16bf4e90f0fa5f49aac2ad0a4e891c7488a47259983ce3655a14444cf9184f9acf34151124acf8d8cf879ccfa11199c6c5ce36f3459333cc35c8d6a9b)
(br 85
(k 6 10 0x9b34c389a62d5360ee5fc9c49a6c4f936d342c4438936549a70716a42885498b588838903252d48576bf4419fa2d53618493274ee0f6d3116712f89b3b57ef3)
(k 7 10 0x183292e47e99e3d9e6bf0c19487b06730652939788dc443f90ec191923091c9583292471b6796f23e41647370631ecce2d4af1b79a6c838e64e90724afd5c8bf48c830e69b3f44eb4e3617e41841c9e4626c8969c6d0a4a434d2394a37252528da2d829f)))
(br 144
(br 79
(k 6 8 0x7ed3ced20f2504bd12fd0c29b8da14329053e92a1f4952263625445a253a1fc92a743ea2d72b712f46e6623646e0a892164bd1b8299516c1)
(k 7 11 0xa90a12e5fa08967c6c9d24ab979a5c428a5285fa107253b5e6bf092a670b8388dcbd0b7e88eb3d2326633c937dcbd0b6087725f1b25f3779a6c26c43c612e6370b42842ccc9797e52c94ed7984bcca5fa2c9290aed7eaac214fa2152a0fa8b548bf14f4a87f4bd1244d7e8b22641652774e83e9cc50d233da3a6313a771e68e933978bf85a2d36b7))
(br 85
(k 7 10 0x769a6888710ea42b4de624c93a5e8b23a91a756e1ee45c9d2f7eda434a22205fa07597a2cb538d441e69322ce222d6ea90e216a9b5b8930e28b7988b27ca14144dad4a58888312f27e7a9b25a14b2d97a3a7121e9791146d3e7d428a0a3a46e5e71285fa61)
(k 7 11 0x26c67a467330489a3ef3136b72769791d679825b9e68b04d9847b27dfa0c29f116a95b899a6c4aadc4d96e8b27d832908b548d31facf2a52e061a0a5e2bbcc398fb318a0bcd16cf4d8bf0e60fb42b3cc633d2f19ef345a6d6e20a893044d90669a143096e6090a734fc6c0c2d34f89f838fb48c9f60822d0a8924676a556e9d)))))
(br 95
(br 125
(br 91
(k 7 11 0x31a5643d2fa988ea47274bd169b0ab3fc23a88bde66586468999516a910e3b9534d8aa911474c7330d25051d4beaa474c72325f1345a749ea7648e5e27482a0488a5487a4e1ae3685a483195c8daa26b3f656a3)
(k 6 9 0x1572723a48e4e9b0ab4d89b2a47baacf7110735287354891972a1458cf24695aa633d172f4d93f1cc508ea8b21556fd2463f47e9dc469fa579788d7f91d0ea55cbc8d9572325e92bfe4ea3))
(br 118
(k 7 12 0x4acf69b23ea90ae90c2c1c66252482dd543272a2549218588b4fc9d3fd5393c9426c4f841c2e7e4c6a6ab428a9c9c9fc2c9faa4f62a47f93f27042cc67e96c2d470711f256a9cb4a3a6f214d9215492d20f2525a9892d8fcfc4fe3f2185bcc42c96aa62248b9fc4eaa2750b484d61c52529a92a742764a8920e4fe160e22cbc6268598adc0ab8f9950a13e8909faae3e8526683a864afd)
(br 69
(br 91
(k 7 10 0x246f724689cbc4ce2226e162545492f42ca2654e8fe49439cbd1211b25ef132a8c409129b67cc451a162049b2a646292536bea889b2a5fb2342e6e44495c7459e83232aa82ccdee54d234cc634a4b08a342d55fe6b)
(k 7 13 0x27c9b24689c9c20d3f0b0715487f1854227cab42c447fa1633eae11541541978a147e2248d1d92d444865e88a4b0ba385065e92d450b9b86f1fe7533c85913a0cbc8f9431110b47d068ec964ea32461fc899785493f2342cd626ea326ea93c442946b9152ab8f92f25e54d2594843c8d0b9b99485ae423e653faad42fd))
(br 146
(br 48
(k 6 11 0x28c26c9f2756e2a46741879a6c9f081799fe54e164fa8c5ba169d839ac429e64bd46157110ce51c8c54946558574dbce7f1f0fd4387b3cc42cff46a8e0ea1)
(k 7 11 0x5bcccff23e83a6e97bcc274a983ac658c5ba746b20f2f33d461fb1b41d2f0d6b79991f2dd3716e275530779cfc8da4e838fd49c4eccc3f93b07508ff15228e364ec1cd753276979fe41c834ce1647d2f4dde633c83a7441cfe67a842ddfe46c9d839aea653))
(k 7 10 0x46c46d135b8a17ec7447d461433f89927a9c4425a9fcc6264fe368fbcc49e0e1ec858889f0fea17e8a90feab11147e7e83a6de63dc275538e89b27cd7551524fd3a4fcc56e2a4a51eea10f71fcf7071561ad552367ba84f6fd1074dbcc4d8ab1573d528a51069f2167eaac27e3647de627e0e9baaa14454d61569d27c4e92f1ad0a9baaadcc333)))))
(br 92
(br 91
(k 7 11 0x3fc9f4dcd343c4593e3b5464bd0f4e94127ccf35c4c1fc4c5da7b4e83ea5d562629d3b5470727e89a5625b3749d2f0cf9ba5f210de4592392cfeaa27e3b61e4342d331ac4fce61bd2e45b3e860cf4bd0a88a2c9fa4283c94a6a4aed98a6c2572f24c7fa2d3a10217d0b2b51845b3d0f116a985f95cbd36fb)
(k 6 9 0x92bcd0b8384963ef341d537fa5c4b895a5de63f53e24a9713f9b8fe2a695c94ed4b9ec9b8c215d167da1536cf))
(k 7 12 0x83a7c234891f5074f81f6272746c76d4c8aa372b97839a24bb16b3113152636609f61e4444dcfb410ae83c94389311ad2a46cfa17d5f44ad67eb70ae3b88b5b893a8c9fade524fc9727e7322c20516a39b91f1fa5bd05e2cf1072ad3e3dc971829f69893a8c458afa6d8251cdc20e4a1173f0774dd4de6810ff60bed9ea1))))
(br 144
(br 107
(br 69
(br 121
(k 6 9 0x26c8fa8d3314251ae41f4855c94223c50975520ee29c7da64bc284ba42c7e16ab10a13742c6d13b2a16b7)
(k 7 11 0x11b03da8f25142fd558a9214a98a3c6eca955bbb45b84fcec50a77259385593f3b13e9b09f42ade37051124a88933d0aa69333ed820a14eccb270ab33e6efb7e89f2ac2153654b3c3493b51d0ab78dc7410a49ade0a92a662fcb72accf24c4991924d464d8935bc15f628c82877548a34a90a49adddb2f17e20b4f1071f4bd562e45090aab7e86924c4a936a52663993aa160882a4f1d4cd6f0b))
(br 79
(k 7 9 0xfd10b2310a2160e5bc142dcc14a896c2d1d428853054a2de2b33055d1d2f96860a0e7634eca28483943859a72d10b46cd341cee0b2513658854c6d1e10aab2a5fa2fcb12a495518d308589a0b490d33e9294acb56eed)
(k 7 11 0x214b716ec10859e6d355824c9b919a74f5b9f45b8ab2dcde2fcb72ac5c96e55d94a585c945b8b733d8214d17e67c6d0ab712624d6ec191bec79892c9d4621485bcc69a172555892a7449d0f4bd2634a8c9794f1e651cee364ee4a18ca30a2abb2a156eed07728536156a127e4e9a69323669ced1e09397bec34d2aed5188f2544a89d23a85b4e76772ca4aa4d6e2dc1954a5251faaccc67a46fb49582a9)))
(br 95
(br 69
(br 143
(k 6 9 0xfd0c351e4a11333947477e8a330e5eed0a949e662347749d4628c93ab586ff2aaa290a4b55a609fa14e4b0b)
(br 80
(k 6 11 0x4764e8509f10e67a347fc650b42c6c85885a165ead1474cdfe4de360caa320b2320b3397b042e72782a16215ff250872acfe216922e5290919fcca42aae4e4a491a1c3faae6efd)
(k 7 11 0xad13a5692ab71194950b519822556e16e2a49d609644964e2c265255255ba3c939615bbee76691054b44ed356e4cca30d28f928690695ba8c32aac32aa5824752f11eff24b0b568ad7e9dc4d89686b9da6eff2b63b50599cbe327e87f8a397d9e1623c99946fb1fb499387da8c678d67dc75330d23b4b23fd0b44de225f671ff5599cb43ed278ea0a54d337f867c6e464cc999f72397d256e85)))
(br 79
(k 7 14 0xc149c6090b0712daaadc2160e7e95a12996a9b072dcfd0ff83a5e8da16aa8a9072dc83a14a4a5a5090aad829844ed464eca1a98a147e660d6a320c18e5a9dcce1642c4cd1e359773b10715a4298666a182c9442a3e12a2750b4d5b897a140e72f50c1582285fa3fca11471f92bb43f4ad508ff8fa361124692aa32b45692ab79684795a1a56f2d47d3ac3)
(br 84
(k 7 11 0x3f44bdf6c124a4fc79a74929871b306ce28c872ddf62b49bbcc494fb5696e79a744c4de769f6c13bcec7f9e614d92d44929db3f18692c6d4610ec3569253b5831f0c35184abb4c37984eb0e0e23c39c1e4a1951b7e87b21cc35687f083994fe479bc41d468d19e3b9ec1a64a76a1d82a1)
(k 7 12 0x8f216f32dc509565ba147fb044cc42ced1e2ed33509278f8a123c8fa8cde4ec2ae66a106351c7c47d06559466f8585320e8fc2de72525e46c8cab50e4cc91cbe4e24697a1451ced6efb19eb28a30d23fecb4d5b88fa6c51d3f8fc2cb7798a12acf32169390b8fa8cb792bb41fc9d47895c7c7711f1de334d11f83c954625a949dc4acd29d5b93b11f2d13a3fc7d5ac3))))
(br 86
(br 103
(k 5 8 0x8f15c7f91e4fa0c42cc63b9524fc7c8e842ade768f88747c4fd3782a3a9311d49add52fb)
(k 7 11 0x8fa2d56ff045c7dfe9720a4164a495fe9f1e64dc34a54509258fc9c4cd373b9425363ed37f9050eeff0ab7fc7c237053fd4296a3f074fb0c79a268392526696c1cd624c26d168520e979e677989054ec27e0a26e4b2da187fd94699270509db4e2a0c29f82ccc414f396a772512ac30ff26ef33b87f9e6596466142a2d1e4750f15245cbc7f8fe428d325e9325e7f90d5223a8f4bc4cd0aff45cedf6b7))
(k 7 12 0x30e4b2721c11d34d1e559fe7760b3c1e655c95fe24a2b956ff6987f9e7250f341c8f89d2ca8fa551f257fb4d2e1ff25051c2e4b074f88f3cc9f24afb04da5d0a09b42a3e4a28447d0a9b7987dced1f136857ea2d9e22d2525efb078a2c4fc9533479252147f885479fa8b7dcec4fa0e07d82a7e6611f4d1fe26e5e85458a6a164ce0b0792cb56eb9))))
(br 149
(br 84
(br 95
(br 97
(k 6 9 0xf30794a56e7e9e677043ab4494f23fadd3b11079d14e20fe43a748b5691b22d471f08b35843ab53aa1)
(k 7 13 0x223052dc41622ff28a82a2af30ff88849d51a99e649d0699c451e3cc439e70750c94474b220ab733cff3b8cf495311335b99e8f8887b19f1d1ff332464f8811959e9b50867a8c8ac8e3e8b0ee3f5ee146777f99e1fe631fb231fe734389d8ff276226328d6efb11e41cc12c9e616f052553b3ccee23a99a0e79c94839e69550879a563eed))
(k 7 13 0x9f13e67986a108f7990523a29a8f82bdd3e0777fa0e9f61849bec699268f1261ddfe11e934ee3a30cb549623610d641cfe1ddfe0fa446a65724a6924b4147bcd6e1e7451370507d03b9963aa14d847527372234b3cc9fc8cd347c948f91e23cd33b835c6c8fa044150234c8ebdcda8f49ad41dc8ea46874d88146c4150258511414d24450536a3a8f49bed9ead))
(br 74
(br 95
(k 7 9 0x4bc91a1c5694251bfc48d4251b3c5188ea16620d26347adc978f76791949dfe3de4624eff5188e9338898c31a8d6efb127518870a393bfca8a4e9f8389b79887a5b5344cf31f6a35bbb423ea32b511a881a5428f23ead0ae1de3ea38c9251431d11f83bfc146634ec464e25a889e6692c2799dd6ec3)
(br 91
(br 92
(k 6 10 0x50c6b23c4d893799e412667c465a3fc9f9984e9269f929f43fcf33b9233cd1e246cf4da2c9689dcb6c257d2d09f96c6d192864fc3e9a4b43199f5192bb491a7642823e1f4d54622fb)
(k 7 10 0x1f415d9e8b246949e6b525243d2f8dbb41e5f624d6a0d63b9e47f6188e9fe6b0d230ccf3ca3ec233c47a4c33e3ad31fe47a2c4f467d36221fc8f3fc499a6cf8ebed0a2d49d19f1d48c8787967bed362a68b08fa9ad41a67922d1e3fb0de6ad))
(k 7 12 0x7bbcc9f20e7b90e44420f115cad483bb53e0f625a6327d4647ae5febb0bb839fe0d347c1c0d3274783a9e727464eeff56b0c7d888a47253b43dd1efb5d96a2369713e0c6b54b9371104951131ad52e8f04f525b2bccb2c464e3cda6287253ed36855c8771ac48cfe232694b9a68f07fa228ea0c8f9391d8c849c75a6b511e3f88f6983b9e446e3a854dbed5acf)))
(br 95
(br 97
(k 5 7 0x46c8b2944e91f46a8c0d29d31845a248fa76327eab43c93a27481b08b2b7)
(k 7 11 0x22b5324e5bbfc8c8c14d8855bc143f60e5b8ad1053fe6641914814787fccd4325119609fa5688fab4fd4b93b3fc8da4b051fe23e0a1a6229d14688b3e4e08591bf5ee0d62c9a511059292654e898d2512855ba2c6085bc152596a3e24b0713f22ccafd065459053690739b05424bc44c1c40a3c608731494b666635b9651f0a99ff2760a0e1cc8b7ea850aed))
(br 92
(k 6 10 0x41c41cf7948b59da464960a8f13a7696aa31273e892a23273dd1e24a7d2d55acf20e87a46127059989b4582cc941ccee49c14fa4b42c927053d5dab7)
(br 86
(br 103
(k 5 7 0x93a3c810f71e4d34789334e367d23246c4743cc464e7ba3da6b5)
(k 7 12 0x2c24d984589367d0c626c8faf94512461829fe26c8f91a1423d0a4e85ad7e3a10f4298dfe23cff91d743fc7ac8cfa2468f458615a8791848b08f30ad53382d249d9332d6be7f87744cafa1e9382849a3c9b91a0418d3b47a3e57c47cee1e276f78e847bde4623c929455ac3cf782b4c48e5e06d88c9cb787847c9cb77f89d1acff4460e445073fe3ec3))
(k 6 8 0x33c33d1e4152321eed60a0ebb10a468b58292f41d5f23660c3dda91adc3050712741dda61a3d76a1))))))
(br 95
(br 122
(k 7 11 0xf30e6c123c829e67b1064d882a7d2f20a9490f23222f34785088d47c4447943293d9841960a47ca111a6b7986321c13e6547c1443907231361951e2dd1a3dbccc32507b9989f226b74be0a3dc15a8f7ba7c870593f8d6b79183d9dcb785a2c5190711ab73cce6252a34090520e8fa46799ad1eed)
(br 80
(k 7 11 0x23a6f11b3f63a8b03fc45564be1644c6b8dea367d143d95646c33cf71113a1959ec145848d9e33e8b117d8f376a543ba220f73d93e8f21cc24451b10f2f7d84790e94c1cf3769111f6047309cc4399cbd1b45c144de467987315667a8d238e839a1c35a7c47aac7b136558f6f3998870c639aac9f0ca3dbce0f25)
(br 59
(k 6 9 0x2b441855bece72f0c2769f615713459ec446a64ed2f99876b3e268f0e6999051bc8b12aed89adc42c3aaad1628f114bdf6414551d49576a8c8f91147cde92892c7ddaf3)
(k 7 12 0x1bc4790efb0839ad1e3cdae21df725282768ed8e851aaccf0874794723282f392c7c47879a3cd792883c94de09591d75331ac7ba3c92b5d1612347b3c4a91e6baac99a46877d88cc14556a68d9da2375537c745ba4e7dd14839073ecde41de7259d88f24643a0c8391eab09f9d9563b4475ae8b67a8c2ac21e828392bce3e69))))
(br 107
(br 91
(k 7 12 0x20f25079c94ca3b52a930715a81e72335c948b0d6b5328479ccab22cfa2ac654ac449491d222f35584592a5ac75113cda60fa5ac4492bb61e7707324e1e2d47d6990711f1b79835ad4398d67d9190f0e60d68f69c6ddaf5)
(br 81
(k 6 10 0x21c8eb3c52aac88a3a12a7a95de623219683111262bbcc4ac75568b10e2c5564452591bec2a8ea7a92aed0f34a5060ea0ea8727d060af254f51e4d8892321c358ae43bcdea27c8faaceeb5)
(k 7 13 0xa10b15063e15f3ed152588a6c222f34d941283111371d1372f23a76c1c3b8a0c7d1127bcd5671093919117984cdea49888cce768334c535ea032cf44f4caf535ad62292c8d3e2d59e33c4764a932367ed248da0f3b1f64592a3ec8b5286133e4a086cf0653c8e2b15ac45568f11e18491a1c3992591926cf12388bcd3620d2334c4191d6988f1ac3ca6c8391c947a8af99f1132a2d3ec1)))
(k 7 12 0x41c4793e1ee8f136445054952f3bb059ea11fe3fd1f16a82bdd3e4c47d17c6b12579c1c16a933d64649449ad63a48c9296ad388830937928795a90e0a1eb3724a8db4d2379a3d6e27c82a3c47d11a2a0a9b1579b84de3aa14453648d1d8fc9421e3e3b889a4c28e461eda634e2711123b28798ec7d1eb520a8888f46c92c8c98a465165e92a370549bed9ead))))))))))
(br 118
(br 99
(br 92
(br 91
(k 6 10 0xff59c6d0b41c0baa9928b37a87962834acd2b1912241cb34e8999ec24e36911965e9f52e444498733ccafa4e5771095a3d26a93cc142564a25632f11337f99e6584d98d7a534cb8ca22fb)
(br 101
(k 7 10 0xfb2fc971fc9b20a8cac4414b51e2bd9791f2bb197f88288162ac45763e9b12e49e0a9d91a4c54e4e49c32bf6461234e98c1e63e9b3f57e5343a97b1f78836c94f58c83e896a6255408f3111b889b2625540d4cf23125d0cb11063a9c953b271334ec660a9f)
(br 71
(br 103
(k 6 11 0x126a911f2a491a6d021113ca9c4653d2232b414f2a94991424d52692a62d42d98b2d8d896a0a8ca0cfb889ec9185b7884acf24096c2dc8d6a47c95c4482bd4fd246a1c65069f)
(br 79
(k 7 10 0x2227accc414f120e569325a788635fc0c93a0e1531941cde4450720ef512d938638d9058396d6a20ef509b2a46399c45035fd4c13949553057a8155eb272fca78839584993b2b54c1622f307e9533f9589b9685d93abf09a2dad48c93627553058894f81892afc16eba1e4817ead63f23)
(k 6 11 0x10511182c8cf30b2aa60a416222d44196a81079a531b5a91b4fc5a9072b82aa65e2a4953c44e93626e959a5521532b40c144d8505394f48a795492a40ad64693)))
(br 61
(k 7 13 0x12f29e9bc8d0b33d0310b329e2bd013ea93160a0de939bc6d0642c82af5ae5fbcc7a9434bd0b20af540d3e137053cc4ce0b2f1535fc2d7b0712f969f6254a95f8a9828a78d797a5d624bc91a5f4f35d2614b48d6a9b256415233ce9e3d5054667e97a0c42e5a8c8f314e4dd4e0b0720a969533cd0b3587920662bf17e96a0a54e324647f918bf85b5d3e40c9b50c5a92e25d1926d072b3ed9f11)
(k 6 9 0x33c102b5979311371f91a4c918815a8895fa7c2f52e1f47335c40912bf206276227a9fa834f87e95262cac7fa7e97acc91a7ed74989f314cef3)))))
(br 84
(br 91
(k 5 6 0x889eb051fe97882cbe220fa8ccbdea970fe40e6e7f8a0c467eab)
(br 71
(br 103
(k 5 8 0x7b2562256a9304ad3f8d9e52647d2e24d0347c1e48149c6d6ac5)
(k 7 12 0x3d441deb0513388a06bf0f54992e1ea9f2068fa36871022a92b18a7ad7c95ca636935a87b266506069f5f859c44599334fbd426e505514e56a41c6d8a9382cbc2744ea7c5292a3fb5c4fa9e222fc2757e9f8f8b54144da9e95919418a7c6d6ac535d272311d23b033d46bc456a2c49329e1e656a49397ab160a4750327f1120e7a93388a7d7ef3))
(br 61
(k 6 10 0x16b2f2362f67e236b528e8ebed9e4fc3c92ecf50c67bee2217ab50a9a5d870583a9c2ae067a93f33c3fd3741bcd26c51e654c9f24a90bcdea3cc9fc1d7a14a9f843a94f2592544abee22bf)
(k 7 11 0x41c5596ad7282444938296ab31564fafc4468221ccf24cab8c91f12b115a86ba4d0347c5f96a4ac44f21e42ccd788d042f682b510e5292a8f927198d8b32c4bd1622d57b0b20a53b0c2f61617ebda98af891a9c6622ab838832ac5055646d115ab5c46e82257118296ab30bd928bd9094148d2b88afde671))))
(br 68
(br 95
(k 7 11 0x12d3dcbc59bfd0b839491ccb323f2306797a4619e17037e93340c1863e93859486332f0c6ff0439391f4d91f2047ed1cc7236589fc743dc2de6a523e838a52745293a631ec8fa7c979ff07938a527cf309f8fc8dfa125a998c9387b91a06fd3ce16bd)
(br 90
(k 7 13 0xb71623fd0b5e99e23d2642e0e2f49342c3a9232b92649d0346cf6cf7ea9c7fa1642de642c8ca3cf31499790b8fbf5261d4f323d86b317a2f64641cfd8589691da4a94bd79b5c438949028f1fa6f21e460c7197f91d798f31e68f21ca758831c9cfd25e9b5e92315423e5e8fa6c31c644fe3efd4987d98c93252af9fe97c644b9f643c756ecb)
(k 7 12 0x2cc27d9618d0a7aac4799fa658fd32cc35384b50b79b5d621e70b1ea4bcff49987195982372918d0a7a95f2bf072a72f11b4e6be57e0eff96acc3ce0e41d2f8cb2d6e9716e1e64999490a1449c8ca7d9679b5d6210b83b0ccf5382166313f3fe42f358a14798ff20e859fe515ba547f8ff79879c2c94c1cdea559bc42ccbd8d8a0b3dfa06f52ac45891952bfd9657cff11d4e91b7fb2d6efb)))
(br 88
(br 140
(br 101
(k 7 10 0xff2dd4d4893a0f2a6b14315fe97a0d265124e49ea69782449daea0caea42294b28f9198c0ca2ca3c7111ec591838ad48397862a143ed4a717fa1c54e4e49e46123528f3397f9530f34910a4ec865f05)
(k 7 12 0x414499233fd06850ff42d492935342c1c619272473f8287116442cfd5711156fd0c64bd061ec9327eab11b4fe464165e4fd2f3da0e2210aab25e83838484f6319272f0872930588c8d1ed7097c460a15682ce441956829f50a12147cbdeab308fa4dfa0f28fc8d1e24d6e25c8d95d7e9b49684bcbd1fa6c850ac5))
(br 60
(k 7 11 0xab93a17110ff2ace21ccc385c1c55bf4a48ab1570715382957111497a8e23e9113d47ad251ef393a16d70873ce4e5b9237e91f788b74f443995f646c8892b9cc9e0acb055c7e9e7a90525cab83ab247c8fd3d0709379cae7214ecb1e71d47e92c5)
(br 156
(k 7 12 0x8541c888ab839c488a0f0b16afd25a788f15283eade0ab320e8d90541c4195641526f30594790a3e8e32d09727d0647879a5ce31b9392d07d4fc6d0785b5c16e65528657888d88345c9e0a24c489656acb27e8d9051972325e16acb9fc6c9090e3f5571fb0855c7c829e624d571ba7891a1c6596f050b58dbce5642cf354e0ec5)
(k 6 9 0x1ae65994c514a32cca62bec7d8f329c78b2e4e24e78b2d6e4158a35d0732d110f34794e2d5972712e2949d65adc4bb14b349))))
(br 72
(br 140
(k 7 12 0x9329cb32527f9ea42e3eab24648d3e679868f216a99664f8b36192910b42c7d57070b54f95611eb5136ab6b8ab30c2375309f2c92b3f55a1420a529649561a3d4e25e9323ec308da14958f8852567eab59c449b8a510a7a9269b628ff4bd1b2547f90b4467eab59adc538ff598ff5a89fc8cff1537f9534b9b47f92f215293e4fc41c5a92f27af9ff5d09797c856ecb)
(br 148
(k 6 10 0x29ca508559aac41d113d91e5399727083895889eab54f99e33d1f2a63dc44216a70755a6c559213c4b5658ff41c82c6c7fa0eab59adc2bacb5a8b567883bc44799697528b5107968638da5d6ec5)
(br 156
(k 7 13 0x17ab5153838674863eab12e3cc8f5284da7c3889f4daf56a1f4908394ac2c1eb277985ed4e0e25622712229093e9b55b5c558ab415860ab85cfc2ae166710649c6d0a33c1949534b0d1ea7085bcd263cc8f6189fc2d1b41c41e7f1110b83c7d5612b111271b1119faad6eb313e3ed4a5e8bd5a91b41c8dad4f13ed6ecb097598815a8b56789347c919f6cb5292d067a5e375d4856ec5)
(k 6 9 0x65c7465c845998a889962cd6efb223051e65b9962ea9a18a65a0455a564a29c9b2dca50b565a043f8ab4d96e95889034445bb2c1c54e65925629b447a0688a56b279))))
(k 7 10 0x14a629967ec847ec7c59883a3f0b5597a1ae65c8c2cc85b15fa65c7d6a2ccc552ce45a8b326c5fa3d4a1fc9b23e59bf52a2d479a0e3daac41cf647a958b291e62170724ccf5391f3cc3d9fe85c1d5641d0b4ccf324c83c0d6e2927125485aa6819870723e2ae0e79b5c8f86b8191f215038391d42de6bf0678f91f40e0e41d0b79895525035bb154a79))))))
(br 129
(br 95
(br 92
(br 91
(k 6 10 0x7523c9291149662252889642ccc4fe445553d454c951e9d0ca2a50b3a85d2f64a891f61e64a3cc9b988770fb88a2eba2228b2c88b1e6aa9cd528d111277252a9254466295)
(k 7 12 0x49c4d89d2a50741bcc89a1e1829b2a498a52fd8f8c15392507547c4488a5291a16fd2be554f5948895eb2c4c4ea94b064e3cc9e9258f94b408bd52e632f83a7c3ccc123efd4f8755482269f7e89f88a3c4fb064e11afd53b3c46840a172751846cdc9dc9c93a051e49e2226294c7c22a17274ddfa07785cdde61429891f5324e94a7c9b88f7aa360eab))
(br 84
(br 91
(k 6 9 0x1412ac59cdc54e6687899a828f93890a2c7342e6e3f14123b554e91d5049d8c64754167a2c9b889d55379999e734795443c46916b3398b307fa2bed4123a1a64a1c52593d553ac3)
(br 96
(k 5 7 0x20c93a3c871534788d0d755286529f11a5298a10f572ab2747b3c8388d9387923472ab)
(k 7 12 0xcf116c32ac9788726e8b61957071564392516b11839414866e2ac4ae5e4a41573fb6d063e870ab92855c9529aac1c5597a94cdcbaf308923446ca4ab16a50a04559f92541c83aad16a30814ec4dd2721c8d0e4dde64bc91a3e87123438fd94c9c8e8939ae5287c1d3e22c62a0556087889454a63f5724a8886b7ec9d9e8f)))
(br 68
(br 91
(k 7 10 0x2963a90a3c97a6249d2f8e834cf5314a92f90bc4458f342d36242a52556737060c7521479254754143d3a42d31495219bd641d4cf9793b4be1e90852a3c97a4e9d8ed2483a5e1163f2c90743c2496586574c34851e05ea74c1aac1d379893b4fd331873743caa89561cbd6729)
(br 126
(k 6 8 0x12342c3c5374384a692f13bbcc97a1679833a1d2f94af43c92741ca2c7cca505234790b2932f504839498fca5e29f08f528f15189fa82f11458fca54ecf)
(k 7 11 0x43b2c4fb042d45d3065307060cbd0e30460cbd074f89490f1f4dc94a4a8ec1de69b0856783194ac333c67a8e4a27c5293a5189d524e2c3839232a624285949e210a9298c554ea7c1c487a29e2948a54953ac3659293c49d146cf60c9c274f19798213a5063e8714a5ecdde70b)))
(br 60
(br 96
(k 6 9 0x294ab14229b3155a2c2172550a7c26d6e2b298a15563d4a98ab3c6b2854f8ab529644f956316526d14e55855c9cb74f894a7c8523ac55082ca1c94a7d4b49)
(k 7 12 0x8549427dfa42c94a931f315e627d6ea519e3f4f341d563ccac8ce47bf53e26caca53315ba54859e64388f3cd9e32c23e2221d27659538390779a6d0b129538d6fd4f91d27c8112747c4447bf40812ec2e6ef30a78e8fd4fc1d5608738c1ccb42c23e0e08183a6e8f79b1445929478b543bf586a1))
(br 96
(k 7 11 0x13a5913e6b2228ed744e8b79bc8429d6e3c53e3c55627c62aad4227c476aab74e88eaac15c5ba4e6547d4c97cdd4a1e25553a7ea7c27c93b3d1ea507322c874e92d3c50ab734d245556e4954220e8fa6e4dcda654951a26c55c9cb74288f2847e8da1a53e6b528a111ea5107558ab9b841ce636aad6690a358b29)
(br 80
(br 148
(k 7 11 0x10b0711f4f8cb292a0bcd2f43a6e23eab83a6c1fc43974558634fa160e30d9651623271566199e146c39795f11753116c3839370855365b0714d4fe0e47e6e6779b1443859a14734f883a148f28d5617a871665397635a7c2366eab30cce0d69f2ac3164e8fb0d16fd)
(k 6 9 0x871e6cf20e475e6ab0ab3c50a3cd112153623cf17ea7c38a2221d9662878a2dfac313a47847b3d0b10ef33586710e9d24e8598a8b618cf09f318cb4399f2713e22d86fd3169269))
(k 4 6 0x14a62cbcf3085839964d833bcd8b29)))))))
(br 103
(br 92
(k 7 11 0x20cfb0f10eeab33bf402dbc4ce9f8fbcc4995220c77558a3a4e6b20c78a1e773d53ec1156246a0c7eae1e2919eaa1222b523e7aaae4e8f03ed1ea988836b14a960892becf10d24f91b237ea9c11aa7878a97d8fb12a3bc4d56b7)
(k 7 12 0x23cf330411ea98888d156549dd82fb0f33048f5282566d60ca5463f4418f59391d1e5293bb055611e559dd523c451d56fb5bb143c64e5e929629521572714223d6aa988847bec47e52b523e94aac3c88b44bc5fa15343282a3a5313444ab3ec4a5121cd530f03c9131d43e86f15b82a67efb0b72a4c587ca45b98a165591fa88d24f231652ab1499184fc7e52286850da898ebc582a7))
(br 91
(br 135
(br 92
(k 5 9 0x4bcc108d2acb25e855d852b2d0c52e983292ba968592a465a2c445492a26cf25e95725)
(k 7 14 0x2242158223490a4af134825692d64b24ec96d1e9277186559e2953c88592a8725a9092b3b13abd448950b230d2a9116327479aa8c392a244fb065223c9d2aa25461964f25aca552a714e4d9564aa9214daea44c109b30d229594b142253a2244793aa924a4895260ca51a5352524a6086191b07495132978846ca4a3aa556b3))
(br 125
(k 6 9 0x2267662972659fc9d844ceccb8ea3c2756213ab332cd232c9b254f2274b34489d548752f43c8ca4dc45732f)
(k 7 10 0x224a90afa2596287074fd4e62ca483a5e2272725f0737859254a9afa3c11e3165f2989cdc5c91e3042cae54e4d8afca43c9722cd532516618b29608c53c87b07f2ca35732d83aac26d8a0959497a4f49b16557435384f88faf96d9612a5ec4c1294ac4d214db14898b127692226425eb2e5e1312c98a57d725ecbc4a8b344842a54f231583291292c93b2ab294ac960ef1)))
(br 83
(k 7 11 0x18ac13f42d4ab3c5fa112f160c2c275461e5fa4dd29152fb11eab60b0c17afd7889d3c44f97b2991844bed2961b2c91a1612a5e952a361893a8493a1669156619e5292e4a98890b2acbd13685a7c588aba392d49616b31e294a22928792261654b0d830f12d4a5278784c5297ebc494d4d3e26287cec628e34755862ca462a4eab0a147cdcf10792267630652183295492962c3d8707)
(k 7 14 0x93ae49491e1730b51897a8e8d42d82b302aad53b1e2f3598304792be8194b14948b19d888a5a94a06beb92765893b18329b68b147522b35582251ab3040ab2ab3c8a1122408f2b594b15862e4598c30c3938bd2ccbb30ebf29508812f5475c92903fa4652b328eb955cb45c84b68e9b17294a35670f13107f2eebf2f1fa2e65f1f17b291732565846d1c4fdfb2959bc53f07)))))
(br 94
(br 92
(br 159
(br 91
(k 6 10 0x4b5310f61ed3a4f9470729c44acc113aa9953a44cb34abc43e82fc1cd70eab348889a1e571ae899ec2f8ef0b4aaac25b554953129a88a4a8b4e889a2c43d0baaa8d2a4dc82a4a9d42d12bf)
(k 7 11 0x41506a33f4339470720e78b2ca707d9eca154879a84834f8fd53b3c29d0f4150627c839967f2a49bbf5420813287b4abf556d714248d2a2a688c9c5088b88c2c4949550bf482942a93d8952849d0f6a97987b274938834ea7d9610745aa44bd424451f41d2afd12f27dea1069f4ec9c8f9421fc834e9053d5022ab394c42ba0f2d4ac2d46bf))
(br 149
(k 7 9 0x27cf33f4939e241d42136f31fa9f4bb2c4b8fe226974d952106971054baa41ed2e9b79b3c898a8bcca89ed3613aa32231393882a8c829ed5213e3c4a13da55fabf13a43d464944dc3c4d9073184d98d134acb41ed222cd314493927259282f33ec152e24a9d1f6892627d91396a557eb7)
(br 91
(k 7 10 0x42c7facc53e3685a6c26cb3af9114ac4c4d889255670f24e9b826e9f27969290fb252ab1b12b2d87aac8da221ff3325f13075bac3c5d69f11968195ff1b43e4afb019667251ea929fd3a4c5252626b9f66522687d540ff132ba672d4a825f5f96c4d2544afc8790f44d1b3a93112f89cb4878b38dce52af1)
(k 7 12 0xd733cbf13e7f89f20a970ceab6b8972369b679134957ef322624afb7e883a5c4b956630ab20e974fa1f0b1fc55bf5ae093c1d170b20e7f12d546229b116a924a222671fc8b4abf57e7b13e789fe27d0b878fd42d2713b0709d939ac3688b83a857ea307b4d8fe49d3e13993a7de2143277f87e90748cfea11273f9fa976b84c60e9b3f44f8634ec9d7ecb))))
(br 84
(br 107
(k 6 9 0x16950c94b515654e4a2942fea725a0855afd071564522290bd54209b22d57492362c557395a9c424a8b5f894a36f5495a61f5562528da256ab7)
(br 95
(k 7 11 0x13d4449086d2043fd53829c64a16e79a742dcf382bfece6b08b4fd4624af3a087fce5295ac7c20a71889fa156a9d050592bec89a3e4fc8b558f31e62eb535bc953a116a322634e1eb794d54839e622c9d8889ea04ff20e889fb295a9073cc94c45ea1b425de73313a13eab9fc1e4aa1)
(k 7 11 0x1829f1fe838ff698c167a848f8a0c94f513a8d98355878879ff257d91f3fd0709d87bd54230460bfc9c87b112c194c1e0a146970a37fa841f4a15188928583051fa28c4ad0e459c636b56787d3ec3891b44ad56ea7)))
(br 68
(br 91
(br 141
(k 6 10 0x1672157c5993324ccafb09f0e72f658fb129969fe83a1f5359a5ca08cf4be62092a725ecb35e520ae54ce6a705997b2cd79cad43fd3e27dae2749706fbea7d66d3)
(k 7 12 0x67a9a569b12e9334c97a0e858bf89a2c22cd3306264fc2fcd72ba932d34e1e7310526e93d0482cbe262fd2b92885a5f059092d105a1c84a19f659c961e9d0aa966bf8384159615396cbd669725ab524e908399244f984d725eb396afc5f99e2fcd74fb4e26226a99a6bf16a69b5c4e9a624a9d4ba0ab387ca434d9624292a7483a172d2529290590b4d6622c7310b4e93e6b2168790590acd7eff))
(br 126
(k 6 10 0x1a6d733c44c69a7f1f485ae22691a82a767841cfc3da2cd325e899cd7f370bf9793e83ca45392f27d214a5ae1f65aa9d9f1b)
(br 105
(k 6 8 0x27c4b93ed708dacc9294382bfd3e67b0442c5093a2753f1f5f92347c82c844e53f1b6bbcc13b1f4f92344d1f46c414ca3d5054e831d4e369f6b82cd628703ad56364a53948d2782a7dfecb)
(br 133
(k 5 7 0x3061e25e0e214c17facc5392e4fa0e25d2179b5c9f83196693d4e724dc90a75e6bf)
(br 77
(k 6 9 0x4fc1c252b511b4fc160ecb2a644d0713b272464fc7d9619c90a75e6bf13e8391f13f1b2364ec8d9654c9697e13b2f49e0b2179b5c4584ba16363d44f9295399582cf)
(k 7 10 0x10f21eff5990565a7ccf19612d484fe9d7993ed71fe414c36091f3fc7fc159648cc3236cf25a2d672ff38a9c4151b0829fd82c35390711b4b89d4fbcdae2a64ecbc4ea7c31bfc274e2c35f90525c5a8fea71260ff0546c82a753ed704f98e5206ba9a7c82a4ac34eafc7d891a7c829fd425a853b0c4b53e4953a635fbfd9727))))))
(br 148
(br 80
(k 7 12 0xcb196ff33c19596d713f0706330c92414f520e1fd7e7a9262211167bd4898c3838f588afd4619482c1c4590e3fafd9654ca50ee83c1583270cb33e5e194c14f8d733c54dae1ee5e4fb2cb29b0495f8496b8cf24abf5187fa3e9f6089296ad713eff65b4c6191f46dae18432d3e58e5e61c7d7e12b754de0efd)
(k 7 13 0x1071867fb2c939a626e0e65afc2d5534856e2369f146d31a6ff055a7d3611b4fd3ef17ec1c54e1e21e83c6d2d4b9564844ac3da6b75984296af116a69bfc788595a8592cda6b76590503ea82b75585593efd2dd6a13ecb1664aadda73f1363f52e26cfd0959687d2561eb7558fd1361ed2ab75a8fd13ecb1664aadda7536ba4413ea9c9eaa24e7e9135bbc45564f05348fa08553bc44fb4d9641566c1))
(br 52
(br 164
(k 7 10 0x9708fb4c38c9d46bf1e683acc4f9966b8cb41d4e35ccb9384f9aecb69ac44f83fda678a7d6608b32bec51e3e50d2791bc54ec121e33ca795a0e1e660a943fd967989f83c14fe41cf332c52b064e17e95699faa1)
(br 156
(k 7 11 0x35ca70ff598a527dae10a49e0ab153a0c10520f538dc2cb7598b358a5c27dfe09729bfd6627cb16bb4cbf0ff518239a67d4f834e3ea35f8cb2144f465428fac15388dbfd071470f0fa27f0b9ea14a510f3fd072fe165ba5566f1)
(k 7 12 0x19e6bc6c5b982939271e2b78dcf4598fb538cb1a6b348831c9c32e0e7f0971de36d3508b320ac11fe27cff33e36a195c94418659ae4d255f66997e29cb132832a9c6ba460a1665f93465255e21e2cf19679982929fc6598217eff92c9c46dea13e67c6cff92b4d4321)))
(br 156
(br 44
(k 7 14 0x17eb319630d0b59a5c59a6c5b82ac47cce8dbc53f071e642e0e69bfc699e25591b2acd32badd662dc4fbfd962ccd3166b527c918d32b93eab082c6d2e27da621f1b5a91b20e4dc9c4a9370f16ebb55d4dae910f134d3e21e9fadc41d563c50a9f59855a44852dccf4d89fbc442e7eab13f54d56a553b0425e0e27d9625c9f21e91843cceab34c4bc6ea69b11b4dad5ae4154eb1)
(k 7 12 0x28d2abf0bf5192e1fe8397f0b4aacc4b96e1fed33c53e16a69a7c41e7e3d5074aaadae35c9f0d796855b5c978d8ff07f55c1e7f0b0f183bf40fb1b4b92120f1b55adc27e1e8f82dc974fe3690cf5fed359a4449871598b51954eb1))
(k 7 11 0x41c26de6bf07ec1d2ecb24e1ec5fcbcc33887f19c4d8953fcb4d379849cd7a99ff2d659fa27424e675d52a82d4e22a10f36b9665389d659e2b113e4b43c50a9f599554b442bc54e14a589949d2aa96aacf14d843a9542c1)))))))
(br 144
(br 84
(br 80
(k 7 10 0x8ec6daeab06ba0636cf09f9989f69afc33cd7458811aeab1a6ff92853b0cc58da8c414d7599371573f274a69ea3fd3792b4d7ef317e30cd72fd2a10255b5d8afd0c57f86917494a7c7fa3e7ea52c3538539b446aad7e07b36b159ec1)
(br 122
(k 6 10 0xc10d31870f8d90560a9c47d274952f5192f23c1d60aab6089b9ecd379afc27cab2c63216255c654679b5c69808e39a72b3afa361e8c90f46c5261eb324e97afe0ab7)
(br 143
(k 6 10 0x6b91e60d9424cff5998655c9447982c525e494d2494c55186960afc8d8fb34dfe23d4e494d31fe67a8cc15fa3423ca317e95a698b19)
(br 73
(k 6 10 0x105254399fefb07d92769cee4a2c60a4aa3c828b78786096f0f1825bbec5bc643b96552513057facc5391e4158225646cc13bc15197f840a93051fb1967b146292531632d7)
(k 7 12 0x3fd663057ea53151912f7f87d4a56e0ab9fbfc9f9a6bf79c146199e3ec8cb4d6e30482a32ff10f468a549632b759892c65ae08b34e7292a8ca6a7292adc46a0ac10954693782bcd7e1830f0d752a4afb0c152a4abf0ab5191e60b1434d6e3fd0f598b73ccc15fa34528fd6286b97ea51ae5fc94d31912528cc13cdfe5b8ff628b7538a32dc2cb04b39677fa6ef35fc14ef3b)))))
(br 89
(br 127
(br 91
(k 7 11 0x2573b32c6914d62ca4628afa54d224c77214699d8c565c641a434a367696a92c10cb2c8a53490531632b10634b8b2a4b535165a1a68589d469dc4e4bf5292a464f1929a48586b18d2e859d842a949534c4a92622d2d2750a97a48fb34d9689)
(k 7 11 0x1e30b3142aca14393b54d4e4ed5318d2f190d329a9dc652214a46cecd3448d323e69a248fc66368f10b23ed3449220ee690ee43a254a4644650e4652f2f1a68c91934d0e34e0b3958a8c50820b2b47d2e5fce44ba251af320a20aaf9a443a251a1130f2fe161129f4dc50a1c5251f4f9dda62358ac11473b8afa34c54644168e58b4d0e1e24edf682a3478b144fd3b23c654ecb))
(br 107
(k 7 11 0xa534c19679a753e21482a74bf12ad35b8858cb214df0516e4093abf2364edfa43d6e5251b47de6f152a24788f34bc971e6f14990f27e87b4d6e25c65a3ed34f88fc2c9f55a444bd0b7e9963c5e61e2f325ecb499564bd1b0f12067e8d93f2ebcc3f4d344a32cb4fa8423616ef378a2519428a116e79bc54a4bc9b216798cb8da2519828f32dc97c65eab1)
(br 135
(br 91
(k 7 11 0x8d2c43e9654aa7a6923212b6109d23d2e8544cb44793a55a4c9c8b0965626091b11f3944bd42731b46839a36522358246562c513a13a699da528292d6084ea5cd341563490d2448b1a485920a5292a5b50a8918a4a844a7a6742a4676f1)
(k 7 11 0x12293122ab1425891229a55c64438ee8d4894a9f1264f88d2c5564648929616a715f1293d49353d4c24c87244b153cee361228725e5e8f12e53846e5eb1438244b17ac6422477a3b4c3c63f0b4fa8c8585f95650a1c4e8773d557474f885a4cc327c94aad4ec1))
(k 7 11 0xfb4648ca4c69a7c7aa32465fa3f542588f560aac4b519479293ed1965982c31a60ef39788f144a330b10b44843c6c23d2258a5e324a497252c1232b126e379455252e898292d2331b2749130425d1e4ea25f6b709caa27ecade6094c156ec10f340a848c9823cd432b979253cc929fa1e2a5275e6891297e92b79a8446897a528d4fb063ebf))))
(br 79
(br 95
(k 7 12 0x10b34c7e85b9fa79cfc9d4290b10ab712f6bbcc47c965a3f494a8c69bce3e25e8fc943f449d3b05b392d8fa95968911a0b732a7482a14b20cb272dc2dd1ea5045d9c93a3d1f32a7465a3e8d3484bd6f2d12782b2c94c7d12c124e8c986466666992323269d3461a668c9a725658d742d514fc3fe4ad37986b83ce7e8578956391a634de2694a5fa34c34cf37fa2434d1e3cdfe692266994a82ca582a1)
(br 107
(k 7 11 0x25a1959624ccb266899e66f44bc434a327aa0a94865bc51b1eb2942cf341512d3089968f30f33286f3cd12b726de2699ea1964dce414241bccb79f8cb69a36898289d46c97bd49fa4e2765e4bd3f8dc1632b1)
(k 7 11 0xc1079a8576122ab224a160b3c82a1eb7044c3d1f6191f2c6367e85894344c1489bc47a9290ee49c151258b4d6e33c32aac224ea4b4f515685a531f32b4c50c24da68f448d3225eb052167e82ebd4a4a526569a8582a71a6619050155e6b1788bb2c422542c182c9c438b182c648f83ec1562d37f86f25cd32326992578a4420a657887d69ac56ecb)))
(br 69
(br 68
(k 7 11 0xd30fd26cd353b3c67b0c20aff53ac47e8f635c97c7d464954211f93a8d86bf25e2149310a49bec5899ed353847abefb25cd312e294a1c15f72f1a6ff6590b4bc4793a33d5f286a2cbccafb0fb428fb4999610aa537bc41a6be9fa16d36b8750d74a9a47f8ff7d87f8e505a4a5e8532d7eb7)
(br 52
(k 6 9 0xcf1a63f432942d367a9c65b0c1a687658ff53ac43fdf633cb1698fb788d31fefb162f1658d31653292af16badc194a71ea9d60892b2cfd24a60b3d42bf)
(k 7 10 0x53956314cb3d56e9117e33cb762b046b91b678cf6098625f4d3f57ea119e619561ae62cb4f514a62b2d6e10b55b5c51b3c55afc494fd5fb0d42196ff196b758c647e88c99ec3528c111b50982cf5391b3cc53885ce57ec1558ab082cad1965bfd621a6a718a94cb462bd425ec5789a67db2c14afb2ad8a292ab34d4e29c89aac9d5fb047a8f11f72f20a7d9a6ff65ac56e59)))
(br 91
(k 7 11 0x1f6510eef109762c647d832b4cf16b9a42ecab42862c6c539f6ff2ac7223cfb35cd212ec594cb446529559a6f50a193651926f10ee49b4c30dfefb538854c44e8519dc857fbed7e274650ca4eafc4eb4c28cd249bc5ae89)
(k 7 12 0x126cf08cc6d9ea11fa5187e9dd1950aac5183cd1eff24a4b9e651b3d420d2a32328f23e9489734d9e8911e57d37465298d9faa153b0c3f5ae0fd55a9ccf156d748867b5c7f99f2512655bf4f350aec518d37988fa946b8cef30ff8f8fd6b87eb5c7ea4a46aca97c7d9e04d318ef1f61a8d124a478a52cf26630e332511e3d98623f2955bf44fdfa25ccf69bcd42bf))))))
(br 149
(br 84
(br 91
(br 95
(k 6 8 0x11d0b30f14a92c6449e3a3ecb312a5ad848296482bce92770a5164954e84a8e36120a593cd1e1e7673ed7311)
(k 7 11 0x44cc324d0f0b10b6ff49bec888f5588c32ca341ac593ecee7a8448b13ca3cfb49ad49fabe4e9534ed1e15c49a3d9e1a488964b187b4c23d2687888a721ac7723de7050b30f4685f1ea6b1ea8f4b89321f117dae41a434a549ca1ef58c9113ccb1828ff1fefb1264e5ea2725988c1413a6b588f5444b30f469412c4afa35a6b3))
(br 103
(br 96
(k 6 8 0x25262a9c1dd4225292a854e3cc53a8d7eff1f611b252957e48cbf23a34b4d8a4a5394460a8f0938797e43c62c14ee0f6414c5499e449a854eb9)
(br 71
(k 7 12 0x4440f6a12ae8fa4e3616c2e92a9388a9c9393982a460afbcd1a5aa4c92a866e24a937d88fc8c88c4c9ba0af34bae4938a334e4a34c9bcfde60d343cfd2788afc0d33991821a864a2469ba4ea108ecfe6eb52a29fafde6126b528416d273723e978d91d1e66911f79a04506368e8bba3f1b24ef334a4da6c5)
(k 6 9 0xa11134a54eb52fc25cda2bae428449b4cee4e4a134d361365705b829dc544d64d93714288c14f6975c9514fc44502d35fbcc0d2d394821cbaa15a849ad4d30a77fa858a23e2d5428123e50bfd7ea3)))
(br 95
(k 7 11 0x1112228f89d9d91f91a3c91b0460a760d6219828f889ec8391f5188760bfc8291d414ee8f90788bcc294b54151e2e41654a5aa0a79a3e2248c46b04a6a8ca084450e4d5abce3e18c8cccd2334c83bcc479297992960c142052923e227e88779ad5429f082c4443902a183843cf2a8a8450bf5113d850c751f445e61428fbfc69ca546c3)
(k 7 12 0xfb43c43e77070c187a4c2228f82bcc4151947c8d2d54623287cec7dc7d1e47d6241453a3f1b30423d6a82bcd26ff04a63e47d821119dc7d1e935388f3042850560a9d3ed30a34b90f27e0e11f8d9dc79acc23f073cd2ea17f91f43c9d182ff1050f70f83849bfd82790a17fa1e47d0f21ed351905285832908cc6d298fbf54ec3))))
(br 89
(br 91
(br 92
(k 6 9 0xba3fa442aa24798b27d0698c8449a65a9508cbfeba13f88a73053ecb21ac7fa2c3a9fd2a1826b1cd5d0d63fa72592561e8d)
(k 7 13 0x20aff43c3fd0f62d74878c57f9050af194b4b21ff2d11e2b9ff194aa5c4a5052c92ad309f479494e87325a9f2757e4e52946b0408d62c3e72214d3a493908d7a87362c3c969059cbfe32b10b212aff8c82cbfdf62544e9661e0e64ec3c42bfc51d454e60a9693b4e6325913b490ff9693943cff8ca552e4152954c416933b6995d5249507ea72a52c87ea96927713a13b192c8634aa157e89))
(br 127
(k 7 11 0x87986a71628729282939524b130de2878a4c76a27f2ba8394e4390520496a550629e1e3cd0728296a531b14a2bb2d8284ba06ca3cd2b39af88dce4b9a8a346096210e4bac458b069223e8f214cb1968da44c1948972c572c50c6538934b8a12c50e2761a69b2d0978fc6d1e2c44f8892850e61255460b624485071ae8da8d23a9d9719)
(br 95
(k 6 9 0x14244c1c44cbc4e8613c5514e502f31071194ecbc7ebcd1241cfd1e2f350869a14a1234ac91f94a5e3f6928960a7c465123cc78bf542c3)
(br 131
(k 7 10 0x592249b847d0cc5879e2b120a87cbc78a5a13958c1446962f147bcc3148d87929314fd4b9053c49490244ad45898294912304d28d47b0c4d9112bf294685cd1c5cd7c5091af3969291e6b95a860a842e5429b0afd76523ccc15c8aed7e728d8284a496c16be8d2be9b11ba9bf5e29f)
(k 6 10 0xfb17247a4c9f0fd7d89d46e32c30818d94e2351e444c12372f4388d0698ca5cc161869a049d1194994f1b1198dcbc5a8b58c88146844a9da68f2a6a30a14d8874689491ea769b053f0f)))))
(br 79
(br 92
(br 91
(k 6 8 0xf50cb228cb3d51a16457de68d2dc1496905358593cd96971ea39946255270f0cb11e46bcc8a414b24b52abf)
(br 103
(k 6 9 0x8ca4f1312e83046c8eae2354e131137410c64dd46271193a3c8f8b67a9364e43da97113c420c479549b88c164ef30ee43ca74d85097e4521ef5938338f14150f3b9151ac1)
(k 7 12 0x4d91a8f28c4da4e46b044994660bfc828ff3d8c70724e8c8286a3c953941c9e0a0ea798a6bce4af12720f2469075f296a6a853627298d4e4f0583b2c49d4660a0e1fa8320a63153939ac4d9fa93cc441c8293b27a9a468f3ce222ae4164e8f0ea49e0b3165845a3493a0e9b1767fa4e8398cf350851ad4478fd51a544d8957ebce3ebf)))
(br 95
(br 80
(k 7 12 0x608ff83a4a8891a3c536304cb19e8f23ef369d643fe0e8890720e97d14979e6f14d8cb444f3698f17ed242a6919e75743c87abe8741d3608f6193f79c7ca9c1dfa3f49288799d0ac10cfaba3ccb3cda72911f25ef17e861a94b527f050e63ca545292afd0f24a8db25479053c461bfd9719)
(k 7 11 0x2947e9e69513669a04196799fa795287e9e665a950e28a82adc5664e5bc1ca294a82b2cf34953a8911e4288fca423d3a42a3e692526d14b49328f149cd312d4151eb710547a94a4a74b234c872b2a4a7512c1))
(br 101
(k 6 10 0x1e323182d3142c30c115393906b12528da860a14e50b04bb1273f68a82ac5e30712350879c9de22b29cc9e0a142a72ec519064e60ab18cbfc44a3225c8d9feb182879a444eac5a6b7)
(k 7 13 0xc187a0ebb1292c56ab7111679294658611f0f41d76a107e82ca163616d1ed34891b042b3e367eb4d423f5621fe54d2347a447fa85760d34884a9e467234fd23ed350a3d8633c949fe6798679083938cf4dc1449d8626d9ef10c348dfaa11ea1969a143759492305b47d4e1e46c5090af1116418b68f67b4d822d4524f24482d9ccc32cc14398b123d2661c3c2c82d9660a11e3e87316cb35f87b4d6ea7))))
(br 91
(k 7 12 0x314628f30f0f29cbec43e52d32b243e52b516a69831ad4d38d842b152e1dc3ba9d87192328781271b679feb51870f22687a36d311b67a1e46d397fbed4e465311397fbed7e8902c8cf4dcb52e0f6314cfa98c549a6e1e28c2cb1b49849b3e229b7d89b28d7eb9)
(br 103
(k 7 11 0x146910694787b1a5194a636a1096a36a14784443cc6d428f11223d2950a8d4ec3023e332544542bb2364a5e64662212950a3c3390ef328d8a11a2528ca84f6225271b0f71153ad45191f7989cc7cf34488cc951118a69bcd42bf11949d423ecbf1f6974d86297e6708393a5c9b799111119394d4958a46a851eb9)
(k 7 11 0x23662a9c839077faec3391e3ecf12227ea84f60c63dc1c44a8dfe1366723cc511f78942fd79afc4788fa5d465a8879fe9720e4a4f37fa3d421e4d314625c794788f47da66912951a248788f8c9192885911e910d347a750e46c83c3e52a153893a32a30875660e315113f4f610c546227e964889fb1f479191a67eca54634cfd79a857ec3))))))
(br 89
(br 164
(br 143
(br 85
(k 6 8 0x69a7cb123c30d4235d52fd282589421415fcfd52f30ff2327ea9d42588393fd530713e3a8a92c58ac1)
(k 7 11 0x504205ae5fcbc224815f9e2f30cb7d8f3788c50e251aa57e32d42ff12d6b88941d199d91918a8ca1dfe18af179ac415297464a11fa79bc5ae1128ca3d4e0eec5465fe93142444969e2f3305363c5fa1432912e9d3fe3218329182ff69a7c1ff194b4b5838b52fc62cb5e62247fc65964648947982c3))
(br 135
(k 7 12 0xb1a6a76b72a67f9478395f13e61c1423c9dafaa6a39feb15b8ab11251d0a62bfd832d1a65489f30e0e30d5320aa95b83c56e6930c44a7d832909f2044fa74ff428ff1feb12329f518465064bac4a94793b414829bc97044cb49d4bac4415454eaa56e154c313e55d6e9d1425fbfd832f)
(br 127
(k 7 11 0x1f72f183370f341d5669cfc429622158241c62b04d22dd132d10e34d6e13e6f2ac20a6f2ad0ab11624fa860e2949dac4a1658a528ccb14a4fa1416e31a154a89156b19685b9469520aa90388b2875286590a4782ac67319)
(br 131
(br 140
(k 6 9 0x11250cbc2151e215e2b11624cca19492f4e533a9a7c9da0a2157e4b834afc975490525d62b709f4ecd62733b4dd4e0b54793a4bcbc44942bf99b0c27e42ac4724fc9f2c54eab)
(k 7 11 0x96afc8f3c478a5ab10f19892f9689b94a7c548afca4b17892e2a4448f14b4c194a14949a57eb7182509629689f94aac5a822d3f2765eb116e4793a4fe52a982c445f87ecdd422047ea2455aa56a27cf32acb716e690c22d6865ba265b1d))
(k 7 11 0x3f4f30694287541495548f344adc07740c4de63f48c8a1225fb134f986224a91524cd2d41512971ea4291950505548a29d496ca50544afc4b562415521644b60a894e834c4d1160bed6f2f1021fa519969f1faab15f788a920a94a25a65588b254895fadc0fe899b8a12d4f12ae7e113314a52d5fbcc588fd4f84ec652612941512bf5bcbe26d7)))))
(br 91
(br 84
(k 7 9 0x4151911a5fcbc495a64957e494bf34e32692328788c9c47555a4c3e90720b1923283c3d1a20f0550519559a62351925f05232829c44d2557f1112f3e92f3a93920f29494829af192229ca4b0f4692f4a57e2328291b1b4a5a6f5)
(br 74
(k 5 6 0x4648ca52f510aab07f4689355ae49d8694291a43cff6989d06978a157e89)
(br 44
(k 7 13 0xa5274893c44e922274919690a17307889ea13ab12be9ba46321224e9dc3fc37c1e4a4a58acb215e21727f0d63b8893f9e29d06290c9d3b89de14fe9187a34449624140ef0f53a14f54892920a58c6443ec6894eb4c4e842a743990aa544afc2357211ab9246220ff070ff193050aab)
(k 7 10 0x32c78956851243e8559cd1ab9105429394a51a465624148ca1ec52327ab4c838858caad22119358ee8d5c83aa347a90a3a90fb1b4c4eafd1221e8dce47a98a34c8d58c6410f414ef1b18b1946ae48b5d))))
(br 107
(br 121
(k 6 10 0xab11347de27f11f46c3fa04b19c8f10fe8146c9d4489d13c8b5ca342e5562e4895a88ea245c9131b0ee44c7de25fbf41dd565a89d10e3baad7ea9)
(k 7 10 0x7e997290b183bc41631941a1e69c6c9490f8dcbc2e4a13c5fa65a4c2748cbc60e3c505464416a6d38d83e91f44a34b52fc8da3ed35184ea24b91728311b8ca84afbc40c7538db4d969f0d38d810e459dc6e3244488a7642c6c3ba331f7e82c672549c4244b18ca160eab))
(br 95
(k 7 10 0x11141c4455240cbc78842c1ca340c2c4a54242d122748fa3d52f31a61e269a148d6090710af12054241c4b51f2160f0b3ccabcbd129f079a342ca158220efd465422831f1824ed1f479e67708779a8552ab)
(br 127
(br 140
(k 7 9 0x509623aa1ca70ab3b8ab2250a4993b24e368f05ad5d3e538c5224b12a4a143a8c4191a4a883152589be763b837962715085914e3f942ab11250a7c36ac50b071264f8c51645296a890d6a110a62ac50e0a1378a12348f731421654a46962fb5381651a871bc2150eb127e0ecb)
(br 131
(k 5 8 0x112548a992a52a111a9c8a992c149ca52156c592bc44aa8662a172d)
(k 7 11 0x204959c8d3236528724a8d996a71461625c8b554a4d1e34d0b1a6234d342ca687236a74282c5a71b65cf4468a94993e304a325460a847998285a4c699438eb2d0e4a465c7525126126a97dc6d4e8909315225b434fa8c5593e468d33165a1535b94b061e34ccb55c2ae0a8793969d9caad0c9c88d50552fb0a0a3572505521a69f29e53738d8284cb305a729224304f39baa63a77)))
(br 131
(br 79
(k 7 13 0x25aab0de4a4b955c1494972a13c42e55625ab95a91b4b60a46d2d06f798b955c7de30b09cc7c32ea72978bf482855964c10fa558f179a067232c15cfa0c63fa14cb2ca44c11fa0b285afa865247440cbd1221f534bc0da4592a0ac11e2cb1e282bcd728d07f2c4a1428b92367882c92a9155a161616a559625cc44cb1052ac3f8e6559650aa1a988d2d4a132c554165f19)
(k 7 10 0x6f042bc50537ac47896a588f146bcc25e85c652250912445524dc9dc6c9d9062a48546a3c9ca32f158a1c58885081b29631fb691d2c5111198e962854892916319164b90fe37a844a4609643f8ce1c56319428715945d509154eab))
(k 7 11 0x549f646e329327c388b2304b93ba32ab1ea528f1438853053e498b1304b9465570b1828d94a2c4216370b4391b11b85b048f4984aa5257e331b2328f16285b055634d434bd2913a55c647a8d342cee4490b216872167729e331b02aa372f54e3254c8969a3c5a8894382e616832d4d33ba8ca9a5e4688fa5a89858892a67769b053f0f)))))))
(br 95
(br 80
(k 7 10 0x1ea7308739b045c9027b08924e8390e0a3ccd68f1a634c102b569a3e2218ad32e5821ae815191d2e443ca43dcdde6cf182494fd20a4ac44f620488c151e2172710246b5d461cc10e0a629ee0e47462a0b2920e47cba4148129c95e6ab)
(br 122
(k 6 10 0x15339907073cc418ac9497241502a306b20d72409ec439e640883cce0a54c3cdaf2335a3c829390d347c464e11f059289bc14859ae321ae52b7)
(br 59
(k 7 10 0xfd1faab226b7226cf08f2049d89cbc4e451907259392987869ade173b13334cb234d0f19f134788719e559c5ae0d347b3cab7dc441a6cf2ad8247885a7c85aad471f08f4de26888a287355216469a7370c53cd063ef3)
(k 7 12 0x1565ba2c950aba09a6871022ac58575a0a94e210341102d343a3c10f234790b519e628c439028f67847c750b11f415584a4f2c128c3587940840c8d0e8f4fc7c2746796eb9359f612b2908b5bae5ae19e1616bc8de72519e79a9467a5427ccf20ef31ac151e1e68f08d609e651869c9d1ecf23a92955a3839964f335ade763cc478831ade69f18221de65195724a62d04d347b3e3e69))))
(br 107
(br 91
(k 6 9 0x24c8891b7a89387a3443cee1ac43e5e949cdeab52820eb414981d5228e91b191e74188aac8c88ea53493b8774650f4988f16b1910e389de2208d47c450f0578c96a46c6dead3)
(k 7 12 0x8e91ba0a0eab0b54f91f41c9f23e316827755bcc314b14987ac64469425a89c8a71ce22b57ac8c246f5889e6d34f848d8aa12d59e254cf05d8ca0ec5282699e677079a09a6930715a87158c45568f079a468f6989350869c748f9263e89323e773ad05560752baad7221cf3232f51ea8d18ad3126ab5889f252a0a1c106514e28726c44a128247434e3aa0c7d564f9dc389e64fbd56aa3))
(br 91
(k 7 9 0x223131eb0726e89a0e24e1e79226838f51ea6f8c8f59b8889ea7324e1e8d11e3b91341e22ab2221d52657dea1eaa324c499e61e1dc58a4c8994649a34399466f8291124e1ce3694bd44a61e2271b9ba4d6a113a49dc85a369324e89c441be3692834a3c6b0d66f93bd5a6a7)
(br 103
(br 83
(k 7 12 0xba2a8ea931265087d9e4a1889ec518f224c49a8da646d42c508b1ccd3046d851f2a8ba9328e360d62ea4dfa1b45d1633dae49511e7188ad429e7da4e0a0ee7313d7d92982a4cf218a79127056986d0db050baa7b1542c1)
(k 6 10 0x11124ac123e47c47de660cdd267d860c7c47d27373b847d2655c9c24b4155d2622679d063f3747ae47d80a7418fa6f4f137498875091b8fc651e4751b236fb23b1f2368faaceec5))
(k 6 8 0xfb04dd1f3baad8a8f27c4451f4991b6296223694c7c49ac5460b18d869479298fa4c7a9428fa7d82a7)))))))))))
(br 94
(br 92
(br 130
(br 91
(br 160
(k 7 13 0x44c69a26273294961e2b6a1c3d1396848a735f3c63699c3493a3625f1b2bf0f9493743d2717eaea5b5f21e67b4e272b10a25f1326685885ce62622de73743d1a10ad729c53a6d562748d11433cef1310ab313ad76989d10a9298478a668b29d7e29c86afc9992779cdc9898e4c48a1f65f1325eb337cfc4b61658d438792f4ce2aef)
(br 146
(br 159
(k 7 11 0x49d2b0fe5393651c1c0dea90de9d29854afcfe6b8a7559ec839662cc42a6d5635d7f2f20e5989d2257e9f14e6b84d9ae932566bbcc5f9aed31ee95accae1675d5a66614d694c445bcc4eb4c37ace0e8d)
(k 7 10 0x3f9ec99a7c0f7559b842d54821474f217471e7374ecae53cbf17e7b17e9f99c341a70ba38ff9d86996631d1e0e51d4f28eacddc5fa9f0b2e29f2ab2f99c84a787f4be8e1ec8d0ba328c29f4be524ed471ec9f4bcc72b))
(br 125
(k 5 8 0x77cce5a90a34959de35cbf33cef96943909ec9693326743556432f)
(br 83
(k 6 10 0x19c7f3d9665d4e4de892262fc9f9fcd727eab3d865139aaafc22e9e9faae16850590a28b0b2289fe7222c671fc2cebb3f88891a26599650a8d)
(k 7 12 0x931ec8da7c4b956571564b93e51c1c9493f4b5214293f1639f8f64fcb6220fa6b9ec3288a28a346ba7e72224839f49f87d35eba2465a98c443ea1a989214c6e2558aac865e2adae850f69791342d2fab895a268d4bc86a430b29ce69e8b26227c7b9c90a4fcef13a3f9567b20e9f166486ab2f3788b20e959de5556697166ab12b41d2e37a7cfa4c47d05fc2d2faa93655a14c333)))))
(br 101
(br 79
(k 6 10 0x112106a94ec943f87f3bca9448358494988924e36971de7f19d1a6f0fe50c3f9deb3969272a6367d24e069508fb276383ec460e22327235ae4e448e723ce4b2750dfe8b)
(k 7 11 0x4dcb454a2c88a7425d7e2a49b1de9d639ae35cc707f4bbbcdf231ee2a58e25dae1a6972667ba6d7ef30c71fc18d0a9d272a94584293abf1fd46ff0de43d2f07fa5f2595a667f7b92707d48cff4f3fc50936285532f6392312197a1e22cff2721ed36b896bec9492997ccc4a61e93ac297d0487a463ece5de93))
(br 81
(k 6 10 0xff0fe85a9c3ea7c8594e9786f83bbc3edfe2467d41dded31de4be4e28441da685083939ac6987f85a764a2746b10af104ec950b50c1d1615df60ef34bfc246853dc2d4ebf)
(br 121
(br 146
(k 6 10 0x469a6ff27c8590727e4ea0d52c711a859a62449342c8d4fb5c3d86727495889204859fbdd36276161ae9d25c3de7e9b69afc22d3f418bf5488591ad74f8d326f1b12b42bdc244732e88342cfd36cf)
(k 7 10 0xc72ac19e729f13e888cf19ed71af4f19e6b9ee72256ff35cc710d4db3d0a8b09d42c4b906a9638a926cd309b429857f3308b10a2ea750b0ee41aa58e0a949a232b13e24f1b4bc4c2050a9b6784fe264de36979bd7e4552f46c4b88899c854589f2acb30ef5d37c9daf41))
(br 66
(br 131
(k 6 8 0x45afc6390b69a5c0c6977f8deb312554cc72ce169b106a3837acdfea70d31bc4b9f4fe11a85acd4eab)
(k 7 11 0xf729cd713abf1564e54f4309d638976b86f5f9662fd564e54f2712633cff4b8d755b4c18e7b918c7978a75587b1167dcbd9e9b0cf34c4bccf7db5d2e31cbf4e90f256ff35d6606f58b5cbf55855afc299164bdf6cf4d8cf24c1bdae1bcff2ad7e44d2324d9e8d19e55a6c51c9f98e55c8d7e0e72367c2d4f1b))
(k 6 9 0x15631cd39ca2c4bd8e113312857f33113565479c8baa728ea99535092f639ae2ada7250379167f11aa75f82fe467f1365493b2f6384d9532f12744cde459fd9e1028b24445902489fc8d34daf11))))))
(br 121
(br 146
(br 105
(k 6 9 0x2ba0e46aa6ff13f13a49bfd961dd6983adc2ac938f8ab2de7ed71374b9361dd3f4e885244891419fa74de26c85947a0a0cc2bf0ee5f83b906972fd425048d1ed36cf)
(k 7 10 0xfd35cc70a94991627e5d4db3ca089f8ff9badc9fb5d26ab09720c4ad2e9b67854b2d8e234cb5b89f0654faa455addaf230f74d82de7e7ba6d9e3f49b214418f6a926ea335851adca992f5067e9b4e89fa6c27f373dd366b037a34854d88d41a74a65ad59152205365bcdc9fa67230f6a11124290b26ca941d549f9ee46c22cfd0651e1627f473dd365bd04c2bf))
(br 160
(k 6 8 0x44c2a71b24d548d91baa8cf2fcf189a1423f39aa93f2368fbc414d1f9cd550b0d16e4ad27888ab31ccf2fe268fbd45fa662fcd38f855c9ea62dcd72fe0715)
(br 153
(k 6 9 0x11f10aff1ee4fb2c4f885558ab25da6d714278b1c8d88d9186ba54a991b152a61bdaf556995578adc55846a5f3f20f534d83daa47bbf448add3e2dd3a22495136853d47e8d316e40d4d2ba6c54c2bf)
(k 7 14 0x19e639565b8b7919e235da73d1ae6396e0b795d35a71516e236ff31ccf236b7789a61fe67d964618e67c8cd342923888d71af3f27c34daf1f26e6ba3ecf7e92319ed37a8cf1135baac19d9e638454d68d5bc8c8fa1a41ccf35e2ad319e3f58e11335cf48dcc50d5bbc69e8b))))
(br 136
(br 146
(br 150
(br 159
(k 6 7 0x679ec9f1ae53a345f8bf4e8ab59c9c83a4620e4da45565fadc17e6bd4d0a2ac379fecb2dd1a2dcd733cf6d3)
(k 7 11 0x3d8595ba5427d2f5b9a641e167d2168514f91a8e979fe8d13e13e42b5cc74999e124fe25e7f13a59c9c8690fa9a6c3e93a46b4c469a628d7f0b1bdac6b96e31c639af53978d749cf741c1969d284ca8b0b76ba0e7d4f8a110242a166b06f24a757e25e4fadc4693ecb1a65f95625d66857f89b20d9e63))
(br 160
(k 7 10 0x34c5397e6bc9c3f9530321e81c543e91aa388d208d728d03510bf40d2b9385f9af038a85d13a4125624c7f4b8b728cd6511ae5f99e7ba06a2631565b85f9ae6796e916984fb2c7b2dc36b4d521746d07d9953a27c7b2dd1a410bf4f9461f6c71a6cf35cf62356e510cf35cf65196e7aa06a33f)
(k 7 9 0x2fd0b12621ea5aa2939792324c32a467f22d3ecb03fb5e467d93f878bf35ccf699ec7b87b42d7e207810cb7f94754d6f5d0b3a3a9a54c65bfc838aeb7aecfe1e29cd72fc7b1ae5fb2cb77d83dafc3db5c24daecb13f99ade468d)))
(br 122
(k 6 7 0xbf246cb089c9ea647e7f4125e2ae4e8f8bf19f4317ea11471f91a2c1fcab3283d96e9da08b74683f91a679ed42a7)
(br 138
(k 7 11 0x43c5056eb307d31e4669b2d07142a087ea84999ad16bf11a2dcfe2dd56a729e8794f32dfe32c40adc7b5fbec678c72de462dcfa998fd538cf7dcac679ae5b8b733cd71ae5bafd16246879ecb73f54e43c5bb3df703)
(k 7 11 0xa9a46b70ab2dcd799b4c2fcd389d042dcd7558b34b8d72cc5192e55adc5f966839aed3378b335cab25e85afc9c9aed3458cf2ac2b8cf3d9572715355adc35d2e3fd3f5595359cb3c357f0b5392f0f61eea697adc6bb4df72d1561572d5b92d1ec5f85589d5f9666f96ade661ae33d0b5f9ec1bca9a5ca2b719e267534bca7c2d7f2345825f3314fa9a9a18d13a895d6f2d0b724ccfa6bf5f695))))
(br 127
(br 101
(k 7 10 0x14643d214fd5443c49b4e9b150d39c8aea3e65aa851afc86b4d0a2fd23242d38aa2c31cb79686396f4d8abec126a163863274a913ad311a0d76954a0c69a8d7e2fcd3234215a641d1a9d5b8839fd230a9418df0f146418b791afd3f25)
(br 91
(br 146
(k 7 10 0x16653aac214d6bf0c6fb1072249d3290ad3143859072fd3e978972fea62144b97e6995c6996707b286942c9f15c559a625d6707a6cb42acb0b4d66214897d8770a32b8a799a157f550d634c7daccae29cbf2569b87769accfb9985365ab313f3fb4e0e8d)
(k 7 14 0x22ca73ecbb98e3bc458fe55a9cfb32d548382cd0796d84c7459551a678acc0c329b087d1dcbf156531ac4face9b2d43666535f6951072aa86afcb34590d12e4b50d69acc435663baae661666906534cb41a546bf2464990f59a345987719e7e86aad4e133348f115ecb2d7da142fcab538d30972fc59b4ea74d9982672154e9e5fd35f715))
(k 7 11 0xef33c47cef969f6c711641afc2aa96c94a6bed2eb32ac24dde43cbf10649cb434926f127eab858bf106599a4ab46a9c318a77897e5593f129266634bcb425b6553bc5664b52569c1c254fe2154e26f25508a7879e27d89f0d64953a630a11166592aa453bbc1d485538214c66b92c2d7e3bd0720e8b3ec2ba16a986910a575fc95a6a3)))
(br 133
(br 91
(br 146
(k 6 9 0x9b35c2bc3c868cf43ea643d6683a5c97a1eab0d626c869ae532aaa6a526b9990d1ad4613334a2cbaa667f81afc3590a5984eafc4e9fdae2fc909fe0ed3)
(br 83
(k 7 10 0x45a6c2748b4d877ccd0f2ac449163fafcf132d54938b38d83fa36722fe52f505f99a1e48c818d2a6a826519e8786977a065b7890f558a0cf52d53422e26818f1504a6a0f2d51d948993f1fc359a54681d557e85)
(k 7 9 0xc71a6851a74f15669a821aeab34cae34e0e215394c435aab2110b0d0a6a6cea4e5ea4fcbf42d05e28b28222e5a3f4186c242a532d24696d352a1567725eb30c29b15669b5c4bbbc948651ad2945afeab33)))
(br 81
(k 6 10 0x43e4a9f3bc10a7e8f5a0c8e4ea3a0e204195021a53a35a2c40a46205534368e6192afc214329423bd4728323429ed7ea7)
(k 7 11 0x14f2d27294bd452d535f8bf69c9435c91afd16252f55388da8e91afc5fb4e4afd1560ae9b236ab5f8ab3e8c7156d7136cf11b91902bf45824d6655b5c49b1c40a46cf0a3c34318ae83d4d034d956bf9283d93f41afc838d72fcf641c43d4159c6d5747046b3d169f8ef0c72988b55afc1d48d458e6cf8dc8c45a7e43c77b1cab8da4d4e85)))
(k 7 10 0x1a691a5c930d3928358fb31a5e469b17e1621bc93a08b11a5e2ef1262865345a3646a72c6a9a066985fa7c5891aa71557d878cbc7da4a8d4d865272f113978ac42e3259fa068d53a1646fd0a714e4dc961e494a9a269b0ca4690342a9d7e6988d24a970811d5f69322c3c5262fcf1458851e28b46a9c4890a214f1a088b3ee5e1f75f1eaf146a6e46b7))))))
(br 84
(br 101
(br 127
(br 130
(k 7 10 0xfaf31be7618e8725092a264e4867650c90d3c90c965f512425d511958419f47bb0cfb97d2453e964ae8628e7dae85397511a4ca4419460d3a79f444b0d3e2d43bb0d261a48913e7d194589c51622c459fc44b054f39)
(k 7 10 0x10d1399ea346099421a835f832c753d7da942fd867d94e4e491d34539a67dcf47d87d9098d1b1513b5f93e1ac7d5b89317e46adc4a48ecfd1a50a9e4620ca70774f93f539be1e25e93116bf31c49adc49953468692367ea77dc949fa4a1163ed27251173db885ba2c6396e93ad8a32468b1427da4e5eb5))
(br 130
(br 99
(k 6 8 0xa71fc4bbccb712b49d2377a4c4e888ccc91a8f25418fe544fa9f0719884e9fc4ea0cb213e7f106935089b27cfb2f)
(br 134
(k 6 9 0xd2274febf04dca5273f88114293953959fc49cfe9d5fbdc538a7498935b8a713b254f853cacbf61c3c5b83fa4dee4961e9183ea7c930ee5fb0e4eef)
(br 141
(k 6 8 0x6f09387a9c20c449bd86bf17e07145913493789397adc1f56e29c7d9383e95c9329e1e4840df47aeca499d241bd8234ce60e9f)
(k 7 12 0x79afcef25e8ebdc4ad3ba4a6243d071f6aacbe42a0843e565d65f498892b0b791bbe4a1e661a5c9f0973fbdc0fe5961888ccd2579afc4f9f66189f24e4aefa9a741114eafe4e2fc5f8dec30999bd1617f334e88969adc3e8a1328509958249d3a9f83892a74d314ec187887c9427c939292337b4c4f9071dd86c17786f13a970d650a4ca99dec30ca2c9123eaddef29))))
(br 121
(k 7 11 0x25cd31ea92afc3f93e5b9250776ba7da612b4bb0c9fa3e27ea09aca1b783fc1ea7255fa7425c8fb4dee0b2c95418fb4c4b86f4dad5ae282971364ac29ccd2e4cc32c94fef75fc3453cde2253e4b891cfcf70f5454c333106505122249d32943255f88325c4767e97a4d6ac7)
(br 136
(br 90
(k 6 8 0x10f1261dd86f710f378f549a9c3d8459ad86bf0d34d92ed708b24cca1226f3e837a2ce2b712e20c7b9196e4fd1f1432f3d526c7)
(k 7 11 0x6b9950f10db491f436821ac41a7586bf18e5f8c725cb725e7712ebfa08659ebec918d72fd1f7d85f94ea14e84f89d49a858f1521e1ddf62757e2747da081ee5787ca4698831dd3a59469294345397e9d1264fb1d421073f49c3dd862753f4b17e5b89d6384fb053f6bc8c35d265b93ed323e978939fbec35d69576530f32c94469ae29297c8d315f8c311a61abb1b878d724ab721e236656ba7da6f5))
(k 6 10 0x41c9791f25df6f72467dbbc295250659190224e8352d853a4961a14a9d14aa3bde52204a548c7b9be36bf)))))
(br 95
(br 91
(br 121
(k 6 10 0x912349ba244891246844d5488c14236ab1530ccc298c2266732044e9fcca1fce22043f53f32a34d644c941cc8135912b5)
(br 44
(k 6 8 0x5543b91a888c3050a34688d07b32c2eaa1fc7328e0aa70fd8ea2246c97c460afb06b1ee167fa0a2263a0f6890f635a3652b5)
(br 55
(k 7 13 0x329a48d1af41116868fb0ca69116d78dc741ae895a88d24a8b32ca4505022347aa2c9d43445b5cfb328b5116d713392bece31120e2265e224718d82ea2422cef1793e651567198844822c5e4fccd2332ca491cdd1b358ab29297c6df62261b05)
(k 7 12 0x112b529c34cee224f6fb0611a46b26888a2c25a34ca4e4ff44882a2c415167daace24a41951a4493a7f9ac4e956d710e489130d2464964e4466697beeee430a78e903948b55052303d5169d19617553586511232a2c44a9c44ad61a555150e669c9439ad48e8f527a4cca6658587188a2dae46d232372f27a92a5e4f52f4ce3aff102204ca2d429c6b5ac7495a67152672538c45f761))))
(br 81
(br 83
(k 6 9 0x11111a6f23632840e22832228d2bc2c8d837c6d1ac30194df1b46881a226545b3c2531b4688d1a516ff)
(br 69
(k 6 11 0x48d11328c342d025582d692811fa889959e0e31d238cf1adff270756195626e757f9dc2ac8185a221ae0a26e829adff07)
(br 105
(k 6 10 0x6f16b0b0de41d375abcc4a502c308d6188d92bfc86883a6ef33fd0d5a838a4432a5d867d9d4468c32d50230d2ecf)
(k 7 12 0x1371419cc342d4c34bbfc4e51186867cbc6196af39b883235fe3fc245fe3fcaf47083235fe55c9c87511274de3a4de1a4bd278286f0d630c449b8c2f324e2bb3e4a217294348d2056a7dcfc868556169b95c7721a15e3e0970b2ca5d6a25c47e82aa9dd8625df649d371e67f8a63fcdf251e625c9b95e16b53ecd60c34891a570a16187b5aa5d9f1b))))
(br 61
(br 136
(k 6 12 0x309867dc1429cfb8d9568d0c72ad2245826d6b1b2acc79884f49b5aa0a97c6cc70eaab7d9c47d88b55886bdc86a2cfe6513b4cd537ba0e0e221cc31b206e244e5e14f7a8f792ca50d3f8459fd56a1)
(br 121
(k 6 9 0x31d12a511d5a844a95860c744d54a192dc443586194a1929a42ab1b25f15494194fe55c368e4dc44b1c4deaa2ad3750bde474127e24a5acfcd624a658685acfd4281)
(k 7 11 0x55d54812aaa525231a26698b54094b0b1a6998a99a69b92831d4f5513f54e533113663c96d61a434cba55672284419a74792ca4de5249288961d554a28503050a78d9334a5ee4a59e294f529c8698eb50b52e94a25ca731e471b0ca86a2e16fd)))
(br 121
(k 7 9 0x12e6b035d066e730ee24ac34b830c95368112e505364e9fc0df7192882a6c35c9d4dd366fa09410c69761a24504c33f87b9fd2215c6f0b56ba2437895d05ee7f07ab5ea641682282d792a05360616ba6c505ae89105929251be8261a750671)
(k 7 9 0x46c4595626c91a2c3dd27a0b0e371d1562ad168dc2c43906559ee4584590e61d24418c71cd0e45d063711102294459865aa061654c529030b2664587f22ea6ab0de52b0e0a42c274f792916ab08b20d3ac3888872725aa0c5096a82a2dff07)))))
(br 107
(br 91
(k 6 11 0x13322a7a9e67d29d0f0389951619622fb14e2469ba1f1b44853d846f103b08de4bdf69bb3c678cf9b86f23b3744bcd16b51e6ab11a4fa1621a8b27de622a9f504329ea5ac2d12d3)
(br 96
(k 6 9 0xf333c92a4c27c8da9dea24c4fa6e4a27d1b23088a17254d850a4d4f0f1260ca9b24d9efb0476aa6f798f51e68b06588c953ed3)
(k 7 11 0x49994b515619f415aa0f0b0fb538d31f71b4353648cfb6389b25efb1534fda70755c4411d9b9bd36125a0b1d2610d46e829b5a8a0aa66f6989f88ba09dc446a624c8b8e85ad76826f55831a6c8a93792a843b8fa4586f13f2392822e9e7d13e9fa6c8a8ea77a0aac595418f8a0c352e54c26e1b41379414543ec953ed313e4b8cf4588dd048dc55254dad4baf3)))
(br 83
(br 91
(k 7 10 0x3f8e68907fa2c81a4ccafb133948658d93a0593fc95fe146929661e444ff7d891a664328c519bd3913a8d9ff1182a341c482a16898688d1cc44a4cb0a2f0e14649cfc8b1262345751c6c85a3677a1e73116ffb884988724d4639cfc67a2e06b5)
(br 103
(k 7 10 0x89c150f14222d6b030657d97140c20673459c56afd2527f8659183be471b4b891c6cff0a72508b92995422372b07d4ba6c459960a50487c4446dde234939f832cdd17871fe4f43894d2b8ddc445c0d6aa31113287f8cb2550839a2422dfea10e61ce52459960ac1)
(k 7 11 0xff24c2d62207191c460a7b1ee4a61e43c928ba8889d38c160e18f231f71b7e8ff21f29097869de7fd443ee3e42e1e7fc6d464a5110cafb10b48d11126ff929eaa12ae9c8ffa890f3fc86a623fc6f92bbed646c20e9e44c3437a743788391996aa0de610d244a841bd123bd066594c1582c3)))
(k 7 11 0x3dc7bc44f3044c15829f09f60bbc2d616828ab22277c1488ad4fb3db1ca0a4a3060a48cc17d822a6fa0c6c3dc9448e0ac169b3c3fd0e1f6ff3cd2e3ccc14f87ebec88c1c43c7da8d263cd3a9727c7e869a4c2a9a6875184a5129f10d2752982a1d82ef6187ab0d0b15707126f363869c9440ad482a4a9b24e4b99427ca326e4ac103bc165e86824e0a7760bed9ea1)))))
(br 68
(br 121
(br 95
(br 90
(k 6 9 0x10b52a0c12c81858f726e4dc96677e87318d6e9723e6986badc6f1ecca1bcb72b85bcac6b96e1bc7b338af3f0ae15daf538d9232941bcae8599c339ee48dae7b0ae85ade1a9b)
(k 7 10 0x414ba7fa7c3dcd74da941ac6b9cd36b714240a46529fe1ad075b8839ee9b3f44fb4cb7acc94414a527536244852753e08ecdce64ea6d6e26c9f13741d366996c31e3a86bde4a1ee9b96e59a6c59a7c4d9a621505454f75ba76826f1373dd4a2cc92a751a1fc971424e93e4dd4a678587318c7fa7da6c3))
(br 107
(k 7 11 0x14a7a83f9fac78aa845b93ed316e27da626c9f9c85b93f1b45c142469f4b9234dd422144fc545891b4fd65a733049c4d234b93918f15246f55084363e37a5c9b2dc868f54553a9f699374344b93e5bc6c24d3e5ba2c44ea6869be0b410de2a68da1a6f599375b8634fca52dc15c59924a0a5a9cd4e3654c8fd051d869bd3618c73204378cf8d8fd40d4c859417ec3437b1d2eb5)
(k 7 12 0x25c819bb3c1bc9cc2c9c913a0bf66ec708dc148dad56e11622cd392cdd9e9b05aa5dee34d6e1869734cf707f27da6b74e8494c346893b0c93c960a24b0569a7c27da6b77f89d4b427315123318de4fc94fe7ea8423b3f7e96eb563b2c434ff9291b3fd3e1ff2d12f2caff96c948aa4a428f75bd052e2749f13e434fef712e37adc4f95551d53545434b96e1fc3fa5d86ff82849c6c8f95c813fd6ab3)))
(br 127
(br 101
(br 146
(k 7 13 0x419427f10e2ccc34e8c34f8919fd4e8d2dc2dc87919f6ef34c27d062fcd3839438293f8e88797eb73bc4fd3ed39490f2fcd317e1668d18cd33bd0e3bc7f63a841fd1aa714382a4650e1e28e5b69a7eb26117e31d422fd3e08382a7c4f92332a84fe0fe2cc656092133a7c598532d976338b330cfea746849b1c870677da949192d19cc182a7dde43cfb2fd6e0852da7da765)
(br 130
(k 7 10 0x12f1f6958c34ae871d123a78b395863296872d069a2ca7a385096f4f29c29ec2fb9dc8452d479085bc869e28eb3aeca427cc329cfe043cbdf661cb5de1f6bf5b89f69d2427d162575b2572f5a8c105b1bd66919fd4e14e8d13f273bc93865539fd8739)
(k 7 12 0x1f669c6d0f27294c8434c53c3e72751a6595f68521e7da9434e3643e5eb513e538a74284fa2c46a9cc3948a730c29d827514e85b2877becc30ef618ef2ddf72f52877cbd6b2d0c329e460e6a7127aa94ac35f8a70c1539d418cb74e94e850b73bd0a38a95f616e4fdde8525e539c56b1d1a64b5f614eb51de8d8a7a1bece22fcd314afb25e77ad6c210f48cfea71deb512d77b0e7315)))
(br 91
(k 7 10 0xfb0d62d4e612f1746942a744955535a7d16bf0b5266bf4587d84299e4a19e72b54989ba871d2730b0d2bf39a9c20b3325a8292b50def254b955455252c21450a8b5f84aa0a5862b33267256984e9dc8b34c8d06942a5df6b3)
(br 96
(k 7 9 0x27c4159e24aef5d882a7d86a124a10f3743d427d827d2b2d0de4393f2569837943619fc8720e0b74361a7e0ab30c3778c3a19433bd6625a1be4aef7d859a1648cfb77c941a459598b3272c377c1542a7)
(k 7 10 0x7d89cad6163eddea7106858833edde69afc7d9a63ec4fafc778c6970ee4bb4e5a4e56a49cd382acc5a8835393359497c944be4e495df052d56614a94a0c4598c8586f2d5deb35f84cd254bacda614abf16a6988b29445a557eb30bf8f90559a9ce307))))
(br 130
(br 91
(br 148
(k 7 13 0x97a7eb527f252461848d99bbc4855ba78974849d8793e1a69f3f89d778b543c5d8e64594a44d334f9bc3bce649a5e5ecb0f6399364e93e3089d27c98cbd164356abf1de44cd34f89f3e8732bf132fc44d0b4fb4d1616348d373f5ab5c4b82eafd160fe7786797a5cfa13f97d053305d25e49a08ef4be675f37acc1ce8686830ad4399bca60b2bf0a639984fe19461175396b8b313e59ccd82a7)
(br 134
(k 6 10 0x4cccf3ec1cc338e63894d6a2267b1ccf737a9c879de99a4a7d89f698a09f75f37acc4747ba483dccd5992a723fafc4dd3b8da72d7)
(br 141
(k 6 9 0xb34ac59cfc1bd6653b04d712b4d9662cca760899afccb25699ace5e6bce4599f629cb3a08599bcbf33e3a0dea714ebf3d8cb0b2bf3ec7dace5e26c45afcd30cf4d94e4f9bdaf49)
(k 7 13 0x12f5990b4bd276ba2c8994991a9c5f9de4b52197bec17f3f919a67d92b59c9420ea73ecaacce424cd5f55d072432f989338ea8229cbf3dc97cae4a4ad3327e95a670725725ac92114e7dcad331f72fa4dbc2269d4589d398526268b1f645a75ae3043ec91b3e928b0bf35ebf3f246998fa6b9f6ef0c17dcad364ac8b24c5264689a749f939a4a5673538aaa26972fc121a4a736baf9bd6737))))
(br 101
(br 148
(k 7 12 0x48cf71ae41c8da47534ae72608f7a1a345084868e9f29e1e266a9a7e0e4bdee22c9f23691d4dae9b097978c33f84bb5d3e18cc35f8539869d14e61b06432724635d2643c46e82a7b5d3ed30de3e94734c4f966c12ba29a7449bde4a142c127586ef)
(k 7 12 0x49d4252936bf24e97b5c19e4a25e46ef0e2f714e29cbf1f72f24a7dbbd0e35c839ae8b29d3e2870f41cf70631fc4f97e3f92eb227e462fd4b272d627c8791833a7d4aef61a7424cc37b9ae52437b5e5e24cc387897a1cc35f8ac8de49a345550a609236ba6c1de1e6bb4d3f1b))
(br 96
(br 83
(k 7 12 0x4fdae8799e7792c30eb28d9575ad398684fcefb5a9f0b33e525d24c3993aa11234f844e8f0b2269f0ef3d93f236b94348c8dd6441ca59e4acb5a52ef6199459a7e1673b54d2330cfe27c9fb3d364950d28699a465986d13a6561ca5de6f)
(k 6 10 0x3bd3ed31f6cf06f77831906ef22cfb67892a72065439be52ef61a844ce0e59c54cdf07618c37b8c304fc345664e9d13b29619bddeb316644c94c1d1b0de49d3d3e1233799e9b24df6d7))
(k 7 10 0x26d0b0de4bd3eb31a642c7da6e5ebf13634cde26d9e2961642c9b0ded34fb5c5f966136d71069987b5aafcb3978b309b4596ad714a458815aafc4e8835f966a785857516d717e59a145f9ae59a7453daf1b4f8ef2fc4ea9c539c58707))))
(br 133
(br 148
(k 7 11 0x4b8cf5aa9c4b9a65aacc6394e918c752afc7aa4a4b53f5f9a62d4d32fd022d4486aabf52c1c19e8d538c735c52a9d421428b206a71161ed4f232957e10745afc45b5da623ea714ec721aa98f6d733c2a66752afd6afd24a35d1a48d4269b0499a1e0a6ef21eb34b84d8d72509d4da9c3aa2d7e22c4593ed724ab369867a1ea721a97a06bf08b4db5d6ab7)
(br 156
(k 7 11 0x10724a5aadc5f8c1538b75a8bf9286096ea79f85bad5de61cdc5f8b32fcef9284b97e8517eb7142c15387799e5f9ae8527e1cddeb75a9871b0935396e508a75f8fd41cb75ab1c539665f96b48ca56b886a9c86afcd71425a97ec77e86ba6c4fd373746c6b8ef4b9a65fc345ab1d6f41)
(k 7 11 0x2fcd351c5f9a62ea745fb1c5a8bf92a0427ec75a85fa1a63a9c2fea68691d48c9363ad4ce35c4756ac71418698ebf45925505a6fd13a468a724c33cc324e6ef55084fb5da6c11374d94e4953a3052587843e4aef21eb34b867a9c97b5c1ac6791a5aef5a90f13a4fb5da6206599a73706b92a7492c357eb7)))
(br 103
(br 148
(k 7 10 0x2fcef34c5048d5388b2949193f81a9d7e2368fa7da62948fa3691a06a70c6a98f6d75abf46b891a6f25508a153b0422dae2957e1ea731ea970619286348d16bf4d840d1639afc499162375f39ad54eb7)
(br 142
(k 7 13 0x29c77936fb0a54d9debf1deb51ee2d45399516149538a39cc8b25daeb50e691afc4b93648d4e26ea74987324ca514a49ad692fb8d81edf6246671ed6aa763bf41faa77db049294e4b82ba1a6389722cca9b1260ae27cdd16a77d846d36fb0c68b0654590339a9d7e2fcd726e24c738da9d6ab7)
(k 7 10 0x69afc13653d0692ef0e6d713e5048dbed363ec7da1b4127c4bad57e4e463867869258dd6414c6786d054efd13e046e6f25ac994f55088d95932beca153b045389b25c45afc5f9aeb59791a294f509b29cd78d98f7518e868bf29cd78dd2682b7)))
(k 6 9 0xef1debf14e274a72957e710fe949278392f1fdee0e3512528d915494a54ec9d7e29452a752977b2c5093e2854ec1))))))
(br 148
(br 96
(br 52
(br 80
(k 7 10 0x33c47c42cef67a0d4e22c3bd9e8361a9433e467e861cdccf778ff1af2341e1630c9f33c67d2da72511641d8635ccf1ee6b8ff538a7839fe8629c8b14e619dc53d3c618b330cdf07938d741e1629e2ce0e6f2668390e15506a725621e0e3bb0ddf05)
(k 6 10 0x9f061bbd4620c654fb2c999862364a1869182acc559e216e3fcb785aac3fccf596868f8cfaabc46ba0e21a30e866b9fe4e33cd7858619ae9d77c14caa7))
(br 36
(br 74
(k 6 10 0x30cd72cc1ad1f1fe5b53bc427c41e4a8759885acc9f6b9256786541c7724c67a168719e7b53895a0e8712b41d0e3bcf6a71de9b9dd86a1067926438ef4f9864a0ee9f28d86d3)
(k 7 12 0x46a7c9d086bbe0a0871bcca9d19e6ba364a9b122b31554ea9c2cc92a6d1a24ab3559f44f94e618f727c37bbc3b9074387b1dc37a1ddec382877cac7b99e5394f6b94c33cc3778cf47da6770631ec6f27d333f8fd3bcd31df33439943b8fe42cd3438ef37c1c3d90e1b4f741d3e1bd2342dde43ca393f231df051270b6b92354cef67a6e4aa1))
(k 7 10 0x779ae4294a48a6c82acc2ac55c2c9f42a9c27dae59832a7cd72cda6950731dd86538ba4943b847e16a73bc85b5ce6953084f9bc770d69986b6199e3bd0b1de85a8d4e8720e35e6627d4e7f13e5390542dae67a2ccaa1)))
(br 80
(br 101
(br 130
(k 7 11 0x9ca9cd73dc6b8a73dcd7a78a73de560fe5754f30d1739839395fa346b8a7b5e4641cd74f84997a6c6b8933f87f35d21a78d7126c727d364846187f4fd4e0e1167b0c661a1c439fd7f272664cc249f443b0eea0c29d20e998c2f7928919fe7d30ca79872d12661bde72ef)
(k 6 10 0x1071fabf25a2949d5fbbc4b46392791a5e9b1aed30f60c2bf61bf56a48d0f107438f743d073d93ed392c447789f5398630cef5289ea0f3f10ed35a891bbc8387f8fb4e4aff))
(br 81
(br 103
(k 7 10 0x20c9b2431f4dc4190e9bcfc25e3ed313f9ca2327061a5e161eac32d436c95a64bc4596a1b587394464ebf09cc149fbd4fa4b45f9eb3961843cfcd346e4aef24a3284ace51193841c8c9fbfd1185892994254f6bf3d5dea7)
(k 7 10 0x61c1c5abfc978f52167faecfa42cff1febb34e4a4ad073d441e5a24da67761bbc49a463bc8724e161bd052d5250d246aedfe2170f12a95a071f21646bfc9693aef61a9c0de459fca73d8fd5586120e8b2d4a744616494b529dfe0ca34a2c41dea8d12a124328926f46a9c4951a40a7586bf))
(br 61
(br 44
(k 6 9 0x34c5d9335f927558ef61c14538b5408ef52c2c1857e09b87b5c4fdaed39298623425a61829fd4f111ae29a612d57e17f0b48d4e2fd86fd)
(k 7 11 0x27e69b3c878f593a9c414f5938b529e161ef252d536495a6bf1ea42c9ea6cd35a9231534fd370f34e4ad714e779252d5ae3d5250c2b55fbf4539624944dad5ae44c85ccd7e2d5a612eb11de6f61c1c22631987272665f986ef828bf2eca724a45a04a585834dae53d255fc2dfa69))
(k 6 9 0xef28ebf0c37a9750bf61d756b1129e7a840accc334e0e23e9bbd461c1d8e34c6122ca72d5ae14a8729c529fd7f0b))))
(br 88
(k 7 10 0x1a6ef1eacf088c14fa2168306588a6d6ad710a1df4151acc44446a8c8da14ca3bc77c1c9387f9961677a8cfd3490511b113f43aa0a5a877d54b52230546a8cb2a71fe6b8ff1bcc32aaa78783f832a9eca0ca7f3beaaff789a635c2ca9d6a11a40a6c27c77a229b3e837a6d0235c61bbc95a9d1a591ae7b883939de699a60acb)
(br 72
(br 101
(k 6 8 0xa52cafc618879a68d9284fb5c46afc4cd1ad37a92f30c1edae21e9b5b9f56b1104f9f69e3c4bf2958643c77afc4693ed39296aff)
(br 95
(k 7 11 0xab1ec8599ea30eeb70d62d5ae88925156f51864f8d73dad5fa1ac611368b111494fd35b0d460c24596a770e63d86b91186ad4ea9b5b93449430b0d4622c6f1856e08b14c859856f330d33bd46c3969e22dc699fa5bb3d6a9513e55852984f620a615b8ff18f0b33c358f707091a36731ec8367bf4b75a8529ec82a8d8659)
(br 89
(k 7 11 0x1ee6bad4838468f7558ab3fda62acff829664a1269707bc1cfeab3e9073dc8d8952adee1d60e9f11a1dd07859a6ff5aa1421dde34c7d4f89724ad37fa8c3488d0ff052c8d31feab09b41d564fda7253088d2ac4ab4d1624a1665a2c29382a5c43e16235fe20e7f82aacfab7)
(k 7 10 0x14696a5c0eec351b4cf113e1564fb4dee414b54458e28d9e1f4559434fe0b251034f893978614c4859649b9f67eb55b90b31cd3146cf04ccb28d3084ce0a593788d414fab777a6c33d6a1a72533c234d313669c3e4b1102cc95361bc5daacfb0511a4a848cd7114d8d342cfd2cad4f60df052d49faac969a65aa5454d3f558ab0b23e9be0a174fd4441ce7ebb5aa6d6ed7))))
(k 6 9 0x2663e8b77aa6c5aa0e42d074c485c7d461470b0b3315bafc5a92a2d60e7e85fc2c5abfd464cc26a2d6eb31de28cb57f88b2d45b9feb3136779f60acb)))))
(br 52
(br 172
(br 80
(br 121
(k 7 11 0x3297e7a9bc7b98e6ba2c5f90d7b9534ddaf250bb3798622ac733d161ae31cd7329ea839bc32dee639ae8b3fd0c2ccde3dc4f92e1c58ecb26e18e7f82b5d164158613e6b99e1fccb7fc146bcde4b2713e35c951af1519ef5458cf1379089ca561abf618ff35c9f0f6bf1ae15747839fe7f07f5fb3e4ad3)
(br 127
(k 7 12 0x69c9482a4ac329e53cc349672a70ef5ad79539f614f1b243074e58629c7f14f430fe318ca4de0e5fc9c8393a8dbbc3fa3ed392a8c21e7dcf5078a88aa433b4ad398292b1fc43cff4349c8397eef09f8fb4e4acb07f22c83a571d20f21828774ac9b9fc3ed0f95d0c30cee83a572723ed30ca3b861cdcd383bbe4ac1)
(k 7 11 0x8da1a954549b9e2f51a677c948d9e2c114e4348d9964a60c7413961c9d7e50c5fc6c4951b5fc9d9e30c434ce4ec95de49478a7c9994e1667f29d3b93aaca189f2fc909bcc79392577b0e0e18e5f89d77c8c4cc8b789276388b236369f20e7b8bf9384ea1ddec36592b41c6b99f5120e7b92327dae3c59f430c33b832b3e5627cab0dec383c9c30ca7918679873792bbd8305)))
(br 96
(k 6 8 0x92bfd46414f11953ecb1e6156698bb46c95fe27c4ce3a0eeff1de6f92a760ab313d78a3a10afb10af106542c95fe1fc7124a65116a50e241c6593a160aa7)
(br 88
(k 5 7 0x69bfd4641b2c1f6cb41dfe79acc1c50a7e867a8ccb3f6461c43886593a15fea7)
(br 72
(k 7 11 0x2ac34cf17983ed0ea327dfecb0a3187078288b30cfb21e7d83ba8d07829a7257f9075043fc14f179acc5b9233cdfa30ce2554fd4288519e55bf4678fd2dde62ddfe2dc7ed048a4d9287346d1d16e3f5e2f35291d18739155518fb30c77c954a710a39392541dde4d82afc918b734de63bc929f645addfe3f45bc745b97e8b0cf8d96e7ebede295)
(k 5 6 0xc33fd46cb15630cfb518f352afc829051f6957f845c14a5255e6b3)))))
(br 156
(br 130
(br 83
(k 6 9 0x32ca31de3fe0e2ace246ccb28cca851163d8919fe7f1fe8d1e2639ff276594723678c8cb2ad6ff51a84388ca22d4a2cc3ba567328c6ba4e4359e435de8322d42c1)
(br 80
(k 7 13 0xbf2ec41b3c59976638bb2467f9fc97798bb25c7f9fd963fc3388658976ef1eacf519f4678f52fc3dcd77aa0f433f85997e7f0bf51b3c7b9aebb468ab2cc6798e5597659bcc59b04a3938b3166c10ff92b2c679257fa8c5fc8dde6f19628d7e6396217ea33059e30449d8e7fb2c5fa8cfe17ecf1ae1bd7e7f3da2c778ef1832717ea517f2312251916ff358789fe51bbc459e6bf6787fbbd76c3)
(k 6 9 0x13e6f22c7d061aac1c4de61a941bc8b30cd6a348afc2ecfa459824f94a0de51d0eef0fa9f58b2c3bd464b9163ccab3fc8b30d221feab608ff1ff2b12e61c1d62b3)))
(br 127
(k 7 10 0xcb2cc59835a8d7e65b0c20e7d1964e7797932d42194a160a9c6597e2aa4d2556634cb329d8234c659fc29e6e9197e6d0ee95a0c458ef968ef9b87f69c1d4325166778608779a715a7a84fa4dcf134ccb1424aafd160d37986b51afc79982b332d8620cb330c859dea332c42b054f4d)
(br 121
(k 7 9 0x10b13ed32dc3c59627cab6b89f1fd7f3319e3c59659850cdcd36ba2c6596634c9bc7d1b5fb0c6b8f159833e6e91bd5421665fc6cab17e6785f9fd5633e36a1928cf32c559e2b32fd8765156658b75989289a915f83fb1ccf2fc33cc77a86f5fd1c95c8d4341)
(br 133
(k 7 12 0xd7156bf1de5f96e60acc5f99ea10ef41cb7599ae25483c945d99e63bd5427d1076389fa5eb7598ab18e67a85ae0ea23ef12acc77a8cf4aa4428e3e3f58ea15fa2c0775188760a85de13ec159855a1afd1e24a94277a1aa35fb0c25cab3c4654290d31c63cfc789563c4ab31d4b0727e8da1a78a8d4214aab10a52bc427f4748dea52a8582a7)
(k 5 9 0x69cdcf17a8f560a845bb5c14e3663860bd5e2a70c32dd0228636bf)))))
(br 130
(k 6 10 0x1ae598bf50bcc2865ecb0d7798b329e0e29c9d35cf7256ff658b31eecb156d710f3fd9683a9ce3430bf2cca722ac383850cac509334ec8d96ef048a8d7e3fd075987fa8c3fd4635cff4fac596d3)
(br 121
(k 6 11 0x1418da7c972ac1fe9f6983ea7de2cb1027f96e4b45bd05563fca0adde2b312a504505fac348afc20e7f33d1625683d0c8d95632c71639ff273f4d38a825d9ed33f52a17f3317e67b0d4aa1)
(br 127
(k 7 11 0x27c975994f2d0d35f96653bc45397e3ec38afe4e2cc50a9cbf778b32fda62cc77afe5ea3071538f114278a9c428e2bf9388aa84bf778b32fda707086becf15985551d48bec42a2d7e53adc2fdf63ecd32feaa3ecd3329657884594ea527a83c5542cb055a15660b745994f11073f8a523a855baad4e22c45a9542c1)
(k 5 7 0x2fca728446d7e53a8c5f94eb706514af15384599542c10fb6b87dc6d7e5391b305431d))))))
(br 156
(br 44
(br 136
(k 7 11 0x20acb21e2a6b127e0a2c556d71ee0f5a9b5c3fafe46244b1285a62844b96e4f98ecb2367facc48afe0b3319e6381fdff055983fc1596414868ff434d6a15fb0c439ae55855a362a49c8d13e434f67f82837a8c43e367b4a855a349f891b5c639febe3fcc735cab93c156207f4aa8491a5a26d4aab14242c1582a7)
(br 130
(br 88
(k 6 8 0xa30b5519829b1823fd86b313e2469b1564ba8f075ab5c3f90e21d461f53e48cb513e919bd36cb10628d0e28cfe32ca33e8cb28d1aa7)
(br 96
(k 6 11 0xa316e9b294859fe67a8421c2669ba98f635d274f9fd4210d77a6ca993ed7489bc2ad6621cbb10e41b3d42c30875089f13e832ad0aa7)
(br 80
(k 7 12 0x2167faec6b98e7f9fc51b3c6598e32cd73bd766788321a7f98e67196f70ef7faa7073f8972ec7b9fe666f17e27d8e1ec85a057620c41a8d9eb510e2348321eb608777a8d9e146ef5db0c3fd1a19d566b84fa46235fecb2167fa8cfea7)
(k 7 11 0x3bd2f5d97e1fd66970b32fd6aa316e3ea6c5d98e6796e28c92a6691addde1e667ad45190b52b0d7e3dcef2dc5d89734cae3fbfc3ccff2dcfe7d1e64f976b530d662dc2cc9f27e9b799538389f17637a6cab5bc948589fa6de64f91b67843536b75dad5ae91))))
(br 127
(br 166
(k 4 5 0x1665fccc659dec3095519962dcef42d82a7)
(k 7 13 0x28cab34cc10d33053ecb10b15ca65587f878571533fc1da62ad82b30a61fe561fd3734e0ea116616665aed2210241aed4232d62b50915f946284b3608bf27c7f65b0c20f3f4ad1a1fd9622a7f08d454fecb58883a548510e55c9582a70ef8a8d332c878c169acc5d86b2ec659fd1a4fa864a12aa319ebf2cccb5a851a8419e35a049151afc79982b31462453ecb618c3186a332c4391a32cfeb13054f59))
(br 121
(k 7 12 0x11b31c63c8c659aed31666baac31dae31d1b5f8b731d7667ad42957ec319e18f3f23683d4cde1ae9f20c679ed6a27cc72eccf61a84c108d27c9709f91a6dae61ac432c91b5c7ba36bf99846d02bf61d34508919a65f9e29118e5d99e13e7bc94fea1378d332cb3035a85a6bf618c733c4de3627cc38fa5ebf17e4d93e678d32469b58b5d6b59)
(k 7 11 0x40a84bf35c508c7205594d89f6bc9411aa3588f160a9c1e2a7102bf51982c30b72892329477adca617efd41c3bcd75dadd6a3bd8631c33d6a1570746d4e7b14e3c586a3508ef30c46d424f553559e2a76088799f530a329942ef1536b8b728d7e2dc6797ea377ad4c34084dbbcb3123a9b5c4a94a588a12ac3bd0af160a9c28cc177b0e9b0b)))))
(br 80
(br 121
(k 7 11 0x12b1f4bcff10719cfa4bcab3b9074bd969f12f49996c72fc34d3f9b98e12ec312e69ad57ecf11b2369b6786f4dc37b1d26d718e679fe15659a342cdee6b8cb42d8e930ca358ce9f3e90735c97a3e92a4e35d0731ec66724aa0cb49ba4e838bf63cfc639965fbdcde7f)
(br 136
(k 7 12 0x5d8cf2a6bba19365ada71514f93a9627cd733d37051ae679568dbd47e9433f6a650c32def33049d4daf4f8293f17e638bb6bd4dea6f24e859fa177433f62a31d1b7aa9c5397e7a85fb3c699acc63d57622a7abdcd37eb0c538679ae634fd0e35cc74d90d0ff31e0a86cfc56c67b5e0b1b12a6bab683cb64e4fc2fcd78d98f5d436160cec77e8cf17e4f99f5b35da6b5)
(br 127
(k 6 9 0x2ec7f16661a9c1770742e4a4bcb15a8469fc955384aa9c35afd86a305aa1eb60935a986ef978a724669c94fecb)
(k 7 11 0x1eac30aa1ada73746c7abc45987f558bb2acf6564b12ed862fc0debf93b3c67a462466f2d65e4bd86ef5188d1864f893a56ef49d6c4393e31d265dcbc5d893b1d26d703dd8e933e8ef35d0731cf7379fd970514e2d4c329cce18ea79f8d76987f2c4b529cc30fa21d6a61a060e1de679f421dde5f99eb50fe4aa9c5397e3c52d77b0d470b))))
(br 88
(k 6 7 0x414c32d42d5fea322232cd7828d75aa6c414e261acc16acb7f9562d4cb445ae2467f9aeb520e7f8b588aace2a7)
(br 72
(br 74
(k 5 8 0x2dc5f5590b3fda6789f45fb0c778c735c9f79891b5e2226d0b3bcb75d8bf1118db5d9eb5)
(br 62
(k 7 10 0x3dcc733c5aadc2de1628cd382bbc51a0e3bca3c1e1627cab8884fa14a37f83fbfc27c839fd56f779877c6c89a5cd327eab1a7335bacc9196a699e22d4d37f82ed6eb588b2c1a67a96ab785892a2a7ad04b57991b34cab45455bd44f99e5dad62215614f9f9ed371113f558aecfd36f315646d36b71365b93e55c1e0ad7)
(k 6 8 0x105035a7d7e32cf3599111ec5f8b78590b27cfd889d536b516a30c37986ab5f8b530d660d779a22829bc35de62de1625e55b1cd788ad53671)))
(k 6 9 0x3be5e7d2ac2d4c338877c14f53ea8cbf1461f52eb30868d6599360a19e5dc14fa9b067a8cbf1fe79acd6a95)))))
(br 96
(k 6 9 0x136fb30c4f93d6187558a9c14a9b7d867a0e52a85871d0d7998a161bcc21c775087da863a32c4292ab3162a796bfc7d9a655893c8cfb1f653a954311)
(br 88
(k 7 12 0x1f69b82b5ca72845096a6989b29c6b94f471662d53671828d30b334e666194f05889ff0704bd0ec3778ef33d360ef34d0eff59923444ff1fe82bc54ea30b56b96602793f23175aeb54dbcc34cfe24630e0aa13ec3fdf6d343905788c33ecf52d522cb)
(br 80
(br 136
(k 7 9 0x4bc9f1ecd322a6b8cb1ed7f230c2a181fcf6bfa8c1448e3a4f9051236bc6c3faacf6a70fd254a58e8fd978d71fa35cab4dbdc4da1acf34cf6fb15d8290d09d87a471593831e3e97bedfa19e81275a6c3)
(k 7 10 0x47453b0c2fe0a33d6a11d5fc9cef61cbc6982ea6c3d87b61bbc55986718284fa9c408e2c37fc1c2044ea1c4e8c29b10e7107b27d2f999fe0a21c1cce227cfea7106c37fb2c3f8bb20a7f97869afcf61754d4f881174418d73d9c56a49c40b4d86f30a78d98e2fc8ead45fb0de6fd))
(br 72
(k 7 10 0xbf26ca325eb71154b566187072dd7e25efb30d96ff07d969e204fc8e1a8ad656af31965f8659365fd5433cf75b9972d7d8b30bf799ac13e1ed6f1b5fb3d6b1d20e7996e0c383bbc4f946d316a7dadd7e187070fef32dd6619f1b06154d570716a21abf99bcc5a92f25f1b7d92f99add37050a55f89b2ddf63ec4cd6e27da6bf186b30d74bdf627c6396f2f99a6e0b11)
(k 6 8 0x51bfc25d6af305fa5c9b829e67b0b725c779fea3658ab20a9d20a7da8d7e3ed372f0f332cb34b93ac3)))))))))))
(br 130
(br 119
(br 91
(br 101
(br 84
(k 7 13 0x24c30e4292d0c928b18c945838599872987ceca184792e37bed66618973ed272f08f4982ba2c9361cac9795a22cc3a68792761e535498a8c74be73231293284991e71224a088b18652792e8653dd1a3ecf7408b95141cc341165d4e8bf25def292c9192325353155646b94a43ac341c61af73784b23486bed62097c64de91a3c5aa4c4e92f2ea5d8f33)
(br 92
(k 7 10 0x59c3c95887a4c1ad2e49c8e9e7d2428ca0e4865e26262a4e564b42c69a316c215c6f97c855d91a2c127219789325c58a2a2365a9d91bec57632574599187b869194368225a205164ec865e1e2358de8b11a32a74466e2869e56333)
(br 68
(br 64
(k 6 9 0x9c9f495a1f4123a918c333099a8769309234ccb32984593a4b9ef6997c942b63a24e1e4b446ce646b52661164e92f2f90852a2c9727646fb)
(k 7 13 0x11a9d116b107925d5a2e8919bcb50d647966b08dec32473325e91a66fb5282cd0a6f1e2b51e24f9667922c7fbed634912e1e47da2d624a4ff21f4525a87a67495293330c3294991a32fb091cbcc3528a246c953a590a25893330c7fbed25528fb25c3ed7ea5143495334f897979864bdf6511f692a353b21))
(k 7 11 0x11b3913b2910792a1e4ccad23646790ce4e91621495a466709b91a2e7222e5225699a149199c389f646a2c9993b4cdf69d8c895859166379f74999c644ce927dc54948b530e570f2d28a94d99933234fb9cc8cf2b1))))
(br 122
(br 145
(k 6 12 0x12505751654ae69a9482cc6440ca4a992cfc1825895a5ca2cc3a1c8440912949430b240d3d732d1e228a5211a9b28c8b4a4aea5e6bbc51221478a25825486bad50229d7339)
(k 7 10 0x2cc5c91f632be62897a2d254b8a7112549627d2c661a3e332b14651d6b4594e11ab111aa90de8961859186598b340a24a68b340aa64b071374495226f394fe324fcab94fa28b39c8bf9fa049faa6530b14e5a98616a590b240a2453ae65a274a709d5493950d12c39089b9e2892a64b0f))
(br 73
(br 88
(k 7 11 0x2147110a618fb2913b4fe4206590a14466ba909f4815c9524648114ea90c5959337d8f153a1f493cd34618895a8971872148c5a99ec629c91ad67e11267086a14815c9126b1c5161f697081a2a528d7b8652a50d1365c98a54a1b5721e918963fd0d7dd24f339)
(br 84
(k 4 7 0x495128d12f7d9943c8813ecca48e7e7bcecc7)
(k 7 11 0x494c34e9e43ed5a3ed663ed366b8b326e5226ed710a638ff22d247f98f218c96131cd72cc584d786a9c494773ee1a9b3ca4435cfb25e4256cd78695a1868ea170d1414bec2815aa248c923466ba1949708b9fa364222c8aa4333242fb4083cc34639f61e54e5d10a195224b8f24521a5124622e428d10b48d33459214ad3348c8d7da067246425e52999f72108545a667da065eb9)))
(br 66
(br 164
(k 7 10 0x14f2323a6ba322d47fbec78cce5ea086f29e529114e378a35a8632cc9994e7da74ba474d723b0716a485457d9232cca2bee672f52a241cca35f88b3ed3659847ad55a81090a328b1f6a7998a722ccf3ee46518338c637a250726e97a761be67191338cbed66b1)
(br 171
(k 6 11 0x56c3d1d0bf94912576322e4c186ccc2b4a71e4892e61e0f2a7102ad858c11824752f42d125cdc48104dc2d830d999cc8c89d435125c85f9f686a263a275e2a3)
(br 157
(k 7 10 0x2b42e4b2a722c868897d88cbed4e205722e44355a5cbecf635ccc3044e94a895f8892049cc355a0f658a74975c98c4f93a22481569193054e21aaea669d29d72731195888b1bd12232b108b4b90d574de892591946897a0e8ca5d724851d23244ccdf61bd1941d4eb3)
(k 7 10 0x43485a5e813041bc599f4a748983290a76084d92350d4ec1868ad409e414359bfd394a4b223cff287299094386a243789d26e66485f65042c9ed0b5385f8df212870d3a82ca2cb324659a9d1a22c85a5f333ed02b9))))
(br 59
(br 164
(k 6 10 0x43c5198638a7250cc30f629d8671186ad52a442729122d7e31d5aa90a761853d0cfb30d4a0e2a55a97e4ccc337a243ec4fad68617efb2d54626c37a7c7dcbe6681)
(br 157
(k 6 11 0x8594e5d85a94f45304e6294a924a90ab66e475f6484408b962cb61f4318a7d8c516c2751639afc539524ea1afb2c8b9314bf3ecdf33086ce453ca5194885f8cf2143512225824dc459830d4a552c3)
(k 7 11 0x21a144b2911468110b26ec34cc27230ec30b37d0d2221b434cd832904f98c39c2e862050d4a666619e41f685afd463c46fa190b99850e5321435868906f2830b518519bc42cf2a7a18c13fc26e432f42e66b9)))
(k 7 10 0x23d0d0a7289652227cb326cad40ce42fcb329c99a469b4888d60ca4479664f9492470d0a2469654e2c63ed0d9998c99c2c27d2260c8d3621691c344593e4798e3ed3681569e448859a5cfa1e4538de911f4ba15a868b28b3a894c8426e46999665946899a7c919f699a6c4f91e4dab502b9))))))
(br 97
(br 101
(br 84
(k 6 11 0xff2ea60891a2c938688b2a2790b641a969f14341a967715b45afdfe28aff24c7f906bf24a6095a2b4891acba9f4ec9c2fc2b8d69f52819583293795b4e52f13f2b7fc1c2957e17f27868a524e52f7)
(br 88
(k 6 7 0x2743ca4c0cb2949bdc9584e99490a2460a7219479b0c664e8f20e116a1116a32764648c97bdc9c8891e6c2a9c9d2687)
(k 7 11 0x1234fab493a623fd661267711a8f21d6a3c4ff13e28c9fa59f41ddfe4ebec499feb3569250ee83d2407b92a764e83c854a8913a2467da24224da83a354610e9d21a9f568275069f12194a328f52b04879261fe8b1fe3385299cd649a7c44843166328f9381653a789fe37a2c789fe9f8389d06f83a4f3324e839ac934386f296378b286a1deea1)))
(br 96
(br 80
(br 55
(k 7 11 0x14f392ba10f7386ca4a91fe24e9dce41b445939ff29869dc434ca3683296b86ce4ba242ff0da549951a8912d87a423c53791bd4ae89a329394b43695329879294e45ce66276762742c88a6b9bd64a99283594e8f274998d653bfe430701960e9cc9c93a0eabccc194ee5988a5ac4e944b337ae90754828907accde4319)
(br 165
(k 6 10 0x119092a56695388f9392725693a6f19484bb5911e13aa9438f11cc9d0ce8f53c8c4f867478678d68f3b88923c7b256939a54eff0834f87320d4e485294651ea5)
(k 7 11 0x22495a0c938a583a3c5283d4db3991a9c8c8435535191a1c99a4e2433910f0704ec851943dacba1515348e35a1c28d0e3da9c8f9188b23d4a4309d919fe4ad2712b1dd075ce42ff121ac8a723e7323348b5a1c50d0790d6490821ee70db5a467fce421e6e7fc64ba07729ce647c654a59)))
(k 7 11 0x9f2468f0deb32462764a23e4215265948949949cab494a261aa710d4890d4495a434a723d4a7712927479294d21d447a1a694483cbfc434ba89294ee13b0706f0b69f29dfe895984e4d30d56cb43c55a1bd37246f14492116523152599bd3a089879bc1a46d53c8d1ef5))
(br 86
(br 84
(k 6 10 0x1dcba274d209d439265d12524e9d4392669218a721c5390e9da598f6b0874e98e1515253a6931e461a5fe79)
(br 68
(k 7 13 0x8f126509fe47895a474b3a8d3392c49c87899c529e247a2c9d03ba3cba49b4e769688320ed37a93914a29469479fe4ed65432112183850c1d439587fc865e2869f91897acc8f2944bd66479a6c22848f2cc34dfe691fe87a4291d0c7f8ff908f791cbe9648cff23d634912149cee2474950a5a1fe8b34d2d277279c83b9fc529a64b0d)
(k 7 10 0x24c1750e49a84b12920e232a4d6213b211ee274f7a58a5639634950c6413a9bcee4225b39868f72fc47b4c48e5ac7a486399e24dee8334d620c7a8a9b210872187ba0d8f5908631e424b61b39043968b13393a24d237b883a5e830cf91a3c8763d25426908f508f563834962a19c93323b2f0c783d642c4c783a1ea50cf31d42122694dceeff18e4fc8e9279)))
(br 81
(br 80
(k 7 12 0x174ee1b8771126d1765933cdc1b47f964ce24cef5723254c9c2a65e26f278c8a91b4f134c9443d4e4bd0b43eae1dc24c8723cab514b43fcb2379628b1161bcda216c51acbb2c962679b843974b122c8c8d35115b86cb64f3914e42d161b4694788f21c4790f7715b42e6e50d4e6fac84dcb21654ebf1bdff07)
(k 6 11 0x1072fca721a538ff83a244593729cc512f1a58a4b54eff2924bd7ea54885fbfca5449dc4e4ee5887119434cff9389c9966e775493943d4f55d4e9305fcdc41da7295492129d62f5))
(br 131
(br 71
(k 6 11 0x1669d09134a9c524d252512a51eab10c7234234b2ff29211a93964c7ac97576164b5c3c9da866f538792748b116ff5892114d1c4d653d254aa1)
(k 7 11 0xf55faa45fa945895216512a711629c549e22a53a5db5845afc5f94e5909d539beb21cc90bc54a0f29693aa77fa845981a53a639bcff5494a02c9757e63893a7449d62c7378639acb17fa2c1e4e678a1d422442a4594e98e5d0592a53a2458e6f145525421e65aff0d24654224489a4a954e71))
(k 5 7 0x29469a5aa734a449d9ea19d2624d4e8925e1e236a24f53485d9144de665948632a1))))))
(br 103
(br 96
(k 7 13 0x14a8590b9489f29e4f0d1fe3792f7d8fba18439a48d0f197a167fa2c174f6a70692364e4de166f51853bc494c350622ca705d45a7c29d062fc65459a45f833ae5167da3411b3f92853bc6737391a8486a4628491a7c858c534a8eba07fa8cad34ce64a26ca57d9531732b42c1e48a8596153c593483ca526723d3f2353cb44f834a3c91bc5465881b4f1518f148d3e6992847cad0b2724e5e25cc8d4ef5)
(br 86
(k 7 12 0x12b49c31c9f2e8a3409fe5252d919274f08f4364e23e569185ca152da1a9c4665693a16918892a42e50a752469f12b49d234fa068651c478a1638ea4fc8c548e65ca4c4b62a2c25c98f2d91a065eb512f2868313723508a9cac34c8c90aaf2f4985cc850d1239ca5e8196bec18ea18c8c53ec43486a5a84d21477fc847ba049686942c35120d240a8c40a7e4da4d5325)
(k 7 12 0xb1aa69350aec408a9a863244ad431491b1d26a90815d96212350ac440881284cebf4591d22447c64a95a90b49c21aa1256815d8869e240a85627d020542675f840a467fa85628b1523c5420d2a12a58a1163fe7ea158a9c44926205ea14485a0495a32b150ad6720c55fa445a97e89089464815a893d649326e95bfc4da56815d8ff174369a47fa349ca5234a057ea1040afcc550aa64aa3)))
(br 88
(br 101
(br 145
(k 7 12 0x19c4fc9c534b990a52d731c78a525c8ae8a850e5298a7e4e142b945498c9d8e2521fd734731d270a1bfe4ea398f39aea2c9c89b15a8b1f4fe24c45a3c34e729f93826da64e8a3d24f27d0ada3a2d0e24c3da3256a2d8f330aa8f2939386550d1e24dae1e48b0a3a6665a493b525338ca750e4cc45ce58efb099a1c4d91ed731e921fe40a1cd711649b1e72b5)
(br 127
(k 6 9 0xce8b21e433b1213e86f0ae834584e517154656a7dcbc50c834596b2b04fb4d1628c9334d6a11669d043067651a8669ce5f727)
(br 73
(k 7 11 0x3f91d7b856a727d272b513986bee4e1c4c5284b51f6560ae4e5293f9f4b587d1c1f642ab8877d94735e1e3ec3e9ae1f56143b4e4e225292a410f731f76193c341f6530f7bcec5a8b54189cc645c94fa9c54de26623e7319485f72f)
(k 6 9 0x3ec4788363ccc7d88b528b51bcfb4783c8837bad4294a61e49d41ccc4793afb97a1c4ccf2698d34088320e9390733056cee4ed324e5089dc9d06a5459472a610c5ca2cc199c1cde9f))))
(br 96
(k 5 9 0x1ae9f216a71ae5d8999bcfb59894a1a8310d23cde16dfeb312386b4d4f3b054c8459c64def5)
(br 131
(k 6 9 0x14eb318e6987f93e2a69f37d256642c2674959bfd4e85025bfd8e15b15292216aaff06f5c98e214717fa9d66a108194a42f5)
(k 7 11 0x2d4fb232508817aacc9196a274937db5c6b8b329cd79f91648da642d2309716a675dbfd421f433ad4fb14e7db5c6b94ed349ce434d721157fccca7a4849bec465063c8ff1fe49a247a9e516465f6b31427a923a48a1232f545b1e5e2ec4b8a74fb4c24ea7a38831f6bb1167daccd37f8a73ee46850f120417d16ff598833ec8b63a84459f61eefb5d88b1f5a653a4e72ad))))
(k 7 11 0x1192241f72d4957ea30b325abf44850c863231c63a2ca7a4ab450916524a153842a9c20d4ea15d93329c850a74cce6a15f9250df3b292851165a88553a85670709f5094e0b33b097c850d99ca4a95fb0427cf23ec8b3488b948bf2d493acc4f906bb0b54958e938c8459674124225e91afe92fb232b52a296a43254485f8df253ed822ae7724b071f65a84f96517270b549b1d52cb)))))
(br 99
(br 84
(br 101
(k 7 12 0x4cd27123444811766611f2f378ff48cfb510d647906266a7c8c813ea7427d7e25c9318a7ba3cde23cbf27c4e9272f9288f5a8494de5aa4dfea50b525e37c8c49c95bdd6af34788f29c9c9f53e3fc3c8dab50ca26255389bd26b1123246fb3f86f1f53e266fb29f233dc29eb137895ac56b2f479252d52612624a7f79898d3e47271660fab33a93a49cbd2eb7)
(br 136
(br 86
(k 5 8 0xd2831454191e35ad43086b1d56a7dadc5a94e48df6cf0fb4387da1ca491b95a0cd2c3)
(k 7 13 0x28556bf12b61acc16a61cad6627eab5f87faccb10a116ab3978a116ab3a9aac29d2e41b0e0e7109713f32a4c20f4f3fd2e4eb0c1c526cf5383aaac24af335887868877da957e1f6cf5c9ec1e4812947d9d566b70839ee7b5f88396a4eae43593abf4f8fb0226a7d367e6591a9d625b86f2d49189389a9c91bed9e8f))
(br 122
(k 6 9 0x8f14e7137c1c628e231444e5ea99c4deab0f656b0c629664949d5f85695f24d1e814f96261bcc4bc97b0d66b7)
(k 7 12 0x17e59bccab113569e6cf1e65395ac30de7d98656adc1c54e18ab50a7a6e5d3c8e2a76786f48e4a1dc8323c3b87111eb58985251eb595b149296ab37988f2cd6e93069379027f8696189f2041756a1a54e4651b5ac4fc8e4a934789f226a7a4a7da0419f2343b0d5a06b5acac49902568931acba9f282a489d1f4d22cc1850ebf2eaac2eb0de6a1))))
(br 92
(br 91
(br 75
(k 7 11 0x1fc9112526d4f2b61a790cf2cd2641d2f659f424cf210ab332cde214cb7d92d16693099c1eba86a42cb3e9743c8b30c6484ff35a2c51cc659a46fb42ac41951623c97ace4a2cdf6113316728b14f918cf89cb45899e49c6eba2c645bd44fa5ecb0659274f3ed2542ec62154d99cb64281)
(k 7 13 0x45a1427d160cb3fa7467a6df6652222163da6c9f08f4e92f33d3623d110facb4f89ba628ca4a934467e45b884bd3f4d93f2522683a6e59823de65996c49cdc47c8e568b136fb4089b0ba9311e4f8afcad4f499f442cea568ad58888a6ccb4fa2c1ed3a1ed36fb869e485a5e2896241cfb3d9415991332d3e6f))
(br 103
(k 7 12 0x20ca726cfb2261271b53a1648d2b44c3dbec3a8fb409271b4da14918c549d0218c1069e95a4c1e527191134087527e4649a6c89a462268150840ad526c58d85acad6303c916324dc8c246ba05541a9c3a902b593c4e228f13e4790b46c859e52e2227a98c90c650607986a9c114ea2235f40bed36ad26e4ad11256f54789323c5055d9fa0e268580f3411a52645a858af3)
(br 88
(k 7 13 0xf51ae53c4448e5a4992f3cdea1e64fa2c8395d4369e6f88a3c4e83fce429e553cc4516cb11b32ca7cbd262ba7dd8486aba8d9974f918539967dd848d9972b267077f8932e290921ae90731a2de6850f644d234f840a468b3ecc6ad12688865a4c32d272197853926852b447c444cebacb9187dd5d11282cb7fc64838d7121434dea73cc37c1d0a29d5b0b12e48d1e23c937988b1163ea4d96c5)
(k 5 8 0x1a449c4c24d16cb0d649b5c41cba24c34c449fa82f54788b53d96444a7a4dae550817a9270b))))
(br 88
(br 140
(br 101
(k 6 9 0x931428b1bc93a66b70aece64f230aeaa7274ae8a0b33165679a0895acc9354c29df7239cbfc4866652447d0447d3d1623c9c887a4a856b2f)
(br 136
(k 6 10 0x11f5327f4d1660e27b5395a6d26630d1e0ff23df73950842a8491a3c7fa7efb53895bfc3edff3f1872f5982d4a79fc8d2f6bd240fb919fe8509132a3d4e3fd6649c20ca71ec8f9fc8daf5d)
(k 7 10 0x106458ff42c6c2acc3214de7fc1c7d9236b88dc8d4e0e2a735d26214619ff072e2ad50d5c498931f72314e59bfd0a4bcc32666194f2316653bfd5a14e9f0852ad426f30c61bfe0e314b35bd2430c47a4e3606f97acd6ef5)))
(br 98
(br 156
(k 6 11 0x56a2c970b748cf28f14e459231bd1e6912b67848ca51a6568b79845bccab83867bed5aa10f21fc938795aa3de623d6e9310e2467f0df2f459234bc5ba47274783fc9c95cbd26cb)
(k 7 11 0x256f33d424c8b79a0e56cb44bd264c646cb0f27a84b840b2d26126791d48147ad493291269199e25cf508f2ccf2935b813f3ca3d26b50509fccf14234a3e567aa2de612723256f70a724e4695bfc1274f3783ca4d6a5a5172f6588da7e3d4cb97a2c34a9d5b49))
(br 91
(k 7 10 0x3591e7da1a16c3591e8b11ec3a49e44a4888c37a9652e41cf5378869f6852569329aa3a7e86c442b456ccd0a49895a5ec388842cadf7493cacc4593e4e88f1164f966720de5a9647d9485b48c4c69ea6a829cd7c13393a575f9cc34b991baf8de446464cd237dd24f2cb)
(br 133
(k 5 7 0xd71eab313708ef5598792d5aef30f55988553822d4a40ce5430713e43516839661a54ead)
(br 156
(k 7 11 0x4447d29c2847d6b96653a1424dae117110fa86a0f2d3fa3c44461c1d664b5070ab4fcdaae8559874f86c454e20e8307b3cd0796a5c79a3c4b6ba53a4dae7108b1167f55c7d987655088b14f3f888fb0b3a3c365aad08f24ce242859142fb29cfe3eca71b449ad63614e7f1c43fcac7fc34f241cad1c41f50d3c8959b542569fd16cb)
(k 6 9 0x214d729cf510b071eaad13f539666b8b32b5031122228a53c44b2134652b502cb0b34283eb5de610d53d3e222142d5aef3445ea29c7aa228f14e59a160e10290bd50724640aba90d3d9729))))))
(br 80
(br 97
(k 7 11 0x6b272a7839c44951195a0e29e725294f4ad0734a3c20c8723cd223cbb33e72ad09f25f2183c2c2be6f3fd4e22c0d283959664dd2f4ce0f4905d4190e20cd3215684994e67c6ca9a365689ccae2327011d5a6990cbc2e8de4cd2f888a752c1d1f19)
(br 103
(k 7 10 0x24695a272710b559371b0794989334889bd45249ca065ec513e5288e93e7949c656a44cfb5da3c10647a4c8795824d8b1342dea44d76f30d27f889ce5020d2ab10646d234da7e9e3150b24641c664a07940a0d6a18b391a444d5348e7e90c65f6ad)
(br 85
(br 121
(k 6 9 0x2ccbf29e92c1c5048b1f4d2710d2ad12641d132ccff2727e2fc4894a40c1e4a9984fd7f59a0c2c5f949308bf41d250f218436ce4d341378a7c4ca7b5c8ac1d16c5)
(k 7 10 0x49c9f136526332f2324650b4e852c2d4f1b0911fc811393f9a6a64948c92144437c669333978a52044cd7e9fd66161fca725e29ea71914e4087f1bca752c2d0b0707da058a2369cc344587f7da044d889cbd8b493c89f4bc9d10e45b14a4a96320c5a4a0c5d8899672f41cfe7d18a3fbecd2ad))
(k 7 9 0x34ab432c99c1d7656c9c839ae5fc2c5997e29cb38c86311942ace0e1f645c655a27c29e328b0d662a1c1e58a4ad494863293658ad2cc459a43494f948932ec7f9cc9c524c292916c51ae27e0e4e5295fc2de6a5))))
(br 72
(br 91
(k 7 9 0xb59ba4d131565a92d7d9868c87da050d0fb409dcf2ad129526664dc6f79840c4dea1219799e9b49b148892630c59968ff11949a233f22290a932f558811443ecc352d2415d167d9871129214c7d86a4cf2b3)
(br 97
(k 6 8 0x1111a407134c9e228f1fe4be220eeff0ee7f7992d20f1147acc52927466222730d13741c9b88383a3cb38cd24d2ad)
(br 103
(k 5 8 0x3148d91ea70fa539f616a544c57dce502908b50c534a9e92ad)
(br 85
(k 7 11 0x1072b4868d70debf29e169487b87fa9e3719a4a147f9661c4d779a4c85a4e525211a48156897dae0e10751ea70b1666bc9de6f507b4594e869f625f075990d1332ca1abf10d38a9c29ce2d70539fe0e42ace4e29c7f8bf29ea6fb2a697b5c9f9fe1665eb38c829e8ea782c95e7e8529e9fc1c7aa7c598b56bcbd3711)
(k 6 8 0x2fc1c57e4e47dc655a16a710d252632ad598a4ab58a22c8f35cbf17e5aacc379164984797f33a4b15e6a5)))))
(k 6 10 0x65adc59aac9f1664958a2ccc534a945593ead10759849916f310b3badd8a32c32cf545a0444d6f0d1ea2469f65d6427e97aac4da7c4fa5eb7898ab2dc53a7cc391d255a79))))))
(br 134
(br 91
(br 101
(br 84
(k 6 11 0x15f3d9627925c6995f95a3c1f4a7699253ca7c3a902bf2563cc408fe9d5fbdc90a4a1a75b1662c5a73b2e74515b439387f9194595bfc1ec9f30cb21a677378afcad630f)
(k 7 9 0x2745ac3d270459ec29d5a9f93a1e791164d85a926522d4fb2cc69a7c1664e4adfe8b9c89cbec9595ab31f623e4e7fa2c958ff43e8299a7cf2b1136274ee1629d25d661629d2b4479361e55b5f13abf13a5055aff4582fc811e64e7fa2c4b8ee569f53eb9))
(br 59
(br 92
(k 7 11 0x89c4445bcc9b8d39593b27e3cdccd393c944092d2e888aaf1317e69bfc69c3cae4fd0f222abc4d2b08578c6d3322d0414f1315253ccd7e22da620453a155650d3310a2293b13379ec2870f2fd4e4ed0f35cde9f24a2fc92a9ed79d95b96826d9e7934c6b9beaf0b)
(br 84
(k 6 10 0x4443c93b698de5d13f23c409be76888f37fa1eb30ca10279102d3bb87fb4de6ad0ca224ba5245cd0f1b1134ccdf57186f313f113a867b4cf31bd02bf)
(br 68
(k 7 12 0x5322cfb0a2b513b42e4e7f8b587b4c45899944a1c3ce6498751f687d156a2ecc33790b1864fc9c2bc3da6a72b27d88ecdcfb7f9418790b27d0f1252b93eff69852a74deb311622da65054f378d37d89da8d6ad713753c79d1cae78a6614a538e439a1e76137a2889d1c59cedaf1b3ce921cc519e737146475161bd0252a76aebf)
(k 7 12 0x23627cb2b51ae314d74085916662d6c5f9fca093e2fc69d3e16d79c82ca9c37b145389d42ca70b3332988b30cfebf24e89a16d794a445398a27c8993ea742861bed4a0c528a4652c11254e94a2ec529fd5a2954e29452cec2b682859458a5050b27dae1134edae42d8a6f14a56a2ca1a26678abce616a778853a7c4fa958279))))
(br 73
(br 89
(k 6 10 0x2ca93bfd0fad895a6679a24449f4b0b0ebe9717254aac49c58d7d1e29d3e4cd2511295a9e7e4ed3f2667da4a8913f306b64e541afcadfe4ad1b23695a9ca3c961e79)
(k 7 12 0x2d458bec5aa244d8ad23d6a7db14588589f67ed71e621e794d8b13e94f2b456a568526c57d5d9cac5f6b907f835bfd62b97d8959e4890fa3cac4304f2267254497258bfc3c97244b3d4e6ba2c4483ec4c9b5c82e68a609e54e5cd0b0cb1307d22616d30b992c8dae9f0a67d8fb3cd5a2c54ea9))
(br 66
(br 89
(k 6 7 0x3ed223ed62491824d8fb569e44b9624dae457e82a190f2fc6fa386f29c9cbee7622ca711b6ba1e6f3ee9289)
(k 7 12 0x26c5aafc479f6ad09711eab28c679ee9b7dae414e85b04b2067a6c6560962a711e7fab4f23ec2ba3c9b9f669982a7182bf1133d8f38ea16d7448539ae5f9ec1bcab208f34109b6797f0b0ae1ac9ba089b85a047d92b2b51e53ac5728b09b3c9120c193916895f869b04a285899582790de49e4649e2669a254e1825914e4d9e489a36938a791a25ae9f))
(br 136
(br 84
(k 5 6 0x34ceaa72cc195023aafc17f33282306732b7f8a72cc61afe4e5b)
(br 92
(k 6 9 0x29d3e0fbafacc8b589e45993e0b68b2cd627d09b3789b598b32821e4ae3f272488f25b459d4519164babe28ea7c4d333c86b97e9f24e7ba7e9b228d325c9b5989727c91a564cd437b94f93a6cb681)
(k 7 8 0xb22fcd74f87559a44539ae29d164a566b102d9fd7e5991b49dae1663ecd36bce5628116a7d8b14593e1ff410b6b11a6918d348cb69f5389b22c918ca48d369f6b87ba7e4ac9596dff4127ca3a7e5847dd6dfe2b4999f64dafac56679)))
(k 7 11 0xb127c22cb3588d32cc9f488ad26c69afc7dacd0339116599822fc5fa7cb3488bf2cd03291362d4fb5688f35c42e8658a9c58abe67a6cad45893a6c244c12c4caa72b53e1fe35e1f4127c939f6b1599e412226cf2a74f8b117e4d95a75458b113f2b2fc22c539c8a0b145d92a6c3ec8b4dab502b9))))))
(br 103
(br 136
(br 84
(k 6 10 0xc14e43b94f3f4a45dd0e53dee0fa45a6ca72fe8f1b0879fc8c14f5f9c857d425f9a6879fcac569254d91353c98a732b5397f27)
(k 7 11 0x1653613f3f69a9c5f94e1e536a510a27cf2ad13e619f627dae27ed353811636a9cb33914f290d729f271f86bd7d272d9e536b129215a3bc6cafcae72162fb246bf3f85fa1c5f9634708b9cbdd361a4c34a429d3e61ce64ea112e24c24d4e3d9628b03f9ecc1958815f95a9f9384b94e770b195a2da627c8b214459d43ddf64591322cfb3ca0536b9))
(br 80
(br 121
(k 7 11 0x55e46272f7a7a6c478a0cfd360d28f5489b4590b116c530cef371724dd47a096b130b94d83f93ea0a046954810f5d94ab2a0cfd2d16a4dd1661ce58b2b27226d0b31414d0234aa64a42ca95a854cdd86bf)
(br 96
(k 6 9 0x24298e246913e4283ba4c8322cd2b90c59f8c542c5f9234da2c91a16a7ab88b30caba5aa7a1ca43fc6fa9a1651ca9c9cff42d161ec9f54cb5c2d4e0f634d4df622ca91b58739)
(br 86
(k 6 10 0x1a4629371b0f2218b53ed0a1dd374318626e37490c5a9a163e843c2d6a1fc58b149b7d89b0d261b149baaf0b3b885ad4c34fce421d860ba8723c92a4c863ed36a9)
(k 7 11 0x12742c539864092b2fcd2a9162618bf7fa168b13617ec57f87fd0cc595827c6994cfe4613e8ed0cc310218a549bcd2aba5b539390b0bf34a2c408a72fcd2a951c9424ab92bf39938b94d8368f33908b1dcf2ab1a58a28a55a3a4f97489a46499a5525248914e5f9a485a04539023144bafcd2a951885ac422c9f4da16bf13940a162be814dae50b1b))))
(br 73
(k 7 13 0x31412349d2b47936c55484fc8c69cac2acd3a9c9d73251526284da04a927c539a64da15731b13e29c8569842a6c7baae4aceed35c89b54ab411ea95689b8f61bcd2a96289b0d2a927d72f315a18a69528d708569a9d16224ad2e42253669a9d3e15753ca4a51274ac24a8ecdcde776295a539a552c1)
(br 150
(k 7 11 0x10b5aa245390ab116248c29e164dc6d0ab90a329cb1448a726d0a3154ac10a3938a7a18b914ec14d861a2456ac41a5120d294a9d0ac115ab9918b52fc26d82a709b53986ad52a7c7d8899290a5a85896a8f629391372512e46d36855c8629a68f27c3ed729b1f6692155a81042d7ea529d12156ff46c42e36855c90b1fed31a629d36b95684f94e8901cd1d368513662a958277)
(k 7 10 0xd35faa430d4a13761afd52f321e8988126c799a6898dab45895a4d8bf2b5a62fc5f8d71a6a744ad434d4eb10d31a69f44ab44f90b50c26e5323094a7e46d353b0418d0b34d2e53891a2c7b0f246d2e814dae6ae85)))))
(br 97
(br 123
(k 7 11 0x54a9c50952bf0152777fcdd6614ac534ca12249da6e34899a6e5d50a22a95fbcc2849322444a7c509274a54a10e5d5485d449dd4e2844fa2566c10a117e910feb327cd20d2529fcd34489dc9421d42498bf88927494d36b54ab45293a22d622fd4212e379fc2952e4587f4eafd52cb)
(br 127
(k 7 10 0x18aa307734ab4314eef30a7a19a62fcb393c443ccad32d66b1047c9d66658712452953b041dd4e494f362845c445466f254a49597e22d965465b3993a84968bf29d464e496d0c3bb4d5a284b325aa7608770ff3779a24538a124c699a55a29d824dc4ba85e6286a714e9ccac5397f27888a714e5fc9d96a9)
(k 7 11 0xad3b8ad28c774488b1dd430b0ee46d254e4d211b349dd42c506f296361743ba95e6a9272548a32b51224437a8cad349291461a55a899683486facc9414f6b2e853a8cde52ce5421667f13999a841a55aa98888b13aa965c9c2fd12509275183f89369a255a09344a9d82236bf1a65689328582a754844a9c9326e5664ead11249b056615a62a9c4fc9c46c9d4baa5970f)))
(br 85
(br 95
(k 7 12 0x8890b79a84267273150b50b0421511488f318a4f8a385ce51150862a16a12168529582591e67b850851a864a24622276a9ce5827f9385195a79a444e94ec11e649e4a29e72a18589db0424f5992837a2e721ee7779a858a690459a43d933a9a049f9387514745a148d9e68185ae47986f14739147250628ca6f34b06761ef25304928379fd82652744e92510f1b1eef362975420694ec9c4ebde22a9)
(br 107
(k 6 9 0x34cc50d342c9b4886988162d3d73250f22152221653da6855892d21469a16629dd731b0498eec526e7e34cc548d0ba7bcc4796638858cfda627e93ac53711)
(k 7 11 0x3141a55ab314759a7c56850ea6d360856982d34f87759a9c69a524ec29ea69dab64e13e34ab53b92823d67278889f43e3679bdc0999a55b43478c57d94e50c304d32722209d379a5820d22eaa4c5799dc1de862c64e314699f44798afb34ab566ff)))
(br 88
(br 107
(k 6 7 0x10b1b3cc699234dc445191e49936cb1363788da254eb30cb5396a3ccc1858cb0fb4f0de53a25a624ecb0591e63653d4991c45369f)
(k 7 11 0x1962b4cb3e96a9f182126c12b53e13e49c6cc1598930a993a7d96a71766588daccd3032c9c6fafa1ecb49830456c454ed322234d4eb34f8d312b45acc16b2b47b2de6f7056a5da634c1f72734e72ad047c9ca728669cb672c10ad9389cc9ca995c44548712a516f35984e64e8729c21df65393e651f613e7953ab45487f49ca9458a95a893abf390f2a953cad96ff))
(br 82
(k 7 11 0x7b26c184d2c51253baa45454296c2c5988f6589f0f62a53f33044a6cc52a6666f152b55fbdc10b314d2bf9290b5ab5c5698a53889112a30c592a86ad0a7298f729c53c9cd254c44555519b96af359828cd339444c106979982c524a24a697989d166221bd1121d82a95f83eca722d832711e24cb353b144967693a564f87ba3c835faa596ff)
(k 5 7 0x60996a91335fb4c699660d2a92e699a56d35fbdc5998224d7226d6ad7)))))))
(br 89
(br 164
(br 91
(br 88
(k 7 14 0x10f11b2da6e18c938792f0b69bbfd161fe5b4de6621e8f3fc65926355387fa5e23e1ecb12f4ddfe87a4d863fc6bc6d330faa730e227912d4ce5e256a1a5e83da5117f844a4cf5445869723627e667f93f266ff4596b4ed292771b3c54ed326e8d896a671397842a24f5112a70a744b0e1e10b6b13e2428c92d0a58e23331164bdea1f49d88b0e0e6f044cb5210b6659665e14d192249db4c95a32449e5fefb)
(br 84
(k 7 10 0x13f4dd1d044b2c777dcbc7fa1e43e7625c892747f97a6ec30ae34d4e08f2d89d224ef2f7d90f0eebf25d87771564fc1dcfb1ba088da6ebf0fe4bbfd86f311283a1e0e28b2741768227a265e43c458fe1d4a511e8d975132f6587520e7d888c34bdea6f)
(k 7 13 0xc309f30ceea50274ef1ba0a0434d3e2acd312679a082ec743fcf78c8f73fcf3412268da5a2fe672f458d313f3fd118caac3fd0f27d263ba22790ba59538958bf8dbdc8ebfc2fc2057ea32ccbdf61e6970773a8babf1337fa1e0ef1b4cc29c3eb2789e48896586910e29c9367990a22c3cb0d5a24430cfb4bc84ba1bcfb408a7196c33ec0e72f61afc4588b1cd96429bd4a89)))
(br 97
(k 7 10 0x6f08f44a95114dc628935689591b27676a7658a72a6230f089978b112b3fbcd2e24d112861e656cb539210fe3bab66eff26e43cffa18b18d9111fc9f9785f98b1b7990f2224993b2f0a1a1a5eff65bdc979fe888d643d117b94e0392ea24b10d67b894cbe66478c89743c27622bf14e1752eff09765911389bd5307)
(br 88
(br 127
(k 7 12 0x20e15c9320cab7ba3c69a7c629528c8ab999a68726e32d128c8a922242b4e0e6f22a8891d1ee83c44fe4448941d5211ef721c97222478c8a332d0769a2c34d194388cc44a3c6d2efb23246450a8c858d92b46622445192a4718391b0f33b0f32b08e2d8de87d0d96a7)
(k 7 9 0x4444452e6f13e2be8f49956a706f97888a3d562ac429bd3e21f1b4fc8ca7c51d11389a6ab53c1c8d9e688897a1ecb3790f14769c6d4ed7156258698feab459f60d3559e68b3ed023ec659e6a91333ee5f1949894c6c4fccc508b641919558932ad07458857dcbe22f7))
(br 85
(k 7 11 0x3fd4e912a44da3269a1446dee2d469a9e1e27ca91a68ca15fe2a43ee324d952f705f99cd72daf748a165f110b58788cd048ca2dfe46d192d5eead07f2a454b15fe2a45493f62a2c97ad5eef307f4894254869a3c22afc2a5fe46457445232f232548ff3f8f7699a448a7e66444a95a8215112ca44a1122d30a3cfcff8e85d23d0fa99c54f07)
(k 6 9 0x1ae6f1eeb509f839ae4443f953070cba3a6f411521bcf33fa2c51d7e4650efb2328887f1c60e2859662a9dfea5)))))
(br 144
(br 97
(br 127
(k 6 8 0x162b726e37b043060e79853b06caa14b411b2b16f2f0ad458ad4e84fa358327a28a72dc60c9e72cb)
(k 7 11 0x3c48f24c4e88fafb2c62a5a4a48f49839ac4a9659ea2a4891eab14b87732cf537cbc4b54a2252d3d56e14aad11eb7938a5152b74b456a866ebf13e566ca50cafa5e899682a460aa333979bd5925eb77a84ea7d2f65c1c304cb448cb54893b2c46962235128f49896a3c53b2d4a1ea8f12734912ad11a93b2c93844a754e2ac4e9bc8d47b06b24bd3b0a9a6a8b2b1273708965d0d6f0f))
(br 91
(br 125
(k 6 8 0x46963399d85851f3b57d97272569ba5a4e5962e4890e23ba34b19dbfc545524488942a5a165479128d498970718c87f44a35972f)
(br 83
(k 6 10 0xa924437a24549131d122174752766f4489d8ba6f5ca7c9fa1f0b02c9dc559f6528c89d448930b237b2cf55492d091b0a4c87a0ef52e2855ca340855c9ac429d471468f5214de0fa46b2da6b1)
(k 7 12 0xde83a3c83d7c85afc2c676256839f6caff2ce1623ebfeb61f4590ffb4a24378ff4bd0a163073fe9ab9969070854b8df2f65ccc608f5315222341647d629ea918c832cb28d0de815482b27f314ee0cb839ea7f378d6590593f8de42825d96498e4fa14d225d2c632c6b13e939993f25c6f2b84b9545d62a05721f4551749d90f7a8ff43d9625d268d27d0b26e29840a3d2e5f8574cca937cbd1325)))
(br 88
(k 7 10 0x28d1b256f332c37854cdef54786590a6f4f826e6f44b04ad2a6aac1dff3313b32e4e27739272cb4392efb1968593f8d832e8e49a24f5878a394a9f0711668eab838c12568cc6c10b650e35550c1c46539a992ba39199db2dfea7)
(br 85
(k 7 12 0x83afc41ecaff10237a6e938850939deb69bb04ad7f8ff27c215732d17e4f81752260d565ef583ccc4993a4f8a5204695f9ae51cad1eb2f838239a49727c4ee3256a0e7f0c146b144695108f9dc9d19594d2937fc945092224a9c9833b9382a5268f0d2ad0b2a4d1e2b66e2b28d2a2939a4eec17fbec7f88cbfd1e3d462a32ff6082e8d2b9172f511a1654a2ea860ea7)
(k 6 11 0x20e6f24eff0535f9ae1128d28434afc54a0e13b47a2465aa64a6f1525091e968892a5968b1464b51e65bec216362860e65a9dfea5)))))
(br 149
(br 91
(br 84
(k 7 10 0x46a9c4469ac32524bc92c74c324a8d658c37a8b2899986ffa6aba8d889643887f9c4698b67d888931fe8b23c458e63ea34d3658c37aac428aff1fd1a3fc7fa2265d7c3fe227da095b594479fe971fe478fe8d2fe4a196ff2fd86f3)
(br 64
(k 6 9 0x1391729113b2c8ff79a5c276764d896a72ff4fde6791464a4892e52e699f44ed629789da5e59948d32fd123fd2f5c8591e69da3c2c95aff3ca2c3c8a6bfe5a4bd399d89cbfe22fb)
(br 44
(k 7 11 0x4451b251124b5255cd1c4ccfb9c857e5a9ca35734d11a32e6611b1132d4e4edf64ed87591867d83cd1e4a3d496ac2a3a8aa6b2d6214e85225822c43ea5c4ba5e32d6229d3e792be88a667d8799e64a8d5cdc414e4ea7c5d4885fc749ca7cc34489f5c93b0ff45986975884e62265ac43889d3b8ff4a4fe910ea358a722cee3fae51b5d)
(k 7 10 0x12d1fe8cb2d6279079a5cfa25d0a535695151a2bf1b49487a6629e7e4fc4424e4acb3cae4428494684694c629fc6088d29ca43d6be1f5ff19488c34a4af9117fc65622144e94432d3bb0a348c8ff57d3b9cac5122c4448b1428b291479a7cfa9708b29cee43c9f3592532d3b1fe87a7f1122a35735d))))
(br 97
(k 7 12 0x14252cdc47c9c23e4f11078b04f294846b04892c51e14ecb528933d4ad14ec113a4b846d7d4ecbac8a70388db5347c9e2229d530f11e32c78a844fa748f9398a13ecb112c123d1a2fc46a7c8f2a54a13b5313b432a6230711e235821e489968ad0b253b04f35082cce41b683270691dcfe2c52e3054f438881b5125090728aa0c9cf29f13a1cd423ca9d960b279a8429e86a0907a6c443cb2d52ff)
(br 88
(k 7 11 0x12f4984feba8b79bdc838aea4c817b9a69f11e29469c453e054d7d1f0f49a9c1068f7b9294642b4cb369e4a943a6604b239ee1e4ae8f14165a6e870f3389194295a28e4741c8f88a5d1649c9ca3688a5c24c858d8a946622877d8a146d0708524cf2c11614e48e2d94187b2c464da17206236cfe328dae9391c47d54c454eff)
(k 6 11 0x3dc3f91aff142408f241c2ea4a50bdd72b507f23dee5f88f27c54afd6a2329110a79a848cad29ca9a2732d32d1227ca75096432d11b4885446520ff432bea9c9e728114679a2265aa5fea5))))
(br 91
(br 84
(k 7 11 0x1e7414953315b1d1564655d23a97c94a737c1c3ccba358ea0eaa71e7253c956930751c42c52f99965160772ca354e569190ae4cd1a773e8791f4710772baa8c1d1a5992c443788d1bd4e1bc83a364af5)
(br 64
(k 7 11 0x4b4f524c1bcd358c444d95a5f8b9429137a87aae6220ef0f4dcab34cfa1e4a317e85173112b689bd4df410379a6893fd2910ab99683eca448ae6233304d8887f3de723d43ec46523dd121264f9e46f18a49aad7325)
(br 174
(k 7 10 0x1114a429cb28523224a345587d9487d10b5fbd63207f29d3e5122213b113ba34b2912521bcf58cac422cea244a25888513b229d55622c7d162853790726c8524a96a22770ea2328b3589ba1e911fc9ba2cee9346ae4144b12fc8d1bec6475259d92d4651b4946f7a92689)
(k 6 9 0xee58ab28c9e48da4a0ae839e4379a7338888d0de857aae485b0a4667642d0a233071fe5ca532d10b4bd125ca14235723ff0b11998850b946bd48c982107b2ac28d5cc464a59))))
(br 85
(br 136
(br 84
(k 5 7 0x2c4499628707f479dc26d1947bdc7da4abf15d4596a21c8f3e87f9fe4b07)
(k 7 12 0xbf41cc12c46987746ae4838b91c4692c5ff190be1227f9a7073de66232f77d82e529465ee235197f88d839fe4a1827724e4c5a63fe8692c1c0ff42a3493d4e4b19539645064e14f1b2822849b41ebb279c8771ae9b2862c5a70794827d827f41c5865ef735c2c8fa6089f50a9caeac6326d0ff1fe0e6b92f496a2173412d45cc964e163072b5a681))
(br 150
(k 6 11 0x3050716483a0442de6839425887fb04f31ff073485389160942692c4b20fe62afcf721692c1d03392ba50d4e50cc542de60a7489424096134d760f290ff60892d1cff16b47a060eb9)
(k 7 12 0x3dcd71fe8f1ee6bbcc929f63edee3154ec1125349eead1365fa3229d825688ca9e0e41c9c98283c65ee232ff17ef31ff0754a8446c15a609b50e1b51e182479b54f197f91b49497bed7e465ae47494a33332d434902998fe3fca11fe6954c94494d221469284da304a11a4b9aea9e0f3b)))
(br 88
(k 7 12 0x23c448f1e6f72ce23c4495a284adc4632874ddfe1068f222f37b8a344488bcdaf4107fa3c9f8391910669c45ef3312f8893944446d394450f197fbec2336b839074f85acdf07859071a69f888f123c8cc451b498a1b0444c6d1107d88c64595555096188c1dfea7)
(k 7 12 0x24c813fc35d0746a4f111bc499fe136b988c947f8b235c594885523502204ff3c9075cad423cb22fcd73dd020d288afd5213e47c1c44952bf11140b5d6a284509645090a569e423e4a891112c943190858c8f234a2229d421167d94f1111e42a2453a84b220e7995b2d20f3b445024711e1bc698390711e5988aa5fea5)))))))
(br 84
(br 149
(br 91
(br 101
(k 7 10 0x9f29c7f14e5aa3c928b91171b3fc319a68f1c89d3fd1b888b511ea524a5d24a9ca3652590fe13a7f28a8f9388f7b847a749ca8a8b24cf71fdfef30b59c87fa2ce246d29286ff5387f1fe8b27cfa2d51eb1)
(k 7 11 0x3cc30de6651167d986591f6479e6ad11a0b68d2c8c334c399a65b58a9c505164f9021cd1a11a5911ef32dae453856ad51e525f622cb508d88bec94b0c46ae488a524a4ba4451aa72c93720467b4c23ccf69ae461afde677067a354127cd6029d969eadc951e1ac8f5687f9c49ca9a889954e931e611e2ca341dcb23ccd647a2d722c54ef5))
(br 103
(br 136
(k 7 10 0x9fa84650b147a9c4392e2d4c3272fb568fb30d7e15c519a6499628f53c6c24cc3568a1182930794992ec3538f330d7eff0a5a4cd353818c930f653a7a82970933d88f34a9ebe3cc7b12e49cb669a3caeb9)
(br 80
(k 7 10 0x46c7da26c108725ca78da8c4d8b55f972f30f3306525c88d1166947c8c2b4ca234695c88d982a715afb247254785aa3c3bae5e6930bf16a45a3cc61f6c14983b94ec1618bf296304692ca9d46234459866979bfc3ed3648e4a51846cf75a9f6431f69b5692522ca0a724bc53a4ad5e681)
(k 6 9 0x30d8af31fe2d50261ab46085a86969c941e54e7db043b92547bcd7218653b4c40ad45aa3c69a7e8d847b4eaefb568771028f15a24aa7479834b1f653a6c5abcd8a93)))
(br 97
(k 7 11 0x4e94a9f11b25249a2252a7596126ad09724c7f4eb2d3e1260b29d889e44999660a232953c3c4a62222265c6c65a754abf18a1e55a182a7498bf07b50cf2a788841d16bf18a28d26970f65189360a9d4241c839e493a0ca1142bf03da76521ec733ca9d96ff)
(k 7 10 0x11622d0241c45983277fb2c7fa0e7b96abf05abfd1e22d3e44488bcd2522223d96b509721e22fb5fa9413f1124d4e3fc2d4933ccff7ba3c3fd073ea7c34d3e43d262225aa3c3145739926797fa9d96b1))))
(br 159
(br 91
(br 122
(k 6 8 0x6b0c28f219e6b51070d383c951a41c8f37ae4a4a1641c81ae881928409ad6abf073216a3378a306b309113290c699466f468b50e66f1554c5464999562a7)
(k 7 11 0x1164fc1c83ab42328d9194641da6a715628cde6984f916752762222c9bad489a0ed3569333cc1c49d2ba671111d4bd165a8aac4cde4cde7495f8d321e5f8df4908b898bf1bd4642da675266899a68d539dc3ce2611eb5569234dd132721969a88a3438888d151932ac54e93))
(br 103
(br 136
(k 6 10 0x27c933b9f6494fb4d85747ae408a1746d43a3d6a7dab41174344cf644c56983234f8ff126b93a8a7a84ad1943991649ae4d22327d039c8d1e6558a9c4951e21df610e47b4cf33b853c4c8dbcd42bf)
(br 80
(k 7 12 0x7da1ca722c18ed67f8c53ed263dc4690234cdc8713645d5e472517e4d84d97f2345869235f622d4e0d2a73ed26c11472057e296fb4987da0536ad1364dd1e2e7275f86918265182a1a9eff53a8c4993e3b8c52b51e29f1b4dd292e422d8a814d91b1478da47252d57ef3)
(k 6 9 0x3148d97ef30815a8ff53ab426f2526eb547847ad55a0f33796b3716b136287b87762b04a59a632ab5f64941958aa316a3ed1b69ab4948d26986923a7537b054e93)))
(k 7 13 0x88894a36c149a9c27649b151eab14e9f2625084f358f79192524af7888c518462c94aa98a4851130a4a77528591273dd07aa9257d98a6f0a522cb21eec128cde7d83098af3a49dc4586f3ce621fd1e1dc91bddf71107d9651a2225924e7bbec6f3281e725306468d123799751130899a0ec1282f34e92320e21de66f05e4bd4745830bcd0e5d1e68162a8556bf)))
(br 101
(br 91
(k 7 11 0x1cd166192941de69724e3d8ff8e93ed31a6618d34fa0e23689979bc1c53a2fc3ed258d9bd12a5116164f34e907a29390c32ccbc34cb279cedfe1dc979be3650c698651f45945ce6528d1f62a2fb329a63ee5e3edfe043478fa7dcbcde1a72724aff79a043fd161953a8d92743c45bfda6b1)
(k 7 9 0x24ea524ec328e34d1b5389d25c8d93aa761c3c798a99bc4a666f34f88d9bc2757e4ba95870724e24efb5f96241c4593b2761879c94c329e92d1c618f392c9c45897bce4a49d87074f9391832906560ac54eff))
(br 122
(k 6 10 0x9bc6d4ec301c4c1a9a9d870711b27434b0428e720eb2f6095351e0e8b4955641c56c8d86bf0ad8392f41ca3c9497a6e1ad1ac35f91b41d4eb7)
(br 80
(k 6 9 0x7d8a341d1624637995826287fb053aab0c15382754e6f8384ec1d235f89711abf20e8d982a77fb0c939fe4de3631492afd4624abf7991b569291f653d4e6960879a2c619f653c6e92cf)
(k 7 10 0x61a9c23cfb558592b58630de6bf18611aa75b87dadcc30c1528c14a56e590a55192f24b275b8692dca5609bc3fe4a61bcd7e1465689f79afc4bd7e838a329cc52b5fec30fb4094e56ade92770629dd9e4d83065e18ac12b66ecf15ab77d88d91b7fb0c1a64a1a5828db3c1c46558add4e93))))))
(br 79
(br 144
(br 97
(br 80
(k 6 11 0x9194abf43c23ca732e32ff1e6569961a4ab06d65bfd832708f5382a9a4609bc22c4799a162ae4e5dac9510bb97c65fe08e6915a47a254a32cc11bc47a943594e5dbfd1b07)
(k 7 12 0x2cadc5186934d1e5bafc2c8a191e695688d65b0449d0647a0e2dc5688324d825bc3c5bbfc50e5a7ac1d4e23ca32dc23cd2ad5f89194b2708d53829ec256c8cc193c3c3189d4694b071078c88323460ce54b93bfc2891a2fc6f52add9689))
(br 83
(k 7 14 0x3fca2b704eadcff28b041f4654999648d0ab110a1fe5fa867307342c8cd35b883996bf508b71a6cb588552dcd3284cb0d73fe7665c658259176479420aa3fb2cd358824e4e551fe7f08f67b4d82691065d9962b469926c167883236d71233f936cb10f65b4d6220ecb17e93976459364e5ea464d765c8c930b149b4d6e8923246a0e33d5a142cf1ea499d42a9a5820b196ccc589eb2324d6eb9)
(br 146
(k 7 10 0x6b97e91156a130416e7f9458224e83aacff50c64569ae2b4c16587fc9d0b464d326679a857e690cb5687fb2d761e6811bc798dea511a8c9a6ff5f8ad2fc9da8e7f93397b2d6e890f36b99e3cccb468839aef3126cf17e65a32ff3492726c3cd9e1fdaf3f1079faed02089378f324d1b7106f14679bd4939fa056eb9)
(br 153
(k 7 10 0x1624487726d72224b12e45892325ca1aaa6f449732f65adc40837b064e13b60c9cd37f8613fde60ad309dc22c9b44a14cb5bafc4b4c15c81bcb6b95b842adc5c9422dd5a224a142984429ea305426f5f8831bc94adc296a254e4e5bbcd9707)
(k 7 11 0x2fc50d6e85b5c2fcd750d825b8b72e45cb5de6172b765c9c2dd7e16769a32b1091ae6ceb765bfc659475f8f35c895bcc7a973435bc1c2e59e273270c191b3d7e1fea354e0e126c12e5ae0d365a24658d749ae432cb22fc1856997b2d123d49315acb5cc8d6e09b34cff49d0765849a8c93a464e5a6cb215aeb109334c659af23448d35881be46cb5cadcfb4f)))))
(br 91
(br 92
(k 7 12 0x304d68d14d24679a6725444d643c92c8d1e7909332d2e1e711162cb3c9f411630a748909344c8a8d3588d478f31e665a5cfb5d08b4e88b29d2222ca73c88b11699b2c973e84bd17133cd1a590bf9985f96453e465f9ac8f4589325cfa81)
(k 7 11 0x47982bf32c5f88f1fea49f54e29cbf609631901f6321543fe2224c6a4558d254e29ca49f5967916a0ee9d09d45b057e266275a67d659492767b9ff190f2444e669ac416cbf3998623c9d69b054e5917e34c775387d23c459861864a59658478a2d323434c8d929865927230a05ea89))
(br 97
(k 7 10 0x32c69ab4464d35fa448c91a6997e24aa56587f9fc8d9ff1934d5a8911a20c8f52927464d3569190f220cb32705987b4d4ec106924ac10ada28ad348876098eb223c479a4c108a4398e7232cc14691b0451651f270cb30696182a72cbfe32a1)
(br 103
(k 7 11 0xa1304ad1a693a32bf10640ae4479424456210269d3d5a12e3f8c71124c4ba0d727d09b58891a857e3044d92324f112aa3d728b047b4c812857e4655a3cc631ea57623191267a8f579a3572b50a1c65721a71b4288d05cc45062e5271934d1e11ed35688324a4e51e5ca4c23d0649c6450cda3c4b29b091965e247b4d82a7)
(k 7 11 0x20e9b1073e96ab920e4649b60a9c998c12e499a2c235727d7992709b91a9e1e1627f11aa717213ab93e8834594f27116126a153c65fecb0b23048928549166320b5839ee9b79afc112ad7b8f732c60923658c17ba9d62d3)))))
(br 91
(br 92
(k 7 13 0x850b63b90a5727e4fe0ea7c2c4d8ee26dea49849dc5233ed3342cbc8398a0de42a8c91a6cae26c8524c8398af5032b1536cb9788524e168117e2154e41c5fa7e67a469b3ec5f8ee4cca7c8d372f968fb0857f99ea7498cf2fcb59e70717e4dcbdea25e9b65a3429d267a84794f2311e53a0e3942847a047fa5e5516596b1)
(br 68
(k 6 9 0x47ab46f2fc6b97e850fb2c54e6ba4c1ecb17887b2c59e15c37c6dae3cc7b2c4c38389b35e5ef506992e8f2fe4e0d7529bcbf838a52fc56962d37f8972fcad2c49995535cfb37a965ecb)
(k 7 11 0x3149ca446b98ac117e6b98a7a93b18a539ae9311a9185197bd52229c53a1491a5ef512f41cff38b2d631916294853a3467a5e539aea514ac13b8246fb5397ec14286b97e51d3635c91afc9b97a444eb04b17a89d0de2748f939397f86f97ac59659)))
(br 103
(k 7 12 0x53d3d3791a86a12c4afa164dae42c6322c5364b440962a162849d86a10c540ae64a8f035ca72ea858a1ea911254e64e2354e205aea15f9373d47fa9d62a3042a6d72f30d3538691af0b0ca7f1728d26cc5508a714e295af290ea2aca734ae65a11e1a4b1558695cc9c2c4692fd565c8a13149b9b96553c8deac1)
(br 107
(k 4 7 0xde54ca32ca858a18b39127250bf85a1572ab)
(k 7 11 0xb11633f5391eab0a55088c98aa147b0c14269a258614ec114ac31423786f44a323ed0e4644e4b28ca354eb165bfc60942244a18c88da7213946cce0ea1232c12c8f521475464429828d24e539472860f0b5c8839fc83c6447939508a114f6560c9c2730750c2cd2122a3112ad046ce64e1a48d9b937273279186b7f892a7327089928e2236730737a8586bf))))))))))
(br 136
(br 84
(br 103
(br 90
(br 107
(k 6 8 0x459471b47cfb13e28e4f2309190d1e11e4d162713988ed0cf34592311e7123250a1d473f11e0b126a1e7e27a8ca1d4623b3f2c28cc9d1703)
(br 95
(k 6 10 0x11e9f11e489455087f91e71959ec619a61ccf328ad39f87323e068707143815d467147a940e68722d2b8d9fe5c887869d4a292f9593f22e0657c8fa4ed321c25e9eafc2e1a81)
(br 83
(k 7 12 0x93038d749f8c85792865126ad8e8fb34c4fa2c69a1c93a2cfc0a67b27e4a1ff198ecac9fa62287259492931e9249c879f73f22e8b032928e8939e9727f91fa291f3fcb9958b9818499bc29c7e1a24d8e7523215c8f8188b38895a7e81a3ccab1)
(k 7 10 0x1dc8725c3d8a2cbd028f03b92f1318efb3d8929639e9546d18e450d3a289f15e4a5d47ae42267b4b91f18efb4387721d2612e58e96698c77d9ecaf92ba59439191d7da1d1e28c3ba5c1ad0d8990d8f9f6933a8499464fd3e3bc7c1dd261dd3f133ec57cb628c5ba58b73dca3918639edf61144ae4e5b69a3d02ad))))
(br 125
(br 142
(k 6 10 0x50926619a71b10e458872dd1e51d5703032a9ca112a49ab6068d9fe46d3b7bc34479421a41cd234b9d43ca1d5ac7)
(br 164
(k 6 10 0x9332a9c9b11643afc194792fcf631c8f0f2b7236fd434d29521a46cfd4357ea50f647d8608b25cb732afcd797d1495a8235cbf3c94315)
(k 7 10 0x12323691c34a388797c0c2548f81887619a72b0ab5f94e48d3660869a6c953d87b2acd32c4558caa547cfc81923638952950312ac77e895282a58693d14e5b91e5c8a163cae2a18e1ee7f3147c81cbe8b5f0a5a3a4a50646114b92c67e81887172971a6499861e4f647a9e560754d90e61ab492879959ec91a06528d24ad033da3d8e6d)))
(br 95
(br 146
(k 7 10 0x95206451424ad4b48cca812069583899443a8497c667e5d1ae95838da41cd1f410d7199fa942ac8f4ad3f38840ce28f8c90d246a5a3c55cfd4240c47e8b3f246a0c34d24ed4b4fc518654788f38d046b90347c654b1d)
(k 7 11 0x65136519d451889a473f24f0347a9448d413284d1c49199428cca38d04ea48d2a34c2dc8f464a14ac8c1c451994eb418ea2c4587b08b85a8d2a454ba23f4514669cac5cc0c9188740c898a38fd16830d3aa9c9391b454a5958952961ac3))
(br 105
(k 6 10 0x4549592b47c9495b0c09b3ac352ba0834cfc34cae4ab9049916692c4a188b24e3e75a28699292723f5f0ad8f8bb2524e8f9d61a4544a432a4e8f34c9656a7)
(k 7 10 0x4a85cd0526a712b53b0c479361ef255692b0f2c7539ae29cb914f1b878254f225636a74ae329729ea085d9283ad061a23e060ca2dcea52d0445832c8d19928589943b93675296833f6baac48e4a14e7b1258ca3d7229d8e0c1a4a9d8620663c540db234784dc8d8f2530d0208b4fa9cc343c61c5423d7223d8e879034fcc78cc94baa1)))))
(br 97
(br 95
(k 7 13 0x514f516a8113a09a7f5ba94528ad5a97414a53d34a8bcdfe12a878d91b34cfd496520d24690e10d4b31a52285e72507f2ec541c52e15ccb418b73fa953b2b2525592f204aba8855c9d07458a0adc438af0f2665161f071515064a1163f90f195068b274ec0c3289d2852a216652d50208750c948f88b8593a652e820cca9d3dd4b0d)
(br 83
(k 6 9 0x25625d8f1f3fc1e45d2568d4e90f8d8f747e1b3b20e13b2b4363e34c7ac6c454f53ca761e8711f50895bfd1f8c925878f5435a65891b29)
(k 7 11 0xc71ee63bec0d32d61b1f41d3e41cfb5b88fa1c43ad434a0c43bed8ead0b57b89713afb5b883c658e21af729a5595ac78f8ab0ab63982568975bc6455bedfe25c3dd2e454a53c89d83ade1eb321e7d883c6493a0f0f4f90d21e1947152a74195197ba1f293cd2e3cc59c6523276fb2065344e98d290d6a5a4c3d6ecb)))
(br 91
(br 125
(k 7 11 0x650afc34ca7f08b43afd4f2362be7f23d8e4742c6be9cc6c9296a2fcea166bf52cce1af71394f6564c429cca3c96b2ba4c3c9d85c966c70afa1cab8ec36664ec870ea9dacc4a96a1d61a92a3a58a4cb294a5a8a9a83338693392a3a6395bfca292a5291b2e49c9fc93958bf0c643a3c92a745faacb911a1bcf20eacb2d5160eacb4ed16072f)
(br 90
(br 107
(k 6 9 0x10f399e48b0ca5294f27c22ccabf3a91b48cd358c341c54a4690e1ad4e21cea0ae7d2fc5f8873d64623c8d699ade627ca721c398632ca7391a3d633f)
(br 95
(k 5 8 0x3cc116409949537cc4389ea3ccd68f14a1224b9170b21ceb0d)
(k 7 12 0x4398e27c69a3de66b0d3479e689a4c3ccc7898c7839d414669bd4874ad033e84792223c9194995620cab11bcff0de918f769c34eaa70ee1628b25ce22354e2b446cc73a9c662069a46379d51646cfcd612f3fd16b10f37aa34fa0b106f69a467545cfc69bfe1a13f2299471162f5057294b13292334cb67aca4328389ad4a3dc38c649dc3d2313f328fa4fce35f5898c204d348cca1a7277abcd1ecb)))
(br 160
(br 95
(k 6 9 0x125234a509fa1e4a4685590e61528ea4312f14b27269254c4528eab39f88f0eab335e0615640994a5246a79ee75869bc1d4f7378f74fe4af3)
(k 7 10 0x659664fdaf450de43c946591511ef35c93f6bc8c568f365966970b335d0e5291a454b335ca758881b2cd7115a4accdf0f12b256631ae8711e659aef321e9fa364a8a8ad21a4367ecb27ea713f588deb321a3cd199fb5cead32262344fcee8c9d40ee6f26a95661943b90d379d5aeab))
(br 140
(br 146
(k 7 13 0xd723d3f8ecec20ed39fd341af234ad3b15a35d4da610d7e4b98c34d1e3989729cbf4ea1cab0d612e8f659ae1ad66a5256819074ac879fe35e473f02cb5cb39fa072906f9fcec7e2ccd711e594386518459965568d)
(k 7 10 0x49c5597e378cb35ccb3f20e478691fe8d5988f2cd7e950752fe7ef51ea4fcea4ad7e5151aa70ea52820f5342e533fa28ab1d4b114d9fa35eb4f19653962469ae24f031569d8bf2acd36bcfcea09159aacb3966bf17e2acbf599d45397e21cab4788f46cab59a8a8d4a84ba3c5146f47afca28915591b5facc3288b4788b55b5d4b33))
(br 135
(k 6 9 0x1e47aa343c9eb2b0ea948f225494d14f50ae7aa2b2b40d1aa7032e0695a3652558699668d2c72f4ad0308a528b321cab46d4e0f25)
(br 105
(k 7 10 0x91cfc93d14a29ae811721bd964357e6b9d49da52589291273f3aa9c9ea56196539968a8d21a0f3699f95f3fc13c32c6e27a2ed33f3283cd1eafcae2b3307d0f347ab42772795849b2cbf126d729e7e65b492720e3de767f835afde61293ccd6d791cfd1b25)
(k 7 10 0xad12556a3c97b2c0cb3f6baac574f58992f6591d454f53dd4e49429e7a4a4ab3cc7990e53929eb3f6ba343a8691d5162551a252a7a78b39ae0f28b869a481a34b39ae1e61aa5456664c4468d6f713f35b5e4abf)))))))
(br 121
(br 95
(br 82
(k 6 7 0x514839ee8f43435e06a489d86c8c27e53839ee31ca8a7ed723e6bbde47250711ae653a9073dc6bc8cd6b5)
(k 7 11 0x18e6bc5491bd44393f639ae31d3f8390d106a693b3f7bc9431e2a7a8c73dc47b5e8204d284659fb1c2e66956e7ef7929bc10e85a440f6453c9ee57d0b9fa048d358830d65193486a3e6b994a286b43ab4eab50f7274ca1464d1946b9ee9f9c4ea1ee6512a7aa2a9d1ee8689f9189fc7e827522a61998c727f0705d234c2f70298d4652ea764aab))
(br 105
(k 5 6 0x47bdcff127659ee9f13e2c49f8f85aac4929ea194f55aa7e7ed7)
(k 7 12 0x1d4928eaf731c4fcba0d47d8a93f09337b1cca24f4f27d1f09e4fcfcead704b92726d1eb37b8ad32cb306558a3d8e2343793f8f9d427e5d4da7c4b93e4fd3646d3349d1eb16b84790759bdc4fd667f841ab53e294932c51ec7a5ad42b48f08f5ab2d8e31c23e7eab053d6a8f5898e31d3f5589fc945a96c81a7f4d4f99429450d4f47ac43dd1e9f5aa6c165a4a3c9f5abd5af23)))
(k 7 12 0x41c950f11e0ea8723ce2b508747bec2ce1e7d8f75a8fb63b2c21a8f21a7b2ce66071a0acca0c34de27b2b4356a2cc9731c877dafc5c8c70b53ab4c3ab04505ee4547da82a52d4ee24cf78ca0e8f598750fb3db1c0a599984f6479470d5faac31d663d50f107a2a1ad316ac7539ae0fb95a0e29c7da9632b311653895a9e1e698c77d88ca9cc75ab2dfeb1)))))
(br 99
(br 88
(br 125
(k 7 9 0x45ae47ba5a8511e508869e55aa52725c8f7a4c5495a5a4f52d5a8f7292ff8a9c455865bfc5251ecf5287fa1cab142cf5ac6447879464b912e294f2ad67bf44788f1fe9746414d4a869e55a3fd661d44bb3d72b7)
(br 90
(k 6 10 0x1e51912367956206cf2ae4e1c5fa1e52985811cca38aac5088f22ce2cf8ca9c13e8323e4e09f3da9e168cb5c79929145799e64e23dfa5ba32cb)
(br 140
(k 7 11 0x4a4872ad16b335c9486d55a9c508ab10647b3d4e11ea76187faccd70ff2ad5a27e8fc2caebfd668b1298586d55a9d0b45129292cf539330cb3c8b28b25267a9c47b0d42a518625ec3a486199f2b2be55ccc20d9e55a46baf5)
(k 7 11 0xf2a0a2ab9093a3d1b14d9ea714ed710710a8b5c90725e388ff41d6e8b30d666b8755741fe530d10d85b3d4f2d10e679e66194f20e8b29c41a0ec39386b94e852b44594f07858618cf53a94569723f67229cc349e931591a843d483b0d5a6b875116850ea0e2532b50a525eb41598ad2147112d22c7938c9c434933c8ea0ca57ca70d429eb0b10d3cbf54eab))))
(br 92
(br 103
(k 7 11 0x1432ecb64a0aec8d36814583ca327b53a5c4088ca3cde0a7a564dc8d028f4581550636c650b53a84246ba11e9f369130f656a0c282f52aa3c8f91e40d2f44d1fa5bf50b40895a3ca711ead08b53c2ceab5095a7e814d96e2ba5161a9b1454aca2cfd3681a08b73490d4fcaf9072b40cf6fb)
(k 6 8 0x3f49f9fabf1063585d1d51e6b81551e6ba05fa85ad496a82254466a29d45849cb5022b49b13a6914f4591e23d367503aace561a4630f27599bfdf6b7))
(br 80
(br 97
(k 7 9 0x515392e2a486b529e496a8a7a9a4478e2294a5a0491a5a6956c9c59a3e83c2c948813c8a7c9d2f4ae8215694a9e461499ca571f7dbf423ebaa48fd19e8f4a8aec7dea2d419e875686323e87106cf4791423e4a7a964ba12a49855a4497839c445ab431a5267a3d4b19)
(br 103
(k 5 9 0x8589f8cad407f4da94695d91d23a9b55bec4994a42d56a709f2056a4751922a2ae868c9a5f6ad)
(br 121
(k 6 11 0x1a47aa0ebb13f85afc35dfa1ae1640cd72ead43fa3a4f8f5496160f5a0bf47aa4b0b2e8fd14399a5449e82f534aac24683a56a1a4e2fe1679928d74a5232fe662169327d6aa5)
(k 7 11 0x3ec59926319a424d0e15ab332c308d6bf3ecc6790fe8599729043d4ce62147f21d6632cfb1f6b325a92845b2cb3368bb2cd4c4591b7dd24c62be6d525271926653a162933311d7dd0c1cd4e505670b06d59a827d8a58dc650a4648b0d28c9848cbed5aab))))
(br 140
(k 7 9 0xbf23e7da86a724a34acc7a92ab71665a9291573d1297fa3e47d352ac314e2bab556b3c598b35b99e534b361855a9c55acccf3687dbfccf1073ed4e59b0c7dc769216e679e45ba5230ca7558fb679a52aa5)
(br 91
(k 6 8 0x29b2c838de61cb44d83486983a2c4bd3f29d0566ab15a1e5290f3410bb47a1b5f25f2365ad42b4952bf0d525ee46c86ccc6932c1e65699acdfefb)
(k 7 12 0x2d485afc5694efb096c954a2957e12a12b0b6ba7d6af31430d271143aeace0a74386c2d4e0a70b5f8164539a65a850d2ad5985f1fd071163fd3fa096ab313f38b5c4cd2585afde6ab040ad45a8d2fb56849e826926c44d0327a56cfd570b53b3c2ace20d29520eab3ec38ad56629cb324e85ad4fb127a19158fa0e1fd667d9a55ac3))))))
(br 134
(br 92
(br 103
(br 90
(k 5 7 0x27cfd1425587b49b4c50916559571ed3e2265f9ed2f0b0ab24ca769a161063dc2d3e75)
(k 7 12 0x3aa2c4a88550885255162154e92c8c4f89525cae4185b9a62da166912e509368593e5d92885a5458a146b9a65f93675458552161a516850d3459d54f2d0a108a8192822c813cd950a42cb714e9b13626d16bf1365389b23ea745b4ceb410852ac69a843a8792290a9310a970f731a569fa6d021372512b26eca8514e4d9d51626d2afb))
(br 91
(k 7 11 0x29f5f29e22c4d9bebef73fca7c8c4292a10a6996a82ab10a4a8429fd02bf0799295f14f2d095d7ecb4142b4c2569e25a929a453e76256be817b82165b2b4cdfefb0b61a5668594f91891a374f4fcf73fe824cc16c9d42e672d0de45933a2d057e02cebb3f968b3afa9c29e5aa2ccc7fd05a653c8d88b99966f709d95d3396bfdf675)
(k 6 8 0x6bafc7b8756bad426cd37b90b0779fb4dae10a3a9fc59b4c1d57e0ba851d54f0b7faac2ccfb2acd37f8d36b8fb34ceab1)))
(br 88
(br 90
(k 6 11 0x33c6989b23dee0ff3ca2d6ecb0246afa3d6e7f87134d9e79458a116e699953ea71362dcd3408948f2b725a0f6653cc2c1d4920f70b0b61ec9b5f3ca6c4e43d9e4ca4db4d3ed7)
(br 125
(k 5 8 0x528794595f59adcd7059a1da64cc9dcb56eff0f235c2567945a9c69a850a4b48d87995ce54acf)
(k 7 9 0x3ca9cd70f73fd666bcb40ff297f852ce5ee4e452c8d9ea10c36791f4b45050af7598679d44590b4f966855380fa539e50b0b09f3c8793aa6daeab0b7659ae618795381e56eb309b7b88b5bb2cd708b5b83ca2d9ea73a84b5415b92d505feb31663eb5c5b91f4592b252650f2ad4f92b2561e55a28b5f4b4ca9f67a9d0ad3)))
(br 80
(br 103
(k 7 10 0x8348c61b4c3c90e34c34d4e9f42916bf07b4d87b30da6fb07b30df62d4c30f2459f60f635b4d6b5f1413f87da15361f68510e22ad5a7495fa0430d7e7d838a16a709b5f95656d044dbecf2a5085a9e46699f64b493c8cfb1272a8cad36188b21d2708b8fa4ad308bafc2d7e69)
(k 7 11 0x24aab14999a9459849666d35f84aa4abf34d5619627d672d04dda666bf52bdc9d94f296522d50e21d4e21c814e87ec8cd32167e84ea05a6bf8f83ba9c49d669f1a71f1963d89522cb37e88169afdeec30bf2d5a60b32fe1669a142156642d7e810bf4a9a55617655ce429d56799a4859a729618599ac59a9c599fc30d7e2568396c9c538ad598b34cd39297295fc2d4aff))
(br 96
(k 7 12 0x156679e461a7421642cb27d87927da6a7678a7936a710b524b242c9b3cafd56850d34f93a15aab0b75f89d69ca64a10b17e25aad292654fb4d4ecf14e7d84fa9d7eb70d32dd4e2b56611653c2cb2966b75faad0a690349945b93659538a4a9c29c77b490b26653ade5a690950c29f998b712367a7c95539e57e07b30e72b71fa1dd6e6914f1175f6b9fe5951d679e5f6a5)
(br 91
(br 52
(k 6 11 0x1fe9394d66194b3236a3a9e569274fe469553aac929ae5995a09f3295b273dd4ed30ee4a895378651d44ea55161eea56188b2b45929296a554ebf0fe5f8a5a78a5495ee2732b4cdfefb)
(k 7 11 0x5f8fb329e4850999bcc35f9f6950cb35d76b50a7699f656d6a216ab1162554ebf34c3d8bf35d3e35cbf85ad65214f4da2ca713e0cad75f94e42c6ba7d36b517e2ad23539f6953c9d429d7e3dd2d7d8a714e3fd66ab0ab539666589f2adaf2d1966bc8c3f8de5a8ab53afc3f8b37b9337fbecf2a5))
(k 7 10 0xb51513dd2d34afc6984fad4d37b826d3eb56b81361eda6d73aad45aa164b41ecf3333fa957ef30f234a8e4b889a3eb31367eafdee2fc27cea9b42c4fcead36b81a50a1e4694788725ca72983dcc27d9a55ab32fdfeab0ad559a62730b3f4d31494b4d229653275f84b94f4342c4a65b2734dfe166ab2d4fb34c3cd4a2d5fa69afdeec3))))))
(br 129
(br 103
(br 92
(k 7 11 0x49a8427d061dc3db5c931e66ba7d4228313559f435d4255893aac9f282a2add7e8b11e3f5265087eaae8e1ecb16b89322c955bbec42cee2fc7ea8a16e5a8f938b083ac64f679a7daeb508b428a108f3c87941a7c5ba2c8a2169f16e7da5a8b2c892a8b19232fd1299ea8a92c2cdaa7)
(br 148
(k 6 10 0xb72d4286ab4294a4ab04a49162c8b5464dab10b5254479563285a8429582589252ecb15093d14b1923285a8496a7a8cac56ad70b74a94a928fd2dd6a21453a949560830e8b2742d42bf)
(k 7 12 0xfb186205463f53ebf102b50d75aac44790f11f195390f465ae2fc85842afe4e7924e0de58cfc30cde58c9e328f50d14464ee1e4b516e93c648c96b1316e4aa32fb56897a842551e2c982494a521438a5543270de24495459f6b75f85bc8d2529ea1c9c5b8da2dca7a870b4a9e47e8a3a7f235b82c56a7193d2427c4894258a2c59216389b456a567e12a7193c654eab)))
(br 91
(br 92
(k 7 11 0x1250eaa715fae92a22a92b2c4fb5e4613b250b3aea9e1e8d22683941598214eea0a32b341d16246879654eab0591a48d11a9d28210298d15152566675458452461d65a5953afc515250af2d878595024acb45691a2b4ea40d165efb)
(br 88
(k 6 9 0xd71452cc6423d96599ae32cb36182ca3d2953c3c4552d22a96a061e14a815265efb25222d291ae45d251e35d02b5)
(br 96
(k 6 8 0x1294a88f8cb5c6183aa548f53c3c4ebec83a1e2c82c9d566ab0a5254ab998ab7d86914a4accc87bed254e855885296a6592554ebf)
(k 7 11 0x87b5c87bec35cfb1fcf2bf045afcd204d90c8b3aad63217e7d9d4494c3879f65aa04f28f0bfa48bf43c43e2b493c85fc1d0f256329d0b589a0e7d88c919838a1d4d0b87a554e3ec4ccde7d893a7f2353a5440a924a8b28b5f8bf41c4a9e47da834946566ab21e12a755f8969d491a1e6525a95538bf618bf29c43cbf59b0d4a13f83c645767a234654667f0f92845a924aa9c98afca49024ab5d6b29))))
(br 97
(k 7 10 0xb324ecb24a2868a1e529858a514a9f07327d4260a5632a711e55a5201654ea14e88f0e2a73cd161e2ad0f166183292ad429f14528a4acee1e8f8cc1c3f90b8784a8a54949599c660e274358fe8f13a87166ab4a64e0874794994c9c1e48f4a64e1648f8cc1c12b198392511e23cde43d164e9d0cb4f8a34aa9d42bf)
(k 6 11 0x94a32a714a0de53c3e8a2043c8813da7d6ad70b35589f5a8204f25cc94b55f85897323093cb4a11e53e10b3ca7d6249d235cad43093f1e56a5c88152afdaef3))))
(br 89
(br 164
(br 88
(k 7 12 0x854547ba4ef51153d4f226cf53794e3d5272dd870f0a54542165e879fe8a9e56efb09e9e50aa284fa1e798a8569e44747da673d3ca149985341cad3cc55fed311b7f894ad632c8f238471d54eff30e8a3fc30e8a8d8c33edff3907d9656e05396f2921eeb3d187457f9e54a30deb19)
(br 97
(k 6 11 0x43cfb21e7fa5e7ea3b190bf3ed0f3cc542fcfb16f0f3c8539fe83252bf14eab8ca948c840bddfab53048782955abf10e3189d8ac3e4e2545f8ff53a963211f27d02f72fdfaa1)
(k 7 11 0x3048e8f2a08ad50c540bac18c88150a14508ae9f6698ca547d83cd04fb508a711b9ebec32d4ea18ca944a5ee1aeb52ae82f30d30535290a7aaac2fcab529e682254f51334a88b29dea750ab99a96321a43de323ca5515115879197fa95f60a742a1e215f67909527d2f99897bddf71921e7d9a582b7)))
(br 149
(br 91
(br 92
(k 6 8 0xf54948388511a957f8f5494979fe958ca5c0a2792364a2728d53c3c23ca7af853d7e0e494a787b4c7e93987895495fefb)
(k 7 12 0x8f41cff2524587f61afc1e43c91b299285924d861647953c3c8da1e7f91b4bcff9cbec2c8f54095f24b0f94b4c3d6be57e1e14e857f87fc94f5294b246cff12e9f4ac643a8bf13ad313a7fbed0a2fcfb4a84d9e69546b041ea978c87ab0ca78782c9030f27a206729dbfdf621f5310285455a6b1))
(k 7 10 0xa72fcb53ec9295a14f252c92b1913e438cb2145953a844650e43cfb464ea4648ca9cfb52ac4494977f89f5a840ad57ef31fa256328387f14aa709f4e83cd4d1f2714e398970c14fa9d3a183253d51f19879194a440c54b529434a549493aa15f8a5254633cc20c9796a1f4312d79c9c29d279294d4ac65fec3))
(br 91
(br 105
(k 6 10 0xb908b99964a0a04465624b5195cd74164b9c28bf2b6822e4234b25ce1481999394a460963192324f51ab9aea14244b9538b9a0bd48c88d9498214e8527483a357325)
(k 7 11 0x10724aff0b21625cd768a2e52a505eb5f15d255726f12aa08b94648c919a9c1e4a3d448972a707f29d72466a72546c3c2c87bccc83a9c7fa0f254886924a8d1d4214ea46a9d720ea5291a5925483c961e234750a5489643a922958c8428755ca0682ab2669292a2547aa2ca9a528cc9522bf))
(br 121
(k 6 8 0x3fc6b9fe92892bdc3a892a050ad7a0aacbf15620eab52ca19484aa7cab12a50a04f2504d727d72b5)
(br 127
(br 88
(k 6 7 0x4b44b4f2ad1a70708555a1e7d84a47942a1da73d27a4753d528790daa7a284714e34d0e175561c4ad23a16bb19)
(br 82
(k 6 11 0x14129cb524b0f3eca18fb1e4cb9e95a83a8423ca72b64a0c28743c832acfb24aa72c92a214539b4950d61cc55a14cb539654319)
(k 7 13 0x5ca3cc12b43491a592042c9d45688123572b5252349073dca78c9196088d5c8a114153ae43b849d752593a0e0adada3dee4f42e51b2553c64da1a7330469dd07698f78cc94fb10750e5a7d95d3ed258ca9cb221c938d37ba3c770fe69c1d028514e4795a29e0e23c8741cf729e3295)))
(k 4 6 0x214a52baf541c47e3234c69ae4ab839eaa7))))))
(br 79
(br 92
(k 6 9 0x8d3f57ef3246196839e67d4b92529e1e0b2751aca75fadc3cd424b897418bf0977ac65163049b1eb19538f32ba3ac656acf)
(br 80
(k 6 12 0x3f56abf087938232a743a3e1e839e621ea78d91f41d0f94b0c24a618aec8d1330d4e8f8c8b53d5256992d2fc9b4644656ad38db3c49596266633cd7e18cf361852a9cb50b325176948a7a6b0e32ff)
(br 88
(k 5 6 0xcb20cd315a659a68b2d4499194187533d6a4a5a6a7)
(k 7 11 0x21e8c96ab712346424cfa61c3c47a1ed35bb2c679230758cad42d4e649c3c87b4d6e2dc8ca34d361a9c518cf6988f9a6b5799272dcd3618b733cc39787e96e69a9c7eb0c69c94d20d347b3c5a94ac30a6b0d4a598c879cccb516ea71467e96ec34aafc3fcf35f85fbfe4a34c4299ebf458bf01d4b2735f83a965a6b72365fa3269b3d4e10719049a9c8f3c89d41c3c3d53a56b4d86c1))))
(br 103
(k 6 11 0x3ec7dadc46e321464794b1953b0c459f628d4e46586bf2d44182dcc353bfdf62957ec12322fe365945f9a4539f65ac75fe46c4752d7fc9c4752d7fa371961a84458a19284987524d36b77d96ab9)
(k 7 11 0xa70fb29dfebf13a838972b5fe10f3fdf64b9a4c111b1fb298f88787939465297fa854e49c29cd3193f48ca4e4a5fa11e634653aa15fb0c26ca330d4e4b96a46c6194f0f10a53bfdf644cf31f653a8cb09e62c8d2c35f8fb1161fc9d7d94ebf609073fd1924b230a33ec3c99afc5188f498b218d0a1270f4dbed72b7))))))))
(br 121
(br 88
(br 90
(br 107
(k 7 10 0xcb3d44299611ecb5491f21669a153f0d11f18a54a5acf51851b3d6e1e44a61a8aa3aa9478206eb2752c4da4f231232dc7a97652136792163b3f29224e85976532d4fc0c7a92d4b90b2a53e07135c9c40b147a92365aa51ec7)
(k 7 11 0x1296796f032a494b1c103074784d91f035b847a8447c0c47aa59e25683a843fd06930ba4ae464e5294084acf540ca4a494989840cae3a869e52623a792576540c94bd5528f63b1434dfe10252d52f7478ff11f0321a4990d24dfe24e5b48d1ea95b850a1c48ee2979fe2254a8b0c52a515435fe932268e9294cc4396f2b7b8449531d938552a48ea065e4753d1532f2072791a3d8ecb))
(br 97
(k 7 10 0xcf11ec70cf3dc69c7e1a33cb781847a84f163ab41fe8f11f1f8682acf183a6e8f81b142dde2cb0e20ff4711eb705716ceaff449072ddea1fec725d4223ef726e7a9153d65ec71421fcc596bfd564dc8f08f93b1d0714a62bfde2b3)
(br 69
(br 105
(k 6 8 0x7fa5cb727c8f91f869e42161a7f96e21442c7c9b67ae44ac1761a9b67b147b8892b53e47515484958ad7fc356ecb)
(br 120
(k 7 11 0x12e8d1fd66ff1034d91e6594959a0e41ccb23ab37fadc428283374dc358acf08988f5bd250a5c8479fe85598a7a954244d0725683ca50d21a53e2683cb58a0ad9396e4ad2349dfa75121b2a5aa2a3a5b9277ea1448e2686b1596c7)
(br 85
(k 5 7 0x25aff23e6293d2b5ff4120e3d55a14f2fc4d07628ff0859e95a7ad0566c7)
(k 7 11 0x136cf16ecb1fe3d52d478b96781ff0d3ccb442ae58e4bd1f0ad3c91f44bfc8f9ff5d59a5c10e3fd05ee1fd157f8a0bfcf76587a98b230c586cdd9e14b3d33ca4ad23ca732720f0b15a24c811a69e23ccf95a0ec525e6786788121b5947b165649d0b3f47e85d56b1489bd6833708ea2a8f22b139388aa0c8f7e87f3f48ac9d961fccf2b41a4fe23d9f2b62c8d8ea1))))
(br 160
(k 7 12 0x4542859e3c5af0304dc8d9e659e2558cb6988528af113969c35ae9f1157f9ae21aa4a6c3dd1e2150e3fbfc8a90a7ab5d563144398b1b35de2b31125c92d3f4f53c886a15159c8c515a62c4c316529cacc7aa1662b5d563f50d17259c2c12d95c4d26c578b1c35d5623ed732da6a9)
(k 7 10 0x27eab6b96ea920e3c4d36ba7c14262c1cd7559e2c71965b8a911f030f1a29ea9f6b87aa858f29047b3ca4b5e0649d0735cab3c4659aed34f8d72ac6b96ed3548932469f15a629aeab18a918c594bc58f4f)))))
(br 82
(br 90
(br 148
(k 7 11 0xbf2cc8688f8188f16f0d31d9631c1ac83859fb0d5f83596566911ae2dcbf102d78190b149aab2c859fad76383f502d72167eafc7ea16c70b22a881469868f59a245258e8186bc0c5facc3dd7e6ba7d361035fc36161ee59afc23e06d721a4de92c77ea844793f19e4f91f036b93f40d7e12e112c735c95a1af7478f75fd2c5b98e6bc8d96a9)
(br 172
(k 7 9 0x21a63b2c86afc8189cafccf869271ae5fc2d8ea109f598c76587ec0d7e1af0310b5f99f0d0d72fe16c7509e41fa816b847516d78692f23c979fa0ce8185afc97a16d75988f0fd8ea1737216bf142a4a06d709fbf5278eb2d8e89)
(k 7 10 0x17e6b98e67a845f90d2045f9ae63d2542791666392531c6397e6bc0d022fc8190ad7868d71ae811aeb331e928907186a560659fb5ca4a8a2067ebf819262dcd731c5f8c74b89fb1cd712635c9cf747d2c3dcbf4788963d5596a9)))
(br 97
(br 95
(br 84
(k 5 8 0x4ac4ce0e4de4b032ab211fe7b8f74cc4e92e3bcbeaa216779bc747b91b274f7aa87740e6f29)
(k 7 12 0x86903928f17ea44629faa112f1972b40cce4a5ee435039b91b3dc948c59b99c7325d42590316931b18b1f95a062dd399090d24286da440d0d62a843f642f1ac91b4850d21ac521a41e430b1ee78bf6526923a8da3e23efd2dc50a543b942b39588f9dd3741c9bade06790599fea220e6726f030679bc36162ab2112196a92b325b0d1299bc0d6e89))
(k 6 10 0x59c7d03040e0ec547862c359e42d8ea10b36392e18aff033cad8acf31c9589f33e9244c744367260ca5432d0c74490d629490fe1fe4ec713f0723690949486528ebfd66f1))
(br 146
(br 120
(k 6 11 0x1376396e31d6631d7e890ff1af1f0811e46962889b6c1c7fa0f2b5984cc22cfe0ea16385bafcd71af1f16e4fd4562c1e0729)
(br 95
(br 84
(k 7 13 0x10b2174b11b9fd54aa8796287f3def643616691515163a908629a429c7428e6991ca67f1f02367e97d4696aa89d0aacce0e97a7f5351483a5ec74de9a23429994794fe530320e7b8c79186b1293298430a26aacb)
(br 68
(k 6 8 0x23e9bc84c716e63a3e9bc0c86ca490a9640e6e94c1c42d8e16e9ba060641c599433790899ca48f90b9bc761a6f)
(k 7 10 0x3148d2068d8c59f886cccc2a12164688eadd0b316d2968869214361640c4ac7b9bc358b590f786a1640d8b29509a43146b81a1a196c721623f0b5463aacc343f8d6434c76290b314fd948c51fc6bacc0ca640c35a050d1fc1ae52fd20e47463a6f594a606061ac93394cde1b0b12926f598688763b154279)))
(k 7 11 0xc735c24ca6b30ff599ae8fa06a9067c35035d92f089939fa62c750b638869fcd71074752b3f8dec72a293927544feff59a8435cc74acb45b8cb33cb735e1a35e06284d70c550b2d8e11d8698e81b5c3fd6e63b2d5323)))
(br 153
(br 95
(k 7 12 0x16e8920e6ba7c4489f1ef5318a7794c343f4d2454f221a789dcb735e3a1af1d456b21fa85cdd0794c0c26f2940e1623a6923a7962b1c47515aa955819964a51d10d94a3b370698e85d0cac194d54ee4851f242cb15594c0d1aa91235552d1e4629a69219681c55522071522b21ac903434a9242a2aaab72064de1b0b20686bf65261)
(k 7 11 0x23d5678883c0d8ab71561e5e222a96c1c8f50847a8441e5286bc58ac716e16e976388f31e46cb094b065a10d4fb0481adcc79191d4348ea1a9f079818194d244c850d47516b77890d23ea9115628c596b1d56d7))
(k 5 6 0x62adc6799627d8ea1094c352d6baac8696e435ae4358ef1)))))
(br 142
(br 97
(br 64
(k 7 12 0x699dc5aa0f0316a69c7c54b144491f40c38aa55625c9f08f63c0d6a3fde2b31522590b34d4618a86c7cb62b4950fe4aa24c525e3dd45524c59b8f74dcd38faa4ee47c5b98b0781afc4f98e2a62a27c4191ec75a88fbdcc70ce9f11235bfd6645469ad44aa7485a257e10383a3c81952bf62a843fde21eeb70974e9eea95f85f9eea125c7b96e5faa56acb)
(k 7 10 0x19612ab71ee8fbf57e62a4418349091a496d662cc43a0e5bafe06791035f8b32b56a32c8192abf5ba2428277698cf3fd8a2d5666593720e9b9bca0929504ee65bfc4cdfe7b8d39badd7ea91425ba424a42fcb725a9bbfe42895990723e2252983afc93ade063fcb71420ee5d41cb781afc3dcff16e9d5fb2d528d))
(br 90
(br 64
(k 7 11 0x31418b0754acc2a63ed708fc2cd35f842965665684f4ad59a4c859fabb508bf284818f76989f9ad7ead54a7c3589baa52d1274924e83c0d1e62851913036b851a1451c0d7e21a9711224e7e7f97e1ee9f92334e4e6547aa596b7)
(k 6 10 0x2069f5f96662a1a911ae56856b1c6b92681c356e8919e17e56a7c5fb3c6b97eb78188b65863b145b91f4dd9ead49aa43c9032cd1213f41cb75f88b0ba5bcfdaf0332d528d))
(br 69
(k 7 11 0x78a243fa858e69ab407524da6c554b3c638a941c83b1d8a24415a7f48b1c48a5a2841de921de3ea9a0bdc24cf734840a84ad3f93f4694154bfd6618aa1282174816293f49aa5aeab0cb2a52e12224dfe968a9a0accd75583b91ea908f54b5c23d0710735cfcff11ef754b2da60409134193a7e4b5feb30692264e225fecb0f244b5de2b7)
(br 146
(br 84
(k 6 11 0xbf17ecf1ae41cff5993f47d035faac1273de768f35ccb69869cfccb27f035fadc0779fa0665add7e27ebf18a2fd239fc7c5fc0d568101de7ed3659660ee1de3e50832add973f2465bc0d7e8d)
(k 7 11 0xbf2cc7fadc5f9660b34acfd035b9e42dd9616e4fdfef15986f5f8930bf81adc5f9bcf221a81ab43c56ecb065ade1a2de06bf0a62dd7e2dde2b334a441ee8f8cf9bafe1a2ad662fe062167eafc3dcbf8689b1fc63a06c540aacf22cc34cff67afc42d7e1ee7fcfd668198eab94a8456927598cb0ff59996f15b863a7c86add7e89))
(k 7 11 0x50afc3bb141af1f5fc0c3152244862aac31556bf50b1c1fe93c554244acc8198e65826ceaab5985b91a1af1f4de8a6523f150cb40d6e40c9bbf49a2dc5d19681bf4ca389d57e27e7fa4e1ddef491669fc7c6997e3ab3d8aa91826597634d5a34caaaa4f731c40d1f54b5d7e31c5f8304ee35cc2a986c7d03558bf35ccb1a662826de3031a6a96b8f1152d3659856f33)))))
(br 148
(br 70
(br 129
(k 7 10 0x5aa04c30de2d5022cde29f0b530c61d5e3e30e6e103252d440b0e0ebf1e20c18f9bd7e9184793f2e9ad6ad70b98f8b92d5ae283570a38fb5d7ecf1ae2665a8c561cdd7e49d3790899afc998bf9b9370591a479628571fd673f78c960eb7)
(k 7 11 0xf72dd373c42fd8a7ad041eeab3c4a3902bf8f85bbc60f251263d5074fad43e96a47c8fafc6b91f5f996d3a2828646d719627dae6796b51c50997235fc7d079286bc8c83addeaa90ff1feb5599a62d57e1fb1f17e40c1c8fbfd862d4b93d45f9255c8f55aa545faa59e1ee9bc4d075bcac2cdfe41d6e47d9e2fc5fbd66625aff11f5492d47ca14aafccb17e34e0e5bbd58721))
(br 64
(br 97
(k 7 9 0x47b1ccf206559fe0cf2b2a59e5bb14508f55a87aad4c5478f15bacc20eb7788a925d6acb21a207373383de1ab516653e1a2070b9ba556e4847ba6e8f8a15ac35a63dc268cb4526ef529b255491f4ac9ba3f031fe8f89692496943399bc358abf)
(br 90
(k 7 11 0x10320e63b1449a7a7a8c542e0eb31ead704bb2c51b5c43546bf2b8d72fe16b70fd8690b5f9ae206d75190324a9685d257392290d3db141ee1ad318f0b5084dd2731d8a8f206d712550a06bf54b3c40d2b678a140d8e8380bb0b32a0f0327aa16b8ff4ad0759865284b706b50a3e4fe0696c2c19e9535e1ad35f85d4f2a1216b9216679a62dcd35f9672d1036797e6bc8dea9f)
(br 146
(k 7 11 0x10d0c735d7242cbb272c508b26d8aa967a8442d8e8386bd049f2830d8f9ea31d0781aac4e87b9fc9d14232a7c50b3d523d48fc349bc0e164fc9fc7d0311b19d42cf6289f174cb3d442e6f035bafc13f070ba4fc7d66638d718b070c5a98a69673f4fade06f1)
(k 7 10 0x81aac81a5ab705bcf5662dd7e21abf99869ae516850b9558b3788cb2e5a6113a0adcd309d2545ca14df0b09a32aa57f4518e17e2858eab9984fafc63aac5f9034fe16b7a0bd422d4234cbf5488b2fd6e16e5fa0f031fe6bc3459a1a08aa163d048198e7d10d6b8a163a2d56c5))))
(br 97
(k 6 11 0xa9152cb1fe5b8ff2dd121fec155907224a95aacc13e86b4c12b2d5993986adc59a067ba3efd2064b566c5488a313ed31034aa4286add1220ea310d3b9ea519974723e86bfc7ba0e1a70d9badd52bf)
(br 91
(k 7 12 0xb92a49512a548a921a549dcc740e16196f134c41eaabf4f8912244e5730d19632c2266f035faa6826f0b327d22549033d5231535516660cb435d5341559f41eb4f0fe479fe691722cd534127ea7c2d5641c86b2c86b5da635cc578a2c85a1a63843522d74f8cb2fd52b5)
(k 7 11 0x2ccf11aed3065548305ae63c2cfd34c28e82a937afc40d0d17e83acc2e9037eb5d2241c8326c81afd5218e931525d5cad431d2a0f563b5c858957eafc3d6821ae9b41d6ab3488bf2cd825052109b3143bb4e3f0d40d721ae5997f41136599ae9329e0c59cc36821ae4fcfd0d5ac7c4cd7f033d552ab)))))
(k 7 11 0xb7142bf05b5aa4a2ddeab90ab8f9472269324a7aa05ae2848951c92a057e7f8814947897f1b089969eb135b8892e45aa0447d02bf2725c92d8fbfc89ade56b308a8bf35d6a8940840b5ccf22ab75cc0c32cbf7e8a132c599966b99e196455fc7e4a1a65fc7c32d7efd143259585f9236b96f250b75f845ad4bf6bc5606a9)))))
(br 103
(br 142
(br 84
(br 91
(br 129
(k 6 11 0x91a9cab13b3989f89891f3f7e9bc246657ea2e8225e939739f90c9f9be4abf0b11df1948d4e5693f2828b6b89f9cc8b5fad43c9262870d4589322cc72ae8e2fcad2ae5efb)
(k 7 11 0x4964656bbc1950da088f3bd0d92afc45b5c568ab919a6fb2462aa86a8c735f9f623d434acfb435a6a7156116539cc53c4d7e50d135a88f31cab18d137d84596b371165a9f74716a92cfd5711ead21a90875a4a8e46eae9fa9da67716a7d86986932bec7dad55a07f32aaefb6b8aba36468fd2beb9aa71b55ccafb2d493a3623d0d9591b7db4d4e93))
(br 86
(k 6 9 0x23ebf34c69b0c4490e47d2e31d36fb07718f034392eb51a64bd1b7d93f4bca0c6d6a9311f4992e24da65f88d8f651a3ebf12e4891e46c8f49b4d4e1ec9123c97079919fe872361dc8f60a4df669)
(br 96
(k 6 10 0xbf0d746a5448d42c502aa868d91ec550a9cc313751c1de6e5fbfc5fc8d422aa8cafd4a28503206d746c9415675072aba9423d7e24d8a693b8479dca124dee26caba4dae18a932c47f9d54efb)
(br 126
(k 7 10 0xfb30cb51f69b1260eab131e461d503236c331df61dc91a5263c0c4a8ca935aa9c23cee23e06d709391919494c32764fd27415587711b4999440e8e499edf60b145c0c4b9167724d6ac526e97a3622c6f348fb30cba52834a8e3e2ac45a8c938fb5064652a3e06bf)
(k 7 10 0x2fc2968218ea57d8a55a9dc2fe46469232d4fb2ea8431d4e7d96a930a7499035f89348cd32ac26e6f47e46bf3492312377a7f1f18a9316a5597f0352c94509032857e2fc62a4ca15a8a714e4dcdebf0b562862b4cb553a4c4ad4e1bd7e30d1aa18d84dd26a735c958d377a8435d42bf0d7498d72fe06a52325592b6983da9c8fa2c48e7e77a066f5f9a64aa3)))))
(br 88
(br 69
(k 7 11 0x60d23aebf47889b2149188951bbe36a1071348a3508434f27121677a250a1a42d512851f7035b869a1434d0a52bed820692cbbd211128cc0dfaa70d252503292ef434f2061cdd427dc6c2156a1e5f6b7306564d84794e5bc0e32c5)
(k 7 13 0x35c608ab3c5197ea9ca4a1a8d9fa2dd0d1ee8f46df61a6ad285863148f236a15a82854e5aa8c53bf47ea363ca32215a661825d4359465f6ad368a1464f134c26dfa5bbec23dfac314e5b94640c8da851eb52cbbc508ab34c55886a15a71b0ea42b04919a6908ad81bf54e9f05091eb51fa5bbed8a0f2428819e63247d0344bf54e25a971fa62aac5588f50b0c8f8f23f5128cbed5ac7))
(br 96
(br 125
(k 6 9 0x7724c1e526a71428d2928c88faae7bc651ea511214e509a43fd4e50a25172114346cf2085538775091b55d4b4934c345688cbc4aba3d4a3c478c7d4e2dd1f14a5095a62d1d5703)
(k 7 11 0x9162836bc4eb030ab292a1a56d342889232ad3aa7c69a544f9566b94e2aa435a6a705b9a57eab2850a2fca72352a11a5388d5590d509a51962a2c11ea18c91a08f34b4c1b45952c6453bc53e14269ca61a2dca516e52eb26908d44c8c348b794bc45f9ae1652752c6607250779ba568f9030f28ca954ec3))
(br 80
(br 86
(k 5 7 0x4348189347dde0feab63bec44a3250d031764dbbc43521a1b1df65250d52c47b1d86a5)
(k 7 11 0x176951593fd76ef08958eb291c0c629de43512186c73bc9fc0e32a510323e37bbd765f9a43bd8624703232448895d97eef2325d837a469508b37c357e6992a8c30cd35f85f9a45f986a54a8538857dafc4dd4ac3908a3146bf0e2928bf2ad0aa58694916469cac77055d3f46a9c494d26f51afc49ad5de16a61a9455a158f1b))
(br 68
(br 86
(k 6 8 0xc725c2832586886a3ea561afc5ba061d436c7c9092131a15de1de511e47fc652a254752958efb2368188521a7fc7dde25e81c8cff2dd8eb5)
(br 90
(k 6 9 0x2143bd0aa7045c354eb7206215dea31de63bf43f4a3818a728c24d6e7ea55de8d18e496063f4979fa21636ef1fac7a482fcd742c6c2dcee2dd1649a0627f035fc961aa5)
(k 7 11 0x8da9c234c351878c9426eef31df6fd52aec12381bf54e35c851aefd5052521a428ef40dfa2364aa7206c35187dbf428e1b2552afc4b83f4d2955f85fa968210337a94970934aa34bf9282352a930d745a06a57d8851dc5289314a797d8755fa2c3f4d2146695f893468bf2364a2149b2068b116468f2937da554eb7)))
(br 72
(br 86
(k 5 8 0x3bd0331c819f631d86791a63bc559a69531d4e2ba9092aef40c8191facb1df669)
(br 83
(k 7 10 0xef40c4660634a3c5592a073778ef51afc126a4a15de63b14d31b0d24a49517e6908f9dc65de1274fe32ab13f5f93f8cbc45a8c58c9570ce51cfd7f2981bf42c8d21ccb09431573f51cb28b8190308b1907d86523e4761459a428c73818a311b5f9ccd25977828c8b919a52ab7)
(k 7 9 0x52aec929f6b72d4494fb5ba6c4651e22c4dbed6e5ab1430d4a494c34f8fd30c294b797bee4214a2d50afd2dc9291661a8dde2944fd5627e8f1276199d4afd067618fd4955745a8c558348b2b99f6ab45ade06bf)))
(k 5 7 0xb71fa3f503234695bbec206bf1f6957e87da556ea5)))))))
(br 148
(br 82
(br 96
(br 97
(k 5 8 0x358ce3b87719d16435064651ea10ee4348ca853e29286a0c41a85de1e52aa7)
(k 7 13 0x12b48450c3462942ef23278b5c47d7e464c595842aaabf2861a15735afc43c85afd1935b5e0627f03207190da4abc44190a43606bf28691a0641a85df2518a508b712648522c52162168323d8a6d818a4c6450c850d45854d233c8d3491b44890a4dafc465623c52334a168324641a85de1e2730f2a191e8312621a7911e6941a853e28426d3e465433150da99422369f499e52aa7))
(br 126
(k 7 10 0x2fc5254ec71863c54f2106bad66e5f8a72fe470d047a4e329189318b231ae5898af12fe36ef0895385597e5aaa67e1e2a730e422d4a716a29cb59fc8e1a29cc377c7c465de2d5232c48fbc45aa2447855cfe8619e3f1953889112f10833290d42d12b56b853a24778d64351254cfc1ad6a47d4e619e57f03)
(br 91
(k 6 10 0x31cef2a42fe730d12e7887707977cb50362890a1aab3c5036ba2c86a0640d7eb517e43478bbe763bc9fb5c2067ebf81c94789561dd2a1cc8b2c61a1cc42c8dde1122c9cc4964655a2e06a7)
(k 7 12 0x5593e77850aad8ea71debf18e15691b15160d2c531d4e31ca95a8bf534c7485860bf54cfc12a61a84a98ccac8f9ee2d462a867f0d0a162986ef06bafd8a7785f94e6bcfe330392a3c92962618ef08345ac430e3655aa58a152b509596a362a672c325686a163bd0d4290d8f8c581c957e2d4498bf8f845c7e1a77854c64bf81c95aea3))))
(br 88
(br 122
(k 6 9 0x107033bd212424d8f1779ae8118e3bd03408fa23c9b4594e5aadc5391f29e060fb19778c30f18fa9e42fd)
(br 98
(k 7 11 0xff54c6448d8f2d1de2d5232ad8e8510d458d3435de1f46940d52a31de63a1a22cc7968a781adc1a6a95386928e86a5a5bd3c2acd334886974f2a745b0434e1a34dde14f0d0a7c8d4ec71e229da6ef428a734c54853b4cf14589729d8f4f18f190f190a1a9b8f80bb4353c6606fd)
(k 7 13 0xa708f8d386b054e9f08fa9d82ef1522a54d518a75b9212a4789a6ef60d1445a3631c69bbc7d1fa5ba2d72236608fd46cc19191b69bbc859a6524fd91a060fd2dde250a26421fa5bb4e1a8b1de2250d698ef34e36225fa9f156918f17eb1d4e850c78d9035b90d0b22ea3f037e90d40daeb5)))
(br 70
(br 129
(k 7 11 0x29ca90a9538d729ca98ccfc62889c9d7e2fca735c232bf7a90f3f92a8c19cef464b55c83d63e8cae41135d8fad54e146b56b925146549bc9fc8d7efd1de112591ea956b88b5f8bf558d71aeb51de4fdaf255483151721156518b93c51659087a8d129521e2468b29b3f2baa54eb711f629861238f9de21c6f5fd5c465262fc9f28cabaa646d706f4a8d754ade4ac1)
(br 119
(br 91
(k 6 8 0x2fc49bc49687aa8ca778c2c5489392854a6e934a9eb1924a4a98a42921498852543297ea7b165a20495485eb23)
(k 7 10 0x46542bb2a449849a15a612334d4e855c853ae469a857f1b08b5c8c30f5918f569ae54e30cbf54bf48c8f196869a5a9528453bd5862145386729e4aa1142f55f896afcf51ea5fa858aa304aa854627ca12a44a86962a8d1612334d7ea10950de6d50a8c28646285465faa64a0329bcffa28f192a8586c1))
(br 144
(k 6 9 0x3063eb908faad825187aa6d6ec52aa7a9420cea38f850a8cb73058abf1467e9ea28d8ac305fa84f54a94517e951235ca1448d16c58d8315728b1459daa56e246b93d5faa7)
(k 7 11 0x5397e47daf4528a7ead42e4b7538a15f90f127236b92334c1a57ea31a634d235f849c8daec18fc94428855a8952045faa42fcc55190b1b2dc3c51945986c1a28a934cc50a369a8428552284c5879e31b047a9cc54993f46c919fec111e5fbdd4319928f71234a902a32ddeb2b))))
(br 91
(k 6 10 0x21481bd44db144d92d77881bd4c5559f423c9b429ea1aeab62a2c7790d40c9b35cc5558f531445c0d7e1654abbd0378c9443451c0d7e11651c0daeb5)
(br 81
(k 6 8 0x1254ab5c6ba4aa10929eaa177b0c5490a3bd1b272d34a8c37a90b1ea50bbe4abf10b34c46d3949542a95f8fd2a5aeb5)
(k 7 12 0x34d42bf116558639df2d49536b918e44d2b6297eb5050c8c77cb4d35c97e4b491a2d8a156c561869cac5498ac75a85597e1574310da089f50c8d729b1561b491b1d4247d03174d75a88fc8d7ea925663a467893f8f84dd425acfe1a81b14ef92a3c26c8fb4d7254892ae44d92530e3e9bb14a0b5d5609348e1a81a3c86a071f0559867725e61a3e3ec521a81b5d6afd))))))
(br 88
(br 127
(k 7 10 0x15a7916a4ad1fa0ce42dd72594b2c6c5bc354e8b0b5478a314660c7d4ea91f62ad235396e30c4663e2ac85a361a6869796a9c4e51b50a3e464b73165afb56b1c47d27868a18a9231454663e5152b46542a312e455f63ecc3509a6ad9c9191a70d60842a5c5250a50c8ca09414294550a8c3390e4bb4e36ef)
(br 133
(br 160
(k 6 10 0x29c156ad8982952ead1eafd53b1c56893bf54e6bc0c96881bf646284284d31173b9ba9cd78d852a9cd30c59ca8c3c8c79cab63f0d145409e29c9192732356881c8d6e4ec51c7c514c551a8636ef)
(k 7 13 0x3d63291bbc6bc0c418a12e5de25cb74da2c2b5dec308cc7d160b778c660646427ef591bc5de24648de2fd2b58e28a63c7d0354a9c25d374190d284f54d87ac8d19097c65eaf1778831375098256bbd86106c52725bbbcd75a8d30fd8fa2c918ad6989bcec5186996a8926dfb1f45c3448c90a7af17ec0c0f591adcc1788a38dbbc22c29a14f5225fa56b1d4f59))
(br 160
(br 126
(k 5 9 0x10d18aef014eaea786a145763278902f51f608a5598f191b4a94354f03)
(k 7 12 0x434ef18f2d18a26dde86a846284b91e539aec534e1a14f539733d77a14314d7869373c49e9431b4e5de14e34d8a6940d52a310a11e3c54e8545a0621a8540c2e62af577842b158e4351540cd754adc81869d95150ab3cbd48c93669a9d3e2ac8c98a830a147b0c8da865b91947bec8c87962a9d8e43411ec350c5440a7e3cbd5dead))
(br 166
(br 125
(k 6 8 0x1fa9729cb70973490a50bbc5696e478b70c596ab4d229c2de5ab90c596ab50a2ac8ca3cad50b1c6095a3f5194796f03)
(br 97
(k 5 6 0xa90a953c0c4655ac71465395a0f2f51a51e28d42ef)
(k 7 15 0x4648c9af031464dbbc3c51ec72a41fa9731c8cadd8a314850d27a90afd1de4dadd7223e207197eb144fcfd8cbd6ba8b0d33f53e1a55281842bf4ad638272fd4c4a6791728d2849b14278a8c42b4c7898e837788c9a4a140c2b632699fa9f2425c88528636ef25a8d88540d197eb1c25cd281aa69e194ad1728518e207197eb148c9197e91945bd6baa7)))
(br 178
(br 156
(k 6 8 0x852854f21062ab54ec723e429425abbc22c50b1cef428c79683c5de63c7dfb5d0b723d5223c62ab445add8e27e23d16fd0ad50c55defb)
(br 126
(k 5 8 0x43486853ae5de853d410a5a91b4f53c0c11e42ae69e618f508da7c0d4e40c53a15f721)
(k 7 12 0x31490a847d18a77952b518a285dec314e508779524b58a6918a4844498a4dd24baa1478c518ac71ae29d8a69c342254e5c869a9cb99ebbd0b1b0a95390318e31d732d3d4ba0f244b5c104d244a9c29d16b942adca492d25a691df1b5390331cef619214f450d8f2d7dab455a7a968fb46e4229413f78a247953a1422cf2c5868c54f552c1)))
(k 7 11 0xb722b1b10d4858afd15a10b0d8d827dea81c84348c727d0a81c35faa718a23e3631d5a2b4a72067abbdfac311540d6e8d91f3bd2110b0d18b037ebec22cad08f50c6c81a32fd628ef0f17ea9c0a73abc5fa8b7ad749e90d4288abbd1b4e5461eac510345a9d6e4642161a0a644c345981a9dfab5))))))
(br 82
(br 127
(k 7 11 0xb7164691f661ce4305422a3253486961c64608c1508c118261a84b22fca32b47dadc53a2cd321055a32a70f2186a18cbed5ac70a13044b6368a9a460b0e9208330d5aa112330d42c18cbbc498c38c98a3151f30d7ea916e47c55a9c44a32fb5691517e509e31b11546d5a5256e7924a4f6368917e56a4a4494319778c510b9cab41072d5685697e5715a8392885ab4b79ca261a09faae4a8f11f51afd5341)
(br 133
(br 160
(k 6 8 0x314ad15aa102864a8940bbc2fc5bb5d03031423f4ad2dcf21fb2347c5fc947794e5f9af1b44c3423ec521a8fa06bf5190335d6ea9)
(k 7 11 0x12d2044dd1f53834a9c8fb0e43392422b4ee244c181877a42c1508bf242ad0a74aadcd3190b76b8a362903146c35faa42854e2b4b58f8952373d0ee2fcc146cd250c95de18f234642fd022fca7558a763c96060f17ea9c608f12fdfac30ab29cc1a591228503878ef40e33259091f40cd723e7e867928a38dafc30d5aa11865387e96ea73cbc61b59))
(br 160
(br 84
(k 5 7 0xc52fc6b91b2ad8a47d035fa8c10d37c0d7eb711f0d7929fb035f86f24c4353f92c7d8a8f)
(k 7 11 0x23eef31c7ec0c6395aa115a46c63adc7798eada485bb1477afc7798ead408ef24b0d31c868c37788f63ab542690c73bd421de3ee0686a9cbf315fa29c9b14e42bbcc740d6e102ef31ca1c355a790509f6c78d8ad15aef2de5a4b4819df253f5023bc6bc6ca191b77ab43c4d281adc498fe29cbf348832cea7a9cbf81bf61a89))
(br 172
(br 146
(k 6 8 0x4aa3c50a042326d31542c709bc6d4252d3731e3eef1374782d5fa8344c3422a8f9e8a755a1a2258f03)
(k 7 13 0x3044796e60b143f4f244877ab4c10f145adc90bf4d22b4b7306a61de81adc24dde81bf51a27ac14fa9c8da2a8690343481afdfab5236206b70a163ab62a0b74552134c6e1a4ec34c348f926ef0d2c714f90a3229e7b037ebec8698e23e81afd4622aef43423d42c7568ef6090d3bc7d9de9347c5393d5fc0dfac3))
(k 7 12 0x508d29515a5ba043058a304a98ef4f9e4628c17788b5b9a54e31c22cc73c4d2b71033bcb206547bbcd2c17d8c5182ef61d242b58e1032b31d8628434a5430d422b4d2c77dce415678b0606244c149925236c313e61ab4c15084a93e29cb735e0629d8e9123631d5aa134c6440c9326c77a06d72fc1a632c59282366951afd86a9)))))
(k 7 11 0x1728f28c08185a2519518bf0ab3c646a77e96e2a26d20440add730308f46d8a2848d902a35f9191e4478811b546895a84da056e4b485102b75c8a11420da9353c6c40adc22453a84da28502a37f84b94eb918a2248d9fea1368bf40a8c1e4b9228a326d02b785bbc454fd14281843a6f3f8fc9447e4aff4788d91b859fea735c42e0650afd4614eff1de6babf3b17235cde2fcd785c0d6ea9)))))
(br 127
(br 88
(br 101
(br 148
(br 90
(k 6 8 0x126b727aa2a9c5b9195154f2b1530d093629192dcc5b8893548b7464a907d49b16ba1275b14e1ac7)
(k 7 13 0x2a49f11934d0eb3146499a634e8e43bbc50a32c7062c6c4ad6f0f5998e7790f54885868a2aa4ef31e9e7d0a10ef528ef42a0e32146751de31cb7a7a15e208d5b98f3d4364611941d6655d3941dde869d45b850c9c50a1dde4f61a8569a2c919214345ba32934f9452355210a553143f88562a858e1fc2154319090dad0a62bc495c3d66a7053cad524850d4584ae1e75294c55989cbc478b05dec3))
(br 67
(br 125
(k 7 10 0x13d2b5190f29c8532b5170d292456723c92f1a71b0f3279e8869e55a0eb2d47493c551214993a5e9f91e32b325e2929cd9636273212b29cc9e1a283274e62a25f21112a4c6ca0a92a3a87278ebbcb088d9e67a1e55a4fc48c6d2d448a116ea59c852a2b4124e96c7632c7)
(k 7 12 0xad8ec648c9e22b55d918aec653e57c8ec644298a8ebc566a70a4acc38a4e62b1cef0f29cc35424acef18a77c6d1d78853225a631ca7071699428b8cd04408d39c88ad04890da4092786ce436c65de4348909377ce48f98a50c658eb5))
(br 157
(k 7 10 0x454117278691e22d6efb056c55f62853e3ed66a727277ad4548d34f5de142a725afb86887a9c86a5a8abed661a69f09e8ca8f7dc9c7888b6992d34c8b7dadc112b322df6a790d948c93d4555223c7d9a6b712b879158ca9d660838c9a646cd39ec9cb77784ad1ef7116598e26292b54a9c7d9392a56a69ade1b41)
(br 58
(br 184
(k 6 13 0x1530f0e23ecf12d56e6983ecb59190dde54c6c95c342b64e97c549388b698897896b1d0c52b4f231cb34490d5ccb429d3e16e8b3ec47b0ca75985acfc8388f93cf497c55df19)
(k 7 10 0x1a64ad53390a95aa1e7dcbc4569231e73230c74364648c91a32a7232c32d657591ee34d3e3ed8e1671927ea953c74968ef1f6b32a67249c95cf493a4695c36b246493cf429e1e47d8f2d2570da087dacc164895b98e8b1de3ed668f18e59a9c53a0e69aa63b5f))
(k 6 11 0xb70b55bc344f443e5686d056e2435510da0a3ab2cfc9ca32a513f8cb154eb324286bbc9c941089b8ad65a214c50fb90a24aec663ac7)))))
(br 89
(br 178
(br 125
(k 6 9 0x12d16e96a3e1499dadc90ab62b391274b63b2f2920894395656ce62a15739968ad1d4524f255a167b1b)
(k 7 12 0x10ad30b734d0b2d3c477a569e88918a46cac469a677cf50a0de34cae4bca45092b42a1c6290a9cced4646c4692d215a67d5b877a8462aac5bb4c789a64550d3ca2d5b4121e0f3433c56e31487a252b4f47898a50a8cb71e287956858d8f16088510aa11429fa432d1420de348a72142bc60ea712b6291f83835cacf12529c93944cb56e284ab56982c3))
(br 35
(k 7 11 0x11d45486843a163a8a9e4429152bb57526831918e47b0c969159cbec948fb42861a5cf134c4765efba48a1c3c97a87151a6469f643c74436872996890bc469c351923269c54a7232868698abee76b718a4648cca4aac341e333ab9f71d429494652929294a14525f6c596b0434e529ea2a20549085aac865a2858707)
(br 191
(br 148
(k 5 10 0x41cb73042de1f4516ea508941e92909218592b46907778f143d6e852564b60ec5)
(k 7 11 0xaace53d1073c50f53987451f7152764b495ce50e27229512871494ae5a5267a8522a1bd3b77a7a95a3e361450b635cb6570f07995c340e33d29289968d34f677155b852c3d1b16e779a7450b73165643cd32ae932d12d34e730d12e21d4269c555b410858395a6088941cad0b73051256bec22d6e41d2ed33a84295aa115a60bc429a0ed3038a263656bed0e2928520e56b15571d))
(br 160
(k 7 11 0x4ac959131d2561b6334514e77cf4276a4a154e1c46f18a792a5264652b8f9192adee8f28a62837a9c970d38ca1d0a11b15652a721d42a30534be7a0f2afcb65608a7da76a4a1632b711b284d344836d1423d569328a8aa86323145590ea125a21cab3ee3a86a14f2ad)
(k 6 11 0x69a32969d469a5a2871d8ca149484765a8d10af15b8ab3c58223296dac96c76362928ecb404b14e5285a2a2aa183a9c8e92d3a92d2855624c49adcc194b0c8691b8a89388996cbc304aba4c6e3afb)))))
(br 119
(k 7 12 0xfb2ec56b4c25ca721c69ca546609231f63a90e83146bb1f6c313ed356c7c5388688e9e69323458a75197614e56a2c46d4e22c43bec22d0e975694c7d883bc453ce4ea94a0d8e1f60eaad45a5c9f69a14252c55b8c33ed5a4a44390d9da52b712e789f64eda6ad9c88d14f193c4b516543bec8c96ac70fb4b90ed38da4c1a686ca67220c43b4e36045d1676d3106c730d5a0b525b1ca3252c312e61b4e0ea1)
(br 99
(k 7 11 0x2e41d4ab3891f85838aae32a70ab418ab7d890ca4a4a42ab53b1462adcbc8fa3887320c38aad0a4b57210a1ce5a972ad8a0e641ca453a6661aad43071458c98a50cc324e30c878c98a831454563262aae3e2be55a2c509064b556c383841d4396a5c4b8629d5068528662a3e46d070ce4b54929d0d0aab5391d2722ca69438594c534d0d572d2731f0831fd564e44751540a1b4343a85f6ad)
(k 7 10 0x8f11f3ed5a2e48aa860ed316545572b716545555919e24551b7da9c5c8a1698c3568b50b969a5afb5b80853ca5d5ad30fb5c8ad272b553add170d0b75c90d256a1d2449bc49590a4ad26b553a7c4b9863041944eccab549add4ea9)))))
(br 82
(br 148
(br 101
(k 7 12 0x2244963262a845a857e7b19508b516f0f40acc2d56e5098221eb7315032b23243c4654ea15983154ea163d2418691306322cc8b2472514d33982c35081ae372530d7eef09398aa13054e1670f2fc9ca84c161c842d4c35b9de628854e525508a12fd830d12b16e1bd673f24a61a0e32494c387886c948fa1ac35f8b31ee8f093598933dd1f3f4356aa9)
(br 96
(k 6 8 0xb712a2857613e41d1e19d76a161bbc465422dc50b0d2a186a19083baac61a861a254c306761a85dea721a778778a14fc8d4e1dcaaa7d2b0ee2a50b2dd3f0d292134d6628735095786bbe66bf)
(br 91
(k 7 12 0x3c4ab59a2ca72563c4bf77a1b2508b27d4e5f8a72fe1a1a48112a792243492a26913610ab53965662424b97f6177855acd8f2d061b14a7292b37896a2a44ccc377966f12d66e2ce1e18e2cacca7559334ac5388961c850d5257e771de8684fc845fbbd0d5384857f3322c44a9d6685)
(br 81
(k 6 8 0xc310d3bca961b14879063784353f3baa56ab30953165624f1f3164249cc58692508996b0dde1dc92c7d52bf)
(br 131
(k 7 9 0x30c44a9c31c99bbe5abf18e53986c513e4cdde061a686faabbd7e48492bbd86a112d464f10a99fad5664ac9398b211e253542ef61a3c285de2245d956a163899b1c28666ef5f8f11de90a92a11e242e5b3311911af177c9442c8d9fad56685)
(k 6 9 0x50a9c14323638a177afc638ee5391995a9229e4214f193c463afddeb30a918b0d9284aa9d2121a77c95860a987a333f17e5ac34ef0ef12b19315222fc95ad51254c6d668f))))))
(br 166
(br 84
(k 6 10 0xc3186c5282494c387816424d1e6f9dc945bb0e32b30b3314de4cca49bc8db0cee0c292a3cc124a4ad86a38fafc27c6196461a0e321646f30e1e11e8fc9448cd68fb0d7ecb)
(br 140
(br 80
(k 7 10 0x60a9cc314e29d7e61a545f9967d91622c32ca29f5388b20e4f9166961c8448c73083cece6a75f8609bcfb182a75d8c141c932ec60a9d86ef05927d4e1fcc312aa72160e13e61568164fb30a1c298b2073b9cfd2b23a9d96b314e166a715359c944bb0e0e242fb0d68b30d5a18c3ecd68722ca706fa0a4a53a4d96c7)
(br 96
(k 5 8 0x16e539862ddf61dd7e950fb5f9962ac4a986fb53c843ed7e0a37dafcc33b996ef)
(k 7 11 0x14914e5f8771255f96e4b51f619a52a3dc9d9973f0d25913b47cd295141538cb272b710e5b94f1b7d84a8b26961d25662cc42afc2898630cfb47cd295282538b77d8b32b587490fba4b2d8e0a75b9dc8518e5393e61b2c4ed7e598b32fd96458b718ebf11f8dacc63b2df61ccb324ccb538e463883b1c56b0cb75388d98efb23ec34957e27cc765925599a64291)))
(br 164
(k 7 12 0x96b0c61907558569fc83a9d4278acc3c60e6583f92e55cb5233c55ac7166658c15f865966fb14e59aac59afcc1166f1348a732cbf3ec65b1c46df6878ad78accf2b70c396a4212d34afcf10359a48aa3a775b996795981a4777dadc5383491f48ca6917db2d8ec5042afcb38d8c53491f2371d45430e0e8f98e196c7319a42fd962eca730e0e595085f9648f9a582ef)
(k 6 9 0x2ccc722aef1968110b16665add8e08159861c1cc14aa3491a1e46df6b7958cb42cb70cb5b91f859a64339))))
(br 142
(br 85
(k 6 8 0x15a5bc34285671914e5f853ab58e14eb759861c1d421f70d60d2446df6618ba608b349883a3ca33063ea9)
(br 175
(k 7 11 0x87142c31f64b86b0feb350b1c3eca72cd0ab70a10a730e4ebf16e2fd0afba49531b1122cd422a56a31d1f0bfa48ef31e32a161c1c30cfba491654b0430d7e7d853a8450bbc22c8750b1e3216a7dacc5b8cea096a7dbbca096a49df6c744861afcb516e63bed52cb)
(br 67
(k 7 9 0x1965b8cb50bec5b886afd820ef5fa9cfba49e47d88112650c364a49cb71457dbbd9629c65a8632dde5bbee928918e4fd66244c127e60b2cda23cad3052a0b331d96fba483b92616596891962156632d8ea1b8c640aa518e2b5126fb59860c7d7ea9)
(k 7 13 0x1acb2a118e778bf608c33ee927907796663ab5071667798ecb50c6430cb77788318ea118efb56855d1e6396efb59842ad5255f8a0a4aa10ef61afc55d277792763bec639deb565a2416efb5997e3ec619277d92ba0afcb565aa42b4cb0e2b544838b2d523ecbf6087794e2d4fb598ef30cb546d075f9c45257e851f61e51961ab43bd128c8b53ed52cb1965fb070675))))
(br 84
(k 7 11 0x28c559191268c9bd1f1de8fc6e7647c47d6a37ced46276fb2ad6eb3055c563652c519be76156a38fafc24c8338831ce33d0e31516a379062d4bf20e5663c94c649d1f4f50daf892d5c2d51e4f97f2717ef710d7dade76cb)
(br 134
(k 6 9 0x96ab4cb15a6597e9d851c7d562b4cb50ce4778c72ce7221c7711f9c8ab96b1e862cc539a44e676775b8c52575f4ec7798aa1659e42fd462fcef0a16185990ea163d0d5a0773cbecb527234afd6e89)
(br 119
(k 6 11 0x11b1431508fab4cb408cb166628a756a7b1b19656c56927923e2b62a42c9dc7e4a15a6585b97e712c68715758cc6aface372d1962ccbf8dc56928927a8a88f879938a110e918dc56921459da84db19)
(br 99
(k 7 10 0x1192fcb322455a843b8f12ad66b717e7d85997e7da065a4b63e2be85ce418cab36c65420aba18b32fcab29e372d15646d4315a4ab45c43165b4947cf247c3ecb718d1f96a2b49448932249ed7ca4a1e32cb)
(k 7 12 0x6595a79284a4a242864b1924a102770ab92ab672495121426d8c88124a8fa2427696c3c96c7d03394665624f1924e5bc6c1e596a19272dcc50b7214c6559a4938bf5ba263657c4295aab8fcb423ca7389615b88f8de71659191e4bf284ab56c5692b3))))))))
(br 142
(br 85
(br 84
(k 5 7 0x304eab314660b1412ab7232c159a4c2fd07479460b34391ec560c7c3158230e0ea1)
(k 7 11 0x31c21636102955b95ab320e8698e3ed0d0a73ecd214e698fb1d5a13e854348cb1d7e47c56a4ca4a328520e27f2d22a3dd2a42d256e23f253ed5a6959a44aa8855f95a628ad2fe1a18a56d244650a592349688590856a531f868c50c596d7462bee926959b046095a4a90a2b485a48568bb3157f2f17e7d94f1b18707908ad01357ec53c8771458fab462afcd325868628fb34ab58ea1))
(br 97
(br 58
(k 7 12 0x1471f5f94e59a448faa428d1224d1f549c40b73bafc4a98ea72cd2234c62a4c2fd471f54d3431d1234d5249897afc7792647ad4a49e483a5ea4a9aa0aa63ead0952a54e07737a3efb59b041de59c652260856bbc5aacd121071916efb25686afc4f4ad4357e5bad552cb)
(k 7 11 0x14e599521c4a723d43072dc4ac8959952cb3043052a778f2284a08c6cb54d34699075099693a5a41d2532eba1831f11b4a93792982a118254b2e564b434d2d83a84c132e43290a132ed65d8ad3c841d5b1f1665188956952771468391f16ac756a84508b54485aafd52cb318c512a1428f32cb7629249b8ef78c965281))
(br 101
(k 6 11 0x14ef12fc92b4c53a92fb3489facc2ce4e9f9a434d66779d6323c4b52fcd394a44539f64684e95a8b29d7e2056a8924a9192329d7e16446c95a634c651d5f61a7290b238893569d56aa9)
(br 150
(k 7 12 0x2fc49a9c0b649a9ca1a9afb3a90229cfb34a540d6bf45844a5225529554d2bf538897dc845395a4a52a57c53ca52214342a2ca1a9cb510e3a90afb44bbc4dcf22d9a60f7224d29508d4cd8225c7544a15161128d53869292790ea897dacc1e55a25d662b56a24459a25f6c7)
(br 73
(k 7 9 0x34cb53144684a64a95788a92256aef0256528d92885266951718c89594c95e2b3095779665a9295351aa7112254f22931baf89e90b5718a42d25022a4850adb090a81438a92932f1675715a59912853a88ca54ef091304d2232953cace9afb)
(k 7 10 0x555412523aa9c56b4c4e92a29d0e34cc13a895a6bec102ad435f622d7e18d194a5de3c4234d39fc642049578ccc8ca2c99bed6634c94a8260afc51a46a70bf3194e59921a690212e3cacca73abee9285))))))
(br 148
(br 97
(br 58
(k 7 11 0x5b91f8398e2dd0777a1a911192fe5677a1aa902556eb30b759b152218a5397ea3166b754d343bd2b5396612aef4365a3bc3bca95390b34c86aa57ea38fce4878a6aa65628cb3274a977a1acb2562a59628d1f152cb29dde29295c3c83919a4aad66c1)
(br 70
(k 7 11 0xa751869a8450cb60e4b56e60a544794659b148d9666290712a62d3429cb3253054218aa33063e2a459953252d4c565caca292a62814321628a14acb60e254c51212058a4acb56e315961fc932669d34e4a0cb54d1450c943b8bb50a5582ef)
(k 6 9 0xbf3143157e959dea11564356a2d483b156634c86a56c520eef50a3c859a654850afddea316616b2d5f94d1de931dd8ab7142548a943478bbe4a2a4a16285496e62c356acb)))
(br 91
(br 70
(k 7 12 0xa724669b2c2168a29d8a22c934a8298c53bc3c165965492b191970792acc8794520f259d8b32049296aa965caca298a22444c6c92c65262c9250fac54085992665c955248c45a4ab31235388b29ec32d1258c89ca369fc9646934abbc458b3538b329e8a1de41d160a324e374f4dd4e2545c9668599cb453b2eaa2e4c10b35ca9d8b21)
(k 7 10 0x2cc42afc599567d1723b9963c58e24242d66c11a643556b942a2c54a1a4357e1dc44cb444952cb2c85fd549f17eef156b31570d42a9c32d5232e1ab50c72acfa51425c86aad728545862acc77a5c6290f50566ab18a42afc839566383092b1b77bc64a1dcbf18e86b2d6a81))
(k 7 12 0x10e3b94e4651b478772bb196092d3044dd19ae9255751a4950285838315028510b070c596a32c1a4acc5f86288d3150ab32fc4698aa78d83a98ab310b2a4b33a98abf608bf096b04ea14e8d42accd325ac583c845098a166912a4628b33165a8183b1c5f8bf929830d)))
(k 6 8 0x46c429971925a43cab92a32b7092a9cb35b996a90a9658b3196a92156f2b14665842a046588cceccb21aa56eef)))))
(br 133
(br 88
(br 119
(br 122
(k 6 8 0x78d643c56e46daf230b79183cd64a98dcc460a822a4b931c22cc39b8c397bc69b191e2639460c340bc60e0c59fc8c45a5c0deb340bc56f29)
(br 90
(k 4 6 0x27a29d26c741c61a8c21e061271b47676b7)
(br 80
(k 5 7 0x464a731cb30fa4594e61a8c18aa2b1d1621d86ad25205d59a9cc38ca3b07)
(k 7 11 0x1825bc0c529294292146e7613a94b060641e3a24ca32ae32b0429a856b98f1b0a730e770716649a064ed2eb7a2c648d93b40d6e2ec60b5c62adcfa2dc5bae44294549c6d4e2b41968ac118ab761c3c8e861c669a18ab7948999bcc72dc8ea52a742841d4142acc56856a2d8a1ac671a4429bd66b70c55bb0e7631c46c8b5188b56d0460a9e3e2b4c114a14e67129539e49ba2e8a62ade06f1))))
(br 99
(br 131
(k 6 9 0x2842aca10a1aac86532d2b24fe52f50853792e10b5f27e7327d4256556a723e116a550b0c284a70a77a89f50d4e52b5)
(k 7 11 0x10d9b93e48cf59f8938fa9c14d56d7097abe6f5092d27b4146556b32829498a5c87abc4c327e49a062254249d2f7ad05661427acdc4996a4a5424a5eb3f25255c7d4efd17227ef159adc4b42ad2f62a84f5458ab113a0a2cc38f8a12ac47d2e508f5465568b0a550b0d664fd1f23e9f25c50e7e44d4d48d598faad4ead))
(br 107
(k 6 10 0x1426989f96ccc5b91b34d82a7156598ab2d4d31a6894f896a7c126a72d49dd3d3ed35b9830d0b58782af19999bc87a9d8303)
(br 91
(k 6 11 0x24c94bd441c53a7e5b211362d48b27d4f0d21e4bc879e2819b94f0325e25b2f4b8f510737a7c2348553903214f537cfde21079fa15a65fc819bc5153b8ca5a908f1819eaa70c581b0e1eb3)
(k 7 12 0x15a28cde61acc5984a54d8fb4d16284b361842890a14deb34fc1c2a49f9088d9824a5fa27d5ad386a063d5214340e65cc64f537a8c789a63c5127abf462912126c58c8f17ab05661ea514f560aa5030f5aea4251c8c9ea6f519453d582b3878a109f1bd0a509b49681be5b7142942252f17a914a913e1866994b55d14a2ca54d8f8378ba52acc9f96c860ea7)))))
(br 91
(br 148
(br 64
(br 119
(k 7 9 0x2bbd4c50c516662d5cabaa73396a5c6b96662975314fa6186b96662d5c3cc0e4b0f1465998a40ca9cb66613703929032067514685166f53151624aa6c0cf54b586bf2067a8d640c7aa8cc35f92a294953d5664cc8b30d8af1)
(k 7 11 0x1e303086aad0f4d8d383ae4055cfe5ac783897a1f2d434c726e87c0d36c51252672d1619fa5f41558f527c5594137cfde21dd074fda631442cdcc34961eb321e698d386826c26cf33792c3e06d708531642868c525e22d339facd0d969ea21e315339bc9497a7e254b335c61964c59bd3606bf))
(br 82
(k 7 10 0x4cd673f24a968bf3c4eeef16635cb343cbf77aa4618b3788bf2cca730c999862fd0a890d2c196c8435d5635d6a5f8d73bc61afc893065b0d10f538f12ac92c3d660a7a6a4b0f6b85366ec35f89548ca68792a64b0f3c42a69a2a50d92afddf03)
(br 70
(br 119
(k 7 10 0x3ec943bb1422d8ac122462887c951248853a1572590fa215663c68a14e5f99453a14b9aa8166c32d2e4c162c8429cc35842ccaf25448999e48b5c90360a542fe3a1ae6524695495265148786f43eaf258191b4fc53a4a5741deaa9)
(k 7 11 0x854cc3068a17c693058b5d1164dd267aa545f9662cd262cc988d6bf41deaa91334da0e53d0743d4e0c397d557e13f83cb50f598bf17e87acc43d0796ae459b058b21099a4aae9645ca566e0a992c3d4e4dca6a4b0f59899cc50f4bc4a925535522c9252556662cdd7e08b9bafca6860a54a992c3daf03))
(br 58
(br 84
(k 5 8 0xab34c2cafcaa96a9c9fa771ae599de63a4c35d6a26e4deb6fd08b3292b4d5fc0c9f8bf34e0ef5)
(br 74
(k 7 10 0x126869de81a9c3be8aa1b0c868d31de7949877a9c7798ec39693f3bdeb3925e87a7e1dd8e7a90f2ba4bd3761afe0625b335cd3415d2266f035f90735da62fc4de06a778bf44990f3bc789bc45afe06c1)
(k 7 12 0xa735c9bafc8797e2fd822fd12b317e2fd122fd82ef0c7448790819dea73ca157259025a9b3ed5422d4e4d92e28c97a9ec32cc8b5fb15222fcd335d455551222cbf166d35cc84778b33bcbf17ec59c8a72ccd72fdfa34cbf17eb5448bf34d730d)))
(k 6 9 0x35c9f0ab34d6641d4f3f09578bbc24286a4492a06a932886a458a13ea71128b428ef26f251128b29d2abf)))))
(br 142
(k 7 11 0x2ccd70d3598b509354b4dae83a7c3c9a65596a464ab2d58a1168d1e26f13348a82ab34d6616654cdc5a88c8d2b3559a70753cfc1e469a6a42232b32429f8d31acd72cc37a4b0d34aa6760ea5593b2ad4192c9e06bf0bf548892a45395a2fd534d3a822636b53c48c9132d1e22d4bf9283cbc69b0343892a249b90330cb35faa424a592ccd7448599cc92a755278c6676ef)
(br 82
(br 166
(k 6 9 0x40cb44b67ec73bc21429cc348cb63230c598ab6b9e33b34c842ad0f598a32ccc35faa4559e2247215f86bc8c8797f253c92113e958c88caccd72669289d61afd5303)
(k 7 12 0xab59b1c9dbbc495126bc0c558874ecab3c8ef1def110e9dafd130d081aad663bd0d0ab37c0d7ea9166868398d2236a29e2958c91b5164aef0ef92a1e17e599a5e3210895f98a242619665f9a5e30d9d85fbf435cef2fe6678a1c6b892bbe3235e1e788519662058b255fcec9294e49519599255faae0759))
(k 6 8 0x1a4b962cb440bd49daa48c9e2448bf35d02514f5494815c887acc37966bf24a7eb5d5303236449e21e5720bb4fced022374549552ef))))
(br 119
(k 7 11 0x284f54b429d434d25a4dd431d1e22a5232fc50a5b378e94d528a725a4e98af104ea05ea4de5abf09d21ca715737c1d1a2fd02a194a8c54850a2431d6a31d42a94085f9e227c671dc3bb1d435918e90c654aad107509074a8b308978a9cea2b434a9c94a0e1072953a854ac1)
(br 99
(k 5 6 0x2cc8e838a854b071074f85596a818f883a7c5987f8faac4fa854aad)
(k 7 11 0x40c60acc5289294ac18189d15a60aac96a331b4a4519fa14b2960c0c3054b0d8fa9c699e218329968379032914e46d293c53ea550c1c3a8d228d020818f9421031f4a8a92848d62a8e5247d2d3f448ab462ace59d079684a4ee918fa8d4a23e2448da254aad252252529de6e1dca92251d0a59c9fb298fa8e1a49c2454b3707719d4a0ce96cde532f14aad0f14a65e282a50cf2993bf606bf)))))
(br 119
(br 88
(k 7 10 0x3f48c8a769ab48c8479e49d7d8a7232ad7896b0311a2a4ca314f21f6c52b65e12940b14ad465fa932324650e18c47906c70f23146597a1d5a4a5197e894a3c315151950287145a4c641468143b4e0ea115216147a245baa6461069d0ca5a833d5d272ca3e3223cf723254a75f60ce4e9948c912750b244ad5e2cb)
(br 64
(br 148
(k 5 7 0x10728d2d12d5190318b2d5b92565afc7e90392bc4d3)
(k 7 11 0x196838fb7ea845090e2860e2cc438ee838d32563bbee92a17e8fb2fcc51259da556e1dc7dc0c50b1ca1c7d5a791f6508595f87d97e5acbd6e2fca1838b50cea56585096a870a565942146b52750e19c8b28af727677699283685ab51421ee8723d6b1f1e223d6a50b1d5a890ad3f4ca2b4fd5a8770eecb41cfd6285fadcfd1f6cb0b5569971f31cea1425a90723f433cab4a316ab72467dbf50ea9))
(br 82
(br 84
(k 5 6 0xbf25263bf47d98a5fa8c164999bd7e252bf3badc458b52fe1a2fd3a20c99a4e4eafe52cb)
(k 7 10 0x2b45a83f6075920e569fb493c88192665d7c2ccee323c4929fa16596bf94a44839fa18f0718ead3c8f123c5699647c7c479645691ec78c92523ccb0958c8671e57efd94a84276fb1f7035b9032860e515290c64e8b52ae93bed1e94d85964eccb26e47a1b1f06350b1d5a3c4fb284cb2d33b2ae5f9e29bca64a89))
(br 58
(k 7 10 0x4acbcc75b92931e0e659193c43157e29da7297ea4412b2f5b8b5838b5658fb11eb51235ab1d5a890bf81a4627697a47035b87dadd236585fa0ea31f64bd5781adc40d1994bf4a3929ab929839eecb378a3282ad24e7bb2e3e2d58ea9)
(k 7 10 0x14f250b58c8aec9469b16529119629dfa3b8a795853bf4cb5f85925a9b9be0e0df2524aa29643d91e51a5632a10b5254e225481a5b0716a4aadc2dcca5ab2ec21cc8f4a4f1252f709f2ccde5b865adcb29d92a24438a332c44adc87398b717e5bb2d3a142819bcfd1a6a31251bcbf7bb2c13a655fade52a9)))))
(br 99
(k 6 13 0x54c1c58bf414a1f678a24ba92c9cfd1631947847abefb14af15bacc294c68c9074bc52a3dfaa11420ab939fb598f8fd49c95818b51faa1a487896a14a6350c9c5aadd1212aa58c8b511f5a9d552ad)
(br 95
(br 84
(k 7 12 0x4bc40ab49790d93adc7e8fb3dc2dcde52903378d8a52065f490a75186f40a848389d4ad0d12b97a055a1030d51c7c7e946102ad1fa770fb3fade5e252869254eadc55bf64e1c48d127b5974275293aadc55a948183c0c8d8659489499432a57254e83dcca5a98d29408f72528912e18c93cad069d5291f0b797a0e4a43fa764f03434eacb)
(br 68
(k 7 12 0x1c60707206cb1962b4a59792548432ca39791f4ee0f0346d448696613b03204a5929254bd4611f38acc23cde274ba4094b038388194241e3e8123e1e4c6a556852c844a49daca462d71f4094b0365c9c4a852c1d660a565c9c29ca59dc1e071910d9392b12a5295b21979216596110e9dc941666f18e4e29e77070ea9484b52a81294fe32cb399cbe06b7)
(br 80
(k 6 9 0x13a6998a813f40d66998a8195856c9c62c1cfd819e465a4e205a64842060f03207256286b0b23ca95fb2912a2751f0de9da3f078187891e9f2cc47a554b19)
(k 7 13 0x52c0c948b28120e9084667659a4286c9cf7059d2521628ff2f3b894bf4839fa94cad0d8f91914b214359623ca314ecb252fd1fa3f92919d8a0fe594a56f2f13b4b4f2314fd25ab79482de533b8cc1c274f12ae3241cad06f1650278adca4bf4f241ccb102b7282fd94c9e0691))))
(br 123
(k 6 10 0x13a55cbc60a0e65a5e49860aaed71f0cb41e3e16e753165eb10fb5b8ab5694123e97bedfa8123e3ee362a454bec56c7d970d)
(br 131
(k 7 12 0x14aa10e27ead44be4e5bcb40ea5292aa73793b14b274fa5e5acb11564f91ea58fc6418a8f5091f11e4fa265a0ea549031f69cac1bc8f509a64bc1bd2e8996c8447837a868a24f454488fa4e62a865224e629e5560d6509664e9569f058d16be8f0ba5296257cab4f8a737ceca2c7e3303)
(br 91
(k 7 12 0x12a3b81de067956bec3c4ee3ee06a713a4692e11294a95e2b30ca4b9293f51acb14e57d666f14353859112f125d960974ec64295122cbc5669f15a5988127c448fb3caccb14988c89dc9512254812c4f2fb8184ea34b50b29765a3c40d8a09d81b15f646425d122c4f22253a16502fb5985296490ca43c65281040bc4b53ee063ed6629642890f13ee0659ac448d6a46c9d7daa5972f)
(k 6 10 0x464ea52b044668a94b2c129699d44aa958223c5289569ca5fa465291429f2a5972b196608fb48d1e3152729b192a53a466522b4c10c18ca3d57030a192996609a70d))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [102, 128] [104, 106, 124] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e3
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e4) h3 h15
