import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H1.R1.H3.R1.H2`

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

def rootR120 : Nat := 0x801000200000000000000000000000000
def rootB120 : Nat := 0x2000000000000000000000080fff800000000000000000000000000

lemma r_bits120 : ∀ x : Fin 218, Bit rootR120 x.val → x.val = 120 ∨ x.val ∈ ([105, 131] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits120 : ∀ x : Fin 218, Bit rootB120 x.val → (108 ≤ x.val ∧ x.val < 120) ∨ x.val = 217 ∨ x.val ∈ ([107, 127] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed120 : ClosedState 218 (rootR120, rootB120) :=
(br 103
(br 92
(br 130
(br 69
(br 94
(k 7 13 0x62aa43e90aa50fd58834b154b39038a74a58694fa383f4e29d1fab19ca0c7e9473888f13dada8a97a8e52d45959c64611f214adee26c3887147a743dac672910fa12759a549bb08b126c8f9c84db1d0b01099a430d23d3a53d2730d5222a6942c4191ec35281a4b68511a349c536f3)
(br 122
(k 7 10 0x13ac114a4ea3c19e46274a52025da366a254a50d252a1656b308529452a565a14b2b46b1c0ea491866124aa39a54a08f538714d9d59a11e618f675061cad1e1ed76694e8b316652adc629434e9c51b2124210aa5998a5858a514ac114d9993d63a141d54e1d53a19d4a6114a428a560a565647c295832b183230ea3d8a560ccd770d)
(br 136
(k 7 10 0x12b3ea1b271152c5666289a24f332928bd14fa034d366641c9c59cbb99c5e1aa511799a4243479c8490a464e9d12724286a9c2165e9b3a83acbc86a42691663ce1a7b4e87f1498ba443150d3ac8562cd)
(br 143
(br 147
(k 5 9 0x49c8499885304932968286cac336429ac0442e6a24a9d33642f3)
(br 167
(k 5 9 0x7123c2dadd2216f218090d798dc59890c05565299c4696e4b602c7)
(k 7 12 0x12d5253507ea36b32125a54e4245ec64ac959014ab1c11a4e9a64b21a5879965b1d2479d4e673119a067588d2b34a8bb4ac7d3f50d5289533479a028d11a4a90ab10ce5d9e6a52f82350d249fa43582bb11a66c04336425ee1af33987b2345d9a45ba66b10bb2cc5f46aa43062e7ea1aa5b180e3214359a7526a3ccbb91a348697679a953745)))
(br 150
(br 66
(k 6 8 0x588eb2b4049596c8b9f2434f721a5b95ccc296b19671733bf41650d3a962234750eaa514ab195a02c7)
(k 7 10 0x2547d18a869d49aa8e21a8d60aec2434f27491a6cea8f13329f1709d3d957470cf2346bf4434c53a933262c110120ed6b726691bf51a18e86ce52b5296c6288d5b8bb1769d3d88d1d58293121528892c52a62855952404bb59a549d3d8ab2a49d1bc6693a2ad2b230c79c9270cc63a5656a5478549368d21aa51f286a758269))
(k 7 11 0x2747e91a45d214e9644e8909f32753b150d16e21a7b5d91728f157e90d3f52a23cfd2eca39179cd3d3a28e23475acc843ea5725139a5a565dc5d9a1f43e93a4cd157ecc479c35264544362e7991795d143e8594c4b346a1a3e433acd0d2dccc528d253d62295e62cd3195b1c089274d3179cbf50b49))))))
(br 99
(br 77
(k 6 9 0x7524b2b14a5e8c942ccc434fd4292a3254a244855e9841d50a528436568546a9c214ea48a0211b3d17b310f542c343ca3e56c3)
(k 7 10 0x1171665da592618b5b1270111ef3548932c4b34a9ec5b8a779864acd2a1ec1f4f6af0fab310aa7488a92943ccc952953330c95291a1cceaa711a4285ebcd4ac347c2c1752a23495295660e216d0a8d538770c59c8c12161aa7498549415297c16d1a29e16a0c9c52b0d1f2b))
(br 89
(br 83
(k 6 11 0x2dd22295922464e192f90ce4890ab10b680a34649a59b1b0858088f19a9164c2c2464e16c91428f90e212d0acda2cac0d28f234f22568096cfd428cd1cd22ab)
(br 62
(k 7 11 0x42aac21caf9888da16c9a79fc2ad1e156a5254ce10a95275063342c50aa510a95648cd5dccc445562ac95089a0962a5959152c4a5419178088f5dd1414b492bd7664bf4469621f2a7a3c3e48fa22b1339cd5625455b349695e93be4f691)
(k 7 11 0x3f410ac9a7c6c1f2856489b5dccc215ea93cac428809768d3b84e92abb3d93653c99a6cfe2bc9d0af19e8a7ea54578ee10aab39899a9298a03453da448b17058c6cab528ab46d2a22f0b4188d2742948d255524ea3c2d89685958850cd3ca6c38887224f242cb142a9424af5214fe95648495528d2423fa4a950b63fa16026f)))
(br 94
(br 97
(k 6 8 0xa51224ad26a910e4ad064e4318f6f34ad1e9d0e21c65620c7b23de61c5521fb334ac95a4ef342823cde2148f3bd9c498ba37be5229b)
(k 7 13 0x14b08f4892779a6c4e52280c6c5161a7bcac4794a4e9628d8f60f69d5b895d0493a347b24ef949843a74a514ab71f23d94a93308959c43e4ba325fa4acf338a7479aa42751e315fa910713f53a3f5223f464a950a614dccc2568f5494a498951069307ba7a455e7d16e16f0b578b713a48abcf61ec3dd8c41abd264049107f419924c51f59522710c97e8c930a153717))
(br 84
(br 72
(k 4 5 0x5d0ea7d0af3eb149e863808932ecee18d4e8d)
(br 93
(k 5 6 0x4995e4dc5c9987b222870ee48cd28fa29f42750e21ca54d855e62a2b0526c3)
(k 7 11 0xa6af3d8af1dd574f18229c34a6c478deab0a7a9a82939383ca4caba158630c930c346a2a24c8f62aac5395e0fa49a254a2258a5b3389e9ee494c32ea1b2723e3e88586d14eb2b1265798611a4cd0b4947c29cc6af858af23c933d85f92b479bc5155e7d30cb607599c34618c3909314351f446664853392a7536f309523cfa54c7d45cc32e89323c24e5647e2f452ae29e565b4851b01)))
(br 74
(br 139
(k 6 7 0x214bb0f6b70bb4ea4c349263b90b14f96b250aab0f24893a24c9d6090a9b2365d9011fc911368da16fd42885c7d314356eaf)
(k 7 14 0x12b2567f24423d0d7ac844e9222744d8fe1ed3a9309d47bd672244f97e8959f2931f29b6085fac4ab428c1256850f524e565b8ba6090a9d0d27cbf424e933d6722947ca4d8242c34c333049cce724288546df24e424e733315699a16567d15e5d83b95f4f4c65a2c5fa0695da3ca99ed3a214772bc2159279c9c99cc5f24cc26d3ac91334dbcc91a66bb86893156852bc4d89d47bd65725))
(br 124
(k 7 9 0x48a9c95947324d29d16e23cc955a149394e4ac95c9d3a9308d244be2349d13b0d418959c54e1929d24c2ea44faaf09b2459a1fc26dfa911faaf2ed1a156631368f28e64bf50a10da4ccca4c5c46e4a908c996d3c5d94b42cbb90a564acbb8bcc53a77)
(k 6 9 0x22447936cd1f430d368522e999598d8ab26c9a8f2af958a72bc9b7987d30c75495768d085a3cea24c9b1fc3491ac1959211114d9273379895a168f2667b6489aab25356c46b05769d))))))))
(br 94
(br 121
(br 138
(k 7 10 0x4c9ec618509e56e2555e831f69598e2747961a3c2552f9593325745485f6932421c4755491117e714e8a542a6c258be254b14d89aab32f48586093509e4b11272492763a56ca2949528eb1a794d2575928a5beb25f58d4f0e21c6629b162c3868619372f4ac6291e23e8a90c9dee8b)
(br 154
(k 7 10 0x24c7b11a8b07b8c91611a8b42d6f4f07b4987b0c74cc2d1e284a520cb5a3d17270336128d9583ca0df60fa838592133431df6793dabc8483b924914a83eceb4510b095f83a90b094cd6b25e8f668993ed41165a2d747d891185333190a6c2150b2751e23cf20912ea6c4e8f28f908418f642a6c48a424ea3d7ec3)
(br 134
(k 7 11 0x21245ce4478fb4991745139a792b84842a94a92bc9b1525954a4da2e8a3f045ce69e272a6a84a6a9442a6e122ca4aa2c49916a91263ed2aaf1524289545a6e8a55045b149563822e47654f68a908853144ea549097ea512a5491648d0a9b99cc450862a2d524ccc54e8a298f2b42842a3c4ea0c90a2d4ac3)
(k 5 8 0xaf0ea88a629b0994589957847a2c42a6442c253630c6193a8f13a930fa24e12af2d647a6d8b3d))))
(br 100
(k 7 10 0x10b25e5b079216823ee5e17cf9133274ea4c444de8b89ad3c8acc5f63ec1fd070b4cadc4288752885a3c7b13d2171599a143ecce9107b22b0ba79fd2ab310e3c9172427ebed3a594c50de3e90f352229e8fb97bd52225e871eacd4cabc3d67296a7a9886294a5d26642264315f29d12d3e66285438992152a424992662665f11090d4ecaf945d9a9b)
(br 128
(br 139
(k 6 10 0x4ad31484ae84dac4bf42eae22c7b42e4253445a6485a58458f685a5485afc458994dac6d7350959c82169545d3e6afd)
(k 7 12 0x7aa64498852dc994589511643a65664dd4c2cc853f51626cf7336123d4f70fd45a55328d1662144aa6a99459354dac413693bdcb12ae63a565a2ccaba1cb19a89b132870b323cfe957ad040f53ba2c7aa1d321229b22d1ec313211e8b1ea9930e464f54d2434f5056e09593d044c9174f06d47b0e6b0b))
(br 149
(br 71
(k 6 8 0x24c637acbca294762be49792f8485f21c348de9ba0c8c4265e21e8210b3d6185d29535858668ba85315f33110d7c9351f65d2961695)
(br 76
(k 6 9 0x12a32cd459bd49d0fe7bc5448e6a3de2a2bc48d229b05d3b833c8d0b43acdea4d25a25ab12473da289d2dab14f66a22c88a1c837a8f78adac1fdea8a906a5)
(k 7 11 0x186f9444504fb30e43450af3a87f22c54a1c8b986936287f20c8752c34a09868589b2bcc388bd42fe2e88c54458f74988b24d7e21d6613130e6a5d13a4ac350617c5746d3117ec34d84e97c3ed3abf0fb0ff414aacc4eb0c9ca1a13558a4612af318849873522a2566b3312a49d1449b1cf2216bf3dc43a5e20c9b5fcd51509b979ee5f885986bf41c354a85)))
(br 156
(br 133
(k 6 10 0xc3444429174a9eab70b32fc7d99a2e2dcb323e9e23d87350af3e850ade2e27447a951623d867515e429fa4798622c9913ac38888b2647ec5d6e22cc312161a754a83)
(br 139
(k 6 9 0xa12ce6a7914525566fd0f27e94a295860b39a9e4a523e5998afda5a2ca784aa452133475579871b0ea5289aa469130dfa9b)
(k 7 11 0x24e5788f61c6caea62162672f8b31d45996267b1a4e1e4b161a2c7e8ee3d4e2162fd37822d1f5d0cd47c2421d1ec33aa6c1d471097bd5223ad753609b3accc99d6c9a9357ad2c26cea4e98b412c51611f84d2c3d6ba5250384d6c2baf53152225ef54e84ecd4f53ccccf613aa11624e89d2c6b68b26d8711)))
(br 163
(k 7 12 0x8d2dabc872363d442d15f69316e0dcc3498791ea9d2549ea22514bf8ba4cba7b1117ba468b1f61e49d3d8a530d168f14528b19103849862ccf52ec44175665fc5cf62ccc3232514f588bdc2c5fa30d1e21d672345859d3d0918ac325b1714f96be5358d9190de33c5c4d4f52e9ef117da443f427622871f250b0c48abcf63e54f037cc48f5f88519d62c3458b753ca289d246228725e58b0df683)
(k 7 10 0x4f68a3f52b212629092d5bc2c989fa25453d31b28a2db5312edac6292afd96c5c3148f908cd988ae88f61a2eb60b633a2d66242f511f2d0c590a62fd4dc8c136b104761cf68a4f58a334f748445cbdeb11)))))))
(br 124
(br 98
(br 100
(k 5 8 0xab26c3d91147a741566312a8f929119e9fa850b13f88d276424f5faaf)
(br 121
(k 7 10 0x63a2abc8494e21d275727a22c4a91663cc4c39ac9c24e661245d3067a15e9514b3ed2657a1e6b19061cdd33a289ec24cd95a4f1113584a962068f9392624c5386d4dc44b58c6afa288b24c7b9631199850a2c8f24d8f25)
(k 7 12 0x52d5f2509ea794b3ec8dd3e4b4d047cd54ecd0f640d1145cf47b83f9766a424f71865d9e89311a439267109b2e92685868f710e499365d3345393631cf421d523f95e2bc871dca72229b24d0b0d3a8933dc5392629d424ce2257c34ce2ac9321cc319a869d51f2b)))
(br 102
(br 154
(k 7 12 0x56df71140c21a7588ccc1d55e3bc6c98a1a445f621b2d13311998778ddfc584fd818751fa7d57a2249c4c5f684c6d0ac90fb419663ed1b5388da9d5d3ec8dc24e64cd0923288bed0e40c2ee5a5760719a791b57d1c31846a3c99214da5b5312e83aa1499448c109b29cea1147555a161b2b1034453a24f114d84ccad274855ef3)
(k 7 11 0x12724f3d11186cb486884cac32663279e89e96c7f07f7d94eb2d1c2aeae99b245956631a465a8526240c90d3d339e8850de5babe1a1bcb7182429334711742b265a950694a90a1f457936fb0e242c34ea07796a6cba3ccde3cd6e11659dac631361f68b4caecf38888508b3ed6e9904b95919444857da9c4aabe8f45))
(br 126
(k 7 10 0x12109b99a2e2de5f25085254f6206b110e5fa74954594f8d86187d579ecb1a9e61a2d07470999a8934d5479291b093979319a931a3c953a45d330f622d1c3b89957cd44bc57d1e4a8b97499a2e934aaec206b111e22e5d3ba764a10e58c950ac9)
(k 7 11 0x29f2d4cd272664459221cc1959e73524e7b85d1e6f7292b199c942d8873f93379a1445d332ea4a0932cc832ed150a26aa2a4d8212c1ed425797445e8a4c666935d93715f2b494ab92698ccde609d99c959295))))
(br 136
(br 102
(br 89
(k 6 9 0xbb246661ea92a849da39ec26b0b1ed22c908f2ca85539655093a6909b2749119248a147e2744e9ec95a929aa168eb1)
(k 7 12 0x12545c58cac2ed42177654e937330bb8b892ac65623c55962a1176515355951e9912f7da5632556a736c0c538c5508f31eabb4e847c9c7aa6a3d6422ee1a9d2460ce918b89ccbd0b11f659092b86a9c4288f2165e9b3a9254d44295d3eceb4526aa2a4b170b2bd49a3d53a1cd3d13997aca1ce8ef53ac853226a9124b4526a51e8b170b1d147f0d163a3c85628b))
(br 122
(k 7 12 0x1e54a6d04c91f2b2eca1d1cd22ecf6106991a5869d13a42cc92432b53986274539361ed3a7525e7ba42a545c345047b9b45d4350a14b958bb4aeba6d1ee90c354a294991ec48576694eacc5092b3a922434f71f65d095a6cbac342842ceb0d1218692f30cbb2b12f8692faeb254ac7)
(br 98
(k 7 10 0x40d3512b4393558cb54d0871e6b145c34908ab22dee25679a2c91588fc435212e88b192ab21a9b7b845b1d21589544f6064bcb19a8559163d9d448ac45d908b11ee4d5632d0b195a073d84d1c2145491667958b140c3de1a529628b10ea979922c3)
(k 7 13 0x1214ac256c390c9c3264f0d0c358847b0d5d276424ac85986f310e3eaed522c47f4ac7b90e38aecc9598c9116f36388b2c4671f68592f2c48742d17459d45496645aec459374ce1658bcc998b1958c764c9c24d521e6f7019cda8342ac516116f363b0e1aa5))))
(br 100
(br 74
(k 7 12 0x2664263bcd172164b42490b353e9f61564ad0329a14f3928ab26e2ec513d4c4ba1e47f1d43f93a8f0f2b73cd179c94f11556d8e731fc49d6e479769d92c349089942c559664dc5e5a4e61a23c99a2e7740c81a6497a16859a818d2f428bb81cd459a062ede76592b343f9030ff2b4c9333ec2147f95a6616f5)
(br 99
(k 4 8 0x850995382dcbc96bdd1e49886cbd36a514ef5)
(k 7 11 0x3d42354e558794db148591e4db345b89ace45d495e68b8fd176169d24a86855b142ed1af52729abf6463162e2830d15653a2f2d19a3d54f7e90a335333536c0c2428d10ab17e95310e7ba942ee8e8d7a88d21c47cf28f26a856282c4fa47aac4890e3d51ea70e242a6d9a3f52110ab11224d89b4689b2366acd8b88510aa507b4691e4890a2455ec50997bbd49a91a48b3616b3)))
(br 82
(br 121
(k 7 10 0x40c49b1c4a893a5e9363a07351425663e11b214a9355349792f2366b1f54829aac9b47d50a2c9363c5442893266285627ba428b11e1e450ac51649b1e9a262a124c47d099991f10b65a2cbc85986bf9a863a9c9598efb10347e72272a2ded0a8b063cbd2b4292b81b0eb30d)
(br 93
(k 6 11 0x3ea549aa82b298658a2c549c44c95248486b05169b0e221d32b308b509fa47ca1868b31870d7ac2c116a12b88b27846d94934b4fe484b12c6a78e695338a112a5fa4e1a254589063fc0c4aa4dfb17)
(br 149
(k 7 11 0x4952d14d506c643962484b161858c2458b0ceb0d04398703369664a94130e42f509529af78a84aa3c479565391685116c30e260896cc50a61a0e1a1335908796d0442d34c37ac2c968958a89523f2f2fc1fd57162c742d661b17)
(k 7 10 0xa91ea8b12d7ac0cb30e6a788b589864854f3f4c312a255fafb41c5c4a95d638b309520661ac516fd338b331c30d8e1ea53458a091facacc909ee5892d47eb28b41c36161166711f459f6285575661622c7da16c73a91b33c3430d16186ab16649986fb33bf62f39))))
(br 88
(br 126
(k 7 11 0x255770d095acc8490a1a1162cd774f5144350a6292b5981c8c22e721772da78c54368a122c521a85a691521a8508548b14434ee5784897680a8f452ea56b31717640c22e2e86a158618723177170c35dc3450c81d2e2f01a288b15e2cc8b8fc2c5508b42b0c7dd1c3b84a99c778184ca555ebb10b8f88b81885abd0308b85c7d2a23e8b42c069f35)
(br 102
(k 7 9 0x75216b317216959773522e9184caee6b03246494495e74790842c2d23869655344868f452025d8912eecb258b90b242551332b51c0daa14caee6a8b10a49449522b7122858b81b60248a1646122b710648a166ab3)
(k 7 10 0x4ac1fe9e958995dc5c90bcc5b87f9aa5656576565e616eacc5c9aab31b2b29acac2ea2ebb282a794f3eeb2f34ac340a145cd6024d5220f339404918b9031871712d8ba5414ec395c341dc86a9c67958c72cd2211622d8f0b51e0335428c740c5794e4d88b61c35e6c5)))
(br 76
(br 102
(k 6 9 0x4b49294317121495e63cca790ebb3692d47cf511e79c0c3f4ee4e54f50937174593925e85cac918f6285032be5e85aec1165dc0caf90bcd2b35)
(k 7 12 0xbf8fc84b309d4388f10e8b12b479766d81842a82f70bb46a1d664ac1551b010aabb25a11f212ce8e80890a6d1f23c338dab395836acd77414a8a6a6ab385bd42fe2e3d422d769d0ee5998e5d1163d48559a1c3d4c321516bf1231ed2f1ea57c2d76137530f71723e5791f2bd8f0b80a566afd))
(br 154
(br 102
(k 6 10 0x3d52d18a5393a4d90a2ed43171764d9253edea508fd2dd5e9509d21caf5d85dc950979c0c1fcc6478c54ad47489061ed76b3)
(br 126
(k 6 10 0x4484ebed4b42e9e20c6730dea116488c32ca76b33913653d166194f30e1629f21116958bc0440cb32e88b2cd0e1dc8f0f53990eb326ca2abd2abb)
(k 7 12 0x12b25e60aec60bcc9790b4a860a1d2f09b60a56561e487089454aa4555151495d5e622e29c9769e955d93103fa789ed5d1598a55e70d085869222acce31c67478af30e8e21c793048f9588722e85a5447c860240c57b1c4d84957a55e6c512a2565da0279254aa4ad010dabb6187da5425672256025530e16f5)))
(k 7 10 0xf3092c8d7624c45adcabd3de61265156f39246bb0de2bc9b24b314996ef34ac3445cf33790d24242abd1f10a60cb64631c22cc779c348bc8460a5526c50c74356e18a7123f0310e5dc345d90a5bacc5ba5646f5))))))))))
(br 98
(br 100
(br 122
(k 6 9 0x2bca529c53c0c5188f28d4eb303ece29326c8f52838a4c9b2343d87d3ece2915785991e4dcccad86b4694b4ad5b48c2546bd)
(br 132
(br 94
(k 6 9 0xa52cc4993506b2fcf522af0454bb2f3f9335493d4893d22a9aa7a5f4050a9b1354f6965044dcd44d9233597eb623c488be24485579ac3a8c29b9b89689b9aa1602a3)
(k 7 12 0x2bcb10b15795653c0c8189e88da9d46635789b58be421c8f529354952210b3543426c6b51cb48f95e11b51abc859aa072910a25a6926ca5a36af51c5c28d5e81be51ab30f99e89ea4c8692f959f28f3689a94a8f11e8721a9ea5a9b9981ae5e7b96240cf72d0e288a5f3d4888f92b88cf449c341ac95a2e9b3a89b42cb546a9))
(br 147
(k 7 11 0x95829f2b31564d9352f4909f25ea6ea61be5640496a224466a7c9f567410955185ea942f54b2b478a90fa37af447cbd37a55364ad0d0f73717a9559ccc1567d2568f2562a7053792b3ea6d5215ef914a2255e48c1567250e23e44dc354610534a5438c365625a4464a912bd661c606a7)
(k 7 13 0x484912ac23d561c438c9526a9037a8cd223c92a8e3e81acc3f94628c87b38bebd2023b89d2152a4948b8fa1f64b1f07d4960a91a822162f2d5491724b1f2669287d91a2f2d59834a554e048a8d2a6f152489673e50a7d5ea6c7c82faf5033e4fa08d598959fc855ea8e2e0f9a59dc2148d51922b324248aa64a1227108d59a8d4eaf))))
(br 128
(br 94
(br 132
(k 6 9 0x14694847ce52950bd494854a144692b34986a306b22d0ab191cb4465462449c8ba9b15b51b0c87508c321c48d0e85548a30ba6aa6c63a2c1b536b321d6335)
(k 7 11 0x12345d426910aa9051953054d5161aa27305a98a99aa2d361464d9a49a936a9a0c9c9a8959a4a9a084a946692a62eaf15e14191a8c29ea345ca5224e52950bd41b43d6528cc8448d2996a6a9150858a0a071b3ca51912342dfb3935a455e2347d1230db297a92334a8437a720e236ca6b648cd24d63291519435042ecd45190e45d364552d0e32145d3c1f54681cc552c3))
(br 84
(k 6 8 0x1272bc1f4f624d032eb0c242c396ca421e6a122afa69414949ac9c3d946c3087246859ac265ab109acb64e1f55e24c9acb58705)
(br 88
(k 7 10 0xc70d29510b538671f485bf62e8118e81a6a22cb308b48a4b03469352072996c9c121a6a5aa1459451e4538f69122e06c324a23e4a52350a2e423cc6194f2981824485205fa1365d2068b29165564a1458a126d03398bb34122c728b0328b1736859a3491cb66b09)
(br 64
(k 7 9 0x45c949451b66ac3066c5d36b308b7a88bce450a9e8bca59a2426728586ab0fd42840d228d10b2d9389ac0d8620b3911a7eca5eaa70389aa953e8a745c389aa95071949ab211668bc151a4846aa55fa08594c5d9aaf)
(k 7 11 0x950c734a9c4aabc334d2b348c141faaf4a8c72544a9faaf48942d51054d9862859a3344a542c32523d4f2a790850982cd26a4d65226b39159a2b54f2af4a8848ac9e5873521222d9a61ca41f49130cf21232110acd94a9c46cab3c8a2ca52aaf8184a68a989172569ad06b2af22e82b34948859a935a0bd4214d59ac2494a0a2bc8515d34a8e460f52bcf2a39aa45668d)))))
(br 121
(br 97
(br 129
(k 5 6 0x16254c94d68b079488a547858c951623c869ad4f2b)
(br 94
(k 6 9 0x2561464ea6ca2a44489468f8cd6c3b877959534ad46284a34793523d0d0f7b88a92c68b1124e1dc5f7bc6517370a386a2271)
(k 7 10 0x12d444929058890596a2492925536225d136518a110e51cb42ec466e49d3392836a1c750a19797e8153cd45656252853a04a9102b112545a965a1472b5792b4cc96851a24a9998a914a54a2e6f4588c345194e29c51ac4999279a92729b3392aa62210e5388b58ccc4953d8493d939b44266e22e66939591a656a350851cad5ef9)))
(br 102
(k 5 9 0xfb4d5291462055e216aca548b528a310e4466e92a6d630d07f1ed5f031459b9115189b2555ef9)
(br 132
(br 94
(k 6 9 0x25616e474515f3514648d620d723ad97c508c722c22e5e8f52845cd453cd61ec63aa66b2fd6d2b5183a916a925a9a9119ea8496a8a9eac53737)
(br 134
(k 5 7 0x29ca0abc5095e26c518713cabe56f912b10b37ac89b91ac42c49c8e32fac8af23443cbe6aa5)
(k 7 12 0x2c55d14a588876acb44bd4a1172d6acd41ac7123c8b529624b5521ed5e0e26b14a4686d58a2d4f030d512691a6a8d53911126d5548d525e8d579352469b8ad9ac8b97d744ad472d528af11aa725a8b58b1c1527d2366a1115491151d627d12f52d4757a364a444a7112af0bf29d0e18e5d57a8426cbaa387d13629d0f2b88ac67af9)))
(br 87
(k 7 11 0x448f25197c5e9f242d2b869c4859369517a5489197d8e445f22b67b26e9e7d0f956cf614d279582c68aa94dc9448d39434f9989234e4588f30da292b434f931c5498e869f3451cc7c98ea385895aa50d3e536a710d3e4bd3c84be4aa94390b21a929f218e8d949c52afb)
(br 147
(k 7 10 0x12514647a2e5a3eaa41ad461466f479372728c97c8f45af40bd47cae669291140c34af49acdc9aa06969394657a951532545a943556b11192cad522c42c64b117c83dc8ccf517370de955ea6c45936416560d64e617352232b1291e66a41656a5639117c8914ae06a7)
(k 7 9 0xc70bd8589595ccc54c944ae1a1226b8183990b489ac869e58ea712d54a1a818accb58e10b3c8a7a67393497d7a20aacc350306921aa7c165ac753a2c14f2b5488d0a996c14aba5aa5868a17c8954dd7a9b))))))
(br 72
(br 149
(br 156
(k 7 13 0x252a711a58cd43ec9a53a0466962951174aaf45e8bd5982f6133706f5e99a954954a21c2948185c9d4e294a72f5868f26e929350d31153937494588f582a223d66aa76386b10ab129469598a54a9274247a8a28d25b15c63849865051727b0927ac335cdc12cce318de955ea8c3d42cd5f294684aabcf5828cd8889299ab32554a111998a52be82f522282b0d7a71)
(br 123
(k 5 6 0x42d231eb0524f2508d10ab14b44790a6aaf64709)
(br 68
(k 6 10 0xa50a984987111ea58a523d50930e22a315285152d50d5a28a90b31193896a7b1184909336532524236952712629399a95)
(k 7 11 0x12910a388956acc47dbd459962cd17a978855889b17aaf6ac242f546284af6a851af45eabce2c322e538a7948a99285297a2bdaa950d550a9e620e28ba4ab32b223c8594a9d9a17a59d0448652a77a9571532d252548715ed142587145885354294da5e9527135c0d862c47a9aa9aa343d525519ab5d08d24aa5519632d1359baf61323))))
(br 156
(br 94
(k 7 11 0x14348c8ba6628cb191a6c8494111e51c26468bd2c4d5168bc2c8da1661a2e12730e46187234468aa3459172bc45bd48db0efe712161ea28d372342ea612924cbf7aa2c94a22c39087b28cfd8bcdc4da164cd0b415179891b1170b93a543e882a6b33938445427b129445161154a579c426c6b379113e86715c9a95d91a225f45a8dea40d1b48d11232246a37acd61223d530af94a227e8a5829c5875b)
(br 89
(k 6 9 0x33466c443e9fab39162559a8112d26a12494a766ac40b635a9d0a0c635c8c35a4b35518aea4281c8ce28d2162546b5191b42d1e23efd11b25334e2a5)
(k 7 11 0xb12847eabc2952617e5886752c2e3e10224c6746a9c33a95ea0b2cd88a2c3a838b346699d4e28d4a47c1659b1158809acd4dac458a6eaf0fd42a9d0229428d4acd042d4afda2abd2b1707a98646ca511538215026b25295578951c45f92a979868f5289292aaf10aa758c0c4094a20a35c84850f5909093d66aa3468414f62166f51cb47d09a97cf65190b82a355e29c17d253dabc2173535a8d62c7)))
(br 163
(br 139
(k 5 8 0x25b090f6cd038c24cd5991b53d3c0fa5e9ac2f4d709a5a36af1f6c3)
(k 7 10 0x23284c8d0510e5787161ca4236c3948c38c82848e7bcde122bc7da36c307b5b6221b4bd6ac25523d4494f733125466234b46c42bed6735095378b32a64a35458a22cd14a59bd51646c669ea6a9cc57c8d4e1ed1b06badaf456e5a56d7a56e228b61c848488f6187b1ad5e18684c8c97c448486b6190957ca4e24a8b10e7291620d27366c454f03))
(br 177
(br 139
(k 6 12 0x246a91524aa24234bd3ecbe071359bd2a53a4b2911612d35a961641442af491b55373125a3ece253a4ac32b228c45acc91a9c469029b94b345393626d7a26e6b11a5897a6aa6c53d2e5b09)
(br 129
(k 6 9 0x8b05e9c45ea3c4955ed5358bd1c45295258b5517231259e909494f625e93dac2554a89186389ab23459437dca43368624b2324a53cbe8a33435a5ec34267b11)
(k 7 11 0x38c8e6305424a2923389239b891a2cfb4aca448e12153318294d4f47daf6524a5059290549498a13230bda28a384ca6bac714d2f64630dfa2bc8b30e0a2c466c1459c45124b50b246d50db05099cb53d61c448889a0d591a2cfb2f88b3ec56cdec338af5521c4358ee63d6c1ad5e66a5418ed54d8c78599aa715b3bb0c6a93722271618fd4459a2f4b3294a77aa2c3d49bc44f6234a538bee5321)))
(br 136
(k 6 8 0x15225f25a5c9c2ce97090897a8a71134b42e4e42c5b444d6d174361c85172121ef2529c2ca8b5f87b7bd6e4f03)
(br 154
(k 6 9 0x4d23ca5190a5a36a3528cd58c9433426aa5022a5291670958861ca57a8511224e6d5482ca749395e618c32caf45388b29e4e7a9b6521f48bcb612d5)
(k 7 12 0x12506d2f553211aa38a6653e4e8d8938bd4dccc2bd7afb638cd0fb1bcc35e9c446d4e61b564221497986bd0e2a510930d522fc955295ed581ca45794a4c4f549d8e3f4618a953b56430b131938379c6521eb3329a5ec9d8e2a42f5ab290fd3363e578adb0d7b5990c145e9aa2c4bdac9021acd50d62d9c54a14acd17a52a8c84a4cc31fa4a4b192946429aa9b23858abc9314638a951317)))))))
(br 58
(br 156
(br 82
(k 6 11 0x45c3891f0d1821eb214366e20696b0cb13064a3054e8b2ba28cc1969fa14f2f2c44591f0b86b1c42dfa10b63cb64e216af1a59a9511e22c93a54f2508e2bd)
(br 83
(k 6 10 0x79639110f24f542f914642dfab1a2abc285f2434fd40b0c8ba6a868b163925434a3a233d7cc24235164458e40bd460896a228b5892acd)
(br 87
(k 6 11 0x8140c91b1cbd0cd8da4ef909b589424d0509ddf226d7a6384d984c34284daf488936444d6c751cdc8296224df32507cbf512468f9509c42247d9248b9f679a288bbe59a95)
(k 7 11 0x4244257af51f223d7ac31f24a8c73e4f512acd6090910950bd442cbe22f3750b0d7aa305f7a99a6183d60a88c3484b1c4f50d849864459af9ad8a7a8a50b0c7cc264a4aaac0beab17aa317a9b8489b0a17c97aa36184dd16a326d9ab1))))
(br 149
(br 132
(k 7 12 0x1111f34515258d047acd45495e25a9eaa5362c4a96a8936091117a63a951e152571fc8f11e48d1122ec32b8c7579ad47371aa2c53d88897d153d7cc94356ba86866aacaf7c87ca830d2233d549c49a89a9ab5d1632d26acd918a52c457be61aa7)
(k 7 12 0xa92247d94f210d554c9438a4a7d8958b8792a54f0d0a790a4a45d253eca786be48695e21aa924a89888a72546aaa4ac952a52be0a21b1114eaf7cc9c829254d53d435f224a28c3babe1a8914aa08909c57a4366a25f25485aaa924a5ea7a146af86be68a20a5d25b231462154e2a449484a338c36b2c30afb48710b186a9c95ac83892aab0e24aabc86a9df2cd0a12266e15e89388869e54ef5))
(k 7 11 0x71254819f27d12b171521ac537cc944646aaa696a70a9908a92428caf453c0e4624aa90a7a2c642165b598b89bc64a2c84a2c95f2c31124dca78b8a508b88a9e064d52a4d457a8c4d606428b188a9df2cd2065ebd453871162888f59aa9e0629d3d25b170a72bca39b90f35549454d42a4a14986b5794647cdd7a45d351f73d14e24d4628d5e9ec95f309)))
(br 149
(br 44
(br 122
(k 5 7 0x2bc60a6c2f546204bd3555f37186186bd51905222a0c9c45b0d5628231e528d2f55e71)
(br 132
(k 6 10 0xa9439472d3344494210f3d548a96197455849a4aa344939038a1cbb3d50be44492d54b5424c9b5488750af45795650937253255187ca1aaf388f927b290f99ea1a2ae859a9e54e8d)
(k 7 10 0x9c88ba0a5460a72a725b252821633953834aa64b1112588be43e6823e64aaf2829a8894e622126a92f60a4953507d3ccf5f235486a8c9c88586a9c2f60a869c6b2c312594857a05f214e50a1c438a145ac4578c14da06221032bdf33526a9cc464e284c1162a320a710d221af910e6095f354091a950d222c8758882a5b2346a9eb2cd)))
(br 97
(k 6 10 0xa528cb114ea14244f438a8d3314e38d1542f910a15b51526bd444a538aa4429422054e1028d29452845d6d46bd38ce435552528a1294af116a31aa94aa64a89)
(br 87
(k 7 12 0x494a707caa526212875283cd65093e51a711413ee165162e3eca2c5cf2549511f620683457ca542948d38a4a0ee24d8e40a354e20415952a52718b8a57d9246394669145a09f63362e794ace45299a468a52364a1f294c942366266c5c66bed2a89)
(k 7 11 0x2ac8897aa311aa70939c55617a695188d06946ce54ef509ca2d4e1a44e57a792252a24c45a54a71391e54ef524a24ce24354f091464989529d16255124bb18714e54129c44953250719c95244c44504e2459414a84a9173953c2e4ea50ab28c5652952a544a90a52962a7258f94945894a4d51129672a793b342f546445522a509528a52a6da05d23542f92cc3e52944612a99292a87))))
(br 82
(br 74
(k 6 9 0x11b17a96c9c458792847155a367dca4ac8af1a59a2a6999e4690d74b09357bee8b17066c5d0d3497a3f43c97c7d835d162e491f6204898bb355e45c8b31d430b)
(k 7 14 0x50b1c4358250a2c7d98681a2e20469224216692848986850a04175868990d6d161035b5e83c9130b2175b6397c61a068b885a2e88b35660fb90a2efd2b67d88f85c358e42d5b5e9c452e2e45d8e2528959c9456d4b23c434f28d639021f450a0516a7))
(br 83
(k 6 9 0xcd2845092a691427a9868109a9f59a4a8c73f50ab126a40c3ccd4414bf0d103217a99a42cfb0c73c96d5e22e90a05868d)
(br 74
(k 5 7 0x28c45e0a45df3310f92971755a1626a7ca048d7dd141565995e819a82062e7dabdf2cd)
(k 7 13 0x2342e91a890499021e4599a8f9212c7ad97d2512630ccd409c51aab08fa225ea2cfa445353e41875b888af3d58e3e64a5d448f915ec701e66a5fad8c338af51aa322230d7a2f42e8536528b4091a24c424c794a2d7a5f10223612af0469632145b3440e524350388851a425d7c88b23d7a234bd38b0eb615e6199b2918657be64aa1))))))))))
(br 122
(br 100
(br 89
(br 133
(k 6 10 0x9120aa528c1bd460fb5152932830a59e4a34cc0452835a8d1a66a9c1be564a6660a386ce5230cd9cca515a78e619b3311e269f4434ce3987319a679ca9c2dab09e66a95a664e95)
(br 145
(k 7 10 0x55a9cbd0fd92a9492a54808450faa592855b34a55385ba9d2a1ee3caac39a55335307e946998096e28c4ccf422bf4a527a7d9290110a9694636a6435adc9ea5b254ad045193221caf9589292a995d8cd26aa4c95368d)
(k 7 11 0x14317a66ccc9e8ab7b86d529015257a4f46d0aabd4ad0499a921ee99256067b0952ec4aa6e667d84a9ee0629d432130195a341472b3ed1a4ad9a28cfb26cfe294cd558994f47daf492b352b530959994e255654cd2b12a52d4e4b0506da0834a9d9a2657a20ca74954a15d4492b4ce7a7bd04929ecfb11)))
(br 83
(k 7 10 0x7d2648f13d3367238a4442e664b4cd51896c2cdac119a528af16ea3468369c4b728ca0a0a267534ae5e19c319b437a8c7385b052b0d0872d895335560e29129e66a64af0cd4c86d438754ab04d625425532cd94c0c8283ea1a24c9123cd72f12648836c2d1f0552871216a34687d4348fa1a0fa6b10d1f64e7385b052ac7)
(k 7 11 0x7f244a32ec48aac578ee4ac347e9294bc4becf33253532528acac308e2575094ce5e4253334c8cfe2344a4ee416a67b25e4bd9a9957923247410469859a48ece564184fe3ba99114a55395ccc3a929ac846c8e030951af4424fb4692a559093ed7a0fe48af62214a7d1561f50d5287d5ecce0ac7)))
(br 94
(br 80
(br 148
(br 128
(k 6 9 0x24e9ccd434b1c2a94f26cda9908b31c1ea8e721a491a8e9a9849a95410c9b4d5326d90b0c30e6a4f6064f65709)
(br 65
(k 7 12 0x9ac2cd511a348ae258ce1a4792ca9aaaa5d6a94d444a3ce4639552eb54c33325e6688b2ec9b908bb42e9e09b2ac845d936cd99a6456e0619a09661aca64176a6a395c2497ab2b289597c48a1c9b0a9c25039ed8cba54cc7a795356c33a876353e42fb12f336664bccd3692f638d509e9b099308da3ccd43cb1e42c3)
(k 7 11 0x8b9c99c22c9b1ee667d89aa067b84a444ccf6bb04dcccfb488c313661c85767110e4d8c749933519333f87b93631cbf26cc33309390bec25f4d4997f09489352864988f24d87215dcdc42e724d5764ac3da9ebb4c89a8f685ce463a6a5161642cd525cac908999aaee6619c9aa8a9108fd14d285aedf695)))
(br 136
(k 7 11 0x84cf4849d490aec8489eb0e732b0859353dccc95879166b6c39c9350c39ecae125f0c35d8b4cad3222c85a5f330f21775b3092b4eb0e72711864e4aeac69387bacccc4be5686bec9592131e72c33c89592b43a4f0b25618642c34c93515958e7a0db3d61cae1283)
(k 7 11 0x11620d860c2834cc842ec93cac53657151354f64f014c8a52dc2566661a03359cc2c1211e5872b1213487161aeeb2184951872126e30e42bb4c8672ec34a168b15990a6b330be2ecb2c84e2c39c85f848a5a2d214e41a451a3e72c31469ea6a2ecc39c8c31aa9b23c61aee4299061d35659c851d6423d46c39ac260323)))
(br 89
(br 128
(k 7 10 0x92a3246858d54da2c35646296a991b2351c2448d292d694a1626c95919a5161472384a4422e4211693dae06a9a564ac4894636c9e162bc1bc673ea8c85976be86b4243f696abd04925ba1c25a4e1a53640d0e4aa2e4699)
(br 74
(k 6 8 0x95d25292529187d85ce485869918a0c8c458fb0b9c88b0ce3dbee52912b2949fa4842be561164ba3ca5aa0df414cc478de8b9c9e4456564ac19c6143916bb9188306745cac24887b393145aee5299)
(k 7 9 0xcd22d466acac9597679246359270fe4dc8cb211f233e8459f729045c9e164cc85c9cf71106933819cd28b4796f2326a444ad0b5192942c4b2a685c9d1604b51a2cf2174a305785c9c4b3343ee524264eb74888592c90aa685c9c8590b93add3283)))
(br 95
(k 7 12 0x2949d1299994142454e4e54d373330c49d1661c2e721870b80a8c13545c2cc39c87520d4a7910b519532dc859868b41893c2e02992967da164cc4da64fba98949a438a644ce521ee224d65e4a6a64d616a34585ad167dca60691)
(br 76
(k 6 10 0x84c8d114541fc7766ca46184d9188a92499b3652a3252098d4d472945a0c97ace2e9354452351a441c6420e36b30e5630e221fc1fc9f6722d2b91aec486564ad53242165477d22e4701)
(k 7 11 0x282a9a46272cd61a8c222a3356122120dea361c8e72750fb4255e44454d1729066d4e530951a0c6aa122123f48f61c8d470127a8a843b0d3a4a90944434a95068084e8fb1109d34c8d76c10f78886f4cc4c48f45931999a6464cc28eca1fa1bd1e699988f08f458dea3a0c8c16683119c86f0d209624a02a337c8c0962ba2c4a9bd47333ee521749aa221f50191a8e1291)))))
(br 106
(br 89
(br 128
(k 6 8 0x92c8c92ca41e521918cd49652a111a564da7e879154a1bf64249d2b8583f66a9e9e47ea541551a36c864699)
(k 7 10 0x2244394ea124221e4a9925219b292be46335129519a334a12664a2930b13657c8c33667294a9644a521529112672950932079266436b52cfba389527499242a50a52ed8c48542872be56832424a494a428352852ca52a525251ec43a549a867a48fd4aa95122429527b2511f4aa570b08b242734ac8d32bb))
(k 7 11 0x994a45386b4cc8c0a525937232254ec109991aec5d8915384c84b165221a4995da757e164830cd91c04bf50899142bf12334a52b70f2263234caed2b2124292891169485872b26a5667b01918fb24aaf19a2ca4233602c394823ebb4e858df64aa44a1aed4a50ca57f032022254e12a9152890d6495a030b44420c5bcf4ba1872b46ca542c7))
(br 96
(k 7 15 0xa080d67d3366aa785a64aca821332d4553550616a514f050a79c82566b39272832ed4a28429516a72725183ecc3296725f50852ce48953cac5394252a0c5094abb8882aca795976890999dc5d94a8b4d845ccc4cd0a4e94b2b538a717652ccd2b3982c343346d4049512a668cd254eaa74c95906d3f4eaa752c0c12d435433952886a9c86a962206986a9c436724da949ca560ac7)
(br 89
(k 7 12 0xb2ce427429f1f7da56730b1225d93985a344952a53892a122ca86020f622cbaa14192525490a6aa15d890a93331034ccb3252465196ea748819e16830954888b2570b41ccd0940ca4539061ed762dd010518ce6991d245591a3d94734c9452481809f446842c8cd2a748c14408d20f6408d28350855ccd0b03ecccfba49ec9589487b99ddc1ee6765a49a52311)
(k 7 10 0x948d2a72fc53894a22695fa742ed295fa6410699948bf13a4c8c319cbabb88a849c8bf29cbb8285fa06224e406747b0e721ed771150c345781ad16995d861a654e17e5d92540586a116e1b532a794c0c5d8fd2667dce5024e485cacbb4c9231bc50aecb72040d6599596b137234cd2b24b035da665295))))))
(br 95
(br 102
(br 80
(br 94
(k 6 10 0x1aa61a3c4ea1c9a9fc26a9985a22524959489522d0930e726708b92d2a529594d51105d9b92b296aa444a83db0d1e14a9893284cad36f312a45dab01)
(k 7 11 0x11780d3481a2e850bb3da542ea7242cc319c61bcd0a10e858f7394acd48188b928aaa2e81a564b4a89294f030bb9ba4a8b0f62726743a4e959aa6492a1a24f2534935495321a4929ed6621527514a2cf43ce6f0d40c444785461af322e8691721b2f4daed023cc8590b94aed2a10f114a50b59a944d9e68092b1ed2a1025b4842ea4428a5d2062f01458496528724a8bc0566d5))
(br 94
(k 7 10 0x27aa309ca0d320a31f355389d48ba16a548c645289d0b28b94961a12a340c3424652136f32330b0b248ca6663e4f30f67ba45f6136751363f8f626c7b55e72918b8186632906f19d473d4ca54103174d9172b282b0c8ba1261a054701)
(br 74
(k 7 10 0x812644954a42d332923245d024ca52d5119495aa4ac39c5d259490b45c8bca47d94e9c932f928a22e66908f94ad1748b565a6922e2cc3993648c5e524a5174c894acc80c5daa8525e22e812666a2565da9445976991fa4ca4a69948b724a8bacc92a3210ebb94a95aa29c5da56fb16e5dc5df303)
(br 82
(k 5 7 0x4650d0fe30e062261a811193892920a49652691768bb548fc2d12b3)
(k 7 12 0x871d51635512a728c23e34c149cc4445e028122e618d2f95187cc0c2dcd23e48ccd5113aa2d4e1ec8124a6922240a6d669121a3e8e2355034481a64a86c143e9038c912d51124652234a221aa9181be516598d520640cfb310c128e6a5260a42c35029d092c444c5258ba25160eb3d2aa2d89a8b1f5117c8494f338844a2d06b729e0699)))))
(br 94
(br 97
(k 7 11 0xa54f417d531508b4894a3cd524d515518a5354e31901d666f30eb375196228cf354c344266aa28f312645cacbe434528f38a9248aa8b114e43c93a48b56921b47928c356568b9d49a9aa912564d91ef39b8f302bca68a445299ea44e2a1059489354549920a9151884cd46a8551946d9aa2c6a8d59aa4542414459429386598cd55301)
(br 132
(k 7 10 0x27a20cf38a86ac5c4dbce327d042952599585894652cad0628c97a9459e669ba569b79c344d44469267958a525e3dcd52243535455e6a11178a822d325487b5086d58a6c8b91e94a466a26c99245ab01)
(k 7 12 0x951c4a090b4c90f6712242d06b710642cfb799225f0f33f9173ed22a112a264fe1167ca6506254414f93e8d5508f94a9747ca0b394893314199d9cb2a6614b3390a3e0dca58ad4c9e90d99a2b2b79850a648b1150fed5a9aaf1780a6c9c90d16254c14f99584c917418089510b9c84a8c30b95ccc41a654a26b010458f6f74e52a41445a550380d0444529508458f6a19a93182ccd2327)))
(br 106
(k 7 13 0x1f29d04ea568ba265a8b10a49895a2e695da5479a022450145a845da02b313a2ecfa2568bcb4fd4a842a0c4483fc5d2934aed66a52227c8b35288b2ce022845090b95a5453892a2d42f9101a0a4a285170348c9c538f90da3eacd3216681a25011f5622247d071464db031065dacd4b0909d7c89112b47c0d4a10a4acf34ea049e8ce1752280a2d42c3)
(k 6 10 0x255f30d0f92c6560d32b4ec144084085d9a5529d2560b314241f662818bb4643a97725549054b4fd4a86912b4197679a0479976a92162730b41c9c5d93579c261aa5))))
(br 89
(br 102
(br 128
(br 130
(k 6 8 0x292d54d9251a485518a32154eb123e1164a21490a8b1f8b9274b412d2334d254e910b19224dce62ebd)
(k 7 12 0x10925415e81a3428ec69564c94508909219ea854e84a4ad50bd3f52a285aa14258a14951624852350b554e27abd356122c4b1a84af27aa2c0e4b290b132450b554f0b0bd9c8acaf52a20434a161ec3daa6859cc8a46a5494ac68a28426ec6b104dcc51ac992842a9c3b97a9b0a3a2481a2a54486c61164d97481a2a85ab17))
(br 100
(br 74
(k 6 9 0x3ecf7032f449df2852661a4a31cd4e06951ce498a162f2d1333ed0a4ccfb5ecf42f5f247c1fe9ebd85a2f0d14958cd22362e0f68540e5325)
(k 7 10 0x27a91105214a4a429aa9662891054d89b58882a9d1223c21ea6859234c6ca7113353838a9e468b8692be168952c343487d3d93d1ecb29c48a06991a2486842916924ce227115e42d4d4a4b4819c47d0e215e3fa8d13174a51a04da4a4e1dc519a48540ec689122429f56325))
(br 72
(br 146
(k 6 8 0x11b3522e2148dd3d6352ca444a5214a22ec669a4c14b1acb11088c64fa48d2924258e930510a81cd512b1)
(k 7 10 0x10520a9a8ab42be414e857ca0a42d4a8904f50aa79497a888fb52433a9c889c54aa10a7555f2588b12866a162651168bcdca9a22859f683155448caa71c54b191fa9c8fb428a4c5e522727eca54a5944e6cb171179ca330b02599e2f295e84a5177ec0c2ad4e7d9318ba144386918c615baf5f295))
(br 93
(k 7 10 0x4347135492ac426a893d8e226a8d2c64a16c71225aa9d1aa24a1a49a93692d5449090ff1721a2f6330b1174ce1a92c44e2a508120e6a2c5292c7119291748c2362e85a9452c44e2a10718596542c3dc5d7a42c1129cc5d027b9a88f1027b9483d92c2be2e817c91922e99ca412c87818d28904b4ff498b9177ca05aa95)
(br 65
(br 133
(k 7 11 0x2a621aa5aba96a71fa52bec948f243ccc2f4a199c9c4e97a23e812f52a4d54246423e899aab30d0cea152d3caba6e3ed5e0a199ca5212b29493916240d5e6b1fa787d17b33145588d2a793d5451495146870a315d7a88c9e6612d1111286a954e25444d148715952abdf72b)
(k 7 10 0x44529bbccd531424e888a855e1336aa8437a0a9daa943129446c7330d258a0b2745dac44a4a1172112aa3c65f214758c644d672a188d2c5289d10ea1a389a9aa9d255f2fb0a553a12225aa1aaaf92889089a99630d1632582850b562213b0d255f32b))
(br 51
(k 7 9 0x214214968953ac414994c94a744a949a9aa29511354e210e93ac444b564a09aa2496b12954ea1085d654a5e92594894c8c43a25aa0af44a1a225f6817ca540fb250554490aa75884a4d229d6285a254a2941c54b4914aa726a296532550929044abca185a944a62ebd15e1bcd25e84295f17112fb40be52b39)
(k 6 9 0x414d52f46aa24aa93729e6a4f422c9b491c491912a76aa844a51a6a92728d632510215f3507f8ba05259490b22f295e842a0440cf41f68142cd5f24d490a4b2326690a05aa95)))))))
(br 106
(br 132
(k 5 6 0x7d2f491c04449062f57680a1c5e87d2f5760da891f64a26c919f43e86d4daf602b1)
(br 87
(k 7 11 0x2844a8f945d434b1430b099035c8d4e41a849093d4a58e959892527a20e529504aa7aa791906a1a2cac9289d3e83590f3124243c95322a47ea643c9521ac67246734cd152abb07d2468d509212427ea542566a6388d2f64327095a5652484348ab5985d153301)
(k 6 9 0x95223250e222c9d4a52b31102549322657abb13250891a2d7a090c8d2945a844a87eaf51621d0a9998c04449212566209295133214189547d76a5)))
(br 94
(br 132
(k 6 8 0x26b233e42ee471919252895a0cc951c34444b19a89aa44455353daee6e13d4ccd4888a343c54a541a8422cf728cb191a2a1574d9225515e438fa4da166b01)
(br 147
(k 7 9 0x45c344886745932a12925245995882a16a54193541522649f48591b12952c2e7209952c2cb5be65628d9210b3e67a7d0d63e52933a2d22950af2466a2548b1168513241492af1234aa6a2728b82a468301)
(br 152
(br 87
(k 5 6 0x13301132951321f60a50499918c92ec2652b2b8bd9c2150538885414fa51c7d9325d1bd2af9)
(k 7 11 0x42c5b9428321a3e942252614aa2c4a946177659187ea56521bc7d0fa4aa2e0b6303e9154a52a793268248d2909545c14d21fc672453909533aec478fec985d3ca0939324bbb2a0a1229594848c64792324aa66168712a41495489052527112a995d834915214954ca2c8aa860212a3e9fc8507f4ad9d9212abb2b29112242b25f29b))
(k 5 7 0x651c47cc3434894d9cf2253173ec9210ebb4c87d9333d4a5f295))))
(k 6 9 0x8fa5a3e61a3e43792229c48c965b0593a540d285cb4968a9a17513ec16621471748d054242c60b27928a7c2c478e24a92482c961aa5))))
(br 83
(br 102
(k 7 12 0x529325b99295909592c4c986c2c81858cacc986c444c96214a95304c3338d528b191630d3a88cac49ab0d224950d24a86a55931715e6485b90a6acc512354ac9d41cd825894561d1e324e4c93049cabd2a30cb706f4292ac110ab10c14e9124ab261af90a16a88fc856e28b49284968b78f94321588b72562de2ed522ec94a8215172312ac915e5b848cda855889564ca60701)
(k 7 10 0x82cc50930c2558e7e8a2a132f86a940c186a549d2966284b240a595a55822558e2a43eb04c70914498eb184896aa4488b2a858e54cf45091228b3d7ca1d86186828fd0fb0958c5c7ea4e57a544145155e5264e9506b5792b84ac4fa21658abcc37eb1e02d5))
(br 102
(k 7 10 0x22e6a852c35e6b1135355e6bd106528f31aa9109196911a2a42835eb0c3b92a2062e4449aa042666a959589aa044094a9579abc56642204a5868294994ac8452c36160e2a51329516252c962e13325106435024950d45a9622102469dc33a2c30d028f047af48b9b8c341a4a4aa666abb)
(br 106
(k 6 8 0x79b1c6089125ef35ea6c9893d3deae3e51720c21d532ba28836385ecbd250a92ecf488a5a92bdd22c3)
(k 7 12 0xc311731d2a86a9441922107655d8bb8590d5949098f1579a5220c9122e7ca5ebb22a4553590bcd3624c8f1f2889119ad244466a4462a86cdc306563e44d87549cbd7614b0d27a97cd5157997c948ea52a6a18ef38a82d98ef386a0e1222a90bcc183371c4eebb244388713b8bb2fa4c4d5228706d31c919e9459789aaecf390a3c4265a5293d4368a257090f3451e7219a86d29e9bc84c78aa0d86bd)))))))))
(br 121
(br 102
(br 95
(br 94
(k 7 10 0x9721a5ca8c8b868a945966299286ee12a99579fc26e561aa9b8fbdc9688f206420b990a2333256658b94dc7eb20b94dc5c344c341899096d13fc2c4a9965cc7e629d09d829aa2858668837a6cd18fa2f01)
(br 104
(k 7 11 0x224c52748528442a3eb7129a2a0a1258f94265a5ca3b184a898a866a82c2c65a4abb43828e5b0b61a64968ada4a6b9484a5466925292a8503629530f661c95ee0e72b3ee3e10626e5b43825ddc7c8a116eb2873f89888962ddcc30c68bd8d472d47e16a5)
(br 74
(br 106
(k 6 10 0x132af1252bc94a850e3dcbb14251c8bcc50b579fd324b099579bcac9090bb44cc5018b88bc049d2668baee42812523dcc21313f9254398430ca57649498c5c85bed030e64dc7d12a5)
(br 82
(k 7 12 0x7521a133210fe43c5c85c34c2bb0848d3179690b86b141f6608874ccbc7b5d9097b834c258a14287132af85cd48482252b57c2df631413251cc55f0b8bbe4858bb50830aee920af859fc57a24bb98860c5d0962895b1430aee4b29)
(k 6 12 0x85a1c45e17293e4a3a2e27a0df6598abc2be632d859ee16f0b216892ec1427f2bc87858a292d77551ee5d837abc8785cf4a396f259485da6c9785b25f2122e9ea52875d87f5145d9133185abe6a99)))
(br 64
(k 7 12 0x1314bcd542431501359eec3014aaf32e160ea999ec851262be44e9494d511216fb4254a12b9ba66c53dc9b9069a9f226f5988c2d870d0af6a835cde522953535542142448896aaee9214a6aaec9a9aa9d10b216f90b657d154a9a89d47ca16aa266247d0b216c311199a3e3e4569435985a961a0f93f90e7113643cdc439334db0d8a3560317)
(k 6 8 0xd5043aee6a4dc50c965299061928875d88f62a9430d3a20c7921a81a24c55288195e65cc4a2a6ab94c8a532cdaf9)))))
(br 87
(br 98
(k 7 11 0x28e8d30cb1186565630d186564a528ac386823556a2846aacfe5f26c4dc062e81117408791d46914717496523ed09272435f651e13590a38b8a392ca54a95095848b910ba2a562e1398ba247d8c6222fba29c49aa8a95528a522e9b28d6256c939c586f9)
(br 101
(k 7 10 0x8d354445473eac43fa6458c348482ed43353553286a042e49e8ee890759e972bb4c8515729958be44e87dc7d0b5b925949f21bd292527c93556494d147da26430b2421fc31a1e6a12f7dc8498c8df2bb4c8262a2c84fe9924a9d1021fc92a52874caedaa95)
(k 7 11 0x24ab10bb9aa0422ebb52a544c9921fcbb6a885b261a295452025db0c485765352380b54a28bb275aaa48d580c5c30d761594eb26170d40885a945d92985a64408bb4cb552aad1474468a2ee6a222bb2dc45e16c92128ba4ab18683ed143ecf44c62e7dc2c8b932bb7c885825f313990f215da645b93227a995dbe52a11a4d52b0b117519173ee429d10a4267a828a3c5c99a2ac57ab9)))
(br 71
(br 98
(k 7 11 0x1a50335173054461a53c7924b292e4295164a87136c26064e50906792a5a17d278fcd434c1481a3e4954253d01254a2a9e9fa9a5f34ca5a217238c8c5cc45f2ab24a86935414559462aca3349022126952b465a4a4f929606212349b49b8d281095d64d30d3e622c3)
(br 92
(k 7 11 0x26a993243e6224851143486a233513fb296586c157a264c91f61bd36bd8fa74649654157b01028a82c9df2b7458f910537af53641482be484a0a7c9272f4f98892f869d556f71a2829f221e2209b21e6b03125819457cc45321ecf925592bb)
(k 7 13 0x1355eaec2dc94a22c33546194a8923e991aa4c9929590861c143c987111117bb261a2644457680b0c3d9324090128f2961b5606ad10580846a940699fcb51f358f945bdc1d50555c056e1d43c9327ca7448d4628e0b015e821d2a2b4953aca447cd256c148d12d4abe47c8690d3293e52a56adc1a65a81942c31f62d8698f895495422534528b2581a64469213aa0248523187354eaf576d1)))
(br 91
(br 101
(k 7 11 0x918ab265a27cd3c7c92d68a222549a92b33176d190813d326909d2f8d698a3481ac64a444f95661b3f05f1a286a1ede24b55434265f3319f87cc8c46c969e7f2c658d5393a1a2b458c9492a66062644eae57a24f3524b294a84891a4aaac45875224de54c9faa6732174f3fa65a31f)
(br 104
(k 7 14 0x40428cd6858bd4b5ee1772d1ee5daf4bf4f05e9ad561adee11321244bd8589917d773f099969298197a7b8591ae0222e9fcb61613185a02bd252469f32da79fc4a4a32ac56cfb44a64ae4b496d645d8ee2acbb4aca490cd4d21763b8779281a4d6298b62fd142fc952b291125c9274acd4202ab3bc151a0fe94ab32d048aac7f9fc144497253d274acd6171f)
(k 7 11 0x11112530e7e7721626494a0a8945c7c12b292524c9932d8592d0e68b5898717192414b1429050feb13b905116b129ec98f822e8a79326230d19222d6261c0c10142cea4eaf69e4ccf71eeab0835ec2e7e2ac2c50b9f8892c50b41a2c928959abee3eb9)))
(br 75
(br 104
(k 6 11 0xfe9787594ab44163eb914221d96bb0bb3b89d20a5dd1434d65278f894a7596ab13aa5202565458f9214bc2faecf740432ea62eccbb28752ec90a74bf1fb1933196f74064ebd041af53a28576c3)
(br 101
(k 5 9 0xbb3e43e576d51f24aaac285ee5d8354fa5097333426020d2b91215cbec3ba653abd)
(k 7 12 0x14abb25e4f63e4eaf49e9219295986ac422f595887b2c50b6492d0a4ac63e88d145281e6234558c342228fd14aca130d589b45151224b1f4cc85163541d48f9ae2e21442e1a7737b252aad0be24a4d50590c7c2ee22f94c8bb1768290af91764963e9564890c44117a1d1622f910a4464b0d12550cbc929254164215a5650a8b86c7d621592fc35051328bd1486a0a9a8349ec9990a757ab9)))
(k 7 9 0x1564454a495630d222f9097c35622546f55b2c4960648d117c888ac455b261ab9186d11f2434993555a494f910282a230d588593e49914b095e8a79dc9b222aca1264c3492871848714961a1c5117cb141b64a495098690d22246b15f2284a79f5095eb2d567f))))))
(br 132
(br 98
(br 95
(br 94
(k 6 10 0x8f24c07f95a8d2a143374892c429174888ba45265f2564dd0a1ac7b47b0c24c7f9595b3d81aa953ccacb6af096d6c9522f332832b2d92b45e6e9b)
(k 7 11 0x4b4508a32bd0d44be49a897a8f257c860cd431d4281c94da31d5a2061ee2e9524aa91f69795b3db1cb28f63ee5e23d86d1968f91434a893928c35466e5450f3586a9431c92c0c63cb54a5785295ec756b544b5524b4958b84bcdb250db2d4f60612a7f1ec4ae7a936385085d1b5261f6233d7c84392b5913643a949e8957da4e1ab1))
(br 87
(br 94
(k 6 8 0xa3a8c46926b11599ca2a272a3a565a24e88a44799e91451c91d6d4648d47282349236aa449c9aa794a96c45449922b93c8b910b0151c9186f95d6d46c9)
(br 99
(k 5 8 0x22496a548d12b2ace251896a1b594a52aa51265599611b5d0e32d4ab54498498fc8ab1)
(k 7 12 0xd5122c92c49a88d27a91649630d1624692b177178694749e7a2c45b66a4bc16345b9d1e4a8d0b1958b148d2fadc3451d6297cf4c6f928e23c93388a72ed0e2d92b43486ac522a90875044f52d24ca51a4f5f225292a34566561c6061428d8bcb448cb638a2b0d52891196875889292246d7495871819478bcb5aa95)))
(br 71
(br 94
(k 7 10 0xab91a4e9526a4d6469b837d0d374d93593bdc4884ad651150893aac9b5ccf418f2349d2a4ad2351d15519154ad279ed7c1ecd59a9414d62a4d64e15695136a391d3c63848c353d2288aa6c2797d9258cc949d2a0a331eb70d2573d9b941515391933d45456d3664cd5732f)
(br 136
(k 5 6 0x1ee43cd4c70ab7bc0c28ca5a8f25468c32ae7af9)
(k 7 11 0x46b445cb1c31e5f0d063cd51a3449ab1d0d5288d4f452a9695a470d7ca8422daa0d255b24d51aaa9958a5156519522b4eec9869351864ae4e468929a45b51a941dc8da59ee978ab4ad46c96887ba34a307b54b558f2d12f618ab1862ae5f294693d2347b9f4c37c87f2966b28e94a54869f2235279abdd4a079458da4aaac7baa4515477b92597ab5ab03)))
(br 63
(br 99
(k 6 9 0x2acb117a1973758a444b5111c54ea50a15e8afa6e8b588fb1627ba2d4a2c5565f14a588cb979cc2455a5e891b2c8b5888d0b19697a8b528890be52a35574f)
(k 7 11 0x22d2b0a58191129f2532df22957aab1aa40cf9435623e4af8da4ac0d4a28448ebe97cdd7a9b2227c91a6a818e1a4364645cf988cdc32d174a865c45f286a1d6234446858c5cd19687121e1aa11f31109b9b92f0c6b1568e303528234ef0d345111f208786a7af94ab2c4890d25f254a8bb46c0d92a7))
(br 99
(k 7 11 0x1465f0a3529c48ba47631462f67b270ad5e8f7528f7588a5196b153850ac448eb6bd51891ac41749697a6b4ad649acf5560f74586b51a06a511a0d6a545af4294bd0e2d54aaacdf4f15b5e81bd22a50ada94d68d53886a4a9e93d399ad2b49893284bd4589529c498e61bd4a715585e9628b12aab07d5883e8e6b19e8434f239ac57293a4d972f)
(br 83
(br 151
(k 7 12 0x1170d125528a7a8ef94553546a7a24ab186a842144698c48d59588609a54a8b8694f12217cce27d2e2e4a445a942ed1ac968cb46aa7a2c4c95489312359122c98693d15322e670d087868c99e9b5f2cb0c34685ca2c7952886a2c952a5621868d15a608e2a50939eac4c936838a94b116196a1a92b252303)
(k 6 12 0x8d1f2d521a48df2b10b13dd1634486a2e9522d42254f781a94468da2354645cd132c7bc0d22c91464a8a314a913886d11aa325a8899691648ab0869a28b9a592469ab2d14a245930332e9e6f))
(k 5 8 0x4d8bf2d32c142a52ae6b0d344f905894a8b869a250836be5972f)))))))
(br 106
(br 95
(k 7 12 0x225010f70fab136c0c030bdcdaa592be44c95e2247d588539ee499c4891ee8a9f4fb52b1c58894a8f25ae830a527da9c8baec5550e7dac65a9505dabe2e0e6cb2bd8e257013dc3794a1b5272981ab4126ad8a8af809011363ec6562bd)
(br 86
(k 7 11 0x47cb4c325ecb2bc2c65a29c4aaed5f170958085464b2f5d89b4bd621fc2647b205228f7bc0c2be9251d4d4be328b96280897a3c3cabe2a08f2f93693a2b497baf42be0217a5799715978bd32c2f4cb2f8e640d17a79fc65cbd6229f29117232065e9972f0e64bd4f379033da3deec7)
(k 6 9 0x953e4c70af4a893162579f58f010f931c95558a70989ce5ec7549031124a9012269a14e49d34fac75884a9627d578f714d58c057acb)))
(br 94
(br 138
(br 95
(k 6 10 0x13531ca5c5c5c9023e821572932c4be61858d9d174dccc63a960ff174d85f26d972f15e4d89b3f98624d632b)
(k 7 13 0x23c4596e24c93a56f7378a78793dcb12f9f4255927ba6cfe1ee3cd34a6a224da344dd04c34784a906a530c4b91e9b07f284793251e3252e5f9785051a9528c518793246497cfe5dcbd5ead15a509624da9e26c43545b18c94da5cc797b2c26a8f5188f12a51abc4ad1e5798f2f499494ac9598e19249c352b47cbdee31ca6abd62b9))
(br 128
(k 6 9 0xa09965f9a28528211f4134646950a35b851ae451b44de3449b3f8a3126b9478a35787b30c3f8d650c5d7f35)
(k 7 11 0x8f2bc4355a17c8f689972f0759996e17c9b3f91e57a5412a32e6b2f8ccf45f92a17cc70bebf5694210b2f0fe5f8b957cac2e65e51495638810852fa4d7f3386ac42859625e6185f9f4a117d63495684a89552985a213661c6412f4dc652750b2c8c8a128e9e23e4e61b466a23cbf29e2fd3661cd44d83aae51e1169b3f8cb63cbc2fcbe282bf2b72f4dcae1af7)))
(br 86
(br 134
(k 6 10 0x26697a5b1509ba5f037b92faca9442a5a6396e24d0332c4da5cc7978fe12a8ad054d5fac49692f658979d67a19733589ee4bc63d0426e5ecb0a33fabe2ac9)
(k 7 10 0x65b1d030f781847bdd8f110a35487f818af27a97a9c4aac58ec9030cd7037b861bdc61a5f0332e5229c47c0592d12528884d98657aa59225aa71926f4bc649fcbf2be2e234b130c50a22a516e196b1a69334ae22b91ee97a2e9587f23e2257b258f15))
(k 7 12 0x96afc9792a17f1154897a6aa6a4d1163ae40b6bb5047bbe57218e3f8b2cbd0ecb136204e626697d950ebf25ea0863a4cb71f9232dd2eb958823d26b9021d76a7978b70fa3992f43936b13fb2d922fc24d723245c98264cbd4e4bc24e5eb95894d29ab15fccc5f84ce9aa117e97a4d73150214c1b2cd422d872f2062fe6a97c945fcada20ab2c5274d142516072f5cbdd4b0d)))))
(br 97
(br 98
(br 87
(k 7 10 0x7c952871019a97a49df28b8bd2fc46c14935705faa5121e440a1a5eac51a12f21e1a7ca045f8f2bd47d1458905216b186853c5c2c48753c3502414ad0bb239132d0a785c35524644e57e3c9c482c057a9115b958538b12268b2b49df251c3ba570b25e0e35995d6d7aa3)
(br 95
(br 162
(k 7 10 0x14e8b822546a568829d0252bec2254aa354cb48b9f210a29512a31228715b9fa6e4dc8799a6d531112b35835ab51e29442a049294eadaa537030d23c8e29b895cdc714888a9338cd6c338bf374d838a8d1ebd)
(k 7 10 0x22f2d1f255d02a110a4651e405334daf40a79aa0436a95370306d508409b50a1012da850e27485142819b442af47ba1a2154ea94d8bd101509b51e4b44d9d488a1aa117a7117b011526889b4ae06a7488689a425a9154c447ca84852667d915ad8adce53395af54759))
(br 71
(k 7 12 0x15915928e6a28d4a2260a1467764cb45185ccfeb3111275193d24ea388be48686792846a4f2f099a94d3050d20e359528ab4ad92a396b443548148929113113e4da0b99a94b2597c0c4542e523193c90d21a8a9a47913a48a6f1926a26b192eae65e07927573332725ca460a4b53717b968b98acbca7a6e5ca633349c7c8d23c8b998cad46bd)
(k 7 11 0x28486cb4564a1868a168cbc5c8214429b622b94d96255911564d13e54224a38cb492c45533f0c9146a9256d1968d13e49ac5c869a28ba8410b3568863136559767786a2f2d40e9e08527c5c318c9868fb8baa44891a42b4421d524b535295a2a10a92150246894a34853686f48c0e5ea7))))
(br 94
(br 95
(k 7 11 0x44482ae44d64288a84284b9b29174dc645088f26d731515a50933aaa1a172970fa5ca6c838aac48b93526b190f7150a1aac5e6606b82c851595c0445519143213d9372333322a2e6433f4dbdc489155492b14315142284d21a5194dccc4b871479334845c97ca3be5070b4ecc42951e4b8ad4354623d720d6a32325ca6dee20c1961a1ed7297065868fa5ca6d6345)
(br 92
(k 7 10 0x49d150be3685f9092137885c853397a748285f3eca14362a97ac41212fa2dee10a8ad651158b1c2aca528e6a8089aa8e2a4cc466663c9275184be675990cd48590b26c7b22e67050f20ea4f1e6424354f51c553a8f)
(k 7 10 0xbb98a4f2f028eb31558b1c355154e89fc85768f06f80885cbc48a5eab0de2fa2dee1165f588244eebb5791912224533011150d7214ca322931520b213caed1ead202242bb7b893cd426a7590aec908a38c8a54ce1a24f3328c3cc866a9d12782c051ed1)))
(br 106
(k 7 10 0x24211796cbd527c8af284fb63a9c2842ee5e133012ee43034786f06b9687b97d428b0a10d703809490d6a185a3ca7a9d8e1529d0a982a9c20ca75488f29d8f0b03b91f214087754aed5ead13a5262a465492bc4ba86168089d0e244a9453898c2d3aaf09d9087ba7b2140a85f2257013de06bf)
(br 86
(br 130
(k 6 11 0x222b911247b24ef0d085444de5253f5b895c457e57aa49599224a97a564bc8f64d250a06b2151ec9968b123e2229d5ec705dcfe42928f725685a9d0a08b5bbdcbb29e42a9e5ad1)
(br 138
(k 6 10 0x12f2796e5f8a357c5c0b7589dd721dc5664251abd930d19288888c856e5f853c855ea908194962528f72c6220eeb144572112469472d4440d66f17d468514697a3c53d5b518a797abd92c7)
(k 7 9 0x7b9125c8f72e6b2a505f9ee89a2c449796e2945292f42ae58e5fac42b32d2bd033a847b1caf52b24528775892f16f41818bf888bb2647ba94519037bca5a212128cee81a9c28d4eaf11e589214f52f53b1d9325)))
(br 130
(k 6 9 0x2bcc72fc4796e3e485a2ac70b199c350a0fa3de1a2751e8b22a4353aa931e22b916e0ba29cdea91321dd52b79688f0c722cd644bdc9598ea752886a532b3dc5b94f53821b5153cb54952c2d0ad1)
(k 7 12 0xc91337c9339aa222452181ae42066a28df264931204519ee3dd7ef9508c981b44444af648b111e564bf54c4573151425f8a12dc8f222a916208ba6ac54223e22c75c8a72fc42c5fccd624cc58a2c7b89722d62c75082dcc7589ef3f152bf88826e5ef781ae42fc5fa9e5a23d212fcaccb616564ac97cbf0acd6e5e85cb5037bb461aa5))))))
(br 92
(br 130
(br 147
(br 94
(k 7 14 0xaf0694ea3c27428d1ec52e8f78891f2bc8f18e4b89ea3c927c86595755a5caf2f9f463a2d2640447a3e9d1225191e63b144dbdcde24c1bd2a9d5bd04658b78f88f2de1611eb77bd3c6589b37a5e3158e1971f5b8958f67cd654b12b3787c9bd16c5136958b74c86945a751f330ab32c8fadc80a3d26d1)
(br 104
(k 5 7 0x11e22dee2b48d808ad53616932167bb2ca0a8b1f)
(k 7 12 0x9d2b4999ef1132c2c4a7469415155a294694ec7c03a9f48f4cc2d5e5648f0ba264de23d27418f84ea3c4bb2c85abc54e4b1f90a5411e9f8afa6b14fa23d1a18a4ea3d4a2b465a744595665a348fc2d6ea914e085cc5254e98b3f13a8f498c529c4e89d29d1e6284cd054f3ec2d5ef90b10c99887b47a4e7a2c447a9d1a2c495a9d5a2026f22a1634185abc58926cb3e865a4c88a958ac7)))
(br 167
(k 7 11 0x40463cf43e457c35634516211658d250a22cb723d7a31d9733052a16661dcb77b842c3562404c551ca75785b8b7639a33365c9465853cce92163332bccb6390b11e3dd8f2f09d47ccd7b1511e4694a5b8ab156af19252a1655916a721627f0b45ade1a4fc5593626d1622d3a8f13ab75e83a912b71455693346a9da31f)
(br 152
(br 143
(k 6 10 0x1a45ba3424d32ad28eaca749f941193539995313b2590a54469255296ea927e26c572fc8f196b799af40771224297c734993429d4a5b92661568488ba4297d7ad1)
(k 7 13 0x64ab48d06f11ab7325ee2aca5538f748eae850be4d8d12ca85c852b256c7478688a98aa4b630fa4953a42d6586a1c2a51e9b9f96326e5e27490a5695344c75fa4c4d8d11a290a5cc79789d2dd7ecb0bf23c5f8588f2fccb26c9997e2a4545b97e47a645b91e17d7f334e88b23d8abd0c72f62a1237caeca292b0b17b154c8a931c23642f95384ec84c508d9fc064aaf))
(br 143
(k 7 11 0x1122bcea589f45891a3a96ea70931ed1a5687514e5bac45396e8d0f6a586a2c2bd1a26c8b1767d52aa42acbe4d8869d4b7a084295e932c4fa294a0ac48f2dd164ca544da821414b97caf3e8b726caf4c85f4584b95e990be4da2d62bd14a112691ee1a32c5597c8f0bea7196b7468a724c5b94e4d16f0108b1cd4e5b9d55a1342697d7ad1)
(br 134
(k 5 8 0x1622bd1a95a5ea725e2fccb2f656f717a57ab69794e95c2c2c5965248f91a2333)
(k 7 12 0x4848726e7e97a3495a4268ab425e6f8aaf45485b97e2ed5e994a88a95b4924311459a226c4c917152c57b4315e5d8994994a1a34914eaf4451a4ac4cc8490b455a13733264d15ea3c1136d52497de616224a0ac42f57e2f65f797b8cb8092b10f3317ecb0cb17d26bd8a865cbc8f918a9162bd889150f958d1c80a2a932830b2ec7ca9d5e7d))))))
(br 134
(br 167
(br 88
(k 5 7 0xa2cbca0c945395e1171f5b8fc4586117c31c0c649dd4e47d6ead)
(br 94
(k 6 10 0xa3079418794791651adc45e6a97abc28d1f0ea64c2d5e22c37a8d6e9d08d0f6913c86f4a94622d8e246858a38fa2d1ec51338c85286f8aa3e5e26e3ef7)
(k 7 11 0x48c5794f3515e7b8f74abe42bc758590b4cd3a538958f91f7b8999ee9d7cadc2de16539ee29c45a3c3dd1e53b1d423de062dc9c94f2f09d5b86d53d663ea51ee42cf72ed2a3de06274d12544dab47b8ad51a9c1bd2ab78f818d2251a7421ca33bb155ec9)))
(br 152
(br 94
(k 6 12 0xa6a969fbecd1478835f91757c2c5b91e1bcb75fccc12e4787d5fd8c5b92e1f57e5f22eaf8587d184a09165b8be850af4bd46718aa4c37916519334795ec5)
(k 7 10 0x17c919268f2bc9ea2a7badc85a2b350851b50e51849bdd0b4a8893dc9995e9d5bbe429e2a267254e865a749791ebb16e63a5e478c737a4d2a29c29ceeaf62b2417c9b4990b478bb0934a8939090f0b216f79f8b2a4c11668d8d2623ca731d430b18e17d16508a70c7539a35981bde5e4cc34bdcbb16527ed131d2631d430b3e57ea5))
(br 94
(k 7 13 0x2dcbf2c68f1357dabc4cd464588b4dbdc9791e1f6791f6752c67d5f8b72fc45cfa972f8fb0bf17579654bc26caf3ad0485c5c5197ed18f94d4bd410ead17b94d45cfb5062a9305f459460be4da2d1e45c97bed5ec517e57849936bf2bc3ca5e2e0f21265f42a5d16b1)
(br 82
(k 7 13 0x266b10ea4bcbf58c2c9797ea73dc42c4bccdf21bca8afeae48c2b62e4cc8f21df69522e53b1cd1055214be8bb2a4c1a3597bc0c7b892ac52108726e4af79f8c542cf7478f742c54ccd7f1102fab5161627b892d4e428b888bb3145d88b26d625b97f170b12868cabf2142c2b5625f45a9c4988b53b46b224cbb29cd116d0b26e6b1f)
(k 7 10 0x12314e2551e57a4c23caf4a90f3508b8f91e5389fa1d8b1113f4395e45c7bc952af91123a8f742d5a23f211a2f711249a5485926af46adc15e5d0fa45a4c45adc7e23f23174b74b845b1caf29d8a1f45b897978229cc9b0e6b78f86d1268531cbe8b18e3b8772c84b368792f91f31a9d5ab1)))))
(br 138
(br 94
(br 167
(k 6 10 0x6d7ba2c7910b9aa8c5043ec2e6ac5274314b1a29274bd1710a4ccd546af11e2168b4a946254a34e88f47deeb70ada8d8a589eec7)
(br 147
(k 6 8 0x932dc4e9266f095499629923e2751f331263c89d24d4616e57a4d2a58bec1e43ccbd2624d8e1164ac7d6ecb0de4785f216559365cd168f1964d847a866d45a5e82f7)
(k 7 9 0x2fc2fa3c4fd2b7dabc7d8518e6ca47d2f2fd96931174ce8626c4dafcaf8f8bf2bcfab10559465f26d1e57b144d88b26d32a0bdc4b96e5f8790b69511e57a8c7d936bfb28952dcbf658c72bd8a1c42fc7226543650f25b98e267674fcc75fb2d2731)))
(br 99
(k 6 10 0x2bca6a4d11111468950de5bb2c15ebf3de8b114c8cb143a2c456253c85a3d11146af64ab45f96217e7d4985f88fa7d74a797f4d509354945fccc58c9e22a5)
(br 84
(k 5 8 0x56adc23eb7a0a228d05d9f49d0892ed1a4ecd63e1468f11e87176bf07d2748d92c9e22a5)
(k 7 12 0x5ba34a592e5ba6636a94aca9e978da870a4ab68a23e52a5cb736ac4a3222444cb47c8f4c888a5d622349911124e3e0a1d14ab1124d2e5bac55a29c5394d2f91ea127e29cf742d1f1126a266b207d4babb45889115655b1f52c8424cb7a08af485322429311f2be42b758850c94ad04bc7cfa56d6447c933e849b051b355288f14116efb5692f49e4a4cc843ec978fc5d9295))))
(br 98
(br 146
(k 7 9 0x65be4589520dab1818516072f26681d3df2a70a5548a5819034cc52d14a6a97270a581d3df28f1524689528df23e59207da2be49558abc5194e2355e03f659748d49caf4991111ea122252d2f9894d93a4d4ac7)
(k 7 11 0xc911e6395e81c8c53e0615eb17c81bd174f122af0f9a7aba8f5ec64639f25ea67110a38890b2bc47a8c1b69eaea66877c88b2baa32233310ea720649d2688b1d4a12751be495649332629b49c42d461eca5a672f42e334f045d3d1e119add3d46c7028d563d91985d3cfa1dcab26ca393a7b42e2e7dabd7b35))
(br 94
(k 7 9 0x266b626cea9888d93c842973157898d9499ad73d938bf08f7dabd2715e47d3ceb0b09fbed5e4fd36242af85885abc4e6168fa7888a3c5b95e2551f0b12b1f93a742f88513657a55264cc8f216af31c638859d51ea3a7847ccc55b4468a8c5798e1bcd14e8af2968f49a564f01)
(k 7 10 0x404bb12a90c7c2ec93c7e4231d7e15ebb4aa6434526a512647d4e484bf5d9ee47c40ca946bde4f1111f909010f24792f1f4a88f40449d5665c7da22bca763b243b8c72f8bf196c73e9f624f21121a2c0e3eb1))))))
(br 147
(br 98
(br 87
(k 7 12 0x18eab32c9ac7c1dc7b5e9457cc2c203393257a2455228df242c936384a922a90c91e4bebd27a4a946f912685b1cdf4110540d354a9f24148f92745245521aa469bc9363c944ad35548a94551912b355e93d495f21621bd2b0b63bec14b39196a9958b181897963451033d28df21ccb12944d4f985a4d8ea7)
(br 99
(k 7 12 0x4951ea9252a711642c7b1ad1e0f26f23d46bd12565888cfcbeb112624c2a4bd3e4d6a311135927251594a50b9697a953792d216bd20a4cd0b4aaac5ea8cbe4acd11a22a4f9929ac3e57b3317a68c2d1e20a8f0693e60a6f25a8c84a9bd5685cbd4ea5)
(k 7 11 0x96aa488be4d11a25e8ab24af9105928b5a6b256a8349223ec9592a91f264a6e4d4a30d2549930580af53634468a4aa92445e88b688bd7c91f95ccc959f247cbd2165ea3f2b68a8d4a8f1224389b6488f87965d645892d47d4b3911e1be3ec90de5887332d92a99595325a8fcac948d247ea64e48fb2656a5688a2a95f22049d3242b9451fac44bcb11e68aa506f7ba5e32d9258a4606a7)))
(br 94
(k 7 11 0x4b53d09d8fa17354545b86397d6235505808b71328f7b88cac4f7149265ee355411930580a3d3642c8cbdc98a3242e93155290b1013793242d157da4d5ead0a11d52e5b8b12667da5c7dadcbe3dc22d3a2765f334db2c256021465ba142dcf93093a957b847c2c4b96ef716e0eaab47c066a2dc5bbdc55933018291f13a5bc2c3586b4b89d47bdd4ad1)
(br 106
(k 7 9 0x9758b1c549f223f2b3e582294af63a9c2069711f90a9d36494a740c9294f215790b40ca102fa2d6253a948587353abd8ead07d285620952a522ad4b82b5162463f212628f922a9538a714e5897d8e1f51f08753d330b0635488121e421027363a9d5ecb)
(k 7 12 0x294c714a4ab2464858a54242af3e92ac96591f156c70f77ca1647d1ab700b66b7cbdc5b8a763c2e5a42e3ea568c1440d62254a714ec7528a9254979268f1154964281a9c16e0a455259091f8192b3ec82c2c82a0697a9d8eaf09929d154952a23d0b0af8aa4a968c655a9d8ea5649012642171f5bc146482de5229d930b82a95a2ad))))
(br 152
(br 87
(br 98
(br 83
(k 6 9 0x8ba5440b1c43aa446be439886d161610f1740d7622ebb256869230b4a9570b9a350d97d15f24552914b97c2d8ea505691a813f881a04a948946c9)
(k 7 10 0x8926c9532c1931f5e98e5f24685be4648c9818cb6388ca1695147015e94742df22f46397cf9a09f4518d52f4f92165f5f85ea8cbf808c72528d3e45189342cbe3e48d29a94ac9393c90b8c9f2bd0a93e68a96b552b171aa4a4a528ad54a894a9493638c72a6a5095a298e48b555212f46d1446cfc3d89d2357665d1df23e448aa59325))
(br 94
(k 6 7 0x1191e480a2ac910b5ba648b8fb5b8c92fa4c17cfa7d9672dd32bb22e4ca2a45c9980837c5c5f12a38be53a1178c97c388fa4abe526bf)
(br 106
(br 95
(k 6 11 0x4043e95aa715abb12d8ca7453840a4a24c6f24a7f4cab49d909294044b4c2bb14240a762e951174a8ba0c30b3e94b2455727a85c853af922a42cfa2048599699569154f47d0cb4cab54e1f526c7)
(k 7 10 0x2544ab1c4bd5229c9914ea90992a6421843fa652b175d90b0953987385a9d8ead07d53976132bb242a75482b47d4c91aa76383e67e9915a4692146490be67a94a9c27e7f25a90a1d32bb031a9d4292a752acb))
(k 6 9 0x13251a74a5090c143ec353acb082a9d8e51853c151524a82a2aa914ec797a0643482a049289982b1cfead))))
(br 82
(br 98
(br 83
(k 7 11 0x22cacb1c82c34bf97f2b15926d7f170915f92f46a4c4bcbf949f2a68f94688cb1cac97f2b17f179695753539069abd64f986a846484dafc9492dac89c97d2564a562e3250b68c7c7c87926a23e9a693e4c212aab28a8b17e97a6ea61f2948f9436c64a4c9b2cbc495f264bdd1b03)
(k 7 12 0xab2067ca6c50a1c1f27f558f9254d146834a1657e1a95cb468c7c3e91626e69689337caf5468f12a45892cbc2554645a4a6f0fe731574f358954b44aaf442d2aab14f3494f5ea8cbe23453e5a53d7aa347b1c47d5263a1a0d29b17d7a254a32560e2c70fa953e49693126255428706a9fd029b85d9a496b54f94aa6e2e08785cdc3da562b32d85a55a21f23dd8c50a1c43aec1e52a4b50354a6e4abf))
(br 104
(k 7 14 0x18f2914ec917e31cac94244adc43a42a72b24fd262e6b2912a124e6e5649341835a849353afe1615a53b1cc112d40e9685adc3d9f21a4f995834d644feca25a4ca185afdef0d08753a1617e6905b2fdf2f72be2932b51d7e9fc2e5a3dd291825258e5fc2d26224a72929fc2c8d13229d92ad8fc144797e2763e27490a0ab705f3f817c953fbe4c20fef94eafe16bd)
(br 95
(k 7 13 0x50926952a429d4249b1c47d2b0522e82c342763227512090c2cbb43a6445e5b1912656ca424d5a894a87d184fb2849f84092b478b9ee254a73ec448952d9431785cb5f21427f2241f50a1f542a706d1f4969363b540e24b2647da4c4ccbe21af94998616264938a9332168a9c53abd)
(k 7 11 0x14210b234fe1fd8ea14aa1ac111f5d98ed512f2dd76bd0c794896b1e0a12e53a642554f172167b8f750b1daa12e1367f1b49340d4e951153f8ab28d1253b1d922ec53cfe4792f0c279324bf0b0f22dc5ba553264c557aad))))
(br 94
(k 6 11 0x8f9969d27e2763e3fc04af91597aec17c133216aa0abb193155684fe0a998093727e51c058a8f035543334e8389aa32d32a18a8992a42d7214c84cb562ea1808a12a58abf)
(br 106
(k 7 11 0x4ca9c538a74cc8453aa426690a9d2a08fc854e9512f4854ea956b240958fcad1753b049692145e3e11f90a2e81152935688114ec90fe992a44f48d97a7ef965aec549f211f92aa51e45c378c98faa44cd96f953b1426b1f4b53a404c52029d5086598a6d08996a74a17c8871f69310222f2d349534ad9649a9d2abf)
(k 7 11 0xad26454a1b050da4a89511ea9828809fc80a3c4be1a8ba06a7408509b49532c495ee53c0df2c512a24a9d549761051532565a74868693e60a955387f1522747f4a9bc4bd528f1158692f54890cbc5191f4ba352a2432581a9d5a1258faa4a7865c350222f2d24a95c7c97a56cb4a92f549f23e52f81a9d8ac9)))))
(br 98
(br 83
(k 6 9 0x8ba5440b1c9e91af910ea908d4365e11a79638ad2fc7ca1d020f24892d434930b252435f2714aa94639032164dc5d0221c8bc2d2a2232d549470631f68f3d7c87f1e41261665a061ab1)
(br 125
(k 6 8 0xada4b0d3e4928915f946c724a24c8738aa443886ce6165652938a541e4be4b52f3887ca330b2b27c9c52abd)
(br 62
(k 6 9 0x354b11018ba04354b21e66a42d02c70b129672356329512a389179c885a5632bd17a4b5255894a08758c9622a92328b83f1624bd273d0a52d8f665d1e4af9)
(k 7 12 0x2448d1c50110e2ec5ed1cee10f4746a5454845d1b293e52a28e952a5aa5348712b4758844b1c4790ea91f2948f90ff2946a554b250a31527c9aa5eafce280834a9447d4734af494a34f923294b54294d53e4770b4a89512a7c89554b542f8f94a83c97cf938af6823e4549f2a518e7c8914a89554b564a6f))))
(br 94
(k 7 9 0x8bc647dc344362e12b3d4c8998a9fc8ca1a3ec7d9d63e25efb9e81c4957d9e4998aa4c4a8954362e24c9b22e7b3eac48b87b4c9657d87daa4991327f8a87d16e9923254932930f2549d61627a7d25a1e64297bec1fd2a38a6576ad)
(k 7 12 0x254f92a4c712d4ca4a80863c94495333d3e929404b11f41f55d4c88c9f34792cf52abf13292a02216949629ed544f5322354e4864b1f4a8539772510263c0490a4ab13eb2c10140c5d033f881a65262054e5484cc2c7f25654a9d9606f4cc2c1f4f22870125f0b4c9fc258738585965a9d8e0c6a72643c933031191374940502164994ac5c1ed3253aa576ad)))))))))
(br 97
(br 95
(br 94
(br 128
(k 7 12 0x8b569ee9128e3d4914987b9aa8420ca9a6c7b139378f7176d68b99967093a4d59aa98b538d84727a28e825d1321ad2256ce2194c534ce6570505d20535999531359c882a6a69464bb334d82669c966aa5087b21d8b594c63624d351aa829339a9a657171064ad0e458a0aaaa4c9d263144cdea592c5021d4c509990a32d51398dbd68e4cd3127235692adc9e6b0b)
(br 133
(br 86
(k 6 8 0x21483081106792e4ea8f0816282fa050a2642e48e2fd15628b28a4c939204b95187d1c4589ac834885f06d2fac5161ef190ae2fce4194ae2fae50a93)
(br 65
(k 6 11 0x913e49397236a944790a5494a7509ab44f52727eae51e3442ea72f5aa94951c8b4fcd1135a6a8eb90d538c66621728586a7459d720b9a2a161ab1)
(br 72
(k 6 9 0x1370e24349b2b18a67256971aa3a8fa11c2868a57389494dc528da7135a4c2694251c9cc449338a1c3c8e23a92b0ed8a4e50d18a50cd4d68f20a6a8349c58a1f56213436ae66a8b)
(k 7 11 0x7ea744dd494e9ac42a5c35a3c284b99883ca842fabe8a930c66283c8da38d145f4989c9e485204d6a30c53895b314a12c51614b39142b19599c4364e296262c4a32a4a50fd4b946a1434b9a28b11eaa30a32868a7a97293173351722e50aa59c84391f1327a9c9396293744c529c63221c9aa3d734508f8abd68e75))))
(br 123
(k 7 12 0x8289b22e235b113058c4d17477c9d43ec54d427b26c1edaa1bd8a8b8882e65a869d438a9489b55f20e25ca2c668b945cce0a91037daca2d1d1654c4fdf693121a195b99848d0d3f242314b1a2cdc37cced6184b12144554593a666fa98a13146b56c62c6545a3a2e2206f389721726f99a2e0aad)
(br 98
(br 86
(k 6 10 0xde42a8c35a52828a188a3c518710e3174284ad1b9c9c52293129389119b9264144e6b22a519a9c452f0bf179991723311a3929153052321755284c46b68b)
(k 7 10 0x8b7c852a04a11c6235b14226d0a13950a4ce225c9ebe47d215460a1889f33714a7133cac4a5422664ae8b3728f138b8566273d4344994b3915b4de8a1393da5c8f1628b89d1df2752224ad5b51e26444b1a572922e88d1ce28686b2128c86b508b31128e8287b1be23130932960a0f75b889c67291))
(br 88
(k 7 9 0x4e49aa44215228a85250b05446670d0ea28ef933a8425645a460a4362a257592573526a95c44428591f6720de8b48c16660f619d171128af9a3ae40925c8be85498acccc9351c1568a8ac44a49322147d5cc1516ad)
(br 78
(k 7 13 0x414284459c523551ea418d50e27523d1c08f590e3316a9a32b1a27ace40d1aad6d1b418d12226aa8436a1ab995c544d42fc15724d511262acb55421a61a464b943511414d51aa5f04e6226320a6f5ca2ccd41955344a126ab9434d53a8d12e46aa849aa0b3922282c352333)
(k 6 9 0x38a84a51d450905354a538a44519161c522ad0aa9c522184a322c852b68da455b6527a159514e30556935689eb3910643451a0ad1109268bea12e6561642fa150926445a8445d1142ae55b15)))))))
(br 104
(br 130
(k 7 10 0x852a43d527ad8f58da16a52520f645b35ee3342be7ea4aaaa58586914e4948b51a4c4fe16af62a445c8af132a7668854a442c54245264289128d5f0b528a32a42454a245469315228d1248abd8b2b05d5499b01)
(br 124
(k 6 10 0x48c2c9d26afd094a6a691d54e29d324d53a132a73dc57c2d4acd0a2a960614a7508f2968a519fb2b579451b4a3131a3bf542c5)
(k 7 11 0x454455024ca745389114e7594a02cd048abc0d72b42a9d02c5066ca5224184b4e2c5455f643442ca41ad46c5145429471595a9410a9d7a8af668c513af53344cd424cd3a2bd223d4cd51cd5021d41d55e1d5269a9594d50afd041cb50a29c53a8435abe6acd106275299ca02f54c8478af51cac428852bcf54784ca74851b526751265790a6685ca161a7aa0c96841cb59a1071786a454b0b)))
(br 106
(br 124
(k 6 10 0x2167b912a513252845c64754e9434707d2bd4e28a895287d2253a2958a4a451d311f67a1653b2126a42cc545bf5432b11629cfa29ca544849a750b3dd4291)
(k 7 11 0x959194da745095b1508cabcb21d49142c2c8cb149a92b4d55f012021294e96494a441a53a4d6170128a7e92280c5d42284226671114288899499191e4de252629eef51222053a62c444c8f52929194a4cb32156a2c142914e848a2c4888936a4d5a445292529106b4786f56d1611236ca526ad62850ca422e52ad7b848a749aa845b848dad2b37ab46d45e0303))
(br 98
(br 124
(k 7 9 0x2c4a50632e9faa115e3f606434fd5088ca2e8d82c9ee26af145a69459e9137ea868e7514a1b4fd508af2849eaa4e22b224e8aa1518369faa11114487518d42a32c854d345295253c0c5295240912af1463686d9e90b868a57ea84cf2b)
(br 84
(k 7 10 0xd69142ac44350a4895a810579ed22a526a1c4ad5782466a81122b1146a5969357ac2c564de52871256a3349012b456a455e2b5eb050e21a5464cd2128cce1173d8e21cc8726cb48ba0a7d435220449bd165d14e514f509b4d0ca2688b2910b1745a055b11)
(k 7 10 0x9b1f69322e3d4895691724495895c34d2a10898bab6221a488a242629344ab60a1427b0ea8510545d262b31750a062450d059155132188ab5628b093568ad50829eb32b4e453ab61a06386a0619aa529e566720621e1a91232225193189d3344be8b0394ab6223350d1c44350a7506d3354238c0415e53c350a9114e233590857dd152654c286b2b128b1145ab62e81)))
(br 102
(k 7 10 0x1011464e95a4cc569427ac2d322b4348f54ca76224442b65a891127a95a9982a2c869337a90d7b886ccd018b8ad444a115a80c5c225399aa230d85a045295e295ee26491539194353a28c85a566310b51a2c52c0c514a385abd12f9)
(k 7 12 0x7e8a124e2a43442bf449ab5623f47e87ea1442ab61ab13d61612b8a9ea9d0599090d58ab62213321b0b9c886a4d1195a029d14916666858752c6420a2a4d6333133b5bdc514eb0b86ab60a8b22a858a5274ad8882153b2b4044e9127a8ba16e853d4eaad82aa495892d1d2b7e90b4ae0a434fd51d4af9))))))
(br 87
(br 104
(br 133
(br 102
(k 6 9 0x1354cce44fe529c8ad2c299106859687514a8314e999ad5c4e8a544853c15354cc841d532fd035a75024050e252ad428809dc35cad12a3)
(br 130
(k 7 10 0x3e475a0869a4cac3f4c7a887d3f4bd2b69229a83b1cbc1f65a23c2f64f553166a2ab27a0d5c528bd80899215924c442cbd5a26b170bd9a9dd234f1524288311e42b254a0fac92ed321bc8f20c6b17a629dd224c5290fa4792371292aacbd5b3f)
(br 144
(k 6 9 0x21a751153aab40ee9124c8f3a8999aaf4122755e88911e7564b1420d7a3165a192419743a8fa992b62a29b2f56c37d3c1d58e37cfe1aa5)
(br 137
(k 6 10 0x3790a32546c5044cad46324ad63c545ea2a28cbd94841a9444b249996bd4958a11424ebd43e4913790e32546c59c885192c59687cb1662fd)
(k 7 11 0x132fd1019a95a7c896922c512642ab455a759225715256f55289ca52491264297ca3be57a2944adf264a742750afd13a5293264bd4215924e5f2c5aca8c11e4190e14e7535c35220d66345c7aa2b2b51853c3435ab4528851f592f5638851469d07120e72a4af43894e992b210717a7b25fb2f)))))
(br 130
(k 7 10 0x2364bc91d1656ad0996695aa7236295922241f54a7595895a4d5b1513f11344aad1b6488f46d5a15b2995b140d72350d562b4938d851a64c53344caf44c9594986f24e8aad95c0492a265483db15222a2cd1f5322441d47d95a655abb)
(br 124
(k 6 9 0x850d69592ba2a954ecd1137e9135e848e8a9aa649d66aec13a14e35cad0afd8985b08f1c54b453f59a1f42ea243790e224cf2b10a2ad5b4eb2546c5)
(br 139
(k 7 12 0xa3126bd0d61472b53b345e95a2b444a95920fd2e8a32fa4c52a4a6b29e5e126fb90c549aa2a1ad5a1d46b45495cd57a66c044d50224c40a9c224ce569226b11224a6b48a8d4a404388913bd1c932262732b809ad7a24489bf52108935a367d835a2556a364b148a8997e8750d6995688109138b258a1224c9ac274973aa0c1d522775e9290f64eaf4a2a4a29e6a7da659abb)
(k 6 9 0x10d26a1d49d80bf494a02f521a7e9130eb210f6959772fa683594a3da8e524ac97aed0e1dc4b9c48f1124ea8d56c5)))))
(br 98
(br 94
(br 128
(k 6 7 0x26b1906b949219aa44968b19c8a39a9474d6430b1fa898912a6423f56226a9151c5c272494889a88f1ae7291348ad1c55305)
(br 56
(k 6 11 0x20a909ad26a922248511a3d64888489aeb61266b85ce44991e0d69124cde42ca423444451ca523ada169356849cbd765f123909398b92d485398586f216527508724c8f9588f21d76f9)
(k 7 12 0x19c3b8d6912b4153213b83ccd51e750bb1d642d511ef92160f30b56885c8494d0c408f3235d90b19c4865ebb222858a91e6460f32128e5eadad97c359621ac7742d1751828e16ad2ecbe109498d5489466b0c635a128f14597a421ad624d22e2da425197cea4f49eaa449946b17ccdc28cd61ac8f3a8444c68f2ce42cd53a9ad22091359ec8f5d86b1223ca3d5b13)))
(br 84
(br 72
(k 6 11 0x24ac92c488cf4444c9252649350e4d4a50ee9eb2511359232247b58823a1c8192f8b9adab2d0889ae9a12991a2e6b6aab42c48788a2e21c3aa9a6b85c34928a76a8e28687b3e8931bd5b05)
(k 7 13 0x1134143b864a75aa8715a44d05449054987714ed54384490b4d4b496ac4448ad49c149357081aae464f6264d52d8589490d4f5f27125a2eb565680897a267b24c875d8750932ec44d556d1420a8894b25223131264453a5f5d89d28ead9f59227602414a516482a52858f9a39d47c89d27a5d88aed013883252e499741ad92205769d6a85f29a6f20a8905d889926a88982959514f53aa4d5b21))
(br 64
(br 139
(k 6 11 0xce64a030b0ad4064258a4c2570b324bb4b9220a15dc84919b853e17210f6b1252cd809dc80962226fd4287544d01489ac1ad132c68a22635cb50d1d522464712b64216277143acbedfaa7)
(k 7 11 0x2ac7e9575b25e34a322ed0e55c4456e5e25f599b92fa792f1a519a69191128c94dac959245932f3a94f25623d935b558a743c2c908d64852f6a8ad09266aec2ecc65589d2b4cd94c8435a269188c0c13b3d0ab56e6acdab8b14f51328e5291ecda294d11e534872ecf4389aa9d09d388672ed1ecd909214a494a631b17664c8c48e724c481cf68f13087334e24f54e10e6b89cadfaf9))
(k 7 10 0x46a22cd2c458bf48893558a44326468884891b4f8b8b111a48b244694248b5511a3c84486162b32b2449c92221491acc2d62234439a49cac4568875da2495a2e43a462224485976898288d146892b61d6169164c344b864bf4a3992a34288f10b95a8e64a8d121774d087a288f51c34a28a7a3bf5421468f07d0d28f64a743c90e28d0ab122e56d0b3393d3f4215fa67a384ec8486a8c52bf6565da84c6f9))))
(br 86
(br 94
(k 7 11 0x10a31cf28f082a4484a64d701139978811d46b909464ae0a12b5497e2a45d05808a9152754fc17d4690a0b1785a4c1c532488992444c89317553211224cc14489e6ee09147cbc488792451f132c84c88d265523cd146aa4612bb)
(br 106
(k 7 11 0x42d1514e2457709048517409ae0223c0d6319e522775dc0c90a0a4146b9484183d6526f35c853a41494c842ccac26491959ad4e28a24c9d90cc420d3aa1091379ae1620b571311651a1026b4cd14218932cc84358771ae7a915daa4244d625e3ca3c979226b8590509182c2c489ad4ec7)
(k 7 11 0x414991ea8097607794c5e16811fa4be2a45428e56318a38b8893bc2e1a20321819134148acbc276267aa0b571019282ea74931d62a82c85524bd170d7011114a51713305959f6a72b2416ae0f547a9c6b1137aa26e20ea5d1ea790eaa30ea226526bad8670de47a9c1d51e3d5126b97c2d8ec9)))
(k 7 10 0x10b1eabb404589173d61645d7680a044fd03a3a5631e164a4c780b5445e1a40e02152991f2a34e94a43416d1aa9097a3d4a22651a5f0b46b1dea1f6c944458c344cbe59a4acbb48485a56a11454867a4e9ac11aa12a65611b0b64b1c264fa4693a426260fa990d6a163c05aaa7))))
(br 71
(br 104
(br 130
(br 133
(k 7 13 0x2ec51b14628893165654592a508d55949569dc46811a676394636cac31cdac9528b91bc505725956a4c538a494998cac5253f96b254a4a4c92e49fa5f4956a14596825554998880b169ebd14a0855394b3f3688510aa519295aae662958e4cd4f10ac9266abcad46f5)
(k 7 12 0xc91eb1b1eaab1ea3d48544cac3244697b2b52891d6d1b2472b5684695a3350a7acad4f291920933e94996cacc95288da56935692b5ec54558715294e1a452af5222ac49ca3969eaa5648c956b145588d538ad14991aac2b6931b3b8ad499331572319a4694650549515572b1434cd5651c6dea1a4919ac935ec045054595a5e9f85cab4bd266404b94cbd4b22347724cbd0bd2353280aa2192ab99bd66abb))
(br 124
(k 6 10 0x2164d5769d14ec514a3253a5e8bd3258aa317a2361a475296568540d4e40d8a123a2a5b032f576cd)
(br 133
(br 122
(k 6 10 0x2ac949326d13a4cbf45297a17a599588d2529aaf6025c45291b2906d52aad92a317a5c852d245191aa73389c8c25cccc5cb1c2354efd3a93313afd41853972c728d932f)
(k 7 10 0x32490842b2546a526663849b254624e42ad11a275921a4c92ac64a9a3aa4c8ca7290a854b0d25a15a46cb6521a54a202ab13a1a51aa728c48a4251a966a28c8524218cab51cb592c50ac83ca9c9d5ca366a4544ecd532075909dc4c8ea9321592fd129b39352453a1e45f1c58a314a7cd6023f48a9fa6713548935a489d1d5732722a2e5fb31979311fa62a2b4f0a54197280cd642bd))
(k 5 8 0xab4bc96c344990afd077ab92f48428a3695956a396b14558ab51a5ef5))))
(br 94
(br 98
(br 92
(k 6 8 0x4cd1b4447ecaca38792149ca8e16751363d8378c7331175b8289a98e169129aa0a4253d219a8519f49d2460b01)
(br 72
(k 6 11 0x10926a51e27290f22b4a135c8c2150214c3a902289ac699194a4dd019ac2c848a19b8474e4e289c4429e9fca53507189a0339248809bd352951705)
(k 7 12 0x13944c4467267404a51019aaec4591342ab48486d3f5099784da6b290bf19176f9908889f3451a5095186d12f485166725e84ab44246b97a42bb0ea56a56a39b90b28c51ab41b5f288aee260694dca53526b0b80a844f62626e426273d5094628c9caacce2264ea343e5423e5214d53b3d5d9231bd0913fb68fd42c2c37c155a79)))
(br 92
(k 6 11 0x488c75095a5284852da3a6aa315a559355197444d0a4593951a96cb0b0ea56a2a42cf24050b51a4c9a9ea7c9394ae0a8a8fd1fa3c8da8326a911399a896a6a9e9eb474e6ca7585845c16029d)
(br 86
(k 7 11 0x2529cb1c89a14a12329ea265253951b04a2851ce5ea7920a4150a257292570b51a4c06d4c9ad1605d1567b23488a30c13ab1e1618e9982c04242992449e9e64606d358ce9927a911e65e44cb6a267913d3c8571de26598589e9220873d3cb54f524297c5622116990b21ecba9129248491d253f219e60abb)
(k 6 10 0x274445292c8d2bb4043553a4462a51c98cae1648490be5115d929222830b244626445069d0ce3a93d4184ece4d589c2c4fe220f24a59a90c466e27f1189aedea2432318e9ac2e02a1))))
(br 124
(k 7 12 0x63a9e7ad5075133111324668f039eb342be64a75462264ad0aa710e48852c4e56215929d0ba43aedfa2569d14a56d4d565575253a31c7ea7a8510a9d64c2cbb82ae440d4a434fd5087ea84888fd50a967229428e8eb927a28e1a24a2e67b4736851d15137ea84ea28c4f4fd55a144293a29ca32949eaacdb116482226d55a2424d0336a743a9022e8811fa750755c976422049e8754d9b4fd89a8576c5)
(br 99
(br 106
(k 6 9 0x85a02a11328286313d0585842d43011eac9359f6a72229792116e649ac81c8d05808fb192449f6f55384bcc63a975050f53a9e4a295da4a0a4dd27516be444f5979ae16ad)
(br 100
(k 7 10 0xa51053ec2232f21b055289fdc435cbd1b0b7aa9c295158889329e0a1fa126758694982a94216e24144346d529d65ef585ae44bcfb20af55387ac16024151120a852564167e44d05608234b93a9cc565558987553861146926b97bd616ad)
(k 6 9 0x4e54a88bd429c85a95eb052524a54a18ca7888a742e0aad0fb538a506352932ad090946a5868a54d5ea758583a9eb3d12715404429ea235014989ca1aa510aad3ac2e0ab9)))
(br 129
(k 7 11 0xb90bb92ab4132ad538992b576cd08b31842535529ac52b3522103291230925e90947146268956836902515d8ad1164092f4d4dabb55b145d822e8e91c0542242899b493079266428889148448d9a899b6522529b24a949650997aec156a69e44da66422443cc84336463368e6d94c055a10935a4490a224265e244369e652ad1123c87ea4236c4e8e0da7956a02ab0794da122526d4e88955aed8ad5)
(br 134
(k 7 12 0x3d47ab1428cad2ad8a7714a1129c9773508b9ca958a2957231451bd4569dd930b15a3d55643853bd4ad51856c2c43aed7264855aed9a224b921643957391463352b42cc643a4418cab44ab42ac873b88740aec56956c962c4460992224c13255a245392d69acac1d65a4adeb0b2ec1d489568ad5d9dd720e289122692221d4bb7aae4558893255a136915c9dd8b05)
(k 7 9 0x80976f50f55dc441e4809115da6c50911858f5445765956b54528bb1329d888f509d88c550125b0b111569113d53abb82ae4449726a8a5355421e480973057a8244bb2b5032914a31a0a0f52eaed56892e622c5)))))))
(br 151
(br 83
(br 104
(k 7 12 0x10d0d6f50f540cd6c50c54cc40a6aa119a62c0d76042a959b2945657170a5569927a8f5558a1a1b455d86698af595c144cd3f569317e8ad15a234ad98c14aaa62fd15a649230d27ec549852c54cd4349abf54221442ab4a55546694aa1155938c913aa5acc341bd021a4c94688d42b165a106851424d4ea648ce5550b33067468854d53264bf464a8c5094a4683f672a1434ea21a8d64b1deb0b)
(br 99
(k 7 9 0x16282833cad1a19d92fd2164550d959311f50d64a9420a759590b508509d51110d428eb056088907586a34859f592f50a922494a86560ea52902469ac7d64b5440cf521656172850fa991115c8f564a346aa053614a851d4819ea49622790ea1ea3d552c9469226b1f8416221ae067acac4447ab5512ab20a1ad5510b0d969554362226286a343ea1a897ac2cdead)
(br 84
(br 106
(k 6 9 0x224a124f254f42251a9ed145167e8bcb41929d8892109b64cfd1796b1485a563587dcfd1796844ca4a2c151788ab4315360ea569933f859457d84695b4548656f5)
(k 7 10 0xbb88ae4c91770525a8190d8886f0de8512ba2a62931731182888c5498a132522249c1592ad22282843507112570560895c155a11a6b434fb0d61f48d1d61b3321aa364bd40ea48a14ad4088ba15623d60a2450545e2224c358de9113613c3589e7549ab4889ea0eb0d49a8d92c5))
(k 7 11 0x5caeccd252ad0ad52a52c5172554fb4355a24448932ad668bb2b43599a37a458b1121a7a84991a7162b24515aa454d5568859f72d17656c443f6561c576a1628c93d44acce568675d8fd64b16062b4b723244672c50ad31526819eac98684653962a149c98af50894e5ea5698b111eac9056d54c962c0cde222f5222818fd8bab445cce5d91140d1756b14d51262b4c5818fd7ab24be81))))
(br 99
(k 7 11 0x1051527baf47bb548ab2488819e730b5e81ae172b6aa844190b7e849aa4549430b325ea1ee292930c9968c97a9be166b52b4424e5622d5b1272b589ee2448925e16b906b88842a22234897a9be161ea82a6c495565e8bd51464bd60a15537a2c40a6cab6a86f859adee06f5ea2c429421bd7aa30deab17a50a0d62ad)
(br 91
(k 7 10 0x2a47db544587ad1d52b9049aa4d5358f51ea42c34968829ae227aaa50337845e165da043da165d87ad6c8bc2cbb49aa4bead20a29475324adab62a1226488524d5b057b88d2b4fd0d6335132d146f50ad3d44a50aa541a847e9ea2628556a4e160932fab576d1)
(br 75
(br 104
(k 5 7 0x2acbec508aa4e56126c57d84ca84bd099cd57a835dc5c56c8acad2622dee0a364bd4bd6297705)
(br 98
(k 7 11 0x508ab88ce4bb32489850c2cc92fc5c1fb0d173219ca5644488a85768b053a3891354c97b8810ce9b2221e481225aa5f5dc0c20a711d42230d7aa06679580fa4dc947f110d57d93703285221ea8190b2f9c44cdea81a6d92a915206f48977132982ee26535092b244bb4d90b19cbb2f89599c4da4572bd)
(k 7 11 0x54a669d3dc22ebb669aa162516172b0a6304be3f44cc849ea1b4541aed7a1531133448552d509c97d264e84e6165f3a895a4c6aa7506bd7aa843f5762c449882a76163f5632b090a653a0fd86a1562831118a9fa8292124305162fd0fa36c354abb458931069d548910be41a4c4ac508bf3310b0b41a743f450a1b2b3392228a8ac4449c144350b0b41ac57ab9)))
(k 6 12 0x276427d922a96a8713ed7aa114286824a6b889429105f88aecc9548a1222a90bf375eb1481862c445dc15524e429a457ab91ea2a4bb82875244bb0f554a0c7aa0a5eae616d1)))))
(br 55
(br 175
(br 83
(br 124
(k 6 9 0x913542e4fb314ea3f468b352231482a26fd958335a25c9d4345fa6a87da367766a4692850c94ad3a3dd4a294216b27ba7418c7748b35a32d)
(br 130
(k 7 11 0x48ae43051228d72ad21695b245690a2b485958ada490115a27f0b628ad3eb24568d64f61a62cae5a4fd0127ec921a51a432b7aaa4193294063623693d0531085aacfe160e2608913055a9326286a2a94a148698af595b445553110198c8c1932d86c9e161f498a144051598d242e4fa86a632d2721933d86bd656c7)
(k 7 11 0x12144e561acc55252d0d67dbd6524843d5f691bdd8ed50f7528892e549588519dd921930d038b265ac508d64bd432652968f72b4919891395a42d55486299a28deb29139245ee90848cb59aa521a7e8c59684ad468d7ab25a22b4215623dcb152c345151a42bf425aad7bb54324ad948a395bd58f0b)))
(br 98
(k 6 9 0x5c916a3116a926c7caac5497a9085497a9140646122649ec9b12b7a92b5e94e0a2ac2e656bd226495ef037c8f91933f1ea530f51ab2d5487ab2501559de1697)
(k 7 10 0x4046abdc06b52bddf22b664bdc1ad1b018283d55224c8952b1e16d112b32463bf45894a64c344acc986bd61642cf7162fd12d7baf5f243495b1c9caf431d931513a48842be5921d49363c2c2a51a2a53a31d7b01091146c98585ec845ec8d36f782ae454a0622d03918772b64b4d68b82855916f708b2adef231627b835a2e570525a2565f1ad461226b55c2d8ead)))
(br 167
(br 83
(k 7 12 0x4a58b2d4d83265b213d4d60f744922ab63b542e55a648bfa03490c180cb48dbd43165a7ab255212256aac2ca1b1b688912ad8f0510e8294a428a52744e842ca522cd6885593642c0d8af926a7c8fd4143366ac568854b543f5a2851aa2a4d182cc43f4ee4147756c369212956856a35933f2724155a64c3494a624e4c99fb45eb0b)
(br 98
(k 5 9 0x1ea4057b053e45e880c86460ee45956f509b4883eaae02bd828a3c0cbd7c886bd61697)
(k 7 12 0x448a935c160217aa5203057b83f56e850a35bbd616d10872f4429475eac451d7af77c842c34c7272bd4541dc86a149caf5624e4c94eccc7a97b011564d88ba1bde0a20a7e8b14e61a851a286bd616b921a0b148c2cee1161ef0dadc165a434486523dd0b82aa5ea116f52f5230ab7b885116bd5887a97b5335c158ead)))
(br 133
(br 86
(k 6 10 0x344a91ea4161a2c4ee1facd35a2c415223d458a15022250d1aa4a592f70734990a7a862dc5552dc1552434fd2264a5ef2d3344353149c15a2a70ee3595653529414a91e4911136a9137aa254ec7)
(br 104
(k 6 9 0xc141922a91927a94a55b1c235ea52adc14a66a465a7a905334f5105969eb0d1524e922c5388cd6090518a256f5869d462a0a08b2d66a450aa7)
(k 7 11 0x42b34c10a99e8c77b89166b540f77db555207ba34896a982c711aa964bd4295526382a51a2a53b310a931d0a7d828216621cc5d3ebe4c77e8854ad390ee82956c9868a90c918f2b8292b43c35eab90f54447507154a445481d9dd56c94b84ebe43a99248aa43247524552d51193e4a93aa154ec5)))
(br 130
(k 7 11 0x8a9eeb934453b14688b1455726285498eb922ad13146290a60c354f2b0c75c8444e2a9628a531438a9da2c90b13d506344a9358831ad8e12642b444363621a9321462bd656a953ab4152a7344b9418b129cf73448897ac5488c731442b440e2a75498ef5648892e4c92227aaa4d131d5b53)
(br 124
(k 6 9 0x1822450acd19ad51ee10e9d07d4350ab17e848bdd7ab9052b34bd7bb446a8d5538549c4855ac4b88553d1cea13655a5c549116aa9d92c5)
(k 7 11 0x7a9eefb54a9c40d9a18efb7bab46490e9092153b1435486b346698211ac70faa964bd54e4acc90b27dbd4439627bc341ed627baf57229cd507b24a66bec669aa9b4b82a61b253354e91113818ab26ca73d51354b258a13a589ee35a2c1b58a6686d1ee5899aab8686b44d213dd52a708b2adee2ad623ecab53b1d5b11))))))
(br 47
(br 167
(br 83
(br 100
(k 6 9 0x2b617312170d11b7c9130a943c6e0a0a38aa531b8b84d9dcc791cb44c4c56892386896c8e6a63bd4628cd21e4633490b162f03)
(k 7 13 0x3f4cd10ac51f263c14518a12ae28e5ac594c5c28445d0a816283366aa119a869fa8568881252d17ac2c7e98a668c526af585860cd446adc3151ad131e0a31dab01246638d52948123466a1442ac44698e23562ab11a3146ac84b140a6e2e234f50fd688b186a2e8585854a24688f24b4f554a345b90d246d1468d152a160aad1a24094a3d5aa294cd0fd40a06c5355f2bb))
(br 99
(k 5 8 0xad0d6c91055685592935a85aa13645d426b5ec0456d335c8ada670556ac45095a7ca0af7)
(br 91
(k 6 10 0x354415527cae442d058684eb243dd0b50b5552ad19211af55495a2167ba0cad528272f53f4eb0b1f2f71eead2ed42d1)
(k 7 12 0x2f5530518a5c942f909d1aaa1859f2810bd274a96889d216a321680aa58a40543350b94e946c902f61739217011f25eaed422c4f7162bd45d0b04ebd60a3f57b010a57caec2ecf7818857cb257226664a745190555c04f70c12f4cd7caeda2266f91565ec5c7c875204a5509ea19d7b0b20a344bd40e468b9214d49aaf61701081123819c5f207991c0cbd6aaec42885aa4d17a8f781b258a97))))
(br 86
(br 99
(k 6 10 0x3dc27a6b538a7565627b8a72c43d516f7a9c444d8548f28d538b714a8b58c1410a9b53913267592ad631714a468d51632d3d5112354e204a514a6aa2450ac5170b)
(k 7 11 0x24d622a4434fd4694ad142c2c4999210a935484c5268568c142c4acaad058688d11b0554c444491a4988924d6210560d645291340c2d0a21a6d2a445642814dc5c468f64a448617054991115224da305152434cd414fd68c2d0a22ea2c3562b7))
(br 100
(k 6 10 0x19a335823dccd6a81b4fb6aaa43ddaa2250560b1deaa7206274857c8414b185a5c9b63ae40e2a74684bb1d4a4e89d1ee63a950ad1024c8754b554e2a4d1227031fa6aaad2ec5)
(br 93
(k 7 11 0xc53344858a66c445e8bd335f23444eae60ac1354314d12e60a2e454b162287043b1443b36223d4cd3e4439130560843aa5aaa70d5549a2b718a136a90a754b14b93460a17ad12e492a42c57cd7c5487aa6a5cb053a3046ab1460ae52e31452b342c8a5334f59ab0422552d5538a93456f0b)
(br 65
(k 6 8 0x3552e6389317b110d5548cd44d7b0b7aa84548f71ee855287aa8485a956ed1063c162a41517142c72dd627b858a0a5ea14872de16b9)
(k 7 11 0x2b29d2c5730514220a9d2c573114a45e9aa7a9a22f44397a1ea5d5660a9d2c5730b162c711a5899a1fa66a15f2888c112688a160a225aaa718e0cd429ab4d57d4e3448689b63ae60a1aaf534652156c7344b919a284f5608f56a8cd1ea68bf4668669b6b30d42a9e1631c2158af908525d8b1722631450926d1ac8b717afd10a5c9823052ec77ac2e7275))))))
(br 83
(br 124
(k 6 10 0x135215051a22c50586a9420a85959921474e62682a15a2fd1354c8869b50a1554c94a8568b349e89966b540874ec44a16a8a3902499d50ac5)
(br 104
(k 6 10 0x3345698a66aec3d4cd4c88352899648b2234a519a993066a21a7525a7ac4cf7226fd1324cd4acd42c2c3d53216ebb468992b5262b44a4e686cad0b05)
(br 84
(k 7 12 0x2430d5cc45052221d60a177110eb0560bd41d50ac522225285a8e509f6f541849b14f53a888b14445354391af55db548b8328ea434da938289311a8526e22ad12d4455a354714458a26a10d8dcd4db69105adccdeac9)
(k 6 10 0x8a9aaad17664890c654556b148b88515b17588c11825690ab9828b112b42ae4c116246ab6222b4c1648c132443c44325631740c342ed9a648669b55a31466ab68a3144d4dacd23626acd7dbf62f03))))
(br 91
(k 5 7 0x252d5176216f5548bb50b444361682992b90d5415762850d58868c1486ac4d6ad)
(br 75
(k 7 12 0x5eaec2ed9a176835e9aa09d41890a26bd5dc44898a9226bd41c2deaa124220e0a266f94e9ee3e45e99a7ca8576d10b10e2a93a83e64a89a84d5142529c5762c481a6d92c50c57c8f53162224d1182852842c2d7a931325e8bd8b9332b721889f282a743e50d429454e57ab14187d22e8d0fb0d22e7ca0b3311a628f95293b2114a85a22315f26d5d8d13e47ec0d92b9)
(k 5 8 0x26a832c4324ee3d506a9314548834eae4858a2a430b298345830b41a841aaa931488ae5769b))))))))))
(br 106
(br 122
(br 133
(br 99
(br 125
(k 6 8 0x16e9554875ac93d64c7c4895a64c9c509524ac5b8dead27a56b252a28437a9c39ab5ee13f48ab57f29)
(k 7 11 0xad4ac55a2215b119788996c4c6594a568ad2cc9615a2b57f292f9050ada4cbc56afe4e0a9112ad37a3c37aac2f5425594a089a4ca55a8b89ccc828ea4d602306921d491404988f788ab51224c49a227506b46a44414c637a22ad548a1142754044a8f72fcda46a44549562254aad9488d0e72f12d4a499cbe929fc4c3a9561666f4ce52950adb29290bea88eb2d39c1447a261ac8f94bdd92a7))
(br 94
(k 7 10 0xa14b887535555fca42ccbf1674fa49f42ccf212ec526a8f5485f880a869f3594a2c10ea99884bd3b490be43aa6224fd1f1272f0d22fa3c509664cd3f5da1c2464eb715abf94becb4a0251c5f95e65a4d23988af4ac5f8a14395e939488332cb32fcaf2ec5fc066a99)
(br 89
(br 149
(k 6 9 0x11f095939bc1b4fd0e73f37839a55053363ea7053d15338292a2653306f369fa8b8988943a3c1bc875499210e9528532af)
(br 164
(k 6 9 0x4b45293b55266226ab1128760c0423caf548a93d888aa50e2bcbf52aec29f452fc7f458bf99ab423caf13da79fcfa7d84a5274ad454e1fd6ec9)
(k 7 11 0xbb32493c051110e49c80a1d0544905548bb2b3012b53249ccd41593311322ed5229c9915b13ac84692a44a9c9964cb419b4f56839a55921646d27a9580ca418c99ca454a1c99aa8449526312a29d9a3d94b2915e3c97e990998d94f94a1d762bc2bd967906d1cd4e3fa5411294a354e252a74ab35924a493a6491d742fe4e43cce0335)))
(br 84
(k 7 12 0x18acb0b75689723d8a8b15e0eaaf65a64252c54b90e5bbec88a5a44c98a1c829ee43add060dac529a82a52b7488c523eb7569112628fadd762b55d4f41bd1fab92299cb59221caf1828512a1925f82c7c4b5920e643cb582124439d58a6f95883244af3244c8c994a542dd065d82fa34949b5922dd22f716e4a4c5488989f73f2bd4f5da1e6aa7)
(k 5 8 0x2b464aac47aec1331f5d81bed2406b299608489bc57551369231f64a9c26294b3532af)))))
(br 145
(br 91
(k 6 11 0x91324254a957aec5ec044a50181a842027ba461212b4112a28b296685f7bc9447a3f0981854a2e42ad0fe484de8f99223d1f0e67f80acc6494911a1fd2ac95982869f0114f50ca45688f5daa642a7)
(br 87
(k 7 11 0x14232d32ab06b4c98a6f19209935b2ccd8098a811324055665849a65769514e0d6a7648ad24248526a7628952344aa4456a64a75daa41528d27481a65761849b2349d2849980862ab41fd1a409330137acc2b4c52565215a95b14f20ad629e4fa47c12f2b2b4f244d22c512a2b495a295244d22bb12a3f9230184856a4cbb20a51c59921569bcd64ac0532bd)
(br 83
(k 6 9 0x2844c97664a3c1b49164c7c5d98b21047ceb2b608914acad629923043a95b53d5a1d656c537aa412a6933602254cd6484ca4a66c04deb3)
(br 71
(k 7 11 0x12662992a915281992ad15a404f61ec62926ad0a491dee265272b132498df014daf447c549135ebdc22ca989b165618aa9649210da4d58b030b224612284d2bd80aac4e98a3155a315920d28b0f266a6c92916669ec938d24d99aab80acc4597a2648b54a0615f39c0434905264e69524313598ad2a4265529b4992b22c5ea4281d3c22e42164a29230995c4d56bb)
(k 7 13 0x1bd7aad0c98189b5eaac5d9034858a18a1eec93155a3149b5dc0c0faaba7936bd2ccfe04daf55af72b2122bd84848c25522a592c5979013244c85e92a9112b4584cac5d89b3d94524a4a9f459a6557038f840536bd1015597a17a9154b1458d2726e02b310380894c0ca9628cd12a909e4a9265660beb3ca4a9202991414a58a795eab4de97)))))
(br 151
(br 85
(k 7 10 0x152c52f465c0c458cb548cb818cb2741f59684bdd7a32ca763a446597a26ccb638bd31c5798e958f84db1dee18250b1d4e112c722ca715d368bd2358f0962cac6286f4852a0def725284b144951222e5223e8984ade064a4629e43cc257a01bcd6a794a44378d64d9294258a790e61cc99a5313444fe49d1137a258ead0cb3dc99b15523dcc5818a7a268926c568f73e86d489134491f4aa9d8ec9)
(br 91
(k 7 13 0x142bd1f66594ea91f63ee3e17ca17b87daa54e83052d1ea7458bd40df62aa7dbdc556067dca596910c7a59f622c9298e891167daa492a926397b097b82a471908f724e0689af6ada2c55606cb12781bee52ad13f538cb8198ec9)
(br 73
(k 7 13 0x992c693ca55abf0a76097e242cb56992950c95695e244244fb94ab57f0312b5399222c56c249086d95a9c4394efb628fb090c9e667db147d92162a9d96a91321371f849f62640afa9a65371f424fbb28999167dca5092e8ad2569b7b84bab596bd0bd509524d95e28452afca714e9b06f54b2d220bd84aa41cc9b548a94252932d8aa718aaf95820b1fa58f795a9d92c7)
(k 6 9 0x12b4d996bd2bc2f48ba3afc4d8cb26d7af72523252a4ac959f6c954a9c1167da447db247d86d53cad522a4459969115e65cad7ac5))))
(br 91
(br 148
(br 125
(k 6 8 0x2a6a91665ea068711b49ebea78c924412e0747096246c62fd4e3e9524e14556d4e3ef70499b48b13a2067149af522bf)
(k 7 14 0x7bc0c89a425f86b4ad6c90966ab32c0da54c613face3632cbb1bc5d9358d9848097630945244df6b142334bf8fd4e072503791f6b54e7e18e59854ab64313a782cd4c484b36b2d62cab57e8b045bdccd23695a989bb2cbf0bfa18cb4dc152489edee1527b2ad1239d0ebe32cf7336a633513a3ab6070923e46d420959fa431b5491b4044ab2566a7))
(k 6 10 0x11317628f137bcfcb331c5ec9c2a5761a4a97bc848483258e1ad532529e964d5f71f24a8d84051229d92b30919289144d1b53aa67e47d8e1169d1ee47d4753aa64305))
(br 85
(br 136
(k 6 9 0x31d4f1f18aaf0794257a14ec959943638909bd091128f0dec719263a9e575f059a3d0e29c7f08995a428f899092f55f47)
(br 130
(k 6 8 0x11b07f23e66b305d2262629e3e2555f2b0738f8629671b50e9e57c84192c7a78224c959a9c1a54e64b1e3e3155f53)
(k 7 12 0xbb2a489a12bd0de265278091b52592b331c44d5a64a4a2ab2719b1f22666d0e121fc8f4cc0c8494e19b094851e1525ea1c53a5443a26909dc92a433d37cac3dc8b0c52544aab69e6f638b31ee4ab1c3356663b254e18b2b3255f5312a5994e256908bd19662c84b3a7a5c8f8c959a9cde0c584c0c6288b56942bd192b33f880c84b4ccc53a4a8710995866c26061be431347865aa4bd2555f47)))
(k 6 11 0xad81839b14cb5492147d7a9718a65a1c2655a24a7354a3c1cc870ad39c15522a4cb90a9c264a72865215b054a5164a4a121d7abf0bb4a911414a73155220a4a57e9917e88c257aaf))))))
(br 102
(br 89
(br 133
(br 87
(k 5 7 0xbb2b4c90955d95a6492932603171294ad0143880a3592a7)
(br 95
(k 5 7 0x2945e976952225ea42444fe9d07b2ca8780a844ccfb349278f9134054289)
(k 7 10 0x2ed0132464adc46452a25062257610ecb80992a705d95a64d3d274b880ca51911a52a244a912c953c7c22c854a9191718caaa8953853a244b54e9564849d4f1f32e021969512a65a5d5a6f12a808692026f18c64895809154e4c5f60a2cfe324fe5301438ad037a267ea78986f2322f4a5256aab714e528cb2f52abb0a79892ac912a509290fb2165ab69e7f)))
(br 139
(br 128
(k 7 10 0x11aa72dc2252a4853a26d1b4b91f089a4a154e6f13f55976a58ab40c4aaf4a143936123a4aac6f2069fade267f17a2f536236b7242814e8449bc8dadc814a8514ba870ba7b20542bf0f6379314087b1bc426628107f46b24e61bc1e53a7b176538bb3fa3646af)
(k 6 11 0x29cbf14eaf08d2543ee3e8953b24495f64845fccc5bca53a0fe9d077a48fe1f7258fa5d62ad12e04c54a895392a6312a873f87b089529034aa1d7e2748d098d4502951ec529514aa1d5ebb))
(br 145
(k 6 10 0xfe90ca45bccd3a2748b06fa4a5d62ad1622544aaad4ec912a5e89d57aec4ba4a53892a5ca78f92542453c4c9b3f91f40c84af51e494409bd5f01)
(k 7 9 0x2c437992afa8e4781e4de64d4c8f82c04143298089564a9c828fb295622c48fa254e2240fea794a559223e059a4a76670510332d122749732c908da3fa2d63295688d14953a24ad24232e669d17a8f845a24611fe069513f4854e9291f2f4cb99c1602b7))))
(br 86
(br 139
(k 7 10 0xa4a4236ac43263e951621332d47c8f91f09b8f9de5ac94aa9c408fb0fe6b0fb35a063e0d653a2e2223e5f8189091353cfe9d1122fa542ee922166f47e52913badc1fc3ee3e6f2dc7b4a88488925a98a65767f4090b11333177031020ff13404f6a107b5dc4516bf132136bb10b90a746492151537014088117685a652aaf)
(k 7 12 0x23ea7196bf132af1098f91eab25242ca764857c8c65a3e47c3fb2d7e14b55059186aa989bd5f0b4c8cb0bf85888a9d561dc29c82cce9292c4455652cb5b96442d4265a65172108f0de4cabe4609b949b42c8f244d328f5592148c48d2fa4c444789ba5f132cca447a46978224de8f47c2448bb18b11768ba2966532512a2528947c2488bed6f03))
(br 95
(br 91
(k 6 10 0x2428ba5440d1253a0c1968b448890876591742cf90ea34ca5169d1293e596a74aa4422f034e881a3f174a882a533345d7b01)
(br 133
(k 7 11 0x224a14048894e24440c0448a032150a2c9492d4a50e4051907b50ca43a8cb12b43abd76999092911294cc494c04528de14abb96c662e9511922e232897da554a1197da628910e988489bc877da554e8889107fa389137a65962644ca2e9557be421c8b0aac5c9aa2e529140542bd)
(k 7 12 0x4ac5eccc4a5424a92b3edf2a70cb15e4cd2965c852a286a7424fb7c852c9606bb043ccd3a0a194a1d4e29cea1429d028652874aa9d2209945c9411d3252c6440a3e14a8781a2412eaa9885b545f64a606578991f6a51f698a04c64c4f6955d80d65d07fa59ed428b0f62bcde950949ed42bd23e25c9d2555e0f6359134550a060317)))
(br 101
(k 7 12 0x9189985a5c5e94eb10952c44a9632f43899039a9f354ca544d49ac2d2a254449313ed2b2f7ca1d4ebb0fa5083fa850107d48a02975eaac509322edf22ac91a9c40aec5392b13d9a90ebb4cc2d2aaf098be5124a49d2c44ea47032f60220c3a87d9fcacc7c98a3f294e93147d2906f98be54e9108b99a424a43f8988d73346cfb43be54e57aed2ab7)
(k 7 11 0x2330b4baf448d424645896e89087246b150c062e2dc64c2d2323e5790b438c955cac2456e0ff2d29258e331f5d91f6491f2bd231bc1ad0a17e3eb732603174a88cc2c465318b91185aec4a845d232d44addf2a7)))))
(br 132
(br 86
(br 139
(br 87
(k 6 11 0x44d925fa9c1227b26c489ae265fa2a2fcb7a2c04548f25152e1e51a48d22c52565f8a4cae5e08fc051a4cd1491a583ac4c48afcf62443586196a556ebb)
(k 7 10 0x2ac9b629772f25a26e9247c96c0cda244324ef2d4a94f17c888de9b5eac4888c58991f3252a32562a709197d1655899d1480d3480d3e260c58897a8b26c1371f2d97aab97b1c40e529884bac65a8f8a5c7cbb29e5e2ab11177031622ec5b4ac7d4a44d2f12aa72aab117b01162a5c7d22b717a888bb0971f1770307f44c454a17a8317a88a2c2dadc5e9ed22256a5c7c8fc0c89a969692ba4c44e6bf))
(br 151
(k 7 12 0x22265aa2a4c9418aa98f8a95784baad97450bb1565bbdc319560b7b898c58aae8b1fa48c519223c9b2bd765454b1534562a4c47d2e47aac1f6f747cdab792c0c4b8f74d95e2c4938f72fcbe910a947a6c3168a4ae2aaf498479e496a9a91558548c23caec915baf4658bd11f48b2d6e47c5464a47e931123e1c58b03136bd0b7445124a897264fa47d254887f4db2d56c7)
(br 145
(k 7 13 0xab18a28a9512a978f849a5459aad1e2a49557cac1bd3606f58a6ca287f536ce2ac515627b9bcbe914b88086f549329b18a914787bc056e2ecc51230157af46285b9131f16ebb4052a57c629666f28b1f2dd620bda2c7c559367f18a5154d5ea3cb77bc0c53a024acc50b757c06261965ea92af9bc809fc55c7d62073479ec8b0fe8faac55a6deec7)
(k 7 12 0x1cc4aabc4ad5ebd15f030a9b2d1f6397a1fc92c7c47c4c8fa8ef781aac17a8f95f5363844eab4326e0f7130f65fa18226aa95528e75f28a5891f7bd4c3dd223995e89d1e06b7206244af5e81fcf7a9b1cbd12d49dee50d4794c0d6e292b1206f70a3c0cb33f9472f4b347c4d5711))))
(br 98
(br 94
(k 7 10 0xde95087958875daac4a8a387591d16560ee28f1748d1b455dabc5152e0afa2de6561661967bccd0f3580ac45155e1bc8f11e870eaaf958875daa497a2e12eb112a898beaf9182560695c8c4b97e4d9475797717968af0af2fd27371162fa1e6a91)
(br 150
(k 7 11 0x4ad030c92ee0663cbc6386f1630314e4acc9256914baa495b1ebe31c15e95a3c0e532306d2cc2fa55926394509736b244ad1e0623caf11e2555f2395aac64846a9caf8988914a48a2c2be96a94384d9d4c90a736a45620da915f88b26d4b23f2b2662be4652aec29cbf2587f2fd0e2ad5f471223f94f4bb252b17)
(br 70
(k 7 10 0x24c1fdf24aaec7c893639353262ea712aae87f47e2eb30639f31325646254c79790e514f925e246275d091b6a03351769aa562eaf0c714e4ac7c7c9664aa3c2465b4a98eaf958af15f173e5035d8b345ca28b39ac0e02ab)
(k 7 10 0x4d5632325681903888bb3266a325f2ab15e5588091148d1445cd5631707f2448731e5e57e4615e5b2cca2a5e1fe6b033e4406461c65ec75585fcd45f8a54ac7c4a922af8b85994e40d4b2314e0f64dc7d4b1721c31d4e1f72f54a4c1bc8f47e5647e022a49564aacdb5d))))
(br 128
(k 7 10 0x18e65966ab11ab716ebd0f7254b112a589f58e18e57a64a6ac4bd6582c64a495567d26a57a342bd3258d34bd59c8c4d8b18f88d132bd2555e214af25457c4c534fab15384c94e40d626d07f4d8955893248af57f17)
(br 95
(k 6 9 0x29c8b9292af915ebd0bb7c8bb81892a4447d2b2b12abb4988cac57b2f16240c89528874a97a0da4ac0cbd48adc0c699538a707d8cac42944d968b136a25062c5220964cc6330a5457a06889f57717)
(k 7 11 0x1b656649115dcbc7b89144889255f2b71130c72dd2b1f448832571315e8fa5428f139292ac95388c8955ba0c3eb25622547d2f4af12e25a5ea54fe464a28c69557c5d76b32322ccbb0915587ba456e16e912ee5ea912f96ac51225f1f16e47c8fa6caf9188f9f6bb97cb52a2ccaf11f3dd92ab1234be4ab13e8588b75da557acb)))))
(br 137
(br 139
(br 95
(br 136
(k 5 9 0x8b03d916894655b331474e89d2f54222d5b292562252211648ca55ac50a52b4f6bb)
(br 48
(k 6 11 0x12d40cbd112404bb4a98a69284274999697a50cc442cde4c5014095726321a3abc206162f456a868e7d18a989294c4ba408a11f294af68e2f4a15ba44858f615f0b16650ca55a206871ed76a5)
(k 7 10 0xa11428915a5dc64315221ed43470f7011324883d9174d509550a58c9134d96c2c2dd3a1224dc04bb818b11bc4ea028109d4085d1bd2b475792925242c7ba39d4485fb0116e910f6ad50da44597a1fca751c52aee520d2a524448af49595a21c4a9ec8b48a86162ecbd28aa69472caa3cde425165298a86024b)))
(br 98
(k 6 9 0x285222532d15b1152a2c0a194ab54aab26c3091a069a79928d968810c746a44a550894d145d95a48d9622a71477c8872459215b45048af4ada2ca62204daf5226f28e5dbe496863a6b251aaf)
(br 86
(k 7 11 0x4c65a88b240a131a2cab5882854a8b2ac88a9e52156bd1562ae8aa18086b0febd0b33f89fa2cbea185b1c818bb42cee2ed7a1fc2fc2d42216892c45da16285631920650ca54ab7119164f629cbb94831d4e3f899244d66f2dc326630516f45809311925b8de770b3a486f98a3616af)
(k 6 9 0x13f4eadc7eb04c91823f56e851fa3f5825ba843f58e64abca592d85a5629d92215032f60242cbb0a16393f5bc04fe1930b0c2204a585a522949d24a993daec3792a4e9234c99250c055eb3))))
(br 133
(br 83
(br 124
(k 7 10 0x911927d0598facb9ea549e93a2fcfb1904294a871bd5e2ec91325973111a2fcc72de9a2fcaf19618c8b5f98e7d2467a1f4914f45f89165cc5faa10851be7e2851132c1650e37abe56102595d857cf592c5)
(br 99
(k 6 9 0x26f5d1bc4583ea6489244debf0cba28cb4446291150a445799688ab6ba244c92ba99ab6932f105ac9593a94d2b32d41511488812945799759156b8c455a0ae37d6602244af1cd933f)
(br 89
(k 6 10 0x1bc6594321088a1ca55d83ea846f80993490bb326934f0cbaca2241846c4576214cb2860228437b2caec44c93e888aecc952cfc235920c68d25495a649221d42af)
(k 7 10 0x28431597050c927489a499731037cbe8b290a548e92649231cc3797e57b2eb32d095afcb2cfe5a314bf508bf27e7f0913fac46f6588129452a1c3aa524c9bd5e2dc29542c50a143afc5fac517212221bc4467ec5196ad48840b14c921c65891629bd5ea9))))
(br 76
(k 7 10 0x1765ea3cc71925e86f63abc4789d10ebb57acc2cd8e4389587d1153e9bd8e7516663a842851a3ebe55ecb17a2b45e9f45754287258cb1f2af37844a84659f456a443e52b318f615a8098c7baeabd023e40fec756a854abf)
(br 69
(k 7 10 0x2228f11ebd0779087f23d7ab71422f4a1225222854a0d650ca428652556227922250a26bac7056a94bb478ab2b42ad2956a958ec515a15aa5638ab20455c442baf42b622a547acc4e84d2c49d2bb0150888a74ad0a48fd5d56a84fa4445895abd0889fd7a1fc9d43a8522bf)
(k 7 10 0x17a4a95ab717abf11e55b1c18ead3f842acc31b1d1ea517e142bf958bb142cb7c895122a1314bf5e87ca54a51015fa856687052aad8a4b4c75f855a45962a48888942a95666f037aad8e444bd17aad17a7cacd1e444cb15abd0f643a857e04f592c557be40f28cab51e57af47c94217b19484f947ace9e7d))))
(br 91
(br 83
(k 5 8 0x222cb2024467eb30ad3b8b3508952459617677284cb918a1152ad88c8426250a4596f9)
(k 7 12 0x14248af4b3196c709165be44e94a2c4c94056625413394d552a988bd80a4596274a510332d6240e02910bd32d2333569bc4a82bd2abb3245493a1fd233e5294a853e52a3bdd4291659473256625f0324697b1c818cb253034895e6f56c948082751251c3fca497a53554c52a916590113a915f80ff21919dc9892194b2c7ba8e9785f9648f94c0c9488f7b8bf23e02bd1624492981a955a8b))
(br 85
(br 151
(k 6 10 0xa9254a29f2a7122c72062ed7a09135ac4556221235565a9d8ead0bb5e86595e5ed14fd9594515ebb266c97c89b24aaf818a713644ab58ec5)
(k 7 11 0x15aa512147b24818ad659012b4915e92b2cd03649bc629763dc29d973d64be44955a224369f254c958a15a7f7b85153d62be49e992b353c44538bd40cfe2cc62c0cbd478a9254254dec5579212562b4b322ca790cf427ec55488f59c962232cb31665ea3c62abe0b471167c98e2cc53b1cde2ccbd3e490b1cfe166c93dc9097abb1922227d26e56c50915ec051e095a3ac5010f94965663b155f23))
(br 145
(k 7 11 0x6297a0fa22c7d90ab57632501105a497abb59a3c2f4404bb59a664209959aec5d992c57cabc3dc4cabc5781fd7b013dd16c7568a72b40d69957c056612b4a8912429980abc808a99589ea65f2252ad404809f58e40566a7658cb404152bd478cb5384e936ad2444d9d55f213e44b511122bd4792d27b11122cb53929122a928a7ebe44a91a48c94a5a8ea6a52a757cad8a6f)
(k 6 10 0x48a2c3f562444a153cac49606bb1762ed7a17abb7c8bd95b14489925f9625d95e2c4bb818c915e4892b62992a713262aedf21d4912ed7acb))))))
(br 147
(br 72
(br 91
(k 7 11 0x3e43e51240d3d2a64588b81a752a22d7abf0c71ee27a5f2eaa5121f70b116539f7294ab2c658cb928a93e54e42df6a1196468a732d034e93322ccb5ec044a49799685cf54e1f6935e8cb15b42cfb3b996b1639330595f91e8b0f254c941552ca2ccb94952a79090147d2515594bee06ad)
(br 133
(k 7 11 0x10107d57b2c639015e996ad0d65898a2bd974f11e63847b1d8a31d9608750a2c6594a5095ac71ee24c8765af57f331428897e22cc524294b2c96b252a2c431cf4ad27e534da24d5ac5549f209362942569cc56a24cb13d9797f3363a9c5f8c5548a1292bf26acb5e83aa542f8deb10debf6384bb2c49a6abd06f4a8a7588ad2926f5fb1e520babd0a12e93d44afdf2fb)
(k 7 11 0x94a224790129d1f41453c458ead0be578a749622cb1332c4a72529ea4d7e2bc63a9c5497a4cd8e930a1998f781899a857a876592940c90b2c4f6b6a49ee4a49765af43dd7a32ca763aad5a22c31eb67d8a9252c7538c715aa9928a92f4c765a4d8b2f18e27b2f5395e29caf1497b962bd31d5a20a1521be533d90a0763206c9629030a79e8992ad0556b1c314de1acc5578c547af60323)))
(br 87
(k 7 10 0x13580c8c4aa7a257014c83ea0335a7c2c19699859232dc4ad330b568265670b80d148a8cb2b6162f60210ea92ccf953864b1497ab44d64701a0882d4d2f9296c32c65a661613d3e88753a4ac5648539325997b0b27a4c94f238091514e92b141bd8a2660253c8c47e4ab7062aa54e4cc2d5b2121664865a46990cb4c84ccf505919f4a0932bd808b70953787b14e6f4cc2d5ac7)
(br 82
(k 7 10 0x7cb1423d8a25a9921d7f0b0b121655a9d6640c4ba4a96a54439334951ea92cd8ac908c96e8b9084a4949b58a972fc7b962b7818bf026a2d62b75991107dac652b748c5b8a755cbc264fb2d8991574950c2d8ead)
(k 7 10 0x990be7c98ea7202266c94058a222b32f55a3e54e6f14e18b2588a022f4c70f311568b32a4953e42b51e53c8453b1d935f242819965e98e314b12b44953362aa47c92d2b48754a9cc764cbc2f4de3dcc54794e638c723ca76484a57a6f105599055ea3e0323))))
(br 152
(br 87
(br 139
(k 7 12 0x4ca54c732480896caca2a1d763243e92a2553abb11a4ec06424ac4cc0448d32bb3260ab31764acbb0d70b978bb1762549d85c645d93aa928e918bb52a644eb26422ec808a763976990fe2053ac982ab42452a25a952b6322edf22b45d95a17b23489dd52123050fe3790e55c8592c50814e97a2047b56821d769d2f4408f637ab6ca2eca10bb405029d102ad398ad2ec5e90b7ca44babf)
(br 83
(br 133
(k 7 12 0x5fa04c914f52cf9828909f2bb404908994a68b2b4a89918e7ca56815fddc266562048d548575554c965f22b58f2f056b1552192c57c899192f963a4c32d5a324916289948426593055992b52c6485fa655b2f0c982cfd8e2a5292652a1972b244c97c9bc40542126565481f4fd5da0249202a15992b28e9f862cd459a7aec65a45f287)
(k 5 8 0x7ccaca58ad958a93e52b43cbc15aa93e6563e5216498e19662cac908cb4ad8ead09963c04df23))
(k 7 11 0x8a8a925652ad19291c0424552649f2c51927c85dcbc5d8bd31e03230ad284c9598915e8cb315f30ba79f42b44e98ac9a98a93e68e18aa918af918ac7978950c9639f30591c9412b5fa4e8e12b2b12abb17a90a56ad32e5e2f465a746592159aec31d2a28643019186b2545d945808bb4aacc31ca12caf9388186569312d958fdaeaed2a4fd2b5745ed9602bf1522ed66908aaab501638bb7cb2e1699)))
(br 77
(br 139
(k 6 9 0x40480af44863e12b1f56b24bb1765692280837c7d92c51121233255b05808ad4058ac723e47e421bc56a025dc8c8f9234ce5ac982a9c4e91f25252a9e56489761321ec9950af602bf)
(br 145
(k 7 10 0x132ad07d62b246391f23d6623c284fe995ec045e880b1d3218247d8b2b202c753a4c4c91f3144aa9d9247c991962563ea7958b32f42146d1f4fe8f892aba7ec7d2ac780aac5e8cb3165632cbd5688facc1ac7f45af6026f)
(k 7 10 0x14f2b192f91f24c862b2c80af44a8bd2a4c982c7cde242c912a47cc982b1cf953d4c65865aed7a0a723e9963ab49095263b2412aa78fcad56264a752c53d4c64b1c17ecb4c82b5521258e7ec7d4f2b1fa549f25ebed272f)))
(br 95
(k 7 9 0x112438bb4ad330b15a24d1f7eca421e16b3091142ad85b1c21c31cb6998589498e915084ea64911f61c4891fa954caed26f906d1f54e10a7c9c53a2aa42a751231c96a552231c4893244c7c5987f63a855a3e4692c63dc7d7717)
(k 7 11 0x5bbe4c716e5d9929512a12a915b98ea114e2247f23e85a53554184ac7d760a731c7faea5a9521d92b311e438a14b48bc7d2a1f273538c745c4aca4a94890b45c9309553c7d7625485a2f2d1661568bd7485a2f2d4ac7d92c51424c84c993218b82ac90c5d4f1f0898fadc8f926c94a850912b75981f6997b8992252b0b16e8b8a7256161ac44a55571f0949132f358ab7ba858ead))))
(br 139
(br 98
(k 6 12 0x244710b32511b0129c4ad47258ba1fc8752a463f48d5384ad7a469e49137a541fb01589420fb0117656a9d024043caed2b1917a2ea22244ad379232b54ea90d63d846a472995846a9d76f9)
(k 7 11 0xa7099296a592882d4446ca52abb018d432b5389151c31cad622949916220cea9525648a86162947d0ba31a5576bf17e31cb33e91b011191554892b29264256320d6b7a49d6162fc5f96e7f0de5b9ae0211aa920a9910220532bf538792529111aa92469906b4c9ec54add76ad))
(br 83
(k 7 11 0x7ccac5d8a931e962b4c512a5098a569cc7cb2e572f023f2b82a529565848652914ad8a2a495b1d5a12995b1527231765692220a691fa488a550ca45d99699958c528450c04ad056ca596912021bd5a99638a690ec52029910143a85662849ea545e65ac50de47e0a32cc735ab552264a51f4659669509190a7a9797e24448afd0ea124211b214a6565db15f30b)
(br 76
(k 7 11 0x2552513d4ac2c4ad2a18e4ac965e2ec95a8458837cacea2d73d5da5616bf0952467d588256959ea3275859250fb0b48d76cb121918bd2550527a92cbc40d215dc8d264151505eafeb60f6c72cd962952b290c7254eb210bf9fa431985ab427a2046f5692b65b1c40a6a242ad35ace1701)
(k 7 10 0x25e47c65ca4f9958a9243293e646c540448d8a809237c85d98b2f0c55e85dc656632cc57cc2c464f96297723a79f4948c52dea64a462be68e5245d95a314629be57291293cb1c1272b2ed8af91765688713d9595a6f62aa65e06f949294a85693d959bd5228e752edf2c518a3eac64725))))))))))
(br 100
(br 133
(br 122
(br 104
(br 87
(k 7 12 0x174489573fc1452e0a4ad32a31121563fc1459a8c9a2ac319fcbaa51132c30548838a0a912248551b1428d1225e750e305488448e2ab25b0552c343a9134bd322ad8afd0910997dbf4c79784ccb6262b21fcc7a5a8e24489a4aa32d829f482a5e3f52620a7f4bc3fadd324d42e8d72f1352f96f0544d22315012dc17e56a9a4d46bd)
(br 91
(k 6 8 0xa30fe99035cbd32fd2621466b24e2fc7c93a3e5a9521a122a718e48aa44e4bea39492926afd296accb5328d0993f8771fc7ba4d2224ca79fd46bd)
(br 83
(k 6 10 0x454991054887f1b42acda712654a23c389331f4acb40bea33dd051d5223dc38c154b0d1462525f1d6724b50d0a362ca4e24ca34a88ea2f98afd)
(k 7 9 0x4557aa314ab30993e91a24c8d4a86d4dc82ae42f85f2b85f49af54614b510d23fa0c49e0a51c047b9464b60ab959871404952e495863a797c414754883aaf50d3c90d2f49acad472755a3c51894a028f08f39a1a9354846a8c3fa956611328d12a50fa8fa5556c7))))
(br 99
(br 83
(br 58
(k 7 11 0x234a315d254f73e95d8f86b28c957d92f12c5f20b272be1a710c62bc3b1ad268f012a73969faa5479f64b53d8f889cb44a8d73d3eb04224952d90d518a4c4cd622635cfd1f0fa35cbcae15e8fa8d1323e47c14c624f2f47d56ad)
(br 168
(k 6 10 0x4491efd105479b4415822acda950c13184a9c4c15593912a71829f496a4e112a3b8897946af94a344686b2543c9464b4a93586d4aca41b65296c14de44c57a8c47c14c61e48925556ad)
(k 7 9 0x11e711fa890ab86982952528d12d829560fb39cfe52ad272968ad24e47ee28d31871294951024692aad948ad255564914a4689512a568ad3ec1449ebe2b67f293788f30440ab47ba5282a949e8569fe520f4492b4a3b8a34c607d2b4f24ac7d565f)))
(k 7 10 0x29494a543aae4227292ad1213f8995e6b20289a3ceaad15697897a5cab23e26226ab599f42acde1ec8992a6f4787f4bcab2268f3e851c341354295a6f82a3d721fd67330f759856bdd1e15ead2e5460dea30feb324e8fadd2afb))
(br 89
(br 87
(k 6 9 0x27294a5a0de4cc4dfa488a726429d1a6f518a766dc48299a1468d538f623455d4f5199b29414de7f)
(br 71
(k 7 12 0x29c4a9ec6f9f924b716e3dca320ab914701448b96285452b5f20a5712a1b60a519bcab2dd4f2714e3e9154c5291bc988df0d06f93a53352489aae4952ac4d58a6fb387b1bc6914ea52e4a492a1fe0a7da8893a52f72556f4f1229984cd065a1f437a9e920fa8512a559be5713)
(k 7 11 0x2644ca9cb729e3ed6e54d57147272a26696f4f53c7c505339393f898fd129999facd3169e19a335fa895b899234cd0922259b330f2254c1a896e13544b059a6d0f2898892359afd19aa3539bc5399a16ea79f87d282869bc3e92a46aa248d2966a9c10aa594bdc5ea0a94ade9e7f)))
(br 94
(k 7 12 0x2647d18a5c95a4fc15e5ea787f26b4f55b2c8f8fead3e8ad23eb94ca5c5494620c489dc23eb9a79fd32b70a35c8b94c89aaa489aac50602ad3ea3cab922569412dc3fae5322453d126a333462cbdf6af)
(br 84
(br 83
(k 7 13 0x27b1f15e7b86d1824c9f4ad399bc2226dae8304c617caba66c1379f4585965b9328d1221d46f398cb1c4c12f96e6d9e8c1264b70733dcdf572453396894a5a8fd5d3356cfc28cea236221cc319f5822347d4ccd44a91a2548dbe8ad222910e637a544467a56d7cea0be17d5ac51d60b0d)
(k 6 10 0x26455899a9e6f3a9f449df6b71f60fa7513d4b480cd4fa6b4cabc1f4aaaba0eb555767e994b96e1d55ead11e07b9f8cb9aa5c55a3cfa245f6c5))
(br 134
(br 74
(k 6 12 0xea6f5ca8c23c9737ab453cde53d1eab0ea7dadc334930bf0529e1261fca39697ccdaf98d820fe53e968f98c3a9bd5a1fca32443f94648c156e49c54c7738d3d56a7)
(k 7 11 0x2bc57b145b95e17d1ead1ee829824687ba0a916282fbdc25a5f36a670528d5aa711a082a44deaf629335c88902f98d8a66896a8c4b56ecd3a8669c4b782a4417cf21bdee8d538970af17d466698c23c5f2bd4625d9a7514b2734f5387f99c143791f53837a5c8fa7aad5a77))
(k 5 7 0x2e4ad37a5ca09f61766d4c89956a3c9a87d1ee39a3cfb378669824b0e26095a5f49e3ea7)))))))
(br 102
(br 83
(k 7 11 0x22e55cd40de972255b0512244855a5c57a255a7513d4b535263055cbe4528713067e8889120a414a586a6b270a5989355ca1b4f8f8a52355eb315d45d4b9881dd5b21434b345cde978779f8266cb210ad909668bcb498a9e3ee4f350c6564ea49d568bc363e95)
(k 7 12 0x1054b4274a382abc5b86f4b91757c3445d2e3ed0d26625c7f8bcb56e950bd0869dcde5eccc990772f60a53e6b174b8869324d62e77086ccd1796a541fe2e7d87f4caf56e1f48692d4c5358b9dc8b9357d8774caf55eb904487f42a8c910fe955b94f47c1fd567d085256262e49e84d86a5485a79bd2e11a449f6a32955eb3))
(br 92
(br 167
(br 94
(k 7 14 0x11a489322458a10d3ecbe7b4e93d45451cd4eaaf10d4f51512f8aa669cc14434fd4f64245e728ad7cf73f87b4e82f93d4d4f67d62a5c455a24d58a4e935454ea454c50be7ca74753190d18b05079628eb3522a4d4ead155a3c132771ed3a2749128c42c544e91e4a947353a829c5c20a8aab51e4d5225192ad120a8aa64feb7)
(k 7 12 0x1d44790aab45c7ccf465a2e1328d598a4a62484a3a0ab5a31508f9a84c50af94e898c5ca488a9fe62d1569270fa0fe7d42ace7b0527a9c91529505a48b790917214a59a93d4d5f2293151464693b3568bf44b8fd4e87d45d2a2555a1f49cc5c0ea4ea55053e8a54d50568a3c18cab5298a828ad3aa9c3aa0a27f174aade3e4548bb14568774ec14275a2147173b9d55f0d))
(br 137
(k 7 12 0x5ea3c1f642af16657a9c2dd3a23cea08f538ab57cdeb307d4b91ebd0df1762cb4999a21bc5ea3d4a17b2d4f58afd2664c85292a42aac995988f2658e5e863cbc2b65a6f13aaf68c544b94e25ca731e5e05b94e9d988fd5989729cfb49149598a7639a32d3787ca9c988bd96c5c98b455e18e7ca9c5998e7c97a3e4c72ccbda4ccd1f05)
(br 147
(br 130
(k 6 8 0x2f44a8eac71f2598389329311ead63a9c47ccc1273117b35095488b35184aa4d8f2da58ad13549af463cb67ed1)
(k 7 11 0xf7254991464ab4432cfa4bc954c83cadcaf688af7d8af23c7dadd3a1f4d13eceb3505791e7d3ed7a156b32f65a2ac57af533166a79eb14a4949478af956a50ea55b154e12a932bc9aaf5f6146a51473568c3415ac73451e3455e18efb16663a9c498a396b46be0a396b444996e24d1e954c847acc99a5428d5ad1558a0a92fb12a9ea6428d5e5054947b457b15))
(br 87
(k 5 8 0x56c5428e2ec50999a84e90aa31e62a62af431cf95394917b4715a8697b538b89924c3fab5a305)
(br 130
(k 6 11 0xa7091539bc52d6e2b54e7f097a3f172652e264d15b8972dcde4cc5d912d147d8c31d2a3e54e12b3f5262e23c56cfda2730b731e923e4c753851a94bd14b51a143fab5a25f)
(k 7 11 0x14e29d573d037c5d2b2d0ad6383fbdc9d07f518ab3cab5a2126fb11ed10ad68aad1719623c294e67f96a652b1512a3447ba9c52a8c959699634453b1c954982dd2b59147498b8c5126a51172fa55570d0a99a2b73f88f91597a5c4ea2ab712a62a2a8fb18c725e909471711e49bec4d53a1e62a22a7f5bb44bebd))))))
(br 137
(br 98
(k 7 11 0x45c2a4b32ad964f57a429f459a7a1667d4285493f27b2b5594f599f5966f12297891234ad9f8b30fb3d8893f12a6f0de9165a9c266a09a5521bd660f93ecf6221567d428216832d15a5988555cf57a8f0c65497a9090527afd7c92b484b30fa829417ebe4de2444867a6311a37acc7e86f82be54e147393f451cb62e4c515282244a39cbf44492251cb5a2af)
(k 7 12 0x2bc3eb2c5287557ab4274a557b444a842b1cbd0a726642264a763abd5a31c5697a4eabda31525a57831d0a7d0de478a723d4b2d2bc4c8fabd5983792b3e54e579f59631cbd065aa4bd4b8bd47897a5c8f639f48b847a9d8eaf568a70ad989571233f12244d2e5aaf68c141f56618eaf32cb380847acc5391e3b90ac71665ea943a863539325e86f59844acc97d562eaf5687d0fa2448559abda2fd))
(br 87
(br 152
(k 7 11 0x51956a512105f32d56a36884cacc21546d15288b98f2f0a38b9327f56c545d87d3f851a4c3e9327f569354549aa2b2f2ca9aa2b2109d968859a879274858aa8da2bd27a908bd45d4645c35af65e11e2e997211a2a355b141fd66658c72cccb4c8bd25e1dca3293533fab451b162e1f50d122c50a94ca74409522658ead5387d21a7f25a8929c53b1442906a4af410aa3978850f2393fab5a305)
(k 7 10 0x17b0110553c34638752943ecea5bc56421f65997b150ea52c354625e9921a63a9e0aad05bc84a39a856c8456a8e2a0cb4eaac97a42751224e92149af61a4349faa32d0e2418fabd2b60ad10be7c96629ebd4b490cf43b99659c14fa43459ca49aa7a49af5f615aa9121569466f538ab9230515b210ad37a8da2c5))
(br 82
(br 147
(k 7 12 0x24cbd1525eb14568935e84e5358fc3451cb4bd55b4428c82a151210537a54ab2f58ab317a254932f58a9721a1666f17ca49128f5688f21a9368b1c558b33465a0d19695ac78a84a95a68c7c6393f68cb60a0b66f2222c65a6315a7518e2d860cd63f05095378b32551eab0c14a98e3a8712b4c1828d155a4e1aa7)
(k 7 11 0xd11a305037ab456b462a82856982632ad4986a4c538c718e908609ce7ea737853b1cb30e6d13f8734788bb1cc513f4a98ea714e638a355b44bf2d25a2552e2554e2b431ea231cbea718e53b460b1f0be1f58a2565f22afb4798ebd))
(k 6 9 0x55a9c4b51f5399695053cb5a3050952dd9605f49adda2bd17a598b10cb3d8dea92cd2e0939fcb4379273d27a4fe5b2927238c144ae5a28c3b9bc3c94693869d54ec5)))))))
(br 139
(br 87
(br 98
(k 7 14 0xfb176871460a6855eaac55976630204a91155656d4cabbe60a2f49197a420de4991a25a49544d2979f32b08531c6c1dd3a174d1448bd42aad473115a428872c6ae1632d4352240480a8ebd10a468bb1511f51e561d49117a68a148da5cb43c8ab2bb2b8fc3547091362ed0e08d53cac889466b318fd08935a8d5713)
(br 86
(k 6 8 0x3f4cd21a82a4b1f21a7e93144e4a46cfb2134b8ad044354a20251cc51392851dc4908fb519fe2a8d24a55498c15252dc938f94b4ae2b2f)
(k 7 11 0x3347e99b0114a46886a94cd53866c948ac357610ea50decd448bd33466a3602b30bb7e89d147015e886c7d9a226fd2a658966cd9282c59a639662757b1f163018289d13a26cab3f8a386af62ab922a80886c7c8685d2250d51c554a44c434fe1dd56a306b47dfa8acbcf94e8f91731f4a4a0c04849531a52f0e2aba7c557ad1)))
(br 102
(br 83
(k 7 10 0x52c558e64d9fc4da967d8b155cfca5d3c3b92a4a533252999fd672d1055ca4a86c449784ca1c9b3f8aacb53526a7ccc68e16297ab65229e98c9603032529a83ed1335125a989b58c34ee2448924a8d599351f69192f94c9434c352b1f)
(k 6 9 0x2ec4a90a5e91b010de8688580ac442a2212aab8fa5e1366f10d3b90aab58ab40de9b47d3a415258091b26c42aad624451f5dae423602405622752f2c55a2c5010fe55c7d72b7))
(br 137
(k 7 9 0xbb10353898a9d36979632520629d55998d15da02fd2565592f5d8b10bba4aab2f99a030525e1fa852f45e9bd365d8fd40d111414e5fabd4b45e97d5624a1f49120672fd4449f8aaaecab9785c86d4694751a7cb54ec5)
(br 132
(br 98
(k 6 9 0xf942a5426e3e8d8a0d3d56a315a9691f86ac455976255372f046a54a7cbe5a0fe4aa5f2d0be4ac7e1a2562544a9d48da5cb44ce5a26e3f0d51868a9454a6d5aa7)
(k 7 10 0xbb1a212a439367f1734f80cd45c92d6890107928c953fae44aa9ad15e94f47c5195c4b69e1cd4f3f89b8fa3426e3eb109398cbd5b1510e4a96297856d2c1732f498ad2e4febd8a8504ea58a6c26d5b151721e4b153a9452ca5937418aa563f0d))
(br 92
(br 167
(k 7 13 0x3ecab1f65589b2ad8a40cbd8083f5671b2acfb1dc2c4698dcb44d956bd8a9fc1668dc54c5968fd31606a7087968fd81aec5b84a962975d82357a4aa5d3625c4b92a7729c2b4bd3fa6c4b836a5d8a0eab74a95a18a975e97d571f)
(k 7 11 0x146638a39697b151564db14454be2553626c8698a2f62b59438bb29243cae0a2a2c517b0110a2345192b1b9697b15af9fc9aa1a62a2a4b51590a0b3f0a362a6a26d21928fb54c959f64da54959f6a38a88a9562f5375382c7c495058f84daf62b2f))
(k 7 10 0x2ac93274bb12a8d915358935689555b4428d1b2f8f917d7a4d6062ad251c4a997e3ec516615a51aad1249b1c4a98246cfb9fa5e12a5460a693e48a90e90a365a0ab2fb16064548acbc3ed5b2125e546a64acbf058fa9c8284ac55015e8416024e9bd5a0beab0ad8f97a819bd8a24d8e4344ec148fb1451882d5d2d47cae40d1a97ab54e9b))))))
(br 145
(br 87
(br 104
(br 98
(k 6 8 0x48438c143f6a61fb53979ac958d6a30537c9511fa6b2ecd21ae5e870b6225fa20a5b484fd4783ba7444e563ba2546ab1054be4a4bc4892d42a8e1220a71404fd14682a5e5f7a8632ce267b)
(k 7 12 0x3d4bd414929eb412428293a7b1ea0ab92d1c5eadd463d4fd12d7a9fa991353d4fd498f6bd1ea4493aab9787e9eca712d7aa4e0b1f1355e9fa3f47e9f435af5ea2f4d226abd226fd4143e8995ebd4f7011053d843a26fd4e897cd4266270514b2267b48bd57abb))
(br 83
(k 6 11 0xf515a7ea06c518af918a4152156aa4c70f54099a1ea6b1fa235eacb81846bd4978e2c5548c51351a58a528124c629b2c4b46c94cd5989d1d5052949e9fa8d97665b15f287)
(br 132
(k 7 9 0xa39ac0572bd17a14abb59b3492a02ad09b2e57a948a92f43d99ab35d88d2a4334f646acc4691328e82bd80bd4548b32a451cfaf9928f910eb3156439f66a08748aa65a1dc931625198c52952ab21e1a1eca9d944be72a0d742b6830d25e4bd393d9464050b3510e89891234852265ca027551cb57ac5)
(br 76
(k 6 9 0x20a92ab45e95af51054955a41596414cd5c8b315226cb95ea4deb1f0f5659724141ed4b253d566bb063ae4b37e85ccd57a4d5218283daccbd40deb01)
(k 7 11 0x5ecd4a513d9088759817d0b355e890cf4fd7cb14819663148990f015ebd462a9a1dc2458aa931cea2ec96a6a56d4790b157a47d47828f520625b474f642c5558658cb7aaed0126a1d6424f4fd7cb150f4f0c5868fd44cbb0fa5db2c44d3131926157a398cfac57c82edeacb2b49790e8987d48b15520f6ad638669134158a5d8fc5d9f34719a1ac7f628cd2943f6827d5da1d6725)))))
(br 71
(br 122
(br 104
(k 6 10 0x6b02f4be43cad46932dc599ec46887b8846a9c3e91aa9348870eeb74aaec62a022ec449356292d809a6ee434aeaf4fd095989b6ca267010da3cd642560262a8d4ba0a5eab)
(k 7 12 0x1762354eb30fa1f48d538a72027d628f73150118a2ae027d172995e8bb0d2a0aac17695414f60fd4692abb43c941ed762ad4ecd1ee52d4f53add67351465985497b09629ee11aa95d846aa49e91a954bd4e14ea3043a9d46a913206ea384af52613580c2426edf412ba29d8a7ba7b2f55cac296296b9a0c263e2ec82a6c872ac5d9561dd3675336660b343b343194b958b759cf4b18aba7c7d4f0d))
(br 102
(k 6 9 0x4ac9591f86ab42669d222a731895c04f70d2bb47d2a0ff012757ab91258089ac25ee2f42f52a875d834a1c445f22949534aad4eb3)
(br 92
(br 94
(k 6 9 0x1091262acea82bdc4282fa55053f87d4d4eb011a29d03cd052f3e5560be31cb410f672d8c618cbe97cd612c5)
(k 7 10 0x97946d10f6c70ea10e4da76660b343956955d87b18cab12aa0a4b098fc344392589bf41ed3a26492c352b4a8a52156624c809ed8e1ee8fa9449ab48092685688f725a952144acc6137333ba75f30524a8484b51f84c344b6132b4a84e90b5727b117c882c7c2152596a228712e3c90a7caad66c5))
(br 132
(k 7 9 0x24c7b0c78fcbc688958087b976d114659c066abd0a5cb54e255414963f0d2222b5a27c851952b2a4c9c8ab0be1a6028742af66a21cab26aa92cc80863234439a656bd1463d9254395697b465a28c2ad2a51d94318953a95643cb49695a0eb2dadaf40ea9ba0c7e1ac5)
(k 7 10 0x10580932ad16647c8faa4f92f4fac512d47d8a0ab43b4546a504ecd5a229e1a0faad29c8d8a740556d18289b2ac1525e9f536559dc3e50e55acd8b271ee414bd5d8fd538a51f55a44492a832d48449622f912da0af58b13)))))
(br 63
(br 122
(k 7 12 0x5292f23480a7a7d53a1c316125b8ad1d4cd25e46aa699a1ca0843a548d9eadd4f0d0f73149b265721ee93568b94bcf755823e612fab4995b8f74bccd23eb721a0d63ec069e97a1d4f0304bcfaaba783eb150e12b43d045761299cbd360ad2f90ea32adee0bead196995baf47b8cd538f64248097665d0453b3525439014244492a1ad4f46a9d6eb3)
(br 132
(k 7 12 0xfb011ee52ab428e024acab7b8f73a94ab909b21cb780a54146b92ce033504daf572295662e5014a8b99ab3425606598b16390313643acd9b2512a57495819f240c21cfacb214248f742af66a2cc17d0e979eebd0aba7c0e5ac50956588732d4e15a9332d620ea1d49a5d8c69515a5ca94528ad3ad04a7c963e57c819265597b2f15aa70e292a1d8b0d)
(br 102
(k 6 9 0x10d40c3687d2652a2dcab26d7ab911f9285bc947da7acc7c90d0a55592fb5a4b3106d55d3e0622234a1c5d8a555d3d66a7)
(k 7 12 0x2f46297a4cc0cb320226cc24cb1c2ce0a2b61a1f4a76297aab07d4360629d668709d3f5f26397a2f63e2f56629e1ab71255987c97a2f55a7d629532cca9b1cf921d4e404c515a6585e974f7558b3439f45ea6443a9d7221c2b4bd2944058f05315562f50e7d17a56a643e60a528ad62865be50343a9d3731))))
(br 143
(br 91
(k 5 10 0x48bd4a7ae4cd0a721b0921a7e84bab64a9aa0ad15c99a2b481a9c28e82a78a3a5b45ea5f)
(br 99
(k 5 6 0x29c15b0553a6c5061a2b64b092562125f3d88924d36b9)
(k 7 11 0xa50d192a1b09176f53344950d849727a9ec849ea09581b2d72123032f4b325ed112f9299a3f55d3c689ea314f5434bd84881d3c66c248492fa7b45565f21a5ea0607b6296249162913f5569b13632ca362854a6e0a28c25ead68c941474b2fa821c4ad504ea92c36120a33f4eb2b0ad95a965f079869024a93d54a6dea20a122792564b4f12a9b3343f4f23d47aa12792c61a15b056892a6697d56a7)))
(br 151
(k 7 13 0x51b142543d526a92f55a17703254bd5c84261a5eaed961eaf72125caeda2212cb3d45c9964dc0c849a23d525424d155a065f068ab4fa2b4a90f53a92744d7aa51525ea6cf61ea5ea6ccb4393d8a970be5c8bd3d484c35962eda2b731c7e8639f60a0d703345ea415114b686197051564ae7af5988870f5498cb4393c939726684f7acf61a4ac68952ad28c3d49e2fb2c40cbeab2565184e92a4f65a1d8aa7)
(k 6 9 0x10e32cd15b9ac68903438bd3456ebb0da48a42638cd20695244c7388b1568f53147ca06710d162a8d0e10598b2c3466286bd56ea7))))))
(br 151
(br 124
(br 98
(k 7 11 0x53c341f67b1304990e559b67b090ab425253f52e2ad4f030ab06d43a9e2624c1b67a2561aab13d4aa1e122ac37889aacda975cb2c44c89aac44cf6a50899ec659be669b0899fa8555886ccc89cf4f6b94b84dc9ca7ae44ae7b090da7e93355c4d1e44cfd2670d17293933898ab226a30f2cb84cf50ebd2122744f64e4f612bd5193149492d6e420d13d8d155c4dfaaf)
(k 6 10 0x2bccd0a9ac53d84a0a5eb2c31d4a1f7754952a7e8ab2eca71ee5da559a3dd33177251eec782847c1465882cf495c3556f75eae421aa5559962acbd4e84c53b2520b135d9eed1))
(br 130
(br 104
(k 6 10 0x29cf72d3150aacae3e454c55e91f07f5ec5572242bb3145c95b1557cc424c57b1496a9cc755997270a58af31cf655cb63e3153186bd425663aad4e16e57af5762f47aa9c55abd8b13)
(br 99
(k 6 8 0x113226a51ee53cc4998fa1f5ee4acaf1829b49c5290d4a86d6086d56aad4ef5098cac4c5325388f49e669b49898c548691fa7ac4f6b9)
(br 94
(k 6 13 0x3db1426d5a3d5960b798c54f75ca64628c58988989b10e37b2caba7a5c8f5c93d4a5497a8bb32c93a4ca7a269391eabb381ed3ab9668126cb27ae56f33)
(k 7 11 0x7accc658cb98836a66ad7aa9c24d4e256a7658cb9392513d99c9c525619692d1f5960b7333dc55c7e1b4f5ca265744e6664cd4f0d7aa5498a260f67d5784994e9b12653abd5a22226ca7499972725a65c4c4966253d0d48abd8a4cc99996f71339f887a9a56a703eb2e661969353b15eaa9))))
(br 99
(k 6 8 0x4348aaf45894e898ab0aba8c9612ad07b3a97a2f4ab17a234bd84a4d3623e998737b9ecab5688d4348688956aad4ef5)
(br 94
(k 7 11 0x528a5137098aab486a7a2766a5eccb3de2ab91721747126536658a326aaea7a8aae49b2665bb2d2617c21df655ae42456e24c7d43b2deef513f21df604fb0aa68799832e6b339389ecce2615bb88db350931968795887a9cf612c5)
(k 6 11 0x26ab9434226ab53b144ce1a1f5134255a21b3329c2bc8f3d95626d0f250ab21e4a9ec4c9693315643cae7b09628ad14665bdc2356e1f50ea721a28c7da1d339eb15eaa9)))))
(br 91
(br 124
(k 6 9 0x24ab9043b2e123dd72950855892589bf42748532e2657858a543d9338da75730512a6887723c908852565af75caf425a955387726a82a3c1fe667dac455bdc82a9d72cd)
(br 130
(k 7 10 0x1a2ad2f5564cd96b918e24ed15ebd42253311f48a9d66cd19a13a6f5c85c9ea9515aa931c33602b3928ad2364c62a8fae457a7f1323e404b38d8959fbd5a27b0c72ce2631c37a55720a32464a53acd9ab1)
(k 7 10 0x43486ae44d41575384c5572bd22618f2524b135c91549612ad1032f57240d5a1f6851632559b3427ea72b5523dcad32d7a23f4b2534359892d2c7bbed8e2348facc8faf68e4fc4fdef271f7290bd2cca7518b929cad7b8b366c7ea6f5)))
(br 85
(br 124
(k 7 11 0xc50a73dc90b16623164e17a65ccc9385cb2e42c5242f7a79bc3dc90a4ac5988c584865c8440d8b25a79fc5c9311398693d95c24adc9d8aaf19a2e44a8752559aa79e849d2d5cb3493c35ee29c8992744ede0ef277b884a26cb539bc136cb9889ecad25849fc84a26226939723ea133d5e93d49d1388a3d8b5f)
(br 136
(br 169
(k 7 11 0x18f2b0a75997a639fc1e4cd31d371f22a62abc958c718abd3f85e99a9b8f8b91525eb155f09212242c53e8c7538b317ab910917a86ae428d5259c952ec51665e98ead0fa4e8913061a2cd9a31d5aa7378cb2e45eb155f27)
(k 7 11 0x18e9b50c31e972b0ad63a064f4c518ab195c24539662b58e8191f314f740cf63d4a4c5451a42c53de82166cd2065998ead20659952c558c9c6282a495af521a0b14569ea62bdc66a9cde1525eb151f130cd22abd5c95a4ad0362859a56872bdea19a56ac44ad214952ec50cd59a9c3354e6295218b415ea3c315525eabe2747))
(br 169
(k 7 13 0x2f54f0932f6622f64e21a59ae4cd46c4e98abd0f75cb2c9390d8dbd69e6f05ea6e6229d257a88546ccb17266af492a36f5a79fca7898892cc4de9b2361362fae459b34df4f059ccc549672515ad137c9d2e136ad344f5638ad14f529362fcc4389825690d274869a2ad37c9c63a1a4c98256bd45255a1c49159b354f1f1965c92113154c958a17b1f4544a4e292b15a2af)
(k 7 12 0xb9334f544caf24219a7a8b32f57289a3e6692862aa266acd4e4545e9fb214944551f528c557cc48fbd513689a4a7a3e23e26579139f8cd44d7a2e4cd90899d3cf52bc98c4da36516647caf6693f2be26b1))))
(k 5 7 0xd13ecb9043b164af9206314b95e9f30910e5e95382bd45e8bd7a834b460a12584b15f2af)))))))
(br 94
(br 133
(br 87
(br 104
(br 122
(k 7 14 0x22a9ad242028a9fc9d1d68213a3ac066ab90fe3b8d64a838b1431903014786b3f52626b01438bf44c5189d24dfb2f2f8bf2550d11f3517e89bf4ea26a952759a24ca329447c9295202915bce4408a3174b748848a7e4327f1f3889319aa31469d12f9c96e912c89ca8c3aa94a78809774f8f9f6951539ca7e54d3f2ca3e9aa4493292ca80a829a86b1fc77948711fc771ad6e2ed9a99)
(br 102
(k 6 8 0x4a602850ea41a944e602556527e85556e7514f5baee6a952565da642047b1f271264958fe859685c9eca32666a9d)
(br 137
(k 6 11 0x28d027f274b725430a524ea943d90ec51013598a2e5499694752e6255d4f94c142549d266422dd47151221fd664549d988f928d8afd)
(br 152
(k 7 11 0xbb2e45da544092b9a839528ad25a9c8f6916282e65f2b2ac7b4e8488e44296491ae52652c489264acbd765f048a4d0a2454a2142153a9596841a8c9fa9642a460a315faf908f1dc8348891254995689120a4aab52623cad2641de0a9125576b7)
(k 7 12 0x10545423e0335101319f29d1478a83b9ec9524490a3e6a7513597893254998283e6824066b05ab852afd2f254c510e10a4cc069697cd45fa5f0d101316824066a55480d3e5305488808d7354350520a5f20af92dd4648c47cd4931554066a7520249ade4327)))))
(br 125
(k 7 12 0x1ea4383aadd7244487628712544a4baf50b22687b2f92b0d2cca7b16aa910a2b14f52e4ea2229aae59a5147aae47c95754d730d49cac1c4953d4927c99a10e7162aec294a92e4ea2a4b90b9464fa38894a32951c4ce22f45252f5359247a9525c9d52614b8ba0c4a9dc639ad6ead)
(br 76
(k 7 12 0x117464f50fa14a8724d2af909595b347ac043f8b13b9457c99a20a710c64ea3c9a8b7829ea77488932de02b9089d04bf0d4a53f8d61653f54cf52047d1ad17498829dc9f921a9a2e6b5bab4119a2a1d762e44aaedf2b3)
(br 139
(k 7 11 0x80a5c44cfa910390e2f998a4c808fa1ad0a1f5312626b38a1c24576808910e24aaed0143acc5da02404912f8bb7c9393e68a1ac42946870ba7b89b14294be3a8a9079989846b5b8414c59ca3294a44a914628cbf2c9533149ab43d88312cab10516262d14ba7ba3843a8c7b28e958419d69e619a8751856e0fa86a0c9ca565f1f23e5062b4712fcc526b9)
(br 167
(k 6 10 0xf958a4448e0a9ac04a383ba44a3063a3a3e6a751768084d522632f919232549732123251d73353a8757cb144890e628cd5dacc2a6fa2e4ea25e5f1d4c6ad)
(k 7 10 0x166bb26b010f254972ad21a5995a15aa2a4d7244c59cf5ea44c9cbd60249089a43396283168a7ace44ae8ab94992b18c3c952ad2729fb14419314895ab99797c569ea2b489b14f59c8c512ead54862cb5151473505d96a2b1312bb096305f498f63f21e1b455c9d48696641420e0a9328a755c92b4e58af9))))))
(br 122
(br 95
(br 104
(k 7 11 0x5cc5498894a941c6529d13a99aaa0c93a3e868999884cc9e6a10e184755b85d1d66b2758e529104cc9e6a2649d16e8d8934d666a394c0444d4612c5f4988744e8e1334e88748947279a87f0bea326a9152843a267f1021fd06a325246d1f4046127f293d8e23aa456f39)
(br 76
(k 7 13 0x1292525163f631063d848d15265bc9c2ab3346d279c91b49e028716e668931fd5a093a27392cc1493cc51147d294889cc7d1349c4e63693a528780cfc5163e134cb20d399385ca44aace50e4cd1f49e0335)
(br 125
(k 5 8 0x22a8705d8f82e69b0d4d64e49c4094a5bd8e52911415c9334fe52ad)
(k 7 11 0x489fc172754ea0c408ad2052e3f9066313544c5f489ec938a12e4be930914e54a4a5014e542254a159a1c166910f2ada4851e227554879314569467509318d466689bc451350cce727d15a4a52228c48a74d2272a32b4f24d50d47d7247c4451f9c9e47baa6ba1d44093a50ce493c04205112f9115cab41d64e526267b1225c9292e55a931221d44d542679c93980a1e668b))))
(br 71
(br 104
(k 7 10 0x4e8bb2562a990752766a51c698ad2426a6758d221465f13a51a1e563dc2fa544aa1d772914f17c87a5826b4f4aca5ee1f4a521c5f51ce41e5264e8ab3aae40ee93973354a899266a5929a7aae0a0be3490f294e49986b9394f55e0aa5cd54701)
(br 76
(k 6 10 0xa12dc911724aa26ad10ebb08995c872e902498fd5bc048990e24d270af1321cb249e3f2b043a85064aa0216197a74934057335)
(k 7 12 0x80a849aa024068240535a7a4419d4a2954226b3326b4f48ca4568ad289e455966274a215cce53c948c79cc4c2b96f27809a4525019a89a97d13ae91f18a80cd69ea926a244ad2c67522634c06822dc4e61b1f2723aa0335a7ae4348751a43d95640856a569ac06822069e499c8ab24cc51234d51155927493c89aa2680b15527d0bba4888a0cad548bb29aa7a849fab65251d2b24c8aa229a9d572fb)))
(br 63
(br 104
(k 5 7 0x13986a6b2b45449ca49a91b989314be2a8094f44c1d501a7c7e7246d3927280cfe52b7)
(br 76
(k 6 9 0x49b2c3e9722cf135688aa523ea031350a5c4fd96898874bd3f11380a8489ab6ba0e331164b92849fab49fc069eb7)
(k 7 11 0x14ab9141444934b98ead08ad1d112962619d013350eb316908333a0289ce4d24e62224d3531e52a11134be722acb311388ab69211165a731316687a0832cb34baac5096687a79f42456e8990e226a7ce4a7ca54253c2f863cce262de9f2918e3e9e55a4050d2cd4111f5b95a80d3d728b)))
(br 99
(k 6 8 0x12e49828672933e9172f035ab4b9a08ad146c5254b97dc7c3ed460eafb0cb15b0544cae7d4b89cc04b92028fab4568a38fb15165f)
(br 91
(k 6 9 0x12914648b442ed322eda2252912fcfc68848b44bf2f1292a55a53d7215a6b20c4fe9e53e4e774c9277d8829dcbb12a750cd2552251c05a22e4518b90ef3948b44bf1f)
(br 75
(k 7 11 0x264509ec80a1c65a4ca29fa2855551d01998b332c66a0d014cd8493866a0d0132d0f3518a20d72126835095a142659d45c87d2749350a0c9f2f1222e65622e721f48b568a94e535152cb1263eab67e1722e53952a4761102590a98088b9ca461168794cd69e5f28a28e724a5f6172992b42955a5c9ec8092a405724ba7899295352024a973412529abee4e29e15df6a12e4a78b9a0ab4bf1f)
(k 4 6 0x1972f09ca5705518a52a5765f)))))))
(br 102
(br 95
(br 78
(k 6 10 0x214970d1899fc4c9552aa86a953568a0c344fe116b9344ea22cd18093326410b0db1a2693b4506630fe2e50110538a4516b71394a8fb5c917808998b63aae468c050a2aaa6a8e9ab45962e53287)
(k 7 13 0x48a2c29522102a3286026b16e26a40a84a512a16e954c93512b4550850a64d15292eee1355154252cac5092a5c85097ccb1c4b92529598a4450c050e28431a644a94a2cb3155532831665b8a13454a9112a2055550c06267f2229a96e4a50251d720958bc34fb3454a75))
(br 91
(k 7 10 0x7da5422e71254fe911133fc044a89d7d81fd76954cb2c4c81dc7b2fa74459322cb398b9fd2222d173ecea29e8fa2c82a9b1780ae428c34a56020be95106995d84a97c9ca52a53a83b9064a8be912ec4b5019fc4c4652945d225d8a53a93980d3cfed1)
(k 7 11 0x344b90fa12a68a7576cb2cc53cfa53d720d148c4c52a6a94d3d667f2320fa4aa027f49c1f4ff130bb20c9543d3d6629f390fe3abe421e32fb142996588b9327f0fb2653a3ec2ea65628313226afb45d629129e8bc057297)))
(br 92
(br 167
(br 91
(k 7 10 0xc246e7a2848f8a84ccf6724144aa0b6f139a2c5d224550521a4c5a24c8eca2c5d5a14247cd498a3e47c16027f1399a898a929aa1b6f45e0a11e2fcd41fcb28f91f0580a749988f90a724cca32425197e021168f11ead8a828a2d1712a478fe45ab61a75)
(k 7 11 0x3eaacb38ad1c465214568e870b11327fa383f505a39fc2660a9a82fcd62eb10f6318bec5488529323ea2e7f1f68b91622d172fac55a27298bf499a7290a47050872fcd60297055a468e22a7d56890c1535808484c643d1c7e831a2e0a4e66a914053a4d422e0a9ac058a02acd67280868c541badf35a3aacea8f))
(br 137
(br 95
(k 6 10 0x51cad15a246c227e992b6cab709956a9412d165ba74294fe588a5454ea7d0c63a89d1d516294b720a8aa75328f08b9d6caa2a2aa1)
(k 7 16 0x970f63aadc318c54895a2c50622d8e5bcbc5598e51ca505d8294b1726410545682263474468b673e532263051762e5914a8b8a54ca848894a294ab82865d1e2a7d4b86320c42a0a9140566164a11662ca5a167658ba033f5b9fc2b94a628913a9111565d294c514675a08912b47510a63d051631cb71315860a8aa75328f))
(br 147
(br 95
(k 7 13 0x1012b44d5a207f35459d4528972656226452a6ad14ea0c285019aa2252935445627b25641939404c6458cb445620fb3466a2154a5b22cea8708b4e8d107e8b3aadca2a0a9a88b26aa28831d6724895a7da090d2647d15a0ba8f272750be914066a18430916751352fa44ad86ddc82a6a21d2f3e9530f7354c966663dd0d21aad7d84ea0c2729d9a9d5012ca8285f9aa45a293)
(k 7 10 0x2fa0a910933e932244ad7d831a44319162c4bead9785724d112949abee3e970be1f66315a809ed2e0fc2b5625f4581d49e999014cb2d26c7055a45a20936897e5e4e5013ec2f8753bb463eb720a2448327aa4ab65e122c50f251a4e82504c526a1f9d5161359ca5680a75322749595a757d87d1c4851e4a6a2a2ae6a7522a9aa75a28f))
(br 152
(br 67
(k 6 9 0x17e9717e9d282689422669fc15457c9fc5492f23cbf4ea0c17e0a4285fa2f054e85f0be59c14344ba30a54fe62a4416f054d532a089fc162f01)
(br 47
(k 6 10 0x8f25c175567f12e2157e930a524d7e2de7217ea512e42a4ec6832469a882a6a42afd2648c8b9a2b79c8bf2dcc517e93b1a442b96e294b78b8b768915a0845d945fa0b1716ed12474149ab4a0a2f01)
(k 7 9 0x8fa6456b456e7f1f24594552d264852b26a8aa8a52c5c26656d13fafc13d26126591062ccbc7d8a582c7d2e0d182c7d6e2947b2dcc51a2934788f16e8b099258f952a0c294e2454fa22b4134486a0aa2a2b1725a4d7f63)))
(br 67
(k 6 9 0x993ecfd25e5fc5c549628308b3ecbe5f8b3214953f85f165624bc8f62a444ad7e45cfb1f8a922c5857f1711e5fbee8e75)
(k 7 11 0x9595a8b6396e7f24295856a4c758b895a4df6bf09aa4505bb9054868224cc517eb120d162fcb725c58c162e504fb3f424d7f179594b0ea2fd634122c24e57175697c5683f0ad5897d160fc4f49820d632f47c58a3e4b16245c2162e7d4997d2e09a9e8bf1f1f68f9d56e314754788b20c2648b259ec48906478b7459d495a662b51624295a3e4b4c817e56a18ba4d7f63))))))
(br 137
(br 62
(br 95
(k 6 8 0x4568e266222b54a7f1064588b244f620d0eb107b4884b917391171956b145191154852ce445a2f192d652a22a996851c64a3aa62a75)
(k 7 11 0x908a52faec1565f5683a9764f27ea797d960ad28cbe592158a9712e14aad45a5ec7088aadee2824ca958e2ac5708a95d5af759850a0a91a2349142993e596689fc2c9228087b2557624479264828811762abb18275568a7a447912251a231929ea08a3aea22a93e58a8f))
(br 82
(k 7 12 0x116309fc8f0ea4c92a1553d9847550afc9489725216e6b2ce927f131284febf308a4a2e2cb199681e56e6b639fc4b6524b6328f4582fe96639fd32ad12e47843c5d7e15a9723c464aece51e8b63b142ccfe1d44e65a7f5b83fa0a9113a59a0d7ed1)
(br 72
(k 7 12 0x1c480acc1d56e8889fade02bf08b16f17aaa845b97e45d0aad1295b92317e18566b7458bf0751fd19b2a52b78ba541fd6e2fcb74ab44524f9599422927f32e024e52323cb75685689cc5c8b50d1c3e53a0fe95308eab75f8b2afda2fd11622c8f808b12dc526d622e8e5bc057e2dc5f9622ab3963a2c31cfe5551e5f96e992929c8524b27f5bc5d5a1fc59afda3051174b838a1c40a227b5f91ec5)
(k 7 10 0x11720c4c88b1852abb1327e8993f52a22c9982c04989428084aaed014cb2c2ccb14a83fa6475508549428b2641628b2de670508b50932fd80afc2a5010fd80afd16102850fda3afe2ec525a132bb0999fc056e2857ed1))))
(br 82
(br 147
(k 7 13 0x2bab4c50aec715a68adc4193c0a348b1d8a23e7923f292dcc756841adda25f16610250ce47d6286092250a927dca499569295245245255b20ece850ce3dede41cd653551f32b21a594628ea959ace5a28f1354367215b0da485150f2b31c3aa9221673333e8ad4c8955244a98a524f986a44ad7d8832728528c2f96e43a45a2bf)
(k 7 12 0x2fc7c8f848a8cbec50950f24ca0c3c97e3ead166254836888282f984f21ad327f56adc24428d225f62818445b14f25f56b1c2458a56891292391a4f9688245a29d7da3c18e71498284f995a2e71252953f84c9a27f1a29d41819c915191e1328c92d2671126951f23e4d14ea0ec6122a312256a5c4895a7f1a24ea0c1c4727ca4cbe1a3393143c93a8309ac5cfb508836892a2547162a450ebf))
(br 95
(k 7 11 0x8b0c24597462c447d9321f4ea315014586122cfb50cd486996152752ea2222c993ec59b466a87056a66d67d9a21e4fb344f986939628d109956dae0a314a31a2991967d9a2a19aa4c4c9f6404ad0ea954581c60a931d5a2b7)
(k 7 11 0x32c419969718a65b1c629967d94119656a64314a19abed2e3ec4150d3bb456f1f09a942fb1521d5355598e7d658829f445b1cb7568147392a4fa4a5f697116c7628a3105498eab76897c5995a202952750d15705095558a492a80aacea4ecd5a222c59b458a8f))))))))
(br 139
(br 87
(br 128
(k 7 11 0x4e5213143da462dd3f9092b2ec629ec2e58aab9cc4c4a50a4ab3450e620fe5dcc69f1528217e5cb3418a5d8fe8d2c647139c88d0934d9563dae489a5691a642acbba193995a466998c14a5936558c52e4bf27e85266623143491a95256a318ab12fc428753f87b215220f6d151d2e1335)
(br 138
(k 7 10 0x4ad7f0d25698a122ed66950951c576c504aa657651d2b03c9c52a4caee8a1fc751472b2ee12d112b3f859264a9498a92dc7b5d83d9fcbb0be93176b7988bb0b646cae12ad04b69f1b2ae8e1274d56656b9)
(br 143
(br 92
(k 6 9 0x21ac551456c1437931498919bc930de498cd2c646fd9ca6cfb14b0ee2fac43f642c59caac2cd8a58817e8ab1559451247520a5897d272b)
(k 7 12 0x49afca29052f976ad14b1393da4448536ad2fb1424c755f9092ed5a83095ce43dc357e1f695a4c414f62449338aeda2123654252b25e90a0abb56d246689b629620772466b68aed6e26c4a48a469632b2ec90bec17e567dcc509499210be710ea5d93a2534538b455695))
(br 148
(k 6 11 0x19576b30de5892b499f6132bb59a5491a367d9fa2dcfd5dab49a9354983292b2d12b355db447c849aaa9ca444dab4be21442a732d07da44164717ccacbbb6bf52a4266e0591d6727b2ac46aee26c5)
(k 7 12 0x1ec4991a3dab496a0a1221ad2a4cd94d2122b713acd1fa9a9d4f61d50512321cd6957cb4424c7b0fa4b4b2ab5cac4559264e5194252a24cab5c92b034962774a87746aac931ec924248ca129544c11a53558773dae4ea4c53912a5cbf5f2c5)))))
(br 95
(br 137
(k 7 10 0x7512d4c5192e6cb6b2ab2906f4589b94a8e254b92843e972ad4a5473dac44593613645a150e06128d119cccca5d1cf6c52ca99965908692c672a08b298b212aa5098b393d83d85d0ba7b99cc43dce60b01)
(br 102
(k 6 7 0x12a914ac15c6925c7c2e5633a882d4d233310a4a82e5368507f3da56b20855ccc4378d23dce60b01)
(br 132
(k 7 11 0x4ac3dab4294c24ae1a23695b46521732b172ad8aa4c8ca1a1ed7208b3ea8e8fae50d48894a2a5f56ac424c49a148688726c5f9c9ed2212c4ccf6245265f56b142d68726e6624c2f9ec87a58264f64d3462b01)
(k 7 10 0x3ec9b4acb19367510d95856ab32b49c5415a6f24d161433321cf64cd1f4dac43ed1515b294981c4962f9f2834e82f9ec712b58a4ac22e0a1f69592e3e9d07f24e561ec9356c5449a361a51646cf7015c90d1730517250871142934ec7c8da572907f24d0715272c510a3d859284954c9394ce0a9ac053731))))
(br 91
(k 7 10 0xad2741ed5abb09112b1512a43aeda212a4bd4abb25f1556868c560309035a9420a7f48b45762cca10953fa44998998b39c9fd230580c4c2563e27305808ab254bb68b3417d6344d2229e12b05b1a763e08e7d91fb187fa79d449ab62a5945066210f31aca43150ac9ecacaad0e0fe8fa2caba7cd42f8dea09413d891a374f283133fc1602b9)
(br 99
(k 7 12 0x21242482c4e024351517c17d571358ab49c8719583c97d5a24442947012b5360589eec69525ea79ac1469140456562ad459015597c4992a245469b848a322c9589b17d5a1fe02ab89b142668b23e2b48fa8cbe7b5889c9f695a8c47e7295a2c8f890c7e729b6288b05897d1645535485054d9ee024ac12a90ce438cae3e4850580a6d26b9)
(br 137
(k 7 11 0xd109b2cae5291563792b1bca286f82d1d720fe15d662faac464de94a6c2cae55ab1082a6450a46409eda229452aad5abb0f92acfe505393783f94739052ce536fd3a86f2144a511509ed22165095d848909529ac5597c3786f94a6d5ac52ca99a465545cb1565908c50c53ad649fd9672a089fcc43fce60b01)
(br 92
(k 7 12 0x516570558c26cb28fa744da72166564355a0b241a1c3ecdf4fa38fb53c2552b12ba2a0aad5597c515597ea6e3eb123e43a9e1367f2c4a6ab30d95837ac42fa4d5b1523646cf27e86f25e8525e8fd149789b8f99e5646cfb26c47eb27b48b140ff2b4393622caba7931564558fe8dd3e2a0fe9fcc48d9563fd3e0a11f45d3dfb01)
(br 102
(k 5 6 0x10d58976b307b4dc43a5576d11a2a79393460b01)
(k 7 11 0x489291331541b448a8838f8bead1f22452a2454656b142855a20d3a5d9193e4a962921153150d254c16029b083245625d915808bb0954dac42eca52563e12a9b58c34978a321b2f5292f149aca22b14dc555a17c8712f5692f95c5501048a84ab4a90ebb688ad0a3136b13f92b2ee5f3703c946759c89b21e562857658c42a1c28e564d9bd2295085439598ac058b09))))))))
(br 124
(br 98
(br 93
(k 5 6 0x1e52ea50d1898479e4a984a1c28a798487ea55a2af)
(br 58
(k 7 10 0x10924eaf24f5f1134b8fe4351e27b0d57cac56e4e436120f655a233d89868c4c14a87a28b926c4dcd6af222879ec26572f068d145155f0d4f6572310e2a4a51fa878997210e3dc4c3dae45ca270909568bf55f47)
(k 7 9 0xfd5c9bc27aab8993d26e127f1721f5333462625ef71473d84a1cbf1a23461a3ec0c635a4c8742c267aaf2129391b5787f21a8f1a286abe562133352d5b04d95e146f743c36132b9785ca128706b3d90949abe8e67)))
(br 93
(k 7 10 0x52adc12b134795e1c44f55e99899a792d436129543acc4b8954385092b09051662aa9fd2acd5bb2c4396e48cb78282ad0f4518295849230256528f91aac469294c9294aadd9a4141ac7791a5444c991d68a2660a0b73b87130cb4fd4ad1d5ed1)
(br 123
(k 7 11 0x1a286c2468b3425e91c150d5c8d166891cb53d0a2ae65f0d8481274584cbc4b5055c9a3232ccac08797c36122ad9a5f828b0997c3432d0e49d1d72435a27508ca1289ade9e1094ad1d234782551684add7e099d5632cd0438df2f84c359651c8cd142128716f4fa3cb437884cbe570d2569093391c1572252b725e5b88f91cb50d12991c15a291)
(k 7 10 0xcb24e98a12bf0bf528955155e19457a8e95848a510aaf82b442957e22698afcfb4a8fb50891335a216eb31656690d52b442548f11efd0b244d1f05a383f8de47c156eb999a74659335c87d89584afc868934152b9eae65e1bccb2662be56b9918a1212bf2bc7d9963ecbf2bcf61666f2be464cd0949ae68eb1))))
(br 130
(br 91
(br 104
(k 7 13 0xa52e42654a1c572ad0b94a55e0c28aae55a17c7aa4e710ee2fae48da472948a4c7aa4e5c8c22541c5237a9ee52116b956bdc23655a26912bc5192a4681ee87214fd1b48bd44287b4891acd94889a449aa42a0bd53250c1fd1b2d11b352362671346cff415cc0443847a4443a65ea1dc99668a2a042ea443b9e435a655ebb)
(br 76
(k 7 9 0x44d1b2cd22f519689a9e5ad2f49851d171f116f748ae4579722bcb9498f52e5ee294af0f730ae642ad1ea294504d6af56aec56d134895e11b48cfc5ad1b217a95f24289dad232663fb2ca086590c6d7301)
(k 7 13 0x2e49d3dc7a9524891b5cc04808ad4887b85f149979acc2ad5286597f016691511b010f61227b80a7428301988f7274b22b5018f985733312a22659a44cd80848ca4a97a83fd3d27177130619492744cf2a5568a509c8de38a3d0d0979c6c71f4e871185ee9129e47d2653deead121b596b99a264848d91c05728b)))
(br 85
(br 104
(k 7 10 0x17293314a3a46244950fab9248cd60c0448e26bb1134894a49d1540572ad25228eb98a8ad629761210d72334bd494b34b980a3c454254ba38ca5266284a890d868e690d271808912544a85d48d1e691e576af)
(br 69
(k 6 9 0x47a4423e4e89c042ec9c87154c05ea89b14314b13c88f44d220bf29063b14be795288108f31d232917644ca997d8a797aab449dee18449e5ec52c6724889329ef70beb15693f47c2f8ff4f23e02b9)
(br 62
(br 167
(k 6 8 0x49c3c97254e36c52c415eb958a445c9ee11a79629132e562ad15e4b91317277248b96687f31c63ac64649cf5334378fe2fae6a701)
(k 7 13 0x24ef745457c04197151971f9893d315017a8f74064e4550189d9c589766291515b1f23f01a997c1fc5da3eee588938c74dc7c7fa98bb24e89ab65e15a7b8a9244b9808ad629626f1364be267f113a3a5e8fb393932c2c4b225e9723cf2ad27256a02b92f8bb2c49c92d4c5395cc059b33))
(k 7 12 0x80a6ccd113aca6217d2231c1c4fe9b18e5f52ab44d89c97d4ac50792f9793dcfeb918a568c5404ad7a8569c41652e478b1569e4855c8c51134894aad0912b8912b65e3144792b0134bd413657a98f731501348c5978569e49121562b9b38910f52e6a70112662962ad2f8b12e4599965cc059a15a9b15aa52564b8feb909324448c05ea202912955a256f7404b15c924162b948a0231d2f5697e826f))))
(br 145
(br 104
(k 6 10 0xbeb93d45c9ea7b8f92912256bdc2ccad35c04c537856bdcbb3165e9715a28e024981a54659a44ad628875da3c95a524a4ad6287b8084c9ed76af)
(br 76
(k 7 10 0x589769532c4989125f2b2cc95966957b8af23d76f50bb3ddea2ed5ead15a1372f958914e88b10e37a6c478a2a7a9b97cadee48490d8c90ab5391459ecad62b918e4588f93a260b334a1c569367f1663d87f2751a8f7a81a4a7ac52e639bc43a9e31e2647d367f08b3da3d722b290d2c90d3c59d755f01)
(br 69
(k 7 9 0xf68f0f5162b95697680c7c56891292ad7a81ed1e91162ad5ccbc0d2b344e02628690d31f4bdea0619cbdc62a449cc05735d1661ecb15c92f1ecc7628792a4a49211bd72b156831d22ad13648ac469162a92c24e9623fae6034f)
(k 7 12 0x1ec90ab41ed7256ac42b51a10ea32bc9b3495331cf658c045697606156a027b2028715a809bd3624426cdead11f0193853d0e3d8ad3789b32cad97a5c489495687b809768f7a89723c0fb2f2fa4c478be8709b488931964dac55a10b532c48f809bd722eccb202b313a5888f80ae59b33))))
(br 151
(br 73
(k 7 11 0xad252d119695a7a0e53d2f95e22c2cb2d0e2a49127a994dae4578a94d996455720c74db2d322e4872565dabda3312966588f11f212571f4c8be14b95b2d0e1724c9a32b5792928a48ae49c9221728f56ccc9592b8f89ca42a2cae52994dbd432cb9264435967a97333345062fc17f5b38b14adb447ba66b94894b0fa2449b32ece4f573332ce9915e5c996d1172244b95fa2d5b27)
(k 7 10 0x162bf48a2c172b141a6c5c93a21ab95888b6280b29ba2ae45ad36f57bcac5898a8a8669f5ee41b2c6289944da2bb086ae56256d8a2e4b141886afc47d0d58ae4d10fa6892724f5b2e51345b1522226c50af378af3e88f2bda25f18a528c57a8b15c8c589a2d5a1a2af33468c4d767b))
(k 5 6 0x314d12fc32c8b43ae42fe428f88b43bd43d9622e495bd682514491eda2af)))))
(br 151
(br 122
(br 98
(k 6 8 0x488fa590b3330872bdf7291532fa264d5230928e5683dabca5a8a38a1df621c9ecad3584aa43f838ce4ce4f41e8ab3915f473a86f1ec459f665a1d22b9)
(br 123
(k 6 8 0x4bd6cab2e49b0e22f87d6588b10f475c85ca2ca5b1d36750e23ec8b2f88b3ed721f6711f59622c99b1d36911495564e24d090f649a2cbe0f73f22c3db1d36ad)
(k 7 11 0x43a84ad1563da6c2be8e95ae4438ad4db2c4195a4788f5c8ad16e4bae4be2b44c9534ae127dae55e2bcbf31d36425331365155a26caf2ebec7db2e524244d883508995697435899aa8facb8aa4c2452b5c8a904dc7cea48ae51620c1ed7265a45327d8898b932d0f4717eac8bf32c9baece6669d)))
(br 98
(k 6 10 0x710e2fb24658c9ca1e667dae4659721454895b9c9395cc3667270b1ab73d99c4ca3a72b0a2a9a8246b295c4c9c9269b12b54c7b9babc54cf61ed1e1ed8f6313932e56122cba9a1e7b09)
(k 7 13 0x44c49d3a49d630d19a09b2ecb1a2b361acb10d9983da5cbf668bb898b14542ed3d9a8752ee2acb84945136292f743c25f6a12264354a15e994247dd543ed5f0da28af0be4ad3657c262aad26a0ab15acb26e8b3d21a9e850946cb3ecab26e8a757b8a54d53a4f50d11f154979c90d569095868f45256a3cd56252d3d0eab0c2484ab49ecae2ab9)))
(br 91
(k 7 12 0x3d4cb1f63d612a123e1eb0914a8b7b8f747c47d174111665ccc23def091eefba3ae45c9962e47dbd5268317e425425c85fc7dea434a12e4a09f6f54e95324f0d212a11f6424849f675a2ae44c96649d9622c6f5c865d4e1247df6f57ba445c95e2fc7dca5ea0fb5cb2e2a21345212a9a9423c5f1f753a29538aae48fa4624f4923f53849f6f57bab46693f7a8f55088ac251322690bd55abb)
(br 145
(k 7 11 0xb921aa523e5c8af5687f07f468eab92b5ee47c8f2bd76424569475c9fc5cc7c8fa8eaf58d1451d722265151357aa437a7295945a3ae6822c4a08af58cae12c515e23caf1663155f533d8f711ebb11f331ee316563142b4fef7a9c251a172c547c5c89597cb98fa3c389722cd76424b962abe82f5)
(br 85
(k 7 10 0x44cb91ee62a2647d2b15a3de72959bdea1ef3918b2b5cd0417d764a6728993993a3e27af50a35cb1462a34b195c242c5720de47d05ea23e120f6c52c45c98a505ea7f1ea2b58a8f898a94243a8f61d6820ef0958ae55f47133438cb2e59a7a8ad5042b6665f15a3dd726f9387bae4938b195b14948f5316567f1eb1f84884b144acfa3151f84ae55f53)
(k 6 8 0x12c459967da1c5cabc5257e293152bd5a4d47bc55722fc5fa1c3aabc57ae58b09242479ee5147f5f8bf17265d050e2434b4ad5ef5)))))))))
(br 124
(br 98
(br 85
(br 93
(k 7 11 0x14a1ad1381838a1e22a7222116818cd889c41e4cd4590243b054e5f0a538866c441c626a1539fc10988c4c9192695222875c88129f354459a8f145978309c43d8e26b222538b829d1421c71a5c34cd848fd1faa1097d455b7ea547ea75a2af)
(br 149
(br 87
(k 7 11 0x889f4a2c944695b8699a4467b0921a669424ab44909fa424d19c95b86cbc3f65286c5c28b533ea2e1fb3968c2c468a2c95099e88b9a34512fadc261a2a697c944ac5cd144dfa4d53d173173459a751092b725469254e868cd59a212a2c5c92838cbe1268d6c5162e68c2e1a49435c267a59)
(br 71
(k 5 7 0x11324e4f612668872851186d7c8893689cbc2bf0d9391110f0d84853c459a40ca10a39ec462675)
(k 7 11 0x9b196872129090332e8a26ccea71092e50a09b1fb1397a9e06494589470d27b0909d29e7b1388843ae4216999f4fd4b89ea54429f54f13036a5e7a21e1b09659bc2cca75c99a29c7314e8784838a9c928de3e88153a162612f53a1466a2671818a724a6689b21e7b09282a681654f5f13a3893953cbe7b138883a8fa98ae49992f57e4a26d4e1bd23444fb1308d53b341b67a26e1a0ea9766c25967f)))
(br 51
(k 7 12 0x5f1bc8f143310de47850a227f8b8adc465f131426586f4d5113e85f1fc23c8750a073524d1146c2422f2550a06888fa0fe63a8511869137ea9493a268b99688b34424d18d94b44c88d6e5e8b889a4ea79f4334fd4a94b89c5c8699a7eb4616af)
(k 7 10 0x4f41554b0d1599e923564a57e863897378fecb3ec4c28d133dcfa24d119e88f22f5732e1b09196849a234486c25263f444dfb5b11397a473d07132d3da79a30b3e9251fb138babc10245c4ca78884b9bc919fd96424d145d5ecd))))
(br 88
(br 58
(br 163
(k 7 11 0xfa214cb1f67a2850332dfaa727a50afd090a7a7a8553ae41f47fa7925a29450cb1ee8b2514565d3d099e9250cb43a16a70f7177eabc1dd2e1466b32d5e21ca340caf04d4387785a140c68d8588b43b2d4ecd)
(k 7 10 0x8499b1132caf15e3ee221f596871fa66c8c3f6265791129c53abd9b170a152888a5c88996a76687e9f428d9afb2b31757c2c28d5e8892521a9ec259625c65a9c65a1c53a124950943abe462fc9b14288a1c18d4644c35d15faaf8b866a5c3e94a5c8cb66a9cbf0a724866867a2a9dfa51abe172b))
(k 7 10 0x2fc5186f65a9cfa1477ea4acb43c4c65ae44454e12f1fd0ea765b34869fa92892d14fd33652494a343835d162eaf0cb538fe2266688784a5c39a9e5e5f90914e931fa21b4d4a68b0b12686c5d5e4248188744666436132f0a732c3b8c6afa7c2c142fd898a76683187ea9d272b46c66a8b0b57c5e7267))
(br 93
(k 6 10 0x45cfd10238c443d917869faa124c40e9e44ccd21a7ea8616a7066a1b2f88a1c8190d3f5034462e3350e499fc3f62e818cd88926bf2168b884a4c3368a29dfa873889288d89c5c5990da2c24f6af)
(br 58
(k 6 9 0x89d1d032b68586128e8eaf1821ec8740c93929b488a2e28aaf8586d08f2fd2614f0b57d16570d2b60e26f958a78593940c8598eaf89bf4a2a6a29e061f68126a3f917a2b455ecd)
(k 7 10 0x86c450319a869faaf22228b0d2a2a2bf55f17087888fd22e0e2fb43d155f0b0b92bdfa23d2f06b8b94585abe1a9310e82894abd0344431a0a9315e88a1e5e31c19b1131926a714546a1a1f67f1aca7669517eabe2e031a9dfaa10cd43c44669fa29e0a3350d0a5db6af4511250bf62e167451fa9543abe1739)))))
(br 102
(br 91
(br 93
(k 7 11 0x4bc0caa748882a25324a4a798c97a7e0a331a7a1c4388b978849f68706b18d0f4f44cfe991f6514988d67d9fd32af4ab2c5165a4a5554d496c14ab48865cd45787f4bd97054c9174a44a68b03246949fa246879ab2c26666488993fcb49a91748c1aca234ca68a237357eabd2ad1)
(br 72
(br 101
(k 6 8 0x26455b4495224999a20e3314cbdcb11472525356355328d14651b0b6288512f894b44df31428227473f98c8dac6899bc55531999312ce9e7da1d2aa7)
(k 7 13 0x4f49690a81a2488c3422cab42cfb4388b898309f685116559f72da7845bdcafaaaa3a9d1eb310d2248ba5486c46167b88b08734a069553afc5892a1f69714f314290b3de0a05398cb31de0a4acb44aa6b031629ac443ed623ed4e85a3ae44a94a554a3aab313f842cb44291b9694d216072928e0e6859fc2d4e0b33d85b459552ce172d08b9494796c0deed1))
(k 7 9 0x68a949512a5c92d68a64658d11a33f2be5a5fa244252a2fc85a06d152888a5ab913185a06d123210b1998b2d32f707f52885659051f68510a995cac44b60a206b1328710e30d06381a2481b454a12c9faab6b13294d4c96c2d0aa7)))
(br 85
(k 7 11 0x10a47acc4cdee53b2c2c48891e918692a43495658af25a65a9c13a4c92a7557c2da3390852954e8684f6bea74788492229d630d25596214992447510a57ac48290d3a93d434869fc9ea3d0aa708f91bdd720cb94a9c274a52555f0b68cac0eaa73f8be234995787508b424eb1111a21d4f2bceb35478af2468f4a8771039192d9aa9c4b66a28b0391a3c4e847cd49189994d14fd4aabda2bb)
(br 88
(k 7 9 0x1821d53221cacc2d0b192165798245d0b0d10614e859dc44ca748906853facc338ea2055e26afb0a785d545554e658c8af09185a9c53a462669b29e5e8786b2c2150543837c5c2a8cb1107dc2d06434b328efb48a152e5149aa0b2b1462230b3ed33471f61f7474ad0e0fb2ce8e6f85a154e07d31c2c8b932bb0a7b2c7b3ed1d5eb9)
(br 104
(k 6 9 0x7ba5c4362e2730d85a9c10e858594e47acc7b8a324616bf043a154e1293f83790f5744ce4256ae75105166aaca6ae43a0e16af)
(k 7 10 0xbb45c4c98257c2c22e1610a872166f53853a451e25445d2a41419df6870df1744c2c1ed1251c43c5ce2bb57acc538a721b093ec7b5d8891193885792c6096d2a1829528e713188926271254f6bb8b86f133190891c4c626437c5c21e8aa3bed2a5b444319663ed0d2cd1245c1c50efb4aabe16bf)))))
(br 92
(br 126
(br 93
(k 6 10 0x53c0b34792abc57a7453cbf3d92643839abd3221a92974938ba54538fe57887478af2468f4aaac4ca2eaf90d9788b8c6a1a7913414819432f12f51e0687538265274742c50c5d7ea5)
(br 149
(k 6 9 0x10513d4c60a48e268510a49a6b0b044d4f052651785a9415f05538a52153386857c8d2f0934c95e0fa4b32d0f479292f2fcaf8b832e0b3d25e918af284cba3c9626b1)
(k 7 10 0x1bd3b3316e8286f99ac4829214144a8af82cc56f0b27a345174292a2154e23ca12bc82a4b1309340d1625617314e8af20a8ba14498c244a544150aa741889916a724c24e0a8bc2d4a24acb14e5fd0c5f90b32c7b579f42bccb928a2c64bccf42bd432589842a9c50adccb05d508faafa7a0d6347)))
(br 130
(br 93
(k 5 6 0x4ca2e8d44c4b50d47889a3caf46aac4ca622fd26a5)
(br 163
(k 6 9 0x1ee6122492cf448a3447a625987f3b92657a745253a10ea7a9c43a46f70eb0b9682fc8741cc526a51965988517ecb2bcfa10a5799725899334b499a5a852bc1f4b34ab2e9eb1)
(k 7 10 0x10b12d378972cd0a57c8c3ea4c7b962166b14690b2167717e932bd3ab705395f459183eabcaba5a55d0aa755821e5a86c5e6608f96c8c9193197aadee10a214931fcb28d07f2bcfa47857a161a7503ea4c48cc6af4c82be8a99658af2cc1bc63a2c350ab128a1623ad165aa4a96172b)))
(k 6 10 0x21695042d5e4cc91c250ecb4a88542c37bdd561453ac2c55bdd4b2b057c8c3dc2c32e5e91a1c2e927174a88755820cf638cbc55a9c979fc4993f0e32f88a1c8590b8bafd4abb)))
(k 7 11 0x10502fd0e9565925092a1d2acb2acb77ec4c49a2e32c91aed0e5bc2453842d42fd2165dc357ea512a4e90901ed45fa226fd4eabd761762ed5e0bb57a55230502852a42c2d2228450a5576112951473b8d60f6a2bb57bf56e2162dc4c616bf0bf44acd2230449e16bf95cb414798a572d85abc17f2b18e284935f8ab4bd5f390bf958874bcbf9cc9e1617e304bf93c2c96922b77bc354ad1))))
(br 91
(br 130
(br 104
(br 86
(br 87
(k 6 9 0x2e48d996992361ad15a5a4c489961ac8f28b433dc041e448aa4f626491a97312974544e5ebb08f4c9524c6524c48f5c84c4beb98b89926295244ee1fc4a9ad8f0b)
(br 92
(k 7 10 0x47c544c6168aa144584cc5447c040e66289c2cfe10aa51229909a80a354f2d08f17f1617c8fb192f10b988758697c42a3e4e932b21fe82515ee24c7f9887586b2c91915a4a8a11a4c9fc45a9ca2a4eca29cb1a4ca2a8650e9e7f19857d1780d14a7d04a5a1665cc4b1d249b1f)
(k 6 10 0x10b8fa9c13f2cca4be8fa4c94885cc4b3a490b1318e42d0a42c85c9c42e4e998fa9432d493c8a4c8d334fc659ec2d90a65cbca7880c7e7f0b948859dc1ace29288ba7f0b53c7c4bd0bb3b2d32cd)))
(br 93
(k 6 8 0x1229532c1fd3225e897eabc4c89996847a3e4fe9aa911e8f8479cc879fa651af50774688f91aa748847d4e41c2c8f88f5786d29c8365cbc47c3fcfdea65a3532cd)
(br 128
(k 7 11 0x44e822a4ad8fe9985cb442d5e4894123e47c2dea1445d0ba7b28e176830b5ca548f92d32c96a462606f5985b4794f44cff2d14f3f966cb04da781fef291d3e5b1f5c8359666f1478d92d48496c6e867f11b3fa3c549415c5615cc7c4b6268d87f1669185cfdea8d1121ed0b215720ee7a90a7b13f94a5b0b488cb23647e1665a9c3c88f5c8f532cb2164790feb98faac8fa8d1acd)
(br 72
(k 7 9 0x8959466a5a46dea235272911a3f50d334a58738dd1d4e1fa9525ecd0f54591b436823d50d3da95131f0978aef50f597b348d45848e5254bd4f6f7096bd51e4b5498f89319a4a94d52a26623f5133341131b9aa5af519a3091331a38fd21b2721af50e2539297ab36ab0b)
(k 7 11 0xaf29432d1f46ae4a687f46bd442e3e15f0b1eaa79092f23652cd12d5283fa349321642ee28526259b2d723dd0b0fe7710b4cb2d9a3dd0b7a87ec542949598c2d5e25485bd40db0b7aa94979ee1969985b36aa83)))))
(br 92
(br 128
(k 7 12 0xa0a165d11f99a344e846dea98dad1a47e824b51f85cfc48d0b7a99650d33217278f93344cab46c429eb6b23e1bc4a93b417ac2e7eb304a9665d3d8a70af4ca544c91b7aa3e65acca7a7e8fa2d1a2868fa2c65acd622cc9fa9d3323e65d3e17212624c55e274b12344a99a1645f46aacb1a9e58e8a2b4cd9fc2e3f170b115b2e9ec0bb4196c2d2a2c47b1234cb2c4fd3347c2d5ac7)
(br 86
(br 99
(k 6 9 0x1168b8cb4c8952648b1168f3ac2c254996594f45bdc22cee0be851dd2753e1a42e3e1bc6126596b1)
(br 134
(k 6 9 0x47d0b0ea449624e88bc2d522c4ee6f03ca34b18d87955a162b2486b70b54a9c99a1623f331ea42d1fa29cc92ad68587799c9c1643a96e3e2247ba16757ad3ee28b)
(k 7 10 0x141a389397915b5a2ca3ad68d8b6a708f4c51f4596b53c2c50d124e96242c8fd04b1308af4c85d1d49d29d5242ca18f549d4f8fdc423e4ea7c8d1721059459430b313157319992f4844595699cc62a0ef490de4a9521dc932ccc6162964bc8d2c6c624343a7a2cab2424aa9228b6398c2e3f17)))
(br 72
(br 163
(k 6 9 0x47c8fac48596242e3ecd2748f8ea58875224b1668894ec842c47b4e9fa0f69d42c969fab18ba542e8a746aa41ed3a33446a9c4a99ab12763e2745d09d4591353a3442ac4feb3)
(k 7 11 0x43445966a711a2cd0a4e962498c72cc93c362333156246b34841eb5b97c3516f712a4791752446e9ef559857d2d5956c8b95e22deb4f86c2c22c9092a59a766622e7b0fd33512117269fa955884ac5d3a8b8f9ee1d44692ac71624e99a3f52b2104acb63e12a9d98c5e1763))
(k 7 11 0x10b48445e863dd0b47a5458899c2d1ec714b7b92753e6614f5b0ee45d3e170d292274b21fd458f8a7a3e8d27488a3ecd0a5a1a3ef59089d4b54347c58caf42e3f174a885a743b9968d1eb4314f1f54d1c7b8cb58898a54529170d162b385853a347aa947e8b146c5c2c65a2c5fa47c969fab12630b8ba548588fa24933dca7a9d1aa90de3348d5384f4854699b45255622c4b5a341bca7468bb0b3face8e83))))
(br 102
(br 89
(k 7 11 0x5388b29e168921ab110b2c61a16285c7d120898f9ee85a2ca77aa44448408f2a4a7465a2666524a49973321aa4bdcf60f5a7a2c4e91344c5e1622d170ff2532c3f86d0fe594587f2674537d2562ad113559338dad629d338590b2b44594e910b2b121646dea47d9689908468b59966f58ccc43a2658a9e92234b147e2f01)
(k 7 10 0x2c48911280a16bf0775890b2c5321ed0b0f697bd512ad0ad448bb4c9012b562cb08d2c63e4057e176809629113189a022c45dcbe929d21699021626a797835c7e1647c359132cc447758a2d5b170a224485a257e2ecb165858a44939968b90b3b9bc85962a7065ce5621d4b142cf221677216f544a2d5b0d))
(k 5 9 0x45d1121aa505da9e1613a176a736c2e7e04ccfe17015998e29d0b2ee1af5))))
(br 136
(br 102
(br 86
(k 7 11 0x89cf4a50ea7dd144cc9494bd42954e5d9250a49ac5945d15631709ecbd4e1f72f075479f67b7b88f27a5268a92cbd7624a593ed6303049e168b07914e859cd2745ae4ea49c9d2668b216fb45d0257d1758c34a28fb425ea424929850b5288bd144e87f48c9445a9562b3)
(br 93
(k 4 5 0x10343486bd41029d2c61acb)
(k 7 10 0x10313a6594f0d3d4484bba4f0d459451f735226479eb2114e4788f7dc0e8eb90b12961a2148d10ab12956614e58ae42c4a75cc0c4694a2e562b3a3a0c1d49d459030773ac35963ec3ee07191f6f50f53a94b0d53829cfba3c0c434ea23e9d23ea724ab1b189d23e7524ab128a9ac0c5396317a3a2d7258c32d0b22f1f32c643290b52c3444cfe1951f58ae43de4a7d91f4fc6953bd56691)))
(br 86
(k 7 10 0x11af72c4538ab7ba3c5fa2e32d5252c4cb2d8f1f2427b96257becb18da50cfb0ea58d8d279092145c8f9f675548fb63c5429c31bec2aca19f6757b8bf8fa2e4208f22ceaf763bd429cf27b842a254a0f25fa9d0b08592d16f73a8165167518d175881d643650ea52ccc9988b2adee58c964e0eabf14e7dbddeb0d)
(k 6 9 0x50a94468da484a93a93308b3aa4ea586ae42250d5288746842d170d1463edee85b1c4693a5152154d1cea1d50d21a59a7442d0e2ccc744c4590f3f7ba35222941b67a29d3a639d44fcda86aed82f5)))
(br 102
(br 104
(k 7 11 0x22475262f52725788911291132ad0d22b5335996a94234a5438989f64d225322325c984894889511f53a344a90622c7f1cd12995d8a72545c92a1fd3f53d3c48c9c55932cb0774c85dc7c8ba4eacd552aaf11f4a92247d32f53acd42fc48c7c41abeaa2bc53d2b1f5d8ad1674d048c7ec73f06b4a83558d274c9272b493a0d4b559683ace4a68bfa9901a7898a9e7e9125eb19639fa65eb29)
(br 89
(k 6 10 0xfb7a8f546a44448d215b178fa942b453a1c56c5e7e0918c9728095b4d659014d63eb112a7a88fac4a5aa919254f54886f25a7aa2d1756840a14953d60329)
(k 7 11 0xad26ab92521d532bf2022657e569731f0758f95e2fc40b2cb9093c7caf3a8cb5da666a0811963b95e9956d5453e3f0194a542c6020eb190ea8fa55015f92d2548f91f48cd57226345254464b1a284092b4594c7c2e6c6898898912fd54359f6a5408af075aaca52b2d56c5c9c8fb658ac845e3e959cafc8f90a45d5ead5283bab44288b2b4eab913a53b2d630d)))
(br 122
(br 104
(br 82
(k 6 8 0x9c9fc870269fe5a9913f3f85d0fe6daaca4639293682498f39869d42fe7221a96ce50e1132d25b395592d4c87b9524fd7f4d05daacb65291)
(k 7 11 0x20220c9194a54286527512280851c042ea445da0295968a6a52912ecda22683096de69a44e824e6b30112fa6a6a75176808ea23f019aa55fa9910a4065a98851a2480ae41fc894065a99a085c93244ce47b90ebb08fbf52a51c066a0fe6394648ce44e69e21e7ebb1223f85353935d3d1f51c06528d))
(k 6 8 0x13afd166a73ec48a028683aab58f4110e434c73a88b29ac756a949a9224fe02990bb529350fd80acd32c1))
(br 92
(br 126
(k 7 9 0x57a548729e9e93a9114f45845d3e2e68c04262d1428952444294f4ac066a9922a31d1715b0da2901202851174290d48a034f9a92d28a990914069e2c286cb45868b1facc5d2ab11661a4a18b842d655aa5)
(k 7 8 0x96c5c1f6a945d3a7512a638d1131b2a55322154a31d62ad045a1e6a4a87508b3a94f5662e95588892c49388ba797347eb275528952e25c55f4524247e8b4f0ea5650aa5077ac85f32e9a0ef4f8bac55b0d))
(k 6 9 0x4357e31d42a500c7b2cc532af5685da549904acb43babd33137e845d425795596a0c1fd324288998f295083fa655ead1560d3593a8af56889113279cc354ad1))))))
(br 88
(br 130
(br 102
(br 89
(k 6 10 0x1f50ba79fc1012b5571f4584050a56d25111012ed2b319571f8b90b24692a2f011113c885c7d1242889a9eaba4ab4de9711f8b842cfccb47e161651f5588520c49e3ea49494294965c04dea7)
(k 7 10 0x264888678f91234ae41bd121571f157112cab44059647e161112cab556a72922031f0b34929289c444863e246aba48792ae22a756844e2257ce58a267494442b6431f0ad51e924d63e88a9d73170859bc446722ad23a4a2d2e156859dd4e1173b8694454e57ce58a29c2ed0f3321629e5f396589726b0b2724284d9774588c5ca4a724e66a9196388a2d730d))
(br 92
(br 99
(br 133
(k 6 11 0x4c89928c42c344c9fa5937cac5785f3d92a47c2fc350a914043f8be47d4a214cb37ab43792310aa510a6f3a9335ad0d4882d69996a5449895379f60218c6f56c9c059d852b2d12acb10a56d24df13)
(k 7 9 0x8fa1b2b49c4ccad90890b1424ccb99c3490c7ec67b05f14b4f3d92b202b1a571f14a37d3c4b4de526231345c5c5792647c930ee405666f458af47c5798b390ee8fab4578954d521a7c04b33d8958a356a026f24d9723))
(br 89
(k 6 9 0x10e93cb48b81cd1a99558ab53c7c5288532d1a22242996873ea260ab4299747a79fc2753210afd33885808a30fd92a154e6f)
(br 74
(k 7 10 0x49996590cb5f941579f442e831f062a4ca50de9185c9c2bcfa32d8b1307d2748fab64e23e7e91f56a5c4c9faafa7c8425cbf9991f17142c2c5690b21d0b33a2939272852b69f0d10d3165a1ec52ab63e23e869bd0a09b3dc7c22cde851324295a9344d7e47d4711b37a1655926850bb3e89b8fa655f17)
(k 7 13 0x10b2ad254cc9994e444858b9172163aa9d5b45156858ad37853ab6474f093444ad2c888a3e8d10b21ec2b697e7d9a87d17e42ce642cbe4dab6924443f97f49898a3cb42b4fd4bc7e9e0f665a342fcfa45e8650452c5e3ead18a1f4ad889962b57e2b50b8fc9c51e5a51e3e65d3e4248499ce46588552842a5c8887d21526a7126bf56d145686f2952d9cd3e1a8b))))
(k 7 11 0x599014e92324d2a568ad5285397c569bd2f14f8095b230c7444939c853a4d5aa52220ee6f91856c7e1617e8b4949c88b56a9d269112a24a91548932accb1227b63abd8b2717e5982145fb2d2a879598e2b62e4442a62218e6f156439fd9642cab08965a54a957cac103392a6220ce81254a957c5d8b13)))
(br 102
(br 89
(k 6 9 0xa525a29f199a94f869fc2e442a1df64349ac7e2e2b50137a5c202cb4394521a8528b110a1232cba7cd4a53f888d14c5295352ae3e21a53e6a8926a5292942a0c2358a42c04dea7)
(k 7 12 0x28a52ab4b925a8f8592e622c518a47d1151855c455aa70a2c7c89cb55a1dc565358fa5a8b629454b5355c92d15aa518aaacd54e0fd3388d80b155f170cb55822d17acab48c845d5a5fac8fb266a79fa8b02c97eb3179cb142458a26b1742ae52e19632c659dd0efb1596297317578ad21442885569bc5590e25ceb110ea9587d14619d2e7510e859ccd44295a1464295b598f88710a3a95aab88a2d4f0d))
(br 92
(br 134
(k 7 12 0x9312a9712a31d8a6589131c8bbf50a53ca7a2e53d66360bec52544292a52a0d2f3928a4284ab2c7e49ca5017e2f4548a152f2b15e4b8a12be9e65aec5f8bf4584b0e7413781ceb2778b8888ee631654e15f2ac3f458c72fcdf411faa72b23d8de3b88fa2d27172f8bf17efb08b49956294c6a79389729c5164614e5f25515ac9de9ead)
(k 7 11 0x1112853b21254a7acc4a9662154b2b06d458fa599964caec909f64a8a51f7590de7732c7dc458ead14f9aa5a25ca390896837a2f2d42a5caf4a91f04bcb6026f5992d1119e89ace65a910df2b29a10b415365b0163b140ff1353d666394f142a5122c59090115ac71458fa2a31452a565b1708b24d4a53d2a2458b21ac93327e5fa3e57c5c47e2f011225d88b80d3e6afd))
(br 98
(br 137
(k 7 10 0x53c5c2454e45b1c1169727ea7908a112f2d8b865a22a72228b2ad8e5f1fa45cc714e639a65a25ca70a34895ac788825656a713fa0922c7659bc22c911024e6b2872965a21c4590f2b15b2188afc7e9419594d4b52114f2b54832c6b3a9bc214d65193d234c6a7638a33f62eaf)
(br 87
(k 7 11 0x25691156772429512d4f453a9b0d48aa41d5013d956255013784b672869aca332d4e0ea6b28c435353a9edf6c7202404be1dc5197c952570132cea15648a025f0fd32d01639527553cfa26a914dc950fa205fb018b82a5172fa4c4d50d2f92d3f6023a9ac5493963a1a8b99c21486a458ea321a2a69a2343a8c7434c6912fb2d4f45)
(k 6 9 0x32d111f465d34ad1298f9973d0bf459662ce7e0ea56afe5626afb0ea6f63cb429eb22fc37a5c9ca9cea14f1114ecba6853c44cb43c34a690e55652958a7254b331c1d58f2d436724a55aa5)))
(k 4 6 0x568b331c8765c542730d5f95aa5)))))
(br 92
(br 87
(k 7 13 0x62c7c8bc2c3e91abb0be448b0a2e4ccacea1332b8a895a1aa7a2e758588fcac8bd1c53e1695913a39d58a283474850b11b17808a3974a3a5f2545c1d51e995da5447d0b3a89097485a8e756287d07d47cea49a360251d1711e2e9f576a903ac7d0b4041f532455fabb4a8478eb011474788f4caed9ad1)
(br 71
(br 163
(k 6 10 0x1350773a9524b4cd2b485bdd1624567212028fa163482ec04757ab444890a1747d4955224c3a9dc2e99af5688852446759a1c314bb548448cd53d256713)
(k 7 10 0x34443a26bb4e47ba3e3dd1f46cac2e91a59a564d4a7cb5a219a3351af55964301052c851647da210d52889c458a7ba2e720d22e90f4544d7623f451eef544e572f1590b3438a589d241d52a54d5e662a4959668717395c9d13a080de77869d486ab490c069e1eabb2af2b23e7a92796c05a30b))
(br 83
(k 7 11 0x10a9fcacbb07946ab4489fa16cfd3494a296422b44694a0f2a556cbc56d3cbe16f968adc35eb770ada48ad304b3130c12b65a15b0d7ad3cfe53c338e28095a5f1715687317d2795c34445473882084d30a955b218fa2c6291a22d4a2028520238a359ab317619c751fe8e8089928e718f81830d8fcad4a0e28d262134758fa659a1dc930594c87917d1a22c933ac7d5ad1)
(br 75
(br 143
(k 7 12 0x491fcfd334628c566964910fa5151a66c0445cee24da2ad117809412af17346561bc249227e9128083468a9356c5f165f0d1568a9a168b2a448687170fa6695a46b46034f0d11f90d378cd8081f8df213455a244ad85c9c4a82ea54c29b)
(k 6 9 0x2031722f0b11780a164058b4f1223dd5a4b6024344895a89202c5a79bc8b889a9e7d599150494b34745d1b01689fc658a948895568ad8a8952a445c35ee1eb2b6291144d772f))
(k 4 6 0x1747d5490b25f2b869bc10ea79f5667f)))))
(br 102
(br 104
(k 7 9 0x4792247ccb468a7256c508d53aed0134d644895a2b6022ca8f2b57749080a3d8214f1f11eaf5282ea3c4794eb34884787553c7c409dccb56ca444ccb3a88f11f3aa532b1533fab54e1ea216738fa9c8f2bd7699)
(k 7 10 0x4cab4c50792642ca9d5a2b2691e4446724e55e8162c5c658bb0f232d033962847a0465a4a4b9254794e7956c344e8ad6292545e022743cab4de3043886f60c041f6029122ea7aa685ab40b2ad1c69e234693ebdcfe15ac54781fe028d294809011fd3ac10e2202469650a4a4524e2698f8446ca6947a454eb3))
(br 104
(br 87
(k 6 9 0xbb2641fa758592d8085d25a99091d14894cbf5769502f8eb0b95a94899fa252952a47a9414a626759581dd273eaa6023f489125255132eaa576c5)
(k 7 10 0x80856c2e3e49b1c3150b958c7568912b46298f274992d24459a164cab4538a7122c78590b56c9e3ea517656863c2cc52165398aad4049fa5ebb969011014bab597130fe2954e0754ca9d8211f3aa532b638c15344be2631c7f388c15391f2b62847a34c1085c7d2ac70f223d52c58091f0d22e88d43a3d76f5))
(br 98
(br 122
(k 7 10 0x2b5390a717d1a17c2ba9d5a790bb2fa240ea819c95a10339056a0672795392f53c2b4f2a745c344794f1bd960794bc7c234f234a3e020ce793054eb325242c388c153cbe72216979e429cf22bce32b46836a72810a0c7ea61b65e7956b1c958a69b49d808479c497c444d55331e034f3e9010ea80a5c80a3d16a9)
(br 137
(k 6 10 0x7f40952c7091a3e568b854c058e690890de21c9b3fa062e54846a5e812a58f1114f0fb2f63b2c7e925147174a892cad175489787545e16950ce95a358eaf)
(k 7 11 0xad1122ecd254cb43c9129495229d76112b356c7c14f534bd9632e7223e7920496a3ea9808102c7659e55a9b15a609122b50115aa74092b32d2a5995240447cf2ad638952228b2cc96b1c42cde5051f2b1165991147d8ead52c9c08d80c5d0249c80d3d2527251c5d2a0ce65ce5010a595a02796392524a7522e92aec1a4fa14f859f52593c0552af)))
(k 6 11 0xb309d236561a48d80a6ca518e4686f45c98a9d024347b91f436162228f9e54ec752ab44e9961123f94f2b40480a74ad598ad15a8b15aa7868a725e9b086ce54ea521697ab58ef5))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 120 (by decide) [105, 131] [107, 127] (by decide) OMA.W315FirstRed.r_bits120 OMA.W315FirstRed.b_bits120
      OMA.W315FirstRed.closed120 r h108 hp hmid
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
