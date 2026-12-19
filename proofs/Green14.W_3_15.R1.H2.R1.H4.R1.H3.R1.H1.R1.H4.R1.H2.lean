import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H1.R1.H4.R1.H2`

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

def rootR117 : Nat := 0x200200000000000000000000000000
def rootB117 : Nat := 0x20000000000000000000000001ffd40000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val ∈ ([105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val = 217 ∨ x.val ∈ ([104, 106, 102, 107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 118
(br 98
(br 99
(br 128
(br 88
(k 7 12 0x2169192d7fd9c29e167f97cf90a73f9fe42c53e42ff8fa641e52e1e5323fd222457a1573942ab41f46524e32afd3217cf922d0a1ec8b1fe99116ab8f8a74ad26c109bafe162fe4615b470953dc8c56812d2a7b5fc2e3efd093a64a727e8fa4e4626432a3253d198d91b48d3fb0a4dfecb0be9587fa4e4e214429274f2bd4e2332765842a1c43a657ef3)
(br 76
(br 95
(k 6 10 0x7c90a54a1c4297a8f842a1d6a1a55a47d367b1365988caa4bd47d2d92bfc9688f9a6722f52d4dc2d4f71f7e92d92c2c48d52968a74297af3)
(br 130
(k 5 8 0xa70a93499632de685a3c5588f29e461a5e60eeb385cfc484f62a4b57d9662629aad596ff)
(k 7 11 0x3ccfd67cdc79893679ff1942ccb0fd8e87ec75025487785c7c3fd36858ff8c88323c9b11b679fe7727e3e5fecb5a9668721242dfa3fd1f4d88ea16fd11d42dfa7910b4667296a154e1fe855991f1551b0b3d75e63fe371954847c6d1f0ee4dd268f8f3a5c748fc2d6a951968f826d5242d1b53a4c55a171f2463fd5acb3c8ff24c4e6171f1fecb8c88eb3d0b2cc1dce660aae5b21)))
(br 103
(k 7 10 0x692bc8fbf429de647dfa56a042bca78d8829391c4f2a7798810bd9cc14849021e4f72156a440f2912421a60a93538a726d5608f9e4f69b20a8f56b040f7197988f9ec49a3ec111d53bce961a44d97b2713f7d860a4c4d9ec8fa7c6c5e8c10d28f49cae0a5251f095a3e7949b0447c8f3d89140ab642a9)
(k 7 11 0x26ef3244a7a7e8f90ac12bc3cccb4891f0f3050797fa6d82b520a24282a3e360ff47d1b3cc8447a9e4ae7e7fc1582283054dc9f834c151f2b79aa4859e648882a455a09b8297ead3cd52bd12726c4dc7d5a12747d36ad3f4f3408f354853a4c214a49e5fe23a798fa6d82ab))))
(br 96
(br 122
(k 7 11 0x1051e64fe164250b8fa9c3c9e68592f8494f25f2b82aa497865cbe4217e8717ef386865a0a4992b32d0f2f3ce1212737a3ea706321e728fa3c9c90ebf85a94425050f282a129b568127829a4799cc3423e568fc254a4244e64f0553b3c85a3626e4e09d8bf413cce50942e3eab)
(br 143
(k 7 13 0x8b11b2115a3c521589254d9ec0b899c499e69717908a54bd1d9492f2c5e2fd0b149879136a51393c87952ab51d5599f0d17e5496226cbf11ecb5292108965854ced06b1498a9276f723a2355ab155824c73279532167c24121469dd56196ad15a24279475565f13248557254d892a6c58b2d26ff0992c5160f2528ad58a2c935388ea4d1e1ed7f0b)
(k 7 12 0xff132a72b44d8438f3177e92f829fea505257e8f52927116b133d4e2b4a929c5691246aacee15a9b29c4d94eab10b123173fd665f94eb142858a0c33e6e9b1061e6a9244ee47536a714a485051e4829a54e47469548a758cad2610a48a9c5389fcad26b10f745cde479fea565c344156632d4e528378fe8b29d62264296929b7f85295a9b0858ba369086982a9d9efb)))
(br 120
(br 101
(k 6 9 0x48d274fd1f0f38683da4612bd12b07f392b63e49d1f11f49cacad15b23256f38689348d2f13b48bfc849fa93a5e7fbce32b1)
(br 121
(k 6 9 0x24cad2bc24caf97a94ab1fa85a9c0feaf978af4de167fafc9b9fa7f94f2bd4e4bcff5fac4282a92c6560cf4797ea90cf49a9c53843cad7eb19b858a9e2f0d)
(br 86
(k 7 11 0x14e792fc4785fcdc1acf244c94f6af0818c9178689798c20dfe2fc833dcec2450653c5e3eb104892f39858b11394b9e5fa2c445a7a79849f61631717f0b86af48b8a79fa320ee8913b494a0ce61a849fa14e2fce616790fd2134353ac63eab)
(k 6 9 0xcf4145797a0af9c99d4a588529ec4d94b2f0bd0ceab0bf33a96730b15d06133c5e72b18f92f0d258853a054b170935288ba766758cac29d9e0f71712f3b58a0e32fd))))
(br 124
(k 6 9 0x11d4e48e8fb9cac442c8599f0d9ca3c54841ad63a46df699132589311fe979ee8126eb18ebf42122bcfb8bce54a1faa540909023e5e7bc7632b54c80f246c5e730d09910afd8ec6562cb)
(br 88
(br 140
(br 101
(k 7 11 0x9c9fb1f24e8708747e12474ad7ec8c568799c8ad82cbc0799cad60a20cad0c6438de21c539be72917d856932611534893d54cf222caea1cc3398488723e8b0f643a54a72568e906937ec5c1fb1d4a8854c93f2b499488911324293f52dfb1d49bfc256fd3dcfe13957517099792f5789524e9da4dfef3)
(k 7 13 0x2cc8329cfb4ac49893829fe4ac7fc74555fe835f93f215662cc3fa9c4edfe838da6429c95a6e4ae5e8fa7695132598e85997f3717c5fa3e9529cce47caf24c4985f3dc5c4b93249bfc4e4b625e9321e573b41bf40e6b329e127e91742c3fd232127697971526724b89922e91aec2420d325392efd8f8fb14f0b3f50aad03f66e7f3fd265788510a49d3caf539094e44a9332d25eaf10b9ca5a7ea157ef3))
(br 132
(k 7 10 0x3fc5faf424e6e2bd4e48d7ef3246799ee27aaf8b9237fb2c48a429586324cb32923387b41afe5e2ba2f4959c99c318973d926837e91d0f64c92683132910f622f3d49ce59614e554e614f493ca645995653a3453a442f4f20f479234e64bd392aafd10638d741e4f6cb30a2c18c7b9892fa48835ea5d5b1f)
(k 6 9 0x2fd1b3fd053ec7d90b3fc7d88da9e167f9e63ead25a5a54b4e4f210656c5df6fd22e245fe0f20f33948c5c48bfdf62467f9e61acb)))
(br 84
(br 144
(k 7 10 0x3d52542c4265e9323ecf07fa168dcec4be56938c87b11984cbd0b8fa64859fe42e3e0fb35abc47cfb7f90b4bcc6216bf47cf69708babd1f4bcf69b5e905424ff1f73b25e23c9b3dc7c495f620a7b20536bd1f6448409ac7b48abd9ead)
(k 7 11 0x9cc2ccf48a3c09397a0d1da88fb414f748a6482a167f88f244991365794e8167ab455926216bf11f3720c5064e85a9d0220ca70af26e699c93267a3d2220c20d32bf29c3d9ee49d2f82a3ea2f323e4999e2444bd0611f24d072f48c653209197c7c47e8248af41ee48cdc998ca3ecf56867a3c2657e26e9926f3b4795e611265791e9111e388873dd2219f372fc5ebde830d17e292389268f97bd5e709))
(br 72
(k 7 11 0x7152b2c10ecb59a6422c7720c7b0f68f7b8cb33cbdaeab453847d4a716591f1fe97a3ecb4c92f414479326797af719e5ed755a730a52663647cf523ebd17a2f4cf7acbd5a48d1f23f1715b2f65a5c4399e4c8af2327aa9de61ea8fa948faf44dd5e7aa3ecf5691f0a52f67b171e647e2ef7021e335d528ad5ecbd9739)
(k 6 9 0x7ba5e7325c4be5679944cb1662b4ee3dcff2bb2f15d97acd966125e65897b2d5b210f67b92a2d65e42c7eafcf7149255665743caf55b2f9892f12f67cac4b84be321351a61aeab6431f))))))))
(br 103
(br 124
(br 96
(br 122
(k 5 9 0x9592b10a40ce64f0d14e214a186855d3993a42a74092155c3c0c68f509460eb272054e49d5713)
(k 7 10 0x10d4591ea910d5fa8c5190d5fa9c8e84591f01549561f699539dc26c4dc4d5623a7dcf440c4d4e8526e95952539462367703cc866e9b15247cae0209b8b8406cb213baa490a9df69321e8e831a3cab89824cd7270d25053b43cac23c9b7b88d2167a49c872357f1d8689388f1950e4dd274dd1452e524a4a4c9e1a691363ba4a52c93afeae26c778dc7602a1))
(br 126
(k 4 6 0x3c45397e9bc745ab245584b90a815797b13)
(br 81
(k 7 11 0x10f46c8090f4357a4340a18caa64f014790d10a50c6c2861b0f53d0c86a0224278c95425e9eabf22e4782a54e93284bd8d8a1161388f7a094280aa61a10a50a765e8a78bc35e32b04b88f42c24a9948a14864a2d44b90ea92bc4daf63713)
(k 7 9 0x50c7453caca08655093978bed011525095f2f1365589b51d5e4ad4f131136494e3c54224ebf48489b25521e442a5442a9cb52768991364aa42d65664842ad454c8602a18da3c4ed4e42a1247497a430f44d1907944e370154843bec8f08b5091322deabf46d6a99))))
(br 84
(br 128
(br 121
(k 7 9 0xae478a128e6953cad1f0a791a4e29c34a3e561393ba563f671260f2286532b53d2c9fa3693834a4cbd95c144651d9b884cdc34a3b3f9181ad0aa714540a6c8f2128ea8e4351d9fa1e56154691324d91f4513747cfe3ebf)
(br 141
(k 6 9 0x4348f88f9a54f3f08fa0cac5053986a7e0eebd95c1412eada08a79f88712ebd95c4c4ad3f4dd265786b1dc3da6d7a286a79d89ba8e7b30e3f21)
(br 96
(k 7 8 0x14e9317e89882c3cee26c998f95c485f6898778f91324ca1939ec5f843a42770f643a86864fd4babc749ba4e4993b17f3749d0e20a51a9c89a0a8f07b458f14392344d1f47afe7e10ef11275fa2682a3e5669)
(k 7 10 0xd30d53c3c55a1b272825591e23c5f9c4af1f17e82a424844dc15021272b1463cc7d278683d90534c9c1a57e1ee431f478a3090cdcae9b1214d9dc0d27940a9c4c905348f68fa1ab43fd7e1ee4213747cf7212fd5a49c2bcac15d0abf02b67e698692778a9c4b8ae0d30d3c54f1f5185197e82cfc90890cde7eff10595893214959a6ca48434afe77271461ec9f9a57e90c7d1f25))))
(br 140
(br 121
(k 6 8 0x14e810ee4794e910939bc2484bc44989b9ee8f0baf184cac3dc87a48f14a91f539392b445869479275129a29cba3dd1e56a84a6bc66f0d)
(k 7 11 0x12b49444d374ae1292b247fa125f94e0ea48c843aa9e3e084cade2a74982132b4b90e53c6c7fc9542a30ee4bd0226c7729c539473b47d2247c1dd927b0fb49cbe4299049cbe1226c9329c4852e53bec899214ae6e53c26360a19b9ec25e823da2490a4e1a24c9fa44a11228dc85fe13b9ba4a77212485fe9924c26f0944cf6a1478899ef5d11e7d053a26af35a4502ad))
(br 134
(br 121
(k 6 9 0x26e9b10ebf23695a3e94a9c2fd4e7b87112b38d0447a844d91ef708fa098223c8750afe6f0909518687958875f834a9e3e061a1e57590f695afe6ef1)
(k 7 11 0x5392b89d04a123e1221c8f78c6c29de229c87087a0a3721878a74863a09b5ea3f219ca8c3489308b3b88dc250a5703d439266987822c93a09c44591e499e424c872ea844e66e26e875397e899397ba163ac111e409260f650853ddc9b47e83450973a83c8e2971ee93a6ea13d93728527590f6479271d9094111fa0ce4538286b3219b85392f4189c6e12ad))
(k 7 14 0x117949e20ef1b90bfc9ba565f85591ea39c8f123e5e1dca712e5394743cef218dc2424caf568af27e95a1e3612f2f17a8fc6c9b88bd15027f87715e1cc795e9428fa5cb2a3ea78dab642495e222e1de429b09ca3a5f8b9050f721474ee9320a48636a760bec3ee524dd2514e4bc6cf79088f1375e8c926f0f51e4295c6e1313))))
(br 94
(br 120
(k 6 9 0xfb255010c9193177d8811e4912563e0e31f52bf41fa9b4063e47ca517ea186bcc49e565f9178689b08334a84a492a21b393f506790ae5f9c44e6127e8851fa914db263ea3)
(k 7 11 0x25f370ad97c841067990bd49ba3615b3197c4c2b66e07fa0d2ead0ff41a8e3e46e269113225d5a25c8712b4bcdc4bc4e36435e6a10f6429394255a4ad1347d1b3fd461fa9711f3289b8d9fea34c89109b1dc870999090e978dc2543011e6084c4d0a9b0fd8091b89a5d5a44d013cc7d8854d8814b894bec42c4d22fd0fb8b9219b889a153644cff4bab55e4ac214912bc7c97c4c25642c05371b3fd46c9))
(br 134
(br 96
(br 59
(k 6 10 0x479a4879e623e0278a1d7ea107321269479091a4794d93926e7349ab413d3990a0a475397baac9c95a1e6733c43cce5021a4f15088ea1c9fa1e40afd0aa7)
(k 7 10 0x1063cd36a509b87aac4c6d224c1a4f29ba4882a4c8f20a1ee691eef53ca6c23e6947afe72ad0f3a48f39482fe3e7ad067211f79d2479ca47a91f4ad7f3934a9c127338f124f0143afd425592745c3c91226d1b1f23e8b89b47e4e6951879a6c8f22e835288707943a1443a847aa0419642828f33ca94272815f8f5829a54e8b))
(k 7 10 0x5195a3cc17f2740ab45663617f1d79c056a1594bab45650e8517e15e538875f9dd0af384a844ad1247ca529caf0952154f2b0952154e57943018d834a54348f30122e8f88b9e4694ace54610e8fa849ba94af0234ee713c84f23695d5d0a0e28da72798fa9de6f1))
(br 139
(k 7 11 0xad11f7ec2444d461f68990afd5791f44d562d5210fb498854dbf55ac914e09b97c7c97bec272677da54ab09534a9dfa03a90629d22957ec7d46f1252558834bde23c5fa14f293c5f61e2fd1364152153bec2b53653c4d02c1)
(k 7 11 0x992121233949e0223f0178a8c266027d901324f18fbf4809f613c39c063e156f511b010a77ac16722049cc1453956495430193b04798f35a99211e4293221672a709fa724651d93a3de6284772729321636b58085188d2364a559799a54f0108f3494705788f132480a848da64648ff12f1b808ff405e2a315657855a5f1f25eaf78bf64295))))))
(br 95
(br 121
(br 94
(k 5 8 0x13795c34425fe42485136a99bc044d84a8953ba8c831361a54254c043b89b9bc363ef1)
(br 84
(k 7 9 0x14e7ba6f1924621c8c9ddfe1de3f0107fa560278b0c7aa033f0619325291f3784858c2450c7461c7e032b119305ee3050e47d373dc4a8f142902a7095a84ba429194a61e876188326ca718242a1d630d)
(k 7 10 0x1863f563190fd3993223b3758c04948b118639a866f0923e47d62f1043a5501043a15861ef373bc25420eea1142a52171f7888fce529608c11374d92b10a608f31f53ce44ee565063ef123247c8ca1672175390f731a16122151f78a55630d)))
(br 97
(k 7 11 0x24278a8412b212f41b643255087ca1a5ec9de224249e020eb2123e93c06730d23a8789580bfc86a02f154a8c06339c254242de2202b50a13b8c7090a12164ef186850c244364ef15e893bc478a12a10ee24b0d24ef151a24202758690221b2778a2d52ad14240411f1f94cacb14a9012c4f15e9f2fd)
(br 127
(k 7 11 0x1faa12a447d5a43ca354acc2b5830d2323c64a7e8a160be421d823e5fab1077519194044be3f215487b8ee5a9847ea5c92a324667642497c863ea923280a15662d4c1202a9182146c1a49dc3f63230602a17ca64909098fa4a8091f153251530151828d2f54c8418e5f0909790bc55a083a4bc5fabd)
(br 133
(br 120
(k 6 8 0x7b90c7cc110d45966ad1827e95a8ca1a12a59ce63ea511f9c92712e51c7c45a272f568519317cc4c1e469a48970d28b9cc7dfabd)
(k 7 11 0x23ec11fa1394bac4a156843a849980af47e852bd50160be416af57c9212a55a47c3e532f560a04304872729387743ad5f22129726280ad4309379cb056612e4864f1f24e60bd48f9eb0f2b44dc43c9e7292c05521432130447e4226e5721e1ea927287be54a8f15210128d7aa92c67229c18c879ca95830d))
(br 67
(k 7 12 0x20229e1a23c7ccdca50ca47c045294f0d87b04405524843995ef9202bd7e83b901509eaf91ea1633780aa41f3278ea0249ca987c35832301eaa987c8459890bd55319087a8430bd56a2f40c36187bd552f901857b13328b31eaa947c25322f45ea849097ab11452bc30af626f97e8852849ba2652bd5824645e83fa84bd95c4de32f)
(k 7 10 0x3ed05424242977d8f58291f84aa4474af132f589be43e441882d255af1898b39e2831e2ad15b1384af41fb13435f2608a91371ea9989be460c363a212a922612e32cde12bd18284c355a182f911f2baa47eac4928425424ccddfabd808c1182589331d0fd7c982750995497a868c193c04df23))))))
(br 123
(br 71
(br 100
(k 6 8 0xf6226fd55c8455be447c85956f59c8a147c84bd65e465e6a90a34299632dea3d61610e852ba42b2c3f4c71f7f89ba268fbf556b3)
(k 7 11 0xfd0ff42d6650c24c10ff272f38f8c17aaa44352f3fd96f903dab4c1908911eac10cb8cbfc305eb0b5987ac244bdeb2110b3fd5a135e63ce3e1072f7ac65521dc60a847fb2df299086a86124940c240cdd1f28632f3548ad225090ef390758f9ea4250a47e72b324247e72a96092726e89c744dd1360c3df2ab))
(br 83
(k 7 10 0xf5608f965a0429e26e2ec1272cb58c34599f232ce646442be47ab048bb2d02276c11399f895ac676cb86a1c2a48b89ac3d1f54a063223ec122e197398ca5607f398fac61af3081549f22429caa424552ad10f47d524dd3b84bce1ac31f22c55a2331723f21226f97e82156250c64286130d7983ccf25094903cc7d373940c34b321e89be582ab)
(br 75
(k 7 13 0x1ec435178faac549f2244a917ab11865491758c7e1aa30a123e1dc8fa8c4cab5ff21549f32511f84902090bd552832cc598995483dc257aad9b896acc2f431a65671f7fcbc09120d02b142489b262e2c47726e47dfea19088f91f7fa643fe322acff8fac47fa2622eab3fe3ec959858a1489a85f244c58942489372ae27093e42f8ab89b257afd21a46447d7b0997884c362ecb)
(br 67
(k 7 11 0x65932b3226810bd2065e7998610a65c650b59cdc54877244a917a42ac6722c45abe5091633b6581373787c25e632c771e69b2cd830d0b11e6a9435361dca5c5c18c777c97aa36584c925162fd42c64868b12644c90a911320673f42b2632cb59bfc609e65983d566c13f626ab)
(k 7 12 0xb109186ab40f340b054a3fc9121aa1142f95e85ea1a8b9ec2f55a6091f45dfa65bfc47e2e9590986bcd629b23e3e50a0f38490a21672b1272c186a8c429820bd569096591f7e9835d192857facc519e64945e9f2fd1137cb043061a5ebcd36424fd30566ab)))))
(br 127
(br 75
(br 126
(k 6 9 0x26f1726ef910ab31e2648c95981cc7158acd470ee15d0b2c566c9908f11ed1d0b3256129093b8cac62f1f)
(br 146
(k 7 11 0x4057a3262f2d10526e028c8c94068aa9091266022cc518f31f648a12f4b30992f493568992ad1f372020c6bd24d5afb03bb251e26d460f6c9282932655b1f54c846484995afb05698c7790890a8e2f1f548fb7c8ad1218fb2566f1)
(k 7 11 0x9baa4f90c94250ab304d86356c85525e864cb458c2458992244c94c8649346356c85671f2322a454a663a063265525ec855afb0f92f42f642b3808f1166106630ae2f8c6b36484ccee59d353b8084c9012ac2a9226356ace8f218f84a68e56bc50123a4cc5ed3e03212aa80be5f71b)))
(br 67
(br 89
(br 101
(k 6 9 0x30464a32fd4245289dc045ac65327319286859ec3211224253b4cc6e022c44dd6291122998cd742663a46509488265f31b466024747cc6c7dc5c2c5fa84c6592850484f992b2458c06364de32f1)
(k 7 13 0xb3c041dc1a592af54c94a1a92868b1242c9244a93c5f62c4913c4a9808a908d64bc64aa31194056a090a34e7010ef194890124a7754a643e53257bf426c26e734c9de02c111b9492546df246de2868b11631d0fd58a448da5a848913e4b17eb26322ce42d593b9368cc943ba325d5677cc6e0285))
(br 101
(k 7 11 0x78abc4656a588c923a3f48558c65031718224284a55630d24a8ca8e3f48514b5093258ad486b063a224a1232b1232b5648b1162c104298c778dad602f91922860228d0912551b265e2022159278a8df24345190a3c5219fc0562bd)
(k 7 11 0x43d5723d3f11e2d4a32aceef92327c8bd182f94dc042029b54855d529b7983ba029b60c341fa3c55e192fd5a8c180be419321929e62427780aa4799830d479171faf913245de6a918301030a0258aa5e61530f3cd0160c35373710154878c94954055e2d44063692aa5321015a9e2f92027ca422031b78af48ea36928ee26c77a3aa546fb)))
(br 87
(br 139
(k 6 9 0x28c22546a50853c5fb37064a8de2324b113b51bc5fa162c928af179c7c78878c963648492bc55afb212485f21fa42c74913cd622054b25a8486f2048fa3457909843e54658a1592cb)
(br 59
(k 6 9 0x1013c50d1faf9101479052551f79aa4494f3869f211b90a0aad3cd52c3090ab4f3549f23f490ab4f33ede22141530548ab4a380af47990592905292a3598f328d7a32d257c878bf49bb2e42c9)
(k 7 10 0x4248faf465be4146b324259b2e0232cf12a4202574daf422546b38fd1c788a52acc954878acc78af43c919424f197aa42f552152bd97c855a102c92c47ca142ce32f17e859c24f9276b12124da3259b259737)))
(br 147
(k 6 8 0x2b602242ad0695191d559dd830d16a1470160be42ae4a798c91570143686254a304cab4514eec992c863ea9)
(k 7 10 0x214f125451996f9242242c12acb57c83e4c942aad2a23e65c8455a55662944859279aac8095a79a4c8ca424967a5754cdc7887896b1916b017c884ab43ce12ab1461a55a4850555b061a414991014951f51b2566404f308fd9e0279aac90a0a20305486328fa647988fc8487a7ea2d9c788a3a2a0b5792b255277)))))
(br 87
(br 139
(br 120
(br 121
(k 5 6 0x1630d29c256729f8a31ddfa2544e526a728a4b68e9fa0e171f)
(k 7 12 0x254b13ec495474189546d254890d2cc2c61a2ce171f12afb9c90b2daa4a4afb44d92a326e28d4e28d662547717a488792c4919c8b364a8ea38f8489932d898b10f6555129110220433a554a255633912948539488bd51926c97dbf4359122731f408a344c4b91a636491312f4863e899217d9ed7a4bc81434469471f121465020d72f54bed26ad))
(br 84
(k 5 8 0x42464bec9084bd03190817dc85260fb49a0592ad0b186a3ef3)
(br 100
(k 7 10 0x1fa81252b3212272677ecdc5192f28e12799212c44752250956a37ec7c9c93946d4610a81568bd0ce9c8b142a05fafb1565684d92e812adfb130fd4b87ea1d227c8f909b9c89b4292efd08748bed02cb)
(k 7 9 0x28e531f253130f22cd464de364e59679c34205fa3ccfd558fd32c79aae12a11133f4cb908ab508fb3f4cb40be47d913272bd518fb09120c6740c65fa14f19020ca740ce61b1f7990d13986be41fb198e9e612241bec529363f4fb4894f199ca0596b1))))
(br 135
(br 84
(k 6 12 0x571862c45749a9c559dc598ee8714a29d2620277558c921a8ca03612325d12fb3a6f390ab8992f42e3280a150e202930aeab2168792a3c414ee414b153bcc4d91e5e835a9d8629d26ad)
(k 7 13 0x4650932444e1221d3790be42cec2186439571932444d6af9142254b3b0c2636a33cc2f61290ab43d50128df208f599847995a8164853c34a358843acc5692951af443880a3d861dc8f94eb179c3523390c3286128088c88784c6cf3588a310247a1d66252c90b18688789c2443a1628d9258c057a20339141ae9371630d44e123d5019cc6df285))
(br 89
(k 5 6 0x4794656bc4808fd2b4a378af4245fa56875242634783bbc546c9)
(br 94
(k 7 10 0x12f42cf31fa2132f56856cbc9b3dcdc2427b80a1241d1c2b66e12f78ab42b642fd4b98c5492d48490bf592276a3c6e1244c79ac42adfa79a54a3808a325ead3f4f378d9d3f1fa8490b3cde2224910f261ab64242cfd3cd2a21a94a1242de291078a160285b254677)
(k 7 11 0xab7eac455c24558ab518c347c04979561123bbf616f11e64860208ca9e72f35889dce485a14ad32c29d62f3788479470124685bc48ca02232b19c9e2f34a88090b79bc4212a348942c33bc342b893538ee42c18e16c914e64a02932429292149592ab4787891e2b9ec1d642930509227790b0d5a1dd0111d30cee58c35e6a9)))))
(br 83
(br 139
(br 120
(k 7 12 0xfb093609fa79cac7986f21af3589567f09cc35623047eac4de304ad08d2c43b90a9586bcd574f0fb7e8498fb58a0d8224d5b3f021a8d20672ab3c8670ce8158913272b16089cc2c4e4ce56aac19d2a930ad19e72b17e93924a7e88b25672935188d2730b28c9ba323f65a0f2a39cac5e71f)
(br 85
(k 6 8 0x11f44c7e932f9089c75fa3f50979a845691923256c7dfa0da3c87f42c65e6b104dac479a733d9b8f94144dac69e28485898fd045ac6af090459e617392720f33958bce3ec1)
(br 88
(k 7 11 0x304cb3cc3c90a4149cbecf9609197e809ead7dce47ec6433be5963f44de1e7ec65e6810a132c93909217cc6c21d0a2a5264663e24c43a12858d909568489bc42a1c26f1d7ca121e67293608f912256c242b5192f90e8f867244df3965854c24499961027914b198fce5e70d)
(k 7 12 0x2b4f30decb2840de7965be426c87408f31968745b042caf323ecb28e1a16af332c8ebf47991f7e91d65c254220a814252110986a8d1b10d20632f354846e1ea33f44fd02cb7c8a90f97d8a98f95c4fe7a1525a94277518f952c2967a573c93982c345aa4243c9cc7cf2196859f73982a0582931f2254a922621596f9948908c121e9fc85f2fb8d80674999721415f642e26c10f354c6490a3289be50299))))
(br 135
(br 84
(k 7 16 0x7ac15211ea464f54167687101828a2a371f90c2cf3182276878d815c8742c65e6b10569059c92b91c35464051f3d434cac0aa8e9eb214148ca3e91cf67e20af546434902ada9905306573920248617254789e8f5adc2c29b3d485058591f9d95c80a1a3ecf547e4295d7e362828291958c35e6930879e909465621058da4d5a10f1b06b1bd0a1eb2b43c354623294c35e6c3)
(br 124
(k 6 9 0x14624299276404817ace4f25a93928d13095c36129cac50b1b0de284f543881498f55583ba1cab1324795640a4c4c8792950e2052610e5a8f28155bd67223cab44c409568dac50ac1)
(k 7 11 0x873cc21aa30a34ab0d222142ad0ab34cc04216361870d9c88b1dde61564390a953cd42216b34cc2412155a2d5a10942a542333b4288555ace3621451845c750b3913726e9dc652345c25e6b11261634955a5224c7aaae7224e9da1ca4a5242a72930a523eb19cbcc4a64e21454d1d3b9e4812c672ab868428f585a1c588f54c92944cb142aad66c1)))
(br 134
(br 121
(k 6 8 0x24cb154c642c4f20f2b154d1412658d667a2c68227aac9e442d16b1a2bc43b902788f130434986a9518f14a8609e2a50694592b409e56339)
(k 7 12 0x3c4c12c4122c158c2c2449c9e602848a0a3aa354962504f52832b11b3c946776084a546c121278b2e4616280c6c3c51948a022c4a99ca8c0eea354ab42a55ac185a4c2543b92a792c43cc063621679116b1568ad23b132c48ea0215f2f94a8b569e582ab14658884a3cb11093ba8d2227e94a8d52c3))
(br 84
(k 6 12 0x101146f320246e3246e430b21679ac413995a428f46c51c8e0211f3946e1206915e56a32c5e6237193c423e728dcfc8dc8616932125692142490c044ae03295184ac05e6c3)
(k 7 10 0x424f111b8091b8491b3f5e2931398091b8488c943297eb0c589e2162fd16339162f180bcc0ad58bf44688b58c055611f010408eaa194bf5861228f2731b23627a757ebc4202fd2b4b0a4e9cb05561e4a30f24f4eafd78a2e17210c146d6210a7e96119583494c82270142a647eac444d3210a9958b0556b3)))))
(k 0 0 0x0))))))))
(br 101
(br 100
(br 127
(br 124
(k 7 12 0x853c512b70895ac5c4ac842154248442ce4f14ac7450c54060c6d0a8aa7d7a0858ba7c245125089da8ef14a93723cfd42a1d660ce8b8ee9102ac546110ef146a243f51542a855e0915ea7c42a848a9e2955bc9409b43b044dad426d0e858dc044895e166914552a2bc1ad424aadcb109559962f71631513d3dd4258bf50a26c44a8c58a544abdd6b19)
(br 94
(k 7 10 0x2b4b32629084dc864a26e022b92597a1c525318a88b9084293b310fea12441fde7219291b48602b70b58af17949318a89395e422628510b270ad60ce41e663152ce8ba2a93c864a4849ea4649e43058084a99ca5c9c2544495a4a98cce93c845095a9e86791c5e3e9f)
(br 89
(br 139
(k 5 8 0x22c469628723a47d1a0a32b9dc6ba9abc60922484c242a3228a8545442ce4577da3e9f)
(k 7 11 0x12b2524a2d53d80a1c3c52a80c7421cb74a8a12b4b17e8770d65892ab71fa9ca1d0a21d6a16e43a545b90e852d5ef191373dd0a12b252c5378a93715afd26e7e9378a8b19c92d163397ba16320c647bde3f490a396e3ba648aa1e4a4944ca4a13f4782bc4fa0eeaf08f98d05a3a7c4dd3f45add5a24a8ca1c43bdc1ad1624af13fadd2b21))
(br 139
(k 7 12 0xb5232b11622741aea71913a58bed16b70829ac577d8a10aead2d63eaf04e90b312427d2855e22b314855a10aad60a32272ad2c46083ece56251d5a577d8c127aad139abac48c9426093d4e5623053d56d2e3e9f)
(k 7 13 0x43ac4ad080a4a89105448cb194e92506b3c8551f53b310aafb56adc495120f18084685947d1247cfaf192d1d5e415624048cc5449d3a1e47d4cc9449cfb055b878c7d274547d8f149e3f4523e49e4a3ed3147e2a9928e0c75b93c155a9f08fd1c4ec9d3e10e9f589274541648f3f8d6f1123190a59e4d626f15236f13fbed6e95)))))
(br 123
(k 7 13 0x23e95a55195890922a4ac855a15b1f5ea4cb316a12a9bc65622627d88150c5cf9142bd5180955aa2b1994cbd66870fd44d42242bd26247c9590a755a4bd669708cbe56a59a3c508b37a850af47a9322443f8be8550acc48a5652283134653a0658ca7454e12829134664295226f911944ed60914a93319a9acd1eb7)
(br 91
(br 139
(k 6 9 0x4acf4ad09f13ea17e8a17c84a53f4715e6b12117e5e4953d123294fa4df6650a13591942505142f9499cc92a3203b8fb2798a7c93a32b18289889517c7749a7df69d)
(k 7 11 0x254b32f5053e427c98af4b3849f2f507321495c5662245157a89bcf52b848b5212872f42869a2857b157c84abe5e31320a464915997a4651b7c84abe5e2254ad08b4ec6642fb25e20282a751e484f11f682a3d2a22a7889d3c52990bec5893a9aa43011314e8b1404f19a8809f643054f890a7c26b474f9eb130f189c044849d262f14fc157b27))
(br 87
(k 7 10 0x12e3c5290a39aa42224652b5e301a3a7c4393e5089f5693124a7d13ead2b846c844650e9110943a844864a94a7cca465050aefb4e87ea24a11fa84ab45689ca42ad1625153e2bcf5fb1f14256bec1ae129a851bf4fb1fa89146ad5a8998d75382c650317)
(k 7 11 0x89214aefb0c2428c12bacc7e8c1112577daf42f4c12c67a56842ab46549842cf49ea62ad2b9470fd56a4c6095e4b1b044cd50525485599093f4911428510942a55622143c98305226214798fc24585499a94b1f739829195248f95d0afd56a048c892a3f21569190b260962214166a3274555b31829250859892abd0958cac4b0a325155d49d1598ab5f69d)))))
(br 88
(br 99
(br 128
(br 127
(k 7 10 0x9927c8722c3e8ca4b5398283ea1b3f429fc3286713d694f51210a711f69e930790f24899441926b59c93926479262204bd9ccfc4f9454c93149be50b1b12625a9cd557a139aa994852d4329f7354cc7c5b88ca2c8ca1d3a21cb710e224ad2ba2d32264794d4439942d8aea3a3e852628c8ad1f4859c93d46434ab4f3054f83c9329c99519043d9e368fa252727)
(k 7 12 0x2820fe2fa14b58ea232b16a2a69f1532fadd0b1b1260f248994b59c9e24f4a71f50d42c8c195e22f42bafb448ca634284298c1953e49af424d6b1191c7c439267984e97d6e3c47907d969e23ca73350f21e5393cde2650da20c7d4653a305393c4f3051232f8fa17ebe438654c92d3c5395e91979919262348fb3982a153f27))
(br 140
(br 86
(k 7 12 0x97bcc15e76ff13b1fdfeb30d63fa9c3f67e8f852c2505978276635290b1f17e2e0ff2f7982f9437b8998f9ec4ed4a577fa2c4292a2f89d245fe0611e54a48bfd1627e34a74990f232a44feb70f24e8791fa855b88522a8b2a87120a7922a82a7447dfa86a14be2045ba14428593ca2d4a9f)
(br 74
(br 121
(k 6 9 0x1adff4327a4269a3fe730d12f272ff06b09a18849b49186a945a96924e22e5e618a8b59c9178489dbfde3550bf9b83fa433b7f89c9ae2efd)
(br 157
(k 6 11 0x849f625a857faaa9111712c9321cc216182d3c26293bf893a7bfc7fc7cce424fb102ff48ce447df6849fb1d0f1265398485ace5278289f9bc7f47dfb2b)
(k 7 13 0x20b233fc424fd416464c50909daac165e0309237f97ce491bf448dfa3f4b59cc14989061b53e997f8931ec4adfa8719c1b49d49a0c9ca443692220c5b4ea7e2f510de43a0a257059783f4fb9f9be2e185274e443bc406ba9c5e726720c9c90e917fa2c54e2e1bd2f1fe564bc9906ba58afa9c5e3a0f642c5d3e0857fa1c3dc5d22b7)))
(br 82
(k 7 9 0x29c4e5261398b9bc734883692287599944985fa1c8fa4e5617e871fe93798870f29312d4e56e45df2854f9c48ba764ee5621c3c90b174f86f3e47f9174edf7392ba7cc452229290903431fe5f9ade689)
(k 7 11 0x9127c711f6891223fde2246724d08143662225e2791fe7d8b3276fb436722449f225e33f11f25679a25261c53efd1fe8ba76798f321d121e6711e68913b3ccff5fa0d3247c489642633ba787ccbc9e4c5fe19d3b8fa252627e1fb3b8fa4c57bcd4eb5115418a8ab25763a3ccff48a0cca20c5460a8a88322c7faabcc3fcfd25e93bce2a4855182a7ce29d))))
(br 134
(br 124
(k 5 8 0x9189ca162f3d0875289cbfd2646d23273173fd2248cff0719993352d739cc5d3e65246bf)
(br 132
(k 7 10 0x3fc7fa4cf324425517af8718f93f2b14a4f8ff2469d92c91887799852abf0bf79a3e47dfe2443294a7912a254e2b5139184913e8294a8930ce9527ce3558bcf47fa2e295163c52a3dd1f11f9cbfd22ad)
(br 156
(k 7 11 0xa53c438ad48ea1424c9f3e88b52879bc52a1829f569a47f89578841516a56096a5913e214b52947d13e529967a21ca70fa3887d294b29322e4fde69f958a527d7e0ff45a947fa2e9f569e43c52a13b45df7610f3359247916a2231710f3baa964ca0aabdcfeb73fd5a91)
(k 6 8 0x1451e638ad43cd4a4a8ca2b4653cc8493865254ad9d93f79bc45f9210b2c18e878994bf4f83e8f14ad8490cf44f9214aafde60a54593ec113a3cc8447d274fbc55b49))))
(br 125
(k 7 11 0x11d27cf104862e11faaa731788a442f6224845292a42ce62e9f44cf42648ba44a65f8bf4a84e62e88a44a98c6888858ba2a9f44cc44594e2791d4c4f11063f96145c85fe4847b2223fd37909fd6e0fd8fa2b11105b0c848abc447cc6828529e43c8fa8b8bce53ead)
(k 7 11 0x4bc56c442aaad88c5c4ec9cc5d120899da4c9f9882d2aaabe8b88c5c5ea460f3118b89cc8de29f56bf4988529224fa243291a96a541fd66458994fab642292950998aab5e2ff09f8a83693f15122b525e7f9398b8bd267174fcf5125253d554aacec5f9ec9591723b3b9ea4ca48c29ea7d2a14a8b48c3c831a2eab170911fd662764c9ed16ff065149529e6722944ad54c28a9550c74978a7d5b09)))))
(br 127
(br 134
(br 156
(k 7 10 0x16e7bc851909fc755943854e3295798488f3215ecdc458bd4f8af9b89da2cb3116bf7bc7c4597e439054fc9c5a9221ad161f4ad255261949b2555e1953d26c5a8b3428b50ce852452b194388cd4c8295a8fd2d3f17)
(k 7 11 0x49c4fde63cc849389f9b414a59369153cbce4213632a1c49d5a49cca9f13ebf60d24459270b738ad6a20a59bbce4221c9dbce2b1904ad84a2a156a48c9bc75828abe45b822d7ef72de765e88ecdd234382b6333b13ebd23a2449f91a1c4893d4f88527d5b17ab82949590ced231554a893a58438ff3d42cdde709))
(br 128
(k 7 10 0x1273c53513bb38bfa3a4f05296788f39394707da3c9e0a23f272dcb3a4e8713993c166a9f07f46442c6d6e4151920b1b13d8da328543acc8d842a7cce26a4292110b3982a7e4e0f1a493584c8c82c8427a852d67f1b43af421e462dc87139439945b90eb516e1951943a1636f9)
(br 140
(br 79
(k 6 8 0x214953fadc93bcc26a90cbd6e93c143e4ae93a1c9c8fd4e4ae274938912769624673794993952e3f17)
(k 7 12 0x2467e873dc3fa7eb7041922959c88715349d3b4aadde62fc48add5a8b03ed6a52ce4f34089c9e693106fb4a89dc7c955789d14a48a244894aad14b438f60d24f19d261b485274d6955bc5c8b88716e8b88b994954fd0eb522efd14214345a7e874abc63a19443a5522f90910e6ad13b569227f5b87e94a4fd0b1d0a5328fd27e854aa450eb3))
(k 7 10 0xaf13b5fa2c20c33a2d7ebd2cc449424ac5c4864e798f1425215e898a730927a4f6420f2ad9cd2e2e9f22e13982a7e6209fa4c55e2244295424f4bf4ac744a8bf98a7a9f023a3e52caf174f87b12a7f13d3ca2d6ead9085bcc5150498feb74c89ecbc9ecdd0f1d0b541889488835789ea456e2729ed2d4f0af474fc5df2fb))))
(br 123
(br 134
(k 7 10 0xf936cac84ab45863a9ca56223494e4aac255a7f1394767e4fe56872723e51d0cb3923a48a73199f939464246324655b3f21cb08959ca5642539489bd4f170b0c7539226adaf9394652b1319ca448cab67e0f63fa543e9394a95a8b5fadc329214e56e485194e63e2733f22a88a728cc7cfe26c99a56bd23284a557ef3)
(k 7 12 0x17e9d3e49bc245245f8bf89c848bc24f98e8f911740aa709959e6a11178f921798212bd8fa4c88bccfe5f8117214ec4d6ead15a1f45fab6427c96624c873cd2a0fe9321cf312b2b4f354d4f174087d254599fcb71e6bf4ecc44fc6f8b9e61f293166873ce6e4bc2ce2a799fcbf15a4a89fa5e7f59add3b19))
(br 91
(br 139
(k 6 9 0x911129f2b4123217d9f28c994a295a12b7c93e32730ad7da2207956bee622bc2c8be999053f6de9f8ca74256724244ace522272913ce7e2555e1278ca75150654890b39232232859ec253f0d)
(k 7 10 0x1093c52a2b4f18691d257477cc4c2ce0a7c88aa7c2cc9595c24f110a164913989f8a88913ea123a9578be6261194eacc16b31123198dbe48e91b9cc84908957cbc5f72f25e2757e0ad245f689bc52a415011058c8791ec7d80a748084ac85f6f14f8f117c20278a9d16bf26a15af10653cce6be15af1a687982a7e1b27))
(br 95
(k 7 10 0xfb2f42bbe4829f280a6e4e9094dd2786c8c0f15ec0422d4f0d93884939455f337436462267d8953ede2f921222b3712af17ccae5e8726e51e3e10f194149bc26562223c6031f5e84aa9c528ba26d7a27278a9c874acde1af3098a329d1427da32f143884c34f129c0638095c3e92a5e99de3478f860c144660a21d2354e029d20a4d53954e02f114e91c364e9f)
(br 87
(k 7 11 0x14e8179c343c5e610a78c068e9f23a2753e204fd0449429f4dd03098f88110e41a549f7d8539093f5399ba044aa7632266276a31908ca451d5aa2af908da163a4f53e4cde70905a90a18c87489943ca6d0222a3c9227d2153e2329104943ad432a32854ace61b17)
(br 83
(br 139
(br 79
(k 6 10 0x9f210f20f30545ce4294f22127da2d0b1910a08b24e7b098f8ad15a8598d144f52627b532dc6c4e49ca95153c88b1e47ca4e1e672a56085292a32ce5224e40cb5344d4b9ec244e4caf94650b0d)
(k 7 9 0xf31f210aad7d8912b61a21a9143cfc7ea122b68a4252a0f309232fd40a1a465112730d79c7c4f6361233d0f23389548cc49c91d9fc65022124adf220495065a9be6735f0c11e6725909ca04ca2c9091f7394aa461a6f))
(k 6 10 0x14d868950ca2063212b0956c36769302d85b91bc5329f09578880d1456a0228e8b8a92af1908c11e4194f2f114a399e3212331516a4294a468a54084890a654f8f14ace61af3))
(br 134
(k 7 11 0x654153a28a6560c44304ca26c60994ad3c82b4a53c8ad194d2c182ce426c716089b4ae724a8a14292b8a895b04536571518222aa51f4f24890b3932be456a961829ca1c79a728d95a85af871052ce6be6505747e960be85296bead3c9150ada58ad8a9e49581d90f5f9ea154226c95a949506da68919c9826508b308a5194f2adaac2452e66938859c8aea72a525450a161319)
(k 7 10 0x90d250919c5695c22d4a2850a33842a2c6717d2610a5f2bc645095a938ad428fd0a5448795687921543098fd14aaa7a989314f5264e53113917d133d2bc6c2aaa4c455a3ec17d5b059888297c49df62cd4a4a93182d46329d)))))))))
(br 96
(br 79
(br 139
(br 134
(k 7 11 0x14515a55139988f9a2a147c8651f2719ca9420c911557a4e4a1106651f271529454e55b4b10a26d4a4e8a50cb4b2b93f0caa552d4e8711f5287c8a59c95c84c7cca0ae7908f9e4ae1dd273910632c255aa31272154e13330a94a6a7ea2a15f22964f087529844acca50a16131326698881294529c42b94ead10a2055a16c7114e87529642cd1a428715282b8c357569a67305)
(k 7 13 0x4a4eafd4263e122751548529659c45210852a949484ca63903397d893a35352147f9554ec1662272a3484fd09e1d445484bd3c89d51bec909272766253c59bfe730592a2421cf314b7ca1355042c4df21e4857dd1d1b3292547dfea1079929fe4cc349453cc9e0a1a48923e92d2c7fa267dc9e4249492a8a8911f49531639e47ed262216690c942054626281484f2fb0d21a64b059c8852855544e12ad))
(br 127
(k 7 10 0x11d1424855b1b121509491fb350f279c855b1f075568f926a4d4bd56a8c43933218d89ca4e0d33956cd454d5b93c860b2505e9f31b43877224ad2368f9954649d1f5f8c711a32ce49a8ca92c9e42272bd11256cd49c98f1b14b51d5b93c860b010ae3b9214153615d7e243490ca5290b09568bf31e3e4850115a5715a15d0e1e57b4915a5f82bd4e0b390ee52cca4e5438291f5fca64f0d)
(br 99
(k 7 13 0x24a4955a2fc07a798dce5eb110652fc793083cc6d0a78c040852967a710fe6529c3cab4bf91c34139aac445694a0b247c6e73057acbc112bd0d232c844eafc1654a5692f5e9e5ea1213cc94908690b28514a5e9e672f582845afc42c14790ca9089d2160abd20a484f2ad808790f33d2fc22cf2ad86c9c5f94b3c5fa10a569e4338963dafe0243456c0484a02bf91a5f1f)
(k 7 12 0x78bf4909293c4f3012028690143627231398693949e42f320a1f278c4cf54382861af30fd4065278d1c7893625286c8d16a78f8a984b18d2354d3a4d5e20cb3594c0418d3a78aa6908f516480a4a49662891314eab66b052929ca524e894a144a6a68b53c364ebf))))
(br 99
(br 82
(k 7 11 0xbf7fce48d9478bbe403d8f33992bfd3647c828fb47e42ff45ab44165624e7ba3cbf438872452b2b456afe4614e6f1ef1f8b89b08fa6cbf9c99c91082ce4ae48516ad7f93f3fcbf79c345f91e1c47d11d8d9ee82a3d264844d926438f9087aa9651f112428dc265e44497c25e6f5)
(k 7 9 0x272ff4dc34414877f93b0110997bd42473f21b17378f50d32b1ef1d48d1e4453d21286cec8ec5e3ea71264387acbc86a02ff4d8f508555505349172132f3da6d5abd10a20d6a3ecfa10eff29e4a1214990510ebf5ac8cf320a4391f5f90559bfe0299))
(br 95
(k 6 9 0x4acad91821ccb390879c964ad7f8f721c9ba9de70d1424bdea80925405fe06143c8c3d4ae44d0f2f11d86bfd4af9)
(br 83
(k 6 9 0x21af315a529e626c45ab61a9312b2b47749849c35f247de6f723e494de22c7ca1c26c2067af9869bd4a47c1f51d9895a8111b2864af91e623e6995834cfd5a3de3a7cc352717)
(br 123
(k 7 11 0x81569f2932cc04d95d5b0d7f9e62b4a149af43fca17c8b50f99f88ba6dfea58683fcfa4bd173fd4325111426764450997bd49ca568b9ff0d5e8979fea10f5979fe9959a1c528777f852c944ad4a4a51d7fc35f23fd668f)
(k 6 10 0xa5202f920ab30b53b89ca4f214154b0d2422c219d36a5136a17c84dce52f142f95e89959851be4508a32849b7caf4908a12427ca6636b38088089ca8df2bd02cc74f34da961a87))))))
(br 94
(br 120
(br 127
(k 6 11 0xad2dc98a7a9f12a27d4213e7956c545095a08b244c72f6392713d17e9e9e52a5687928e94c85426715ac74fc7c4248da64ae2749b24e8f90ea3284d220b2310a51a4282c6c908919ac7d3f01)
(br 99
(k 6 8 0x4a612958f82c8fb2747e0212a91c9d1f1364aa461a9f13f86a3e97848c35e64bd6e222fb25f1f1232d691c9e1a25f092ab118f9e53ead)
(k 7 10 0xad86cfc2b5f64160227a17d5a3b9e61a9f13d4f9227d8554fe9127cfb50890bed5b2f0ad898266aaad0a13a89515530a853e15cb756c4e5e2b4870869e49956a02b7147455f644e0216b54e667986a7e4e0794bab41ec994b834a5d42f30613d83da5de625c5714267a3a7e3ebf)))
(br 124
(br 127
(k 7 11 0x30a7c793f43cce44f88327d132109f1cdfa1649b8aa847ea42aa8899c85190f4728eaabf521113398da4448849522871252628596a7e8e12148c944893f318d92513ea18abec5aa2a42498ce5230d0328b52150ea34863701)
(k 7 12 0x155494fb1314495c4b9553ca84244a3c864b1b0798a83cce5230d08924e56488929950d4f9091ea242fb449423d6369f0aabd6369197adc5088a96b139490d1423ac4e6ebf0ea4884be2a8ba228912b39a8491928afa461af7202202995a85fc44309ea86ce47a8f53ed129152888a0286c8c8a9557acbc484fa225f686c5d3ec7))
(br 128
(br 127
(k 6 10 0x16e891364e91b4c95c93a36928a324672043a864f2513b059089928ca1849a484a424860a07d42cb451a3e84a426509d9192349e43054c9420e24494690cb443a85229f)
(k 7 10 0x2449d0a12253a5f113489054ea7c3d93a4b9e6184972150d2753e08fca50d9ca1421d4254d32b50a1a0888a25531a56e1c47720c894fa764ebf1212b67e8f93e16e9d23690a7c5f9214fc9c1a5214fc7d12484bf0262834ec153e16a7b1114ea429f5fc9c4b5214fc7d32c7))
(br 132
(k 7 10 0x13f1f17e5b93e18e4b9944f9e63ead0bf5693e1febf15ac70792b9152558e9f8fcc48296a12179cdd7e7bbd44f8c718e9f8f8638c74fc7d123fcc7988b73fcc75684fc5c5049f63c7c44d17af9178fbdc3493eff8691b15a2731b97b1c3f96e4865ef77aa442b57e25ead08acbcff2b5b93e256933fc56926972fc7fa7e3e2b4f347c3cc30cad3f17256569e6f715a22a7f799314fbfe1aa1)
(k 7 9 0xfd46d0d0329e53e93a5eb725e3f68e4396e4353e79afc5f892a3f29435222dc0e745434f27b5691f2430d79bdc5f91f31c569e6bf3d8f527463a0c2ddea910fe5f83c8ff1b5b98ead978a289d31e4a47e2afb16e63a4e31c9d8bc1425d3a274915b89d93bd53e99)))))
(br 124
(br 91
(k 7 10 0x4c445e632b4047a92a23b1908f1ce267acc4b280a644350a43849bfd2fb08611cc30a1c45d2f35a16325f8870e69323e5680a8486a320a786c5c4991944bfd0e22421d1250c64f59788929e2621b170c2ff4a83090b19435ee91)
(br 73
(k 6 11 0x8c89186cfc40850cad379792b4792b08195a3e1af72464362e435ee22289474aaa44f597b1c4c50e28427e8f2550252d431d0a143a46321ee43a44a1868224a1ab91bb3a1e02ff)
(k 7 13 0x1171eeff1ee8b9fe2fe56a3a7287047a1d8e21dee7fa4463848a1dee31caf8b8917fa2421dfe7b89cbfd7e45cf73fd230d2464e50e4bd8ef508121d5e21c8f7b831a1d7e2fca3a1c23c878cbddfea106b15df64763210687227375f85f91d2465f194058e115478c78bc65ee23b3123a48886474ae11e6111e917bc640ae878dc05fe99)))
(br 128
(k 6 9 0x50bfc10e3ca464eb71feb31fe4fd1f3fc874484ea1c2328ecd50d43a456e47c3fcf623e3a871194c4919edff0516747cf6475e649d1f7fafd32c7)
(br 132
(k 7 11 0x20633171398c9eac723e10b175798e7b8717fc345391f3fcf7868f54347aa1b3963a4c7f8854a98e45cf73fe1ab70f72fcb7958ff23aa71e68e8f340abcb78b82162eaf3dc3dde6bf3fc7b91d21dfe932568eade1aa116e04b95cbc2b9eeff598ff25e475feb70ff0ae4dcd6818ca3eaf8b84a89597cc4444f6ad12f54ca995ce22a72f25e8f9cd0248c658e99)
(k 7 11 0xf71eeb73fc1ee877facc081475fa935396e1031d3f55e204af2ddff17117579fe3fcf37b87bbcd7e1e6f710eff4984fe3af73fd6f0d11947c8f29d265b8a72fc4754e93408439e6f703ce7e877ba4cb78687ba1d6623256adc7995aaf047a1deeb304bdef1f5688fc5c56c14f322e2b65ef78cb1d3311))))))))
(br 95
(br 96
(br 122
(br 79
(br 99
(k 6 9 0x1112728ea4af727f0b15b85cbc0be51ceb4388a1a1d4a9ab6692aaadaa63ee8ea9828ada2c29275b39ee17271011163dc2ceb1f)
(br 134
(k 7 10 0x48d13067d0e729085733ca791c3c90a86486262a45290b3999bdc8989cb3c9cbcd4f1f262554a713f50eaacf8882c94311548216224e98c4461687102889112c91d34b3e9241441c2c2b4a52169241b3c85aa6a79c89cc2c4eb3df327)
(br 78
(k 6 12 0x2153548423ebe4399e4d64e5152d12148dee97d7498a5f6f243272cd24a49354292193a648284ce0a598887da870590aa428b1342e5e4d4a98786f4d4379c4a0a6a51d0ba29664ef9)
(br 71
(k 7 11 0xad2a48290e1de6a85085348f20ab274c9f27511393a6a49df2cf08998e5e2a5253e64659cf78592f11397a4685cfc56cd497be4c23e59f610f724f0b24e859ef0fa482b67254c3c8589982c9e4a09a8e6724d469b3c9e0353)
(k 7 12 0x106ad0a99f91f19f139aa142c879569133ed1f0b305549213e5427503cd2fa1c3d232cf1f44cae1e4992a496d24f93a90b48cfb47cf353890aa44cd1142d0f28698c9eb653ce497a4e49e16243433ecb387d26a681)))))
(br 103
(k 6 10 0x4e47324e9d087a2c919e687a0445c9e9212342c3cad3ce122d41069ba3d02ad24ea59cc3413cfa4348f5089bc742268122d3250cbc5388f4c88f50c9d6a0164e73f8990d93c7422c6393c3d3af9)
(br 91
(k 7 10 0x24e9d1322271d40442c3d3ab310e45892a843ed2492a4f0112f4390545c853a2420f4aa42c1ed4cd61c60b0f21649d0b0147aa40c6a50e6a110e45a666e13252c3c4cc051e26f1306323c8b93c0410f21475355488f1dc594b28b93c3d3af9054c3e421529cc3c7c9529ccde3a2a6f92927cc745288b53ce64f0d)
(br 82
(k 7 10 0x24679c2449d3721e1629d3779ce4a4aa620a8f9c88f2a69b9ec873ce4242c87a1c5249dce6168326ef386aa43ed0fa9a6e28e9b9ec639188324e96c3c4dd1f39859614dc93a470d1278691348d3b42e6e6343be48290e23a0ea7b9ca3c4de72878589ba1de6c7)
(k 6 10 0x4790120a79c853aa904193947bdc47a1e16b309d4de1e2045713713b5b8785a9862687978a710f44d015aa3c87a029d1214e603379184e50f2f0fa2d51e23d3b2716a50cde16f9)))))
(br 134
(br 80
(br 82
(k 5 9 0x18c870f34a63e52529939ee438338c68521d9e21d4e9f)
(br 79
(k 6 11 0x398da33d5a6514588a825151205da2c45415491d19f45a4821eaf334fc57d0f2709b7b88793d26621ff3319e29e3b7594853a27414a612850439e529989133492724e876781fa2c34a1d4eb5)
(k 7 11 0xf92b43b994b50ce4da1493a4a42a3449cf11dcf932909404426ae404f39fa1e771094fd27ae8d6a9428429dd6a8703bc050f252f3328890348f4ee875a83187f9dd3f4396484cac18cee2a4f614f27398a2a13374fc54c9d0f0112943c3c439093fd0f3bbcd0ab7)))
(br 66
(br 79
(br 143
(k 5 6 0x2135742c849ff292aec1957918671dcf6cf14a4e61ef3)
(br 164
(k 6 8 0x12342c89b3c998c70af571de46ff26657c9fb3e26f71e692a5229e470f2be4e97594865a686543863169b8abf13858f144d9f27)
(k 7 11 0xf342c44d0e53b3c89bdc226662a7055394367a164e4ca2534b15f43d1603270f794a1e112f39589ca533333e4e1059c93967ab494a0a1dc5719c6967a264a2470f16e43c9c571255cd057fa4f3312b15e1e93b3e0248c426468ea530f0798089b788a9ad6f19ca53275387b98ca08894c6536b05787c8e2757)))
(k 7 11 0x21c568f354a74439e6a718e29cc7568871fe79c3c84a733b2ca942055a2b54a13f2ca2c79949425392c95a815393914ef30f646c042d278c74ab8f39fa1f41438f65909dcdd1a53ab552cf21e948f344887a3b492c94a0859650e2022cc9d0f34a2d4e0f141513013cc22663478774fd0e4eccf459112230120b39939419596552b7))
(br 136
(br 147
(k 7 10 0x42c5aa1c2b45390643ce616a50774e89d999497b83c8fd4e50d454cca7918650d26321e169f08f4f9122a4fa2a49f4685927d4a4742c9129f1f2348aa995052c913014eadc294afa772b0b256aa48b348b5275f2102ad2949d1342d4f6af955406d6919a53ecf)
(k 7 10 0x10e9d0539a64685a7c48d0b47a4a53a94204895a8a756882964f34e8f31651352b3c2d4a5859294f89f2ce7713e52a9de615a44a7c2b48b5493e4e9dc2b4b54f840a7d4aa767c7c4e54a09d2cc756e2722b5533367841a944d9533347de619e9f8634a697130f3574c29c905295533308399c7d3ef7))
(br 143
(k 7 10 0x42cff14f3b14e9b9526385498f39858592b492b1dfea50ad2d4658592519434ad4a594a7c4a5393c49baa54a22494a92f7065349492cf012a9dc3993d418733ba9d3ef31522a479a74ad1392a8a734ad50224ea32b492aa44e55a2b552774689aa4af124e3ba34398a74046534a4aad272398d2b54f8f1277393cca90e641a7d4acf)
(k 7 13 0x16a45a9c21e929d11253880a1f494e952b711a5a84092b4a5274c512b55390f3cc594e853ad55a15a2c95552cf0ad518678cf4e6925914963ab51e1cd4e3dc67c9d06a508795d523cd012a4798cb294e89d20a89538f90b54493aa708d2aaa4418f646ab59e2a4b50b224e69808692a61e9d034a256a54834a3d5a0d31d43cad4eb3c19e89228ca0d26333c22bcd5a1e4439a448d9e815aa7e9277)))))
(br 128
(br 99
(k 7 11 0x3cc8887b8f8fb47d0aa910a8f88585acc8ea163e62204d2a9ee3eb50691fc8321d3a22291a1c8597c4ca2d0ab113a4c44acf3496627dc7493892c9e5b0b4287b4ac34a572325a98c2caa8524ca3f9890b47c9e221943ca144950a5aca4478ce2d4f69902d9a4733391e1355a954693d9d63e9f)
(br 124
(k 7 10 0x539953242d5749459ced1a16e4f9953a6910e54839a7d1a1d4b528a349953211d5a96426b2744eae654953a77021d6a5151a54c3c4696b2747809fb3c9e8a654ec4422327a290f26f233fc6793e438e7453a8938e71d127a2c456a42c93c764aa1)
(br 89
(k 7 10 0x264579b90f0b033d1e3e9f1464ed1f55d1a2648d9b9330ea993b9575243ac850eff1357f83491343cef35414155121546954c953a2744e95250cdc42d1da4a6aff3a8a4dac92c2c4ec3c9291da4bfd0ab7)
(br 84
(br 66
(k 7 9 0x24693d9c87a4e5b8abc8d132272767a3c3c59e46c7c47d3e67878c7de643c509cd6e0d682adcaba4ecf47cac3ec4f91b1f11d5ba84e63cc50add3a21d050632a90b35a0ab713e43873468ad414d2cf4782dccf50c743da161ed9e79c7de33f)
(k 7 9 0x348451a53a33d5b250f10cf3ca3d3e24af107747e6b554e834a3ca2c446784d4dcae26ecf3bc7d1a5511a34895a7623050fb9d87d9cc9d88845b3c29ce655cf378a7c1a4ae3ba363e13a39a340e73f8e87f96c73a2a1d4275))
(br 79
(k 7 11 0x4453a495e34709d88a0b53093a725548d1e53c3c55d0a23a857892323a88c9d1ecf09d0b5baca64614e7328af179c7c2dc751ce5a4e4f31e675099858997fc963e11f7fc9c3a9cd432116791a4e0ae8f8783a932b53c4479e285a48891e24c96a429494e964214b24493343d2734a3e5a2141ddfeb51e69d1fe4793a2747578a2416279398aa1e2a33ccd2650f234ab63f35)
(k 5 8 0x56bfc8f9cc47d462dd3228d1f4695b390772dd325891a5691f2864b27))))))
(br 125
(br 86
(k 5 7 0x242242758f878d1c7b94f5324ac788a7c47e42475111ee53c8552cf)
(br 80
(k 7 11 0x1e2f914a92a3aff0ea4ae4a23a879fd6616b1d14a5ac3df2b707521e3ac955216b1d43df2cf12f51d0f0eb11a28399d63a3e48994f295281a652b51e247947399d449d1ea5a48852d66233d533fd31256a49521e3137cd1e4a9f)
(k 7 11 0x90adc0eb1141552cf042ca490c4d050ea42c468a41490c44aa9f042add6663947554850c742c45054fcc454859ce489295fe0f1448894e90f2727d4cacc3fcea2928587aa47fbe56e13a53be42761e1fe78a24eaa9678f910b4928e67c7c97a8e4a5471561e82890cbc98d4ca49534788a253f25)))
(br 80
(k 7 11 0x2165278a7c27d0a0e7293aadc4c56e789453c5533f09d1ee732a56e67833e128f0a997818c7391d5def290424cf4797bc53f2b0754f89f7ba1613f0b9292952c84132f71f90e97a161ef1d43d6e1d4939ee4bccb291295296a49d0b3dcea8f0eaf14f95d1275aa3c92a759e0ea4953e52ca45b8b54943ad153e7303f8c63bb3e4a9d08752892a1ca54fbc68ef9)
(br 86
(k 6 9 0x42c84885c863e1055492790d16223dc1ddfa1d5ee9d109ab9117b91142e4f45a492f25f1105988cfc97d25e29f121888f724f450697ba3e9244552cf)
(k 7 13 0xb323e88a0a21eb7428f128a78c44eaa912115242c468a1d4854144d50b099491f15482a15e29f10b0fa2650ab759834d24279e3454d488c14958abcae0a47e6a854fcc44a52114a42d242226149c854ea5278a253e42c13a893c68e9f105449325265278add665852909f47c2d053c55219e7d28a78c45f325)))))))
(br 88
(br 121
(br 134
(br 143
(k 7 9 0x27c4fce4404954fbc4175373722a9c915294a6a56422d48513e54a0e22f70f1a2a2a106af272789a50a4dc53511b3a7683529153c4aca9b210497890b394aa5c78a4242d3b9c8549aece5144ace5219589ea0c3c5219e9cd3ea7)
(k 7 11 0x21c80c8c5688742cac202571ae4627cc799bfc29e468c89da9e430f041a861ec254d283b3cec41cfe42149828a14152b211494289d2d623199988322a90a12a112abd2328595bdca695a254ba2d4789751761295509094e5211e24e92a5d5e831c24f1292a92722361255d658c9750b37))
(br 128
(k 6 11 0x9184190f2b88d9c474399fb09509310e6a19089527e855498e1ad215ecdc48d8e2761368f0509a9590bfc3c52a3c54526f3f54825672f116a429379fda5115e88d0fd4fde2069a3bc6d246a56431f)
(k 7 11 0x1f4af47c295421e2a58fa7c3c450a5e5e878f77f84c6a72d0e6789faa19b87f9e2a529afd1e29b98c9f8fa544a850cdd023f51f4dc8f94296bdd3a2151f2a49792f7ea55e32b095578b5294afa884392e4d12e710f69520e7614a4ac245286b5acb49692d7ea166e12b4fbf54910b2d26629687117b8af0fb5148c1cc83adcedfec7)))
(br 91
(br 134
(k 7 11 0x29c80d345a94b392b45690f2b501a68b59ca5408b93ab5e221c958a72561f3b8489f1e284ab50f0a995c069a1fe87d4cfb0874a93f272a643df68ea5622c9f18e4f570ff2030f7d89593cee72850b34387f4acb39d92b0f995a430f13e7cc9e9aa1121568859c9134ee3a274808b553a2c2c88580aa42275f318851f48982a7e4f11)
(br 128
(k 5 8 0xa92cca149c5a90a32cdc286262a4854461e2a41968af993a7410ab389a4ef10a94aa5a2cd0aff)
(br 140
(k 7 12 0x892b54ab33f4294b550be482a763f49925693a173b8e82151671166459f443a561e1050c6348bb3b3facc8b5687d0e23ea0b11135524fa0d2634aa153e9d085a48428872628b4aa665a2428b15ab39dbfc2152a10e4ca76958e8954f8854855af1)
(k 7 9 0x4442153f311114f91159ab43f509598a51b4b57ca84284ad849152d48a96a737ccdc50931475f2166a11214590559ab6229d0f927d420fe42acd5af1152a48694c4ad286420878ea1ea17c856a73217f850c451d2b5e2fb))))
(br 86
(br 79
(br 94
(k 6 7 0x5244b9ef09202ff22211f9ca1602c7034ce50a22b213c92384c3490a5655e3e12a80ce64e07da4c4e5ef1)
(k 7 11 0x12f49e9319434425213c65ea1266878556170d93c44808c7849099790d274c785c7c51e121e48580880d5c8ccbd3a23f5708510a9d88c9e1a2ae404cf4712a42841a270d88c9c7dcbde2434fb1f7112ae97c7d8e6308b055255fa484f2c7274f18f878a0345456229921a8c909a1a5e21319031cad279cc36ae31cf121244e9285113a4a7491c362305))
(br 97
(k 5 8 0xa713a42a5490a0213a7890b2713a42bde1a8b116bd)
(br 127
(k 6 8 0x3da54264aa3f5422161a8b11f214fd4bd2eb308386a32106254f73b1064588b3da663e4049dc650ac710d47cfd50d160f30d1e242c052ebd)
(k 7 10 0x50a2c80af50d1fa889053f50a869090958fbf602c70f1459f6424a4bc4fb5e91f3f442c158f2f086a2e4e2149097af11e222e4f0d33897a1486a028fa2d8e24ebd4451f2923c488a92c78ccbd2e12ef110278af41e44b916859c92725de30d222868bd446021559787ec04953494a978fb1cf70b))))
(br 126
(br 128
(k 6 9 0x919869d10a19d2a1475e9ee16f10874257a2f617370671f67b8f87b4dc132b521425a54f71f858594c43388917a953dc7e46c7)
(k 7 11 0x50a7cbd142f91f22857b370f90f9ab8997ba7e629d11d4a842a7c4abe67af118623e97bc53efb12343891a5ef90b32b20c42a3e10a4aa5e5e9f4e87c87cc4d3e21d2b2f788712544a8992553f2f12a5384a8c2f74f89529d5e29e220954ca7e3f236384f92d4cbe49695e254af9188b8fb1dff19))
(br 136
(br 61
(k 7 9 0x3dcf131c8e83dd42734f84bc5ed1d3ea178c4c7c8f9788a5085a7ce2b563c641530b4ee4e49d1f23e85a0e7210a5ad24830c793a1e3a0b532c9c3e88fce4cb4d10a5aaf5054fc3454893c348fa4647e16c74284fa0426c9f09f329313ca1e4f0d08f9c53e3ecae95f1f4cb1d6b01)
(k 7 11 0x12b28a08718e92a178a7c5ac87d4c78cbd3efb1664f93a29a9f7888327d8f192a621d6620a9f28a875497a49d1f48c98ace8fc2d8f011e29590b216a79c8f70f7318639cc2d0606393c2c5153993a1e020f254d145264ef10a74064e47e17394fc342a4f90fa9f8c89721c4b8bd1650e1945920d3f278091978820d6b190654e90a107273ed1f5ac058e99))
(k 6 10 0x131274455424ebe4f1050c75217f9e2fb0874a90f20d5210e954595559842d251f4f8aa9a4549664f9f53a1524f9f454a1414287aea55e2257051e456c5a92b1f7f88fa7cb52561682d558f19))))))
(br 94
(br 128
(br 84
(k 7 9 0xc77ac14949fe42c970d32786a8c4c93a42856c14a1348a17ac9448d27aa92782831cf72718f1f7ac44223272a93521450c94d213b277a88584adc7f8ff4de42222154429a61b3f958ff31c1ed2f3791890885789dcaaa5c25c779bbd63ef3)
(br 76
(br 120
(k 6 8 0x44c154cf8f89aa631f85bf44f8a3cb52113f358fbcc4edfe1ae4e13fb2aaa35c9e161175509f42cc29507f33aaa25c7f22e6a550b1954699aa163f39)
(br 78
(k 6 9 0x7abe45aa5b0b25aa8a7c308f954cd22d69f9084c4cb0ba8c9447d3e0b5a4cde16fd1217f8872161e27d2593adc88a42486163f52d4863ef3)
(k 7 13 0x10b444f310909ac26161a47b42d2e1ed0b57bf4227315ba1447d2306198c2dfa1371f79ad4cb37034ce50a8483d5533d9314fc456a23ecf23f237e81950a695bca443c8fbcd2523e4c61627c6982ce50a21496cd6123e50b47cf35abfc3cd251259889f8fce50a2630b07b48d3e1ee171f7e93147e1247d0b24e8fa17113cd6ac7)))
(br 80
(k 6 10 0x12b090b74ec945b87b09fa1cb7b4cc4f55ac447f85ba253a5a85d63e697883f9ea5acde12f303392e9f30e5225269788449ed0b16e79a16694266efd)
(k 7 10 0x10b1a63e1a64ea304a9a64212a51ce45184aa8e92698fbcc4e96a0d2631ec3fcc734a7d09568cf23e9f19e31d3e31e16670c74f9edfa1fa970857f98eaf10a23e857f93f63a7c4dd36b5085b4a75e6085a5e6efd0d24b884c3499bfd3e852d45a8fd486b24dc30a1c7322327988fd34a756e89))))
(br 120
(br 134
(k 7 12 0x4fc7c4fc9c27e3e1e42caa4a10ca549429f939ec12b3967a164ac9f21633d0b3cce64ea312a2931f0518d745296932724e1064ac9c52cdcf339858834dd86ad10b4e66e2849510b1acf21ad52ad15a5292b3993adc0ac952834fb1e5615a549432b9b8429dc296221ec69294929713a0b3d24f254ced2e83216508d227739564f295095294f21454b9dd5250cde3ef3)
(k 7 11 0x9593e951478fbf46187b27ce24aab430e564bc1ee8f1f4f81335538cbd5b11049cf69f28e50bf6160994aa0c265432b0fd2652a5549885298692fd08725eaa9950a7e5e2841d5429f5b825e9225c9fa9254932574fcbc48552849274bc978508b31193a7e930b121a3a16485499393113e989434997add5b13))
(br 124
(br 134
(k 5 6 0x12349ca90fa24ecf43d42a30b598a225490f22a84cad42b7)
(k 7 11 0x5547d24a1949d98a642d42d6629d4c84ba8f2513a9bcc5fa4445acc50f262505214c6529f5ba2436a1249c57652b74456a4c5fa13efd16a515298793eb739867a8ca2a1eb74ea843fc1c4a1a3c9e4a25e2752f5ba7e262643fc9d50ade1e22692d1c98a4a9d31e22fb18e5187327487aa56e42487c840ae9f89ca4859210b3114f893d252187a7532f5))
(br 132
(k 7 11 0x262951314c8879cd315ba245b8b78793ea116e67a5e509473dd0219e6511f50e82a919e16e7f25d4a8aa866ead137799465b89b9e497a3e4fb1c8156879c8427e43290ad33cf33d91f444f34de1612e8344d292633797a053226f0f26ead0e6f350bd44f90627c9b99f410894fa855a21e95a856e4852320ca0cdc99a469584b98c772832b9ba85e70d)
(br 136
(br 84
(br 134
(k 7 10 0x959e72544c48d3e85b1c3d9454e6162674555c0ae3dced064ce4a9779c7c8583d6668fce53e4955a47d2579bdc9593e07d2169241a7d5a0c29f42ca1518afbdd332aa35c2d6e0a11f4894f9553d55b4920cf727)
(k 7 10 0xa2a247d2b4f723e5093b0b10f3d96e0872de1f455087527c1c54a9d13ec7928a2a04c756bec47cae27cb71eca13a88f95e5224e8fa0c8fc3c61a3ead23ef3408b710f459064f9c53a12747d062867da3e3aa7ce27b0f21e4834fab58ef5))
(k 7 13 0x252fd052e9286a267aa1c812487da267b0e6b744ad451844cf52ca1c895b9e69d044cf64f89fa49ce8a21e30cb79582968e7b2dd3efb13ef594889adcf33d53a0972dd3e514f55689779c844f9e6b5869e43d898bf52524b0f2b65e4947e8af312745684dd1e4ac74f8aacbd0b4ac5a93a9f2b62613927e5243cad3cc9fa99e42b90f3cea60ca9f94ad42c9e642d061c44ba0c328b2874fa75ea99))
(k 7 10 0x494ad42c9784e98e7fa7c7fc3e4a4bc1cdfe63c955afb1ee928892856e24b414148924aa1798a0913acc5419e792a851284eb45414504693e8eb2556c349789d4f82bc3c2ba7d4628f4318e9f1ee22e6ec31029b98f2f56897c150d44c9ac3d6e12e63cbc15d024e8571de6f0f0779bc35e6f5))))))
(br 124
(br 136
(br 128
(k 6 10 0x4c6262169963cfc1329cbd64695c3c5089906f988c333ecf454081bcca35a6444942b74e8b730ccf026d6e8a2a499a99bc9b478c3112b70decf86898a658f27)
(k 7 12 0x41c4c9594597a621099799f612621ceab4589a84184aea4e75135134791329d024ac4396e93a5b0f44c644ec16747a6693238784c934275454fc4c63a0e5e04cd24833594e811429d10f27c9a4090689a3cc793bd4959ee2245ba9d2b14253c74409429f09f8598667a0e4f0d))
(br 126
(k 5 6 0x113310a58a89d4de3a2dc9f98a843fd2b4493726235cbc7bbfd4319)
(br 91
(k 6 10 0x139262992332d10f10f0b3bc048090b21f014cbd43d8e61cd1e0ef1d0639592b27e638ecbd0e0f64790f1d4ac47887a3a6343cbec21fe8723d3213247a7c1cd1e4393284c3e9aa1)
(k 7 11 0x1031915f311274250ba4a6224e4aa3e3220493a3e26a10950d71d27c834388a984ce20cae252479854226f0b42662f526219e958c95e226cf5084c99e8ec9dea0cfab94e93c3443d2357c040c3358ae6794e818790b43440a1acf93bd672a3))))
(br 128
(br 84
(br 136
(k 7 11 0x4fe1e31c42cf32aa7c39b3cc38f8a147c5b9cc1346b4384d2aa3c4fb1c618b5abe87156170d93d145163e11ecf31e7e9384350f2713f47b3d422049fa4e8f38c7421c399021551e9f11e94ade7e47d8ef5)
(k 7 10 0x30c47b3c93a8cb719e5192b49d294356f3b1461cd6e24e91b3c4364eb720886bfc86a570f84a14132554f89f0e68f1ed9e1dd8619e5510286a52c351c7c10e99252b79f98ef51234ae124fd378e93726caba1e1a26e0491759e879fc75422473f7a89fa8e570734f89f9ca9e3ef3))
(br 76
(k 7 10 0xa9a4610f2954dfa20622798fb49c772147e8559cc7e6a9f1474f8a9c44fd23e292877ecde164641d55e3bc7dfeb31fe4f91f8582bcb28fc8c9b8778fc2dfa28f271371f11d8fc8c2cf3128b1f40c2e222bc8886157a3de6c7)
(k 7 10 0x23440a3c7b21aa33f451c44f30a33cc28e4f1186b0c216770859de4f1186adc8e9665153147461c7c3c90a21d9e0ee89292816187521ccf4a53f27868526ae9f7e88723a4dd2b84c34958879fa7de6a1)))
(br 84
(br 136
(br 134
(k 6 8 0x858c791d24a72568ec4c15a79a7d4f1f0f38f829506f3999330be348eaa18ebdc1853e42d120b753c7447a7d422926130c3591242e2652d4eb733d5b27)
(k 7 12 0x11f494fa842dd1ead18e5161e1458793e8ed25421cc8f31d5afb1ee53852cfcf327ef70f338d4d1e256aa94269047e1f3f4ace2a594882a169f266f322441820cd35117d3ead63c6421e5e2dc9f0d64652f47d492b94e8118647ca14f9e7290b7134419e64f9c69289a3e7e11e20c5f56897a4f433ed1f38a7d8ef5))
(br 140
(k 7 11 0xb73cc34ab44c96e7995b3b15b1f16e11f377986956bd4798b73cce60f54ccbc9d8a5a49eab73cd1e7f841932ad00d68f52cbdeaf3639c47a8539dc8914e97bd54647c8918ef57989f27679b0c9d90a30e3f0908f95ca74f9a418e8317ca727e9795d3e4dd86f556a041d47ba1a7fa6ec311ecf56853a7c7b90f2b79847cac34c356ea1)
(k 5 7 0x256b7254ad0b73ce56a13d44ad6e3d5e6112f3186798a767ab502256b713767bcd430d)))
(br 80
(br 134
(k 7 10 0x11d5393e4a92726ead0d23c90b0f4ae9ab710e2fa6e33d4e2043d90ec34a8215ef490c29529d3ef30879dd2b27c87d356e4cd2324699a6e6326f2b12b67a7de70914e2162644ca78f85b98667c74f323e526669f7b91d4ac8b16e7704d8594e2930b89a7e4f11)
(k 6 10 0xa53fc7e88121f4988a1c4be32206229f0a708123d3f497d897b3e1233c98adc79b0cb31ee3dde63cccf21e9399e7bd4d1e2dcf73f4f394a7e332b))
(k 7 9 0x131079cdd03193d49889ba06333512f98891a5e9d9c4818ccac524e2205314492f3ce2ac709d8c9ea2748fa49020e256c64f50ad8c9137aa043d65e3d53e54e174959838955134419e68908f2a8d2ada4c658f11))))))))
(br 122
(br 96
(br 83
(br 99
(br 123
(k 4 6 0x9ccac8eaac0eb398fa7c8fb0c08f9ccde3b0b)
(br 130
(k 6 8 0x95a3646d693c8c342c4993e07a7961c6e7230c106369f54cfc4c61a90847a4c45aae9f24286b3c499214359e55d3e799c8750838d9e647a7d5327)
(k 7 10 0x13f47c9fa3e930eac33cc49df2cf111436564e53f8591115285a1b398f8679f30d14a47d560fd3e79c2e4e2d2852a43ed0286ce6364ac61c7c79a4e8fc4447d5679c3424e3f0ba59e48d9418f93e4fd1b15f3c83cce51f1f619270f31f559372221e6731f12b88c9d9e19f3749de721)))
(br 103
(br 124
(k 6 8 0x216570d4841e67a25a90a06730f13d28455d026b8792b888a110295a8e1b270e64250f4fd0a13d2b21e95a04338ab47a7e4f13)
(k 7 10 0x84cdd1f20a1e48979a232723e4147952ce48291324e9ca13054793a0f323d12273233cc1449d1f139a91f23e2ae1f3911141513479e72790a7c4593f26288c9d3e49d210ad27e7e27e4f114489fc8c48d1d9fc4d0f10f4751644d3f27a4879cac51c7c48d3f13848416a7270a3a08f31f1072b12b47cf247d1277105348833c941415128b25627a798f8ad867448d30593a7e730d))
(br 123
(k 7 11 0x1f69591d29f3985a4c5692747e722a73987a3aab052d0672c327243c87d4d1d559867708ec4d0f132a6cad6e47d56b32464e61615b0d10656a3d2621a4ec3c4e91f1d5b93713f90a748fc3586a9089cd63e5155322735938aba0447e2298a7491a16a9a3e7e23c266120412651f392635782d4e564844e6bf1f105515315262242d539cc9c82cae1a9f)
(br 135
(br 84
(k 7 10 0x8f27421d86aca8c2884090b27d1e85438498a151850cfd0e15cf31b3acf44d48f4f8f95bc4c6196e27c8db0cb73a8a11867d1429d438794c82746d86944a123e40a1a7979c84899024d5114853a478f30c356ce61b05)
(br 156
(k 7 10 0x11eb711e3eaac5b889558932ac872dd163cca0a3aab30d030d10e498995b95621c932dcab4585291e871e43ec845aa8d02f908dbce1a23d0d438479e74114a65132558a5799e64205ba983c9335395a3c8d95f95c360a9f11b2a68f4f84c90a6520a8f5b84cc1556b3)
(k 6 9 0x4450511e84cd42dcab449054c92b2373584acc43a270d03bcdd2b8d89fa1cbf92bab9e44ad0e8f9e8b789be411e895596e525e68693543479c853e27c3caad1328c95c444294689d35f327)))
(k 7 11 0x13922c24d5395a3a12242cfcee23d16f9101142759f886cfc88a0a86d54de47aa422ca1898a92660a9f22627cab5983cc2cf31013c946932224d6269f2aa3ca6a4467ec3548932ac9f09f559e6891264faa413ef342c2ce8155d2cf23ccc351ce461a4630e7709868a92028da1b6513986d043c939a0aac49c46cf33955a7c4e53e4447954b0c5493e1534588a1a52bce431f)))))
(br 89
(br 91
(k 7 11 0x10b13a28c8f2ac3291e55a445591e999c93d26a86c147ca8f134288722435c3443912ab23c82a75530f0872667e929214961e21b5395884cac3f93e4791d54c8626f704490a9f8d81cd2242c6c8f1f29d2f847a8a63c450b0d647c3e922a54b42d0f19254c164a050a7cc93981953e7323c47b250a32553450a9214c651e1221c7d29aa2a147f7cc6e272f)
(k 7 13 0x4d52544d2f10247a1c89a0a135a3c14ee51c7f42d0e8515b97840a8d051fcee49483204aba392f42d4743ce46491325e494ae994788f21a89c2d0e4250542c3a8819c88f42864c4c88cbd0b39d1488a429d1129cc342150239840934534998784d194ea8fa4891272a4a0495a3a852fd4d3e23b3343c8787f21c8f85c951f1093f892a43474cd3e47c4d56f7156c7))
(br 77
(br 99
(k 7 10 0x25617b212a70593a3e9f0b48ca3cc864e59d478faac4389f4ad1f5e84994a5123e24e6ebd15252a1e124948709cc6ce292a4e0b2f26e0f24164a0f3398eccd2f21a4be132b7b8ad25e524f252d6990a57111f290c35059384794b210a584cbc90a1a809e63ecf)
(br 103
(br 94
(k 6 11 0x12742493c3c419921fd5a3dc82c9d1f44ce7451274e61e5aca0843994a147e5ea5848a0c8c278ee7b89cdc87a26889137ca747b8e64dd2b24251c7e722274920b393e64f0d)
(k 7 11 0x9ba4ea510544c9aa9243ea67940844e4e79478a9c854a28e7ba4f131023cc85569f052ce61e799130f32720a3ca56f75689ba95162730f20a899eead3b890a57391573cc7c528a590939828a4c46272724e9594929686f74fc344349d9383cc9d56f9))
(k 7 11 0x11f10a264ab3ccf227224d5367829dc227353e5212b8992270540889cd52155d1c4151e2650515a81a291f0af13558a6c4d2115b9cc161b271234bc97892c8cf3b3d0c978f3a1a1b5b2b83090b673f8ab0ef131561862767a3a1c4149920a4ccbc4e90f9ba1a4be56870a39de1eab54887a3eab12b8790f3fc8c21e572f5e882c849596a2857b4512189aac8fc353ef7)))
(br 86
(br 99
(k 7 9 0x18682cfd1f1072f2ac618848d305798793dd2f8f8496a693c143c9ee28f1b82a0df69f2128289bb261621285cbca48eaf7257054f8288f33922284cbd05619274e4a08f4a1a5684cbc88a1a7924f0507b86a1288bdd9e8f)
(br 103
(k 7 11 0x1ee9322641a8c93a6e4adee89a3c44d5641495bdd2677102939ee1ccf74be6e51af420a435ee81274ee243271de3e3dc9a9214d5493264e5f21a428e67789911495214e54710d98a4243672f77d88fd5c86a024ae0a0f3493262727222869f64850d107099591d48d3589bdd1e9f)
(k 7 13 0x9ca3c41d1c0899c952a31e64e556792a92b20b350573caa448d4682ce4d2771059590547c80c4e6a8690d20a8f2ac9d152a123e2b9e643271056195624cab5e81dd52932ad1e0fb40a1a3a90d5e84843984d0f25f40ce6a72b8289ac4d56770f2187433993a86a0c508649a49a949869e475a689aaa691d0c91aa72b8291355a3d3ef7)))
(br 91
(k 7 10 0x1111267cc34cf0d68490b0f1f22a433e56f943843cc935be65e2a49599e43d0135c9e4224242aa5ee8f04f66f2d7c89d23c47aa64217d1b25e7ba3e22222a926e93be61afb03fc6cc649c4c9ce4244439c241ec9fa3909a0c857a12f8dc448e86b97caca3c8552222a94261a28f1b23c85a8e9d08f979fc80a1e1cc8ea765e12f879938342d1e6b085868774e9560db270c68547b3df313)
(k 7 10 0x1dc90a270d2ac44cee9392b42d0e8f1562ac95a3a87c348f54889a1d7a42490a3c89aac41855c45418995284c353ef714b0ab4fc9e4222688a757a2868f4450f21efb1274e9274792755c4df22626122685021623134fc9c44cc244d0b0926e9582169b1393be61acf))))))
(br 100
(br 89
(br 91
(k 7 11 0x42c424a2227094545688b23c8da1d53513087cc4d291294292a89c6d424643fab71b2370b151426371348cbc21492aa6022547ca1280a1443aa421e729292a89a46362549128f1355889984429530112a9147c3c42450c56a61534a5f71942428531a9c565e858186928f8784b6c28f2aca7ca626f7)
(k 7 11 0x12f11e28e370b14697a364791f12a51c2c7ca024c88156d1c82840d4d46774f84bd3b4c94718cab4ed0b1b23d0f0f097256165592f42d1e4bcab56b1c8788f85846515a98819ca7cab5684082fa8e5220494932612451e9f0a4ca5463ed6b47a1e5ef7))
(br 86
(br 99
(k 7 11 0x408958fc2c959f7050fb4ae0a1053dd1e811534edf7518c88fd2d0580aa49d93147e162328ea5602236fb030a7ccf9ccae0ab52723eea223d1f10acf98a5e23c9588f97d444ee8620c8f97cc5ef15042d1f197b8466864566e8f9788f079a3e6f2f8d83cccf4191f2f13ef79593b534f706119e8faecbe3f09)
(br 84
(k 6 8 0x23c829dc899138095c23cee226814063e217132a32f9babc7d9274bc35cdc4bcd71b898a120a89c051eb70fb4093b414b086917d3e812851ef7)
(k 7 11 0x3dc47adc2a7394296a4c49ca14428f2b547b3c23c4ac7cfb4094325e43e37138491321f0522a41612f705f7b879678829dc3bb3c1e4a33bbdea68125e3de461e59e13282c3ccf22a84bdea68f08f5bc6e569f12f3de6e8d9533c87ba5e8dc4c67d4c7b93e1856e26ca367cae12bd)))
(br 80
(k 7 12 0xf7061a151e07f8d87f0be25b3e5221cc347a162a12242a3e129519e28c43a5e8f57806b87a168547cb43ec438e655c4c1ae2697a3d0b1513711ba699f2f4786b33e27095bbe41cc519e644d6e6d8a84c9e6cf039cae26b784af423cf3579ee3ec4a51b3093f1ccd71324a27e46e56954992b10e94cbcf735a3d6ea9)
(k 6 12 0x42c6cf33e48dad440532bd12f4c840a02479e67d0ae3ccee85548a30ba51c3d7a28df2af05191f44d2f4dd33091e64a546915eb3c54882a3e9f0f95acbc8faae36c7))))
(br 94
(br 80
(br 91
(k 7 11 0x101444f933d0f09925ea988a521534513f157c8af97c7f27d0f13acf909474dd292232b12b39cbe131325e43c4ae5217d3b2f8892f33c3293b0f7cbec89a4a9492b8487cc8495c261e1f315237214243fa765eb3)
(k 7 12 0x84ab5113cc0c2b52a6224f6120ee732a6431b0f390aac7c9e70d15a2644de5ead8485f43c971662ac7b8f90b899fc0f67da3e89ca4e62d43daa61a0f71355a7e22f724221e89a8df222641a64ad07709797642979bbce124244893e9f94b2429745657291275ac34618948f31f10e4bbed133d8f951a7622cf))
(br 89
(k 7 10 0x25e9920284c2c42c9f4889f5690b09096a618d9114853a9f4cc3c4bd2e5690b0730e6244ee9d88a7d32f721e8091512f82c244461e80a753212989a570911b7c90546e132f055ce6020b3397c91384c3d22b7)
(br 86
(k 7 13 0x2369111347d5e46d3e7914119e4ad8f059cc0413e57931679e53221aaea3eaf0ab4352ef72dc95889d04799bb3c8da5e106cf958a6a72795063ec748c2490a2286911082c450107951caf213bc6c49e430d11f88bdd3e147909e444c869e622204409e6431f57843642fb24e979094354582c4d6e0d6af1214465e9720aaaa6c4bca3a5f0541a7d8ea9)
(k 7 11 0x4053a5aa241569f8799e49d1f4bd8e7ba4448dee31e5e21cf7879234bc4bd8e6b8faa42455e25ea97b813980c9d1f9493a9167a8c4fa6e4dd9e26ecf809212bd52f30a3d0cfb222196436747e364bcf327c54cae0619c9531b3ba6f0f57847e529f7b91504fcbcf332c2428a459e99))))
(br 124
(br 91
(k 7 10 0x10f33c50d2b808a1a9b0f262a6c9d2a0d69597a3c9792f43d2a4351d43e6efb25ea3a162530143c3985947cbcd621c4e9ec95947949dc48a3d9f130a9152a18788929aa1098d364e914a850c9c43c3d464a53729a2249188c9e26a7)
(k 7 11 0x4c9374b50a888b39c84ca8446c8f43ace5e0ae9928e21e5e51c43cbd2225b474bd32b312f15943cb63649a853e2a5390912850e89a144ed1f11102888a98da8d4f0f0b397b1c958878988123d324ac51d06fb10e97a8e06147a7e4f1388854d0d87a044ad4610223d3f2789c454ecf))
(br 84
(br 99
(k 7 10 0x2b42dc9f569e67116e79a5e3ccb7948ad3ccb734a44539e60be9f56a044f96e7991f13e47cbd5b0904f90b47cf459895a7d1f058d96e26e4fa9de7011561e4851ee8f8ae714f8b71ee82a7d5a5988f1ee11f2b82a7d4f11)
(br 91
(k 7 10 0xe72b21288c34132918c92f3dc97c4e2241485c4e028f23680a229485f1ce560d71924f1127e4fca61a4dc899138891d80cfc359272b47a848791143e36949532033b20af34791b4a4509a421c8ca73058da530125210ea11ae3644d1f119f84394248c642b491a591d7bc461aa7)
(k 7 12 0x4044bc9b1122249a848691e3b92623288a03674bc4ae2280c14aead10151a3623c34a8e2228b01435e6202a323221687416031b07da3e95c6d4647c44f387888a3c82ab4f34fa9c54d234f88113e528b3408914ca3e5e1022a32b47cbe122ac9489da1683244ad0be5094e9f47cfc5393b42d1e49c4155b334fc3622f7)))
(br 128
(k 7 10 0x3ccc32364751e87adc23d5a2049f94993a3de623e72cf0b73cd4e54cf333d1e23e7723c47a6d3210e4cc3c79b3d429f0a34f90b2ac21511489394ca7e1eb311f46cf32ccad4082ce0b19ae855c6cb73cd2a2accf15661c6c6790f1114ef32dd12c7)
(br 132
(k 7 10 0x4bc85a5ef713227c4fc3d4e166478994fcbdee14ea121e2451e955b8979e62231547a859f2b0ad2dca0a7a8527b39878b77b827e1f1b3cc2832b87adc4dde6cf50c349792f95a1a1e91f08f95cbce6c7)
(k 7 11 0x870a78da7c3cd3f4bd0f0992c9e68f5b8a6a049913a3b91eb73cd9e16f2f3dc4be2b2925f1b4fcac4f99e21e361264fa9d0f26e29e2acf7990f21ea31152161e4754d93a54f75bc343b91e23d3606141a930f10e5753e23c9fa4bdd661138c92653c6d290f74393eb31065395d216262269f0eecf19e4993ea78f89f226b709f89b3e4e11e8724cc32dc89b3c99a3e44e525a64e9f7bc354311))))))))
(br 125
(br 86
(br 100
(br 99
(br 143
(k 6 9 0x1ed1b26c4593f170959ca4a2c495ae84ace44ac6c2347b27cf32590bfc808fd4967a22b314052a1ec3da6c3da7c8f90b3c4853a4f9014f440515afc851ec3)
(k 7 9 0x1e4b1414951868f0574d91d47b3c2cdfe678679ec7f1217f91d4859e775b9211a482b0ccf47cec22b31137217f9150858da2a90a6d9e12a82c6c98c543e92a448cf41c853ebd2320d6cf8d88e9e50513b9c835aa6364ec3dcfe4b217f91d4544ed864051567c866e2a69b27d3720e2eaf))
(br 91
(k 7 12 0x47a02a909d23c47c05535713a47cec5050154abc12a54a4e3633c7f27d3a5053128482c051f2b2c2588a8a763215eb507f27e36255fe57a1493a76620ff3b24c49abde317116548f14a854a3c47a4c3f9521fd3a2a49e3c8ff3c52a779d89d11ea95088b9dc499254151ea957c849089313e792a480a62858d83c917217f91545c459264ac85e2bd)
(br 103
(k 7 12 0x6713790a0a4a9dc8aa3a8c854cdc9590bdc25481338ef1709d484ee0813d9018e88f9592547e42775491f12a2bd5e2e2147324a24b314050a575ea6c418930d717202909254853a1ed0277549154c5011261dd53215eabc3d9214e8bda391b1068993b1f8b890a0ca12f5ee9f)
(k 7 12 0x9330c2148caa41a492a9a778f943217fa3c243057b921092a9b2790bfcf745d421fe631fe7ba642b8e289898cbd3a0cf39495fe4bc51a5f2578c5e3e4c52124c15e2f1b08bb06624943ca243c95e42ff22a484ae8bbc57a9f09297a2772590bfcee1217f9dc1325790acc455217f92f49af66e20c3c4bd9295c4963e9f0d62f4a91ae4a2a48d8ce810d6f141a4e2eaf))))
(br 96
(br 103
(br 84
(k 6 9 0x20492905495213b9ec90869829218ea4c929ee4851f24b1163888ccc89a427bc74ee9f089c0492c866e485117b9254158e8f20244e4a47d2b88834cad258288124c6990889a148f24e3aa7)
(k 7 10 0x5744451f39c844048fa774b90b1c3f6629093ebd1116388bcc50218e834c57a4c5371cc9ba161a27cc7909e45e98e5762e3dd134161a434bd31e0228a9f2f42c8a728b173dd0b0d20253a4ac78882849f4513e6386753d2e42891364989b20aa71264d9114ed4f0d408f745c204838ba423dd1786c4490c7d3e43486a433b0a590c7c1a51e4f8ea8087923695c152153c458f39))
(br 79
(br 94
(k 5 10 0x92a144290d13d4c4ae8fc5c8fa8e8bb1d067924a485253a92724b173dd26a924aa2a62214d289)
(k 7 13 0x9c953213fcf7101939217bc144c5213482067aaace434cc54e1a64b171fe7b92510d41925b9cc492bc62ea1202909254e49cc04495ff213a9312c29ece42868b2127e1527928e7252e425c5e3258bc7c8787541521435ee18c92a42750b234953053dc3ac7d8e12b86953552b2a2cf5311559c8a5958795ac2a94b1b9ea62a725e0e647d4742d16631307ba0a51cfd2f52ed2242c7ac9e23c46954c962f11))
(k 7 10 0xc3186812cc49849e0b0d23e9d854a4e4f217fa3c4e61a23d5210d9c8a378a2c9ea623c68a20b3f9ca0434a3aa98b877093879114fd218faa586a709b8f8792c4fe1254dce4b126290936bd7f93f47c3c91f909392772782a3d86c7)))
(br 88
(k 7 11 0x4be427fa5c1fd2aa711b3fc4bdfe799091778a7c445e23fd119087fa15118684e9ec3fa4c3fe3278a152a0e28b0d23c5194e4699d921274f122f0d889fd664bd1729c3f90aa121e9790d274f18bc453eb70fe8f91f0e2444fe8b3d87f47d860a58ba03115b883455210789ec9a266371f08bc7d3b9ca14bd7f91b10529e8e8f88329e2f111fa264891e64278af53ec7)
(br 94
(br 120
(k 7 9 0x31c45c8bc7cf6af1fe4865eb7115a3a664452f8f88fa0cea23697a0cae9f16e485fe47c8babcf6242af242b7979214548a92b31111a2a2a574fa648d917868226b797d1622071498eb459081ac939babc49a7e2aa9)
(k 7 11 0xc727c63adc22ac73d8e6455053bb3ca290f9aa0b1b4bc67a2e868318d6972dc879ddfe1537f89967a5c3fe4e8b9ee9f398b715e2459e7b30c448fa9f63c9433cb728a8aa7cf20c792c8413e6520ac7aabf43d91b31d3f154c8af0f74f92e731ee4852567c344f8c327d062464ac754c449a8ff33e0a12144932cf0954cb1dfa4f53519f25484639fe27f2167c155301))
(br 128
(k 7 10 0x892a4af30c4995eff10f47c415ff2723ea7548ff49ca3c7d329f13e8789f1fea99a93b1e44e61e4ee4e89222a986adc47c888958fa653e2bd6e47d86c7093216364f88d8959ca261a46d1f13e538ee47cac8fcd51d5491d15d4e636af27e30e57110f60f7394ac7d8ecf)
(k 7 10 0x1275911e5b98e9916e639a44be3e9d9c44f99e6189f29cd28114e4ed6e29c9da3d9e910ee7b87ba7cb733e5633e1a33cb78ba8423d3e15f174089f13f89b3c4f86967bde1a2271731d323dc89c5c226774fb3cb710545d3e67a9c7b8a76796e8f16e4f87ba7d0645ccf53b1d5311))))))
(br 80
(br 96
(br 91
(br 66
(k 6 9 0x3dc7b96654cac474a5a4a221fe9f989e31706b4965e28a650654fc96264b5290ba4fd14f10c68f9ebe44f88eb3c3e52935c3e7a22f1d43e2652487ca5ef0d)
(k 7 13 0x8d21b4b08f7c97a29d3f2722680bc4479e2484b3242a9808694749f22e45d3e97a3b5d1ac4853ec3a49d454827d414bd7b2711ea93c4b243cf711ea913ef1b092f33c9f0f7678fe9d23a4fbc44fc36972514b9491e4c5498b8692451113f314057a4051d23a93d2427e97298688f0ca7b226a59ddf2b50fe1ad1e5e82da3d3ea5))
(br 103
(k 7 10 0xea5a97c3f86527a6c86936549e29f14b2150d4f91e435177899c3c68a92889c95524f5135a9dc479211372913b255e88f11f25548bd2a45a8a5ae95242a7e1af729627d0d09f89be50a0eb3d788851d552a7)
(br 79
(k 7 11 0x46cff0ca1ddff471864be52868791124da3f217fc9c51e3689a4244d2187a9c1d4a54964221a8dcf424d6b3109b3d93151cce3c65f490ef253c81ec528e667948a3c95e31f14a7f8982d9953d14a4f5213993d52e1a14b611e5e26714a1cd0a90c6d4f1724225eb34862222353478852568bad4889175391789cf41ccea105454288523d6b4928e4fd4b51e2f2594888af52913188c5e1af7)
(k 5 7 0x10d0651d4a593c8423d2661bdc54a1a43e2e3e43aaa586a7))))
(br 100
(br 91
(k 7 11 0x9399493a5492a44939455e88cdd54d4a8899218bd2c3b91f2792a74514ca13e4893b4b92bf42524bd1b908cf25e8f3fcb2a9f1b8cdd52a0f6358ee4aa3cb092645c8799f2b439214ad1e3ba764aa90778e88f8c8a344c7724a8092b948eea9a28b3293177ea144f8ee4a48f9592ba689f256f77e87fd253b2367f9a63208f42cac42a7cbd46e620cf4ed2c98a164b15)
(k 6 9 0xa94845193a42953451224e95246454d150a45c3fd0f198ac6c518a922a855991e2f4a94f99e23c4550eb327c13a42a1d1ea957c944957a5882153f175784bd0e08128b4994a153eb32f5eefd))
(br 94
(br 91
(k 7 10 0x4544ec94a38913d85acae5e4bcf74f949494929de1f1125e6790d4bccf3fd224342cd2144926ff4f8b52753d22b0d87be42373d435222547524d3ef107fa743ba452a9291144c46d29679f28710e28e949de261ec9f9ea456b01)
(k 7 10 0x4889287b30e932987c4458880962495f34751bfc8889124b011e280a65fe9728e525251e31f23678d1e2e0f25a9950d7b83fe4b211fe22f318dc54f1262263018da22b54c9290ea49bc4f77ea7c1dc8725d3a274790794fbc48793ea9a293127cf78a84393f452024fcc4915a82952f211f31513eb53c532cf))
(br 90
(br 136
(br 134
(k 5 8 0x202479528712b2b30143a144fa571713f52d1322f312a7334f867cce3af7)
(k 7 11 0x97adc2163647b3c10f2f29240bdd3eb314e7b85153d9fa1c4f68a8113e8e93d48a3d9e5baa447854e332d10e5bcbe1e44d2f0c614f3f89a5f1b0795ba7489854a1cb797a3d9ef913a27ea79482059e832ba9128e5767e44e8a9f9884fca47310653a04a99e810345978529ec7ba5e6994c3c47ca714a659493119c589ed2f40a7e9317))
(br 128
(k 7 12 0x4799f1d43c3b90e4c88f23aff42be4949272a4e249c4f90f4542c3428f0f04aca68f1f4f88f0f24a90a4c9629f0a2be6530f5b87721c49e5a21e8af97f8712642444790f1d9eaa4959f2538f95793e1593bbe4accad0e8567c6cfd)
(br 124
(k 7 11 0x2bc27ccf33896c3c7fc643fe32516c31d43a6449898c5cc357898c5d3e1dc49a1ca2cc5fe53427d0f61264aca628567c6c4a62e4bd2d8792b08f429330f2574d8a90f33c89a3c23ec32f8e91d12f93c5c4bd2723d3f139892743d2f21f1b22e67a5e4be1e9d252a6a1e4ac9f97a3c2f92aff8c8959294ad3787a161ab7)
(k 7 11 0x57895cc4814f859abd464ad1e21b0f12f67cae36095a7ea623ca9a7e5ef714e5787b8fd2f27a1ee7e95a5e814fc5dfa4bc4be36a91ee8799e2751b038974b248a3e5e951265392a164914e9ff1724e9584793f278e91d87a364ac429630fa6c356f19))))
(k 7 11 0x7ea5443d4ef904ea1b0f319e2484f15289b8c70f8a842a1c80a2a1954a7f5989ebe47fc647fc048c88cc55f21fc9d90c3c8d8858687f4ecac7fa364e91d7883fa74f17e9652a29445e5a851f28bc54535178ac34ff22e5364e97bc53eb7)))))
(br 89
(br 91
(br 94
(k 6 10 0xff3c452e4a429e2f912b9793e12325255f2788214eeff80a644889d0ca9f42b044f87d4c9224ab242149d09596a45f224592242ff808852743de9613cf742a7d8289)
(br 100
(k 6 9 0x99090a0b393eaa42a51a24aa908f549e29534cec329e263832a3287146777f91e1e27fa8c8caa42c47fcc67278a5676202992a44fac418eb19c91778a569285)
(br 96
(k 7 11 0x40432c34435472508d274d22347580851ce4fa1472544cb47fa1e43e2627c32a770f12540676ff5181392a51b019dbfe0a77091328a59d43a9a51210d32ce49791ea93ec44889178287bc451345d0598905292f792889c3e0211743d4d5249da2f39baac44e5ff0511e0cb294e4894fbde1a85)
(k 7 11 0x22b310f19cc341fe5e7fa1f1921f01262194a51e24e922958c87fa560221e8b07d808913c52a7f2dcb48690d99898a729114a4490d274fa9f8b8295058ca765e2761f1113e788f122278a267a2447fa7e623c42547117c821bc6344915414cb3986853cfe979fe9121a979fe1ff2d0cb398ba7c8d94a89c3e32236ff11b9c8ff96c3e0285))))
(br 127
(br 96
(k 5 8 0x20ac911f808a39290528cee52423e6522547258ba7c929014959282962c7)
(k 7 12 0x21c4a9199788925546f923e244638f943a66370110ab11f225c87808f12c446d25a3be5462373122a909232525a908829dc429e28725e37014caf420292a336b18d0e4dc2a455df28592a1d1e21447d3b4693f21414950af2b98e2bc2b8c6bd43c6c465494850f2f4c8448952244495d3f172764493b929dc4041c4654297b25a3a1d46c9))
(br 79
(br 96
(k 6 10 0x1254068e53c3c5e898c444be230511197c951206723c859499488a261af71297b88d24546122752f4850613c4ca8290b311e3254487b962851eebd1ee5397a3dcb128e926517a46d0a92a261b17)
(k 7 11 0x45c524caf728e2562ef911ba38998fc0445de224b177c88528d624bc51df280c6cfd4484462f3128e276232540532bd0115a4ca5468dd1e1e20a8ccbc54e32fd7b8a49218fa362f45747e4a990b5215390c248c96528d8950892563f2578a8c08f95d02b5162858c8bd1e31f92bf62ec9))
(k 6 9 0x992c47eb242f4b188c3c5e96224b5b64844a9311232c908988af5ef2f1f231caf4c842c448cbf5623dc78abd7a1fa8711b42b1c44d2521d3251abd921321fc8290a6f58b1c495464488558a9d8317))))
(br 96
(br 134
(br 103
(k 6 13 0x19440ad443d0224c8122e87a369f1390b245d5d1b4993f1d3ca1413f393ca9452c849ba7e88c4c80a7230c93959314e62f05)
(k 7 10 0x23d0f27c0b305888b19d92723a9ccedee29494a149c95242cee1ec313e11295a4ebe9d824e4e95a7dee2d4a6a14429dd291873b87adc4289b528a921e7722d6e122146891627ccf6733f2362d5030f49931294890b1b0a7b491362967a296564c539052dae733d2732b3285ba368544c453f17))
(br 128
(k 7 10 0x43d5216a4f50b0f7cadc0eb1f549270eb1f63b0c46c3c9331d4a505938b505b24cde751524a6920cb477ca161e51e3e9f0853c48dc15214f83acf5134841a67f055484150b1b07530e3b372431f638549d48ea1e8548442c4df2cf)
(br 68
(k 7 11 0x33c43d6e4150f61888a15051d43ac959ea9067c86261453ac845264b298789915351e1e7b9d42aa5690b3e2246c47a373f3dd2782a7c54c94b0ccf88b1c20487c6c788aea3498409053499c90c6d9e1a56e48446cde5bcc56249d393c43298e78a1442926b712192894a22859ec6d3f17)
(k 7 11 0x5b9214c88558c5c11d549f3174991711ea93e56e484c70eaa93e59e31ca9618f91476792930d478791313af71e62f4928e8bc7d3e117a49179cadccf19e61b1c23d6e67986a904f5273f8b91367be4fb25))))
(br 90
(br 91
(k 6 9 0x27d0d0858788b21e7786a2411643c661a11645e230d4fac446c8f8c8710b635a3c9ca36cf126358ef0f8088f045a7e2f0d88aa44f8952c62e2441950e35ac61e13749a2489a459ef9)
(k 7 11 0x4440af41a22a310d88c6d63172027c88f202f9436227e8f9444fd15246562a38ba4c2628cac501429017e8f743c38c5c1951b8bc34828b187a3f0188a7c215f21529318e4493951529475527ca16027e8c722442912f911d4ae1a4489f47aa622cf))
(k 7 11 0xa1a7c1fc5c1127ccc53d8bc6c4f84aaa69f2a649c5e369908da25198bbf4a31e286943122808fd8e12a54abe4650f0f119a6a0ac78d880a32c77e86d3c4a90a92728587c3546c3042a54a98793e12b170854a91954c3c8b95f43c9ec5d269f8d8329122a52795d7c958939389cd25118ba7c548912a43ec55262331510e8ba773942c3e1a27c48889272a5a4f194fc5de2b7))))))
(br 128
(br 89
(br 127
(br 96
(k 7 12 0x891de7e7cc6c52537428f9525431d0a1215f32509ad1d0e154755b85ea6296c6c1ddf25e877878ad85c96ce1de3ea30c78f91f9a8892b50ab111a5e8992768754821d12568c9234ef3b2f44798f1f2a91b14947ceea915b393ac8499929a18770eeb713990a1e3646c4e61f4396844aca225628704c952772251a58ade7705)
(br 91
(k 7 11 0x1f49509721d2a12ead12e959d9a4a11128e878a5a4153b9ccfe321344e4a9464bf3f8da143a92a234224d29578843a84928ea829dd52113434a456c7450e5b1913f35a5a78c94788f9a189e8789fc6b44cb6cf1b42b24416520f5054b49d2164a565052a73d1469ea0a7725a848438ee255053fa467221de22629ca7a632733f42d9e361129d082ce4f19fa449d8f19fd9c92cde42bd)
(br 86
(k 6 10 0x23c8f88291f49642c957905424f15e95c324bd518f13264243d2146c8dd1e0a771693c63e10548af48fc864a3c5090755e831cec268c7478fc86369711b47c8dc85920f126c7d62c7)
(br 81
(k 6 10 0x2bc2bd3277232b38f98da1c578b51f2854393b4b8f1085438ee8faa64ac92ce8f857237470859293d8dd9d0e51d3b26d2e1395a90b1b10b2515785a771f1094e4f134aa64a5f24fd0ceebd)
(k 7 10 0xa64bc84255e2548a990890bc44ed1f90a0aa947b2420a4aa5d922bc57a1c1f4558fa5c59d0e4b84fc14eebd0778290eb515258896a1d6ac74c8af3e427e0abd1054f57a971052f4ee2f458b267a4e6ce2723b93b8cd9df28710e1533d6482facf3d58b1d0b1b)))))
(br 135
(br 91
(k 7 11 0x2249910544a149c87f1dd0a2128586939214ad225561428744d0539a44264ee44a743087d514a187caa67d8de044ad33094294724b0b149399ad52c910d20a73489525252b13d8ca5b3711353a6f1b276af9534ee370d4294541488aa44ae8a96a153ab126a92a7a2f482a3c3aa0aab9c9250de358ee8d085a1d567522658a0a9d5488f11e35cf4b126a94a8f131129aa1a95c150ac1)
(k 7 12 0x13246d0abd324b13048d82150f1b5e851c6d9253c2c2450a224918883b9f4b50b121e3682a1582ab14e1826496a19285828853f9dc08f82a1582a7a9939061216cf1b16216aa33b94f1f8589d13aa3252226368510ac9048ca62226c48a129c9f24c9de36b524a1dc4696b391363ba15564eb044e60a3245a98546214c123eb533ab68e9f))
(k 7 12 0x12d1925890505f42ac6233f0872c67eab2428d91942842b065a5788ca1460cb45a96311b3858cb427ac1438871fd62852be6f0b0ee3791b4e4ae23c2663647c84a388d22444a64aea3648494b53ba64909e24aab42b4aea35e94e0929f5323a92ac908da5d0ab16389524421562c118242d2a1fa951168558b1d5611b3c48db24b54c8b551890c6c92bc55a3c489484b160d1c4a8b5518c153c2d3f1f)))
(br 83
(br 96
(br 99
(br 143
(k 6 10 0x1ce4685a7c85a86ab0854f8d219ceacf30c92a4c51d3e4d5250ad3c9d58627c932ac99112569d617211262b465a6932112b521556b1)
(k 7 11 0x12d50c948f32b10b1b20a33ca620a8f958792c68620aa90ab33e0a85092c150a0eb0554a4e3685cfc1632d55858cb58627a8f4992346c3ac859f3713a588c33b84f886d5d9e559e41d46967845d5d3f050de43479d0d3eb14284b5314e53e679870515a95ac62223c2e89e35b3cab9e630cb128a38c16374f2a646c8faf91b23d9e16582a228e8fa7979cad2727))
(br 103
(br 124
(k 5 8 0x12b4945093d42d0c4ed0b0d4445a84acf294cf50b0f1425a9374ad0a90c6c2169209ba2c9e2313)
(br 84
(k 7 10 0x4444acd24ad33250ef350794f926ad28a828a144d21127058d92346c50a932b47de2751433991e0e679236f14f843d1b9b9e4f12b8731438ea3ef1a584f94346e3a792862610d3991e9f21e93a26570ad8688f959a60a85)
(k 7 9 0x11249ab443ad40f3652ba3a8516a10e8510b1d9e8a9a146982a428b1134853246c8fbc5122acf15088f1130510d8890d4d63e7956848c4c8724e9c91f9a9274e61a795a9433cd1b20af12261146982a3c43cf243e0a29296d0c8f89cd493a1e24f294ad0e16488a244a6864a656698294d14593a7f1127e878d34989c350a9f)))
(br 143
(k 7 9 0x28c909473b242f323aab30c2b50b909214980aead3ca14b558a2c485e68590b3cd624988924c9d0f27561aa40cb293c6562ae1a29a94c34568ee93cd626132652b4509273c8a98da52759087910d4495a1e70d32a148688555ad5629f)
(br 135
(br 84
(k 6 11 0xee4c93a3ad544f8ad1d489894a7c9321e7a852b8ad13e4990e85479e427d0aa105b9574fa161a2b51e27688d153b05)
(k 7 11 0x15649ce45596e4ad2615c2b485b2aac20a85b2adcef0d0993b8993a843922775a87d04cadcab3b9949a9d449942b59391b4ac11e875b9573d2c45bc4d0af90f2828869e434c155a1dd6a1650d1a42d4ad47a4ca19394310e42d5382a268f13a0451a60b5347cac2768e44e36f90a4c8d0e272948d35782c350a9f))
(k 7 9 0x2929d2a68553c9a93a2456a1acab42be45a9622569ea0b0d4286947a2c224f237873509052853a4443c9dca13e842e7b692842c50b9ebc453e7e9592b2174f86c150aa90ea24e16286425888524d4310a2762249cae0a28457e628506542a2e269f)))))
(br 90
(br 99
(k 7 11 0x215113f453d1e9bbcc7e9298892a255e64442163624de688aa60a9f26e2b442926f3938fd2563eab11f569fa2bc95a4de60e29ba443f539918f3938a98d9e67a27d1d4a891bcd2b14f54c6e0acf11f558ab8d91f7e84990a9f2bde6b1)
(br 103
(br 124
(k 5 9 0x9c895d661eb724e95c441dc50a3c8543843cad471b10a3ba360659f93e55a1a09e89a2c9e2313)
(br 84
(k 7 10 0x4fc42c9d0f0d639945474eead26e51a4e1dc9320ab7126a3878a38fce4939094750d24ca195a3ef326e9d9418f92947ca293e21e3aa111e94a4e5647c931043585d398b62ba443894256d148989310ea19e89356c767f1b12723f3fa285695c9491f2b4891346d2b27a89c363b11)
(k 6 10 0x931268d0f346d431d2267988f95842c6c43bcd429f23643d1bae92b44e8a849059c8a4c1495126a3a99270b63b95f394685bc9c4f91b43a1410f3f4289f93c45430d)))
(br 143
(k 6 9 0x10b054d153986bcc2171b4449cbce1a46c51962f354a4c2b4f24a8f358aac569112b6263f488c4c959487eac556284a293986ac5e69f)
(br 135
(k 7 11 0x2bc21e569321a559054fab41633b86857947390b19c879a28872551348a15f20e650a7c9594621b0921b454290556a4d531b11e50823d232b548a123c32ac443a8df3110b121c917c84153da19cc439ad5221d494ee1a1526b0a947843d7e1b2b499551527cd0c9d929a4c34ee27cb12264aa44869524445d7ca1d42b7)
(k 7 11 0x9d46c8e91d50a3c588a1292893b84e6569dd7d1d5252b0d088c4c8744842a1d425888ecb48502ad234f96c6c4b6365261b394abe443473a79534a486ce44746fb2c6c5694286c467e25645d5d4910595a4c23b2b438baa14451ea91e682a5221482c461a0b247a1b0544d523cd4246d0d3cd629f)))))
(br 99
(k 7 10 0x12b157271571f2164985f26ef9a693f829571b1527c92a0faf94290b8fa22991165593223eab4a90b2648faad0afd08dc153e55842cfe220f11e5329f30c7e8f23f50aab8fab41a49308b17cf2854f83fa166ef3)
(k 7 11 0x1524a89556c3c256fd4ac7c869e21399f93f8da1a8506942bc52a08586cad4f0954990d0d686ce5434287d88cfd520f2ad122254f9429531b13942c344350a89bc53e4150d27c9512a5151b7c8a4a77394261a8510a41444a14958d89520a8586aa61eb7))))
(br 99
(br 143
(k 7 12 0xa2bf5250679ed364fb044c9564d867d0c9b4fad41de8e0c6bd2ac495927b7f9350553ca6a2643da464b656791b534494f6324794dd1c64a33354f9250ea3264b4714323d9335618516be8f19225d7a6b85c843fcf623a9b558a39ec9b23d3e16a4d0e6a19e4fd12764a3d864e4488f3213f44d457ce5865653e8ead59e950f61edfe6189717aff30cd6b1)
(br 71
(k 6 9 0xf333c67c8c4746967882c45e72b10b4156e4f9056789f2dccf16e799de9288c9c5ad5342d6e46d232b31d6790b3ccc30f39383a8d29585adc9092acfa48b7246c30359d4639ec2d5f37)
(k 7 11 0xaf0619fd7af333c58878af4fe4b9861e73f5b8c317a2d505888bd4464ef34f81e4608f29fa7de68367cac1fabda78bd49d5641482c4460952bd4f890d0d370242afa79ecd64866f1b20a3ca2225521153055ec9d9e48d1b2464c636bd04d4a8cf524af3cd0dfe9b)))
(br 103
(br 94
(k 7 11 0x10f49c5792f2108da5cd64a848c860a18284c35072b24253e461dd4f8d88dd1e560bf4f1529f4ae4e2545084a9dc609525093ed62cb237ec866e9b1820972baa672849fa0cafd4a96513f488b2cddfb254d6431f0ae5792e5b92115c2babcb7a1825d93351364bd05fa5944250b414163620aa94261b13)
(br 84
(k 7 10 0x2048ec3415d465792e12664c84ef1f1264f8ee2b9270f337287211032b08115e431f64a6c4f88da7c9b4dcae46d0d3049f2bcee4b8734356f130f20aa3c8d321938468f234c85139b86982895a26b7226bc8b72727a89cdd6a27a8992590cdc9ba263e92144d0534cfc409424750a255214151334c9c8993590c7d928f)
(k 7 11 0x13706b4994630c7d1a51e4dc9c4844456e4bc4d1223e44e6eab24289a0a348f29b05590a0a93609dc3b92625e3e24c9babc8da3e8e9dc3b840ce499236c949cad6a9512e939254d63e4ae1226b1f7e849e1b1312a89a648991b959453f51b8fb256a43c434f31f077958a38fd5c23aa4aac8f9ccef4726a2230d41921324794d8c923f2147c9d829f)))
(br 91
(k 7 10 0x79cfc5160a9f0955e89924c579dc3c1dca10ee4f9e61a26a95cec214c66b549351230d21e9390f95aa60a43ca1c9c9f24a82aa642126a9127618a924e9d214d2c94aa3c10b86d5d0a508a910af15e857d6b0d2f4a2aa62215ea91095ea4251e6a2434750935869dc54a0a9aa3e1f13)
(br 127
(k 7 11 0x434bd17aaf0c9578a121b5710d5a8b141583434f89f26e4b8a14f9357a9b0c9318ee14d909dc418953b98d7a5152522c2aeca0c6551a5e692a5422c77908a30a385c84c6bd4b878a54318c13cc34588b5304f33509a3c86325479ad892b24bd418794dc853f1f0774fd522872712751c7e1a0d30549d3726e2caa6a554512e93a6f258fc85920693ba4f0d2a45487749e1b050778f8ab22ca99bc85828f)
(br 135
(k 7 13 0x1232b90b3bb244a952c310b3ba1a2566ebd246928bd90a262429b8f84d5212431fa3a6c3256a215828f338a92562171f9aa644853255854cad21828a992b240792a8d32351e9a5586982b04608c120aa98d8c120aa986af4ee324bd28aa120a9097b430994e89b1dd571f1394456a23f212262ae3f3560a3c2f6568fa269181a58293152bd82c364e9f)
(k 6 10 0x951dc4ca7c4d626137a2c6ca3c944d5451e52e3bbce424d44d525a3c853ec91528599257464a5ca9908912a61a21661a566e243651324fa55e2bd))))))))
(br 96
(br 91
(k 7 11 0x50cfcff10a448855099c0f9aa9950539882af67214e2c513414ff1712b7c92b94a129cbdcff42a4410b393293344d124a505284bd959057f8911428d16253d5f14232d5e2685272788ababf1342a262e9f2764697a11a55415521ac3891232ac5132520d75784953234659cbdc94c150b0f)
(br 79
(k 7 11 0x82a9ea70f3fc9f8611f28524b3999894bfe86266f9224449f30b8990921f2928442912bd9589ca52ff8fbdc4147ca15621fd0b122bd51905134630c68320a3e5397bc949494241622a7958aaabe49696672aa225e2b11e2234be92a8e3e24a99a9f494444692211a73a2887928949f2615a90928a9ebe50b57102448615a884c7c11345afc448492b4f5f249513574299c224f9424c278a8e2717)
(k 7 12 0x4297b0f13747d8e444bd7bc2c4388711121522c70873288742a9d631707f488b147422562918f8f92422156282ce61e2b50b03e4ce7f42c5c0895692233cec8b58c7d8e27256842be450d3cce7f0ce92c7c4e4fe43c3c7ca1e85a3deeab0496863de6e87878f7414b1162851625ece5220617ba3c224ee58b1d5aff)))
(br 88
(br 91
(k 7 12 0x23278c5c4667256bfc54a2a908a5254ad84c3c9fa1e8a91d515157c917788488f12355a4fc5cff117ab8448e24a9fca79dc3e123dc43bfd0f21f192bf2b1e295c5c7b9057f9538790510b4fa8c8cd4e2f4908285f255e34f8b9197f88d4661f3b9ca147c90f256f98a90f11587a76425342b49f8b9fe0b6338c73b87a16122b5e2a102f933486275f2162b6273f7b933053a44859ccae2f11)
(k 6 9 0x27c53df2c71397b88b89155c7d8f111fe20a7889cbc50932a7e2e0ca38ce5eea31564b84ac244a8faf1117849e2854f878a151147c4e4f125e3f0b1374fd0a0fa48c65098faaca1bfd8ead))
(k 7 10 0x9d95e50be4508ab27c4f947178482850e89a14a37cc6cad2168f8a72bc9f8b8ab0819888ca528550a7def1109f8d9111fe7ba45f227c12a82c6d3f177890909f8bbc47f84fa462e4adeef95187f93f0922ef15690f274a103dc9544ce5f21fca7bdcff10b0f84a442727f48bc56ebd)))))))))
(br 100
(br 122
(br 103
(br 119
(br 86
(br 130
(k 6 9 0x496728518e12a8f92b044bc2064eab478ab272811ee999339c8614055193a3d3e3dc978ce5851f2749ad425c9f23e2613e4bd5cc523e562a27d2a28f3165f09)
(k 7 11 0x27a04609259c94725e831312a7bc044cea25442d6a2ab0612d6a2c789a031d0f64ad1f26cab2568fa3e822a3092d44c96a47e1279978b909924a893b83eb04b593aac2d64e8f1417e92b4be129709723e125ab1e2623d091260db270db2f47ad5ef11))
(br 96
(k 6 9 0x48cc68f1234be32899cd6a9f18e222f71f31355a8425b134c913848790ee2bc4cfa44c96a7b0513d63c454a44d051e263c457a9b)
(br 126
(k 6 8 0x4250a3cc7c478fb1323e89af494a3a5a923474a0c4d56c514b15bb8cbe3e0f75ac66464f45ac8c528a5848973dd325acbe222d4979325ac4626b9)
(k 7 10 0x12e951134aa4406978c052a8523a7c9614c5518291d80ad45a848aac2528ea1557392d6264bc6d11a36ae42e4c52865ebd84a640ee99428591dcfa1b47ba15423c4a15e88522c78a6411f3d9784f52e8523e5627a8512e6d0f6bd8fc257212f4caac9329a25eab9ea3d6b11))))
(br 124
(k 7 13 0x44c79b1cbd0fb26e0d72f89c250210f152123e91523b394291d10b1525f0935c4d8e115849b4849157da151eb707d42626ab1255b8851b51e558fb0618e97a3ec4d8ec111508d2f66f09045c9c89a5631a1d1eb551b14639563cca35e87d0a19b889a858ebd60a6c10ab79688508f45cbc21450a356f132562a1e72b4147d83691a6b1751f2f10a4789127a8506b50a356f138496ab9)
(br 99
(br 86
(br 125
(k 5 6 0xf72a31312b1511e4fe2623def11042a6ca9a3e664e447d4e5705)
(br 137
(k 6 9 0x11506347b041cd822ac859d50a11ec145497bf4c325202216720c24fe17417e8506168f609f425e834f88e98c318b63989f27297a06930b47ad420c8f978972027d15197a3e6b09)
(k 7 13 0x11123288cbc99bdc1e6229b1fa12530a3e123de3a1825a8c23c9ec6312a2d49ac25ee5321221461929ae173722204e6ca808d6b54252547d4e0a08147ad45ac451500ba6d30a2a8f97c25e72b222156b516b0b4a825cd70b24a5ac4426c830da8faec265f1f)))
(br 77
(k 6 8 0x1f655972156855288f9f6915ec448e87924a84cbe3e10b1189bf420a89a44951130cb2f88a857a14739c4c9289ea162711109899337dc154ac1)
(br 92
(k 7 13 0x23e899f622297c7d26af04b86745c7dfa798fd7d885bf436c2442d6a3dc36cbe124650947c494d68fc2d137ed4435d04f10ba22a84cf47bd74da28689cbdfb1147a94227093ed0b5b87da126d1f6bd889112571508f97c25e6a1)
(k 6 10 0x11f44cfb2ad0a5ec44439095ebcc1f6264ad1384826e6b8aa345ec444de2b1d7dadc1f6899b4899134f88397af6221b447c7d1385880cdc35c7d2b44cfb2568fa163ddf680d763ac1))))
(br 94
(br 92
(k 7 13 0x12b0f31f1051e254e132f339117bbec85835bf63e2023086b84ab5498988984a4c5849113c62a6b97a64888979ae12ad95a5c9b8414eef31f689bf52247c4255b1315b2b4b84ae3e6b07b4b92314c7b3bc4d32af226828998892f8a897a6497ab44bd0595bce12445e226e8fc2511247137ea6c848495fa84a5c9189897a4c3da448aa2df6b7)
(br 120
(k 5 7 0xa510b47d2b41a8c25e99889fa25482a958211584cdc446832747d469b)
(k 7 11 0x4452e7dab444d2760a6c26d8285a0a44dfa8a851caca126e122dcf31574bcf384893bce2a9b3eea68123a98a121e7094084b95efd3cc84a8d8a2dc97abca311345489c252e73568c13f4405828a88ad0451c05fa22b2f11540a8e132321e0bb2f28e12f34dcdc28c97add538488a93984a8c57946fd6291125e4dd47151132572f4c8a9cdd470926e7d8a38fbf53729)))
(k 7 10 0x3c48ea8cb5132929f6b716a22b3123ac111d5ac051ead12f4b92f4c85ac055a405e64a450a02852456eb90774293221495559820fb1307d899f68103c9f45f898853048fa4e794daac4a84ac7eae183139381866684c4cfb7ba3d5a264a12d4c107ba0a77a9882c9c82a028aa12f747ab6569f)))))
(br 123
(br 99
(br 136
(k 7 10 0x11f35a4c49a3c2dd1a2a2b54250b528b522d56b311e60a3a21c8f0c28b7e88b23cda1568b16e4fbec8f9dec3429151865b9b4779f7711865b90947aa51a0ff071564fc7c4fbecef5ea84418ab448b74692f0f65765f1f14397bbd161df2f27697add1e0c341c7c99c4c11f3b41bed3ead)
(k 7 11 0xa92ac558fb5bacc30cfb5b855a2c1fd6efb23e77b0c27df6bd7e83f93efb126c3404406ba226875e98582a111623c9dc7d1313b9cbed3e2d495a76fb5b9071ac8aa0e80d353b6188b55ab45b89cccd5a2b4b31663046156bbe5e30c5bacc27c8f60861c1cfba8a025453930ab63b0525e15a8f898ad1413e986a116a8f838839fc7ea0e2833f5ba3c83cbd670b))
(br 119
(br 136
(k 7 11 0x2cc8492f61ab40731fd3ea1849092129f598a961ca44bd4a1b53e2644bd27a9a7d665149312f849329f5689796654a1c2a35d2a65e9313b4bcc29f5aa3c4bc938b597b2d261123fa64ad0ee9361ae46196a4c836c7c594289325e7f1129f25e4ca12975685ea1c264ea21512771164c92f849fd4207597a5c8708b15a42c265e7f5993b0de3ed04609fa9913d5054b97c2454c458db2f44ad51eab)
(br 130
(k 7 10 0x4a49ca13614c45989ca5a992d55661c1c23d52428b5153398c92b047a04479865f19848b580ab410a84acc2332f47ad50e42484ab4a908ccbd1eb549b2c102ad2cd3e4bcb32b44255a9f4788ccbc47ab556c1)
(k 7 10 0x61cb602ad05ad148f4f956c125a94855d06262a6214eeab1324e556ad0aea2cb555986b98cbf415661a27394055a08f5a9530165856a4c49ad41f52242842cb462ce5323156aab05098aa943956c383862942bd18a47ad44091ead0a1a99190c32f4facc47c71a888f809662ba7f509012769b9492269ba050b4162aadfb1d)))
(br 94
(br 92
(k 6 8 0xcb11f88bf447ccb459331519625e65a4e57091fa8a848a662295a5c598459f7111862a2232f48c7dca5fa2872f48c97cae12b7)
(br 85
(k 5 7 0x1fe0e8f9dc8f90956853e5e8b4256e21c7f27d82b3)
(k 7 11 0x14189a16fd20ac111391c244bd661672f65c444244254287518cb4bcdc1153fa84cb5191d42d66284b332d2e45465a270903fa84a0a02cb07fa0accfb8ed4d6e8107f4fd0e2652e44c7ebed3e41cfb5b91125488d250b23e4c92f1fd469f12b53dfa4894f4be12b7598a32aa7d8fe9311528cb5035ad6228aa12b343cbc425324886b5a8a79f72f54add9729)))
(br 89
(br 133
(k 7 11 0x5195c4c83aa647e17307283132ba3c5a9134ca529f20a445054a5161cc39a3d32b7094c1d0611e2b6721b4995b9834f41d2a2648113e97aaeb627c426962667e0fcb73f69e8f89cd43a8ad1faab1724a8812ad5ab74588109182a3c2156e568912a6224bdfa0ea8f60aacfa1fa6325eab27d6a1d41f52d3f65e87adc244ea182753184b4fd489d4ae2556e8f0c25ba7d3349)
(br 85
(k 6 9 0x12f8f9331121e84a0e9521e43e0e8fc0488c4c27d0f88a3a29f19474575325a844a64609527e9f4b5adc465f49)
(k 7 11 0x44417ccb8ea045862202fd86bb11416d628c416924d254848e6cba9a3c889f68384ca54cb9591d4444090afda4ca44469225f05a287da563ecb5a4cbe522923f4ad304be809844255a60c145245f949015251f11a9a7c2347da0a125844689956d4d1e234235332f5c8424c1a288490940a22855ccbe0a4bc23df60fe47bed0e4cd4e3a4bc7da7c1fdf71d23a95111a9a3652b7)))
(br 84
(k 7 12 0xb71116193e30d6f3f0fb4f895cbe6ead09fc760e51884a572f4b84060e7755b14404fb23a46ca56ecb05bbee3a4691127f1d20a0d7119f8992233f4ad272f08d8884ad2f5a9f64cd4e3ab76584dcc27b2223ed5d9a884cad4925701a9a7ca4a02b092354cd6b72123ee72889092d69a17d01829329356832cf64250f2f20f0b22680aad8a8f)
(k 7 11 0x918b916a8f978ad2d48eb0596930b50d246c251e23c48ae60a2128d948305f65a8c14ca3d298eadc1328ea3d6e3ec48c9d933352127dc14ee084c16a72b2fa0489aac4149915388905809868689889185f648c4c899454a6c063a11331212c14060b5395a3d5a9f))))))
(br 98
(br 119
(k 7 11 0x10f0116a65c3c5790e3c4a0bf52f1320e264a516a817e854a1ccb054a1cab5ac1e7a0ab5a8a961c1e5e4a43f682ab89c745484990155a3d6a10a878490f42596f9252b095398a1221280a3c1dd6a84aac9192f84986f15692743c24e8f4a5521dc47a1d6a12ead11649aa5e3236589c8a9949e32f13211d4bd03394c56aab08f5a95278b0e0f05)
(br 87
(k 7 11 0x22697ab4f326e414ee3cc8f43c3c2aea63c5299798630d2f54d29799314a53910a56a733585843a72c38ec1c244ca32d024cd1e4d451c3c214a337c1e16b3216979fa42d46405e6123390fb49ab44dbce1e03cc76a6ab13350672849e32f0f13ec2c2e62af383af45a9522ad1321d0a4bc21e36854545e9663b8c31dcbd9bce54679847bcd96f9)
(k 6 12 0x4e4ad85893bc65e30d2f958898898e295ad63b2f26e41602f31019ac2d1e152789018eaac10af1378b9978f120a40846ce4f19aae41a67f0147c2d66414ab09395cbc9c87d78c2d7b07)))
(br 128
(br 119
(br 130
(k 7 11 0x51d96931825682b4fef16591e9f08f31d5ac30895993e17a2f56b11222929d5560a92d6a68f16acb17a5688f5ac4527270cb3065a1825a953530852a68eab9289f16a608ea54c56d0caeab047ad6224ed969393c3c5c88f5688f549112b492a3c2e526cb5a8b52b44daad82136c109751e4aad1525c97a09fa69f55acb78c8c3c5525a8264ae4996b2751d56256b52a44acb454ccd8707)
(br 74
(k 6 9 0x1ac156f12a49b98e93ad6362d60e9315249c6b5a842ad63611f0f46d82f925a09347ad443aa455bc64a2ac4baa421d32f106b43ad63630c78a7d8323)
(k 7 10 0x10732c5789ba3d6a1264bb2d532330c2e4a9276b5499862cca9304b54f9254247d126b555888c9d1f30c4b8fd55c8e967908d7891b5a8a9196b59e83ea1ec132d1b7c8c125687a36b523623e1ea905aaae4f4b8882647d60af42657a4f4faa90f92a51e1533d8dad47e87d2f582a11e2578b0a3d1b5ab2e4687)))
(br 99
(br 74
(k 7 10 0x5acfd1f23ec31075b9867f2364963e30cb583a4c2cd135b893938c383c149488da4aad3aa2623d3f5991b23b258f8599bc5b8df25152c30de47ad60f0b18627e6930e56127270ad8495224d6b37478b54b40d68fa9c2461c560ef3)
(k 7 10 0xb73cc5096a59c2c4745ebcc4fcfb0b30d430716a4f87cad5562ad660977ec2c5abcd720619d51f0b061c450b47bcd5a7926e474f3959274d85bc9d66871f206b57a84ab1369fa382dc8b9fa849f10956a522828496ead3aa3e171308f56936598a910b47ab493938ad24c4947b16af316ab730d5a8f26e0f05))
(br 131
(br 94
(k 6 11 0x15a509723f50955d1c84bcc44dfa78c2c2b4d682956798fd15a4cbc616af1e60a12e546617e849b2d5242d1d2cd8207f85a65e24ae1224d6ab7)
(br 89
(k 7 11 0x15f089a9a3caf905a99fc2348f1473f2b9411e2609533f20b0fa384bd050f182549e33f3580faa12367a829094ad1c92a13533fadc8f84955544ccc92d2d1f478abbf4f15784a9fc266c13aa3c379323aabe92284a32643f4c11825712a609bcea8f2de7f0b)
(k 6 9 0x49a0a4bb0c5aa0ab707f5b915424b547bcc8e8fa21eb72bc8590979a3d5a2bc89add960c649aa6b715ac323e578a5a351ef39595342c28616af06b3e88e91a6b6590556ade7ea9)))
(br 135
(k 7 12 0x854548716a8aaf44462a1f496ad50af911e65a2646c859874582aa430455ab4ee1434ad468992b82ab51e2f460cf5133e45590f111825ac1536505252127f5990523c2a68f1b65a7c3e5424142650b43285723e4548a17c9ae2641489a7c82aa4f94787caa51313e5a88f515530565854cf4a0be454c149fc2d66b7)
(k 6 9 0x10b3cd5aa92ccbd2163f66b1316627d0b3cd7aa320a5097227c5097e2612b49a5424e5705217134784d60a851e25aaf427c8f82aa5960de4f91e85216f107327c6f23e16c10a911ec1859d566b7)))))
(br 133
(br 89
(br 99
(k 7 11 0x41d2523e244a52e52583cf49d9499493d55cbc294b9978609232583c144bd294fd6e9525220e8510a47a0ea5182953789512b295b91f49452cf447c4cc612b1f0b5398fe22285304df2f55a244a9072b49e8852b627110d64aa26c19985f16eb92721f60e889155688b6083ecbdfb13a095b11f1312b1f848b70913051e57c1c23e9225a7e98349ad896d26ce2a2a5d060f2f29657c7e4a75)
(br 91
(br 58
(k 7 10 0x27288cfc949059cd3c44cb9a09138494553c4aa9e89a3d3f4c93925a910fa56aa451bf4359464ab06932f29e2454149492d3c9a24492c151f0f23653d114a448a2260d25324a494c4c96ae6820c2609bc7f0ba4aa3e4b07)
(k 7 16 0x23c4263692d3c9289517b411fb2520b09b39151b448982949fb49a7cbca092992c1c25511458789834f378991f4949e34f1e2771bd3e20a56c4d1e5044c541444b9428c260a644151f2509a7e898a235d8d85ed057294d6c558a09b488942850fac1a2a531313248a2a505297e94546d834f979414944150b3f1464a8913060b4f878929fc1f60a8f1560b997a15324a9be0e89))
(br 131
(k 7 11 0x8d957252e4951572f28e558ae7f14f264f1469724a94f1115c9e289429bc3a88512a7537878ab437956853fd243e8ab9284be96571bc48982504c17ecd5124b491226fd1068992ac11fa489821f4992b895304df3f25a1862a2043cd05fa09994cb451bf52254d1b60d24ea8f03092325479721f4fe125448b93aa14469722e4eaa3264deaf)
(k 6 9 0x4949555c519dd270ad214fa4c8ab105a4a3e4a89061216364788f3b88d91e5195c44cfa25e51d5d47928a3c4c2e4eb2f4ccd63eaf))))
(br 99
(br 137
(k 6 10 0x8f95ead15ea10429bd4a5c4c12dd420c260943414d54906192add5a8f15e5b86f2dd1e2f44962a21672f950847a7c23d167505f4595e4faf44faad5a89)
(br 131
(k 6 9 0x23482a5e9703ce4a6b979494960a8f1262d63e15a7925a7896b0547ae44cc9b87197b0d2535a844bc6f928931498a9828f6196a95)
(k 7 10 0x568755c94c0fef324a75569e45a82d46da8bcd4a3cc79d7c5c91b2f50852de72f569ac568a5618f35b85124b293cd2621261a84609e2ad3aa543a95a11eb93c91149430d5efd3043a97b2f0889d44952e45af65ead16a494c39aae4d60d6ad304618c32d5262e4ad3aa3d2b1f)))
(k 7 12 0xaf1f24aadc156f9030ae4d617e4ebd15a1421f509359172f4fd7a755bc4c1139fab43c67e0ee994fd72bd579132545192a89cd53f1f1293a88297c8da5c20b39409e2af16a4ca3d5a3c4a11fa788f1a4ae43e84f9787716a6b9f9153f45ca647d0fa35cfcfeb71414c5020d699788f15cabd7b07)))
(br 138
(br 99
(k 7 13 0x50a542dcad7da3e839fc30e3e43c440fea15ba3623e4e28eb789be4494bd30c9583bcc3f54230cfe02f4c25daed0c3a97a2b42b4f655986892ec7c3a97a496a62f4b32b45695661a24bb0724a2b5864252530cfe1c4b921242a6c8f49cae222845c8ad3f8b51fc5aa4e568f1554c48f1ad5a24a619ad4307798a110a9b0f3a185aa4e6e21e268f11e5bacdf32f)
(br 124
(k 6 9 0x21566478fb23d261561270950a3c224b95eb2cb397adc2ac49a3e22658f323cab22279a5eb9197375788f3ec3586b4792acb10a44acc0fe857da856f0f)
(br 149
(k 7 11 0x10f110f12e6461269797840af4b97991187abc197535988eabc2bc8f548813c4b9172af5ecbd26255864a44aae5e7071e643d2f27cbd8888728c65892aa51f2f23a79a520a2c32a440ad51e954984abed1112af313d88c3c658c3143094790959cbcfeb7)
(k 6 10 0x27ab72ae230f2222b51d5bc1c4f923173113ce1e0feb71e222557113ce0e1467d966af05c8c311878256132f659f6b702e6230f0d72f4986b2cc84a84fe1e32f0f197a6cb308988a5eb957c1ea6bd))))
(br 143
(br 73
(k 7 11 0x978b579aa4568a12e57a9723a4ad5a2572f12b9792f78ab4a38a3919e61fa84cae5eb95eabc9a88f5192a9f092cbca116a958395f2e45c85164a5ca374735cf42d5364941c57aa1135468b57e88b5eae4d72f88b1c26c28ac7a39ae224252a4241321e5e22c97ab94b878ae4a907b84af4b563c465eef)
(k 7 13 0x11317a4fc3c9285c956959c9394a40775593e4bab64af1899faef12e5782e4f655abd7a13b599565ecf4559e32f17a78957134f8ab1364f95661cf428ef150460a64bd4f857135a39dc9755c4c515564f9e21325e9e29f33878a7c26a852f6727e836ab5e2ab4bcbdde26ca51252d51ead0612d536bd0bd97a269f17a9791306d3c5df2f459134bd6aab0ab97b0d8f1107eabd7af3))
(br 119
(k 6 9 0x4bc9790e63c6d0924a4bd322a454a55870728a46e12618b929430d4afd1095c9528d0b9284cb849554caf65f112129689523c4c8a961c1ccb8e90720e2e65e9912754b2d7b05)
(k 7 9 0x2561095caf5277d9051521f7114257b2f65adc26c50bcc8285acbe227ea3e56c72125a9e211e5793997cac8e895658c350cfd524bcb92843c60a5cabc7ea125c9093c4a92d596b75e88486b4c56b2f20ab9262951864965e4aa858f07)))))))))
(br 128
(br 98
(br 119
(br 131
(k 7 12 0x565211fa848b5588932bb47908969434710950d4deeab0a9508b52a5262c4a3c855ec3152495e22d4af2f44756a0ee73185332d55823d6a54a4c47abd87050a92d42f66f090c350997218e8bd2745ea5499c1465c864a0a12748d5792e274a12b4993f9572115a5a92e4c8579ecab30d3b0518655885598c35aa565aff)
(br 86
(k 7 12 0x1213dc2b2a3a4e5652751cee4ed2f2590bfc4b8ff0772bcc224ce633d53370cf3fe1299a5c30cab33e8727908c333c4ee3e9baadef1d0a19f4691870f968ab11ec31e27fb2e42243432d52d8e83ba4e4752e9d296a93c64b05)
(br 126
(k 6 8 0x484b12362ae42588cf30c2ba8f9daadef1d10e30cb5478b1498875788f2422151f7b9dd562bc90ae43dceeab2c52f23)
(br 101
(k 6 10 0x4145a8f74ec751b0a99084296a54c75620f12a68f2b43c51d525a9632782a4c578549dd260b94e9530548454972934b84eabcb111db0a364753ab543c8c49d0e21c77578b51dd1eff)
(k 7 11 0x399fe77619233fd2ea907761ad47facc2988ea5496c15213baac99a460ab21d66474694a953279d8852a482ad44e91a5aabcee2469da5449c14cf2a4af95a3c2768710f230875592eff33d2a3fe423fc929332196857ad4b113b848974cc863b1b)))))
(br 103
(br 94
(k 7 10 0x79aa482ab490a367e91b44d5a9712b1fafb498fd1fead4babc42626242a91531b4c91d236ff44c54c155a153057981333791c8491c4dfa9b11b899094a484a9eff256f1418fd4a45651d308574c9534ae131b054cfe4a54e12ff11684bc536a3)
(k 7 11 0x23442d7258bf4928f32c451ad6569509fa6c4b90e24d1f2b8e847d373f0d32b11ea5a0a7d13f3b9464ad1e82c764a1dca68fa8f16282a6de628c243372b9053ba6c90a0a3ba4c44e369707bbce6a82913133438e87d1a64a8f56aa4455f621495895c750a8f5a885146b5082c747d47aa64a4651b49447ad41ee8d95c55e6f9))
(br 87
(br 131
(k 6 9 0xc31e66191c24b0b9090b3cc7998641521859de6b4f0b179b2c518b58288d9088f1e25aa428d85acc929258292511b217f9090c284c942764b057992120a25c93909f616bd)
(k 7 11 0xcb3cd1348479ac412efd2b62615c6f0852764a84d1d46bd0ad4b89295d1e4942bad546b30ad4964232e0a10b51af4f9428f98a892a3c82ab4cb54c3c929967d892ab4a3b2e4212e4dab42748592887235f6a35e84383a91b2192a3c4695d5aa8c8284b98c1d64a570c28d90ab44791a43b2d663ec47937908fb2428acdd472513f8e92192b2df2ff))
(br 123
(k 7 11 0x54a3cc311511f2d59bfc47d6610b095e91f618c32f60b071f25e88ea12bd00f353b0a650eb3166475528f7fb2c5589ba3d3f47d6628c47ceeab5e88f12ebd91bf42128523e7fc55463e5562a50e22a4553b15d28cd31f11f3e96134b2e6aa923216b2b8abe51ef3)
(br 127
(br 75
(k 7 12 0x8520aad1472ce3e0638faa44b53b9b8b2a9aa98f9dc23c990ee4da34a38298fb47b2ab63eb39292512a63125a3a9ab324aa69334dd4f16747969dc0eb2d4754d6191d53552a183c842848592be4599362cd320853b9534dc954623e92c855a2631547484c944688d1f55a0ee3ec94a14cc860ebd)
(br 67
(k 7 11 0x2b63ed4624b3f4d8a69218ea860ea90ab9283bc9492bed462d596f9054a65361534fd3792a6c92bed460859faac13f4dd4e4a84a8e0e11d4c8850c234a764a84a8d96bd17a11daca6d19428a31a52d08f7ca1442af64a16a90cb42654642af60e20e8d28e850c25a8f242a6596b3)
(k 6 10 0x55c9455c1c41e3a1de0a14d8fc9494a9b0712593b2e42a924e153571473b928a92d596f90574855a12d9292156aac9286956996579380f27d2349bab64b2124b053b851cb48fc860eb3)))
(k 7 11 0x1fe0a4157a2f48fabe0debda9c755647ca96184b63f3529e07d264ada7cd42e68f258fc861626a3c8399e72b4eb0c85a3aab10561ad47983e9218fcd51d85aa44d4a592590c7c16a429d67f2d85acd1f07))))))
(br 86
(br 130
(br 119
(br 125
(k 5 8 0x14595a67192672504f926a999c74479457f9864953f2719612649449d853f271614fbde7721)
(br 71
(k 7 12 0x49c84f11564999e4ac2ac93a9c9d232b891d0c2a4fb114f849c1e3ab511d7f93f3309695d56153534989dd5c49a5a4cc939dc9d3e50c7f2af337f842c9c34cb59f2507f24ce61dcc7a592d0ad95e6b1112a5aa4e4e4854925691abc83a4de2c3)
(k 7 12 0x48d27474eeab2bc998ce7b861d152193a7c970ff33d2e494b55588b2d53e1fcaf27d8647126274f14f9277f84e952c3156499864ed2b49c674fad62225a99bfc9094f96aac49b0e0e17b2d0c7a8aa47fc8490952f19283d986af0fe485273baac55cfc6189726a909dd565442a64f454853e79a19f425e4e25e0e49ca38ae3fc948eccdfe24f251fe78ccd3eb3)))
(br 99
(br 125
(k 5 7 0xff33c33e7eaf11b7f93e0858da6c9f67af424aff99a564c5453fc47b3e7f11)
(br 89
(k 5 6 0x8f132af27eab0f12a4859fadc93896c94b58d8a9c1e66ff)
(br 71
(k 6 9 0x9f33c9196e2a6b54959e799872b216222b567c4c4b5324b4f625b0b1a45a8d23f03f999ede627f6b25aa4c2c7b5b834cb48aa4e9d0ea349153c469999ad8707)
(k 7 10 0x12e5a9870719f132360d3338383f8d2f333cc395de43d87b27e3633cc32dc6793f33ceef39591b898789fc42c7b30d5e9d29e9727e3d8ff55a6e0e7d07f33e462dc4593261bce5616f3f33e2626c7ba9e9d0f11b4fe9916e55ad457b0e0f31))))
(br 89
(k 6 9 0x4795f0705aa3e0e1325ac1deeab21e1f7537ba7c65a2a1567d4291b23d5224b3f41de2b712e4f87db0418d5eb52a492bc67e22b33a4883ccc93bec4f8a934c9642ff)
(br 94
(k 6 11 0x9727c578ab3fd3e8924a7f33c7f85bc3cff45865bfca920ef14ccc45796e4c9ee4cc634fdfe4fd9e6b13e4b85b99e4fc6c4fbfc839074daad0a3fc4db3d5241de27d05bc85fe25685126a93059efb)
(br 84
(k 7 13 0xff1459a84997e7e46c42c7d3b87b6598745879feb70ee7d8a2cd5961453eb2c65a4e1e7f888bedee9f10b10b3ba64c3a2885c6cf1126c3838cb3ec7dcfdfeaf0f3838579edfe49d3e27d0b10b1d5b83492eff15e7f9e62bd325ac1c26aaf3d907858858eadcd61ec42adc9f2667d9a5ee43cf7216a9c1d268f10a5789f9fe9b10a8f92816e7d9f8a29f6568f5a92b46df6cf)
(br 79
(k 7 12 0x19f1332c4561e7fa4e47033ea6b530cee898ff19e7f9e35716b274d8ff65cc47b8879ee9d287453c4ee13542c3cff3c490c9d3616f35899354849aa430f29eff659f4909119a83bcad5b42c4d64e8a90a5712530c4a982a2ad65693879fe0851f53593ad59e48d3307d5acadee8f1fe4d44ec84ff93826b438aa433b445eefb)
(k 6 9 0x1970f11e7d8b765bdc7d8b765bfc0eeb733e8623c1dc9347b0e0e3fccf7d84b49361c1c49bdc2d63a49d86b70935ab3e5695)))))))
(br 142
(br 103
(br 125
(k 7 10 0x10b1b23e564dd3b90a544dd2b484ee4ad131ff215b9eea91fe1824ad4c9309542adcaf9baf4126a92151b4a9629093723deeef03dabd321ed2a4f983057aba37530854a8f24de427b4d850cdca5c7d1ec7)
(k 7 11 0xda2571354d14548b113f137ecd444cf77e86d15642227455484dcfebd0d68f91ea9226c78a847aa52a990a15e88f63847c6e5610b1b77a3f0913f54842af447aa54611ec14ac944991e2271f0f747cad3e27c8fa4c939ee44c52e6e899ce7e1f6568f548832649525a44e2227d0a17e3e8f63888a3c4788f46d2695056e771147bdddeb5))
(br 119
(br 123
(k 6 8 0x22c4ea5c4ee8a5152e47a4c47cfb4e93b47933264bd0fe23cfba2cedfa9f1fa8f9425147f4991f4fb0c4288f9dc8f5a8a116a8f11f1f7e8972848f1fa8488f5ad4e0eab)
(k 7 11 0x57b0cb513efb1fc618c34f92d5591e7d8c38f93b26478af4fe0ce8dbec4c8735a9868f49a547d93b2acfe4988393e6a3ec4ca767f24d2b2126e6384fa764e24ccb255e22ac3fd1655b1c3e88bab8f193a7d0a2848527655c252eb1))
(br 99
(br 85
(k 6 9 0x12aff4dc17e7f1312a12a5f1dcb17f909264429f4a13fc1c116b17f8853facca49074952a50e2641dee30c2fa2d631f)
(br 94
(k 5 6 0x8b27c50d1f4a9ee7f11f4b916116637f8972556e6b)
(br 76
(k 6 7 0x28461c7c8f15e9088f2dc9f8988323c777ba74142554564247d1115420cab157b8369dc78c7d2a7f)
(k 7 11 0x45962ff08f5a9f6459ec2d63e7da7c1ee834f91e4ab0c4e8b33ed0790846e433747c23d8707358fb41c61a6aaec7d62630af9b8b12563e242a126c9522c929167b7f92b44cfb22623dee455624ac7d3e4ad474fc4f9334dd1e44d176b0f747a272326e7d93724b3f8393f8998d6e0fe9d23e8b1f68fa7c3ca428f1158fa55874d))))
(br 123
(k 7 10 0x59aacff1074a8ab59883996932ac65bfd7a7f1f6838ab5990728acb17c55ace7e32dfeb712622cb3265fe4fd3b0b339a656e0d2b355a3c3f4ee1fb3b4788f8984e9567f9dc4ed3a7fa0c4fe4644495bf6768f8f847d4cff2268f91eab599452749da3df69f)
(k 7 11 0x1e29f2f4274f14f97aa313f1304ad268f4a943908fb13eb358adc236bd57859a6446d5ebd858af618494feb323d5623c9091e9f88faf932a910957cab3facc1ad5e21321254febd5bc1c4796e41ccb31932494b528c952c4a292a2662b495985bd4d3f1164fe4aa30b73fa557a4dcfb24e49d3f5bb2c618c34ac1e42ff)))))
(br 146
(br 144
(br 133
(k 6 8 0x2a4bd0afa5b1c4ed477f92787acc1fa97a38a909947c9e1e15259abc11e973bb3c9f2b2b2b1e971f)
(br 121
(k 6 9 0x9fb1c5498e4793352d3f51d5f070a9938551849daa66ecf0ee25ca95097a51caf152a1152bd83996ff29a2a60e0af4d1e34707b2367622e8eff4b83caa55e12a3ba5c3baa59f1f)
(br 157
(k 6 9 0xb33bd371f659adc4799f27196478551a47f598a97dd844c8b315e8f30847b3d522cd2f091062bc299de59a5c2a4c68f4688f12e9515e4bbbc7d9968b3d89749d3f1f)
(k 7 10 0x99c9c284bd99d3c9695b8f867aa67e27ea79ec0f2c78fb0c2a4978fa7e674d0af284f64f8a92858627e3ca6cc7b289726cc7968147639b9639698cb29e63f4716618e63152639d4308fe35a6454b3d4222c7f25d1526e93b044b9f64daa57a2dd9753))))
(br 74
(k 7 9 0xb711ec71724d86947b3c47bbc565de0ee47b0c9f63c7c4788f0d647c1d6e6388faa4b567bcc5990f33c47c1d1f9a8cf2cd0715daca971f63c2c27d0a33cb3cb51f63909212690d284a1484a8a12f09acc7dde0c64fb057aff)
(k 7 11 0xff078cfdfe08a61a8488a3de63fc8f33e16c724685815e7d3187d3acfdfe07b4d92657cfc4690a8f67aa42a4c19faf430cab778af4458e4253e15f0b27cef21688b1e9648cff4ec3fcaf3598c85a127527631d8691a162bde74b549e46784fbfd660ab8799e33e4e9f9a849a3c9f27e1ed3647b3d523cd0b27c454c246c91a16b942abc2cd434dd073fa7eff05784891a6e367fb3d7aa3)))
(br 138
(br 127
(k 7 12 0x2ba2c27dee990d22648b4f87ba5a9e84692ab31bc249916e4d8f765a2cfba9af43ee3615c7b30e6620e59cb4bd0f64fab21ecc383959a1c7d2a165a1c7dee2747d9b4599f76b58b1c7d91f07f1ed6efb9d8a793efb9988b047ced1661a671f798b3284658f65351a9915e508c78fb0e0f21)
(br 121
(k 7 10 0x1272b4aa428f0a38ee9930e431f08fb0d1e1e2446a68f5484cbc4b72bd7b0712b3f88b116978f8992d48b2a51ef7127a188f1534f06b3dd7b092d6568fb3c678cf418f74784c9fcaf2121ee8496b434ccf625496a226b61a3e0ec7)
(br 136
(k 6 13 0x34a3e1f5346c196479f6a31f6b1879413ecb18fcd4678a2c3d079e8cf51aa45b8b155acc28d72bd0c383891c7cc33ed62c711e11fa2bed3e2dcab5997a47d8ef7)
(k 7 10 0x1969f23c5b823ea69f0bd5c88fa9ade870f1fa8d9421dc3ba6cb5a191ecf055b3c9f898fd08b5b8b56784cd4d3f4347bdc116bd4ac7ba7e8613f357ec7c33c9f8993644c4f99e9b5087b30d2733c50d3ef7478f72c427dee8f16a9ac4c50dee3dcb19abf63ec7))))
(br 126
(br 154
(k 7 9 0xb313e47b1c9bb3e270b19e2c5de44def110c7588cf8995f7b85aa14978584bc849b92e5ebdde71f2261ae6e0fa47c4d8e2868f2c25ec4dee778774dc89a5c30dde156770fa8f4fbdca78a1b0dee58b1e3f23)
(k 7 13 0xf72f450656c718e41d6600fa47bc58f419fc4e5a4b63e12f1f31e430b13d14f47c858e12eb1186f7778a0b1c7bbbc3dd8e77a2d0a047c652d7bbbc969654b63ec75ac8c5ea26678b72acbd7b889c8d2b47d8e514958759ea8ab10c3a2823ebab591bdddf11))
(br 150
(br 90
(k 7 11 0x79adccf23e679ee11ecf8888f47ca1a3e9519f1311147bde6a9f0af858f77facc8f99e9184f97255836ae4679f51f117bbbc8588fc8c59a3e4f91f0b3cc91a16cf4a847c4491a22857b867c8c2dd1e4f92767c2e26c7)
(k 6 9 0x23e639e68b19e7fa7e5182e51627cfb3f7b8678d72342e26851e63590951887a1491c25ee48d0b28660b3e27350b90d6553f8b731cf318f0b23eff458c142c839de1adfe6344e1295))
(k 6 8 0x3dc5796e3dd1367cdc7bb1c678f755889a2d8ec114f899961f4998582bd330747de72110742e42898f719f3744e4709)))))))
(br 94
(br 101
(br 91
(k 7 10 0x24c4997c3c49d82a7c505094ba9e12149aa45aa767e23a874844c93b053fc1c94a2610a9f2a49d82c3c4ea4a8a89d1524953a6b9e9151324e95325908992743fa7e0aff13f20e7f8e85aa13712127f9487f25c4ca15721fd3a09996cec45c9dfef7)
(br 79
(k 7 10 0x24ec120aa920a850851f60b1b0fb3ba748d9e223a9924f253ed3a11242b0442aa4998874c9f69d3c60aef22a1534713b27929462142ba656093a42c94448893fc550e194929277d9dc4293a24e42c94fb24f3160a243e87da7885929fe0aff)
(k 7 14 0x11f146909fd1d29f0511f4e9e25cbcc205465088e97d3a2e4a98829043b955099497371304509727f4984e85062b1f5ca5de6f71054b92305ac46e23fbdc7884bca5525ac15262228ead426566305095091d4ecec6093a5ac8d0eef04c90a4ed3d8aa8cfe20f1549492a2a8d20f1d212a124a8a8751f56a9b0d24e91b2a654e8f272b8585325ac9dee0cb6727f073fa8d0eff)))
(br 89
(br 91
(k 7 11 0x44be483c74ff1ee878954544f62a28d2192985ff090fe4ad3f7bbf4518ff4d51a4c9071fd2af109a8ff92a8c9f4687f9ad321ff25415120899da7e1ae6e93bfc3fbc52ac113e4a81fd3eff2acfa116ff43d722043fae6560ff5ca8c9f3b8519d43c67e4cc4ccfdfe6b07d4b85cc95095185c9f52a7f838c122a6924a3eaac731133dcd22e8c21fe691862a7eae51285)
(br 127
(k 7 10 0xaf3c426d0e4aad43c60a3dc9b11b30a25078a854461a9a1cf75aa6425c8aa1c4fc145abde2227a82a5c4d9091ac759ea1e3626c4b8d6494ff050fe951253f8ea8783a144c9f6215158484fc545c9078aa1285928439d56aa308da1290a1d2a07f4a96a870853bbde3a0753b8854d9120c242d1d3f15d3090b5383a1e4a132871074a9fc2b90e3491b4fa260ac1)
(k 6 10 0x43c889827e9027895912b3d8dbbc7e844bdd823bc898d91f78a7c3f446d0ec17789f112fd112c17b85a90a871fc1df5342a5e0eab09f2643ba8d5e57c90c7c4cabe0f0b)))
(br 92
(br 126
(k 6 9 0x79a0eaf2dc7984cc7e16c70fb4c92548cfb47d36cf10b5784b9170b6386b5b8772dc9b06b10b099aa5d9f1310b4c8574283090aa5c960ea307dc452942879cae2af7)
(br 91
(k 7 11 0x4949587a0a9d48442c2433cd650c549f95e21448e9b158799e4fcaf1154289721612cf35c4c4d44c94315308950ee997889925484a8c5197d0a494254619e942770ee5050b3f9213d94d3b072424466a1ee0a264851f34d05f4acac1bc7b4ea262afb)
(br 81
(k 6 8 0x115a9c1c3c5218588526479c25ee42442c95fe970fb1238a8c3254e89b41c85a46774c842caf3723e7f9dc799fe85c1d0aaf)
(br 121
(k 6 8 0x41c7bc7c82a4a20a92a6ea6ff12e2129727a82a1536cf22a4fc8312f074eb1c929258392b09990c1e0aaf)
(k 7 10 0x639de9d20a25d563c6170708b63913578ef5588b4d87dc147dbde2a33c89a0aaf10524d5e4db1c3fdde33cef4aa0a33e26978d857936ff10557c2c4cd25829ee4aaae0e850f74944e906936393520f151ff251fe77c152e4141ee46c701fe0a57a9bfc8aa2292b3d3641d25217130f685c155e99)))))
(br 119
(br 74
(k 6 9 0x4247f89363ad44b51d5a82d5f32d07d4253e3ed0919eb58ecf50b1b08ea15563c5092d5ff0714343c94c7c1f3254f64f1b4253ec1)
(k 7 11 0x33c48d6b1141cc110a274a988884aacff839827e8c12149d03ec4523a5aa64a13a8dc8c8d9fafb0ab3fe0e609f56a871521f49d13e3daa4b5889231acab863c8ca9c9e4b313ed822d4306a65a8a93c4216a6b53eaac8e93f4ce4aff83c1484a3a48dfa42443d0730a12c121283d2e4a3f5eea1))
(k 6 8 0x111146ff31c7e9829f22a54827d8f2560b3c1dd825493a7e863b0463aa47fa764a204ff2744acff43b1e2ab7)))))
(br 90
(br 101
(k 7 12 0x8e8faf713f43cff02bc161e7f9f5164990513f8e8faf747adc23a8723af77facc5b8b10ae4b51d4968ea312d44936877f91d2e4ff22a8e93b7f87d54a3deef911d0f78ea74968d64d81b51a8e985274ec8d0e48d1d2a67c89923e3af72c45888cd4d1b2c6467c89924e8f24ea3bec56eba8da8a7d8ea1c54d3aa287d444995c87bc75232a72747c152602249b47c9caf052c4969362351d23ab14ea1dfeef)
(br 89
(k 7 11 0x44bbc15e0a8e92741c88a1dde3e51d1132d1131147d8e474fd10e24e5747c45eeab1567e819c8f559f6229f132379561f4b93a93e07ea251951c7c15d473713307578414ee44a64950de8f63c2c264ee25a7d88851c95051ee18261214f951cb426d0a10b1b494aec451e216af51cf4ea0af51a344a9473d1f3150aec46a70511e4a8875186095e0a23c877bcb512ff)
(br 92
(br 99
(k 7 11 0x3f4859f2851fa7912d478fb050932bcf612a7b1274ac8aabb0788bcc47e9641c8fc951193c2c308d642e3e1e622c347a7447c4aa0aff3d9113f44291f0549a6c222f711f054e847c2c47c14f719e46d269596847bddfa99)
(k 6 10 0x5f49b0ccf0a1cb546455117b82764aff57847aad9ef912a8381f24ed5336a3d56f78884c95d4795cc31314b536499274b55622296a3d87078287912623d56f70c324ccf2ae7a7bc45faef))
(br 74
(k 7 12 0x1fe8d1271d23e0eec3359051379da3e5ac4f6d33b93c744766e63c8d264148d3e40439dd15274292749c759e8f1fe6788582850d0e47b0c93a7c4fb3e5ac11f224f2310af9968958a99e932930438deab4ed2627cc75884eed33d67a163b1b047a5ac38285593249cab47a4e3b07)
(k 7 10 0xab3f448cff3a92309383c7483c45573d1fab107d8e87d48dfa3f69223c8dc8c7ea0f4b9684e8ab3e8f91ac4f9f65a48dfb4b2464751e7da6210755cd4fa1fe5591e7d54cf622870934b44cdff574798213b311525893e7d88824e7d24f31a9aac98a5a99bfe0f05)))))
(br 126
(br 119
(k 7 9 0x4bae427d663c49758c7412eb14993e194b961c4421d364b8973c55e4d573231863c450aac78ac63a2e47325c1729765cd44752e55c96469d1720f323559232acb313322e46b99e87d156b313b888ab91ae5ee236958b97dc444f89f5989f2ad431d11d508cf5c85c98e55d95353ec8d6285)
(k 7 11 0xb765879c5572f7136cf14725d969f18645406b95bde3a855b9254d423f4f9a90b47e4a9711f919e71507dc459e495133dcb1919371ef2b79883c9616855cb1c1fcf75b91f16f07256107a9a855611f2b5bbdd0a47c5b899a3eab42bde2224a891564c8898f8999fb1c264ee5083a9bd5e1f5330de57a6452e6b2542c1e16b3))
(br 130
(br 78
(br 101
(k 7 12 0x162ff0ca3ea3a58adc3dd1e41cff5791d23a8f20e87a4ea28b19091d959f56ea926a909210c69da6a90d14fa2641de8f250851856e58947549f61e3ed257fa7c1ed1e20c7d9dd3e1f47725c23a994cc7d91a1c8ea4a7dbfc43c3fc8d333e9f69f578fb10e4f92742a227d5884c9dc8b242ff16212f2313327a9a4d72ef)
(k 7 11 0x23c478a93ecf711162578a990a7d2555624c8f61c1c61891c44b12ad36c116e3dc4b44ae5ac347c1c3b926214c395add2a3dc3b895a3e5a57addf23cc42c6c7fa0eaf1078a8fbaec4448cc32de562de2629e7b0faff42c47b0e0f2d63896bfc4b51ec309324e918627bae88f61c45deb9))
(k 7 11 0x3c45192b5b86f1f49930e0e33cc7256b703eac58f0742cb43fcf70f73ea3ab741c44a1e225ff3b4290f132ff099cac5ca250ab716e639fec11330709f7890f3fd0742c965ab31e225a8ebc55611e9354878952930855986d215572d83855d3e854b582ef))
(k 7 11 0xf918f1110e46d8eff1527fa2218c877c91d3fc7bc458eb70ff1ef1f7984ee4a2de9aff0f74788f8fbcd2a2bc4294626ea32551eff08f79bdc3ee221ee6322c77a69e6b77c8b723f2314d4a89541d0a5b932ff11f3ed075891f7bc44478953de0ef363ae47b88f21cb17f90f27658bfd6e1e67fabc57923879fe264f343cff3dd1e50add524751147c4593288c3c49df692bfd3ecb)))))))
(br 126
(br 98
(br 119
(br 75
(br 139
(br 88
(k 6 10 0x5311b95a0e0ae2f9b67a41d3d224ce139229c46d56a4c8d8ab838ce0f22acdb3d29abc49a8422e5214d02267394f5f285)
(br 124
(k 6 8 0x1dca4a242bca665cac1dcb957844abcce2cca52e597510ab4297a50996f7036a94674985310267578b942849ae5973d)
(k 7 12 0x4b483ce52b3dd291565792665cf42cca4a06e20ad5eacc6b24c41ce2aba890719de2451664f55e126af294ad78832deeb32bd0214b54d96b327aaf27aad2b8ad127072972912642cf4f755d04544d6508775788141d6644cf74855a44d213dd571d040accad0f136902ab428ad4994233c49cac2e65307156246522ae828915678ab57b2f)))
(br 127
(k 7 9 0x23f2f2c45789950c84504c23e9412827d57cf42be7a92a5290c14998ee4855b1d2529e9418e899a5e592f64a2bc1ee664ca86430715558a5e282504b2859e9374be3a1f248abc4bd22bd2864a2c63e15a7705356e669dabc1ad5b838ee56a864309)
(k 7 11 0x11d2c50513d8da1c47c5e8bda9c1e3aab059a1c7caad0a21d424ad0706b89a0e569ec56aad7a2570915b1d1624c95b0505ed4e3b0749cbc4de3a4bcb18f83e8d69315a9e962850ad97af63621456af626cf056c866e19f21a7a4a07d78a82852bc2bb2e7a15a58a4caf06192932bd14a3c55a1ed72cb82925505392bca11ef2d47e2723)))
(br 87
(br 120
(k 6 10 0x123276ff14a1dd23472264944f683217f9f2829f4fb12183b0c438791ac2298cc32c4a9a8e874893a06735d4c22ae490bed2717)
(k 7 10 0x55a1ca10ab9086758a4c82851286428f1212055641c40cf4585030511722f0740ac43e91740c852645c61c842e62e55c4d424851312611e7711f0761c14b3a8e89c8c408935c8ff1748ce440a8248c61c5c918c38ba1d2228aa0c253916961ca48b840c5cf949cf56213d43c8c2750e55c5e2685))
(br 85
(k 7 11 0x4bc4291e133713d8dc5c47d492253d97bdc509173de5a414f75ec1c588ae2147f22c2148e938b844cb4857bb3c9e8f222c79908a9a96979fc851e60e15323f3b3090b1d48dee8f22e9291b2468dd0cb31ee96917a497a53b081865a6d25a810c242af60e214939ea1c8e884cde4210278a4aa1c1646475213de3e1e47891f2727bd2532538b9214a48294110950cddee286431d27aa5c5e0e77)
(k 7 11 0xf945e7a90890a72ad15af18288120ef126e3c68e839fd6241421c8d99ce678a942065e82ad445e0aad67a4c5889352825ef149c5d5a242a110549ab4ee2749ea0e50ac50e0ee43c24524ad3bc1482a5e909214be3b0747b0c3c54a24447cae83a3dfe1cc911618d9fe6122ef12367f84f4ca618bb2c25f075ea650eb3))))
(br 124
(br 137
(k 6 9 0x2744d90aab09b428ab1bd2eb90b92ad0a26c8978a8c1966f4b884a842ad430b47bdc22442a749b2ce0a74f8b8c626d029757844a5ca30309ed3a42a6d7acf)
(k 7 12 0x85519365087747828ef144a8c4853d30a94a143bfc658cb4b92f2c42c57265cf50a1dc9b050984579627d3f85aabeb73714657887204b142acc8b86f2d51e45c5196240ad50ecb7f87722e9b0935c96a28d5e58cdd9e12e5193a6112b4ba0455855a3cb34096285106116ab47a8410f377fb2def19))
(br 94
(br 103
(k 7 11 0x970f18b9372f22e12985c5de222e913c536a307891256c5e5e25e160f6af3b87b22f2f4dc8443a2e2754622430ab5210a635c5d2e20541484a0cfc4e97240c5d37130978f18b99d4a5691d41422cae43cbcab8a62165f174d9211219bc750510a78cbc908f197c5d5efb)
(br 87
(k 7 11 0x43956a3a16a309192848a8e2e2baa3848a309b5ccbde212f0b0b997c5e431f1fe28f250ab92c749c92590a8278cbc92bfcde2445590248ce455925378a72110b4be42948694bd0b9cbc4204f13789b10a7122557418b87fa46130725e454a0a1494a424a65ef110a2762a78a1c28e8a214f197a4e2efb)
(br 123
(k 5 7 0xa184aac7facc55c1c4bdf683a1c7f91d8b90b17255c5e2626e559732f42e0e97)
(k 7 11 0x90a4b4724292d4c55c74559214e5293f92110250ce63a2ac908be2464a7fa0c5c17292c863f0b121558a0c5c8bc866e1132128448942a394939424226da424be92c86a61bd17788912848bbc445cbe1ec7992c85732f0614d94922ea31672f07785856912b397c863e22f1d4bc52d43093c44bd3f2f9092666e9292565c8454e127884cd37aaa849b97c4cc89b69d49793751ceb2590a5e0eff))))
(br 89
(br 127
(k 7 13 0x2949123c9b85295e7a870971ee26547371473b3b856d22870409331d9ba5ef71374392eb142842a445aa2e8122a4bc855e0b19ba1c43a941854a8f1ee22f1d2c50e9165c6425d621334bc5c2168f7892f21968a0a14f113d2a6a3206831710b92c855e2442433da9a6e9fa1d970709da5d623c48ba8c4cbde9226e97a168f1372babc9d86fad8849335b2b93b53e1658a5e431f)
(k 7 12 0x8faac1fd2f968b9658214deb94745cac63f1705c9bd0a1025cce5218f837a148fc851f0b11e409e224a5ad252109737c1e16087429155284495cb94b9c45c89ba94b98a8892e52f210a38f8b925c8531894a144a6725743a44658874293644c97c7c2bc652e8110e229210dea344e8244e16f18babca488fc752f5588f9969723e2c4feb90978faae2e1568f12147c1e16f7))
(br 139
(br 64
(br 87
(k 7 12 0x1732b0cf370ce1c42ba6e5e05d41cbc4dac5e71f0771573d25e9e921a0d4cbe2ac93126439ac9b1dc9ca573d9b81c4854997c9b5cc1c19d2621c932b4679c8678a8b1525e22c41ac9b94cbca29233d42bec4d86b26d0a26d2e78c4c2df19284124de9b9c83b8d6b51bd0a1bd2ecb)
(k 6 10 0x107156f70f755c9b8fa2647e0e44c17e3e4d9964bc90b0d43075c91f08f8a65f428c34985c94d430758a5c9796213aad4d855c2c2b5372f2c63e2b44bd6a1a55a937d85690a9b25e26cf))
(k 5 7 0x11f3ed1332c30e3e7d91f32d2eb9226ab12f484a3136b18f84bd26b92c5f6cf))
(k 4 5 0x1dc7da851f32c919f625c3bc2e3ecf))))))
(br 119
(br 86
(br 123
(br 136
(k 7 13 0x22475424fb13d4f8cb49c5c49b0c33c774988b0fa7d85f619168522e4bdf6734f84b521aaa6a32c53a2c5d2e9d1232643e94a849f73b4f9234bd9e8f1862a69da4697d548f2771f0fa8fb2c3f91efb49ae408552d74216872f4587b6789916230ced86c70ee2993d9189f25cb2a6a509dc7b8989755c7b8f88b25c458ec6391f5552e5313e294fe4bace5e11d9da2c4d4fab527697c251eab)
(br 139
(k 7 12 0x5443aa84c11494f54516b6149896c6484cf54907f24c859e91258d153e81077498c12c53e2c52e90a744b83fc7ca896290d54fb1512c521aa97c5aa0a909dca8a4254ceecb49ae43b854cfeb39787725e58a5ca6ab)
(k 7 13 0x9950829aac998fc6447d5610b39275021344e549559849d508639849d90852a64bd0caab0c34249dbece62ad2e5aa4c38b3c33d1e30ccf6393b29335294b555986a24eccf12e187194250aab58c7495a72a48c39186199f334ad232922049cac5272f8c89d984619f69d0935c98f3917255a5e4305)))
(br 88
(br 75
(k 7 12 0xa641a67550b98ba121fe18d578b91c7face665050967a145c89f8487f9570916717428594259f1110a388b29313a485fea113b2ae227f923242ff999214f48ca728e92f3ad54298932c91122d1418d7255cd62e13b7f88555a7e131f)
(br 99
(k 5 8 0x3faac8c92f48c529fe22474a11391f6f13f8592bc468e48d393c451539576321575d88a163e8b)
(k 7 12 0x3fc8faac4ee221f693829230c34248f1f55d1c7f9054995707081509366193d47c83d1d2622242cf51f55c5c3fe668f87898c8faac55e127dc141967d7899e8e3ec1267d7889dc750a1f4ab9ad5495861214f1aa89d8cccc4ee3a4744ec468a3c54a274ab9ac7c1964997c659f60a15c7f99ca297d0a0ce2bbfd4b3d8ba7c1022bc7d36465551564ec4455e2e33c7c16c838ba153ecf)))
(br 103
(br 60
(k 7 11 0x8d212a09a47b0773ea3e1dd1eab07dc449cc7d8e23b494449ca471f3ba6c1453999e8e2231fab814b2bd4623550b2237113ed244289a9f4a588cf44e9571f8ba7c1a4bda891d4ec8ed2446d139aaaabda093b26b1f9092f27b092cf4113d428614f54b3b11f4f6124c9d62297)
(k 7 11 0x3fa6c9306d0ea61aa88d1067524a898fa5c26c88a3d8e47c09d1b4d3553ac4488af52e1f627a309dd171f6c742a6c444fa225238fa5c9f1311d4652fab89f1f69b24c4f1117d93e67a389d073aba5e9ca6c4450a1564ec44fa9f0c2545113e9397da4e2e2123e9f69b23d8e49422e7722e932f4c35128650cee185272112f8992f8bc452f05))
(k 7 10 0x2149713e173054bc8444e3a164c3077a484f9deaa44d239e9f4a4a42b982bc41e35d4968e4b92f32e2e14aab3ec92bfc2ae6a52c5d1224b2309755c5c8b98e4ba76260ea5aa6a13f1713ec34292f1109f8ba3a4764af10971e29f1572f8b82953efb1452953e2ae5f1788a24f31f))))
(br 92
(br 103
(br 77
(k 7 10 0x45caacb44d4f24892e78c7c4151e9d111aa93512355898fb82af45e87f4c88b12634b1d1ea52527c92f5243e627612133d408992729ea525d48897a0b1778897c242ba2c5565e990ae2965797bee2285)
(k 7 13 0x2229d22278835c450aa52222153a2148c9a54a8f06b978f720a6121482bc53a1f72f18e5854f08b3c65f494653d339ac465ee8f52a4c22658cd5054e89e91782bc41b4f94248ba3e91a2cd6b14286b058a14bdb094c3e87d49c645886b1c5273d52a5c25c8b479112648d92f898778fc244f55529c5d0a3dc571dc3b91925f117ba3d6aab))
(br 123
(k 7 12 0x850d61ad96a50b142858a14a53398d2f1714a42890c14fa25e3591ea58493208f91c65115a9050e22326735a944be3283a152e09d90c15111052148ca7aa54bc5d96930a5339320cb1146423542774283fa943ec6b5299c9921526c310725d4a5a88916719155919559794d07059c665e839fc8f94277429090f984a149191929311979197cad51eab)
(br 88
(br 66
(k 7 12 0x1f483aac2aca18bacc1f4538b8fb1f4573d93d1f526af0fb5798644c4ae8f1146488a33292331f45830e228fa366b49b1c0af5d91a528f855cbc8dbfc9ea5683ca51f8488cc166620e2cca7394644596650ca42bea5aaab3c449a9f2458db57359571fc37ccd673d08933893112ab97c7e2e97)
(k 6 9 0x1291971710745c674992330c49cf517789230d693127174bcd4414af7892e9d1362856649878a2cae9e2936384ad1923f3d35a4c3da852ea5))
(br 78
(k 7 10 0x1f282a3c8514248cff1971741642970979fe978da2621521187358b92329317061a3c7ba4c860af10c38c9fe25efb07963b0e2230c4bcbc4bb2e2f1f22e45cc39e897142859788b9867314a979088b4ccfb08563b0e0b29)
(k 7 10 0x5ea6c9796aab16b23065c84c75296aff0cb4685aa6c4baae5f171177da5e23e7a5e86392e6b1f6795286b4bd0a264fb25e31d86a511e7da160a187111971718630cb5918c38b9ac22cb5638a54b863ce49722ef13ccbc45eaa31cf11969752c863e93)))))
(br 80
(br 123
(k 7 12 0x2224bd14a2af44f88fa5f1145d5685097a1c9f21261a82a2aac2f90e3e9861f4c3a2ac50a12f59a1c9723c4786194a7c2cc6b97926c708b63b0c2cd0e2972f1335327ea5a82613f89922d1eab52c64465174393e48442b1d62036c8d1707d36cbe325251d3b95d83a155645d7b55)
(k 7 12 0x8517a970459861acc2a527452c640c73092e935ec965e296432909749986274ba0ab24cc3638cb19e2e4ba96420ab8ba26271f0610c29710e33b1d4a1ff093ec55c5cc30c3290c340ccd0a13a7518e424c3157174ce3283a16aab1))
(br 140
(k 7 12 0x974eabc0c789a0a7d6792142497c5e3eab12f8fad44b87d3e44593a4b96433a2e4bc7c93528932bc8bc7d6ab110e4f9ee2755e10e9d3dd6a294498fb22f1f4fa145a82d5fe8bc7cfb42a2562cb13e2165e18ea50a50fa9988a144c865a1d4b1712f47a2214a3e50e6110e3f9943e4c27d111979f28942aac5a8979847ca250a9f7b861244cb0874b88fa667bc24559853e2451213eab3ea1562b3)
(br 146
(k 6 9 0xf1242ff0b37887899c90982cb4f89f12eab3c65f1710a829564bc82bed7a45d2f4863e65a4c48a42608ab788c14847fa0af165a7410b1f0c789871244f1829f556504913044386128285529c57acf)
(k 7 10 0x853ea3eab20a7d8858babc8f8c788ad43eca2c5d5e0a295ca2c5d3e851fea55888fbfd2345c8d9ff115ab2c1ef114153e0f7a0a148fad5562145ac7dfe305452d414d4565a941ee7f5593e122ab58a162eb3))))))
(br 101
(br 123
(k 7 11 0x8b4eadc7facc1f6b78b9f221c41d2b3fadcff5988b9f74513a7fc548e91f4591f8b9ff555ea845ea2e25de620f3f1fd6e7fab45ba0a799157f83fbfd663ccff1f6b75e810339081a2aaa8d8fa5e2e7cae4294ad7f8ad1378496aff59847cccb516223d4a5abcc5abfdf2294b5274ff15a3ec8b4eadc3e4815b8de8fa5e2f19)
(br 143
(k 7 11 0x294b3049ae62e9716a4e85aa8b3d16b19589834ec8bbfd66af0892c47fd3cfb15e4855a113215ec968e4b8ad090af42ba96521214f6233b07914aa356d2dfe892523fd4a10285508ff2047fa96320be852469dbfd5ab10c1448a32c63228a90a325756a762e9f)
(br 131
(k 6 9 0x1bc285624545c943295eadc37850a4c9d04296a4f49ac56e2742d4859ea32b157c5c10543cf56207f50c557a233534dc9b9fc10b1922f3d43ac566ff)
(k 7 12 0x50a4c49a2a9d00e6ad2e50a5aa4c9d8cac47d93a10ab90358aefb9ea328158abc2b9f60c12f5f72949852cf446df6ad0599428540c6562304515f6608fb25266929f6ad03096259999297dc653a9f22e21c50c5c50af45a94a235e21fd42f928e4e88f284fe51c35a762e2b443a94bd2744697a7f9bc862a26e908a1294b57cc544dd6616e43a14b57c8b315e6b0d7298bac632ff))))
(br 125
(br 92
(br 103
(k 7 10 0x2dc578854d85b9a4a4a332f23526214234ce97a4c4c93ab745c5c3388d4be2e4bdee568a99539792f8ba4c44a2d6e414429e32f035cbd271757897cdcab8a60e62ec44b594e5f174daf417a57c86a623e57c851a588f713a52c844294ab19488f274215023da6e0a47c9ca766923e7b0854eac622c7)
(br 139
(k 7 9 0x851e29d11a4ec54b124258a528a894cbd7a931124148ac853a0fea10a68b2bd62c726a1272f10ab19488b24c53d862b485555624851a7f8aadc296728a85252951a15022948d5987f22d8e08557d166f129a2a0a2b48d8a9490c32c69f29429fcaa8bd829192ab1142cbd6ef7)
(k 6 11 0x854490749af65eaf3dc829057b84bd0ab110af759808b4ae0a42a4e532f22294842c465ef75eadc2c6524ad297b84ea3d86c7)))
(br 86
(br 103
(k 7 10 0x414e241a4c9c846ce67a41632af125a39217b826e7b1113ba2a0441a7492c6e2e9f09327c42a6e3626e9b27ce6474898e71126e308e721b08850ee4993e7392af447e267b9624de42828af23e9d9069f17a8faae9b8b858c7cb693d52e3e9da0c4d89f4193f47c4e22c7)
(k 7 11 0x5ecbd0704fac65eb716e1619d890cee0a4bd3b88a0d134fbdc8f93b27d1f5889f7b8898b19d93b61c7c61a26f788851d3eb1256f782b1c1119e9fd8e1e33b26b110853e94b3d4f82de7688b1c9e9454ed061e33b92a7c3596d4dca09e290c94fe49abe2a08340a4c1252ba8d3a1c497c4c5193b52e5f2578a7c6193e22c9f58b1e3e30cb712f88919408834ea7c4fb1def17))
(br 80
(k 7 11 0x17ab716e5ec1c2dd3a58b1c4f98e18e12f3fadc9f59a1427e2abda4bdc2f56e09ea932f4f96eb3065a2af5ee1871f3dd8f1103fa156e2055e27d261029f186c78f84f84fcf58ea55883389d5bc8423a7f4295ea306193f11a2821d8eaf2369f52cf416e7f6389d5793f258a894af43f90e4f91317d6e850820fe5bc749d16e4faf693150fe20d3e63a95ef17)
(k 6 9 0x45c9f38a942bc9f14a7f8b849481146f18ba7e3e8916e31c63a1632b116e4153e2144bd0e5288742c5cb7094c5d2f5a88baa711129309134942a7e32f7))))
(br 131
(br 89
(br 133
(br 80
(k 6 8 0x4a5411564cd247517a90a835507f8e973150a498cfea51412c8a51d692172529fd7a0977f9d64325)
(k 7 13 0x1dc52956123413a96e850a537abc4287f57857a96925e88d2943b94148491579d4fa16a7714a5589795749a0a14484deaf0ff48af513250ee1dd6e15678c7ca487549642ff4b878921504c214675a48a3929543097aa510a7d3f87d4783f98d5ead0854792110a5e94c2be432f0854b892a151eab44845d2e25cde85589211494297b331154157a414b128d0a52c5c2450a5ec94feb9))
(br 123
(k 5 7 0xa4a845265e54c526a2ad10e424fea18eaac15a284fb1da4972b7)
(k 7 12 0x18cab0a5a5d572f05664b214694924b2197bfc5ba5e2f4559e263c7ca0a5e4bd0eaf8b8bd2669ea348cd4c296924f6674117a2bcbd47e432f7f9252acb70ad2e4a199823667215243a90e5ed4e4aff02bcbd92a95121571f5255a23572234a4c7543173fc5412f172dc3f9567f96ead2a64a53347e2f1908f8de978b86f7f96eb942820cb93fc5c4387f9b8874187f5cbfd42b1)))
(br 92
(br 99
(k 7 9 0x9d2c4931ee4992f4e962b713a4788f49b0c4e53224297c7d122848fc853a424c358bfc2c54230c3ca4c49ac63f1707d4c91749542264a15792f2427d0b16192192c7c61a4aa14b91f4984bd26c3129a89422972f90c951f0b)
(k 6 11 0xb11627d08d3f962a1058a152e2c4ad2362a5ac7c948a18a892c8426cab24e5f178f84864b1f0618a92192a861650c42e4211592c84f197c7d5e2744e8929fe2aa15b850c2deebd))
(br 99
(k 7 10 0x30cff45c52a2ea120a9784957b2f7f8bd1fca11ae2e1acb161c545893d4bcb12721868397c85fe224791866b15641ac62f1f1562acc382bdc0fa7f5085ea3e50c947d4b8a08c3909414864a484f18f9e4ee142af0a4c7e2e3fd2f92a5cd62d489d04242794ca0b2512f35b0d1f0b)
(k 6 11 0x2841ad3a4994349050d262a3c63eaf0f18b9fe157172924864aff0ff3c49335942b71e27f95e5ba662a1ac79099359fca084ca4aff9094978a5c1e26b4cabe162dc84aadeebd))))
(br 103
(k 7 12 0x12e4d95f670913e8d6b7083122222854c9dd5e21697a4a42490c94d767222a4a424864a7712f418b74bcd7174b90925f110ef230a697c5d36bd15e42d1116297a0c234772f612928b78b9ad2e4bd2511b091114bcb2994d80b68191a232f2121ad2f92c2d1ec7091579561628511a4e925429dc42525429ac3b9f52e122123253daf41dd2240a22854d85ac451ef9)
(k 7 12 0x12f0b216bd25e5592f28c6f2ae1609b4b8777895d3a2148158c5c5893a2751e2c566444b326692a757a0af3e9664e84094278cbcaf35c2c3788557ac62eb70b745d3a15eb7059a94853795e22c978fc5d6223e4bcde8b0c62246b97a5c5babc4ea3e16c716e4ad3323cab7c82adf28f918909bca498e48df24cd4f90a3e160a34bc7c28c971deaa8f9be2ef7)))))))
(br 130
(br 98
(br 119
(br 101
(k 7 12 0x126a913949ad45786f4255223b2f48c91a5f615aa3c3c825e5e7b0e25ea4d532904bc5e1224d6ab9127054cbd53938af8bd44a9a2f2d9884b86157d84498613dae6429d1219396a425213f884a1c90a755e4850947bfc22c2b52697cce421fe950ff4eabc23dfe49aa4212973d87d49ab64a2c4ad15a7d1528f10eaf1262e4ad3da5e46f1)
(br 86
(k 7 10 0x11ea90389dd56069b0a4c478eeab40ad403dd865ebd558ff3896309212618619dc935591d4e94741caf7fc846191e1ec45cfa84aacc33b897c2445d2f559333d9f57a22e572467b123478fec35783ec9458c5c4860e2962ec342526f1)
(br 131
(k 7 11 0x47b0c8b88f265feb30c34943ba653a23d6a28e3f9ec8f78aac2a7315491d1868ea3d6a2b6a92d67230d17788b1272b5b28ab11eb596a4c274ab98848accab9c91778af4494224719296b475592111e3da67257f85c957390d2f18b84f5e2912669d24c908bba467278a3d86af)
(k 7 10 0xfef1559665acb45596a4ad52932c2424f93c4a99eaae2acff4babc224f21ff575785d1572b99e7d19e9d548ff49d6a771263fd7a59823d2ab52a58623a8491d186a22d49d2a662909dd562135325a4eca41653b610ff5493a5c89159af65e99))))
(br 131
(br 94
(k 7 12 0x96a442a50215f1b10b4bd2e4bd0b45d5eb948ce48a822eb948ce5150e292aa55e4cc979fe9927296c5d254bcc425f4f2c3174b89715697a2e7f132ff2bece878ff2ac57bec1565ca5e17172f87b42c4e9732f25e1565c93a7ba38ab85abc9986125ca9a3bfe4b2110b4887b42d2e27256a5e662c32d147b0cd5312b47110b57ce62ef1)
(br 87
(k 7 13 0x26c789c44eb2c494a9ad51e1364b922b90a334bc62e4544bc8492bc5fe1be16b325e8b92f42d1789854c48dcea29885d78a427b126ad15a4e8f34bd0b2e8ff3cd2f42cfa8f929173fc8ad4c92ca48b93d186a9a5f5192bc44bd1e4951755ce4e207b99a6c3da5d96a9)
(k 6 10 0x9096a951172f90b47aa44b84c51ec31562e5263c461ae4ef2112f174a88b88f858977fa4447ad47fa2e23e16f159cb42d47facd0e24a95837d4d293c55259cbc37a3a274b997c5d2ecb)))
(br 101
(k 6 8 0xfb2044d8814bae43ed1940a762eaf0b5478b52750e0da4eaa5e62e49d8b9f6f71279093b16a4ea1e2e2ccbd2a4f125e21eb616687a3c864a21290acc90abdf6ff)
(k 7 10 0x242771253bacc23cff569e6f704daa55a24aa92b42d4a94795b2b49b3c2b6562cdfe2cc26d02ad8babc45c4949d2131b51af59e16656d1ccf05eae6722f5e23c55b1757c4c475254bd7a2f54628dee24293678ff09da891b276429ca2a4e52156c5d5efb))))
(br 119
(br 103
(br 86
(br 136
(k 6 12 0x49d2b4bc90a5a59058d253d4b50a5489ed144664e97d453a7d12d3494a2a4fb2507d4f92618f2f27d1eb509723e2624a7d0591b4a99ea4a8f9788f95c244ad2f1ed3625f454f8a2cbd26fb)
(k 7 11 0x1275108f51526a9126b53041f6812c50a3ec9f23c9318f5154840a3ca895140a7c45d02935a8a19f69f26c8f60ce48ba562ae4a1848ba052644c1ed3647b065a1268127a7d93ec15ec243ddf63fcc725f1713b25a492550e5b21))
(k 7 13 0x4ea4c989e2850854aaac96926b507d559622a51e1643eaa4b14e894a7c899f67b5e8ab1493c53a6913a4f49d4988b4b917424fb4d9572f2c478a123ed3a18f2f5aa3c7b5cc442a4894e894913255e9314b413ab524afb4faf52ac1))
(br 123
(br 86
(br 79
(k 7 13 0x8ebed1914355d2d9ea3309109071848f311304819e91258d141e484a43553e87359aac50c1ce76fb9084be8afb1454f4f2486aa7d88a748c8294699dbee424bc96890d8676618488ca927d2c2a2beca993d97c26228f)
(k 7 14 0x4bcfb11197a3c4451e2427d4ea5c2a490a76aa3ec84a429cd54fe27488a424be12b94b91e930e64590916421290a235b97921839f4b33f917424186227d3b94f162888532ce5f1716217ab397c252e03ecbe22b511997c251eab10a52ca2a5a8588a72126b92acee48d2f12f88a2d8ec3))
(br 92
(k 7 13 0x206c298a1447a4cbd0b5275265589d61861a74ab24c8c891a5e579ea5eba24cab12655cbd7a09724c3fb0d3b454e6921664652655d4c2752e559672f0eec34c897a4c2932f5aaad1f1109925e3bad55661c1c4b909484b12d48882ccbe4258a7526cb)
(k 7 11 0x20eb52148b81f53d97aa6321f423d56895ac4488982bd0b14e8b52945aa751225c0da7b60a3c1275347ad49d8cb2c4245aa4e621525aa4c909325aaac23290b1c9d49a5ac38382c69a9e9314ea144faf58223d17084d4c306a7175996a205628708ea5e8f2056a2049d58a4d9695)))
(br 88
(br 86
(k 7 13 0x3da6cab212789f69309399c1c10b39292f14989cd25074aca2a733d88c5c9989ccccfb2ae3fe2309a3865c248884e95c6099d974b09ec468a4cd3d84a143c8a2b2d824cc5f1f50b398b951305110fa60ce5219392149c21433a4ecb3eccc89a57092ae889394cd2fa4c5de29f095558f14e495a462968f1145b1c2728524e2e1b49daae8524e12166526868524e6697)
(k 7 11 0x2cc428c33c55d07d459ed3ab91333e9721f4c34a8b538845d1d1f67278a543e84ce927d4f5e2b942c1c599122744398622f574f98f3d4ab049e884cf5fe5c8ff5a8ff3c43ec1c1b58245d091f50a78a7c5a8a2a133d4284263a859484250a5acf5fe0928b78a1d2a222429f43ecb0c9d0e0b631c5c93bed3e9520e57ae53acb))
(br 78
(br 153
(k 7 11 0x48424648526a92a298ad4af47c945a9fe428891fe549f4f630cb54a9310c6498f661c843abc57307043986a92f52ac11213c64a10eb510e8b912af0fa2f5129f9895741d170c2b510e106a54fb063225f21132f1242789ed72cb12f18e61a898220e4b8ef49494a48af3d986c724e4bae6420b31d0fe47b0c24cc39e917a4a42b90fe24cee24d2e10b2f030d250a18cb3254f9f5e2ad)
(k 6 8 0x152c108f3ed82cb1f62f4929f6af65a24197513c64a31c6f21c9f30d82950cb23c7b88893b2df6196838aaa5e5f214c90711e0628563c4586b9))
(k 6 8 0x27ca932c4450796ae45c878aac63aa64a658b908f4caac54b0e0e9509120ea92164a4a84be127dc45075c878a7cb92a596bd)))))
(br 101
(br 123
(br 140
(k 7 11 0xb30b7a789d2a495ad51ef313a2045aae4df1715a2b49a16a5bace5214a56a5c213173e4b342add7225c2e5167f172b74e85abe43e56b2b1723e56a8b16a5bacd1f2f0a9a6426566294ad275172f90859d4e2eff)
(k 7 11 0x15b2116a5e8992d52b2915a3ea62255311f56e9d2425e966b908723e764753508f4a95a1fc8f4ec856e088a2d6ebd09543acc5484ea1cb716e8f4a84eadd72172b756c865e4bc9d09d116b997ade2efb))
(br 88
(k 7 12 0x8c92b171193ed2ab3051e2a49e42fb7f82bab45682fab48895a633ea742752a4e515568ad2549d9ebec215fe51456907334ec662e9f1fe838891f4b90fa5ca762eaf0fa1f52622c242899f6367f9e29f5689f2a42427d45898aa2909f53ead242b94e8f12e5170b945c3c4ea7c45dfe27573190b91553f84f49c6d299789ec6cb98b917485fefb0b51f49e07d54c84f63fd0e37859ccc8aa42fb3fc1d2ab7)
(br 138
(k 7 11 0x13f0f1318793197adc1724eabc449114c53a9f8b895444a4a4e0a3c453e898bcc42262e93c85fefb13a5c85693b219384bd5a4ea4f217fc64173213c45c93b315b878ab425ead2556e25e3dab55e9d548798f14c4b9978b98ba5c568f12766225f315cadd7a2bcb72a6ff16e43cbc1f6871f6b74a9fd6707)
(k 7 9 0x2f497a3a4ad6a5eadc5488ea5eb75ec1c9589f4864e262b713e4c56f25878fb485fe2f49512a6b1325acc490bee0e4844f5213ea7c4848ecad1e1f53f270b73f87d3ccb757c1c465315789098216663194fc5e669d))))
(br 125
(br 86
(br 103
(k 7 11 0x3ba6c98a3c9a83051ef72de56172f79088e9de2e9307f9dd52126a9272aba5e818b88324246d024fcf69b27d8eaf0a2a3735a3883485ee2751b8b89f07b3ba6c46ce29323d521727f20c9f0d24f83cccd3f3da6c1ee7e8f63c4445c4fb1d828a83da6c97a4c8d98e9f888548e6c72369f2568d883494b997a4e121029b25440a4c5ba2642bd)
(k 7 10 0x4be0eaf2562e642b71217fa4e9f11115f217f8af0d3114fb1c4462e173391727fc25215b845bfc889fc20e229f63ac4484b95b857b0c5cade0e0c363c444c48da0e229f0c324d065cabe2e22241e62c70a9c46631724e2f511999194c677217fc5412145ae56e17241c844e62e2e64263cec63c44fe24c5cadd1e16190a0c8ba2a9c96190847cad2184cecbd0e226a90a749da3cc741c453ef7))
(br 92
(k 7 12 0x2dc4ab3c5b8932ddee2bd9e7d11167915127215b824b21839ee8f33c49642b74a85891533d2657addf20b79999e2662aaf11b41d628511e0cacf428654c451e57558ac458e9d13a4a44462e3fc7b24e0f15578266432f0af44c54126448c32197bdc4bcd62148b37899c85153da756e09b3dc444bd2625e7b4eadd9ebd)
(k 6 10 0x20e951070a57fc467a444b71fe5bc1d7a892220a49c49543bfc3f883d2652273497fadc41c378feb74ab1d0ab1115224b15b836cbc9ea247d8897af7)))
(br 131
(br 89
(br 88
(k 5 9 0x4acb48522216e2de5b4f429f43a96e15a244a51f67a0fa7f1bd72859683c4fe7fab62317)
(k 7 13 0x2165e9912e25dfe4bd5f17153439560bd98d4dfeb514a4a96e294294855eae4ad2562e7f1322228f5a8908a4cbe233311e9911111143e5e8ed251eb555896a3a8544488a42bd10a5ea656ef70489d51e5685ba24262a7c9437ade727f27a569d4f142825d8f2f1bc2d692928ad494a4ad5128f0ad2562e262852449ebc4fa929fe5a0d6b70b95b8913064a16e913c4fa7f5e84855a7507d2e4ea449bd5f0b))
(br 92
(br 94
(k 6 9 0x2744e8993fbc43f8978f6b74e9ef4310b5787942d2e45c5ba64929252dd330b3f8850e31522a6f22a9949842d0a5bc5c85a43251063ba653b3112215e919c844a4461908bc9fde2485ee7d)
(br 99
(k 7 10 0x42e5a7f25a4f5e29325ab1061a1485bc51ea51ee4c496a3d26b513610661ac66224a3c532484f13ac2cf747ab44795e484f13f8f127b392d5262d5217b893589f44b51e5888aa3e22133492167b9f47ba664cd6e4543d94e5e524a4ccd258589361a3e420b24acb40a67f1ec8358c544b89785a2a7bc86629d)
(k 6 10 0x454b502c62e8513a378fa6190b2c62f2d4b84e9dc3ea4c30c589f4be42cef2d5b878a4c0f31549b0c3de5a42c859872d4e842e4a9d49c851e95)))
(br 99
(k 7 13 0x1569b2545ba3c26c95aaa63170b7478479b6629915e60a4252622242ff45c7fd944a85792d4c41b0e62485110831ed6a20d87318aa742f86b2f41ae9261242267497893a7d264fe2421ac7798a755e5245b8609d54931830d24f73324260c94b512f4fcd6184f1a4b0d1f0b07d3f90630d2a292969554c623174bac41fd6e2d479911979ec1f65a88add1ef7)
(k 7 10 0x77a4a7427aa4c2cb12fa4c525318a87d4c616af12e24cb5126c35b8b5115988931269d90b0d1e951fe3fe224984ec446189fc6cf12fa4d6e1ec42cb7a487b2de229d24a4c96a93478f123c61911293214c6669d0a9cc5214e88bcc5e30b57aa44bde27f95e5b8b78b87f9e2af4c82fadc8dabc2f89e9f4fe2647d57bc6162adeebd))))
(br 103
(k 7 10 0x25cb71625bc5d0a2625bc5e5a9516a4ebe422e92c452e4d896a229710988a629b568971dd6e2d45acbc9f8d297cb42d65f1147b1c26c4253659d2e7b88845d091850a9b07988a5d5a2449d22e84a5d6ebd)
(k 7 9 0xb3a382cc775195b0b8babc5697a2149fcb4ad25e57af6164b435c3cad5885887785c5c7891e11ef13b95ef92227890b22a78cbcd6bd4eadc4f51e23d5a11f0b1119795e4bc92c2d1eb74e88b9bcad10ab72bd62c7)))))))
(br 120
(br 98
(br 131
(br 139
(br 87
(k 7 11 0x1372e57aa305ed1e128517217ab94295a25c8d389122a3372ec5497a8e2e63e13a4291aa32c4fe14643acc4382ace32942d46bd2067210eb3226ef44cb4908519bc8754c21c6fa38638f8a33fa3566274ad1364bd2e439755325)
(k 7 10 0x16658cb4bd087598771fd564952d49bbc162ef42a4a0e24295b1525f258f92f23685a8c215722152b155e84aaac42c8d59895558b958a1446a2697962ad0fe23437c2d2a23e49a272f0bf0b5ea8e5a97))
(k 7 12 0x4392a27aaf54c944ccee4f45d2b4549661674155c963e11f2e88d59c955e11a54c942ce4a8765c8421e1232e42267219684b90e65d4e2abd0af32c4692e43af612075adb0ccb9091b0ada098699c865a087599572d10ecb06bb1887a9a42af92bbc3b83eaad1e47c9e8491f66a8f02ec867a30c7d9aabd524b490c7c8f8ab1265a8f12937abd661f496abd7b0b0af15f150874bd5f2554884c557af3))
(br 119
(k 7 10 0x15e24d5b1705595f2589be45792e8f92908f266852b4fa8bcb432e4210eb3122af2ae7a12f2156c9636ff2760f99dcf5fe2a49eaae5e11b2515610e4ba15ff3d8d92510e2a51e57bfd960bd4bc6d2d25f2545d5b09)
(br 103
(k 5 7 0x7792c85171393cd164e62f0b22e106a35ec24548bd13d43aa5362f49b90ef945d5efb)
(k 7 12 0x20c775e91b59a130b0bd12d59c2d464b5e649428e16ad898235664557aa32b5f717046abdf20eeaf5486f029a35462253d4aa1d6623665a4ab30978d8a90aba091ab392c842764aa354679c5e3e13b292234857cd1ca99291b4557aa31155e83e62b4707f9ea5566cb2361f2cb8a89da8c32e425190eb30ee8b90ea992abdf6ff))))
(br 86
(br 138
(br 131
(br 139
(k 6 11 0xb1162468614857a7f2544a9315ecbc2ad122156211f2f52e4d8a0c7cbd5254a61136993fb1c7f858cb4fe2aa989ae5eb72e22250b0f24c5468d3f8989765eaf)
(k 7 13 0x2dcfe994ac978ff7d897a5cb7256af4c897abd86a90ab052d048d54cc6559fcb17f89985acc2572f2dcaf498ff294b92dc79911a9a630900ab53989ad6e993faf42c55661909264c3978579572125435cbc4842947590ccc1ad4b2f30892974954c9fc42ac5fe15f212552f133908a597847cbd327f10ab17992f172529fc8f11e4aa6425e6b47b0e16c7))
(k 7 10 0x5ea124ca7c13279adc97a4e8fa7e43257fb2c0ff43638c78884a962c719618e7f4cc63c7e2249c59cfe16e7f63cec56e8218e7b0ee9f9dc7e4b217f91b09f2c4b98fa57110fe1fd6e1123f9755e23e4993b3fc8452a8c954fc962efb))
(br 146
(k 7 13 0x90bfc4bd53071feef20e59883bcc23457598cb4f8972548b20e771969f4ebfe4213b4f9571113b9092f83bfd8e4244867624cab97c4413e559e65e0c6552ceb19e41ed5ea59092a4753aff77819c9d90bbc49a9631e8297c1c4ee4211ac7318af498a315d2952a90a962954697a2452e5e9d4fbee2f1f)
(k 7 11 0xa095e5562f0715e2dcaf27a7f0359fd4a610973e9d60f0b057c5c2de428ba7425f1f8b9175b89f63ac5f627a97c248fa7a4bc857d84fbed2a9d08547d568b8950da50ccb4ad561245c444cb4ee8e8b9fcc77dac5df1d)))
(br 94
(k 7 13 0x182cf2cccb0851c62a25efb41c4260e16e4fbed3aff6590941c3062e7da74cf77a5420f2d7789ac1d6e10a4cbfc3bccb889110f21e55e9d83cd63e2bc3badc3e8a32553212a7d0a3294fe4e92a9914a4ac5e5b078590913d4dc441ec5796e4dcbe22fb6785bc4c3fd6e44422d2ab767bec0be792543c8631ed46af12ab74e91f42d2f25e470b797b2d262644452e7913126a7aa3132953fc1e2ab9)
(k 7 11 0x11f152cf4da2624d2aef08b9fe8907f8b84848746a25ff079287fa7c4fadc4f879c94fb5ba559619e63bec42d66093216dab123e49a558f0712e49d961fefb5b99e2de2e03bd945bb2dff2545d2a15e6791753d6efb7ca757315))))
(br 98
(br 101
(br 127
(k 6 10 0x7baa51729a56cf78ead44294a51d3d26f155188e8b09848ba9a6d2a6433d57bec8489ea14b511ea98ebbc136af23d521379e90ea184859a344790ea18a85e8af468af10ea53cc5426d5e47aa64325)
(k 7 10 0x8aa7a571f68c919153459ea049ea2ab91e70f11e16a8745c54bce32f7054cf5261533d2c41ef1d3991e8da1c4f4f7478bd4f52e4742857b2b4f50f2f848b5093589ee852a52514a548af126a940824d0b095ccf62eef))
(br 121
(k 4 6 0x429428f13a5a850a6c2864a8f54b3caf)
(br 81
(k 7 9 0x1533d0b5479b461a2e2156b1d12b578b547a7433d6b1b22a15e614e8a919e9d50857a76432508f2ac55a84bd7b8b50ab92a12a113a42636bd678ab11b4e441912b59bb3c8492192a731757c4c2f4859ea2a45636454a0943479289330c4e9454867a2753946e2b1710922e3ba6f1592bfd5efb)
(k 7 12 0x2cc28536fb44c9722a439621fe8709358c5df689abc26e82989424a89b475159796210995a5c1857a9891d50a6e26cf12ead99e56e5e0ab4bb3e262bc95a1c972c295c7562ef13a5aa4233e2a2ac42542cf899331618ead40a9b0c863b09778455420faa927642ff027677909753a5596a484574d2a144d52cf2669ea422accf8993b4ac772433d84bbe4a8f))))
(br 119
(k 7 10 0x8888702bc655242c5d96b10ab8c91765bdc929822324ab2d622e4c1049c652a8f6789691d47c6425f1947ae4c1047c652623e3acb7bad422725609132e49524a429425cc444a89e93b254db059e2acc74747b212a10b32ae7ab93042863a5cb2deebd)
(br 101
(k 7 12 0x1099ea1df6ff2dc22519578954656eb50a14944a942b95e8a124c9f2bc5c93e57bee2e2553d16f192e61e284b910e5e9124acf45088722e439170df474fabc4692f88ad414a798887990af5132510e10eb15ac65ff1505caf56e23c873fcf31fe3fe2f1d25e2cdfe0877fa556e23a5362b2f08914a6196a3aff25af347ad632f7)
(br 125
(br 138
(k 7 11 0x31c9f12a51c5c448958d8892551e11a89254bd51bfc15512b70877f95e22e7f46d8e31d1e112c75e821d8e6791b57a145e8ff45d5ea3087578cf30d8e8f08ed250a466364ad3d4669a4f6221546992add3aa115e638b123d9e09d90bfccf9284ad4717162c7888465631b14958a425265649e334d49445e571129e2749544af56eb9)
(k 6 9 0x3fc5e972b709f2bcc750ac4444c14ea3a2dcc1254574a90f63ba756e60c942449d5b90942ae57acf))
(k 6 11 0x63c2cf715e47b3c13aaf859ee4845bc259ebd29a31caf33c214af23c771628ba6a4ab74e8cf28c4951233cee33d2f35add7b15))))))))))
(br 98
(br 124
(br 121
(br 95
(br 122
(k 7 10 0x14ea51455390f61a2a9d14eb522a10f3710e4e502cf5a90f10f2f0c648cef3713752b1e12a11093897a10f3761aa49784dd8f092729ba9d4ac10611478dce48ca3a51e62a907729e4715878670c2274c627552879788da328eb0440ad484984468a15e91d6096b392324a4a2877aec65234e97a8eaa66e99)
(br 128
(k 6 8 0xee5ec6c142875496a2f45ea658f3f1525a962275322757a13a992f646f708ea6486b0d52264aea744753251586a93b8c30998ead4c10b530e1b3950841aa57b37)
(br 134
(k 7 12 0x24aa11427714ac70cf5a8bd3b8b530d0e2bc43a847753c3c2a4a19289fc761e29452a8414aa192af656f7152408a96194a6080d28160a9c54b0cee0bb092d42735910f0929cba40b3c3de1253a942e88f21c95928a9146959cb0d4214a50952284a951c2454b0d7b37)
(k 6 8 0x4cad49ba1ea93c43ea4a1829d5398628c9d2a532771e24958e31cb558840c546194ea987abca5aba7891d87897d6453a7aa58a84cc8c4965e264a79ba95faa1))))
(br 83
(br 103
(br 122
(k 5 9 0x4e98319476b242c50c24c19ecdc4f66f0f0c13690b10315216c19e840ad4408814eb060b27)
(k 7 11 0x69409272b08f10e349e657591094e4f195cf4a18426533d9bc3c0ef0522a3060b2b8d92515995c351d16a60c6e6e42c24cfa46c550514220b2b49c764f010c18682e9dc86a4e8a7e8a11e2931268f23ac116a608a124d525d3f6b29e850d0ca2a7b378788111d4553d2e94d4f502a114f459056390520b1d95a4e4f19))
(br 135
(k 7 13 0x3ca4c40a143dd0ac122a48e7a7ba8421552214af40942c3102509354f53960a949189ca84cb22e93329172bc4f646cb4dac4125025089e9ee81428579424e87bc550a812a5862049d5291d2753247424e3a1265da2aa51558849aa43dd565151d58a142967b2760c64274ee61891a8ea114a4e5153ca0452b067a16a812a44f6462370d9c89d93b060af5)
(br 123
(k 7 11 0x47495c54c32570d132408818b899379dc45e9e9b9416196247495c560223c4c9622664d1b4fd408619326fabd3e32850816188aa04929fa9ca2a60a32a53f845aac8747a8445cde1fd62232c123d4acb)
(k 7 12 0x294868429fe32b11193d60a58c9c2842050a14b5d4e5433d14aa4cacfe1025094a2858649c3430d0a232c1498ab1fd433d1261028524dfa1165f0fea12468ca4e1ab1a78810c19e9bd9614a25498a46b1a7878a9420d4a91ac6570d13a789023c54a514f1042d3e7afd58c655f17))))
(br 101
(k 7 9 0xb11020a5206670d58c5c2056214b0d162814381bc818ead454d378eaa4929fa1432b4be2a23b190e30d54a951ef72022964a11ea58c89e9630d0a59e87f58cde463c44f5430906b21d43150358e2a58abd44c98224c8f548990a136a962b199788cac4990c137a94549424f61a8ca4c52abe2ec7)
(br 71
(k 7 12 0x7a886cae7e4952fb38f1274508f523b0195ad45092680aa64e1ac951ea8092723a475197a975424650d40ad452c2d5271d80840ad42850e408b549d661aa99bb3c2d5424052f5492f4c8a110997bd54a2749914b4bd4212697c6532b52324669697849c652f4caa41faa18c88dc25eaa59bb1c1fb3726280a1481558a32a4992967623ab50875489bc756a45502cf102ab06111630c65fa84a9542f7)
(br 77
(k 7 12 0x4ca04fe43d4f3baacb107ea04a53fa845091580af425491ac449c641725758cae2eaf1261322ec55425788798487a1c5e9593095945cdc4cd2b5ebde1a010f0554c96374721a5cbdc608a97bcdc4551d508a94557b27808a3cac415732712f132a3608bd25eb984cddeacf)
(k 7 12 0x3fb0c4c8f15087aa1d3a2e4264c143ad52608ea2e7a2846944c35190c145bd546cf17a50932465621627f1eb2f0875ab3d26c70ee2742750ea117213260a1c455028690d5c99d6a9310a3c50d509ea4357aa320a17293508f143486a048b1054593293549dd9e21c7e858a4e1b171861055495978c3547679dd5f2b))))))
(br 101
(br 94
(br 99
(k 6 8 0x8937a940f6ef9194f8b8549427520e5e970a58ba4625e1fe46a143925405fe9b27e4364653d0d8b883474f597854a850d7f9471633907d58c75de0a977c8c54bfe0293)
(br 127
(k 6 9 0x1322a4f149a8c5984c9dd4640450c95ee7f22e9292512651bee2a1fb171298abec9094325a387eac4a107da34a15198419562858e89dc560287)
(k 7 12 0x10d8b8979cc8bc350ef7042a64a54384c8b98b9bc8492351de28751850a94509e2474f72f2b22e4de5286b0f74e4ca7b50c5c3a8a92863a0deb92a603234b8a51fa42ae412b4765e9721e12a108a9f66e22e7d9e48b845e6f39849950eb126242542808808e2550e2b9264eea923691825c50a1e5f0995bc526ef)))
(br 88
(br 127
(k 7 12 0x11d23b47132f728e3bcb53ee6e475478babc1f680c551d4653228e3fa855e2331d40526c71173ee2a4c93d465fa1fb1722afba39092c2b526e8ba127e96a5853d42bbc8b9fa284812556b191618a9615a9154250afb8e8c13ec2063a8aad60287)
(br 99
(k 7 10 0x11b0ef8ea32fb10e8ca272f1de868a11428b29e3a2728aa2e032306f14a873ec22d4b0d0a73790d5799e723ec22d4a5094f3d0fd2a50242c663a1bc18d42af41c5c8b85cc5d1d8c923809394bc3294f80c8dde93)
(br 119
(k 7 11 0x8a91d7da124c972194573e8851731507d82bc68e930509ee2eaf1613f4c1529174f48949884ce5474ade21fb053c43f6368ea1ab521a8ebec4289328673174088a8b54263a91a2ea3079216660fb154750d5a901475f64be1228a4f28a678ba4cca87)
(k 7 12 0x4a50d10d95895c3646a3a4c43a3a204932f83a8ce8109baf85a95242d7e3a4253926ca595c34de1f72911a4d94b0d2322473d4649b0f2a586a4e1f17086cad4e09b54a365722a7eae4516728e9f643d1d8ca04549238784391a4aa967221c43a9e570d8babc53823b198ba04959390ca6f8bc350ef7))))
(br 127
(k 6 7 0x4244395f151fa2be2a7d8c148450c564b471ee869152a55f0f030a855e1178ca1c8f60860c65531d)
(br 139
(k 7 10 0x37a5c3c825dfa81378379e61e24d0f139409bd82a71827e860cf4fd43424b4f6099e72184812841ad2e49936a90dec18eb1c3c879184ca409824f49e865b0c7424d527ecad2eef1153f4ae1fb3963841a5d52035cdd0ec750812b3d9c9194bbf502af)
(k 7 10 0x46d4720a89a1a4fe3b232121833d89909102a906189b063b2f11e1832b86863b042863b094540731850ec18ec665ef722a8d831dfb2315f15a383f643051fa3f52709082a5d2643c5656143093f448471584f649aa63aef14e0f260a9d270f)))))
(br 96
(br 103
(br 122
(k 7 12 0x14715739156c725e0a3264ba1334d89cde0287c6444d4228f1343e7a43d3b2116a13a86a1d375190d21a42d5c40ce54f2b1475a8a763a1e13a4c926b529df71d1464d453a4d011272b10543d3b473691d0a35389d5fc3c405399ac2c4ec1410b39b5a6a49c351644c5a943390fb0114f1d63853c4c4350553853c356b3916a435194153955d4f2b0bf5a895d5c9ea1a6753c3d0327)
(br 73
(k 7 12 0x45e6f1d2369bc3c14b7f8a38ba5f378e893a36a787c644158e4152131e4e43482c6d4e15992c750d06d1f6324d9213bbfd0f23aacc6e6f0120a5647d0fa2eae69a2763a23a8f20ab9808a714e51d9c55d722e54f3d08f938b98bc161b2b10d4d9058b8ce19ca5a0a775a843d1d2fc5c404f68d93d4143993b1dab9dd5248557139878812e4f18b99c4764251d3f0e75782c6d4efb)
(br 80
(k 6 9 0x80d1489ca5391ec9ccf45593a2e7134667a44cc718e5592e3b5918e31cea2e51a44d3a2e7139e84d97f131f689b1e3b472022348714592c061a20292a6cfb0b593afe3aff)
(k 7 12 0x1deab08f95a8c51a9c4e9522a63a11aa329c47aa61abf1254757e21e8eafd3a2823fe4a8491e43d16bf548950b9cd5598da1c548c79c91b39a6439a054e3bc8dc04f75589b11d23a87a757eb51322548da1c9925887254de4650d40a9c3bdeeaba49dc4d880a6cef1371355840c3412b93c063b592568e9094752b86ac44251d7d8b94761b3d0b121e1a8e8c72549627b0f4ad3940c4d4e85))))
(br 85
(br 119
(k 7 12 0xad9ef3b284829ee770ee7d3d53d20a27650a1ca73de1a0a63f8dea7a789393986c1491bdcee2932326a91a167a4852308727a8f2b89e9bd4f277ac3c13aa78290e08f29c95ee2c492a46f742942243252462764f0510e5192314f27829257bc34ee26b2746c1f6869ba6a9cc8deb01)
(br 83
(k 7 10 0xf51ee204a58bc34465139fa2e57d3746447c4def1d236938939f891a14919fc6f23def0105ccf51d42a2623a94e0458c9c9da2f3986819cf3274e52144dea24d394051306da690d9cbd60a0778687f1e5eb39216370f)
(k 7 11 0x9d16656d1f1d08f1de962c61f0d14659c9b1254ce6e770ee46d0ab343c04475021fd421fd660b34de1f0d404ee4f42144d1fe679bc744de3a26f1d87c3455e460eb2350c4c9295da4a770147bdc45e1a26ca125ef5899490f757e1a33cdcf50ff8c9eab313f4bd3627e97a6d427ac4e3a1337facc29f49919432431b7fa6e02c7)))
(br 88
(k 6 8 0xf73fc8690d7791d435fe8707d1671d4cb1c48d173787d4f50d22f1d43a9c464fb53c7da36465023ed092961b0f5383ec648ca9d8e93)
(k 7 12 0x31c3bcde7ba9c29c8f20e1abf09b23c23e2677a1d8e45d0f0f195a1aef538631ec9e81ccb231cadfa2127331e3a0b2a786a1d7ea11367d8869f73f23286c3d4e4751963a4c22e4e23c819c88710ea77794728e53c8c57487a1b419f92f31889a134743dde8723621e1e4f50d9cc2d7e10f1346c8992744c93c2e7a86ce44ce267dc758ef5))))
(br 126
(br 119
(br 149
(br 97
(k 6 8 0x27278a9d570451c6ae21419d42732e68f0902055ea4d7d4e2145328c5797a2c54b4854267a3c545383090a78a9eae20482ae424d62f13389d0933b8fe33ae452879a2a0a21c7fa5bc54717)
(k 7 10 0x91a9c4b88143a8451828e2ef12050eaf078c5d4610eaf1e2212653c50ea3a382e532972bc9289d2e4878ba8e46bd0265095f8789854e8750892a124ca1c78a8ca08b978833a1d42975e8f11e251c5d5ea517225ce229d424551714f05789091e3171465c8de142974ccbc4c9721731778c157a22e55d4e8d95c2d4ce8114eb90a38bbc56293))
(br 142
(k 6 8 0xab2949d89521686b11ee90893215022acf722773509941379daae4207125aad022ac61956f7509dc7f9315e8970919e532bd5884cc8c25d32ff30d42bf)
(br 65
(k 7 11 0x22ebd18e3792646d17485157fa647fa844be268b92f45c938d93145cb2c8497c55feb1226099bc4c75ec4e5e4a467942285630d06f5898628d9ef10695394257a042056a579629ea4e2f390e23fd4215e50bfe4215e2d546978af99bfe2a0ee9eb0c9eabc92a7aa704b33c874493a328a52f5e2a38b8f1294bd33e2747)
(k 7 12 0x67c4c588b12861a09350af4ca142bd0a61746f24d12b178853b0c57878a0a414984150ac5031702acbd78cbe261bc4b946bd1e2cf27aab0af58851aad13592922be7a81105486e69ea4e2e494bf1633d91923057bfe4309049a84a33b83b8a6af0ee92a92a3448932bca7a78a510ab19ec5c33d8e4f448d2557a94bd78c4e8e75))))
(br 137
(br 103
(k 6 9 0x16b638b931e8f312049c97229c8ba5cc75889cd3c9ccfcde274318973dae44db1e8e26c449373940abc2aab13a8992c445d365552eb913a4d8aa9636b4cb1d06bd)
(br 94
(k 6 9 0x2c4b91365183dd3d2e2570d2e428cb94dc8cab3fbdc3a906c70a5264c228d473d82650f3731c518f6f791814a999ba0e16bf)
(k 7 10 0x812e453bdc5990e4b91753b1c4bd8e205237b840bdcc78eaac409230b9919fdee17c7f25e876392f51d235f89723c8ba9cc71323182668ec743afd4a12347bdc97b1d56a112f7880f33997838afc53a3a1d8e25c4150250ce4a38b851d092950ec721a2158e09731a0d7251c5d621368ec5d56af)))
(br 134
(k 6 10 0x5659e2f4b12957f370bd2accf13b52a864af70b13d99e538a52c5662c42bd067b15e67a8c3f8a35799e6f170a5276618de49ac4618c324ca5518a35894114aa19eabe2e45def2b)
(k 7 12 0xf70b1a798e33de3171426792f4ed62ff0a115e678c2b18b8408a758a1421c54d234794eab9b97ea17b85aa04b118ea12ccbf1023dd4245cb358cddff1d246618589867f04bea251bc54a204b92a2f158abe2e45c42c8c43a95ef2b))))
(br 81
(br 156
(br 94
(br 120
(k 5 6 0x216bf19e9390b2564db3e2f0d10d6191346e121e44ac362eef)
(br 84
(k 6 9 0x86bdc38942959014db3c8689330c49a5cca404ad89194dee8725c2f8ee9355bbc42eba84901618459c4a14065226f0b33cc38d90b30e1abf)
(k 7 10 0x33d173bc50c3477aac3be3615e67c4c184caef588bf17e67c4c5590e19526ef22e678ca5598543091ee679ea156f72bc28612cf8984566ec326f091099ba37134357e12421e2e6189ba8a87a38b1499941267750aadde7920245c834045799f1309230c7d5590945cc332bbd6285)))
(br 134
(br 103
(k 7 11 0x78a1442e6e93a2ea10a7429a40c73742ac4789095895e7acd493a2e0c685588958a73bd2baba15526f1e2186b13c50a579ea2a4f10859bc949bc251707547dad425d26e15234cad4e1eb2717344c5dde93)
(k 7 12 0x8bc4c43e1221d6a16b27378f7af8f70be3ba4e2eef08babcba49887a9c34afc77bd5522fcef1375f9de2167e49d1e2fca723ed65d12745dde9350b0c20cb37b9172768730d4e30d17778618baef50887a9c6185f2e6878bbbd26186ef1271757ac47b8f13d57e21c78cdc5996278c5d5ea5))
(br 70
(k 6 11 0xf729cef588ef4ad9e3ed2b9da14538b177a4c22aef55877aad0a33de2a10b12ae1e44d9e3c4fb8b8f10938baaddeaf05abbd561576b22687c259ef5)
(br 142
(k 7 9 0xbf44c4286549bbc2acf28296af510f44e629d8b0a4243e62ef49937186bf12661bbdeaa922e6795e126a72bdf60faab063a49941e46314ea932a4caf77ac421c4398dde28aef6189326e49d2377b0d1e1ee8bc4c3f83bbde4649bbd56a1)
(k 7 10 0xbf4ac3c586fb44d3111b6199f0121e8d99e46ccf4cbd4678af588f5142c314e77ac4ca12542542cf10f50b0d1e3bc77b0ccf78cf442858bbd26246c37a8af14e5fb0ccf14e30d7e77996362a477b0ccf47887cdd011eb1327a3b89ec8d5e1dd3d4990f24e91c05eaef55857c4c558ab33c93448af58bbde27d)))))
(br 146
(br 128
(k 7 9 0x152777dbfc5492b50bbc3a9322a4d25794b50afc50dfe4edee127499ee7777aac7797e2fcf71f69bbfe422fca9a461a68eef0f72fc9b9bbfe2abd22a5a8ff1564789b7fc548e90d9597eb5508bf13695a147f8baa10538d28f95a4c5f8ff4daf552cf)
(br 142
(k 6 9 0x1fe7bc25310ab33d0a9d83d5e8b53de62a919e8b8c32ad0a1fef79387fb0ccf23c77aad523bcbf1eeff13a7fb3d6a33c67a3cab04bafeae7b8bfa387b9dc9b0d6bf9bbfe12a1)
(k 7 10 0x2f4a10b950ad47fc245c97b2114e424a57799e33d7ef11e221ca3bc55e2fcef1f6aabfd7a3c4449e2852bc4eaf4789fe44e8ea167a0c499170b320cef8bbc55e1fc6f2bcbf01650ea14ebbd7a0a14543bbc55f1724ebf0a14e884d1c4ec5de2ef6185a9534113a5797b2110945493478419746312c934ea8486bc59f2b)))
(br 141
(br 128
(k 7 9 0xee9949d86bf0b5484c242849a9d530f1325a8ab22a992f4f591bbc4c85d51d378a8a6cdc21d4f4712b53a4d520baa11529321a44cef4de3a95a156acf17e619f649c871dcbf5a8a2a82a497b271665fcee2aff)
(br 142
(br 88
(k 6 9 0x3fca733c10eff126a72bdf761091cdd7a9b0a767cac429260a791c5453aa45790eb5b091733c8ba4e56ef)
(k 7 11 0x4245e9eb151de89d445acc4779ea2f4f54bc843887da1a9d8bf5e92f7a9c6c224c89af47794ef5908b545c3bd134c92f38849bbccf29d0b5d17a7ac8662a9084a4d237797e424fb7f8fb23ca70ea3dafd8609384932ef558849749316b131378b843d856a4de1226ea2c5c2e8b549c26562d4ff5fbbd9ea1))
(br 135
(k 7 12 0x11250bd42861a2657a2f4a1142f536c243b97a7a8f55a8578ef3541421d86f50999a9ea2961b0919e55898abd6219c871dd32b50b94155e5e9eb21ae984389421419aa1a98d756a574aebd453ab70d84a142143ed2629ccf14eb1429b6ba16a3bd266d126438ea5da68a5534539f5ea5e849a1cbf126a710e49b3e1aa9)
(k 6 9 0x10b3bd17115779f6ff17e33e2747052bbe2e0a757c5c1662eef49829e1aaf26ea3afd862750d2f48497431d1c4dca757cd42d5de4650d53a4d9f2b))))
(br 122
(k 6 8 0x22aaf09d4c82bcdc9d5eafc4a6425162626e4dd325ac762a08e9384bbc459154c83090b0f848611de24d1e10e5d4ea856acf)
(br 94
(k 6 8 0x2e61278abc424bacf2528a8994e9378486f1ede2bf11d7f8b93c55e5fbec28b2b8b8a922ef18289ecae1206f24e2f2b8a8991eea91fe4ae2f1516250c263aef)
(k 7 11 0x33cbf3ec899de11d7dbfcf713d8487bc263aabbbd622d4a9152b1109abbbd9e851f61529ec742d4a93c62e2e48f3c6128acadde931138b9f619f1384a2a12e43bbcff0a3ad62608ad856a652fddecf1deab8ea842c56a4de2e45c58ad42acb930858cf50b09163153c6263c40af5d87ac5f6af))))))
(br 76
(br 146
(br 94
(k 7 12 0x3bccf13a2fe621febf50c746797e1431504b9ccc750c25de6708aae4852759e45450c24a931c9d778c712152a757e4bcbf485fe830cf3fd723dd39428ff3bcf72fd3a10e0ee3ec8cff4bbbccf0a63b906c719e7fa6c262872e93934afd5301)
(br 80
(k 5 7 0x5fc545f863a0d9eb50b92ad0a8d0f71fe31cff2aafe1218e7fb3c9198e7fafd6b1d)
(k 7 14 0x474b52742743f9eeab778ab2a51e3bd6609d77c14275def7538b52748e91d27602a95f8a6a3a06f778a6c85ff0147556792021de3dd9e7fc04fa4c4828bfa2c063aa911d988cf2fc7b97e67c7602b522a95a3a242ef1def780a74ef3b29a33d2b4e8ef20d1d988ef296cf1de679fef780a14958539e44be3aa9274e24266229cb91f43be569d9085496a55bbc475524ad6a90b3e0293)))
(br 141
(br 122
(k 7 9 0x61a12792149d242a908494d143558aa5e5e44c3c93b2155bbc8790698a022948e9015eaa4b53d851e429d109308a3c24f25493abd438830b5274c28729c43aa4478a99f88a9e48ea02a923ab53bcdd86bf)
(br 142
(k 7 12 0x90c3ca498e3bbfc549364989ba5c54a6ca75889390b3c5a83b98e792d54251d7abf08f91829e8f216787dc85fe2a454975232d57f01126ad956166852848aab69314a598a949af45250a48ca55e94c5e9272b978ab0f24e87754a4c3ca86422761ae468717aff33d7eef1425e8c73bd562845faf59f13)
(k 7 12 0x51c77ce45f9de2849367cac1cd395a877a4d5242c3c4ee2b01101242809dc778ef49d343fe03153c8ef0ef01549314046798e33d4e778ef29b018aac50a7d0ff5082fe2b019da3424e561dc8729c54afd058785f98f0580a744058e4057e11349555131fe498939cbbc24d9e45c45d5597a4ddf2b1de17493678bf7fc062abd)))
(br 122
(k 6 11 0x2ae42898bd848810b95085cd55415288349a5cab8abbc10fa0c548ea1f214e894c25152a441a757abf1025e85ec249d5c8ef5594724c4ea056acf)
(br 94
(k 6 9 0x2a4ae2946f4eafc41b1c25ccf2fe3afb18e549314e9232a4599273914a49967092132b2fe3a24cbf12e49cac14a97172939599c3993a639fe49a0e2aef)
(k 7 11 0x23cb32fcfb054a963aef07face3a20e2a23aabb1ccf8989723acf7d8588ab1fe4b93943884d25eeb3b0c75de850b56798e4793625c908b58eb3df60fa4ec1515106478a92d6571d77a4c18f1319efb1565aa56ef077c25153c88719e675aafe3aa1)))))
(br 71
(br 146
(br 128
(k 6 9 0x4552a49c8cd9d3753e42ff14f9dbdc24693afcef3fd42c322a428935a9151fe850ea10a30c74bab55084d9fea10ff348bf21cbb3b0a78d91926e4e145aba765d14e6995a4d52cf)
(k 7 11 0x5f9eea9284c314e09722cc72ec6542cf15e5492310f0b50833bdc4dcf744a7aef55842d42bf3bd86214b52a48685a99cbaa167ce491926142bf11250bbd86276b92a49da5ea114e2856a54a4d9f2b07baac77b0c5a9524be122d4a949b3c19eb52a68a84bfd431d))
(br 103
(k 6 9 0x1132fd430d1de6708d1750d508aca84ea2d45a94e6749cac2d4c31de9bc2486a4c5abfd431d085539721e48530d42126a754882a4c89a14868858ea856b01)
(k 7 11 0x21a8eb1cff119579262a5217a9f443926a712b475de18471285ea86c243d4af8b5a8c35de2125abbe3a0b5b08b57abbc3e8875abfe020aea91de89c240ce7aa06725489544d0ab516a42a9e1eab0874dc3d642a7879fe2949babc8688780a857ec3)))
(br 88
(br 83
(k 6 9 0x115262b0a2a43e335d10fb0a568c867c4cef117579de831de67c062b4d2be102acd7e9e53e024661e45c9a84bacb3e570d1de6791743d0119efb3bec233e571d)
(k 7 12 0x8ca02b30b343bbccf22e33e2622a8ec5c24e563fca6877d8475554acfe4189ca252b49c5c29a1ddeaf07da1c835089ca025abbd26c721a23b1525f3977814e7295a3aef8b90d2568ebbe123bcff33c8b9fe33e031519f0d2c2426571d7d867bed8697))
(br 137
(k 6 9 0x18e205de43d4eab0f64ae8e63956256af2852e51d312048e92b2728eb1ceaa1102a38fb014d9474c5010964690e55a844349b9ca1e4360295a054ecf)
(k 7 9 0x31c3ec61cae2eaf202ff136136a926e31a7ea17d854c748e93f86cad0153b3c7f9015790f53853c05de1f6af12b8ba1ea76184e5df314047792b3be1af15e861936204f153cac8e90d78bec2e4af7d94e5ac059e951661eb1d778ef5e92b1725495e8ebed9f2f))))))))))
(br 120
(br 94
(br 121
(br 95
(k 6 9 0xff13761a131b0f20f658a56130709583881294ac94aa0a6b0913a24546c39bc348589b41c779989fa449b10737a76831f)
(br 99
(k 6 9 0x5788b8296219ea124caf15e24d628386cac22d6228491ac42c5173f86b2c8aa2e0792fa343b8de95558755047d45c8ba5f0949896ac46f22e8a9fc1a65a8a937849721431565cbd1707)
(k 7 11 0x1735195c5c8590142e8245456939525594a9630d2925c858cb539acbf62f1f18607784d9c54e5e5f8a81e47137d063e2c4378ee3c8a54367251e129521a12a7717e2ab98bc1c24f150a9829de562373722a53e0b274d92b0ae3b85898491a2d373786895a8c25666a0895579dc939419ba6e3ecf)))
(br 86
(br 127
(k 6 10 0x13345c8ba2a2460aef0ef4b855c1cef8b84bc55f63bd8645c30e2aefa49e48b9f610749abc41afd86a90ef9791f18eb19688f9df2f0ef97a361e63f3d1424bc9131cb6b24b60b09)
(br 139
(k 7 13 0x84ab27f156244b1424a94997c3fc4c25f13458485371f137073ecf6099d64bf0708b0f2972728d2fc4d56c721a23f2f28a97a06724161247d1323e23626839157d9ec7db0cf21453d927074bd52af0fe4e55e11f4ce1a8a9e482aa42e94b092262c4b22b282ccd1f3cce52e146af1fd8611f469e44e509469fc435094551f3ca5d562725492b84a8c9ca12b10919c92fa4c1526ef)
(k 7 11 0x3c98eab18e15249cbcab83849cbc4be929cc8dde7d25e5f88390744e5e7963a2c15649cbddf091262457e48c91a4483a4e9377b0c2f95217c45c1c116792a68284c7d8e0a9a0c7c9cc1c54b0d095788b30ca546c6188b4094b2f1225283ca5cfa49c3d4f74712281458a320e93a2d873912e20d8645aa42963e8d84598c285165d292a597c257f0b)))
(br 101
(k 6 8 0x12f083a4d624bd52c71094387d425261464bc0646ef1155198e31c51d018d8b18aa1df60b143c0612ff)
(br 126
(br 139
(br 156
(br 119
(k 6 9 0x2c4559661a4b157a5461a844bd0a2cd025082c94d62162675ca5c1e68a28495214d219d72a31260a6b14b8831dcc314c955796641c7714d4691)
(k 7 9 0x2669b2cd2b0830de9110a164f248a8d5f130a60d2953b8910f697d6572136b1518831729b638a310b3ca94770b13aa6d9f1f1420f29533945564b20f67f0de95488670b137926915c89b13669085a54cea52e58e2544a9c48992a389d4a3913256b2592269792a910de49ae55f07))
(k 7 11 0x47eb27908fa8eb2692261bc93162c713a49936cf7dae43be5212b4fa4858d6496a42b94a5130b167bec5794628e9253e52ef41d1c8fa1a0af25e431faa92d22721a3833ec6a3d6425f598fa0f215c8899df65096c7cefa3d3d0da48a799f1f06f57c1c8f94f7784ad3e0f4794a4497a8220aaf3481fd46ef618af296899627f4bd055c89531c51a5eaf0b1619455243c9436d51bbe532b))
(k 7 11 0xc70de2e491458a54ac389729161c1c1668724d2399848c8d86ef14f949724bd1f9c89f9ac7757907067509631f6388717443a9427e9bc0652284911627915d8f9a68e8b0a3a1c8b83b0d7f0b2168692317f0b80861947237785199c5c89b20d629731c519625cd75338f94723e9091b58c05f6cf0bf25dde2460e454173211df2948c1d86ff))
(br 131
(br 127
(k 6 9 0x2e4485299e974779734d0c3949c494a12850854b9290fb30e532d18705172162fb9493584a148e9105490a5d998af26a2e642244ef1de52a36192d4d61301)
(br 133
(k 7 10 0x1525cc846192e1474b95eb90bf458bf1c58729238b91c51747e1a9110598a420bb2149e6a2bd7216250b1ca9a9a4cd3f2ea6abf26ac394c049a817eb7352265cc5e5e4d55d1734104b2952a5cc5e3e294930beab1415763e4d4be8b6397d1d42f8b93ad040e267248932f8931dc6b3ac5c388a325c932fb0d5e25ca310e1ed2f330955894611334d75428b12e4584298c8b51b0d7f39)
(br 139
(k 7 12 0x2bc5198615e428e3594a5264910e24cfe94a848f84a9bd2f0792c52a5cc7c4985f55936c70952485f1c65210258a54710f2b98fabc2cd473c8a328652ef9c99c2e68e44e720b19ccb42865aa294b29aa91f0718fce61a752aa8fa8e618b94a477d1d05252958efa3cd48e28c1ed2b1f07b4ad1c1ed2a28dde5ccd5059c8aca831f0958fce61a91)
(k 6 9 0x8b15e1fc908e26f3bc4cc9245d1e02ab07b29e711463dce52211729256b90ab294e214d733933cbc17277925222869a9242d74154976022e43bcce7908b51a4672116bf12249abce2c3))))
(br 81
(br 156
(k 7 11 0x7750509022e3f471872721a4b68e52cde16bf2261f4c39392791bbc8fa4686830d0193cacef8291f24e9bafe162473726f2b2571f0a194bbe12cf21642c48c16262b3132947942d1f8692b26c299371f6783b86550ca44a657351424a825d6443cd46f24cf21de3f0d04ad44f248c15df17)
(k 7 10 0x3bc4b51385afc42d09679fe0f70522aff778cf44cfb3be2e832127d9098fa263ec4b9639ac7e2e45c30d1724c1419f3d3d63e8bc25de9105d77a4606777c562e11724bbe0b2b11f859138284995efb8b829f298bbbc48bedfe2fcff22b0944c27a872fdfefba38c309386884a4ddf170ef84a1acf959472fcef18684b3c4b5f6848bf61bfe031b))
(k 6 9 0x2131f21261a1a80afc7d9391272b77c5c3be122c4bf26d2b86894a44757d83ed2eb1252bf80b3c99a124cd177784b924750b9968b194d55f63eca6c5602ff)))))))
(br 103
(br 121
(br 134
(k 7 10 0x162a08af828c3accac5065692afc2e66a5f845986a92be0a77054c14a52c656c71265394613653ae453a066a14ebf14e8598759528accac45a6c2150ebf12b0d72342a9d6337172408a32fe8210bac97ea75288b2b218281a0a9d631f)
(k 6 10 0x8d2c45388d578af58c141dca710249cdc2fc7729e171f0bf40c066a49c5fcfc24cda2ecae0aa915e53891a56a78292b24695a9d62216a725e7ea1642d4ea508bac9fe53ac632c7))
(br 126
(br 88
(k 7 11 0x1171f26e53860cb4af1024aa15f62048c9d453936912724a68e26d19ac857d652a2251940a0e3f17045a9e3e08ba7a9c9b91833a9426e3f598bc348c8978f90111225d07177d929464aca531f1298f99c85a2e0a70191a154ec71394a62e45e762533d27294a263eef)
(k 6 10 0x4040674abed8e47c4e522fb8babc23317236ef4884ac8602a704a99ca38b8ef149349f68fc5e8e23f0d216c704598e4a99df64bc90a5e42d2a6728e3f179ca941232d9185c877488ab44d262f05))
(br 96
(br 128
(k 5 7 0x434ef51a3426d2b156ef46953050859a93548e1a2542468b53b1e5ab1)
(br 149
(k 6 11 0xa558c5c1dea3468949a5414b48d26a7acbd4a2a4ef14ec758c24296822366a2952358c348b94e0d2b91725289d294d2ef9685286953c35eb05)
(k 7 10 0x1de7dc5c7d91777c242e5093d5df051622c496c2e3e7d917424162a78fc2d0563828d1a58c242054e519237ac15de116f50b145852a2d4e8fc2c51a0a14aa758c5e1b39052bbe1282852a6e8b0a545a9e1628c8c9deb111951c2c2554a26ca558bec295461a42928b34a95630d4162e83)))
(br 81
(k 7 11 0xb11398fc2c7ac143d42966f0b9cc348583494a4d94f39869252162961b398fc5c406724490d52845e3f0b4065222f0d82a5424a918f91b4950595852c5d0586853ac602a91094044262e4e48da427ac0652a746848c9496a364a64b09434f55288dc044f6364f673092730d58892a728909ea44ca4f54956ca3c9539449574953995a4c918449233993bd60aef)
(k 7 11 0x97bbd35435011522a5deff14a3bd1224f0d31d722570154c143fdde20b0d3be724165614e54c16020c329eb22aca777a3409ea8657297da1a80a0453853aa5177da0229c954ac48d4f01868358a697246a777ac50b1b)))))
(br 97
(br 119
(br 130
(k 7 12 0x112a52bca72562575749d17929570ee7a94f2312996c9d179ca8c549398b8b1b28a507724d462749329516b9093518714954e4a54a9196846875958a980c85ea1233f14f4309aa4672449532b57c1c4ad72256935882be0e3bc84a4a731714e2bcef2348bf4448524fa235232310944922ff3b8791fe891233daa55e4cc52cad237a859424524feb111e8925e9faa526ad)
(k 7 12 0x52962ad099a8e9bca64b090851dd464a52629501212ad4792527e0b13aa268f212872957c1c29452a8e7fca64a23423652fb436720935794e8d2c49283ca9c436a6af9c9d496a5221e669108d295462bd632b8388a9e484a94b15694929c95a9ea4a8495a042b52b4994e57a942bca7a792915e49ce60e4e55a4e52995ac5fb17))
(br 139
(k 7 11 0x2065b2f122ff83a5c3f4a920a77959050ad358eea904b9630b15a932f8b15b4d6818382460e56aa410b371c60e257497e95a817dabc8290514d4350ab15487dab44adf614ca799e32fd1fa15eb186bcc568429e656ac4be15b210ceb157c1d02a7)
(br 84
(k 6 9 0x977dbfc7f90b2943b9eb05518ff568ff1359bc045894b0d79afc4a5254ac7f9e73527e95c16ae4a44d60256c15ea49491404ad0e256c2c3d92529d0e3bbcc48a0221c7729de62449356c155f07)
(k 7 13 0x294b1508a323c712b5012e65a0e22b5125ccb45cbd60b0710116252ce4296733709c912a334c1428535069284cea540bcd7e4fc5294e5897e4fd5e4d4ee2fd17390bf58ab417e692e65a2e5ea2bc57a2448ae4ef05051a0a8f26a53afe5a2568157bce0f0d))))
(br 88
(br 121
(br 99
(k 7 10 0x2965a8ba5f0912353a5e29e2efd196ff07f2be5624e8b6597e4652d49d4f0111615965a2e560bf22ca7accac4f4ad3f87f53c8e6e24c95a9ea78bc341fd4242c86a9a7f5787f21a8514239a948ca2a95a2e815393d2b30d07f29c5f4087f52cb44bd02cb4595b13cff0fe3ea12cb29d2707)
(br 134
(k 7 10 0x3fc6420aacd3d172d4ac524a14b50221457d4aa13fc5c528fd1223c94aad91854972931e6820614f5027912a42d164de2efd22e56a96b31f12b4260e1392145daca544188553a062eaf043a450221d4a8485650252cac5090b3747d4ebf)
(k 6 12 0x7ec7caf13741e125390943afc1f57e53aa47e92d8392b095969fb1f1024b52b075794f081a795efd057a9e8196c1c2728c914409170b969194e44de321665a9cd6529254817ec7d4f17)))
(br 127
(br 86
(k 5 9 0x854bacc524ab8aa0a2ac932ce125f9151272122a8fc252eef1661dea1558a4a143aa852ec7)
(k 7 11 0x25afb1523f62f071822167a113214a5faef1667788da7aef51821e32c71f63e84acf612ef65826eb294c5c4ee2f192428ba52ef7ea0c968b327aef5184d5f62ce1231cef94cf48d8c710eb383cb50a094c25de4258f3d11f41d1963cb5962cc2529583a3f1708babccb9093d94bbdfa91087599de4290910a7d0c742cb60e20e5790eef07d9265a50926c7658236121968731cfb351094389363cb58301))
(br 130
(k 7 12 0xbf1095690960b1c3058e21ac15f85998ea7a2f392e60e779a453856a2c5cc5c4aa02c7080cfd8256a9e0e272a313983a56fd089122591b516524fa293178494ead77a4c3e877ce62e22e3ece54631c273174a98f072569192b4e62eef7eabc10e83cbd8e1468704acdec74592b28d0f232564052b2b516256fd2b4fa84a4ddecb)
(br 131
(br 87
(k 6 8 0xa910d1f5521d4244be6f63d040ea49b1c1d4d70d42946a714211a812f8869ac7e9594d61a5f488a31eca71aceb17)
(k 7 10 0x9091f869666f12f9690d10b3515b418fa2c1bcb99686b498ad508952e63f1709e1424895a8b2f8931824047542cb4de1165f0be5cc5e3ec710e47ca145afc45cfd23245e9f3503ac66730d3782fcfd2624224ca540652fd435420eb17122204ea6095b3f116bf968949bd2143442cd456a429aa1b4105f498969fa86a447537c5e3ea7))
(k 7 11 0xad18256c6453e7256c345061a5188bcb53d135296730d60845c349cc5d5a0ad869d4568759cc5c51a7b297ec7c519fa226fd8babc19e2645e3e8082cca79cc7c5994e24e3f01608ab2cca74bc598812354f1f56b1c40453c350e2334d15945c34b312f4b8f6c75691940410f134058f2d13545c7c5394b0d60896b1c4b58f011599bc341a51694c7dfabf)))))
(br 85
(br 121
(k 7 11 0x82a3e7745c8f810b9491a953bc7e2eaf14a24aaf8288f11f3ea1210f4b4be4aaf9a8812343b90205f85cd44e91b294aabe2e20b3f0819aa831f2124164a20429616958babe1b0712555cf24d52a8282066a958f84d61a83a04871354a69e4a485a948d8fa562ea712a828954169e102528a74951a7903b8be8115f0b9a840cf65295129408d257892cfca749c160ec7)
(br 130
(br 86
(k 6 10 0x3d5121e54e4351f0710959bfc44d07409073b889cbdeac70c74083c9027d3b88949863cbc9794793d042065ea394789a467d29dea45c49cbe12ef)
(br 128
(k 6 9 0x13630566ff1275186911e1a4b99689d234ee7ac8d82ef0ef468811a45992a51ddeb99681df47a79f4a3c955e0afa3c84c73bdeb07)
(k 7 13 0x1130ee0b93f9c4c153892a54254a62825392aa55f0715e3b87f296af2a4e22bc77518897e896a24a70692e509469dc49d1644bd582ef06088157c4e2e13646b058e2bcf50fe4988157c5c53d1e42d5f0d08d60b1c28f171165998ef5a78f59790d31c17d025cc5d5e67838ad92e3fcb48babc2369eaebd49a895a39ecfd25e3d60e8f049bd51241d172468b9dd72a313d448b91a47746b05df39)))
(k 6 9 0x304fd1294a8a906942652953bc1c1dd827e8c1849214960eef08fc84a55991f2958e1e49ec24a577ab412b0763896c25de1331f66b0740890acc92883ca53584bbd1b01)))
(br 121
(br 99
(k 7 10 0x42c4b612126b97ecbc7ea16a708729e1624a84a8484a16af978877fafca5ab282a6e2b3175390b5fc345397e1fc31a3c5fa9d4220ab9109469ac47a9d2625e96a52711269510515b318a72f3f9272529d5f07)
(k 7 10 0x8fafc5662a94a12252af92c1c13551a3e0e5f885afd0757aa41a4256171f12b0757811aa18395e3f48d42e3e9553c5c47d4623f1712545d2b075789526e96a575925b050af4ac5c42eb31f5393329c53c2c8492b53a4b071379290b53c7d7f0d))
(br 86
(k 6 8 0x11911911f252328498d5eb314241cfb1f65f9ed5ec703dc849341512126454f34112705a489317f2d25a92c1612ef)
(k 7 10 0x12a2bd530708fc955263afc1ecfd579262bc8924c8751bbc3bca992821c690d25792accef5184497eef7ea0c1669abec2124996bbd465341c5661f7294252a425df2d839415343bcc75f9ec2bdde2fc8759a3c59a2e778b315eefa38a93bc2bace3ea3929172328facc4169294bbdfa91))))))))
(br 128
(br 103
(br 94
(br 126
(k 7 10 0x3ec8b28309204618c3a4a131b4a4359ee5f87bc8cfe21691c6c654b92325d8e10e47cef948570ae43d6e6e6551a64458949ad2e22c9928c4192377a5ca626e4ca1691a5d5a252952649ba1694835c6c7391a5d7e3cc8d87b8fca484933234dac4246534b858a447da555e0f71f46cf32a658c8d36b9)
(br 121
(k 7 12 0x24c4aabc2e55f1f1224c8589471f9c92b8a851cde128312709ca12992a4af375192d2a493c549bc256224446e8e93aa60a0a98e89ac8e13371155c8852a61b2b7ba6c42837987394889b9fe9ca1442c55322441de6e7fa644dcfea184837a14212579ba6d52bf)
(br 86
(k 7 12 0x12325122c3136428fb30d22690d2639fe4763643451c18eb3378ec6c4bb1c496b2ff5084752f1b58c241fe9b3f9233fd2e11d8d9fc9291d8da5e124e47b97f3f12e8d98f1348a6434a8224c499dd8628c9785935143257f85f91b89d04a18e8959dca30fa3d8fb40a6c3d8fa9724e0aa9)
(br 81
(k 7 9 0x10921222b410de4290e6954c344a57e26d09508a7bbc9b12242afd3226cbf54bfc13635a650a1ea6f11f49e6b5b48837a6cbf548a109bad86f34aa61b391865887d30d221ac9b23a9107f4b90ea184895c25212131d25677cb491c55320fa9721d531b)
(k 6 10 0x12a89abc26d7ea90534b8fb5fac47b891a16c712eff50831c7a772427ba6cbf54921113485365f9130ff094ba842157e1944b5226b4b936b1242898a0a1c975faa63699)))))
(br 84
(br 142
(br 121
(k 6 10 0x23e9fafc126999b824c779acdd4e4dd3f5f87723c24b274785d5052563a4e574b15e4ad2705085286ba848ff4244eeba9947886a6c4ecd24ca3e561fe852569b23d7ef7)
(k 7 13 0x1361137dd152e751a43ba4289a6449a0a29d4223e9b1dd19414a1a1893a46bf25663d2cf7416ae25650d2c95afc9ba56f78492b1ef3750df6c128e8f90d23e4e47c34c8e7e23e991f7530bf93cd46391f2b0f65191e253478f8c791cfe964ad272be0a424348baa11562566947cedef2520a4fc3190f2b8985d2664248458933372fc26642ef918bf15f051f7217f84fd3b3ca644fc5396b4795c15271b))
(br 130
(k 7 12 0x14d348fa2466986bcc26c8f3485aa3c53a6d02ad06995916236695398623c4ad1f1b14e95bcc34b04da24e7b30c09b92cfe468da564e64e69868fb29cc318623d4e6956a4c539361ec3ec34a9d029b25c53a4d5aaf)
(k 7 12 0x10b13647d0c8c88f26dee10b494ec53c7d7ef30bf79ca43de4a29c3fd2342e964950f455197b9dc5193989c7e6a24a8ac8ca48f7479de1e4a38fbfc47d867fa524961610b4794e5fcec61c7e325da684ee2a859212fdff4d2265f8f7232268ca61afc47a3f213b9273556a64798155466bb1f3eb066a46c8f8da47cfac1256f3a683486b246a742a8c2468b3cb040f26947d4e4dbce1ab1)))
(br 99
(br 88
(k 7 11 0x7f87fa3a534bbec4a50b35a9c7794e99085a4695a14a3a6a91c7d164d445c743992a488919a5172d2464365242e6a8ea154ec115928eaf9592d1cd1b06090b4f96c9c96cdc42947418a10f28545cad4ef312e858ef9185aa54978f88d89925ca78fca41164b9294c52d4294d4f23a791f23f238cbf44c891272855390921435a852ead)
(br 76
(br 86
(k 6 10 0x11d4d416ca1a094e1a51e16aa116a919fb1f8e8229028f85c4c4b66a26c8f284959253ce6e778ebdc8f8552465a4754321)
(br 90
(k 6 10 0x3dc954d491a268c90b3b8439dc8fd2e52fd1de11f8c8f395a4d06246a112a934787ea374913f47d5746cba9512bae9f6929fb4b24a7ebdcef1d)
(k 7 11 0xbb4d2264a9ef2d11f48652fd11d3f52a9087d1832d246fd1ee90c75de4d48a9834d11360cb48f93747e52fd121a18aec7dfa9292144e371d4daac91a162169544cfa24685c4c42ce642a565a4844aa43295040f3373bc2dfa3f442879464e63cc6f19c1dc7a3ca3273a5a54a19197ea37130fd46cee46d2650c863aa7)))
(k 7 10 0x10a798f35796a5685a90b1b16a53bcc5a89784956ad508a71f67914256c242bb13539a5831d14e5a8a779890a73191e55a52c45c85fa8116a2445a8694ad22a7798fb1a43ec8cad67281568932ac7a91b24f2b1a51d49a9c47ab58305)))
(br 119
(br 130
(k 4 6 0xa30694953948ab49497214f2334855c8deac1)
(br 142
(k 7 11 0x5f9a5faa711a2fcd2a30d2ad05fc264a2d52110990ab45aa1242afe36a1156236b53b85a9fa7aa8cb22d45abf52a246fd16a3fd232c8854ac6d7e26efd7b8fd0ad398774bc6e429905aa844aa163612a8547dfab1)
(k 7 11 0xf228c9aab672609728d11e1dd2a519252420f2c340ab45c481103417abf62a2145f966369915a608b5456362b44292e5315b1f7eac4142a32b484b051a4b5251822acb52b64b351820eec19081e4eeab2fc3cab62b4d4c8c10a1a0c6d62ff11b5f8fd08fa65fa951820eec126e7abf533215582165b1b23617f1b4cbf4969fac153842c2491212c12423051b969fa995190d10a12e798fbf56329)))
(br 134
(br 88
(k 6 10 0xb529c3cab44e49c9415662a7953bcc1e536fd16a29c14e9bd6672b57992d2d5fa60a5447cf24a50a47c6903ccd43cc8d4e856083cab31f1598fc2c5f8978fc8dfa47cac83c9a656a70a78fa6de68b)
(k 7 9 0x1091464b5090b52fd033979ca43dcacc6c3fd3742bcc5666e79a2e131d1ee4aa0a41636485fa1dcf7415e6b91424582d4a72e52a938285aa4ca1136b915647d46415360d2a32857e8b20a5089ba6b09568f7559dd1ac1))
(br 74
(br 149
(k 7 9 0x1328f11e23582b908d575822364b290b94789360c144165a2c69a414a116a994785890b2d0f31511ab54088a89a9de6f5d18219cf78ad3572f316a2e8c10ee9916285a38b5498c124a61a8448d424548530526a71231dc934cad51f1d)
(k 6 9 0xa115e47542a323a474f29911a58a0a5c85c93c539ce9a1327fd2c731364cae65a0ee991fefb8eb0417277858af5884c9dcaf4b46193258c7e5226eab26e7da4c58abe3afd))
(k 6 7 0xb12344ca0b2523e4766e2c4a123e8d9c8a124c829635d4764ec10a740929246b92ad3209794c7d62fd)))))))
(br 121
(br 99
(br 88
(k 7 12 0x49d1924c27e933f95f2b0969598ecfc256bd2862a7f4595e49c1c4392d475224cc50c9d2322a7f4593f246ff49b2c45a4646d2748ebe51c96a144092d4248ec1c9648d2b7ea842b32b48d4725b2cfe57a9c968831ec874a87fa1d4215e2150e950fd4750ea15a8af214a15384b4fd50a1d32bf)
(br 94
(k 6 9 0xde57cac2e62a84c1c2bd074893212b3b906af28220ccb4ca4d530522a5686920f414754255bdc4b5390f7095787b1414ea0d5250932bf)
(k 7 12 0x813dc2baa18e9029512654c147ba0a3dd42a711d9f88e9bd374183dcdeab0fe2a496aacde274a92adfe77839070d34f0a14aa0a1417ea14a17b9fd4e1fe8726a4fe3af70ad3f8b52a5ff0565849e3ab52a412ab58e9faa107baa449ad63a7e95b4910554d275acb421c27633059391d7bb2d1e3f44155248ab47ea3a851222156a53cb41a51e282fd26f1d43a857e99)))
(br 94
(br 95
(k 7 12 0x284910919681be8291285fa6904ab0c309fd422bc124575193f579846f30d233926e1ddfe147377e89525691235621fea326e7f50c248d9224290921419e8e505470bb372bc6c3dd0a8488d2162aff5187b9bc7b9fc489dd3a99042a74ee27e910ca37a154615c6f2048512346d259f9ed36236869fe7713992a1230c993bcdd06a9)
(k 6 9 0x1fe58932a32ac7e8fd454d22c6722c61227eff4ca6c4b5390ceb925a7e90d9c9252728ad0572a32c63e4241ff2582aa48a88d282a32730592ae60eaf))
(br 134
(k 7 12 0xc328cb103bb0d2a3f52924c4b6525cc8ca29fa246a09e62a16a3ca2e735958a9c2a54e1dc2ea845693950a0440aa66e11aa71522056a6187316a3ca7242a0442aa54f3758afc162bf9b89b15226cbf84ac50e11d30cdc244a99bb0ceeff050c766e2725ca3454c763e29c284a999afc5f8912a4ef1f6181fe3f5909b3f88aa722729bd65fb1f538794e44daa57e8109b4389b5fbfd62f7)
(br 84
(br 88
(k 4 4 0x29c83a7eaf29a4fe3abf)
(br 76
(k 7 11 0xa326a8ea0a8f91f070cb82882a6d0eff0a4a6dfe47d4e4753b0ae95cee3489da08692ba778ec7c2766a2760a1bcff8eb2d1ef70574d27aa3c3dd1e48d1f212a2c666e2bb377f9de6a23f4141482cac6193b48d0f354e89bd4c8fa6e774ac21cba91cfc4fd533490a23c9d2bb3726eff3bbde3abf)
(k 6 8 0x13f4dbfc8ea0a4160e081a493f2063f1d7ba3c47a3e0ef4b13342cef0523a4951d82cfe0eaf23e4155e41d472057e0a38fa9caf0ff3488ea54913a82bd5a9d40afe6ac3)))
(k 7 9 0x11e23dee1c63ea71fa23d1a28ca73dc43ad63abf14228494929349431f5388113940c1d5e1a48116a990738ea857ec30a129a3f6531f538a716a42573075789694e10a875a853975867311d5aa057eb1)))))
(br 97
(br 127
(br 119
(k 7 10 0xaf135414f27714682a3c5685ea8c84ab4bf5084a5052f4eea35488f212909224148ea556a2431f549dc1dd46bf4cc94284bd17a488bd4b53277518b92447909982ad49092982aa5262672d2851e2426116b152a55f07)
(br 94
(k 6 11 0x3ba5c46d2ebf0977d8509325482e7214bc95231f3b8424ce4ca34358de49c96c6cee915fa8c2a55e244a312548a0d7ead048926a9579530fa2e4a94a4ef210fa415213ba652f07)
(k 7 10 0x1052645193247d2f1b08fa5ab923aa147877162a14b8998639ba3c7157c1c2857e284913b8af1095fa844bae51e1227756c3423e75242993b850c860e24282ab55e2b446cee9914523a95252913a84365291348774ca8d7ea9)))
(br 130
(br 119
(k 7 11 0x1ea3d4bd24d7795c3c17ab97bc8c5c93248cd24348f498499227721d7b2715e55d3913b27518a712ab51265ea74539273baad322aca354c94469274b4d29c9624d493c841ee779187793aac9aa753243552ad0569a6720e2a71cc5ece6525885e9745a9220e69d7a97b3525a4793a934c85e9bc53d3994a4d52242a324293126a704ecd65a7aa3d7307)
(k 7 11 0x272434d2a32b4b10b54aa6492a36a915a0f6458dea927546bd256548952f4b109d5ea6443aa57e28c990f524d4656aa54f0f17a3ecbf51827552a721abf56bdc5c9262acb97a8992e45ca4caf17216a5ca3d264e55f2b4a90f4ac3790f9abd42b66aaf548990bf2be522fd3a912e42d753378772bd262acb90db299aaa57b07))
(br 133
(k 7 12 0x2a54f0f0a357847899548ef211fa3bc354f1f15a518ad494fd2ce1de3f1b90841a74ad28c20c87b38912a5213bc6cfd5e84ba3c1bd52a3139508a956939272910eaa951cdc509462a55b2786afc5797e9c80bf454e54653c7caf14693afd522852d094a852e4a53547929264ef1f0fd9cabc589725085c9024cc7ca14785893294c7ca15fa2c14f8ccd63e57aa41de3e4e4a9579475faf64307)
(br 119
(k 7 13 0x1092a4a38792a66e93c84b1073849221ee2564eb511f2a7373dce7094c85e8774cbdd532509991a3e566ae15d8fa475925321a3923244b10f28123e997bbf449d6214273454204b150c9eb248439a44b194839d642ed0c5e9262ecdc39a44b18480ab4b4eef74866e610849ddee0ab3bd1e427325a0e7599584388b2d4793bbde6f1516a17b15a9c9d3249c9b8afa3c84174819bbdd5307)
(k 7 11 0x3f6561cc8f2755943443546a953c7c8697a549212bf2b8d85191e4a57afd8f90d1325ecac8697a265532593afc2663e5e8a98688faf5faf7039afc57e128f5095e1428f01cd2b4720542bf28eaf90851ca15f95f215488fa5c54abca3a6a958fd0817ba64a9a9afd7b07)))))
(br 94
(br 127
(br 76
(br 101
(k 6 8 0xa31075189b7b9fcb5921a984f47447553050cab149b1c14b839fe5a20e919084ecee83936618a92d23a30a861287)
(k 7 14 0xc725c08aa35054b4e6b326d0e20a90a6d8e28cb1484a9a4259c152e1069715c875fc6c2a4ee4142988d42cef213dd2e3bc42d2f4f23a859dd462147ba5c58485438ba7b9dc4bab566474549214158f534d8a310e9d2a47ba444695396a157f2525a1de2a26d8e48485962530b18aa5a909ad2e15321424125acd4cb1aaa0a50c54bb07))
(br 101
(k 5 6 0x28c5c8b99284dbde127f054c2484ac526c7142948d2136a192883ac492a861287)
(br 131
(k 6 10 0x2432910b92858cb50ab904bc860a4d438c166606f1f4871a6a70592aa4968a5cb5352492d2848d11b4f26f53928a12e9254b45766e52e5b1d4d55a23a9a98c9aca50b09)
(k 7 11 0x25a950c721c977d89729ac484afc2a52e4b5292a5f68481dd29428632552f090778f97e4d885aa69784a842baa629e90a5e16b9105284ab1a4ee21d3618c6f15c419a57ea992a8c18ea18a85192e7d2b6b88d3251218ebed521a45198ca92924951daca8431c97a1ac612ad))))
(br 133
(br 95
(k 7 12 0x12290c1d2508b50848a2e52fd1fa25c8718e8b508c70ae8698e40984408ad63a2d233908783842a8c970ae831ec63a1e4a1352e8819cc1d16a926e23a7ed1e36284ad1ed8f0918e2060e48c811251a6720a69791b1cf61354889640ce45d2b8812a42a6369a8284c238c9535638a940ce48493518f25549749ba4a8dc8d0e99)
(k 7 9 0x1393f440c845c953351725492a588992e52990c7c28d66243251fa51e43098f8812a4428f6b91020f7215c9527d83abc57845cfdfa10945ab484850a64a3c9509909de3e1729ca2c4d52e26b21459271f2be0ec7))
(k 7 11 0xbf1eea332c638a90519bcc754c942653a2732954b2dde2444b93a990974eae410f949726f7795ea983a4c3dcb91de5faa64a0c79ca44a95684dbdc53d36c709d51bbc1a58e2764a8dafd321722653a54bbd97231720fa21e4aef12e579257786f3bc3ea8c6390e71a9c1d52ab)))
(br 88
(br 127
(br 131
(k 7 9 0x4ba84932bc54c57cfe3aa91099a899cd63e21c972122667e8596996b3065a655a26455926b54263a24f290ad1c52f092e432d721ce4e9996b1c2bca114b9ab2e42504af24ecb8a8990a943926b5135a1842a54a99bc263aef)
(br 101
(k 6 8 0x1153dc5496177abc5a84cd85de2644cc6566870855790e508874c94f4644152da7a331b12d475325ad8526c7)
(k 7 10 0x1094bacc4252eef1092652e55b1c7784650ab34384b532b36389691942acc15c8ea5a86a1d66bf11921a96afd0e49b1eaec112e1365fa1c974755225c968bf4b47342a1d662b41e55b41099b08b52657e56c75de574265de16a852657f1d16a7d893608b310e41afd332d1421fd32525214bab58f1b)))
(br 133
(br 99
(k 7 11 0x2ae1bd661bd4f3f2bc14745a9c93609fa1568b25c4592eb3236a756c7c3d89c8871ec34a2e4f2d47d822642856a16a91cb532878d8438993dcdc16a95264f71f7eafc4582e66a8b2fe5a25a8b2fd422b6ac92d0fa56ce66b418f95e47c6b4993511d35a4c908712167eaf04cc9cb99fcb4df07)
(k 6 11 0x59c7c2663f212366095a116ad252558652b61ac1056d649386c6c908ad86bf63e1bc47c938eaa49fa5a8fcd41fa8b50c860ea72367e8a983abc25cca23e96c1d0221cad1164394ec12b28fbf61abf))
(k 7 10 0x43d4e1a57e77b0477b2c5398e31cad28c7798ec13495e43cef116c765c8c77845b04f709960b1d07968549df0757aac2366091b306560d30d65a9e1e0a9a9d17212a60e41d8e21a55ab44e50e22b2b1529cc8d8ecb115a3c1dde93)))
(br 130
(br 96
(k 7 10 0x41c23e867b86953c343fd368386d47aa411ef58390f7b92d7facc538994d853d3a690ff328ff2474f34a665a7ab1c4c873468992968d988ae96a8d5c8a794fae94f232bb270ad93c94d2234b90ee29c469dd72992469294e43d234c9a65a43ca98d24cc9c1ed16478b5438d24b49d4cc8deaef)
(k 7 11 0x8f28c7f9ee778af929463d60e8a9e451a0e28e1a24e96c1ddeb514e8388f11ef707aa754f0f16a4bbfd6646c932363de0e5acb58e22b352462b4f25ace44867654cb596c942d46113a5abfe5a2d5eb0777a640ff8d9dd8e27677778ff27657c951e1fe7ba3c51d27499eaef5194d4e52523c0df4f8586fa39c477a163bc8fa99478ebd60ea9))
(br 76
(k 7 9 0x9087bd04839ef4d23f1d47aa45496a0e646c7d2e24a8f7bacc3dd21929218d89511f92bdc8ec85363dc7bcb450ce64b8f73bc7d6623a474bb2129a1de3a96a560ec723e425254544acb4d212d3bc8416a95484ef1f469150eea3a088a9e4b516aa34863aef)
(k 7 11 0x42451a423c96a3bd0ab90aec1cef51aa45756663896c25dec109696b3583a04928b98383b936484f726d73252127bb061a2d485159439eec1599092424860eb9084c84ee43b05de8d20e9283bc34c715a2552183bbe1223e8f46c2158e90c1d5247c594244ddee690f71d4ee23ef747aa490824a698fa3deeb31663de3e83b1d831d))))))))
(br 122
(br 103
(br 96
(br 99
(k 7 10 0x15a5593953c2c272a715a47d139ca3e16a5089ce54e227393489b0f79ca328f1393ec4c8ca4289a9c45bed4b1d0d29092b2562955b3f14d95a3a79c9c2d6272f8c91313d97a944bd1ead848ab0754889ea165d40a9c1a489a053625689a051ead1361728b7d89b0c28f8988f2448124e8b53a967305)
(k 7 12 0x10f4749c89d93c149c8b929cf743c3c8ab44ce44e4d28b8293d4841e46953c154a2b49cc2c9cbcc44cf7226a79ccd45c92b3ce3224cab2943de667d9169b12ba084788b33c9c33c3ea685a9e730540c348685cc85091461d486a46a9a054e11ead55ce60aef))
(br 92
(k 6 9 0x8d27484bbc25c9184af45297a0795e903390799cc84778975ea4652fd0fd4253994a0a0af3bcad7a42d0d1fa52c64958a123e5f0910995c158ef3)
(k 7 11 0x4755a4dc8aa72a779c3421697c4d4a29de6c71134158e18e915e8ef142bd51894af5322645692d4cbbc8792225c935682b4e73714248ca532bd135469355e86b23d4a50b1e5e15a3bca394af494939778a0cdc909df295ea65fa10b2929448e6ebd056a96564ad2f50b1de709)))
(br 121
(br 99
(k 7 11 0x9b9375f99629d42a51164142755d3f65f19479195397ab909cc760e24c5ca2c82a1acb21abf21686a0a5fa9c5397f1952b0423c4e616bf0bf94c1c2baa12a450ae51e04d43d6c9acdc6092d2b523495f861244c165cbd4a285052fc5f8a18acbd7b09)
(k 7 12 0x182a705297284cf45cc154f0f1464e60a47505116a56082ad1e57ca4a584c1c26e81295424e42789bd4e72a742582bf1724748ecad1f43c8f90587b0d4e0a761a0443a95055792925e103459b8a7cdc2ba9e1e2327d10620ca78ca758211ead84cd4408992066a84b0c878999b90d13743c658226e60c3612a55faa41225cc1c12250d1c489424c9de3613248cd5239bafe12bd))
(br 97
(k 7 12 0x3de3b0d0bf5e9de50c24838f720f05868f75e89ca0f2177ae48f9292654e12e438ee21e5e9928c9a97aad5fa0e040cdd5a97afc40a5ef70a34bdee29cad1de5f94e998783acdcef28c2c86f3a9c4ad0f29983c863a46d0f41c8cab45f94656a0f3113977a1e21b397b91b4c886bdd5a0eb391721d6b6a312e165260fa869d4de7126429d26ad83c860aa9)
(br 94
(k 7 10 0x2fc7b95b4321f1b32d0715e1bc8710f1b4a57e32cad63cbc3bd0748851996f731c12691979570790ae4919de2ad1b8788d972911ee63b2c2458ead1de4a57e9997c2463859bdc47d22af15ac72522649128636122ad63afe130b)
(k 7 13 0x2cc3de5eef10743e1a77843e1a7990ae40e3079084cc1cef8e841ce223d332187aa49ca422a739868a727287c3497a665c90f51d4f21838a7a1f0d0484eb394749ca3a9ac9d1e87a5eb37b822d5aa3d3c4dcbd8e26489c2496ce45388b9ca12ad262a0909548a3a466928f411124d52347933539cc3ddec1)))))
(br 88
(br 140
(br 99
(k 7 12 0x8148ca50ab4aabc1394ecde958bb2c19d4e257174191765a4c5391f2bc25e2f3b4185292e4c9641ee3e57a563a29c9756b3c9fa0a6793224e822665e8ba7612e4994283094c5e0e20cb345e3e95142425174ab2e3a25c50a0ccb56bfc4981f4fe939b8994b4af0ff4dd0ea15f88510b23091a84fe5f99f3715f175384594f370a757c5c8b91749bfd96f3)
(br 89
(k 4 5 0x5f89723a874288ba1d96ff)
(br 139
(br 64
(k 7 11 0x799429b042cdc3c88549b2dfe871e66588312247d067b0d64199c5ab2e721ad0aaf1720be3fa145799d8629aacc7c42a6f4f0a6a163e1074d57ae43f895a6f4d8f985e6a70a5c7d3629c4decb2d0cf1f2be72cf061475062450a2265f15e8329e67a9cce97)
(k 6 12 0x2acb9052ce5727f0564a530c34ab10ab91274f79a9c9712e294ab14ab99cb3c678af25dfe19e7f99c53bcd56033c167242abc2bcce42a5d7295))
(k 7 13 0xc3055d6739d354e47d7e11f91902a72fdeef3083b2e0a196917fc844b4cf09526e8b6792326f2912610a33d9d022475d45d34216ce214914a89bd75175953c7c256a713953a2e3ef7798ad3cc4393716a8779a55ff0d))))
(br 148
(br 119
(k 7 11 0x10527aa09431715e143175e8aea263e4f13d7fa0e2854b2833d8ba143fd123fd971529e156a35e85c90751af4f230d42214448f49d93d2263e22e9728d7a796789ec8e0b3912e519265083390ea161802ca2d97478aa4cc314e519972382cac9d8ffa1a3e12f28ccb49c14c39584593253c142650a5053750d2e51bfc081ada4caf9c8874e50ac3838cf0bd4b8cf42bfd7f1d)
(br 134
(k 7 12 0x14f070812f50a20e8157c5c5990721cbf45cb342bfcb5a96ac8a741d86157a7a9c9bb1c8b98e28d4f1f0d25c8a725d225292dacc1c8f8699bafe1626f0b25a9b98f1f1374b6b31703794a40cb63e6767ce4499872b09593626c9565c5d5e11f45a6d9e4dd7e2fc5765625b4f575171f15e4de3e17281a7c5d4e05acf67e1273d7fb2c508b54aafc4f54f33cbf9ba9d8ef3)
(br 131
(k 7 11 0x10b13985849a6497a2c979bc17d5e5fb0e3abd1222f63a14e1d58e5ec2e733f105a38c724463a4c7fb2c579971525e29e8e9ba5e3a12aaf2843ca8250c2c19c9fd854f4995e65c16732114e12a9717a254bd4b9d68e3ec32e8f6106b17d7a8a92d4bcde3a15e254a32e65b590b9142a7408af4ab0c4b4a15caf6731712f2852608ba3a4e0a22cbd0e63897d42a55872b)
(k 7 12 0x51d4e51d9e7fc8479cac5a4a12d6ba959091325ad75fe2128367b1c5398e26d2b4b8a7b08f3106489e6891e69b4ac0ce919692b50d8572296672441ec51c8d229b25a85a96836790b48c4194e65a47474ac48d2a0ff2353bce7b170bd23e9597ac35f98e2048ea5623e1be9f474ad8ebd8b8af23a21c2ea5e8ebd12a458b19ec5797b6b418a520523170a7a3e5341b1d9efb))))
(br 132
(br 134
(k 6 8 0x136bd47c5663e77959127415e8accb5410a5a0ab59f17121778875982ccc796d645998f4156bfc3f893a08bd48d7e48d9e7b8c77f87f12665b1c95996af15e27a93a7a9e2ef3)
(br 119
(k 7 10 0x20e9e95aab155b289ea435548ae48391f678ab31d7b1d2264bd174843798619d272b5c897c4c9da8e49cad8f052829e8672ba4ad5636095accf63e4bc4f63f47283374ec65d2c979086592a5ecde3aff)
(br 99
(k 7 9 0x17a9921c4167a8ea544150b23eff21647dfe61909cc82a16679f633c56c2c2649341bfc4a9431d8fd7449aba3cc32e27054a91733d0714249c7d7b390ad4751f3fd4220d261d4679fe47e2e24e56830859ce8e9191f7fab57a97)
(k 7 10 0x23ea725ccf14e5559e82ae4558cf415732108dc1e3a8286725c4de3b077f8734165620eab0914760eff2e62e9512122ecb1565f93b4852f1f7facc4dd9e2b4b98b8f733df61394ad73178f92b46c559394b573178384d907672cc8ec5c28f2d8b94b909378ec1dfebd))))
(br 144
(br 92
(k 7 12 0x5e8bd3c942186a14b461d545ec4c5086f24eaafb4185ea5c5392f2d0fb47d7b5548c5c2be262263e2f4af4b60f0b0aa9375922f658f94b2ca41d7a9748bfc7b99e244658c722b4749cadde32caf12f4cd16930a7a39872b12e2f48b3bd2657a460f05)
(br 156
(k 6 10 0x3bd070f225cc3509070f250c7cef5585f2bd0747d8f1718e4357a5563ecf017d7a8f95f075586797ebd2bc57c1c50aaaaec7d8e28483d061b0b0932bcef558fb1270715e838a765cc58f05)
(br 76
(k 6 8 0x20e77aac538bd5f898af59e77c6c41883a4e0a41d1f85889246ad67b1c4c559474915e839cc4910835e8975987320d8f598f8a147ddeff)
(k 7 10 0x4dd1b20e77aacc70efa0986ff1569b8ef7f8a124d8f4b056b1cef529059885ec1c9dbbc9bbee3a97126658ad21c8324c915e87fa44cb18e93a58831deaf0d63fcbf418ff56af52f591f64891309757c5d9e41c63c4c49883a271731d5f598587d12e77c5c778aac7d078bd642bccb838ad51ddf417f8972f4af32c8dbec7fbbe0a89))))
(k 6 9 0x798ff598692548fa4c8fa658e3fc65c15de24e1a4343de1a435230b0bd48bfc5e922899239592b44c91a45df050a7868a763bcd7331)))))
(br 96
(br 103
(k 7 12 0x1e69929463c744750d9b9f69311952a522544ab1e3b1f14a82a3a47676232a509563c763e0c78e9dede6123a3ed1f458f386889d1cf308f52ab41d490a654e15d25533195a89b11f49c654a2948f56c758e25282d1cad779cc3ed263b94e1dc8ea4c949f689a32818b88ec4c7723a79a4c949292ba52c663b1f638266522ae0a772124260a45d1f949a5df4b)
(k 7 11 0x1474742b537174342fc49c1c495371f11949536cb8e95ac70bf28d2256bbc838112a394a4277778ef5684cacc1261dd335d8f8794860ec78e896acc5694b0ee53a4e0e89b1c121a5a127744834c255aef82aac14f1d295ee07350a957e32c2accb8cbdca783dd031d4a63ea78b8a71ee5397ea586829e964dd7f29097a0ca7142bf4c8bf1fecb52c658ef3))
(br 92
(br 94
(br 121
(k 4 5 0x1ef0d0af26d9e32d8f31)
(br 72
(k 7 11 0xff30c5988b9ec988a194b0d46ef061c860e7792d4e45192a4ae5f2909351e0f218b849a8f0785917133212528b8a190c1c19c9990d55fe9712f83837c95097f897ca44beab210de105839bc83a4e5f398b93985abc498954bd1322efb57897a64829ed36cf)
(k 7 12 0x98cbcc383c141e4e24090747c61bbd4215e1c4992060a186533c9430725eaa8f250c7e43170ef4bd2661861a84779422865f298bcac09397a17218b8499213d8485271f97c5d8e10b30e624c4a1848cb28d2f42cc390c7d0d7f81e63e7da050910b4be3e42e27310f63ee5e859864dc859e83)))
(br 130
(k 6 10 0x55acc3cd2b52b1c24e56ef25618e77b3e7225ec779a043bd9e3bd869116633d8e30ddf3115624caf0979228157926fb3bd9e22c4ca0e7725648bbd8721)
(br 82
(k 6 8 0x4b94f173bcff040c5c94a5ec711949c8672cf01a6330d7b99e142f708b8fc5d4e4648ca84a711647b2d8ef3)
(k 7 11 0x9b29e2ef3083a57174b83ca43175385399c9177b0c8ba1a1e4b53ec5a8f30d1177d852e2e792d63e679c88f8857dc5cef48853c35e6cf020e811dd2e1fd4f170214eea34e52b94bbd860950ce812462f1902e92b1f465062328b48c844a92227295639de3ed1f90ca59e0499428f97b1de699))))
(br 132
(br 76
(br 94
(br 80
(k 5 10 0x39bdc10e978bbbc23a94a269721e1679afc2fe1679b1c8b9de525073be3aff)
(k 7 11 0x4ad3920e899de166ef398899de6163d043fd5a2b51321091a5e3633c59bbce6910f333e36638ef54dfe3dcbf33c82bbc96aa2ff4892f42c44bfe43252568e87331e82475411e62b59e45ddf1b083258bf19e9b52b1c77bfcc207956b3c61a1679877679df1b1ee4bc569cddeff48d241957e137b3c4d9e415de48d8e3cc5f8f282ab5ff31))
(br 119
(k 7 12 0x1130909de9317242ad1422fc8b927050ad39c76921dc1c495484a183905484ef1d20a1de42ad55bfc8e80feada4c5c5391f23ea4c5c7ba43473bc75564e49ca4d47296522fc2851f2e8ad3993347d6a777fb0c15aaba082b6362b643417f9254c5399487115a5f9641cd3b9bc84156f73b8f75691b5fd263acf)
(k 7 12 0x25cab0ab8fb3c618ab67c84798257294763ea723c95afd8617ec32ad177fa5422e9ba0e8fc75feb30ad04ac763e83aadfe0ee6108f978a53fdee5fa85e60839b8b52b63f2f1f6f72831311d5391d56c859ec7)))
(br 80
(br 94
(k 7 10 0x6509bc752932c5c30ce621cf38687f55bdc2ad0e25c51a1c9310ec30ad3faae2eef14a3bcf643845a2665859e6bf0fe8f90e32d260ef1f11643afe162fde6c714b34907146efa392d18e5fc95e625e61d1e5218e4b97e8bc7c90c1c568875fbbe3aff)
(k 7 10 0x121434ef18ef311f41d2a9088fa0e954858e485df1d1fe41cff4a83bbfdde4ac2acba499feef8eb0c8ea1a8b84bab465c758e13356a8f4112e292979097f1d17e2ae3a6177895a2e41d0d4ac53c5e529522e2fd2b949213dcbf8ebbd8645c5fc34539964dd2b7b97e94b1de6a5))
(br 94
(br 127
(k 6 11 0xaf2ccad10a4ba8c569462b4b339852d215651d31ab4a8a96a34b9e428dee54d5751d5e2a629277aa77156dd497d5d2e41cbf32c4b91f7b97ead23e77907434ef4ba8e972d1665192512f494c55b05)
(k 7 12 0x2fc51b3ca0a5a82abc22eef57996568f46112d57a14859073be2e67a5c5f99e57856afcafb79414288e9e45f99e77d050512b20e77c74f2829252f1b0a9ce42a7393d9533eca32ba5cf21de8fa5caf2967f968af0de49a5c578ad7797e57a08f779c347da3e9b9ee16705778899de227419bab59e73))
(k 7 11 0x22ea712e4aabcb327a4ad3d539feef047abd2a2bdde598d31d0ff90a2e59895ca45695e4bbfddf0501a54e518ff24d5b1d1ff0577b3ca983fd2eaf318f3868f3958af29c57996978b8cf458af10ecb599051375197e46c8d9cd26cf14649996578bf10e35a4ccb398a32fccb308af4bbfddea5))))
(k 7 11 0x22e12a992058f1d09729e2e4752a458ad0872c90212d2b1d63a943fe1a8b98e14f1731e3a29cbf1567f8409fd4f170f7538979ef1d479fe3fd7ec74c853afc3dd4f0d11d53c5c5397e2fe5e32ca714ebf8eb1d4af32421eea58691f41cf78e8972530d7f87f8958fa5c1ac25d071f4091d4aabc4a51d2952a23a8519cf340a9e2ec3)))))))))
(br 120
(br 94
(br 128
(br 130
(br 131
(br 97
(k 5 7 0xc72bc485fe639deb91324888b4e84ca0c4ca1c56962175524ca2cd6bf)
(br 69
(k 6 9 0x42c5c96f3f1964c5722dd666f216132cb2cc4850b98966b95b9fc96a4e9993f06b234b1569673390bfc358f64cdfe2cc4ecc440a8e51d35438875b9ae16bf)
(k 7 11 0x4e8932ad0ab915a2167f1ed72b7153504be2ccb91665cd056e6f09b2b69e658a324c4d95a59a4428cd2b19c8ad32d5228eaf1475591b485fe7f1964e4cba0a4d727d0fe17e7f908b92b43f964859e632d267d0af569965057e6b0d685acc9225c3f8babf17e57bcc3fbfc0bb0b5f9968715a5c8ff3bd9693b387f15953e6277262ad098d1c98cfcfebf32cb310e7a83fafcb32a9ad6e99)))
(br 119
(k 6 10 0x30c4a987232463fcab30e86ad098a6e46c109d858a647da3a7c3e8874ed3293939fe1f4b3a62a1a6646cb)
(k 7 13 0x10b48cc12dc4c88b5c97ef30be4f8d6608b97983e9269f6584fcd6b90994fb2c2e4de4fd32b35b859c1bd3ab329e6b4cc6c264b14fb2c4c84eae4a9264d6b7236c35fc9c0af3b936f32dd720c351c9cf31871b5fb3c31e9e28cb71534ca3b4312e3b96e1dc3bd9d331b5993311d48666f30599394eeab534c96761c6d7e48c90a463ed3c1fe4217f3b50eba2dcc7a7a6596ff)))
(br 127
(br 138
(br 76
(k 7 11 0xb912aef2cccb0a35c9660fa34a8ca7c85963cd2a7726e32c9a9b11f7993ba685bc752a26f3b23b6156562ad0d6518b74a9594d56215c692aa9aac456b0cba4d59707162618b130e9e12735c74b16582a9375b2553ebf)
(br 92
(k 6 9 0x7514345a547d0fa4a89551835a356e23597610d65f8a79a43eb0d474d14da9a6a1e683a54a32a6bf31a1454e6290830cc721ac93330c35a369aad)
(k 7 11 0xc321461c1cf332c2dcf341d4d508b7599962cccb1f62dd0799a847da56b26913726d4641cb728d665f88ea54a32fd5a2929ea6e4910e5f8ab296248c27f51d341fe9a4cc9998eb2ad508f30facb2143a89f31ed6ad58c245b9e683834a8d364748393b13f337998d7e0f38ec847d98641d16bf0c38387da692635dc55a24220c9da4e8b5f87d58d6c3ba123e8b7459a596a9)))
(br 154
(k 7 10 0xc141c60a0e9516e7991f83ae44751f12b33425821331d0ef333ed095b89907d254bb334260eb324e8f894a730b4756e09961a67211872713299c7e0e47de6bf23e20e63c7d3213e63c7e9e2651f7d858c8e12cb)
(br 142
(k 7 10 0x13616e9d5f91f243274fd96991e65b98228d3647c4dd0c7dd549395284cf5962dcf313d7db2d7e3ed5a75109598fb42596264fb5f83ed093ac6c49df684b2dde4ce7e85042c6df61f6b73065209bab5f64dd67533be123bc56936599cc51d3f58a7d3295)
(k 7 9 0x65ae4c11822fe9a9c8bf32e525c92911f65c242fd6e5354630cfb56ae6ca750bf34a725c53259499dc5720b2c7d465f98e12424fb1f684b2cb32fe52850fb348839f4839a5322667dc6d075c91f8486920e7dae509b28b2bed071f63ed463ed6e83a4477c265295))))
(br 121
(br 95
(k 7 9 0x61c54266ab1b26646d1d4ccfcaca6a90850532fd07561c363621a9ac24998ecdc4c83f8d6999a841b0c20c4c9fc7b65cce2b0726a27c388a910ab94ed04de5049fd1c4e68efd47456676a0a8f150b1d74ca26e7f4a854c2d37274b220c859dc7b5ccd5331f)
(k 7 12 0x1329545656c71331f0589327f1524cabe2b0723e3f4a0c5451a433504aa3f354ae2b07579210de3bc556e15f2b242254b18ac1d8e4848aa6a4d52b2b14f4a9631f26e4d52a58a429b67ae42e41fe0f215b92727e4fc84459274fac58ecb))
(br 133
(br 95
(br 91
(k 6 11 0x694a5225cd5448973351ea2a46924eb90d329429294e4328d6a90eab99aa2c1946b0ca35cfd0a1fd2a25494a7e857e93f27e3a46d270a943916475293fcfdea4c4b32c66b9aa644d66f09)
(k 7 11 0x9543427f478fa4ef528e4366e2649ab0e4ea324e9b88513284a5484bd50230c9947484932f5a3c6c2528b252999b830d426923f3911661ae427e3a9089cd763e99a386930c47d2945986910a31ed1661ae49ba3e999abf40d28b0d2c32e44aa668e2144ca55024a41a4b9459216188525533477e85063f4711f459864ca05ea0a33497254a2c22d46c32666b07))
(k 7 10 0x172cf0d62f85bae43f95e4f86b5bab58f130fd638f54d4a399f1b19efd5c8f54249910d2baf59c9fac756c7c4c94f9e9139ca522447d2a4991139cbd55a0955bcfc2565a98a42fd13d5064e8fbd41f4be9094f8fcd573070f54d53227d6e47c3fadc4cabe0eb3))
(k 7 13 0x3fac55aef1329b9fabf04abd44aa6ac11f63d5362648b5fbf63e097284b77da542dd0a3f4a396efb4aafe363f44f9469926a49a6caca127d824d2afb609375ba844c8a1256fba38fb23eb111f4fa65fa1331b3ed6ebf8e91f0b17e96eb9146608b15c851a652aef1154c93747ca7a6e9cbbd4622c77a9e23a9528c35c84b19ba3e997e84ca12f560a6e46cf)))))
(br 103
(br 122
(br 95
(k 7 10 0x26b0b08ece66e21a84ce63e2645ad3585a0b3993a8c3ed3e1c448ae4ef5084bc7d275189783dce64f430ba1c4832e67220c7b4fc7d331109f97841a949ca44b907b27e22998f89128c9d2944766e4d63e9985bf4459324a5271374fe5293ce44dd331d85911475f6b7)
(br 92
(k 5 8 0x23f094544248b8f92f7d8fb47c489072f4cc4426448bee5e9191f85bf4b7)
(k 7 11 0xc13f4990b748e1a10651cac4e546ef26f2384860c7e160ee424be0f33312e4fa650941c7c97a1a47d2f4fbec28e3a4e65e4f89ccbc9f1514e65f2b8494310e51cad86ef88a84779098f92f7d899c7cfb7e81d4599c91148d0448e3e48c94a22a19591f4dd230951891c151112f9593f096092f26e20c9f97c5425f2b3bd0e27cef93c45329b)))
(br 119
(br 92
(k 6 8 0x11527a3e52e4f5365f884cd4ac9f3154cc6c4ae5e30c9d9e89791742cac9ea452e0f67507b9aa0a914dc44222414958ba6d22fd)
(br 80
(k 6 11 0x979824e426eaaf951c5c29583094443fc88d553230c49a8e7fc5d0951c743feaa3e65e25ea485147d2ec5e56f925697c254630c9924e30e574988c548f90930c9cc5d4628d830d)
(k 7 10 0x46cc11fe829f2a30589527b889fa16b8bac430a7d822474123b092731751c348d8ff41497c554624f11236fd11daba6e30e4ea386afc3060a7c9f63e49920ac11f6fd11d3f47fc55324e49cc1426e72f98ba8e6204fc5dfa791fa27d82f9236182b1998b1136a38bce61a95)))
(br 125
(k 7 11 0x4348d91d7e89ea1b1d5ba548ea2a0a3d167a9f436224f49527b1d2223e52b0d608910bf8aa7a087254ac9e67b3786c756ea12225b89ac5c9a89094c589354ecbeaa4bd371125e04a94d621ec4aac52f4dd562efd4181372f88d549512a88bf48d8fd4be2e88cd5220ce12f7ca152f1b09997c4656b9)
(br 95
(k 7 12 0x254b902963e939e50647d2b5c85cc7ca4973273dc444252e08b9cc2cc39387c88129617399ba8c2e63e2c4b985bf4213378eadc419334a96e27c4f9dc4192a5c83c9527d2e682978f8b9085848fa9b032a0586a31dc40831a9666162854d4a5848814d431a9586972de6ef3)
(k 7 10 0x2555e7726c4f63e47c5649b58c5dfa8322e12a3e52e7726e372b24628a42a0a4a9de56266950a527a589352ea5e568321248d169b9b8af141958d6972822555e10b414b9dc12a7725e66484b1a0a6e3ef3)))))
(br 88
(br 134
(br 95
(k 7 10 0x49e6711266cb1f203ed164f3347e229f0a2c44ad9382b68b3313a22d222749199c160ec30fa4a97224f3911b9b8b993dad5a4d5fa47c618c3a2c9e2215a1f4f64e50f3327256a2c2e50a22d5ac383c2c28a5711bac9fd3309740c2e6e172c34250b2571514153502516233383821545889f63ef3)
(br 119
(k 7 11 0x99c9c93a3eab0876595a8d86095b3393a3f3b24ec31fa6589526c7d4f83e666cb8e83fb0d5b2313e254b90913e4b94dbf44d522414934d6730704aa0d660a2daccf394d8b326d3ec19989b0ca4dc4426c954fb044a89ace536fd8f8851e4999118f88349a5c44455676a5ce63e4e4b9205230be93999fd5b17)
(br 99
(k 6 12 0x23e4cd1f9588bcadfa10b050f649c5c48c2e0e12e579270779ae41591171179a2e85c1cbe159425e6859118bc1cfe1731148e3e4fab426e839fde649d0706f99cfd1f498ad09cc16672747d3ecb)
(k 7 11 0x1334e4ba1fb1fac847d466099460d247e982959a85f0653cc7e22b310b59884bcc48c2c565093f9115663f175688541499895d663f1705f4885f56c2ca0a2ef35cc1c7990b3ce0e06f41bf5392227ea729b23e49cac47e7224e570709395bce2eaf))))
(br 92
(br 119
(k 7 10 0x28e95c5c58d394ae3e27265a444c9464999c519d68f1107915a7f2548fa162e47c359458fa162244451d229588fa443c8ff2baac5e6afd14632c3ec44c348c136519bc93aac5e561553fa4c4d92648d2f1126eff56c5493a2e4f6464451749d231fa83ccc91a233d4884d9466f30c658a30ce85358cb3ea4e561ec4b9e42d9fc499f55b05)
(br 131
(br 130
(k 6 10 0x9719c4b9e442d327f2222f8fe24495964de22dfe0fe3d90747578831ec2649127506c322d7f430ff24d1610649d9c8597d5e2649122d7e7d1feb3)
(br 138
(k 6 11 0x4732c5f95f0b05792c93b394945bfd17117579d48bcac458fa61a167f90b0ea3e8f2ffa4ab4255063d8f22bcfa2bc428473ca5e9226c49b1ca7abcbda5e7af3)
(k 7 10 0x51c428b2ab54790a7eff23e514950b23eabe8f1704aa0caf13f3d8c6bfa393f45e7225c45afd5b0b2424e4951598fa8f458b93985bf4599178f88b897a7c7cb385917958b39f65306f8b9feb30ff45a0c88a2e59d06af0c3418953a890bfd0b45afe8f35)))
(k 7 9 0xf3116ff12612c8b24dfec721644435906fd8b88288baac4422d2f0b5f91709756c2d8f13025e5ebf31e224d5112aa95bf495c540f6832b5fac78b84b97f470978da2355045d552ead111aa88da2297116bfa3cd46397e4445fb2eaa56c55fefb)))
(br 86
(br 119
(br 130
(k 6 10 0x24d23558b986164fb390b3555224cd51454fa9907fa5c7d97a57090a3c243ec4e5e51c9330e5627224d2e4fcce2e2454322e639f64749)
(k 7 10 0x12a1e68a0eb1f12a42a4eab1704e62e4cc7eab110c33c92f585324ac2dcbe12055ac9e412e79acd541f4fe27e13498b909186566133d13359a6f497fc5427e2e27df61fd8603cc7e2e075bccf53761bfe720f31509fa39268887f7fd55322ac9f514c30ea1793f9d45fa9bfe131d))
(br 95
(k 6 9 0x3cc4f86745bfc8285553f119788b111a4a5c9792f4b83ecbd3ec785c4c82949222998589922b0979909109a4a0c8b7f822279266aaa4a2d87070a389797a7e2222dfefb)
(k 7 12 0x265091fe1f4456124248b7fc7d3ec713d0eb552563a4862a4548aa3b554f44be264ac5d3e0cb88a7c968cb9ebfd8efb02f9562a42c48516ff1421ec2a9d4b3179c879a2e7f8ff59d14914c8ff0f28b3ec7fc267a10b4450522aff3ca2c0bf55515267f8859265f2460a1e62b171fe3fd4f8ac26920fa849227f11545eb257d1f4be22212a49ac837fa5c3c8834c8889ff099e90b4151122affa4a2d8f07)))
(br 80
(br 119
(k 6 10 0x1fe8fa8f174447e8fd8b8fd28d862227f995331d22207f8ba472b51947445233fd963fc7d2227e899a57594a60f1710ec30aa3e89b1febf8ea66ab15)
(k 7 10 0x44427e2207d4fc46169909f1e67fc7d7e42484a7cff09788b2668b114fc4d8ecb04468f3d6591d4b92b1971d5f8cb638fd24e4547fa233d63b2d3efb13d1f684c55963fc7fbed2e08b1171579b2d8e0eacb1ecc342c33bfc1ed2e3f8c3293098abcd7f07))
(k 6 10 0x10720e60bec8490983982ef26628e8727df610e63a0e2448577a3eff848872fc2127f13e43a163a8abbdf2cb1823fe0e2167fc1cf35f87c90779afc82b1c21c9f7dbfd9749)))))
(br 78
(br 92
(br 121
(k 6 10 0x12e4ac4ac7e2e5b9330ae37c7d7f0d262242af2fe3e12185cc60a0be509e49507798adc9892f4c51fa7abc32d06bf8a8a0c7c37adc0f24ac562eaf18620c6f99afe1b07)
(br 149
(k 6 8 0x3bc9787dc4499c15de25efb41d5e93083c15115fb0c868ba24c51926619fc22b2f49a5dde4bc41ca386c555f17)
(k 7 10 0x32d110eea318641c85c4516bf1078babc7a9174460e7dadc22e5e7f8fb12f8f91385a8f1757845c1c2b91647cf5555330b1674c60ec35fa0c45d365187ec5c9930cfe45d071f63d53241cfd8bc7d5e30c1dd330b5f90d22683a1a7ea5486cd45fa0e86c145f8bf7a8bf8993115e174ff4783c2d6e91)))
(br 122
(k 7 11 0x83a2cc33882cbbc2dcd62cafcb34c897a6427d82ef1170799c1459897b2d6e1645bacca116ecb838b330dde05997a6448a3ab710741b0c4ce4e0a9459c4590e2fb978718fa7d7f1102dd3e995985b8fd349528b146c32365b8871dd2246d2f22d0647d2f4fa657f0b)
(br 80
(k 7 14 0xcb3cc22acb25df6ff20e6591d23aff7dadc609fe07b83a220f70794d5488a52fd23f0d0fd47d471d147474f623aa3a56871fd47158b87fa8c9719632e2a877d90745586ef03ba456e7991623aff0cb4363ab77d8f328d86bf)
(br 74
(k 7 10 0x3053f1713e8badc5bc1c8390d5b886bf5073cc85a0e86ade66bf0b799b2c4f8fd41cc17f8fd305f21f31b253073048f8f24cdf30d8bbbca48b727c8d982ef94834cb44fc5429e5fa7b1b4f8a32dccb3063b297f88a91786c6c48adc8eb05f2fb)
(k 6 11 0x48a3b1713e5b847e229f42c4f8e31723a4fadcf20c1216999c53f173bcb77cacc5b9decb21630d0b32c8eadc8f88399bcd5247c32d3e799495bcccfb0839e688aa50a51b0cb2bf)))))
(br 73
(br 119
(br 138
(br 86
(k 6 11 0xa12a4566aa4ba6447d2b0fb2f3fe127d8611f43e9dc3f6565f8b88bcac3bc9d370ff2f61a8c9797254532950b92644cd54b24ad2f41cfb05)
(k 7 12 0xa92642563b9ea7d4f8f54c952cb0a384833a2e3bc6c8bbf50713ecb3c8af3d5329520e5559641d2a47412b598b9872b518c3107a3a644c8993e6562acc783d542654588bd65ea1035cf6223d59611ccb8384a946f90c32c8fa1ac51965fa83997050572c98e28c852652e2652333cbe56b9))
(br 148
(k 6 9 0x20f0542497a64999054ca12cb2623e5078b8f54c61246ccb3f5f63d532951fa3f69228c1971d4cbfd1118707aa895c2428e221473983b0deaa1)
(k 7 9 0x86a8c56a132f13e27cce3d8b9518b92b65efd11b32c509721f69756cbe5a0ee4e542a314619c9797ab456a7acb8e8a12b4b90b951c5c2b65e997ebfc0eb45509721179cd55455684cbf426dfab90fb7eab65e1f684ab4b99e8a31e4b90a0a5e5e99056a5cc797c25eb11)))
(br 101
(k 7 12 0x4f427cee2867aff0ff50c1c638b783bd49798e41450a56f31524c8c7509722e4b7568b9172ad828a12e4c779cbe0e2a498a6456c24475422856e12b3d4f8951732127d5afb7fc5445642173159792f2ab211e5e60a12567a56bed094f884a84a091597ae42c73d84bfd8f1f)
(br 125
(k 7 11 0xbb0711197841a5d150a34bc75fe13d7fc756e03b9e6924abf4252958bb044a92f2fadd3ea111f8884be3a4aabc2a55e4ac562e08396e99908994ac55fead22e3d65e7f92f3fc446aa7ec5c2b5fe2b62e95c555e2b56eb9)
(br 122
(k 6 9 0x994255a20c9b0a384932b9888fd084cbd064d9731163c7c26484b1e5e16e5f18e835094715f2f0bb155682bcc797c7d7282894a44a592f358bf3920c9c85f48906b923e5b89957ab61707)
(br 131
(br 92
(k 7 10 0xea569fc9abfc22f051d6721f49ecc43f95f0d5688babde65f27a7f830a7b672865e1d43ac5d5e830c245c41cbca2c86ca282f342e7a10d79a17414243a921255362c7652fc5d5e26aff0ea41c5d0b63c7c859179798620c18662ad0851e6628f92f50bceca03cd66571715e8fbce1b15)
(k 7 10 0x7ebfc2e92ab29397ea1b171e67f895175653f50d8babc8289515e6b8688f97c45d5e6b1464a91730cd62de0a599c84b95f0d54888a62909ac950833f95f054cc2c0ea8b548834c86b2125f5b8c342497986a92655f15))
(k 5 7 0x2bc1faaf8bcac848a31ac9b2b62e4ac8bc458f1f))))))
(br 133
(br 95
(br 58
(k 7 10 0x1fa5ba842b4b98fa2c4e55a889f40c33cd24a95689cd549cd244b90ec350841cccc323e8b5cc1c284955297212ead26e93a8c5495a246830723e839352966ef33e83cab483aa4518ad28e222b56eb94585195a25de73708129692549730761c344f92944542143392e55a20e56945575473923683a22a93e83ca8ca92e42e55ac7272839fa2e6231f459372b450bf48aa529ac1d86f5)
(br 131
(k 6 10 0x2e495122ad1ea3892a56972a516e88a8415b0da48912867218d727d1464cc915088a9ea790f6b956a2c5b8f3509395c9654b498c1488a631556888a62ad15399931186ba47ef294ce5ea99)
(br 122
(k 7 11 0x8b3dc7c30c8ea52a59ba8c4a51d9ba3e47e6a19c27ea14c9167ba3bf41ee3f110ae4268e525472128ea944ccd66f1b116638994188b26445932889ed220f6612e4992828aa941858e81097a48aac4d4963c455b2f11d4a5154c8ad4e6124fc56a2e5eb7)
(k 6 11 0x7b142284f6fd0a148cbca31463d8a3a7e57098a6452a84c6c797ab42ccb9285224bc459333f56adc294a317212b394094aad116fd15ab714652942f39b852946294b95689179d063f0d))))
(br 122
(k 7 10 0xb395b095b84fa5ead63c4c0b9a0a12ad63c7c3e98612e57d245b92e57ce55a2dcaf5cc1c849320d6ad2856e111212b756cbc5c95d2e44be264ac255b1f6385ba23394a4990b79cacc45932b912e524fa172c7458b74cab60e7f)
(br 131
(br 92
(k 6 10 0x5190d3d916b70ee4184a9dc4aa0cfaaf0fa30932459421750516e9548850adcea4d45ba544c4b35bc143fcc2830b7869d6720e45bccc2e96e52d045592e519f463a2c8292a41a655a7f)
(k 7 13 0x9528450a0c8694208ba4a1cb71165bca52a9112e22cf230c7d18e4b8619e55ea59c8c32bc4b9f42be8b0d54895244408955bc5c7d0a19894a294fa3cc8293386b1d1679091294720b782cc44aa0a910c7249425b966a530896a95050f3113e852895414a53cb1d17390a5455054b95e0b7310aa52a626b5ba64fead))
(k 6 10 0x2ec5c3a8979fd5ac7059e5e20b6159d658b9ad5a2849795e6b3aadc1fc8babc57856c5cfeb7898ad45cc78f828cc12b53e2734f0f2ad5bc5d670d))))
(br 92
(k 7 11 0xff0cb445de13d51bfd11839ea20eff30d07470b78392f48dde17e63c7c918c397bbc5596f07888b716f0710556511aa92d4bd5661bbe2e2342b91b070ae469861332f30eaaef7fab4638255361a4f951bbd078b891bbd872b)
(br 122
(k 6 10 0xbf0bf31e3e13650899569072f32e0e1e4a389b2b425d5a791473d93ea197c2456b0c286462b4a197a65df11)
(br 86
(br 76
(k 6 8 0xf38f84a93b90b1dfecb22e22ca1798cb4bdfe15c359972f5b917142f33fc45cf335996b798c1c1432f888a147e2e50e0a285fe44482a7c579364fc5cc326e27cc397bfeaaef)
(k 7 11 0x3ccff20e77c5c7d30c12b173fc2fe924abce0e1568b9fe619650d1fe61937497787f9e70744cef4744be0e3fdde89d6432e0e77c4543090f32dcff659178687f9e7592947d1e68b0f625c9522eb31703dd262e25e9996c97d35e6525ff09838ff222919fe7d12baaa1a1ec99a569fa4c5cc312f8292f8891f4344fd262e4cc3191a61cdd492cf3d7fc25de79))
(k 7 11 0x3cd7e65a6441c84bcd7e27c83adc4f96e996588bcc5092128ba0e0e2b0a7d967e9e42be2e7f94725f174fa65de9509f59848d3eef7c84a902bf79c34838b70b2a62994260ef35f897a1cf325e4f9e6c72dc17f472b284c4434adde70718e3ce0eff6589f20eff07fb2d117c9f47fa230925e26cce156718388ea229b3d91d4ad471711d7f83d93f1110e4fc5c8393626d3effaaa65dea1))))))))))
(br 96
(br 122
(br 103
(br 119
(k 7 10 0x10d10e5192b01136558795394628d3e0a73ece49f9189913b470a73ece44ea7e4e5749b186b924ea30c328cfa4e89f9ea9e57110a72949d8889d0a9a9c4fa56730d93861ae41b60223cea0f28f4fa9e4705)
(k 7 11 0x4c899539f71d4142332321688a0b275382c933275f85f90b4aa9e3e49c84a844063a88891a3e0aa795a7c4e54e4e57e08127e730b5292b17253c7c29e3ea311f49d0647d274fafe224f452afe3a272a72e45f852a2d72256892e44f94a1e52b3953c9e0b0d01ad1ea58f9392954e29ca12545387dc64794aa963a136b90792067aa70da4d8755c94ea588821a5292b392e64ea714a5ccae0ac7))
(k 7 12 0x15b0d1365992753b1c3a85694f2380bbc4744d50d54a7e0a11d5488ea548559cfc83a26c78086b27ea72fc4cc044fd7f1d09ac14955389d26247cd57e9f17e29e3a20aa74fc3426f0947b1c5f84493a994f8938a6a167e99809278eace16b704ad4f1114e568ad29e1b058391d267054044153753a0f0b639234ac27b2b267235392380c15dec3))
(br 130
(br 128
(k 7 11 0x14e9f10d53ac453b3c4d50d5f90d53adc18643492c754ecf9582b54ea931e0e9309d21a85598b37f935434b13fd7e1a52324693aac56b0ddf3b0599a6723bc839fe235565bace522fcc70ab34bbc779fe5b93ab323a954c8ef13a13583a35662658eb712acf09d77b0d732d13e41cc73fc91bbd62cb)
(br 134
(br 103
(k 6 9 0x2955593a2e833cc10717117499dca74e86731ca752cac5c94a4a90b42827d3b1115229e724e52b5ca164ebf08ba56721399a94a8544452a231748d3eef)
(k 7 12 0x196c72fd073bc3bd865b877aac4fa3a83add023cd232b51d58a9c3e53e2ad5a1e4f91e645ae54a0956391d5b93eb320ecb065ce52a52afc4e50a48d96ef5885bafc5b97317106568b979c1c3e53eef4eccc2b54e27cc72dd6610a23d26ad83893cb57f0b))
(k 7 12 0x6390b5b831cb356ac4429f2b75f87c98eb165c4c32c5bacd122dc852cccb4a8f30c7528f34ea9c49a5b0b5c84c62e29d8eab166638938bac423d8ec356c1c4c5254f89f30e664b412a52d1d2392a7c9e93e48c8156aac4b5114e895c455ac3538cb21491996950445873d4493d9c895cf612ad58898c5c4264a989174a85293b2b5ccb42569d5cc459eef)))
(br 126
(br 82
(k 6 9 0x31d43296184ac5d0d67bec5b88b5398e67ae40d23ce3f0d4f90b7c84752d89a3e86c2d8ebf0a130d4e232ad588869a59eef)
(br 74
(k 7 9 0x1010fb4f8c780ca45fc744357e49894a9c9aafe3e25232e3b197fac4264b114ec78091d2dc8fa6486a3eb15f831e3286ac596f310177a3a1014cae42054f291325fc74ee2e48ebed26cf0cf5c90d14e679dc85a857e29cb133dde11977ac596f9)
(k 7 13 0xb720250bbc31d62cb13e80acc798ef8090167ae421acf8888b91177d54ea32c44bbc17e692253e798bf3bdf30d034a3ebf8584fafde701106808b72fde6b99a877b0c4757ecf0b733d7251c9f7788db3d7ef992a747786597e9f7991d1df116189b27c932226591222cef22e9f8c9d562ad)))
(br 134
(br 82
(k 7 10 0xc311789be441d7ef32263cd7e9d09f568f97789d843c1e22f35fac42c48e87320d3ea75fc7c478ad14ef35c81bd064f88543ac443a9c1070712d2850f379993747d4ef35fc2c4a9170954ee2e4fbbd62079539429f09f9cc2c2852b1d16e4ac21e57679b820d3ea78fbcd7ecf)
(br 74
(k 7 9 0x2fc44ce50117e8bc7416ebf4091747cb78ebcc24d7207779afd028eb3c5387d5f88facc8fa9cbf8e847552856792345d0911f5f91f65c75e6b12163bc40c5d4e1e643a9c8b9e70b5b8a711759adc65afc4f92365bbd624745ba8422e939592b79ae45b91b3bafc8b917419174fbbd9ef9)
(k 7 11 0xbf4048c89bc2d7f1d1724454e77b0c28d4e29c88853cd502b75fbcc518988faf3069959e6292694fc442dcd31d5fb3c1671d3cd6e7799e13e2565b1de6acf5fbe48089f202b7599963cc859e685101858419f51d679f3355fac445d3e5f8c71073be22a36190b102f348d11222498a6c2c24d4d8cbcc4f91953c468a05f4f97f198e8ef17ef384a1562ad)))
(k 7 11 0x33d1f8bc645b98e45d4e11731e329567a84142f933e4a0f38fa1647d9ea91f68f8a74a9429f08fa5562c7142f98cafc25e52c7cc388827de6bf3fc53c5c858ab30e021f665a027523285294425178f8cb7f8cb405e69558b1e3aad)))))
(br 130
(br 103
(k 7 12 0x12745c93c442de1631c29d6f2d4464e8bce4538753b8619271b4783ac9d1724e8ba76232b17e59488ccd36578bf4aeae2fd6e254a563bcc8d9e629d6e2dd162568f046e7f4f2af2b42a9d5210a7996f4f0f62bd1a4852b34c952b0112b4a98e24f0d31e222fc86a9d6ef50ba868fa25a3e82e9d51f2b528a71863da4430cb230d1f2b4e88ba34b1053d1e468ba45faef)
(br 128
(br 91
(k 7 12 0x1272461969d939744552723e0e8d24aa09255055a2e87ac1c7aa9d1b3f13a32c23deb07468f3194752c4859629d0a7bfd960cb311ea659660e8d458bf1269893f25b4f478b1a1c1d2b2109d9081eb5f46c860e4cd2511b217f88d2743b93a4286f4acb48592a4e889d052546bd67eb313a22c379de265989d214458eead53877216855f88b65c3410b166b196c1d2a23c23e7f1332d5ac7)
(k 7 11 0x3fc24285c1d5e9515ac7053a4c49a54b3839071968b2cdfe25aff24c49bcc42996ad639070cb90bfc568c765c8ddeb104c90ab37f8f50934795e952a49f8851fdfe7aace0e1ea50d5b2703b94f4356c8c96856d1e430777aac7f94f24cf52a60e11e7aab58e11e86877a1ab41169d969437ac1ddec3))
(br 133
(br 131
(k 7 13 0x7d18e186c747ce4215620ee45a7e8f2bd561464592b4f56d6e2543d69e8b52c348696661a0c459662ce8e2543eb1cb306f18d0b0d588c74358612a7f11a4e92b3123c3d4feb314b53d5b4692b0d5ba445893216e529632d24d160b34916f318b849a6247add5211ea52622927547add8e0bac32c4619629308f45a9417f274589fa9e5f8bade1aad1494bc49c9d8e23d491493eabe4212657cfe1af3)
(k 7 11 0xb70a7ade727985bc9c3b95f1756a9c30cb793afc2730d2cd6e49c2734f3ac357e63bd42fc56b1c4a98eaf589560af3591ec715e11b393bc5c22e4e1de2f0d13f638852bdf21314693a4a9de2e0f593a2f3986a4413f3f95e6b1339fa3d8e17f27868770d6af8bab56f13))
(br 138
(br 119
(k 7 11 0x554247494f62252596b120eab1170cb2ca4d6241c4e94afd07d5291a23445a74b31161cac24e923fd232424bd2345cb3110506428b7fb2c13345eaa7f2c85929cfa9358895097d0e23210a1d1e5a91d255625649c84a92669189395d2586ad)
(k 7 11 0x4bcab2dc589565b9160b71f6927554a2e2c5660fa59c5c538499f58e5f8c747b0e564c52b164889964985bb2d63210b11628b15e9990a2e9509361aa45888f6196ec75692f3fc8f08b998af4ca569508d888ada4aa43e88d2954e2347d49b1de707))
(br 88
(br 119
(br 163
(k 7 10 0xa307d8ba43070ce31caf07f2ca9cb34695d0ff174ec4448d35445394852229ca51179a9f28515e9508b8887b3fd5e7d33bf4959274e83f52a67908751613f52a6791b2c4a91714f23a48238fa2ca2c2ca9e226587d121659643ea9d26ad)
(k 6 10 0xad033a367256c441162c8fb2f888c729d872b0ad499972718e4449332d166188522249ab54f2313220e95a4dfa11345e72fd11786c1d0a2474943445cfe53a4d5a15a9348d9733))
(k 7 13 0x16ef92cc167114cd6e2555f17111256fd2b62e08d97a8e569acb35bb1c3e9499982349d2b623431f45397e3492665cce422672128f174a85bccc931969e9f58e2dcff1ff3d1567f96f4759c1c9191b1872b839399381e68b53c1c2ccde2ce2e2b4f383adc10ab35b9e6659173ce0e14e5b97c5b9fccb56b1c56a0e7985693a42a0e8b5bafe670d))
(br 83
(k 7 11 0x8d2b62eb7088b0ca797e22c7756ade4e156ad2de2f0d3d415b1751d165984994ac7435e621447b1c56aa5862349d03ac3526a9139a09393ce1a1fd1a8b2cd6f0713922efd2465284b3a88549ab586ef08b469667c875246ad778c7049a232b5492521a479d58f072560eb390eaad91bbd863d4b33e41ea8d9c896a2c7756c34234458eead3ce1a59c1d6f3d)
(k 7 12 0x7f9de5f82fe1b0779a941e65acf386a3e0e0df0720f0d085839164baa57e41c49d1e3fab5dec30f3549f259a2e2fc5fab5178691716645cee9122ead8988f43449a22a3a2e4a87f59a1a9122290a2e1de1aad2421171186bce0eb7)))))))
(br 122
(k 7 13 0x21a750fb6385fa0e20e8b97c855b15059a2c9ac24a74694a17f350bf458a32fd4f0d20e29497c2626c73a93f4cc2c83a1a41d8e2fc868ad54c1c97b1c1332b8abbe22c31fa4aa1a2024c94afd77852ce4fd31e161478fbf4a3a74958a78f92b075478ce3dc7d2745c340a78fc34ea30cfb2e84991e45c7c869d54ac713d2648f1ec53c8d2727a4ecbcea4f44ca7522123529b4849865d1869d95bbe22cf)
(br 126
(br 124
(k 7 11 0x21b0b31cff0b153842a2257ac6271704dd2b1786b3c5b9175384ac648bc4c2548ca167a27b1345e8eef5891717e8bc4e160b1256360b14ad562eef67a4429c9316253867132a78ab0dde12f77c544555e55511455deb18bcac658c72562c54f1717e9bb3e1af3)
(br 88
(br 74
(k 7 10 0xef24289a1a8f88f9669983c2c266322660e1968b77bfc2648b8f98e47e1af30fb6796e3ee76136cf3ce3e31ccf2dd0a3bd262148d244833cd5f1717e47e022fcaf1174295e914060e0918bbbc4ca2f077f85f99c868832fe3e46d1f45dde7da147dabd9f35)
(br 99
(k 7 13 0x41cd4959e7151963bd1f8880fe59468db118aab447e723cd178c9151018588fa8e832b62f2d46429d5a798f395c44da19f1115b0b10656c5c8bbce1a3fccf45c22f0d67a0c29e5353a17019aa148f91786a5611facc5c7da7644cfb47e2f11569e6a5)
(br 119
(k 7 9 0x287234ac4ae8e67256a70594990a4ae221fc5099d4f1710a46c9ec4499c7caa9558fc5c554da85489194451523f2119622e7f499648ca4245c97889b55aff09b274a58fa2222e8b16118e6a914050acf)
(k 7 11 0x11f11f83c2cf320eff13acf0997f99e798ff33d07469654455b151fe7999ea505650a564acd154af38f89ac7e0e2dd370a7798f6214a533c7d9f0d0850be932849ac7e0e15c930aca14a58fbcd4e223133ed6e0acd3d0a8310a48bed9f1711f12f072de1641dfeb3))))
(br 136
(k 6 11 0x12f8a94aef022d1a52a9d178698ef322e8684693b17899f6b7117869f6097a651795c55dec3052b1df617e852961a26a42a45decf)
(k 7 11 0x24416686c2d2280adc808ef4e8c71de86c5d4ec30a747e1a63bcc489e612af386891778539212566e29ddf2347c22d4f0b80b3c809fe41d018587dc84c73bd9e20e8aa3eff42c77b3cf31534a81dd2b1f798254c383c851f85c066a9914e29dde31c832b5fe41d0d0c345e1aad858449164ac5d0d21a83678c718e5f89326f212fd9e29cbf8fc35e6a5))))
(br 134
(br 82
(br 121
(k 7 10 0x8594ec713324ca72430b3791512a4fe430b47c1c535354466611199c1c5384bb0c35a9e333785afc5f921638b112abf0c753987594866ecf0a2a731758885a8c9547858a5d9e1259aa557e2164f1395150a56ac54f1f)
(k 6 10 0xfe77ac45f83fac4bf2b56e8fc448b9112fe56f908890ab745883add8e45c25d630712788a72bf418838a741d8e7f23c63afd5b0b23620c9b24e8fcac20ca795ac4bf88888a9cfb2fd6ecf))
(br 88
(k 7 12 0xaf2170732c80adc41e2af316eb1906958af1e6bf0f6cf2dceb110c315f17116cf95a0219e8b79a145b92617eb704297d27071072dd0ac78588fa9cb727e5f996c77988b81e47ea79fadc2756ebf0fec73bc8f97e4cc53c2d1f639de8588ab46596e2fcad1174295b071160bead8bade1619c972dd9e2b2bf31c2ea46cf20e45adc5b91f57c5de695)
(k 7 13 0x40483a2ead216c32365bb3c24b075b99e20e67a3e8523f159e86595f0733d1f908cf1175bd2c24e0e11f0b5b87724c92abd9e959abcc2be3e0f31f5384ce0ef30fe5f92144d3d2fc90a261e67a8d53907266bf0759f97ea785ab56e1ac5fc2c5f9de9d618751749581d4699f9dde6bf67c447797e4459e5b84fd9ebf798ef1e6b72365b892adc428932de4b3779b3d2af9)))
(br 138
(br 86
(br 136
(k 7 12 0x13b7fbec5b85bd7d4a27b5f588b14c91f23de60ea792c557070b18fa5e2ddf717107242fb5baa45f8fb2fd4a3ed6e3ed8647c2569d9fe42fb58b1c5fa42978891e52112f2f55897c856223c9326449ac48b97c91a5641cc7978932c64e8ba2d86ef)
(k 7 10 0xef186a916e619e7210bf639de41d0b3fc83bcc7da1632dff4d9092a9907fc7e4242d2a22683c2c8fbfc20f495fbcd8e14942822e832125526ff77a943fc7fd94799fe8b9091f3ee2e1e641e168511622dfecb6382ae9215749a09262829965bfddeb1))
(br 82
(k 7 11 0x2fe22fb0bf88bbc7792b0717e223173e5f6445df5522e3ecbf638a72fdf32520e16707858b37f8bf7c8a712a53c1e2e2559e831de11e5fc1c4bcb6d1d328bbbe222fc45e3628ec345e22ef7c8fb4459f2b0f95098e7fa3e2c52f1428f96e538a347c844789d5faa449a542fd422351e2c5353eb1e0ef3)
(k 7 10 0x2dccf0c383c845b89583c5c6793d33e22ef19e5f93d778af89be47f9f241e2e2a4f945d86222fb67a0c778ef8b8f90bf23e0e23c478fe9977c458612a4c91ef91f71167cac5b851accef4c820f354cbbd630110728d323fcb733d6212f2b4a883cd465a3e83c852f20e5fc455216e792c4958b9f2f3)))
(k 5 8 0x11f264a583a02f320228321202c74c94aff1526384fd528badcc3538c72ac14e8b90bce3f11))))))))
(br 122
(br 94
(br 103
(br 92
(br 91
(k 7 10 0x30c844ac544c943091224953a425424c84cc5480bf4235322027f5087b22480a352f0935c4c849421432506d50c2448d0b35a64fe07f1ecc3672641ad2f0d723b3c252e084c04d69945afc48897c45fa4dd2908182cac1ed222252b4b84ba25172f848911229322c4ad274b26e24444ab65e9790895be44aca62afb)
(br 126
(k 7 11 0x3cc91a0442cb3cbcfb92889a6e6b91a3e9110b4190b48ca4123098f9f612f5f88d4dab6462fc86cdc187478ac7de7212260fb4b9e63e47e1624c9925c0f31f41a7586099b3c4d4312e2b48b30d8f1f15afb0894b986459335597c445f9434da16035a5e46998981948d4c986f30974cc4c19c9722d32bf13261a563f01)
(br 121
(k 7 11 0x42484a1b21121888951e62a12f3392f4ba8612242978685052e4ec3425cd6869430912b153bcaca2915808770913589d234284f3413ba4c2728ad1ceeaf21a504c3888a0c35113b925504d69790c7c8293a202958a84cc3c9ccfc456565063f4709e80a1b3702e95d3a48c9c436664ae4a45a5e4225c4bcbc9782ea5e433784a6c488869dd3a4d844509a09099bc8c84cbc264c34351190c7d2ebf)
(br 86
(k 7 14 0x4151106b80a641e6231506b4c98612f9597ea198492830a5e5efb8281b682990368f32f4bbecc388c841dc7ba4c9b21647e829791925828fb0da488894bc7d0511f4b9e6224ac82a8215e044aa2631ee82614bc4cd7670c711297a08973cc7c578890f32b4bbee5f09)
(k 7 11 0xc73ec972441f72f48a6c4052e3ed2725cf24e522a11f60f2c30794bbed064892787a74329422862a4041fc95a5d4309484da2fd214e8bf44d214892104bbbc45afcce3e52b41c54504b220c672463e25df617e18516671060c28395a5d43099787ba121f667909b42fe1e25cbf41a74276824bd21aaa462299)))))
(br 80
(br 99
(br 96
(k 7 12 0x47d2f88a2497a42f926e8f844a6c89a0e5f092024952b4bc7bda499d762244c89cbc89ccdf2087779072f44e12612028589310e31a163be5e21d86898890b16f137cd2c0d7253bd138890b0f311b489b3bc4050e41c4df32721a47e3a4ac809063cc7c43bbe2285897ad69b0618eade2739)
(k 6 8 0x1123ecc33cc448992b12e4fc4c4d91341cbe23090798889b9e6124441212ecde5f0941bcc8487f1f251e5251e3a7711d5a92f4de126b89888cac4ddf31d11d35a5df6b7))
(br 78
(k 7 11 0xb52268aa4f250ee1752ef32164ad1d898871ec879dd6a12f134550f7dadc87a1649e42043c4e3a6116f277cb047d83bd0ea35a84adde8725d8621cf324e7b1f6b74490b30c9392e3bd227b9488ea4a9089fa1e89a1eba61125a3a5677c541ec835a917271133bcf65ba5df311)
(br 134
(k 6 9 0x9749d413ed151395b8f7226778678fce477a272788ad44ac47ebe41ca54625689ce56e0c24bcdde7091ee485113e64e1ef410f2899ef33136a52de72c1)
(k 7 12 0xf992c0421eb77c90179c8442e02485f2c120243d01519233e58224295a5de70909f8890114b95c456a29622297cad2e990ef4ba02a384ca4455e6153858b794ce4f35a890ca47d895a0cef619e44052b94ad62213791841cac20caaef94a8c3aa26779294dd060ceef0ce4ba0d3213d1556cbc80880ca66e25f2b89adc898c39584bc7c3395a94cbc61caddf1102252f219bbce1281))))
(br 96
(k 7 11 0x1011274fa029cc144ea1af904e52a26a30e233949d130d1133ec8f91f97b0d06c74f90d47c4e61a0ef4184cdc88a12fb49ab487899ce477c260a3cc84ab4569ce8a42484a9443d09a0a0480909799f2659b9133dc475ee731059995118489a0ce44fc9e1a1648923a1465988d241bd114364ef94e8694e4494fb2c89184897a4e6d1ed131112522e724ac97c4e13053e58e9b)
(br 124
(k 6 10 0x7992f3cc49d3aa34889f0e71526f09245329b1092de520de5a9f645add3a4850125e44d27519374bd2751d6a2d4915bca489a1e908718a9614c43bbec5988a7532bf)
(br 128
(k 7 10 0x1fa7990924a3dc9784ca5469b084a8cb54085abf49291684a8cb794afc639133e82fc8fc4e833731e12ad0f32268fbf5361fa25e1337282c756a244d891ce5214557e24679a6c8a8fd328651ad6ebf039c7dfa25cb72fe8224277a5cb746ab448d1d3cd7eb59b890a127ea6c8485bc2d1f7e87ed2d272a7395aafe5299)
(k 7 10 0x1e43c9de7322a0fd32a7e529b01953e791224f9474e67eb59488711549d167111543a4e0f29f4ba0c87a3a4f922774eafc31e227982bcdc94a5d4628281282489e73709f0ae7ba451a20c9f32ca5322dc2ba8c5b946909df2922a1e479995159b93123f213be52995f88920430a349ba2a792567d9de0b73cea216f41449ce6e1cc7ba264e60a612264ae0a0ba830a5309ae5e9763a455b09))))))
(br 128
(br 121
(br 95
(br 143
(k 6 9 0x484267373096a4fd2339242485392d66e25d154ea6451e7e18ca3a6a57061929864e532779b89193e994eaa42743d986617e8aa9873513261d1e424954109da09bc9ca667eb9)
(k 7 11 0x5aa7220d531b272918a98e891132265529d988b74c51d0a992a121948d16f554c8accfcc75ac6c5b8912a43ba65094b8ff233589cc6d1d2672112e9d1235196e4b9ac3e64a4ca127f50cdc2d463ce5092720d26b54cfe4a31d538a8a9264264fe264d650cdca9ab29acce4307))
(k 7 10 0x1524ca6c4cae450572a31124c9729513e13f2141596b7172484ab274fe2542e68f218f86096b271bc8aa427f1022853a28ca9485733f5b892a4228d218fae55f0712a1fe424145c9424fcaf284ee951fa2b4a19f9ae5622a60a12951530512aa1ae44a8972dcd621290adc953fa860e266153219fc1c90a0a4fc9d96c7))
(br 133
(br 95
(br 78
(k 6 9 0x5388a0e495310ff498da64928184af259ba0e2d49f93a8c93843be445aa6ba49d1b496a2b714b2865210e5bd253220d722652efd)
(br 84
(k 6 9 0xc30c39c8c7aec7c92986a112992927888ad13f43a663617240c9c9a9022bcdd460c79aa224cd5d40ce488902b583884cdc575164c96b271165acfd6e6b)
(k 7 10 0x13531c1670799984569072dd722b58e8b26e21eb62b4b73fa642e4c7569468d898943375b92546c4d66ea32dcd70907b48883a1d4244507129adce49c95d30c6d32b512e0a63096b292b91b20e41cb79fca5422669fc1c32cdc4b92926f4930c6d3221d8e4953f0a38fcd429e973d937518995b9ad72fd)))
(k 7 10 0xbe142ad27eb763c4c2644d572ad09c95d72a30b59fa555e109a0ab42e5fa60a558f1f15e8f98e141639adfa60863c155213d4e4fe16a599fadc4aa26c75091f23ea927247e6afd5cc1c5185aa131b27428f398dabe1e1125c932af8384ec9c415323f6833f2364e98292c3d6eb3))
(br 124
(br 119
(k 7 10 0x50a1c30d52bf24643d278893b48e3617f1b9c846d6a951238dafe2a9916a43d8624c24c8750ad44e9522754226573150ca55ce646a318e48cc72e62a25c9f0c782a4d521128731d6acb127888496b288a1e3626cab27c4a9427f1961f5554d92550a1e46c1)
(k 7 12 0x24b2303f90e99919871b22604e9acfe992d636b71374d89f2a5965f89b32cb789b1c14f504a0a9ea135c4c2824ca753eb35b92304f93143c6d3a991523584393e994ec44379154c931ad83bace8e2d44caa492891aa6ada650e48d169d35add7f270c15585aacccb0c12a49d4c96a778d9111474d9671b5788da7c2653a3fc8c8887f8db0d7e2824cae44eafc5496a242995cb2c4eacd6f0f))
(br 130
(br 96
(k 6 9 0x19657166ab274598b355bdc4489d4cadc26e461530f48c65967274f923618b31fca3a0e918b593a2556ef0ad25672126cb26d52c7)
(br 84
(k 7 11 0x54cab1ee899de839ec7ba8c4993e991de8394620f255bae41ad720d7391264fa6e3663ab42c846cb29913292add3a25293a36b724b2335afc77907252ef31d260de3dd273dd3c48cd6bf1270f5b887c6c459329d31d3ecb)
(br 90
(k 5 9 0x41c4eadc21cb724ebf2cd3a17e618d894a375b0ef35a5672991962731b41d5e32cab7796e89)
(k 7 12 0x46c55c1ccb25241e36990b35b8b99284cc3e362e437a8eab17294ade0e20e0d6b977a4c7b95e132b97786f0ad3f8d67b5fc8c5f9668d98e9f07bc3d36598632cc8b54e0e1f483c95deab07f8981ee86b98387f5f8ab27c92929a09fd66b79ca4413ecb24eb744855c1cb709f65a243d96e61ae46584ba4e6b5f8f749cb759a66429d))))
(br 136
(br 95
(k 7 11 0x11b31c7e8619ac839856b2905ac6cc79c82deb6b594a4423efd94847dfb2946cd623715236fd3f8a98836193e6113191a3e4cd2346d2efd13b48c43a7cc3a487fa9c553a991222353a3f4f62829d5b8f747c9d61ae423435a1c3a8d67b918a9a2c35ad4a9c956e31c9d23622cb72653b5b4f8418714ca743be468f9ad86a9)
(br 123
(k 7 13 0x3fa8450946ef0b793b2cb304facd3226c5b986a15489f9de872dcc327c59d4d129d08fa7d3624f5359848ce4a91278392349d1f54cf68977aac89a668fb1c5a91f7eca44ca66196932acb74695327448ea62addf15a085189d3fbbd86b9)
(k 7 11 0x13f5bc1c9c96a26c9791986ef1969389b156b3878b54a450a7459aae0e494991ac305567d08aa653a2656acb12260932b313a5a89930d823047b41c99256c3a5a85de8716609d6589959a7c274b959ade1e0ad2e646af8f85acfd0f2cca0ae4c38392721e24e4e9f09b23a4ca850e173674b860a64b593c8c21d425cb0ddea328e919398384d9969f63854a73070aba095b4fc9d6f13)))
(k 6 8 0x3f5151ee54ab48f84dd0ea31faf777a843f4d64e84ea36fd20e8dc5483c853246c3de6e8dc1d52bf))))))
(br 123
(br 136
(br 92
(br 97
(k 5 6 0xfebf146ef08aa3eef3fc3c132bf459262349f9e43cafc97bbcfead)
(k 7 11 0x9b1dea983be1e9cd0d1fa0a8c7d93f43d96424997789b132ef41c99b2cfe47c84932ef32cfb97a4c4b8af933a9c1ca0a8c779672f3faac2fd0745a127d85997f09276fb46909275390da4ec3c91a4e17e7349c9790a468249448d0caa96655499426fe22e86cb07f5087f1d49159c1c4b89315a3aa2d520dea925d22fb97adc22a7f838b725e3fa450f59897132a306b5ba2d7f0b))
(br 80
(br 119
(k 7 13 0x9d4bc25347929322124cd2e5e9b252a289d97a5c26427686a326e4620484933292c25aa74c797a1c31e4a9d851d3aa2c964631c58cfe63a6e5e9313b92a5e21c4e509979fcfaab12f848139516bf4344cf709266528687d55a7c48c7751883d1c33b1d260d64ec74276870f43891a5e891853ec3)
(br 137
(k 6 8 0xa325c94afc871466393f3f8869ed7f0b0feab13284a522743fc357e494999fadc18d6e25cf621294adc7b3f8b721a7b448306670d1825bb1cc29f)
(br 146
(k 5 7 0x2b43ca7c3cc3c87a7497a0e4ec9f8faac9488730c54add3b3f11d51c7da7d825b84f9fd5ac7)
(k 7 10 0x4bc9f0614fa5eb30f6266614f96e27586bf10922d26434c74f9871f26627e3e97897a7e52fb10d1675343827f078ea1d861830d4f8b53ed6f5b0c74a53e26c932acc70a9265369f8f9534fd0f16ab725ec71538aaba2ae667f838949ec4eb0c4cadc31cc29f5f88724c9f26490a3e27e6697aa4a38614fca5f671))))
(br 96
(k 7 11 0xab06183a4c21aef17d129f18e22477a76465148f9dec79790f47d2f2821f65eef558a92449911f3ed8e86a253e9b13a5589b2650b09977d4d0d22649d2f77aad0e2449d2656e24499274938c2894facc1672f43840d4c9d43497b1d26cb)
(br 84
(k 7 10 0x10eab24647cef559ec50cfb3bd0e63cbc31c63cbc44aacf69f0f61ec94a1aa38584ec3d864a42771d7dc340e31d45a756e28c7b2e2868716398445838a2d6e9d4fafc5b97e0ae9f3ec2253ec38689f63ab45558e2aa7ddc47dcbd264252147492cfc45875123293d87da2ea6bf43c18e5aa127b22e864a49d7dcbd6ecb)
(k 7 12 0x32c97acc4f8ef4d8a317e97add664bd97291962dd2f5689b2b672c71361cc9759aac7d936599962b5121665aa2b0f2b4184459463fc557e2fcef5983cab49165d4d02166ef0b75f92f4d892a9277cbd669111f4d8791947359a7e5247cfb1648ac3c5ba44244631f68fa2ce23ba7c87922cb17e2456e0b2734facd3a99)))))
(br 132
(k 7 12 0x3068f250c76082dd2e39acc59bbd222cc265669f0932dd965989f7dab6432f07f5b93e3042dd662dc995c8b34893e56c865f2b1294f84fa6cb99585cd0d7f23166484c1a2897acd561865bd0c5bacd730f1421fd5a2853e0c79ca4a7d081569226b2857e05ba44c15581d47f48add7325099a7ca5670b)
(br 96
(k 6 9 0x41c4f8b34c9122245993e99938c713e9b32d5305063a860e27e6393ea1049b1d430713386a4ab385892986ad1de9993292a6c4389787154b1d26cb0b70e6894cace0b39)
(k 7 12 0x51afc5f95b0713e4a4b7187074957e1865bc3430b1d5a24c63add9705045a4aa326459add220de3fa5e5f96f390bf618de1856f0f132246979bd462866f0debf2cc1be5efb5ba4430cb7448b730cc2ad9085fa8cb71fa0ff39839070feb35b8b75fa4616b9))))
(br 133
(br 95
(br 78
(k 7 10 0x2444b90e9489f22c45add5216e8b20e4bb0d72164598772cc3c4b8fe3bbcc438ee9120e4392e3cd0f117552e883a4f495aa0c47e8a127a4a0c7197a7d331126e9392f4943b906a390f91cc42cd31a38b34c61f114c8264ee45a7c5094988a630f5b84ccc45166250c95e6f9)
(k 7 12 0x45499ce448ca47e9075262a9916e16e91187117e887c462ab913231de62656e28288a6463a862af922a12b3130a520b73b8ad292b759c6d225090f4dc2cd227986156859c6e1e0d6ad4c66f4940850a64a323e454a0986cead25e524d650add72244f30899852250ab58f09272187395196e1232924a79122b914929367998c792aa6224e5251225498f1126e9793792bcdf275))
(br 89
(k 7 9 0x9d4cbe44cc244eb040c31b8489ca631b7c97227509132b98fabc15e9d4c9395c9830724a3f44fa75321fa1fe729143d7203ba661e9d09d4f83fce65e4e61e917c87f0be4fc9c4f9419ccbc22c929fe9f0f608123498dc14a0836a260b4f1473f8ea3049182c4c92c3e12b7)
(k 7 11 0x172af0408d70905f4fa5ea1057c2484ab4d6b95b87c92f84972b70be474fe4fb0408945cfc54cbe2211525cb7b3cbe12ad63c4c0f2a94241dd3284ae55e4242728da5e9335b043dae4143391139cd05820b9979ac2e51713888226274184ab58f1f0af43430cd6c7548830b59fadc4be4a1173989b1d420bf3f1fc4bd138888b25e939c8a4a728b56b1d82141868b7488b750ce4548799c8a18ac457307)))
(br 138
(br 124
(br 119
(k 7 10 0x26cbf4bc4ea7c9308327cb997d0448d2f3f9265ca84504e224a4cc8c929869d24e9b89d2e65e9350a8c4bd2330843c8c9f0de3e93263a4ce2cb09713e2750f671434e973479189d2e547958bf156a3938a12e45c98ecb21214347929ec4ea665f11)
(k 7 10 0x32c61850c756e11d4c8b7509fe46bf236799420f7475c8418874fa644bbcd3a284b9142b317e6584ca75669f5b850bcc1ad5220caaa7c4f94af344b2d8f2f1e63cc2f8934fa841129f4eacd6e22297c7456e2291a8e9f13ea313eb75fc9c27622799961332f173113cd5e264c30a4a66221dde69d5f84ea645f8ee4a8953f926b907dae59618566890fe5a93a79a856f0f))
(br 136
(br 92
(k 7 11 0xf330cf31f12baf9fc3c8ce5689395cbc599f651d2f12628c9997cae3e28c2ad12499e60eaf07f28e0e2ccfb1667da8e1e036ab4d6cb21e424eab397adc979263f861c7c30e3f2f35b1c25cf224d4646d1f4ac15a7b3f9411e5272f8484bcbd3225e9328d86ef04c954793d96e61861d1c61c3c838738fbcd3abf)
(br 80
(k 7 12 0x793faac4ec1c599f60fe5f2ac2fa760eb720e2dcf3ada4a2dcf34eafc4ccc25a95230c9f23e95a0f2f418a3c7c3fcbe4ac707f24c264e6408b54ea1e464f8519f55614343d2b4397f4731ca3c1d860e620483924ce4ca1c4c93e9704ca04732ad0e2044c9cd2e9316a61a7425c830ad55c1e124a51b4c9fc8496a61b1e5eef)
(br 84
(k 6 9 0xc727c978f6799ac6389f5aa1ca316e779023be362ab2f63ab44e93e1ad6e15535cbd8e28e97a4c4e9469f77b2c8790632cb74f91f7987db2cb23cc45a7ce2bf)
(k 7 11 0xb727caf20e87839a34b577a1c4b95e4d857a34b55989f6591b2529777cbc5b95e4bd366592f77a4c2bc978fa0e25e5190f0f41d3641d0f6591b292815f8ad25f2925f1b779fc4fa1e4bc5927dde25e9f598cb1c4919641dcb30f04bddeb561a0c3f92e418eef3106388593ba7d7e9d))))
(k 7 12 0x2b50723e8398e2dcc727d422bd3618f2f43d961c4c3494995f90715e5fc7c196b72fe1e2bc61afe3e2bc83a5cc797d644bcc72dca1abc579e60e0ee790f2af8f9250ee41a657f415c85f996c705fa5eb9a092b1064a9732f173414092f2fc4ae1a2fd8e7f50c1e12f3)))
(br 143
(br 136
(br 68
(br 99
(k 6 10 0x424b52e4f660d1c3047b4895f22d5aab02fab424a4fa3a6e4289a7c4f8a2d1c4968f2156b0c27d82495092d4f604f4993ec1508fd152459ecc35c841abc29aac9f0c211cf235b0d5b2f)
(k 7 11 0x2ac425572f282f30995cb0c1ed2f55856aacee5044ccbd2eef28a8d8a91e5720b93b9ee461ed5612e1e52554c85e6618b907b265675c8b95693c46d26618548f2935ccacb397abc11b338994bbbe5e3cc27a7213d534749c979082652f2f46c939ee269f))
(br 78
(k 6 9 0x1e6a912725d32b307b4b98ea118630c9f5483b95220d2ef31064bb0c3ba4e4ba7d32bf17e5192e264a3498af31c4ca5cf62bcbf798bf31c79a5d86b9)
(k 7 11 0x25e990d6a918254a7c97bbc4bd5249582c71824c89f1aca354ab446d3e57c5152f2f778a5cbc8307e9865e619c43583cb0d2f41b058ea11fa28d5228d2f48841c852b3c815a979794709264c3778790f24f2a44e5224e4f254c1c9e899948833ca5d5e14122cf7470f62ea8245cbc41b0d8eb9)))
(k 6 13 0x9cb1c25582097a0c34186825493e2a57f0f0892bcbf549474bd41079a0828a5d2b4f3414485d4ea5cbf5cc1e42f3))
(br 148
(br 73
(k 7 12 0x474bf2f090c1423c450997ae5f6090bee2284cbd96b71362e5113e596c721a264cb8289c92f50b0e22262264a350cae12ef02dcc39c9f6b98287d863cbcf6a92643be8e20c7daa45aaaa9197b2c7dae49f92151484aab399790977a862307)
(k 7 11 0xb713ecb41c31d0720e599277dade42b9090a272f28f1b5f8ef04cafd3f275184bd277da44a10912653e2465eb32361de4e44c1c68f274f890cbd278eafd6ef905bafe4e51c5aade0e265de3ec2fcef4c8af31cef3da0c929325a8b77d921aaa44508b5172fb5bcae5e41c41bbc83afd8649c9992f7d92f3bd32cb12e4c64e22c992dc45a6622e8e7154afd3f11))
(k 7 10 0x3cc7792583891bbe4f05049d32bf182c725e618b948c1e0a13786b1c86952bf12e5788325c1065765aa57f0779c8444ca13cd8e09b2ce0a86b05def90912a497b043fa5ea12e49f8890c2a94f84fd9e5ecb63857d1cc3116508cb3a9232f15ef3838b532d2330c4ba4e4bc4594acb54a7c49d331d06125ca983bcd7f11))))))))
(br 96
(br 103
(br 124
(br 78
(br 147
(k 7 9 0x1428309528d0595a3c4151195a8eef12595a1e8e9e69b040c35464752b2568f828a3c4c8ec164a44c50a8e22285e6a722213e31c4c50a8711a38832d68b0835a98e1e28751137868b2a2e875d4963abf)
(k 7 11 0x86a0a2e48f0ef5097311a590d21b0542cac9792f4352a5f92b4be0afb14e20c3ce7e615fc2c29d3e14e77c452f958a72dc2dd4253b1d2f4de3a0a143afca70f61dce6b7a3c4c9aa3a25f13a889b12afb1f71329d0b0f))
(br 74
(br 134
(k 6 9 0x4749b8a79ac3c7993f331cc4089aa9b2bbc8b729e7a850932056a51843cd46f24c9aa764ce56815394f23afb5bce453449d456a103390de12d030f47447a7d4f27)
(k 7 11 0x4d45a9465397451d42359f6b710542c3ec4cfb539cc7d9513ee322f2a7242fb9e8bcc3d0b13987bee5a4e41f69bce65b0f44c16b27879e7193ea0424f018c89cc9c29f3993afc2de03378583ea0480ade26415133ee3a8f10f1133b96f4b49e32186a19e849e031917e5bc2c5ac3e5ab9))
(br 90
(k 7 11 0x10d10d42d133091d80a3c11d80cdcef43a5e1068727c8ec0626c712644d56b91422051e1f44666e93a5681518fb0f236a3c4b5274ad02b90f2489360a11eab21c48841c9ed647a7c93a7224f4d4e4c28189a9c51d0b9290f9689cc3d139b84fd445092d4c93e619784f8e423d324f934206728793e611325086d47c064ebf)
(br 66
(k 7 13 0x44d3d4044c86b3ed8e4781c8eb1355a8428487a6c5d9784ad2786a6e0a05d5ba841dcf69b27a86aae26b921e1732b49c43d2b49d72479d49391143656810732045bc367e13f271032b47a1c23c819590f13e40c2c4f9030d939e67a10d96c3c5c91e2bf3f86cac4792b13985ad73d86c9e0a51d2b21b270b931e8e1747d4364f6b11d638414f9274fe2240a3c9f9023bade26a7)
(k 6 8 0x999396e40a8c55a6c40843d03275f8859cc204c785c9e7a31c9920626a72029e9015b89ca4f3d8692744d5649d2f0875bc4d8ea1)))))
(br 99
(br 130
(br 92
(k 7 9 0x80a2286a143d83dc35114050a9b139186567992d3a895c444354e4d8591d51f399ea941fc7da047b4d8692943092b2fa0497a4e30e5642e267547ab420cc24364e13395a142ca1b2788847cad2f0de3d91641c9e429d)
(br 86
(k 7 10 0x692947542cac27ca526a909d54e4356b270fb9989fa3e2626c9f30c4050a479a657590a8a668f52823ea290cbce626cab13647a945a94e7da069629479a064f1925e3a88326c97a668f30c24778811023aa554e29cfb4f83dd9c5ae4e89a9c95a270949492aa23dbed361e43c9ec30ecea89a434a9444d272f91949c30c4ea2810852c9133c9d51f39)
(k 6 10 0x54c7dc7430a267da7d4a9b125a3888a13470d223d86ef3ce568582730b9fa3e264744453f0d085a067a8e8a586886ad486a94d33913a4a94a4091e204a579c664ea7)))
(br 136
(br 86
(k 7 11 0xb511ec3102fb12ba4a6a40a9c4e4ef51e561233913c3a9127315f7da6629e96798f8398f2a793c849585ca3c9b0f25a986838f89b23ddf2f11e07930a6e66555437789b13e837dbdc3f90247d475ad4e272a1141859447925e16a6b1e616810ea186a2a54791f0a62c91229e3b470a7224e7274bd5650ca399c1fcc247d072f05b18c732081ce4f6b3ca3d3f13)
(k 7 11 0x4243ed258e830c4d252128c9353ea51123a8694e825683499b427e26779a56a1b4185365748e9ad1f1303ad74da86bbd4aa107b4d83bd1f35a2c9326c1866b958ea8f5288310af71865d4eae48e91f7e8da14a2d5023ac7c529413a9032b1354363e21656799e8a3cac39c7d272764251ca388393dacb581d4d73f0d72785a3e26a7))
(k 7 12 0x44c426268f5691947c4fe731353c2c8684655a2b435c7c434d65654156c4e728f0958c9e62b33710d9e92b1f0a69ac5b47c4e72a785a9413780ab4f247ca711e51cb75094f139c87908f9ba3e4dcfb8689b15a2d4d68f1477d9e627390d6568f72544bc56cfd5da8c4d1e133308fb133ed361f619e3e9544d4f195282966e8f29c5293a4e5ef0d048543471365395147a9430ade7313404d31d)))
(br 119
(br 130
(br 134
(k 5 8 0x59e465c64e9f0a79185c9125ac451993ab44d62656c8b2d56b12a29d5a5ad4e4f39)
(k 7 11 0x19e46a70a32957e2953624e95d4ca9cc54e811861b4810f2955389f2056a4647ba7b0952a3c14c8f44c1a47947c9d4eab0a74094a2d495294754065a26ca72eae45c9192e493aacb230c5aa04b90b593aae8624a8491161d5c4e53f92a2695a9c232815a92f84bdc9289f15c369a54e5ac9d1ead102164d225e731732790856c8d2b1255688f53a2453986b9889334bc24e8b30e5f551274f8a761cae329d))
(br 136
(br 134
(k 5 8 0x9dab49f2be9dce54f1f14e242a74fc8c348539f4b59c8691ed5a2fc9da9c42ad53f27)
(br 92
(k 6 9 0x27448a0256a6c48d1f3b8809b4ad9381b683230ad47c9d2f7baac2b4ee4bcce7bb0c9389cc7d2320256c9d2b348959b48f91eada08ad11e42c8c42cad86a7)
(k 7 10 0x9f9864fc8c539872b0d24c549133354fc9c55cee2432344d4e0a0a3e962ba7d9cc8c56cbdee1ef410a1a693a9f13e80df40da5f15cfa5a88f53ab64eab10153942284808819ea9d0a20440a0d0113d429029f5a848d1f0d32753a7d3a1e49d12755a243e8892827953a127524a2aaf797955187431ef49918731b4399de3e18c831b45ad264e6911f2d51224eb5a492349d1f8ca055b45)))
(k 5 9 0x14f1313f0d04ea7c55973418981eeab28cfa2e52b4d80a648688f3dd554ae32a5)))
(br 134
(br 130
(br 156
(br 74
(k 5 6 0x8729c8eadc17e66f712b4089f4754e61c3c3091613e85a056a27d0b117334754f27)
(k 7 11 0x1f645a6c27c8126842d333090b9ea057227c93a668b44a9c146815f834a2c49a7c9e88f4f5723cd128153ad420d7e4d86942d4e1f69b0e2a74f8938c2b90c2a745a9493a6624e9f24e812f853a7c53a061e14e7908f3c9dc99a262d64e44d3313ea993585c9d4e81a8889a3c770be899867da7c4d53e0e73540a9d12ad))
(k 7 11 0xa50ee7ba4ead13e56a1e2229f93a9c26c4fa9e4e49e4215a959164fa9cf705f5689aa7d4f2788a244d85bc752a568ad4752b539334adee27c29d3ea52b42669b29aa7a9caca1c764f190f795a669382751727908772dc79a2cf749e22b9))
(br 136
(br 147
(k 6 8 0xb52322cebf44d6b394ac4d8834754e276422173913b1d5fa2c2b6265f84eafd1644c89afd6a1e489067b3afc3391e44c4d4e9f)
(k 7 11 0x2fc2d53f130835f97226c5aa7e267722644cf35fadc8ea467da5615a8127e26a7056ce5465f89ca844ce26ad05f9a56a61ae4ee102b91468917e44984242f3b3a7eab9cc4487722d334fd72850a1224d227aa5458509a4792253e2fd1359d57147191673cd7d033953c7c4fe262b4850adb38ad3b8428c2a511244cc2ad4fce666f7))
(k 7 12 0x525194245685694f53afc3e92d53c4e730b099ce52a9e90912b395fbcc84a422cb09879655695749c47d2b8ca9d3e3dc285694de4e14e9f22e3e17e539866a3dc4fc4e83398590f4ccbf4244f6568f89f09529d3e61d9e6b39485e6a524e3c8aea672712af78c8b530cfb29c53a2caea567209d90d245b8b53ec89a9c8b52ce4d31d)))
(br 79
(br 154
(k 7 10 0x2269911ea50899ef194e882d5d2711999bdd1e25689a048f8491f23d86ad0ad4088ca948b424994783dcc3192653abf10f0f24cc9e620f38ca0499226398bfab8fd1fa2b4e67979d163e4150b0792d8e7131324652a1cd613cc7c255320e6ad3cc9d1ea7)
(k 7 10 0x55cf3539093ed5b0509b29e0b53056bde124063a14e93204a51ee2964ead82a228f07ba4f198e86924f1982879a9e229d09b212bfa394e3ed09265ee14e8114eab2787b9571d11d445ee3ec8f61887a3e6723d4ead9c88288f889e6a70a74ea664f21))
(k 7 12 0x14e5cc4453973050b988847a9cb982c9c5386b5c87ecdc5cc7c9e4767229c4ec450593a9489913464798b93cd87014c94a2b49ca3281136b92732f14ec3828132f730a4f1902cd74ea49d33010619d444cfb3dcea29ca26149e329d8e8fb43c87b0c3f60287a273513a44d1e4ddf623d331d14e2a697bed0229c5694e7323b274e51e0f38cc9d3a1bc4ea2cc31eefb5cc164295))))))
(br 124
(br 128
(br 119
(k 6 9 0xa3c9c48d4e8f0ba9185d53c6c14e9547927598b3a3853a3e469d20a2cc8f9e8fa21d3a0fb233f888aa72706d1f51f2346d4eab04e94f57536328884eae49513aa7919230a73ece453aa61ec3)
(br 135
(k 7 10 0x4e41f6731b13208596c6d4e46d6a11f272a4b311ea74ea7c9e8a796859a645353d2ea9d0a2fd6a2acb309cd3626a73e893ad45990e5585d82a9c478a9538a7aa68f5f966994eadc4e51e4ac2843ea3d2b390fa4eaa54ec3)
(br 99
(k 5 7 0xa716b1314e5fc2c89adc5398621689a3d6f3709d5f879a854e2cc8287d3ca26a75588f2cd6f27)
(k 7 10 0x1ac53cd6952748e93289a844a96a3e85125487414994ea3c27d3ab308ec6c8ea3d2a4142ccbb3d4750a12a5997c9f12a12a5182a3d3a53d1311b2750e5752d4ccfc90a268f3ea9c46cba2764629c265662229ac2d1e9d4f93929c3591d9bad43188b2d525438b57993223ca4a2c5aa4a8728ea485943947184ee9993a756ebf))))
(br 133
(br 95
(k 7 12 0x1199b9f453a6f2d10e9ba742750e13a87102a78785721c6343c2b88f3192d1f50e86ce42850d43bce6e43d399382850f4711e43ce443bcd8ea51e612a4cc3cf330835bcc5088b3ec3c3392245c9d4e1172726a939530f152204871fe6ef34eadc86853c6c92b1cea11e86cfd0f24a86aa4418c6b38831bd6686c9d3a9f)
(k 7 11 0x25e9ec3d1eb709f5087544d1ec70993a93a4bd8e2547d29f0f0994fa1e9d5bacc1bd227989504113e9e275661c53986c153e4944fc9c4f84fc367f05047c9d3f136384e8286733796d648ca46274a99a84ecd64e0c321c994aa165b6706d9393b05051d713ecde729182ce0aab0a7c151e9f2cea593cf61ea7))
(br 83
(br 158
(br 135
(k 7 12 0x10d55c48e1acb135a6a2291a3c48e1af30851f4810fa6baf824c348f2929d1238990a49a050e4ac49d3989d1d238287d1ac2e50b5579adc95a463cc4fc752b48d0a21a0eb5348d1e950fb23c79428fa819c886a14438f28112bab9467554b0c2764e23d054749dc9c77c8d0aab222ab9e603cc8eeb1110e559024593b4fd5c27a3a91bcd0a2acf3938f343482a3c43a0a1167d435e6812ae72a5)
(k 6 9 0x139919e6b718689b1c55888b0e5643487222c3272ab21a47a7e46ef1f691847a7c9c93eb7272ab8989aad652a469f2ac20b5f9c81c60b6b8eade1b27))
(k 5 8 0x24e9f30cab3cc3ed3e475863ccab1e69f93c14509571311b4391b2750d4f8276570543586ef))
(k 4 5 0x2acc327cf30874d98649c93acd3eef))))
(br 121
(br 99
(k 7 10 0x41c294935c830a7d9627d7f0520e10530a7d965fc449094f82986263054f9071fc9f088c1cd6bf5291d0ea0df0740b0c9f10d9c9864fa967aa726e2630507f5094f1d14f118392f2133729cada5e9f5fc2c29cf22fd5232c4fa9cbf348c329ccb41cbf888bf0aaa7d4e22ca765c9c22c9561c1e0b01)
(br 83
(br 134
(k 7 9 0x27b1d27a85a948e91d30c9ca12a595a1610545a9667070b79c88523b391e5024e50952c3c12a790f3192331d4096748490946c324210a9b276835fa7e220951069f5fc643c9164f89f5f92b394854b1f)
(k 7 10 0xfa8ec1c5bafc358fb0f1673e93a61c7c4c5099e842e0a9ecc64e14a265017ea544047ec44ca13a40ab506404a28ad8dc44e6bf8fa7c2547f8389f23a23afd4c94a958fcac8e9014c94a27e4e4c4a10faa9152bf83927878fd1fa9909d4fc447e98646d114fa963f21))
(k 6 10 0x2422652b1f29e4f8b983adc4390786843aa53a2e42b91d8089f95c7721680a1d3aa94c8a909d54c056e2dd01216878998fa753ebf)))
(br 97
(br 130
(br 83
(k 7 12 0x1394850d08f2750d9ecac11f094e50195a1a9513a95a1aa904c67e9d548b9276424753343e1af709c9328f4352a4ac1bdf698cfc9fa669589d34c3553070a90eb398d88ca14a9999394c616474a7ccdee4ac99d3c5c9520de959ccfc1d57234a3e0ec713b8790911e3a8ba52c3c52c444ea624b51f01959390d627662f716b4e8349124c9b51f019189d13b3113a6b13935a468f16b9cc3666ef)
(k 7 12 0x2dc809f6c70b9638c785816e27a9cd7d272b4aa3c4a8ad47b1e030718e13ead7dbdc83863a742a50e13a8723e0e17254cad8e9513e3f899c1d1148d1ead8088ca749cc3448d46b91464bc4ed0d0d4fab5eeef))
(br 136
(br 83
(k 7 10 0xad9fbdc5684195b41465031f0832b5ee2b49d0ad9da044ea663e13a5121c3e93a9987aa40bb2b9ea422ee47c863e204ab23e9d2668fc35ee9f27a1e63e47dee10656c7cf79d84489f42c7d56c713d51d3b8789f2b4294ce4fcf44ec064613b7513a2147d4094b3d9584cd5c2b4f28f28e3eef)
(k 7 10 0x2b4b72025c88f9730d47c1c8f89d126b92b5524344ea1a559f6ad4fbdc10d5abdc9d4191f808a12949d5c8276431f0838fcbc41956f756b1c3b89d638991f42a50e9d11f20e8f97546ad808ab31d0d0a943a74b90399073b4f88f9dc7f55ab5eeef))
(br 142
(k 7 10 0x14b07202b713a2764286bdc23d262a47b91f85ce5013ab1c4060e21a7da7dee47c1e51f0b29654c04f763ab48789947e560a38f89fa3e817bc661a12a86c7c86bdd3e2422560247c558eb079c9e45367e276958f8ab7bc658e15a7921e8fc6450a023edee1433f83921878c78f9d44f8f74861e8fa6552a7)
(k 6 8 0x29e9b1910f47c8ccfd4e1ee2653d8fa9d3f351ee3dc7bce54b0d0b98f83ace48c93f4de72a741c4f95a0d6ad095aea6a759cc7d4ac7))))
(br 91
(br 133
(br 89
(br 76
(k 7 11 0x4750124e9f15d2753993d3c8093abf29f0f12d3f512254b93a86f23d3b2f0b0c4e5a8e8fa44e22122a723a959887d282a7c3d1d8c8bcabb2d10a4ec151980cfc878ea44a3a4b49a3f52d4752a1ac8907396956329d487a33013e8378e69f404358a3378bf47c3c5fc753b49)
(k 7 11 0x14708cd3d070c3133ece417319a7c3c43cda8690121e813e90127d0f21e814e90f46ca09130bf3ed26bb2705ca747da0a132f22647c94eb1108795d9fc644e89da763341408509f455a74d24b454a4aa15049fc64eb1d18e174639d5162373f2730d5386d8484f90d4fd126f1128b29e8794f869012251923280ae67ea7428aea4b014653b05))
(br 99
(k 4 7 0x3ac740db11475421427547c4c828a09d54307)
(k 7 12 0xf744c8287389a3c4084ccc53a2751ebf11e404899ee9f0fa47c3d4e23c47a3a3a93e6d14e11665464ea7d10e4793e2028ec9d0f45a757e414a11114151d4591d2021ae3227e629d4cafc1f63207d4cc666a27c758888f4c60a4c44dceaa18ea9e7ea903fafc5f88cd35059f92a53c9533a9c5fa2c44cf74154e9f9c84e5192a5059f90544d3ea708b3f8692a54e27e45a1d054eafe3b0d)))
(br 130
(k 7 11 0x10d17243e1b41474436728790f54a129f0bf3d8b32365d31c548b34ca753e16653aa447a4246e7e998ec0454897a758e256fb868a911e24b354853a9f12a5cc357e21a435531d246516564ed2b86a7d4e1332f21a63c744fd2b539324f8fb2665e2663a850fe1d6d623c7f7d94e1ac8f25e734ca7566f7)
(br 123
(k 7 11 0x33a9c5aa3253c749fa127d9093ed722a68ea028f5f93f54d4ea921a07347a757e54c9d2b689a770d53a7c899073ed2f5cb1c25e4fd1497a4f533687dd4e3a869474bc8ec3497aac28caba4a0253847c0533533e87f1f6632ac4bdf627d4e81093d4e921192a4fb2f9294e4bdf6750734f95347a653ab3)
(k 6 10 0x40a4454e4295a3a751664f8509d5530f02664e9d5f92b41d13226a71325392524a459d4994eafd522371d2a693a1e7d21e28cbf93a756649d0744d8f01))))
(br 119
(k 7 11 0x9194a8788f3a95c9f02a64b478784e933470ad2764a5a92d27532570d21b4444da8f9d898c1c36a3ea6a79384dd1c7f15a4d84c96b274795c298349b51ea791c044961e264b5132752749ca024fa9c5a86927d4ead9381b51ea727a98ad44793f259189b2b45696a4cace5ef7)
(k 7 12 0x265670122623e424d5664e61aa715a90a1a2a6b32a602139406169087f23d0fa9acc8793985c354f07087c1c232ad4e69e8793349d3ea786824292d3d1e4fccc9aaa629c8f4fc9d0f1325acbd66f7136404f725e9d5982166693a7c3c90151cd24fd3d4ec7)))))))
(br 103
(br 124
(br 121
(k 7 12 0x16ea136c541acbf14f53a045f94f4724e95ade2a25c9590f9088f9797e6d848a589797c25228d12b4bc958a92b4144d91e50cbe128514246a1a9b89547846c9d4e11aa75fad420a29e1f212e82570547c852a4fd2f1063bc3d7e9d)
(br 91
(k 7 9 0x43d012122a66b8a829c7b15879b45390543df6898735fa4443d018a8fb48a5442c7dc3e5a284539f64ae270f25623627018a851cef132270f13d97cae1285105909194450b2431314f27488a710d45afc45bee1e9d)
(k 7 10 0x121244ba4095c84a2a67256970ce89877d044ec8446a862a2fc9784d1c2fe028581765f09455f60b5574da2451a4ed1e261ac5aa548484ed96425d0da2d51a2d4ba4b6170147c944f62a25e5368f131478985d95cf6122648f1740ba8f80c4c4897f4d4356a51c25df631d6b2f143210774cafd3b11)))
(br 99
(br 136
(br 86
(k 7 12 0x2ea7451c4d91f2f89847cbe561e490d041d6832f8fc244d92e12242a3c99a574711f1fa091f13a25cf321349052431f3dbec36905429054e909514a08d3213c88512e449e54a06b8ca443491f859e502a705d4791f4bc8f8d6a70f647e164ed5197a3d02b50546573f13a1a4f31f0811a4f22ecbd1ec3)
(k 7 13 0x53844d05539427586885a9cfb27a50b0cbb3923e979ef150fb29cc38fa5efd09792f35c7d2629a20295a3e7a811e686a4d421e66929a42e7a5353d2e9fa8153ad44285750a5d11f42c348fa5efd9c8b510a5d2125a9b45ac3656186a779a947d9ee0f6750f625f1f619750649d2215c909a44596b2f0f2484bac3959210479065d6192134cade69d))
(br 130
(k 7 13 0x2e91b392a72b257010a73ed022944d91349d1e49cbe813087b11e8180849e4279214ea14a3d9ac429012e94a8f1219fa8efb92881030a6ece2051f0909b2668f77c865ead12511b09898a3cadf6b724e2d49d424244975682ea3d3b2143656f3)
(k 7 11 0x11384a066a25c61a8225f4184a3c23e26a752ab444d1f569fb010ad8c823e5f094687ecbc0da5d97c252123290a9d4af310995884a272b5284854b1f24240a0c8fc05fa22a84cac52a4a84c4c14a4ebdd2195922fb5b92f1fa274fd2d61684a1b3708d296122552186cac8589bc2d0d9e93790a9de729)))
(br 119
(br 136
(k 7 12 0x959b44acdb1513d95c24fd25e7ea723f5321d54e20a50cbe12257090f78a92b849b50da085094f2b61a144c91e5392f49d2b4987ea047ea66022868fa5efd48ad4264a73a8b54bc991ed229d0795063e9591f0813ca3e5e1fa90923551fb190da48d053223c4e923650da4150a2fd2229475204f3415387324e264ee97aac55a5e8f24e7ba5e935a89910aa725e4bdee9320a174a8a2a813ca3d86ad)
(k 7 9 0x276424ae53150978f9430910248a824550d9084aa644ac7c61d0e024e447ad4958c31874391c041d54e23c9d61c84898205ee8f97c260aad15a4892f30c4895b359084aa6a9980840a428d046c7e1291029c9790a34958fc0652fd))
(br 134
(br 136
(k 7 13 0x851169d0545028f24d5ab5116b710a214ea224932143c90a8156a9c4589d22c42b0cb53b8b50abbf52179877569cc2b4f222c815ace43ce8a2d4797e95f5067285538fd2b4a08797ea1445a752f1f1298985a90a3bab666f70792154e2149d45854493569ed6b27)
(k 7 11 0x485390a740c2c1eefb29c7d93b4390c1443d164a5f64a509a6829d4114ea194a1672b72169a83ed1f46c84909ee8194bf41fa84a065213994a852a50494a845aa124245067284a14b594a057e828970f2ad4e44ed394dd4e61a940554694a979b8c305dada9e3f290a787c1642f3))
(br 144
(br 74
(k 6 11 0xa38a1d1e2afd12f30dfaf316e30d5a7e861c042668e9b97e61a3f0f79cd45b9e6106799f7157eca44e89d79897bed6e4bd430694ec94c31ee3dcb797bed5b05)
(k 7 11 0xbfaea4a24a6b5b9e64552725c48cd75d889b47da468881ae33372331f79bf4425054565e22abf29c369acfb5b8990994d939539399ac3c4bc24a1c15e612f293cc19cf38fc041e7433ee53157ea344a62a2de1e7e9e65554128425d323aafe2212788a3c479f6b711ea1bce0a9d))
(k 6 9 0xad264b73cc2b4b748c147996e828b78985b9e6a18aca4042ade2b4d4ca5216a61ab4b7828b5455e701))))))
(br 97
(br 124
(k 7 12 0x42c11e96c2e4a26637010b527616f320a859f6798f34866ec722a8093a2143cd2135a0a2152a9d095a6bec254fe22d3abf5b88522a1e6614553a4553d429b44f50aa953c3c4049d13aa78784ea9e56ef)
(br 136
(br 119
(k 7 11 0x11510af712342a9c519324490708594a0ac7498828bac74e842d5d4753cac133478a8a310a7f7b88511e429b48a9528d538a908b1fdee594ec3c5593229dfa548a31393ba6495a3e8f5a87b2968aa3c8aa653b0114791a56978a1c8c52d0547cae024fd3b0b229a829327fa1c8c50cff2f7b836932f723c47b1c478ab36932770399e51e51a9e3ead)
(br 99
(k 6 9 0x82c1c4ad261e7071532b4e9052b54e7bcfc1268f95823d3b0583cbc4ed264e8a72a4852d4a393b2ea75068092f1ef4d0892751e53ced5b1f)
(k 7 11 0x7b9b4fd17e49845532bf7ba342de2a132bf7bab45f847adcbf8a8bf4ba741e68515a13d7ebcd0a771e6569b54e27ea7112852d49d8388520cad051ced5b1f7bc344153a7b887bec4be0b075b8f708d7bab47983c9a43c8d68d56c7c4e8514155a3cd1b0f53845ab47ba34568f32b49fa0d1aa712e235012b5162948d41a757ea9)))
(br 130
(k 7 10 0x79ca494bbc2153983828e1a87bddde256a51073cd0aa7216ad20e9d63d0483879b1cef0ad5492f074e883c34979de83a3431e5e77a0e25f0779a76520b786ce40c29d458b74a8b754c3c978ef9c8932343b9061dd266954ab5ef21057d268f83845c3c23c9722d3b0790856ce5430b7a1c1c235214ad6f0f5482d446e9e9d47c1d8e25648e86ad04ea3e5653d4390c1ddf01)
(br 121
(k 7 11 0x86a424348fc853a04ea8e530d0794493b2147c1c13f94a548088f4ec860eb70a14295223e8d20e2b48d8fc860211a5292ea94eafc46887c84bf28c4ad1547e8241d1f94a150211f80a428d23f2954a9c2750141894a552f2021066f4bd3b218384ce4241e529d12b4ce0f0116a529294e92f83c2d1e21686a1283cf483c854ec7)
(k 6 9 0x12917e17ead43d0211e5bafd0780cd42fcf741d5a2dc2945bca66ebf0ea51842952755fc1c27ea32de52f79cc344a51e26a8f8f91f27ea123e0e29ca091f465028f56a02c7)))))
(br 91
(br 124
(br 128
(k 7 10 0x4ccb4515159e85d132950b329e1ea30b329e4e32c8f2cca7a9e1f0596a149e853c165a2cca72fc92c85224948297ea754a3447877a196611e572bc2bafe4a2cc8f45834aa48b05dafa1eb3538828a79095d899ac82a422ea3c4791387acc11e613bafd329d)
(br 135
(k 7 10 0x84d341b642f3132848ad93aa3127a7c154e1329d5f896d0493d3d670b14e4a89329c4994e8d2569a23cb329d5614d358fb12a429ac966d25e90885358ce8d25e88a429d4c850ccb45c8c1ac95a1c9de715)
(k 6 9 0x2124853b29042a9ebe1326b2ce5f1512f7d91346c89a0b2f1f68997f274e927538a712f598a72657f2d17e44cb397c26169100ee9d5fc2e6e09e9ac958aa168f105a79424552129f0547a9e4ef3)))
(br 133
(br 134
(k 6 9 0x1073cc18e759ca449caa24a539488ad3cc8392339a0a2ca4a0e5485050253d41828bf46ce522245413dd115686b41de6a7)
(br 89
(k 7 11 0x4552d14f25b4997c249e9091095050250a165a11341e2285222a946ce420b3f0a71d67284d3cbe0eaf717495478408ea2e91b390954092f3a91b093fa4483882c1c4ea5a7ea6420f2d4293b419fc049294113b11a49354269f0f)
(k 7 9 0x6b13a4695a8f0d62351f2510193856c9d7e8790547a9c11a8f9b88f8986d2b4404d68d5fc248c88f28652889194449ca03292030553cfc92856cbc94a561223c4e83aa3d5a8b0ad1d65f2502bd1e509d65f098989ba0288a0a8f2842b480a751e50d060ec7)))
(br 121
(k 7 10 0xcb10946c1c86a0a8d9059397e4860e9d045a2222e83218792b14194c3488a52276832183c544fccb2422652a8f9390911a82aa44e88b46c860e275212550563c0448440afd052565f8bf43e428d54894a570743e1aa7)
(br 130
(br 128
(k 6 10 0x29c7f4b51a4e52d26a9fa350a26b2d5749fa6a8d4eacc15b41428aea2695a4f414eb1c2cc49d669d46c844949d3d86b41c90c949090753d6ba2a9d1aa9)
(k 7 12 0x1392a44ad1b09212968fb86883a2cfb469412354e25e83c8411b0707f24df72f90cac8690d2cd4b25ea3c9e42914eca4222b3222c72830d9c886d05114e82356663831cde5391b4186ce52210d46ce421f2faec455210a134eb2f31c11ead97859a451a236832b8482a65ead1253a86f2ccc7a08839f647a2ca931c1fc732e9323aace5e9d07516729488b331d3a4e43a8df0d54a3642f7))
(br 123
(k 7 12 0x10f3f49d2b42757e538cb2fcb2264d61323acbd3b7da345682fe8e9da87093ed1a0ad919a48c90797a2c2b65e5451b259faa49fa76272fb949550ea2355a48a9e4f0d054ceb5d13a90d05259f851d1b218783691a4ec3c46a44119556a75d3691a4e9d65eb31254a4fe4793f8382b51f4312256c1e5ec7)
(k 7 10 0x2cd0d050d1ceb2110d2cebf2b07554966a085f8d6a946c3c41e121532f7d90753921494256a997bed3b2917e8388d274ad978a50ea4ca761e49d2f14e9292b7dc3c46ab55228c57e572706d2349d3acbc3693a46c3d661ac35cbd8f1507ec4d1a24f1328d3a41ca71465fc955244d8f01))))))
(br 121
(br 82
(k 7 13 0x84c3482aa4549264ec8444445c853a9715224a7ca5d3abf23e54e1e5ed535f90510d3f4a3a363e87c85161173d102bf7ca9c4b84550997a4d962a50925eb525e8387ca335144429a3297c86669d1f28389314b50df26b97c5494a329286b5a8958490583c2d1e4943586b42c465213096a4452137ccd1e9d5f8a79ad0d2422d521829219b89ca430583a3c35afd4ec7)
(k 7 11 0x23d5a4ea5caf29cbf07720223643075797e950a78784be2a8d0a71de2a26e634ba757ef908fc850d12941446a24939088fa249386a3e0e09990a1b1f054a36420de8924e1b075790f11b1f242878b3c445044bc451b218fc3482be54eab))
(br 124
(k 6 8 0x24c97a2225a99a3c2c4988f85b1c53a2a3d92629c8aa3688a4e56ef17e8582167b1153c3c0a38dc05de21677202ef0858da9e1eab)
(k 7 13 0x85a8eb353c3c2be1a4361605f9c8ee45a1f0d08f4f6a6a3a1eb3538852a456c8603070a9c1d1e29d1107522e7287c1e1a10143e0e88a3c10a489d51e3fcbd66f720e13d51d0a48a1e56c45075390712f2350d4295284c444348d8888f9792f51e0e9108d9188d90c3c48e724e527889474ee422128f97ab5ee49c9185ac8c2bc9e86ad0102855396b39918ad93c4429c9ca82b593842cb521a3c1e02ef))))))))
(br 124
(br 94
(br 119
(br 128
(br 96
(k 7 12 0x6196a8718630cea1f56aa323695087508fb4cd362cc3ea6d0a27ccf0418ef6b93b0c246664ce4eff187234a89cc9c7fcb49988735c8d6b0d0cf4ee4e7b893a8dfe10f3391826e4ea32463fe8e2849b9f94b5664e8713626e4ef78888726e27ccf4a89cd54b3a6e6343d66372513e1366f9385aa7cab0fec38789f28ccb0d686a6e4705)
(br 101
(k 7 10 0x8da44b5086a15623dd525a882aa48aae4c7a3a4c4161e868bf8da7c24a1f56a32a1e36285152a4b58691522a7722a975c89b22a137155089b5aa1c2a60a4e4448fb152d5629363c8c8ea720fe8596828c872fe729117ea9928a9a9f3910e24d8f238a8a313b41afc276992ba8e51c86a3b3f49a1d6aff)
(br 81
(k 7 10 0x2ac55c1448dff1518649ed624ec37fc344c9f617323aa8a107d93c742864f0d5a8ab24e1d48527a7d91ae62b111f63ee1a10b413ee5a59c3ee92a0c9d378a8771feb34dc19542875ac6c24ccf8d8b5455fe4e84ec8cab0bf26dfe3fd2a55ce5221941959e9b548559fe774ac679574b13a439fe3fc6567a6d4325)
(k 7 10 0x9d31c284b37b97f1d1237b93a7f89198ef73ec545a83fc5c93723aac55623fd232d45acb41bd9e9192d4e5ff251397f8439fe47155f89325a53e2a5ac8c21e5a8abfc8694d29f552ccb98aac50b1b25a475522442fe7e93aa64a46c3e97e509732309b55c9e2a0f72fe3ab51270ff2d5f9ef2513958893a46b97b91d2e57f154c8994f43ea1af711b439eeb325a2c4f78aae50b11))))
(br 103
(br 92
(k 5 7 0x11546c55499136859684bcae2b1120a23612f2d8ba6eaafd)
(br 80
(k 7 11 0x4348e84dd1e4a8aa7431e1224c43bfcc75a8bf07f4db1e2a9922212e33afdfe4acc3106b517e18537254e884c9413a94c5d114264b2b15224cb0a1d6a4bc92cdd2984c74caa31fe09b32c5eaa061274c7898c784d1c63c4451bfe4a24e8327e1ac1)
(k 7 10 0x11b4448942a0b311114f8854483ed0421e369f5487d2727e9c4378faa34889f2447d60c942229f548fd5889d424a951893dac9f60c34514b58891116afd448912644e8fd4889924487549c427dfa0ff41ad5328992844aa4fd0faa386afc7e89691b23aff5a91346dfb314c84f62e3fd2d92a8c2d4e64ea62fd48886c6c8da1afd5885193f1711746cff5184b0971746d3f250a3419454fc358295)))
(br 123
(br 134
(k 7 11 0x87a4eab1fa1429f6085490f328ee9365cec2fd22428a12e5fa10ea16085fce543088a863b2751b0c142284ef539c833a244994aa12529684dd5666911364a8b32c4914489350ce5fa4b496a7ca290b398887f21c9f0774fa544facc0af6b9ca4e1ee669b6094b28c931428e8a512a6f24d229713b4ce722145aa84918ea1d9717)
(br 92
(k 6 10 0x41509133150166572f8a8a6cac549227721e958851c4b1246aa6f8bb2c8b851cf61e1224288587cf461d565b11115425261464b9554996430a862e4154955522fd)
(br 80
(br 146
(k 7 13 0x13b4bc28ceb4724614a612a49194ac18b89d865cee56930774c98251d1e13290cb3c8756084fb0491bf452c549ca262962a8ea6452e2ec325ea3c2652133471268e8934767624e8f099b9cc3b97e1ed363048ba8e5645d1148843a4ea38ea74518889ecc128cfe09d3d9471d3b826e227b0ea30b053eab06723a9925ecb4995619c4dcbc97b2d0ec7)
(k 6 8 0xcb18711a289932c21d8f115ac745a839cac5ac5d264be22fd095a4dfa18e936584e89b5598f2313a55c9e231522e888cb4463a4448b98ecb8a91712f24d8eb50c791b0dfb55))
(k 7 11 0x13f2f55acc21d4a45d66cb0b322e9165899a75829509f2ac4fa648bb2c4f956b3448a913ebf2cc5f89959d84e217e599c46389d4fa26220b37ea13290b3166737ea7425c6f2993659aac4d897c2596c74884fc8d0545c639567d32c51d0e4facc519664f859a8a9f398914ea558325))))
(br 88
(br 134
(k 7 10 0x11728b11054d14a2a162ecb2d61f646c121245c42c25962cc9b109439094fa55827eca40938bce6364ddfa26f1748d97151554b93e5997225c4b94c28b179ca241bc938b89b99dfe27e469b7e832a7c438654facc49d3e9b60843a4c9f0853283caaa48a1d27170874d9174fc8d9733)
(k 7 10 0xa9214b518e65c140c7a3ad5fa21231e2acb9ea242d5fe10ab58d885658612adfa22e5ae128510942a2aff06f48d3ac19ea543fcc713a32a8c4e50ecb18e65ccd6a25463ad44758e47667557e899256a30fe24d8ecb0fe4b9560b543afd8f558aa84246126583fb2d0f22e618aa9fc674988bc8c97a4d2f2b8a8aaa0b31186142456aa7f8b88522e618c324eab153388ba2a999bc979174bcd6934bcadfab9))
(br 138
(br 80
(k 7 11 0xc710eb50f27b0e61259ca1d8e9913e256a3a1ce6061a3a1d8ecb04d9dc973d887911496564968e8751a744f90e31cb9338a511792c44f61567fa8f251ff0913695c5d462232f17223a6163c8cff6589f26cb931c21d124dbfd327f18e32d2a063a65362d4992e657550c7448aab1c9f4d899276572597892a931749d474dc3f9254387f5ccad4693)
(k 7 11 0x435fa1bc9f2657e27d968921eb9092a6427e4a0a5a0a7e1afd08327e4a31cff9eb2d1206f12d324bd275521f415c98431d9604ea0d4b254c89512552a642ce82a48a0a7e1afd0b318ea59eb2d1214151b2c28e2e28d2f49cac49c3d72710a92ccbf389434bd2b07f98ecb438b3978ff31c9d5fd1c0f3175992345d0f3d8ff31d973d44845c7d51c8d2f24e50d3d9197f0f25e5f89322e7f51cad7311))
(br 78
(k 7 10 0x4c44aa4a5c91730d4549542a317292a6492a2e45cc3429174352524705308bf18486d2c92c15222972530d42fd21a5989121a92a7d2a43444e8f2550b049884fc94b94c88727c10e5927e62851722e4c250a5dfa091a7e0a21c48a7e4a9528410e3ba4e954fc358333)
(k 7 9 0x4c4fb44cbc7ec144c4617e9314ca544a8fb10b314484e67b0d48882a2431ce30d54b2c848aaa46361469121f0d21f056592b7eae4849722a49ca1ea3c24ca28f09958fd1327dc748ea5a7ec5c3ec9b0877dd1d2b92c265ea1)))))))
(br 101
(br 123
(br 134
(k 7 10 0x12f1112b9fa940be3fcae7e87a4c126a13f837cad7e4bbcc1427f4fe661427f95adc25c9b2f89b1dc48ce4549220ee9360c7424d6ef39fa1f170fa509224de528e90f0919bca430460a866f1d8492d43c4d8d7394762e23a4758248cde4aff)
(br 128
(k 6 9 0x29e87a4c42905475525aadc485153f9e64852d22626657155bae4496222863a89b1c07d429fe1e1433b04cae4a79f4ff2d8aa3a04c922772c8faa32864aff)
(br 146
(br 127
(k 5 7 0x28460947509d41f5820933f90f3750c742a4fa53cbf508fd485394b68e26ead98c9ba4cd691)
(k 7 13 0x1e63ce2289304338873aa842fde61fc0e69347542489e6979783acbe2b3718222522095a4e132f10f1725632add43290a5a38a90bf88a95e625b111526b4889b182a52a4fa25e8714f97a4c29f474bcfeb70be499153fbcd42c722a5494722b2f143170bf90942b795897c248886f28e7f89adc5b95537c5d22142908a988cfc485150c2a54bcbc4bafde6b9))
(k 5 7 0x8712a555726f08aa853d948244fea16390f24572b7))))
(br 128
(br 127
(k 7 12 0x30429ec1969d43063a2d699162c10874c9fe5a850bfa383f9f6a7cb6361fc8b2721fe869991890d1c22e8ebf07d55532879dc5426c9928485244c1438609dc8a96760a1d46060d9d0e5b891639531b9082862a6d25a9ca449da46a95fc944996e2444da844dac43ed325894260a4c92a2a8943821e765711b9ca775b25a8ea4a224a143d1d7eb5)
(k 6 9 0x18254c8c4898248d1d54d542c63689a1451e36244c1182a1152bf91c9448d62899235fad48690510a0ee991527d82c6c7dc353e4552122a5aafc24d520fb1b10ab94cc156f0f))
(br 88
(k 7 11 0x938d88520ac125449cac549822452a9b0f2608c10fb455487d21d0a6586c5c2562e47442cf49ec550e2631704e66f3d849f627c9b23a9310a489ae2e8786bfc3fd0e12a8a96b0d9b85aa1c43bee8ebf0a14384be7a7d22aa14f88a916ff09ec55fe4b450c568e9f7d8b527e7fa4c215fe3062e45d3332a7c7fafe1ac7)
(br 138
(k 7 11 0x172b7079ae479a865ec71722dc9f26c9ea5ec750bfc2e61e4f44a9ddfefb21e285ff0d07d928b73fc2aa995bc3d721232de6ebf43c26e4aff10e5fa1a11d30cbcb727e26c7509fc4bd6e2424fc5c48430a1d3e2852179cbd8e09094252b1de72f5f831d4275147889428312118ea1a3a7dfe0574fcbcb70a14fb1c1cc0c3554cae56f0f8988d98e9f0a1438c741818463a864b474fbfc3fd3e5bc3df689)
(k 7 10 0xc725e4bd8e5353f17182988fd4e45926c9c93e5b9399bc24c750bfc2568e1963a12a9f23b2f5b86525e9eade1e255250956090a54d1c2d51252d42872aa8794b8eaddfefb03892a9f8b84ac5c82ade1e55c4883bb062e0ef37849f74b0a184cf5ff0d)))))
(br 125
(br 103
(br 92
(k 7 10 0x126af10563a6c4b5224ad374b6029722e8788525e196425fa5e3612280c848993794c264a46e2a99075a28a917e9d928a3a5f454b50a26d2b2c44bafe2b112a631909455162148a9524bd0a6b4989545445afe1e22c96a148292b8a92590aa60211325a954487b22d7f25256425214488b5fc1522b7)
(br 95
(k 7 10 0x4fe031b1530d12a8084052f1b444ff8e901101a3c6e2a4bc84843aa419612978d93b4722a488978dbfe4a990a5a2a875a9224548b4c94b4548aa2d3a22c98a7a86c3c912370154895a751b3fc48cbd2eb7)
(k 7 11 0xb510e4ba74515530d25a23b4b5a86389ba5f294bc2421cc7a5ad64a24ac78aa644d9254353e3381853e6512a9d3b889a421d67a51e4a9f63b048793d10e4bc363a52c974a8b0a56871eca5a26770c743a972d4356a184a9109438fa971824e83295d30a1d6b1d18f0113a6384aa26b53ba464a13d8ea7443b1e2ab7)))
(br 95
(k 7 11 0x12510f3089f93a8c13e48c144a9431d97882d1c86c764e5bd272a61eb704fc968e87844ced1b13b2524ea37f89f173473fd0f1471431d938b94461e9d5bc549789516a4ac750521e3fe37154cac44ec28d3a63d1e4e26451c9dfe30c45493cb5324552d61d1c1ac5a92b47968256534751bfe3622b0f12d8d9251132d9dbfe2222b0f06f1dd3a2d4d62754113b4792c9d6f01)
(br 92
(k 7 11 0x12f28c9d08dd1d5542a1ab113251c548a9154292145547011154984a50142cb448603251219bc55fe46c49c941272b8da23158babca39474e87fa5c5562b115882c62a4b50aff80b1c92a0a4be5687925414416532b21b0f4e8499130f8a9250ff43d2b2d29f0526e0d653a7895958a3c4d0510a9544c5602b7)
(br 89
(k 7 10 0x2762eaf12f46e1e14660a8e9d182b18ba7c24a993042b93d4fa8d3a10f1b11b90a642b89da3a8cc1808a7a66a3c6d2f22a5193d095969950a8712d456362031588a5d62ff21e7f90a10a8ba7d0f12eff8a89705f428953c9129f21a4a927808a5449bc24a51e03274f89ec7451c05fe22315879dd3ab7)
(k 7 10 0x4988a91d60a4e2e9f2028a89d0be93518b112597a3625602c14f8b10be80a4c80a2a994bbfc5884fc0582c718e12f8ea1eb54990f0d6ff16a21cd6c78090123b2f04986b43cf45a9de3a13d63a1c54a4e8a9de02ff0952d5153bc3d3ab7)))))
(br 128
(br 95
(br 91
(k 7 10 0x2a4235731513a548a910d49e2a9d37a2c9691b2e49d8285503f984d6b98aa644c50d0739fbcd221a4b91943b8e6f3048cfe367b86b4364e6f5486f15c50c74548c2598f398a653b25024a8e994d6874c87b13a4e4ca30a1d4216439a844964e9ca55221049125512b5)
(br 121
(k 6 10 0x11b122495525a92312348c9482a4a99106b563cfc8ea2a455721bcb5868b51432531c4564ab991bdc54aaa4a91d4c8a124490a740d298ce521a3a46a99292543491c756b37)
(br 81
(k 7 11 0x10548ca45a93749d870d048a55862556aff1054564e414939ff154c9554143b8de4ea549bc558626e4c64f2d475152849baa56b1b15227445ae62a264a15ac4451e3633c5c93b237b8cf0328bb8127331a5c2c5c9524dc8e6e46d0d0d685ae41bd864fa748da1acf93927107674ddff25)
(k 7 12 0x12524aa9155548b950c5443542b503fccb1d5a8959344edff558a8b393731c9ba56722535b0c29593ad45492a2a56b1d048ce6ce3584ec9d670517231cb950966276ff4deab158d85c9475ad3a63c9c678cf37863a84b3a3c6c9c89f2cc839389d2e56131e8e17263c9e230b08a96a4e5154dcdcd7232ae939362b71b48d8e16a9b50891275662465355d1b35bfe4a99))))
(br 89
(br 127
(k 7 11 0x1124eadc9908ea5b334ab041552aaf799c75822c4a1bdc5ba233d1ef6b27a7bcce5a8516e46c2b2889848544ade662c52112da1bdc7b9dc2dc87448ef674dd331504aae5462e5324b49b4888acdc5bcf46f26d3a0d769554468b9226ab15089b3848972639e9337bcb50a2149503ec9d3951a42215ee7724e21e6e9b60c94142609dd46182448ea87048c953247525609ddeeb5)
(k 7 9 0x4461628c4ea6420a774c982b54fc3c888304449053ba64b54ed1d3ef713a44896a0a8522a92a0a1bd2a9d4f88288942ccc2161a224994ea7dee287052869ea6f151124e8894284e9dc4e9274dd0a898ad061eb7))
(k 7 11 0x18f1b3cc7b95e46c92a2a99050c96422162af367896a5490c9424aa949e430519f155bcac7b99e28dfe09949b1cff20a4cb3e360f742cb433def2519e7f9ef15888f724229f274ae2acf79a6c12e4dc549967a2225235c145361e2659e2c248d0aa69334f2bc4a94142932cf35c556f13)))
(br 134
(br 95
(br 91
(k 7 9 0x9296a2d69693a441fd43150b544845a253e49c5a916891fd22495e70b044c962249495c24b55086f1cc92a569392e8912b4b9fd22f7079ae53a43c4b912f35484ec944566e95c243d89cca51543ad542cf)
(br 81
(k 7 9 0x26f415c93749cff50c5449539938911422cce441a4a52bce6f0b262888fa25c84a4b3712a4456a92c9d42cf222444fa505115c8c33cc93c4487a3a3abfd424b50926e5c8771bd2ac312d3a84ecde4edff49309274ec9522f7)
(k 7 9 0x13e41ad64f0b0a15a952142b593b3c4964e494b589bdc12229673378589f678912269f7b8296730b058cde16ff058922ff9ba56f733bf443e128a84194b37858a955c97054b0c54c25252ecdd9e524954dd1d2cea794a9bc945281052250c95092ecadeef3)))
(br 89
(br 123
(k 7 10 0x444ce29e6729e9185a2e7f43c07f429334ba45fa0ea48c25252122464b4351848a1d82ff12d163453e96a8b81c4c3434adfa1f4848fab151849d2532c4416b2949686ff60a7c8e88b9fd221f53e50e1e1fe910fa9f43d121129f54e562727f11653460942a4ce4ff0f112414973fa469eb7)
(k 7 13 0x1fa51a222c428ab199c444391542d2a8986144562fd11158a8c4e962c14fc5c1629f519830f09745d622669ba2eb17e86527d8249c8a96285cdd46ff14f48845d3e87a862a1fe9127c87c55121ff1d22e9f0a18ac3d3ab7))
(k 7 12 0xa30af8b858a5dfe67bf467bcc266fd8b84bbf59e046bf62eaf2dd2210967ade1f1322e7b88da22455fb1722a7ebfc7ebdc163177eb3eaa8788babcf71ee4966ecf79a6c126fd3cdee1fa2c515518b17984abccfd49c5d5e035c5e669d143153dd6e16311042a5e6e1529310a9b7bbcc214a93badd9f2b)))
(br 92
(br 126
(k 7 9 0x1172dc0f6b18b85566ebf8592518e2652f3123498c142c4614b8428c27b4d9335567a0c9290baa90b5b892c2d7e06f90d543f8b75fc95ee16ea3c941868eb883bd1e63050c2495173789b2fc774cd559e91)
(k 7 10 0x87adc43d328d96e28cb733d534516e12f2f2156267c245b92f31c4862eaf21293afe160bf519d45b8ab48cb784a45ee24410711a2a128509d4190948a64485092fd22b767c9467867a0d0f4c891afcf751837acc4c94fa69dd6f15))
(br 91
(k 6 9 0x10f50c549b90f8aa24225420e22cd23250e6a194bdc548951f53216a7348892aa4b550b3c245162d52a27c910c24ca3a48ace4a16a3f60a2464a8916a9598823a6343ad5429d)
(k 7 11 0xcf3dd1b1624949bd5467cc51216267cc48599e2cdef2538897c54116c74fbdc63c2d42fd137858a124b297b83dd2b252853a244950ca7d13aa167a8c33e36222cf1eefd14742cf725f154fb1d424144e463ad463c1463bf68eb125e0cb3731dfb0b2224dc4ed1dfacf98897c542cd3a63c2ca3891918c714b59a753ef71ee4268e51e364eb3e4a99))))))))
(br 134
(br 82
(br 123
(k 7 10 0x13d26d1908394c3c4652953bcc8b8a15b9e72b083538aba32a726d0a45d278892549c233334953e6113b50d3f2950bbc494b9478799cd4e41892a3b3b3ce220614fcec5b85b42ca74fca44e6562d4a794bcd42bf2560c25067f2b4393b05f98e6e48ca448a3a877f91d26c8e893379397f9de8710e37a9e2e09b8ba1c1be1ea712b2d50653afde6cb)
(br 83
(k 7 13 0x3cc24539474ab9e8fb82cfc9d9732702235f9c8de4e53e9fcf5f625621c95102714fe7a6f10e21cc226d194291394843994204de9f9c67a9f65c5c8984ace2cb8293b20a8bd5c42bcc8bbec91a2e79b2e7b0f0872ae4fc150a20a55e275510b0f94893a1f3b10f8bd5c0ca9f91c467aef093a7e7621f3b1972349d0e2850f79877a7e87dbc9fa6f5d1433949e524e441c9e16bf)
(k 7 14 0x3fcc72e41c62e21c9f7f84da7b173fd8ecb0f35c841ae57e9d0ef1fe2668777871272651262ae9c95ce210e9c95ccb3d0614a84d984e210e6132cce2e9f1de4988524d334fb1d964a51113e27b0943b2d7eb1063a4e9bce49bbcd7f0b)))
(br 74
(br 103
(k 7 12 0xbf23aa72e4539fe2e91a4f902730815f96e474732054f390c3378bf29cba46aa42049f0ba9aa0a8dc068a8e853c042045a98735a2a7dde0eeb726d72852369589b7d89bbee3a0ee1e67754cacfb22e8d86179a6d72931062fcf64f83d90ebf7f83b9062c9e6b94986b1133ea2eb916a92afc0ee630ee7b4289ecdc859cbed6ea1)
(br 88
(k 7 12 0x8badc9ca2ea70ff29d0b9cafc32a7a87a4e2ddf60df173dc539ee46e2e9f08227c94a2f0f8c8cab716e4f90eff59899a1c43b0c61a9c2d68a84a3627a91aba7dde8524c4389f12979a9e1e24687778877f81bc61999269f10e21d3e4153d37a9e2e053a04fe5fbcc2fe5243bfc3bcff43c5deecb)
(br 91
(k 7 12 0x42acc598879fefb1f68f50c044065a3dd01508b91ee3fd253ee02b3429fc3b91d3cca90633b846d222a98d1e43c9d421fc1bcaa3eacc1be56879e6b942a7482a2e5f837a0294c9c2032728903493b83ccee5d15357e025489193a1d4242d290ca8cbdc245033d14d41461903179e92743e52fb05d21cd621c914760b0142a9c3e88790930d1f2b5c88bc3c7fccd0113749cbe208aa43e1243d2b5cca5f693)
(k 7 12 0x1de2e214777797e9d19693085284c249884984a15f93b77bdc8b9ee9392745cba4d465c8c9313b32c938e9225d828b597426e5b230b6398732ecedde2ae85a768cacc9b1de7ba468b936799dc931294d837a6e2ecb40a9c4f90f404f75c89f14210f3749cef0113e50bddde1bca11dc9306f3b926f72529e8938bbec14d190fa9ca473d9685b0de8086f20522539dbbd4ec3))))
(br 90
(br 88
(k 6 9 0xcf3e8812446789b779f6220fb489647d4987d07dc253e6542a9c42e6e4ddfe122652167b9f622bf1363e89b7f89b7798e3dd7e3dc499e70f21e37c5d4ecb)
(br 103
(k 6 10 0x13e3b96e1dd024ae23130692cc142de267ba845588f12d40a9c9d2569382847aac937bae44089491a695188d24e2ca053e1e6730d3274e83da4e8b0ff9486580a1d42bf)
(k 7 11 0x3bc8ba4e77a7cb71de5cc142e60a9d0b7509720d250add7e16ea332cb94985bc4c508a15bafd0553ca459891274f3041c9d4e9f5fc2c77905538c7142ef61882a9d3e10587a9d6e142a7091538469dc734e89121d42b75fc042028f5c8871dc80a3d660c29491180a152753850bbd8624e50afd6e12712732ceddea710a19622b30a6abf278889d18676bf12630a853ef7)))
(br 78
(br 95
(k 7 12 0x1110939ee8d92a0a4d453c14b2030cedee859f6550e6911f645873539a4ca9f2021e6809cc4152953a17279684d54e42e4b278890f1f70123a80c9542b71e64faba92a0a474f3399254d465444a15490f4744963b1112543a864ecf)
(br 92
(k 6 10 0x29c53a8c2a54e3cd8f050429bd4ef72be8b8857b842c4c9aa8cafbde024d4899ee85878a779842d3c939dc4b6bf2b3cd0f82adc8892512ba091a857b895adc1de1f2d21e7992741a4e0acf)
(br 89
(k 6 8 0x2148b9fec708e922c7588771fdeeab105939ee3dd6b3fce220aa706951c5cf732a7c938712863a21457e2e654f8afc9cff24e95bdd05809052a47d8d22c4f73ea161eb7)
(k 7 10 0xcf21e33d0f89946b71ee4158e21f05222f7559130caf70d2194bb054f844d0b0f3dc96c156e14682b0ccf226518911232782addf6a719e1ee92c055607d42c3c7b86982c048791120a6980b0ccf06589865465ee2446982a7d4e147013dc48d0e445eec333d42ef))))
(k 5 9 0x858a12ac7797e9f7b8b9679620c7588b196acc96afc559262ac779372d67ae43dd1758b2e0a8d)))))
(br 126
(br 119
(k 7 10 0x30cab27c658a58c92a2ac8cb0d427511965ac44ab3c32cc32adee32d6214e7d2e4956793c5f94e32d2a5088bb0c4ab3d06196f7142a72c44396253b0e5616a52c6465a54948ab14b297ba853e612324a972508b925445d1b4854aa11865594b3d53845d972b30cab2324a909494950c28ca95429f7b84952a44d734703ec656a5c89f4ad559e73)
(k 7 11 0x1dca129cb1079a9429c6191a7c4c8993ce56b750a22f711b3b92f88b3c2dc4ed1d9e33e2228e4fc2c099639d4614f89d5bbdd4242c55a9c4ad6e55bdc8ba8e9a81dd22b588b3d73130a16384754b197f824a89a7cf36384a463cf53ea18ba954e08f9da2e475ff2509bc75fe29cbf79c65ee1ee8b9fe1024fc5c40bdcff4ac6562cb))
(br 130
(br 128
(br 101
(k 3 4 0x63ac448dde3cdee8d)
(br 150
(k 7 12 0x8f3ec7db1ccf13a1dd2a1953d4ad4f428c324f4f6392b24e10b4f8da559e11e950ee9d05ba3e9e8587a9c27a855ba1eb307dc6d9e234b58789d1ac4ea9c172994753ab7091a8f1b4953a6993afc29c53aacc387863c942ad4e5cd0e46ef)
(k 7 11 0x264899f647a756eb9145a6a7a2dc9f33e3a039c9cfba285d5c8fb8eadd3aa713d1669d5384752a50c8f4ea9dee27c24e7ba3556b914d4a88f3ed3aa724eb37784756a1ee8f2ccfb4ea7cb15fcec63847adccf959f64746789fa4f1d47a554e93)))
(br 92
(k 6 10 0x2dc9333c24d9e21ea72aeef24c24c8f7bb2d4b3d0a533dde33df72d0ef7b896bbcfb67a342de264ed2d4ad0f042cf61e29e56c333dde30cb725a49b3df69d)
(br 140
(k 6 10 0x126b727e4e8ba9c4ab3c4e89ea9cf71864fa750aef2fc2c58e31dde0c74fa9e2e12b4751ea50c752c5c998a998ea597bcdeecb)
(k 7 12 0x53b2c33cee157a2a12a709d23d4ec311353b3c4eac50a2468bac596ef1de127275b89c865ce68a2dd3aa78b88ea4d2d67bec16e5fa745289f30c4eade4e27455c9d9fa962ea7037a14934ab3df633c27c6d15663cb54ea518629c949bd3e2154a9d1864a53e9684fa15ee4b59e25a9f4ea55de17e23b2f47bdd9725))))
(br 90
(br 146
(br 128
(k 7 10 0xa723a43b1c4a8fb26cb332d46ff14e2553a0eaa1618a755bbc08777a854642c8d14f1d4ab3c48c7d274ea2e43a9f4599368d166779369d888b332e3af713a8e94748d0b968a2936221b431ceb1d50835942995b91d11b2d4448ea859ebf)
(br 103
(k 7 10 0x1b49d3aa9c50845d473aa9c538c751d3e2756ea18989316450d2c854abec223133e88d2152a13223d3f4d2227fd9443a7431e8e31e227f9d542ef0d24244ebfc1f49da3c4cee0774eae4518634e9f622264874e49127c0ee459a53b1d14711f11a59d542bf)
(k 7 10 0x1fe5bbec2dcc77d8a15f85bbec89bbe669d089a7dde44cbf94a9c16e24e639d53ea15fc2c29450a64252a14f96f135f81d4614fa3cc72ac2862e2449f88a75de444612e48d0873fcea8b9f4639fe3ec7596f7)))
(br 142
(br 128
(k 7 11 0x31c4dd26ff1139bb3c28479a56b2588b16388f2569f7b9274dd2b26efb26e4467f1367a9c4f89f07799a6ef77facc23dee7fb2c4f96e23d9e274b711e8db3cee2659619e774a8939477f94e9f13ab712747b3d42bf)
(k 7 10 0x1eecb0c7275ee2759ea114e498bf588bf6785f96ea711e932526393a5fb3d42fb16e6396616e954e96245d4e25e274ff31e96a1678a122227cb73cd42f71111dcfa3fc3aa7542cf5f8c729cb118e7f8b14abdd9719))
(br 128
(br 95
(k 7 10 0x4f185271cc88a3643d0b44436c6e4e33cf3444588b1b3c6ce74523613e7b1de1e2c58e0ee490ee2b11e67938cf2dcff3cc7fc445899e29cb72c4cf93c6ce69114b49d323fd2349d0f42c39c451b3a91ab9)
(k 7 10 0x59996ff236ef33c33f2619e919cc3c0fab733d4e2accf778cf5cc9c3bccf3e9723fd0f278679fe7d9c8599045b8a1679f47794eb993a8c10f35a14a186bb3c9e8a4fd0f49cc748888a36cf10b0f3fc63a1e4459e7fd9cfa31d96b11864f90e156156655147d43c45de1fea1216b9678cb1dd4f26c7fc650b2c58f4b))
(k 7 10 0x27d4f1710a94c3d0b22e5fb3c43e5245d1b67a16aaa846394e5f843d269522287a4ebf67ae407fd562e8d92b2fe22a117eb967bbc5f8bfad8d6588cb4991749d4e31cef998f3858a72e48d9fe11e51d2e56ef1e6ae8411fe7d2e4c246cf33990f93afd9f19))))
(k 7 11 0x18f3d53894c953d7ba84286529982651730e8aaea85ef1914e7b831d3ea75085f8a18ba9c7f97e3fd1e31c8f2fcff3e8c723cbf3fd42f79288bbfcc70ff31e2eb10a18ba9c7f98e5f94e132ff4788f10ec729d42f78cb2c4f93a22f192dcc758847a7cb731d422c57e1294fc9c9e916143294fc3c2848ca565212650ce55721ecb9ec5d4efb))))))
(br 57
(br 165
(br 94
(k 7 12 0x45c27e12f71864f9666399f0104963aa19490544445cb394a22a12b5ee638792249bc259efb0598ff50c247fa1dee3fc80880a3ab58fa4d8ecb28e4f895222898f826ccba3a8509097c264b051555095b117b894a7c4fa6c84ab59e48c5ac4602ef)
(br 103
(br 119
(k 7 10 0x2d4ad1d463a3414f254497280892d0505569a44a95a13e56c250146901494652d44fa02954c8ad829dc274fa44840ad57221e021d44f9361d51e4520a4d52f3ecc37b97e9d17223cfb30d8e7fc855b11)
(k 7 9 0x23f1710556b1d1111347d3ebf14e12a672e48e9728ca22ad8b9552234712b1d20a88ae48e84548622ad63bec569624754e29c569135fcd53e24c3ce3a47d269502551eb54cae447d622d53588ab58f01))
(br 121
(k 6 8 0x2dc4094aa709f53824e569ba9d8f011624f8a563895a7e022347ba9488ac61abf1ee4645a8fab1638b15f8bf18eb145d4ecb)
(k 7 11 0x10709f5385cc45ee3dd5aef0f75f91943449b1d960ad5593f1f77bfc4a93e639070c780c2d4e4456613f0d5f88bbdc8cb1c21d2a63bfd96b11118688ca1b115f90520b2b5cadc44488b1e3e7b8142752663a9515a1dcad8ea22c723ef780815a9f29e2ef711f45d4ec77d887095aba0a414a1294ad88a9caa92a5c8a544542414228814ec455af70873dd3a1e55a5ac05dec3))))
(br 174
(br 94
(k 7 11 0xc7049a84ad252954fbdc8891284b3c0b17f859225271f63879a84ad0ad7fc95eecb1fe599564ac28f29445424aa7c22622ad7b894a7c9b212ad67bbc0d244ab4cb6391f44465bcdee3ddde2529f26c4493584ab59f01)
(br 103
(k 7 11 0x1052c486a32a5147949198ea543a9624748ea4d2b01063c7d6231e224648b93b63c748996290a1a26c8f2258f117dab45291147cfb8b8b5234484f779a961a132b5294204a588ab58e18620279c7d1a77202934aae447d2a4451f4f894c7c5a94b1186afc2b49512a9914a569a676404b916a27d2a9912b2915aa58f85ca4489264a50892789f5fab622ef)
(br 88
(k 7 10 0x10545c24d8e21679c7d2b010934a845e331f5393e47d1163ab4404ad88acc948ea79856a7c828eab311a44b1e22bf1198b84a44ac663ea723ebf2128ca2ec779856aaac74345295a5652918e4de2f1d4ac65fecb)
(k 7 11 0x2e4ef1663dd5a3bcbf1197bb2d4aff1ee5c8f75f91180adc639ee18f0b4047d98e222fb4fbdd5a31d0115a80bdd7227cad1ef017787525647d177d850b1e0e24b05285dea508cc5d4a4663a0ea6546452a8652465293be0a4a4498ee50c05329553b0c2954e23ea57b8528a586bdc0a58ca9d3f1f5f863bdc4663ea7658285329504aa9d3ebf08fa229aab53e0a153a652af712a142a74cb1e02f3))))
(br 183
(br 94
(k 7 14 0x94bfc84bdc0a4a8f1794a22a112b84ab5ee6391744497a6f0967bec9291f63895a4c92a56877bb2c27e3e27c4aa6c84ab59e10e914ac2469b88ab45689b21a9528e88a8652254ad4ae129f7bbbc284956389b26b3767911778fb26a91b0c8ec9448e4a9ac25ef01)
(br 119
(k 6 10 0x224b91eead3fc27a94a9cf78ba0a28421cca8294aa709dc7d237bab622c3046cf456bdc46932950b540d24ee186a720c5cd1c9f122808bf4fad4a511ea19132fe3630d4191ab622cf)
(br 134
(k 7 9 0xc32dccf16e2fd3e102cf11f7bb0d5a16e67afc53a056b110f75f8b93dd862cc88afd6e2b59e8d0ff33d7e3dcff222cf56a5619e539973d1064d94e29d96f70a788a121ae52bf79a9419f0956879b2c33e32ad528bf18ecb5a84fa0279ca49312979b2d2ab1)
(br 99
(k 6 9 0x44479962bf0bf254a18e8b120aab14e47b0d5b07082a2241e2ea76193b17256c459efb1173fd6225449a95e6cb0fb30e22588a1143290449d67f1126465ac56a2843b942992c52b01)
(k 7 10 0x4451914ecb11f3ed4ead0c35396e3ed9eb9083a4d4e5f8a7162bf7985094e4a60b076187db3c3eccb58824475a4bed86a78ba543ce6a6790930c79a9dee3dc4a88cc455a3dd43177d829e3ef31116791147e03355fa7c588b17f9074056eb3)))))
(br 171
(br 128
(k 6 9 0x639631f13ef71865ea3e30ddf1111f63c2c7b858a54142a74aa7e3e2544ab1c958b58fa7d7ef30bf8f88f8bf94a3427d6a4aac61a11d2c63e95162ad639117784aab57acf)
(br 119
(k 6 9 0x17a952fc95c16529d09511195c1586a7092a2eab22e4aa7d7a14f1717256c4586f712a4d4ff1325cc46aa27a4ac7c4ac5e8e0bf97c455acf)
(k 7 11 0x14e5f858afde641d8647d3f2b21620eb17facc5c85cb3df62c597170f32c57e0b156bfc4ac7fc7d5ac3838c315a8eb3df63dc7bbcc799feb165b1c7b8f77f8cf7daf427dee3de228585897e9f1ee58ab5fe23e9f17a4256229cb988ab59e33c67a5452bdc8fb2c12af733d1a255624252952afde70d)))
(br 141
(k 7 11 0x20e7f99e4f87fac483a02b7598889e71f41e1a33d7a19efb8b880af48bb3dde7f0bf868bf4f880add66778b11054f9dea7137868a777b3d5a27cef5285f94ef320245d1f53b0c808a749a3e65ac4868569dca777a2ecf4a8b73bc77b3d7a4f)
(br 168
(br 123
(k 6 10 0xc71964056735204949730d1494663a5893588a0aad13e232cb639292571986850b0ccf77a9432dfe27c7da4d9e20e771f693285869503fe4acb21a50bbc59882a553efb9492347602bd)
(br 99
(k 6 9 0x5897a891de9919e79ae42d477c345599ead448f314a56b3d73111e630e3e2949514aad67c645296a9790d5897e8292b1f69f08fc5d96838cf7dc752b2912a2d4958e844d32b58889544d7b01)
(k 7 12 0x2267db3c5f8f353c7cff41c79cac41d6e7facc67af42b488c04f36781dd724dd7ecf0ad4059e2fcb179a9e3e32c8f99ebf7fa0f0d0b14f99e2554e2f453a16b72c566162a76584ab3d73170a527dfe4044aa2282a9d86415174057a2650517e89a0a69132829dc8697280897afd5b110954f92f4daf59eef)))
(br 162
(br 123
(k 7 12 0x31c67bbc814d4889730d0639deab27d4e7d8ef27d86ad08186895c04ad2fd3e2c4b759888b3c828ad88b0dde9d172284b9948ef4348f996818ca945c9328088ba35052865233cc3414a9c7632951de7d8ef3ee52bd)
(br 189
(br 99
(br 33
(k 7 11 0x2c51f172cf1670b0ad4491f5cc448f8ad2559f1924a5297a4ac8cc74f34aca4588f34ac048f99e2e6161e65e95a8919eb988a32494bd2944f9e68ea54509d6522c479a56023123e678b9858b988856b3e324ad1d3ce522c479a56026d)
(k 7 10 0x11f33c83c2c2b5125cc444159f190b9528b133d2b291623cd2b011628f8b96790785852ae4998891f12acf8c9252f4a519e58a56522c479a56021923e22682ae59e41e161e656a2467ae62211d4ab3e324153d494bd142a516267a56522c479a560231))
(k 7 9 0x5ba4d0b11f8ca52a712983a1ab11177d85fbccad8688327c88ab5decf20e4359e77c049d2164654e41d0d5891715b0d13e53bbd9e33cbf3bc958090b29c86a52b122e2b61a27ca777b3c6797e7792b011891f42ca720e86ac48ba1a2b5decf19e5f9de3cd2b012489f3bc619623bd9ead13e33ddea50a7799623bd1767a547f9de67af48667))
(br 99
(k 7 10 0xb147ccf20f0b0ad448a55cc448f88ea559f1924a5297a4ad1d3cd2b2916233cf34ac048f99e2e5078583a95a8915a52ae62247ccf8c9252f450a94a3a564663a79a56522c495808c458a3e678b32e6161e667ae62208956b3e324ac50a331d3ce5244479a56026d)
(k 7 11 0xb147d0b33c434ef45d1245d731123e3bd9f191de3aa5620e8ba563a4f9e72923e83888c359e445df0127a8f8b38599e43453bbd178888b9decf23b1f8c90745c4aa5614275a3bbe520f353c7d0733cef809fc67))))
(br 123
(k 0 0 0x0)
(br 99
(k 7 10 0x1dec31963cd4f291871f065ad512197094c52a28e8fc448fc255a12b2986ac483c2c4aa2612a9f474ad7d88888f8292aad77b3c3a9625e89a9d489a64bd067a254e5fac56a0992f4b191a3acf3cd2b01)
(k 7 12 0x33c33cf353c7cff41c14ec38397e5b93f2b1624bd075b91f7facc3ed9ebd04aae4ad2fd9e0ee5697ecf0bf5284aca50958a9e3e23ebf7f8b142e0f0d085acd6e274b1162b34f8f312a86ac4c34154e09541a8eb967c5c30cfe30e3e20ac353a022544ca0a5ea235509e254b933d1c4161229d4788ab42fc9591c059eef))))))))))
(br 48
(br 165
(br 94
(br 128
(k 5 9 0x1662cc4d966ab3f8ad26cb34fbdc9a96aef13656b3c136b56595a474875090b4752ac7)
(k 7 13 0x2dc435ee9f01f6f74fca4cf928295ee9f8684d61a9f13e86ca444d9e274ff4fcc52a2529d07527e5255622f750bbc47dde7b8869df2947c86aaa95a3af78ba16b30ff12b94a1dde0ff4d9fc2863a877b88923f310ea418ff2863b2963933147779fe4962f291fe284950d2898bc7d3ecb21aa4885b1ccf9892541c9ac34588928eeab7bbbc0cb1d4774abfe3e8590d7ba7c7db3e12ad))
(br 119
(k 7 9 0x31e3225652cb13e3dd5aab09f4e832ce24aa7c8cab562ff16294882ab4d22544aa644a95b053b8a53fc52ca542414a50f75a94aa108f53841a7dee20d3aad88b0c7f9622565224a892e482a4aad404d2203233fc8bcd427d2b2915b053b8b513b194044bd356391f7fab622cf)
(br 99
(k 7 13 0x2168fa3485a648f996b12167d9971d197051177d8cb4ac32cbf52bce1b290cb5a83cdee8f99eb50c333e9a8ea55321069524c22e874ab2d6232e0a23a79a84475fe29c9379b2d4b191964d479ad5122d465a954213e79ad4958a72fde6a58685894abf14a29d62cb082a9d864c59efb56c444f850afd320958ea22256531f618932e44994eb52b59f01)
(k 7 10 0x83a4c5cadcc31964657ef3053ca63e7b87983bafd9f019aa7c23e815c84f92953b0c9489d50972b70959495a24c814a572cf7d8a72c48c9e60ad52c7dfe9f65c5c0a353c5c7da3ef7618a509f65a9c65bdc588f752afde6162bf10b3dd563dd4a58ab4a48774a82c62f1f65a7dff0d01f5557dc456eb3))))
(br 183
(br 94
(k 7 11 0xb7092ca50d7ba7c4963a84a16254871097bc35feb31094a5420f750a1e5630c4db3d061629b224a11053fe6241652951474ae52f74fbbc928aac5d060f749c143bd0f17959e61fe8b8ef82ca44453163c7d3ecb21a448efa4885b1ccf988cf1ee3bcfb82a7c8992a58a0a7f84ab47799e3493248d2a33d0720e8723a95ac82253e85b1c9ab3e2648c67ca459c75ef01)
(br 119
(k 7 9 0x10e951094fab44f91156aac47d3e12a9f2228cab562ff131404a191877252a18b9354a4ff8f8a109acee3e91a56ad88b0c204759a8892b445dee779d88c96a8306552a3244a7c91c04a0852d251b9aab622cf)
(br 99
(br 132
(br 63
(k 6 7 0xbf08d9a8cb82ab45c91f2855aa511d4a5423fcc38f882ac596951665f9254d4b1568a11871f105262ff58b2d2a1ff1f444932854b5d)
(k 7 10 0x2843a962ad1073ed1f619629508f8f88f509263cd96a51661d4b14155a1f68fb0cb14a88299efb2e48fafc79b2d4a2849aa0aad1073ed1f618cb58a545f895bdd1f65a949f631421d4b14155a1f6c32c52a19efb2fc79b2d4a2cc3a96282ab441cfb619629523a4f9e627c8f56a94b757))
(br 171
(k 7 11 0x47465c148385fbce1b2915a32e0a6785889f1bd4acb79c648f99e2c4f35fc442fd325b91f6199f0123a32c67ae60a16e67bee2241c2fde70d94925162950f333d0233cf34c8cb58ad44a95a33d730525619efb8e9e6a58c8b723ec333e025b)
(br 159
(k 7 12 0x13519f25414559864459e58a0aad1264754265a54508cb8c8ad88a944d6168ea0a2fcb932c3aa8505948cf416323eccb88a029d23a82879c3482beccb949058c867ab453a945894abf32e2227c992dccf8096c65929508ab30ccf2c5055693b23b4947ccb4a8bf2e49ea8456c645390d5094914f1956c454a7f)
(k 6 10 0x2c433d5b3523e7dc75051057d8f386ca467a0a79c64589135292b47df711098c156208752c65e6cb0acc7e3a4d62301))))
(br 89
(k 3 4 0x2845095a32d3eff)
(k 7 10 0x50997073dcbf05bbdd07499970511f5fbcc65861a9ccf569291e7195c84759e33e52fb08758b2d2b170bf79821dfecb12aa71e6bf588294958ba9c45d4ef7618f34043b87788ab59f0d026b1189a9d9e11f1d4444ade6a77b882bdc88b3c446362951156894add43177d88fbcc88911808f38fcd42942963ef77985a94b1167892a6b1f4cdff0d5f852c348c895232434a19ea95e71708bc36528fbfd969f)))))
(br 94
(k 7 9 0xf71123dccf84ab47b8f75b8f76399efb12947dfe13e89c7c8495ab163892c243fe4b297bb2c448b133e6224af712556b3e1213e8913e63a544ac9f7ba8652ef1de679ee948cf3bcf71de6796f3719e7bca4ca23e59bdcef5589ac4c4d95a26f1d4a542f725279a168ea558f01)
(br 82
(k 7 11 0x3ecef0efa4ab40ca9f3cd2b284b30d17e77a1a24ccb4a8c309bc357ef3508c30bf86bcd732910747c79bde5613ecb8b90709dc7d862b59efb07bc95fe79b2d8e44465c14ff33dde29c3dd3eff33c94bce1b09063bcd7e3cd5a18ebf08b56bbc22e1a2da9e2230c5fbcd4213e8b99efb499171eeff045c7d4e5f853c7c9ec5d3e4ad3763bcd9719)
(br 90
(k 7 14 0xef8d98e86c46926920a8096e3bc434ef31e22ad4059e89067cc57e19f31778b33bc8e8b32fe22c780a642cc1ef1d4451e8d9fe9f3a8933dccf19e79a9cb332d0231cb319eef4c9171fe88bbc31e3ebf0ff4ab2d63190ea22e63adcc333df60d29f31d7e2559659ca4798c740463bdd8641423d8e77a659eb9)
(br 74
(k 7 11 0x65a7c476922e5262172947542b70fb0f747d8f018e88fbbc63973019a847d32a70ea53942ef132b994b0c8e84c91f80cd44fca51d3b863973013ed26cf21216e3249818f1d8cbfd96b11de5c85cbed260ff8cac59705)
(k 6 10 0x3bd4631cb37b97f011018e8809097b99e6588d545f9de2ce025ccd45b8bf67c94778cb92a325cc143bd467b8c71ee5fa7de63dd5508d77cd58618f1d0ef31ceb111df3567865927194d562ad)))))))
(br 165
(br 39
(br 94
(k 7 10 0xc71114fa3af704db3d06ef2164351d7bacc8b849b1c2262e9f8f84965295284f37bb2c77844c44112cb8ba7c44512c78f8fb1494950d3fc25ee30c26d8efb67ab42cc8723a949fdee2ac87778ad6784fbec50b0c991424a93244ad58f01)
(br 103
(k 7 10 0x10518f1104cae52a44d3709353911568b929c935ac7d8f0123e4fafc4a4b94a846502ad12656ae62e29c23f598ea0a1069f26e22ad63bec29d124a8774450647c12b298fc8d1180882cb4829dc465631f1063d9461f4814dc455aef)
(br 88
(k 7 10 0x2fcad1df3b0bf85856bbdff1f08131df6225de17e4654ea517e77ad61a3bcc7809173dcbf27c86a9c4f94ec756c4418e958089f21aa756a4c839177b9de2b48ca558e102f745c49a6e8bb1de6434ef31c49ab431d2643a5415b178fa7dfecb)
(k 7 11 0x3dd5aef08ca4d963a95a3bd5632d3eff04f89963c054e294539ee9f5f81f58e9329c53a7d96f304756686afe162e44453ebf222b37b8a52169553adc126c78f9ee2954e22e5cadc31d4256bdc8f851a52958ba9df63dc12a56c75118fb1e022b5010ad518ad8292b0d2ad88a9ddec3))))
(br 51
(br 94
(k 6 9 0x9f23ec719ead16e21c9f7bacc11f5247fca56a9363886ca4ff1294992944c7d3ecb0ff4f89b21a9f7b85a92b312530d5888730e022b59eef)
(k 7 14 0x17212a56a4c7541c4fa527bc64ef52bfc4054e29c9f65853a1a9f2957ef3027e22f77d89f2cc46c357eb72023ddf6538f714a82a9ddec318e31d5a598c74347fc7c63c457e47c4d8c756c45de3bc77ca48cb1c434c75fbcc21d2a7798e47d3eff65ac42527f8935ca5642056a4d72fb8b9174a50122280ab42b51e4a50553926b9638ff252a72523ba54b911147972638a37fab5decf))
(br 81
(k 7 11 0x6196e19ebf32d3e5987dadccf5e91f41c94bfe1a17259adc59894ac5969f252a733e2e404b129c8b8ad5eb3ddf6f16e5f9de8f90d2fc5b97b0785a021968fbbc45d5a65a7cb7588b721a77b0d4e10e53bbd9f3f)
(br 54
(br 99
(br 21
(k 7 10 0x13d2244d51225532b110b5095a3bcfb448cf5cc4479a3e294ad67c64508a11872b778b12957e3cd732909b284995e8cf30cb14ac043a8cf92a0a4d50556849a84ad5e91d13258cc482c6447e3a5cca52a12665c654af7)
(k 6 10 0x1130b12a82ac41d4a58fa1667c442e4ad67c643cd7e33df677ca423ec34a8a15ec049aa4a82888cd50556849a84ad5e91d13258cc48ea0b190fb8e973294a85cca43cd9649c654af7))
(br 123
(k 7 11 0x27c67bbc5bacc19688ac66a32c55bbe0aad1962853e33c5c95b1177a94478b1869fe5c87724c5b986a194a5427d4224b09568ab80af42fd3e778b759888cd48c8ef84c155a12958c348f2e52a1971727c658ad88bbd4a2cccb13ea109f84ab455c057a2b0b332d12509720cf589133be23350ab77c155a32c9f0b92868e95bbd4a4341dd326519e8f11a61ae52a1deab3fc50ca57a43)
(br 15
(k 7 12 0x24c8397f0b17f01077997174f8ff5f96eb12167992982a9c1f6934a93e4454714f017797acf1de4f97e5b9262ce163be0211777a7c3bdfebf2dd6247c5ca53173bd4e45c53bbd9f571019a8cf928cb8284f94eb119e53c155a13f170a7a3bbd4a24d01186a70cb7fac4cf4a8b73bccf4057b6f)
(k 7 11 0x2de0e5fc2d010cb77865c5d3e5f96eb1101434b9859e682a9c5f85cc5df629e025e8539565cd554720a5ea22ad23e91c05decf10c3bd3e5f96e32d2641e163be021de9f2fcb7588f31df05538bd111aa91f4968e80bbd9f57))))
(br 60
(br 99
(k 6 11 0x186f71decf4f45ea2456a0ab11622f4ff8f907858fb3bd9f211725e8b9528c356c448291d4a8a733cb11969352c64509725e853cc4b94752a3bcfb2e435a854b2912b01)
(br 33
(k 7 10 0x9f2cc5899eef1626790553ab46593e33ddea51e66196e3ccc35384f9dc5ca4d9e9513e5b8b17799ebd13e33dde2dd6641465a23355689f0814d622ef52859a6467c0432e0a2063b19061a9cee498a550997294a8ad1de65ca57af7)
(k 7 10 0x27cef16eb309f5889f1dd9e2054ead0a7778a14fa944a59e29ca4b3cee4989914ea55099695065c5d3e5b9de2b59ebd55c4f9de2dd6619688cd43ee2305568cb27c4d622ef5289923b0120a8ec64498a550997294a90d2b465ca57af7)))
(br 99
(k 0 0 0x0)
(br 15
(k 6 10 0x9f1622ac9f29d9eef16eb30c333e6a588b327c58bbe0aad094bed194f8a70d2cf77a9447cf77d8ef8b89332e0a14e7bb2c86afde6196b17f99e950ff43865c5ca3bbc435def74f8b35b89bab59ebd)
(br 33
(k 7 11 0x9f2fcb713e9320e5fc2c77c0422eef4f8ff5f96eb11e63be0aa722e5e8bd2fc9529c9bab4b977b3c5f93e13ecb14e6792ab98b853adc4aac61a59865a7cb733d7a2f4c34044fac42ae0aa7232889298f8952e62ecf77d5c5c829cb15aa061a173171630d4a90d4f888ac4b759888aac5094e5cb0c2b4ee2e622cf7790d157010ef558ff86c24285de65ca57af7)
(k 7 14 0x27cbf2dc9342c77c0412a56af4cb77856997174f8ff5f96eb123e47c65a7e2e77a9c5e87715b11136bd77b3c5b97e7789f30e3e16f072fe1680832e2e9f2fcb758880a1a5cc2d055383ba549f2f43b90e53bbd9f3f55cf7)))))))))
(br 94
(k 7 9 0x9f0f71eec750bec4a84db3d06ef16218e9f4488fa7e5214244a4cf37bb2c7789f112c78f8894446393e494ff097b90913649bed9ead1ee7799e2cc95286523dcef33c6796f3714329328ef5585aa6cad25485a858f01)
(br 90
(br 159
(k 6 13 0x2b5030d16e678cb58a547b99e33df623d7e9f2cc7f88720d9eef0cb7f97e7796e8fa16538ef588b73ce022fcef67a8c27dfe7996e8fa16222b753888bbccb588b73ce02202a72fc80ae59e8b)
(k 7 12 0x1a458a0a891de992e45887d972932847f93779b2dee24d9e1e74d5651d8fc648f8b730e0e4ac5fbce1a172c333df62c486bcd97290f342e6a948b3132c78ec0420632434d22847798f014c8b733d123bcc722e988c38fa5ef729c20d3245d1f4bd2645d2f45b3d7311))
(br 82
(k 7 11 0x24ca1444638f3948b731c931fdee3cc63b0d4e29c45c7d1367ae44f98e1069bac4cf868f333c53a7cc78f84fc2d42bf256568b91195899ead888f750bbc232757b8c7126f7232a779894c34799fe1644a9d62e3bd1712aff45c6562cb)
(br 74
(k 7 12 0x569724a4812654ec31124c972cf2c44090b33d014cd2431e0245ccf415f63fcf333d055ca4c264b99484c8eb2947586a117e5c8ef08f31e3aad2524cae44083bc0532a76191d4a431dde5fa6446932b967877bfc810f6338ff30cb649b1d631f0c710263bcc47e12948a9c5c8b8cbfd62cb)
(br 86
(k 7 10 0x88a24f7404a714e212f711f3aa9d3ef30755391d4460227c4d5029309f849721a4b93fa35eec32128c83eca744a7c1fdfeef31caa42477c45011fe888ff65c64eab10fb3be761193aa6ab147451a363e3ed262249aa0418efb4f9d622cf)
(k 7 13 0x33d730110b5b8b929d862fc80ae59f2509f5b8a72e586798bf2e59e5889f2ccef31e021de65a244798f011e6678cf80ae66a2dc53b0c5f972cf929544056e2e4a7618bf32ca77984fafc80ae59e6519e2cccb9287d9df1130d428c826a695fa7cb33bcc7809d427df6445de65a4a8c824ccef733d7305)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [105] [104, 106, 102, 107] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4) h3 h15
