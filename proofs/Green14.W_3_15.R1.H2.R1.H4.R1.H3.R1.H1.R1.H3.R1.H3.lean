import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H1.R1.H3.R1.H3`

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

def rootR117 : Nat := 0x200040000000000000000000000000
def rootB117 : Nat := 0x20000000000000000000001101ff500000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val ∈ ([102] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val = 217 ∨ x.val ∈ ([104, 106, 124, 128] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 120
(br 118
(br 98
(br 99
(br 131
(k 7 12 0x478e2633fc256b28c859cb48f99e730b094a2e952065a819ec45e5a948891dd0392bcc829173ce5a29c429969112ed78cac418c732cd030f29fa4acb2b612e46accfe46563998732ce172d4884bcb48192d40d4a795d92925a9483b8b635a364aa579adc1edae255e624b3b042d5e163ccf72d06785c7e725891f23ea999c46a06bb10a8fb5c1c48197d1a25b391fe16cf7294abccf2ab)
(k 7 10 0x173050892e52624c2e526fd03ca4d62cb156f382b5c4489b4842ce5b3949416658ce50a81bf62efb1964e4d70935a94b2f052956679cc2c19e72b17ec7c272b325aff13b48976fb5b8b711a29a9153841a4c9158bfd9616e67a542cd265b93935d4a8914e5b95635d4a7923e29ccb24e563fd2f12f3b41ac5fb19))
(br 89
(br 131
(k 7 12 0x23d023ccd3390f348ca447c647fa1679a247988f8e485d5e721e68d608479e68d5caac9492981844e528d11ab9081d8e4a40ccb9493596a25e62344e4fe2367e8b21e3fd971b1174fc5b34821c7753cfc3b8ca2c9fd1a85cb522b713512f3b9299632e52216878cb95a5d1223c32e364d65a9720611a43cfd96465291a65aa748b0c32c8bc7e729a895ae48fa2f399690f2449aa1448b2e32b1)
(br 127
(k 7 10 0xd3489071b0c19282dd13258b824e4a96a2425c8396ae636fb0fd04ba26531b418d317294c6d2210f1b292525132d79c7c2452b4b94e234c30c348c6d1e122419dc43ac54612295ac5fa46c4ee362556396a456e2ec30c3ba4d4e4ecb1cfd1b5b8b143a459719)
(br 135
(k 7 12 0x28c8f88992bcc1a6527d83499cb92928192689928449dc9321491112126858b153cd50a14e692c6924dcb925676678cadc2528ca1556619192528ba252630c4a51942a4d4e48494c4c12a53a166a25677195bc6c2ac45d3546ade4a1a48923652c1)
(k 6 11 0x28eab1fa608a330460aae730b1f692a3605ca333f49a448c9190cf1f9cac5fa214b160c5c1a5f6799291393fbec3f8b17ea171948adc3ccb78990b216f32ae3ebf))))
(br 129
(br 91
(k 7 11 0x25a9284a9e4b922e8987887a2642fb085234959e9121731709b98cbc2565f2948929255760f2608850f226d13254aca61f1317607b29c914a97244c5e5a2248788f79ae64a29ca508e65a544c51ac11377989587a24469864d9351b465a54f2494fd45a465307)
(k 7 10 0x4bd355c8b594855a1f2961c1c60a0e30423e2e94c1d563fd9613f43e530761a9c1128394a164943bca4256530779894c1c1e6953c95d0b5584091628d130761afc2fd4a3f41dd1ac155834bf44a4d2c15392d1121c4d28b0dac15185594f253f5f6cf))
(br 139
(br 74
(k 7 11 0x42dfaa708f929e629dfa28c519e623d572d156a183aec28d764e5253cc5c853cac9b9c912fd4987dc6d253cc4dbf450c1d56d709cbee3643d4608524e72fb25f1f14626c8949b5dfacf10b43d362454e3f5ae4852510a34ce4a7cb442925464d2a323226e725c912937d879a4c34a16260d33917648c6442a2642d46244ff79cb60eb7)
(br 64
(k 5 8 0x11eab83aec524935d9314951f23f291e74955b5c07b9cbec929fa3db5d56cf)
(k 7 11 0x7dce47db048c893272b18fbf4f320e0b99dc1c4bc6751926fb9c80dea396c1d1325afb4889fc1de6b709127223ca348c7dfa4e49c87b48bf45ca92928ab29c9b9cb042249149addf6cf07d8feb9518933ec47d26fd5388d146772145c912932923ed464654e695b90720e8d0b294a0e8ca8424ca1a98a13d8cf41cf346ae556d7)))
(k 7 10 0xd72fc872329487e947195fbfc4e60ef31963fd4e1470f6ba4c24ca30a74989751c6dfe2728da8e1ecf14e29c49b5cbf2254a23e50a9d9e46cfd21e6ba85562172d32c3b92665a256e42cbf11f7eb3c216659274bdf739448fb1f6cb48adc4be32156a116444ccb5ba25fa1648982b5d1721)))))
(br 107
(br 99
(br 131
(k 6 10 0x264b115c8ca86bb08b26d6a529621124a9bd67171664954a44562f3088a556a0e641997195893347c3fc44a9830c95e6cb5ca7c4283da6491928446a725057a9c64e247c910ae5d9ed2aab)
(k 7 11 0x2ad1724614f2358b2c32caba9844a948faae76132b52965e0f2932ac558c959c942256a55966112a549c648f92b4951949ae62efd049bf47989f65c8d720935594e991924c9c44fae64b0509b1e6bf3c8734c8b116a1b549529c632156790a527e562adf627cab3cd24948f22acbf4cc952a4144ad1991891cac5ac662e79a6423c7f5265692a3e4aa4c93a3e0953c85b46bcc1ac9379bf6568ca7d7311))
(br 89
(br 121
(br 131
(k 6 9 0x1492932d293290a49fe5b1705bcfd2a4ae925cc44256925ca529685ca341a52a2753f449729f9ac7c23413f49509927fa887f12ac927eb95b89ca444a91ac911a4fae66b25)
(k 7 9 0x24d1f23b3f09f5089aa528d27e3f1b11f5c8a7c7e4a15c5097244a7d2ba4c5c5f93e9f84fc963603fa24bf9bd242e4892563fa86933f89c142345b964694a87ea7f1f27f2b0fd26e3e95a569227ea10b79fca64a0ab9fc944fcac7e93f46c7d7311))
(br 131
(k 7 11 0x16527e8d29232e32b108cd2d0e2be4949528696873f8894644ab24b137c5c234b14286f15c15e3e8d38aac448fd18d7223735464d257cfd12a524c992cd4a993f8bc650a4949fa34123294a91218d73350c613b2546e0a0fe9aa5c6f94d4d969f24a6596221e3fa44e244c37b2c4e94b49448929fc8289d9aa24495354e89d3fa3427e771fe4a9aa457224a851173287f48cb492a52cb0fe5cc452ab7)
(br 126
(k 7 9 0x21632ab09511ab92267eb7044a14a117244b2ea69f085558cb24c5c90544cfd6f1326a464c924c8caae771f0a1a484453f2b0cf1f5c847e7291252a113e46b2427c8d3bae64a2dcab24c24d431d27e8d16e51a7e3317)
(k 7 9 0x13ecb0b92267eb702845cb2e8e9f92c6c9282e622929fc449729f51827d224492546ae56f170ce45c559273f8c917232ab8d9490e2a4c649ca224d64a8cc5d4648529049a5592444935cc940e2a59d8a5888b126a8942844a149f93a6549c656f0f))))
(br 79
(br 131
(k 7 11 0x4aa6c2563e28e82d252950bf4105a4c4542b10994447eca52ab512f4444b6275f3cd1a32d11222f39388fcbc6587fa4c15fab90a4a2719588117138ca847ea556a226326928907ba4a556e0e733116399573f13c6493a458f6519fd731709d4297e588b14488fafc8fad4968f365add2a3f49d11999cb451c7c51837d4cc62751f79b2d7335)
(br 130
(k 7 9 0x799967ed24799113ce4e3cd1b32e6a5251b293117eae43f6924ac0973ecadfb495cc4c8991744d6e1e63f626bf509273f523273175ccc43b8995f89933d420b2a49dc164f3b889332c3ed25fb2b08d2469d65cd57325)
(k 7 11 0x24e69a262c4b5958b59ea846993f5bc949284bc944a8b68d95ae43b88ca268924a52626955b89912189a244493288a54999e6222633ce564bcd33ce3e2252189a857e29d1311b28c998f92ba4a548d9131cc839f93fa488cc5d4ea15a8a31427b32d1b1262663f2f2a628ebe4c8995ac448d81e48b490d6b588bcc33cf38fcd44d63e1925aa6b494465614b2299277929252228fa92b58cc5d72fd)))
(br 74
(br 139
(k 7 10 0x107988fd2acc9a4ad49784da650f9292526e2213146a3c7f8389cc9455943497eaec6492d445364a4c94e60e4ec79c469e1124ccb492a729307b96c1e6253cc91a72f136839127b146698f63b89cbecfd44a0e69a4adc838bb0eeab192324fea30ee49ade4a24ab788847eab391268fa93350ab3b94249c95fab9)
(k 7 10 0xcb47c2957e55865d1d6f131fa4d8799a4cf1273daac995f9255bc448da4a4d855a3c99275764bc496a6ab12551b3d7e19349111a9a5f255bc3c5094a2950e19252c1c0f34952c45e624aa30c679947116789921c4449987a4c88b3d764a489a4643cc4519e6c9222cf5a8222fd97a645f99246bcc0fea388a4c88b3d732b))
(br 139
(k 7 11 0x20e445360754c90a718c89d24c8514a42c6512b713213f53c44992722de0e1475d525fa898c8a733d42b5011a671edfa93538c91f63fa4d4620f2d26b19494274de7726a3ed9e9311937c456e24a8fdb48d2267b0de1ed1e2363f070cf1bea646c6556b909b34e2214a4dc45073f5765a826e0ebb9882649d3e9361fc4ca6c53ccefd50aee4a81)
(k 5 6 0x44c67892a655641482aaccf50afc12f92a64e232c8cbed0544d12b7))))))
(br 101
(br 131
(br 79
(br 140
(k 6 8 0x11f4cc10e95889252169a2e2852ea9594cfc9982c4cb55a9b1c3a98620ca34cd2a4fd1b98a3e18c691339494b31a2454d1b31ae56735)
(br 92
(br 146
(k 7 11 0x26cb71fc832cca3a6a2972b4d4b20592ccaaff51ee26325681953106898c72b40cb21765b4a82aa7498a3e5b9aa6424f4d4e656266a3bf69220d311f434ace6b0513a4bd764d8c39e51f939312cd6e2cc458f25709716c729d25e9faee6af3)
(k 6 11 0x9517a51cea4bc8fd1c994acb418c4d96e3faf4f31d68a5252d1f4a11e71f12b319e6b34ac443ea625985ebf4f38fcd497a4e5b5279583e967358d92d17b3116e7ed262705))
(br 80
(k 7 9 0x3cd114a48513152657052522ce628d292526221fd559492a828bb1769b17627ef354d667f92d442a72588a0a06b31afe06525112a72922295263055ec9c51e4a24b49828b321495414a9a063fd5359c9652fd)
(br 74
(k 7 10 0x26c948f2fd25288898aab2917e40d352da6452d3f9abce4abb0c60d7257984cc946392581ca6aa44c633cd2913540cb69998adc88a524a6625244d5fb313c89a95532bd034af4633ce720453f96c3fa5e520fe7eca447e6af34083498c9abcc7e8d225d3127f2546ca512b3)
(k 7 9 0x811355e9e48291b9aa643cc5d9672948897136bf4cc9444ebe10e59cd5fa26ac126ab39487ed1caaca4599e654e3735416621297e8a39ab044d9fa2766abf2060c7354eadc253537e88352d499aace4a89)))))
(br 91
(k 7 12 0xbb51d2912f48977310fb4ac445567e5565e4bd762fcb92aa98a55e7252921e4999884aa6a913cd72bd0998ca4aa4b5523292bec3f84aca6673148871098cbe06955d825c8d4492b2579b1c4e85cc952a092cfd4eff252554954d6321a48d929fd22b3)
(k 7 11 0x5eafc133aa977195a962c717a11195c0c9aa4ebd97a1c2fe4a05541c64a70838cac58e3f443c6c9ac65662cd1b2e5271425cbf57aff11149606639624b51f23f114d423eb94bc9d7af3048c954e1faa15e897256232ff48a9d66c3)))
(br 127
(br 140
(br 99
(k 6 8 0xb7122a70b5449553294eb10aa20c8923e5d9c420c8bae9656a14e5bc744fcaa831f6bb4aa641725519495aa96348e3e9f)
(k 7 10 0x2c448adc5c8875d893a3c9bae418c5595afc4ad3f53aed32244bb5ba5430e4e24cc35388726450933259085b893abc6c264ea5c92b0d35bc6d2b551731f9aa7c4d53e274b130e6e2554d1226191b0df3f4fca54e1433f2569f10ab14389d25442921328439a52a911a694a7d6eb3))
(br 146
(br 91
(k 5 8 0x650bf8191d59a748ea6497859c6da69f2924c85f8a1c0cb6998e9291e469a24998da54b9)
(k 7 11 0x1724389153accc70895f849d16bf5094e08d50922a759b0c4a80ae9553aec49cc6bf8188d63a649fa0625656474fe244992fc205665fa5430d4e5f91f4fc31c6d668920a414638dae66a3044d60ab91325c8c131afe4e1665fa545394914ea3ca4ca4ad7ea110e23f630aac15f8c14fd1b59a247985991246cd54782ae5fa2fc949128facda69f))
(k 7 10 0x2f45bc8428446d6663a267b1d16640c53accc758879ac53e252bd1a63f4d3598795ea7c7ed252a2b31d13d8dca421c998e93d94c0c58d244292b2150893af4469329518e5f9555853f35055de69f9abf5731f)))
(br 99
(k 7 11 0x9f16efb13248d2b27e3eb916e2dd3224ef35cc945b817e952e65e9f26e27c9997ade4a2c426a633f5620f2955e85b5852517afd5ca7e3f03026b2f4fa3422e6a995cc145b9534f8b18f8b527cb1918b116a5d963232ddf719)
(br 95
(k 7 11 0x5ba643cd6e95025de71f8882853254d474497327828284b9a38992e60b2714279c86269f04f89f79c7e22172b710529d4249cfd5ca7c1e52a12d4b9fd424c89b25d72f389af42656a0ff1d508874dc43c7c2e536bd7983cd361295087d5cd5dfb1f0bd4ce262663589953c96a7274f827e4e892858626297a24b9474fb097a7d1227c23d3e79a55325cc956f03)
(k 7 11 0x99818fd5ec8c5e9a62f6461336149c225825ebf49e9294d9297ec8e069f2321e71323afb4a90544d194f8525314f8328654ba7d73135e89f0292952da3de64fc94a3a3afb8188c92a2e57afb04c9be62525314a89127d722e4957d84a512255331d27cbb92c0e5eb7)))))
(br 125
(br 92
(br 99
(k 6 10 0xcf11781a644659e2928c9a464a4b032f62efd0d22ec4db26065e820d3319495ff0704dc0e2e8cadc2c28ca648ca9cf62c426e4a998b8a72ca3da643da6d9e4956f11)
(br 94
(k 5 6 0xfd1fa88afc88848a6dfacf097c6e6a12a919692d4be22b7)
(br 89
(k 6 10 0x26aa9a8ea723e88a768f83aac324d22c4934b833a4c9aac424d1e8d53c5c4aa361630711f1b9a89311e8d92858a3e32ff1927f85891a3fa442364ac98b93507f49c961eb7)
(k 7 10 0x4952d24a97a731112f9aa4c3988d91848992fd2dc7e96f3549b3c127174787fa657e4949944424e4a4649b4c91926e221a4937ec5d9e146690ce87992935ba5453883d4d415f88b93553c94928ff11156495314d54efd678aaa6a0cfb19b49592a4445c3c97e679173fa564ac909592c3d6f03))))
(br 80
(br 140
(k 6 8 0x2fc1ee221ece24c92f1321ed9f2b5f8ab33ca5c5d769513b87853c6dfe28cfd8b8a4bfd172c4ab30e0eb3)
(k 7 13 0x90da42ccbd17e67a54b588d6441d2a214b5448cf23abf1075d97e952d53331034d9ebf0bf31b0cb3448cf24219f1d81afc818bf4aaed332520e6781a4b13f62e7facc7f9115eafc888fd83b0c6083dafc3daf4b530e22cf95897a564bd37110c393c961e30ccf19e589fc8b99e9b0698bbf57749))
(br 89
(br 140
(k 7 11 0x10e23cca4ac5c2151f9ca76ff0a714e3fd4c2cc750aab11b87a2e29dfe930a78791b7f82167ea783b0c9a8fe04ad4e727f11a3fd3e2e26b1b12b3b7f93512b3b87adc4edfe2349c9a51d8b9173fd26276ff11b1713b8bc740d28524e6a9dc3d6e46c4ee1eb741d86890a78b9174edfe20f350ff4ec88a731732a951e23a879956e29cc720c53c3c6514e20e768ba250ab1)
(br 68
(k 6 8 0x26b073f49312587829e4b3583b0c46d259a9a6ff04ed93258391b24a9b93d8dc75fe48451d0f2587adc839395b9fa3243251ab798846adc5b88f64cd424d398e91a15c8d64bf64b17)
(k 7 12 0x4e4c914a30cb71a65b9a5821a65b91ac11470ff3b838b787895a0e71276b734dfe0d2718ba46721fe6396e910e28d64c941fd6e2ac8da4d022ac3fa3ab72c893234d313d9cadcd246d07276256a8a3e2e7f887a4c81a767f5bc959295)))
(br 95
(br 74
(k 7 10 0x41d25444969a69299e2ed57390f65e92b40c81bf59e2070711d38c4440e3afd5591143c87c0d6e790ce3d8484ceff51845c0d9e4750f24a8ec0d6e89206879792d28927654dfea3ce4ce44467c0d7643cc74acbb8c883d4c839ec81a565dcbc81c76629916e2de5e206a32de3a0637fa8c43cee429534ee06ab11d4ec43aaf2f81ade4ac9)
(k 6 10 0x5bb248c8c992a644c992294529e42ece29913a4cb264a14b2f0fd53b3c24ea39293583b0c22e4a4952f8e831c961eb744c0c4648cbfd4a4e5192321ec3d9c64a9955b1cbd))
(br 74
(k 7 11 0xcf232ab222272a334c9cd4e2e81adc81a2283867bf57a2ad76087a726749855e731969c5c5262e4c59e87c0d6e7908ebf59e3fd0f10a147493487f99d1d43d271721e1270f67c0d6e8920e8c97a2731740ca3a2e45e3b31069aa7398bc656e26c40e4b071fe45d3f88c657699)
(k 7 11 0x33d12b70524d22acb2c1928cf2c449a62a4add122c412739a9ade331705285919e6960d249992898c5ca3836a4e4b0f30c6088b5b91d08b98d1dfacf44c0c4c9120859ca448913683a0640c47d3723389129992820d32ff28641aaca9906cf23e4e51f08d1ece33f88c8c4d60e3f5074293f88b0e32c7132bd))))))
(br 95
(br 140
(br 99
(k 6 8 0xfd1564488f98d115ca7c4a8ff42c9f44a944be3e2eca9aaca9a7e0e2764be3e830f65594e4d55d41d0dfe4b48ec7c2bb434ac461699)
(br 89
(k 6 9 0xff42c3fe4a7e8692a68583a7c878b529443c9f9aa928583b0c8592d8389f7f8618c394d245292b3b87adc1564fd0f0f8887fa7cc37e8672acc313f42a7e0ea1)
(br 79
(k 7 11 0x26a8516e8391195a549087fa0f2d47e6a1fe83cb42ac449994642da71f4aa6441e6a54c69bfcfd15f97a6a94a1692256ff41e5a25e7e92f9090b4e5079aa8e3e8912d25f1f7f83ed4e223fc83cb443d0b5193383c7e6ab924a30e2230cff0d38f9772f7e84bd4afd10f97c9642a1)
(k 6 9 0x10b47e729928454c8fd8c8fb4dfe47e163fd7619ea32dc9987897a1c1071f7e94647c9d8838f95532ff0a12754628dfe13aa388b3e5695))))
(br 131
(br 146
(br 79
(k 7 10 0x12f30c3e8d75317297c0c9786ba998c1432b2c703978358fb0326635a86a69b095292894297128e82d2430ec72915394acd4254c949332f81bf428f494484fd331b6528909fa147994a5606b7029e63034c894c0c5b1033cb2481a3e9916628ca78f9a52a19331266b31e71f25e61aa652d3f79c0d123cc51d3279c7d7335)
(k 7 11 0x23c47a6423d46c91e64ca84102a597850a0451933350a5408992ba6de61e664d4d561724abccc95b840a747ea849aa24c961c0c5596e4483ce6aa9a559212b351e664adcd22745266a8928586b31364c8bb3cd4a2a63ea645d9e615c7b64a5556c7))
(br 92
(k 7 9 0x25a991115bc0c21679c4532c720a81897a17139690b0952d672fd29240cab265fb358f88f47c93c0c318991e475255372b88a7c2173d13e508eb458892b2165ba7c4f9d44f8f65b8b09ee16959687ec7e6a50c89cc41fc83a488398a744c4f63fa845592e13f2d5189f459f60abd)
(br 80
(k 7 12 0x27c32af48590b27d3295044d3e9b95893a7cc381ca4ac8958884fc9c4fa6cfd94cf41ecc3958f35e90b216a713612a997ea17134fcc479888bce06598b35590f3f47eacd8621c7b30c2acc393c3c3f936f35e86b09396a5d3048594830c4e0a4cd1f1acbb88a6c2f6aa4a96a82a3e94bf53f49)
(br 74
(k 7 11 0x4f9572d0672cca44a4712730b5590b4451f1fa42e228fd642dcfdb1ca53e7920616628e3f294fa24ab97a8f885cfd2b96b248f8bd17a798bd9792726d3f1f969272dc23e9f9aa144395628c7958d3efd94893cfc9399c9d1e6234925e4f84c87e99c994fc7c85cb4b64e485bccb710b4a5029f1e681a6a95a64b2a6ac94287ea720f641bf53e791e620cf38585510e614fa64899555955d85b257b31)
(k 6 9 0x61a062153e9d2064fa643c99222653a7d32bd1924b535034c0eaa4d4ea4d50b294f8b310b96a7c6189963894a0b494d53e850b79798610b291e7354fc0e6289)))))
(br 91
(k 7 11 0x193031314b420aa3c9492ca61f495984c53f2725292c3c27cc9a48da2ca632f81a2421549648949e651d934944642223494c499262c95e84be530f1331d25ec981a549687ea5662444a0b250f045b26663fcbe06b9)
(br 121
(k 6 8 0xca3dd1d370997ecac9f0fdab94955834d24a4a254a12d85a5592b309f98888a54a11fa79a48956491101e52a577ecc572bd)
(k 7 13 0x88a64c90b982a224c5fabd031c0e5e5390317250c14a3a0b25132264c14ce072f1052664a275495cc464e4952f698b91d48915cbb2220ea7b28e92116a1908a14c57a0ce51933218fd1c2ed428884bd7c4494305a48448ae9b2ed27818b94c57b2f7ea7c50e1e17a90d0e8e0c990d1dfa324bd1930309d132a792a2212a5c98450972a77ea7e4eab19213f3104bd06992227b9fae4c95e85293264bf6430b)))))
(br 92
(br 131
(br 99
(k 7 11 0x24a8f90b96a5c8590b3da6c091979ed36bd0f60638b9e68f4bac447a4a20e3220d7625c6f136638b86323e837f85aa444b536c9222bb85911495e6990bd4d8b34b44ac44bd0972692d496065ed8d220bd98c5c2ccee1667f81c9592495e6b71062d89b20c1bc8399a3e2218cf320d7a20c4ce223cd174be4a8f1e68bcc6060ea8ba3c5a9924b8b641a663e9f)
(br 91
(br 94
(k 6 9 0x9b26a4be221614e52a9112a3fb265b4325a9a9054880c637a7e5a7f4aacc2553513f26c152242de61dc791224e9ec939fd9241482a447ea543ba653f31)
(k 7 13 0x4c52d0b1a7cc93cd1e2ac2568e4893e649e7311334f99279a3cee22c7f27244ca4adb334f9e68f88c5c43d3a21e9d1259fa34699d89a88d3b8d29f26a4891a4ab265a4141967e4e8b19e6a3cfd1b250de3fa5622b30c913e98c5e5a0eb4527a96a56221fc878ab0e64ea342da7de68f13f7983fa7e2e9dacc4f89f1662c9fd9279cc64b03))
(br 89
(k 7 13 0x1f485a248d1173cd1a8f1e69a9fa3ce163fd0b53af4378ce0df173fcf34b89599248a5c6f13b34a0aff3cd1eb10ce1fce21827d21e712449ca1e8d5386d254207353eac4879e68d47aac989514d64a07fa988fce4595533b943254d62efd338829fc9ac2cfd1494d4ee6311b4b6167eaf5461564d60aff0de55c5c9aa7e959358fbcd1e07f20e6a9d20a9aa244e5314b60a1b64a9aa35829f)
(k 7 12 0x8d55a3c4b5254d55624af313b92935495318baad1f0307ea3313183338b9e61252551942cef171338ccd65a4ac8ba3e2225a9884526e4b13263333cc49505469367e882a2efd3d8c72b5092f22e26ebf2d22f3522e26e5e23e6b251e68bcc6069f))))
(br 91
(k 7 11 0x1111a64a415124ad246493e12b1912f649e652d3f254981dcb2c92aa0cb491de0a9f2565a2448c94992a7c4fc8f0d649a7e4af388c5c156593f91e4f8fd4441674b4fc962e11c8f0a39de0b379792f12f82c961f0324e1229b9792f8895502ca6e5ec90d6aa9669f9687f1921dde73f14e3b9368ba7c4f99227cc94dcbe62bd)
(k 6 12 0x8c87ea3c183257e9dc99a5e4aa5a52e4a306629b03594947d8dfb198b84662214988cadfa27efd4664b1759a7c859258790516afd04153f2ba4c445d8671ec8ca3c6091eb34fc962ea7)))
(br 140
(br 80
(k 5 9 0x27eff02ca9d86912ec61c3c8b85944c446a661c94950a7b1c5c4b93361d250a9f)
(br 88
(k 5 10 0x14a9a9a44ec5392e4494a6723e99a7d0fa489f4dc19d56a720c4193e87a266a85)
(k 7 13 0xc3053cfcff61a0c0a5254d33b5b9870f0958ba6a2563e4d49529692175296932945c4ecd50a9f16e61885558b509f2cc9442c92adcc327c8a7716a30cb7329a44f89f3689f226e2859f8b1aaa6510aab0da4495d32a9488a5a4c433ce442cb54e4b64a9f8b8710e24525a42d5643d8611b2c8b62accea74fa166a27c2148884596c5d3e5b09721d6e11147ebe6321c2d92f174f9a52a91)))
(br 146
(br 100
(k 6 10 0x5b936292b7055a4bf4a490b354fa2426d021862153e7d9aa4426c96aa2972c91722e9dbf481d450218e8910a719aa3440d1f8b87f91e4f8ff1740ea245cab27ef30d242a7e6a23c3f96d6e95)
(br 68
(k 6 10 0x8d8b8837fbf48fa064fcb5d24286524a693530b1c7e7219c42cfcc1a4c5dfa47d030d218d3a1a583499aa7c42a0663887a7692c32765554b8180caf334c3c948d213c7f378694ba7e92b7)
(k 7 11 0x3f53ea10fd619350a18bbf53e8103cd3e5b2152a2dc8b861cfe76fd11b4fd0a2342ca7e3f35488c327d833907f2347eb0c25cee2ae063f44bcd50a9f489822342d89b2a67f42a7c1fc2487f3f48a5b4fa452a234c307f339829f0a7618c15ad5318233d8d3efd50ca42853e27cfe09da49c418cf34aa7e6a2556e69)))
(br 152
(k 7 10 0x2544097a2f45ea052a1863f53e81a496446986226914f8b717a9f13e854a88d30c4fd1b42955415827ea7d432911a2350b7998611382a047e841d54aa9958227e8dcd50b294fa246189697a978591a4f88d30d0b26a8290a9f448102bd85ce4712152ac9)
(br 80
(k 6 8 0x12a44cf447c6193f2b8887f0feb130c4da7e5b491362551a30c4aa7dfa27c9baa89f26c2a6b199cc14fbf69329)
(k 7 12 0x64a37350ca42cb454d6e4698623ea4a066526a854fca4216818f8711662227f0b5645bc44d21a45596e1fc9b2dcfd4f87e91e42a7d025994929103216529f449392f4850ff3cd1a4f96e85cb59254c893243266a3256e6910a4d83396c857e8b74d442ca4fd449352dd1345d2964a7e9295)))))))))))
(br 103
(br 119
(br 126
(br 142
(k 7 11 0x752f54e7913640d7e99206132955d8934ec2fd33035b8955aa242fd322fcb564824c81adcee5fa652a2543499c528d224c691fe994aad40dafb255269d85923ca8916fb81adc8d8fb1934381afd132514e529035a8ca2d45928a6d448b53ec24d6a24d6f3b1321fe995ac7c938a52ecb52de662de7610eb79fc0d2b19)
(br 139
(br 122
(k 7 11 0x4c8f260a9c3c9234cd161472112553937410935ccd6c6911295e88cccc478cf23538b12f53626a9325c3391f235ca7c2c49ad8caa4d4b9338b10de9960aec408b72d51a2ecb72d532d7047a7d724cd2316f2949536c9)
(br 140
(k 4 6 0xb51761dc936ba94b10955d9af29)
(k 7 13 0x3e8304713ba654e264b9ca52a30460932bb0935d96ec94d891122b5304518fb49aec5bb251325091af69e4d414e72bd4a83ca94996b8a5176990b24caf45eac5361ec9f0852d53235cbb52d04b144c345e96247e42324bd2c413693978f64f9633523f21aa85393e690854d88f4fb24bda487724c42ac44faf61ab90a724e0a2521a48918677a4a4451926d752848a149ca2562c5)))
(br 130
(k 5 7 0x2e42258a5cd24162891622c512c513eb945c0c40e4a50d315c898c0d8b23)
(br 127
(k 6 9 0x690b99ea349eac44199218aa5264a733858a2495192b945c842e4c549858cf5462f45cac6aa1334bae5931b14a206959496319)
(k 7 13 0x1aec51aef5162648995d98a2edae162f5182d753c7c5891f5d84cadca56bc6416f25648a728cb7315af1b1725ea062c4bd16a4a57a951ea4653d93ae46082c5eb0d4651e2f63627af5262869ea8f8b19ed8ccea74f8146c52e5633d4c45392a162a73c91229c894c9730da3a72029cd53d8dae59323)))))
(br 96
(br 130
(k 7 10 0x27ec240ca114295a9d8a14f03284bd98864cc49998653ce5eb230b29a4bd50828d43396292d284bd988592045c89b64cd45c9134108144993317ac5c348a327d021464f94e890c30db2334a867208aa1948596468527c9d295932502ee2f574951227d720de2f66a106a728e8f2710a4b5122f5365cc6f50c5e730d)
(br 134
(k 7 10 0x42d2435e932313346d398b8c5919231728522e91bd53213e26daf230993b9371752d04136bb4e62e27e46bd04cc95ae2ec5b8bd53ce61616c58d364a912d326651a4abb0b6d7044a7cb61029f69ce62f35)
(br 133
(k 7 11 0x13d3d433cc51912a28ca762889284b914e8ba541a54653b165a4d63210e26b1f539235ba64bd7ace4262f58b8951424acc6522849516e58bd4a511f9ccd632bb12a27c22d2a4b536b79889f1235ba6deac9)
(k 7 11 0x9918aa4a32a514e2ed36bd9682eca1a6a644ca32a5136c992c5c92892a244f94f3db5829cfa4acd43e8cb4d13e35d1a27d4b258c8f507d3d4a56bc6428daf2591c0c525426282f549508bb5c8a362c5c2e4c53a9931b96828c53ce62e6722ebb16e2529552b264a0a73acd4b116247ca1519872b0a14682de07354c94a58aee32ff))))
(br 91
(br 129
(k 7 13 0x13322ca726485c84265f622ca35f83da9e7a324993ec4c946bf0d33d4a84488b5fa661b1d14e2c4716b853c8dea48c91b5d8b4d17e4c64609564a2c989ea993ee4216a266624f5f6958ecbcb19764a4996b9192fc95099a862467ea7274d228c9d46837c348f3ed4a8914e08b47c64774a88f4493b28d7e998e84cafc24c1ec829d8ea559325)
(br 133
(k 7 12 0xb93148ec344a636a307b2728b24212b1d484d343298c9314e73b21a3251905364cc50d448648c9264a73321a4dc8c45cd2a34a89911639a9c414e6910a68b8214b3334d8aa9cd32c95c834a8c3c92251ce58b2d08eca42fe3a990a691b26622645194e4d933102a34ace61a0eb232667b0aaa6592735caf44593214f3950ce62ec0ce9922e5339518254a7988a762ce425516117314db2646f5)
(br 127
(k 7 10 0x27262ccc4598b230b24499325082ce572628c51225da24c992c5c2e4c5969292e494a56aa265299281a64a8909996ae49697a959c822e5ab9042a2e7a92a55931b12624c7daf52a2542652a9392c74498992c6725d95348e3b19)
(br 130
(k 7 11 0x86a6cc51aef51ea8925e931ea628c53d512272c52e49b49d8c4e58a5c91216531435373316213364a6e5e113656b8c525e89086a6ca7b2ae65a13397acab925ec543464c95265e8d74a52f1ae9c9294e52249453ce5124e5721169b64d9494ac5eb23)
(k 7 12 0x9308b274d24984ca265b3311d49c8c2965a21444cb45ea6e4623a3264b730264c94ac963a4966a8906493d2a5c8c992a6c54e3b1949c5c5297a50532588999287b1734ce8299136bd10ab19c8692541336542a4ad7918a50b29d264224792766663236a312a2d51226625637574ca4c274a544962254bf4ccec4cd235389b2fc954caf63b0d)))))
(br 81
(br 141
(k 6 10 0x1394751923aa123250ac49ca524c942bd2aa1650a5e92947542bf252348891a458ca656c523e5a97e4e58a17e5ac75424e44f52a50ca57b0b0b1136bd8b8bf4f8b16b89316a58a849c89b4caf63b0d)
(br 156
(br 133
(k 6 9 0x2f443a2ea111f8b89aa3b1f1ea5e8b52f52a2d48150d46ae6726e29ca108358b143394eb58f8a77aa2c50cce4dd7e5ea8255d37618c32f54e26e2f2d)
(k 7 11 0x2845a8a15dc9422d634497e16a5ea567b1d12d2851f8e8a158c6424e3e5452d34c5e935474b144937638bc34928bd22eb18682c5162c5a68524d126281865921ab14485e903275f99c1646953895aee2e1746961cb44ad6a49d2345c9b4ad62256939a4815fa2d4217e5e96b2717a94c8deb05))
(br 146
(k 7 10 0xc516b2b25250aec49943191268f8b50bf34d15431d14a4ca46294998ec349597616ad7918d79484ea9c6baecb509913aa593afe3b030b5408a8ad4bb256bf314d2948284f552cceb50a58e93e4a656bf23a4fb0c8ba8e4e95751d1733aed1305)
(k 7 11 0x9898a9eca450c64264bd27e52f51375f97a465772d18a204b231462d1c5ab5e463d44da84c58b861a84c5186f59495724d2d1261a717abcc42d64605d5da84c535e2f49091b5d6af544c149093d8e8c32d50e132bd20a5e9053d562a131430c998eafccf03))))
(br 141
(br 134
(k 6 11 0x5aa64bd2c407353ae4b54c8a7588a726d7b0b16214ebd112b1428bd48d329f14a58a46d70a54c8529268917e49a656a214a1588b114e1cc933b97e4da657b1d)
(k 7 11 0x5898a5c87310ad3538bd4d8bd098a263ab512b2f4aaa665ab949c5c3256a2c5422c58a0c72b1a69105342829a165ac95c84c8a18ea32b526a5e92d46532b949869a5c475a6995f84764685096ae4c5299ec4ca3a5e9cc4490a5c92b6297a9353bfc0a794af52a2c512508a7628a72457212d29ae4bf04b53d31a5d729b6489b17a5aa3232572530c919229c8ca5e6b555c9cd330b))
(br 76
(br 146
(k 7 10 0x13b5799c741dc894654e24d6a1364b52a935dc5c24d76618c39183b912b51422263ebb24ebf8ec344a4ce23a930938ea856a24c8ea0c94841a563aa15d863cb54e277195fbfc3389a9f71d23a4f92323538930894398e6b9546ba2d6a1eb292544a542c735d7612f50d1238cd4c9256a1a66ff033a0eae53ca57f03)
(k 6 10 0x12d28490cc42945da563a4b51f9ac649884fc8b5a8b5508c94d57f318e8bf0b949c7deb031728c841a9464a46b926a52c665a13691162830b9399232fd8641a7c9496a5cb25eb0b))
(k 7 10 0x4893e8ea248e91d44a3231d174de52a111d4a542252a12254a4a44e8d348c14d24a46962a9c4e91d2d70512681a0a8e91761bfd423fd0564aec508a746819c8b8ea254a139499871727244c15023fc7ac1592b5)))))))
(br 107
(br 129
(br 91
(br 74
(k 6 10 0x24690a5a92b24496468bcd448d4b43e4b29045cfe4a4fe7a045cfecb0d13f50ecb254f4d2494fb3dc442246917e998685fa64c99283c9d43b97e990a3abb26631d)
(k 7 11 0x3d422d3a51994294b12661a164692c494a65ea8f25228cbe2c48294a77a48349dc8128ca592b1445d1d9891d8694321af322efda488128c86a64be8908da89822fd1624b1d24b0523a8b112814e925147195281b63b192230d3d45fc9532710469931712582a2d3a24c7d97e8b4cae430494a3a91cfce62341ce1e2dd6c9aa3afb498b12528ca34f62222d4898bbed16a7))
(br 121
(k 7 9 0xc5434449064a4fa4ca8c8698ab109520e7e47494a3b1f1326498b2518b0d45ad43b9424c91112588a0b2723482a22fd4fae4888b9264c99289f21a2644ca964a839f83f53e112fd1c4c552a0c389fa62a8e3ebf)
(br 126
(k 7 12 0x2eca08898ea528b086a5433a257620d7ea5095608324d7251924ca0c955a8c923311415729f1322657e45d1f0dc4f0831e8448624ec9e83bac9c649294c91d8fafd1623b4b20c51ebaa5a3b1f0c9276a0a2c7d26506254a52657f271354492a46440c96971760a8c225164a5056290527a4cc457226a4a9d48c9ea9921a8ca9582a7)
(br 96
(k 7 12 0x37a9c538a74fa0c1126d2554e5ca4c24a6111e8b4f8c92c5461f428d9295146892e66a6324a12551b266a14f354ac40cc50d4960a146c98e9c43a841a7d322528722c368e31d27d4a0c6830f52953ea758c64948a10c951a56625c85ccd63214329146c923a94a6b1903ba7e6ab992a34464b153925519194962e12645a94b122e1a64aa3162a7948a74960ac5)
(br 136
(k 7 11 0x10526a951765a8b150cf445a6a938a8a842847129a657614a4fc9c5194329146c90a13f95138a657f250795293226a995d96a0fe93a0ca758c343d8531dc41916bf4c83da2c4c8f63a9c54e4352521a9288316e6a8f27a16e567b4f895a7d62b90555094a0aaa1295761ec910e2990e28b5a87b075478f69f5c89929ca30f65c83dcfd4f41a7d6319)
(k 6 10 0x18b0515d8ec642857652d235a97e8bca413b179a9352476582ae42fcc582a32246a1274b5102bf142c59484a8e2bf64a8c93a32518774648cc8d7250c959eb352a3195d8a11c487ca57e99))))))
(br 134
(br 136
(br 88
(k 6 8 0x18eb6a4a3c831063d6929b10620d493e97224e832e4fe20c6091f3314616d1f238c84ca0c91a9d369f)
(br 92
(k 6 10 0x12b49c4984f50a691d516ab0b7348b73aa9c1fc5fade822dc99afeca214b516e753ba642dcd22fc79d3d3d4acf6950fa24e7b4a9321fc58e6a93a3c7b3ccea9f)
(k 7 12 0xa32ecb717626ca75b9e4348bf2dcf2a502de9238d453d34ad43c8d2538a327d2a0f29552b0422e4d96f41bca3227cfa106bf2ec23d3f8e83bccd3fb2adcb23d441afc1d5ea4cd7efd0a35f9fc3cc79ccd7e475769b053d3f79c6d234ceca1e699afe3ab74a87b254a886f3aadc135164a8833bad4e299)))
(br 121
(k 6 11 0x99132a51354089b3f53209b4aa654abf0de16c294f2448d3374583b9bcbf12b234cadc8e859254713148e94a891fa994284fa04a52663eb511f7e96e27e0ab910a26e3e26d3eb1)
(br 130
(k 6 8 0xa888b44962a311748e9249d232dd73251122749f5c829d2629deb2745e72c124e4d82958a69458ee112631472726c51add0b1b)
(k 7 12 0x9f4e45193e8914626d5624cf64f87f26c449ea409253badc449337abf6829925a52539044d2682fd9988523e69518a0b0526a516e102ab4dd460b72d21636b1085a993e449510f55bd945bd041ea8360a7d322144cc941a6928cb054a2dc9b27c3490b1b58c8c458bf26e4a0714cad4b18d84592a255473b07725532935b82aa645b9628512641a941fc49a6cb74ca55831d))))
(br 139
(br 126
(k 7 12 0xa59c8e7492229a97262a4c24cce518935c851ca58b1f0653053732546157532a6b2a4cee3251f1824c992934dc94314a5b9946a98b7314b518a4494ea5998c1222b94fc6429244a04c923444926995b89f5a84692a4fa4d4e4a47912a990fa3893ec90a6338c99287d254c50724cc86b5a4a055616a8126a296b50e24aaad026704f5b96a264c9205568b08164b0546f5)
(br 136
(k 7 11 0x10526a9523e4d656b91634ac43ec69b498306570f518a093e9b91c94b993f19039a44995b8b75a84794951826d2536b1136b74083e8919f4a12f92353ac4244b126632b514ec14f8b50c951b04348f6bb2ca25f4953d4691add2af5)
(br 125
(k 6 8 0x4db0492852a565a7aadc4da327a9cc26e4a26b1b4952b230b92324da664a474f517264c9452a4ac54658226444a14b9cd4535ea3d64a8111d9c8c992a556e93)
(k 7 9 0x2dd8b3118a3153626ecb25135519315356e6085ba64c992bd4476624a44dd964a193257aa545c8a325ac1628a114262ce4b188940adc40b0662136a10eeb918a6489327d732d26a4d96e2ac8162d264a32464b04112b7a484d8e2a364cbc5b8b564c95eb05))))
(br 79
(k 7 11 0x47d7e5c92512a449731f9ac6c7e8a33067a5084f66afd5c86096a950639aae65626abf24eb992a321933513f4d8837ea64c12327ea8c17e8b305462a28f306672707d264a75896a60c8deb110c13cd7248e624445396b237a87a942b53042d4fac91fa24e4e4eae64b05)
(k 7 11 0x5ba24c52e636fd142146992844caddea27b651d573110f528620546a15f853a2444a86f55b8509645ba258a125499e688c9d1b1e72b5cc1494a3a485252725b93260862a4e4b291327dc761e2fc3f5164cae497927b2c94999465d8a350d0f48d6ef50b253d325c8f53a8b91923d94f4ca6c48e9eb7b28409646908b5bb267afb0a74d9299a92524a9b14649cd65e8ecae2295)))))
(br 125
(br 136
(br 92
(br 99
(k 6 8 0x12d125a0895936993dd44958f5538f51ed36750f66483da6d320b72b8f69b3ad943f50a14d199a91f4ac47ccdeab1)
(br 94
(k 6 8 0x24c41a5ca728a9b28e87adc3d5263f52e4d88b26d6f2f1ea3a84ae8f3512fa3bd53a14e753252ba89ec14e6a3f5ea53936b1)
(k 7 11 0x2644ca3c2168a9aa32ab2dc26a7b95a9c7ea064352b4b9193f4d31439f91e51cf6750f6b15384965e4d565a7b24a3c0d0d5b84e93258cac58a4423c9b9a8adcd5458c92b2569b34e1a48dea751353d5561ea754d93a2dcf558b262e8b0f5326a23d48307f4caec51e6a4d96ec9b28b70f73516e694e81ed56630f67f25e3da6c9aa3248dea0f74786adcea95)))
(br 80
(k 7 12 0x2565a90f4aca75e9ec8697b1d08ea2d7e5d97b2f28e3d57a4ad8ec307786a2e4348ec0d7e51d175d91d63841bd5627f21a2657a8b98e9b12b2ed17868b10eebb16b0f45e062fc8baeca525e8e92b4748baeea2994a847c7445d1e9eb0c2ec8347ac58f19149494c32c62e1dca745e1a4357ad3)
(br 83
(k 7 10 0x1a463a644d8ac9fa5b9a67a0b21d52b3c9ec2fd3d5b9a6929513669a724ae2e48c4ca7a12a61a6656710ea9986591832c8e06b7a3c3424491adcd3348c347c5ec8c69cacf24ac338733aa5487a56bd4cbd43d8c71268192b91a563a31d862647aa2c1951e3db1d6319)
(k 7 12 0x8b98eab246116c997adc43d2b22e8b2f69241ac4265ea544b714a4eb2438a644c93a45c66062ec5293a30d33478684c992f55e91d21e3a9927b0bd3263a434d22d4f6730bd978b59598c28eab3a88b26cab1ed222ad9218d76434a4a1a751169111631b256f33116063aba1d7623a64d5d563250f5bc0d2abf))))
(br 142
(br 80
(k 6 10 0x45c46a248bc64692428b8d38697b1b16a4aa328689cc34c740d1922e22e951fec75dd44d392a648c8d312b198b8aca344ac66061a6551174dcfe4da6426cd3b2a961a2569ed657ac1)
(br 95
(k 6 11 0xb70a8cd53264c94e226492a94b729d13032f44c9825b8b7a3c3418cd39585bd1e1a192b7264fd5e84c65e993049aa6297bf4116c94f53197ade0695)
(k 7 10 0x1fa5b98e4d4c1116b71358b94798bf606890c1206b73c91234c732248ba1e9b4c82dcd28918263a664a46c81adcc19ea54214bd8d89b4c85ea6cd36083bb4c16a89348774ca4c24cf2bd28f035bc3422eb722ec14aa5a12ac18f89922efd14a24ca54ab0424e9687ade0719)))
(br 139
(br 126
(k 6 12 0x58aec5464ac90a4cd5ea264a0a24b19c8a0adcc31eab148a9c05dc7d36449eb354c8f51eabb589355e889116f52c49aaac7a98e5ea6d92b91194888f99e7211f9ca4562c5)
(br 91
(k 7 11 0x24abb544c91165e84aa64bd4988cd3444923258189a91689465a6a724a7a8d324d039a8853d4d30d64aa4c55c0d321167521a8540c45bd56253cf526d7a24cf5093449ea4dc9592b910fa48a4a4e720f55ccd5391729cc9519469232330352848cb49c9232340d62c5)
(k 7 13 0x26a2629b69ae45c92b191728cbd4256b9081cd572bb46844cd519529920935ccac95aecc90893d5864ac45bd5733521e5d8c75c94e9ac6424d722e59212691a6b65545769b04da5572d34cc941867718689126b99a8b9192bd4d849936b929da620445ac58b1b17a0bb92a35725385897abb3253626c52962a7698a489329c9b9ca945393686ac58a2c44c8a758d3632c1)))
(k 7 11 0x2f44d52a63c645c9ea464648a79aa32999291929d8228e63ae4a3a9dfa262b951d6f030a7608505369926ec13f4b75d862c6c3154ec11622647aac47aaf54e5cbf42e57a13244a9cb9a08bb58ade8f0d24a0f649cd425ab95b84c973353252b2127a508b74d572bd8d8b92c4b708d126b72666a951425bb1e32ff))))
(br 122
(br 136
(br 95
(k 7 12 0x2664ce9f2721e18ca334e4f6703eb2460ce6662654669c7c28739458d34f8509724ca728b27c9c8994fb4e3e50cc387c84a7a86146c9978c327f43287218783ea0ca313e28cfa34ecf4911643cc6a08a4a2d3f3dd0e4e27c9989d13f212173f419a69914169a1e64a8e3ebd021499132755c8bd0f2754a84f8eb3353ce5478f8630f6831513da161eca7c2ceb3912e519a655ca79ec8f99a7e4f0d)
(br 83
(br 149
(k 6 9 0x20c930f634986710f620c9348d3e20cc722d6227d8719146608f60f27b4f89f58a6c869826188f94247b053ed3)
(k 7 11 0x12261d8c4e49f99c9c1d5162dd7a51d2946430d0a58bf53f231395e93986c2c9485883ace61a8b106bd0d333a7e4e16f218785ba4d0f116910ce9f8bd6c265063a890ce49106999c69a3d72754592a14283244b116223d72756384999c1fa85cfd32830c13c972755e8b109d1d48517a9a9e47ec10fd419a69909fa72fd919a66724624c83b193569a3d3f1f))
(br 77
(k 7 10 0xb716e63c2c6389748cc764cbca0993270995ec3c9387b8b94107b94c5c94a657a27d762a3170ea4fa2c698ea995c81ec5ca3e6727182478973d89717d4951a471758cac4ca2e639173249f608609329f5d83262ea325e858834fa657a2f51708f3aa2c22d171dc9a24e8b34cea995c8609329f132bd24e4ba2c518c92f88f5cc5d631f)
(br 92
(k 7 11 0x434868c963c9c27e4e1329d2c52e63886a4d4334cee1826989f2c6a32712e25ea31747cac0c945ac52e498c12653e0ab97ccc4355743119091adbf65e93067458752f532d33b8bd058b1d0a388ce8b2d47ea65061a48b8c94ba2c648ea4acd2951238b93393a7c20c754f831a2d62c70991d4c945b4d1f1f)
(k 7 11 0x8327c4188f4fad441ac44caee1a8b89327c832acbb106b1638d3139858994f9ac34d32835ec7c4184a506b52ecd2232b5286419a6bd978a8c9c4c97660c64d34f84f8ee63c64d36188ba3c49cc73f8c78ca0d632b)))))
(br 126
(br 139
(k 7 11 0x2ecc91620bbaca3cbd0b15d8ab0ce6b1568f4fcd41ac55a3e6ac95cc7c4d5414a6c62c65517ac15d93328c5348cc716e58a0491a52bd649295542e66649a469f1332a8b160aec2af69147519a858c8ca32f652c98fa6c5a512a488923e99908b18689f9b4950b946855c853558a2d2224b47252930f22dcd4ab0ce47819d733528f298fc8d3ea7)
(br 133
(k 7 11 0x64af66e9b06199c6b4fa6ea71355c90d0995ccd44d85ba657e53af6aa4353f9c89b2065eafd93270c74dd3628664c0c988b23c9352dd220b29964af57e17b3f27f0353ca44d89f539395e8a727c5d86753c0e5226cc740d92146c917a9909164881916a327d32bf097136458e64192f6b4cae420eae338b948851ac44fa66aa264bd9ca9e6b1f)
(k 6 9 0x3257e0bb4c992bf135488b11224fa645e96267a3a9e3f03026a9933ae44fa8e51e3ea781858a0c5ea9c5caec5e93608933ac49aa9e9953a7e1b23)))
(br 96
(br 130
(k 6 9 0xbf112a714f2b127103255f836a6b0f53c0c4d93953af450ca744935505724ac4f8ab2849f9986d2148953c9e730d11e17ac90c64bd2655e672b4d88b26a62cac44c3c49a164da7d4f17)
(k 7 12 0x27c4d94ebd1193163e2dcb12f54f0309b13ea75053226ca758827d329b26aa4a9d7b0d18a958b13251e5351912a23d3f3521eb713eb121a1e66abd5392317abb4ac25e9317a4c59240a8eb70f4dc5c2fc9b9c8a708329e9b031770d1062ec9f4d84e64e9f5f89ca544e61a989398fa7d4f354c820d3e9b10d4d53ea75891f083988999ca6c9ca9d7a24e5baf498c5c81afd930b))
(br 91
(k 7 12 0x14331d0d45d0324686821b379c8c727f4364a2c94a1a998585ea1a994961e3244ec3c64c945d99287d362e9b082c5c98a4ea3a7f034890548c6992948d7b0b9c8952f48b88982d6e1ea70b9a1a1a8793f49d2921f2f818d30d34889964ca4408754cc3464a4e4661e2d48b97c0e16bf)
(br 81
(k 7 13 0x26d1f29d0d08d9488f18b1f2fe5f0309ca2e6e0bf0755fb4e42116b5868a75ece4c9938bf29c9d87c144d82553e993257e2fe062545f94e2fd1f29e6abd1352f63e4153593c36730b0a4a6e8121e64af536136bb3264b17)
(k 6 10 0x45c45d7240cd42ed4240ca44d64624e9aae6068bc144d53e186a71769b8b853a3f29030e6a9f53c5e061625ea6cbf11f9489ac7d725fc0c40d060c994af53632430c952e53f35253035fc2e5e99))))))
(br 98
(br 134
(br 130
(k 7 10 0x17325077286ad99e37390692242c4d22568b9a5433945a8c1dc939c87787adc44824e56775c80ee539066952cb43da1645c20ee68b34a8672c10ee18e3bcdd1e2dc770ee37858cb4a145cdd3613a810ee81a248da4aa15f9592b256673371163b8a15fd1e56f3)
(k 7 11 0xf309b9ca1e26de6b70c38784dc2e72ab0fd3a8fd079a0b05061832b43ca988f9c489a088f29d87398b853adca3050a2d4e6723e60946838590b5649b89ba24eec379a94538a314ec141a1e9589b29c7e8a7609471f8585055995c6cfd09b9d51e1648f9d5360a38fa2d4f398b85289ba2d468311626f2363a3c10f1f45a6de6b1))
(br 143
(k 7 10 0xc146cac92c5cc743c53829e728b09b9cc5d4628d8279c2c4e62e2ac638918ba96524a4137659ca5240c5c53906c758bf460877799fa28c51956107195294ec114af39a841b051715610655a057f251fa79946b5067216836091aa794845a8c79a3c7ea9d6303)
(k 6 9 0x4d673174acfd0938785b9830f94895bfc306530f1830b52a547eb1c17e41c94c15289d0469634d53adc2c54ec187935147290a3468a758b065703)))
(br 95
(br 134
(br 136
(br 147
(k 7 11 0x2866328c12a5298c8b34a0c4cb0c544f6858a16187b29f0b3ace41064d4b29961cac0f28b53a4a284692a24e903539e4bc8ea994ac744a8d25c81ed33252d47211f334ec1e68a4ce93732674f08328ee74723223d324d4f32b3084a8d3539e453a6499ae4ea464691e4418fa992e53a9f)
(br 143
(k 7 10 0x26c5c9394acd211653ce616182a724a9512a998ed0c55d3e20c2e51e639597611e793044da663b330fda38a12652e2654ea30a541a4a5c8a511b60a7d4ed30594c8a1294b5a4a4a0754c8fa9f5c8b912f0b0f234932fd26d2af3)
(k 7 11 0x132133434ac745bbcc16f257982c979544874aa644a94e798ec0c5aa4a26c99c652a1dd721ecc326cd353cac27499438812656715da1a7279add2a1e6b75c8116b7999862ba77a1c754f0b0c33f83b91743266a1bf63747)))
(br 130
(k 7 11 0x79a4a8dd24146591357b39304a489bc2c60947279ca842953e0c31a672a51464f94ec1968519872742d423ccb70d31ba4893a8c08792a95499fbcc28e4e53b0445ade068905e8ea858d89d27d822840de854eaf4274899aa7de62244e939459d56eb9)
(br 142
(k 7 11 0x9d2942f4695ba54295a6254a1af439917035ba9cc113329cb5494d24954aa10a75a9035b9471034596a40d4eb7348a711e7996e7714e9552a249aa8e9b935538bd10aa75b826e4b51508818ee9b90353cd43fd1c3fa9481add125e452a2440cbd529fc1be3e5ea6c28eae29c51d5e065eadd2a99)
(br 121
(k 7 14 0x618855a9646096a8908151d1240d6e2dd7207b16f6542d2a4fa56851dd031570e53e10e3bcdc97858874dc7e6a99046d1f26f2d85a5532285862169913761a266aa508da3ea326ca5a48a326c9996a959c9494e5425044b96f333c8851366f13e7d5c93728e9b89b964958d89aa8e838fbf412b2ba392b9b9fcaca6a9b2dd32bd)
(k 6 9 0x4ace49b9398f893a6f2d40c3f606419471f9aa643f53e5d8b9c9d3712a20cd353c7e72a523608fcd4b2991354fae5fa49d370f25cbf49ba8c4a8b93aade72bd)))))
(br 129
(br 136
(k 6 10 0x5dc2c4c9354e8b2479431d13248b0c5a8b5618b58ea2c4e8ea244b90aa993e88f50a7c958a1c2e1e1d49d8e90b0ce47a7c4c8ff47c74aa95)
(k 7 10 0x9296a182a152bfc43d6e60812b0f5bc2d33350ff2de4a2dd2a13f253f460a848fa554b290a5998892553212a752954e112b52942d455a9cde26653c7d4a7fa55fa50c2266a544a1368479cc894aa9412a44a9499a1bfe4a2749907347a94b514645a24a1828eae9998a556f1d))
(k 6 10 0x26b0b2561327712d1a71f4cc2e6a3fe524963a0f7354951d4cc8ea8e229523a7e896a3f358588fcd4c313250b4e229f)))
(br 136
(br 149
(k 7 11 0x53a4c29cea830ead3029e8e9d4f52e14e7512e3b94e9d419ec4b81fc694b93f45da6774e8d3538bd264754dd043a93a11e930f6839384b9ed17318fe1d5369f05b08531a5c3da0cd39a87f26c53b4e0ab1)
(br 143
(k 7 11 0x13e79a2c79a3c27c9da089727d7a830712152e4f8970e2c70855899d0625c5ab1cd34794f3d1065893e20c8f29cea27d771909d4189923cea5d96309917a4ca54b57ea17734f84b9329f799dc588639169923cea0ea994f8995d88b0ea9925de69b)
(k 6 10 0x7b2c43a9632724ea19430e6750ea58a1683a79231fa1d56e77a393d1237ea174f266adc653ea710b3a8759393e2c50b49e860f68da2e16e8b859d45388dccc93a0d234ca7cbb3ce9e9b)))
(br 130
(k 7 11 0x10b3044dd173b9034e4f327e9e8f05bd1c34c69ade5b3916e7727d121a71b13ec10ee5eade9ea71354f86324cd38d93534de61269d0f6a71124ea7d832b13e0ba9f08b3aa163613e5d6088b43d6e09d1d4de770bd9ba2de69b)
(br 94
(k 6 9 0x1dc42d0aa710b42a6c1dd0a43d36b7091a5d064f8831dd4e48c4aa7d36fd09f06b42a5d4f12e0fa4ccd53e778f84bb4e561bc4296e8b11642a6536f3)
(k 7 11 0x1164f98f2313e638eef3143919fc4194e3bc2c206f3478f33badc2a90a45d2343c85a471b0eef33aa6c87a564ac959253f63e5b4f895a3f3348c4a8753b88a3da4e2e23d1f4ac5b9dc3b8a09de3e9b7980eeab4f906a71064dd4396a6c3f51b4f9763f50625c4d92e7779c7e17351fa5ba0623c4dadc5b936f33a8d312341bf453adc9598e5bbcd0ab1))))))))))
(br 133
(br 119
(br 91
(br 122
(br 148
(k 7 9 0x994ed2d2d14f539331b16626ca72c499aaa7c6188b12aa74888b29cc34488925425d12594cce453889629392652abb04090b174d8892053916244a15662728b4a95523731116bf1314994f45a5532c9)
(br 140
(k 6 10 0x9d2248d89ca2cc146cea27c91122bf29d3a43cbb4e5122ec55cad2fcb275a6a649b83dab65e1acb325e5696659a688b2aa234754ca2e9b29c1bd3e87ace6ab1)
(br 150
(k 6 12 0xb9a0a34488ad025e275d4594e61ce5122af41227175cc1414e56d653a15d9cc142b68686d051244c3ac345697650d2f89c1444cbb2cd36f2990569d5165e5326191b2ec569d43596698a262ec9)
(k 7 10 0x5cd34a5aa30718a045a5d8b3989cbc6498aa18890ad4594ec59cc8c3054b5460e1558b933350a75ece63614f9ec6e470d17a4d491a1e9cc151225443d393a94e1d52b2314d3a8934d8933054e4ac6d320895a9169b0bd5a8934cc6c54d3659c5d9331))))
(br 94
(k 7 9 0x29c0d7395ac749c8599e583290f20f6a713ec1948b56492d0ee4d97f1d4ccc426c268ea950754dad417e953ca9e720ee5b04d2da6c35afc8e976954cc34324aaa4489a7e5a555314347521a3249743e629d8b886a4d322349317e3c91b390f29f43d4eb9)
(br 129
(k 7 11 0x62cf49ac649e899172485130518a4aca6632f16a264b55f955538a5598b50b12ca9c58accca1624cc655a046a62a787ca58b4d0294bb82a2429c8b3a83aaaa8b82ae42aa8b56b245c9550ea7356898c1535448a5554bb86a66422fc990a72ed329511622cb61169d26592ad0811d67a6485fcc45fc3532898e93d27a953165343)
(br 150
(br 98
(k 6 9 0xf25c94da3976505179ca348694344955434d2a50ad28c93448915c8ad14e8d206730510a1034111351c5cc30b260a9e7214e951dc592257729)
(br 134
(k 6 9 0x7534834d663244a942b4ee296822ec5ca744f97689107aca329c9d66a9907726cbf0eead4c856976a3aaf794487527ca1ab5720bb1e55b5113256972752ae55e2e61a267305)
(br 92
(k 6 9 0x41d195042ab213a9435566a1d52a9924245cb305037a54428594d8a1a2d5a75414a18d61d4b222d2a999984acc44e89b3ad562ec9)
(br 86
(k 6 10 0x90a2ceac923a82a721dd3213a16d553aa2d93430458e7193aa0a2aa5b4c88288b165458e7553accd176496444838b2526b3)
(k 7 12 0xea42ca4c923a2159220f212060b310ca3a94a4c8992c8a50ea990ea528a34c986895f88914a6511a215325953834c748ea9567191198ea521d52964898d6422460a7d4a8ec65292523a916c99988e9d430633295388b28c4f9acb28a78ecc53216340ce4991368da0ec90c126576304994fa3a2af1d9cc662e95)))))
(br 157
(br 89
(k 7 10 0x464ce4392f172328e919096893399207625a253e6f0894fb0c8e9195689564a2c18660ca67a06f22e9758ce51d86848a3b3314a5894d4ec5c43d4ac38c9a48c90d224ad0b13cc662e435190c98dcdc8e95a64a5d16465370658cc3d8693)
(k 7 12 0x4655a4a98a8b1ac474ad3253a5d84eafd162428ba184ec34177558c850d171d86a5432516b908b94b14d2531334e932232264c98ed545055d8ea43430a544852a24ef0d56929629cc8693a0694e90d4ca2d121392cc749ec850d4648ea428c8992ec89869dd5a1dc44c852962b0c9996a45cb52663298a1a4648c9ac4acc425e2e4cc35720ce4ba370d56858c349ca430513961ca58a93))
(br 73
(k 7 10 0x2369492959a24648c959ab43aa2e4c92182ae4649322b7054bc21f294ac6d12265055ccc4448755c89ccf49ea044f6728994939204b92260ac51722b4954cc34474b9aa85992b299e89cc4c448c39eca58a252951125c9292652a6b065256524e5358bace3209b4494f052725ce6b1723a2b4952e4b64b8ad12b1d8da661b57)
(k 6 10 0x1139cab43253956c744c9398b90545c16d36998ec3461a6a4a93d2242c6aa4d4951667aa727a4e946c362ca42243a932a709f1653aa330cb39a8a72e4ad2ce9a132951124aace5319)))))))
(br 97
(br 96
(k 6 10 0x2530f2327a833c1c4f6535744a7c8684fb265a29632ad23294912414bd43a84868854d6620f54c97b3143646294992f65a534528594ccd6324d45ecc444cf652a7)
(br 86
(k 7 12 0xa1d054b2114b0510a0a231a96c31d25b5914390863d0e5a284b09de3a4852d25b0786a6455e7a1223148950975230779ba4e0a2435527696c3491bd53224ca158ce4aba5a18e3f8893bd0e3a41ca19dc49cf642c902c96a7ad3532142a6c850d5289daaf1d14f4d3d56319)
(br 131
(k 7 10 0x25a988b19ca844e50ec525a9889cb166aa7147434bf4c9922644c8bb4fe730550c847a98a2aa7ace5420a5aaa845389ca049ccd4c95fbd53219298a249c93e64bd4296aaa109aa9e72c542ca45988d26a991663ba965a27c52afc4d67e2ab35aba9d0a2c45364286a954319)
(k 7 11 0x16af50bb5560a2c5eaa112d41576252776284f922770c594a32675f8c511626f0533a844751950d5c4357e1292ecee5fd4542bd176629295f94ef5094a44a394e992257e4a4a1aed422248d1766962cb672a3))))
(br 100
(br 89
(k 7 10 0x8ba7c1132d5c855cde8917244a4e7a4f5ea9725a3d41ea953793e890aaac26f9692d8b9fd0b0703e99d3e27d4341cfe25c46d0a7aa7d6220aaba5d1712f1b49ab415c6f7a894a2e7f27a7a9bd2a3d4aba0e7a9bc113317ac5d3ec1)
(k 7 11 0x4ba0a25e5ab904ccb52a0954ccb57226c9f25296a65eb0726227dea2628ba7d2ac109882dc86aa9b5c825a995c96a9b8384ccb4969ec4c83ecb5213aa6c224899d65a909552271f9c93d2771d132528c63f8eb2da1a2d5ac70bd172853d60e4c4f560844a7c4860a0f70746e5ab913ef54c8991f4484fa8314390a3a8193d44c3ad5431cc618e891d4f7439692d7aa2d5abf))
(br 94
(br 76
(k 6 9 0x4b6530712e5386729d3620aa12560f3114e147394da0f0d27247e6a47e6241e52f51292e5314d898a1abb83b1c839299784b53f94c1c419471b538f52e53abf)
(k 7 12 0x4f4a72c412aa79eca4b90a7948a75cafc2ecb32d459c5c599069a9fea79c89127c4f98e539ecb35c81f542bb142bf0f252a9c2aa4facca74aa16530712a27cbf2edea1eb171eaa75085aa2e9522e5aa84a70fe45d6253acc3d52d4d4813a96a53afe7227c53afd72a310f9489a9fe4362e7f0969a9fea79c84c65295252a1094c5d2a9f03ca567294a9d76c1))
(br 88
(br 99
(k 6 8 0x464a108b2cd0a509eb071424c96618d2e4387aa06a73d88e9219788718e731f105b69fea121a8cbd516ad)
(br 89
(k 7 10 0x13922e9721e53506438dea713986a7a7a8a78ca7c5094e2749720a55652a7418674890d135abc6494bd53f0708bca5ea2149a93d94c7c45e6af58d84592921d4e19e2f1f9ca8c22e3a45d1dac90512643a2c4294255527179c89f25c0da4745a1c52927178cab49a95a29d8a4142ae9f428c54d63f398689aa16324d41f50f9ac65eac1)
(k 6 8 0xa120ab92067a9720b533ce542a31354a5ea0fa7b21a9950c1c8f89f7ab0420a7aa64ce3d60e24cf58b85298c29a4c7aa652ead)))
(k 5 7 0x838bb4cca44ca4250c8fa663aad2421475594b14a2aaa2b69a2aabf2ecb39aa3b19))))))
(br 122
(br 91
(br 89
(k 7 9 0xb929e3629cc33265a27ea794c1c2fd22224b1648c95684169eb9082cfcdf13a08698d32ae9e91129225a69f53c9c4c529a79292534d3f4fe568811ac671624497297182415122357211285589bd3e0fda7cd41fe0f2d025cbefda7ca48dcc593171194c62e4e45c913354c49ac654f0f)
(br 95
(k 7 11 0x952e4d330c1d4a724e6b9c92f8895506b4cb4c5c933439a846d4669a64c9988539334f16a2664e4e66f530b54893269cfe52bd0bd1d5194886998689ce5021113aa2c3a90a1d522a75c9311224d0ee4f87756a744dcaac9d4661a26754cc34186c99483a94f4d8781d52998a644c53264bf64e26ec92e49bca65f03)
(br 83
(k 7 12 0x414990893a88b1a645a260a588a34cc9c4891b4c9164ac5c3a8995daf41bc458c536cde061221a6b982932770ea829628b86911123291a6994a8752ed7b3f21a819261130d69935237312266f8b8c383a7c133318b9194c6064c57b0f)
(k 7 12 0x13e6b4bc1d62215a752f5059c96a272ad4cc344596ac721a13f4d358c94655a4a58b17186186c94c62e264c334e1a09194c5c48b1d8a24f0d17a86a6427cc596a1b175cc1c4de0686840cdf3f20616282a24c9aecbd162f498a8243e87034353224d231bc3258e4c5292b4c981cbc436269f262466070f5a8ad324a6c0c64cbc8c90398c3c3266251c1c96a324f919172449292cd54c597c4e2e9b))))
(br 99
(br 86
(k 6 8 0x9c97483a268130c5c829d732dac8b988a32b11310ef2d446ba282811ecab8f6a09d5362ac7b4a896a630747c44c4d3ec9)
(k 7 12 0xb321aa730c4be8689a3ec92867b1424a5222261cd4e5ca7d624e427cb55f94e5c9ed7a13ea76189727c4fafc55a2e27d6a9b1721126f4aacd9307129509725988924e2266a94a7d4e0935ace5292529b2fc2865227cf2a72e57a252a76189f2fc44c33c7d264bacc173358b8bd5aa6d92fd))
(br 95
(br 94
(k 7 11 0x8b13e5c9d43ca9c4f8a1172754596a2e54e0eb39324e3070558f64fa9cf214f3913f29509391165aca52222d92fd093a2d2214e48c44811074598653cd672444a75c83ac9d3764a8c34e8e28e6a28d92186224e4c99488330c8fa528dcd44fe724f89f94c454e4c52913e27cc38da5f3525e87a6a94c453a99)
(k 6 11 0x30498a64b9182b325f031325c85090248d3ca72e4a3a664f0d1119a9394a511509114a50220ca710653a6f0d40d32c312a10737a54bb598fd1472f0994b52951cdc15675a79357ec9e06c9))
(br 83
(br 94
(k 6 9 0x4d5764fb0427e6a94bf44c68e44430e7f359c89ac5c9a9359fca5764c511107354fc1c608a3306724a5111e4c11459aa22995dc7c8d84ccc5396089ad3c264b99ac7e230f)
(k 7 10 0xc159c3c0ce6f5993f070c1a38a7cd4a3c360e3f51141d221fa4348fcd6361133583a144d512c14f846489609178dcd61eb11824c9112526f29e3053f3559939224b11354fa6511868112c19aa7c609358dace1e3f446932569dcb310f2592630446d5616d12999aa7e2ec3))
(k 7 12 0x5e992618c328d1b87acc5884cc7d7a162c51bd870d0bd3260e61864cc45897a1126f1fd930759c5c2aead30460a8c6496a61c6d6625a7ec4c8997208964cb45ccd6ae4a4c9254b98d85ccd5297eace2e2548fa2eb922f1309aa1b3345d623057a112850c1419844aa267d2d418256d465a9488598c5d92b3042accad41b0e0e9f)))))
(br 131
(br 94
(br 92
(br 83
(k 5 8 0x5fa8c3d9352dd3644d162fd473917e9fa1a4fd0d888bf53d399a9214d5fe830f6419669f)
(k 7 10 0x830f345936c708b4eafc3fadc3cc839aa7c489924f87f13e27d3a1e669c34ea8b5bd3c274869fda622c9b6384593675132458c9299667f5b89c8ba9125ac91164348b4d9d44d90d418c62dd169d5f81f58e7b16645adc4ea653f331e6275921fd3e26d8e0a31ecbe4fcc427d39869d41d539326620eb39869fd6f17))
(k 7 11 0x22339324538a72cca40e4b1121a39217f8b588cf672182952d55594a844096e14f530ff173c82dcf29f182bb9489f1fd93310811e414f5f88cf44f8671954eb19cc34446721665264899099aa93f291564fb24205353f49994992959884cbcc6391145a67392741ed466193ea75082d4c33a87953ce43cecabc88327d4e4ea661abf))
(br 89
(br 100
(k 7 8 0x26661a148f98eb510a8887f3e9115aa544a96a16a893b89a9f4378c34fa250b312422565a34c25b173fc16621f4c32d67aad242254b59e88ba565a22f2d8285a98f1f10a255126f11199a2e7f22e51a7e6ab9)
(br 88
(k 7 11 0x4648cc343f9ff2d07f489e64e51956a148ba1aa123227e520b7aac5c6f2522b5198ba7e5a2334588c4c4d53e2b425b214d50d4fa166661a0c3cc6f8b98e3cd6e4d5054fae40619aa42855ca1a2429aa1a85aa8429cc8908596a3e88c3522414c120a4fe429aa1a850a3348d342a44445562144294a82a8482a24de679c8c1155509174842a8ce44cd6324e55946c5599d0586a153ea7)
(br 82
(k 7 10 0x10548414e8590ca496a42ad04e54e79224ee1e6aacb422d1796ce52934b141869127c8bbcc1c62e539e6b229c1c62e539a429cd24d0ee1e68b17e9134b1445de6618a782a26730d159534e2899595354e348ad2250a5652950845cd24298b354467319)
(br 97
(k 6 8 0x13a4fa249c9e6c523262a346293e79860a24a1315032918a27d123489d2b434b145f93e899688913e37a9d430526a26b194354f11)
(k 7 10 0x4151112b2926b172d49c9e63150214262bce524cc9d29c3c8d253a5438ad622102ad122a12e494a74c506f50a9e0aab09f8c84e5230d40834a565231437a25292e44895a629125cc5e0a272c52328d0f362ca45698a4489f5cc165a434ad0f34eae41a666952324aa1a4fa9e22b7)))))
(br 99
(br 98
(k 6 10 0x2ecad4088b29cbb2b5430508ba6a811028d968458df2950bcc15a94a9dfe1bc8b79a947f89145c8b96adc4b9562851f4586f47c912b54eb1)
(br 92
(k 6 10 0x508869d6229f04d9d60a8893f0a68b26d32b713e132975d89914cf641485142534587b15a7353ac44b93e12196a0a9acccb53d89f26a96a6576095113219693147e6a9945c8fad536c9)
(k 7 11 0x122509324e513538712545da8666ab0224f70d52850a22bb4f888a54264fea155bcc4a932c903b9d65a0a14cc84799870d0c3a6c654a46461885065a2a84be47d4f595890d1134096e29d6227d87390b70fe3bc365a2c47f50a660a29cc321a53986790f34a94e99132264a75296229d8719888619b505485312225a9873d22e3fc7b4c43b83bd96627f2253261cb592ad)))
(br 134
(br 95
(k 7 10 0x79a54a7106c325a12a5ca65e610a9ca044188996a6587350b99c8c3938c329cb9508799069914e5c8b95b93961a2c22506539729f96c144e94e5693e22c3c8a651a544d8f64f82b547a8ccd16b93a89913283099418755ca7c1ec9f9fc754ca55e651c83099b5a9d8711)
(k 7 10 0x53aacb11624d44c96b1179a7c29d5608fa2e72c510ab9222a758b4c4185f6289f53b0c1173fc14ee1e73f6289f932775c837b0c564eef30b2ab3053bab42b33969ae479986538a35ca7e5a264a71325f14e9f11653855cfd321659f89b4fccc9f8f34f3aae622b7))
(br 139
(k 7 9 0xa14b496adc4a8999094d8ca94968a727e422dc9f8cac436a4230c30cd33bade63052622dc61a7e5ac9162648b1538f33253e26a58c9527e5b315bae425a8fa2d6217d862c4c3538519bc4a86f45845956f330cee2044a916691867797cb56ec5)
(br 144
(br 79
(k 6 9 0x1191924c93d428a78fa246490a4c8998f8c988a54898c353a8444992222634c8c922c995b85ba64b15389fdb43250a8329d86ad0fa5394d12a994166622c5cc975d9f6223ce3e41542b9)
(k 7 10 0x14227cb4d3050a6428532f35fa942e52e25a27623335f94eab05d8fe44cb455437cc48996ccd7ec910a9f8c53b92953828c7f5f93c42cfc774c8b988adc8f942142b162856ac5722c54e315860de2da44b925e7fab43cc75162798eb435cc456e0a750c14488995689ea26ad88adc4493256a2218a814149950b0d7e8b))
(k 5 8 0x8329c4194e8923296919888f38fa544ce5a1e68b8892d0f6519e7113ea620b55dbce3eb9)))))))
(br 134
(br 95
(br 94
(k 7 11 0xa1799463f4a32dd166185912a911e4ea083428593dc4429adc444f651a854f3910633852a0b3950867519471433731de62556e30c4e4ce41934615389ac453a9908b29cea14e4fcd451d1e3614f357e851d1c4ca74a393ea714e3d927519d62227c40ca34289bce516755b8519f44ca75e6b9)
(br 91
(k 7 10 0x264b94b50329e619132e4ad255322cea79a41650a4f8a34aa654e1e4b922656972994e84c8d33ca9c99ae453a2613989a64b244ca35cd3ceb1111d34c37acc294993bb0e360ef1b798f313279cd4569e69cc165a3ce0737)
(k 7 10 0xa78ea6294e8dc9c2d63e26aa0c7d5623b3713731d12b552888d0c88c4c1de3646d1d50a0696cdc9b9024f85ccd452d75413b8671dc338ee4f4ac7d32f30998d9fa13a998892d1330314f10a9f4cc454e4642b30596ce4314ee20444a950a1d4812955a22c5394a774cc6c1a56628cad28499294ee224a18ebce6ec3)))
(br 99
(k 7 10 0x3cc79a948f88fce4ad53ac4568ad89850cf6ad5384ca6ca73f57a0de9f26d6e27de6b912224489a3e6758844ac4bb7e814a879b9138f8aca85112fac55a08952962224b18e8b1568c3445233f5b92d0a52c4ff370a1829438883f9a4790c337a254a4dc5f58cfde6b3)
(br 91
(br 89
(k 7 11 0xad06f4dd873f1862f54e9f2225ed3c569e62b42f66f390ad9b8eef30698ea0a15b2d588b95e97c2b7578e9e66f9f837cd42146912a6f9ccec798799227f9caf69e194329a44a94e7946458ae4538772aea7a268537a253f17)
(k 7 9 0x162851dc4992d3cd360f34725b3953cfc2f69e12256d3d3213e4caf416222ceb45a7c462644426e2275222ad0ad116758897b4f07949a7d4e2f4499a634e9e4f97aa71e65883bce60a1fc9f5ec4e2eb9))
(k 7 11 0x162172b1518c32f4b117b57608952e636172b1172bd7e8790a5899633914a24c694aa245eae5e6b32363f44fc6d862b4b327d1b09f4649ca6b4f59d5d624e4b95e89f1124d455c44489394f84894d571b42862a1d4618a2266b3947582b307930432ac6725caf63ea7))))
(br 137
(br 95
(k 7 11 0x324f32dc7e8c52baa19781167596ab4fd445924bc3241d5569996a233f79b1c5b91109ec44fd2b69e1e6b90ea3cd12ada0c7d932114e444b7948a3275924a454d6e79094add2a99326621473926431d32f32744fa9d421fa889315bc9c7e9e651ca788896a0b55283315bcfc7e9e664a225bc8572bd)
(br 99
(k 6 12 0x82a644fab49681f9371f27d5a23e7526622265177eb249793ef315a4c89937a5e2664b62e6b4fadc539327e96e7989904dc5cd6b74faf419d6225e8fa32b1568ab24de60ab37cb49312696cbd6ec5)
(k 7 14 0xb12f4c9414969fa4c5e660acc598a2c457a2b42c58ac117a11f9cac58afd8ba9c96a2227c2ac6b2cc9b27d164c94f3f5e89f0753f923194974faf511908fd414a6a5e598594f92b2d20a1372f9689b9087725e4fa6e62bd8b92d4848ca52414204bf2f4991908d2f8df390bf2f96c5d8ab7)))
(br 140
(br 95
(k 7 10 0x53c40cea9914381a9c4cb1c4392e21e0663903113355a8c718288c0d4ea504c94629e23354f8ad4456681b0c29642186a55980954c9665e9f14ab39684aace2218a4483a9131dae88b56d0c112992d6870f0b5a68a556cde06b7)
(k 7 10 0x58acc21d66ff11f40c4e54645d0f60acd62a70a6a9d62c722e4bca56382c56b0f8184e65b1729a4a44694a3bd35fe0f2608ef4d87c0d4e0b19c94d56cfcff2aea694d127356192908da7cd50353c3d66b7))
(k 5 9 0x79cd43057679ca4182a7949e6a512e26a22f39519827eacd4e13953ab58eb1)))))))
(br 98
(br 130
(br 97
(br 119
(br 148
(k 6 9 0xa165c3c1267aa2546146cb5886f0daa332d43391074e8b752852a3c81a8c40cda2cadd222dc164a234a8c818eea5448bf14b0750c942dc67294339a6a34892b5892121d42fd)
(br 173
(k 6 8 0x11e498df390932c419ca746a867241c83cac839615baec83a5ead12634d465bce513211515055a0f3073f6b208f1fe972f3f69317)
(k 7 12 0x4e44be72a1024e2e91a867269050ce62e292ad919e40938b99d464bc86c9c49c5d2356852e4a1a673175da2441c92adca4bf5222b3073f4cb958494f244a3c14b2544add7629c41e5e177511e43da2cd2a19c9391e418c7f21cb725a699dd12247493cd2ca4a72ac9644be924bc7f9cac55b33)))
(k 7 11 0x11732cbf135ac9339c8cb143291962b72d3d4cb97a26430716e112b77ac0c5b9422fc2fd43392c850963390913ba9c2673950afcd22063badc4788f3bc1c34856c9cee3ce06bf44c3429e8d2261e10f5ba25fe2445f9a42b4f35f89321f035ba261a7a88f1a44d4f2448a734cb4f503ca354e4bb2e0eb3))
(br 91
(br 92
(br 153
(k 5 6 0x3bc32e728b1de8187ebbd264ecef434ee9121af3)
(k 7 12 0x49421b0f5998e77832cf587acc32d661bcee892e88b31c51bbceb410937798f2f0fe3786f22d12126a745cf22728b3aac489887accc7928b35383d61eb324a879ae938b889bbc8da0e778f589ce477a06d745a342ce4e898c711ab3928379dcef1463d56649d041bc7f59a3449ac62e2ac6b8b3838f540e2677a3444ac5160772cc93a0a445992645ac44991324dde3d56681a354f47))
(br 68
(br 129
(k 6 8 0xef0f6d71de89cbc2b5de234aaa932f89ccc52627172623f652b50bb779960a3b2c3c598baf32b8cb3d8a5ca4f319677aed1b25)
(k 7 11 0x5988d8bc1c43d17a094317f333dc3443e862ec2352f5da74ad99946ef1666b84b91b1722cb3898add05515244bd2e46c94a0913979628b24645d13a091a58858aaea4c4e5eb577a4c5a92f35c97a8f0720e41d1b6bc351613937c4d6625f498b89492f89a468b246b513183a5f1777bd46b88b1bd664cc5d8a592f2f56c9425d5a6bc8c92c3ddecb))
(br 60
(k 7 10 0xa4c3cad24a9a9970744c26b3b32e0e25ecb89b1c26d254982cd1a778389b89c5c8b89d26cad35e4a2c4479372f12f4dca627032825891722c9619632e727b12665ac64e29c5ccb34ce2e50cf387d04ef0d11e1ed224b8b1116ad258246ad45c0ccb3089494c539970746849c3d174bc29e1e8ba34eeef)
(br 148
(k 6 10 0x11aef0ef22ca79087792581a9c92a2cda4947a90392a34b29109d164ee1665946897bbc77d043bd3a6589b81c94de32c839ea89997271ae778ef136cb2ca351640d6a8112231d6a2d48b29cb2b1)
(k 7 11 0x91a3692877ccc9726cf63d44db2c40d334e86f4d9de5e811464b8814d89b16c8ba8ef54883bcb69122c9756ac499a2e0ef44d1b1712e32d133bd26b54089316acb5884b8d74cc9726cf632c7797a043b89b659131deb57aa341169b65ac4b339)))))
(br 88
(br 99
(k 6 10 0x6311e539337a9ec4e6264e445ca6562860efd0a125e9325aa4a3e264e61af3043cad1611ed73fd4e48c93c35133d41af5f4bcef9c9fb2b49b2c44c48dae77a272f12345b2e9244c2ae2ea132e72ad)
(k 7 10 0x10d41c53b2c2ad4e46c24e72a78b8a722e5c94ef532e0e32dfeb31267f9490ad49ce62e1fa56a4da6090a474743a8c7f93391a3c3ca1e49d2b3395a9365bbc32e9294903272156ada4c5d022468b93949a8c49b2dded7))
(br 85
(br 131
(k 6 9 0xf514ea12e41e4b96b8d322669ce5031707b4095322e53d64f25c85fa2c79a3cd30d1023c8e25c88d968b97a8bf29c53a1e79a3cd2b30f394846d5c3cd33929ee720eea51ae495e68d3c879a3542c7)
(k 7 10 0x29ec12b41e56653c3c24f4f3c9e6c710249cd2bf0a78792f638284819cc9c53c3d7ef507aacc2ce7317538b30c194c0d7e2fc286720af393c8a197ab450bcd8f1317208d5ccc5133d448c9392a267aa062e15a22de67915a79a061a44c4092f3cab489bcd8ed7))
(k 7 10 0x31c5398f2912145c5986f5f86f5dc95121ed2f48c34c5c2ccbf0debb4488f34c969217e5d9bc1a5fa60a9e52ef0ff5990d0d259a07255f86940c86a2dae21a89a2c1dc9111aa19483ba347b3cc958ef3)))))
(br 121
(br 134
(k 7 11 0x7726c4e9375320e6ba823d8b341c92afca4a3ed734aac2fd3ac317e35cbf3d859a0eb708b5b956d731c5a451e3e51d1f6bd264abf3482dadc4de922cd031dd12bf6187b16e639ae691ae1e4f635cc72dcd3172b60d3175b9375fb0eb2a5096b0eb243c49a5b175b88b849a2682816b84595924e832b26e15b3fa494f1173f13745d667a5cc8c23ca15cc5d8eb1)
(br 148
(br 131
(br 99
(k 6 8 0x116b10b31ec46a3e2e4b4a14586f06b3c83d9bd13032864aa507d1dc9697d1a4c5252064e48596a052a49542ab)
(k 7 12 0x810ab28502c3478b123e34d42ab6b85944c46a04955bc5c32ea62db170de24516cb469532268d558468d3170d28fc954a14a69494cb6191758acc103255595b26b371022848952c95866b92512f25e6f92a940a547a064ac35f85f2543b91e0ba8b3fcdc4092a61c3c48912225861644ea246589598986794682fac656d639ba76059a6aa33799a34c313622cff5340c956f03))
(k 6 9 0x6930c8d59adc2dcab24ca18ba06d703b9252d50eff598ab095a1d66ff8b91714abf17e58b5e071f16f13))
(k 7 12 0x892e4ff45cc71178f84097f1f8182747959adc8fa061e04ea247908b4e936b946c9416f035c89cc9502ab102c383cd41a48b8986b9ff1f022d2a69ac84a89534d649ba8e8fce62f0744e5a1668786f2fd1f83830ccebf2dcc71af4981cd64aa5045a841f4fe2d51747a4d8e2cd0344c147390b216547598bc1e5ab1)))
(br 127
(br 88
(br 99
(k 6 7 0x96a32ad09329cad8cb2c3d956484e6196912b56707117126a795833c7c9fc1e4232ca714e832b632fd)
(k 7 11 0x3ec61c1c1967ea9e330309330c1650ecb0875182cab52ed39086598653d1c41cfd61cae52ef055c6c8bc1c16549438ad55a2f1f9684b90e2773d778a7112878fc6c5663efd1970790853c6cfd1967ea448b8fd53cac46cfd48bbc214cb48c1e522144b50a45dfa914ac61a2ead0c153a2e57453cadfb2920e30ca78d8c329d9660cd632b3))
(br 82
(br 140
(k 7 9 0xbf16e245867715a608daa708f2dd22b309119cadad94ec70c34893b0e661c0cbb5b98222ea33063f350bf2de0611a91598b716ebb19d8e31c23522b38b8b7207250d2fd3054e13f48c94fd0b748acd8729)
(k 7 12 0x8dbbe5a7e8ef31d1f23e8192847cce87c966a8911714d99a6a17656a8f4d8bbbc45d4660917a0c7e5a3f6424ac59c3c9aa57171358d8891a6379a62eef09147856acd17a0c7e4b49146244a39285dc0d1706933a9dfa4acbb6092529cc30774ad4f1b1253f5229597717778c3186670de63aaa2ccc718ea147e4a911665188f9432529850a54c72cd4e61aee0f29))
(br 97
(k 6 11 0x485253bc59917778a721eadace3223683acc839965d883aed6e9d20eab40cd4558bb5082454ecb8183ba1eb741c5b80fe43cd7358ca454ecb0cb83a0566534fd1fb171765394650c1ddf29)
(k 7 10 0x8fa4c950720663966509821fa6097681075a3853c0cc75d9a63e18ebb83ca410347c94c15d9f63052924a60aee3218ebb83a345d859c961e0f3250cb598b353c64a4859a2f4992a048b8cb8390331e32bb06594f0314eb38c8b37dc3e6a11b252d44a9de4650346a9c40cc78c91731e0e29ddebb16a53814c5946acc29d1b0392c3e52b7))))
(br 119
(k 7 11 0x1eaa3272176b740cd43f6b24bd251a63cbf692a520e0a147ce61a126126a399d43397eac45089d518935b848d6ca390252962a125626a5ba3576f502cb4c675383ca9cb19a9025ba160e1a749079a4a947aac44792b5886752a85fb29)
(k 7 12 0x8dacc9a962103352c4be21442a04a521a52902b112e4a65625cab9c87715b55a05773547c1c879ea4e61a20428cea40d2240ca448976a5137478beb18393503c9fd4a7715a2f8bb2b452aa3393f92587a05f612e3f4fb434fe9103ca3d62ad1ea92a530f59adc9488d0fea53b90f2448788c91992a727e9fc8f48a94215ea839fa10d3fa447aa330f5bac566a7)))))
(br 88
(br 122
(br 130
(br 148
(k 7 11 0xb51dec313e2acc327cc95989f41d8e23629e0eb35b8b716e61c1c339064fb2dde851354f8cb30d7a27ca1c0d6e26cb74d5ae16e5565e2dd4783c85de990cb2f429e7d659429f13e27cb7a787f2dd4e61ace0e23c89a562de9eb32858e26b4f14eb331daf11)
(br 153
(k 7 10 0xc1236b313ea711629d7a0c96185dcd49aaa2c98ba3d6643488a6c86a43270855988311d97354fc1c9a93542864acca114e7b2924ad7264a3e220f311222c949d5a24c151889e4fe9f65b1c2cd0d1864cc860e204a4c3497c855a1160b24fa653b21147a4c8d96086a2683792476932582ef)
(br 163
(br 91
(k 6 10 0x459de4bc5c909de9912645b24459de24299658ef27dae89093a7cc73584fa2d9624c9186b90a2ddeb911324d121ac8945a9c48a922157225c4fa149d23489378b9224939dec945848a1460a254eb3)
(k 7 12 0x8d91783acc46c4d62218e37171358bc1d662434f4d49ac1d969f1274f91b26b0732cc159a9c49d4e598f608b8996653c9d5a49d96c710a568a7608834c88bcd48399721b489f2d41fd5b176491b45c83923659fe92d70b383897a872156891a0cbb24eb329d821272704fa14ad4584fa748b4cc84b488ba4c8d96ef))
(k 4 5 0x1825253708960bbe6b17))))
(br 136
(br 91
(k 7 12 0x9b136d72b429e8e64890a467f4bd5a8b0c9899171278b91f135c84a62f134d844cde91a2c918de99658932531321a9ea53235392746c4a54f1727a2931729e53236ba7c1967dd1d7225f4756b1c43e3604da488523573171172c9175cc84a794e5254f1924b8df138bc9e8e3246ba9cc329ea39926b827f4da4902654fc5e52b3)
(br 99
(k 6 9 0x3da9c20e3e4ac7dd1cf6b91274bd26244939e53ecb07fa49274bd0622e8f2156627c4295d47c46d451f175c875574546665448b93d255ac908f9588350899a3d5a2323fcad4ec3)
(k 7 14 0x136bd22e51d86b304d592ab1494d51f1759846a3d870717217223e271741d3649c7d13549d921e426c60c9e929ab2667070592e4fe3e8c13c95d07d4d8569e4851f64f4915b3ecd59317599271474ca670765a7c8ba1e0ea30cfe8fcac65a7c4f51f9a8a49e64f0f5ea9c107270fa9ba48429067d9a89f10a6f26a27c7f26e927d0be2152726c428f27fa4c5d66d7)))
(br 139
(br 100
(k 7 10 0x5bacc53c44c7d66ef0b331cb7468c742ae4599ae31cb789851b5c544fe5ba26b315147d662b53e9b18e1748559ae60f2d0d7057d02b3a6c4d6e28ca49021f4ef1ae81a6a6c2de9a0feb74288f2de264cddeb38389badc2451f4acbe2971f1234f77acdfb29)
(k 7 10 0xfd1827ebbc4c8997e8991f5829b17209394a841e53eb97eb1c1de9ac1e5226a7909f95ca5fa27ca4cd582b307e97e0e11ec72dd5a43cad2dd6643c7eb1c0ff291d5fabd53899a5290c1c09199e52a1959764851956bf5dec3))
(k 3 4 0x2dcd72526b986ef))))
(br 134
(br 121
(br 107
(k 6 10 0x1e55a44c5c829f44b90665a0a9916a14a810b6419969f999170798893275294b58fa6c444b99993223c81a256ab70a59984d947178f80bf33569131703cd1622829f53ed3)
(k 7 12 0x9923e4de2e4cd646393645d6e69d246392b41ca4a728893952c5ea241c27c978f89f52c5d3631dfa2243489744b0c4e4ca44c5d6eb304dcce0e27b0f5b8991053e916415335116afd16a0eaad4cadd8ecb0d343d2e20b0745cfd4f98e22d170cb459362f9074f91747ccd6eb9))
(br 130
(br 153
(k 7 11 0x9f8d847a7e22b3032c9e7244827cb269ce5961d49ca2ead1969f5cadc11eb3888852b49cacd6e0ad9cc9c2655ab765b1c69927508a8ce41e56e69d262213b4194f390658887f34d0a2227f34d5a4456f49598a89361e56e9f6584b8df3534c59aac938cb9aa7c6586317d0ab75cc1c17717608b7a189909f2b693174860e44c569476593b13ecb30d8215b3b69c9c204935696e69856a14bd60c5e72ef)
(br 163
(br 119
(k 6 8 0x14e569215cadcc11215055acb2430714e908b714ead89859a7c9332e4e44c44d5a93292b9a8ca4ace2f39)
(k 7 12 0x889492e6369f8bacccb16665c1c65b1c9589f8d8b98b844c8332d3e9914f88ae4a7ce64ed718e0cf17044ce62ea322ead14ec15987b28d1349c93865518b9256a73dc45ae14f2714e4cb5d0f6594f166a71ae524b959c5e0e7f040c9353932ad12681a25ae1bc10e49a9cca79103524de0cb2d5250353a256614e6504f9e54e1e532ad6580deb342a2459c1c5382da9c6b45ab572b7))
(k 4 6 0xd741c445075989341ca4c45af1722eef)))
(br 136
(br 91
(k 7 11 0x14745c0de69c1cea13f2741d4732b2c529278e87dcec87a394913352ce62eb309b13ea73a891a26596668ba3c34c8cc5d3ea714e4e5198bacccad7034d2353a92753c9320a722cea5911621d4e792668a1e54aad0911e68e6b93d091a7a0f4722ead06f59b5d0a16c83a2f3905b4fb5c539161aead2d87d9ae53d3d0737d1ceab9)
(k 6 10 0x137230cab308559827cb995a32b353c5c5c94e07918e672726d3e0b3106ad31a3d870706507f32d1d961d48f87fa3a157229c42acc4294aad61b1cd7))
(k 7 11 0xb329c32b2ca18b35bb1c53919598b765c3c08593c6596085569433b2f4508752c94732b2e72ef18e41d5a5382953332adc2256f1b41cfd599190a199c1c51d0a2b52651d433977899147390599cb4c20f590871fd473977a84a720e7e827ccac141e9208720546651a6778ca859cacc34e36256857e9591673583ae57b17))))
(br 92
(br 130
(br 153
(k 7 10 0x9f04796609732a4d3f17a4adc15a32d256ec7064cd62212d63966852f44fb2e4244459d0c6386932c8559cd45e8ff1bd66d310a90822d0a8f6393e21566b7a4c1c83a822dcd317b139c869cbcb710a126d3568792156f171395b89f2b59723a489d2cc1ed5a3fe0ec70653d9494294381adc27d162dc9f4eb2c65b4e42ef)
(k 7 11 0x1173cc9799679b1c88831c6e6a9f0b75984e4b32722efd4f8a0a7f27638659fac75e8b722ed3a4c4c0ab4296eb35392d25a9aacc8da5abd0fd4f9662ccd32dd1721a78d71a61926b9bd0a1bd6eb38bc1c13949c9c69cbe2614f49918fd1a645ce62e1266f1ec699fc95a0e56a2c8392681a9c498d305b34e568b65d5469a72214895b853656449f495a2d9622ca7839172862ca2ca756d2642ef))
(br 136
(br 154
(k 7 10 0x13d49d3e2658f1f11795a32d704bcf47fc7c1f53e4587d59d1e9e17a9f1a659bfc2ce8e649aeb71923fd4759aae6623e478d36b8479e4378c685598b334cfb491a66b885598d727c59bfe6610ab334e3f6d8bc1c156b3838bd0857facd2e0fe23bfd4e6b864a8e8b14f8ba1eb35b85997626506ff2dd8efb)
(k 7 10 0x69a2e0e6b90735e0620eb763cf441cd75998e5b97a3edfa1e6c71666388b5b8ff2dd4f070f35998ed79ea146b8b345ca3a5e8b9e6c71e6d789879acd1731c31d96bd8f8999e6c71e6b316d998452ce931728e79a2f2123e9998e5391f4cd174b8d3a3af60f45))
(br 121
(k 4 6 0x44c6ba2649cb734c8bd160f21)
(br 127
(k 7 11 0x16e758dbbc3ac1d190c72f63e16e7510ab331c65af5f62436583cb441d1f8b82ce67072c31f556428c9212ae7afd05ebf53e2658e17a59c6d217d840d1f4cd849e93d8f93d4ae364ae2efd7793347c1fc6f4f97642acc99a7afd27a1565eccc69a6747b0c860e20e34d463ed9631d3234d078bc7e3335)
(k 6 7 0x45adddefd0c79abec83842c1e5a514215df357e8a3a5a4ac69d1e6b0720e9081fda6ef9abf57b17)))))
(br 140
(br 127
(br 101
(k 7 12 0xa163ad43bcc74751132863cec7da1d0a15a8b1b42b5f6ef3a8ef10ec75aa6b3d16a27d4e10a87265423bc539329f10e4cb1d5a16ac7888779b4439035396a2d58f5d8ea6b1f1862ccef31eaa29c20c8559b0c2dd1632d768a164574fd2c85550b1d6a18e4fd2e6b29)
(k 7 11 0x242838fb1c5598613f292532d4d62e2b4bb9b894a153530d06222a52428ba7a2449f94a149ea3f3553acc5694e29c41a7aad6391d10b3d0d344442a730746e3f3559bec3f459a14ad9e8ad0d351a5e14e34e2f457ec7446d67358f8fd20e556367eacc7ea8652ef))
(k 7 10 0xa76b8a72d5970331c35d0f948aeb5e667d86bd162eb306ba0f331af17a2ab4889964449ebed8e2929ac1c0a732b2e530f0cb87c7415b33122a783c5d663ec94a6b0715a50bf44596a9a8b540c3f666cb2cc75dec3))
(br 86
(br 119
(br 130
(k 7 11 0x65d04c911399ce4659645089965c842273911240d932106d8e8659266d9c87b24cb790a648ea4224e72a7a3d844ad230c91651653c840f2d79cc5e8e1a72f1a72308b12e5387d49b4e73170d3448c730c45accd350c6198e5ba86616486327e699ec459a76d2cc866749)
(k 7 10 0xeb171fa87a068b83ad548fd142065911f40cea89b285b96661a15933d7fc8455465cf61e4f6061e48726432d33550654390332d594e4eb3d7f8819943686d8fa06a50ff3ee7a1a6fb22cc32062ddf640d8721b0a15931d))
(br 125
(k 6 9 0xff4442dcff59a062dc9b885a39fd1f3fd8f1d206638c76493918ec9888d3242b30a732e4e5bb1dff3d18e4752d18f1f8b8c716663c746589332d6e69c85ff55)
(br 131
(br 130
(k 6 10 0x4cd171fea3869d1d9721089c462e2428b16e6993ea70b35b92b4b5a717a3888acc0cab32862f510b3889969b16652c1651697888c72cd96b708548516116b759b4e6749)
(k 7 11 0x45c08bacc7e920d38fd25fe0a54d9a65b99234d47498bcb4699556484493231d93555153d799450b36983ac7ccb7ed5407544a2ca730ecb3d7fc843cd178f879206871fe698ff45cab3cace6629c4ccc329c75a4d14186b763a568191f16745a49e46393e61b267b11))
(k 7 10 0x29c12fa4c160659adc272a4a669f8285168e5f27c4c9fde6c713225a888998e9fc4594efd34dff1f11d091a7e3e2831f90a3af3818a7192a4c4c0d38bd268b1f14e1f4a73c9933d888293393fc5c32d3e4b8cb50cfe1969f23717292a76992f12b4be934113f88a731789d1e0ad7))))
(br 80
(br 119
(k 7 9 0x55653073f434ccb17634eab07949faff18630dfa05abf58e4bd8665cadff1d1334d8a3a2e4212f89cce723fc2432b4ccbc7fb2c3697a30c7fa66430794819c8ba3ce4899478b9479084f98e61a16530704ecccc31fea3a2e422baa7d1d3391b2e9305)
(br 107
(k 5 7 0x13d18e22ea5a49332d67b0704793eb59ec0c95a729092b2cc93b1e5229d1726e9305)
(k 7 13 0x30caac5c1a683429297ebfc4f9fe3f89f14a7fa4842b0e7af32721fea324e85949511e64fa6e930504fc1453e0a5abcd8e31cb53cc31e9e484bd28b495554e17afd40d6aff8f89f30cb522257d1a166a72d4c3939a64a5faff09f31eaa4ccc309f939a6852d67af30bd9492728efd9091126e930583b2c44449cd35998e5abfe7afb)))
(k 7 12 0xb729ccb19632e06ef10a2dc2156e60c3d073f5de43d076bb249a81bd4e2dd872913f35428c71465ba724ed0ab37d85bc745a8a38fce483a368e88dc848389f1be36b394a144d50a40d1f53bf5de154b524216eb331c9f13eef94a141f6879085abbe3a31d2b24e5b9a7213be53390851d4b59485ac7caeca66afd65bfc6189f18f1313f07659aef3)))))))
(br 93
(br 121
(br 131
(br 92
(k 7 10 0x9b1ec4aa3c979a93563a641ee6a4db2426475888611f44451f5f996990a896d329b9aa7c90a2e4441e64ab30f65455688c0d1e15147a658e2422975192c4440ccb928b388833a64b52427d8fcd53e8d)
(br 101
(k 7 10 0x4151112946c94a8a0a1229b236222748929f292366a7d088a6a9f3e8975aaf427c4aa364a225295aadc8295a0b74ad944aca499c142dcc71513ea7d1b3598888b1c9b2dc6384ea253f359287f1ec24b51889119aa7e1a99)
(br 95
(k 7 9 0x31c954d44aa1aa512ac920a52a223e8892547d9aa7c40889529920fb1113ea525ec94d844a7c38912a51661a47b4ab266b2524a8693eb525a4f9211432524b116393125288c96061113dd4415199a7e229b8688fc340b69f8fa224fc4fa5f5181c966a99)
(k 7 9 0x22e5a8c9929a44a56a12b179889f8799a88f25ea2c992a3488a6a94894c4c25e6a94a562e5a82867e446975112a3e8950d27d3c85b44cd64a9f18e5b8489dd861ecb730e2230d4a18f0512a92c4532ad))))
(br 101
(k 7 12 0x9a89d4ba7c1358fa1e06137a89fc9b8684463e870994f4b94463f35222fd4fafc4d4874f9031129f92bfc20444a35fe40d110bfa8bfd3213e1fd33513f6261515f8544fead2fe7e9986b1c2b58e43c87a7c9b83ccdd4311234a533f87c0c9f8997fb1e4a13f3f1e44fd5a9916a4e8f24cc3e1ab7)
(k 7 13 0x4dc462e9f1514689f7eb1c529256489b3f6422ac272a1445327f0a3a64a550a22fd63afc4d40655297a60d44f229513174f8896382867b47b1c7e81d623174da7d722227e88949440a54b99ac7c31d22509faab11f2229ac94f251c3d8c3332d512a50a140e6e8788118c4ac7421d364d5fa9f8fa657f0d)))
(br 100
(br 122
(br 139
(k 7 13 0x1251334fc1c639de2651141c226a2fd266112fd3bea28f4fae42dd7a638839fa60bbcae25c3f63e47b1c8992a17a6f23ea2b716eef4687d2247e87d196c689911999290fb113f6468f107449133bc88a0e9594a641bd124aaa2b70a8a92a0a6a611bd12c14fa6c234ef4f92912a4c49746d464a26c8d88841d1b2d04bc951b515184488f46d444499dfa1351de6f4fa2582b3)
(k 7 11 0x479829f4d96f0f05fb04b7878b318eab2dcc3017e7d9acec5c9674792a7e0e44c27619ea6a3a253e27d332577c141372b257070b99ac7d3e41cb75e860c3c46892a344fd1ab51f53f075985b987071564fc7d8f11))
(br 92
(k 7 10 0x31d174145f98f1113e4158e24c4481dcfb25a8a7e2efd0ff5f87ec5cff1331163bec6395624a9b25cab8b8c72cdfe1254d53226d355ac449a84493b3599c14928a8c95fa09d3ba8c1a6a2b340e6b174fc1c4860a12199a7cff20a27e5b178390511f3384f8551f52735a8c5dfaef)
(br 119
(k 7 11 0x41d0516e2dcc141e2e2dc81a648b986c1828ff9ea2413282a4e5e25f03127055b889899a9cb4a4937102a4beea29309389c7e2e3fc609034c8fa9f5f882a7c8398247bfc224ce83849a6c468d24f9268947834a7d831759c940c727e07254c92512992c0c24d325ebed6e0699d8998f84c96f2981c95fe1f6b730496c1c4e9f69d85951e5a8fc962e95)
(k 7 11 0x444fd22228e4aff24a12b5107f23e4a8d8b8a5254fd03ecb5afc452a25a1649588d464a8d7f87d1fe3ec940c12f66b290d296a4b518ba553f071fe20f0598813f3588933070ab889fefb4a84a98f2f09914a4c9c58e13b83cd52aab1074d9fa9f16663bfe4abf))))
(br 97
(br 119
(br 86
(k 6 11 0x121464969ea24ca152c5c3c9124c823d3240a84448fb4cc0d8f1d0793b87b142ff5647f29c770793badcb2264796387905d18d4a8913781a651d077a58b72cc5ea305)
(br 80
(k 7 11 0x8d2c98f2914b2114a18ea594c641829f29aa752867272a720e869fa775e85e9034521ea5c947e982a528e7ebd653171033fe52408a724ac74c9611bd4626529465fb1d14e565392248d22e929a51e31d3245d821131d0892c88923e9717a887fc9453a6e24a8f2658f2b3d446955495fe304c752c1e5305)
(k 6 9 0x44933032f446494933258197aff09992a1a13f4ce4b034488930499a65eb050305125b21a305f6779690d5e88920e44a343f5575350f9a8bda5a65eb17)))
(br 122
(k 7 11 0xbd88c3c5e98e9a96e26a8d2dcad0a8b1d1aa188c1c2656e63883a7c1a4928e28d47b1d423f4b714f56cfb4ccd47711e609193f5325b856d569918292a266a9f08f46b1c51e529a9820e335888a10fe997eaf54f17)
(k 7 11 0xff414264815bc447f847ade0a4bcb7083a894b1988b1c4694a10d88c1d32475354483067f173b827b3538c44a5083c351988a658e1074cc357a29d1121aa8a33073fc2354e1fa8147c5c3fd32232ff83846d444c91a9ec6622273177eb1d42444888928b2b740c5c5390f1332f5bc0c3f91e529fe1258ba3cff8e8529e411e9fc96a29988b1d5afb)))
(br 94
(br 122
(br 139
(k 7 12 0x121348ef4d4f21dea12627796e2766aa716e4cd3e9b4c8a74d49b3bcb709a9f54e509369994c1c4d87b508434a1539ecf2094c4d3e9b2528f9365ba6aa74cc440fe468ef4999c539de7b50827cef94a844fa6c948711eec6a74cbf44a8d2254a73bcf22848887da0a6a2de62a70ae4fa6d32c1)
(k 6 8 0x608c165c3c265966096eef0793054e20d3227e6627cb794c1c2acb70b394a669f83829d233ccf61e29c1c58e2ad4e8d182246a72529b4ca7e3f11))
(br 119
(k 7 11 0x264252fd256994984c9843065683ca53ea10cb41d3e5bc3494a7a2dccb1fa6592f4ca863aff09f8398230494c1d2a098d460a9b20a256ff2a3059ca8c292ff9684ccc60ac104c8d3519c8a51263d99652fd0c199a5a1ee621669f2267b94c1d4213699099a889b2556e26d83390675467226a99a6d32fd07b99c1e1b17)
(k 7 11 0x43c27d827ec5c0c11e52b114f82849560a7e2e09f60cd44a582fd7fc1c5398e5b8609fa888993066216e792661aa71faa18b85bd24a17fbec7da3e4d60e16f3f14ec109f2dd4e7d9e67a09ea7e3ea716ac741d422dcfb095a8c8c4cd3f0720e498c7918954d53f1f8684fc1c5398e2669f83a84838b787c360a2cc4cc844c96a2932353c7c222b7a4bec4a46953881c7ea27ea85fecb)))
(br 91
(br 136
(br 107
(k 7 10 0x24aad266133519288146499075479027956c0c294f24fc794893f4c88f26691d3d3f40c343d6521172da048d2c9350b65590794c949fa073d3d4d227afb10f94c9453c3456937173c845ea240c87a6ef241e53254343f91794bd53295)
(k 7 12 0x434879fe4d5478ba5486859103539e4f616cab264b52268f978811414be2e22e8f43d2f8187f23d8e991258ba1a43d2f819e5f6ad13e4349f83853a7c9a88f94a562e63bd4929f64fd32264f54f8b510f8ca8643df69521e4bdf6ad818b516a4ca54ad3d4fb63891a644fc1e1acb))
(br 130
(br 122
(k 6 7 0x4e4a72064953653ca4c107b236061747b235de0de46c9489a46a74fa24113410b28d77881a2691a253e99)
(br 86
(k 7 11 0x1dc1de92d70f2448438fe3cc95320f24093331133256bc0c494b53b89965b1c8190f6589114e7916a893bc3424a16d174ccb5a496502184cb24c7502dcbcb2814c91d25d12206a710392a2f5112f1eefe524c23bcccf2ef)
(k 7 9 0x9926c2c8591e4eed716a3c89f4cb2c4ce628692623b0d2f247c96063bc29cb53d8ef46c0c4ca062d4ef0d6b9072432525e51dae26eff06f4c8774ecbe4b0308d4c96a13329a742988f97a069992bbd9689)))
(k 7 11 0x8ba4d2a63bec9993f81816d33254a44ca52819039ec7423b514a65a23cfb4993b4de07194a88f0fb8ea4d5aef09bc0c46ad44a835a5652998c83591e811128d081a75122352b2912a2342d8f29594a664a126ef31df6cb)))
(br 127
(br 82
(br 119
(k 7 11 0x3f497a66428e833bf4266ab0730652a1089909618e91d8fab44e9422b4f241d3b1f637c5c0df495096705449033ec638a68cf21a3840c145fc76a2a10ad2263a206ad226831f4c8b320649a54379033393340d3260a8653251661b5421332f8ea3e2245989949a543d93260a865319)
(k 6 10 0x146b326f0327697b1c5990350ca440c4aa8e3b1f04acd4c7928c78c95a31d4226a889c4ad10e21e764fc656707059a24448a3a4a566a4d46389328d114bcc14ac7632fb))
(k 6 9 0x1469f40c47d034cb1c27499cfc23667174a84ce6a95266b92853e2844a95a50ccd8f0715a22e8d4741a60e2fe23354a85f92a99132a12b58efb))
(k 6 8 0x1fb1321ef510f868c703ea658efd89afc56a1a2b489bf58ed715a0f67f8687aa9ca10434c3339aae53e5449792f7ec4c2657e5087956ccd8f07)))))))
(br 83
(br 97
(br 148
(br 122
(k 6 10 0xde2266a6996f072469292b83bbc19c9f2dcd383c44508ef469323f47f3bd7a0997796f0707d4cbf4ea444bd2244691e19d0aa10a17e850bf496142fd9192b466225b87916c19eb6ab9aa653f17)
(br 119
(k 7 13 0x7ea4452b045e8a31d492c152246424e2e81c9532264bd609f49c881c15824c5493fd0583852c3d050b387a4c95a1e20e54e1eb352d243fe568e86d08d2667e592ce1f0392a24232ff14b0f21f056084e9468d264a540c878892a72b53e470502d8cf735954f228daa4bfe4a4142962f4923a52e2f250d24694b197e846d1ca5036a42a52f6aa4ce4aff2aa2964a87c160ea1)
(k 7 10 0x2dc4c8ff4296e9f04c913352562266aff4f9371125bc3d663fc164a49942a91a42a85fe9f21e19444a6a8d7face32cb0a55984cbf44c5968d3e84696e9f31c468b726b1952acd120bd4860b2717a1672552bf48c8a2c85119e86710ab331e4a8d34d4307)))
(br 158
(k 7 11 0x233352f42861e7f98e81844c0dde225961970318efb1130d0895b8aba068956bbcea5ec74838f227c83a1eb3038aae0ec78c85998efb2865bc1c2de0f0d20e87bd4122ff59891638ff27e5bc1d3e085a9ace1f193487a9e57b11)
(br 119
(br 130
(k 7 12 0x14a89122691a63c8691e542fd0b8a726f5089ca24793d834a452b4e4e21e4894e50b07055d518ec953944adc9ca422dd07988591fc2cc0e4a4953925b07869074e5ea990aca84f52253e3d5259581ca8492a1a7aa2672c1123a485b21a772966d448c74c949132a4c0cb2ad)
(k 6 11 0x4844b5034cc94868f50fa7acd452b4e0e2327914a1e4a14cd4446532c114a9a919abb4dfb1709992813e2c8f3512753325818790aaa154256a642cc65fa22e891d4bd2064ea661b1d))
(br 122
(k 5 7 0x2f48d9a9a70704fa34d383c447e8c756907233111114d4f24cbf53f17)
(k 7 12 0x9d4fc44819258884fc9e0acb0275325bafc13abf4cb2c2664a65a73051824e8d31324fa757f11938b746cfd257118bc3411ead4344fc654a27e6a48456cb5254d4bd7f82dd664f849d429f4cc944d522494a54d53f19127464d35084eadcd3489330d052c34c74cab6221493c8d26393f2514959a24a1921939177ea849c9114d4e227d6e69c342dd3e63ab60b07)))))
(br 127
(br 94
(k 7 11 0x91a7c88bec9ca5215cf23487e96e304feb34fc1c474fb5b84face0e444751358fa7d973d2563f53e4f494cae3a4f465c75f64f44e483939fa692728d1664a5fa9f8390723f391331d1466089fa4ca5dea111a8896e146bf9a83493f1b26afd415de5953927c3f66b1f2229a885486ca4fcf60eb9)
(br 91
(br 158
(k 6 10 0x94a2494859ca5126911d81847c0c2452a8e90f2451ab365c644688f888734f8cb1564fc45670723a8891643d1d1128d59bec4a94d2453946894a24a6929a1c0e3aef)
(k 7 11 0x2e488ab4950e635a7c52a0a8893eb30ee2e51626b254451d59bec829320eb3541572272246791655b05a481128734c743c91d44c149992bbc4f84facc27c9b9660643d662cd0309f43cf28d206994ab2c59a8640d2aef928194ae9648eaba9581b2c52eaaef08d43c9f474ca43c1fd1a9f1971d4aace3329))
(br 85
(k 6 10 0x5763b4311da1c0c9988cc6c476328f3056623aad23ea18929c47b2b6671163bec26a7eccd3e23294a7256d0c4b5324a8e25092756ccd8e1c4910e24f4a1246728d10a60a7d6707)
(k 7 11 0x41cfb1117d87b7789f8fab48d8894651e4644fa2423a4fa251942c6c53e5227e928cbf5de2a623e712ba4416c8942a7e0eb313e1cd8e1cc39b1df613f3547463a07298c90328420a731ed124cc948387b8da0b492860f67350ca5debf))))
(br 94
(br 139
(k 7 11 0xfd0f32960a7cfb087addde26a7796e792660f3109ca52fd8389ca52fd1294fb0419e530777a8441c1fccac10f2b74f8691e44c8773caddde2568389f3f9de0f29f7eace3f0d10d41cea2aa77a1a1fc8b83add3e09a99d3efd0b39ac1e3eb913e1824ca7e3e4448f966fd12b1ed3ea126652f5)
(br 136
(br 92
(k 5 9 0x17e7b1354ea7e1a1edeb2716e4fc1c2ce1e21ab70b35ba7e0f3d11a9193d235562653f1f)
(k 7 10 0x1232dc9f1074f9649a9073ecf647d074f9e48f8b3839075b887bec4e56e2cd3f073ccf43d88fb2c94c1d3e09327e3ecb3ec4693f079ea84a393d918194f265a7c2dc7b3c84ea7d32bf939472dc4d5270f2b799a7e0e1e49915691c7460891b2cf24ca7e3f0d07b27e5247d0f11f9ca1eab48c9198224f5348d96434a13da7cf22dc17e7d286528fa7d32f5))
(k 6 10 0xef14783aac77c8c264b25cadc32d422dd7232c5c9323cade1a305ea2ddde265531729d83a7c838bf1fa49cfd4fc1c91bbd422845ba65eb29)))
(br 91
(br 130
(br 148
(k 6 8 0x59c3e4acb0b34fc1c6592381b5c49a928188524c8ea1f0392bbc368b33bcd7236898d791a7d12246ef27d32f5)
(k 7 12 0x2642653e890910b2ad2be9f8bc4c235728b88d598991961bd668914998966b94fc1c4e5124c85fd1c24e8e775c899505220753c9120b681926755ca2c5fa2e77568890ee998e85693a7926424ceab92068ba0e894fc348e826e3a2ca661a1d460ce44e61a48e4a9f2069284cc0e1b1d4485f8a28913649a641de1a1ed23a49e55a40c40e8f13157969831726286c8d72ef))
(br 148
(k 6 9 0x10748acc235670f22e81b5c0b392c3d9650ca98479a522304794face0e15387c95ae9522e12a24d234fc5dae49d1b13f172368d598d727d32f5)
(br 158
(k 7 11 0x2461d5390eab989a7c2ae1a5981d61a9f91d3c559a61a6752ae26818912e42e4a2435192e4f53aa7c348f29591cfc86a8e2cd5313f90a5b474881ed5345c84466a7035694710da99d48c96689d7d3f070d2232754f8b91af198188cd4d5f12a871ea4aaac8c91b5c8953ca35670f)
(br 134
(k 7 11 0x4da4a444d6928e9174fa744652213a9135cd23ca944895a1bdae1349d474ad3b92a2149d4fa646991b26a8b34e924749f46e322b4529195257956a2c1ed2356a7c4e965bca54f24fc5597e771793ca5491a7d3222651e7e771564d4fe2ad1e54d475fa2c3da4649a7d7275)
(k 6 9 0x3ed070f24c9f61e60ead1f640c45c5cb327e0eb9059d1cad27e0e40daf252062ce0e1239fc0cafacdae11f0713eb308b46832d452d14a3ad15354fb5e2f19)))))
(k 7 11 0xbf0568696088b0c7a39a49f88c9d7f0d13e182690554fa657e23688a7e2ef50d21a7475ca2e2fe1a4e4ad638304fe4788f489a5663d4939faa12e490a2f5951c5c9eb350fe4d91b114fc1c638a16b8b3166a1839112468db5c598a163c1deb29)))))
(br 143
(br 100
(br 73
(br 107
(k 7 11 0x8e8a314b4fab44749f56c8e4a08d44a4ab324ab92b5e7030ef92c3c2e6061033bc8bb0a4aad8e89b16655bd4338ee4953e224206a3258eab44be4292842a266ab98bbf426d2b28d2a18ef52ae955584953d79a5460bd5661a72122e950e28eacab30618ba7d5a34cfd0c7aea9290a2f451a72525628c859ecd57311)
(k 6 11 0x1e603391f111125cbf5eb174facc0890ff1d4be2ead7e8545f60338ff5192bed5a11256c7433a7dfb1759bbc45dfa49459972fd778113355cbf45a88d2556619c8f5cc45eac7))
(br 78
(k 6 9 0x8bc1c9f0977fae413ead7fbbc255461329f3cd7248ca3206f327d5a45d56d7206051cd52aab1339aa7e224f51d495fe0519fc97a829b92c0c5caf5e6bf)
(br 89
(br 121
(k 5 7 0xd702d5366fb295c6b90f4b883c96ca41e6a6913511e51d2f258392d4d5033f5ae8d)
(k 7 12 0xad3f4c109dbbe4a9f1253063a09f42cf48eab4c123afd08725e7623e53257792109dc969290d945264b2983bfc7d9353d58213e46a6af511e7f9a69abec0fe4f92ead23dfe5ac8714b55e828f7dbbe4a2a255ddf25129147357aa34494857781835777cd5ea9f7e9351ea11f3592a347e9ea9285cbf447c94850dec19aa7e0f17))
(k 7 11 0x2b43fd5aef11756a7c45d3611a9b3fc839fa4ca7d7245cff1df1d20e7aa7d5ac703f5078b9e6b54d817299504b581bcc3d5822d4b979896bcd071a6fd31c5d4648c7ac5c4c9fab91038e8d38bab53ed70fd4f84fa0d0328dfe25e991360ae9951c0de6bf))))
(br 121
(br 107
(br 73
(k 7 11 0x4aa1a990ea4a95a292952b44e63a4fc354ac11fa21a9f9a92521a698e91740d1a19456a14948f3250f234a56222925686986c5c348f294c954ab321a235030973bc366a1d449535348ea46a2c3491a952cc9ea6a28c8d26a75a8a7e22b9)
(k 7 12 0x20583290c12b60686c7445d665ccd49a827d73357e8bf2d4ad09f9aae60613eb926abf23ab586a645256656844ea31d86a944965227cbf1254facc2353eb99a93d4d5252fcc12b4b915a5ca64a581856a6a475a69f17e9aa642645fa263aaca961a9d))
(br 95
(k 7 10 0x173352424a51d8189b1371d86818c2bcde1aa312a15c4d99c7781ae441c975ca7e6a9926a819254d4d224b354f84c96b0d8ea94868d2256522e44d51186b4d3e113255290d14238a1a7926a4d50d37ae57a1075c9a69f10642af440d7228e773fc35329d)
(k 7 13 0x8f9aa649aaf60eb917a8889d2f48e8899a9511846f2a29712eb92744a9358e94a898ba7e1a2f4a52342a32992846cd5729f22e2364a1731711b259a8596925b1bc8d24a9f52a260eb315a2e51e4352e1074ca757a26aa0a227d13a4a51d11b3544c943c8954eaf44744964e69a7532ad26a5ea22235210974ccd51211192a349392e20c8d18e0f354eae53ecb)))
(br 94
(k 7 12 0x10f47556bf1962fccb4a8997a832d164ccd5729f1de5c87ac450759c5c5192983a226589f2fccba4865a3b555085997e27d972d107599075f845afc9f65cd42fc9f9ac4572ff05aa2ec77a82731750a8c9909950bf4c777823a671429f8b9fefd13ec15992f139137356998e2cd3efd04fcd5faff13e2658f115c89709f4a8952d54226572c713223ab5508fb5cbfd9693)
(k 7 13 0x1f6475de8b56b1c0fb51a250e2828e92577a0e890892566a8ec65221fa23ca392a2410a6f44c1d3e23a8956acc8c96a928256322ce4a19c83319a4439461d48331cbe6aa0851a563a1bc9ac953e27d194eafc56a3a056a7e0eb324e23a7106938a566a12b3527d1d8cafd3aab))))
(br 78
(br 153
(br 91
(br 134
(br 121
(k 6 8 0x771331110730d124dd32bf02f57e4fc1d32cb11240c8b27c5597e7732d32d717e45e6a26a116d3b2c1e222fd4122c9f8283793f072fd7ab9)
(k 7 11 0x9f599075caf41124cbbccb61c745f99627cc3568b332cad3c8c34749f3bc1dd3ebf10aad448b49642fe3a4fb2c19677d5d41bc877b2ed2ad4c88b1dc4ca44229322fd1677ab48da4a51e0e9f5cc143ca3a0d2954f88f0f24ca329f27e4fc1d96415352544a8b21bcf244d334712b1d5f8559a65fa05191e482a4a99568379dd072fc17e8b266ca22e0aad0ea4ca0a92a6a44e2e27e3cadb4783a7d7311))
(br 119
(k 7 12 0x4c5251925ec5cab97a0b31915792a24ad09b2ae95929552af2556b26071d12a32455593215c92d56842ab63a5252912a9f2b44c8851029594c747d8219dc85568b2a3a8b4ab264aff13e649222ae488b34f84dc0c7764a264a25e4f864cbe2691d2427e9227d7b310c93292faac857213264c84b482cb26e20f63bb264325159a18614284292f3bb251e5989f0863997e918b64bcbcc32cd255b05)
(br 107
(k 5 8 0x17296c1c5c95a4a8b99a856c4c958ea4b0322e27ccb9085fc844aa3b3117264c9606f3)
(br 125
(k 6 10 0x24a93afe071d232464c94a8c95c80eec992c0d5a07f65a4459606ad13d207254ab260f110458ee494c695648495163bb255a22264a2d7232445ae57a444ad47566ff)
(br 131
(k 7 12 0x32622951e7032f424b294d5054492a9f1257f838c949588a0a41488a0b251115ea553eb309127cb34a89f8293112b2579b2c8285ebfc3793550cb3a3c44b188d5997b05488b33fc47967110c1988cb92c153e22e9511e3da7c3d936bd64888a6a82c846582db2d3e23e072579ae440d176483c97264cf44c92f23e0659c962210261d244bcc327e93174860aad)
(k 6 10 0x1331d3cc88c66063cc4bd5a79c0cb30b993a7e0acb0bf8e8bf192ad27a92ae622113030c92cc9f92afc8b99217f2f45e92ad0774452f27e2e575498193125f495eae60b13))))))
(br 107
(k 6 9 0x55c744f957071821271d12392a7d5b03064cb4cb90a2e49c23573354f84c992ad2e44093e27e428eafe062944759652a6a992e61af3)
(br 95
(br 121
(k 6 8 0x1324fc0c54535928a1a6ac94a84c997215e8b94fc1c4c97a528a89a65cc145cc44b489f5ccd60f0d)
(br 127
(k 6 10 0xab32488af45592a12782a6ac3295665e844c94b9121429258897b274fc1c56850b0e0e132428ad6494b2d4d63626421592ad8e8ad26421512a50a19f68556b264aef)
(br 97
(k 7 11 0x119929972709992a36465970d26e778434c33534c2e8e227d0a4c95aef1dec9838ad41c9a8ef64c94568a54d5330d93c147a8a4c6434a3224aad4cc364e34c929c492cac7aa0a204f2435328cab456b260f11)
(k 7 10 0x13e81bd413e997aa1b2721a245664fc1c27d9621a49cef5ca7d320e28eaac658f54c9729f88af48295625ead2ac2552543c45f602cac292a1e06ad047525aba7d5b057787797b2f17aab0b988863938ad77a7e0ec9))))
(br 119
(k 7 11 0x22f0707b26e0f055c87fa5c931492921dcb32582a7d5ac910a3253210d8bc1cc14d93ebd04cc34b94fb2c4789f8391d0839eb1760a7d7ab30cb3054241444bfc45d3ec112782b2c45c224ba42983054fc1d6608781c748389291e06c92d2434594c859ac8891669224eaac8440e4a590c221cb34964c155ac3)
(k 7 12 0x85868f5889055685ec3455d861fd7af560acc2e59228479ae57a2f5965995632cb31054455a444608d30559a3d861323cc44c946420c9aa4f2546460972bd8893515a5cc9e0ab31ea9a84a973355e93524e9ab0e0a2e50d222445725ec9c5ccd5e6cb4fc1c4f9a62f572294bd0d24bb0c2f52a2932711335929729f5985eacdf6ff)))))
(br 122
(k 7 11 0x429034d532bf22227cef13ebf4ca2ebd1660d74488942a2c41d662253e1de4f96477903236b32ca05af251214d5034f85565e4f9657e3bd030d344c85ae998284a91e28e3fcfc8b0d31759a444c91e45d669f88adc40d7e2ddde09aa7e22b38b8b33bd2b26a5ba7c3bd671725619659cd4b74fc460ec3)
(br 107
(k 6 8 0x16e9392a550718225437c956f032428b8cb9289a92b3113e5f8c95bc9606f3081add8240d32508ab2864b05)
(br 119
(k 7 10 0x14344c9413e8992acc27d7ec91079898230542bd12509b92c0c474c992bfc1dccb1163d88f2ccaf0392c151219232583170932063a41cff24c1eca6459270364c952ab7048c94c159892a0abf24a82accfa21e83a1465c1441c9aa930f428a39025bc3d962fc47adc8eace0725448bd21440c9460c1542c3)
(br 101
(k 7 11 0x83acc4f88c9430320e8ca7d7e25d1909f8cbfc40c9ab0488a6b194fc1d66c305564ec350af4a4823566c381881a6a9920705035b0e1e838ff1e623535525870f599073fc474f347afc2c9662651e0fe8d61c3e0725449111668183fd665340c952ab7)
(k 7 11 0xf32f4255e6ab12a8b89fd8d479291187881c949579adc8291926a4d57a958b89fbfcf312a37ade4a9f052512c14f8a52351e10392a256ec31051fd4749d5601fe5f2582c0c21f0392a556e798ab27cb72065ea642151234d42c3089254b74f879aac9f2dcc3598b71124d895142813f8955bbce0725838598a523ab781856e37354ac92c0d3eff095a15fe888a514b115989a94b11132449432581b0e32bf))))))
(br 107
(k 7 10 0x29425698c5d2a50a7ca484ad2581a2e9551b24448956089887ecae4b3f24a494c18ba7de6b324a7a8a1255e62543f62ef564aac226f30ef4cc151209fc0d232524a2cc77a6d23171de818898ba65ea49492c448b2627aa652ab7)
(br 119
(k 7 10 0x232fd26e43e2e4dcee4151963c9431d2a3d5961fb17132c70f551863cacf57eb0c7fa0acb50af443d927f88b91792b251e22e7aaf449d1750b0c45d3d449497ab25fa1fe19e1ec365acc2449913245d66c97a93123c829393f52564acd1211db99259e89f26632ff24a45881c94f54cb252ab7)
(k 7 10 0x324bd3390544e363251e325fab320a284b37e8a12ce22c722e23e5e25f0509891f2f8bb266e49c1fc9f48889a7d931759adc1354ba32b36197a04fc4deabd63861acc28567197f89516644459c3c4dd66ff4ac9443c59bfd2b1911e5989f82bd56ecb))))))))))))
(br 118
(br 92
(br 140
(br 99
(br 136
(br 74
(k 6 10 0x1ea9333c5b8f54999f39047cfd95cbd261f67b67a0c7d83dbecb35ba442cd2667aec99a86a988f1971f8b88f6792342cb52fc34a0d329f)
(br 122
(k 6 11 0x2ec911664e4bb25e8347a3e93041cad433ecf6cf11a0dab33ed22b70bf3d831b2c419ee86036a0e5e8bd8c22ecb3797f530f73199f430c617f538299e8bccd1e45e3e9f)
(k 7 12 0x22e9fa342492241d0b45cf29f05d4f8a9a5e4f955334916e468974c90742d3e6d1264188f4f8936baa448883a167b06345d1a2a6918fd173c9228f4f89167838d744f976ae9b532b51534996e23d172dd1a2444c533659536b9e53e13ea789f32ce49d1f624dae91ae89911e2c5f66b9e6920ba46a4447a7d5305)))
(br 101
(br 79
(k 5 6 0x20c58bf418d7e18c992c506ff2622748d9fa9c9e56305)
(k 7 11 0xbb314d7263051ae9886b9edf72311e1ec8f5d8c548c5c2447d98b5141bfc234957e81e6a61c51b315044789da0a625d83288f38a75af2f82846941419418fa740c24bea29d41922b37fa4c2365622a4a96362967073fc266663188d59bed22b70bb3d8fe478ff418bb1768d2467fa0d3206b9a89a9449941bfcfd2720f28f5d89d4189d234796bc1526b1))
(br 91
(k 6 10 0x499672b07f59bec83a0a2ccff42d2628662a6c8f0ee3692eb30c61fd66fb7aa449f0732ce764d495969f61628f26cfb0651b5224aacdeac9)
(br 76
(k 7 11 0xcf3fc4e66a1078ad2495a884bb5c8358907106ff1926bc2cef3b0193333dcbd178386316aa892231562837f87d314d7256172d1fe85885cd5224bc9f42e6218a8358c7c589fa245fe8588595d5265f053f5ae93)
(k 7 11 0x4bd2333c266cf2a699a7dea08a549c5264ec4993ef58dc141ea8d1ec6967bec136713182172d3892ab33788f08f9da749b3d84e87b23d2e69588b10c68bc7d3f071065d89b649234f92f14e2928f4f952d74991f24d62fd)))))
(br 89
(br 91
(br 100
(k 6 10 0x3aa466b0712a26a8925c959d9a424546a4a5a77105ae90b21efb9a8b1a492a9303bcfc8ba5f5d0ea950859f619e1f393acd423e7e6d4889797562f5)
(br 85
(k 5 8 0x1315049fc44672223fd267aa44152933d68224cf54888d88c3c25b3546926d7)
(br 75
(k 6 10 0x889ea498f524e732f12d24ce20d63fa54f58885111f3b45d630f11a414fa1ea8958a7c46d26659ea0ce36bd61e4b5fe12a36bd5ee1271b07d288bb2d9a8930c59a92b2d1967abde2e91)
(br 70
(k 7 12 0x22295222a91263b8cb9b84460a7a9fe9691122888f5948aec460a9f20e82b5c2565a314959da221d5eb0f2523ed0f9d9114ee0a43c2235d9487f82cbe961ea88cbc48a230f4d8f50db3b1230558cac9c839a74758793e25b07197056b8771c438a72750e23bcec62cb47d8771fdfecb21ef548cd43f52d0fe2fa4c27c869ab2c92bd5221ae7118a82ce6620cb9c9fa9135d620f736c94f54162317)
(k 6 9 0x22c671129f13ad70f5978b125e34963179c83fbdcff0d21fdea0fe3ad75272f95833a4c7f879171113a9eb2f0fe1a51247c3cdefb)))))
(br 79
(k 7 10 0x54d2f50c1c49a3e8883ed24951b54317088bf62e7b855c3c43c30a0e5ef715124623177a82c66b2d0ab489631f1059788d2ac33ad62e414b5a9c460e8f0ff1222c4d30796834c1e3e254b5416221d49293f88c5deaa31334e448cd4468de41cfc252979992f4fcff538381d67f077f88886f52ea24453a27e6d48a3488a5e2ecb)
(br 85
(k 6 10 0x3bcfcc927f0f27e878ded711753aa62c506648f747cce24c8fa35aefd20e1c511324917ba1e43cff3de82222832230f4687d245628f)
(k 7 11 0x47a341a4a1839bc4b9470b1462551eff26a29d461ae3251e0ff0723d2e6312e1059c99d4e6b9be2e12f070a14ba8c2733b34a3c4151747b2dfeb11fe1fcff0bba48ff2f25e677b88d116548a90ab494b8a133cbdae10f38aa4ff098a2295106a91925a8b182d265e32488ad62ef74789d2c45d8444ea7f4a9394acbba484e962831fdfe25e8fa5e2ef712e7e83dd2e4e5172f82b5d9693))))
(br 84
(br 91
(k 7 11 0x1d5051f61cca3879222aca36bcec43cd643d1e0e339135a0c3c3aa45f642c92a6afb6ba4c11e9fa888ba5f1323c22f531272f28bed22f515350d7e7d83e8f5469573f48852cf21f4df0520abf1eb174f9253d61e41446bd43d505a7bee563edaf11)
(k 7 11 0x111116a320c1dca14467f0f23e7a9070f735a3d420d30528c3a9eca6a0b2b88a7c7e94624a8392945dfaa10fd5346345d6b112227ea8d3e217070c550926122b588a3c2b8711d5268fa8d56d7156236a13dd3e28434926fb6b85f8915a85d26e0a9f2722fe5629c82a4b177d9ee220fb315273f07d2d6229f0e288b5dfacf))
(br 79
(br 154
(k 6 12 0x12507aa3f575fa8c8da16d7093829eab720f310b735cff0ea5d895478fa6bc1e5a0ab25d47078f847c5c8991ecf11343d1eb77a81d48e35bfc8f8976bc1d96911056b91f8382eaddea20e7920d96b1)
(br 139
(k 7 14 0x11109113647a864a1568f2bb050574df3f4cd1ef58888f52458e92a1445fb1308f4c65a4c48f88892c4c47ccd43070f792905889117e8a125e50a6426d424cd1e8fc45eacf09596882d7c48d2c972c52609783c94576270588847a4497ac447c45eab7111116398f651ad60e1432507b1234d8888b50ad5fa143492262e2aece6c71182b5c20e7ea55424e89348c50a2c99a760a555eacb)
(k 7 11 0x33c2864620c48cdaa167c94a9a4697a64b722235c2857ef7a9825d2abf0a15fbde46142888618fafc16aa38fb5e5efd25a8f9422a699534b765bfc6b925508488f23db3c2847921b5e223fcd7658d72367ea84589426bb2c9797e2848f6787b6bc46ba2dc88b3cff142f70798887f0fa2ebf5421f43ece4612227958b5e93051ee6592320c3686150a6441883478f7116789b2c56ef5)))
(br 74
(k 7 10 0x47bfc2851e4b84c92250a3dfecb25e285febf09b25dea1ee48cf792a84bb9eb11479314443b8f5339534bdeea14cb3c7ba5e4bcfd19632e5ef79887706328df6f532d2212ef503ca4e1efb88adc4d51e176a12648d25d962467ba8498942990f547913226fb3dc445d8889ed22fd6787a81bd8a9765a4442cfb499073ed97310fb9587abed2287c456f17)
(br 107
(k 6 8 0x32c5ac450b13249956444fd67ddc24c8d2adfa85c7c6586d2756e23c509150b1ed566f0ab8399641e5a9990542e7335)
(k 7 13 0x2d67248a64b112697262888cb2a6b1becce12eb195858a4d110a79a8f532eaa4d6621958a8d0ee7a9966f1355391eab0cb24e7218b39ae8f5369399abed22495053dcfd0aecbd26fb1f6a8962f564adc265f67e891126a9bee721397da64b7446561397da644e5f6b709949bf592cf)))))))
(br 136
(br 122
(br 99
(k 7 13 0x49c23e4f2b47c3192b79a7c1ec48a3e4ecf1668f8a767d2c798812f4f34fafc46d27a795f33e5617e9f07b4fccc4f99e9323625c6b959070794fb2e4ef3b388bd24b183ca37279c92779d3c27293d4d334f96e4cc999772779c1c272f3939333cd2e2a41534d4e5264f93967c9d072b4784fe564d952931223a93f27f2b46add67052561a4a19367b67859cad6efb)
(br 139
(k 7 10 0xbb29ccf13e11a9f4789ea8a8d6584fa6d9f2313313e5b99f2ba689593ea9a4865a0e4cd27899669f292bba2c14545225d88f29ccf0ca46ade56fb12549d4e11e9f33c47ade5611ab77d92b1272f2a48d20a254913293d46add670f)
(br 149
(k 7 9 0x25c49a9c2ec9cace0a9192748cb387a7c4fd665486b23cb34b88f2864791b59a361e2347f0599fc939ccbc3291b0f7dadc3d90f9383c9f67b4d8fb5b87dadc5bd044b942879f67b5e819de63d88f0f2f31067b82a1f2703dc9e0a87a6d3ecf)
(br 94
(k 7 10 0x5042067254c147d88793e7b3cd7e27d967910543d3e538fb5b8951f68b0d649d23a1ce43d92a508f29f3cc7b93a1ecf30f5fd4c42d0532d3e5392714241a7ca7678915b883133391062872f48cf70f11f51906f31064a932549420d67b3ca7d7f3f)
(k 7 10 0x41916c12ae8f1023aa8c8392352e4e7b08d828f30eb0513e879e68d5fadc11eab27e9f83820b3997a4c9f2adee0fe49cbc4bca749879a34609e70b4fcfe1e08d9f88d2927597c14fb1059784f50597a4a8d9fc3d6eb3)))))
(br 125
(br 91
(br 149
(k 7 10 0x8b0799798ca499e97a4c40cf61fcc611633cf70318cf220649b3c234794a9672f33851a54a96bd940f2bd11aa4aa62a0f63caf4a911e3f8fa234eab3828338ea1fd22654b449a343189b499e52b4f14911aa98a88d5260a25e67a6c4bd36630d63fa8c1d48d3facc4da4d2b39)
(k 7 10 0x5252d18231d1740cf33109b59a072f25e1e4a9cb50514f8bc566245e4a9120e9794f26696c1d8e107458751b5662cd2b310cb498bce4292b0d165e968b345c498ff0392c3c4bd162549325e5fa2ea61470753e2ed7))
(br 103
(k 7 11 0x95a9c1ed4ebd0b54c92b53b1c14232a04958b9178198e7f13229cd227f313da5efd0959ed7a2ec49a267b17689cbe2e2568b9ed8e9b0bf26c53cad821272b24a8b89395b5d1e4cc4bcbd2524aa189727279b6cacf6a9)
(br 85
(k 6 10 0x41d17047cce7f0a7ce62e8f7b8a71829c9fc8f8388d12557d1746a3e1eb320643d7abf0711167e9ed7a2362ed7)
(k 7 11 0x5f9aebd13258b1c41c6712f95a1ebd5f9ae25647865538995fcfd8e7b12d3794232cbb20e9592ac7468d731c2d5ae63cadfa0f646b1d3631cd718e6b9ed7a0d740cad391664dcc42ed374916d488971fc6f5d9af0558c5c47d0f5381962e87acc4d92f23d66bb7b810ca8ac5023f54d4ac5c97af495aa5ae93))))
(br 131
(br 130
(br 91
(k 7 13 0x1bc98a4489a66590ded71460f3473d85f92f470592c49b3cd7cc64fc4b8b7337986b8faa3131a2c4c1e6db338ba7cae93a3a81be7e4fdc49793e58d24fa2be87d0d4752d1708a5c5655655d28f613bcfd1ab312b24465a7e661d4915989723c3c91e9f79b1c8b89f4a6565664a1f49f09f4bd1675a4aa428cae35c91378aea44d73189d35c9f89a3e93a913d8910fe3cd167d06529d163d9e53ebd)
(k 7 12 0x5f9aebd13654b1c2c46f0c73186f59a36be54c5c23d2b24ec75886f1524d95c5493631d3a7b12eb15ebcc2c4459af535e8a4a7eb1235668baaca38b397aa63cc576a679cac2ce7e8ba564b53f28a256cb2cdc43f9768198d7d1a26296c4c98d4cf32a67993123e676d50c478ce60acd3609d27ebb63bcc989250f24ecc57a3cc6363d4e4e29b2b14d274fb4949447b1d529f))
(br 135
(k 7 10 0x17abf2ec5f966f30b10799387992d4d7a25ab159859a35270b346c944688f58cb606ab13a54e4e1cc819e53627e7bd345b275520fe3cd1a1e537035d8479829b1824952979a35669f24a12ea31ce561ecf30faa35e87b25a3c9cca289596d0c27c734689f1ccf28f818252f74b9952d12b9494528f259fa3566b7)
(br 150
(k 7 13 0xab13246a7c5b8ab2de062dc8aaad662c4b763917262752c3151713190b25d32166978b90355c953e59022ab32ed62978ba1645d03559150fe7b0aa991d54716622b032ced75f14781aac0feb3468ab4dc5c5ac2d3e8122e8585fcad0305b4ccbc40cc75f45c4cc2d3e2cd0b5590322e23c9f958489fd66971226baad6e950bf3d8b155848a6d274f8bf0b34bcbc1467d2cd2e9f5b8ab28e9cafe16bd)
(k 7 12 0x7f4e8f33cadc3ce4a95aa431883235e70321679b1c1f4795ba5e142793d939858971ed0b79af44a8fa40893d9d1f15679d9481a93451e68197b15494f25c4f3097d1531af9e69d42d1a2ed429f0955f885cc51f638b35583d9d4f30f679b1c97a5650a62bb2cd3eb5))))
(br 107
(br 130
(br 149
(k 7 11 0x5988f63a4c0b679479969f272f31e667896a729f9fd3f4316224d8e12e7b2821fd62935e82db2c479966324c1557e2d9eca31394b87957cb6f34fc9c1ed7a11b5f4bd265353902c9fc81196799e6bf3113225cfa4085b27ef33cd253efd0f34f95f43d6602dd25625255f79a7cf214645a7d7eb7)
(k 7 10 0x31cbd18f230ee2657e17e719f85f8772fd335363c9c2f56e468ca1166f3bc5c0832accb619f8bf1063b97f3f08b1fc919fd843cd257a0de771fb498bc4c5e8558795ecfd175b89f0712fea6bd17e79b1e4f25))
(k 7 12 0x54d3ebf2accb16a47cb5598b5638116719396eab5e82fe931f11f1073f5fc949289f5acad52f326217abf92c2c5e8bf12e1ed7ebd85cb42ae4a4957e5e88d13ebf638ab31c18e4f99663270ab8b82dcad3e15cb113e9363a3423ccf9281e5268f27e565454513f3f055a3e8215c751ad3f4d156715faa5e62fc3f93e5faf617232170f))
(br 137
(br 95
(k 7 14 0x10520a50a3f472920f6cf23e5792bcc4fe0a4fcf73a820c7d1dd463dcfcfd16ef713f3ec153e47c92bdc5063e988b792cfde6bd1059382dc9cab33d77031525ba060b7a4c15fa2dd9e4155320ab733e4f2b)
(br 103
(k 7 9 0x256f33f52d04fbdd2d92879c8d2aa10fd8b85d9ec9f28f4181aac799278190327a98a469f7e89127d2b256f354ad4122fd2dc81818a7a572726220479a4bf49b4f81e4f6831365ba444dbcc284911e4f69f5e93f13e9593f79d255305)
(k 7 10 0x1fab311a51536235967ec8c5a9572d11e3b88f19cc14d88d3f4524f29b658fd59c14858fd03f6564da7d77058ba9c7986f09b91a3c2d5369f5d84fde72511e52d3eb54b566f714724a23e4ef3558bd0f23792e9f0b325e8e2369795cbc489499584babf310654b8f3494fc5e0ab7)))
(k 6 9 0x27cf363c8c52e4e7b84fccc5d9e629e794fc9d8e0fa9f13a49de63cd2f45d3e795bc145b8a9c9c2f4a9c164f034f8f779afc24d8e3f416b2b4988d1e53ec79189f1415ebcd7f1f))))))
(br 152
(br 131
(br 79
(br 130
(k 7 16 0x15f4ac8b8b72ec2ed3654dfa81a49dc608d72ec939fc5d8615fa6c60a342cd0254e92fd95a2ea11534cd8e49cfd24eaf83ed7c3fd4dfb13958899e489a4ec19a8a9a27472ed338bb2c19d124c8fd3c80ce6b996fd13345adc7fb18d72de1689083859f492a746b87b5f906993089b0ee4dadc134f6d70fab34889b0f64cc2c659327f0f22e88b32bf542bd)
(k 7 10 0x4d42853315216a28818955e9e66a47d6a1323f65f2b142658a13257b53064a645fbf65f030c94ccd62a1e6cb40cbd2848f9424d6062753f1e57ac992d2c1425e98c40aed321f4952060617ab79288b1fc6f25ca7a8e99aad5f2de2e45e172d))
(br 94
(br 133
(k 6 9 0x13f3faac9fcb44fc9fbcd6e116f3638971667f6bc142adae26d8e1e49d28c3c93b2f4fc519667f5bb248287518d3a3c9150a13d9e43f8ea51a748ba9841c167ebf)
(k 7 10 0x11335c3f89b64b1c3394219c7532546bf0d782992324cb29c639ed37170c764897b2cd731e0a28c3393a9b5fbcc458f34b822ce35308b9f9ecb16b845a7e7b27e4e517535faaca3a7e192998a94f2fd3f928794fc35cdefb22a494ca146d23cafc8ab26a612296aacfb13f48c143a9aebf17e494fe9d93fa3915a9b24f63ec6b9471fd23050f29f87b0fea34eb265eb7))
(br 129
(k 6 9 0x7f2ed92c70bb9b8c72edf626d931717ef307d9b57645cf3478c90aef35faac3f9e645c8f4bdf622af35f828c9d3bc942662a2bcbcbf0998a93516495929fd92b7)
(br 99
(k 6 9 0x10b2171f21679826ce24cc2cf3648f313aa490b96b256e771338b8bf7984ec156220b2b1f6913cd6ecb)
(k 7 11 0x3257ef319696adc2c4a71e68f1625d88f0bf0b31556d7508d71133cd1e4b5aeab25a27f134ce0a64adcee18a971f682add971708bc5437c148abcd4225c8f0a33b9426f25a35c96a6a9738c2c22a7bcbd1f4b91f47bcd92284649e62929ad1d4e19c469c5af1f050c2ce2235827f12d8b9532c59279a3d5627ea4c142467ec913f4696285cb41fd1a3cc914bb2d6eb3)))))
(br 125
(br 139
(k 6 10 0x22419f2b325331b04aadd26166b765ce433cb340cbd5b8b32058235c2de726bd3d962cc51b5ccf1668197ab797c145b89116ec94485b99e4bdee47a444bd1b23d9e5bb246788f49aed3725)
(k 7 12 0x935b89967c541faab7b92f5bacc0c989cbd7e41445526cb0aba9a5efd6b89b45453bf59e1ae116d75f9476789135c3d92645b265f1301c57e8b6b8c90bf45b5e6a33ea695c556ebd02c5fabd17ecb8290546cfd67851d2b0714db257a1234f65c556ec717e6384c94e63c94a394ec118e53bf59e1127b4553749ca38cf64cbd6f03))
(br 107
(br 126
(k 7 9 0x9f44d0b2165b9566395342c89a5e85a857b37226264ab27e3e5085ba7d2f13e4c92f50c4c3c9169ac2d7abf1965248114940933139591342d2f3dd3f59885a4d8e27d2f09f4bd1654d2f27cf217f2f1224ca7e7f1315f4bcbf45c2d7b05)
(br 130
(br 94
(k 6 8 0x4bc5f99e4566a174559c4999382e9329f2fe16f304ec8d3e2649727c9d9a8970fe931324e925174f29f93b2c4f91345c714953a05d4fd7d224bc3322e6f2fd32b7)
(k 7 10 0x12726446bcc9391acb0a69975f2fe26b7157499973509cbce562929fbcc4bd264fb2c4aebe4b67ea4ade2685acc4bd0b4c89926a9389aa749f91a169379824c9f95c8d96c713e16f49206724dc6f978811964a4bd424e44b64a9caac4c96e6f3b88f1274ecbc4c9bc2575f2dcf246a7d9717))
(k 6 9 0xf32cc3ce57150ee5f88ba3e27d7aab17a25d664bd8ec90792757abf79864c5c2ac99a749f265925faf56f0b)))
(br 137
(br 95
(k 7 11 0x29ab71425bbf45b94d93850bcdee3cd0532c7b97653a85fa1fb4749d1f20acb9aa7c1924fcbd4627d9627d6e27f2f27e92a8c93aa69fade1641455c4e8f29797a3f151464e89d8596f3f798979ec4fe1628c9997a0ca88a128e7e2dca125cf2f30f24c9429f7eaf426a4dc94fd4f864d4d375b82ec33a7e4a7ec9d9e20afd49c41b3c67ade5f03)
(br 103
(k 6 10 0x60c14799fa950a147a3660845e5ac18282864f05799fa9f1274b93e4d89b25c79a74915b81ed3f057eaf40eec914255a3e4a3243baad6e24aab16e9a90250d274fc158251c539474fc15fb03)
(k 7 13 0x2ac96c2c2648f9289b2cd820972ac9c8d0a6d7cf260a6d97051fa85855d3f050bb27e0b258ba9c24a8f8b892b04f33f53e45d9642c9307f6091eab1fa60a7c57c9f23d5664bcd66f7216244f35587732c1dd479fa5f030cb5265eb30cbaf91a4ba0632e6a32c6f25e5e16265d7c6f25e2e9f1e64fc37cbd221fb5f13a4c9bc4ba453ebd8290511e4165e414f74fa4c4fc9f4be0abd13e97c0d92b7)))
(k 6 11 0x63c2c16a9963897a847ea9cab67c0c5b96663a2e2fc5893f1f7e92316ac72dc09d304ae9b8f87e8fd798fd63a4f1f4f96ebf81827d36c71761dc9b4fc5e0acb)))))
(br 148
(br 131
(br 96
(k 6 8 0x819661768f05dc9606bf46aac82a1e43d66a4887ace5a2fc3bc3e06b71252cc2296735878cb2ba54a860a9f)
(br 80
(k 7 11 0xdf2f0bf32dfebd1e618ad70febf22ebb97a64176c98b9e68d206177378b9036484d8febf5e9ec5f94e174f74786baf50326f173d85fc0d1746aac8a9ea254b50659327f26e931522ef596927206bb2ce1e2a49b1967f2bea184568f617ecac928fdb0cfc185361e418c83b1985fa54d260a9f)
(br 72
(br 79
(k 7 10 0x13540c9aa2abd23e2ed1e09a328db3917566f516a19255a55152d6c240ca6c5c4b957357acb49a8b68b7b09f4558f6d70fab35e8959529aa3c9fa6ab37ac145e8b09f6068f83cd53338ba9b23481add670f)
(k 7 10 0x6b966c93cc166bd64adc3250f818d75eaac2d505638c7102b364851966c94157a45c5ec3c2cd7ac904b8df615ec156f2f0c717ab7648bd40d562ecd7192c717a4badc5ea06ab96881adcd7878929eac71435b8a9aac4eaddaebd829ec26c9b99281a658e59903558c745d376590f18e59cb4cb25a87c0c59bd56e8d))
(br 64
(k 7 11 0x17ea31ae7b0c55a97e17e3156b519790f2fc63c142a8c762ad4f6991761fe79a5d6623c5fbcd362ccd72a32f518bf35c50d36c73db245f8f540d1e206bb1fd1a40c1fd7abf35cf6ab26a28c99818534bab37a8993d42e9179e8b37adc42ccfe40d363fe6b619693f26aa1cb4f5236cb0d72ccee3f4469fa3fb5c3facd962cdeb71829031531f0fa81aeca991a0ee5d4dace1e9f)
(k 5 8 0x1669f2064acf335d6e3d5354fafc8189f96aac2749b639662927acb53ec9)))))
(br 122
(br 129
(k 6 9 0x63bccb717e12f89a456e17e8ba7cb7658bf45c678815fc7de65d196538a13cd9e5f8ab5ba645398e2469920a8f678cf23e9f3cd7e2fcc94156f25)
(k 7 11 0x95a2f25256991665268695adc525265bb2c50850a7d7e122b7648bf2cc5f99e81a48b70f340afc5b93ecf9a95116ef724a5b9e6cf95855522cb1ee9682deb6b3a89434d16925f2d48942994962f130a91ee9f2857e4d4f367935122b717acf8989fadc4f94f16f2b48b1e3705))
(br 137
(br 129
(k 7 9 0x83152bf03bd859e24e9f5fa645f94e678cf8bc9449d7ecb10f5495517e9910f5f935415936104d9e49d87c94c220b612aa64956990792761f2548adc26b0f4f92f2ac5487d3b87759c3d6e24aab43caaa4a2dec3056792f49c4faac93b3c4f88f87add7ec1)
(k 7 12 0x3049f1354b9495bacc609963056e21e6bd8525244c19a8a11e6cf126b73055223cf330460adc6596ed7598bf09f6ba644f87f27daecb092a753e27c9d6b8175ae97d8425d0f95c9522b75ec142ad8218247aa49f798c95b8cb03ea7d7e878aaac35364922b75e86797ef309917ec14f850b059e2fccf2ae9f79d442aabd5fa1eb7958cb132f3304a8c962ef7))
(br 107
(k 7 12 0x1234f9262a5e665cad0f0bf9592b4f62e46c518b728d3eafa4b17122495431f64854543179bbf432e4659829a4ccb6388dcd44fbf424636b75e8bd1325194932d3e81027de735314b73f52625cfd0f2b75ea444698a3cca4a369f7ea865705)
(k 7 10 0x45c27d036384991b1731c63a2e9f7fc8c4f8a14a8a15eafc5f98e31c639354fc6dfe2ddef0521e3cd4130556264ff3f58e1e660bfcfd11e559220eef3508a72ad83036789f046c5d1e638a14f97eff18e3cd7e244c128e93a2ea11024d5829398ebf4fc0d971f)))))
(br 156
(br 96
(k 7 11 0x11f41c1d66b0f20e27cb72ae1eb3135878bf8590f2ae0e21e2048d83aac24e1ecf5483d61e4b48d83aad6620eab16e6592624ccba98b7204b32a51afb8bc94498b75983148d5990254a4e2e16eb313e2ac9f59cb60e2cc2ce2e2ce0e9f6590708367d0c33d07272dc5b94341c8e55483d0cba1ec8928633d1e812acd427cea1d56ea91ee55840c1c11d030f4f89aa44895bacdeb05)
(br 122
(k 7 10 0x21ecf2dc28e3e478d66791f1770719e5bcad229f06b47ce228c6b47d026788d9ad6ebd13e7989f2051e7b819de69727c79a3c4789aa3d3e918389f92b8a8979d6364ad3523c2e8da53ccf3f87a456eb316e27c9b2de0a2de162dc79a163ccb759a5c8596e9b11e40a7e0ec7)
(br 131
(k 7 11 0x2c292a8cc7085c152e2ee4ab325445c9f5d91722a8ba7dae26d8e414a4c54a889f4ee7f25599dc2dd174a8954d49aa165da04b14f87fa0d4363858d245ba3685d8451d17a8a172559cb49a85998f25b093558c7c518ab10b3f52eb30ae8597ea34080feab3eadc4cd5355b5c18cfd4b8fe18c7722a929fd6e1b47d4facd22bd)
(k 7 11 0x2cde65196f2b47d0f02456ebd08b5fcd51792c2c204c63f8a3388f3102a3588b0a4424d66b15b8bd17a8117a4f96e2f6176192c1426e81102bd9285193f2b8a89592b40d2427e56bd8b855947175863efd0d71164aadd4611eb319e4c9fac78f8cf2dc2659e2c56e4a82c546d71497e932cf40c5c455177e83fc5d0f5bacd26fb))))
(k 7 10 0x1670f44cb71e6292b314979af44bd6f038988189b2257ab77d85eadc2dd7a11abf2de0663bcdeb150cf2ddea3ccff35c9aa92b7598b73fc3d5e70b638558ab40afc63bcc156cf898ab33df6b7818195024eafc44c89a6d9e42c9b5f9aef30b34884e8f30b6b83cc3df613e22c9f4490f116fb4e984184388fa57228ba9189add7b25))))))
(br 100
(br 107
(br 122
(br 131
(br 148
(k 6 9 0x31c519667992b5b8b38ba3457e568bcbc26cb72ccde5f823d225755d4c494835495650c5f957533d8832f4bf122ab4c8910419543f90ebe81518610ae45d3f54c863fa456e9f)
(k 7 11 0x23655aa455af44d95255b1c5485ba7ca913ebd2a685ace362f4b327c92d4d561364fad4a92cc3ce6aa9aad8e910f35495f4f90b3cd6655a0445c0df4b59c96a614717146b72f4b327e362cca9a36bd0958593e58c5d560f69b0fe42d0ab31e6b110b3d90a9f0f68583d90b54ce295216a9a44ae58aad8f31))
(br 141
(k 7 14 0x2a4b327c18d664fc2c4f90fa98aac2cfb43ef22dca9106b32085ea6b0526a53ea70bb095c598bd27d3710f2ba556e891465993e31cbd2a4b32b9128116e21657548ab20a87add7a2a4ab639c40de97acc5baf434e7e34ea6244999aa7e0b2904d9565b8572c547177d85592e5baf4c716e42acc5b8bd4ca7e17310ab928ab106a310e4f9568f0859cc35a16d33eadd52217255992f27cab42d8f19)
(k 7 12 0x2049f8baaca91175a92909397a1648c655241440c2c8b84f9ce17314a57a27c48c5d569922a163232ce0a2a4b3879290cf15c9f55c962ea31f68a84de632f263258b854da69f8b38ca44b10ab5ed061e26a263258b9cc4e5259aa2eab85adc55a62949310795fc945991f55cd45b9661bca2c7d571724a2a4ab9c85faacb398b1e16f3)))
(br 80
(br 94
(k 7 11 0x12185c944d84d9ce4a26e370513a24e7b94c1c0fe8b8b0c7c7f2fe430b928ab46e2a27f25216559219b90b33c909fea73182bcc1ec45e6e732ae9226e732ad29828ca50529204ab1564fc6c2fc9f399565d1163f9964afd)
(br 89
(k 7 11 0x8cc1418e430b12f43a8c82a4a8d887949252c48555c1c8d92645c8bc6c810baab8a89327d0b829251034113736abb191268588751c84ca23655c649b9568dc850afd242234fd94885a0f2525207f9fcad0b90c1497c550212e3f21c7e9318597c6f8d88aa27412c423e6790c2d56f3)
(k 7 11 0xf310598a8c4150a2160e9f20a11b4fc144cc2e4a0778fc2de610a82cfd1f27e8fa4c46d0b9286589a3e9f7e91d13f0542c85c6c47e4af309185a330711f204ca4293d8588f4fbf62eab20e25307455e624b0541c22d1e4fc82bdce6fd4f89da5e82a17253cc558e627d0b20aa3a16ab45bf642bf1e62ae0e908f345d191fb498a87ea168b4fc9d292504fd3cc4fc1e7e28cfd3cd0b90aae4aa9)))
(br 140
(br 99
(k 6 10 0x4d90659c150b0b182a3c85892c2c49c15564bd0b2256a9912e1ed364f8859c55227c216928f13e8358818e16715981dd32489c420d6242cb138a15570715607bd248797a2e559c56a282499c552fd)
(k 7 11 0x51ad42651e4e89914982a1689a7642b7091478489f642ab13a524a4c1d0b126a4c156e5a81850a9d264226853ea455642c42c148f8559f48f20d0b0758a7c1a6b72ae768f85a88b34e7649a3c8e8f72ba1627f078f9253f526ab11e2169faae3f1b38aa4829fa28c244ee49ade522dd0b47c5196f3b0a35ba165ad5342d3e858d847c935491f48bf448adc3090b27d221f4710e30758a1556b3))
(br 146
(br 74
(k 7 12 0x5f91b5b8935584daac33d36bd1155eafe620b78bd24bd4ee42fb17e2045f9c57a156770abab90f5ea3e9b18e40afe6a264f32de2e0575ea6a8baac4b5e6b317ab79888f92d5fc4e430b25a408ab22f2da894742c42cf35996e6b10b5996e2d8ee5e9fec22f50f94842885cb51f2baac9da5ab710a2dacc5ba721e53f10679a76d296af66307)
(br 56
(k 7 9 0xab12647d22c7107638c22b92621e932768fcd522b3107236f30af0b10f8d90f39add361539ca141f74129e87d4cae9121ea990f85a4d56bd11d7da1e475538391f0931aaf6162765ebec55a2a19ebd8dbf48fa76116355ec2e82a9)
(k 7 12 0x27641d7b292765e859a4cbd9c8a9a4a04548b72d3075e8a97e8c72dc8590543e6ab32a433e363cd538395385af4599525ea067361166968a9206920915bc1440c2d7b510bd16654bf6260935baf61e2a41056ebd85d0479849a2cc723e9f4887ea16c72169f4c882a1689a7482a7d6e3f4b711fb0bcd663f4f31fa266173b1e71f54885a6c42d3e9911b2ae0a85adcb093f82bcd7b21)))
(br 152
(br 74
(k 7 10 0x1152365591b519214e5132731546d6efb23653c1e57abf47c57d0ab379890cec5fcb490af56f0b1321c45b9665587163cb4b64a4c70ae858e2ab0aba893a2ae7e96adcee17e3fd0d0b2dc9fa3735166559c50a19cb71c44cca57b07)
(k 7 9 0x5190710b1b4f885a4c83a158eb114607b4dc1d8eb520a2649d2428524e2641c4989a21627054fadc41c5bc2d059c879c2d0725a49c14e246c73216c742acc5b8f325e4f8f344d3ab78291b236f30999ba3617c97c4d3ab78589725296a369b2269d27e0ebd))
(k 7 10 0x1211629097a2f56b391621f6b746cf390a142269f5b9211948da1566282b331d6afd02ace3495860e41c51a062a1e6f717a27e8bcb51f15615d6ebd48c1e520672ade65bc2c4e56e2de362265591eb7a4bee4295))))))
(br 95
(br 122
(br 99
(k 5 8 0x7d859ed5215338aa454c5dc2e629555894a05314fc1c4550b4a90b558a8a172545552f3)
(br 129
(k 7 11 0x26d1ab7092d5d2740a8c4b556c10f38a83fa064aa10a323f5749d0740841cf33f976a19b842de66096f3716e42d832711f9aa76a9c1d573126e2a49f9791f23f2f49d46152abc7d3779850cbc54542548812851af305798902ab11a5488d51b0c5087919d2d40a7e0e09f469524c9848acc56f29)
(br 94
(k 6 11 0xa309522e16ab13f414a992e9bc2de62ce0e49d0f42c9fc1d1f51a0443d0b4554650d048287993f49d46811e65baae1628424aa39f8f2812a64faae0f3120a28cb7899354fc40d4e0f29)
(k 7 10 0xf29918441c35c2d46810aa20d1342b0444d167b8f70f783ca5023ed0b20e535255b9e713a888589b87a3e479c42ae1e859f58220a8f20e1e73782a041430547c6483ca67ea912546529308514a88f5490f28c506264b53f8594187bccb0833c96a60cb254566226c7f11396a34a994c1d0225307252f35094947c157498793b2ac40d4e0e85c944f95650c4d82b3))))
(br 140
(br 80
(k 7 10 0x4b986ff16627d33051fe21c549ec9f4b9864283fd3735aa413e8f978ab30dee4adff4982bf423e0a44c1c60a42d249559c1c4b5fe4a8950a3215ff49598ff14610d1f2b18609d8389d47d460b3f5490527487a4eab4dc479462ec6b428a34cbfe4325)
(br 74
(k 7 9 0x18f0b08f2ad662ad8f070a331c3490ab39c85d85b2bace5aff0ff5998e9d92b31cb60a37fcacc73bd444ed1f7d8c785863a6a8583cc4978c72acc39da3e18f3b0ab51c7e160bb28d332f27696adc9dc95ff21)
(k 7 11 0x8392510a9f5ba741572163a6492a0a41c82adc8fbf4c2a900a2851a64a9d5b85ba4a7e9844153a495057fc853e63966890f74788528dfe2a60ab2d47e16ab638fb3dcff1549f8fb42cff45cec41e6a8ac7d5271)))
(br 131
(br 152
(br 94
(k 6 9 0x51c2d374a4c7125b4a733f0851427f5589f63cb44f84fd6e8595c9f559e42acb7a9840a8e5e28e164f8b7449429d)
(k 7 11 0x27c4b52ab331c5196e4f89c9259f91d7ba5a9510e5b9564fb0566216b327c0ce37a74574a8e2ab63a1428d1a4c855a6415661c95029d10a9f3e84d93ab728c266a694a7d120bb4fa64559c4558514eadc4753b9685da06d2850a3799862653e23a71558ab0de9d09b28e52575b8c52b032261e67f2752a49515125a8ca48acdc8aaad6612b5503fa54979e681a8c9421c7fa8c5606a1))
(br 80
(k 6 9 0x89acc950993f62a544fd2a60b4913e5997a8189913f13828a8b04a4acc60c0cbd3288d2a4799fd2b5527e27ea92f5fa26e9faa4a4acc99a5e4bcc39bc0ea325)
(k 7 12 0x9493ec122a0ff5985b2f62b4940855e6a852f51f13242aa34994a5444838a1442d66bd9c8670b325a5b16e55a152a4fd521565199d7a1665da7e552166740ce6c220503a887f90347e529f1564a4ab3e92926a7ed2512b307381a7238aa58325)))
(br 125
(br 146
(k 7 12 0x26d9e991465097a21d5226461a8d034515219ea9aba4e2549daa56e8f16143854b048f6784aa8d8624e97a772111612197a2d1225f214ac0c50487a5f2144af56e9d16621e8f9dd5230c6096f418197a40c2de063baa4bd3882de07314844861f534a8cf21e8f9dc8717b4717a54c9d42ab1399597a2a43198651c9c266954ecee2cc954287d2257ab790bfc59a4620699558a9485fec7)
(k 6 9 0x90a8c2062a1feb70999790f4bc9cbfd6f4990a547ea2a4bcfd1fa87099304fda4c9e42a124689a0620aa3cbc6195727518b315693c0d824544850b1322a25e9d89af44751397c0d6f31))
(br 152
(k 7 10 0x10ab728450acc938a39789f936577996ebd096a14a1305661e71f9093f09da3a4f250774e92e9bbcc5593ab75ec2c12944a7cab598b35b84a942b379bdc183275589b17727978b5a5ea3678a9a75374bc2552755b3d6f03)
(br 80
(k 6 9 0x8189bbf693150ab598f3548f33f57a033a054655b3e0725079a6ca9a4860aa4f71eef3958ab4bccf81ca40ce45aac51d57157e8974dd15798f342c2661679d1e4b21)
(k 7 10 0x27c7e8b742cf360acc4856ebd1e640ca3a6e5b8a910ab7a4bce429526a3ccab5991f548b716ecf0b74e87154867c9d02ab818ab2045ba242dd362054615d56715e8a497b0525e4bd6f039492721e5ed1c8f28eb328e264ab8594779c7e4325)))))))
(br 122
(br 89
(br 91
(br 74
(k 6 9 0xfe494e48b8429bc7f8391b4fe165121e20f2d43cfb8d8ab31c979537ba171b8c88aa0e8ba3ca9a5e85b1c859f71b989070af2f07d2ba7e5291)
(k 7 12 0x57cc14a53197c6c30663172730f11b7b9192072920a94c6e5e12258c644690a244db318b97c1131760845c60c3cfa28a96c5d0f42a3c8cb1d6349087a2e4d236858bd87a2e7d4888297a94cbcae0ab87b06921534795351e7e1f46598a5291112489561567f47b060f2524a9791e25a915589312ef713548aac54cafbde6a2a29397c6e322347bd0426a8ba5d3e97a465313))
(br 99
(k 6 8 0x58c1457d224fe3298c2c235862c55612b3185c1c8289330e3611b258b8a918cc383a3c8b9311524b448d44ff151513f91a54c960e1224e52a2550b3149616f3)
(br 123
(k 6 8 0x44e6aab0fe46ca442e7a4690e42ca9c653f1b21e6991b55893161549a68797a2e8f0224c69f23e3645c4fc2e62c1)
(br 131
(k 7 10 0x9f13eab23615725a9a3c4fd3e13b92d8419e4b53276414ab256a71b47a048d89dc951ec120a10a8fa4ac155851cd49da2e8d42c106bd85a7e360ba42ac4c10fe46a0c3f91a9510248a6b2547cc419d2d0a13ccfe2bd465e4d5861526f236ab13654cbc3092d544f340a34c34784951a611369110223522a326a2465a1232d4fd1bafa153f29)
(k 6 9 0x4a5191022451f2546caf91b49616c10919c89cc6c9ca054624aab04d40ce58222681089cb556f312228e331b4b8971e64bd534fa44c11829292f4108da2e9f4891b58c651f0f)))))
(br 80
(k 6 10 0x2a6327b840d3f54ca60ec3061ca60e7b88ca3c44d1f1724a89b0440ca8c5e53074faec24e8ba3d3e22e8f4a9e623d8230460a7c9394160c0d56262c1081a2af328e628111351ca57acf)
(br 99
(k 6 8 0x97a2ea913e20b614c56a4cc932a51f1b1528b88f9c531858a490b5f4f885abe1c6a67f15394a6240a7d570712245ccf7da162864c66f2f818712a646e529112f48cc60eb7)
(br 103
(k 5 8 0x94adc2455660a7c4f9565b98317117227373991343d1747d0212789a3e8ba8c89ade52bd)
(k 7 12 0x54d1e23e2e45d82113afca60e9f282245565e895ce54960b4c949312463646e1e44c1828fa1c3c948912be738dc1c9795f8395346cc187cad3e23c1272f989569512639a0e1232989a7e2e117372ac22ca89827397cc445d074f82b9229597ca6062065722e83a7c459821039bc2c98c5513399510ae91948fb4dd138dcbc608911c4c1a0c3d7ab7)))))
(br 89
(br 131
(br 140
(br 80
(k 5 7 0xab186525fe9722a42854cfe4a194ab3fe923fc7f4aa1c929712e31322ea9a54185567fd250a9f)
(br 66
(k 7 11 0x153c0a721bcab21c21c868d10e478b75183195739a9a56c2710ab27cfa32863c2cff30c4965ab721c4787ba3cc23faace21fe3fadcab12f30e7a7da1c248bb34889aba7d2a910e23681851e4f9f41576d9c9c66a1844f8c723d123283388a8f38ce692b1)
(k 7 13 0x20c48a547f9567111a4889798645d1a714acb430cb731cff23c874a8875484688f5486f10eff23d2a71a880d63faa6768f9c46527a3fd4631c9f23e3e30cb79da552228c32a3c23d5271589a454a621d489a4a7d195220c79692e8d11e7b8ab31cff23ea2a90b730d1e7f86363a44e277)))
(br 152
(br 56
(k 7 10 0x4bd1f142559fc2848d0de779b91f5591f8da5c1cd364b885af6361034b4bd489fd56b712212f2da562a21455a441be2e79a364ac71823069227233cfc55b051b3dd0a4d55f8f842c5cb14748fb0e5a8f)
(k 7 14 0x89a6e911864db0460d540b789cb52225c9f5ec145e833b1c4da6a8f27cb74889b60c94204bdb4922524bd9c8c318f0b0f74fd2d82a6ab73cc47a369f4284b93ebd2464a45c42adca32aa9a86592a0a9f60a242153e4796e216a311a9696e5b16f0313e858911fd6ebd2b9150b792cfc4690af74b5e6950f32370b4b842982f73f90515f9f9ef53216ab46c44e0a92b053ea1))
(br 148
(k 7 12 0x30c9f42a444fb045484f89f2de3627c9b3f4cf614884fc0ea223ca92925256e9b6084297a9116e17ab74d8554d5490cabd4fb05132508f2d97aa485ecd5519289b13b9ea92799fd0a05bb087f79c7c15d6ebd09b1fcb7b0a14548c30ce9f9a96ea8c952295153558f710a4ac749292a8d30d0e0fd8b9ff1d1faa8cbcc34b925175a19257ea1489a9292b053ea1)
(br 146
(k 7 12 0x54a3c4d50bb09467988d1fd1e950ce5191e8913b11e812a48d8ab27ccf3513e5baf6c225a4395642cb79d93542cb75e92d2166779d852a2148596e950b77faf512912a6a482463f1b4fe6a4d4b742c859a45b4a89fc7d3b5489fadd7a11a61a168528e85cb4bdb88255ff2da89c41149a95c9b2a56e2aca947815e7e3fadc8b9869daa68f388b726cb6a6a85a7d12c1)
(k 5 7 0x852d47ba2efd23e4091f3891d1464788f214718ea069295)))))
(br 91
(k 7 11 0x9da2e853f489c848b824d631711f2f9088f1265ec6c8d91f2f44cc4609522a490a62912e9173fd0f9c88197a5725f310ff54d241fe2e879497fce4e223cff44c949aa667b887aad1b49887aacc73fd259d88b0e28f24c4792623d0ab1a4c644f63a9282a6f747a36930c39da463211a1fe3b1711d42bdc8dcbe621271b18625f1b498fe2bd348c90a49ce4998ff2bc964295)
(k 7 9 0x4ac64525422a444b4e4a5253b2371f28632a31214a88f8eea92aed39288dd5c45a4b178ca3c98a3211f55c642ae32a17e91d4158223282a4c98a32ab2331747bdc61a2e08faacff8ca163647c4dc5cc32adfac7)))
(k 5 8 0xc3176ff17661bdc2ecab22e45d7654a3e4a137172f63610b2122e3bc94136bd98c1582cf)))))
(br 96
(br 122
(br 156
(br 85
(k 6 10 0x23e8399e4157e59067cdc2fca74fc9e0a17e5987c8443c92c14879274de0b215faa447dee5b94ebd11b7b89ac9549838852a691878f724b0712647c3d52b3)
(br 89
(k 6 9 0xbf41443c82a1ed34f97e8120a3ed05838690d2b72a69f14ec387a3c27c6193e83839ee112a714e54a0e1e0cab77d8224a787a7cad8a787adda71b)
(k 7 12 0x29c2fd375b847b3d4f050b74d81cd1b44c154ebd19e5b891a3d1b53893c6d961533caec2258647a9e1e2648932c2663e0f795c8d112a654e570f4790f2171f8da9da64150721e83a0a8f20a992057e9f0798791b8296e07987a7cc510b8f8499864fc7c3cc3e364149f47a9da620a8f0d347adc8390241c26c3d0547a7d7ea9)))
(br 144
(br 95
(k 7 10 0x16e9d2ac4b53a40a7c4e9035082ce1e79a756e2dc81a1e2c90328f1319f0fa4a74a14f9a42274743cf610547c3cf35b8a1083a1a4a53c153ea910f3ce0634c8f3490f34e5e17679c1482c3cf643c1653a5592747c1429c8f36a853e99)
(br 103
(k 6 8 0x2043ed6e4fa247d9a655a6455b14698fb13ed34493234c9988a9c478fe69829d1626d7a9d13e8f4481746d4faad32a1)
(k 7 10 0x136cb2ac89966a10a9698ab508699a446e8e8b88dd1da68959c3c34e222449f09f4caee2e1671727cab1a65ad52c313627da654c446981d53ed34493211f0506f6193ea154c6e1ea71374494e5990330c59d3c1c61f4347814eb347c3cbb0b334846d670f44995f627c1f48f54c3c244892929d14e8f87acda6264a90f71713254c3d56b7)))
(br 136
(k 7 12 0x20a9f166256d34fa84879a613e559029b8b88d89f55a8485a9d7a79083829a646cd3508a70b247a1e7d9569b136a18b85bc14d30d34fb2c418f2a71768da857a990a7698fb136ab8b854d3a4ca6ca75e84d96efb09d5bafc87aac87b4d674922e958ab2fc5f9e6923dc69a1e2568f82acc11e4ea7e7ebf2c887a9cbd10f4ad4ec32ac48cd323cab36a7d42a9)
(k 7 11 0xcb29c5fa64894acb32f42254e2657e29d7a3dd670b20a20a7da256624f0516efb0a73caad7b071764f8ab09993afe16053a6f0b4cafe4633c4caac27c9bbcd32bf8fc0c2cccb4f85da6ca718acb4c827d36bb13ecb09f368bb5ea9cf22f49f2cc9bb3d422cc5e93258a9ccf1660f658a24cab77d84fa6c6293617abb539e423d8a4d86d2469f53a655717))))
(br 98
(br 84
(k 7 10 0x414fb1ee47483c3d1eab1ee47cb124d4ed324a828ff416425250325e7f9e71f948770874fe5242e431f1fe94c0d4a1075063a85c7c3fd038f8a183ca41ddf621f418fc8556bf11d7f85fca6061e7298790310f819e7298991d4144989326e2e4ac55c3c2ae6f1d3b87f8e67b53c85f6cf)
(br 89
(k 6 10 0x20a8f10b41cfb41672a711394a0a2068911340e5240d1344a8d7e0574da2432ce5f6b7053ca61e7da4c21672079bfe3e2267583a3652ab)
(br 129
(k 7 10 0x55a9c41c9955adc55b3c5194e5b8b7205323cc8fa0f1d1029955afc5f9361f6cf2fc9b558cf50851b3c7dadd1229cb7077558ab7db3c9b93729d567fafd332110755891996a524cab53889a8c3ba26ab21e959163ba9d9e2ac2353647c3c87c1d6e3fcf30469b54653b3c3ce6e8eaac089879b56f1311d146539b56e11a6d1768155c1d7f29)
(k 6 9 0x12f7dadc5ba0a23eab85afc2260acf1053ec94b4cab5390741455bed6e252d32ac8ea72fb67823d4acb33cbb0777b91e08d1edf73967aad0317))))
(br 101
(br 80
(k 7 12 0x2464aff09353c5c1acbb47c877f8c3538ff3cd7f031fe29d86b325622688a0a7f7b8fd1fcff2ed4ebd1278292781894c9e262362946594bf419653038f8295551952594c0c49652fd08d98c162e1552f5492aabf416526583869d2521155a4c1c5e9052fcd390c95fe9f)
(br 146
(k 7 11 0x598bd2654efb1fed32fc234d37f97e3ecd35989930c7f9f6bd5391716124f534a6064a60e3f4a38d6637fafc8b93948459c5dfed3036c86a64865e17a59d4c55e522067335839311a7398b9030fd34e822ccd3a3c845f8bd45da7397fc153e89)
(k 6 10 0x6594a7e2e7bb4c484bd53bec8992983afc2647934d4e4bcf35f87bb4c22eb37b9032f51753bec0aaca64f032522766b074fafc49d3e7b8275a69f8b8468b65fa7d1783c151331)))
(br 125
(br 80
(k 7 11 0xbd2a4819665e85f99e9d19e8f2ad53251268b98609333cc354c953a2f4b3a288fbf48ea6ca955d242ac7f91d2ed57275f854aac34d7a54cdc5d95269c5d9e0d3491fc8bbf4d31266790f61a0aa953c84619ee24cab20a5997ac35385daad7e11b0311232af59f31)
(br 68
(k 7 12 0xd32a433d0a3a845b3c5baf4ca20a8b917879feb70d38da0acf0d3678cf3fe0a5eb0e4b210d320b21678cf8191f2dc20d365b88dd05facf5ecc43fd6e242cf5484d88ecc53ab781afc21eb708d1956f179085eadc2f56ed33f64a24cc310a3a88ba428f8290525e8bc0cbd32ade62b3)
(k 7 11 0x5b95658c5c7940cbd206bf18611f2b5ba72b3069d24d234cb219e699085b9567913a165574926606264b7292715e847adcc3126cf2f46797a4c9f5522a4498ab9ba2f3941c45d26619492a556f71867e9a654a9c4e949348851a6722ac8d126479c552b75986789d5b89955c0cb312f3fd32679561570f38aa57f25)))
(br 95
(br 131
(k 7 12 0xa9a7c1d6062ab03049ebb03aa994854fca45b881558ab21655a0d521a49ca92892a494a72ab5995314659bfc8f966aaa0b294fc944d50a1567d13a252854fa256608d54d564c9f414f1d5b92f3cd2909daad4d3e8981cc4475564954959905548416268f2ac20b53479492a557110a891a7ecacaac0cda044c4d3693d56ba14a224ca9b3f69243c4fe4b0554ca53ea1)
(br 80
(k 6 9 0x11e54b3c59846aed1d8194741552ab1ee47d03414888a982a43273dd1e264a924b4924b215592b2a52123e538a55564f03206938a754c1415269d5cf395bde529f)
(k 7 11 0xb340c97a64679565486920729252cf0f2ab0bba9a5e9915687aa4fb2511f9a879c7d52292f725a3de92b7598a749ccf12f3a859c3e4ab7818b7206cf3cc8194742d3240d9f25908a4a5ab314159a0a0ca928f33bbde92968fd1eef34a63e9f12f5b89f29cb767c0e6289)))
(k 7 10 0x40d3546ca511046cd53e14ea9619295bc945565243c3891a96ce440d1187aa496d264aab25a1bd7a0ab2a67642d7b3925a1fb294e57a8992c1444a0a27c61a74ab888a4aac4193743e4a870a961a9ca4a1e5552582a7e52a1))))))
(br 88
(br 140
(br 99
(br 101
(br 65
(k 7 11 0x49d3f47c2432782a4c4d47ac45ee838c527432921388da379636ba4c18cca9f82cbc4c83cb149f7e8aa9ae9313a115268f1ae4e93e6512b4cb160b2309aaaa1fb5f62a4ca21c47eb150e166713149f2760a20a0f3355a9c48db1532ff)
(br 125
(k 6 11 0x991940cab748ebe4ee3e2ce2e4e5fe5923e29c31a3e462cc4864e8f5b8194c68f14f2308732ace2e29c21ccab37fa4448c59bfd0e48d1ebb1234392353831c8c31c5d1ed7)
(br 130
(k 6 9 0x246a722e91a3c9309347871315fe1fea710e3facc399668f2ccac1fe979951a1951ebb03c91b2353887598630de31c8d1e22e19471919bc1c6921c4da7949b5c3c8247333ca3cca9f)
(k 7 11 0x264439eb1197a2ef71559597644bf4122b35b8a70d737ace2f0718a2ec3da2e4ca9e461c4154da892429da2ec54981fc87958a59ca76590ca9110a38aed66ff04383798d1f2f45c937b835932b729e0e3155d1165392347965fa0e28b21c273238ba9c575121228962a4dfeb5))))
(br 107
(k 7 13 0x292478e21c52648d3b41c142adf60b342cec41bd60a4bc59c7e171b011f2faec15060f6a5091a0d1e3dc154e10e7b9f6a514e0e63d8c7173dd1eb512fa8812723a8cfc5388324d1f39ae89f82a89a49d451f231267bcbe93053883ca7ea725e831062c82c9e6924ec99c5d528f7ac44428972cc42aace223c9f25cb32ae920c69f2ad0707)
(br 98
(k 7 9 0x1ac83a0a8f11f8e8854897c838839cc475fa93478b710b0710a49bf5673704b966fb5bd241271f858857f84cced1f1668583855c7c2c92b3988559cec2573b47cce937ea9c499fe11f0513b25b2b55532ff8d847c8c959272f2869ebfc1ed5247a4211e97a4caaaa2ff11e8795cedfa83)
(k 7 11 0x7b2ac42bfc5588527f113dc8c3d88fa7e855588523f1b7fa0c418ff3d8488fc88c151e0f244a0c9142b0c4893e6193b4188b9872b88bd421d4a8f91b428489068fb0d17479334ac48c5c4ee72ff5b8710de29c714b9066914e41832a9c9aa0c41956679c8831963a0e2973fd76858393f4acbb1062ec2ca0e228f07ba3d3f95addeab3))))
(br 89
(br 127
(br 101
(k 7 10 0x4d44e6aa528919fa9c95adc538194fe95a34d35bcec5d87ec865620c95a244f99673050489967226a52c7452946830a4c1d3752aece20d348b14a11950a4748513741b1458e6f21112509072b7ea1c9d85da1c6f27e7e24447aec9fab89eaaa8d284d37e8891646f13ed31f6698d3aa8d3829967317)
(k 7 11 0xbb29d1f2153b8bce42150e1c48553c6c43e929da0a8d86d2768b9f496926429c4a49058b99672b70a7518499756e25a9fadc41c6d0a24c48906857eb14a48de0caa7176714b89ccec9dd249dcfd0623a5d9c5420a79c9b420e725dcd427cbb9689f20c972ac659cd250b07))
(br 85
(k 6 9 0x10f11ef720a85b5c87a2e6b8d78290f35deb1118a7b88f19c9f8bbf423a879ae715093b2847101967ea79c9b46ba7262833ce4e3350c235c4793e3284799ce3391cd250b07)
(br 71
(br 139
(k 6 9 0xb741ccb046b2dfa2160f370f731859242915b90f2ec539214e53e5dc14de22244dea65964bb46888c14853152f53)
(k 7 11 0x15f8da76fb13f18b219dbf47a8f532e0a2932b10a32c75f6b72365390e524a4a751b5b89716f1320ca77ac3c11b58ca941a4c5d8a94193f05292468911eaa941a1e5e5248d2227a92b43c82cbe92975bbdc524ca4e60a1bc82a0c2725d9c52e30d3b41cd44ecc3418c32728aced2e2ec23ce60b493493b12e4e60b4910f4e49f378c318d2e41cd50b07))
(br 78
(k 7 10 0x186cb2362a48583a5c51885839969f08b9bc9f838f725f0527d96d707dd25113f90a444415ae853e91d20f0f20ad73887f20a4f8fb414fe656592f4fd17105979118ba1f4932c46c974165e8b95f87c4deab7)
(br 141
(k 7 12 0x32d3521e9704ee733f8394d57c9cc2caaa733b8f90b4ee1ea710f3dd0a65a0e9f07a8b32f9587e99632cf518c871eb052fcbd2241cd34153e314f50c53d6ba314f5909961eb70d34dd0a65882c84539973f9d88532d050d342a0b534f8f54156e2dc90a1616d7)
(k 6 9 0x4b905294655084e4dea7142872926542c1c30e0e139339be2e1768730dee11a45ccb056bb2c34d0a4159643cd727ea4c1c4bcce9fc14cab7))))))
(br 79
(k 7 11 0x9b23645c995a85ac4c5ac6d4eb71117ba0e27f130aa9f9ef231423c9394d52137d4e0a10b415a67d1ea83a0d3a1533d62f112221f50a50c1d5610b3541c90c2c50a230526a9f93f099a99cd4e4fd06f58db5c8b9ea0f2d70de3cc5e0a08f9787925f214d5af05107078d9053d53a20cd30a169a64285a71714924cf24193550da62143c91769ce4ca1417ecad2150c15fecb)
(k 7 12 0x2acff8ba9c45c97caca75bbd455848a3d6ec516e1649120c82a85fe47cb72743f5059b86f0de14237bdcc6590595aa46a68f16a698d34494229cb748cd32c922ff8bb2c47d8624d1e126b77f84791b87addea14ea312e538ff51b4d8a23c629465ba4c859462ae0f1f0f7478ab0ab26a565762e8f5ac4426cab8d829e4655c6c439260e6a78b93355c451e45cab2764d5571b5188f274234e71b5bbd5aea9))))
(br 136
(br 122
(br 84
(k 7 11 0x43e3643d1e63a9c0b32b4689d0b28d8794925e958f32932b479660ab31561f5462aca28812ae92b5389454853f50d2b4f43c89f9ee715ad251e2928f4fc9f92fa4bdc3891e7913241c6e1e11f2116e27e8329d1f3d038a3d6a1568f3cd25f6d7)
(k 7 11 0xb331c31df7210d732c818b87120ccb29d8e20ebb0e241b5c42d273da9c829f6cb5e9e420ca7458cb35d3e35d053ed8e3eca8c147dadd661aeab0b77da1e9d08f13ecb35cfe0654ad669d5b8ab21e6b9ee8111e6596e9d4dc14b212343e2e8f29c4fb2c2ad7a41426d1f2324699a4eab4fb5c414fb3fa4ec73cd241f6b7658829648789b82d246588325cab6b943214f89b0a73de0a5ab2c8db5d7a99))
(k 7 11 0x2ca2cbd04788f55ce60a2728f2ddf6b310745cd38a91722ef713b0782b2c415367e8f36991f538f31e7137b895a2e34e1ea70b3a4bddf61e45ecf423d7627d96156a9a8a82d0c82d45674983841d2b4f93d5e9e45ea6441c9b8285993e8bc1c388a53f8829e5364ada7534083ca6c3dc91a0a794da7d1e26c59c1c851370555d25aea1))
(br 122
(k 7 10 0x10f21e82952d718a524c587887d260a1670f11254c142ce1e6bbee5eb7063aecd77d8b0a5ed71ae8982b2c2de1e1aefb16f05085599ae5bc3d1211b0f415531b02a52eb38790514959c3d6e32d8e20c42d25aef31961365399705116fb5b91b17b0f13a8d8832474313b2f27ef31371b4fc15ae99)
(br 98
(k 7 10 0x43c87adc2a636819fa1faab6392d25b1b34dfe46e1f1f0b3658d32644cc6c126b38dc3d2e1531b08bce4cacb53897a72b30cb97a1f1b0cb44bfd6e1331f2068fbf442a06b71fe4193948b2d8efb0fb5491f3ec65c158ed7)
(k 7 11 0x9ca9c4f6367e9fe63819523370fd9ba273d273495b8b746cc716e45e364ed177ecf54e8922e3f50e46cfd4b895bf54ea11a631df68287fb4c2ccd343869a454e2cc8b27a915b816ea59ea458efb44869c4c4f89f8fa9c7e9a64f4bb7dbfd42cb0f3858cb22f1b7d88db4c46d7a63bec31883126d39f91f0598882a642644dd260acb09985a0b1b0992574982bcd42d7)))))
(br 84
(br 140
(br 122
(br 91
(br 107
(k 6 10 0x2741aea697b4c54d2f4592f6992f4e956fb13f22c49ea697b4d1e55c44495569bc2c28cd3444ae2347da1f533593511b3b54d4e2ac30b4e171b)
(k 7 11 0x11108d34cfa7d8a9b4d1e9109fc5ce645e421362249da69f0d3478514453a4fc4467e6f12b44d1a7dcd6370f12f8d897c849788dcbcb263c465611b9aa5634e7ef70c79fc5c1265f8d815d2b1b4b88f69cbd2225e92a744994eadc6c3495654d2f42e369111e559398dc461eb326e44c89cbc4453b274f88f27447cfc9793754da72111e9fc461ebf))
(k 7 12 0x14ec32fc5397ec721e222f743d6611b112232f63888b1dae54c6ba355629cd731c3094254d1763c945384d6b826c8c35c943da0d135f93313426a0c99c5d5363c453e8f13e5f9ae0b0a4a889857e9f478c31870f35e362fc388ea46b5d56a30f743d8a11e5589b112a623669c865e46e16c56b90b25f0f35c34c27da69d97c8434c9f4e90f35c9f47c457e99))
(br 107
(br 136
(k 7 9 0xb713e6796e8f2ac8592655b1c106b38d93f0932bd4c47e7f1d42d5621691a1cb3216ab2167ba4d8ea510e5b93f67917264b7a9853a56cf8d93f54d1d42d5623c990fd97a16872ad8e237333dc2ea2ea733d42b5)
(br 80
(k 4 6 0x23692aac55a8c20e7ea7d6a1ee2eaad8a8f)
(k 7 12 0xb7132f741c67956fd16e9788b7ec848b8fb5b87ba3d9e19e7bc747e9ef41559c42adfa5048d26442da65194155b164a2650623cab31c2bc1c8d98e33d56fd18e559325bc2ce20d68dadc6391b5191ec50b74e8cf2de36639c4d33b0b731dfa156274ab7dadc45d2f7eb1ce22430b122fd62a4c26b1b0574eec58dc8616518ab23663956918389da7e8b956910c58dc85fb1f)))
(br 98
(br 80
(k 5 8 0x11b7f8691ff1d47b3c2fca78392b7f88f99e87c6c878a748bfd46c310623e1eab)
(k 7 10 0x7f8c797a647d9fe83cec5f99e638bf2accf47861956bf33c29e370f21e47cab41bfd47411fe8787fcac8dc3e7620c69a370f4988d9fea31fe1febf29cc785a64fd8fc84264fd46d4e7f8fb3fc29e7efd6798e11b879fed320ec31f6cf11e29c7d9fe831071b4cb1e7634ccf0976199e14f0b2428bbfda6a327e8d90b638f73fd0b69a663e91))
(br 95
(br 136
(k 7 11 0x157391ef0f20a23d4209a4aa0aab9c84c96e71274529421543db0d2aab8e8b51562a92961a5454ed210794b0ec32587cfc8fa7e8289525e29525438d36796efb19f054792508f2de7e93c153b2b0a525e87958478f71d24655a0d2ac7)
(br 80
(k 5 8 0x28cfd61a54b51460a77fbf5872b08f9289d2ae0f0f15629dfe2ae0e227050f782c951e9f)
(br 143
(k 5 10 0x95a3aff42c9791d7f8c785a647eb3c8eaac7e93f83b0c1a7397fd046989cbfd464bdfb21)
(k 7 10 0x9f28c4fa1eb72644fbf427cc23f4ea3fd05348ff4bc9f4cc845b8fb43d9e3f4fb618cf13afb257059786947469c3c3dd51a196661cadfe710c79ca564dcc785863cac38c75f634c8305738a4e90cadfe28cd38794120a31cff9c85bcd61f2126e63a1633c43d6e9d31df64952719e34d325bce49ac3dfe21f61839c4d33b))))
(br 125
(br 80
(k 5 7 0x8f1114751ecf08ec1d56b313f838f721e7fa9ccf3d853a1f1b10553bfd46c3)
(br 89
(k 7 11 0xff23aab30c8b9fe97a1eb71224187fadd4e1571d30ce241c7f98e4eadcd33b22e2828e9c5fe558c710e4d53f48c1d871f15627487aac4492aff5b92546d1d254419c51e93186558b78288bbdc828d352adc9316e61a74499865bc6c61a3aab1565b91f61b1ce223cab16f1b11e5bb1d2b11)
(k 6 8 0x8f88b3c88887a4d1e21ed34e89ca36937fadc5ba2233d0f0e2a0c7c82c463620e711471f7fb0c20dfe1073b444f66789d99e889ed86c7)))
(k 6 12 0xeb1d14a4fcc7525868343cee12f1d1870f0ff61a0cd27116e388c316e953483b92e7f98ec32ae3e9111e6382dcab4ab1e7211e9fa563a16e54d56f72761f110ff43c4acfd4e43c229fd56a1))))))
(br 136
(br 122
(br 80
(k 6 9 0x53af4bf2ac4ae1e79b0c12e53c3d862ad0f27ef35f9ec0afcfe370f5397e6ba8c22653b4d3e0d689a7d7e8f)
(br 107
(k 7 10 0x2348711e51a7e7ebf04f9028fa484acaf492f4ab38ad41c5020aeb52dd1e2933b1e4f755851438ce56a990735a91ab78dc3c1455acbc8d4c9265585a91a49a3d6efb25616e8db08479e447ad69223c4fd1ab72c8559e44789b5e897a3d6e55ad4e2d3)
(br 95
(br 121
(k 6 8 0x293292972524a143ad89da3b4e430f08d69c7c91869d8549928b323c2cca60e48c5a4eed38f98f3f)
(br 135
(k 6 9 0x711f44c9643196e478812748fa3da72111e1c4b723e0a48dee2049d23da61ecf34923e34cb71cc8f2c847966a62742d51e9f13a47adc92a768d1434194611a9d69a66c33f)
(k 7 10 0x8595699149558fb639ec9788d4154994adc4853f4c8ab31cf683085a05323d9295b8f7558999f6a19ed8e1028b24e8fb4d2923c93a0e7baacc741ce48f9465b87bc8d1e5a4518f63dd1f2310728f2fa4c14fa23c93a3f6911f2315650d6e31cf620d1e1ec8f89c14b29f)))
(k 7 11 0x16a9f09f3d91ef70979c48f829f6c711e0fa47c150f0fa47b4c47bed6e47c82a7c5b8e30f61905186fb63a9c16a46c3c46aad1e51d394ad2f1299f84a48f2ca365ed30c31139fa568d2724a65648cbcb3050ab274a213a479660a2373f0b28f46c3d6eb3))))
(br 80
(k 7 10 0x1571d20a24b273dd1e9f02ae7f257bbcc29d3a2761e5592b09d618f755c3c5594b544a8cfe4af324a29cf620b2547a7d7f070a75a96655907083a4bdc83a3e2751b87a9d8647410e81275862552555c3d7e2d51b0c392a74ab0b58ea3d9efb17a3cca34091e41d562ad2a2f448de633d468109fc8d4179946ab19e8f9284ad0747a7c4acfb47b3c34d231f6cf47cf56ad7)
(br 74
(k 7 11 0x1ee4ec3c9fa4aa49255263a9593f525e60f679b1c8ea9292aac55855cf5259f925525ee4953b0f83afc26d8e18e55a4b3f42cf75f85b88fcfd570711ef746e1ed71175b8c311eb716acf8d8591c55619e8f2dc5a9c58e2fc9d0d73c91aab16e3d8d73c91ac7928b716e9d2ac3d986c71ae558d763ad692fb)
(br 56
(k 7 10 0x5ba748f0f667986c716e7b8f3639071335460ec782acc40cf77d8c748c55d05054187923a23cab3cbee1e4fcf709fd460b0779afc5f91e5590b3ed8e13641af43cd7e810cf5fa3c9f897a788fa7ef33b9361066111e575faac498bf79b1e82d7)
(k 7 10 0x13ac30d347adc468b72ae0a09d9789d87addf6b320a83a563dca493b0541d3e2f4cf2ad452642764e8293f236c3078789fbdca595182c1de6bf11e558f32c30f16efb4682ad4647afc4fcaa7d9a6b7b48d32fc79a8cb719e1a6f35ba3c4fec224ef3a4aae82d7)))))
(br 122
(br 91
(k 7 10 0x3ec4ec3c7d84ec3d664bc4ed534bda70f6b91313b0f5f9441e7135f9397d93f27435b4c8d8ab23e4a236930f32aec34789acc44c264826f10e4ca77618da9e1e8d25ea4a4a4bc97d252508f4fe1e9c87379cdc23e1e799c57e1a73946d4f05)
(k 7 11 0x4ed172ac2ae1e2a69f5f82fea69f63c1487846c3d666b89c93f0563c6c8b8142a761c6c30d4ed3879251a70f0d38792782ce57e2adaea3097c3dae0d7559054fc9443d1a1165267e7b129a395b2bb4e0b2f5fa646189d5998e6b89735d3731c979139bd44928bd63a6e4de1e51e273f09987937898919c57a1330f8aa7438a4a21c3889d4cd1d3787b4d7ef3))
(br 98
(k 7 12 0x22634e3e7f8bf818679ae5f9ff2f7da647d8cf2fe0647c87c95fea31ae35d16fd055c7c35d56fb12646e3eff5187d9ae937ed04a488dbfccf95a0649c146b8d71fe43cd755c954643cab10f8fb0c8f9f6cf35e3629c55afc4593f2831b55b5dfaa1)
(br 107
(k 6 10 0x146236fb5b85fa94957ecf44bdf643cd3858a3156b74a83ce923ce3eab2dc5baf42fdf622d1b7e8bd17a83156bf859c683250bd2ac957e8a342c4f97a55a36fd26e5fbce4aa1)
(k 7 11 0x12b03116fd3cc5a43e91e8fd053e54d478790f2831f79c942adfa79a848b9395b861c7cbd8d85fa95fa4e48fc6c45a36fd5252a4bccf3fc27ecf3fd4f05051acdfe63a0c6392f3fd6e2dc7fa36c353a4446cd32756e2f58611746a3ca4add6654cab3fc4ca745ea3ed35fc3e4a10634e1e47c945fbf542fb))))))
(br 80
(br 140
(br 89
(br 101
(k 7 10 0x6f11b8f91b6b89bc762e3de5e8711d8b848a1c7f13b177b8f741482a75ae9311b7e80df1d9fa9e0e21c43a0c538328b33f4dd0f1d7bb0c52419d4b3f838a9b5d078da7c24c3990a48b0d4e0b28ba429111b2b27e14b4935c750e2ec85035cfe0e43a2f2d10729d0b1b34d3eff)
(br 81
(k 0 0 0x0)
(br 131
(k 7 11 0x1494bd0b0ce6bc5c419225d90aff0e221e4a12239a1d2a1cc9d0de6709d3fc8a3fc39a1cb21bd2a8553829cde25cc64dd0f1d1294394f0fa4b0c1954e4aa3614f530654aa2ea49cc53c6c30e7e8dbfd0a9f06110a7f899252fca9b5c8e9fce22fc33a7d2a0ce19cb287a3a8512230e1e12b518e9c54e474d70ce9f8b8d70fe538f71fca742c744290e21e7153b0c4b4f71fc3f872a742a7e92ab)
(k 7 10 0x22e7ba7c7ba740ff3f4749f7b89f45c61a9c339491fbde1e27ea76baac3d586859ee14f2b7f82547da9ebe878790b27f0f3dd3e2ac82a169f6bc6c8b9ee30c959764fbfc10af74faad7e45d1b06d25f219ba4c9f1174691b4faadaefd))))
(br 79
(k 7 12 0x11b11147b3c5388fa9d1ec315643cf745d1e2ac44e2e8f88aec839fa4c81ef4944cc7053f444ca788a0e29dfb1747867c4ca78db5c8392741c2160aa77f90541c9189348e0aff5db2c47cd73ddfa09a92a273f49c1e64e09ac332c958fbf4526a60d72392bdd1e12731a5b2507b98e92fd32c29dfa65b0dfe1970523efd1faab12f34d324ad1f7e8a765bfe42bf)
(br 74
(k 7 12 0x9729dfec30f5236fb6189730d7f0f0ab5f99e1faa73ecbf32dfebb12624d8a3dc24d4eff6592f24c319fa4b9f665bfd764bc873fd7e07b26636fb1f6bb1464791b7fb147fafd9e23621e52fd11b3d54f0f02d6368f7db3c0598fca5fabf12e53897146a70f28f628fd28d7e11f93afca765bfd872b0fb678cf2ad8a3fc47526b565843cff3d956a723c23df6cf0fd41ccb52a5d7717)
(k 6 9 0x9bb2ccf19e8f0fd6baac53897126a71328f3fd9667831a3c47a64cf6bad467893b2d86197053f41fa5982bfd7e33c29ccf3da16ab0fd55afdaf21))))
(br 148
(br 122
(k 7 9 0xcf127909e6bf1ae30c4fafc4fb5e4209b4faee2e33cf735c5f8b69edaf270994fa6d7b230a8cfd6617e6bd4c49d513d9fc6ba569b5e827e4e4ad0653b3c4fa9e49d2b3f936d790c1423cd729d6a11329d3ebf9089f5989fb3cbf030afd133da7d2b13f3db5d7ad3)
(br 107
(k 7 13 0x1fa955fc843f49b34d311a73d5ac5c4d9fa698d39084184f4f3233de929b34d6a9f00c30565a6c98bf449b4e5e09b829cc414cacb4f90720b3121e89889afd2b1960a839fc95a0e7b9329b3f44fd137bb4cf6bd10709f3fc159614f4fcff057985267f2b7e84fbf5a6b3)
(k 7 10 0x414f71eebb24e49e061ecb37ba7c7bbcc468f33f8854f8912935182853a4a8d878879e7030f355986b318687af4a488512a53a1c42acd1a2155106b819e495a4aa497a614da7d7f070c39593e0bb919a69f8b8c32ec93a3e9f3cd7e1a6f3226bb10e49986b3176bd7b91727c0599fe92654fc160ecb)))
(br 76
(br 85
(k 5 8 0x85a2ed741c2362e4853ef50d79fa5a4b53f51cce35d1649445c4cf54f849d3e8ec4c4fc1e06bf)
(br 95
(k 6 11 0x8ed248e8f685c848ea170327c6b841e566b9fcbb3d83f936699ede61af253d6164fd4c4b5e617645a56423cccf41e061ea5aa6c8d34d3e8f)
(k 7 12 0x32c136924a8fd26cd313669cc4f58bb5c658b50f64fa16f56b87bb2ccf24624e5e1ea93a989b85b5d0213669bd636bd0f56b8a741d3e41cf73ec4be921fe7e8b8879f74f0677e8fe87cac9ba992185b5d0241c8112b6b8879ecf37a8cf1fc839ae8db0a544d9232429b7aa7d1ebb)))
(br 164
(br 85
(k 6 9 0x4fc9c59bdc12787b0c3f8f259c744da7d7f0721e474c383a2e3f57a33c87afd070f67f23a9b2cbec45aa68ea4e21536698254f64faf4f2d7)
(br 78
(k 5 6 0x34c69b0c678cf4daec41cf75eb2c61acc2f44d9a6fb6790f20f2734d86bf)
(br 71
(k 6 9 0x22ecb0798f791a6cd34fb5c6b83f936fb6789b4faecc3083c9c79bf4d36192140d9e54c459ee3ca6c89a0afd1e667b4d3ebf)
(k 7 11 0x186b317abf0d36197e30d670f17abb10a3da0e9f09f0f27b5eb5c4f849accc30bd45deebb33df63dc7baec9f658b32f469b0ccf0d34398667c3c9f19ebb5f9170f6bd24ccf27c5d97e2c67b5e9e5ae0fd5dbdc7bb2c0fe9f59c1c5d8fe45879a6c5e9e67f3c8bd7b9a6bf04dc5d761bcf3095164fe7b5e8a8c153e2ccbd49b5ea681))))
(br 60
(k 7 10 0xcf24ec30d7828bf79829da6f58da7c659ae1ae9b34e627a8ab20e810814d88f7aa7d77171566199e1369f41d9644c4398667956fb18630c9f55c1d7f030f61e6bf8384aaac798f7536b89d20f5365879afc559073cea6d70fe69b2e4a17e6b94f5322e558bf156d729ea67b7a861c6c5f9536baac0f64faadae2fd1b65c9c4ac92bcd9622ef5559fc7d89f2fd9617e6bd4d2b7ab4eb2bd)
(k 6 10 0x1665f90561c1c469a68d8cf2ecc347bec659ae13e4aa3c9d5d84f9fd4342cd32756623c83c0d215fc942ecbf4a91b23d3e3cd66f5))))))
(br 122
(br 94
(k 7 11 0xa716ad70d75aadc6bb4cbf17e35c2760aa72fe4e2d53635c94aa6bf699ec5b8b75a848add960af3913b0f5f8d3145524ae9b17e1f5a615c735aaddaf2f16a35c6317e2ca747f14e5fadc39a6e0a2d4cb0794eafc3e9064bc32cee41ca51b2bb5da69f0bf4e8bf3c8a9afc4ab5d6b0b)
(br 139
(k 6 9 0x5253607b91d264e32e32d716a2d51e55889c1491a3444e7e98c644c51a8289d0de8f8cb2c3991948d0f47a6d3ebb2325a8972d65e11e4c556954686b8a74e91347c1429d3aa9c653eb7)
(k 7 10 0x21ed733c659232364cca747b4dae9f11e3ed0f6b99e11f0f4faec43e3609b24e1f1b23d6a46cb516c970b64bc6447c3c6b91e53b4d3eb71ae14f0f4f835d568b0c64d8538b29d469a69f5f8ab08f87a347d8d719647cbe0a8b0a723e1e28c5fd0c6b94e47b4c87a4ef382a7d6f21)))
(br 74
(br 95
(k 7 12 0x4647ea331f24ad7256819259f9ef3109b40e5e4f89b10b989aea32164da7ea68108d4653e1e41e63a8b5b91947c30d84f323a98c0d6a8f0fb928fb11a8e85b4fc1e06ab0ab27d238f81c56b237d85589b4f9e64e4bb0f655bce17070f309b1ecf25dc2e5ad72461767155bee621ae85c8c79a0e3cd0b6bcb4338ab6b976fb928bb13e0f70b5dccc55a0cb391e98a3e4fdf67b89fc749cd0d1f85c8e32c7)
(k 7 11 0x2ec5bc6c90976ab10726d1955b1c53925638f72dcc78c88c92f45d1eb711d2ed6ec77d9192328f1193ed1eb71f613646a0cbb9891d2ee32c75ab2c0859e48d5d96f25878469178dadc53b1df64c45bc952113613f0b13f259689b235f6c75585bc1cfd42c31e172308f63bec3dd3616f07878ab1fac77dd256ad7))
(br 140
(k 6 10 0x35c22f055b84ec157e9f20a9290512215d97bdcfb5dad59625e20c7b91cac97a165aa4abb5f8ab05fa7f5355c144bd2e559330f73dd4d235fa94134cb368919ec15eeb5313348ebb2fa4ad5aec7)
(k 7 12 0x2f420b074f897c149f5b869c544fc157acb2924092f42c4b60e9f24e85a060642c9f15d7abf22e5596e5e88d639053ed0320a9f13ebd1f66997a414d34fadd9626c8d42cd32dc69a7c82af45b97a2ad230f646bec5395355c158e716b81e6b742d3a55c8485a043c9518289b42d02234979af2d416429f2f41568b206062757a3cc5dbec82a164692d48d4ad7639c57f25))))))))))
(br 122
(br 100
(br 136
(br 99
(br 123
(br 74
(k 7 10 0x2ac11a8f89a3f1711e8f90b59ad445c2dcbcfe8fb0c2ce2e35cb35ad7c9ca6a54c8fb0d3316647cbea22ac3dcccb52265cc6b59c5c21566c394c6411ab34ed0e6780e2575fd4d5644c478feb35b867cccf61fd86fb)
(br 80
(k 7 11 0x1871f11620f535592647d076189317e6317f3f15d58a3e66711175993e1bd1e1f66d4cd1649ae44645953d30aa6667da8225e8c985416189da8eafc6c506771f05d5889330d4130cbeba8308f499414f9295599e06d2a51f294ce2f13)
(k 7 11 0xb11f6a908530823e66935888f548af8a9979bc9f55a0c0fb0eb3338a45562274111e42ccd3ebf0c3418915589323444e2e8f54acc2dc5051a8f4fae435cbf44c98a868fa0d3e21ccf16a459f6b712f419ed1ead)))
(br 103
(k 7 11 0x45cf245ac41e51e9f1061571320cce42d1622c41c4de622c4faec117330ba83aeac51ea123e0f29789850c4c4bcc20f29f5ac7d0604663e6141cfc8b96a30d4445cfe794789501867e83a08308fe3ccccf68f7dab45e9135255a143511422155a619281e6671f0711d6c623ea23cc4e2e0eab92dd162542b50e15d56226ad2e4eb41079998b99f9edf69b)
(br 88
(br 92
(k 6 9 0xa7acc53c8f9aa931341c4fa0e24e3e24c4994c4cca4d46266f4781e69e9329e174f29759c5c979e620e564fc8326a5469299a3e260d2851d5664644fd763e8b16efb)
(k 7 11 0x22e733cc25c9a38ccc93042d248dd744993e79cfe663cc54d7449cc638953495a8ab7da0c9588b93a3e10b5d4d4a94184296e47cd447aa6260eab70ea3c92654a3c85a4acc26b1f3c91f4594944c8287945a0d3e524899871f12e238631fd0689ccd1ead04591f333892b41835c2ea3e667109f428f32ea0ebaa1))
(br 93
(k 7 11 0xa10714d86150ccc9589da568f8b88ba3c47a7e4e2acb530c61a3e3e0f65ba5420c379fc9338a84ab5101fd51509674f0a18a8a1a8a3e2e2164fd74b1c5e3e6713e27d7208f46c5d6611f46c5c8b8b9afa7d360a71711e4ad1747ebeb530cfb4a9e43388f11a4292abf4f8afa7ca59f71742c8b8951c56ab74d87f3ec235e6499134f9844fa164ed174794324b13799bc24a38d45194791941b0d433f)
(br 73
(k 7 11 0x5acc53650892a2ea9292b52e51f2b067509170a982cbd1f130b58babe59c8c8a95260b139790b9f88b46c9799cb725e46d1a61a3c33c569eb30675090b2156622e97a166f5590b23d52d70b55c8c33889512ab510b30c9a1fd2ab31165756ab9428b924a8baa41b4795492ab530d1f1f)
(k 6 10 0x9515a79a84928b38b98645d1f7d90c26cb318659d462e6729245df68b16617e9b1666f998ad1c4b9458bf35c2a8613ca7f330ce9485593659d2cf32527e2ccad27ea117ab9a0a2c2349559b0cff0b))))))
(br 89
(br 123
(br 139
(br 71
(k 7 10 0x12915b53129b1ae63eea64a458c6c49ee753268ad21e9f10a4893558aac774911f3ee5e46d1a4f846662fba9a5429658d1455ccd35568b15052f130ab4292a46c974695d10a3cd25621fc558b14b98c3aadd22b9)
(k 7 10 0x89a5c3fa542deb689a7c5cc9752c1953f5f428b125c9513f135bca4524872be972f88712ab78793d0c65bd24af91a18d6f5b4fc6c4a92e2de1e4f885244488ad122859784d5bd24feab0da3c87f488fd18c8d093299fd0a10a5f1fc5893f291263fcbd6eb9))
(br 164
(br 97
(k 5 7 0x12f0c62af0f43a0b1b03eaa454a556e1850b290feab)
(k 7 10 0x10b1b16a7da3c5ca361941d5057da3c1e47f7dae65e931a60f232a14ad23cfa2b4698d397a3c25e8f30a156a9f0c623ea623c6549a8254c23e0aa0cbd1615f4989323ea71b10547cbdf6b72be4ccafc9cd2a089312a45afc498ae8f1273e927459fea64f84f91e6311e7f08747aa56235d19504504fe1fe0e34ca96b8b71fe9e7d2d45b8fe16e751fc54cfeb147bee5eab))
(k 7 11 0x439264f89f1fd2ac10fb4aadc99895979531264acbd1e42cc311e5b8b761a565224c9f2dd733f15a5888344d3e4a84fa144a916b70854192ac394847d0e5f8614fccc43889a4d6efb2b6abb0e361054990f2f08b236fb4aa26b74783fa44244fa23d1661a0c2a68f4589f2a68f3ec4c5b9164bc5b95df661a555735)))
(br 88
(br 107
(k 6 8 0x1490aba79354191b13e7328248952aba49f48d91b2ad5a46d83332364a51b2acbe13e4d929489cc42aae9317)
(br 91
(k 6 10 0x45c3ed5f1179ea6a4d8d89ad3cafc5e535b2827d81cebf454a62f1312b21f2f4551e43d1506fafa1e7dd1e3630c5cccaa59795b6bf1794d241227523422a162e46df61d516b9)
(k 7 11 0x14917245cc3a49e4a39871b0a3d24fa2147911bae92946e6b5b1292ae6b130fe3282ea3cad3c85f13465428ad15631a3cfb49065488f2b98ba7c4f889cd43c93f49558559873522e99c4c9f9823c9763ed173f85d65e794fc3eea6c199d251e2be9a88f2be7fa8c5ca8bed7307)))
(br 93
(k 6 9 0xa7a2717012aa32bc5d3e5fca48788d8b8a34fae412a8d43846c3c82c9d0721f534f90f13f46c1de612e8d2ba234959895182a7e2e8f)
(br 73
(k 6 8 0x2b99c214cb1b2e4309824145ca275f3ca3c3c826a5e36236855c91f0f03eaae5e46cb98789123c45ae51b8a88b116929872f08d30e9e57d3f1794adc5cd5f5b86725e8fa2d56d7)
(k 7 10 0xaf95679a824f987490b7939470f3272de1e34cfb0ab27cf269c960f530b730d1e11a2553f5f94891285562dc33a7d731720e6b89f5b88fa9f291822456e5690aab08b5bae66a09530d6f2916eb99f90f27e15e36122339f48b55afc2ac9fae68211b19d2a7d22e9eb712a46c3f516ab23297a1e739ab5ceb0b)))))
(br 94
(br 92
(k 6 10 0xf7087a4e83d4c45c2cfe27cab7bafc1ee8b1fe8613227e26f735845bddf6b70fb3d86f22c5bbed221ed3e22c7d91622e567b5087f23e95a93152168987ba469fa194222cd38fca532cf)
(br 85
(k 6 7 0x935ba6c4587d2168fa2cfe1c47d0fb3da54a49333fa2deebf0fa3887b4a95322e16254a1216979c41f48b97add26d7)
(k 7 11 0x1eebb1761c47d5b9150e2951f59e9b099a7deebf09b8b89b2dc9f8589f7b84ca7d9ed717667883a7cd324a8badc5b8b7488a3508b745c8f95d32cf4d841ea61ae7f0b1274fa6a26499a84b71424ca8e7ecf0f61ed422656e12b334fbdd7e09f67a1610669a7cae990951f4e6494735084bb3d6a7b216678952472545d26b76bca445cfb42d6e3ddae10645aa4a30a13d88b5b87b2666b266734fbdd7f1b)))
(br 84
(br 107
(k 7 11 0x23639869a65570b2524551e5448b34c1e4fb4650f97c5d56930a99a641929586469f4789512f3aa0c8f0ea7155bdc21cc1236714d88dbec51cfd0645c0de79a6cab3c848e669b2acfb49032a7cf39fa0c8b9232ae667b9c51eb1)
(k 7 11 0x9f41c56bdc8fa0e08fa269f56a3deed32360da45cd222f4930bdd1eb711f2671b0952466653d324588b1f4feab16e41cb794cfe164cc8da0c94b0c15a60ccd3e27d29619cc41aa61f75344d6e8f10b1f7131673ea622264a9edf7533aaac2664644ea653c20c953dccc20cf6c394cfdeebf))
(br 79
(br 139
(k 7 11 0x58add1b226ab089c8c54626ab67a3c08d89a3d763f47f41c5d9631355a841f56223cad67907226839cc47e462529ea932389a3d7644d569b1ee5888fa344da648fa8c4891a5746b3686b26cf28f5d9132b48fa264da64558731e6468f67ae4252b72b5264a43049b91a3c116634788551aad9e1e42aeba1f66b5b0795688512611646794788f1ccab3ed2562d7)
(br 149
(k 6 8 0xb121ebb1075b8b12d59e2d45aa66b16bca414930a6d6e047ad47da4b5d631b09d87bafa660e2c56e1dc791ec8f22c3f87f20c7b2aa659eb9)
(k 7 12 0x2dc679eebf1465bb5c8f97e6bc6c838b741d3618483aeccf5f899bdd0b1631b6b9cc03989a659e5889385944c3bc7d274cb3d360aa2ca64458cea89ee7d0794a87b244fabb5f8568f67d1337ba64214fab16baac0c24cb4cab2fcb77b84291b3dc833eb5d6226689afd76287330318dad799c9c4a9062b5a71f1562647d06156b4e4e34def1367a3c5897e47c8387f8fa65761b4a1a3e89a659eb9)))
(br 74
(k 7 11 0x35c8d88b6b91b22c5c9167f8aadc8396ebb13f1ed2f5b84d91e57296879dc97132459f6b75cb3c618b923cc35b84d91e7dc545b83c9f687cbd56d74989311f130b77db0dee156972dca991a61a3d762e44d96e9489b296545f6935c89b2c6d73ed1355cbd9f17)
(k 6 9 0xb144cf74788f4d87d91ef70a8a3ca8bee92b15cadc589562dcb14d89b0fd23c9b91c7c8aaa22baa4c8d62fb5cb3c23e2faad26146b526652535a0aad9ed7)))))))
(br 148
(br 88
(br 126
(k 7 12 0x27c479378391b41b1c103174dd075b82066f1767a6c9990706728e6b1f20e31e6a47d2b4dd028f8bae4999266385c91f175b83ec64999334dc5d9e20586ef29e9790b53c41b0d8e53dee8386f0b7ad840d8d1f4ac31c4b92273082815bd6ebe5f10a4894b408ab2be914ae6ab98b89a9712ed5c546be4f6969111e2093d40d05deb3)
(br 131
(k 7 13 0x2dc6ba7cc73bc898ab27e9277acc3d91e13e5593585acd0b3315227c4191ec72a5aeb508f21685639de23c4291e833bd66c31024dcef4693715baf8b79ba0428c8f4d8b35bd2459bbcba1568f1133c8fa2dd02549de9b12d8991b77acc25cab1fd661751eb92be77a869a1568f081859dea1040d7d6e8585ca5cab9a91b77acd0b17)
(br 121
(k 6 8 0x47c5c23e2e9b08f53e2eb333c45d1e44c89a068350842e5ec308f89d3c5345da4c5d66c718e8593308351936b58188110b40974a4d362ed7)
(k 7 12 0x1741029b8bb3cd7030d174b93e1531747bdd6622e857790b45c93226a120a56e16b33bc8f63863c15173bca36bc6c085779ac8f4588f13e7787bc4d1f4d8b82d65f0322685bbc20749a6c5d3620741206b5236a6c5dae2eaef113b0842d263685d3c4bc49cfe1677b0c3bd1a29277a04ba5250a226411de89d7c3a8fa428851849125cbb49a6c5d66b7))))
(br 80
(br 139
(k 7 12 0x55b3c28c9b13649ae59e61885936cf1fd569911e464ef14545c2d33250b33bcd785c6c2163f9b5664790b6bbcc5d96610ab307f27d66b97b89ba3c598b947d7c2e5664dd1e6d638bd17a7f0a92f4be936b87b84fbdc9333acc19d26bb1265db0ddefd1de5e8ba9e6b32acfe12e77c2c479dec31deaa88523c77a2667afa7d7707)
(br 119
(k 6 10 0x1130cf5f8675d889b3c69af4c311367afe5e990bf31c9985c6c2327b5f986fd1335d98617642ccd25176990bf42b0e1707)
(br 129
(k 6 11 0x137859e6838fd033aac369be6ef341d76bf09b99dfa0b33fcbc83976bf79b1c27dfa505e623f0b27e4a2f5123f4f349b5c42e3e6b8b92acbf978439af2551851afde6cf)
(k 7 11 0x10b21689b3c29ebf4ddfaf7216495fad70ab7b869ccc69c94ff0708dc1467c4d1e50d250df377e91517667c4c5f99f0b798339fc4f956f730e0ec70f346c3cd8e6b99f25152c38293733c17261afc1026761acdfaf70c37e9e6c7858f72ec216662fd330b0d644847a3576c383cfc0da93799056b8929a67f2ecc3839073f4997b892c1428cf3a89a67bc4d9f2b))))
(br 72
(br 89
(br 139
(k 7 11 0x2dd073cc5196e2ec7f3be0e1fde65d1462ec7f798a793e933dd6f4d13e7ba5e798ef8d8bb25b0b83a145460625ea7c2e2a8c8ef29351a5c941b6a212f2f0f722a7e92085978854d53f492a64fa167b97c4f9563dd514bae44d6a2efaf92f29f0b0be9292fa4b5c25d72f71eeefa583fa04f710235b5c2be857ba5c95a9e9f042bdea6998f7a5bbe82fd)
(k 7 10 0x21453d3f071eeb712f5ba2c7ba0eb513e25eb749c9425f136397e20697c55ae40e3e83bcc9f8d7818bf9a87b8ab63c6c4b9562ac612d53f0742897b1c9ab5c52c9fd054f3eafde62fd4619cd31849f8977791b9289a99c2ae6af7a79f453cef2b8ef36a2d6f0b))
(br 107
(k 7 11 0x117030574caf41360af3540d7f0b4c946a91492553e6385ebf5121fa9f67ad41fabda990b2169310b929facf9a89924c23dfacf8baac8184f9fe2e24b0324b0525e4fc5d261330311a97c5d9e15c814c51b07d9289b1a6774c91653d3f3526f031124d92b171164e526126994dbbe16b7)
(br 95
(br 103
(k 6 9 0x85c94fd05cc2d1f7e9135b95322c85cfd46bd2267e9135bbbc39916358675583f64eab4c927518a32ac4a8ca3ea2d6f03)
(k 7 10 0x40c558a3a09162a48188563aae6609b3f16e9b973031525bbbd321eca917a63aac26516b73fc2c3f6660833ebf441a66161fa8b1fa73119999ad3e42c0ff5399c1cfd5581cd13a7aa452445957133eaf42832344d16ef5bbdc1bd46559de0859f5e6ab63877c94fd10b99c1d3ebb))
(br 92
(k 7 11 0xa322eb73bc2653e7b883c2cf75b827d6b073cd8e264b7778833bc5e98e9b0de5a91d9f431ee7798e40c81a2efd206f3679ac3dccf4f89b27d8e27cbb226cf7786f2ad4119f2f19e5d9569f8ba3c778ef27c955d90b24c8f6388bbf4f313e5ea659f1f)
(k 7 11 0x47aec9297645adc77857e0e9f1fa83bbd7624d0b2ac8f055cccb58589f2ae2f076385560f17132ef12a5e898bbd0785a242623eaf65e4f88d9f5de9316a8b8953be5a40d1742d079faed6e1327ea7c9513247d1751af46388f8baac5ea4a4c877c2d168badd9e9b)))))
(br 64
(br 103
(k 7 11 0x22693a6e8f93147e2e089cbd33175585e92f928ef4cc4c779330b11a4de17175ba6c0837ea7c3f6068ba8d6a45d5645c26cab22d330b5bb5c44c9f916a35e826e26b7778b7065a08b735e4aa381afc42d135b9e626cf31414dadc40cef898b725cf785a668645426d8e77c4c929377ec5d1e22efd20626c979e68b25e1669a663eb9)
(br 123
(k 7 10 0xb935c828bf20ab34289a913a99debf4cc6c5f8d70a999afd3e598991fd562cc9961c1c4d5ae13e2ad5f5c94177c5d66fd04f9ac4ca8244e2e8f5c889aa44caf44c986ef5f94130c2e92f42a9a2a49f256b92a69ea9eef7ec5d66b7)
(br 73
(k 7 10 0xb97eacc10b174d94f2272f2be448fda797325c7ed7d3f1759adc4796e1253f62e8f11f1f5c833bf4f307753cfeb7092c5c2dcbe268f59b1c549721f48dcc48f5b88f22e25e16b7067afbf566ef0a093f172469bc956e2dde617b25828ab11755bcc1f64a4bcef4cade162a64de070b12f5049f268ab208bd44c5dfad7)
(br 133
(br 63
(k 7 10 0x18e839deb91170a73383a6c0cb25265522655622d6e24a2e516bd137a093792c0d46bf0992556ed725a8b9a645d4625e53e7f4127ec320f175b85f255e616e5f0afd462eb97e93316e639ae77a2f41117bad2e4ab3)
(k 6 9 0x85077a4eb34b936b709b14f37acd6e5fa8c26c4dbbd6e08b5bbbd7e16d8baac45addae9909b638b56b89719ca35986b1374ca0e9b0973793eb313ed71455464a27c59a5e721cc8b4cbbd6e89))
(k 7 11 0x31cbf25681b5c4cc1c2ddae2beb7175afc1c53eb692a925cbf567171862d58e13228dfab56b9251258ba8c41e7292bcca085182eae4ef4fd7c4fd062efd598599af494ad030a9cdc6b4d91e296a0bf5666bc5d6e89)))))
(br 152
(br 40
(k 7 10 0x33d565d91740cef1de8593f355b8ab6b92515703176ef5fa645997e216d72ec8b8bf81aad322fcb37984d9a6b51755a50ab32ae0e1868a8d78bc0c7bc1c92932a88c32d43b8fe9924c2d6e950c74d8c34957e0931fc7761877a4e4a955b8f72dc9b216d709536afd32a9)
(k 7 10 0xa31e65b946b30ef27ca323d66891073c8b71565bc5c51b0c9228e4a9516e1e47307325616b72adae33c4fd4627ea35b87f22c859e557032f45bbbd7e990c35f91e5b91b35d321ec1ed7e6bc941ed7e1e5ae9945430d6e20ebf4cbdcfe2dc5b9e64ca4ad70c35bacd26a9))
(br 48
(br 168
(k 7 11 0x1072fc44acc106b56b9727b176292fd19ed75a8895ca3c24ab32fd1a2cd2544adc7e9258388f59841e4b355b97220e6bacc839faa4b1d6a0b242d1345ca4c94fa44add7a9b0418bd9bbf459c94b216eb311f2ccd711b179abf512a30b78585bacc8ba3e9a16f0b1666ba4e4aa9)
(k 7 11 0x4cafc35d4642acc5191740cef4cae44c9721eeb716ea3599b48b83eadccf8198e0fa9f6b8fd31cd73dd663ccb727c5ba2ea35c85b8b735ae42d4bb2dcc38b889addde8f22ed74cd24598896b8679de6ba25361f4890fa3f5129b5b825e9b6788b06f89a166b5bae43dd72bf0b785b5d322cc59adc8ba7e4cb3c2166b46afd46bd))
(k 0 0 0x0)))))))
(br 140
(br 133
(br 99
(k 6 10 0x911266106f59a246b966b113e1eca13f8a8a5c1ece25c4fa9b6789b1366b97e9f308899ae9f4488b1ae9f25d62ad0ab22d5a4d8951b44dc144a936cf77889cbc2f8df3f0da82bbd66b7)
(br 141
(k 6 9 0x2dc16e755f892a7daf3517e5b9ae20dee0754a972b79facc7b8854b899136304ad41966755f8992764ca7c53d5342a76b36b8b31669311675060a24e649a656eef)
(br 92
(k 6 9 0x1173bc26c9727c956789f25430a2d7ead1662cd174f892c0d7ea316217f4381a2e1adde5051749566b7)
(k 7 11 0xbb0a96b99e9b28c25536b719e8b9172dc8bb3d3624b17182f722eb759853e2f256b827eaec335ccf19e0f69b27daec1166568754d89a8db3944addde1034dadc4db3c45837b04b754b5c2a582136ad679865d8752643eab454b5d6eef9b9cc35d222dcc1182b33a8b335d6203bd0e6ebf17ecf24a2fe6eb7818b31ae598cf89cbc2ccd7a8c962eab))))
(br 139
(br 123
(br 126
(k 6 10 0x588c12c59e8f2ac11e7395b1c126ef479865592f63a842925f0b15692f1304cd625ba9bbd1e504b14bd8e44d56b3059ccc39926285672fa88850b397a66a291562b9)
(k 7 9 0x61113569722266d47848927309b56751113478526a68f0be89b1d6612da4a3ca4acd72b10ef4f89527d662c4b715377aec1df51a9aaeb3478a123cb355b041f6935c87dae56e639563ecc7618c710a21562b92923052a7782eac4615ca3d672f))
(br 103
(br 96
(k 6 9 0x448fa9b2545689b5b895519633715a44e5e12a5691351a984d91631bbd621cc899b53e8f0da5048f56936ab)
(k 7 13 0x18445ac42e469234db5127ea881c6a2b72b526998489632d13612e49936479cc4a91eab56d46261aeab23d472f2825089128cd7254ad23c44d1e5195c11e5da9a0b49a8c9444863ab4c222c4fa3cab116b94884dcfc999728b5884dd6e55a449ba66b11225a956d70b14795626c8f63ab4998da0912ed2533055a7d226d47ae6a2fd))
(k 7 12 0x1130ef599aec10a8972ef59bf402c4de4fbf51eef6085b8575251f251de2264a8da37a3cab4fb0419c589868f6385c91f2b4f9372e41bea64cd3e619334dd628f77bf6a2bb1821624cea236ae425e36ae56661bbc55b5c4dd2f15c6da88a958b1dfb1f)))
(br 130
(br 123
(k 7 11 0xd71ae2dcd320d1e2c5732b0b726ec3568c3184619d57ea91566096e1f75f30c4f91f538d85b8fb58d24a4aac7d8b1a4a3c2c56eb997acc5b84fd7c4f97e47d4e3614256a0c2e562b335c24e9e20d6a99a3e5ec71426185cc8d6e27c47a649bb0d82142c30ad2d59e2c2b56996e59a3c23d5ac70b14794259ae65eef)
(k 7 10 0xc109ba5e8f8db1c2acb327d7e2dd8e54461b04b777aec2c456ae6560b99faa2ad2dcc1818b5162b7089a668fa8ab44d95a5095344c5895b3347b05de2dc2c67e1f7134cc44cfb47d4c23e272fa8ab58ecf))
(k 6 10 0x6090367afc5599e81b5c7e81168f67bf562ef02e447ac59e61bbdfa17eab26efd81c7c2ddf620cb944d3e1ae5f9d4b1548b71722e59e5b8549d57e61bf5def70b145a3e679ae7b93733cb735e0715))))
(br 152
(br 133
(br 99
(k 7 11 0xb52c45faac55abeb31de4a96a1df3354e4a2d4b124a4aaac929deb312ac3428398d7319869707f509335faac99a2e5aa6ce307176558a92c497aadae2552524a4aa1566177255fbcc92839c1d360858b9353f255253bd66b718617f2d458710eb374968222c952249ba0461916758a833d6a950bf4596b3717e67c94f6ad)
(br 141
(k 7 14 0x59adc2e2834dcae22d6e59afc02de7f5d4c986755f8244ea996b8d3598c349444a653f351074f89fcdd072cd6e116b727c756b88b5faf45b93e2a7074d887a442f8de56e1eb71225e8854a90f92a7d660994a89158aac9ba1e9b1629f6bc5c588b14f89722e9f13ec1598991073dcde599d57e1534d9cc4c9369308b9d90f8b90f5eacd6eef)
(br 85
(k 7 10 0xd72fc1af2779869c9e5e07527d3327839270f2699345dd464b350752cd6e6785dc94a89773716e28cbb9bc5493820d463bcbcf39b9d57f0313609a569835b5995b2b5636b89b2cc268f267b5e4a2dc2f84adf4de1c456cdc953a85f58b5de61623793e3fc560f17)
(br 155
(k 7 11 0x11522532bd4dadc132b73057acf083a857624b535bbbc33c953bca92f536152ad0992257a9b5bb5c0eabf8185da845b99e9b7785bbcc6796eef1465bc5d2a182d707b3f8f328cc13aafc6b97eb754851b3c4db5c51afc19cc122d36b75e9943bd8628c28d7a9b67845c9a45e7e9b5b89708b45ccf568cf60a6c499a645c6f2649ab76b881c544c9825b88b568bd40ca09873f519d57e81)
(br 64
(k 7 12 0x304794c91f9f8cf35cb78186bbce2e9528623e47cea8aafc8fb3cd709b5b9af1779d6c21ed78bc94598d74d93e6789726c8d33c9e8ee26d9f6b4fd6eef20e41cf70de8ba4ab7598f341c4f8a7a656f232be83c5c268cfa5a47256b87509b28ceb2345441ccf8ac957e0d74d966c117f0714b4b64a2d49991adddf53)
(k 6 7 0xb717a8bb3c4962e7b96eb31e6ad84dbce2e2f47f33e4ad708b9bd6633cd74d91748d3e12eb324692a6d6eef))))))
(br 139
(br 119
(k 6 10 0x8f5dc941629b6788f5d847aecb1618adc3c589ef5359b04588b1678b1879eeb7177071ae43d662cdef1b)
(br 88
(br 155
(k 5 10 0x47adc1e61946f60a6dae4bd9e1464991ed719e8aa6d6e811ae56b1c28cc123daea9)
(k 7 11 0x2860e2ac936bb1c8391e2dd36544c16ba041fc8f6baa4979e62cc5b9666bb046bbce8a2b44d8aba7d66c13cd563cd8e21eb335c2b58e2cd6e6bbee375b16ea88ab31e0e13e40adc3ed82cf4d8912a23ce4e46c8da456e5d20e8da4e31cf75ba14a895349cf2ad13549d3e5b85451efb7bb056651493aa35315ac71f699c6daf49))
(br 103
(k 6 9 0x8d2ae5444dd5ea626d3ec12a64d51254d278a84d84dab46ba8c8f2bd4ea32511e2a2ab2ddf62dcb1aaca99cc0ce8187a8dae3ec4c93751d8c7dd4d372f)
(br 93
(k 5 8 0x3cc5443f8c347b1d1b0708d54d6e4788f41d3e41d8e9b09f2351e3cd8eb3)
(br 123
(k 6 10 0xad0548fead7db0c4bc4098ec37dadc3f9521f6950244fe4d55d6c54cbe4ad356e1fc4492ab70a69fc8f7dd4c55c9aab6085b91b0f0c131952468935b97c4696e9f13e2dca9a989346a3e36b3)
(k 7 10 0x30cab26e55b5c3ed5a30e0ec70f341c1567f83a3c23e4a56a7d6623c55a8cf31e69793ead6b84daac6b966f316654a3ca0a5e61ab58e0da5e9cc22d364bc9fa8a045986d35a3c56b1c245361528f92a36235e69316630d5347a5e1bcc783863aa6b335c8f799fd6f15))))))
(br 130
(k 6 9 0x3bc7b30c9f13e588ef2cc599deb530dee4959f0f17e3ed629992717eb716a99a4a9f136b293ebd04dd94b15bbbd9e17ea90a161bbdef23)
(k 7 10 0x11f186f711f4d8cf186f75fa7c6797e6baf435e3e678992d5ef2b0b730d622d45bb0deeef0d7678cf2fc9bb5cef8fc0c31dae33cc797855a6ebf0892c66ed78f93731d1f0b70bd92afcd3a98a9c9497b0d8f158382dc60a6ecf4d85ba6ecf5faf467855c557f03149a0915928b12931561ace1ef3))))
(br 160
(br 133
(br 99
(k 7 10 0x30c61cbc67d0c27d1258897a5ceb1312e4584dcdd1340c54569de4d88b9571359adc08997acca12fe2635d138abcc938ad126ab142bf26e6e1173f4bc59844a7d5b3589bf4388715e8bf1deb3408bf2843f91f3bd12ad208911ae710611c4ada8cd48b9e626d9e8111f4d97e6baf4af25)
(br 92
(k 7 9 0xf317e5bc0c59c5c598459464ccbe3e3bcbf33c972de8622f1f1436788b5fab44f97ea3286b740cb42dccf4086797ebb19e49d375f8b35ba06061515fc0c569325ba7c4bd6eb39a8bf0d34cb3c1ac459a66189add7b25)
(br 85
(k 7 11 0x1329b1323e976bf13258b5c67a3e12567c4d422dc9f4d89abf44088149c943a8b11d502f36bc5c33e3e509362dd2724e49e6a40c942ee4a8acdd7f03136284755f838bccb70bf7e9d5aebd0ad304fd8b8bf162d73f48b88b93ab4c110245d22b72f9273dcd74187996f1717e5bcd62645cb707d5e87d9aa4481284205ae5ba4e4ab3)
(br 64
(br 155
(k 5 7 0xb715a1ad7a2656e9b19ea115a22b0351942bf17e2c48b8aead4d8ad26c7ea656ed7)
(k 7 10 0x93acc4d506d73bc33d173be5e2fde71f0a11de3f62e9b679173bc9b5b97e3049fadcbf1825b9e67ec5cef59c4c49d7e2cd6e1e5511064c985ae44c9b2cc3cb5e2e15a6116626d6e8977c9467917286b74d89b1254daddde4947d12549cfe7ba857e24b173dc8b86f89a4ab724abf1825b8672de4aef5984c89b27c9a9e8bfa8c95af53))
(k 6 10 0x1174f96e13f358fabd67c4c3dc2f65eb78985baf64ab316e2f64aef0ad2cc8a86b3bcc2bd92b5c2ddae264d72fe0616f1733c99778b72fc2659e6b8995ba6c92824d36d739a857b37)))))
(br 139
(br 126
(br 138
(k 6 9 0xc715afb18e1c48148d9e204c71232476340b3e6e9b0499ee2a7753fa0533a48ab23cc713e4989f31cfe8192acc31e924dc4f942c72ad7a0ad31caf255244d9562dcad4989b51cdd02d7)
(k 7 10 0x2ccd73bc2cecf568f759c4c5d8ad48d9f370fb678899f64fb3d362b689bdd661f471205aeab16644d5a2cd62c713631d665451e182a8a3dde182bb18e22502b72ac2056e519f6bd0c79a902ad16a23c8156852e7a815188155b5d9f25))
(br 146
(k 7 13 0xbd4d4ef17b510ef5998e8909f5998e102ad6b840acc61b1c931027f478910fe1fd028f5bc545b8ab26a8f06b47ae53e2dca4a3d8e0cab70932ce7aa8a3ddebb1565c93544848ade2a0e6a8b5c569514dbee7e2e45b9469b5d83ed36b728c112bd4d85195a5b9829b40d142a2814daac7d95ac724ea88fb5bae62631ca8a0477a7a17257a8c4d1ecf)
(k 7 12 0x2ccef16e5dc4c509ae678bb778cf11e292b959bdd6f4d1ee2e63e3bcc716e63ac44b8a126d021cd726389b55b3e272f05da6c8f11eb35b9ae35c285771363bcc24eb30c2244ca40a6c8fa489b35ce223e6e24eb308191bed7256c59ae44dcde5e18e5b8b749e925cacc63b5de715)))
(br 121
(k 7 13 0xb925abf15140b5c051a04929ce7e60a6ca12e59e0a1a797e9faec23d5a20c41cb542cf63c4c2e59e146cf5f825d725f8d34db3d7a51cbb47d670f0812dc244895bcb61e07f409565cadcd793927059c3d6e5f89b67ae42ce4e6797f535e8cf4bc2ac9322c8f33e4e97c4d8e2e496966b707f2dd0255972bf0b397b1c4950263b5e0715)
(k 7 12 0x524b919e2e63f2517e4f5ae8faf435e3e7bbbc678fd7b92724ecf47c3ebde6a47c9392e0e640a6c30ae56ecf3dd7a142bf0b97badc26d3d23e50d15022d49ec9c586cab73dd1e4f572cf77c4c2acb94963f0307dae56e19ea10cf5ba6c7e89b9ad6e2ddeebfa98fb35c5fbf60715))))
(br 133
(br 119
(k 7 12 0x17e5b9671b31c46d2240ad4c308396eb931e261d4cf30cd719e5cade47050b72a467ab6a22dc2cd6e6bc6c2a49b2ce0e2cd6ec7488544fab71055bacc87a469bb5c5487b569667f0991ae9b5b95156b3c5686b1f56e59a250246c83d444097a89508bf2cc4fb5c598b35ba249baec5b9ae27cb740b3d8325)
(br 99
(k 7 12 0x13330c1871f5688b5f8932adae11f83c94829079accd375126692aca9aa0a26cbf47c3facc59ccc9a09b9bbf42accf92d4d3f08b5f87d4d9ae59c146b9258387d2ce268fcd6a2166b530c3889a41e5a1ae4d9bc96e28106ba0f714156a57535999651670513e678bb5fd4c599aea5cd64a912368a93341e4a22d1f1131b2660c64faee0f25ae8bf30e7ea1)
(br 154
(k 7 14 0x11313e27d075b99e2868fb3d360fa4d1d57e2a24d13e896b913224898bf43e4b5359a0441d3e13f075b892a442e68983a7c92add662b6755f84fa25af1b047e4ecf4d846e0f4308b488fe24e839ee33a453e1c57a7d12260aa31f5f8489348fd444cb3dae2f47f0428cf133b94f939d48d9a67b92522cce07f26c956e9124e2dd263ab0566ab0755f8996796e50d1f1325ba453e2dd66b9)
(k 7 10 0x2cc2cdee83a7c4d887c9566b714650845cdd36cf09b35966509253e851b3c285027f4c83ac9c4cbdc28d9e5bcdd16bf08b2d49982a468d860c3c9f0b32dc4d409fc40b3e4ad71865b83acdd1b0fe46ceb055f8b7136cf2fc33d365c88b2657f055e85acb45f96f1b2e5673f))))
(br 130
(k 7 13 0xb92fcbd20eb32a22de26c713e6196eef17a6384fc94c377a845997a30ddec10ef4ad32618a111e5f9aeb5a653330c5fbec6b97e08945ae56e28586ef918bd31c30cc6b30a4bed662cc9f5cadc6385fd4cfb166166a9a3df693a88b32fceaa98dbdc1f66a26c50828ea7254da04b95e8ad4cc2dd022dd1f252d4408b7305334797223d6b137789b071a8ab42b4bda8a858ecf)
(k 7 11 0x61861cf51f4f9de2244f97abb2ca5c9354f8b95eb3e4b0f09f2f5762dcfb7b8ef2d43bc40d956ea3c94fb67c4c6b92226c8f24abf3ec5f99e7ba86a615a47972cf08b4dadcd730c679ae7bbee57150d7448b30b549626c75d8b92d44953650972bd31c4d9425cc3d9e41c929870f21e839ae20ebf142cfa9af42d5666196e6b99f2b0b39692241d2f2aca9a886f22cc350b1e2af3))))))))
(br 136
(br 88
(br 135
(br 84
(k 7 11 0x1465143286526d256e22a45def4947acc5193645d660b55b9567d23e922369b23cab388c142cab2cd3f41b5c0d7388f6799f89e9eeb74787d16f5b1ae570836190b6b9c636a70f26084696b3d3dd1e1473ea2e9f2dd3a29cb714f4726250e6aaebde36cb)
(br 89
(k 7 12 0xcab711e30d2b45d0227c4f94ec132d7a11f47a9ccb9a9e493832a049d1ee8f11eab3f823df6655b8a9d1cf711730def052c92713ea293a4bd27558c3479fc798f38b9f69b3cd24538adc5c30cbc4b96e4e91e55cd5ee1ee9aa0c9aa9e171924e4b9215b89708f3ca329f11ab7027563a3a2b4f11b5b5b9be2e0ca37addf62ad1923451c2c46add4eb9)
(k 7 13 0x26c2d479a4b5c5bb2c23c51bed6e65ae416f191562ae429908f33cf223cb75a957494d8a11329b4183da6495c5d722e47348c5aadd4e2e43e9474ca0c9a92324ef38b9e5969f1962ad05156fb4d88307155b5c4993ecb23649d3555a9cf226ccb29c4bdee85b5c4fa746594e6bc6d320fb2653653b3d72bd)))
(br 125
(br 107
(k 6 9 0x2dd170b58b89b3cd244b89f9ef054d853a34f226c4bd371b4caf4438de53893659561471b0c649a3d6ea90a129c8f8b956c7)
(br 99
(k 7 10 0x2ccab08f7badc5cb3c5c8b7598cf538b729c2dcfeb9488b9236851eccb41d1c998679478fcd4f212e47d06cf5c8cf47c5759f338cab465949479728c865c5e622ad174fe421e5192e63e0794655a47b3e66bb0b35b88308f3891941a8446506ad28e56a9d862dc5085320d727f0a761841a3c7b99c659f2b)
(br 103
(k 6 10 0x20c0c186d1d2ba4a6cad28e316918b8b72a29795ae48b8b91070da3820d3653c345389b1c48c98d2e5bae6568b03abf54e265360f7474ad72bd)
(k 7 12 0x59d1c912b48d95226b1b4ad7b1f086a1d665d9562cca961c1c0fe4c51f17598868bd43b2c1732f3face8e22c23e32b3568bd5dbdc2be57d1f2b9085c98d132cc478b92ccac46cb98a89b2ccb9a3a44ad2ee2e047a455259cc48ba37357b846e0ab34ac59ab65eb7))))
(br 140
(br 107
(k 7 13 0x12946c4ce8a1f6524cd5155c5c4b90b11ef746d06266f755cd416a93ca4f71563e93647cce921bcab24c55ccc3c9828dc8d4e6591b216f714628ceb5110ac123655e162770bb193f42d1f9181758247b3e667941c348b86f25caba490b419963dc5594f86c2cb753acc8b8518e6a75a8832ac8f83289326a9e9f0d85aa48b8a794820d6b2f7b8999c48fa9e16c7)
(br 149
(k 7 10 0x23cb332c4fa528fa9c94adc61a2e4bd179483d8cb4f83d9864725d1f17998ad29c2b50e838fb1c50a5212e8f24e8312e41a6ca78697220c1ed4f2911e48d3649d0648d4f0d1424b906b94f829cf73344c53b0c4cc96618f64fc2e88a86d455a574284f24585d4eccc2c88a0c3479761b5138a0d8ecf)
(br 93
(k 6 9 0xb911789a3c23dee5b9138ba6c15f3ccce2ecb09f23e2eb31662ad2942ccf1661273347c5e2649c1e4b54791b17658b319e832e63ec7)
(k 7 14 0x113679962933355a7c5396e2ac7ba0c41a9ccb4fc34538f7a48a732c25c4ba3ccba8c348992e55d76661874311347d9f5d11f6189dc7d9f0d41b1c5b8b716e9f8b8cb0971728f8b89d6187f25d6eb31361564bc5d669f7b8658106a1309235d4a6272f05689f47cce271742c1fc8f568a732cb348906f7055b0c8356c7d8f63))))
(br 130
(br 107
(k 7 10 0x5164695917106c793af43c88bd464225e919e491a0e7e2dc9b8d8639672f48def4910648c93a0e1a4fc4dc6ce618c9b558ab20d0d7b90d12f1b23691bdd7a991465ba9227c51acd060fe3ca7d961347d284cb20c27d064daf5320b71072786a7cc7106658994daf56a2567b246992a695a3649cb791a7cc72cd4f29)
(br 103
(k 7 11 0x95a2735226c725631c27c8f3cc5e274925689a8417a1e53f331234f97af724695a2c86c5e9228f2b13e89a568f94a6c4d489a47494a68e4a656a717a6389f2dc58e6a95a3ca2a569b8b825c8379d0c4b9072b4592344c45cad4eb9)
(br 123
(k 6 9 0x1330d230cf32fa4acc97b1c30e0e2469f4d99627cb71532f30c27eb627e925cc5d676310d27d36152b712f41b1d965242de7e41e5e8b1074393e5b9f5674717a5999630e0ebb)
(br 99
(k 7 13 0xa4c1d1316a2a34924e41ae4a18985ba2c2de9f175987f1bc41a7c5a8de41cbd964c459c6ca7c9c3fcac32e4f1353d1c262cb5e8cb27c38cae6a15641a2d1328ea706956acccb09f0de8f8ba5f35a489784bcae2f3525622c6f4ec9d7223c24e5671256b31e64fb2d53332265260e4783f96f0d1168fa7893aa3075083ccb7a7a2c4bd4f95b0d661bc4fa0c4687f4bd0637cccb5659134ad4f29)
(br 131
(k 7 10 0x27c59a62978a72de7e53c59c5c4fd66a790d1c215662cca9538b1a56b347821692790deb907f3787941b2c4baec5daad3f3314e25679a2ca95b9331e6c327e4fe56a7598b514e2c66f20d965bd3c4d879215664ec8365ccd3f29)
(k 7 12 0x1366594e47a7c53aa4b914ea7ca465894a6ccb0deb94f92b548b94a5672f0b926c37b2c54972b3a38548911726759d1d4e26ca72e41363f96e590fe4d9e6925cacc5484d95293d1cf2cb1495989b2a28f8984d9e59656d2b5caed3f17))))))
(br 145
(br 107
(br 84
(k 6 9 0xa708f3e932ab11711f3f658b0cfd4e8d09b1ee8f3881ce7eb75385f22e6f22e2dc639fa3d9611e7925e4787d29d3f1b14e1ad6e14eb72f8b728d3e4cd1f3f3de92b5)
(k 7 10 0x792d432e5226cb5a4c5c5b9172170d3c92b11b50c8446e170d4c849cf30d1432194824536ab1174d9e423cc64d94729d6eb5a4a7c27ca722eab5642ae4f493c8b51534ad3f4684fc9cf2a722e9f96acb948a743426d6a42d42469cd32bd))
(k 7 11 0x11f13142b90b950a6ccb1868fa9c136bd5dbdc8689f5c889c5d1e22d174d8cb1e695ae46594e8b22e53aa51a27c4fa9c22e1a3cd52cb5aadc1e5424d9722e42b4f250a6e2e2428323eb90f250a6ca3a9c389065c879285362e4b55bcad16106992ac49e927923e959214ad0626626a108f458a14cae41168f265429b1fa3f51ea74f9131024ea0c50a6c2661a94a9c3cc994bae57acf))
(k 7 11 0x44e1b4711e4d83cd24b95989f53c5ca385cc4e2e29d1626c8ba4e45d274cc4c9992789a9d3ecf21a26b134f97a25f4759bdc5255a2b50611f42cf2ad24ef359893a3e7953b1c49e923dd3222e27cc72ce4f4922ea4af48fc34f2d70cb35d020b749daf494f9174ac389331f868d7136659ae995e8a11e58e16ecb0f74d996538a767af411eb73cd96a911e23e260fd959e5060f354a3d962452b53b1e96b5))))))
(br 103
(br 92
(br 79
(br 76
(k 6 9 0x22f1f7ea16b521622a6d4d89b3fa845a9430f1023ccf61a5061567720cfe1565fcd61614344d566d0f722d7e559d5374126a9f9334fd2220d3a2fc60a0ceb19)
(k 7 11 0x9b2468f43c5463248c919b536a10f6464ee9709b0cebf608f650cbf0f245ca18f3a7c9d43234644e8832aceb0547a2c10d41a7441a858213a8323e4151948e1a7956941415192744cd2b44e1a79284f648d051223c93a15479274d220ceb1947a9c0f240bf4ce2055a1198b90c93bcc53b1cf611739a44792a27ea051eb5))
(br 99
(k 7 11 0x24c4b8a8c9d1e812861c65623d0211f511e4fd49d2c95841ab495a74f62528313abb2b4d31903dcce4e12e7b047a74f68308f26cb7b2a5e933ce5614e754a41e51e5bd9493a66418a0a0cde53a76270515a5b8bd15a8109d23cb723e9ba289b3f9d6822b4539d4b73482333f41cac8c8fe48905464b51e55a29c328f29ba3cccf6fb)
(br 94
(k 7 11 0x4ea5c9b1a63fa2a4ea647d9154c8869f6711d53a26cfb48adc08ba1a6c45bed6e47cfb0d34890741285332f0b74594e3cc83244a14cc2c3c889ce4f3a084cd0e1e2fc3284b8ef43436829b699290f34ae1a9d828f309b29e664ae53052570f08b5fa26d350899a5f4743c2de9e86cadf67b)
(br 134
(k 7 11 0x4acf3116751f63cda6791030512b498a74ad068292b7d8fb29c959e68b698a7256fb24f050f345b4eca6912b07545c9c5266717829330bf29cea8b45d2b8c856c5d2b7d9ec918bb0eb398cc2c284ad274d21e64d2753213abf0ce7baac53b4cea4e4830b795a3ef305fd1d3a2aca3afd32754588323f391f691a3e137518bab4918978fbcc8b9a65b8b745d364bcad0341)
(br 139
(k 7 10 0xa71425a87b0c68f24d2e87a472b0a8a3ca18c86b1568296a8f2850313282504fd91897a56331f256348b2c943ccd52b3d8a8c4e5e12f7e9519aaac51551898f6b7056d06462b6269b27e1ed323dcc1136795469293409234ac26cb791a4516fb)
(k 7 10 0x4bcb2a849587b29d42fb099286a19c89928e93a050616e8148891afc959398fb4cfb3a9432565963ed379d049389d1d65e11ed30fb3aadc3ac9eca50d2b27efb3dc148785bc3df62cb27508b71330f09745933192a2878992527b8cad41ed2e2cb23126655bbee5695))))))
(br 76
(br 134
(br 140
(k 7 12 0x7b0ad3dccc2d4f69314e3da0c1d6726b9394ac99b5cef410a7418ea1ee774fd5a17f3f5d84cc55d3c5ad5d068b6bc2c29e7e7b9162b4eec30bf29d3a4cc759c84dafc7301d4aa4dd5d435fa0c219458f937233c8c31aeb51868328614f3f918d799afcc217e35d0661275829f)
(k 7 12 0xfd35c898899af3514e4d9af338b86bc2c9b8faac8993914e6ba6e3ebf24e7e986858859e4ea27ca72825e91642d3ebf4e8539164ada45b8d75587e9369f22d7f411762548b24e7e84d4da7d7e790a7938874d89f1765fa54fea1b28d72ecb727f0b14ec30fe4fe1629dfa1e48ba85369f94c8c908ad274899765b9d6822b4bb14e56bf45f95a5da6c11723a2a42b7b293f4ad3528e8bbf586fb))
(br 94
(k 5 8 0x731495f93629ce71513f5f8a7a3f0b30e46285a7291f609a91106511e57e9d)
(br 79
(k 7 14 0xb51a6bf21e1d6325a9a6731195096a1e68ccd57e2b444e6abf2d5a68f11f698a15d90b464d335d6a266899a647c6469c857f29119419a623e47b4d4e5050b2e287c641e4ae262831648f2d91911e5b3ba42d35fa7450c50cf31f87826e5e87a4f310675f9f489a3c43d392a847a9da64dc7cd7a088fc3cf735e3247cd71af410fe4d9a6a190889c9c8fbf4539af1926e2eab)
(k 6 10 0xab13913355b5e824ccd37d94791afc35d56a108b5585fcbcc317e55c9d42464b595a544d95a6b8ad246d7478b54093a176a12d65235c7f1aefd2dc9b11956a1e465af2f5041fa9aab5f653b0d5717))))
(br 96
(br 134
(k 7 10 0x14e9f2f5450ad29da7351434112a1f62b5a73350d444f9f66997a0b79189f93afc91a4ed334827d3723136fb15ad33cd243497e5085694e79285a610653c9d138292b7dce45093a0539e53ead274bb19)
(k 7 10 0x34cbfa49a44a88f20c87afca74fc645697e47c8f538752763204eb4d4e509a64212b1914e1029b1f68f569e4a18b8539e57b450795385923ea724ea11275f98647d4e9f908506928cc4cfb1138ca843ee924fa6c5b89a9e5194fa9e2eab))
(br 94
(k 6 9 0x1641267b0d31c899ae9598e505334e61a1f653a2e95a749395195a730d3d9e495a2e69853cfe166192b2fc29e4e95a270517e89b4cf729)
(br 99
(k 6 8 0x41b0d2742c9c8831571329cd34125625f5124f2989c142574334986fb093978d24f89f5d91f4cc20ea24ae665d61855cccc344c256c334a0d5b19)
(k 7 11 0xc327c11e9f11ed35a8d361ca45d8fe6988b34c69aae7209f29e899ee66bf30e532109d2ac813c8899ae4dc8e5208f4f97661ca49d09561aae331711917e5a94f293d845c65864f834c8b5f9ec9191329d7e9f1f64ac9d8cb0cba27b3913e79a6634d6a61ca5021f669a3282d453d14e44d3e34d06519e7291a64cce24a89751cf7418d353b0c1a71323d3e4e55a79afcd30d))))))
(br 97
(br 84
(br 83
(k 7 11 0xfb1298698ef71f68297f07276a697a6083ecd3a3cfc69a332b4cc7c8f83c8a33f47df61073f106f78284e9331f69886a64a987f264879fa757ead1298f8f747e462a24ec1c6393af70cb2de0f298284e91badbdc508c746c5c5689d25255d3a8d935331f8ca7c47e6a4f43cc2e7e2b4b7265a608d1e44d4cc7c1947926cf6360794c8419c4a15e91a2366b4710e20d1a11a3ccd4858d31fe3f3f4cd853b0f)
(br 123
(k 7 11 0x31c5998e9310d5f9967f07b41e7e598fb6592952d235fd1c41881184165063ea744e8ca46902494fab75fa7c2760e21c4b91ab75983fadc559ec558971fc232d39fa0d3a995f88ba5c9f8812666b6104d4bc6d970f21e4d5f69189f2fe36107053ec30a0a18532bf34e1a17e4fd063ca65250bf3cd2492a930510e4f87f27c81419a61063ca65055fcd53a47c41c6441d070504ec7d0e3fbed8ead)
(k 7 12 0x2cc409569fa1abf0797d9172ae1f151962b56e47e1e63a4c415196588fcacf315a9f838b32b56e1e6b31f6ad6391f22ecb20e5987965a5c65ade1e32c91a6413f8fc8e8e6596e9f2168a96e2663e4160ead13f19638cce0a25e3ef30469426390a922644fa9e8316f3f8585e9c43193e1fe7e998fc3d7e9d)))
(br 96
(k 7 11 0x23e13ab3859353f48fc662e83a7cb717a464d341d3e0ff0d254276328388369a7d5a65856906a12ac30c3cb71194e9fc8f8a49a4559e61e1a4798289d8ca7d66f71ee3c8465424eacc3ca7cba2165bacc9a8b734d0a11e8fb4d3a23ed350a7cd22168d956795e88c87f23df687a5423efb7e90f85af423e1e43c86c65061ee8fbf448e1b0b509173f50b2331f4d5562361cd1f1f69a7d32a7)
(br 76
(br 83
(k 7 13 0x832b45591e21e4662e795684791a7ba3f2343c1e51e86bec23e2eab5da547b91f7d97e46c3fa761e176f747cbf7e8bf2370f85af445d1f55828a8f509ee8fbf50b9188b9ef3582841dee1fe3f3502363f1b9ac2e1e21a5593a28a47a84ab94c5c46c86a6a9dadbdc3c88f434418e71b308558e6b591e58e3735436524348d861b5cd53b1f8c92b2b6f70739a89ac663620c8c9427347c7da69f)
(k 7 12 0x1074faec2f61e41976286409ad074fbdc20c42e1e5590b47d07419a69d4f85dad56e20a8ca0cd303fa55f7171198f9067dc35eead21e8387da1f155b8b72323f96ead7bb2c8688b2f62a204ab13ebd09f26882ce6522b49f30c35ee15a8b2828c9072331f2e2f70837ba3f0f9a88d22ab723ed390a7c798830d6794faf53abf))
(br 83
(k 7 9 0x27c8b98ebb0f741e0b2912b5e91f21af79c84f8a319d7b2394bf44e5295e98e297394a61b0b08523e8f4fb4c23e4ce2e8f4f9392ec42a7c545299fa0d8e18e1a5338baec9f4a8f747d331ee11e698fa0e1b19)
(k 7 11 0x87accbd15b0d17a86afc47d06c70fd56a7c568852553e13f0d2528cb1d06611fa23e8f8c88f8785ebecb37b847dfa8ca0d8e9317a232b34b91e2ccbd166ad0978fa66948bd2560ef35f90b15b1963a744e9074791f41c3f48fc662e83a3d3e0d247c7c1574342e3f41414469fafb099a3e2e20c9511e8d8fc658ebb)))))
(br 91
(br 76
(br 133
(k 7 9 0x465a6a723640919458a33ccd329cd6bf1a6494a71a6d7878a71ee87afc69b5e3235c9743c7991950546bf07d5f94e1cdaed34fcd46b8d78792e69835e521ad3a8d06b5c9311ad3b415f90f2fcd75aaf4505568c894a6cd75a8f313e6bc8cb55049fc657f0d)
(br 123
(br 79
(k 6 10 0x107075184b5a1a469b29c29c9b23e464b96b1307d23d4ed313a5c8b9a988f26e264944eaf6461647d23da6bf)
(k 7 11 0xd329c55a8ebf11e5388b5fa4423da6ad11e50cfb23ea62fcc70f11a23d6a32ca715a8f6987f22c46a3d7f3f0bf29d3a245724a49d12514f234ea533f4689b0d348b2c5c86387bee5e34ccb29c97bec3f916bfa9af48c96a3ed05b2a822268dbec8ca82bf2d6a70d1f65a85391eab19647ad6a614e4d91e912ec659f70fa0887b2c43d26fb9785d91f2313a5597247c4d1b17))
(br 138
(k 7 12 0x21f4121e5a9a61e6879fc3ce6235a757e43df75309da191e29e8d2ac23d3abf11ed393a0e2746b13a5dd0c46a3e1e13a69c3df7211967d8b929da634c47c3cfb4692f43c8f2ed6b2b1236594155847c3c176cb23e9e95c8d1a23d6a17647ad432cde91d045da35f717)
(k 7 10 0xab1829f860c8d3f0d2748c92f27e0a699231e64fa5cd36588c8d3a3a7cf35f865d3d171363e91f2f25e69b5d2611746a0a8c905464b54da7c35e465593f5aa5576119a9aacbf34c5ea9e8392334dae2626bc8e2e8d20a5f84da34bf918d769a7d4f29))))
(br 92
(br 83
(k 7 11 0x569c4499167521a7da44878a96989143d667d9944f90a5689f43455895c9da64852b87accea5ed047ba520d38693959bdceb1913e1d43a9ec3aa7e53051a60cf4f9c92334e5687891c4d3e4792b3ddf63dc505a73f083b4e7f471a72b27e27e57e42653fa448ba0a9f0f74f67e47c3d668d)
(br 125
(k 6 8 0x3fcac5052223d5a0fe8d95c5c8b85989d34d1a8f90865236570f2a61d51a45e4a244a0c5e4628282a047521e3aaf45990f49c5e5ef7)
(br 139
(k 5 7 0x11a25d3b1904ad1a8f918b311a8f87c5443d9627cab12347a362627c9713f052ac97c3d66f7)
(k 7 14 0x1492865991f2118e0eb351033f59a1b0b18e86bdc959e649811ef393d052308d47c3e2a43e161fc69cfcad43dee0d659c54f720a3cc9f31d1a50d7a43d669d37c9448e7e4ac468f6b2a42913cd1948e9e24e97a3291d3d2611f270fe3597e47c8e2a4fd0d4644e527898d32fe7f41859132fc3591e56897a9e759cc649f943979274a52f1673fa384fa5e7553e73050ea524b34352231c97acd0d9cd05ee8b))))
(br 84
(br 83
(k 7 12 0x9d23c4ed174897a44cea652468988b51c858d29127d0f329290a4d4dee859d632bf15a388d727c913290b4a632116710e227e924adf66525285c64ead30adb4d3e24489a4669a7e5305095a7f1b4340739fc8cd36bca4d227d7ab52462571959845d2b32a44919a69f9893f1619fc8cd36b8fb4c5192624fe32911a69f2b65867b0f21e43d6669b5e3643c69a7d3a12669a7c69b5d1e8d)
(br 123
(br 86
(k 6 9 0x22d173ec89a748f1f70d11941482a2e9e4164a1edf6bf2329289d4348f7db4c07a97d251e31c8f11e8135889a0489a3d26b5)
(k 7 12 0x44d4714f20b47a4a2c4d62625c3da2c8d9cbec44e9e9281ee928b0ea45957537da445a92392a7c9a847ad5259f92354e930f1a6414bfa7a2e4c52f1538698f397d849ad45aa2f1934c3d91a0de8b24c7f23ea697bed221271b27e8ba3e1ecb0bf4bd4f4592f7d83ed3d173ee8e4650520b2545c22f314d6a646a5efb4893525e1d48ca364651e692366afb1032525e8daa64fc8f46c5e1eb3))
(k 7 11 0x1f4959e6b31474f9e6bf25e83c9446a331722e5a9055991908f9fb4dae930bf35e46878f3107b4b4d2308d4ec3e4a32cd713b0f8b847b2d6a1967f24c22c93488ea6b994b511e8d7dc5489a468c8b323287b5c232b344cae45afe9e20ebf10f55a52d79296b0b)))
(k 6 12 0x216136bd7ba0a590d3092a75a604da4a4b0f23d56f75985993ef75f82ae934121a1a67da1eb31a69fa49954e6905f94e9f7b9224e84e453c3c9f2ad66f713f59c2ceb19))))
(br 94
(br 92
(br 83
(k 6 8 0x2ad234ac234234f7475f9d447e462355627e86afe16830a9a3556859670f082aa4869e4a13d9329f)
(k 7 10 0x85b4c3cda69d042cf2b3498468f2cb4ec3c45e0a8788d27445d3b0511a3cc3d969f20e0f68b06791a668e8783da2c87a647585843d330b0a34588d4ca7c41cde2168323e8d4cbcd3abf2167981ec3da7c29bce669d829f6c719624cab14148cce8b17e999c8fb18e2ad7e7110b5fa6449b2d2226449b2e1e0fd35a653ef7))
(br 76
(br 78
(k 6 12 0x21e9704a64e8345e0a69a1e9f12343d3e13e8d42d76a709fa1a8385810659b4c2e1e25c85a8de61dc791225c48720a771414168686a3e83308a934cf24d099a0e0a4d545469653ebf)
(k 7 11 0xf7659273dcfb5387bc14fb6b8a0c2d7f0d08793ed72fe1643446a1686b5d761ae6597f0d7b90b20a4fdf65fc3427d7e42daf1b53984538a732dee1ee0aaa13dea6bf408bf8dc544f891a7d3647d05539234159624c49cbc9f16a1fc50a6cf62eca746953858791ee539cd3f236b827d3665bdc4bd363dd3e49b5da642c3d8d78593ef71064fa9d7f29))
(br 84
(br 101
(k 6 10 0x48d0f10f4f9056389fa5ed343cfb6ba4c79a1e3ed8e11b335f91717f3322d3e9d11791a1e2347da1e936b90f10d35cca4ec8d3ea70d343e867d89743e2e34cfb43c4bdf687b5d26f7)
(k 7 11 0x9f31c1ec899829f7b9053ed8e9b04fc14fb3da9c559e62765e48cd320c4594f3943c41936f38584b9074596a92c2c85a9d461e48b079929161f4459c5133ac2c458fb22e8e44ca4c8cab4891b2ae1e0ca3ed2430c95134fbdc91a8e31d0644ca2c8d3e26b1b87a9cf6bf069a469b2ac93978d3858f742c24cf769a7c7da9d82d7))
(br 96
(k 6 10 0x15613ad3414a14f89f285ae591f6126f72ed4255887acc951261536b9a6617b8ab5da853e24e7e90f85a854e79)
(br 148
(k 6 9 0x8593e41ad491c5c91a9c698bb5397ea312353a0e29dee44c3fc1da62ec929fc3f8939fcf2a71763f94f0524ad36b86b98499a4a6b9fc4fa9d7e7b)
(k 7 11 0x10e559c47b7ba2a7f18e6ba4c868d7558b563aec31d1b4fe163f50b8aa9c515414e5ee42c9f5384395649d4c559272f20e2fcc729e730b388c70fe5dd4c6387f2ad7f0b22a5d89320ebb33a7de641c2ae0ebb15349976d70617bafc42c7f5d91b6ba9cf679))))))
(br 121
(br 76
(k 7 12 0x107026b334fa760e1729f87b2c0fd2351e28a5cc7d3623597230ab99c1c478b94d9970f4faecd714111b879a646d299faa41dcd7a089f9af413ac361627f0710e4ba1e25285cfe0e9f5d86342c698d327e57b288699707a9810f3f699e61646aa44d6164d4d321a34e6a7921669d042e66a1dc9790a363e1579ac7d0583a7d3abf)
(br 79
(k 7 10 0x1154a4c710f435295998e9321a8790d83879227298b9132fd8ebb0ad285a64e8bf43c6bb4e1624e6f143175db04126d36b810730a0e6692a757e34d2317f2924645e1f1565aa41e48bc3c4551a45e1ecb20ac74990f31c83afc266c782a2d3a28453d1e2563e8d43c6384863f27878899962349b8fc8d0f8b9bc4a93f4883591e33cfc3591f17468c724f173cad576b9)
(k 6 9 0xb305c942775dc1c2ce8210b599527d8785d93a951253f93aa913ab383afc53d1f49b5c3797e498bf5d86922cfe2164eafd52c7)))
(br 123
(k 7 10 0xbf35c4195353b042349f0e3535faa421ea71a654d26a610a3a9534997acc8da4e1725710b4735e9e2a54723293953535f8bf2cc9ca6b1b14f2723635e4f470a95fced3f0d23694a3241e5e1c552c71f62b52f26b0f1825ca7c244755ca3d6717)
(k 7 10 0x5982b666a163899132182a90ee93a6a99a3ccd7e9d20e116bf86a2e51d175998e2e41361a9931d1707f284d226d355c933074f8c71724ca7c5998e2a6a8a84994fc1cd794a9c0d2c12e49086386a650f172538b9284a7a3c1c28627174f853c9d1741d8ebb))))))))
(br 88
(br 148
(br 121
(br 91
(k 6 7 0x204a948490917408a7a2ecb54c8c23d9e23c9f4c9868ba5c2f99e434814788f0fa9f4d8cf1023ea7c47aa5ae20e86cfc63a1a4fe062a4818ba3d96b5)
(br 99
(k 7 12 0x11797acc25e0e41d0645e2642d1712b89845b14fd8ba041fe66839fb2110a7e8c52ec366ea105f8387f418a797c89a1a8362827cba7d6b8a0cbc4287f2ed3d66ab126249212050b42c14216818388da1afd418ab24d0719e830ba22a89a0d0227e834dc97c4d268f6288f08f24a049398a85975ae2042931345d1e86a4d96b5)
(br 107
(k 6 9 0x9196648d5240e9a0734fa8459aacba7d19629a2e9473750885a7c46a9a42d272ea04a955c5c8189b20493a165d4f88f26e8114d5851f2354ad44b89b42d562869b49e462d423c9f81c8d5299)
(k 7 10 0x2ccb505d59a5c56566214a49754140aac4d89b89997230c54796616697117599969f2e832d3e8329e4faac59a5c0ab62a3d8737415030710626f05908a105d9bb147e9322ea6e1a13626d1393c8d3e3144366e4350341a26a113786a6d02cf))))
(br 130
(br 76
(k 7 10 0x7f86b2c2ec47b0cab12e55a7e6a23690a1a9aa7cdf070c35d9231234fc9c4fa564368e8b1479188349a745dbdd96ef1962432f4d8b54ad1e4aca75488f2429b32ca72d4974f830ca918def4b0bb37cfc9189783a0651c9397c85deb70f765a5e3bc55cd49aa1a41d1b90a066f090b2e9f230e65aadd3e1364fd070712691b2c26cde4fc6d7ad7)
(br 66
(k 7 10 0x61bbc4d48159895a848f13e51d1aa729eb363c6c45819d2e8b0ef4f9bcc35994eb70834f8836188f27d562ccef0ab5398735258c728eb30a759a7cde2cd0213ea75bc1c186b37b85acacbb5b85d87fa3a5e932dd8e4ac49a0cbb7786f24e832dc5bc1c45a9e55d690813c8df7599bbd3ecb)
(k 7 9 0x1269aa26c735c779aea30d729c5db0e6a20c7b2cc31d6ad730cdf0704d9656a0b3354851a35cfab70d72cd6e659071de5db2e6611ec7136b716e24c8f63b2c818cb5e88f63b5d6a46d072dc5b92b77b2d8649)))
(br 103
(k 7 11 0xef0d75662e35d6a5d1ae81206465de27cef2f47788f3bc55a6d3e6bdacba1df0344e8e991162c86ba0453a2e462268f1169b246ef4b889caca735d6ab708fc8c4dd36818ba065e8a73bc50453ad433c8e1a246a781a0e8e11f5c9de2d54f230a73bcbb194f877c648cae576fd)
(br 133
(k 7 12 0x10707f59c3461bbc8385596b07638b922e9b29cb323691bbc5c936599de9714eb55ba4483972157075388c9fa29e0e851174ba8d663bcb314eb55ba7c2cdee5b8c72cc639df3783aec22eab22ea712691af48ba0686841a5c20e5aab9aa469f3bd322a4b314f91bbc4fad56ed7)
(k 6 9 0x20ebb35c5d93653849b1ca76584da644db2daeb51ae519377eaac29c9f16ad765c8c658fd538b34b9560ef50c1c5b8978c8a706750bbe46fd95976c3)))))
(br 140
(br 130
(br 91
(k 7 11 0x12f1fc6f21a8dacc2cd2256b1c8198e4ad16cf23698a762a49d46cafa770d196c7938ad35cbb9b8ef2cc9f1f646d12ad35e5f5113e5498e33d2f27d365385cc5d2f5982e69a97dd45ca65de2744ea369f2cdaf0b22e0c7a6c5d1b9a886d0c8bace4e1729f31cb1986ef172469492b5f6b3978a93ec0b3615151e4bd72ef91917054d8d26234b93ed672f08b5cc8e56f7)
(br 145
(k 6 10 0x5fd554fb2ccf3bc568a7608c17791b3bdaf0b095a3c95a6ca7046cc299306bad74f9522bad730c29dae61b05def7)
(br 73
(k 6 8 0xad27c4fb5c59952f71ae4cdde8b9177bb2c4793e2cc6f23c9f7bc6c658cb7787795acb10a6086956acdee13e7ba3c1ee6f41b2d8e16663bddaf2f)
(k 7 10 0x23e9aef166d7276cb0911969f6390b6bc6c27cc332dde2cccb639af2f0cb7792216665bbd760c6c11eecb182b36bdac6384bd3a25e839fab4aaa56c16792f182cf25eef10d779962b49f97c5e6615a60b3cc709d60bbc978732743989f4ea0d828db5e1635c5993e97ab429c834f8c319e61a0dde23cab20d66c10c72ccd7978ab478d729d3f1b0de235338b8599dead61b2def35))))
(br 133
(br 91
(k 6 8 0x3bc6b8ef87acc59976c721e538996baa48b93610f8bae5135985cc5c8b265de9709f3bd3613e54d354e3bdaeb5)
(k 7 13 0x21a1ee839a9ae9f1aeb32669ab1c5482ad064d973354f9352a5ae5985755a20e6a9d166b97795d4d58f2f10f53815a839abdc435358f93587a9d664c441cd48512ead7789b0e6a709da9e99418264c2839aa7c53acc20d3e4d5664cd5a27532ef6b89f0c659b5c1866661a6aad63c6c13559bdc5d9664354eef1de86b3c5989d4fa0613ea90bb9aa75de09f33eaf3586b5d062cc9f136cf15759a9d56c1))
(k 7 11 0x32d231eeb719663cd45994e479963dd6f4d21f2f1664cd45479562ccb748d59868ad63bf428d0344d3e3789b29cef1574d4bc5d9334fbf6b20a74f8a7abaac2ad3e63cbe6a28c97c4c95a2c56b1d6e3052f15afd0fd538fd5c8b977853b0486bf50621ac195a2c44d32454f74bd5a29c265ae53a0d8221a832ac3dd1755a6c0f28347a9c538ba2669ab97ea7e46cf)))
(br 144
(br 130
(br 76
(k 7 11 0xd712e37845ae5deb71964d60e41cbb09d4189f2ecdecb77ccc27e0e27dde11b2ba0e0aab937a7c459720c22c89a9f4ebbd96314b909ba2cde9b32c46e4654a9c2760646bbd6e27e39a364ea0c4ea366f25c274733792e4192755a7c4ebbdaf47)
(br 92
(k 6 10 0x32cb73cc45c679de83a2c83a9e8e41c79b1ccf3be668510f5b8f3678cb2dc5bc1c2de36a7a3d8424e83639de8b94e286fb6784f94ecf31c678ef63a5c67aae66ad)
(br 84
(k 5 8 0x21e79899a8eef1e649b1d06cb13e06537b2cc37796e2248316e6510687c6d4ec1)
(k 7 11 0x35c2eccfb5a4635cbb33d6e16e65a2e8f6108a458cf1664d9af471af2355ab4799963892f41d5a41ccf35e8630c30cc725d5b2f28f07116214decb779a429d7a4091620ea3acc47a7c51e0e7799e5ba2d0a1265bacc9f2042060e30c47cbc8b986a3c1dde5ba2d5a2dc679f66194e8304d679334f8ef35e5e4cca72669f839bd8225c9f09f8ba1ea718ad7116a3ade3689))))
(br 121
(k 7 11 0x4cc5c5cb3ca3a3e898b783823d1644e2eb7086ae516cf35e46971321070313707ac81368b86b3c3f51620e7fac91711f335cb1e6e0998692b5ca6e89b3cd791a8425b5983889a0ead25eb3638996baac5b8b332e2e1369f32c418bd4db3cb74c85ea844bacc264a95bb2d870f)
(k 7 11 0x60d1d0f0ad3068f0d1725693245c548782e542ef3ee072f045a7f0d4dd4e1f70d4488f1164bc34ab4c89f91545d549f853a0d168d5cbf48fa6e6594226f151026bb3e1e0ad4096e81986cf7d8479728d19e5c95a5dbec2b5f629c992a4e211acf5caac27d7aa17e81df3761a842f91e2ed7aab1766b8a12ed86fb83846a9c509f6ad0a953c3c7d93587af63717)))
(br 130
(k 7 10 0x1667794e61c3c29d7a77c8c29ccb3beae9790b0e63bd67474ce0f1717a40a1a23cbd21e8ba047d8de2dc37c1d4e24e429bdde28ecf3cc53c1d070dbca2414e65a7c0b2834ebbe6a14e65a7cef86877b2c39a9c41b5d7a9908310f8bbbd6630cf723c9986f8ba7d9627c831d448d064f9954ea9)
(k 7 12 0x868a75ea249945c5050286a6a5e93214e6554c2c2f53254bcc27d9624d6646d4e3bd862cc2ce2ed7236a7858b332cd77989f22e9b17aa7679e450cb73f61a1766f06f4db5cc333c2cca932ade2efb10f5993e2cc9f434bd2654e2b307798b302cd25669f23c3c98627d7aa78b84189f42d4f0304d94e79266470d1353151e1f687d249f4d891a6a9f53c5d9eab)))))
(br 96
(br 130
(br 140
(br 103
(br 40
(k 6 9 0x18a9aae421d36435261d53ead172544c586a842b50e418c32c8831424d94e41cac53906d7458bf29c5c94e6ba0d3e9d)
(k 7 11 0x22f5330c4187b30d5a959af030a321a9ca9c53b0d121ec834bd3aef0919c86518697a7656275ae8b089aca7c5c9ae29e72274ab2e65e2e495a9cd78b84d459aba744895aab12b50e6ab98188911e5ca9c5186d34c8347ab41ee8f35e6a2ca5e9d7793348c93246590a734cbf20d1e4e9565ccd53e75))
(br 91
(k 7 9 0x4fa748905394522448a6c5c3b9365f88917e9159cbeb6c511730c7dcbc3ee5f2b59923778b929c91bbcd309949646bf4fbdc27d365f8b97789f17f0d29e9f8b997acc2261a1d572ef9c89f136ef5d89b0d330a9c62a445393e69a245993e185de9d1de819a65fa65af0b)
(k 7 10 0x89a9d769f25e40c48c3491a7d4e1234fc9d76264a0c9c2a5332f62881cde16bf17e29d3e236a75989f13e9986897ace2ef71962ec47a4a4cca915735aba7d4e0baad11ea2a1aa70debb16621d5a1130d53c2dde07553853a1c4fca29356aa44487f4e89d24ceab3056a1d424c843ab4bb4ebbc8d92f5992f77a7deec3)))
(br 156
(br 103
(k 7 11 0x102a328447a9c5394262aac629373eca73aae441889929726184d9a72117244cd54e9f13e26d0211653c9ea20a3a2cd2a10fb23d561f645ae5368162854da6a722c53a7c29ed627ca7a39a437a05130d15a44837a8e6e0f2a70a1186ad266a7919a51e186ad28444d4e618d289868ad106458dea34084fa2c4850d9987b89a46a75cbbc0de810de894d92344c37c354e22542bd)
(br 98
(k 6 10 0x4dd1386afc54c89cbe6621f0d2cd4e2cdee0459a61aa1204938979d5167daa41d6421544ccee459761a995faac29dde5986f4488b12f4dbed022e42e8aa22e170d12337bbd32b7)
(br 123
(k 7 11 0x14e9f14eb313542d4e2642cc9f53d464f0d0895c8892fcb91a6a74f89f264b90eaa75485cc8dde112a73ed66b7156266409529b284de09a69a6ca14c849a8499538991965d96e41cef35d3e6f12b8689f8d8d791a9d12bd1de558fb29c539421433744bbe46044c354ea914ebd0a744926b3112225661130d53a7e36c3)
(br 133
(k 7 11 0x8dcfc55afc538755fa7eb71862fc44d0cd79aa7c6b83aafc898eb0721ea755853c1d861d4890751bd733f5bacc8396e1130723655c3d4e0892ec935093e53d4daebd1122245993eab30d4e2cc93a9c838de895b89397653aac53add7e083459129f1129913ea76bc346b92548d4e2fca7224448eab95b93743586ef)
(k 6 9 0x1524d53f27135559274d53e61c1c4852343586ef16e6196616e53987070b9132bf29d57274f8d714e6ba64a116e3985ba9cc386a257a224b730ddebb)))))
(br 144
(br 103
(k 7 12 0x3cc6b95a2669d50d0c53b4c5395a27542ef106504bb2845ea6cde2ddf6246ef4dd86266691bcfb20c498de6986f5e9035315a2f57630d0737928d320cc316efb9789b1366ba6e8b30de68922e778833cca18592ae5e7545850cea8b29d3e1f62873347aac8ba8e4ac83b29433ce6650d8a9b27d02b9)
(k 7 10 0x6f0c32ae0e9f3bc4c8990914cc9d56bf1074f834cd226d3f0755837a6a95c1d86a7085284fe13347a85de14e4faf427cdeb716e50d0777b0d122dc1bdae5baf45f8fe4d96e9f186ef4c841d3eab5caec5387528e51cea995f9371366f1123a86f21eab40ae451e823bd6f4dcb92fc2e68eab97a656ec5))
(br 76
(k 7 11 0xa72baf45bbbc26ce62fd3a55a7c6585da7e0e10d27d57275390d5f8a713ebb246c377ccc5f88143486afd6e40c2ee4e87c348394f1755b147794e6997e10d53a7c41942ef61853a7d0d14f1755bdc26e86956b74d8b777835adca2a4e8688381aad7e09f41942bd1124d97eb76b90d2a44ea1a9f106bd10d4d5074faad4f0b)
(br 84
(k 5 7 0x17e53adc29e167bb0c48d7eab13e8594ebd2665e85fc2cf717e87a2ec55585fc2d6e81)
(k 7 11 0x30c23e6a86a7c1d4c59aa1aab2f423d8614f3522e81678598cf4d94e33d8b17558cf29d7b59029da637adc3b9165393ecf1ee798a783b0e1a3bca733cb70b737a7cea4cc3eda63ccd726c9f37adc1bd3656946cf4089f0ef3d9861df0d4faec4f96e6bc2c379764f861a75423ec6f1f75f15c7da0c7990e2b93f334db3c2dc83938399be2e918999bc87cde4a1070b83a9d7a89))))))
(br 94
(br 133
(k 7 12 0x9f2ccc329ca92645991b539e414e5db5ccf2e84c93ad74989d8789bb3c46d3ea7132d791a8454aac2dd6611f45a24a913e996bb4c2ccd729dde2cca73c83f93e5bacca7558a0adc59886a253ed7699471de6b94f231236b861c8dde7314eab126b5889a0c354339)
(k 7 12 0x11309b35ca74853b0f05953e794c889908aba268226d57a4c34538a767877aecd748c5d99f0f5084dc3c2252737aec1bd76d721e5dadc1956ecf7d8a75588d8449bd76a72365db5c3f54e1ae5d994994db3c26dae5d8bb0937eb5ce635d0f8d8cf25e83b5d3aa11761fca153aae431711730c4c9871f8796e2429d20e27d411355053f1f86b4dae21ad31214de1e8984cc84b4d053986a859ef3))
(br 76
(br 121
(k 7 11 0x33c7918aab11f87a0e85b4c3a90d628678a9629e66233c4cd3e9d90afc2fc284b990c7c8fc4c5cc2d3e2aca12dcd78b91f2dccf35c47e42bf818b71366289b31542cf35c27d76135656793a62afe1b41)
(br 103
(br 133
(k 6 9 0x34cbf13eab0aba6cb426ca7559e4a10b98f9ae17f35868a0a8d372e50d285df390754f8ef36939868d740cefa689b1eebf13e77ce429c4eafd3f0f35e6b19)
(k 7 12 0x207311038fc648990309f539e66244e424cd2f30c2fc9bab94e6b9ee9f8ccd443c8335c8b8684354efd17eb78185cc0c8f8b9a3c4d0d778465063bd1935afc7788f69a9c9b0d659556232750c29d41ae486a845ca1a69942894fd042dc4588f2e69b197d90d484a6c654229c9b0a787b149aa5e315fb211365da1e29c9b4fc655717))
(k 7 12 0x2ec8ca9c4653eab0a78c8a72eddea1083285de5346995646cf33526a869df3917620d524354d237354fc654e21a1d5df2d1565f9df3114e43d366985cbbd0d5fd04539ae29c9b558ef434778752753e9c89f3bc4f9de6b879254dc9d6bcd489a7f4d5fc656f0b)))
(k 6 9 0x9c9125cd04569562ac794e616c31865b842dae9f2dda62745058ab75590b156c55fbcc43d172e485a1b3996821aad69a2426da65f91755ae68210f61ab487a2e9caacf2cf))))
(br 92
(br 103
(br 148
(br 121
(k 7 10 0x226c74848f96a5fc0c468974f89b5f8a0c35a631c639bc8b5090d40c85b1c85a4e91a7c86a5d6a811418691f4f90346881c9c9709b25e1b375089b8fd4bc35035a9211365bc35035f9a69914226d0228606274a116e9b4583b8c54191e9d09322d8aa163893a4c4fe4a811275a9753f05)
(br 91
(k 6 10 0x105434126ef4c94f130a782a4648cb222c994b9a72b026e26bd3bd17378ab08ba332346a0a9b45862a354e44d030d33b9374312ec50ab81a3d3291)
(br 126
(k 6 9 0x4f9324dc53a872334d1b2109baac81ad5062d47799c5aa3d3e8120614f035a85395647c5e6e698b52348fa86991038f99c206b540840ad53e8f91a3291)
(k 7 9 0x12395a6b1345c91a6b0326a4653563853cfe07050b548e5631d17898a12d60650d3582a04464d39589f12b69af6264d61611e91216a18b885c7c55c5e063bd2b22e77c2c464d395848cb62e25a4dafca3b4ddf1308f20d6a44c48c7d565fc0e5e99))))
(br 144
(br 130
(k 7 12 0x206275272734c2358e4d5274093f330c27d94e27d7e136779f72f0ee4bd0e5a0e2449a47522e7da04ce08f4197e779f72f13f434e8ef69ab4b1a46698d392822c63a3d068650c8f1de62c5c26cb2478ab62a2c45bee5eb709d9b85093f3f112d308f2b89ba3c4fd0d069d9285f9424f9373f037a5e8623e4e9d34e661474192e495a72b24ea19275096e4cd654dcdd16f3)
(br 94
(k 7 9 0x234a10bf43d4225df72f132539f624afb8badc04699d4e8324433a7e46fd226435134b89713e830999f82bc953a9b8784949987a1a9b6989125cb727c47e4a9d0d3a089d1ad1a995f8459c49cccc9940c929330f04e9c6824cc4d42f3)
(k 7 12 0x9f2869c9258badc4591316f0d09119d1715a188d27d1949c7dade2e45c4fc3c2fcfb5bc0e5e9920628e8d26c87a072712e5fadcd34cbcc5b8ab2fcfb34d5a40de6968b73cc55a7c40d568788b7d9a72f0f38988fa7e1e2acbf81d0440d0f97cb42550f97c653243d0322647c9422e728ba1eb72062ed233ee2efd20613a4fc949987bcd1b35)))
(k 7 11 0x1b4819de6389136adc19c22d8a915bcd4285de2862e13e3be1613b2526689cbe2e919a8142f79cbbc8b11f45477bdcc29f1de3bc9f515399aa1b0b24a4cd5d97c5e82990614f827c9c9d66a1c46149d049156846845ce4ea2246156d0445d16778c563a456f05)))
(br 121
(br 148
(k 7 11 0x8f91ed30d32ed1eab31c5d85d93b0d13b034cafc12e812ec5daac40b1c31e16bfa090d2049709b3f63e89997179189aa1653e4ec705a975770782a7c4f92140c264814798b1746847a4cc55588f4948589f2350b48d3c4864e9fd060a08d47c1da624a4ca757eb7)
(k 7 12 0x9f11e23c9f82b1c106715e90d40d0734d32bf1175b8b7698d38797e24eb731c27d3a50c4688f1dd329d5b9a70f07727d2f4cafe83151418784ca5da609f9290737af44fa657f1f26621e9f8b88ba7e8227e0a12abf10f4691708d4ec9e8282a7d32bb))
(br 94
(k 7 11 0xfb5ba4491a7c8ac3c6397e17e994f91b13f0753c146388b29d7e12741d16bf29d460ae910f791a7c23eaaa457ed34c8308d30c2554dabf4583f8eebf34d32915b8b72842456eab8b89d142a71de24a9d5f8a153a8c3bd2624a614fb2c3089299d025047b85d59c9522b713e126ef6987b1230b13a9f5f8a0a42670909bcc29f07fa1a1a915ba660b29)
(br 91
(br 130
(br 148
(k 7 11 0x3dce52b27c990ce41d3f28659bdd3f2504cce61a21a13245bbe1739049bbd0d9c99c22c859be7230a7d0341041c24e9f2f3aa15394589c9d49f5393911677a34939df410c2818458de4bb149377cbc53a7d332110718a49cbe422750b3dc937788d42d4e2353909f21b0b9ca9c11ac57788f25ec590a1a99a78629670b24ea1862a665f211ee9cc3682274f709f2ea3c7ba0e102654585d53ace4a91)
(k 7 10 0x117378c745d1a31cb397a4418b3f22e9f18a2ce92145532f488639de5993f2f21b2ba0bdc3bc7793986ab430a7e8231462cd459aa4265419cc35230b13f3be7243c87ce68209b379567505d59926811de22d5637a665e58477a069911b59849cbcef45ce51a45c2ae728b11aa71415592340d1a1bc4dc8cef97a668f21))
(k 7 12 0x45d8a9121e4f8c5488c59a88b9dea191c8b9acc513e4fcf79ca1eb336a1b411033bc9f4368209f4e98b352830d48a641de8117e69c368248c2cd029710da094140afd3e2730d2cc59c6c22e8614e45ce61abf08b86966d322e5588b4357e69a043790329f353bd16534b33162e1dec507f1b66a77acd4e8d1033be8625d8a2ac9786a652329))
(k 6 9 0x8bc2cc512262bdc8d8b311e9f8389f5d90f25e87a8e5dc1d8b2117646d4e435ee13e11e9f2cd23350bf53c2ea7d2250c345d89f53c860f29)))))
(br 84
(br 144
(br 130
(k 7 10 0x27c619c48f0bf6193ecb13e27c4fb4d7e9920e7797e63ab4658ad32d8e0774c8e2bd34d7ef32368391b275964e4cb18f1b41d86a718e77883b0c8d90769add4e1de27c591f56ecb0a39e65969afc1870746c82a74cca40eb073883dafd3212ecb41c56e0f390ee439265397ead10f538d3779372532313b355fa6586c5)
(k 7 11 0x43cab0c746d4e8d4a432d223f53e236a709f236364eb2e1e29cab285aebd0d3838275870f09946afcd38f869c1cc724657cde9793ed70c78193583afc275ae09765a761e1970f16f0713e97b5da60e241d8692a757f150d36b84ca757f1f5e8bf26f17046a757ec31a6226839078a9a69d5fa6652f3))
(br 130
(k 7 10 0x948ea4e98abf24a2fd32f713e15ac527442d5156cdd7e2758e2b4cb1462855b0b197297782d73746e72cb061498832fc9ba649b8938698e519888727c9350ab5eec3053a653e29d2213153a7c1dc2bd44e234cc2ad1de434755f845bbd175990d46d4e918589f0c728ab44e4ea3bca74f85131d5b310ea112b32fca72893214f1b51b2507d92afca794a45eeb7)
(k 7 10 0x5f94e6b8778ef5994e911258b91b22dded794a3434d5a6b8d32b494a2a69afcd711a43d3f69a9e620a769b5c86956bf17e46d4e6bd343dd3f5f8d353ca52299046d4f318587ba6434cc516e275a6bf09fc6e62a74cc2e6a4ac2fd6e658b732ca74ca7e52c3)))
(br 130
(k 7 12 0x18e9329c6393ebb20686ca42b57e2b58e9d02b66f0d40d7e6b98ec513e08185d45ab66ec529d7e29c4a54e5da3c5dab58e06f4193f0d2646389386ab5ee29cbb14e7b88f5da6485976a31768590d7bab5dec31865da421174fcdabb16ad781810661dacde1b526bb7789313f94c8d3e1769363849cfc41a569c9ae8b17e4e5864e576ef5186d186ef27c54606ab1de9d0c32ea461ee939cc342eb1d5acf)
(k 7 9 0x176fd42c479467e823dfabb4aca48690d7788f224c514e23cef5d8a70bb29dfb234fca62e990bb498bb918bf13f8186d8baee521568b3bc35e0729518ef40c40e2b4d45c9cc341ae8b62aac55d3f819564ac7baed2a86ca532cf))))))))
(br 126
(br 100
(br 92
(br 136
(br 125
(k 6 9 0x10522b1758adc8b88b49b5c4c91a13647c5d7628562c712f5b85ba4d7a1572f23c97add6622c58a3d232dd8ef70b2a5eab26cb14597a2643da6d8ecf)
(br 137
(k 7 11 0x11717ab7142c71e68b96eb322e5aa7c6b84f5164fb5c5a932c78f8c72cc6393f492f5ee9313e15f9a96b518b826aa299639177baec1f5262ca774c97a2d49963847a448b83d92719e9f5f9a9f4af8aa991654f439488791f66ab54fb3c33d3e135afa0ab720ac7458b733e6613d36d145991eafcd62eb1)
(k 6 11 0x67c0cc715f4fa2e41457e9e8bc552633c55accc70c7ae93d8bd143e95a2167a27d9f3512f19ca32b5161e47f8bc5467ad63e07d82ca45593e63bdc4f8992a29f81b3e32d7)))
(br 144
(br 146
(k 7 11 0x6393f173ccb2897b5c9f8ba4c3f9f60fb40a4dae7987f7f85f9aef3b2c544f97e31e3e47c47caa699fe0e1543d9328b34c27cfe51d4f52ea2264a7c151669a4daf0b1e623e8f8b9fe11f173fc23ec727e2e7fd8ccebb0bd1658fc2c40ed2b8c5e2627a81082a4d02ad085458832fe065ea64829224ca7dae4bc568bd4dc5df6cf)
(br 125
(k 7 11 0xef08577853d1677a4c8582adca8aec4d51e2c58f1f0935b8bf0a13fb1e4613645b1c4988d3fadca996246a3e2f150bd162a8aca8aa2d6e26d8e25e58cd42f53656c562e1654bd7a9b1ae978d711737b2a4e0acf)
(br 139
(k 7 10 0xc727ccf09327c44a8e3ed7126ef19e4bccf12f45c2dae23eb177a1440e2622435d1258a163e35cb334c6b86ba2d0a69c7e7b350cf2c5de2c60f05156568894bd460aa45a8d3e5350309f2ccfe5dd24a48b38fa07510a325d12292a12f4469331f3fb4e0f15)
(br 153
(k 6 10 0x10519f130d38aa16524bd82c1c555fe24426f1bb2a15356789b24c7f0b75899f3f08caaab75888567a2c49b4e0aef067c0d157989f57ccf41e16d7)
(k 7 13 0x19f132165dc1c5d99eef10baa90b9aa2b1f082c1cef5d9034659e1e7652ab1b4d63e35c25f49828854156224685414a4a870367bbcaaa6b1f45d74779fe859133bc8fbfd0baa91342e6a2c50b8291f2ec89b3d0b22685cd489a0e33cc72a9a7151ae8aa17054c859c1495b5c2dc81cd418e5bd1ebf0577ac4899af1547c265af0b1ae46d051630377b3d174f)))))
(br 140
(br 88
(k 5 8 0x16e8513b40e0a17622d6eef2cc4b926c74291416eef919fe08b6396e3dcd34ba162e6d)
(br 80
(k 6 9 0x1fe6d0d37792913e8ac15ae253052531763a4c7f8932ae5e11ab331e2e22b2945c4cd17a4c153ef718e4f84fc0c7fb1cef45cce13ec729e92bfc2aa4b17a88ff18f2f27c82c5deebb)
(br 72
(k 7 10 0x19e415ae9317e7b8f76ba3e3dc6ba4d1f8ba7c7f81fd0af7558f75b8f747d3e13e0ceb5415ef1749acc428f71a6931ee7faec4b92648d3ecf5a8ae8b327e932982bbc94a2a0d749ca45a95635d3ecf9f8cf16a33e0b29105a4c551617627d9f252467fc56a303)
(k 7 12 0x33d231ee8fbfc678cf778cf24d8e11ab340dfe3dc81a5e25d1abb0ee81b3ca28a4b3e4a938b84cbfd2345c7f9252d62e23c999d88aa649b818639df2308f31cb35a86b91e9922c5d27530cf9296a33e768f8d73bcb3132c749cbca69154945d448f72d46bc0d1f4ca7cc351))))
(br 148
(br 119
(k 5 7 0x85265070b167a471b1434f94358942b0c144f9422849eac50a21493081246929f0d342ac66b17)
(br 131
(k 7 10 0x28482cfd174d44ca2e54e4abd14940ea213f4950c5428e1627c4f966bd488a310b59ad44bd664fc7cafc0ea2890b35b956143054fbdc0fb493b8a4a7d662649f63a2e818b313ec740d1750aec99842cd62eb1)
(k 7 10 0x127171464cc7c3e8bd4cc9424e2e13e339473513251ad63e13f0b1564fb3c8ba16b09619ba0a9392a042f62e2070b1032f62f4b2062fd2b5857b379289bc945593eb58fa4442cfe45d1f2168ba0a5ec9526a1)))
(br 88
(k 7 10 0x4cc979ee8facc82b1caba3f172668bc1c48e0a266852aa9310a26e3ecf23e3dc8f99d26bb1428f91f4f4f742acc4d8a108a854b8451fc4588a6749b4e2eef1156382de46ef142c78289a8a336d562efb)
(br 80
(k 7 11 0x28a92c5c22cbd92a7e092d448b34cfed78bc2c48e268584d4f62e48d1782bdc31eca9e925a89133bcfb2a29ec5deebb1ee6b949598fb1268b1327dbdd8e0f395d3d334957a0d33fc1c22d025e90b2349f3fb5e2f15)
(br 72
(k 7 12 0x8ba4d1f214b52162eccf25e414b54f9de932f6262d485cd63e3dccf1ae5d8fb7b99f2f20e2adaf0b2aa3ddde838cf6b9358fa7e2e4d09b7788ba16935988fa2e654153e2157a890d71ae9347cf75991f126fb1494fa3e49b5e2e33cf741c45a4a8bb5d7b15)
(br 64
(k 7 12 0x246fb22e45cef24b1349cf43ddf683867bcc7b99f238993526af33fe3e47d331666bc9617610779f6bb33e268b856c5d233ec452467dd863e0c733d27130bb33cee3bcfb49c5c25d6642d8e28c972ac9f5d8772b53d678cf0cac722eef49c7d6a23e67c8cab89bb5cfb6788f8fc5c8384997b376bc2e4a246c723e4d69e92b3c9283facd1f8bc1c33d6a9283fa8c9f24e2ed73ee2b51)
(k 6 10 0x3dde69199f1311b1f0d79a98e5ec2c4d62e26a3bcfbaac5c839f7159d88aa6ad709ac2daeb331c4d62eef498a48db172348ba2b2f42c46813d2b8bd565e85cd63e4d52519e6bc557b51)))))))))
(br 86
(br 119
(br 103
(br 73
(k 7 11 0x612a69fa769cbec1dc4726c4d4da35c8a713997112f8ea0b491b51f511371f71d07d0eefb69c5ce648d1345d1e3ec7d8918b6b745d1e5248e618dd046b9f6698fb3984313f30d84d34784ca4a8ba3d1f032adecafb8dc842dcf7898fa237417da3e485414949b9a7498b9171f7610f7251ae7dc860a81)
(k 7 13 0x16230c7636204731364bb4e2f4109726c4d917479868245d0246c23dfe8d9851790933474ff2824bc712060b1313e4b87b98481306a63053627c9b69c5cef491338e9210694b93f1711b90aa31d15146d2e4f8a8984c147c64e645c39a5da613e4798f1941cec47a364b82d632c73fd064748cc8d371f10e4c93f03))
(br 123
(k 6 9 0x2845b9876191c14aa93d284b1a2c5c31e3e24cc30c350962872663a30c5b9864dd275709f24cc35089f2dcc330d260a55c304b159a3e2f19)
(k 7 13 0xff08ca468b7fb1c8b88715d1d7facc5991769a7ca8a4623c814862e9307da3e768293d11f1f8b9394848bcf415c8745a2f1f7f91725c45e369f1174f88bc7d2eff6991722f3908f99c64a385851945a3e662c28cccd673b40c478857d88b3ee3a2062e82a4d6e23b613fc90ac22163245e7a4e5618fa3d8616efb1423fe3e8b14222c8f8fb0d8eb1)))
(br 107
(br 103
(k 7 10 0x9328c51c7c27a2a2ac55c4e834908f8891f445462371f1f7114d892b043ee233f0734de820eb4160c5d26a91171571fa48a8984215572120a8111740b048f92142c6e4a20a2ae2f4947c8b8a4ac3418d81866b4145d1e13230cd5571189a7c8981de269327e665064a09f24ca3a0c950303)
(br 123
(k 6 8 0x264fb1f70542c2ae3a2929f292b30c250b1e5f1908fd241575f9ac4d3e135898b5a4aad6625f1944c89bed8f11)
(br 133
(k 6 10 0x4841175d63a2e8882ae2e5f90c7d3723e4f98e8b89f47e431304fa06768f89bd0606204991ec9da074123f392069f6388145c53d3781d0455c852725)
(k 7 10 0x16a8109f8bb1c8b8f312132c5e6e4bc5463ab311d2f8a899e731755a4ca4881d4521829e628c51a3c9f8b89f45cf36391d206b727cf31254fc5c5b8695062f3713e27cb38b9e6256f345b1cfe117a89a62827f25e5f27d1745090c751654497a3b210d340917418bcdd2715))))
(br 125
(br 103
(k 7 10 0x8f26c36a4a9301ee2711479114d91126f2145c88bdc4962ec12325964245e824656188cfd26a906711c4bce2929dc814985064a1c6aa55ec277155494ee9955c0c0eeab14181a22834c8474e641ced1f107114791f2464183ad053d89c4536c7)
(br 123
(k 6 9 0xc323ab307f5588f89c5c91a2e9d8ab30e3e0feab30d42c708f2ae8faae2e2571d23f1708750c8d8f19047adcc35488710f1b11f4be7e5866aab113a99138ba3d6622c8fa1c8f8fe47a0c55c4d8f11)
(k 7 12 0x23e61c5c9092688892a6f3b40d113f8810889e56645a3d62b711f445038aafc2ce2e23f2311f170811029b0c38f9194960688a644750e47556a1a891f444a1459fe2a21c7f11f4389ba1c41aacfea1117509159da2245cc38fa3d62c7)))
(br 131
(k 7 13 0xab21642cc38fb1c31d1730ea269a161334930dee13dafb1e3e8118e45e1631d12264c37ba845998e8b84191ec761ac47f9058a863b0c63855986a1a4c15ee186c740c4cee31758c6430e0a34dfe34e2e415173fcc71564ca2e7f508638c73fc5e0631c31cb334d12ff8f9051ff3323e81c5c5091ec3588c30997f95630d8f5520a0ff5995661a7cc7b2c943fcab186c7aa8ab92c7e1721)
(k 7 11 0x2ccc70f350a0685a3e42cf363a2416663d3c4d5573388bdc264399567d88a4225c8f89988a3d52132ab81b3c918997f89bc0c27d2f30d4281c14a4a4250606ff8a8c7256a4bfc4cc746385593e61a849998693050ab1d56663c45ee2228faa4439567fc0d9f19)))))
(br 80
(br 119
(br 93
(br 127
(k 7 10 0x10720c839fc31c9723a4f987074cd44544e64652523a506428c91918e4b63419292ab210fa4cc64a889d907574de532581820e5f5108345d27a4a4b296199c29461c16421ec4c8b38ba7c47b0e320d23296631c84592f64ac1)
(br 139
(k 7 10 0x3dc8cb046706749cdc19e0aa88671372a8cf5192a04428c119cca30c0c35330cce60d1692292a599c5ea92c192ca44169244e4a13360865a88a9c65ee73378aa9bc1b4df052a325498196a294c95868f)
(k 7 13 0x2f64b513dc2aa99994de0ca6723df64c89da3c4cb1c810cebd92a4c928a3a4a673dcde252554ca7c41cc7328c72a832d4492ca4ce293197bb0c998c1206a9d4460ca64a18e3d91f5104dcc7a8cbd47929477d99c8cbdd2600de77a9c65833304bcbd4741e53254f819d260ce654fca433a4e4a60e8f12949d2b1eea8cbd0647b1d8705)))
(br 88
(k 5 7 0x3fcd311ec327290a0ac713e23e855998623e854792308b82a4c2cd2345bfc52a0a42b0d8f19)
(k 7 10 0x4fb4cc712533833d14818b89f24ac17facc19c8123e2e0ceb32048f31e3a4941ee4a4cb4c828bd92b1c4752f4593b4be4a295258bacc528c7828812a64a294a98cb0e529303298ebd2feaa1671717e45d6631d87059c82156661c5c61c165234cc7246bf0891849f18e82a4e5e0cf298bacc21430a94a487b549965210530cbd2363b0e32f7)))
(br 107
(br 73
(k 7 14 0x1138895d2baab2a63244c89a3f1d17a5598e8ca428ec5c1b5138ba8244e430baa9942f48b5587bc64a0a2f1363a9444d3340d4937873204a4aac38b1d167d863c7d370ab2fcf428c8f8e93f498bc5445a527ba267d90345463966f78cc144bd8e17b418ba3e0cec711647d1729af4559521034f5ed045589963c86161668108ecfccaa904dd2f85c14c242c6732af65325)
(br 68
(k 6 8 0x21652447c4d3e81845a7c45c2cf363afc8fa5e4f94179841a27218588fd2447d0e47cdf3744e2eb31175058e42d3326685a2f39227413288b8c779c5692bd)
(k 7 10 0x2a4257494f84cd0e4550545d2556bd10e4f9e647c8ccbc85ccca4d0556b30994f90e4190b09f3ce92bd459662a719105a4a64fb2334155b1c6393e06f4daf45563a46acc9f8b92524ac7798829069f1298fbcdee23e9bb1c63cf41a6bd3990240c59c5e522cc8b63c96167f)))
(br 125
(br 99
(k 7 11 0x1fc475671f3dcb123e7b96323033c756623eb308e99d667f8a88b095d253d43acdee063339fca9a3d7620a8f06f21c8f52cf5631711d4c93948cce525414748fa2e9183293242d263a7f7b8829a44190b1d5d90527a8558aac47d2330842a3d6206791a0a8322e33a3d76c3)
(k 6 10 0x187171762a586414a4a8b172224f62e4bd1da4aac415178c92f10b1707f3290b1d12f3fc16928759bdc918c320ea3aae2a0eeab5d9052f4c31665eaadeebf))
(br 95
(br 93
(k 7 9 0x94c9441dfe7d26441d131ff253398321252859e627c6f7facc7f87f0ce42a7c7755c0c25e6f0f7559e713a092128290c4c4bcab3ce27491534bd5640dfe1ee5f19c6391c653210a9f1e64c90b3cd0533c864ac7)
(k 7 10 0x1070ab495661672563c2c141819adfe48c5ecbcf38992f18e5ea66ff8385ea42c71255997a63c1e1612563c2cf324aff1160c6c74c8bd92c7452a4b298fa248ea166185598749948f3116bd5243cd235ea925262261899114148a9134fc8c2a691a2d8e59bfc1856648c3fd058eab14959b0e32f7))
(k 7 9 0x4fa14ff217051622927d4fa1624355243370c14fd25ff3307f389379083f9c5139e9138c8671c49f13e8913ebba4c5c41842a1d05a482150563a0d62c322e9791f7f87fc7d3e3fc34dfe19e53153f8979829f31c4f98e7f858c73fc7fa7d7725)))))
(br 140
(br 107
(br 103
(k 6 9 0x4dd6e5a8711f55717044b04ab8ba7c0c265a088f9f6520ea7111f1388888a3c478fa38a2c3e91e32b062ea909b548a926c3e8ca935b88f5abbc548a52d4305525a9f45196e2456a549965303)
(k 7 10 0x20631c5a89f2cca3328b363c5e3e891176391d0a5154e31755a2a1665ba443bd2530916a9156609f4779053bd6e415828994a4c2a58e214a4c443bcca63a4d6616a61305051662d58f114f9110fa474a4cbce2b30b320e5e2832f49b1d56f7))
(br 95
(br 68
(k 6 8 0x4fbdc2dc47a7e0a678a51069f28c7b90ab37fd2431e4612141a7c45acdff1f19e1226095e5213f23638266a220ccea522a8fa7c47cc14c8cf45a8dff03)
(k 7 10 0x18e444ef31e5e0fb52932c79184cb1c21d4a42acdfebb0b37f852acca961888c14a4a2242acc47d32c755bdc15675889de2944195251bfc1dd2745aae06cf0c7558854153e085a4bfc10a91a4c14a492954c45ee44439bbc22d524f89927d0555c0d9e7d))
(br 89
(br 119
(k 7 10 0xff1fe304b18b987451feb523a4f976186a50ca9f09faba92917b8ff18eaea428911e7d58a144ed8e828b730e5216f2947dff0318e20ab14782aca4b72825aa4ac711d30a3d1223ea8a0a162678b90545dee8f31ce21231f3dc5292351414a89517b833a466f170b754830d3e6720ab748ca4ca93)
(k 7 12 0x11347ac44bcb78d84394949cbc88a92444850e293a9c5d1e10b1727e10a7197c442e68f8bc7c23c32a4d5223e934890b4955bdc445ee2957647c52c5d1241452c44b72228f1568558b1c2932f060d26529f5d84f9572f7b899838c5eaeb1082a4692f74282529f3f8fa910a54fa2447522851862256a485fe830b155a2e45c61d25fe718f91f18f171565b9864fca60707))
(k 6 9 0x23eb131c40d62b720a49e525b84fd251f26e1f65263a4e5e1f6932c62447da4ea260d2423ec71f8baec5b94a54847a952960848adca9498a92963ecf))))
(br 146
(br 107
(k 7 11 0x504a0bcc13e91598c1548c7103a0aa42b8deb338c2c205324fa52244c159859a45564741358faccbda8859d3e830b22e858598c75ed3e831538a4c3bcbda889b16aef2929da2aa940c42d1b22f154daf6822069912923d3eb510a8f9498baac8b90394879ced03a09032072960aa4facf)
(br 95
(k 7 10 0x31d0307748982bb048aae064f881d04c154b3c3ccef292c71fe55c0d760a5a4bbc5195255c0c4dca19f71ba0af59e712061294f98f1f18f039a8414c35111621d664fa447988dbbd0367d049499ec1a4863bcc3bd9f0518e7f9e71f18e7fc0e420ef359f69b0ff31e8635a3e9f20e282efa192126e3e236cf7da947f88b85acd7a89)
(br 89
(k 7 11 0x47c8540c4693e23c674089f48982bb1492530577a4c859263cd173fc1fe2e7fd4445ddf415d9c447e2e5b9293fc2727f5ec2c948ff42d298fa07510b75193ec111547e2e25f1f7fa17218391b123170ce2f497a2e93a885ea7d82bb1298b9377fc7dde89)
(k 6 9 0xbd31c47d7a4a58e2468f2367d5ba4c24ea25ea5213e40d6e97d44c18288fd8c54d7a2247149d448fb062ebb152544c15d87d848c6cfa935b8a0b4d1b06a32b04a89c57acf))))
(k 7 10 0x2151f1379996aff135a48c74a63f170c7908f731e82fb292839f6216b327e3ebf0fb4ed1f9191b47dfe16e930b569c7c23e6a5a94a504a0a7c18d1eb142848ca49ad0526b38bbbc2dcc71375063689acde625247e42b316ac78583a867a8e76b70ea9a93731e3e8988577acc4a4c78f946b518e59a962ed7))))))
(br 136
(br 125
(br 103
(br 92
(k 7 11 0x13b1034985ad45156b9773326a46463a2eb5a889a98e194b581d1ca7c5e2a7b0ca31d6a2933327f210f25acd44595263ce49a1033e95a2b5526926440e6640d35b09391af33a4a062b6516a464b51c8651162b6065ede49b2f10d4d93556a322145ea44bb09763ab60ab1)
(br 86
(k 7 11 0x9c90d3ca041ee6923a4d506794791b21a9a9e52ec72062961a4ab048b945466064fd196388bda46395453a9425c799aa8a1e5332832329f21b29d44d4c33b98eb528a9a89ad45869586a641cc659f8c14fc34d851e47d47126514851712635d1e2d4c3438690e67b24cc353cfe364d53d5943488da7ea72cb133d9d61a46d3f1ee6912a539ec44def1d30d8ea9)
(k 7 11 0x2a44896a474ca4753618275266629ea5416a7b26c4da64c11064dac68f0d21a16ab163a3b190a54a84752155a5489a469c9770d4c83dce2ab4342ae62a487b86d1c8da4440d191568ad252b1d54afc46d7e46cf25aa6240e324cc1dcbf9ad048da4299d961a4648b8798da542333352c35820ab5fa624be7a951453a8a29d4a59ec641c4ea14a4acf56534c3552d7)))
(br 91
(br 123
(k 7 10 0x9cacc1956663c6417ea931e624f49b152652661d51d8dafe9245cc78ca545f8a92c67245d770d22e23d198698e11e23e26c718653a270d4c88ba3d0d11ec754ab431e462ce5e414b122f15488b131c97c5d5ab9)
(k 7 9 0x4ad26b9256bb11b4a95a2ee1a2061fe57155cd1c5292a23d5214f492b424e9e1fe56b98a91914114ec3a8c344ab057609a9e51ead2322c87956c349aa0a4ae2ab958c5c569820794783ca3e36ad26a82ae5632f))
(br 97
(br 123
(k 7 10 0xb30b1598a763c645fc344bd66539491073d548bf4ca542932f5985dcbd7a2449e94ebb8ba1a1073f10645d771f638a4a451d5fa8410f1f0ff2f5991f23ea728a559fe2e86841a8421ca720e3e3fa658ead)
(k 7 10 0x4f432c34244ad9ecfc86a3208d4adbe7a8f1178c89956856c5c992cd1e2646091948accbd558912332b2b6371f0bd236a953afc2a29e93d2a88f1563ea15d89fa8e8f91f23d760f28cc7d06a1106ad588a4a329ea3c22ea12a67b3f04aa6632265422329956c7d4ec7))
(k 7 12 0xa71198baec9792f5c92f988b331ca98cbdc2a497a2eb37b87b8f78ca844e5eea3ae48c9ee51cab9fab58eb11321e4d70bb6b97e99a492b2fc5d8ab8ab5c26562c71561ec2ae3f1d538254b5409572f5d91d1662ac26a6dae5dcbdef49508c72fc5db5c53e2e2fe66f7868c729c5fbdc4552653b5d72bd))))
(br 107
(br 140
(k 7 11 0x4a4132c797bdc8290d40c54a5686d7c5493e2e51b1708d8bcf48da5681a2f29538c15dadc414b55c8a502d683333b93e990995aae61a2945f96a9916a2d5325445b4fae6062668f9d438a942ae7e2670d3a8a50ad8d9d67a1464fa9cb994ad552cf)
(br 130
(k 7 10 0x24c1cd3ea72ecad09316ea79488b94eb713e27e2e2354ebd8aae49795a5c85e9174fae59f131323dc5e9571500caa74fc0d7b29508cf0bd4fd35938b727ccf2fe0695ca440c654692b40ca72d53e97c557331)
(k 7 11 0x2a56e1138daa59e264b713e07389c6d52cf5f8f331c8598f3155ab423dee1f59e14a3aab532294a79ee4cd1b44d9ea911b07d9fc4d9e85a657e2373d42cf72361d6621167538b3c5d85f44d9e2eca78ab25d5acf38a656b0d1523f92611b1e62b315ea842929f2655a14a7f24d42116935c8b4a94b98690d22a1a48d53ae56e29422f153f88b9331f49a84859ee8aae57ad3)))
(br 101
(br 140
(br 88
(k 7 10 0x11a5aadc234a12d50e2d56e4ad0308b5ac354eff0ff529521fe61a94b586bdc59a1a1b4b37f92925656bfd0d53869ab4b95b8911d4b32a45acac82aed1e2b4a10b999c153f1701bd5f4590ea1529293de0a23c8720cbb2856ac7)
(k 7 11 0x9513ea109f8b98f1f22e6384fc5d82bb1668698e4e62ef712b4749f2eea22467a244bb27e5213f1f0934fca582a70869d53d13f2953891474ad7b88d11af75cadc1429f8b84fa85fe054994954fc5e3e122a5105294f29f10e10e9127e2e951220f29f22e9552b044a52a82aa54e2cc9521a4a88ba531f07348bfd66a108fbfd179e88394aa5eec3))
(br 134
(k 7 12 0xb9095af54e2eca0af4b163a847b8a0a85fe1ee7b1eea95e96e08794952f761895c5cf70a995bfc2dcbd2a5fe3cc9b7b8a163d2c1c58f2358ad460a0627c2553ea15e96e17a43a8586182a55d8bd2dc50b0deebf0a70f34acad5b8ad15a792853eb18b91f09f2b62eb17f9292c458922bd2dc3054a294b558bcdeed3)
(k 7 9 0x9f8b9825caec2b4b98296a8b8a12d4116ada3c158eb11425c8d315a5faa4b95b88f2e498afde6f717a4ac9f1eebd27e7baa5861eec35a82b53ef303cab4a14fac445d3e5caf5a612961cacbd152508a1949452553d5cc5c27cb15cb1e471f)))
(br 95
(br 134
(br 103
(k 7 10 0x106a74fa9495282113a4d068e1f491d1d3e25429d2a75568a096b13255e6a92162b586164948eaa3cc53e595350ee4f9d4184754f9131e71b3bab68211f3bab4569869516a4cd7726d1f4aa7e3299085c8cf22563227c34a656ab9)
(br 123
(k 7 11 0x2530b4ca0c27e66a716623e9f50666ab1fe1d4a0a46162524a4f6a12e429cb9256661ee26994faf459a162ce362e49906b4cab44596642d4e91152759983fa644c9d626b70ad8c85ea9e72216525485aa7d0b12a5394741c9d1f50456a73194cb0c27e6609929e952e61729a585489a934754cc6e82f3)
(k 7 11 0x5caf461933392b44ca3ef30b522d7a4cd135b9e60ee4ba0c48d2a89adc8fbcd3275089d1d3e5045c9329f918a39d4992e44fa86160ea7930499a472929ea5c2d6e2f42571f8ca649481dd3e998fa858624e8fd2c5e929a892960d0c0f69f3c8264f655a7d82a0ccc6097a1cd6e2f546294993d84d495a8a65872b7fa9c4c8a52e413f1f4aea29909552b05febb)))
(br 140
(k 7 9 0x94adc949294aa064a552c3156818c31872995bfc63895c0c8fa5751256c17faec5356e618ab2dc13e6150b0d663fd8ef714e89891a66b55c8712e67211f8d9d55a2b4ab8e941132c32ec166ae5397223cb993a7c2555623e4e7fc7606cf)
(k 7 12 0x7b88d9d59ea90cfa48b727acf548f333c79b1c7baac4f96a7b89fa467baacc73acc5329504fb3e923dc1d5eeb707b0fa9f8d91ecf548f30a940c9f4789f55b3c27d5663cc532ad02629963bdde613ea75ea843dd7a20ab72f54e3cd761f45e93ea726481ad42927d4fc159eb9)))
(br 92
(br 137
(br 103
(k 7 11 0x14e7914e8b9942062e5eb4c13f4d4ac6410327e6697d26ca4cc1e53ea745d630517648a1a21b5114b4991e4bcf50252c972332f1ed0b4a893244f35489725e932658e073494c43d8ce47cd33d2930527b234653eb5)
(k 7 9 0x27c4faec27b235d8bb6384fd2463c8deef310b639ee4154ebd1a60fe47b4c4684ac5d3f197b83dd1746c645988d8bb4c3793e8bc154eb7046adc4194ec74282362eb769a3240c59ccd170ad4193153b1e0ab1))
(k 6 9 0x5e962c72dc26cbd15aa73cb3c498855896e16250a15ee2dd4e15a4d94e7967b4c3dd6e2559e58c64538bb31c69bdde612e8593f1f15a4fa9d9eb5))
(k 6 9 0xff14f1722e27c47aa626f71295284fa9cf71ef295e863c2cf71eea530d52b51fe17a4fa85ee4a48f92b8b8ad7f9e562d309f2a54a5b852c7c52a9c2854af7618ff2728506194eff41a956319))))))
(br 96
(br 140
(br 130
(br 129
(k 7 11 0x2acff0d75b963371562c4bf162a77f8ff163371635b5bb142e51e4f8c52e56e18aab5f8b177ccc0da54a9c4dd1a54b2dfe177372dc2ee6ea1bfd7e186a725699a6e36aedde224992346d6bca49f88f5687fab5de2aca923454c74949437fa247fab57e0f7550b224c8f29d531d6287b23494a7d724fc36ca5aecf)
(k 6 9 0x45c5cbbd291debb0ff55855a8d332cd6ec50f733df63fcb7152cf629ae931762a517485563dc7b9293fd76ef61a845d9ee62827d1f17099c8d1eef116538f710e47b162eff589293dd86cb))
(br 127
(br 148
(k 7 9 0x7752c3462c0c58acc40d7e2935729c9fc1d969f0c35284ab2d1a40c6294ea55fcac659255f9420cf8fafc45d265387ba3586cb4a8ab29c992cc2fd323aaa434d329562c74314a55f881afccb4f8cb2fc30d4aa17796613781bbccb13e53986a120677afd2abb)
(k 7 10 0xcf3dc2eccf7790347d7e4ad4162a642857629d7e14f2b256f714ebb658a732c1ee06bb10329d7f2b628bf21a50b2ccf196f725654b1682a5166629553154165ac42ce3e47c95a3e67c0d7e3dc8f8a97ba94224da5491769ac596294ab26433ca745d4a34d2b40d32950995f87555aa458acd8b1d))
(br 103
(k 7 10 0x12143477a1b1f15531532529630329a2e51a588b95d9031f6a0a955a40c93294a094a8d6bc5c5f88d0654aa95de152c510392a348690332a95af2917e2b48f2ac0eaa955b14d78b89535c5fb14295ae12a990de752957e2544cafd8a8f17e2955a1e43ba64a962aae071d)
(k 6 11 0x4aa3f454354e435de9915a285de658952ad0d53a945994e77996b10a1778a765ca45888fbdd662545984ad154f1f166f77d8a70a18bbdd971d))))
(br 148
(br 130
(k 7 11 0x20629d7ad70a75e93365bbc27d7a0d653966bd778a71432cdfe9f65c945e840e16bd6b8c3779073bc3fd666b9de6d18632d3ea90ff658a72edde2066f25e9ba16936baf64aa10992de5613ea72ecb78384f94ecf7789f1768f2cca132c8199ed792ae413253a4b036b8a915665ace0e2ec65ac44ad2581adc6bb3ddec5)
(br 105
(k 7 11 0x3cc23abd27e4aff12a5c9965087ba857b0704fa84b3928a1619fe1374767bbc49849a8450c94194a192c2d7a27c4a9429ec5de6d70b3146ef7f847ca56bc5de645cef67b145e986294b130dfe19e5e9e4a11fe33d7e65d8d3e32cc3958448a51129f85af5ae2e46b99695162c512a5f8bf116d7628d727cbf658bf50a95e70d)
(br 95
(k 7 13 0x26c8b9bb5c13303629353161a43462c0d6e32d1f1962449f0f665a554e255770d099a7e1a1dc9504939a7d4e1cc779ed76a1028c7b3ba44bb868a17783ba652529e06c552bfc62a1681862a663e17640e6a950ff47d373bb14658ee3dc3bcdd420ee9512aa14ca961af3137869354844a87952c363e262a094b0d176ef23ea0b5e06cf)
(k 7 9 0x12508baee4aff1fe5b98627d9eef1035392b498ef5d8cb14ad77983fd76ef11d538a723b257fb2c29c939292585b5d7a0bd27e2e17b25435fecb0a761bbe46a11fe678b729c9bb3c4dc944f9e6b31625d8ff79b161a2ee0eab))))
(br 144
(br 130
(k 7 11 0x6bb3c3be7665952ad0a720e6b9debb4ca848387dac4cf568bd32c8196267bbc6794ed716217b375b90367bee623ec27dfecb0bb49a063ed7ab70bd7db3e4a892061370324d6e1decb5885b9ae8b142ef17e2ddde6bc0d322c45faaccf54b144f883aad762dd0785845bec779337dc0d9e206b70ab81b3d8ab9)
(br 125
(k 6 9 0x5d8ab5391f5ec5c2e4a78197a162c52e4bb0c55297a32b5cad8b8ad103aa8bfa4a542a5562a4779bb163acf)
(k 7 12 0x1730367bbc779967998604766f173fd4ecb176499e6d75ea8411f67cd572838b720eff10389a3ecf62aac23440d8a99050a654e2a450a658aa57f8a51358fa65e6264ff2271d14a9ac7c469254354a3fc36ae50d4cc0d9ebf0ad14e67d24d22dccf1de658cf62ac41358fbfd9645d0b6baf51247c285feef216d711f678ef7fb153211f67a348599e62a6572d3)))
(br 130
(k 7 12 0x65a06ad284162b733e06778cb3bc5b8ab2b59f0340b1424c42e6f035b9036796227c9313ecb1ae35cfb5b99f03408cf0cf4d93eef19e85b5c33c85b5e6ea75ea243bcbf216d78197a1af033bc6baf54262a64678a12f60e2c4f7206cf7d8f7658f733dde2c4cf2ad8aa910355895a4c8588162c0d6e152469254ccfb40c0d9eb9)
(k 7 10 0x7bbec23df7070b946dde868c52e50d8184f94e2a536ef5e87547d030ab81bec3991b44a0640d7ed704caae06c58eb3c1565f9a7358f9423144d61abf0b75fb5e0641c2549f2648969b5d7b0b1358696e678bd10d4f93227d0b5eb4dae19681a3462a265061a50855973358f90d81a657ef3)))))
(br 92
(br 148
(br 130
(br 119
(k 7 11 0x1a659a449f1425f931699ae990ff48d42a71fe91907126a7315a60a7a3b4d221ec62a4c19d16cb0a73598ad39597608ca0e7999b2c538791bcfab34fac44c462c8422d2e3cac6564654923c40d63310f640d62c52cd220b19985b2cd4e790aba9c48e63478185b485268b0a749966f74f9aeb712648d034588b2c49b2ec119939e4f747a7e661272728e6bc0c4fc8d4ecf)
(br 107
(k 7 10 0x31d2126229292a05ee4ad2549a7c4f89359aac42ccb256934f8cb0fa45a4c3ca9d6624a4c94e8d2fe06b70934f919494a3a7ea781b3c1965ba7c42d26a1a7898c2d322173153855a0453d267b99e9114e49a864abd)
(k 7 11 0x2dc4f89f50bfcf70915b99e2ba933fcb72ed8e2baff2ac48add661975d143494f85ba444fe06509969f54c645984854259bfd8e242a10fa4d666cb4f8a91429f1422853eb3558a72c45493f52566910b365a7d6e2fc5f96e42d3f312cc2442cd429f2685ba445ba7e167f0339fc915989f50bdc2cd2e6386f197334fac41069f988a320c9f5087fcac9f59a9d7b07)))
(br 103
(k 7 14 0x9120cf340ad419e2ed308b1dc8155962216815a83baac544f740ad576132b57988fa048f9365109f4daac27c9b4089f29c9b589e427d02b51164f96a0ce9f5eafe4620453ac44d962f369c34b0a7a4f89127a98a7d1a13e48af45dc0d7e27b1729c3162e9169bbc42d7a8191713d40c0d6a3bd210bf4cc7c4f62e932f66ed724649a062d83bd03a89ee992c576126a91530321a7788381a65af19)
(br 121
(k 7 11 0x1171961174fb2e466997f1f0ee7b9173dd234f8932acd35b91f136ab13763a847b850a3d8eb516a31c40e6e8f99d762d4a17bafd323144f96e18aa163c8c7f96ed358c34265ee21a995a8498818faac47e2e996988bb144f62e9311ab70a32fe3e49a0612a93256c550a666ed7)
(br 127
(k 7 12 0x9949bbd1925677824c85aea56b38ca344cafc43522d303144dd1ebb5acf453903214a15dafe1a4348d14e9f20647d3ebb8c8d313e59a9cc513ebb83aac839424acef1422853ecb91886a469f3dc9092550a9d7e21a8124aa117e8321a2848d92a45a6bd0bd83917434779655461b1531542256ef12b3c8c550c36462730d10d459668b96f071354552e31522ef69915041b1c29d06b395b1632b1)
(k 7 9 0x10735c4362a29e4a24a936ba8477a3e2ac27e56a186c8c2452b868b183886ac4a14ac91778b72ac19d5650a4daed30c714ed31a62449f5faf45f93eb7868bd2ec5396e2457ad3838ab2fc4cb4c133035f886a4c55932bd69addaf0b)))))
(br 140
(br 130
(br 88
(k 7 10 0xef45ccb40c3ed263fd1765bdc3be733316e5998e67824dde24d8e4fd5c7f92b8bb2dee2445dbbcb308f49a065b9969f99d745b87d6399e2dc9da0627cb73fd968b0b765b4e2a196678615ba2c65a7e6721)
(k 6 9 0x1065d9aec505f9ae8b34e431504c9853e35c81a458a1454913e19449a066746c862a1224fa4ccb7badc484d208a99bbc31522a915a6b9234913e34c8526133459319fa445495a6b9c446c8606cf))
(k 6 8 0x2545d96b5109f90c5463b1449a3e3bd217f81852a5ad4448b162ecf18e4f9de8b877a1b238fa0609941b1c2ee2eb321a14f3b90c54908b348b15feb1))
(br 144
(br 130
(br 125
(k 7 10 0x5f9af1522a102d762aac2247d1ae56a0424d027b10324cce8d8a8d71ec49cbd8ab715a32e0e2ec65926d377923638911174bda6ad5bac44589bab4d7408c722c8108b2a4d235d0293a49374bcb117e4da44d75e9171226ba2e06cf)
(br 119
(k 7 12 0x1273f14e04145a3527150814bb144988b99d421967f28e7f8b38ba0e67378930a124e5656b1c81adc24cce41d3e19d1a27cdecb458931266f2867e0a795a4c83b2da6b111645d33102d3a485fa2e06cf)
(k 7 11 0x4bb1411681add8a25e4f96f4f45e2a1325bd3c1328b0995eb4cc262c961629c4fa065e85590765315032567b5c5397613ea72ec6bb1542454cb5b8c727d65147117334fb2d6212e4f93427c6b93e8b1aed3269fc4f88b6b8991a6911169f0a1459a6d73fc2ca196628f0b41943284b34fa9c538a713337a7e62b6ac57b07)))
(br 94
(k 7 12 0x69c1d1f2449f1f61fc9369b5c69858a860e2c49197e20da7158684f94ebf1064897ed38fbfc6b9a61bc995f90d2fc5b97e6bb4e2a27cc758bcc31e260892de262ddae91a2c35ea24d67e918d7aaa649191f3feaa22d3ea75f90722683adcbf1422dd32d769c2c26229eaa8d8991312279a6da626323132f309591899256ab0d13285b5d7e5952f14e4bac42dca792f4dc5eaa9112632b5df6cf)
(k 7 11 0x839072adfe47c5fc4de648c255a71f40c8f891538bf4fbbc20cbb81bed9e8d1a65551531483a3f357f8bf35de6095698ab818fb1a65fc7e9b551de34cbf8f9037da359e991de559f6628ff08b7d822d2eff116cf69c7c69b2eaa41c32ccf77c8c5392665b4cfb468869de95a0eff3cd42b1)))
(br 130
(br 138
(k 7 13 0x83a7c839ae3ec22d3ed749883a7d97350d74f89f4bd6f2b20e27d2f899f6102b7196b133d163edeec71266586b93e979529aa929308d4ce8ecb5b8a9a66a4a4d9eef0b797853d1c56bed9e24c9f17e5d833994bf4fb3c22c46d8d224bd3eb777846b3ca3a9e9f6bc0c4893e2849f6b869c1c5f96e69bbd3217e5b9534fc1c2dc994fbbe6651ca3a564fc1c4fbbc44b5d4e14ed72ac46adc6bb3df6bd)
(k 7 12 0x2ecf731428e196ad63ac45e858d1e06cf3ddf617a16e917dac4f71622c53f3377c8c7995640d6e2ac9f1035596ec518e778c73bc50a069f2f54e3bdf6b1a389793e812a6106fb162a7a3c0c26df627cb153af59e2acafa7c4f8ef58adc4f87b2c49f5ea06cf99c4c31e764bd3f31c4fd4ecf13f44afc5f8b748935112b74fc1c49445c9cc229d12d75e94f14e4f89f33cb745c9e070b))
(br 121
(k 6 9 0x23ecf1aeab34c47e4a31c69b5d265d99e8d23e559a640c8193f1f5fa6481a2648e1ab109f5f8d712f37932bf8a869b5c25d32bf8596234c26c9f928974cafd9ebd)
(k 7 11 0x2062066390331eaa991634ca7c13e5d8a727cce89b1a363f351352d8ef4350a11f9abee06b12a60834dd465e17e994f89b58af435d566991a206d723e296b56ba059e11f1af0367cd532434c740c81c8c86b4d6233c2dccf29e4633da713155494a79a97186afc1844fa9c895f8bf26a9169c1c4d4999849a96e8b16e235559aa657e26a6126a8b26a9969b5d7b0b))))))
(br 88
(br 140
(br 127
(br 101
(br 130
(k 7 10 0x1372d45989f23d431709ca2d42283377793781845a83371173b90c547786f4f92b2a3375992b549432928216ea61654e20d524e42a52659cae2e166509072b63bdc23d52146549d46d155959e5660799586d41a4d8ec5)
(br 148
(k 5 7 0x2944191eb528a5a9152948ea56b554a24528c75a84fa961aa11a60aead526836388f20d52c5)
(k 7 13 0xad45844c5d3ed327623c9f3a98683112629065dad44f94a5a9212428ba3434cef436aa7513e34d5a19d76a518eb59e821e56b3256c7043a0e570d0b9a4cb9ace57177b92349c90937868ad36a1c2cca12b64228441ab61b3b8a92b2cc56843a4d06c762d046389f1de4f9165914e6d2a4ea1428b16681a9cb5438316575126f1f1866395228566f734e2f1d)))
(br 119
(k 7 10 0x5a90a8b19e8310d63a4c5191d418930ce8da0d8e61c7c4f88d47e564fe3a33d07032528b90a4147d1c494a1676555292721271730e8b1d8f85d927479466f23a8d1264fed623e768381acc16629d0669cf6761378aa0e0628cb324c8310649b4c9c88334e8b1d8fab41646d828aa4bc5dcdd390875993749d764bd1b63d062a8f915294545766d43652a1)
(k 7 12 0x18f3b28490c7c4863e242a75082b63e2e656d066e52a4c568529378ad048b146a741c0c3c9a620c7934e3e47dee94a144288329d4aa186acc33c4ae3e30e06a7548ab24c50881ab5564b91d2b50a47526a7033ad419efe99498b511daea663e2870323a94c7c1e4f61152133a373b53a0d8e12e8524c4acfa47c938bcdc3dcc7504fa1ee8561a0c4ad0a5552b4763e1468381a9d66c5)))
(br 103
(k 7 12 0x31d0d8ba9c27e8ba9d523eca72468363b1421ab591986295061070d6991b43545106a556bbc475528b8b547491ab58e43421aad5351e2b58f234a414a592a51e63c75de1379cc5d1d2728eaa415aa7918aec8d06c762c7c528fa23cc73ee3a31c48d1e20d8eef56889906116a953c758b03)
(br 130
(br 101
(k 7 10 0x45cf725681adc83a2e9f3bc8b9ee45d6e731163c84fccc599762853f518b9ee1f73b24ec3133938a8cce6f2306f458f2b711627cbba8c5cf777a3c3ec5d91f1711750a7d4a1df3b07962c5d2613ead5b85dcdc7d88327cada7c5462ca646c7)
(br 129
(k 6 9 0x8b8799ba3d8ab72a224c9ba2e8f62b1c2dd4e598932ec9da7cc31332cea72cc8c4fcde164f2b747849a851d0c350aec91ab58eef)
(k 7 10 0x2ad4eb31669f09196586ef18611647b0d4a45cef4984546f47bec24c9c9bd1eef91b1c23c50926ab8b91730c1bc4fdef2350bec20d5629e4611f1329c97a0d26c5638b71f424d8624d6e8f0a16196e28526c777d5c14ea1598ab14256b1df622ea72dc2ce6e11f2324d4e48ca7a4d06c76282cd528f0a194b1ddf3b)))
(k 6 10 0x3bc1ee7323d66206659428f778a1639643dd8aa908f16e52b1d5a25cb723d8a23c5b97d6612e8f9430d2a4428592b54ac7539294345ba3d961a650c344356a0cea550a3ddf17))))
(br 148
(br 98
(br 119
(k 6 10 0x4ad86a114e1876108751d1dfe1124194e8514f1f67b4ca18679965bd1c4c8cf2dd171d44865d1e9e2842dd4745b2e0e48c4fd0620c7933a4c448f2b710650b0c6188328d16cb06729d2665b4e5705)
(k 7 12 0x16a2854e65c5c5386588b9ba8445c81cdd1eb579b1c658a716acba39372cc4f56acb79863a8412ec7418c753850b1d96b5958b369bfc18f374194e2469b93763a0d0a81b3c32ca97f99e0ab24cceff6388b966ff041946895ab3e6e22ecb152a70f386a2e81b3c7f93967b1e4621a8bb3c67966a769c7c6391d5594232cb37f88f94253c2c59bfda618ea118e95b2e0b07))
(br 134
(k 7 12 0xd30d37f986428bb30d4aa12821e6851e6a55090b3fc296167fa85a6b30fa4289e91729e6eff0ff23cc79bbcd4a164a116e23d8ef30a71f46390ea12994b18e548a723cb250d7c4398e8395a0eff5a92b27c27d42ff09b7b96e4fbcda6cb)
(k 7 10 0x4297ad317b0514e29e0a3fe6ea10f35a9a634e0e41427e0a7d9887fa14a52d4205fe6989f82c1d42cb23e6599e09f65bfda60b39d8a75e8b72cc48caea7819231528b65895c0ca392b91b2cfb0598830c936391d2ec819669f22c7d408c727d2b91c1542ef)))
(br 98
(k 7 9 0x8b1de9323e8391faa8ff44e82ab1de46c53aae2e22d1f40d9efb2167f8ef49996d31de29cc78582574163a65fea10992a47f96e69a25de0b24cb1d4233cc718e548b744bbe0631c778ef63a2cd31fe3fdde892a59705)
(br 80
(k 7 11 0x20e7798e3bd077fd8c3fecb3f1e632cef7fa24990e64786715479a2d8e3bd077f8ff3ec7fbbd323bc83bfc7f9967f0ff658ff83865986ff7799c83883bfd9619691bfdde7da2c42e0e7790732c3f92eef7fb4e73150cb3bdfe32de61a7073ed0d9ca9418e23cc72ad4f3107344a8e08b9cacdff55045d1dfe31c61916ff9cb2e0e2464997630ec28f139aabfca39474cb1ddf05)
(k 7 11 0x7d881b1dde41cc734ca965c145ea0a33c7fb4c23e07057788bbbc295fed313e23ddf056584750353b3c1770332dde32d6e67c15f6890f33fd562edf6216a723e225feb31fecb69c346795645c77917639558fa06cf7d8ef0ff77a4c3bdfe9a8ffb48799275921667cd422e0e265deffaac7c21ab723e9f7fb2da60cf81bec226c29da06ef1073bcff69b2e0aad)))))
(br 140
(br 80
(br 97
(br 130
(k 7 12 0xff31c23e4e63854c9c870cec794bbc5fa8a8d893a72ff15f48d1e639feef8a85fa0e9f2a4c71feb311d2d92343966ef94a9c7d82dca441e2a7f98f6311e4bdfe63d45debb1fe458bf14eff54b144a4832edde12394bbd3e14a7faccef1237d9dec72c84a5de63a4c45566ffa49494a46595a6131552f7)
(br 142
(k 7 11 0x23c8bbfcc71177f8651329512a63a95df29052d15de2944294a51491b1cff4aa663e1524aa342ccb232c7b4aa9652a708b8a78fa54c77d8ff31c674a4106c74cd45debb065a962e1855622ecb7f8a53ec24c6197a46ef638328ff928cb4aa34659de2fc7b12e37b2d2aa594bdc5fa2e29cbf8184794e957f84794f031560f6a725dfe47a554ac5)
(br 148
(k 6 9 0xef1de5d91a9314e3bcc50cea795833bbccb4f833bbd76a511e3b9267b859a954e0a565a4c4291a19c8510a33d8d4aa74f8c732cb3314a691a1542c99d4aa79582148d29aa533bbd76ff)
(k 7 13 0x31cf72ec5d9de254ef31d2623d4d62a646393d538ef5d98a4353d2ecf731682a52428a9de4f515538675d89111f959769562840cef8aa9ca8aec14f2b14ebb4ab153224e63bbc993144555218b21434c72cc9f5289f4ca9c49c31d4b5177aec5997e65bde82ff))))
(br 127
(br 82
(br 98
(k 5 7 0xab5f85d9ed1d53c0c1ee7b5d8a71a665c5e3a950ab32d5a20e539fd7616421c9333a563ac7)
(br 93
(k 6 10 0x27c94b1c2cccb3793ea713229c9f65d441254fd4c95c8c4f957035f84688d49b1c24f0581905319269f658a692f49e8315207291068186f31d260f70324cc218c931cea7517799c5f849b1d96f7)
(k 7 9 0x56acc6394127d7e18f415992b27c59c763e890ef5988e93eb32d4c765a4c4ad0d5f8b52fc8eacc2cd1649b1d96f7103434c76589593e731de6393f2306732c6b4f957035f8832529c86d95a34839971d2529e9ee0de5b65a7d66a7)))
(k 6 7 0x2cc4148d206995d92143482c0d4ebf18e45d2a548bf0daa72a45f90653b1e0a1768ea5420e822a2958eb1d32c5))
(k 7 9 0x31cbf24c4f89f6397ea71532949313f7dc8d8e24d66f71375f92f48d3e246bf27c48d7e133512a6f76bcbd8ebb023c8b34afe06548a51331d26e9da2e919a449a4649513116ad528f72e9214ccbd8ec5)))
(br 103
(br 107
(k 6 10 0x18a23cab48a946291a224c552d04528ab28e7628e3e3152629435afc5393f77a3607291de266949ce061df3347c948989de38ccd1f034587716f0324c5a89362cc67e24def1d)
(br 142
(k 7 11 0x11731c8b3dc4688f1d4895a856849ad51f410ea5a85bc0c934acc4f21333292ab72d51615a6391e937bbbc8f9410a78fa4e505fe8b129988ab4a456a3e833f81afc98847a4449c47d5d2303458b52fc3b93744d27411033791349cc67e245eec5)
(k 6 11 0x62d05051414a5052d453b0dde3fca6a531f20b035f849a070511ea511e8d9fe94a658a91053c0d294157e9f1fe1deb52fe7e8d86924c479fe16f413cc0e0aad)))
(br 97
(k 7 11 0x3bcff039ca63a5691d20b154a56624e82bfc3fe3b1f21a4756625c23566b74892b2965a4c265fe1323ac7e3a46c8dc560a0b34991a6520b3108d928b38292b8da4652a723e45d4e40c48c7d7e11f29c978dc8425ca78da45fec52524a63a1be0a2ccbf7f88692363bbcfb4994d4a4308ea9498b1d8f81deb31668fa4498a563b2911d20e8227f1d2c72948bfd96f7)
(k 7 12 0x126f71eebf0ea41b149f832d066e8d8103959f46577a9c3bccacb948ef4ec9314126e8b77c0c3293e1165156b2e2a07523689a0b2deeb709147cc53dc935991f11f8db14f75f94147c63a4cc512217e37a0e82f7658bf31556032a34b5658b353819516b319659a9d23290bf32d3e20690c155a1670512697a46ef46d23150b311a9165bdd6eff))))
(br 141
(k 7 11 0x2948d5fbcc9320e15544a1abd1325ec7d7e505af0b17e1968fafcfb61885afc42cff92a857a17a28587070839956efb82a9c254ad499ae47cbd12b1d17ad72b5f61d4a54147d899aac7c86879d6d2f35d12bd5fb3c41cff35d5623e7fa5c7da0aa71428fafd863bc6baac8fafca092f292938ebec49c159ec5)
(br 69
(k 7 11 0x499e6d71fe83847de69333dae1aecf62aac3fd9630ccf77c8c13216e655ec348685ec34ea62aae162830d2065ea248697aa77f81ae6586af4869af031ff1f67afc0c58ba4462b5c2fd2a2c2ab62c759efb0a10cabd1fe53b2e0e0ad5b9571517ecf7d8cb40c7f24c8abfd29112cf778ef12681b3c83aad8b05)
(k 6 9 0x1865ea8423ef333dae47d0735d8aab1e623b132531f2f59e21abd0ab435871f85afc1ae62c5d9efb17e568a7508cf7d89314956b3dde33cab0fb67957490cf30dde932858b05)))))))))
(br 140
(br 101
(br 88
(br 123
(br 127
(k 6 9 0x12b061aa7399ba570d10d4ad6e434c55391ea923a11e564195a25e2366e7f6191d0969b9434e48f2b53a2eb30838d8b320e5e5cc49d2ca7a0e56c7)
(br 139
(k 6 7 0xc716e63cbc33a3a5d9bc2b53a126b95bbbc52cf616553398c62e6c72ed260933cd2c5b0658ebed668f)
(br 97
(k 5 7 0x21a3f94e41aa449a4e24e6e1fe9e2dc7f97acc2733749e1a2dc3c95293328a120c5bab53aef)
(k 7 10 0x9395a3c7d8474bb47bed26b311e2747d96a45a950e194b923cde1f665274b916a5d9068f0b93c90a598dad749bbc16b534cd1e16b532cd3343847d4d3320cde1423288f37aec2ab4f155aed8d3337a0c5090654caed8cded749b1c08b38c352b54849d333fd7c2d9a67dcbd664ccb1966998df2f63845acd2b0ea2c87956ccddeb7))))
(br 153
(br 119
(k 7 11 0x45c2c95a8727c8ba0e979174bd16b725ec710d2a63a18e932dd7619469d5d074f89a9269d31cabc355a2925e9ba0e292a8c8c4592661a5f270eb174792f0b99cc5c37c1d3e11e20d27230aa9c50656cbd8e0ea2c93f3908b3cab56e43)
(br 99
(k 7 11 0x12141a4d070a8dce722ed3947a9e0659ca3c9c9766f9bc8c0fe37d7c8f2c9760993f9e55ab711d4443cce42a6afc44f24eaed1f170afaa6919e6721e43c8ca9d8884748d7f27221e235f284909be2e0a14590a6f2229aa0e0e9f0a611e50a7c8e1429f9182229350a7c3caecde11e7b26a88a7c1b636930ca458554c28f8d9bd072f)
(k 7 11 0xa922cc12ca3e2ea70f20ca8693a47c5c8bcad5245d2b23a45e565925ead4587f22c8ba3c8bcad1d13aad59adc436be436466985ccd48dc865e2e49a843284599bc8386cec37d4e0e1bca106f6099432a742225bacc933c9070f2afc44865fda70d2e62e9f)))
(br 138
(br 127
(k 7 9 0x2cc5064e2665eef1264e932c708f28490d55329f09bbbcc74caec5493e29d074dd6620cd348c3c976598218d46547cddde46d232468dbed8f3914222e063ec69add664dc45adc7da1dde264a74f843916a120d8ead)
(k 7 11 0x4ac5993e908d3264c32d6572f0b361856acd6e4d53f0714f4bd66056c8e9ea74fb5c49d070b783d3cfb9d8fb1064f95a07b46a9c9f24daf4f9184590635cdf4f12b35ce2b597b1c49c5b91f2b61859906698ad49a2c51906499a69918eb51064e8ca2755ac39788f2726b98eb51421651ec316e63867126c7509af4f3ee46ef))
(br 148
(k 7 12 0x4f89f86c9c53d3f0725649e1a4ad520b28b0591d56ec314546e56a759841a5634e82a7a2c419a649e069929e4988546d275992752d4381a9d3eff0a70fe3c93a994fb5c2d46ba9c959af4f888282797fa850a23a1e5aec52e424e363c89307f27e9f233fea2a1236978575356b98b4f9190d315fe834cb1c107a289f93a14c14588e90685256c16185bd5d234dc699fe9195248cff86c9d32ef)
(br 168
(br 93
(k 7 10 0xb73fc1bc8f8b9177facc23c9928486855479be2e9f09341e760d749a3e5e5b9373ecb525e1649f93a6e997f87fa248f067448f2938bbbc20e763ecca25e8b9bc4c906ff0fe9f0691fe979e56a155320aa792362e93508438fe41a655ac7)
(k 7 10 0x22e730d0a919e728f8ba9c49e1a8188ba1b392b566b70de5b92647b5c23d5259bfca68a712691a3c594c89196e5908f24e2e679c8235332324e91a5e933fd062942643da3e46a722e4ca4dae0fe53c8c4cadd5ac7))
(k 6 7 0x23c6f41c272795987f1bc93a3d16b710e379392b4995b92f49d1749b1c106c74c853acd82126b31062647943b1d5aff))))))
(br 97
(br 96
(k 6 8 0x568654fbbc4fa2ea70a74d53e166a72069a92786a7dfe1432b77ca42aa86a2ea7548869fc234feff598832b5def7)
(br 84
(br 123
(k 6 11 0x4ddde653148d86f0deef869fe712367f8753161a2851b2bf0daaa0c948a08e22c942284caef9b81de713ace61a4bc9bd04a17fc7417e8b2e90d5b92654d0d9883f97e9d88942ad)
(k 7 12 0x1371430d1e51b14e1fd2f5b9270f31741d3e24f55106a55f8832ae9f1fcabaddde9d0834e93149512086a7ca77f9df413289d13e658889724c9593ea750ca49591b274ff4f91b3fe7209f20ddf41328830a77fa7d4227c97adc8d93abf26e2853aef10328a4227c9350bfd5b151175383cab5fec5))
(k 7 12 0xad27c568ad4fa74939ff2915af70ad5f8ad7792b2cc418ceef15713f2777a4e522fc9ba4e81bfcb320e24dfe9f09f838794392741c9c9acce21c93a7d262b53aef8a98a252ff1073fcf29f5382757f0d09321e5e7facc2c893569335fbbdeea1)))
(br 91
(br 92
(k 7 12 0x45afe8297ab4145161ad3215b412fcc29f0889d516309321329d6b8751844c8c29d4fca44ac8193377dac4ccbe6240c3bcea6bd24079459f651569af35a089f13e8d90c544e91a3a9aec511a434ef2cc498511c516a93a819d165995341958c72a55af7)
(br 84
(k 7 11 0x868ca750bfa0ab486a6f1d22e8da1a9f2821843a94a43532718e81464a889941aca24864a894f8185df1d5041ec792883730a7c44cbd5a9d222448b20a5329863a06fa094e2764a8912f3fcefa0a22654fca4145392423be82654f861144939de1a76b1de59a06797fd0450dfe9f2420a3354596a4ccbd5b151fe86844cbc434e341958891413298427498a8275869c63a44498c7488cbd5af7)
(k 4 5 0x4acd72ec99a5ead0ad9989d539769f)))
(k 7 11 0x2ec6393e49a2a20c4ad06bf31dee62aa45993e2cc9f31d294991d18e671669f53859a9c4687949b1c4a64a8b86753a7d760bb49b1d8a14eb308b3196649b1c9b831d065262c35eea109f5389f5083ba9d8a2a45397629d3f0d948932a5eec1))))
(br 136
(br 123
(br 107
(k 6 10 0x50c55cbc18ea71b1a61c4b12e55667c344fd560eaab2c65eb32361252e5262645ab242654faeac507630de0c2589c5575397838a5e991725a9f6c92922649fa9eba4e53f7dac646c7)
(br 89
(br 100
(k 6 9 0x2dc9f071a9a5eab1564fad425c8358b0c4f93f4a586bf0fe479534d63611f539988f9f84fea2a4aac5894b546da2c6928f97bec4cc328fb3957562b9)
(br 88
(k 6 13 0x45c8394f4fc4bd07076185d5234f27ea7a3e2e23d1b4c53311747cfdf7631feaf84fd7c53986ffad81564b99ce253906c33fc5ad4e5cc5e9e2a7332bea725ec38388dd3d3f45c5ccbdf739)
(k 7 9 0x86a849c95a29d3e4351b7f8ad3fc9f0b93aa3e2e4e49cbee5eab09f29cca4a43ace4ad548911714ea7c9fa2e2a50d9c85b4f9d572b713a4a56e24c49a755a2753927c5f9264eab54227c97a0c29ccb392b582c3)))
(br 95
(k 7 11 0x6187d99b244a6661f4ad8d854d567527c67986ad246a99290fa9d61b267ea904ed4d565b856ccd9e2844c91654ab58624e8dd4c7f8c34ed0c0c23a8ec6b276a6afccd3f0d0568428a6c938aae660e2fb07b9987b7db2646c7)
(k 7 14 0xa916e4fc9f61c3497a664bd86c716e54cb7639532dc4db3c6798eb128683a7e1ab904e962b75c95a16eb96484cd42cf142c31395b8b967a2e1a14e16eb93a9633915661b241732f6789d61ab552162ab30c64847ac646091324e207f2cce54f5327f235592367883cfd86a119e324bb2465b99f3958ae454d565b93f4d562619231633367ab58efb))))
(br 103
(br 107
(k 6 9 0x1926092358a7c58860a7cb147c0c91828c8f4fc8d630d1131625a94629d83234f85c887508609725aa7d9220c5ad0ea758cfe0729)
(br 95
(br 84
(k 7 12 0x1573f13e5159256ccc3e95a0f67d156710711dd164d93eb912ead999d464a564fcd330d5a3241f51e9f053cfce621d86ad99a743a87d4f87728499a46899f59246c8f08729ce61fd869d5693f48c55ccc4fc9e0610e7514e93ab61b510f61ed421eca33e82e8d2a1186539644ea3621ca72de7e7d9588b2745b9133d9f59329)
(k 6 7 0x4eae44cceea1282619fe2e4a132517030569f5921f49a85b999d423cfa9d5c8614a447c0c818879186199c35429f))
(br 92
(k 7 12 0x4348b11649936a91821e4832ad1e9f12b869162b5520fb1329c3c9068f4fa74819398684594e8ba3d3eb110d4593e1dca722c899f69326d525dd1722f0d1928b141564a0ab33f14e8bd155aa912b86a5e348fb3db1c1f6265387d29c830fac947a7d3a45c3da2f2b3242b4bb3c86548b1c3d82d9e51e9f58ccc89893c4cf644d7627cb113ec108b58adc2bb0d4e9ee5624e9f31d9329)
(k 6 9 0x2a48b91663ac44e982434c758cac2ecab23e061632b2ee1a2a29108baae5ec9548692a29cac4c363a841626d8184eb24b127230cc92c67f51638931d49d27e97d4429cf629d0e29e8297ccd52ad))))
(br 148
(br 107
(k 7 10 0xfa913049915659a844598e5987d22c22d22c94fae45baec5987b2653e1728b2cc5c9329f5ba9c2d48306543a9e7e1263da9c55926228a143a658e0b79fa9ea75988f2dca32e43da0c5c9062848312e6b1427faea643d94951489cd441a275d3ead491823c7bbbc8eba57491c364e11e2dc8d1ba7a9d3eb1)
(k 7 11 0x4ac9f2ec8329e7e93bfc61962266b129d3e2c57630c546933313ebb64c1c86a5e2dcb12ba9f7f8ae864d265f136381ee661230d5894e9f16663b243fd8e5749aa5f334faee0eb90ff3e97225eb730e5631c9f25e61a845493e7d648a12e41871b7fcad4e0991d48d4f8a163aac63885028a750a7d4fb2576bf))
(br 153
(br 95
(k 7 10 0x1870d1568b10d18586a9086a84c15597254c9d85526ea70d83a7c3895156b1c20e994f8a163830a7ca8b1d9221a9f60aec6392f56897ab56e1325988b1fc8712b4397552ad618a29072741c4c9f4309821d43e8bac354ab43a8fab94f8c322641a56a90ad55b1c495354ad5a4ac913ea7d929d)
(br 131
(k 7 10 0x2cc5498ead0ea4695ab709faa55ac30f69d956618b3a9a7c598c317250cbd8e4faec25eb716e478ab20d8ec3568c74357615a5cb1d921865b982106c354992ad09a57592b94fa745685bab61a5490d0f25dae53e12222d5358e72b90c927692274c99aaa2ad6381230da4d8c9daa74f27253d539a8a9ce6932f1454be928b853aacb99aa1a2e4a7a9a7d66b1)
(k 7 11 0xbe89ac458a9c2762613a8f598b3166b153ae42a4868ad54a742bf1786ac56627c8693f17095c362e2ce5e2bb1706f8b89711e599be5f134fa744362e21a91599130ca91292869e53eb15cadc5889f32445cb329cf257626b15c81ee469d0a12b576142bb324ad4eaac4795a5264629cad55ac5f6c7)))
(k 6 11 0x1fe0995591e9f3fd7e6bc0c27e4e20ec997a2e23cc17facc24697c4d7e27f237d847a4644e5eb16b92f2dcc31f66ba64293176b9f6b156b1c162d72ce7e17c61a0c5b93e61a9e4f0d)))))
(br 129
(br 96
(br 103
(br 107
(k 6 9 0x282a18591b67f5313e49d43908b29d27ea0c3498a6a22cb9a1c2c4fd4150d161548350c8b27ea19b54e0c22464520cca9a88736cfe4b29)
(br 119
(k 6 11 0x27e4fe6a24f33a9a74ff064cfd432915a508a72b464a7ea14e8a12b51f4d10620c895d95a22c94a0d925064e0b73d91a619354fd542b29d3baec45906c999861ca65757)
(br 95
(k 7 13 0x2832b2a211a453265212520c9aae53a294ab38d5c41916c93b87111256943254394149464a2d6e27c4ea1c2dcab8e9434f97441a94569565c9d54f3f10e4189f1fe6d9288720d4e4ad1d142c9458bb8a9adc74df27)
(k 7 10 0x2de4a8bc4c4895a418ea1d45d4fa9c589334963a49c26a6d47c5e2607746c9441a2e5621624cf658ab49fa8607555d0d1624d531d08b529263a9594a4ff3d88358cad4ec518a56972314a9ab4a9b24ee4cd23133a9a47554ad4e2b4b90bb3264b3f14e568a9abcc62efb))))
(br 107
(k 7 10 0x27e47a1a24c8b9badc7791e3bcde0db37276a0c356ebb13e4984fa6406d20ccb574fa9d6222caea1a9913a628ca36c944f86f194daa75bca45394f5986f29dde55d3e2aeef2ccbf09daba7d922e445afc2ae9b224b99bbbd6f0b)
(br 119
(k 7 12 0x24ab7142c312755d86244c927c469869593e64d5d6f331332832b05c9ceae9f5b8aba572961a9c193335bac49393bab85064e9f13ea77f89f0de8f1fe11294c9d3f4ccdea76189fa76999949b2256ebb01bd76a76182250d4daed6e2dd930b)
(br 95
(k 7 10 0x2666294e1dd4123576ab14e62adc1066f5d96e0ae224df2564c2c439334f892aaf3323ac506f1d63a1746f4a53ea710e474de44d3ebb55864a3a4fccc8e93ea72568eb156f2708d9b88f2dcab11d3ba642ee4a8d629372e450eae9bc944cb142366ebb09fa1a9e52ff)
(k 6 9 0xb130c23d56bb27c4a5175992b4a50b22e9f5c8bb1768d2c429d561dcb329cdf1d26e2e41dd77379f846aed1d47c5d8ab70a75984692b3b92559adc5b95658a9d8aff)))))
(br 146
(br 100
(k 7 10 0x2ccd7948b907d5bafcd74ea4494a1628d9ea1089678d73be160b75f9df3305d96eacceddf0b4ec842b59e13ebb21667ab4638b39f89b2ce6eb77790b0891f53ebb21667ab4678cf9382bc2e6ea307d2b59e4eadd7e42c56b3daf51)
(br 92
(k 6 10 0x42c7fca4c509f97e914e893a753e27e7fa449f13ad794846a44d762a16b7116244719f8419ec9f18e9a9523891790a353a2244993e9d5684e8bf9fa442fd3aad08b4eb5d6ecf)
(br 80
(br 103
(k 7 10 0x672acc715630d0e49a741239fbbd3a558a727eef2fdfea313a8b9fe9483798f2745c54e4e7fd0ea231d532fc546a654d8eef998a993ac54cc2ecdeb0843a252327ea6315ff510ce3154e439236bca67e8f)
(k 6 9 0xa897ebb18ec518e3fc338ff56b1d8a29c56b1448d3ebb42cff5faac242772a66e2a29fbfd4e31df631456cdc6294eff5f87fcdc4795163863a3d3b330a79f85b276ae24cbb9bca44dcce51c2ddec3))
(k 7 9 0x31cb71de5f8bf3bd6e9d1fe4e91230c244599954eb777ca431c59a6e6389f4eadddf0b0c747894a456e31df61f4891fe93a3c27f2948add7e4fc1cd7e9d56b3c5f9560a348afd861fe8f2b44994647a459ec5))))
(br 91
(br 166
(k 6 9 0x9da7e456561f53ea721667ab427cc35683895b416793f4de16bf049ab59ec919e49c47b1c5691f376293f23c9d0db376b859b0c3e8fb56a743d966c71234ad378aa3ddeb1)
(k 7 13 0x474e2bf2b42ad7ec92c442d5a2c5924fae467a164a5625cb5c2c4a93d8c92ec58b5e761b424592bf85cdc2657e6b8995c8b99992953976628b90792d4b635cde7da3d621ae5fca406f45a3d62c59d8ab0ab324b9bbafd9f2718a50515314a0b3d7e2a2bf13e45682b92c54eff))
(k 6 11 0x9f13393aad0b13e13ec985b5c13ebf8abfc4d57210b9a8a8aad92770915a8b17da1cd726a4d5622e33554a9e7e1a47b29441956c9939fecf))))
(br 80
(br 103
(br 96
(br 171
(k 7 11 0x1291239294ed72e4959237dc5c4f8fb5684991e56bee2e266519865d48c62a4e562741dd26fb64aa429e3a4193e29c6720c9f948a727c4fa0c8711d7d93e932884751641b154b0d11e23cda1bc8b21a9f23c5d9de66174ff2346f518c908d42cde64a7452c35062748f0bb37ccc2ea0c4e9644faa586ef)
(k 7 10 0x57415659629ae2e53e156c536c5c0ba3fcf649cacad628a73dc9fa73171398b8937bb25f6a925641852ce66e20c9f5c917126f77dc341ee2651986435069993724628dfe64cfc5666e94cce4a30c6f48cc903d9b5928f2e672ef))
(br 86
(br 119
(k 7 10 0x22aa8cdd450c913a47a4c47c8ea33f09d3d8592a50d47ccc1a4b13251e63ce463a665a8f711f518b88f31ca89a43cac58645d23246f713a63cce4a2662d4c3a88937ba3c1073358986c727e90aa231e669d97d243d93e4793631c9d998b151892dcc8698f334189f26e8f18e83619274ad2f26d2757)
(k 7 10 0x61a245293734b143ecc32e8fb30d4a7fd0c61a6f1b11b6ba7c4791748d362d50e61892a6d1349864a6c4eb0c97a368994b26e4a937d83fcf661cdd770c999986f70a330cb3575faa4266a524b234d8ab8990626c8724661a3c25c873888730e4a4cd2341d5df6c7))
(br 81
(k 7 10 0x13726f1708f9ca9c4e6aebf35c8994e29c53a467fcacb24893726e5d3249f86191b1b48e5664d5d7ea9126ab8bb15161a3c2ae675f9769d0c32eea2ff92849d173796a45551619172e72358a3c26e8b8cf57a8bfe72ef)
(k 7 13 0x91324d717e6ba7c17e5d4893e1bd133ed92a90b124cc39593f0d126618933262624d392458a30c61ce4c97db1c919864acd717ec950c834ccc3909292ae939ee90afc5f94320d16295235ab5d3e18a5fc742e421afcba911235fa7c2757ec95489f234c914a46b146494a46986fb638f709d22d93331262a31d5293eb50c94187727c349b526bb1164ea5214a432748b2a6a5a4667a8b0ddf25))))
(br 97
(br 119
(br 131
(br 123
(k 6 9 0x13310f3726ec70ca21d3b6b0bf29cce27453d652221ac14f959419bc4dce629c8b6383ba2c8386a94438a9ccc2c8ef373993a20d8ec9)
(k 7 12 0xa53fc8f56d6c2e88f37ccc938851acff8e9276489110ead8a8ad11e43b26669d27621c9c99221a3eb699ac46093b9387f94b252667e27e2a18e5d10db5a444786f60a7e66a723a4f9929b8a5324176b29494aa7399334dc45ab23bcee1a29c8710628d226f3253a0a558a2c4fe3a48a9d8f0b053cfd3baf8733fc8f11ec71dc9da669fb983db24c71de6e1dc4cd8ec93fd06bb))
(br 96
(k 6 9 0xa964c9d0f33272ab92b94a9c5cc9d4394f0b1322646f2954e4acff45c19ee7271334a6bb574f886ca447ad69789bd76af333baec4393e21a899c8594340de8986ce4ce266a70c994a7eaef7)
(k 7 10 0x42c64a1af70f79f91e93126bb21a22d8e2147947ac44ddfe0d649977378aa16a31767f808a67b0aed1e1069311e4ccf741ac43fcc941aed8e24d0b0eebb518c72a53342c42cf741a662249d24d535709d31e6608764b1def4956cbc54ca99ff739387f9666e29d37176c708729ea663a766610e63a4cbb1fea711f33949514a49d0a74cb1e161dc654a49d17656b1def25)))
(br 95
(k 7 10 0x15aa926f211fe83d2486c2c9991b1ff078684cd0b43ab5522b5669d26e48c85a930d45844922a31124583993a5d43ab552c5236244399fea3548ff26442c1d3ea70de6489d5685d325664cc9989f37c1c4f89f37c6e1af7)
(k 7 13 0x2d6a1bdc27dee7fb047bc6c7f91b2a54ec511e25c30552a77f88f4558e15aa92cc8db1deefb17662842ad652cfc6f539fe0b18aa3c4864a2f856ccc90c9490d6d1ec54586f13ac918a97122379fea7548c913a525629711d379fea759859d250b14959bdcbb182a74f89f09f569845999223d5a9d0ce4194a56dfe25c38a0c8f64ac41fe8323e7e3fd5abb08f8e9064f91d2ec9fac88f27d4a7fa9d8f07)))
(br 100
(br 99
(k 7 11 0x94a4c3793ebb21654576252455729329220cc25cbdc1fc671bd7e1bc308da9377aee5e9925e8a9622672f13b258593345cfb4bdeead2520df2f99a1627c20cc2d713eb93edee4993335c47bed631b176589171330b3188322a2668558accde4cc83133429069d2ec378ff41ac44a47dc56a64556615a4cd449d998a4d4dee7f558a8a2a589ee730c63995a2b692929733310a5dc4c10b33589337ba0d3f07)
(br 89
(k 7 9 0x1f67f83c545f860a4c896b8c1113072e5df0b0ff4f94612f779bc8ba7d82bb0c146d2647483d4d0e4f855c1c978ab24ea6ada4bdc6b8ef0ef43bed5a5184fae47f972ef1df3b22e3ddf62b48599d260eb1)
(k 7 12 0x99a2f073ec979fe127518ba1624f514f9ee25c106ffa899c47bdd3218c89a667b2669f8381cc8397a166f10b92877999ec4ee4a11f5344e2e20f2999a7d82ef12f8aa163fc306664864abb3dd3e42c41cada4bdc6095a9d548999321cd82bb0e6f710e9d77afc4be2a7b9178584197292a2f0b172f74f8569830b3ddded7)))
(br 85
(br 99
(br 131
(k 6 11 0x35c97a0c5394f4ccfb58a14589ee6291d27d4e9907f23aa75988d15b0b27e662fc5f8d737a746b95ac523aa71fc3f94e9fa9d6456aa644d8a2fd762fd4e292634cca4c4c56accfea5166ff)
(k 7 11 0x9d0de7f93ea71aeb10ff5d9ee3dc7f8c2bb5f90b246f76b9575247fc858a48c41a6d1318a44d235dafc4987348d7694a16575497bb5e5e3143fd8a8327c859237bb5e36992168ba467f8bb14a919fec542c7fa46f79293f27c7bafc2edf6ffab8bf27cff8d89d266bb1eed726e92a2641a42a4b165ead))
(k 7 11 0x83a7c185ee4e98a244ad2a493a0e53a7e4229c4caec2ee4e29e0f290abb064e27e0f3320f0b2a62b44f9bca599bde1abf1531272f629071272f85897c2e2e132a713210a4cd3d1791ac53ed713a588f74543de3a2fc6f6ba747fac416339474de7f93ea78389d3dc9f9fe4f93a43652a7609151ee6ba4c17dae3fc459757e9d1ae7fac55ab3))
(br 88
(br 99
(k 7 10 0x24cce48c933fd06c50c619cbb498ff061aea4d06ef10b0c2f7918155ef494846d49b5c4f91e459f62cc6122e5e45cfb4be464bdfead1ae23cad2cd4a1ae7da0e4631425ec541a652615a833edff1b1ae418852653e1ae23cc71711653a269f52856acc949619da0dff07)
(k 7 12 0x41c5192628dfe2ae49a8c9d12651ae48f07dd5d46ff978ff83bbc519723dd1e2ec9312949a8e5e48d0711ead14a91c6d3ed707d8732154e8727c5c8d74e9330ca4e9730b429bc42bfe0e41cef14e8bbfd461de8727c4ea4c7bbfd5ab3))
(k 6 8 0x9f3141cdde0aa734fa9cf71ee6294e49b1c7b894a9e0e56acc29d8229cad41d8e48490cbcad10707305de2b566bb))))))
(br 157
(br 88
(br 119
(br 73
(k 6 9 0xbb31c85a52d722e23c8b21ad34be662e49d85ab4236420ca5cc2e9a03cbee1a638795cccc6385b5cc2e72b7)
(k 7 11 0x434838b35bad33f20f454e52117635d0629d862432f0b99cadc4e66a2a73986c1d670b21a11e63a2c4b93ed3027d4e6f86b043ee1a6388b5cade729788f2e441b1cb311e639722e5674909f219222de730d83ccc6b9fe0f2698c797ccc64c2d5a20c41aec4186f53b0c29f3f859699987fce4529fe649c4ada8ace0e69))
(br 107
(k 6 10 0x4fd2f1565b9274f25e21a90a14c1a79bc2e6171716e60a9c418e248cb3569234c891a0d1e14eb342926c711e2d5465b9232dd326092324d412d4a78a9211830d11b2dda649a9c569325bae6169f)
(br 89
(k 7 10 0x23ca353ce52f11747a5e8db1c23ca76297245d2f7d92725efb42adc23cb728df64acc111e49ab58aff093d554e13e4e69f35037ce4a3539395cc36160a7aac354999899d254d1ff6929e8594f99ce429e17611929b90653864d248329d46187495691d29447b24ff38d44d307)
(k 7 12 0xff10ac71fe3fd6e6389f18611e5389f41cd464d26663ec64a3c7fa0c64d44d2c783ab45390d5b9074f885c6c0d28f99907073ed8eb910729d5208dbfd06992b452a468f23653895cbd1b2573947a4d8ec5))))
(br 100
(br 133
(k 7 10 0x60a7c3fb1c4fae41fd2263838d452e2ec892e53eb320e1dd5241e6a1513baac9d2e64241cb363afc27260d3cc70b9489829f9a8b327e2e46cb945d2590b5c639ae5c861afc4fd0ab3838c30bf2ccc754d446b98f21568b91cc3bb0c5cacc6b9665ca4d6e2fcd72cd82ef)
(k 7 10 0xc718f0710763ae4548c1484914f9572458ebf16e2dd075c93525f21568c32dc4fafd82ef18e31ca95f9ae2fcb92dcc1778c13bd27291fe6384eb1e0e13a7db1d720fb3fc1d6649cff4bd7e2cc49b1c5aa7daf150f623d3e21cc11729f598b9243252cc92b1d7e494245214eccd5112959b05debb))
(br 96
(br 73
(k 5 9 0x4fadcfb1fe29cab21afb21694ae56eb31fe26e559f67729c9297253acd6ec504fc365227e16d7)
(br 59
(k 7 10 0xbf3bc9297e27d7227ddeb71f64357e8b859a7e0e2e44fc3486b0ddea7086add664357e778ef435ae2cc35bbc30e4e7f8c383c354f2917e6196e21a56b0ddebb053c1c2cd214364ebf3fd564cc4e52bada672111dad883c76a25054614f1d99c342357253acd6ec5)
(k 7 9 0x35cbf27c5696eef16eb316627ddebb1564356e618c35983dadc2ca1ac37786bc841653a164c2265130d4fa9c13f0d5f827cc383c35661864353ea716e166654faeddf2914e30c9f2dd6627c5bacd7e2cdae2b4618d759adddf0b)))
(br 92
(br 91
(k 7 12 0x24e90a72b331c9c86f489dc34d4e234aaa743b966c548886a428b282a93bc9797e77a755a21a7796d2111b3aacc3bcee9d4fccc9a89354a1a21a59cfe564d50d6b886a8cb324d3f29141a486ba7d319a93927d2f1ae4f9fe7790c5441cbf4593f599072fcb3488bf568bf41d3e22c6b14c429cc0eb393ca6e4ba4c214759cacdde1de93116d321a90acdaf0b)
(k 5 8 0x18aff41c4dd078588b27d4e27d76bf13e46e1a12f4593e9990856c862a43652d7))
(br 98
(k 5 7 0x12517e992432b08f2fe3a0d2bf31d06ab048c1d4e0baad26a992a241cad26b1b489a57ec3)
(k 7 10 0x85c1c455f6b705d27c6f8387fbed6ea722a23d5642cad6188a8754761671107a7a7e7fa9c53a367da4d6eb301a4e2544baa70b263a642e85d4e92685ab5860863992961a9c85a5263a4d6eef16e24e77add3a0994956ea7948ff1fea31223894f1b26e5554e244e2b71355bab62a05952cbc9ba8c9aab490a6a86a6e77ade164cc8d89183a52a71463e8ab3893556c2cd2bf))))))
(br 164
(br 88
(br 73
(k 7 11 0x5ac8f59bdc48e6661869cccf78bbbc34cab8bb5c779aea30fb7b86bcad378a877c4d5f0b96389bccddf230fb2e5ee13e25c7977ae667171f6ff9cadc23d8e7d813506c76284a5721b5f6b7598992b425cb75c98f3315a5c8b731d1e59bdc264fa4788559ca5de2cc8b98ac74a45c8da1c431a0d8e56bddaf2f1f63ed6615ab37f8fb1f6b37b889ae41fe834cb158f1b)
(br 123
(k 7 11 0x2594530aa6c713963bec48cff1f6b763ae420cbb13ed321ac356853b0e0e2e4631ec5c9f72330d6eef07dc8d8e1a72f48d3ed720e8da8a45d2f27cf222e7da1cc327c35e5e8b9f6ab9c8838b93ee5eab22e9f649fe244791a64b8cb390c6b925e95a661729723c659cbed6eb3)
(k 7 12 0x1233fcb763ae4d720e9cbbc5b9394860e1867db2636b31f6598b727c5ba5eb38b859c5d1b4bd8e16ead22ea7064c5c64add7211f1754d2f56b1c4a65ea9a7c64986a98d34fc328c68f1926f8b969485399793eb383864c5c69c8c91adc22d6e2e4c7569672f21a5b8bb30cd329cb3166b98ba5e30cd310e3793eb3a9c1ddf33)))
(br 100
(br 72
(k 7 11 0x16677ca44f9533ecb913e8959bdc2fc0cb2f92ade66187073fe2a11f172e4bf08ba7cc347897d45295bbbd762ecd7226bf0454fae46b9522e536b76781c587077b9dc33cc712f5bbbc5ba7d721f65ca2a94add663dca322a94addae93)
(k 7 10 0x5d9272526433e4a4cb5c4cafc77a2a25e8f25e9f7b91707326c8377cbd9e25eef49ab49c8ad2acc72cdee22e2b6a635cb397bdc5496e35d5acf0b731dde16eef2ccc71ef2f6ba4ea2711724bdde2157e2e477a7454e4a4cd4576274a917e8903bc944cceeb74eae48b9171df3330ab59e4dcff06193f5399c1e2b21))
(br 92
(br 103
(k 6 9 0x136559d49f0bb25112434d73889097447bfcc248ab44cc69a4499cbc43666226264352b69d04eab70ee63952495214f8949af2f2566bd056e46ca093397bbc04730b4c69a0aa430a7d5a93)
(k 7 12 0x1071aec506ba4d23290b327dff151322a5153892f24d22f7063ab4d74ea520b395d05ee13f1713e27e2e2b459a7e5e9d22e97a66c5123291ae7789bd05ff153b8999ee56895bdd173bc8aa52ff489af411222b462a46663bdee1669135e532f2523aa7d26b7))
(br 73
(k 5 8 0xb71866396eef1566188aa52911d56eb31dead061bfcc733d22c5)
(k 7 11 0x22abf1462fd32c513a7b89d0e2f75f86162aac0ba89264f75f83a9ee7128c2c9293ea654e0a748bfc4bd7e7b8909a6917fa658a22e839ff5b1123098a4eccc839377fc541a49948bdd5ac3141598990df415fa5230c4ddfebf1de30e0e4ddfead8a89d26490922a09d47fc544cca54e7badc174528ea7114b255f892a458a294753ec16491528eabf5b834cc3908d346e827517e46eb234cc37f9a55acf)))))
(br 73
(br 119
(br 88
(k 6 9 0x8f11e41b1c25cae9bc8363b5c9c9a653894a2b2f6ba8c479ae619a623c36b5e5ead22a42c236c67dcbec226e7da6c99ae4ad1fe638ca1f4795cce522114a90b92762a266535f0455ca5c4ebee26b7)
(k 7 11 0x146c331cb72b49992912f4ae6b1525ef70994e522226b9a2cb99e6830b04d4f29f2b682114a94c425e6a7d434fb48ccd6eb90c735cb94c8891c44ea6c3dd339793e13b3585ae56e2a5351ae7b873679c55ac9))
(br 107
(k 6 9 0x3245bac4c11835d1826d1828a8c17b85bae45cb06173521633c4a64e91a169f60c34023dee7120d622bac95ccbd32c7)
(br 98
(k 6 10 0x48adcb11355b8fb29d9ec11fe244368b929cf2c12c56e2823d85294e798eb059f0d0c37f89b91b53853c6d22ad0b95395a4dca78eb059ea9132136b74883394e3fc9aabb2f41a6562c7)
(k 7 12 0x19e8b60c349f31c304b7448b732aa40a720d9ec18683fe6ab70ee47a7e4da6a4d48d93a9b92832cfd4ecf54ab44bc8f3ed6e678afa5e2bb338badd3e12b4d5f6b716e28333568ad27d82cf5488f2c44faba54add8e33cb110b638ad67c6c4a41455a48cce822b4918585114e914f87da4562b709f5b856d4c41d049f67b061ab9))))
(br 88
(k 7 11 0x91326365bb1c23e6a7d8b78693e13f0b055da66b3311e7f9eefb63ab45396e29cff2de1a48cff2dc5bd7441e673524641dfe5bc358eb908d9be460daaea6b2f5596e246830d3a9a46a74f89d2ad1b2e49aa729bc344fa5ec785b5c2dcd330cae3597653845d2f4fb4c53b0dee31c6495a539771727c4794ec315d89ade662dc45b1c30cad63a9c26a86ccd8e5bae48984f94ec141b5e16ef)
(br 96
(k 7 12 0x16eb929cd72fc2eca726b3326af75f90b6ba7c09f5d8ad27d3a949537bafd5642cbb35c85ae427d0b4a64627da6a75bc3415a6ba7c7bafc4cd3ebb6491313a5c86514e734dc358b27da748f122b9ae8731129f2ee1b335b8859ef352669489d23d299aa9d86ef)
(k 7 13 0x186a72ec2fe1a4f9de6393a5d98611677d04912ec9d5bccc1aeb78693e63822e8248adddf0b08dc34c7559861a70d27cc7186ef5bbdc176266917bafc7bb5d3e244612ec5f97230a758e1230b09f48bdddec9))))))))))
(br 100
(br 119
(br 152
(br 96
(k 7 12 0x12f1ecc35b9624f89f1de7626cb327c679769d9688590b4ccfb5ba6c30e529f1f6264fb30d769d8184cc4cc2ccf19e99bed6e9b216b313a9f5ea2442c9d5f80fe6537c2d6611e9913e859538b9bd761bc99a528b0a932a3c24b0b378f69d6789d07b1bd1e23d294faed86a1)
(br 91
(k 7 11 0x18f5133c588cf2c5363dccf19e3ba757e7d19e136b5a285dbec4d926cf9b841d0b330b142b0c1e420da5515ec9412f49a06812f6d299949252065ebec4957a24a8b81b3c1cd32929dd3a890991213d94d4fccd3a4bc9f13e97a4dee26c7b1163ed372f6784493b1709d2989f17a9da1a733325a4bd2626c8b8189fa4c39a757a998588b24648d0f3e8f78b9f6536669308b7dc0d62b9)
(br 131
(k 7 9 0x4dae40f6b917a5aa6e16c724a13a9f10a2757a1fd430b99afc13f3326717429ee0febd13e27c961bd728585acc2e47d2d425a7f5ca66161f463942993d9290a15ca64b54faec2c41dd76475277bcbd42c3)
(k 7 10 0x2757e2858e2fc22cee5f936c75cc2c34d72f708f2751244c931263d93f035c89c87331ea25511e4d97e6711e95bdd42bb05ac2c9d2858e2d5ae28440a249d5f84f98e9b12f31d422753ebf5d83293a5ab3c33c931ecc327d1227d2f25ec350aed1f25))))
(br 146
(br 148
(k 7 10 0x67aa4bb1ae2f50324d36b72cc5e9764993a811075d8b318e4dadd261aeb75e85da6cbf09796d36b781d4433d7a1268f5d8bd40c819f48f5b85bd0ca1b057e16e47a445eb0566890544c27b5d92f61863b0cbf055a88ff20f3f17f0333aed3212f3788519586bb4789d08a27552bf2ccc320e1ec772297abb1521957a1bc7b22b3d82a1)
(br 144
(br 103
(k 6 9 0x23c24d36b71335d87fa6f3320d82a11064acfb26737498d318eb7a75173fe9231cff9692724e958f76f106ff31e06ad)
(k 7 12 0x1fead0979ed5ac70ad3eca17fafc24d3b40ede3edfeb71421375bcd2ad0de47a864ec304fa3cb7a89514c84fafd3a16e61cdc5b8f618d3e61a744f966ff4492f25a4e982ff063cbd324e8ff2758347040cf73731e5e8b8c123cb5ae6819edfe41c7761d4542bb25ea38d79d881adc2de76bf15ad720e3da86de2a49da743b8c21ed3aad06718649cbd3283a858f0b))
(k 7 10 0x712845694215740ab5af513041c4c1598a8a04c1568bf2cc8391e2f4cec7509fc2cd020febf508b3166bd60a24264b723ea2137514088f11e5ba05121fe9f608992a28f11e6911e2a94745cff42cce7f08f228655eb0542bb11e4085ea6ca938860a6d1225a4492d0f693a8a04c1568d71fc4299cff31c1157656a3c229525e8637fb0542cf)))
(br 86
(br 144
(k 7 12 0x49d545b98e69d24639432cc9340d6e8b0b334e931706198ea1aa88b0b93fd16b71fec308645b1c7fb4e92186a11fe49d866396f031173fc7b0c2c38383db1cc3889b5885b4bfe5ea1d253b330e6328d70f6b730d3a35cb75c8b983c2c106c7978b94de861233992669d262e2c29316e49c0df6cf)
(k 7 11 0x2c2a4d44b084598761a8a4c4098275102a4a2422d1730d420c750a64498b791becc3b08c354424d328e933918d32ce2e8116663a2e61a8692f714223c9316524e468ebeec228491ccc918e2b51264d84993681a894317a4b3c27c8f9d85b9a63fbec8b30d2633cc722cc35084d50a22d4244cd72dcd349bec47b0ec219f131423e8d333cb731e273311ec304bb4e6630dee89859a7c9b24c8ba3c5e92b1))
(br 92
(br 131
(k 6 9 0xf72664ce2ebb2668bac45b9662853925e85a16662928f16e5d91f610fe5da8533291a6589761fe3d93e2dc9f25e7b4e859a15634999a1721)
(br 91
(k 7 11 0x9f2443ee47612468bb3c266c30b22e9183ddf7232667b9330fa19ccaf7a4c5d26b12da215391ae994888525e85a66c21494988f1acb39988945a156329099a184ccbd26024eaa9fa68fb2075597a7666155999f7651f72f0f621477117032aa7da4e5e9d6785b55545a661629a9ca4c1f761556be9989722c8912665a4a156321)
(k 5 8 0x7ba17612c250869d86272917e69815656c7498c799a162668bcb48199c39a0649a757721)))
(br 131
(k 7 9 0x1518baecb10ae982bb4c92f1330b9985c50af73058729162639661324e9833345d7623cc108323cce1dc8f60aec2ed3393a75872117e12142ccd173dd6627c30bfc4a53e4cdfe990b37fc5d76099a151eb10ff4f869638852b6610699b9dd1ebb12f8ebdd8749)
(k 7 12 0x226bb33cb1151858bd2a6272917667c8445d7622ebb2fcc77b99e18e4b66623c653fcc7a893abb33e4212149b1cb32fc5ad3390aec4ad8e7bb0ccf94d245d88f67897afcc30ff4ca2e61aec81b3e422eccf1335d99e9f0995d99e33e272f0775db0e52c1))))))
(br 107
(br 146
(br 103
(k 7 10 0x5450b055d44b7a4a220c6bf2ad0b10a42d4242cb74eae6428b0a8a4d5a518a1948a15c8ad28c28d0245afc1f5164a5174fceeb74ec0c2149aa3d6a23c4590aab3054223d7246cb50fb512465593f4b51b90984484fe9d56a7c46cb94f846d2e45bccc1508b28a5a8cdc28471a8c6c5b983294d832a6c48536f31215bae53abd)
(br 133
(br 78
(k 6 8 0x1375fc0c4b62e0f72d638328f6ad2e60654496ad2b95ecc424d5a5f93e31c9f12f32af44f97f03aa94b21)
(k 7 11 0x2a2a11364fab42de06244a52b4a159871285315457b3705b93e6190ae441d6641d3e28f2125a45ce45686f50d457ec70a11370f5e84da644c9433781ca455966509724b440d455a4b44d93e19543515e89dc5c53cfe54e1e4faf44fb1e722b422d5aab132c706fa786330ae64231c87af487c0e5293))
(k 6 10 0x1a65baf43cc9f5f8f34d87d5bc0c5ea6a13f2340c59c3d366996e13e551944f98c4fadc87b4d721665ea6c3da5e26b234fadcfa93)))
(br 152
(br 139
(k 7 10 0x8aad136c109c914fe2e53ea3111a2a6e273495cadc5c8a1a9c1c568a32e53e285621fc5c91eb18887f23cb127e0e13b44acca3172d31722f4e256a4e5f151722854660828c9b5889b97a044293a5aa7d5a227492c45ec756ecf0bd5987350867aac9b27c338ca69a4d5a2ad372e56e1664d926891664dcb949cee5e276c706f2ad425ed4c599564fae60f0b)
(k 7 12 0x50972cf3dc206b9679ef110ab5696e2e5e640d3e4dc9aae65f15093b0493bcd7a2e64216656972f381c2c8197a30497af54225e935c9ee1422868b34d73210935cb1c3b9169093e1ccc75089aa434f5caf479c0e16990c727dee0f69f67840c0c26d6ebd44881c2c69bdc4290227e06cf56ad428cb74098e222932ac2757a2b4bf81ade2a7b86095a1169d5bc0c0f6459729d5baf59efb))
(br 92
(br 125
(k 5 8 0x13931c41c9cadc22d26ad9089388c54f717a4466a2f44ea2d6ecf)
(k 7 13 0x1495bc844fc4427e22cf3dc27c9d5bca44e5214462a13f113ccb76782dd9f210ca27d9f11aea2c2f56e445234f879add534bd2627dee99088a7d9eb502dc8f49ac62a6789a8b127e931533e23170bd499398584fb3d6a42d118bc4c2ce222acb734e421fcb7949ee4a521858bd1114fbdc2dabd9485ed866a2f6430b4c8f742d6a27c27d6e69c544fc2e2f07))
(k 7 13 0x1131ee67a1642e2e6d1328990b83af4aea56306062657b290f33059e85932454b1106cf42e9e8b94f45c2ad32265070b83c843ed9e1e68b265172225fbec4fa2f073f8931f7151078b828c7f38ce5f6b122e7db3d37491f68ba6a3dd13162fbb08fb19f1388867cdd1726e67bee4240cc727283a3627da71713e0fe498c2b118f1141e2e5ac54638fe69bdc5a8b70814d96f2b8bb3e92ad))))
(br 125
(br 92
(br 103
(k 6 10 0x13534c9b137210a14583da6d8e8f09b63ab42c66a699174d97a0f69b63c442c499a460ca9d88927214589b137116388b8189892f909ec486ca2748b97a6d7ab7)
(k 7 11 0x42aac7f9571583acc8189d5eafc10aff4be4212f459bd7a40d110b33f9162f53b212064457a7b8a8a4a4c9ca2a25e7fcce428b09b8887f4bd26b314797c0d62b708f3d9fe10390a227b5b888a2c478f61ed6e9d8a8ff5d8851ecad22e8f1114eadd62c71666392f057e92b349ac4102934be2f310b331d6234cbd126b397c456ef7))
(br 86
(br 103
(k 7 10 0x7198d5c44c8d93b254d8870ff4fe4a8f26e2215338cc4389020779fd44ca4c53b2549aa45b9364d6622629ca3a9b5092b227350f658cc413b333dc9622c71259787f10692845ea3253fa75564fd25071978f7351319f83ba764aa94985464a7b1254ea4d6f03)
(k 7 11 0x7fc9622818979ff2590adc1ff2590893aacb798afc3fe4a1fcb73fe220fe93aac7b2de62c72227f849ce51145d2140d6e0a19ca227f2465ba3d8eb105fc0e421039b91747adc4453a22ea141d113fb1c63a26bf98c545998e5491b0fe5bb1ec227ec3142b30ab38c5c284fe5496ec798824c34e5e8ba3e62b32a42a48398b1e22f7))
(br 80
(k 7 11 0x1fc42ac5665dbfca48ab21c1dd56c123e4a0559fe93078a8b35dafc15698d460e23d3a41c8f2a27f26d7623d62c70c7222b33f83dc4463a3d520ab608544feab83accc718247aa662f711731d3631d5222e638a8994a8a75528f9288198e7f17a63a6c49a4a2ac939789d1fe4ea1cf73daa622242772f490923a8a72a92065e83dcf6650f69d54cc582cf)
(k 7 10 0x1113eac483a222073758adcc71262ac58a2e8f88bdc639ff250bda899e7b9134e85bacc4bd6f03097a756ebd448ff2224c982ab1feb710e7f9032f56e8916663aec274ab156b78184eadd7a0ff4fe228f2dc818c27154b3e4abf))))
(br 131
(br 92
(br 89
(k 7 12 0x4845093e4bc9f8b9fc4d5213796e4f86f31cea284244a194a427d0d32b32d98c5c3ca53253fc2c479314452e5093e5abdc7f8b5798429fe161f440ad53ebb11e4f9494854216e9f12e6f11e692845b44d4d35b52e50d24de859989aa5b11063266859a66f4294d50cc4214de4f96e1a4a18a89aa3cb716e3193534cde8599d262eb1)
(br 99
(k 6 13 0x4c6672d22e9887d4965227c7b097a3cf64fcd4444a6b716e9b99a7406347cd42151eb799ac44f899bfc9f3ce4e4daecf7139484fa1764ec954227c4f93a299ec4c89fa5aec99a96a9a6e630b)
(k 7 11 0x42cb10aca9e448ff3185962b72164d91ebb121859ee11199cd50b4e890a74519154a4a33f9314853a770791f5622646f1f53b115b92521618cbf23e667d2629087f1f6221fd2150a6455e164dad44dc5d769f0991f48924242d2f98a752e26c485534fe167f0fef71319990b92a757e1315184ccc5a70b0f64da2455bdc1fc8a91785a665398a756ebd)))
(br 86
(br 123
(k 6 8 0x7d13e63b0c34c4eb0d522d4c359841a6459906b513e41b0d8f310b754853d571113eb55984c9fc799334faa488add8e20c4453a872cc5ba7c27d525bb1d8749)
(br 133
(k 6 9 0x63986b118e1fe2ea117e284c73fc942ad661dd6e2cd7e4d51717f534f83f9dc0eeab4e87d264fea14b58f310bf31eaa2fcc79289f31c1674b63c965b21)
(k 7 12 0x25f114b97e4456e2fd86a91352a6224456e10b2113592843a4c45869f0c3508a94d49aaa3498883d93e7f98b1c5b93e2929d638d38b8d3222a916e9f222988aad451125b310f3a8a84fec74c96a2367fa7c90a6a21c835488f26a54a0d8e9d61c544d5214f81a485478ab4facc4850a5085bd24c2c79985b956c70a198a2215c4fa661fea245a4acc25d6ed38b899a3c20cb747b1d86b1)))
(br 95
(k 7 12 0x10b3dc8913e5e8852f4fb331122256654b0c1fd7a2ec42de67f63927153859c513227292a293a172110b38a273113e276224846113b11a8d266642c52512b32a586a107d9a98e5497a13fa8aa5424d4c72a4bd0b74f9f4a998e30e4ea1998c728e63cb43f88131c8927642a1272968419671b54d122853abd858ff0ff90984a11114a66a7d09f3e8ff27d0b50acc4e93e429272430b50b1d7725)
(br 146
(k 6 10 0x4b4485514a5227d1294f98ea1129978c34fa241f50e1a44b4a1a8a532f798a12a3277f8a8bfc9aca53e142c727e16bb)
(k 7 10 0x11e1fc8f12e6f9bc5cc3085102714b8c347ad427e5a4289727d7a4bd0b2529f5d84fcb42932948953117b8999ee8f13e3dd1e3f0f7479292ad3e85589f45891b44cfa54438c2e2e2c58626ec39487d30c5898737908f70ab58a164fccc1c62a1fcc12a631d6271a89370fe7185c5c63a6e2c4e2c39881fde6f71ee58897bdc222ffa8ac4e3330718a8389fc3fcfe51ac4bba8c5c7bb0e92a1)))))
(br 95
(k 7 10 0x16ebd31d03098af66b0b142524a115e2a272bd859391731104bc6d525bd259f4f12f42c81b3d39509295c84eadc4456e5dcbc143478895a2f56ecfa489f13ab742c81b3e63331535e82dea3031521f66b0f25e49d564a56f3342d3a26a85840c9c674da7c79a16b307d4da16c75d888c9c1f6233526a28d025bc0c10ea24e92949d3f8887d81899c9c9750aa4a88a39388d9f52e4a51b2629d5baf59f25)
(br 103
(k 6 10 0x5243b89d2ad6f030ee4da4e26b27223174793126b1126d5a9f0ad4b888ac51e4f8ad22250bcc8f93a162231708a4f903254d898a22a4a6d6ec71360534b9367b8889726de64c44e64a8ba6d6ebd)
(k 7 13 0x1495aa4ab30bb4d84daed0b8ba7c4bc5ea6aa4a7e2243c8192587a7c27e065e90313e59d241f453328c2bd49cbe5225f318a89facc4c65e9faf42f66317859294441267d59d2437a064fccc4ce724ce231758adc4788f58849ac48aa6e5e1368f4f89792f4c92947a4c53e52f315a47a7e4e26294cbc9f13e26c9397a7424e928b89f15a8f99ac56e5849f4fd290bd4f8bd97cc616c7)))))))
(br 92
(br 136
(br 103
(br 125
(br 88
(k 6 9 0x5596e911ae7b96e8f25ca39ee26a69d262e9b0972de9e2dd3629c40cf2b795a2c256d34b936bd256298631fd5a22d6ec7)
(br 151
(k 6 9 0xb756c0ef2244508814dcacd74597a4d1564d93553c9b4589595a931ee9b549d42dd1b4fd21958a4cacad548339063dcad7a9d)
(br 61
(k 7 11 0x3392b4d5ae31d5b47136458a731d3f1264dd1d5275086d7e5626a436bec7568c715aa908381af68e9d0a39af35485164cd8e53cad8184d69e24537498b84bb5e57150ad24c975b9a645d361ae95adcd34589d147999069b6384c53aad116499d55365)
(k 7 11 0x1d460a049589b40b4c48c3acad1640adc18d16549352a5261226badd7a35c4d95c6b89b56d946b8c740d174795b1540869a3c9aa4cab28e7ba2e9b16e478b7558b734d4e18d368b16e5395a1e5132276b266634db1c459362dcad49aa4eb4107145829c9d95a2da62b55269))))
(br 107
(k 7 12 0x7b4baf48b1169f20629d7a7108f24c975688b5388b22681558ab29c975885a91675116489f47f4fcd44acbf2b51e20d5645d264b89710aa75e903494b2893538b2bcd2f2b4351612b3ca3cc10b5408fa4acf27b0fa4d56a0f395a867b0ea8f4598c3d9fd3f2703ca055629cab4892b2ad2622e86aad16b7)
(br 137
(br 139
(k 6 8 0x4d4b734c549a625cab26c55a3eb65728aa68c19389b6989a9dc4b9562ecde9b34e1b331633a858cea13763589e49d9a83ba5ca725e515393da6da749)
(br 147
(k 6 9 0xb529ca796a1ed4e9f08353b1c53af4b2a6627ca95a8959ecbd0adb5b1c9f53cc43ccc72f49f4ec94a7827cf74f9c89f2c68a1ec4da56b109d3da7eba1f4348f7251365693e54a9ecb0d)
(br 163
(k 7 12 0x95a5c5eadc831524fafc2ac972752f12e4e9ec2acbf3da7e6a275a6770bd2a67e1ec3daf4a08f70d3b98e6f063a5c2b4ea9f9a8bf1dd5269ad43da8604fd7e1b1b50c5e9ed360eb0d2f56e6991b2dc16cea4e9ed52a7)
(k 6 12 0x26c8a3dadcc70a9a08f64fa9c2de4a53a7453ac458c9a9a767a093e1eeee29ebe5045b94e7b27d3a29d63331a62755234c3daa54e4344eaa56e2dd8f65135558a90fabd4b89d1525e9f56e2d58f2f))))
(br 149
(k 7 12 0x17e7520cd31364b89b3a8834e8a950caed1d3f949ec2fc975ba4e1033dc9e620834e9ee861fca90b64b8bb5f9067ba38a7116bf14e3f9368324a4594ed39fd9425ca726c9a24c419ec3caf4499a6694e85b2fc6394e8314e8bb4ceb41182274f61d45fa743a8f335318fe17e7517e9d548949e41e54e459d5369f0534b9a61063fa7cfa1064ba3c9b4590334d4eb1)
(k 7 11 0x83104f327c2ec9f999dc274fa5aab42673927e9e274c72dc4eaa43bb4d5aa703cac49f9389f8d84594e99d1ca3c8c2c49f99bdc419335756229d3f27a19411ec5b8f74707b93a46831238b8c71dd4ead099a46a73c83ca9c8f1ecea9f1eef3a7a6c27e66136813cc408fa9fb287b106799a4408fa9f94899a8e8b1169b0639393654a7cea2f41171ba09d46908b5488393a7d3abf)))))
(br 88
(br 134
(br 123
(k 6 10 0x2ae726bc9c29966a39e6b70539f6659e56e32cd75164e24c53a2da6ad059d1c4e4f3a7ca56e4e49c966ab27e4f070755b837adc83a7e8e204569c4790de559a6659d62e46de69b)
(br 163
(k 7 12 0x4acad1334fc1c56b1c1d4489f53e378ad93b5c5398e1bc971e5ae711ae1965dbfc65b1cd79586587b53b1cd7568bb2cc96d0e0e7f07f35e62b28d7bca8214e8b0d7bca7d5a27c8b8392b2b42fc1d2e35c4f9164ccc659c1cdeb713e0ea2cc453ca7e0e1233a9bcaf945a79419f9e56e9b)
(k 7 12 0x14eff26c6384acf32992eb77f8b72465bc9daf4f0fe5b9a6538ab27cf324e3fb5c6b9e6b7a7c1c2bf393c9a62dc9592b4ec9d8e44ccb0559d4912c6794fa6c2beb74f8fe5089f2dd2e2dda72b8b8c71e6b718e5b9a6ad18e2ecc729cfe08b24ca6795bcadfe12e379fe1765998d3e55cd44e5fe55c9c7988b196794fa6c23c65a7c7fa5ab62992e37adc538f35b859916977fb4e0f33)))
(br 131
(br 139
(k 7 10 0x69ce545081b2c5469ccca28ab16fa39ae6f145599e66a454a592e37ccd6e0a2aca594b94f331ae1163f2f4fe7fc55a7490d32c6b39684b86f458ceb32566bb4c4593ecb8a86386f45adc48acc47aeccb25a2ad162dcf29f1fe65b4e676d)
(br 79
(k 6 9 0x22c7f16e790d7ad8b35393526ad72dc509fca79494925b354868f4f17a0452ccf24ecd4b7a49350de3c96eb332c2cd223caf45dc86db33)
(k 7 12 0x1fe9729ccb0d33188f79adc3f8d716e7f8a8458deb7a385bd25ee3fd473dc959eea3addf623c0de7f34e92ff2561657fd256d18d22b79987f21e292909c68eab0fe3c8ca37add4eb30fb0deb34b833aad4e0ce7daadaebd0a4a3e662c2a4a0ca4acdfe22c45c9de658cf308b2cc534b8df3314999bed6ec7)))
(br 125
(k 7 11 0x9581cace8e1fc911493fcac31ab44e4ff478badc6985bd3cad4ad165e8b712e4cd395bd3c5bcad66ff1314ac2b68f358b92b0ff357f92b293330ff475bb1c69a369fa064d58e50c9fcd4d35e8b729269c5ca7af4c78ab5c4bd6e11e3fadd8e126d75e84dd2457cb734d165989134c9ba483f96f5f40cc62ef7)
(br 137
(k 7 10 0x40cb31334f86f59cbc5b84b957354f83fa9c56a3c3f8ca569365ba7e671725e8b93314e999944fab41bca7a3d864e1674f51c4786537ccd6ec70bd264a745cfe31d1737851c9caea2eb74acad4f9614ae52d7)
(k 7 10 0x2b45ea648186559923638103a39ecf2655ea9c1025ed7cca34d5b1713e0fe932dc91a7c97a78c727c6393ea11e65e93e9734d322bea393f1e57a59a4c3cadc49ca4adcf29f5385da34afa9279126a3b4e2f2b)))))
(br 91
(br 123
(k 7 12 0x27479acc99b1c4ec5c14f6125e2361e4f9e725045cbceb49598a18489fd672f1669f5e93313ef363c1c4bd6648d8e26c3a9234f29e8d0ea56cbe2efb133a3845ccde60ea9b2fc3ace48dbce820ea37a6c5987579c1c0fa639987579afd3f0d)
(br 138
(k 7 13 0x206a72931711627e2e2f491a7d4f2b24228cb3a483d93f499989793f318b94314c45acc5598e5988b548c722c46acab3488c75693f331163e963479ae28c46d8cd7299a618c5359c5cfe0f646c8446aa4bd12145d2b46acca19669f53c1c568c7484ea081b29fe562c74f2b43f8bd539ec34e0e24e9e95a362e0f73922e90ab5fe4d52114623d26812f5aefb)
(br 148
(k 7 12 0x1654bc9f13e97acc798f61f53f0d13e27c3ed8c328fab397c4c3c8484ca9f4589f4d44fbccfa4bd32d707d2661e27c51e9295cbe264acf317a95a1e2a4eb2f11692a3429891458fa7b1164c8fa9f8386f2647506f2fe7ef31ec116bf1bcea4ca7e1a9d049bfe566b8434ea6ba2ca9256879aebd3d81657a1ecd3549670712b53d66d7468a5bfcbf44c399661d4f7070919e6562f52132b5d3ea7)
(br 78
(k 7 11 0x17e2fd224f95b2f04d48a56569e61353f0725648bec234a92f4a4a7e0f31079b2e4e17a912b4f38396558d6f2b65e3edfe0cb2f44d074fc943fe56a39073fde615a95c5c95bfe820ff28ab4f61f4a725c839bc3e8afaaf033aafd3f0d)
(k 6 11 0x2b44c91341cf29f1322a51a2a4b316707435224348b2a55a0f307434994fd9411f173fd163fd665489348d3e7d8a92cab327e0e51c56a565f9ff410ff1e4bf459ec378915fa7e1a75)))))
(br 85
(br 123
(k 6 10 0x125152fb0a71d40eb2f69d256634c45acca75ec1c1d53e1d55214f23cd75997f531669f938839af3f3fda70d)
(k 7 11 0x1131669a9a6d722e7d890a728b45c47accd383c541d5173fe1a10d3aa2cbd0ea34eca1d51ab305b2ccea9f8383493e7fc344588d5e8912353e1746934c7f91e8d59c1c469a6d7949171aefb1164f88791e8d599a7078aa9c45e0e21b2741d7e49d176b90735c93c34ee24ebf17f132424956155c28c67bc8a33cd1e86d6e6a21a90a64a721ab5a1c1d3ebb))
(br 94
(br 138
(k 6 9 0x8b45ca713e8b8792354f2b0de3d93e584ff166699af17116285323ea7cfe2347b1063d9669f53c1c6397e7f9aefb)
(k 7 11 0x699963ce0e538fb32c83a447fcac83bcd8e3fc83bcd7e44cbf0f659c1c8ba0ecb4fa748387b6397e7f9132ccbf32c20d7e65967074f8ff22627d96c7142284794f8f64cb5d2631c87a4cff17e7b226079275523f9ee0e9f0a78f28d3db5d4f291e66b929244d73cc5fa7e1a2fcd77d859a7e0ef7))
(k 7 11 0x4e92e7bb2cbb0bb3de1abf35c11e86a74bb9a84ba624553347a74bb93b1c658cb6394f49dae152bf10da7b1d271970717e2fccb83ccd3a4ad078a9274351313646a4a24ea1ca56a49c90a349b99c1d760b55998f0711b4dc35ee9f))))))
(br 144
(br 103
(br 125
(k 7 11 0xc740ca94d481d0cd30c72d93318f5f50d42498972ca95a2cbd136c735d0b1b26618a6ba2cef11a34a8435d1654a4eca35e06c103be9b2b998959af23116639df3342897d249592f4e4ea6bd95261124d93397a444487b24d3ad75e91702f8ce3f91e9d95cbe06b716e6993f34dde46cc1266d35485b9de2c46963cce5a1df4309d5bcbe06ad)
(br 119
(k 6 10 0x14307b53afc29e5a4bd26d3048cccc5468a1a664bcb191a1493a48612052f2665395b439685fa2c5fd0e06b718a4bc959ee663152f09f4586953d0e5a27ca12865bafc5fa9e06c1)
(br 107
(k 6 9 0x21e770a19c8ab97c5c5ea9ca498a21662d95036084bd26a1aad6e2f49f0b2c9e56a179a2c24c5ea9cad08340a7c20e4e85a84c222c9f10b7996ebd4e89d16550a058b25)
(br 146
(k 7 11 0x21f43a49dc4e912932ca5b949a1a4e85a1485a8493c0c1365d2dd1226c9d38841afc5ba9c41a6d0abd0f326c6f4488312742d5a5493ebf0f39ba8ea1a1693a6cc24ac959069b62a04b5ab2112835268e26641d964e2749729d2769a1669)
(k 7 12 0xa730453adc8790f9697a2ae0614e6906953c0d8206953cb453c0d5b4311e2dcc734ca125d362157e0ea9b0eabf3792b1825bafd1617a7310a56c8c4f8ea1d50a1dd5b3334c2b6ca25cf64f8d29353c6c26e6e1364ea0cd32fc4dd362dd7e6f998b2a072b1525b8bd4dcdd16f3)))))
(br 91
(br 98
(br 101
(k 6 9 0xfe9d1de4965e9712ba79fe274977799c11a8d9cd323bc25a6f9791b46acd2e1de59a353b0f08b4c93ad7)
(k 7 12 0x4ac8b31c28e8d839fe87acc469074e94e14d074cbbc85a1e4cd0b27f4743e0e28dde6b859d1d2b43c2749da2e6639bbd1a10f4cc3445b5d56772722727543d565549cc5c59bfc14d1659cbdf6116ab6b90f11a639632b0c6d7097b1833a9e7f391621f667468912c72b4bcbdde931ae87822d3253a35de4cc95a64fb97897a364b03))
(br 133
(k 7 10 0x14f45d55156aaa644e8ab17ad311635afd332514f17e2f503aac964e49c49a724cd3daf0d20620743998a1cb493045afe87034cbbc9f8ad35d166387f1bd66244ad77827ec743075379562b5a73f3b93308b4895b6b0d7a1ca4b64fc9d0a6435a6599fc519669f045a267ef30d394b5d7b07)
(br 138
(k 7 10 0x97c5c53cac568b1959ae3fcd39ca0635d7a11658ab4d765bec558f64f83a9eda6071459a67d5e84bb4c4fa2c45899699fc469329d1a64e8d31bd16b165c1cb1a66a1963246998fb95d343e8651f52f2f12f49498bf234554bf4ccbe0613258a2c27cad4ca7596ef)
(br 148
(k 7 9 0xa7264bf162608b14c84fc9e86304d39cc344ca724cc4f92ba4a06a719681ac686206570ae40eaa992ab33206b107d4ba4e5eef0993e8f327c7b86832bbc1bcd34cb2d622869f0f65885d1dd3f490b34faf54f07)
(br 153
(br 88
(k 5 8 0x4e51b1bcd30ad42863116ad49a06fb11659c1c5689f4e52f49a06ef1e6116d35693ecb)
(k 7 12 0x1a7273fc37a2440e868d9d440d559385ea2c46acdfefb1664f88b34e921a677216ca5ec1c5365a9f98229b2d29b3f122429553ab06caef24e9792b3cc2867f4be8e958cb798e60e24d032f42f5ff2b065a65168198ead7d8379ec26ccb2fde6a1d044c8de5fa7e1a0c63dc1c95922aaa342669a32e0e9f2aa7fcbdde9d))
(k 6 10 0x15f524994ac214cb37c344bc9cd7c995252622d96818cb37bbc2ced63188b2ccef25cd3a48f318c6f34d9707))))))
(br 88
(br 131
(br 101
(k 5 6 0x3fc59b5c23441a75761bcff3cd16c70ff948ef18e8e8b8831be669f)
(k 7 10 0x4fd0c59916d30bb35ec30b18e8b88b28eb3559fe29cc735e1616645aac434b37f8deefa4a1428f1eb58d7389331af0b4297d43cbea7c59b5cde27c4b93e0e2ab27d4eb322ed7a39391063bd7651d6761525fea10d2318ce43cde19c7f90b116aba39c54e4f899a2f391069969863116f30991c5fe79a0d8e1bc4b9564fcd4599563d89f264d3318b38bd1daebd))
(br 119
(k 7 11 0x2844b94c4ba4c33c0c49b5c1f47123d2624d0325ca6c7126d307d994d749a064e49caec2c72f4986391b5d420c6d72560cf1735c6bd1e933969a8c4ec934b84b9ae53a5e9369ab44f98e24c6f6b87fa8e6f33818cfe6b98e93176639ec9f4e8585267f8ff1be72672b49f4584999c499fead051cfe6349b5da6cb)
(k 7 10 0x8da9c629a679bfc62a168d9e642d5ac7069cbc4b94f1b32dfe46ccb15b170c58d8ad2ed96ff63bec1a6ad32c85a669e27e69ce4274de69cbe2e42cf32171b86894c8d4728f27097b1d26c504bd32bd49b4e5615a65c55f6d7)))
(br 94
(br 133
(k 6 11 0x1255188dd1d3279afca79e653cf38684c9844ca764ad70996994e2044ce629286386d1d7e34cc71334968ebf4884eafde628c992c292933354f84f9327f275af07)
(k 7 10 0x9f11b7db1c4c9e6bf1275f93ecb22e34cb37f8c7083318debf7993f0709f8d893bfc1fd329f83a9c6584c926cb6b8435329f10a21a50a0cb37f8999ecb34fa9e0f291f61ae5f93e8b0aa1429f35d167f1fe4fa9c4c8e29d0994b8d74e8d73fb4e0f15))
(br 85
(br 131
(k 7 10 0x132d309969a9cbb094d1d2713f0b5388b94f0b3057615b42c9fd1d16d762a8422cb3a39354f89f948469dc4cd47a1a7d7629cd7091a387514e3ad1cd745afc45c993a861265762cd4e9f8590f14323d02bb14745b5d8b2d)
(k 7 9 0x62a5c3b93656a9c799766294eff0c193a5224a60c9d762b48114e991d616bf0c57f8a75fbec6994e49d763cc45a6453e3679c34a797e10245a4cbb30c961624c8f14242d4725e934ca2c929462370d4c9dd8ad7))
(k 6 10 0x34cee9d7fb2c2ed970710b86afc24e9d659352ed0b83b1c6986f25cbf85b5c3fd0b8691524b0b6b9151973342c928c199aee0e9f))))))
(br 152
(br 94
(br 103
(k 7 9 0x10a45a6c9d04dc943d91aa789c3c7792f7d94348d035399c4e89d1ed7e4d89b779034bdf6910fb494f63ed2640d4345845a748913a499168d53b5c48d3627e27e834ec957e5153f4ce56214389bc549274ec962605720d3b25127858718aa2daef3)
(br 133
(br 131
(k 7 11 0xa7125a3afc28ed34b8b5d4c4b64a99d1d7e63a442757ef326a5193213b332ccba9f13e27c9d928ab27e2e2d6bf27d32d729e51d3a22669967470a6699674f3f88b26c45c4ca30feb34f89d79845a744593e4c9fdaeb7)
(k 7 9 0x51e4abf0539e4bf4fadcf309f93ef36392f2969192e9f5b853a8c4fadcf35fc4c2fd4650ca79124ea44b094f29d179c9329f5bbbc5f8bf2989f458a713a27d1616639d3d4e575b8a72dc5b9064b8b769a244f887b4d6e771123cc5ba2c6b4eafd32d7))
(br 138
(br 76
(k 6 10 0x1e6c728e979e6bf081a568d27e1e97adc5bbec34e2e34cc72fde611a6f4d413516b19fd3e2352f27d6f0719641ccb8b8d324e5e274154fe4eb2d3e13f2d28681a5e672756eef)
(k 7 11 0x5587f29d3f071aef30fa448c21f483a2cfb48adc2ddae2a67f16f3316ea7838b734c69b5e2e22ea32668bb2c53adddf391174bdde20d1710f77877d1d174bdae936586b8a7244d737c5c43d4eab838bf116d7799073bd0f14ed721e275ae79d044993a53a346bcbd6e71))
(br 153
(k 7 12 0x9f2fc24e4eaf9de5f92313b171624ebbd3ecb13a24a9d48840d5f898798690d4953b2745c2653aef4fadc379a6778b15583fa74234fe915b8b1274cb0939de9d37a64166ef4e974459664eadd3f0718e4357e2dc37afc2e96e9f2c60ef3)
(k 7 10 0x31cef35c34ddea318e6bbcc4d889a2e26656936b83f8de77a4d8e4e437a653ecb0a787a2635ca32ccd38bc1c778c73bc49b5d322272f5b86bc4d2743d4f1274f89d246d36b89d0b76bb4e1e996584bd8e4fd7f030b72fe06d709f659ae35da61946129c9d5bc3e4a13e5ba642de1f2510a27d32b110f5b8b34fa9e0f29)))))
(br 91
(br 129
(br 95
(k 6 9 0xfa86a6415eae9fc942b91a4fa9c4693e2b49f4e9e73307f97c5425f251e7334e94e1f691235562352f45b3c3bd464d855532ef35d170b)
(br 85
(k 4 7 0xcf12f8a94e26d8a2b44791a7767c4c2b59efb)
(br 70
(k 6 8 0x13309b87b1467947a59479b92529c9987c4c5391542d6b4c89127c2dcae66ef067a53252b91722ca76283b9cc8b4cb5c99a2a2a49322d9efb)
(k 7 13 0x13a7b8a962ef4bc499234bd16cf09d42e4a7d90b539250baa7454228ad51cf63ee5ecfa488999677a7c8b2266b93a35e17253ec67a8e2170f92a9cae24450d9f2b08f4fccf3da16ad22645d9677a7c65bce661663b974451163ba9c97a6d8a27c9b0a7448a7958f34d9c4448fb29e56851f76111332cd7a49133eccb99ab56279))))
(br 101
(br 88
(k 6 10 0x8b256b320ec70594e8ce19d16ef1164d883a2d3e6f09b2b62e2b456c351621e9359849cacad6383edae932669b7791343c8ad3c4e507a3c5c8b9de2b61b334f9e48b9161fd66d3)
(k 7 10 0x45c4797f0d256ef117b8879868c29f12b4b93321f253c92f35c54c3ec6698ef24b351330d1de614eca44689d2b41f55a9f28879b1cef27d322649fa48754e422cea71097a249325e8b28ab553150ada57413387798f2d08d6ba2d3222c43d030d11a978cec74d84bc8d59c3c5998e46bcc45b5d3ac51473ce1a9592b152115670f0bf86bce8209987bbc205124da57174690f4ad171153abbe5ef7))
(br 73
(br 119
(k 7 9 0x5152328b130b1a2caca2830a6cb199a7c96b5c2c58a8589b0ea537bc3c455333d8f74cd3e29e978584fcccc5468328453ca449f226918f78b99c1f6453cb5d63392268b90b3ec8ba7ec546a5207145a2e4cd5e2b2f)
(br 134
(k 7 11 0x4ae7e910ef0f35c99a7c288f74f88b3dc428d714c8a3e9e47da66d3588559a73f2b64ba7d4f85ce444dae16669d6d138789b08a28ab43bb5eca2b50f35cf635e16296879dc9b25d3f2509f6b8c54a50b9f99e4adee26c4b9a72b99889a04772ccb127e1ef3)
(k 7 12 0x129292a72be4bccc97cd497a669289f33d0f4fd4ea9055cfeca49494cbe92b319e4cd259f89797b1c3da5e315352a51a4be16314cf338c542c7f2172f0eecf488ab5690b2be4bccd3f17256599152c440a647ba2a9c963498bbec9a99e42cc506991672b1408a4a9d35293174f853cad1722a87cd494a1e55d2566d7)))
(br 59
(br 164
(k 7 12 0x2563bd4e948ef8ac1c9f9de67c4c4fcef33e2619ea3c4cd33ce1e1345d0ab26d8a811990d3bc87b144fe268b90d87b3c779af1522d04454a7838d3878ef1df47137b5a8ecf89867aacd38b9ec8b93a26652204998aa7c879458998a0a955c4d9f2f)
(k 7 13 0x226ef14f0d11777895b04d32761b330f34ce1acf09f8b88d27d3a6782c6accfe0f1722e99bbe1620f0b4ac678146559d67f0b8398b1719e27ca385bbd025047b27c1be2e9d0ae3db142b666cf1474fe0e566721df131e53fa1c2e1b2d092aa6528590f4566a95859ac7150f22ae7f0b4ce2e4ac85cd48598b176b8539330f20f331563ccd737a1ec520e96a7e9cc2e1a0c587d0c8bccddf3b))
(br 66
(br 119
(k 6 10 0x3ca6c3794f0724655e26bf0a326460a9cea41c6758ce444e7e42e5a33ca7608539ccb37ba44998a71335899e972fe262cacf4a48bbde472b0b3588b37b92d85c3c598a767a16d7)
(k 7 11 0x1374112e4db3c519364cc2c4ad397dac4838ea3edee4acad10d99a6d9e2b451c1d631726685869bdccf7d858ccd0b8390733dae095bce82f70b29e69b40b3c9f99e35d7f0b20e23de623ca2d5e72b186a2c20f0d58a1620e99c367621e959e67dbdc7bcbc3190f35cde3290f0cb2f35cfb95873194631ae6f83ac692b31664d90b11eb1136cf898b1166f7226cf7d812f7158ccd0b16679bde0ec7))
(k 6 9 0x10f2666b87da050f59cac91a0ec710250cb3879338583ed036513f3391bbc8786ba57652b8cf3d859a66f74f88b31c39a7cef8592b21ead1f61f56669ce5630d))))))
(br 103
(br 121
(k 7 10 0x49942a91424fe92c713f548499073f63c944584fa2e06d721e14249cfe26958a2c8c2475740d172ba790b13f0f08334d2626cc550cfc106d79fc0e4a24c8f09351e4a91a6c54855d36814294281afc26c97a38d349cae670d)
(br 96
(k 7 11 0x2662ba6d030d1174d87b53bbc6b9135486bb162e136810f620d3e15a9b1067b1369f40d5e1a932268b87b235de27d522721076bab9ec9f86a848b89caae4cd174fa05de1dc9f126559572caa39ec9ca870b4d830a6d3e8186cb42a54e5592f2a5262af3345d3e1172324c4f923479165914f350fb45926a93a8932ac9f117350fb3a93ea94688f2a4899f6ab0d745a2e28f431df5799a7d0303)
(br 86
(k 7 11 0x9f4952f9ac4c2a49b4d6265d286699ae4d44fd0c8bb4e26812ae3ed132c58e1a68f07934e1a34df69b40a1469a160614d9630d4f87b1d4b163885b1c859a7171a62870b4f8a1985370d0c74dbed032d1a634c698f6818684ec4c9ca5e4ceaefb5489b13654c4cd74fa4c13a9f9a841a667b27e4e35e1620cfb9790b1067b2ac53aa46b91335c83a3a7c11471899f66ba068703)
(k 6 10 0x434a931d031ae930d78ba067b13654903489429f18e4f9528d11749e268698a9c8ab2847f22e8d1ee63a2e9b5d93348d032fd4306793c4d3e2849f18b1740dae81))))
(br 85
(br 107
(k 6 11 0x1ee62a163dcc542c85ab52641c7b98a85d3cbf4590b4f893aeca988169bdc83a1ec51e683893a7c2cef0d0ca42cbb06f4c946c53b93534c97c2d5a0eec50de4fc2e0f1713f49a922c60eb3)
(br 131
(k 7 10 0x177294550b142a90f351eca24ef7a988b58822d0a56542bf8583cd765b1475665a175430b4fc3427e8e1fcc511a60a9cee3dc46a16a726aa390b51d0f37ac50a2c41c54758a4e46a16a750acc5891e08d174fe47acd4e1dd76304bb2853f17)
(k 7 12 0x1a6ad2668598ac1050c2e269f049bcd66182a78184f963471e64dca61b0f1665488598a56ce40c547ace2e2ce8e4fa1725166f386bdc42cf75489aaeca73ee061832909f93aec0c32d92a7279830c964f0b1822b30b9290b79bde1abf)))
(br 88
(br 101
(k 7 10 0x2be7f3ce1a8bbdc2ed0f498919238ba6c8bcad1e43d2345cdeef22e1128f28cb087944869c5e5640a4dde0df1759b5c4788b23cf623de63794f25eafa4641cad26c709b879ae4adde41c0f74791a2aefa7893c1c48e4e83bbe6615a43d26535394ce46791de4d9be2e9f)
(br 131
(k 6 10 0x176ef1173184354e6bd1c6bc2cdeb326ac72161e697999f61665da5c4bb4e2e8118e2cdae27c1fcc63793eb3166d7a38429e427e667d8c72ecd78bce502a1)
(k 7 12 0x4b9428189749bbc77b4c34d264fb5c77891b5cef95b1c8681bd6669ce62e28503042a5d327da2ebb28e22aa3ce526d377851dde9327c69c5c4f9f68bcbdaea3049a9da644cfb63824da7171473da16c727daead0b37b895b144793f136389327daef3)))
(k 7 11 0x1eecb35c4d87b9de16bf1152ba16216bf6bc0c5f9265da2a26a4b8de9d9383ba0665cd51a4fd0713549b5cbf85847a5e8321a6f085b5ca4cbd16a162b1c9a8d781935659075d89aa4ecb31c92a4ed74992731d07056a4d16d78a85dc1e6617650c1c4994249e06d7858a4c942ee1641cbf204599765d509270d21a15a9392b5dee9f))))))
(br 148
(br 134
(br 96
(br 103
(k 7 11 0x559368104ea7c8141849a6c498f67709b408ef2ae9b3baec1dd261dd36f3286798ef1429b102bf13677a6a77aba7e6661093549021370f4ccee6f1422fc9b20c6b97e694e88342a2c10a694586299c34a0cee1e46913526eaea19753ea7)
(k 7 10 0x136bf20e5489941ca1bdd3629ed785a7c1dd4e18a7729dfe26d4f7b8629768f0832446959a9c538815da7e0e2ec7f0eea724e538635da16855faac09f53a4cf224c5590a8b0aa429bd02134499541bc55a0a16854c87705fa0477a0a164fa6441c3c8de89598571ecee1e47740c934fa9cbab7))
(br 88
(k 7 11 0x32c6996ef325a34cb75383faac779a6ff1bcadade67071e68389b3cc4f9ff0730a6435cc534de65b824d4ed335c629a6f31261050ab7a7865af427cb7659d53618a69a4c6b99f35196ff14e4b9a6b79595b19669aae3fec6adccc5ed3e0f39)
(br 160
(br 91
(k 7 11 0xd707996d0c4993f43cc53c8fb251263a84b4d353916934489712e933ece495a1e6b9e615672991e650cf342d3221ef71673f92885bdc87a2685cb495a6f5d9ca049687724c7ba15e61443de9634e1e215031a6939f9764a25a26b167291)
(k 6 10 0x6b97eab3fc35cf71ee7f9dc9b2167bafd563fc8167c9443c87bbd26cb0ab7b8d36b885b1cd72fc6b89b34deeab0d21368540b3ed635c2a556bf10acfa38cb2accf132c534dfef3))
(br 80
(k 6 9 0x65a7d0b10b5f9ee27d0b83aaccf13e0bf25cba7b6787b20e7ba7c3db3d3633d8a13ef713ec7272bf07b9cb3e16f3)
(br 72
(k 7 11 0xa303d9336b15753ee26bcd617070f726c859eebf9284d666a1a7c852a6bd17a42c2e0eab1031ae93558d72a44fd3350dee9b20e7bc2d3ef31e627f8192937274f60eaa712e1754eb32753e2af332af250ab1bcd33de734f1de9295555e6621539a7dc616b7)
(k 7 10 0x32cf308b5b8b721e5daae0e42cb7136cf79a141167b558cf18aaba98f328c22e9eb7858b522d2d266cb4fce44d89b24cc542d561ae499ed0b5b8ab272879169b67887a0e9b42c49add3e50cabc2def25))))))
(br 119
(br 91
(k 7 11 0x2153913f330ce879ae4f8c51af0b4cd844cc42ace0ea193357575216aa10a7b2664ca7c96cbe922344e9262350b62a641753e46a16a7b0a4481a922ce1e264854e4a78a7b0ace261d50f2869f35c81aa44f955489aebd85d043c9329c8539e4998182733791a2c9d658912273941c91cac41d670f42ac49a90213b133b88f14f430a79ad5453acd0a25e62a4685a2c9910ba1a9e06c1)
(k 7 11 0x9f284bf34cd7093a089d34d3242d4ea30a73d946698a727d6707043cd330a4e825d4f72749ca4c7ba6542cb17a53d2b639ae698bb35cd312b5097a1be7e24cbd69ce546081b0899a4a844caf42ee167fa160e27c95a4c69bfc4e87d265270f2724e44e9a699b0c8d96b11234f8de0cf234589aa1691a7d4ecf))
(br 131
(br 94
(k 7 10 0x17e5bd0c4b87bc94673facc4cb5c6b85bbdcfa53cb335c598b33f859addee7db08b7286599356bc2eda10b3f93e2745d5bacc7b90b2dd3ad792a44539322748aa161850b4c9fc1ec9f3f91a85a9ec242e4aa10c735ca73d81ee6b4f9c89731c1bd66a742850b1cd335d32b1)
(br 88
(k 5 6 0x1ae65cd4b89619a8698635ba1692b31fe5b8c5215025848532e6a19659ade92c7)
(k 7 11 0x10b31462a849aa9242ca4bdcbb409822ccc1658ae974bb50a7c5e42da3d435d8d74888f608a154847b1429d0a9114ea118a495614d54ec159aac216b34286293ecb928f312b97a1642de66bacc1fcee65a7ec221463967250b3ae8b39ad845856663cb4a19ae1ee2b93e7d22c4fa9d67494883bcd424b3baea6ab32a582b7)))
(br 137
(br 94
(k 7 11 0xc72fc4b93653b3c6388593a50cbd7e21649cbdae9909d216a75fa8c878285330f0fac74f8b0a4c51e829f07f49a65aecb1612653e13e4ed8437a65ae43cd7408cf1dcbf2cc4cb5c599f4679666b8bf19ed72ccfb61059c6cfa1853945a661dd335548adc27d2b40d6e122b7678d332c5fadd2f6b86794e599af3506f1e461b19664eadc67b4e1f25)
(br 99
(k 7 10 0x42d490c59793f1b24e62b2c53c7737849c9d1e5f85764e8f58885cbd274fbcc2453549d1e18a2bac541a845498b4979b3c6586b95936264ee26b555852525e4f963493c835a1440b2d2e0b1a7b2c679dcdeb7)
(br 129
(k 6 10 0xd724a60853b057eab12529d82cf21e5f8bfa181848ba4a145fa665e26a29d53556085f95d97a2c5587f5fa6467a1ea7b0813b6ba594997c3e4ab7)
(k 7 10 0x33cd71ae2930f35d2613b2f35d96b7049ade1e46cc12de4e4b5276b8b1304589832724ad765cd45f95608f95a4c43e4aa0b2d6e16e24af3244bb49284c167aa453956798f36b8cb08b9784ba04b125eafa2d972b0a72e892c3c49cbd0221e8558d256eb3))))
(k 7 12 0x31c63a7c7f893878ff7baf48786195a0643c9f05387acc87b149590f59bdd02b71394bd264d53e26a69a4c91a7c1fe4627e3669a657a3059e26446cd46399ec534de611546d3e5ed844f97b3922c8197aa7206282d35ea656e2dc9f8cf8dcd50b0cb5256eb312662a16c727e13a479833f6784fcfc3bc3c1dc8b4eafd6f0313aa18bf6995340e1634d9627499132810534ad266793a915baf64ad7)))))
(br 103
(k 6 9 0x2849f10b968a754a2f1310224ca12058a22e959d4a154bec42cc5968c550bbc45d36968a726d0a24c9f20469069a9c9f348a72ecb5120a93489b40a4c378f3498932ea858b0d)
(k 7 9 0x216bf22642e0e2261a9f117538f77da0e1772742e1a3dca762aac549664f8857788986844bbc4293244c36162cc4c94eef25634d12435f6937b8b3132ef22e204998693329ca3779dc9a8ab408fb5984085d3cd050b86a4d8ab7))))))
(br 96
(br 98
(br 148
(br 119
(k 7 9 0x32cbf29c53aec1fea7598a78189908791a2d96b1132468a34ccee0f28d1762264a6f1123ca2c234bb4788d15cee9913222c773ca9e06b714a22d461465b8a36bc94a3a566ba2e0628c4186f339ae8b5081e5062c46948c0c1a5161a50635c833da854ecf)
(br 134
(br 103
(k 6 8 0x87d5d030eea135c498f3508d78189bc3cee6f12bada4a51d2741850bce6e0d2a3295ae8b03ba74d21ae8b1dcf25492b0ee4599c959163ba0d42a7)
(br 91
(k 6 9 0xb322c49d36599162cd4e1369955a4c5f8790f2449be4a23c93a6d320ded72fd16244489b43c97e8b53c0c3c916124529e48937840e1e6b95b4dde6571372e88396d3726c753214a7905d8ea654e77)
(k 7 11 0x35c5483fd47373bafc3b94f459371373ba657e1030f6339de4abf32c32ceea77fa942cccb7f8b319707166ff538a76bac42cc8e9768f7f81a4993bc3c27566264ee50c1d4e15236a843b88b81a041dc9a2849b906799dcba990ce879067990724ea3a0ca7b08b08de670eef3509a57eab)))
(k 6 10 0x156509970717e678a765aa4197075389694f075592529d135bacc25e29e1e4cd1d4bd7eb714ecf8984ad3744d6e79a642c4cf36a9c136811de1e1b57e106508a12757f3f67c95af03)))
(br 156
(br 85
(k 7 11 0x5b94f3f2cc5096e1372d2a59f17152143272dccf90849adca71422a526cf8bbec3b952494a759869c5e5a50c1c26c8b23d0229c8f33cf219e8b19eada3cd210b26adcbf4c83badc45932a70993b8d28f05295b2529cd220ca74cafe762b70f0eeb710234b3d2608b2e8b5a8e8b348774cafc3c85f94e41a2cba34b3d430d)
(br 103
(k 6 8 0x23c0f24d4da04294f2116a534826a6ca540c340de8f4354653bbc408fb548a906f549a4569528186a4c3d8832fc9b3788b52822e6f34c3437bbd1ea1)
(k 7 11 0x458d71373bafd330d0ef5992b3bc5291737c354e06f53ace5a11eb335d2611747bdc59a1a46d0d12637a3e2ea70938bb5c43546267232571747bbd96b10993ec8b8687dac48d59847a65de267171f653accef0795283797f3b4cc34ee13740c5c7dacc23c8b9f687a6e7742d3211e4d58c3526b7)))
(br 144
(br 84
(k 6 8 0x2fccb032a3e0612b77a3c32a9d96b120e285035faacac8a229c9b94efb4988b49445bbc8bbec47a9e06cf)
(k 7 10 0x3fc2ec8f65bbcbf08f6586d49b5c3791a3286f3eca39d8ef17e46c94868bb9bbee062cd26b708122d2624c3a9dc3aa2c5694251bbe5a116ef15a46c945bbee06cf1962fd5624c4dc0d6e02cc357eab1414761a14f1d2352f81adcee28ebf35c2c87724c4797e97c0e6eb7458509ecb111e18d3b3b88923c9791a7781addde99))
(br 84
(k 5 7 0x2fc498a723d96b10a1838a1217035faac9ba5653a26434ab508bf22f133bc3aa9e06cf)
(k 7 11 0x126b311e53b2c8191740cef29e6e86adc2b50286b3c4092d24d6629ccf81a1aab093599ae45d9643481678bf21a6f28c86a4c9ba1a8b88d92c0d6e89156778b108f4592f3badcab818378777784d9bc4dafe06b707783a06ab408cb0775fbcc83881a04308ba775faac5a49a22cab4984ad1e4d9e44d9bc174debf818f30f326d0440ed31d3bade1a99)))))
(br 134
(br 148
(br 80
(br 119
(k 7 10 0x2ec4f9fe20c9f379961329994a4ccde9f266ff5daf43783da6ca74184dccc45a95234f83b97e4dccc49c77999bd76cf067c9cf729c87a468732832ce44e57b6b21f231769cbfd1227d392ec7b9065ddac5da6ea53fcee22441a9c87dac5da942865b539375dbfe0ec3)
(k 7 11 0x1bcfeff1267fa16a71ee3fc93a174f0889a4fe85c1d4eab0933fc83c2ca953b0c93a0e224936194317a889fe51cff2ac1d4e9f0873cdee1fca77f8a76192714e93bfc152c353c1d3ecb0f73789b42d321dc9f5285488b34a7426e6f349327f132bb09f85a9d560775d93f330ee5493f2509f2166792a6e8b09f54a9d9ebf))
(br 68
(br 95
(k 6 9 0x6f146991521e62eccd3e2a4de27d1634c3b9434fcb5031de2d691d5da66953b3c3b9032e885975162168b1dd035382e8db0321532b7)
(br 107
(k 6 8 0x2c4b327c4de06b709320e9f5e99e1bcd35ba2c4f97640d6e1764faf5069909310703678819b56216e6510632d5d7aa7)
(br 89
(k 7 10 0xff41cef3786d19487a0e6f3fc9353ac44583393e5d5382ea9da61deb149c7713f2d40cdeb70655b9162dc7796e4960e9f3785d04fa165d77a0c839fe27c4fbfdde5b9bc778a3bbd3e4e61627dfe27d6e6553af44989313b43c9f779a44e49f77af4dec3)
(k 6 9 0x1a6bd0831bd7acf12340cdeb70ee818f20d28315740cba9f6789d9a58634c43d8669cec87c0d620ca4d90761a7c61c3c37aec4e491d1d9e53d0761a0d7aa7))))
(br 83
(k 7 15 0x214a52c4428fe85885295a66905ba7d6235c698d365a7d4a792a443ccf09f42adcf2548d72143bd072dd3e792a57a27c4f96eb310e5ba22d705ba7cf2a958cc433c4fb0d3b42d6b378ab33e8e3be463bdfe5b86f19f4748cb74e877cecbd32d4a166b12ac4ed0377b0cb7488cf0ee27d0ab71233fcb74faf43bdfe1af0327c2bacd6eb102da7e5a3b8871de835e89f65a94f361)
(br 101
(k 5 8 0x9d08722d3a3bd76a524a41e6641d331bd769f11e4d93e27e66b1087779ee41cf73bd3ac3)
(k 7 10 0x4faec4f9255db3c40cdeb710b5b8bb152b11074f96e9d378b7458912a4b12227f96e9d61acc2cc5ea6ca61629109f41936a51665e8b73ba74de2945e96e9d08352b3d16d70de13e6113e4e976859bd4a1027f14b0b0833f9a47b93aa955837bdc1dc9f379169d5b8ab27c348ee4f9169d0c21a4dea51e64faa59ebf)))))
(br 156
(br 88
(br 101
(k 6 9 0x990cb170568cad34f89f8390749c37c5ddf330a73890f27c8bbbd360ef4594e79568fb1366f0de9f10e2a53ea732d1c10669cacad499174d88b9951ef7)
(br 107
(k 6 10 0x26c650bd2cc9f8da244d84dc2c93299a609b49cdc4dbbcdf1716e26d9e20d2677bec24c8315785b4d3e0b73c99451cca1965a8959837a2488926795ea9c24cde2150699)
(br 89
(k 7 10 0x831e406783ced4e53d2b49a144993641d4ebd1a61de8f7d89323d863bcfb22cf2ad11e4f92226c5ba3c77a7c5bbec27dfe5ba22a73c95265216269474290b51cca2dc831fe1fefb5bd6c24cde2d85b11e399bd0a2dd473fccaa71f69394f8bbbe763bc45dde9f0f2134de1bcff32a9d7a89)
(k 6 8 0x4d9a6cf2224991132aa44594e6187f9ee8f29c4db3df6ad0cf34d4e45cbb30c1bd860ca6f69a9e7633c205a71710661a9d7aef))))
(br 68
(br 94
(k 7 11 0x20d3337aec338e632b0c27d765b99e9b073a18cf89827c7b2d8debb99889b3d06174832a2ad976999bd86a713e3be160bac37b8932dc20ddf333fc1fe666f09fa396e7f933379954eb30de4c8f733d3e227472dc85a4c6f20d4ed7)
(k 7 12 0x17e990bf2cc9b26669885ced66a717e99428d73ec6bb4d26b70b33be1613e832cc499f66990743cfb37a9c20cb32eca72e96e0d2a737bbe762ec1bcff93bdc53c2c7ba1642c7bceed67fbbd42c310b146ef348ef17e6ba2d170f6fb29c4f88b519471bc93539a441a06ae07793e3513e85569a47d851cdd164f8570b69f5398630ca7859765acf))
(br 168
(br 103
(k 5 7 0x17ea51c43c91320ca788926ad0fe2b5524d86f3fc8f778479b57ea1)
(br 93
(k 6 9 0x106a116e4f98635d7a9114a2fd564fa045b9fe2845b956538b8a1378ab2f54e2ddf6791ae17aef4d89f6591132d7e27cbf3bd4299)
(br 123
(k 7 12 0xbf19619641a657ea5166bd0de9f2dc2cd2241888a84ad43b0c6b97e77861a0e22166ab5081364548942b335d7a264c3659fc6181bd224c94ac33b8ab1dec350859aac99927ada869f15a2a542c38899621c995ea9c598a56b8a56583f9feb332d420ba34b0d5a93)
(k 6 10 0xbf35c6b9de294995fcb426daebd13e132ab5fa842b5ae930ef1df17ab8bd32d113f8adcec5f8a159c44cb0ca4daf64e1e4ad30ca5186569320d29f52cb46b95a9317ea108377af616a7))))
(k 6 10 0x26c9f29c538bb17ecf19f0b29d6e55867a053e850f733cae29c53bdcf61a6a74f8bf266a733c14e9f7b8bf67b4cd22fe16a524e5b9de13f273bd761072716eef7b841b5c96afe1699))))
(br 136
(k 7 11 0x5e455ab45913e6b96613f2b41d4e4d8ab56aec4f99627d4e2449f59853aac9f56bdcbc8b226ca76b89b27c4fa9d5acf13613f073fc41bdd961e6f720dae2dca71273d89b4faec4cd3ef75f942991622fcb398867cac27d624ad4e7bb2c27d3abf2c84f9e6f713e79b3d423dc539517bb0c45c9d546265464a53b3d5aa9)
(br 144
(br 84
(k 6 10 0x65c1c59bfc494f381996bf13eef20e13f035b97aa709340d66206655385906fa3c1c5399596b117e83903285df0b0f35097a3bc999e63bca7a1afe06cf)
(br 76
(k 7 10 0x558779656ebf0bf4f9073f8bf4d8bf2256e2dcc377a9c7788926c836b996b11ae5f8cb35cbf3f92327cf34d8d75b8891125fcec7f96f4777aec2ed4e29d0650829e8f07112b73cd7e14e5da2452976832fdaf0b)
(k 7 12 0x2eca706f2fe0640c9340adc7790b5984f8ef2d40c3bd07999a54ec309290634afcd7077a1bbc4f8d33b8d3246a3bbcd2a7968a308377ab499a86a781b3c41d3e42d6e679ae3ed430a3a0c6f99c1d4ebd09f2ec49c2d6e61899a6ea3cb5036783bd4e85b0c3ecc356877cb50353b3cd206d539f6d73bcf31a627cdf0758885adccf20e9f05dbfdf642e0ea735d7b79)))
(br 76
(k 7 10 0x2ec5b87dadcde55a9c2ecb14d89b538f32c506d717630dee09f4daecb137b2c2ad0a2acb732dee2ad4e106853cd7629c7ba8e7709f99a16b71064ccee65bcd3abf17a5b8ef039bbd766f5383690ab1206b73cc42de6836b881aec85add7e8921624dee2fc91a7c61bbd76a1)
(br 84
(k 6 9 0xcb6199f0f2b4618895b8bf3dde7411965399ebd17e5b8ef2fe162ac9332dee1e6bf206ad67a0481843c9f819954e24d6623c9f14e4f9b596b1)
(br 68
(br 88
(k 5 9 0x22d4ecf2cc29d7a27d0aef0b713c9f1b54e09336addf6d73cc1bd4e1bd3e27ca398637a9d7b07)
(k 7 12 0x4cc2fe667d91d27d0b53877cccf7a0adc5194e508a73b8a74593322caba9d3ecf15a538a17790742cf759b0c9986b9f62ecee6f2fd6e13ebf1e6ad1ae9309f5f95b0367a0416e6789f2dd769b7790b2dc37a7d662dcbb06f20d9e9b079a2d9e9f6b841891a0dde50d2b51c95cfdf6cf0ef41c2c8b99e27c37aeddf330b320e1699c1c878ef2deae83de54ebd))
(k 5 7 0x2ec7b9662b54eab0bb4d96653adc3bd365384d93e8156b3c6596641c391c4651354ebd))))))))
(br 86
(br 156
(k 7 12 0x29c53b3c27d6261b2c538d31a71713ea7588b11625dc5c2aa59485a64fa9d562cc9f0831fe8953aa58707069cc62e67b5c5d80ff5159bdd566184794f171263fcf747acd62092b4d26a967bec538b0a3c69bfe76204ff6593709a9a576215628f3fd8649423cff1f681b0cb4918c37fa859eef)
(br 84
(k 5 8 0xcb088a9e0e77a162741fdf665cc5eec308f88903778889028f1029b04ed464a11f2569a4df6cf)
(k 7 11 0x20e9f0f761acc2eca7216c3838cf7dc841429d6192d67bbc2ad767b83dca783aac1d60ec314e29cb327e0e27d9615b32e2e816bac4408816bb3e62791076189f6788f5890b4cc27da6b11ae7db3d0235c7d9de3bcd729da6b10479fea142cd38390b495dec304187f9a542c3103594d258902fb1477f9032577b3e4289)))
(br 80
(br 152
(br 94
(k 7 10 0x87a754ecb24a27d4e4e84a64e85a9d57070a94eb3c5d8a714ec333c618debb9482472961a9c1be2ebb398678cf61d64a91762ecde1ed4e21e839bd87294ebbc4d94e5d9596784db3cbb085acd0e54d0b3bcf6a79484d9df1708ba24de4ccbc29d124cc2c819237790385ca4e60a7acb3d0b24a42cef21d4e37ca53ad7)
(k 6 9 0xbf35c3ddf62cc53aa60e42c91bdc23eb2bb2b254a741776b37a472977b0c8182a53a42d4eb38384ca9cf77daac81952485032a5f645c94c0d216b8a913a94975decf))
(br 146
(br 148
(k 7 12 0x33c1875142d670715241c49bdc81bfd7acb2062ec93072cf53c919fc52e574309d2ec7f9186148d3e2a2614999e9b2070b5eb5c2725d9bd2329419d3a53976451123dc7741d76294ff539b448cff4faa5862353320c248d213e5dcceba450a5478927f9b491aa59e08921cca4b04fbdd8610e65539372319e5d88753986a5091ce6c2ff1866786526dae48c21ccac3878b30655393ac3839bd7aef)
(br 156
(k 7 11 0x3fc55859987077fc9cef16615165bfcd75e8a8b0c1135161bfddebb0ab598fb30d5224e7fb2cd75e8c377bdc5f8736b8c3778a72fd570b1512a5f627dae48c3185f9126d518770aa08b28c8fb29a4da8961bfddecf)
(k 7 12 0x2ac2cbfc17a4fc1c6b97ebba98659b4839642ed9683af5ff5909f7f89f7b99ea9027e4ea7838ab27d7e778559fe7f50c6593f27186ef046d64ff778ff5ea245e93e3fdde995d85dafcef35e1635c7f93aef030e6f5909b9a58699bfdde8909f77aa59f21)))
(br 119
(k 7 11 0x30c7f986bb22e9191748d86f7246257177fb3c5d8ff0a3839529d20e23ceebb619392a44e9530367c845d8b32744c8debb2467fa9d7a2068b256a7116538654f97641ccc4588327d4f2344d9e53c7719e4854f2b0a73786f2caa710abb90c1d8729)
(k 7 12 0x5ebdc8197a54b3c112bd40ca967c84a1abe4c94f290ab5397e6b99e0cf81afc818932643fa9d7ad794c4c30c3fa7c93af4a953827ea3175d853af4c37b8d732c4f95149d5661a9c4f986bb9085d94e9f2a422cb35593e5d9966183faac54b0d4f2118627d966b8558ab4f9fca953af65307))))
(br 146
(br 68
(br 101
(k 6 9 0x176ef166f71760d659bfcef0df0794a7c3dd0f3786f2a5fea71351234fbfc29e6b0f3be521feb33bdeec3)
(k 7 11 0x1a6cf037d0d9e7faf4468859a58642c4093b3113e7fce45b93642cb7538c31bd3f295e87baddf6b309f42897ca6064b45b9f70367afc4283fd3e5dccd0b176a191e59ca6063fd291a44e5293fcd2b3618349032d1462053e53c0d9e08314c6f989f6cf0bb9b86b94adc379472ec85a4661c3c3c8cb43949fea726e2dc999bd3a4dcff9c87f8de9f0f2a794acd7aef))
(k 6 9 0x3bcd748433df65f8cf14aa718698a75de33daf590c21865bacc87906ef0cf81afd3aa90bd5997e6b9263bcb31666baf5ee30cab294bd538d73bc6baf59f39))
(br 101
(k 7 11 0x26620677a053594a7c5d821d3abb6b8d73bd172528b90799a753e43c9f117399bd4ebd24649859a068bb5cef3783ecdf173dc5e9661be2ed7398fb1364f9bd023bcfb48c49a469ac5c2a4818ba3448d17779bd1eb111e779353be523bdeec3)
(br 107
(br 94
(k 7 10 0xbb33c4cac450d9e20e16a71322ed0b106cf09a45d0b77d4d36812163ed1767932599173ec995890b286cf16e50d9e4e6166553cdc0ca9f458571cd3212344eae7312743e069f8b7ab9954f2908baa66f268ca20cd3117ac9946fa388d09a539766f14e83678a745c6989f41a661640c5d1a63793453996529d)
(k 7 11 0x10b81a645bd378187b2347740dde26a9313509a6f2fd3253c0e5245cef1664fa4c49e529bc0e16b72424b5de29d3e408812dc9f28ca781b3c599022cc9f4289f0deb3498991f637d4c379f64ccdc53ca606b1))
(br 119
(k 7 11 0x26ac32c48b8bf89adc5997e2fc378b17dacc775b894a9c7761cec2eca3c1e424089d10290aec264b240c2d6e4844da059f2d0a39bd665f93317685d84859773710f379321e54e55e67295b8a327c2e962a7679870313e859763ec27cca698df176789bcccfb0bb7d99499a466f5b82ee2e6f2dc6196e9d27d6619443cde4194755ce621e8721f0b28e12e1eb332ca42ed0f378fb32a754ebd)
(k 7 10 0xcf16f2d14e9999f031620dea75b98614eb72c4858b12dd4ec39684598637a749f06f4e861c9cb716ea3c2ccaa75e853add7f071333dd6e2cca940c7bb0c40cca47ac48ba0e45e7ebd539035f8a92428183ac0d522a4b723b435ea9d9efb)))))))))
(br 136
(br 134
(br 88
(br 107
(br 148
(k 7 10 0x29e3fa0c6595641a6c9fa9e34e5627d034ac9fa9f234da9c27cb3939a61e56e9593f1e536246b7a79944ae9e1074f9384fa0c95a9c48d074f3f84f9662ce9e795b84fa0cab09fc8d4ea79642dc930fcb3a79e5367d)
(br 76
(k 6 11 0x15641cfc20c6f2acfa25d5a25c27e0e8315a793f8bd25656b1ce213e791bd6e10637af446cde5590632c4d3ca7d37471e60834fa6e3627e4ef7)
(k 7 13 0x539649fc5c3ccc4136a79f8438e33fa8820c7d9e67e9ba3c8c9da7f21027cfb071f6ad23624e2e7120e1bc798b9fc3795f3cadc1c43d94638a0ca7a795b2722e1664e4fc9f8d865c5d1b14f273ca6e8e45d274ac4b8f2ad11b45cb23ccf29b678fb1371b09f53c9def39)))
(br 101
(k 7 14 0x28e919fc9189595b3329ebe5a9a64acbb47adc0f2ad194a589b2b52bafa46b734e661e4d353a7c26e8e4acbb478ad0adcacad3cadca91331275b3ca6c9cb4d3f17069adcfe45c2a74b3c8b72ccde1533b3cd07334fc1c4da0e26d079c84993683ce42dcf2ad3ccfe45c9b2ecf347bdc272f751e5a4b62e19507948bb15b474e64e4b5211fca915da38a9a5ca656ff)
(br 89
(br 84
(k 5 8 0xb6b723c5386987f4fe92915b91e651ee10f07a38a3c1d069588b3dde671)
(br 148
(k 6 8 0x53c53994c70b79987f23cb73ce9ef725630ca7329a614e655bbfc9095130e7e1fcd323cb79983e9fd061a4b734d4f07)
(k 7 14 0x22ef7484a789f2460e1ee8bd444fb4d5b330f751d318ba362dc5326c489762dd3f0716e8b9fe11e4fc5ea2ad999e457cafadca893eafc5d071162dc8395a713c9a6ff998c715a4f8a4d7d6e53c5c3cce21c55aff07f4183ed171e4f33fd7ce25e54f07a393f57d0713e349163fd8653d0c0453f986674992e4787f0ab9aa3cb746e921fd062dc389a54f4f23622ca7106c393d6def39)))
(k 7 10 0x4dce59e63a0c63a0e4daec4da0e2deafab7079c85bbfd47206cf95a9c0ff516385b9a6ff0fe1fce253bdc5baa2c71062275163b3e7214e27d07510419fc2c956a756ea33903cadc4b95751998b729da651c2c9365bafa1a5a73390d260ead))))
(br 84
(br 103
(k 7 10 0x26c1a54f2b13649899a5c546672544c98a06a73d853b1cd226a9361ab41ee8e1ec3d986599592b10e4fd4f3344ca32268f4f88f21c4e9493e8a4cfc618f73350c951379830a047516c8d8a3d26a28712e478ee4951329ce624e8761a755abf)
(br 123
(k 6 9 0x27253b0c23d566187551d6e30d1b79acc5b8c3419074cde6cb1e632cb71960cb332864af34eafc5f93e495331967b27d6e1251e7319fd945f8879f8bf3fd449888b1fe4a9aa7586ad)
(br 83
(k 6 8 0x1ec3d93b2b13a17f51275969f0ca4e8ad1d4ae13aad0fe5f9d4f6242750a29d4fadc2b6a221c831fd2b4e85fd445f9069d4ae7ec30f632d3e0b27b0b29f5b84fe0e7fcad8729)
(k 7 11 0xa11fecb12b7f8f330c9f8383ba56ff41d962dc53cb29f196c30594c96e1f4594fd1c53cc32c942f35f834c7fbed135b88361ab42b5861273feca61ab56eb30ad5ba0e47844d5b1741d3ecb156418594f9965b82cadcc3958511648387f21c8393b0d5a14325262cb79afe669d))))
(br 76
(br 123
(k 7 10 0x18ef330c61adc26d565b83fab586fb1e647879adcad3f92718677106ad7fb2c4993e26d272a6715587f26c4dc6de6d708da6de6618799ac635b8611fcb70f35bc6c4d88b5b89b308ad20ea7bccff3326618ea661c9ef218c50cc6ff2ac4fadcc312520e762dc4fa6c7f99a36f32d8632a693aac31a7c4fadcc30fe5bbcd3abf)
(br 93
(k 7 9 0x83a9c9b0b78b87b30e0e1846349cb77fab45b83cadd3e1369f8b8f304dccde69f8389f2a27f2a64fc9cb77fb2c3f93649d5627f415bb5c3d854e4e7b559e63cc7fd049aa4e7b639331132c9435124e6326d3ebf)
(k 7 11 0xb735c49c559fd8e2acfb5b84faf44fab4166567995a25d3eb76592b3cd0313e61c9c559e6619fc4f986b713e79979568c30bd31a7cad938ab30c5460ef33f89f13e619641dccb1d6d2ad5bccd7e9d04da7d7a10626d3ebd2725693eab63841cacad41d8613e9d156619fc27d569b5f92b2b45f95b4130c2757e9f5b83c87f50a7c559862ad3627d6ebf09b5e89f5bb5e52a7)))
(br 148
(k 6 7 0x27c7f98641d3ecb0cf4f976bf09f5e841d969f5983daf4ab08b3db3d7e7f1ee5f87997ef74f99e9b)
(k 7 13 0x4ac9f0f620eab30ce211e3daac65a7cff390f631cbf559869d083a2e9f4d9399387b30c5fa7c63a0e7f93e79a8aec1662ccbf2acd292d44fe4d883af4ab1669f30e4e26c17ef30d2ab30c9f99d46922cc4b54ec31569b17a4f8a7558cb61c9c1ed7a17e691ed564f9fe72f70f634a929c8bb3f847aecad1ed360799a6a24dd2434ce57ecf)))))
(br 80
(br 131
(br 164
(br 84
(k 5 6 0xf729c9d1ee53a7c2cdee43d3aab0c73084fd45295390f2b53ac3)
(k 7 11 0x30cb117e2ad4ebd0c39994e7b8c32ac99bfd62b31624f87bafd7a1ff3313e55a9d6618e59a945d8f359a7c4f8711e69925ead6383de5e712b566ab0cb4f92f4cc65266ad63852b1cab1567d22ead13e7999566b1a89fc25ef7065a1e5e3da757a1e6f71e6bb4f8f70f69d558a997ad710e79acc205961bd6623c736ba7c21c7f59aad629b))
(k 7 13 0x162948206a61e652b108d53b0c53aad664562e132f3053d4d564cde629d8727638ab2749398e5d9395893b331562658f1514e28b5365ca57a12961a9cf713329d869d54cc44f9764e9ee0bb7f98f3309f27e97b1d769913f63ca6a20f36585fbcd5615b3361a74a895163bdd5325))
(br 125
(k 7 12 0xb13dc272bfa4b3c67c0c5f9ee678b133daebd0bf3dc349392ecad4cb1d56206bf31d9e31d3918e9597622e90a568131daf49589fc45cc79c8b118e5ebdc5e98ebb4ca346382ad1ba4ac5ae156b311ac7132bd7b858c5cbd31d9e9b1fe5586397a61bfe2a2ac8f186832b5ee1564bc6947a444e8c36389d92ab59ea9)
(br 107
(k 7 13 0x33cb12648a8a745c715891b67894a4cbb01867e3ca7e528dac4948bd2c636cf4dd2433c8ba56949fe931322a33cb515627d8ea722a1b431e8f5f5899f179c85d94eab22abd13e559172d5025eb3c6393f31d2b53a2e16a8ba6e92b13c815a24e572763ac491bdd325153f13253a342f5325aa6c5989f33e0620cb39fc9e5331097b1ea2558bd0a492f4cd4646c77b9512ad9e24610f239f8bf81d465325)
(k 7 10 0xad99aac51d56a704fcbc2664ec755aec818a312b949ed7a14f1b27552cf05d9629f3cc0fe9f589772f638bb13eb18b89d13e979e6c70a787ca44a61e27e4e8b92f6385397e99545febb10f5457a4bd8e3fcc38bbde4acb))))
(br 86
(br 84
(k 7 12 0x1169f9a6a8c1c7fbec83b0c0b29a9febf5b9355157d1a65f906c3838fb065bcd3e61c1e6213ecb2fc838fb639feb724e7f98e4be0ec392a7431c65a7c4e98e50d3334c7f98e9fa4adc3fcf22cd314eb0e0f151176189d49dfe638c727c63adc10e694be9263b0e0e45cc707f63b0df6f708f9f9a623e362673128f494e861a2621cc322e9f9ed4e9d09f98e6629cf661b1c9f89fa6751639514ec95f6cf)
(br 76
(br 107
(k 5 8 0x4b9a69f13144e6a90aac4b956c70818194925cab63aec799a624b233cd8ef7)
(k 7 11 0x1569d2ec1e69d5f82de929d8b85b96299cc58e31c7f98ebb3de4acb16e61a2a06b7fb4c47aad622ac58adcc30b74e96253b4e2e30c5fcccb10f34e9fe7f26c9aa424ccf7a49157fadd3e1565fcccf70799fc9b0b6b7a4a3c93840cb49d8a85a8b655addef3163c1c11eb716e8116e7bc962e12597adcbf81899bfc5897663083d4d564fd61589864fc4fd8725a89fc9b1626191e7fadd8efb))
(br 164
(br 131
(k 7 11 0x2a67faccc729c3fd6663a2c38845acca73f936ab09d5b95309ccce2f452acff458b72ac25c7f99bfd66d31564e843accc73881eea8acd573329c54557173f88bacda66914e1567f9fc9b2de6613e559ff330ab0aeff99a2c47b0d663dc4ae6a5bccd8e1c49b2dc5ccd75b9cc639ae6330c3f9feb303f4e4fe7fb4e2e79)
(k 5 8 0x16e28ad34fc5cc70d3958959a655a7cc75391311b2268f5b92b4d9e44083f964794fb4e2ed7))
(k 7 11 0x8119e6bc4c638c740c6798e6b96f2b4092f14f2b9abec65a0614ed74f96635c65add8e166f731c2cc9fa38a77bc1c4f98ecb9a85b9a7172268b09f45b2cd70b332dee6b99e5b8b763bed03310fb32cb211332e0e6bd4d6615659196818b8591f665add8f39))))
(br 146
(br 84
(k 6 8 0x3fc8318e7f99f2b0b74e9ee30c798f394bdc30ce29d83acc949297b99e13eb73cd3a1fecf0c2f721e31de69d38afc41cff43e5220e99b0c94add3a2524ec3c2ce524ebcdeecb)
(k 7 11 0x4f8f75e8f71e64fa7487a064fca56e40c43cf7949517faf47fa524ea7d76cb1e618cb794869ccd3e2f49f5387faf5ee1ee839569f5dafc7b8b716f0313e2fd6ebd94b5c5e92b6386390630e5679a74f75f82a2ab979e691b1dae71))
(br 101
(k 6 8 0x16f0313a41c9d5da7c94af487a2e45dee1cc5ba049d13326a9d3ca7e0eb11864a54e253075888793e79adc83b0d3a30deea9)
(k 7 14 0x54d2227ca71cc8f1a7531a6ab9c8c329cb7949643890a0e7292929d5b9352863f9365bd251e79264558b729cf758887bdca761aa41ef294549d9aa065e89d8989993e61a74f7186a713a2759f1354afc55a7223d032f4f213347c1cb716e4bd1747bdd664c8b12dc4eafc30e0ea7156f72729589d53b3d52fb))))))
(br 88
(br 148
(br 98
(br 76
(k 7 12 0x44ccb10d65c1c659fe83aa449d2f659ae16e0df5d5265e17c4996e8f79c4e9e27e41bcd1312f49b5c155269196e24dae979fecb9586f2accb1fea183b1c34c24e5610693a7b1e5e1e43c917035b8a1838931bca32a46b8c795a0e7911e5b88348d8e8b34d96ef)
(br 156
(k 7 11 0x29c2dd6653c7999e95a3cb763c4c5988f63847b1d430714e508c735c528c750b3de614e6bceca124d4626ca7112935bc3430d4229c8b30c329ae69a4d465bbbc16e61c860e41c59adcd795853c3cd78690d24653dae97cac5386f45c1d8e152519bc5187f338933cb0c619265b92b91a2ddecb)
(k 7 10 0x32cd7196ef41c40cc76b8c72dc23d8ecb11e5b996d795847b1e0eb50b77999632c95addde3be0ec309a2f9061a54e16ab733cc7798c76585b99653c0c11eb579996c76b8b311647b1ca718ea132e0e0873293721d1d44b0c126c329e06b718630d4307089518f269b2ddf61)))
(br 134
(br 101
(k 7 13 0xd71ae9f2dc9cbbc3bd0a6f1ee13e851ef3977ccc7b96e0ce7bce5dec30d348dfe48dde29cd709ca967d3f9a6ff3be4e2dcef093a7da6a707f9384ec9cf777b0ccb61030d07353f87fb1cf75483de66795b90f69cac4f95f49dae7b8548f2a70f27ba661e1324e667472dd2377a6c5b936276b354cd3538a126c69a9c798ef1fdfe5ba66d63bcb76186196eef0de509661fcf30ff4741a7e6707)
(br 107
(k 6 7 0x13b1a69307d49adc34d6a4c88589b69ad441a657b071368596e4b42256e4dc0d6a48c9342c9b2dd32f3)
(k 7 13 0x53af467986a106f448ca4dadc618c334d0a0429bd86a75e93331c23c8b216d6528832ed397fb0d43070de539de3bcd37f8b0c0c328a349d128514e7785389a8996ce56e1df3b14ea30fabd2841bcff27cb73e90b15537bbc4eeab2713f5399893a0c4189d37bbcb76186f4b4f70de6706b14dfe258deef2dc5b956d353a160e10af721654b1cff2dc31cb79fa9e2ddfe8b1fe5bb0de6b3)))
(br 80
(br 119
(br 131
(k 6 9 0x21c296ab0b19614e8559a7c53a664ceaa51899a1442d5566ff0ce125061248511e2492142c750fb588f5280df21429331d0f24e8ce4588b90d55fec3)
(k 7 10 0x49b5cc30c310690a4e56c70fa45844aec19e6e7fcad862253249d233fd5122e72a329e48d3608761dd43c98645ce499958c30c3959127ba14959ae4ad8e24dee99a489953c4ccae623dc8b0d7919fe48c93639ee9905920e4e4dcce24d2343b0ec2cb))
(k 7 10 0x12729c3cc95cbcfe93b1c30c95a4eff5e89b243274f8ff2344853f276384fcde4ad028506f5e8a53fe564dc42a9ca8a4ecb90d54a89374959c1c17a3cd074fa6d6a16b13166a316af341c6584fa6d6a49b0841d7b5348453cae722434748c79c0c26c8d42ce6bd10b49c85cbe26a7a5683b1d32d7))
(k 7 10 0x6196e524de0c65b9e4fa8513209f3ca160e2c24c92625eb342adc4c8b330c599bca2add0b0744bbc0dab53ce065e90325e39af532d713227d4e4ad032cd6e29cb714e418de9f838b50735ea65ae11e8522c47b0c186597b916215a6997789589981adc95b1cf70b7428b72f44ea7c37b1d330729e83883a74f712395a0e794cbbcfacb))))
(br 134
(br 156
(k 7 11 0x6b9df0b30aaa89b504a7a3883a9cef85cfc49cfb638a12f60e7f8c56793351c859fea3a842c9f65bcedde1fe83d1d968b18a28e85a84bd16ecb83849b1483c2d8e42dae3eca735cbd67c6c539ae35cef498d75e877ccd96d3)
(br 76
(k 6 8 0xef10377adc85bcc23cfb6390b2f5af1b1fe3fd8e3bc77b1c4db5c5ae8eff418decb1337f8cb5b8b735c4193337b2e8f07)
(k 7 12 0xb329c379f653b5cef19e6bbcc1de53b4d5a14f0b16653adcef4289727cd7186a75ec1c51c67c0d237787da1443d4737c0d6e2b50f05dcedfe87a8f61658c516e62c3c509f6cf123678b714e37a6e8ed78d8ff21e7fb2cd77984d9a7331ae7796e2dcab53838acccb2dc34bbe674783d245392b33d0f8d9e68388f31cb74ac9b41d96a9)))
(br 98
(br 131
(k 5 9 0x77b0c4cb1c4098e8d9a631ca134c639bd16146b33bc8b4488b116c74c8d31bd52cb)
(br 119
(k 7 11 0x1428947d0c2666e0ceb72b4997f83890699638c307fa56834cb1d4223c0cf3747b0ccf26e7fadc20d32c781cbc6191633cc31ae4fd6e939b856a2c5ba4d8f3908b4c89c9946b95b511129c99c56a2e6e264ad34c518c344933617f89912b47926a90ad4ca2d8ecb)
(k 6 9 0x28489264cb4ad0312f32c49cad32c72367f9ae31d3235c81b3c9913f6399f395689902fcbe367fa4d035b84595ab71062cd5aff1fe4195ac710263b5d96fb)))
(br 86
(br 119
(k 7 15 0x639fe9ca847f98e348b234cc707141a7532cb16e2d2ff2dd965388f61847d44d37d869a9c458c7509a6c33ee7223c49a5c638cb30dfea10c74593afb1fed34cd843fcc74ca2e4598623cbb30cd731cc213b4748cff22c4dcffa3c5cc35191710ec3678ff22c116b1bfe8e27666cb1febb1fec329c29e461a5fec70c76193f53b3d0629c9d22d2e19649a744984ecff4765bfda749)
(k 7 9 0x69a7234e934f12e69a64a716e4fcd39c9122254e15669a7c65b1d33311321767f34c5ba169211622e7281116529ff55052d44fe35d37495089b49c4f98e8308b5bb4d97071ae5b865b4dfe16e8b196918cb7f96ec74c85b8ff65a2c7fb4e7240d9efb))
(br 80
(br 131
(k 7 9 0x24e29e1677a146b90b26755638732ae8e3bdfe9927e31cab4588b42c55ccd02176ef4fc3bd9655a2e8e216c313f3314e65a94939deffaace42c859388c74c9331af47a18379e64facccb28ed74d899cbc1023da8d77170a54786f63b0c53a6612d662ccbb29d462ed3361bfddf49)
(k 7 12 0x4e453d2447a3663a649c844cbd398b90b23cab31d33310c74c8cf31c67a2e723fc2cb3cc70cb3f8cf4db5e92fb091b3c22e6e7fd1e9222c9f91622e92810bb22e2e155864ad9e8f061a2e67917a3d8e92ff9c82566730e5eff31d321fe63a647f9ae30cce24e8ba3cff31d173913345cfb22d0225648ec25522e654783f9649f22c677f8594e8bb1172b63d2596ef))
(k 7 9 0x10753bec5b93283bbc20c63cac4ca6dde34c4d93e6f1a73909f4e86f63a644eaa60ecb1472dc479bd0a2148f26eb708f5ba0ea77d90320628c42add67371264be068f778839bca720e40cd35bbec1a66d5e91e996b8ef35c6ba0c968ce459bcd305da356e22ed36b9cc5b9de6b833bbcd737a3d9689))))))
(br 98
(k 7 12 0x9946d0717e69c9497d2431e4a931322fe4b0309b63881a657e0eec708e9dd32bf7da0eab12b7f91b256a32b54e4bd1b12f7fd248795a51a5f032857e4bc3788b818389bd26434ff50a8c1269d9b8d30bb25143438683bcbdfead7786f3fe0ec308156877a8c494a77dab5260a72e895975dea307b9298624cc37788724df6ad50849516a312647892a4d3aad81b3c265066391e20e6f29c8389d87a5d86cb)
(br 101
(k 7 12 0x568ad8da1ab721a8db0c63a0e2846141e1a9f1254353e13f073bc52afd864341661b1d11b92a1a9f17e778ef264398f651aa92f3bc6ead5b826e7f27d2f92b1c1dd324be4abf18e5b8fe20c7f5f93f0779a7418ef328469a9c4f8c73cc594ca761b291166993a4786993a993e84eb0d421a64993a990ff458bf4eb0c4dcff4587d974654e8ff69add5b15)
(br 119
(k 7 10 0x12517e1dca72164993f53a85460e26f0c75393aa1838a124c436168b10d53926d32061ec87509269d56b0c49a060a75fc0c4e5255fa8546206bf186a10c3508c3819269d292d356b3c5693f539331cd3a1866f146998a761afe9211e8914e5fc347f93a8599f2511e42c7fa8ea745818516398eebf4eab6064352527ead31d26b7)
(br 125
(k 6 9 0x2cc83b1cbf2b47fa9c1c5255f89340d5a24e83a748f3fd4eb70bf2b56e3fcb71fed39c8a114ebd83c544957e12681a252b17a81afd6e49426c5b90cd39294e931254ec0d5acf)
(br 131
(k 6 8 0x2244756e4fa7430e2aad186a7092d445fa2c5fa755612e5f95a9d0ba6393aa761a84455162dc71448a1264714e886a0c3da7d4ebd)
(k 7 10 0x2b4ab18ec33cc3fe66a494e858a71e692a760642c929e68b30ca749adc26e9979a4a0b2992b42fa4ab724a7f863c0cbd9bbce66264ad2f44a6768197ab75382dcf3818b73cd7a50c96161465bd24a70a34f84eaf50317a81a24328aa1a48136a85e7250f3408c35089d81ab59ebf))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [102] [104, 106, 124, 128] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e4
        · exact e5) h3 h15
