import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H1.R1.H2.R1.H3`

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

def rootR120 : Nat := 0x1000800000000000000000000000000
def rootB120 : Nat := 0x2000000000000000000000002fff410000000000000000000000000

lemma r_bits120 : ∀ x : Fin 218, Bit rootR120 x.val → x.val = 120 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits120 : ∀ x : Fin 218, Bit rootB120 x.val → (108 ≤ x.val ∧ x.val < 120) ∨ x.val = 217 ∨ x.val ∈ ([106, 100, 121] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed120 : ClosedState 218 (rootR120, rootB120) :=
(br 103
(br 129
(br 98
(br 101
(br 124
(br 126
(k 6 8 0x30440982a71254b89fc952a16b51e7a9553abc60a8c29d29147338c820517339093d2634f4ce3e12a6f3fe4aa9)
(br 158
(br 84
(k 7 9 0x223332c67bc845398684cac53a131f13e4a91e2052f25051c465625c5b928971145196e3e7d14210b09519091bd1e1f684dd52e25c8fc24fb1f53e0898fdb4909098f99492a121bed72b4592b21e8527c95aea972429592b87a2d865d)
(k 6 9 0x284368fa8108d1753eb91165886d3ec42c248b4f94743c4296c87a3e7d53b049592b3f8fb29e1e254a11e642af043d4e8d30d420a78fa34c33c87d23f59425821874556495a4a8f9f48fc2562a3))
(k 7 10 0x8ca3f3507bc650750c944165628c1135d9ac163e1524b946451525196e4a7d1624c46351a3215eb114e574faa38f8a787d4a6bb1f828af26a7fa8e4a8d0618faa3415119584ad5e1870754976422a46d8c851a8495946b13045188b2d88f3792e27c8f25cda3dd073eaa64b4d)))
(br 130
(br 90
(k 7 13 0x4e45ca72a1d3c204aa273532c4fa1b61228ca125484a74d22749aa34955ccf45ca7248c34c9e7b0d186a1869254819389511a8191cc44c69e254811f50908b1b9a445ae67a4f45198c3e93a60ca49ea621a652fd44c7c272819188193bd42046f4589d2bca707d20471948b284972973d8608e329164519a44b9468905316d2eb946850a2d8629ca30aa8485b3ea3d632b)
(br 78
(k 6 9 0x3f4b91722e56e8b0d21fe1f66a7b2469f5cc941b4f624f3511f234fc241ea79468ff48cd24850f3f42427b9c9fa7940a9c48cd24f891a7d72c3)
(k 7 10 0xa10f68111f43cf28d1475548fbf53eb91091fa8b4f8349b4b12041ec813ca554ec1091d3d3e4ad2a12b0d24a5d9092b094a36572507946a9e1e27c4fa24204b91a64a53a55faaf069425421f5094498614f3e98684a253e0f21a5828b06960c9424669368f2a730cf5469092123ea7d62a3)))
(br 136
(br 88
(k 7 11 0x2dc94104da29cc33dd2241cbacacfa1b47d29236a4427e379b52247aa64b4d05aa555e51851a244256a37a3d5214eb512a48abca310f2d6c62d69a28c8f2daa4fa06548a9c29cb660a7c31a8cdb3d13e26a90a4448a8a90a555e1066d5188f14e479bc95a4a8c9124796d532d13f418a9478a92b234ad52b0d)
(k 7 10 0x22d524a9d45395281050922af7b90d3f45acf52a266fd2133d519a45385d9088ca5caf7b895a7a60a9c9ead52a7b08b25d425393d22c4ad3d4597427e5d4bbdd524f4a12448951b0c24429e43919099faa4959e8fd12557893a9e99db52b549764225689244348973e93d84aa5469f))
(br 148
(br 88
(k 7 10 0xde2da0f253d457487bed5e6090716a5752259929ea8d14e2849190792a455e5193e1073ec95534d10fa688f28d820de2daa64a28c2d4fb24a4aaf3051a13e4aabc16d3e47aa484a8c24aa947946b52ecf45352290952519094cd832d)
(k 7 10 0x41d255796a7d12a41c9abd6429d14e549074a899c1ca5bd642fd15e5494e2a454ad4ba3ec8b2d44a8f2a74e86f14e9083e9756b3514e1756a92c7ea63ec7daa4a74f8b5045d2d52fd275873d07dabc47e7aa73c8c125653abc41e4a224699ead52a28f4b0bb1f23e9f1257f9258fa54929ea5910f5653d458aea9cc35091222c38ad47d60cd5468d))
(br 127
(k 6 8 0x27632b52a4a714e465468d11911e3cc867a23c36a8c51b065a16a54cfd4315251cf64a18216d52a728c849ea2a6322a47d92a3e6ab1)
(br 88
(k 7 12 0x9523c2da9c202968409b6b25b4fb0453496a129294e5b4f8968b54261a535659296d1ea90aca6aa6994a93f8ee27caca5496a9a913589f25449502914190d1533d24248cb4426be9fa9f351525a94e3e9234d212484915388fcd53d4356b5931abc9284790b0d8494d3e87d4b43fc244d1223e87daca12630fe793681a54e449226b0ca3c9fc3c8d23ea3d52a3)
(k 5 7 0xa92745392e57d4c3e94e54a7c1ad52c314e5c8af4a8594643ea25468d)))))))
(br 81
(br 124
(br 146
(k 7 13 0x143093c64d1419432a71f5fa2c2da0e20da21458b8348d6c19384f8fa2d7f5b1055b5318fa2f4b1821c47d7b87bcf41a47d4f89d49afcd10d23e91b07b689d0fac11064d57ef7ab8f746507344f6274c117ef77fcec4688d2c4fa4e81c51ac12753e2ce3ea5def2b)
(br 149
(k 5 9 0x8f06da6a848d1627d1829d0c327288c266a4260a7118268a5447d1111a3ea5c11b6b49c3e72a7)
(br 143
(k 6 9 0x41468bf4224d182939305092b2d19e93913aa7345fa7b0bfae95d4e6d65b53151c16e736b9ea0a0bb5909d34adc2249d9ec14a58b641d1c24d126895d5f8a9a58712a49db5cc5fa8b)
(k 7 12 0x8b9ec20d12a1a2c349332132745cba45d1b390a96194e10747459294ee1efd06b9388b30e421a4932523c9a29d10930e7a253177ea6a8922e8db688b2661f49d6192784cd417e8b52e42fd388d11fb174ac1c7ea7624f3ba68c14d43ebf53a4ecfd45c7d1fad122d061824ec9c4ea2d4f19))))
(br 136
(br 88
(k 6 10 0x10a3ecad0d0d63e913491091ad2f25212424654887b4ba9c3d90d233259da0c358fa4348cc95069f13b4ad3d16b0da484acb64b9ae4a46c34cad4ea9)
(br 97
(k 6 10 0x4ed1b1c5121f48da5709549749d9099ea720daa1116b5091215160fe8b21552bfa6886d6c7ea1b4929c99ab69dc94b614d54c94fd434e269152448328973e90d38aa45f95b4650d2da266aa5)
(k 7 12 0x449520a9226b72750d1653e367523622516a521a9290d8d92d435250a5418715f892a1b272ddac50d4f5fc6d1623620e774d277072869dc9466925a68bf16e5b2bbb9a42d44120e2d4a795c246950909488b511b4aee65b4589eb044ad82590e2692252a7b106304a7a2c34ad61a4ec16e125ad6c2e8fa869c4958394f1238388b9ad7f5b12e0faa9244d73b92857a44a90afa6a1a7117e5aa56569f)))
(br 130
(br 149
(k 7 13 0x29c951594d4ff51e92564694a92430e921a52a5d15753e921fe791fe6953d3451e920b5a5bfd4794846dacc328f099a9c494a62a6884cd451eba68ca4e24a5592952a126692c54ec127a11a4f963090fab530c43509af97e87a2eb62ee8b0d2b54a89348d0f1a4b153ce4589233fcd2244a52c4919a6721c54b2fd230fa5f9a29ed7e123fe5325)
(br 141
(k 6 11 0x525090a7524d19685f29e7a25cbf2266a5b2ae247494e69e12316ca291091368fab11a67a424284da4a9a57e4a44891b0968c944e54aac8accf45fce4d30d)
(br 69
(k 7 12 0x1592726924b0926a0ea3491a832fe622fe4b1724e0d331a1c3c524ea4f5310f2389132913d524b6697e9094a46897e6992c7c7aa4a4e61a848a1bd5258b93d4e4485ea98d0e1e224d13d4bf0e22d8695fc94948f24492d4c4d2fd8fd6c287357a8f5253318793d4a49ea6294bf42346968c963f4b)
(k 7 9 0x212a6c9c9ea63233f47aa1a3d64687ce442522425a32521a928894a8a6b4525286f58b865182f5254252714b8b6d18f89cc35252729292536c249a8c14266292c5c8491250dea19c5b1829768c7eb67b12a27ac1112fd08927dfa5b8f9099293922e91a3ec17a92d4a42361f3125a9e8fd2dc7c23e8d84c95a34b))))
(br 148
(br 88
(k 6 9 0x27283494929f43065a29e7a1350129e9a1f64aa912b4b53d9c844cb44194f3d60846d6a53c650714f2ba68c125709059244b64bc6e4a6d)
(br 82
(k 7 10 0x45d0f24b3b24b2b12f1b05fc6e2e54c9f3e8a9106894583eaa48912b4e85b0dabf8d9c587351a20b67d121ae9e416ed68345c7c7a953254a9aa49f3e901465253d49c9fa92a4492cad162573910148bf45fc95860714e95d1a51b254b5a34b)
(br 104
(k 6 8 0x11743d5924a7aa7a591eaac91b9ec7c7a895d9e4a4ac2dc6e7b0927a4f636236424d72324e4a425252133d6088ca634d3d56f4b)
(k 7 12 0x8b53443e569e91f7ace41b4618d6591ea4dad8f5536024d4e21c52b0720e8f8a70fe36a844aa248f9238397352e56719a85a9865f254a6a72a79ec6c2087b22c6b46cb2958598ca0e46c8b1b5432524a4f525a585acf49ec963e41d250db3d8487126280901a685acace24916a1c53e20c71458e48493e4aa266ac1))))
(br 88
(k 7 12 0x13916a53435cd4fb010852d8a5418913586b3ec944185b21a8ca4a839d83b494a795925112c10fa7920e9ca4b093584892e4d404a7c949ea4e0f33da7a9e366d0d616d8243453cb53d8d853e3695d250114f8da9e9a06d1d52f4d085478fa5b92aa447d07968a9929ea24a4525a66c84f59a89aa73012964ecd63dc645487b8cc969b171822ca9ea6aa78d80b6a78dcb453cf5522943591e3eaa64aff)
(br 82
(k 7 10 0x3460f2d1a2f51a34d153251a31f0a94e41233b80a4b19a58a947c7e861bf64213efd13e8cd365a47d019cd2eb31707d26295b0d2554bfc22c830fa45b06324cc8b11b4e53f172728d916c34487d49446c8dafc1b69a5b4fc5c5f8b62327d1c63692b0d5335)
(k 6 8 0xac9eb3914e619171911bacc24959ea20f179c84e6968b8c96b18e12910831b48b8c85f22f011069d08ba787bc8e5624c63839c612c113e318e24192a89)))))))
(br 97
(br 126
(k 7 10 0x52c54afc46e628cbfc4e822cce6b5486b5a8711ea83c8427d2254afd4b291522e42eaa49dbee420714b86945aa57f110b92fd3a1e4bf033d2d266b1255f9212fe0e8b54be45a93a2e4a7272a5488d143e6305)
(br 136
(k 7 11 0x29c27cbab920a5fa94204ba4352b0da25b1b31bed0a24a9e974ac90b0d14926884a852d9291b4ad4e4b5726d3dac42fd3d458b12325d0b12e4da204a12e4bb3d1125cc352e22c5fa3c34a153eb510d4991609322cd33d1162e49f20e95a2e425d1f645bdc2dac4174b616d4ae9a5d0e26945afd0aa9)
(br 131
(k 6 9 0x47be4116f77cae44991ea508f4081c53b2111626a8b4e91ebf94962b50b63e50a3ed2b06b7ccf5264a45fa4a9ebe516a9)
(k 7 12 0x275f3210b995895a9445ae52e12e4eae4a15ac14528692953a2056abf09598c813d93f4256ab1097528f248c5093e4ae96b50895a93522d7252a5e0a415290ea40ad49a93aa55f8b94052529b494d50d28f2112992a1a811254050d4b886a5d02b55885fa045384b25a5b24aff4bac50b1b))))
(br 73
(br 124
(br 126
(k 6 9 0xfa9722c2991624b052541960a8b5ca74688971bd160e36b1bc833dabc0d74b8b8a59ae4a1ac6545aa42563e4f4d1ad90f0d682a5d16a7)
(br 96
(k 6 9 0xbf09d8c8a795b34368a12757f25095539522a4a7274da276660d7254649aa8f1f2d8fb19aa787cf49a8d129c8b9e88fa2e5b14e6d928368af4693b0943e5705)
(k 7 12 0x414952fca5aa45792a5f84948b3ed092eaa4958f6af9e89aa7ab966c449a91e5c8929165d12a2564a9d2124e88b4244abecbb3d5484ec847d890a24b91e4f73d57c1c9e88b3ed1a21216e4b4b22c92a4284bed3a424a72965fa2c9abed9ab7)))
(br 136
(k 7 11 0x25a7ea7a3f55e952fd0525a868819290d9588b3eecacd1826684ab044592acd5390533441a055e7b0919aa124a857cac83c5ca70f695a0e8b0af83bee424942be132b828c15f81a67a5fc94509231912a5385b5ccad9a9f)
(br 130
(k 7 11 0x7b4ad729d1a222e2463f4b16cad9730f4582268698c5c6893b1f08bad8b92467a68c94f6b705914e579a4b992829c673493e8b0b94e89f204d1579ee3efd13e235a208198a1aa7093a47574f90fa5c94d63f50f13987a340a66987a9d1621293c947ec5c1a3572d8da15e891124aae5fb1f3d86d4341a5a2579095ca3453a129282dc94274b709aba7e56c1)
(br 148
(k 7 11 0x7d952fd19ac10bf83982274cd5b8af2a4a5a9dfa6912522d4b242fb4e9211f692cf4cd5794e7b13d2bcbf838a929dfa2fccd60a7c4e99a0fb4fc844fafe0e17ea5bec668a9a59a47d88fa5a7dfa2fccd17e669a45f92b66a7d82a50952125385345b356e25692a5a954f422d258c92595b35828d)
(k 7 9 0xa91215655e2fd598bc1c338cd52c9cd64d252cfb2fd3e14f197fbf49294e25b59232cd9185fc9495a97197fb045b98219b173d8c115e5fc1d3e0af4fc1c458334b7174fb054a045ae5829507f16d7222445ae56e05192ae4368b645c644aeaf0960b351b35)))))
(br 69
(br 124
(k 7 13 0xb5a9c9d0bf2e85d3dc3eafd02a90508faaf0aa959ee5faa69a2e43dabc26690a565d47aa67a0b6a766c4424a8113a0b7252ea7d521e49ea8487a355f070bf4f94e284a727aa92d853b36661033d4161ec10cd4f89f41c7b579250ba40db447d315f995521ed111064b8f28153bf4669fa234691767a254cd5385d26223573050d29523252e0e7d9214ccb6cd0fd224ba3487140afd3ab7)
(br 136
(br 79
(k 7 11 0xa93043a94a45cb514f41eda95aa4bb2121a3e8b52a50a478973ec3ead4f6f721a23c4babe7b95c1417cc1232a72e4b62765346506cd07d54922418892a4751526921a66a050a4ccb53f5822a47d3f4e2bf)
(k 7 11 0x912a45ba9448972255525293d40a9c19a6f52832922bf5489521b051f6cd538851c48299aa708154afc2d52a14b334ed3f66adeee6907bbec6f04a493214f4ba17434ad59aa157895b3451d9afb538484baa112a50902b52e52e7b))
(br 130
(br 91
(k 6 10 0x40a74ac902a705b4e9ec53ad629495248253255aa72912c8710e29d29e1229cf21618fa7292a449ca4a5b2729ec3d728d)
(k 7 12 0x29c9f2d6a3a6b0d0b9b28b52fd3f2511b5282da9cda2e54d14a46ce42e4a5a989d3491b43878750815393a6912e8d13e8f1598fa1a2345f9a6571b153408d21a4b946d0c8f84bc6d1fac8971731fa18f58b9ed6ac109ead5022e54a988acabca70389a54e810d2a508929a7c25d5e5385b5c9ee3efd))
(br 148
(k 7 12 0x1523f54e29ca91522d5829f35cf42a40f6fb2eabe0e2756e1f70715e5393ef57ec846082d5825ba74d20b5274e30713d5ab053ebf15e2025fc1c47c94fd3053ecd11206d4865a405fab73c8255fa66b042259a3f4f2b7a9895083d94897eb34d21074acdac14fa9433471578cd2bcb5608839a29ea544192a53b356e8d)
(k 6 8 0x2ea7ca916e9d20e47982bf334ac972183194247dae59a8d11e3344959a6919a8d5b92d2547eb3582a5)))))
(k 7 13 0x53be44bac41a47d58a7c7b94e2d4b9122b14b91753c86a7a66cfd5e7b15e0f6a72bca59483dabc53d5e42a7e22fd16205669a52a7c52a5ca6b191858a5c999fa9f0f74f96e2222f257c89510929e8e87cf49e851e7a9f25cb6b194b043e55e529293e4f209140abd622959a0a49a6227c9147cc842bc8a2be42892527cb452ab7))))))
(br 102
(br 91
(br 69
(br 68
(k 7 11 0x994d44d686a69fb412424d63e295358cbfc5a9354848ca034d2321be02fd528f52627aa54a0a0d332914a49d1b47cae0df434c50d3dc141a4995a8bf2d636464175065fcc5017e8a69faa53c832d2cbf49919405310d2528fd13d33477dc7417f1798a3245c48572214999ec7d193ee861328527a34932958386526415532b923e8ea55faf9)
(br 92
(k 6 10 0x11112aaf262b0a7aa712241c49e0b252da7424506245415fa644963e9983f4cb1d3e4494cb05a58994197e730a727a3aa54a09069988a0b0d)
(k 7 12 0xa5274489cc53ad414ea53c8b5274b2475330d092acc8f20d0223335414a69fa52cbf9290653ca5224948f2a626a8247dfe834cbd4328695284194e8d23e464dea5948c18ec04539464056a4d511414f948846cd505474f94e88ead488c343fd062d488a3a48a83655fc94246ca496827fbd532710f227a4ce0ec17c89eafc4c5255f9eb414c8991333c8bf5053311868a08ff9e87fcf5311fef594a656a95)))
(br 93
(k 7 11 0x10940a8c911298090d2d632a526416d3a232713d5328f082a74379f62c506a53b85aa8c24eb69936891a0a8316a7b3e47d9325acf50d0fd52c0502890f941c8e9f3311ea3d647170d32530917113351131d0f3112629ea0e44be5f65a8a324c4751f33a428341c1c47f1d483a088fd7d23157338d28394bd53295)
(br 125
(k 7 10 0x2bcf90fe57c8c9d8a52649e912958e857a24957cc3c91860c654a25aa50f54aa64ff472222563a446461b47e91a348bf4ca548c9724f52b11172449314abe61e264f909992d2c449ea8517244cd62e93)
(br 61
(k 7 11 0x9514b255732542413da1d2d2aa72125a8434dab15385aa05120f923512a72d52aa31ea286890f33d4a858912a32628c869225077aa74958b8950612ca528ca44b105b4eae64a28c2e4712d889a5a7612254465f246a24415124e91b46ae47a87aa4a5b469611eb4d0ce8544ac54eb3)
(k 7 11 0x9d23a34a54928677a8da27a5f9eb414aa6420d820995f9fc1a532834aa8c4a9254e88720c952254a274a358acc3d54e08d609b4388c1425068151846925588928e32352c64928a748891a532558bd44953a4750553ae440519528712e48ca521fc775cc953b3b5996c3288d244b60e2815f912204892652a2765b092cecb643a94950e62d8672262e2c48d22612a30de2448d1224651a5b91a9d671b)))))
(br 126
(br 89
(k 7 12 0xb9122449730511613142a4c3ea7d7211637cc44994f41cf6454abe4949121013dca53e405222251109f518f72920e988338f66f9ebe52a8120a256527c8f520a28e52590b3193e482901948b58cc6d2220e3da54f246c1fe9a96cf6a71f23fd4629c6f3da5512095495271d41441cafc96a24488fbe67b355ca341c6320e319435013c88ca349f0a394a3645e0286d044aa3280c7512a5)
(br 93
(k 7 11 0x17e878da54a191750ec650c8ec7c449435fc5eba0d63894134afc6f8d86911e278be711be668b08fa55322544d4954cafe361f43491a40a247aa647c9329560a8c5c87ca0449a352a1ea892e4954cabc8c89923b1938852501a79a4253314357e994a880a326907dcd52a8d11f4aa3280c7512a5)
(br 81
(k 7 12 0x890994a9034b0894096c0b7013d6521c47fbd4954c8ff4d42329e9a68f294151d44a2c3e47c9354453e17d26911214487fa0dea4c4a0a6b253d4e2504ff3e52a994584d5169125444a7ca524a11d50517253892a998dafc4445aca4f94a9293e5060a541a2c1d48d9a883528829a4571ed02b54484ad7d0f4cabc8c8e2232711f51a1f4f54c8465018e9d4f51eb354151211a891ea993e52ac1)
(br 73
(k 6 10 0x475353aa0a891f295232a509f2d93f7dafc414f9235161ac5b1ec8b4fae4112810de1bcca5067a959d8813d8531bd162053f12a40c5df6af)
(k 7 12 0x23aaf2227f929236ffa998324aff8e8f543438c96824048308340932b528e0f6657ca0a2648d11a5b9a93d88ae53e46c8f08ecd4ff3a94a891053fc9ec44d23fc9ecd51ab909aa24ea0d2654654ac153852933431ec45eb64a51d504f5a194a4a4f91414c9f33d4a9bc2263a3e60e294a3a9e53e83431f3079d9113e6d683132528892e66a4d44054a9ad3e3a4653d88bed5e8b)))))
(br 96
(br 81
(k 7 10 0x224588f54c9b47c9052fca1848895883e912b1296321f48912abf2866a63075116122563a4249887b9aa260a4654a7c9c44d67a4149a90289988508892f90622ce3358ca0220c711f446d0536a864a1077c9c52a8d)
(br 93
(k 7 10 0x29452a842544aa963a1f29d284a59a9c44e9f21b5325884963a7721c8e96236a0c8b52c644054a2e60a284265124650750a0c296327113ab99a871252458949de6a24729264daa120a7fa462766ab99292527a929438ec7c998da20e6187cd52a8d)
(k 7 13 0x71234294f98ca9c9a8c64092a5394a3987aa84a51ce66284952944aa9c3d48940895c9c8d50d2aaf8783ee3224aa125656a5083358713d88e9f3197da9cda0ab91e46c654a6d204468891d4f549429e6a92d5ca58ca7cb6931423ed4e4654a3891a4d429ca59acac710b94fa34b62849aa9c9a92a98a4a86a0e44529475358ca9450875232f9539c452a36668b)))
(br 136
(br 140
(k 7 12 0x1353da9c3da7c8d9165383aae53e912461edee4f8aa15e2ac943d93f352ea8428cd20458e6524f4d2a13d89111b3da853eb514238a941ecbb05ac749f45955422d4bb4194e22c2ec8e5aa1d721ec5aa2c2e5763b8af2d5171d26af938a644785ca648f5d848c95662367d284b515d2d45b3e94325075194b595a36a715e23a0d46b1)
(br 56
(k 7 10 0x16a7b1f241cbf0a35fbe66a9520a5466a287452db357d84ccd60eb91321765fa64c21a5092e422cbb998bf938bfa1a66ca0af2ecd2a129414d075d8a35fa644cae6a325079579662cc795296a1e49aaecb54c893265730d)
(br 63
(k 7 11 0x57976991324b4af24f0951ac40fb49588b12bcbb17e594cc3459857925599649ebe5020deb33c895abc83aec4597619c8b51afd3295135414b53d8fb5882fcaf2ed331d0fb41ac67a0b594a124fa042ccb53d9a45f95147576990815187ba12949ed6626576b192a84599262c51e142532d4508ca284b68b3ecf62ec8b2bc498b55da1d32b9)
(k 6 10 0xb916a0a7869d5728b122212a358829d46b1868b5146af2ed2a22c84a8c27d1651afc51abc2532527a813daec093cad032551ac542107434ea8b116284489425b20cf62bc9342cd57263))))
(br 131
(br 124
(k 7 10 0x15e5988151e7a2c441abc38a92b310f4e932bb9aa242cc990999749941ac68a2443ed06b12642757659899579c66b1908b3ed5e1bc38ccd175989ea044ccd5769512a429479e84f9742663347a284587b5983a9c5769d1169f0bf458835da666ab9)
(br 148
(br 76
(k 6 11 0x4aabcbf142528348f75511b3d1163da856a2d48d2fc46a0dea15e7d2844ee6abf928bf2bc8d4aa8c7a9060fe468f6a192835a352abb)
(k 7 12 0x832751a58aec578952024aa4a7f202276a19292a8d5984192a8d5d86f424b5292235021f4a19ac95627b17e254b50a19ac94fe4cc5fc5cb54954a1753345d0915f9dc944192a404958ba12244a12943eabe509232392aec8488192abc2bdea404fa4a85f53512b5468808bb7ac5c4f66b090f52e883a6ad41ad1a5290220cad9f4a19ac9562a3))
(br 139
(k 7 10 0x494b507146546bf24abb2b21465d9674d8ca9490a324665a92ac4225465285fa8c38aed32224812e4994f850c244a96a890519c56a285725da64f6112a313251abcb9071254b93d94ab307f23e46116a89c4997daed1a464a4bd4464993e94228d1f250f65dae56335)
(k 7 11 0x8d13252884cd56aa30b91c51a234715644d4e31952acc2e4999a94d24a84895478b923e99c6509388712e4954ccd51abb0b54cc969ea1f489284839ac2446835a0ca1132849f66a8cc9546173251729921a8090923e4a815d9331eb092128cc94929270d73584a1566b1))))
(br 141
(br 81
(br 70
(k 6 11 0x94a0b2b16a2f884cd5424744cca52b3d1292650945e6a26aa52d5124acc49187fc1491ac4b24c9353fd23848ff4ae532514916a89426468e92594c0458a4a7f8b54965247c5a92359bfe6b19)
(k 7 9 0x2d4509762543489ecd502a1052d266a895a892c64449254794e284899aa325b5898c28696918951130526a812956648d76475051412da47270994265643452d25133529a9ac656a212529253fd333510992c144c5254cc757e71))
(k 7 11 0x4148d2644c8fb9aa32af13e5091924532bf1424497231a323888ea6a711728d4285f9c449492bfce3430715fc9d194cad438836c949d254b54684a8db1d0a644854e4aff4757f35172928b54aa345a848e6ab906f2fc477fc94db194caec29cb60d2a538855e12a113d91c047f96b9a88791ae51ab3))
(br 76
(br 93
(k 7 10 0x1726d1297fa549188111a6d2997f5106f7a9415fa528ed0c0e26b4685d1f5211728d2beb0a5671298a120c509b44191a957a91d09d7f8b52546d8e9c57f352520d68d9a9352d63a25258cfc91d448e88f91bdcdb19)
(k 7 9 0x106234fa50a8c20d0951ad4948a1c743fca54249893295174a52351abc45cff4588ea6a7749ae4282b2a521c46d2563a7f499294743696a23aa13f85ac74e33516a474e2ff45820495949fca0a6a8e9c546bf))
(br 81
(k 7 11 0x2751b2908b94c648caecbf0af26abb16657ca51a234a89a50911b2982a84a082d5ea5fd0c7a97f51828bb2be6a166579425a89d5f9fc958b523eaf7aa365224f0512b5994f5d96a27d7f3584a04938a8c8c2870546bfc4693a57cd4b21023ecac408579666af594895bfc8d49c19d4253c319ff2b49cfb35848ff26a50d2b7f92b2ee475d0fa48859469ae32b1)
(k 6 10 0x12669204a50a520516b501b49534c741b63a1be520ab199aa128d50aec5093a1271d09f499764ecd51a27c46a760ab90fb1233fa0576b1)))))))))
(br 90
(br 126
(br 130
(br 143
(k 7 11 0x5fca4408d254c7fa44772fe527d09d289020b28116e911dcbf9481ee929d17f2908b3d8cb40cf4d29513d524bb27aa334b440fa48845bfcd3299e84eaec3d96e8b29ea5aa6cb2a6bf989294c41f67a98a04658af3d8690de7b45d1c468f735116a511a3dade9289236234a50859e89f9ac6d165d89d116971123fe7a8d65822e6a893444ea7a689749889712e8b9ebfcf6b9)
(k 7 12 0x22c5c9132709fbfd12225a256e4e94c3c276921dcbf94843d4fa48d21eca32ccf5020512067a590ff488813fcee5fca49e8772fe52694a93913ab29a47f93f1ff1b5fca4e26884597e2942e8d27b3ba747fd940e45d1466a7fcf57325))
(br 136
(k 7 9 0x252448d29ea544a9354cd7e59499a768990ae4349724f4899d9352b25c8d33d8d832a8c95224bf93c34378459833309a328a93eca459d57618df3d43834a254646c9f89e9a6861c4b91869199a2d7f19)
(br 142
(br 74
(k 6 11 0x54c05290f57f87b5ba24948ff2dd123fcb72e53a692523b8ff54ca9c957e176459fe5bcc5121532835b16ea3da5594595f29225ea1074717e7ad6422ccaab91b22eb25d1166f1165dade0299)
(br 95
(k 7 10 0x68b054661d2cfb0b93b9a2bb1465b844cc5190a32dd5325153013a9190ca7fae44d4ff38c94ad894bfcb7329593fce2f524ea58b79fc05328b09a88b7f9c4b998838a64b2aa42a4e32992852933414fe031b)
(br 81
(k 6 9 0x495013d42cc64609191fef5459190b2f559a649a898bfcb7121a1a3280d1d16891619287fa8ecb112196522dd2e32808a5c94a7a97018daa4a38832256e224d2d1)
(k 7 12 0x264b90fb5ca033508b8c972a909d5d9f6d12025c89f22c7d14ab91ea80a6459a26ba404899a8a196e8b548a9275a34b0a5a79a20d29d34422e8e899881d516a911653d4a890af0ca8ba7a660202154ba3a2d4a8916617d3b4195e1c453e2ea1a0c9da970145a65eb21))))
(br 148
(br 74
(k 7 12 0x13140498a2457cd216f4990832cbba0aa6591966fb3c1c8d8a31ecfb4f8cb2eca357ea73d0f66594632ca347bd454e7a175253481edfe45174518ad90fa5d055345aa48f9884087b22dfe4513e23f3da9975ea992624950121f311771f3b8591666f0b234952448ef0f0b2349523fcbb3b9131f9e8a4a4a37d9c34cf41bd5754cc60e0df1717645c7dea8d)
(br 95
(k 6 10 0xff4c43fce31909109f54cba2a6c39acc4e3251411966246ca98c326a2d23010d62ed3a3fd6b0d63796f5330d16f501fc5b54c6d4652cb5c6d661dca9275761f44e9258d9c586a5)
(br 81
(k 7 11 0x4ed5383c94204fa294ca575531f4204a9adaa6a583c04a1a8e10283152409f6a626420ca7348fa812c819653a2cca690e2a5152409f6971927aa58a4a033b2a4465015288fa973d34a2e8e8914b4088157893a2e7fa64812a71f16c54e3e8bd2d16f5)
(br 67
(k 7 11 0xa50819ea0e7d11f4c8a92042cc8b26a667a294a909a9983c042648f88b3eeb216c8ba5a04ca0ca8123645aa4409534b388a993e1c48f61a04fb191961551b59852c6e4216654a342a8ae34a067a89132a488b908fb14b4eb2c99a3e9f8b7a5a2d02f5)
(k 7 10 0xa3a248d87d45aa42b25ad5926ace024051247dea990b3488a956448c04ca54c69449532a4a727cfa7aa044c8d20ca9115926891564ca22c93a467a990ca44a960211654d9661a0445966419869906591e8b4094b1175b4f5326b07119632d5e459650211659d6d432033d4c975eb21)))))
(br 127
(k 7 9 0x3d441c6446e62071069b2a0e77218ca942b699908bf11a95988a527a2fd4aa917e4aa664b41044a5461afc4c9125ccf6362253d1324f51a4f4993dae63e07d9e97ea90bb30d7e991692667a236c35fae64b35)
(k 7 10 0x244f529a9ca4a13b193d44593e22d870111251ccb4d90a940a345a2411671226b6997a8a58087a8715f92a99132b712a51a0420ce2518bb2a57ea592d04449022642a4faa32541c532bf9284cc8430d4abf5c8a927c4f986a513e3d986990b9565324097695089528a9224fa2655e60a8c5da824f98630d4f4cafe0335))))))
(br 142
(br 91
(br 101
(k 7 13 0x22c9d1354e89e3691690a64a10fb44a327aac44f5621a49e9eab1948f5114fb4488b12c09e8945d4d329509d869ea10e58c349f8da45bd5322364ecf5421ea6927a4fdea994ad6422c45a1d3258c04458a713f32a3c89588630699ea2d2aa9)
(br 93
(k 7 10 0x4c952650a927642519c421c8f54b445184ed0ca92f8a341a02890fe28ca94051224b052c51e0dab142506a11a2468873d43baa43291b31a25622c243906459944391e41916f54c8b11a29e90c831ec7dc6c495529e9128b10e459433da74d295)
(br 69
(k 7 12 0x1a45903a8d2bf4e9c49514328d0628ce2808f54942869d7a84ecd64a712a6ada37015f8bf50c4c57e9e9252a7437aca446e7e50d1ba0c052a990bf808655385d07fa827592a02bf38925404174ee34cf52aa914e1a52a1a54a17f2529c928ea7113d34a5552d10694a97e14e41a8d050d29540412d32254d231afc8a45cbf14334a55f689)
(k 6 11 0x109162194694aabc549a2344509124aa740a58ca526d34506c19d909142c108960a544e53b1134b60a12d13d8951421ed2b3d15286a0289092a03173fafc44b4636a3))))
(br 101
(br 84
(k 7 14 0x27ea5c3ca74585d4b9d4495724954d9f85d224b98da344591e99032c0533211662cca986f9ea2d3295296296ff9885ba385f6189ea52809128d17694a6425eaa5d9d6361164492e750e29984a8c434465014591e6520271255320de8b27e973a93d0df572ae52e4ab31134d46bdc4492a5188d254888de8953885112495344ac951eb1)
(br 161
(br 49
(k 5 8 0x20a589168905d1d60a43962a10afaf88987a8c949721a48d448fb49457bd56295)
(k 7 12 0x4642027aa66422652a710aed1cba11e94a54de25244972952335d7fa34275620e29990966147552ed3f368225624acf54c9fc0ee44cc4f54c9c52a4b1661425c93335458992e4da26450976420eeb91fe898286d58897132449fc2ed123d6527111660a352a7b13a4b84ea7e97106bb1554e982a3369473fc509bc8c9423fd325d4584c9723ee525d2aa949bd2b53))
(br 140
(k 6 11 0x509a45c9427512b4fdee438731849d5985d0ea9aa1a4e9c516116a313a8736a6443535388a32c84b93b575ca344e8da23cb250ac4a3a4655cabc8c5392e175422849992cfe6b01)
(k 7 10 0x95434ff095948955c9f44f572164957a93f86d6491a7f0121211b3d5c9120c7095884eae427572752aa9889d869579ea6486ac6b22126d18cacc7c5392e2c54292cfe03350f5a3891a567a1ee2e67a58cd44f57258c347a929468f558a54fa2e4aba54af93d4a84ad7c975ccac4f52b1953215e9558c36b22e4891127b9468d2c41b68e25c8b2ce6a23cb391a660327))))
(br 81
(br 84
(k 7 11 0x8d1d4ff186358c31ae965d12b111231233faeca2a7b2b2474b92c244f53348c25e9e5f88fb0cec4bcae4af70d23a92a2566225471868b14ac94afc4a9433d2ae93d864a51c2dd3c4c8a12ecf4bf8092316ca5688953443fd4e4acc48a54c5b24a5060243452cc5126897b49e7b232de14b539387f50eaebf095d1cff3fd2cbf1b)
(br 140
(k 7 9 0xa114a4c9c438c342949938947509b44ca4a948b1479644694ad12127b9296088b4450622cc153914689763455e344bb4e8a54587fa6495942689764a256af1128b8885f9c49586b9d9b446a2c52b45825f)
(br 147
(k 7 11 0x92a727b90d346124349aa72713d58221b471749c86592cd5113d935444809ea295a25d1394461a80d1d175b1111a25fce61a808d11ee4594a9992cec528af88899222896089ac96132b1422652a132bf2964a50d3d1644ca56022244a8e29923c58912632961a56523295a31b)
(k 7 12 0x45a124351f17d82d11829512a425a325083a39254e84ca5525133018d852a24953455e3d4890c17fa549c8591a4ba2246952b451a2971b112af23eb0a2c4796429662809eb2113a495018d939609b43491a2251b2bd32950592e9293488f9a68e18257cad1b52b44e3432c25f8b18690d49501848a10f780a5492a02284ca9593113b254057e714c9094e422c6daa9765285da64a53891a445393197d1335))))
(br 96
(k 7 11 0x4cdee1650d1b5631913a2e85da1868d0cd25651914346d7f35232d13a90525452a3d1b0754a4898292a5fd0cc60879a9fe52ae482b449546a2c5c836ae64a27b578087b23e1a2e4224b94398cac9ee719a847a5623cd69f20a8b9389923c970d64391e9f22e32c3)
(br 136
(br 140
(k 6 8 0x2567bb0c9e95e7bacc9e9627baeca1a2c2648913545a867a29d627b9ec588bf458284da45a0dee8f)
(k 7 10 0x38a6486a24174639eae4449ee284b99e9f45088f448a523d72254958459d64a714cafc255722c44cafc959284a97e991ee5fa24b186c9c1062ed2a9908329c4c8f6957da267a1c495928bb0da47a2cb327a7b2425f9c45d887254bf4598d734314a10eb94958621a9ec6caaa4a9ed0d161c459976954c91ea9))
(br 141
(br 76
(k 7 10 0x4944397eb917659a547f9257b92b13b312ca2ecb322d3b255f9c44392a4fd173fd7e26abf1625f9b45fa55765cd4b2fd6743094afd0d388b31c445996023fcbb2cd2aa91625f8f7254aca6abf4596727)
(k 7 10 0x5d1125c9d418d7244952a50de28438a2446ae66a1121752ab154aec4397e5890d2c438afe4ec317244875388a54689aa84891c422cbf52ae58623424aa7c8d72a5598bf1425ca1c1a67e0bfa0c054ab308d294d64f4a5cfd0e4a9270bb3f5f8fb14b4b7ba2d5285))
(k 7 11 0x6b13f5fa2cfb09f26a8761843cacaf9ad664643f90e4a967352a5775724e10f3d2c44fe02f79a95b4adfe7b0508e22766a7fafd164fc9f95e9509aa7516bf5985fcd5774310526abf0999ad2c8cac47fc241ecda9d61850929389747505fa766a254bf7fa64264b92a5eea545943232ff0b18cc8c5089d09d5f9ee6d255322749558cd43dd1a58aa5768f)))))))
(br 130
(br 91
(br 101
(k 5 6 0x1c41c53af50f558a544267aa111a4e8859e85123446a766248c9ec9c4ed0dea89)
(k 7 11 0x102f53444a90d09da1cc5122b31f49cadc5c6093b437a8c1425a27b17e4490968c6c5f860cf52a1661a08d4e9648fa4f0924aa1ca5ea11b0924a10248c967a0e36b46ca5a23d4a6cc42891b47e822744ed0cf73d2368f87ad6cf70d44a2c589ea0ee7aac52a1b49d4f4f524a4267a7aac542212a16893109d9e93f13b5723691d6e1a51263171ea98d0d12bb))
(br 147
(br 101
(k 7 11 0x9d2344e91b2b09a9ec812553a173352049546cc43e9351f6122757325084ac5421b43ecd49c982814485d0ea22cf631987355c8449728d0c6469a4448af34ac52b3d0b19c9474f5730d0ba469624e52913d3ec2502f5)
(br 81
(k 7 9 0x4f4d109d9283eac61a164509a43eac67a3049d7ace49e9a27aca49593a7b87b0bf3596f3dcad822046927a204a586ce51145834cf49ea730d8da24408c350840a2662103397a858cd48192892a35a309)
(k 7 10 0xb29651ee125ca2c3888f0d21d572449ee1b1126a6882e51a859e89d17f092e64a2147b8686927a8d48c5c9127b5984e5425cc941c5125cc35871b0b94f8d13d4890da2ecf50d131494f54e939869c426b3d5ca3516c1)))
(br 154
(br 134
(k 6 9 0x2c63651e72590ee8888d22d822b29d11b3d2fc758d875077468ea38a7596b92221d48b03d944bf45db63689)
(br 146
(k 7 11 0x1f42451e9d11e204b13ecf43e97e4ece45088f488910baa12c4fa0a536a8452922710a3162cb879fe7d9587d1c465964ee30d7f290b11ed3a368c61757e13d3d91a8115b3da844794618d96b13e929274e30911a11a61a3c1dd1acb47d3a13a7509f18d865d18213a4bb0d1e2ae7f9dc5d65a367ab9)
(k 7 10 0x147236518b1659f49d11a4ea54888cb46d1a304cb4eae4388a1225963044693acb5cc7c304b24a50950885304b1c4488c251224687b2cc10ea4f987115c8449728507d2151223572cb172c18fcf422c954e8b94681d57244cf417475204e29d10f4490f5ca359731)))
(br 161
(k 7 11 0x1628f24a2e6227b147346924aa627a8953464aa328e9e8691ed72988a12c4690ba1753ab99290f7ab2c13a6913a4b1a21a64b1b51892a62751ea45094a8d3a694585ccac87cc490a52f56586d0b995a4a346527d15995972486622e64a32dea9d3d9c42ee2e1133d05d9eae468972c18f89cae494b44346b21744bbfd733d8d8d13d49127b3916b2e94a7fca432dfe52ae64a8d)
(k 6 8 0x4267a86cac8f8d1254b995b044f50d9189ec3c9cc36564a4892e63ecb07b5c92b212bb4789ea97294e43ec25460d2953d4589f47fae59725)))))
(br 134
(br 136
(k 7 11 0x6197249eb299038a664e26aa32fcf78c9842b2714c87d1c4519966927d5215d45afca093ef75c9d418665abe691d5521be3210232c75549f4b99acf417e8b5b8b74d68212a519ee511f4f6256bf0977b9462e57f271467b97f352a586890891f4c312acb938a30728f2245d8af306763da0c51a9ccb8c865c649917e892b220c7b34a556e2ec47b2cad94e6592b1b06d5d88f65bdd52b1)
(br 88
(k 7 10 0x1762a432c264a1fc77152bb8da3c618a95da6440586c121257a4a8d959404539b51a256c124f1b319250872248fab94f1b54a8c4268e5182da3c84a0caca5576b70fa7a8d24c8b784a3221257a8ca6a741fcb73ba64468991a56e95ac89528c4692aa70b619459a6a3d52cb)
(k 6 10 0x9094621ca31973d1469eaa5334d02a499439464aaec4ab2d6f4115230ca94093211a7d5163e8084ea02cbac8839968daa4b930428e9a2a50a60a049391bac91b5ca667b35)))
(br 122
(br 148
(br 91
(k 7 10 0xd1146810a340ac4425466d0a3147532e895081256a65d1b53213228d02196af4a975633d1160bfada4a8b32d32246cb0e22e92a519ed021233bb2c9558a74224da6885908965a05621165d51865abc4ca2d2a8d)
(k 7 11 0x27def4d4094d58c64165628d0bb1c44aa3686536329921247c1ee4f090fa47e8629a598cc94baa309d4c87b2c4ba11647d4681294e21473b09da8d027b14a5acba8b9384a9eeb31ee4aaeca316228cbb27a8b8fd0c4ecf65185d45c9d1b0713a2c4ba1744f612810ba1254d40ac64e14b45a0458838d0d022c4ba9d8c857c9ca194392925b682c902f709928cb28ba6c651acb))
(k 7 10 0x28ccb10951adc658cb5b959a6a64938c18c8bb28d6ea50a4964959289ec04cb938fb13a849254aaec84a4a565019eb2d6e277251475b9963ed3632b1262908a1a4a4ca745b909495468da089908b1b53211b0944a8e9a48490c1c28eb749e334d0595b8b74c820d3aa1d96332558c5c45c2354d4cc968629b1713b1f14d4cc9414b3932d3b215b8b2822d9692a65ef4d19692ac632ff))
(br 136
(br 158
(k 6 10 0x2c4992e4488fa285322c4a18486d0f64f90f6197573350694aadc2e855588d227c51ac4c350c32ca358d7cfa508429a572a915761a761873b9a8348bac33783d982579f56319)
(k 7 13 0xa50d258562b750c50def191437bae4a18a313e618f6f711e51ac6327d1437b849d434c9532127693a862ec9f30d52f71022ec5d946459a49f30d52bf38861afd21212b150921109252a538bdc42542b1368c30c39484593e61ca552bf0d24a54349d1940865ca552f71099a865c264e8c87ba8ccb54ac4fb4d))
(br 148
(br 70
(br 59
(k 6 8 0x59964549f4d11523e8e216f4b2eda287152196a93e85b11e659f4b2b1286998afc1e7657cc11669923e464ad1b32dfef71165d8ff48d9622d6e2ec8b438e295)
(k 7 11 0xf7658e32b10e589ef190cb1c4d6588831f455e6a717bc1c5bb442c8694a8cb28cfa146590d22ca544254671958b3164426ce7b9c45893b9e93b7b823a8d521468b0a39dbdebe7d2be55e622bcb12a6da958388b164518b6acdee7111e2c5467d8c8b323cb71437b94a276a19666284a8da25d))
(br 46
(br 88
(k 6 9 0x465072dc2c62da9a8f54820d422752b3d5baec2dc63508a93ea8c2745b91ea14087f2dd2a28c4fe7aa6a3d52cb)
(br 79
(k 5 10 0x16b57d3b7b9c4458c68f2123fa8c2fce29917e2951e45cbf4c947190bf838f7478711f546a9)
(k 7 13 0x23ccb2dc56d4b84a8c1233d32aa41467154a942fd4a1c61220ef713b59cf4bf48a642ed32658bf5b8a551d4c11f5f9a2a3388990a140b2c204b2a38c88b03fce34d5f97621c8b4f5669927acb0b2a59ee27b4b4594b84a8d522542a60e535a2a31095b5432a6a73d09d5184eced5345afd6e6913a232a3a590750ca2c65ee4644a9fca9ade7a7b)))
(br 88
(k 6 9 0x910cb48aa42a59695095284f65b89912ab73b9b44ec9f4788e1a54225451a84fe23c518693da845da556e9d0a32c81666acb28cfe3043f8c68f28e322be555345b11ecb28d527d)
(k 7 11 0x23ca30a9a6bdcbf1a22fca350cf411e659474d5488f28e3213b83bdc658f651d4c51a7c4f50e41dee5f946c39a9f40a6c1dee2129f30d7e719a8cb3dc60afca38c8a325445afd6e9d16e25ca6a2ca32ccc354909186919a82de8b4d0952aa8a4d6133d36891048a87357b8b75344890924587355f9c53a99116599350714ea64c113e8f7b827532b3132bb1322751ec35f946a5))))
(br 127
(br 88
(k 5 8 0x65a7499424197394aa344aadc23ccb28cfaa92864ec3eaeca1942cb9e811ea98dcf53b50ecb19)
(k 7 11 0x8dafca1bdc4ec84117437bc6428cf7484a90e25da56bfaf8bfa193d8ca64274e2689725483896e9d4c846d525ccf45c86f54bdd1b41109368619d4fa186a12a7194267a177194253a13ab91527b97e5195c5f8a951b0d4a0c35fd34172bba99092e4f6284b961cf45197e1ee712e4f6116bf61a75325845852a25d1b255733d09554a1250c7d8cbdd1b35))
(br 139
(k 7 12 0x1763fafca352a4e5ba74918bb5b8d151a345482dd3b2116e938b749d3abf4c8a32fc9d88150e97190b32ed7e51aa48c9461c57e99b2d3446861a94529743d986a6a645c91923cb930d329d9091941d432474f1335b0fa264a91321cc654b4b5182a5469f10a518b947b0cb295281186a68a093e71116b930d3a995fcd480aca07d47aeca354a324644ca3335ae8a4d6e9a49d352dcb2ce49908f5dc653ab1)
(br 88
(k 7 11 0x25428c7f18cfa2741651b012c67d9c8914c90119618d467d84cd432c4eaed2a2650980adc28ccb3693d29620e9e2346d43cd6021768f28cfb1928223ca79e93f534ca29a8f32c2985ba7a127ba8cfa0b743aed2aa9)
(k 7 10 0xb74647d10951a7a2cca3166997baa41969528c42946f74689513aa35bd04264a9b29072360253c4ea648d65901618424ea7d041d1b4b84c043ea754624432e7e8daa4619761ac9565ae41467d8c8c328ca11467d54a04808a91670148843c0572999e87d2344f98646c650908f5d96611b5751aa411935a360228cb354a65ef35)))))))))))
(br 104
(br 126
(br 130
(k 6 7 0x49424cd224d5e11f49a9d1ab90893e5822365ba2ca1a8e8faed5e14b87cc45b912348bb22498ab33d7cc7d4695)
(br 124
(k 7 11 0x11f9eaec92a8c47d5e16e834c51f495468514e8e90a296b92ec205062ce96a31314988fdac174ca3a8ab5b4589cc5c3a90e55d271f5dafe4a9d13a578a72bcb74588ec7cbf03dc7ef2b75191710e1d53b1d13383a2f2504ecc42ecb48dac83d94638d652e24ca35fc7d7695)
(br 142
(br 74
(k 6 10 0x2644ca8c5055949946a91fe24d46bf2bc3fd162bc9d49ae457834a24579525d4594b47d46b712554869106a8a02992184c4ce992fc1d55216e8b21c931ed324cd2d34d663ebb)
(k 7 12 0x1469916653880a4a8754880aa44ed1b16641d2d6f253d5468d0c3a58a39fe49d2c5f9be627d85fa2c5faee3e28c49899aed1b7fafe4a146b32ec57845c8566485761173347d4b24d461467fd6cfb08324eb6bb5fa65ea02dd2d4ec3242bb116264a95dafcea9d))
(k 7 12 0x29ca92544aa027a8b792a8c8ca42484ea2fc5ba0c57bed01429ea51555254908bb4abeca789516619c6f5d94e9d90bd501085518bb4a8bb5fc968299046e7aa992843a9c95242f50d6438bb4a842c6d7f25053a16361d6327ad3532ff))))
(br 130
(br 91
(k 7 11 0x849127b08f9344f5292ea47251ea92a0d762968f99c48e4b0946c8e879226624c53d84b05468d09e9f28e91d3e4baaf458468f92e9173d51f3dd0d2546d4650c98b041748d98d84b082fa8d831f2bf255da541131b5188fa1a8ea2516a5)
(k 7 11 0xc32e448d1abb1862357614ac32bd0b1b09346cbb4a871236bf2564a64ac35296b48ca50f69185f52c6c52b0c2044aa4d2392aed1aa314628d4a0539b52651a5494a964e23e2dd5d0f26230c2da4e525ca94919264aeee1136d4f491a1f311f325a58891c43c9f2958f9254c53d84a8d1ac1))
(br 122
(br 91
(k 6 9 0x1765348d8b89eaedfe9922e599160b71751a9428cbb4c896a8d4a25452e2e52e3e84a8d1b2911622d2a08b4ca55820d21170f107572ae6d4ca5576194711b46925a45a3422c5ba5a95471d)
(k 7 11 0xc308d4eaec1ac953dd762cc2762e2763abba191d93a644953a8e8bf2528e9c44757f274c88eafc8ea4ac35291f13952c75170f7424d692c8c8ea465464ac325245d2647d2591aed1aa301ad46b325a84aed1a0fea50a3599768d8b893a6457a5457a94519665d8f661a745189da8d66254f7246a35da36530723a4764ec1))
(br 134
(k 5 8 0x264c14942a4af1671b2de4211a5496e8551a943a84ca8e4a08b5bc842a6365b982bf28d4b1d)
(k 7 11 0x52d1b09c9c47f49afc25d7e0da9d92b0c0ca61aa4afa58a92757e0972a57ec32ce36990b62555e10e952027dc8516b721e3685ba59432dd162ae9322d2a2ae0c7572da4d7ec124a2251a2fc60a3471a196d183310b62fc5b60c05255485b253255b85b13b3896f4d50d252cb398c85b0e26b50c1c6961f46b0d671adce445c963ea3)))))
(br 96
(br 126
(br 74
(br 124
(k 6 10 0xa7a7904bf03d9ff4f2fe5a2766ab90f62d74f4597629d973d1160cb99a9f358f93d9492d8bc1c3993b23b4b5193d0b9829cd1653d760fa813fc579bd9725)
(br 142
(k 6 11 0xb90f25484c9533113252e53251524cc050e4e9dc234379d499989f680a24133254c5014585d24ca5112752657616e8b24df6bf0de0f6459f675ac8a3a761bd136909255cb2309311173f80d6532f5)
(k 7 14 0x459764f8f735107528552964a125bc912992944494abb7ad04176659164c4f54cc7c4cc944c9ec5c9128d9a8a597f1b052a2cbb8bbd44cc9682ff24a9e8874943eab3010f65d88a2ed0f314c91f2b30720f25296acc0422ca3a5889879258f91f15e6f83cc48f865916a92bcde2dd0f3d469071167dcc5011f69f52ca45389aa7a8b5c88d1ec3da9ca0c3e6229430a7ab992c149f87ba7a369392d4a5f711)))
(br 82
(k 7 12 0x8eae44fa3b0114e53d7649c645dbd42e44fa0e7a96d2627c9361830e9e7d117474f2f50a7a1e3ab945d2c548f509aa531780a3265a592523b1f4d4809ea1b4818c925405534b3e929133352028c9177ad2d06a304598692cd5730508f20c1ad527d5184fd2c1c53e4bbed26129476662e6868707d2e63a8307d43aa45c92e4386926ab9499dd76bf)
(br 70
(k 6 9 0x136031d0b73fd0e3fd294743fcfaf951c94194a092e7d549722dc9291280aa440525a5a7ab94384c953011c47ca1a809f498a028951cd4929310934f9354ec957305)
(k 7 11 0x6b5391d51a647aa324965249429ccbacbd63a4642e697257c88311220d333524b2904ca0deb1d0239f64af9518f54652508b5ca4aff24b291722a4710bb24cd2b99288b46445a65eb1d0b5c7d168c88b172bb92be57e3e498a244194e0f64faab350657ccf51622cc39886527c1dd26690655b89fd8526f992ae60a9d))))
(br 122
(br 91
(k 7 10 0x4cc752abb13a22d4a5b12a0f6475f69549830932955d84ebfc0e29d5f92b1d095275130545c3c4e93222d4a116bf08b4ca563a0a78ea2c276127b829b48ea0a4085b2fd16116835284b483449d4a52041d46d9a90da08838ea652aa3)
(br 140
(k 7 11 0x1ee5f946368a32ca744ea041b69a8e8a723aa3238f72fca34ea6418d461353b903251768310f3bb2d3ab113a27526275766182fd3a5b13aa34f8a330d0212b4e52550e3a9310643aec4066a8ea2ea33691d23a6f17e4adef351465dac4c6a5)
(k 7 11 0xa3408659467d5896458c24539eea185d8290214e7d58a24495418b9174960a28c4a8daa50a32c8a5368794ad663a3dd431124ec144154e5193a812966a7106d2553245d4a2544ad4a539b63a29c3da541ac7b539b60a17f1d05392a4e94b3987c15161331d0811b54f0514e4fac596414812c41f562a520a40935529c54727)))
(br 130
(br 70
(k 7 10 0x32cc30a32f9070921e5758617c8384a8428d169521e848bb1469f32d1232ca34088b45d2b3102dce243d4277948a18485da844ace22dd42a37cc94093349c67207117d46c344c348498613f091234d64a86b0c8b2d91730c4353a4d4b79ea2e1eb9)
(k 7 12 0x11d27cc3949b49a92b08322e532536a849aae43888b5cc3432cda30c92a1a6d0bf92972618a7658a70f9a1a6ab945c3c9889ac2484a4ef992a1aa3388a12e42864abb1124e50d5ca2c5f9424c512a35ba743d86f9599611614a8b3686d518bc519149e8b986844a1cdb35318459968693b0f14a6d09d988f992a1aa338829cf6a31318baec11d9ed2c832fd4649492a7492cf50d87a2d6e95))
(br 134
(br 136
(k 6 10 0x4516214658964892e66a630b143aa40db1d4388a58adc5496e51893152bb28d7e107190832e6326309aa97b851c9d19146b718651aa562a5)
(k 7 13 0x464994266aa305b28d1e41832e6aa93eac4409322641bece51a36821527d58a5441d265d9462dc1f54661aa441c6562a50f72fd26618b1659761728526af72fcb12d8bf1ee5fc94da2c422d6ebf8784696f2551843ae4a9272b117e2a445976b743a652a4e55728c8cac4619065193323c499775746cee2a4a68fbaba4ca39592b266fb8cbdc4acfb499192a57651afd4b1d))
(br 140
(k 7 14 0xbb22c45ccc38a8c1c4b65189d30c5c8e2bb3b8a345cd4388abaecc314b2da8cfa50c7d97661d5d72a91ee029d5d3cd5c8f2dd2c478fbabafc496564adf6f74994b458b2afcabbdcb15d87128e3185b549f5466d)
(k 7 10 0x4a44ca532b14f176bf8f91b267430fb49987570e2a18fb2fcda2dd5656b91432dc4597f3510e7b97ea95c8a326687a1c9597e3ed76519c52b310955c8711eeb917695549460f728ce2a906d4a8937bae6562ec4acfb498a19b4a95d90d7e16f292644a8c338aa44a9ee0e2bb5fae4ef2526a2c4a7d5cbf54854c6d2550d570a9b494e30c43aeeaf4f05dc94fbabafcda1e4990f24b8b6a92fd4701))))))
(br 126
(br 130
(br 143
(k 7 11 0xa732c1a50a4f51a52a2c8d88d46c2d73d469ecb74588d1f596af0f645c8b4688952aec1ed7665859d2c4fd3522a0cbb8b8bb04b4fb2c24cff929ec24cf6f93e82d9ed4e24ca52351b1c4a791a2254a4999c0cb353fd1acb14a21c57288731dd1ab7051339314f5358784f43d1a27ccb5ac65ad73d04b308862ad3d2e1969ec9444dac1c8cb9a9ff4f2d9ed169d)
(k 7 12 0x274f613b5b5ad16a730cb2824ea7cd55e8d15e859e845cf7352dc93a7e9313faf89fa4ea62c28d20e2e7707fa2d1a22cb3528ff4d4f74f0935d89345afc49d264fd6e46d434fdff6508b32e1ea78cb4d64e7fcf53b25))
(br 124
(br 74
(k 6 9 0xcb2ec43d76991fea782a5ff4f8ea1e8b133909494862f070fa2ee2e27abb4c8991ec3297e9323a9aa247fd3ccb45c7c3592e308b724c7b1445b926690615d9753b25)
(k 7 11 0x20e8fcd52505d8cb21d171f9a8971353fe3e6b92cf430cba1952143d0708b265771f43813d4cc7ed68b20ec35f89752c52cb629693418bb4b9743fd2e618654989720d435d832a4cc3a5a1c4f4259274316e4c89a955275b16f4b45849c7c49d0d76bf92a7422ccb8f849d2c969161753a5b0ba22ca757a0c65a5e4222c6194f4596c619169d25d0e85))
(br 136
(k 5 9 0x4f4bf459a47b30c53e425fbec4593211d1ec8a9aa25f69508b2ed12a5)
(br 142
(br 74
(k 6 9 0xd28b26430849d2c97126bf4ec942ecc222d3a1169da58992dc264cebb5fc7c0ce5b9947b45841a647b47c3d97f175dc0428e9a94b4f328854d51226abb24d7efb)
(br 82
(k 6 8 0xa7aec22e9efb18630cda16e8b24d0e465014c453d168754d2c51c8908b32d3e6222420d7629d174f80c844987da7586274672a220c36a5c934ed0c9ac6d76bf)
(k 7 11 0x262bf1261315bafd1651c4854b45addf61f6bf4c9319a9943286d14b1956e5d926695fc9498a027d816132a2d6f250b7928caa9a5a344b9f60ca3ba1c53d0ea9a58a7a2c5391701126fb0978094f7da664216e9d24c24a196629d45a657e85)))
(k 6 11 0x18645a749097ebba3ebb04ed2d1a20c7d906a590892b0c5da957e0872fd3a8b10e5f92abb1ec5fb0c12f3190846e4abb5f898afd86a523e1871b08b2657622d971f9ea35ff35)))))
(br 130
(br 91
(k 6 10 0x22c144752343a92546cf5169510f254f6494a193f5ac32a7b4b929ec3d94f1b5989194d09658a5c9414b9c96c7cafe4a910b65fc8442a3e50d6b6595b9c8468ca9e97f5b2d6cb92c3d169d)
(k 7 11 0x234619272d85b1fcf62447f45a741fe91ac49d46aec1223fa75165d8495214eacc4d6428b42c6c5d8bb0c63f87b45a56562548512f2786c44458979387d22cfe22d252848690f8f93543d1643e4aaf24a458794fa5d1a24e11b2530e6a9f18638c845acf66188b30ce230c199fe8b46c3c93859ac49f434fa1c5164ad2712e98a1a9ecd5863fd2350d272aa22c7747a7b35929fd3acb))
(br 134
(br 136
(k 6 9 0x25caf49c439667f2dc7d8ea3ec8b34aa46191622cc31f645987212d97e0632a5164d2c52e26a8ca6576a5)
(br 142
(k 7 11 0x7d85b2fd169d0bb13a8f2dd624ac47a95ee2744e9528f1f6b75fc949a8389327527a548b73ba16ae3de4a4cc4ca67572af3d4ad2acb0b65fa8e91a4a0b74716723428ab8feb12fe6a1e49e96cbf5b9472a45d4d44f5964cc8c5fadd2a30cbb3ec599865496c215ee90a5c61afd4b1b)
(k 6 9 0x43a15254d47da4a95036cd50e4aa6417707aca42a512b4697611abb47846a64858d8b330caf132bb8389d5b89591aaf05b9dd0a55d0f9a87f92a7596b1)))
(k 7 15 0x55d4307f16d2127d266196645a74a904ecd4a9aba86bb11613e9330c8b4e9528f2567d845bed1926831b0d625d85fa15531110a2a6424d4bf2c52106d22cfe9d2a5864842daa56617e7f5dc6c16c7f2a5661dd194e4890b690a7516b7)))))))))
(br 125
(br 102
(br 124
(br 136
(k 7 9 0x2dc514e2992c44cd6e2bcbb08b5bccd3258c4b47d9accd630d0b14b897559355d842a5cc64d49f8c65ba144fc53cce1a7545ae426d334d692176931376317622d6f33868bb121b1abc5d863878bb0aa8b99ade7a9515622c45aad7250d620e64baac589829b13d60a4e1e2568158d5e1c4b708b53b0455ae44bac666c5)
(k 7 11 0x45926b9086a327126d26bb10f9a91949abc5888531439c3d562542ad625c92a4ccb5760b93149590d4c8ca0d5f0705d8c6aac75722ec934cc4b53337902255269b8680afabcad270d628589dcaf0b93a89d62a4e32c125a4343298b194983fe3a8ca4c4a9728ea1a8ccb5161546521a24e2e955d8c525441a144298a4a91d0bb4a9133dab8a1a552126317b2a4e1e4dd2f26e2548b978c5112958ba4d5eb7))
(br 134
(br 136
(br 153
(k 7 9 0xa516a5ba644b976464c55594920d36b10695283f98a9726d621645d9c532810c14d89326cfe26cab4b84caacb52e4e61645b9e4b927e95a6576950b7294f229c1a58aa5608c511e5b8e2539d5721faab0e2b50e23f9fab92da059a8bf49e2e471a0add328b)
(k 6 9 0x34a54b51074aae45047b4d91727b1b7ea6446d211b536b108122e6e831374bc4aa6e95d5d7612a38a94b99f8a52e5ee9318a2c5362dcc512f408712dcf22bcbb4ca6d2b23))
(k 7 11 0x45976a50f61fa9aabcf54c87f26d627314a264c114a2055efd9f87e982a51333587a4c5b9821fc578f55dadc3d57657a6d321eab715ea516a5b9761329fcbd0746d5f350af5b90a60ac503232ae2d55e4ed578c8bb2bd360499dcfe2ecaf4da664a2bc57a6e362c422d4a9b46582266632673b0fe254995d8991334ca561e930694a8aba552691abd6f1d))
(br 139
(br 69
(br 73
(k 6 10 0x232c12dc8c8fe1b4254c5296727f609fa2651d5bd2c388fe1b47f6084e6a2b2d0e22294a723244abc88ae5fb3f)
(k 7 10 0x2224d55efd165528fd9a8929ea629736588cfc88a422951122252a6aaf7ec6c446c626ca54b42d63a2266aa1446364d46090aa5042ad6a224a69b2c467e6326a4849196854d32bb7a87a8b9132b5a88f52e6cb3f0995a9254d4fd5cd8e22132172449ec999aa22b507588a6a495018d881a9840d047ac44224f735b1bf55e73))
(br 64
(k 7 10 0x4d4fd28462c444d4fd44556730e60c6773d47e925888fd7a9cd562fcc10f54eadd270f13f4d89911a405fa9512a3f5ea2664a3d5253f6a280a6ce6494fd24a7aa644c913351494a9ea62c4526af24a26a5bcc5011421429b2c81fd7e934cc96ca046b06865bc94b1cd45295e49bf6924d47ea6a950b726ec64cc9622bb)
(k 7 11 0x11a528fd8898c29311559cc4d859622ab39862d946096f4b08ece5825b9727f1cd270f0b2a653607ad055699234e60f53f88ed0d2f4da64a0a228e91ac10b9329ea44bf4a5add26af0fe2dd3609b889d47fa34888fd2834354dea99398a50f5468a13d533351371191844adc528b750e3ac12625964a495ea992924d5eafd1fa9a9367ac4526bb)))
(br 144
(k 7 11 0x23691a9441cc520f6540881449722bd0f46d333513526e361771b246af5b880abdfb1d27a6285596e5d92f57a04b215eb73496527e5d9432cb2324d5ef50b52dcfe8d87324d5e0da9b5dcf5321d573112362663225b3317231c6d6e46c8da02b70b980bf63a0c52ea844a8bb2d4b77a942692ca5a82ccf52a5944dcf542286bb4fc5d96b337aa640f6c53aae6228b)
(k 6 8 0x87d041772383a3735474928fe172631325ca4e6a0ea591ea790af2ee7a99a65360f6592e4578b5459a58b11)))))
(br 98
(br 124
(br 87
(k 7 11 0xcb27a90c450712965c3c909194865e83a1f5321a8c9452de2e204b6921a2ade1e4549ec4432d1190c3c2de4317b1a0c46511ab8a2cf61e117a2a1f4d4345494527f0f42cf4d64bc8aa1ac141cf2454abc3487a2eb74444aeaf074a89eaa65d16e5ca764293)
(br 75
(k 7 11 0x2c458cf4589722acb12e6670d172588b1868a1212b19e9ec286322b3438a92f8689ed0c838890d14f3d2fd2621a792ae8891186a5486ac66614c4f52f4091a632228b1628306b29e7a5fa4e1ec11539e9090a9a9c365e44446a7b190a91e67a46c549e8a92e50997c36664bca68b92ec844089a974c10fa22cbb1154839a547955cf61ecb)
(br 135
(k 7 9 0x22c9330c90a1a434e3070734a8955390d222429092ecf5262da86a4d16cb1562158621a714987726c8b129b6a12935ba74204b74584f6222d98c5b94e5892b334d8a712a50add06254bf25e5fc342fcb6a125d5093732c95548b2d156d53cf526c1)
(k 7 10 0x9b8883ca4d96a916e27b1516f0d4a865a7c88a6d62c121a50e7a3d90d65897997471968127b110fe4250db4909a2a4d8227625e4a8959fcf6221152ecf50d65aa43286596f15434f24550d4ab06668b))))
(br 136
(br 84
(br 126
(k 6 10 0x13726e9ec6d2124217f3f34818d173f97d0c4bc699fa4c499369e92a2ad7e24c7197834a54bf0afa2d0f2f8689712e671371b12213d022e94a8b90ccc38897a7b3f87827ce2bf21a90a1e36c3)
(br 134
(k 6 11 0x4dc4589b22cc71b08db05372313e2544fbdce21a44f9623494ac14d8b925e8113e5d2947b97e979a517332660872dcfc43cccd29312e069389dd2a1a4634593f49b2c136858d8495374da15eec3)
(br 150
(k 6 9 0x4f17e9f2668b8f72548712abf9f9a461ac45f9628b8692943a8d231a2c939fb047b857a4562254f70feb19f89122642cb)
(k 7 11 0x4cc589871523687c5c3dd3e266cb5891b236f761cd40c73f3493314f1b4f92155899a7c694589f26687a7e6949963242f709f2f94f1b24a53cfd861748b24c9793e48c2d98d621a4978d263459273f6082bd624f88da045d61d8d3313e61895348a72bc9f5889322cff2ecfc5889f2ec85973d))))
(br 134
(k 7 10 0x2948913e1c54ab91865c8c33dac44a91246c4cd3e8b0f646d869712e4f89f61bdd020f665cfc25497acc6c30cf665bdd62b5102529622951648e3606f22a5426d4abf0951969f26cfe20d2eb199852a5c52a6c99a7deec127e5652d45d064989f0cb4fac465a042e98265a5449a9646af)
(br 79
(k 7 15 0x4ad8cc11170cb3f96b3f46d335891b4cd7e7b83dcfcf7246af2d6422c4348f6b512ac11064fe46af9e974558f6659160932ad2e45a14cb3066648432e432d0f6659833d8d848a147b4d5ee6d236459ee0f7b1a67354b8398b541d8d5e7d15e09da0d5f63172224b94bcce42fd)
(k 7 10 0xc320c49b051b13649858a0c933e8489ed2f24dfaaf052975fa5f8892e42d4da812941433d5796a5d22e25f439f85aa83438d85ca5b2f99bf6428b15e8b891abc60cac589125cc865a204892c4579a45a9ec24cbac10b22bd122bc9158c867a16452a2444ae48d897c3d1b4589357c5dfa95))))
(br 148
(br 126
(k 7 9 0x13d0e32f25e9b06749d2c46d0fa5b2c87854d2d267a95f172765b8a5a2d2646d9614e99a2c977a845a374323641d8d5f2113643d1949871618c31270f153969ea52d268b12aaf8b82dc6c449528b236972be42a5)
(br 96
(k 6 10 0x49487cf417f254b536a524a9ea5a27d96b123687a76508b1c8d5e14b494ecaf4590915f4b4cc2948d4ac3d272b16a8d8952d55e20c9387c5c5f86d2345fcce5a46c41c3e7ad1)
(k 7 10 0xa926c5f9a22fe6a90a2d1b0a949c3c90a86b1849a5450c934ec84e2af13a10649c3e2e2ada2103211eab54588d1459785aa0d628112d4194549a5424d0224c9522cbb21024a554a2eb455eb7058c8d5e0bb3d07d928af27cbab15482e84f986919a9ea9d05d57ac642cb)))
(br 88
(k 7 12 0x156f72bc84a425490912e2433f57d661a2a5871b04dc355eb71251659fcf455d1b2dcb5522aeaf15e96c6c5485b969eb33868b71ea52a5c80abd06c112a5493e99860a7e7e4850d13e14c4896d5227c9ea561b3f57b2c60896b0453b2d52ff1863061e0c14dc8c2252a5350d4089557492a2a4be1a8160a0d5f17)
(br 82
(k 7 9 0xc321e93092a434b49abc3f8c324cce24d1620c4aa4d5efd136459230f28b25e1a26b1e4449a2958ba0d5eb71a2345264cd590f58695f2f0d14dbde462467f09557a0c4a89587a4c142419272f3c824cf3414aa2e2ec1)
(k 7 11 0x7bc1c3f9822e45cb2cc14b8a2aae7957c345bb44ff18224c20c9360a555f171161869142431c1c2e52e57b2d3e5648915eb94a8b52dda245d0d1233913e24586a910f3dd562ac7bb0d6a17d250f76192671548950e32357c1c458f5232934e96309d12a8da5a4c4bda32357adc30d52186a98d899a7a2a61b3f1524fd2f1b27eaf91b2d0335))))))
(br 90
(br 136
(br 134
(br 97
(k 6 8 0xa8a1c95afc8c952b10e247932bb1325482e50b59a88b95f8971fc65aa5631b26a8c89793c4f99552f7)
(br 153
(k 7 12 0x27a8c9212fdfa2fc955ba2c4488f4c8f7132bf458994a8bf25455996f754c7425ca731841976a52327ea5c2797e993b85dbf4b74a91b08f65bdd520ce9910ea9112254bf4c8955499456d5d7e92a4c8952245d9fa755493c4392aa745cbc4c9827b8f7559352141f50e5fbf5169f04caeccb3f89923ccb8c96e2ec47b2d52b1)
(k 6 10 0x13ea94d426b1b54ac47ea0c8caa2196992049f2555e4bd3d2549fb2e361525bcbd760cb3f8cb54cfc32d525bc6d6323)))
(br 126
(k 7 12 0x17f334a499c653d029e53194f5172f172c313d4a8c317e9f5ccd4448579764fd16718c845c3dea5f963106b1d24f54ac5c1a434cf52a27c8b45c4084553d34a5f3f45d0cc313e2c269224aca6517337a86930c44a549f22a594584d315b18226c26999a2d7321)
(br 142
(k 6 9 0x11b11f3321e8d85fc951910f3d998448e2f746d86a911b0b931ccd2a09545cccaaa7b1b54cac508bb3d446e86954c899add4313d3d6868b44845d0d72187554f55321)
(k 7 13 0x9f13e61aa4a4a5427cfe27cc354a6ab9232254b13dd524bc45c84f75c94309f30ce25ccd45f9624fc642ec8b21e5e4f8f7618bb32d62a93ec942c6864856e45e32f517e464f55885ca4b214585f92550899bdcfa2fd73351628d9ef194fd34226862c4b74d52a0286c7093ecd5194f8a11627d04bb2cfa4491c50d94214d258a544c82787d284ba9765b0d533d))))
(br 142
(br 101
(k 7 11 0xea8b21e8d91643d1b9e9ac9b93d4ca545d88925636b126661bdc4c4f52bc675b9fa3d53548c5c9325d2de86286b726a7f9015ba65164f44aac429eabc6cf780a65532108d4668e2a29591880a644e9394aac66a11b4aac56e12f4f6366b27a9511699986f712a47ac5530d)
(br 87
(k 6 9 0x2eb4490890d0cfd4a9a21a24a895346a6fd9a9cc5892a868979d4a5688d17e854d4ad111a34a556e8314a09541adda323)
(br 122
(k 6 11 0xf7182950bb132a1a2d6e7ec842dcfd50d19224994584abf425686b75dc5c3de3213358c658214a8b116832ed6f0d034d65fa0ce8314a8b09534aed6ed1)
(k 7 12 0x2645baac43d6e3f4b755a540953b9ce3624a8f7b88761aa411e6096f0d1825bb44929217eaac608d1485fa254bf0fd4a90d92aa56e8b998fd1a2c102a5a271255162544aa2cd141ade1e26a30d5325305ef3b2861ee8f3054a4c92145c5bb450612a99083688834aadd763dd1b2a586a1))))
(br 148
(br 126
(k 6 9 0x2bc4598622cc39d8a5a375330c9565aa465a760d2814482be0e95a48af32e0208b99a04a188199c1deb21116255066185d2fc955d89920483202a494941a555e264812bc4aaedeb17)
(br 122
(k 6 9 0x11945c4bca588b9fd0e2e991215d95e7b933106f73f84a9a2bb4ccf746c1ccb0a5975a20952c51a838b8a591a58c5d76b7)
(k 7 12 0x2ecaf16e3895f1b1a216e692bd2a3dc7bceca1abce30708d54b2c658cb2dd195087bc1c2ed4257adda34d12a286f768b04439ee5f89f2c6a93e8a920f352dd2a4cc54a333f1524d4a983bde761354f9533318c2dcd25296245ecabb20e41e2e83152c3508b716eb1135418b191a7c4ca0e5ba555e1a43493f58850cfea65d1ee1749523d627d0771ce7e4f5073e9074aa359725)))
(br 154
(br 101
(k 6 8 0x1532c4c31254696261aa425c0fa8f58c6c23d62bb5488d27a991024ca1c40932951599f9760ff3f57ac61b23)
(br 87
(k 6 8 0x2648d254b11327ed8c2551a5888d112b13f6c683097a048d0a540ac56e234254f738c1c4aa644aadd5723)
(k 7 11 0x464c312e459ee991ef0711687adc61bf41767ba04e22ae8bc6c2ecc34091742563254789792a43562bb11a58c5d6e58cb1c3c61aedfb491fa1ce1e4bd2115244ac44c962958d854c95ee12a4fa6443612b13dd0611b4346d3b4581f6367ba7c4f64a7eaa42c6367bc358685031c95024c822c9f8c93d4cc950706787add064bc48e5f072944bd02b72645bac5762ec265ee9f2a586a1)))
(br 88
(k 7 10 0xb77ac846588f2143fb2e4aa9196464fa4fc5dadc2667e0953fcfd5ecb16e4295e0ff3f65c6eb30d011f3f65c9552ff04ad0cb7a491b5489d17657db42de928cd364a1fcb743cbb4ec8c96eaf869251825264a90d0c57976b716e60c65eb17)
(k 7 10 0x2327ec84658f51dccf0d1fa2e8869eafd4096e2dc5cbf6425fc5c16eaf15e42c6e1a4545fc348097e17657a0cc390bf62e464232f72de2ad12365d8b75790f0d16e455a2ff0fd456424642bd0661bf4d65fc5e9aa5))))))
(br 104
(br 126
(k 7 11 0x2ec3d57610a9348449a555e9917230d5208db1a549d4b44a93a9316327532f55d8b1c843d5124ca555f351322ecc10caa9176933d51a3d47ad1c4c887a64a96197e5ccd4978bb8ba4d3a2dcbb1522dd76690991174dea6b75dbd44dca3c5d76932b245d561bc5da990649abd2b1d)
(br 122
(k 7 12 0x87a5c2761ebf2bc7b84ccd41c5ef295f95e04e9c65207b89f2161a766a99094bdd3a45c7bca5328d5dc1c4353621f174548ba2a9b52817ea112aaf1325fa96867f087aae954c84accc4ca730f52a6e3ac123a2644591d06b44a532f41a94456462653d9490f8ea555e21e8ba649c831c3e871d10e41d1723b0f4aa3576b7)
(br 134
(k 6 9 0x25eb917e91a647b97e3dcbf8393335099a4c90abd3260c744d65e2e57ef910a4991b3dd86264b925ca95f96e43c8b21e6b2fcf7609230abadd072f3dd5ea5)
(k 7 12 0x87a5caf09b5f8a16195f1b0ab8d61252a8357adc878afab9571070f3584595e15754abd2737126714a8971fc4ba4d7ec11022fd298381269554c7424d7ef9608f7214bf1eec308b5c987070a1c751623a8357adc50d4b949432a4b98e87f0c73311d3fa4d7e50412b4fe867f4994341987297bb054b15))))
(br 96
(br 126
(k 7 10 0x294951862949549d2c4a8954054a9b12b1108b2fd4a4cc4cdeb2f4ac34578ea4a511328419954a294af7a84995e8d11b4593630c93a5a94f225a7a9269d126a55f9113d45655e475ea1724558cf5889cc8888eaedea2536323af557a0c578a0a52551ea81878a49eb415da4d2b17)
(br 122
(br 139
(k 6 8 0xa507f3c84f9fc9b58824d6e476867f4aabc50d4a5f9621628eadc889628ed0d2abb0b71e44e932bf4587914abf09d4dac5025053112f8ed448ed0d2b0f)
(k 7 10 0xaf4cc4d89b8ebdc456462c499ada1bc1fd625d9ea6e222867f1334ca6e3a952325b92f528b292a9b2dc7f23333588bb3dc499195289797f535bc3c2c49ca95360837b97ea513eb18ccce3a2c429cfa5254a2475754483a5f334aa6cb71623dc7b9633352c66230d))
(br 134
(br 82
(k 7 11 0x1372309babc744dc444d8b79c9234cc91a3a88aec4d92ec3548bb30c2da1e44666838cac412b11999115d91949afc4cc8d45825d37231764598c4ea4c8da1ec354899a2c99a1e835b91123a9d06d8daae99a1f65087a665b1b506b18ccbc2733b55d3630c1369d99a4d52594af8c97918699aa499c6622f7)
(br 74
(k 7 11 0x1fc4f4ff2316e498af15e9b91a341f646b103bb2e8e09b4c9635746e46162852bd6e1526f26c2ae5ba6e6e9949c742c5524cd6e3dc1ecb1aba8b632ae8dc8c58a365bccd3612622e66b722c44445174bce626d0649855cff532c6832ae935784096f53257632da55e3a935d85ba0c83aae979518ea4e1e0ee6592688d449b22254526a90933f8775d93d45ade66f9)
(k 6 8 0x16e5dc74f90b78e9f217292c7443e2af949afc4284ce4aa949bdc8784d9a492c243f9f6461f5f22163ab1)))
(br 138
(k 7 10 0x12b23444444c626e4625d867d02dc8eae176b12fe672d13348e320fb294442fc49bdd731d54823493b6ca5112624dd731d4acac5c8935484752abb2bc509625f88d4752a7f1524ac3e8717119588b1918499970f94887ca44cd57549230fe934ac76560935f92b0f8b85f92a5dd5c4767a0b73ba6cbb58ccc16e5ca4d7e4ac3df29d)
(k 6 8 0xdb1926e9287bc94e21274b4ccf75caa4aba6e38a548c9264645952661d0d7650cc38d85caa4a1a561f17)))))
(br 126
(k 7 12 0x24caf09358d5e950bf42842c855e126af4aa6430c935491612a935da94b0ab221432a4d4a5f865c6caf4f849c54579332ca5bc6c596369945a14578b716e892fcd29512d4b9161172d5d82da2c858da96422a48b13a61c6c49aec4c91a4f88d11a93548894aabe2f1d242126b2a2b215786930d5222c5d91649861afe2aa95282962a6522abf1261ed47a1ac6998ab24c991a50a43c31c6d3337a252b11)
(br 134
(br 74
(k 6 8 0x2ed268f058d44ff1107b4d6222bd6f4f0854d6361fca98888b15749abd6e8916e2ee221fcb749afc196879a9352dd5e1334996ef94e852d053508b99a431121e2755199be55307)
(k 7 10 0x4293e90c8c91a642327f65ac4658ba4c97e58cd44990a24d6e058d56672f3dd971d1265b95743c49cce6a588c324d7ef90992143de33112dd1617f25071a0a6b07116b71ee4592661a145f88b24cea22cbb30cf744c4552a5))
(k 7 10 0x45d350e22a50a153216588b5bc746596e26acb4fac4588935f93317e935bbe4444b74593e11630d0b1b0c39aa2f07116b718627cc33e89f30e5b1154846e6abb27c909ee4d5214c90a5ba2c55926067559171b42899a2d6e46c5fccc5d92661917212672b88aa63aa5))))))))
(br 101
(br 98
(br 127
(br 124
(k 6 8 0x73a1a9c4ad4e84a4c0ff3d95b0c9592539986f709b7bb0430e322967d8fa4a1827bc96761f4c342484c949294e0ce3cc3d86296a92966d84cf656a3)
(k 7 10 0xa71125cad4a32c455893878b57b8ab1d429cb5829a4071339a60a43c31c6e528d51cac07939a9c7ea429ab0c9a921a092161c3c39986f74087324c2d5571b286f72768d89e9a656a309ba6dee8d8a395b0e2243c878a72ae367313d46d4e2429584324a5b9f9fd36c30891f49e4f52d9088548479a988dcf52d0fa4a67a1d65b4b95a8d62a9))
(br 123
(br 124
(k 7 11 0x4949290f45a8c54b0c589524554622c26aa998b0e1f4313555a224f63228c2ac973ba7e4589722c9ea9928b10f2a0aac4a916a30a626c976183c9d4814588f13d1937aa61b3304d95645aa486a42af318b12125356b54e1aab10f157099e93512e5386aa66613587a1b33147a28d23ec943e8da156439b42c487b69f66a21cb12ec25472b)
(k 7 11 0x2830f2d42ad4734a8c5c8de5a9172115658972a994618d6a459862ac34916a395c3445943163331223e84d9167d2e89140b0c4092d588912245d20e9ea05872104bb0e86069175873d4b6673f548b528c54b0c1a56a205871b16a5c89b28c5aa55622e43792a4dc6f4591e6954cce1b11))
(br 131
(br 124
(k 7 10 0x1092768b54a4c22e56c32a6af21e469053e87d9289321c2a4bb318484588933c3d8643c3eab288d041126722e1ec3297259da8c16d3627a4a99d260de794249f0f284a4cfe0bb4d0ba174f33d0f297c344aa42fd4582547949aa49f2c582434929f4aca8e1f5099ad55292b2869e4486b2a3bf54733)
(br 134
(k 6 8 0x2a43f879579468d1524247957946b124630e4e254499464a916a999c44204951c51b9c8579468b3c8932749f06f5796a9521e8da2d7305)
(br 144
(k 6 8 0x15eb92244f986a90b54a88945c1422d6a4cd1148c46e6a7eb0d5215631d4c5ac8d5e8113348d524cd2915e54c8e7a30c558de51cce5ab1)
(br 149
(k 7 9 0x414b122c0fb292ae6391abc1627d224c611a711561fd627d94a8c4e9165a892a0a58e46635783f8cf290695aa4b0516b1151a5428c84abd6243c24cc387cf43f95e518919465d9e85a9746fa6ac6522669515eb107d61a8e22a9)
(k 6 9 0x11b1633322c948c62744953394a35820db09133949f562a312946d464243192714757949f646af045b0c27cc32ecce2254cc315f2f4089f12346cfaa311b4d8559f455b0cb55192357d3562a9)))))
(br 124
(br 149
(k 7 11 0x816092ea70952a55658ccc27a3e9e54e5c819d2aa7608424bb3d29a978a722d2b0d54a4c0d293235160d2930c62626949a354e16d536d7150639ec4499a8335414fa10a214fa4d4db3d1262e8ea5893524d0b0d84a8c8284dac5210791748ba687d176233d548790c63ccf48883c9a69a6d10b0d0f2459f546c3)
(k 7 12 0x7ea1a0d25d3f5419eaa5260fe234be9351a2c242534fd4467aa945b0c27a305376d5395d3f53b22a9a95f82db41735d9dcf51618628d2145d163229c9e9faa9116a398d0c4f49eaacf22e44d5119eaad2a12aa72c58222c6190252c8bb593d27b1f499e45590d49a545390d4dac552061cd5113a91a28a9897c9899c7f49a2d4733))
(br 134
(k 6 9 0xa90d226d3d1dcf53c92f1e4955ca344a9464249526d52b114661849ce40ee9d49ae65615e4e9a4792e64705)
(br 84
(k 7 12 0x12f484b0a4a22b2b0519372ba2c969a27ea2c967ab127a9093397895a4b3d3f58605d4d5372518691cf49aa6695a474d58ca44ac95c8424a6d1f53627e57c945195f2b48ac69a1a4b14cc4acc62c67f2527e2c656c30b195c244096261831ac4c39f861ac43a91b30cd2a3959f448c4bcb1b1cae4a25e58cfe661632b8493f0fe45cad865d9e9fb11)
(k 7 11 0x504b1ac448e8297a7a48c1e4c63f8cea34683fc8d632908916a69126b99ec444f55d579824c56a4e9639188d1f4889a54611aa0b05270509d1868b8292308bae9294ecbc244f54ed04c3408b54f56321)))))))
(br 90
(br 127
(br 89
(br 123
(k 6 9 0x1114a44963210246c661f3505493325286a9c666b1b26a3d53224a94a6b0f1ea9ac651a22487d0c87a360a234992ac55aa63b2b)
(k 7 12 0x27cdc9aaec5088d4c84c9431d3f450cd6b31b12b88a3a4451510e3fc8c88a3b2b5d85851a7f2869192392cd4a091b2b8792b0549fa6f458e61128d3fcf636950f548d2b878102a93f6768b13240a7576264265531d3f6372111a2849d9585c913431161fd3a22d1b2b878254ff433f442512508871163fa3573358dc148d8549fa571ea7e9150246ca94c88ca752b08ea2531495199ac6d1aa3))
(br 84
(k 7 12 0x15323b2305097516c31761764ae1e4ac5d8fe45cf6368d3184fcd24c91b1b39a541194967e5b8d98624b3f11e8e847c666a12b259fc6ce61259f92595a3c735dac421e8a88ccd6368b61bdc3de76426462970919c9e3dc46c8c9ea331b318a58cf232471ba9892a330f21f3b23a236334b21ea5c6d1653458902254d33d102fd48c205fa8ec6e4211a7d11b46a5430d168493d3389ed2e360ceab7bc7656a3)
(k 6 9 0xfd23a828b74cd4c4648dbf50246532a3132266322e5fac3132b1aa69193d54c13af54f577235b851c6dfa07bd0e0a46e3a4a48d976892e51a631297aa3a318993f87f15c6746a8e5695)))
(br 123
(br 134
(k 7 11 0x11ea91672b12b5c895d65014ca321464b9d447ac44b91e3954d1c588752c55246c38aa5014ccd42a4c68d8a96182c51ea9999bc3497295c142548b9384b916c3548349948b0993b916c326eb38d8992e47d0a34a8751352e264811bc75458b147aa66711)
(br 89
(k 7 11 0x53484a0e5488c9a47b2e9194ec94549197aa644aa0e8090720f2b2c895c1dea50d4b2962a47195d1e2a2670740438c566a8d12b2e92b4068e24aa923280a666b1d1358785d205358d85d49d3524a43e8654e4e8125221f354485d5ca365705055aa4d2116488faa9619ea2a63a8d8bb93d1f66b2512a449224cbd68711)
(k 7 11 0xb9929eb111434d53b05111405331d1469988ea666a4444ec168626aa343c46c551d06f43e8626a8d1124d6528151c1656950c3115a1a665d27e4aa3450e562c4c39a96342495c566e7d9280c39ea44b91f686122a1122950ba3aae49b9f667258882991e25c3e91e4355ccc24b1b4cd539a8989a50995a8c404e29088a85d87a228b266979fb0e3aa9)))
(br 131
(br 89
(k 7 12 0xa910d46d045d93213a7f2bca32364eaed1b3513a7e89a8de8b2bd1a4ed231ea2833b54dfa51c9dcd47ac8d1b75518fd23487a4e8da465d1532b4d67a266fd90ca43888114248d46691ecfe4f486d04c354c443fa4e274af46892d2c13b5f3d9870f09d5da1e57a342acb9b5c9e56504c31128d08d44db4939a49aae63705)
(k 7 10 0x48c2528d33899234fea3222919239a85dc8d6e415fa20b532329a9057eb0d17211464687758932173354a849d3345a649385bac66695888458d29d28c2c5392c8d29508d4aae60b0d2465d84a99c27a90d4e36735593326711222c34583fd1c558992048d61aa7350fa95833a568d2c61b232124590924a58e7a7d9588b86c4546a9))
(br 134
(k 7 11 0xc654a8c9515217254d052a256a951a340ef2f2829f9773d358959c4b3166a95184696e3f953414aa644e8468ff594a84ca344cadcee28ca71dc9554ac459946548c32c4a39a96e56c28d739a96f3d8d8b112a58cd4b7999092e4ac976990a33a8775893f46e7aa991c7459895318b33b8814d451d649a89d0de8d59ae656163490ee4aae64705)
(br 89
(br 130
(k 6 9 0x3d502524d21dd72205114d5134323a275860c6af1733546c8c13a81a082ea84952b2224b91c66a9d3d8174fe9d61892ca43b8de890be37ae51b2b)
(k 7 12 0x54a640c6af1fd2a494f54d5468d06923446a5440a6a57e473d9288cd649ecd49d93d4a946817eca41a6561a64a7a9250f54ca8e9a045a132554a32690953fa327b152c39e93b28c957ec444693223499548892473d3d52a2a44f519548955ca345181cd64a99ea666a152993d6431d))
(br 84
(k 7 11 0x4a41629595c449492b12e2c52b3d88cfc4f6228b2660faa3959191dc254b19fccc30cba589091167d518b14acae2228c9e9624f4b19f8a395d36472513d469869fa22fd03b91331464e20c7430eaa30898ca7ac34584acc44c4ba49531318ab9998691cf40ba8b9788958c667e4f6431d)
(k 7 9 0xfeb116335091c951a234b19aca49a9ea1ea7f9ec44349621b48d448b10c68d918389a49491234a3547050c64d5463d458cf505a18f52823d5633d91898c8c9e89f8c689265eb438e91910288a6a5bd8c8aa7a2249d8293d09d4f532f58ed0c27a44c46864f66a8cb0d1721)))))))
(br 96
(br 134
(br 123
(k 6 11 0x814dac48518695a344995282a7424c515357ca8e568d91d46d2b378f91529328d1b15251cae4a20c93256a34c85151d4adf2a30993e536b11374c89337aa66695)
(br 131
(k 7 10 0x26ca91514aa342ed322a4994684aaa4a3132bb4ecd4426ca1f66a26a7d7a87f1763fa64a94aac458c20d632713e548bb58ccd2b1127620c88a4aa321e43d2551cac7e90e38ccd2af904eae64a12aa3274a9c6d161729d2358705)
(k 7 11 0x51963333d449a362c46f24e66951461f49328c1f502505272b08d2c66a379024d4fd49ccd2af907c93a812345393a9330e570514e588992c4fa4687aa56a32c45d962770ee26d62a94e897a82811528d152b10f53e92654a652b23)))
(br 124
(k 5 7 0x92c1c2e495a9d2b0f1334a892a8c957f899c649987d51c9420ca39292599a560efd)
(k 7 11 0xb109909ed05471117631ac60e133350635047b9ec444eac61ef50fe24e1e11ab9928a317651bfc276822e51b0f4584ec3d4f051ea2755d24f25146c382846c5c93b53458a361c1448e4e99bd428d1b4ce525cbf66a9f092986b17f8c37b8255169313f7bb0c61ac61e24cc3475110809f546474a0a668d4acd44cd2b07094c954611f2533145a4a8d4abfdfaa9)))
(br 126
(k 6 11 0x61a4b354450513125d2af909d5984f64a95033916a94accdf3070f992a36046c6e0ab34e87cc948e8957c87911b50d4b8a8f99ea551a8b08d8db0d52ff)
(br 130
(br 78
(k 7 11 0x12330c8b27c5b91b9a861cd64eb3049c9cfa45891acdfe08d24e56b3435ee7f0939396e24c49d0d1624f073dd872105bc952a16b93a4c2352661cd4b707190d0d162dc8d0f61c5263fc8dcd5434688d5bd045dc945ba6b0925648e4e0bb3d237559a8670ba7fa1b0d670f)
(k 7 11 0x90abcff3dd0f12143d5f2715e0c6499672b167073e858abe4a2bd167f246b709522e1e4349aacc59cac92c8c458ba37bdc1bd254a9434593548d670f5790d3e446c92b3126869f22be1de870f59c94839fe2cc599f34387a2d768d))
(k 7 10 0x59a429abfc4a9217f92b7bc744f815cff23050eca7f92bfd66b12667ca461527cccd239e8b13e6562a4f9444999f22a6233d0c6599260dea97ccadee49495c44928b7a0c8ca09230df33889337caa499899a0e22234990feb191aee0e30c931873b25e4996f3313d1672b4668e0ee8cccd2b49bdc21d322ec8d9fd62495351e49508d2dceeb187c8d3b0d))))))
(br 141
(br 89
(br 102
(br 127
(br 91
(k 6 9 0x524465013ba449d29c4045892534a9d224953a7310a3286b1ed7e4644690b012da8c40446ae4955589d2557e8b)
(k 7 12 0x12a16d425ca1450a8c4e5250858787b488bf51d260a173254063a111a4a12a12ca13a812969284c94b99a9c422d422d850cd4e2424a1d2416e4a4142cc969222e12a10b613a6f072ab45ae49fa93014288ba133520f052542866b3d142a1c94a4c05468d1113d8a514a24aa19aa34b151c640f691949291e52a448a58c842a3572fd))
(br 123
(k 6 9 0x143352729a8912d693051359296a22ca4c94235294d692b58285ac36227b052c363a2e44dc344d9254688d5ad260a26e2224a8123492ce458a266a85)
(br 131
(br 130
(k 6 10 0x10d0b726d124d4e226c5954f9ca6a7150d2448927b28af286522dcfd1fb4fa4c94a1824687398b88d45cb5a4c04968e2939fa2349d22d6e51e6ab9)
(k 7 11 0x16a5092b5127c424893dd94928732bd728d24a22491808a4a266a43501aca9426cb79292524aa10ceb99aac44a95e5090915eca4f8852bc4298cbb468acc3438c65014954a2845ca024d64a8558c8c508a15296a03ea7a817ead6022d42367b393f52a1f4a526a4d9fa5ba045bac416e6a8ca864b29))
(br 91
(k 6 10 0x29d2521b092032311752a0a29492a34b110146963230a780c150b4921a2d85b9990d4062f3b14e92a0b1f12b11)
(k 7 11 0x46406f34aae0a2963a0b94062e7b1235c9cd1a44492c749291780a35361ec8d2ca58ce4234b150c2458a244f51ab99aa1482a22495054694a1131d24a80c149ec4686254912ca849c486ac426d0e0c28d24ab13193924b29424f6a114a29d6246a266a14258cd4a544632a309516a5c92b5925244973354690516a4aca502435014644aca446a3a8952a22fd)))))
(br 90
(br 126
(k 7 14 0x17f0d4943d91a132872fcee28d5f2910a5655f1d2924fc489a2449355cd4e3f0502ecf5722933b8cc444854a52e6a27a406429904a8378baaf16cfb499ea428114690a9652254890814894ab68912969f4927a9aae60b0713d484bf08d9eced0a27a9dc844588b559535f8b7358f8b946622ff)
(br 76
(k 6 9 0xc39ac3c2be6af71ef2320f172768fbfc46a6a5493d2fe4a445ee285117fc742bd465f851cecaf9193b2be3a2a49a9c6230d)
(br 81
(br 70
(k 5 8 0x94a2b073fd0d21a2a6022770d4d49ec15a28510f82c7c1c60a2327d256522529a9ed12af)
(k 7 11 0x11d10a21d423fd1121d130510f2ea467f8a48ff95912175a34349e0a4151d1533d4650d889a45087ba12af2866a8890915e50d190baa934ca64a286939a4509a24ec24526522bda2319f60a214af0d3050fa34c461a8104e9c64a808939a61a1c457c950d8c80d69f578d28113b34a2c85689012830d475122148f90b25111a0c348888942c7552a5))
(br 66
(k 7 10 0x84cf50d0b93445cbfe7a4d4d13fdee8d17e2e5ee3fcbf3de2a484bf3de1aa50b90d2a986c441152ad2aa93489e9eeb94687ba243de1a3de02a910f435019090d1572b7bae54b1d2924969a8e927869271092e67a44cd4c61ec5ca549f222a4a94a13f93552434c342cc049a90d4d55e12b41edb43a4ae44f4b9a4b451b05)
(k 7 13 0xf707ba352192a1a3dd1522e7ba4325a6a947b84094af78aca4274ee2469f5784ecc509508bf484f752822d5ef746cd491a6a2e6ca2e5424d49aae480a4b298f94353c9587d94852a25299adb6930517e4a919928a4943251ee712566a25457bdd1a23535095344892442dae51a0de8b16ce31f1a24484e975720e25ccd522af13549d225ca860a0bf8ea848e87d82ae423a890bab99acf50d466227b)))))
(br 104
(k 7 10 0x48d1d11a2353207787a657e7bcd47b850a8e5315092a6a854c842a8d1a23e484bf42a640d6a942a35fe4d5252363afd10f3f41ee52175253690aa346c141164ed32a92be3a2648eaa57e4a410b23acc351d51891a8c85435ee27c8512da8a9247d2d9491f2032d141234b74944a8e0aa5)
(br 130
(k 7 10 0x23452bf42448acd47b12287a143790f9abf51aaf07f37a1e1bca596d0f9a90d4d64e5752114b4949c8f8c350cd4e24d5211424d4a4d0e4a7f11a3fcf62351f9ac3d0a07146a2c1bcb76b0a72dc8c509229094947e1e3fd072d9ed6e1873d0de1ed4f1f26a528ba2885b7fc95fa9d)
(k 7 11 0xb11632315f3510a57c75111ee26a852dd6243c1fcb758c8e1a1574285892a9eced6e7bc363a9d0869fcb75890f436427b91d4550721f4b23b210ab30c8b42bdd5226576a512152842cf4a5265fe1dca5a42852be3a242a525622fd)))))
(br 97
(br 104
(k 7 10 0x2e417e999acb41ee51a52a140c544d51a3fd0afd1491732d18230484a925d51a851b05096c8d4622ea32066a27696a8e524b44891234a8c23434ab25d51a860ac51823fc5cc150a1471510a2354705a486090a26d470d147071468aa1af79d8bf4141165b3e8bf42a8c17305428ada6e809f49b51bde5aa5)
(br 98
(br 84
(k 6 12 0x8b9acec3892d1fe97a965f9dd4afd0a58b8b126e1f48926d353fcb6a596942a31254c61e8389b7f92f3dcbf868494fa2fa8c7fa9d62850fa7e82ea5a9ea8c9ec3e561166913626d565fa161b11)
(k 7 11 0xa525a508a152c151108f558fd4e852c8505102bf13a2fc2ec1542b5050cd51a2860a52a22a345c5c5a8692154614b0544488cd5ee9f16a519721359dad5024b49725aa352847ad4a35884e9472d828b10bab92945c93eb528e230d))
(br 90
(br 136
(k 5 9 0x38952a120a4f952b94640ee4593f190d21a6a258aa4fa56cad9dc8b44854d05730d)
(k 7 11 0x2620ff589f64a23a875caa44f8a927e1a20f25434fd8b93526aab2948927e0a2c4294e30520a4d61af73bd2441d3e43d073f5521255897f078b8918ee3b13f5493e3b94e1b3b20a41492bfd079aa320639aa8c94a2a8e899256839744cafe6a1a49ad260a8b8b8464999abdd3e4f50724aa312551ca454d2b51c7552a1))
(br 96
(k 6 11 0xa32045ca7c3e9722daa4136b1136a354a0e7b89f0fa808f75caa63aa5046a8d0f50850973354fc141733554882c9452c062efd105468b1172979462a5627bced2d4e92f4141dc27e6e9b88bdd4b0d)
(k 7 12 0x1fa8d2647ba9452a5c50882a35fa3fc4ccd496c7410b493fe8621442cb66a2429ac1dfb054e87ec1421e8582c348c8777ec854a8b0829a53a9f11d4283b886c84f745a154a4749688b3b88b2fd0aa5445faa9)))))
(br 81
(br 104
(br 130
(br 123
(k 6 9 0x7d17e5a98a5d16a62a7c1f56a810c150a34284c146929564214fe46d256a28e91d244894248d3796d658a69034d4e5a4a427cd645a255ea5)
(k 7 11 0x8d2944f6124f4fda4ad4b71434d4c51033d27a44a3656a108eadd2a225091a56a1a58a435514a54aaf11aa089eddc9aa3486d05164d446b165626a5d26a3051a7ea04a4a96a71f12a2851a2544d4f64fad42255ec518a2d4b650a34fa3f4b73142de5262a35222345b0919f53eaf1414b4b65789f42a254a07d38d0c5ac9c5abf45256a60a3451d534ae5216d1f4a52dacb14d307))
(k 7 13 0xafa993eb5054a13355a9254b50d0852860e87a133562a349924a2824fc1e5a495198a9215661aa51095a8af869fa4ec62c3492bf4564b762cb45658a3150a50cd51a13b2fd0a57bf5324942965fa1553151522246962cb4978694b4afacc354b170f75281c54af7038974d221e849a51a52c956a47c565433516e16e591a6b32d26a1a4a19ec3c13eaf9a9254b63e87a958b2916a4354a508b52955f1d))
(br 98
(br 84
(k 7 12 0x4d61e2422d4a786a16460a796d4c92a5b2b7f925434a6a1a850b2c95ff2d8bac441e2a9284da2e1a20f174dc45d3e15b2fa4b170fb23a088ba567d7f96e5a494fd05b9abfe3ea50b127cfa8ca428b93d034ad42ec267b0f9585294134a2e1b11)
(br 79
(k 6 9 0x13594a3444c14a51258289292b2d8b847c1458a961a69047c8d628516216d4a21a9aa96461a452a260a1259ac8e52af03196252c1e6a24a69149434d244abe0a1330e24aad4d252c3622f7)
(br 74
(k 7 12 0x9b1a422a969e4af91c5c8bbfc20f59509133503c913175789192d9cab31734a9412145c2bcad4a7914a895795950845a249ca93172b2564ba4dc71528b5525ff2b34c1412383abca18b8a12ac4e8ba0f6b57f9a4285560d25d878a17fa3443d5ea595ca44485914a8921e69958b522e1b11)
(k 7 10 0x434d23ca12b71079c8a184cd44487909bbf68289579254050d52496a0286d64d2a526a2b29aa85564d61e2925b26aaf1123cc854b290a53c912349094d549578669eca3939524ba690ba8d50848c7c48abc558ab66a8444a96422251f0f244abca3ab247d4a6986c1490a1b11))))
(br 102
(br 139
(br 74
(k 5 9 0x4951d4b4256b52fd020d6b74ca14949564d491ca60eaf1fe4d5024c883ca44a60f3546a8511)
(k 7 12 0x948d24cc950d4045b93b5a8695f95e891561c4d216a711ff254c8c146a8484883ce42fd0a3ed2483936af928fd112b717e8886557a6c2249b579c61a162a517e8513953471234fd44936af8084ae874913650d2726e73010b29c60e0c6594e307aa8452d6633509b2a3498287fd966a4e46326d622349b94c954281101468852bdfa9f))
(k 7 10 0x2bc5fa2457a548283191b3544446c1c4491d388a146bfd2b2b050d4d7e4048926a4da860a112fd464264897eafc538e244addfe4645fa253e20e41cc73509987a229b24a2d4c6839fe4f622b711f7fbf52b211fa1c4899aa0a4d51d4a844a949914b5327c194c64dac49c8d222cb544c160f0d))
(br 90
(br 134
(k 7 13 0x1122dd2356682529631707d2254b1d0893193e23444a94b18b8589f4692960a2dc4acac415126327c3193e26a529568798e3aa9ab854a2c9f12a2351e1329517e810a5a8a2aa935c5e76850d2295131f0fd18c9aa56474088ca054e4ac529fb171029a96e43d4a8b4488d083913179aa0a812469aa3a994aabc25493a24c63889f22e322827d26e652544a9a55311)
(br 139
(k 6 10 0x8290534c1c8ecc47e8254a93f4d3079d8409f49557c947ea3a08982a351d112fd57c0441d0258929264b19285b6927d257594260a132952a63aa1)
(k 7 10 0x495111ff1f0758ea8458e1e7f9254291d50d4c1565fbfe3e8883ea05428b2321c4850b10d6239c4faaf83a7c265161a4b111ea5548a51295092a69116898288b08b2a542ff0ff28553018e83891f449192255247d114abfdfb21034a3aa182a228c8929c48c9f53e11a690d3153fd11063284fa24a9d49c8d34c147fa231d4a8a13fd1114288c75532b)))
(k 7 11 0x225168ea4a5b2842dbf4388fd448af4aa7c4954a14a5392992a560b2b0d250883a5a57c9454a3b01528951432509557c060a15f250a52555f017ec5c116698285b23a829a53a11d48d1a47532af13f114a8bf15f2f4145787d88bdd4b0d)))))
(br 93
(br 104
(k 7 11 0x2468e857c3e6a136818aa7412aaf4c89aa551a12a8d54c697f8692be3afd0274b794a047ba351d3b8fd474d212ab70b740cd51d50ad42bcfe4d817556b92241438f9a556737e88948d6e2dc2a6977e96f1f16ea15a91f26c5b96d83a5a0635cbf4b78faacac8c1319294250791a851b05)
(br 90
(k 7 12 0x135398c6a91724ac14414fd4487fbf5728b87e9f4b9549431fe8aa3aa92dc8bbf52a6922e86882a1b491c501152955b9237b90f152828b14a5054d4b739aac8ba0a2c61b23839dc8c8a95c9353f52b4aa1b111054768650c31cd48eadd2a16e638b897a3cb747552a1)
(br 102
(k 7 11 0x287052322e4a57e96e50bfca18b750e4299925405fa25735143310879de923f55e50c9450a7615eb7828a57ec05031716e888fd22491a6c8b5788796e7ed4c52963333bc340c6ff9984694ac112357a6536475174468622c9924b171234cc356e2428b2525291b2510fa18a191c5c43cee18d4288ccc39a666a22252a2c9943455a768887357c5dfa95)
(br 96
(k 7 10 0x8e88b8298c48d3310f5ca031d5284aabc2fe4a777eaa44cc87a031d528a11424d572a52743fa1e958290514abf2221cd5e957ec5c224b98280ca87ac505919dd3a2bc9ba222c57e734cc829622c42a4c6af87c8d2a12aaf22297ccc3ba5e82c8d4b0d)
(k 6 9 0x2a4a508891f354ac144cd234e891a235122247891abd33354a8772654b0d14a4691d41482a224ca5445a96428682760a8d1162248d22ceea525a4d4ee2655e88a562efd)))))
(br 104
(k 7 10 0x414828957fbf45048d7f9fac511d235fa23c86adcbf528a562aa47e8774c87b3f58a9d2529a9fa247354860e08bb6c1e0a1163594c459a67612b355049ea4b2905c8d21a6b2fd398712dc5c8b9acbf687058fad482a1a286958e9324740b9acd4e3ea1c15fa12352c841ce524952d91a543898a4d5fa27e4629418dfa95a1c160eaf)
(br 102
(br 134
(k 6 9 0x8ea5434a2c9714a5c91d4aabc58972850b78e83ca6e0a41511b19cc4294a4c9622de3a254b90fa7188ccc2667a214994d8952643395f532c42550a57a7e0f23)
(br 139
(k 7 10 0x13587a84468e231ae487b144acc45f8ee3f6869189b2542dce6772844d89b4ad2aaf87c942bd6e594b927257943a4c151d429297ec04254a12e495b166626a82a144860aa1a18408b9829628512a234b75ccb4e6163352425ad0cc5286fd339231723d92b430b9254e6b5129a1bf55f07)
(k 7 9 0x5250a4cc949488531a66216470710583a66129474c6ff0c66291d38c452b2b2461332357840b1431462a84b9a9c145fa0216e7eae666ff45834ad44c9cc9ec8c349321ce6691a56ff0999a89994c1d2b21)))
(br 90
(br 123
(k 6 9 0x17280c14aba930d0a6434ee09590d531d4282e51d53cc613eb929c3623330ee41d3e202a911ec54664323)
(br 74
(k 7 13 0x1fa7348c2a4c69991d436475b20a7ea3b4310544498cd5fa8e9054748e98c18d0a4cc8e1a891527e96e9faa6318c52a6462a44761a9098c31c8d11ad91d4448ec86873d11131cac4f5162c4ee215119fa2e18d1f446424143167a8ec4656ff08591842c9c82c343fdfb211fa3f55f171fe2c66a94aa4e707)
(k 7 11 0x404c51354ad52b920244488aa58a4749f5cc8423a88aa49f07ea655e88c5ce627aa910a4cc344fa4307919ac928852be024048fa5683d4c389218098a4493552511485734345901314b94f8629a431a244f8216a64145ae61b0520262857b153e48c8118c4291ec5868398b72527cc5224992924050a88a3d52b1)))
(br 98
(k 7 11 0x88cac888b1429fb212230d0f27b8f720e465fe48def3521e45d21839fb29408869dc8b5288b10749642869cd2382a74415112964208b83c848bc3c8bbf40ba7ea2e423f62f43319070b787a230d088d0d172139846c349525290a7c4aadc87a428591abc486525289e90f95a1b110fab14286d484485ef230f752a221f563334783b95f170e28094b29445faa9)
(k 7 10 0x27c8693e46bf49187ba0b0d2327ec8516a5105434c64696e47505445fa950b7266464593e22c9f20a8d7e863234992dc41e0a8ea224c8c6fd4aabc2de3a88822cd21a52b110539aa35fa0b63dd1e4b9f4349434ae3a6f10f4291e4b94c87895a871d908897ea2d4aa9)))))))))
(br 97
(br 131
(br 153
(br 98
(br 81
(k 7 12 0x79225ea22622ab135549a33b11116e760a57aa236d5585594af50675491711959c442458cb6b20b11d65aa94266a242a5162234e335949591429dcd5f20712da7e46224509128b08b1f50d549344d4a93e69a2261a7188d6c2966a588a911ad19489f2a622445f325)
(k 6 9 0x1564dc3c2d49d215564dbdc29642214715f88f09aa757e469c6522e43de76a97c8f748447cf50d0bf21cd210e90db4ba24ab69750d38aa6228b))
(br 90
(k 7 11 0x528a92c5767b852aa48d4d445bf50b4922e17e91a64549fb412c61a2c4bf3de6b3b1528a8bb22e6aa10818b90d16317468812648ba43297ebd44842e8fb35116f5388b38c84395149e9a4acfb2504ca2c9a5dcf5523dc5993e95917271761c517191ee5d81a49b3d45aa61b11)
(br 96
(k 7 9 0x11b413e43dcb1428831f4b949cd44389b519631507d3454626a4da8c5dac4f786a941f5525c82e5257ca1d3a5290f252529f29a9365b51bf41631716288c353645c8ba95fa1167ba941f440a24b650a8c4dac66af5)
(k 7 12 0x9290af90bf498b7354544588b54976a505da666a2428b242bb528ab22c22d0e9d7cbf44988da088cbddf217e851ee5fa4e6a8a88b3dc1c5264288a9f4719aa8d4a28c42a6428d1a2a49917e46ae53b35146f97e88b26aab08b7ba3455bf417e949c53a07319d57353f53248c19c734ecd51a23431855a74e33552a8c2520e29d9aa8d1a45cfd13b354caedead1))))
(br 149
(br 93
(k 6 8 0x10d22a7ad7c5461a54c8c82a1a7ac3c4e89d12313b3551a35ead115650849c3d3a22d4ab90f54685cc447728552b5)
(k 7 12 0xc54446096a445730513a628931725a9eec61254350552b042a4e2c5292286521c622b5149828a531622b945c3c1270d2853a0e30d529ea03eaa62aa50e249d2946c1438894c8d0f46bd5a24348525247912f514249e4a545ea869c48690d428459f4898891150aa56a34488aa49487ca0b574990a4150d8890f7a9054444157e91d5eb67105467aa987894a0ad12a4f9abc958aa3))
(br 157
(br 123
(k 6 9 0xc5252b51251c56a0be928e31162aa42e54a152a36284f917275ac34518bb0c54fa8dea0714e89d23546f594b44928a3938a313a51c958af9)
(k 7 12 0x1f33d1113e58a4d56abf1822752d628b508796b1552495f212346bd45282da7e527cb15a231444529629faa913e278c588c344958af91fa3e58a4d48552b464ea30a35a8a9589112e488ad41dd52b1869257c9153d47cbf5a2344f9abaec5653d458445164d57eb559a1a3d52968868c9c68972fd13551838afd3d45b15f30f))
(k 7 10 0xb520a629115aaac599a221a62a2273548c14dc3c26e1a2d425b5755b153e2d4aba2214b5b96b15520c146c14f5314829576294213a4695b62d5deaab68a8c608a5629355a84b66ac5548b55987a98aa368bdc13677868930eea521a508eeb554820d43050909ef354e89d09ea346bd5a2bb))))
(br 123
(br 96
(k 7 10 0x136a13d45a91952c053322b3b2765c9362e49b1369d1315c93b3b8aaa4f91f22329b4ed4a26c27c5da6ca3ab8bb28d2550a360a14a22aa54dc8dead11ea5283ebd5461dc26d4aa90fe4d9531124e92be6770d)
(br 136
(k 7 11 0xa999c342e49ebd68617e9da33354f8929c47aa32ab157235983e93d1f49a1f47755a469dc95520f7270a54497222c3baad520833389a8b07133aad3251cce1ab52762d44ee6aa34f850d7e8b266ab1335f9569b052cee6aa3548a315251ccdf222c9f2a52f1ec5494aa305d5c96a2ac9b548194d2a91371c54a8951cce1ac5)
(k 6 9 0x3452f9dc34177234be1ef52027aa1a48ca9143354850d92ad4549424ec7aa2492a8654a864211254cee1a20a9f2a50d1259dbe58a1ea3e62a86cec2128d26dea0d6a56289f82c8da2a3)))
(br 127
(br 149
(k 6 11 0x2c5ea414b11ea5c96a8b16abb4cd1e204c551c945196a3460a1519ba4a53502a3345eac10fa21e54b054a2869aa328b116b31164f4ce1423ec9546a95a90f14d4f5f2971125343ecf52d54a8d8b11)
(k 7 11 0x55b450f2ec31552a31ea16251a9552049542bb46c15a2c10a3608f93446898b217e87c966b116622da2bf1f2172b50a94db162321928a3045d0c40bf56a14ba1902a32c583172cc5f83ca745da65fa60b45eb33))
(br 96
(br 104
(k 5 10 0x2944be1a82a147c94a24a95a360aa10246714ea8c51a666a2b291a663a8289a936a34154af5)
(br 124
(k 4 6 0x1465ca0a143158c92b16251cee1a9d)
(br 84
(k 6 9 0x48d354ac509744dac45884dcee5f0d2025c919111929732b3e8b98e8b10d6959372f86a9426a52ae50d9da22fd)
(k 7 10 0xa522247542b52325cbf42656a5251952bd4474f53f54a79143050b5959114d912274b55083494ab5284888639aa240ca5752a6deaa324a465fa28c588a71c49b51d344ed46fd7aa04519762c4a6a8e56136a3136b19d893052a8d36f59185a87aa0cb926d4b2f052cadea4753529676a3415170d))))
(br 126
(k 7 12 0x4643388b518f95c90b4916a28d8b11117409666280834e94f598ea65a2f51118c9017aa1a4650d035a2ca38bbd5024fc9ea2d523d42a49988cf56629481434f92628c8359164da9511978f94467aa9629312036121a5991d4455222a9d7cc64274857ccf5722e4a91ea9d09d9aa8da33b)
(br 136
(k 7 13 0x95aa49288ca8dea3d450d197acec7aa4a494f53897250c7b0fa135423d5124a4e2a3a6a7b2b4585ca949594345a844753d8ca656608b1a546a12e51917645a461c48514258cfa84a8e572554ad4459f22469b4ad5214244cac5b43ecf6561122ecae12a90899582d4d2528a94ccbb2ba68f94ad3b9ea2d46c5)
(br 81
(k 7 11 0x3d48690a5085469b19495437ac5c448699d9190fa44a43437a9294750512b38cd5428b10d4950a177254a51d50aa4948f524e0a21b3b112f5528b121a92a955214249cadf2c518a0a59cc347cb1505429353e492c1491a6ac55089d3148e9099a90914e388a79ca4a9d91a349189d13b238e848d3338a766a992baac86744932928449171d9ca95ead1)
(k 5 8 0xa59dc34435254292550ad48b8474e2476329aa2e5e2469d11a14b4306755917354ecbda2f5))))))))
(br 93
(br 145
(br 104
(br 130
(k 7 11 0x509725a94b2860e8d0894a93606715d4307095bde5284c951aa31362a2349ee87a8c4489bdb54349507948a384a851ac110f97a3a28c9525e2263aa15a9171472d0c1448f34b2ae9f93620c6750bfc7a94260c3d1ab7)
(k 7 11 0x609462349788d51cd60e28c4bd028eb062a9d23a41c83a748389d4761f432025192a9b21e968da43e3ab74c89abdc7b89d87a649289d26a8493b2587a8c2a91d9f9594f50987adc0f299276964b52a4948325a3ca543ca5a849ad4628c95a644e89d245321ad47357bc1d1af5050a048d7b8a909d409c43b91e869ea8d8389aa048f8f77aa3546284a6a7b2921e84a1a28dea8d14228ca12a50987c756eb5))
(br 90
(br 131
(k 7 10 0x40480c14a893a0d258adec72516e504e2888a520a8d2c4ef0d1322656219a86a6410d423353335388691dc339eef546866a1b512756e950ee08da09634b8b92f2344aac6562348fd0497c448488f3bac61aa90fe204991a48894acd3888115238a9454a66821dc7aa8c348877aa651ab3)
(k 7 10 0x212b128552f71627ac5c2333f54c444f52f8f8952cd4245c50d1ab37a87bbd44a9fd19232a988a644a9662ce4a2744d56644553098789a9c47aa3488acc50a22a97ba8c929258f9422851f22ef54a925548274ef0d22250aa48ba1a1427f0d28724a869dc525621fc834cbd67e4ea561eb7))
(br 102
(br 89
(k 6 11 0x1112940e6af9aa34888285630743d294664a2344cca4a6a86c960eb13e896a347f19e2e2049a8a1929ea32ac47a93592a3612a3)
(k 7 11 0x4449ac1c83cc45ba0f012561434b8393920f29265372509b4c88925eaba6d822121c5329b2256e26b2f16e57ac60f0d135838694a4b9928a34350710f95c44fa3fc27c1c26a50deb41253258792583cac5656e59d2f83c35323d53926a1a54a252f54c8a31eb0f46c94408695293209bb1ca535252f546c1c4dc462e95))
(br 96
(br 134
(k 7 11 0x13282a74829334081fc7accecf414bd329504acce824ce5ea503bccd2a28c95147579aa0a8d13a04d549f54a5144cd5d334a89d266957aac44c5094e94a23446a0a58a74a53b89316215e7d97a955208144852d04b1a4972611628e92f28e827d126505577aa652b0f)
(k 7 9 0x414b69ea8e9724548e962f53e84dbd53243d25404b908a58879262892e51b0514a4b5322752d58bd62e952324d9ee2db258784a937170f733a5e24a8096c69519f44ad724a87fc951924b013ec754aa9))
(k 5 6 0x10e7ba944e95216245e0b074aa3c1ef1959883a561a99)))))
(br 153
(br 127
(br 102
(k 7 11 0xc112a2c5eb111f28bc1c59c946087ac5e0e10951ace4a8d1ea2e4a147cf56084a9732b4f458bd62211e51932952ce4a29450a04598f58ba34b104d4a85b5cbe60f351ea599f21213e4d30711e45d32f5458f960bf47ca4a107074952ab7)
(br 90
(k 7 11 0xf51212fd66548b13d51e2cca951c9468a2e22d25548a19ac1c9e88e963251733d9a8459624757f2511e51cf553111424949ec452a47c8ea85a2b722e11b3506968c763e08b33ae62228c4ca545984bac69945c8446b45eafd)
(k 7 11 0x10734458a2e254bf45b048393f1499ac5c1472b4a9531d60a9417f1720e92be52a2cc5fa431d10ef91668d17e2cc8b90a948f84199c8f3488f19d26955c826a7ca562e3e62a8ea4c2553d4682deb2952fe3a2742ace62745599d26957cc7da2fd0a509b8ea64b14a860c74838957ea34305079a92145c12645afd3b1d7ea65a2f5)))
(br 131
(br 124
(k 7 10 0x4249ab4421cb124e6ab912ba287726a935ca54389254e8830633b9952a0932e90e9d0ab3b8d219526955c88724aa326a92a742764a8b89d0d2a3122ab8fa55a2fd1fa0ee9d9a875448a289d9ac640eb114c9354ec34e225ab70d2a3274ca133450e24c88d2649155cd5722dc5596e771fa6910655c452acd)
(br 136
(k 7 10 0x152b924a1c5722fd2f17ec11065fac61aa521a2c52af5172929ea2a445c84b1a685ba2cb3069458adad7354ae12a99e9355442dd172f2c61ab5125a88a513295b687922d2225b210957ac5c38accd24349525a91978608f30d2cd62cd)
(br 148
(k 6 9 0x9d2568ba54455198bbf41c5351468d7ab44588d14d6762fd2122a694bcb150921294b112a8d242fd7aad47aa2e4956630446a6aa11a44cbd52acd)
(br 88
(k 4 6 0x1425cc54cd0a52dcab3bc345989ab052af5)
(br 82
(k 6 9 0xa321a4d6928c9ea830fd434f5418f51ea834a89320c7a9fd7ec10bf1529ab062a11941cbcbf8689517e931268f9a5fab909a156773894929298d652acd)
(k 7 12 0x10d389fa9d0bf4eb045f9464a942b50aba490950b342fd264a8d12e468972957e89ac7ca15a869668b533412afd6896b41096a549d6899b357aa64868a37e92a027523355192afd12af56884ac344abf57223ea31fa5ba6a953d56a0aba4a32254717acd59a8d))))))
(br 96
(k 7 14 0x1733545c4747d549318b8474622a8b6a945c40b446892a5cbe53b1503e973354987726a8e9f2934a851c742dd194d4ef2f52c3421a5cbe47cb450e4d4932957e45d0d21af9345464ec9a98c7ca4c7cc7d114abf42232b4a9351fa81162774761a434b92564d61a957cb348691d4452a09951c75a2f5)
(k 7 11 0x1114aad47cb44cd0953e5a24749dcbc8c9eb115aa2c5f9722344abe48168a744d4d18e87cc7c66a4c23a9d68bd5fa12afd1664f49fbd52b4aad44fd2a2e4957cb36222d4fd335254365e990f945d25166b52b24d63a5091d4d49aa35ead14e8509ea2a622b521a7c93544566cd84a8c4452a5091d4662e162778682c49d3bc34274caf9161265254467e4953a956688b25421d525191f4a91d50ad5a2b7))))
(br 131
(br 89
(k 7 11 0x1f29d0e24164a8d152389092a49921a71a089507728450a666a889c4f60f7051eb251ee710d27aa551ab50f92c66a05aa04f729444f94a935296afac64a11b35444f938b343d85aa4acd4544b51546c16be1ecf905d46c169619b11286afc161eb9)
(br 81
(k 7 11 0xa94144694b0d3d41270d132f5a08499eb413e4415268d928631eb4b8ba541c61a4e50d9287126b097c911494559353e697174ab344950d38911133350f67f0d27aa352a44422315b190da8a1e1a5ef3b0d288aad52b50b53d6522d4275ea999a894bd51a4d5f22d4968fe950a12692a92a360ad1)
(k 7 10 0x344cd7cc3c2a6923d4b5334e24445d294b533572ab095829ea157055c917668a11829512af56898c5288d4a9251257c91a958289d21e5fa944253af910587a361a505ea0957c8f9a890f9ac343e49522d1b055c90d07f4c8f746bd446c15a293)))
(br 123
(k 7 12 0xcd2d44a95220a8d2a47ca75a266a4c12acd49857a5a7aacc6888ea559a9392a64548a926a82a3b25509ea454f50e286be44a9362132546c15a2a314221a8d2555e7a91508d68c168629505172505090daabc953a66be486a2a4dc8eafe4a4961e9522a2961aa921a7aa0ad149868c544952a7cc34345430523a68bd546c1)
(br 127
(k 7 10 0x66bd466a4c6899a8f14a1ed6a0f68b3e4950b55092ab366c4433542295ea1254452af508d4ac144951143d2acd49b044a892a560a7a8415427ac44415428c9eb3922e1c47f88a54a889d2848d599394ac959a47cf5232a89525452b11232426227ac956aa3)
(br 96
(k 7 10 0xaf284a51354a93550c142555e50b3482bd41728d8299a12b0533452962f531d0c2545c96d4d52af986888a55ea4344d6225b53594a544abe59a224a10869dd1ab911a5b64a8ba560a9309d8b9a2254d182888a544abe59a26541345ea1f2933d61aa3)
(k 6 8 0x5092a59ad42552625566cd16624e1a7a8495021ec5f4aa4d9a9920a7a8f54e917494445664e5114950309668814d45992b1110e9d1359c9294d64a88c256aa3)))))))
(br 89
(br 145
(br 131
(br 102
(k 7 12 0x29452a6c4094b273dc52e0a4250252a8c24a86a96762dd56690a10d6559166a4ac4893a939eeab1469b828a324a80a14a112a92abd4b530849ee4d9fe228294a25729112a551a7c21dee12a82a6d5e49c84c3d6e1c4829099ac950126a55ae50a42484cac226628ca0292a949286b9a93695ca5468d0ab4284dccd17276959372513695c2546b1)
(k 7 11 0x938a52c61e9d2bc9595f0515e2648d10649656a5518f72bc5b94b4ac9da967b9ad1aa37a81c53ea514b5294b46a8e0ad10953dd5621a714f8275ee869c452e4a6893b94a8d0248495a6a429eaf71122750d38952a35287ac9cf72bc7121aa94c8216967f12b2aea61f50d274d240495ca49d4f9c60a43caf15e256688a9a4c950a15749265eaf7068c94f52bcb69d87aa126b95a8d1ab5))
(br 81
(k 7 12 0x528a93491b5b2029ea1a7acec2a68246cac95bfc92884a324cabcf5284a995bdc23ea51094689d8ebd67207157a9482a34469369d9289b424549054688521282a36562945260a8d4dc95eed11024a4692254a1eb17495622d494a3495912a557892a9426e4b294e8869ea92a565b8f54ac8a812027a8f526d2b92a34b1849fecd)
(k 7 10 0x12b1eb4b4f56a58c3c2ac54a872b5abdc528ab27b4124a9ea431d5a855d0c92a6d9a1ea4951955ad47a89ba4b35ef1102d9a2a520a9d12a1e54a12a5ccf448bd556234929eab14d829d226721a791370921a7aa4a9d2db361eb7)))
(br 131
(br 92
(k 7 11 0x1213dd4a1bd5e0fe3461e2dbe53b0d1fe046a2caf4ca566a4853d88ad45894521e99cd5f227cb188b345a9254e8a98b5b59ec4456a4956b4e9a4a525a2d63e8d458294ce222692948d45ad4389411e4f69d878932ac7f234717b89f0ba669352d7274e9ec1ee1e1ecde5ac576e6a5ad7352da355f05)
(br 102
(k 7 12 0x50912a99f228d633509d284f68889a90aa1409f2529fc9aa228294a7c9629b04091b179a90f1eb3994851a7c5a9167b88857c5df29526a26b4982869426223dc7f24ea8a6a46a7284a8d6258c2a73587abea394c949a857a252521e7bd260a8888890d8ba55f271)
(k 7 14 0x5291af514a46c14528f9868a4abe0a7111a54539264a911b29529351ef293e53b2507b13a509a60a3d505529521ee87c151a13e46ca5111a22bc1ecaf3e91a4ec3c9abde93050af82c34e24353521b11071236920f64693513050af82881174fe548af132f546ca52a2924c9339489984a4e71129829054a509408d21a54a7f094a9682277292a31134aa443c7aa8cf72be5282a364ab5)))
(br 136
(k 7 11 0x4753d414f6b504a9fc71464f6cd19b330711fd9aa3049547190999e8a920440cf5474122a7aaa23d6321f4b99a905a69091fe7a7b5a8a18a551d044abe430884a6d352d67a2d495949ec3f8a73d8a726b0951ac59b0f)
(k 7 11 0x2d44a56b0f07b21e0e28d84ca4ab8ff3dc756af70f79a94a7a857a94f54d52909a9ed42a49eb05046c3deaff5a8b12045aa944094a26aa73da744690252abc4156d40a6b092927aa1eff669412c5352a24e8b52355e2d5eaa508113540abd9a11aaf5aca457ca525335a48b1294d17ac147a881879472048d84a3a3d42e902a1828a53d484be44a56a425294694b0568bdc8782661ef55abfe4aa3))))
(br 123
(k 7 12 0x9914183b1483ad441d9a1466313551a356a0b521c1c92a821a60aa362cac1f4a4c95091ea8ca02929728f041bd63299669193d5010c651a321f5019ac944d51a4d4e3074456a2d40fb2b4643ec044acfb2558a8c219052d88f5a946908a316a8f9ac1d1162a7c4ae4a41c41d493b8a6a3a7142c941c64b115a92b14a1747d21469589472512d588b14ed2d9ac1c23e4a90c458aa9)
(br 135
(br 104
(k 6 8 0x9533ad462a744eabc99109348849c484a35ea20a8e9c55e2247d1a44b91241a94293053c90584a358aa3091106414e68d0d2955a8c528484bd517519052d4c514a4cc345284cbd5254ac755eb7)
(br 84
(k 5 9 0x8396ea512a4b884c1c2e4712564b11398959130951ad44bd41578a6a7b112c50a0fa86c2546c5)
(br 74
(k 7 10 0x8d21ab70949c60e3d4434e6710f539a35324a44498c7a9174ad5e8d518691dc4cbd445cd2a30f58b8c6af5bad41c60e4ad17252b55182becaf51ea7123495a6d322e49913a579295aa8321111265eb175bb344e929578b11634867a1a59b114288aa83175b88ba248b9e546c5)
(k 7 9 0x147251462349d146895bbd42747aabd6ec518a4d858c44b77ab342c56a6682bce292ad54619c84932af0e2b53142bd8a2656a7783840a0a22e8157946c513a519052bca34486b28d32b50994db356f0d))))
(br 131
(br 87
(k 7 13 0x1053896e20d1ab514241936cd10a38946c516a48941908b531656950f29f242a900eea596addea06b1f546a5628b50e2c52de0ad11414a95212194b144cb340fa38cd652b54f90d4144354a6310d38a0a4ca7da32716a46831c956231434b36422d41e4634288d26d32cd07d31a52c54f9520e251b1452ad43493ecd0c64c946b18682552138ad44a946c5069628b94a4959a44a4fa9f38c15a357)
(k 7 11 0x13e68952c51525449d4a9a22753eb5095295a245c49cfa7aa7d622544792aa92ae12a689a4cf5112527c953484fc9c8d2ddea9d1174787d1ea8f4f90d549a3095a88ba0a79276504b196aa49f0e61e52da092d52a0ad1095344be3451e4fccc5055213b53505a226b290d2d14fc9c0c634ac552425411a5a2162a90794251a504d2d12f83ecb5090a99693584a3c2d8d32911a13a717a8d2d14fd5d8aa3))
(k 5 8 0xa911a8e932d116a5883488d22eb77aad4c54a92531552a3)))))))))))
(br 97
(br 98
(br 124
(br 126
(br 129
(br 78
(k 7 17 0x12b4852512b9882e6a5bfc35c3cbf23ca5a7ca33189834cc63212b4c6b689946434d0a313e51ae63206f358bb3d28e4a13d99c649f86b4f845dd56d87cc525898379024654b5f0d6519729f2b2529734f90cec16c7b19d0256d3b4ac9b52cf24ae4251852cfd2712628cd252cad7f2913390a264a4294693f9023ccce3252e4b1708b878539730f95893cf49e93e45cc626116692e4348fa529e64b05)
(br 84
(k 7 10 0x2534b7fa4c2fd3605f2e61f3d49d8ca5a1e26cb614b2da4c2da7c978989b5fcfc0717fd2ca5a7b0f498a3a532b32d2e17e7fc947fa2ea70de4a5217fb2d36792629e93e5f89ec849d8bf9fa2f2513f43e773127a5197f29b6844ccb99c648793b536273120e4f5972932832ceb472429ecec9e97e4860e5190f65d345186f65ca6568b)
(k 7 11 0x19c7b32cbf24282ae451e561c67629e8b90a0a5f89da566f26cf2a51721d54221e2dae40da935fa85160bf2b9265d1d43fceaad136a53ca8c22d4a19c8b242a54082665d7fa9e6714f90a0a8b50aec14e3a8b92ec844f91f1311645d26bf5089fa772514f9dcc48ca0f2914747890d1d2938cad4ad3)))
(br 137
(br 105
(k 6 9 0x5ca749589f8ca945192e4592b2054b110538d68155892d950d1757285222a3a2e294be2951151d1e45d3e1ec47aac8baedfe23c8722d7ea1)
(br 78
(k 7 12 0x9fa2ca32ec23d4a4087123ca3175170f11668845adc538d6ab40895a1cabab84f916879bc5c9744592e87a06768510f4fd57958a5a8d3e2e47e1469f1733f0a3959170f9d854e1e2eeaf2b13b54d6587a2d0e276a9a7e8b27e0a16c8309f9397227cff51d2cbf8ba4c2fd162ec6d2a4b5abe8b9886d5c8b727643e9b314088f21c2dd0e5da044785f23e7e24d6b879475fa2cd2a1)
(br 84
(k 7 9 0x55c49d2d27097508ff43d264289325d967912e9595628493a58931fd0a24c7f11121a5d973f1439fa1e53434d942fe8e27cbf8b9754220f3f12628e2a99c3e7649c5dccf3f8894757c51cc616c973acfc1c676a6c3d968b)
(k 6 10 0x49d3f24ccb2141f926a5099cad3b32cf251c7b14a49ceccb9f89345a841d5422665290ab9a884f885296be2961eb92851622c22d26a50d2a121e853ca8c05b49a055a52887a2d42bb))))
(br 131
(k 7 10 0x4f90e5353355a745ca5cd314a5c9250ff90d6cb9998829c46997f2510e82ae656930b99084b9a65dc949eae6560875ccf47f925529732199a849e9725493324e2e61f3d415161525ca1d054b882c3d7627c5c94b0f51cec4851643c87cec548875cccd2e4cd46cb)
(br 127
(k 5 8 0x94a4ad34cc4a61e9093d2fc1ce1ea3a493d28e1e5514a61ea36593d27e5fa5cbb085a8a8e232b)
(k 7 12 0xa30a5518a91965ccf449a2252a8e3228d3d0cb45ca6633b1312e45cadd3a2e445aa4b79e8b932c4288b499970d14932d173151ccc4994288852a8451a4e52126bf294205565f94a9d14a50aec499110da935094aa3a490528d4e24c2a5262a6228727b0512688a8d7214d9eaa49987f1f48b888a12e4a949a8d972b)))))
(br 101
(br 84
(br 123
(k 7 11 0x972e95a2249722e9b3d0de4c4ea21f4d4dcafcccba06f25e9a5d9a8ab57e1b1929a9ac5405d98d347d9a88b1314593b4d9743fe6251131a6a76812227f8faab9ec8444d564b8972f8a3ccc4b9175f3783aa2c9b0ea973f8ab20ca1a6dff25)
(br 135
(k 7 12 0xce459f41f45d2c521339174d0fa44c498792bcae9a24d5a484a6c4d1715045a8ec212645c4e9b0d26a918634fc8bafa7614f5f4eeae8393b48c95a6a9189722ebe1e46322e765db08a32529da6c50d028b27694a4d5a2ac319173b8891320629c9724e57631364b926552620a71fe638f4092640d2b7f9e41fe5686cfc568813e9312ea2e9b3d)
(br 129
(k 6 11 0x129253252a694ab48ca422568b2973f92d3495937928ff9091326b2548cea0ba9feae56c645b4ffb0aaf2113e0ff3f4d92e4d47545c96be1165b67f254652113f4f92e4593f53c4e9a0de84ab6533d)
(k 7 12 0xa32be4f95f11684a7e9622c3f89e9bd175f26eaf911a8a129f9989f24c928a58f27f2b2a396e9a88a2c3a9111692544612979fc4c1095192945a7e6616c89a42979fc1c19e261fe6e1fc93919194542a34d9ec4e96ff))))
(br 81
(k 7 12 0x56a2c45cdca38c645d7cfb26e0f2b1afc0c9289bc0e321165d89bdc31916a395f0513cd1e068f11684a067da0e1f5729f024ea30d0f33d91879818588eb5127b091154f646a69e656113110fa215421b47d44cd4c61d49345c3c3c93e31a9a22492a574d1565883196cab4484291e49c24f750858c94f33d3684d65694d447924af73e8852243392642a843a8ee319e55aff)
(k 5 8 0x3dc5d24282a267b9f410f44e7a751ef0536a8413e26438891f60a26644e7e9f2e83eaadeeb9)))
(br 136
(br 134
(k 7 10 0x5fa2c4ae7e99a5c9eaec5fa8c51a7e5fb4c2a4b12fc9eaee7e1624fcdc2c50a3dcfda6fb25622e66156970cea31568b9393308f99cdc2253e5fc9da62943dac4ab10244aec11eab29d0ad30cea99fc4c27c7f17ea39383d91655c9e2620e850854b99c3387121e0ea928e66f7)
(br 158
(br 84
(k 7 12 0x1030fb4ae1e8199d0913e7fb4c4d956f7206879167b9627d29a27d0f9d84da76f71730f1a650c4d0e5d10e3fd0f429092e5120f75ca269f1ee84c3c5d8c622556ff36895d544f97e4dca7879fe630bf3190e55c4cfaa30871ee87a24aa0de4fa273b1364598c7d93f8993729e1e7ba1cfa17612ad)
(br 81
(k 7 10 0x13e87a2c43e5643e76558f4878b65590f2ea1418d0a34c31c3cff36ac422c87184ba1750a1170f0c655bfcdaa111e3ed3e4587da770f3fcbf31891923adc1c9bbecbe13f073fd0f5c8bf10aff0f74dd475fa2c3e8d234d092ea7c4aede7f9b62689)
(k 6 9 0x2eb3b58818e5643cf79da15725d142226819ed724247b589b4589420dab90daa1478b90872ae7e7fac50ad30ab4487fa7f133dc9d8ff319754217484a2437a055abb)))
(br 86
(k 5 7 0x484f720450a8c2fd1621dee2fcf73e87ba1e12a90a6c861e48dee13f90aec224ce84a8df715)
(br 166
(br 54
(k 7 14 0x2568383fe56839f73f4b8175733f5d907458ff4acfb41da72110f3fcce45899bfda6a310324b073ec7b4b90f51841cf73f69ac46993f15250962d383c4c156718389728c25d0ab90ee27c97838a34daa64af7)
(k 7 9 0x284b107b215621ee855ca5c50aec43cb942a8c4992b2ed0e4587bc9513126b94294524a4ae2a692e546a91133dd722e4b16983de2ab90f71757258a154625655a5c8b2261577f7b9628510343cf7aa895c3cff24a95afcc634cbf89a8d527d))
(k 6 9 0x21cf70ab4d5eea90f63fd0744d1ed320e34e8e7b88b127a3b4c4f9fe5fbde4a0ce257472571713f3769bec9dbde2aa3)))))
(br 131
(br 129
(br 146
(k 7 11 0x1ee8524c5fa6c2b4de4ad7e8b091a851ebb14a4d926284a547b4c152f7093589525ccf4ba2fcbb4cca6a465b47b9dbdcda4cc52bdcfa97109af854c24f74f88f06d509528b14a791f57ea30bf498814f83d85147cf43dbdc4b8bf4993d0d6bf47d5cda13e9748e6626b5f45e4214d958a59dafd469d)
(k 7 12 0x17321146b69215c8a9389f40da5f518a32fd42588175465f0bb22e427154d34388a32fe7614a7112b21f3138afc5b4e2a394a7451a4214628d3a548812a47956c8eda4a450952588fa16e6f4ed343aaa6afa7613aa12a4549bcb1a697434d6221e8b24c9f54a1427cb62de1e22d7e0b687a2c932621fa1eaf849d5d0f94a769d37ab62627c4fa4c971764ea3c1465b3a90f9da15733d))
(br 157
(br 81
(k 6 10 0x49c214694d4938511d6ae93296a20d242c8d257ba7c93850c95eebf10d528b69c445ae66a2a2899732b1725f85b66b292fa2d270f)
(k 7 11 0x44d3d1364f526672264d57e2fe4e44e6612642cf61e8b08589a6a2148b8688727c9b22e4af7113414b65a57e41436afe4e4f513999332668b1169f97e2153e5b7b85593644cb94999c439265b126899ee08549c4cb99ea0a8b87a745f90d4a67e20a7187858c945f88558c368e2c49ec4e662e52344c2a4ee428f7257ba5c24e4a4644ec966a1dd3310536cfd1e2e424e7aad1c61ebb))
(br 80
(br 158
(k 7 9 0x1a67bc8c51a662a73384c94519a628cd3558ad15a6527e5f9ecd345887abea3a2d77130da1b50a34c4991ebb2eae42ec2ec939fbec25cd328e132b9289734ca314617e63699ecab11e40aee264949588f5d97495a157357)
(k 7 10 0x7bc8c69c84ad85cb4cdb4d246ad890a66875ca7444cda22731226bb56898c4c89a2d3b0527e274fb908f72267da5c9faec938939fb4cda54c7dd1d4634c4dbfc7f88f69a4e6628c4991ed327e47aec3ed2e5193f5d8ff24c7f91e5f975a74d10951976ad0fb2ec9e3ee7e23cbf95a76af25))
(br 73
(k 7 10 0x2da432706f45ccc1c5f645c3c589722433f43df69728cad93a0f3251c54a13f929b5625cb4c45d337f8fb44c89ccc7dc867e2b48b4fe1ebb13d878bf0b995c3d3a2262fe4a27d732b24a9ebed2e27cbf2463bbec11d3e11d7f2b5182a4ee9fd6c908549633f92bec2e51e4957f2b69869a3c9f88795c3c485139fbfd7757)
(k 6 9 0x1f6870f74093eab92a745c858a5ca315251962d313355bde4b4d0b59feab3ed2b928a32c4a90de479fe4faae2613a699464bcac3fe667baad733d)))))
(br 91
(br 93
(k 6 9 0x43d462053a44cff43d5a932664cd198789ec3df627e6d2729291740a7423c8143d3a4867f4d89a84829f689887cc51944e9a0f24ec5c48cf22dcfe4b03)
(br 78
(k 7 11 0x4cc4084c5025ca4cd62844ce92814d89ed25170f0933f94645c4c24d3e5262e242536535321b178789f51bec9a845cc60a45d211591a67b134643c8ff3d889205364151731a6851a67190f2ad0f2509733d1024f52128d333ca6c26cf2459290ff1740afe4b03)
(k 6 9 0xa1226416067921e45881a275f84a148190a3fd0f3cd3492a1e2c4852862610b5129a9ea4a792522864b097d85890b3d09b3c9174d1425fc96066d0fb43d1243d0b0d)))
(br 86
(br 146
(br 129
(k 7 10 0x414bf49a84378ba792528b85b3ea0429cb63f86f24c48536ff3382da7c9322c4e9fed606b16d3a9f13b2e8d693abaa41fd0217cff23d4211e752044da94f24f4f753cdebb17e7b8bf4252627e461365f9e54a4ad230a54d943372fdfea3)
(k 7 11 0x2fd269d10224d272bf335093b54a2c37849cfc36a3d42bb1261b442526bf50a8c4993a5d8a542546fb13a2ac24df64cd57575188ba3c935dbfc0a32d89f22cde55c4cab9472342843d1c51c8d4249c7703896d3e5fa8e76f7))
(br 161
(k 7 10 0x10927624d4f0f1339885fa1e8b4fd2628cbb2529315685ab8f708598a470f9dc4c44cf7a48408b149c3cf79d8a6a2e9317643855a6a2ea11465d845a4e1e7bcecba1e47b88b89aed4b15050a2d2648dee1428b11721e8b49a8c4fd0f50aee2705)
(k 7 12 0x13190c0c8190321502535294993191c3c448f20de3da2d420ce1acfb16eae872ad020632d956891e4368c648e1e5fa8484ac5461129328421d26815dc4c958a4cad42177237b8a5247090da1ed12388f3318184e9bc45a94212bf519629311624d461b576a189c1417e7b216260fb43d2652a8e770d)))
(br 81
(br 146
(br 127
(k 6 10 0x750ee319e48492b5ca144d89b5490b4d26626648e7ad326691bde920f789cf4bfab89bcf491bde066d133699ee3eeae26e067d0aba3d424ac9b256bf8193e9d)
(k 7 10 0x69a143e92e9312634c9d4286d50a3c55a126993a9f29614b38a752613a36a4d42bf0d3428ee13a69c5d2607749b4d3e274a90849b526a15fbec42886cecee10d549a33b4f82ea6a52ced7ef708b1e4216bf099e8bf7b95f2fc5293e2957ef7368bf17ef73e80d317508a28f27c349091a52652afd3b03))
(k 7 11 0x4144f64efb13a416460fb5f26ebf90c0d1729213ab69c44ea9e560ba4ecc60a4ad292135305093b2b53c8e7b0f0bf2634d368892c4fa24ca14e94724c2e93ea38d149a74851238786d29a5d5fa8448e1eb19ec4c2243dafe261f6932c4a58b82fcba49a24b11ee8b8711a62687a96770d))
(k 7 10 0x6d50aec42942d30695c9429d0fa4ec64588b94e88b34cbb2745d9a634c826d50cf413a36a85a6bf12b44c26d423bccd2e0da9d11790a85764cc50c4da6ff1332e8a52fcda2e4fa0ba414daa15d8b9242534634a42ec933fceb3d36a85a61a27f07b2ecf22fd17508515c9b53b03))))))))
(br 130
(br 104
(br 81
(br 82
(k 6 9 0x96cd60e87a0671103ad89ba7cbf7b82f8e33583925297132a28ac3e921f43e91a71081a6cdb25949a423683924be12996dd54d8985d234e289)
(k 7 11 0x1ec4a65b071075fa4d2311e5f9266d09e2f9075f9fa48c9336898a468a9a444e0f5927b092ea8410e4f9f646498ac9e436a2b092eab42f94d898e225e56e364ec9dd6e0e5f2067b9c44f54934887a4eab90d4b98a13132ea24a69039891bac91b43e6a10997c4ca6c5d2652d0943c87c0d6e1269f10947c0c424be4fbdc46d255d94e7bc3e464a427cb3591eab724c44849a5a7194cd60e8d))
(br 93
(k 7 12 0x4490320634a354e8f3f41b51a23687bd5034487909bc954d81a354eb70ba468692345663683a42879751e24aa69b4488da8d212ac9756e43cff7ea84226838da93284919483dd0f3fe9623cde4dcc49122683d64f21d43f9227b45612ad)
(k 6 9 0x7b5394b0308d5394252c6c1c54b0711bac942fd0f5839074691b3f54e25292c0c459ea071ada448b49c1d4a0a548ca448c247f92392a0e11f230a331819e55ad3)))
(br 79
(br 92
(k 7 12 0x16e5b24c0b75b5b9fb0321a83891a2a7f8d92381b2c2470347ad422d267b87e8fe86c4d0365a5ca59969592b55e0e4b509093444b32712665d2ca5c5c9e912226970d898a54543a8ef5b1fe364c52307d4b8655289ca232d46d09448a50b6894ed6e062469d9dc2ec44296370d15b9ba462967648ca58dc0deea3)
(br 68
(br 81
(k 7 11 0x29739444adc6c446b7093fc91a768dbdc8d91b8393b22d1b56e0648c4d5214354b3b14b1b7b97c8d9078ba068691b4ac95c0c9ac1e5209d9ad5d1b1239ca228da1303ad88d98c9aa1aa57b9c490a6a09d94cadfe81b2c9d88b498936588b426222b72d2969324f118b856e23272b71b0d24e5274b868cb2734b2729d27288a2c7fc6c88c260713)
(k 5 7 0x22e06b7206ad07f8d8b781b2c65a5c8988b2367f11b2dc4d5ad3))
(k 6 9 0x32c458b21b61210356c24ea348ad7bad481a3625c8b46c9da36f78391b22c29e4652c0cd3478594247513b46e0e69041eb646def0d34a95461472344c9ea76ad8a5459370303b944b284c6d6e91)))
(br 69
(br 129
(br 82
(k 6 10 0x328ee1bd1f393dc92ca44795a56d494a5faa10f617d461dd6e79094c3d4644d6e4dc8f27e5f8d86f4351388a242dca39ca4a0b6a38883b89734d1f4f7e9eeb9)
(k 7 13 0x142fd2b452e1ea321ecb05d508478baa17e95a09134afd462859612987a456e09caed428f2b4b79f9b40f2ad92879a68a11e469af8ad2e69e2e4ad2867e7b2d61744aebe87a4d462fc4797f358d86f6585aab4a32fc878de5f9756e07d5fa9a86a8c1b55a5197622890fd508895a97297))
(br 139
(k 7 9 0x28c4451f2b03dcfd42bf13f2ca12ad15b2b73f88a242233fbb8fd1fa5b95a7f1428fa5a942857e17c2ea3cf244c49943019c95b2b65f44d1246d3f22249b4d730715a4c4da4483c913491465b8a19c973015287eae549163a48a35cc462b0f)
(br 134
(k 7 9 0x44d1b049c4cf6839073dc9352ce441d463dd07529a42f86f17eb63d495a4e1e14683cec3494b1b14a9697e294bf8dc45ee1466916e51a4c97a4e5de7f1189a24889969e91212ecb7b89332e1e32d1127e478df5b46c5a94687cee0eb9)
(k 6 10 0x294be8914a7911152ae4cb08f1bcba08937ae54b2b286a7a7ea997f1b0ad49865a24ba40488ca54b0f1595195a32c46eb2a10f588a24ba444f503c97d461e55b3b21e97c6d4af7))))
(br 129
(br 54
(br 68
(k 6 11 0xbabb4441d51e0d32eaed26ad17e9a85f918bf43d2617f3548c89bfe362367ba13370d2479ff1388a8c44e364d812146cbb5b7aa625f0fe498df135dadc5a91111f23262ff5192ecb)
(br 60
(k 7 13 0x2472524e7fbf41fa929ec8d7fb2c4da94246a73788f2eab43295a2955b2b7314d93f48c43d97319eadc06f3fe4a9b0ea2ea3d5a23ca7136a57eb4c2466f26e4a1bc48e4a9b9c8751749c9bc4e536a556856d6c9b2949ec4c378ff43d37315baec3d97629dfa11a6f65a5ca7846e7a90d647ace69a5249b529391fea79962948f43e72f50b13e88f4894a9c8ff9493784c964623c5bc3c90bfc7fc2662a3)
(br 72
(k 7 10 0x7b28c9fadc46d6e8d15a3dd465bac45b963390f62b67bafd462ec5dd6d1e690ff569139c90f4fd13889317e8672469d34d1b1fa2951e34d5a284772b49b5b97f3f92ca406b91a9d1e24aff2fd465693f4c56f09)
(k 7 10 0xa716ebb0a77f8f756cbea316e3d93f246ff43d760bf34a533142546930d256d6a196919a448eb7095188d2b656e72919a5768f1ee498fd948931d4b284a5c16e1f5969b5a83f926692950951884bfc84a8d2eb1))))
(br 75
(k 6 12 0x7f0b11e44d4fab9ad977251764fd4f3d891224a7ae61a162509135b1fe7b2e42d4f67195c444ac52c3495a4725af8f7a791b29f2b7fa8c948b24a5423c8499ff5b14f90a9572fd172cb)
(k 7 10 0xb10f2434478593dc9522ad0b7af91e14243522b711248cf248ab67ebb14223c48adccb27e848ff4fdee7b4dad445d571723c91f5f25698a7a55e4aff11e3cd3e461a42d9eeb91e54a434869c43de1ab91237fb2d12a3)))
(k 6 9 0x9d91b34ce35b9ca446997614669a3eb62ecbe8914628cd34993f5d852aec5a9229711b34d1ea3adae428c25c91888a352cbc5196a48c1e761465da2415b97a5cbf88a444488948a9636f7)))))
(br 136
(br 84
(br 82
(br 81
(br 126
(k 3 5 0x38a447d1367f21e8b)
(br 134
(k 5 7 0x4bc56e7692a441753e5fa248b06d194bf9da2e7f)
(br 150
(k 6 11 0xfe710fe6d1f67d038871319573307d5fcee0e4bd374a444aac5f93f3b7dcd44f8a3bed7e534ab7fcac4f93ba7929535fe1f4895fc0c499164486722c5fa6cfa26e53eb6fb2fcff17)
(k 7 11 0x87cac0fe769488b55c9422e521ef4f1a68d83f7bafc459ef0f20e7ba7e762fd0f3fd57352268a9374953645c5c3f8f725715449163d52b08b9add51509f8392517f357b95322d2b8791c698d316cce43cd32fd3627d0f45c5cfa3dc9b12b7f9dc8d89b7b9fcdb4d))))
(k 5 8 0x1f62fcb60de87bdd56970ba93236113aba5e8da5c860d62ec8422eef1312e48afccefd))
(br 46
(br 126
(k 6 10 0x21c2da4c4290eab26c4fc3ecadf71524e10f3317243a4c4ace20b7133eccb3e90e7e49d3f40c49c3d16043e567143ae444e765591321f2b439f63697)
(br 134
(k 7 11 0x1133dc9789bbed1744e8a5cd6c51cf7558448ff3bad8f7a68ab535969704d2ee3669c8c369125c8550bf819f68bd155a22cab1133de7655a5d973f13b819a634e424be4e25c8b09722d973d0e22da435b9f89dc9d217b897117b190e6725e5fa2c8ba5e5fb4c2f99627c875dc6f389548b859a68e21c50e69071439771bd1242ae66707)
(br 158
(k 7 12 0x90c4d2b1217b93b81a263dd96972669091b7f9191969781a1f4d1f64dc45c3e57152067ba1f2313bab8d322cb6a125ca1e66146d355c44d7e425ff330c645a12659730f9588b266bf0a24ccc69f12645c3e0690c1c26e92a6c8ba689b46d2b24669bdc879a707237133ed0e0da28c9445c4cb95584f9264587d4dd342cb0f3ee4a3ee6e28626875688b26c4d93e5d52e45d344487d4baad973f)
(br 166
(k 7 9 0xff43d2f2b3dc4fd1669927ad890a2cd39995b06d38db4cb7bc1c658bf0485176d9997c9993f95b2e0f15097818977f92b4ce1e25c4fa1e49d335fc1d1612f1313383afe7e09b21c99a2d7f070fa2fd0aff6987108522d564fd0e6913f9188b2f92e7d10e1dccb4bae5ef25)
(k 7 9 0x1f6999ee3eeb64cc43bde4a971034ccf79d9272424cd7e8b17ed31215590ef79ac1c43a0e4cd2321f3b9084341d0f95887d542fc8626f552fa8e2f1510e21cf7918459ef3b45c999ee8783895c1cfb07bc86db3b1f63ee7e524b6c965687137aa921b696d92c5e2aad)))))
(br 88
(k 7 11 0x1ee4562ea70da8713f9d91941d0d8b90fa6a4c4ec34d0f33c5d2655a244b90729a8b97d0a17c89c35123fc7fc1c43d0e5f0c645cbe89a24fa26a44d079e883a1e1a4362f2f2367b92b46d099ec3c4b62eff36a8c14d3b8df074889b3e93f20e95c3c8793651cec4854d7baacda40c7d4ec9fa1f4d2ad12cb)
(br 64
(br 86
(k 7 10 0x1a69f1a69b20e8b13e45c4c3382da6e7e0df074584dbfc8bcbda66b0de4f9361164d8b676f711509eca49ecec229333dc9b4d169332162f0745afc0bf99c1d1627efb41d7616c958937d99c83a2e1e21a7ac8d158d96543422d0a50cfdee87)
(k 7 10 0x285131ac9fa1e89a1c9a89f1ee9aa5c3de6a6da689f8685b07dbd52b43a5dfa71055bdc6b0be870d646d0e1c44dd25ef4d3685b34cab25e8dc8c38c1e1a242fb2ac6b21c87a36959217dc55fa8510f4b90f9188b839fa20f334fe2626a670db3f12f4f46f83a2cd64ecab097224fa0de9714927a6cdb4d097978974ecab9fc35eecb))
(br 131
(br 67
(k 6 9 0x1b4879ac879a67b9f44597c3dc3ecfe9b13087a2cbeb907bcd65a34c9d8ab99bde1a712665d90d2f855cccf74f87d1726d4ae1ea3)
(k 7 10 0x2262adee0ab4ed1799cb57e8b11626c8b7bb2c4584597cd62adee4b445bd4969c42269589f9990cfb4d5fa141b67a968ff2fe9a13e5fcb4214bf3d13e5fd36060e22fcb47f97e4f88b2f9f44f5ea1ef0f27cffa69b66a2fe1a4cc27cbf99d350d08b228e23fc9f266bfa6cb62ea3))
(k 7 10 0x3b936870a6a6cab7b87d1ee9b43a140fe9b7bb2c7da1e979963ec9f8fd4be1e854386d1f73f32dee1fe978774f4be7d0ee6d08b87caca78da1f6431ea5f3e92b3edfb1751c5421f3f438a6cfdee13ed38991365881d3c86cbc9ec3d4723))))))
(br 79
(br 81
(br 92
(k 5 8 0x8b9b416a36c5e9a2d483aae6a7d1ee4d4f7425125d0ff3dd172191729a3ee768b9b66aa5)
(br 68
(k 7 13 0x4acfb21a5f92e2d91b1332c8710d1757e4343ea5a4b50d5fcd54b3b21a9a90d1f683cd4d20e33546aac4d6769589aa1271ad93526ed37d85fcd509819094b41a4b30d8991c968ba12d5599707236fb9a845a133d26ea68ff4de532d8188dc0c69bec45842d363655c4e1b650fe918348bb352146da6ab64650d4dcfb56c869f76f2f82e90723684d6d1b351a70d3887f4cd5b5bcada4e69c362717)
(k 3 4 0x10d1b48d1174a4e2a5)))
(br 105
(k 6 8 0x7da262447f95a948b8fb438815f886bdc5090d175131355a142fe060da44aac52a2e268f14a215022268b1ee899fd12ad)
(k 7 12 0x7f0ab2b6bf17f270fa44e2e23294a04869a57f3383a2c43a26918872fe2b1b1722e6422150941e2611684ccc94a135b5fc0c21234cf48cd350d428814255af725640df684894ad516113469092eccd561134d4ec5b4ba46aadee44c81bec8b46dfa1742063284ad444aad0a24289a2441e7e89836cfcfb40c9ec4c1f67efd2eae59697)))
(br 129
(br 64
(br 139
(k 4 6 0x535071a6b12fc5ac94a788ca9626fd)
(br 148
(k 6 8 0x36ab4b516d8390f3fe7a12eff7ec845295a4788934cb527a977fc4c5689ebfc8f4b96ab116a2d55abf)
(k 7 11 0x2455a12f1312242bdd4e3dd4b191764b96a891264b852bdcde1136f24cfe4f61e294975f88c912ad112a528cec5694e25e26495377b8a126ca526e975f853a5ca543cbf1079ea6a899090723c45a849b176a52267b886d65629714a5a92ebf9d89aa4256a3c9fa9c16489909eebb142b50a721eb1338589649bc66b29711e5a8f74bafe9a63)))
(br 69
(k 7 12 0xbf17e6315b3dc5c5187d2fcc68ba242fd1223c4ee5af72fd4211f370b523d134f13d83c3c27694cb50d53496c5d12bf519a41424bcfe262e44fd42637b90f51a349088f899ee23ca7c8456bdd4223d0f3dc699ee5197c868df13448899ee51ddc53e427b94687cec878fd69c5d72a5)
(br 54
(k 7 12 0x2e42857212eb952c8424c8f50834d1b3f53849aec915287b16a2e94b3f17244bfd2f1302eccb37a454e53453cdf3b4d85ca345ca952ef70898b84dd1a893f8449732d0546473b8693b9ec6cf7a78fd4f61e172a50b23484bc4d134d7fa8c43c7f3491229c59122692247e11225d727f2925ca7b0f9d87b2d4495fe9721e7fa8e52226929fcb50ff96a8e2eb1)
(k 7 11 0x892e54252c8411a914d82e4893fd6a8d2952ef712e52afc84972448891221eeb544d34d22fc892e54aa327e5290d4b9074342469a2949da461b49268d30491a56a519eca50b29da52979289745d7228d96b1))))
(br 134
(br 64
(br 123
(k 6 9 0x119136890975894e29e979ed4a631621fc9b568349127b52cec5894e56a1c89a6622e5e4ec4588b52cbcdeab13b2d52e5689752956bf)
(k 7 11 0x9729452afc568ab29da62acbf4b96417ea5699a45d845a95a64ba2421c5fceca394eab1625f90e29d3f55c6d2e0b71de5e3fc6d3f5d9172b72f14a2154e45d3b56cfda6fb1160b12fe76558448e2b543cfc559625fccd2e1568f1565297d761567112f529622b32f55d6da707))
(br 69
(k 6 7 0x15a7b0de28cd3071075187ba0eab46ae441d13518d317ea317eab2ea245c8692e496a26261a431956892e5eea5)
(k 7 11 0xb92e82e666ab1479fa673b58a5c4b65e266ab47a8c17d1219c8d29572bb34c2152e519a60a558a5e5fc6cd3196294b1a388bac6b73f488d34fc34d6234ca3388a334cbf5b44bec276854b8a32762e89fa5f3b46a5d7221c8dd3427e5fac4b217ea3348b15cced2225e5faac5ca8d1205f5da2451ae54af7)))
(br 139
(k 7 11 0xfb3d4509570f1fc2b62a8387d99cad3f65e05099e0f4d2b4fd9088ccfcfd89aeca690a838569fc858a93f4544da95fad301b45d51d3512099a574d448fd5ca8d4a147492e533034a24b951cae2a16c5d88f51aac295720a35ccccbed305f0ba71998a12b5a6bf838d30da468d352cb4284ad9f97752bf6268b)
(k 7 10 0x10f41c3190e41d0f5596434c635682fa2687d0d5689056956592267e4f42dcad9dc561e22a44ab5ee252a6ad494a9aa129ab6aac0db292ad12ad83a047e922508b6bdd0744d120ab249f428e0e7b8f7879b572a5))))))
(br 127
(br 88
(br 84
(k 7 11 0x2162a9288bc54f525249c96ba23649a065d22a83a1481acb259e83ba448922a83a1483a465952baf956295658bc965aa322a9292526a13765929b6ba15685024c9b2ae7f6536c9444926206909e43fcfd36559767a41c81a0e24e7f5f4a451aae5acb)
(k 6 10 0x56b4c9e852c666a8b92b2b6524b44667a4666a969d456ca5961234fd36659b44b8979f836cb64629484a5c4fe125c9b66a7512351ab7171463d94a4b902246a336ca64b03))
(br 82
(br 84
(br 81
(k 7 11 0x92a067a9f415691cd49b8d8bb4ad2617e1ee6d4dc960624c3dd018ca2a949f5eb4d2523f9494a4fa45c6d1ee99a2e7d506c22ad1722f411432434f287238d93583ca4e21764d91395c1c3f9133a865123a49dd22449371ba6846e9a8ba56430b61f69a9b92cb435a0646cee4aca38fe21c6d2e21f2b0d62fd2d2649536fd)
(k 6 9 0x48490bd44cc934b9772d11396a422ac898778dd5cbba0852e36779491312b81c851525e5fa2690ccc2425fc6cee49d044ad03b48932ad4b2429b3bca4cefd))
(br 104
(k 5 6 0x2b424529569fc8997e53632971ea92894bd60e9d)
(br 129
(k 7 10 0x26d19136a324289aec1b66244d499691317e52d46f5948bf089a4972a39ac6c5f85b97e51a6cf2204a33de3213abf46451ae66a27c4eafc48cf2a394c948992b2429b3c89f226818c9254642457e51a7e52fd)
(k 6 12 0x795bd34ad3f576a13d45b9ee20e4d637294b88dbf4ad6984485b5cd340e24496cf58d8fda5ca48c9137e9f62e42dd24f58dc5c8d81a4b999d365a7acac2da56534d37d87716cf58dcd5469f))))
(br 148
(br 64
(br 126
(k 6 7 0x2a49d87c0c4acce65854bd62e0a965cc45492f3d819e425e9e12f1b9e87a9971b838f512f0332e5721)
(k 7 12 0x2ecb5a6a7aa126b0312e5abd427b035d96b2512144c8d91769afd3d5085ad34908d32669d5f9c5eb0713e40c4967aa12068d5d85d8bb509eb1713d2fe4a26c4dcf4bfa6c0d3ab707d2744fd2ba6c3d524f4b513da693d92a7606cb1a64cc2a63673242d322ebb5089d2ecd34992b4fc26d5290c6d960bf5496b1b242d37a83396a26d3acb06d4d97f1b2425fbd43589ea76265fc9606ad))
(br 70
(k 6 10 0x898519c636284b72571327a4da8e4a6d0cb25c8d9970315ad389883a36499eb171970310746ce33551a7c5d9a62dc69ab626d1)
(br 84
(k 7 11 0x12d0d65f883a6c35a4c90899c0d2b5fa5ccefd083b4d26ad08987a06cb25a4b4e22073d9284dc8c9709b8391227d1b4ad034b9f42852244835a44895f9b69a21269a4c969ea65a255a1231b2568d9970712b819038da5dfaa3)
(k 7 12 0x5fad446e9292996a30bf5096a51844a8cbf5b851a442fc8f28e7aa192828d26a12255a146a1245fa6d1035a812e558b71336d34ad11b237253684d63665c1c296fb46ccb9ad365a7ea45469f069d3542495072dd222ed5ad1))))
(br 70
(k 6 9 0x32d12a396c6d09089a254644d0317034d264ad10cb196f724a49612a38184b9a6ab1acf708da2e71236cb44a8d3e2dc5d9572f3dda335)
(k 7 10 0x176488cb5a82ae367bb2d535d0cb5a95223683aa50a928225425d196a931854c948d95285043e7e5d54b2d573d14e559a60baa127a5bc0d764642ea842fe365bc0ccb5a85d14e4d97e6d0bf8d9a65dc1c8785d8d84d9b4897bb2d534d0bb8396e41cb75f87b25c2fd427ac1c33a1e7bb2d569d)))))
(br 88
(k 7 11 0x429ea08387d35428109b5b94d47c0c24449a160e26c81a9c5f90a36a4c24652c96067f56b4c46e5e24a5ca3e0e05cc1d013d52591a3c46d4d08d52a47253f9b606a326a8a90f1fe4644a0e24626d4a7f2470f22a52cbc1fd0f9189326d4b2512d2fc1c3f84da94939789329452a467914b1b87d3546a9)
(br 82
(br 81
(br 129
(k 7 11 0x5faa427d22549125fca4246f5968f59487f48e724e4adca5fa92894cdc5f8bf7ec4c4a553012029bc6454a5325a6d2c94a0e9c8890fe5f9e45faa69a2fc7f2a5fa0fe7917ea992a6c11248d361e13a912728d93a894f88929a2a6eb0715bac87194c6c8c89d80ce4ca236894689d46d7f35)
(br 122
(k 6 8 0x2830f0a6c3d1626b1b4fa24a5a3646c8d93396d65293487153512d10fa1b50d1f6c24a4e217c9f2fc436ba36a2b0fa68969947922c94a6dfaa9)
(br 150
(k 7 11 0x13907f3c9724f87f54bf42f93e5f8932ed5b0715497333b09330919491217cbf54d6c27cbf8d8a9999c423d5669ae66a4dc1c24e67ad869a4cbe0698da72d11fa92aa4fe09cc9d264e51b3fb44a38fea95f86b1125b1dc1b865b79a62e64e93296699fd3efb)
(k 7 15 0x1292b6bf4890d44c6c790797d8aca4a43e9b1524a9c90fb091511a4793e9786d5fa1f4da5854d3539495370d017e1e8b218a4c54b0a334da5936fd05fcce0e29b3987cd4d33b0a95269a928b9116a97e93921f250f222c9f5c952fd2182764e69bec959530fb087da1f251192e53a698a99286d9cc344f8f221e8b27d720ca2fa1e6754bf69624e68a74549a2d308f2fe6669c1c4497254c3e6a93))))
(br 95
(k 4 6 0x7f20e5b86d24ad147c0ca909f7e95ad3)
(br 137
(k 6 10 0x2ecd31fc69ab469a325c85b0e29354bf42ed6e22c2dc0c1c52645aa4bb13ed37e90c2ec5dce50d5b8b723e4a0ad2fa2c1e4b945903409527f23c5ba7dfb4b)
(k 7 10 0x10343c496064961eb70be3f8f51370340892c0da61364999d52fd01e526fd54855ccc7e9422b5267ac3d1627efb13d0f5d8998bf073f5a72f079499073f5ea224b914e5b936798180ee7ac6d0333bf5520797d96e7e9fc9488122d6f0f5d827df6fd41da721))))
(br 70
(br 81
(k 7 9 0x1391eb4d41d2511b41eb33521e3f83fa8e49ca5352fa2c4983726a4d652710b796c4d129f0d224d1292891bec3489f44c1e5a15999c1dea2470308948df64260f2d246839232de9af5948494d70f4c48d9ec38a2427c8f16d55909ad97e668dc1e6ad1)
(k 7 10 0x2ad1b2b4455f648c496931587adc43e3656868c3d6e13f1b0b9459a64b4f55dc1eb28721e0f555a056a2dc56535282ab99c1d161565cc1da64d4ad0a187adc7da764ce5b075dcbc40c424f644aec9692d94b4d5a274a6c0c8b212bb5b85acfd0311ebb34e0f13))
(br 64
(br 154
(k 7 11 0x40c2fe06b51033ecf5908851eafb4388693a1b552855fc6c3ec6d50809efb36a85761429b464f52250308990a5efb1f681afd3ab71165d9a60f555cccbb34e5e3d47ac6cbb16a0b69f4ec0cd39087a8c33311654848a2cad93d3b0334d7f07)
(k 7 9 0x1033d47d1ea81ad47a93640cfa1ea714ec1c4d881aee9a0bf81c94a5bd53ab710f4990f508a5afe062668b07d96d3a5ac6ca5845c1d7f037aab42b5f6152fb7a9214bc1fcd32d5f73f3d9493d62a34ca105a9573346d16f540e0efd))
(k 7 12 0x15293284508bf48c0cdb251522d60e40cf551844a8c838bf28495aa48951a4c2eca3509030a38197f3548adcdb4d14d7d891bee36044a8c917dc6c509234d5b8bb2441c5122fc9f48a8c89851a4ce2a983cb4509262dc51c8e0617651952fb42454c1e5a12336a8c49a4624e0ea97aab42a67e2845ba4449aa60efd)))))))))
(br 90
(br 123
(br 136
(br 134
(br 68
(k 7 11 0x1352a4652327b20614b07999412463631c8b3d9bc28e66544bba2e361f4a99d87d94c4593689a767d99c7b9f9fc7d949556766393b548631527722d332aa54cecde22c45c64a92fcbc568692043298d4646c9b4d5274653222c9baccfb09ba4cec93c4cf6bf)
(br 88
(k 6 8 0x8342aa499c642fc9b4c8bf19625d32831969b5487da0c9fb2e326503dd25362ae3229428e761bd5643c1d527d)
(k 7 12 0xa6a64489331923a2ce369791b13f6589932aa66a1024c99459a447b8ccf4898a91a49951e669d85cccc4fc4e8217e993d854902388714c8f73f5d88d9f665a04ac9a41829f4693b52ae432c65c4c5fc6e9a19638a5ca59daa426f592fd721ece2993fd443e88723699aae3249c56d440ca833397f1924e1dd59a89c53261)))
(br 84
(br 122
(k 6 8 0x48c56ccc9b8852b676214ad99b1c9b965999159da7a454894f444ab6872108b3ed3b4293d475321ac94a768b0d68d143a6aca9956846a24999fc44ac5973f)
(k 7 12 0xa4cec5ca7a2533f4855afb09da7f13aa8b911a899e865cfc32d6691cf432ac4658aba9a26331d0ad4587d0c7a6a52712b5364fc1373f43c8c9fd1d3b7d9154fc288c694acd96174a52cc5594641d967d09b2fe9a536a2294b5a474d949c4a88b348e7a2362ab90b3468fb48d214cab4d617287264a88a51b6527112343ab57626c26d961fc87519f56325))
(br 154
(k 6 8 0x63bec1f7099ea84609664f89f2770394881aed4209dafe3a9915d529033e9031ad1b2938c9499838afe0616b94c0cfa16665ccc9fc0e3b19)
(br 99
(k 7 11 0x92a6444c92bed32ad27a7a89992933496ba1a6929b105568892e67a1c47d976b992949292897aa34509722355a2945da4248eba99284b908d206125c87b2ed32ad928349129b7ad0c0e28d17692284ad40855ccdea2655d26e978f6812463ecaba999e3b19)
(k 7 12 0x41525132f5534449325ccf44487126d32ad23a4549f568ad92c9c2b64a2349b196897a89b919258989b0897a8fa8da4827cbf99c964e0d284973250ff4494926c81106a4996893fbd6860f65589923596265375d0853d95665a04468ba15a81225eb498cacc134b19288d099a7f6b94858a069a7d2d6bf065cceba1eccb40c763303)))))
(br 130
(br 129
(k 6 9 0x9ea632349c93b2c9e93b49c4f8995fcd61b1b27e529fe2b4992e47d9189fc8cabca45293f7f8a32647d91d7d360ee4d9c44e9099ea8451851a74e2bf2527d9a8bf2d62fe6b092e64f25)
(br 134
(k 6 10 0x1072932519660927839bc92893a64b99783b9c4892e60ea517eac8b93788927c1c53244972775286f07b3491241ce2244598c68942cd6924dd517a9971b)
(k 7 11 0x12f0de9ab2c275321bd5a0fe5d1126f65d0c1bca59d8489eaac9bca5a1a6b1b1259d9072b43d50191a65365253b2fc4cc047d13d6092383a36a19aa7c4944d93f07a489fa929b0ff437a817f35b589f91d2448cffa1bd6360bb434d4a1bfd96b30a53d65e9289b4d60e404ad09b80b040fe993b949568a1142994dc9413f494689d869a4c3c9f4dc1e46c7)))
(br 127
(br 129
(k 7 12 0x65aa44d444d123a93294aa636112a965cc444cf64d8a5aa42f9533f65c644de322a52126f1965853533311478cca636f523a29e9fa1254cd4ea09b998a99fc744cd235183fcfd973517341af814675236bf40c645689b2ed46658eaa9a683b8fe5fa6d1929aa90715491b5fcd53227e7b15abb2469b26b1b27e9bb2e5325)
(k 7 10 0x1214d45c9522e422636a998a331d1099a98e26d5226d21237353f963251299284db1ca9094aa637218e8990994db04265361329b91c948c8a94a49992c6e6aa12264fc8991344a7f1d129a1a4244e7f155483fc94458ee2a4fe8dc748c8898a894a2525466373559b2c609292664a658ad25258b2d524758e4bccb0b15593d4c93d94c6e42f5))
(br 101
(br 84
(k 7 10 0x13122681a5c44d1ab3113988a6c4d2e6f097808406d7358a8970999d52e6f81d3c868811d52111335989358a9670f09e54d128a8aaa1a754bcbc4bc9e3384551a44a2cbe07e2f89e754b826a8d174b1b6d7c4bd1cff3f)
(k 7 10 0x22680a64235725890127f594c81feb280a647dc65030d28e9a90249463226b62b281a689737840d544c8de63a795f09d286329aa1c9b0e24d9ea8c9121f64a979fc0c2b33f8c86725e1e2535940413d496975f94a74fe464b91024485d5c9fd0f4682325faccfc2665facc3d32b3))
(br 129
(br 141
(k 6 9 0x1325c89b264fb52d5215aa937d3c24a80c9d32505722c24d95a7554a7c2154a5064e1c4892666abf)
(k 7 14 0x6f0ea9f44c4493f8c97c4389aa1cbe379014d480c653e1bc2353f014dd5c9395217ea32666a27c2666abf53c4f8995fc9c3d8ad2ecfed60a610e4b9176b328b30d645afe824feae9909f96d0e4b9362e68213a234d69f26eaec11365d982136bf2527d2e54aa30c137a7e7baf88c952a52ae3d9571ed32204b93e8a354d7c2e4fa54cfe4725))
(br 122
(k 6 9 0x83a8c363660a2448d2f9089b86a6463852df72f86c64246999f846a2aad27e9915a8924651ac65e40491db42149932889b6c3636a9)
(br 80
(k 6 10 0x31c6393f35152609322a67e17e999ac9426d32909191014ca6d8e2ec5d93654d467554cbc4c8518be919125dd5d6d5481467598a2aa92666b1b)
(k 7 10 0x5ccc52508dab5531309f4c9824bc91a5e9990c04204a6a4aa52b552182a55c91b4bc8da5e8124a8da5ea54cc342961a1125fc353231c224bf52c35724342961b2f22a8988988952cc61b1b549191369a8991727f4d64a8dacc89a32c71238c9f609b2ae6689cfe4a0a544cc498a4b358daa6ae85))))))))
(br 93
(br 129
(br 130
(k 7 10 0xfd4c44d9353f49b3ec948d87d928929b56ef529236ada0db25af9faad0b2348ff8d92b48c1ec6d7f87d91c96be1a484a849fae47f9164de12224b99fc4447a7e7fc6e6a15a910f526cad36a643b9093da8428a256e2e51b13145c3dfb3d)
(br 142
(k 7 11 0x484af9fb130ea465353f5328f15244adc485fa1fa9aa651e5b8ad15afd112b74089a9373913244adcda9d14628ce25c9018b919495ff0914da391e44cde24637aa44bbf69e2a45c953231fa977fc6c5c84c9532526ab99ea2646450c95633f)
(k 7 11 0x12125280ac44fe531b0b147c1c469325291b275622745196e2751eb144e532520e52bf44ca3646d465893d2949ea64116a9a6a53131294ba124ea8c3e91eb1928a507b45a369728c4c8a1a694152c4dfaff2269fa125883eac513948990d24ca844c89921d1ab90810f68b8c9f491a0ea99e8aca653716e4d68e83dbc8d837a6b3d45d3c4d67a58cfe1a2842850244d169721a94a95fb11)))
(br 136
(br 84
(br 131
(k 6 10 0x2847d13246ab5512c45097256c5458a42f50b19f8b197c341a48126487a885d4590f16e20d325590f43ccd1348efe256ff21245c3c8f3d)
(k 7 10 0x8914a91cbc544b786cfca395b8b95122a4d9631ba788dc8c8da965e1510db2543ab67efb12b7a87ac6c3d563515292f4847aac45696f3d9f82dd519ec944ae7af59184d8fead16e8b8ac3c929f695897c953d2e93d464ad22626225622e492a6d152a68ba2546ff))
(br 99
(k 7 12 0xa12b44543dcf51a455fab91325097238c949d83dc767f1908f5092144bd44864a12e5453d3dae656ff2762e471998b124705a892f4ecb18c87aac687071ea5c89b9735156843a24999e89ecfc4f54244973353f64228446a3d62fb0ad9282e50d4c899569fc5c88f8688956a36a213f469c4811031d8c951295fb13)
(k 7 11 0x3d44cab42dc9b8391587d0c494b983cd44ad137fbf47aa2a08d5cc54fd97822686f53f6424560a2ad053f626226fd2b51914a4a458c64fa4d4b15095b2540c5c45c33a2f3f4488b7e9170ee95a6e8bdbc2e5612c4fe0a533a2e895bcfea258c3bc6d3f07747923a784cac67f517d85c96e58cb1cf458cce3211e892e6a27704d4f52199a2e0f0d)))
(br 122
(k 7 10 0x10509b2de0eb12421325bc3e0a4842654a21e895bc162e0b78293320e5b93d7e97533217fa2c44a0a7d8fd8ba0e414b17fb1c4a532012d371b3fa8d4a11246a9491a64b7589510b13fc6c48c91a8cb18d899162b79fc3e3a294459069907f2254a4c91aa30fa4496e4cac5fea9)
(br 80
(k 7 13 0x4a47e96e518a394aa420d3256845c4dfac721e7e844e5e99226ad2422648189bf58e2268b08b2fbf4b70ff44902a354c74476028a8ff3ecfd13701153150b99ac1c2dcad8a8fb8e8fb7e93e42133512972911e5bc743d94afd8987fa1e3f51e81518b709d5b98f2511e4656f1d58c5c3fc4cc1d361498ac5dfa15a2b5fe1069983a6c1f60e0d28b9594989bf58f05)
(k 7 11 0x41c296320fea55cbf42651241d7263c142e58e22a52bf5522a54f0a95bcfc5bcbe1a044cfd6f0d046ae58e86c1e0a0fda8cbc4155b3f1059f91f070ad5b87ed647ecd4b71faa5978a52b4b7112a33f87e95656a04569125ca342dd130509b2de1ab147d262e77)))))
(br 88
(br 99
(k 7 10 0xfb4bbd455846aacf6892842a48d55c1c8091106788c35123ec8750a64212fb40c42607050fb5088ca95eb179288d8387a90d3d48ea1b1935cec44e3a3f887bd51a2350d8bcac8ba862350da889490da3cfc86d4632fb88a3c4484063b034440f7178ca951e11b0d3d423a869fdf6830a1a031d7da252ec1)
(br 84
(br 122
(k 7 13 0x1465f132979797e4a4ff1b1333f0658bf2f51c1c4b93f4ad122251a07f4db2c52a8cfb0f25605f25eb72f2fca39fe3648d1516e65cfe1e51d3f81c744c88911b41a356e20e9182fc6d4a7d10a48cb7a690f88a2547170a31472ba892b2568bcccce27a4d23aa512b468998e9039eca63608946b2c4a4998da0c9726e7eff)
(br 134
(k 7 9 0x4fcfb27f0f16e2249fc4d0b1b14f2fd3f8dc0c8789926e7ecb0838d90720e449371b518fb46d6e0fe2dadc4bd0733a8c19c5b419371b9dc5c04d2960f333386592f133ec658895bc0c16e67179f8a31134de76a6a2e6505f8ba263711)
(k 6 10 0x1f689c749fa3b11044a7e8540c1373f32c4440d3f44b2e3b1923a2dc9981890a071d65c0426cba8e85fc0c87a368eb2e022944db2c43d173fec621f113fc88c5ea20fe87c5cff8da8cfb25)))
(br 129
(br 54
(k 6 10 0x305462dd7e26cb750cf4519494cc2cca53613f3fd293da6cad97e94a66b750c944b9461353626eada6d6e1f59628cb732c9fc46662dc7fa3c344c84cc6c91b2c4db063b01)
(br 64
(k 6 11 0x196f509747c048911132e1a1f4a19290780cd417e449831132e1a2fd09445179291780c9c3d9821fc5fa02974787fc249d11ec1518c140597190a55f91e0f69d13d56cf71d5088d9fc80a8d12b7)
(k 7 13 0x658b7269423ecf47f97e808265ff3d404ba46848d1e5f9fe3fc6c48c659fc5b4dcfc51b04fb250ff2e8a6ca4fa3fe322473d5b89296f173fd1af5026c972de7e609644fd0f3592830532f52259624e5bc6c47b06031d0b7a3923226120fa8f608b7132cb9f9232de0a53d3f11e6596e60ccc12e63478fe5bd1e230d)))
(br 134
(k 7 13 0x8cbd44e946cb16e0fe895190a02fa3e368d4648daddeb1707f2dcd249c3ec6d338c89fbec3f96e93c4c5591351c5d131122225d1a29284a3ca8a8cc146c91b2c266a3113f8526968d9967f25ea35b897b0465c9c51d2f7ac6c608a6b05462349b2dc9a9fcf58dc5c1fc8da38a3c648d26cb70d24ca2e7f8dc45f644423ce64452e8d1468293388a6c51ade0e77)
(k 6 9 0x87a0f3b4444449da22a33ec950111e4044ec948d9f71d5b85361f494045451ba693b251018ac7546a103fa3cc12de1e11e8d1424eade36234b711a8f0fe47cdc94c9492c0546f5)))))
(br 128
(br 130
(k 6 10 0x1465bc4c44c6c24f3583cec26e362649d8b91b4f90707fa65131b5998ea108921e1b49d1fe36999084cc3c4484e8ff214cc6e2e63bd4132897f83fc9c60c3e1a3fc264d62349d3fc3d66cb)
(br 142
(br 129
(br 96
(k 6 9 0x8727aa59191968728c28d1a529326ba3a3ca593d9388744d1ba38750b9469aeae9f1325653511ab90ea89112994388d1d4468755ca7d474f)
(k 7 9 0x23ca3297172b727424518815097211ef52fd329d28e2269724f5b13d47c8ebe24647a769ecb12e5f8a78b947a94d62e4b329f313f881264b9099a7cc53afd24e2268e52d271ea2667b474f8add2d271521c5124cd1cfe0fea92644c5fa870ea448ae2a498becfea3a78529fcb70ea4ca62fd1413fc9d7f1b))
(k 7 12 0x4bc45bf4c11464c9fa60bec448ff1b0a39985fc9c3f4eaa37d92f3f42a4ba7e932174997fc6e4249c4493227497a2502a310e3fc9b518894ed7f1b8b897a64fd3058ea10c1999332fc548b74cc8636f512f51a420815192f2f8688dc352f8992146dfecb))
(br 127
(k 5 8 0x5d2667a4ecd4484b311541d2354a8e6acb2821438da8c4cc8652f5)
(br 122
(k 6 8 0x20efd0879ae5e0d68f2a48951a3440d3a7e8b7234fda0a6415244a8d1a232994e881265412668dca5faa5)
(k 7 11 0x9c96e60a370d0912a46b1fd1a28d1b408a952bf4469252b30d15222cd63fbf54a9acec12541ceb5d2766a1d4a520e6093b357ea849a881146a53e8519ad1a052a06325c8a5ab66b17e4d4ccd4518995fca53a4a490cd40ea8b1ad32bf07b40932b30a39ab047d8b6465418985b13e40a754623c7f5fa95fb03)))))
(br 138
(br 63
(br 136
(k 7 10 0xd2524f532d1229572b30d211751bd5124cc242695194b2b5ca2c9583d6b29ea6ccb9f8ad15b2525619cb728e76f5242cb45aa47abfc4495a4f90943d3f1492b4b98b8ad2e50e173175fc6d522e42a55a21d133d17256c858efb)
(k 7 12 0x2247d82367e4fe76a989ab44852b31df687859c3cfb9dae4598fb44d52cb18e0fd32e7ea987bd4a5a5614646d7ea50a6c6cc1519ddf615a8121a6921a929fa2355aa922415b59468c1242fd52ae6760a951a349097e49546810d2448b72a249636a354a95eb1709b54a6a26cfb9084a66f4b0a97ec85ea045d351aa911b3548596ff0cb10f3fd96b34494932d5a276c114989bf4a4c6c43c9d59b2d7305))
(br 78
(k 6 10 0x41e927d26c892e413efd5cc140ba7b3eca35b8ff14940c5c2e85ca92697ec15161fa810ba7ec1566a10146817eca642146fd18244a9444a362e05196502fd2263af51fe21e7fa347fc1566cb)
(br 136
(k 7 11 0x20aad4f53509e9a4a5a49969b23421d5a65946a90c74696e1166b28d5245dfef513d4fcb345cc79d8f51727a95b21116bf18e5b9522ccc746cf66621e5fd24cb14aa90c743e7a82a36570714628cbf548874858efb)
(k 7 10 0x3043d61eb716e83c84869eb2f0b72f86716e8b3061ea30ad4094abf045ab57e11721102235eb1751bfc136c7146a92950a3fc63bec2b55313508ad15245adcc128dea2cc51a26a965c74304cb9a93b20f4932d362274932d6e41cad11ac109746b2d6705))))
(br 148
(br 129
(br 130
(k 6 8 0x3f44c982569fb3d03fc6f2cab5fb311960da991c56ef50da1c51a1645097e6d5b87f965fa0d36f2fc4d8a354d7e711f66b25)
(k 7 12 0xbf284fb297192325694626456e6236adc839465ba04a55f88cd2e272515b5b96d8d840d2e4a24a2ceb6992949fa05faf519627afd7aa2626725119a3bf5461468c96e4dc9459916fd5fbfc0bfadbd45fcc56e4c5fa16e818c8f5232a31ea8c8b73f662bf38851bfcb32b221e7e878a37fa05960ad2dd028728c36902bf9288b97eb728e304196569fe974d40c66271d))
(k 7 13 0x1822fe0eb316e43cff2fd463f4465135688dc1e4a7e85fc1c83bf4d31720f054582b502bf14949ce24953d60c1566a121e82834cf5fe43cff03fc8e1e7fc1566cb04fc6e0e1472b065a2d6e147331471b7ec85fe20e205fb3310216e811fd7f1b1fe4f87f20e7eccc529ff4b40a8e2ef5))
(br 142
(k 7 13 0x879fe4c5198ba041b4a52b28ca062e204a52661a45c8ba42997fbd459a1a226b387b2c2ccbf0d63f4c83f937575689297287233136085fc94b93040995fc94d6495366d1723a84d5192fe4a3d5fa314ca2d1e295130b952c9452bf40ae6d47887a2cbe164ad0b6b94fb054656c4ca32869c525056a648945c4d6e2047a875508755c8f54cd659703)
(k 7 13 0x107264519162dcc146cbf3f936a516e519822fe0f35285031355c84da953586a3220eb94660650bf47e8fd4c84c919609fb5952bd42e517173210b626517130ad2fd322fe6b2581890a942acada2e4245d21aca65eaff))))))))
(br 104
(br 130
(br 123
(br 86
(br 105
(k 6 10 0x1fe4fc8c24dff431161450b2f434286932165e4fe061325ca4ca59d84b4b651a343ba442d94648899424da931728591c944592707)
(k 7 11 0x14743087d0e76306367f0304de52d7c9fbfe4a43c4994b259d83ca1227d725b0a72d842a9cf6c729284a1e4fa8c5c90fa1a5e92a0ebb9192d5245260f298da349192981923978879ff4910f3fe464d29e868692906faf9377fc0c498de52cec468f23686d5d83b9e43b91a6763946488f942c8e4a9b))
(br 82
(k 7 10 0x6d31c9da46d318e494f569cbc8697221b350da7f4cc6c9691a26a618d85ca149905b498b94a4c2719d82e51b3b638919ec8b69c1c1dc9f919238195d1ea80c850d1272bb29389292251b07253259d9292e42f97e2353e8926e9a9363d6867f8da8c4c9721f3251034ee4a9bca4da0fe7726280a52692e51a06d93cec92c0c5cc6e1ac1)
(k 7 10 0x4da1491a361369ec8d1b53b048d91b3f887cf4a34d9a6236a32ecd33ea6427ca18394626a7fc949dc1c3d45198f255390704f50cbd77230f540d4e5187abfd771b4c80b63fa4e76b9049c951b81acc9a89f49a06a31434be468390992a85828d)))
(br 93
(br 86
(k 7 11 0xa8cbc6f91a350711a2dc8d839dc455231bc4c982ff4d8ff44d07212c14689ba4b0f11f07123135ba84379fa5b93755c468b73f3f89fadc8d1574fcb2d3838fd1fb130671b5364fd6f2312591b4dfe930a27c836c94425828daf93113284cfcf948d6e2e499246ff699fa26e4712546d365b9254fda7239489ba7e931319b90d9fadc87c8ea303)
(k 7 12 0x9a9a683a643f51b564d228c9fade524a5093d8b728d122252983887a3c7fbf47ea9d7241c9a90f91cec44d0f3fcdaa10da9f87f27a809b5fe4951b4061ef52b20c747a1f259189b86b91d451b12b9ebf5fe1b436a6d6f034c80f3254de069b25e87881c3d3640d1ea310f9e91243c44cff3385547d45322b30f848ff43d1394a85828d))
(br 128
(k 7 10 0x28cd321e838a78d8b706b55c1da63d54610f519ac879fc358ff2d1a651a4d828d1328383fcfe690feb92663609391c1d8e05bd6e5a9dc1ca891624e63cbe5b1312d2b826cd33b4b4f53fc6d4622687ced2d21e4b6526912e3fa5a1fd2643dea9910f1fe76234469fd0796ae582a5)
(br 138
(k 6 10 0xf922623669a9cd2b925634c4bda63fa8c429a6b71727cb062617e852dc42b4c524b995a4e0ea507fa6cb713ed342825a8b2449f52c4cfe1fc3fa8c524b91732b83b4d26ad)
(br 148
(k 7 12 0x1371095b9472524681a5655c50c0e4aff12551c1c6384fa25471360a340a3469a703928236af2316d9b8379fe6d92c0c49d3f136092722c9593e93a8c96889b052546b1c31cff91b4e0ea524e0db5781838a7d0341d464944fd2392bfc918ab9be570769ab44b4f51a68dc0d322dc639a61b607251a64958e99113aba0696b054a24c698a38d88760c0d5aa7)
(k 7 10 0xd391c0c16f2360c3c14469608b734d331b2563fe360d2b91265b9fe9927e26fd0b97e897b1d324bd465b91b2dc92a37238791b033c4dfac77f8931a7233fc7fc6cb71134ad1b7fbf6068d123468379fcb725e9f93ed32470f3fd0a498d316b7c9bcb711b4d96e53cb4cfda7233fe06ad))))))
(br 122
(br 142
(br 82
(k 6 10 0x252d3182274d34cccc54a52c73ec2653a8ac3c27487a36a934d325bc844b887a863f9a6994e933404b754afc4c8a1d2d1b40e5222444aa50f8a8bf53e02a3)
(br 78
(br 76
(k 7 11 0x3f51ebb07f2fd522428f2fca769829cc12ce965fccc2feb7017ec0c9195248d1b5393f2d6accc44692f54c8e670f1a60fd34e424f1acb22672f0ad93e37219a88b0fd2faac34e367eaec978a93f4f2a7a5820d5269cc48dacd7eff)
(k 6 10 0x1a7611c52910f29cf28d246819fe3fe53250ff1315596680d64f227e3ee2a672028d54bf49c887cbc0de91cf61e8754b0410f9994e792252998857e670f91840e67394a502a3))
(k 7 10 0x28cc112e60aa44f460a1e7fcdc3f60626b1b3f5ff5b5d8a7bf42a4d38dbfe02990bb112a751816e6d6986d51a9c9e90f28cf221e7fa6c7fd2cdabb4c9594041adfe5d94b3f52f46d4e9903fa7f0343d0eb71121178da470f53a8d528d)))
(br 127
(br 82
(k 6 10 0xc709d92ccd1b2030f15315083a24a91333ed1b9a9a6994ec846987110aa915246e6a69a653abf09d879156084ea642626d54d344eca636f7)
(br 76
(k 7 11 0x48445dfaab0d65985d1ad56157072cd7f3511a4e90f46e7a4bcc12742761f3d35a9c41c4d6b6fd1a61065d1064f9aa764224a7ec3c3cc6e7abb05d9a69d90a2e12e5d98209e4bcd7354ec8e1e272792fe370102ee473587898aa43e8554685f967250ff314ecd636f71525d85dbdd1a09ea0e3735106d31430b327cd636f70d3839ac25c8da0c8b5488b69afd3b29)
(k 5 9 0x22e9d15224a754eca445dfa1faab9a87e9e54e1fa8dcf57641d1b80907949ee8d)))
(br 82
(k 6 10 0x46d072242797e3fa644e92f3588d96e7f5faa4c10ab4860e60b1c4d5324b481a5e8393292a76524a45ba2453512a98a892a368d1828dd340ff354ca7602a3)
(k 7 10 0x2661833351a7420e92a8c2fe0e929d53b290b75483ca6afd21f2f4e823d3b071fb4b5d84484ec1e6b3309d9ac041b5525594d04fd6d2707969074953b2951a348d9822354616651bf49794617ea383cd53a0bf8d90751a069d94935234c126a1b4792531b46a8ca5a5243e6a9d808fb52c7dc845b9337ea96276428f11a7f26a80c3d7699))))
(br 82
(br 142
(br 129
(k 6 9 0xc730426d13608afd2c1c4f951a6e4a9d13b52c4eafca3928d321e1369d5184d9a69d5fc967211b98a26a344ca454854d3d131293fafc4da8e3653c518a34eafe4a28d8301)
(k 7 12 0xfb2364b88b46d4612e3fc4d830109f608a311245b1e5e22e4fa8c1fd465fc54304fe4b89f25254929448bf1132f4c9dd4663c05f72d11353a842334b454ab893aaf2f60c0546147171831569894b4c699012658e5d48469afdfe1328b25c22c4399b0405b3e9fca923582c70a91fd3e5fa5e586ae45d5f0653faae9f1518b94338a32bfa589f63a8e2693))
(br 138
(br 124
(k 6 10 0x12d1464edeead0fe8795f4a53b05b3f95a1fd3b5789891c64318ad94a77437bb0427655b1ca334cb32762649ca3119abc4ca59a631ca34b5372315a1fcbf51cedef25)
(br 127
(k 7 11 0x2a4d38391311394bdd827d0b96091742a74898d35b87f2dc3fa32c1236126459758222d6ea93b8838f744d82930d634d7e7b85b917498987b97f578da15722dc1fd825bc4c69afdf74d1421fcd3498248a285284485a6938c869a1469a4d72ad)
(k 6 9 0xd343c41cad6393a41da721096adc42c6cfe2dc215270769afc5687fa68b94e886a9a891828d94d699fc5ca767617e2fd525b9a6891070be5bc6d12296adc6cfefb968a90bf7db4d26a3)))
(k 7 11 0x44cf91fe878910fe93898afc0d47291728c91981869c0e522273b18e75126aba7681ca5f2f701474134e768525e83a4d3a0c1275473b8090f277132668384cc1e5a1ec93a26a30f651c94928418b69f1226f2fe4f079dbddf30d)))
(br 86
(br 124
(br 138
(k 7 10 0x10e2e976a13fc1fcc79b972fb2461fd239d85d98f237f9377dcf43f82ed428148e1ea30b6245762127f1444593e75428fd0817e96ebb508871d4b70ca1950e21ca1cecba1766f16cea7f49c4c93a5221452e9a94a4cfe09124e4aa1c6427cff18e48cfe4a9b9181be4a9b24aa19fe76f7)
(br 146
(br 123
(k 6 12 0x14757cff093a7c4a5267fa589102d9fd027f8de85116a1afc4c7f87fc66521027f1366f1374cd36ffafc0c28e4e89a0f3b1fe13e6393a48d2c7fa7ebb8c83ac2431cea42bfd3723)
(k 7 10 0x21c3fc4c24632a309ea16264a4378b791cf606a71fe13e7f89316cff33898ff48c23a7f2463251ca41fc81af89b919137fcce069d1fe07f40d7c2dc3cbfebe91cf6060df5f08b50926ff09ec8e32126652853d5bcfe26bb))
(k 6 10 0x8ca1a8e9179690f45c87a8ea294aecf70a760889ccd0f27b034e8abc641fe27435da1a474a710343899c7626bb7e9d42e6322e6262e61a07587a2e4ce26fd5391313693cedee85)))
(br 142
(br 138
(k 5 7 0x4a66e89a84172bb34df61fa8b172bb89a4c7d89f8989bbee1281)
(br 93
(k 7 10 0x25e89c8cc12643ca7e4bc8ca27650fb9790f89d46464fc52d2f4ccc6aa652263fd2624d0f25244d26ffab92f4fe7648c878df130f6409234ccf6072515255cabcbc69bfc60a7e7fac237c4d261fb313ec1b5fe87cdc87c943d927135088d91991a9cb90f643d8291c9448cd34ca524c52353973210b97f98e37c4e0675)
(k 7 11 0x3fc92c0c10f0344ceac11f640e4ad31f649606a30fb2671326e2ac7b34e26a113d486b65ca27033a9333fc7f82cc9b40cce1ea1037d2e1e5182061e8712652ca340d7c4790f233fe670392a742342da4628e52650b7a58872664623487a8e521a73f0d34cc8e7b250de918b616d1b10e6d27b235494d48d8e48da62269308ccf4b687609d606a7)))
(k 7 10 0x2643abf42a6ca7e87928eb93064a3f4b2a07254caed1514e40d76126bb3dc48c194f6d37bc0c21493133039ed064a8abfc285762ecd349a1e11aa344e0613369a4c598d39fa470309d508bb49a07130bb4993f2365dd5c3ad254226c9b87b91aed1b81bddfe5247dd9424e2628450b4deeff1422ecd349845bdc7ba8444d165d9a6464d350dee937f9d62b29)))
(br 126
(br 124
(k 7 12 0x1464f9431309ecae1e21f3d8185cd453f256d389a9c87885898989d60643c92c0c3fe4b135d821d728510b0f435071422e50b1312b878a383cd48ea0e14227d2747898afc4dff25998b926aa127a2e5473b3fc7f86728d0221cba49c27e655c94487176754ed2610eb942c4e2a9d)
(br 142
(k 7 10 0x2ccd328c81a5c4b85c95325988a126489a4aa92e582bb049cbd2e608a93052d24e2612e59d14a5c960701054c9425c72609338c9d48ca05420ea92ccd2b22e1947580a2afb0549325caee4a8ac4d2651cff202930bb232a7406aa752624fc51a049317eff998bf80c96069d)
(k 7 12 0x4ecb320223d769302ec0417e6580a4eaa41d0a92c0d3a99083a33594e82e6b3079a863a6a515254d51f0728a928a326441aa44eae66ac15d92712681d15251661473b60cd6028d025e7b0305cc6d0a1761ad4e5cd552581a75324d5252629292b4651b9e89e92681d0626a7041e4a5d978459a70324b4189aed1aff)))
(k 7 12 0x2673514748d594c93b9aa145190728e6a28c47aed329324a28cc17d8808872969197e9923e6624e9951c96071d24a4ce0e2fcc12664ce6b072664cc519733b7bc952620f3328c99a5a9dbdd0af9092a851e608d310f2fd42a30fe51b0417e3f9471784a1502142a30b9152a13ab063a2ecd352cbf10a1fcd34989f7ba8c43e7a1775708121eaf0f34c409267f89855e269d9fca1c3dee24ca151b05f315))))))
(br 96
(br 122
(br 130
(k 7 12 0x2250d0f227e9ba1e6d9c9130318e5d82dd4e4eaccc7878638b734cdaa727e4e61e27e6d24b0f5b86d69a76073d0d32ce468798e1328e9b44d61e9d8bc04136a5918a50fe9d8d82748936a6c9190f1fe360f6448ff230ff1b4ecd56610a4fd5ca313b92a46d30a34ecd491a362629ec8c9b9ff1b2463793e265ff254d92313325699b606136aea6b3b63869ce469cbc2949d264899ac6e1af7)
(br 136
(br 123
(br 99
(k 5 7 0x3fc9a4490f2b50f3324a9bbec26d4a34c3fa6d5b3b)
(k 7 12 0xa509b4ed1b294da1024ccf48923699a76b13e8fb1234cd374d1334da771d2942a315878fe0bb9ea643f97687bf9f469ab67ea91494d8a6a929b91825dfe87cd63612e499fc91aa446c43c8e929b0cb26c639990f8dcd4fa1fca926c4964646e1e8756acc9d89b152cb19719998a90fa4ed527f1192a54a9f8d85393e51c6452666a90ad2a4899db4e5f0d))
(br 88
(k 7 10 0x133519f43f87f4d8b6ad1765194926e6622e9f9fdf70d13d4743f9367d136ad87acc1fe364761e20d4a1febb1fe7f20e8b9fea3095d36664fd2b45e2a544a7996a4cd43fdee7b0f3eaa495a76112869fca77d8fb5488f528fb21e7dc655ac7)
(k 7 11 0x15b4987accc716e525fb1715aa915a2cc087a4c3cfaa99e90f0a93e95b17519fc2e8a93e95a8926695887aa487c5cc797856e2e8aaa469a2ead518a926a7e9527d1322a4fafb9ea9c4f61a28d3d20e87a64ad29552bb)))
(br 142
(br 123
(br 84
(k 7 13 0x13f2764d2244ed6426887568874ecc426ccb3ed0a3ecfa21d3b192a24dd3f4cd2f4d851c6d0e5a6764e8cb3ed0ab107921e8342854e5e9fa1ea727e8793cd30f24bbfcfa9919646cbb7f95314e5092e2ed066593c519064b98e1e4cd3b3ed8e52d3b21ebb32e7e2ae56ccb998a725e9e6f1f68da7c5d9318d996ff819d4465024289f944e21b50f0711b6361b65f0d11997cfd060c69b28cfaa5)
(k 7 12 0x1d499404081266467fc95368c86326646e1e999aacc56831a051225efb12f4d996102cb43cce320b38789f3fa0d330d0a11bc42a5cc6247572ae918cb999bc8d85baba7c4cbfd362049cbfc51a7c0eb692dcfc379361bd97338c829d024ed3f570a74c9b5a70313b4493b3f826e7956ce43ca953640c5694b396985889326d4b4b3ee32c7))
(br 88
(k 7 11 0x44cd487a06639642ccc740cb35921a43d663fcfb6384ad8e65d1c2048f1be4a65ccca791f0181c6443d0631d0f4cc29c83499040df030fe63bed0fa88318df0fb4a250a05987a0d3a1fca331c63c0c538a196e2e4c946ff0b0b2c9e5a5235388332ca9a9ea226d1b32cacaa2b0bfe668ac3cfaa9)
(br 81
(k 6 11 0x45d5a10f0345d3b3345445cc73c8494cb29e07334063243cacbfd3d1febb25629c792862f1540552751039ea024ea642a5768a8264faa940e02a5)
(k 7 12 0x590ff63a2e81976809b44c48bc654e8121e0eaff2a30f5d92b14a40c5e2a80aa46585b539761d6022a42b2812a53a1671b53ccd1587a1c8698e053b4cda991965393220227e5b53a1c5399627eae6b3aaa6062045b8a72de0659a642ec26a9d3214244aed1514244a9ceaa987cf499834cd733548a7639f608d91b9fa1b3d5498ea7065cf51754c561f2f))))
(br 127
(br 88
(k 6 9 0x1234ae32b312b8cb1c1fd3aa92326389d549d44644bcd5662672d0fb3554a6454a329aa4a26c1fd36a90b63facd3a26d254655a0feb331c3e91b9aaa65b17)
(k 7 10 0x13aa31528d89d8c8c6f7054cbca399827547358081f45da76322763735233037ba644098e5da2a45e0214e81a088aa02a92028ab1e5e26517152bb0792a62f152962a58e45c1761ae967d54c8e6b01518c70a9988a9146818cc0c548a98d89d8ccd5eea5))
(br 88
(k 6 10 0x2065b4cc978811e51ea308f7db1c868ad928c7968c7564a98a9fc26a48ca554c0454c54fa49499a03354e94907f4d8b68156915040a96caa683e90aa70c2839acce1b0f)
(k 7 10 0x8728c518a35388728d76246a928c51cd451a76029909d9984d6668b31e0222a80aa5191034112653cbc7e90f5d90f1fc53a66fd8a86d266fd80d64f213e36994194febb2923c83f9f553151337e86515315a687d0994e8992a5fa659ac0546a5))))))
(br 86
(br 130
(br 124
(k 6 10 0x5b49bf491aae658f24fccb55cb67f1623f5770714226c8b6588aa1438a2c1fe7a1fb3d949b5270f07ec965210f498b6c96469b3f67b0312748c4f86d37c953624c24e4b3b32cfef7)
(k 7 12 0x1666393f4de07290b934e0663bdc8a83fac4f7599158b84ed36215a6f763824d3631da67ecf44e5094d89369a62f78196452a22495374c60621eb331c34d1212698a6e7284c0e7a34c49962b311153b1c127258e8d3849254dd4a98c0e5213b4d9a6c709ca531d424a54d89369a63037b9b44497222444b4d762a293a4c49b4c9391a69a249384ed267769ae5ef0d))
(br 124
(br 138
(br 123
(k 6 12 0x1254a44392632d52081295374a6ae4996ccb3fc4c549610b7493f829653578c89327ca926c24c7b3a9fe4b2309328d524d89b27c4f9e46393e6f0ee4f96cff3b)
(br 137
(k 6 9 0x2ec3c8b67f0a722e1e6389193e5b3fa141fcb3878a90eafd1fe7e1d47f4fa4c45843cea8b0ba9f0999d53e5b123439e4fecb1261d576a1)
(k 7 11 0x13723136b10a391c64294a10d6589461467d2ea4c49b2e7632e1a294a6a4c1d67a51a849e8a5ac9592c42a8fb6da6c4428d6228ceacb95c3c32cfe1023c9fc539970f102c79e824cbb9294e659fc3f93742b1d624dc409270f27c52a6e4dca131a3c3b9964dccb3c9fd46fb)))
(br 146
(br 123
(k 6 10 0xff4249b85b31e7e998931269fa5c6437a772713e1bd2643aa424cf60b68524e96435119d9967f02dcfd378186f2075f3fe660df03206a4ca440ebe4467e87918889fc9f0f6444ca529be769b)
(br 88
(k 6 9 0x32c2517266ff0cb3289d2dc4c818933f8ff5184fdf651e968f6390341c89a9667191260c73718e6f29a9d87f28c42b1e8efb47c9c378b60de7f9b57649cfe10332a3cff519073fe669b)
(k 7 12 0x13f81a1d131fea3119296fd8196b48c51205070fd81a1ca589f2dc4e662848989f819ff3351a744cdfe19729898c749c28d962dc4c499023793f1374f91c0e7aa70fb48dfea5848e06839d67a2529321c812942d93f919d626bb)))
(br 126
(k 5 12 0x10e53ccc51d4b4f4565765399628d3d49c3c94bfe3283a267517628e52a5)
(br 134
(k 6 9 0x4b5111eecb113538c70932d8de7f58819637c76cb330f63784f9be4f3b7ba1449dee18c3b9944d96d62a5)
(k 7 12 0x9387cf4939fe29e4f96e064cdee28445a4ccb87c6416e2624df652c6f3ec65c4cf75493f40d3343ca5a66f7206999ee87b2c207474390f16c6f49d5e3227ecb3ec49bfc1bd270fa1d541f61bc5b818fb32e1f3d53853c3c7f0b7550b693d843fd0343cde2dc656209e96eae4dcf6145360df3365c65ee8514e44d761fca331c24e325b588b096ca109394c65eea5)))))
(br 142
(br 129
(br 82
(k 5 8 0x28c4a626a72ec498b910319289193a88ca4a98a04495366d94bdc20632b1)
(br 146
(k 7 11 0x11321c84a8c21d5216cfd10e4dc3ca34091910ea90ce4389f51a06669d12399923093699b491926a99e84290e7940a9c4091315240cf4eabb09b4285b4e8871fe9b27ca32ec2a69a9d87194a4d1a3fc438514f93c20632549a69d3abdc274de4687f9394a4de6d4d84a4da936993320632b1)
(k 7 11 0x34d27538a965cf40b6a30cb37bdd533126629c9eb2d022e47bb2c7ba7a48e96a754c6454a12638fd46443e3269ca69634c32e3269a045d89f24c87539330de43d5d0f4eaa67a3f421e1e31d3ea934e260de8149c32ca737aa449b4def5510e13ea98988722606b379232daa42db4e7a7553830b1c8ca7643a044f96189837aa6628c9d5ee0cb86c656285)))
(br 134
(k 6 10 0x89a14cb11388996a71526991343d2688aec848638a732e1e858cac44bc97a6e6614e5cd35f62e5192a48934c8da1e220a942944236a229d13afa1d9626c6f23449b4c13d1a69ae442aa676f7)
(br 139
(k 6 12 0x11924a58b4c12554d2c5951962fb17618e8f455f624e1f3b1f63f4d38988a94699a345b22651962d331eba34c94a94b136828d2f7d8456c2a37f9d5532d0a59d5464ea2a0a33aaa576a1)
(br 99
(k 6 8 0xfb0b60b68d44c4c1d65a21e4f5f689d3622a721e7f85b28caea3df6b12267d8fb26d4226cfb88840aba8d34c92a6c4f9464daa676f7)
(k 7 11 0x2c458bfc22b1321d264951958c3c4953608d4391928c9646898a590a8d65bdc49531978b2a5f334a42e94b46c5488a3691923175973d878459967528e9290f196fd8ad2c998b6c3e2a8589826d0b572844d90f110d343e633b087d2d1acb7baa48a865d1e966989e9fc46a8c499255d94f2f2366991551a7df61d4b10a93a93a58ccc296a365ca5ff2b)))))
(br 136
(br 138
(k 7 9 0x12f21e7dcf426c9321e1ef70a4c3e7a5891b0ff237bacc48d3b7b85888d26def3b838f72c42064b5d7db1c978de69851a7c58b1df6059acacc8112f5651a564baa987cac43a0e7d8a921f259782d8ff69d256317)
(k 7 11 0x9490ea72ec8b9761e652a528a52913295762274510aa55891b4cc27da637c9c2f91ba8a1c28a6f938a2cbda73b7bc342a51a409134f529424a553843d0954a7a426268d226a55d842a6c31e52a50f224ca22ed0e2a67631ca594a35ee0c745c7d29503190da2154940c24574fa1a67da49642950294863954a5a49e56325))
(br 127
(k 7 13 0x133206f70c715791a6e8cabf035194921ecb2be69c0cc789846accc71363a9194093f5251b037bca4af9a65998e464d38b8b324ccb15f4da3269c0e52b107908d9290329d4921ecb21e69c94ea52a8e52fd113a690f21e69cbcf79483f9ee8d2c5660a3a494329162b32ba44e934d63892a6e4091a52a8c92ac62f15)
(k 7 12 0xcb0d28f2528e3f8775d9271512d3f892aa576152a349896a074710392c8c1fa92d2d095190389a4cea3f4a48a343d65928a38aa4c44d3192c0d032907ed2d46206795383fa1e79206a3146fd0ef0d5d8a38aa9484ac241e92206a2c8c7dd1c34cb2a2a4c63a06a592842d1c8c9a69311991a8e2351934d27450d39690a49c248ca961ab1))))))
(br 82
(br 134
(br 123
(k 7 10 0x1190eeb90ee9907f26d3210a9b0fa504e27754851a36979dd733b02dae4ee536320dea9265370304d9f441c9ca78a33b92728d3725136afa4f079dbe424ef94d89924e92be4ee24e775c89b2e607052322c50646492a772f4d89bc643689b1fdf254cec993e8851fc770ee5da369dd457311)
(br 130
(k 4 5 0x1031dca88654c9722e45cc3e7701)
(br 88
(k 7 10 0x40cfaa9207190de479f61a4a9898a49a43ec64a99dc446993631c6993632ccd019c85198f474ce3228c7d8655da0c97a1e222653fa6d531721e7da2621e8323c7707f34e2683a1e7d9d826cfe830fe8796c889962ef9)
(k 7 11 0x22e9d4541de2e2e622bb0993b8938bc0426e2e8187f2a4b921e24a658bbe62a43c49a223bcbd7640c3b9271780a8c474f94e865152279113fd1c7ca228b9119f8f987d449fa5e4fea2775d87ecee2a1dc2a4993bc760313))))
(br 130
(k 7 13 0x20f574f889a0e6d3f53b63a4c53848d366d1dc959369f49c0c4ee5248d3b6384a4da9b8192303fa6c933693b3b137037cbdc1fa778191622cabc0d3e48d3523b5511a1fb2b1fe9b36c958e8a887be495c0c4a656c7539150da43cfd94c0c89a0e87be5764950704a5372536c0c26b310db254db1c24e6d92be5eea1063db66a2c3137c9eeb920e25ca3136f791804c9734d32c3e6b3b8b85097296cd58f01)
(br 126
(br 128
(k 6 10 0x28d134f89f28e9f030775d92618e930ee40cda22e9224d5246d3f4b3c89f5344ce071d89892a6a3ecee1f4b73b0fa931259da661945b9ac0d4717)
(br 137
(k 6 8 0x3e4464b69f1038e9198b8a4c95f29d02ebfe0612628516ff1fe2e2e5191ff257caec31c63d25fe1269d9f427e76b92669da85f315)
(k 7 9 0x1f48ba1f251fe4962e7cc54818c77f8c72044a64a8ca7e2ea714e5d8bb5c8ff988539771731c49976a98c90f256ff13e53c5e4b2f0454bba49f45d9c6320939489da07295d9c440d3a45cf98a91740d767d9291726a2dc0c3e5173f9353e51749c547c952206973baed72a3)))
(br 142
(br 128
(k 6 9 0x99aa4f70a58ae5b54851a7c99946a9499431704dbdd13ab8fb969354647ba6d42c72324d86d478b94649b4f84c9726d173351574d9164faa69f03)
(br 92
(k 6 9 0x12f44c8792b8991381a7445c49bfca8c3d5243c496964eec3137c93581aec45cf97d84fa8e564acb0be627150c740e4a2a454d8481cc440ceb253b8c71f69fa06a905b4f9325dbe632f7)
(br 80
(k 6 8 0x87c5c53c0c53b1c8798e5dbe443e2e43ca763cbc8b8a72ee06464a76388c98ea70dabb7cc4c27c949298c96c4d9b6060ee4dc9499a1e2d94b26e53197c8a724c9ba6d8ef7)
(k 7 10 0x11717624e5210f9fa6deea91fe4ee2644d3b7bbe4136a39989b948549f23fd5f94a6def0321e29e06126a9126f913f039483b8a349aa4f9147035d83ec9babaa414b94a4eaef90634a537037bc64639f21f295c4cf79da2213b334a4b104b9069e1bc4ea52ff4dbde0643d17147032063e4c740d634721e29c54a7607334a452d117c9133ed8e53c26cb73f18e51936ff81bde327d))))
(br 124
(k 6 10 0x12d2844ec32a8cf74eae428d57a59198781dcfe63ac418d7224e32a37d8698a19dcfe31d2492cec548c6277194acff5789852eaf191523fa229dc95ee7d)
(k 7 11 0xa126ab92024053f1f63b94b2967751d245192b589ef113e8f72974d1473512b519ef115caa43dd724049aa92a1142405520fb94d75358c93516289ca4466274da49f4ae8a39a8a33dc1a6baa4c4e9ab97fb1c08d51d24d2524f207f43d36b1176444fea3548a49e5420a39d8fb351e41f5463cd2404ddc56297cecfaa9808a9024da74908f352a4fa4d49f4ea8d7317))))))
(br 78
(br 130
(br 89
(k 7 11 0x11b3dc93a36818cb40dee6d27e0ca690ba5ba24b9969967f8cb7b9fc5cbf48692546c19ca795dcd4212949a847cae50d03dd566a0f66986c067613d9c91292ca6064a5030892e4fe38889194469c6522e5fb351325cc35970f)
(br 79
(k 6 9 0x1033dd0d0d329cd249883cd59701096c6ccb3f86916d036987f9359d9a47f9ef031019ab2d465ba2440e6a5b8b75193b24c7fb2cfe26a7cc55fab9)
(k 7 10 0x4dbde3a29cd30d20e7b92741cf712b499070f9ea844a51a1ef398689b4f42f8df2b23449652234afa46699ea3d420b78ea133d4349381c6ab299a9a62ed6f3144c0c9d926508a11fa87ae62a01a4cb3587cee0222626e1ea101fe773d87a0eb97c8b71970f2ee1a224879fea10895b8b97eaee068b)))
(br 138
(br 124
(k 7 11 0x4da4c34a32651573f61e438878feb3898b37b8b324c549270f1ee8796d621a493519f43a8a93f676277191532b4389f5188709f3a90e930a343e461fcfd13f1949cee2655c8ca4c1fd3f3b7bae4458b9958691d47ea1e8726622dfa7f8accf45496f4d879762643dee2324dc3d46a1)
(k 7 11 0x27a58aa443d52f703aa848954c4c13f017bcd45c9f72b1764d9164648ec4c3fbdcb19f83aae446ccb8ca025ccd53e1354693543e52f7232b159bfc80912202a950880d642e6b2fd0b729e95d65721372f5655240c3d0e11a6924ca11729f0fa44a05460b254a130d09354c056317))
(br 126
(k 7 12 0x4654149440c81a8e4b290a4c34a11599da07011033290346ae50e2527d434a108b27c65349330110332ae547352628c8a9928b94c44cd47259a827d0392a8e52ff03e942a9aa825e272b284cb17216499205462333389c0e4a4c45497325133019ac7427b0f41c9392b87c366a0fb0726607d2e60f3d81a1c93a0e4cdfea30759e81d5276199c4e4af9)
(br 124
(k 6 8 0x21caa9312b4cd0e2c4a39dc1c9dbdc589469989b17251cedef251133f965879651630744e6606bb5a0e4dccc26d525ccedee85)
(k 7 12 0x4ec0ba8599d044061e11a4089b2ecb92ecce5e1a49351cd432865849353eac47b93b4ac9b928f72c43dd128094e5ca1c51a1e9914687846ae69e4ce560f728ebe9fc24a94dc96063dc4cc3c87a564dc95962267f14f0f1362a4b12e676658cb8985ca1d132c607330b36589f9d8cb1372506f34d533b99865aa4b387bdd0b1d)))))
(br 126
(k 7 12 0x14632d11549f488a0a3fd1d4455244d3eb9040d0f59c14a3928fa27a751ff2510743d0392c1542434b31660ff3aa8d1354a843ee228ea2e82ae62a930a5c94accd60609fa5d1ca92dc2850351cd49a9fc1534b3ca2651a4e2f0113650838a8d194088e8a37fc9438851c5e025ccd45cc16062e51186837c0c8ac444050f2227f3e89acbd4222a875cc5c24aa344d425cbfd52bb)
(br 134
(k 6 9 0x1125caec9196e48cb74be5a6594b498930931fd66cb87c04598e24053213f3b147034489327d72f7)
(br 128
(k 5 7 0x51c8c22ca393c1c41e76f71ee1263fcec4b8fecb87acc48cb7aea6a2ed4249cd30fe45c3d2717)
(k 7 12 0xa30da8798eb3081a4d66f705d9eea3368a345456e06f74f915206f759832c5f519b451a26819ee9f1ee3fa1eb39ea242ccc710f5990f28e0621e83a273d107a8abe3fe6b2563ca52617c9e936c713d49526b37b827a6d9ba2622c4de526d92c0d76a1095cd58e10f9a9fc935987f09383cd53e5d85993f032969db1deeb9))))))))
(br 130
(br 123
(k 7 12 0x9383b1c1232583c342e22b65b2ee92ad1770763c8c295230be52ab4cb92c0c564e25694a13a7fc6c4eb2d6641c568ff237cd0c0932752e989660641c4593b4fa8c4593ead276459969d9091140c83ceccb2768da0ea509f9d91b819969d14aa38685295a51c9406f27cb69d28e77077cc9c839075290706f52d0d5a28c17ca556cbd078688b44445c960628c91c1df220ea514645ab58ed3)
(br 128
(k 7 9 0xa331d2d49c96adc146639770796cd42a8a32de5b0d045b2e1e34e2e2ed1b34c65c3e1a8d2767fa0e53513868a521e5fa4ca18b9073fc2de1f0d6593552c83c9c5bc6c9ab2d3e12193c1c83a3607949cee1eb71fe26a8d0f63cadc468a2348ba7f87b2d669d)
(br 138
(br 131
(k 6 9 0x46c7eaecd30ad88849bf488b4e57210ad519260abcad26fd4ea7c32d1a21e8507949bf53ab325e9383e90a24c8791ebb46cd67608549bf41cd261cd768d959a6c7)
(k 7 13 0x286b73f4cb1fa1fa8d65acc24dfac70cb2ccfe44465acc19c7b88b1d1a1a4a14447f08d2954288aec3d833a74ad39a4ccb0932927b4e89d65acc5d87349b1dfb2b286ff051a4ca57e8b713acb12ba4bf5662baa4bf58e22c6313ab732c27e93296562149d93bf5f313))
(br 93
(k 6 7 0x1a70715a8b24a2766a2b5a621f317ec0c4adfa3f60e21efd56be42b47fa1e7b2564b6469ac1d1a43d13235fac7)
(br 83
(k 6 9 0x27c4c90f44dfa21e7ea16361fa5bc3c9a9494b56e3fdfb1b4eacc3f6561fb2b7f87cbf626c724613e9d4444ec6e6a0f62467face369d5b9a613a2234f43d1ab33e44b87b4ad1b59bfdfb03)
(k 7 11 0x10f46ca32743f9fe244a383b4c275a621aad28d1234e462228d4bc0cf91070ff1b428910f64688d6583c92332d3b33a4d6f0f2be9a9357f832c6c0a21cc94cb035b8ff40ca4a1a9ac3d967f4eacc11f033fe4a2067b1fed388843c87cad3b499ee0e48d2734d5ac7))))))
(br 126
(br 124
(br 93
(k 6 9 0x10f44c9ec944ad231520683843cae1e23c9dc1d1729f032068bbfe4a2564ac3da2e770f3fd178aa74a792b7f827d1e0e43c7f5184b8ee7b21e83099a89a67f0a599dfe87a2e26a5)
(br 138
(k 7 11 0x15a8b2750e22d47330935189d24ca58ccec0459bd528728d0a5293b07f0e66a49a1ca32fd3b2b3fc28cab34c69a9c519262ad4e694287f2ac428d249ced4a03e8ca8b28d349f93e51d162ae37d1c9395a1c1bc8f4582da8d3e24c1fa967e5645995945a4caca92a587ced3b13)
(k 7 14 0x1265bc94a58cc0d0f41d1709981a2e1fe8b1751783c842e88334e2e1fd320de4988f41cbb3b92965293171253292583ced4b131fe878296075f24ab2bfd0f458a5a4c5b4fa8c0df0743d16292b2d1c429435f40c59517079292b43c4851695c1e6a872422b62634c9d14b210d34293aa39595626b0322665021e6aa6cae1e0ab9fd962634c8781a167aa7)))
(br 136
(k 6 9 0x21a851529711346acca510f40c95cd51a1a64bc0c95b1c878997facd0b3d2264b94abb1462a50e9082ed5d32e773d4685dd3c9f5293513e5fcac9d8a58bc85f715)
(br 142
(br 82
(k 7 11 0x45d0a4ac95a431343c95c5d26494a5953191332b22ebf81a7489a42275524b487a275163898cd40daa3a8b1e06bb15618f3b87a5631c9da7df613f3f13b2853f2b486271512628d3e6392189827e765fa4ca18b889d7caf9748f1469f02db1d355188b45d3b266434f03fa76969aafe0701)
(k 7 11 0x2ec598bf17f35296594da2c925405319a996069d16625cb34ea14819a659552226b34d4549135995152e07254e83fe0725263355d89f45c92a6b0380832e7e1956624d8f0f40463a2efb4ac15a9f32e7e27ccb95c4e2a8d))
(br 127
(k 6 10 0x20ebb4548a9ac428a31314ae069d206bb9aa64293134ad1704cc1d17214d53a2a4c711b92a0e126a395a07355d890cbc908bf44e933329298cd62aa5)
(k 7 11 0x7da0e86c5501042926fb41e2a2ec9d24d0380d64267075da2a80cbc8093a2750a09d83aec59881a760f019aa641a68b23283cec549168513e548a345a4c8cc0d3a21a9325e909a4a48a32fe1b35093838937dd662a1169aa747715252d0f4588b2a54622d8e932849c94b31cbf908652fe6b038085499ca5a6a7731d0f226909fd76a5)))))
(br 86
(br 138
(br 124
(k 7 12 0x1231bca522e2c69a93444c71f66313a1766331df648dfe48dee1227baec879ee7fa2cc7146459f67f98e8665c649f90f95a2e3b83ba448f6384b1bd111964fe22fb31837927271464e9274332cea0c79dbed1345cf71f67b8bf8bc4422e6e22cb743529fc27d121966f459114384e995261dc8510e215460df3b3fd174310f28cf7a1a4c5188b7bb2ceaa90cb87913458499453ab7)
(br 136
(k 6 9 0x49cb71fed325e5f94690836a8c69c854b1727c545f69388922c7d9ee7f5288911642912a56992b3ec870d32cac452676f746b1c9fa5635a768b887a6f179792b41cfb4389dcfdeea9)
(k 7 11 0x65a974d1a658c849088da6b1c42926a5a5e29a8d9fcbb24242b4cc7528d310d469a6c758c5c7d8a52c4499646d8b869a94b1908fb3dc1fc52962d336cb4485f67bced8e087898b72d045c4e7e8b8fb95a143dd139fa2e95a4c899ee95b2c9d83dd970f263139fa2e95a35531d)))
(br 142
(br 123
(k 7 12 0xcb3a90a2ed4b0d075294e21d4a50da9d3f91b03065a2c852763226e89b2cbf274fef911626445a94fe21442abe9da951ac714a08552a2e1a1b48b81885264a311152a2d8ed31f221c24ccb2fa3449a764a4eccb10e8d42891a273b0c722d1231e4622e7e7ca144c5238dc0c4c67e92a4c9f837a2c878de937cb2ceaa9)
(br 93
(k 6 9 0x7cbec23cea48d2d4694a4fdf2771f20f9a1c4d161f26525e1be2628dfe879d552930d33686d52c443a87c98f131527c8db3d1f236ac64a23446ac54b03)
(br 88
(k 6 9 0x99c9606b701b4ff230c6a58188994a3b9fcaf98df2a311a4986d81b4c21cca1ff2d40cea2348f528fb0de2d9fc8d34d0ac7)
(k 7 10 0x49421e89aa52643d96751233a93113228c8e4b03085a181bd264ed572dc4ca589f2dcb70392be4234abb1c55be50a10f34ceaa949843aa4c7888a59ac2dd0e5b8190f226f9152930a931cd3368f942c442463da14f9438c734d321523c8d33693f2dc8c5b9fe13e5b28e471b3ac0e7aa7))))
(br 134
(k 7 10 0x11349aec9918e24d76a51a6232bb266d33bac463a4a4294a2a3132a3252a2a55d836b4c1b6a269b1d6234c42a2449ca99290a4fcab69c1c22da6a57bc4444e4a49489c454e10a2db1d621d551465762324ee4f0724f1113b3a8a3a753b93c95eef9)
(br 124
(k 7 11 0x1030b655c4c638c7898a92dc5b48e073d20641c1bd2627cb7131239ea96899232dc0e669d2060ff96a124e9fd464cc47c9c328b67f63ac416cb293a718983bac4710b6750ee49a06658c8874f49d1164fcff499d552bb1763a93a32c88a2cfe28e41e769d9389f22c4992245aec458875db1c45a763224c499165121c429269d0cb4eed624ccba39fe919d552f7)
(k 7 11 0x992a2a50a581ac4549762ec65d35323dd4a34c699b442b1d62ff1039194a31c91c0e7a14a22d3b69c0c2888b3ed0ea907f7da76c77b8d3126a908b69a644f606545133dc87cf58e54a34a55d8d316e699b434c6d9f93b0da9945e4611a8f83853a348f52b1d6311)))))
(br 82
(br 138
(br 136
(k 7 13 0x3dc2ee67070f74d49fb4d8efb20e11ac72a61f2b0faaa85d9167f2a4bf28eda17ea37b8a334c51aa49f08f589467bb1df617e519eea91525b5627bb1e0f3b0f728cd37c9663dc44a8d52ab12669976638c72ecd3908bb07b19d1ac758854b4d7e153371213f9a62ed527d1213f9b54717)
(br 66
(k 6 11 0x276b72429598efb3dc5b9213dd665345f8ab51cd4af91ba69573f0aba088b41ca346e9b49548a6c1d8eff025f0d9dadd258783fa8cc77d8a331c5897ed383c5c2c4a33fd133de4af9)
(k 7 11 0x10d25a8690d45e36a30a39a8a11a6938bc1c22da622d46b722e868c71f69989369c846984991eb163c5e0e4ac34ca949834aa47da369f9a849aa4d363bfc7da0e41e763b92717518a32a56f4d058ace9263889a674d9088f0fe4e9a658adc4587f2c4ee22ca934d26a38b8b131c9d226d309dbdcee1f4754989d2268bcad6134a8c8baddf325)))
(br 134
(br 136
(k 7 11 0x113130770f6999b6760da975187d98c3ed174287b369fc368ce8d6391769ac4698d30de63a7f51899460c6891a66d58899c64a934e5ebb0c75d8bb31d32276b11fcc72369d956a9428bf085224bf54d054620e5f93b2ae5e8508997a8da6f7)
(k 7 13 0x7bcbc46ea2548bf5b9a67d85f9624bd2733878a9264a797e69a8def3b1164e9ee5b89d44c9f93a69ac428ceef71ee1b53abf928bb0891dcfe47ac4a7bdc7bafe370318e2fc28cbf9dce51b26a2fd0b2f25e5fc1d3a28cd320e69b1d6215251cee0241c519dd7717162898a37b8bb12b9997669ac4559279dbde0ef9))
(br 123
(k 7 10 0x2ac559f69d8a93e6d63f166639f20fd0f5499c9098f2f0a918c5fcee071b092c9d1934e064644ec95f212f45c6445b4d8e991111565fa15524644c63692aa431ac6062c455c64a2a8e27cbf9dc95f21dc899f68953c2247d5d9f7191fe2fb4d8ea3)
(br 128
(k 6 10 0xb70ab4ed52a31464fbec54a267d93228c8b5b8a1aa42ea9a9d932b78dc845d89351a3717132928a3265133eeae44cfb2665ac711e5b87f2fd3228c51d3c4eafe4b03)
(k 7 10 0x12e45c635191718da6f91467f8a3445f6c722289a568cc0c6388f2dc31a8d6224d3a31c22d0a4ad269d22eb17f88ca273b4461e4ad192dd111132c457e9f4b13ebf4ec960733036ac606224899b5f254858a275163888be50322697b1d320b60fe6d18d2f3521e3fbe4968f2224798cb1c43cff8887fa1e7949aa546bb)))))
(br 138
(k 7 10 0x16e65aa49f16e65a76b329b350b7a68a124251a4e4a20ea92cd0b17049c9483a1a858bac4518754ed175356e4844d51a5bacc3a93f4ad171d636a9428899ee53562b329a4fd2b3aaa5971d2267fa4e3f837c4c5fbfda627c7f88b4997e7f1ee8b88b7fb4d462267da1c8787b22e267dd34535f692c5d6ef9)
(k 7 13 0x8397f25099add0732d0e5f947352ca9290a21ca32fe6a990b732d2516e8559ac42cd0a9283d8db2f4951b3a897a367549411313999ee5485bc3d66859d8851d421c994285b2fd3f27ea7c8ceb1b0b19a9265b8b1918f7299339582dceb315fc96063dcb12329949425c87acd3285152918da3d87b8ca567565c744cd0a4cc0e251a7d272734c5d8a321e6735087596667ba160e152bb4cc83bde4af9))))))))))
(br 124
(br 98
(br 85
(br 125
(br 81
(br 127
(k 7 10 0x32c19725b784f6232b06765cee1e49484aa32f0cb8ac8eae6b0679d935a189d951919dc594ce84923a898eae932a21135195891d5d265153d50aec2b5422b622494f219a9ec46a24f4cd2b4669c61210a56cf41a4ee4fc953b33)
(br 151
(k 7 11 0x4e51113d579964449e434b721aa54d49ec4682524b995c3c2549d3595142a764f4ad5090d13b3d27a16e52d6e1a2dca54e9ad5e1139ed05272726a1a2af8689349468cd61219c6891322abc8ca269d08d1149d3592b2f66349c267a11349cf5190879ec442929395a1e88cd6a357042c653527a9ac46a24455f1119ea1b4155e1333)
(k 7 10 0x49d3b32d1112b50a768b8a122e9393afc546ae9d84e5259dd748a93a58e1a669ae2e1139ea1b390cd2473d14b0d9ca4a6b93abc44a1a65895c367250e2e43539528cb4cc999ac3592b9c89e9f46365cee6a50d3345d6e48533212b6cad1719a9ecee230f)))
(br 101
(k 7 11 0x9ea1a9306b4a99c909214bc97ccce6cd1114569e465111c486c265e5bc40a9c97a4c889029d90d1524f919552ab412c266a7b0da9cce7e4fca8a7e3b94344c9f2f87a5c44d239f88ccbd132b723ab891a267d13d4ab364244e1eaf129486c61aea6119b1a0e762430fa1888cfc53bfe2610c27b3f53d8e4624a8ca233f0a988915accec9fc8c90888cfc799ea1a66d7e66c7)
(br 86
(k 7 12 0x49c9c45ccc509270f09ea14938793345b342c64a123abc951329c44eb2496467fccd0a55d3f0b15967eff226425630f498851b489a2622971219fa1e21e3fc6f36a1cbf0e2cdab86f33489a262253489a4255d7f2506f89cf542bb0e29287129ca1c4c3ec950a109a1cf4b69337f93310e763fcbfabc954227b232273327a29aff99c9622c7)
(br 91
(k 7 9 0x7724c9eb3449a6687a2c979438789523487a2c36a26222ae99bfc4a87740945425130f49833a34a68ffb19b43b90f49a7542bb19a227279e90d2268d24e1c646cda289344ca5089cf502cd9093d334a9a4c45c4e1eaf)
(br 131
(k 7 11 0x93a2caf2b62c52392b1c48c93869219e92312157a4e4a5c8a693a22caf2759b21ad89726a88c3c86a9a668cd255254e9bc4aa7cff99a144b8cd6386391187d6ce618f5b2ec88b3686242af15ebb31e462bc5fd5c979fe5f9b411748edaaf3e8ab9f4a54ec84aaada86c3d261774d574339ac9d0ff90d54979ff2512e5d91197c347fa7688b366671)
(k 7 12 0x334ff53a5c38913336c611a49ab93d33642af22e91b1c0d66722e1e5350d12a53a2690cf42567b0f21245a7a29f533fe9a53d2f86ccd2e27b132469793d89d5c9ec3d21579132262c51399d3499c3441a4a5393f89cf58e26a86cbcff4f48b28a2273d90abc44cd653b1c0934aa067b0f25e254b12e4714b87fcfd8e45ccd9a85))))))
(br 137
(br 126
(br 143
(br 104
(k 6 9 0x711eca39dd24254d3250fa1a6a2668792549daccf4254898ba7631caf4bc2d8f73b40ce41533993e8156879204a99cc9f4a89f0ce4993a811d5422dd1331)
(br 68
(k 6 11 0x38dad430579d854a863eced4aa31ec9ccbcb709d28d3e4552f44517330c72ed334fe2228c9fd56420c72ecaf2996e1f5476d1ee7317)
(k 7 11 0xa104e9a441509052a41ed16813e882a547d5cc9428d3e13d1556427abf112dd17330d213a69508c71728b20a9c6388ba4d7613ec705f27c7245d4327b351622e5b4c47d4e8a318e970ea1473b52a2cf22745192f45d8e4e94c52a2d42ad1314bd5250831eaf2f0d23e873988bb2bd4b53928a5ce45bcfe2ebf)))
(br 99
(k 7 10 0x4fd3b09321489a0bfc5967e44c5c4995e24c49b467e43c24e1e8b346764f432e86a7345ff3127e4fe768b89332d3f10a4f9973b7fc9424da228e2f27102888850de932bc7d548af0fa41ce293528bb29c389b4a5508888a3ad88b5d845a14a349d0517345132f)
(br 66
(br 153
(k 7 11 0x16525434cc64fa2498aa428c86aca8b11e41cded35c83793eaccc5522748b34d126913125cd3334de116a9ac88ba2ca12a6227515f4bce62848f274cd4582aab29d4b888a773f13f1720e8ccbda681112959462249f2752e2056527c3ea2e1a47d4fa25a6ff)
(k 7 11 0x549128b0fa6b15e698893e88945d6c2a4633792f4fc4b9130f45a4c2bcd3ad8d33596e4fc8b0a2af498d37f88b2bd03250959ada611ea3112afadc5c2761e19b3f43d164b837a224444b4653d40cbda6a7))
(br 55
(k 7 11 0x731336590f19649ccccea9053a66a124e1e9d26625f270e30f49a2c6595154c8b498ff22c932becb99a5c40845d03111a254a4c41902a13384bd5340a84934e899cbc509270f45aec2ee566888b44895a043692f4592e8988996d311225c4f5022727168a742dda29513a8935849e2e95916714992b12b49502225a21c5172f45d76af)
(k 7 10 0x8b28c4093343916a1069a0666cb24a35887a2d7623c69a7cff99843d163fda28baec8b834a74d37fccd421a7251a7336584e9f49fb445f9fe2fc90bfd471722e9da8227e93d4cb2c5d7e2833b87a2d274b)))))
(br 146
(br 86
(k 7 10 0x204206668b1271f502f70459363e659332465296c9fa66426ae9368827e4e5510a49c2562970936889d16d1124d0213a8109d4fd26479b499a428b50aec6888fccc50c9d164e9271164fc7e1223c8b27dee4441c63e58a4ccb0ff9891184a84cea308d0fa855888b2154232c105166d215022667923e97a2ca9c24f723e8495345c9c96c7)
(br 78
(k 6 13 0x102af26284a84498b62daa6cad3f27c2fcff499b6ae24e425953b999c49f89faba423fe668517624ca122eaf9093f22e66b70bf498bf8f8bf4a88b257054245fcc54226293295a2a3)
(br 70
(br 104
(k 4 5 0x639173b2ae8fadc509264f9091e42d99e3ea3)
(br 131
(k 6 9 0x99cfcf71263dd1e4fcc734dfe4fd5c519a64593f55e7a536660fa9f7bc445198e7b899cbcff69b2c0e2c7206ae5754b55d76206b64edeeaf)
(k 7 12 0x9731c5d92e57a3c6995e63b2cb70972bea625d3e2dd160579f4f250a8c3c8facb63daca991618c5931cb10a242892b91799c658b75d8249f55e32d8e8115e42aae99818c812dabcd3478f734caf6588f2bc99bfc478fab1285472b0a3214c73999628cc71cc63b2cf21cc9f45840aec95a2a935791148ca6bfdef19)))
(br 134
(k 5 8 0x13f4cc7bb2ca69ee998bb34cafada3c8892652a8c51b442bcf7478a52a546bf)
(br 62
(k 7 11 0x27a970c7498d325e220b949d6cf713e7b57c1c4ba9a851117b8f74b885698a58b12dc8cf757a3c22cbe4793e0a2b92c55e1ee8f0d29f12627cd67babe5622c7f93ed32bcf78c8a52a57e14a9ec7caf0e61a43f7bc44cea315227d7218eb12a48228caf266d33de561273d4cc57bde0ecb)
(k 7 12 0x4796e28d263dd9624ccb126478f669a860e126a3146a568847aecc714252a8d7e49c65cacd12fc4b97663cfc2fca350a2c2a51e4ad0788835a15fed30de41e227f97ef7a691123c639a6cb2dc54841916a331d4225ccb10949916a31528f214b76b23e9f9fe254a12148e9c91114242bfdee1464b98f1f4fcff6599c4ac8fcfd7663863a85ee45a067a6d))))))
(br 136
(br 134
(k 7 9 0x3dc9793f8fa2c31e5e8f93f958cd56a9c579a65dab65f8d31262b6b727518892b58f1713d58c8b0879eb4e5e1765191669a2466ab62e12e1854645a2469d14568429a45595d34699462b4b9225160d28b54cf6bf33)
(k 7 11 0x3dd3322e45afc8b93b57e671905b8f855d02cd1f64227e97102bb0851b65ed311a08234a34cd4295ac7538518b653aa7570b657c43d4d461968763c7c468d3ab8468eb635198e2aea331d0f2f84869a1c42bfc42d7c448e6154677fcac548854b858e82afc254632ca319a3ea15a69f061468ad1eb1c47e76081428d3630a32b6c687978448be6925c5510a66a0444942adafa2e673d))
(br 101
(br 132
(k 6 11 0x7d097a8cc7043cbd62449f67227ca99b50b3d12a54c4f8da3acbd0a0ea851527195c34838b11269ca54978b6859eb34498891c49f4b92f126630713ea7d46246872258ead)
(k 7 11 0xc74290f21ef795c3431d2142b34ad1294545690b3d358c74993d0f2ad8f8a6c85397b9f49e90d4093d127153e8ad15b0d07186a9aa913ecd15197b1c27c44b1e5ed33796f33095234f27b89521a215534fe7a814b807920ce54d468a142cf41bd2e46ab58e13d91cfc454da8c8971e46d11a3eb1c3698e13d02859ecbda6a7))
(br 86
(br 80
(k 6 8 0x31cd109331cda4ec24529166888d84c5422e6608222cbebb28c50c822ab1da257c8798f5308a4ecbe133d)
(br 73
(k 7 13 0xbb28c13d416ae6397aa65d90f10b5710fa9a2e979b547090e64252e10f4bcdb0951ac419d76810412f99a12f9ea4287904bf16d294bea344a2c4592f0b33f25e9fd5c8fa5e7fccd2e3fd2f4fc979fe2fccc208671c59b575d83e89cc351538c7d46d1)
(k 7 12 0x45cd1505152465b51248e2a0fa84a25239e8295599dc36725b21e1ad1f63a421f51231d021ee9f31cac90244a2c7d99863a04b1538a318c892c6124ccc72c471154a69f5098a8c71598fa2c5bccc204639c66266a9c5192f63c5ca9a2e43ca397c261a85)))
(br 91
(k 7 11 0x9f8e627c3c4289339b3444926242cd8fa2ca59162fda20e244c3cabcbe12345094cd424248b4291717e44a728b272d18fa8c9e8e29c8670f238c248b11a4e52ad149899a2e4fda34d50aec4487121a9ed6444a4d161133941e1211966d162e13d4ab35a2af)
(br 131
(k 7 10 0x102529a212a429ae2eaf09dcce9a05961e932bea7099c94b55d2127e908d3b2a77331533792f49c250b3d0af24d3d1a237cc69a505179c88b2845052937abc4b94b578a0c3d1643d4b5189c9f48788b45d5e8d63a4ce305)
(k 7 11 0xcd0a52829382844d74aeb462a2bc959a293869c4999427f84e95e7d344b10da668af3eb1d274d27a13aa69f48b8a893868259270d2ae25caf49cf612850fa828a508d1161258a4e1a06d49c247d12657c5c8f90915e8fc5d270d448932957e47c9992f84a844581b6572f84a4d239e88fa842bd1f9ec8c6693a8f95e8691f46a4c2bc9d9131f86a95a339))))))))
(br 101
(br 123
(br 153
(k 7 11 0x19b0d10d2a47731e5e4644b9530da99bc8c8338e29723e1a31cb2a5c92a32254a9869ccd337dac84a335924a12e7d8f92f47cde8492b87a321a666a0437a12a986cd4514b98688f518812240cf4530a358e0fa7311f40a5d9a4953d07137c355311)
(k 7 10 0x8c86f9292563cbca99a6111a993d51c7cfa2227faa4c720e11e7d888ad7fa8c8880c35d46c55fed392cec2059a426b220aaf21ecd3e93d0df0d54884b35fe2bc84837c24da909cea60fa47c24849093ecd484bfd4623c3e87322a7d10e479b66a435032f08ad369e1f50d047a161a4969a6d979bda72b))
(br 127
(k 7 12 0x3f47d27b0909329e56cd21e83a3e929251f4cd24aad2628fd0ca5a3f2b84a8c58e4a4648ca2a84c943e94e1523e94244cf49e88aad84c7e861f44f4f2a715a66c249fa12424f32591b1c48cfa48e1213c3eb1c1f4864551949cec4691527e6b3ec8e4ad3)
(br 135
(br 153
(k 6 9 0x1e48489f2f27a86a54868ce4f4f247c9ecacfa444428e30d84aa48892b3e90d84a8ca6a2a11a3788d499e4b186835cfc919e67ac70278ee2349363a5679b192f29c932567d9f84bd270d4d612cd)
(k 7 10 0x9714ecd12e23f11669f444612a91096692e9312627b1124e12a32629584292e9312b47e22a33ecec639524c4f2668b1aa34112e20a79a0c7cfa4bc7913197b1c27b2f3cb354e1119ecac2b4459ecbe134310d2b4f2669454d53d15e3349721cac578de4bc7c51a7e4f51f578f3413e82c73d3ca5c21846c34a19263ecf4f2c75387d12ead2569ab34428970f2a3498852967154c361323))
(k 7 12 0x909fa0f30d3348f8867d0f34b91abc4983c90c2dc7c9315e3cd2e46c713e55d4b8f923578af9291f52c8fa972384a8c9793e48c4263f532a66f19a21a469faba564fc869e5093f68221d2b4bc84a7d464341ad3e2c4cd1e4df571095192f1bcf34163ccc978af0fdb79266f958ad9266f07dadabe4606ba99bc24c8d204be25c4b912c737cbe66d3))))
(br 105
(br 131
(br 136
(k 6 9 0x334919332c4cd24697a8eb65f1234bd1712fa2cce1a711ee1f5468b93d84838cbc8f1bcff99ae44f4f7a28b128d212133d9581c68b2f071a6bfe6725)
(k 7 11 0x8105b21e1a66c8c929252b70d0c6cd919bc4d6464ce4aff10a4793324b237f8d145c8f27a4ce4a24292ccdfaffb2a4c4e909428596665f2e5099e85f25697a468f266ff9288f4bd1712115590c5e66ff7ea8410dada4ac797a2e4850934424e7b2524268a1292cbc434fda8c5e562ec6b12a38a4b2907b28c492166a8688d2747d92d6c19a9ea1b5bac838c349d498938bd9646af))
(k 7 11 0x4250d10d27a4ae1b094290950cbc95a465293b48d3e1bc52d5ca10a58a8a514aa986cec849574ecfb2347c94669454f66613e47843a14449c65f338693d1369ed7c4dcec4f447db4fb2392c4425268bf63256c931694fcda11a79a2aae51c8c5190aad8d14988f5d83e94c9b445ef3b27a17ba793e8f28e76147494f61226d3d88cce4aff))
(br 145
(br 131
(br 146
(k 6 10 0x2a656a1b090e29d266abaeca3093234e22c612c7051a74a9162829f6ae59424d1a5b4fa28d3b1fa5abc23f4b368854e831e3f4b09f2be76b6d5c28e2216c7157d14faf7)
(br 92
(k 6 8 0x43ccd21e21666972664451ea322ebb0a3146858693566c2447d053e8b1254a3868a2d6d9a1f67aaf0a32167af7)
(br 74
(k 7 14 0x22e56da2af006bada3e713eabc3ebdeda3dd331f509146144e2d14e82763e4ad5ed166cd428caf3e93b0510a215113fe6628caf214579ef113ecf457a1e2a4389e449a76668b85455e712ae1e493b2a16130d)
(k 7 11 0x1a33518e4ec142750b0d19a425762123cab58e1a23ea427921b09518b09f4cd4353d5787b28c8797651ab53a2ecc71053ea8c5687d51c3c5d9178f9e43d94656a749ac24469394e96e4789d2349ca227d51abeda5f15e212579ef5d1ee15ed151a744384eb4509519ef6d04eabda2cd9a8c723eaf15e4c53963c5c57b460a0d64998e51abc425270f2831f0cda2a835b0a3336ae1e4426b6a3a0cce1a71))))
(br 123
(k 7 9 0x8fa327d26227657090fa8283ecae133913147d158480b6799ec7d4ead2824ce325047d15a4b97666a9e7b112224e9451023b8c68f5798e4ac9f0c62da3c9ea321ad0595abd4613b23357444da8f0693ea8d5325)
(k 7 12 0x4348682766a82ab70995d2484a2e6893d8f85b66a56e0b0926a9eb46573919a50eca274cdab8af8693d19a336da84d0e3eb709d29309344a798a3e2db1f8a849a3ea79e884a4c84d261aad0ad5251f8a85b91e569bc4b8635188f579f45d8ad23d2ea79ec4447cfa47e122328faec47e12a35b887d0c8fc555a214934cc4693f9e89ea4d6e56aec42562424f2c72ae9992b2b6124ea8e4aff)))
(br 153
(k 7 11 0x434715349da3f39142336d6408cd4994aad12a529262b4954593afd126456924553d13f2754ecd8fadc15443a2c56c267a2050966c44a083923f4121e7623e2e424436234197c1c8496e569354f49ecae2213a4862f1f22e8f86788cadfa4844e8ad9e9fb1f043c267b11838499cc4fd7284cf42b67e294f24ec864aff)
(k 7 11 0x1fa425213f622ff04094a88c3d5a08b319c5fb5305288b889c5fa1a24d22a7129d5a444224f63f4e21031f444e69522e84ae60f4322e479174255a2b48b9a2fd7f8b924a68a128f24aad212929fa5451f869c60e932be9797e7b8f77f84e8952e6a30f2734947c2b6a3118b8f743c2e49c9161e9314ba4a0e92bfc1850f4699b118482757e8fa4c38c3da2a3)))))))
(br 91
(br 125
(br 87
(k 7 10 0x8992b3d2ecb197681a6c46a8c9b8a32069393840cd5134dc13c89a7d03b5c9c87a272f28d3440840d14a3468c1534ad28897a8d1322687d4c5364e4966f0333890cdc9ea6e97a8ede43c40e9b270d226cad346da84cdd2f49ca440840c46b613a56c844686b4ea8c2055b46d164a24ea31274deb74527297c3e1a5349309b3466ea348e2b17)
(br 81
(br 163
(k 7 10 0x1372669290393d35174a4919094290922e9d509338888ccd44ea133d81d7ca694d115a6cce9211b4d8890918284cf6069f21a8489d305095081dd830d426ae21e232f22e50888a12424ef2fab8a505b4a93a932864ebf)
(br 53
(k 6 9 0x3ca541e4c6434cd2762e850f213f270c72f29699bfe9a2349d948bf43c3c93b4b8ba4c46933a6885224bf31a2f11)
(k 7 12 0x792146893e8d15f99c341de66cd089284da22c8766887d25194e81a4f69511134a24790f61b4c643a8443cc643a167a4cc4bcc643a2e9308787a161a0c63ba2f0f266ff1fdcc99a469788924a9ca5ea50d29d8b81a50936894c24ba8919a45cd25ca748ba35260ef2921e9790f2e98ca59238ac5d42133afa4663246879239bca41b48d2da9d92c5e075d)))
(br 93
(k 7 11 0x12925309a3ccc89a462224d606a512a89a84ff5f08b13c6354e662226593d571fe474f02766b5791821e23531265098e66ff115998a19268b1269d908a132d0314da9a4e530f14a86a128789d13b574985292a6310287888ad6592143c6350cbc908ff43d2608d2064a97d150fa49214be224960717)
(br 102
(k 6 9 0x22e931273326621419cc711419961dc872666345d270f119444932224998e668b0ce4ccf245d1621e5fd34222954dd7e7a2744dd7e6b03)
(k 7 11 0x7728489a2c948692e62e999164a494a2e811274562e69253092e61e9313e22cfe22d7e48445926bf9a826c9387ca67b0313e13f474a51749888a52a6d3c23294d4ede535fe939993318c286522869a4362e830589fcee4bcc654e52435458ba4e1e21f1712a5284ac46666345852cda99a7cbf04a66e5b22d3e49d7e2a72987cf606c1)))))
(br 129
(br 93
(br 130
(k 6 10 0x848d187c8c0de2b49db2c3e8650d5ba6c5c84a2e51e53130919b4b496e7f25212346ae0833d24253d751705d9eb4412a4696c9d9ec26864c468cf5fa27f1728655e7b5f27a9fc8e4b1f)
(br 139
(k 5 8 0x4644d8df3113927e7f5162623e8d275462be8fd0e432528e44caca271f9c91910637c4e66fd)
(k 7 11 0x9546513424d127a1e64a1e499a26423f53511250884c7d2b3d0f25193d4ac96be6319a1a313989479091399820dff334fe4b4d146898de4851315f92c7d0f4592144c2864140879304a22543ca349d34cf4a1a9a60b354e28d13334a385ba1cf6122be8d254a3089235464251f23e5b4acf416e86a6b35a329)))
(br 101
(k 6 9 0x8fc142566e8f82db3dafc7c514f737b7c941fe6e56c245691f4fc7922e6616c514d44aca48fc161220a8d11a42ac54ecd)
(br 69
(br 130
(k 7 10 0xaea127ec7c5f94b56eda2871f1a256d6cf72514d4e4fd898449a2fd8fd1cb6ab27ea7210244d36622c34b0814d95a2057f5b92c5c2bd2743e5249d1715aa69fa368b94ec3e6229b274fe4a113351464ecf43693a51c949485b276621145b274b99ebf63f6b)
(br 139
(k 7 11 0x2530726e5fcc44cd3183a045fa96a28ad1729d9093151c94294ca4dd290d3494948ca4a9d0ba9560822a54ad20e9ba3292a429ca94f220d072724e6db1f17e66a8a4a457c86db372664ce2290a73134486093b1329226cad9bb3502fd)
(k 7 10 0x5fd4c9e8d1a193d8391343e9a24cbf7e9132fe4b5b29a7e81a53abf928fd1fb5327887a274d26efd32889c2484d0c51e274d3f447d13afc94f74b07122546898c1224819e8816689d13a815f81a67a951a244a8c3387f29e86cd15a4eafc5b6b23e19a4a5fb1f0ad286a551eba57e67210de418adaf97f25ad9472272927a4cd297e8a7a6c649fc949e9fa4d4fd66c7ed663)))
(br 77
(br 146
(k 7 11 0x828ff99a3452a9a2c4bf40831a2eb122ebfae9170a75b4b71f829b44a94952d5352bf49188ba84792b6424dd537eabc4a87eabd0a1b45d3c8c11e4948f2ff2bd1aa317e1460a14717415421449894b171238494b053c8bf24299d7c9196d029d)
(k 7 11 0x2be613fc8ca6213b1f82824e7e9b88399c649b93790a5228e731f7ec5c8ba0e1472919a4e947058fc2445dfa4148cbf58243d191fb3727a7ec7d464a517414fd08d8cd359ad10794a8d14688d2c47ea9a796689e99a7ec7d8220a792053aa7))
(br 61
(k 7 12 0x494578cd8ca4ad1226588af276963354e3049d33450e7a56d2e122bccd68ca42b48d5783fd2d214e8832433713b4b7e8671e4af2269bbf59b171099e909689230aa5cc5c3fc253a424d11a294c4d9a1fad157c148284c6b649646a59fc7ec7c3f8fd8f9862e47cff5391f0839382da54830b64ed7e3f3d22e4949ec7e0a94d2e121e5092ba13750e128d8293111b099e9317ec7c334fd4493742abda2a3)
(k 6 7 0x10515782c251722e68b3482a1224a8d8b89ec15a2c11294164a21460a0c2fcf2938b91713d8fc1446ca61220a952148d20a5fa4da2a3))))))
(br 101
(k 7 11 0x9313f0722c4da6625448cf29b8489f895319e54f0f10f468ff1170f4088b484ff41d124fc50cf30f0831321e4fc8b89a354e1bca722611b3187a2ccd2241be1e2870f2354e43d16795689f93d84c3c24e67070ce9fa664fc6753a131350aec878632c619b21a5a7d25031a153e0d631cf52b0911aaca2e26af)
(br 93
(br 137
(br 80
(k 6 8 0x9f8df254cc9fb4491926494d1a9ca44bece4950908aa6b467f0506fa2a429f8af47e9647ca69fca3829390fe2950637ccdfb17)
(k 7 10 0x4951ad11164951aad12594846a9c9d43a2e690cd2255a4a88911722d126f52884cf4369168753486c5d1b110792755a92841c252a54d594587ea0da206f45a949d0d141a549ca4aa6a8a8d8babc408898488315a2355f4b8b808246ab63e57d2ca9c3d1612b1f13d3f52aaf08246ab5a293))
(br 145
(k 7 12 0x31c553d41429e6a82b349ea0a4f50553db509057b4450a9e7a142a73460a3bcc4289270d09531a4a1dc26acd4a942638491f2844992aaf68c1c289093194206d56b4526ff13182a1a4fd4b28e4a4650d49692435254163e3362317)
(k 7 10 0x4fc94a2ea10958bc7d111538f85194e4252b3d0a760b362218d175093122c418cd3892b0949c3c8892510f1fa98a6c853d24b111a2939f925095af9071f12a56a4c569fa1273f9ea84c60837ec7e2eff)))
(br 69
(k 6 9 0xbf106939174169657e1e2757f1f13e8fa1e8507f27e6e10e8bc7e961e48d878318712e8d2952257e9312a4294a21a7ec5cf21c51aaf)
(k 7 12 0x6597a1ea72224295f170af42b4427d263451757d2c2151f68894a0a145294167a5fc2450a124145127e3e5350ad1ab9172129f12650afe4e2fca70bf93c5c8f88293f232feaed1ad89f20e5f93f090bf498bf508652fe3e57c5c0cd4aca5175f90a5089f45e3e28e8ba0ca157b46967b))))))
(br 79
(br 101
(br 127
(k 7 13 0x11f29d0914d369fa44e4ac106316d4e5364a07f94cf612a929a5c88d3ed82334ad40c43a534b84a8c3a8da3e824c7d589721f5532524658e76fb2a87d08792c8c8a87510b4d53a4b132460b72589bee7e226a7206898ad91c9415b1328e4afb609030ea438873e99a56c8e12c709a92f9ebec3a90a369473ec95624942ecf49ec249294724e7afb147929f552d3)
(br 129
(br 145
(k 7 11 0x7d3349993f7dcf49e8fb2524a212538fb356687d8c1998d3539449286b7d94ea92227d9e9d423438a427d3366a182fb18254a9e7a0fab1145548fb3d9298c2b64a9e99a494ad549352733d494fb290896695a3054e9291f26a3895b574e457c94fb05)
(k 7 12 0x4a50523246445c7c30632889d67a304b97e88cb046690a36ac69a48445c7e0b590214b6c127a1fc8566b4d4e7d944368609a645a9cfb9e894a2ca77eaa49e8cda690514d45ca6263f466cd4ab9fb058f882a2c1ed2ba7abc89b4e427d))
(br 125
(br 105
(k 6 9 0xa921ab153c8a9612233d90cdc4954d9992588a322247d4f49e8fb2589d1c44d19ae919a685348736c6499887a2c443aa5243c267a28b3d1825887154cce1b2f)
(br 99
(k 6 10 0x8accc4f652464ad1f64b1308ad3c58cfe66031dbe2a88cdd0751899b043ea2d370be48519494d631cfe273b06353caea394e9982c45d564b67f0872c4a73329e7f23)
(k 7 11 0x4f509071536764f52991b0449893276a989893115ac9533b99a2c1acaca7a909fe460ff232433b899262b25324c2b6529daa44be9a9dae666970a5cbc52ccb3b5487d5c856a972f8492526f294bc4991522b594467691ccd82a304d62a88cdd2f51a2644c41cfb294fe46af)))
(br 131
(br 153
(k 6 10 0x3049728c8b08b52c6f6398312954983414bcbc1bd521bd821fb59334358baa94588b3054622c609174b113389bd8e22c7d0fdacb044991f3eae428e3ea94bcec608ad4f4cd4b98e3365323)
(k 7 9 0x9da5c45b1c505259da8c4594b4fe4a25caf28c4b8dec79792528ca59053f4de52c7d92abc2be96153259fa2e8f13094c25461fc94c8440c95090e22af29909f55e4f529494a891f579f444cea2247d3187d94c258f23))
(br 105
(k 7 10 0x1414942c623330589f4fe27b3f53c8c54925105368cd44a7b09b7837ac486a7aa6aa666214a68811d47d9eaa48b53cbc4a925578cd495620db254f5524f45318c46c147e92b4f4db5907f2167a66944a9538b12a499a24fb47)
(br 87
(k 7 12 0x1749ea049ca3290a521762a20a81174f74706f8acbc21416d82ad15a8dac95212b3d0fd54a244c552ad3787f22a4467a7e94b82d1c9ec7cfb41097b5a220852ea84950b65ca34ad379190de45cf4ad408852562e67a4c55a7515a81549214ac40ab4fb2515a4b8de2243aab64709)
(br 99
(k 7 10 0x172243732b4fb3f24ac1049a23375c87d26f5956a2c84829d091f55b578f90929d259fc8ca0a662b64a5345c9528c95b252a8408ea30c942da9d8226ea7125468fd494fab9049ac8faad45d1c3081f67b639185490b6322cde22c1f4d6415169722a18c759ea9a829bef6105b188ba686b4b88b4266e2048517253a34a69f6a33d10245c648f2f)
(k 7 10 0x9dcfd090869fa12cd27614ebec1081568889d572277590ea936082d1a49e9741768e755489bab446ae41faadac88d49b04498b651d11318814445d9daa67e8b0b92a47e9f6820faa92e64a15256c8e1222d092843ab041d53b8faa44f63eb999a5c12688a47413e83eae42daa5164ec25ceb2515a52d1a8b6089bd5c358759992697066a24adabc8e12a3))))))))
(br 125
(br 81
(br 136
(k 7 11 0xd73b45c4949dcdede1164191ac122691c268ec727615f5156f9dcf66e8b8a2cf68f032de22b2b8b849a5e6e2733d978495627d1123691a3ed34208b13ecf68ed329a9d8ff1a73b898a92e456c241f562d30d2c131831d8269c354b33)
(br 129
(k 6 8 0x9da6e4a494c4e8e8bce4909555b4e2a693a51d6d17e60a567b070af274930e22d93aa583a4615aa52bc4695ac12762f25)
(br 87
(k 6 9 0x49c56e5307056c564a4644e5a30d938274ad93a4c8d83cec83a7228b2311a69a4c58a964b17232275a22b438d2d1a07168a4da72f)
(k 7 11 0x69c9492d343064f23266a6a4aff05f9a74b49e4b170fa1f6125c92316252c5e721729d24f0914d3e90d1b49d2c526d397895274a526e4ae2e9792f3fe664bcaec5e965351793a4d83491474d4a53487525f331525c95b27498a520e16e4ab94e90d21b391471275d3e8a51a4349f55325698a521a8a9154bd073fe662c64e11a412e4434da3aa969693099a764a295234ce1a8a9a5833b))))
(br 131
(k 7 9 0xff030aeaaaad549833320657a540c71113d54919accee664844eeb6bf81a2c4f5824853a49ce64bcbf4849dc9d162c4953f8712e5212ca17e5b9dc9c5c9633327aa3c0d2e21a9ea541c52a7f246978714ad1491c855e93)
(br 96
(br 151
(k 6 8 0x4954d4341ee2693a2c8689349d2e1431324d162350d57d14ae911223099ea1a4250d4468ad314d1c42ea7486a0d2e435114590d445a733)
(k 7 10 0x8993b24e4e99d3413958cee6691c344693a24d5a2b562206935fc9435883162939f89da0c39a4e4e6389fa4c9fa4e41cf60617e46c942c4bf9dc344468a25483849459dcf5a628e51d628307120e8e2c4fed327e1fe4e81a4ca76b125899a62264fe4634dff2524e91c36d2113938a5699b44a91352c368a106b12fd8e7b))
(k 7 11 0xc7126af086c5c7d58b4c5484b95e9327ea3a66d35894c9992e4855e224a91c44f67e10ea7a29b418d0f3369cbc5c962819134f4b1c3497a26909f55e4353d639174bcbf29427b219d94d43490cf66e4968e4865eb1699ec222a6a4e262bc4ce7645e068b12e4595e4ea4e4a2bc4e9274fd2e12593c4d5e93b5889a4b032069d0224b6509fe2649642af31cf612599a5c498a1446668b2be5ead))))
(br 105
(br 129
(k 7 11 0x45cecdabf1290fe76a912544cf7a687d2d6a74267a2c59a03f92aa44599aa74793d3341f64ab13dc4429e3229d138284ad9a91a9c3da5255c5b95c267a4f420c935894b05117106bf52d748d0bf348bf52a764ac10bf4593b9285324a44d5e7b8b866a4282cac4dc5d4efd)
(br 137
(br 136
(k 7 11 0x28c97a2e3f68e630811427f21d824ccfd428712665368e7d5192c4f4cd14afda39514cc42bf4a38b96c9287d51841b0454a14224c22c4faa325851c5c868cd8ca7b3327a46c94b73b18e519478b8fd5ed5b978bf1fb2f1523f65e75099b048529863d1d4717b58bf10d42aa6768b1092bd125094a495627b)
(k 7 11 0xd29ecec4f55231c459b57ea127292925092d1e727d27692aa50a0fa3898c9296c3e9394489d07d9ca95a27b57a8c45917496564957e2a30d10d495468d68825a9c14e4b125a396e563dd5c14d533b4294d234424bb3d50b045288b428a70c122c7b52c5c0f6d122e8ebf508344a32dcec9e8174ff3b27a1667747689ed5efd))
(k 7 13 0x5fa84175429daa428e91c25499582c4a91f4692964b151a20d3352964b0d9da8c97a6646646495154354d4165649492c54999352964a295a30d9db04b58874d93d496464cc1f5625497f259dc447e8609177ed2c3f62e68cee322baa48c1446669b1820b12fd825317e54a3cb62fc3eac4f61627d16253518c10faa94dcee4aff)))
(br 129
(br 81
(br 69
(k 6 9 0xb69307d889fab925623526c127aa68657eaa44c51941cca4c47ec86ba1f4a9152bf92cec8291347c8ca7294a6f4b09b996333b7e85697f5b08d498ad52d2e4b17)
(br 132
(k 7 9 0x4a48bce489a468bc1d252468b9253e93922f07496966b23e2533d898832724e62f13a591f27a82c9d292629287d94c8d17ad9ec1827fca483a235f9e92928e35d7e6a4a4ff57e4a5649348d254e60b2b)
(k 7 12 0xb927a2be9da6a6b3ebdc9d89d9a9fac103e9ec55e472b152308972fcad1ec6b3ecedee41441926309193eced3a08d388834e8f72dcec4687fa74a22957e6160c943e9fa4685293b46572fd4953a20c4dd294edfa52e4a5b1ed8317)))
(br 69
(br 139
(k 6 10 0x429025cc1d050f62fe8a274ad44643250bf0a2a93292db36d64945cd2c8299b3b4790526ecd44cf64a47144d252e60efd)
(k 7 12 0x1052325756b426264659a47d2b82b044ae7a669194acc71111944d1e3d94f23e5644ccdb5bf42a493899721531319ab931854c4e530712b23c909ee22266c10bf3ded6ad1523057e8f20a3e9ee4a1f4930a9af92e479ac5792523d525d089a055a60972cd7e854c9415f4b9f42d8fea9928a91525d7ec4c4952e0ff2554bdccd14592afe0f3b))
(br 77
(k 7 11 0x84a84424f7368faa919a1f4c7334f606d1f64aa93351f11222334a9538a111750abc909eea992ab4998a9929fe2a2c72a4af8bbf448d5e23c9da9a5d3f47d1eead5492b0722e14e9dcf62245e9a8396d4ec45d4b5d0f622ebf47d34204a53690aad2364a09592cec465069ba4a4ac5dfac1)
(br 61
(k 7 11 0x3a8cd4285b3fc82c8cdac112a58827f6d36b0498a760a31cc1275fe2e4c707d5cabc5ca74414dec19dc949e9116689eb050713a56963259488989795a72c11822b64b2382c245899a578c7226fd60890c945cbf53b17)
(br 53
(k 6 10 0x2fc9dad72b1523f55f071091b4fd5493a8f1095493a275254252e3f55ead23255c2349d83cecff1572d92e0b757919fe53929233fe120ea5b1cd4ec1)
(k 7 13 0x4ad5752d3b2518e4b93a7d092ab4c1948569835782c245499a4e8cd608a92749d9fe2550595b0455e0a2e49faa4569725fa749faaec19d89d305fe539287eb34569faa915a9d3062e2b424a9e94eaec141c334ea41cad11a9eb065228ead135a3b060b2b8487e99a82b054e5b))))))
(br 69
(br 157
(k 7 12 0x830fa5451549cdc49afc4448bce5252d91124c695fdbc32abe57cb62231f4bc454d34741ccc60972548a92fcd242917579393f507ac8929825497e6911aafa38c12a49b9a460abd4a1a485029448e25d1b47507f7ea0e652fc1c5828d49d2c494fa5485cd64b61a57ef7)
(br 73
(k 6 9 0x10593a665b129b1a673711a14c5b3a88919460a360b4b03ac9d12bf038a360a2366e5ed275fcbc5c91a4cc7ec9cb62676b1fb7b9b838aa4890eaad1948da5863a257f17)
(k 7 10 0x52dfa9794a17f4ba38bf1317e8bf929d434a4b2905d112a59c9fa2fe4b17b5c7c8b8c62344187ea24b717b5abc3a90e2a4bf17e7b21c468a92d97e63a396310d9b91a2dccc2d97e7b089465065153929aa2cccb64e4a6ccd459b9275fdae2f11)))
(br 104
(k 7 11 0xf727469276468d21a6b23de462ea144e90545c3dcbe129305d4a93a528893487d12a4e4fb0927526bf05d4a94a1c51a1ee8303fd2e768d348a52744f4ba950d207b2504a504621ec14e28d49b04254851f526224851f6463489dcdd6b2e94a2945d0d72322e52e8e7b07255d4b3dcba52ced06af)
(br 132
(k 7 13 0x5b88d7c3ec8c2bc92c7c8fa2e5d2d85b2149615e8f96e464a491c14435059cc5d274b24e7b8c105d8f9272f44449ca67a25c5b568444c2895f84ec8c9ea0c91a2e5b2feb64942dab5072fd2327317a59ec4950d416461159bcbd232464de5f29139918becf65f054992f25e8b8a3a5f5782a4e92214669d44e92a429125d1f49b844a4cb68d57858d33afcf6232b)
(br 62
(k 6 11 0x14912f111268892c889ac34926429ec3f62e92adeab869a589720c349ae673b0a6a4d729d10a88842a67111065fc9676f7051cf73dc6506af)
(k 7 11 0x2727ea4c850fd95c449d3dc1fa3f59a892dabc258d63d93b4449c9fa9ec7cb6c10b92a4bf7b95e11a932bc2e4b1294da1c51a24cea5b14a4e8a4d2d1a2757e6960c9414a46b0622578f7274af119454b6c12fe7612e4ec5ccf5192ddbc4eafe4a44442ac4b91729d28e998a52548d888bf8fb044192b46abe2e61)))))))))
(br 88
(br 101
(br 127
(br 146
(k 7 9 0xa243d0d1311e4dc0c478909f5367baa45690313da1c24da106439b48d1f4c2a30514f329468852768d0f24695a3ea1d464ec8310f2349b1c4288521cda468fa06d3f8573e9543691a1d4873ed75364a44f6766d22a94a3426e2a439f526d3)
(k 7 10 0x88903609a69b12b9a828e5628e3e751a663a1c2e95b299ec24455291119ec85a60ef3b15b292aa94cd4948be2b90e4a4793b94748d3b2134321d8f3d51bec13694c0e7a0fb356084f4ea4ad0e6d5189aa349321d9a27a9a9d427aad46ca58ea7))
(br 73
(k 7 10 0x3e92f53a12a327a4bcde1bc7d0df199291f10a3ccbd4e2252f84b1c84982297254254648c7d2470907b979bd8e25e6f27e1f54597c944f65f0969c1c9f8a5aaf2f5193b10d9dcfc8690dac92984cbda6fb1094159a3ec3ca9c9487d1b60b0951882a9d09638b1929a2a9c94836a8cc782c264631c4558e6f19a0fa7751bee770f)
(br 67
(k 7 10 0x99ced361cd4e2669b29d9af72663f8379b4958ff3b7b8319b436bec1ccdaf712b3f83ecf67f2353b4c7bb1c8f9073dc3ec7e4a7d933266d3147ab98e31da71306192959538fa26b0d84bdc27bee5e4cc56c2469a4a434ad84c4c97bee46a3)
(k 7 12 0x1bc8f0e6a714ecd1537b9217d88189abc3ed5ed331c4788f668849fda663813940d1a6353d6418cb64d9f55e26c6095216ca933536304cd53c3c0fa5b4d91e11e53cf5520f23fa6d9b0320641d36d31522354ec7031a3431c344db36b2435520859ea549b3eabcdf23))))
(br 105
(br 81
(k 7 12 0xa5444f73ec49626319423bc8c7da4c26cfb4ad330f618cd76f8889cbed271712641c7724c234cd5350d4e656638babc7d9133ed0e8b817c7d3198e7b1ee4ae2613ca398df6874287b45d4210a6357845d094ee72fb49cbc9e93d83a128b91919b1145418f3b2268788cf5f6514792149d926425239e9b4418d64da34499f64aff)
(br 96
(k 7 10 0x959f481a549290a81887958f73fc3b9ed339d89299aff7da5c81a2e43a9c0f72541e468b8468fb257f8ff20e7fa1c368813f90d1be67178891706d92bfe069b1175f90d1f497c24868da1bd1a21cfb2545e0e115436768bcfca6886d5e768bafc8694d9993d2929ec354d36cbdf6464fb22e4ed172776d3e91746c95fe93)
(k 7 11 0x18c439ff339d9f69710ea727624b3b7fa2e27f3b3fd1710f2f7da4c438bf24c2fcc6a69133de769713b40cff36a6e4a142af24c435253fa6e2e4ec4387712ec79dbfc90c5c90886a5cdb2f7d9ec3ed26173250b936c2486a4afb43881a6c81831a0663dae1248488cbdf6970fa484c7978a126e2eaf29a214919b4fa4953d84836d35f65350d8ba4cf707)))
(br 125
(br 81
(k 7 10 0x43c8c0ee3eb068e93081a94f224d831707d1e43b8fac1499111270d8bc3c27a66c46a21067719a534fa936095718c929dc94a4c18e928892544c9e8938698eae8784cbc63a5e4dd391de2e49abc44529848c12768bc462a1267d266c12ba56c264a215111e4494ea24a794386d2969394c267aff)
(k 7 14 0xa7206276a6cfe229731c4983367e818ee63cec9098f1788abc4b8639ec3dc5d5e45c9b93d90a9a5362eaf49a1439881a9d3627f2314f2f3fc0b28f643cee4a6d29e7e84a4d2e63ab41ed5e133378fe57c8c879233fc5c4ce4aff4d80ff4b40d0f9dcf52512e578fe55e2a2bc7f869148688aa1a7f4d8975693b4be7b371473fe5240cababc86c3e7643e2e5b2daac90f1cc7f0b6af3e91943d2f66d3526c1))
(br 129
(br 73
(br 146
(k 7 11 0x11f2bc9fa3e1472b1ed5f290da31d1e3055a47d47050a33051e9f95e1e46d5f8a331c60afc518f6af3e8c12ae3db1cbf07d429073dabcdf3b182639465383fb1c3e91a40abcf717133468551e67a28d5a28cfa0daad15a4eebac10fa95a8e521475d2b62eff)
(k 6 12 0xa3147479fec129a8395a4f54d609bc51e7a4f466ab49eb06524652ba6866b060aa713515a0b67d2546d60a0e7fcf6522b4c182c2448d378ca0b17))
(k 7 10 0x23ec141c1f58254a3c4454e41e121f64a7b20e829112468f2a43db064b1711a1f5521eca9889255684dcda234b72560bfc4961256492c263e29d25579050af4dc94848b6c963e4954d579ee2e2133513388a133d0973695a25309468fa2127ba343691b5d2b87930494c241f676f73dc95fea3))
(br 139
(k 6 11 0xb7cec0caa5ce61a52e4b1f2bc92bfc31832a6f2f3fcaf499ac18d1e0fa933f9fe1393e96d5f2b0539fcda7b)
(k 7 12 0x92d2c92851eaf09979424952f8895f2b06131911638c13dcaf92cec848a71092851153cbcaf95884c7c538a184cbc1f444646a746abcc67b0c79d87923e6d12352d8248d5e7d9292f1ec8795f2b5388724b2911a3e95a5251f36c15472528290f0db052be563dcbe129318e4ad4e1ef3b31c7bcae4aff))))))
(br 125
(br 86
(k 7 10 0x2bc579121c5829310e8b87122527391262ba8ba52a114628c8b63cee86505555b62315016ce293898932bc4995e7151818c6d38a4d7e31c43aec8b2bd0204d976539be2f032bcf217e9722eaf2469787f4862e4fdfebb08b26e2e22e8b4389b7fb1d4325)
(br 96
(br 134
(k 6 9 0x48c8793797a4c2fcf61fc8d1b44fcb69b9e4712ae99a7e8798d273b146272aea8ea39d8a3d1622578bf28d5b1765f8bf51d1d2717)
(k 7 13 0xb69b8e2931338cc4497a2624d4627e8191345e72935f9234ed2927689a234709734caf97a2624c7b266ff5189b0d328cc6935fd74fa14689cec24d5f2322691913aecbc5d93651bfc31c9b3c92a0fe57d7547174687fa8c49afd3b2525243d572755d9d9374cd3b14fa1ca5fe1fcaf18f130c72ae777f95ea3918950934eafc4e93b24cafaea8e2f15))
(br 81
(k 7 11 0x1fc88c3c869a6bf1175f9ec4bd0f88a1c9284ec94ee22ad333622ff08b34e2a51c4e93baec5d2f0f26993aff139368ee1f6da4eafe4a1254e62e9d22e97b4e1a0637fb4c38a766a9318e3b88b4a65e22c44b1c97a72d18b8cd1e43ca2c4bd398bb4526af)
(k 6 11 0xd331caf15e639a70d12f51e6acd0868a192afda6638345275b57843a529722eaf13334d0ebb09fdb576234b69b5a62a55e243174e87f99c9d252af9a88bb4caf86a4ce307))))
(br 105
(br 127
(k 7 10 0x22a574cd8cb04344a19ac1c22e812673566c4431d5b3d91934460b1c4989d478c73dafc1f49d24d7ea39d9070534693ac15d88bced03103548aecec87609f445c873dd828d1a254a7537252263e9134466626c9329e31e324dcec4dc0e4a06d41e969306ba591922676a32329b8c12864a9b2529993b92aee2efd)
(br 139
(k 7 10 0x44ccd43457a0a869112baa12bd039284cd0ebb2222748d3dabc3790da5892d2d8e9338c1c5f8bf4987f2fe2222452e0e9ca4ad157a8c455054e849a7681c96ba4159a28c9b116418de2050e206a31128a9386b04389722425fd95421bd5e0debb28c2ed022ed1231c6f45c445f98ea113b1ed1251abe261ec53cf6578df214942ec8b20e6fa9ca606fd)
(k 7 10 0x256fd26711256458fd5d845bf5423dcbc2bd46285824352588c8c435253d88ab05424949ab3497c3622f72461365fc96224650507ba0a8f1be47256088cd1dfb032421bdfa8294b9286890544cf6af043cce1b11978931418694592c44254f792c0c4a4d649438b452618cc73dabe4707)))
(br 93
(br 139
(br 126
(k 7 11 0x1438798c43cb62257ea31492bd7ea58379c4b987a4c4988724e3e484955088724cb61471947d0614c86a3e8310e66a4cdf330ff47d2652d421fcaf47c21e3e304ff4b2d89cc7d1941888a1c7b0da63a4d7e2244be3e5095f5310e459073b10d4e44593a57a25027b08b44952226224ad729337c4c23f1911989a426f998bf225072424868f1f9483783898d7f1f9c853d0637860d757f435145fce64b03)
(br 86
(k 6 9 0x2574947d030812268206d2dd46731314995c544cd2328c87a4ce247d2f1131189c3428e4623e8127ea59b4a3143210f250b1e262fc9c879909be0725)
(k 7 11 0x112515030d0bf498af91850c951189a0612624d3a15f4531d1b252461332363f4b49c34e30719a4348d16c8f9fe86a0cce4e481c941ff3b40c299371f92a342fd0f49925227398fc34f21c486ce45fc949ca4a774ea8c57a068a89da3f130935fc0c8f90392c144151321c41936a392a36ba4548fa4b054e949445194159a43c83c8c3f94b246878fa1e37ccc47d515fc4e1ac1)))
(br 127
(k 7 10 0x1112224ec9389bf46084d582cd88819cc7358386721c98a564ae266f7eccc12e43b36224cd13266a3a53037ea9c99887898418fd90ccc958a156c4cce21c8326d52081254f64190f135f92b12b7e95b13256638c6534984693ac111a4ea8c4649b9d921a7bf42427b9bcce2847149ab4147358fa56274ad9dafe0725)
(br 145
(k 6 9 0x92a8c92a86c10777ba06839ec47c51687252564be1b0f40d82227154347b92725569bc6691911f82c0d132264e99b436089ca22979ef590638aa0a88d0d5aa7)
(k 7 10 0x3dc5391622e3e1b445bf4df131418fa225190799851a670f06722e67079d8c13f4ad15a2af254cc99cbe1a505337ec46268725628c3b9e4bf9d8bf819474bc54d7f1f106a931e262a4c740c8999a9795a4bc978712e6574160c3cde182485057ec7c2b63e30444ab68e2b4569be5f1315e21e3e1133f95f4ba385ca5e5f071419788956c3d1693))))
(br 129
(br 73
(br 130
(k 6 7 0x1398b9a2ad0d191a6a45e72c10898f94e8bbf4174bf0a315a7b2ec7e2e2bc4dcfc5195a4dc7e4725)
(br 126
(k 7 12 0x4ac4ad19539d466a424651fa5ca426e4a958a7494ea1dca5a8e52ff2429988f4fcaf15e6f146ff92cec224bf90a721bc94afe0e334bf1ff4b09b2b66f2115e3b947398f869147b2a8a0b6899069bb04b9ae974639522bd16898c8834dc0f2c728cf74b2967fafe4b17)
(k 7 11 0x22228d3383816d9aa719b3360cd40ff371bede9f8639a27b578a312ec111e518b29b5835d182ad1a29d5f89515e8fa8e4644c56c8459582bf17e63a56a37f8c129ca2a42af035db696c7079918af23e8da591f2da8c6389d518c77fafe2f25)))
(br 127
(k 6 10 0x135035ca431e333b106449ee2efd0bf31e763de572522206d60afc2b4ea304c6f70f20633ed75824ea8c5193a2a69d9e55b219291925699c453b1378cc5c53ca45186354d7f25133a99259dc85fa9b)
(k 7 11 0xc14444ac1c3dd8254c9492a8c1be0e20c6f7e8c12b54e4ec2d9253f45b8fa2d4623e60a730510623ca39b94efd0f2549824851e47d4628d7f251fa56894a92fd494a7609bd361213f4deaf0f21bc796693a20ac724afd60a6c1824ec94948899ba72fd8f88920a92a348357a8cf717)))
(br 157
(br 55
(k 0 0 0x0)
(br 104
(k 5 9 0x21c609a416d829782db063e12545539388fac15fa4c0fa5b498448fa5b20cf6af)
(k 7 12 0xad21a968f8ad6383198f5d5b60a23f6d7e8ad0c68cbf6667d0af2fd3fa5a3e50d1941cbf3085690c49d2d1f3e82fd267d63c942195e19c892b4bf8f8a91a49ca4a3f856ce5258f9fe4957e932be960b6569131f0ca304b68f0c1224b6ff07d30526bf07d49abd8f17137638f621e5b2850e15b1f08957b1c224ad8f8c120e7957d2cae95a5b55d828874be1a2a4b92246510e797ec3d268b)))
(br 139
(k 6 12 0x10c929faaf91e7f8fd435255fd2c7f8d645b1c639253f55f0ca8f3fcbfa5d944cc6b2198f1105b23479318f622d8e20a86ce5251ee96af07ea240f65b44ab5161263dce49cbf41e55a68c96971f)
(k 7 10 0x7d15ed122c16d5e5fb1c49c92d2d171f088942871be5623e63a6e87a4d162af1f3dcbc9591f414f63794e0f71f10620cf6af688d141c6b20e6889e47cc69f9ec5795249cae4b2307b50d2f8a91f1bd3329dfa23e7b4ae4aff)))))))))))
(br 102
(br 88
(br 92
(br 101
(br 125
(k 6 9 0x11d056d463a969a616ea19a71d4b50b652325b9a66392f31d5497a462acc79991d1a69f93f318ff63c668f35)
(br 132
(k 4 7 0x11da1bfca8c8c24d0ab713d4c926d320f35)
(br 153
(k 6 10 0x10744d3e44d27511568d13e41cf7439325589f1bd0f156f7aac644f8ab8789fa1c9f2ae0f3510e43c96c0d32b70b72ae0e1be26d3)
(k 7 13 0x43cf724682a6b0709f9ac7c31e322ecaf8388cabe262573526b198188192d2bed685232579d463a0e898b7818ab2dcc7879567a24c24cb79eaaa41d039acfc83a072d1039a96eaf8f92d4ad2311963bfc6390aa2c4c0aa28cf66b03a888d0aba2c65ee40c3bbfc51d3d91c1c2acb7a2a0a2dc5b98c779ec4da699))))
(br 91
(k 6 8 0x41c4d63e9ec3c87a6622e6551c4c8490920aa73dc0c0d71341eb64cca6c5c99a5b4caa9039a9352065192d4bc969273369a14c6fb)
(br 131
(k 7 10 0x18ca2a0b1325651cf6b306351bec26517a2a0a42426666849037da1cff9aaec3a8b342882a6a99166852a83b95e754140f7489be4e8523e5d88599cd4c651491a3e1dd7699cd47bc151aab0a34cd0e28df625c5196657d1cf62657628c3ba64414c6599333ba1556d3)
(br 136
(k 7 11 0x91aec51bed27132d312b59846a333d818ff3dda67d89391759c4c9ec0c89aac436a2fb1139e9f6d3b2a14264bb7b8996991751c9986534e2f3b2ee060f76146497956d316b3d956a713e55ccc5d9566983a8cb518cc5e27451335d895aecd37f93b14e4cd1d331fe498539ecb72b818bb28cab0a37fb1ca79199f884a8cbb0f6d39798df735)
(k 6 9 0x3ec44cfb8ed945d909119a39ff2d7dd5431c148c88cbdc99a8a82c4d5618c8d5d84b9764d52d5198df61fe89aac4d5557da4caf04990afb31a8da72f)))))
(br 86
(br 130
(k 6 11 0x40d1309325d0351895a4709093ce62695c5d664241273989c5d76133232469f24d967f05b24e46818919270f10249bdd969b10945d7643d9643c94b2c47e2ebb89865c7e06b7)
(br 82
(k 6 9 0x968f2b326c89aec16d4650d0d20f2d5984ccc796d243f96e2449337c4d7717136a709bb063a14e6331e5afb)
(br 170
(k 7 10 0x3fc2f9f44c8b73fc7fd2666bb2124b90945d665d93b45c6550d2613355a148b8ca938c8bb5bc4c2a2a38990a2dc9fa12654981d54e6331e5afb11d24e2641c37c4cfb9d88ebfe8614699c1c9dc3d3624c9f24499a2624e1e7fa9c9913331d4e558ff518630c66549bee323ec24df6bb14e4cc3d6ecb)
(k 7 11 0xfb22644e86bb1134fb2c8b9f644d57272067d9963ed030ce3f9462da8665c8d4e9b0a4cad175982de7b0929e061fcb716f09658a72465b8a324e32cb7d8839fe2de26b32accb055c4e1b170cb5ba9c9690da88ab0c693938935bbeeca85))))
(br 134
(br 101
(k 7 10 0x41411e638c89f3f8a74d84fcccfb699d47b9f61d491c148fa563ed0791cd4fe43cf71ef054d84fcccfb0ab99c1c97bdda67d1364bda616f135389f13b7ba4c4387f4f92719088bdd0e9b1234392f4993ed32de661fc4bd0ed32dc21cfe69a4df665)
(br 125
(k 7 11 0xff4728f170c64d8a48a79698c9b518630fa9369cbc5585f5192f4b506698ab57831aac8334d0b0722e4292d52b0496a7e28cc715e5d98f3f14b338c875126651267d3f93f14e3294b334d828e673b45da71114a4dd0a12f5da6624e1e4bda68727a9c91124e6625e5b21e5a630a3a3c5ccab7)
(k 7 11 0x4d49b1325786342c1c195827b87f26c4d92e4d055ccd0942a0e0eb31074488bc1cfe11f0730517106998c9074bd2309b174d91709387a2f335baec9188555a128b8439571116e8b86f55a1666156850ab99c441f65e9db05eed3111328b63056610b2f445564ed1722e49b04328fa8bc44fe0fa5395f2f25e4fb04538ab3e8a35462f11698329fd0f28cd30b34292684a2e7b0898baed6f13)))
(br 140
(br 50
(br 101
(k 6 10 0x9f2dc931264f9bc5b9074f8f743d264ec8737d1440d0ea68a6a4cb716f0f1ee8798effaa95f4fc29b475bc0cf743c3dd0e94bfe8aa712634cc751d331fea30ee43d3f31a4eaafb)
(k 7 11 0x41accd321e839458187bc44a2c0e6e20e60ced1114588a4cb789ccc0d320699acc35a6e23459b860894a7c5dade064dc699473b4ce234589c5c4cc4b6ab474f50627649d5626fb1ee4462628e9ec44c1819034d896c44c195911305f6a7))
(br 62
(k 7 10 0xfb182d312f41df641da6852220b66327d0351911558ab2bc5187b4fc44c1698a30c68bacc88a0ed31ee998d33dd3383aad0b4515e43d1141d662670720e88bdda634c9da0c9985993f6b28e99cecaf1126e4194ec1818a32149927f1114644455c1caf331a66389351d1df735)
(k 7 9 0x5286342bec699f634caf89a6445cfb2e881a9c8bd2c368c61b547a6bed0ab71a64d837a8f4d2162e10a832ab134c8439345194a42a0df7070732bcd34c851beca715e51a64ea0de2ab4728a6434cff0b703a3a9c7f8635b9269993f1467718cc7a3bed0acb)))
(k 7 11 0x2dc7da068991369a647d86d31cd34cb2c7f884a4e26818937da0e29c31bed6e424fb5841a729899f73921e89d3596650a37d869a662629b090ff2bd46fb14341a263fda69983841d0f9aa46265fe8d20e87a6c89b4d9675084c4d46227075987f1135198df640d0f13e4ec997f9fd9641c97c4da610959c4c84c0cd3212538d34cb2c135134c8da28cd331bed6e85)))))
(br 91
(br 93
(br 74
(br 125
(k 7 11 0x2631329eafc8c55d0e55d332f047c0e629ca5b1723a96888cd52da492d47662484aba5f1daa887126891269d86ccc3fcaacbe3a4752f8992d1079a8ff96d2483cc50d40e464c50d2071d1472d8bd4489a4648c45c85968192388899bfd2f43c888d390d7cc623a91a1f390cb40d02ad09b40c450e48cad10f84ce440a431155848e0e43da24523a4465e40e4687a1c969165790769c85333d)
(br 137
(k 7 11 0x1315149fa06424d13b91f4443fb2caf45cf4485454cd1623f4353887d4e1215f394748192657d15a3291164f51f539654361224c9c9faaf2728e9fb1f68aac4351222249aad5a47c4fc8b99d8ca991644de42bda7219e8af253032f217caf99c6b9e9397ec7da2991030b2af989032bda2272d1262aac7e3a242897e8af47c4eab61b17)
(br 129
(k 7 10 0x4fd0f45c90a5226509346461fa96d2490a5355123a2cc62f07106344b6524d1af8d12460e10f2525b68d0e3a57e6a55c6888150d5a60ca4458cb8494368d7c3fef23febe999e89927ad145c8babe60ccdfb1f)
(k 7 10 0x10947c8ba1a1ac35cfc68a12638fc8c2659624ccb868a70eec14fe3f3316323a794b441c24c618c6b20d162b4d18b95f26468a7a6345e46ff0a1c841ae5aa1c5da64b56b12d86c24514a396b440d7494c65a86c5e4627b1132c274c26886345a442d9178f9494f622ff0c12665a65b4e6707))))
(br 82
(br 86
(k 6 12 0x40c45a5b33081a3ea7439162268b3ec13517334090d07799a072d488abcc52d4cd944590344d0244d335124650c5d48e0689ca4458fb3b83b95f130795448b4152da1c0cde89)
(k 7 11 0x913f496b0496a6a20f33a7840cafa2d46467112244e3e2670f44c318eefb22248d334dc5ce30d22e3ed1757887d0cfd818af8691f13f43e867e93510657c33934df433f6330331889c7caf1fb034590f23245e0e7ec0c52c9c9fa6f8bc4c4b4c68bbecee89))
(br 130
(k 7 9 0xee499324ec4c7e93a28c8d4cc0c19644a6646264890ee9d89c3441c8fc5e4645c56e2e770992f94e2829965c7e0612225a2c244de771023cc244995e818fd8fc5e26ad057c1e4614ea1c5d2315a448fd2b6922648d53c7e062445693294c0c489dcaf1239f94748e3e2b48997a4e26d1)
(k 7 11 0x9904d4c8774ec344f51f46b4421e7d9c532091c1d0343e6286a651212357a3e996895414d3f60611b1965a9c45e1a236329b488688cb232689a54e20e8bcccfb29b034da4425efb498f2488afa2f1f266cb26232e3e9ec0c24d1647e2f13117a893d81996fb40ab6aa65))))
(br 83
(br 125
(k 7 10 0x34d5321f03081a24ca23244b4d4a63052dbc464ad88d7cfe1971913a44c34ad978ad7fa2c2070f4d887cc449c35121331d0992263b550fe45c355a950c134c4ca24ad0ad2265e7fa2d0a244c110e8b14d4894d4498cca056cbd17330c611f2f45c9caf91397b4c31aa70f40d2b3d)
(br 129
(k 7 12 0x224ad344568d1988a58cdac256523469a10b1944ed73d1297f917988d12b50522efd8f91744ca3a66a2a6a5291742c647ec7ed68b14d4653e4a53d8789945c9fbf63e9b13d4a4ca4c84ca15054487eca44c89b94cc43f6524ccf52a23e22c8905b429e67a8294482a655acb)
(k 7 11 0x21a4a5053463f0f13d1664148496685398cf1f87aacd310512a0cf3f1123c98d5b3d0b38f8254f2b39ec8c1fe7e0f29559cce1ecb0952167a215a219442b45466990f12a42a8cf627b110a294a2e82c7c9ba4c88b4d162151f126429cc13e5e7fa4e24c8510b3d9fa3e8b09fcf50ad35585105145ccc4c9124f55a18c510ab1675f9ea52674ac3c4c9124a44693257d3f4bca33d4ab4d9713)))
(br 78
(br 153
(k 7 11 0x34cfb0a24ccf441d5622e06116ab8985144df6ad11644da67dae422ed383c3411238c76324b4899a71786a944390f47d135585698245969172ac7db4e3a41c34e631d22622cfb34d0e3ec69c1d1355cf422ed383c36ca9507125556112157494a9730769883a542dae51981826a2424e1a7111eb90b94e50e55a55f735)
(k 7 12 0x2b51925456c9583b4c4251d4a8a4ab60b1326a82a7a26c8b196322648b5255a27a5124c9b22ca4b052b03082c261e2b44261e51a55560216be512667a57c99868a382a2c27aaf28c8b4aaae261174aa4c84a2e2e60ab32128ba6c4492a415724f535415229089183a2e071f))
(br 73
(br 143
(k 7 11 0x43c4a8b92124ca561eab0991724ca0a1fd2b0987b2c2e4ad4585988b56aad0a22ea326e4fd7e21b171fe8eca6968b32c3449ec2546578fd45aad2a1721cd5a2bda2ab32c4a54193a7e8b82c4c5c9a2173090918290ad1569171fad14a895252ad0955fa645c85fdad5b05085415124155a2b44c60ab9328894abf5160d182c5c8bbf53703)
(k 6 8 0xcb1970f1164c9a24155a2b4993f52a2b633030a5a2c24516ad32852d162ae12ad25ed18283fe968b116cb10f46c252b13))
(br 101
(k 6 11 0x4f99427c8b28a14438af43c4d52da0c0cde4b5651ff1d8487e933af94516951162830356c144cd1644d5e26a82a5a7f485433fc8490539d5e062830318e1e99)
(k 7 13 0xa343c19d0987a6c3390919d17518a54148b8d26512a82afc27a694a94a82acd1713102288c62e95a25485519214a517529213fd3228c918285194a6514a911333d4d60e5ac329a2b599c4ca0abf121aaa3226e37a9505a4c5dfa1226314a488674a8c75f1414a9235322e918959ea6b072664c9a223337524958bbf53703))))))
(br 85
(br 123
(br 101
(k 6 11 0x1330a9a9d0a3ac347d01d4e335868718ca6459875389114b5354c49c91f889333d4693669a5457e66244998cab4216263aaa212637cce321272f27657e664665e6f3fda6b9)
(k 7 13 0x4250f12387cc50d0d33892d31d4f1912b21f3d46646465a6b9172059666855cb4e1a27a09f3aae438a668b238c85fc9c9ea5447c8f2148f90b5f9e875246856983ad164eb9127a2a7a99c662711042a4489a64fa22691887ace67191a70d3887153c898af4b6470910f38ccc37b4d2a223132121c5332311e214829d4ded35cc1c41e464cc7189882a5e8391f4f623234d84cceb5514e89a9632ad))
(br 93
(br 86
(k 6 9 0x87a4d112c2aa95587c7c2960f2d113379fe22c99345261e41d63e41ea27152c6452a1e067b1a4dfe11f0538fa4dfe8b998991029e99c24d324088ba4ce3510a1a5f1fb18759087538a2e26fd)
(br 74
(br 126
(k 6 10 0x264d11264f55188bfc34e662be2f0714a499ff13027286a0656678b94e4acbf267074c8ff1338e90f4ce6a734e5a31f)
(k 7 11 0x7fa341c5f68fcd489b4c7d8d1469513450d38868aa2711a28d9ca8c1472b7f9f64d50d389510879472b7f91f426267dcf51b111a24ce4244488cb4a191f2be4613a45a452b1a2ff99cd4e22bc849f6998771471f68cd42d871999472d1353fe1248df614709889333d468688e24ccb489a420e2d127a96a66468babda707))
(br 92
(k 6 10 0x11111f838d3889d48f8999117f93383a1f352a87f886c45f615e6383cd42f8c6388af8387188c644f6227f88f2be0ed33aa6441d35a88889fa8792311f3383cd67a8d)
(k 7 11 0x41d118ca643a899a3e754c93a14eff1fb1741c53a471f04d889fa83ccd4a1d443c99c1caa3aa649d0fb464d397a227ea0ea5869c423c3a9c60e47cd37e848c3bccce33528d3a0832acd41c52657a3e47caf8387fa4caf47dfa751232be0e8fc1532d1))))
(br 83
(br 101
(k 6 8 0x21e1d667190fb1fb0f9990f8fc3426e1a8ca644ad3d87a543f67e7d87ec4c4f50aff6392312a3accc91a327eca43f50a4c8851fa953ccf61ead)
(k 7 9 0x4b53347cd30d14651f89b1c50e0a42891c7c47ce250df62871f89a158ead11f16333a161e698d3294ff0c7979ff3d1164be7a93045ae55a4149568c7e26fd0b34294a26463a961a4ad3d4a849c99899f675071898791c666a556951594b2c7c22e26879a73d056bed16699d57311))
(k 7 10 0x32e1e89a5415e9989b44232cb8792789ab4444a321ead9182e686a327a86c44b29518ea4ead0fa2fd2a10b3d5c89945c93a668b56898c149568bf6262b47fa8c408974c9722129759c3c3eb1d971f17e254bf0715288f9c52ad1518579a6d10d1388389a30f0fa4a89a9c5a2af91c7c4aa1a43c699bc68bfce33383887a2615f3fce31399a1444cd14cce24da54287138fc155a9d))))
(br 79
(br 123
(k 7 10 0x938569728b26e322e60e4f4ad2e429d5a4aa6d830326644da22b489919919ee222329ad5c939fe2e4ad91c244292aa71458993541646d16083ec8c9a93591c244d50513a4d4c28591b460eb316629c9dc34247574be124f62686a548c89ea149d0ca41cee1a55d3b89b4582d3)
(br 83
(k 6 11 0x3d98204baba22c16988b2327eb1c27a95a389560b4d971315a116755c8b97e824e56fd34c9b2e47e936ad0b92b4ea136ad42894bf4ad52c658225434c91cf52ac107d7e8853f5fe26d1991ab59703)
(br 78
(k 7 10 0x9accca58af49e52958a312a52a6a5b26b2b99c1c608854160e172609067f112305a28d51c4c5c8a38c8b906552c642ccad429290de7f4acf45f8bf3e8b33052a1162dccd733583c0c15f135190d25489b4582d3)
(br 73
(k 7 11 0xa5305a665c644a85790689296ad22e957ec0c8ca722555e6591949d5a232ad0ea5292ad160c4c1a27f0c146a4ea322e1a257982a39d8650cb1715a7541516fd899292b4b91fe112ad254b98bbf606304b92b44ce7682bf48487563bfd971f)
(k 7 10 0xb926e0f030ad8495e4585c97e8b7e87f2345787d0b7170633aa0abf45bf626a31135188ba54852b60e147133fc216a25ae065195f177eacc4b9095183ca127f234fd8192311a7ec4c4ca4703579051033feab190de7fbf55a2648d1ff194144fd338389981cd44d5053ebf572cb)))))
(br 93
(br 86
(br 126
(k 6 8 0x37c0c1be272f0998783a9129989a4c1be0626444a2d26ff06f89871226322049122448912bf10d44d0248913449be9317)
(k 7 11 0x994986f16d118bc4c91881a1c5f98e2f0723e819177d847d126f24e2623f032470796889a64a71218fc5e0a40c4cc4d173ec45e267d9bc53a2f1f06f81a0e7dcb4e3431322652643cfb978a72067d9be463045b20648cfb43cc679222979313ee866f8ba6c31c63cbd1222279264a1a254e524a78693329c3ca649114340e8e999ee3a90345ea271286979f629e6650d2f63a265b19))
(br 134
(k 7 11 0x132265fb13182fb049b040e2c149bf61e3048fbf6260e33383cec41e6628c969c438ccdf63ec388934c983338c9070713a84c916932766f44c4dfa41cc124c88bdda72f1f64653243cfb6088cbee221832d3ec2695e9983c8c2565fc449991f2be4707a893341d118c9112221fc6f99b05a643c5b2fc2d89ca5e893797f1323e0fec12d8df3334dfb17)
(br 140
(k 7 12 0x1031ddfa96b0421e83cce7629c31bedfe3f51147e2e41d2f25697a764ad3b1fb03a3a3eff13b698bf2626f8187e9be8e40e3f17a7830507a2d464630496a46839354b65e997b9c444e2e7d8634c87b27628e637da2e7111631a660e4cc87a272f2269309345bfc546262bd4e47c999bcc7a4c5dfa89)
(br 74
(k 7 11 0x1354e49ac44699fe3d916444a3a1df644438cb62f0710791a568f90794891c1d1796894c3c48e067fc7c2468f96c7743917079ab0422dfe87a0e8988b29e3e4ad334e434e0f291392d9294e57f1f8bbf4899a63ec9cc5d461c48b0eefb030c0caf1a72d38c5c21e0657a660e2068710f4ca4dfb31)
(k 6 9 0x49c3d030f649c4c7d90f1fcbf8b9173ee5ea30993ee5e264fb4381de5a3d8c6710e23db1e2f0704c94f034390f06f5998e45c4d26fd)))))
(br 123
(k 5 7 0x9b34582286932469b56c0c20b436891921e223460eb301be770d20e89a321273b86b4582d3)
(br 143
(k 7 12 0x16c8b49ab449b441fd5b05045a2ec149a4f0d0bf4a84ca4d5a22cff45d12fd09b12a1c49b5689594e4dc14414b75768a4d8226c518ad4dc5e0e26cff0a32bd122255a937ec0c8b9233fd1724e9311622d2216d1722d13435690d8888b9c438b44346467f89b254468de28c961bd364cd032d9c62e898385694e2b516ff21a4a9224652b538bf4e54944c4dea24a6930344c5dfab3)
(k 7 10 0x3ecd327434e1a3fc86a4da2117031365689386a32fb34d4ec121a45dfa1fe3fe2f074eacc2ce0e7e8d31037eabc838937eaccc14a853bf440d4ec11a6838d314f037ea26322269ca8c6995e4d5670712624c9b8190329c7fa4da6c1689030b29134306f44bf60611343464344ff0589a4d5b29))))))))
(br 104
(br 82
(br 138
(br 96
(k 7 10 0x9d0fa1f4c625cbf38a4c256bf4996e21e7bd0e767f07f9d8c71fc49526b97f8a10555272f86cedeed317e518458c652652ff4ec51c5cfe0c68b8fea30fe45d46bf498a31275f8a1a327f9d8bf31a4eaefb)
(k 7 12 0x2764ed722fdfed31a62ac4750d499a64eae42ad3a13a7149afe2621a7f13e5c8932ad7e9d0bf4ee26918429265fceda6f792a8c24d5644c7d9fcf751855c4c22d0efb6383392713246f71133f9ef4359ab40ce4595f1312d3fbed4624a7f15f131173fbeda6b7))
(br 123
(k 7 10 0x4a4a1cec4989b7f8a312663a6e470304915e5594acc07157c1d2591818e9b91c96064c4c141c24cb9918932e6764fe0696c95a70528e05797e93a388d9da8e2614b4ad2624d832f12551827547255c89b13a8f1f4bf0619589d1364a9360ceda70d)
(br 143
(k 7 11 0x10749a5caf2a24496ea320a51b1c20b232de1e09d5197f0d18e2e438abd130583acc5ba86938a349d261466096f5d15149d26ad8287f2b4c10c11fea2544abb04a8a24468e29da1a8c5448b2bd46b78e8c10a38b9835112655c9cb786c4c4989d2b416cbf2345fa6d26c112545d3a0b645d1ac12fd26a3146b78e82ea4c91c9450c92a349b49b0444ade0b03)
(br 148
(k 7 12 0xa5b04af49c4c136c149c0c18293698a317e51b0449c9cb4d4649d3317e97b4c49cd38ba8d82937d815e63a4d825bd2c60926a30ff9289d34c4ea3ca313f92a869cb0526bf8184fa8c143466969351afcb714655d03499a62fc9f13e93a5b0428c46a32c1499a6c789c74127578af63c8cd3838af2969398e9389824e4725049c9646c12de0705)
(k 5 8 0x92c0c30455b1e3a86c4c6989340c6993597c3525518a359851bec9dc4c4dc0c6993b89c35829d)))))
(br 91
(br 86
(br 93
(br 138
(k 5 8 0x9ec7c8fc3c87c8c45851244ee579422845148cab49c4c3892a24e26fb)
(br 130
(k 7 10 0x50c2be96252919690fa8c1c12341a58778786d9f891a3e3d0519f9b457916fd9e9639484a879469174cc7c264f2af11a328da93a8c4c5462e2d74387a264fe4a0fda88439e6af1d4245ad5f9e86516eca918fa4703)
(k 7 12 0x96d2c97c7c4be5afb40c3fe3e9193d8192d10fa1c0ca5d5df60792ae3e579546d899072a29ec7d0311f55c4dfa952522133d7f93d266a595f0791857cb72923e7f93f09143c7ebe91cf6062bc8bc7c47d3f2bd23231bc58d3f8faaca5a7e1de6648d7c19522368772bca12aca4af8de5583c9dcaf35cf62725)))
(k 1 1 0x93))
(br 74
(br 126
(k 7 10 0x45c3398245c7d0f22e1dd1722e3f0722e8a896a671783b4c519a657d0534cab8a8288a8c166e8b1154995f45d134b15eab8f8a125e5790c828a24584ccc53da9a2e22f3955c7d771303dae42dc758257882a2c9b4489b53889d1c4dccc51e0a878accb4accf539af90554430ce53d2dc7d7703)
(k 7 12 0x1072bc579438f82795f2d83aec24a2be472d5db4c1246d4994e4242ae939e94b5463b1f24e87a9c55caf8ec55466989284994257d85099793f22e3f3d1265794b55d3f8fc75771323a24b230a32be136b07b8e88ed0e5a5785b2126d4b51d60c7d2628c8b24a9b5391f21e89848a133d4752d8fd0c292a0cb5238f8911b494a7a5b9fc957703))
(k 7 10 0x2263e144938aa8c28c5c923054491f53c0c44e2ad30a781842c4da621e8b91f9aa4b3313d92c0c22606499334f54213243cf64b135d8a30499431f51c4c1471f4994f0314ed312d47d0f9187724c1bd1fb1a9aa18990f48d1313d9fc945253d5094f1f81aee0a8d)))
(br 85
(br 86
(br 93
(k 7 11 0x23f1323f0f12648e3f2508791d8f92723898937dc5448c4fe461cd2316391d7e3f13142ff928a8c8c50e3f132470f82a343b9263fd0f44e3a44c5ca272f8a84993f91c4c55e2649bfe4b191264163e4bc97848a56b31f9984593a8113b338784f52a9324a8a89d4a94252d3d8fccdfe20440a8493142ff10e3a91a409254553938828a1c71459152548e9d53a0e645e72ff2ac7e26fd)
(k 5 9 0x89c7c24e7ec7e0a8a946932267f9154eacc8292750c458f240bf626c7))
(br 78
(k 7 13 0x2672512510f3534d7647d7f0724a127130e2bb8aa8c498554c63e2fc3fe660aa978fc947f8879fe8fa0627155992b4cc566671f14612b590254e31faccd6670f12a1430f2bc97aa68b931c7ab31f4092508997c54de4549549c4c2566645e2614b89a66675089549bfd76fd)
(k 7 11 0x113113598a32658f1f135478c78992544e3e87847e6a92cccd3063cf44f4cf1f92c4dfebb14e2e4a3226c78f8991598fbf50f21e478b98fc1d770524624cbb266262ec5da8e4a11abb838932fc24e3eaf34c8b935091accce3e2bca195e8113b47c7145cce1e1264e4af11739955031f898a88ce9308fc5cce07333c7d173303da2e3f1322a8ba26d37faedfa95)))
(br 125
(k 4 5 0x4ab0499a1a9d1464cca34993328d3b15)
(br 105
(k 6 8 0x3dc45d47254eacc22aa34eafc13ab32fe2a5388aacdfefd12a539152153a275fe01c5268d95c144ec35eec1)
(br 137
(k 7 11 0x24a1fe2a9d15e2bc46a5d26414f70af3dc54fe13392a2a5b49c8a8ba7f4eab413b999fd3a4ed2e57bf408d49b052a4548a9fc1f4958a90545582935682e63223f6b24e4f2518294a9a2fc7d2e6323fc553a2544a93b1834b82a4c4a84ab0460cecfe535054bc5c9833b49c54428b2944c14988525424e966522e1825cd2e765b2fe3e17f470fa289273b8aa75faa3)
(k 6 7 0x2b4fd23e998b97e8af56892a8c92cac9a891a8e4b334ec1c609354553a41525569fe20f051368ca2a82ab646f7)))))))
(br 96
(br 82
(br 93
(br 134
(br 139
(k 7 11 0x368f2951944990e379c491a6689adc12631afd331058f95f23838af47cbf15a5fc462751020ccb33838aaa933397c642fd460b637d2cbf4992f47c49c3e6647c5b20cbf89bf499a0a8884a915979c526d3)
(k 7 12 0x99043a54308eeb91c657073ec4cea27ec4c41cf7698d38286524c4d2753224a9306530a1f331eed31497e9a71343cbc43e66133331332f7d8651de26b70d397a1e43c4ac1d0e47ca7828651525b9368c93533230f73d913152f725a5f8de5b25a5f90f37913459dd0e1729922c8fccc999522a31f7ec4c2e471a08b92747199c3c34e4a4cbdd273b))
(br 146
(br 86
(k 7 11 0x37c8c51bfc1bcb60c72344cfe21c89bfe6616d462068720651c5c81a6651bfd375f2462852d40dfe51ca38b8751b45f9ee714985b146770e2932467ba670343c649183797e6d1d44be529d9c52624d131ef034381c63e6d11fa59fc5fa3ea38bd0c999fe8988f97f6553e06fd)
(br 126
(k 5 6 0x24c95b4c5b94f97ccc69a66ff1725097e22f4947c8f1317e47c8bafeca2fe9f03)
(k 7 10 0x40d6316c8728e91a2e34d234cdfe82cb4699579195747e2647e060da5c9bdee2bf2345c43c4c8ca9e4dbfca2bde2a8d0f7126bf4cc3ba8ce22a4a3415729d0612d91a1046136903041369d4818ee615c8611a46d4e92f2529d8772fe3f132524ceca8fbfc52cd3b29614e63f172660df3b0b62fcdb3f4ced253c51a6c3693abf9c89fbdc4d97f3994c0ce31d)))
(br 140
(k 7 11 0x29d131298996c8988753ab41ee6321d4e4bcafa5f3325f297d9035951f4be2e710fb3195147d654be2e45c4cd949d2869793a45ca1c0eca873689314e8722c993a92f3dc4ccb61bcee8730ae4539162dcff0c7237dc549d90f0cb1f07783d2e6647c16e658fccd465f92b21e45d47332671323841e662e5a60df3b81a1c81afe9efd)
(br 92
(k 7 11 0x88a2f2b44c40d1796899a06879ac7c29f514cdfe8b891c3d0320621e66ff45e3e4bc8fccc97c5c8ba6761899454b44ccbc37ccdf71d141899ee4b446d0481cd63f051179194f48cf745e5622e263fd2345df715)
(k 7 12 0x22efb0ff45df72d23e1851644d4e0b64197f2945430a8e471034ada74f8bbf412b331ff2b0e25f9a65bc4e3a17efb44c8fa2e47d079797e89bf692a12267d92b3ed3644cfb27681a3e5089b1bd1f38c5e8645d2b3eca8c4ec24cca19267ba2f2b1171312345e86fb8a90344ca723e89c5e0a45d0341c456932b44dfaad)))))
(br 105
(br 123
(k 7 11 0x47412697cae3ab907d29d2913a5c942998ec643e8638c74dd75110c3054693b40d3a1ff03297190a34392610549a54a14fcac256939dafc4c91129f03438819c60a9b8ec9427c41656934465e0f68f26c4da4cbf29e24e5624d364957e6f29e136854392b0c6bf499f6770d)
(br 138
(k 7 11 0x5b92b91d24459423d97e22d254fcec508a124c58d3c31e76bf0fe49843cbe66234a39187f08b31cfb5d9da6e4a2468718c4dc94a5a268b09d929fb3b8cbfc2544aa4ca19489328cc79d85197eb92862e12b2fd264b53f4712696bfc4a9625184ea4d7f1717e869191465f9c4952853f3b928a12e43eafe22fb)
(k 7 13 0x10d142889112853e4449f7ea1b131138e849bf63241d139285ca268745e1a9d11309b53c0c48e068b8ff4d97e8388ba0a9b1f68bafc919fb0738a4e4a0bf7ec0c81a9c5f92f2fca34f881a7dfa938c8ff0368b6a5c957efb2068ba0efd226a750ca43ed174ce320ff40e3a951fe4ec5fc468e7d9292f13f3b09543c1c2565e12a9f9dbec27cb64dc5e1ab1)))
(br 125
(br 138
(br 81
(k 6 9 0x12d2770d22e7f9f4479fe4fab42e49b3488c994713ba742dcad09d5bc95573b8b926ead8881864e9f12ab7579fc868633e92b2fd2a2768bcac93afd7218d2711718e86715692924ea1863abcee3293)
(k 7 9 0xb712b431fe5b84ea7e771316215b173f8c63fe6612a7f31e469b14e3f95e4cc7f4f9295b8952c62e8324e28f27464ea2671926743948b926c99aaf27266abc65439d813a7f5fc9c2fcfe254ad87d0e2e93))
(k 7 12 0x16c4665a24e4e0b7179ca8c4e5195192a26ea356c744ed2e63854a7c9ca5a93c5c9698d470d22628c9358965264752222be6356ac48c8b1276a392a763a26c9f136b72742a49b4f851a7cb731ac42c4c6275329386ccc28c9f8194e11781d0d1949943093a5a6681c9443d331653b93e3ea8c4fc0d3a27d4e50ca5a5e9f49c663b29))
(br 129
(br 146
(br 123
(k 6 10 0x95d5c8cd2cff20e5f95b3b04eafcad9da8c07d2da1d1e5f933126569b4de23a614f86750413c3799cda1f4b663d2e460c74f4fc9490e37ab5fe9b)
(k 7 11 0x13efd0ff27ce2a30da13ead51ac45b9fa48cfd27cff4da9c9fa8627e3248e0a27ea5aae51c641b67343568bf17ead27e4eeaea5a7dfa9327e9193e7f913538870e2a34e8ff0ff56a8c3793e19c9716dfe9b58ccc568bf4e9231ec549177ed2d262a47f93efd2dd1648c2d98e5f92382a4c1b45b28d5ab110538a75371f))
(k 7 11 0x11f08b9c49b8f8b726d4e47d2b26def5514327e522fca313351d5d3a1067d5888b0ff45e869b5389fa669b147577bc648e8a726d5a50cf75cc148b84fd2e321357f8ea9489b15a7b8bd2499932136ff1ee2f198f847d464d9947d22e0caa399ae53a227494654efd))
(br 138
(k 7 9 0x6b0ee7b4ac5689386cec8690d95a928f8ad3f47ec6677332463d8bf23323499473fc1debf23a492321e3e0b61c45b29ab4bf13f199dc941a6760f634d843d9dcad8f95e25e9dc351921a952e446ab5268b)
(k 7 12 0xa8d84a8ae51911d5ca32fd0ada0c1417e9f7e95a2a5273f4eb2507b4ae2e4c9162fd27234958ca5fbf4c30d038c747d2469cab64b2924a0659dc94196770d9987d0fabf09321cfa5fc34868bf92ae63e9d117868839282a4b64128e4ee671910e2a6764ac7b8bc34fa0c70d41486a3a2dc5c4692e2dc955ab11193e8b94c8438c24ccee1a1ed2b28654cee4af7))))))
(br 91
(br 78
(br 130
(k 6 10 0x10f2ec5cb4c4349ea1e2fd46b98f8bb50c4c9a8145470905d84a8429cf645ae67a1775f474b914238ca4474b97e9232fd090a1849735f51855e7a9fc74abc24b92dc7e4b03)
(k 7 12 0x9501ae672583b4c05f90e6545c7d729291722f1f05b40c952b030a4ccc9e8a1196965fc7e4b1321e4cca343c24e1e4262ebb91899a1d17698d322e950d3998658f8655fc962626669a1442a6447577177dc349291f8790f23287aee46465a64cd0f0ee49942a30f6d31726997e21e3e8b12a50aee265344ce4a8c9432912669893878b951c5df715))
(br 74
(br 134
(k 7 10 0x43c848ca47c9387a2e5255713284c1e46bb176d30bf4f5154987f34d6228cd35382e8dabf29c8f95e49c551621c9e9948b9dd7713157afa2e45d26099206669b5392f264a791da8a2b175d8499fc2095e69937371a634d0f4ccc68b96d62fb)
(k 7 12 0x24abb12d5db4c519a624cb129cf64541767b1f45836c94509575785d48e3f3d5dc4c137239282fd734155c4b48d474b636c963e2d645cf49b53836847ed67babc2446a3a0827b2b68fa6cdb255885041dc7b2dc25579ec7c5193f2471f36c95770320e09b7f8f71f29e0623a9288b9e88b8aa4c9ea9e2641c3fd178f894c951f45e0f3324a525254cd3d8fc0c999332ec4d76fd))
(k 5 8 0x2e52627a92a26a15d88fc3cd316222d27132524f54222d7258c0c2261b6072550aee0a8d)))
(br 88
(br 86
(br 77
(k 7 13 0x819bc81a9c1fd264e92f50cb6fb8ea5437837b2c1bd973b08784a23237b92d1473b44449ca41fd27337d816d2627e233b23f171021bd1a3e91f27c5da3e7b9bcda99947238193f14703051d0d9628e06f7057afccdff2510f918ff45d763fc495471707fc966651cec43ca39da2f1121e3fa4df6146ff0fb0f65c5448ccb7b8b6c8c9196949c41369be068b891c0d4e40e1305)
(br 101
(k 6 9 0x7d037c3e46a71234cd3e45526fb1fe21f233fd2a3fd0f49d0c4744750ac728c899f6999fd3e49c64599253fd4607d87c54998fe51c944a4633fbed268d)
(br 93
(k 6 11 0x25c8f22e7da542d85fc2451d172dbed2a932264260a27a45693091fe49bed2a45c45e066f0811252a59bfc21c9389a068b8937d884d244137d0e4a8d23a8a9030da9311140c932ac764b19)
(br 89
(k 7 9 0x819ff1d0938a9f4aa9233fe2a82882a7d2393c240ff0f28cc73d88790543cff51087a363b43464b71707d91a2e20761525fe1ecf73fc45d1f0f6ffa4a36862660de99c0cab1d07ba4d7e7d8c840e769f45e4f25)
(k 7 9 0xa72542fe768b89f2fe3246c9446c1492a1e2fc4f8955fc9ce64b91345445e4f2524e4ed175fa54fefb222498889941dcea973f85b22ea5a4d0506349c551a41427cc645d1f0d6ff46c960612e3f91a750ee889271511e4bcf64653e4cc8d7f88d49c95f6a3)))))
(br 74
(br 134
(br 105
(k 6 10 0x65cbd230379272513f339d8a72569f136930decb97bdc49a661fc6f91c1c4ce5e27caba4e76fb22a07f49c1e6717)
(k 7 11 0x3f9ee878970c6499fc2149383c3e4643d27127610a924eae88cac548febf89acc47443e3a879988748c934c92f20f238494723b518baec469524950907f43cce0e27626e668711a3f83fcad3337a4dee1272f04cccd099a8a72d67da8c8e1ecb07b09b4b97663919334fa2e2a2a921e9b15f270819da2e4251da39fd26fb))
(k 7 13 0x22eb322ebb1133fe4a8b91399b4c9285f9fcd326e92fb10f1a713a2a3a1a71323b0353828647eaf4749c0c34c9fa382ee87474bd271384824e4e7bacc89a2e47d2d2be460c28d1b526bb08d899eecb09b2c28d2d84fc8c0f653a3e7b905366f13e5fa4cdb0307bcbc19713a3a7c961fc4ea2e96a7e460db0311d3693af7378b6c1c2763af749b4e4b05))
(k 6 10 0xfb0934d87fcccf743d661fe59927336987724d467d41434c4fa2e595254d647090fe4d94621f2345d6645c89a1c7b9f64562e93699f53b0d)))
(br 78
(br 105
(k 6 8 0x7b9465f9a4518774adee3dc935fc741562a32c64216d69196b45df624a99cedef0d08ec36660bf28c764a8b88e96d03539f695)
(br 125
(k 5 6 0x4cc8194624ca399c9424ca3256670d08f9987723293a4c5c9a54715)
(k 7 10 0x91c95054543f5724344cdfab934cec9391a22b33081a5c95fb1f15a5ca2a2b47eae60a3f52a9314628e4620e9528e6655cff049c960b237b88cbdc8accc539fc2363e45676a313b998496673b8fbf626b31528c9191b446527499173328e4a17357084cd64a46a8e0a4744cc55928cb191052764cd29a5c963aad0a5c963a9507fc966645ca70653da641ee0a8b8fae5fb03)))
(br 86
(br 83
(k 6 8 0x172752d93d415162471d4f491c1537030c74ce224993d81bec4f5158983fc4e661527ec4d8e2473d41606cb)
(k 7 12 0x5322d2b24699b2c48cff1d59628ccb848cb45c4c9984ce8e7fb2e26444af32d46fb089cf64a0958ed462e44c3fe0616e2644e4f2511d81996fd3a90344c40e2efd829552266591332df7193f4379f67ea54848aa0de558c8cb0ab037ec9484c1652127848851d51713226999190ff4b0e24ac9d46fb8aa4c11a4ecea11b3b4152924e7549c0c48caab325249d6d29b1d499be4a414a32cc9190581a6e12f7))
(br 74
(k 7 11 0x44e1244c519571371f91c0e4a8ba4c2473d0cb699366d81a9c24e460da24d1b258190911a4ed2313b2da4e3b2569bdc308de8b95f4ec51c5df632c93c4d172768bbed261967f3ec7db4d4e2fc82a4c57c5fa653b51c4c26d4e9d93b49b4def0d099b2e2644cd340c819a71707f599733319669855819bd2644c65b4c2d9a64dc0d4efd)
(k 6 11 0x4154244cfb08b89b2d721464562725284b92262261373b81ca64a509730549849accd3434a12e5ee8d)))))))
(br 82
(br 93
(br 126
(br 139
(k 7 9 0x47c4ec0c446a269cbc83aa209ea497f1f81cb44e919436a2818494ceff126449bc44aa28a9fda73b14b968d3a2a2a194d30eeab149446266f2223b87f49afea32b25a1fe43ceeab21e870ce87a4e964642b5271325e49c34de41ca30d6670c61546549ab63f33)
(br 127
(k 7 11 0x22c26425a7ba7c844cafe3f0329252d4754663130b311263a784c90e44cb496a0649a768e29c81d3ea32b09356889d74ce10f44e628cd453222c33a5a6115249a3e9d12653ccf1592cec9291649531378969a645c84c61275d545322428b29295916895585b0c24acad37a4d0f33)
(k 7 10 0xbfa8c7c4993b250bfa38875465ed32768f88fa1e5f3315149a9e10e8b276670f08baea4a22e3e47d1126647e4b3b438459474bcdf3320aa3837cbc4ec7e772528e51eca22d124e9474bea2994990f08937cbc928ee2a87b45c7d571309922cd3a7a1e2670f0998fd1d2703)))
(br 86
(k 7 11 0x13125f1d20f2d24689a6681c9418e4689c5444e5e4ad138a8553dd0786d4447c6d9785f9ee5511641d2f439b61a25aa722e2a2667b9d43b927150dab192c648f8930ca5fc5e0644d1f0bf8bc0c4fc4cce31f898bf21e0765368899ee7125a8885589a067b9d43f87f2768ba4caa36ac64a1171f3dc47cff2d828a745c43a2c1be4649bdc24cde1b54e1571f0fe9345c4c9691749bee2b43)
(br 131
(k 6 10 0x22e919fc929168d1250bf908fe9996b4c92861918549d46d185460f64190e49c645450e7f4c88f89d97a1ea31359992d58e3e45ea2873dce21c5a70d)
(br 136
(k 6 10 0xfb96a8c4b5f61a68991a8b22634d0344d1640e4a6d3d871151899515f9fc11c7a10ef736c644bcf78ca565fb4d331d17e5184ae7e1563e5fd44d3899ef0d)
(k 7 12 0x4750d1b43f88b4fc99a06d3232f78ea1a6124236a745452d47cf72763a8686d50c49c34e25451f3dc275270d8c92d0632852d7f92b465ef1d69cbc4c9f64b50d8c83ee6a265178fc744e9ee3ee330d388fb5491d434455523ee332d09338a748cbde4aa3)))))
(br 105
(br 123
(k 7 12 0x8ca569945426657052570d0872570597882cae4622dfe4acbf9d8186772b465561271d116639d424d169d4c8a1a56932572d1fe4be565fced4725051c4cbf0ea4cca8aab3f55c663a17f3b112ab86c443a88b4ad0e23c429bd5648cab1269192355cb60b07)
(br 138
(k 7 11 0x1339dcbc4bd235090d464bf9dc94156a75088724a7f22676fd25e525fa276fd8c96544d2315691851d25559dc643f9634f0939dafe4aff22e0632fd6f470bfb2bfc51a565fc5c5189328d7f3b9285b8a32c49fa1dfe2869fc862f614ac51a2428c7f8bafe22fb)
(k 7 11 0x899f71141c83c144ac59c1d0a22e6d274855b92f3fd47251562769d9796e16eb1889110a35888b4e85893b1949cbc2c4c6b77d9250c77dac5fe214214635bbed250b75888989c442150e12e8510e8ba4d6307868b708545c5c4356542912ab276116878390744dfe214938ba75fb33)))
(br 125
(k 7 10 0x9731c9289f13e7f2dc3288f2da5e6396a8c8990e13f116383fc9f3f8c65ba8d624950710eb716e2dd164953ea34eccc51831a4cc708b49a5aa35689d16e8b0bf9d89355a5cc708695a934589f4e82aa9f9dc64bf96a8e4a43c2256e8b2fc5897e24d0e24d569731c224879fd1626a9ba2e9f3fcbf96a8e2315)
(br 129
(br 126
(k 7 11 0x13e5b926518932dd32194838b8a39499d96c93050e9665b2a2d0e9d054d2ca722c29c8b4393228cbf8bd4443c5b2fd4627d2e61498c710e4ca2ea31052a25b5071751a2d123fcb71261f44b984a793e5b995168716e4fc1449916468931467b22d065fc5d3b1f)
(k 6 8 0x22ea322c1329d22516b7162465ef11045c7d6f0511631c7fa8d622dca34e854a4c96a8c5fa741d55a8b8f84fa8c4f97e9316651c8c599462b4a345bfdef25))
(br 137
(br 81
(k 7 12 0x3f486931525fa8922e0fa892b6661f4998688ba25fb5123a8692721b5156830995fa0ada8c7488c34a8a62a4bf5128b117436a2b113313b4352349c94ce10b2f2b45267655bf43f4d27f119494ad3f6763f60a55a4d17150b78fa668292786838cbe2a277151269dccc5fc7e4a1253297f1f23e4996520c5b9dccdfa9d0992327fcce3a15341868933fd2322aa1cec8caae4af7)
(k 6 9 0x2dd0d11245bf45bc54f720a92a0e47c47d498ba77337ea7488a0e14e4591744c7dfac707ea25154590710a47c95ee3f4155fa22d5b1f21a8a93f8f91547d16a723e1362283bdd2eab))
(k 7 9 0x2231523a8391592bdc82a2a4154e47c516331141c8ca82a2c95ee972a22a65a2af2d449194950f8a919495eea313a4587eccd4663882a744ae2b1122a5193afd8786394628e571f146589174ecce0e1570709d256a392c8deeb3))))))
(br 126
(br 85
(br 93
(k 7 10 0x22a7111622a0a8926434dfe22cd343849c3d1f8288fc152523e499ff1589a341860e7f847c8f9ac1c45c3cff9989ac1c24c73a8a670f13d2668fd555144bfd3222515226154ff44657511518991599c7e2e95)
(k 7 13 0xd31a76b9996f13042b4c5692a8b99bfc95c5c2652e28d9625ca313f8babc165556865493c7fa8d0a1446927a2beaa994aa2e271f07fccd2545d0a25ca36585791705116ad12e25d66568af0977fa2d128515e958991732c69bfc5453f4b95e254852b517138aa4c23e8d27e59a148f827dad5f0890d36599a7eff42a2e2627e22424b494449f3d4544449e8b97a15a6a7))
(br 91
(br 101
(k 4 5 0x81a2c2352589c545495a4a90f33)
(k 7 13 0x12a4551a8b13d8fa1e10a3b9266b99a748a9265395e21e9310f32a9d161ec5553d4ca2e8920b154a92743c1951717f258fd2c49943334ea8c4cd3a26e44882a4b5b4ec5c4ea9cf620a8d2540caa34289945d054aa2421d054291aa7056d7ea5c9492c5c8b97e11b17a58a5a7a65224bfb5c163e0b2a64caa321c9599a75170320621413243a2e0e8988b8ba76661334294257c4e2ad3))
(k 7 13 0xa32bc7fa741ed3a15e9515e45c54065b59274b92a2a165176be419152dcec08b3f994a29399a75471326625526116652b50522437847d3f46a2d26117334968f1589808b46cee2ac77fb2c459fe1ec8b8b9050f645c5d26539050909473524cabbfe4a1752b330a31ed0e0bf595519ecd532297258b91782c7d3b03)))
(br 86
(br 85
(br 93
(k 7 9 0x11f594898eb251f624c49a2ceb150772265b50e4a21f1f8292f2470f2467fa3e48c9ecce235f1f687d0e2a8d23e11c459ef65368931b61a0ab130ee49ccc8987791bde4a12f539171f266919dc3192f45a4e2b19)
(k 7 10 0x44ca1c148993d24f139291343d2782a4c47e2611b1342a0aa724e83a1e49e2624f138f842c9444d0b0d99ac43ee467f94e415261f65514d899f7275888fbfc58bed1346c5445488c962648c1c63b3345491c963222a24d4992c8c24cb192a2b1346bdc44e3a8281d5167115149c8a3a98d261165144445a32ff12a23c45cc6493aa4e2a26612545613133ee4e635889992392c65eea3))
(br 91
(k 6 11 0x1051ec4e93d29c13228afe3e146669d92821e652d65b50e3e9d82a2c4949d0514ea4e66444af11657a4e2afb0146268b1270f8a889c555ecb)
(br 88
(br 93
(k 7 11 0x13224e2f3f20e48df72d24a82a2e4b54991c243a88b9b63a3ed1796850d3f91bee2b5104b6870945e0a12f24e267fc251719649bee2a44d0328e8706f33a5b2345c40d8eff10e1be468b93b5351749d0e4a8d075aa849bee2a0c7468772068b98d225512d45e8e40e467f863499941bc7b18c22a1d224c9b64b19)
(k 7 11 0x1051274f9191fd7e13f3b4bc94234e63f88543493a672513f31c552efb09f7d88aa0a48e4b130ae3fd0e2753efb20a21d0a973f85b22b5124a4b9052dc244290982825cff5f27d1f92c0c13f2da3a2e20688c26be49499cb65efb31a8c4393311589a47513f84fbec439264f9fd46cb))
(k 7 11 0x152755448920a92a744ce3a57d234ee4af715e24e120ea82a4d1629a9317e2d9d64b151ee8284ebfc48d3b2a4ea4ea8c3dca5cf6322768d23e755487549d194ea4e4b031034e82332528a75262bc939215492e4855e2329394546931260a2a951c462afb22644eaa4aa0a28c92a0a974981be76919fc379475649345c644ed1a1bd233aaa4117136391951bfc8c9471173b48c9da47333f92651bee2acb))))
(br 130
(br 91
(k 7 10 0x22665984426268199689196af11d89c5440d961094967b131970769ac44548fa2acb898cb819030cb83857997250fe579973d89ac51569a3493a1e1258f9fc8fc3c13e653d85fc7c5fa4d16a389947077928af9ea2b1369829cf645c7c0cb5f12a9fdacf64595f16c57cca2da2c32ad6bf8fc96069d)
(br 101
(k 6 12 0xbb40c4f9fc0df2f7b87b9bcaf107919267f58b4c5798e1a7138a86f25a9924c43e6a1fe468a86f8f91340e8eaf0639453fc8d4783857d1e26d35891f20e89d1c6f48c83a07255d8932adee8d)
(br 131
(k 7 10 0x7b92b07f47d8e2768fc9d3a7b58acc48c91a363e48deeab0fe4e8919271722e45aac4b4af91a651abb11a4bc47c8c16d0a6f7b89ec8d2d0f755d3c969564bd2351d5e1ec3e9eeab4288d275272524a17e7b96c5d62d3)
(k 7 11 0xf712346aec51c4c0639bc4aabc939ea6562256997bb4c2acaf932bb468a327c588a38fa4c49aae4e04e8f651d1d5e1474742ac5a613a23d1f469a72311a4fe462363e9311a48d1f4ea7e062ac49c0c2ecab46c8c4ee8e1be462fc4acad265192f11f2355b4def25))))
(br 78
(k 7 11 0x2567d89523576215a7071034987f5196b44d6615447a35760ff89a8da72501274d4ece315518fb1332d92681a3c28f157d903478a6a2e932771989a8e4a06924e66fb83a7c87899a1e51a152589821d173308599c4da60d322d0a0e30749ccdf602897f4d57d4645c4c22e859288753626d3093a68d32268b43890b4c4295ea317e938bbee2ab7)
(br 91
(k 5 9 0x44aaccb0a326446a2e7a5f88b44c4c6592f496267dc5441d173eda6b1)
(br 131
(k 6 10 0x2a4a349aaccb19610a6f69bdc2651a549a6bb1f6658fb4b89da468b9246d126185667f125424fb197334387f59cd57624c97a46cb123439568ba15a6b1)
(k 7 10 0x1351eeab0f7559465da64698932ec5797669ac425eab69bde5612654c4c8abecd35fc9451927559621328bd45764ccaf11e55aedf613e23ca949d57137bc44499762bd62444822c5a62ae1e222a934dee13288d44d343c44556f73b8469a6b143c24da62a424e5ed355bde56cb))))))))))))
(br 127
(br 88
(br 98
(br 129
(br 101
(k 7 11 0x1114d45ac15291118496a29d2524ab527cda16b19069a6c8fafc9429d9a0ef2512a40c456b293dcfc9a89b1528f9293d29d094b4569529687d9ac94ea1193d53d5a974ad0ad1533d13ecd28c96524b5610f253a12ad11a4a8c72d47b13e4d9b4a33e8c70daa396c960b2325a23e4a4944f94628c8d3351f3518e11247d7d472d3a884cd52d829354b42059a26cfa46c9652c1)
(br 96
(br 146
(k 7 9 0xbf292ad14950e5282cac4cd2e0fabf2d8bf1dc6b1f58f3b12a12a7b1ad2e2fcad4ed26d30fa3c8791f51e2b52e1ac6d46a8c34cb59f9054a6860f2379b4a39d86d0da8d2527906f36ab66e1026d1495286d2554984a344ccf79d95d949f4b69b)
(k 6 9 0xa759489a869baf3052322ba9321e9b14ea33e909212954684266e9326ea306d49a9d9b3512616d374d94326e6613ba1a4d8e45c84a23370b68bc4c1e5264ba9d472d))
(br 146
(br 82
(k 6 8 0x8f2b41ac9327d5ad315a07990ab47b4b87d54a6c16e361f5ee20d2b1071b0571ecda54a6eee079359153725a8d87d7b96e46a3)
(k 7 12 0x932b4b70ad4ae6e5a87f23294ab69f699ec0da9b1a6935691e26d6e055426b61e5023698e9313e1fc6d4db4cf61e44515a27c572dd248dcd4a91364a4d626d290d6792b9b4849374edee1b4f21e51b949ed472313d4b4b99f8b94245ca12166533dad90a204a94793b4a43dd093d9b48d25a46c8d4626c752928cceca48a49b6130509122849d74b21153736ca55a97))
(k 7 10 0x424f6cd27eb52324b60a28c4b93736a6c7a94e849ee52ad12e4d53d5a95a12e4fab5a613b9e93b9a8b529cad9486d2b60b6927a20b3d29253ca5eb2351c6c4d8ad4996e4dcb534cf6226d316a9b20a34cb59ed6d121d494853ca67f3d4b41ecb25c96a4f436d2613054b84659b35414959178ccb54b11))))
(br 99
(br 101
(br 145
(k 7 15 0x8ccd41d54f2d4f492849c96522131f24c4f52a4991a3cdd56112a49c955623e49c9451926c143d74126cd929259e8872165a3352d4f449a7a66c96525513f183299a88ca53759e8450a6218771b5276313e5b92a045394647d564541e4fa84c7d0e14e7924447cf23ba8e52ad14e929259483ea8c93126a73c9720fa36c941b64a56d261305)
(br 96
(k 6 8 0xe72b12d2d92d2b5a69f2769491a42425b4b8f9f50ea307992837c948aa4a949f6ba29c36c2443a76949f65a1f51a93)
(k 7 12 0x4a5091268492d898fb8c82adf65acf42adf72d889130855866b190874ae7a3ee6a96c4450d135593d49849c26b7253692b11a9684091b2594a6b190d32d67624e567dc44f73f1f6159aea7e4fe6aab0e729a18f524c10dea9292d7da8c7d86d2347d2b64ad39d88914143a4285494494fb43ab6271524a121a5b4d5615c4855b1f2766b5188d1747d1514f6c69d9564849da0b63379a725129b1c252707)))
(br 105
(br 86
(k 6 7 0x1297d9ac92925909ec9f1213d9131213dc9676495f6a31218f890c7eb62431fa4845486261e494a928d2164aab)
(k 7 10 0x16c4b912ab12efb27612e4fcedf67b0f624a7b52d2655c1c84a328991944c9693b4ce2afb8892125a6b08a1f642ab3ee0e2355d4843ea943691a2a4fb150fa0faab3bc8c91a667dc1e4aa31019a893928a327692a4cfa5b50744cfb213254684651335d2c16e268ccec4493e4a53b4bbee5ac1))
(br 125
(k 6 10 0x4b47b22a4b4cd9f89699b3f3d899a160e4a4a72231313f948f284c955aab25a4253b2951548e4a4243da9445e5a84c5622214b92672583896a245754996a3582a3)
(k 7 11 0x20a8bcb60e4b64a25e232b20e41cc112e41c94c20f791c950705b43b04fb3b0972267e24c6b83915243075190725a3ca5c88a255a2144269280a2617e0e51450c2450b34829f64aa31194269253a2627f294550914f2da1921839491dc43a848592ab646ab))))
(br 84
(br 101
(k 7 13 0x4fcec55cfc949572514620d23236a39486716c83a8cf720e92b4d5735112112ab8a9159289b28d820ab26e7f2509309326e4aab9fcd4db5d20e1ad1541e96455232472b87823d6b3b0a305d5a9fca70fe9f91ca43e96a478b51f64295aae364a41159da4df62acfb216988334c69a4c2da425a86b24e1e69aae7f3d0424fb496ae8da8cd3918499214ad56a334e0e0fa95a8cd36081dd264fb4e7f2d)
(br 81
(k 7 11 0x9da3688c5c45e223ecab2f8d346cc1237079dcd42ae3e4d67646e2f251138a84ecf58bc56363d416cd33ecd58209b8fcd43b9376511f24e4652c5c8a98223f17529f64b5d1097d884ca5a610749676559f483ca63634c214f5918853d60f1b90889c1ca5c8e573d1a62aca78d907445f6126fb237231f7079083a85b439567d222a5beca79588cb4c8aa47251f692a270729e1074f7da568396592c6e2f2d)
(k 6 8 0x46d3e498f52672d25a9360bec9fa0e27eb50864f9f63625cf70775a88a99c5b3ec6d1eab13b46d3e05b9f9f55624c49cd44942d93b9fcd5367d13e4b9261bc9fa2e7d4dcb582d3)))
(br 79
(br 105
(k 7 10 0x3fbec21e36851567d8fb8d9092529dbee220fb2392a8c4264a4cd09969194959ac1084b06aa24acd949250dafb9fb2c4a5f64a51944c26f2988bec8cc955a12988bec2cc954619a56cfc92c640ff133e9f68908895a7f245f72965c84429460ad3367e8a9ec3ee2aa388851c5442c0456a53258d92506d3d889519258dcb49ba4aad0f68db358317)
(br 81
(k 7 11 0x1094a51149444e0e4b50965d2c52491cb64af71726592d3d4cbae905a4c6c8895641d96928ab99907111528b983ccdf614a94bec449f4b58d8ab4ccb5495ef2125a7b885849334260e3de4a1f44a647096592f41d11425f62ac849725a9d49494a6d2925c86d2adf72d17292a125ab345a85f55aaa94925529f6373512d3ecab838fb608371fc83a56a4a4a439a48519a4965a5b252a4bd63717)
(k 6 9 0x15a4fd0a10b237b89aa7e8523688bdd6a24689a142164689ab52eab07f8d87f6089344436a5b1b126853041299fa4e42ad4bbec918b6cb)))
(k 7 12 0xc17dc3c2d5571b0cd888853360e26e9b60888cdcab067a1a0e9356b4c2dc4451b3da5c4a5099291796b05f6095cf6224251e42c6c44e2226e368391244d7246c4265b0705ac4c739ea5b1195a5d5611283855cfce691cac7ba1e5752d84b05963ec7d8b992b2c558858389307f19e5a9b60c5da695)))))
(br 102
(br 89
(br 91
(k 7 11 0x11796b4c9e87f9294f0312992901494f59191799894c947aa9e062532569d6c418b61861e20292ccd460f6419192e4b72581880c5c328771eca35c8949ed5b2569cec849054a54e2529f2529d424449eaa78188087b1fd729d122ad15b0969b2c494f5808892149d17244a8e1203b8b7254882da8d0ab909169ab494a2ef53084a4ca7a912732327a96d4f1b)
(br 105
(br 146
(k 7 12 0x7d1968ea12943ea444e94a46d43070fa508915c89fae4da4648ca849fae66a27c4faac9d86d55a36a10f69da361ac971bc368c27755ae6928507d4653ac11238d9292e41fc7d298ef4926a9494b199da8c488b2123293289128c9da0a9d5c884a0f3513b05184fa07e7f4a4ab0453f9437b861a3a1d42cb07b6586f06fa49e52e1b40e6454f8f60e47920a4937d250a1dc2faac2c9ed22ad)
(k 7 11 0xa4a2265ae4a4a42525218fab50125aaa941a2891c1c83983199a88532d0728c899418fab501829f40ab5cc45072922e66b1b429824a5211574956ccc23696aad0a8289495665a845dae5199ac2496942466224644fd3355c1c80c6d0a4ec23a8580c6d461ec9d28c42c05822771347caaa8b1902f8d637a968a2771f82d255b17))
(br 70
(br 101
(k 7 10 0x129445ea1cc7f28e0a53e6a7d2323e9350539aca49ac654225a7b9fc9d2ac3f90ea32c8ab2067f31c37a6a1fe0a43aed73252521567987882d0dee12b44cf6f724a7a96b8c9112bb259482cd260b033f9464647aaac3cc148ca4a7aca58ea7)
(k 7 12 0xbb0f71058190544deea19287b994a58c83f98f055c93f14f1b7ac4425709509ea1ed3b22f1305b538a72b5c88bb1d338389aa2e8c93584a84a4a6ab98da144486541488a0b2524af52c82cc953a4ac8286592aee1229c5712e91a1e36a326a92a02c1))
(br 63
(br 101
(k 7 13 0x2328523290bd53513a2e5272511d4d5ee212f72389bbdc26b199bcfe8646525212afcad431252b29ac667e3ccdc6f8182b52651aec9e850c96a30391a1c3d6822ee4b3b119a28a11f66a29dea1034fe86276a2591512cd74509034fe86812863ed24508fb3592ca4445ea31d0f40cf792829cf649bdc29cf703a18a4a26a7424f518e7b8a181c96a305)
(k 7 10 0x609338393340d46304b73b15a4654360925839472b1254247e509260cb095184ba8c9360aec889393050728a829ea60c462e40c509732b8482948595c454e24424cf24293ab90722c8f2ad172a89114a63265206257058493a227117ba864a7b))
(k 7 12 0x2b4c110f31d0e49982658a524cf72522640e4a60925215971d11b4284496c97608449ed97350a50daa788855bdd074288518e5dc5c1ef4531d0f9493d3de464f4489272981c955a21f2b126bb6084190ea11069d12b7ba4418479195761e48563a4d090f24893542a9d9647)))))
(br 99
(br 70
(k 7 11 0xab1727b089112a15da643d576106a13d557070fa509127a892c8c7ac1e5a46450c9612a323a1cc8311953a4a464897aa4e7e29f052e45c9133d20a1065220b3926529508935cc9457529113352ac664620c7aaac33a8e0ecb)
(k 7 10 0x132fb15a24725106b54caec41d0a2853250d2356aac3d906498838388321646cb0ad08792844a4c879aa657615b3f41c4994256c8d5629c8714e89242398f643a64265123692591a4d9655222242997d8a109750973111139fa46ad0d208322a4299509eb075d82dc7d211264189f24e273f1134fc1c415421ec834c84b1ed4e4a53513d494b7514f90910f2549c8d967f))
(br 79
(br 105
(k 7 11 0x9dcfd011254c82ae4a9928e462233f4049f89920690c16b7253d9f420289ce5461ed6e405824d44c90b3d11782c06368915b25e4a2ac92a668bc6d0a5155526f3512e56cf7254ca8445c8bd263214a7b9b87b089a0a67210ab88c5e262ad1b23644c4c8b35b3dc0c2c8971ed332192ab4416420fb2548494cd64626a892b58207f51e329920251d0e1f55651d322447f94c967ecb)
(k 7 11 0x5c9ecad0b940ea2a3094c8d4b9a892ca53f129474f54967e1053ec96475181b2c3de4651845d4b1124aabb04a3818a30da4a492a6a5120cfe25251919830365c644965a2e62e2463d66a838d8f52e4892220b9919833b92a4e060da9483f8929fd06519189944c0d96b7))
(br 129
(br 54
(k 7 12 0x4689acf448d33252344764a10f3f9ac6596a7099132cb5097224d5a0fa5ca36992b426b3f21d32cb26ac18c8a532c304fa5095a9319615b374c8cb266a232cad0fa56a65a67f15a8792aec8488da848946982a319646d4e2373516a428cb4ccf51210b3d27f3549572132cb24c495224c92549b4d5ab7)
(k 6 9 0x30444b4c60a8c5b8b728d1228d82cb0a59298256860a3546224c165935126ad4f5a627a92ab49491260bd56e81))
(k 6 9 0x20246d07509eaab1f649444a0f013d51a3ecf55ba8c4041470750c951a1268922249ab56ebb146157355560e25247e73134dc99a429492147e0b495682ecaba2c1e02d3)))))
(br 90
(br 101
(br 99
(k 7 10 0x13244aac55a9c44889a47514a890c754244d232464b1127b539fc4a9122650622444512735387a9f41b4ee41dea10741a46439ea548955aa482a7e8aa0e44855964a9059948734c8ab54a564a1571d8c8a92248340dea8d)
(br 129
(k 7 11 0x949329510943932509b44e50e4c9395860a1b5432323626ca9848952a67e8927e6088954c647b884bdc4693d5b85956d37294a89eadc8d408750fe9921c4d90ef73689e9b484a527d0849fcb72529b4a9444a52aa99184a4fa4aa6d83250779493d5492112aa1a642dc9fc952a4088d2cca5193d88ea651246582f5)
(br 84
(k 7 9 0x4ee02176331541c466968790154d762242dc95198dc8c2a71b8e93b226f78a91b838585465d99c2667b1b91c849190f41e4a41d237acac418e67b8449cd4e20d360fa8f1fd131cd7629c3d4fe832024f512235ea730734789941aed6e19c44a0292a8e733dd573f)
(k 6 9 0x54d23083c6ea64f6469b2264f64641d238d93f22b1327b235dadc8988f43ce65d8338fe5da4b1320e60912734688da8699414ab08290e7a5dc8d372b))))
(br 93
(br 129
(k 6 9 0x1522566b1b0f69fc44369234a912b713f89c6427ab74abd446cfe2550e5196e2346d2fd2e2a450add4a284950a58c9f4f725)
(k 7 12 0x92c7d1116ea112344cf6284f54c89912595c443d87395bd51a1eb3f41c8f91b7ac8d360f59f8f58dcf43d6371d27450891c963e888aca53237ac5d6e950951f64a202a32dc09b51a96a68bc963e22441d2b2514644c66222c33f41c46c9444c4483a64399171254451d236373f41adc999ee8b907496564f5174ae36a37aaa4919ea2562247c839131111d3fa8532c7))
(k 6 12 0x42429c8d3dc442a52e7ac1c27e66111929ea956085ba94161368b27d13294a564a233257ab06069b232465ea4f826cfb25232f581a8c448a92360e039c951a9522532ab)))
(br 96
(br 122
(br 84
(br 142
(k 6 10 0x25536215665dccc599771707565814636b332d2aa70b32eccb4e92a99176518999998e24ca38bbec4cd258199622e8f206875d91b17e8713387a656611b4396d467d)
(k 7 10 0x13323691b2c0b7359184cc4445ce73599aec4ac2dcce2216c65aee6ab326a2365b43a8c48c59cce922eccb596322769b2cc47aec49a2efb9285264a9b11b9facc3795741d1b3eaec4cb2e6a9d14646d4e4cd3a2cccb29e99aec246872da8cfa46e2e2cccb1969d0bb8f9338da2e4cc937da5499a0648d031f7335d91b5986395d961d4990b687519f6b32d))
(br 140
(k 6 9 0x6589945d469f0fa09b7bc96ae87899204b751c0c92a767d843ab596c723a24c991267f0a1c753592a6cfa136428872cb493c96540c955a4942ed3592cec2ee4b172653ab3)
(k 7 14 0x2a27925c9f12a4f98efb1124caec5d93e0fa9363b2c968933e93a24cad3c87d44832d26a8a6a7d07943a2ead1172ca7692b3099d254607d2c9331d32d25524a4a06060f2ad4f81331fe77250ff172cd2408799a2f493cab48ea4a56535809152a32d4945dcd6927d59837c943e8de1f46f9dcccfb2a29ac5c8b94e7da2499a1e3fa652a9b1f65d90f13b1b59896c7e06b7)))
(br 86
(br 105
(k 7 10 0x2068bd848bc646583e8df499d884ac2951464d97626c9383d262e32d3b63c5411faac4e2f051494a5262142c946934f89327c951094a5266d819394652912936c0c47e3a2ed3ba2c5c214aa848fa1251b495983d86b22a5c429969f11a2127b4aacd8f25)
(br 140
(k 6 11 0x11731c32d0f0310ab30bb8b81fc6d49aeca3598cb6385950eb331c474a1d950e50d3fafc0dee176598ee499964fd4381a043e8b33cd26532527624ccb948b332d8f15)
(k 7 11 0xde63b2c1be3624cf6253251e4829bd96b3084c957624a24a934aaee2e17651c960607d9975d92a92a3639154149d996afd24426924a44a49349afc95668d166529094a52a5240b23ccee92b38a8538811b6132b45d0382894a669523654d235dc5c23e599ca528485557e92b301b4a3b696672296921b50584957254328771bd2a36d7c0df574a8db432bf4994c0e4a9b)))
(br 130
(k 6 9 0x9b8e9652916d3691a32c43c0e3a992561ef4326d964ad6626e060b636c0cc769c24275a64749d1328d5984cb4d8e34c23ed3a2a349d4762f01)
(k 7 11 0x4a53669c0cc71764d946a909b819529520663843aec9b0b6a354c64638a32ecfb54c048c821d7616c9b6985b51aa469b1cfa17669927490875d9a645cfb49aa52a34ccb0ee8c83eb2e0232c5d996699f44d89f659a649bee7ea915980854a542c9527da4a324951994acc9295980c5d3b15))))
(br 130
(br 105
(k 7 11 0xb724c4255a242ad2764a971328484bc6ccb2de3e16f3f12e4996f239286b2ec4b60e918b832d17569331f27f2515645d762ed970790a541ed220de850decb3f8850faa35281bd0a5b86f659fc276774c96e91468b728ccb06fa08a38ba144ed4647d0790a643d9962d290c7cf7a78b732ca39e91b0fecb83c953ab30f623e7b4c89dc95461f459a360e1ec4890aa356842a54a324d96c7)
(k 7 12 0x28c4ba544a8a321484a4acb4eacc5196620e8da5576658519258dacc4953e4252559b2d3b35044c933fc5d760cb2b47d264febb8181e49188aec8d9032471b9aa144b9762361ae063bd741ad2e5dcd5229904b64a7f5db2d6620e568834caec07995c44f62647b83acc495261bc851e566cb63a3440d9646c2667b035989f11b40d3e1331b59a7546b7))
(br 138
(k 7 11 0x7dadc5b99624cab56b4c5d88506b4eadc41d2549ab5a7171962b52e45c52cd47d9178d93ab751a7c0db3b1e6222772545d6e45c96ced0a5d91b0fa9692d5b87d495a73b2365b93b69c5d46525214d490d0533292909494868325236282d392c5d3ab303ee227b698439b47d5182350ecb34d5ac7)
(br 142
(k 7 12 0xcb2ec4a98e8d13e1965dc0cda32d8f192dc4b8da45c7dc852a63b4c5988daccbb1171eea8c94da237351f692a37174f895a368724a8dc5d66a33f8bb31c42acc5dc5d1a08dc96067d8fb8ba8d6e45c5b92e43c94498fb45d6e95040cdb254391b8bacc47cf67db1da6a5)
(k 6 10 0x12e4fa8ccb2ec45d7614abb81881aed8e8d0a3b2852a8c4b90ebb368a34f881aeccb63c6432e06b70f649855c1cee24c55c7e2e09547d5b5b9ec5d89d9335b47cf6970ee93818909ec42a8d8ed3))))))))
(br 82
(br 98
(br 129
(br 136
(k 7 12 0x2265a1ecbb94c5c3586f5dccc5d89b28c8d13651a7e6627d4f2b1ee2ecbf26a16c4dcde5aa30f65db362e33496a6af753c642fcd328d3e0974fb04c734c60a8cd62349f0c14fa8e5619a6994669036b0546669ef190aa36a5ab93d86698e409374fdef1912b2fd196689320c86204de69090d3e5ab92a5760817bc64609466909f3eaa53725)
(br 148
(br 79
(k 5 9 0x11947e9695bf42d8f6c10bf2b64ad318e24b05609529b04ddfb4b46e2e256c12768fc6e4aa3)
(k 7 11 0x9326c4d87749b0429d76b71fa8d89b928933ea8c2ed6e24c9b6089b1dd2529dfa50c1ae96fd2871b13b5f937255185dadc4d87749b041dd7e66bf46094b7e9438d89da368fafc9b92a8cd365123538d368860a6cee1748948d4b1127d519ec29cd15b8a73463612351c5c91b458215a689741a35d2b60a4acd1668c718f2b2b49b51c8e4a8d))
(br 130
(k 6 10 0x28c27e2e5385193ebf26e4afd1265187b0c747d37252ea9e4948fab4b7919e446c47e92fd8b9a2891218d98229f1f1498fc85317e8a313e6397651cae4ab9)
(br 166
(k 7 11 0x45cd198a428908ba36bf44e6222733968d11a2cd0b7a98eebf28c378a31ed8e4d9e64a13b8b89f99bf4378a32b8f67990d2426c9f9292d1ee26d7f2560931267217e8831acbb46c4f9f546a914e2246096e304f69f898812244ae4a9f5f84fc946393ea73459a1b4a949546226c113ed3182bb0c71834b8ba8e8e182a73443057618d3651846aeca33dc95ef19)
(k 6 11 0x11723e8ca2eabb044c62f1b1526091a2e53a0bb34cdab92a45c9529d9086087d51c65ee24cb723ca318231c6423d3aa95f85d9472b11e41946bf4659b25)))))
(br 105
(br 104
(k 6 9 0x33677190fe535424d5054a5eb1b049bee52496321f69354c1c5f99a4955246d1347c8d3ee5207f66a84a599a7da4e32c11133354220a8d3ed2619a1ec7fa6a8448a4266a4e32ad)
(br 99
(br 125
(k 6 8 0x24aad29a9291744d19968a12272d94b04505334a65a4a5eb070f6568ad899350f72d2b57e1ec8acec9aa2a96d1c90ccd4711)
(k 7 12 0x1151219dbd42e527070897e95b1315a6089326cab838a4aae2333232465217a8b90b983983358f9130b99a94d90c1e66454549730725b132768395a60c7e827d08fa327b2929b6088f9ec2548d8f942ab26c2a51925ab9a5a4e0e41d19157138888cceca4a321ed732d297297ec5c09f5fb043ea8e761c43ec64499e449ae4f611a5092679146a9558246a9a766d8cb0450926792a53725))
(br 84
(k 7 10 0x126c124a0d7110d693a688920c6b96a8c2ad538385d4b62220f334944dc5d826f1764b9414981133531887296938b8712245f16d3f2d5189d4b582fb15328e5a7a851c7c304a38fc944785b6085b0ce2acb71751cb6821254db0441d194ecd22ae3e18c9f7aa8e6a07f25107999f692cd454c9f92851d4c9f99d347da7e90cb421c9f51c5e227d)
(k 7 9 0x9b50ab452536c1232fd165948fd8c8569137eaed13110fd3c9073f512505723f4505fa60d2449546609fab90c17d8c124d1f51ca62e951f624ca18c8fd274ad28c28d5afb44846e4a4953388a3c7d8f6222fb44a8c99a4a1372594a32c19a8fd08dbf51144a8c44ccd50946ad1465f93646c3fbeca5a367da8e5228c509ec818cb062e9f))))
(br 93
(br 99
(k 7 11 0x4b42e52e2e48d1f5262e424a613ca5b233dc1c4497245d2d44454d04438b9499126789bf42847a85f5265a891e66625a83a5ea191844c444b956a189ab4888792669d99c5051225a8989bf496a662ae27118b8a92e414d267992846889a472da096c4b60e4b69a7e9a418e66f51253c92e933e895a67292671113331a46928b91a48988cb5f6a3)
(br 84
(k 7 9 0x8712f505f69322624d3a1067d8d849d4c4466649caca992199a271733bf4227112a6f5438fb4cc7d8df234d8979bc4a8f297bed26c117e0bf92cb48dbf5063592f246157419594131a2f2d7d9411a42faaca0917888837a899a473545d2b2da1cfaa3)
(k 7 12 0x136c1226fd464a699a1ec9b568a4d4dfaa1252839fb1f17e44e528c93320c7ec4d1311096cacfb888c10a349c95050a35f83d8cefd28e5669222283177ea269229c83a22fb1365fa360b68fa8c469f693838a31471b4cd13889fb172221268d60888bec609f4cd518a37ecae5225b111355060e41483a373525725ae88b87bd0657252568bc465aa30938383ea67352672d95b0429f11959118bbf57295)))
(br 125
(br 81
(br 99
(k 6 9 0x115113291ea888d246ccc20f297a9e4a4a4a236227ab044454d276a1ca6de24b17232348875497244c468e27c5cc448aa26889a6672d)
(k 7 12 0x96c44928b99692d9491b88c5c4b652224b988c84445122232d5ccd42764225216e9b2d444f58d84a45cd36424a4a6c662f2da582e60e0dab988ccc8385cc1d2599a743d511aaa4a8ca92525125cc6e6a9f26aa093e09b92ca48dcd6ba4cd4724d651232668daae6b2f08d99d5690a562471b8bd049a87f16e3617c5ba5a7e5aa9))
(k 6 9 0x55b34a90832756e1a254ccc54a4d830f0ad3052612d25b294ab05367f07b306525c8c1548f512938a4cad305a224230460cbc90c1e66934fa5c5689494396a66bf60833667070509eb293cab556c7))
(br 85
(br 99
(k 6 8 0x933c9c4368f2ad0a9969ee45d053c83b9267992a8c4b88d4986950454a3365225fa25c892355a0d27d0d22467d24a53499e496a254713)
(k 7 12 0x2342de1e9d11b4ae5248c791fa4b4fd44656b94b87d3f489282b9246449411259aa22a09f5732b2ca9194f48e524b4fd44896d05731751a54267072471b2b5194bb444b91306749a230f3dc689113ec6d1e50497088d04fb1b7e8831fa4951b96d04958479071b9a88dcd48fcae5e16c9098d1720e92a3f2322f1322216e5a7ba3f2ba09f546a9))
(br 81
(br 141
(k 7 10 0x1054a43c9125cc8448e9218c7b48d2d446525cc5c2e4fa4b64a4643ea244968213b412dae6420f5a49733303e8a2b93b8d3259a847b047a8f5a4a24448bf349ea2dca441ae62e9f095cb549494b620dea4444dcbc2e8be4ad1f2dd0491889a3f412d98c3b84f7aa7cfaa9)
(k 7 11 0x224a91252da7c7b8a6cb511999054443c9115c9f52a1a45b54cac889417e89d8d67e915521ac5b4f85ca332d1261262dc665b4d2928cbf47ea541ae0e2765b24dfaa9a5c5c4989343c97358a491f96b04fd088a9b6f9d887149465fa93a5c5c1f57e4ec9395c94b6c7))
(k 0 0 0x0)))))))
(br 104
(br 105
(br 123
(k 6 10 0x16626c136619da3c7b5f89da068f5cc94464b910363ca64a127292e62a2431f4948fca445ae60aad09f22a8f9497225c933588aa3e89ca48a92940d9b193d91903691b2594c1463c5536c1)
(br 138
(k 7 10 0x2fc49ab42b4feb709d8c8b313abf2dc4eb041fd26ad948bf41cb74498408549c1d7e276485ea7f5b8a916e4b8a14fc4cbf60bec3f87f06b414fa690599fd3a56d050a0f69d2b45688b60c763e0bf4ec1c2fe6611d8fa469d9f58ec112a2464990ab526b9)
(k 7 10 0x4c845ae5831d08ecbd8246c4cc757ef50b32fe4a20e4cafdea41c3ed3283afc26d3b9290524acd2971d308cd4151a4bd177db052729044d742657e9d7a89791b29494599825b9562cc898dcd59a132bf2b440c9f23652c108b8391a4855ab911a2ccb766a260a2e445ab44653930929468bf4148b52d72c117e5c87b22c9b60a763b1f)))
(br 129
(br 142
(k 6 8 0x1829315a609135ba2c275825fa429b17e1ed6626d82464b714b3da6c5ba354e31cad05b4d98ec149ca44d9164e88b5696e26c0b69bab85d25365a189b9ca4d831f)
(k 7 11 0x1292dc4e8ad2744cb363e16e5992713136bf034a2d4e1667f23526cd9485f95a9315a4a4993dacc639520f646a3e5225c8d56a6def2504d94f1b485257b8bf46cb794bd4a191b304ad4d83db356e1164dadcad092c8d8293468cd46cad08d4981b652934db0445ade3e237430c1949728d0a0ad6365683d95a4951b2960a6def05))
(br 125
(k 6 9 0x11b5fbd424d831d099b052626cbf31cb77aca48ec045f8832e4c72fe0e31d5a19c7f1133fc6c9d9ea8b5b831e9a5054d9dc4c5497e9b2265fa4d8315)
(br 89
(k 7 11 0x5bc4c8396ecd20e2de2615a8396f1313b2ad6ecd99a2c202cd5bc3c5395a44d053348aa025523e456268b83b1c4a51541494a32cd56bdc6694e4e9154744a5ea8ec850523247d6ecd45894bd51d13b535298aa3b1310b053f88ccd482a8482c7c535524cbd5ef1b)
(k 6 11 0x6693a12690a0ab94b88fc74cd19b072b58e27456a5ca5932568a747d6e8b20241467498cd23f1d4c95ac7898b519a455050d62dcd2cd9da3e2d5eb0116a11646c7d9aa70995fa7636ab)))))
(br 102
(br 128
(k 7 11 0x22cab1064aaecfb348bb116fb44adc4584591f4aadd5611f5f9a51913946d6a46d6e8951889182a11465ba04a889cc7d6e955dc5c5d87dc6546c71128c84491b1b2ecc72328517671838890d222d1b44d0d195185b2762dc3c495179da8ca48692167e8b1255188945c6d6eb3)
(br 140
(br 123
(k 6 8 0x444ad89856c8c568ad1c623135db1c1ee264d6362368b56acc9293263a9a23cc1132712b6ba474474c24451da88a12b49ba867b94c94da49438b04598895ac6e6b03)
(br 148
(k 7 11 0x44c44b4c8d82b4a1a5c5da69f1263791f24493ae8b728cfd44853c6d421169356acc246a7558ad59899224ad5db1c2ecb713e91306ba045b053e5aa36a72ed42059a4ca7919ec285269f568fd1768dcd51303)
(k 7 12 0x1352d425f35475120be53a24f66089340d5a8b13a4753544acc1362212689cbd12c7029cf7471bd421b6064446f59871284894741e53238c458f511a62ce36a28a1b4c5d9672b0db038e89d20622da625ea32dd075d8b38da266b1f)))
(br 146
(br 148
(k 7 10 0x2fc9596681a9c599825fa4c445031824c94693959172cc3096c69838613f4d35faec2dcd3888d329c69aee063b895a06fd0990f69181b4d26ad1562b5662fda62cc5a9564d5672b538d307b69afc7e8b340e6a63cad2641c83a348b8c795a06fd0b3a4b4c2067b958699ed7e83cd576a1)
(br 76
(k 6 11 0x63aac2ad8ea718e819a6f711f40c95698499a681de434cbfbca542fd2a639c422da69aa84c240c819035fb1c8da26699020f74f2fe0622ca99fc9597e9363a8488a0e34d7e95a8aec40cee9d)
(k 7 11 0xa118e7134c2cd7645e3e2ec8bc7d420de2866abb3dc908d38bc7c9a2768facd3a2cc59aac9d22e5b97e2ca4e9c4a159869acd571f17e41d6608b8b9676511681967515091f17e83cd52abba49a42151f598a72ed8e4e8819a6bf0b340e9e4465656a9c59a7441d66638d3508c12dd2a1a66156aee9279)))
(br 86
(k 7 13 0x40c932ac206d308992ad39098f614c9050a124da72118f2d475124141274144bf511a4aec2067eaecd34c85ba2cbb14190b4d1216e69a245385ba2cbb116d344c145dc46931f16669bdc22c7b8185dc0d6e23f1711b8fc0da61ec599565dadc24d760f68927e06fd14288926157170a3449268b8fb4e9329)
(br 80
(k 7 10 0x30463aacb320e256c1267079aaec5d85fa648bb063e2428baee0ed3060c7c2cdfa2fc8b34d83333ed2612b7e88b8dacc81b054e4ac5962e26b173dc1c8883da548b94b04949130f633cad4e20645b06664ac45c1c892527b8bbf57749)
(k 7 9 0x3f495b0440cd360859bf45fa8c4e4fd45add131f1fa2823dbf5662256e2570360a9c4ad828391f54483ade222dcc14a65a3ecb746cc11466097f1111199899c462e51d117dc1e6a11fa7a0f291779588bcd60e691079491f11b179aa25fabb))))))
(br 92
(br 138
(br 89
(br 81
(k 6 9 0x11348e92d3105a187b89a2c99aec49523a6a0a34d234162e53517287059ac6c5a9172d4a6a4a7e95c214c7a6a4a69b28829a5111065a8b7354f86993b49486833b)
(k 7 11 0x9d2ed1105ac1636639a644c2d682875dc1c9185a88b2d5fa2d66b1b08fa2e0e1168988b4e0a2ec90b4c908d3a4bf6267b116639a68888b31c89b4e0e2a42a4d3a0d242d66b053de368510f46d3a43d3f20b1b459213f4415169d22e20b1f27735459fda6b7))
(br 99
(k 7 12 0x153413ecec24dfa8b22622546fb1138393b7e91156923247510da54cb4f751aec3ec7b4b83d9f6895188292ac120a4a9ecad10a4edfa5692f486228913b5195af74587b07b3e860a552145d843dafc7ecc52546420a8ba5c1d26d3)
(br 139
(br 105
(k 6 10 0x3f44d50f071115050a4ec49d0e6a584a0c7c9ac1e96a30a33f692297079ac1492a0e24ab09a5fa5693341cad88c8424e0e90842a0d7e51aa419d1d499253f4d249449b0441d4349ab68295)
(k 7 11 0x8b24a2ad4b0e23188954d1d332026b13e27d06919fe36a312a24cfe50c934594b2541fe361fe23351124a93eb710a52e5a4b62249aa546fb26628cad2a29ab0499c4452666fd4a9331c449b04888d249a8d52bb))
(br 144
(k 7 10 0x1191072dcfd548b73f51624a0d28b99d345bd0547130fd0c65aa8d5206999bf4ad45aec3493ea0842a8d6e4d449d060e27c8387db096e8b2da5863aa988bec2ec937e8ada0907276a0c9455a764dd3b4fdf711548a11fa4be0aa0c7c929197e867838491855a9308fab456c1e662b45055b334fd3b7dc4516d3)
(k 7 11 0x1ee22d123ed26ab06324d82bb12510b1399b4c44889458630c67f5a88ca3e5aa8d1b558711072fe66c10c65aa8d764cc558635f9467d05b50f07999468b69888a5469afc3e87d349118ea8df64cc7f4c51916a348b71f13383a228d94d4451b51bed3f35)))))
(br 130
(br 128
(k 4 5 0xb704cc6d4721083acc83b1d7735)
(br 123
(k 5 7 0x10309581825656a3275674301864a958192547d8e40c97c944be76a0c7e42d3)
(br 143
(br 105
(k 6 9 0x3f43f9fa2dc0c15a612657626513212963f47d9db1c41d3a2367e9bd12b325a3f64245d2156890d2e0ea78599eca30d6b741d3a1fb2d1317ec0c34a228386797c85128b)
(k 7 10 0x292fd09f8bade96a331c112fd1fa9516e2766a9f5182d96a892425566a3f6929d59c6c4a8ada48c748c59c6e6a4d41ed13492a72111744a5489b1ca4acdfabb1250b5449494ec6e6a2d3352542748951d268613aa322d6e25b2113b350899acc42b4f64f82d9768b4487d29e8b4ed25fb03))
(k 6 8 0x12b1340c2544eace362372b81cd4a4a420653da26061fc45a252a63bf44964283889c0c1864a83c852a26488c1d66d3))))
(br 126
(br 93
(br 136
(k 5 8 0x4bc69a37218f8969162ae37214be5616ca8b1c952a45256134a2e2689)
(k 7 12 0x96c4c24cf60d26799c8495a2e4c52199aa42669389a42b32a225b5189b1c909335452a5498e4ad332d85951721254c75093322f134ad260a9496271726624e972b8f88fce433ccc98d1e071d2362fc34926a325a49a2656113212a2bf8f91f2368392f8fccc5fc5e9221f2b1a71f46c9097f0398897a4221d7f6512a5fa7641cbf8f93312fa4cad262fe066123e2cd26152bf81a764b35))
(k 7 11 0x45c8745c0c89acc46e42524a4a6b1b4f921698994ec930938ec4d662432512535893959312cb13485171d81a748b98e13b358d851c5c4d5131b559130b64ea8c2da26c71124866b1b598495265b1261325f495466b226a59ec4ea2646531a5a2c4e844cc64224d7f358188e9848b96590a2c45a4a52e2ec70c72cc8b9aa243d9174593559a75a71f))
(br 142
(br 93
(br 84
(k 5 7 0x7d16a92c7c92c0c5452a44c4451df6930953f91f4443ec0d0e4451f40d161c49792a2fcad26c1)
(k 7 13 0x21c92a731f4d48d9a611a8c9a67b89911222d3908f7486068b04499c6117e6d4c9510c32d2431b518bf608889832b12b8d9254451b51983353f8ad2be8bb051a1ec9321cbf17ec12422af1f81ab5a6952262ae7bc64d34c91f2228fc644ea373551acc2fc7f2265f9577ba5f194c92324699cd54623e81c655ac7))
(br 123
(k 6 9 0x11b1528fcaca8a36304a8cad260c68f46ca345c0c4c87f15d034ad4621418d0aa98dacc46d132233f4ad52ab0c71330335831e5e9923c2d713aea42a311147d8e81ab51648556d3)
(br 128
(k 6 8 0x12151aac2dcc14598e485471306390a9622c5496f21998a363bec28e420b542a2ea32ad5244ca308b428428bb335bc85671b)
(k 7 12 0x22c90b1c266265bacca1a422de27030264b790a2c4d53e4d5175ba8c5b916d31135bace5a1469f2a4b3499310a95f8a989b0445adc24c54a16272581a744b966297174ad462cd8e4bcbf1328c94b5fb1c4e697176984ca4c29ec1a88bf52e334314612a69b04a33591352cf6296b728d173908b34e265fc96071f))))
(k 7 13 0x55a3e40d0e28c8d8081d5418da5681a8c8da56b316654aadee17e4bcbf8f8bf8188722e235d152508a988d348d5d89aa8cbb099cd546b326a5d890c1d671f05dafe6b034e824e0640da71f12a63890b4e06bb13e63a0640cc769bdd5b25)))))
(br 96
(br 93
(br 84
(k 7 11 0x21c3ee3a0de719287d9471d80a6c8e891cbc919471d2d8a31468fc76020ae3dc81afcc69b081a27411a691cbcb68713643a8e4a7d1467d9113e93514649c5d1a5051111749a231514649a07297e91140d2911a7d9333123e49c063a951463dd365f8bf256ca28c51a6c9513643afea61c438a6c18d364591143887519f44ca227d87951a563af5)
(br 129
(k 7 13 0x7ec1448d294d87ea3a92a4c13725a9a1d7e0bafd2731d89853c653114e4d51d4cbd42b47d1c52634d0e24c8ea1d3646c95ee29c9b2b4495264591aa1829b414f7e9f49b2fe4a29c2d9f4fd8c91911a28d372541494bf55a810f50f545e3a82ce4f257cd3030c951b0523e4c5254dc74fd94851cb51d0d310ebf98bf4a0bd53295)
(k 7 10 0x8ea0a3a91da89e48e830cc5fa990ad24a8d82a3a28c87a4dfb291266989334e0a1f47ea848c9fa69ab6261464757e711465fa327d222ad409110a124d1f8ece422751968b7505ea445417ea3a991118a899a275124ad38e8499a7497eca52b17)))
(br 105
(br 123
(k 7 10 0x92bd51909b8c89fa6e4a13a2667e9b7aaa4266628ca0a2831f1699c9331d465ea1529b13a4a96c4f88cd745ecc3510fa4c88f21c7b30da5366d92c0c1bc8ea66628c86f2327d7a87d1ac3e95a7b11d4c8ad12381c74949335d30a6e4ac7)
(br 78
(k 6 8 0x51a060b649afd3e1f48aa669b2fd53250fd408714f8fd8183e9f71d54c64265058189acbc9aafd52f5)
(k 7 12 0x2544a822c9f56a8c7da56931712a56895508a12b469a4a32c712a2fe0612afd0995fc943aa76f5638ad0958ed2c16c7b63afe2e1794aa660a0c75f8c727ca94dc9440cc75fa841fb3125f25309f63ed7e83a5420a6d9291652cbf2562ead94894a5456a6a3ec794aa7c92869a4a32c70c77a8fb4aaa62a93)))
(br 129
(br 123
(br 77
(k 7 10 0x2663f310949329528662222a78cc749ca3e4c636265398e8a78cbd40e31d2b54e103190dea923a992681ee3a7d0433698e2da4c3da36a1a9e520de7b17e9f1f4aea340db293d93ead0b61ec634b855d5f439335191c74c20710e35f3bca45a8b636903192a53b25)
(k 6 10 0x56cc52b1331915b050a19b4c718e772c663a365725256a1850e6663ce4e224a6d24ac78c952f515a29a2b4f69a9c49c951958a1ca55a8d2a64a1c48eaa5ea3d52516a2871b92cd632a3))
(br 73
(k 7 12 0x13254cc498bf47e9362731d89c947e9392a63a27c6d5fbd47a84693739264a913250e2f198e8aec641f4995fcd5fa0954da660b1f1051365f93efd4a82fd3efd50895414414a1254a34fcac2ae9f82a6c4ace24adfa31c9f4dafe4a2969f12b5fa96fd8c94326c92c644fbf55b29)
(k 6 8 0xf51f454c812a57e0ef2982a6c26c4dccc5f9371f9289b2651f7a8fd4d45aa6c8ec7e32a326a5b846697297e85b1ea790f24c8fd94a5413e9513ead94c1536a7)))
(k 7 12 0x15224a8d2a4fd4a93a7b88ca4d3312a56c7c8ec062e0e23f4fa2a52a93639253d4495eea91ee9502652af57bcac3d646494f54e854c544ac151d1320b71d54bd603178da8c2551d9489b28c7aa4d521fc4aa4c4aa268b14b4982768749292929ea49aa62a47602a38b88cc4c4a894c6626a7034d269a9691928c9b8ec058efb))))
(br 93
(br 84
(k 7 11 0x47446e06fd11aa6881add118e894a8d1346ca68a394c0dfb19404388fd28cfa1365fda45fd4c8d09b3491aa38f9190839792b44e9a8e9c622094c6d7e992dc9485f7ba8e072503e913219982fe36fd3894d4753227e83107215b92526f1d4c43dd1ba791ba5ca447657511334a5258da0626c8995d3546f5)
(br 129
(k 7 10 0x2dc8d882a256e2fc44c8ec84a25fa25fb310e25b9465f8fd28c9b2fe5226c2e9eea109d2866a50553285fabf4cc944c86d5b81ed3a1129945c85faf50bf3de9a28cbf0f6f7928f71ee5fa64a32de3a44cbf485fb19)
(br 99
(k 5 9 0x1233dc1c07ba6c44a1929110bf99a4659a26a18ea64a8888c649912f88a62890a690a8626fd)
(k 7 12 0x10146420e0e0d246d8e4a7ec7c44cbf3891244e331120a5fa262dc8cbf506a10992247aa0e0a47d112862609999d128c9ea54c2eccd131ed42fd0fd3d512b723e8889b23a7ea0dea474fd50a66428b111438612268d1427a9123de33113d83da251917e17f1b3da8490bd5fa0e32540488a3f191393f63e889ea89518a107b9c49b8fa2250c9421cda8cbd446d420da9b7aa231d1420f7217abf532b3))))
(k 7 9 0x13afb13a7b89d2dd3e1018da2415e36f754a8c4e892cd48dc64a91524f8c69b7bc0c51a061fa54936a38d84dc0c992367e936a34e8959ec26d464c8893dc6deeb314e449010f688c0d363dc7ea9c3f626895591308fbf6268940482a9c3d8465571388bdd66c7)))))))
(br 91
(br 104
(br 93
(br 70
(br 129
(k 7 10 0x494f51137ea4b4109544d6a46cc12558a23e957a87b0b284d3492923225ea9966ca4988c12cf311831f4a8a9264b51ec899e90946453c7d9a1ec892d4609a71f89c741e42b6525927e9bc24f61367905992ca491a64da0f29b60894c4c2d46da69fb311317ec7d1305)
(br 122
(k 6 8 0x83c5c9aaa645c8ea6b3f1324a99b5341c6c8ea3e1fd53132369233f8db4c52d392a83353353253178d96754da6414224998299b0120a69854c3c6d35cf67f23)
(k 7 10 0x48cc506d2c937253f441dfa6299b3504d306262b5a6304c5474fd112918c5609a6a633466a0b231fb130f6254ad3fb4e2f1f24a4d495182a6c4dfa45c4acd58a135b19cc19ece9f8a2d6e2f232ce5667e47c7ed462f1382a844a6268e841e2e9509545983137e88ca273f09fc4e4b176286d6691747d3b0b244c4c9f93f19d098bc8e0a93)))
(br 130
(k 7 10 0xa127a4f5ea8311f4c9251125d3f49791f8ea652a23e1ee769356b4c449321fa4ca5445a7ead498accfc8ec5d43130a1b395b8b8a6ad4cd126ad266d23d49327e5ac7453b3423c7b5089fca526ad308911eab50997acfe7b2319a5a92a2253719b3f1faa121224e52ad3d89922456da68212530cfe3a254b52b45696a2d5134124a2256a569234cc767b03)
(br 142
(br 90
(k 5 7 0x8944d232a691bd4539361a52a23e89c5d124f55303094a12832e8814a894a2e830ce8b9ee26a1)
(k 7 10 0x4c6a689a85030ab45d5389a06265a71f0acd4cfb4f55248c548d39493d36c6cfd34841d4c8d982fb27e9ec0c9f982d32029e93d36c8d32f511f23e8127e2ae46694a8fb0d360a471f24a48e3e48e7b034cb342648b89a4615295265a61b447d1644e7e6522a56d25669092a4994ab4d262528f9947906d1ed233ccf6061b47b0be9292334e6e791332113f49c4d42ad))
(br 76
(k 6 9 0x13d4a424c98c0c8386954c3f8d2d38fcd52afd1fa48d535067af52aa9aa4a464a6a531349834ca40fe9569cd63e535194a44f69a20e5325819412473d23622f23a0ca5eacd)
(k 7 12 0x28427a692eb14224ac9a52afd1268fb341d4690d28193d509ea5d5a93d10392a9a534f6979d49ea9a691124d89fa073d4a9134bc9f8d24251b3da5f3d509758a0ca62a2a3aa4c3da5e40a855a29a60a9c60a54ad0953492624a9356a059b29)))))
(br 105
(br 128
(k 6 10 0x12346c8fc7442926474a1a771fa284ed327f246368d11b4c91b9e84fa0b1b123549831d4a8548fe954141fd2b1b46bd445c8911a234754887f4aca51d2468da77054f83aa448ea5556cd)
(br 138
(k 6 9 0x1051fa13b47d125cbf60a3d4a58b9ada867ea4e3a950793a8854091d508849d4548a92e63f1d143848515cc1526ad)
(k 7 12 0x4f51d1828d2428386d8e8954750546bd43a92a2132f2564a49491c1e0aad13223499929eacd27a90a520da6b0da958e84a89560c75fa1524ca524e41a499369fb4b8ea55ea2ac6b0459dc6b4cb059a2644cae4475321fac14fa549da96908a4d5e4652e0ead8288d27a95042a64d65f8992ad2afd08dca53e1037aca48dcd532cd1fa2651a22d412349f6683fa34359165593efd4ac15131f)))
(br 129
(k 7 10 0x19a7e8958ea0a8b20a5aa6c6688b0fd4ab04cd8e8a1a3a3f66216e82c18281375746c1446bd422d321ed5acd94a4c4a56a12b2908b4aa35ea13d46d05fa46c8b3042548745ad63a2526d3f4949291133d45ad60a252c146c949ec23499a3e758e8609d48d9483a91b2982a2d9aa715a6088d305362343d91ac11123d909468811fa7b2628d60a6e0ac5)
(k 7 12 0x7ab34305ea568a766acc234ad3361e5584160234cec4154e8547c475fa828b320a80cfd9a9345c4c6299a3352647424d5b15458152f58ec548a982c587bec15b15136c51529484dca58af57d846bd424440a548912a469127714e44a2e3e41446b14a77aad44ed1f3d4ea538338f547ce68d62b35563f5051013f5ea4060a8d2b44483d5168d53b35671b))))
(br 98
(br 129
(br 130
(br 79
(k 5 8 0x4da44c127ab9146296a34497317172a709130536b50c14d99709)
(br 70
(k 6 11 0x6d12348964569464d9e4b92621764da4426e46a3a49125cc5c2ed0228c919648fa7a4d9e4daa727a9889f964a1a24c194ad42ec4d912a31129ead52a123b0a4c8f94e49a6cdb09)
(k 7 11 0x9d26c3692250d4627e91c953b091094889124cf21e52a26ebb40a9c40a1226d12b50ba5c91f2551226279262892e6ca0a2911224eca49e89d2455a4d9e451a7ab99284ea04590c29e946792e54e48c2752a36cc4518952466d4e9831f848c112a9127a7a95a8127b0912a2629d40a256a7b)))
(br 136
(k 6 10 0xbb16a9512565b345199a44ca33362e254ad28c40b364a8482aa3729237194256a7b0a38ba123f53d5aa244ce5a29ccd8ca4ac1)
(br 148
(k 7 11 0x112a312aa72d42554e28d6a7b109224955195a2eca32b49ea554e28d6b651226096a3051b51a7c13b3d3344dafe4a26cc11fa5693f48e7abb538fd464ad13b3d13a3481467a9d3db2d6a810a32ee7a568a33351350d090c18984d9b54666c94a60793692abb0da48b341b646a353848c7b65a0428e9a8909551b056a8d)
(k 6 8 0x3048da9a6089a22446eb26d5da8c112bb32c7e2d4a30f641aee36cd242182bf13a5fb364a2d49d2fe3281))))
(br 79
(k 6 8 0x48465c6c25282d2e2e111848955acd441a6620cfe1ea8935c5e360db4d236913049a8a6c6cdb112528ba35f6a3)
(br 139
(k 7 12 0xc17dc3c418cd2d5571b25a668cd3f6823ed1b88883c6c455078dd060a1fc9b21294c1ca0a5249a228946a8c5060a25afb25b3149451929425270746860a6c334d246c1c899fa46a2622bb0929ea9d334669295ac6d5645433526c125220e6b1b7d93511944d25133b2c1d1a41df69316523553a69faa124a7ec7c669358d907999191fa8989c457681)
(k 5 8 0x7e8ea32d6a12d839d48da0e5d7dca45da362ee5a7e99b110a38da4705))))
(br 102
(br 89
(br 83
(k 6 9 0xf52e48dc04405254e855ccd1b40d721568b28d2a27ab91ea9111b9e9ea95889a4898f544ccb878ab22e665352920a8b27a22652cb818ab28c9aa2e8289194880a6b3d464f55596e368d)
(br 128
(k 6 10 0x4953af50a330a542ad174850a4950246c4fd16694ac744a9ea0cb3f9a7252370924a429ea1a4f54aa2e7e514951a68dc94f58ba3446c9d93b8fb4e2e07fa191f48676d314351c6d1705)
(k 7 11 0x47469c5c4aa0b0910282a2c4ccfe0952b64b3b818828810d29594c0c4a88156ccd16930b9929ea0d25cc95179a9032ae3a22d2512545c0c84c6e0a12a45d7217e5591a712e64b3511622d1b5c95612aab9e8ab92c76661215260aad15b2506b494c214645c94d2951250b28d488ab9472540bd6529d)))
(br 129
(br 93
(k 7 9 0x9911a4e96a4cc646083891a6d4cbd412992933239e894a65ea95040d0492a7a8cc76460f2424cb40ca4f6ad0ad4f50225505204f64f5198e8254b54ccf48ea6a5ac6420d295049ed3532f53489ea648127a7aa551a89)
(br 143
(k 6 11 0x4cb2c46c2d2f54cbf66a2367ebd6522045d15c8da7e0a8ea2c10e5b1fc4a95aa712d3f8a733a25972302dc6d462e4954987120ab92542e5193d52546d469d20aa71028da0a4a5357ea2516c1)
(k 7 10 0xf51328c8997aa24928997aa541fa44e9a8945884a04893dab42d895518c149884a2440ab4953d87b14d090f544a659629a89305161822064a8b99a74224ad4584589965ab48d8cb568895a82c9d444a34cb1911b32e463f51b44932f59484749991c6c449727b0489726d9f8a68d31d44a2c12394a54f24c91d2648d44b2e7aa7)))
(br 139
(br 93
(k 6 9 0x40489888c4d4f193d43493a3d532891ea1ec8949ab4495111131f56a0460894c96461fa8d40512112934455a2348f88da4a5269133a4c460e46c4c89994c8dea95)
(k 7 11 0x80afc8c9734b24a48dea2e6663d54e10782cec91a0e85252f580c6c999460a34ac1cf529c7a88d83c06362b43d61e41c94bd5469591aacfb20e126ad24a49a5652254ad12b0717222d2ac11073590541d16898f84eb048911f44a046088dc15129f2528ea5602d3))
(br 144
(br 69
(k 7 9 0x29c659eabb2524fc5ca7f1b809ec6985ca66669484cb2c3d532445294a9a5762050580c1ca5882a53078d89523eb53d4935d905132b5132836588da663ac7434a66997d84089332cf556ca441e5a659358f9ea9920e53e0206797a0f4b8fc15a689)
(k 6 10 0xbb2031d14e7d9d44cd2983912031a26364467ebb5a844aed017da043f9466991d1eb2327a9293d7acfd075da644e8b5274898d99624a9122423ecb44a65a69f))
(k 4 5 0x3d45b12a5ca748db2c8f92a19645c7d12d3)))))
(br 90
(br 129
(br 93
(br 68
(k 6 9 0xa686988c4c34c64534753d8d246cc446bd49e9314fd2a15345a7f138b9130c6468eb3d54c7498856d063e11a212cb3d9467b05)
(k 7 10 0xa9438fef511d1233fcf53220cd21fa4ec64ad0a141a473d408ad3f498a7f1d0d24d511a98ada0a3b3d5497c9e9192333d8d93d4653a21c8b25213254cf63b1b988494f594a55131eb050a1266de2888754cf67e6d0958ea0a1471908d4abd440942ad948ad2544a90956a044e88184a867a7b))
(br 83
(k 6 10 0x2544392a82a2c4966625498a334b94a8c9aa3a2260a27f4d0449cc8b40a1c95087d0c9188ba594513059e88112340a1c44834cf48d3da5652cb)
(k 7 11 0x23a7ed2d1b12a9b12a828fd4757e8b1098e90922e0acb1122249524b330952d82fd5cf71f60821a6444cfd34a245f895226628c84abf41a57f25999252563ec14582fe4b6f2545f8694ad6c2563a3064b331831f4d88910544a2c50d1291889284ad3da041a4f69515954c8ea0b4b9885191c7d969d)))
(br 93
(br 84
(k 7 11 0x9528448d2a20d466512351c64b3917071fa8e91132d1a8924610e4ac5489b18f5226cb458cb504369a444bf44cbd42867a809ea32e6218d131d8dc844a844c754224b2344e3e46525888692a71d0834a91b51a35eb1704853d99a4689c75422b44ccf44952a89a344053d9189989c75964951915a8ec4e222a69912a4ca471d09591a35eb3f)
(k 7 10 0x3d5294141fa8eb2d028923a22315ac93d1f691a7e8dbd6526907ac8c476629198c8e9ea4766291d4e362a73d08899e7a3d6031d9fa648ca4a224959e9254f4fd8f895888990894cd4dea1124cd4c8e91d4cc4d968b22644e3e22489ab6227a8892325391256c7c8c95b111137eaa609f133d8a344e3aa140883a848e884c16462b6271f2c292c448e93252d1b11b2394bd52b17))
(k 7 11 0x8f91d99845a2445a76422021433347d3b2124a7a905474f580c5e36a32ac4584eccd4622c8dc0451a764228d113d48ec041fca751c562efb0c644d23948698a91f08e99d13298d8406a689a9c266269d2a61450189a2516112950894591d22431a52a78dc848091323b013f89553cfd52cb)))
(br 96
(br 122
(k 7 12 0x17e2fd671b0991fa8b4e92ad31fa254bf0a5bf53a870a7a59d63a11d369597ea544eafc8e8bf4ea8d3224c51a7423aa0d0d46aba260b030a37d9662cda7151464742fd3282ace3622d0509d9aa368ea65a70113282869c151654845cfbacaa511414a08a18ea652abb)
(br 126
(br 74
(k 7 10 0x12917f1517f1f22a94a622fe4a8facc9991517f1f59c4c20f3320e44c4e2ebb24a8f84cc7d664cd154a49488d1ed722e63b1f8bb4c4c912177134966609b499130f1334d8a7a5c75259488920475262990b99a853d66630511a4fca42fd32564bf9984593331a5c763f03)
(k 6 10 0x82c95265da845993169a062645dc5e2689206698d38aae45ca2e89828627175d9052fc8fc4d660b98285cc7d32b314222d731769949094a3f0544cc44d498c163eb9464898b98288b5fc96069d))
(br 130
(br 129
(k 6 9 0x1250bf26e4a136a353a5498828d16bf1269b92a7450846aaf3108d4dc952abb2124c8225732d0bf16e871d518849331dab895284b913650aec98a251a17298a4aa32122fc9b92d5d3b1f)
(k 7 9 0x49492a02d324a80880a4b3b6984ec96360932853b2508b5cc542653a2642e4fe87c951b019facc11b0187a2613b4e87f46947018d89da5451ae42343fa75731f11f4e89dc7c9da4d1b0169889284449428d0893d84dc8cd311313469138ea557717))
(k 6 8 0x34c4cd7608b80ccda7352264d67617f3343ca394acc698811a71d4a90f5f8a19318dc7405f3fc6d668d13144a054717))))
(br 130
(br 105
(k 7 9 0x9915a4ea2c83917170f649916116894c88b92a7b1963f5128b4ec0c46846a2c35a653ab31073f51a90824e0e50cfd8fc5d2a1fa9d08b4a9fd67152424e51a22e0d68d459211ad329d598994843d91a8ec5d2b01)
(k 7 9 0x8b13d46845cec80b2e1e0a2a722c80a3e5b8dacc2d90f3f51632cb313d5994b98a2e3f0320640d0748c81a368909945e37012268dc552a11616d3f1b1010d72323e5b8dacc59a4650ca5cc5238fc0d3aa3))
(br 126
(k 7 11 0x11f22669c5445e2a951a68188ab4e2e9d14e22d2b111964cd1b59844e2acb08acfe264466629c8ba7636b3458a724a9aa760613a8aa2c8f88b23a958ac5da68d2060bf90a6a277216989aa2cd35988ea2e069d998a309aa25170320e2064f517354484d4d69d59b4e3e99)
(k 7 11 0x49a2c8ba8ccb22ed32cc44d3316d166591751917598b329f17699a444d162268b65845c5da64ed1744d668d111498cb40d3a24288c7da632c6582fd328b32e069d1038fb4e3a196a92345488fc5d218e81fd2b1746b4e2aad))))))))
(br 98
(br 70
(br 104
(k 7 12 0xf284aec20b2384b4c4d5053352e5d9a634c9aa5cbb9d86d5085aca5357ac6c8989a9c467668713d47a99d6a082a6a718fc6c19b3538ccd2e0da711094d4e297226494f59999c14e6619c6d49a3d7648c2266794935849c58e26294c142ecd447c1c4a136b1e5284c95a70711b34c5ac247992842646899a6c72d60aad)
(br 99
(br 101
(k 6 8 0x17cfb29ca4829cceb5948673de32811134f435cb5f63dd6a890a4c4e5a0becd9290747caea7efb07b17e46a794891a9e0a79)
(k 7 10 0x12e449f49988cd2646526570927a48e568c836ca54325112494f2848f50ce810e633a8445dea79948810a7918a18986169d260aad14e3ee2a454699ed0227e212fb8a984b544c441ac1e4e2679984259b3312b4ecd60f25f19e66a37d838ca4ae8ee47cbe79141ae8a31c66b099192d19c38893ae9e62619c448d2610f27d12a50eba9ac25a707))
(br 139
(k 6 9 0x172b513a48d9b0f10733907495114d51e4951106789927074aaec226858895a2147917c9999c0ee793893333a560ed31239585f0a1446128f83884c1d114489da0a2d9eb1b11f89c453ea3)
(k 7 10 0x25b1b23f0721f1132c32e46839074452ecd12392894d15330accb667098381c6670788aec8f8b92262208744c6cf765ad42127bc964683865a5284c1cce4ba8c5a9ee4ccad226854b882a9a693d44ac44cb518850b58dbdc4a5599990a9711e65b4c1c4d27a830ccd09236b1bee2265a8e6a9f))))
(br 130
(br 79
(k 7 9 0x1a50915acd2d45abdc34468ab64689a5c56840ab64642596c72369091b9a8973de5620e5d16a694a865a27410cb44657091073d6371744a8c568fd2b465a750222e659fa9d19689a12223138ba8d12d3)
(br 104
(k 7 12 0xa12126991aec7a89e8daa13d5761b59a5ac6c92b4c5a91b4b850c4c91a3d762549363836a25a70718e1cda6142c70ce95a36bb23e988e6acb4cd2236bb23e988d2d344bf412f2311e4bb4cee31cbb50884aec3992e36b4d26ad)
(br 99
(k 6 9 0x1a6fd1a61a6470702ec1e8248cd234d233db2c4d8f527e909752ead069a560e12a3cc4cd37e83f60e956587934d5a81196838a38b8cb8489494e849b65ea1)
(br 74
(k 7 11 0xbb2d495a5c5d96a07938c85a70711769912fd1122e4895a9a6cb0308f3075c88b97512a32523c9124b4fd5c8cb3f465ad4bb2227ea5c574fd5c95d84a8e572f0a38d907918b96985ca22bb23691a8c11277519fad38b87e8f25ca5c44972b51fa5ca22bb172a3959ec46dfa5a9073f57620efd699310ef231434ec71276b3075190f21efd0730b98399e367bad4888892e5fabb25a1ee779194b83a8e5669)
(k 4 6 0x674e96b1b20e569233d912bb0ad3f53ad3)))))
(br 136
(br 79
(k 7 11 0xcd1faa916a89bdc27f637d84492a42c1e66102cb1960dacba6a249f839a16670789b1c4b4fd0f590ab485998cd1ec449748589a5c8aa0e4a85a9b4849748392e7d5483d6371723e9588bd3627332570921251e365945d29a6999bed12a322e2146d5081f693334649085d28c7132e2aadc7c9993f8bc4d120da2e9bc47996519254653d2e9f552d3)
(br 52
(k 7 9 0x34c83b345a93344d7641d4613d5a93d4b5773f12d4cd770795a543dcfa5a87d3ed3f12a51c5e2a23c7d87799a568ba8c8bb4e0ea90cb1ee7e4ccf5146fb8a8851139e99a810e2958387ba7e32e133d2132d16a8bbf512c7)
(k 7 10 0x8a8ea950ba518fd2b41dcc25d63a244b8b544a042e92d7d82ecf56a41c51a5c47a0434e0e4487ecad2e5d3eaa44fd07669fa2d4a326acd3f65641d2b07d2d50f3f27f2d075174fa4ad3f5abf55227e849093a9b42ea5a2d5faa91092ea2434cda0db3f6593f34d5a505fa25d0766a058f2f1074fd7228d121246d25ca3334ea4acfb109519758e254cd3dc95a269711789aec3eec619b514fe86c734d027b)))
(br 64
(br 154
(k 7 11 0xf7266bb0da4b9525a8a97a84b96b29668b52a45a9533d1234ccd34f8d29d3350b1b14110a9f998334e33348d8e3ed230ce4eccd7612a9d2a4b513e3d52e5dc8c4f4bf34842a5d3f330a19ee52cd8d8d12a44e93d2752a1a329669ec8569c1c2d833bed526696a0fb48cd6a987844aa5ee47c90d05a61f65a9745a9527d23e4be1e3ee32929b494b358ecb)
(br 126
(k 5 10 0x999272b049cad4363b2c3e88fad47a9965aaa49f958a71ea8fad533908f58bc6c6391947e2ed3)
(k 7 13 0x77334539a25acf44b99a3356af51238799a5a92e5dc949f87aa3e971213da747aa3eb50f6cd8d87da7a9319aa147d7645c66b45a634c24cd3ae8f5a69c58f071214e99a5a89eaa49d3361e6985353f7d96a5d113928838f7759e8a92d69a7d0959296acd63b2c8796a0e71b66833a4d7645c4e99ad1698670fb32ca74d9e47ab4d8ead)))
(br 79
(k 5 7 0xe27e87756a5c999fa5691365b1c398ad4b952d315a1b69a7e93d4b54d3f44b9f552a3)
(k 7 11 0x4b60ebb34c92a8c65b342eca395a2efd125519fa534fd658cb5690732c5192d65ab45a895a8e2efd448cb3f4448db2f50b1c97a9a3ecc7969410e2a0c1c9ea5b2f25e48e7b2506d349ea5a92f3ed35461462ecf41c58f2d0fb4d6592b09712ea33e96b1b16a46e82cb7eaa4335ea9287ad344ab360e12e7724c63a855ad1))))))
(br 102
(br 89
(br 70
(k 7 12 0xb93451925668a3246e3ea713b0713a44dee3d48988b31e5711539ec236b924c89a36617b89acf4a88a19ecac9e871284b995bf4544a486b9acf57226aa4a7a5b509eb1b538f52853a2663594e20f253d62e29d41a4c6e02851a649850b4d3a2d51b4adee4f5294ad352364d656f71ea1c63295b1d4ecb)
(k 7 9 0x9a9a6f709128652808fd50c2e6871d4993b0517214eb98ea0e2264cda6f70858c92b464e2a788848a9c94a030f09153b1c8ea6af70774eb4d9669065b4dee2b4fd32d264cc87c7441e4a68cd41ee0e3d5054755a65b4d3a81))
(br 131
(br 93
(br 70
(k 6 10 0x33a12a3444509eb290d35c9423f51309935a8cd34a8d32550e1469547c5c25e6a19e3e20b453f48f5083aaa24ecd491a66255a7297ab44344f5418f54a9131faa89239aa0d422552ec7)
(k 7 12 0x3f5354ac18d2a063a8cd5a263c8c415fb13132459112862e68b4c49542285324ce2248c8893333318c78c933132a17e8a12544b942d169cbc254a8b1d4611792a04d131e460be8b344888eac799868a6420cce2fa84b92e61c66625c6791a54c62d49ab44c78c851c6c82c4c8ba3626517337e820b4b4ce428b047a666a9512a5089ad45294cb45a669))
(k 4 7 0x34632469a67511a69c149a8d127e32469a69d))
(br 145
(br 99
(k 6 9 0x9908192a7aa1344133253466a82a0271142252a7658a132e7a13d0f72965a9c9ea4e4a68a342ec53b2d1a0cb949358fa9c97aec92bdd3319)
(k 7 14 0x8d1c4a15dc95013d4ad13d03893d4ccbc4cc957624a997bcac46d411ed32f59a85dbd50112956c5da6253251298dbd44bc5466a8ea53255dcad1a9517207d92bde6a404a73de3269a7c5392623b191ea49a341424a9a44a4da8d92b4d761a71f119495264a49acf4469a725509054963e1ed1b234d37aaed322528fc642763e465254151d49b4d5ad1))
(br 75
(k 7 11 0x89c44a3468692e5fabb4acac7a93d5ca32236a7034ccd16bb7e8494f54cab4951052557680ae5a7211194ca02444569194cc4d4e232235467e9f4952b576c70fd1fac711b1b3d54e47cf511f3d53335236fd11f7ec4c7ea4a26482ab63e47d1b7ab4d7634c38a3269cbc4c93541572fd0ea82ab526d1)
(br 159
(k 7 11 0x404f723295aec464fd959f76320216a9534426596c753d0c68a363991632e027b8d11a3195dc4c8089295a889024f52b2120292942d15db4c29227ab988a2ccb2227d91d46596c7538cb8091d2331111d4953511d89c658ecb34dee26a8f0d14c91956a4c82a4a18f258c9a64666aa112a639259a9256985696ac78cc45766d)
(k 6 9 0x22e689a663c04466266998ef70485727bc4d16688fb09eb2d334363a9c28e2e284f56898e4f48d444b928e56142fd2327e90317142d18983aae5172029288bc95427ab45a6bb))))))
(br 104
(br 86
(k 7 9 0x4cd1b5a9152c7236392512569c748ead53a46445e2644e3afd11a8e84599d1782b4d771f08a9138ec64fd097c9652495138eb4d76a108d4152e12f05455a61324be2ad33f44eca5a472f69c14ab8b97e92327a1d5735b69c744ba357693)
(br 126
(br 93
(k 7 11 0x4aa24998638d9a634d1bac96a691a62862646469224c247d731d1638da2623da634eb25a8b54486992644c44b4cd2955cc144988ec7c26b1b34e43312a269973074a89992d3d7aa648f9ea12a674984d5427aa0e362368923e8da5c545414a90f07998254ce9314d33a8411305aea2f1f8991d142112957ac6d1345c4c88b5c8894bc7da68d)
(k 7 10 0x11a5aa24a721e9d047d1ab94b8992cd3a1168ba0b1f5a844c7c5a91a4ca9d8f130f55a8b92fcb50811a56b058f8b33d45660a7aad54e09f7aa64b511f4691f27af54cacd3b1b01ed2ac72e423573058f88aa5420a6746ae5264748d1358f91f7aa653ad3))
(br 76
(k 7 9 0x932468dc7cbb0936391f5db4c8f91f6998e31c246c7a89a71f0daa15da34224a74690f13d8e93546c6d3a0d70124a46d2590a75a62369d5f83e8558ec6c9d13313d91c6e3aa913d416464ce0e20a4a93b358da349193312ab3a360e11b678db4d76f5)
(k 7 10 0xbb2569824e472534d1abb0a9236d3246698d38da3576f5046d1abb7aad417e7134d024549d26abb09d9a91b1f5a85dcd4a90bb38a74d309d5a98e1a69a8d331e52951a648d1b9ad2d768d7a863976952d42ecb94ab4c34e3e11f8dad4d3808a8c8d1334c919a68f5da360b07))))
(br 90
(br 93
(br 122
(k 6 9 0x1337ec8446d12236899586911d8da6494a671708d4487328d332b7ea547e91a99b1c12aa32663a23ca311247cad1aa9)
(br 136
(k 7 10 0x3895b25464464fd89895834a2626fd90a2c8e93f49515af9258b883c945c90746cf66a455130691ed132b7ea54234fd8c87ec4d123f52a3f51956b1c83831e5e51a270792846e2a2346983a5489a5628e0eb9146899e90722632a9)
(k 7 11 0x12512a54a8c8b98e0bf2554c1c2a4fa2428b31d122a57222444e632b22e63c1d2afd09acbd1b41d1a2e50513151ca499c75fa18c26517334644c92b348992666945bf6424950710799a26464ad2250241d2afd8b93524a4963aa312a9923a4662a2e52983912fd548952350511241d2a992b489bf58f1f)))
(br 101
(k 7 10 0xd233a741a4e6a709544aa44385f4e91d2326953acc2ce0212b9499c46acd3a11b2b11294a2a7320a27b431a52ab353c3c4e87708d8fa2552a30a395a6a146a091a28d138ea25520b73f0779ac6c274535128d3b90f2b59bdc4c9364fd0923b0111d21d13a8a131f448890c2b32321531d44c4dee3dc7ba447ba243f4d2112fd4086746a554ec7)
(k 7 12 0x21ced111468dc7c116694148d20b3b095485f7118a8b31671b1218987ecd47e8fd9ac16368b0c622dfa54a8e3e8911a2ce0a0db131fb2127c44e660da9aa3636b388a9c4148da0b1f9592188bdc27644e3f25092c8d368cab48cc45ee15a7ea1c46a3a266fb889fa951118e91f7ec4cf744913226fd3d47d9434644fd12fd89c454ec7)))
(br 130
(k 7 12 0xa32ed2127cb3254236635191b25e4f4f7235dcd424453cfcf743d668b91f29d019a88b5da34519132cc4592aa38f889a2d2612b46d1ab35388993d18489958894562e955dbf41155a2445dbf51a90842a4444a028a9eea322a5dbf41dc7b2263e8092515b073a8a332d0749444bf4d222c44aed33214a8489fa8d3dc3f52a46a2566d3)
(k 7 12 0xbb4d4698d3a0a6a991664494e7b8a95dc448b9665493e3485d86d69c5d3546c544693522e90a6a6351846a557622b172cda654c7434c8b88890a6a851a6954c859a5cd3468d32271d1a68d8a84b95259a1445a3469a5444e3a34d1b154982baa4c4d1ab35389aa3422d178aaa43da5e22e45aa30722f152251a2251588889c844563f17262a592d44aa32b8ea5576fd)))))))))
(br 130
(br 91
(br 129
(br 143
(br 145
(br 101
(k 5 7 0x2b456c944e879928a59fd5784b142752a8487f4cae484932586b22bcaca750913a84d5ca2b5)
(br 146
(br 93
(k 5 7 0x994dc2c6524753284cfd3d0792844d95a813451a4256349)
(br 77
(k 6 11 0x1224c89f234f2cd304109289329525284a35822644cc749f0793892968a359a932122448166a749488d3c87b27c96a344894b5251a4e94612c519a948cd19b493c91d335324fc66d2612b1)
(k 7 12 0x8d1825ca74c514a4689eae53ab313a488796692960894a128d688d15ca4c668da60946334b959ac41a2930c52b502688b34b56e52146c51a648946d13c8d11a33f1826295a24da34b8489523459a753d2b449b45727b)))
(k 4 6 0x4a426d025b51d4a91d68cc535)))
(br 181
(br 96
(br 69
(k 6 12 0x264a529c5b14b2752a0e28d2958a5c9123146299a895786693b415fa8c629721269529c898e8b9868b94ec3c4f5296294e5051d44ad49897e9e929629a24751229cc50e69d22572fd)
(br 93
(k 6 8 0x9eb148793d21d0637a24265421ed4e29d126d146235422648953b44a1879a083cd05260db0f16d0e17d0f3d83d68309282328a37aa650695)
(k 7 10 0x12a68a3429e7a7a85092a5ca354168a4c4e8955894eb31624e8a72d8bf21c830d146895346825896d471b084a3512368449ea674a86716caf68829cb14a93a5b0894a8b94ebf5662e45aa54539726513a4abd44aa240be954988d212956295f2630f44b45467b)))
(br 89
(k 6 9 0x45a367ea2445931a58a74f4b69d15f2fd12d12522e54e28c938f546a44b932d3a46ccb4491b32d62cd)
(br 82
(k 5 8 0x314b92241ed12d10993f51216d5a2b4da4aaec6290d569a25c8968f5a0a3b433f5128b)
(br 68
(k 7 11 0x1411d45c96a25a98a8da27b12d7a8124995aa0d0f9f87b1bc5aa0e360b5344f62d4d146cc5fabb0f62e4cd2d6824a54119a5ccb45a9731d23b3fa184e9727b08a4ec75fa8b19a5a90f4e8c513246b3443d4b28ad662cb)
(k 7 12 0x2b45d922525594e92a1e51615a7aca56a25612c52e4578fd5ab4414ecd14e4cad51629ccd2c4b5142d11632521ead21e995d9b4408a36886896a8d3685f94ed1314b51a2fd458409a31d132314b53451a6d5d81e5fac5084a35424a8b52ed5a146797eb44568fd21e9d4a9a2b93d8c51733d05b1ce96212b52e4f64749936ab59731)))))
(br 139
(k 7 10 0x1a25cb34ad151a08992e45da266a8d12619a634d8ad5dac51d135629a2608578fe68a349fa74ad5c9ec628b358859ac59a56d3f4c4f2126c11629b27e52982bb4c8c12cc468a34ed6cad3448e87f4695b4e8a55697e8b5cc942e4894584498b3f4d8b917649912d11322757325468d12e45ccfe3a13f56da2790c53465a9aa2414b2d112c1149969639aa7e9dadae4f6fd)
(br 163
(br 141
(k 7 12 0x1628915ab925a2ae9f2c67ac10a52258a4a496a25822949ea357233431ae4b1162c1538b91127aac5335d060cf5323153d2b4f59485144ad46698227ac14a886ad4cd4483da7460cf44c8634b4bb94516895c84586322d1259b34459a6b956d044188d274cd598408da16360d7b3d9452b3d60c24aca529682ced33d4a52d468519ec632ec3368693a2682d1)
(k 7 11 0xa79ea4c56cd1519a61a293399ecbb16a1fc6f34da249c56a825a9a2ae9fd162d42d5ea992b466a3ad114156932a50b1ae8f5a08a3849a2c15dd0c116a55c84fa5582126c1046a2d26b927a4f516c5ae8629128b0f6bb5a8c123a8918244aec3c85192a514488d5c9eda2fd0abd055a3356618c6299b5d13a45831d0d9b4123a116318f73128ad512cb))
(br 96
(br 61
(k 6 10 0x3f40df1d3d5125cd0450d12b5172475592e67a1fab9968a52b71d94b4452c68d6e5256d4b12b3d34573251764b41465aa570aabcf44a91a6293a58c969709)
(k 7 10 0x162b3046b142551a892c6ae212948f2b192a6c4a90f3f5725049ebf5122346562a2c8483b8f2952ae89a0aec2146d1728d849fa10b6d474849728d0b2b1928d113d849092664a68a6c929294f51d68aeeae4d53d163436985c88d689595b51d4aa8d0f252b4887ad28b5cc94688d125576494954dd5e8293))
(k 7 12 0x22cc53345a46693a56ae4c545d0cfd0fd11dbcd0cf645ad4468f53da1a6687b8e8a4cb5fad1044a2c45ae6820d33da25a23456a314b57e8d12d42ed5a4d9e4505769914645ae64aa5052a24a19fa4f64a9d458296892e51665d04292b12c8f25cc959a1e48b1163d87b7ea25a2b3))))))
(br 98
(br 88
(k 6 10 0x1b4a30f2c10af28e924b53989c5c919239fa721ea7b1b4c19489b32d12b50c17ac24468f221a2ca6d224a90910f4fd36cd2124da8cda0f34d06d669095acfcf628d4a11a368f2932123ca6d8325)
(br 79
(k 7 10 0x3d68f1b2531318222d72a717e44e524a50d44cb2b5045936919fa466082358291cf5732522609192a6e7e44d1ba389ba6c4dcfecb91c2422cfe495fa26289518519173144e8e244518a345a3688a241951651ae6b717)
(br 70
(br 135
(k 5 9 0x48c529833913b45e6226ccb91891304a59c9e45ae6226da24c62e89116b91a25ac9348e4b29)
(br 159
(k 6 10 0x24a849a27b15e9b10928aec528fe57a2c164b95385b1c466964b99289522c4d9b6120cd92965a36914e68a12344a74d92524692a52d15dd5c388b2368af6082b4f69122576252d1212c122536b5)
(k 7 10 0x11b24a84c9c68a13370b992a63171362126d4e884a2e92a6d824256924a1e5a3575d84da25095aa3c6889d09b92b04b626d6a3d5095d8cb18252a2c304a5928a589aecde1e465a245d8b945a9492a13233fd7c4dcb99294708ba3b044ac8e120f225512bb22c22e62911824aa8e2e1eca3b0493889a62cba394394a256aaf)))
(br 61
(br 159
(k 7 10 0x1172725ca532527a274a3092b284a52d1252b59394a4b9929234952968a135714a539a22bd06294848ad2964abb2dda445cd18989c9e52927ab992bf44248947859224fe578812743f85127a44256122053a5f5d8ad93c9babd36b5)
(br 87
(k 6 9 0x8b205170f2388ca45d124951727ab5408a33f491cf492ca5a3370de4c62e24481102895a83796a8b848898cd174fd98a2529425a347)
(k 7 12 0x4a42d521adc5c37a1229cb54264e196a7112b53466e484b58bd940f25cc94d12d6764c68e8b9171252d4d19da2f373fdbc2c28b2d4d1425579b85c8ad26cf32545cd10cd44ad509b28d11eb1716a92889564f58b92d68d3492a132311668a94fe2ec910815da84849125da7419eb69b0f244a94df5f)))
(k 7 10 0x92a44f2bb32c4089d3c822e1e794243445fc95094dcfd226d07927e915d996136811764da44da43d3f2d5093446588113f2ca12914dc94a32313a1164d93c3ca9d2a22c9b40b045190929a7eb453609d98ad5962131112681286499751689)))))
(br 93
(br 104
(br 70
(k 6 9 0x60c9513094964a3a6f093d856e6f1729a25b4d89d7d127f23646e6e3048496b312262e5355724b5f91a3c949120da995a5292c836d45294d8449fc91112b584cfc60a460f27b132c122523a8a530f)
(k 7 10 0x12913f92a64b509992a5425292da4a327a3aa523ca55825a4a31fa952d44fe5a5a915134112a12536cfcc194a124fc3061ea327e9186d56cf5322d44fe2698a55131d1464887ea24a31299f847a7e5d84a856a4f460ca47ea2447abe4b51d9fc252a12347a7a7924a899439b8b32914d9b8b59fc255a7b))
(br 96
(k 7 11 0x1122c51d4252b3d046c5c99368810a340935204f6cd109408da8d4485b55c9ca468f2bc538fd4c91d8bc3d2b3114a4693948caf09936cfc4a4f24cc3d2b250953c8950952748d98995320a736cfd0f44c3427612449162125b28c4cc3d2a06f8ea64daf5)
(br 102
(k 7 11 0x539e499091a061223c529fc6d3c8811b53222e812c453a2e7921a476629907b98c268e24616a81164589b67f2503b9eca3a7e3bc75033194ab406d9fc9652588469b532f525a526522051d14745cee3f4184dead409ec5a8b545d094089936a36620de5a88dcfd167b234a4ab6b17aa1a89)
(k 7 12 0x14745c4c436c8e6e4c62e4c523aba744c523a3c248d91b86a628b8ad1ea4248d56cc4a50f5424fe4c64294a2e899bdbc224ad94a4a094d5e469d425eb5f13b45d43448afabb2311256ca53b0f21a989254748d859264892c49b919467a13d26d420be5d1843d9646d56c94162771ecb223a5f112770a2a19ed2a2871d36bd6533f))))
(br 88
(k 7 13 0x4e54532e4e8eae46091b32d3211256b34c153865964895ac3444949425666088926452512b565bd443d5a32c6099a9b0da46d3b4eafca490f13649cfcdaad9291b1322ce12204995ad0c48cb366c95eb2909d5ae4a4fd1227e32e1f25918538fe8d09f94e4a43d329d598b6834d32539b453c3c5ad4e5b8e85b84a54538a34c85b49ca3c6e12f56088912948d5f4a91256d7e9b031bd4514485191b2d6b3d)
(br 148
(br 104
(k 6 10 0x46c2b6a5c3e4b2324e16a8b9fa1f6b19a26d1a15a66d046695a7b1324c53f3052a56c74608fe8da1857c8c8e84db049146cfe4a93)
(br 96
(k 7 10 0x9d2d63a8494229c8b23b4b13f094acf416b3b5ac5ad6d122d4b5c252a22c36a34a10fd45a12954989b1fa91d2c2261f6b53cc421e9b116bf3894226d4e2fc8d2848ea123b97e4753b21f234da552725)
(k 7 10 0x26c49d0f9888d1ee46cb0f52b502918ad21f3d50d12a71092e932265967e8cb24c599b5491093d8b529e3a7e88165cc4878fe5384fe3a4f9093da0527255685055a92a745a94e24c6d1664a9109f0b5a19ed5a890da4964650d1b44a65eacd)))
(k 7 10 0x5a8b560a3c1ec5c96a8d8da3b3f12746d1d4489f9128b1320f25b46acd7229b1d1ec9fc6da224e8b1eb1b2374108f9f9ec458f62dc743d8fd45a369f60d1c6582db053e3442db04b59f82d2c1bfd2c5c83c9727b60d6e1f23))))))
(br 137
(br 104
(br 93
(br 87
(k 6 9 0x99087974fd5087548b140f25f0f2425293d975225453d4cab42647925a154912e9fa89a085d2643bc7c48c265e2642e9327ea263a95)
(br 80
(k 6 9 0x56ab21b53284cfc3ba2e4267e7b0de8fa1e9fc742b489a4a5216a5d2b6124ccbc264da425824bd3fb386d2127f12284cbc3692284cfe9a8d)
(k 7 12 0x4891aa71224fd16ad08d45a2e1828d1ee12950ba7e982891824684699c7f8b91d2367e9911205144ad546244848f205da0d84fd44aad2a0f221e5acbe12950f646a455a772963148ea4a7ea543dab4449828d11b63247578f85f094ab4992fd5e5e2549111d4aa644f53284ab67e93)))
(br 105
(br 83
(k 5 9 0x55c5c63122469167114a46acc97859c7c3f682264b948d1b3f25a4b6372f3591685)
(k 7 12 0x978f64f88b3d282288b94ccb44f90a22c389667b2688586a94528ae14a51a2e5e4fb341fd663ba345991a4294996a62fd15a2925789f8fa5aa31b48fbf48e8f627696c6d3e7f4a88eae42bc8507b269fe5a8952c544490a2253e2369f4881fd32850aba18b38dc7d1a146431ac7f23aaf07b27c6b1fe5a8524628c7f469578ec7d2b01))
(br 81
(br 98
(k 6 9 0x294910913d8f2950c145a34146123c8bf2af2f27d12489172129f46a4c424f645d1aa10e23c88b45c3d8ba1eca29f44a12af)
(br 83
(k 5 7 0x8b286372f07bab85a9ec8da58b318e371f12a5a91a1728b429430f)
(br 73
(k 6 8 0x24e1ed1d1fa9fa587b1828ac742ea7eae9513260845995122e6022648919652cd212212c14062e2253e8d)
(br 128
(k 6 9 0x25a8ea5455d0f9d88793e97a2692a50b94752a47444c354a2259a2cd1b1f0144f6895a92d4752a0e2a6a249952abc47c86c3c9f14b2f458f621e7b46cfe47d0f2345ccbcd685)
(k 7 12 0x23b792042ae3a9923ab508132b348e83dde65aa523423655a965a4699a245fb490f697852d06370d2971715e4096a4b496c7c4b51f2eabd4a3f52d12a5295c43c7ec7d2a4b54a7b0fd4a92d52a7e921fa40828bf53e475092ea544751284ad4969729492da4a94ff15)))))
(k 7 12 0x3fa348d93e1163fa9602224912368fa154e49b34498e608939c7d6a2cc44ad4449dc934588ea54a5071174fd23b0127e8b9167ec7d2a12230c044767e8b9171f52a2423aab924fd4aa4c3f52a52887974fd44b155eab))))
(br 134
(br 98
(k 6 10 0x48964b922546164895dc442253e4f489458895589112a4f516791118ba2576af044aeca5a8e2e538a6d2d3f0f26d3049392f25f4187a2516932725889518c98a2cf222d72cb)
(br 90
(k 7 10 0xc12c4b2404b14c83bac455cee51d5757c048b8c64bd171f44a8c80962247014cb2c0eeb14a858b2c4e922589dcb225465ab53204a99e7e45a2f1113f919891465e43c672a31740676146492b63e2c28f9633f889dd12bb)
(br 92
(k 7 10 0x28c598b34c859a154f3d236579a628caf34e2e32caf0ad9dcb342a8d3224d4e21f3b24caf32c939a64bd462be65d061e8545c04495a628d3224ad38b8a34f8a3091699bc51a64ee1331b1a64c94f3d5989d2cc4693d2fd3ac1294524288ce31d063649d3f88a25171f)
(k 7 10 0x12abb8b9014592d4454f391a63d8a32549d5d91f2bd1123e9d4589d53a2447d168d845c7e1e23b1f23b0120258a3432a3a9d29546294505172351222caf32a557699162176910772f9829d292b12c85888b80994528b32953a45d62770b35888b5d91153ab4f223ed309d3baec6992f5dc5c518a38d976a712746d2f809412372f8fa2d120ee5f845aad5a44c7c5455a44aed32cd))))
(br 139
(br 93
(br 74
(k 6 9 0xb112fa4a250907b83a844fec292c442655a264ad4bcfd163a4c45131f1fa4b6222973983b1457879424ee1a72f0b3412c60e44498c7c418fe7eabd12c1)
(k 7 11 0xb511ac1052c059a1dd115aa241b4f24c9494485926488a3e895aab416479568af44512c5107669495082851f9893980ad457a3e80b351229739222596728962884d8d4b27284a96af24a4956d2ca1258cfc9fd6c4995e475319d88d2c52fa49250da5acbcb188d4449696525254c6c61631116b259fc7d5a81))
(br 105
(k 7 11 0x3b95e7b098a6509163495688b4484ca62952258218298a7e9d0a52b49d3d88a89162276654e9113f512b30d6458f658884a5b2f3f512955cc7c22d3a4e48d4752a23a9547d8227f49116b92768905fd250a57ce59b01)
(k 6 9 0x2ac60972304cd2d527808b9224b562a2c33602224fd62abc2bd275c8b9224334b19292524a65225734b8f8ab19b3919b278088b0ab449095fc9c8f88941c83a555e29a8941c4e4ca934fd2d8aa3)))
(br 164
(k 7 10 0x29c25ab1454fe29e7e16295294538a73fa363ed303fb4ebe14e459fcfd9f89b8df1b24ad31a6a307792bf63e45491925afc7e1e9d11f698a0a761e0ada0a748911256ac6121725055a24d4144c7c8d9419fc051657c8dc7c8dcfcafc3d4ecd)
(k 6 9 0x254b126442a9c87a3646c8fc3cd34c87b5389347d3b45a7487a360d71f69a1227a44a548f9429d5388aa024451241c892fd26951012e6769d45b0417341808b923e8953a12cd)))))
(br 131
(br 105
(br 104
(k 7 15 0xa18950eead48eb6254ad15a9912a0c27b5691ab9a5856d492e54a469ec4a91aab48c2950da089508b1734196a94f61b4a31fd1b4b25a7ac6d131f096a247eae52a14115e42a8e5a89528b91729356c5428289282b92652a10aa32459a1571f26a96c8c489471b46c044684fcbe891e4af4a8fd15f2f3340db3f7aa353227f294b5491024a9223c932af129488794a879469254cc7d5abb)
(br 92
(k 7 10 0xdf1f11f909012c64a2c5321ec4b637152370112350d571f8ba541fe2a4fe3e4450119a5693a52c7e420ff2d24ccb14a3893a978cb24e421bc469fe2f1fa5a2c37a021bd3a1bd6246ccb2824b54b46d1b15196b13f8918a5a5a427e9bc174a59168d4a8a5a2d4a7f29645c6f3d81bcf74b91a744cac63eb3)
(k 6 9 0x2643f962951259fa3e7aa742ed1f4aa031708b4491b588a5255770d17632d128091f4044a4794e9632559845c7e1a22429512bb11f4491147c8d9767756ac42251a58c062ecd)))
(br 141
(br 89
(k 6 9 0x34446ae4295a2172c1334234cd5cb463e890a5235a212d68a35822348b9a28966c047a865a4b2922e3dc059a115379fc4c96b21a908a0934b67b37c7d729d1461ecc1334de28d32b1)
(br 81
(k 7 10 0x893d45ab14a3a3eb91724c88093ab917e8f94357b151613ecd3d56b2118a13ecd0c64fae466972b14c822d12a55ac3413ab98a8b915e4693ecd80844afc4592aaf1729f6282e69e7f102af0832e69e9f58c5c47d4f9d8ac9732d4d49699b29bb8b903f97426a265a86a96821fd0f47d1a4542d99a46c0444b153ed1)
(k 7 10 0x22d1a282894aae445e02cd19a45d5e5a916c518a4a4895a94157b44334b5418485624fabcb591b2c41a462d523868509eb3f156418b11dc9591abe2e1ea578ee911ea951eaaca845a55e244ef410f541a35a2bb)))
(k 7 12 0x24ea31a30f0c5868b93162e31466c048098a7b68abc45c993463e202d19384a59a5ca74932c4990d6d187acc2244aa661a1024ab14b528a5a879304fe20c772555e52e3e8d11e25a7f8f89557ac62e52d1f0a127cbc4899a568892665eaf15a4a942545324690d2b48d3bc3da2bb0bb21e938690f3356604eb35670f099868994fabc1330d5aaee46cb)))
(br 101
(k 6 9 0x4c49dc552313222b434486d13b7aa6289629728b08b3da470d09d9fa8d45a124c893112a70f2848890f28d53a759ab3)
(br 141
(br 89
(k 7 9 0xd128246b04cd0cd11a4c8991be82b98fa7423a2357268cf646a723e13da0a76762549d235822941ac7f9da35a2282448d71711a44b44a766c044f51f4e8954050d0a72650a4ebd5821eb011471f29d9ab1)
(k 7 10 0x224336022958a831a214f018bd0c5398a2e4cd15ed180c8c0eeb52661a0ef013d5a2404d115b7a8f580c5e862b717434435213b93d7ab4646bb1722958a2e44bd4ac5458b514a47d01608c156d6a770892957247d016094162a2e1a3d47a844bd6b6c508d2c646335124bc8d2c54a12b3960c062e3d44a58aa51ea8f93b869018bb0446c8da2a3))
(br 89
(k 7 11 0xa490126676264358b7258fa742948d4488d53b4480899588b124b1d4352a1263fc9492cd51720249c34d146816e03171730d4a421a7aa4b4b3f8b9424b73f4eb045393a449493449d2251a17325425624965224c44a72f51eb2529ca1b4602cd)
(k 7 11 0x4043151b17202202775c8892e58b0d1ea1cc678f846c7d9a3154621a66c04c518a475131f57b445a90113a56a54929ea334c13d602405253d52a8d1ea80ac62e16a810f55aac4c10773794e7903bd6e2e8915e15e499eac14aa661a4748f9ea8d19a568cd212ad3d91a47c894247aa3e9fa663b431215095e86a032f25250e124c8948f24ca131f438997ac95a2bb)))))))
(br 85
(br 137
(br 98
(br 104
(br 86
(k 6 10 0x2469f07e94687335593c8a4a7f3b13e46c5cb71f08b21c8d6388d51976a108b1472f9493f17651cbe1293)
(k 7 11 0xd32ec44abd692d431e5a25a63ca489578af14a46b1d267112a1e42ba5e6d1ed421f50944891c7c84a1e8fa844265e934695924c4b60f1715e4fc8c1272f2fcda3d85f95f4d44cacd215e4a52f63a3e6915e8fa254aa316a12aa33688151c6f3d837a3e6d0f6b5ac87b23f591462bccd3da84f21473109345a922bcf652d1f519a512fd))
(br 99
(k 7 11 0xa597a0433942272a13694a69029ce45d3692e529e44687d5886d50852c3ca3abc4b8fab1286565fa8c3c942408794686924a79424da11a794b869cbd0f1a643cf29795b2c3e89313e49b2d022052945c8b5084ee1e57a8c92b2cf212a5711a27d026b2820f2579f46f22eba8ba4ce30706d3e9094692919a52c44cb4086745c369398ba2c36c254208d2dc7ca10a3ab3411748d4bb2cf2ad)
(br 139
(k 7 11 0x44456a0e23d12bb081254b983abc2bd0217e7b272a50bb2bcd39cc1cd22bc8fb4cf241d7247c8faec27c6f34a224463ed323eaf44bf4509124795e2be8e2fc44abd2625e7ea22898f857c1c57a244264ebf4a81f46d88ac48f95e15f399192729b6f88a253ea3)
(br 134
(k 6 9 0x22d25196b90bf45a24538bf92d5c4452b2b54e2fe4a6d0935684e9b49765c3c5f92f0b3471131f45a8c2059632c7b3487b5c912b5)
(k 7 12 0x247252d48790fa090f15f699296b071094b484abcbbab8da5ac444bda65a95e29c9387b2c5f891a8eafa590f2fcb2222bf43c0fb2324ebb2f84a8c25c1a57232d12af28297b4cdefd036b4c97888976594757836b4c32e1297212afab8891a69c8a3d0512817e84468f41494ada8f0951828d621b6131107b3e9093888135abd6a9f)))))
(br 104
(br 126
(k 7 11 0x2658e6d1325687d27e8d5ca5c48acc2622bc8bbca6451afd2a262815aa2451c22d031f0de28e8eaf5a8bf2bcc72b5271514225ec74982b4f225cb34cb1c5699ab911245d5934ad63ea711525c7b8f87ba391f23eb5ac84a9ec4b92a6923e8d5c82f92ec712e6f47d3225e54d178fa048fa5e8ba4c579494f5318fd1d12bb)
(br 105
(k 6 7 0xa34cc7c5c99a19aaf83c0431e3e18e294b71f56a9c5789fa2f1f0b966abd3216d2f08d4bec62448d2dc7d5abb)
(br 147
(k 6 9 0x254a596c04638a557a4c8f895204a5578b92d51f44871334348e2a523526a30cd978c75385198f2d14aaf8091b4344961a29d9b538fa6427e7116e3e22a8fae526ad)
(k 7 10 0x8d95a970892b63eb512f5192f2b54ec71252a70f18e8bcbd461648fc244bd0f919e55a0978fd1c87a5f234caec809760999f8a384aee5e2b291aee1e175252ec4b8975d9669912325d765aab63e16a14abf5195e14a5c96aa38fa246695aa712e578bf51a4ce343))))
(br 102
(br 128
(k 5 8 0x45c8389f9392ed5f078ba3441c388f2cb6393986a2f2711b32e1a8ba0ed3)
(k 7 12 0x25d5ad34a42be4e13ead69856d0cfd06d2955ad38f883a84b9041ea33950972fd11f56b4d771715a9492724493c3d3a5390f10f5097216c9756c9c4fc426928bc7d5ad358acc65a0e2844c8a16587156a9c32e8e41d424fd1756ac64e2629928456a9c20e98a8532bb7eb1c5c8ad9c8294974c973538f8458ee5c88b9e4b956c7da70d))
(br 92
(k 7 11 0x28c2263e80abc5695e4aaec226362d67e2361eb31018b8b559851d632b45d2a2d4ad1254b966b113228c8d9c8b58d8b565c049e99688a4b1f86c9c2562a15e890f64494a12d44c7d2abb8b85249744c7d66fd2022947ea263e4051f202444a38fa2e1a246a3ac49f95e2965ebb0a522cad4963f0d162808ad244a33f63f174a8244a79e91132cfd44c7d66d3)
(k 7 11 0xa325caf44c7c878b38fc3423cee2b4998fa2215b1f12a868995690d44c462ebb15a4c856a6576264cb41d62c721e27f4924b1147e2f4320e4c909569014ac5388fc053248d630d65c9c225666384a9131731d76fd)))))
(br 123
(br 105
(br 92
(k 7 10 0x49424a5d1bd2ecb23f071121f4910d2a34b84cc7d4b2f0891d55a41c95cbc56c7d4a41c58c955315b2f25e92ced234ac840de1bd17078f8569464494b4f1971f9d87d06f4b88f9854b2512e24d11449112b48528d4a8b97c3413245a470732e3eb3)
(k 7 10 0x10723e34a8c928b184b2c4955a4ad469f097a9d253687923e97a2d470d0ad2c96247c97bd4cb15a929973b48cf21c47d32d132120e6595a1a492a727d4256227f2b1ea41d972f48c8394a496471f3cb1c0db25568910919cac441d62489a44ecb62b4b136911489e61a15a9f22254e0e65c7d66cd))
(br 98
(br 145
(k 6 10 0x7b02bcc67d24b2d95a3c2132d0d27d95a8c19a591a4b99284bab612139496570951869146b95aa7c8f83c96a71838a70589f693250da50c249294e795687908d2565656c2546c7)
(k 7 11 0x15318e1721f5253497492a952aa30b53194613a1f55e730fa8491a2e5091f4ba19c7d34a8e562bc9728c564d25cad4a98b551cae1a54c43a8c16b31455061f5473b63b2c4ac9f3e852c844494b0d41832c9f36a1f2b09f538ad87c348393e25d4e0f222622529ecad45c8431ad6a629444ad452883d047b0a5a08d32b3e8b95aa5451cd2528b92243ca96420d2892961a8b0fa0fb414485a975115ca7d471b))
(br 102
(k 7 10 0xb51326d0939888383b1c7a81c506a5135a9c1e1b1b07d24c1c636838b531d97539a89393cac4964e839961225ac9c4ad4e21e71868a77acd45a97f478dacc949622144cabc92a8449562f59a8a4a1f2524a7ac448793e5256b070e25a85acfe4aad59838a5612f38a65372508d26c4c9c64b070619289fa4ab58f23)
(k 7 11 0x1124cc342661a28c8fa65114acd44944dc05112524c8338fa83469292653707136ad91b1c112639d8a3958ac9a480a661a26d350da83d4d8e43d66cb1465a8a38af2d596632352a4ed239084ba448894aa329aaca2252ad4cb8685aa7d66b9))))
(br 131
(br 105
(br 104
(br 98
(k 6 7 0x23c7111f2fa3436a54468fd4a9e43892d4a8929648f98e71468529c55b292a69f92d12f51bd6b628cfd4a8a51294b55f6d3d4e289)
(k 7 11 0x14a264fd234a58fae45287e9a436a469945447e47294a84ccb4fd12e51a9417ce28d0c2b28eaad0a35287556c55729312d246c74a88fae51a66c044788f2448f91e8d5c896cbc5f0b92ea3c8fa5efd4a81f5724bd2f1f1267aa3c4b5213f52a66abd320ba91a3d2f22e9192e3b9232fc7d5abb))
(br 98
(k 7 12 0x564e31f1fb410f22bccb5cc945c96d112fda08ada3e7ea8e97ae64a4fc14a790be892e63f531261e4897a8935ccbd17212421e44aae64a47cada3e28d272f45c34a591f2c408ba0d663e79a992591b1c9fa224fcfd28d264b511378fd0ee4a8de4c4be791fa51ae63e3f43f52a7910228c714ace428d2a890a34aae55f17)
(k 7 14 0x45d024589159c7c27567011164c891264fa4951756aec0bf1fa4a0247e1a15b1749452e4a10a2155b4932e9e6f59ac422ea38f91705f97a4d0111147aec378892f9538683aab444a96431f458a33f49596c52aca264ad3ac8414b411a5164c9218ba24a09414988724e2f1525a24c8d8bc042e91f4592f92857c8532132af8baec15a42c5e8a215224389923e2f8dead90ac52a095294df1f0cd8fac566b9)))
(br 145
(br 98
(k 7 10 0xa30af4fc84518abca55e27caf15f0f95a1b2510d14357cad2a2364d64f294fad45d94709551d2d5f1716247d4fab8f69692924d5e47c9cc95173cb1c5d92d5192d6395e1ec5d2544b95e7144831e9e0e32d8f95f593c90f4b48791e15a9728d3f1b09dd752d38abe52d1)
(br 104
(k 6 9 0x2358e55c9743caf44c7c5c95e6392d6684ab1ccd15eb538896c9c4fc6c92a6b0f46c043d9518787b57a5e2a32f1572643399b439683b90f57a8c7c8d9252b499a8c3d1abb)
(k 7 13 0x9aa8c4aabc59c3c4864e46c04938af46ac422e8d4aaec45d0f8f93e21f1f5991721eb331e024342bd3549d3e5987d4058f4f057a6d3e43d6623e8d63c945191f5798f1758847a34508a146b1d76cd1291675149d3a13ef510f2bd2acb11f46b1d6208f8d95f1727c87accc78090d45ca8b1d76b5)))
(br 141
(br 98
(br 81
(k 7 11 0x1594b5734714a0af45d0525a3a542e68e22447ae53f3505d4591f4a66a23e57a2d4a12b4313e2bd1759a3c8456445a96a65668f0d0ad94a824a54a22466ca66a4051f13f292b21f48d94cd49485747d12a59d8a0a255919a4694b2915e479a68ed109adbd1e1a4b6a257e4f8449ad5f17)
(k 7 11 0x141063a38a094190d1d165aa5412abb25caf318a0941aca5cbf23ca0abe8ed107eaed5f1707111f90c04b9458af12f0168827dfa8b04f9c521252acb463e971a2879290fa4aae42e8fa799089523ed12e5faaf31881404b6afc6595e3d4af2e53e7d10f7a87eabe8e505591fa2045097643291fab98fa2c1f51223f3551d7205f5799627deb2940ad4448cd1faafac8b69eab5334ad94b44e753))
(br 104
(k 6 9 0x28d4a5a9c42bd6afd0b5388711329728d1a4edfb1f16a19b53938b325292ad51b0105d4a8912e4996693b0aca545788f34ae6877722a5a93251d3b44d05fa2774343c419467aa3d1abb)
(k 7 12 0xfda3a8c58a3e80a1b5311f4e9010df293f512b323e28d439d9177aaec45848a2e929289f4c89f24ab3948579467d1324dc3451e4ab345d62434a1c5d76127929394a56ab324a28c5dd0e731780b3445d413f68e22e5a9a5419a8a3132950fd0fb35a9921a1a2c9f05516d6ab38f88d809470c60b331c7d9a2cd1b3558917117a191f12aaf31cd4458af8bbf576b9)))
(br 101
(k 6 8 0x7eabc5c9322764aa30b9518a35890f2d4a362c3413ab525e1eb312716b355889362b1c3f546578b313551e4ab166858abc3f54659a756a0c78f95e7312f1bd8e9313e878af27e4a5aa8d8b2b)
(k 7 13 0x94b1cb90716890f1534bc7d728919a9d19a63ac42bd2d4a84c89996a55a21732f2c59a28c15b1f6890f28c265593d63ed14a821c922da1e5aa5425c678fb457343468a112a25546b512a4991a5192d2bd1f4c851a548d44b44579434588923457974175126924da2b97e8d11a2a30ba3988f49868cb49d51a541e54725047d0d1624ca34aae58abb)))))
(br 145
(br 98
(k 7 11 0x2bc972567aaec5262e1e4b992c341272b5792b5d8b14ba54526027a85da84af92b445c8d25891722e5a8349e4fa47d2984cad2a2bc3e87d929e5096388d1a44c612a4cbc4686b34c95a2a308d5d8938690945ca4a3e7d6384963f094a5a2ad0a30faaf25e9d958691e4b9868589f53916a9c9a45192e57ca5092024acfa4992f2c48d539e58ecb)
(k 7 12 0x539434e93d08651d0d632b0d2405330d13a53acc4c8959ea951124cc351abb12a405322ed5a11ab165b1c469362c458ab446b2d664452524b356389b4c4509664dc9493ab65231d4f08d59bd45991e31d969b80b3447d012ed1a12e2256a2b4995da352a22a7111f3992e8d59ae41eab52be025387ac95761728919a5a92a46d2546aed4618e57c044bd8e66a9c24b29668a13d51abb4c8286a24baed5ad1))
(br 101
(k 7 10 0x4544556b3b13197b148a8a72c44ea5e58c556a25c930973ea8c50ce64987d425472f62cac1314cc056a5c9624ec9da5d8b0d01b61293628994a4b114649b1676c711a20294a4cb12759a26480a247ea756ab3)
(br 141
(br 89
(k 6 9 0xcd1fa808996884452e3f4d1a9c7d6a8911f4d48d66a7447d3566ac4344cd3794a8891a19a68c7cf59aa2ea7)
(k 7 13 0x9912aa32b4f51113d62e2661a9a946a1a342252afd2863d94a4d61acd11f50d1a47dfab910288840ab6a63d44acad0d0f5adc5c243114a9112b6f58b91786a8d1211151a5451c352e1418bd0c21abb25c56e7247d5ba4a528b56d4c56cc2172449852a2767ace50d0f5ada3e892e516a352b141c48d519fa5389b16a8d80851a6a45d3ba19ea8d23efd5d88125c4d546892865692921a8951a958ad1))
(k 7 9 0x536a6992b4a30992b6a6518d147d15a1a3428c9d4a99a286a9a2d7247d152bda2fd12fa1aa610268d0c4487952d4d5a31c953444aa949d1a22229544c2546c50b109d8f96343568b9334b1889532348f93a539edfab3)))))))
(br 139
(br 105
(br 131
(k 7 9 0x10d09ba2ab426ca30c73dabc63a4e72c5026d5b4940502495491bc37c7d0159b34254c65188ab1d2609531abca30deb38d895052c7c93a5b1c4b511334fe8faccf6132b30ad318f6124a1c847f49a5576b9)
(k 7 11 0x3044da86a79ec2cca556982bb1232949196699304295727b92c7c5c859a941fd8a9f3d9471724ac8c2cd73114c90d4044fa248891f9194ab904ee22894fb154627cbb1462ccde1667f2fcf616c92a227b4fd1c3d8b31ed771f56817e8708144a5e2048951a7e765b20227cbfa385290d2b6229f222b315a44a8e3e7b2020ef1f14abf12a7f3daed8313))
(br 93
(br 77
(k 6 10 0x149255150f58796a8aa02182b337856a030f31c6c8a8c12660208727c7c264c6af83c8c9184ca5582224c17a84cc963f03)
(br 70
(k 7 11 0x88a541ed1e770b24cc1c8391b808839474947c44ea31186a24479464cbd444e5683850c1e4a146b37a84e6470780b349289922447513518689913949a6a8980b044a9662be466390d1fc9143cc788824e0e9531d1e22487c8c3fc1c95a0ec722283a1e37acd32444c71dc9191f52c0c48a1e4aa4d5ab9)
(k 7 12 0x10d10d4aae45aa642256aa306d4ab0424aa3264fa1467d265ea5251220f49495421bd72cd0a5254da2067a90f31926a3264fa52450c9459bd4b9183016683b1832521247c9360c4c84a541952ab9568598b991c34519826d1467d1075cb366a2d4ad3d488a54868cd2b49583c8c7a89992c0c4356a22507668c14a85b1bc9305b88926c156c4ea27f)))
(br 129
(k 7 10 0xad3043dc9c1ec5b60bd4668f5608a3099598b9519ac2b5727b0a3246996688e99b6960a6e4b1f24a3d95a1ed8223c23723a4ab443e4a8fb053627d3909344626446b68905cd6e4a8fc8c9ca12c12425ca724e4929062d9dc8f9b446cb69fa4a9546c5)
(k 7 12 0x272814dc059a5c85cc8ca527d8a056a7c7ba8b3486a0256b044498263a346697227caf15ac12e4f615ecd2d93930603270b62255e41cc12732316d265245786d184b7395292788823c9f2dab44795e1d47d4fcad0763b1626a321e06f429fe3644446c1d8e09f91a23270c73526a93a954602d9fe4ead23e91893a7e26a321f1b668334f580c3c6383fc464f1321e93cac3d4fe87c6d82b3))))
(br 79
(br 105
(br 137
(k 7 13 0x8926448d3b16eae4ac5b97ab41254245ba3cac29889255333bab8990ad224a788cae5ec10c55250d9d884ab47d0fac595a8c4ca3e254ad3143054f0d97895a06c12924250a29b0981881c24b6ada3c6c929114c9254469224ac13160644525869ec0a760cbd0215b2f888cd0b322499167393ed74668b33ed046096725a384cd7495a1a63aaf25256a4c2646cb)
(br 123
(k 7 9 0x2b4a4a12c52764ee5e53c3448d830112f4255a5182b4c597a9c848852129397a55832b08695a24d372fa58c128c49cbe560fa314ee4fd49569ec4c85b56a5e51cac2026d1269560a6e462b43d93256b34668cd2c98a568994ab067725)
(k 7 11 0x14ead09e96d2353b04628424dac14ac6c6289d16e7a314ad183538dc7c608c153c342b5369d84b8795292931646ad0b61b4794db06ae183352949a8424db35608ad52d4c3e896d6e9f238d852c6d1f27e8fa6c62d6c948c5adceca7884cb4639f6b615a4ab063f233dc94938c18f87906d6098c598794a5831fa39294f43eb144c8fa2b4c5abc7d0d07d4b53d8fc9646cb)))
(br 129
(br 98
(k 7 11 0xb516a7d07d1b45592895ab66d84a4c4898e5aa3c849094998e4252ead0bf4a4a7424da5a8273572727b36c9455cdb0949b0420e228d87d5a939089adc441b512c12567a89c9f66f2384923246910da2e4c2a51f64aa315e147094486d51d824245391f84cb44855e1b5256386d519f646cb)
(br 77
(k 6 11 0x4c95a888794a48f06d9186d94a123cab41f66a3687d91a664a24a0db258fc8d96cd15a102ad254b621256cf44cc3424d5a265094ac94da0de9193b5fa556ac1)
(k 7 10 0x23c7b1ea86b051b07d92972a306d434f560886d1d1f66b2c568cd478f612b571ed828d856b048695b134944ba466694f4954ab95194728ec11eb23658b90b93dc947ab0460acc3d9822e42dbd68e252cd91b2cab27053d114954aa312552a4649ab57215a7b16628c7badc342e5463dcac2955a4ed66295235193b2a3233dc959a13566a24113a6b351259d1c434f553d09137a8a5b2566c8d967f)))
(br 137
(k 7 11 0x11b2cc296a315a59c6e1ac131c86883b3491982ad63b2c15a5cd1e56272c12e4b586860888b34c13f9ec1fea71b28d6624b470c1a9a46c724b0d65c9c888ad1f64a15e7d5a81947d24a6d4986d88cae1224e86b043ea1aaf0fa24d2384a8c608c1a085c8fb239292384b1d96c5)
(br 123
(k 6 10 0x1fc15a368fb47295239296ac503dc964e28d074d6a61fc6324e3366b538d88084ecd456a6e4ac10488fa9b9287b2929b84b3646b3)
(k 7 10 0x4d4568a55c9fc9aa4a5ab145c927929279186326c5286f609fe36b30c1a989d1f6460de91b063626b3b031a227f3ed4c1f4cd908cd26a869fe4b23579234d44453249d4b20e4a4843ecd4a8c96467f12691935a7b15460810fa9393a6b3b0fe1fcfa92c8c4992991b158ecb)))))
(br 145
(br 129
(br 146
(br 98
(k 7 10 0x12e55d36ad1ee8f0951b4facb0579f8b6a129b8f93f18e5197284d3cb197284c7e5a16a9b23ca3102af3e9ec47ca61b55a1bd3f2bc569692b6c62b6131f3d82dc7d3b4254633487abca325687b1d1e93)
(br 105
(k 5 6 0x1ec255366f0875cd3c15a5c9fcf73f09b338abb04de2b49515a59ae4f6136571bd971f)
(br 77
(k 6 9 0x7d21e9528a528fb2c87a3e2b90f12a32cdb1f4386d254ce47e5a1021bcdaad2ae21e6f3da5526c103da8532204509b6122765691ef70b31b55b1fa490f0873fa1e6d0b23789949a4652cd)
(br 70
(k 7 12 0x10f2bcf71731f21e8fa9f5109d2bd72949ee32e3ea895c5d87f25a3ea3c3babd962bcbb2cc5d9671f5cd7c6590f5d87f43d722eea20479dd773f43e521fc8f7b81b459a5a8c264d65caec5ca5acb8fa1c264c12be8f2b57619c3c9f52d659bc2cdea424ad60847cf647d7d7293)
(k 6 9 0x2d50d0bb32d2a6d0af659727d23ea7a5628deacd0a332cda4253a32cfa1f49d5c8a13d465c7cf76689953c24cda1bc93599374fd4f3dab6a27f)))))
(br 143
(k 6 9 0x1eb350ada4a1a1bd8a0af5ca646093a57ad41e4c15393526aa89fd322556a870795396a4b5514d4d34c9bec2cb)
(k 7 14 0x4a9494f5731127ac12925ca522d4b99eb2c6595a7b865ad67a9b1824f59735172569821bd96d30424f75aa6ca72bcf627234c93a4c243da9d5a1ec1b612936094f22257e730951884ad4849fca3abc3e847d6e126f65b14608b514e5ac444f56acba4888a9d7224f61065de64f47545330d0b3668a36289b3149eda466a5b09608afa4eb507f2be4f470995aca437b1596f5)))
(br 89
(br 135
(k 7 11 0x8f9ee3fa12a7cd453e6a990be17d322221ea8d92b344ab054f5f196196a7266be9314f4ac9b2b447d9a56d247ba6af58487b9768d4c81ccf651b3451b054e8703cc44851769932d1a49480a3e8da14994e90746d011ecad26a46b2d9a0f5a1cac92a027acd44cc35826f)
(k 7 11 0x127196d318265a4a7f056932bba18f73f21210922ab64a1253d996bb28cc7469432131113237c95a71f1a65d98e31e3e31c524498933e8deb9a59fc34e924344ed1a1bda749a5c7e4a34c8d97246cd33e9fc8d842d24b932da61fd8e6fa7c1c2929b26aa49ee4a30499286305eb091362ec4ad827f4985f182889fcf7259f89915a15b4988c2460828d0e8d34d764fd494d856ac33f1eb353dc963ef7))
(br 99
(k 7 10 0x2344ee3e53a1229d0924a7d49b14838994949296b079a856c948fa1a11e9392c3d131264c87d2556b0746aec8f95d5265e3f8a723c8fa1cb1a3e9362a4e1ecbb28c1728d07d3f8b91f4dec592a4e0e14e49c9c5d94e2eca73d85cd8ca749a340b7095387942526c587b2c32e5e438ad404518f656c942d94649cadee1322be4a7b05cd2c3e92a978f61bd976392a4e0ed3)
(br 134
(k 6 11 0x14f0fe495461bc6357b2c4c83da24995aaec2bd7225a3bae64ad326a628990775a933515d8c514e631dcb90ee9965c3c609726284fe223bad43b9fd760bb28caf4c8af5ca344cc9cc565865a9da713)
(k 7 12 0x41cf743d7223cad0f57b94587b061226c4395e8d1b47f1270f4c87aa86991079a907a19ed6a132b590aec8385a8ff07226af0c14689eb04af1269d2ee86086af27ac12ec5c9269d9a8c12bd8b0f95b2c9799623ec17b91f2bc26c9332cde9794757c960e41e42d3)))))
(br 73
(br 129
(k 7 9 0x448de5cab42ccf75cc447aa1ac1088cf57223a95434f560a645f8c1378b4b067a2af3f948b925d4d1725fcfc56836a652ac17bc94628698b366d04669a6a712a2cc6d6698b09568c518a2e4ad66c9c9399a1b58b0d27e2b4b94359a27f0962cae223d4ad2544a9ea991a6868d3569ea2046d19a7962a9c568494a895a548f9b58a7ac258347)
(br 137
(k 7 12 0x306124caed273146099632ca3932c13f91a62c344b8659bd769390732cad15a43d967d0f666976608a898296d7d2743d9725424feb3276335964692f10f97b2e4e1e43ca9c8a98236c247d097c960e60b2d8ac7)
(br 105
(k 6 7 0x49465897c95832b1256092b97c344345fc9676097c952ac195b1ca0947242a3cae4a868429f4990951f43d996b9b1c958f07)
(k 7 10 0x4ac245195a609333b24a12ac14d84252ac19abdc5684d8fe2fd0fb5a553257d3592c1c56895608b94c8c17b837932b907fa3c960eb314b0c52e697255193523f0d4ad7603c8db6337b14234c58f94b57cfe2343ca4ac537ced8e06d37b04838950de95ce5830d2cc12a7ab05079db1dee182628bb4acac60836d8cc14258ac701f9fd662158e182b307962b1cde434b319ac74ccee1ecb))))
(br 151
(k 7 12 0x11139a2626488ad4f64d82644ca12c19a8f743e872b31aec838a1bdd0f18a3e86f0dec143e867318b1395b2c429963048ab2dee4960e24b0790b4c4d853a02c13198a46c9b236635d8f70c618ca39ca1ec11763155e51c1d962723b94d65c9c65b16261ec37c1c29d82305961bc7d3dbdda70d1094ad8a2268d5d82a67b4687b62bdd070c162c4d960fb2b1ec3155f0712a316222667665c4da6c7)
(br 129
(k 7 10 0x5255a46dea868d31eea52cd727d13f34c69acd7299112478f54c89e9ef114d8f751ad42fd2e5985acfe5206d5dcfc9708f4fe525ca95ef2516a23a992d52a568bb3dcb519a998685a9ee9b7a9694a4469a613a56964379b4954dbde4ac1)
(k 7 12 0xc616b0795a26bb0837b9075db2c32deed3172628c52060e46ca33044d8c131bdc46947075d851b047b8fe5d91f51c1d962eccb0775da34c589860996f769c3428d96182cb0fa65b16261824c94665c4da6c70991bd1a1333f69811a998da5ca5a8c4343686d92cd532bb0bb296a33e9354fd1b929fe0e2b44ab046397644535519f49aa661eb3)))))))))
(br 98
(br 129
(br 88
(br 125
(k 6 9 0x4f50d13e5fc6d09093294fecd0da1029b13d43cda932db04224a5a3a36af9472bf0d0832e68e6d4fa1ea322e2267625b17898a352840a3652af)
(k 7 11 0x45c608c115e7b8bcec578c12242d53e2d55f479d8b5425178da8c56e1a4354e27e96b3486ad49ba9ac199a124b49506d96c662e4fc43d3f369a440c645a8596693f43cdb2927e41ebe91c264a9b08d24492a127b24a53a126d66891d64369252b323224c75f19b29136204f64493f36d356acb))
(br 102
(k 7 12 0x4fc8c468d307176a513629cb55d8b5495973f0cb9f94a6709f5a9f68bc6c4dd3e2b4f64a48d28e698386952a2c4f82d8538cb3345a7cd252484cf52a13f19149459a54a07734d247da4b1946b045393e4a891a8ca72128ba7cea22c45a7c45a9d1ab913e26c9f608633ec4dc5cf64f427e7a5fd24d222c459764dc5cb50551166d4d88bc1cbf3483da6c9f2cc965281)
(br 95
(k 6 9 0x9b0d244a2c26d090d2fb0d28b117adc6d121173ed132d46d4aa30690d252a8e5a13342933449a4a5868a51f6459a5fac1)
(br 81
(k 7 10 0x22cfb52ae48b9f68924a5a88d7d92596834a25164f444a36135f0449162e45d3b7d8b58688c88b9bc5cfb7e8c10c12266e38a551aaf27a3ecc1295fa46c3c1125ccb62e5a91716b479d91720eadd1d1627717113370694494a244a52e65a84983477d9090914a68efb45e369f)
(br 74
(k 7 9 0x40c9448cc14d85dc5cfb449170695da44849ee0f2d0bb8b860a6c3a94a897dbf45788b3ec34912b59d8fb22c564d2b5afc347d9094a4928bb8496b5f9f87dabc34ad646276fb2ec94ad60e09f849d45c855e53470f75f84a35833d)
(k 7 11 0x91a0422576225164dd4c5a925112b511740bed5e7b252a689b8b8892e4ea9f176a515e1fc5aabd961fc7b234b51173d9bc3f91e29489379b5760de46ab4a514a868a5568ad4345ca0e60cf51aaf45845a3424d5ead13f51d5f459273d11649c353e2b74715a46c5c27d1260beccb11e1ed42165094688937aec9f13))))))
(br 139
(br 125
(k 7 12 0x66a046690256d6c4092a44d5a6689092a89226817e9ac25a57a94c1a9921102cd1022b642668cd3f52aafb1aec53cfe3065e4f89f12a305627f11252848a24c14552a2350d58abd062ea7f2be4648c44d6c2e4f544915304893491a52a2c449822362a91a5453d47a6a2a234319b6b653e469f51c6c948ad17e3d65efdad8418b92c5475b5282065efd335822c62b0f)
(k 7 12 0x2bc4aa8c668a4d6c9551c6c11eab83a3624226d9a8125a66a1a9591aecad97e41e669f93f668839128b58d5e2ac2feb617f5b55c9c3594d23ea52be4693ec141c21aa69a51260afd16116bf55ccd4611a52ab4578fd3486f1a54a8921a7e8b6c260e952daad9fa56a3283a057713))
(br 134
(br 125
(k 7 10 0x2a69348c49849a252b130c6898af294c1978c12be462943194b233ba8c2be461d42265a2ad5e60d5e5ebb14f2fc9f5197617689146b9968751a45c9265fc1c37a5e2e65aa545827d4625aa545cec1fc8b528a540a6e6309f1fd625fd35833313317f39a688987b60d467f27c224c129546bfa38a521c22d4aab979592ec4f8ff4f2be471b)
(k 6 11 0xa348c519162d48b658b522d77330bb378a32ecad5384a9565197e69156895a89f2acad24e194ad2acbf9f9eca527a5fb045f9332d4bf3189328ebf3a89fd053355a251713))
(k 7 12 0x13366b2c1124a4da46897cb54aa399846a9a97a8e36fb2360f53694b1b45822e66bb0bb22e66cb838ab09557b2cbb0de5f93355a2c4094a5c84fcccb514a8b44bf62614a58891295125ccb43a85ca8c44abd4afd13540883a04b25cb3446d4644c932b55e9f20e5c82fd225ccb4ad1eafd4491541c569fa89408fd2047ea24b952a2df721))))
(br 102
(br 88
(br 89
(k 6 10 0x1251970f1965764a53c0d17103439259da2f0d07999a2e4250a212852322d8cb1eda691136799289110f40e4a14e2e7952ab44992522e654891a0d7174ec45d4f1b42ae432e1e29e36f5)
(br 129
(k 7 12 0x1969f11b4f98252d7432e8e8d89f95c4da96ba6d0a73ee8e3eca73c8cb29cfb1f665cce322b26527e3da0e752cc34a289f43e4a065996668bd144d9965dc967e4a453a2f4521227cf2204790f35b94c94f645cfb264658d38bd144c8654d97669c960e1764d9e54aad0754f89f09965cfcda3ec234834cb2e0eb9)
(k 6 10 0x10744cfb1f7253d4485179991789a7c9192d45e664cd235d88bccda62e4699771718299898ad0a32bcd3839825945c4ccd3838f5609ddf70d)))
(br 93
(br 74
(k 7 12 0x14348caf0997ac6d13246fb25e9183ecd32d0ab34a2d2222cf70703abecb241c41ceafb3c92f3047a9372315b13247074cc342b62626df61ed3583923234839a42c723a2a1e7913683a6487a2729929070f3511073c9d61a41cc12128fa53237ac5c7da4a869254dcaf12992c3d362648e9293d9e55a2647b14421e9b4cc8c3ca524ca12c19e89927a692468d2448b96a51d3f50d3d849ee0f03)
(k 7 10 0x7d8d383ab483bd43a96a528b5264a5928929a7070f2a528a5a94a1eca592a055a7ac5c3a94a4d5335a826cda83a6448ea2a59283c961526ca752123c86d4cc944250222c8e9b532b504dc8cf21e4269bd194ca955b031074596a2a719488117479e4eaad4091911679529333042c8e3230ab48ca556c4c9184b4e33348e5f0711d5688ccfd0738c0d330d))
(br 83
(k 7 12 0x22e51c6ccb0953d5564f446a459614b193d636b312a5c85692aab8b827eab4292b3d14b195989919669ab4af9562e4ea28d333d86c4c9e860ccd16fb24a868a556a3209986a329f1328c9830f4d860dbd0f7d84966e7dd4c489194cc8d9624687c9413ea592ab41959719948c10f62349f20d0f4d8d38d89534d973f0956087b1a71b1a6cb9fd1c6589b32e7e87c8e7b03)
(k 6 11 0xf7032664aad07b81a26953d42523c9732545d0922c22d2acb598489724cc3486c8c2fd2ac109545ace271f))))
(br 90
(br 93
(br 129
(k 6 11 0x4dd1741c4ee1a8ec6d091621622c4f74745e9a83a468f10748e7a2b4954583da0f2584d7c909074ac3c4748ea267a0d286a3b3d4a89ec951d8983686d50c9436c35633f)
(br 134
(k 7 11 0x52a8a48cbcb19f92f45ccd2311e4cd5348cb1a788b46e5efb0a8ab5321dc25e753b9c454646ad5481de372f13b0ef57a883b916a58dc7c476a25445a11a529dec24ecab035915532347f178f83a97d1714a6758cfd1313)
(br 139
(k 6 9 0x5192a9795d58a848989546c94a68b128c9546bd49187dd65098a84ac8d217aa26ad09792f51a243d547157d8979494e63e99a2626fd)
(k 7 10 0x22afb43d0720f6322656a3b3f1237d9fa21f234fdeb1b0fd4487e9a52a2655a50d073edea8b1122942267b157d845cce0e1fb6325efb1077a90756a2c9e8897e887c8deb1b909192662b6472513d8d92147cb19d8b147d3d91bd4163254f667070a19e95a8ec4e7ea9))))
(br 88
(k 7 11 0x22e11744c4e1aa304ac950d4dc0c434fe4355e23a86c0c1ad2aaf4d84c91744c3546fb1ea9e8fb44e3a0da83a544663a8908987bd5522bc0fe47aa4959f95f131339f95f07868a9234849b42a64a8cc741b67e57c3606cb)
(k 7 10 0x1177e91b869571313f3f49554b2c41c4fc8b87aa5961a5092a490a2e897dc5443626254a308999c35f628c9510e5192b3d8192f1173311615a7ecfd52246a986c4c97a4648e430f2468782266a84cf51327a44a52959fc0d96a7)))
(br 96
(br 122
(k 5 8 0xa79ec3c4f61e9510d45d2abb0955d8b127aa759a2f1b34c12b1b0fe51ac445d234aaee1afb)
(br 126
(k 6 9 0x1133eca120632c6449a2ab9434819425ca1aa50b38da064f4bb1661769929e1a08d44aee2f1f89915136bb2529ec0c26c895dc35f695)
(k 7 13 0x2fd324f4bf45c4d033ec06b46d46991668b89a067da248d93626e0623a8923699a6df6a70af899332bdf60da2dc7606b122e7d90344cfb1131746962046a262626df74509b9f68199d131d4caec2c4bb819170b969c1c4a972fb8a9132ec26e066997628c9da9b337dac61aa5)))
(br 138
(k 7 11 0xa352acc2a55acb1335683fa2c45ccc2671748516ad69c1c1fe66879a67e94f43cfd5191d3f57e4f84fa8c8b2bcd31a66d1a653e661474f9dbf48789348d5e22da6ad9087f24d0f0934a89356abc27cbf96895295faa30bf5295a54b4e2efb)
(k 7 13 0x579a7070959f966fd1a6ad2940955789948c4c916a551c4d0322e45c89aba8b52b4cfb868528a5458d34cc4d030a389a06234a569c5cfb7ea24819a655891a8cd32ce367d9133ed0311227eb340e7ad3468ab1f64fe06d3568fd042a2cad89c351f52a9c40df61f7036983d94a36c955a20ecb3ec23699a7df6a30b352b4e1ab1)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 120 (by decide) [107] [106, 100, 121] (by decide) OMA.W315FirstRed.r_bits120 OMA.W315FirstRed.b_bits120
      OMA.W315FirstRed.closed120 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e2
        · exact e3
        · exact e4) h3 h15
