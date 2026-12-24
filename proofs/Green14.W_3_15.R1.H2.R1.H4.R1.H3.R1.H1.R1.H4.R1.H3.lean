import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H1.R1.H4.R1.H3`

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

def rootR117 : Nat := 0x200004000000000000000000000000
def rootB117 : Nat := 0x20000000000000000000000001fff40000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val ∈ ([98] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val = 217 ∨ x.val ∈ ([104, 106, 102, 107, 105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 124
(br 96
(br 65
(br 118
(br 120
(k 6 9 0x5093653a2efb14631ca1142519c45b8193987851ce42867b2f84c7c538a72864e9597e47d2745d470d)
(br 135
(k 7 11 0x12729e2622745908995fdac4c852d6a812e52608193c4cbf3dd5667116a310214653c9e1a5c91d4843d5032755d0c1035fa56b5948af4089b5ccbc5194328e1a08749ad4af0f25aa9d0249ca740ca32427ad0d5739)
(br 125
(k 6 10 0x10d20618f019ca3a869031264dce62e7923a8bcbc47d8e273638b8c781c8414292c5d5615b1749857242a5c5d3610b174853f40d4f13)
(k 7 10 0x2bc8f25e7b92b18e26b90f78994322e869e450c9f133de6eab0f78694f2b4f54ad278992b0779489321d8f1f172948f555c4e9647c3d62f4b2123d62f2f3dc958815688f50d2f7ac4e6eb512786a260695aca4849565687b53cdc9f95d93a730d8f9374050d0999fc4c4fe2686c9dea29e06bf))))
(br 73
(br 99
(k 7 9 0x41482bd493c645a9038292740e334f1193d62e027a1d6a53c65e7370795595d40c3ec051d8c821d5e7d29de23f48c9eb2f0b62989e875ac7c273415584f24f4106950a9e0a26479a9e3229d4129693a071914193927a694d476725b54197bd56b13)
(br 83
(k 5 10 0x1e45586947905789b42725d7a8d2093a57194157234974ce1393cdea4f0fb033c4da81)
(br 59
(k 5 6 0x264fe1753ab90f24dc9eab0f21e6ae339552e49eb5)
(k 7 12 0x2542832f5798c57cac378ad3e8ab2e4815a93c378fa5ac9c2bcda2bcf22e45c9e2af4a85abc41f55e812acb92784ad6a9523c5c7d9323d56a8187aa04958b878a749909e8121aad0812649eab2a8ad10282aacd23c481282abaad5e1f6959742ea049e95549d578c85ad348d0b52ea7455c8cd364e78c3656955c99c13c93a1b2b5a84fe264e6560ab2b93ad51e0b595c9d3a2324150d95ad5e287))))
(br 64
(br 87
(k 7 13 0x5acf32347994725e82bcc9e3ec82a6a929869621afb20a998a789c867243d2b22e92a3e95a5f633cde29b25e3c6ae47d1340c92a1af1a393d4367244c16af1abc65e626a7d26692a2e7d8969ca074d24a8b9f73d4349990d5abce5695)
(br 83
(k 7 11 0x1f42e91743d194e85d5c9dc8ba1e8fa766907d88f276333d03f8cafd133e8d2465055cc0c47d19ae92b43e4e4660620a4165687c9c4ae3303ab90f15193c14aea064151393c65e6485131f6879e489ad490c1672f5)
(k 7 10 0xcb1ea1eabf869fa990879dd0323293bd57e9d093bd56a3e8bf1f44e5ea81ad51ead0f32da8a3e91943c8cc5d962335d7a8f53ec0e6f58c9f55a1748f86d7a90f6593d729b1ea7d96a40cfa1277a8d2671438696a773de1e484928bf3de1b3b20a90bd672ab)))
(br 154
(br 76
(k 6 10 0x4750d65a8cc711363a067a8f73b87d1dcf577aac3b85d1f50d275ea81afc658b917f474dc8fa567ac9d1629cab0bab93bc3c8ea9632c3bbd6ba1dca731e0719)
(br 70
(k 6 12 0x1625caac638ab3bcec638519568b0eeb531e3a3e8ab5cc7c5f88ec9c77558ab2f8ab3e9135c83ea26ab63c0c5a845ac4b94d86d22d46cb119789373dd5628e40e0a775c91f44d8eaf)
(k 7 11 0x51a5431d4e3eab451a0a78a7429cf54e8a711e4e98e7d56a1c2ba86a3a9b4284da9c5198e7d5690314e7bc3d1d4eaac4a88c90382a9d3a0f51dd3aa712a4e8f2b5439742d4879e2855394626e78abd2a0e63ba9cc7569d4465330ea429374aad63a29c43d192ea2dea12f899d447a161247d131de8f8819962623e56b51137aa06bf09b22ca755c3c3d4a1a6663c7eba81c6428f0343e3e8cbc4fab1)))
(br 163
(br 99
(k 6 8 0xa12c44bc8d16a84a1e3e3ccad03956ad4a094e26af25e11b137d87a9ee0a9b16a40d132c5f67884ebd4b589679a8489c0e0aa7)
(br 120
(k 5 8 0xfb20629c36916a3849fb1f03da9c77a8e1228e2f2513a25695578b1538a142436916959a5470d)
(k 7 10 0x9913657a3422cd2265eb2713632d4653856a6ca30f327a9e6e47c53a1445a0b27869941eab14d8cb40d4621a93a26bf3ec81c154e73077a272722703518990b6508ee875381ccef1f0599f8ee319274cbd57e9d1172e9ee3ce1e7d88d8288694d2133d434baa120a9523e899374286f2d69681a355e0ba4f4eb1321f214154eb9)))
(br 55
(br 181
(k 7 14 0x26c63abca70f54c93d3d4aeae49bb1d424f08bb2d3657a544d845df68ccf4fa4f47d435eab1078cf63e0f181c7d4e233031032a8d31f14145bd64e21a92a429ea327acfc34a2e6e21a8cb2c8c93978c7c8c9eb378b93d27290a4ef577a8c4652581834ca5371dca78f90193afc24b5731e7e879251967ac8457c2d0f9b93324a9ea1b398b8551a480ae50305d1b5424ebd64f05)
(br 172
(k 7 13 0x284286334d2428ca7455d398f9031424ebce333d03dd566391ea13691940d3a18c84a333b15e4d947172325fc2d1b250f131cba2ac8ba4ec73c4da19657cdcf12e52a2bcb9173170af40eee2be2e6315f0b468309e32b40c40e56f54ec141252d64e8ba54634793a47d271f717558fb6387b14647abeab0ab7d98c3dc5c50850b1c9d5abce6f1d1034e9253bd1f20a78c5d2afd)
(k 7 14 0x21e18e1b2b49c23c6395a1e49d038cd34a5a0a8ca1a4ddf64064e8193d4161f290bf4164e2ae1e4adef1d0854161a93895a4f0d1967dc3e5249c7ac0e323ec8b1274ddeac726695a06638ed7c26e7bcae1a2bf334ad3749e3243d274ac5194f378ebcc879ee10b393ce6e80853d5ca1779ea4dd338c880cde4a3d64f0b206b18fb3d4efa58cb156ef7b89c9747aa069d2560a4ad373bcf522c65a554717)))
(br 172
(br 46
(k 7 11 0x464f118e4dbec639e3091394651d4153613750c7499939234959bc155e45d466109ba8caf4688cbc4c758a2c9c89d2569bc144ebf632089a1d42c78ead48c8874e919415724751924e1427599c158e10a6b2b45693a7d96a5091d142f38cd74575ea4e93950c166ea7)
(k 7 12 0x4e62e9389d7b92753aac4e90e4656213953c7cf710a3f51d2b4d29cc5c80a3b2755d841cc50aacda17e32e328f2ae3a7e93b4510a5685aab51e4153d474ad272aba5eab21d42414874eb1c8b8a123c9d3f63e22e274a779bf632f1))
(br 83
(k 6 9 0x4e493869509f687c345cc84509135fa1e2733d7d8fb77ca42670d2ba90cddea1e75da2c6449d33243377a9722e4eb05)
(k 7 12 0x9922e1b1f4845a91622d33292424363e2e54597a527710f1ea5cc64f18f905778f54d9031324ebd57f2721a789555c90d3c4899df4551905103aac64fb3c55f1717e5783da8caf23842996950329a434bd5468b2b85095e612d4993bcdc86a2e8996a7893d1364cc843dca5f62349d13d3aa860ac7)))))))))
(br 121
(br 95
(k 7 8 0x2556a3d51384a1c8f881c7d021dd034aa9c4c831ad509508339dc33cad4e7b12a40c954c884a850346a8c21d52789322529ba570d848a0cdc21aa9a0a1c1f48127a56a78f843a745766e97a3e9ca05ea9b)
(br 83
(br 135
(k 6 10 0x137474ad89ccf66f29049d2767a2a3a9ec649ba3a26c6b24c9ea048b93bd48e89340c8b518f5475623c4789e67b1f08514540bd4cb24c49ad49f13)
(br 155
(k 7 11 0x328f284cf47ea7b192329592b9ec348f9018e865a2c4a8f240a4c878c8a32548f8c78e8939e6324365693b38659ea731967b12a49c4f958f563a4e26b521a8e91dac92b31e262270905d8698f3949e7aa105d549022056a474f213a870c736a4c498ba8b5089cc4d964cc8ece431d26275022d47945c9deb05)
(k 6 9 0x3f64f1347c24c9ea864f190f52845c98e9393c143f63ef124e24f195a92b49e0a27a9a9031f78d7c8fa1a40c18efdaca7b278c9190fdac8819ec7de20a124e327ac9e0a6f)))
(br 77
(k 7 12 0x11d10a54a36999134f48ebdeba44cf79cc344f495bdc94c4e1a44deb0924e1533349d431908165895b2e1a205ea16c658a17acdd1621c8d3d6122327accc8ccdc99a129ccac5c8b9405422e5eb2737c14234a11961a12950cdcf544e1232d1926e8d91394c349788b93bd4899279ec7e830f0a132e6e938659433749e9e9993346c212cb9bcae1a24e8b4fd0f08b94bf4a0c3420851a1cfa5ccd63ef1)
(k 7 11 0x10d26e7bc644993745a1305082ae61a57bc42e542879e21e28b57c7c23284abd1a0b717d462e4c749c254215a7a8d6a31192b45ccacc7a488131dea1ea810f59b98cbe935ac4c7891a465053c444d0d1031943ad52a116b910943bc5422324661e772b41197899d72a10ce204f143ad526cb))))
(br 86
(br 73
(br 85
(k 6 10 0x3d51f27e4962e1de6efb102a70ce075204be4d93e2e45d4f1303491736a6e6e283178995709b9cc5c3986d1a49f377d8751ea8153c144dd3929693a73418b9371b51ea3)
(br 90
(k 7 10 0x82a2737539cc9d20aa585b1466e8f073658737d94b1463590e89cdd1e6320a4792540d3a52c97bec82cdce677105868871ae4a0a721e6b133e889a6f2720b0d0a5cad3749e9a5765f1921e8f87dc353789ce5ea81)
(k 6 9 0x10f3ed371cc3ea0a9ba3c4788ca3f4b09282cdc1ac8ea5bece67723209f5d215f63ea041b4b622651c5e961134361276aa4849b66e41489aba90c5c21cd226e772ec243f85d3bbed3aa1)))
(br 81
(k 6 11 0x2fca11429b26e40c635f96240c40dfe6d55a3c879da0f2cb1fe695a806527cdcba2a5ff09272b506387bb542871da5793952c8bc3c5acdd9645e068d)
(br 77
(k 7 9 0xf50f540a9c1ea8153863205db0f07ab1cf25889cbd502fb063c4c9e428772268cb1e3e1cc8565a34638ba13c537f8a90849eb3731a15daa10f54083c94c31cf236c4e4e1137aa049e0ee102769e58f1f102f5398f50ed9b87780921539e4f718e53853d2453bd50276c4d0aab)
(br 71
(k 7 9 0x207052845090240cf2b50870752358e410ed639e56a73139142a949cf7898631dc3b92581bfc3b8c6ed39afc1b64e23e792c47a90e6645c8bce485318631ea81899192c4a1c1440c4c44cfa76afe06ab)
(k 7 11 0x5a9daa10ff0ff34ad5094e9cc6387fb2d0e32cc746abc5f84deb289c6d5750ca1a36bf4388990eb53da9c3fced3b8f707340afd3a2065f1fc206477d9de40d7e73272348fa2973b47ce63ecbf819dd1aab)))))
(br 128
(br 118
(br 95
(k 5 8 0xa315651a347aa3e818ee9914644ca38f88f81aa44d8a6a4294c3d460fe4790f4d89a06a1)
(k 7 11 0x8fa37211367ac4c97a4252c4d9eb214986526c90bd626a11278ea3e24e36978a72ac9318e260933bc7d13a5ad45592617293358ab17255a4cee22c9344c548b528516a3538559e4a1a84428f250965370f077499360b9958733ba4c9b9783c926a726c24c9b3caa426cf29915e5ba3457936a1908b726eab29c9309e31a6e26fb))
(br 142
(br 125
(k 6 9 0xa1459375585ba1536631563d8318f7374bd37130ff558a3a2c952154e47d367318e55c0ca5a06548b526ea73992f4dd5693)
(br 146
(k 6 9 0x933b8a33dd36a123e24e5624c51cae6eb526e9f8b52aca1938cb7ba071913f50d378d8539369393c140e23a8d22aa85463982aa3caeaac4a9ce06bf)
(k 7 10 0x24d034799647d1349d0353c649b91e4bd8ef523e8da067720640d16254e6bf28626c4dd171946822e6e8f26ec7509130f74d8f73bcdc8fa6e8b16282a9d5611f2a737ab8cb2868719137429373ebd4a1a3e3fc82c6cf79b9dd6a2d4992a68fa3681a2d7f5d)))
(br 134
(k 7 11 0xa32ac49946b51464955628d6af7142214932854e2732b5ac4c508e6514539162c9a54628626bf11f44cf74d87f5f8ee1423c8d2a324c1e52b42c4d4e24f5109393d143bce56b0f1274aca7348b99a849c9c2bca734ce6520daa12543786f24e93509a45792733a364b05049c1672126a3a6f052fe4a4e50f9485b9366324e562dd471494d8b5a6d27374a626fb)
(br 70
(k 7 10 0x40ccb23e819dc32cafa28ef559035fd3c47d032e6335d0cb878cb8982fe274b0ef0fb685cc66bab527293849c9eba48434ce5f61279aae56b05126579372ba65c65463dc7b9dd5628c55c0d7e40d4b0bf85ce42be0a3ee5652cee40c7328d7f6d1053b89bae6322aca35fd747a414fb08f958737d8b965c642aca334afccf25)
(br 62
(k 6 10 0x8994649a9c89a3247d1343c206b13debb199aa4aab11349893a5a4a23c4d6327aa8ca5a2693aead4fb)
(k 7 13 0x2acb50a3378a349a8423d42bf4d46594246c26d43274988da4a1ec9394a84d30512126e49c6542f504aa9e0a147374148b1139b93982a9d42146990e68b5f8937d8bf43d1916239c1446d135557e3d61e153452e449bd632023cd34f0f22d956939cc6d2182a9c55881aa57e2acff14611ebf819bc34a4d43250a1459362bca74a8ab49becdb4d))))))
(br 135
(br 73
(br 101
(k 5 7 0x2a4429520d23ea9d6a810ee4254619c775a90d414a3cf54ef10ee3390a19c777889e9bd52b9)
(br 137
(k 6 9 0x4e4a0a644e95646c2411aaf4097255bb4338632724f40d6efb1393383e902f52f8b915e8c9ea8135ad4558792d5022d4ab9c9194ae36a7)
(br 125
(k 7 10 0x20438a328eadc1c46b29eae0f13c9c4a75bcf4408a94e9e25c9371c4f2204f12e4d72f14e5c84e952772a81dd372f88153d9420672f5a987117ca72e607212ae978813c56e16a9d8e84767b571033946e1a95)
(k 7 10 0x8dc345b9395065ef51369e9051dc9b24e94cf6b64f4789726b2051b8c840ce5eaa712a549725b88127486aa44e90d4aad44aa0a4bc9ac156ab93b840bd423669518b92067a3d4b982c354f2b08e43802adb5db3990aac76c6cee1724f5e3470f28146d4f1f))))
(br 81
(k 7 13 0x142bf15e4f4af3ea3aa70e2538849da7f22c43a6c43a9d4229d5f0d28e21d6e21dda157395788d13a7d81c4c378a74591d10e29d170da391d15e7d9a88d0a154a1c53a2ddb1f09d4388693a9b24e2756ebf21a4ea9d16f507a9e47d1e2754591d0f23fc347d4c91912b464de3d1fe7899d1acb)
(br 137
(k 5 8 0x8d264a717eab1da5bad621c43adc2ddea57a06a65587d1da811095b8ab76a14c69b)
(br 129
(k 6 10 0x8d12a4c902a717e143769de3e27a817daac5f8b11d42763a5d2054e13abf1214e6b695a9dea0fa5c9eb6b24214e815fbb63e4a476c8497c7429c53adcbb3d10278957397d83d53d40a9d968b)
(k 7 11 0x3ec49cf15a93a47d522346921d42bf13b3490a50a32474698fa9c429ea50a6c538ee3d64211f409dc3d5028b5f8f582aac1427a8eeab7d8f1254768ed45a84f55f8af16ef515ef11ea2924aaddf61ea86ade56854d87aafc509ea3d57e17e9d234eeab1ea3d50a9b32e8663)))))
(br 142
(br 125
(br 73
(k 6 9 0x8d29caf206b52a41dd6a0955ab2c3bc6d4e7325e9b83b9c537272aba36a73ca260ea46877abcbc3acde0aab0ee548772a4ba2843bad52a9d)
(k 7 12 0x1032647f98ea109542a069d0774aabc4292a3fd1313b033d83ca648c97e3ba54e6a70a63b8bf4e8c72425f9dd3240c8cb1c769217f9dd1aab2360779bb1ca72dca394e6614c63a84f532cc61daab23e768bfa3a9ce62dd471da5baac4bd6e4168e9d81a2c2bd2a508b74e8a72dca11da7faad0a9b))
(br 95
(k 7 11 0x7aa33273fd1f1427a98c4ee1a7a89522c559de3e7313722e3e24aff037a764e5766f0d21a7fc7d4249deaa324a1ed6a539da4de3e3b5eb131525388d24e8f51854a3c3ba355647c9291f28727aec651703)
(br 140
(br 174
(k 6 10 0x27423c89a9c53a26933e93a23c7b9dd32b52063b88b1dd3a226a326a7fac4fa23ca73aaac3796e22c7b2e9592aceaa10a34795632c3bcdd267f91f44cab8777fb2cce8d)
(br 153
(k 6 10 0x5093a559ec2a49d959dc258de5b89ba264aad5264dd568f14255a6c578935a94254b2cab9562c5131f8638e649957572d4308ba9d1564ebf60aa7)
(k 7 11 0xcb196ff0a30ee63a4e971f25f1309353c9c9fa4f0316a44ccb468a711acb378a744d560cba5a8d13a293711e40d160cb37a3d4632d134dd26b514e89aadfb170de0de3d90e3ba7431cff508f755a64c22267baacfa0935a86f50a3c3dd42ff20aab3a9372acff51495903898ff6599d1b25)))
(br 130
(k 6 10 0x4dcde952848d0a19dc9b13353ce5424dc93cad262668b9bc8ba4d970d22e1564ec0d4e4ccb529e564dc4c24ca723d6a45cb50c72ed75424ad3716b1329d3af5)
(k 7 10 0xef1f3d44d9eb1314e3b858a267d27489a14794d96424ca38f84d89b51bdc9ccf61a4cd177a91729c8dbb6263fd1f25713053b1e26f53aa8440cffb98498a324cb3618fa260b63b8c68f9591f0be8f32c4798f137a849c7d0d22644cb32b09389bd66eb5)))))
(br 149
(br 51
(br 95
(k 5 7 0x8ca1286a85132527893b031253b4fa508f11db1f13b1322653c34d2a3)
(br 125
(k 6 8 0x5098c45c0caf1fe4ed4728e8b81a9c4e835c94955a87121a955784abc54e485051da869ac82a9d7293)
(k 7 11 0x296b90932aa7437c34578a33e9035ca343d54684a1a3bc77d35274e486a4f5f898a6c36322bc8f0ff778ff658f547a8c3fcee3589d47a4e96b506953a52284a711aa322e5396a93478950932ea848195e8d5c893126509eb3986834a8cf524c3d5462d47749d2c4794f034ec1421cc6588cb29e92a555e12a7b196530f70353882b2c4aa0ab52bca749876c7cef212cb08f34c3546f1)))
(br 44
(br 134
(k 6 10 0x7b97e51d045fd445fcd4898a6cdd6a4f5f68516a8c8a124e0a5fc9c7d97e22d6a414fb508fb2fc4994eb540ce4538afa9c9b298af319461a50920a4aae526f1)
(k 7 13 0x5f9f678c7d13089a4d6a52ca378c942fe26464fa24f190b540c4e6e272b52fcfb416360fab516b257f892a8444e6ab54157245d1978d34147373ecf1146b5928931dc4d92651bc489afe6a22c4da047aa1c2d4ee9382a7429e262045ba75f64257e2e49d8288fc25e33d0bf10af15387729d6a1037fc848d97278c2542ed))
(k 7 13 0x3fd5e3fd463ed2725141a38a0ae527051463fcf1579733522644d7e7d9133ecbf929f445cfb206bf047d2e26b522ef1929132fcf19a8509525798c65c4c7fc0c9a9fea311e409275c9e2938c8284da8f4dc659271b24af1126b982d3444ea6284bf478499f650c2453c4e6e42484c157214e5192628c938fc25e33d1263ecbf548bf1e22a4775ca4d421e27da4c78c0c5a97f135394b2fc4394e65bc546ed)))
(br 156
(br 51
(br 95
(k 6 8 0x1091eb0d127869eb0b1f692c0c435563983e91b09435461e2a31e2a711a7694eab81c7c508e64a48f4354623446a055713)
(br 125
(k 6 9 0x4150da69ea930f131d42b7126af0f282905468fa24c90a268294d422da8bc8446c14eeab2421e42ad26a10f220a567a47deaa7)
(k 7 10 0x4344363ef5050c35eb1322e3b63e89d2c7788d11a50863a854f3d8992718ea17a849d426914ef586c140429a54f278685ba8439a9ca37782052a58a9c53a4c3e91a7683ed752514246c24ed9ea8e3ef10f5939053d54e146f114741162a71de3e41440a0a5309353cf44790553bd626ab)))
(k 7 12 0x3c478956ef44cfb1f689c142d4fa46c943c4ab8f9f6ed20a78956414ab7789bad4f12ae3e18e23557057d9dc538a377a2644d42050cdd97251562aca618ea12ad4f13829250a724c36a8e131f7887898eaf14223ef149a9c4694249aadf73d2067d8a30ee1f54f038f8a728d372aca140e26bf14e51a0a5f95611f49d26ab0a749b1d42f5))
(k 6 11 0x10940c51a071f3bc29e7b1322e24e26f523e4d6260f79bd3e4ab523663972778a11268d19431ca653cf626126a17ac142073549428e133d8fbc4495261139ec954efb0399471f8d8a314e7a9ce26bf)))))))))
(br 126
(br 100
(br 119
(br 78
(k 5 8 0x1571d24a81172558b92ae3e0be2a8b25ccdd272105513d99926b9909052fe4af1)
(k 7 12 0x1de8621626ab1134150278a4c8f87b9cd96237434cd1623c1c6125f2363c8a09a62e2d5094f5054866e4727a8f9dc4dd021bd3747a1d26a90484b17fcce3a1973320c78972938b9174bc5c856c84e7330b999c7e122f4cb15a7b10a5ed0c2b50a5e98c9097a7308990a4e3646c8d9342253d55a828524240a82932f62697))
(br 137
(br 64
(k 7 9 0x43a6e559372ae829313732d3608cc6e828749aa45b9195062e0b242d066e2831710a2a485a0cdd36af15e559262bd065045d282874da74818b6a246595e9b27ab9908af16a931730304f5c96acba88af053549195ab2e8297)
(br 88
(k 5 7 0x8522e57a06970cb215461728dc7d034b98c4b93622e7bb2d1ea9)
(k 7 11 0x2e4a312eb51335ea748ba6e478bd3b5091da84ab5462e48d956ad4b9c44e96a519565484dcf74651ea9658a91361950aa313628d255fa757a2ac658ad5ea8c55abc498935e88f65aa4e34115645c9ea6eed0f3095685ea25721645e9e4850ed4999650e068951856912972064baac44ae55e1565cc7c4292eaf40c5064abd4e847c64232cb4789724c499968f3c9055321)))
(br 143
(br 81
(k 7 11 0x1178ca748ca3a8908b4484f597095688ba12cb54884ab6a27109d308b24483c8b2ad274892a86d1daad0ab8b95f52dda89208186c22ca142fa6e65aa61321041c5dfe1b55618c8b10b174251eb110e1c51622f394f5252088ba6c5a913391db3d494d2f1)
(br 88
(k 5 6 0x559f4bf0c618cf354a3c9b89bbcd529b05ca6e66818af4745788545ae45cc250697)
(k 7 13 0x830a62e457bc50697041abc9778a6c578ad225561c6a24e4b0cf5024553d789e42a4e2106af2a420ccb8cad50224aa92d5e287020a1297568813c49d22c3c5069307fd5536419969bccc20ccb4b93b03578438a699a6c47916cb11e24b3324c794d89b23c9724d96411554dd36659550cb3732d27095489b224810ba24d034495f42abc1ed369d5cc84a1a064e892bc44b8f1459c552bf)))
(k 7 11 0x1e221642af20a90a2e81a5c8ba0a0a637a0642a904de13213c50a484f144a8c4b89d4995e518399e62ae86771524ea4d1e27454a4c97a2e25d152a66eaf4d89d40d7e2c428cc2206af15eb99082d66ea358a24578578a893d73170b52e666f74ba0423dee23c93909624dc579214f53345c5c9712ef740aa59719))))
(br 120
(br 121
(k 7 12 0x16a53cdcbf8dc344999612681a3c9b09d81a9e4e1dcaf24e5f190834a90e174874d97e24c2b28b9b8de9b14792afd5222c4a90f255785fc95461069523c4a90e9326e41a8c5189527ea943afd6a103390a9379033113d4996240ca41bd2a519620de41abc9d9e89d5fd1d4f1f)
(br 65
(k 7 11 0x22eef1fe8bc644bd5e518a32bd2a5a85d2557228c7f8c7b5abc5796d12137170faacc5431e762bd72acc65631f051c5dde2169dc9c58c5e1a2f45d22e53a4c57bb45aa045594618e1a62f6b3b55e890ea4084d9476b3eac63f3905193b1514717778518b113b3d5397f27868bf21c2e52eb11729d0b5448952c6e62249d256c624c9d27a7581abc1a47d3c97e58a9c3ca8e3f47)
(br 58
(k 7 10 0x44926b528e2eef13f938a38bc34768af2d457946892d69eac4fa988519734f55e952d4811364f4b520ac6b31f14f45d1b32c8dafe1a14e51c3451c5dde116a92bc18d7e658cb81a5c45845afd3d39853d2b314f606a716a53a4c16a6732c9744a7a0ce695fa8e3f47)
(k 6 10 0x24f0d09717aa38bbbc4b9560faa71de53a5d622c69521cbf2244a8fa44ac56a2ac65a5c935788f1db3d17abf2d4b11262fcba76a25471f))))
(br 140
(br 121
(br 64
(k 6 8 0x8b0cb9ba9c1eecb5495e6f14e276aca1c81a9d3a4bc4ee3e89c5453c0d5e83097abe2640c935399624c58c9ca705b20eb2878f82748b539a427427d458e45a4c45b2e6eb5)
(k 7 12 0x4993747c8b2bcf7379035faa44e94657831d069d5c8c74c832e664dccba09bc81afd525113a2fd5220c4e952bf2d4ba0b529d1e639e55123e9d196f7378cb5b9845f8a749d37418af31c6394e9ba2cbf0a74591e448cb2bd2a22ccb9bad6b232d6eb1))
(br 142
(k 7 12 0xb723eab29c7f8ff5596e44d4e9915d2791f32ce64cc769452e2dd1f3fe06196ff096ab2dcc22269316a3fc97274ee4598f1f16e8f91f7fc0d3223e4de664b1598f9ee6f23e93093ab94b8fa7eff54cc465a3e818ab4dcc7156638792551e53c0c63abc5ab2eb214f0332d6e17e50d4f030955ab2d1f19657cddfeb1)
(k 7 13 0x579445598455898ad5fe4851329cb563a64578da5a88925497a64c22249990ae489a2e45d96564ab2e4c78f898c7c4b98f3b7fac43b66231d3207d7f9daa3274988faaa8c69716e76b1c226ab1da8363a643b4c3ac8c398aa4a225c1f50681b1d6229c32d0e24cb6b516a4e8b527606ab15e4e89da58af31e2a276c72bc9d81a0d02ad)))
(br 130
(br 119
(k 6 10 0xb920420d3b1708f5a9215585598e752b5525c8831525ace4ad40a4c2c52e519524eaf44752e16254a3c5495a812e62ecb)
(br 137
(br 64
(k 6 8 0x932bc92a62cb18e31e064550357a0c5a8c7818976592f32c6720d5f3918e263034e88357831d5e65d049ba9663cc56aad16a26c63a0d5e4dd96f3)
(k 7 11 0x5598e2acc7b9abccb2f45598f0317a6116a55996578af2757a11256af412c6f9bb2c25d37568f32b4e29354d0465a0628f033189d5e831d265ed1c4e95ef35c8c72bc56af4cb25e93a6e930f32b53a29d7210ead63d1d533123625d726393d0af3ea13390c7418c7a3cc49b98f1d378af32d6eb1))
(k 4 7 0x11746c485179ba36a92e425e3620c81ce62e81)))
(br 95
(br 143
(k 7 10 0x40c872f456a744dd5534a8c206ff146ed98ad46195a22d3a1e48b2724e4e2908419e73798af5461374587fb0cef315aa6428937aa887569377982648720a12ad9088b2268d9fe7523644e6e7fab42d73f9bbce62a913746eaa0e737554ea798c34244c91684cdc22d099ba367fd552e12b293fc23cc64187379cdc3cc739ba367fd556ab1)
(k 7 11 0x8da643ce3646c79cc66f0d0ad3ce621e5624dc4de8e5bc6e8228d2f21a2c63aa0c9c2b4e651c6dde2643c899aaac45061a1ec8332a8c242989e66e24298cdc98c6eaa14747112f326e76ab682a90891fde641a7626bd056cc56e97a4f03))
(br 90
(br 160
(k 7 10 0x548f740c6c3fe4a15240cde3615b3729ccb5188332def0d0a38b9179c8992050645d1b0d2a90a98da1c79097c6d0e8156bbc3cd021268131c83103391474fe4a93bcd1224c24d8e99196a910632de69ca069e0cb3198e4c95251027d252620d5e65a055b13)
(br 155
(k 7 12 0x3cc5cc55391634cc99225de8987725f4f0cb3994b4bd2624cff518c789a24ea4351f44d0643449c7c63c4c44d8e99226658cb196a37f88dd652f25f1349aa55b3112f44e724bc7b32c578f6658ef3941889ce5250f78692f8fa27315690d79a047988344cef2721bcff8e9e616d071f07b898a341abcad91d4ab2d12b1)
(k 7 12 0x22a7f8c732c55926771d4639fe831da639fead988456c298a0c418ab33ce44790ead408cb20c21d0665a25631f0819c89ca256254d1d51ca9a3aa39ec8e906651526395340ab6631310656a4a2268fac44b95630c832ae2e89a06721071f44e62ef)))
(br 160
(k 6 8 0x4984292e54a255f13051a0d124d9610a320e2e897785cc8344abe2739146126a3778ed20440a4e26ad)
(k 7 13 0x77194a726c554514a8538ef3350cf226d6251c7c51926ef11e538ca44937130f777a261e4ef44e6213b49bbe423fd631d0b13fc93204ed3c89b1dd212c231cca3fced3ca2457ac63a26424d8e51a268910a5751357ac6aa83051c7c7694e63c4e6214e76c7e4231d322741cd0d44d4e769e50213253b1c53a1562ad))))))))
(br 121
(br 120
(br 134
(br 143
(k 7 9 0x2bc92a8c8b17e51c4aa050eb5092aa440ad57e5505aafd021473b49a8e6907154841d1c54963374588115eb128c41afc9c90a875a91b15e45a04409176b2c23891b42a726953d64459355aa4a29d62b9)
(k 7 11 0x4c53b069518bb378cc3c43d4e22ca714e7714e0baa145a6c565425388b4d8acae46194ea93bc166e27e274ef4f1423bcdd7f1b1054997e2bcbf3b94d17f5943882a4c84cd45194e27484a8c56153092d48da12a749854943090d2a73cd666e10e9310e9d28c3c93b43abc5c8c354973579dc24aa1439522555ecb2ae29a9b9a4f2a70a75493a51afe8f2b))
(br 143
(br 138
(k 6 10 0xb92fc37851e4abf3eaa432ca7a145d3e87792abc3ea4aa30579de8e2c4a393a2c2752a2bd6251925438875fad43792621cbf4092510a3893b2b0f24ecf68e274870a93e972451728d0823ea066aa7)
(k 7 9 0x2555e29d468d15e2be5e152b5575462baa92d57e7d10e648a72fd0222c408e2a7988bf214fa126955ca745f9722ba8b5187d10fa3a2d5e465030e2249034290f3cabc8786f0733cd1c8181a754f3d14e5197f25))
(k 7 11 0x25ea90438874ad1e5697abc9ba5f0911a9a83e91b5d4f4921735d2744beba4e997151873d2e89d2bc9b8af2dcb1a7a2c1f5460a19bafd3ac326e4797e4bd96b50cb4f66e24d0393a9e9a27aa69034ec9c40cbe4b19)))
(br 90
(br 128
(br 142
(k 7 10 0x29c950a79ba14256859badc10a8724c8b3293f2969bbdc42a2a9522d1e4fc41d0c7a95b3763a8493a6e22c8f21e6a4bd051274798f4b09f9751e46c2ed154f3749aa49b8bf214cb9a84798f4b11e20d8f37498f72fc22693a2cdd6e99)
(br 134
(k 6 12 0x12b0ca284992a4a656c7c8fa8c272cb958878fc4c214a995bdc4c942bf1398d8a94e657050952c42fe72a1ac9724ae8b37)
(k 7 11 0x4095250c64bf0a99295445832e32f747ae44de3e272a193bd46594e518cb478b93252644c2e60a58a9c9ca8c23d96a9ae9f4479154e63616eb13248119241a2853a04fa12a7babca75c897c5494857a06736d7aa34ae893d060a204a915e4de3f519a83dd1e63d2d3715224e4de375940da64a29c49cf27ba3c31c6c409424cb1e2aad)))
(br 88
(br 134
(k 6 9 0x65a724ad0b370f58789cd64f514942a7309257459bd1c4552b0959ccdeb24de8a21e9ba9dea812569b8a74590f09f376589bbd44cb2ce6b7)
(k 7 11 0x139063d1e525264e978cb2be571518e1ee8532e6e4ac39cdd6f1d23b1f08195e4eed65bc555915e65d169a2c28f31d3717493a6eb78ec644a483508a126ea74584598f15103194785d464458b751d34fa22b5116e408b7206db2918e40d1428ec72054f4d46897b1d3708f9f83ed748b9bade3af5))
(br 80
(br 134
(k 7 12 0x4ac3dc955d14113f3de5644cdc47afe4a282a68751a64a506268756aa44ae365191f4fe267ba120f543cfc4a90e89c6c51887899ef5d159adc266e4752987a144288a43e9b1523e5182050e5bcfc7ab1e2647d1b14643cac95d9c4ac4e6e28c205eb138788907b8994e47d3c89bd428c8f2de6f2b8287b21c8f0d24aa057f39)
(br 142
(k 7 12 0x8729c932dd1b11618c8baea133724e44d099b9ee4fca749cf72ba46e7284cdeb247c54cfc4ac9c1e553374989f9ee635ba3c2ea4a08990995d2d0e9b98c8bac91f44c93cdd2624d6e9d232539199b9154e53f27e9ba4e26c7)
(br 122
(k 6 11 0x52cbf81ca420ca74091e63c549b9134dd1e0af41c4d8f3920a176329c91914b94a6e47849c4d8f3911329d024797263c569a6d0ba9d10e4185b9b51e29b154098ead)
(k 7 13 0x4a4a6ce41a4da2e4bb1910202e93b27a6a9ccb3497208131cd211b2bd02639a4bb4d2749588731e5ead8989d29a34c6c5352ab98fc545c9378c97e1061acbf40c548ca969b97e22a411551e639195a5725da68b71ee9f90a872bc10ea924e9bd66367ba128f212c7568204f653c64bf17e1063d9034b89da453973154253b25))))
(br 64
(br 168
(k 7 10 0x5393229d5a2bd1f2e45fa9e9a2bccb82c6456a3e0f6a714e4e95a835790565c4c5f82fe3ea73491915a47cdd0521e9bc4d2647c4cdef19087899ef2b658cb20c89a9d5f0d0c74190d465155684bcba22a5d43a0c41afd3a26f1923ebf41494a4e49e5656d2b9cc4d4ef5)
(br 160
(k 7 12 0x92a2a4565e495155fc7c579962fc5fc7e2a17f1f2bccbaec64429324555a2e487495152fca78f89329c835788d2727d2b597130a710e5fa275d8ca0a26487a26a79c8a715a5393abf132568935793b138abd411f1b9b95d45453ce63e2b48ca375d0f553ce60a10e932dc95a9c20d4eaf89899274539a48fa8a8aa72f55f8cb2bdef0d)
(k 6 9 0x2fe2af521e8ac7c0a79ac555a11e5397e8fc569a26f05106479972f3dc81afebb190a75f8cb7b92b828693d4bf32c5fc7e1f0d)))
(k 7 10 0x27489a0a92a1aad31c53926b926445449c4d2556853a1c65a3c5694e6388f43a4e1aa91390f536b254653420d5f254e83dd968f5488f31d3216e3d592a312b44d5e25f618f9ea9d02e9928f65aa465a66a261)))))
(br 84
(br 95
(br 83
(k 6 7 0x10d2571b44c8da12425422657b371358c850a04871de1b0f0fa4391d4544e4d30d3c8778d86f26c569cd3b1f)
(k 7 11 0x44936479514e42688f34cfe3e24a379929b5ecdc8f8e69b9dc4745466e4ad25a0c34d228c8488192a6cc35081fd372b1414dc957af710d61919324e6233252830d34846cfa4ea2a86d0420355325419fc949493f4ae362561a1353ac38f8204a3c367e8d9154ec9486c24aca8e25698a4a5d4e82ac351540b0d4287))
(br 100
(k 7 11 0x47cdc0bda7c9d374d91547c048da6e8ac7c578a2a6c8fa089ba6c8f84c4c1de8a14d8cbdd1e12647c4d199bb2c4267e2755e13656c4d2f47d0e26c4093a77a388fa04b9c6c4391347cde9d06950a768fa3e4e2364ea3c4bd398fa6ccb4266f25)
(br 80
(br 138
(k 6 10 0x65d3d434ac63a1229a9ccad4f1321a30d5a1034d186ad11e8999631e4a4ed4e5dac87b1bc9329a815cc6465a1a89a3f0f)
(br 132
(k 6 8 0x12b4bd394a431d5b3128e5398e658b99bc9421c5390f1bac85d7b947272aeca6263dc51e6294c4e1f0d)
(br 156
(k 6 12 0xa7405253697b054744aebe14d439417bcac63c4ee621c2a9bc43a2cc329d6715d2e8693688f2ac143494f1313628c3fa6cde134551751661bde6e47c8b30c3ba9e1f0d)
(k 7 12 0x1ef1b0baac9ef0b44c44ccb4deb25c94f190ba7ba263de3287c747b8b995a4da331b08f29e36a344c2e89b3798645bde6e14f133de1f0d2528e8a789937475298685d8c88f29c771962373753c642533fb982f573273784e9ecbd9ba6e4b05))))
(br 130
(k 7 13 0x5e9267123a5e93a56cc426ea726ecba688156c646584e66ecb459312733713998c3d4f0d14e6189ba9d264a50d65c0426e63c749cc3449d1e3ba76623892b23b278083de169b1473b94f2b095d1d4f1357a0618e931dca726e86a029b5e886d1c4366623e56f710d20445cc67284919a8cdd966f)
(k 6 8 0x137b3a9c2f68acb2ce8ea2b1f282848659264f53c4c658cb13110e994dc4e8213749c4c94b2e121a51d2269c913a8cc489c254f0d)))))
(br 78
(br 80
(k 7 10 0x1194945b9ee3d5254dd0c1ef258ccac8ca1e1dc8728e831f2a6638a79ef1992c4c1ea5d8c89ec7d1387a9c4953628e8fa568761afc4de528a89e9ee850859bc3c92afe1a22aad1317b90e5ba149f8bfa5c962709)
(br 95
(k 6 9 0xbd17a649cc20d7b1514e43d6f030e68a91f819c417b099285193151d06bd4c91f46525649848a8879cd4e29c4387d53c563e0c35694e44e8a7325f157a84a51f39a9e0681)
(br 100
(k 5 6 0x7d4945b95e8109b5798481a2b1f08fc56825164a1861313)
(k 7 12 0x2e44c8f75ca0c44d6e5382eae5066116e5384563e7aa1d132068a92530ca72e9eeaf2061f4f58aab506811725e8a37a85ec34439463cbd5361e55d10ec325441a8e3e040ab4b98f86f24cb75e84caf463205eb4112f4c57b0989821b45282f5409e51353c3c5784dadd7a8193744ea212530889bd4e3095c87aa06832dc89abc8190f0bb277aa9d0305))))
(br 132
(k 7 12 0x2fc21653371473dcc21fd0a143375f83090aa120c21652a7142bf87c34498c921e5f992712c5ea234ad26f0d26e3dca7328a7479b5424c451e1a9bafd0528e82ac442b24308caa15ec4c898b1286365c8b13d42861acb0b1286724bc86ce4c2284bd18d0b138789b08324c9b89ae592af0f544cf2369132268330824a17af59ca2a8350c4e0ac7)
(br 138
(br 99
(k 5 6 0xad2c4990b153a3480846a9c9389c14459ee53857a0e26a1)
(k 7 10 0x7a984834141e61a89c3c7aa0a44e1eb1033c3e3e0f3190f30f5391f44c8d916a7328a70da45c9c37bdd1ea108f92b247a97a21abd4c8469b4791948f50afc878a3c7d0f5090f16e8d324ae1dc7b843c663e3de2683105a38c943d6e44d2b7ba6c174ad3c9138291387a9d0223453c3c3b96e539eea13244d86d22d4220d2a611418f8f764a1572af))
(k 5 7 0x14ec70578fa262851b5385743461a824f4f553a055f0f24a47d1346d5ec9)))))))
(br 101
(br 90
(br 86
(br 64
(k 6 9 0x999f9ef0d46439a068987318c39c4d0eb7262b492541486a26879cabc81a26a70ce0e6874163613c8da3286a1e7e086d449eb709ea70e6871254e6a68d99e2693)
(k 7 10 0x10d15139a2a4bc6c3ca644992ea90ff648f74c88724c398ff0af3751a24c6224a70f69721a44e3625f1b14e4b904e69354cc48a89325e363dc794c8970858da4d53010794389712e338673da4c8d9090f284c566e8732849a8ca5a128aa1dfea1))
(br 142
(br 88
(k 7 10 0x26ea3033d64b74787d0fa8f1ea95a34891924ddea0fb3795a1546631614ad0a4494e1134cdef372564ad0ac947aa486a3e3bc2a6c239d4457ce51220c8f1ec2a9ee579bca599e5611e551066119c738ca544bd6e1f6894ae3606b1bc5f24a161a4dcb710a3a9373d4baa739840cbb190fac905b3e8aa464f52ecdd1e8b)
(br 80
(k 6 9 0x9ca5434a2c8714628c837b831d2d0eff043bdcc221d0a3dcea0c73744881887254c254cfc2e8ea25e8a1eebaf78ca3c4988710e853189323c3da1552266874dc43cbc9bbdd1665)
(k 7 14 0x468774bb241bc753252e3251ea90875195544d2e5b87fc651e992a21168f46e7228c4994647895a8945921ee7722623cff7b88b1de1e21c77a5d440ef3f44c8f20ce53208ba5e8f3fd0fa8a3623dee4b2367f9d44991ec954cc446d2e0c661468a34283dd1ec912f3dd1646d26752966488f7ba15524bd1352ca5bdd3301)))
(br 118
(k 7 14 0x40c4d314341294c52f034263e4c5558b85cc5c5cbdcff3c6328326204b94e8142d06261428525c50cde1a12f3dc43c4d029722e89d2ea226442a6e2e696a18489aa3286a54848a186a1c848878d912a378cac434c21471f788a723f0d1f6a5c5d03390f109781cc5098f9414c62618444d2e818cb244ad2f8c8a352d0308740ce63e28c54c774bcbe362848109740dd46485392f453d502852662701)
(br 134
(br 149
(k 7 16 0x2128511750ce4a925c214974e4992a6cea316e5462ea3c4c4295244c8f4bbdc2a497456b245562454a90dea320c977bc64285462049281e4eb454251b42a72a1ac84a9640d259a6a86261464b965ee46c8ad342cce563371864d54d4984ba64a151833a0cc358883042d35fe9aa8dee57cafd444b88149d36270f0972a5ee2850f45e7305142103594a95951ca95194743e0a30c40a6a47eb2a3a1d62f1)
(k 7 13 0x7b9dcae92e2c62a788f12c4ca204f13b9ea831478d8f120e3e25440c14ee7ace429e368f8fb328f71ee82c6cef010a1206528da3eb383c9031b829ee4d529132589ef61328b9893b1a87053dcee3c42a4611527998ac4a6a6a1476b9bbde3216240cc5eb0f))
(br 166
(br 100
(k 6 9 0xa923739046c647ba27414b88d519840fa8f549053dc8f283134ba044ae2af10814a91945444cfaa9478f5465311b47aa3546b1)
(br 135
(k 6 10 0x2268f9132c4f19a9947726a8acac106b120493a28f12e42052e4991615f4b2c4f741d14ba204f11e2b946c645897228a25ea31911a3ecc502f5)
(k 7 12 0x1134c4a29e3251f68f88f20aa0a06263ecee7ace423493479fe46c4d69652e2a8f5883198649d2d022849320a2049389a5d7245477c15e24c489a32b13c44094546d4278c949ba365c9e3053a87fa8494a36b1069544ba3ea04498a0c4d514552eb90a32c62a46e0af12ccac4ad0510540962f58b9033c447902a29fe2bcf75c8b95152e819e32b8c8f72e4f10da47972a128a1e247cacfa4dc8f7aac62a83)))
(br 70
(br 174
(k 6 8 0xf744c5cc148ab243254621ec99790f82d848da1e89a0a3c64a890817d864a04f192882c3c82c6e027707ba2737878973de024959319)
(br 182
(k 7 12 0x3c481538c94bc0d1b2029c8a378c3c1937524932404648ce819cc4c4063687c14256b12e6c21f632482b19c9011dc51964834cc5480830ce48dbc5122bc6720d0140881404f15c91322e8a8f181a2c89abc78a8d932527208f2e60258cbe2a44e52f5)
(k 6 9 0x3250146c47d2b64c3c44939338854e5931311321cce1031741881a2697112a364c940ee9925697ae6022e4ce2c4b94184ac94479732b2027764c543266289840d161e4a42c50664cbe2af5)))
(br 62
(k 7 10 0xa5cc489cd458a0315236324f73c61e4060a2c51f4ac9a88797c062b610f18fa3611eb128281898874dc8f8ace43a90112e4994c4b9272b5c8f14494b4bd0527295c4d022124ad2c84cbd052831364c944be3e43d2f3de362734f27289898b11762a1dc46e036123689ce60a2a4415134ba04c913940a02649dc3c4ea415928992864cc513455eb5d)
(k 6 9 0x8da273904bc4d733508f22c284d25db08b11a4b942c54404c92485ccd4bb1923251d720eb2f415e258482ce50208f2aaa482a32812e60325043e6e97c6502f5))))))))
(br 84
(br 100
(br 75
(k 6 11 0x2e8fb254650f0f284c4c8ca1e2a70989cdc404e62a67d8987349c6c0fb53899250db191ee84c4cf68f07d4541c6133d8f89889a75212819f64af10530a644e4a5da68299767a14d0327aa2c4cfa81)
(br 71
(k 7 10 0x7d495fe8d95323e2e9212c63b338489f9bc9faa27d12f9ec26273711622e322046f99a261748a8312af099e8da2a3772335d8e9bd461b442c752717113a588b227091f66e4052b27ab0a9b19073a9c4cdef7)
(k 7 12 0x1dc40c531dcba40cfa8b1378488fa4a8bcf52b1ee848b0cde2e6537837c5d2a2f4f11e22b88c9bc5732cdd16a3092bfe8e2828498c45c644fd1b3986f51890bfd1b31c942827d424af139b93344d1b3fc92a6626f3d51626818ba6c19612194de2144d8d22f9944963645a062e1377d9cc811f692bc4ee93)))
(br 86
(k 7 11 0x26ea740a6c21546264814dc3c4854e242772368489e904699fa9d26fb1fe40946027c4e2e814d88dc5d26a111522a8ca2751132f71139a9311c4bb093994728298cd48f87344e6a998d851919399e414cf6264ff1386850505849cd2697)
(br 58
(br 120
(k 6 7 0x84a4b3d2334d061d666e8fc3425e7a92a3646d2b86d1c8fa325e8859e92b27a711469ea161a1872b18653c669b0f)
(br 75
(k 7 9 0x10544d192264ac95c4e1e4f51d21f4d8cd14a287126612233313987929aa293d9cc4d03372324e42e8fa9b4260a5450928e9b8e9555048ccc66b1b0ee272792a68bc4e7a1270f41656113b5c3d054d92b43e330d)
(k 7 11 0x84881a29ff3d08b24c9ba089b8488124e2e44c8085398a8c398d29353c344dd1b1b69a1371729d398684d9f484ae487aa28491d9ccdc0e293999314ae1e24c98a6e730d37c141dd5e065389031708ed4501329dd261264599438cf48ec654efb084c4d36498879091e4de9b28c44d36af8b837a8cb186f9ba6dee3fc8520484a4d4ea1)))
(br 128
(br 75
(k 6 9 0xb92f49291f7d9743e8f72ecd4258797d8651f68c9747d9aa64829ee43cf79a882a2c7320a4ae270d20a89ae68e6f0553287728a650bb1939972932320f30f0db199a9131b47d8290528e95c4e1a81)
(k 7 10 0x5351d23af70c39a8f7504c329e9a3dc136997bd0444c93a2895c4cd2a786886a2cc306f49a9d430f1262e8fa21ea78688129d4251cf744c94a570f37c1411d97a42651e5262429aa064868a654654efb))
(br 135
(br 30
(k 7 11 0x28c970ba37a2c458a722d46b110a518a33f9351e23297442a727b9bd1621a714e52ec311614f0d518654750d4ba644ba360d29090930c9920a69a89c4474e2a13283ece27723642a9de202ed5e7a712157293)
(k 6 10 0x9526430d173c9424c8426573710b17256f737a8c4a8af1430942a9c9c9034ac7baf69a27a86ce41e4a74d0e6298f74f5865d408771027d4ca5c2848fa5e361dd173c8434ee79172a10993b9961293))
(k 6 11 0x212a708961abc9723c25e5867a3b9747309e8daae979961293099a89431911e26f09499094b94712b0d1154a91247cdcdf05058a42654c912508a1578b3a6f2128526264b0913212852efb))))))
(br 87
(br 120
(k 7 11 0x4ac3ee1e0eefb17264c952b8a876c7d2b86884c3ee68314732464cde360ea630de41a2c22d1a76b263e18c53a2e1e21b4121b090ff509932595a8c10f9e9da9744876c6c9ea1b0f22a9ea1b2b50b0c90895cbe4a4ae32053458fa970faa7193250811d433a34a39752e1d54753cf44b841c868e1129764bb63f03)
(br 132
(k 6 9 0x28c30e369704dc34f21b60a7dac44ad0f4bae40874dd0aa35684950ead26dfe27a8526d72c90ad3c92b43cda4ac79092ab66e8523e95937929b5fe0fe27ac9459066d13d95a1e2273d64a1572a1)
(br 138
(k 7 10 0x8794730a347d9e4878ad8ca844da327d8870da8d2b54226c9d8639ba4a8d64bfc3ed2a28cf23ec458c70f12a671f63fe1e28e6e59468ad24a8f8639b8638da3592570459061a445906b1a69b542106b14a821e6da6a844867ac9428c940c8c992630e292c4c485ee22c6358a151ab9)
(br 144
(br 66
(k 6 9 0x812e4234ae7f88b9168d5c853c0c7ab0d030f0511e48d2b850b0dfe1748d5c876c5c9ec3d012b502fb0c626ea32b90324aa37f826e9b76c4d03408a9a6689d3489cf572c9)
(k 7 11 0x8187c0e7a5d11b206ff3d429e1e7dd14ce64a349ca0223592ed1fe40d02ad11a509922a71330d2e324a12029298429e3264c0dfe09cc5d3741a841ee834d9849ea2e5b94f030413d8c911625d16066190f464b1cdd069740841a8441942649850307dcd53d496061034d89a5d726d))
(k 6 9 0x7dac458b248788b234fb58845a8c8798d925711a81986186791628d7d887cf414f3715afb8994561c354240c4dc4d9281)))))
(br 81
(br 120
(k 7 13 0x7fcdd1f1162ccac959170f0758f8ed95a1e950758f9254250d0964954d349b41a4ceed958429d422d2b36a4c8d87a843e845c3d2b5391b43c868fb2b6192b47c1b63f3d21e4de570d84ac477883324869da64a6c84833a2d4221f413b41d673093c88b425933d8f8869934116250b0c8d88f9e61aed0fa4384b90d4f515514614397539508439e4c942c2656bd)
(br 132
(k 7 12 0x25c1063cc343cbd57a990855e8da1ff3d434f2b112e498ad1b44aeaea99399b9bd630511e12e9325249c34ff8782a90b1d12b194c22a88f1950b0d12b1a54e6d0ba7f82ac74cabd097174933287f7fab66ea1125b084d946621954210a46d37459749e9b56244c899944dd264dd0e4dd0a1e46d4bc6c2baa5d85574393792bfd5ac9)
(br 138
(k 7 12 0x468831bcff308f2bd46445ad68b88b0f545dad174687b9f54525ef51eac345cf223421e8bb59e6320fa792343e9be0ab121e12cad9b83cc3d377f8c345c45a9c21d86ad3288ca6ea747a847ba6e26cf58b8202854dc6c92bfd7a4955ac9)
(k 7 12 0x2b5174348d831bdca739879163352bc3c45e36c912e46905588339ee53bfc8f5089ec5ced648ad0f71ee459966e476524d6367fc3c8b9253b55a3b48dc94196c2615eb250a414f50c9468db4d0a730e1e4c5933d1fe538ff61ab43fe1e64a0a7aaf48087f98d5a8cbb4f321))))
(br 86
(k 6 10 0xf51f41f4ee99324f315047d7a733c893112649b4155da798dc842f642388ca1cd1324e36868650ee794c879226710f224d1338c6d921b53715389c354309)
(br 83
(k 6 10 0x45445843d87218da1440a2a17a4126c9e9da5e9ce427902f6429387826f2b2e8eb5924ced50c24255038f84ac6c0eb3d8fc0e8e414951867995893073379861f526790f221b6b4aa061ef1)
(br 91
(k 7 12 0x509031340c4097a4585eae526818b919c44d730f226c93684d8ba36d353d2f4398aaed3cc840970f233010d6bd4c88f0dab95089506d5ca85931511d43d126484dd2689c3d322f4325726d50c2440e1ef1)
(k 7 12 0x4841bcc24287d3d4f264c5430d1d126619d4839b86f4d493879930923647c40e3e679c89340cc39588ac7d0323e4ac92d8e5f09419923ec49c24c387bc4648c99e8c94697a21e6f1011763281234c90bab59922064aa13684c9270f404c90992161a368991b57aa18a82860b2b1270f09e9b542c984849c3cc921e41884cacf649a85e2b9))))))))
(br 86
(br 84
(br 80
(br 97
(k 6 7 0x409dca324c318ef9f93f4268e425da49492d5c278f3431f65fc6d021e48da4a6906992beca1bbd3a87)
(br 73
(k 7 10 0x13655d2f438ca22e1a50e5b16b4b0aa2d6733747cfc1dd6a26c771da5a9f68740877a4e8b96c575da415135acdd1f1b2268a855909212328294e4a1252e9dc14cd2877da7425c772d66e25c778d80fb978dcee5d25e8da1d3a41489d2c1b48a257254bced2e95d2263734cdd1f09)
(br 81
(k 5 8 0x12f092d43f92f1b02ecde1225c875a88776c347797e4d89b4b8ef43bfc424ed2e8d28f)
(k 7 12 0x21269286872364e8649db1384a5c8f864c24ed1035d899254dd0310e4bc4df6af1da7d8fb26e7dc96ca232631f63b47698e37371da464a621c8131df7259984e51d8088113f298c6c792bec8d9eeeda187b232848c77dd6414e1a0fb2ea1d3a2133711b50d0e3fbed8f47034a1d3a47b24b9a2e236870a6c7435f68115d4093747bb6269b))))
(br 95
(k 6 11 0x80992288a7408d27313a2751b43b0ca30973894e898970ed25cc68f11e4b89d53d0ce621a0a7434e85b1dd2b8da1d8651c7c1ed3221ac31cd0e18c32c4c3ea8c9091398a02734baf42054e4b91f03)
(br 100
(br 73
(k 7 10 0x7721c3b90f3f2bc4051345e7e84a3c204694241a65efb43a7440517aea2a1cc81908718491323c4c4699f95e819c857aa289becb1a26ed2d4194e30997cdc45c206423ecb54260b37239130b71f3bd0f2561ce26ed0809b51e26f594c502b508ad6502fb4392f1b)
(k 7 10 0x24afb44c47a3e77a26207133bce697137998818984c637130739b89b95c970c6878dc057a3b418e4a18e6f330f6318494ed4392e638dc4e3e9b13721c5ea5e26202852262164a80af5361da849a51ea3))
(br 90
(k 7 12 0x29c44cb681843a62511330139a3c21c768f7138f90981a5c8fa06455254fc4deb31b11328cc50142a8c2a937978a713f4aeb251c7c43546ef16520c4e3602ecdd1f1f04de7f1b51a0aa725e8689fa3ea78d94b4dd1f139892f036a3d0f3f14b92a5e550868f90b1b8092f23e89889cc46992a5f3f1de4ae329b9f697a0a26e414c410ca096eca16e628789c6d0293)
(br 75
(k 7 13 0x50c8091b289cc38a868c892becc6898631db134d92f464791de870c729a36269db13399471f092a74f60ea9b3183b61a1c53a7b89abc7f9193ed134c8c746440450cab2163becf7032b2768ac90d31e8f13989130c746ca1a36979ceb2769fefb9084be36fb1133ec14ff3b602bd07157897d050522665848105217d86b29e27351217d8772aa631f1133be828291332c263608ecbdf6829c53a93)
(k 7 10 0x424a730c810c789c0c43af446c8c8b69d13111f90c6d3a735388521c1d4e60a23b4ae851febd43a9d46204206d676c7d370f12f4c92f25ebd4d87720a8988e9ce42a74bd262751b2bc4d42da758613b4313a42c6ce6a70c73d9020e6a744c31e27018fa6cf2fb))))))
(br 90
(br 64
(br 156
(br 87
(k 5 8 0x1132b68193797a0ca723e8d8fb978a73ee0a23f0d28e5396f5b40c9bcbe2693)
(k 7 12 0x4550f25f1f0f597c4c86a4a8f9034bcc72dca789cfc31a7e4791f3d515978a13d4988d27aa4e0a0f5768d30d54d7e23e7aa635b10a691311a52629f2b4bdeb53106c7053a4c8f20aae2667093ad8d210f1f978595f69382847b0c735f88f88629c87398ce19c872da4c16d26a10fb2aeb298a16271b10e538c34784be6ea5c7c81c150d988d21868705f1dd1aab29c2ae268191f61a3dea79))
(br 138
(k 7 12 0x7dccc99cdc819272b2924adea81c4c4e88c8a6c34387aa06bf41881a754e30c93a560c78cd663f51106f74787955d0c4de027d8c37b97e24c1ae82691576d898870e6a723c89a4c5391e49c64abacc6c176b28991b274a147d035f8c320d137bc94898832b91f11ef52bc93a889ba0c1e55649bbc106c77ac4e821cd7f2f)
(br 168
(k 6 8 0x1a489906f52369311f3d686978fb3bc93a97131139a8fb44e0a19deb2f4993c3d62621e693d51fa190f23e1edeb139786914e7725e4fcfb8287797ca789a4e3673)
(k 7 12 0x929f4f511fa5a5e7b9031cd7e13c7321627311255fa020932790f53c4c23e3ebf98924868bf8f887afcf78c89aa3240c8598d0e263ed1f107191373b663139791321b373ed192265fc0e4b811134660a4ac42ccd1b293278690d23697c4c47cfb619a88fa274b047a7f0144cb633c9c12f52e7e93809cc34a5e89a143e8b729cd257c0e4b69))))
(br 80
(br 99
(k 5 9 0x1139ca5eaf15e5d20a89a5e4b3fc9927649d2f2592fa39fe87)
(k 7 15 0x1ec970691e4c6870da5849cc268e76a0c5192e22a8490986807337b4c75091471525e36634392f22a84c6d266514d8ca3a1ee8321c859280ce27a1cd34d07b21c83a1a6f1d8a8bf14621d7f2584bfc16e4b98c773d809a1e9a62a634388306e4550e829dd269d067618ff2dc1ea45176720f582ce4751761293368b702dd0b3f46e3b6945445c7221c2a8e4419f9378dce44765e9c8ba12f373ac24c68f))
(k 7 10 0x237131eb05097576370d455250979cc9377893899ea9926e2f91f9290623f2f3dc61afd3247d923d489c0c2f91b3b6271f23e47d7e47d038991347ea25111b2ae264791328b24c623c8344c8f8ab20e269963cc40e6774b8214c71b49839a2a7b9dc6d478a30ee8f3c833a372f06746d86bf186f710652ce63d51d619e40f2834bc41c4e3e81b1d3301)))
(br 78
(br 64
(k 7 11 0x3251321c7a9e4899267ac144bc97bd61e4d6368fafc186bf86a261867944cbf8f9267ac9c8c9924f5353c897beca7828464ef570e6b70e6a75fc0c92892b24618c329e7b19416622acbf0e6fb21ec31321cdf72f7ac843d632828c33d54226cfb648fb414ac9eb190f58ccbc7d877d3586a1226495137db250e1815869a44e82fb1dec309b2acc31ce9aa718697bd4f229c39a3e819f44dd8697bd57f15)
(br 80
(k 7 12 0x1250873489ba768720c932873d494bafb02ea3cda31b0c648ba8ca0a47ca0c4c77a2698a3a458b85d087648451756e49c7450cbaf57d8499ea6d1fea390e6361c841761a82844e6e5d8a8b724c44e2a3ee06690b23690334b244987b24d2e2fcfb8193d8a9765e16e893245f9ee8a85bafe06690ee3189bcbe2a24c7b1263dcbd2e41424ceefb819764b09)
(k 7 10 0x40cc6638819cd6e206c74c99351055b1c187437a8b78198ca2206c70735042ed0dea774c892cc48d88198e4a0c71d7d94593211562dea216f052fcab848ab7d85f98d861f60b7a59ccf22adee5f9dc7db1d3271)))
(br 132
(br 99
(k 6 10 0x47c7ac4c7a9e44c847ddb393c9633717a779eb0508da5d123c843a5c818f2993888fce562fb05bc4cfe3ec3c85d36ccc3c8795bc4d361b414cdb394bc04f456272f9b89dc95f65d3fd06a1)
(br 75
(k 7 12 0x22679081c4cf26311b899de1df1b3c87aa3f370939bbbc7da0b251258f91f899df1b4485e9553321126399562ac933b83bcbf369ccc61e5321571f1568dc4c1eb13558f539bbd92711ea818c9156fb4284be7a86c7c7fc0cda43439cbc8a95986a0b1b5eac451926174933b6360fb3890692a265316e499fced868ef1de319373ecfe81c95fe1b4368b72a98d1ea1)
(k 7 12 0x42a065e9e50507fc5d378f89cc5cf789921127173dddeab2fc18d0a0f2bd14e85878f52f60ab11174566e2ad3746d2516238ce63e1eeab0b11c6733724a8a97b1b89b2418cbd1762a10f1b15632cdd4b11e18d573917b1517f032a8653fc3fd0649aac45d37499928f368899de652ac4dcc68f42a8444c89a4c42a6c49536ff649373ec2e9b492bfd42af)))
(br 138
(br 60
(k 6 12 0x1425e95464bd4398aa7a90d043d64a71b95882fb29c3d4e62a87fa0c585f6735ea641ff4b8097a7d0bd53864c7cef8b88511ea161a8c3ee1a28cae20ca730d02af)
(k 7 11 0x154f51f43ecaab1324648ab45cc350a8c3dd5623f5146df6174f74151e4b96226c833ed42c702ec65054d9921fc86a0cc71868150abc2271b226af7d8a714f0f029c6d2efb5882271b6388157bec40b0d421463fd5f250ae24d1340bed9285))
(br 144
(br 66
(k 7 11 0x4095eed05a3b4aa778a73b45589876c4dea3d51329cc39baac53855902f576c3c25caf928929549bcc44d92b2371f4dcc63b90301081a9a6e5651d2ca9bcc6371376b243c827954b11e5560ab257f85e94c5963a6324e3624c5711b496b246e3aff24a575ea8157889a022864a76d648d9123fd431d102a1bd58efb)
(br 54
(k 6 10 0x2f50324aa13247d91911ea1929545584ddfe55c954264826eff1267faad43252aa8c24d2e143257f8fb40d02af11e29d562ac2866ec329d4640c7dcbd5ef5)
(k 7 11 0xf52062adea631324d9dc899061fefb3b4e6bd1ea3d47ad64b73fdf64c8bd7695440c1cc878fa06c323e81bb4c629cc3236ed5ea8c4b88f9f71b7f8c340d02af20a3d6822628cc7d03475324147ac654e3d47ac65da3b444e7239a076d4742e9da40a86f52068d876bd503a1955f6c7)))
(k 6 9 0x1314043b4f281186b121a89a023d47ac4d0341262808a7589030f20215e8d10d3d536794082aa5d62fb0ab2058620486887929ea2be3ac77da8428e36479562ad42589133ed02c9)))))))
(br 91
(br 100
(br 78
(br 146
(k 6 11 0x28434d04455134091522b1350da444c698a8bf44e8a10e5f94681d16c217b13a09845f83eca64daf4631dc3bafd4309095974ef26efb25713b288bbed1381c84a49265aca4aae8198df6f1)
(br 119
(k 5 7 0x4c4852634d27b171271b0fb49c8430855a15431d)
(k 7 11 0x4550314249a3c48461a68af24899984a1266af2ea6c81afc8b9055a931485150c70942917090a6d5e819154857a610af4da048a8630c69b2568194e668ba869b1311506350c744094290d153d2e90511d48686634ccf11354765f03b094922690c7487a2a849e290a27351214aa273d4285262a46515486068105fd3c5d8a88540e42a125e90905486662fd05484c61e4bf8189b899845cbc69afb)))
(br 90
(k 6 10 0x102205264a89ca24955589312665126731268135c4c215034a83eaac495393e91a8124af149bec4b87d2555620b1746c2052f1311b80c7526ef07344d0a44d262c484c4dea8f)
(br 81
(k 6 10 0x45d251562145f8dbb41314f57a6b4286b46d1a50c243c51a509ea4249ba2c80a26ed42895073929e28d1098d91580a157a9b0ed4491a425ea24a84a357a42542bf)
(k 7 11 0xf50854254223684a157a042a2e8715425ea9b2125e9ea3c47381afc236614d903908f540c5ea07334962a0daa111a2e50a50af6131307aaae26909e23d4bd28612ef0f50f242a4d334d830921428f29b1570310a5580d6bd90a15721b4854550225e9b4f48978a4df6214b90a69b4855ca844082f4d6855ca4c44aac1e6129c8798a830ae4849da55925535726327a8142a6e26af))))
(br 128
(br 90
(k 7 10 0x4e626f5227031399a905574b293126579258194525e89d45397aa3444d0a20a4ad5d2657c344e4fa8e87d1168d7a87dce55e2570d12b318c7256264adf71d42ac440a4a42925097a3665519f6858e88da1c18cca47a15daa10677a851ce49a8651dcbf98d2451927578687dcbc81afd137681e57e1e66ea31cc4dd4639d4c4bceeab0fb97a4e3a99)
(k 7 10 0xaf15e8d2f425cfab905fc0cbd4b8bd51a642ad465798ea120640d1a25caf40e3a43cfb4dca12bc7dc0dda24d0321e9ba82a31037dabe2a792368a89b1eb398992f28c8e9db210f257c4c7689b3b6262ac6551a866e3b4771324592176a6c508f2a787826e273749449a072b1424992f818408c663a6e273912b8e9da44d5e2e57a0ef2f81c85f685))
(br 135
(br 137
(k 7 12 0x36a4cbd3d43cc0c154797d8bd4cc5418d3685126508c61429b5ec24a08a11e54e264a18bd8dbb41e51b42a9e4229c5ea662a27239a24853d436956a1142bd84a8c20453498409e45ca5ca135861424a0a13390c6854dabc08f03499094d850d345ea657e5352b14d39c0d4e9d0f53597e50424d0331cc5120d653a4c97a72f51ea17e35bd6a2594086529c7a97e539cd622148705940a4d42b5)
(br 125
(k 7 12 0x4b8eeab12f485ea5ea2c4dd425e96a55c454853c4d24dd24f54e949284bd10af512a50ad47890a5097a2fdea9da198c4868616a779793d1032b26a2e643431025b5e3390952e6421753a7896b2f45c0c3b915426563c66a1c66e0f2af2d4f19c9153c45090278ce67a1730907aa048e204a12ea069d102b51194d70284a8af19786b03b95606275ea711e24093a9529c2e97a4eae64293)
(br 122
(k 6 9 0x274a124c1da852e642848634ac2e643434ea6c5093a2c56aa720645a125187d284992056a264518e75b07728c38a428b4cd0d3abf)
(k 7 11 0x9d115a69dab51e29b04ca74b5a1946274b512aa3508990813c516b581afc788f14994228ca1146458e7034e840942bf2c56aa723682849834bc4b110ea151d6d4e14e84a0a93043a854ea395895a845e83f8693ca8d43535f878a6c2849a2d4ed4aafc4c5e22f4e6204852856a1e43c4f2bd10ea151a9e870d))))
(br 142
(br 80
(br 90
(k 6 8 0x8521c950959eb377797e6313a328791dc962d2ff194b27b27231c69438f6296692967d99cee2274b1de898b3373ecf293)
(k 7 11 0x15f3715efb0ab266c718df625c225dea32ac243bd264d91e1deab518fb578fb1f709639e43188ba12ef5185931e262acc77da14899de4dd151139bc862e4dd190f23d90e42a8cab539194de4a0a39bbbe120ee852ac9312a559264b0855849b24cbb15063a5a0a5fa3617477ccc2ec0e5f0915340e5e216865969a26c932ec85f69d))
(br 88
(k 6 8 0x11918efb3d44d9f6af1168506377863899f629c3198f133ee06254c712afb5782c8fb4d11685265eab5)
(k 7 10 0x12e72b5023c96b59c9133bd1922677ad417cefb0a72fba89841de5f88b18c97c0df7514e822c634ebee12712267a8ef8297e25c7f93744e3624d0397abc40e862f503b0a75f721089a4cf540c81a27395a95122651ad4fb1f6898fb44e06ab3087dc241e5137d8a31f7035fa74e23bcf51eabf1137a8ab8189d49bee4299)))
(br 149
(br 44
(k 7 12 0x46a1a812848690d7da329d1da51831c951328d3a2e45ca7526464fb578fb154b981905172fb3b49d7ac845c8714e8930c62e52681a5c31a0649a75f6274a340d7e0fb92bfc1ed2e4f50ab925e41449bee4a9d50c242731341424d03253e9054d450a13254e8898c681877d055149a04a115e7aac69a285da2121a672a1226f522628d421f73958abe1ab5)
(k 7 11 0x4549d1154254629d094ea842e62a4ea1277a5c7794e8d9722851b2e62a2851b2e6122e453c84448e249543094ec148190910ab9498909025ca4d5e1426325f032068b1021e4e250a4d3afb13a2f48a9254e89d84a8546bf0af3d4a18983d5029d0d27aa84c61da8693abf29c4ebbcaf1def55188907784a844292e7d913a5a0526b5))
(br 125
(k 6 9 0x57a5425493578af0ee1de1a933d56a8108149840a4d5e891ea819562d5269916a49881abd02425172368bc35e22128d2142167b175598ea1)
(k 7 11 0x2856b050ee44927a1a9ef13d49e9120a7509b4857a812e6b86904a2945a5a1a89063a8481a0bd56a24c44abc8da1a5598ea116af582c4c284853d52e22681226c746c2860b0d3d56a28d2149486c6c4988951c5de2ef1ea81a263d486af423556a10ef5ebc54621aa111340bd56abf)))))))
(br 81
(br 156
(br 120
(br 119
(k 6 10 0x14f6b9ea2e46c7986851e3f3d22e1763f0d84a142ad129312b8488d0d26d4260a51c85afe1aa10c347e1a8d834a8a794ae2e0739ea14b128612bd)
(br 134
(k 7 10 0x9ea9c2128dcdd7a9b09bc6c4ed172750afc5088226ca122471848d31f26e5f93725c44afe3e63049a772b05d50a2e4e8b8368b142943091a63e8f23e47e824dc49a9c9bc6c42a762fe8f1f84829e570f0d25ec9cb6831a161221cd31f76844c7c1da8312676a9cd32b26e8fa6e2e79)
(k 7 10 0xafa08af40cfb6d081ac4fb5d2f42249b468fa22caf8187d234c984c948590b11624c6f81dad4e92889162389928d1e455a066d0c9478974194e8584cf419caf818af8b86720e1220c87a9c6d17e6315e34a5420e7a5faf4f240c3495e58d4b4dc5c1e50638c2592ed)))
(br 100
(k 7 12 0x8acbd0f4ad271165aa13371168ba2a4748d1b6120db5d3b4b527a76a3b17426c249442c251711711750c267a285ea6d17e184429c6c2ed559154242fd7b253b6371f24a8b895a7a7a97e8d8488f2256a2d52a22e84cf48bc755228458ad42857e7a8b12867b0927b173684b97e84c6d7b13)
(br 95
(k 7 10 0x184ed26430ad44c4869db011c63ea914e93876aac90ca63e06954bb603031274dd16f521246c768ed1dc34f210530cc4459c43f9170154af49b884cde8e49422c7b9bdad092e83dd3792a1219ed65d08b1b4a9939ee6f478369bd56a1)
(br 90
(k 7 11 0x24e87a9c8090687c7c4363eef0579435924e6e4d49308330bb63e10d5092c4349e50a4e2621aa10a19ba4dde8908fa354d8d850d351e4dca082250f0f57cd43495e509bc4dd1e93868a0c3423d0f0176cac499da4c82ea3d42f5)
(br 85
(k 7 9 0x893d45064e12689404f59ba3c379da575091eb41282edaf9571eb151120cea17ad051f1f26224e4245d6245d42504a0cd484a2e45e8293448939b47d26450c25eb13058cf444cd50a4754224e2262f05505261550913284a5ca0c9deaef)
(br 130
(k 6 9 0x899df0911e10936c4d0d5795d45d092126f5eac40d26d47a8438a0216329818711de53cac9b5e82125d25a3d42a9)
(br 135
(k 7 11 0x3b4bd3c91a7110653ac44c94e84c4c3c8a976c049593629c3cbb63e42495a9e271b0bd4d894a0c8d13f40d4e46dda798f8504f2a90933ca9c1628d4daf62617a797a9cc44e82264b1418892121ac8329d0ab146826d53411525897b0945c41936ed0ed9e9312bc769a6562bd367aa9cf245cc329c8994f0914ea913629d5229d1316d9b8bd8994e5d84d1d430d)
(k 6 8 0x224f52126b17a959eaef2d68312545c41c24ba37a6c1092e897599596b7aa9c61a120ba348be6d53909405528f))))))))
(br 146
(br 100
(k 7 11 0x13a9bcfc10a7893b37578a94557a9b0855a82e9a495a15528f01a5533d2251e2f5150855ec249d1fe25e36a9152f14dc7c5e8a2a12a94785ec9c5097aa3a3e978d956484a1106485454daf53b131124693a0ba76aa44ebc4d2424768baa90de9d5084b916a92757abf)
(br 80
(br 128
(k 6 10 0x4866eff09ba965d1a55226ea5c756a8f156454a90758ead51f1922a1d5529b1ee8a9373fc34aac8f548ff22c3aa3d6abf)
(br 142
(k 6 9 0x1137bc649f8c231cdc478bf558874dd0da2aa424c6f174754793f0f79bd15fe1a43d98493a97694ead42245497a7fa6e6e154675f83de6f2b12e33afddf09)
(k 7 11 0x424b52f4ed1daab232ff0ba76bc426d521d6122fc84a8b377f890c15374e8ef21a8dafde34722a8485161ab54845166f097f87f9b4ed1ef152a4515152ea1ab521b09478611a4464bd41d148cc542ac849b8efa5c253a3b43bcba1de694ead429a8f499daa3c35e32b)))
(k 7 10 0x2fc476623fcc2b517e98c245597f210677797e5550624d032fcaf95bc41128ca0cef5588b47d014250307120d3abd5f8bf5047797f015aa642d50517a81afe6223297262b52ac819555057abf2364ae12f13a8bd2329708ea4e3214b8ea149395ad4ab08f22c7511e3d3484d9fc8b5eafe02a9)))
(br 141
(br 100
(k 6 9 0x11b152a49d2d4ed05ecdd36284bd5f91d12b8ea156a1529b76c044eaba5a846c24b58a834aa4ab25c25d524050a9b76c7c24cafa691d42915274bd8488f93142ad44ad1950aa44b8854daf5db13)
(br 128
(k 7 11 0xa730c99232ed1194b89911e32a866e3bd37558469322ea857f15095cdd0a12a934c91d2643b6568550ad429e1e2d44da866e5157e136a12d45057a9723e14e8b5eafe8e464bf7f88725c82834994b54166e8792ea7498958a14dc3c50c65daa9)
(br 135
(k 7 12 0x12650a9c53bb49596b9b9da2125a90a54cfc424ba76926791091a5272b538a93c5471521e5e2bd13751cbaa15fc3424d4e15224d2aa7988fa2a4504d2f14261a12b53bc44254f2176c7c1425ed4c8496a63a3842abe6a2645492f0912e21d5250ad48ca56a749821553410a74995e5ec844da3231a7e95a85db13)
(br 142
(k 6 10 0x5aac4539525aa127ba8450afc548935ac144ac54c14bf538b117ea15a9db131262428ac5c8ac25422c45cd26a15a84de127fa857eef)
(k 7 11 0x9ba6d1f12f130a13c61abf17a8f9de2324260a76a84538af9a88fa9e8e768ef28276c9c499db17b9bc48e11a5a90950853d65e30d20a5096a2d4b128ea6a862a435e2599b8f11521e2b5778a953a4c2e88497453a4e1a3c5daa110d84a0a175053b453c35e2bd4b88a85d86a846191528f0d84af57f2b)))))
(br 100
(k 7 10 0x1152a49d45ced2d42571d5a9db011374584ae0245a3d6a0a13697b3784bd45aa2a8489d4848e95647c26c222b17106b527a7a97e195361b48b47c266e206ed10a388d31503c90a831c67b0978c7c559054ea8a768852bd1f40cf55a85454538942f51424292f3d1daa90859b88199473a2af61313)
(br 118
(k 6 9 0x50aa40bd4b942a989c3c21e4b996264190147ad47aa0247d01818a15a85ec4c2f4e647c055208394c7d1384afc1a61e2fc849d484a0e3ef1)
(br 73
(k 6 9 0x16b2b1e29b9564056b1f08eaa62e2a49d2ad322ad050a923c3e120cb0f4ad4113aa11327ac056b1315250917425e223b094556a20b090e6b50449f612f14b8b54249740556ef)
(br 46
(k 7 10 0x9bc3c589e2831e2bf21e5f84d8bd89c3c4eafed6990a98ca0a87895bbde31722a329159588f3be3a44cef82841cdc5e9eb138789923a693d4bd09d33a857e4548f92b5ebbde30926e8f94923b1f778f126b0f4048fa6b1d8c878a0c8f10613aa177c2656404690f6a15f92b4750126eb10a18a8bf20e1e5156d80dadeab5)
(k 7 11 0xf122d0929ab515634a741219baae2e284bf849454dc579ea81d847aa26855ac748797e47cbd9b9133bc5097abf23e5ecde1226f4d17e2151f9bc756a2131f16b032f4e61deb517abf4e812d070910715042ad62a0839ec7e12ef78d1c4756a789138492b1e24756aefab84ae2af18f8bf0b578c7c1e56a51e1243c994ec4e062649d1132fe1f097a889aac8fbc55f35))))))))
(br 76
(br 151
(br 90
(br 118
(k 6 8 0x1dc8fa267a849c3cf58ca048ba1240e3e8c8972fe27312568788b23e3a44e624748ea1f5d8c8f54dc8b84a84479061ea554b881a0c81a2d7e44c4b98f63272a2cdc9cbd49f92b2aa1d2701)
(k 7 11 0x9721e40d7e8b13a63a0c459064ad3a8107b1dc6b21e89a2a4e8959ea4b8ea0d2e44c274817aa0d7f471f6405062271d12b43d3a8e9de924c51d106b98f898d34b1c7498a7607352969ba1e52cfb1eb0f4089cbd51550877a2695a323d1de4791963a847da2a3eea3018e841a053a93))
(k 7 11 0x4248e9dabf043e270976af42fc4291b350e65d458735eac4778778e90249aac4550649a324d48c9271d55b1c7d893878bf24c7a9f6898815fc3d569d13610e474ee930ee657d839bb4404e71f2f414c6b1cc92a75f70309d7d8ee17a7317a6535a4d2e23b1f40c87a02810fb1dc9b4663a93558bd44c409da55c0d7ea9))
(br 141
(br 95
(k 7 10 0x11526a21b0f8f97aa911d55a7451c8145ad4549425ec4c5e8a18a895af61243458c04438ee1dd2b3e87786c7c1dc9619602bd548a11dd3110251cee142819d8818fc34175167f9013bc756a2571f0e253af53ac3)
(br 137
(k 6 10 0x2f61e465f650a9c53a3e509473b57a971f6508fb54a6c408c78f942ab15610285538a15e91921a8eaad8e4e82e74527a9c1954efb2ac5390935a5d5224e4b90f531374392e47cacef11d47b1d6a93)
(k 7 11 0x1f63ed7b091f68cc54455f6c72327d8879cc53b0e3e3ed7aa908b21c977d9de2851eb50938e9da23a80cdd561524e9db1f8789d3b6323b42a63a2028eaa5da4ea4c25e9a4e9db1f1fe4752643d0176af5f7210b52ac6396aa1478a94d880aaddef7)))
(br 90
(k 7 10 0x932ac8f21a3fe3a80cfc559f66711d2a8b1c74ab3388ca0d1d2132b23b0143d2c3d8a7a568ca5c4798e935090d276831313347a264dc872ad860ef4120422a779dc0451d3b9b8ff8ea8506f708124f034582e9dc508ee6721a7f9d5010a29d51f8693a816188f90d3ba07311fe21c558fa070121a4ea3e81a0506bf)
(k 7 9 0x1ee971567b97e8b055509217d850a42fb2fd2f0917221290ae42e50990a9df648433a1313113a0bdd56851217d9562ac819213b9415ea0d7e9d1ee4844dc4c2f49d90a26977d87726d411ef1d12a7bc055610d8f8ff819d42f51f459ee2328b81c057ea9))))
(br 71
(br 146
(br 84
(k 7 11 0x2fc1756a5fcc44991644cbf4163612f2ea0aa5a4e12a10ff55d429d8b509b9ba96a11420c65d40a5c4aaae8652cb52ac82a327fd4c9b95682c6d2627f192fe070112bab92717e9d46c5fc7cab845afc978f98e860d295097c7d365d1098fa1e660849a57f3b3988dc9d1725c9d47e262131d22645e36ed0514381b8a68734a7526c9)
(br 90
(br 100
(k 5 7 0x1cc6b27299c144590a8fa5513081898854aaac4a93a93)
(k 7 12 0x750a2188c224e731d2734109d95bc424cf1958f713724e1a9580ae44397e2fd0621c7716c933388540c19d26a795814d2e55d0c8330c9ba969340e028114d8c8414872fceb0d9c8412fc751139f8f18d97424c3c4aa848635ca0cba9d06d1550224ceb0d958bf256439ee828c35fc36023fcc324cac9fe3d986499744984b9ef372fcc6639d63aa1))
(k 7 13 0x1ee8ea24c91e242a0264a54a7109484f195915808f121592b9095618424f1869da2ecac2ea2b010bac95c8f1424751ec3aa6c78a12c35fa8480880ae441926a153b1c21c61afd42126a13c441642243194dd4222e8378975722325fa863a24d1347c8b23e499dc909e2952fd929d)))
(br 100
(k 7 10 0xa91623995612e55d0e028505fa74a9404a61dab927480aa4c6a10b12fc2aeb2b58a9da3b42ad2a439631599c7c4e96a8a9da1529b0fa8e9daab428972a5093b54313089cdd1720289bb5522a49512789a0a5b226ab087aca0a2d66389cdd6a93)
(br 128
(k 6 11 0x49a8428442ac68689913768a12c58697040a5caba1a264152644c2e9139ba84ab76aa409bd64c639a5caba189ca8476c7e261027726e9ca858644d052ac2cb2b89cdd26b5)
(k 7 11 0x78c34ed44aac42ac430c9331e1aa10f144913414ed2265fc350221b1f5882fd862b73749c3542b512e10d78a5d6244d5616250926ef142558f1498ab58c7c50913135a850ad57e67031ae48d0c6b14b97e25cbf6182e5e2b549863162c323e4290d186ed508509e242cdd26b53acac5889344d52126a9226b15a8999da6330c4bd6a5cd529312b53863a4d6a76c4d4244d7e27289a844e96a54a4e0b1d))))
(br 137
(br 77
(k 7 10 0x424ed10da0a3a3b602ab05490d9cd048ec84ea28f531726327eaf14e43aa4408a92f68ec780bec153412f5f617b47849532ac93538af2844095650aa5db0f17a17a3e88176a1d520ed318af37578ed1da5ed4c5c97b2b14147e4a2f6122ad097698d2ec9)
(k 7 10 0xfb053319de17240ad42e4d6c995a5c21e2266ec9578fb10ec95482bcd68110f324ca95cc43e90d5c98e25cca43c57cde57015aa4c6391d12ec9778f71de9731ca6ab093878ed8082ae734127e63c069e282b509ba068287a4e56a7))
(br 125
(br 144
(k 6 11 0xed47456f0629ea6931da4de3ac329a3253a55453cad378e84388749aa4224813252661abc50a56a776d941124dd55725364a1525576c7c30e6e7f93749937649da404579174db264abd)
(k 7 12 0x11d3249ca3a64e044dd2b5aa730121af10c357843503015a886bc44db2552063c74ed3ca7e5312b5a98c2570d40b0d428711da489780a6608e97aaf192a9b09c4811099abc50149cbc458c3579564bc4a9de455398094d2e1cc61cad4eb1))
(br 119
(k 6 8 0x22c3de828ea02ab14e4b8f72c5565050149ad418c934b82e4c69716a53a4e56f108eac4a62d5263dc7b91d4b94d56c9)
(k 7 12 0xf72bcc302e4b32b78a1e4749ba850f7ba6c4ae6e12b2b78a1e27295bc50f58a9c0c6975a8ed1daab1db0f08b8a89bc944ba6eed90b253616a732429353c0418d2e25d861db2121e95558499872b254ab2033704a9ec9395bc461ac4878ab3c64a4dcf143ddb21538ed1213b602ab21a768ed3abc50f24a76876aa50e4ce5e22cb926e4bc94438ae5792eed90b25371f)))))))))))))
(br 120
(br 121
(br 134
(br 95
(k 7 10 0x7b40a847684ae7e8dd6562951124c5054088322481528a71e442c257a9d131538a1828a17681a54e9b255622541da69a492a9b0a7858d28352b041a4a50d24acf2ed4a8694247f137849da23e959a54e795ea8c4d44daf4ed9b8ee46c98c3c8ccdc1da8587c9430e76abcacaca6aa086913550450d667e7b76c7d0e1ec60a0450a3e8711b4cd314ad7a212bd9a9374952b76a154ea9)
(br 130
(br 149
(k 7 10 0x14a294b94e9415493d579dc2a69a2bca9aca1c2951650526162a1478aca8506c712622d5e2bca55a434d6457ae506658a51e54f47065d0552505722f4a14fd2dac8ed2e41a54e4994663a945386930c539e546284cb5ad667337)
(k 7 12 0x29e9f1b09b5667e11a172c12756e9b11a2e562a7a78692c597231da92925247315383bd1c494ee53c8d970f04d94ea1136cb9281366f0ca8b5497a539a45ca3422e92b19193f22ca70bd3094e2f5169b2b25057229d822929b29cc3549de3737))
(br 88
(br 83
(k 7 10 0x21cf252cac228a520616052a2c81acc2d071f23f0f13d8f81a4f29b8d865d35598c83cd1c23c85638693cd64a595cdc594a94668a31cc14654a14950516855c845d3d2b4de1212b42a1c32d164ad0ab181a4f28322e9a4f442cad0f470cba68cb7e92b42cdeb323)
(k 7 11 0x12300f2af2469696e9e8b5ba6c116b716a1a55951d1684a1e46cb0a5564aca132343834c8caca0d8e0d25c94a63861d650943a0e8f2b0b522cce14214660d05368b081254a9acad50f1f091c254623691a328b30eca11eb523695b0c17a9b91a3214ac795a2e9a48d2b1365ca133da08832a4c730c5191eb50cb47d1b9ea3221c1a51ec79582e96ca1282794da2eb337))
(br 81
(k 7 9 0x22445c2426e9b3cd042a4791a5166190b30eb2a5087c6d235381a4f2a7959590f74714e2a50f6528a9d895a9e8e690f221cd21368754d063eed0a3cac1e6133741822d53374d879069918769a63e6526c3488b215521da693ccad4ebd)
(br 158
(k 7 11 0x274b516a61abca70af29e124cd092d4c310335a9d7216ac11e45794f0929a29c8b31d0a6089b35ae6828d14e29d5e2e53a20c5ba74af0f623759424e611a34c8d8e43ca0a4c7b1028357a9cf2bd0234ee799b96e16e9521c1dcb721cd2c1508cb03ca7e8332d0f1f5785088128582872548da3e9192b48d8e2469c9a4b9609e54eed)
(k 7 10 0x2bc30e6ea923232c8f95ad44ad199ba9c22d421373714e46d371f14e2866f2b54bb454a127694ea505ac2d021728b29cb50f22d57229d02af468235723c9452936534a2c3491f48d2b3ca9d7a10f459375316a4948fce53157a349592ba3931919a5da2d48590b2bc4de167953a941a53a388c79b869137959e54ebd13f0f3398f9394fe5616b378dbb6b295))))))
(br 143
(br 129
(k 7 11 0x4e9263b54622c51bb68e670b2a168f4a8815885e9623256a9294f51dda8351c9c20c9552925192ed5489553d253b55e20d7e7705ea76ca2f4aca06164d4a4a725967aed0edaba8f290d22f4ed3d88129617594a83c93d94a3454ab2bd139a788b304e2ed51876a5269081295070b5f87b2524a65a9e9149e94a4e53d1032dacc2d62a7)
(br 94
(k 6 9 0x14929c4594953c2c28cbf17e71a08a77fc549c99228cb12fca794f2b8a85794e951521368b64a8c53afe6a15e950e264a8c54afddb010af1928b4d841abd2a1929b51876a54852a4915f8b12fe7efd)
(k 7 10 0x8b29ebb293244656a51bb4968c9ae8a376c0419280afe4a29c53c6cc12829787729cbf859f45f94a2fe1e29e169d9a929252bf17eb17e9353f48c93f5fc3c92a6a15d2b5192b97895d14478f73f5fc05daa9)))
(br 140
(br 99
(k 7 10 0xaf11a9ba5e4bd16a515142552ed11a2528d578a6abc2bd092ea85628304be12ed5493712650cbd4a3f484a8445a167ea132d40d628f10b469353f4a529a53ca6cd67a8d093938499ee6eed3c92d4f49bbf485cd47f89b9e66a8d0ff4dd0b969faa507b7f87b9bbb52a040a0e074d3f562a7)
(br 129
(k 7 10 0x6597eb714d3ca1e13da1c3d02a70b55b88d538bf27a4ea9a46a9e1e0b529e7acb93ca43b927478fd2169553877146b70fd338814e982a75fa945196e29a8f14d458fd5351ecb9392d0a1c9e5227b4f91bf41b4a9286b3a9e8193d354eb1)
(k 7 10 0x26f2912d9bcd451bb432cafaea4a294b1968a72d4a376bfc3fe5212597986a52c452bfe9a54c3bb0d272372f236ff09b90f5d2ec25da10e08b2ec2cc33ba944bcc33b97e2bd4e4bd9681043a6f0943cee57bb66aa9)))
(br 128
(br 149
(k 7 11 0x7d3b49caf52d18255d5e9697a8d16d5392da7ac451a5e035aa5da5ecbe6a28c63ac65a152c992c242c65a15950a5a9512a51af5da0bd272a15392724ea7b991c5b25a5489b2a4a314e8b5ecde0a143055352d2f57f1b26a5760a6485760a7d2ae1867729e8f4d5489695f05294b1638b11062a5365184dc9c7731d174f06952a9c248ba1465fd1e9ac31625f8c997c257b15)
(br 129
(k 4 7 0x5ecd52d93a9c97b2cbf)
(br 99
(k 5 10 0x2c41de6e25ea5284b1a7a3c414b193834c14298853987ea9a96d3d3741ac64649e16a7)
(k 7 11 0x1053f4ed0a695e7d4960a9b32c1fb1b92afc1de6e42d2f49d374d88153891a4f056591542d7e425db3508b539964fc53dfa2734f82a6a8b4d8539972d13797cd416f4f13945cdd36659391c54f0591845c9c82adc829054241760a8ba4cdc0ca8b9ba9c53afe361174f02d88d64a2e4e979274be869b09b93a5ecb23697afe2abd))))
(k 6 11 0x14743d5f0510520a76a52955784790f4488d3ba74a11652361e955b89509d22d430553c0c21e84cbd920fd4488b4dcdd27136a7246879dc53c0c0691266d1f6bb3784cae0aa9)))))
(br 101
(br 130
(br 119
(br 149
(k 7 9 0x1734d50ad421d8624c64a3d6a24c339928b5ca74918de4790949c53484c966eab9dd26a914292823b0c6993834a4b5749cce1d41a586a107d58a2d254250ea31424256a1646f1f43264b09548c940d230f646a8297a4d7297)
(k 7 10 0x274a928d154844e44eb264a03daa5929713ab790c0c07d1a54683a3847ad4349625ea8e7216a971621a4ca7aa8c4992ea9808a92c5932714658854994ea0d2a32c4bd9c82d54f93a8c53e4e3baa4549725aa5e0225e8b12f5ba744b926a92c59323))
(br 134
(br 135
(k 6 8 0x1231eb3924a9194724f6b9c9a426ed64dc5a9dcc6a90c3a6a822d4c35049a22c45a6ed6b913150e464696234845c6c49cae8279)
(k 7 11 0x1947726cf520d232820eb415ca7222ca72d4c33b6b32b0b91728d1a45cac64627a2a4ee6314e1d516769e6362a4234ee4952a274674988d4bae42aa66a09da7995d1c5c8ed29c539068b3c8ed2d44582c9ed2e2551eb92a449a6628c5352eb9769e6560b126d16b926aa9808ed0692c54619d6a16c9720d1611c8360dac255723498658a3c1a4f553828cd29b769e67327))
(br 122
(k 6 9 0x2c45ca5a8d274408f20f264c9c22d2b3cc3d4648c4592338cac618c338c3d3abd09d29e8e0812f5929712e53d1e4628c64ad4a79386188d2056a9716a25d869d1393ca9e1f03)
(br 128
(k 7 10 0xa72bca12c446ae44b8974588b25d8624693a576d36897c8c4dc3c87aae8da4a28f1b296a3c96ba14e8b25c8fa6cacfaa90a7409722e53950898843a732b34a84c95184a52e5518653c6c87a363247193a2d52bd)
(br 129
(k 6 10 0x127103390619646953a4e20c84a5e5f2b0978f6b74e94654c958a9a79ec408ea53cf695cbd2ec90a113a895b8ea2bca74089713d4ba04b7978a329cd225c8b12e8961829e969eca49eae51b0f)
(k 7 13 0x9250983290aa5b96a50982592245a923579a50904e9f4695a95ec90c94d9825a92f51c31a355e2343db24879a53ab909d22c87906af4489d2bd920ba9d09d2ca340f69d64a55732109b18c9e8c33e93a8b126774861e0a67d0fb3d0fa34a6c879dc4093b216488121275192690d34d102212c934a742a88dd24d20fec31ec479a6126d1862c9551099ba8e633a8530d3232a663649f656a9))))))
(br 118
(br 134
(k 7 9 0xb50165872b45a8429cf229e722842e54219d4e7995cf43c87b30d422855f211722be762e4564d24e572b5958792e434972b50f25c8d2afa3a541e51a212a2c8cd21e682304469e4959a64e27a32a56692824688547d2b349e68ea3)
(br 129
(k 7 10 0xb51ecb72f52f2f03ca456e51893c0461cac24e95a05864a47946a454e40480892a5d9248cbd5f21097ae4458554aad52e254909924bd3d408259d52a975792f0c138a428d0671c4d2bd0989a57ac9518919a429e9ece4f28d27a4a9ed4f1f)
(k 7 10 0x2d44bc34dd56a28d4f190c914e5b9862be32917e8a32bdfe1923c9421dcb748abc4fd4354d4748d1aa780c84245f6097cad2ea129c25ea195992a38488726c50884a865e244a190a5c1265234887848c31a50950895c6d0964a8e02bd)))
(br 148
(br 94
(k 7 10 0x247419ec3c53c0c12e55d472b40e7b091fa8189325c42a8cc91473984bbc29c64a1ea93b848adc97a78848b781a44c928e97881a7458a469b0f9ebec245469f887a8cb14588584891284b1109428a1328faa39688128c45aa43b88b4da45fb0116e51d4e274458b17da462a24612f5)
(br 119
(k 6 8 0x40509081a12c94eadc242fd809092064f612972129364aa43f52220281a3d5240d011513e9861bd16fd10e9bc2546b1)
(br 129
(br 88
(k 6 8 0x47d174716a45987271424aadc47cf54652219c7b28e6f0b6378b3239587d0ce45a3420632fd8087d4f61ea7)
(k 7 10 0x4e89d97a5c1e52ea925e23eb530e8eaf1214bd228089d1a52f87adc1ec4e9017e9e4879ae9643ca98879ad86919e8914acf590a9c92860a8d6a4bc27b1fae987475790f1e4955b83bc3c2329521e773c99c80a3295a5a28e4a591161033d484d651a454e8d24a4bd6a5185ad1d5e112971f69d12f92a556ec9))
(k 7 10 0x11b46c942d4a79ea5e4944bad44995791a9d1a58c3c21ea712264a1eb77d8c90f5588fb64bf50f16e539923d4b728a7aa9d1a4ac2354e93a6cf558c0517211fa2473d4852f30e1e09190bf6021830153429cc15361f3d232246a748602fd5884be4a9d2034d03ec961e496133d0fb90bf592a9))))
(br 127
(br 94
(k 6 11 0x1091f6b730cb126c4dd351933d4b45c993217d8858489594e7961a744ac909dd864d8792c54ea90ef8a92b15234c054e25b01618488f3752144f65664d8612a3)
(k 7 12 0x87a74b520661abc3ca9c878f211961c3d0190aa40af5cc9656173250a787c66061729d28dde8d2562b2909faa7425198185384ad1e4dc04fb3509fa9d2287a573d232fd54890a3684a8c4889399c874dd47150a94850951cf4519221869190bf5deb10fb908a312a57947258185a9254256e9d7789ea4277274398b191a3c928de9b1092ba8d52c9))
(br 100
(k 7 11 0x16f2109754962ef0f55e83baf43baa5f71508aabd1a589de1474686993a8d7a2c53124a691f55301028cb19ac04f5458a95a818d3f3baa64b0f0b19a88713a54cbc2150ea35ec244ea8e5184a93a7f13a4952a8b5b91f55d4f54c134794084d1e4ea53d2b3d57b2f1253d6d63ca352f03)
(br 94
(k 7 11 0x12a911222e4a0a462afd13d3d5229c8a795c0c58952504c3518a3418b10a73ca7f4127ec395c344b63e7a8c310eb10a12450f614be562c4f59cc24538b11523c8d22c573410a953b0c2156309868a72747909729cf2a32c5eb0f162485393f52e163391ea0fda3a4e8b4394e6912e5088758c254626c8b116979dc9088b58a9c117217ea5d5301)
(br 88
(br 84
(k 5 9 0x48a573713580c9c256809f66a40d0f9e901a690f10a3c8d30110a25745a69d61a244a0c05faa7)
(br 119
(k 5 8 0xa122a7ea441497ac064e1e41f4f3353d49c912fd0d23cc350ea3)
(k 7 11 0x8cbf50f2b25c8797a922234465fa791b54f011fa9514e4d887a6d8225759464a726d5e4dd4749c43a8480a1e9b0f54261e2b2698088c85b2d4d359424eaa74589596b591f6b94ac3406195d16a323e4e08f45a456e146489bc466728788d20602404f5465226b06b4090143cae4f48cbf48cd34a69197ed64ea4348cbf486a334d34a2d4f03)))
(k 7 10 0x1392b8b7978a761c0d0d131929ea13a869e68212ea916ef597859d2ea90f2a761c3c40d4e30d5e5a92112f2f54c04778809e41169b3cae61a4ad0f15e53c0487a2424603191253d61e3be0212247cf2a724ea381ce48789b25e028690d405de24e5ba7448a5e064ad0f4aae66a8d))))))))
(br 96
(br 128
(br 118
(k 7 13 0x4da566915e2bcd3050a134afc54c49cac9cc6c2357323829dc24cee24d4e06b3ba84a7a56a5978a747c53cac296679594e6d51897a3c34a2d7f0314e25e854d9052932f52b1c438f623c34a9c9aa6c246a3a52a6a9c8734cad46236919dc9ba6a9b0d32b82834a8c28e1f5311647c0d7e14d516572913605d499dc8795a845188b81afe5ea9)
(br 130
(k 7 12 0x5cd752d0a736aa41352954f2d9b81a5426d1722c6572d91b1c1a48d273739184e4db237a825529a7c8d250d285a9e5aef011653dac935091a0daa7529a67229d25548a7046d3e46770d246869458a553a6c4955d3486716a7746cad730d)
(br 88
(k 7 11 0x1194592d53d3440e4e49c9c8f58cd75164e5195a9394346d0b29c95231d038c9f54e2071984cd4a1a5aff21a4369a18f4918f09968f515e31cfb4f2d4868a53688f3ea9c31e569bc266b230da4691f18eaf1170315e29e074b3e8bf286a70f2a7b1e5a48d1f4ec8ca3ec73bc479435388b5fc0dfb29)
(k 7 12 0x125818a37782d5265c8aecad5e9507123f0b51c0c3c9291e50951bbe6a8d0a992877a8e4622cbf1167798e86a9e1622cfb4965e0db0b3f6b250ca30f24265b2324a8484392aa73be47531038ca4a84a34424d677cbc778a90af35a2cefa78639df2d84c2e6a5b442c5fc0e6a495534d1f65f94e4bd8e4254f106bf77cb49290b52d2f6391f7784aa9cbf81bf652a5))))
(br 135
(br 134
(br 130
(k 7 10 0x4e6a6a0a4c498b922ea69a4b115e49d0656832629c86956c2a4d365928b7256f524e82224a92949b9a4459573bae5da9b1034495208b20e072534afc24c8729481a98a5204f524e8258849916b9207392065185349aa4d2a7)
(k 7 12 0xa70b9425068d212a0a94292b5425064254eb111a295460817aa6c4255e53481348817a94a8358c5c2054e4d891a4e5b8a74de36694989b4689314e419273f25663438550a755e929c9a4a08d246ae4f20f2a092b29cd28b0d2a95193b54c8fd045393629506519a57eed))
(k 7 11 0x1f7294149a858a069a20a465034d7a8952c497bb5f7170fb94851a5e5fa964a50ca324c28e4b1f9aa0a2fc34a4c95a8c9797e24d2f94beddaa90b17aa4a42cb10a78ca4abf4ac42cb153a4b1f9a91f0a38f88cac54e25eb77dcf49ea5e47d4629ca55fc96522fc9ca9e0a1472905bcf4bf14a419272f94beddb03))
(br 149
(br 130
(k 7 12 0x262890a73c94b392a43b4999daa59c9a43491a3d953505264dae42a8d229c9b282935c9645090e1e55e2a94a22f3934845e72a522ea39ec4e543535573b98e8d50572830a69b49d348692745d3d91a2943d86941a9c24b0934a8e5a2347b14f2381bbc2c4a73be460f62c5072d126275072f0d25cd362e5a43da82b90d22bca74086952ce61af5)
(br 134
(k 6 9 0x1468d08731d0653ac4468832954629c9b1ea3d509578d25354a8358c5c1dcc75c893548b94d82e4f27b1393c9a54e14a835f9394245f906692a546ed)
(br 132
(k 6 10 0x12f14733a8c518a336cf65228e6a8d17e22ca90f58bbbd464947acd65ea50c7479de28d2353847a8c45a9cef3384b62e45e5e8b3bc9ab1d06b11524d94e12353aa50e5f857cce8b2a546ed)
(k 7 10 0x129052cb4246a796bb4f2067468f72d14a46ca52a0f513657d64a541cb56317146928254ef96d64bf8d8254bf409ec19d2a8d25ab18cbfc9a858a5f5d11a5892f7dcf65224c3da9cbf06d33a8c41cbdda26a20e9a8d1eaa6ac63303))))
(br 65
(br 134
(k 6 10 0xa0834a8e2e5fa945397e0d28b51bb4b49415cc143d4a5a491784ac429546424692956211634ac45fa9616069bb853a2e161a5632704d96c8f3494a53d73178290327681c9c28e8e9da831f45ddb39)
(br 119
(k 6 8 0x2c4529622c54f290b17ec5c47caac0cda9a89a9eaa32c62f0908745d462c54f0b1565394a14755a25424bd4742c6393953c8e062732314eaac5deb05)
(br 129
(k 7 10 0xb106d53a130548c53e0a58c5c17f3521252ac6731912342d2f9692d51d621468d11a85a5ea52c66a25a7ea7b470d297d56521e4bf31c518a3979c45f96ddb1f22e978a725b1758858a25190b1a3cf6520f72d4a53d4bddafb)
(k 7 11 0x3ec9484dcbdda48d630941458a167e87eac6aa23263ac451bb42c6b12548196c2c4bca37692946562fd8f82bac7849197eac4a783d9734d9bc15ea1e49507a9bc7aa047ac8c40a965a465297eac5f717))))
(br 156
(br 51
(br 119
(k 6 7 0x10305b9ee0aa125222c952067aa060a47c94c0d62a711f8490d8b8b14a6162248497ea1213033d60aa3)
(k 7 12 0x10342c4b4933d60a24dda3b529818a5204c70b12566b190a52c4529634f93c36162c50d28e2ea72321db2708b29440d6240d0252d3e4f0b86afc2c58e31e160a758cd4518a528d7eed8684794eb11460faa75897f350a7968bf9292529e7b291565394628ca75fbb6071f05598e53c7e062aca7435da156539e43ca4c52a562efb))
(k 7 10 0x2fc5fc2d050b13b6131f3d424d024abec14a58cb4ed14a7693d58c263e45df6c71195f90b2c43b97f351465fbb63e2c51724aed7d851c5d0b14d8cac45f91f7a8b18ccd448cdb050bf8fbb54f03162818b1849352c61645d2329ca311731a4651a8414f3d919091a64b033d60aef))
(k 6 10 0x103053589469b90324ca3adc5cbf058c5dfa1daa9162c78489eac5353b6071f21248e062545594eb14962efb1629a9fe254b125a225faa38b851c5e1208951c5cac8a998c8e0aef))))))
(br 126
(br 100
(br 119
(k 7 12 0x932ac978b1338f6970929f67b4bd3ab703daa4ab949fe20c5496a931034baae5e12945a5d631f10e5585a95658a14bd4b92512f498d33d5b82f4e62d4b129a5c5b8b14baadfe12e49aa449a941f67a5faac1f50ab194c6c25cb713b251625b9433da2e0625a8f12e2451697962b791c149796e47cf5588b52c50620c85041d250a8924282a5e773d5564a5391ac891565abd444a8321125298ce97c152717)
(br 125
(k 7 11 0x931dcaf09397adc0d64d97e878d89b21c3d9de42a90872dc9b2fe360933597e5b891cdc97add371b9093748e2abd05fc965e2c4bf9492f1224eade43030ab24c9b0ce26d6f419082dd1655c0c44847225393c8f526cd69397845a6d6317)
(br 143
(br 129
(k 6 12 0x973d89785c8419d5e2bcbd29479224f54bcbc1ea8b4bac42c62ea392e28b1751d164a52d4e48b94b455ea8c0f6af1263da5c3daae5e116af0ceab15e7b909dc275064594642c2f50645cbd2ebf)
(k 7 11 0x14699ac4ed0834babb0b12392892a6cbf1254d97e6324e524948b25e3d922ed90aa491a5e28c5197f5d48ca4abb2f08390921aec2d1616722e5e9b28ddabd08f9081c4eeab26c294bd204f22bcba830ce14c8326cf2939784598c9b12e5786745a0d6210655cbc575070b1374d9451ea6741ac47a897858691bc754daf43c92e4dc794daa54717))
(k 7 12 0x13724615f4f85a6cbf0a59090b1db214d97ea914a5180d337919218588a91ba4875206434f97a2c4dd0aed4d85494b0b5faf497c0c26e9b9185fa2e1622e0606b15e839788158835ca44a506bd51cde2ef5))))
(br 128
(br 118
(k 7 10 0x2531f0f697c64bf146538a7a6f2f4da7e2fc54d263ebd0a9a4e4e91a5e10f654be3ec7146578af1468b31d4a29caf0f2a5408651235794e7712f8fa6c5b94e48d5f194893f4ec2f51f38a944dc978d87b5963e9154c840f2af29ca9a797e28c5f9466904b95653a54a3a39ec20d5e5185320d2e2bcee12ea95fcbe3f03)
(br 148
(br 88
(k 6 11 0x2471f4ec548a715e8fa6cbf3d517210fb31a7e3eea629cf526c2eafd16bd0a73ee3229c53e468f2428c9ea838fb1c25ca65197e8fbbc29e3e49c45c7d7e14f4316e2dd4f3f14345c7e3303)
(br 94
(k 6 8 0x116a509b459214bdf661abc3d54f90a9c47c9b2fd161dcbf26df61dc4594abf61a4430e5e909464bc53937214583791fa3a2d7ea9)
(k 7 11 0x1565796a53a5440cc75386740d6a2443d91e7954d2c5591f23f035a91953c9b54cbc122a9a783dabca92ddf62a5862449b12b4f3d54f21079458a73ec4fd22bf1162fe4b1f81830d46790a72dc8b2b8d261a45de1163ed6e79638619f73b0bf9fa0725065908ef47c9b51a2d52a5)))
(br 133
(k 7 11 0xa92bd03a7c8490848d1f3cc345794381c854e0ef2161d643c98e54d0447cf56392711614d4f1f08b8fafd2d8192349d2d16a53d5d45a8b1f8684bd3c8fa6c24606bf12d5fb0c1d63ea790ac42a45b25d36418a95f8a56184ba04b9025d473191aa54ebd)
(br 88
(k 7 13 0x2e50a368af40cf234a9c4bbec348f242bbc9cc7c5391e0a75191ea9a0a5a17a53cb43c88f54d045395214e855cc84a74f0af908a6abd2d5061a22d7a9b1de07945d6642f513729cb72baf59098e4fe0719)
(k 6 10 0x6918e4dcbc54a8c34a9c3bd0397bec77b0c484f5979153494e25e34addf6434ef61d647783bc9b519e61a10e8f28d534118626c4a936af15e5ba44a33483ee5e85255724bd214c49788b51d0552bd)))))
(br 72
(br 119
(br 130
(k 6 9 0x1ecc3106295871714a19d4e48d6e51cb4908899389ccdc11cca44d262e272a386b9ea8cb791a4c379869185b9de2ebd0619633d479464bcb15b85b8bf45cbc5b9ecb117e3bb0e4303)
(k 7 11 0x12118634c5c7a89328cbf8d8619e46924c34a8cf58bd0447c91c0c2e62ef590822ecb3d45e72b117e589864c5399185b947411265b9472d4e62ebd14e5b85fa8d7a29cbf17e672dca316e5f925519a453cce51b0d4a48d4f14689588bd27a8bac67329))
(br 94
(k 7 9 0x1372317e2fd170b1464dc5c26e4620c94afd1624c9ca52831469b8b8579dc909469b76c7c8d89b909211c4b7918951721e4953b8ed4dcb4419865b93624cb7aac862e47d1746c30e2e5bd3c5ba9e7a8c35fd1e52fb)
(br 129
(k 7 10 0xb12728c840a9cbf949194a562f50835794e45d2f42c478bf9291653ca54a116bf1173395e19d16830e619d1651a9d6225e3da5457869539e454a8ddb1f246293214669a119a6c5d622bca72dc5fa5e30cbf3396ea512e538f65bac6520f6954bc97c7c1866729e7b5794e5bc85dafb)
(br 139
(k 7 10 0x4d94e272a751bb4146a720c5b9695eb114a5251940848d4e28d074f2328158bd43c92a12a8328d4a1ec5788324d4e791364189b3da54a392a54a8dda2469b2525288ca06ca8309b3790654a8d631f15e4bc95428c3338792556e30c30cce6b2554a4b52320c9095597a4dda30c40a144b53b0def5458f531add62fb)
(k 6 8 0x46c7685397f2985c7c29dda47c642bdda12946563237a8978a785a945392945ac453952ed8f8b716eb114b293b5f721)))))
(br 65
(br 163
(br 88
(k 6 9 0xc70b544c0cb092944c5c8bbec4591f2073d22546ef029cd3592e4a62254629f592e429682898bc348ba52528c743494c0c4dd5e528855cc5d2ef5)
(k 7 12 0x294a598e206b52bcf61dec747e5e3bd1761ca412b1f579a43ed1f3d52e30d4e4bd0d3d55e5915e4e87b22ec31ea1db2f8fabc34a8d7a45c8bbd50d25f1f529e45595e0a38bd054a29434a8cfb45dda28e0a8925e12a7b30c7d9eb2f5e89792b1f76a0ab9))
(br 156
(br 88
(k 7 11 0x31c294b9b58a717252a5e16204c72ae9791c0c59559b094a4d84094b6544c5c9184d92e4a9027b8bbec81829cd240d943c94657a962f1912e9b93f173aca2e4e0d2812944dd662f0d13d226462262eef)
(k 7 12 0x1258ba06af206b51462056b0515e25f1963891a5f1f818692e4102af978f21565a9ed2a51c7c254f62be5efb8bbb44289722c85538f52163b65f1f578bf3d546bd10247ce247cf20957dc5c3c9131f21697a3e7157847d1647e064dd1f8b9e546a5))
(k 7 10 0x2d4892e4858519de7d9eb598b82565a30e42fb21697c7d72bd03d97b2f81844bfd2f8c8b92243c912fb1132507b4ac662eed0b94644d9f6778c722c3a964bd7a82ea2c6d25633598b917097acb1d193bdfeb1)))
(br 156
(br 51
(k 7 14 0x3ec5794e5e8a71c489528bf29d631f02554e51d1c5792e5fcbe3e2044be3ec78cbb5050b12f44594a5eafe4e2fca77a8a712a2054eb107322d4ea504ba054ebd8fc2c116a70a52c606970ed0ed2e4eea52c60629aac34a5e9308f58912a38f84997a58a5c5e96244a8dde4954f12a22526ed12661a95f717)
(k 7 10 0x11657ad48c96aed1ea86a32a523e7790d4d9ea5faf48b8a3828af31c4be3f030af28e3e2d44aabdf71776a2429caf4a88bbec5195e53c7dda2fc42e3e8690b5f9eaa75e84abecbf26ca7529e48b8a718e5e881d654f0b137178f8ada6e53c81d6d4f270a7acc7c28e6f1786825c8b2bca353c5e32081a9e7b2345ddeb1))
(k 7 11 0x2f4a52c42549328d1786a92690a528e6e4357e28dde3bcfb2fd2a45c91a2eef2631f22ef50f5588f58bc354e29c5fa548fcc4f51f6778ef29d8e2fe3ea5a49e48b8fb146ef588ab2bca33edda06781a92a382a242bc2c62e82a2e9e5f91b45df621a828898b9e424d0382a2dde262bd27ab107b90bb63ea9))))))
(br 91
(br 119
(br 100
(k 7 10 0x8b0938292aab10a415261cc82c8c97c5dea2672116b231125fc96065ea5c4b5fe29a97cccfb818bd21490cf42fc8599a2f2d85823e7b1b848bd08b98c0c81d360a12a5fbfc48cee1ed270508297eff3bc242460a448414a83b9cc8b5fc0e4a9d)
(br 128
(k 7 9 0x294b14bbec58a2c9490b17248c8e0a1e54d4954b2d2868d83ca941a516b19183cc8e0b0d09340ca6244a31728b32894c8491c1482ad4ee1464bd170b096d0d390b34d45c8dea8d1094b909488a725e8dc2546bd)
(br 72
(k 7 12 0x4141cdfe91c5440d164a5213988b29d470b08b2d45a91723828b522e16126a4c162e45df645cfb84cbc3ee463192625b0b42546294b10937daf6ab1b206848a52128d9492912681a244be070982c94818a7a7a7aa34bd45e1240c8b1cc4f4f54697aa38593d1732d0ee7aa348baf60b39)
(k 7 11 0x5052553414e8ba6ac61a1e4b91728d29ab182c8c1130d425471717a86a1225a5ec245cd470d8b88dc3455b1c970f2a093d589095ea8e161165396a84a4b0309749947171ea3d54f2382824e2eb520a53d578588914e2e972362f52f55e160d2898ba8ccf39))))
(br 125
(br 129
(k 7 11 0x53563230244a545cee4217eed4f4a5d352594c3c968f64e42e5393264a8d2727b908ed1db5546446a527689d23593254a9351199ccb563170ee324ed048cb62e2f6435507187cf45ca022bc9d6492325498aac5c648c93b8ed449eb213d89d25489172809943892abd1223c89d649dc48afd172f)
(br 139
(k 7 12 0x349eb0f25a911d4338ea4889534a94429424a84acb522ed139868972465ab109da49eac916225ab19c88ca344651a8b2544b496ce44dd3516b1488951153d516b164c8c20412aaf1a4b933a344488b3c92aed9c8bd24a950af154f52e6a721102468b97697b2f8788d3b45caf44097a769e5221ea92cbc2f55e4ec844ea559293)
(br 99
(k 5 7 0x2533729a92a72769097fccc2c4c69ca12254b126d224345ea55212c60323)
(k 7 12 0x48ced2449d06394962649da851921ed227710191abc46a5243dda648c94ea4c919da24476c065e11a9309149bb61e8b16229426d16b180901237470c6485270f76c344ce2a2870f12699bfe424cc27b5349c3d439486327a9309b53c43ea73d3193d49ca4868913267a21e7932642ed8d84b49380c6c31823d4c7749c3e5e0d24aa5e9108b3491b4aa424b65f0104d8ef154e93d4852f57b2646bd))))
(br 95
(k 7 10 0xed1461435328ddb01162f521e09145a8e1643c731161a5095088b3b50942834a2d22a380af49c9394063628258d0e1e22480a8469079a98a112a79a1c3dda4cc5e916a310a458f30185c3416b393264e2d4a7878859db27045ac686224791a5db0f8689a845ad4a7a6c3c9fce6322523b51234c3c5286994a44c992876c9c48cfc76cbe0303)
(br 83
(k 7 10 0x1390a322ddb0f14d3b4a3878ed9cc5c92a9a5340e70b9ad0e1e246a6ac5359cc0c22e1e11946a2d22252918197a11b0f21ebd25282c0e72f522e81a46069a69e5462067ac1481ac48288b5891757c85a2f373ca8e72079519db5314628dda28c58c0e0b5b1720f2a3768792e60b4387c344587aa2d1a22dda235293b606414b1136328d23c8791a52aa38686942442ca57b01)
(br 77
(br 128
(k 7 11 0x85d0d233d51a4bd3712f91d3e5a8b0f243c48cdd16ed0af37a122827915eb10afa7c2c5c8af3cc151643c45c9ddb0d21a4964224a84cb65e096cbe9f23828a9a872776b1c192a32b29789125469aec8d1628c48e6b2f84848a4c978c990d4dda15934c8c64c2c325462460a97d044de364852f87bb68621b230c945a8c91a1676c841928b8d876c6d0b9cc1448e6a2a71b7689ba468d3249745cbe9ebd)
(k 7 10 0x45cc708b63a2e7f8b1849da911432868b768ed8bc3c8789f9393266f0b2828286932482ae57b0f4589793991af61217b0f3248795348d934d8bbd422e4e49dda26e8b859378b845a8d052a6ed282929414960a76d0e1f0d))
(k 6 9 0x31d0322e81bd43b50599a4642c5ac14eda1c34a1a061172350d037aa44c903bc36461da8b43476c0c8590d14a58cb64676b1e8701))))))
(br 81
(br 119
(br 156
(br 94
(k 6 8 0x11b40d0d0f22c4790f2c391c147a97e3d54f3c98610e3a9e52353c2c0693cc340de7d1a4f30529c5c20d35858214b27917e358be911eaa19485894e2f09)
(br 88
(k 5 8 0x7d0898fc2d091223ea130320610336ca6133d2121f50981c142b2a0c7e1622484a151f1a62f0d)
(k 7 12 0x85844c5e1a42dea10120243a9ca6959e44252689014d4e79808a785a12f59a91b3d49e9eb0b14f0306d1654f0994a344891229d0910b3e895a5d4784a2496a12918192729c22e4e5aa241d54e917a891909ac9b50d26221ac37a84b849747aa354219d172468bd443390e48d4e2262e8b1125f94e8bcb4958898bc24d305)))
(br 146
(k 6 8 0xff424449031fe86d0552a512b8492b81884a368d2fe032915225a55e132b4489121294cae0624495c254249d0328f2d1292af4795c24d305)
(br 141
(k 6 9 0xbd2fc529625ed8c53bfc214692f67b092522f66a14a5889ec257a972fdff2b0f221a54d0509529415350d58891a9d095e94f2fe5301)
(k 7 12 0x61ca5171355e83e9167a9756222e4597a79529294847a97b1504952cb5230b08b45c5ad1d0624e4b92133d3c5fa4643a2cc345d222067a987210c35ec551795c147a923485152474122c91a428ab0e9a22a670cec35e8bf24694d3c948a54a4f2c396c043d62a2963ea38bd8081757b151421757b059589697b4f26a8917af514a24e0a9a838a95ea1065f4a54b850df4ce5d5ecae2f09))))
(br 94
(br 156
(br 122
(k 6 9 0x2031f0de579924150d3cd04878832fe4e2570514a64c2e6e8b30c20e561014ba6c838f895ca45092935c8e6f0911f339238790b23e23e6d84ca4848693cc8d42a7)
(br 134
(k 6 10 0x42c4ad1f2986f4dc5c8488334ac442c0d252c7ca717282ed41834c5d0b3b54e21e93d4d4142d7e79)
(k 7 11 0x2572945c2933d4acbf3c834a5592ed12953a2e1e47117ec976c0c106509929b2fd164d54e25c3aa6e2f0b11729e5645d3642d7e40c64c2e7a10e8324415c911e506c976c2453822e528490915c6976a0c508d2a795893c8c4252e21f0958cd429f270ba24cdd1621e6f14f2329657053b5360d30512945a12294358e32961a457f01)))
(br 141
(k 7 10 0x5fc2ca3a2a76c248488b5fb2422ca79a92176c3c29ea73b5fe3b6132b14f4254e5f8768a4cde2e9b2fe1e0c3aca826921225d37acc5c2a5360d27953bb6570d11f4ac76c9c54a12244a0aa4c976a5c4588b8583250e8b91cdd3626e2869269424a9076c8e8622e9f291da142ed94cad4e4241ec7148b0c25347348ba64a2d7f01)
(br 128
(k 7 10 0x84c0e9e4249ba2dea192ed426568312da781754f2bb24a7c9d161a4a910ac97689685d2166b371152e8c94292d456a69784a6c949526488b12933a45862a434b25da0fe45aa42ea84911da9aa1612bf)
(k 7 12 0x22e7697e9122e834ac28a838bb243257e1e476ca45162e245dac941c0d0f41412e87a6cbfa48be3266e13d4e9613c96210f2b5097426c914b89892ec92ba150709091cac41c2c295234197f0fa488ba0d2b94848a6cbf1374acba838490b24f054542448aa95071717e11a48a6c919ae6e41c2592f5))))
(br 84
(br 146
(k 6 10 0x4acd2424ba49a07050434d301478694d91f40d7ea52020a734c3c8f9bcab14ebf45850a6c1a542a706950cad1f8dbb481a7a514912068b9a5dac9)
(k 7 10 0x4150940c29238cae1281bb430cf245a1210a9b25681afddb012124267a324485454bc048087164c25db1f21e534ed95849c1428656ed808425933d0a77f8b522ca785cd4809414ba1e9a853c3e42ed8f8a72fc828a776cac13d539a5da29d622fd4b0f0a71a64652a0a76c061b1b))
(br 74
(br 100
(k 5 7 0x8dcb55d494b512f5fbb4929da21eed95852c94929dabf8184bd130342e2f1f)
(k 7 11 0xa756453ce457a247f9398193747e1e40d0f9592d496032922e2248ba072992a945f846caf34d752d9589c8f3592945f94e958b529c4dc5e722fc89929a61b052028c919488bf2624891b4e52f5290f25f0394c7d122570343c2957f01202868939592b4363e2a695c050b1b05794e5fc0e3e40d2b80931564a586ce4f243c53c344e61b172722731f8b892afc9ca9e564e61a4508dcad4e5f9c4d2ed))
(br 69
(br 134
(k 7 11 0x1364d449a5b23539e40bb599c83d54e8d3c91213795d644dd4744c9422f2b29d4251d133934c1445d4784887a56a7494d247c1a61ea710f53ce4f222e389a512ed055ce52520d12a509bc051e4dd0f4053614f34c8d4e10652ab33713752c14958839b94e1366f106a58fc5e72b1)
(br 139
(k 6 8 0x3b458a6a76ce4528a776a07250235925354b2b4189116252a6c5894a8325ac99bbd4324ed192674190b192326064de172d08a3889b64841a2606ed9c9294e4a7b264b1f)
(k 7 11 0x3d4529eb2914e51c9c94248a9e3eed046962a78fc2c9394e9cc1420a4e54d94a9d1a1e54a25b4f13948d74a75888d4b55d495922565fd1c5fc9c489393ca9ddb0123e12b405628f21692883495db1f0809a5da2446964afe4e4a5053b43ca5249d4f8290b43d23588418f31f76ce54f03)))
(k 7 10 0x12513a4be1247cac8b96a2c496b26127685899276c2672928a53b51f1f092a454a76992294338f2ed3264e1da64cb5090ed3c92524b2f84a952ebf09194a0a29a691e5097696223505122ed2523cac43d60a768349e51a58d4420a794a51a7690b58c2672a7))))))
(br 141
(br 66
(br 119
(k 7 10 0xab242a70a7489394ad721233940cd455849cad011228d53ca40fb97a4d521d4bf53af44d4ff1d5012983aa0248a5cc621b0191ac427ab52124267ab14b8972a57e25a9726a3fe5a890174a67d0faff4252f3d2fd56c9)
(br 134
(k 7 10 0x1641dc9b578acc8c93539e4919239eae456509579095390f5c9592fd033510145df62468bae5362030b20287c8d4e4057ebd08b4797e538bf2d41ceb2a78082e52f0123c9ea1e1174f80a9e460b93abeca708f61cae2eb12721c49da8f3710e24d533ca9e1229c3c912af21e9b90110e53c3caaa990851c6320293579e43b94e18c53a4cc395aa6b2ed)
(br 128
(k 6 11 0x812c51653ca42e516c996c84a6aa4122a71261367932516af2a6a68c9b2aa642ed064a6cbf458b12e5f64a54e293238a864c84a90a990a9ddabd)
(br 125
(k 7 12 0xaf2c4a72e5233b44f6564ad0f2466a5899214f2176a544889194848e7aa758814c34a123ea6cbf9ea1d92256a70c99fa57250c34390f53c85daa921225c5791c771724aa6cbf488ff3b65610ea926c439239babd924844a89330d4f291535389b29e42ed87af464861cb65e2049c8a7489728d21ebd15e5eb246486314e9348bb64248c53b0d6317)
(k 6 10 0x9491a58992ff42c5795687a12ed12d4d4c910f408e6a7858a77f853c3ddb2110f9a853cf5624944590b4d9273d649214ad090d290c3ddaa9126254b94d885a2d7e256ff42c76c3d4ebd)))))
(br 128
(k 6 11 0xb50ed4b905534588a74dd4a64cb453bb51721186242a5116b1918692e60a2e5da173052c56b0d0a14b956538c95a90d58bbc928931f60a29c459747da68b1127058692f23e49c85daa9)
(k 7 13 0x4dd271869785877828a976a2f0d3bc8b8a7162b5117053b51786840926a72c5de6702c4ea9731897a0ab52a526435872b2568ba462c4c62a4e66190b3fc90a12ed8f8a52c5de9112b4aa2e1172112584a0b3f0c649cad17548930ab96c2c49c25dec9)))
(br 100
(k 5 7 0x1054252112a82c5c84a0a25b0542484ad556ef09d8f84fddb1f808938291f3fd2f48e12a9)
(br 128
(k 7 11 0x63a9c81a3234a1263a94465099a90394a0ab51193b5032066930d4e1a5032fc81b0d4a9120a768c73bc5fc0e52a12424a84ba5e9576895a5448e5a8b31e0ab912f918bf94849a074d4354a48c9382855d0c9ba3e95a4c97c8c25e5e5fc0ddaa9)
(k 7 12 0x152ef12b171354a44b91663952ed95c6421dde1fe97bbe6b0912117254cac54afddb0d12a5f92f0815395230d2f529ac12eb92a54a2571940a54bf9a8b294a3491a954bc4bc48b0eaebf9492f1ac48956348975c8694bd5295152bf76c0c45c50572c714281ad672488a72d4a11164a89348d8eb92a65614e4256b39142448c33ba4425d121a54e225095a89354caddf05))))))))))
(br 128
(br 84
(br 100
(br 126
(br 148
(k 7 9 0x45c0c4d8bd9b92765a8c3ee3a77892c767e24b3f3be134b0fba983bbee7e818849274f77cbc4ba4ea38972463da3e9e23c5764e9ba2cca14a792bc9ba47090651ee6e8b3b8791f69bc2491840af66e8b4dc848185ea06711038ea363be12859285ea065d07b3b99481a463b85343a1516bf)
(br 142
(k 7 12 0x1091368988b5fcfc5192e4d92610abd848a37b897a6cbf4582fd0aa32129fa429b0ef9787baf5468b0ef97a2690a4ccb371f622c9325d962932f26f214d9254fc1957a8b5f89377c6c195de494991ee8b5f89fa6f213dca392e77cbcee49d374fd36ab0cb9d87724e6e1cd3b25e2b54647d7f2524e1ccee197537ba2e7e1ef612b5de8f)
(k 7 10 0x11f4642fe7e81c943ecbf9fa072f13784c84212bf9789b23e4e52d2f236bf92892c253f9bbcc40d1611ea6cfe3228c9bafc5197f534be4a4bc7bd4c4ca95099088da94438f7459a49b8e7090af4eccb8c8aecdc5f8eeab2768f84cfcefa0c8c2f66ea28bf40e4a426430b)))
(br 101
(k 7 12 0x4c9162b52612345a7f2913f9291c95a3620abd2471d4595d36414589475d1265196191c751f2708ed15292468f9788f11f1d3fc48d168ed1e421fe9b2529323e0a7707fa154645855e571d26a8a9138ed2d1ef711e8d87d17a3ea04a9a5e1f6571b82840e5e5760a899f41f6ba4d612bd948899f4710f744cfb1b232568ee22c97c24e22132f44cf73e9cc389133ea3e3a97)
(br 121
(br 95
(k 6 9 0x11b40ca8a8a37cfe4b4d1094790e4cab44de124c892a13374daf423d299f8519371fa287fa1c9da3e12ed)
(k 7 12 0x5e95cf721c43a4c28a84cdd267723e9ba4e7b83bd754d2763bbb43b5429da3e92ab67e27e87236a2a1337069ae8ae9a5db270d2f795a3c414ee11b426569f892cfe3e4720a9f97446cffabc8d0e5748526a82a4aad25e8992582af49a91341656ed9387d24aad08b4960abd226ed2168d85517a7d82d7444cfa569db4515a76897a27355ec266e9b))
(br 141
(br 118
(k 6 9 0x89a5c10f133591f4dc44d5a8747cfc21d26518318ba8725c518c68995d3625d1f2b07b17a579b87b1f69bc750e23c5e87b8fa6d2f21)
(k 7 11 0x4d91f478ef298f728c85458574c8fb4d051afc85c864a2bc9b82ab4959de908528ae34a8c429cd7e2fcff4be2a24a4955a9b82af47d8fb22c97d4d361f648cf74c917535f89ba2c22e6f090ad9bbee420a19ba3c485139ba6c45932bf9f897136479ee6344c7b92e2657e284992d48b9ba8c3ec8e47a4e56029a15572310a5697e731f68489790a4ddf1d))
(br 146
(br 71
(k 6 11 0x8b4844ae3b3f4249581bd472745851bfc10a4dda55d8ec8e7e42d2f27e4be572384d5c8aa4e908499472748e7e24ca323b2384cec3b6420d2930ad8e8d2a31092947d2ba3a34c8e7f1f)
(k 7 10 0x10317a73145768e6930537792f485093baac919264863e4bc7fc857a9b2768f97a4a4ab81afc2af532473f4d834cfd2626c935789b7f83bd264d97f0906b1dd262f5574dcfce6ad0a147c48e7e426524253f7faf536034a2d5610b3f39c9c39a5c25d7a17b094295d7ea3))
(br 151
(br 86
(k 6 9 0x8489921a269b16aa324c54c89d15365152681136455513dc2a7579ac266e2147740c17e2693a29cc1095090d3655d3b3986d1a5460ca3694534c25268f)
(k 7 10 0x5344d97ea8a128aaf42acee4fc5549945544f77d8852f52340c3c8d64392e9384c744fe3a23e9b2a8bd1551da887717f030d626caa93a284d9cc49a3e12ed116a092b04bcad1e4d8975fc263a4a42ba528b26a8ea53095e8bf17e10a9b2fcaf2923ddaa3))
(k 5 8 0x39a5c76a8c8aaa615f459a90595876a3b37908993ee7e9b26e4b8f29f90548dee8f)))))))
(br 130
(br 101
(br 75
(k 6 9 0x39986899ec8d97294a4c3d8da2361be73293eaf45061a7525e7d91d9294d474bd23695c36822432f4645ed3c329732b61a944e62614e464c4a51f4b99a88dd4d2344d3681)
(k 7 11 0x12729a56a047b8eea79f4408f737c941e5fe8d8a9c8502a7094c8c87cd45c8572056b2b3e893ca63a0817b94ea128e7b9bd7a28e18e8661c3c294751a4ef2306f7ba8f2b2564dc9e1a8b186458f25a92f46c7d98679141879bc2e902b53b92924f0d3fd1b53a4c48eae5390d21a8ea8495ad64e2d4799bdee8f))
(br 94
(k 7 11 0x77a5c7791b53cac46d2e4599432a521425d8d87d284869be721fef7236972864a9b12546cfe0f6c31bd2246c6545afc2369315786a369ba2cee26e8b5385d21a124f722e6f391377bc9423b377b892a73373dcfe1165d3ba85363dc2ea7292a0461840cfe4a915fbcc49861a1c9fa3693097d45f676a6d4221d7e3fcf746d2ead)
(br 87
(k 6 10 0x30d15574e32b14b1bcf6a710b37a6c4ae4a24c24d8f23539f60a54583ca9d26698689b14e933683ca9c459dc9b76b0430d224b8ff242ed1d44fc6391a26455e6814d926ad)
(br 73
(br 86
(k 4 6 0x43434cdc3b5421d43da056b3f304539e71b)
(br 96
(k 7 11 0x44cf6a71b455d4e7dc349a87b4be52ed0755392f4ddf71d2ba494a78e8a7252777695d47494bb58e49cc729c3cd0f46c3ecf254d2337d5d739b9dc0f737769f653a6e1a0da55e1a8ea9c1b4df253ec368c723e3a2529c9746d37d7431c8f18e6f9cbb65669)
(k 7 12 0x1424756a76b1c0f5239f81a46d4da33539389bb1e360691ecfd1b9592b26f1b48c36ad493a46958e23693f3bd2b349beaf2516a768694785311f2b77876a1b3946d4ea325e4591b538a09bcb50f64acd2a73682067f2b44c3b94f1b11626f253781e66f1b539a61a5048d93f55d4b95a264e43ba466e7b0a79c895a273f25727378939299fd75426976849cdf252d49ba9e3af3)))
(br 80
(br 86
(k 5 8 0x1fe76a1c9712247834a3d0ea30c73a8ba40891903514e5f676a6cc3)
(k 7 12 0xa314e61bcd212d4c11e630495116608875191e553489b272a33ac34408a330453a3cd26d16a3fc9faa29cd5c21aaf4348e4a30c1569b310f729d164350e6923692c754629c870d28e91daea2d8210ea32562067e9b043cad46a70aecad4f21a8ecdd364dd4e8b11643b0de65d2429f82ea6e361d4ae9a54614195c6d3f79827f5d949a582ed))
(k 6 8 0x7330c538b53b51e2367b4b8a73b53661ab46188b3b53623b230819ccdd4e2a28f1417ba6ca7a564e48ed766e8b378a73b443b0d7ef3))))))
(br 118
(br 95
(br 121
(k 6 8 0x137371dc272794a89b9ec9b0f2a0a6e734287940a9c3b88fa273748e1a1435110a174ff23d4309958b523e89d045063e509ee7e87)
(br 96
(k 6 10 0x2144350e479a42af0347d5423cae226853d881ca65e40c94cbc7f9298691e21d370e52939d5e3a2931d25681ca49583dda63e24f494a6ae9cc34d27913608f8ec8d0e21cff23cd2a1)
(k 7 12 0x970d28f24630c4295c698783c87184a5c94a9e3e435210d2a09c64ea310393a6e2431f40caa24681a3c528852a83d2b48f34a8e7e14255a8c28a978fa6e93a3d172510951842c9c972b4e640cad4081419bc2692426ae4263f231431324e47509aba56aac0d1f2f1298f891a268508f8ea531f9f9094a57a4bd2924e97a2c2ae3a94cfe06fd)))
(br 90
(br 151
(k 6 8 0x10e4dc87499034bc4c4388b46d2efb12b4992e1029731c63a56879190931c49cae6e8f1f60e69723ce226a95a4cc39b823e569330d0e77)
(k 7 9 0x429263bc744751e1271d53bcc3d8a7a191d11d3dcfd097e87b23a23a7995a4de74b05721d1e12b42d2c4ae3a930beb18e27515a286865052343d4b95a1d4ea314e10e9312b9b87b93a3c27884a8493a4e56a77991d505fa1414394f3f12e147414394149cae3713))
(br 80
(br 86
(k 6 10 0x44e8213748d4189a1cd30d28a26d4690bfc23697a4c89a5e9b086bed2b43b0e8a811132d92e0d29323a34a1e46081318f7210c63dc4c34a4e6e8f)
(k 7 11 0x9fa072f4844de42466261372f0874dc4d0b1b0a711f2395890c6c24a8734c3d36494ab174439a632a323a49e3212b53937139b9372272926f1d09b9375390f138dc66ba11f2b1dca74643b90a4a4bb3784bcc1ed4e23c44ca322c8f34a9c3fd4e47a1e564742e5272f04dd729323e5e693b80c67b9bc4c25f372394b3b84dc765d43cac1cc8536c1))
(br 85
(k 6 10 0x7ea6c2648f8ca540bf1b23c7e9378da9e7711f7ea369b3ca33212828ca8c4dcf64dd3f8d88f21682304fd4d8fd2be3313)
(br 75
(k 7 11 0x44d1f40c770a61e4ee9908ea132f3b9368f0d64ad1347ca62f536a30a321d13a092f5051d3cab44ac25ea0c6d7a9b5183ca274156c3c97881a42792431b7e84392f21b1b89d04398af3d9e55afb047d0f2344c9356897c8c1dc6b97a4c8dc4d32084cbe3f2344d1e23d1b24d4719)
(k 7 10 0x49986a725e9b1362ae95a6e5e9913615cc3232959a51b53a8c95897ae536c11535054e618a710a4acd287518959a440cbd36ad09bc4d217e89b5558224c569fa9b09b2369339899126fd2b50277095a16367e95a8728612b3dd0d824fca2a04b97e93f2cb218da9c3d91f07b57a3f214db1cf2fb))))))
(br 142
(br 95
(br 121
(k 7 12 0x4fe3e246992d50a3fd095e8ef3703cd14c146c4d50a50c266e51486d4486d5e3e47d3755dfe434a52af23135a096a739fa1ca2884cd66e47ca5cdd2b7fa9c2f532237232829bbfd0a2ae9bcac50a1b3f4d8a126e95ced1ef7)
(br 141
(k 7 11 0x852f4429324dcd25ea8c0bb094c9421c475132655eb0c5097b130e65045ea65461473dd374c9dd86a5282ff11612a4794e459a49094755d3fa4a64ee22caead2909d421d16b12421ef49b1abaab95d4867e994289b09baea1269508692647dcbd7b23)
(br 151
(k 6 8 0x28cc32ac54d0a3b97a730b5429458f8ab8197b35146819f6232a3848ab6192520709304e6a50699294984915485099b83ba6484c555723)
(k 7 12 0x8b1fea713f9190348d4e40d32464a1849f7571239f9ee0751166991c3461bfc73ab8ff1cc3fd32c33d855a85032062d50a9929442af41cd0d3fd4e3fe4e29d4b9b8ff0a184cddee695190313f8f92781a9424f537f8b3a6f3f3de4649e066947c944fc51cdd4a17a618bd51c9c28e7f1f27f13a38ab1628f93f81a3e46fd))))
(br 125
(br 151
(k 7 11 0x93126b51269712624d6a232cb0793ba32990794cab52e730ad498af7b89194aaf2a691a429b0e2569fa13d32933b9293f4ad2968da12a88399867732c93a292390a652e650af7b92e133511261c4ba52d1448d3252c84eeab)
(k 7 11 0x13744d2128a0f70940cc7a59ef251ee1e463d2c9da6eb13deae31cab3fd3748686c114747e5225d473dd5648d8e0ca4853656d0c39a26499ee6efd23232a26909eecb05ed1e5609356cde263fc4985ed96473790852a474118626cef4854991cddef1b))
(br 90
(br 88
(k 6 8 0x29c8f3cc7ec0c3bc91bf477c6ec2236a72461df2f9ba8e568506f52d23428f74592b0de9122d4e3dca5a472b4651ecb)
(k 7 11 0x53926fd1faa30fd519eecb1fa659dc798ef29d46505972b1fb19050a8d0e1fb0921265d2c778ee65cbcf744d2e52c9bcbc8dc4d26ad08f8186b4280fd9b9ae5eef18e438f28f15197a37134989fcdcfd2127e879a1d2c4269630c8da4e6e4549bc26472f3dcee11f2325c4ba8d1312e47bdd9699))
(br 85
(k 7 11 0x13b7bd040934cc6c3de129189dbde82fd778ef50d411de84cdc9dbdd1e6525e4bc2864af77794b4bd21a188dbde8216184cbc1e5332124661bde6e7725e8990323f5d47c6444d19609238d9ee3dc899eefda091b23f2f8488fa472f3de4a9b)
(br 80
(k 7 11 0x12529d094798e9314e618c34269624b2b7bbfc6091314ea315ac3a392652cf7485fe44ca324c29d4689c347f8f337bdcd2136a321261ab57a2268d91b79a9c45a7e4fe96978f37bc941a5467994b4bd27091fe32b0cbb3709bae909485fe32853b0456a6d8e32c92a8c43ab57a0c146d4e46cff0aa7ba3e4b5115a53c54609466591f091e644e1a8d8c16388b28c63d2d1324af747d74d323)
(k 7 10 0x7bc94b1212818a74994d4957aa32564bcca46c90a2a84cbcee9928214a8f3b8991df41328bd4dbf4b09614c9218692f8db2c0cba5a2741206a73a9411e532ad1095154a58903518f72132f4c8a89ee99569092bcf740dfa44d2f3dd9719))))))
(br 94
(br 80
(k 7 9 0x48d295042468761a12ad1099492191b2c98a7222e9a91853c4cf72fe82f3236658c35694d7f863d04bf79c5426e9b7b87bcac909ee9b65894a467fcac1266e126467fa6d4648c85a471b136811ee84bfc4be46c75686908707a8b34c34ff2057f25)
(br 95
(k 7 9 0x12913f9184295e52215ff252530d253550f34d4a52b8711e622b1b97a44853992f2b486a2b1b11b4fcf74dbcd034110a505e622c4cc2421612f39a9214c42127f91d0529141919230bc818e24b94a2dfa65)
(k 7 11 0x9b1090c6a9a17254da8c7fa82ad0ca97a8261b2c1dc9b1ee657e921136b18d8329ac1e8ca7726e5e14c959ac3ea9caa873a0a6c7e9954619412f9bc25fa89d055a1944d4ca90b0d410815ccbd97232820ee4d8a741243297e8a765894d547e8fd32e46236fd97d052e48d2910924c8b25d964865f3503b92f2f94bf4cafb)))
(br 148
(br 126
(k 7 12 0x712c4a5d04a7916486767908b909948da4681c64a5a322331f0ca8ccdd1e2473721292c7d361e43bd0497a4251995deab1368c8194793dc7e9618e53a124eeda529e4172813d996421dc2050e790ee652069797bec3ee5e426961e48f9f72f408fb1231958ad448d1608f91a2e3e2ae4892e1754e8b8194913f9292345c7c1171f49efa4c647034c881c954abf)
(k 7 12 0x16ab13ed0f44c5596a43cab21eb597c942fd8244d9622cbf7991916a408bb4b2fe4b5d116328c155a3230481a2d7e14ec132e1e25eab25ea10babf92d3449d09919232d465bed622869ba1e7d942c10b130e1e7db2e422acfb13240ad49c8a779a8460853cad4765c3e26424692944c8d252a13251313c96208bab994459e4a144cd252b049c84c9a4a59f9412af3784bcd7f0d))
(br 154
(br 86
(k 6 10 0x44cf74bc7d9e47b91ebf0bf47821e5f3f49ad43b94e12681cbccb3dd2e3ccc35f8930939fa1c498734785d24d0f09196f75a8731233ce76c30773987761c7c538f661c0c3ed4e4bb2cf299)
(br 134
(k 6 10 0x7b5fa648497eb11ee7db2c30d32f3084aa7231ed0b4c891a1ec11f6cb589e42fe4a3ec4bc8d962149979d0424cf72fde63dd960bf84c945fbcc7bb2d3232d62b5)
(k 7 11 0x32cf318265ac4519096588fa26162c14dc8d564bcc11fea30997fb2e1e4bccb7d845bcccb04394e8591891a3d96b15a889b2c6591f55a645598265ac6ba7d0f70fa794c946204b9658cb10b2c54e1fecb619e61e23e9b14f4784be3e993b9367913207791a658265558651e430cf3304ca07761a94f25d5f91514665b0c7b9e625d968112f42c7bb0d4a1e455b04f73ea6440d461f58265ac6334d)))
(br 88
(k 7 11 0x1967f9e67d0fa2ad468d99679d343ed96515e627f0918249c8daaf093ccc465c8646236bf3cc5392e454f323a68ab17e2fcaf216471b25629e46cb1965391e0d2992157ef3a0c34a096a5f865d044fe3e81afde648425cab4d88f5f853c0c5391ec78cce453c9b0d2bf3c84bd3c55cee334d14e5f93f0a6ef9d822d565326d5e14e4651eb565d0646fd)
(br 82
(br 166
(k 7 12 0x10d10d65d04c324a858819ac97a367b9dc4591540cf792a3c49a06a3053a09860b98acbe4a4850386b2c90a36579214588dc34efa0890b2d86fd91a5c46d2f3dd324bd820ca454a6264c13bc8c4c947417792512fa4885a5ec78fa653608fcbd169714689cdcf747aac7e891c3440e46fd4c87328cf347c4bc0e4a11b3ba644a922a321a5191b7ea5d86bf)
(k 6 9 0x11f1568f28c91b2c26c7746d7e2acbf47849a5cab23ebf5184bc8d970d21a7797e2feae578ef9d877a5d960eeab2fe16fd))
(br 166
(k 7 13 0x8fd061abf0f7a08909e49b4accb878c35f89332e32ff1158695d0619e4f723e1e60665d2cfa5055b1526240cab0d1263b9168d9eefd4b81e47bd04a61f4f732bbc7ba3c466424a9414bc8fb0cf22e6ef7b9dc63a928fa6d562b41a4f254515a0c3486a3e24432aaf3181bf57f23)
(k 7 8 0x7baac65957150bf8aab45f8ab2fe163bc84a26c71f65f89363d5d3b91bf42d4ab7f87ea5c4ba9e4623f0b1fa65c8e2624a95bfdee4951b47c558fd34c8cff28a21c3aa6d0a0fec33b94748cff34bcd7f0d)))))))))))
(br 99
(br 80
(br 142
(br 86
(k 6 8 0x8c9213cbec3dd2126e8fcbe47092124b5213ca6444c909e53242aac0f28cd0df612f50e92755a89197b254bc43a6ef384884a426121a909e443ad53283)
(br 96
(k 7 11 0xa99e7371539bbec798859192f25e4b137aca12f31093a8874c95d34c8d060ba1750e9913789a0a6913325425272b06ba49051ad2a10e4aa644191622d0e5daec64f50f70ee5d4c87ba664a25e6184895a6e6152c90a15f69b)
(k 7 11 0x2d45ac944ae2a4de125abcc5a83c922fba68b51370992adc3ecb53c88b3d562850f27b877c8e5e8d9e62d42991e4251597c8cf30b516a84c8e5e1e5154243790eb579a0c90923485093c8951e43ca1d6a93958f71e697c244989525d5d41ad632212611275b9e48d83bc85135ba153699)))
(br 94
(k 6 9 0x7bc8d327f15a79a5e8308310e9b979e68b09322de66d22a929234952d97843c8c5064697a0d5a1fd6e4bc9ba0c959ee4de5e8b79c240ee35cad1626d6e3ec97887a0c255a91)
(br 130
(k 7 10 0x21a2eae4a7126b510b5ac947d90d5aadc9690d4b496a1b395a89c9494e497c66264e6566d8abcc90845d767246434ca4539f6ae8a73ed5d34ce4da52d270da1b4d339968256a73ee726986b049c869122434d3397d840cbd6aad)
(br 88
(k 6 10 0x41cb431a164852d45519919571b2dc8688596a2a25b2321a96cdd4e29b15109919392830995c3442672a68794c8993d50b2d41bcc22b23419f620e12ad)
(br 148
(k 6 9 0x608bb4d1e65b90b42853bccb725e859134bcda4bd1334b054a21c60a548c89093d362945f1a47a794ccb4848a59c81e5329b85879c2495b04d30d)
(k 7 11 0x790b54562652c973cab45696a05acad06f37b90b126f389c34435064b4c14988b12d97a1454cad969e41a65a86b06464842b4f32d1161e536c185d3430526a09134842272d4569a690990f2b796a1a1e55b41918a69a5e6454990da1b6332524aad1e660932928992b6832d978c1484ad2430d12192913a0cb616a5))))))
(br 90
(br 76
(br 73
(k 7 10 0x4747723c3f682256a5a0ca59de3a871373d8ef4dc1566f192469b867b38f3496972b8ea5426eed958958e72305539cdd1e15487232a591952c8776cac2e8ab3741895c75df2f1e63f65e1fb411fb2f4791b4bc97c663b13)
(br 59
(k 7 12 0x47686ab08b7d91d43646217373ec7e94355e3b2339906a5a1c868fd9491f48d1b768a3aae8fa7f2310639cdc7da6e22c479ce476752e3a9507ed047da3647c7646f7028a8a974ed8fd0ce62ae0622b1d256a1bb4ab216779494b6867391891cb4fd0b29b9de2ec744dc8791bb5072f)
(k 7 12 0x44c4ade639a268f2828e8f27b91d898fd28ef358a0c0538596297c8d163d87eac494a6b2f05597bb50623c41a1c91891bf506b110647c4cb71f07da2d2a2467da2cbe4bc98c8d1f44ca097d1d2e479a5e654ad068503d97d562c49a914951624a9ed1e2551347447922b14bd0703)))
(br 88
(k 7 12 0x434f29492b8ea1408547cb52e40d2ab724e428f53989cabe461f51e2baa4a6b2d0a1d7503578831474d55e6b9585bd25eb1d4891f23b2321a4a65b4f12345cac57c652ac111d4192a40d1e1234ad16af10da793795a14a38ae974819bbd54ef323296915578817a9394a50a5648cc8c81a051e05594a327aa052e1f7290af8ec652afd)
(k 7 12 0x8495ac1089a56af3d5e60772565a515b95a3d49310d49bcd72172753d4af25a868798ea4d830503aab51e08ed2d4e794989ca9697a4c46cf6955c9054bc1e7231263bc6e0b5d0c12b50e48e0a1031ca0c81a3c9cc7e5f350f69548bb45b8773d482c64f6232f3768790f2438d71925e3d4af8cc148cbb55a12f42e4a76a3c4154e13982a9ddaf32969792f76bf57281)))
(br 85
(br 96
(br 76
(k 7 11 0x53c8c328731e4854d88ecdc909ee97a3b233bd2491876ce4f24752f07322d6297c8eab1f041c8cca48d2f3bc0c97a463f55d8f92f2bb1d498fd24f1d81c649a9de9791d15350cef39a474b0a53b8cb03909234d43e94f294762606591a0c34903338e642a9d632d)
(k 6 9 0xed41425e4b60a733b9430d3234154ea5232969234b50a7aac44bd0512d476424760a1a51d89a9d4a9308f9e5da0f2ed428f71e4368ed3ca4c349fd4a9b))
(br 76
(br 66
(k 6 9 0x6520c4e4f24e5217d8fda08f70fb3ed843de4a97d3e5a5312f485162565a25b2f4e491ae6fd3c9237b8790f214e5a95246f73e9dc89a421d44852d39adcf222691cb5ee9b)
(br 60
(k 7 11 0x11d21a76a3a9315a869db1f23a76897c8d5b031da8d89340c9bc765f0925e50616090c8d37373bc5ba3b134991942d1d48c8ebb63e4bd1f246fb46606fd25e25e774b839c7d131ec2167739d0c4da3e77cbe965ac34d0c89c6d2f9390b48c86a6b132529ad54538f6ed9c891947338f6fd217432263bceeb74be072d)
(k 6 10 0x40c7b9dc9b29290994a687d26e523dc32c84958e9db2d1531a6469784de92f72563b19123908fd4a92f48dee454a1c8442d2f48dfa8ca55138f89799c97c260661)))
(k 5 7 0x91a2d2afb1234b4a6a7212ad2327a8a74b92afd)))
(br 125
(br 96
(k 7 12 0x2bc40d1d2c469488774a90a40cb1206953da9c4a51d415622c52a434a3c74ed48d328303dbb54e215321cd4a29452ca4378853cc752a2944e646af82896c14732468ea15628b1ee2be0a48486a42797689c9e476a156e2472123b1325276ae444d0ab74c88b23a5b9e54a9b)
(br 76
(k 7 12 0xf24a5622c47953c0c44c89c247956962226ad1438ea46fd08ea42ed48dfa79539cc3c9533987ea36770a6454852548c91932c843f672793badc7eac6468b0e63dc42c86462144890b1d8992346c4863ead089cb67228e4f48d0ab73ca6c4b50a5e9237e8fd44c8e9da919e54e1de4bc8d19589433f4ff1fa40e42ed0589ee3cbf6ae22a90a5abda1c8d5a83)
(k 7 11 0x829da5e8af17b091da79a085ea1ca58e83b51da1a0cd2414ed1da97121769e4f6ad12d2f48eabe463d8f723a5e8d32310a5e8d3134dadc14e528955e8951029b3dca41ed2aed7e8a525c3f502489390699ccb4f248d1342a6d6eb912e2571d12f2345894a329503d97b4f2a68b9481725345a1646977e88313926a918eb2d3c92346c39ce612975689140c91a2d6eb1)))
(br 130
(br 96
(k 7 12 0x930755795a8312b13641ce55e5892d12796d3d4a8b0f65b891cdd5e26d5a2729323c1eb2197a6d4aed12a42d234ad223cd1322622de6af0459a64e3b54f4ad2344e7242cf348d1339cb4f2123349137a95eb14192323291cdc12252d4d1d92cac8ea0c3b64e348a7cb48dbb6a68e9e526a7)
(k 7 12 0x8b29c23de65b895a2cb75eae4568b13cc0fa1eae4a59c889ce4972c69e76adc53ab65a79022d2529f1341abc3b672272f5478ed38a9de624c8f0fa5e92713126ef29e9ca4a76a6d6e1e4579137a97b4f08cabcbd41c942063220cd2a70839cbb55a91))
(br 75
(br 88
(k 7 11 0x3cbf405539cb51e4b506991393c9230f7439688e91350e1653c8f20e472d7ea36a70318a67ad0d1e539063f63217b2117b15029d3d2b47cb4539410b942a5a5ed3ca68cbf6468b119858ad9187aab4358834c9531ec6b20d5b2d2f65e8d85ed4d1301c6ae8323e3e5ec8dfb09)
(k 7 11 0x47a9c212bd3b536b721225aa0c257a1e48fc65daad1094b5213b92d2068f5b90317a44e121dcf2217131e65a732121fabd4243b9e6463fc8992f908f32396a0d5a126fd236246ad3f4ed8c87ea367996c8417b410f296c750b7ea371353a6448d7a494ed12d92a951e10a91af424b2d85a9440cf640e5eed7e839a5e89a46bd05ec8dfa84a5a3ca94ed5b88cbf5090fd8ca5b210fd84a3296c4d32b9))
(k 7 11 0x3b47687b409fa60abc48894bf502a71da207237e88fbb4ff48c9bbcc48dfa26e9379c4c919db2153a641398fa1dda494a7242ed408fd1ee911e6790f39a9ff2d14b3c8ed97a431f243034cab48492a1827d24709479321823cd5a915389aa5e2be46c111595bcd16b1)))))))
(br 94
(br 72
(br 92
(k 7 11 0xa124c3edfa20d3265a5c3b4fb7e90579abc22caf469f632d2e1ea7b0f67750adc7e8fd76892a82970f725e5efb428ed1dc89a5cf765891bdd13123378e62832331a5c7ba844a86397bec3ee5a3ee4222ced9c830cac9fcb52192c156e3dd2f226589ef0f0ed9796e7bbed329b)
(br 127
(k 7 10 0x16e65becc31465b95a54c4dbecc38a9a47790a2fd6e658ed30c76adc61b2e43291f618651c6d7e0e67bc94cb2471b468bf1ee8d1365fd562a2b49b1eebf1063bd2e7f09751bb65a991ee484f75689b5b85092e9b51890c8c58a42fb8d9230f791cac50cdde61dcfb1590d28756a8596034ab5066192b51c9452bcd7f09)
(br 141
(br 95
(k 7 10 0x1e64ad46690f6918ad39bec918349cd6e0d2b719d468b0458ee699189b7994651c43c8ca513f48536b739c2426e467986b1c54699051a54a1458993b839d6c771428ba484bbec949021cd4b5ba992929656c3)
(br 75
(k 7 10 0x12948c91cbcd64abbc778a165884a8c9910951bb4d72b1da1ad3232cef84ab49ca520c7054a64a2dc2dcc7297d86306397adc29f2f31c8e121472b25284d4dda9b196414659ccb21f4fb3b4c32489192448c9321849210a591bdd3277)
(k 7 9 0x65adc35cac28dde48d9635ab4909ee82882adc93568c3579dc4266e7b8f720a859e7372b921414f73b93744cf705b4ae73050ea399233bc856e9b0a31967da4cce1fc7b5b8b74d9231f676adc9330ceea1)))
(br 148
(k 7 12 0x4b52f2f25ebf2c42fe7e25c9b2fe5a2347793697186bf8484b9ac7aa0c15387c94de76a6c25f2d4c98640d254be12bf2ba8c2427726e5a0d69712e579dc2b92e9b7d90b1cc528c315d472d5fbf41aca34b942cb03b93739828cb1dc4b50989a0a17e429b469131f695226918e61f72d424c69b4b94226ca322c84953459cd7eb7)
(br 155
(br 64
(k 6 8 0x3ec7d9ec5fbcc6197e3dcaf30cbf34ab42269b4ba0a1a5f61bc8b5fadc44cf722abfa088325c79afe5a99)
(k 7 10 0xee22d368d116bf1e620a6f25a97186bf51854d36972fd6e590c31366f5196e3dc6f25ac316e8b5f9a426df6146ef1dd2e2351613f4da34977ba644b55a5196e2b5f63cc48d3649ab43ce46a313689add1a14a990f644d5397ab420c4dd4e5e77a8c4dadd2e28cc344c1a55a1a5460a32f23a695bc8c2de7e3bbcd7f09))
(k 5 6 0x2dd050b7569392dd368d0993b897add36971031cd6e44de6bf))))))
(br 87
(br 100
(k 7 11 0xad0ff2e51a4084ae367f9855b1509b5b89b2954608aa3a9b8d8a37f9855b09113359061e6b916e2b52b97cdc909214fd1325f2b35c6d2646d154243b66e8a93f3cd1b84c4c9b84b9ae363b54344d235bc85364a421e91add374dc6c26f093b536ff51a1425e36529132072f26c4da5d0225efb44c97a2690cdc3ba5c1966ea325e8987590a6d0afd)
(k 7 11 0x424f31391e709539064b84b94df6851029182148194a5c9b7dbf42560a1023ea5d095b92324626e5efb1f6957e826e5bc4c91bdd362c54e8d0b716f0b3fe5a09798d36b725e58bf646972464852f4984bcd632a4c91a5e9b5b8b14bc90a5f297ebed0ab9))
(br 81
(br 100
(br 132
(k 7 10 0x11a6b11abf2ce42cf34967e830c2529324693f27e3742a6c13242c75fa6507e996992a8fd3688317c6b19449435cbcae26cbf399650b2928e9b8a7a6ccba991d17f5d9f89bc7492a3a851da8ea5d1595c6c24b374d8a5b2d0e24b3f12f2b4192d4552546865d4c659373f25a8e93f92cad0aff)
(k 7 10 0x11d09b24ca445aa61171d95c6c8ea4a1a5daff2362632d23632c753292848d371b76850bb4db210992a9ee1964d89922d7f53116a7a4b2b8d85fc7553085a9c95ff150c27684d90f250ca8b5288b0e3290cb26dda45c6d0a2fd1f07b1fc855fc6c2a8c20aaf526ce61ef5b2432f32cdd32fd))
(br 80
(k 6 10 0x2a9eb291234dcd250410f5934c8e1a1534d9a5ff1525e4be6e13721e4b2326ef32724dde6558689191d9b9848e86d76a5c9bc56363cc92a5c9bc55ff09)
(br 88
(k 6 9 0x133214e420ca742c2411683272a74284de6a3fd354350a8384c3d050fd53986194fd4c885246654a494ce51b0da42bf61297)
(br 95
(k 7 10 0x91c6c46bfc968659ba367f83ce1b411e67fcb445994ab091161ec8b8d90b48e1a48d2f1171b07f91c34c2fd0d61ee5f0de348698d86f7fcb49252c7b93584cdc8dd549c8b784d049a96e7692b7fcb4ae26ef326f2f46cf726e8d9167bbf491a363dd17210fd46d4e4b95b4be6e7bc24ca85)
(k 7 12 0x434ff14e77a564dc6c249598aa7290a14538a7418830caa710f2b0e69b42c24fd10906f42a132b3d54e4ac85425362563fcc3090a74d8a795a15070f041ac6339ee8d9862a0832a9cc8d9ee657e92b5048d06b20e5e7e996121ff151ea2828395c261e0ae850735390661039c8cff77d3c539961da06778a73bd4f7e8fd1de9bcbe126521a3b6367fcae5a97)))))
(br 126
(br 100
(k 5 8 0x1130ef39a64425320928526636ad2521369b984e6a512f485134da041b54a48491a2697a1536b9)
(k 7 10 0x7b9dc418c26506591a2610a40d3df6b725a46e26a72821ce5a474fb12641cdc4be132332ab442c3b8d7238689ba1a8324652b0ccabf085849322648594839a664640ac42144be42659490925436ac42dcaa36c8447d2a89bb49294a5bc2e5a16e810f5358f73b8c32432f32a6412d3098d3622e168505342ac646b9))
(br 132
(br 76
(k 7 10 0x4a5574e44de3a76a271b05ca0cce2e52935913398ed26f1d24294a6e44ea72d32cbc0d6b72c65209aa5ab9358cb2f46e268524a2fe3646cb99788330cb92683ba2c3fb0c3b9ee358f5439cd4a2a72342c1ec835c8e72f46e2661)
(k 6 9 0x1546d124652dc3292386a52cb129285960c646e26852856e113a9cbc1ccbf30bfc44ea63b51d959df1b56b24909ee8987d1ee9792f89a156e05d36a94a10f68565ae410639cbc8ec6d5ab1))
(br 66
(k 7 11 0x45c6c11b538bf5b99422d1b32d56421f672237130ca35906b117e24c95c4cd6b796a64124d622a9098c76c4d361f4899841f6364956b2432c65a2e6a5544db264a1dc9b24b239c88dbed41324899ee136f7a086397963238a89192b899ac89a9c206464852f246f7318b789a6c1aca78dac65ab9)
(k 6 12 0x324b919229572cb0ad6492f1f49532d7225f37434b91ee97a271b1ee30d0244ca0986a58681ddef4130c35cbd724be37230f72fea641986ff4c8c92e424aa55cb2cdb15)))))))
(br 119
(br 96
(br 130
(k 6 9 0x12149cb9157aeca429cd2478695597339056ce64690bd45292316a435172751b2c93847956868e4a3a46699c94f1565bbec52836d0cd2a7948295163ecb546aac45a9d732d)
(br 148
(k 7 10 0x96a2e42b71324594b9296ea310d9187714e51d3e5aa11034a858c8c97963034583dc843da54b153bec42a5a14e8528451cb69e2dc2854a539b429646819462de5e8b3292f2069194b25f035287dc8d0346c84eeab1378588d1a5463f52d25b0b436a6264a51a4850d32d1225294b34a86464344cc9c51832a64b145adc5890d3488352a9e06bf)
(k 7 12 0x1cc9b8bf96a8c28e6e1ccff96c2c8fa96ae85197f2da4850ce52d2c8a72fc8d2852a3f64228c8591b210c28190abf86c8c4961617ea317e73242a5853c36072324690a4a4965b0ba6a94869fe575210bf98bf4296930d91ac428dfe1e4a3968659568d2c4a329696c2d6a26e96c2d7e1e4b907d4b6162fe1a990cb484f21f5329cac45745bcb440d6e774c8ad2ae72206b75ca364735)))
(br 90
(br 100
(k 7 12 0x47523135918c64088d923979cd324aadc5151b858853d4c64b496c6c504a697bf64681843ab4fd4190312347509979dc829234750997bd4e6135979cc8f11b97c8d0565a5c96a3a4155a11f9aab40da8f56cb4254ee429ea25d5b1d979050778ea564a47448def2d8d83de931d7eaac236958e82c8f24ad2b1d9783cc760a93)
(br 130
(k 6 8 0x2467e96adccb0ad435422dcad32d0221acb58ce42c31521b395b85120440a855a4359679049a468d2052eb9)
(br 142
(k 7 13 0x1092fc4be128d12b2b612a11031472f0918c74942c6cfd3c89b97f2f46cfd84ac484ac2ae897cdc97aacb0a5648d7f1ba4892a5f372ae6a544544f3612fe1a3f5094fd1b26e849514b44bc6d3fa48ab22a96cde6b2f21a7fa36bf0ab4192f25f3761bdcee18651cdc584f551a5e46d7f551ee4acf551a5e5fcfc3994649a36fd2c847cac11715b088dbed37ac9ee7714641afd2a99)
(k 7 13 0x2370b3fd2f10a65ae49c91a424ff0f28156973352ba4555a2e4ab46e5a7e8439153cd6429afe1a2b5254b49cc361615b1517f2d1465fc35fe4e43c9ee81997152b44bd225ccb42e65a32ea250cf30d22a9685fc9612ff0b92b50d9c8ad8492f96c2e6a99055ce63e849ea4bccb4e465c6c8d996ff8a849d96ff1598dc8e1a1e47ad045fce5fab1))))
(br 72
(br 130
(k 5 7 0xbf61a4a3d672a322a25f614965a2345ccb672b729e7d94e61830e93153488f20672ad)
(br 95
(k 6 12 0x42c39a0651ca424284cd51556a5a8e840e131d0a55196f2d94cbc2b502425fe20636c265325034c74ad15aa53991509942c7453a82949332d51c6c1cd231471b8e8a31865b8c351a64b129652fd)
(br 125
(k 6 9 0x1faa5132659fab11320d2618cb29475faa7077195164b4fd1971d318474fd90ca6060658ecbc234998ec8526b71fe22a810798abfe82264790f284bfe6a4843c9629098e3aad)
(k 7 13 0x1cca34cc2c2b65e518a37fd0428c9553856cbe121ee774cc74146995bca42b54a1465b94b2d9484256f3704192651cde124dd86ad8ea8440856a9d4a4d5152822ba1697cb51d0b722bf4ad4c851a9c99588a516e97a4a242a78d95b1d509353d4658f7568793dd6e2651b4a5472d0991965bae68216eb94e66a236cb40eb315103518a75b8b70eec365879568969eb434bc5cb2d1b4cc851b23))))
(br 81
(br 76
(k 7 12 0x2849aa5216e858d91d42d4148c91a172d2850386afc5f829c8dee1bc715baac4683deb27aa36462ae3a25a971eaa11fe94a3a32afc11b96c75eeab428ff28442aac23a858dafe121eb2308532afdfa59096bfd424b422ab73de5a53558ab284869fa5563a8523a9491d1a5561e4857fcb57e95)
(k 7 12 0x4e4794247a8f5968bf3d6423d442afe132910a29cc33c89bcac1866ead10abf84c74618ad3484594e61d6461ca43d4ad619e6421e53915a698ac14368ab10391a9c509ea65a06c33c86907d22e9e4dd862848532c36ab42cbd682798a8ab22b2341672186a0aadfa43456c74214a11faf59baae12b1))
(br 126
(k 7 13 0x21232df6a514e5b83b9ea795597e9916e29f215c91b4252152b2408384b250a7a83cbee06b109340d6e5685d484f75597e18c8340d620f73baac5fa9421516b11ee31ab5931d14f52896c84bf3dc7925b530f553e9b2f11b2cc741e4ee4bd262ad0a7ad05322428ea642e6434f14a56c945594a56d059217e8b47c648f30315d29f2145bd56323)
(br 132
(k 7 10 0x10324c874a46589ba17595055aa516e658b732d4ab907723a96cbea62b52f4192112996cbd26484bf11d7d94f5265b2f81a644748340e5e292fb8dac48e8ab10b90ab439afe4a1cc9315a5597254d4b94c0e5e0e615b2149c7636c9)
(br 66
(k 7 9 0x11d1f63fd238a91b948b74d5239cac446d4e58845c0c35a42935b87b94d56990f52fd6e568953dd5616e5895a5590b243eca796a6a2468b3eca74692d3dc96a6a48e9b214c8fb25ea6a2a9ca37235885b9968dcb592b9)
(k 7 13 0x49464ab45cb2c58840adccb5c8b72ac418e6ff1721ea5cd3497c76aa4bc509eaf74791b1cccb13597a2d4b234cc545887aa3a1de5a8aaac3b942505271b4c88ea5f03132935b9033d4a1135435214c91a097cd4a28a90b4764299398732425332556770b15098d5a0a0cb50d91a6422a8d91a0a115a6a9529247057d891a2b4d4e682b92b59679))))))))
(br 129
(br 148
(br 95
(br 96
(k 6 9 0x52a0c3b4daa31628b10650883529dc4a8b9aac348ed2636b33a64ab922b145c9c4a84c9629121a6945adc4c89fbf522162913692a0b7589a516a7)
(k 7 12 0xa50a12965e992dc11f48eae97a2d62fd18630d09469093488b06dabc25921e49396e8b4ca8c5b90209729d16fd2dd6211757117270772052ec34cad44bd5729cb52048b4c896a9de6186a52646193f849168d5188128c5a89fd352f9686546a2d6e55d2714a5bcbc5bcfc2dd3258a2dfa91))
(br 59
(k 7 12 0x1574311f43d4e6723cf31564b4fd21eed08b1d53b0487b2c1395aadcfd305f61fb193ee7e16a7da32fd11ac18f8f312e55d6afd1f65a95e2954ec1a5a5429b2395897324fb1f6c18f8a7256b732e1f210ed2ac849da971095587b57b24265564bad63e43c528c92056a976588e9dab516a76c3e56304b5182ab1422acb54ca5c40addf72f)
(br 83
(k 7 13 0x508911e54a2dccb46c848fa5a879f62471f7a93f51cfb43e561742eb049fa86fd8cac40a590a45fa7986916a509ec90a26a5608618d2a1235460b54b51945b048ca46f3232fd589b4769e642d197e89121ab51e60fa7aad491215972d11f7a848cfd438cbf5621225ab2e26122cb1f6fd90a0491a1e18290c8c5b982fb43e5624492ad4ae8a5968fb8eb043ee7e12f4d8fbf63295)
(br 91
(k 6 8 0x16ac94644b8b57a858ad6324665689a3c4bcb15a90f12e87cbc47ac516cb1130953d92b45ac68e25a90994812125a89323cae5efb)
(br 75
(k 7 10 0x97ad4b141c7c5aa1216a84cbe26212b18fa8c7a88b8c8b10b1a3a971f4bdf6fd0b108cd5d628b7ea4a23e1ea8cac516fd93876cb65e8f08d5796a528ed212a516a84b265e1da791223ca9430cf2af05d89ad502cb)
(k 6 11 0x29447ac484865c3d82a30ab2c436a8cca2adea95a2610f325468b658a52adf7470b58c81168f58ad448556c11212553215d6a3d5da4651ea38f8a3232c18985288f5882fc8cc951a2d9727))))))
(br 118
(br 92
(k 6 7 0x10f0977e9831f0b74896a1ddfa9519625cb73061e2d44aabc9a92a978fcbc609fa24caf2dc2e9327ea5e5f13)
(br 85
(k 6 9 0x3ecf2898832fd4624e5b97c4a9dd6a99226a18bf928772fdfac9143538a3c7d433ee4223d4611b47899531331d1219ca357ec1)
(br 134
(k 6 7 0x23a349e4798f2b51e70917e21e7990a1243d232131d5aa642354644c3491aa3879217d834a643ba3416e694ca2d7ec1)
(k 7 10 0x15afb2fc458dab515a0db2f44d6a51b2444d215395a5f8909e48989797b255e2fc1e63f2f25f135a897065c8465c4d22a715a25e26b5a9a0414f4fa991d28d2f16f135a91f212509332f4b8b54245aa644c91349ea6c15f8a112f3bad4266c29710936a424aa9c14b57608994b8c193afe468f))))
(br 142
(br 85
(k 7 10 0x4bcee51a6451b240ee5b95afb979e4929f60777dcbe128512a2fc7d9e4951f68b4c82c6ba7d97e8b64bf43ec952863ee5e774c8770ee9564ad48f9f60598cac54e2dc5ba9d7e1472b52197bec2de7e97afceec1)
(k 7 11 0x8b1f64bd2125eb53b92a9912e2fd164ab24132ad4b94226429522c35f850afc7917e4d65e995a858a5c589432309758c644d53246562b50b75884b9425bc8c4be6ab54cafd1625c4ba572305bcac774cad434932bf0b748853a44b17e85ba656a0d72514ea6a175d60c652a8f092a84b184884ac49f8f24fcbf1de12995a853cac770774ca12bf60895b05f70d))
(br 121
(k 6 9 0x21aa758884c3497962b946c8c2bca74a88f518a2a9c968a77e9832758c649396e29681538572dc9696e8f10d91a9d62b511e106c1868b540afc40972c9)
(br 133
(br 95
(k 6 10 0x4bcad24e9fa8ab7090a5afd5894a4bd6e0951b5fb59048a665b3593a3c4c9920b734a2d82ab0b73f5623f52d4c82dd16990f241a95830d)
(k 7 11 0x5bcb45bc64192a3938569fab12042654b0d2e52e49c0f2814c8fd24509529234652d42562974787e95aa509a94b2115a3f556869e52e991720f2ad12efd55b24ef1f1fa3c946205226088129e8ca548fc84306335952848983192430f0ad8cd3c0b9a1c3c60c664251c7e6a1459ac648c873194ad96c3c3f64615b358cd3c25c912055a4358248d2d7ec7d62a7))
(br 88
(k 7 10 0x3f4459f6b706b22d4ecb12d3f5164659625d4d3f69e25cb51fa60a543ea5a1e49da7f197ea2ec28f17e25df653aac968fb5b8af658b711e7da5c25e9ea77eae43c8b91b4a3a5a8a9e5092d5960691e663570f24cd35820bf3cd65fb0d)
(br 100
(k 5 7 0xad2d45196e2fcfb97aac7e96e0f249435cd4234d72d97a5d96b9)
(br 154
(k 6 10 0x15a484796596e810bfa98ab979272dd1ac10ad3c8ad489825a840afc40b2cfba9860afd1f3ed56196a329abf86a6429d825b890a5d9649c4c83ca9596972de5eb9)
(k 7 9 0x25ca72dc4592a0f25fa4503530a322dfa4283ed2f1529cf2242979dd82ab22a1e5fa0ef3160c344e62a928fb2fc7da3eab24232c5947d2eb97e89fbf61a14e53d2e811467e8da28cb73c8a39dcb72a6a760aac3c8991e62a7e8952fd2160c369aa5)))))))))
(br 134
(br 96
(br 59
(br 130
(k 6 9 0x1cc26c551a67e54d433cd2339ca43989527ea1a4620e563cc739ba36bab9172142b9196a5a98790f2b946953126a1aa70f0f653c6c1e63b23e9a2948f142b9a9cacd339)
(k 7 12 0x2467da947d9e654c8d91a644c96a919f71d04291a9991842943092e439a942e532849f68d9491b213233ee3a284a1aa70f07ba19392149b9cea6fb1423988eaac994288515f5d46c8ddb2110f9a8ab2d452bee3af70ab2b479a85da42469284398f234aad1a4e411af354e6e426467d9cd4a0b734d74ab1da8e95791a0c41bcd32bf))
(br 69
(br 130
(k 6 9 0x49c690f39f85f94f3f348cb398bf21691d3d43161a3a86cb93ca42bccb58885962591e54a0bfb5a8ea115657a345395ea534ce45289b46849d368d294d2b9)
(br 95
(k 6 9 0x12911a0f6a74292942542ed076a85462dc46d428791a648f87314e43c8d0ab1096ac646214919465ba64a19493748c7349c5b8ab29e46858e854ccaa728c93a85da69)
(k 7 10 0x474508f2a526449cd248d0f137371da1a64685c9d32294257238e90f769a4294698f843c8d9699b3a8c10a999192d28451cb75ca341e4e693a96524dcfb8e84c9944d9e452936a10a5959368d76c844ad6a1472963e93ca65a54d2b87884a141370946d74538d226d9727918b74745b8969a49b53c8df6b1)))
(k 7 12 0x4c96282ad45a942a73ec44e5223e6e29e4648d297d8b924c53abe0b4f25229457c15722522bb378ea85321ec8d4a5051331d2c56a2523c95f05162b52528294a4dd238ea854e1299c90a937dcac264b10f792a361e1e430ae4a707946abe0a20c8d20a8e9e41e51aaf215f69b08323aa34c83f8de9925282a3a7b5082b93641a650abf)))
(br 90
(br 76
(br 59
(k 6 11 0x4ad1f13f55e568f90918597233ec7ea36ae8ed9ccdc919da8e8fd46c30ce243bec7e92942e724ae3737aca548d9fa0c285c94fd418974e4fd10b4ba3b1b61afc61a3af7)
(br 69
(k 7 10 0x3dc8f0ed15546588b147c7c4992a7b84bc8cb758bec16f2324df63cd062851f2b16224671439ee3ed2312343a8cf732829c8c2b90ea307143ac4f795b2c7ea1658c8ecdd0b51843a14a191832c7c9ca8586bf)
(k 7 12 0x11f186fb1872b15a959dacb1da15a65a1cb725e8219c973d8b785c4c32e826184ad974179bdc798a28aaf34193523d2928586bf042927678f8933ec8f1f73fa78a30de474ce9395887146a110643a157e95)))
(br 92
(k 6 8 0xf33f43ce73053dc82a2c9a91a768f382a544142860b254787babca779882a8482a5d972b1da32dee25b254e44bb2e0a77)
(k 7 12 0x30c4e61661df438a7256914750f792a364592b1d0cb3cd2594815f5985a0673051e68d9452371d3c8f394a12ed23a3cc4ad16cb17efd9483cd0a7eac24542465353a1e563f57e8b3c8fb1ac8fa3c44c3cd171fa09f68294c565e72b0793ce8a1e6a12152abf9c9230a725e46532469ca362b2854e54579cac7eafe12b1)))
(br 87
(br 88
(k 6 11 0x1e7151e7390a6a6d6e659e620acb28c82bce723ce2a8b22a455960a791c5509799b448df63ed0b09b5bc8d2efd055c8df65392a48c859e60fd5394e474f2123ee529188379cad1685)
(k 7 11 0x56a5cf321090a3652475da850ad3cd4b151e61e45510a3c8c32aa0469296522827982ce429596234ed519e60858d96f233ccef090791f614f39898b732e43290f39c89b429ef414087726d130f2cb3cc91a8629e267ba151a768cb4b449a263b59679ce60ab9))
(br 81
(k 7 12 0xbf11a34a9c53894a9e565fb0c5fbb428450a1446c54fd918792161e968791a4455393ca843f64650a5a855fa642151f4d9968795619c0c337849fa6923a9a9da96a467b86f0ca6b5ba157e1e449d153c9a41e61e82b2c4accb90a1248e1e23d568558894a0a48d6248d4f4f10e234b1137849a54f2b0ba36a6c4251a3490b48d3276afd428b)
(br 92
(k 7 11 0x1f65320c9507da46a124689cb4a66325a7da1625426431a16364b5fab191a0a8b12a3594e418c34b5234151e8d8855b83cc8c76c15972b142928a15b92d7e9134d47ba268d428ed48d0565a6c8d9fa4a44c9fa65c8e427ba0a77)
(k 7 15 0x29482ce52907dadcad82a3a2b54a14acb0a5acc6dda7915a45a5246c8f11e8b5291b76c2416e45a84f222d0a84879109296532d212857eac44b642589ee898c332a9e568c35f896c2c968f27ea1323b38284a656bec8f29e56a9c91a5acb2fea625a48646cb24cc39584991e43c90c8d96b72ac7eac446cc350afd16216790f2ab10b3cab4f72fc5f88fafcf77eb0c919865f9ee1151d25b0b3ca94ee99))))))
(br 74
(br 149
(br 96
(k 7 12 0x8dacc142beba29d425a97e7dc744989914296c14f64b562127929f6aec64aeca44d946994688d132bf126b50af24e938cc942bd3652c8549bee3aff049d7632264294d68da364a294992c5239688d24d2d8281ac55509271914249a648285ba46a124e32246a124d335d8ea3c20c792869a9692d8294f21f252734d1270a26782cb43396e22d3618c6757d751ab9)
(br 90
(k 7 10 0x264c92e5151932509dc95921728d948b7173251167b95ef39a8a12bc7d24479ae60b5d091a3cff798b7132f39a8b90ee41946ff10af364823d6240ce4c92e60b2d13f4295e1924cc9457a8a96bcdfe0baa115e42ac45f8ee99326360baa12c46183c8c2c33b926993251f1d1f6185278ca1e978498aa992e6724651d099154918ecfc10e998e9232d1225cce5e626f1d4c55112e4c90b2d0b949ce636ed)
(br 72
(k 7 11 0x2be33351423ccb757c14173391e7158c94229cb72845b946af82d34798a330d4a2dcf358830de653cfb30e37490b78d91f3909b5bae60b2d16e3cc3a8d2a353896bcc5097f1b618214c6b77da4b1d1398c84794628cf3398f90a23c42a9c9cadcb99685196eff0c38ca4623e9796a3c5bae542ed)
(k 7 10 0x284af15982a5276992a30a12be3a142a37685babc0ae99618993269e3fd1b76a8e5a79092ae4ee5096e23aa13248e9928f5184187da356eb957c542869a1fe991fe79ac65a132a18e92d285da2c54f11d48d16b7173253b43fe5a1a422e371dae91d9287fa372d76a8d9285))))
(br 87
(k 6 11 0x60a9c3ec91a0aa78d95629e534f1da186fb7e96e0932320d827703edfa76a456e106b1235829b09151844d22ed5b8ff60c640fb27a35821164dbecaeb056e2c5fab9)
(br 59
(k 7 9 0x7932496ae44288fb0d731b3f4509722950514f1d3b636186a70ce2fd1ea57e8fb137235ba445c85cc147dc754248c5cc947f8e6fb528bf3ed0f25a7ec8c498e6ff1f71d4c91b3fc7eca5050a1a37377dc754ec1)
(br 73
(k 6 7 0x509934f0da1e5da7ec649b0a64d9164b4fd4753225282ae4272794daddf64a4a513196c147dc754ec1)
(br 80
(k 7 9 0x41482d34495ff2d14aed1fe53a8c82b0482a5a1f6b7146a716e47d1e97a681ecc347a45db1918211d8da2e460fb8dc74ed2ae264b54d47431a5c99618c9125649294ccb461a34132858dc747fbb546bf)
(k 7 10 0x2e525264b7099465624a572fd023d6252afdfa5ba44529da232ab13946cf27eafd3264a8c5894a2957e1332951b048f8ab538ab26425e5ab1156ed146c9a782e50655a64ed1724b51d0f6559feed5bb25360f748e3a48c949fe8ea8e5a9925aed08ea65251feed51b257e85))))))
(br 118
(br 72
(k 6 11 0x13747d0f3ec87a6f651472332c5b9848c8af8290514e5bbed0f09923cb7b2cdcf22dca716e572051b39047a9cb79ba532719632d6e54d4e73)
(k 7 12 0x9b4296e65abca329412357a163629c92c9d462bc8ca9d96a10935b8fb2fd562fc5faad46990ca828f2578832fca9a3a79539463d4bf5585fa8c418fb47cee5faad1a2ac9399432e4e3d4e6795291b47d37252479568512f3ca5327509470aba3c7d2706539cdc9b96efb08d9cc3c32cbf2ae8e0caab2866e93c8d32c1))
(br 142
(br 125
(k 6 8 0xfd4ad1b0e62dd0a1fa4acbf42ac4558e6994bcbc24c64a163624c49891578c942c8d6e1dc4ca6dfa48c55a143b9cd8337)
(k 7 11 0x5098248ca4216367e98279264c9122588bf42c48cad274de522acbf11e55c8c48c938d85f956657ecdd32137a19276592b2fc95bdd378da1493a6e4cbf5935d0a1142bf51858afdfa658f50ab3bcdd2b32c8d91b7b8fd46e46bf4cb0c48d9646d235f891cbc2e9971b95851bdcfd1862e84b9dcbf12e42a6e461dc9339c6e6f09))
(br 126
(br 148
(k 6 11 0x1943d491d3d6253d3225ea7c6d0b47d4b2d05392f1f968773d66eab0f296a4648d32bf1222dd322a697a5d4a12e7912f2d58bec39a4e28d0a1634348d2ec9)
(k 7 11 0x2a6b71f6b917eab1325c9373caa62ac7aa5e5e32d86a51ea5f8971eaab2fc3daa84be9e9796857a5d6126cbf12eb2bd4f22ba4f1cd274547aa5e32b11565792f5957254d2f5286b20c8f196532fc1d55e9b58b249695646cab2c57e2dc9749d930b))
(br 150
(br 75
(k 7 11 0xb925253cbf91ac44db244a4b94094a14f91a15621b59292a3c2156208591a6d1ab7129415724a51a24ab9528495728d24aa564b2c47eca7b8e66592f1f6a7c6e461cd2323e48df65fc6c32adc5bb2e5299)
(k 7 10 0x20a32c46ade529105bca5229920a1374699652c120a14aa3649234c9844c99642d232356e1568d16e9929465ac582730b9216999a9352a65ca372358847a8d0b6485196e993245fa6e5b94eb10b96094628d961472f9b8591956e46ccb53a365285))
(br 70
(k 7 11 0x3d432deab13242bc42bd56e6081b4854bae597350b73045cb2e6b5d1568d8c11968fa15729285cced1f04b9e572cb8ad342be9e538a15f82e61e8ccd451b263f0b16e2dd1b4298243cfb6582ddf685a68c14245b98265a46ba7aca44898229d261294dd3653a8c2e6bac1578b77a8c12e59705)
(k 6 9 0x9aac4162cb9aa4ac90c94666b0b4a4285465b9822c59705119858cb0b7649971591860a84af1825cb2e0a204918c17da32a52c42c4a151982294b165c143dd462e4b165b24db4d)))))))))))))
(br 118
(br 96
(br 84
(br 125
(k 7 10 0x2ac9312717126a731c44e3624e5f0f21a8e89b7b82bd363bc75564357e22e63d553d1175598f1d0f6a084dbde3b0d3c845ca745c0c38a6e538b98ba4e0b390f2a0a0a136773dcc70553da9e5614a49d044d9272f8787b1029b24d5a26e7b46d2f293411264bd439da061ae927925e8da863b21)
(br 95
(k 7 12 0x43c29e530315a87881ca537aa8ab50c248493f8f8ab50a07130f62842ad049ba869c9663a24681a86772ae8988528469a1843a84c69b23a50cd28b112a387844e828721282855a09ed5a2262866e9b23e0d23b2866e89a1c4092b47c94cdcf61432b43a9de70d)
(k 7 11 0x253131265184f5729328d4e1e71d03ba4972694dc345382e5e69b57853c3ca0bcd2640c49c3c26c87a9e52f33784dabe270521e908871729328e1224c1e6a749ae44255a8f898f310a3ccba175271d11d0c689c248ea12ad212f39b9ec879137983ccad438ec8f849a61aa1090cdd3624d438783bc3c9c9471d8f87b5040852b9ef414dc3c7bc7626ab)))
(br 99
(br 125
(k 7 13 0x41c5d1d21a2aca781cf457a070508d868a4c7429e7a137498ec5c20d365291a4de3b0d3c80b3adb338e9e5361e5324ecaf46c35ee059a9a94569069b08b26ea62bcf6911564d820aae0626e772469b20d5e8d82ce426d124885395e83a5844ab4e62bca707b53cac44ab4a1c750a079a0bd4a091b3b10647d493cc5c22c41a45eb059c841abc4e51aab29e0721)
(k 7 11 0x137094347ea067aa1a505373d48491a50d03968ff426831f9084766e475ea9b7baac52e5225e9c9e497ca6064bc8eca5fa1499ca1e1247531425ea5049b83ca4d4e6926e8d3de1ab51721a48d2b446a967226f395792b23c8d8184e64ea722e0f33990cdc908ad296122945ca6c79a9c839ccadeb05))
(br 129
(br 59
(br 144
(k 6 8 0xff2ac959972323e97afc4e5477aa1a25ea595c144a49caae2e16f2997bec538af0aea58691f14b0d458814989ca76fb0afa99478ed0d570f)
(k 7 10 0x12343c28652fb1424356a29e1e435297d9ac8fa1a3ec55bd414f1d87c367220ca721e93296ab0a9a9e1f0d11a8e8cb2de962be5efb949e453887ce465a57097a892aad297d8a997795ce44fd57958a7798abcae1e2aca7a3ca61b0523a5690d2dca14590620c8b538ad23f3911a94c3c8f9573ece27ac7556bf))
(br 64
(k 7 11 0x9ca3489a72b556a4c3ec94a0c41b2e2eaf0798f894c15217d88f15a8d1ee26ab14a01cce4ce8d55afc878f548c94c3c94bec4ae527ad2cf22ac3ee8e95a1f298992d079a9c3c07933c3ea63dbee422e43d6ca0f2ad24e91a1ef5a9ce4246a695ca60a22d7ea7)
(br 69
(k 7 10 0xf55848fae453ca48faac15d9627294cf52153c8c4a5218f90d27b294854f0f05ba3e562524acf25289ccacd30d538a121a95a94a765c14415724161a2dca716f2f16e53c165211f94a9e42fb21a5091d55886a8c86a848eaae4e2ac86a656e2ac751a54ebf)
(k 7 11 0x227050ab518d62ad7e82c945c956f5126528892b8f623c89284d22e51b0d14a488f5106a5244f21e6722b2a32bc41ab2ab44c848297ea997255a1a4bc91956869fea314ebf8f8bf89c24284af2ac338ae47a8e3e1ec4492751e0a914ac5596f0f898af0f6ab0f6b77d8aba8cab089a568951add7e2ac93122571266913d19506798fb959ed4f29))))
(br 134
(br 69
(br 130
(k 6 8 0xf511a93a5679cc44dde687a4f29079539433cc8357841902b51468d1e61bcb241a959643ca08a529eeea9cac9990614a67a9c9deb39)
(k 7 11 0x47c41939285e73723a79c8c46cf384a4e2943ccf29b1535a8f2a79cc3c87854e2e26ca529e3a799cbec157398f8419e75d49e460f54194f3987a8c0f555a0e6e11b2b0a15751b9ba4f1d91854cf33949e1e29c284798e907371539cc3df7212725063e4ac84c7646273477d884a152728629ea6132f551ce61ebf))
(br 59
(br 156
(k 7 10 0x8faacf70837b96b370a78f8ab47c53bce6ebf02357279799435587bd0c5794ef34192108d54d72559e5270f11217f1d4c8890a54dbdcbfa08bf5a84988555ceccb2bd1a11aab20c39a4c22e93558e650d069b3cbec958fb8b92b878a529c11483235729b5789306f20d36812b45795a8d10e498de4186d46a95960f733093a9c3c1e74d16f5da089b24d0fa9cadeb05)
(k 7 10 0x23a4255b230b995a4c53656918f709952c86868320a5fbcc55a0a5f879afe126114a29cd24683cc8c3c913210bfa0a4709568fb2467dc84f714a4491abf8e894c149494ebf799cc919ee2657e08ed2686792244191d7d855c764687a664221ebf23b21948f72ac5595a419e73748c2b9570f0a779afe1285))
(br 156
(k 7 8 0x7bd043ce6eb50a779879a6def0f2523c91a1e48d13b3ca9e4211aab11a9b7bbec568f3538ab294a79d87b235418f87b54cb526e53a3f417aafc4d8a9ad4a99e54e29c1ed0679a6d5e17d0f2864189b29ea72710f4d9533cd4f2b7a8a50f2a7126ad1e6569270f31741a6d9705)
(k 6 9 0x4dc147a90abf09b29d732b2d2504b52fe92ad20a5fbcd0f15e52a5611a932161e1cc8510a791ea8956c842165614e4da161e2d50f41453afde729))))
(br 139
(k 7 10 0x2471f12d48d0f908ab48d0f1854709087cbe12f50a514ab99c865a6e4dcc3097ac145765e14e55972791562564dd74595cc16722371d2141e54e55ce642fb20a4150f07ac3cf28515e29cab4c8fb43e924f9084bd071f3fd0f12219cb191a97a0c4d95e4851353a449efb94820c9f050ba495ee1064997426cb9c093e0a26d4f14f2b19653cf5493cbee7281)
(k 6 10 0x12f918ab2fe3f090146a194e7955ce5eb0f24e24e87d0d2b2122aca59ccddeb0512b055cddeb398288dd945d2245396e2dc3ca9ea6a1ce61efb))))))
(br 100
(br 84
(br 137
(k 7 10 0x11e79a36a11e63dabc48bf42868a54c8bbecf317f03a8ca44a5e617b5127ea18d84995e81d465f0915a2fc9b799ee0e62851ef308f2b847cfd0e4ad2f1b84892d4c24cd65f92547cfdfb410ae4391e40e4a26c12657a6cf73715eab23e49a3dfa23c5795c4dcf6b29fa7da1c7ea5c5e87b57bde3721)
(br 125
(k 7 10 0x21cf71431d5044be2f290a64dd174dc849090e8d91b8e89b2364087390a4e5e9915e0c639c8439c95362048ba3a82a433722e43c6d26ad12622c9b8ee5fcfd1b3dce622c2f91721ce21e4ee932424be2e9b4083da3a711174dc847bd0556fd)
(k 7 11 0x2b4f32431b82879cde1224284a84af7f949242af7ea6c2867e0baa14584de42a18d88b46dfa1431b7f8569e6a17b89328424cf39d82ec6cf350cde128f1fea0a424089bc267628c84ab47b93784bcd42bf0f346c8d947217f89797f290ef218189f9465fd8451a442372f26e7b2088f1469b48c85fa05f1c546571fa51aac485fa486369792f9192b1e5214989722e5f22e7151a3e131f)))
(br 94
(br 81
(k 6 10 0xf51318484d9ee43131097a9093f41e482388f526d22578f9210851cd2250c262729212136912150f0a10e6914da5e2624afd23f0965c6c4890a21290d963eff)
(br 87
(k 7 12 0xfd41c7c41c4c3f63e2dcad102fd24240a16265045b95a2051b42c85f6930851ee3e2dc4292981bf5f62dc7b8412e69e7a8fd449ee269115a24a89add22226811135ba45fa2367e9ff2105b5494dccb2f1ec5790bec908fd2630926f212b8fd40c4d0a9b)
(k 7 9 0x485f642439c4c90a12a165adc25e9922647d13849ed721f7210f70523609e939ed724252154ce7135ba6c818ad2e4917e82e65e45d97097a8172cb84a84ad8f84a56f2d11b7bc8439850b2c995c8a14c450a63538dc24245365c9212374156bf62697)))
(br 129
(br 144
(k 6 8 0xad129899f6b70f625497899f6ab146568ad898912b4458ee55addf61947712e12f35d8522813fd96af)
(k 7 11 0x8fa5d7223b1f3ed56710fb47d5e9112e5692522efb25f1f579565fa043f54623e95ce56a11f44d96af23e89ad50247d13509254ac579050f6575172f5bbec0ca6d51c7c5bc4d2329146204558af2fd032d42820596af196b748815e8397c7c9796f13113579462e494a26814bb2d6b3109125ca36581b5465ccbc51b2e3e2862709))
(br 139
(br 64
(k 7 10 0x3f49791e3f596912acad0485268556824df689d4c3ed2641cbdfa105123193d6a66325e8310a7e92f1365abc8d87da4e5e47c4195630242cbd26fb09723ea3137e8418d6979ee89abc971f67e95382a4d96b5)
(k 7 10 0x16f0924228caf48bf4f51465a85cc24f55bcac23cab519217ec7c579562d5322bdfa242935bbec3ed225191b12223642655784bd853125e7ba456a424a9a6612e9384cbc25e327dbdc50c1572cb10a28c899f67fade42018ea6ff4d946b74889147c97c4cfb051bfe6248b2d6a95))
(k 7 10 0x272851469c851c6482a1f395ba4487a268285459681196918cad410b1b558ff1f6899363fd96915b88dc4d0523e65bfd4609babd2265c142de6e8da3e47c91214b765c241549915e918c84292eaf0f6ab8fbf4659422dc1ef1948b2c8557bed1721)))))
(br 132
(br 84
(br 137
(k 7 10 0x43c91264504a1a2824e6e43a851ead15a21ca75a95617aad4ad2e21c5aa9c5e9415692b4ca5e1e214a091e4bab5431b14155921568972d522fd0bd9b847d4453c3cf224d6a137a0af57e26f1917227e874dcf747d0486ca542f3)
(br 143
(k 7 11 0x2d47911ebf1222fce2a328231d372e63218ead23d6a13756a3d42474ad5fcbc5a8712b41c4ad5aa1c43ce2a3a084794e4f67eb54893f4ad2f0ad47a1c0e32b4b90f53a8d420ad50cdc14e9795c6461c3e431b16a28cadad52246642fd)
(br 140
(k 7 14 0x3ccfd1e610e7795843d257e0631ed2e5fab4fd0f25fbcc4797f3b2be6e61236878af56c8425cad28c8f2e6563f4ad1264da6479a3e6e23ca353a444ae361dc7ba3c870879581ed1f519b975e60875fbfc2fcc326c77371492ba7982dd75273734a3d5aa1)
(k 7 9 0x2d4a19597f0f1365392e5a97e50ab4918519272128250a432b878b51e4126719ed0415a9330e7aa113b3c8c350c866f1b0e221cf74dc38a9d6a2832b10a23d5a7bcdd421868ecdc4dca742d044394e2b4859ba857ef3))))
(br 72
(k 7 12 0xcb196829475d1729b85ca0d968fce49ba3e21f1f8d9fa2baa165c84958b565847a8c479732f0da90b2e3e89c0c16e4ccad721054dadcf39b99617228c5ccbcfd418a34d9969715aa18f84dadc4bab442933291964c9fab90359972b4bc6e26bd0b923c9b20d32568978d8a715a4521c57cde7221c4b67220d2daecdde626c7b93726e8ca0e5ead0a59c95a97bcdea0b597a6420d0e9089b2ba8397ab63ec7)
(br 80
(k 7 12 0x1861873757a148e9213dcbf3d986973cc8f90f8b88f2e6561871f14f2b04998737958a387c36361234dc972161b1d052b0cb94bcad9626e8579a2c2e65623cb98fa2625f2b23a95a2d96435e70311b3092f3ce062e41ecc39ba3e43c518f64ccaca9ab6271b21a20b1b0799bc342e8f2b995b2d2ebd)
(br 92
(k 6 10 0x971e6f712e0994bb2cf35ac0c14a97196f741497a64c24348f89965ad4e28b1137983cb2cfd1135b83ccad9644d2f4c9852ebd20a4bd3212f2b5b897c7dfa4ac9ba3282a9de6c7)
(k 7 11 0xbf4845fa42f544ca323e89a62b50ab7ba265f88ca1e91c6e425196b0d17e2ac4ad96b521abf988ab11f4dccb86ad4e2236a32ac95996b790a2c90a624c4f23d47acc5215f815b37899eb2f2363d9370734195b1f97c843d832ab4bf97cc52ebd0f712f219b84c55a5acbc96c863e2633726ef721c12f39ced1f56c8632c7)))))
(br 92
(br 140
(br 84
(k 6 8 0xf7044cfbb8cfcf6fd1ee5790f3f447d05513c849922a71414bd268f5a8f711e55cee5386f7bcad42f3)
(k 7 12 0x32ca693965c5cc71426587ba64b729a7ab2c5b9963dd33398b87a95e18c997dce58e91061a5ca1958f731c9b8817a98f2f4c89120a86ce4899ee49c2569649e0a673dd4241489bdd2f2b6589b8cb23dee1059ca054f0d04e60a8153b1de6b50932bc8994b44d2f49ad50214e4bd2e4bd5e8141819c8f2b88324d133da0426cee65833a052645488a1c7cfb07b3089da5e7b40a0c0f28153bcd8efd))
(br 152
(k 6 8 0x4b606898f382a448d84aa270312e9c89925e570d65ad482825cb561a5f038f85ad1c91122136914baf626fd)
(br 72
(k 6 10 0x4ac7c8fbf44e4fd11e2d4a13da563f0343c8b9967e8cb2dd2a40c7a8cb318713d6071797bec2f5035b9eb0522e5e9524960713)
(k 7 13 0x43c45d0365ce4296798f90331c8b98f397dbf43f4116f346a9c20a8b65a5c993888fbf44bb2c819054bdf67aa1b392362a29765cad0f25e8995e40d0d52c2be727ac151353bcd0221f1712f0346c8686725e56cb206f350ad447d13089abe830511e1029322d4eb521a89a85e6a9))))
(br 84
(br 140
(br 121
(k 6 10 0x9bbdc932bca092b13647cdd1306940a9ea2790691269153ad44ac479dea27bafc49d16a8a3621ca746dfe28c9b11e870d35d7b8951fe8792a873dc4ee1ea702ea1ca70d28f11ef7a8cde1aa1)
(br 86
(k 7 10 0x2a9d49fafc475fa790bf4792e578772bea26109d954af1ee8fafc3fe3e579e6b3210a717d6a3ea041ed5e0d63b86b1de4295c6d2621d1f1fe14f3f20a89cae36935aa447b93f13744cf6f74790f17caca3b378689fa1a4dd1395d643dd0f9091395a4636485fea1)
(k 7 12 0x4fc8b08795a731b829137ba4412f8ebecff43cee4bc24e5f0f4089da3e49cac979270f9088991b43a42fb3dd229923e21f211fe9149821dff0f24b1d095a43257fa4542a31564085191f3f8e85a9ee44d5f1708f5acfd22fd)))
(br 125
(k 7 12 0x1441de6e5398e7bd048e853b0e1e790c348853924ab8ea84476362fc81a56878e67997a6452840cf70548855917639e4af3dca0c6e3afd20aa0a3a13b504ab253f4f69783daf43d8631ce831f1123891f48a4e3625cf75f8a720639a5c8fa6cf226cc31027b10e30d034328b2f0933b89b24c40b0d0e18c934bc6d42ad)
(k 7 12 0x414475365397f0f2828286189ba0a8e1f2511d50a0a1464ca6ca787c6c15e9b879051ed412371d4b88f0f68ea6c564f68e9873750847cdca71ee1ee9d9ecbd9b90353d0c7b8ab255fab45055615b035f8a346e1f1f0f2508a17b9411ef0f9284acad2451d9ba840a32ba3a853c91d50c3e3623aab1038eafdfb13)))
(br 90
(k 7 10 0x1053ed9679a048f0914bc6c2dcf31eecba58832369328c5191ec39392eff1fe4088f0af56a065e127348af56a04ff65c5c8793243e9a8d93124e691ef1d658831ef5d25c7b8cb30e4e815687b90245d75e70d)
(k 6 12 0x1272bc7d9ea30dfe97029de6658f35b9246192f252b5fe9114621f2f4752e1fecb1feb72b523174342dc52b2cc34b94616e65a94af28cda568f58787da1f1b16e65bfc414ff929868f2b52321)))))))
(br 122
(br 96
(br 130
(br 156
(br 99
(k 7 12 0x7b7dab443926a10a74889b23d5a2b449d2b44d264597414f13499b5426909323a6f53824e266d5088f569d42328344d5e558791743ed4f576326d53889a32a70a744d265d5a84dbec859033d95641a9c2291eb556a040deb99588f26e6e0a14d9862626e8b7d822e4e5708f898ab4364e6908b93a6f0b0f290c754ea5)
(br 134
(k 7 10 0x10e499475ad16a10ee778ef4589326df6890379b42e4de8b938a71424d916aba3887a56770f353a2d266911e12b43cdb414748ea56693b87dd050b1e4309a516a51364588b5389b2564cd1ea714e8b3d8f314a671f623d6aad13623cce2fcab11e4d9e55aa7a987bccc50e5b0f14f1316a26c93879161e66f5bcae8226ca72dc9b88393a2e1681)
(k 7 11 0x14a5594e812e45591f1d0a7349571172714a34916a70935695e2b4bf1bc9ea5a569e54e81a988344c0d2933682ea84a545902a7558a70d240cb573030b506f3aa3d4620440ae54e0a72ea848124e848b9458a1539d5560f234a3c53a0453aad5aef)))
(br 132
(k 7 12 0x256418ab1073727d7451e5e39c84978658c68f22cab08fa5a8c52d1e52d56838b95d89bbc498a141922274ad3cc1753a83308912b52109aaba8397c4ce6c7131256568a3a567b42d3b354f6ae79895d1d2d28e28eab31e9e95cd53111336cf65f03)
(br 140
(k 7 11 0x4ac1753a95899d763a05daecad031713748ce6287332865367e93a2e3a0a25886d5284f40d742069b279595d545e70d12f89897974b1418fb29c93a0caaa5f3324e97c4d5a4dc4dd4a97ccd138e8539ec4d4f68326b5329693d3441cbe5629c9ba0c418a8a054f2779b1c2055a8ea669a94d20429de73311640d0e4e1514094ead4ac86c767f03)
(k 6 10 0x103102126b5869e4938cb8189d77820d172711e41c0cef86a2463a1a1e8fb39a4e28f43566064dc81bec9ba2c7789d435371de47aad162dd377dd0d122827d87b45d0c40d164ecbd7321))))
(br 142
(br 99
(k 7 10 0x869a52110390d6453a263cc53c2d139bce45653999a2e4e54e21a792c4f727313a0aac21a8329cd229c55927139cad426d1329d5613548a0c4d47945922a758c6444a861eea58c829e8e5bc4c3c8b7899a445a9672fb)
(br 69
(k 7 10 0x43cfb274539f6ab0abae95d5189aaad63190a52c6322657e232a30b72bb194cafd3a0b141c7c3c962fb1f655d27aeafc5f89ac6562a755c0c9b8bf8184ca761e43d174ddf72116a40d465f90f5895d206bf4c8aeafc17489aeac6321f73d10a5b8b74cafe720794cd0c9ba1e7dce6430d)
(k 6 8 0x2fd6108ca657e9d0994e5198f8b52668617e3cce497933217daac3ee928c8799c8bf2825a8f77dce4d22335d0f24296b390a12ae72f727228479a1c85330d)))
(br 88
(br 99
(k 5 8 0x14d48a9c4094ead2b22054ef31174188ca0d0b232f353ad441bec56a16ab)
(br 119
(k 5 5 0x42d0d42490a1215b2386afc22c84d55064255aab)
(br 69
(k 7 10 0x30a0d2baec648ca048791949c84a1506ab17e878a717e53c3d568488f2ae330310f10b1740e5a4651749d037ec844262e08ca9d072395829e4ea310a831065399690893b2ca7a4a1323878a71370ba40a9e328311953ad5e70d)
(k 6 10 0x2b50f918a779d2453c0c4185cd2341c3d3626c81a3d57170fd538ad4b4fd8bc8429cb749e4626c93a0e2e45ca781826d071740e1e0af41841a5f6f4dc5e5626c1cd36a740de719))))
(br 82
(br 133
(k 6 7 0x63cb4f305fab5df4121e79cd4818ab63853c0e1e40cc779c645f8bf539721ef190f78ccd445d061a26e8b2ad8f39)
(k 7 11 0xfd2bb0943c56aca24284ab50f09e20e5614e4f1855b5da0c34ef1214e4ae4e453c86a60b77dc850997c0c43cbf86863a84bf848bf4be32f31fa3ed0f978aba5e1164fa0aac2b54197a86124ad0f08155ab4898ab7b90f434fd3c9474110640c41a8e1e570fb20e5640883156c756cbe3317))
(br 76
(k 7 11 0x2ae6284cbd2113a558ab5fcd4595414864679c34a9a82106bf8589c95d4e682bf798bf4bc5f841afd4f0b10f5395642cab5fcd60643c87bdc7ba269792f3de1f1905593dfb218ba041223396f0b5f84eafe6a2128c9742bb3741996a38b887a069d26e8bbf64232c834844d616bf86a2c90a26868b50a093d06ab8b8538fa0b29bd35359691386ce616ef)
(k 6 8 0x1061e5361e59717085ce4f2a715a42e1e0a73ccb672ab0a73c8858a0c2e1aa79cafc1eeab17ea7859134be5629681c5e1e18e42d1353a0c53afde719))))))
(br 100
(br 94
(br 72
(k 7 11 0x8aa6c7eabc26d6e32c45a12b70f74c81a4d72384a8ce73722a1154c8e70909b9ae13395185fc2c1bcab131035f86f89c543bd1339c256e2a681c5509658831accb2dc3ed5e4dcbc418d65bafc8489b1bd171acaea37eca4848af26c579371515e4ad134dc25e612b84ce4f71093d937135b99621609a9997ce497ca5fab9)
(k 7 13 0x282b92261866ead136b7252133415cb2c1844dadc4dbcd02af0a0a2e7938942308e6a30419292ea857222677cbd5a22644dde7313250ae56e4a44cae5963cd5e2fc2b4f2cb226123454e69922aad5448bd866e610aecbe6ea151c2414729a88a31094a546651092264fe6e99519ce8226c97891a2e721f72f94abd02fd))
(br 119
(br 90
(k 6 11 0x21285a26734cadc7ea3a2055a9321689a12226b732cfd4084b65e9cc2d130819cc150947884b2cfd5ca5c8e840ce425e27415691720a7bc744b683135b80f289a068317071a4c75faab)
(k 7 10 0xa0c4c5b95b0b02ae17415682e4aba0c4c559730b42cb48990b568ab226b7113558e6ad97849ae5970905ca5317476a244d1740848d571708155c4e8222f2942562fd12921294ac5fa2269907385a27390b18bbf489c256e91))
(br 129
(br 64
(k 6 9 0x2dccb15658bf4659f6898b732e5a3ecf32b62a22665a5dfaaf07dadc8992916297c5e5acb226fd57a4456877558ad3cd5e3f52e2722c652fb44d6e22e45e52af2268292f94a5d96b5)
(k 7 11 0x16297212a312e5796e5f8971dc58c7c4bcb15bbec7da0a49c48c5d4628d62cb1465bafd1612ea528c7e95e518fb5ba44a136ca416a7197836a8d06285052c5f61428b5f8a325ca189aac0eeaf798fb5b83693946abc4bcda46a5d9612f5125e89a448cac5fab9))
(br 64
(k 7 10 0x2268522691091a6c83589ef150c6415264189392f1989ad444d0a488838a8215f689a4c2bd5a835acbc5c95e2dcaf2c5222bc8f25c3ca5e89a0a935ab2c24c912bea68584993644d2f5109789dc65e25c44c83a6a45621153d42c41cbc4d845a0d2eb19489788f20d633708324d5efb15a5789b58b2c5a89b578ab4bc4e82fd)
(k 7 10 0x1053892258ad44a5627bc55091062e56e2528308ad8d06ab28a968612c6aea16120d671164359b62b3751cbc4255e5a96228cb194851932b52121762ab1478529b43c9ee8d2c572cb2a2282973c897979ee23cab518b9308b91ac7d9072f3dc8aa5247a8d222acb90fb2917259099b2d372acb98cd7562fd)))))
(br 92
(br 121
(k 7 12 0x2c62a84c8d0f465050a194a3289a0a9d013d4f1340840ce60ab5232464a124e2968153ad65229d09122234fd45c65624a448ce44d53a20d2345c260b030af2460a878264a13b95f2f2263cd04b191af489a1a44d298491321a21b518991340ca56a1c44356b3907312fae8a19ca0e2709828fd08f52cbc4d51a29cb53f50313046a056a8493b052127eac632c7)
(br 126
(k 7 12 0x10263becb51215292f0b5358c34bd393ca04619321867940c865212f9492f90bed7a0909e52ebd0a1996aac8e42216528ca2c10b294bb1d628322e5392f7d96a4a5214c845d037dca51958858c8494bed7a91)
(br 101
(br 130
(k 6 8 0x11a4b54a585395e85d2355f210a52f52f09087d861207145a343b974234c387906bd90a7422cefa0902b5)
(br 148
(k 6 12 0x8d022d1b21272814288aa5a8692d90a949590d9ca04bd3ca5c2f4f2898fb90a7481a1a43502b52428993a409621514b96f034684bbed7a91)
(k 7 11 0x1e682972c57b0907da445788b4e9234146891282974c90f20c1e483ac8994e6829752891588830ee5ba44419224e4f2975ec844e887a056a2349926ab14882d49da089d48a64bd21eb1848992f42c5165ea8f6112e2648d11ab12f6c2911025e98681845ac4c3b0c3e4317)))
(br 91
(br 72
(k 7 10 0x4a43ee528d2f43ed024c8ef29c53a4c9b468fb26d7b13063a6d1aa69230e72f1f7215ebdc3ee5a22c9b46ac42f45ea5c4991639a361209b45a344daf4fb0bd235167dd0e421167d90353a34779094daf67305)
(k 7 10 0x4152f42444ea28a89d8c9232830520a23482a7481af5f72f908fb1172313a6387f5ea84779414145ec8cb29784cac505050bd4d9f72f9084b942bd84c3c4a445894bed5f2136819e528d0bd4b9845e9035798ea18493512146d047d8fb4254214f1325efb33ca50b39))
(k 6 9 0x4b51548446c2412390a6d1a911deb52427794124443d2f2145a7441a1e2460baa12aa0c20cc30f84887907094853a2468d12384a5d22bd)))))
(br 88
(br 132
(br 99
(k 6 8 0x28497137478899cd2e5593526b0541ab425d5a25d06fd14e0b54794e739b8538bd50d64569424ad1353d1d06f3)
(k 7 13 0xa325c912b42d51e28e6e5590512eab56cbc25d5694bf45a9294884b51f1741a1e246832d491c3e1a13232e1e730a12d48348c9795a3c87aae5e08355d74ef051e46839b9475589194c8426e978b8a725c752de470d7e9231474194791a1e10ab59bc35e68b0ba0579b8871cd2e83252914c8234a19ba8c2ea46a2a5d5a414916590d25691cdde64a4bf018cf30d9181e441d5e470da3a5dfabd))
(br 144
(br 126
(k 7 13 0x53aac5e8939ef192ad37029a5e1a55d1d16830434f2bd4bab48ca442258e7d8ad15a8926556204c78cc5c81a822ac25e8665c8cf22965a29cbf20640bed23291160979ba2d1e2fc4dd16fb9484bd3751d233c8714c9128b55853aac294f244bed8f1d)
(k 7 11 0x4ca5217e47a2e3a852528e91a9120a48c61c15de09926efb3ca5c91902915e98ead10a214834591923487a1441656568a095ca72f61e79519374747dca487881ca5f76148b2c658859684d90655c5d5a26423a7991c0c4887956c15de1232912948839c3c48c0d3240d0f42cb45592b414fb9487dca450a3c25aad331d45897252a312343cf248b2c1cc8328cf248d22995e88bab58f2f))
(br 140
(k 7 11 0x18453c0de71508323503658a7798b70f335a9c819071756a4411e539074d959960baa714f0d79ad48b8b540de6fd2060a714e7979c362a0e640d1e99488b724ecb11e5391d658cb2dc51506a779c0c4c87926596265e70d5a8611072725c2c8a72ae53a0de70326e4dd070d7ea2c489173eca74547d94e41a455a14e7910691057c4e9a176b25bad5e612ead0b31d08353bcdfac7)
(br 126
(k 7 13 0x3ca5df65ac0c6397a1e4b540c5c2d6a229caf31c919f6973cc340b725cc641bec41ad5022fcfb0a732d6a29df681819de22efb2fd7a912067798e28efb5ec746594e29d025f829ea791a6e40ad61a4dd8ef3)
(k 7 11 0x8142c0cc70a35ec542060663ad4910c79682cc0d0d31c63a1a11e53a2e072b5a844d6a96a04899f6c73bc8a8fb2fca796c0d22b710d40d0a3ee2a206fb48848a0412741a65170d02ba0c96a4517035ab2c22d0a10b2d5a8b507991a2e2a11653cb49697e850815397e910ae5b88fc8d4e24693a3ea740ad60628496a0aa7086a850647886d1c85a1b3753ad58ef3)))))
(br 132
(br 76
(br 94
(k 7 12 0x4ad0f15432d2f123979ce6e86984918ad978b75fcc42b5fa2b65f212847985052e614189bbcd7e0613290d3ccc49bc861e43d393cd42a31060ee611652e2dca24bd353c91a234fb0a344d039cafe52912465fa5e1072f9585bbec41afd224c52308b20c971ce825264232e632f878a722698c3c585061dc8398afde69d)
(k 7 11 0x4887da572f4ecd4488bf4853a96ca443c972d59604bab6832312e9cca5fa2fde70d0a0ab52e558ab4356a4dd39858831069d17e919488685acbd574117e55cd450956146915fca4b2ef1de4a5354688fa6e87a8e1a1414badc86ad59628440e5291252558b7908ab9aa3425c832d65632c52c861e2d481afd229d9788b9df410ab41c848ba52917e851c35e68b))
(br 80
(br 121
(k 6 8 0x47c15291465fa26528bf44d3794c3444e8221b1311a2268d86cde521066d2ba6140e0ac7091d853a44d8ebd)
(k 7 10 0x10d21a564b763a942acb77791363903046b1e9f130495396e2d6839ba8e1b29053a269b9b51e44c89aadde0a09b6bb13226ad63c1426f2948d462dd8ebd063ab54a12b90ade5222695c0cef1f695a260a295a75de1df030bb1363adc505217798ead8282ea733727444c1ae273763adc18e6e41ab57b2f))
(br 94
(k 7 12 0x48e0b3911a44d7e227059cadccb035906a3828a32957ef3091a8e82fd11a9a8468fd1dc634b97f23a0834c8d2182ab45f8fd17e0b3371ae0b395188993977c14fb11339afd6e65ca40e6bf5b85196ebf799960e6bf7ea744d906b0a727d844d2e41a7305569e6c7)
(k 7 10 0x7ea1679a95294145b95a659fb170b73cc2955a42d2f5ba3e0a1969ca942fde625efb2fd135ba36530314a16ebf949390294939bc865ead2261214692f2997ade0aef26a9489aa34a58284b66a8d2944d51a52c165e2944d9de7d87326e268d04bbbe06136978984692e49937139cc156e234b50a716e56c666e9593914e569cc5795a8389c15e6c7))))
(br 99
(k 6 8 0x8329c3391f130a58595927f138ed0c45cb589cbc9b85acbc5ad3482a3b3989adc4150615d4995d40ad6260ba17673050f240a6e11b4d504ae8bb3741c4d4ef3)
(k 7 12 0x20a8ea72a32dcad3cc13c97408ab27487a433713a8344c13d5a8197c5c2f9065382d4be2bc9d2d4ee416733714a8e8b5828b540a0d5a13a5acdca75b882a74b51055ace45197e2fc772b28b53c55e70d1068986d2054e0b582a0c8bc4d5a25313122a75b8235054590536882ad49d40a9de703)))))))
(br 126
(br 100
(br 119
(br 144
(br 84
(k 6 8 0x999dc918919dd573b0a644d571f12e0ef2945c0c22d179186f1ece623b3348d034bb2c102cb8b94f236ad9781fe6f053d8ad037916659bd863a93)
(br 78
(k 7 10 0x207053fc40c857dc8c3ee0616f037f88496e5cccc5b97303829ec1cc529563da5cee0f6b9428970535cd3cad498931327dca6072f0871ec5b4b2935692f22649d6c4bd3b7dc0d6e3ed1710332a2c4ed037d9dd571d)
(k 7 10 0x7b17244a9e5fcbc4497eb0c74a52c4225262e49332d4a141a19dc45e5ea0a3a89558424e7370aa7b917504f284aac32c41a08891e4858ec6c4251d428ee81bfd5a10629a2c3fd5a44c7c584b945c0d6297)))
(br 160
(br 84
(k 6 12 0x5f9ef1d0972989721c22ec2f709142afce71b117170f704f4d28f25ca6b15597a4f49765c8c25d7b132364265e21d092123cc5e7a0e34546e2693)
(k 7 15 0x5fc6d1744c8d9fe478bd17a835fa9423d96b10ad4788ba052645d5d52424e2e216268155ad4a4830923490b240a4c5a95acb0b52ad2f2fcc2489028514a4bd5abd2c636156568a59e9e455bdcb18b88524ccb0e6bd0589b4598bcf612204ad102ab15640a142d5029311b56af62697))
(br 88
(k 6 8 0x2a51d0cb8ba3f3d12245d092131f117034b8ab196584a68f54ce423c65a068b5484d1168540d2f29)
(br 72
(k 7 10 0x11d0ee25e8123a1de5f514bad4458cb7b97e44cf747aa48991f0bd8297f257f89325a2a67a698b94f4f4bf9785e8f754d8439afe3b09019e5e933c92f25d4a236970d69322d520fb49a072f5b8a9106bd40d7f29)
(br 168
(k 7 11 0x990ee1851eab02e65e4f9ca4c898b78182fd0e41af4c29d055a132f4747b3b9174151d658ad0ee4195b095e8ad0938ba462acbf94d4c5c94a558f62acad49cbc568b5a4c74e2113299f4891054be4a4be2eab12382a5eb522e94ae50297)
(k 7 11 0x14b2925292c26a61374cd3b84ab484a94b58ea5c3de2e54c8da965247d17087a9ca6124244252e40d16bf11647bde3aa9226126a925e0a24c24d526915649cbe2e13ab720a45e5eab22e22cfa52c87b0aa65281))))))
(br 129
(br 125
(k 7 9 0x4148291d0ab8cc16ae2ad2915721979dc1dd5620b4958497aacb194d1c4e9222449d4184a6a6cb459294849c9a51d17290857a26532f4989099c484b14495b2f55c5c8ea522431d2c62e03bc853a7b1252e64293091484bfa48bf92a2e5eb7)
(br 137
(k 5 7 0xa948429e975c854962274b140c9e33051722b55655428cab44cb642484b124424ea658a063317)
(k 7 12 0x244a309da99fe4e62f21099a74974088b3fc45c5e4214b212454616e91091949728b588b72c4339465ba440b745a752220d63273fd7f1908e9dd262ac8332d2e2ac12e57d3d06b912e3bca65e4a5512447fa52cb518519561dc3ba5d730b14620d2e25e66ff0ee1dd322254b8bca6420ab45a8c7f9195ca5c489163fd46cb58890a743ba4a54aac92a8c55a2c26490a94b128dfe4ea5d7f1f)))
(br 94
(br 125
(br 144
(k 7 9 0x3dd3715b9bca43d8b94587b9f865d4c7b9bc14586669d813caf2dec35b9bc7445906252a994d36081276b74126f1d49c5c2756e1528b20d5e22f4922eb915e89152ad499534a483494a9a473715e4153a8dd248b8af2148b5bae5372f)
(k 7 10 0x4744fe0a2fe5e8ea444bd0216e4dd2c578ce2bc9b3d96f0528e5bafc9f8af2dcbf26ea68bcbd232927e2fe363de2a27497cdc7bd861228e5bafe521168daa48997e9d4dc2756e57bde3a20c9b22697a4e2f41))
(br 137
(k 7 12 0x12f8b95e04f1aee297a2e9b48ae4a9a9e9985792f5392a2e8110e519174b89b48c248ea3624e92aa42de3b372128ec6e7e28c7babc2bd12b71235186b14d5f4f16e43ab447523a38699b837bcc4e9030b93a6c438a90735ba45360de9109e23a1546bf0e640873206161863a97a9849936811061a46f4da762f41137a09378484bd4c4b936b98593726f338e85308325ca69d4dc499064dae62f21)
(k 7 10 0x46cff45c40c142742762f4130845cd29b48a8c9b88b939538b89b26ea37fc848b88332d2e297294250e22c4192717978a48652b4e35124a32c838494514d0b1a62f61519094a424aa322d23495f851ca4849ec4dd298bcbc252974184ba6c8351c2e431f)))
(br 84
(br 144
(br 101
(k 6 9 0x424ff12699c5c2062f130f64891623a772822763b1749bec2062e15f3726e7328dff25032a2e4e54e6e49c14a48d9517379189b23d2328dfe22c91123532c458a062f19)
(k 7 13 0xff1fea50f651a453b22e9ba4caf11d45d364747b0a9a6cab9792f8e8f7493b92f236978f73709a46cbf174987726c2ae6f231ee8b94c0d6ad1ee6e2b62e9357bec23e2e45e3a47447c5d2622e9b126ad1ed5f1316228d1b8583b9ec4da8dfe4ec8b1175197e531f))
(br 139
(k 7 11 0x28c930814995e9b10228ec224c47a8e823dc499462668f7ba44458a99a60a7ba0440831a051eb18cb2c0e265d84f222c8f0754da454628c518a622e328f246103236587951a6d631f0ababccb0ab7b9974105332d164dac6462051b052d051d3899679102488e32f0e30549bec0912065eaf4d8204bf2f4994650492a4d1f4789d2324dd53a0926465414ba044896217d25a0a3d9713)
(k 7 13 0x3ed1f24b131963e8ff44ccb34c64496269b925848fb948bf24c2fe929ba267b23e9da3c8fa8c7bb2e32912364248dca5f60f72911684c2e3e1eccb146ff48c92a763dd97538cd848da5211e26d47091e651ca63e24697bec9ea8b098993744c49d3647b2e32b105191f372fc939275887fa3deecb8c843c6c2bc772fce2496368c997237d8af32c4995e659d4a3c962741)))
(br 139
(br 64
(br 137
(k 6 9 0xa090a65a3c34a5e19c85a0a4c498cb2e4b74da442ac9b24ccba0a740a6854d92616b4165a5c4986596e4f0795b997414d89b4289b32d2eaf)
(k 7 10 0x12e57c14b88a72150469126569725895e26c5b91e630d627a4c58a0e6e26caf091499147bd04578af829337b9a426c8348ac5971909c9e6160a6ab0f22d4af2ea0c2e4f293978cb05391a6c32c67578af4ba0d631f1366584eaac429628b15e58a6e4626c658ce97962af4181a4d685242a08b70ada8ad442a72af9793d4bd053493d26fb))
(k 7 11 0x28e9228eba9113a5790515d2f42d7255c84b104f488b9308b9588971844796e2bd469115eb19b89d0a35298454e427b946910614786d5cac59719057956712465e1c491518b92ac51c2e42246cb2ac4b93648d96b922a90855a329ba8c29a128ca5323ae92e8f58c7c9ca2a428b7308b923665abc4dadd22097a153ab72ac48a2a42abe420a565c6cb92ad62fb))
(k 7 12 0x1853ab92c60b2746d2342c2bdee93858cdc99bdc54d7258c9d962bc274915b9655c94a22b371032758b2e47190f6978a3588419729785c7c5c962286979dd565248524ccb5b897adc528b748d747b8a52ae6f1510997a3a4da155efb))))))
(br 96
(br 142
(br 84
(k 7 9 0x754dd26a720713129b99124d9372bc1d54f031378bb2e326f03ba4c24e42a7399054e851e067b2bc52a6d8efb03bc663e1c48925e909ddf68988987724df6890ef193aaac7d929247198f83eeaeab2ae8b49c45a9e06bf)
(br 99
(k 7 9 0x42452c95498b1b095ab50a4a6c89558932b56b1310626692224478ee29d135591f40c9341a66ba1bc5789949ad424d32579032bd62834ac642dd362549b27841ced1f308a4cdd1f3991f4844c92a2acb744ca606fb)
(k 7 12 0x8d93a7b85b926419dc27a6e6e24ca73985949f3745bec2d63e525297d828d1e2246155d7632252fb1fe20ccb478b509332d1e839b8cb4ec652b1720a0ab5f92aff03bd2d6a5fca63e898ab4ed2f22e52495a3ca5f614a58a3c5f90653aac828995fa74828478a5224995593b3f3fd7e7716e17eff23d4e52cbf17e5a8838ba3c5a97effa686f20c514ea563303)))
(br 121
(k 6 10 0x4c9620819bc14b15385aa4c53a0a58a0e26c71232fe520a7658b529e3e5fca450ccb93c1412245ad54e5f92731d06b18cc0c3da8247d03588b11629eca56a2a4529dc41c0d7f0d)
(br 86
(k 7 11 0x31c7da331709e0eeab0f2fb2fe1a4246932dde0f2ab63d0409b5590665c5e3232d0977847a0cab63823e2e7fc6606b12268c893242cb54884c4caf6380d2aba5c24cb77848bec2a62731081a9858a052252c660705)
(br 72
(k 7 11 0x2fd0520afb17e829057da4e8b049a47298fa268287fac5058c82e60a4c9295883b8f74dd8d024f7dc5ca0a524a54e5a8ff4a57e1474b49e0aef17e2fd622c458bee422e4fb17331828ff0a324ea644cfb3dc163214e5fc7c8f87b2c62efb23e294b729cb17dd1e5303)
(br 65
(k 7 11 0x8cb1cef2ca97c0c44d8e77d041ed2f8c84995ec73be83171de1130915f1963863c2463c662eb10b92562e63869425de09d3dc65311a44e87b4aae607051099790da090d22686c8463c25621215594652d042acc784ac62e1627db1cef1de7d8529e4a3a091f3ed631709e97ea5a0831e467d9cc96c9d630d23e47e5e2d5624bc6394eb17dc0e5245cc70d24a596ef26294c0e0b47)
(k 6 9 0x2c54129c4c91313112ef1de8b8ef4ca12b514a58a2efb2fc14655d65122c4951de89103778c789aa66231d133be1305))))))
(br 88
(br 140
(br 129
(br 121
(k 6 9 0x15d1f4f91a9c2551e23cb7658911591234f3ca3c4369e8b53ad49398e0a1c9e529d9141b48131e4f4d53a0c20d4ebf)
(k 7 12 0x65927419454354e63d34246262ad4531d4e23d96242b931d0632ca720d45106a2a3c41aac41b1e9b1711e5598e5caa2578a9b2d4f29eaf5462e12a53906ab24e8b96e53a3cb99fc142dd8e32c4098ea7918539973d4ec4b9229dc8453d4e65cb5fe2041e51ec782ab49196e7f8cb0aea710653b1cb227f1332c2448f9f95e45a9d520f6479973f50c53a2e5b8ab7d9171071f63d352b1d))
(br 99
(k 7 11 0x1e6a715afb132022ab61a9953884c8d1747a0c2ac975694344e3a10317474ff419e72d15a8e853ab64623b5915da1bfc1a434984869e5322ba9ca3a8b0fa29cd30922e53a1a7947c8d071f0a7254a98e9e60b533a5506af)
(br 139
(br 101
(k 6 10 0x13928ca9172911224e516549e429cea4492a4091e11647aa4958e84092a18d528f48ad426f394895e11e91272af4a855cb9918914083d52ce51683)
(k 7 11 0x5a89ca0d1651952a712220d1654bec558814193751851a0c45946a75a84da44295069714e41a2cb72d1860cea730c8f41840a0c4191ec35a8419569bce54614a4890283091ce51d459352e1469111e7fc75531f1064b952254a98e825506ab106b926e53a2612f135b8a73386741a0672af))
(k 6 8 0x11f2bccb15e8f8b565a445793729e3e65c748f9233fc91ce55e26e83117053fd9721053abc539ee9ba2c53afc849231531f19737acad5e70d))))
(br 144
(br 125
(k 7 11 0x1562958f1741457a8248ca53ca0a2ac84b1c25ebd32e46b9aaa0c65a0620729113179684096e9b2fc94cf68240c81ade0a0cb9196f1b0b74dae6aa9105b9973750c399560ba5bcdd8f550459fcab9bd85120955babc4dcdebd4d8f74bd7f1d23640886c0c26e7391af52e2465ba641ce46972958ead)
(br 95
(k 6 8 0x4348d82b64741123a3cb61abd25a899691170577c0c1d446eaa8bac94a22c81a465208348af4a90ce96c0dff1f)
(k 7 12 0x2bc2b54e4daf50315f1308b15a269e606ef1362872341884a0c7fa9d5a1fe9b1037fa0c53c8b9fe8941937471fead8f831e46ad26e63c76272d1de8f89c952849d4216125ca0e7a10377c742158e57a0d122bd3612eef0ef47d3223e81a654ec756aac5192e4192220c91a78558fc5b448914255a28d9705)))
(br 132
(br 134
(k 7 11 0x2ac53ad4fb23e96bfc25cd644cfb4494e25d372317e4dc2aceb2d8bce43c96a969477d84b98f2d7f8acad44495741272113474bcb62e14f538714b8975e98e5328e468312d7f8504751e46339a5c4bb1e46ad11396834a266e2a64628291af57ef3)
(k 7 11 0x106ab1069709191a52196758992948c559d63e1564e5295553d5ac7e2ea90559b4369cc97969294744490614e4bcb55b237d84795b230da48eba838fb1c5c8cb44a62969235f85c8ad63c8cbf1e656a365c98f0589863c8c5c98f2d14748ca4137539bc75f6bd16a2526d1fea9428a33ec3fd1d54ad63e252fb08f54ad59625d29113052367fafd7aef))
(br 148
(br 119
(k 6 9 0x21a91a0640df682b1ca08f28297e91117436822ac48becbf3c845c8e0b3902f4f245a36897d881a260a2f420d224b96e45c0d7f1d)
(br 125
(k 6 9 0x13745ca3a2e29c9751e3f0310344b1c22c32d17478682253da3a5e062a2972d68eac6af0cb91ac68b8b83da2491a065363a0c12f474fd7a21420cc3409eccb0c6b78b8bf22e5bcf60691)
(k 7 13 0x116bf2d4bd106c70a23c822e7aa7968830839194c4192345a256a07961a5ca8a9c4b94e91a2d7f030919184088945a0c12a914793653d06979685190691a256b1714e5596a4b4b55f87950414f4314e5328ccb3cc8c5c8b9092a54e52f2d1122bccb40e6214e53224d2b50a5969033c96a4c46945afd0614e65c8d370cb29ea791a6e692fde70d)))
(k 5 9 0x10d21b0b12d1e61a77886d1d552657a3bd232321a77aac1165ea45df05)))))
(br 92
(br 130
(k 7 12 0x31cd25ecc45e94b2114e5595e29ccb25e8ba06fb3bd134b8fb32c89b1cef5aa0415e8187b4bd8f194084b94f1325ec722653c0e622748130c6394a40c644e902618bd2be5efb90a0c2bc2dc0e3212a9d13abd2ce459534fcdea922653b1e62f315244cfb8187b24c498f6b7778af085a9e068f12e232fb57921233174d9ec8b9133ee0677add0212e5bbbc9092144bec12f217d86f25efb5ba6d7a91)
(br 94
(k 6 11 0x4c52112f2563e86a261fe611874790a0c06f8bc4d369110b30d2f98a423bc77adccb265232312f9488bcbe420f261a5e07b4bcc3aad6497a6e2f2104bcbd362bc9725eb73cca522fb)
(br 82
(k 5 10 0x94a5c196814bc641e5198b92963bec81846446586cb8b92f42e07394087ba8e9790a0cf3)
(k 7 12 0x23e86ad45abec7d96a619039788ba1a7d9e447cfb8b897c7cfb8193d86ad67283061a471740e3e7790312330d034ac7d6a8c89b52d211372f7da445798e25e8f196af206a75abcc7784bcb4489064dbee4210297226b50818b8814bd8e2748b31e428304f1acf722e2e918c8fb40cc73bc23f393cd6a9515631c8b0ca917dc865299))))
(br 84
(br 144
(br 142
(k 7 10 0x10332c3bac23aaac2c749499332748b8186f65c14a1a6661a4648c75429234cd4381afc558990a3264a79ba36bd40d7f130cba1a76197334edee4ee2e565550ca12d560ca775292749978399dcaf2f4cb2765e95e65a945e9972308b48cca194f6524bd117658d91b274245166565a4e6efb)
(k 7 12 0x57c145e9032be0b3110538a94558bd236ff5f87b2ca3da4caf40e0b472768492610d9189721ca37fafc24eb225e61d650991bed7a144811fe4997f2519649bbc21e464091b2133749bee0aad08d9ee998c81ee972049794a659b8658dd0432ca5f62527fa3e81a6430e3e81a948da527faf57e4246f2367fafc932bc57c0c3d9861ff0949a06ef23621c932055a1bc39a4c813dbee0a91))
(br 140
(br 72
(k 6 10 0x9b23ca732c94bec47d0e4794e3ed1329d2665ad44763ebf1134999632d5e32dee29c8f0ea40b2d6a7d8ad0f651cdc53bfc8f82c5c51861c151d539295f9052fd1625d5f03)
(k 7 11 0x146751e67fa64a50fb10e51a9d324754b3b08b25cea1164792f1d52b2c1a6467f8af32cff24e0a4ec829f689a4c3dabc2bc9d828892748f7b8754bb2e3a7994429c932070556824ecb29e0705798499567f9d447d32c709731c3aa9e3e55d3f7fc0e3b3120a14b056585395e6593649c155a40c22d4e65ad5e681))
(br 72
(k 7 9 0x45c47c978c37bbbe3a44c8da268ebbd32b5052ca51d8f9415e9292668dbfddebf1415e92f3dc4999497c6e3a1de65944b51de6594bec8da2e5791b5e8af2f41ee37497d8c31373d946bd0ca475257fa4ddf05)
(k 7 14 0x12652bec5f8b55192652cdddf1d17e3ce369493732c4dcad5eafe4620a5595b1746c20a7b9cc2b60a930829ee65b995aa3146bf9bc75de2b5290e256c8c7b91b778569cd050f665bde6f1d7d905246bd246f315615f473ce362bc38a4e5e32c5e9ccab31c1c68f0d919d6274122694822661a0ab448e8279afd7a2a61d67e3ccad63c4c4999689bbe0b31))))
(br 72
(br 94
(k 7 11 0x1291064dbfe5b1f237132527fbbc2dd1246d5a4dd1b4d8b728c495fead77c145b84151dada5e978d88e8ce659dc4855348d1d4bd2ead398831cd3afb09b20ca37fa460c3a4bfe5a27e4ba8e6e48cc315a737d9370b782a824ea373f8992946c4dd4661bfddebf)
(k 7 10 0x264a51f7051324654a15efb82c8411e8dd256a2d4bf7f8fb2fd4a14afb2fe522b4b70eea525e23c977bad45386324d6e25d4afb25a46e92bf8e8519a43187b418e63fcad073a4a9586770a332a722a6adbfd2e0ad97bed1339a4e0aef))
(br 94
(k 6 9 0x77a27411062171356c843fd06569e73123e504f326290861a0ab627231fe9790d9184ecfcef1e62149791c3682474ad908919fe831fead14b4ebce62bf0975689d31d414863afb)
(k 7 11 0x2ac20d0abf28c17f474e45fab6828ea5c2fd13a0ad45f8ab2fe3e7d8bf22f393ce1a14755a0d1d90a2c106ab21a1ce9eb52fc5aab42b52e5abfe824e652292fb2fc28cf72fe934109328e6e2acfb236bfa4c863aef2528e9191f71d30a6214f193bcfb10677cbc8c9de48df6f710b3ccb6247474e45abcd2713a080e7378ebec41a3a2467756aac41a3a44d2356a5e42c7))))))))
(br 119
(br 101
(br 90
(k 6 8 0x1c456a044751eb112e58c244e5274789ea568f5489b9732f2d647d4d1d4b91d3fc318d284cad3b31)
(k 7 10 0x56c845c9424855b091174966223ab72b6a222f612b42f4c250c96121272f0614b9ec39933257033d8932067b24a739794d0f639d863ab721224c878eab6429d0909ce6e24b094e891a2d25207099484b1ee7b14a2727d58c8c90a127347893d448e8df3915a8e8df2125654d2f0e31d9b88f8bc2526a9))
(br 91
(k 7 12 0x5cccd25819272110324d5a4bd430925a5ea168e8bd1b4f658a4453525989251ed2f12581c76a2207610c224cbd398489dc98aa27d81c96120489734930933494e67728492a4c458f64747ba6845ca65e4bd2b92c0e429d1562acee5848b08998aae064c53726284d8448c7526b5)
(k 6 9 0x2129d49aa42acee49ad43fd17496421cd25126558bd484e72f8488f2420da34a3e12935483dc9450df71d12524b039095149543094e82051eab24d6aad)))
(br 125
(br 101
(k 6 9 0x36a3b2152a2cb522e0f697ade0615b3722b17102af1096050397840e5e7b25e778eade429d07bc6d292473745840892cde42771024ec5d26a9)
(k 7 10 0x4dd255ea072127281ad40ef514252181a740a65fa850e484a144c50a7290cdd3627438a2f1b24a1c6720a6433749aa48a8a19c88e963398b88ea744ea8493048c7516af9084be42931218e830a6c90a4e5e91030c961258430c96429d5e8930774891649cbc17a9357916b90899796aab11da3892c24a487b12277aa9252e6c2176532197a7606b7))
(br 137
(br 94
(k 7 9 0x92cc5152662762e2528daa46596e2249b14cf69d92d4425d5225caf2dd2225c1852ecb12b2fd22b7998579eca3172b72a64a32cb98bce44b93a0f3136cb9baa49d9888313a875084d97f371319ca4aa317e4dadd2309)
(br 84
(k 7 10 0x474f326e93a2e8f16a8ba12ad27e5693f2b44ba764a26e8f10f3f848a323e2ea109712f84cdd1756abc8ba12949178e95b031090579c88f84cae6e0fa95a6c930fa4e53195a3e4e15a4ed9c9293d2b6a35314298a132b0f640892c7653034b854d2e812742733d84a3e2ecb)
(k 6 9 0x968919cadc24d6a4eab425d6a4eb2c4b596519224e89332d6a4e45a93acb8ba545a8da2d5091b5564953a16a4baac4ba755a1722d502976583da04bf2e45aa7252e4a1ec5f0e6bf97ca56f03)))
(br 140
(br 101
(k 7 11 0x15f17058d754a8b0509626d45c542c436a8517090498f61ec5ca132f5ba2e42212b726645c9e0620c908c2772062e9d102588b10c647a062e25c9d81ad45448bcc440c869a24c8f0978d9172950947ce54d368b10f6a18e95d2ba5d103170a590aba8bd34a88a526e7b90c953a11740a6c3da5c4de128ba4d5aa9)
(br 129
(k 5 8 0xa30774eab42ae7b2133f4eadc25c2a44aa764b27518971029d5688b1169124e9fa756ebf)
(k 7 11 0x1275d2742851715126b504995ea315eb74580b748d24da8ba6845a8cb70b7116a35092657c953a56c845a84dce52316a4ea3a935b84da74b5568276429ccdc50a554717272a69264848ea1223a849ed3aa113a939284388b5f91d1a487478daa1518af05d4e525ae939574b54969b2b798bf2d44d97e5f0bf45ea24254290c944d8a322e84a6d422461f4c69b57850c24b549cdd5aa9)))
(k 7 11 0x2bc459025e9849887f8f70309740ca630af6a209bd44c2bd84881bfd2b0ff3b9020ee610e6455ed4c3b8615ea572f12b22e4e4bc5cc9e067b90a74b4a72204a8a73318b84ea544a52e8181ad49ca124254246cff4a48f27481097a9a068ba86a21f51d2f49d09d5ed3ca987d9aa2e9b1024eab66211b4d97a56a044087fa6cad3987fd4c52cbcee2a7273fd373da7642a9)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 e6 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [98] [104, 106, 102, 107, 105] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e6)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4
        · exact e5) h3 h15
