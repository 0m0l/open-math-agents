import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H1.R1.H3.R1.H3`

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

def rootR120 : Nat := 0x1000200000000000000000000000000
def rootB120 : Nat := 0x2000000000000000000000880fff800000000000000000000000000

lemma r_bits120 : ∀ x : Fin 218, Bit rootR120 x.val → x.val = 120 ∨ x.val ∈ ([105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits120 : ∀ x : Fin 218, Bit rootB120 x.val → (108 ≤ x.val ∧ x.val < 120) ∨ x.val = 217 ∨ x.val ∈ ([107, 127, 131] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed120 : ClosedState 218 (rootR120, rootB120) :=
(br 123
(br 122
(br 106
(br 129
(br 145
(k 7 10 0x7b30d5a7f1424258a9f21213e9b6087b27c9b0c54fc257a26d768f18a20a5e94262a7d360cf4caf4558de2649cc257aad0ab1cc80a933b84b144c85e9f4995585ec2438a02994f8c530480af4de9b47cac569565d8d617ca59cd1e2ecbd0de2ad832506723d3e27d825ea64968ab304bb2f6722f68211abda2c25371f)
(br 142
(br 101
(k 5 6 0x92adca78a9478b79f9ec266164bc478c93ed3d563ed6e97)
(br 95
(k 6 9 0x52c4c2752afb9da7c15a529be9f0b036c951352b0c9298645894a94c17dadc29492986a114a99ad845a844aa969e12aa52ddf6cf)
(k 7 10 0xcf19ebd226b71399284f96d32c113ec316e30d4a16e5b09c9d53e1d56ec76089a926bd1299dadd9efb0c71dd3e1bcbb31d1e18f3b14aab24ab727ec38993f8f8c930cb731c4a56e970c747e722546d94a95f6ad0c18f89f23d13182fb9d8c13ee5e1f73b4fc92cbd869b)))
(br 133
(k 5 7 0xbf08f6597f4f05b91ecb14abf48c2442656525375f89bc259729)
(br 130
(k 6 9 0x2ac36aa424e7697ab4a1adc4499e196ab2dcad3685ba3c9b19ebf48c9c2fccb4c8c5548b7ad84e53abf67c84979255596f1f)
(k 7 12 0xfb16ecb16e6789f6099616efb56c945b92560c7c18b2b67c84af8c324e28686b75f824d5a5bd0d3709f23d5a1864fab44f986a92dd1313a6a7e09f7db0c5b89f61a846385bc4d1f4aa4230c8f47c27e268fbecdaad1f63ed3e4ec488fefb5b89f61afd4a05949d4390afd9f29)))))
(br 99
(br 133
(k 7 11 0x15a528a929cad6590929cc39b853cfc53d553927ec917e9fab5f7290912a59622ca730e6e29c7f26e9aa3c1ed5a5098252afc9bb3df71d054a526f53852a9e5e0e6a70c1539525694a6f15252a1d1e16b459f6a167cac16ead2baa523ac14797e14a548891d55a29d932d11e1d5422847553c767f13)
(br 137
(k 6 8 0xa7c7494916475297d89fc75295b87732d5747050b053f8e8a594b0c5b856c45121135d25a4855b290c32b4c31d529250ea30c75833b)
(br 136
(k 7 10 0xa72844691f368cb8eaa426cfb4f9421863153efb54af44ec92bed3e5b9433ed86ad286186ad4766e4ee3e13b9286d94ab51d7da944491f5382ad4e4d9e8a15e853c7c4dd42fb8eb044d8a50914d84dccd42bd9b8a51295ea85f6cf)
(k 7 12 0xab20430cab3cab4a10c356b24286b264b06661829f182ab33e571d14e658cf306565693109b9d89b29d56a50fa5eb063e2a51f4ae530914f539960c353d4e5f8a965c742fccb3d99f2199832453aa63a6d23ac117a25e9b55b3e560ad2a4f73b2dc5b92529d5264cc4ac909152a7499925bb063f05))))
(br 94
(br 132
(k 7 14 0x3ec67b14cb0c14d99618b0b4464e27c3aa020695193e912a58a8f05fd02ad404fe4799e2a482a453e9b91d246293794826d9e9126e7da7d01938a94dc5d89f9ba029b91cd4b486f3149b09ca9217e8aad28cde28d2644c95405568f0c22553623ca962a7e4613f234bd8227c2642048ea391a6d9f2b)
(br 136
(k 7 11 0x28c5f99633d8a9119e2fcbe89986a10cf7d93744cc319efb50ca413f33252fb4894227cad13e524de61a6ca19183ed22bf1333ed229b1867da859e186a1609649ba3e1873f8982467e9730494b3df611f3330c9fbed5a186a11f69f07da7cc3ada5c9b845ce51d518adcccfb4fb3d7e4fd96790cb9794625c9f15a4f9228f1134791d4d9966f9989f18a4fc4d864ccc127a8f836a7c9197cfdf6a9)
(br 130
(k 7 10 0x9fce4cb12265ca42f91e67cac2173f5f99632c4b9828f33e571d0bf32e6632cbfad89f4be5606f95a3c27e66bf26661a6e7e09199afc99a569b67c844c899176c34d89b09f4da6657231432a6661e4fa17e4da7c931294dc8d331f)
(br 133
(k 6 10 0x27e5f5099647aa4508bf19735b0a6427e7d6597e4785f4dd1350ce424d7e226a126a5b8972b4cfb5afd162268f2fccb4c98626a9712e9597656cfc50b3df729)
(k 7 10 0x8f998a324499137339ca53230ab9988b11f332865219e9b32cbf19e4ae768f47c4b99e08f99d6582a14cc745b8409474f89b2858622d6f3f1425bb063a0a19c9a490aa44d85d9bd1e23c9b4fa6447cde4f98b410995689b314a14fb0e4713)))))
(br 84
(br 144
(k 6 11 0x494bb31445a7ecb0c52ee46a70a1cbc9f4d94ec323e5384953f2b47ca75d93f4bca76184ecc5961375b32c3d8be65a2c91a9c53b0d8b050b730e3a3154a2646296ea727e4fb0e4713)
(br 159
(br 136
(k 6 10 0xc311a8ea9c30e3a08923e7691c947d986224bb30d362ec8753d5eba6d27a2b4a70895bb2c3695abb928ad7da444f58a14e36a7cc91431d6085098a8323a9b29d8733)
(k 7 11 0x1829b12f98a9c2ecc14798a17661a6e87230a74964629d6f1f0c1929574cc5b9864ed232dd1e50da63b132562de262b4994cd1e4a5f63148f2dd9610e5f1bc6298664898c7583330be4c4a14682f8a24c4aa6f56a443ee52988ab9bc491766497c629d4b79688f8e9b54f0b))
(br 149
(k 7 10 0xc92ec9794ec113253c7c305366284faecc13154f230ab18a55a7e4713246468c112d91b14da25e3793f2356c2443898b14cb37a5e0a73ed5136aec2ae4652a62c524652b248e93a5195d5351d36b051f0b)
(k 7 10 0x5d98265c9497a9c53b0c2965efb09d6298647ca760ccc50e4630cbb4689f13ec316e919f6a716ecb0c927e46c536c245354e6585d9974d94850a62a732e3a3ec48992a732e5e4744258a5dcdcfb12798b2d1f0b))))
(br 144
(br 137
(k 6 8 0xa12744f986ad0bb4f96e264a161c7427cbf2dc4cb0e3a2dc8b27e52a5132538994f8a75b82fa7d8a2dc1855a3e98a50a7d8723)
(k 7 12 0x3c879568c3508c309ba3e46bb2624f98667afd331d0cf5d94e658349b4970594588199b3d7e27c811e58a2045f96e1333dafccb4096462996619e55a25cc32468f92329d3ebb1319d9864cd1f4fafd3305015b3797b0d362dd1e538ad658ad25d7e1332cafcc504cd4334a757ea1678a11865da3e33d7e590cf0a52b49d9d99f5b5f9e53f11))
(br 79
(br 149
(k 7 10 0x9128e7323050936996085196b534daad64c7414ec9142c18e83e91ebb09950b04a094ec591c4c4bcda19b3356891a6426e46a75d8891769912f137234c86d64a9d8214ec962c144bcda26426d1a6696c915d87dcbc9b047c8d2f53b358227680c8c5292e4bcdb29568ad112ab33c9da73051825294e56cbd8b09)
(k 6 10 0x993249d8a71829b91c7c9b83c8fa48aec4db145dab6a7918c50bf4cc95f70917e8f844aac609571f0791ec619d99e94afe6625c5ba242fcf230cc564912a51765fb3df711))
(k 6 9 0x8f24648d1e8f84b4f65ea712f53897a9c8f558ab4bc4bc2cde65ab4539262464ba3d560a54c9931d42d0e67aec4bd4e3788492f8592f82a9d2644d094150b4390542d9ec1)))))))
(br 103
(br 96
(br 95
(k 6 8 0xf29b88ccc0db0993c2c9c893ce54a8293313f278890b2764dccc27e66fb8ec348581f73b929b42849f29447906999dd5e3b03)
(br 77
(k 7 10 0x48c12f7da7e2213efb8ec34504c391a0211e1fd43233ed3e26410ea191b0c86cccfb8eaf450cfb1f69f88852b0c2961b3314afb8eb1c5e91519a5297b094f837d044fc9427cbd97c260a214a526440532bd05f999f7571f72f1014cc963b2b)
(br 125
(k 6 10 0x1190972821b6b2a6a3d4a2953f2b17a1429f63c444654a295324f8a58685b25e6d8191925699a6f595e84e54a8f6389c951958b71b6069507527618ceaa547b1d731d)
(k 7 10 0x10b0c38899252c344ed46c711d31e96919092f50d212c79d8bd2129f13e1f63a64b1e16206991ec81aee868f04f89585a666a13980c244cc2d7a232acccca7841c0c47a9f01aba6426633258e90518e4253e41a958a216a513a6392b0508f36a1a2958e284529328f4ac75732b))))
(br 136
(br 94
(br 125
(k 6 10 0x2e63b3b07b4888c9eca3a3d3e648509ec8ca3e3b3304b916bb27d425c89b1214f8798ea84f627c51d3e8ea844863ab947cdc4891d0be9ba7d4215548a7d36244244c947cfc3a84dd552264a2d732f)
(br 95
(k 6 10 0x14109fa4c240ea9b30c17d4204da4a45667b9c83c8e28b26cad9ed3e4dc518a13dd6e3b330519e438a653e26f290a327c7ba4c9d222443c93f489728b30c9ba663b0b)
(k 7 10 0x14ac90be4ca8449c489932f45ae42e682324fa0b2b94c8a4a44b925ea184cdc164b92ce99a0848cbc9f84851c8d862444ca7c8691e50c766650499939132b9a0a44bba1a6ca18a1ab741919230fb272462664f5b858910a30c22f9ed23490774cae42f93212748934409210f2b5d25225f3dd6e66b3)))
(br 92
(k 7 12 0x23aa5047ccd7e03315d5d3aa3c5f91e99a19437da74216663ec4e89b3a86d52a3c8e84d9d4a5476668545c3427451d3f459b54a50c34d250d428295172342cfb5b86d133aea744ec8532b305d1d5f61d497a3a854d845d0c8ea6cb31922669da6e8f8ebed4ac7)
(k 7 12 0x3ed431f749127a49327d1355768686a9410b9b881266b6a15f85f976a18682ad1e464f73349c0f69f92cfc2ac34a142ac9a3e9ee67491352e87b3c8913492720c49cf74940a744f841ccca1c9cf6a159b341430d127859f64352199a7d7e27c8312741a24418a324248509939eeb607b939a423c4e99a7b998999edf681a4a445264650c7d93b2566c5)))
(br 91
(k 7 13 0x11d2465efb1424049ca545250193a47093ed2240532b307dcee3a22d15425014151d9387f12938a448e838d3e520e29922e4f3985afc42d3220323224067a7ce4fb85a4566cd11d26509938a7c9e16255092029991b244850545845a071d0bd17a86a2e730b5f850517274742ce735594313993d9d172314f8e893d3e730b59831c6d52c9427485868a8c94a3a965292f5581cbc4363a97c2df6b9)
(br 81
(br 94
(k 7 11 0x9dc74599361675b93884acc11691b5a6e57050a0a2e8695880a2ca0cad3657445c1426c5fada570959c8c22c7d9582f89922d2aad8a11343c90295a799c9385f958810a12fcd69e7d5992949c93a041aea6a508b0fa95075509225fa7cd57f0b13b10ba7cd516049a865685a773784848b1c3e9321024c9649184cad372f)
(k 6 9 0x35a16b316603cd75662ce1b3985a945f83c8d3271172359c1412b26c2495c344b55b9386711a5fa7c2d66c9))
(k 7 12 0x59c14528499570114780accc7296ab926254a59b49db1d4b038e84ea94122750c2a527656950a64595622d4b0314ac70a4a36462ecab2e94ab382ae440d7640d7e64855e020a39b657015992317e59a9491a3e071d23a4748ecad2a23a8f14f5291efb81cbd7227c2963ab913f40d2b5ca3c0b9acc56564dcfb4f90948a6d7a99)))))
(br 100
(br 136
(br 89
(k 7 11 0x12305268eab93933293278588b0571a5576791a3ca18f63049932c89a3c56932133134795c56d4a3e9524c9ee162869929d6f3f07d93853d26460559f69367998a8ccdf64cc999f50d0fa539f699cfe269f02f99df614f2744c93d4d563ec539f7535b85f22653cfe471f)
(br 99
(k 6 10 0x11511f359f64ed0b1172f47a941069f30e6e23d3f8989dc242bb154fe768b8f88f2dc398a6418fe44a7c9da52c37dab48fa5e42d1e468fb0ea4fe530b11226efb46b0c44aad5aa7)
(br 94
(k 7 10 0x5f26684cdc22cbf1f13f23c9f99c4c1853e5bbec1473b4f9560fa84a7e2648d2f0e31f09f45a13371339f87d426471347854e3e2965e9f7db1424cab09935ade3e0da3aa2c42d3245cfd1e7dae459c87999333f93b2dc3eaac8a87d60c2d1e0fe9308f85a66a92de7e10e47b0445933151334b899a3d525bcfe5ecb)
(br 134
(k 7 10 0x4fe16a727e7d93f85847ccd1f55986ad15611ab725c895391f07b2acf32f089a287b3f83fc7453cbcdb3f568c52b4a721644d568f52a2c3a83791f33658ad9f72f25cc153855ccc36a7a4fe932f27e4590ec362aa499841cce3e0ab99a262626661225f60ab99c7c999871314afb62882ab442d1ea50ab56a2444b054e9f)
(k 6 11 0xa352bec3055b858b77da9c608979f59614a4b9f432e7aa69b58a0cb56c91a3f5d538c50fa62a9d8625f3d7d9b425f3d7da446283eb054e29c8f1826f65cce7ea9)))))
(br 133
(br 151
(br 101
(k 6 9 0xa768c54264fb25d525b8750e6a93454f3f10d518bd55855a5448946a907d398bebd4b8bd0da62aa4849323eaad1e2a4d11570d53cac2ac48aa52e5b9272354f03)
(k 7 11 0x972529f0ad4b8ad4fcac21a68ced3e4ed8e2f44c852a2aa35eb444c8519be9e1f4a29ccae8a3a297e12ad2128aa1ab995a3c1329f182c7618d11830d10d8aa2c55c0e9e0994fcd44cb4461b1c3a95627ca393c36b605f12e52828b955ab41cd3d55b041f67a3a99a9995a9c2f66a9f8b715a3aa9c5b95a608c15ea7c4c55a60cae1a4fc5bb44bd2b652fb))
(br 101
(br 71
(k 7 10 0x23a9484cc74daa905789a8eb30951f63ac10de608559dc5b8ea95869a24fcc15e9470694a91a5e8a4aacfb511221846942add673927e4d4a926259b444a8fb0d1829faf64e2ad4f182bd29eb34363b61)
(k 7 10 0x3aa5499b0a9c4cadc2a49711b3f5b8b726b3f5397c8685463a95aa5033469e1524cadc34460a54b60fa991528d248ad265613692d4a51d48a9e7e6f21a81a524c495a62999f6ad16eb3073379295ba9e7e17a2ce7f1d0b39cca69e7f))
(br 156
(br 91
(k 6 8 0x1274fc22e4e68d3c244c79f94f1233f86c4c60a62fb27e17ca723d3f9389f4fe260cf2713f3fc749fca69eb3)
(br 81
(k 6 9 0xbd2cca70c77d853c34d1a79bc5990d1a3294ac94ace9e7f0bd2b9562268b18259bec5eb46de1666897b77116ab12e3454a609be9e8f0c32265f569272df134ec2f6265f6289397d669f)
(k 7 11 0x12a6f085959668f22695a7c4c4973793148d294f84bcad0d2cd1f4521a17745c342554b2b0fab3478b34ec8b3353f3314f4354e7d817eee8f9584a4f74f599fc458a52244487f3f5389fa9d3e4c495a264a5f73f4785f59b1c4ad1e44c8f3ed3e27c7da3d8e2b49f8fe479264acde9514a56844c359a9f0951f63ac75383f9f44b87f0fe7b4a93e5f13e3fb3566c1)))
(k 5 6 0x9ac3447c8c2a2955387f17d661843ecf495d451f1d))))
(br 145
(br 151
(k 6 9 0x344b71a28a882a12b745845c266e8f8d145417d5a51455d75730995a3c52cab8f90916ed1ad915425050734ca7c258e6ab182478fa62a1e56a7)
(br 96
(k 6 8 0x47c3f91e23d3f0930c23d522dd1f8186d2b441656988791fe3ecd4fa9c3f91e4f89512a4caf56e10544a9c478614fc259ab3)
(k 7 14 0x13f2b2cc47da2235662568f05f958b917ebb1f5ec2427e561669f68c4c27e560538e22fd5cab9fca34fcae1229d1f27c8f966539867f8188ea3c7b30c849469f89847c2423d7a575091fd667b30e86ad1164251568882cc54e22cab56c1a2858aa13435985994e6185f0be6b68cfe262f4b33444685d97e0627a4697ad189ce63eb7)))
(br 142
(br 101
(k 7 9 0x3faf4436be153014367e930819febe54d1340ca707d2ce56819fe9eab0a786829d2b3f8984c84ca9a6d53cfe06b7093146a92f62a15a54d845bbec439561b56ea707227ead30a2e1a2acb712a1b56e2a26d55a9e072f)
(br 151
(k 7 11 0x43420d156386186a071f0c231e2a23d32a7cac6189f3083694a7f81bec8f90d4ad1e7dae40daad23ea7b058e95855982c7093a688d25532439572b8a843a2c45d2d2b2ae1a52cab0ad305574f0b95593260cae063054d06d5ba1ca68875b9320da9960c0df6a7)
(k 7 11 0x61a770d2263ec419f73b8688f9fc5587f29d3f5711f4fb1e06ad0f64b893bec86a7f13598b324efb21a9fc4e9ab712b1519598eab27e6607f186769f7d8930418fe49cedf69f618993ec3eaac214957dadd6655c31d4a4346d2055aab0da2055a435033eb0c43add4ec1)))
(k 7 10 0x56e5ea72cd2b15340e5ecb16e2dd662dc55ab72f53853cbd9614665d4c60a7c32d166893d1562ae9f3953cbe570d09fa98b7a193b1ec5c94eab1a22f85f9ad6c668a2cac53d0654cbe54d4f0356cc453c5f13ecd53b065f1f)))))
(br 97
(br 136
(br 95
(k 6 10 0x14aa903d95a81869335485495a8190b14cd1334b9191fd4a1f69745489aae99a6ea32269b9ee3a0fa970791f4c2a34f88b061509273f0fea54555abd)
(br 79
(k 7 11 0x4ce5f0d12f50a1acd26697a46c515a2170d21acd5386695a5093b86b041fe460fec130af5362a49d97aad28d8b3715a1533f50a1a6683e9843f8fa9b03e94cc2a15e814e7f23112549472162c4c9f9259d90d4966e4365e25cc126c0fa3ccdcc2ad5e92114a5ecbd8afb)
(br 151
(k 6 12 0x2b50d0c143aa4c711d5c95a26ead0852957256a2e1a54840932389722066ead5e8608fead17a528a556cdd8e9b2b62b71d2b6ad5498ea70a76095a1826d48460c74ad5497afb)
(k 7 10 0x304bd50829932b90fe14c7b89af536434c153829d822dd730d08d5cb1c5b8c74cd8262aa50611a90853b04daa903dc4d424daf57650cb7036c4d6e414ff0d07e3796ea907b50d36bd07f5287f4683fa6d820fe9b5eb1d5b3f))))
(br 130
(k 7 11 0xef230bb2b6473f091af55b2f1829296e28c435831d0c7346be4fc96662a4d115a4d5823456e3e98a9f91890ab44dc74d106921582c718262a7e5e24b332722a4c756854b063b2f060aa63b0ba7a9c294b749676045d0e42ad1a32599a16bf)
(br 142
(br 96
(k 7 11 0x4fc9f434c713f5ea1a4bd8e4353e9b09bc2d4242c1435785cfd5209f9bc2d8e4fc2ac4c9026b97d3e064e45ccbc99a721474f4de328186a9c2853e1535718e7d1395e8b763a867e13f16f3b5097c50a7e06204b91033986c4c1069f26d536389ccbe1a27c4fcec29cb936cbe06fb)
(k 7 10 0x7dcbd3644d7ea317e07f30946a548e2631cfb97ab4869132fd7a22c9b63889af4c708b52c35460fb52b1c4ed4a2867e91c0e4a484c740c14e26d8ea556c34fb9789794b42e7ea905354ac7a78a91aca79fc4c86a06bf07f4be0663bed6eb9))
(k 7 11 0x3ec26a9f6689f68a9c434b904fc4cbf52b443453e5faf672a318e2669a948518ff232fd2f5eab427d4e5f90331d72143291f689a34a792989841a7df65fa644c94f9490d3a8bf29d3e27f2941a95a2b71a22853e1a286a94bd8985ecbdf627c688bb81898b353e991a26387da1b4d4fa954ec1))))
(br 94
(br 136
(br 125
(br 151
(k 6 9 0x52a1c23e7e911425c83aae49b528cb26d831d27e2428b073659733f4b96ead26e15d3d9d4612f95a0f65f628a5305369f)
(br 79
(k 7 12 0x9fcd49fca42cd1e4748caa77f2f8a504ec66fe7b38ccc266a2922a12dcc1a9854b146087bada86764ed532773f38c7c12e60d4545486769f8a323c308ea4e9ee671303b9ed5225c49b048f14725cea51cc251d267b508264c2530ea8f569153053737)
(k 7 9 0x17e910b98fab460c76769317e23b3b908bf9489124c489ec389722e4bf5315b475425c838a2d5b3b8fadc32d762ecbe4cd3726e94dbc575358c8a4d8e533f4794715da3ccc52d3f48ca4545159d91999c757f0b)))
(br 132
(k 7 10 0xcb2771f2b665823e169f1372f9bcd45d89f2ed8a1ac56e8a5f5697216e4fc7d6622b2f65d4c0ab306168f0ad244f60f6ada4616bf0c14795b598b32dc8f1ee269f938c526c50cf685a3c478914d8c51226159a7e4650c919829b32e5f49)
(br 153
(br 79
(k 6 8 0x1f43097c388b3a483098a7badafc244a94d8ad9eca514a9b38c7c0bf0b4797e2b53737099304a64790b464a90b34ea66fe14ca3136c13082a4fa750b251d52c516656cc12c93261274f713)
(br 142
(k 6 10 0x4fc85a3c25c9b9f93f47c4c0f67f11655a3e26b32262266f868c19788726e939f9664bc54cfd1ecb1663183ac4cf64dd1949afc1372f3d85f2b4bf246b911e63a7e9b4989b11e7144c45ae5571f)
(br 86
(k 6 8 0x8f92e32ea69308f0fb1f46aac65a3e2a71f55862a731f919ec17c63a6e3e30445a7e971264b97d972f0cb2ccbe0becb44cfe44d1e2cc9313f899ed7f0b)
(k 7 11 0x295728f0a13dafc54b2c44d425c936284b9478c165852c2d7e284b91235ca3c46899284f697a6c1f556cb14abf11f3d95685acccf3911e2aca13d832ebead9dc55d9d2e216bf52847aac5fc2d664fd2f09fa6ca13dc7c97b2c3db1c42d2f3da3ec62268f14944d1eb308f2acf64fd2e59b2c859133dafe8e91))))
(br 160
(br 92
(k 6 11 0x1c4468f24ec748fa4626c8f36855a468f529d41568f9191f59a4411347ebaa508f52d1cea0f23682ad1ea53a8b74ec4c56d471f8e88fc8d226f08f2cd1f11e2de3e7f8e9530bf47d3b3f2cd2299)
(k 7 11 0x5f84d59996911c4898246b71f123134d8915f848cbd96246a30a362a44c124665a26b312748d24fa5913e28cab65847c2c872ac4e6165593e7d599e447e3a5d93744d3e47c2ccdc8f9c42763a4fc4d7e13a90c4d66227792cc59a4447aed9699))
(br 76
(k 7 10 0x85b2c65a1c899966f0ad21d972f0b91732fa184dcbd0b9b92f42d9689a3c8eaa65151944d2785afc2fc9b9b8b389a7c5f92fa189fc6456cbd9613b3da6c2dd5a8e9764f9c4116ad9793f4ee3ab98f84795b0b27e23d799dc748f87f918b326cbf484c24ea7e275d)
(k 7 11 0x17e659d426e5ead2848f847a7e2627d7e11ebb599232169da471307b11e9f9dc7d2f56856cbd967922654e3e32e5e48c2945f9dc7c65cbd46a913b8f89fc4c14a2fa8cb79dc7e3a2b4499153ab2c3a836c552356c7e5eb9))))))
(br 133
(br 101
(br 91
(k 5 8 0x2645fa9f1d29f290b3488971ed7e1d49147c9c23cb38ea521228f8c9a33f13f4895b2f)
(br 73
(k 6 11 0x48afc2b57e2b4f74d1194c8995484c91d46529488dabf1fd5b3f10e638752b65e4347d3f87dc644c9a284cac4cc751ec113268a1263828cad5fc9ec2264752b65f15)
(k 7 11 0xfa3da5c2cd22264ae3da3c958ce3ea1c438ab115474fa68accfe4fd7e4647d9a22ec9c965323947d1c2a51e23e7e21c338a33aa3d82146430a39c96495c252e2729723c6892929f2b849fd66811522a4f6152fb146475527d1225da652e0a34b8fe7d1323e9a28f6088707d43cfc2ecfa689328f1a23e9fd6735)))
(br 151
(k 7 12 0x4fc54ae9a284c8c1c473115425465fae909a88aba78a6ae6c64f4344be38a8c8e2ae426c7232a31511568972a50d11f546c14acac256c14782e5472b24494ab52e464912b56e2b4b714a4650960a3c6097d3efb)
(br 96
(k 7 10 0x27c9ca8428cbb438fe4fb44fb040a5c958a1272612ee9e872f830a544e9ec0c3352fa1d3e4e44ac24d112a7d3facc27c9acada23ed0956935227230fb8ca121a25f1464f90e959acac9e9324adf71dab88ea4693cdc28ede27c87bf887a79572b27a3a9323ec4e728f)
(br 156
(br 91
(k 6 7 0x27c2e51663a3d3f24e27d3f898a31229d1292f984949fe9eb307f1668b8e89fd3d139486b42451b4459a2e4ebf)
(k 7 10 0x17d3f130794f9131293dd3cfeb3102498b95285f91884c9e6e5747d2641d64694a9b09898a50fa7ba7a3c4984269a9fa44f64cc9386189d1c48a05664ccc752afc53d2e2947f0a548cfa9f898346df2b2269f1133ea5c898b934656a54792711e17d3f2b09f3ec4c2554a3e91e06143cd4bf4f59889dad350c69a9134fa5c93a26b303a98e9e31e6e89a957ea3))
(k 6 8 0x3ec549724c8ad848912b4b97da3c4f95a1a28497d22b30b92663a11e45ae435a64478d7099394944e52bf)))))
(br 101
(k 6 11 0x2ad010daad90a3b331434994340d6e2deb72712655cac4ad5b2f0fe5bacc97856c264e08fa7a5e6f2663ac1)
(br 96
(k 6 9 0x27c13ed195a3c93a3a4ae5e47423e729f4bc438f697d0e469b23a11e3fd0e46b30d1426465b8b711e4753723ab8ad13284a6e5f1f)
(k 7 12 0x13ebf2cc5f9672713e529672b09f95967230bf13eb39994f9389f958234de4fcae4654c974fc4786f1ee1323a1ab44fe4e4245db448b9188ecec1ee87275f8081264d76b1ee87271321ac7ba1c8d662cc265670111684ab4bb8fadc5c95b2e54f5693b50c4a8ab5ccac95cfc56a3e25456d24b995c8d1e13921e5723123172a59593e9927e2e499528316134991ab5372f)))))
(br 91
(br 130
(br 104
(k 7 11 0x17f2548422d2256d4e20d972f28625e6bad88351491a584fafe7621a754059727036d344fa8c1524c9b4a55f88959a464f0b17653846c049f59c8c3d9559d95b4ed3e48d3b8089126417cf69513b92a35771f)
(br 92
(k 6 10 0x11653a4447e824c93b29d5211a9723ea548d172114e23e8912f8fa95170d14e23b3b42d7e25e976588b8fc0c2963ec711d17cb5a3e4e52e3e27480a348fc76462452313fa7c7616b3)
(k 7 10 0x15286cec54a1a4363b0b217030958489d4cacc8f90d97a0627e462b6436732747616a70b285844d6d0b5388b29c42d4e898687b24b1f09993a3ea7092ca5224c89960afc4c90b44b2e0627456a12810b224a594594e9123e4248b29e4685a2566cd)))
(br 136
(br 102
(k 5 10 0x11f29c4f8cb3ecad40c345c93a0a3c4d23a4c94fb4888f85cc94a79fa451a2b4fb42502b3)
(br 96
(k 6 11 0x29cfb0a736a7c12349e9a9f3684cc94fb8eacc5393b4bdf70d0a17db1c4f87dae44f8fb8ea3d8e3ec4fa9e1aa512529cfb5490b3eca74f8812644ca7d669d)
(k 7 11 0x13f25c8923a9d115225321b4eaad13f89a867d9392b63ea514e5683ee5e8f9d51223e8d4b91313baec7c97bed4b0d052cbdf625e9dc9447676fb9084892f2355a1966d8ec967ea924649523af843a2c48a9c48a667e52cfb1f75f23a992ae3eb32765999642c2951632d3b92cfe260a59da2e3e4ec9dc7df6c7)))
(br 104
(k 7 11 0x254cd0cb979359c865aa69a8d0fb9788990f2d10e3ac36721229cd3cb309193afc1133559e4efb24e9690d9cc4e9aa5159536264bd394d429d234d14f239886d4bc428db4d8aa64122cb3ee5e53c3ed3e197313ed236315240d2f52d569a44c2969a08535a953f2cd1a29cb366d3e7329)
(k 7 11 0x1674721b3920699103418c75685991631c8b3ace4458c7a6ab61aa50a731c29d4fa6932b39f859b2e061169388b29e7f4d08b5285d1a5673986c74538a6acc536628cc0c4e97e59cd53217f3540cc70a6beca6a9e730d5285f89f9b566990aba65139f84cace9ea72764ed8efb8eb045f84cafc0bb36a6662cb81a1a2728d10915b4f40ca566cd))))
(br 96
(k 7 10 0xc518a9f12524b09568775cc7c81880b14868a554ae6568f13e42499978aba4a27e5e6f13e998fa6c2764a27c9d4cacc23a6fa790319a379332b479032a456b1e5ecb10d40c43cad1e4748e8cd1d6570ba79538f92754c2b4ce47aaf234f8424db03071226569f0ea84b1e5ea7)
(k 7 12 0xa723ead32c6584fa055a53ca3c948fc4522b31125287197a3e4252b29c868819088f85d3ca48409e54f2f5684fc8ca71093894f1f8884490154a3c549474ee434f0ad4098e54cbd96c5056c354e658a7a2ca94791115b2f8f8175234788f9289597cac56e5f1f1521bd2acb4b8a715245a1a47e0652c952a6568f5288f23f1132d66b9))))))))
(br 98
(br 121
(br 143
(br 102
(k 6 12 0x1634ed12345830d5dcd4304d216ca4a821a64abb44c145d8bb60c444d505444da4344da7d82ab19640d0d22e814d9251432322ec120a894fac44d5253460a44434a2d1717ed1ac88b9a35944672a5)
(br 92
(k 6 9 0x4151110554a061564d9bcaca2e1aa520a8a850676a79bca7a2e1ac915620b3309b8ad04de48c9786da0c544365ea545af44451a48d6240d0d5290343592a7)
(br 82
(k 7 10 0x325252ba2a64b350812a4c98b8a7193179ac541a53e818a76493313b25548c968c14888ab4ae6a26b253453e157030c99acacd153c9c9284797e4cd3f35262d109f13f3f549a325828ad1525ed3d258a89cd749cccd250c94e51e5fb461b3b)
(k 6 10 0x354bd29c98a7c4d6021536982a2240505494d14f8999a29f6086aaa4bd27e2a27c29c44a7e6a8d1253692a4095249434b44494d14496d3f0513e2062e4151754b56629b))))
(br 134
(br 97
(br 95
(k 6 9 0x14a262812954e14a913dd2c223438ba6e14a40cb4bd16740c46669b10392ceca49199b8429134f1133751852a4485538a922242a7444a7e52a45070b)
(k 7 11 0x1fc52b3c56856c454a9f26617e5e0acc462f3f1625297b2f3f842ccd9e17d2f1023e66b331153e57a5884d20d25529fc9a94a97b3e9e15a2233f589034bd4a7f26a16c67528893e4a588a7c8c85cd1622cf9ba6cafa8614a9f9b83e6664d5318bd248bcb503a78a126b0315940993150915094f81a965ea7))
(br 102
(k 7 11 0x3e511284257053e48ba4b115fa7c7c8c13e6562227c92536cfc409f27f0da7ca3d96ab03bcad3e19e8bd648bc443e4cf459118ba0536b105b284609a6562ad1e08727cc267a84089b4cbcb127e4b03445362122a68368cac4ac5c4ecf64d5111133b4fc957ea5)
(br 132
(br 100
(k 6 10 0x3ba1d4667cac5045299e39af41a6628a9f267cee568f0d28a8d152a06a707c92245a9e5e2a51ecb)
(br 82
(k 7 12 0x8f19e4dd3e9b2fc389594d44d97f172dcb42ca306d2699a9350c79789b2fe77254e5f2092a726d17023d3ead29c713099f2baca840e32bac835cac9287b2e28360cde6b03056cdcfe2769aa557e4ad372573b12a5c945123599bcbd1ebd)
(k 7 10 0xbd50423cbf33c9f95be44ec53a14cb7c8cf25e23c9b2e656f95e9bc3c90a26d9e10f2f09b97a56cf588a732c5090a22d968ba6c509625593e32d374d885284cb43cadf3590a126c879582e90ea110ea967865cbd2b558bb29c11e9ba788795aad1a26c5492b4db3d7b35)))
(br 92
(k 7 10 0xee55cac958a5978b12969e9b0c9958b1928c997b2c5894ac7037cac378bd52a23334db3c2f65e1933b95897af51113b95b244ae762f45665f39a7a95161bca532467c466653c7c8de88b3c8885b22c45a6e76a592a3c4652b47881a94c9978b10ac9372f81a9481b269ea7)
(k 7 12 0x8d196f909f8294932df28119e4ad177cd6427f5b97a2e959374ad3e67cd445eb2649593489b91942d2b53869688a78bd645397e4693930be54211f4f2564ad7e29b2b42e9e5647326e5ea714e0d34d1070b5fa5ed126a29ea920ca71529b97c960622cd10ad3466e9f24a4ad1606995a8da28f16d19e43a55374589f1f28b11128cdea9928349f27f27d2568a6c1827ccdda20d2a94e4f992afe76a5)))))
(br 140
(br 94
(k 7 11 0x4cc22d36cf1964d8cf2ac5d14d1f656a51f2979bd1f4f12f3e5333451e1729799f4f45cd14d997270216a3ada3c34afc2951e4db3e5a17e47a172b48c9593623c6f65cbe2a15b5289b67ce491a166b0925e9b93e4bc88a6b376789ac5c26d9f3313e4dcdd7ec3)
(br 82
(k 7 12 0x18335213252b426e9f9ac448b9459185489f36c9e9a4dd172ba1ec53c2e9b4f0f260c242fe6ec39ac0c4be122fca78584f91e5397f0b688490b6ad536564ac56a9cbf8b885a2ebf29ea74dc3593761a73099a84dd3e9b2dea782c69f4d56a9c5355abf29e68a1251d0930a3c47b3c1a4915391f278190345c81c9e232d)
(k 7 11 0x13f0309f4d85f538891ed7e2a59ec30cf93844afccf61c44a791e4f99e29e4fc0e620cba79bc49cda3ea9e8f1114db3d7227c9b91740e9e9b01fd3a85a7a9c5494228d3abf61be43e69e6784197f4748c659365d848f961915568cb40c91042a9ca37c98eb91274ddf281b0e9a27ccf30c67c265ab1)))
(br 128
(br 138
(k 6 8 0x14e2f537090cb9a89b32d7b2708d30cbf162469236aa6e9253cbf5ec5c17b59348b13c89f2f4b1548c12c46393ed511e2a50ec90e64d992bd8484ab2429f4d47af5732b)
(k 7 12 0x8f5e992cf09b67cd440daa234cf9ac94688d14d8d15384fb3656354a1827c42b3d365051ebd326572d02f66e9f6883ba7c7321e5613ed509bb3cd6bd4dcd6132305db54c93069e17a7f4fc9294d157313066b4f4d8d527c26d3f23162425aac1958cd09b6acc57f17))
(k 7 11 0x4f91e5fcb54b0b0bd4792d2f53e40d4e23c4bd4a4fcc4cd91c141a60a285f24153514e2350b47838ab53e5fcb54a23ca7648519f212aa352a3c49d4a12aa54da7cbf5ec2482891c145091af98482fd428bbe45397f056189dc145fa5a334f950c24234c313653cbe122fc38a349d7cc0d4a047a265f0518e49d53111115c81f66b4f0fb2f84be425e6f15654cd612d52121533f88ac59725)))))
(br 106
(br 137
(br 139
(br 95
(k 7 11 0x50c9692d88a2496848af4ad889ec26c5e8519a692913d9034b5134d112348a1a388913a6940cc4408813eb0496a222449f1451fd5a4e87f96a0496a56720da4aa632d84a943e88313e7d5284fc953a5097af9)
(br 79
(k 7 11 0x13126252cb45294924652cb54f2b14d92a5a295060a55196c51a2c96bec7b2fa2420cda2f909445125144e69b032f4fa0fe812250908351b254aad1455562248e9a2f29ca93453042f68af910a5ed36d65ac224b650a94549827cc44ce53456a845092254af4f69b)
(k 7 10 0x2229b1124fd36214bda79bc54860d3d464e5014d97c22562568ad528a547c6f5195613c8097d36c722226c96d3cbe262919093254b2d13f2955b11378ad1529b18cab8fa9c5289cd3492b043494284a9453956f9a783d8cec3106a32ad124442ad8e4a90229a7b3e57b3918298a9b014d8408b27b09b40a94204be26c48964f74925a98a228924698c255a7f)))
(br 133
(k 7 13 0xcb10ea70639f921096d5ccb4094a4f6233f4398e5f05f548cb7c92b27ea90cb9fa9ef9538a709153b2d8e6f0c9908a725a889bd521f57a1bc55a944acc95594e7d7c8a9294a72b58e4b496aa40daa7aaca3a2be44395ac7122bd84a3c2228b908912958e444a17c88f13f489ed7abf)
(br 145
(k 7 11 0x569368b10930d5a0df3942536bd3e42b576379091462a5364255a6f5e84f52a7c97a7d1529b55a3c549f26189527af955a9ca697a26d56c7276a6a7a2433b568c310945ab57a17a52a2c5e9f4a49527cc945597b09478ab23cad10a50cad4e47d7f1568f061a255654a141d64a61a842a6ba1fc912a61261af5369f)
(br 124
(k 7 12 0x12145aecc91fc9f909958a92958e8f05da1d1e1f57a2f57e1114c53652a2c445360c75f9854b254245e9f6769f0156229b4f93d6489b2229f07d4f5928f9daac5e8a9176bd2869e2a4a11219c9769b9f85dcfd4e204893f8a52847520d7e4f417e42276a6a264b0304dcc69a4c67a85152a12f53ec3)
(k 6 10 0x92cfc9e97a1f42a64a90a94c1192968a992cfe769f14a6089f2253d08992ab67eab13b2ad3e5f81373b4f93b5fc0d4a164c90fe5fc0c9eaa454af67ec3)))))
(br 97
(k 7 12 0x19e4f8cf4dd7a8194f230bd19e81a78a1538a1123350f6815fc5c496065e89f99f2d1094ba2abd8592f33d3b19e4b53b9faa425e5e15a7f2fc9ba5e294a92264a9f9d89125e9f67c0c4deb219f378485f25ccf97af6221931145428c9f648a94194e14715a48791a467ce4c980cd4204295075544867d3d5212234cd42fd4f488bba2a06932d15a5286796433a5e444a551a253e4fccf54c962efb)
(br 132
(br 143
(br 139
(k 6 8 0x60c444f94653c8c4f92ec90bb648bb91a4425a952a42da7d062554ea52622962a1eca39183692aa50a651c8cb69b)
(k 7 11 0x4acbb3245ec4431d4e25c896599254e22ab17a638163155ec453f3b2062958e40d9240cbd4fcbc23d765582a51e4f8526768f569ec3baad8e244a90de54922ad0f60f2954055624576775e839aac488e69f07355a9c2f4e627e768f95855a0a9f15a4f87955b1c3d8b1162ad3a8954b42dc955682c0ca482a6ba9f9baf53723))
(k 7 12 0x43cec568c73e50f2f26a4c53506f21e6b434d8bd1829f1561dc9b5897acf958ad2f57e29c7719e33c4e4ee9f9dcac27e9228717468792c6ba9b2b42b51e26a9f4dd37032564d89b58af647010a9cb53325a2b64b3b4f8819532d2f59e2f4429375245695d60c96065ea7c529114f92d5497acf9789aa5aa925a95b1c4bd2e67af616fb))
(k 7 12 0x2763260b1f17a9185e935a4afe2f0113f8584f94f491162029f2fcf73f8bbec979211254fcee3e14d92a2b177d8acc8481c8c13a799a8cfa18c1024a44695eb3e73178088fa470506991c0495a6a91a7248d5229a81102176812773548e926980c5e629b19281892cee2213e4acec27e7653b262e15220c9549e72083678c79fce4a949e4b17277150bf348aaa053544856a6a9f6489b13f2d54c45f6a5))))
(br 136
(br 137
(br 97
(k 7 11 0x2c4a77c952204a92f5226485f1064da5c4d9fcf62f4811565e9648911740952a756cfc53853be4ce3e43694d48aa436aacbd298c90409b47f918ab4494c675688927a5689dc5d125f51a7c2c4a1458a94184fe76a913f534f68b0812a4f7170de389172733f3daf5220fa434a3aaf1744a8d3e14d8ba2c51922bd17aa9051a694d8ba245ea955abf)
(br 100
(k 7 9 0x47a7c23d6681a2e26721147174f851a7c85a3e1a892668485588b52a7e2e11eab1719da2e9f86ab44b93f27ea7276424569f57a8f858f948d0e2e47d21ca71722ccf93ea3d5628a84a1c539661c57a9103f2f4ab9f89dab4ab15a47af6427c9f53f3d)
(br 94
(br 79
(k 7 10 0x10910e478f63e52114690bed333ea12a909ca42972cd46479194245fa5c84d1cf69107d294918b842946284913dc5e32244478f6a1848458973eab4a32128f12e1f55a7b54cb41c5520915fce4f92a6660f6a97d8bf2b43da6e2f0d)
(k 7 11 0x25a9b2fd2307d4251e5fc2c28d365fc5c91d1c109164fe7b8b9178c847c2e7a02cc348cd36722a459aa9ec2a4b34fcf70b5fa4432d0e2a50947aec25c4bac48f8fe294aaa9a915f9ee2e0fe3eac5095582a4a5245093dafc84a3e16ad))
(k 7 11 0xfbaa8f66595a90cb4438de1bd5a224ad4f87b0753da457f0d0bb929178684b94e4d9bc8b9fc3dafd6222f0d2473d13f47aed5622f4911758c641f6424852353a1299cf41130b998a5d15338bc345f8a3a3c4ed1e67438368a186955361459dc354a26c2674d42946ab0bf9dd55473ec953ef9))))
(br 125
(br 97
(br 151
(k 6 8 0xa725c5294e1fd5a8122e43a1212d48a5e76a915a4b93b4251222ead52a7c4b87117d3ebd10310e9eaa4bd4893ecf)
(k 7 11 0x9f518a38685497a9127c5eab67f2d27f210568f7459684fd164a172912b49f4843d95a5bd3f259dc0c3d8fe29cbd2b45699c86a6a90a8d3e2a49f1254b5527b67cdc5fca34f8810f6a5044ced469f11252ab57e55c3fa444f993451065384fa24a992ab42fd22569ee7e20c92a7c19a92a4562549ed9f17))
(k 7 13 0xc70a34495a9f2fc63ae49ac2429c9786b344d97e25c97a1d7208183194a7ba9cde5a9f2a71f13d4d52f2f84af4518a51124355a9f9d89ea7d034d612c9136418970ea34a5e9b3057240c54cd427d334bd533d2061635540cf72d13e9989b97827e5f493daf61214abf22e9b2cd9acf))
(br 143
(k 7 11 0x849ed5511252612ad24e6694984a7c495532b64e5c94911ebb2b59a0ad59d244dc5e12ab0e28b8bf548136a94654b33266ab9389b282ab45d7211e658911233bb189159d24a4847d253e5dc545d9673d84af42ac2b62e4f8adc354147ced4a1163e94eab277175c82ad673d45e12c9)
(br 134
(br 97
(k 6 10 0x43cbc9f33c4e4bb2b67e17e5e6782f4fe43cbc97a7ccf9ba6c27df203f36a45399f946102a9324a556a9c22546266cf142529ec0c6694492252a8e72224284913dcfc44a955abf)
(br 102
(k 6 9 0x2e44655a4cc59c5c2b616a79cac417e811c497aed4a45d6216653ccd174fbe44cd7e2c73322e6e28717136598a15fcce72cf)
(br 147
(k 7 12 0x1170bf216a70911227b5fc5e7256ac44790e3797e0f6bf8baf426d4e29c8f2955aab0f99294e17a53dac8f998b329c45d66bd4888326cb30838ba4abf1f2a752a7c2147b23e6645c8b52851d0c204be1ee6e4797226cb30de41afd4b339cb3c599962cc37916a52e51e8b88727ca52b54ec9)
(k 6 8 0x24a9ba3c8ba6e9b083998b388a838ba4abf1366592f55864a9e161165d937438b9173259e23c9b15664b2e76b9))))
(k 7 11 0x15b2f063cbd5aab1f211ef96797a0a940cb317e5986d1f5369f17e245674767c964e40c6596353cd44d54a588a714eb14fbe47c89159858cdc4d52548a3cc14fb3d9a3e4569172f65e244a3678ad4bc2457a9f33e6e9b1527c866be53e518a2a04a556a9c40d1726ebd969033e456c5c2b5024dd22bda29033e4cf45cbd93afd8719)))))
(br 101
(br 133
(k 7 10 0x334898cd19a812125c9be56f9091122cd539354fc638c72452b86cbd0e4650d23309334435f29c8639527ca9e9b1337ac421df625a3ea1c206727ca3e2651d7223c9791f3584af423d724fc9f89ccfcdea7212868b396837c34f92cc7c8fabd9ca3e26c9)
(br 124
(k 7 11 0x324b1139899254265628f253350910995c365e15997c2456657135e85ccbc51c4d928713b92a2610d3783e90d1f5726f9286f53e133b06f5c90d6685907f8692c1d61a6f84cbe561732b09ecec4b9134d378b94247d47c4d92ab)
(k 7 10 0x95a5e871014acb34557284af44350ec90b918ea3c96664344dc04c9938848b9424df4f19a49541426768f95863ab42a497306132b0c15c88166c365e11225c893ed84b91664692ecd2828498e92cec66a124255a25cb964cbe3eab)))
(br 96
(br 103
(k 7 11 0x19af90b97ca843356210735529f3030a55f8b128c50e2e45e769b2950642c4ed366688bced4abf4f8508f99da6c7c89f26d62cd09d9bdf2b910650816d3e8f20e06a595c3426e1219a4dc5d6282c045881073986a321073b92c5d4afb)
(br 124
(br 79
(k 7 12 0x28a2848599c344ee4a8c917030a3e5645d255fcee1aa509dcad1a4bd1722f2b02fda2a59b8abcd4a595cee1b0921282a2e4ed1726a346772b86816356616a70b6d10a795c5eae8529a8bc0e32cd27a868a3cf414aa18b881296770d9c9173448b829936815389b28ecd68a1503a688717e690a723d0e349372304dc5c5f9a33b5093b81a964b13)
(k 7 11 0x9b21a95a3c86a4abf08d11b1792826d0e26e2f3927629e2e832762fe2ebb86a8410631e731792c0c6691717f3b19a9dcae1a29d0389ac44ed365da3227a33a3c47aee2629c4d9bcab94626aa14ecce7f17210e6d339093354f2f0a1868abc8e260fb2542484a1a619da3e56ab))
(k 7 10 0x22b132060834fc0d9b190be528972324ee729f66c34808809fc9f21a8f172809de56102a781854ae4a0a6acd1364254f2f0b90d29b918a952c963e0a55fce45299b2b0d266c045299b030a952a122129f66c7d6305)))
(br 86
(br 130
(k 7 13 0x1039cc34b485990d3ba0691206a59cc9c0ef395261a247498fb340b33cc8e930923e09f29e070d0f61ec8b97c7d4ac914e206a75299a3360240c892c64a192a5335091360f29b9194b258faac8f84dcbc4894a80ce64e1bc9f2465265f1f84af486a066897a4f892ab264a46770a548e4b035383da4489295012668b87727ca92967681c957ec3)
(br 100
(k 6 10 0x4fb451742c05ec4d3f2d91a2e1ce5f0902fc25158f89f2f4d1899032f6162268fa5c235a245a9c8f8a38989d9fe1a97a7e2ea51134fa5e44e4643440c2fa153f133ee2ec3)
(br 133
(k 7 10 0x20650a7c44e5a1bc59b34c3142a58689ba7c3361aa713efb97849e732d0c796c4c44cde6194b0d17e4f9864b50366c669ab113e8c84797ea58680fb23294be9f12e05740a44f6bf12240a3e26232a54244fbee5ebd)
(k 7 11 0x12310313102fb29c5654d45afc1fc9f8997e27df6508fb4652581a94a29236190d07b9cc4d224654a14a1ee7e09b2ca927f91c4c3d8a1c4d361fd86245662731352c34405365290161a5f15ac8bf2929b2728ca948ca024057e7db0c244a506f4894b2d9c8378f6918cc4e9abd))))
(br 81
(br 146
(k 7 10 0x22a91ac43f8fb4f93b5fa941661533b8ba6d6212b8bcb54acf18626284ccd2324e84cae5a14f61a6c5c8775886952cac4494a286adcd4a534afe7609f52ced232ae3f0515648d862e467c24c3186558a69f53f134292f2ac4d536cf0755fb0d4223c9b17227d4b2b0448fa9f6184fc354abf11e1d4a55f84e9f4449a24257e694fc4e76f9)
(br 156
(br 130
(k 6 9 0x45e6224464ae4c306945a964f2d25e85a2e61869244488f238a9459ae64ebd11730d3629423d4ab99597f3b033d2348af64e16691af5720ee33d7a9b2fd8701)
(br 124
(k 6 9 0x13e61956508c35ec4c214bd4ee562df3b89837c5d2f06f8baf44ee561bd6b8bb3d36112bf45c2857f13618bf0bf3c92b3887168af54b0d)
(br 133
(k 7 11 0x2fe1a2fc9ba1acf19e6996a946189f7d82953efb44e5a0df1312eb925aa530e1ab127a13e3ba6267cee1a0a73464e61c34598c3345174fc4e5ac914a048a951e33d662957f0926ec38c8d1324b917ea514ac38684890964a3c48d6f2f91742438b447d59a7c245660f69152afe26bd)
(k 7 11 0x2f4b3848b396c0468827e5627da32d89b243ed6209f899f72d52846c046184197f3b52c359e14f8f86f47c2ce56344839da7e272d13e2e4c33b92b4ee6247d662cd9f0d6484acb39ac651f1665fa5617eb309f59b46122fd87012562957e13f2b598bf30c52a6d9f0d2d61fc59a7c48afe9a244b9324489ecb309f958bf9da943453f2396c4d7b17))))
(br 94
(k 6 11 0x9f3249b21285937190c98aa1a0df0d5c8a533d1510f0d09f2452ad121ac98488b8deb9105269055c8b9378592459f094dcac4253b8281bd2348c15371f12b4b85297d3e2e4c913e64a962efb)
(k 7 9 0x4250d256a71274ed3efb11714a9f7db0c588b1256a586b3c2e4ab212a58fc1417252cae1a1724d93f0d4290d02ec36132b50be48484ed168f29c5ca124251f2b8690d7d8d143422d093460a13e838ba9455ae63ec9))))
(k 7 10 0x13122434aa509334b5a8e2ce46b90ea2a656a510352837a4652cb4669730382b3c9d94748c1757f3b848a906954943471522a543238993b4249d9bc1b44daae8d1f627235584d6769f0a99dc242772b37a8eb9679232ad0312b55895c34ea4188693abf4fced4af9))))))))
(br 104
(br 130
(br 143
(br 121
(br 102
(k 6 8 0x992342e4a9b2d2ead05da3cad9ac98b2d32b71162d880b053613260d1417ec6911825b5da7c2fe4a1a4e2a5)
(k 7 11 0x4baf45f88d6081ecfecb5684ca549eafc2b3315155ac14f97a9b17e648a726e4e2dcbd17a9b06d4aa4abf9da946496e27a1ac91a2a5c5389328a6f4bb2451516b756853d14a2cc44593165add1a28c9b27aa08cb0b748c8a649ae8a24e6b2c25698642975e9214c4448eb4521a690a72dc89a2a354ab9))
(br 91
(k 7 11 0xbb2f4a1a7665ab44967615a469933117a56c8cb384a44b194b4ed3e52c9906b2ce97094ed5aa51969d89db2d5a0cb4ed7b01a081ad7ac91963593b45ab65e1174bd233589765ab4459969dc051ab913b569012ee8214ebb0b3a1a4b01468b1a77254f85b14e8b0b1a7cbe16d4ebb13256b2e5ecd)
(k 7 10 0xb9212136975cc5c2347b2ce13230951369ea7e1227d4a27d9ac10b95698215ab98ab2c4888aa4d235c89117c22b3b49ae55a58c5ca3d4a2e484c8c0b2b1c255a7b19a8487f24572934d82eec7094ec2659a12a9eb06129b4fcbc528935c8ad1460f74f5689517d3b4785b24c8b53a9453946264ad23d3b49ae65e12f4bab4b3056c553197ae596c9)))
(br 149
(br 94
(k 7 12 0x11e6f08713ba79bc9f4d93b21266c8d0b47b0409551c544393e56cf612668970b1a769351c55721825253d56c24b90595ca1c66a129f19a8488a9fc8f5ca4d372f21227693a8d722e60225f212028f1f2909fc808f9424c29f4d8973e430a957ef3085a3c8a9f4ad2ce1266897a4cf92cc4ed5349a163246f0be9397c5572cb)
(br 100
(k 6 9 0x2ecb910d5c83ea1ab979a942cd1e4b897a5d2617d3e27ce614e47c2c23d0a8189723e772f27d4a11e65c2c4794e4b8cb2b8cb3782fa5c4b91f3b49cbd72ad)
(br 82
(k 7 10 0x8792a3c4351ea32ccbf11e40c4397e4fd5d9a5153b86b04819525390b43494a1a9b2624c60686a9d8210d42a9c21d361468914663a426147cec21b2f538c74854547c0d722772117744c341269696e1af907d908612253111230cee1a9f29a20c5f9689f0b68f10d44a0c17cc62d895259fc1b6da4a972939dc2d7ef3)
(k 5 9 0x264bf2cccd059a361208553d5d9ac113d2344bab57266810949ab536c12fc49b353ef3))))
(br 146
(br 97
(k 7 11 0x6f0f352849cc53b276a5569fc56894ab4f340d4b4f18252856cfd2f4d97615b2306b16e5e09696d1abb91cc481c9eb63cc999e69b25a42d2c3cd4b03a7a9c4c9333cd03286868a3aa8891fd0379ced4abf)
(k 7 11 0x5fa6c4695ab933415b314d85dbcd232fcb38499a9f14e27d7e599f23e48714e59a345988d27ce6ad8485d2fc5390159a3406b4697d4ead1f229ef3404b3468978fe9756b2d722e4910f6659662e4a2ad14e40ccb59a345397e65a659ab714e5f9362e5090bf1fd664fbe47c98e5fbce5a12758d6e9114e59ab449d4f4bd4e4d97ef38185ba2c5bc0c4f9e69b086a0c28e1a917c93e27d0379afe76a5))
(br 128
(k 6 12 0x6f4d91ebd2dccb0bd4d996f319623c93b2d7a25a45c9c4851746ccc96c8c5fcec2364ecb5b92728614e8d9ec8de6b90f35e91714e59c8d6ecd22e49d17a78cd26648e86ad5397ec3)
(k 7 10 0x10332d6eb930c2cd72bd0c95c8a761ab45b8ad3265e1724bd4e4ed1f432fde6a50a719298d0d5a42d432cc9dafd6e26c50e8a98a4c2fd4a5ccecbd60c5c5e881a94bd27cc95b8a527d822e42954ec314e29d72b70a553b255a15ab73259727)))))
(br 94
(br 121
(br 134
(br 82
(k 7 12 0x23e9795b2f87c97d2f9b8c3117a7c644be6f0917745cbe979a49bbe4fe0e23e5099b9853e215729b1378484de1275276d2275461ac2a90a75275728f2321fc613492b7c9392334d9b88f1f48f94d95a1572bf)
(k 7 12 0x32d37137170ad9254d9a84d99649196ada285f32c9b42a5c21536c10cb0bf26d3f4595be426b392152e27c42a6d820859ba7c95a75f2cd29e1fc9f9b84da5cf95fb0c11e7521536518ad11f2a32b5182fa4e662dc93a2a152eb9))
(k 7 10 0x13e0e2a52e57f1725a9ac2c3e44f97ea596a8a13f232944fb066b090cd96c7c30d09a689b30df22127f0fe1fc8f38871a89ac5fa4e9d5284d97e65885196c19e84f94a8f13e9b32ceb099ac642469130ccd29a23e47099689148cc10bf5187d2468f4fc245fb0e6b01))
(br 124
(br 134
(k 6 12 0x611ad228498689a140fe714e8c2a509f3262a4dcbc2153e26d2b379374992b13647a7d4ac111729f3349d6649d7e89adc25c5094664a1e568596e4251522aa126e5ecb)
(k 7 12 0x12d25b0b0cb96c2428d4a10e84ac69da8d7228d3629421c6f12b2fa2c258221d0b1432f04ab250e0faa349ae5971516e245964bcc313e5196e97c9e2a0955f88559adc2ce8ac1216cb66c643f8a2acd3e6582fa7c950d65dd156e21ca31fc9f2dc28e165bb2e2b13))
(br 133
(br 101
(k 6 8 0x932dcb321216f139f844cfe8559cb43a8b942c34146c112b3f91eb384850c64c10feb366cd4264fa284ad28e120849fd26ad3257315)
(br 96
(k 5 7 0x2dc5196e7f21a9f3ec8a87f10a9f8487f27417e6a9f66acc8687527a27ceb2b07d51c56128f)
(k 7 10 0x14ab310d1f4a589909295669f23c899139185f8fb1310e2f9199ac2442ae5660d623cbf96cac4f97f1313e44cfe479195fc354aa309ace69e42459a9acd5f85cafe1a2942fc24cd15ab97d85997e14a5f9fcb452c3414a7f5683facd3e16652a457f4d89adc8491522ab914a09549a8e2b09958669ec4353547894ced094fa95f72f)))
(br 139
(br 96
(k 5 7 0xbb27c754a42cc9b30e0335166293098f89793e9b958a5252c37dc547d82ce6b0980852ce6270d)
(br 91
(k 6 10 0x334454feb906b056a34b9a79fe96b30b98688acee02bf0b39482b4c27b1acbb96835acc1d4f6359774d86c4c4be1a334a59a9662443a8d6a5202cd24297a5ab9a684b94f43926a1ae62afb)
(k 7 10 0x4ac455371f172fb10d4d85361a7b27e2644d1f2265fc36761365cd352313eb30be378fe5f8b32fd3ea5958a517315037c56569b0952e52e2449f3254afb97a8c8f8a327c5989da8c7b529fe2647c5cbee5e272a6c4c5362624d7264a5c44d3eb322644d3e136b90c39cc4cfea58691f1ec424f6619fc95cbe2aad)))
(k 5 7 0xb706b8fcbd7315097a3e5617d158fc24438ad4f86b4556f13)))))
(br 102
(br 124
(k 7 12 0x27b094f828a8559a7e26059a153e52d5d038c829d0a9f0614f88745d2623c5164e839da961ac132c0359c65b175f97218212660cad7ea586bcc2869596813f5785a9c4facd0a5342ab294f5225dd0e0614e9125421522255769965891272a524c5990b53a14cb8681fe8e832448695759a7c5dc0c17f2948b2e26b7)
(br 121
(k 7 13 0x11f187170adc7ccb01dec7698f996c186aec8fadc47d7647d0942d7e2fd8615b1f5bca48f9725ba340b74a9971f948b717e5bca64a85a64137298f85fca64a25abf85842e6abf08b34a060fe9b6189dda4614ac61c0d7f2584830d133909b6198226e7f5fc2426ebf34d661aa5)
(k 7 12 0x32c4c66a5f996990948d2b32fe5aa509f26495272a596c4c4c87f5288ca966afb089049117aba250b3952c34295821253fa955a2943fd0c2b54a4ca6c46932bb538bb0774f94ec11024cab45393e1ad32b714e4e44dab4fe26d3ea58989f13224b3b52add7e265351822256e09b969fd5aa57d81fd2f52ab444cfb4c8bf43486c4c3fbed4ab70a742a1a21aa79ab0616c3)))
(br 134
(br 124
(br 82
(br 121
(k 6 9 0xc313b5ca3c8b9821273b5ca6c30e5a97a2e45d2d85a9c28a8553a76425454ed832b24a969314b61628a183579a85daca4c30982a195818672a3174c149676bf)
(k 7 10 0x8704ea7d7f3b0c32fe7297895cbc85acd0e2e44facc9cafe2e25664ae4224931a64abf9da8c44892c5d0645d3e0fe8522e22f0b50a2672b72564bc871422fd2717097947173f9260da935fced0624c30a844bd3624d064ac388d230a56934789d5fced3ec1))
(k 5 7 0x14679afcc1183133246493e27d8217ea105d5fcb5e6c3))
(br 100
(k 7 9 0x18f2f9da94b722a08f9dcbd4aad0ad5cb2c5c859cb51f4ed4a5b84693e619dc12e75a2a2a0fefb47ca752a4d5b17196618971cc468eab930d5a25cc3034ae6768f25e9690b2572f81a9c22e8a9dc7d4af3)
(br 121
(br 82
(br 172
(k 7 10 0x1372a4a710b53a3eb705f308725482f984d24b53713f2b848834de76bf00bb033f93f374d86920c81a43375f90353b0c26e5e9590b4bd261a4bf2161865e184d32b9d9210bf23c8785cad2f8189d9a4a2cbe3eb9)
(k 7 11 0x26cbf09b97c6429cbf5ccac6089b23d2f4dca2cad724ac8caaf314257e930875ca562dc16e5e484d2b947890b0c23d2b53c5d97ae536224a91a4b9485255fcec4d92f538a929d8e5b87f29d8648422587252172b5fc0c29d1f5b92b4dc4ecfe4253b4993b4ea0c84a9d1f609194ec3d830cad3f095f842c652d4ed8735))
(k 2 2 0x26a8d))
(k 7 11 0xa68a6c9d3baa9032845c94124a1489a9a9a9342ae5142a0689142819d672a5135468272b796a9c9cafc518a156a6c3f93e0b93fab49f4d8a35fcec10b2f5356e27d8220c3fae55a28672fb5289aa344f96e13e28cb7aabec56a9e5e13e53b0410a7f8b903449033aadcada76a39ca9616c3))))
(br 138
(k 7 11 0x65ae43ee765544edf689a7e5a2269dd355aa51822145fa4d3250cfb1f70b1254bd323eceb2956892afc2ddf64bc3ee9ab785a0c50896addf69f0a78ca2645df6286fb94ab54ac3186126992151f32d7229ab90995cc7d4a45cc313e618fb8bd3424c8f528a58fcbd5ac918628cc95c9133252b2572f27611f3b4e845d3b3f93b51a0c479669f96c954af9)
(k 6 8 0xb906b89936992964d8b72962729091a644fc2481b0e5230c61ca449a5a11ec730e0625ea125f0394c254af3))))))
(br 101
(br 106
(br 137
(br 133
(k 7 10 0x17f2b07d1b6433f06f23c2626f5393d47cfd22a90b71228ea841f4fead9f83fab62abd1312251e133312457e264a114e559f44c4da44a445b956ad9fb1c3e8668fb3d4a8cd32466a547d988bd1f41f4a79ea4542f9)
(k 7 10 0x4fd8eb127e8a9f2bd1033d90307fa3b1d1218f314541dc8fa38a964cfe3a2b41e49d14e91569b463952898883eb25f2ab0ad45a2a2b5155e854a260615a89638a118e275228927a31ca99299aad8882862a51d5f98c850314215a509ee72254ad6493d54cfe3a1528912227b2966a5411b2548a85f2b7))
(br 102
(k 6 9 0x42c80856aacb79288ec0427ead5bc94f623ef342c8fadd1303088a5d421292867e2852f1d80af4f9)
(br 132
(k 7 11 0x4b98e24eb7818ab1495e8b763c563ead0639f5322ecc92dd2a47d524ec498df2f0915bb1d5b311f2539e65d895a7697a3e7d5582dcf344c0c4ed2f126f33eb1d6223c63cbc4ad12ab18ef31f224512b7548535561bde65356f030369132f558979bde62456ec756c94a696e798b71624cd5af36391d29e9dd343ccfa4cc557b01)
(br 142
(k 7 11 0x13115263c444c98e31d53150569bde6132914bc0c06f56942974557a2dd0b6385095a43ade06fb12b0a19fc455212e9faac4fcf615a99284a94bbcc48856cfd52b781c948182fb1d424cd2b11653cfb3f5882847da7cfc23d2e1867f335e90312250b1ca791f9f92ebd948bf0ad9f8c798bcc47d8eab22a5588b13f5e9ec989b5e69b27e5d847ced7a874c87d40d9301)
(k 6 9 0x928f38fc0c52456ca57b0b0ad157030b756aa64b111567993b15b2f22af39288aaf4ab17af38085498e2b45da029913aa990c142b65e15aa979c56629b)))))
(br 94
(br 132
(br 121
(k 7 9 0x1334ad2709b284fe4751e93c544794d11f1d26f35153b289b9acbd2e4bc9b60927135478a111e9b3f8479cd8f2f8ac646084d9344bafc8f466661f28f0957cafe562b4ab09a9b13749b1c4f49b7c8a11729b8aa3c284fe2d32b48a5e5f0d)
(br 133
(k 6 13 0x4542ed1d5097256bec14335438b35b8673f8a7c751526e13d1d6eea6a443aa1cb7a7cd51e4554d5f91509950cd65f19)
(k 7 12 0x4acad1158fa56b910a4d6762156f010c14ac342b67697a268fa6a0b75d9720fe639723ed4d5b1f8ac44305266496e22a9316f1d27ac95c8c922a60a4c25e973caac59972b756c148a823e3b332772b0ca4d8649f495122859e88f25428cb92c4de0be752c52664d165621cac9267f1265910e4daecc98acbe1af9)))
(br 92
(br 124
(k 7 10 0x22a4dcbc23c7f12e6f42cac3a9459594d4444ac9b4996e858eccc9f91ea78aec754f25e932dc1be9ef34589117e4551ef34cc648a9115863a0fe7d14f8ea566f55813315a3cacc9858a7a7f1d1928eccd6f13)
(br 138
(k 7 10 0x14f3791f1329efb4bc958a09bcab2dd2f8fc14ae84cced924bd3b5691f4edf71129e17e5bd85194c93f2328f0754791d49afdf70b0a7c664e53d0d97847a643251f4f958479f49922c9708b9d93da0c842222dd5b3b458b7a793d2fc9ba09b63ef3)
(br 89
(k 6 8 0x12ab72667d83fc763f110a7cacfe8f91f5bc142225bc34999327dcb522444b78e8a7a5c8f1fd930b)
(br 75
(k 7 12 0x13b2324bd4d49d16670d05b9931315afb968c919227e8530ccc56bee1b0b044d1f4c8f3326673da2c4427f118f8b7898937d8fb266f31f711aa855b243eea681916b71bc809f644c8f95a1b4d0d63f86f488799ac93a29014352f0615461a80bce673f42834adc6f4ac74978931be561bcab2dc8ea4e26cad97da666474998ab2de9f2180818656ab24226e66f307d5593b5b84996ead3265e79da63f05)
(k 5 7 0x16f1310efb96c2c1933d1d4b1a2c443ce028f91f21719a28c9226b7446ab1d)))))
(br 102
(k 7 13 0x4756f1317e5b9f70b0bf3ee162667dcd622a10971dcbf4acd21e71f093858c179cacf20b248942609673905924479222a14b89b25d82f39990b475f61572b0935596e2dd2a0deab2dd2224c9b58ccdf30d1418f92b4ce3a4ccb3252c182c042866a25458a2c997c824d0f3f4bcbf1424aa661719)
(br 137
(k 7 11 0x378faab12180a1a56adc9f9562456e27e12e609d4faab0ada69335067eb7a2c4411f474454221a57d4f4a9bc3795f4ae1a8a9f5562844aa1a915bbe44fc9fbec5bd3f8ca665a4fcbf2642b69a2232d9fbed22204aac44c927a5493f9c9931d03aa3cbf40945889f264c343e549a3c54fb0b)
(br 142
(br 67
(k 7 11 0x4debe9f9921f44b9832f23c60966c911e2c4c93e826cbf2f49be6667dc3453c7ccbd1626681add2f0a10da939fa9f0b4c92f7dc644ad321567708f999f73d1664cd1f6111f2b16e5186b23c7d55d3d9301)
(br 77
(k 7 10 0x10d13f88c7c81a324fcc78681bd827cc35272f049be61a3e480a3cfa25f0d4ac88c7cdeab1422655a1f28b8c9274ac3e8df3f4cd1911625cc137aa436847cad1f8a98299808591a44baa4284a94b86f608937ccce1af3)
(k 7 12 0x4442dc7cbcd163e5331923e2acd65985f1d53b07d2563e6f4b8c90ea64a333f152648de308a2c44859fa5c5bacc55875888ab23cde514854bd265bbe6670d0bcab33f23d0a2a49925e6b010bf2dd5a17e8fa5f5340d2e2dd66fb)))
(k 6 10 0x10d2b4868c121cab80c149988ac051ef32324d6024fd3517e17f353ea9a5993526a9726ab3535f70d8581852e5987d9ac362291))))))
(br 102
(br 124
(br 134
(k 7 10 0xf399a561665ec11331272b3cd0a24d2a23ceab926653a44798a7489332328744d2ab70852567d0b2a1cf310f2f99995262bf330651f5e606588bcebe7f06540a0a4148122d0f2f4d8afccd0b4ac26cea82cbd4eb1)
(k 6 10 0x2163a6f5c92aab05fcf52a2141235f9e97e9598829d7e958eadc29cb385a5e06521522a729e54d2f10ebb4754e9510a25e47aec89c752a995b8b926423d2f428ea912d69986f2de9e97a555719))
(br 121
(k 7 10 0x42c588989127f1128f4c84ccc44aa256e505091625bc760223cad10ebb0dabf13f36aac27e7f88ac42551247c4c9633f36ade4b0301bd115ccfcda20ab94b8959dc3ea128160840cc43490245a5d6e26645a4b111fc998b9929b484b05630d)
(k 7 11 0x264daad304205830d23eb306d97a3e86853c7d6627e7f056d54fe4d5f61359fa1c555459fa6a7f8cacc244ee24c8715aa73698221caf90e7f59c3616b127e348fb4089d2b4488754955a6d25e221625ca2e0a2b4435259f9b4264959f8a786c2c4484ca244cab663058185cc942c54e12e9151e4a6524aad29e4644c522a79fc2c99a024cd27868ad8fc1566b7)))
(br 100
(br 86
(k 6 9 0x4ac8e91597c34859e642c9310aab8ea0a7d0b78e91f7991f8281e4de25e57051f695c752a12eab2de0624cab09d9fd2a1e66d45adc41495998f384a5e1ab9)
(br 130
(k 5 6 0x14e5893b0d424435164cc25de64bd1d5bc7d2ab9)
(k 7 13 0x10125411f889e68b90ae45596e2acb742e260c199a1c3d90e21d6e658e8f34557222c45a1cab097aecab9889d4b84e9627d1628760cec1be26559314fe765c90eb710e9593311dafade264cc1d556589bc55a3c7f9d85894e872e4b093b2ae7a0ff3b21c5391eab95c265ef911e1d4b13785596e8f16e3a9626f488fb2726f5cc2c9e84bcee564f4559632b84bcd2b0d)))
(br 92
(br 130
(k 7 11 0x45c848fc0cc73e447c4acacc78a85f9f449a3449c35f259ac42567c9bc59d1e9e256972a43792e46be65e2ce0249c6092f2f8684ba54b38faac4691627458a252a4be066393359879d3d2f4748ea35f213a2cd1b2180897a2cbf08b4bab61a2548b1170d08b4b8ad98c0cc72ce3eb7)
(br 124
(k 5 7 0x12b92aac9793b5f8fe5593379a4c233337992f8ea26b7)
(k 7 11 0x4543a8758694d13b459520be3fced8f3f928a931e2aad15a1528198ead8e91d2b45f95afb86831d5b1507dd362a4a8ab4555b0d58c2c535622c4a940cc78892b48413f92a652e24b3f1171f5bc0c4596ec78e8a911a2cb2525e5b95a8b5888ea3cad255332116222d32c78a84e8ad3aadc4ec444788fab56e8d07e116b7568ac97f2b47d2f8aac61af3)))
(k 7 11 0x2129325e8715a21e1b0b0f98692b0de43c3406f4ac764a1bca786cbd3621c8f9671d24aad84c14869f24244be1a80a6c498c743536ad82aac12ab18691512b133038fc1447d3f15a468f94aac63b0d4d84753b5f8f997c3463a1a31c535270d58ab612f3))))))
(br 125
(br 106
(br 86
(br 139
(br 82
(k 6 9 0x6f16e7f2523c85b44888a9d929f04ed13254c48ac71034c9114c5922271113f92c7c4596e52c5fd0d3f92c0e526d2720fe8fa648fa26628105bc0e524a444da64a25264c7e6295)
(k 7 14 0x2de4b0312266cb42731d16f254a60655525968994b5295e9ec4886f6692d0ff256189b0de9109992b349691192b0cda044a532d4457e9118e9b0fec31364457ecd3dcfc5e85b9b4952a480af52266a5c5ea2227701276a293b3fc95871513e4b58631cf617e66c7cde1867717e63a868e112cd0a950a456e47d9331))
(br 129
(k 7 10 0x2649716e224a54f8b736d364b0909124aa517a36d361230c11e6d5b93b5553ea589ca41c537a2836a953d948891875b4fe5a2132f30c4f8972a45b98689b48c39fcee4b11089b24c74f8cd2448f5b89f0bf48a4c4a4da5497ab74b895d3497a643f8c33b2c43692a11f3b29b2f92ca54b1d)
(k 7 12 0x21624622c321214a958e8a525e5e12952c7422aa59db253e23c6f14abf85cac4d8a15296e45450c4d8647c4d89552cec94a844ed4ab725a1fe76c38e844e5227f134dc44c9676a51134ed4ab727ec38887d0f688942910954c93b88942a50fec385b1c85a52252c388884d4c42e5288cfcf621680c749ba03094b8a992688909859f480a6c4fb0e2abd)))
(br 80
(br 142
(br 99
(k 6 9 0x1a48110e26adc23d0e618a92fc5427d86c1132949154a662a51862f4a53389bab84446926a1c88af4a547841a4451e7aa7a1d6ecf)
(k 7 12 0x27ab7132bf27a4892f27ccf61aa42559e22a52a7ccf5f84994a9f60cac678a52044be6267aa5862958227c5ad3e19e914a9744ccd44fa94815f8a28fea52442fe4a4a6629509d98a0451922a95bc5c126915f84a952915b8c313ebf52821e7ab708b25676bf152c36793d12a5b60c0c888918195316ca38a8b727d822067b2548892981a459e30467d5e02bd))
(br 128
(k 5 7 0xbd2dc6196f1317e2456e2045f99f3561861cd57a102bf4959b17)
(br 136
(k 6 10 0x5f84fafcb74494a27d8313206638a931d062fc5497acf48889129a2a2abd22a7d13f17acf9494597cf4468fb254fb0c4f57acd)
(k 7 11 0x4f9865b90352c4c5257a14b3f89852afe5627f3d4ac63ce6530b1359886199a8133c14b475f82952b395bcc65a31cc107d4f89f1ed22bf17e2fc9d9ab0c13b3133d2227cbf61adc304b72fd2a23e22d9e67638b1171aea25294fa943383dafd22cd92c5c44d7a30d8e296562946196f252d6495862532552c5d3f15))))
(br 95
(br 128
(k 6 9 0x16b4f489d349d2f48f8cf27e566389992297454cf5e8c32dc5bb042c4b79db3e071d29a102998e93a10a45946995e9030cf4cc745196e9d0cf8eaf5221b48126281a7440af58629c22e7253add9b17)
(br 74
(k 7 13 0x9f9da630928e5296f13024e772b848162a592a7c52adc2c64a95b3e071d0bd4891319ecd96860c4c6093b55d9f1d16ecd25220696c4d3bbc86113489b1830963395a48eca4892d96923b2938a964a474b712948976224b6a516ecd1464f82da456e9d98c5c94a924b49da5b31526730b)
(k 7 12 0xc30b781c4ccd09aa663a13252c2d8e5248aa64489764fa262f31044c466a2942747d2254a9f30c5289f44adc2c4448daa59db3e0608952ced8e1fc6d13ea50368b767a7692912645283047b89d256216181cd5327d18616e8b1dc6d48976305034fa262f25)))
(k 7 12 0x60c24475830b2128ea5e11197aec52adc8a897a2622c39aa7c1830997898aecc18596e1099aa228961aa48ea224f53185894a5a8ea224b5114fcdc88cfd86c705297623e895b8a51f583134744c912589822256ecd1123b844a7e22c39282550247e6a12b1f52aecc108952a6ac30a51f4cd8fb244752a25a66a1466c7d12b7988c9334c31822256e850c1898c12dcc98e8b766c7e0317))))
(br 94
(br 136
(br 92
(k 7 12 0x1452955b0d0b114a1233b679d6aa10a58a5ca556cb44ed374bcb728eaa4bc97d4d034296621c711b45b91e5fa746397e42d1e23e47a2d6e7552840eab3b08586ccc22c912148f26eab2f08f90cdd9f1d1378e9924b53b4dc9dc7d5b15)
(br 86
(k 6 10 0x25e9b26e8ac248ea764cd2f4ece225e9721649a3c64a7e6ea5052a2a49cdd3e14a715fb0c5b9865d87d26cea25c36a42185469f0a94fa6c45cf65ba444fb0eaa192754a54b13)
(k 7 10 0x44c67c7452b2433d2247e3a42c9f89c641c59a12242d2e529d62644c999c63a1869f44c2966689c761abf13d84a261d5350c344e32a5488c326e8aa8e456930944d3e4f44d59ecd1154f838a6c7767b0c8598652c4d7642467cd42a7099bc549b8cf54c348fa26528bf23c8fa5e5f9ac663aa1)))
(br 151
(br 92
(k 6 9 0x2c6aa975689116ead85cb44890b5694d3245bab54b0d0ad3794d264ad2152610f452154d5b82fa8c4c95a9723c35add4b1d08ca963a4650d053b090d45c35d4c8698e9e1d4878cc756ecf)
(k 7 11 0xc14ac4acada12b72652e6090d52c2c4d63227a4ae8ac186b3cad92a5b9322dd4a12aa510eb767886cdc8c9d48c96e95295831d12a424c32128ca9616192a530c5a52b17868b709b4fb049704aa6d3e5ba963aad))
(br 96
(k 6 11 0xad187018a8cd49e1b1719a5083e94a8f56c2c4f96e0a63b8854da7c9d8a585a3d5a2549b2dc186770a595a7a5666e5f49936cf10d14b2b858a567a3eaf1d)
(k 7 13 0x12e529bc465214a54abf095529861bc49a4e90afd731510d0cd5fcd417f275cc5466972cf8b9174744899f1923a8bc0433449d4b1d3888ba4602bf07b27c1ad7e4651f0b52ab41a48d93a5a23c96a44455164851ead8583595a5292e29442a8c2162e972fd3c53cad9da3c9089322ea622c938bafc8b879554a523e765545fc3666cf8eae69ab7))))
(br 102
(br 103
(br 136
(k 6 9 0x10313a52c349291d14abb868bf186bb81a84928752161a050d16c32f4b44e8bb58c9606b91620f7472053a2c4812ba40a8e7b509334dd2511e38c654ab3)
(k 7 10 0x1830d0b99284ca4ca5325823044990ab914a60a861a12aa512ab705fa664a29582a113b4a847cee4a23c932de5eb9818b759c745c8bb0dabf2e424d769592823a934aa94b903ba4e3aa11029b6088e9929522c2563a25448c95322554abf2c64d5311393f9232da7acd6f17))
(br 100
(k 6 9 0x112b70a6c0c8ba256e12b1d21a0ef1d4ac5d821830d88a9c12f5396f1d8189347424c75a294b11868989dc98adc294958e898c0c97c7d11a2a9e2ead2068583fb0412b4f3fade2e2dca52b622b3)
(br 97
(k 7 9 0x1112fc2265a2fc899fe6280ab42955a182b12962e0eead2863a15b3f15a5fa06230d098ab69a978589b456adc5dcd4a5928bf17eb70fe264da4248152ab453b063a14a9113297aec97a84bf0993688152ab62303)
(k 7 10 0x2b40fea5569830d25a6086321e22b3232474b9272102bf96cc49a8b396c662e0b31733ba793b5fce414a7553cbe1a2fcb924aad17e5c88f13b36a32a556c0c609725f83ca955b0d11786a3223d1f5c91756ace22b7))))
(br 100
(br 86
(br 142
(k 7 9 0x2069f276c7093a289f429f440d6e4462ab920640d0a16f0331cf624c277174fa158245cc709f9bc462ac314e4a9661fd1f23d8e14d86a3e20e06494f8515398bc7c97c0c28933114589523c47b1c49897d5490d85621446147a7e76a5)
(k 6 9 0x1d44bd865c93927c8f52cec2e4a549c5c4f81bcb7a29b572113456191718e75116479174fc4c4598e4f91f3b52c44534a529ab947e2e047b1e76a52424ed8eb918e90b0e2315))
(k 6 11 0x2cc9094f47e2e1464ac5d03978c788ae429b175c89093ab988c54254a7a96760935292ab997848813b3945b3c85a5e895ca556e0fa95206a56091d30cb90b344a96230d))
(br 96
(br 103
(k 7 11 0xa945c1b4e30311e45c4b91f0354895a3c9b63ae48c93b9291922f254f89f2561b6ba8f26d8ea122e119a797e107292fc5cc7508abcacaba731908fabafe069504a8959da96560496529550a944752ab98b84fa3aa163c54588b92dc26d72958e8b91731d888a108524d7250c5c2ed731112f127338ca56254c74d942266a927c955fc754b0d)
(k 7 10 0x2b51504fafcad52c342763a142818b918e4aa862f1d22e4e67623b1913ebf88c354ab70c720663a320db0307f4db1d7227c4fb1d431d5291d11d978fe4fc444d9118c826e3ac75c8c727d42a5868a6c34529298a8932c44a53ea592c5c089a2cbe1a1fcc711252a7e4b111170da40c0e5e0a740c5cfe44451cec519429dc5c978539d481b4c0d3e0814d9fc8ba764466e9f63c755ac3))
(br 103
(br 136
(k 5 8 0x5f9d5150752161b1d22e2ee42112672324da0cbb868b311659c344ce324d91ec740e3aa5)
(k 7 12 0x9911ea5020e7620e5aa58badc40453d2ab112fa78830a118f2da788b9dc5e72a55bc3425526126256772b277035281b4958b8bf819212066d1369597a95320935fcec8c9632f12f4cc9c90b4f0691d57f3b86a742fe2e484b306399b1c53cfe41c5d4231c35916418693189717969170ca8b31e76464bf81a956f1d))
(br 97
(k 6 9 0x16ebf5284b93626e62a597c745287f56c442dd4a16ea58e8ad4fc5da3aa545622a92164563a1153fcfe222b43f95b1707f56c445193626cb73fc754ac7)
(k 7 11 0x12f0d26452a8c638a6a151112a93868c78aab4a4a424855a17e2869f210974555a10a50d3cbf52c5e3a29aa51621167552ce4a689da9a5b52ab42552e5993b5288515a9da969b1d86859c751513b8ba4227689ce61a0fec740c8fa5f1911ebf8ea9481952638aa91f3b29b13869174352e20644c92cee422bf1311f3b86a2c4ed1ec75289dc8423e76c78aab622b7))))))))
(br 128
(br 106
(br 95
(br 97
(k 6 9 0xda24d3a133315688b50c8426299274ad9d84ea3a4c59a8150c5c2253a5688ea5c22e3acf50c0c28d152c899a8cd623acf45542bd)
(br 102
(k 6 10 0x79a3a9311d849053ce3e475429f1575ac60c753e12560ced6e2859e1272515b0979c0c4f91d50af45097a2853e1133da8450a7e8e23e9f2f4de23e9f262ad0f667a85022068b0b28fced6f17)
(br 77
(k 7 9 0x9906d4c84cc75422657a9f09d2f4962f4a13d8812f45e9bd47170b5a2c90a65095e823e771d2842663a84af6562633b28450af62ecf2560df1d8f895c248f9431d4f851c7ca18b86f2650981867a6447c257af3)
(k 7 12 0x9f0a78ea541174b4ee2e45e3eb12f494a7611240cade613b40cc62ead056c8467af60a142ad051b3c7b1aeaabd8b91714d8bab467a9abd848b71424c69b1789823c26677314f84ccc5e64c5266d2124ca2e3cc79a4e562f4d611f81a2ef35da5c849326384ccee422653554c4ccfd7a12a89cecbd2851f8b9ec45d422860645c9911f095eb3e3a91))))
(br 83
(br 143
(k 6 10 0x5693a488d2bb1e6918774ad922469b3cc93608ad2ed6e48c5b85dd5d931766a543695a3e8bb488b73244a5828b931476472b668919e6bb246798378a2958e92366b05369f09b18e2e4ac9b91956c7)
(k 7 11 0x256f31023066a534c329695b35931724e304bb8486f2acafaae9f89860a7d872324622e871bc84a264d99a9f6096e14d4f647134758e8524248c4dc758e4fc6499a474cd60a7e569312389895b063a45d9a27d86a1))
(br 143
(k 7 11 0x2f45b88f91b1c06d5763a9f649172732323b095e847a2723639f44088f4a8f345cee10981a2e955b91d5e8b72ad8e911e68b84a5599f90991c74475593fa13155e9170f63b9472363a6c4f92381864a5c4aadc4da7e2ecd)
(br 137
(k 7 11 0x5b9870316ebd18f3118e3251e08f4caf4c94f8a15b8bd40d871d21231d8627c61b1d420fec3045a3cde1f53e1fd869929b095ec8c0c74597c77a68772f52335848c6f204c9a69dc42539a6af4fa4246f2ecc99893f4754317)
(k 7 11 0x9724cbe2927721303212bd3784c4ee50b353f2b17a2f4265e655c0e3a324c710247522bd2528e8a3c74a6cde4703848932769f40d9a8f12140c8ea2a84af45ea7e7631d0361853e3a536130323a8aa12bd79861c849f0de66987030c350b1c27d436192711e27e6f1d4c88f4ad4384af64650c17c989fd02286bd37d3e2e9b)))))
(br 121
(br 102
(br 95
(k 6 10 0xad40c5c6089f3c9722dc488b74a89350a7cd22564dc5d092dc81b0d031d02253f1f4ae1b051098ea3e4ae2ebd)
(k 7 11 0x47c27c8f47e8a8111f3c895a3f29425031d061a261b05040a6cfe51c959258fc5c4feb30d3b90d1093ea1b2b0f245e531f4fac425e56116b722e978f91ec90cf8e99226c474c94ac7e2e47cb733c8fc14085ac9de7e67ac42b65606d4bab63ec98694516f2519eb1324a791e5b99f1d8184d8da8f06f4d92b4790513342c763e9712b4db3d7ab9))
(br 94
(br 95
(k 6 9 0x12e9fc5c23e76990912a4de1b4566571533d329b13b1332b8a895a4c4990a9923e24c8f959be3ab915b4ec9acad2e23a16c9b9acad9e0379031d47cae2b0913b4b84da5e668ba2ac3)
(k 7 10 0x5663e53c9947c744f89bc740e699326571547c24c31598a899829156184991e4baa42564623c7f4862a998e88f25491a2e95c56129b0979f99e4545060a4ee2a2568b2ae3a414a08acab67f1d35a5e3e23e26685accfc50e7e4fe3e6f1154c88aa0a86cad0acf4d8cf2424e5219192b4859f0524e5063e29a8d95c549f86f19e93958cf24e6e16e9726723257158fc751eb9))
(br 86
(k 7 12 0x4fc744761ab111f4353e2129f4689f435629b23a8aa0ac313b40c9fc7c9d9598fc549d88ac7eb216e850ee93a6c35622dc4797e5bcec95895a557e930be478935fc0c2066d2553222c479b495558538be8b2a49549835a548b5bc7e3a48c2664286cec86a56932b21265bab32145845933454a9531f82ae48a88fc849da3f1508f9d89781825cee3693f45d163f0d5c881a9d86c9)
(k 7 11 0xa3085212958ec3423a994a92b26cc347d4f0508f3065661b2445d461333b47e422dd1d12e8aac4c919e5b84ad26cf17eb78e825d7eb758992958692321b2b21a5f85f2fccf95a4c4351e29e9b27e771928f958a91214ca557f3b11a27e8b868b75484bc749948c5fa4cc908922e1ab74ac7e0ab9))))
(br 130
(br 92
(k 7 13 0x4849531cb3089a3a4648d6625a49cac55d525998f2367a3c2c4c34596611e8faad2a2772b45cb348d7aa323e47e4622c95648a1c8d7a27e8b2549081de2f4d8692ab108fa1af52622447a3e8b11e8fa54ac917a7af55653ca72fd86ad15259854cacc7137176790d31d86c112621a639673314e215672396822d1f435e92311748d17438f845c45a7f0d4864b1f21a9091d21ab14a9525eafe76b7)
(br 102
(k 7 9 0xb31122261a2249da1a912f57e0f31f2fc8fa2566b709d2253e24cabb244ce3e95a7d4e2dc1fe72bd59b044e666928ab2dc5596f25598619126d2862ce72810b7408772cd63492ae30e86c98b89ca7c9324aab112c31165988b2ce6622676b713e0b18ba4cc3a1b261aad)
(k 6 12 0x22e86ad0911f59e5ba3a33c6796e9130d7e48d170ab3ece45b88ba6cb323cbf9ca451d17ec356af49596624e9348c4355b3b27611b238faaccf2668eaf53650d0d29d86c1)))
(br 94
(br 139
(k 7 11 0x9710acf16b899724aacc6792b094a16570959cd448e2611d9ac65662268b02e63b554d69a8aced7eb72722169a44cb38e88491f26d73438aab48ea2a6191d8984992b1d4553626c5bc7c039a5657358489b28e64a6b2b8e89566a7c4553584a2644d2b8e9fd66c1)
(k 6 8 0x1194248aa123059a4f57209f8ac2423eb78aae55a45422d6e669352de12b367c8c27e9723d725f842c8d3344d661f4c304ab34b7848cd99acd831d))
(br 100
(k 7 10 0x22eb91724a847d2a12b8b96e958ea9d830d22e12b235388ba54855984ad2b1d09f2571d4ac5c428a74a895918852562eb360b342cc9596863ae4c38a895d5c24d6224d8743292256932273b47e8b0d17261c562e2769f24c8ba148ba7623e6f12b4f91f49c5d9a950ca8a859a04a942d363aad)
(k 6 10 0x5bc545bc74c105fac529929438a881c94638a14353ec18eab424aad306062c4b703bac4813f93ead2fe2ecd06093b5bc75720935096640c8696624e06695cc748192a4757ec108523a9559add9acf))))))
(br 95
(br 134
(br 94
(br 121
(br 92
(k 7 11 0x4cc1f63f3b0d61dc7d2666b4b91e4cd1749c2c7c88552884a94504f9a7a766f4786b1cc3e92c3e612a54b909145a6c5ca089d28b4d8b9cc12aa29ce2e849595054d3eddc678de84ced272b067ccd1730cea33c529840eb3352b0d0a9b)
(k 7 12 0x24e12851057ca7e2c4fa911862766a1f43d9854aa109b8b89f2859a25c9ac5c26c8567820485b3a7e9b4bccd874904dd349733cf9334a53e8ad2c467a15351f25349a30a96123e4cf13628a5385a5c2b5024889724542a561cdc7c93f33c1e4fa4645cceb398ba948bbe63a5249f94a67ce48bbe59a184b28c2a5257150509fca0984b195be61295))
(br 136
(k 7 12 0x67a1647d559dae4554b74893f1326e898cf2c8a533d731d27233c9f0b759a448595a4dd3ea593885a445088f1ecf29f668a533d721ec58a7c5693ea5898244a58599f3707d2a54b1314ab98eccc2945b8f62dcf91ee9291938b71ed9a244ad5c85ba44a2a7c58ab45153e164a1555221e4a9569ee2717152488915c90b276a1a6ecf3e45ca9546162166271d0a589a44f64dd132955ac3)
(br 91
(k 6 11 0x167173e4244a52e62ead08bc4d5a3e485ab422c5f1ad0b1d5cd345092209f8b9f2cd4269212e59c74f9276a514b4ee2e22e16cd4252a27424516f909145c2e260d645c5c9dc1445c2d7339)
(k 7 11 0x44c61c1444cb9a6913254b952895a7d6717089a4449ae489b0d2e245660755cb0d4b0b1362554a28586cf0912944893652a541436b3a94b138b83aa8586f90c3828952b2a6c4c4b8a54986b4cc58cae9ab92262e4a6c4d2e25458c4d6613e618f713186b952ce62e1133d926912e4c32265c8c261a9616ad))))
(br 102
(br 121
(k 7 10 0x1729291199a7488902a1025e6a8150b0c4081a63a7ca553ab727242867ce52a2568fa2582274751a63a1a492a260a1769713350b3c26e66c1889174adf29f0d27c917448c3113094187ca3b09067c4502244a12253ec39b8509129f928892d2608c12063b090c18bbe52aa5)
(k 7 13 0x22ea513bab89acec55e2e934a8186133b12b1752b045287b50840c7450d13054455ac31721a4b98e88f2948e90b11e5acf73324a9bced3e5da8426cea42ae62223a205769d222a120a7c90b4ed3388a7c475118ca12a560b3c8ba6689847cb5ccd0344973053e5114586094a45cad59c44939398bbe69609d44973051822767256c445692a1a49544d3a8489d5cc767617289cec5299e19e8b3ac4616b7))
(br 96
(br 82
(br 121
(k 7 12 0x2728cc0d350cf419724ed3a4e5631d3e418e18cc78c9527d8e89cc7e7609d8ea227d5cccc9891d4a8318e69726c8323a7ca4d731710aa291f137331f3370a112e325c9f32b8e893284536570398a9c9a96513e9b99a6e475359588a8c258cae7709)
(k 7 10 0x22222739444f70b2761733b8293985adc5ba1628b2b49c1ed76a10bb89a4f118b8959f449c2441976142614fc944993a1943da55762553e50c88d5ca341c5e76f912a4750b1724acacce0d32b2730b1038ea22212819d903446167d41826e6698a76614253e1429d99c8bd0c9583f8bd5d76cf))
(k 6 9 0x9b0c2409364ebe449850656957990b09549bccfa12b1712b050934abcd36b107ca5572b7126549022dd721260fe937cae52acf))
(br 82
(k 7 11 0x7592a164751167a3c49a2261a8c85986ad1f2445392b416d2b1d9d9114e616b7222085ac861cfd3b24b318ec0cda2671110b4ecfa6921261c0d5228c8586f9da3c518964ace6424a29f46f9da4d8e16285c142c4fb1d13b92be52af3)
(k 7 10 0x8b4ed4d49a16ad04aa5cba10a973e6221f295214a6a2a4aab526f30f9445464ed031f31179845d16b11262a48b44c140ba7722e9b1156b0c8e93b7c87508b3aa3a85888429bc92a665d24299c4499a4c588de474f949a55e6cf1059c90b0db3b0d233cea8b8e8a7c2c54cede6222a92161d63a8887582a2d5a42c212839dbcc4b93125de642d9f1d0b1a184bc74b19da17051e692be52ab7)))))
(br 137
(br 106
(br 133
(k 7 11 0x222f91f23e59a3e8b11626f17ab71f692952222dc2f5227b9f83dd25112f4fa1ec992f45e9f463a951ead14e099206767d5187b204990f645d024c9dd5a31c28d8e22e894acb4855284ea54855bcc47c8c30f93e9227ba38953e54a5b8948c790a9463b042467af9b58b7224123318b9ecc112a63a94618a31ecfaf99c848af42467a93be622a1)
(br 139
(br 152
(k 6 9 0xa6a2429b3b51a869d15a4e8569ed126f044ced460debb4e95a1ed434725a23a69215364b47b5d83e4fa9d226761ed42a506108b34a7440a2676b7)
(k 7 11 0x2dc810f65bcb4528f94a852947471f23ab0d121169d2944e88b6693b40cda8914a4e8b766a56862543d96e8914ac18f87b0f651a24c13e46384cde52a4f89d27df2a53ec944c9432de9214958a4492a6484a522f4fb4d3d91f4b448c443ea074d44903089819f43dc7d4aad05bcb45bc951d0cd4f8cd568ad2f523113d82da7c9b0614f9ed4a49494c75821f41ed3e4ec95f2a1))
(br 97
(k 6 8 0x1f44a51145ab445a841f51645542bd1122247d56929136a550c0c2949d13a13f3b529f64a4ee6228e751169f13a1d43e9ee7a0f73d5ea4542f9)
(k 7 12 0xcd1f4a4a144495a3ec443e52a3e4fabd0992d9164543ec843ebe4f6a122a989312624ad03929854a494276727d09640a663a255254c45e9f43e8a394a7d92a85f206152912ad1124f54999a842c49d185215298240d122744e9f5f32588cec426065e8a1142bd142f93d911113032f48899a5ebe516b7))))
(br 94
(br 136
(k 6 10 0x948eb4514a4f84f83e9d43aa84f71730eaa42c8b9ecb307b8b987552523a8c2a556cb4458b13d8a5286761ec5ca2d6e0fa5c89952c848caab3f858a51f22c4f7551f252a85871d)
(k 7 9 0xfab32945991952c5c619f2167198bc74186284f6a50f62b962b307b529671d8b83e9ec1ed22b311e3da9616ad059a2c50861569ee5a2b445c6445ae63a2445c89ca452a8b7c88b08b3f8c2b309145848acd5a0ea8f5cd3616b7))
(k 7 10 0x2dc28d0b0a988946c3216b78e845d6e12950c5df31d60a942230b5b91d444a923b031171761ab4989175988b40c2928156ace2210252ab422d0ab709f5095b1108b5b8b78ea2303618525029529452c4488addf2cd)))
(br 102
(k 7 11 0x24b0324a18292c0e3acf1824756e2b4b76194b5ec5c2cc9fc0d6e1674f5357b0b10b4f8a55987b40c495424e94ab31322952550a7d9e494ad40c295429f619474749f13e754d44c91d38a957b1121612baba4c33cb74a94b036089126e994d4a39378ea9622f9)
(br 94
(br 121
(k 7 11 0xd642d1e4dd3c6794a1371f135679f25454b2b4c81f4becf06b1f69e2fa949b9989723e53e56a5145126950e24ca9656f98bc741f5624292a26e1735195c754a134950a69f6173d9a93513585cae2b0925a9a92d4d62e04d8f6a19ab3c2f8e25ca966619e7cd145694227cfa8ea94294cf50cd66ec3)
(k 7 11 0xa1a571707d256125c87d4254a26ecf295870b0a516652c762e24d092e4c31658ea9616ad1f22949a92b094742966b8eae62e2734f0710e26b4ca9414b39a7c249694f9cae616b716e67a2e85819eb9588eb4529517938aa93e2b650cfd5b452524ea9450cd58640d0b0be5c85f52937332161f4a1998a19389a9f49a94aa19bb0e3b11))
(k 7 13 0x798c324cb73cdf2b91257c9e6207250c37c98f1122e81a16b711f8b853e2f31818852843e93298c0d1f95bce3a42c8fbcc5b8a14443682546d41caeaf0367835a16c74ad170bb989354e63e33cb95a4c795c0de63cc2ec7b26d2b50c5df31d60a941118eac6162c44ad0323e95c5e3aa51622c62a4ac266620daa524e57038eae5e622e8ea228b2a586ad)))))
(br 92
(br 134
(br 121
(br 143
(br 83
(k 5 8 0x11d2dc5ba2a8d15a5ba2ab10add151556b248e85f46464cac9b2564dc744e93964d3d16a5)
(br 91
(k 5 9 0x1569d9bc4145691e559b51524a9ca969e454a506d58ab48922a5295a44a3e768b)
(k 7 11 0x414498c31d2228d2224ee824ae2ebd1162ecab4562eb1117b193f45676c9036a2d6215a2b4da4ea2d4a830de8b8bd23256a94e6324a52ec8b99a4764aabb19ac5283691d9993f8b916a530846af422cd21849d8e91aa537a6c8e93f8891113a6f04d9be83155e85195a8acec415122b62b4f648a7d6426d1622c9b2ae9f2f0fa0da9b3795922abb9a5173b1561b4c24fcde274ab45c754a8f)))
(br 149
(br 103
(k 6 10 0x17a508a7af416e9f03159544da45ced4a8f10e19222c6d52a0e76970a1266aba74be23c4e9dd0e0de2da3c459de769310912a612e895378504c29d2a437a55260de9510a8b528429857a9b)
(br 71
(k 7 10 0x24e3a2260b0324a848b8d3c8590ba7d642d3259f86d514c7a7c76061844e8f930c947cc24378695186f63d3e76a50fa2b4a58487513a2734f529a516c928252d518480d6f937c54978de154853a86f4ea969ebd)
(k 7 13 0x14a9b282368831de7697093206c909d3e8b18493b45a952e24c43a95363243698ea50ad648b4ab21b69e4f52c0d4f2f0ad12e53a16b225d7a29d3f49856a5ca329d920a140d169b13b40d0e1219d8b1a2c951728b0997a5cc718e4752f81a9d4a5f19229c85528184d27ca6c53ceec99d84ea6d7a6f)))
(br 83
(k 6 8 0x1374326e8f1921bc99adca54289ca6e99a954223aa581d3c37845ab52640d9224c63a8426e8631cbda4a6da7c0d4b2f)
(br 77
(k 7 11 0xc34dc2966f2f0a597897a966e1865d206a5a7a1c235864bd7a2142750a97a2c97b0d4a45c22d4b2f0b7a95169fcdc254818f942a2d4b4f4397c888f94ec8bc454a4857a4eca5a79bc378a790953e5e6f5e8611525e9bc9da2d4a8f27e295162f4234ee243435e9bc7c8c21866e930349bd524588f0ea8b2157aa50c39bc4666cf)
(k 6 10 0x29430e173f097589266488ca5d4b2f1921869d8892652b3c33d219d86b22e660c737926bd3244954f424d64ed16a5978934444b88b67af490b2415b97a3b093587d8582b4899799f3b45a966e8f)))))
(br 91
(br 86
(k 7 11 0x2760eb2f45c1414a8b25f038294d266978288ea6d2ae4f5b8893f4bd4f85a9c0a535d2cab4ee2e1ac8baac93a3a1ad17a18972965e8b28692cee0a22c55845a0e773f0289b5271123694a4751f3b45d6e231f17a40c35af63a2942bd3447af6162c44590b479d42c50a8908599a4a8ba5c4588f638831ac8f36a962313)
(br 142
(k 7 10 0x428eaa70379aca7afa7f1312e5998282c7c156a514a755385e9563a94b3345e3f192662ae2645c2f94eb38588b9874b2ac256730b5087f23e760ea8b1ac428451c4692742993672b35e89cb2422cab979254be969dc163f4f)
(br 100
(k 6 8 0x4144e90b45d2a6922a82c7c8989d4791559af419f113a89d8292b3d0539d445c159a40d1f1138591f8bce52a89)
(k 7 11 0x2f50b4442c50b59c144cd6649626f90b182885d3d137c858c159a1258ba5f4b42c9791592cec25ef942d0a4ee228911730e2285c654a83112588a72cd1f5297a14aa70b1295665ed3c58850d3d4a5ec4e16266618c38c912851d445d339389da2661a2d12a588849d4f44a9c2c64e4b4bda7ace0b39))))
(br 136
(br 103
(k 6 9 0x22d0a9d29445986274a51394598685a1a6c295064ce3ab325e8e8de14597a4f431933b4584d89b3a9133b929052947547452b26668f)
(br 97
(k 6 10 0x2325684d94e4187f48a142354ead298bb22e48a141f97a8282fa9c7f8bab6873f1825282f55a5f0bd52cdd3618f4356d4f2f)
(br 85
(k 6 10 0x4cd2702c55a8b93cbc99a4eb310a528972955a0853bc74ad3f814e3a48a14ad9f84d9d4892b43a94a56c2d1f131535388b478c9224518894bd1e8b464146afaa6773e94e29c8f45ab6b71f)
(k 7 9 0x1132f0874dc74bb1162cca785859936a55191f24c53c2d5ab111e14a6f4d95a23c9b97828cfe47c4c48ace1644cb30ea48a6c44d2ead8baf44e94a31c8b14b3b14b0b478970a589a2c5287753c2c1552e52a4d5ac9))))
(br 96
(k 7 10 0x11d126256938eb3c568934685d83789b8bd5e56936786f40c9361c14474bb19f2b3784dc7497aec5143fcec4a93b5767cad26f90a914e1fd0525e4ecff1d4db1d8620c8e9072b09791f3b2af2b8ea6d9e45d3b4bc8c93b4bd371d2ec5148bd46ae07f37a6c274de830c28f9dcadf2a5)
(br 86
(br 133
(k 6 11 0x20ac314f0ab9de9f2b0ef1337ac4bd112638498de89538a34b86f1d51ec90fe538bd47a94618c92f51e24c37926b118ea50ab81b254f2f)
(k 7 11 0x9da9411e8b52aac3690325e89af41d4851fd2f4db1d4ac304db1d4a2569da8cc32ac959152963e936489326c4dcbc3f81c6b27f4da941ae864e52f536562866f29536156a28ff4d89a5d7b17192286975e88f8c953cbc4489fc7c8fcacbb4b89b2d31f29d4b174983265e8f2a697a9c9f88d0deb1a7837ac64a23ea7af65e97097985364786153a955618ea50a563933113433b92f81a9d8705))
(br 81
(k 7 10 0x92a5c47be44bdf2b130c24e168b88f26e0a11f0b59823e561bd369710995936f997af49d93b7c98642c8c8f92f45eb0d371d1458294555df2454755ecae5e17a9b1364ac379869b5ec5c4bd1718ec34d8a7ceca7c5c5ecbe570508f3a9070b9ca945e898967170df0b4a91d1121fd1f95c5c95a9f0b5288fa2c1568f458a7a7643a3d8ea511e4992b37a542132b47af65ec9)
(k 6 9 0x6f24c892cc22ceaa513624e564752b9d93b24c95a9556f912f5d840e9f414be562ec379095054d4ed272b7c89b40c819272b12b4983a8c32b52cee3acf)))))))
(br 94
(br 136
(k 7 10 0xc908fa2e853252e07d3aaad1e11e755bd145b95515a5bcfcde244aa94aad3f8c9234554ea6495b0b47cb41668b5b8296f26b27f55378992b4a315a59adc6189b15542b0ca65bcfcfe8f9033e4a510b2ad16576467c87d15a8b529d51f1d)
(k 7 11 0x294de3fc5d0b24247e2f1d0a525e2e8589747c8f8eab43592d15b154251e0ad35cb62e2726b22a599fc568ad8aa3e16325f23e51709722eaa296733f25a1fc6f2d685a2eaa296734f22f1f0fe8facc5593227b3f10a3ad3d3945a3e3ab7))
(br 102
(k 6 10 0xb30b3428de23c4750a47c4556f922e40cf92cc8f88b248e92d8585251b3d4945399622119494db1111d64a54b38b84798259c4606464abcf48bc75031174f465a2c45f2b7)
(br 86
(k 6 10 0x1631742c63852a2ca924660b1d1a18f1f5883f98e1ad6f3f61c44aa823d8e6f45c8188f4aaad92295172a40daa53fc0c0ea52d55313fb1d861d52104c94b114793b8fb1c98a3f1723e47c0d6f1d)
(k 7 12 0x1218eadc54b0cc90de47946609926196ef9090ade1608323e77257c8429bc339fd1f0fe63b0c31c9f987191f91f33c442221aeaeab3f87f61b043e4fe8fa8c26e4a1329b8889d8eb2513711919254455664a3c8ba7645d428f8b31ac35cfc50d3d1f32850a5b4f18ead9162cc75558952a52d446173f8cade3aa5)))))
(br 103
(k 6 10 0x2dd1114a45d6e0f33388c748b96f091095b844a9622c908ba662f617391631d1174ab256e42d2549d3722e5d9934323a1423ea6e7b23d3e64cce22cd)
(br 91
(k 7 12 0x464f94ac750923a29e8fc75134889f0959ca964e448d2cbe8fc75138b92744c4a8d617c6b56c5e12bd12a5e8589124750b53a2e952f52223a8ba542c62ead84b24818955e92744df24cd1f0afa264a53c9e0a47ca719222c64a9cca4955b5f8885693e8529ebd15a8faac9f8ad89a3ea7d2e2e29d2722f1303f917395ed3e16cd)
(br 133
(k 7 10 0x44ca523a5287d204c929626bd07f27d62226911133f89f30a957a294cd64ab42ad4a0c93ecdc5291f2711632456a944895a853ec4d7a122bd3248e992569fc328fa1f4a74295a9f66c4411928cfa5f222a15e88baf4445622ecad5e9927d8982845da557a58a1c58992a7111588955e9927f2ae2f4abc4e2e3251153a7d9ac1)
(br 139
(k 7 10 0xa4ac4f908fa44ad558912ecad58842c4d3f11081444ab22295a7df2c108ea56c14391112a4db0489a44296121ee26ad3f88494a89cac294c258ab489884cae6ac1052ab627114faf45e92a528952f44f8fea59583e92abd0aba7d124ab35821fc55852c7cbd95a7d5ac9)
(k 6 8 0x47e12c11466094f051335e8bd29e4e2b47d29d9b11182334c182893a5632626c17c95f334478a74fc9c32527336a71f19a5e95a64c4e22ab)))))))))))))
(br 125
(br 103
(br 102
(br 139
(br 126
(br 92
(k 6 9 0x264e6a71924693610a9b4c8b71928558a2c2354e2c442a3536b30bb46849c0469232998ea5426e2fc49a6eab1d4290103dadc93aac752a2fc9b2566abd)
(k 7 10 0x17a29275126894aa948c892a6b6344864c949aa250d3b8b116252b0444add161d48d1221a50b3aa944c8698092f4e6331d2724e6928cb552aa711a1aab132536324711032bd7664a254a4642050b0148881244355030111a6aa252ab30a748842a9c4e5194b82ed64814dc04915888cd1c3f9224648933ce54ac5))
(br 106
(k 7 12 0x11d3f922b707f4aa942c67244858c64893688948891113197c89114ac1048ce431a26c6b74aa9c9283fa76321359299c4e858e6b2552aed1219cbb06744d146d11d429fd2a26c2c689378791fd6e11f398ce428ff3940a5602b30a7ab8c31570853d903451259da9e7f9caccce07f9cc9416d164a8ff198e83dafcbd4889b08b2f4c3348b34683baccbf3dd1c9c8bfa2a0602a1)
(br 91
(br 92
(k 6 9 0x489ec932629692d4d5254489d264972457f630b34488b2f4b317a4ca56321fc1235545a657f3b11d4e48e8ea6b4aabc514953487f42848a748b25d7a2027b2555f4f)
(k 7 9 0x869dc48a8a890244494ace4ee2947c98d136312244892a453a07148c644ecd21fd22895294f1932513a14c9a192851226944a33394aacc25632868a54344cc944c8992c8a794fabc64ea958e852913190e2428a51d4699ca543892a44899b1c95222f602bf))
(br 96
(k 7 10 0x7540449a94b90a523a80af52e4e5010ef1d498bd22c7f17a775da8444492a65422045d8ea498fe9552afc5884aae4a58e8508e2a517a7ca3a95223255d9922e4b1324bd80a6c13264c95453b91d264752949291fa2b252a0b1266ae77075294ce8b2d8528ea80993452868d88ca4e5e43473abc74daa7)
(br 76
(k 7 10 0x1b632a72725d852af63a8ca842568eabca7aecbf9891d0af85cd6329523aa28bd14f8c9365b6228b9a9212449aa366d2f6aa23a930b23a97633cd4c909b90c6d2ab90bb5f8c93b84daec444c9298854dae448976bf458bf2568eabc1cc7f57936bb3252b25)
(k 6 10 0x4ac5cc74c90958ea4b011362cd4e5b0c92e63a6d033acd2a47602911722e4c59c8b9314bf488c517339058b14a12e4ff2b1724e58a92a4424c9b5cb250b11))))))
(br 124
(br 98
(k 6 8 0x1094344645461b2b5c83aa5c20d2e8558c444d820e233721a8c87520e22975884ce8f1946c26d272b53b0446d114d911588aba232b46d5ef3)
(br 92
(br 136
(k 6 9 0x13f4dc8e92b86a1423b6125e9ba6d0a10aa70da45a6ceb450269b5322fd19488bf1631911f2b3e91d0ba86cac97a6d0a58c8ecbd474dc23d2429e8f1908b4d88f53c34eb35)
(k 7 11 0x26b0b0af9ac644a8955568e40e6b1d2329b89a92b1908586a071d97adc254758c831aaa86a149ba563ac115e4cc499354bd5e1a25c9a96e49cde3af31592deaa9b94fa388f254ac8971b53379a161a053d1eaa750b3478c624c25eae6d24533aaa14aaa563a16e4aa4c53a8e5b93303095ababc1e709449479592f4da166b1b))
(k 7 11 0x13535495040e3a9597adc8d841b5632464356331b4a8649231b13b113566eb310346d1207397c751b4a8aab04618accad82d50af988958ecbc4458621cb130d322256e2554560861a64a2a25ab478c84bd628513a58912274952165eb712b25f1d42893126c94ab061aa7)))
(br 136
(br 89
(k 7 12 0x5d9069d1761ee72a12443eb246a8a64787aa7a47a0c3565749408b98da1c1a6724e52264a9c2744e5aaa1246ae47840a8462a94ce214d514a8f538c92447ace56f1f23a1f5922e4c54889b23c3567a87192489ee362733d1770d07b48b15033710a588b14892b52458c64c55286a8f64acd2f516e3d87b2de771916eb94e8b111b3b8fe46d0e4953933b54464ba292879c9ed4347)
(br 94
(k 6 10 0x6ac7d2f4dc7aa1a52afc5168e23e1073597d1cbb13a20d37a8cadea20c8e9772f0f33786a849692d869221334e89758a145793747d3f4d9d66a214509366513675a29511d40f2979587ba3a75eab9)
(br 129
(k 6 8 0x284b910d509dc48992a713a5298a50887192b75c8c94ad3d21a3253d39a2d4f2f18650827b2f39986a76284d6327312b23335539b57347)
(br 134
(k 7 12 0x284b91724dac4162832ed420b230507396297e8114a58845bcd422147b5ca1c2ed3a4e441a6d6220cbb2b2f3509dc858693065664a9c589425c8a5176a12c458ae52e2e56e286adc747aac2c953883284bf0ea9b4acbb40cbc03fac536f309b5894b2b6292b3cc47aed4216264a9c12ef358976a10479d536324757aae5160f2349929d10a2b33962ac41ed5e0f2f3588b15da84ef37)
(k 5 7 0x1769ca845d96ef53147aaca628f54e8c51653abd67212f2f47c4bcdce6b9)))))
(br 142
(br 89
(k 6 8 0x40d35abbf42c441a8495abb54255fa9aa06b71924d4c98d8b9202c97e9356a832ae5011630d5bcdc4d49513d3dc0e3640d6e232952c43d87b21c6e3fa85ab47)
(br 129
(k 6 10 0x43a942652a8fadc254479271fab84192abb21c77a3a845f82657e87ab887a384e831a74b1328995fcbc4192657c7d6eb90b74398639839c949abf63e2545c8bf4ad942fd723252a730b19ec365ea7)
(br 94
(k 7 9 0x1c49512a48932b714a1e46d4b8993550e4f501b28799196acd4a5a783c8e2f33061aa10256568f0634ce1a858d89323e970979a927377981929b428934ad4c4d92b357e8652fc859fa31d3ca797e8ccd48c97e25426a649da7d4c2fc714ec356eb9)
(k 6 10 0x5bc0480a5e264b904cabd4e47060c654a64d3e56951723054e304a52c5422bc2fca7499a460a943a8d2b70a749b252a2dc1929549b044ac9b4aae45888b52a866f0d))))
(br 133
(br 144
(k 6 9 0x52a6aa129c4b97ab914e950b32555e2e4bf5e8af2f65e18aa512a991664d52a6299e3efd10d52a6a2842552ea55f85ea5d72f317a5388b2f57229cb30fd4196645ae44c8772be7227b357ea563eb7)
(k 7 11 0x12d52992c115ef30a5539764652d5fb543245384ad5d6e254cf357e85092b570812944ad648ccd6ae4e56f1f6aacc609e6142972cdaa7e8b325a9aae56e1065c92b35304254a19ab5497ade32bd0c90a1296b2172979bbce560b12f516b714225d72294c960cae5f0d))
(k 7 11 0x4da9cbb10ebf095a8632bd21292943032425e8406b321159326024c44dcd572bd8d8a1136b9848b1172bd3242e57a58d0455e37351624857a24c9b64845a4cb12f68217ab917aa19acdc5095e08550d656208750cd4117655088762d654a648ac9379aa84339594d52eb95ecbe1af3))))))
(br 106
(br 122
(br 136
(k 7 10 0x176870a7619832f23e244a197afc2fca39e54a102bf4e843d1c21e8f2b13a21e7b3f50acc508a10798ea950e14ec10baa19eb1c21c48afc794e87912f5fa453e232246534725e18e83a5cac4be322b29ea5f33514c73ca7d42bd)
(br 133
(k 6 11 0x55d2f25a9cbb129094cf52f4bcad1d508a15baf409bdae52bd09cc766eb7508c123a9553b1c4a50e21c63a56565d8aca6b5731cbf27a9c830d653d2266a5396e63a563eb3)
(br 142
(k 7 9 0x9996650d1cb711f4ab1c5083cafd1f4bd3b350b331e9629e2ed5d2a2f65f2b09112f5728ec75e812c5f9cc7c4a5394acbd6e31c63a54276833c89dd5d2b475987ea5d572dc5b839a3c258c697abc7d7f03)
(k 7 9 0x12ebf106b728e2fd2e2cd8e0a19c97658d22955bca45f97a2fc5fc0c4896ebd97c2414b3c92abd958bb8f8bd142494a7a5a1c2dd3a5e9fa952fe8e18213b335f9fa9f05b41a562856e27efd28f334faf65f19))))
(br 97
(br 95
(k 7 11 0x28448a9d010e2629022452f12280c5d43031324893a13a5b0fa9150be43388ecd4f98d919444a394f1b9f838a5c244ce1c5254ba84316128c89d88a9e5e0e2408f244a9421479a2922a18ba7c27e97c451945ce280895a7b194d51d23a4bd174fd1443a741e649a4a02970a2c448bc74e280a4542bd)
(br 83
(k 6 8 0xa91653058e54cdc2353d4b51d54cbc9a850cbe222449d7c82dc6c22289abcdc88a373f2128ca3a2451d88cbd5287)
(br 80
(k 7 11 0xbd2564766e8bd141dd7a91041af45ed363220e3ac71119b9474464a26f2dac9254de3a5148aa328ea22c72229122247483a3a024466f595ea1c9ba5623288d168e4de3a1ac5d4893728e2a4799b96c8ea364dc5d88a457a25c9112b88a328e9e48589f88a3aa963cf4464794f89b12d8ba7c972322462292a1c1e53e4b9374950f1d5484fa3a872328ed5c88a3b4523a88a457b2f)
(k 6 10 0x978193ea513628e9bd14919e83899c9b038c4525a2a7c38a5e5e12d9ba4a4b6b24965e6d0679592f4f9e74509e9c62292a450ea9))))
(br 132
(br 98
(k 7 15 0xb324a9aac492a368f89f40e5e26b1b13b43cac13b55d527708754a4e964ed63370bf85c7c29ca9498b181cbcdb5d14e1e5668d09587b9ba5ea943847d3e915f86d12f36cd425ca795aa4abacc2452f030da53c873a9120ca3b8fc7b48b1d632d1221372f29226d2b9ba1d525244dcdc21d3e20d2e4d979525232d20210e851f53e46d2f48cd562bd)
(k 7 12 0xa91f2c131c224da3e92f9a82165a89549011f48912da3bcd8eb106d55e021532517b010f9248abc04da4058e4654a47489549015ed1d0e222a39f455e3a1f68f190aba6c893697a1373713f473ec0562b325e294259f68e4950124b2f9a89f28eaba6a991255268ea55985bc74294da4fcbe0624a997c826c9f58c6423a9ad5d3248c057abf))
(br 142
(br 80
(br 77
(k 5 8 0x13758cd4a90a90f23fcd66eb312e203354466ebd202aca7a8fb1c5f9623c89f0feb331d4b17)
(k 7 12 0x53d3d31cba4f48bd3d2ab711e5b8949e53ebd05bca62e5e8792068bca53ebf22e58881a6a8bafcb14f88b17e7f5998e17f294c41fe525886b2cd8f194aa940cf475f93508cccc7f9aac53e1754f5494f0959ea5eb72fe0626e7926ea7aa4a39fd66233474dc4466e12e8e9f1199a9535bd3d7a46441c0c338a647cac45662808959ecdd8e87))
(br 95
(k 7 10 0x8cac44aa027923e9920240519a3899c7c43d1c2945897633574acac2ae9924a4aa968eb30718c90b4652a16e4fa4602bd14a0974aa96ae5b92597c0c464792a280a666a13240c9594c944c97a2f56f01489190ff251621e47f94a554b17)
(k 7 11 0x2a445d2ac12324655223e88a7e564662eb112a47d1129562c714a8089a89ac045ec6431e0303a3a6488aae81aa50e51c8ba6c81a944d88598903232a5a3b1c529e48d93daba06a94a83e87d8b8a51f68f1920646e7a55c21c73abd1e32950c755e8e4dd170f3574dc0562b3)))
(br 82
(br 152
(k 6 7 0x142b34bc4b4fd8c91f25aa185a2e9525a26b194f8fd42d661fc812549110a48885204892da7e2ebf)
(k 7 11 0x31c8ca544652ac10f34592a4552d495194f98eb10a399e32223254650e113254640db195ba0d620b12262f250a11a46d969fb194aacc4088cd1d664451506d388fa44a2f25112389453e8a3d547d36c653e25b1707f1ce5b194aafc549151fb193c88ca22a94390b2929cc5c338d2369fb194a80da978b8fd2568c9b60659a0cf31398b8fd88836cb4fd8ca7d622221f46d8ca7c4652f030ceb345d7ec5))
(k 6 9 0xbf1e62f6031b12b508bd5f8bf79c545e97e4a8bf2edf24a5358f8a73f4bd97c644d57a0815092a5d2a28a9f49d13e8090148af57f17))))))
(br 98
(br 121
(br 132
(k 7 11 0x29caea1c5fcd45f9632d0875087d2353d53be44f5265faf45894ec70854942a50b2d4350e10d3e50a60a9e7a07f88be488b1cbd2232d27654911639117cc945287f64885acc35633714a2966a4d52d548578499b6bb254f5f226e43ac415ea721df2931725490f3514e9b836d950ea50a52a52657b261a232859926710a2ecdd7b2f)
(br 97
(k 7 9 0x2a438afc2849188ac49aa222e61a274a17c91543496c45528711546d11438a129df25ed1c216161f25152d54a1c5eac62229c2a68a3fa1cac94ab186cdc2a6162a4bd8c9352943f885538b143d661b2f)
(k 7 11 0x19c0e311549591c53708b49cbe1a870b645b1c465227e8774441fa834092b19ab9114550d3f48c8fd86cbd0e1625b1ec58a1a88a0d8e2169521a1f33d85a1c14f0b4ac7c21ca786cbe8aaf12f4ecce15d362555e454a91478c86d5162251e2af92ce4aeb21168da6e6e28485119999fa932be5f0d43897c3497be54e53d25058d3e2a4d4b110f5986a232b16253c658eb9)))
(br 96
(k 7 12 0x4347912daca1619cc79489cc2e32950869fa974191712a1fb1741dac4dd361945741cbd3eb112e3388ba053ebf09542c4ad398ba1b2f5289b4ee2208d8a89386a55f2b92224adf2053cf5f224c9b95aa486a7c96a1aa59789f3e4a55f84bc0d0d12e4dbe49693d4b4da86a7c2247d29672ab88b20c8988b1d630908b4197e6393e13927e5f0d31e22f5)
(br 126
(br 122
(k 7 9 0x31c97c0c33a9cb311f33a9447cf24f88fd1d22bd0bd8ab24529295e8af27ca764c2c4cc948f737438bd5f8a722c9f3244889164af65e4e49f14ab915e2bcf6294ce19d3e891559793e4bcce2cc9f3da464311)
(br 97
(k 6 9 0x81a449f51ca389f1634781ca45e93f0b09709ea06b2a7818a54f827e235514988a33475ecbc8892f0e242a9d0220c429229b2021ad22af27d7a13f4f13ebf091358f26752841a5c4050242a456317)
(br 92
(k 7 11 0x272670599ed2a0f75990a5ebd0972ea8e5284d92e6f51ca59d89b25491091a7a16b2b124224e5e58b24086a152f4fac94a2957a29d930b26ea39034344daf65e25c5557b2f18ea3a1c17a7b48ac67711)
(k 7 13 0x192b310e419194a83c92b175999c8f93747e2227b294dd1f8584fca48cd662e11144a7c5562e86a04bd21a4094f22e9b5eb265e123634e490c040d295808f208780a9f290cf1948af44bd3e0833c9124ac5c8ccbe72a512144844cdc4fcbd0f110ee1e4754b82034f4662e812f52220469112550be912227d4f8bd204299129f2550ab126e1124e9232113eb13b90e244891064dcbcb18bb2676af))))
(br 136
(br 61
(br 122
(k 6 7 0x1339f8bd9ba1c5084faf522bf09f86864cfc4cd3f48a7d7b2f0bd489395084bd5f0d275121d49d2f57321)
(br 132
(k 6 10 0x5897f3526e81cb4638c94bc2fd3e5991b4bd53479a92f81858cdc31cbdf33d1921365fa44e651c9a96328b479ecdd3ebd)
(k 7 11 0x812a49ea24ab2125e9ba1c12e779c9925a5214f881a2e7d2f522154832458eb10892a8a109f2aa249b992a915220d022a52f2f2e92f2731727264cdcd613e1547d3bcdd0f452422cca3b1d0e16636a6c48a5d622bc64a6c4485ec5cc74d92f210914b8a9a3a1e8ab90509dcb9142bd12eb141917163032f522c3)))
(br 122
(k 5 6 0xb3948b995a1c4d53e86afc29cc99a84fce61b2f)
(br 132
(k 6 11 0x4fcad0317e13f4758cd427c1b5532f95859d5d1b2374728e51d3e64cbe6a14eb10e32f8185892babcdc31cbdf33d09baaab19a92f81cb427ac94ae6e186a92c441a7e8e21d2b0879eb265ebd)
(k 7 9 0x7f244c726e2445397a1c2f4c741ac49c93e6490e27cbd17ac997d14a292d46d2bac8439d50d136bd21a22d2b43cee5e25d62b927225614d3f2f4389f17a915f83ba45621025497b2d0fe48cf49ca570dac94713e870bd489174fafc408bf1753e0714faa4b95ecbe8ac3))))
(k 6 9 0x25abd2c4c928e26d9286be45e962949f24342c4da29d1a5eca49a92b86be6b2c30a751c81a34c99e97a324bd435f309)))))
(br 94
(br 92
(br 121
(br 138
(k 6 9 0x256b1257210fd9892a18c732aa6da2afc4ad624ab1c588b3d153b1cd7e5051113288cee4246449afd6f1f232124a7bf4c74a88ca569758849adc618c3428f928ac33e8f639a5d7f47)
(br 134
(k 6 7 0xa2cac9597f210a0ab29595b1c4d95931e5625c9b5892b90cdc5792626e6e10a932ca4ecd4428a2b0c338e73b2ea952f2f)
(k 7 11 0x2fc26e5e5fc6c47d7f1118642e3e2765f192169790b404a64d8399113da5cb75f89dadcaba652f8cc8440485afe6a0bf4de6a5bcc636888a513a6511f12b3780a6c5bafe421219dc7c4a8a6a754b2f8cbf4256bf4b8bf5b89326a52a5e5e31c4852e4592625ce66508f6384aa2d6f4f1169b4ae6f1d)))
(br 126
(br 142
(br 167
(br 91
(k 6 10 0x22e999373593721cc29526a8bd2c1ac7b8bcbc8a861529ea08722cc2a510e99274ca4049d11643906614ac8427516276a625e2ebf)
(k 7 13 0xca429174a92c5f825d06850854b97e9558d1c488654e8b331c9722c4b9bd2a09728a751e3d430a545f959545314050e654c9172fd014c42997f6112e6390f594284c9224aabccf3509b358af26c9d43b2422e2e6389da0d2e14d1b0e283061acb250e0614a90f3b09530a2ccea5))
(br 57
(k 6 10 0x4d412a5fcd6ae9712a58b1c5f88f19d16163039dd1c5652a215355884aa6e42215355fc5ca5a422c4a6454b1126954d893565217acdc274a55f897193174da322075751deb2f)
(br 35
(k 6 9 0x1534ec47b1c464f54a97eb70952fc875ba774704da1696a39439a895484b19dc5c2c49d294a60d3212c43da55362b249c85eb3717e45d362dd178c9215455309da8c0deb2f)
(k 7 9 0x58a6c17d265788b215371711ec70b14866e3d51997a1c274ca4bdeab716e529592b337438b09eb379089b16ef54665e26d6213a97adc43d1c2752645c5d7e31cb71625fc5c3d5194397f471594396226cf590cdc232874999208381a649d5bcbc3765))))
(k 7 10 0x135132b726a16ebf90a442de4253c2de9e5fc7e6b01242c913a215621ea9d9792f2c68e2c44ebd5224847acbd931112a58890a6453e5e9d25456535a788530c42c4676b1aa92f17e97cd5450b1aca552248410635abe9e545372f6482662a4fd3b4ac845f858a345fa14a62a34f1625ccf7594acd60317))
(br 136
(br 122
(k 6 8 0x2748f26e95861caeb28709fa463ebf15b1618e927159b87b8fc8448aa228445a6caf3a9471332b26656e431d16ea3a453b2f)
(br 134
(k 4 4 0x26cc914597c743a90b2b)
(k 7 11 0x3ad1633474ac4286d2453a18e48a15622bc9b18e244c739ceceb5509b4acc99797e2fd214e8bf17e73232909455f9ec5fc2c84cbcea4ac489061334ad065342883244f73b58cd410e9da5a4213a852965e2aa855881d6433747c31a3281cbc8e2c287464b12fc9ac7c58a433723251c974582fea35581cbce71d090c755518e2c3379091c63937909cca64840da3ac86aa9b23a45d1faaafe8b15)))
(br 91
(br 151
(k 7 15 0x4648b87586d3cf526a7a845c2d17a7a454721a7ab24b09ea21ca5274af2c27adec8e0f649c0c05f9b6d290d5531819538ca1c13319a993181961464bf8bcec22f61329ea8cabeca0751844d84a2c99a135317935aa25cecb17a7857952752745fa161b1d)
(k 7 10 0x29e95998c99bc550b2328da069b91b4a91f5849bbd51953e963d47a86580d864247d7f1d0b09963a29b358c8989159ad3d1946d2a4056511da1a76532031922a8d83ad95154069b4f909010973d9264854d45c743da457f17))
(k 7 13 0x85a2e48d5448a56648c98bcd49a992f50aaa1ea66189d5444ea3e6a5147aa2eb28e75523d265548f648439b443984a9a068bd949d52c742aa13a754790b4fa38853261a2122c4bfa7d1c4ab262a45436922858b9550491b49d43a945995e53d2b04998df33726a6492652cbd0e09635ac4aa8c652cbd2e10ea54d852a1c9725747123175fa145450e4b92b9b82cd0e4abe44be9f0310e61cacbfa3a3e3b1b)))))
(br 95
(br 128
(k 5 8 0x9122e2dc4388525523478ec6c4d836a5d8627f3548bcc2149922e53d6e2dd17a3a6a918e986fd)
(br 74
(k 6 10 0x8719c1325290f2f8e922b70b71c448a14998ec6c2dc97528b78ebcc48897a3e9f42dea51c48adc25cb78fa8ef525e2de062449b0e2738bc663afd)
(k 7 12 0x79b0d1d1e652847a44fd3cd86152509d488933352dca58ec642456ef50b78b97c14a98bccfa3f4429864d8972dd4af3868c304961d1cb71224b861c5492f314784a2aa2a1b115089f2444bd2311122b77ad244c479c654a1e6a57e915091529472de7aa127a16ea913e913a8872227ed1c81add1752c663a09fa3a1651e3afd091a392f47c4cdfa4fd23474fc448e845a072f48addea71)))
(br 89
(k 7 11 0xa126a80a329110e4761a51e32a53d44862e3e612434a14042450a4c848a1d6e958ec6c8e94a294588a5a3c763221442abca586841a1c3d91e0e757484ce5bc7c1ec9f338369228343d1deb1114a64852c451710e58c763221d3110e58c76021375dcc519404a7c2c19d5f171352966e8b94f5b8b728a9dc5e331d4a8870812465219cf2122b74ac7deafd)
(br 80
(br 122
(k 7 10 0x2b8ce4bcac8ca429f15725e071d26ea6a1621c954863a2071d2529197adc5296e12f2b2de5e5a497c64998619d65e8a82568f2b4f52f81d663ac127a439370c7418c19bcad8626e873d89fb0c55d072b97897c661a1ec41883a3899d666e872b62663e5666f2112ea39219bcbd3f11)
(br 97
(k 7 11 0x8caec56e33350834de6a52c744852e4d4ee51c8abe44d4f31d47c6c9a93526f159e83ccf44f5223ca3d3e514a586c44424ba18f1d12f0d5292131c08384a5e5e466425d2364f6229094720e32799a8c711e4f52e63d1e2af318e8a851e3a88d15159e9094748ea1aa511186d165ec1)
(br 82
(k 7 11 0x25e4392b1908304dcbe62bb4c9610bb85d3ca3c656e46497c25e73513e43a423051b26231e32f34ac5429e835b92f609590799dc852f79c348a8b7306520caa7adc63b04f210e5b10ec74c822c871e6cb4b12e5b8954fcbe3251521071b2d661b1d)
(k 7 11 0x26b1b3048c919909218abcc5b93e2dd2a11e5950d265271b28e9b93786c444649ecdd2fb288098ca6b1e9e4f5590959e919b2cbe1ab7438f330443a4c478c74ccd5114dc7488937799222ec42d82971e691a7860cdd3626ab709f9ec448a8919bbccf225d1122af358880a3b37086c766e80c6ca484f68a9f9bc450e1378ea1b451225b8b72f841a644f63ab709f3c9228f4389ba642e92ef34dcd65f09))))
(k 6 11 0x2ae950c99ba3e8ebf48ecbc38906133218f8a2a64911328709f4cc866e2bc4a5519593e649744f25c265164ea1e5f11)))))
(br 92
(br 122
(br 136
(k 6 11 0x26f1d112fd0b72a85fa645f9a52e9d14a5387b43852c866e1214ccda7e90aa50539d57e43a765f0d10e4863e21e8eb314310d8e90d3ad650e214890ce47475aca1c8ec854ac7)
(br 142
(br 151
(k 6 10 0x1fd6e4588b9089ca96670d16e48a42214b2a94a39514ba75fa51c871475653252a5c2666a1cd4a64a9c3d9514b8a8a5e7625d475450eb7368a3a1cac95952a5ca8a4a544af8fadd2b03)
(k 7 14 0xfd07ed1e061925bcdd1f4ad0316e7ecd45ba347e9475b8c13ca958f4b2064794725d0d2ae4bc0c22cab92c7552b1d822731f18f3710b4658e2731f81d2d6e09ac7d37acb1c09cadcc3598fc0dfa95157096b781afc8a9fb21))
(k 4 6 0x8698ea523eb71358fbf4256a53261b2f)))
(br 126
(br 74
(br 142
(k 7 13 0x16f1f1599b96e2de7607f4ccdd2653d5f2113b0b780cb4af9b89b4663ec725eac88b25cb7067458b12952e162832768b5b9a44c81e94d628516e29abe9e1324b1333523e6f294934d82dcbb34a763209d34cb43d87b5bc7c50e424ea4d7f1712e5b86390e9909721e8eb113a25d625d2f258a969e13b5993b1716623cb74ec7e322945ba741fd6e43ac57f03)
(k 6 12 0x3cd0b1e685c54485e623e5792d9d974a58bac45d88908342e025d9e74f578f34d879a4d4a14f26caf1ee031710a1cc6b57c2d3226c5548195e5650b018bd3d6335))
(br 99
(k 6 10 0x15eb142c4da16c93cc329154dc741369acde3a1358ea229ba584ba248b820c4b4bcd63b4f58a142262e20621eca8ad2ca7a6f2116eb18e91f4748ea1ca79364793b44c84b164888cdde6a5)
(br 89
(k 6 8 0x2348ea944689ca6b17aba148ea228711145d1d4c864c5d1d4688d4450b2071d52c848ba3a2dd3a4754a16e8923a21a2466a7f8bd3d0ab1)
(br 69
(k 7 10 0x8185b996431d10e53d1d5fa6443b245bac44853a12e5bcd515a791716e538b7a7c84ca45d368d1391371d136c99791d2657e25c4199335588c92c453e5e2657e097b0cd5631d25a8e85f9135597c460629eb186a148b93640c81c369e4348e993173c842cbca3c0d0e29e6511d8b9e4859378e91f40e9e6b909171e70d0b0ced4f41add62a5)
(k 6 8 0x24ab132453cbf4c94a53d633514a9aa425888997c443285fac50a277250cab097f354e93b4949dc654b1d)))))
(br 134
(br 74
(br 121
(k 7 13 0xacbe4564bab1294428da3e5414d4456575924a1c648b14d450a952e12642ccc858acaa72155c2fd2657d1485b29246d43cbc18c8b5b848676979585ba14a2a76934482ec84851f2934dcdc566562772b2266ec7)
(k 7 11 0x1631d2b253c9326e3af923a9289313a2750f35294c997a3c9c912273191014750a1fc2bca7590ff679cd3c8093b55e3abf8b842d3c53e6a58ce44cd424288ba84af299338c945485335fc74a7b265eb712f5292f8e8b722e9ba4df2c1))
(br 82
(k 7 10 0xf34451b4545153f79c2c8d85650ac7799172728e9e74f5bac41d4b70eb3f88863c444452e4398f3f79c841653491143bcd1754afc2148f5f9451368f17b42bcc4da9e3cb042254f9ca3ab745821d0a22d6e134ce21c45adceb1d2ec24d2e2aeb2ab28543bcd532f)
(k 7 9 0x53c88a14444859bbcca7adc304f37ca2223ab78bafc324a0a3a934fde61d6232116e4942ed54aa9d6222dd924d4f9326622dcc92ae99cd69e165556222c56e7515baba722ae9344667352ca262a9ab8fe18c8b99a163b2f)))
(br 138
(br 78
(k 6 9 0x7cafc3ce3e23ab723ef3446f66d0c18e96616eb12fc60a562e0c1959934f475f27f23a47511549112545bac56629e9510a5bac5f3330bf8b91d888a6c5cc95b89747de721)
(k 7 10 0x4a8858d845d3c5369e835b8bf126aca55831722e4869a4848bcb51fb097e2a4c725582264c10c195aa4b3085182953fc5e371d0e6588734764226c874843ea3abf548b711da3a1cb1598c94acaea4295c758f110979f89723f214a91112e439f48d17f1d548872c52b0b11ad2e2551e1ac5343cfd8ef3))
(br 99
(k 6 8 0x11140c42d8279a548194f10f6126cea11e43c6488a2e9bb2d2c8ba9e7987588c8495885798871164394d1922e8fd3d6eb1)
(br 129
(k 6 10 0xb729d554c52b12e4a8dabf10e305554bd3c264c1a785bd2cb18c8930954c96e7f5fc5c2fe4a2aea92546d609192fd6f1f16e0954b90e5d95858c6c4b89943cbe9e22221d6f4b2c63347)
(k 7 11 0x12e5ba6f11033a64f3306569512e3391e0c75719d0a2145b10e6322d6e22285a8f5723e2374fa399c4ea5e5612b9bc4642a910e2dd2a10e459063fadd6290acc2fd521b5212cc33830a4cfe954c817c9b97aa4bf119b29578fa1695608832c2a5a425fd8c55d21b290a1fc832cd421454ace52f8fd3c2c5063f8839797e2c36590ced6f17)))))))
(br 100
(k 7 11 0x63bf4304af2961b3142416f0d4e9251830d528b704f61b572af1f4db052b1d088c344750e4752a58c954a2168b90142d179da34588af23e9b1368580c74588909633b86a95fab310e2be5e4aa1a638c7097c750d4aadc4451d3c90314b0d9790d27240d0d1ceae97c752ac15391d0a53398e53c7c1f4a5a3c447ea3a0fb4788a1c4763e92a5566f5)
(br 122
(k 7 9 0x17e12d456b2959589ca558ea502054e528a529d3f2f86886a9ca563c44232a514a26d4e994a8296732f8693d4bc1b63e0da9997a9cab96e2dca797afc5396e2ae79528978b7ab9b4fd4ca56060eaa12940ea7952a558f1d)
(k 7 11 0xf98e858c7426e938ea561a31d1d7ea6cc3131475098683ce32fd4750d3c91923b0d5890d0934d90304d39937578cc752a0798b86d8198f1d13e2331d27ecb0d21631e52868c7434ac8c7496532b252389178590b63c663a955089f27ea90fa3fc5cfd1420e29754838d1d2a15738aa46d2ae9581892a4c9f24aa91299287f9887142e32958bc74889e62ec9f1532525484a3aa7978bb12a9f8bc357ea5))))))))
(br 139
(br 95
(br 106
(br 128
(br 102
(k 7 10 0x2ccbd044a84b343848a8cad0fe5992aa13d9195ed1c598f65e9bc4a9314882ca7498a72956088fa63492625908547e7247e4a216629544adc0a1a2a26622b4bb1fc8925c85a3e5d8feb315a1ac7f50d367281)
(k 7 12 0x4c417b474d45bced621474d52e59c642ce8e5bca5422cc5d9434f1029f4cc7424a98d75425e88940c4caf4de13a5ecc415c7f9da631d40852e328ac7413b2950933319aa6c8e89da652944e9a44e7e1b42dc81264ee2544aadcd29d2b42e8f61753e5ba842f92a35af6629109750a0615a7712f0322a4e87b5192ea1408972649aa44455464ba057ac3))
(br 98
(k 7 10 0x1b43d939464fead07b16e8e8fa7c2054e11240ab54a4fc92ce444a730b0ad378a75269a2854b2948c9c1129110e1ed02a59689129452c944fc44598913d86f0c67f12a409ed4b398f87b445190f6a68877cc968e4442868a8728e911764895aa594c4c28c91122975e84492f474f851a85f25149f2b48a9f2a74086d15a48a0440a7d4ac3)
(br 138
(k 6 8 0x30c3f47d5158629cf352d240fe53a8652142a529d3214e592b513312222b489264a1618bb176b331c44a7d4b25)
(br 133
(br 152
(k 7 11 0x9552896a94cd50bcc94a44465022553294ab412b2d52aec51e5a30ccd186ada8a522944a9b4cd2b6caa712a8e97b3683894e4abccfe0fa59102ad518ad1f47ca55229d1462844ea5aa5335e60fea55d8b731c348ee50be496a55222271f2844fe261025b244a54acb55a89)
(k 7 11 0x1614481ed2212a6f0819f9fd4b139c9614e63a30c2563ea594ab44096e1f491898589132d5287c8f34bb0ca513a949129150d240fe955992e143452ec59c7413a819da5e7d8980b72d4aab44ed2d3688994f394092d4ac754a05b4e8975094a56a041d52ebd6187c9c49aa544ac7cbd112254f93f8ad51cb59b19))
(br 143
(br 152
(k 6 9 0x15a810fe40a6430a52a50de9a87d2453e285024bc94bcd4a2456ea713e1e69b292cd44d022047d52856b349ca456e9d16e3cd354d89d24aad4b54a12c6f0f34aa942c69579a0456add9a89)
(k 7 9 0x12530427c58a44ad3d9250fd9c87b929f56660c4c2b63215b3f928fd2844fc9494ab6260b12764b3924b29163539292c52b198ea942545ba24304894aa664a176b33044aa944bca33cd025ba269226456a54890955298c44ade32cd))
(br 148
(k 7 12 0x9d48d24569ac13a5ba44a5a4a3256a9c12e9526c5092aa58c89509d2ec7f52c0e4b1d0fe2dc48a954e5d83e52abd0bda6a868e16e50a955b1307f89a9240ca1928a5142f953b0c16e914e80ba914396e9d508a12457b31)
(k 7 10 0x2545693f2503492b2548c9c4aa4a25cb3296331d0b64884596c6d244f62322cc7b50ce63a09552ab49f27e3da464b131574e9fa2549d2059a0f37ca942324ad5d0e2043fa55e6cd96913888950e226d02254d221d324949581c74274ad0fe95408871fd034cb36a2bb)))))))
(br 94
(br 128
(k 7 10 0x121455350859882568e972cc2ae8525527318e828d2b27127318ac6c9f93f0955cc566a24c091b1a5cd65313f429a4265269598bcc0f71fac8954988ac765625d1d948991154cc74214958a8953dae66afd)
(br 98
(k 7 10 0x2a4910ea48a8cad1fab1838bf449a8e56568f90f70b0f71f0f27ca4de6af07527c53652915195b270a39532d27f293e4e22444fc443a93e216a3d3522a313e51d22fd1464d93ef3a4b0c8891f1118fa45477e8a94a485c655b13)
(br 88
(k 6 11 0xb925a89a1a5cd551521a4a9728512a4751510b47e6a915ca64509474752a10b47e6a915cbf48e92a47449c5572f30489ec972ce2622a931153d88549a5d72ad)
(br 73
(br 138
(k 6 11 0xd12b47995a7eae468a623ce924ac7ec743e8e2ad02fa5caf3e90a3c8852b4e6f35cd145691d28e36242b92bde6475fa95)
(k 7 11 0x4c48ca9479871335fb49090a3af33f54a951fa9887ed54485e735514328fd2b4e71d4b8f33f47ec754ab91223459a4ed1d49c8ed157230c3e572914acad97949256b9475fa14a5cd148e99a515725f27e8ea8aaf79c2c3f54a4ad4215548a6b27515a217e62569311faa54a8ad2148da941c4997c8a352a563b29))
(k 7 11 0x524b91029a89f528975356e252a556cbc2448692aa5a4bf42545c9ad464f8b9294af3d8954bbcc25522147492566a465fa3f4b744c958e87527c912e44c96e959354fcbc4be268e91d5cbf45c8f9254ee2e52ef385898cd45bc751112a5cbcc4aa2625ca55cbf63e2954916e47442bcca6b91e67ea562a9d)))))
(br 97
(br 98
(k 7 10 0x1e624dfa56ca47e9e624d5ab10fd4f94579889a8a8956c442b46d49828d129f888913ccad1266d588914a41ed231114253bcc24cf644ab5034d1521e6a9589112b43f911a2bcd0315048a7dfa1529107149a7d4626c9f29c1c5027f7984f94e224fe8156a9424c869d44488949a7d4628b2b4a452c95e6f9)
(k 7 11 0xb724e2a42d1552be48a95a42d4aa922a28cfd13224c7f519fb154e89928c9307f5b9e63ce3b0b0fe24c7f8dc554ad1099688ad0975b89751ce52f3cd024bc5b8ad51ce43fbcc5187f5b9e6d1528a52dc14ad196bcdf220602cd))
(br 91
(br 102
(k 7 13 0x295114744a89521a8ca7456898ce4934a93a8129a609d63a2b45ca5c4752d3fa32c10d12250a4752b314c83fab456912b30b634a544848fce479cb4fed15284e52a52aaa554a9aaa9579cb5f30b26301)
(k 7 11 0x2444f83f93a53a4b1d3887f27d422c4a708ca630b8e88aa5296a3f1d799fd2a09c9fe3b0b13e8ec55a2a501427f9ca56163e49c89379a549c9e6a512b018688ea2ca6a148e96295295fa534a55690111f24d2af304d4754a4ed274753a7514a58a3e2552688ab62ab9))
(br 121
(br 102
(k 7 9 0x4b42565b314942e4ea92d444d572928c125a92a6a894ac7c3e57224c7f21c7cabd2b0b0d221d8a4c41fd2b2d7c844d24d10349d49cb16b24e63a958f8314e28103fcb4e2d1096942873f92e1fc6f25c8757a5616a5)
(k 7 11 0xaf0956089558c744755a10ad1255fa12e7c9271d58ae410f0b3e58e5747b548ad1ed0214586c2d1f0959a87ca4c7cc443dc7e8b155c824d730d15a94973159885ca8a9cd4d4f25b4b142262a14a8a1a969368ca4508a1989354c4935cc5414f3ac65314e52a5144ba557228ab968c7e3aa5))
(k 7 12 0x12244d4a474a694b2d45572ad11525ea6c3486a331d52b044b490a722955996b162625a531594acbc5694a2452a7b5cbf42c58217260947154e99a30428e269f6283f91b4462a08d9fd2a9323b1568825489aac2d9a99139272cd858d18a90d1269f62a8c27449e4b2d8a99a03c9033985c353e434cd5d8a14b4b123224da21267118ea192ca449ac3158eb054af9))))))
(br 87
(br 98
(br 121
(br 124
(k 5 7 0x4ad2f25629ec793c55250959cb3494a561e4a514f2f869299299b45)
(br 138
(k 6 8 0x3f453d62c7034a7cbd2564e27cc718e4d57a691fc95a7a8c4384adfa92a944ad1facaf52a2244697a64a145e9e54745)
(k 7 13 0x31c889629f25e53d624059a8126a42d4f97af45153e28cb1639028910e2f65e1fb5958880a059a4bca7ac4cd44cfc9582fd24535074f4ac204be53cd61a292525125f9684b6b2830be53d163228caca32953363e21c14d3f692892fa8cb110e58a04a90be53b1c9686929f0b7ea5652a5)))
(br 124
(k 6 10 0x7f1394ae1a31d4513f218ac445297a18689126344a161c3656129958c7449a2a5093295a2c39c8852947d28a28a7f8892613b154354a890932961ad14f8a28d1226730b2365243fced4592c5592a3)
(br 100
(k 7 11 0x1fa8528aad0a2a7e4a7e87ea4492d16534d125a69a25e89f568b142d1f10e41af5faa512524b4544d215689f0de4fc4c2b8672153e877e88521a92a349488da8a1ca296b4ecfe3f63e9f1457ec2d46b30a55149da862249f92c855a14a224cf212c5fa07761d3c8d89f92c9c1a25ebf4d22945993f253f6e244424cc327dfa27e4b6f3fcec1a471468fd495123f459c94f227c35af4d142d154715)
(br 94
(k 7 12 0x91129aaa020932d46c20e534d529668aa8c8c9525c824632aad1652484b128e3e28c4fd162b11137978b329546898a94661a5162aad122274932449faa8931275980894a455523301a69192e424eb30110a20319408a7ca5224acf2405734d4b88990e4aa048ca529123294ab2790913d92b37ae5662567912b1928a23e9530ec72952929155406b2690adac9e495ae62afd)
(k 7 12 0x18e0bf5d4fd35150899791529546102892b2773dbf4949295688111940ac5fa13e48a141ad02549227b15244ab6224d42456234913111fa445129f3449487b8888956842ca4b11222c6027b7ea069a0ce35cbca312f19d02fd06b27cd15685f34546205fb29529110a51531190ab440881ac962fd1a2222894fa8e2ac3)))))
(br 94
(br 86
(k 7 10 0x454970958c992a522a0de2556e970a64ac54d7012523f51d8fa020d694cdc2e4d71f12947eaa47e8b214b8c913264c7d2952847d3790d14958aa4c3c8ea24479a292a51495599190b74ca331f26e1e5062de264aca54a1321374b9e68b212562abb)
(br 104
(k 7 11 0x23b1f4a49d12abb04297ca58fa520d625355324bf0b47d3aa30932ee5228e2a456031b09f2469a12235d351580898a3e94d5494a3f1d085a6c04a292b154989912e9112d7ca2a955dadc4c92a2056613a972ce3e1d4b3859374d490a6b3f19a464ea44ccd42a6a4aa5cb38084c90134c84a29728ea562afd)
(br 92
(br 138
(k 6 8 0x111162c72c28888f9264aa6de72121a0a6b704141936f3a7a8c254a7c853a4986926a530de49a5562fd)
(k 7 11 0x486aa4ecc40f73f9ac449885ce43359fbcc1952e2cc79cfd3a4d479cfd62fd0be41a56648f9324aa8a797e3b4d5b8973e428b2f4c61a4c63a155731273125e6a5f79935106359672b13205faacbd3a657ec2c49825527317993110a4aa5d6e1271b5361a29a4c5464abce6a13b4fe328525459cd5fb01))
(k 5 6 0x1014448c92afd0958d9133348c8e2232874ca55fabb))))
(br 102
(k 7 13 0xb71e6599f25b1e6255f2599fc344954b966fd081112b36484c94a9579c7c0a13458658ce45cb25461a2a5166c956898c74f90eea6ab44c899a68957c939224ad52b456e324b914a5889aa25930d186d17e89a9dcad2e43ba55e70b10223ab93456e58840a245195a42acd9301)
(br 100
(br 86
(k 7 10 0x5144bd3185c34988a331c51a7e0209f90cc63f250a392851c9602434fd85acc688ab94679a5f0d3f6160534fc963ea50a523629accfe2244c91a4f912772629b84fa245293e599fe4a5d908c327c52dc4988d15289293f3b599fc13f113c8d142d154715)
(k 7 10 0x26285a8c5c9623ccb79090d2e43fb4547150112a38ac950d59885a3ea34351568a940a3a2a361a18e40c4d122254a42c85455724d49aa145c85ca3aa34ec55a22248aa02908bb2250189844c05468d21a2272544a9566fd))
(k 7 11 0xfd1fa24e2a9508a912fd0fd49bcd2ab115a112ad638b121a8ecc52a3cdf2484c71627c8b1264fda795a958aadc4553a42c4754715528950894e420ca79ae9b1d8589f0f93fc762aa51218a88a9d46b52ab56e4543e5468a9154d5fa9d2024a490a662aad056cbca31471d8584f95aa38aa9586d1)))))
(br 79
(br 97
(br 98
(k 7 12 0x5147f14afd14e29e2222b3527e8aa04f9115acc45e624545129a2cbdaa0835ea5c94992acc55fa8714e0ce89252a55688928af90baa56a8c925ca57ec4c5e99252889454a556c8448864a2345448c9126a92262a24ca3a2249af5f21fc234e23e867448fe530898587d276894997d4aa3)
(br 86
(k 7 9 0x4448508ecdd2551a4c2962244d82445aaa7112474ac8f2850f251d158214685146931123ca8494af54b0b1aa49489946d54489dd152560c04a294e14e9ba4b113f8a124cbd4464224c3f8c949c9449c054715)
(k 7 13 0xb722afd2942dd3a1197e9e54ac11928888c888cbcb744ca50189b5489894c4c31e3a4a5fa795285298279c2c3c92f60a4c979294550190a26bb5e90112f2dd0189a9daaa11468a85b80cea1b4cbd1d2e84be5a89475470b14715528bb2024eb05157e852c2c909357ea747e9821dd46931fa7987960aed7ad1)))
(br 82
(br 98
(br 137
(k 7 10 0x2f4969927cce45e992ad1391a65a7cb0496c443044468ea37cc94449195e8a30898f99d92fd2322864a28a96c44339373f87f63c0c488fea19492525b4924b290fe338415247e1fc7b204892d87f50ce63ed5)
(k 7 11 0x86a4b453f47e892b255b2128e7e9aa87232608f947daa951197e8455253fb255a6089131c25632fd6aac41a69a2329cc7daa3f492d35923f54d5e90d495f21aaa924af91064a8e23f4ca6895ac92923f4d5ae95a898aa8c3548598ec14a896b54798d52b4b617cf6c7589259090b1a485af44a8fa494e225d1b2fa4d4727))
(br 104
(k 6 10 0x9560a4c28d26bd25a4e8f38ec7c7992f3049d96887183131122f4c14ea8e1a242968a19c8eab71464ab045e89560bce3b0b0892f4c9518939925ea8e3715)
(br 86
(k 7 11 0x11911d8f91f8c88f9269524e98a9e52f3044d8f1f4494e12989a767f24e5b09594a8e8f94ec758b5449d13948a325450ca526bd24a12f4a9faa724b112f652474fd2f616112214fe49cee2a242fd0a34983c92b2f5392f58c7488c544493b58895485133383f51258cee5e1633b51c963ec9)
(br 80
(k 7 11 0x18ef3232f98e9fa46515869e48fa1649653130fd9488cc75151198e9fb2979919435157ca541138fadd120ff2921c18f2b0ff1994a554e3f43cd4e28f1329b1d62d516e609e6304a623279182954987ca532f1e4951825bc4d76bd)
(k 7 11 0x8ac6c1c4958a93b589114950d44a8c5d9628688fced12fd0899fa51c7d122253a15d4b52b2528e8fc65621131323e955db5428e325daf421ce24644963a7ea1a7910d3c96265098a4e93958f94d849a3f1d3f632956088c9132924a44c7c870858cac446652524c92251925f318fa55aaa7)))))
(br 137
(br 106
(k 7 11 0x23229b3b15a50ce63a444a192ac492a324944297af93e92548b14314ba888c52cd92444588fe4b48553dad362544453a96a245ba8464b1523291121527eb14f62247b222929467e9f566514c96089796ea7274ae87d2b68a96a26631f14b40c9194844967397e8429425ad363eaccc10b34dab68a2f44ee8a4ee96b33063a1834d14256d166301)
(k 7 10 0x4aa024348fc955a224c110ab310ad10faad7eb24608ad3069a15b39225fa0ad2ed134d042922677e946b364888844d14a33e937257cb145d8a15b89d2c430536bb978bb8888cc04245a29d12ab1166bb7e8ad15a3dc44428f61a4508d3193250e51d110d3593251948bf58abd))
(br 142
(k 7 11 0x12abd1fa4a9aaa70b11fa955eacc4e92a176955eb441fab364832562b36a8b10d55dacc455fad15ea1c2b453976499f2956087ca55621a2fd12f254b16089524a4aac566ad648599fca72ec50a6a47d92b16a83052a9308738921808f92ccc14aaec56a6a49ac57a9b)
(k 7 10 0x254b153b543ce168096605f979354ac2c9ac05a2bd0955e8c911ba6af5462c54d7993f17b010a7a6ca5aac52022b4874858a314ad354c124562192ad1f264962c5115569157994560af5262b43e5e656982c518258a6a648c52c65ad55384951564ab4456424bcf330576bd14e5db56629b)))))
(br 91
(br 143
(br 102
(br 89
(k 7 12 0xb934468c04ad2762b5624e974588ad4e8b17ed3c47535354a526911356265444d1ab019d919539354748ca0256b553a2e49aa77191164b9133fab563390a54d6727e9252c73564919494c92b458e269dc0458e8a2c66312d13abcc5aa89)
(k 7 10 0x8b9cc648911653ab44e4fe44b441b5624a97a3f46d24b212555a3f444cd5a2970bd8c84966ac9448a511a89688458fe44a9449512c9102649124bb555a4bc3b95a4d512c906344992d553cc4459314e4ee355124e63222c955c85d88979cb405ba78759c9fc934ac75a2c1))
(br 92
(k 7 12 0x11d12f2b42c49d3292f8c95aa58e85693a1a52b1d10a4a95ab1146c914f4baf4225067984e9963a56a95fb69090b2489c755a23b2f5ecc46885952aad3443f5922b62289b18d1222202aaac5fa899d88e8519a47f254b19abf69f15)
(k 7 13 0x44dfa5eacc5e92f112225420fe7b56c4dab31058a544b4fd41a25aa0b1448894652ad553829f198ea544494e2541fe272d3f50648929163198eb548c8835daf54210689aec98844d03319c89594a32d5568272952af133fc75a2a5)))
(br 151
(k 7 12 0x15a2b5aac30975688953b344c51924e61a25aa24a53e331d5088e976bd6883f94f131251928535662c31aa5ea955b2921a465316a8894659a2f49894a2952ad5508fd2940eaa5869fa95083529f27e8f96697b5521a5e90d7cb257208544ce464976bd17260bf43a8a5448851827ca62939c976cd688cd19a8119a1fd4ad12f4294c92f61a6acc55b0b)
(br 167
(br 63
(br 80
(k 6 11 0xfd20222ac7254b38eb5485a526aa4489852e32869fb0b1e7154a84a6431d455a252c56a047ea551515ab16aa9403aa56730d14a4abf616808951d47c92b1d4062ab9)
(k 7 12 0x24411342a24b141a94274911a416244a46728ca628585b343553145586528b308cd35318588932602854b59aad1324a8c35689cc349da5a4b63a56c554a1353b8abce4abcd50b0b4059ad113a23a7ec2c4ee3b155292d3f42563a12a68ce61a254a6cd5fb0b404599464ed2d588c94ac550ab9))
(br 47
(k 7 12 0x284952c4589a2284d15284aac5731506aa85862c48e9fa9512abd5c8d166c048c92a2453a2a49510a5ea95a24351512afd1528a89cd2d591154aac61a4d59a162957ea1426a90bf53a45451d34eabd5c8d12c479c54139a5ae53a588b152c342271d4d69a28de6bd122619293054a12b354844aac572fd11d1024a9f33989b55430b)
(k 6 10 0x10b44962a50c985b342f54a0959cc2c536173b4b59aad091294cd85891336022f45ea44cd5db447ea5a12a4e8d625562852f62a06baba144ba621acfd8aaf6023f4669357e91a60a1616b9)))
(br 63
(br 175
(k 6 10 0x4a4b11a2a50958aae4cd0a14c5aa669012028ec55724c51268a1c80a1a4c512405155c8cd295a22c529224a54553156b0c92866d45764c602080a254214b0356b565313)
(k 7 12 0x254b10d53452a58a9452d6252d2ab90a568a9680b341424ab54ad34456c548c94256ac54a13952c34fd13a4ac047ea1a92ac42555a68c5572232465725688ca62994749ca95a30b28a92892a24ad6ac059b3b19a808cd868cd4c5122748aa9452ac572454529594ee2ab114a98b355a28c05f9ccc61680b35a2c3))
(k 6 9 0x33602b114a66a244553a4057a44512b90cd80976d11622c4cd598cd22aa535976ad04894a5cd8435522529722630166a26924a4b933622a7)))))
(br 99
(br 143
(k 7 11 0x1831d172fd0a33063a14b3945428d7252c955a26c22a8d5393651ae428d7218ca356a95fac91135292e5189b294c516288ae4f6bd1361fc9b29c2b4f6b111562848b14bea3528a728c192ad2254a0ad3fa95665198e26d5)
(br 63
(k 7 11 0x8ec4d8208ea852ac1315e6a50b93454a14a60a9d5ac31665390b2762e623155289da949b22290b0d5ac918a12a53d42b32b63a618508a562a02b329680a8e51d019fa9c29cc34489ba9f29528a559ab626d5142629250b6955687b264fd2b54f5c821572fd1e6a514f29542d50a1a7a76ad8e8993f452b04aa94aad14253966252a556b56260a57eae4608632865b52ab586b1)
(br 55
(k 7 12 0x59a94172f3528a3649ab0b0ad649aa04ba555a51ae57b010a92b6262b41229756c4c22b4f51ae57a1e6818ad5ec9d3b44c40daa3cd7b4f52b1428d4a28c4b4bd535136aa4448a958a1aa25d7a9112a51d0b89a955a15a2b4c97ea15110a325c957e8974555abd5cac43cd4a3f499304a325aad58903648b112758a94a1c4daaa7)
(k 6 11 0x79a8d4a648d5172bd80879af479a958a2443cd8aa50f614a8aa8c9779ae42954628d42c358862ac42f572629a2a517a52b042e56230d42172f33254afd08789b561618664bf464b0489b554e5f))))
(br 106
(br 102
(k 6 8 0x112c94b5110fe22458c64ad37d1c98837a6b5714296cbe330b27e2634937993010999a8de528a5608c115a6364858ce519324262c937a25671f)
(br 97
(k 5 9 0xc920256a3a98a054644462a0281899fc4754264856d16224c4c5098c650a1fa5f50c2d032f)
(k 7 10 0xc929429582254256a69b5dcbc295824289112d48ac67e3244a5222854ac597c9c254872c4fe23250ca65e28c528a56099295064a6d82b18fc74516529890a889254c444697290f96289cb14c76f3f864c042963256c2e7e0da314ad3192aa53245293927319628a55d95a64c2e5e18a60a04448813266231495528969fa89599bc244a36498e3f13)))
(br 100
(br 143
(k 7 9 0x97946fd2b412aa514b1556cc430449582955282049560a6c4bcabce52aa556c742955a2b63a2ccc115aa525e897ec4c528ce4c8b35184e63a9513626d272560837892a3a9549b044a916a5568ad4d49abf418e269ac9512cd)
(k 7 10 0x19a30ccefd18a66a8c1bc92d1d0166b046299a314cd388677e8b930ccd518cd60885a9466b047e982568ad262c166cfc3f50d85cbeae931155292f1c4a362897b0d5a434fd13656b16264954766c442259a335822cc26d8aa530466a26897e898b0c899fa4059b3f0a50dac394cbd5b03))
(br 97
(k 7 10 0x3f4916299a852642ed9ac11822c4daad19a588fd3342b67ec515aa5818c118288b34214b188b148d9827989921ac13ccdaa57c858c348890aad0677e842d65e62955ac5409fc8582524f40ab42c502a56099a2b45489ca568540a5c1c4ad40a958b2f)
(k 7 11 0x22a99176cd3144750d8984da331d4a88cc2cc566b04102369fa86cbc232a12628cc7e3a955292f6282af0d979218fa9572f32260934da544dab63a49c8691f256331d24e89ab54a28cc12b43e54614a636086f56c4d8a4551d23ef30da598f951b14fd08fbcd16ad5c95728caba3efd2028ca1ac12328692756cbc428c123a858ca1a62be59ab1)))))))))
(br 99
(br 121
(br 147
(br 98
(k 7 10 0x12d52cfca68bd29a2c67f2d52a7c9ea6a4a4b14489595b2d5293d7cabc354b12bc40a7e9a7c92d29a5f27caf52c649a9824f5f30917a58858946bd5c8b1438ad4f8f92044aaf440ac55e28c870d25e9bc254d214d425e94e9f21653abd4b15)
(k 7 11 0x50b44b1232a7202588c1295218eab45c860cf52a30498a7e609ae024644ac2c40c7562bd15a14a9f8c8b1052ac53f195391d8082553da4a9c2c54256cfc30ca550854942a32554e4fd5a8f85b54224519628529e47a8572294294beb132c0dec351962a76a84793e61c04cb12a28c95464d6b91965cac57a1731d0a361b5435af4a517a42d5ec92c4192b92952a58cfc1bc8f32d7228a4ac2ca757c855b15))
(br 155
(k 7 10 0x7ececc317a2f59253d6232480962bd618c512dacc2d4b0d1622c55a2169f62858ab58615aa72c4c55cc446094a2c44fb16221114fb16523544fac427af92953ec592c242e4d1528a12b465b453e0a550b0452b44294e630586ad3f8b91864f96ead3545092a5c84096e8f35af60213e52b044f6724f996d553852a8465942186c1569fc1f59650873252a556a7d631d)
(br 133
(k 7 13 0x17a752c52b2242fb144a89547ab40ab2186b4462aaa456921fcc15242da561abf1a256912252d52f4895fcc49083dafd7a2c43dafc954a44a8e72b1299e97f4562abc17e5650ea52c61a2fc1d57a3252a52c34fd9082f95e9521c2950ebf10e588438f6a52f57f3b193318aae427c8f5e9aa193214a471568a5688b121c2b4bd90a3d72c3)
(k 6 10 0x3246185fa9676b113352b144cd7210ebf2bc58ae58b1115a5f8b116243b144a962ad16221d8a354febf9d8c914ac518ab157858ab58629a88a34c32b2b106f4a90e588a52f4b15fccd7315))))
(br 133
(br 143
(br 106
(k 7 11 0x135324849fa246729712217e8f7acfc44d4e5f89ca04c951cc464911204c984856a0451b25eab308fafa94518b35897e16251b1498962bf1314fe76ad4884a97ead0732252ab312a2fa6aa37a8b131423e76ad276bf529ec32d7e28489a643da95662fc339971353859a34891925f11229c8998a442fcad44a954657226518648ea5f4a8f50f59695a894c5222b44e54256ca54ab7)
(br 94
(k 6 9 0x2945295b1d3d415a574b91e5b8aec74b7142628975ccd6c2cb18a2fdea2e43d91e5fbd67e142f560c442fcad12b94b154a0a394a8494a542be52bf315ea4748095b5b294479013dcfc9acc572fd)
(k 7 11 0x4fab582a525a9a92d5290912f13252a55684a54b2d6082be6a9f65884cf622c515e3154a2b408f3b569ed72fd03ab454a29468a021333156ae5fa272951fa88a252914a5c9110b94ac7582757aadc6084e52a1633baeab4d15285754652d1356ce4538a344d6611f1356c45ea16668889a242bacd5aaf15a28c9942ae44f894a3cb3224c1539352ccc151bd444e4228c9aa428f5c9357aa95fac9)))
(br 159
(br 106
(k 7 12 0xa9284a72b42b4f6bf12a5897e43b2c6297e648a144447ced5aa504e52d4c57ea14381cd232d2ceae09137a9c2556227280922bf50a1d962944891152ab44c94e4455a3a9bc8747c4c598a52a45fa9d2229ca93a89529d924643f92937a540eb399688f8cc4c44e7214a818ca52bf56bd421cea1d51e1123ac4d5a23d4ec3)
(br 94
(k 7 12 0x970b156a7c3aa3c7a8f5508f513e47c4d5a0f6a2abc4397ef511956c4d8a10e3dabc3dafc8f5cc442267aa3cea226533d4b14fa02294c30d6af568f513ea50f6af629012bc8f5c8a52bcf52e57efd0ad7a9721d51e24501122b1438bf0c62d89188c4c4f65262bd53ecb)
(br 100
(k 6 9 0x2b46087b07590a3c5c8b99dab6230d12a8998244e22f5044d1ead618a734494a4211e7589ab55e23c90a26ad52847933215c856ca5eafd)
(k 7 12 0xc10c107b57b2d3ec51a20d13aa9452bd5820ba9f22260a9c295ea2e5a24a5824f51312d89a42b988a3d5ac30c132e1a29a9da944ed0a10a3ad562265ae4889965cc555a25b131ec4b64e0913794b2d44626ad0ad27d4ac1037c4d4e4392d13d464f6914055e0f7270b6444c7134fb2d8a1eca530c2b2c532e5b132562771156ae5fab1))))
(br 147
(br 106
(k 7 11 0x5989ca8d4f490a32556628d4ef50bd5095a4f4f52b4f92025687350b0c4a95a252c97a9bd4e1eaa72b230c29ade924f5f2a12b4ea30c8719280d2c5494a509f3131427a8a73a99248cf4ad44a3c568f6379ea3e458d24f50c5224b19a8b1a49ed221493da44ad5282933932d2ab10ba449493e67252596a12950ebf)
(k 7 11 0x3d44f851a7d4ad1172bd0b9868891e4b14f95ead0649623456f0d528294ead1325ea27c1bd5e4fac58a14a27cbf588af64c355b390b329d0a0a34aa9dea192ad23a86a9429c7564bd43aaf51e2f45eb0c628d1429425ea945ebd53e14952ac57ec104abd4ad6883d94d29a7b4fb15624f4519d46098a3056218a652b43cbd69a9f0759a89f0f23497275a6afd7acb))
(br 87
(k 7 9 0x192f531447592ad08ab1562cb22a3d94a17c7b2957a2c52927d92fd0b911a52bd59222ac95684b52b34ac58a1f2a2b157b1107ea248a912f55c8c93f49527212a758ea95a2294891ec4a512529ad5ab7)
(br 79
(k 7 11 0x508a77a92d3d51156b0c27689a9444d1244ceaf55b8a32b45b982f561b44428ad88895224889fa60a9deac912d1f489a76a556ac45b8f57e88744e220f288c255a21c2d8c7136583eb2c4447d84ab562bd056a8e220bd438ad25a8958c461228dea0bea332c88996bd3e626c5)
(br 71
(k 7 11 0x1d57a295aa3f4a717a7e8a57aae4ad64c4c5495a6a97a17a75529ec1115c942529d57a284b32a4a56aa1c254be4551d438b91aa893d4298a535ab626b7172608f528d4a1d57a0a51d582a31427a97b5d0f59c8a6a26230d5687a982a31ac28c6b538812dc5d3a93d44a843d444a84bdaeab5aac3)
(k 6 11 0x32456b5412252a1b13568f665ac4c302b51d7ea5456ac6763d4d1162ad61adc2559215b3b14a876a8529822e5fa6a95a355971d588ad355875f)))))))
(br 97
(br 88
(k 5 8 0x51d4a7c84ad0a5297b3f88ae42154653852adcfe099accfe22ad)
(k 7 11 0x4ddea2433756c4447a5628f134f91156b54295a23249911d89a957222690c744866f11569fc7ca22204a510252c9cf909f5289f568a5226ad9fc458215a819eb1d22a528a54555a3d494a9489ab67f1164927129888ad284c91be4ea323a7c91d8a89f948f9938f927e8e9fc4daaa71822dc47a8445592af9b85791f153f423c47a84eac15e8bd06d8197aad06b5e8c11745f27c1e5832750c75ab01))
(br 91
(k 7 11 0x192f512157ab4f90ad52b54485722e4d17c8af3d592284ad6a9fc5e91317b1d6ac045688aae4a51155cab6222e5f211207f94a955b0905095a7f27e53130cb4a880d3ca5508a556c75aab10c92b44897a56a3b0120265942568a140e3ab16a8b17cc9c44e025891315b3127a7e95af50fd448b156a948085093b56a95631d6a81728d7a89dae5fa568f5277136aa245c94a285aa2e4a556ac6231f)
(br 79
(br 124
(k 6 8 0x53b0451d96bd1472fd1214265c4d4ed51136586a8af659fe6e3544e52552a8e4e24b090a56096b6a94665c4e8ec5)
(br 106
(br 136
(k 6 9 0xa55093b56ac4a3860c4cfec529c18b3b89899aa53d44cbf29deb3f2c6898f5a98a11fac50898997e295633f0ad146c552c56771f)
(k 7 11 0x84cdc849ea1ed4b1f23289862a1cb5a6cc9142568a162a962a4e535324286ba25525569faa58fcec1b4892462611356c0c62af612314a77a8a11135685b5fa2440d5a50ac45ace240cf5284a6c5113b5a9d4b4704cc54c18f8454a58fab4fe2f50347c1378aaf4fa47d0352ab44b94aa10849f62acb5888cd1cf547c8ab2d4f1d))
(k 7 10 0x8a996a11378aab41963dcce7e3d451a953f153150f61227b7aa1252d4e3e22b090e2658f6f50e2a5a3b146091f5688fa76a55880b6a9a955b1f15a60bd54e22427689a94f544889a76a558ab43d422c92dc626a556a9e22c9)))
(k 6 8 0xbf232cb0cb9fa8ec516228ecb5e91117acb62be40fd4dae47eaccfe28cfd58b242fe8e648fe1967f4fc4451da3afd621fca3afd8ad5))))))
(br 95
(br 147
(br 106
(br 124
(k 7 12 0xe25b52a7c1865bcf62691052a7e32932928c8cd27c27248b0cb727d43139ea9c2f49d146a16189313a5e8a350b0e562841f5469d142a71425e94a4ea4d3f1510e1d5264e45388951cad861265e9b42962a8988aa4d7b4528d3ec51429685994e5288b50d149da5a0ea7d29692a39c8a114e2254b4513d968c329692a39592d2f44b43ecd53a27513491264e4ee5e85d0b33950cf5230b)
(br 129
(k 6 9 0xc14996eb10939d96660c04091a1a5cad4986d24c49d144486d22526915b8bd15a8929462a026d61ca42d8c18e9222926b24e5224d8b2f)
(br 94
(k 7 11 0x934fb0c22c25e369f48d1c48adc3161248a033528e809233f059a55628a8acc544face0213284c066b1d13e3166a9fcbcb489194a562547a9971d129a79314a89d2c596914066a4041ee6a5b93f65a46930b)
(k 7 10 0x5098a80c544986d1eaa55383e8db254056262c24276c14992d47c28d3a58860a3c80a8d273b4f8848a34ccb44899a52a5b3985cac36a6626ab126aa4ca495a924066b3b4f852a744e84ac756280cd56e294f540428d9a5290f2b18a265ea3d4c5284be1eb394aa033514a10e529347d2767280d2616b3))))
(br 124
(k 7 11 0x2c42dcc1858b923cb74845ca8e2a9d0d194939272c185824ca3a3c6ca3c9451b062aa50893a89ca556e0a59ca8cc10a6a465ab785b344268e24e3a5892d0934a94a9f85895474b111952413e7d2e526a3a3c56362448aa1a4f89548a756ebd0ea4997a0753bce49c8a51d64b2b618bd02da4d12c31265ea953e24c1b53652a7d82c5)
(br 133
(br 94
(k 7 10 0x1493d445ae4eb4f26a5d2925cc34688e22754a425ea9f26a4768a13f35ad84ecd6623d5670fa9f8a9453d48ad1c8093e27c7b48cd448572173353d522939f91d0b73ba44424b3ae5265bab41d5293d66a848ad58a7e9acb13f0f65ba2d221730d17294a433f5690d1097ad1c7aa4c17deab70b2618c58494d265eb35135425ea94a953f2f)
(k 6 10 0x3143153ea514a6299b2f2422725ca961aad21a4750d45852c35820eaf50434b6754fa95a20b32966ad113a4094d3a8d14c94b2123a52c359ab70cb8a88ac855a29aad14ac18690d2432f3058ab1))
(k 4 5 0x669015ea5c40cd194a945e9a315))))
(br 151
(br 106
(br 124
(k 6 10 0x13102550ebb8cb345364a49576294bd62c245b827e915167a9f538538bda3a7d8a18a3169a4e89d9ea1d771325a3161225b1966812311286722de8a8b10e53cfe270b)
(br 94
(k 6 10 0x10b44c4f95b1905f5b84893eb74ecc48ea124251d2f90b315862164ebd48f93a1d616a12c427e32245ea24612c5a485b93f1931484ac4334c70b4a91f0a18e9ea9d42d9697)
(k 7 10 0x4990f311fa5293b21d9a23f578ec645397629d268fc24276ada29fa6686295b4584c2c47e623f48fc763252429d5a8ec7e124ed0914f1d8891d4c4f523a7ac4447e624ce3a0dac54cdeb1903ea94895d9255898b099aa7c12aa52c44494abb439090ad84aec2c4958ecf43f526495494f884c94da1095da1c21d76a54aca51f4b8588fe0dac349ca489c7d6f03)))
(br 124
(k 7 11 0x16e950b73052b0b10e4f98258850a0725464d1948f33449d9e6c186a9485843a544489721cc14a844a654f0b52889a5422d230b5bb348e90912b1d498f3264cb434b928e95588899d44996e9512d86a945b8cb445473ad1616bd14a5e9214f84ee1aa52122170da2a7d8219a869d4a3af4848bd89a7d4643486a8aaf21acd21a4950d528874f93d5ec25e6c5)
(br 121
(k 7 12 0x13ad110d40b1414f1d608a74258a9f0c118647d72d17e90b21c85b459a9908ea55fa628c186ac433612476528f894bf6163364247453b153e24a96b15522771925b093344a52e25d3b1d6888e8b14da769709a66a4a4a85d98d72872128ea9c2e52e15f455654f0b86a948484b50d4650952b14ce23ab92620c64fcce3a9d27643612214815663ab114a24ca59d95e1026317cb961c2d2ebd)
(br 133
(br 94
(k 7 13 0x4fd3127c36cac42499172fd95a942953e0a50da48c65ea446273f4388708f27d4ac333d1c09d98a44ad458f52768993aa54fadc8989330c8993b56eab3f4882667e9d49da790ef5085a4b0c4fe8f134f852cecb90f6af03f6227b18e7f13568a3142fd0a531a5453dfa8692256ae65697)
(k 6 10 0xcd2b409752a8cad62aa4408978889729d4a9f10ed10cd90852ab4758685cc34ad1a2f510d8884b913214cb35161ea4354ad14fadc5c856a149514ac1868869ecfd14ac10c353ab58ab1))
(k 7 13 0xbd29c1425ca5d7ab10912b44f50d4895aa905d4b8a752a7d8a2948694acd11d13d31c4c99cee1ac15b8122c543d1c509092bd5a5551d5c91f7a85cc748e8994fbd53a28448ae4ad588912129f03ea435961a122b49f7ad6c9f9225695b4fc4d8a9723a7a8a1a49722aaf59484893ef528eb94e889d1c3e9224084893f4913f133da5c44e8e8762a957b11)))))
(br 121
(br 94
(k 7 11 0xb91b44d93a335263f480b368e2e56f3115e274a311e67126b75cc546285ca756ea511d569a209d9aa433b8c8cda48cd65949464b12752a276aca6aaf13654d3548c7434b360210ba2a62fd10b4993109b2b8c6851cd3b350b1276a695c742147d498791cd3a58c557297)
(k 7 11 0x23acd1728eac429c974d8811829366b5442cb14b826c736acc51d53a945296e2165ba6485a959b210c14d91d13a4d63a9db54b713626ad526b1d39a9d4a9f11d12b8eae54a62aa4628992de3a4741dcb785a659a3342752e5bc754ad1))
(br 133
(k 7 12 0x18b1132cfd066a3a9319a5ccd52e1223b8ceb30cea519632e762e55e28a48cfe26978882e66252d1c524b9172cb258575794789a5dfabd0675280f73b264a5478a551d1c975984793149d849f9ec518a3a3acc7a9016693f48a5d7ad50cd9a8224954cb364214af5044a64a59cb344d532fd688914c448b548996627d4b110b9968f52e66a1225ca74529232998bf57ab7)
(br 106
(k 7 10 0x1cd3b40c1227b2ae6da387309165ced2ebd0a77a8a78e85289ca33358e8a317a9188a5e765149fbf4898a33f63a7d0a39d9450e6fd25c538fd4499e52a511246d2e1ea7e97b119fa468e9f0895289489d276899aa949db356657c4884b8ff5352ca60633498a457ab7)
(k 6 8 0x11d65a5c3d4a2ae62a4ec38972735293b0f67332d2f471133d4910cea5a3851cec48b2d134ba7c22aad2a5722cd9a2e48aced131224f8a5455358ea757ab7))))))
(br 91
(br 143
(br 106
(k 7 12 0x224a527a112a7519312952af5262255ea224b10fd58a854a9f0fe4e8d22a4c91a5461fc8909da0c9f44a8c47632b10a72c47ea25064ec8c9fb294fd254a0899aced9ab326260966284ad3d428d135095a2752b314888cacd9abd0c1252b3898599a52a3d513475226684755a631624a81fe267ea24b15981fd129556ca54b03)
(br 121
(k 7 11 0x2b2957eb442563a4d49598af44857aaf0224b14abf44a95b1590844bf5a213b3512b1d14613b3590cc45689aa8d218cc557ab903f6b28b2a64213ebb2322ee42ad13ab95e91d68a942955a225723249726a892952a14598ae57a12a4b535449822254b0b12e60c05a2cd)
(br 136
(k 7 11 0xf50a551ae4cd115568892951524a8aab452a2af511556aa572132ad2959b2104690afd5c91d5282e66a9da8dea19c5113b3b66acc44c5da94f55082ecf289a94af27d5a0ca569517aa4c8ea3256dea9d1eb155c91322ab933596bd)
(br 133
(br 94
(k 6 9 0x48490a269112e59b3424448a3d66344cd3d583571062e52e14aad26a7aae5163d53f2f12a14fa4a95422bca5568cd68931193351534aca5ea4d53126a1927b22cca7aa7498a4d72fd)
(k 7 10 0xb92941fa4aacdea06f4cbf57266cd412a59a657214aad2e452897294ea1fa8929532952cd9b2109ca64899d54a4741d5224c5925752d4fcbd397a849c74a508b529d44d52126b39459353ba659a12a9cc74244f559b24609d41ea5c87566cd5122558259a65fad1))
(k 5 6 0x4bccd05faba548ab448acd4669320db2f5e9663d58303)))))
(br 151
(br 133
(br 79
(k 6 9 0x112c92c46194a51020d5e509754a75042c4da2fd1a21d493cd5422752a254ad578bb344ad52af46087ed443ad142761a9ac9d7a0ba4aa4425b2926512a33f5a2f5)
(br 69
(k 7 11 0x21df2d50877cb3466c343261af51f22254f7e8757a8911553d54a751f2c95e8529d42c4a52890e294eb390ea2757ac986ae44ecbd5c99a324a522264a24b11726694a294c97a944668b9529d42e4eabd86ab45289908742c4dfa14b3b1f2304894c94b2d6685da64ad2957a132893044b55d1130d9ca95ead1)
(k 7 9 0x4659b211622955a30592288c93ac341424aa45aa2ec1fd2a9966be43d5425c8b949af44345caf4264a1a6982d13a87eb447cb542555ebd1324492a2554e26443a55a2cd5d8cd32cf521a7c97ab90af5e9317ab45924f)))
(br 124
(br 94
(k 5 7 0x424659a31d0d5489729d0ca6a91321d2a25441a9542227452262bc878e91d0f33d84a55a2bb)
(k 7 10 0x46652a108b51c4b69ea398d62b93442e4aaa1d621a28910a2dac46896287528912948eae53a058b2d2a68a1e7b0d112899295092710f091254693a2869a32e522467b1353b549e89e88f8ca5532226895888ecd4113479a89910a63aaac572053d2acb8ca2699688b913a58c349092784a2624c8586a245da1a26499a44bb65c642161a0d531c4d1220665c7465c65134acf54ecd))
(k 7 11 0x10d60a9c29e06ad2e456c4cb34ad5db446895a2e53a58865a062546d7aa9c688cb2f52abb98982c909dc35727a8ad2c42e4ad86b34485ea284b94e8ad5daf52e434a10b18697aad05497b1d4e856a2d62b95285299a7ac344354a7aa84b960c44474bb3190e224a1142a530cf54f8910bef511d50a748c95abb5e809189a74b1a6a24474c33067a449ea13ea558a84496124a6264a52e1772952ab606d5)))
(br 133
(br 79
(k 6 10 0xb3a425d2431d68a9490ab4324b1294759c8a508952b469b0d0a39c9820eaa692a9129a6084d54a42d3512a368bd4909ea13d48a84d112152ab4f5a6852a84ad345e6bd)
(k 7 11 0x344435624eacc5c9a24ea1a6ad242e61a324cd1934929b0d27566534529827568bd46594268850972a320d7a1aaa10cd44b44ee334f5355291aa7ad34bd17a2c9229d5997c438ad61922354bd09568a94909e68e94d86890d357ab914d86bd51627468a94ad18264a1a4a90ef514a43b5480935254f548af5668f0cd6588ac855a1d44a8f92429966a25a2af))
(br 124
(k 7 10 0x799a2a53542bda26a89f1a2af8aa4c4a53e5e99a488bd355424750d17a29b192254f79c55729d1194359a5084294796d3caf5cac444a7a8689eb54cd1930da48c929464c34d5093215039eb351e2748ca944ab553ea7)
(k 7 12 0x89a1222d0129d0948a3c425229f1ea1624ea7cad52acc8a853bd6133515a4793e36893a2844d12ad32c7a93d4492a50a7c276268f48c0c2e5622ce022e4d109f50b562a4f4cd03d5833d64a9c3292a61ac459983018684aa4c122d59e99b0129c3555a4f95eb18190115a4a89553acc56c5494a0252a2ac390c748a82f573159a860c05a22630115a09332d169d15ead5c849abc23d5ab95ec5642f3)))))
(br 87
(br 143
(br 121
(k 7 10 0x9ab34456b229d26b12160e2566166729d8aa5056c55920674aa94b162aa49a9358a93f4d428e6aa593a7c5162a13b90c564e0f283404564f2954b84d64f312c25692b51c5488a6a26a8ac84514cacd4991558a5d7211993a94518519c4c9a293593c558abd)
(br 133
(k 7 12 0x12e3d94665b144fbf40b351b454a13e59b2ca3222659614e51159cf58a146b3344548ad59c4468cbdea28d9a0574c87a9d53b44b449e84498b451fd3e4f4cd2b8a50ae99ab8a52654eb37eb2427d4a13ead4b828d8aa50ae33acc1ed8a122f5475724bd134855a97888b91ecb31ea56a9444cae5296757047ae4ad2b93e52495ae4ad97a5dfabd)
(k 6 10 0x8a94a4bc3d65eb92b52e9322a5987b25f1b162a9a5e97628c556a7c888fd32c242ad9b85eb1416152cde42ad9dc453e4c45e8ad4f93768a965ec9)))
(br 121
(k 7 11 0x8aa5427429e42ad8ab24256a5859f2cd10b528b1216a5051c552614fa2ad28185cd53e216a5163155481e4953353d85d1427cae3353d28b1529a9ec65261f4b1334a292b3d8596c30cee1099eca4a54fa8df2c512a3a8a30c94649549c862a14624e43158081d6428e93f25e6b0b10b12a8c95a93908934ad47155c8a5232f928a53c9f51c558abd)
(br 133
(k 7 10 0x10d18a66c840eb0da290d075adb154533642c913e224a56896627d6221a2958a9f1ea9889f52b4462acd9216668b3427c7761b15f2a32422f52227a86b4592324bd4855a1ea28d7ad10a5238be7cb142f4a2b261a32642ad4fcbc3b851cd444c853e1153a9dc3167ea913ad115a62acc4553a27256ca53b62a7d92cb)
(k 7 9 0x1152c43352156a4d2f15a688d14b8ad3454a0c990ab429493908a527546d18ab0c21a8aa4d8a0a38ab2427d26c592866a9c5e84ea8e2ad113521ac913f250cd84a1b3951b1586334bd4a4236c923224e1a436369f51b165ef9))))
(br 121
(k 6 10 0x12ad5314b914a23a4e992d5162454fd4752aa5608c11194aa958a5ccac8a8ad2554a0ad8ab248a9faa52a57321)
(br 106
(k 7 11 0x60a6460ca40eacd3f51d60cbc489ea4c49e8738eb065ea91ea66a624e49911f295283a932f52944cb341b4fd398649d4997a94a6f6086d12a56d144fd924fd82f5262254b19fa45521cc64bd4a51eaa312d84a4eb10fd4c86498d29a4c4c31b35670b27e1224dc6c325221fb1b52d1d1d4a848b2d624c47ab047ea8a2ecc99a962a52623f5829b44e5e9f)
(k 7 12 0x1462955a2953d6089ec4d0965b14569826593259b3414b218999afd0f55481372f60c0e3a0fa978a989bd44a91e658ad1eac106095b0394a965f1d4f8a5042431a45673d6595ac515a25ead3052a30566cd089296264f8cd1331359bf4569822b4fd12ac14f91130552444c1226fd59bd616c9)))))))))
(br 121
(br 95
(br 143
(br 102
(br 104
(br 82
(k 5 7 0x25b5916e4dca51d11292c341a58a1a49f2dd13050891ad6e19ca324c5b9fd2a1fe6f0b)
(k 7 10 0x51a0432d3940cd4404cbabc1465a5c2563a28d0d3f66a1968982b044da3a23a2ba6c2593693818a313d9487f28e6a890958e87f12aa39ab061612626d1251e4aa3033935aba8d124bae60a990939891b26cb4b2cb93f5050b2348935cc052ebd13b32c9fc2d321ad014b84a8d61fc6b85a658242c81a1729206594518ff3585a6458c51cecae1fca3858cb4fc1512b7))
(br 139
(k 7 10 0x222a5159529730d102126c18e97a6ac0427c809fe9e264bd24c4b8fea5036cfd264052f6325849a5c4aa955f0b12e4c8434fe4ba04185261326321a4b3f92e95528304ef4f095609cd3ebb112609326a97a27c254f244c354a9b)
(br 76
(k 5 8 0x13d9aa7c2e52ebd06d5b92f2116e5ec144f983111319a96f03)
(k 7 13 0x33d0535467af40ea40c359e1e465a253e0f25ca5c1a546cf5e903157449829f2f44d946cf182679034344e93f0544adcdf410c52f62231465a24bd8280b730a260a9f3545c92ebd80882a249713b2ec979aa22c12f49d8955d936222772849726d72cf294b786ccc43503349aa40c955b81a51d86a554a4a4444a594a842952a62911509a4529e44ee0a94a253f25))))
(br 92
(br 94
(br 104
(k 5 8 0x8b8da9b2743f6a24ecc41147d13265215264744ee1a7ecd53a9703d90a974991d4353aa5)
(br 139
(k 6 7 0x4fd3113aa521b151fa9891d21a8ea754a8acac264b1a29359894f1b44d6c66b9f88ea4c1d49e831ed4b0b)
(k 7 12 0x16f050b7828b78aa6b0101ed4a979dc3426eae32d6e4046d4c45bc544e936cfa09bc15e4ba4c488dab19fa626784bb2e2a126cb1973b998b133e9e7d20629e9d9a8b12744db3dfa8a82156f15256445159f93a976584feb210acf5bc749fa63050b1d3c368f75d9886b1ec244f6939f8912159f3507b3090a28c25a5c428f74736c560299)))
(br 82
(k 7 10 0x8b899262a70db1781c744abf410a6b26d4e2dc449371712e25e2e7d5483392e5bccc2c52e5bc9425e1625d764dc5d2b0d09fcd410a9320a894dd144b96f3b09d9c82da6d774fd0b598688b9175187b4ba4c8ba763ad1)
(k 7 12 0x29cea1bd2b0d1531115226d2b051520cb4ee1a9d0eaad0cf2167537a54d18e84ec3429d3aa909dd04de9507ea24754ab460ab720a2150529e42cd49a9b5fa0893babd0504d9eca7c2e6a33cbb8ebf52a112a30b74d51209b9ee6a9b428259834f0ca92c753afd68a642b68a6789d8a91d2755916e8933c5b9b6064343b99e4ba2efd454829fb4711245e2a931264badd2ab1)))
(br 87
(k 7 11 0x2248b9ec9290d0e295538254fe498f6bb0a3968a7a2c2e2ea50c5988ad21695c760228a8122ea581818d4e8ba044854e0ff2d474a18ba062c48bb15faa54ab543d9010f254c5497a08529c48aa54a3898d1cf61ed2f014c91525c869fa8091d5162a1bc8e92d4b2b1064c4f620c7b52c2e2ebd)
(br 82
(br 157
(k 5 9 0x24a9bb1488a0abd07b30483182952de6692c3413f3d934712de0a4de1ad1)
(br 142
(k 6 9 0xa7c2c4d95385af44b89b2169553cac33d3256d2e5b8a79b4a7bf54f031761b43a962952f5fa58d4f85c5c9990b8b84accc9b92b1712b8c8959ca9d830d04c8d29b5389914e918589cc2d46d1)
(k 7 10 0xfd22a4e9fa45d3585af4a7851d2953cadfa4f94f58c1a68a96a562ed510b9597a818a999a4a20a85cac4ace68594f5d92527537035392518292a6c1265392e8a51c2e2ec524a17b2d8589f24a53d4d0b2f60ad1)))
(br 77
(k 7 10 0x12b050a74a93a13e4b94e9582b449a8a782b14242809faa72fb174a8a74044c93553bf53ed51fa9a89ac04688d19abf66e1f4d14b89f8998ac062ebd13a4ed2a2027ea9c9b94e9f08180c5c6088ba052f036a8405333719e97203175e860a9c9f24c9d01d5969d4baf5a31d)
(k 6 10 0x9b96e8bc34548b74cc0432d6f31196808cb277014c9012c70b8ba5c3aa6a4a85ba6602cf17a8193309f4ca5c4cab33f09f4c94ecf80b5429e0a25d6e4e8808ea7b1962dd3b80a5d7ad1))))))
(br 134
(br 139
(br 133
(br 94
(k 7 13 0x24d352c6972725f1063e4feb187fa78409e4b287b28d8a4e9a49cbe4be0753d9277714b8c83fdce725f8ea94358b19ad2e075a294b770ba5296f4f419631474f146a53d94d544a592b1d0962f95f5ad6329b673ed1526b90509ec971a2a59c87b0d649a5d722749507f4aa95f2cd23a2952f9895f958a51227ba7abc2e62a2c6694b8a30a641946974084e86b48a0c2b522409fd4ac3)
(br 82
(k 7 13 0x2e4224956687ca55824753168937042982d131ea33118b0f242a1e6f455c8639f2b9a4a4c0ff51595a24cc3da4448a1c43b1d8a2326d3063a6193927359668951b4c75ca849b840924a11a58a7c820c7f68d65860d35914660be59b2d153988a994683a7a562559aaf)
(k 6 10 0x62b0c42a722bed260b341a24a9a59a1d57218266da46692a3ad954257c74126955c8b9102c5619311224e92b2d2bd9af9048d65862bc4aadc4aa4d72b1)))
(br 138
(k 7 10 0x186c518a5cbe41766a24c40abca1ac8a2caca2c95f212650c2496be582176a11f2935ca94564a5618b2949b3ccc2eab32b84899adc2168a4aa4d72b11522a5360f27f0f293578813e441a02a9618810a69fd024d14240a9420c95498a315aa512aaf3f9e612097bf53a6b09d358f64dccc4c49b9794b29b2ba2a4d72bd)
(br 128
(k 6 8 0x4aadd724ac5bcfd316685ba15831d0c3a68ad16e49a14955c91d60ac4aca3a9a88ea127fa68127599bc6c9acad2e0d21a4ff6b05d0f62e4c2854dcfe62bd)
(br 153
(k 7 11 0x14960b344e96e2754213ac1334b949c74315871121227e85255721265bc2582b118a13661ac4f630c40a229b19a619369d4baf45ca122ca933343158309172c39a85ca4c6297284a869a2e45187518e4ad5d729305db054e58972a18e8a6cc4418fec316598a3a26c835ca757a21c35b0c21ece5ae6e9b2ee22a5)
(k 7 13 0x85518a13faf410aa34d9f30910249962af09b49b3420c7f5e89d7ca6a5144d94e7f409373e54588b0c4d9064395915ebb9366910e2f5367b2c495a6ef91a240912c33f9773e51106b3c912a3498c153a9426d8a224a126ec1668b9588409ecf910244b349aa6253a6ec12e54abb)))))
(br 151
(br 82
(br 133
(k 6 10 0x57481972870832e5499d8a1a7ccc418835c84199a5eda4a3172979bb0c819031b4aca15724ed8e186a790f6931e6ed109120cce4b50316598869aca15a224ca140c696086d31d72a7)
(k 7 11 0x4ec4b89f43c2428441ae52ec3236a70b9a78429429f23b43176426369dd9d0e2ec358cf2c5365dd9d2e26c1a24fa14a1a7c6cbb5394f4ed8f330af92883608932857208384af433cbb509264257ab94b825cecb96383cabc31e12c12e54f15))
(br 94
(k 7 10 0xf9212c52125cb3c24df2344c38590967cdc334b92c418d72939993310a9ac2420cb9ac9372e66ac3678af126b910254972c31963195908b4595c262a2bd3314d418a48635cd9d379ab0e16972168a9155ca9e13b49ae6663143ec5612c7)
(k 7 11 0x13d53c745dc2432d3ad108553a12c51768e9f24d427596979989b996f985b341730b29c53b160a33442e6e53b1502c30a78ea1229d090a140b0d8a254f91f210ea140c953acd421d2a935c827d125cc1449be42554630d0950a059acf21226e53b0d8a0c74aae49994f1d2668a8f94552a1f33d62c25261b456b1c8599e49a5418f1514242b3e1219ea761b16b2b1)))
(br 155
(br 133
(br 97
(k 7 10 0x266a91b44082ecd5f2d10eaad10a8e8cf8889d7cb344e94528b117c89d13e851fca36794520511293354baf42157a3e6b2152bd1a45d2166a22429e6b311524790acf3e5020a928d134513a54946274a37cd6622c50d1478752253e206d13f85e9a28f17a3148988a0c95a8c629129f338a9244a1142cd06d41ae52e2851121435c0d4ea5)
(k 7 12 0x2e4cd14f5e8a13e51109d2550e49ac4a2a66a7af57219f113e428d9e7caf59a474206c143d3d4a7d04666a8eb054a2dcb118ea55ca9c4743053ef9668c519a5c9ecf95e8aca72cd20620c931265b93e5f53c81a1e33310b6ab2b2c64fe5347f4391963cec11936d94752769a595829cc754ad1))
(br 141
(br 103
(k 7 11 0x53b14bd12a5ec744d53e9da3aa5095294bda78a5254bd9587c9624ecea9d2f4aca6a953bae430899af4f93eb347c98a27d4a174c52944f8ee855ec242e8da52888a84a566881295112233328c529fd8a27c9593e97152509dd7ac3)
(k 7 11 0x1624fa943353e61829d02c18e97a30c30cea244fd42d3484b05633d17a05330c254aa0a222c481142b710e4da4d112f42e5265097a88a963b331f25e9333444fa9d3b529113e4a566827e6aa53e61221c0ec83ac94d3e6de5714aa71623e62229d02529fc204a5a6a233361b1431586848931875921261a5d7a1d485254d13345bb04498c34baf63b01))
(br 149
(k 7 11 0x1f2cd21254cf96894ea51127c8a752b0c84850be5861f2c358909212b11f2c353cf4a697a17a5898281182938e85897b1d52a23330c18e881618a730d62565355ec044ccfa5e94a55d214cc9529412f454ccfabd5c8889414cd7a28df27d66881162c526a8ea94518ba26a6142af612544314bd518a52c4bd3fa8b6f17a88ccd86cf)
(k 5 10 0x58aee4fa94c30c352a6a88a6c52a1261cec5892552aec30e225e90958cf45897b01))))
(k 7 13 0xde9512a6297a9b182254c109dd2582972de6692a94284fa22549998692264acd2ce2229d85a5642ca7c6cab852a1c97a2cacfa2dc20cee4b90e88d9d1b23a5ea232b99895a1c4ee0695a5cb792ae4548a9334445034eae50e042ac506bd0d2428691f48da56855e87320d4ab94bb0c126b95e8b90c1499f5624553352858ae4126bd29573330b952b4616c7))))
(br 128
(br 139
(br 94
(k 7 12 0xa7ce42e4a9aa98a50cdc2157262943350a1243556683da9ea11363995e548fe36d563b3f11b7ea6a23646c733591b50cdc50cae3a971022044da84d2554378d63fdacb710a4ca4e3a0fe6926485d544d8498ff092e4bf6b13642d733f9acc4186849734b9aa664fd4f1332992a3fc6e622e4993f65715)
(br 106
(k 7 10 0x262ad08156b0c205461ad5acd21221c9b1ad318e99a850c1379374fd029ac0c26281618c10f64dd2b26d2e811828ccd63a07f9c9128ea059aa102655b316384ccc52a4e44ecd52b1765269e9589d15a4e99a7fb9cc502af)
(k 6 12 0xb923a285820d61428acd50a1430b4752a990359426d4291516e4cc752ab15cbf440c928958ecc572ad08aa058630d62c513e5b93125435ab4c54082052a5c983550934acc42ecc340a863acd)))
(br 155
(br 142
(k 6 11 0x5b942874ca544c8176ae994aae4d10935cab44253e23da2cd0a75098e2149314e61a853ed513523e765b867d3d724d9358484ba3da24ac8126267cd586bd)
(k 7 10 0x35426636bd081ac5fa4d57ab9033e33356291b15b036a890d5531232c52b298a421034d8cb5467a43355eb0c6289f40c4fd3463a06ad6a811e818cb54a68d567cd57b0902dd87033461642d0948484ab3036a825d310d550b3d8612f55688d584c6d7acd))
(k 7 11 0x2122848f61af410ec3629aa668cd1626ac24418fe0cea14789892d2ec35ecac6a97a04da6542d505ba4532bd8e899092a3b037ea549591512e5bc7532bd5c86a93e81c959a4545897ab917a68932264d1ac8a12e4af49c744c8bd5c832c935c90e57a64d18ec2d8f3f)))
(br 140
(br 139
(br 98
(k 7 12 0x1252245da5653e16a529e102d524a5d95be4516163f4f6041aa481a2c445ebf4515070b52925256fd0a53f8a53c95251d15f2c310b968614d4b13558309085c0e6a14257c2c60c0c8590baccb54a7c82f8a52bd2a26a5f3e5070b5e8bd4b5ab31)
(br 106
(k 7 10 0xf940d33052bf533958fd4cd36a710352860a04a525aa6d1e12b11f24b612424a58184c6a28125498be55ebb04bc0cbd21e120f935a632d26e35c0c8ea854a3e44e95a50a042852ebd12d28502a56193114a989457cd3d5f0b)
(k 7 11 0x36ae44994b5089368a072917658ccc4a93740cfa2546d26ec75087f1a49340c53cfea1689035cc2c88903024e6250a95830b8eab47c8750a194a5429cbb50a95821ec175f32b12a5454abb4cd72fd14d25630e5af9588595324c40e663653f8ea1c53aa50b92769a52890a7663350a6cdd2e5454f24c9d988a9a97372d21ad3a52cff4f52c7616bd)))
(br 151
(br 132
(k 7 10 0x2c44493e9591d0a15cc558e68a9496863a84af13e63cb66a14ac758b1412a3e98b354f885cb45694b3b12b42d4aaf15acb63b54535aa4f66a256970a12a297959fe2a45562173153543e8991f6ce0993c902c350cd59e25642e6a670d59acdd8a4d49aa94b115e20cfa1f573150958a93552b158ebd)
(k 7 11 0x7d17aa52765294f5eae4639a25e9154b4d19d8a71f2d5132bd0d553b1d5e29e68af5723149aa7c52b4413759e6aa5338a513a3fcc52ebd61c2c2c58e254a57c8cf5e8d1041a958a8a8adacf596792ebd6186a98af9062b1d4a14e57b1daa354a57cd5c8a9572b6c362af66233cd10a53193ef931c6acae3afd))
(br 155
(br 98
(k 7 12 0x5397b03054da32d859353e50b216d11fa6095aa78192d49485b4676a50a59a852cd552295a21464fa957a4b46794aa2cd4968a50bacf5166aa914a4b5595159ebd8882766a92c6c549468897b457c8bd145888a927e6a891454d8bd2753e478bd29c9d3fbe44793e53a9606c30ba06d184699d8951b5432b40d4a19f595e84a8a563a072d2f5aa217034b444b546aaf66b09)
(br 106
(k 6 9 0x18f0b26c4ad2a6388e94ec785829e5b0b7ca06a512d4e92d5294219ea325d7a08152c2e06c303eb3c5396295958b10b19d9494b54a43c2d8e33c3eac57a5345694d52c2e0709)
(br 94
(k 7 12 0x3f42e4c312b094b9f2b10fa688a6d153584868945a7cd5721a36524c9d4253b1a23a93b351539c8ea3453a2dcd1b28752753f1d528f90759aa5c388fa268ea2752e4fa95870b2164d49b26ab9216a54c8529450ff4b9ac2d861f4a54d612cf)
(k 6 10 0x99c443e93e1f49f25656284b9638b294e4ecb493153b29534898ea168c2c81a222baa52172b8eab48e8f940d4a475a2444990856392ab120663a9433d2a52be572fd))))
(k 5 8 0x5eae4142d5276c57c97ac31355ec242f69e618c32f622162c5162618b16aaf6132b))))
(br 104
(br 146
(k 7 10 0x1312ed3e18f1d49cbc989f22e51d5dbf430df2264f98ea7442576137177172de53034ca0acd20a14210e4bb365f091270509729cc797a6e274498fecd8bc0e52a520a84850be58610e4ed8e9699a206f94b4cd9bc247cc5d4ac5)
(k 7 12 0x11d52c1428e0a4266e294f98bb3481a2e9d04c92652c748ecf60a7ea9c2663a264f961895828a11264d50e4b5464741968760cd5429926e8ba7d9a0a33f92d7cc5d7a0ff3506b21cac9fe2e1313fc5e6acd19a4ee424fd8f051721f4a19b85ecce2f1d52c2c6693761937528bd2949b94acd14a4dd7b0914e1f3099bb0e362f43065a10b60cb612a53e62ec5))
(k 5 7 0x2ed152dc819f2126fd2b58eb11114f8992de06cd0f931e0a1f22b4b163cbe124de06d5))))))
(br 101
(br 99
(br 92
(k 6 8 0x9927e232bd97a4c8693211997a4d7b0b082a3c35cfd7b01097c251e119979bc4665e82a3d52c508b9f81f3059288c9ee1a939788d2464362a9514792b155eb1)
(br 87
(k 6 9 0x246b116315162254b153c6423a991f56216250c7448d627d2b64f0121a3e4b143511928a28fb1510f09213190a1235f229d630d979052468aac485c2482a6a416224468f2529e4ec5)
(br 132
(k 7 10 0x162ad09f58af458b545495a5e8bd21d3e3e492a1b2310e9f58b1450880b54c5285623554e152d5202bd478ad2f41f5622c602d512a4f4ad58a0ac54fc9c4356225268aac992c55a2c44a8a947c541ce2b0d5e8a914ead246b11525e95a58c65aa047c54e6bd17a56b54829f209339aa4ad6a9153e52358c9448c5095a735e84f526731828758c358b2f)
(k 6 8 0x13580af45ea1624ab188b1411f0b80b544350b4057a0d658c05aa12aab354c112a093206033f6aac50f1d))))
(br 91
(br 143
(br 102
(br 104
(k 6 9 0x86d045c885a6495acc742b495858b926449ab60b3113e2e5054989105f49ab49f80c8c5e84cd149f828b90eaad80a5c27b29263358587f5043fc2d3228aadc847f11e3fc0c3fa7e0a89)
(k 7 10 0x1c425cd23c90b4ca54436661e4b92c64a6521a21a79216994a8bd1170d163035ccf41565cc057b4f04cc96222043fa648b8289f4945ca2e1a1024a9053c9734116325098d052536a6606ad1328290107f2673156d3f05908990ada29d4484de954144a9314f92758d3227d6258d2782c960689))
(k 7 13 0x3f52ad124225d2abd0ad54abc2c64a549052646f4a86f2424a89d25e0a995e90d0975e901569314e9122762b211fa86a54818ad0d69d4b90344c1456a46434958a912b14589289364a3aad21690af47ea540be93918934b8fd44c15a2b9))
(k 6 9 0x4450910358b346893390c1490c54569155ec642e5a210554a06b94e84955f2108ecfcd6d15689aa7eb90d19aa2b210d147c157a13f2521292c0c45a12bd20a4489f4bb459b01))
(br 87
(br 143
(k 7 10 0x66a642b5321132192aa419b354fa06254c5206d5090a7d12cda0a4a6720a8a882cc490c568222490c553241482aa50309527d132192c9c8295a40505485aa66886b2480b544a8952b480a0a90a253ecda08275926aaa4a293a90844cd51166a7e4a9709720aa96a856c144bc342b4d515b054b9218aaa592a7)
(k 6 10 0x54c049291162a022a48132499858c53554f4522a13584b153e1352660b010a3ac62b255496c0b181c05aa42c54a06a762a444c90129a8aac64a2744547792ab485a2a80b554f21))
(k 7 9 0xc53545692a6a9631d0c98291115a4e8db0560858aa49f4862a25448d2ad113a4ab04b18e88e86f6488d3258b0323a468956abf42068160840c0cd54e8ad152d590895116549f4458fe3cab49d64c16629b))))
(br 104
(br 99
(br 83
(k 7 11 0x9795c141570356c741c4c14952a3255a2350512a56aad8b0920a2b592b926a215fa29e97c0c853055ac320642496c2c8592d84cbd8a1254ad294ac25030939bc2e3a42c56cc353c56e9ec51870b979ae1a29f0d18642cc593cae0aa5)
(k 7 11 0x1374ac2951f0508ea961a2e4618eaad0c32e6b22bb2f17243cfe764fe3a24c84a7e939727582a96570b0b90995cbf52a13e3f89f95a0c6b06b968c381a3d5b0109a9f33723cab8484b66e4b65f0925a06993d6493cd6570b21293c141a60a56e5e21c1a676a39bc354ac5))
(br 91
(br 143
(br 102
(br 53
(k 7 10 0x1768dcd51d23a52c345692556d3211a5f25c8eb057250456cee8d448ad26577050955594620b5b449054748ea344aaf52e4144aca44ac7583011320be754a8b92566207f4aa651228c475354f572992558214f3fa554b0b)
(k 7 10 0x9311d4a52aab2169909128c952f90b11a4aaac4c9b5262b491234955dcc411b3514580ca5765184b682256ca0e75b9ac2d3222c5cc2ca327e0a8908dcd45c92b1d7e8898692947602234a308980a7c9982b048d95629482a2d1225c82a260217b0d2528e834a557b010bf030892664a8089f2fc15768f))
(br 82
(k 6 8 0x11d0909ae6a1d47f28e3b0b0899d9470d11d5388929e22e767f04ac9d1623c7f9f9ac28f03988ad93a9e1705)
(br 92
(k 7 13 0x24253d050110b9ec748e835a2c9764c3442cd6146458de33a250b4a8932c6a79aca74686090b35a563a23451a1592fd05197d2623afd11d4bc0498c2cd6bd1820fd46b048f12a4690a5f4982b4bd93d048d2b71d28aa0860d3d215151a8ec044fd830b3588d48cc15390b10b42bf4818a919d210cefd3ba351305)
(k 5 8 0x2f90b5391305216569462173d0757e86925e0285d652a2ec8f29c3a97a2b6525f25e0b1d))))
(k 6 9 0x4695a5e82f5569766c04142a50febd172439470d8588ebf4bd08eb053ecd4360217a66c050b47cdc21d2150a064955a3e42169eb930dfa53cc32b485a961a40ca124a52ab4818c180c164ea7))
(br 83
(br 143
(br 82
(k 6 8 0x96b145cc748ec2c53c55d157290c34568e24a4349330b608acd1430c750b10d2b517215c834a4f2d4344587f85ab59305)
(k 7 10 0x9510540ab49f264c512d3160ac912a1fa82cc5323f51d0ad4fc158220b316284bd8a06996b14ad82cc5929b098a47254749abf51a2471d060d3d3a428a38ebf53201e4a3a2c8d5b0d11a28a8d448ad06b17e8a9ea3646fd6484c92325d92ad0be8ea4e448939894529e7191a360ab9))
(k 7 10 0x142285291430b4ab0426251b05268190192ab47c84aa1d82234214de9924ac95c8c110af961bf4608ad5c9351f32d618ad4b5921870b085a157260a1d4b0d0f91f3314d88d3e47cb26124d48132451be58621c9d12a43a4450925819fd4ac5))
(k 7 10 0x10b86a941470b52af4254872368597aa352b148d93529616c321221b0b528a56186194b0b4057a30c1825b43946a562cac5692b668bd24acd5d90d494fd21a7ea1c5e9f27ea542961a7cb358a2b44a982c523a47642bd12660885254c15eb36029b0c112e60aac4b858e6afd40582bb668529831d14a9285ec8c9ab05fa48cc180b35371f))))
(br 98
(br 143
(br 83
(br 92
(k 6 8 0x10d20626e1aa52064ac9b53e1ac904dc8e1aa30aea2d9e7e9331827786953050fd8a84adfaa5116cf27a929b60622a2159e7714a9b2461dc8b6488b52d3e1ab1)
(br 147
(k 6 11 0x9b64c142459e52c2c2766a6a992588192951e522cf296168884fa74791822759ea926267b260b2b2526486d829820c94a8714960a22d6291678b10e264c154b03)
(k 7 11 0x29452aec40d0d409528a99e2a452c36565db245886acad194a8812a47e8e2248e651a559f0b11a8289aa05058195204995a54a96a9032a5923f5352347eb54559aa81953050a98289541606c94d89284dd65fb03119a2917968a7cb414d924dc9606029c2e9f5907194cadfa95096a668b958559c60615b0364c154b31)))
(br 103
(br 77
(k 7 10 0x19b11064a54b15c8b166c342a4cd0de45ae67e182184bab999c144352a4c60a66931334c24042a60b31334fb570bd336023362219a9da2e1b3726a334c9a0a4a2f4b133622254a093592aa44cd7264af60b27)
(k 7 12 0x8291925617c6f15d168f51af4b108b4949d91683338a32168b20b332072593a944587ea5495953053bae45290d5189395926692c44eeb14fb3485885c0cce404fd4145b3b8670b6405114152277a08436768d9de4aaf))
(br 87
(br 139
(k 7 12 0x58cfd150ab2f6468a88acad46234c91232d9927d4ad0b58828d931514b0b4188aa46b10d54a9235896c2a4818ab253745136858bb26c4e91a6a97b011423b8d52fc2d2a256bd12d41c2d4731094a05564484a9032325258a2536cd)
(k 7 11 0x1bc9f0d52f481b26628a8fd1fb0540d4a6717a3f5156a828dab012630b9a8952a455cfd4090b37d2455ae60a3f5011123f4f705649dc44a6228ccd88866cc43bc8e02224174ee96a4f31828a38a8672169fa2b270952d9222f523455467737d042261a549aa48d6248c54c4441663354f8a928b0d6489fc168e16982aa448c0e4f25))
(k 6 11 0x51c2c9ba021aabb182a52f5014aa6c22481988ab2ed824a44a50331149888a4a4b119492958c8c58a242c48194912a508d2c4a52c711a4a0223461293119bb0536cd))))
(br 103
(br 134
(br 155
(br 97
(k 6 9 0x2b22a622874bccd13e5394a215622c52f54d142a453a15622959b3314a17a88974a5589fc2c4bdac843aa66a2a622528a54794ea3)
(br 83
(k 6 10 0x4643e50a51a6c4d8752367a31d4524c49a94c93c842a6d0b4ad1b4386b46d62b90854d84288d358854d8f943d5e5608d3898242d5e3709)
(k 7 12 0xa51334dae4cd1525e94a2925e8b7c8d2ba29237ea669b11a5e96252b1d72222b929428c5d4d8eeb166a2c2a5264f858a7c4ed0ea3116a541850af44ecba6497aa909faca5ea54783054a9f1627710a15d46bd042a1ede326668b0a97c99227d4a24677588b10eaa30ea5d5e8dd3709)))
(k 7 14 0x9794ac72361055c86130e374f4389da2cc313e45d3e5e9b11e0ee8b1115cb0e7e1b4514b6444db3f0b9266610c92f5115ca2d365155e162549b58677b3887426ae1094965ea509790ea14193b08d5094b4f47ae41e6129f8eeaf63cac465724d857c2c818d64dc6e9e424b92bc40b0c103195797261c2cab957638c7849195c9866b1265790a9bad945145579870313d98a8a152c984d5e56a7))
(br 128
(br 149
(k 7 12 0x2a4a711aaf13e325520da9faca1c5c92d2ce8d2bad55789b282af5ea5459d1a15ec7255aa136a9649352bc9b1221199aa451e26b274dc2451c8aa6b2747b0d7aa3172067409f55e15ebd2b2a3b1c9f84986424848faaf30cee0bd84cdd271278ad65363548aa4a7d23461d34579872d53ac429ebd5c9862bc3499254cb41929b504fa2e49b4588323d86bd93c145ca52828409363ba7d62cd)
(k 6 9 0x93aa421e3620abd09f9a9154d49fc157b4f93a6c81a36136286169f10b96b1c4b5630393a9c61a3284808540a9e1735548b925b096389b26ab90b18d9358cb0c26d199ac257b37))
(br 83
(k 7 12 0x2131b109438d5578d561cac3e47cbf6622c4d584cbc275f21f2c3a2a624d458952d584cdc9a8c7588a96a8294813554257cd6167e861a843f63685abdf23e460a9a7eac6074f12b88845a7a1072b1228ba6ac606514c728c6d1469d4f5f327)
(br 155
(k 7 10 0x2f4929fa9b0a931e4a13363a3e167ea9422e2222cb12f44dbe5fab917a256a9146bd888a92c43ea8d5d14251cf411f11439469d2f5f2c318e18f2d5892d9a81a51e4da6aa96a80eac3aca8cb14f53509b58b557b09)
(k 7 10 0x294819113e4a563ae449d7ac31f24244e8da5e8af0fa4aaf69ef993a6c9d8f92c5724955e2f45eb54518775790eb18488308b20cceb117aa313a54a1d86157a79870b26a5ec265e12a4eb548a9aabd047906bd8aa4af90a32c64b11175a797292d364f2b)))))
(br 99
(br 83
(k 7 11 0x29f171f24acadd3cd23ccbc85a2e22ea12a67c95703a788684b7ea865f1922a5890d52852c6428a7352cae16af21a82895a9f0d9792f0974f58ae44354a5194f4ad620da56a5aa50a596b5424d23588ab4ac1ace35b52c365e2c497a4c25b2f8ca94589824d4ad4b50d52cac4fc2e6f0914a295564454d958b120a305632d1aa58ab60327)
(br 149
(k 7 11 0x5495a153155e8259267f588549631522443b053f09162b922282917153095e84324daa28f2545c888bb095890d4450928e8b94784ac512af0b11be121be9e2e67e24b3f27e512255e7717a1aaa9137918a98aaf61222b091098ab555e16c549466d25f155c93b53c8714d4f9ab2714f7e8af2b4bd84cbcac8a92e60a52d599b835c248b97c354a8f)
(k 7 11 0xad232af084cbe1a27b091335c87b84cbe32bd12a172fd26a458499ccd7099788715b84825a5ed8e135b359172f86a9425f1912f8ca1ab15c87f4bc466769f8488caf4458859f493a7685a2e32a51238688b8c94f06b4590342cfb1952ae42b5aa2473515b0d247195e8d5564ada17350a79ae5e56eb30d52c251f37)))
(br 139
(br 83
(br 134
(k 7 10 0x2a35723449be43f94f51a5ec9126ab87f55eb21b49155ca197a9497843a94a5946c914242ac69eb924627c937c84f8633fc8d6214f8acb59222c22e5e4fa4c9c8e260a854b091024b59220496b262a2147f0feb128df22c54ac313698851b247eac62a2c44e545589454c5472b7c92b15a8110b95a554aaf)
(k 7 13 0x4d4d50954f9626ac8c589aa08543b56125cb04368848af85a54b19692f2c69a27c2553e9786d1fd632d608a12bdaa0fe4fac55a12b57d1457858a2d734f7ea945368a4aca7ae495b0dfaf913546881d3caf6486d2bc5099257a8daa09b4f9473524e8495ed53f6463f4354b111a6a9629b30cfda7840a1cb14fd244a962519faaf8a8d52c58301))
(br 87
(k 7 11 0x254a6ac448d622c62b0d12358840ac59b010f92f4b13261a2c4cd8089546525405774f10ba68fd29e51c2d0d528bd354b127c5299228eb28594524ecf0d8a8a2bf4a895785c35f240494a24498b13fc5492a92a29674984ad3cfef94d8fd1fb011fa254b13fc545192a5899a2c68e85a24a29fa3f9492555985be4ef2b)
(k 7 9 0x11b12a5190f0b111438a32670d52c242eb0c3e5624450e17b0b14288a1c99c9d4a6182c52243c2451b0c7c8c180b34ef2b0bd7c9fa3e5113f50e4b4fd2f52a589254dc52ab287176304bb84a549186152ac42c450a94f927e4e58228ab17cc466ecd8685ea5491a4eb109b8bba7a04c19494d48cc158b36029b)))
(k 6 10 0x4dc2448c0cf908f1525e92b47529f23e45e9f2a38acac296064adf2a717a8190353d3640d4e5144fa8e5701)))))
(br 128
(br 83
(br 106
(k 7 11 0xc12c48e91d6095e95958af30e42cf23a64982204c933e421829b4fc7c6089f6194d4750a30d4209564c851d8f8a3051cacc6aa9fac928643aec91a555f1715a8e891a5693ac49399e93848ad19e256cf51a858612a918992c62a67cad5ec7)
(br 100
(k 7 9 0x8197261ab4126ad8a92131e0b271868694f7e89549891a634f29efd81c5c4ab3c10b6391549642ad938a311afd22a9090d51ab62eaf090ab60a13a56c16622c52120a4c5469d21a515159090b82ab55e4844862a82a7486903435219290d2cb218a90d82ab5731f)
(k 7 14 0x23ab726449a464f521469322464862b1f58ab4678cf31d3247c86a06cf468af11a429259190d4862b1f2064350acf58bf45498e4859e234ad24667c3467aa63f05132050a074f27ca38ba3e9d23ead11733d0e26d32958e91d2068fbf48198624e2e8fab5622562b58f2713a5cc7e0ac1)))
(br 92
(br 103
(br 94
(k 7 11 0x2dd190b78e8959ac9c9f9264ec82b0d2e214995789fb1c93882975869fa5c42abd072b122091579de82284972dd1611657bf48aac5214cc7c1ae424a84ca12a786392335619ac95335420c7a7c15528f1320acbf52a90a663e2831f4b89121285254b133445bf44d51d4c987219b96126a5d26a82a4461c864e9b)
(k 7 11 0xa0cac1dd162853b0c990a6e4b3712e44822c934128a90c94ee12e6f22d371f1925baae10e9b3692b63d3c22c9549d361524947d4aabe5649492aa41dd524da2c8ea1a48893c9642958fc148f8b11169b868495631f818b123f0331d0a26c8fa169926e8fac48fc752afd19205bac5058fa2e4214f91a6c324ef2b116509922148b58cdc3264a4a8c910ab12dd171f86850c74c92c606cd))
(br 99
(k 7 10 0x324b12f4285625ecfc5889fac52a325035687ea2456b2424d2ab15789fa0ca79ac588b14b86b5197c2c49341abd7b2b10520a993252a11d4cc0d5a1ed2b42c47656858f69325626b092124996f1d30e6e41515939ad7a8f)
(br 91
(br 143
(k 7 11 0x8d55a4acd04e9474f1224e912af37c342829d28aa0ab60aa90fd418973f4d62bc4b9ad562b44562e69414c215a668ad86b24a0c1423d3a435174fcd71d3785195e2bd1260bf532950de25c4a94715418ab48c2ad2a46d47153b855c8c7ea4212a42d3d47151322630b8ba5cd6bd22a4484ac74cd415820ad2562ab11fa66a250619a86a427ea5c86b04d64149720a66a251e8b)
(k 4 5 0x9fa5445e7ebd20a50e428191d4d490d0d7a8f))
(k 7 11 0x64b34499214d84c9bc8a9129395a54a927e90a9e4153526a82a5c51c5656bd0a35e8c92f4cd21a8aac4869fa66c2cee12a9319abb19b2b53d37170c948d626688d246b103da748d929411134556b261a5494112f1d24b050fab120a4862a1dc897ea652a24485a8cb112251905334a337d044a94645495c8d6241495478b14da649f9fa4c6aa28d219a9218ac5d7b1f))))
(br 99
(k 6 9 0xa78bd4fc244fb0c4f8c92f48197ad53e9050ded54889f2f4a79dd86254d50f251b243a9aa64a0d5f2b24e49daa35435af6125786b17a64cac9297a112a12f44868f036acdd868f)
(br 91
(k 6 10 0x122bd1624898623d9b3720a4944ca542657b05578b105f8ba048289f22c61919174b9e440886a428b5888b24b2182a24449054084bc2c8594c3fa464b9152a0fe47a249745b259b1f)
(k 7 11 0x1423ecad1f2f4acb0c6a89348d62246b18fb34608bd909273056221a50a3eb166a6c2569f09795b559a4846aa0a8aa049092112f2b82aa59212149a6c4c8ea8f5e83550d51b244aaf4409aa64b344857a64840b54c966a6e2e12b1708982844d0517408816ab348b9055490507f98915aca5532bd28a8a9aa51e4a8b9175183d9dc1ed53258286f2826aa2e8166b263eaf)))))
(br 143
(br 83
(br 82
(k 6 11 0x53c7948495936b10d6414792c46b2f8b18c91717c58ab282dde561ad2141456ac5362c5058e879085a2a66565fa0fd5ab14169e8b)
(k 7 9 0x12b45911564eea7ac48291914634a0b4f5b88aa8cb764a7464a224460a41656324b10e3054d9058e845b24648d73d246b10851c6465bc169e8d20a4156e4854f4449ec74a78970c645c8e8b054687928c3a9b417c9b9189b8aa2c236468ad3d9253c2168a971925bab26d1fa26c42a2e8b2324264c5562ad))
(br 91
(k 7 10 0x29e6b19a589dc25cd63b9821dc6b9fc2c4aa2e528a52a4a7a559e0eca79ac454cf579dd3a0cd8bc2c4a99a2a4d642e0b4f0a0a550541ced126f232449335693f3b892abb3f2868f0ea4499a29562831ace618247905448956791533c4a8d27758dec9c8254ea58a0ca99ae7f0ba782c495678db3f27ea1a3c5299e294694493f4544a94acf58a0e768b)
(br 103
(br 75
(k 7 11 0x14a8314a8f0aa3252a4860a7711a23d4a9b13b478d609590cec379053ed143e8af37b34ee0855e9a48d17a6f4dd042c4cd1771d4ac969d93b4788ecac3e9173b4183494a378c34314aa94dccc5899a514469633b448b10de8d174512a53725)
(k 7 9 0x12b57a0c499164788b4dcdc4d4c95653619b334984a91a9b08d54abc498955787511b050ba60a553757378336664ea4c4a9fa20a42d3c95ababcfa1d48d2769316254875aca6c3a962468494988d2545eaa4254d2334953a963594dd9d1677))
(k 6 10 0x20a589ec5e96315156514cd53d92893e85ec8c46c544159289379dc55866b24ab17a9b3783e93a8299ac92c64a971925e9620894db367e2ed2b12a9b918b117a56562fd28e2b17))))
(br 103
(br 155
(br 59
(k 7 10 0x13549458a1429c930ea7d9e91d44525908b74948558a743c8795093a30e4212e8558af45650a24b2112688ccd3a24b114d5422666122d36cd18e31e9e28a90d949c9fb0b4596592845c74b748c92b266695)
(k 7 12 0x970c92952e8b19250b1c63d6c12a52add16274a561c2c30d0e15958a54a5186bd4b8951355652aa163cac5293a548c34b94f30e7e25cc395866c444a99af9222c91d41a52e4ed6ebd12aa5458bd23a1d57aa12b69d86b95a16a563a3c31c8b428a110f114e96516290c444661695b1d4aa70a95292a5e888aa49997a6117b09222528972157ac32e92b46c1169595d15330939294e45bf5f29b))
(br 151
(k 7 10 0x15e870a524861ac4c9186a536a5c4a88729e61af5422555ec72560d252a2c6494a61cad2e2f48e8c35ea842065310e5b1866b95a958e8f0c261a9e958851261750a614a90930d52284529f285458f912a5e9841757ac31424297a8b15e32412cdaa59d97aabcad2e9b159588fd1164dc8c95936933251a1038ea0b230ea3f46d46cd4c94e92b17ba492b81a2c8ca9e95b1d4aa7)
(k 7 14 0x40d1661cf48924a2ed3b91a36859dc22d2e3ba3648c5492a2548b1de4687a7a6c28331516ce12a9085d294db679d95e2068897b6761a9e18630cba1b4957cd9d3617b05334954788294ac115e950a5414f9608854aa6c4aa3d0e2769317a4a8752f48d2c51630a6c5164aaf30c32493445164466661ddc26e67573b8bd29457a542141752e49d157a16305504c95652a7717a508bd4ed1152a3d8f2b)))
(br 99
(k 7 11 0x4253b49cbd1704bd273b528c324c56abd924bd7b2b15b97893295151332668b14252b0cbf3f14643d3c564938aabe56b12661d58608758926578bd445873f26613f2b32f529d5868f95c2c4bd4f5882bceac925eb15688f1631713d45656448c956cbd1a53ca7a2a56d2b12b81942c385cbd4aa7)
(k 7 12 0x30c5097b4f8589317a53d59589593bc2c3f4a38aa6d5e28c4551a6494a234c9294429572854b5943946455634f1263e50a1268b52856a4c58a1495aae1fa36a149ea585856a4e2b2f14628e2a58abd4f17)))))))))
(br 133
(br 95
(br 106
(br 122
(br 99
(k 7 11 0xa12b53714256cbc30498a454647460a7e5d1014baf43a9f54218c59a044dcbe939ed5a15d9bce494a443d9293fab54b331223684bce519408690d23ece58218d2952a9c3052a10f5d528bd8086d0f61ed46bd0ba36a9522149489ec48a944894a5392780a055b09)
(br 129
(k 7 11 0x25c8f2dc3067a21297a78cf526532f166202a7a64a2c252e52d6f1f0aa943354e4ac8a59cc7d320a543c669e29586244b716ead3049c9761b5224a55aa584cdc489458085694248ce42467252a6a99a782dd266794952a461327)
(br 94
(br 76
(k 6 7 0x33c33c9d8ccfc3f4f659a7f470f6106971eccb9fa4c8087f24e933d8cb20c51943014b89d59825c749120c61c059f35)
(k 7 12 0x93a6b390ad9b94f4de7e9aca444e721023199f375195a49d66245471469f8cfa48a38ca048ccd69e7d08ca533116ecf9b82b491b5ca5399384b99e98cdc2dd9f2f272a7c9e922843cab4348a18cd84598fd2454256d2e7e14f40c649794f939a424542599e66a8b1359b87520d374b8ad2867e26e4767ea167b0c568a314683166ad15e4b9470140927093a8e6b310ee9733d2309))
(k 6 8 0x5088340532872dc4ba12514fd29f354cc7c4d6722b692514a789d1b603354c90118a56d26124e4954044a94a4e88156d266727))))
(br 128
(br 97
(k 6 9 0x9713950b3c274992866a2b49d5b85b9473b2bc4499e4ba850317093a3d5a28a9ac9d42274c52852e0919ac9d9f030812b4da42451a4432a6445c48ce4fd9aa852e0b249e6a8110228c919aa859ebd)
(br 102
(k 7 11 0x2ccbd09dacc94af5039b89097b331215097a81dae4e8b12619f1f19ea190a9c81c24166875097a2368717a5695e25566224a691461509ee8e47cde1470915e2423fa74955983f99e535082cc8989d942cc7b89ced1f51ce50212a85164254d2b309d59c0c254819cc7c2ca1248af56f17)
(br 87
(k 7 9 0x21263a2e8109384af418a35a455a15a9115b090ad9c93f65a658e0b29114d48c244fd319ca657a7b14f5e94e40cbd848811031b8ba5c4a942254262a340a74a19c840ab40c69523cfebd848939ac5ae4e470bd2b4d64ece532b3)
(br 72
(k 7 14 0x53cfc53c7c8fa77170a140d160955bca62e5d22e19e5b9428b45e7645e3e15a995e8cf25e074f0a747d8ecb05bcfd7a1973f638a10951dcad284f647cbd12aa15bcfc286d62b4f61bc815189d2f56f318bc4c509960f6bd33d32284285169508b67c0c94932bda785ecc6662b450c743d8a3678cf5baf62f270a72c4818b18bd34da25ccf8e91d1038bd355a093a8e6267cd4478b71ec6b8bd357b09)
(k 7 11 0x3f465a9c2067699242224c54c62e9d13a2cd32bd13a5e890a5649d6663cf6d6484810b73f98ebda694745d214c5faa124e2549da643f8f2a18b88ba84ba45c4e93250cec22d424caf445d4303a789965c744c94e45d1b58859a6444996b1a6836aaab112ab38e84aac459a657b09)))))
(br 140
(br 97
(k 7 11 0xa12b450b3c19e44cd5465b8a6a5b2f13a25d42b70af3e8cf50a8c1fca6a8d1228d4aad40c5c50a2e2952b16e52ab66f030a522e9d2641f4cd4b5324e93d1472d509d68e23d2126ea395be41c53a3152e1c5320679b8758b9f54628f155689d26f15146f90f23391e45946cf0ce3aa5d42bd)
(br 102
(br 139
(k 6 9 0x9d2841e6729509d8e88923a96aaa9d9c9644a91f5389512d47e8e895188fa556e750a74c86f21d3a10e3dcd52a2cc890f69552aec1427b2dd162e2895986f089378f6a5112b74a8b74b45bc0e9aad)
(k 7 10 0x5294287142972dc88a9c4d467cb52a15e65d3c96a9e4c59644a9df226433a857b2f10e3e94210e88ccc9ac256629b09818a725a65a6496a8b2b7c84eacc49a64338fa25ccf4ca857b37081a64de5b8a52529333c67c854e254bd40e131f))
(br 87
(k 7 11 0x3b8bd4b9ec3187f9ba1c2cc95be66e1667cd1c819662b57a7ccde9e9912b52812aad97a958e12b2d1424ca9e7d29e9d7ca9c5292e314a4ab56615a1f4ada6cde060f2c524c81895599fc62a8d1f2572f5e89c8b18e8a55355956cdc9cd1c5295b2f63c2412d4a902639841027d2869b69978970faa111d4e463ab66e1f43a9de26993d8a12b53113a2055ab310695be456a954717)
(br 82
(br 142
(k 6 10 0x4b51f2841b62f0309d13b173e90a50acc4994e588a745d422055ac722e4fc5d99e4b8fe51c5e5a45e0633c8ba8e3e95)
(k 7 11 0x206874ed1f33c4e66e63a074d11208184b1e732d0818b9f245d628a8f9277174e842acc2de2f03a684aa64a716647e07092aa2051213a811a58a134691b52b1796a0c59a064d62e40cf92cd3a1ec8bacc9ba2f03a6853a04599c4891174cc269fcc236a565abb1292665a29b09819660a38fa543f9468110205b984ff2d4a96c204fe4ba862e1463dcec51a2e264895396c318978ba858ead))
(br 67
(k 7 11 0x12d5349687d508814cacc50932bd3e44c57a7ccbc5886750b1c2dd7a274a1a68812de5b170a76092a45c96acd322544b50332d066d093a4a067d5886292ab15ec2440e9e0cb0ff4f50af450962b314258b1e6e29c99274588b15ba5a81a540fe4bb587f3d94f5ba862f1d)
(k 7 12 0x14d10258c5ccf22e45e3b1f18e2656625493589170f6c722e63a049356cec4c8935894d56c0c6299e12b49a6467a054624d5a2549358af40a39ec508ee81a4a22b3132f90ea2baf66e0a340cecbd6387b28c51a05490a3408f6a10f651af62f13))))))
(br 137
(br 98
(br 99
(k 5 7 0x14a3e90956a3c5897a56a2c4454a2455e6f0675995e45c609f28b5092f2454a87)
(k 7 11 0x4dc969bc349124b6128724e538489ed1145c841f43d94b0922e6e2b47b938af4b4fd2950eb31099b8489ee4e116a12cd0ebd1091428b438a15381faa143a2ca728a22d46c312a5297b099b8459d4284ce3785099d0f2b93be452916284a54388720c8bb586f2627ca0441a965e2cca1142578af40a44568695d95e20522a53d8c310a3e9227b1bc7ca954717))
(br 86
(br 139
(k 7 11 0x7b122b7aace45bd24a49124a48950d34113395256128e3e50a9484857dae5207d4094aa313a52adc57dae720bd3e8af28c7f52ce509b089d1127d146a5a4acc07b1ca4430a067214e3fce5322dca3a044e503492653a142a52de521eca3146123455b9dc204b73fa851331)
(k 7 13 0x23ca50899394f31088a2e4f212d688824298a453261a1277a38b19396ebd2122943f9f41f6927b14a3ea124c95e6e23ca31ec579be4e3356eb30cb4c92f15c6f449312252229c65966995788f1113193b5261216c18ebaa14c9fc4488931a9d4ac7))
(br 80
(br 72
(k 6 10 0xa50f68b1123d87b07f94a952b1714ac7094c5cf6bd08893a8745898cfd27088a8efd43964c7539310759ec9d861fb554c62ef9)
(k 7 14 0xa726445b3453912c313a478f965a1c9588763829cc39ece67e252b313b318b88b116a72429fa2e9d2420f68b29c65a667e4a62e7f25c747e8fa0993e89798d4a0a55891230ce52f43d758e2c4538a54cc7e4229422d66b110e63a26561749588797bf497a4e4bd8e7d7c99c0fef95382deaa7b8b88bbe55e182952f444b1c2bcb607b3bd1dfa51cfe45d4620443d1d8ef93e8bd10e4792751be58675))
(br 74
(k 7 12 0x2cac48918ec115e6688fce4fab313232d4e10eaf2f4cb29cfaf90b3588b3438589f4304fa59a1e8e29c5997b090c15893a7d408b311259ac4de2249d3e48f2cc274a79f9f2915b87d2528bcb4fd52d2422ef90fd5297b393091d948af295322449ece466d94cb53899204a55d899a2e609f2870be5253999828cb3398b9f2810f945d22b74e8378b345d02cd1664e99687117669faa503b8d2918badd1331)
(k 7 9 0x63a64a50b34c94abb0f94c94a1f29965a9c133395981bd1f40ce62e4ec48abdf29d1493e99a1327d2458e19699275f228ea313ab714627506295768113a0fb474c89d96e6952acc409325249152b1c274ee1769965be66289)))))
(k 7 10 0x27f1d18e5ecc44c58eaf0a71312254e994a97acd0c75685baf45e95ac798c2425546538a713b9ca53175287b14aa71464a498ce4f71757851a5aa545c305261b54b030da5186d28d4ab3063529262449dab4f6c71263c89348af612c5)))))
(br 94
(br 101
(br 104
(k 7 10 0x9b95c49cc68f0da87090c9e2a930cd245261359f9ed153e50ea126aa385f498b90635cd1c49d724de3a938a82452737227477ca8c3350a4fcf9489154e848cdc3d62b2749a7c4287548848a4c8a9fd321fc3aa4542b7)
(br 132
(k 6 9 0x122a127c959194ad269723215a7f7aadc9a9ea15a7f89b1c4aa6a8a9313e5158985bab49ca4deb3704fd6d310914f95b497a89ecc4f54d603270b73f9054990520a9320a81ade631f)
(br 76
(br 122
(k 6 9 0x9d8ad27ece971154c53e8712240cfeb72621ec972ce5bc54498971b56f31b091d23b311ec4ea5281a5c49c54b246c8ecfd459acdc5b86d0b2910db5310136cd5265a499a5d15122668915bcc53b27)
(k 7 12 0x7c98eb10da2627c9642768e88a7e264752780a1c8c8ad9e9624747d42893c066a910872de7e4c4874bed610f474d435ade9e22a90a7e7cd1d110b0cfcfeb7898b716e49a5c7b8f87b11da39261ad6e852630514f8f87b1b64f3580ae4284b73f9311421ad72978f824cb741a1450cd449a5632cd))
(k 7 11 0x2853129a89a629114298b3443893c3443cc4ba49c22b4d93c3531498971ed015bae449848a4d461ec5ca4d5a164794fbd46693b3365e454879b86399b2f4dc3d9152c53e1647912a97ae52727998639ec3a926970b92b4f61d52e98c9c4bd3e3e2b4488a94ba2a51cc77c9d44a888cfd153e53eb18984989c8f2934ba2aa32723cab4244f64baa5ea7d))))
(br 136
(br 122
(br 97
(k 5 7 0x8f14a4387ea0c4ca7d2f2f10daa8cf0cea59ca3a13f3fa955a146cf3143c8e29d266519853f37)
(br 132
(k 6 10 0x25ca509162a7e6f3504b94a679668112e5299e599e45296667927ada467256c678c53d8fa911e53f49)
(br 76
(k 7 12 0x1fe2a1aca152cdd1f013a972967693a0cb98f8972966f3515a25d064dc3dc7d2216f1f4dc4bcb7bcc4cfe164aa91666a0c2dd66910cd418e29f4ecfc5163e9389f9793756c9b8e25ca44669395ba0c9ba7e7ecf)
(k 7 11 0x14712f898a19bce4146489667210f393c91912f93d242ba875289f4ba4f131422447925d5a0f667ce5460f70d548244f6679653f37999f4488a327cad3c88aab57243493d256715a27ccf9387b43cdc599619fc4e6623289cfc8ca92ada272f0c72a67689c7eba8b))))
(br 134
(br 97
(k 6 10 0x8f051a8a1fe27554bcbc315462c491122592e50a13e85102a3678a37c87d14656a044795a33ddd4b3717314659a49525c8a12a4b952842d24a92e59e28df327)
(k 7 10 0x97c4c5ca264eece0ff1d097294ff1303a9627b5c8f92cd166e7d25e0ea1ed0e52cde3a4bc16e791668b376688ecfcb3875a2b3c9ba95720ea30a94afac33f14b2f898a944ccd1669119a4e54d4d5226107b2cccfa29f43c95230a944bd4a67ae64f33))
(br 137
(k 7 12 0xfa25d72508b725cb3568a13e4b317259899508fa7b5891f1479f8509ed2e7c9f4eb4507548972574fa032d75633f0b94287d2e4ca972ccf94c92f11f3f3e587551863e81e507515c94226e1852e5b88f63d4529568aaae53a0b94665a7d3aa9457e6627f5556c40906a561893d6e12424549f461bf5f2c5)
(k 6 10 0x2bca94249a821caf9ba3e990cd9bcce8a0a599cdc57c7e3a26aa2a3a8f25a25eab2f19e33e8a4d5454754a4b47ca734562cdd8719))))
(br 126
(br 122
(br 76
(k 7 10 0xa52cf35041a034f9488398adc949299891589cbc3291d4a5424753908b2de3b314a6960cf5bc745bca4b246d299acdc6894719eb7b8a624e498a734707f27672b78e8a287f20e7eb79484b2bcb195f01344948cf47d3e6b1f)
(k 7 12 0x1e4529227f4bc694e48aa6ab926f2912225e9b97c9b935a7a1c67a6a8fa465211f67adc1fcf64b93726b4f94a84d226e8984bd1cbba9f358fce49ba3ea7ca4f223ab70a31ecb78fcd49a927335ca2c2b494a84b997b0c2e68e2e56e46d1d23b31173159b84895e59ce63ed1))
(br 137
(br 91
(k 6 10 0x2b4254ad30a447c8a51a4f930a8450b44164618b89568916b911e8f8f92ca64255220d23686d48a2d729d09fd252a2b50d3c81a69b1750891285a275)
(br 82
(k 6 9 0x434a13143162ec315a1ec87628871fc7b50984868696298607f56cbc1fcf2a330d242843d906c58bbe4309861f2834eae46393a2757299)
(k 7 11 0x2629731c4e4b9a6a624e5317ccdc4e69a4ac48ce5f317122988914c4962848ab45014c53218b1734462a624b15a47e0298945508b1284af30c9162a5e720969727e8b9eca4a9f1522a2648b12d2e9d12e8a92145cf6b15c890ae4d1155908d130cb98aa8443b1462cc5f347)))
(br 128
(k 7 12 0x8f9d56f2901949667cd49329eb74ca1c688b326b314cabc5199ec31424292a28652cd12630916618b74e85ba5c7b33d3253d3122e2de9f1d4289f83d93234ade9f1d4a8adcfccf187310da45cf62f89967d3e6ab9)
(k 7 14 0x33cc4989155ca1c8ecdc4e59a8ec5c262af166cd0f698ae5a31f26e24cd15783a8a1459a339059489a2f96681a6932f1067c891a4c5d8612f350a5a784b90e67cd4a5b388b13ad19b96e12e852749aa54a514a58d162e8329e53cf69fa627ca4452ab5730d))))
(br 141
(br 122
(br 147
(k 6 9 0x5248ea2a7516640d2659c80907312cd3a19a5ba769e9918a4996e2b662a7e6a29a9181c2427c49add2213ea52cd46d1)
(k 7 12 0x57986a7a5c56d8627e9f472126887f27e9eb7131404af07f5bd3d328489aa7347075404fe2cd4f48adda31f10e28e4094b4f3e91506b23d6e4f88f11eb781d343153f358489f2dc5b9b40d29f518419fd6ea509128c96579eda24c44fc5429a934b94d52c0c4c6caa685b9663b3f276175228e93f354c8ad07949a7c4fc9f8a893988999a9b424d354c946970ad20cae338a34fa958737))
(br 128
(br 91
(k 5 8 0x214a7a644c8993464e9110a29f05308cf4c9a2b90b9308b368b348e92b09)
(k 7 11 0x19a334c398a133710f1715210eb9428a9a072d43459c15222124cb3d472711714647b3e4e24e84a8d9a0f6d1425270f717579092650e18a97146cf61a048ba4e334c321c2e9094fc9cda45d0930c1650a56e0a994ba4c8e99a18b4d3d88ec5c578adc157253d5b8ea650908f266aa62b0d2e04cc152327474cd11e6892a62c256747))
(br 134
(br 97
(k 5 8 0x214ad1464295ab924e25ca5428a556a0c2952214a535182c9729709f29b3ca54295b37)
(k 7 11 0x10eb91310eb1d9b9674de66334b919e812728ea969e7d14a668166d291938a6a8c48a15722bc42cec2dd23271722052252881295465bd3e720a94e66e29572a30f2489692c9064a8595ca163a12b272bca4a945b85949ae55b170af8b8a32464e28c49abc5355e4d4c5599f2912966e28c4e94642a4ca510a52add72d1))
(k 7 11 0x4ed2753c82c242cc9aa96724149895e7b27249eaaa52764ecf65bacd22424cd21293a953ed10af4c9a223e091a69749f9bb467616ecd28e2b547528752b57315a7826b6798cbd4722b4f18a0f9a394b4f4c62a2629f9acdd863145695d5352fa3c5427e5e1226297430d265898a9f9bcd61319))))
(br 151
(br 91
(br 122
(k 6 9 0xad2a451d393a86d56ae49f8f667a4433c9d8ca4e27d5b44e7e4c51f19f2981a6420c9f3688b40cfe2069928440d069167c2414b393f9314fd2227d46d1)
(k 7 11 0x8ba2a4566227b35456122b4245a28bcc44895b091223a86b1d4ad8ad3d720ea529c49a8eab913b4f83acd69e9566c64aa8cf2e4a6272cd03a964feb9a79559383a8d2b9458cd2723aa941d54ab968c342e5325283dcfc8b4893f294868aeb956836a2c9f4e8a145c4e61ad122ceb13))
(br 86
(br 82
(k 7 13 0x22e638526124cd45298294725c31b1e2a284b9454ea20b394a4a4c258b130c563861a0546595722e62b1912728d02508818c853672613c8639d430cfe395cc341264fcdc8493297308a39fc36a5d7227d465247d26509939131f4a48613fc258ef5)
(k 7 10 0x21a465eb3f21a1eaa362cc45784cabcc38c93f42498a7f050ae13e7d63c56262324c9195ccfc98a2a397ad1c1523da2ca33e87a889c9d8a7b488849327b578849ea6d28f1561a04424b921261973158c82462eaf22ac322a3d84ccc2851f52eb986937132265729749dea93))
(br 76
(br 122
(k 5 8 0x206a533c33d1666a0c938cf45830a4ea514acf8195b28e52c4e7e9128e9a893cd59e9f)
(k 7 11 0x7f15e0af9142811313e60a285318ad1c2a2572628faaa9d5c922a5102227052269897315a3a6a4ac48907314989144c94a6a8acad4ad11133e97233d2a244aa89dc5e7283528c32e49889f3ea125784193e7d619734719e3e506a58a851d4db3833b0d43091724fe7a27e2a2e53b310a19b8cd419152c4cf4a8cd0da915cd3e6b19))
(br 149
(k 6 12 0x10926284909628c582a2b131398481733529481a79f49ac24b1b0e2b1918ea791628462d15158b88aa73372e5870d1054d62e425f24254a45c6199e2ad1)
(br 79
(k 6 10 0xcd29468a9e9d87d2542f85f9ab16123459a1f47161c6430e6a1f54a1523ca4ea541c34418c39b93b63868953350498c262c24d19ad6e4ef510d989f245462be68e27484b154b13)
(k 7 12 0x15e15d7233c8695d4b170cf3390d1eb359394f0af1f0af131f24d69b0d052e9f358c8a58983abe61b558b86b1ec1736335a4d8e910c38c8c789d1c3d4ce1ea89c9c3d9f26799d160ba4094a5ac41a966f0d12e6788352c7c4087b52c4e2e434f52631f062c263229535575eb5b44d8f39))))))
(br 156
(br 91
(br 143
(k 7 10 0x7f28c3f92e848971e5164c9a2cd1a21848b0d61acfe994b83ac859eb9053458f544da2474f59889924c9a93f7a984754b8953d41852a7ad3c30c4c1fd2a7aa756626a851d4951063ba1219d16f567a4425cd611db4d3c613f88315a7f1ea6b4c8f58489f8ce91226a49fda2a5)
(br 139
(k 6 10 0x8e8759ad3c59a125c8a7b34a7ae60b010a5688679667693852b3c688b924450b44b27f2744b8b96794a75a7c3416662868ad25491598989f295515420e4869352920a615293a5345569aa1434eb13)
(k 7 12 0x21a809eb4f12a8087f0718ea32917aa6419e99345097a94f264d1424cd29433ca54ca12f58c84d274851d4a519e45bd443972489eb0d05f7a94a3ab463a14a4ba7e751428694a989f29f91609152b45667f89cdc458ea244b9868489728b0cf5c847cd50548a649ac26022e4910711dd3519e5948946a2a6467947097a8991f2931d5a327)))
(br 81
(br 139
(k 7 10 0x18a5997b67cd4678cf9ac04534cf9a8cf4094b0d23a808935ac29a961b3703fb465a2e4a18694f21b759a90182cac244b90d6cd4b8cd2bd660d6cd678278aeaf10d15b1da5d3c132574183890d4195ca73b01d632574186895c3a93cd76352c7ca68c5989f20eb1d26305a38971052bacd02314314ae8315a2b58651d6b26ea7ded4b259fc122c5849ed4b13)
(br 147
(k 7 10 0x4248294a618f93a9472958b13099424c39688b1729930e0a30c84acc61b3e6b0109310252b3cfa33cf945935165870d147122668d73531566126c57c89327d4ad10cf12e5999f0db581a23d1c98f53528a50d6668c2972cc408f2524fa2647d35b3c102cfa7c166af5)
(br 155
(k 7 13 0xcd19a899870d0b325e272d252f515e898af3356612d1330d2e30cf567a042cd5e30ccd0d157986c58ca3a899f34710d8ea127a85f988c34b90d7ca4c1a261c6494c24345093169a9492e63c4e5a54e3a29e899f4c318640b461a21a6354c8fa129f0fa84b1deaa5)
(k 6 11 0x1a23146718a575988e99ad111d6895d4a11e5289f3c9733518a7a97289d04135ea18d2b52a6431496a9657094b85ca1289a5c4c8c584a958f1f))))
(br 82
(k 7 12 0x7b0c34266e1fe2e594c56383ac5cc78ec64595294766e47d3f1852e23d8e0c2949ee2e1427b23cea23c9762c4c284b93f8ea31d3726727308912e433c9d860972458a204fe538bc34185224651f4a494e349113f339b81ecce4e49c479f4aec258ef5)
(br 61
(k 7 11 0x10a3152f1304ba3926868a498b1f20b17849014364e20ab122ea3b162691062a44fa20a62a461241532af24e8b882c048ba0b13a393745c82c048bc3526b902d9236b2122f95e939ba8e4cc9f93fb5a464e2b727116810fa12d2745d1d8ef5)
(k 6 10 0x1fd024fdac8491d9b830abe2e9310d49d17899ea18b19173011429898a47c4c5ac96f5a39193d5269715e4891e244a2abc4895f1749ed6464628ff130fe4cabc913d68eb3)))))
(br 122
(k 6 9 0x2028ea6433d22549454fc8ea534b297154c8a5c751514329688479fc56a026b15a146a1809749f84cdc489525c8910832e935a7b3d320ea9168867a44ad27e1327)
(k 7 13 0x2e67f4f13e33498ae69e24452ab51d27c8ad3d322148e9fc756887f1ac569749f84cdc19a7114aad2e65a8e8d12e66a2447527cad2cb1d9ba9f171724f9221335512daaa449fc7459a7ead1222e54f8e8b92955b173f88f08e90e2e68a84eb1312d5c99a3aa121093465b3723a89cfc9fa9e89c5d0a45c9083f8bae66b010358d2855c91d4048e95aa514256a448e9019a91342ae62e294911015ca15a30d))))))))
(br 88
(br 98
(br 126
(k 6 9 0xcea745d0114f0d3e4a793f4beb27ca02c30975289510ec75785351752ce434d665a22f598f895a1cacc352107d97be62313)
(br 96
(k 7 11 0x10d0db3b0d2accb486c444e46392e5a29e227d12a6391b3693912a49a0c45d26ad272c73ec249688bd348bcb67622e14f3749d174f98f2d898499068da735d2b49ccb63e49d2f08321ccf2b2b43c93b9987963ce61aa5)
(k 7 10 0x4050d21aaf27a9ac24c30a961a3e2a4b325ac7898af1139994e9129a4ad9ec38689ea131f15e52c34a4a427ca1b133dc440c742a7e26167092231313b45e7f0d27246e124e627052229b917a494e45c6f0b33dc46274d48859a441ed3e9713e1ed2ec7528a710a36a4c226224851314da29230d97a2d86ad)))
(br 92
(br 134
(br 86
(k 7 13 0x950854b8f6c70a724d039799640ccb288498de5ba5463a9676117271dcc706d45adc36916a73a91d0c75911bac9dc4aa4e2e1ecb72aaa4cbd1b82cfc24e5e4beb3150a2a15268891105f42adc99a8b2716f173b93b10b1132d8f4d)
(k 6 9 0x63867a56368529e8b8bb528cf534a694d8b8c367a0ca6a450afd1014588b9dc4759e1d4d68b4e94a53d1f2360fecf9c8f923f597ec5c41434b3e7244c67d3dfa8b4aadc25666cb))
(k 7 11 0x8d96e2de2665c5412a7cc4c8dc7d322544e9f31347d6e3e51f27597052066389531d9632e3e18f13103484c797a371f828c7197138aab432d2110a47e0a2845293f5bc7c2e88fcfd6f554ac5c45d5ac714288996f9899350c745cda2068fc5e6a8511d40e7e53d9e2de3e15550a3f1d19f358ba5602fd))
(k 7 13 0x81a55fb0113a2dd2a0cb9ca563b0d11d8c9150f94abf62620665a32950cb2052b13869f413f1f56842926639f41ee2e63a3f1d8c8970f93ea1c4092a12a9ba1d8f390fa539459787d204959ca0c4e66620a7c9399dc5ca72d92a9f12a0f254a1cfa1f426926832ba46ec29510e3dc4e2ebb27222e639f6331d29222f3b8cab61aa5)))
(br 103
(br 102
(br 122
(k 6 9 0x915b89ca758305056e4f359c89bc3582117394256e811279c91f7e861c6498c9e5e3f44f95547d072f81a648fa4e1327d2866e49d3f598bb0a78f8759bce61b11)
(br 128
(k 5 8 0x42982206910de957ec74519830504ace5468102e4ea8b5394620a8b204b348834c752ab7)
(br 134
(k 7 10 0x4fccc8e8a129441a065e4d4a52768fa04a19ca8c0b93aa74409f2950694aa9672b71394084f94e892e60a13a4acb5f20de47d4f3952b04112254899cc7d4afd13e146591e44194ec14e94a2a261cdca294652a9d424cca10853aa9d7311)
(k 7 11 0x444528834fb044e54afd0ea20d4aa308bcedf24ec4d5124ac7d4a26f1b14a29f1f9acbd3218a9f2545393e27c9550cd40fe43a852aa5036cd53252c0cf96088fa06752949ca556e2cca2c0c5984ca9c28d87374fcd462be62319))))
(br 98
(k 7 12 0x46d0144488c243e66e445461451a53f1109f88a3cfd112a3868a33f602c3102284b31022847d2766a26681266a186a7e22f513e9391f3d449e6661c36222732d4441e67288c348892d436731f166f551853c7c48a72f57e841c7c4a840c651f4f833a047986ce4849179d84aa8e3e20ca786cad82a5)
(br 96
(k 7 12 0xb73492b0d424829fa095be66a8296e9d16e379f29586ae495888a3ea91429f40c98a3e50c5e3a254a74e4535118c97225672831422862e2854e9f03ecbd0e10e7d9b93b2862ebb07d5493e4ac761aa525e8f91fb38a117ca59b88eccc6d14aa39391f24e979b49889aa642e66aa58fbf6062749f037a75730509d8e89d4f9a488a320faa326651a9e728109541a3a12e43a557649d37106a74fa961af5)
(k 7 10 0xb71f299054ade3aa5022d2a997ec042ed3a4748e9d50a2667507599a16223e5fa25449d4f458a9a9d3322e3a9d5b88f0758e89541add4b0d13a8e8458db2709945c7c48a3f2f5b88fc75fa2144ea2cfd0855389d45ade1af5))))
(br 97
(br 98
(br 136
(k 7 11 0x8914ea50a14f95252848a1502971214f9527c8f929452a0c5683790a9f8986995d348786c9c9ea2aa6922518a39a94511e9181895a8c454f540ab55229b392a44891e8108f2b69a891062b502a586849d399587d4fa8df337)
(k 7 10 0x1f2a10ce938679ba947a82da7c86a45028513e8090522644e2e9bbe49b9174dd3e4ad3745da2a59c85491344c146889326ef54fa965ea3093cbd0225ea927e45e9289a260a14e4792745d5e8127d4aad1ea3460a22e9f529134adf2fd))
(br 102
(br 82
(k 6 9 0x10a3e55f312840a39a9f2892853f1914e418858d844cc46b5181ad0a81cc56ed11a215a50a04d19c842b4632345f220c9f28a40ab4a30854f93b9cadd130d)
(k 7 12 0xf55b897ca442c5d5a8116e519422027aca55a10598b448d8ad27e7ef54c9b48ca02275ea45c9f5085ba229113f88a861a970979214fc80c0ed675568aa9d56e9a8a322eb722f2f0eaa690325e9f9ac6494a9a9ab453226317053a6656d14044bd464bd3f569274bd4f2733f5bc360a8904454f0d5b868a9d135190d45d3721ab74e888c64237199ab4532f9))
(br 104
(k 7 11 0x51be4555314c84ca0c2d9469f476371513e9c91d29a27f1d36a66361154cccca397bd48b829c5e1a7a9554ad0514e33bd48690d3d53e4b4f533a8e5e27c2162e9b83b14c8314d81ce54f0d14e21a9a9d51d1469f9bbd636214a1414819431d083369464e51d3fbd40eb2f4288ba4e83b08549727514281a269a5363a20689127429d6730d5ba9444c5bbd4429ea6d4c9f2fd)
(k 6 10 0x4ebf4ad15a88aa4f91f22a54a22a8b2a55b1920a22f0556c040755bc15111faf94e8934441bc930eeb744c155a08f3a906569b42dd06a952c342dcad9f89729606214752b49ba961af5))))
(br 91
(br 102
(br 143
(br 76
(k 6 8 0x20c60a5489065a253e0ea6d2952b2114a8e8cbb1a4f030b912a58e6b199c8b97ec5c3f4ea8e89f1fa7544844a7c9ace51d6088ea72a714e6b28d4ad1)
(k 7 12 0xd104ab04b3346731d182244ad2829d59c4425c4aa1a6912afd8ec5c34842c04ad22e84a5442566f512ad140ca47e83f51653845cfd5a68ca512485174b880a3b0311d80c5c4fb45827520256891688ad84955242ad434486370113e8087548b451221a3aa2c28d12d15cc1425509034a5673178c81bc6b9cc5c4f9274aa9e1a14e911129f1472f12212cfe51ce5a2a5))
(br 134
(k 7 9 0x3e4fd0973ac44444a5272f943a9c3a93952b44608d15284ebe4a54385390368a94ea2268b3e453d4e89a244588ba7ae60b2f20a4eccb0eb11998f92941e489529d453d2253d13055384f946c120a7ca444890a3a912a568c9c8284aae63a7c84aa02449731b15d8e8b92260a52ce6765542254aad0ea44d2251ce65b17)
(br 122
(k 5 8 0x40933311324e964196594c9822448125e1b64e9998c0cb327282898966919493108398b0532d1)
(k 7 12 0x11d4154d5cc5cf90d1829f20894893e224f645c5d0a12a4cb442652af965cc48b9a24fc56a731796a22b3206196957c840d4b3168888a6a68a14951a2a55994f26a52c844c53252b4488996f99793526259c742449f121aa9d490ab69a14b639ccb4294b356c0e2f190d129ab34284b567394a8689aca6d54ea34425eaa98c5c2169a254d2b38e865c8459982d10d12251b2622249d2c967399dc5e0b01))))
(br 92
(br 86
(k 6 8 0x7ac148f94a23e8b4cc84528f506d8fc75322831f82c0c44d1f8e8955291f2628fc4e0b17036a2e9a1128b888910ee890ee2249d37974758283fa554b0d)
(br 82
(k 6 9 0x688db2d1eafd08529e36888d1a6a730d152688d17a837aa49510ad14e61a7523e23f1711f8b9d52a1d5175486d28c86a2e8f9fda31d)
(k 7 10 0x4769e750da8291f8ec0c1d51622a754154f0d01acfec11b532d122e88a0a40c44b4532fd18236845d83017e90d7c88b932930d1609d63a139869fa5103ba8d123f9743b9014491f3fa64898c17a8c18fa1a7582a5489a0a7aa1a3d5053e52240c9abd447e1a1650d47e2f058093f4cd2140c53425d168734a0a3ac348c9312862612efd8f87710a4a9a47586c5e3a9d)))
(br 104
(br 82
(k 7 10 0x44c44e9aa12272d09128f2d8fc1428e7f2449f13223e9b9fe53399683686d94a4448929369d4368baa3a727fa6bd449d3b24f2f428f529ec24dc348fe44a0cf50d244c9e9a244269fc429227514629b134ecfe4ed2781a26730d0834a522284a90a140e327a93986a3e913a88694228673532cc96a062730d44d431747cff1d)
(k 6 9 0x2642371f4891f14241523137ea54848d2608a907b3aa46522a60a21c9112f32c59d35226d10efd4c90526494a0a4ccb46d1224dd1f51c7423a874cbf52af5))
(k 7 10 0x414fd46423a957ec0422e8296440a563b0d11750850a7c2a67e8189547c4a8daa18bc76322744fa9c8bc761aa510223aa0a74d212a21a8b4ec750e1034ac244eaa60a13a509a48e8da7ec0c10ea147d4ea93a85988b23d3e9d16640606874c81b5070323aa908353a7d4af5))))
(br 82
(k 7 13 0xa366cbc8aa0a96b046691515ec515ecd978a160a2210e53b1422e6f31d8aaf12f539328ba85fb131a2276d19788d9835d6284cc6d1166c6422e4eda32f26e3162e4eda339518a7888669d45ca1c66973177e829d432f12f9da0a23ca2cbd0e8bcac3450e44d4f5382225b89a8a879ba4e10f1349d8e16c9328449a0e2f390930fea18baed830d)
(k 7 11 0x434518cb488a17e8913f53ad10a3444fa304638677ea84848fb1189b144b4c125a89a8cfd6882749568cec2c72d97a646283acb52ac113262c463224e24e772f4e49bbf44a8d222e9549b04519231186868a1c3ea5ca71324d51234513126a74acdd96cd))))))))
(br 103
(br 122
(br 89
(br 106
(br 147
(k 6 9 0xa7d2505132a4cf49ab34265464244ece4be20b394a93da489527aa12127927a990cd538cd4aa24cf2b146999334a9424cd331d13d50912146bd4f53226420546bd3361301)
(k 7 10 0x59c4398f2b095a550f330a12568ea550e2551d5bd3c4a51d083406b32b2036743a6466a3a4a51910a638db2b80a9c2729e95b9a9354f52b573383c94f33d5d3228ca520251a661228c9515e19d8e2329ca0546a10a5338cd41a2419d2a19c8351a654f1f))
(br 126
(k 7 9 0x43a04a512a3c89540532bd04ca9c8ed3cd6b904ca0453d326b9eb2464a9e13e4ad3ca794b345e852ced9216e954049db253219a5e9576499c668acce51d5c8a364ade9e0f2b9334296673c94626a9126a8d66b254f1f)
(br 136
(k 6 9 0x6497a7918a4ad72871725e8c729cb909933af4f215b33af4c951c7c8e99224448932408fabd32547270f65b86729ca3122b78f90d0ce51cae4ecd)
(k 7 12 0x26abd3242548d33592a714a64b1c5295b8283ea040fa79264d640503754157a21a5e99c41656102a7426b72d649052f42260b35112c923e1f467a7a059b2724e4fe3a80828d331d4057a14e91668cd4ec324cd53c9c8e97a475924a59a146bd20a19d46c91924889133b364f4f1595052a10aa30d63792933a5592033a45169528d7a325351233f66c7e72b7))))
(br 83
(br 99
(br 106
(k 6 9 0x81062a06723a90907d40a6b3948cbc60c149a88d2327d4089a8da91628408ea8960a8c465024e4914754a95)
(k 7 13 0x3f44889188825f2b47e6b3946a8c0d68f3a9fab923e97a224dc2bcf31f047a948d35cbca37eb244a90510b113491f09cac2792e66a4e52b1d18b113a8968fb3918a1acfb2b40893a6e2ba7d4363f392b2535398286b12cc397cac829394ac754a0b19ae5e0d72f45886d8d0547a949b87d9387d8f82963e6bab8529ac7397a5592c1))
(br 134
(k 7 10 0x69889fa20452bf4a39cb14295fa22c45a0c82c756eb914a4092f14b4f47cce414254ce8125e4e60aa5958794444e65ea50a59cc153e2725cc163ac10c551851a349c824ce546955b845a948d24617c7d8f8c5979e446a8ccd7e819d3e37b344f86b4588b82a94998cd5187327ca59789e8674498c4f4fa969cc1f67a6baba5582c9)
(br 129
(k 7 11 0x1b461cd448ae49687366b248282731f45a55921554a52264c7d9ab723a629923252966a5e0a59aae49ab341026715e6b9793566b263efd07d9f89d334810753263a95ab88ea572723a475354f64e5043259b3523b3d8f93d20a3259b3595d5c2953521305959354b5932f3690129ec94742563a03ea259b3564c7dfac1)
(k 7 12 0x993244cb5447c6f4d4ea1f50212d324b4979b54a0d72f12d35d5d92c1036c441b4730fa6797cd5323f499254cd64842caccd3f58a4744aa0a9d29a2260a88992cd23a88a0a444a2cbe124bd118f9b48292a2563a41462ccd3a23c79096950891e447b26af0523e2954262cbcda1e4957e8629d43988933a6419d12c966cd5829f))))
(br 143
(br 92
(k 6 9 0x25c2952efd0fd2b33986adc31d1629447b1d822544a8ee418d68b5bd043f4d6668b73f52a20c6b1dc4d5fb015ea645b98e26480add7b09)
(k 7 11 0x1110cd17d0126a7d518b72665e264519f495c2622bd14a28c51a5d7a444a54589f0db0311e41a02bd4c84f622bd84b045195e28d7a0eeaf08351af532d509ca9582272a57e8a517afd1565eb542727d5ea8e9e17a63ce451c444f98ec1a091114ac11ab0314ac71aa2228351af612c5))
(br 149
(br 92
(k 5 6 0x12a8f0ee638774c864af452b1d1f1111623d2a2958ec1)
(br 98
(k 6 9 0x31cab18e618d62f50e8f10520d4ac11565798e4bcaf5eb542123ea44c95e83ec250d06d52b1cbd388bd808295829f1054464e2af0997af506a3)
(k 7 11 0x404b8c9c4191e20d4711043d4612618c305d44612835189508751a0d332f1022e22766a94ce57a26b2f4c93712f28d7a8388b345e89baf5354c937889352f44dd7b1166937ac89926a5755155e22bd186a5978690c73ac449910e42497b0c999a8830ea5f21241a1e22bd0994aa951ec10956098625e4325f3513d41892c309913299cdd06a35e92f4fc45ccc0d73d28e6e97b0d8ed5)))
(br 71
(k 7 9 0x51b04c509f6282554a8b30d7264c34474ea528c36a98a1871d44486a3a1ad92a55cb1c6493e2023e90184a44c9518c91e49511622d3261dbd015c94f2650930c264c3a589cb0e5f6f0a6c258257673011224c8c761b5542bd)
(k 6 11 0x60946c5222444a5608c328d8a16e8b30d730d16e0819ca8c3e927808794be6a52b0430a0284adc33486cbca3b789fcccc3424fb1112f9a9355196e4d586d5508fd18657b54848fa2bad545a8d8abd))))))
(br 98
(br 143
(br 132
(k 7 12 0x9f17a830a582cac95b248b8aeac4c90cdaea95662958e106a54f57b3919282c6c94883589234ae0a1069ca572d52b042c425ca731ec628c5c974cd2beaf2b9ec445888d638b128c8d59853b1c58accda4ad528281dc834b912b11461dd62911222cd06a5968971629128d7ad5)
(br 139
(k 7 10 0x52a0c59a624c44ba628352852acd9b3913906d97aae21b3951a0d4a2c505273352959ac125a9ca325147d2448090653d232128c41cbe6a08d53ce49123228b2f9488c8ceaf4eca39ca0d4ad519220e724a43bd649788351b24ac8a364ced5e174bd414a514541a5ec95c81166714cee2254b390819c88180ca59afd)
(br 83
(k 7 11 0x64cac9a8a364c6d11152d50c7609aa53dfa272c13564ea522220a5296264d3dfa2544acd254d1424a56549674f6a92b31c64acd46af07eac50a0b3648fd82d3d1e60ae49aa221d442ac4338679ca95fa2728d1597ea229c94f4e566b1518588ea4ad4a8b2543a8a5369352950642a7d82cd)
(k 7 11 0x4ed8f39272c13f41ddfacd27208699e72a5335827e849c979ace482c6c9ab04102972ae772cd5ed515e1dd66fd3ed3c2bc9d92ea514a59b367226a8f12251ace361722bcb93dac457a8c5cb362224f2b2e451b358341))))
(br 128
(k 7 11 0x25416266a161b1b20a66b044d43e8da818bb54919176a99215f1794bf429d9a8ba4e45cee8cacc2beb266a0a1623ccd49697b05938b12e453b3582146575625ec242c5224a895518a748505469174257aaf17ac36acac4b50d5897a162669470d8d85ccd466ac58229c436b25e992b9252cd7e85ec249a9022051a29d177e9174257aaf0a35eb0dab37)
(br 140
(k 7 13 0x57a0c6199b110ba4bd4629e2245c61a9ea76ad5431d094fd4e17aa314a9aa9c2755e27a4eabd4ed5a786092d51a9429546bd21b1115e8481e54251af586d59bce4618a795e9dc544d57b0915e348a75884266b2f5ece429d87115188710e4a84bd434f4ec874188753a943aae44b90e2947553c8753b35822f429c8753c84a2f3b41a942494628a838b8838489ccb49d53abc9787720ca7908a751b0dab2b)
(br 149
(k 7 10 0x57a0ca713720e2e2c4c9538a761853ac59a2bcbd1058bacc8ba0d4b390a6c9ca7528a723d7222c0eb3f42a9d9a4bd3314a5cab28f14ea361c4433897ce54e25f394188708b5294e835c88b0851e4879a94a88a9d9ac1)
(k 7 12 0xc11871123cb3042a1d86162853059aa70cd30d2f0a3379028894b270cd889dd4e034a94cd51c5c7e94630c37b3481a94ce304fd28e2ea7a791718666a046695e28d863bd6444a941dd4e5148f28c51d6587119bce4478a7a8d662228f53822546b329d5e16653bf44454ea7a3d72c9)))))
(br 128
(br 89
(br 106
(k 7 10 0xac8de991462345190e28d1aa7509270c73ec64a2ab29ea427718e1ae7a9086f1ad472b4cabc15e9dd5cee103374388fa767d256af5189596746502a35e8449b4bd09d9b4c74c8bd2252b519f5630913d0bd3e90ab12254653840913174a890a46a70ce4e48940c5d42cd)
(k 7 12 0x8b96eb908ba148fadd730513d4281dcaf8bcd413d43a64b1538c926a9dac62e8528aac8b3a3e234899dcd51d8ba5572fd1354153d9393d8484ca133d1924c527475328ba55058d84ca3a911214cae451c256e0958bae5fabd27a4dd3d368a745d222148ba54206568692b8b88ba048baf52a82ce546414225464354e8522e5388d22ebd9ca556e1129b8b15393b2262e850de5b86f579025ea55facd))
(br 83
(br 106
(k 6 10 0xa1050b0c1f612b140c5c2aea116f1f8e84a5218fadd9a059126ae8dc748fa9efd3355e9527a2c31f8e88fac612285860fa912841cd6251a6435a3a7ea555ec7)
(k 7 9 0x21421a85a7add7260c1428d9243440c8ba7cd440d0d4693223ea7cd50d58a1572fd0b1818b90dab1868955187511f81a348f94642ac45163e81b25fa1d41b50ab106d42c14951034492ac96093f29f0d0b113fa7bf63e8b0a7a6f1d3491a28d5764a556ecd))
(k 7 10 0xab25c9920a5ea3c47e0a2ad9ac11161333d5e99a45c9c8de45d3d052f45e9174ab363eb71322bcbd15e8ea562e12e4cd542de3a9512b4505650a77588abdcd2b350950ee99578992c52e1628b2f40ee35a2d6222d32955bd3e3efd)))
(br 92
(br 149
(k 6 8 0x7f55cc74cc41a5ec31594bd4a66a9c3a9921d4c95e8753254a8f097cd50e29d9a4a821d1e9d0694ea9e0a0a7abc1429b1541cbd4ac1)
(br 83
(k 7 11 0x5344654b1108558bf406f7ea1562828b7468b111622d6e891631952863c448f13a47d2753d16b73ace455d0314f81959abcf42c458cd559ab9dd0a23e22295824455747c9fa3e2a6ae93d6c1de368f81e51a4e9dc2360aa9abd3d6f1d14a66875295051114ecf54f478458da892344594f3ba756ec9)
(br 89
(k 6 11 0x13a4a9ec99a6e254a5a7adc4e94a0ab97b4f1dd63177e90514f529bc9c94f52a2d6e8313a4aa220954696252d3dfabb08f52827a8b9cadd2ac9)
(k 7 10 0x1112941d542888852544e9d67b1d32422c439dd3a3252abb09799916274a56193544497a95822729512a2c54a8b5b864d3c9d92fa792f57c5dfa8308b5b8b74193b478732bd3b44866c44ee3242952ec115e14abb11e1dcfac94bbf41de72192fd14a1d46bacce516b7a78c918e4648920c4a9deaf393042c49541883325122c4c93bbf62f1f))))
(br 102
(k 7 12 0x1274dc64a9c54d5749c38cee564ed122848294a891624d51267112c9a7c5c0e652a9d334f844a7c4a91729d12c951c6c2948288fa9c8fa0d4a8914a408893e51d3497a959c889112226729564adc29d42324ca0a127e6f3316250a9d0a4cc8b1928ca56a752c4445df220c4aa7cf2204b123ea5448a50af52a2592fd)
(k 6 11 0x28d112dc518a3a78a38babc9396e8b853e2f3982a941177ea8d1a08ba548da791222672a3147113f54ac9))))))
(br 99
(br 101
(br 106
(br 132
(k 7 9 0x29cb748bd45ec04245ea476022555aaf16244d5a1f4911468716f1347899254914743dab55f371ea3147d11ebd9593131498a9af54884c5226d156226a737a2437a329756cbc40532315314885ba451d4a90115f2313258acc49cc6561024c9632d09d9cd2b1d8c87d1232d448810af4a932b31461465f44d222549957c8c245564c8f64bd05408915bcc55b1f)
(br 83
(k 7 10 0x51d31139aec8c509621bd2b3f0ea56cbc263612b42fcf63e23d1f9386d224f915d91c7ca693215a44ac4c615a7f15a6f55cfe269120244d5a476328a89923446932ad98846cc5274fcbe2548d0a18ea0299598629d491465f2af1294888106f97a255a49c49c89a68ad98cbc4acfd52f5)
(k 7 9 0x2c48ca8493a444a8955892f0a625cfd422dc3faac549564fd5a6f4884565ea30ba2448937aacfb1325e559661fc9f9bd5a0754aa273f54bd480893c05221fc8f1665895a6f20256a4459a1e264acf92b42b53d9fc040eb139ea62568ad1633f80d755e99)))
(br 94
(br 132
(br 143
(k 6 10 0x13d0299cd423e8651d57244c60ac41f52e7556d141d6465b849b05238ea5417c2f9d47b919319eb14304b98e8919f41fc7349ae6562dc3ec8d5b05)
(k 7 11 0xad2847a87589a3c1f5ea3d50e2b49511ef5314919f6269f0ea24ca97a860cf60210ec51f46287d9ac044c5225692a4d4933ebd53f270911d6c29e87d456564ac9127d8a17248a9250a623e9fd5a4553527291a6ac58c85497293182306567529a272932de62910c14a893174fa9f13e244fe3eab5eb2f))
(br 76
(k 6 10 0x40423c285633f80a3f1d0fa4056e2543ec554256845450c8cf93ea7d631311e12e04a94e5b3f5b9fe261633f8092b2b63eb9)
(k 7 13 0x315314051d1558689ea7d8a9115a5196e8087f49ae424486a62794fbd44be1a2a63a23d2f24cad24f015c84fbe43f91e14d3f4711e8189860ce49a92624e727913e1c92f40aa5ea404868b154c745184bcad2656ae44bd4618a3aa055628c97569153e45d1f2958c5455393e4a9299154e55b234fc4c93a2a0a340a5cc19c8c5272933cbd6827d)))
(br 88
(k 7 11 0x4663a87266b912a1232ce268fa557305172fd2124bc3fccd09264214dea35cab440444a027d5791f4057217caf0be8722a19d124fcbe9f25a224b39595a4544b51256d9e5e6f8984bcde5348727e8a9397c9f53f130a337ae66625e3793e0df232cc4f8de1be5f4d48c4c37a2a11b137cabd4e27221caea247d2b53f370899689f9e95a8ccbc44523489124e4c14f50549c7e12c5)
(k 7 12 0x34427aa93ea122250957b145692f7a844cf54683acbd1f4a8469327d56c15a225f3313e4be565684bd129f7c9f4448faaf13e1f4a797bd407d89a567527cad978952b63f0962aac4bdea1d482cbd5a4143a8899fe0aad9991d11f3aab61247c226953fa3ead4c882bd45c8b982835aa5ea8d0d68f844abcb97e93f23c4fa3b317aa544748d2645cc14fe22aaf12ab93aab5a2b7))))
(br 137
(br 98
(br 106
(br 71
(k 6 11 0x408ea48ce5012baad2131f2024f5220ba52a233356cfc5094e57881528bd48933252226735d4255b2f15227ef5568f525f29529bc518955989154891528b3122af2a448a961287)
(k 7 9 0x2b45895a52cbc888de52822d5b3f2faac3786f3e92252a3ea323eb30be59895a548d15a35a4612af12a295221bd1a0634892a6f9f846a8e3e0fac111aa510a4591b2b0c1959ea752b45683f1ea6f3684a5ea6f52a465ea7))
(br 94
(k 7 11 0x8b10127d16fd0f507d4fcdd1714b1f9ca2222e852443e4ea4894b2f35a8c2955e2228fa5c9c9394467e8b024672a54463ea30b1458fa9f2fab42455a808914f84b9f252ce49cab4fa27c31ab41223cab6467c89152ce47cc46128f)
(br 88
(k 7 11 0x22425cde4fccc4fa2c9fa5e5593ea710a578429bd4e29c9f22e224d653abc5767b1f9c92f47c536570d25f2d88a8c0a77ccbd1f3393e14b390deb9958519d43799c22cce51a7d12fd0a79787d8f88914a4090aa74fb0419ca78f8a72ac446128bc7cbe10b5714b110894294f2f3784a51940912a51f41d54a408fa42a9d3ead)
(k 7 9 0x3f444a3c7e9a2af21a225fa7513d29e22344a77e88722245d1934542a560a7c9c8791a457a95fa25e872042fa3495a958218240bd44e5027d1295263ea5568af4bc85304a30d19799c608d1225fa49ca788a7df2ab))))
(br 104
(br 126
(k 6 10 0x3e9d52a569f2ab09f264a10eaad142a79f8a12b44c91aa797b0c225321eb1d27d1a20a8e9ad2a235052655a06935a5499284eab708fa2d5a2cc44a8c9f4285194e59bd51ac9)
(br 91
(k 7 10 0x6486b2563a1ad2f8aab44bd5a067448eb398684f89ccfcfea10d6af0b32526b9c86b3ac7e3aa510a0ee598a535cfe9a3245295ead97c14475428689f9390d06b3ad34809932d29a1d6731d9f9414743251d4a8ea2cd1a1567f1ac869d54b398f8750ab44b265ef5)
(k 7 8 0x12d14b0511f529ea1eac9192a797a8c648a12bd1f1930d52882a1aa51921b60a324af8a88fc14235930d52a9e5ead0f55585690b0523af56186711f55ab44f9d44389c95b2f3f9ac3f93e8f8ad4b44e5170d97a9d4ac1)))
(br 92
(br 91
(br 53
(k 7 11 0x46c14a514af52f49fa3e0eaf525abd97ab44695a23a4e65b3f15a86cbdea6f1012b48f15a889be7e3245eab65f3315a0eaa50fe1d50547ab67e3d4c90fe4151ead97b0c7a97a5355a7cc248684ba160a20a8ed85195e880994897e8529fc3faf4294ff1f2bd5b17)
(k 7 11 0xa31f30915a086a2682ad2aa98a65162a4a121aad61cfc1b48945a131f0956488d29495588f5404913f8731dc8b9fe3eb3186459012b532294398f537932ad44836a944c8a52b612730953d54a565011449ca54aca027956a2cea8f))
(br 94
(k 6 9 0x23e3a861932973fc44fd23ea3097294c37e92f29418e5e972bd5a4c4af4bd466b1010ba2654aad14ac33f9011f4294c7334241eb2f52b0cea8f)
(br 100
(k 7 9 0x1054348fbd4538a329e3e14689578a510d7aa247aa1a7547ab411e7511ea58689da244794e529d5eb1120a28e1a0ea52a8dea28c972bc0ea8b1f88d224dea7266a09322160a4350514c829ad868f56cbc23452c1499538a70d68f4bd8612e45c7caf12e59a162efd)
(k 7 12 0x8e9325188ea02a70ba3794b177e853d5c4454f2f0ee56d23555052954f1f10a8888b3b83aa2f0d414829114b6aa22e854461b2f539bd5ab10a60a7225ea608214b2a77e8449bd5b579f8a3294518fead1fa7a94a234469321b50d529fc44896a22b186a0a6f56a9e5e202fd0eaf525a8ea1a7aa949c83cbd485469321d44e67e978a23abd54a10a8d112a52662218252cfd2f82ab51ec3))))
(br 122
(br 106
(k 7 11 0x61a3c3195694a9414db39fe5e9fa3e11961cfc529864bcde5bd351e891822ad120fe47a942f51ec111f3f9984e4eac1224af1132f11e15a8f44cfd86a1047cfe662244ed131f84acc0c655a24a58f86f14256d34a4a5224450ce44fa6a941f4a19c94709a3ece4ea4b53d64b065e2049123489534648318df2f4492a7513d1d55264c167ea7)
(br 100
(br 83
(k 7 10 0x8f10547b042b4a393abc889fa60911306831f12d12a1f9d50556982222ad2342832d9c9717ea22752730547cfc22515518a57e83795697186949568912a2ad294169223cab4161aa514186c555a1f4c321a9ec1444aad832f)
(k 6 11 0x2833f0771f53322e7e57a3e4bc3ea664bd873f16e619fb1513961b051e7513f47cbe27e63478de11e632acfa9984fb044e51147cfc55428aab0d47cbd8689031cfc2ae231f4cd12b3))
(k 7 12 0x23e97a9cb705b91f3f3a94a0ea4f8529d51f3f20a3a886ce49f52cbd4e14a7f1429f07552939225028f56b0c4bd4640488c244e5013ab0d1e4056e53499a127f1396194d849d58216f3f3044263e578ee2225ba7c84c9c30e725bcfd1f2f8a121216672c118679479d445860ce49ca5e47a94fa4bc405023ca3d8655c88a3cb70c32dece142a53051547cbd1f849fd5abd)))
(k 7 12 0xab9422451d3f4449f63e29a7d2629f97d5ed50859fa3e22e89578579ac48e3e0fb419fa1a11e911f60b39192fd5e83eb24bd11ec3608225868f4fc1224ccc4fe2049947af44fcbe30d1ea1112478a323cfa45d231f1026486197ca791abdaaad11d589058095a14a5b98288c342255ead099428995788952bf592212ad04cd5e7e851173e8872de7ea10892b4fb1f0875088c8eea14cabdaab3)))))
(br 143
(br 104
(k 7 11 0x7a8a752b04fd10d528b30d6a57a91d5685688f5297257a770506b52bd65e1668eab4828892ce76b917259bd5fac912a28c1d6726b5289794635a961a23aa52e45c8a557898abcd72f8288e9d42947547c14256622bcd72f0a11728d294d6234a551852ca53d14a2fa34358eb1d4ace5ea0d6ad2628ea5415b3b648954c88d324ad82ae43a83aa563a64bd5fab7)
(br 122
(br 83
(k 7 11 0x3041668d9c8af14a2f95f5908957cbd5a234ad166a3888579e4a37e8952ac9e8ae259d45597c4a94682c9d82c903995f3115ea53065e073609d46494aab4a893102206625985f4498c40992449827551860c2425d314fc8e98d0249aa457b260ad5)
(k 7 12 0x3148c86b28c9505f51a7a799caf41133b2f966c91116483caf4c9568bd6292f15a51af451a0a49cd6b75c81e4a39caf497b2464b04fb41025d2652ce57a2cd920819894abd3255a0ad9886b52af56e8890515aa50479d55ac914a508a32553d47af58211247a8c649122ad4a10264a8c9541662ad2768293b2acb74aacdab09))
(br 98
(k 7 11 0x3f43ca9c1d529253316aabc29d5e2e457972bd296722bca5568a5608a517ab988d04988b115ed559c5c48ca547859d7452a7abd9c89e9232965ebd16652a5eb1568828fa52ac5823062256417eae56cb33dac4538a5244be0fb5b9d846acc56a455ea30c62b54f2f1233a891a45460ada4c8d632d048d1e62246ada4c15ab09)
(k 7 10 0x24e8894a14aa745d5ec9272112a5889822733b5b8c92942735b9da2d5a14aad1052955ac953844adc22592fd3042caacadcd660ab62eb9182475055690926ab95e8bd09ab24bd28a9aac62eb97e88ea9c4c96648cb353abc3e9238e8b123a95598588912bd474556c25ab01))))
(br 89
(br 122
(k 6 8 0xb7272888a311ec153b242bc95415921928088795a3e66414af84b54255055c891405a20f67907b6088b5ba55056484149520287b3ccc948c982a9dab3f)
(k 7 10 0x56ac4848952b55ed50a55698a0af7eb2656d10fd444ad5285693752b456e23b1749c2dd222955b3f588954444aae488a9453a2e3f54a23c8956abd930d182414af5684fc95c5d6245d92b908ba8d0aaf7e845dfa3064e84ac58a08f81c244ac874a887508519f4954cabdab01))
(br 83
(br 122
(br 106
(k 7 12 0xa35ac4e60a305472b0a3254de24c2627337a72c982a3c52abc146c3af8a557cdc9484c4e71d49cc30d218a479cd521f42d8244a9256d66f39a3d932b82cfc578c114a609ad8614a9114aad26235b2456c644e4c937856d261327ad840ce489139278de14a60ce6c64b0953789e732bc948ea8289ca94c135b0e572f)
(br 100
(k 7 13 0x15b0972beb6a3444868fa2553e1475f4151ec125225705568792ae9512aabc15822550547cfc4aa221e5fa2558218c60b0c46912af51cdc468958c3ada35460c3ada2a8d0ea55a95fa0d6c30b8a8aacc54ea949458291155cac3591524e579870d3a8434f327559311ae5221b2782d6d5a14b2b59c1ccc395a3d311f43c92a22d2b828a555c35832f)
(k 6 9 0x49e5ec12223f4ad9f8468479ad0552ab65e4bc46bf5a21e4a30ea1d4f282cfc5293e4155a3acbd82c3)))
(br 128
(k 5 8 0x61962ad18a5c986c1042d5e7e648c957986fd27a56a3a848931faa16189f8b19b97d5ed5)
(k 7 14 0x30612b115a8492b2b55ed52221bd5a579194acad5287e8488af95b15462233f4bc82a2ea4a5a889bd5ab114a7e88d2949fc142732d4467eb128c88a0a8f20a4b5035882dcb50352a232f56b0c5193745dfa49c7740d11112af2228195f2f56b25730d18a2955a4747941429583271275295e414c9295872f0ad64987378692f0af569fac9055e0ac1528a525f1515742a5f05568994151d7eb0e56d1)))
(br 149
(br 71
(br 104
(k 6 9 0x60bd45cbf43aa2a0ea57cfd2f82ab44fe0a0eb0d3d44a4e21d5730597a944ec4253b52c145c8ad57c54f59789da0a4cae5fac9)
(br 98
(k 5 7 0xa34bc52a2c52a224d45cbd65f091ea0de2a4a543bd6662945eaa4af14a6f0bd5489152a1e12d5)
(k 7 11 0x81b541d4896aa0ac303aa02c36a888c24388713aa02c35e844905649bc3a88a9d4324a23aa24325125188935d265e82b0d5af50ea454a549852c249922280875415ea6f6485694b3914a44c44439473715a7ea233f17a508bd1d55a3247552cbd0114a568bd272755183acf5059f8828eaa50eaad97bd586b9)))
(k 6 9 0xfd3546195e2bd92424c32bdaa3546ac14a37aab430dea2aec92c4c3569fa3d4af51ae4147096aa7e1156ac255ec5))
(br 104
(k 6 9 0x2944755a172750eaa5869fa2529521c2950e4a51d4a9d5eab71461e4869d55a2e4c1295eac314a7a93b3d65e3d5fac9)
(br 122
(k 7 11 0xc923a8caf45c8c50b780ae47d5e893ab47d64d045186b24d828899249c50a1dab33222a68a56089ca8c889833d15e3993e0d6b756852abe732f5e8a92943d92f5bab5aa64c24529010a5358eb1d6a830672306026b272949d57a2244562222ac9469ac6a9924fe22609e4324ea404d6a3569010c18e9d46497aa3294518a6a2a6b97ab572c3)
(k 7 10 0x14a2b4eab70ea16e7556af4444ad99b245194a0eaa31152151a5e927475593a9ad5ac30b73f57a324849093a8d6bd23a4768ac324e8483dc255e0a644a8c989ad86d556c04465094f90129480ae48c9f456a7280c257a2b484c05aac5)))))))))
(br 91
(br 143
(br 104
(br 126
(br 102
(k 7 13 0xbba767f59ce44e52a14e5dd65392e51a4e4b95e8c14c85111b172651225453b044aa721cc931dc249ad32893acd49a9172f4811a436a652a48cc13ac74539961dc98982a74c8ad166915c93b4d45d922aacc51305)
(br 122
(k 6 9 0xea6b28c449563a8bb224c14ca54518b92652b1d1462b29ca6a9ea64d61d41fcd69946b249aa622546b0d6518b94a9ec97a265f07f89ace72bd)
(k 7 11 0x28c268ea53c141a6b29503c9d6ca1673d4c60b131928289907b89946912628f5e8bd264c922665c155a2f50526a82a3b234a8c94149544abc5e891117539e4559326b25e51af66a26a8b8b31ad32c90a33091380af50a0771826b4cc04bd13217ccb4989fc04d71d4a8952628d1234c53d2f96644a444f50ac924617c5198ab60ab9)))
(br 102
(br 156
(k 7 14 0x13d3d535156244ea2ad1a27d315e97c7aa6a27a9f135338d63f946468338d6493aa565249cf506b4a835a54759e9eb2904ac84eb354ca245386b26aa73f93551b045187aaad224f5353d51a28c215464882ca14654f9fd7ab30fe449292f44d22689598952344b2b4459d457a24d6244489165b1199a91786a154ea5)
(br 151
(k 6 9 0x9f0ad4991729e8999cde1132109ed8cb649d5d3e20a4ca24a3b04a38558b74faaa94fea7048a24fe4984b535416af2326a82a253ecb)
(br 141
(k 6 9 0x9e959968b94666a2cc59c0cc10ea44d6e0b470bd20b3f3683aca49aa52994151209f428732525b48a9d4a25282a25675509fbd652122b33060b01)
(k 7 13 0x2347512a4faf4474da44a644691203fcc6066d225330525a82a6a4d4be0ea4a81d4df3f4cc75053685552b2925a94a6a994151215b2913ebd59844d044f51d3a89325289829292154a12d4d53d3faec2da7c3f9271d4ca9c234852253eb30992343aa563a809ad8357))))
(br 122
(br 81
(k 5 8 0x52ce49f0aea3b394a9395e9dc0be53972c940636234a52f672b3)
(br 74
(k 7 12 0x64a733d19227ac98d9b46485da0264a3c6497c2fa026b8d852a6494cf452a346094a1d4bf1d14a324b9124bebd9c9fc32509ae8aeac3052ae5a2532d20a4fd933d0f6bd8d8559922b72952cb43d94b1d14a4fd5d2faf672912461d5821dc1d54a44a446d558234994154e474eb2323aa50b99684fc167a1d45cc163ac12d85f27f133d857952369d460c742a67ec927e474bd60c04d757)
(k 7 10 0x294529c4b90fe2ad121fcee4e4296727f5981fd1a4355d52ce4831327e808b956cee1833d5384694a7f2022025d4494e915983fa9c1b4a553a465e2b67713e224755c8c180a3c429822451d27d4aa7abc149c8c94bcda4052f14a469135ece4fe11346c744353d4291d609d44c8a946b243057a46c06ae6b)))
(br 130
(k 7 11 0xbd2b4109476af232252a48c4865f3156abc2b49525a4695aa784a26224b38da44489920fe44b265a3063a1669115796c04306af1d46842895264fec9166910fe2ce37015e852d2197cc4abc8d5ab905ca9e3a084c0d1e53a444794e9f2aa1aca74c92d544abd26124b48522d72ad9787329c44acc6b21a4ed7a25327424b956d5636a5)
(br 94
(k 7 12 0xa3918ad26451a149598abc474ea1465f9a85dcc49685d8eb398e9ed2a59a44918ad2cca3428099989fcd651a14359313fa565a1752fa563a24448aac990be9528c51ace6ab92120d6ad8988f9a93b44e1a28c17c6b9cc4e3a4846b0d689c3489c74eaa5)
(k 6 9 0x123ab8da7507b4886d48eae9522eb2929ac9221d4a727e8b9aeae1658b9fc9fa2f5789845e726b2cd46a50369d63a1d436ae5924e51d44cb915aa7276157134ee728922611739359d54b0d))))))
(br 122
(br 132
(k 6 10 0x14a830ad9494a6b1293facc20d5a5c8832cc60a9c969524f57ab9829051321b60ac117616d5697e52c907f59b5420d76514ea17cfebd4a898ab40be44ca52a414c94a4daa7129abacd9b03)
(br 83
(br 134
(k 6 7 0x28c519232252ac906d22592cd1922452a0b348b259aab15a60952474ad5c95914f48d842252ac12b59305)
(k 7 10 0x4ab24cd12a99252325ab050c1324d61291233d8db248e97994b552a1233d15a3267a8ed5c1b5821b4916ad760aa91726495d548b3518c10d5489292fb252a0a917689324da27d3ac18286932436982991824ca7229e997ea2444905488952348964acd9b351921b58217c93856a73292fb252a4144a52ac926497d0417d920da734cd759b03))
(br 76
(k 7 11 0xa928a2e66a2264aa3c2b4fe8315a6b9f84a8d73f14aa987720c369ae7eb9a08bb24d010d64aab6babd106828c12bd5d4a88920d9b031467e8b926a3692ac92b5124048990528e02bd12251a9eb92b53ab3)
(k 7 11 0x11233606c90ad276724484ace489609292ad92b327228cab113393b84aaad0559ae42528ca44c92a57a0973a912c925264c0d9a252cd19a4aa26c90ada7a2612a914e91380af46697a44ebb1111264929304bd3269efd5985ebf49a89a9455986ce45161a8184694a1fd563ac341fcc26694635af6720a39da270d19a5186d294d6bd88d05728b))))
(br 101
(br 132
(k 6 8 0x15ad50b14155a254ad6a84155a9f2646aa3a9566c0c82858d2b039e8a123295232b92b646414ad28b0354e62142568b94a9fd66bd)
(k 7 11 0x12ab382ae4ad089818ad59890ca44d4ea82a253e15544ca4449d52acd048566b98281fe9eb95e8b92544f5193686d5687f1b48cd14a0a8a9aa0b2144a7c3f8958c8398fe6d5686f0bb989454155a7f24eb1a7d130366a646a81d6329120a8915a9908ea64da44a5436919254ad94879828532b5322829aa6490a6b292430544a7c23522202891aa959488982acd9aa7))
(br 92
(br 134
(k 7 12 0x754f4892b44495aa927a44acc225233aa0a7715a4ec44c4c0db3f296762a626ad888892b44495b139c9694854b0a8cd5626494a5ebf412f590aa224b14a94475b8ce69e8b2324494a554ada25232955a294458c93694aad5584494aad82a9c8e8c1978b6aaaacaaf3f19a5783aa5497ab2a5a789d1d452992891927789da672325350bd324b19f9dc9a8b4cd592892b5fb17)
(k 7 12 0x11da7bf44ac143260b492a44c856cb612bd1fb21064a54bd262ad9685e9314ace63a0bd2b68a96cbe0a15b45414a52f4828a53063a9514a82d2464a3a1b4bd08358a544e9942f4c912ab1369dc82992891624c8f6ad9fd55fb17064a3a9566854a431b8291d4d5055e81ac35a2d7b4f0aab35395ea4227f1d4a8c19ac5dfb01))
(br 128
(k 7 14 0xd51094aa0a1138ba129541566263171232252aa76aa4444c4ca55055e90345daaaf2068484487553e5212f5d64bf5163546a94c5f1fa6b113318b84f864cc52a5f0d58b9034846a834d3dfa9594a0a891fa81a1a215291d5054f929252c93552ac15382b68284894a722068a9dbf62e272abc5e1a1faabc5d095ea1444a3a212ad1a48d9491b649195ea5453c14469124a89ccee2e12aa384b5566cd)
(k 6 11 0x414a745c2762ebd1392762ea50f22ae7264912224c915a64c4428ca2d0452d74a2275562757b394589132505538fd12a5394655e26274b1192899dce62ecd))))))
(br 101
(br 151
(br 122
(k 7 11 0x4891222532cd131648c90d6999faa45c87564854922c953c344c8a7424aa8a2a24448fe6d98a659a6a90d11b3164c0c4b92a408755483d8fe8f0ff4d4c52227c9311e8196723e7e7f4caf42355220cc91924f96d0a09942b24da1d49f27e236622162ac93f866d545ea3c9c9930d12644cc522d1)
(k 7 11 0x1cd4ed50bb27c4fab6122b4b92667ebd0b95e85152a254a2a7c9144cc59a2a4a2aaa1ac6f9ea5453a85aaf90d64b59a2b62a12d66d9c3f93f3182b445c868ae57a44daa29c99254bd0992f475aab459a17a7c8999a8b1264bd26a75aab353f190ad5c8952b456aec4f92a7513eb16689515a48a0a27d6227a912c5f2cd5385e8ea89a44af03aa349356ae45693e156f92f47548b35a30d))
(br 104
(k 6 10 0xad2f4cd082a355221c98b3522f50952a5ea6688744c538eacd488bd26acd90cfc2cd725e8b92f61a06d8292aa9245ea8f0bd488b321b3316c8690dab9e49891259a459a9f0913a848bd490b3512af)
(k 7 11 0xd53344269e4faf48a8cd53cfc5697a2559a27ea76ac844860a212b36a812244a9cb29f1054facd9a54c9f1039ec2490a0a995ec04416062559227c4ea3d7a0b29f668b320a4ab244f89159b354e2cc0da8f4ab244ab542653e2be06cd13e47922bd84bd44fdea2c482a7d9b0d)))
(br 137
(br 151
(br 104
(k 7 11 0x192fd1065ec1451bd42e5fa294fd57864ae4a55e8fd0fe518992f5fb3906d3f67ec97a8569fa8514abd028d132d10afd64bd6ce6b056c1482bf50a10541b34fd5784fd39419fc6b5ecc420acd3d5125e8752bcbd568ad2f5763d4bd648539720d7572bd12a514a294ea29aaea94c944bd6730d14a2961a7e8ad0bd3f9fa9f8a9672733f0833fa7deaa1)
(br 92
(k 7 11 0x1d4ad3d47ac142ce758486b15296a3d162b42cbd42b45347cce7ebd08b7e95566a0a5557a3f44f57b05489052f592f90ad3d52a5486b618a9538828a53a97a8310a5ea9e4b5124b4246b651565eb3912d4497a14675225eac90b2144de1d5333f46d4297aad45c341553fab4d666850ce44292a5e9f3557e883192569acaf0ad35af60a3e5271f2c914a60ce45788342a242c97a57ab61b17)
(k 5 9 0x35542c31aa64a9c1d51e35942bd03ab24c308964a2d5a4e4cd0952a49e459563048982b254f0d)))
(br 139
(br 104
(k 7 12 0x13915a2b54b4d00bf659fce4febd1313052a0feb30a79acb33faf4af15e09936d34fea152c742f50a4742b3513f8ea15e7ca9a7f44ce54b0d25a122264fe8d266368b33f87f48ab44fe66969824c4fe85262afa6c14434a19f93f13f3fcb50a474f92852a4cc59cb60afd)
(br 92
(br 87
(k 5 6 0xbd25425d7a4a9ac989fa4369a0df0d448913f5f277)
(k 7 13 0xfd0974a8778687ea3b5759ce455e3a3f642164a112e608bd52c34abace727f0950febd2ae52acb1d434488bd21a599dcff059c83fa320d7655e95b1d1661b4f92c6bdaab341fcee1dd67050854483faf43fa74ee1bd5b0da688d2542265a85099296cabd1125e88ed15053bacc25491b0a8422d3a1fc2c65a44a2cf9429053e44b4deb14a8b09fd7a2f55b55435fb3f))
(k 6 8 0x1433f6a99a8919a86942c1142868bd2867e17b05534d598ab410b576685ec14fd085abb3419b19abb567e16244d5c1dc64a2437ab6af3f0bd2d7579c94d2d73993d3e1ab3)))
(br 104
(k 6 9 0x21a9f06b1d55e5e93f96a1a2cd3f435eb390ad59a1a435ea3d4912b4be4843d5052fa467e3d4969eacd14a66a247a97a509d53e294cd091869d49f9ad5f4d)
(k 7 13 0xa7a2c64a9c868414c953c349facd9a15e48ab57a2b4a12f49facdab010b3a494d868f9414bd2224451622d8614b390772f4ea4895b4da7c351e0a928abd3a95a434bd48d345159a2b61b119f8990f94c8f9849dd5eb90369228f15a6b8489c9ab4f59866c445c99212a56d05164c8d5324a953d14404b3a08a953a467e5344e60a8891164a9e1af5))))
(br 89
(br 122
(k 7 13 0x649223353ea7122334a34fb442f51e5255a19b3f1aa354da4891e896484ad5d3f8084ca549d20a3259aa70cd48947014fd9c26a86c1672415824f4a3091a6c15a2255925684f992569bd9a19ac90cd37ab5aa2653a20a8eb0482b3460992112c96699c8292220b4d8e992a919a8e836a548d64b554f4f)
(br 128
(k 7 10 0xfe8717a59dab0908d214226768ea55fa135b39fd7a82ae499a629d93e0d15ea767f1fa2557a46cfd9da7e6ecd0b94a95a17234522858289f23d7a245450694a856ca4d14297a82a7d9a33484a3dab27)
(br 134
(k 7 13 0x9f0c1428bd45d3c64866a44c99f93e19a852869ea7105528a520a85668a533512d113a6691d588b121c6895aa50954889564ae42f5facd3f8b12949c97a9db353e2c4bd17a58a442727f4294220a7f5ea9417d622c52a5297a2242f86f2eac6722749cd2c2eac45ec163a174539054e9625f488bd64ae44493a588d24e4fd0b98ea6a4744e91253a945cac4f99cd5d0a4e49d5eb369f17)
(k 4 4 0x9aa3abd1225289f29d0acd))))
(br 83
(br 122
(br 151
(br 104
(k 6 10 0x55539186c906d94a842450a2451a324da2659a186997ecc4aa8a59c9930d0c927875324be618fd2448343cdc6486b0da46b26ce1fa754e491325164150d3f482a521825b4cb353f4f)
(k 7 10 0x324414c90c344a6662cd1aa2353d23c36cc5923244ecc4a11928f608649ac35d5c919faa44c59a294c124483438cd94c0c29516294ad36882a7d8227c0a29fad973056689524e9f9b428c9e890cd568ad4a95b44a2b7112aab186938811b44593f2327256a24c1a7c15930d))
(k 7 11 0x1169510d66a7c4a8a58284de3a4761a7519a9f324da25a8e9926aa55050c94161acd4895ba2cfc1b60a6499a27c94b54354c19ea0b4d0d5438c93552a24448b5436d360b3f548951ac6094b1d20a489468d082c6e7a8e8a34169a6d18226662cd6889ccd410ea960c749c8515c8c154c142ad2a1d59a3053982b261b4f))
(br 128
(k 6 8 0xd512a58864cc48921ac166a7c354b13063a5c8b12ae854b50366cfc1ac4e95a4acc5aa3349897c4157266a248690d66b050a304fd0958bb55434f)
(k 7 11 0x8b4144451681a0aad15a2b69a23256d64b12cacd8b9392b456aac9cc16b73f075a29128c95a0da459132720a45ab6b72f0ee474f923b05548f92a62e14d5685896982c5e727e9de921d49ca34a550d3c96a3a5694f07cd3eaa3e4a596cbd9a20ac3122123055692125a81c154a1d42253f0566c9c4e51d5284e49f42be47524e43a2ea566cdc529050f935c5d7249c35c5cf94159a10e21e2ea550d3e1ad1)))
(br 104
(br 71
(k 6 9 0xbd14a404935ea1c609ea0daf53aa544c48aa7b092e57a0eaad172bd1123aa961a253393246d13f571123aa444c97a4e4ea64bf5eb2f)
(k 7 11 0xcd44a2a2254af5080a7d5566866a25ea5912f5e99a33411a4cb34fd44861a642caf4ff2f7acc48a88ac257a4754a2bc1d52b3d28c7e8a6ca6072f7aa84568af5e8a513952abd0e2e4f5182a6a72a514a89518bd29452a2475668651f25ea14f51eb152ec5288d2962e2e4f53349ca957a7f19a52a24619727a99a55539529d65f0d))
(br 122
(k 7 9 0x12a66cc45e9ac3259a61c343a94a426065e87f30e1ab917a40c4f894c0e5ebd84986a115222c995e90317a81a650e0b945c350317228294c0d321727f1427509e459ae12bd9785e8eab949c6a941304d5818911fc5322d7b0907f5ca2a3694a60a652a8f)
(k 7 12 0x4fd4f050d3d2a5ece40f24aaf4fefd1421fd7b2f0952f4be12a5e99a4e4fdac97e9e2f44f9787722448ab44abf55e4509d97b4f3f85694a512f453d5a7547a2c97962116b15283a9ac8747b0c30e1a7e97a30caf6a99a3344752afd0ad27e3f95e958bc343f95e9faf48684c9173d5ea3d7301))))))))
(br 87
(br 143
(br 106
(br 89
(br 139
(k 6 7 0x13345272509327b226204c966d5c8c95a205474d672a32427e92144c95ab89cd1d352942726f46b2546c5)
(k 7 14 0x121a39ec4e8a3628c9829bc6584ee427e89d51c06ba9912b40652548a90d61252a518316433913a8098b492a6be63415023d529528a50a337913236cd28cc68d6482ba851910528c9595a3301142f54ca9c33656254c59689912e8d254a715acb0950d6995691b0108d2f4f24ab168a23437a54fe2b4993d495c044697a64b154709))
(br 101
(k 6 8 0x42499212465329712b8486f538849bd2e95057568ad4b93118a972b6120d69108da292248529416625f25d4ea9)
(br 98
(k 7 10 0x23c558f6770c655a5425d5611f473daf44652e52824a5ca59589e98c4e95b5d54a9c56896a8a48a5ca54a8a525e9720a4aa46064c447957244a33bc8d7b0904650254a0c20cba773d8909ec2b4c92f921515072f192a3988464a9256ae12a8d97946832728c8674aa9d4b17)
(k 6 9 0x10345c4caf42c52e5188da04cd4aa9c669924a97a0d7032f4cd2853219a9512f4b9294c6a6bd0ce478ee4b94b03848918234be3ac8c9764aa54ef5))))
(br 94
(br 104
(br 126
(k 6 8 0x105091274ef1326aa3cc44782568e6b33851875274f7133bc8c2cb394b626669133366e3241eca33fcd62eb3)
(k 7 12 0x2267b2943d91e910b39e891254a589d5c86c84358be19c629de462568f2568b9ad4a0c5a39dc670c519ebea3a2e7b0856293a9f26a7a864a458a1c4811fd4a5759a8c51833c8cb4946a5478424673d54b472631735cbc15c3a92264da4a349c3d68e2464e6b529470bb4c9226714a9a890946676492107f28cf5053368e630ee334ce9f07948a0a4ee423d5094c480ced466695d671b))
(br 89
(k 7 11 0xd67b243410f64f8a3d058aa30c97a9056293b4049db16831b1ea62c44314f23154632464c1452992a3bd6360669465719cfef514551b1623090f644eae9084ec35010f62bb154631433946c97ec5c7a8a31931b3f60299)
(br 98
(k 6 9 0x1dc9e9eb1107948a42ad07aa22779194aa30f65189797852c16374f0914783ca5f4520a294f2915693d888c91113bc8c41a56a551c249782333941a9546295fb17)
(k 7 13 0x6b48464a8c4ca54fd4149ca5e28c7925ec9a08a509735a4d3250498d449c92f6d102254c20aea51ecf225e5f489475d2623d92f4584bd446c3da47113b89321b5551449c155a46d2fa787707acfd352a3233b9ec2c4f644636113a899b5729f1b4bcd62751e974c87a8a33d5113bc8ca28f548a5e1228d2f20a899624bc7b4bbf62eb9))))
(br 100
(br 104
(br 126
(k 6 10 0x9e9d5ea6b0913a98a4e9dc26626828f59e885416a227a632ad052f9351eb3d3ac8c82890a0a779d851b16262ac9e9d5ea8913d4146745d0a146829fd5a224914ed8ab3)
(k 7 9 0x13d18b131fc4ee1b2115a1fcaec354a574857a8b34c431a775b112ab62a8c4b5ea27496a1aa511e53b154641455ca782c8ca556cbc4c4f52b8f54167e0a57ad1cd62242b60aa5538a527a51bd451b14938a52654f0559c6c4744f87f4cc155acb))
(br 89
(k 7 11 0xf510945e8a90b1419a2254b1786846a9dea14e6321a2348531c5d8aa305193355133454155a2529dd049ec24488b098d1aa74158acb0a59d853a8d8a4a53d28dea4f49942452932a78284494ea366c6c2961a1f50929c997a93b4258a11af566c444149f4b9014c9013d4cd314a50f54688f5298c5298b052027aa654e085a2b34c519a6721a8094562a8e2efd)
(br 101
(k 6 9 0xfda7b1482ab4568972b54f0d03ea760a51484c155a2b49d9213f44bc169e7d4258a9f20a29e4b9f50911e4ba9d8a434c513e4c94e3152f4509762c844252e53c155aa9)
(k 7 12 0x4b91333512fd08d4b912528cd3f60625e9944552f508b99a51d15fa4bc8da5e7ec0c3a83b9d68220a892046353c3491a7e14f2fa2aa5eaad08f1ed1728c53c4453a2efd86ae49087b979058d87727dfa4ec88aa412f0d4bd5a2a43d94677889be822a503848418eea30eefd8b8a9011e63a7a2e814b94afd0c607ea5ca5aba36633c92f3f60aad28d4ec5))))
(k 7 10 0x12f1b3f4519fac519a4ca362e462a25fad10976689083eaa4cf4f08995c258a68b2c0978d8fd3d9470d20a4c89945dfa955c90929c868f684c4448c41a953ea30ee0ee7b2962e25ca553bf58a0ce2a49553c8c1f5096284d4ce9f66a2596b1))))
(br 139
(br 137
(br 106
(k 7 13 0x8106f56cc44c8de2729d1579ccad190de53612ad4089964acc2728ca069a204409925f9885d9063d88d3386f56ce5192a48ca554a29c6b14653d0629f4519240ce54f2b147197c86114f2b6ae2b4f68d256536322355a25a8d64a8d66c5)
(br 126
(k 6 9 0x21a4495ac917a22442c0592b30ee3e43e4ba95588418d6599757a224f9112429322248551acd92b917a32512435397c840af49690ac959b4452912598d12732b7c87cac4bd1667cb2572c5)
(br 86
(k 6 9 0x20462a244f862d5d2f28da2a512e598b3ab8b35184298a813d8309ec2ba8d4a1ac4097c434c52fa965ebd0b3ab862ace8a214894c5464c65ec9)
(k 7 10 0xbd20ad106b5e9920d698c150d688d12f48297b310449a25f4fbe4358bd34506a51a27cb258a1015e992b30b364864acd7ab919a4c43facd0d5e92a0d659c750d52b442f9a25e82faf4c99885e9a28317a4a9a25f5285714a5f21a2265ac95986b29c8926253a6ed17cb1672a3))))
(br 149
(k 7 10 0x599f2a30b351b54528ee2c4c95385ec5464913395c89aaf418c6f62b2566334abc143256652a8c53cbd5a1f22cd92a314e2f43268af95ccbc29df20a344b2566cd7ec34166bd828892cd4633466acdfa0a7284c5aba5c55d9a55d46b36ac04668cd20a4354a8acbd5a4d453c5459a6a2ccf9628bd32462be4a58685eacd9b39518648a782864d465f150965c9578294653be45e93b4b60a66acdfad1)
(br 155
(k 7 11 0xcd52ab459a8c4e546c5296b58f915ab329546d5172688b9314d14882958a14abd689928313952852ce57a64acd4614697af48d8831ae5e2cd46c9568cd3444bccd68af40ef595cac4668b92b4d129e5e51b25fb0d1462b4952cc2cd7a589930d8d8cd14eb10cd59b25fa146ad102a70ada2881325192b5464e456a04c966acdab01)
(k 6 8 0x294c50ad90946d51fa112fd589053f5922545892a976ac047e95a518fd28d622b54a1a32f0a5aba5ead28d930d04e92b2115aa36a89f3f44895a26b39519fabd1fa4c4fd0c2629133951b261ab3))))
(br 101
(br 106
(k 6 10 0x4844b8633ba449510eb31ea5492a598909ec8720254a5cb3a7a6415a6313131bd5523242025931a0a811ea80a6480a1d66a7095a4552818951014ca8d6709)
(k 7 11 0x54a1a751724cb344fa5648535a789f4ae12c509f29a7544b446683ea7d8a1213e94ecd13548cfa53b160286ac44c60a13253d14a320b2156882d3c9a95309166a7628a913e54cbc5492b52567132065484c8b67d9ac1426566a37a875868869d4ad075868a38aa75a2c9))
(br 104
(k 7 11 0x1130c94784fcdc9e99ab3ab852a9c6494a4f57a82acd231b0b35e94a21b130c986a56a509127d8a64aceae21a66a9489966bd3252f90ab42b59229c324f94fa0e6e21a628be9f0c56489897d7a3d4acc354a7cce626192890c53365a869eaa512a528952957a10685295356686b62be65618ac9202628d6bd18a528c5648571350ae4fd6e5a80a7420c7d4f90ec55ece566a3)
(br 122
(k 7 12 0x51b1443453cfa4cd14a35685493f1328d8a0cd569470d2224c94556aa54e29c99222912122048d53932a359b2459945569391e54628c28ceaada78b3166958b61d5228f25654d2b2cc9244d2b5b54d48ab49587d40566a3848899ac49a3cb333532bd04ab343aaf4c5a795340c98cac2b552226915eb161205f25d8aa953884b1464a9c6489ccad3229c993269e56c9584a8d66d5)
(br 128
(k 6 10 0x10521a59b3459b1482ab41dd2b62909265664f462c850525459a8d5abd1623159228c9ea3c772b4c55e9035389ec2451b25671b1092657a2129518684af58a3354e32417a499595a9912b51c2566d5)
(k 7 11 0x2c466b24f915a8883aa8e12244c92b532bd09ea7df29582fa7cb312b84986bd20a19b0930e7af99c854966c921261af55a212538bd3e5872b8894f2b42a54a42484a3c358b612a6f21ce6a77ccac438c9538a384acdaac51922f451ac4c95c95a0c5ab84bb152231546b109d314b351863334a356b254e2369124248a3c448812f54aad13e3ba8d870d)))))))
(br 83
(br 143
(br 106
(br 89
(k 7 12 0x1947727289242a49933d18a8e8c5404da18a952c51326262c151d3ec244ea941cc7f55889588949128d246ab1126f11a4a912c980b34129a2a7b573f52a8286d192ab6684091246b2464a65463249906f64a550509564b367e132558fd0de55d5e9e9529e9494f4ca8c378c955b366af5)
(br 84
(k 6 8 0xad4c446a5a8ea7a2532b12b3f56a4456875369232ba6d10549ab522c50959f855e7f05256a36289fc14955d85dcac25a8e9d52a82cfd82f5)
(k 7 12 0x89aec52b143051d8484a582932ad9a3252706f4889739c24cd65894a94514609d6ba182732965b096282aeae4925e6d244a304cc8eae2af235582fd5d9252aec24e8fa2946265fa55ca33f4dec17a8cb0c998c4c64996cd192a5908ab99ac930464a261226f52b162e95)))
(br 100
(br 122
(br 126
(k 7 10 0x26a9f9827915a60899224c19ab34949290bea7c8cc1978c14a59b031466684c9e4a33369e26626b30ad19cf25193d6691328ee214ac50f25199aad3a89e9e45689e99d22cd12244c4d570d0be265664e58ad1)
(br 96
(k 7 10 0x1bc930f2368de49c14751022a5033a8869e5564c49593e97d160aad12f4991626aa8c153e544969d52aa504caa67a27a9911659aacf24362613f9e96c93a7a934a9f42ad164f827eae97c151222436a7d3207f1e53e37a652acd)
(br 136
(k 5 9 0x2b51315acd0d689855a8a791453692ecd5688912e44a4d470d11a8987944d3251acc2b6baa9)
(k 7 12 0x9faa44e52a82acc4692d27e7136b441e49593a9f0d152458d120b0d388d112f0d2ce3611ad12548921a9719a234cd31ace72a31660951f5673d4b40fab39e9244b912529d6364f468ae65e27c1b6370366a640bf594aa2625444c359a12e18cbf0d51939129414ab2fd14505121164fd15419188b1b54b0d19a5c8951b54a172ab2fc0e5e4a44a4da17cff030c6528a39cc3636ad))))
(br 102
(k 6 10 0x484528a5224ce2cd4622582246754155b0d09556828a94c15129f12949a5482c6d825549484b9127586d15fb01)
(br 82
(k 6 8 0x121044ae51e60847a2d5b0d12a4362210d4869f137e89f20a19d2f588f28b56b148293223a829fd5ad1)
(k 7 11 0xcb09756c1427a95658972ae6d56b148b827d96ad8682ae1a8bd142261a757e8fd8289eb2cfd0a92d996ad62c4c46d2a0b39ca5649ec29510d89bf59641489bf5a213f274444ba628d93125c46ace724f50d88a8c426c2254b358459ce5119eb2c59a2e28da2fd62a4451a0a2642ccd14ca35fa1668f11659a8d8a1b41f9e4a31a24fe1b552061e52f25e48d467586d141272f4585f68c155ab9))))
(br 88
(br 98
(k 7 11 0x9f156b34344b8ab59c6c4359a5c856566cd2b29ca52a533bf45c9522a6462447ea726f59a8c6689f4244fb364612313123091354f89a98d2246b3566cb09108c8b23cd661acd4b9091162153ecd9188122c19d2f45a7d4aad09e9d505848930fd0ea6d419261b4fd45a7d4a0ea49a2c369061649aa0cea4353542a7d9ac1)
(k 7 12 0x10d3f441612ad2945281bd355991786a14a57e92140c3a91146e7e5164682849a2d4b0d56ae490848c6c2167244bf437a8c9c912c11fa8d86f24d23518919d50556ae61a166a320b1b2429ca3a94bf413f59a292982b06021fb352464666aab089399bc2b5322ba86d14aea9f3515b0591929414b1a9e93cd51215a8526a8960a7c2ac55c350a232ab9a88982acd96cd))
(k 7 10 0x121628972949894ad15cab45288487952ab58a2b44c94ad12cd722644b8d152ab59b1b16644cb962856ae41a4b92fb345cc4da2fd1a22cc99132ad3459acb0813455a22499112212ad4097c428bb4e9a5ea2b5723d4ad2e42e526d121a7a87f4e9a425e7f68a659a08b36902c512f55cdaf54344be568e86d56b454ac1))))
(br 137
(br 106
(k 5 7 0x3246f53c64cfc60a142558259902a111997a7e18648a04368a3599f26f4288129542c5)
(k 7 11 0x2e4cd1a2668f9628c55892f64a8c214a5a7862cb425481588d152a167e21aa5186315623454a8597ab45291d2030514b0dab942314828b162a045ca7e55cc54f90d3165ea53265ac1186415724159234440b145caac629a2408c57cb0c8098a1666f5cac4a542862be462a043e50d21b2f5c82c4f933ce58aa5508c52e460902c3172b118a4bd72a50c14fa5e18ad11a32f9fb265afd))
(br 128
(k 7 10 0xc5334c305c99ab1868b930e0aad19221464d3d9a28cb13261a53e0b1b0c92c61a24e0a4144353e49a06b13259ac108ea14c54d4c95c860a7c4a503a79bc95a4c53e06c966881d3c9ab0586fd0c52c61261909304cd428c333542d5)
(br 134
(k 7 12 0x52d3c61b142c436a969eb9186d114f5c99a25ec525ed161837b14cd0c527672b930d92a3172414829468d2049308966a958630ccd294a794a4bd26b95885cd24415726694b2d64ab42b4a7a8d920919a9934f2b56226a2e4c9a4d3d86256b3294c90a7a575742be59afd0d1428954990525613e8524df2cd55882a4c816184fa5a49b35626491d097be5434f19a8285cc14b1abcad4ac1)
(k 6 9 0x2c4c316252ce452ab44b44fa9ecd58b04848a920586d503355aa513566b058614a9ab3482a2a4555a55d9b2f18a8e9356683fa7d5782b0422b2f618f966bf656d1)))))
(br 89
(br 126
(k 6 10 0x793e4c95ec342f4c980c744dda2314ac97a2f5f22f48964cdc1857a958693b564bd32602cd0a1564a55884ad8a68a14a17c87ca957a19cb110a893159313)
(br 96
(k 6 10 0x105254b120216285868b11f28562882a6b0126ad15ea1c7ca6a649356885f3e58a1930d4a8c511fb49473917b6b1a262d5cc9898692064490d42ac4bd0ad4292a44b2602cd)
(k 7 11 0x44a94d124e89a764ec8fa76a56490d7cb14a78d12c4c98993744e5a19313406768fb34528a562a02334a5688d19386494b0d232d1a78344c52edacc91a2a589af45ea0a628bd41458a0ac584889b44c552862a049ba2641602b13259aad0bd3252253cad2848529e82af54a1f2950f942947376691d4143450a56b36031b)))
(br 98
(br 137
(k 7 11 0xc93e458d348514a64af45890a2957a831627c8bd528ac9f2b132430cd2a514a64af4bf390fa668bd0bec9989451429728d4a17aa35145897a17d933f16222ca35ea965e08142b0ca50a1668a152ac452af69aad10d7c886a05622059a20d1f0d1419a4a152b04448c134856d65625e8a10a6a8672a49a4895288364885142a52f45ea8c284bd14b33868a12f48528e729097df2fd)
(k 6 10 0x2c4a317a871827e89cc64692f546a530c588589a497af43497aa551882b0dfa1fa86962a5608449f2a319afd3bcac668cd2967233451a955a7e9573f5831f))
(k 7 12 0x44cc930444c49c1582c3162648a6ac47eb2626cd14a6490910d6089d51a957a4bd86294569fac31fa29546455092965ebd1095e88a9fb2f17a49c15864152f28d4ac1958cd3f63e0a56182553b313e4a55ea8c3d87f52ab45e9122ec86af5f2fd21a2f52a2b25d0ea44a060a13b0d21aa152b0626d1)))))))))
(br 103
(br 122
(br 106
(br 95
(k 6 11 0x1769730d050bb4b8378b31b4954caeeae22d6f1d1424b8b713e286021ad2282dad1650525426772714aa58992944e9dc4a54a975dc7c4396e16f1d42676242a12dd172f)
(br 89
(k 7 11 0xcf2306731d2b1d0a58e901918a4a748ea569537d044854a8b11a52c244e8fa45a3e8484acac9f406468124a848a54f4cd256462560a8923a06721e8f1d23b4f459234a64aa124e19c7ea0ca393baba4f013c84ed0680d1c9288d1b60327908b1c8d1d4ecab8da4b6328e891af46d476434710194a7a202bd15f3d90a3b274a91928e83121a3c052524aa7c750e99)
(k 7 10 0x11d4057a990952ad6e63c940b71d31d82494995788b20212f2141a657a2ae4925ec720297c85872b06b5e95e5b8b70674a52f35b1d5612ebd2bd322bcab92c7c14a97c8490a0b4f0794047790b0c82a5f099587b2ac578ab978ab82c263ec5)))
(br 96
(br 130
(k 7 11 0x5e92aa514a274a55c8a55f886cfd1f23e8921a8504e9924354b2b4fd5d4e5b14a5f87912349d1f0d32bb4a241a68e4f8226ba9ecbe5709044caeae47d2b97b254e6d01851eb98f855c9ca59571f06b2e469938be61cad4ec7)
(br 142
(br 95
(k 6 8 0x2dc6d47d271325286da586d13e5286d27d325b9d89d23ea504a8d68736a65775716e29cb7ad89912ea529cb78f85ba2e5efd)
(k 7 11 0x1326d31c496d2494c311e3ba66ae30d8f2b04b49d321b4558954cd5cc7a7836a664b1f0a39b53224a979b41dd3261d5c6194ac79580d6a57ea2c2dd2a998fae40db57958fd31c958f26da58b91726d15736a667a22c369ac64833867ac9926d31e974f1326494f544da1f4c363cae5e29ead9d43a9928b0c755d195292f55d3264cad2aa7))
(k 7 11 0x2e42f6ae0bd80d5cda7ea3c5c92a2f42e5325eb34265769547836a643392ea514a4bd7aa135c7c1872b1aeae7e90125e439872b0d66686b4a9d455a7d321872b06b25e61cacda7e9d49f5292f04ad4f369ae5e4ad0ea525416c6d4486b4ab3592a7)))
(br 126
(k 7 13 0x14e13261af57f3f16e132b75f88729d9230c29e9614e6b16e8b5fcfd731d19a6486193e9923ab9314c9a788ed3d672308b2ad7206b22e3ab93148eb254e1435cc757f2f06b538338ee9525e6b4c8bb5298a6684b9ac2cd6e8b5e8459326b314b306b978458d73566a9d92156993242ed3233593259482dd16bf12f53b2412a670a5a7a5c5fadd161acab8ee5ba545bafd3211636cbcbf53ae63b1f)
(br 91
(br 102
(k 6 8 0xab055a2e0b1f0aaa0d32bf14da0a124a501414c992acc4c99223e91264c994a0a1064a52264c7e5ea7)
(k 7 12 0x27280acc4ac7c4c9564ed164e49949566116958f94e1333b0d24bd1f4ca2d7f1d13f49c2467f255997e2422463a8ba190929c12341a188d1231d92a2e3f05116116b92563e01a672954881a52b395ca2d091168f9679d8914064621e3a99598910b68ea6509048a12694164e8f88fa649ca463a264b92128fa465e8b5faf42652a4960a4144c9234752947d164764a955981231f45a554ec9))
(k 7 14 0x16749cc782acc16791c1566910c394a3aa12940bf4e9d4a78e6a5a5e8d10e4ac8c2558e9324e0bb5092e2ed3a5330eae63974a594b63a963a24ca548c91d942ae3a5dc7e0ab90958fa5255c36c9ca5a1c2eeae9513baba3e4ee4ebf8e891a3a956485dc7ca70bb8fca59a156a72fc2548f9b4cd55b241ae3e53d1f4191d5faf429e5625c4b94795a3ca72fe3a1565799c1acda5ea5c358e6a78fae65e99)))))
(br 128
(br 106
(br 95
(k 6 9 0x17a24cb766c7c30c9ea457a66c9c488b3284a7a650e2124cd5e3e424992c4b324a4d586a19388b5bc742d6b1284b74898627c40a859b17)
(k 7 10 0x41c7d63090484ee7955b0c2428d3b8952c5218fabc1a52a508774c8103198ba548ba849093d31e4e22f2131e3a51d1f24ea3c74b3c5e8a995783689a26a774acfa43a64439120ef5b4ac91d9cfa11f4acda7d4fac6120de116895ba5492a844a9431d109a3845a556e93c8c4a54228a918de5ba5632081a2a849544c5d9ab3))
(br 98
(k 6 9 0x53c4b6caa6a9c8f053b3562c10a747c14d4f4f58bf43364a2fc27d6253b358229c5894ecd30dfb291665f98217a952c453d62b90b329d62cd30dfb17)
(br 102
(br 139
(k 7 11 0x49455bf45885587345d0d6e32428e499b50a4ac75823244aca4469622348b64d3c22d9249858c6557437ea9c11aa724a912556e0b1448b74891b252529d9128511a40a55fab3126244952f5fa1424ac758229d6ebf)
(br 142
(k 7 12 0xfd4249391f5bc944a957849fa0b932469a0a556e12ac949c3252ab792acc305425bafc2e4d21a4a3a4649a163611e244b92c4c98d9573f192589161b556156694ac7dfa1d448d4736a14ac9929560824686ab0aba1c6d6ea7)
(k 7 9 0x23c2556e255fa16eb116ec992acc929fa304b716e8d845d3dfa855884ab045069efd64a9c2af094296e255fa1925092b572de4a10a92982a12dd7e0b18da1422cca2c50a4aadc429253692ac108d8fbf54f29)))
(br 94
(k 6 11 0x8f23eb709945e3efd23a8b88688f8ea7b4121a9ec25174288508b9fd7248a556e13f8ec644648cc752b177eacc132938ea2e425171178dc756e0995b88b8fc744d57261c5dfabf)
(k 7 13 0x58992b902dd7f255c8c92e5831d29e6197e2bc2355eb364935162852cc4a9631f1592de8a92846c959253c58c7cb32fe6b1729e52e4a32853d4f4b117599435389722ca7a7ac458932bf428116775593226448cef2522cb758c7c8f85d8baccbf4ac7572fd)))))
(br 98
(br 143
(br 106
(k 5 8 0x928ab8babc5595e598912cc83588a545d7e156929c65e15357256c715220d6257a460b09)
(br 126
(k 6 8 0x2c645a4b29033a2e9f0511755a36af1922f43dac455b262e0f61ed0622c4b9ed934f82ae445d62225251224fcc60a11648c5c48962a722e53d1e52cd)
(k 7 10 0x19b29052aa53e22c7b48c14928a3cf61251c53b352728f0982c6c414b64ad8e9384bd4b350b629d8f055c85fca494ac451c469533d2d8a52358e15258cf438a94db058492b2564093eab0e220a8b0ee29c9a9de56abb19b44a6362ac53cac82a529fab96d9ac1)))
(br 134
(k 6 10 0x11b3f4c156cb3324295832b027d5325938c725f2b5c99a2e5864ac9cc9c31e56b933583051665f927958466b619a9f10ab195c9d4e2fc9788f93cad8711)
(k 7 12 0x2c4cd0a3a56c3949f24a461be64a24e61afc939270a748b0e8ecd88a3c2fd2e538a7881618c353ccea7a394f4ec9c8819dacc9ca9e7b8bbf404fb1e5a7ea544d52753ac427e2e7eafd4a256f95c84fa94f9020d4a9f116b124ef953d1c888a7589f32b66b0427c3c9628316541afe2e2ccbf17e9f9384e89dc5d2ab357859ac452afe1228f21019eb694cad424fafd86d5)))
(br 134
(br 95
(k 7 14 0x444fd212b70751743692e53a94938e8939871b13a5293524c33a96371d4793b49cc30a730cd64ed2b494c329cb645a162230dfa4e422e771d5bae414224d731dab82e60a2254b254789dd5c5cc9c3c94229d7285889fa0a75cc756ecd24e14ab914e5cb360a176958a7c6ea2a514229c7d2e46d4e87d27c4eeca6d528a8a94b14ad5e3ac1)
(br 89
(k 7 11 0x24e2550e7ed3d09085494214959eade3a29c9398f2523ab7828b121cb729c5ae564ae4b2788ae4172955bb242e60a528bb4151d23a4753e858d85293a1a52a274955c8a758c742252ac95b8a7b25fa17264c94872dc64a9c64a561935b2a32b53c9e22cd)
(br 143
(k 6 8 0x52b05253f42958229453cd6b17eaec12e539174f7eb2418e95334a560866a9c8c8ee8b5bc74538a75b84e94aa760893a2431e3a64d3e4b05)
(k 7 11 0x8b4e4bb236459565dc144ee9e92c74494c3888a51dcc76084a94b25212939862958292c749289d31d870525e63a4e13a5949cc761c451f2b11d9e9fa4763623264d953d558c94143bc748ea224f60b27ad818ea59cc148d8a560c74c9a791d10e97a949298f0523697a144d4c75299a31d0b1120a52b0656a7))))
(br 106
(k 6 11 0x37a6b4f09f9383e9b49512e93c963a059d9676830b69f0839daee2ea509f9393b0958ec9e4a12a50c769e25452aec8fa7e2ecd1620fa9f2644ed06a58bc243894a0b75704fd6e228ea532745d42c3)
(br 102
(k 7 9 0x1829f132bb13b9284fa254a1a47e9329f4aca42958613b49e4aa14fc442aa95a9cea29cb79a89ab048bbf4b74abe45286d255354c95723cadc9e22284a52544c94a12cbb4ad5d82255fa23e93d6c4aced6f1d)
(k 7 10 0x6d2768f2dc45d5208f25cfaa92565da56ae50c258b65d8d75736b0407d3692aa58e8f94445291747d2b1d5cbf49a91d2e4c349d17889174e48fa1252e2f1d5b8b911f45c74c30712dd4a6188b5cc5dfabd)))))))
(br 143
(br 106
(br 139
(k 7 11 0x2bc66add232266687b27d7631cafa5acc204a514b534d86d304b32a69f18ca55dafc979434bd7655846acc52c843b936b13d846a6caf2fc157393e86f13ec94daccc1092a369218caf09b338f69f156c79c827ca68d94a962651c2974555d3ec93042f91a1b549568952fe5aa514b598b14b5054dc8e12c5)
(br 91
(k 7 11 0x224ad23a2b55e20a8966b2c2fd222cd2366c04558cd44d395d9922b4bb1664aaad12f515e8e92312355acd9a2271b5f85692f1d48c9fa46af1662b6462c7290a0a7cdb0544b359610544acc8999a8e8c92260b5b17e1bccd2fe53534bc568af4a8ab59c8deb2519a97a0a809019190148d6646d7e112122af56c8d9709)
(br 95
(k 6 10 0x26c295363d4cd295766712593c6c25e3a2259acb1762ecc211d4d91d5299b573f44db1c2129b63a4d832f)
(br 99
(k 6 10 0x20ac51ea4158a49caf54d969f03ed1d66ab15624d3613655c258b2f12a588b18484f8753d9565889b92a92a6e5e5260b09628992c40f6af58c746284fb152a828ab0fa9f12aaf58c259723)
(k 7 12 0x9b21282b144a5054bb2c32d2e52aac6299612664976f5314255214153ecb4b8c5528a0a127f485674718b2f23a669227e893274598f647aec2cc23d7695a385ea6c4caee6e7f09b5e976910cd25532fd7a9250ad92a5a8292f2c4ad11e4ad1c9796297a289ba6c829ed2309628cd4244b89784a442b89e9ee6e2b495212c54bd144bbf59723)))))
(br 130
(br 91
(br 104
(br 93
(k 6 10 0x254f68fb1892c74fd2f484ab4be1dcab1ee26910912354e32d3f1224997d23568a723d32cd17a2465f32d5a12e44d052aaf)
(k 7 13 0x18291aac47931305232fd2d1b016e3ab960d0c938e62b43a87b56ae51e5f8bf5b0da33582132cd5284696155a367ed1d2206d55997310bf23113978ab22d1aa55699219a23566608b952a2c226399b66291966608b90e69952aac66b2e3aa711a3d67a7e8cb2359a3f4cd0f6559748d9562ae5e5750d3da95223f496a559289))
(br 101
(k 6 10 0x4c50956abc084acd629f24659a7491a655a13e9917613355247634fc942cc8ba0962242b19852712d3ead44b34484fd45832acd6232418d5a274fd64a2c1b8fe90a640be31cbd2356c2512b9)
(br 122
(k 6 10 0xb91724fa3a97a645d93266982166ab2b697a2d734115a48d7225a5165e25682b9335125dc242e459b24f65da5e11eb91722e52244ace47250499922648966a7c8d8d92591855d827344e5ea7)
(k 7 11 0x11329464912cd08966812d4b1315b0933636bf25e4768292891ab54e1ccb31064b048d05126324a14944a7a677e92514a51cc944bf4c68b15a2b4c944aac2447f149afabafd458ad05d4a91a56a261213a7ea24ad8b9ee26b9))))
(br 85
(br 99
(k 7 11 0x9511d52a9c4d8970d14dc8c849321e58a64a954ead14a1671d918c52a697b242949b62c8d5b252622cc8ec8c234ce29d322655b3168bf42ae3265ea77a84bd4aa76882fa34f5294ab88d92846c94f597a6d8ac11a23166226d82212c54c4c1978b32be8e314ad3442b43cc258a9b2be46cb)
(br 83
(br 101
(k 6 8 0xc90b162860a05235689512ead64c2434646274ad6085693b313043f9fb2364a6c5988695a856085f07136a6e46cd)
(br 96
(k 6 10 0xa51323a90acd1122ca1a68ab4628c54f8ad295a35701a54b5919b2914a58c258a05b4cb3438a95a213d4b68f1b21264cbc348f2448cd4c993577a9b4252cd2e58a335a2fd)
(k 7 10 0x29448ca568b34a394a92b1452a5e92ae41671b5ca14334336363348999a6d97b25ea17291a346492f8ea94cd68a646494a4c49ec4d8a26c91ae42cd224cb35a2fd1a233484a5c4bd0331628d12242f8d19f86198a4d721b408a895ccfca985f19a6d97cc59250c1e58a8d0d15c9931d030b45924343ab4572292989e445b258b2f5285f53c9b0be2e52ba78c50b6d14dcbc324b968bf646ad)))
(k 6 9 0xcd4bcab936c13f46484bc6c9922efd5c9252468bbf58a14a66a643d8c54b83b98b4732512fd6894713ac91a32309d649a2494fd62a5d96af)))
(br 100
(k 7 12 0x8d9fad10c52e452b44cb3d8b91fac5152cb126d14bcbc5c856a4c9b68a4a345fa65c8c1372f568629a2bb7ec5c2b42a69b56b44638b852866c6ca29372f7aa645796215efd8e86126e5ead30526a70f614ef5136929fad149b1c24a9930444ab44bd1b569572ae979b4c760a9dea29c53a6c53a131b15e528fa4ec9426c8b8b92f92bf58a49c4c4c1a98c52b6469b18a0ceada392593abd969f)
(k 7 11 0x2fc528ad498f6b91723d8932fcc7094a962666836cf6129f6084953e8bc4c14b4953b3496a4a9e92322e91ace930956b14334b314766b053e09f6691d1faaba7d3657a9c5c95ec791b2c3d4d18d82ee46d17e8d1294629a25c9ec4258a68923106935ca5e5e13698ae57e212c51fa9363897afc8d982f50ad84b1448e1231d3666b2d3e1365db447eb162ebd))))
(br 100
(br 139
(k 7 11 0x19b25156ad08929d56fd2dc286ad8e855d2ac1668ab2bc4f8b38e96290a6c12b1d538ab2bc4aa429f568a72cd6ecd928af0b18ea269b09f5992553b342c4cd4864a16eb19aae5fb01053a94898a597ab4b78e8528972955623449c7536ad928a2ae44488d92c4c52d671d7eb4424a9f8988b25eab5292f2c42631392a7d364bd5e2bc26cad5595e12c22d4a614fc4dfac5)
(br 145
(br 91
(k 5 8 0xf5196255a21a279255722126894e957a8a76697c2b596af)
(br 99
(k 5 7 0x172fd25ead13609ba5ab64a2e5fb0125e568af2e5fad1)
(k 7 12 0x9f66c942ec794d88ea4a6b6887f1ad5b2f0f63352f92813e9b66bd5321ec5ca4a2e5254b9ada2fd15a12f25629facb0950af3593655cbdea1572f668558aba5bd4558b113655b353f25054a6d261727a97c3c8b63fa6d572f5684dc950d202cd1364f84dcbccd55bd5820d155c744c856ae4f51a29b55cbc31556b11568084ccd5297ab35fa4244aa6c569222c4954daad96a7)))
(k 7 13 0x29c57ab4f53443342969b3355b2516653bf60244dea254b165a7c68901162b32b4d1638cd3f444d4a50ea6ad0cd809eac15385692aa765aac3454a344cb4b849ae4d163849ab4cb304609269915a3d4cb0be5c8daad9881b5ea68a647a88b68a1aad52836bd582ab53cbc598b117a95658cd2f49517a655c829e26b905f55966cd568ad2f424d7295689130ab539135da55eab7)))
(k 7 11 0xd1136bf09f1ee265fa869792f126bf8eab45998ec11726884e9271d5fadc0bfa94e24ac763215959ce45fa6b1d0958c97ecd8089fa4759203291665287bacc4d8a44ccd2fc2ee8a26c59aeeb28eabda22469b2bcbf1264eadd72fd))))
(br 139
(br 128
(br 106
(br 95
(k 6 9 0x8919a43b048da5c5098a9b136b32d61bcc38d889a849dacd6e7f29a10f6b599ac2750e4fcde21266d351d40a6abb)
(br 89
(k 7 11 0x27f1313acd0ab898954ecab669fc253133fb1c4d93b668bb26c5da045db242d9564d93b5d99c3e8896682c912cd19a613f9767b0f6b789a7c425459b89521ece2ec5749d1d0fa0f2bb4695b459093b5ac26cad1dd027b898ad3f491a8446d434d95a813259aaf)
(k 6 10 0x2bc3355e4f8794fcbb2466b246a1a7a869b05d93735a04771429f31c5d942b7a6c4c57858a422c66e9f29a4243c96290d3e46af4d9394a48ca529f15f3f30626c5)))
(br 94
(k 7 13 0x4aab4b73042555a60d3c6392e5b983130c12b53e25444d2a7f5bacc4c8934293b24d6ebf08c9fd666097f3518a5c83155e66cdc23a9aae4b2508af359390f691c858b4f4d8c523b3f23ac189866919899fc5da76324ad466269f12a8999aaf5993511d8da5c8eacd7efd)
(br 100
(k 7 11 0x29cb304da9d2a1ac9329e8b4326259962157434c54e35c4c1ad362545c986b1263215389f2bd67250c3242af56b14286a78a196e4aa7608b322659a7c46e62a18aba286327c4fa564aa7568a287f50e4aa714e4f93b3facd6ecd17215e4fcdc5c95e4f98b4f4d89aae425cc19ab0c4b9356093f306871d2aa2248eb064acd5392189887043a148d3fae490c4ccd0bb46d1aaf0852b59a89a7d66fd)
(k 5 9 0x909625fc942c5233054e25cc18997efd09f569362dc4fb054e2dd7ecd1252c5355397e4a5fac5))))
(br 137
(br 98
(br 106
(k 6 8 0x2ac9b13617c338f73752a7c3d9f214a64a369aaf1113f976bf1563e4b31222ce6e12327a79ed5e0fa529ec19c7b5282599c7b3eacd3f47)
(br 126
(k 7 14 0x5d9194f8819ca941a489968892c4c309618634a9c9f2fcc2a59cc141023c8d2a59c8695643da96325caf40fa619844b0672ecc2a59cbe43e556588af2e57a2fd2f6186952519224f94dc3e6aa3e6932f4fc4430cab26c8b9795e136570a545a9c44aed3ec913e2bc9f14e5789d94c7b4fbe64347)
(k 7 12 0xb327c4fb2429d3e27d122ad2ec324af92722f45093a7f2463230cf94483e93a891368caf45da8e92be53e7b1479484f97e53d345f93f29528a69ec9f2fc52a9e222956b1ed2f2aaa8c457a0b152859226227f040aad4f5716226d564f8b14247952b1c98d1e0a1ac9f09b6192f558a54fa9d92ad1565f82faad8e0889b48d3499a52931a3c153ec1)))
(k 7 12 0xd690bf50514b2ae722ce771d20a4dd214e5fa6a8539824c56f1d057ade63050de534f957bf5a22b4cd2bc528fe57bf4828816182365efd64861ab461992fd578af1868d2b4bd15a50bf453b356ed119a304fd528c12b562bfa8aec30cb76687f5e8618b3569fdaa3342cd4ad55d8bb1825696ecd0a7569820ad2568698aed6f1d1865b8ad64c95a329))
(br 140
(br 98
(k 7 9 0x13ecd3045795617ebb529372bca7a6ecd4fbf49b97e136b12fd5a12a1ee6eaf2e5fabd0ad538fd2b57ec30ad529362942052a9b12a588b184987374f858a427b2869b0839092ab3578af4241ad5aa530c61ca44252952aed7ed5)
(k 6 11 0x569faaf2dc2ad9a61a9c66853b35863356e0b37eabd7abb04e69ea1a6efd5288e99ac10fc4092537d0daa17a6aa6d6b059b3516b71fa6696e1faaa95a1f2958ea4d7a475ab4319a15acd6aaee52bf))
(k 6 10 0x3e4c91867c89b294569fac30c3569faaf64b14056a6e5ec998986324b729e3a474c35f8265225dafd9b29))))
(br 99
(br 128
(k 6 8 0x15b253f409f58ab59232d7b1d2120d6ad6185f95b0930e4e2fccb304b38e858c244f4c54d94142566474578fb3d65c9e46d5)
(br 98
(br 106
(k 6 9 0x28e4f65f1315651e4719052a7e761827c94b13978ab4ec379272f93c944acad559262b6bf32d134f8ad24c32d625fa269f9b913a389ba8e55c4c60bd65f09)
(k 7 13 0x126162cb4f829d3ead15e29d3ecb5591313ecb19632e12bd15a60889c252507f56b453613952c4c3e93609e7952ab43c8f540b054e0549027d4b9831314ef512e4ac2596ab97c144983f529136304fb3d97c4d560bf9d92f65c949283eb2e8e0964247d9da6c53aac4d93d494facb97c4d3ef9))
(k 7 11 0x30c23d2f61a6c1ad4abf6abd47a860cae0ad11967a84c89b5698252cbda211d68a95f21d5050ea4c92f82ae41239eab63a2b60a256ad294569239592b94c165ed1618829fa262ab56cbc56bd592a7084b567617a5693d6a86aa86572f06b979865bae626305111730586860af4f912f92a1b0516642632425274bd2392b5596b1)))
(br 95
(br 151
(br 148
(k 7 10 0xb723a8896ed511d5b88e91d92a94b77c853cac92c7586d116e588ad2954e2f429586c58884798aa518a5bb0414ea56188b15acb5bcc60a274cd17633582c50debd18a4c91d49582a514a5e865a9d9ab77c84494257142b10a52b4a15b9fc2249543aec849165d8a561b15ab1322611d32d6f311135e98aa58285b926971434dd2662a95aaf5)
(k 7 12 0x1130fd12acd09998a9626f9095112529827d43b549285da947e88b56b0e260a77ec4df230d096a82ee8a7ea7c1fa675292ec388b148684cb3495ab54e1fa6697a62b0cc188829d5ac52f44490d4b886c750960ac460860c4e36659131730d58ade0a0488fa43ac4b711143aee268907d5887ea1d767ab05aa1a26a98b250957e97a6a8a119a3e93645b146a98a66aec6698aa74f8cb5bc4df33d))
(br 147
(br 97
(k 7 10 0x15aa710d589a30516ef93548d99a8e81168956a4daa0b18daf4aab3482ab4226aa50b562729122244a59296b24c49a24a55684fc95f2047c66b6912b69f25249505ad89152ab62213ef914a4fca44f852a6eb7136ab14284569424eadc2f6b62744d526a18ea5dab01)
(k 7 9 0x868b182829582c57c9254244b94a62bd4224c184c05aa93086ac492a76c5828c57c859ac4848438ec0492a12c51097a9256290980a4daa9f10d23aa782853dadf229c66a3a6ac6434526539aaf5948609672542602b7))
(br 124
(k 6 8 0x2dc294936a8d54953e232d561866c65135bca4305a2425254f9254453924a9f033a84a59589d4fb5586c5)
(k 7 11 0x1099a94a4d4a54245d891336b65a54b254f9194246282b4a536da51f2549cec4eccb3091345815b259dc0612b72b227c899a862a7d4a2856ec31624352623244aec936a82b73b92a12d54f8912e4cd42484ca56e1aa9709f4e9195e84fa859a56ca423d22534ce5dd3b5693b4f8bbcac4ed025ea449f4b89111e9f212ad52b158711))))
(br 91
(br 151
(br 101
(k 7 12 0x131264f511d3fc944c498bd5922b456c14688919ebe59aa70cd355125c9435694227a44d0ca128650ab64a4161ab110e15ad584856b555e41444b541b53294cc59a2be1a09521e0ad113d2b4d148af456856cc41fc7b1bc6d98a260a3448e88f9ea55f2cd09ebe52a5688f44b5626bb)
(k 7 11 0x20aa708fa1884c150d4dd760878eca48499a61aec21e0b0d53b4424cd1355374794ef5147588633442460a64bd42c46d1a258a94c1828d17ca2c829f2304c97a8a191d2b67b05105254cd9ebe5a2ab538a714294a7a5f14e5092a5e89566be42ca9520cb2a9c4699a8998848ab48319a46a9cb286c157713))
(k 7 12 0xc324d190cb4c99a2cdaa1328f49bd43d51ed10f9416265992543492d6c82a334765ac4056dad73058688ca1b1d19af921a15a649b486d1455a3694a467f05688cd064a7eb7057a93f04c68e9f82b34c965a9c3d5962422b562cb8e8a10c348d1d4255a8f11e92a12cb1ea4759a3364a84acdab01))
(br 144
(k 6 9 0x65ac40934cb55eb29089b0c4f9872588868a4ac9222c356892b25962ac7cd1d5b07b3e626c31264ecc3adc95aac512532d9230cb309b32e9e61c8dab01)
(k 7 11 0x19261a9c4950d65ac47c889b0c2c593258891325f2530daac5065a5cb36ac041926abd47a889c6e0ad1948a3c150d1aacb58827c2f4d6c3899130c3899eccb58c4430e26424c34787b30d5b050358f6c389a4ad56281971d4b862a6ccb91b560291))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 120 (by decide) [105] [107, 127, 131] (by decide) OMA.W315FirstRed.r_bits120 OMA.W315FirstRed.b_bits120
      OMA.W315FirstRed.closed120 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e3
        · exact e4) h3 h15
