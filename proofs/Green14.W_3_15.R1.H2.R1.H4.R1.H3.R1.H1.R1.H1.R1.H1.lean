import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H1.R1.H1.R1.H1`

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

def rootR117 : Nat := 0x600100000000000000000000000000
def rootB117 : Nat := 0x20000000000000000000000001ff000000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val ∈ ([104, 118] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 95
(br 96
(br 82
(br 79
(br 84
(k 6 8 0x1a4851ea8311141d541d62221e3e4342b99e33c532542d041c4878f886a3f2542bc41dc949e669186221253b9cc48e4a519ae3e8d)
(br 66
(k 5 8 0x1ea86d0443ea629d8f2d07533d1e639e226c8324a71a4886a0c87a6c879c65269)
(br 70
(k 6 9 0x7331ccf23e1cd4224e6699c338d6616589b28c446427334ca47b871a392d32ebe2851f07130b2e52194551966143be40e33949d9606393b2d3a1e71f444e6b9)
(br 64
(k 6 10 0x839cd3919487cb447cf14b4553988fca48fb3d4727096c451f9490d678f14b4f779a6c47d2d79c2c79a72196877c887a2265bed0d0ff6687b87c7e52d3)
(k 7 12 0x750ea32eba4e98c274e232c7b3ab4c32c65ca4cf38a8c26cd38f91f7f83ac7d8e4cdee44477111404c23a99e692864e1c60e7310b34cea0cacb388630b2d34e8f50ca38943271134364e7fb4ce68724e1ace2222f706988a1b2741ce6065c9c92651a64b4f532e4e5920e32e4e789c53a83)))))
(br 121
(br 70
(k 7 10 0x13b19b1f3b86126e899cd421555b4cf2b818328d673184a8a968199a67658671ee33a8c3b9ee83895b166e8334ca4898ab3b9013586b24294afb0d41aa44346b47e0214b338e6cb10d3b8cf0347e5227622b9)
(br 133
(k 6 8 0x27a0f73721af19cc7c5088fd65e29cc7447d568698f2118e54c8fbc480cdc80b1d3211e9223eab3c440cdc43b1e732d)
(br 142
(k 7 11 0xa907d5194e3b8c729cf63c483ce4aa9424dde30d3fa643d50d538779b855d552d83a0c3d9539b8b3cdd0f53a6c4c8698cecb2aa1c4d33165a509ce5250cd30b32d9c895a269ba3f2921b39788869dca4a235510d3bbc55287)
(k 7 11 0x12d48434c9b4090b2907f51896a4365418a721a3090d53cdc86a22f717240c3d36691454e52d62850c84285ef290a754d8a8fcb62627215347559ff2123f29878a731c3d61e9b2a4d38889493265030d748594a844ee3ef1869ec26e3e40d072730f1e3139685099696c4c51a5681c7e5221d3731c4ec3c8fc06432f))))
(br 65
(br 133
(k 7 12 0x852ba3c4b5eac5286978ce4753923a96d266e4e60e7b84b5ea839f41eb3741e728f12d9bb16f66323a4b447a164a3149688f42c8e036711d88a5a4b49cc760e4b48f172789ac96b16024e49bc74919379ccb5eb3f21e2ac87539251e30193897c044e58b259bc0c41c998e8af575270afa0aa4a0a14f1a3892c1d7d40e730d)
(br 103
(k 7 9 0x12715592bdc1f4c57ac4c7887ba7343272c57ac3c2c91e3c4b923c979664e16439aca6962c04468a76288d4752f17278d964f03242919030b339136b9a0849e072924e81ce63a3c4c513662a4f653490332c6919681ae51b0d)
(br 85
(k 6 8 0x1530d1eb1324286a764e52591c0c80a1a10ef988886be5ea4cc8ea9e07271ea8685729e464050d18a86bd68f0f0a949e821534129e3a40d1b07)
(k 7 10 0x78c76061f2550b27388a1b270f1a192b9c93986c3c1ce4e2a51b0704295e1e13a591e2c521e818549ac5783ce449e0e1ae06cb43cbc21a57a394e4045490b0d9b9117b893bd450e4af712f93c0425ec59bc0c2ba8e3154e1ae4f0d3791343c3d61e89be4668e654a4e9bc04939530d2528692f24b0d9bc0d0f23))))
(br 128
(br 70
(k 6 9 0xae692e4308d28f06f172cf3fe4e839ac7f8f66782b9b5567724e3da1651c77558cb08f98596f906b818eea94392c335961acc5206659c5f21f29b4a4cf348cf2ad7267)
(br 67
(k 6 9 0x25f270dac5136246c53d89b4cd0397903859643186d4d8c53d8f185a640ee6d1c47578aa442d2713693a16610c7919962af27399c65a1966d19d131cc558d685c0ccaf9)
(k 7 12 0xf12721ae5a47d0d78c2c1947751b14639e2a90772aa9690b789ad320c74cc2ca3aaccf4d9fc5389921a633fc969e27b0ae92b3d36850cf81890a1f2f49ccfa98ff0daab99869137abaa21667299a4f5524247e7293996464cc2ba3e0eac73dc8c47e461ee66ff0c73dc2c3ba6e246cb1466993b3caa31c41d2799bfc40c96d4e4ecf11d78831ce65b0b03d2cec53b86f19c7793c8cd68f)))
(br 135
(br 85
(k 7 10 0x11313794a4f53227230819c51e19ca73d8fe44d231522cc0d0e0b28fa3c89a1c8fa34ee550b91c4ce42d034394e11a9392362c7cee810f63f842ccea321b139f84d9427b1fc9e0ce7b085a65427f1ea1f4ce9b319432a4ada274b0f1a19471f1392a463a1a4689964ef47)
(br 61
(k 7 11 0x1ea496ce5751cf724aff10b34d1e751439b88faa442a3f433b9ee53cec0cf5348d364dc4dd1c89bdd5219d373dda7291134947a32a6e28e9b2529b9fed324b0b338f13b9131fe28617257b90b53a6424aff3b8c625254c94a79190d495a643423bc62687)
(k 6 10 0x2164950b31a3c4ed0b2d89d96e563d4a1214c68721629296a4b0b8192512942a06ff319474ad032564be06594392b102214b26367a6c318339f4939ee33a047b9277a9fd9ea3)))
(br 142
(br 44
(k 6 7 0x11332c23c89a1e82a90cb4790742d0343d6423c875090396be423e9bb1d0e3d5371fe67b2d1e58485cde5b39)
(br 58
(k 6 11 0x1ccab0e67f196788ab50a641ddfe818921cc69a0689bc5f21ac38d04f154a1c2166690b9392781d249b942f9918f19c87c9249b98e691377ca84e60c72734d968f)
(br 51
(k 7 12 0xda38c0d9e1b4819c4817f88f0cb38a1c65a04932908fa488f6784dbfccf949a41edfe093a6e8f26eb6a3bfcc61032851a93bfc46943234384911f819fe710c58f8fe53a0556f90f13d87b26c7723c289e26b078c34fea13688f1ac774089bbc478c4cfa99)
(k 7 10 0x2ad2912741d567f10b358a33e8ee226ab3f87729cc73da6493a0e23e7755a3442d8e21a81b3d0b93a0e8f12734df214e65c7c5399727868d385849ce635c947119ecb8191f1438fcfe26103949ce0e87))))
(br 149
(k 7 9 0x10d14f0325e7b8a731e2219e1a7b13b4be06838919970d1971306b97c0df2870ce10e73928a0c9c8d90831a3c872429c9ec2e63e236061f29b235966786bfc24e63869278194e0c70343854539a09430d4d894c0c4cc3546cf)
(br 156
(br 51
(k 7 11 0x49cff4bc8d0f9938ab62843be53610e21dfe55be4b946c7c31cb92a6f97a84d91a4d32cb97dc447f8a995c8d55c1c469f249ea649d1f4968e23e54d9681a6c21d96d311f7c8515ca35fe5045ca359f0d125434c624e55205564351f2072543831a6cab26e872c91f434f123e49e6f2d102359030ab1f3286596c95330b)
(k 5 8 0x12f08f55c7c2a463b4dea7dc4455a5f0708723c7b34e3e31dea0d681a1c42a3e4b0b))
(k 6 8 0x1ec8741c21df221e0e54617250ab1edea47d2585c84938a0aac7b549a6081918feab18e7b858a2be489aa465b1d0f11)))))))))
(br 103
(br 98
(br 80
(k 6 8 0x1413499e1b2b089cc481ca61af314509a4dcbb5d8683a8cf457fc743f91a234869e26945936434ff24a79bc50e51d570f)
(br 84
(k 6 9 0x15679c3c3ccf21e28b28e1e474f32022c9e66986cec0f634c04f38685787a140d24dcf70d79878a52698783dd1492a5269809551fe26de7418ec7c4588b2028f9394f03)
(k 7 10 0x1030678f83393c33c9dea3b84a5f28e99e069907d3390f47cee0cf2711d33d5e068d08792780a1a690e293c0d1a1f46910d93bd4263294364f034ca8c44cf64050f21a5961e8b34834a0c9c9ec3e46993879c36720d283819e4868f6a30ae435133da1532a7)))
(br 66
(br 84
(k 7 11 0x93c845dc945b5451553a9483a94c632865792c3c3cd3a2764a2ecf394c4c4951f3ece64787d94589db5254ec444dcae234e62351e0f3a2c7de3011e6264ae1e30114ef334821e8a23caabb469233cc7718c7314e694f8873dca71ee3c54e731e63cd138795cf70d)
(k 7 9 0x24a93947136f749e2650e1e1e5430993d61f3549e1a9f0f14f87b3f89f21d1a0f749e1a9f21af31e24ec3d36a11064f86927d3520687d0ce21e71123f01051b48f24e68249de30d0a63fe863d82b9024f79c3d36a7))
(br 58
(br 84
(k 7 9 0x1251fe7dc74496831321e474733ce033b1fe3fe3a3fe4aa11373d8f13ce1e495497f9132aaf328a7891a7380c7c1ccab8e85390e55087789726b92c0c50429c747b5589d07baaa2d720f71f4045053afb07b8fbce8b11)
(br 80
(k 4 6 0x8f1598e903929257ca34999e64961e2ae267f)
(k 7 11 0x41a648988f92847c9deaf92269890f077a1a4f0392851682aac9e22b90cb3d6268888f9277ac3c8f9967a9ee3d4cb93c4c3c8c7115ca7c13739a349a3f44fc9e2249e0651c4ccdc3e53a4cc9dea0892a88fc95115cd0c88a06112558fbf48f87ad0e1e5244cbd627353baac888997a8732649d818736588b1f29d388559fe23b1f39a0678a247895581a65faa7)))
(br 70
(br 146
(k 7 10 0x548d30d21f2d1272ee1a26c69878bb7fa84285fe1cd391fe918992e66ebb49e1a23aa327c7baee26cb15654946878a12ac2a8d2a33390117239bf53f1f1522e45d9553a2ec509465599eae284a94387fc7ca9a1a7f9be4f03)
(k 7 12 0x419e70d1470121e28e031f09f8690d405461235c92748d3b4c9f30d44d76cb25a1fa7caed968f91f7992b4847d9e6a1a4f2d47e1e176993e61a32d1f2ac93a8e023cc4fc048fa064050349e5b0f1f232e530daa9941726b879230f3a8a8b3786a2610139aaca98f8bb05cc35769d0bb8993949e1a9f0f9898f749d3986a8d9735))
(br 78
(k 7 13 0x43c7ec4493c348f99610341888511fa9932d14898733ce3e43417665a4a5b133b9130f14c9730d65cd4264875d86d1c63a1c53e0b9329321fc8a771764c8fd4fb2c19d0ea1a384521a88a06265760ee8fbf53e65988890bb549f28722265a7c49e2220e0665a64aa32d0d47d311f25540c944853123a7f4c820e4e9f5c89fc4d0323a968612ee6b0f10e4f84fc4e8e8e88897c3ed24a19432f87c9df2f5)
(k 5 8 0x222ab28c88aa465a22991275187f50994548ee65cd4555463f9360fe4dc4d42f5))))))
(br 85
(br 98
(br 80
(br 163
(k 6 9 0xea20e7544883a2433a1c8b411297991f899ec83a424c5123fc98bcd071fe83b36528d11a11d124586722d0f0b02ea64f2449294684f19c9f9cceb1d)
(k 7 10 0xf3246908cd94c3c9ba671d08d93a0e23441d9a7e974758e89fc752d21a83ca5e7732268588d42e4e4a60e21a89a0f29798449744de527ca349b843ca60e758ed744dd072e84f1cd033a88d2657629c53c7c44ea644e7e81903434ef372525393f89c1de731))
(br 70
(k 7 11 0x47433a6c7c9f4273012ee1a51cf387819e3aff43c86bcc4e4e64cd9a335e7018f9dc949012eeb241c50e4e4f0e22cc719c82f9c6bb573fe3a3cc813e8993e493a0e1cc679bca59a23e3ce6e3f20e2ecf39b95c79bfe6303)
(br 76
(br 150
(k 5 7 0x42c8ea174702dc742fc2e72811133d9f48fa1e3daa6225391f61665)
(k 7 12 0x3cbfc7dc344768f0f093c769290a7232833c2c9cbe49c9eed25541ede7692d90f3cc7d3bc7c4949bc86ca55523989257c9392032114e19c799bcc43a829d06553cc9616067598772dd543f5392d9594e61629cff909e63b0311d484a219aa2cd51d206206a78392785cc5210823e8ba4dd2741c8123e3da174726885c9d072ce81aa6a72ace4f248d3126ea3c841567285c9ccaf5))
(k 7 10 0x7990e49d060c77aa1cf2283133ea6c41cea1747e23a5d23a44cf685941839d68e8b21a92a3a2731d3890b2164de1a83aec859254a5232bc3c3d47301368fa8f28e40d0b41896c4d4524a15e3bd064255878879dd037988fa1e7f9dc44eb2aa84f2a682af0fbac9312535daac0c89cb63a89))))
(br 122
(br 78
(k 6 10 0x3fa4e206939163e99453cb6169928e1c88e8fb11abaa49b8a2c8c5d99b354b61e0ca50d15411432505587a3a5dd5c5da1e8ed0e4ef9)
(k 7 10 0x36aa43f952a11254d53120e53ce4f226647e7229e630b2e93921731484da991f240c9392731aec7f4c8571ed527d09cc2d1e20f0b0f3274f90b106226cd9a898da483a6f3985885b34479564e794c8aec2c49d327c9fd4249c55d171f41ca115423e773d9324f92150d1d5275))
(br 58
(br 146
(k 7 11 0xff1fe83d5481acc226b22824d1dd3e42e731f20657a3c4450f3fd03a1841d0f9aabd1e1e2714d42931d7fc9e3e4e48f91e552e6168116623444932469563e50cb31e2548f12a9731f3b91f0a942e3e99578fd0438cf21aca930b292546b30750d1c4e5fe2bc8e87fa9a4e09fa4d4dfaa18388ebf48d818b92068905f19532af05f4c8af44a861731)
(br 170
(k 7 10 0xaf40c51e3b0f4442bd033ce3a43d2788c0423443c9e2228454abc4494f038ec1c234a96688d08779a0ea98e9115c887ca51d44479c068e1728d26e2254efd988f90ee24e89a48a93888953c7453c44ab1f)
(k 7 10 0x4050f1e71320e475237e8fb28f1323b0754abc4c4ab9fb478991d83a8487901938a0aa48d49e0f1123a3889f2871d9384d4dd132e501469111ed4311d7fa83070eef354879913a3cc44fc44a3a931d7ec7c78879c4ca7b4879a267a22c83a7cf35c8b323d492867e9e7130fd898553c61e809690b933a3541202f179c7cee2274723b0720215c3bd1d0789a6480a3d5f35)))
(br 146
(br 70
(k 7 13 0x10f4046706599a16832ec41eda41e160791cc674da3e18c7363954639964f112168182ac0e1a0e71d15566107a39273f63a7313e339563e4d24e879fe3fe6a3fd0363941286ff43d010ae9f19e3e7713e20e735d88927cbb988cd0ce7f95183d642e75183ca68ea1)
(k 7 12 0x27d0b1fc47aec1c4479e4aaa921642c4191f0311e3393f1f2aa64879761e4caa11f2208bb20d5212740912551f221a8321e166588838c7c44c1c83c04bb0e29f113311413c63a5da1e812d89923a8111245132651fe819e2548bb7c954ee1948ea25429d))
(br 50
(br 154
(k 5 9 0x47c4e97249c80c7e1a23f013ce261433ccfe5da342668e2aa761e771079c976af)
(k 7 11 0x4c547229027f0a9c3d012293e434a1203117cc9c4b4f3898f34063e40622fd24e63a26879e643d42202878872ce0f4b20ec720ef3888f34043ce6e43cf389a029921e809e6b98fa348783ec35070f3a3c3e52088a068386903446028d3f64613b9ca530d10141d3e106c746c464e2e50117238d0ca1a662028d81c9ca39f2988f30b94693f4588bf63f55))
(k 7 12 0x40a7447e265c9f43e83fe3a809e61fe1e8911d40be53a4043ec4c172f366c7d1a770a987976af07ec8d211e25d9531d5787b2931d24f418f87b5062247c2a4f928c453a1770d10d4861f1f07da3ea93e4ee44c774391f3ee4311468b910fb4a74275664fb349c87d898cd272f91e22748d79c3e3e772468f851c760e2a4bb89abe6a55))))))
(br 79
(br 66
(br 84
(br 122
(k 4 7 0x639a48f9f615d1e23f113ed8e1a61a79222a1)
(k 7 11 0x485252730d03d91b0dab9432914789a1e1e71f0f679c4e4288a4b5910f41d23132ff23e86bcee641d11436ba43d1f444135330d10621b573195339c1e8f452225160243c78c067a47e4a29e1a15c631cc4058e47de33d23f254368e691f68f8f155d1f8089eb1c8f94347e0e31df641d1f79d16224e5414d4af878a6c834c9e74586885a1c858a4c3dff431574cc344dc7e4a55))
(br 76
(k 7 13 0x99c4539485254b478a5b31166988ef350655dc9c43d0744ed22730d17659da4f185818ccabb20e4e5501a4c6655d8650aa9d59a347f9277898e4344350e33bfd764950d1fe43e1a794b487a3e93bc54e1e3651e3312ba6c4047bca4f1899274e489a3f2d4c463c96168782aa744db1e22d3)
(br 52
(k 7 11 0x52e4a87ca494cb4a38ff43eae42e0ef10f10caf726b0794887bc5070caf779a24399fe751e620d272a87320ce221c7fa1e86ca413e1ef34d8f31293c64f131e70b2530f25243de7112530d69a9c79893a0e731968a41d0b1cd1e3ec9ac05257f87bc4d0722683d0c3986531c9c87cd652bb)
(br 68
(k 6 9 0x32cc72708398c63906f398c2ca2886a22f398b4c3fcf1859a6cd2ae106c73fc92bc4ea11fb2c2cd34d5e655086bdcffb889a976521fea714186bdde69b)
(k 7 11 0x66c2c6314e8719a87bcc29d0e11f88d1531334f579a04789d444478c4c48e4f0d4d8cd26c838590144442e730d698ff2b2f11fe49d7186aecc61fe78b4c83891c3e1a0e698c9448eaf0d7faec789fe1c4e63c50d69a9d0e20c8d142630c641c2ca0ab2808c71ea80d1622d33a87fc8441d1fa290763c448fc0463bd4514c788a2620c8d4d60e7fcc4958a78793150c35e679)))))
(br 58
(br 122
(k 6 9 0x65505f29d11ea108fc4d071770f9a88b282479cc2225591a0c839415562263938459947919a4ed0616b924e8393a20d7220d8ea9)
(br 80
(k 6 9 0x6723c5d95220e3d93c67a386149c85aee62ff1a60c71342e6229ccb44e3a2a47ea4e6334e4a44cf334d0ef110e1e67ba4f2923f458894589854a1c94a360e73)
(br 101
(k 6 8 0x48cf334c0f4f1235ff1d23e639fa698fd93c445d945274234ceb93c63e0715ca2c7d98e4f1317254e4e7e835aed1b07)
(br 136
(k 7 13 0x63a3ea1aa4a08c663aa72728e2ab4c11f27a98d3639730b1523f47d8919e63f1ed7247cfb63aa41f6c754b4cf2274fd0e644d1f66b4cca1ccbb0415ca75212468728698a3ef30e6b346d1431899275fa0c239acd1a3dd1f29da611f41e8a7327420ce64388f96caa20cd2c75488fd7c95a3ef323e9789d5364647de6a908380c9d7355)
(k 6 12 0x1a659bfcf1929f70f172a08b9329e313033ae4f117278dad0b89869918f12e40ef133cde25caa4f60ce6916c3b9eda6275662a4358ca484b326a34e71f)))))
(br 78
(br 122
(k 5 7 0x7122c5c95283152f30617c9528720434e5a49cca99)
(br 101
(k 6 10 0x4c9275ca34449024050d5a420c7183a1b5506b8fa1af12acd42e4c221c235273c4d6992ac949a843a5218d332710ebba28929e221e4e41a64aa2268fa0f29669070ef131014955593c457265)
(k 7 11 0x7891329ed25ccd43887169a17250e6439944495342e4a20e35cbcf3262669730b32cb420d1a23485a044c9564a264873cc418b9398fccb1111a4351f4391f7990f10faac7d130ab0d9a88321c4690f4351faa8b99aca48f88d47d72f31e29932840a1d29264409145c8f14c9941531f439564a77)))
(br 102
(k 7 12 0x1e5968d015dfe8716729348b90f2870c32922c9444ca72e63e41d9622432d1f7f9e28711e16d0b5c9fe0d71f78a664a55087b4d0b2161a555494f369c7c69a263f60ecb4487e9a74521643c9443da729508f72230723e870f7898ff8fa0e41eaa3dd0792ca441e521a4b9a2bcd1a651422e53213279ae502f5)
(br 146
(k 6 11 0x8f28e7331c31e1665954388ee65ae420e9c8557cd1cff399454447fb2d761a45554a1c3c8ca2630b0d71f32caa991ee7f873838a91ccb320e8788a3e1859729)
(k 7 14 0x25b0f2031f18f11434b69119888b1ccd3290738fae43387fa0f29059d5ca1a3a4699146f3279293ccb921c5c99d7621cc24a4f322289be4949e6b93992357c99262f313279c8479976871233ce1f1f1fea3a0e21e4e308993cc79a1d76cb2ad1480927899298383b8cb1306534c04b98f90d095a3f0d2ace42a90710f0d35c9c41d727c8f2226f92aaed9735))))))
(br 121
(br 98
(k 7 11 0x4e50263cb407b53967378fa273123e91a7231e5b0104d40c77538a7404538b33bd25fe26ea707733acd8f1d28a1434b0ca50aec89a468514e9bc0e6243d374ad1f9cc342150e23e7b21e8fa5a7f2a685539034b49788731d1a855983d8d369555520f63bc7c8fc3c448fe3ec1d4729)
(br 122
(k 5 8 0x69a9c516221e6624e54996a04909379c8a9c8485cc50b0d1463f9524450f6992d85a741ee6ab9)
(br 66
(k 7 10 0x47e1e0b346d14a98b346cd6272910f42cff8f90b15c46a169d89c849090b35a3e1fe8d59c04b284d9a6a713aa92ce8a29c85acd8f111535966e1a54b94846db6722728d9a9214d6621e27f0831ecf25a5e2a90f278a6c4197659a368b0d)
(k 7 10 0x444cb17265bc49d21a13ca98fa2265a34b691daa8fa86851b34599725b8f8b929d97350b328e06435764c5117e88fc45a647d1134c20e4f519768da28a707d278eea308321d9621e4be3ef13ba766a651422350b0d63e903446aaa94184687d549dd6654c5d8d641c750b0f13f952859ed4e75))))
(br 127
(br 98
(k 6 9 0x21c18cd311d98c0cce9b11e3daec1e47d478850c7809e5362ed1d18f013daa42ec639ee462ee06a7092c3ed221e771768094987a1d0ab3)
(br 146
(k 7 10 0x2ec2cc960cb4d9b5768d043aec5dd54f136a7440ccb4386b23c3da9d9a47c439360d6875dc0ccb4695440cce3c5034e83d90e8d5d99415f394d9a63c4d348c78ace0229c3da8454cc685abcb387886a1f5324e4de170314e508a9358574dc8c42d0eb35da1447976548a95783d91e55234a623c93b2c8b81850a025c996af319a60d257a3c17e3a349dd6675)
(br 66
(k 6 9 0x10f21e85c846983c91a6b919f61ed2334e3e28a8d59c041a48d9496d9c887da5399a87b15215d37530875da368b0d)
(k 7 10 0x78abccb27465a3434c7b2ce3e11d35a7596246bb2e55f3520234e1e3f465a35761a67ea031f43c2ed1b0daa8771671f32caf9a9942a4d31668d8f92124f494ac69c061e34c791968d1a6a18e849cd394c3c2cd1a7e9a71f0a72cdfa2cd1a2ccaf32cc669c76aa41c771a659c7ccb03cc760e1532318cb380abe6a75))))
(br 133
(br 122
(k 7 11 0x11149449d25a997286a6f3929298833a9e7247893aa7399b85d56d9bce61a7910d08f93d262224ef99a85999459a3ea1a6f0f92813731c94cabb988419e43e8ea8f2e45c89298ca79b99673690bb9892547853cc61aa11074790723ea75c8a726327a9898a0cbb174698c553ce66f2d)
(br 98
(k 6 9 0x7d5492550a3c9c88d19433cb56620696a0c7b5391d1773150cdc4764220650aee6240e730d11e3d9364e51d4056626c919ed4ec7)
(br 146
(k 7 11 0x172638b931c9e699768d2021ac6d879769d10347d9a34c8697263c44b396663c7c43a6e63c0d1a5516649c86a3e35c0e022e410f5981a761e9c8a106f21e069d5d9945d8bb405399b82facc32aed3a12798da4a5ce61a4058e850be32857a07695c8599434749d07a987b34cb3639270c6a1966af2d29cc7c4788353c0c47a866e75)
(k 6 10 0x18e29298a74c78888343cbb968f14b60248c5dc84b6ce449d4e4dd773186a14698b9968751465d994d24750f2265caec3c88098cca789d55e3c50d10d468f131d0d93c050b35))))
(br 145
(br 67
(k 7 10 0x19c85314809faaf0c53b8fa35913404b22065541aa4334aa36886c050a32c8e9f2d34ea9c92a267e849d969d0d6853160227489cddea214af32c4867e4dc93b2cc67cbd61a55493bd41ad3197c9446cde06bb)
(br 61
(k 6 12 0x1391fabb1962a4bb32d1a66a42435019b954202af9a93715ec77e9a612188b1d5275125889f631e0286a1429d8e29c578993747e1ac51721729b34cce34ca9314ee48490c4c5cc066e3154e445eef5)
(k 7 11 0x29cc728b1f0b9338b9a398e2e5eefb1ef251ee548a76995323c9d2e64ef50bb92a3e538f5938a763862aee6f0305cc9cd62a49baed1e555f64dcc76289d4dcb98fc0462952404a78fa6e18e832af0123aa71574451a7caee4f0d)))
(br 151
(br 61
(k 6 8 0x51c7c698549dc5c99df71110e50e4a23c6b808a350cd37d8cd2a469ce5eb0f10a628ca2ed022ed721947e952772e66e23e752148fc95e313)
(k 7 12 0x1970744d012036d0f2468da4450332cab253d42ab148096623af54950124abb818f112d2c98b0f40462aee27570c64190f18b395990f20692c1c62997135d9944294244d9610659c1c2cd0a50c3c65c4caaa4b0346965297250cb5588cac2a4f189854bd61ed3))
(k 7 10 0x10669a3ef90f12c96632c65aec2a4aa3ca0e4f0d11d999a62ce3f010bb9b8a721abb93c0c2ce025d9061fd273149295eca16624a6531aed1a0f2aa91a553d4c58ec1c538a886b93a86bb8182a91a9d13911b0d2aaa50623aa91768d10ac5598a714e9bbd43155242c05a70f))))))))))
(br 126
(br 85
(br 143
(br 78
(br 152
(k 6 9 0x1d49f35c40cba206790f26bbe4e652d03919232cc938f1abc4d3e670e68a8774f8776ba8c4dc892660629c3c91295495e2f3)
(k 7 11 0x9bc9535514b087f13e730e677acc747c8aac762a115451f252de2a4c764a0e643c74ca27c8b1c4fa3f242969271cca992832c468a28b1122721524fa4051124e58e2b498ed1c3f90e1930713e64c9d4611727194a714f013cc41d163f9d415ce6549451f64e9f38b0c3ceb28e8788ee711254d4e29f35df227cd720678bcd121c43fa24459944f9f5322249999537145328fb130ca448893bc959255))
(br 87
(k 7 10 0x1625c9132e592227476b9f418e9b0da8f548d74754228c4794751b2489b5d12c50ee479461946d1867980879132249e23cc748e9f258ce4ce1f2a36ba5440d1e11e794a8893c4819e542514224ef1d1f55226f1d1f21de3aff22681c2c9b8ee495014c58f232168ea260ee7b91d1d3275)
(br 102
(br 60
(k 6 10 0x26c8d10b30d5242cb94d9013cc9cb5d2a1dd1a7114229c4e61650d3f474a8774699c99a0691959445e6254a161a3c15425b163a0b626c75473a826a2c776b8572347779826954248aa26a553e99)
(k 7 12 0x28c4c9fc8c9f2469422548d5c850cab1d3cc88a9347029c9b393fd8d326707c9721aef9389cc3e851464eea34a8388feb94694228451a548d23d5223c67146339dc799fd333f13e4689c86728dae957c895235722347118675548553141c6aa268414a9d5328b))
(br 84
(k 7 11 0x1d48d79a47450734a8730b6399eceb1d2e43f8f1234e61d4ee5151d50d1c9291a3cc438ef1d4ab0c4058a4a9421ae9523446d1446ae452426ce52a5253962c764a1323dc74ea790d73e8d71f4269392ae3dcdcbb1d628774dc8740428e3ad74a83dc74838a6246533bd1c23a773db0cea8b)
(br 81
(k 7 12 0x8d2244e4aa3c4f29507d4c91a1e4b9172bd4a942672022347d2253e64899254bd2847cae4cf270324ab1d0ab0b11a27d2ac3125339169fd1c9a1e57a325430715b52e161f479ab6b911227d2a55b38890c53ea643393e95a39dc2344acfc4a91b2528e4f8998e91a8b2684768e953b84c5175f11b4747542d7)
(k 6 10 0x2c48d0ea8e8449473cc74e64648923a799183c99e06951163b9661b43147591a06794d86d206793e835d124f9344594c45acc8ac8c3fc0caa99))))))
(br 131
(br 129
(k 6 8 0x98c54a9c9415e7e5045da822ee93271433f97739af84c5326f23c1e6625727e14325a0949496721129d989fea71d)
(br 94
(k 6 8 0x1469f3c913310d7224c94e90b51c9c669721ae28d3f49147419384a9e48998c541e5461ae792b2c94e86b9e59b25)
(br 87
(k 6 10 0x23b3f4cc2629cc651da191599bfc98a5a2e66644cb99b91d9fc2ca194628d3392899d9c8b8a85d4fca095278a2e27472320eaa928ef192889098a54eb393262a1129cc541d4959caa63b53)
(k 7 13 0x14124f1d04caed2a4c53b0b1273c992c310ba4a8204e917473e99b499991396a325054728ecd9288586553a7c44e8e85b5c1cc8999d3ebb988a90cd4ccc4a1a969b8c39faa71913a264f2144994a8a93ad263aa1))))
(br 147
(br 81
(k 6 11 0x5dd4c22c9d8a89f506274715392a270b28285cb42e49d32a2a10b3b9bd2b111160fa42d8a9910167a54a19f698a4a9d37c0c42e4a4b49d5d9476b945474a29123fa7592a102ab253a0ce4f9e52abd)
(br 51
(k 7 10 0x89c4436913464faa111d2e6ba2c4ab030992c4628ca6198895206992acb454d2a54d3223299115a9a56225e94924627e269909fa9a4661c65422827dc750109937aee06cd0f952501a28a1b0d112d943143928fe060aaa3a634b4d4ee50d014c4d7192fb5e8256626ba3af91454764ac9155988a761c65429d)
(br 71
(k 5 9 0x85a3b03929427912a3ea2c459031aea1218fecd0c240caabb)
(k 7 10 0x1164ec0d110d74e9772d0d74e89d96845c047d35e22531ae2ee5a206c927cd7458468fabb2269f05ed4e26d74ed5c23a8b23a9da38a9c665a2757a1f71d8191988d0c8886ba74ca1e48b6293328431cf21d5164ec442ed4f2d298d72269f2465dcb48193e35cee9d1924f8cf6ba2eae0f23f916a123b031768c88b1e5af1109d7f88b4b49da39de8699))))
(br 155
(br 129
(k 6 10 0xbb3ce82a985da3e460f2f315e8f19a2cc8f112c5ac8fc9c8ce798bb4795423c679c8995d939225e73185c94a08ce2eea713)
(br 137
(k 7 10 0x4c93ab30a98e9925d9e67d0b618a99262775dcb41ae98985154eaf41d63a64827c2dae5d89527ec5798a3c541f4a4c7531a9aec47692cd33a844c87535d12132750990fea1a9c7450b24d78a83a98a7b54976af)
(k 7 11 0xf90cd50d0454a724e55f1d0a72ed424743ace4bb57c6411f015484a93c3aaa6321f4474c93ba668f8a89523c995d9151927997719508cd5ec8c578a115eb98a89692357c760217731544a9abc4e99abd2b20afa9ce4bb98cb64b0b)))
(br 127
(k 5 7 0x31c63d042bca1a0d1c9aa8e475e3330af26357b3c8c2ed5f19)
(k 7 14 0x274fa6b9425ec546bc4488c8c90a3a08d264a15d9163c95e7b3ce62284bd17663cb4af92c2c19d414e89d888a3149669467912578a8254d425ea74a0a224cc44cc5255087b5e8bd9aa2c379419aabdaf13021b5e222230109588c664613a54a031d818b3858a71425e82668f251424c8af44b145a4b66a1cc87077519110eea12f4e7472229697a5779b5e273f))))))
(br 103
(br 78
(br 140
(k 6 8 0x8aa4a5b13f47d3e54d234585935d062a691bdc389e72f4dd767702ecf3a9ae51a09b23ea6bb3a91f0e23ac9d3ecb)
(br 137
(br 152
(k 6 10 0x20665a3451cee81a9c206893e51a40d32a3206234eebb05e955154c84c9547d4283b99c3ca14e628e772143ea65760f24ca14bd518519e4449723cc9d969f)
(k 7 10 0x27cfb1471f1064f946d7125468a34f8bb4c97217651d059249d1f14193c0cbd7c9544c9033a88332d3e7d8f31969f8f8979dc41a7dae9710e33851af4468eacba98bd14e3f90ecb9f89fa1c8d32c6ba0cbb3b8a499c888a0b5d7a42a0c88aec4950a5ea8c1f54619c1f6932731b2d3f47))
(br 143
(k 7 10 0x77292a90f918651d263a6b831ae4a3648b9264f91e4c9063999311f546f14fc547988aa7d453c8a2c74f332850d3e61d1430e8b671533faac4429ca2ae6620775ca2ca364861d2433a8c2a8753985961a9e3b03)
(k 7 12 0x10a9fa38c9214cba9c9c61943a08c92eea6ff0c95ecbd238a851b248e9213e559193412ad0c48d76798a98ea3c448a32ed325ccc6072523a149428b95e9974705caf5ef238a91d05c98e6632c8591842cbd869f14910e2652f0397aee22fb))))
(br 84
(k 7 12 0x10325481b14888a3818f13fd0a5f0a2c7cf60d21ee3b1f7f834a3b1f40de27508d11a9f7989f42842c951e465110f1298e679c7c5cc4cf6518f12e5873f25e7f90a3ec8f2e6220ff3c4eb1d12f3598ac909797bec978b93c64f01818512347b11a8e8f7370c9348973d93e8f0f61cc6348d198e8752152564bfc51d2f349013d86928e851f53e2c67b1121ece6958ebc44692ab98fa2c7fa2a8990a2e622f7)
(br 81
(k 6 9 0x1032268d0f249592bd1968f98a32c8ca3e329a52a8f12581865a5481a64bd93851d1d348cb1a53e950f21a50abd0349e52a26d0a3ea663ef1)
(k 7 12 0x23ef10cb1ec3ce3e1e71f788f39b9a52a1ec4063e899a57a3fd1a206554ca9c658651133d91341955324643dc4c88a3e44d2365c54fa0f27b11f4448a1e4f61ed969f4a937246cb20665c4c0aac996836ce5163cc7d1ab9089b2d1a44c30996428d278a54991133d92f48d133b91a12d939ee2ac6432ea3133eae53ebb))))
(br 97
(br 92
(br 78
(k 7 10 0x4540cb111f88fa7d974d21683a3e3dc96a3216eab278892f404c98184fc7ca39fe22e9a466bf276598c8884fbdca7125398c6978fbcc20e93a8d3e27d2e23f013f896a4a9ac04454d6328f138a7d16454658cf2706798c1d06bd)
(k 6 10 0x1e67d1e64a984a71113cd1a20cf34aac423e6124e7ba0e8f98d3e47de620e1e63f4d11f30af42172d308693c883a3e795ea7c4fe3e47deef34aa8c4b91611f92bcd1a0978fbcd2aa9))
(br 78
(br 100
(k 7 10 0x22c8d51c0c20cde3188f3a90308f92c1d1f3ed0eaf0ea4bd1941d2b2f85150e651d64aa10ca22b2b1ff1941cbe41d194194323c32c7ca192a144548ebed0111d50c94508837fc664e1ff5906580d141950f1d1f63e4d54d1d44ad33a09154968e9aa1e0ecb)
(br 124
(k 6 10 0x8ec9c5e9422f53e143278ec944797a818a09e30311d9292a53a84bd93cac0a323e4e4b98c8724e758e898af53f1f)
(br 84
(k 5 7 0x29c95143252224943f94e4b9d606711061f53e10e7d5150795919495e685)
(br 140
(k 6 10 0x454285e6971e6f710a80a3b070b232ca18ea024f8973ac9c0eaa10b2af97bc40eb5752c32d49458c7278e8a6ae28532d3e47de625c508a765c9e56ff)
(k 7 13 0x88a4a8fa0e41caf27e31a0cf320e8aa229f9894580893c745390e4557a80a3a6720c4ae2a10a0c71533d1c8acae62a2823d42738e9d44288ac1d1f6588788888cc57a9fa4843c0c3ac9c40e3b0713e3ac7ca990b10b0747cc64f8a5c74f381c96b279)))))
(br 127
(br 84
(k 6 9 0x972540b392c0c91a331f3aa2c6292a24aaf12a1dd171f3a88fa569722c95a69ec418754f9431dc3ac1d161d43ace483b255e47c29241c9d929cc65ee8523a8fa4a12f1f8c9eef3)
(k 7 12 0x29c2c8f234a7c8d08d08b649068510af310abd4bac442871214f220cbd3cd620f2751e6975388308f3c9d55e9524a908f39885e99c29c978ebcc5ea7c988978e9d42f53e25cea799a6922f47512f1f4adf2214754948e9498fa4aaf6487d2346695e4bb144f89779a545791f4b9d425d27959e664a1632a1))
(br 120
(k 6 11 0x41c42e9210e5190a4bbce320c634d348727c754764e0652153e3ad251983a8448479c658a22c4ba85032bcea1039294940e568727e4ad172712595992455254fc1d0aa9)
(k 7 10 0x23e9f0f2a3234234c54bac43a91da492b7c992a12228388d1d63e2151f41d1641d119faa427cf3101348eaaf4a8690694a8c93cd0a97588750f38ca54649e7251e62bd0e3ccc91d52f1f2568e9922932b13e3aa3b19326a7271924ac1d428f)))))
(br 79
(br 94
(br 78
(br 92
(k 6 10 0x32ca319624a45518cb4b9e498833d1cc647cd689055308f13889726af10ce7332a2ca392e7f88096444d1578915659473193878cc60e24f0b0e313455ae83)
(k 7 11 0x13509751e2654e0f250ca1ae791c46192892d060e1e45248322b262a123a3bed1f88d14308116392f83943995324b496aaa5d10a339951208365a1c214751947e5397c42946339ccf222a83a0ca71331310ecb2ccc447d317c841d54aa9273c66a44488a269749e8a654c8cb0ca8b13532a146b9152ca0d9255))
(br 92
(k 6 9 0x2467b19cca4ca2c262671ed2a790f603595506654c8cb19d1232c7b3ca5c22a8f9acaa2268aa168f9e48aa0e7ba3e1dc83859852aa3)
(k 7 10 0x3a8f6a124a32a144c43cb3466c2e4a48c90a9298b4c3994e4864a079a199e921e596cd8f8419e4970ca2aa2e0eff097328973a84586b4b9548fa26654c91544c98c7c3c83dc7cd29728c898a31cc798fb352a42d071661a49998c4c9888b2ccabb4caa515353493566c7d0af1)))
(br 121
(br 143
(k 7 9 0x7baa41cd53450a925e32ff0695182ba8d324c48527ea4b3497508398d73f54bc4255461f48d09524a4a79266f74b839cfc7899cf70d2889e59ab90d612b192a4e632cfa12e994649fbc4aa4c488d1478cd478c95729d)
(k 7 11 0xaa91d95c450b10a254c72e6223c45789a16d7226464f1232b923285a48256329284baee26f15089d2269796cbc2e4286df4392a220b3aae856397323063d950b2b8c8514551f492cc65a1f53188a744c622b989bdc52542658a4a5ccb958a110a4eb2c1776542cbc5089d65cae32ff))
(br 76
(br 66
(k 7 11 0x4c51949424a6265089928a4a2369484ca550552f883249f49287dd247dc0525a982f9112a9ec9b2029298e464bc4ad194c623234192347d0b69b1c1471f0c6419470706398a4b13a39191432525a98c4c51c7e5e4c4b28a79ac7e16f10abacc98a92a1928f183925167498c8a725491c963eff)
(br 74
(k 5 6 0x3c429de2d313669b1c31e2250aec4451f2a9e2a3)
(k 7 11 0x2848f8ee3c9e2509f44958e3e90b217254e835c94639345c98e7d17251b343887192a763e0fa2353b45889544b97628c978fa2216641a5c78a8c44d42bb3e8b323f1522649e3a173072ee16888712e4878f96c3ec91c7e2a47d2e42c2ce4b1f789dd3a650899f53a2ec78a5d4208b899a6f11253196669bfc69b1c3c4fa9d8f8bb262a28fa2ecaa9d1065564669b1e2275)))
(br 58
(br 80
(k 6 9 0x1527b2143991d215a68f10a1e48f99c854b8733dd5210a8fd1c8fa5da6ff0733c8675d8495134767e7b548ff23225c8589cbc4ba8f1f42c5551f3cc75a6f1)
(k 7 12 0xd378b340f71f1a4e6c711132cc21fe7899cf734aec338e204cea75992c641c64a3cd250a0e63eace3e124a2be4591e6220be54cff2ac65969d078a2e3e106c78891f14989a3f450f1223459e947929a50a41ca49494663eff1494763e2ab3f3de22c707328f138fbc4f6a9))
(br 67
(br 127
(k 6 9 0x9d2322ce0e58d4334cb3a4a14525256692a5250a50d1969a842564593b1d12a4293b19919a6cb19a1ccf246478ccd2345859b3421516a9b18a732d3b1f)
(k 7 10 0xa948c4693f23e89a0f47428d32eca91532347d1445626658859959a4281ce8e855485d12f5d90b699a52af11a693a5e50e3e34e164b4404a94292b1132c1f439a55631f91b1c69888a0cd3858779185b3389190c248b2631133ea2c2c9ccd3428d323e9398c47d9247d3f8cc8d969d))
(br 49
(br 175
(br 66
(k 6 9 0x12735c89bdd0710735d16698cd33a3c2468fbdd524bd0b217071a634d971f58b1c508c91a5122a4aef1089a0f450f22ccc4be164892a8790f28cac42a913a3b24fa9d)
(k 7 12 0x5c996890caa10cb6391f5494206513546135171f19a54844a8cf31124e89a0ecb5c9f447ec66485cc7c2ed72cb9a8ca8d1722e4559689749c4689732d14939f62e63f15888f141c3e87d31cca2ac9d969d069518698f31f11f69a84a3b2cbb788972ec888791363ea31478f92751976cb5c8b920e93b2d3a95))
(br 166
(k 7 10 0xa10ca23cc7588cd1847922d7223e50c55527d1960cb388f2b90ee659f62a1f465ae4ca9d0611a59a25cd32edfe176490ce7b8979698415cd2795c81e66244d1f5c9dc51d72cb4ea542ed42164494e84ed14a39f55214789a3f4528e7d6493131c7ba4e1c4a1a3a0e732621929da3907639f562176a910163ac4d285)
(br 66
(k 7 11 0x226f71ee4ea824666678c9d071194e898a742b93b5731e3e15531335ef230aa262f707da4c9d3a41d496384ec9de30b0d79992d839434c47d47d3a49496c9d2347d8e1841f63e9d78d1c5090747d524959215cbb292f747e32ff)
(k 7 10 0x14251d2344465cd57222d527d0e22a51e6391f0f2cb5ca348a839a3c712d91944d253fc30a6a8a93344d4392c9c8a88d92c7cee51c91aa6a387d2ac9d969d0ff1fef9308bb2483dea67fc653a1244b51f3fcee2ae93c8d4765985722e4519965714765a74f295))))
(k 6 10 0xcaa111522b1332de231d621cca320c8b18ef754888a3e65c54655c9f43e848cf2b923e48d967d8a87c992659f44bd0b48d06b932a742a663bdd5254c8f1a6c7589454c4731f53a85)))))))
(br 94
(br 127
(k 7 12 0x165314978c5286a62a6571d47ca5e83085578f94e972c98a8349d42bd432ce72254992629daaa0cc985c9498809945b4d621dc9b57ce4ce4bc9cc2c25caf9cbe4ea26459972971255ca759214e9d0f29779c7c1d5164e4c95985ca929c897d56631510b9889959c950707)
(br 121
(k 7 10 0x1eea30598e7031422cccb134bcdc14259a5e978984db34349429aa5e97085292a13499aa38fbc47b93147c3c8778f9397ba554619cf71250f7318987b889e52eb91251af132ce3a92f92c7eb24468a28caa9fc97a0cc92a87335ca990397a16892069aaaa92a666223f350f1898831de173108385c95729d)
(br 133
(k 7 11 0x1fe62a112a1af314cabc1ec8353942cd202649212a842a4e224798a8890aa99aaa0c43b5e629d0aa132af19221602a334828e3f39668265074712a4cce662f113a1fc454f14ea0c405393c60e7b9ae8b4c835a649506b4cb243c539556628351853a242b94e154af32a64405469535cf6b9)
(br 145
(k 7 8 0x25c3da9c429323dabc1ed4e1ecc9508855189710e314f6a725664a866e732d22c5322632b20df220369264c9067a2a62f943a74224889398fa2cce15e891378fa2e021ac4ea9d0614ea30798aabc2a8f24aa5cf6b9)
(k 6 9 0x6328447d424cacc22641d170634c8340ed620c59404c69d0c98990650bc425e262655e44c972029922a898993260ea312e45656a1788226f145532af11f998951e626970c92a87f0cf1f4aa8d727b)))))
(br 76
(br 127
(br 143
(br 121
(k 3 4 0x3347ba5c9d162d3)
(br 100
(k 5 8 0x18a1ec6b26e4aa908e98e6e0ea4b1de4aaf09685a3a22d1ab324ab9)
(k 7 10 0x9529c45ac418cf6af046a5562d314e5c825a470318ccf2b136538f710a4bb4d6618c9b94e7b21634cf6319dc556167c94334cf64b5787b49c539668d9584595e6307b1dd5ed3a39d42ab03458a13183ccc4459a739468c50b36987b18d5e75032abcf6673b844a72298a2bc6065754591a2c3b92e28516d3286a4a8a2bc3a8ca8b9cacc971d)))
(br 129
(k 6 9 0x97b141f28d49ca7aa927a4c7450d331f298a263a29f314e6162731d7895142c4e6175915e45890a728f5dd4e6e4c4b3ce4137679897735d464725)
(k 7 10 0x1312cc92c1c649e654d764bca9cdd671910b598630c75342e4e14e59d54a19a6598972a32f79c64ef491167b91d3cd9a10a4d98cf324af75d8f31e71969a843d937a9a5e1ad53272f99193728e75166bb326162a2f1273371679caa3238e9334bc0ea35d4cc659c94a1aa69bc760e1744292b3907769864bdc59aeea73725e8e91d9cd0c25435c96722ee6e0ea7b2c4c912b1da1c8e32af)))
(br 121
(br 143
(k 6 9 0x59a5c668b35152e54a3c514774b8a38193522280d1451c950a9d10e29c953d8549ec4eacc9614ed313ab33b9350fa66ce44bd0b4504a90b21348fb4751bc420678a543e8eecd5193ab9)
(k 7 12 0x31d375245b2467709894337918a925c4bcb478a8434c55b293a3144b8ab654958e8597c6447463a6f2d80842a5ac70bb96cde4b0b1665d83dd663ba5cac8fa92aae854e97224aa11764b9472d78c4c4754f0b3639e231e432b02ede367438bb0aab363878a47674bc965e48c2cca72aa630b9bc0c153552ce5631cb96b899c644c68a5cc4def11))
(br 133
(br 120
(k 6 8 0x12147451d5f3112b2d26e9791d8189596c04262af8a851c9e5b072ba2544ad565a12b598e955988b32023ab4e6a0ca19d2a3ad56731f)
(br 99
(k 7 12 0x26c37aec9292d9c92d7b9ec49e4a838af0f72d9b88aa5b071373d8ca5cc7c5c88f1dc6557c96866313157829cb5734de0214e9b0ee5c9f28894b9887d14f312e6727b8fc8c9ba5e4bc9288798cdd770314e4052507723cc63dcdc23cc63dc7d5ed323a9692f808458eb590ca3ac763e1b443a151d28697a6e55928752246523a8acdc5f0da428655548d3ac9662b3)
(br 92
(k 6 10 0x176af47c274a322e3e57a07251761bc7740c41aed3a65103668af809ae40d2d0af4b4fe631ed76950775193a2bd035d99315)
(k 7 11 0x131509e453a141ed423dd0abb0acce45dcc6d241c5da727ba99010f6319a659ce4eeaf1767b9276ba0e1aea113150aec4758a92a2aa90bb4a892ce4bb40c31c54eaaf9ba3c4854942951525078a9499a91f0aa32c06aa28c5da3cd723a3dcaab392883c74d70cabb0af5da075598898a8c59a62f715f0715e34d0ad7a99595448e91d1f62b49045a168e8e9ae25a852bd035dcc66e9d))))
(br 145
(br 61
(k 7 9 0x4b976a12a6404eeaf15e4952e8f895495ee19a5da84455013aabe6e8f0953689717664abcaa66ae429e3296864a02851d55e2bca72e4f918a14e674ac64c094b2a63a5cc063e1941c6aa750fbb694e3ed1f80a147d91d8f88798a5622c7)
(k 7 11 0x1ee5dabc22cf754a3c7d88514f039887ca8c81a0cfa5148526e53c0caa2ed5e9d1154e822caa4ac4445c7d46445762ed5eb9042ac4af45847a631114f034184dd2b97911a1a0c34a3d76c70bb578a92bcbb4788310a81aec92a621771388a3f452622ed5e8f93181cdd3a2bc41a7e570fb8890157d1c589371f0c6889254c5378192596aed8e87))
(br 61
(k 7 11 0x2eca1aa689abc6992d839017d8a92029735d07a995347e6e8f0ee5752a428850966b90a3ec7d4654cd30eb2529e950ea5dc4d4254d1f4950110a23e773ac4d5ef115e248cd2ed2a12e6bc4451c7c8ca2a89abcaab915e2bc92a931d35c8894c58b4e3ec7)
(k 6 10 0xd311f4b90ab32bcbb1662ec9631a3c418856984298c8a87d4288d3eccb035da745d86290ab38f8830ae324670aa4b8facc446562ce4abb81b1c81903548d3508bb0bb32c0d1334d5ef1))))))
(br 100
(br 121
(k 7 11 0xff2aa34851ee2a91f5c8969ee8558a5c4291f5151aa308f9a4ea23f4523e1ac97819a64a18e8d23e8f9f8851ff1f7baa44be32232bb0f73a90a979b85d8f74bc65fea103ea143e99735898f11e3358f88fa26854d64242c087b3cbcff35943031e31f928cb197250a19af252a8833ea16329d)
(br 67
(br 127
(k 6 8 0x8d214166854bac4af10a2155ea123e8183d9d45895735a1516232c5232850ea42c955ea90e640cbe418af23aa147caca82284cf039284ae3b43257231218f88d4754192c0d969d)
(k 7 10 0x166af54a3c1173320c4bc4c1ad0b0354bc4418a95989b10aa981b1c49501998af4185d83345a162629280a2692e0c5268aaca16069d044e82a9a28818af47aa49f8655792ea19b89f95ea96391f1ac4948aa0737508bb5799c3ea8a8523e485199bb2d3b23))
(br 127
(k 7 10 0xc50792152e5153a5708b5088b20d3a6f0c5116855488b508854e84658a42aa46290aa13dd34314854d847b145791e45a15523143da154247d072328fcdd2b216a0a8f254e89d2a442a851a6312557892b2c20e3223c8392abd3a0fa34a2c494d2850fa7b5484d99ca90674da748ca4aaf063478ce3da5d4275)
(k 7 11 0x4b98ea92842858a31d0a07d54b1463a147e44d1f31ca13ad3425d722a58e7b847d5250b149b98e85a6863aa49ba84eb23047b14284c590a15153788d2147d23e93bc4c711ab925a28f25939358fa744588d2e5465088520f154ed7cc6077458578f69b63aa4494af47a842be6a1334de936d8a95992a74eb0b))))
(br 121
(k 7 12 0x21e22818bb31d968d2229d2068888d0975c89225ecf558f88fa5c8f274c79689723c9d31c4c64699c442a49db3c7c4dd8ecb8c89d13a9750a54968698c87fcad374447fc7c4ec4c4e89d2f94319b280f31124c7c4ec4e8a85042a86328f9fe47d195491d4658ec5)
(br 67
(k 7 11 0x314428674b4a12158b3715e5d841a029babc2be6ebb918af2ee168f24644c7326e4a95f23339010d68caed0a465969d0b38f84ac06062bd2b404572228099747222256064b50a65aec272674a89c896956591d80c7e461ec4ac0616c70cb8aa3a11a9508d9c8672aaa592df31d8f8399671f0e641b2c8e92a42c0e5621431539338b35dd5c3992b4764659c7c2558e95b2e32ff)
(br 49
(k 6 8 0x12ab931c5c98e9b85ca5463a1480b169a51c5dcdc2853b273dc2bd3ac737c8c8095220e7baa4f94e89d2ed7222a42a758f0b)
(k 7 12 0x31c5095e8f10a57a74455554e91f47c2c31441d164b8c52551e6592e3a25c5553a429031a68192d2a8b338970ce32d034e95e8f5d9031194ab2d06ff18a4a90a2557247d8e15295202c509563a144a93a275420d25ca5485459be46404bb274c713a4aae46292a25572639ee174d)))))))))))
(br 121
(br 102
(br 136
(br 105
(k 6 8 0x99256a514650835a3d524ad4b3f28e918570ee9d1434792c3c23c54879b3a749fca64af71524c949528b0c953a30c92a7ca4a96522f4992a4b491aa5152152473a8cb4ea7e8b1f)
(br 133
(k 6 11 0x13924a96a6419d2a23e83cfc6bcb5325489fc7ca9d1c98a4a96c1cd73caac3d4a9c95563d44faa725b49254b532505529d13f8f94b92ae4988f79281ae7955a54a520e92a665ac7)
(br 84
(k 7 12 0xf521f2524b4523f752a61e53e5954546875a08952948d18e99a398648d134ad1f1566b91f252a8479568741c39b5c49646c7a1895b5c95b1ebf3f1254760e28b1f918f528b258783c98f25a0a744a626294958f9330711ac7720c7bb3d2ca088f3dcfe4af7)
(k 7 12 0x638f3390f54e98e3d556991ea55898a3f454eae428f258792d6b92525b1313a5cc7dee9b24aa287913e55929308a531cb9358c75da345594a509fe7e14ac7089a94fed707f529294ac1e5a24aa111e4fd53398a9ca4fe4958ea51454091e1e5722cd1a9f7b8c30cba2a4a8d28a3d525b49e4514f54951a990794fae53b43))))
(br 133
(br 144
(k 6 9 0x671c48510f252a48f90f47cd792a642a4998f9aeab1392245190e3ba663ef112d80825a7b4ccbe4ac7)
(br 146
(k 7 14 0x15325ac74f93747ca9cc48fa6f411032293e0e4453b92d4a85d50d6556790a59b8a527c87a0e1dcb39b8a17bda53a63a244b4f754d3a5589d25aab9b8ab63a6431c4dd5663c0e82a909f2d29bcc66627e1e7b87baf503a8ae447d52338f235d726387925a17a79a7b5c7a8795ec1c528ab4c86baadea2acb35ecdea739)
(k 7 11 0x27e9ccdc1a695234a909f78a6f3f8fc040f6999b83c932ab2733709f28ca59c89f296b24dc51a5532f18f8ab14a78a244fde29989cb43c93713e52a74c73c512283375483bc7c83a3e1a6a19bcc53212a0ef3f9bc7e731d)))
(br 135
(br 146
(br 105
(k 5 7 0xd6a128aa99fe771fe2865215c774ed1c8f94a1dd43370c35494a2865b2753ef7)
(br 98
(k 6 8 0x13781ca4a484feda67948e43ca5aa49e230ca4a06679493c948873de92ff087508790eea905d3ca855741)
(k 7 11 0xfe35a8e6717a949729d3dc4a5418194250447cab3f1fe7927430e92f7bdaa43591e598572ec6b13ab37a84093ab35e846ca4f11724ed04bd8fcd4a089d218d6275761ac5593abb3b8f12727f8a527499285e2672727f89529499275e277a384bed2276b32109db4ac7410f29fa5b399b8c327d411722a49f7fd25ef43)))
(br 122
(k 5 7 0xa3aad33491564a851ea650cf6ab4cce434cd29c89d34d52284a3aac9d1374eb4d3321)
(br 131
(k 6 8 0xa9a6a4b6731d13a555ee12b2d47c4f91a859a93758442db4429472d1662555614a61a24955199d8b29)
(k 7 11 0xa19454dda6264959ac84524b918611b574fa566a187491524ccdc4e51a21d869562846a94c3085a48f74aa7da7291a60ee294a92650ec534e9234c4e54b3d23450d56699de6e1579ccd4a4a734313ed34ac745043ba6a2658b498e851d4a4fa24a90ae4ba8e9990852a84a923e96cd420cab1469933b165313))))
(br 137
(k 7 10 0x4b45ecdc3c9724694154c7c46952d712d55b14a0899969414a4a0c863e0fe9087f2a48d3baac9494347ca190a666ef511d9f9250cb46a3b31a584c98b254a5e2265690ab9a8a3264a52acff490fe62ca65b072825068a5057226ca92a62a72d3d91aa505d26485468a12153654a7e52f7)
(br 131
(br 142
(k 6 9 0x62c7ca8b2c62a8629454a34b299699a8c0c5588f31cd252542275973f0cb9fa733715219699988991e4a8a8450aa692236734b099069a8a94fe28e6a4a452ce51a26450a34349124ca8d8b2d)
(br 146
(k 7 10 0x285325cd1c32d325ccbc4ce063d4cb13a5da866f290b3508b9a8419d426952898c0ccb11e408daa14c9fc275964e57a4c5519b8ab27c55972bd2728da58b919642a6465a75e3351354fe3e5086b15443b0e062cca19b835c0ca1a5aa4234f10d32d5193223e4a6075510333a72f14b54a40d2d558a99ecf12a21ed379fca542c5)
(k 6 7 0x14a5491b012024a99729051ca4ab62a6af1129a1861ca42f49951bc66a30ca52cc46aac44929349294ca8d8b2d)))
(br 129
(k 7 11 0x9d3c6ce8714ac724aff0ab294fe468894d8659fc9b1568d4c899099b29544ca7553370b3b0cb394332c942b852b1cff2b97891d454315143cadff1d18a4744cca5364a556252a0aa48ea6280a522ade296b14ee13a33c842b91b2d13655941468b32acef43166618469325719d56c59b94123478a924748d94a949925227f25a0aa50f1f)
(k 7 11 0x4de72cb18a316a265cac34d4a4e932549419988d0eea934e731f25e2a2544c596a94d215262cbcee658794b4b91729ca349f929aa83baae822749c9e6bea91464fc9c8799691d9fa543ca3556272670479a6932d0a334cfd4ac50971dd461a57a0e651a5c51b5c2a6523c47216e66774fb4e3f01)))))))
(br 84
(br 123
(br 136
(k 6 9 0x2e63e8cc8c254b98f863a14a5256333312a41d1f44d1952ca4aa8b98f83aae63247c85106a586ce44ea5289a1a4ed3f27f0f0c72ad064b21)
(br 144
(k 6 9 0x92c343fd134a8ff9284dd4b0d9d9dc505378684dcef1944d25a4a142ba7b30d2a44d0d428869fe479a64aa12ca2666a5064a275298994d7f85062653a14a513b50eb2a6c961b1f)
(k 7 10 0x4d4aaa6a5095d42a3f0714247ca1aec4c10b479a5421729bc2c31e168514a5ca0e7fc7e73250a74de722821de173992842a84264ea30d0a10a8d52cee5210b4114e5c84c98a42d643da966f398fc341fe993a98a574c34a8771d5331379ac3c4a5373bd243fc61cdcee154619f4a5abce50a4acae87361cdd3303bcdd868513e46987255084de6b0f042bfcfa4dd4a5cce63f19)))
(br 105
(br 135
(k 6 11 0x2527a84d906999289b0d27aa3e6e57139ada769b93e28b1123aa192a1a23c92a7537435ea8715d2ba3e13b25a39253592542ca4a4b1f4f9dc4356220c736190e1cd3ea7)
(br 136
(k 6 9 0x2564b906c71253588f958aaacf0110a52cad2563cfc405494291e23e6614f0d9c8f521a4ec964208f4c95b55d3e770734fb5c528a59d87b3a9470ae4fd9e4a970ee4fa9e8b1f)
(k 7 12 0x4dd573bc7c4dd394294225e761394f9de3f1910a9b9374edfe243371dc9bbd63a09523642ff3c43ba7f1d1864f94726f3946bd43d90a2154627c993b9255943b9ed1b458fc044e66e9087898f2f2ba9ccde3223c4eb5d3726e7ab1e4a26e8f13e29642f18fc2c13f014950a7a841cecf56b93b7f8a721653cec21d8a42a8461bd66e0854fb5c9712e6bc944b8ef3710a588854f8854853946a9e3f0d)))
(br 78
(br 66
(k 7 12 0x4052928311095acada52c648896d9490da0cfc226a594c3c43e5227cc38c853a3e95cd54186840e82552964af125629e3e89881dee4a41d1322692c3e52505132570d1931f80829e1b2314353a832588d146ba26879130b22b9de6e26f1f4344693e23443d0339a1cab2526e1de8e6bc4e8213786a028735cc79584d8d64aa02871dc86b1dfe1cc6b0a2f51063b883378d630c9f399554f21)
(br 122
(k 5 7 0x9947525123a2c445389bc0c9bc1d13a8ca444d0d9b8998794f21)
(br 80
(k 4 5 0x4744755661a541750e0ba3ad463b25)
(br 129
(k 7 10 0x4a4528ba4cc742e486a96520e2a58ed4412e63cad3752c8438887c1c53c7e521c4ff4dd1f908a0abf1f808a52661a41e2345252286a78894b3268243d37506424a4791063b8d64dcff21e9b8fd1e8d1861dd5623d1b4103fd0e5535b26a217307132a72ce9b99e871374bea2971725291d5052f2a9dde325)
(k 7 11 0x133217f89987c64859324750b52c04468ea5d94a4cc348c8b9809419f9418791d4d5252aea0c3c33cb99aa4b3f7890f4049ad068a12e43bfd4190894a833f0a594a3b0f27e4a44ac744acd61e2833f92bc494a0345125a0c84ef1f2664fc8f8778cccd2b5291d267194a8a3cad1f27e8fa1f259096d0eea7226838b392a3e12e3bc7d0711b2547d068b11)))))
(br 60
(br 168
(k 7 10 0x9987b1421a8d9a835a1a993a88c8b186a3a8f23a1de1a9962cec6288e9d64aa11322428e84194f4586a64ea4344cc758a12e35a64474694c986c514e28cd65051e8d92c0c8ea422846b90b1533d8d70f47a364af5)
(br 162
(br 146
(k 6 10 0x974dc7c3d9064da64445123b883c0cf547a3431c5751e1a15dae0634d8e69f1ecc98fa147aa221ae831ad3240d214451a22287a7cc930d0b4323e818570ffa49a4524d2429ed3243d0364986c5)
(k 7 10 0x121474bd98b1f4446290a2149ba870390899132c58e8b123453962852b29c8a757c8fd0e42998688514e3ea647aa0e8fa3410f411ee3f7b50e233b1328e89914e9ca228d1329cb149092148e1a85a18711ea62a6429e3e7a89b94f1f86a166b0f1214063e485ea47c9fd0e2244cf508d0e6cf8fc0463c441cd4e20c6bc4d3f0d4287b01d9554e6b0f52592388a0c2a8a66ba6d3275))
(br 120
(k 6 11 0x43c21a8c9418edd4ba08347e33554c9d443e6a8e91d4d5329521a8cb14a6880d964233c8ccec30e330f9a9410a74f83dcdd9f5986a1410b4d0c39dc64215864fd254134a3a1d57325)
(br 144
(k 7 11 0x12509bc7c6992925069acc3532750f60f737479564450363892a847121e4ba3c997fa5424a9aa06809ce6e4056523f3517650c95fe1ff194042649f2ac958e5944f93721f2529d335986a14869010e7134366e6389ca6f0d31d4ef5)
(k 7 12 0x2e51b3b0f62eb1113261c651d9d91d87a548690d8eb1423f0d2a87b5c8c58e9d47f8ff9d83b954518ef1d1863a93746ae63e156639ff1d2e447d2e87a7e5581c941f63214f3527775868991fe9ba1e5592a14918c74de3a31d0d9d89bc7d23474ea41d234de4a4de1ef5)))))
(br 159
(br 42
(br 136
(k 6 9 0x92a142acee378aed0cf6951239ca4248e8a20e639ee4b6912b52895ce52a1ec3da243e94a8307b52a3c7b5510642cf623cfa09f92d150b410f59c8f51433da1e8a2ad0d51492b1e428d)
(br 144
(k 6 8 0x282808f1899dc3c60211a994052586cec51451d9ef12b239cdcf629286c2e831f07526e639eed2434478f73731d1af5)
(br 146
(k 7 10 0x11391a1e64d245ee3e32607411ea23c870ee47a5e8d0a323d1b4181d44a089ba831f86947172a7a3b1f26ef58789ba149bbd60e2768d475411565061a8723aa9a83072833781ce451e1e08739c1e761a51d27d4126e5850f4051343a0e7b8f88f11db6a827715195adaa0a1e06f1)
(k 7 10 0x5ca6b1f0f19d885a088190b419183493e3d87b9abc423c8d5ca6f395063f0d09913345a483ba3c8da88c551575a0887c7c40d1a56ea707046c2cee7acdc3d66f0d9c83dc7c2559f0312a2e895389dde31d))))
(br 33
(br 97
(k 6 7 0x11d0b98fa6f0b4442851f4397208550a1e6f0d06f15d46234854f90d2222164b41217370a192bc50f07)
(br 53
(k 6 10 0xb9172f549459d4a0f68d5cc343aacf0122242d1e2832508546a83018688fc050b24b0d78a1c8f91f86a22d71ea928874789f3990d08227cd32578c1c859ea23622c7)
(k 7 12 0x11f202898a6a827aa1e0f25227210a13a87b4291f9a9219186d14543a16830d18e529720eb23a2c44388a0942ab3a886ce54921b51368a89d46d78c748f83c4eb1f284f58e83c54a6d23450932752828586863c8ca094b0b88d74a28691ede21e2695048f9427ac960e504b93c6260f18fc861649491d150b88846a94750993a8993c54b1f2844cbd489a4a504f1b6a161b47)))
(br 66
(k 6 10 0x8d35a1c87b0c878c35060e43c47e535d9b90743d01192a0c94a1c468a7311a5088da29254de7210ecf26ec3a0c34859695044de728d86a22c706b43e525061a10e692964af1)
(br 174
(k 6 9 0x252991293c4834f8694c9d41ec7f1e2774c90ea50d23d94a8d0a108d8f942ab3c63a23e50c1e5250c8d5562295)
(k 7 11 0x19271264468faa30f594a2215cb931e4a3d137a49113d58e0c2a51f47aa347b390735292a29435bd51a4dd55504fa1ecea4945598f1d44c508f546c36a21f41dd1f2864a7528e9512a5d0758692581a65e37507b3a9413c4fa25288a468921d4a1d492a5288d1c3e9ad320e63d4f725264279463dc451b45)))))
(br 168
(br 42
(k 7 11 0x23b2f1374be32ff42c3ec4c4e52f8c8a53264b0f1078e84cb16322022327b53906998692118a52c645285d46c34ef3b01ce6e2358f2b9088d1e2235ff2b13946c1e3a1d4a50879b94e41a6499a4690a562666e8d8687f94e990f152a3c52a1c4bcee418869730f3fc63cbcd62870f283072832f0ae5dcdd1e8d92c0c495924e450cf647c951af5)
(k 7 11 0x7b8ccbc23c998cbfc9bc2c78c4c979fec513e3fd327509bc358a23a752364aa11454351d4c88731d0d25e63cac2349986cdd4a11f0d4758a06b3fa643c54a8713752a3c9183ba3cc79793311f2f838478fcc39ba364b031294960e978a12429ca4a8d24a90a3e6ef5))
(br 66
(k 7 10 0x28b1f0cf0a7b4cd5e29ca470d101789fe44c4d8f7371363d8de35a9e1a28e9bc358f21015ca787cd5e221b1f1ae47d4e63a6f65909374340d68d4394eff9cc64566429ca8211a87a1c0ecf643cd6a77f887da5190d68d5051e1a46310e6b1ec53d4c81b3de22ec6b08d359ed8f25)
(k 7 12 0x292a09e31d2821fe8778c9425ca73d90f43c649189921c8f1468d86c8413cde234d625c9f2246f21ce2235464045cc650f09743cf6f110e193012f64fbc4f64951b45052c349f3dc84d223a86a6b571664fbfc4f9ecb71f21a504f123f398e853c7e42234970d246a3c789437f94ea09395051a8792c0ca2a9210d8fa0e4366e7b11e41d373da36720753dda49b94e43cc73da3642f5))))))))
(br 78
(br 120
(br 146
(k 6 11 0x5cc7c8689f83b2c819039491f283035c9c45290f2acc32965214b2f0ee50e0665c753220731649fc3fe668790f40e522957243c2e4af0364a6c7fa5a08787c754241d97191fed3)
(br 66
(k 6 9 0x13647e172111f81a0e89a172d10b90a630d09faca0e0aa3ec7e162b31f8683ec7d0d87cd44de168394b7f9658782fcb53352c47e6b0f4f843cc4a99547d4c89dd352d2654b19)
(k 7 10 0x11d17a649fc80a1ad325a2663b0b2521e43b87f34d96998e93b0b999c7c7fa0ecb8c9d45c9921932d47529173192e929464e29525a5c8184ef192e69a2e43b88981ca447d553bc64e234d214b51909733cb621b193bc743b8778e8bd1de4296c2d32a52168389f12a38aacb98f88cc2d0d43c5c8e2266762acea29cb987c7cee0832aa64c923eb95e853a431925e8ea3f014348c91925c4fe3e9f5cc1d9735)))
(br 144
(br 140
(k 7 11 0x808e24ac7c324a512e999d87126425d2a52d363e7714d4a8619064aa107d64a5a31d014dc53c3cbd95b3bbfe761cd0d50c1ddfe53d3453d063e8509f30c7ba1a4ddff591ff314288f98698bfd2a3dcff4de4a1fe85132a72a8429330d4954acb)
(br 100
(k 6 8 0x11f2851a4dc4c50a3e23e571769992c3c87a3e24b439b9310ff98c951a10e8512e2866f254dc0c2ed35b08bb4c82ac053142855131154ef4731c55b5e4b0b)
(br 76
(k 7 12 0xbb18e53c0c8e93e1ef131765ec3cff31cd496a225e9961dd2b32d2e14f434290f28737819fc495961ad31428b30cacb10398a14be11350ef2988a31acb3b6a1431c91cde8b032a887da5032ec1ba5c9b9764dd2f6d23ea77aa344950d3b9354957a5d92547c92c3e065649891f43e4a86da50b0b0ee1458fc452ed3)
(br 148
(k 6 9 0x11338a944de0607146cde26f51137a9564dc7a99681d454a9b1ea52e1a506263d51f08d52cde07430ab2349f8991f87cd44a94a1967ac3696d3)
(k 7 11 0xbd1031564fc3e867121a4b937819fc559629b20221e8fa7e4a24b4186c2c8f90b44696435114bb4c86869a7c31b0c698b64a2267fa17259888fc349ba8f130fe29d1a4d9a70f087c968669c45eb6910f1c4e622687d84714b90f429658894128b438191112528cc496a96d21a64d8c6bd0ee6b8e2ab0729f0d3256224048f19e4a8711f87a1622287b492596a96b289)))))
(br 168
(br 129
(k 7 11 0xa08b991c3438897d5432eab314cc741de864de625e87f6190b0d659cbc9fa5e08753cde1626f234bd1b314c8619e45ed04918999784b8fccb1de828d5c82a9726b28426c839b8979fe0f3164c944beaa529ea4fd2f9294b23cb32853787861cdc87a6e9b1257fa1e2625297325262999ba361a23a9893252897c95927f23a2668a529ea0fc4c8e231284988c2cb92a360f29)
(br 122
(k 6 8 0x4751309f8589f838bb25e1e43c3f91b072965dc2ed32514310b41e828f92ae44fc6125c1c53e2e51abb8389752e2729)
(br 101
(k 6 10 0xbb979fe8cc051303c99c5d9dc7f176c79f894dd43a94b4d2321551a9914a235323c83ba3573259b925265ff0d052ca61a554a50fe2ed1a998e829e62264c9359428d1fe4a4963307)
(k 7 10 0x44d0b06152a6a29657071764652f0f09787a5725039a96322eca50ca4ba661a1af130612ee6e97c2c598fa8ca4b0f969dc25707436523a8acc2cc321e1fe0e4fe3b2923b1913f18e0ec992a848990f1925c8c30b9292524a3cae41547f4ba661abd))))
(br 150
(br 140
(k 6 10 0x4c45549287a94698c9216ab3b8a7a877d43d3e17c4963a549b853c1e762161f350509a70b9ba5e26f0b055254a5ab94f137b859a875714a3dc5742b4c42942a787d4c1f6a680a232b)
(k 7 12 0x26c88a1e929417aa34505ea5dc2d3526a3d423f035593f2585d6442e4a40c40e4b0b98a0244c40e870712b6990785d656988a2444e866989ba07258594334c4c54342def130be29569a1a17071a685c962234e0299081cc61623f3542e02c922683830c1d1f8191310730c3e6a44452c3da729))
(br 105
(k 6 10 0x2163f011694284949495a3e92a0298a14f30d12542a530f04fa47257b8a1acf25878538634ba644b9e63f11)
(k 7 12 0x1010bb4c8c9429077acc491a3e47d234492347c9197d3209f39c7d73112622e4c9928f540d0f94889bdd0f8888519681c75014c4918b3173678fc46be9b12386a2641c41cc2a5c0e524ec4906521f25ac88552c7ba6c32a36d28902ecaa8db4a644d91ab910d91a6216753c3c61bde4a7988d0c19691c344293313988a3a3e7ac4c8fc3e5221a791848fb260335))))))
(br 120
(br 105
(k 7 11 0xc52f45183490aa34c86927d7b1f07509990c654247c2cb3942a6e9d89ca5e3f1952bfc284855297a4944faf4a58fc3431e5e0852ca998ca841427f25a858ca966e4e4690775192d4e54e9914e9f26e53a963f0b)
(br 99
(k 7 10 0x1034aaac196ff0cb99c1e3225e83cb616465729f206838539fe1a0cb8393b7fa5453a163209daecab4acb48585a6425e8ec0d072a30d3f90d628ff0ce8520e7fcec1ae5e1329d9a60f2d8c90d26f1d26e4287b9dc648383490b070f7378ccb616a5)
(br 93
(k 7 13 0x46446447633253a98aa108ea2655a292d32e6a21692a8486a2613f191fe0ecb0a723a97d464b033aa644dd2f8ca1632caa42ccb9c94342e42484a1c960613f1932c8e94392c0c65a0655b18284cb4cc6426eca9ac8481c7465a0664956196554fc944bd0f4e6324e64a40e3a25c85d1e43753c87f10f44d56c51430b9f8c540d130a73266f0b14e5199242d5625f191430b4fc1e5a95)
(br 81
(br 150
(k 6 11 0x9a8950c2ab9aea58c98b2f0a58c8649a4a562c7c8fc0c0993e84952d1e3f0b14a9a8a10d228e6964a545e9311a5928514a34a258a2549923e9da96324ed13052d249250c7e1707)
(k 7 11 0xa525ebd2844661e8992f85883a169521644a1ec550887c857a4952b2164958b2f818bd23209b3985a949093d4e616950d244b144045ec3e6a254a58c890a7295272a58587d2258b638f99c5c9324d57a42d0f4e48c899859b443e6a2ae9dc3c87c7e3285dd52a0638383193f1f87cd487c2c619331942850a061de3eab21ec324ac92f58a79))
(k 7 13 0x87af492a844c9393091324869226868f649264624951d434aaa520e878b34c82142cd0a4c956031f1323ca3f0d0b1ace3f0f5e91f4350f5ccd443d425c9920811ee72550ce96a157a0ce8ea1a96913436a26921a92ae54a9b23e6590a59813e794764a750c33ca5a855097229c65a84214f22aa5a9f4a8ada3e9ba667701fc6b979de925263e1ad511de76550d66b8a7184d79ba3e18c1acc29f83cb54b19)))))
(br 66
(br 150
(br 99
(k 7 10 0x23262a16990aa41d1913751cf70b9883dc2d8aa72224bd078c892aee160c646c1c9fa4b0b4ca7c42e324ac156870726695c662214383c4483c6676b110714e92c46866984493325858490a724c2ca1966539074bcd7254ee32a5)
(k 7 10 0x4bc14252c4e32f70a5928629a47b94ea58c9397ac3c42dae43dee8f0be226c946853a2299a190f9a89920e87a8d8a44447eb2a4c3da7452269a88fa953116295a3e321631913258994465427b2164c4c5a9a9d7614e2a71952c2c29672284b1296330f69cdc8394209561a2628c9f83c3e6a26427d2a6913e4c8a3619f44ba963244d071330f21e324c383a8d8a14a1a4a58cc3da729))
(br 144
(br 123
(k 6 11 0x9b8529324fa6c4ca36bf0d08d64a5226c8d86935136bb9bc4c4368644c51c7e6b0f18f0b10f4791f32e1a15395858ace6f49256adc7c2c4992ce6ebb7f89932d8f19)
(br 159
(k 5 6 0x86d9c50d1c4c9433721a42cee6ba8ca188d86a16c7)
(k 7 11 0x8d869ff5f11e7fcd4868a4a7b1f7fc6447e1aa310b167039793525e9dc65fe14f0ba3b1c15ca53253644c47c3cff9a90f4348fbfe322072f3fc7f8998684db24990d28d818b1206c91ea8dbacdd7611b03232ff1324f94b2f0695393242c8d52d1d8e6726a23f0d14258bfe324bc86a064352f371423d94f0f1674de32ff5d887a3c87c35463fc0f64195532a71ea8690343686404ff8c94785ac58e79)))
(br 105
(k 7 10 0x1113fc2264b0d2324068a30c8d4790f948879eebd86a8c87894c3d3e6291143d0b4ca9c1548d8f829e3f45256c78887ba3e9f0738fa9e1a2629f26632b108f928c7858c74ad1f888c342c35a361a43c54e173713785b1d0d16735835d267a09f4392e63d24c23dc6ba9bfe32a5)
(br 123
(k 7 11 0x41c28d8a166992f4c52961e85c948fc442cca728ca5a666a505368589ba96a2a62992951a282a362c34518814f9922630d2a6ff05f988fac74c87f93163d94c55883ba048f3fca30a78899692b1d4b19)
(br 159
(k 6 7 0x12913743a6487a1611b2983a7c46a16445622350b4f90b2354ac724a23f0f41c8789983b16520574ca350b11a4cb161aa3)
(k 7 10 0x1413249b1928d11e9ba1a7fc649489ba664a4dcff8caec888a5928771f4a58cb1c14653a6f0d958a38f831e1631d8aa721642e1ea3928589f632791353148d28e0214725838c785862cdc42e0e41e969bc944698b1f86824aa540c1c83cdc9ba3f0d09927ca72a85286b599552eff0991769f29ca533b1e3363))))))
(br 60
(br 144
(br 74
(k 6 9 0xbb1a695a8c6987b34cbb53cdc2331f5394246576285a6ff28e6b846a17475daac9885dc2c85c453e42c7d35d56c7)
(k 7 11 0x699eab1146329a69a8d37aa6488a066987b4b8f529c9b5d8479ff1903de164dc9532bb0e64b8ff61932d3509d49c9ea64889a628084fa5cc786d144451f14f03a29d434865c34ff1ff03988c71964be075134e8b2512e14f3743d7669bd5328d13213243d3792c35354b8a308386a7c47d3786a5da6bd))
(br 99
(k 6 10 0x4948590b92a548388c87b4687b85cc43db1532a7206859114644c5255da070b4a892c447ac1c83c0d1a17626e5f9ca4b0b13246c1d0362aac888ca7a84cd2d3940d8ab1)
(k 7 11 0x9fa56c520f4b11942d2a1924c9dd8a5ece44750b62c0c858f587a964447ac3cc244c8cc3ce681d4c6293520ec5a5862c1e0745092b251a4d57a465111ef13047a56330fa992523a89d7d3512b199ba5c7b84794298a544cb1502222b11074798a99a28c5032c2c4ac644787b32b1532a10ca235eab19b8264be929252645d50c2d03143818c5494a19fc1c4a91d2658a494256a6f5a3c3d56bb)))
(br 105
(k 5 6 0x8f4342961a294a1879cc8091e86a8c2c63e24aa17f892a961a97)
(k 7 12 0x14223eea6720687cb486bdc1eab34c992294ce969ee8d047c954224aa1a4838a9652648a1294b332c3dd6665a3533510b32864a142ff4a832d3747e028f0cb4cc342a9eeff52c6481846a661a1a48d24aa132440e1a99a884e4778faad0d21af785847d5686a9632a31255088d588988d20d28d7bc942352d9ba7e87bd53217589a07373fca3887d0d199bcb489a1e85cfc85a323e8ff98bdd2abb))))))))
(br 101
(br 103
(br 78
(br 140
(k 6 8 0x11d23b1f11d47d2e4b4f13249faeeaefb19295a3a155259193729c23cc639c9ea608393cad86ff11326b535d9156494123422cc651d4e56f7)
(br 129
(k 7 9 0x12f47421e5e7f0f24957264a6210eab98652474bb24ac9909291331d3fc2ecc9908998ecbc309325c84364c96a28d11122292d065610f411728d5d91f1253c63e8914a590789547fb2a663a4a41550b21474968751968278c959327)
(br 134
(k 6 9 0x18c5723447d2731a7c9b8fb9f84fbd64e11af511aa590887294c324e9f8aca47893e3f8a32ed1a9913526ea6555864f87f0f29ba084ca4b5146826a75618634fc9de2b9)
(k 7 11 0x3c4a89e32724e78d5c5464e78c942828ba1842d4c9183ab26a69b92892c9c26a63a9cadee1495866691a3f3513e3f8c7437dc544b9454741fe861d66b15a392f49446aec2c8774cc740ce63a3831d0e4e9f7a83f8759ad4c496565d993410c62ee4a8d7bc4c07f8ad1df67b8f74d9472ecc3083aaa828e8594fbd64f11))))
(br 81
(k 7 10 0x7ac4c89a23451458083dd93534a62686a1447c49d4a8f8088d29d2781864c4dee264791ee49e468586c842949993a0647df21f2a129493a661a54c10ac9a9c4c528a52b8bd265f32b7bc5419cfa2661a8081e57a4cc364e47c5e91d4a8c942c9e06f1)
(k 7 11 0x2357319444434809e54e50847c044dc3480c654b21090a5b2781849caa469372d8989b49c52ce61a850995391926d420f29f5c8a9986f71ee9b4654b15027e66a98a161c9e1a7d850c9e06f103c9d62a78886911455727912989a1a853c53e2149292a42c84428fa1e4854dc5481bc542bb)))
(br 97
(br 78
(br 140
(k 7 11 0x55447c964e4d5558fc044b8978f88f87535a7e4efb08aa4a6747e6e0e72b10a8f98c83067ad9158fa2c31a52a6a7e4e24f2b0ea93a7d4eff080a9e4e25e66192a312764a1c49d3b35a0cc64749ac051624e1d48766c7443b267e0e28ac7ca9c9c3883899cea43cfc3aa53334fc1c99a4e9f9fe174949fe8553592f7)
(br 147
(br 100
(k 6 8 0x1151f680a0e41c4fbee2b750631562a83a1418e42838839fe638ad348f887818a147e0e18c8fd35ff25)
(k 7 10 0x3fd1141c18d730d1ee7da2220c788a198d06b986d1c535f68892544438ca60e18caa91a4d5e2b986a7c839078891124a83953889e6b224b072a711a49151e30d25b115ccac40ca4c1d113fcf14488f98c47e0e7194c745ca6a12152a24794a4e21d49a9743aa5271ba8a5047d1a65948653186543d162252c52eb2790752383a91e765eae64b01))
(k 7 11 0x958c98192d80c7c949931d43440d0db0c8412564cde06495fe4752583d44949e28a8fb3de224851526e20deeb986d0c3fc1c52f1f808f709f8fbee2a4549b92e8a9e2b9868929e4b924ac92aa64aa329085a2a5a2e433a24b49e51d1e32b3262a631c60f35)))
(br 102
(k 7 11 0x78c1c788797fc9c948f941d3e21483a02815ea8c2027f4492909f3cbfd2aa7083a033b23e8ea4241d019cd7c819ee5553783ca51a54c80a3c83cdc83a03293fe4e4dc1860219e0e7bca47b89c99cf742bfe32a51e27fa3a47c78c1d3e2244760621d3783ca51a3c4255160c69f42bfe32a1)
(k 7 13 0x78af410234888a04ab275ea9ca1139af90a45486a164e21a7ba1632a50bda28c92f5721928d294bd23e4064e8f4a50d908b91921e5294fa544faf4464c244a962a43418c5794c1c8188aa5b2983b250a21b2741c85071839152164ebd78a8c2061948f8aa54fe29420e2a951624ec839ee63528ff64a1632af)))
(br 127
(br 105
(k 7 11 0x18e3bd1e2a47e0203bcdceaf10ee9d8eabcbd2022663a1331d4064221a8ca16722f443a551d276838aac47d9539290610eaf23ecd24a7d8598687bd4c670ae43964838ca1672484cd18e9d8ea944e94731e2a13ac78c8579189897c5b2ba9898c4ca86466b6430634962b47938669e2334f122a8517a79a399c0dc4ea9b4b31c9c5c418d4b39429e2112634eb1e3e9f)
(br 78
(br 49
(br 79
(k 6 9 0x4944ac8ac1ea624ac755e47350c74aea631e47190465418fd5cc7283478ad0ca3a3a4a61a1563221b4718e6b21a8caeea62646b0992aaee4727)
(k 7 13 0x46441af492a32c911e485014654a0ae9b5e91504de62a3c5537250aa4864b1964d4c5163e90a328a851ea69b28e5dc9c93ae64a45521404448835cc954b4124a8c9478a901578875d841ca495c8441c9495c6493c054a20d015ecbc38a4a5d493c95922ec464eeaf4cc74215924d443aed3219345043aed335113264c864a8d))
(k 7 10 0x22e3a47519958b113657a99cc24a8d9d90d4865627c4693f259388ea1a90a349dc66c64744d91b0d22a939ef19a1a0c8c84cc34264ab19a89250ca2aa64235330da289aa648cd364246458aec47d331d03b956324db248fa324d44cc64aa9f8ac8c2c4324f18ea1e4e2c5532a6c9246874d8439514ccc464933211455563e8695192ca51b03))
(br 102
(k 7 11 0x7c9c4154799192781a6443a3246a84469433980c73920d0b191324391939d44aa4752727223af94388594a3442863478f9439071933895907197ba9421c994688522c6b132558c9234648d4191d41d2120f350798a907a9a472710a47d432a84c91a7935c64c69f)
(br 87
(k 7 11 0xb4aa68523a22b07a9bc41928550843907394a923079a983bd4de223af12ed2a4bc64a73534298d3213230907150830774c8b2639ca154b1911d08a9e24295cc75326f0311d0c6bb8a8bb90c8d320578a9d424b532ba15929b)
(k 7 10 0xf12063c85542a9c11549c7d31bc5729f08ca562a202a721c9927d0ab103aa6c33a1cda19c9ca32f742a942c61a27e3224a494f28d1326487bcc6323ca54a992781935466c6465ee8590843936b11234da6412b234f9620ab192469b49d32791324d818e622ad4e322469f93a162a284455193ca65e2bb)))))
(br 79
(br 131
(k 7 11 0x94a1a85226969131724cc9451a272922663a8a74222994e8635c899d5652cd08d998454c69d89866ca44ea52789c42547d1e2893398d473523217d3f25218e33635188acd494c9c94c6666173152928cb34466629d3c6272f08d6693a0f123662a74588549c15cce63b344a466cd68a31c6725f198aa4e9d3180ce9d9ad1c154851e66a8c95c668cd3c5159a8335159aa74a58c8cd3c49d939ad4753)
(br 151
(br 128
(k 6 9 0xb91d48ca422529731e5a8517af10a5638654a4b92f64e18ea58c830ca47aae51acd226af864aecf112e78c7c4bc4e6a2469731c91a27578c85e9471766b31d4c485514c97b231519ac4e4e9d)
(k 7 10 0x14113b550b9668b93c8992e53b2328e13b4193894a74fb130a29eb2334d9a08d26cd3a3d1451c5769bc6262eca3aaea30f1a3b4c3c6323c5a69724669b1e2af9146429e228e5dd0ca392e2bb2993c4c44d4193c653a23a25e2249e329d14594a3a8cbc5a6fb))
(br 147
(br 145
(k 7 10 0x9d0b96693a5dd0c3c8811164fcf2b9668992e4791724cac430899b4a422f4f2594ec441862a0554ea66430d10d0b9a6c54f228c632ed0a0d69922a8c88aa1b472ce6b31d353afb14a9aa5a2329d2159a2e4a51497ab36221d4853367301)
(k 7 11 0x50d3318e18d3ad32525c93b13252788d3286638abec69a2644c948855ea8c7db4ed60fb4e9e3131e221d3ad331c04454f25ac63428aaa6420d729485197c4b4ca348984cbee86634e91320c1329d8998de30d0c73c859184795053a51879275a622ca72ee262747934c698792649aae53af1868429322157aa3078c368e31cd61e4855d98c2229daa91e86b4e0353))
(k 7 10 0x464465f613a4299b1913ad38092186c8c638671431f73533a74978988ad0c3e4f18a885274f1809153c61b35518788752658f1510a4e8bd788f122431a759b0169880a148c9a71526a8c84bcd4d380a748aa32438792728d09daac64d380b36471f))))
(br 145
(br 67
(br 78
(k 7 12 0x13f4442647988a1b47127455331d088a367e49cc6bb11919a93a663a6483249946a333f31d761274ca331d24ec92992724ec92ce97aecc6fb098a4b514a495a629ba3e92b251a098a34b14caec525331d3264f030992ab119388cb363e46493a6b2d1ea9ac849aa4a4649952d465f01)
(k 7 11 0xc752a5c69abc17664c0e6e868d323c4cc3423269be54a24efb58b1e2a6d2060b12f5a6f940e6e1769913315868b1639e4648bb31df64acbb869391929b49e061a653a6463ac490a5aa580a1440d424acfb4050323281927465f649d1980b1d4acd))
(k 7 10 0x1452e4c726e63c847da1a12d4853252b1e02850a58c8bd4d97613263162649729b578b1232a56385097a588c752cdc15e6e52bd5a71514e5e8958ea974dc80b1d4acd1762151514acd8f851a34578ce9b34e8e214cd5393914a47533150a8c0d32bb206cd9b8d329c202854cac48095e1b48553a958e6f))
(br 151
(br 61
(k 7 9 0xb12958f1540499a222bc52a5e32fb06331e321153c532afa9878a85351622bcc7529431999c1c173014b9763d44bbe4648995dae62a284a56684b976a104b8632b8ee754cabde313078c76263c42959a78c75f6d3)
(k 7 15 0xf91768cbec838a53a9922c46399a265194ea9603332022bc8ca669d83a0c649763d4f98a8649767aa023323a8098d3a17664abc4acb23aa85e31323a648854544292ac75882aa5c9c92d80a154a2549957915444888b13f92946cac94812686196a27898c830fe4b4cc7418cb19393646c042aa1ae4a8d4caec163273f93651490a152546b253b0309d63a263c5f2445191e245c75f6d3))
(k 7 13 0x3c8b14753a0b1266871d32478a67197d8a5274495114ecce0210aa513246a74565194eac61a2942c63afb16253c342750d58c05a7270f11d4c916226a651cd3a52c06663e6871f066a94af24e4fe321acbb46a75062333f0b180a2e6707)))))))
(br 131
(br 97
(br 66
(br 84
(br 120
(k 6 9 0xeb25107151064a5498a8a2d661b2b14e24a7914f3f22cf651ca757c3c22a27652fba4925aba7c1a64ac9)
(br 156
(k 6 10 0x86459437b8f72bca443a4a2345741843955112bcf553c344595eff08729c8b15e52494a786c0c438ae45529a1929628af1cd6640c46bd61b37)
(k 7 9 0x1272563d61f111fe869373fd924de1f191064fa1e43c9f236b220c9fcac9f18b0f348831ee9f15f0f52ca413f27a092b8689f43e22494834aca0a7c4593a57c3e53450a194a82418a11e6562830d0ea1650e9d0faa288352ca61e2a7112851928a52d053e52494bd59315)))
(br 98
(k 6 10 0x1292532b125788a9b36323345194e57bc6530f11a408ea588871ec631d495578408ea4acf6972354e51ce42be6e28e522bca39c9e2c9)
(br 70
(k 6 9 0x12521f2906727cf28ca524a49d64cb421e599492550c53d4cff43e32cd059308595396223c1844394a8d9339)
(br 56
(k 6 11 0x44487ca443e22cd09b9a479ac84ea7e9224e9f0a793c3e5228d932d135948b33264af114a294b14d52e1122ba7c94b25473914e29d3e6499a1574ea7de22c454cb392a967319)
(br 42
(k 7 10 0x13a891e4968798ad244f93af1163391464e9e2c90f14f8a364861444a39cc2c969e227c4fa26824b4f1ac92d3c443c3c4eaa67f87d78a7e9228c4357aa7294b19c993270ea43ae213b8ad4c52bc61e0b2a59c8a32759319)
(k 7 10 0x26cb5314341acf25051264c942c51628cf27b90f4e9936d22a968f14f8a4c552d648a528e730b1293c53e1e54625a3ca7d2a43d39588f125687a24929599594152559879e53a28c988fa9d64cd497a3e2932996941153a4ca66625aa5b894126e4ad0c86aae3c6933b13a7bd4e1e0c294cb5922c41ac522ca967319))))))
(br 81
(br 100
(k 5 7 0x314b94541e5294a91aa9112f1092a055e25423481a8c95429d)
(br 79
(k 6 8 0x1723cc545287d2363ea910244b34968a2aa4cd8f846aa4889638fb3652690ab2e4f2669294e87d23552f51724a5273c4e2334f13e93913a55d73153c4f2bd)
(br 128
(k 6 9 0x2543ca749aa16891e254912469191e4894e9ac334d213b2f57a3c5c87349d034e93b42d196688b54c7c1a52a1a51a2ac953c855a2d52c5)
(k 7 12 0x14257d2944b3455a325444994a74286be51c57559e4509561e266846a853b5318b6394927314408e21c53a54cf3355e82a64b47286ab2229caf49c91127254c752db09198fcec469521f4891c58b2919a448f55493a1e57b351ec3c558632e45c912a58a8b9112a51424a512c5788690d2a520689125319562343491a44b1652a1668538632528d92a84af4e893a169aa041e271316529c89d5ca2d7a67))))
(br 56
(br 84
(k 7 12 0x2329295494bdc31475789728b101274a0aad2911945bfe4e1e49d4644eca5f6465255cc7c075a2a248718a8b94822ea693c043c4b9459d443b264a4e443bec29d3a1bc8755c9e3b031398ea4a117552a2c994bd43dd4a4a84a916ab6694d1eb5d127a0d153b11)
(br 102
(k 6 8 0x8fce51a4642b9e52aab0c54aa9c2ac89ac8bda485596e329d0e6405122269225a5b2f67247c9727632a5)
(k 7 11 0x4058a3166eb111ab917252bc4929435290f0f2a4c9e8a4a493c75010c25564f1110f5585cd5c5c8e53e2248310f546529f52cb4b623a4a4b992d4492a224448f94f2987959157492a3298e8592aa8fa24559e6032781881cecab0975893e55d2496ae481a5a25d03a8ca5ea4d48fa2294c9c41a062e52993cb41173594bc57a9d)))
(br 71
(k 7 11 0x62ac45296246543153c44e58a1394a8f31904ace4c23c9930b8a880b15e2af1015c8b9468248f28328b010795160287ae6222e4308f24b5515ca342e62b0b7a8750f19fc2c4b4f1456324d5154959263578a8a1725216476321cd929550a744e94a234c57a8969254452933a94d2094cad0f92b144fa5542cd)
(k 7 11 0x4dcb9233150c550bc4296324e42264af162abc6291a0d2c52354e31519529190491e63ac550b3494a3222c838689fcd64a1e53f1728b1194a901a29a63e18b3711595a9c8ca3a8aa54474ea64c954227264a02c514e4944bce5fe55919495e2752955e475250ea6495e20cc97b875458c99fca494a1eaa8fb8e886ca53323b4312a29d1b539bce5ea14e5c9645292b01172558a586a0e22a9)))))
(br 85
(br 84
(br 163
(k 7 12 0x1169927e50d16a32728f945928719987528a87c94950f3154587d11d8a9c53a1e492a35419fc4427c8b2a24e87fa993e45c54e22349522c3f9534e52587d44f6f511d9b91527f292a29fc752a1eb298985344e4a27e45ca49f91666c9546a107d45913509121bc9991d4a6a6899f532af)
(br 42
(k 7 12 0x12511e38c9c6b93eb911621c8aa828b388571bd464d2a64585318c83479430c98a9398ca4b3344c833dabc11f25a0892d048fce63b032669d87127e3a2ce4a11b3b0f68ac2ca98a354d921ed1b1d9cbd48f83aaee4e28ab121e418a36b9255dd042ba3e31d771d9d84f9af2513f271274fccea624e99d747aaab3924a9994193c561711)
(br 174
(k 6 9 0x1194a5154748ebd4334a5858a523a9588911475433f05d6291a1af0b4a91f3d4ea8b12711d52c448abd4e29d054e166d47841a942f9d4f6af)
(br 31
(k 7 10 0x14b09f22d723d511419353d51138d0c455255791122af585ccc579250fa3891b297a8468fa52ccc38c9e235323a93a3e406a7030fa40caf3693323b0320cf21e42f93e7d20d323d43164a40c9f8a9e4445069d08327e2a8b3888315e45cccf773)
(k 7 11 0xeb0d45450c944690393c74a0a3e929511933905b1ecea3691b418ecfc86a224063e20cbb35e2a20d0111e50aec4699a9f9295324e9f22250cfc47c0e3a7910623b033d4e29d09da83334e62a54d0b5064a54e3aaf)))))
(br 102
(br 76
(k 7 12 0xf533a347a9ec519070b0fe164d737862a04551f48d33899a2681aec89a071d3c9274b485c5446c443dc74636522a6287fa987f1c4c58e9253143ca5af546892a85113d453cb451e2250c56165d2164fd33216a38f84649a27f4338c748d2335322b0b88822e172d7ace4899460fa6722c3a9ea790f53ea74c60ce10cf2f5468a1c2c999471f21642e4a42e2b110f251d0b96bd4aa9f)
(br 56
(k 6 8 0x1cd2a46839a56927911e14e7946ae45285292b1d2363e25439a9623191165e885acd3f23d4a4b442e86446a65b2f52a021d9d531fbd51b39)
(k 7 11 0x814fae4a51762231942d722231914388c2cc53ca542ceb924a889e5ea8d09f8d7a9b165222a8e84fd4e4a88c2c8ea4ac53c9134cc6bd4c1e52a9f8ca845292a54d0313e81a54f2266a996d0307f3c86d19c9ca227946bd5721fc790f29550a3c17a8111aa109d3f98a499484a91398a863254c9f2327b1070b0f64f88fa5a9f859f43f84f88f2d85a0572a3)))
(br 78
(br 56
(k 7 12 0x5648a94796d245d951939538aca44683fd7c6f055a195e3b0324a52843ccb430bb9d8a7a9c9e8a21f5328e87a3b4342e2a0733cd6410b93a7cfa20daf4925a8a9550e6d7a8ca5ea2c4a484491e871d0734b551aca528d818fc4483ec3ea617459a06892a23c9ce3a4b515404bb35e162cd3e5b0f217ca5448f127e52bd)
(br 81
(k 7 11 0x1766b8a164d045d9ae8d23e9397a9f0aa1e496a65ea0ff13255431d15e938a18c91a11250c7492b25013fd4c8f97624ac93f95d15437c7cbb232266a2509fe3a106f52851f2ed1a4a51d0f2f52f4af3b0f1454bd22692a84fe46d1c495427a927192612ee5a295e227cbb0af4cc7450b262b0b)
(k 7 11 0x13e552368b272ec4fa3a1f4832a8419547d85c546494a1f48b1669f2a8891f4c63c487a3b1544cfe5b116339ae4f87d20d7627c7f2d2888b31f6930b8abd44543e98e163fabc2a96210653c74fe5451b03)))
(br 120
(k 7 10 0xf6a51432da069507b27c52c2e3e81a64216955c9418193f27c998fb0b50aec216a54487b42d2a18b4142d160af5350606147629ed0b5087d20493a6a989e44a98a8b13e2b8fe62879324b9206172d5ea8c3f844b16822e49911354cea52c645e94723c89529fc9284a68ea128e8989b14f626220e7e1734354e731902e9334798c54254a541a2651cb616af)
(br 138
(br 60
(k 6 9 0x5092a630c61c46399a269f2bf0301f53347133533f9538c84c98c1923aa64c75385abc27d3242ca12bd2a15c419930b27d7aa3)
(k 7 11 0x132f5284156a21627fafc0c0b6714a8afa172d0649fea3034cb1ca0a529c8afa8e7f42d160de7f15c38d1c3f8572927f9cd7c9cc2e5a2ecc9172f5286a2a313222e8e4c529a994726f539c8b12e49951c4c99353a8886ace2e66651cec3fd4e322648e8679c9935328e16af0a5216952840fa9f1930b96af54623c950a52c68e43cc9a99fc5888f256a7190c950835cc9b798c4e52a83478c951c2d5e61))
(k 7 14 0x628c641ce4272c51e8c52548d39b1c474fe4763e1fc579d9434d45164a8eb168e13e50d25316737d85a8c9aa7e25499638469471d12b1107f508712353f13af8c70a14a93962a04af828569594f62ba549cb167e496cf318589911a51c7462c9511a3aec2ee4e2eca7a18bb4691d628154fe8fc7446b1c888c78eaeebf03))))))
(br 79
(br 84
(br 122
(k 6 12 0x1331331d49487a4a8ec040634790a51933539387b4565e99c44214a19ee1a2e4c797a1610f554f663172a30f26491a73a9ce40ea3e9ec4e9c6aa51c214e651d4d1a50844dee7d2159329)
(br 66
(k 7 11 0x1351277fd25111414d54d4a4e6418a31e250a4a3a8f7949cea61e31320e177324e8f9418a953286ff8c8c742c51919284e7538890f292fb1471f2865212b4a6a6a720e1b5d23e5162223e88a929d282a4bfc8f87da4aaef18a888cad1f8684eb5ca10879c96da0c3451bc64a28c832a6730c64195743ce69d2ae4694247de28b19250bde5347)
(k 7 12 0x3e9727b0b9a18692947d2e4f6630a5388f67314a3ea164a43e98d0b26a8c9f87b1c54d5c94328ca2a4a99868752948d94933266634e8479328344c575454553a6313294a8c949ee5e0873da95250f3158583e9726323c495452aa2a990aa3e84fc86b91f6aab1cea529ec3e87d3887b8fd1e7324a8a92952a8ea7111fe3e84562692bc4733a91ea1)))
(br 133
(br 81
(k 6 9 0xf51e32d2723c65a8519a78c7c6690a22a96bd53a25a8f9eacd5c8854561a215e299272214c91e53a4b4308f31533572263152631f49de2bd)
(k 7 12 0xf25c50a630b94b4f207d89a85e22cc6398d2d16318f433186359ce50abb0f25291318d4218c1e4eb113d5723c57a18e4d5e27918e465722e4831d5e28b4c8c7127969318cbc50acd0831c429e4a2ecf1328f12e62a999688ec54319332e4832ce2a710a9c959a166a1a6761167538aa6622176790bb38ae449e2a1776196a65ea4b51921c219662931528659cb4c6bb428792146b916710895999d7a9d))
(br 70
(br 102
(k 6 9 0xb32ec50bfc284f539d4c3d652a3272135abd4cff8c830dac630c30f46455e335394a1423e8cbfd0e494854e89d2e52954dea99)
(k 7 10 0x39aec32984539762ecb320cc36b9486551cc626459946418ff39e0c2b98e47dfe3fd925298c326ae28ca77a94b539ca14af893a64598e631d7c9493353a2820c8717e2299052964c7290732ced613294d1cc72d428b922298a649a8c2a9ca42e4c64ca532d0635c838c9cbb94d45ea9d))
(br 140
(k 7 12 0x3a88b4cb3441a74a307b18e5abb1334c9150bb4cb3438a229d2945da14c6c702962b2d4453a0f6951d53f12a528ea3dd259a4b515166508b198d775d42ca489906519422951f214a18a86b0fa4aaed1f21489a84f6f10b1cbd6627450b349ca1686ff09911ea50c695668f1335421673313a1656622ca32cd325505707e2ba74e62669d59946712b6166cd16694a76664c53509598c55397b98d0b53)
(br 56
(br 120
(k 5 6 0x24f1f09d518a393a14418832ce6a0ae3587d8fcd546bd)
(br 78
(k 7 11 0x4742664f0125e2275393c442aa6193ca4aa9533c8a1a8e50ebe6315593d4e2214a5ea24b915f3197a79a08f510a6594c5416d3228c835e82598449948610c33549c949cc9aaced65745dc9c5ccd488a524a66b4731cb4294c6172630e607e73b58c6a9ca5eb51)
(k 6 9 0x2e464b1c949722e57aa31728a9ea4a97a7907fd24f264849c9230ca449e536b18e4a68e63968a3252639fe330a1ca68e295fe63057399662865751d4e7285)))
(br 49
(br 154
(k 7 10 0x4b45e8b9969e44b53212d51976694a81acaa990f2a35ebc41e4494d2f14a8534f5a3cb5721e4f11e251d732d4cb3459a5a1723c97525265ea10769106f11e43ca8d7a9d27222c32a76d213a894e682272f72759231d0d1f6ff24a2562b533c8c92cc349137504caceae9d7889d31cf12520faa378d1e5a85)
(k 6 12 0x3c42651622c7999b34267113d4aaa5a3c9e2bd4ca7499a14a313a31d0abb0cd17a9d4c87922c552b2949e2a0a754342bfc3c9e228d9a264791723c932f52f53a1e3333dd0b53))
(k 5 8 0x5c9e22e577130f14c90a8317aa307320d0a3c442a0d7aff1321e3135e8e62744eaf54753)))))))
(br 127
(br 89
(k 7 9 0x4ea941555269085ce54aaf09722c9d8f8949069d5e9c42c6322be161a48ac2de224a45c7c3aabd5222abd23a85abd3a99252669290d32578901434a998a46c968a494529324bc64549328b14154835d4e322648ca9616af9c92f5050b20c58aec2ab262a85)
(br 65
(k 5 8 0xa91621925298e4e22c86a751a85216294c614a7b21552af0c61629d3884c53a45c5616bd)
(br 57
(k 5 7 0x64aa46693a116a9275631f23a929154a8cd2a4f6a111952843ac4f24588b18c64d4d3a85)
(k 7 11 0xc7053a667262abc454cd8e8a79ca2c2a480ac516454a5284af0ea8092564aa4f73312e66867429421d499c04455392ab25520f28510d43a74a15d88690a8faa4a121650af51610a32539475324d2542667264ae480a52928752ec23e16c98accc92842d32750d72510b1ad33199c846672998e92510b1564d4d5e63))))
(br 133
(br 81
(br 94
(k 6 8 0x10d11693bc45c9e24542cde32d1e286967392ba0c4e97249c4c9732d78c045c84c62a634e85ccb44c92a42cc5e2c9)
(k 7 10 0xaf391e296c048a9e219c852be72511e24b44ecee3a2a739172a4cb602630a18a83c44293b15a99be762728523c4295e9d2e45790af131b241431d15ec98a99a335150b39690a5725a2be2a634e9151ea4b576cd5c841aa48f9ea20d0b392767ac561a4c53523f3949c2ccae214a51766531cb46494257c55e299))
(br 89
(k 7 12 0x813c4c72a45ea744053952949465014e89d4189d202788d78aa5a9ca9445542c93790d202f143a144762a548af6488a9531d1e296c041ee6321d0a54c30a1d5f3952a3c6390d31e721765ecb53a1bc4f5444798f39548af22c578aa8523264aa44585dda51141a762a4d4a531c4399241c55e299)
(br 65
(br 78
(k 7 13 0x1114c866a65ea2948ca5a8d429115e8992bc8537888abc969e2548cd7a97a9943cfc3d48558a2c59d4a16252cb44cc554915552d7622524a525a4c4aad262a997a8c9578c92943e84925a9932662bb428889558a95596965315e88abd4af17a991155da161a63)
(k 6 8 0x8690d429e299052a3e2a42847a95e2af0bd789723c54acd23a2bcf59b88acddee444f55c915225e2294444af529ec46a14464f1429277a93988a661aa9))
(br 49
(k 7 11 0x294cd09cd8d5180992a904de7280aa68f52864c54f15089b9538ca5a852a46397315172f14cabc4c8952847898e868b9a1a64fe43aec9ca2a3c4a12757a2a45cb344655e669533913a19b43639732d0af3a9138ec549c8b980bc5328b)
(k 7 10 0x53c363a64aa4273114b532c70b111163a64f6bb152274f143a2c13a2a61a78a2d0e10aaf2847897280857a6592a925a8a8bb508c75293b17664c947ac545da03115494cf7330992a49d3c50e454cd1768a99a8115266ae44ca2a9889faecc996bc4f62640ea998a99a8122a809aeb913135d322650e9d17a80bc51713)))))
(br 67
(br 151
(br 78
(k 5 7 0x42ac43e88d2a60624b032bc404b28531aec1531111b03152f52f53283)
(k 7 12 0x2ec4b97681cdc2ccb26b8af2945eace021ea47acd922c4b35d88b40c2658a46a32b39ca145288340d62232855984dc8f42ac5764d48c93546532812328f57c544cc830853facd4acd2062167e3d435cfc79176419662ee065510664976324bb0c283ae88340cd6af47aa42067f176634c83fa648c98a7b50883106cd22641abd4a2ec830c9b49f67b14a92c0d52f1))
(br 89
(k 6 10 0x992c45888b468b18a83991f010fe1cd773796a144c82aa6485b2a82f108e9cc8f2154acd10d1627342885202419768f11a8ca830d125a0bc4aa45847d0447c755ea9)
(br 129
(k 6 8 0x8ad445da143354a455627111d668bb4291d4e8852a296a7563270bb429296685da652910ac94ea3423e3a8aa1a788f12652e234495934110d4c8af47c74445154768a86ac4d6a9)
(k 7 12 0x1622750d3c42a63b37a1a2c5484d1e2c95781ede2a1274a921a4eac51611d57962992757614a58964d71e2c913a2750d58aee66630854e895a7f41475524b49d13b2b4fd4a12a4784058b4538aa49d12b4fd762759285589cc788795897623239a959a22a78c655e162af2328e96246a653a1ccf11ec78a729927e3d4af9ca3c2948d3d8a511a554cc355283))))
(br 84
(k 6 9 0x2bc5515e20e76c708f93999cecaa10120d1f392255ea518e47cf50c79cabe9a3c4c79d84babe52c90d68f8fa638af47de215e8f22257b1e7299)
(br 81
(k 7 10 0x44a724d61ecd1398799232633150449fc714c8474d5395ed148c8bd3089cb150a25b43235193159b290a0a5a8ca94c926abd8a8f526abd66ae447c852bcc64d442a9a7f04d8f9c53212a42b15923248a9c53520264b157af1)
(k 7 11 0x7a92a6297a970694b98e26e9731e5a851322f52f1503298d764662a464bd788429fc89314bd66a842a7198a88c98e5a272c515342c65e250d192143a8c6f16388c98a971339c9fd9aa50f12e57a214f14c87890a9927278a94fe0c742ac41726d0fa558a9e231cf14e50a992a699a96322245894b3908989bc58aaf)))))))))
(br 136
(br 66
(br 133
(br 99
(k 7 11 0x3190f012ecd721a9291f436d221a8f9d6724e4b3cb6023dc92cb49c9538ca46969ec579ee4052596acc45539a4a4ad36ba9486a4a4351f9c84354e4aa4b435d88fce52d8087b26c286a99ee73190b392cb4a49019ca5ad36ba6426ece8f8b8a6c29536d7998d7a987122a96c968647c2d8f78b5cda69f)
(br 134
(k 5 10 0x47d3305fbf943270a11d52529ca091a83529472a47ba657608f54d05af2123e35ca78c9eb39)
(br 78
(k 7 12 0x96a32f707998a5b27125449524c9ee28cf7132674f9494c45262af514325b7925143459469fa9d1c24a99a38f54942269f3c933319385992531a7c464fa59a65eebb14ea4897a4f497a8a489fa99e4a916fa1a664a4952d8cc3c66a5b01)
(k 6 10 0x2642ec4cc3def1913e5da1f151311af254cb3429632988997ace480869aa50e27dee4b51534c7ba1ea0a2a69aa5ae21e12531b4dae80a947b892a6234e93273dcc63aa7ea68f))))
(br 103
(k 7 10 0x1eea321e21ef741a743dd46528c3504794e9c445a5a23c87a8cbb27dee224794ea6ca4a724c87ba94e62851e22c652852d94a1a51487cbc87b0c2a8c61e5ea9f4ec9c4044fbee824586bbed013ca5230c7b1f68b282f70f7a08f2730f27b95e1a08b4fdaefb20691c04f747845cac7da4b0f25e21e82bb1137da7c4fb0d3aa9)
(br 97
(k 7 12 0x19aa524ea7097528575494e2849d40d2733cac2869d143529532924e54c3494a1b397ba0c25253b4e3e05f18d3b470a3d25a71f7d8274c654d34938cd8c89d29d1a51d39699532924e4950d69af5ee9f24e3eda621d5209f69d24a48f5a9ce5194093b15e69a1d1e0e2939a634d2731a2409fa198ce246925454a4d15a6792565142bbd6761650ea94653a14b8cbdc698f754bee530f)
(br 79
(br 145
(br 123
(k 6 10 0x232232cda687da62c7065a4a329daf98c4e99a75092a951a234ca5b51926c52942d31ea8d6695d54ca41965250c92b4d3abd0ae26d024c51f49519638a320d3a99)
(k 7 10 0x18f1f51ca3a752d11a8c8398f687265533f10e27aa59c8a59689b49c21e7f1934c92a759b0123e4cca79392710d0ca2bd15328d07b3991e2baa67e145af9e410653d151a990b2234aaa94e8a12745253a538afa9a792baa429d021647d4ea65a6f5))
(br 169
(k 7 12 0x478a3b4c5dc65670f04313a69ccd1e15f4b4c65e9c5ae5153986977271391524a47529d424cda45da72a6d064e87bd46b887a5ed32b92f35e662a443ca194b4e8e51cc75dbec5987b549a61a72d1666bb34af933398c869ca4f5253198784ca528d12918c4ea665b192a6264349cc648999c8ca9246533432328f0c65e9194ca8e4ef7)
(br 151
(k 6 9 0x153450ce4665a4595329119599475194731a744b53a4b5399489d15e8ad32724e682274a9272d37d89987bd4465660c65ed9e664b49fd162701)
(br 61
(k 4 5 0x99b1c7ba1a50d8ea90e6196523ec80c7d8ed3)
(k 7 12 0x33887d6d2b69947291462752931da69912189892a1b331ef134d9334e4fb3dd0f4b68628d13112106554ca747aca439b1c4d8e6519070d9391321e83266a19cc86a52a35483cc952d24e89d14c724e89a1e7dca5a76b21e9590d93892a62869f6f726295a1b27999291530d25286bdc7b9524354193a762621e9d4b4b098e94a1af7a184ce92959314b525b587d51a748fa5628df72923e7db1da663)))))
(br 67
(br 151
(k 6 10 0x5496448656152d38797634e732915234e7234e1e5d9af450d39c82553b432cc4eb4e1e31c63b4daef516fa18a950df60b25dc85152a65618f2b9cc0c04dd964659a06c79c919969392cd1340e8b01)
(k 7 11 0x12750c7311ab310f46c0c808fb4061e43daed314e4e8d30b32b15293c04405522bcd32cc3c69b5d4b41232599a650d0d43c63a0286c0d762cc86b4daeb12822a5190b28c875404d754d044b4d32c8d36ba3494a1a4058e7b5282ee8aa91ae1ad768d21a639ec4e8d7868d725b012ed8f654c93940493a1ebb1524058e69b5d6323))
(k 7 14 0xa70ea3ddaed328c23c9d4364e6b8d77ba0c4595e31cd73dd06b10a3939a6bd2325888b28ca71a4b1464aa1ea90c34c71069d548c72751a14f393d4d71af0169a6431d32147144ae6b96d6397aaf02bdee5263bdd3631c7bb363215f2943452bdc9f87dd1cbb7bb1d520992c6933924b0f18ed727243cd74cbd4669eb016993951426633010d34cbd450cd32a68e19b192a6023edeb2931e5e7b))))))
(br 102
(br 76
(br 133
(k 7 11 0x4acc498a5b1321e6bc9452a2a29dea2d33113e879ad1f92a748f850e1e7723e67a392547d4e19c89a4a3d6628fa8e4e22c21e7ba99e5aeab24a9ca324965ab90d70bba1a563227cbb1ef43246a9a86d792a3ec7)
(br 85
(k 6 8 0x10f10f48e3235e261ae9cd7c4ec8e3ef923e3b84699c57a394928e712558e254a29d5aefb1ae48d438786ba7279153a3a340f29d91a7e4ef5)
(br 79
(k 6 9 0x232a311597d0ca2c4c4a9154ec8c4553ad313350cd3928812e492a76264645d8f713a99151d43ca548aa4a9d91bdc49ea62e49da18479395c9310b3454ea344e9e6462043ca3c2a8b23ca75a6f5)
(k 7 10 0x13b4321e8321f030f9938f587b4c7d8c72ec41a768643cbb24b2b8187d95c41a75a614387bd469933272d3479195cbecf72f1ae63a0622c797c8792a48b7b88328a8a90392aed1d4e8830ce8b0572e51b3908d7baecd77a834d525da3c7aca4c714a92869c3cbb7aa750e34d1927efb1439f8d769bd428487aa51e2327163bdcf723))))
(br 61
(br 123
(k 6 9 0xa12a44a4d750af42a64a8992931e32a5216292d346463d9e461d4bd9987512a54d34bd054bd64729a1851da654ca6269f)
(k 7 10 0x46543156fb13e918f5a1c2c51e264fc52b4e4622c9c8c7969e43cd3e16d70c74a53e12e3fa3c50e16c74a54a1e529136b95ecbc1e6a64fd522e43892a5cbec21e7ef5a185598695252a58c92512328ece496861e5aeab0b3a8e5a35cf2b9858525f67aa4aa12a410e717da95a70f))
(br 81
(br 85
(k 6 11 0x2331f0ae23aaf99e3f571f62a4b985d1c388fa0ee33a04831ea7d0f5509fe9651d011427f2ec8c9311f5f29d3789f1494ec044f9dc8599e3f270fa234a9b0a3ed7)
(k 7 11 0x4ac044fe3e4064e47d013ee8ea513a3e44e502b95ec2c42d274e87d5483492a54a3c464ee9d0774a8fab9318951a66515269bd652127459069d2e57a9f1393e50234d191f280a8b2747840a3e293535164ef94e849d1e274d38fc0652c3))
(k 7 11 0x12731cd73dc9c839a74d39d82ca74d328646870639996618da643c18cd393c0449dea25632f7a983f21c939526984ec94a51fc04a4949949254e8495523fa6bdc5c84ed7d1a2e536274a688d94bdd524950169bd6469f23a8083cd5e1e2a70f177236b88fbe42ec614a9523cc04458f957d23087533cbd64eab23e358fe4e855a54a58c92512ea5698a50e250a764ec3))))
(br 84
(br 61
(br 123
(k 6 8 0x33c4a892c3d4b2314a7a92b5312a3e89f7a891a0d0f2329f52ca4235ea20d4a2274724b0b33ceb0d0992a94a2ee161a4f513392a953ec7)
(br 135
(k 6 11 0x43aac4ac5446d147a8a1d7467c552a33cb92acea2ae3a4ca2c2b8b93d455c84aa2e4a18ab85a5485a94f5ae8f5a2cfc7a84388715d5350e8eab3a842e46a9a3c43901a3aad4aaf08d216a547a52d3)
(k 7 13 0x12a28b334aceafb0757d84ed4a4a8eafb1a625475a1c2d8f3f1010f20a641cfcaa202a55789f69a1c5160297478859dc33df6975c84fa0227e870b63cbc24a7aa3443a2692a94958e91544cb910e69a953e2acb934c57a26434ab2e4c7a1929434c769bd48994e5592329d720afaec8cd363c2cea2549f9a6750554a8af52875235eb3908d69d16031f)))
(br 81
(k 7 11 0x47c4cbed3e47d571513e6192735d56f50ab5164a13294a7cc32adea8d0f715cb96183bd1c7aa172723ed755a545061627d013d52b19e55d064e20c9f3b8cf2adae1070d2168f6985ca1b0b0831731fb391592a7c48d1f31a524359ed713e5c91994c3deea5)
(br 71
(br 82
(k 7 11 0x6b0574195427ce24350680a74af0836b93e67bdc42d06d30cf399064750120d3a254d728b0120d5e7b838b5c7ba0da73b1ae28303a2869a46d78ac94698d33dcc61069d2bc85b4d0e27420e52f710e1c48394b4d3e085c8d032babd570f)
(k 7 10 0x8f89735cf72e5f7150738a89f698ab41bd448e3a979158587da571521643bd5626790149443d253cc543cbd53e9d2024061e1570f2a6819a7459284c9570f272b913a9fc049f9ee8313e42d3b4194580b4dea8d1320aaaea2a998585793b5d1035d9550e11657d7421e1e2ee4e3edae555585dcbc8c9431d1a59e95))
(br 85
(k 6 9 0x7d13a7721646891a1f4708d7ac9eda8a94c9398e2bdae51c6b9f692c3d27b68af07ada68e798ad0c0be7d4f86b9e4de0553ab5d16574458f27dd1cef57)
(br 99
(k 5 7 0x2aa0c2949591a5e8709b3a9069f1553a94a2ed2b0b)
(k 7 12 0x34c34c3d4665eaf11a6793ef71ea51420cae5513e20c8b9188315caaf5468f548499aa6918f7a1a7c48d3ecf0a6a185350d4f0b3a88352c342ea1a435624363a29c50d0645c9cf708d2c9761f47a9645541a1e4648c7bcccd31ea2a8fb571473e86b1167120cab434f84394e8a94c8ad0e16474bb6790b1dca2a1caa9eb5d0d63e84390b48d063f2bcae55d153bd1c3e9232c99e1ead34fa5e5e9d))))))
(br 78
(br 81
(br 138
(k 7 11 0x3d57a4953255c3c8fa7c879375719e8fa9c8f84fc3df62645cc3e17471764f9a64d89293ed326e1e14320c9fb7c953185869a7e3ef719e55a1e5d90b54d3e4749f8f94933c9f9584c95667c3c4caec4cc74505457c9325c8b3aa7552931d3ca7deb27)
(br 162
(k 7 10 0x55646f713f1f0bb67a6c27cbb0ae5ca4b0fab8cf538aaa7c2b8bd4f92567c3c67aedef4334c898bb7a91d0f28d21e80976f95587acbd1d176868bb929eaf96787cc741e47f016187a9f45c8774c9945e984228637a9e440932204997a87120c795e9bca3c7d3f27)
(k 7 10 0xb993c048099e18d3e10137c9d562e57a951f64192b5ca260cb0b061aac9e02a5087a5f0bb0887c0cbb13327a985e94b0b17ac321693a7d7325186558bd4f8a3a1e95a248190d93a654a4ac284a3d0d27559330f2ee4a09f939330f1ee93aedeb21)))
(br 71
(br 97
(k 6 9 0x738791d24a4ac3d4221e834051540d5e8721e47da69710d41945808a2c049dbe54a0de31924795c887a3b252554327)
(br 103
(k 5 7 0x1f28188abe64f2b12726d1952c7439a320c7434cd2393a7c8c9365052b0df0327e4ebb)
(br 79
(k 7 10 0x24e6310131cccb32d6d311934e1e4b529465337b85c98c2c9723c9ccd393d4c4c8f247c2cbdc3aaecd33b91934d670e64bd7669d5c998595dc9c47cc65db1c1ccb920e868c9a6f71fc8c5d86321a8334e4e1724c8d33cbd62b0b)
(k 7 9 0xbb1ee4cac421a8cc7501939eea51062ed019989b819a624e7324e83176588bb46c0c80b4e7625469c0457a0c46a3293aee46870bb929254054a4345dc96422ed0f294474c64391d528a4c9cf74cbd62b0b))))
(br 138
(k 6 10 0x41b3c87aac31e5ea59ee908f2711434f92d47ca1c95f22ecb127c79246286ab27ea7557ac9c87853d0e4643d234f84fbd65ed32aa19d2f989663dd0fa19254c441d0c19e4e97d5424f49aa9e5eb0b)
(br 144
(k 6 10 0x92c2c3ea3e95a1a52d0f9291d27deb2710f09f235eb23938fb1ea9f69a5c49e561672587c0c92927235eabb)
(k 7 11 0x50c7db4d2742c4750f4ae068c92f2ae4e48da640616a508595393a7c85aee622a69f42cd6295672512e5da063dc8ea1f032ae53aee863d48b0aabb05523506206a75da1c8e9f245976cf2464196912c5f468f555cbd194c62632d28e3297a53da4aa9f2ae328a73f8311e4e2169a3c353146853da4aaab938899072f23a87c8c7b91f147899ea7dcbd2e083b49547d93a7da745)))))
(br 60
(br 138
(k 7 10 0x9f1763d89f51a544e451c3deabd16226c7ab4ccf27d3228d270a37a89f39b4d7b4519e1a69f2bd325889f4aa3c49d3224e993e92a42d1f35d5e1eb0b11f7c8957ac9d46ab1564f89f4a8ea26d0b3d89f1ae93aac7ba4e85af546b9)
(br 150
(k 6 9 0x133452e4558f6519322ac2ed563dd0b40d8e9992a345c8a349e8a2e42acb951c9c5cc2e4abd050aecf62634d42d462651e35c8597727558a31767b0bd51c2d7209f5da64818fb1770b3daad8e95)
(k 7 10 0xb109e329a627cab34dea9919e5592534d1e2ac4fc9c63a6c5da1f0b13e63b4d32750c72ecab7a92509f86956f513e5d8d3478fb6394755d15328d15634cab7a8a31472709f39b4e8abd0a394e938a36b955561549f2ad8e95)))
(k 7 9 0x8b3eac42ad5e69a8442d5e24a7ba5e8fb1da6a50af34d423dcc711fa48f992b4c92abd4a216af4aa3c30c96a7c85aad2a25494a057a1c52742c94bdcd31f6929a642d5e495ee8915e4965a55be54aa3))))))
(br 81
(br 151
(br 120
(br 133
(k 6 9 0x43d324fc645e932294d6409870105292b1f0658fa267720298a5a4843b93f2d8f95d3209f389394a99d130b195c678f86962c057b470a520642a64214d662af60327)
(br 129
(k 4 6 0x42c9cc502958b1f4b880a164ecf)
(br 135
(k 6 9 0x2bcc926a4e6322bd250aed7a1a64a18fb9aaf49492b14a9a98b015eb0c4ad0a4851512b190d3255089718b015eb3c10c5733d0a44cfb2567dcd57a9f)
(k 7 11 0x12517a17a7d679194fc7c649325e91f24ebd4fc4c295ae4ad860714e63ea5254854f8d73249694993a7e26fb26a1332d9384a87b27d4b2d09d4f986772bc274574fa163210a9f294bd0f642b5cc5899254ecc9095216329aa644ba6abd0694b52e14b1914ac533b3c54895274858ca7e3f01))))
(br 92
(k 7 12 0x54cd50313517a7ac9d3e5483dda49f282bd668bb324d74065b130a1a6abd669523352924e9aaf53e0febd61c3c27d9a2a4cd13e61a760219295295f71913e27cc98f95e48c9f5e92b47e0643c4ab241ae4e8fa7deb1513e4553221e96b35155e9154b48a99a9925a9c9254d59a4d62abd13a43d9a2ec5e932cd969358ad9cee2032d25a9d9327740c4c9921ad3ef50c60f24c53b354faf64f0b)
(br 78
(br 107
(k 4 5 0xfb24e42c048abd41f24cc3deacf)
(br 147
(k 7 10 0x2ed012aa5da3a4a47da64bd809926f17a1f30f7a88581b3c43cc981894c3cc97d8bd80b0c858654c8fb4048c9133294b4994887a32fb133014290b263133ec948e24cc057a17a43d9ea2be48aa27290a9cb6929490143e42989212aa65ea9f)
(k 7 11 0x1033d49b19e8aa03354648590b579154050b5e90142c85abc3c898a02993e4c985af4af4717a0e3014c86332464af42330f24301326de99858f915443d01224f907d87a029931cd42960221532406531923e96a8e105323249899a995ec2d3e77)))
(br 148
(k 7 11 0x294c523e95c0c2958b01064c4dea818a52f4f540cc31506998634d3f0f7d80aec567c3cbb0c561b260624f2124e8ccb6028522614b133ba3e5e9137a8c52329f18ac380a06cd042d25010d6f54f8f540caea9)
(k 7 12 0x4641322932767bd61e3d62680cb43d52d899011eb3987b341f4cd3d4c925692a72a51ea50b3df315092c3d13067c3e6a93c050a1f24cc741c5f67aa4b0f1123d5327cc4d01668a8c0c3d4a189a4af98ad140a980c2d4a2145290154d353e125628fe8fc0d0b14d9091f2334d66c05860a98f9217a90b010674063e25b0142c0d9e8f)))))
(br 146
(br 133
(br 123
(k 6 8 0x2769084cd1e2a132831ea5ea7c9d90f4c97b21b7a744ed4a25a9d4c97a29a4ccb4f52f53eb909f5ea770d)
(br 147
(k 7 10 0x5522a5499a8b2aaa09e4a08bd8a99ab921eaa89fa0a7496942554a15e84ea76c91425c93a99378f54b4284bdaa93996d6c4b5931355896a3c4e97a275333125a5c4997a97a6b4fd4c106ab27e9623e9dce6ab0d)
(k 7 10 0x13e538aba3cb42ae8e52d2d8089d0772aaad932109695d7219d564354f3913a2753e0d6b7a74b94c8b913a5ca057a274b93348f9542953a66a055618664a744e9729922a9c99a3353a50d1f22a66a72575caf462a3e47c66b1466a84ce19aa127266a5ac51531f3baae8e13a5c95c408cd30c575caf54f0f)))
(br 103
(br 120
(k 6 7 0x10110a3e53b0d08b2761a2a434b16031f11631462a2cd22750a1a4618d329475430f2863163e06964a2c3263a671f264a764f03)
(k 7 11 0x81d2c34c3c44d05190f51eaf94a87bca51952895284991513de524ca32a536c5449d9248c6bd4e1e2831f43d2124f2d80896992c50c9a0c9e062d72d2730d1331518a4e61a94c3dee8510a10a34cfca2a2e3e0aba094f3f19253a2e0622687ca450c35eea924e8791f21a3d62b277c92149c93a4696c4c506869ac3c27d327cc55197b81335146a9c8e9327c9530e6224852048f4564c9e069d))
(br 97
(k 7 10 0x4350319a549453c8cd08966a74a9699219ac044f992474378fe8fb260613a7899c9f8691f2062763eab2423c52d6493b3b13abd80c9c0a991c7c8fc353ef70f7a1927a98af1e2851e2a150e8e15d562048510a6924e287457b9437a8ab629e43c93ab95e89723e62a9c8f8cd08b62bc6e74713a54bde530f)
(br 85
(k 7 11 0x2ee6a2ee467726a1e335314255924faa4ef1f18a132468f13352ac52a6022f4a947c2b91ac50ce1fcc55794223f352a48fd0c2b88922b14eef187d1c80a1a8985d9232bbd481878f53e46693b352426689578b1445aa63ed7206808a13790140d0d5d90d4063e2f4f521e8097364865284de7f13a5084c93a6f8183ca549d0f28d7aaeea647ca113b0d0ac9c4c91de3e5ec068f27)
(br 79
(k 7 11 0x80a1b271ea15d0a166f54c9579492715d7b0f0429f3154364e3c4515297ba16263c4275332d21a788d3436520d2b34ca161e4544a552275a7014342664e698a554bc63e0994ec9c8a9137ba021ee9d879c44eb4d7b471325e8264d76750dea4d4d32a63e3d4455f280a1b1f6b89ca8a8528a9d2a45153a54c4c2745169285318f5216521ac5cc7d325ec55ef23)
(k 6 10 0x12928a5c8b94c97b0f22af90d62a63e335af014344ca262f4998a852aa45e94b1594bdc818ce4b4236525cb344caa6022ec52c55ee6f))))))
(br 133
(br 123
(k 6 9 0xa526252a14324799684a94b2d48e2af509f4a94a18d3b7aa3c4a94a13240d4d2d7aae420e767a97b0d)
(k 7 12 0x17a571722f5e31f1662b6ab6283bd6c2a94a19d8a71077648cd33a550114f0d10a628264bd339f52a18cb327c4c95e7712a449326752bc43b877528a93c4cd9aae63f47156788bdaa8529dc854784c8f2ab6283ca9e8115254d9aab09f35ae5ea06d80ae42f49f3c895214c545862aac992f4a59689f69bc63e17a42d7c8fbc48f9ea5ed561b27))
(br 135
(br 103
(k 7 10 0x1e4a918a52bc47884c91ac5808c58684a94b2707d94a3ac58fc0c4050218b2b47e5218a7986838a95e2bd102788f18f8570af1f079409e2d711ac5808c326a93d4c40ea62948d9dc861a850529324ad0e2a2050d42850cd7a9a049388d6baac4195353c34f2f5)
(br 97
(k 6 10 0x2948d2a48fc9c5587e8f8ae53b14157214aabc172f729e7655bd4a38a71eec99d8a7326528512a42935408951e642254812428f9e5ea19a95214e2bd)
(br 85
(k 7 11 0xc51193d52a25af54644acd4ae8f80f52aa5577350bb7a8c58fc8ece771353b87f10dea8fc9c12b352b8570c5919de3e46415d12c5578992341e52a4c92d1e51abb15291879a995dead71433163e47c264ae46b16023145723e9aa8647495649ddf747)
(k 7 10 0xbd14e949731f1725e8a952c04a194e2668a26ca95cbd4294953b8f1428a97a8b948c4a99a770cd9aa4e91bd42b8f14368e91a153214a9a952295a691c7c1f7279696d7b82ba95a68594895214833c4a1885a995d7a9f))))
(br 129
(k 6 10 0x53c34314675584a9925492d62a5c62a9d9e20264b15871f037aec33c7d562024a94e6f214809931f6181e642869bc5490d3c8c5295e31f08ba2a5230de286a159f27)
(br 134
(k 5 8 0x3dc67af427cc34282153ef15e89f33deb270a093e8513267986c5296021af4128e9f30d731f)
(br 128
(k 7 12 0x12327642c9c294cd9487b5c9231163cc9c3155e3c91633646d711a9a8a55483ca64952358b4755878c9c26aa4d310a669eb234f878a145488d62d14551524b5637892742a94428f2f56785c9e43b97a44902cd2a5871f)
(k 7 13 0x13e61ae427c9199e3eab09f2adf6264a3aacc3172c90b9a3a7c26a7735d56f98f84097acf0b961c7c4f9924c94a5e8649ecc310a9f7d8858c853d163e54d6726c5e932d32a5ea256a52f4c315f2663e7a97a9f5cc8def15))))))))
(br 146
(br 76
(br 133
(br 102
(k 7 11 0x93d4cc72a33724e6b89f24ed7a998e1a6d70debb9bda48e8a8a5a81cdd760c73ca5e33c9d3e5b1720f72d63bdc4de5b191ae8f88b5c98e50d1f7f84f8ce9bcc4879fe63d0c538bb638ab33b14156f53d9a65eb5ea73921e5d9ae43d1f35d5646450c3dfe27cbb35d8f21)
(br 84
(k 7 11 0x4ea94434f697859bfd53436864dcd743cf747abc9794e7fc0c87a3223deb150d34e90d31cff428c943caa43487bfcd20d71952c846b9ee14b1f14b27aa91f40e6e26eb347c8f9ec538f732569358553dc4d966af2bd0dfe15e7708b294af3bd1d27286d75581e4af36c74a5638a50fc369ac1ff2781835a35ea579551f39)
(br 78
(br 138
(k 7 9 0x6b4343bacca6a961672da3bdc26f532aa96d1e6228ef75999cb3820eab033d66240caf3d5672f106598a4d5463b25fe17664cc66e52521879194c5212df497bd0c7ba1e2ee6e2633731e0643cee525317a8b318d5e8f)
(k 7 11 0xf718e2ce6ea9a1419c5323ea6404d727da7272026494987c0c7b89b9eeb351c4dcf3313287ba6f3153aec6b85b9695e27d7a2e4a511e6989f34cb72d09f9897252af64e4c447abd7650c37bfc43cbc438df2712f14ebb326633726e979fec781d445e8a53b8d3156879a6529dcbd938b321d0a32497a870f8184f8c64115e96cc57721))
(br 66
(k 7 12 0x93cb539169328b31670de2bd4ca9da577318a8a198a6b967539ccdc1aeaf908d73dc564acd4d5f379cc349da1e4642eed269cc62a0f6458d6599363dcc6af23e59b4e72ff1765995e3de323262a34c5395e69904459ee698753255f31232a59c8d727cbb1764f96c2cdae5dbde5ac7)
(k 7 11 0x31c50869b1ca3abeaa75050966a191f5357c3c286627a972bb10151d0f3dcd75787f9a496cc577210ff434c6819a621a7faa6a10c6af40d762ac69c7caf40c819558e40c29e06bb20649c3dcdcd723d77530a7629539ca4e5d8ab26e97aee06c796898936a12630313123ea6f534c263378186f26cc669abe2a79)))))
(br 127
(br 105
(k 7 11 0x91a7c4f87b27e73191535788f4bc28543a99ec57be4ea3e506214a12f51f4fc54515522859a54c9f788af47e731d26a5985727c6b314b316749428b35e885508a995c91a5ea98853b9ac15ea63bd1d5f0f)
(br 129
(k 7 12 0xa99538ebc4349e45d9532acf26690f4dc91a6e6f31d3a8d11d78815e7278d4d5e3c48d66853c7431d3743ea28d4ed0c5d8ab1a4f21a44eeb2a9a728d428c77886b2ed9a43c78c74f926208587d664218f0da8a353b2710f324bb3c83ca0c33aed9ac51539c9065d862d253911d3c91b51918af0f24e91657a142ba6e1e0d68fcbc50e1e5d9a51d7882aa342b8d643eb32f27291c7592a9)
(br 89
(k 6 10 0x50c8d12f90c643491a25e6354c8d8781ae772113f398ca142bd219a887a151a8ca74456768f95e1551d6495309d3dcee64d243592f3babe1e12f35abe32a915e428851dc3babd3af1)
(br 65
(k 5 6 0x668f754b1443d8a8507b42a5e28a9d7ccec13f274e99abd)
(br 49
(k 7 11 0x475153353723ef121e9b84798b0fa488b2ee760cebb176cd5090f26d7a3c49dc649c9773726f0f57d4c4e8c543454d51b39ad1f548429ac59d1f35aa47b8f954d5e9b8a8852f47ba851f66c8c42864c7de24750f27d9a1933b10f6287bc650f324d74923a4f9931f5485eae4ab4e815e7219226f759c95e2a0f14e68e5787d4c2a4f187cbc1ad522a73978c755f43)
(k 7 11 0x11f2bc49c9b8a99b551358fbc42349b9c82a8af35c6457a6e2a1ac1926baba143268650d67324d6af28a2865509fb39ae731f548458d71f66c8c26cf64681ed534dabe2a09cd4d36af789153c4ab4e89cc750f6688ebc426cf68e91b393dc2ed1a2ed36aac36662a69b2349d15e38864abd371523a87b364653))))))
(br 103
(k 7 10 0x48d1340d27227190839398a8510649e06f10f590a0640de226c4da1a9f42aeca1a3e48c41d0dee0ee532871f0ee918f52f506d78788517a7f10a8d868d74347aaec7aaae262632f25e8d10e539165d957430f99692f78c9e069d08e94e3e47e1e47d518090f4cc8ac8d137b89d48d0f32495bc44348f1ad0ebb2ae06a9)
(br 145
(br 102
(k 6 8 0x1a635e930f11a8a8a144c47a530f3d89d2e47a8798f94315079479724ec3d3ef70a731d8a23a959772f4dea303)
(br 84
(k 6 9 0x275130f64fc5447a1a35d0d3b89babd1f9cc0435c358da8f9ca26055d951b1f808a4d0d1f23e2af511e87a5e4e5458f89594f45628628d7570c7468ae8f0ae1bd766289d35cbea303)
(k 7 9 0x207532acc718a638f526ea998f0140e72850154f64fbde3243c5cb1cbb0f54f8f9579e47ba1a3dcae63a153627c1d4f611f672b93ef50ea3cbe5a7150852ec87cb515a1a322bc194a74395703a88f735d0f4044fc55a69d)))
(br 151
(k 7 11 0x11f55de220cbb8abe428431a26af78c3c47e6659c044692b25906648b4c55760d67f26c4ea36a220c59b24454aabb10f5553a789ad522aa9d31c508d6f193c0c2a60215e8fbc62619a54bd444d435086bc4cb2d0d5ef1879ec23ef11e23c879319363d4aa3d5a7157c878c7cb380866859c853a0aa8f54bd450bc61e9f)
(br 85
(k 7 11 0x1014341e2f949daf130cd7a857bc5030f1153e66e879733e64f0306bbc61a274f12a6020f235d3b010f22a8f93c5214ec364e26ec550d2781cec50e3e3d454c7e0224e54bc62619a772842b8eeaf01527757ce521a194259bd61f47)
(k 7 11 0x549e23c66a598d393c042cc966b84ea0e4f0d03491abba1853a0c86aee4f0324e49dee0671eda71f8091f49d553c61a19c669525c9ecf9067939a6f1898508f186c4cb313ad317286d0e1e2aa55de30d44c15c6b25c86943470ae4baecc60aa9d598f569c3ea69f)))))))
(br 103
(k 7 12 0xd21d53661a848a9e24288cbfd032a893c0e5a43491c55eea50ab4a9724550350aec4664648d3e11f3b9434354cc37c8851731f07cc9d86a1868851dc4d91d61a85fe55c2eeae23573510f18e9f25cc9e069d13e23b1f282508bb9dbde1a0aa95274bb0771cd3ac97f81a64f3b47c9fc8e02283270d246a8243aae4b95508b4193c04ab9570a0a36cea1cfd0e93aee06a9)
(br 85
(br 84
(k 7 10 0x81cdc36c9c8b1fe43cffa4a3e7a88d15e06790d721681cdcdaaf0a0aec93c760622a40cf50ba20cdaaf9ccdc40c833c88d1766d296a327858711766d206790c236abdff730ff2a30b3b89b9af0b1065dbfd5e4dc46c3dea0af0f2162ba0c49c8637aee0655)
(k 7 12 0x40cc90c2368773d5033c877093c2d0f3cbd48a9e3032aa542562a78ae4a121681919224818755092a799090b26c448c23cae47f82e69ed71f25ccde16952322170f216d730a962a1433163eff78abc30e4e0f2c58f87ac8cc3878469e48fb14bb7f8248c3371868e92a469e42b8bb46ae606cd))
(br 97
(br 78
(k 7 9 0x11b671928fa1ea11fe4d61e243358fa5c26b1f809154cd1f7f9292e6060c6949725708d18d428787d5c21e8aae5ea4643ca530f3250a224795788d34c3262a326a30b50cdc27c894290d3fcf91193a90f0f119a89e31d0637f86785b254327)
(k 7 10 0x19a4690ac527c8f9e2428f122a788144ce899ca15a60d342a3eff23e47cd30124e4a4cf0366a944b4f16281d62a7908787a147fbc5a62531d40c6288735c3d9aa11129c83aa54f212a798a84dc86a5788a50a5284ea9490f0f1fe85b250aaf))
(br 79
(br 133
(k 6 10 0x176699e4324b35d844cb452ce5a6851722151f172f53a8b9a6850cf2bb43a741ac46954c61493d65e8fa4e4320c055a4c9eb6b9b4d0ea9)
(k 7 11 0xea94c3c1e259c7e02106599a6874a61f2f1a6272752928787a1a23e7ab352d809395247519a4eca44189d284a90eab9a4c55ef2319a266b334d3a021d0d3343955520c669b34599a649cd32da743189d43aa63e2468723254bdc2eea631c9c2a4e6598c618da691c7c2a576274a93989d598554c5a650d3131d5d0a49cf7334a918c3088598b4d42ff))
(br 100
(k 7 10 0x4041ec83152b3808b387cbc4e8a98792d80c8c59915508853155e085439e442abd5226ca91423ba344746b4cd4226d5e8f98d3aff0854d9421d48557846bd457ced520a12bea252485284af8a9d44566e9398d3b0b)
(br 133
(k 6 9 0x276d736b1c9c830be4898aabc4662a2026b98c87968d31ee69cec579a6879ca14525514ec44a1caa5353b1ee6398c8735a748085798dae4750135e7613a2a92c8335d0ea9)
(br 127
(k 7 11 0x3a954214ae4385747cc6670a18a93942bdc21caa18cce465eecd10347c41cec872a8837baa4348cd50953334a93c459d532bce50ad30c621e5721c970f931c9c43a4e47d2e3f818892cc19d126305718e02a94290121eb33ba742a8c623ef1629153c41ecc3396990120d52af)
(k 7 11 0x4ec350134c0f1629d61a80c7c2a66e93c0c47e024a45491287878a920c9b81cbc638c534d5e6691f0d236abcf521ef7548670ce66854aa3034ecdc86b5cc73dcde2a4a8a724299a2bd3f54553011360aeb3a0d530315e4ebe50f23)))))))))
(br 133
(br 99
(k 7 9 0x12b212721a6f19687b40c9c992b30799c93ed390c7c648635d9152153e5b5152724f9ee6647c214f64dabe4635c42ce5663c48527cd769c644ea327886d116859c89d24659a1491d1c2ceca5590865085919ee5b01)
(br 120
(k 6 11 0x11347c2ecb931a07370d38f850c4cd340c966709da5483b388b2ed3934e6e8f8bb22a9f898692ca9aaaa55296028717a96a0689c9c44d5e4cc9ca030319280c4d160ea42aa44ecc50677)
(br 155
(k 6 8 0xd38caa4cd15e2a5162328559842c65a681ce45d9032cd135e9133d89ca14cd69cb440e72246633242e8b334ecb0f4e6323251315eb334c64c0e6315)
(k 7 11 0xbb4549c8d390a2aa9115899154b5ea4b6024b419603216b9011eb310ee6bc643ba021ddae47cca4c57b2123315b7a744c51924e819772d23298c553a11f3d52d3f95c4e9167735d9ab90334ced39093921e53647218091543c80976879558aa1e32ff))))
(br 127
(br 140
(k 7 12 0x2ec791a6f13349c915919664e5a68512e6682b8b335aa445906cd14a9d3b862c843ece466d0d232cc0aefb2cc6b9cb4d0b490214d68b2ecc615c6b2ed064e5155985769cec638ee22a5d4e6b64851509bd4cc61d4856986d59ce4ae06334eb64d2e5013593512a3ece421672b306b31c8d76af18e8a8852bc5cc56463250127c2a48557ce515598096754b98e2949533ce442a2a4aa7da71f)
(k 7 11 0x8719c62a5c2ecc5919e2aab1c2cc62c0e522a345316430f123909e211a5498a4b18c62c8e071d25234e422cc7899aa10772cd5269abe3afb24e5498aaa8852f4af9a9069189d214a9598a92be3b011398a85499a78c747cc568614c4e895548f15798c8090157c8c4055eb39a8cd0f2a9629690ce2bc9525ce49f19a7891a3c66aa4c75a71f))
(br 129
(br 103
(k 5 8 0x2869388d1eb2741a7410e8d49d3abb2428ea2a2563e25e568088aa0235a1d76a9)
(k 7 13 0x8f2748a8ae8f9773713b27090cad76c7090a7280a14cd2524ae429d46890a473712afb1f60ca9d46cac2ede24ec4ea22ec334f18e8852949590cacbda18648654a576fb2ab011014e9e313938c73c529226326931d11f948fb47c78c4e3b572525147d85546d9642294958ecad5215d1f096649fcbb0a994a621fc32896bba8c4e2a87))
(br 128
(k 7 12 0xc691966972ec6292d63976579e42ecaf328b387a3217657996423142a91a629945794a59a065a14b394b51f63a14459763d6422bea226a938f5908af296a32343832cb51f15593af42aa5a2368a85091c852e4b52193bd53e9d15e1667747caf12336bd48f95e7a9551e4e857c8d1f63aa48c8bd878aa9f66bc3cf64187b27c3dc64aaa8a1ee6b1f9991f35e26f1)
(br 135
(br 122
(k 6 8 0x33469c548e89f19a7b34ccf96d241e5a6479729bce41fd6fa48d30b0a0e464fd0d3a20c632b63db4e6f21)
(k 7 11 0x9746457c4c4662a7908f3d9722ed3ecd22a2f4af898772be329d0f69aa862f5061ae7b15e4f8a51f4f64a98c42a0e320f743136a109fa88af286c3154a42be2a286ba286cb1989bc41c52e5493a13a974f8bd21c7b102255e24e98e861765493a78a1c78a5a9f19a465e27b8985da7425a62ca50a54a1d6610ad728a4e8a994a1c2ba7da6fb))
(k 7 12 0x25a7921434dae4baa4cd15e6988596a052910a2bc855d885599a69d2e43da862ec8727c4f9ee6614a7110e9569bc495827da63ca73237a84a9726304d55e6326e6e26c9a98d73232ce3f150d72ed1da29524759a25c6681953b4954d2f1d252d79692d4fde22f4af17b4517acd15e2327950a3f1514a13ebd13635da6afa28af2851f8abc5f20b33152e66cb48abe4968498a99a54ca5eb13))))))))))))))
(br 103
(br 120
(br 81
(br 107
(k 7 11 0x10149a5424a9b879fa3f53aaf272559254e55e24e8fa4455c6c55a322ae3f177e92349c57c6c282ab3188d505171f8088ba4c8da14349125494b1f11b44abe1a22c94a829d9a4852428c88d1a64aa10fa0ca34a0d4aaf87b144c5254650d06992bf62e2861ebb)
(br 143
(br 98
(k 7 10 0x122fd43448c0c919564bc0479887878548f297808fd1223c8d30f0d30164a6c3c8e211a798087121de62843daa43ca368a234851fa799e66213d5061a1c606f328221e8e91c041c51a43c3cd2504d508b389398787981a344ae0222d2b87a1d22a7)
(k 7 13 0x12a8c84a90ecb13aa77e8c94dabc404f993927658122f93391543b2ca720287cd41e6693e54e65c9ce21e70f4048b92ef902b9c50a4a88ba15f221602c94d89f3e464a6c328f33c8f3349f2a70f927e623cc9f348229314e4de4bbe522957eaf432d1a32cfa1311a51e670d265a7c3e63a9d92879a1e4d6028d196798accd602fd328fd11d47c0c53c3daa21a49ca980a3c80a6d4ac1))
(br 101
(k 6 8 0x8d4cc347e925216021fd352361b1b095354a1c86562161b0304b994858082150f43087a191b1d81cbc4353a404214f227d32106859cc357a1399ac358327)
(br 83
(k 7 11 0x18b0d042d0cc580a1b1b103215526097a15740cd30d62cac4290d50886a8492c0d3a60834c6434c0434c3430cde4e4f3468d30362841a730d13223685254c534c057b27034a0c9162a3231656272c51069caf61b171422a50d42885129929236aa8656608909a42384291e732b28a8a8999a869429370d5e83ca14910f91e50a5092221656870f91e6068d23221e4a54d4107121e8b23959a58b0f)
(k 7 11 0x21a30602435428190b271fa25e020a192d9e1e142c110fa1a1abd938af4645dc362e9b10a30492aed4249c4bc050d0f9284c94392f0f12f94a728689ca444e90ac97cc5d7a48c81a5c86903405860df0d4058327069609f3174790f04dc962ea10f651ea30321a8790f21ed550843a3452c9c93b1606c118a8a9278692f24eb3ce61e4e49cc344e64e4d9294e58af98baf5072b)))))
(br 74
(br 101
(k 7 10 0x13efd03e5fb1f53c0c48a5627df71508e3f4fb3253e24679bf47ea7d2e46481c9447cf64644bc7d3efd4eae427606136ff2862e5fafb8a87f89d7dd5c13b31285ff378caec48c91c7dfa0c7372cf2320c22e471f26ea18bb476461433741c65fe2471909f91bf5f647448c488eb472b31d8fbf606af)
(br 121
(k 7 13 0x11940495a4b030d2508f224cff0f7376388da1f2927e87a37252371954b1425d372763213a24e6f1912f4e87b4d93e27c349ed2f1f7e91b24c4d428ab226ce52f1f808774951f8782347b4bc7e06b920614f031370f0695393efd8f84d45cbf49b8fa5e02bd202819019b891c042f66eff43d36bb)
(br 106
(k 7 11 0x50e46af23a4755624d5f1f0ee54bec474f650d1f57bfc474f24749125a94a3afb5595f030757d8fb81a1e43dae3ec7dc0d8e246fd12e48bfd0f5388da44539570f07387b5d5243c87c64499371f21ed757b14578c755c96aaf2f7d827632932bdfe15748df67726e6babe2e1aeaf87854cac274a98ebee06bb)
(br 126
(br 93
(k 6 8 0x92c5c2be5e81d0c47841a648f9189720c8f8bcdc3992641b5c2a7378aa3a4de4615e81c7426537199788ecbd3917aa4cd45c8d2478554ccb62efb)
(br 94
(k 6 8 0x11b0692bcea1a4b9809222467925d3f1f07b4b90120d5e07920e8f1528f1b25a9a935aa935a4c5d3efb)
(br 92
(k 6 8 0x4893e46e029b2021a44ea4caf41cdc8da2a24497a0c49a7e2efb049cbc6392e7b808229ed2213b331636393a9311f234fc7c3d88f9ee2a156771a4af8d8ab24c41abe2ed7)
(k 7 10 0x81d0c45e06fb1431d4f64f9430f7638ec7c3ec3cc7e3a47602a909748869808936b8fb1177d9018f9ecf92368bb5d56207471af17103a39378ba46693e54ec512f8093e24dae41826e3a4fc7c4fbed3222e91becd723e7d9ae930c797a0cceaf))))
(k 7 10 0x8340c49a06a91ae49936af1064752d808d787a062f410f232aabc4190f0323a8ba332d7daec8f91f7fa0657857a6c87b5d761931f35d52177170854b6462a4ab2e63f010972a58a5c89328576ff1232ac48aa58a5c891aa5435dc0d1f25064bfc49c058a247013e4549a454a4d722a62a49b91926af4c893126a7126af023a7df63253640462c3cf953af50b1b)))))
(br 144
(br 101
(k 6 9 0xda3ca74216028687e9a4990f29d53942bd17a4694210d98a1c970d59892f3721b474eaec4c848d36991437e936c94290d4dc649327711f7e89f7da06869e47f85320c8eb0df68692581a1d3aaf)
(br 106
(k 6 10 0x2ecaf4c93a14ef30d2d754c645595214e9162c7c152c54654e1254eaec41abe6e09d61a853b95858d52c52be3eff1ae30d42232a728650e32d757a3f0f063aa6560f2c728647aac62abe3f03)
(br 121
(k 6 8 0x14a4350a8f075214f2a708f52895c0c5291a21552a153b0c21a9d9b8754daec4d4fd3b9064050d4d869264792754ebd)
(br 126
(k 7 13 0xea64892b253aab04050a79639433ed86a924a47cfb5487726ca7495323ed0135c26df6991f640c48d0cee26e9326f4348d3641b250a26cfb23e6bc9453b0d3aaf0995791a35c2be2afb22e81c953abb1362654e1929b0f24c88534a9e3e13210a9b1228364abc32a7df6bd192538d7262af44843b2461906671ae7da6e419ec46586a748829c9320b5c45a36578af1ec8f64a4552c5)
(k 7 10 0x1533b064aa63f0102aaa58a2757661bfc5d98a31cbb54c0c296322bc7daf61e176838189b2ec4daf440d233b936af80840caa47d56c7103a1887a1536af0af87a06bb92a649284dd254050a9b578fb23ca7618a70c942a6c539f7355e8a7294a12a430c8ba4d52136631ec9ba4cc3578a911a3d9867953a158b1b)))))
(br 67
(br 151
(k 7 11 0x6ba3ea92bc35586578a4b55762744eaed96fb048ceeaf2f63e7cc543cd963ed5e30c932bd52256c1528a50777992661aa47d996af8c826582a512e638f324d82a91233b8c1292b3bf4d665abe3f0105d8a54958ea99585494b017d8af6581dc4e532489ae02af1458086b25e4aa98fc0c5e85e95e839b8bd30460a0e562bd031762a586d57d9af0f)
(br 172
(br 135
(k 5 8 0x53d0c40d4e4d506285872b14e4d83da9e071f14e41857a0d76142fb29d86d523229c52a6e3ef3)
(k 7 11 0x2a4244757ea9c0eac15395ecb1397997a13542a9ca560849b149abf55f0114e578c15289d1d4a9196bb0609967535686af7f8fb20d010a560a9c5395ecb81c74528c57f84eaec4eabd962a418ef35495e4dd3f5dbfdaa2bc579527508fabd3a30d52d50f354b15fb19027d3b275e97647d5e0a718a61cdd532b14e9fc7de70d))
(br 158
(k 7 12 0x51e46cb10d65af4a104a5ab0f62847606879d4449b43e61a55c7b2727cd0cf387a1582a70c58f90f4dc62c7d8214f0f14f1f6a81d632a165abc2a885155fe2ee0609bd5d4393a3f0d23a9591d8fc0cab89b08561a9e870f60830cea62c65fa05d8ebfc959f64763f030f61770323253b0eae0ee6bc9446586a7a1c3daaa9)
(k 7 14 0xbb07da75761874323e7b54842b14c311f819ed4efd09b8f9f62a58a0e29bbeca761820e1f3718b1f578ff15f0f5db544ae0615f4380861a6b43186272a48f661a9c9ba1c94918a14188330c7b53cae1e0fd53c0c4043f4eb03539cc932029b8fb046b90f21ec53054ef3049d3e283314ec557a40423aa78083abf6071f60880c8cf3018e6efb3fe2a8ca757640c3fc419d542106ff4ec655ecb))))
(br 151
(br 53
(br 87
(k 7 10 0x354193237ea1f254048cb2c4661e2660225c9320dfad716724735808ad8c745ec693203237e8c908a4b89764bf6071f10a215fa246990832cf013abf4b61fb170ea6294b19a68cb0d72a90a992368e9ae2b6938bbf592fb)
(br 84
(k 6 9 0x13624daf191e64998263c7c6bc3c958978fc0c5253625cc7958f324dae0f6970b6c109360b1e3f012928097230cb92d89335c9738992fb)
(k 7 10 0x4548b89180a2a9f1013ee5a4557a45519658f324a8d24a9b1e665c6542bb2928f927658934b425dfb1f32cfa3ed0123efd5e92d32c809263f5e71f46879c7c45e3f25122bd116639d536b91f68092b3ed864044c91979ae52e47d016391f24b0f0c57d9368fc0582a5)))
(br 60
(br 128
(k 6 8 0x65a3e196639d536b918226c934c8c1264ea4288f99c49b058aaf10f47c8fcd4aa1329b3a90f46d0a0f647c658aa9)
(k 7 10 0xd58caec35ccb8cabc5c8d70936bae448d3626d436babe32119a4aa491926af13e3d8f34d86549ae63efd0b932e3f030998a83b9aebb2e44cabe330f152578af26ab98d8bb0c59695515f397ea4c579769ca63038ba1e1275912ec3206609036aaec1d5824dc837eabe3a0e23bb0c6293265abc41996275aabb1fa65ae632fb))
(br 87
(k 6 12 0x26e8fa6cd732c932c68301d47db196c9ba4b234d94324dae4646bc5d06fd0839b8996bc3d032320ee41a75fa1971d23e8ebf465c64ea0f641ae49932e6a45d0f428832847ecdc4db258afb)
(br 84
(k 6 9 0x24c31e3e4ae061032d9551b80a3c8c8c73263e47d1b2364d63e5b80879a861e9b17640526d712640c938b88b24dae4044d92757186629eceefb)
(k 7 11 0x3143e62a9b19645d15958fd8f841c5df69f08d608bd24ccb4886591b43d175e9542ab1cc14d847e5a24c49bed0f8cd547da3e8ca2e87cd435c49c5dfa81a1f254eae417b2b32c8bbed3e45d0f21e8aa6d424d481c751522e8acc49aa1e5944c993558ebec1af177e9438189b87c953abb)))))
(br 60
(br 165
(br 101
(k 6 9 0xa714e57c0427c4fae4a72be3e27c9baecaf7dc544e81dd266193e9d5c97629c18dff373547fa755f19)
(br 121
(k 4 7 0x83172d71866084eb0cc712b488f6c58ca1ea7)
(br 106
(k 6 9 0x33bf543559dc54a3e45df218f1d23e9babcbb7fa6c4d93e24c879dd76fb15e3ed0f5db5c7d8bb26e4eabe3283)
(k 7 12 0x7dc5d0f23e29c53cdeae1dc8326ca7a1c749aa729394391862ce63e56446d0e3b0111f3ecd71f606549c5d238fa7c8aa6d721ac3bbecd71f6247574547b8fa7c8ba3227d1d1ee3e9b548314ef1f1268b8b93163ed75590118662c6424cce31d1a2caa2c8d3e264c18e88ea4d033dc7d4efd))))
(k 7 13 0x8d3cc5c95ecb23efd1967e95215632d3e8d6097a5505ea7ca111f40d725ea9de6173011730d465964744194f0f15253c05820d2a97e9d48688798ea7798a73e50f15e5494f0d6085489153c7c53953197eb14659fa32c7ca72c18689b1363e50153d0d393ce1e1866098aa726a1873729d8aaf15986a02a98da1415e54bf6361f68faa450953038e847d531d87843d5ea111d35df62edfe87aa632d5))
(br 84
(k 6 10 0x17664bfc8ec0c628c942c6c1d63a234c52161a14e750ea5b236022bc30e868b27c9b29e1ec12461d449b14858d88d27e3efd11947dfa46449a3e57c75fe4acfb47e0647cd72463988561a9e1ed5)
(k 7 13 0x304f38fa347521e0c1182f38f92346d1f659547991b12f1f659f486a36878c18f91b47d27659d5725ea7c659821193ac9576a117a3f4f35c879ae58e0eab912987a32c5488a10b643df220c5b34a1582a711f5c8ea46d8a2327e9d5961d4c56091f21e8fa85aa47c60c3c50c6c8db250aaf))))))))
(br 125
(br 96
(br 123
(br 136
(k 7 12 0x142af0ca5092f41a7c878852ecad43cf235542354318853d4a535647431022953a2957245c50d75ab2f1ed069b252918a59088509b23ec6d53c834b5542a915a4f8995d809d61cbd23aaa7cca23c9d14b4f977453a89d1729f2a5aafd)
(k 7 11 0x15e2bc46aecd589bf4356a20ca469429f28a6aaee262ec4fb0c8326e1f29039ab4a91fabb15f398b826d0a54a7cad0e64ea8a7aaee262a4af0a94ea6ca29eabb87c844f85dae4508d549aa6561aab92826a91abb988892eca94ee4215224ccb20d4a214a546d5f4111a24e573b45e72142852869ca949db56530d))
(br 137
(br 139
(k 6 8 0x2234508db09367ad44488f94bd0649856d355615b4d4bd36c5032a7d2f8888eaad8a26c9f0bb4d9494fc45aafd)
(k 7 11 0x27f234cca89fb2d0a4c75ab2f0fe3d51f132488fd4692941c0d561974323488996445aafd4f8419848da14a90fd328a93c91a731524e93ebb2363d5022353a2d63dd151b6aa6c8f94a26caed0c88a62fd6a9eaab3bd1c5d86313d3647c27976f555852a0c8da4d5e1eaab07aa5a832349e9b091264fe41936bb2b8bb3d4578ab5dd0c4c8bba294a242993e4797a8bb6aa6c569762edaafd0d5a4aa4ef37))
(br 60
(br 144
(k 7 11 0x6543cff0fd23f3962a86ab1365683aa4c8f5483491aad061d1686853d48795a8db14ee2445d84cb1672ab11ead2bcdc1c68a153453d6a27e89326c9caad8b17081a458a2029b4288d272c55594521447d36c5568752caa2a144051d4db1552c7)
(br 151
(k 6 8 0xa29115c9aa6710f4068a20285126c58d88eaa5aa7723620cc387cdc3f53e2e536204b94987eae60717)
(k 7 13 0x9f0ad4dce44daec2ad1a2b455c0dfa750bb3f936f509b9767f0774dd179ca6c8d206fd55b542ae060ee45d26ab1378eabe72c51172b51a62863c451743c63c05368523e2370111e8523ac52468fa6e8eb54ee5249ccdc718b8a0c34ada929bc74a4c443ac058ea9024d8b013f63e1dcb935447d3e47d36c7888338eeff07754b545693e30c8357b1e3a314abc75113f62f4b)))
(br 144
(k 7 12 0x11a571950f1ea9d272ff0554758a7a93f1eb1f50c9eab050a6c1cceea9429ea284ad26c39952ab142af628ab15c1ed5e4ecc53d5574305495a93284af629eb2327cdc7a89326c54aad8a1328d08da2aa4fd1362b5262848d55b149f1710a1367b6289f245ea968ab27cad328c54683da6c6289cb153248861c7d0346aac46aa44891aad278852b41a51aa52a4d6c7)
(k 7 11 0x2e53e4988d284be4199c94a364a4554c51d3d53a11a9d2a5aa7723626c8330e1f370fd4f8a14d8853d4c54987b20c5ca4e071706ac751b47c3e51a67ab850d34f513e67a38832368fa358e046b0d3e3142e5268dab99c196926588f25265809de5e6b)))))
(br 126
(br 84
(br 100
(k 6 11 0x1f449ab44d91e56c5426ce6292a09f53a1ed5623457a3e9b639d43dd1b3991301bc7b57d06267d4e915479174544067a90c6d8e8508da4ce62271d1ed56c5)
(br 60
(k 7 10 0x23b4546c809ae55d4115e7b8eaac4e49da6e97d25418eb544ba362b53a5584ac749f6ab0c8ca3e918c312a7b9d846d0a5f4f9230694292a5f808892b2a0a6c909a4ea13b4c8f6c50be9db545655a4dd36449d42991e3da563ac70d726aad4a888b5daa1a49f2229db5e2ab9)
(k 7 12 0x116d507b4a9aab911ec70a0c4d214e83ec548526e7508f91b55eebb13f438b91231b7bb0c354c53589330c639acea0c3ac9d430e7b114a8954e8465aac54589d2e55e3548d91b6ab0c456728cae5ee970c30ee4f3a8a0b5d1d6289d1d4d515ec589857ce511139525558e944489398ea7e4fe2f194aaac7b919274f723f1b618f746c486373723e81a558e23f39465728d)))
(br 87
(br 66
(k 7 11 0x6913a890f69909226c95408954ea5c1644a9a58e830a2ab4c526290a545da03493488ba26d7405122ec5da02554c9946ba0224cc3408ad35d018d861a26ad35d3a20c4d906ad1174d98b391068188b26e4701639e48a93732c8dc4c9b9ef15a08c71459bc4d1b80897c5cc79c89109362c6c9d11648d3641b1e42c9)
(br 74
(k 6 9 0x5c9ac6392e690835ca326510631d867911da191d1569f8a8c7818ab5da648d8378f29320d7222f535590320d8e6713a45461a5e361a4524d31d9b841a7d72cb)
(br 98
(k 5 7 0x23a8192e9ca244e5264bab48989c9ee6e12661a5e3691)
(br 138
(k 7 8 0x1966e9913263ab42c8ad648ad4c856cdcf29d26259e926b891264204ad649dc324ef539bc4c325223253a0f6619069d6589b98e9b1375d9f43eae53222f3919689cd41a6461ec93a9cdc193219bced5af7)
(br 58
(k 6 7 0x4bc6cab1064cb1c5da062edee9d1229c9371971b4b84ccdd773513a272c912e79568c9222f709b5dc4d3345)
(k 7 11 0x4e5927b898aee26991364caf46487d1ed3247c9b31cf2ad0bb89889a2ebb7ba7444d721e4bb4e8b93255a2444c972974e4244404fa9989a2ebb2acd445d11202a4c746490380c7e5e2f43cab4326065da748197699898972edee18681937222b92c861a5d038fcbc888ad2763225abb8bbdeaa1ae8e9218089ba9f5108720506558f76789a5c324b910243a66268baee6a65))))))
(br 85
(k 7 11 0xeb1147d0356b1c8fa069111724c61c7e6a31c910f29d132488f2ad8a839a0699112474f29762c8451d1f8a873455262826781864c7c6ac0d221267911240c933cb152e0ef43098c0d11a399d77130c3173034881ecd58f9139bae41ee3ec30798e83cc7d86774b9374d5760ce3987961c7c2f9494f62e1323c99e3f032468da7e132acc766e159a3c0c2a8f2c38f9dd8e95)
(br 86
(br 99
(k 6 12 0x11b45c1a47920d2e12a3c9ee7330c8347cec30e3610e4786193f4323d06f72aa30c733292e9511e554eab39e647110852749f0f28f61c7c8ea4608f3ccf62e0f29723e3f03)
(br 78
(k 5 7 0xa289f98b2c81a22990f22aa651e622b90ee3dc5ca5526277173dd971922a89a3220665c7642c9)
(k 7 12 0xbd5ca6c4693f1593bc6c5c99c872aaf732a4c61a3c26e995e9376588723cce0bd39d1424254626735e8a99cd97373c89baf4a9a2e44e6ecb7b8930733c848535399e6b2bd0a654ce646526cb8d91b197512a28d9aca8a6a46e6e9527646937349115e9e465a2245526f75ca5c1fd724788f11a9792ab93392f4dca9a8a44c955c99c26e8d21d9625eb981956a248c266431344497c644091e5cc5deebb)))
(br 92
(br 78
(k 6 8 0x1110f66193f1512e8185dcd4bb2f0bb25e6a35d4727e2b131139889332e3219432a7cbb889318abdc4d62e12f35898619462a1ef150f64fc4e621764fb2e3225f552ec3ca7e2295)
(k 7 12 0x4451f10665c5c5d8714bcbc5d92d19c79232714bc4c88bdc65a3e2651f32c96a3e913291b45c5dc4e6a8d05535906448f245522bd22225e3e8b88ca4d1f0f311978d72ee264b43cc45eed51961957623e671338f9ec8da2620e2e8fb2d2e0f31147d8e9508f1ee3e47d139a8915e84b62625a81235eebb0f749a45aa07b4ba0c88926bb2452a9b))
(k 7 11 0xca99192264890e6954bc6c989454c51244c988aa834c844a1c8ba5e7925e8aa2731a491346d21455929d24619cc98984acb48f22296932d5978bd524cb099a29ab130d22a8692665a958b88ca548ca64356232f1194a893a4c5c196866ac4dee1ee898f724d1e22f1348481cbc4be22f741a6432e2644ca0bde2a197134be3a90b2448dee8b8a990f55254d597c653abb))))))
(br 84
(br 106
(br 138
(k 6 7 0x4dc712843b9261dd8625d72791ae50d77131225c8b94b9111734918697288c314988926b93c848cdd42f7)
(br 140
(k 6 9 0x9338cf487a668723a30e1e24d5a5da544d9265d97221c7761cbc136479e49524c8a1ac8e96d2a9e4b92d85b1dc3ca7e930ee4ab0d0f39)
(br 136
(k 6 10 0x7ba6c8f2ac5b4aa8e85fa29e421c79266f7b685d471a29e4f7a488e944794ab1c476b60f31db684f9e4f7a48a14e51d4ab0c2552e2466f4e5ee58c5b22e6bd14f2b9)
(k 7 12 0x49a1e81a1d130448e691a8630e5e79a2d2443cabc0cf243d034392fa4d444a903a08f33910e899ee06d8ea1cf7a88144798ea1cf79cc34439ee44cde46d2f07755c4c9dbdc7a47c7ba1f3b15643d2e5dc0ca235d0f0c387c7c8792254577034684a9dc9721e872268db5c4350e7bb0d4329))))
(br 136
(k 7 11 0x790ea27d0b0d10e4fa3a0f27797a74ab13f4392f4fdae8b850c8dee8f12e27227e2af7479191e4358f24aa5cf6b903da3a515064225d0e7b87b4ec568f67505fb29410e6318be9f2027ba2a14f22ec569ec1ec738fc752ac722a25d2a2555a13a87142f731d0ac3)
(br 141
(k 7 11 0x3140d6971dc326325062af74991527b0142d5c979150bf357ba264752a077199d49f172899ec3bb0c25cf63aa4d5a1214a542405924924294a7490a7280901648f661b1d0aaf2420af56b0cee2b4c3132c54b8a0a6b210ad90b0d8f1f)
(k 7 13 0x3dcf63b9769d1135463a8a9230af648f31d80915284324fe274ee21ac3439132e4f6af8c8771ac7b434c70e65783bcdcaf61ced039084bbfcb923c4991581d44215178688725632154c7909933f10e478971ecc39d880a3ac72e44fb0e3e434b90f6c723e067926e30dfe27c7530c8ba027b63972af22e2e6322e61a30e2af79c9034751919301061a2e81db5451931d908958ca749aa8a47caf8cae65ead))))
(br 78
(br 101
(br 140
(k 6 10 0x45592533b92a4bd3f45cf741abc0834fd2e2e27d2e52cc97bae48b94b25e5e4d6423de2aad2ae44c4a8d589cb5218b896d4c4683ad36a7134bdeebb)
(k 7 11 0x9f121455ee8313e7925e4566e20dee0798aa429913790b255a04fd1e5313435110f24a8c37bc55727f10a1e4c98a92e455210f290a6427e4227e2ac95688526f155789728e1864fd1c4fb252a1923c92f4789c557204f9e62b494a5210498793250f378a9238b98d7735121242c914244c3ba1ea3295d92925e27c9789d45728d))
(br 106
(k 7 11 0xf94648caac1e5064652a232ad97911455eec323a8aa220ef153c92909587be4a490f7c9e407d3cc569245d137a9c66a2228ba26f911d0ef15a49137c8a2d24f9889e5364a49692f94c3c7cc4d1a27e97a4d1510697a264acb632bb)
(br 136
(k 6 11 0x15e831ee2b52ac311563873455ee3cae47b81953e61976f7a28f79085cc544bd87453c9c45595a5e87925ef95d87bc552d25e3d9e5729b1725292b19)
(k 7 11 0x4ba06b904191f03468af24e32bb05c9f313869038e89dbdc64c4c326274110e4aa26f98a8263138aa844a8831869544e2aaf8c8993248c88e9fd933b40e420bb40df31d21e4c90326d93212ca12eaf4a89590c665ead17a25d72465862b426d0aaf2f4136855797a17a8564a56422b461a324dabc4daf496a2a2bc4ccb632b97b8ad2bc1ae7b57ae427ce24daf6271b))))
(br 72
(br 106
(k 7 9 0x8bb2d5af91762349b5c9572915a2b4f31d113558cb43d132ad7622e7f0ab89d0c2ae27351ee0e641d462e9b5c89562cb4284cb568cb25a65aeca0ae4f20ad65aec2b8ce6bae62608332e72ad12665ae5ef15)
(br 101
(k 7 11 0x11d15b2115a4fc54899425c81de2b373dd5e0653fd0e7b8a3c6ca9a7737a8c555a7f0a15d852c855a226f55ca3445e525e9130991c6269745d720619962b373dd5e46d1711b3c933210f2a089544c877cc555b350ce46d2e7b8a15d9722e45cc549ca941769a9ca555e3fc9a857bfd538b9357bce47bc555b19)
(br 86
(k 7 12 0x2068f17a43d199da074318a1e57a31e3f1b15523e57c652a4748ea342bd8f195292121cf70ab1e63e57a5457954a09f246a166a23f3715f1b0af3c91b4b906c762ce4b1895a888ca0d5e40c7fa6e5cabcf21ecc37b8c740c5caf461aa2652aca1142818bb5e9e47f87b9babc3d87ba991961bde8624cc31377cc4e3715)
(k 6 9 0x2ec3f936af26a7a8f596ae4285865c8bd14a62cb45c8755794a62ce45e9722e4bd89c55320c94faf43253640464ce4649863d9272162abd0b1b))))
(br 66
(br 87
(k 7 12 0x12145532c91412861a30e367f9246486b50a043254265106c70658d95a4c91b64cd48d8405138db24ae44c9acb464ce5022b45694c1a55a83080c8636c963a6c648819c8618971ae64a84f632527210813c89364ce636c5)
(k 7 12 0x94a72f713662af4083659e4f99a9590832bce58a3dca188d07588a6c81d0cc53c993210c93384d9872125636234c97b8711868d314404ea7ca6cf33963ab417a4d9e62213596a55aa4543891b1345d962341e48f88a6d421ef430694d86326c8d909e4f910e21cf72893526cf2434879e4f946ce55abb))
(br 138
(br 60
(k 7 13 0x659195449b3ddaab9206888d25e84c89c955060eb5339cd596ad0f74c97221a1dea654dee2f66f4356840d673e50e3fa64349f2972848ba7d9627c9b14b3dd3e4dae421c7f6592e47936ad6aaec0fe99061cdcfe9565841a7c419324a91b4f9543fc812e69620c29a649ba566a7f1175ca6d5aaf)
(k 7 10 0x2f432cd57b84fb2d2ab909caa2953dd7246cf78cab45288ca54f756b1c508a12945347bce632956584dae449936c91967b935899214ac655aaf12a324ab4c8cb508ab0cb50aec1ef1154c9bc7532afa185cc446397699176096a0576f75cb55362e4af13957976cb356326d))
(br 144
(k 7 11 0xab1963d4974caec1fc5da6d3246596af063a562204ac458eab063c0cfe4dabc4d8951965ebb4c8bb13eaf6584a954a5a067f3149b08d88d1ce8b356587340c97c74819328da5e5562a5c32c5ea0665dd52a26475a2aec50e764ccc38fa065149588b1d5a79)
(k 6 9 0x2ad8e9523c26d5e26f2f5da64235195c8b9285762e48d8b98ca555ecb18a09b8e9ea81a558e4d5195c88e9437a88d55936951114653e4dae576d5)))))))))
(br 100
(br 126
(br 137
(br 98
(k 6 8 0x2074546c4997a17a978da8c4fd2681a36a909b24c24e6e8525e3626e9b40c20cce3da5d02af13224d125788926d2e26d52ab)
(br 107
(k 7 11 0x3d9069d03da753e234bd106498f69d4bae42751b3dca48795e9cd2ead03ba7526a912ea31254d53a2449d9683ba747ca44978f8791226728d26ab25a244559a8ad2764a25e3dcd4ea548a92444f8ee9d12e49ab62a1bc4093a970f7370554ea0d0aaf)
(br 143
(k 7 10 0x27427536a326e13e978d9592b3212be12ecb9bd253aad0f280935495454ea36136852a490877a4c566eaf13624c9b4e8a4c555e03d9e6027ccd5154952eb91274e89d568fa22aaf0f6974d8a922a3da74eeab)
(br 62
(k 7 11 0x8192eab2a4bb0caaf8e881abc26602bb96d142744eabe5a85136499494b8498ee975c8771269125d562ad5210a216032d13a2a42fa750b495d89f0e74113a971493e47c9552eb90b94f843d053abb658a0a747ba6f1b0d6279220b3373d8f72a7474dc55d9e82972d224855166a248aec558f68daa55f35)
(br 161
(k 7 12 0x43b2c7717a1dd3ab926ea91965c89d5e9529f123658a3a7e8706f4d907272be91bdd7aa3091a7d029b89f5c88313748e8e4b5237b9dd3abb09b903a3a74eeab0779789f475231159184199c47246774ea3655d068e25b5357c42a0c41c8dee2a4419365243da04ad3bc5420c2ba6cc6514913ba166eaf)
(k 6 10 0x9ba6d5e8104bab44750e14c4298e82af658870aa835d85db2ca0abcbd4da7411a3ca5e6a92ae451976578a917a5d89b2155f67a28f78d8bb22aaf0ad0aa8d9a88d92a5d726b))))))
(br 143
(br 81
(k 5 9 0x6956a3c5e95a478a5ab53a15ead23e722b603450f9939ae18cf927d2f1b044b1440ab5aeab)
(br 144
(k 6 10 0x11b08f62aa425e367f98e4bc658f73324e6eaf052d374d9973309d4bbcc4ea4eb2ad0a9274f624a7b2a89b23d22ab)
(k 7 10 0xee65abc31632a92be2743daa66e4cd2ead065a755a275522a44e51d4dab425e8a5262ab908abe5433b91d1ecf94daacf34b1364892e5589756862ce46295a9718e8d89b7f922855794918b1954cf446c48d3649526c7548971234db1c49919525369d569494051b246c72ba8a88ca029b9192737579031e681a2c458ba3c83ca5de69b13623656a5caf35a4d732f)))
(br 140
(k 7 11 0x2b456abc57b145495a48cab3b8ab09d56a1c5d95256bde6e8f1164e91b275261469d3165a1433a98b2105d91cbca357a6c3dd1e8d8f746c8da5c3dd269d126a3568a35586b11549bdd721471b2a699a36f757b5c22e7ba8d1a2a68ba8c9bbdd3a146106597ba755e3dd722aa9727e408b27ba744ea8d5acb)
(br 128
(k 6 10 0x1361a49347851aadae2b59631caf12157cdccb91a071d085549462152725a9ea5e90d3d374d8b92b44babc5ea8d962f4a92bc57a8daf1b)
(k 7 11 0x579645790f4331446d1751a6e2471525e3594717b3857947171464de431b6287f96791c5490c6e869b0bb2a65e2b4a9358ad4392746d1751a3c5789756840d3abb13aaf13aad438104914eaec4eabc4eab64208f272ab1717a56c6c2762e8f51b2c51820d5e5d15e6b156a38b8a92bca313a5490a2b4a93492d48c8636d7)))))
(br 84
(br 128
(k 7 9 0x4dc57bfc8f88fc8536c71219b95191a3ca294647c90c8d1e48d0310324e8b1f63cbc57a061ae551a64215f0f40c818639ae862348551c7e8b25097d163e5162615b4518e479a46b8ee4d95642f310a28a8547a7644d5e15f90a27458f88509b42abdaf1b)
(k 7 11 0x49450945274ef130ae4ec7c518488d28f8a834a3c518ad8ab5e3245490a52f307b57c6e26f72568f91509b57c66862548f4ac4aa431f8d835c7c918852bd1f4c89523699c855a9b0631ce4223a9d438851a52a8f92890c9447937192329289b90c7de6ff11510f2522a9513a57c84639ae3e22a25ca394cbc12ead4e87755c962703))
(br 138
(br 86
(k 7 10 0x4ecbcc718f2b0875195e63d0c46d1f1568dc4c35e2657cdcf250cd7079a4c7449ae53af909b32d3a50c57b2e960a9a6e4b371371f15ecb90bfc20c519c44dcc74189d499467f958a49c62614265a5ca310649abc32ea632e5e20ccb24d7226acb2aa7632f7)
(br 101
(k 7 11 0x7fa843dce68da8c7f9ee9d0819ee859491e4f9033fcf75084da32ff24e15632f74eaec232ff4887b9ff434d50a24b2140c20c89a86778cbdd3aaf0af0ea9b899ee207133dd320c6f926d2a0ae52cf69540c9394b8cbdd3ab9)
(k 7 11 0x4dabc4a90a4e83d522955588d9fe950934ebdd728f040d7640d732f41897a0c8f3f8e217257cbc8ebfd3699136478f59489491f2b1534dc4c89bdd0a10650c4c9b4e83d4ae9b125419254da755e47c4ac4c50dead755838c4ca19f249dea8312544d1f8d9134951f4e8308aa817aa6d7aa3)))
(br 78
(br 129
(k 6 8 0xad28c939255d95b2147c106a3929214955a494b946c4c898ad8e8a08b996c9c2b50e4a94b51d464a23498a4a21d7656c9e42cb)
(k 7 10 0x1461dd771324215b218fa3221c7723e5792a6c465ae0fb351e6285974524e5797656c8432d5e5689596c6626f723a96a3225493a32a3928ad2328f9aea38785e842cc493c968aa30af9aab626f925246c4ab2e3a2563249c5dd442ed96959282b63ef311e8f8ad2f4af4cc5ebcd372508756925579255db2e42ff))
(br 144
(br 86
(k 7 10 0x234c511f79c3c5e9968fbfc11e62a5e7605579a5ca38f8976591f50c4bb155f010ab23ec74a8a323e9714663a368a25d8b0318a44c51936f38788f4dc4dc4d91e9762c6cc78088fb1e0649c26e834bb148f9963151f31e3647ccb57a6dfe85)
(k 7 10 0x1fe3fd96912029f0c5899032851f202c5948c52029b8da8c4d91e6592923d46226f70673dd96ff50aec7f87b254c54c90351aac40ca12458a26d3240480cd48d98e7fa6c44cff40636c5429013fd96af))
(br 72
(k 7 10 0x4948524aa30958cb2c28d2a1548d4298a2bc1ad96b92adeb13113578d7314f54c91346d25519e70f05598aa3898b965c0c2bd96495462bc1cdea991361537aaadaea308f9eab94dbce1e494ab035c6596af7f857b2e0739)
(k 7 10 0x2be02991014c8b94697b35172405135d956952724a9325795644d72f50ab46d46c51018d9130aacb20c7ca029b1133989b8db1546494cb0f34dc3c2851a3cd37135d90f44d1b21e4053743202639968dcd48db155e31492892a6d5eff063ab4af8fc0c519255684de5a9b5d8359027f9469b57c3e7285)))))))
(br 85
(br 137
(br 96
(br 83
(k 6 11 0xf509933bf4a198a7e93f3387ec7d2d3d5221fa670ee80d0e964f0a198b377e8f90ca3cbf63e2628f9aafd8891f315ea3f4c5969cc19e2e354a0a1ef92784099d3f2728228255296867e88ecb58b03)
(br 59
(k 7 11 0x1010f59ba1e9b10352a4a26deb511214952d87811b216a8797ad041ee4292c3e8e0a51d49e39976f59bd0c47e1e2352d8084c9d47d275eb3512d9b8448f341a385697737283479887b26a65504fa48c56a02969ee3efd)
(k 7 10 0x2074126a928d527e5a3e46ac0c50912f5a0c9c48c5c24c49daa4758aa17c8af4b4244ad27c7dfa0e76b18a7b7acdc889417a9291ab41818a11f311283031f24fbd64e2847cabcf59b8475ea7cb1496cd47c98afd8ba0c4746a9ea914041b47d5783d93dea579b87cab50f2a701142444a1569aa7aa7e4e1ea969ee2e9b)))
(br 98
(k 6 8 0x3542555e2242f9ae7951c8422606498936b87915a9b23e96b5d2e2255efd0a0c749ba8301232a0b5dfaa9)
(br 93
(k 7 10 0x40c2069d419ae56849cbea1142d751c94908a0c9d3a54c4493917418950f28d232236869d2a4ee6bb542749528246973473b896c9d379888cc5c9397c4a8958b9515c952773e89344450c7b9babc0f6915c9174ccb5aefd)
(k 6 10 0x11f8091f5692d6bbf48a83dc048ba7c8ab5dfaaf25a8d903568af40c81cb5aa232af40c3e8ca4a9ab2d1aa918d5968d553c7c4c49fbe63e35515578af8ca5ad77ea447e94743c8cb5daaa9))))
(br 81
(k 7 11 0x486224354231486a2280b05eb270914b87ec74ad25a4ba830162881a0240e832745d831f2024565a8ca6a406961530191919232fd25af58b81552a0c638ce52215d3a264790f3394692ef58790107987846d327980c8449aa48ca368b8890fb198fbf58ad7)
(br 74
(br 126
(k 7 12 0x4647f95e81857c8d278092315eff49e33431064764617717a4a5a1219894c63c6c8f498d557cdc88a2e4b636d70ee91a0635d521ecf940d224752340c1e5198eaa58a29c8d8aa3c91d549dd861e44b4e64e8c33ccc43c93e55112564933cc74919269b0ad468756a8ad6194340d238e9dd8e0ef1d27cd70ea4889f3b92d6bb54a1a466b99d5f1f)
(k 7 10 0xbb4846baa48a88cc55764b4a148850aed0140d528f061ce63e7c88f95f2123ea980c6c1e62a4e9261e48ab1c8ca449d8f91f50e06ad18e3d52d4849d9387931c9d4d89b23c9d8c847cf70154c444e91f35e1e0bb8ba1f2d7c8908c550c9196c7e06d5))
(br 144
(br 60
(k 7 11 0x2370110d18b0360a363d622222f5ada9c3061e48d8e3d64e1eb274790118b0353d0c2b4a1a36c580880b15fa0ef0f21a3161f3913987b55eb370d54993949e66514d50eef5a18d58187aa3426536750ea40caaad136d563881ce47ea06ad1aa81c3c26cf646c058a2b47e98256a9c4ba3d871f1aa133012368fbf58ad7)
(br 39
(k 7 11 0x87b0462bf491a1e2227ab064e2028794181b054f43143468f68d891569aa4c496b15fa46c830c5809017ac8c294af8090d43deb4360cdc1fac52b666819862a4990aaa0a2460a368630cc70fd61a4461a0624686c1538d52b42660256b1456a02b1a86c14dc7c4c8d5488fd1417eaa58ad7)
(k 7 13 0x509ea8cc9c316021eb231eb270ef0fa1a6c4c919434f5232c34e88cb0d2218b0124e87bd582a70af30e4a2b4c111d60b16021773123c4c952c57e8808154ef4387b05eb3709d2b4c1054c94ad2ab0c80a32c5356b240c6093afd9889d14344b05ea35487a6c81936c730d231f1fa2a58ad7)))
(br 165
(k 7 11 0x22e87b0487b54fd20230462bf48bb566e0c1879dc88b1e869b09d88818e998eb15fa31445d0f62bd582a723225ad53058a0c356d5c1d99dfa18271524b90c17ca3b37202235f2c7a1845686ad18ac10ada2a2a304c33a850e3a9962bf54e3f4609aa3f06abe58f431334b8ff3e4fd4058e7b4dc7c2328abe5aa0a962c7dfad7)
(k 7 10 0x444ad15208387bd65ad50c59c8d58191f49d030aad524e81b161a23e0226d3740d2726f172870f0c59ca4e1c4c581c7deac12363163246d176b86b922569549b9d4549034889f244d75cb546b89756b163efd))))))
(br 135
(br 96
(br 65
(br 155
(k 7 11 0x15e216269dcbc15f2fb188515ed589dac2bca79a8f5215367b1133dc7ac84ee978af2ec578f55dd1cc65052f28f210f646a8e2ee5f0125a53be6d62427baee7743142978a7284f22b4a72bca14389d294a17bb0c2150d14a5cbd5364e5671ea252858693c90a2d4ef3)
(br 137
(k 7 11 0x4bd4326c4d97657cd4284c281976184bb40ece8706340d5e14257984bb1ab034385d9726ad0ca126aa8c34ef4715e496920bb6ac85257abdc3e686979e65d89d4a50d3cd464b486bd53f2710a21503a18f52150d4d87cd0c4fbce4e1f30d4a442b558aa7)
(k 7 10 0x3152513962a4f0d07cbd53a5c85ec9c7ac84f7868476729393b40e430d53d0c2750d5184f9e46289d434d57aa8e2e3144ea1b2709d434d57ca0767438850a36aa8450a1a2ee423544f936b99cbd5ee2e490a730d1aa49e1a21503a19c43da1a9b0d23d4697c9396ab154f2b)))
(br 80
(k 7 11 0x8b548799aaa9359276192751c7c1aaa95783d4f3869fd7649486b14d503ea34ce11d0d3fc9c2a4bef715a314d5a3a1d47130ad629ea484a1943242f39bc34918a4bde87257f88744c293437bc9421df2f54ea6c3a83d9869d5150a23af36a879a1c43a8d8aa7)
(br 70
(k 6 9 0x799ad3e19c94925869ab2751c7c40c3da5a775d83ce4f1f07b8fc0d471324a808f78685298b1326f012e65a077488f71348c2ba8c94a425cbce3e9b)
(k 7 11 0x2a55e1c479aa53e355471f0bb2655e2a4bb1dc6a9ad3e2b4bd4d4f531440d123eb55471314626a7aa1abd214e20af5548fd14f623f45459d47f94586a15521e71b20406956a1e1aa362a9c2658a568a1abcc520286a15fe1137c9411e73986a14c50f35398af5409729b))))
(br 84
(br 80
(k 6 9 0x8da14214c586a8c18b1b1ef258693a236a1a6dfead26e92a2610a92a9d8612910f414de1a9b116a762bcc5183d8d679a9d86d5)
(br 70
(k 6 9 0x226a713e40d4ead1138fa06d50f339972242876a91f2065cab434a8c8523ed553b0c3b8d528daebb)
(br 60
(k 7 11 0x10da1a2279a6c1dcae3da5e79c4c21d5a4c946d70a1ab511101a1a568fc6c243458fbcd4ec318651821c6953c35e625ca28f3869fe87568898d30d08fc6d465724234a3a734cb148f83ac35117983ad1426cea26c81a26973d93f15136618f69556ae41e6971de3e2ec3dabe2645521445aed5)
(k 6 9 0xf739ab435d1f35b542072f494f38991320679c7d2a7b046c9d799ab1f4a88fc6d46c310e236734c903518d747daac5))))
(br 78
(br 92
(k 6 8 0x791062351b1072f898d70bba1a0dee9914324aaf24b034450609b1eca315444f2ad079544e28c91347d1a1113cd1536f3)
(br 93
(k 7 11 0x465461647d6aa223de5e4bc7aa32d59b85195cb3a1c509eaf7276355eb37a1a0c40c5f1de5e265199287720c8c9f4464ef436a8354a18c9dde713079a191925e790a1a1be55a46479087a1be54610aa11431311d7aa1a791431979a6c3b94228d1923289be65e0f541a664a1598cbe4484f27cbd5aad7)
(k 7 9 0xa7a1c441ed4e4952f41a644187720d3e1c54ef3046e1a71538a11f3431e70d41a8c0f9a19ee223e54612f2179a6c1ea52e32af6a886a867991550c655a2b6564852911147cf53c9c45788aa8c8eb554319081bccd5908894a51951a354ec3)))
(br 72
(br 106
(k 6 9 0x872bc50a56832568fa9c3d6862b6563d4af4b62611af52b4af6baec8f8819fc81a364a235ea15ef71e62a1fc44d4e8d96ae414f1394929051bd54e99908ad0f51437acdd06af23e3cca37aa9e72c5)
(br 121
(k 6 8 0xb90a1618bd2b4b94dcdc25a4dd4319618f54658aa717a264a12f4c596c4c4a5395384dc6d7a11b90a9d863d44da55731f)
(br 86
(k 7 10 0x2e45ca2620e6e4dc9b9e4a1a1be45ca5e4d5ee15f437fc6461a5e3de863148ca85fe35caf2f51f8dc844ad1f919468183d902950ff57a568fc541cd3240b14f21027ca145cc7c5cc0d1a50c4ae2ab9079618a0a3b4357cdd0739)
(k 7 10 0x96a6c204a15794ec530c96a3627c9b5e95e20c9b35d76096a364af713641cbd72990bd4d94e6b862c4c5095ed70c540cbd958bd2349691ac58fce46b853c0d8a8ac96524ac39c7c47d2ebd2266b88d17a9780b1636a3))))
(br 66
(br 93
(k 6 10 0x2844cd0c869aa12e793dd5a50cac3c883518794a87f4c879569422851b131425048d285ee1cc50a065a1cc95857ce61a80a04f29b0e61e43c91b39408ad2661a27290a65aad7)
(k 7 10 0xa707f3e9ae1e67986a0c8688dc4cf32b93940a6c7ba4e272a1c35065151f434434f2715388d9a486a0d36a31064b4791c48d53b0c186d522661c6d4e4e55a405492272911b354f29492f13f6aa9d33211066b88da5a9905786a367953ce546c51060795e98e6a0574aa5d36354978508f27530e366ac84409aa6190614e57204d53cce58aaf))
(br 60
(br 93
(k 7 10 0x286ad0f54a932d50d52a27bc555a434d551cac438ee4565e103132af9089596d0daa2b4a11ab2d79c4c43546264952e5e6077451fe9525689a871556a6c4c8955194526e86c555a2b496a547aa65aad7)
(k 7 12 0x1fcc54caf48c9e647daab928a20e4e9a91d2065e9558a226730f6b98aab42868fab54e04cce61a8da9d8a13986a0c2729ac7d43a2a368693962a9d7aa31fe284956a8ad3552e3560618ad51ab039687f1724ac649b15a6ab167221aa32649a90da19372e6324dab45cb562aaf))
(k 7 9 0xf69553b0c0e6d74caf4142a761899236a15ea8c4c8d74a8a31ae4da6542bb0a15188318a8ca55aa4649b4cabc6a89b56942132a15d88994e99097bdd72ad1864acf75cb552e2ecad0f943495bdd36bd0814a50d5ea0c545191f2f540a1a30a854715)))))))
(br 140
(br 80
(br 93
(k 6 8 0x750ff65a22444ff79a54275ee3dc23cf31e6cb48c85ff250792764e26f2126e93b2dfe26426f23a1a5ead0d215b3748c95ef15)
(k 7 12 0x21d47150a5455fe911aa8aa7496a420c690bfc9795af78aabc092a455aff9083dde70d11d6a95a3dde6ff54b1479a5a494cb14e0cf2b41a964bbcd22092c9cf7569aa830af49dfecb24e7989524a79c85fea74e848c7c4adab4b12156bfc274ad65bde2a26f0d3dc538a78e95a242a779bfd52c3))
(br 75
(br 126
(br 98
(k 6 9 0x1dc3c8aa9911e19dfe30e36911168d88b1af1b3dcee22d1b49aa43c9ee0ee7946e3e46d26ad11f2a6d713341cdd134888f9af1b3fcce1ec3d9271b26eff5684bc798eaa5aaaf)
(br 92
(k 7 11 0xd2790f397a664cd96f7065a3cd77b8499c48d35c946ba3e6593735c48cd71f979312ecd789898c4cd732def151ae4691f1e6d79788fa7c26c778f996f323e79b5cf2d50f620c79891ab5013ccd28f9b87b3ce26244ad27c45c8cc30d626c9a4cd5d117493bbce3e1539b9e73109f9386f8bd549198679c7d9695)
(k 7 11 0x95348fb1b1e69d1aa46d2a2747f9010eef313b1d2463e9553b0c3cd235384ed2a699ba3e1e4f70ee1ef55a993f1b13e2562e7ba3e2ab5398a7596ad0d58f86aa6e30e3e952622ca3e9d65abc6b85792354def373fcc75684d9a49b9dcaf26e2bdaacb4a9132a6d7262cb0eea9cdc6b9968715e65a553abb)))
(br 84
(k 7 10 0x779dc851f11e6ba268fc447988f0d2c72e4f211ec54595e1472522690946a5222578c38fa544cb163701091abc9356862a9c8f1871f4ae362731d0af31a4649ab5aa21aa723c772431f79bfc569e615ab949889ab55e35e22f7)
(br 78
(k 6 9 0x4851110e4a8bb23ef390bfc8a9aa4bc9b2bcad438bb15aaf4abe415a6ba4c35d332d5c8931e692cb5115d889936ad15ad7578af126959e6b9126a9a2625e7779aec4bd538aab596f7)
(br 138
(k 6 9 0x15e5da548992ab915e24ca344e3623ecb3cab42e4bb6a8af4855aff176294995c95e09f3e52f5ca4c91a26af5684aabcb915e61a949782a9d4f9a9ab596f7)
(k 7 10 0x93172cb0955c98f1f23e28d971b236af0a7498c38f95eff1aa1aabb1aaaf4a98a444d55c8cb3cc928baa5596f9057a54c5248479473b4be4a2ec51954a5226c54cc05232d06947e021464c9fe91628955d8952655e13b47d1e659fec3196af5289d9dc4058b1f24689abc80a1a6ab2c2bccb47e022373b2bd1f7fa455b21)))))
(br 65
(br 87
(k 7 11 0x31c296862547ba2ea565bfc659ab2d15a63a1a6a89bb0cd51224a94acb7fc84063d0e5e31e46ad7b84a9377b90f43286d50952966ecb7fc546a97689943242d5117a5a42cb7f85d8618f64fd0e2aad22ecb7ba747f862a04a183ccdd434dbfcc756917286ff11d658bb6acdcc74a9370f78a9f49c9ae3eb5489a869ba55722469da6771554d703dd9e6e6b92f48dee1aa598baed3afd)
(br 93
(k 7 11 0x4aa643cb5450deecb1aa3552aa31967f9ee1aa691aacb0cb7fa46423fc4bd96f78a9173fc32e468bcdc45ea2c722e91a5e7f9239b98ef77eab421ca5bdcc7355fa35491a2648deefd3b87f88f7bc94256c77fb5431d173de6e899176bbf52622efd28689bde2249d1722a6a89fa3d2a4ad3f43bfc4af064aee64bc7ba1bdd969d)
(br 92
(k 7 11 0x1ef1511a328f78a94d4dd2afd0899ee99136fd96832bf4f322a455eead4989522e455eead65a441e6d77e8fd1fb153c8fd3cc2b5f2889e67ea4c27dfacb4a84f9aefd3ce26444aa9ae30a4ccb13224d1e65cb49688f246fd4bd26554aad2d2b65c55ee9d)
(k 7 12 0x2a9e58efd1467f9373fde63cc8f276ff7ea444453a1217f89fbfdeecb1969d52b0c658ff22a7e9217fcec7b835dd53f29635a86f77fb2d2212f7eb143fe428a83495413793a3d8a4a9e5fb3b12b11639373dd1131c52d437f861d0dee242ff22af79892128cf786b2d3aad))))
(br 101
(k 7 9 0xfd93a74809fe4e50d7b93aa507ba4f1b7e87e9ef1b0877ecdc21cf79c92590bfd22ad0f7498473dd3645d274f9131fa959e6f74eae45c9fe7b8d52e65a434ff3de4225b2715b3706b4f95a51c5c45d5a51bddfa3dc28c8793a6e54dee8bbf53abb)
(br 150
(k 6 9 0x14691146475fac31137e84ca466e3dc4f8736bbf53ab9080a272f226f34c8b92764a11e26c774e9375cc9463a6e957e86ba6e89bf5aabb)
(br 143
(k 6 7 0xc72e456bfc7f9462b58f2127415ab980861bcc8dab479853c6e72d57faa43fcd5548912a49d538a912323ac34aab58e3544f8ad54a5572fd)
(k 7 11 0x21d3735c61946a7176202c353c84489762ed3a137569e68dc0463bfd52770c756879b1d724dc9d5d8c724ec3538bb6bbf44098e5c8a72b5fe18ea72b4bb908359aeb928c2e4a59c8ff3de4a8f11e4fd1b1659bbdd72ad26e0f28f0daa77fb555230c79a4a6aaec7b8f744de6b94e8b91eebb08f5c854d1ef75dcdc7f9721aaa963a9d131ee1ee89c94d55cb5dfa93)))))))
(br 80
(br 155
(br 134
(k 7 12 0x15b2744c7cbdc56976132bd2bc7cab4bb7bc54275863cd7a196792755a1068eb548eb2c4cab55e1ef25136cb0991e536f35dc84a29297b8f70d54d98a314a51eed54195a4fae83d626909ee832b498a4294bcd0a2628ea527ca0c7cab64e50490a64898857bca576c10a1a3721568c560830eb32b2b490c75aa30d1324a6a89b23d8a94bdc18759428c36ac85e6a9)
(k 7 14 0x5e83bc8576f30f64852957b542d2acb5642c103daecad0cacb2831b052936975e9825dbcc2ca9b54842a6cc50f6a957b5642176cb176f30f360b56522eca18d5091499066956848b2d7a7f0cb2657648d2f569aa9b0c3569aaa98abdc628574916aa3ac18992715a5ea6e2af900c3a4aa5aa7907cd1696c18e8d5083b1c942a582f3908908f97bc94d50f93f8f74db2e2aff))
(br 150
(br 98
(k 5 7 0x129117578912154ed53dc79860c7d1394847de6a714ec14792b1471f44dab03)
(k 7 11 0x51cf7146bd30481a266baec5e8cb81828dee79af48b9ea79aecc189d4413a45d1e4ad1f44dab0360895a4a65c0c3de53135da34545137b8147257ca757a3d4f9608f71ef1145c2869d7bc4d769b0a7819291e67cc6c2372b7c92b40d96445e69d5e9034444ec4c23e4a32e0632e2a89d4c40cf53ce27295d846cd551cac3564a79c4494895a3dab031ea79c4d8327))
(br 84
(k 6 11 0x242c153c7490c0d1513a6ac444a606475157fc7c35460a3e067b9154f4f77fc94798f76ac4c21e4a23b3d23a79c854e4fe270d)
(k 7 13 0x5d982cb0a32757a27c6abcd831309d61842b2c44d3b252657643525125949fe86b2c6ac4d828d13a5785694715244659469d5e8869ff211292925064a8f7b9ff151211e7133de521eb15434a2c44f29d5d87aa74d501dc9fa2abaf749dab130d5a3a2e93c3490a4aff60a6c46c428f544cf2d5908f74848f91d53c0c21c93c8506242994a54f0d21a6ac4d82c5))))
(br 75
(br 150
(br 126
(br 92
(k 6 8 0x46c7c8954de2f2512a8dc048181eeb265354f235d2340c65b0d2b1f0aa1ed2a19525255760fb3503ccd6ce65256022a654caa9926e979edaf13)
(k 7 12 0x11b4044e91b48c7c3d89348861a551340881a47211aaa344d32c501869f8d88340b2c40cc38fb552a0b29f12a3c93f1f13f1335d3a46c47e728123ed562abc809969b9116b84dcfa991329d89aec1465399717196133216bc6e4a809179b879cdc13f59909f31b8f9371329d1e63983db5c8f9ae9f8d8f30594fb5d3b5926235c9fa289bbccd734d2626bd))
(br 98
(k 5 8 0xf502654e8f9288fca5462bdab031135391e24289a9d3208fcbd23292523c8a74cc6d4701)
(br 147
(k 7 11 0x23ecb20680a3c222f311f014aa9c3e50244e523d5aa4f89f4c865a4a495f31540c7ca4b1107d659e7134eaec35e362571144de635c89a529ba0ca74c8929e713227532268fca48f8f94d94f1b51859e26f72530309194a370165af480895928951e622203132566b92546cd789bdd3218695c551316789bd5032263cc05963e44d9aef740daab9)
(k 7 11 0xf5659e71322679c444790b011018dbe44ad962e63e2ec8dae60232cf307aa6596b989a344051e0fa995d8d70fb13226a30d789bcc25525898f78ab2d7a4acf72031b45c7b880a7d97135c9012068b89989aec3d62e89ae51a4e45c976d50a37bc5412ab98dc045e87aa034d0f72cc95962f5e7134dd445e91f7c82ecb965bd45ebce2617a32d731f03ea65762457a0f2cb5cc4e0335))))
(br 126
(k 7 11 0x13d254a312a7bcdc9c846a5572cb0f2486362e59615f1d9bc04539965c94588a0218aa90652365e3c92ab9458790f25351d4ac453a4dcb93542e5973d0b9358d54dcbd5f1f0c52f4f22f5ee2b49932c4ca055e1e6bd15a5e9e479976992a53a1513ccd4a2c44254ca13acb469353ccc57313)
(br 84
(k 7 13 0x51c0d37222d708f81890bce232b11e5688e9e5aa798518f3494a52524a2bc629aa798ece451c560688c7c9e8d70ea629aaa74de430d12f40d1ba8861916154b93c95f1f9c8c72bcc590c045443cd15e713)
(br 98
(k 5 8 0x28c798f8a322caf46c63a367980ce480a5e435036a89bc063721)
(br 77
(k 6 9 0x275010d23c8659ab291aa0b275889e53abb1ee4e8af3de7232c692728d0d6398c6753cab42b48534a5e2448527682bd11f809514e847bde2ab9)
(k 7 11 0x792649d0794c91544c950fa794eaec4853240672ad13a454f2b90d75d880ce47956844d3ef328c3fe723cab57a244569e423ef33c8f389a7572630953dd1e434808951e7219b9554e2f4b927490c3490c05961eb114345e973016b82ed3b1113a80b2c2ecbd908b39ae9f4ebce272710d405962366ac853953821a7965a6465a75760d5658cb4cc8432e0680ce55a24a7a9acf7275728d))))))
(br 84
(k 7 11 0x434479fa9588f8084dde721869ae89a4c2cf417e853c861a1462432b5da3c52d72a7176d780cec4fe2630529183397f89f916b97e8ad30c4dc873b91ec180c7c868bb31ca89e69ca9e5617263ce453972638b980bf63f03)
(br 92
(k 7 10 0xd503c8ad19d2b398f8cb0cba8c4d76fd0cb25f1f8087aa9e067b87b9ea993565a4049c898b569697c7d137ea44979ee23e7abcc2b8ce2eceecb24afd89a744349bc0452c0e7a1964e63f019788bc95ee1063ba4c659223ba6c1ce3e26a92aed2765a7e26c1)
(br 93
(k 7 11 0x1eb131830d15b011015190156ce420665a8d821ea86c84f707765c4d3b290948f56aa1aa31ea40e6250e1a9d418693d5034783de2680cb43ca5a7bbd536405ae27c6f202819fe1ea42c861a8725e20286c9d3745e422a3278995d9699)
(br 96
(k 6 10 0x3fc65c0c49cd624eb3b2d0f013dc65c4c40c93c04d67b89f899a486a0226a62c0672ad09b23c9380a263f494c063e21c8f24b1f818890ae25261439351964f0125223f29528fd92c0d96a3)
(k 7 10 0x1e640e72792429ca1446d0a6a9134853246cd551a4411f81b5443642cb94865c0c19cd651c067213a42a72ff147012722449d65c0cfd53b0c31dfa21a6ab2e423f440ccb90a453223e3fd4ec320219dfe6ab2c32cc580a8c8f9fa81b1e72ad)))))))))))))
(br 107
(br 121
(br 100
(br 126
(br 143
(k 7 10 0x78ab4548f113b2156a6c13b21464f15695f25d72a30234ca919b83e91a6f25e3628c7ba3646a5d72235e246ca3236976aacc90878a2e2624b2112578c4c3a98b4d10e51a27353d8569524e8aa3e92321858a34f5131524e9423e8a148c85aaab)
(br 137
(k 6 11 0x123171aa8b2cc5492d17d462f40d5938d578a74911f85eacaa092d6aa74913997d573f10a355524b896a0c5ca5d472f)
(k 7 12 0x1532113747a9e2cc569525cb1e5f2525a5e9724b45987f0f13fd3d473b928852f6031b0bd4d8871fd6610a2e5ab495192f1572d0ad519522b4ab699734992c5c08f27ab4b324e8baac55952d5909174389dc6c24d1e3fc9c31485a4a5a4b5ab17518ad26eb32e5ee3551b31c3dd2e2158e11e8d9a546ad1028d885638571ac936aacc599460d69d28cd549ae65f19)))
(br 128
(k 7 11 0x9731c62aac11ea331d6259a141b4bd0d342cf29555885598951468558c84255a634e3e4b54528a855897226d7a9d0d34a8629f65a2832728269cfd261354ad64a09f63e26aa35c851a3446d1a8559bc462863cbcea28cb39d8479a5454991946cf112fb6c848dd150a26a92aca69c845062697963458f91f23729495eaa9)
(br 133
(k 7 11 0x4947a8f703b93e5ed549431e5e2c44991ef79bd7632a91660f5979eeb30f54aaad2210a49bdc4983791ed34ac955339047b1d621e49523c4f5231f5589925e7b98e55a45672d0b14e91f5488f126b124a49aa58e2a45484c9bd0ac7152d5598329314f522d524e8f1274e86f0c29399cad93d222447d2546a92a7754c7d5721)
(k 7 10 0x11f1354890a47d52b316535632928f52a3290c77b925354f7a8c655224ab3232ab16224ac759a143163231cab92aa67218eb1092a158e6aacc3898a255254e92525493b5522ab968b32268faac978ab9f8ad2e4a9a48a92cc93a96a39da3f25095122d538889628912268d59cb5e307))))
(br 120
(br 92
(k 7 11 0x2a5192944ba329f27e44d3efd14646451c050d52cec52d2f9291713b2f13e979963213b2f808979bc25f257ea7e26093c4d4b4f85397c9452d3e97c660e1d4a523c91a66aba7c1e5134682964692c4d533f86a4c4ed35518a33364a464469533f09d51cd6024d456a3454c4c2766a52a8e1a12ea322e9a8a2a8c51b34ca4aa4c1ecee4962e254cd9aaac4ba2e4bc9528ccd9aa7dfb1f)
(br 89
(br 143
(k 7 10 0x1167128c92b344ca4229672146999a93d243378c9132832154c34132529a49f908a514545aa62651811a8952d0d9b011564c91333466aac1962651a663a44ccd4693f27f1d13a66cd53e12e4f53b52542a3242aca748eaa5aafd)
(k 7 11 0x3569e2667e3353f4fc6c9b846a9c91968cd9589f13e8728ccd92c5c5289f42c048d89fc5d261fd4f4fc52c6e770d0d54992b4c521428a52648d9682b52642cdd4913749a92354a596d7cfe4b53e1328d112a49fc3551221532fd0ee24cfea99fc4c4f8a99f845e5a9f5181a4fe4fc959a4a44fa7f251294653e069529ab5f3fcb62707))
(br 98
(k 7 10 0x8f21d8e519271909b1a6a35284367e434f2c71451a4f2a323e4fc6986b4d26a911b44c28e329cc5daa256fd4351345d2621c86cf48b9aaa322e4dd17138fa9c8b88940466c1d139691723c83a1a89cfd2645c0f72966c1d42095ac9e444e826aaa48b82fd1d1656ceea307946b363eab)
(k 6 8 0x80a0f2d05292b0141e4e930a4c9497c660e4346993f1942ab424e4a276d52163224e97a4e0209db54f31914a24e772583893276870939dc861aa9))))
(br 105
(br 94
(br 79
(k 7 10 0xa4cac56c9413295989213364b1b24246e620ba4cb35ea10b1b09d98a65490cd8dce64b0b0cd2764e33466a763e5649912a428852259b398dc043dd0a484fd2929891f7aa4b453c885085a28ab929e49966c441e68a106929e6423d5250f2911ee58a16730d)
(k 7 10 0x25e66c6d01092a64e67e90a1629966c449cc344863e9789099b1f8094123e7b11fa2ac62257c2b64210b4558c7e1a9704092acd2467217c4f1228591f7ea54b1449211214e63efd11f4fe429cc3425e3e929ea7e92566c44f2ab))
(br 98
(br 126
(k 5 9 0xeec724c8da3e8ba3a8591f10263c5d26a72368b80e4454f67279272a30a13c90b4cb363eab)
(k 7 10 0x11e8f91f42a9cab11f1e42c63e8553957391374be3214f47a3f2523e47c6672a924a7a899504264953b917398fb3423e930a329d62859c8a32aca591f51a4cb154c344884ccb459d1b394288f47c31e4e3351e8fa4d52216498a37aa3ea92725252d4a8f55488b2549ca363ecd558248c796a14a923613938a8c9b8fb356301))
(br 99
(k 7 11 0xf54e9e4528f54ec848e92d27e1645dfa9521a1dc45e923de32857e84f9e4f709f3cc8622ad029632934e820c4fa9e2217e0286ce488a032d42ac41ee9ba5e8f1ea9f9284950a9f11e49cbe320e24292547a4c378a547cec4393f90bd61a162851213a90a4aa4c90bd602294f74fc514e21cd4e5688d215069f0a5909257ba3e22a9)
(k 5 7 0x9f28a296565163f1108fce42263f453291f25c8f841d052d8da7d0b01))))
(br 85
(br 102
(br 143
(k 7 10 0x11a5988d3167f011224c91746850cfc8b2ce3afd2730b0a91e4439533f88821ce25498b3f80c8c2347127294b160e2f4b1316022449c9e49985cb40ceb90f27126c3aaa43c87754b16021e446ae43aaa6222e4489535d4861741)
(k 7 11 0x45c446462655396845c4e82571112b8459671349c7498863bd4639174193a42244629e49996c2c8392d5062224ef54951185d3c3f57a12554d06224d527272c511a24d8b0123a5097a17a79a0bf491923939fb112fcfc24d2d079628b17ac6e021268d24a3ad041493c953237aac6222c60e8f09287999c9e22898b92364c513494f593976164044d92554c464626d3309cc5cf24cc2e5a9f))
(br 84
(k 7 13 0x4445092a475354654144462a86265047ab1e4224ad52569e6f1268890b24c8ea849bbd58a8f0873a9ea1d43ac45729f10d5067e13d418991950642588a2a6e1d4d5a0c4ca0a8d72116378ef5710e45a468c93c21a8da8cee24a86a0289a1e7e44ca345d058b1f)
(br 78
(k 6 7 0x47e326114227e5a8fc4c12f1f8cac425c4a96327969292350b0de4fc9deac72424c42fa47212b32d4a92142c2464a4968242c9f98bf4f2bd)
(k 7 12 0x28c12b113d45542d8e11e16b5ccbf274e63ec50d55880e3274fc2d2a4451a53d3f62b1e5a790998f9110f31f5c84f9e57a47c28489cb67e4663ec55183ca64952233f0ad256229f63bf4509392828cc863e7a843a9489a665a04fc2e5a90bd58e3f45192a1e43ca55197ec7d7228438a167e9e423f0b9083cc9dfb4124a4e4388be894acb57a91))))
(br 80
(k 7 10 0x1214444b61688bd4668a97e8d53f4a9539071196abf546c511190889cddfa12d3f53f1b4889b89ba66369b6690b26d3abd0a990a16215492a499152d57e8fd4a4859fb1b2741fe0e8588525dfad5968215ee7ecdc8107e3793f1b0a92e9257b9629d1214e95225ca97eb5632b3)
(br 140
(br 75
(k 7 10 0x3f48887949aa412683b55524e90d4e50a41e5ab108558a0e2152d25b0726ef7af88da56f74f91b31c4fa741ddfad525a27602355fa9313aa489d96bde5e1fb372430d1331b1ee215629d242839392a49d7eb563eb308d0aa9f08fc6d4647c937ba94d55489793e9347d3a3dc49cbc2932f49c941272f47cd647c933cb55fab9)
(br 70
(k 7 12 0x9310af79ca9c42a5aa313a54838a4c97849ab62642deea91fa8fa753eb910d46cd542849a2d1b23e42bdc928a0902f746d0afd13913727a64cb2d488930fd4985f1bc2da7c7f96d2c0dea54c65a854e87ba364e9aa7f06a9beaf2f172574b13de6f1f54acc2c52614a930f759962859c93b0d63ca4d11222f754829d324e93d3dd2f42acc17d0ab1968b90b949c9485355fac7)
(k 7 12 0x1544993e8513e1ad26d50c77e93b24d22264d5428538a79da64a508f31cf29354b1429c8f5489d152c512696b544b6768563ac4528d518eb11aa9942824e5ea548813e71499849da5a854e826ef72c4a5354ff5f0a57bd3c63a3613dab2f54acc355fa24d3a0ea529aa932921d4a588a7d52b9)))
(br 75
(k 7 10 0x8f93f0111f111528695f88b1c8f91f8091f868528f73353ea988ae486846e2280a7e4e4450d4daf44453663907a891113e63b364e1329d354898c71329d3560f5109f4e9134ccd44f889cbc8d9ab1f4cbf5661fa4cc4c5893e7322213327808429329f7ec6c83a021332f0aa9f7ea757b2d)
(k 6 9 0x11f114047aa8c6688dc050d51b1424d522268fa22a92268fa7447e0216e22cd4fae4589522145cb34126cd92aa622c7))))))))
(br 85
(br 126
(br 143
(br 102
(k 7 11 0x2b2792e50b23462a2a9a91531672f91265c845d5d8a99226638f95989ca062e3e5132ce166714245d723a8f98a83ea3a9962c64338934c8915988bc941c51a3ecd433932955c98af104099d2a48a32142c53c91d42d32d3)
(br 81
(k 7 11 0x45255e209e57bc68e8b9ec4595a4952a9f25a0c29578be48cb54495155093549493a968ac74196034528a553b8284f6439943b9267113a812724f9e55a1e4a10f245cda892b6224795ca26776ab24264891924ca8a7b0a19f8eed5099699494e5931da388ea3265089579ecb2a3ad39d89c9947b13244b4e2ec5)
(br 137
(k 7 11 0x1224ebe44e9224ba648daa42bc913d84f8f75913e3dd24f27caf44495d3c5163c55e2651d3e52e54b14988469153dd1d0b45898a449aa2a8b2bdf225e5a4552524b1778ae44750b45a2e122b31f28ea2c5493a489170b09e9f8531ed1747b28991253ba74284871ee42910f6859498ea2cba2749a8d59ea44af11d78a2a8b25d12122bd1254f4f24bab44895ed50f63b95a3ea753ec9)
(br 144
(k 7 11 0x28e8da7c31e962cc3e923436489c891a599d1b69c2c6489d5986529c91298b38d89d2544e9f491a1b5413b6388b649f4495929113a4889d3ba2359a18acaf440525a3a76c911250b14629933d13a224992795d5652a77445a67b)
(k 7 11 0x42d332867307c994a763a2e9308d1ee761847785a2ed31aa50c3ab4d5a354ad648ad154699f58a494d55ccf41225490b4598f6349854b14aca7ac9999591aac5324568ad2a49d29b1e8617a9711a236b21d67a912a566870678b9171f2474b9548d557d0cc645c5657a2a5722931d5658f4339863c2d071316397267499172630b079a4a731d4f444898a730b0f71d3c8308f30b0f31d6287b5ed65a695)))))
(br 87
(k 7 12 0xa38af1b42c23d5317092a7b378591d8393721683132d38d869c9478c1e2e95024e77159b8833c53724b478d8969a699202929ee160aa8f46e2f2102e47978c968e475193c449cec6498b478380865d9da6af14e62ea3064972d5489024e85c9525d3e92a282a3c549544850444bc6625064b4710b45a2e2a4bba9cdcde132bb0fa32a5ab91024892e548a344b266b13)
(br 79
(k 7 11 0x15351c5c2a49d34e2f3320e899171470724a6a8ab1364d1c3253a69c2c5183c8c22e8aac94e891234649669d21642d72952dcb424592a11194b57225b43233170fba3c6c56a5a69c2d8f110f21e53a236fb4948aa4a504c99ac4c9cc1d2228641d1c079a4d068f130b992a62506270b22717217073d844d31699e55abd)
(br 71
(k 7 15 0x137126998629225dc847ca3a6aa8c9fb353512a669be76203110794994626d9b19a9c9c508c59d87918aa344c6c1dca124d2a13b9fa4ca1518a166c1c314c918b1b549a64dc988ab2d5dc2c2231b548935d88cccc93668bb176a117256a4d4717)
(br 159
(br 39
(k 6 9 0xfb1131b0fb88892ccc92b4e36354a58d547592a14443daf6274718a5e91b548a11f689af5221dca112a48af59a1352b9dc62a854717)
(k 7 10 0x41d1b20e8d9014c6235351c499075ec5c838912a4a38b854992a144636324cd2a627611468c92528e2e51c0e6c549a8e260a192b24668a151b14bd054b16828ea4e0f4b1526994644c44d93072cb1749883a26c92e65a1924899b075ecd445d4e1a73b51cee264a93347da5622c7))
(k 7 9 0x11526219b1d4b66f0b2e60a6cda9c9c33c5c444bd4b68647445c9c44cb44de3a990f24e931458bb96b56ae4444e9224aa4c216c5669175da84cf132864c5262cd0e4b52a2f59a17b411425ecc45ecd44bcb62707))))))
(br 131
(br 102
(br 71
(k 5 7 0x998a32b9dc4ccaf112863d4a151a66c52661e5420f3337aac423aa33b8772867e4ce2ebb)
(k 7 11 0x464a3a2699cb457d1a54a331116262a84bd26a9387922e7242e5a1eab12265742d322cc8d9e28cd4c50c2e9e6f1164fd0e22cde234ee2c6664e4b93c42448d1fc65661626f12d859dc3ba2f334c81c63a46b148bac5471f26a4e4f250e5a4d5291431d9f935598770573ba8c4bace762a42549d244de432227a97a57a9c3c28689cb6161d43a9534d27431e5b0b3d5322327d23296ae5469f))
(br 137
(k 7 13 0x46491122099629aa795da2f2d18af11254754288aa4445528a89d988bd9a85097a91111a99e49d1aa85a2e4e2cc6aa4497969bc4b448af4ae25b3f5dc3c0831924e9fb253a2a5428889125c4892eb94cc5c93b0b96893cb49d1278a90b96a2c975ea7c8a85d9e3178c84a912f16289f126458ee5d265520ba9285d9a9ab1504c9135dab94b8bcb616af)
(br 88
(k 7 12 0x28a6528242d27a491af518e23d764bb5438a02c50954b8a151838a329728cda24c47aeca33c9191aa47c2d5f150f586949049ab4d593b263a49e8a24f0b234ac8f5a49c65a262c90e21ab0b64d262a20c7108357926d5132389ab2d0af4eeda2bd3b98c56329d1aa8c911a284ac441e58a4aa4c1f51eaf9c8a295424ce2c5093444e2d5a081c53a9303ec9d33a4bd447abe2aa9)
(br 81
(k 7 12 0x2f8a94553f1f26a4d68e4b5352b8a1a33150e2f12a63e772bc4fc1e4e254cee82464a93c6a69326a26b3b8c95252c1524ecd4ef3b8793f26a234a99fced1747aec15dea0ae919683b95c938a85747c937888f9e51b3c55a22b194e87aa3e5754b24afa8e8b91943c478a13d61e51e3f1d2364994222ca39de3f41548499428f43c3d838a2c3c9de828bc7c44a8251c893dabde2c5)
(br 74
(k 7 12 0x27c969e28f0fb9c8af789353ee661dc64915475528f27c96abe86631523c43caa51e314a957a4c9c86149c4caee5a1926342e2a18c8d7889923d5283153878bd6493a11a6aa228ebeca9c3d521e42ecaf85a0c62a17339691f23f350f62bd23292672d78d644f827e17433988ac5d2613e57c2c4caa5074b)
(k 7 10 0x21ef50de4fa174315e1cd3f330e2266d55486aabe168315e22ea99c4a9b54de931662b48d5d88c86a9c59261235222f4c94e89f21f51077a0cfc62966494a4c55924fcb31de82d5548569665dbc44688d465e224ab396a448591a9d27e4594a08b4fe3f4162892887514fd1e23f454cd0f28f3f6aaa6b287))))))
(br 106
(br 133
(br 84
(k 7 12 0x10f2444851f43cde1bd5e484484f30f47c7e15e50c852243caf8ad0c4384a91339173153785f21c879dc9c9bc3c8eeaf1588711943ea22be72791fd5c2af193c836c655e232a89e4af1f8afae87aaa279484b12aa3c22c8d9c9114a87a95e835891f246431b)
(br 78
(k 6 11 0x5fd43988bfa873146493bd65a0a18cac450c869e6f1133b927639664643bb26431f0872c6324b4a1c6459c7e430f1363e976236838b89563850d928322a96c4ceeaf)
(k 7 11 0x156927cc7c526462c672af2bea3aec4c8b132499578a1d2c479324ace42555e2649524e3ec711e569324aaecf3210f22c51e2c58e1e42e4fa45cf2b157c5424ec94aa2615f4b2ec8717657a55f221d3126257c4e2a4b42e4de57d2c8723e0aec97a8b9184bb57a56724b44cabcc712a0ba3aa84930832e8eaaf928af898938fb264291)))
(br 125
(k 7 13 0x4650f12222f3f43d5209328632f105dc3e3a474558ca22a94b4f33d1ea2ee5a2ee1e11b63aa622950f524e6a548938c89fc8c47c5ca1c3d7627e935c84351954cfc509ea96c3d8aa305f6298e464934b90f5d92d13f49c653a24e9fc64f5036a1e73115489d9c4a111e938aac48a9e224d224e93f44462a8493548a927e93095274a99f9dd7713)
(br 124
(k 7 10 0x912744b6862ce770f1224ec5c4b67a48d1f18e628992b577170f55dc3e96790912762e47cad87a544464e324c52ee2e22b0d0bb4197319879274642462ab93163ea324e274792bc5095f5f8a93f24ca118b1f09562abde313)
(k 7 11 0x1771944c62a841e4954644c92b135dabca194689935919232bc970eea3628a9275671f0629e6422372127290cdd522467909557aa6221391464bc858a1433898b215d9e448d539c8ad8af3964a443c81de867190a745767a0aa46cdaa325412a47aeea6799c83caec9190aa61ef5))))
(br 136
(br 102
(br 71
(k 6 9 0x12a3ac04fb0f54c92a1564e8c85946aec49e0215224e2efb8a91b2a4999419394550d314f44553349cab49919e5eab1)
(k 7 12 0x7a8b9095969e61669d1c9187946e868c923464283154e53e7985d3c8c9a73f232137538590b29c284958594e7912abba19a70f24689a3e8c84d91a7529437a55f60ce8da5a89a3e9523ea523296a1f2585819e8a8d0aa7914f9194387aedea991263e63e11b615d87dc5454bd562a3))
(k 7 10 0xb91625c97a5517a6507b42d8e9509b7d9a62ee162ec9b0ad928bb4ac2c5d8bb31e4e4d8bd69bd4f32118e0bd3cbd4fb9084dbec98c2c8fb4d6223e7ac9cd351c54879f6699192ee262167db1d2a3d4955889511a4aaec7a91a4aac51e11747a1e9faed46a9))
(br 86
(br 120
(k 7 11 0x49c17649d2ca392c5c2464fc967f1312631542fb09d34e7e4789298a47cfd270d0ae4ed763144764abb50c3c9ca3a1663149d3bd0e762e4c591892b1c237593cb1451ae61a44ca349c4aa4e1e4a362ce45191d898a38ad0df31f)
(k 7 11 0x314a12f423d8a8d845c7c9f23e4a13da19a71f6388f5dc2c43d7a16687254468f24a946f98f8bd21e464998fc2e4291090c2d3e24b492324864aa1878c92324c9927749cf98fa7449890ced398793e11b3c93a9f1768f0bd5264b0f8589544ca3077878a32c4958fa4a9d176508915e9438f9e5f315))
(br 81
(br 146
(k 7 11 0xaf27e15e4e8d8b9969274994718b1b57c048992d26a8f27e4e34cc5176a124c62abe2ef91923264e8bbd42b976508c5578c90f24c87954aedeb0f0405a67724e1c4d37895295649350ae49c9ca95c90d11a498ee24266d1d2a3354147553013e58b1f)
(br 141
(k 7 10 0x4d47d8994b602c508ba8ec57da848c9a6242611623cce43c912f162abc2941c682c5868cd19b4529478a7290866b4e5a9da54458ee2bc77a3b16031f062a3e3a5893e43c4fc5eb627d1710164d3c649526689a932c5326730f2ba3ef5)
(k 7 11 0x162938cbec3167f0118a58a0223c34c79478ef3b3d61b2708f2be1a28ec52ec4698a47a4caf7dc5c0aac54d4ae12d80a557612d474368f321adb155e2be54d232bb242184cb347907969aa4aec51225482ad4cf254e5abb7ac3c578af628c90e2c57a8a0bc478d6cb9868afb24435173892aafb15f21190f14acd4c654ae4ae87e33479a388b13277162469321dcf347a28b10e34154b16031f)))
(br 141
(br 76
(k 7 12 0x18b0f85c8443e16cd14f80a1e21ecd85cb444e1a2a52d3c4aeb4c315a67724258cee022c4152c718e3cb4cef212420e63c9dda6cd85c7c1210f31985b159aa11f634e0213c34e4aa9858a93c50b4a9538989d25562af0a95882a5630f21e4b87954b164226e91a5a25b1f9cc2c48d629cc3d9af5)
(k 6 11 0x10142c7ab2486a16c50a95794215e7aa24a114279202106af286167aaa58b210a985885abe0215f0b5c82730b489a64e52345552f564a5445c9518a79578f554ac429e4f8ef01969422a454ac5eacd))
(br 71
(k 6 9 0x48d1722e3d6470f0c59ca5b0b0c5548a95da1c8aa2e54c4bc8e1e102af0bbb3cb47aaa42459224d731585a5487a2e2bd3185c849da46284a9bd61ecd)
(k 7 12 0x2ecc515e8f98b0d13e51e468fc04236470f292578c59c89f96c2c2ee162ecd315e8fc050f788a1c2d529502867ba3c7e02878274d38f95f4b4648fcb50f85c842bc8fc852d8585f1429f43c5c92aaf2871f78c4c3d61e284f527c90a730f1179c8699de431f11f62aa616cd)))))))))
(br 79
(br 94
(br 105
(br 141
(k 6 10 0x79122c919a20cf20f359226c97e9ec494f23f4cdac9254067240485a032564a142730b3c8c9254256b2797eab44a5114b5217d92f4453924b2185889cb44ec86021e49095485255fa3d59a99)
(k 7 11 0xcd12344df23ed313c8f786a14214cd88889a22cd948830f989a021646585c953a990919e62a1e622445f610b3915b496727986ab41e4cd8b82ca142a8ca9924a989e62624a8f92f98c2c9aa422963f92c5c05b30a8a851f89898497978773ec613dc4c1e68a98c553afd))
(br 100
(k 7 9 0x42c0f2b98aab41c522455730714349d0b3c8899ec7aa65223dc8abec4864b0b4050b1b041a145987939a5c92a46360972aa6425e72791394d4aa915cbf4418fb40492c2d3249c3dc2d158394924301266a1c94154f71307b89a244bd133dae444d212aa0dfa9d)
(k 7 11 0x2164cb344d4f611b2ac0532031cccb344d33358382ce0e4be269d1133dae4899062cc8342889d4c156ab2f4cc6dfa970792659a2b4106554c91b4355b274bc8c5695e46c90ab4713c90d135319371b4284cc6c2e62b074882e52938c6c38c1d3a22679090a5c854c86320c2552273acc6c448831e6920aa834ca7445d1525f11aa83da565a46c89cc51132931455113cae5fafb)))
(br 92
(br 120
(br 139
(k 7 12 0x4bc59b34a901fea2b09618a9f441a949596a8c44c95968832cc899ed3a44d521ed9a26a9d1e41fe0e255fb2d47d4677091c95462755a4b44a8f3718384e8f245194639466b13aad7ea4c4c95a22a4a8fb329fc4d5f641bf546af)
(k 7 13 0x2747d09d1e52657914518e246d0728f133f91525f1b25b137e994276261a546a520e44c8fa5b0746c8da26afa3857a3f2546e461474be5a4995e7d12357ab422e5e51a969a4bd1f23ead12f8f8a30de5263f2f89bf48f8a344e5b07af98c24e5e15f2315f1b13a579f72f5691f22697a4c496264665eaf839d44be364be0e89a4628c953b9131472f233238f851c7d1b4bca39254665f1348d5e99))
(br 100
(k 7 10 0x494953544960e8590728c3d90751a544960ed596a442b5074995e4068a26441e2e959691723f0129645e5b0742e4a9d11e1fc48e3e635192923c949258ba8d3a1fc7918c57c5d5a47c910f27babc18d173cab5ab15039a74ca2bc4895e656a88f9f696d1c96c2c57a5a28e3f5f3189c9134babc5195e6506b8cb553224c911269d25e8aabc39a2a938a5d251f5683cc7caf6aa8e2efd)
(br 125
(k 7 13 0x24622a798bce4ad22b0710d0f319549273de2ad506ac665e2762efd1070f2a312afd0953c883a5e1f99522d5a690713aa311316d22d59493228c7ea4e2f2d1394562e2b4750ca3aa75158c9521332f0a39cc5dfaaf0d531a2e8a8a34e46a92a490c73186ace5158b9e5fa4ac458d5454f24e5157bd7c529aa3551b2908d1e68a8ac5c7ba5e4be8a8a9d55311)
(br 140
(k 7 13 0x39926fd1177e859c7d3291073479fa4ca741e5261d55a22efd6aaa49aa2222f254984953539c2d32cd1073f53a275073f4d51526688ac1c8bbf53a77a48cd27445d3a3d9464c99442ce28ba94d5968fd14a3a8fd6aaa44cb36222744553aa322a7e952d557a0c0e25f19a4acf265499238f88a926ad28dee0a354a948a9faad12f3c9fad5318f71ec5289166a8cd59486abf4124ca2aa742ab353297)
(k 7 11 0x4bcd54442272788bdc5189d4cc044c8b31c4c69a849c9d359783f8f2630a344e52319c466a643cb56bf071aa25488b54c62748d946445257b8a4cbe265535532fd21a8aa5a2bc9d4b63e80913435010c666c464e1aa51c5447e2b11405520f76aa441e4f78890d4455a6aaa47b8734ca741ce224cb351b23)))))
(br 89
(br 120
(k 7 9 0x24b0d40449546d30d34c9aa265fa07769d1d471315e7ea02264215a701a3c6c6a94a569424b489d7d1a28c4950acd9a898a4a94c4c42b36a707096c4ccd7ea3625a4b53a57c4c494fecd8389d47c8ca0e7ecb432906af07f968fd1fd0a435134955e0c6fd8fb4d4717)
(br 105
(k 7 13 0x25a8fa749c91f45c97a068a2c61a08cd4e5e8125e7ba75fa1014659b53092c659b0b25a2c67215766a5f0b8c9934d19b178da1446d2e4a489c6d2222e89d144b51997c6d0a216f71ef251631b08537cbd3a990b10bf39429194e846672852329d7b827532f77eab48f929898858d83d48580c6ea628af909d8abdc8d93afd9792d4e44ec5488b344e525a3939494fe8523e8d8854ebf62ea3)
(br 100
(k 6 9 0x102ad23646daa2b44cb555e2b44cb5546fd0928e307948998da447e84bdef1544d17a288bbe48bbf47ea2b076a880d1d0b2a74d26485c5e3685)
(k 7 11 0x2663685354888cd839aa26483b56a246cd50994e99b079a850b546a889bdea6997ea5c46cd542885669072648394717030abd4642828d0afd05957c55ab2f4e8429464ca447e93244c89d2daa5190a9d2362151f51b351a12f0ff136aa1441d0ba6a44a6b354216f8dbdc3ddfa66c1c266524544288515532fd10b018d83e8aafd0fa3bab41659a8510a2aa653a0558a85596c1c4e84915532fd6acbd2f19))))
(br 99
(br 86
(k 7 11 0x7e92e2bf0b41cfd6487947caf789f6631fa4b992789330f2957d9cc4285b18cf21ee85b24465ee859e4f13d8215e33f0f18f921889e48aa22f739c8c466160798bbf41e64a8cc2e9228e8bbf44e52f25f253c92b0b3ed5e4bc8bc342167290c2c7b83ad24a722f253c9172652afd8f8a94543cc842651712fa29d4f2fd1523c8792a4ea0f345153254cbde22d3)
(br 87
(k 6 11 0x2c4a51fa9d12a64891936c93191b2249b255a60d34663683ac478a46752364660f1741a1445d3a1064ac1de23f49b1078ba0d92d51364047b2249b255a699)
(br 88
(k 7 9 0x44496a22653547c8cd3e6468ba1480a0e354858c9112364cc064697079214c6255071523de2a96b54e62751120e6abd48d8f7919234ca2e8541bec7a883429152a49d0c68ba160e20c7abec5462f076ab248c9f65360222e45d4e45d06858887ca1441c4532d3)
(k 7 11 0x633c442b2411e8d3267e26492a14d51f691a3d073c8889e447a347ab25ee731013ed073c9237b8853ec668cd7bc8e22214fb7aa0c24a79192f7428833c44953ac907992c8d1e445072332f48daa9307e439ee26c8397828e83889259c9e636294809ee85a14f546c7b90e1ee5f4951a52c451e4652547c428833ac4532d3))))
(br 100
(br 86
(br 139
(k 6 9 0xd30a324cbe35626af0797e8f13560e24d5e42cfd41c408c2934e88a9e2f9085af893a5bf54622697878a148151bf5a749093578654553a3e4fd51851bf451bc5a71f)
(k 7 11 0x38bde8b150f169c4c549e30711954885c6cd58a87928d137e892869a162b4722723788fb2a678c1e9a0fd69a3c83b547da3e146fd8991f83bc6be631f63dc51bf63e24af183854b547e9529d10a3f63ef1899453c646871524e9a65089d0657eb4e3e194d52172513a7e9523f4d378c4d5e99))
(br 88
(k 6 9 0x8ba3c9d2a64b5154ec1c4a91525aa2c0491bd50a2745ad066987dd1c80c8cc685a6896c1c57bec42bd62f1b0a922698c55ee2a449943157d8a910a4ecb424e5e8bc560ed5)
(k 7 11 0x226912a4f13f4918f6319358990144da6992520ab1334d320c27899440507a5841b4de3250fd1a7258bc55469d1faa28831173b906a34e92f28d151a624b471332f7ec4c978d33f547170a344dfa54c1de248c3ca26d328c2769a8ba0e3685020e5e51c5df21471728651c7dfa24c1532997854cbe2e838391910657e2a2449978bf441aa626d5)))
(k 7 10 0x41d112227ac6c53517266372d0859e4f72172d8887383842c2c9b1ea998da848393a214444f65190b4d09720d0a998dc641f4834054608fa2e73429013e47b28ccb45888536328510a9914d42c0636d3))))))
(br 73
(br 151
(br 87
(br 105
(k 6 10 0x31c31e2218539454853c62ef90956391913a4949563c7d373c62efd26e8b8952648f12a929ad8f0b2a69498a888315223cce461214a93c62efb)
(br 120
(k 7 10 0x83ae42b5721f4a52b43aa2ab931c648b9f680a6c5689980852cba914560ea91f63ee2610a648f2a380863a2f4b079a9a5cfb83b144551657d8e1bca9a5e0e465f6056996a73709162bee2e08f530596493762a2c32a82488955c98ca6a8a4b66ea4c5e26fd)
(br 100
(k 7 14 0xad22a9db54275aa2755a354c75ed2358d531ab5f2a6639ab3b42c6421626123151068535841a16ba2cd2e166a9af4a30fa3aab44893a3ab544dd5a4897a8523bf46a8799c8c22168b9e50a1aa495f24ddfb6915a618aa6c354f21e4977e8a3226d5488465179ca04d542b1410635b1d0a1b435a151e20f5d22a899adaa1d55aa9)
(k 7 9 0x18a455528f10763a144e972fd1fa485073f4ca3f68214a54accc70f259ae62ad51aa5c95241d8a09959a74d522289ae5fa18c9ba526ab14568fd328fd6aae45c9aa2b44093a857bace3297113232b97e84e879a9c5d3615ab9548246526509cc5d197ea058afb))))
(br 71
(br 93
(k 6 10 0x152b13351a404b94dc54a0e724dc837bc64204ad7e84b52b174548383bc48091163838c643e62b254053695c8c4653a2332b45d62222754a4568f24ec5d1a1c5014d8852228ca535d2b552fb)
(k 7 10 0x1e4d313a1a72554ab44e8c954ac4888c98086687954ac4b97d915315a6a309399a8ac65234e87b88d4e8c53cc644291ac9588b94dc455ee8329e41cf59c919455eec91073cbc48aa1680c8c3d62224a6b85b4d52c7))
(br 55
(br 106
(k 5 7 0x62aa44e88ab25ee2175158b1c445f60594da76624baec13ac713b318c845aa5923f496c1d2eb3)
(k 7 12 0xcd42ac4a58c919548a969b1c2e49d4b9631724ed62215531912d4556221552c93c58f0702ebc43de3244df29d5d83893a325eec75482ea75664642eaeca90cd4b8ceb35cbf45483f6a2969197baecca2327daecb34e87ec5d130cafb7887ea75724450718a5750a09d91c0458c1cfd4bc6454b24f110b58b4d8e99))
(br 47
(br 89
(k 6 10 0x4d489bf4274d5858d5548275f254cdc54b55faa1132428990a94eab5422b44ea151a1724ebf4264812a69d0e24cae5faf74b84191a9d2a4976ac647b8f77e89b972fd48885b5552c9)
(k 7 11 0xbd2c4ad1a66a842bf4d378845df2f11aa789a6a96287db5562464fd1c44ad17a59f646646f10e21c4fa970e2c95ca8c5486aaa45ea5a232f74b4c662995f62743f55a4e9ef2b1727b98cc54b8a926e40b15424d49a98c2765631bf441d4256b144e8d541cad9faa5e2bb))
(br 31
(br 99
(k 6 10 0x1fab924a3f5734b4dd2313f23a5ca0e809e552f12968a9223dd0a275720e2d55883ca6c6b0f27b9c44c8f76aa467754b245986d1c56241cfd4e883ac46aaa4f297162d3)
(br 75
(k 7 10 0xb11e27ea4a808f189b141ddfa5487931ae47ba522b5e22b4b16a8fd4e8d51c4fd2b48d1fa9d5caec2c4c62f438ac478ab656d3064b54cd7e8d52c4cd8c86a97266c653a41c83b546abf65a1527ec5511032bf66e266524547e932655cc65eeb3)
(k 7 11 0x18aa32ecd32cc59bdc548a9315463c46aa0d7669cfc48859b54b9548569674b48d3a0ad3563278d2c44dab23091569aafb5d8fd2a43c5725498b231524058afb519dc245e26a8bd4e878b244069669ac43c87978992b9518b49729d3341f29b4648abf53a66a849b972c95981aa5ca369613ab935507191134053a6a973231537e99a948ad6a972fb0713f53a0b2fd508899722c8e35f568ad4dbc57667)))
(k 6 10 0x4547eb34a92167e89b0b98abf53a274c7548b3172a3172c796b2445856a8d8a48c675c98ef11722e4718c8792755262831cb98c8b978dd49d1725ecb5fa971e23f52e2c58ed3))))))
(br 139
(br 131
(k 7 11 0x47aec63972244ce2c4b93c8bb189a5ae53a2ccbb5085cabc3c90e58aec1948558b1d07190b9162569155c9fc8f5184aaa4969518aac58e0b98aac47ea24518832e5633957b244e515589291525f6288f2ca589fd723068f5d8a912a4e52d17315589fd5efb0246ca7f89895638b2c4c951e44aa3d76314b91727d88d54ebe204ada59fc5ca3d464fc5498b4b05cc4cfe44d8a7b1f637d4d5ef1)
(br 126
(br 86
(k 6 10 0x9128c2e5f678895478fb1398fbc5222e4f13ec8fb2546671132ecb97894228d929d2429c93b12b37243397893d44ca364abc2f95e4a878b2546d3)
(br 64
(k 5 10 0x11913a33946c906759bc4d31a619d665f11922666bc4c959972519fc5d99a51a3c3267a3c626af)
(k 7 12 0x2a4cd09d5998e5788d5cc64598b93ca2651b2423d765e9722e55efb13744c3c93b49af8b2ace7e13ab30fa32ae63e44d5ef10a357b4c5998e5791e0c578abe262a4bd152c722644de2af22ab93c82cde250cfc548f1539727934d9a13978b1432ae547731523c56613a7b19d721927dae5461e27d89d64aa4788838c9f6b947847946c918ed3172fb139a9a769fbc55e6b)))
(br 136
(k 6 9 0x334a90f566a344797263cb4162c7428a731cb966c644852d455762f447ac4b9668b94fd522a55efb15e7c81073142ac58e2f59ad3)
(k 7 11 0xf93ec788f93c4fb4899c255f6af2328fa6e2c61a2bdf6d318a3155e698c50af2971f62bc45695e62b244355ed37c8569c494a545f1761947958a3cb287958ae45249562abdf6a311f2be2615f4b34d467a85695e47c64579522bd5a47b246395ad385810aaf28d93390a364c54478b951cb4578af51b4c578bb136af34c57ab6964fcaf898c523e57d2cd351bc5f325))))
(br 133
(br 105
(k 5 7 0xc51374344aa428f31abc0d68f5486b57847d0ab123e47aa62213d9babdfac7)
(br 100
(k 7 13 0x5897a9d11f6a9374951ea926e5c9aab30f7838f77e9661ee6f2431f12a7ba3d5257c37cec4852d456be23e76d558b1c7b87944d219291f23f213dc4566f137e87ba96c729689d4e0e3dd131139bc544e52d45562909ee526275f2267b9fa267494c62a909d4484f2589ef3b11f908a9899217ba65aaaf)
(k 7 11 0x8f0cda7c445d95e598b12a49d2be9ed51761724e89d6a9fcaf59c1c5691e3545499a63c46be0f7478f7569aaa9334839ab2d0a70d55caa4f231d6266853d0a4798def398ca342b45e9761ee6699566fd9b859bf47ea428a8b392ab53a2463baed1e0f98a93754acdaaa1)))
(br 145
(br 136
(k 7 10 0x28c3debe4b521a79192367ebb11923562c7232af15e63b4c23d4226cd35e88f8d39fd148c91a4d8c68f5888d5c91911f7ba358ecd1eea78b931e3e176234a35c97e7e2845c98e31cb93367e7934c34e7ef74788f0f2b931d5ea9)
(k 7 12 0xf74fc3c4b99fabc57a3e0eef756c549f8f12e63f01232698af7b8315e33f15ef7898af33466d3c549e26689c952a30b931ca947b36333f27e6399b1f80846a8d4545418b139f862d2e3ef186c942e4f24e85ca8e7e28c58becaf95e192a98fbde2a2ec518f15d9533f18a54c7c31abe2616251d443c95f154861ad5))
(br 131
(br 120
(k 6 8 0x21a92b1c5498aaf13f5da1c45552106a5cfd155d91f45496a968fb555e9517645572478b98f8c93155ea3)
(k 7 11 0x3dc795da3c5c837ac58e970629aaa92bd8e2cd0e4a4c52e5460f25798c5488a9fc6f4eacc389155c86525a8525ad515e4ec5506c758c644784e9fc8f5c845572fd2a486a52c557bec2a5624a456a743fae45ca3d4627e8f1eed524b53578a911554a54454fd57820dab1554bdc9ca5a2749695e85106d58aac58ec9))
(br 143
(k 7 9 0x444ad166fd10d56a22192af2cdaa0af6ac643555ec919a9f93a57bc5fa5318a355118c878abc57b1dfa699ec2e5fa12586a02c51fab978857daaf74042b53a2b4afabde26a8d55cbf5922730d44413a78ab59262bf5a6a3)
(k 7 16 0x2b4d51a7113f4889aa7e98e2b4d5444fd299fc8889d7e9bc509e26492e435a649415f4fcca8a9aab97ec65011e30d0f12e5fa86cacfea320213b1509d35854972c73c8639e59a51c65fa272794b62286886b14ad69a3c508d53f592495a686828c8fb9b4e22f7086b1488a1a27e5f6aac41e5aa194a53f44fdfad58c86a9fe2a88ae5461219fbf55efb)))))))
(br 133
(br 105
(br 89
(k 7 10 0x10d08752b1c5494a9799a28562294cd29a8b8839dac4df1b1424e88510aa164bf44e4a946890af52213948a9454a34aead0fd9b87e9bd3a4c4af47d8e43c398ef1f1bc2028ca628537ac63620c6393a6f10a2a48563a1e5e99)
(k 7 12 0x1fa266431f4bc90a5e4bcf63dc929332f2221ae4a7ba5e6f06b92a228754a3c2451e0e73711e39d4c8fc6d322228fa658e18f111331b58a9c9c8a90c73923292c851e1399ea5e2148f929ac956383d8c688a15621ac8ba0c42835a15222153afd07b4eab43d8ea53e4297a3d9209531a143c8d64aab40791ae731b3f5224e9ed7a23d5310a9c9531b18e153214798c3c9622148dce4d6899ed32af))
(br 100
(br 87
(br 61
(k 6 10 0xa9cdc8d9aa24b39216a70f0d531e2a90842a8458a429b172929aa913197a4bc96a32f709e429aa80c8533231aa1213ab552214b3baf53a52d33130bd4887e97a9d354ee2434f1225cd1cc683)
(k 7 13 0x4cc4c97a469b054a6d5a26daa4e4a94cacc41822d178da0c486364f4c754acd0a07722cea2c44553a48975398ba0c0fe855089b22c8554acdaa1397e90a35552b34c9bc48889cdd071064dc83488b150887a473d4dc6d0a2429b5688a9524552d4844193c96a2ab142a84548a92164258a6c358837ba2646c87abf4390a45aa092c3d238d9436ac853248c8322e87c8453d06f715242ac51e63))
(k 7 9 0x2c43dab47baa42155a8b12f0fe851fa90c7c8f8f69d568d55888f23e7a91f3d532570c54791f3d5aa6f54a6c7e90a1b4854c88341caf8aefd0bd47cf52ba65220ae26446a7a8537c6c3dcfe37b1c4687f1427aa0c4291a6f8d83d65e6f45b5552b3))
(br 80
(k 7 10 0xa919ab10996693abd11b152d5629313357aa708f90846e5a8558898bf4378a4a14f72d123464f7216aabc4788f83915568ad13a7b5e83f51f531313ca5e6689799a899ef317ecdd32bb037c6c8dac50a4dcb121d5a26efd26290a5a854c88a8999689990a142631958a7421e8b43aa5aab3)
(br 70
(k 7 12 0x4459ab10d54e48db358a2228322d72a70ad459362c4a93984b4e68f26e46c72724e5ea4e45cb3622544106854ca22cd03cceccd42ce63214ed51fc4c9628f13b2f968a9c44548853d66e5c93a99023c773cc65524e89d96b561ebb15a0bb15e5b2f47c8daa49d4c951275aa4bccd3dc97abf2d12d9ba1c29c356be9d2665a334998d9bd0a15231c6c48952ad087489524ea644bc9cc6c7ad45524eb561eb3)
(br 135
(br 65
(k 7 10 0x8b8c6b3166b1272bd8da145788babcbb58a3c5e8c519abd2e54e26e4ec95112e576236910f544636a925e9d59a649c9525c8a9058d0cc7390f6b957896a33732ce2a43d91943a74ef435d84595e26636a913750e5a7aa7566d5)
(k 6 10 0x29c39a3c56a6c0854a98d5e2867321c8d953889ed4ebd13923d52335620bda99cd4e18d5e4dc8885309b1f9cc6392d4d769904dd254c92a6348c378912549d3d93243838a649531d0d76d5))
(k 6 9 0x1528f6289935572a704e9dd4a444632950a0ee9d6a89d222a90de854cacc42842c453226c438aaa9264428873ba75aabb10d1ee9dc6d0a23c855881e536b129452aa43da75aaaf))))))
(br 139
(br 61
(br 105
(k 6 8 0x23ec714988ac4979f20e64ec951f7eaf446d0d3e562a31fa7da4212228de2c552842ce4f95892146c8ac444ebe421532489154ebf57aaf)
(br 81
(k 7 10 0x29dea8d232a107aa34a13c49e284f13f8f54d4789ab1987aec1fb19418fd1fb112bdf615e65295e2b92366a820dfad5436323e64613c8d9aa5f0858d9aa7f21a52abdf647c12506af0fb3fa3e106f957b55e2c5)
(k 7 10 0x236f51eb1166ac44183d4e6cd27542bd17a46c2e6331117afd66a9c48c47becf1569190733fbed621fb191faf153b1c7a91113afd2272d1623f53a838c9192352387844cee9d265e241c7888566963193144b532fd50aec788992861e18a791ea7dc84509f6b19193d1ea7ec847eaf41ac7dbc58aa518ab1418a10fe62bec355427dbf4464fd4c8fd122c56abc626af)))
(br 67
(br 81
(br 100
(k 6 10 0x3c42145d1b67e3c8aad51eaa28f942834cfe857883fa3efd43daab309db08853d68a454f56aac424643d234295c429fe9213a6a9e27f9d89d3c63ead)
(k 7 9 0x1fad521a3f5ab19139868a96ac3c19e9625b4b3f93b87bc4d3152478a94e61a7891943c28552fb0f223e795694ef16ab14234657d8f1978f13f9391eb254461e2768327696bc44b65e9fbec52d2b7aa770f6aaec839ea10afb276c248c445eb0f13942a22d3a291107da1e7934d0b398690f25a8abedaab1))
(br 89
(k 7 11 0x912a4a88cd1aafd9f8733561e264d520ecd31c4ca465a8d19a10d52a10857e8fd4889f93f6ac1d52c921e1545099d5a0c92968d8fdac215325099dfa3f4bb2a5aa0cf1f4fc2354a509fe0ef118e1222732f42be5322f49910a63cbdfad3)
(k 7 10 0x788d55497a830fd62b4c7891e3c4fb6a88f35592246ad2f53a3c488c8d9a3c5113f5a69b2227e9aa97885444f54788cc45623c5232227356b1c444f19793b1a51e1c42a49d6a886ced1147a0c6abc66641cfd3545152d97bec96bc62643c23533111e287ab419b113488c91b1158a3e46bb)))
(br 55
(br 71
(k 5 7 0x444f566ac420c6b54842a0d62c7242588b139a9ca9888b364654c90c8daa54c26ca988c8d62bb)
(br 106
(k 7 12 0x6297258a0c4bd52275629b0fd41c1725d649621acc76321b1348d06af07f43ea625a7a95e9910a7a95e9d33857a6c3f457bc6c68397aec5482650a4e9530f08d54b248da26f1358a911b5492f4ea34ba464c928562b3)
(br 76
(k 7 11 0x2e4bd444fd2227ea2658a0c889fad30b1399a71b0fb8da5eaf17a589221029292b393c55e1e32f46d520f58dac469af59a9b092c3ea6898af272908f53ed9b11226fd338b1a768397aec4e89d5490a2ec9d214a92e92521ef51e28c85592bf6423f52f15f078989d2a487a3269a1562b3)
(k 6 10 0x1e29d048bc448ce55e2ccfb15ec913a57b4d7afd18e699fa2c6360d27caf497b24838a98dac4978c98db4d5e5d883c647cb4c69af4c922631e5e4659a8d1a68d91983ac56685))))
(br 87
(k 7 10 0x10f284899464abc4519420a93c5aac54187ca8da6a5059a8c797884daed4210aa331da699042c6506232854554269ac47c8854e5fa11efd9088524499898f122a43daa811a64e61e43daa4e5f28551850c1d62c9)
(br 81
(k 7 11 0x29411f2d42ac446d2d47d4a2e4bb4cbc45c83faed321497ac3d62790bb4c90f17c7d9fc66a3d62a121e7aa8a8d92d3d58a1f643d2d7a9fd760aa494ff0f59a343e63e7a84e63ef9918b10f10aad52e4ff3b3d5f62152d46c9ea3296b55253d61ec907f2656643c4295a7f1e31f64842d142fc6c42c3562d3)
(k 7 10 0x11aa911a648a941ac46a8a14798e3548f648c90fb888c9246798fb1d5a11ecd58a6c2c72f4c8f93ed0f5883c4c74c8fd3c4fb6acbd3625433542990834c92a50ac4febb0bb509a61dc335426499cd38f8d32f8244a98d8a92465e669de1e23466883a14d558a8443cd65899a3e4ad69a94feb3))))))
(br 145
(br 67
(br 86
(k 6 11 0x4352e648f263c548a864c55369d088aee7e28abb2765efb1924566e324325462430f4542bc457679a29193253a4458ef71763ed0d47d8e47d1306293aa38fc3d92f1)
(br 81
(k 6 9 0x5144fe3f2921ef143494a1aa712b2233f539ee4e91510af91ee8abd47ac468a86ac419a8323622869453c65e444a2a1a8513a86bd61e214429eb4543562bb)
(k 7 10 0x809ee63aa4bb19a5498e43cf95e846cfc4b90d3c9e23d51b0f5d854a6cc71134645731d0a2757abb97a645493647c1e536f5a289b136d35e83ca648d11a26e8a86ac4435321e44191b3f3dd1ea95d88c8cd469a6b111f4bc46a55322ec34e7ef747aa58f11)))
(br 55
(br 106
(k 6 8 0x96854c3deea7152b90f93c50f4358aaf0f75388357b1c4355e2bd72444f55487bc547ac3c43cee57c4d3a1075f18d6222687a1a850a1c861ef513631abd32bb)
(k 7 11 0x5ea9c18cd35897aaf1ee5c98e31c6358a3c638af23d622ec972bc1ed2ed315e66a6d7b1117a405622c454bdd8e19ab118aa94d88da14f51ee66b144e9254459ab913a66af48688cbde22c75388f8d61dd3a4058ed326d5e44c3dccd7ac3c42a2618e852a5ee2143893654bd6425152508fa9bd59b110f93c52d8992b1e32587855314bd2160228a7924acd2a4858889b1366357cbd7699))
(br 87
(k 7 10 0xf75e962972022ba3e22685455eec925e5c932f112e3c54a3c5aa649391ef21242f14c8b147c215624c94af731c643dcf26a89d5e939355253ed0f10a92c05929b08dc065a163019c9390f34d1424ba948daf415df680b24d59092128d13324d578b147aa1a3c64a899393c602404f18f9112231309d5e885275624b5393c5214cc068ed3)
(br 93
(k 6 9 0x494d54469e7ba3c62850a6478b563221a336228f46cfc80a222852d10b01233114c97b2f13a5897a4c8990b94c89d6aa0cf19a88f1ea4eb547aa651b0f)
(k 7 10 0x111222b10b18f86b3dd1f1117bab48fac5a69707bc7d8e47cfb43d9206da6a5c9d13288b356225c9d13a699254bc3c1dd0d6993b1f5ea6c789aa43d1f3ec2f9453547ef723ef16489947c8a91b4291b6693c9d88fa5e853188f9ee851eacd4c97d624bd0f08ab24f19a8f18cc7d72a30c58fa1e10a78a3ec55193a0b188a3c2f602466233f1625ec3d9a444469e33f1ee78c7d8ea7)))))
(br 151
(br 61
(br 105
(k 7 13 0xfb12efd1117eb1ca49e2a6897285323ee76c9111639114c91f09d7da363d62a2f63f89d3487a2647d137e9d52923e8786b7d8fb3c6269964abc9090a25d9a4e90f13b132269918f117c84ec6515444c77bac44093a47d310c3151fb132363d503114b9113e488bec4b93a889117dbf55ebd)
(br 81
(k 7 9 0x3e441abde2c512927632788f12761ebb11f8c896a5d0f26afb1fa9a95e8fbc532b9113404b94b85ca0c8d8cd5ca5e3246c9d9329d132b98792d4844cb349d2329aae5f6b1028a153a3ee9a1fa9d23ef19d87da771b08742a7562274994a4215f6fd13294a6c7889194b155e1154ec648fbf572c9)
(br 137
(k 6 11 0x4c89964c647888aa74851224b9e24e9d44b9f6996482e66e4bb24fb5ebf4969fa325e2c5096a65722f53a788bd25a878fd235e299b28babb)
(k 7 12 0x808f18392d07123d63197ba5c5ebec578b1078a6632af5dc3c102b16693a15af115ac96388ca2231642fb51c3f592252c9265e31f17a3148abf592f71e28798d5e4dc234714c8813c4c70f5dd0c5888cac58e20ec92f4b118a7e9ac314fd64bdd5e1fa2c63307232133197b8bd1ee9987d0d7683))))
(br 89
(k 7 11 0x51b348517a972842147ba5dfac90bd7e99a1ef0f1f31342b4c143157b8653e5014c8851eea10a125e3e89af5fb37097489521a6a5518d312d3d51a910f564aa5332912e40496bf5920a92868569c45eec70f98a8f91924b63307232469770f4284586ba8c3ca49428a87a9159dd453f648bb87c1d522a48fb241852e54a85fad5)
(br 93
(k 7 12 0x7bbec429321eea96a88d3c4ba9e55b0f1f7330999d90f455191dc992c65a3544798e3ddaaa98897a83129356327892b60c4e9aa78d0e1e232852d619463a1cb4428fd0f241aa5ab117da8c3ed0f4b5aa7889d1f6d53c6ca3c4bb13)
(k 7 11 0x222bd1f688ac4479aa43c3ee66c95688f274d558810b1169a049d5ea6c648f1318f132488a0297998b141841a87112c5a6c70fda29aa1dc85788773c42aa153a08556c3c1eac92bca415e1e216268fbc43dc50ab61e23ef14b626d5628549129c8f54adef0f15b669eefb057256f78790f44d01649a74510a9d095c3dee4e52d7db5562a3))))
(br 135
(br 89
(k 6 9 0x215a68111a215a70d3c45451950de2ad103110cd4088d20e1a29485132692da86a324d6028d78c1c518da464a1146c92728d4288ca8de23c5071e220e0e551e283a2d52d5)
(k 7 11 0x22c6aa0c548389e55a232b111ea909d43563071524e90d1524ec667e2329d3b86313a77a1b5506bb34c6a9e24653a26acd2a441e7e50e57452750d355622342430d7a8ee8314e5891b2b13a78d0c152838683ba0e32134a795b55762028ca52869e30703c9dd1e2c61a78ce42a652475294b47ac844367250e424dad9191dd061a46d53b558aa3))
(k 7 10 0x27e5895ac710d9fa8c34e1a88bdc0d59fa0e320a99fa0de232486ac48f176314fb4656264cfd4610a2c4e29719278a5a7f21a2a5aa508d56494123252e4a8d24ad578cfd670718e202c924a6abc5191426490178d0c8c8c764899789aafd054b559219a8b1533f25de307599392846aa5c62bc4274d57b84ebc459b55fa3c60e274f180b25471f))))))))))
(br 99
(br 125
(br 85
(br 102
(k 7 9 0x3aa547f12b3f2328e83fbd6724648caec54cee7a88d256233938c1c4690305f88cfc4e4790f28d33c7d2a1fd3f1871f54bf4476461fc4749b1f20c95888889fc4ddfa4760e5f22283a0e06106a99ff3923688d1c83a3e7fc74ee99)
(br 88
(k 6 11 0x237211aaa915a2658a27daa30c4f9cd2afd22a3f4a94a88fbf44492d388fdab1120e545aa1069d31496a3a9b8e241b54fe12afd23ad58fc0c2a48aa5a71838830833ca74a96abd441932af)
(br 144
(k 7 11 0x54abc2349f7fc7ca189f89f8fd7d434cc4440cfe23b5b1fd5e40e4e2541ecff030feada6eaf8b95b404579d44cb1457a024fa567e404c927c27d2ac38fbf47f8c32361e6ca1cd3e619363e50c9dcdc4c993172831f818a292a7988ab423a992068d62848ce5ea1124c9227511d4cb140b326a371fa291f62a349e234ad1948f95e750833abd48d8998091f40d5a40caf2831f9cb14f2c1)
(br 74
(br 179
(k 7 10 0x1152a40ee61ce63e81ab46183b9c43fcf6a98a8772be324d53b4b4549eb398ec1c2463e25a788a99cc7e3a0a9275871f8cb544f88c88b9cc74438f623a4f3bb0c9c9398ec0e3e23f1d57bf4998612a67e23aa911d61bf63f11)
(k 7 12 0xe2c3839196aa22355232d07b4651d8391d465aa47453e8e99a3f3927ebb88aa48f84752d81c7daa354ad0ff3b9c4c983bc48182fc467e4f83c8eec307933c0e3e19d5efd0755484663ef1568379194451b2fa3eaeaa4f10f53c9232d6a91105f88cfc9f2bc6a8f63395a4fc7dfb3d))
(k 7 12 0x8faa4529e2ad24e9f8a4c45038fb5423e795691145d1907b6a98a1eceb1f54bf49fa3e3c55a47c8f9119faa4916a88195f1747dfa23ef50755498afd12d4692207b8ec0cf544427e929d8eb1f54b5415e833a9031124dc7c469ddaa4e44e66f1d6288324e9f222a911747e06917ab0427efd88917818fd8fab4f33d)))))
(br 97
(br 67
(k 7 10 0x11f47a745da544189f42aa42bd2a23c8aa06af4e842a745da556249d3f12a1e4e2254f71f54bf424e9f4fc8f4e96614c86a2b373dc9f2569da228ccfc4e919468f2255931f54b544de06275374793e1ee485153fcdd5e4ec23c7f56e771912b119f93549c11a919cc643892a809196aa22a91592352a4d44e8f34580bf63ead)
(br 58
(k 7 10 0x41c7aa0c90a3cb909511f8db351ea51fa11d7aa0daa23efd11d4ab552ea9081a3f3d09b9e6068fc851ead0afc7e367e88ec1cfd6681fdeb1b1fb1f7bacc23c908952dc6c7bc1e3e46c10a54ca51f7bc1dea9f286608958d91f2422b52b1b6987720c455297bc1c4193e2b31d4aab420d3ec154841a7c4d63e293157ba7440cf254a55faaf)
(br 148
(k 6 9 0xa9093a3e8f60a9488854a1447a9583210853551a10a832ed3a5289112264a14c15791b23ec123ed527e215924693f41c1d3ef723e106af4283daa62210aa915e2153ef7838a511f4baa5aa95)
(br 157
(k 6 9 0x58bf48fc1cd523e3360eb3083b247ea0e830f741ab53a0f641ab4c148841ab52aaf09d2555e30438c8495222cd5283ccf44192b2156879274af15e831fac90d242ab5628f)
(br 166
(k 7 10 0x1e55a202cd528cd2147958a3c215629713e1fc7b568d31fd5e4646b3354a911620fd34d0ab14b83352e3f96c6488f389a6324fe850fe2b5a6215faaf4e84191eb1294ad12e478febb10634d5aaf4a944484b1478cd24e8f88dd1cbb42ac52e12e47b354a0fe4196c568835d858a3d92854e92717256c7d3e63)
(k 7 10 0x13ab320e4a8a97aa0c2b441bf53a4aabc274ad2964246c1fe37150f942ce45790afd58a3c1ecd54b9273f8b13351e41d274f9fe2327ea3458a5c8f0f29f8f88f8ad3d636b324e8389d7aa0c1ef1b7a890c6c9cc1e3e9f24e49cd64844eac4cd8fa3ebe63))))))
(br 79
(br 105
(k 7 10 0x23ecb7f8832369523ecb8babc8f8f52431f8d94747c17d3647906f788aa48b8909c490c04a387b8ba563e1d51f45c47e2f2111741bde2245c9923618d479393d242ff8f8758b9e44ca2e9565ab405f3dc5e2204a97cf7177e87d2548ba1496a0e362648d87e98e3e0cb1f8ad1c485154cbfc3c95117d3a42c5d96b1)
(br 65
(k 7 12 0x22b2d15260bd5110855896350e2210ab10f73a9aa4a47542aa44e5eec17ac6c50e4e2557249d62cb20e46c3ac1d5e46c49d3a2c62b4365bfc588b1969314e5211fab12e4a9888b930490aa5ea0ff071fa549ee7b57c5c2223048cbc596ad2a67a08ccd55e2b59733909112bc18ca94ca2e852323c9274553a28e63429477eb2d622a52d2bc262aad7e360d24557367a193f47c45ef23)
(br 49
(k 7 13 0xf7464549627e983171625dc1c5d8fd35449c9ed1e3683a2e85588f75ccb42e48daa6663543dd72fd91c7c5d8fd23d621298b8f78dd4ca3ccc11f6d7bc8d52295015683cac4468caf75cc444ce2260a2e1731b0a98892d6a8a960c5c5497258c1ea6f50792e4c17f89cc1c2ee422b4486a2bb3c96317a983cab45dc84474bb49c9ca5a85329514b5392731f113273cac646cb)
(br 57
(k 7 10 0x3fc7fad743232838f741cc13f62e0b12e5fb17968153514b5ab171627bc1dea232f71823dd530720e4d91e1827eae44291aa92fc5e2353182968c13f63e0bb1d4f28f1fa958892d0955dc4642454c11fb2d2322e5fb1f0b92f858953492647547c45ef23)
(k 6 10 0x464fd8f9ee7b222bb0f24295e152ad15e95176799e9332ee4217c3f511354852f9e48d96dee9b0950f14e4f2ad9e93390843a74851bc1550a795884e9232110eb12e43c97243a5576cb)))))
(br 127
(br 101
(k 7 11 0x3c92a2750ead054cfe2bc855a246870cd91a0d7604b3b90e484f6d3578f123a2ed1b2159a641073b10669a1e2a20cad2ee42234d30bb42c845d90669c5421506cd4c890a333b2647f16645906571327b10669a1d3ab10cd4864e2c52133491abc47d0e21c9166ace3219af94652912a5899a2b50f392732124266acd1a042ce562246428b2bc2167248a1da6a5)
(br 87
(k 6 9 0x41ac42a49b80906c908358c1c4392a698484ea9b21d92ad3041fca61e4954d8875984ac6c4747b909624ace5a699)
(br 143
(k 6 10 0x315231cc1c5012e44c99246a555a46c66a2b0758a2c5c88b1e51b568a96a98212ad5306469b162404214f6951371b568a560b4c60a362159a25c4ca2d623550eb3)
(k 7 11 0x106b12cc5491559b54c10f26991548566ad08da64c10c98c94348e3a9db5552355661070d27319455212555a771154650e21ccd3186490ea92c4be4548ace421d5a5da73193885dc652a4649ec6e02052ce632116b18ab54588cd5989922ab15dc1e92106b10712551641ab4609aa83ace7685))))
(br 139
(br 67
(br 101
(k 5 9 0x85245322451934d4ab3048ace3ead08d5993a6989d4195a4fc81a468f5dac47e9a6af)
(k 7 11 0x6b47c0c2c56619c793166e4ac7c8196641abc5489d5687ca3d7623434e72f92b54a23c2351ebb2b42a51e8358c442c90647c8d04d8fc75665d90313659c7d5a34c1563ab357847d5a20d5f1d1525682aa15668d64856992b3166324bf5715a64906531ec1e55a276856489541a3d62fd034a3d061768f1294e5531f8187f4fc264a96491a25b4b32c7c428a99ea3d66d5))
(br 61
(k 7 10 0x1625c91140d5a7f0d64a9721e469a555a1a67cab5631f10334cfe0d53aaa4b903c8fcea7cab63e9b08e90620deed55487f254f71eed5568cd1acf71ee66c654a5449b9971d22a12b3b7e93a3f606ad069358a97ba0d628f10334e42525ee12165b4d4a0f54ea0d62af)
(br 55
(k 7 12 0x2644e9034c996831521ad4a2ed62970fd355762643ddeac95494a3243dd0a83096c0ea61a48532e46bb58a3c474572ed321516a8857e94c6a93242c6c6489d41c1ccb0bb2a93a8f588bb11ea566acc2c506af)
(k 7 9 0x19642a74589ee9909921562971929b0b94c8b9325fa17279568793ddaa19a99354b10712e4f2ad4bc7c6a9721aa42a0d621e441ac55a2b42c506995d86a95ac92944e8bb3250a56ac5667f0ad15247d5ac9296420a52a6728d0d554b25ee196a56693732c5490a5553a831152a90a4eab45490a4eb25628f))))
(br 145
(br 67
(k 6 13 0xcb222658cb13b275da3c3dd5a2c458aed962c48c91aa51455daa6233f1fa4049eb2d5a21423d53110303578095a97324a61cd1efd2022c95acb58c7c3f66e808c53f5163dd063f596af)
(k 7 10 0x13f0a52c59632e664ce7e15b15465117ba3c1d5524a8ad7b89723d631f099cde4214499588ad20c548837eb25eeaf0889aaa952845996af2ec65a96422959a133011964ca0c5711b32d174719632cd522a6a8d265a651ebb58841ac4bb1524654a132691068558a3c41abdee6f))
(k 7 12 0x2c922419928f3f41649122ac94788f41b541cd1e658fd264d50e68f1a6cb2c84551ed56485493a8f41ac48c952698997e9aa47d1e4fc3c532528ea48c7d96b310626f1d20c8ca3a8fb25fa26ed365abc658834dcf747881a3a1fe2b37578cb44499c667e1ec732cc3f4388913f4cb1959b2e3ead)))))))
(br 100
(br 131
(br 123
(br 138
(k 7 11 0xaf20c1cc634788f11e9959c2c2e6ba958a92bc8ca62b9a987e906b126a7eabc9b8de3590647ceea99d8a92c4af11eb90afcdd2f3aace169328623c6ba99069f166276830779b906915785cbf43b92a41aa5261126b20d3ec3)
(k 7 11 0x215869da172d10a5482e52661ce63efd09ace44b66a855793a1273b2bef547d532913a2ccaf2749caa66a1868f86949aa52a0fe49acc8309327ce29b84e55e96b0cf3418bb27d2a490c685847ebea9a7d867997d0b19))
(br 88
(br 138
(k 6 8 0x9323c892b449847d4552950fe4188f1aa8357895262830f647ae5269d13b8c8672be9250425cb39dd24aa4ec93d05ea30c9314b57e166345c156365a53a57cee6285)
(k 7 9 0xaf15e20c8f34b5420c8f255ab1d1aa08330b555e2bc1f5ab038ea744a90b39071235ea3d5aa04949d26953553a42c9cc648d1869dc9d0b2d15a18d172ad3b3e8af2a820c8f9dc64a092780cd50a0891f5571d16645d3b478614192f54d3b49c65aafd))
(br 74
(k 7 13 0x1ec93085619269f1e213b42e5a3b9e6819ec8ca4e8a9153fa4d3ab913a1ec9f30e2a4951578ab49887f9dcaa1c427e5a789544fd9cfa1c49d2444f9ff672385f1de3eab1865a48d1dcf61bc3eb0c40cf5979fe7b4b89397cf51fe77558144dec322a691ad260f69cb0c3d8eeab0d2938f81a65e3d5e67b24d1ea9)
(br 151
(br 53
(k 6 10 0x2349f07146acc4950137a960c319206fd418a5c948348abc4191e4f9030f6774bab424a8d20c82214f53e9191ab1d454d240cf510a929eb3f488830f540cf69727caa24c429bc49d2c30a0d5ea9)
(k 7 9 0x1e68f08e5489d5ca4c9293e5795a1267754b0c548ee293253c5394b51ebb15e40c92bc53913efd5689cc74618ab2554a0c5495a14d5e0a979a3d7615a57a3d862e4ad1fa27cfeaf418578aa8a90a99244468ee4788d37aa5665d))
(k 6 9 0x27c47e4a4fae427d0624ceea91fe4fab42989d244d645d061fd0b2a526af23e578af4487d2b4be1ea6ac7c9691f3fdfa54c744c53b253b87d4c506ab)))))
(br 143
(br 126
(br 92
(k 6 8 0x931272f1273925e91a2e32d1424cc3979230ca9330cf257cc31acb358cd40938bd2cf2127171669997c94588c37b81dd26f72c53b15)
(br 89
(k 7 12 0x23c97a5cf7204ab11e5592e8712e55926474ab2bd0e24deea90ae125859aa751aa772ca6a9f642474b48ef2f0eed5438258ef2f7ba643e83ea4daa2029325c5147d498554bd7d0ab1022dfe619265b216d31354ee4234e7297ad89da4c69c5c9da1e6e15427f4b43c764a8d)
(br 88
(k 5 7 0x9f24c458714992f5b0aa24d0b0110b319019193d2347d4052610a71405868f)
(br 86
(k 7 10 0x18630d43559e461bdc5592540646819868707b495019189f6995f21c48e4a809e5868f0ab6990b3fc7faac97c0c3d91d55b4c4e64a80c8cf225f0313a2764a80c8d0e9b0c61ec874be064bd7313f4b09a27ce280d7d8642c97a16752162728f61d7c4bc5da66b)
(k 7 11 0x12c9b206404f79190b699dc3d87d4998691901698a4bdd218a89bc86069d0ee1f6423552524681a1ca1c8481a4623b4b3c87d90a6d3aab09f6192325c48490c0d234eaacc313b6a8ea933b87b93b2324a934787d2145151d92a74176163fc7b42c3dcbe0649901919d536a9)))))
(br 106
(br 89
(k 5 8 0x1031630b11b46963392162648da5dff211ff1522e819fe48616f108ece5218588d25dfea9)
(k 7 12 0x21642d3a4c9dc4b44cce52185a3c4853a246ff3ba7a9b09724a9b81a2a40c979ef1521626e07214e90b12f4f55e22e91c0cff42cf29b78ab424677092cccc691a6cc37f86b2468f0ea91a6cc327290a4e162749724caf13a579dc3d9232430b21649cbcee93a6e06a91fe85a061399dc2d26b10f23c53915278a552185896a727949e061e29c8a93c52a50e430b24aa390e42e422752d4ac0ceeab))
(br 86
(br 138
(k 6 9 0x9b1372330c97acc8ca934309b1ae5e0be855889b49c774ab4ca187b4bd3650d5f031622e65ef90a91728b9196612a7f2a5860f661a2c8f27da6f7)
(k 7 11 0x10b3e481a172520621cb1206619372f80a74a2a724a86b2544abfe320d348e8aff28b039281ecb330e5f4580aa41a71ba2855abec334d2a34e4a51c54a4e50e6ac324aff28659843aa5872f8093510a4a8d397d944c6972585897a874549607211fe2be062561612b1d4068628b012470b15e4dc0cd397897c0493a864bd2169bfc8ba4697c0e4af1))
(br 76
(k 7 12 0x931a649a3c206859ff253c8ff6990b8da6c80849cbe162172110b404eb2f4d869bfd0b09b91a072f3babc2167790854a6d2aab0f14a9eeb907fa342967592c2e4211a87153011a6ff0572ec2e5e04d1c4b98acbdeeb3)
(k 6 9 0x1fe85a6c49ac469885cdc1edfed34dabc4852e26e1626ea916297618f74050b49acc589ee2c5211532f8082165a9ca435f15e48552d3858274f128aa997c044292a968d390c2e4a8f)))))
(br 89
(br 123
(k 5 8 0x12d7ec5c1fd2f49c542a4ad9aa2a10e17d1aa92643cd2f4192f3ce6e9342c64f5)
(br 88
(k 6 9 0x2067f95b151aa12b2aa5e062324acfad549bf43d51e1268c9b5aaa91fa79a028a92f2723567e4ee5f0b090a733b4bbfe322a4799fe972327a87d9ba02938d9193d47a9fb3b3e62e85)
(br 151
(k 7 11 0x3f42b499246a3031327992d46c643a82abcd1a0de554c87548c942655a3a89342c0446849aa5e64041551afd1fa8c85554bcd0a1193d4af4991aa96a87fa5c24aa99d92581a355a6b13623cf348875123251fe85c541be16854c8ff40c235aa42c65010aa40d23255497448895c5c35485154ef197e8858085790b150ef197f880a4aa92bc48cb480896a5e4b6704b50a8d2a4469aafd908ad8acde0687)
(k 7 11 0x10b12b7ec5c5688daa5aa273192828cc6d0aff2062b4d54541f246bf4d53ce77197f840d1a7cc942a67ad53cc8c88d9b88595bf62e8703ea4d3f8da0215661ab4fd35423446d7cfef3818d54061611246a0685c962e08d92a641a6768189b2655ead1034692b2068d5492546532d524a22caf2993b4fc8b7993b8da15ff21))))
(br 149
(br 71
(k 7 10 0x2744293ab12e4ad041cecd2499eaa934c5897215234cf756cecd22748d94920deea90d6525eead26e3cd06b14289d890a764aa910a5448a9aa42ced06b1117469154eae526fd1725888ea55524bd2306954962f342879ac65a23679aa5eb01)
(k 7 12 0x4bc7fb543dcde7f88d97bf47989340d32b91aa20649b544993e3493b3ea15fa2423fd394b632852069d12e4987d42bf5e6b113e40423475aabf5263fc4beaaa1bf6767a87b3fc4b8d63091b2f1fef381aa43f5e67f93e0be3fbf434bfe763fd2f0fef381ab497a3656846e2e9f0a92e5272f7e86a9520ea308d63f9ed5a5ccbe0650c2b4b93dc0dfe9b))
(br 77
(br 155
(k 7 10 0x7ea4e2e24e1624d2d121569ab033d5567f0a92ed0e49a2e85a3c8d86ac9431cf6168b92345c91c0455a870390abc808992427f81a1607f48d525dc0d0e14d265173cabc3d4b2aea36a91fa4aae5272f)
(k 7 12 0x819eaab1257e885809ea9f1ea465fa1769695f2380a0657c2e65a81a66172f078954d3274795686ac644ac95524648c851692d392aa50a42cab819252020f6d3929ac1d4992ae4a7957bfc23e2e4bd1b09347c5dfa2368b9525da15fe242ff0cf170993d93149cbe0645c2665e24c853562efd08daa4bb42bfe3213f4323cff13e3d92681cbc2a526578af42c6e034f))
(br 71
(br 155
(k 7 13 0x1195795a58be4215525689dc6c49c5d5e10a498439e6857baa47b90ead0f73d90e49abc24daa24c8b9e683126af42ac632fd15e548990a942bcdee0b949a74a94a8ad2746aaa48aa5a4c67285588932ec42ab44990aa925eaf92c2c0f185ab4a93b8bb2c4a94988daa443ab48592d79ac50a242998f12a4fd49c8c58c2d5f0121615785a2e8510b155887b8f39cc2d52f5)
(k 6 10 0x2b4b125e2e6467abdc08558c9c2b4a91a68579cbc1ecf397a46f78cbf42ee463cc5dc8e4e25af31772397c048c9ea2c4954064625a7abcc8c9eac30f661c8e5e264f33d5ef0b))
(k 7 10 0x2772f11556be4429261563fd0c2a4b1429f632fd0f3a48f396c044556254bd42ac90aa4b137890aac2accf1716290bccfe2e4b12b42c8faa997c0c3d5ee24e022755a464f712654c0daa11b54a2a819ee9d2363ea4dfaaf)))))))
(br 105
(br 101
(br 88
(k 7 10 0x11a22c9f569019a9e447e02294f92362663f0109211b177cc3672851e61e6296a3197f8296a319868ff13e2650f2711b47cf296a328580a743e91a4e89d0f93ea7caa1f31b1f3170aa34c650a144894e443a2e799315551f9dc652afd04292b398f91f8c88fcec24e3f171194990e4c50656cbdee113392aa9927642c3443933197f89f2724fc35f315)
(br 82
(k 7 10 0x1832f3cc4389fbce430d086b044be6f1743be49092a599152cf39359494a44995f392544893f218f89ccf48f82cb04919cc861a21c56c54428579ad23390af2cd23218cbfc8b8877f892a4222e32ff5692547c24e3f111e6166727cc3582f7)
(br 86
(k 7 12 0x9d4550112188bcc4651f496424bc92c8495788458ff2f254909ee9d8abfc8a91978838c64591a43fde299909191178c91f34bf52a5144864a3c632ff22e1d55f125a2a42a5ab3178fbf4919fe242f3938fa28a7b18d218fc04788757f8ff7994b8bc34f29f)
(k 7 10 0x80bcc8fa7a45dee0f2349f30d42a4c4450da590d42a429f0f78b8459224ec848cbdc2ba1dfeb32324488343880a1a7ea14f23c43fc643c4b71f23efd4a88aa332f03ac56ce474ee1de320c69f1ee3eff1219187913b217fc0532af))))
(br 143
(br 126
(br 88
(k 6 9 0x12ead12701093afa2e9512e25d324743ea32204711f672ad40556b30ce234266964b9e55a2721b632ab11a994a88c93225cf2ab0ce3ca4d8a2029330c4ca7d0aa7)
(br 85
(k 7 10 0x6087d8093e89139217012e93e9911d234ce47559808992355a1d44e9329f11a670f125e7a50c7314e96ad5384955a3aa34a5a7c8bc7536790ad4689c8ad98833ce4578ab47ac9de164043bab5864c4564f29b4f9192922969c99c7bac9e41ff593ba663a95)
(k 7 10 0x1214c88e9d582930e67893a9f13a4a895304eac311d0eac327d2a26c454fa1e4538eef13ac844993e954cabc475fe2032185acc1a4ea22c42cf2732ae1e4e717538485fe1368e919e41a5ee4a92324a7b3cc5d3614e12a8124ce44851e4a9a49dc64af89ca3ca79d8a5d248ece4ea796184d839a7d4e42cee7903ca6cf624a9b246a74fbdc26cf623c9b4fa5532ad)))
(br 96
(br 123
(k 5 9 0x9f0f611ea529d266192914f174fc345395a0aba97172664a9b22e1e46591a9d3f11)
(br 60
(k 7 11 0x23a3aa02931369f0694051e1d49b4fab4404628ea48c2d2629691c044f50a48439cf4eb0b4f827d5a27b39484eb0b0eb0161a9c446ce404ad2364a243254e49c9e35746d0d40456c454e23aff404eeab)
(k 7 12 0x8d3c4eb0b1fe59824cea29652ff0eb0b35cbc2944f9d62213244a9c539329114e9f2b45688f4faa49884d488fa1ad4b39858b32449f09f34952ad24a27cca2ccea136499ad4b397f8930f649e16ab27c96b0e0321)))
(br 86
(br 120
(k 6 10 0x2763caac92a7c48d3e2552512b4355c04404713c8a59088d27c429ed2a4f455a764cc864a12aaba1bfc1d4c5214f23583baac5391e29a652b0b132359211ae172f)
(br 128
(k 5 7 0x9f30c558a74f9874525427e72b103cd1d560953cd1d865652546dfe09948ce61721)
(br 127
(k 7 11 0x27d0b394544d88dafa83210b14293319097c662a09f2c50a5f136722444894c264a72f0f226c6b17d1a30cef1b90d6c21616273194865e456874915d0ab4890b199c83b944792344cc664227655933198aa54548998a8aaa546193e4cbde72164a91e43ba643cd064325)
(k 7 10 0x1329b133151322662b2f12a2664b171154d875274a90a4a7265a2c564616c54a428a8792a64a9b8ba7c9d93b8891927c4e6be9da9e2ac30d64a8629e46b156950794c93e30d2aa914a23c53a7cf24a962859c91926429682348ab8c9329113e2551aa92cab1abe1224aaac99299e6430b))))
(br 136
(k 6 10 0x750a542ce4264ea4e49f52c849084fc84539e53a1866b2763a9865588f4f9e552f51623d55229d4a1327923c8b8a926646a74fbdc2647b548a2a156301)
(k 7 13 0x4049ca430b027ca548ce44faa6160a94f84993ea92949513eb19cc2c4f93d294952c672ff09ca5a4b539a6c2cff58c050b1b2724f8af4741d4950eaa9978a925ef14864a9b09797962b37f83cce4a908b9cacc9c8a90a73c9233990c6c2567227c478f29190c961613f47242ff25a90a730b12d3c52a3fd0b90c960299)))))
(br 89
(k 7 11 0x3dc9ca56872223dc10b3792a1e168f125465fead13f8593b0eeaf7f8ff24a9bc2e5e23a25e578ca02ff09192896b16030b4391145c0919ca3e4b0b232ff7ba647f95a7e90b45c95cbe221fa20df31715a46d2d80c2c8ca02ff42ac47a91158888cfe164462e3048dc85feab)
(br 83
(br 123
(k 6 9 0x123194ac214ce95c5c9fc2c1fb2b3792b47a4c7e90b609234ed1156b0c0ea49533119192395a2e9f034cae2e4de161532b0de45d2b4fd5c2369eafcee1a27e22f3)
(br 139
(k 5 7 0x67162f38cbf424de658c342367eabd2679cdc3c96227cb18689f24d3d314446aa62ac5fb2b)
(br 147
(k 7 11 0x305267a88f9dc344c95a0f58e9e5216089f09954982930994a9632d3d637012362d6c146e7e237310b1429eb0d4f8399258ea029324ac30933ca4a9f47c2c9084fa1563110228d261d3cde09534a4cc34785492a93214f54f89585827c52d7e572114342ac622f3)
(k 7 11 0x5890a23b4327a8f8cbf427c93478b10852d8e69f2ae87010f258c34404f5488f230c951fab1428444f54f9270154c6c4f51b608c10f59cc6e1a2151b8cc2c486022adfa4ec969eaab0957ab0e3615649963191263d58621563011ea3c9630d798a93c43d55649ce4559274b262629e61d501272f330d1e9515a7e88579ac61737))))
(br 149
(k 7 12 0x1ee9f186798c1889ee8f13e21a88b0c88a1a9f609321bc49c3437c447a92188a7de6222931ea4c90d6092f88a7d3621c8688788bcc3ce227ba7c20e5e4ec7bbce1a4bc90bce2248c90bce029347aa430d1e21ac32028692a465ee9f4280eb553cbf447b0c23c6b7e89f23e42f388ab430c979518ba4d3b7e87ea5449b148ca0286a141a57542c45e6b1)
(br 77
(k 7 12 0x7bc4449bfcf51fe3dd3f0d1324bd2608eb164a997f87ba3246e024951b86a14b4a5e7bbd448def114faa4272fd8b91b3f66e25e851fa954f892a6f2f12597a2efd12f92bfd014cabc9794f8b919265fe1d51703c9d5fe4362eaf0757bc453ead0a3bf55e3d4af8da4e2bd4f8b88ed0c60a4c4a8957eabdfeab)
(br 71
(k 7 13 0x4ab0c88c8c4384854b117984ac052312188bcd3e25480ab5872715a8a8f588cbc1e614a2ac953f115487b0831e72588a7d5af7202276c585886c7492a3a7a82e75985a1c6986bcc4963a7a890c6cd3014984e51d40636930f9404958db0c2a43aa567280895619394bd330b578f73cc3495f0b0af8087922a9585b0d5a3dc3cd0e7bc344747ace478bcd2a24a494f560ce4429eaf343c2d4b37)
(k 5 8 0x86a022768ba4dfa22e8515d49b150110b0d79ac43f5260c549bf62eaf))))))))
(br 120
(br 102
(br 131
(k 7 10 0x11a3aa9c7fa169909512a8d0a72551a5b32d7645d0b0e71f0c64bd0679b2d729f0e681822d1325085538614ed1f196190b11a911fe85c043fa521fe4af359a94389764b5e61e69c9dc12f2d9c9c54a40d1f42c40cf27b12d2d9193fd1f3b9c52a40d220ef2d1271fe4b032164fc7d32ab)
(k 7 12 0x49c8cc31726193b45c2a8c333ca54b0304dc7c4ac657214f1f14347d5629c8f50d770392a6423d4a5588ec0c95a071742d66f3085a2e4fa548d24a99538206794a932a708c9593c99d2a1d419e1619c778e93e954cc7d565986525492a328fa648b849c5c998fa7d72fd07fc653e27c18c994fc65723fd66cb))
(br 74
(br 131
(br 85
(k 6 8 0x931dc8323f590534993b81862cb5e61bcaf3fe865b09dbfcee81926234d527e3e711197f8ff498acbcc6f27e5a1354e6b3438f95f0b)
(k 7 10 0x10b45c96bcc3ccf6a9232ad2bc47c3da3d5a32c830f68f5d93111f595395e990f645e0629c8f3fc8ca2a96c2ce6232929ec8c855a4a2d2d79a9410a690e6790f38c8f33cd2c3cce54e173254555d14a6b5480ea5320e5e85ce485c055e9311522b0b11e35c5d294988bae48babd062e4850aa8cb2c46cb5e69f))
(br 128
(k 7 12 0x12913f2311e48d478f854a0c9b0bb2aa3c4d9525cc7e5e9903d93f2326f0b478992ae8627c8ea7248e4a99136929654951da1aae3ead08f5790b538af29e3e4f881a0c29cbb24e464dd4385a3c9782aa3aac9725b858474ee5cd76471f4c9270a71ecacd0e3b1f55bf42a4ab4189320696a949f478a511d47a4c5592645a5b273fd4ef3)
(br 133
(k 7 11 0xbb26e97857a64872ae86ad11d2ecad9b8af0ab96aee86d512d9b93753bcc4f87515e5ca3a9311da187d474f61599c9e49933aac5c9569f7e8a911d1d526af23a988491e49933922ab6a84c82d9d49921ce61e4a71dd574310e3d8992867955c0c14b5d8ca628ec8d5b1f)
(br 129
(k 7 9 0x12f152d508f568af95124e5e8f54c744ca4e1329dc85fe15287152f3153292622ec9347a665e3143d85c9ee9e9b0c5a5a9c97a3e2f25132258af438b91223aaa41fa7915532ad3d85cbf51d0a73c95e754983d8ce1ec678ebf450cf2ad28e48d174db55571f)
(br 127
(k 7 11 0x14324679a86a70ad2acafa1833a4d23292f350d4f190d514ef349890b54ad9dcac59d322b6561724d9432aa662a05579a7c5ca4c5794f431e65c8f35388b1e55a48d5f3114e579293cd3e6b8cb2c15d91a6e5e15247556579d45789ca871d5599c49a469f7e83d87755d0cb195f235688e89b569e415da5c7526af6a83cc8cb909f91abd971f)
(k 7 11 0x17292c8c4993e5589ba4c50d0647cec53abccb918a711696c9c5495b2f79c6448d322b50e48c751531d49826d33234f87b35491a7c49a46566871d55c7c539231ec9f8f3a7a9e3223c9b29caf24e6e2926914e850b935a4e5614e4fc8c5391d2bcb935a4e3f17))))))
(br 67
(br 101
(k 7 10 0x48c86bcc40c4b91b1f2324191aff4cacc4647f4cabc24b2f47e0647d192334b20dfe1fe830fd8f88ad9c3f5199ec7caf2306b8cbcd3e4bc9da5e91c7cff10140e5e2343cc65febb12f8184b9372dc751927f0d799fd32ad)
(br 143
(br 86
(k 7 12 0x12e5594c731aa14b39859397cacc4ee861d473479172070b48d362867ecec32c2d67371fa1aa529c6321632d9568104d934775592e717c95223ca1a46356069b3cd248b93b24ea1d2e1a58ca1aac4f537237f8b30994dc8dfa2ad1748d2f81c9425f45495321e55701)
(k 7 9 0x202a909b9287757966991561dc4b91ab34c91d15701136499d491a7d52fd1258190b9f892c749f3c89140c35a4d5e09f54a6d562a45910b529325599d66d509957892c747554835936670b675529490b326e3b2555849537234f8932cc498772daa4264a92da943a8fa52aae02c1))
(br 149
(k 7 9 0x22eb32b44667645e92a90b342854bcd2f49c04599e63cd260accfde6b30a949a3e770d035aa4b349879ace76ff2be7f9390fe995687fa5f4521a8525e59dff250e625f251fe838eb55523fcb32be97a3d4b03)
(br 155
(k 7 11 0x4298a1e43cc0d76ad10399a161a5035d8435e77349aa48591d0a991c0526af2064ec86a4c6aa5f035494718a9357a0c809231aa60c2c80a072f5492342c8503c9fe160ff2597c0d5a9b13b3ce4227657c34f917649bf44986586a06f38b886abc2b4f38cd6447552404bb19cf356532119acbcd4a6f0f38ca3616b3)
(k 6 8 0x1019f9199dbfc1bd0a3b95e4943795641c65fe216818a580cbc9288580bfd360e280c2c20d5a20d53270ada490645503928ad2bca580cbd1f43)))))
(br 144
(br 60
(br 86
(k 6 9 0x42c9cc0c47d4381a167b08d53857c050b25e9bc0d1ec315e8f89198cf365a7c9f9fe29e06314fd28325354356b2a0d0e3eab040eca559288fc048fbfc29cab938f32ae8703a29030ffa2c7daa99)
(k 7 10 0x24ca71aaab08d538a71ab1f55849a3c0d4ea9b126a71238091f7fa06cb57a6423e024063e2664a49495a024fa1434a3a8f9d4c57e842a0c42a3c928ea1550aa7798bb3cd250c526dfe1e68f81cac4fc7daaa9))
(br 53
(k 7 9 0x3fd4e57b5423eff12e47c0daa3ce7e11f4993efd24a8fb555ea91fe819522a4f615281a358632d3ead22e47caf4655a45d2b4944e63f0b27295a4a4ad398cbfdaa1bc57e032b1fea713b4adfe4350b9facde6a5)
(br 46
(k 6 9 0x11f5588f26d2513ecb5785545492a34859268559a64478799268f1fa15485799aab39f8fd1232513e48b555ea91032bcb21f48d24632235520ff65c542ac9532ad)
(k 7 13 0x32c2349155c7c5686f2ad4a24afd25f0b17655d0d3303059a65224bd253ccd5548b334862a5e0626c61a9c79acd0a2659624c5588d5688f26d4a12c55a35330315a598ad355571f32ccf6314e5587d14e92a344963eab1e68fa16b34c8f349492c048fc2d4b2d1aa09f42bf43ab55521228ca4ad5528a51069f56837a144d96647cff659f4751661ab0b3f60632c9b919dd32af))))
(br 151
(br 53
(br 82
(k 7 9 0x26c4dc944dc0480a072b0ad318c13fd0199885b05261275f1265b25e071f1e6499154644fcb4e213e79cb44f8c3568674b48b79c669215a4f9e71913ea918a93a264a2bc69224818af299bc2a5265b25e0307)
(k 7 11 0x8d1d5271f22a8cb2d3eb91aa1271f1270b6088324d72af0fd3c9822bcc18f8692460e15f0761883abc1d5271f4f89b23a9325c40e0e8c89f8f9c441e5227e334909183855246072510395a0e836aaa44d9190f381c94cb46841c1c8f61841abc3191979b2d3ead))
(br 46
(k 7 10 0x20ecb0ea12596c1c4dc7c83a32cb4fae427c9341d824883aa7d721dc8f1728ca4a9b24616dfe83a06cb4cabc224b9498c32aa62a3e933b89d8d581aec934789924c8fa7c4985ca471f4f96d36a909927c234aad53163219641d5481b563a08f61dd46188fa068f4693e23d325592845c7c4fb2c50d234c98641abe2aad)
(k 7 10 0x32c3a92b41d1f20ecb4fae426c834f89b498839d49f5c8479064e5018fa0e936287723c659267d4cabc47cea40d1f8e842a7cc3266022646aa5c42b0e320c3a49442e60f412664aa92321372532d1a20c4d91f03136af11e515164dc7c8f8aa95632cb4c88085dc660e8193748e168f6192b41caf0404eb234dc7c8382aa647c98cf38cb2d3ead)))
(br 60
(br 165
(br 79
(k 7 11 0x86a4b171314350a21b1779a9c969014345392686c5eae08d4990d42a9de72b0a74290d40449c2c26e461d5275760917928215251d537231525ca4dfa3fc8b9adab1f0d6214e61311ed4e85798a911aa7499270eab941c1c9188fc8cff3ce324648cd4c8cbce0e1198fc8c4d51983bce1acb)
(br 85
(k 7 9 0x11718a80bfc216998191a40d5a13179a358aa703ac2c3eb553229c7d3143eb5526355221fea72065f46c1c4e64a1fa9b182a73a899234a4c944685b4d9d55a05f83a34b1a16494a746ab58a0ea2b5f292a6ca39ddab1f)
(br 73
(k 7 12 0x27e494d53f5573ce560eafd355258f8771a4b983aa47984da16c123e3f5fe86a4b2b404f34290d41d3f23a80a0eff152475fa3f6171f3a88bb042462e7fc1c98846c65fef362a9c22f3715262c7d820d71f6a93b42d532e60eaf)
(k 6 9 0x2a442cc53dabc23e7b8b81d4f71f8583e55b197fa6c1d481a167fbcd4ec307f2168bc7c6abfd5a0fecb22e7fa169b5787fb2d7610a7311d858ff42ea626303469ec1fc8697cff3dbcd4e99))))
(k 7 10 0x3fc3fd5a1532b6ac0c4fdfa2b5013ce4e29ccb7fc642469f2ad8227d9627de70d0752ad433cd4e202c13cc47b0c23d5ad59bc2c12eff11e1d5370b5683a9339d9ed521fa6a982af1fe85a9c8e8fd3aaa5262b42b646cb053bf616754f81d60685b0481a16d507ed25254d87ec8d0327240eae1d6870b53ab5571f))
(k 6 9 0x10d0436bea76188cab4a779c9c3a9e693c2c12e4695e49c8d65ab63a2b4f315a54b5456b2e32ff12e5495e16653a3616075608a76ac2cff498ff0609fa5b3ac2d3f1f)))))))
(br 85
(br 131
(br 102
(br 140
(k 6 8 0x46d3c4aa7c13e9529d3224485c04e31f023672a7529430ce4fc7d2b112a6106993f90120cde4051d8f91d2930120dfe77)
(k 7 12 0x1bc8a87f9287f94c0c9898a3789d2727120c8ba52f33fbd49c9223149114a23e714a8391fc7148ce4922443da3452885bd52213e494fef346ce4b21542fa343b9067f31442c8d2234353906629ec2c692234b123ec39c9c4f23cc81d7d0b0b14768679a166f14e3ccee419fc1554e41a7c9c93e1cc772563a85c7c8e9760b65f0fe7779b15332d))
(br 88
(k 7 11 0x8e9bc8ac0c3c90da89522a62af51179ca02454a918b398eabc9a8ad14c839391da8a2a22b0310644abdfa1c427daa891f46aa0d53411fa8886a9fa20e2a7d499390a9a9a7d010ce951aa8357c6493a2222f191aa628aa99202897e857c6449cfa994e853954653d4d5093a64ca7a9f4808be40cf353b14f32d)
(br 74
(k 7 11 0x555313148aa725488ece4f26f1435555262abc30e7e3785493b434edfe2a6221f47e952ff4989ca2a6727d332025693e4549a454a93bb0c8ea4e3e264d557c64419760fa9923e5793e491064f976557e87989f38c6430d3e79a253a31497176476925509f57de73110b57cbe5793f670bb1312fbcd8b593c89f40d1f2bd232d)
(k 7 13 0x10b3cc57ddc49a0242de66f0f38ca3aff07fc2c8d27d5b1ce664749cabe8d818c12b481865968717aa7488a5a7aa3442e5a46b15e65f0c518a3f5aa7d4c8ff08a6a9f53a404378bef31d5121eb0b354a0a7296a247aa5a714894c1cd0324d822227abcd034e8f340d5a28b113d4488be8fc0c93468858931de3a1565a992358aa7056c74fe57919475fe2bdaa2bd3e83))))
(br 143
(br 89
(k 7 13 0x27f390a09d552d515afd15a42eae488ca2451a4fd4557486a174b092bfe3aa912585846c2d11acce4a4a4aa1c0e822349196b04206c1a08fd236a9282c19c90b2828589946b052242cfd30602235414655b2108c87d9c99d017e85493b1d6a81f5322348b15632fd115459193fa755ab1152cd)
(br 77
(br 102
(k 5 8 0xf90228a2674a9e4a9048cb46785a222469f23223646677e8f90b1a4e724fc2e3699)
(br 74
(k 6 9 0x1191012024fc84f254a642449d8c8f2ad09c9e4912a6160f248c852d81b545647fab31da186740433c752651c33cb6060cf3147646fd)
(br 144
(k 6 10 0x304a91036090b6aa443f4d512325111a09d6863547581d1c0eb1b548d54884cb145493248b54f240c2fa4b4160ce4a09321849127632125a1c2d033cab4314be928eb01)
(br 67
(k 6 8 0x9d0674053a62bf43c8819653a4949f0f6a09d552d51191653a40c9185549606fd3cab47ca4a40c40d1b393388d4f92340d5a1ec818a57cd2e02c1)
(k 7 10 0x4468a96b54fd21699a46818a090b9ca364a0ce8d7cb043e50360a8a4dd237eab442cea19d016287a9ec80a7622569254443a9f21330b92ce4819f32d6a8ff2730d4448ea730308d2b6168092345e072515a7a9aa272ad62be5823141ed8b0111a6aa7c928811ed8aad09a2982089aad11b31339d5fb4b)))))
(br 83
(br 102
(k 5 7 0x4699cf2952c40ee73a18fd1230b498fd8190342c3c91afd1fa85c464699)
(br 88
(k 5 7 0x888819555a79071aaa5a2330119cda07398a644fa3b192a82234591ab42fb14f2fd)
(br 74
(k 6 11 0x8192330e329d20281a429c8ea4fa224855a790f28c9aa910ad3c839a64790e6670c33cab49f988990e69f2a84ec64890da2aa642f93e2868d56873339e63afd)
(k 7 10 0x8198ac1272a284692e4f955faad062ce5325683d4eb0b0eb4311d40532c56084fa74338a67518639891a349f2aab442d1d4cb15fb4b1121553225a992258230c2ac0cf54e842d03a09d4ad11a1ce169935522122c10ea991014cb141ce862358681ab4f321))))
(br 86
(k 6 7 0x1192642347cb158248d034ea1c30d1d155fa48d434ea543fd036090342cff207419090330c264c5a5c8dfa79)
(k 7 12 0x6a94d411827eb0c7e98303152608957ec8c1326aabc4ac6d5222c4aabdfa66903608314f28d1aa6287fc6642990316870b4cb34819fe9533ce43149533532206a91324e95279152956a86291a4e99c870ea48cff33a54cd7e8fd40cff18a469494dd4154a1d831d09554879217214c94748caca3a48d3a42d234c9945652a7b7e861c8451d236295251cc3a1a1d8301)))))
(br 89
(k 7 11 0x1fb3b4b45899a22a8d94979a4d2d3fc2c3364a8a87ed7cafd0c3fbce430307e9e69340e6e09179a4c335e7033f8f509d569194b45f79ac4cda7c5c889623f511668fd8b854a4d11121a4a22294cd96c042a5aa2a4cd88c66173f1e65685250392c858213256cec79a4e32ff)
(br 83
(br 155
(k 7 12 0xc580a174905899b4330e167e9431870b46e0279cb44050b14b0d262fd19a79b14de93216868796086088996a730b1393cc35e6f508ba664a51d177e9e619ac51213c8629e64aad18a90b043058a86bce9f03)
(br 161
(k 6 8 0x1034051919b2d2228c911183033ce9e6f1fa1e42aa74c1336229f216247012330b969271fb230da5d8c112a7939c2c8d9198589f0fe46cd88cfca59194a99a49606ff)
(k 7 11 0xfd42c6089f8bbd47e8fd8b86ac2cfd9fc6493a7f0d13b868933ce32ff13a7c89e99b237f88bd45271e66099a90b160624f110cd96c6c8db16023cc544c579c5dea1121753230488c84f258c8e1a2b4d544466a0220dff1b0a9c451796bce334f)))
(br 77
(k 7 12 0x60c4503182f54b44b4c1889ea9f24a8c8955789ec9606ff2228b99a4451b808d518b1781860a4c5064b037fd3c45c609ab478189321646e032d22e859aaf50795687b7e892a1a79152489431ecf3216ac0cfe1033f50d54b542a5aa20685a1b394758ac110b45d8242d036ad2c20680b1582314757e854932488f3036ac840cf0b475fa42d036aa555f37)
(k 7 12 0x18a96c050d19a6a98246e0246dfa1628ec050d79a4c486368b848ce4a945daa3151b2721fd530d79bd4314f6798629fa671ec6abccde51c2b4d590d7c569aa356be6713158a1a57c7aac419a3c93af5afd0486b5642f33fc0c8691b80a0612254c343d947a1c0daa18b4712c46d8a3ecf5faaf))))))
(br 140
(br 75
(br 121
(br 131
(k 5 7 0x125152d53c9635112519495214f3390a73c86186b17d3ebb4a89d14947a15632d)
(br 127
(k 5 7 0x58a145897293086c86763f521214908a5215629395a9c97a768d842ac442c8656b3)
(k 7 10 0x568855894e2c51efd12a215623f5394b54e27296ac51f1109f296021729f7eb2c17d62478952c496a1b5b5392d5990d11e2b4b94fbf59717049a0cfa21cb159858a1458cb51e1e4b11965d44ca94d59dc861a14e59b54951963e8b1599fc4c8f24a88512b2d58a3dfb3712d4794923e564b49ca5a855985ca74ad295962ec2c526831625c91f2b12d928359ddaa1f45542acdfb2f)))
(br 127
(k 7 11 0x29215541bf5399da36a714f9793b8dacc29c4c93e58a0cc32cd0a4bc90b54538a74593a62bf51b49cac1769cb0d0a172549e413a99a8916b1498569cc5da4c2a5aa58a0c2156266ace7707061ce46ac844989f61bf4f241c8aab45893e56bf5162b4d541caaa3a5693efd4e871404b916266a9c4c96249acc12a66a15224fb0e371f)
(br 131
(k 7 12 0x2a457d06b119a588d641880ca4b113a99998a90a52e65ab11527949cbc0b996a0ec6998cba9a7c4e88899642a7c4898a932c67232c9d19641926797e8b324421562bb27d9a122b309f5c9e44fa544fb34529aa4985caee762cd9ab196c5c1769d5c8d55484e9772f25e4b63f291225dced2a1072f47c34a3c7e879969c417c9da3d76855889f23e5889f5dcbc38a3e4e4bb42d7c10aa74888f5dced9ac3)
(br 126
(k 7 10 0x5d8a732d27230a732d264f88f32e4608558a3c4ed1ea761c9c9b841b0c9395895a029359cbc479962e4b105d95562b39689b48c42a0c53a4c56b2cf21665b10659a14930b94fb2d3b171155c93b538934ec4ec5d661eccb55c569628b2aa9d91821d2b011ab1d27d871f)
(k 7 12 0x17711354488f2cb8bcb447d9623ead08756d565e2b42155b1b58c5447c9f8da2211a42acc9927ca565b341298da222563e8f61847cdccb0cd0b130ec6799cc7e461622c5668524648cc6588a514a58b349d61a3c4f91f43ab410a7d0a9498eec54192347a3e0ab6559a641329d5c95a48c935289359b2e5f01)))))
(br 70
(br 121
(br 101
(k 7 11 0xbb83cbc0ba1ca7c3f838d57fd2c7b9621fef75287fa945394af748ce4589ee3c89f2c45287f48ace0f2d0a5af9ee2441ee45d4d4b56cc4296770d042d7e7657e5697acdff210554f93a598554c55a1559d9fe47a55624944fa5572fd)
(br 150
(k 7 11 0x8f12507d244e29292b074faec27485418792748547ac423e1616311938c506ba7ab6bb8b8792c60e4dc9f1265d9433150b5f2be444de8bd3deea726e8382fa15ee22e42ac44e9224945f42bde9e2744954a8510a4ca465eb3)
(br 136
(k 5 6 0x25491a66f714a2ccbaa9ca542ce47b90a1ee8ba9d2afd)
(br 157
(k 7 9 0x14a6aa745394a11e539e459c6d522c50b39166354afa161a544a9aa220eb6a7132354555493a0fe4f54f5356d0ab37fc842b4a9418a8cac276572715a549515dcdd1e12642cbc4990aff59898c8447aab271722a92134bfd4efd)
(k 6 10 0x9b937458beb308b0bef79c9faa7053d054b908b920e2e54e790ffb3a6ef71668b9c89ba962ccb92a4d72506b54b56a229cb324ab97e8771aa9c8b97ea9ca88f722e727eaceae93)))))
(br 126
(br 106
(k 4 7 0x106b30d2a90d620c8ba773732d0e2a52abb)
(br 74
(k 6 8 0x20c23d529308b23d5ac311f7f82ed1f110ffaa8734fc7e46991113fd3b41847aed1f32e464ac56c7d86871074f89f1a4cb478aac7c2eeaacb919114eccb418549ad2717)
(k 7 10 0x2cc27cd641966b91965689959a1c5d917569175cbdccd0c39da2e2b426676bb2a8a92ecad34a144ed1721c6691e995d842a0c61a2e4ca9c49a3d5223b3b10ecb5692f2767714e9593b1071747a4c4e93ecb5c93b1332f0cd9d932ff0cd49c5d6725)))
(br 131
(br 102
(k 6 9 0x196b123ca720c4289fa72cb7f8918bacc8ba1632dfebb14a5888359842ca4419233b5389d1fea75db0c8f91754e2222325255322ed0a20d969f)
(k 7 10 0x24a6aa4ccb1aabb24a6a8992b45db56760bb42bdc5da56baa91261671f14acb978997b87bc94419110f647ced7695295522647b98b310ce265ee910637ba950b390798e8a50c3539e67229461a9c2665eb34884e8a5c5cf2b94f842ac42c4fe47c2c2c51ec308558c5c23d3b2f12a8586b9794b8ba7d772d))
(br 127
(br 101
(k 7 10 0x58c9c928876aaec4c88bbdc87528a50997bacc52ac50b390a59c9061cc8348d5a434429ab3110a9149576122851aa2664b2b2ec2949948ce56721083aa9172653e48ca70658f93935a4c83589391391c48e53d55762ae8da729a90a92a4c9c84748a9566cd)
(k 6 9 0x2cd2b4e44bc41a9cb39d8b38fa64908a525e8dc844aaa63e2372124626cb329ebe41ce50aad12b5485396652a167211b5388346d673b0a74998659c7e42d5))
(br 133
(k 7 12 0x12f04caecad1329f398c6f71511254ecb5762a4859ccdc444854f888aecad978bb2b66e9b08d9376ad7d864dd1749a9c15b1baf8ad35488d0d1b9f842ab421e6ebb478ad0859bce65eb30296bf3927d0a10b39888b91cd2311b48acd326a91b0a5488c5244a542ce46a85bad92a53c855b1f)
(k 6 9 0x11b10a10b3965c5c539064bd6627cbb968a908329e6229d4a859c8a5186a720c8f89953a7c4aa4abb66c446a8bb27c928cb58885196915992535442966cb5dc5e5a17652aaacb09f52c459af9))))))
(br 121
(br 84
(k 6 9 0x99928c51fed5a88c51663ba15ef491aa4dc61cbc93a751b7e9518388526442ac41dc8246cd22ab55ff3b0b124a8da669cbdd0a23d2b11)
(k 7 11 0x1ee7fa144984b4d2f74cb1410ac324d3a18a9127497a1532b3065a55fa13ecb24d3ab91961dc85132127a1954694fb2e420e693cec4ac444a90ac312a4294365a7dfaad07fa5ad5314f218432c933c89da4cc2d514e47a5a1e526c57e91132d2d0c2950cb30b553a26e9388d9ee5f908c596d6430a4296862ce5324b4633ccc4a49390f2fd9d88b4ee5a7d2027b9fe14e4fd34459ef65575fa969a50ab1))
(br 127
(br 101
(k 6 9 0x10d4c41453ab924a334ca8a90ab315a2ccbb4eb544e8875682ea741753acd5ca7c9390d5697227566990da6690a4f8fd2428b9439d91d2a334aaa2a28ced1721d3a2748533532b1)
(br 87
(k 6 8 0x24cc304289d6ad9e5eb316230d5a2c5fa1446321dab4305d4e89f5690a05d9da744993ea96a89f30c54a4d2a4ed6307)
(k 7 11 0x2566722e7b13ab189da5c1c43b549383d926c5958aa98b2b1264ca56b39785694ec327cb1166990a92cd3277a18632642c527550cd9facc22c58b350b4383d24598f610ab38d89d2560e126711264e8f6fd2b4a1a0e4e63685588bb2cc46d9af90a92762a4a8a93358a4c51b42ac53213241d264eac4ad126a90854c8774eacc9088558a9dab3b)))
(br 139
(k 7 12 0x4c962cb125162853565af917615ed55492f2c49513e4c562859c8429769d2e49513a42ac65b070af4992a6a87b1624fa142733d57b54fa27c9316232d3e49a544fa1415e65d453b58952d5478ad13a27d5a65254276b12a4d6d5aa8ad2c41ee7aaf1624ca9d8a10ab110a9918a42a4d66fd)
(br 97
(k 7 11 0x3351b13a4295b27043abd5a12688a3e4e13a2ccb166a3c57ab65f0127629e4646c2752642a3e4e10e24ca32b2ce5efd091a5eaf21d5a4bdfa129a7c6d234be22f706acb53a2a52a27495215ee2159a2a44e8ad2a5aa5dcbc2a52a42a2ab115258976cd9d8912a49f0bb429334ed5e9d31842ac42151ead2a4455264293b57a74478855888f4e8fd4e5155786b54a54a307)
(br 145
(k 7 11 0x4446695e42a7c3362211e95214c58da4c49a229912f4853a2c50a2e4b166b2c1558dac52f8a8cb4459af91621bd324f8af438cb2b8b126497a75760cd37a22995393f25f2b058944999f8ae95e51256aea665f4f057a055d478d5988b12a49eabd8b3749bf41728f3f52623cad10ea1bf55e555392aab119a9ca7e22f7)
(br 151
(k 7 11 0x1eeaf23c5791e510bb83ced290a919ab17b8cb196b912a42c45769907732d11222b17ba1c0994a8af2cd0a62c6e0246c994dc4ccac549724cacdfa2ccb1cdc275723356259b2c3356254966595155ccadee262b90d54eacc8a899a88279b4d59dac44553a4552a4292d3f5156aabc48885256baa983a4c32e66a189d214cd455f27e88890a8f4adee3545c95329098b2d3a5490a6aa660e9f)
(k 6 10 0x4799649c9c498658b129d1e9393bf44e95a6a8af2a52a19454a547ea728525a7e952d50a91849da795e276bf155899b07)))))))))
(br 75
(br 150
(br 131
(k 7 11 0x12246acca507d4f9173cd4e45d2f30c32e2e9f5c9e479893bcd3e2145d9c48d3f5869514a294b38b9e606b1f5e6bb4f8bb1775f14f3517647c34a3d4f2761b345c8de0e2419febe4d42653e831065ca4cb32a27e98a474fd314f703978bb0e247c8531cd48f91f38883404bb47c9c4a90afd618fd1769a98acd1392ed1a1768f176b35cd462e4e48e91b5113e97895a935f47c9de6b1)
(br 143
(k 6 8 0x87132cd236b11aa2cd97170cb3563a196b918727315230311e0b362cbd3219ab965c04599725884cacc7c8959cac63a2cc930b397a46b11622c47b5cb0e0212365ae53efd)
(k 7 10 0x2aa47ac64f2b16265a4a888478b36abd5370d546abecb8bbe479a4e1e4952c62e314618b18ba3ccba7823d62f308f8b99611eb12cde6f5af9371aab332c132b3489e626cb3315772597c0c8d8b313eb98b84caec4cacc12b5f79a2e9cac48884f9e4952c62eb995bf41668d8998ed7de61969f0cd2c51ec317653895a3d62f39385da3c9b132294995cb2c4298a618c5236855882abf4c54cace5f01)))
(br 143
(k 7 11 0xa9196cd0b18a8ff4059a09f5cb341a48547ac5fa8b1257fa1a8885894e314a9819fe2e603639c8ff19701668992c4ad2e456be4a2c4501163397e9e44566a1628ac0d01445521454c69679172952c5fa9d)
(k 7 10 0x3343cc350123c419271b15a8085dc0d0d6aa6c4053131479a430d3785d9264dc065e0f258c350112a5893a12f3ce42bb3cc0d1f371e6404fd40c7ec5d1e24d0118a548874d89d0de7947c0c23d524d8aaa0c8f7ec465e2ec5493a9326c6a9037e8549fa90ac5e6a77fcac939f245521274909e6061e452c8493b36021e493c861a2b44fae5facb)))
(br 143
(br 101
(k 5 8 0xc2874fb048bb343c962668c19cbfc9c91e2c4ad43c0c33445d9a9f5c879569113e44ace562fd)
(br 83
(k 6 9 0xf74b4a910b40cff3c91158854c45ef390819e4ea10a2c6067b4c84ca142c68a8eaa6222c5f252c3c952953dc3d932b19cbf44e4f942e2224c8b23c4999dfacd)
(k 7 10 0x93182a51228ea7230526a90fd1ff3945ab43dd8212b1d0e69f548fd066a4ccf39588c14e4fd25e7bc94955684fbf4c140c49aa4858b17ece44e47ecad26cd5ca3c4f8429117bce41e4954cbf43e64ac1569391eec122e25532fd1328884999c9f7eb35729b)))
(br 149
(k 7 10 0x27d967d19a24dee8f0a7799399d85899a60ce44cc7596ff0f332e5232ea21e465ac68a12624d4ef30854cb2e430d19a94a721966f2c29ca3e420de831325ca6c2a493132bb90a3e5e13256952435314ea0c569729b1fa265964849d79a9dff0327224ebe23d522c4a90cd4fb2c9f8b927ea949a3ca7798a72e4478b12a5066594e13647cbd7355355fb11)
(br 134
(k 6 10 0x2a49b29ccb286444f350d4e27ca765d2c9b82bbe4ad2ed96871432a51e53996b12860bb2665d926a947bce6e35511093af9fef3539290f25d90a6aa659721)
(k 7 11 0xfd40c2ee2227e2b4bbabc45ee2652f858fd42c2967a9799b039ba3c669ee4453e2229997896983113f503a789340dfe9b0f24fc7ca067ed3e7a256ce3f5036689f4fdee2873d3dccd7fa9c668c145df223d2f818b927dfa29c3f6cebb17653b35fecb)))))))))))
(br 87
(br 131
(br 140
(br 97
(br 123
(k 7 10 0x14942d354342453542cea1539ca4420e72858689ba151113748cd44dd0a48c2c8a8759cd4d037109ca2a819788347e1a2ed391224eb266e3248325e374d092c55224553a1d441a95523249129ea1aa7150c9286d6326a6630773ec8799353aeaa50b29)
(br 151
(k 7 12 0x5754922ad513fb1bc412efd4e44b89d1d48564a1f15a98fd1772d455aa21e9cd249f9645293a489bc56a1e9ca15e33b1768aa7212224ccb390916492f15a98326a715115568913a90a52881152429452b397f92d455aa1a47d2447d9acb1a4c0ef399b94356d7b58d070b2ede34d0bba68529ab2d4ea2a274c50d6a5355e253c8ab55521bc48a5c832babb22a96b245dc3d0b29)
(br 172
(k 7 10 0x971aa58aec6294a4e89d5689d428951bdaaa90319ecc24945d488d54ecbb3c89ba1c5dcecc523e99a6e85830b24912ee766342cb44b93a12f3b8d91f2eca95583ca55aa50d3f7fbf46294a43d0a50c2b4859fc2c3a98a21ea1275aa5690f42ced0ef1)
(k 7 10 0x2544551e629e43eaa45a5119d8a99f887c56a69d0c6a98799688123e7285272244a99e443ea69d8a843676fb09ca9e76a9c3d0a42d5315a21d233b7889113b15216f155a8c46cf123eabbb84bbf4a91529d19287a7246cff41a15621fa8f29a9dc6c21e852ee5a7eb544cdfa244652ae73530a99f9fa3ecab9cbfd2b67))))
(br 85
(k 7 11 0x41b546aae449b14628629aa53999263541ed3a21aa96aaed06870bb4f878a3e16266a1aedaa951aa62820d76d5083255ab2d4e84aa5c338aa45cdabb7e841b5447b14955484acc44f9f44a89547ae487993538aac43f491326723262a7889da97393c62e13e48d349d18a1de2ac9a992d1233910162bc464c5616a323a0fa936482ae9f5dcb492abaa913f96bc45d95364c56161fac907b354ee29aee2f13)
(br 139
(br 120
(k 6 10 0x216b307b89aec2e4c548824696c5568a5a550d5d8ad1d48525454cfb40b1672930b320eaa4bd5a146b39ca9410ead598a58f7135db54518754184b697135d8418b9494caa314f969259fc4d669f)
(br 126
(k 6 10 0x8eacc7daec5c89cd4cb97d8c52e5394ba4c1469d928a344d8a1731328cd24dc4e9726f2729397b2442a724e9fe5ca7c4b9062ecc94e50a4e4c962ac42ccb11522a69b13648a94192f4cd2ed5)
(k 7 11 0x354b13242ce3a64d2c9709f2c85518e966a962bb16617286ab4d54190d99aa42663a64885324b1265763244fa5c6289f4a89f42aee5212e9f3244aaed7220cc91e464a144cca741966970553152e20d3a3caedab2d059aa68110632cc53cc3449bfcb9a58c509158d66246a6812a68f266b2ae65e2e54609720d1ea90c54b88f648ff41a156339)))
(br 127
(br 88
(k 5 8 0xc94e49c92e9322a9c9fa08b6a8bb150ba9fbf423ca94a94a42ce67683)
(k 7 12 0x598d541aa44f8836abc41073b4dec6a1bf43187890aa1a7d061ab3b54c9ca76fb276831fa4fc9f78d6526950c92e465d4cc622ac905d4e8878a9e2d52169f418831f6950834aae412b5378b15274b1156480d6f165d4cc622a5490ac922a9c82b485309729fae8612e67f63418c511eb90a63c58b53498a90bba8bf4aa842a0ccb21c24d065db1c549d83a94a42a0c97b186ba9ce5672f))
(br 133
(br 120
(k 7 9 0x13b20c4c9264f89927d464dc41cfd0f592a64189f54d2651880a649f15a2861a2ee9dce54a8759d2c5c8b9498872e54641cbc49932264de1174d5950e9785da649fa7e62294d52641f4a5a690a4ca7e5b13)
(k 7 11 0x5893ebb13a53881274d589acc1862a4e9524f88528d4a4548aaa5aa1669d10f0d13a42ac44a83f18d621530d43b557623d3f2cc8aac44d50d8a952b8a7c54b5572830d5549223dc519421dd228123c47942d54286ac5424c91409724551ef73a820d3a214d5498a92748547ac4968a9a16728aa8e7613aa30853565a4d437d4e2b130752a65f9a859cdc98a6f532a6b98abdd32c9))
(br 151
(br 73
(k 7 12 0x23d29274254759c976b92ce9f858d0b2915a54b55664c49aaecd55ca0c272ad26566948c54093a4b4c56a8ad1fa6535572971aa9f93e2e5664e4a90f62728532bf43aa445c91e44cb959c56a6c90952727529976146568819ca458af1)
(br 79
(k 7 10 0x1153f47ea2a991524b8cb8a8c9a6a74254c63a8952448a92e9d4cae40f2635d952968a925cbb7e85cacc834d41526b1e533538ab5432ea61fcbb89bc47883daa4f1a489519642a0cb32b642c4c42cceba3c51519259a16a729)
(k 7 11 0xf706b4eb2ca98bb17283a6ac444de25c87bd0c3f977139b8632e431b2d3a9903f8d65328ea644c89a74b91fa9c9523ad4e9a4cc3baa65cc4c5ca8d322baa94b4216a71594b2432ca36492e41815b435da0c1dd77131637b8fe5dace6e0972ed220c548b250b2d2921ec41a3ebaa90852759715948bb0f6a57891f4cc7e9e265aec7e9e2651fb411069ac55aa87)))
(br 157
(k 7 12 0x1e2c53545da3a3c5aa950de23d92a32025d8255724e9ab3f18d0631447a141fb5592b10b3a5959948bb18aa90a58e8833dce43d8ad34c561a2ca931ede24b5153f49ca2b0d5884ccb320e7e20e1aa921e41885648795dcb42a5064bbf4418830da308a554ace97150b35690613a3e92b755dbc5aa87)
(k 6 9 0x1e45c9e27d25464a144c6265c8f7599d44553f92a62325399ad34788f722a42a8d9244d9644d333dd66990f1518a93c42cd42274856492e87c5626455ef29))))))))
(br 120
(br 137
(br 133
(k 6 9 0x18a6a83790b4714352d335d15a4f82fa64851d593538acc45c9492e53e31495524b9172995d8b912a52d26020aa3ea14d5315932d)
(k 7 12 0x2b53f311fa5488931557250de4fca421c992ac2144b906591bd3efd98859ae450aa420e82266e6fd1527e8c962aae4a27c6a8de2847d4faa4c594d1c1a47b27e9f166a9166fd192c59285d93f4f9aafd3165a28aa9146c594c5c1acf62e4991264c96427d966fa882c943254555224c4b9061ac9364a144c92650d315e86b649bdfa10e25cf649a144952d48a1e808a311293649bd8b2f))
(br 151
(br 133
(k 6 8 0x4e40ee35d2d4649cb40de6b518556c72d41c5c61906186519dd9228c8330c98b266a192a317264a0e2f15)
(br 98
(k 6 8 0x21cc90ad32546255633249bce5271743c6189312e87b0d521223dc0e5222428cee28d1243d4b35a459325)
(br 126
(k 6 10 0xb9b18a324d932d0833f976524d61064ad5527390bb2e52608f5cd4440d77694c98664c944c84aa657a618bd27c935c83ba4449ae593150bd125649ee063244f992fb518971929cbed271f)
(k 7 12 0x43d593ca749521ebd035d2d0f51915a990fa1a6492a3e5d926b91064551722a8bd2d4645c2e6822e4c93dc960621e0754e9333164c946599315a98fb1554050f4e90e64a8c879923262b539a8c94050f1065d9925cc56867f155155819870f47e5217283172931221746b3dc0c1dcb21a54254cd6c3929432868324ca9b0e2aa9))))
(br 81
(br 133
(k 7 11 0x23f391726483c922952e42447dad97d564e4c92871b41cd45c8c56491721d0612279224c92e5572d04ace63e18a42cc42555641cd63646c6292aab22ea3a0e5b5914e5c906435318f9318a8b9324314ee5993f1f14940883244a735c5e5b4b)
(br 98
(k 6 9 0x9137879225921932543cec948f24952944992ab0894a43dce5225688924a6964c5c27739276a3cb4854d63622448b264a0de9122487a1652c3)
(k 7 11 0xa9a7c4293a3eb0ca389f3262f4b13a27cb9404fa4aaac274b329227e027d2568e61c3c879922629ac6d3e4b51b4a410636a5cd45e9153e94aaba385e8631854a4e8bd64aac8099256a1e7620cad2a64b6969f32453c59d2d3e64cd62e7f2360c99ac6ea630c9aa3e4c62a2764aaba39352631518655c942e4c93dc7e76193251921ac7f51d3f2d1224f9933507dd3d3ea9ce62efd)))
(br 74
(k 6 9 0x930c618dfe3f45da650e1ff012ed266926a1fcc526aa5aa64a968932ae52d5126a98832a6639a89354dfa9f055c6d2d456864c4989ac9889f96d652646d152b25ccb5070b)
(br 67
(k 7 11 0x1529aca4818fd3150d348834f86b0a19bacc52a0e171711e598ca324ad2690f538fd272c5277350b39cc2e023f5971f117818a129566a184f9265e992b308508564a444fa6566639a886cd443481966778b8419a4d59d93ba0c95522031f21b174958a24c2965a354ad8aa0c8f88924541132a5969318aace174b)
(k 6 10 0x32e631513a628fe35c96a66312d15325354c555c0c45525355564d53e1925ccd4a98b896c5e16830fa20c639a93505d5cc9552455532e6160a71ae4b533ed8a93))))))
(br 100
(br 126
(br 160
(k 6 9 0x4b41942073797d55231505ebdca307d55c4e6b1b044cfb3522658b54a9a7ec555953314d518aa39dc7440e762073727e59bfe5e0ea27c972457b532ae2618c87122bd14262aad4725)
(k 7 11 0x979471744c9bc54518ff3565e13b2f7d9139bc74acc945c97a0871acaabb4e8aca764a42899284b96acb48f89d2ac62cde3a2ac51a7497cde4a44cbb13b250974091ec526e8da165b0124a628c555972162ff14658aaeaa2771d4bc559155cc5df645d253dc126c58b9538acbe6f39))
(br 84
(br 138
(k 6 11 0xd73347421cee41932ab1ee8f3fc9bb544c91e6a9434283dc0cb32e89d264852869ab562623cd57bca45990652d5a5588547ce45682eb552341)
(k 7 12 0x314a0b550f1d0b6b54c59796d7bca41327d2b4f531452e7697b563a43c873dc7a98b131747b8ba8f0f744e6a9905d21e870ee21d66359066f979eed5948ab0ba47b14ad0a0a1ca09ae961e475174599065597b541ecd61ad0e1763a9d92d446188f9788f7b8f53163a15647a1e4b39))
(br 98
(k 6 10 0x51ca451c9428e5214729ad8870c661a3c7b9b88711ea392a442ad46479aa2271b0ef3728c3dc879ba4a8f10324ac33bb552212f3dcef3709328e1628d868bc6c21e4a8089330e6e8f28294b550b2d)
(br 133
(br 138
(br 160
(k 5 7 0x912e48f0915c89151af4ae8a3a995392a749d93b27c8f3cab45e8913a8a30a3a9a44aa85)
(k 7 11 0x13324a2ce6a1aa6b2cca199d2d2d08f588b3286267bcdc568d54883dcc649cdd0a1539bc4ca3831a666ef726f2f52c4654547166898b32baa998def371534e9720c64fd4cd644c429223c98c55972b7a8cee2a6812e4d559d2c7b311465697250d2f186f7156a33b9062b455a8c8e3fcd610a4cbdc5ca8d663dcb12151f39))
(k 6 8 0xa5c740ba771ae972515328e4a1472542ce423c5da65ea123255e8bb22e5dc953a2445d8ee9d6a92523c4e91f37083519ef1b099a4b550b2d))
(br 63
(br 168
(k 7 10 0x93979ee3a8b96aa443563a28c6b9292908332dab1d22e196418f67597c96069d1225085ccbd3204fcbcb1419748b90397947254e86b13e2ccde439272f13e23d26f70935c9421951eb16a8872768ba8cf710fa99aa9b8a35ccbd5b15)
(k 7 10 0x4a51d13b1eb2f428f74bd49122b96acb40f72f818b13dea659c58946ab0d5b3a7d06355290916a8a356d047f8b1a9ce57227c5bd5351962ab09f58bfe931513a6a87d22ef54282e65e7b8555e8ea9109f948a392a16720eb390ea9909a3dca32c48732a1427d0659aa62acee5cb54978937b84e9728798d463553743ab62b35))
(k 7 10 0x12544d1b0c3359770f0fa3a88f4a50b39089a44fa1f44511d5d8d4d54e91b4ec94b0c6ac5d0b2d13244c931ad22244995e8993a88e89f32a6444ceed54e8831a4598d641887ca54132a44a98f79b8d5a5cc50a13a8721ea31534fc4d5b15))))))
(br 125
(br 126
(k 7 9 0x2733b049ae6732f12d1533561c6c1523ccd5862c49110e61ab461963399dc5450d536189ca8c9cac67610e2752d5153349079a99534793b21ca9a64cb3997c745d8a2cd4429772d4f8478ca4ecbc958e85c957592a624d732f1565c88541ac67317)
(br 98
(k 6 9 0x434608ab54c7424e1a0798ea065e4344dcf31d61832a4e2e28c8eac49555ce430d0a21e9ca14c19788510e49986915184993961a152b29)
(br 84
(k 7 12 0x505170515068713e618f643a8a9d2e65f112228b93954676a09532c44395741176619e66b1507faccc34387b1268f272ff9791514b39588ab30d394ac745098624cab30d2a2948e8859caa29327c9c98243d3942b0e5e2a69327c60943144a142b0def29)
(k 7 9 0x4ec1731187a3b2f0952c62aff23a1848baec859683a8935692a911062c4ca859c89f14658c5c4a88358bfcab0a38b8a1d9dfea99e62b350bb4b62e45e1a3dc9525e9d0f73ab065212a912069d1ea3ab063a10f3b1324a93926562ff12a518b958c5e2b51))))
(br 135
(br 98
(k 6 10 0x1394052d475291394091e6aa532f09290a6acb4f2355522764a90e58a149b9678daa6799c8a9214a394b0c6a858a8e72112a344d821256ad2cb111d496820df5394c4d52ab)
(br 84
(k 7 11 0xb12e494a3a58850ca5aa1068f22a2ec830fe2eace82d597a1c97aa6143254bd29898b94a45ccbd069f162167297b84ee824ed5394bdcb186897d0486925a0a1c9a945889114287b1ee8321d5b3b25e7b8a142ca53a4bc8fa2a92bdc21e4a1438aa1e5f1106b9792a052d76aa4ee1a83122a17bca5aac32868190620c41c0cc3438d530d2a20d621fc2c9354a4fa4a52550d1e26ab)
(br 63
(k 7 9 0xbd2844551651a06355662ce5e87226525295983b98c609539ca2aa33c8c11727525a2766abd0d54e98244d0b290b95ea532f41a7c2864a588b18193b09d92d4c6097a4ecd546276a3418a3a8c8f04ea2ab1a3a0e864d52924a9485922a7d9ad1e26ab)
(k 6 9 0x4ed0eb316223d2ac30bd97821583474f8850b234da494929969858683095489294e9326088aa563e25576ab22a28c7bd4e721ad820d527506f747ca99ad86405474bc92b0d7679))))
(br 85
(br 150
(br 98
(k 5 7 0x4045dca47e9828911260819e168ea5447ac4f339)
(br 133
(k 7 11 0x3046aae426a52b0692ac97261048a925d27cf24493228d731510649852a0d0e30d2a0c21f4be0c6b947d6c4a89f5cd0c9f977a1a0d460b92a9f46511e1f5065cc549558ce43048f354f227c8f4c8b144c47a5572bb)
(k 7 11 0x404b9172b1106809723d4d558d1c28d136089f2c4d55cd444388aae56228f494048aae546898790f2bd27452461c04b9518994e562899f44e86aca4b948939354f29531cd458a2617aa30553eac461a86959c851a26652832523a95172d581889ae576fd)))
(br 160
(br 137
(k 6 9 0x1fc62c748a8c1a88b93066a182897e87d14325077a1942d51253c90ec1548c11424752544aa58b47092a7d82172c15d8c131525548a98a93b9eca32e62b0b)
(k 7 12 0x10314c5ca22831725491d62b548590b9290324c838eb040eaa940cee1aa49582a94189111f391038e89ace50392b0440d1240e4afd081875619de3a28e830eec340e4aa9aca1c608a39fc8fa3a9285f20c41c95830b3f4c59c8fd8181f4835e9e4890fe85a8eb98aa8ca885f23cc535552224a903cce4a962c75fa1768f23b3726a2ec9f859fa5497c14688c2cfd3c86d1f552830d53fa1636ae62ab1))
(k 7 12 0x4e44e64a4e63aa911740c9cd4e4a8ebf46a986858fd4e62e4cc3bb0c7ec0e4a186778ea1c3048198b0115262a8ea995385ce64a0b93c9ecd58a8c50eea9254609432a4c59c9e63b4b2723f5398b8fd4e63a2e45da3b491168185f8baa7398aac48a9159888a9ecd594898a524a4ef47253175da0215277054a24f2c1314456165498a7ea863b13)))
(br 80
(br 150
(k 7 10 0x48a1c949aa9f0609ab1d439290c24565ed54f858d3cbb1826aa7e2f5118620d1e2c45da648e8c326577499b9598d83cd64990798ed25ab0b04f986972ecca5252a224995250a097a5e3b496abf46a88e9767923a89618d50a348b0e52c5)
(k 7 10 0x304439ff1524a2ee520f2d5176998ad4486a4a4342eea32510f1d60889264898d5265ef498ac2c60b1421a8e9d4ad599133dcf647408586b550f292528e95340cd58acbc3562a21448b5652f761aa45263a1eebb4c93147562fd))
(k 7 12 0x44d01599628507932af417c8344d3e5da3a13e994a6029d0d523d86951624a8f2b910e40c8da7e8e24c2f5668123c59c89da6028ea765e27d398b88f2743cc6d862927909f59a65aa1074724a0f649c06272f13e9cc5d72fd09ca048f4a65e8b8b12244ed4d273358d9e442ca5864a5aac5))))))))
(br 123
(br 100
(br 126
(br 137
(k 7 9 0x12d0584bf1bafcd45066a106850fa9d35643470d59081f53a6aa6e8596c2c6aa661467da74d59a8d596c5c498993d93526f15515024b5355148aa6a2168b414e9724d4a6d041f4a150ec20ea919ec85ab23)
(br 125
(k 6 10 0xbd0c5548c0cd50b2111b18a3a8752650b532e65e20cb991c641871f9d827e868312615cf7372a64fae64715232486769e8a2d266a23c1968a8aae67317)
(k 7 11 0x4bd3b26e65cd430d969bc845189724ca3a4848e8a6ace5721bc9765c5c4dc5562eb99ca424ec5cd7c9dcde931524610b2f45c4bd071b25eff2e56646c25ec350e92ff22ab98f88310eb309318d1e57c8741c8c5349cd0cf614c6347840922c50c68512275598349d45492e48b1431a1506ff9b842c6c8f8752166eff26642c5d9719)))
(br 101
(k 6 11 0xa5c4dab1706184eb0df73525e3549d619ff438a9fc3da2a22a9111b4a62a851538aa75862744bd37a981ac8f596a6919ca146194331891265664bc244ea3193337a9c55fe4b5391394298e2f19)
(br 106
(k 7 11 0x13796c2c30e1e8b8246a3478a330cef352a62b1f01ed06614e92d1063bc850a48c838a94914b3bcc450a632d07b5088b1de87218584293150828cde3d90e852ed2321629411432906b13e83a1a3651d0b48cf60ba42cf4c548c855313)
(br 86
(k 7 10 0x26e26eb320dfe4e88f0c30ea93ab9133dc6c9ba72ff54c6446cff59a6e18aff8f861cddf6214a913f1b89c842ce6e5c9372e6864ed177da16272fb237135488dc2d2f54c9d0ea21d4d4291b549a48d89bacc837f93a5508b3a9324f86149ae63315)
(br 141
(k 7 11 0x2329d122c518b391723ed134ec542766a4e4751724893b158c88a9d4f5859153d5521fe834dd8a8f0f554a3285859cbc59c2e6e0b385c557226a4d62a54a7e269908ca5c464c70f598c37d827aff59c647aa2efb4188ca16932162b30b969ea83093858614f586b3186fb9b8464b320cc62848354a7e2685)
(k 6 10 0x48c93126b98ac7c5485f2e632fb1722e5378588abfd52b31f68c818b217dc3d0b11e96c650a167191731f8a8409731f1358f9f685a328531672a3))))))
(br 125
(br 97
(k 7 11 0x4ec8460ca49c8758da530d12b1109cc6d0a518a99e55a1226527597152422731b86b144ed2988850d0c295832986824a2a869d42850a60ca636a9091a5e955699686850d06ad4e46592a2b48e62d344192a42848ce596758d8a315387a2a10faec6d528512d4548548b2e5319139a2a2a8c8a90a991c55194e91515a4887942d64454853ac64505353aaa636fd)
(br 79
(k 7 11 0xbb20c8d8ad97acc45572a308dc65394bd5a2b5394557222e9498485609fc428b34c95a215822b4c15ca6c4c9820eac15caa489a2e2543dc4ea650c464bb2a6ab2f4e8419d48c9534cacc4aaf6360bf1b1154c97b230bd88a332f27297c5d72fd)
(br 73
(k 6 9 0xc12e4889177e91143454c5d828308f5493210a8ba6ca9608950a9609d573390ca4d8b91a45c8fe657e8308d283548a9a2e2765eb98cab447847aa62e0ea0ea3cae553114665ebb)
(k 7 9 0x32d628317a589722c5062732f48a8c608bb5e9172ed6226c5ca44bb4cc8c44519aa91928c88a33539ca1e31456af646524cb13156c4c8c98a31562838b9ec459962b5464188cab5111573b89ccdd16fd918fd2a45dc64519670f9789921aad15a41a8c4e68afd1facb1fa54a3e2e87))))
(br 80
(br 79
(k 6 11 0x304d506aa6e461aaa90d535bf5871f2227e854c9454ca42a49b6ac8d831309b236634b4ab87f18c83a1a5e04941a1e638dc650a21454d0b197e831a1582b3)
(br 97
(k 7 10 0x22ad53043ba9c6093756acc8da468fbf446cd5968a3a1e56c6cd59091f7eb1459d0f23694ace4a495298688da1a949ab0f8f921242ad24a86b043b9254549da8294c3506d59baa447dfa18cfd2ec18e370f428915189ba0c3fd2f0ef37419d44566e87568ff2743a9fa252a9c549ba14c6910ea43ab59719)
(k 7 13 0x2464a8f0f9464c68523262ab4a99fe1179290a9131b2c106c57ca52c10b39b84298c2426342c2cc18795a0f6fd26c4d996635da648d9fa22f1965a1e227111178cb2c2749521632fd5dac462a6e4d99642c89a6f2310b9ba1c89a5a0c59e8c24f18a779b9ec7e917609114950d54d550618a6598c47c20e773722f1362917659ec226c532e6e8748844d8a8724323568850f521506a91527cb161ed5)))
(br 75
(br 140
(k 7 14 0x4e98afd1662cea6436722a689a4697a6ebb26e2c5ff397e831a7c4188f954c55386331566c38da1418d1758a3c0fab913797acd2623647e5eb34fab4246a9c4d7626b1b25a9a94b928b99c91f172a6ff0ff245524de420ab37243252e62a172559c80be8531d6e1f2f59a64599392962e2949d08aca54a3aa4586cb)
(k 7 10 0x5ebf44d91e3f49bb39eb150c59ca224d62a2ba29cb9a6ce45693729cf647d55fb1f22215a5328e7b7ec4c2463e898172918bb5536628c327c5391e6596717097c6d3f1f08dd7c428f7534fc4dfb2d2265991e1538da5eb34c9aa0f6bd4d8ad25e9910d29d86d55482ce727cb0c8f10ead053b0e7213741b0d527cb558b0f))
(br 135
(br 60
(k 7 12 0x45c2723d519173d90e61a9c4393e6187fa6c8f4c8ff5e86327c9930e3226443a3dea27cff86d0c5e8c60c63d90ed54183d5aa6098c42a2ca761cdc31946314b935646354a761c7c929216a81de868dcd40ef439086326ca992d1c2e64a242a96ac8d3f13)
(k 7 12 0x4794656c548588b9fe638ca143fd0b8d8f64451ea9152c52524290d9c897a2e8f54b044294688ac42b48584e98e868ca15660b992a1b4344d829f09eacc96a773708dacd52a19298cc450a28e9aa770d02466b43afc655a10a54acc9bbd4a19414a5530d60b0c2a62e314a7aa64a45d3b869392e443aa490c34f5a18f54ec58d7392bfd0b12f5c5294ecc6454852529daa516c39b83daa45055262c8e26d5))
(k 7 12 0x56cdd6725e8d91e6345c9791eb913a46d0a29e9bc2c152514de171b26f2f56acc42e725493928c8bab47f89342c639ca15661ec9d0f658d4b4e48531bfc42a731765a9465845c2d23a690e23ccb42c47c8cc63f539266cb8bac45184eab452830dc53a8559a7c434ff1671b4dd0a0b3146bf1b0511154e56675a1bfc97a6a18a3b944458ee7542cdd5a434ff2be9ba524ddfe9510aa526e4446159a7596c3))))))
(br 139
(br 125
(br 126
(br 156
(k 7 12 0xd3081378ae5cb244a9729315a1d5324dd2b1d0cb3a92a42a7c478cb23e6e454955cac4314a7a0c6297e5e9e9621928312749788c92c51e2c4a99921e4448f2652058a58a4e6e0ca9acbcb15c8fc0ae879b97218b370f12058a832e5262e53e1549bb156259)
(br 142
(k 6 9 0x4bc78cd44859232e333b243370a9a2a5a515219d84fd144c9923a92a8f1266493e9d978a9126974566f49)
(br 100
(k 6 9 0x204992269d02fa7e8a852a427d46236a8a8c41b4e5ef11e29d9631527a97c6423648aa4bb2b6f19a89315cb129b2f62858ceca4cde2b21)
(br 93
(k 6 10 0x11948410a991024aa4c6590a4aa7cb1a7cb4514b9a78a7a55e33525a265492b865a1cd2264699096337106a9a072f)
(k 7 10 0x1e24f632930952a67a27495968f19aa7c2333b4de422b2bd214c59682f6c2f19a890a6abd07b9ba1d5a1e3210d64a90b2d14978cd53f6325e4bd3e0a93a92b3d0954bcb4274be4a91b41849a0c9f5ccbe224bd2d172a98c8832a64fa54a7a6a9da8c419a6174359268312a5ca7e5a8ccbde355)))))
(br 105
(br 101
(k 6 9 0x8a851a16725722a13b4b456aa13b4b2a7158e891214b10871ed2242a9672214a9c55926b0de0949023ace4cf4b4f8ad2749ca2a90a64b1094d2cd658a94f71f)
(k 7 11 0x10f0aeb326e89b24244859491d43c42b253a06b5ea0d1d10a62b25e21928512b2913b41c3452841a958a3e4c564bc672a31624192a255321622c5064aa6f393250b1b09d23e854f8275075543d7b110c99c93922a265e2bd3d8649fc4ac7d3e484952323495264a0d26ad))
(br 98
(k 7 10 0x2c4c9083255379ca4c3250a124854890f11248522c9788853c63612a67162831494490ac912664a4672a31e214a49c6c49b264224c528f110a6549cde72ad041c851328d5625e8d8f259cdc56a3b1323a2ae725f15a4e502475398da0d26c1)
(br 84
(k 6 11 0x41bfc3d9268f2e45985f2551e44de228af1193211e25cc655b2f058d5d2f1ed3a55858a0d1e455392ac3da7d73111065984a95ab9325271b0f61ec755591320d3e2e51b08f9ca14ad4994ac1)
(br 77
(k 7 12 0x1924f8b920c9549ab420d0f5e89d648791033a92d7aa444e5028507b81972516262ecaaaf52af14c9394842aa7525526f156cbc28cb33f937254ae12b3909d26563150ea4abc44dd928549c6cb6828d7a58a75064b62622a81274ab4a89d25a795cc444c95a2ed7a264ab15640af5ea1069f24d0ac1)
(k 7 12 0x5992e992142cd32bb96a4278cbc20d2e42977111726590619687598b951ce4194c94989f4185150ac9064995e21b62ab951887a72b90f13290ac9093648952451324d769928a294859c9192ecc99091d465e2ad978a30f15ca4cb31ea12a919c8b18a8a3255e3518d842ce6223d43c8f1899d5827f))))))
(br 137
(br 120
(br 126
(k 6 10 0x15129b2f0bba8cdca2a6f1d0c53d8c59fc843242ad8a59d4c64966770f659ae67f250b3166a324a4a8aab9132608955cdc53e1aa3dc64991427712ab95d8958e9250ee51a14d5315932d)
(k 7 11 0x1450a928a9b5d9455ca64ad129a2a5ac913f5153256c741ed766489b21a59aa6a6474c93b9195c8c534c629a6106b93dcfc26cc54b9a72f5691926c5ad3e64b4c5688924592c551c948680f3454fa15254d855e8b0d0f697c95524b61624c41976ab62b043da5e4bc7b54864cb464c852962864d14a294d5165251662c5465f24bd1d4c428f6553663210c92ecb616d5))
(br 126
(br 100
(k 7 14 0x23b5f48c51aac9aae49aa7ad525e3389765cdc9aa4a19642b4c65a28656a8629e43385ea6e5e65a04a29f49692da2a16a62acd59e820cd33e68a855189aa0c7d5c8942153d1966e1a6852ec50a8d3a4f491a8daa1ac7d5c8fc09242c650228af924b5309f659f28c9dd3a25a9ec6428597216a97259)
(k 7 12 0x2447d316434724262aed1d156588cb245aa5263aa1121a38835d84ca7a9a98b214b9111ab2150c8c29255c7606524b92931d4b888a64b92aca15dcb42753e7c815e8a9d88862997474752ed326e6a86a9acad549334752e4f52d0971665e99a74314f665cdcb90f6d52ad7719))
(k 7 11 0x1193252532c929034355aa91963e5aa1aa355f29b919253e59228c9293e64a15a6324ad0a10d681b2652d544553451456a862a16a525298aeaa2b566e4a45dc34f94747cc8d56c1192558bb08551b25aa314a132c285aa2ac79284a988c8dea32c315aac981c84324bb928ab6091d2ec42922c96a86aa6d0b0856ab14ab25cbb1466588509b3150b296ab25ea0d550956494cb122d564a6c608c96ab16072d)))
(br 143
(br 100
(br 101
(k 6 9 0x90c642c67290a2ad3232f91214e4c61d4d537c0c818f927c9995c3c90a48b567a3564227a8a89b9cc8d031364e90ad3588429bcd31f29cc8d46fd)
(br 126
(k 7 12 0x48490a3c4d6424846712659cbc1a62a8f9b8819a72fa492116669cbe4b69166818b31668f9089bace5e7713b5992d998ad215a61334d966ff34c35672919b848accd32732392cf46a88f5884b8bab30fa3295a9397ae40be50d8d3b3788f558a29e3634eda6085245aa789bcabad89d2ac2ac9db4cf29cd148e9222b68af19292528af10a29b5235e865245ab392921b5239cc5572a3)
(k 7 11 0x1372e43c6167c972a31521eb2d8588abe5032e55a42d031e35b1eaa2a2ab951cbc4e521858f912162a5f0342c4fa16d3568c51e2f9042a4e7290c2d1e3c4ab3e42ae5b0b51c942473d12d2e8f2b94d92f12e4cce478a7c215364f91e5d0ff8c98a54a1d6610a48b148c98af9161909e210a489bcab9cc2d46d5)))
(br 105
(k 7 11 0x12192c2c4f853c352112a97bc6164dc95243257fab49282cca79cbc616a34442b49fa48aca541a53f497885894745146919c84aaac9e9469b6289128c51a6451a7d6628c51a4cb153bf452e2a52e422941e6969f0f242a76b19c84a93b2309f0814fa14959cac5facb)
(br 120
(br 81
(k 6 8 0x4e45e9aa9b21b190de55939435220873cbe55ac525a4b496d565e296ad245aa18253d2c5c8852454e6f2ae730b2929aa724d43cce54e12b1d27c913792d4d5399188151d56fd)
(k 7 12 0x1393f45498a4dd2c4bc8eb04d5858d56282e68aa4a732f17b217e8d506f97af5360959ca3d5703139514917e8ad62853a1d2f60856a540de4bbf4a9358752b5372f5ca4c9c89912e917e862b049b94ed5496962b44953efd10ed50879ca3e42b3))
(br 85
(k 7 10 0x304474a6fd139299fb2340c3f5234fa8c1727b26681a46677e8a4a429c9e43daa4489033cae5aa48d0319d2160a6c6a9fa60851bf4c18e8f9253030ea519525892afd1239287921e6ec11aa5190b3f52a58ae6728f)
(br 80
(k 6 12 0x6abf46096248daac50a49833d484f64c93e58a6c25a7e92256b558aa31aa5489b9ab2d8589f355377e9213546abf632b30589aa63819218c8912331d2c410ab191a7dfacb)
(k 7 10 0x1154e45e9629b13e0f27b6aaa4354f99cb140b9a2cf6220cb4f8796acf419d72b19cbf49a89c922d56284768a811628f0b332d3e9d081a46727cb546a92a32cb34f85892a6ac0e72b97ecb42cdaa65849967397f8354b19cc8c5ca4c6a937354cb43acdfb19))))))
(br 101
(k 7 11 0x818793d891aec9f0f23fd3ad50b19bc3542242ff079318df0307d0c68596a2af564a6c508a1919030913a89142cf423d0a4ea8d2164bf4529aa2ecc94293908564c85fe54d332c43293d3a95942b244289d5d89d215922552e25d42d57ec644f96227264a14ae4089d06b328ae4eb244ec65fa264c92aaa388aa8a85648599cd9c8aa7337465fe2749ca941e44f94e859cac61ad3)
(br 155
(br 71
(br 88
(k 5 8 0x216724750f325eb1b0b9a0e727f939869217ab540c685649760fa6292a4297e72fd)
(br 67
(k 6 10 0x3192641c2cfd10656aa45590b2a47e8611a5536921a8c9fa54cf506bb0c63c526244a91523cce4929aa9c98454a733d41b144e4a98c86578acc18a54b55fe7a8c57c8a9244d521491c95fac9)
(k 7 14 0x20c3f52d8c89b9c9ecc924a6a9827e9525d8a941a0626c548b28340e72ab0c18e9253f59231464a1672930c9498630c6991e293324bb2f1662ca6ace4b987b3542b52652d96c61e4c9a9c95fe1569b0f2a91129c8933cb1606176990bb2b51d78a4c5daac629aa54e4ac97e8bb43deb210c65282ba65761ff393f47e98a3e5594bc795cbc5262428a95325152d50771e5523fe3262ce45d8439cbf55695)))
(br 89
(k 6 8 0x1253544c926fd46c499a63554215242d326f64cbc42e723e50b92925304d51a6509e30b10b9c91d35632fdb58a12a565182892727c8a8d8d397ec665e87)
(br 77
(k 7 10 0x8cb5539173251fa18b396acf49c8c57eac46289312a90a664a12725485824cc7b2969ebe44e464c8632ff6a8951422acc962c843e4753e94229f2d122acc846490258ce58b197edac1aac54aa422c61a254b1485eb1b172498b97a84cc3c7eaec3f5e293a98970c549bc4a11aa8587949b24878d564bd60624da72f)
(br 83
(k 6 11 0x9ea421428595262c9450bf6067b087628c53f57a1ec86a1daa152d53f5628310d5493927afd1fa9712aa9bc58a9312624d5a24dfad3)
(br 106
(k 7 10 0x176912744847fce4f1172fd8c9f47ca17310fe54858c8c456167e97592a11f28ca4242cf90f7039c89548481cbc962167b139978f70348cee2c4951fa4a974a29fb234e67ac503dd2ea29c90e4e5630d)
(k 7 11 0x3e4a52f47aac47ab2443a3697843b254214a819f3394849289397bc58a1ec8786ab4215925e94246c7b4bc64956774f58a1933d2e4a110a5925e1dcce27a933d962c58cbf40ea1ed8aa15594a42cf93c526294a13145498af54350ec1))))))
(br 89
(br 167
(k 7 11 0x1ab0f236d31527e9aa47b244fbc47889f7e9ab193d41aa838c9a6217193d5932f1fa569aa3f52133896a14fd0d3859fa43deb218d8f534c859fa355eac90d57c89ca04b912e41b55fb19979ac4f9258589f8c89950841a1ed512d4fbf429c429bc839cc34528204c70f6a87f3f53f25788295e30b3f427dfa85c949297a4e5254fc35a61aa8510afd18a3fa0627dfa85c948abd592a3)
(br 179
(br 140
(k 6 9 0x2a7390a519249a1442b565a0a396c95e2f908f3564234d3b9cbfc9c8ff354a90a340ce59210a5d25e51ce5321a6f13550e28c4e8836a9732f1aa5cccd3efd)
(k 7 11 0x29c971430f172214b98d9aac902653e43a5dfa21c509369f1527f98e1e1229a9fc569222048f42a6c7f8ff48b14438baa910e2165afd6484f97412335314a9a5a1c3f5063153587a8de2146a50ba51a64264baff0a2bc5469f0fd13b4294af978a1da725))
(k 7 13 0xc146cd585a8446e5a1734997c3c8a89ea14a38d9aac92167e89f0d543aa4c5069224a9152a190c2e1e2449aa168518a7ea24a5a42246a26289111e85859527e9759218c264932e93f2178c949493113e379073578c344f9aa2e892d2d463555209f20cc942be442b565a3544782ea3daaff908d510f6aa8de2264d50c95492178975fb19)))
(br 83
(k 7 11 0x973d462a5a26ca93164a18aa386c3c26d32419463152618aa386bc46a878b15113f5263f4f151c6421ea3789031aa10b1b58a0cd31aa272f15e842c3c42a0d62a3378f10a10f30f242f192c0c6294a0fd8c9eb216a82158a54bd51958a0c3558a4e6324361e43cd5272bd78a8cf61fa96b149c9fb190a3232859c9f27eb4d274f)
(k 7 14 0x1e2106ad28e724c464c845197341ce5ab0b0d596be49089734e5e324bb968c512e16506d59cbf44aa425186a9474b15611eab9cc644188f51c3e162ac182792c942156f162a0c64a4c4aa7b2334df2146c93c4970c99ec8c3253ad37e8d50f66aa5c479472317b0f0f62446f1edaaf1087c851eab06b4b8409aa6351b2607251723c9625193928de30d))))))))
(br 127
(br 125
(br 96
(k 5 10 0x26f1d09b2a602948a5080a6ea49dd5275126c58ecbc5498a10a9b15630ceea93166f21)
(br 101
(k 6 9 0x4eb24c3264ee23eb343d5c649864c90e2cc4ab0e6e7f04552a90a64ee2429c83ba65e31d14a4c963159b9194744e66f210b39bc550ed3)
(br 86
(k 7 12 0x4293a0b9a6c65e32f08f619e495186485a617a7929a9d97b2141899246619a66b132798092107990b0d2a1922458630cf301256ae77093a697a5153217a4669a4ecbc2f499809072135869af49f3c89f4aa5c8f9450954cbc43c8c34ace63a1ecc30c39ca562a2f42a5263a9333990cdc3ca862ce3211997acc2196641b25522a4f10f264c858a87)
(k 6 8 0x54c85a70f0752553624cb35486510eb369c742ee46499a64e5671917a25532186ab12b4d27a8c93d51602851a6994b83a93da6c0461a544a85ecf60285172466025889abc5154aa66af1b))))
(br 143
(br 105
(br 59
(k 7 11 0x17b2504faf55a30cc97e9327917a23cea4c83aa64a6a8b018d8264c3a3d6c3dcddfa5655b0559868f266b623c7b506776709f30d5a3d9334792c847e8992428a9e2ad13efd5e89ca3c9cbf49c9520c739484f2534758cab58695)
(k 7 11 0x569fa3aa4a1d52564a5c33d9c2f55a50921929252b433937494f6c9b3878885243256499d3e9b0fd4a9019087b26e92c85921924f2426186364c950120261a56ce8f0fe2951e0919c9528ada5214c83aa644292f25ead5e8a4a4b2f4c9ad2eb32d22b6424e48aa5521528b399c24b214c95d924ec995881852b390eafd12af112a948ea2bd1d3ecb))
(br 100
(br 101
(k 6 8 0x14b78a7240d498acdc4860640e869b10a2c4878aa431924215e7a2072127681ac66e48cb32d3034f50efd)
(br 89
(k 7 10 0x851e25490a4bb543b9151fa2662a579b8ada32fd4bcbc3b8fd13b2f4993bcbc8f9b83abf43aab44fa648f0fa3ab5454a327e9aa6b4bc84314f112ea95685262a266731931452559175399baa5aa12f4912f2509115e5e245f2565aa8ecddfa87)
(br 59
(k 7 11 0x10aa9242c52168ca8a247198a8f15650b20691aa64a99092cf44dcbe4610f2f18b2181919314a9618a2cdca2a73594f45ca021e66f4ba1ab4495e252e728a86b1e6461ee0651454ce497c54a5a6f2161b544de06575332aa9ca8aa6c8cac923a6c0cc3979574667a0ab9bc0e42fd)
(k 7 12 0x287155686721c974f5fa12d3d6ad24354ad54887206977ec944c94556c044b9326a867206977eae4b385725d16484c661a3c31857075569fa9727e6615c7e93e4e426a4a5cc54a6a7a9cbf6ce670f25891697918571aa970fd356423567235497bf52f49121569490de2b963390f7217e9ab37243250fd8aa4a0eb396aae6069b))))
(br 120
(br 89
(k 6 8 0x12e8527cbd15ad51fa26485a2891266722b4cb15250b567a87141569aa4e45b25d1e0d527d2e37d1e3627d9721)
(k 7 13 0x31556771375e9568b0ba26c775e8995c88735596632724e545524465968702e6c3359c8cba2a64a4a8a4daf65e1725ece67a32c42d3e9b21c4a97280ace7729e97232167e9823f4975c8c518d1e5cc57123b399d3646d4e9315a5c89b60890b541ee42ad6293d5142f68f211374d94e4a8955cce5fa26c4d93d27a877eb559703))
(br 85
(k 6 7 0x172808a945461a832192a3c4f4b9338c5254b94790309561c65233bbf4314ee206619de420a6819dd0ec1)
(k 7 12 0x25435ae49b15a475414e5aaa90ada2b140d6b92baaaa553d1724aac67225e9ed55f2fd1aa264d59c94d5553d7e8d53f4a749853bf4d523d861aa4ccbc27dfa4f6728713e2667223d1b80c8567190d532cc62427b1753f5213db044d9facb8186ac84475527ea1d66242c507b538ad3baa58621b4b18a30d53454542068ad553d7cbf64616253549978c39ed5c9192f619671513e61c8632a1)))))
(br 101
(br 140
(k 7 12 0x11e2ccbfc8c7e8a525497a7a859c9e2d3438b32872330c91939a5b244e9920d74b4c89f4ab4cef5709531869a64a53244ab0cee162830c6d3438319669930c2967256b4c4c93a2433142b24ae1864c8b343ab478c742164221cb18ab244396220cd330d2b393f93f0de2450e832a68694263078a650eb35dcdc8a9762cc59a46d50773cb0de2a7)
(k 7 12 0xfd23a908b10796a963518a921264b14d9fb3715751e3620c9ddcd4320640daa61cdcfe12a1dcf2d505dc8cb61de5e90a6536075b390f2330dfa264619371b80bc4b994721e864548ad466e4543ba3679485361039ba46877e91b236f148602c91e29c9323c6ae1324fbc68e3c63a2a63249990cdc9792a1d5925292f1dd322144c94a5943d9e2a3c46489f909631b8083e53943a42a50859cac61ad3))
(br 155
(br 146
(br 144
(k 7 11 0x4e8755098ac92f4528a1648693257aad11919281b1676d51aa5e919315266184c9ee06a7064d4e063047b55862b257a9b0876986a97a4c974a09aa87b588a9195dced0397acc40eb254ca9c0d32207590bbb9a0741176aca6ac35585525c698b38cab5010a9418a92660659aec438fe5db26768f)
(br 74
(k 6 10 0x2f48a9e250e72ad119a8a72d50f1464fd29a9c558fd5e8f16a8ab1e41abc53262a6c465524649923aab7e8bb2a24d51d27b239fa06937895330c49956b98a855d955340c55ae4c3216728f)
(br 67
(k 7 10 0x24c81952ab09334d5278b14c9206bb1263c4a181a9c5499228aa93c58a1034eb249fb14bd7e87e953614d55a275192a4c911978b15aa8315154a8a42d517e8c91a6b1be62a42e06214c123264bf4285aa40d92a9ac89ca1434cc9479aaa91aaf13f67ab3)
(k 7 11 0x14226593030c95daa281bf44ca1e81bc42a6c9818b3aa6c9478bd2064741894aa226e62c93b89319257069509927759c5434d9240d8640d264d5322765e96485093a2be53521649c0d061931540c3ba653629c6a9569b2844294e324d52ad36c515178a063c69a9d8c555a3e7a79))))
(br 140
(br 106
(k 7 14 0x1231ec632ec5da4c0ecf24e52ac31392ee463243ca46bb318c549a6c486464989561a9c48d0d5481de967921c1bd16b18a8618fe5d9264725462a765d17687789514fdfa32431aecb1a1c648635dcee4221d6716347887a1d26728311542831dac990c9b588597cee42142fd14a1655af10d220c90a72593a88325cdaa91598797664a150eb3)
(br 126
(k 6 9 0x20c5ca3c4d94e41b1420cba43acc4be2a4aa64628835daac2b98a315761dc5710a2ce2a7f2e8d32ec62976830918a98a3e50ab343b246497619d26324994d94e254c521506b1)
(k 7 11 0x4e42b8ee9b242454ba45672b3087255e28a8418ee30e1ef1059a4ca59dc846989323a462e9364ed0610a8710664975671597885166a50833e91e598619e6af150811749561885255265283c92ac30ba4aa4ca53182c90ab343d9672ad)))
(k 6 9 0x26d232cc596720c93cd140f345a1bc63a26a62cbe42ad242475e2474f2c10f29ca4227279485822430f22a90a85ab0d)))
(br 161
(br 83
(k 6 10 0x1aaa9272918a90b11e6731b809392a4bd272952068a90a355528792c3c618a9454fd50810afd9eb0c54b548710a6a9fab141c64569196a97a1194287556cf4992f4f22f52a49459c650ef1)
(br 67
(k 7 13 0x3246084392aac3264ad30838c8ab1e2c51e28a85d5490ac992864c951d46603670f1808a9454f12721aac9548d5788549ac509fc2a4d757272789824c953473195785c3c2951e4cb4e4a2033d1a6808ad0d6d541d9e32b3)
(k 7 11 0x4f4b12e49507956983010c99ec942ae321569592d9c2c586254b155a3c4961e08ad557b25698851fa2f62a9cc95923c48a932d359d1c549fa698bd788b940426c91788489d552272915150b256488ebc4c91325ec3c549e3014665e3249f264ab1864c8c555a3cf20c39ca2ad32730f156f11398789978c044f9325598a4e5862acc3abc652a77)))
(br 89
(br 179
(k 7 11 0xc997c84485e26492169c6c3b8549fa834389d9738dc8420e76877887525e9917a4c8bd2646497a4c98cee5d064b1464aa65e878782368793e99909dc97a1e8769c9421453b563611e6acec405329d841a4cc353c6e42978215a62b4d541cbc29d426488f05d90a2a9cb55063f49969ced0f19)
(k 7 12 0x49519034cee4bd5e4a7e9aa25c78b544b94e858d8c921e8cab44951954b54fd43cf449592879a61e269c943567719b58a725d1e49480a32a3a5c43d398ca9e37211154052e6989090a8a8995484caa4ba7722a23d52870c93b90f018788721e418994b9de332f))
(k 5 6 0x2a4c535462a072521e30e36f10876a96216262c6d260ba9cc6d8719)))))))
(br 135
(br 67
(br 106
(br 137
(k 5 8 0x3dc85293c55262d1c0a194aa6064d519455f2092d9cd6a946494b15e32f)
(k 7 11 0x10b3d50d13597a172520661892c0c818c6c3858c518b471ea4be06bb23227f435ce7281c2d073728e3190b8192551842d52a125440e4a2452a8f61c7c13f8cd0c9f916a38586294221aa1548a9465e33f61a9c282a94642a686adbd65e2841d46d92a6e53aa586286f10a9418ca50c348a9e3199d8a914e286a72b3378cbc48f8a78c88aaa64a22a78953199ba8616b3))
(br 96
(br 120
(k 6 12 0xa3c945393d2ae1554f358092f51e4b4323a0851d552c392cdc558a52b4753150129e464950b8188ec2d6642cc551c7c59e5e48d2f106a50ada0885a38592165f25548ab4bd8b13)
(k 7 11 0x54a942a63e92a8420dea2a51f4523e28627291064067611f03052ab32581a0cb38585dcd45391e50c2ca961cdc6286d2955223ea1cec5054589a4aa1c8cf22a5430d103548206865db14a947840e173741828253a3aa626ab))
(br 136
(k 5 8 0x51686a70a5264da4649491ed34288354acc8ca1654c7c4a63210a3d956c35495b405a6fb)
(br 146
(k 7 11 0x47c549a67729c2a65e85acc40c81b0d0b9b8774e8316d244d5323868619923bd1c324ee53a3e62c8c1dcc589cbde2ad28e42e3e2acf1628c5418f12532f42d6642cb3b0d4ea305dcdd1fb580d2f162834a3a61bc68767918a1aed5b9795715981cde168f)
(br 151
(k 7 11 0x4a44c8471ac77428c9192ad28c8c9dd3a266521924caa519315e31311318b01428d3242a906b1dd324055b454e83ba66520d65daa4c54641534589a640ca473fa8de2fb0ee5985d98d030bb899dc5d9033fbec4287d9fd0b32acd5b370f127264ace0234df6186819670b2ee6e8f)
(br 156
(k 7 10 0xa93251f3ec809f74523aa391908f61a067985cdc1dcfb9d88c9528361c3442d238093b475f642c59b163e0a7619670b4ee32f11196498a4783c63f3b42d66277577d8c5079628c32c6868f276fb2ce0242d47419454a4629870d10b464c532bc54ea3)
(k 6 9 0x2a491c05150c94ec844067691d14a39f61f7219d8545531945617370bb3c850b0d528cc344de3a187214744587b3b94659c7e764849fa431985840592a90f264a0286b1646f1)))))))
(br 83
(k 7 11 0x4ea064b9e2bd0f2485136a962a90a3304c55e8bb1ea90a069b34d3226451b15aa6f11b3c4ea9d92a1466f4ec41966756a93b589432862b8792c4f70328cd309d1b4550968551acd321033cc7c47cf15195d7b0b1216aa024e496c6c42a7290b56328f8b3236485ab1940447d19a58b340e7a2d9d8f115b3925442e4b0308f142d590accea11942cf51f1aa9527e8fa8e521e4f110678c2c51b157ac3)
(br 75
(k 7 10 0x2c4fb08c9529935c4c92899133258981e4b19a9ee3f232262b5660ad2665f132ce323ec4cc4d529f1134c90311f81a46952c51e18a5892a81c7daaab04463f1923ec54289523f190950f3258fb151e47c5d91e27290b15198fa55aac3)
(br 155
(br 97
(k 6 11 0xc12b44bcc6185161e57a42d8213b3f8f1456168b6a9470f2588559e2a19ec2cce8317a42cbd97acc588ab0ad30481b56762455679085a329155842d57393ca549c90ab12b90b4a65e8f)
(k 7 10 0x2c5369905d2c5363d5a6bd0992f5034d8997d8b1479fc478eebb0d30eeb34c97a23c1ed06d5106bd1a6993c841b5499092a3ead264c6bd4a8d3264d558c2c9c86995d52206792544ac2e4a1479092b254c8c520c217032ba3c272954868642ca1d1e0614354d1e26776a8bb2a450e8f0314728ea92ed4ba192d143a3c8525819e42a49b19c4d8a53555277a3c4d82ab))
(br 59
(br 163
(br 137
(k 7 10 0xd5086af448929428ad4953ac94d8d52646ab2552699ec8aa42a88790f249592639a8ad0f29917ac14d885455a61d4994a55224a8daa5e29f24a0a978c953224a529eaa91ea9b0a97acd5824d492a529a892bc521a1aa5aaab)
(br 143
(k 7 10 0x993544ea8c549a67b078a8d922e4b328daa0f3392a42563a9abc4599a7214c91b146f15ec2c19263a19664d4788793c5325ec2d461e4216369513a4e5154ca525ea8da69f20669854a4681b04d53c8d54a92514b012e4a1cd44e903909e30b2728ab4c4a92544b1546ab)
(k 6 9 0x1451d64a94b2440494c95925ca1a9908534d2a3250143546bd12160aac4c837a6602146bd10a9ca2a9095299928869ab210bd10a997aa032f272429e31b05caf4993c64a80a8d3eb3)))
(br 179
(k 7 10 0x2ec9c9aa355395195269c7c4c97b2f13a6aa36495e2274f146e46284f134c5dc8c4d6262e4d559cbcea1f739307350a934e3f232264d89b59cbd324951326cd315a8dcd5232263c66a3c5372f5ea7c4a8792553623721255f6103412332d1826a8ae5dcd626226bb12a0f12ab04d59a9a662c7e46ab)
(k 7 10 0x1360d69954c4c8f835592a934c6a9be27232864bd668f8bb4b52915269c8c788f18c929265532f89a7c7da3e3552a3ed1f51826d826ac8e26ab0790c69508596a728a9e2a3a192334c4285eae4d52ae7278a8e3e4bc8d8c9519aa2752f4c9bc4c84ea644eaf4f151a7d670b)))
(br 163
(br 51
(k 7 10 0xf1356070b09951a7c34cf61e26b34d3e3146098a8355c4c13a5cb2447d4381af4f624a5ea7616434b94f840d72992263cb05569b1aa5e932405255190b1aa488d542b242062a2531342b4c405259aa16f14f892d3c3d50d4292178d0d86b3)
(k 7 10 0x17251b246a97210aa36485ca8de30b06ab0cf22b53d64aa44c946d305da7c2b53ec92ae6a1928b1927b1aa60aad521aa60aad8a099549a67b0ad265529f35c4c26489b0556243254051320292a5e2162699226ad0c548903455254e90351446e030b42a8d929b))
(k 6 8 0x15b0a9acc9b4f8b33ed866b06496212af12e53e9b91c7c618c62a64fd0d363546aa14c11ab39146f18f86b0d59c9258a90178a8d670b)))))))
(br 163
(br 105
(br 126
(k 7 12 0xb109d3da164d90b3baf41de164f47724a276024d9963b95cf6c914e3bb0c28d3a242bd8d9362367565a7c3cace19d3e1e55d4544a8c53cce44e5464564289b24eeab0a31bc8598c3a996264ee7b6490b25444e16775e844b144e932c9559132f44a93a2b93d3ab2d3ef1)
(k 7 11 0x2429910a4c8909529f8994f1125a2ae424de7224b390d63ba4a1dd2a2654f218d83b96653a8d2f1322649529e431b78c2c0b11e53f1b4290b27c42c9f90c949089f8d9dd114c86b11b3b98c649ec46d2ac31258d8b378a7d5a21492cb48da4b210798d89f30e5255ce46489cc2d7a3155649492acd3ef151848851d150a10a6325d3a1e4a378a7d9701))
(br 120
(br 133
(k 7 12 0x46c10e9913243a9c569826a8de6b818294d72f14e629ab3d918ad3043a98afd246d5899ec7e9aa0629ee0689bf481a26d53baac4f82557a9f1124a97237896a72999195cd6314c914a6a98b4b0aecb5394c97a62c8c2f52a529aa3258aab3b8992f54ea30a524251a64195326aa1c6628c8da64c113243b54deb3)
(br 126
(k 7 11 0x27546992f40ef3725d322e4a1a267717289a5d7a06b5caf49fc4c64cf6467b0649de064b89eb264648cc9246539ec81a262f4c99194d162032329d465a53d2749128cd565a1c658b932c32e6b1b0992f4d621d97235193d2e49e97248d733b9ec91a8c28c358ae2548f3d439314f4eacb89a7c3267a0acc04f66a9598ed0d230b93dc0c4f843b04ea64c4ceeab)
(k 7 11 0x40c304cb458a5355664e61a81a1c89915519826aaac065972634f956a3868ab196b30633789555a8e03350872ad825989907b64ab455b04b38080d67b4ccbc1dcf6d581aa41470d0a66096632547014388728c918c951c0453c0c5e94f133d8c940421e02c135556c5)))
(br 100
(br 126
(k 7 12 0x1ac4b93ecb0de4f9569b26e55a36195968b18655a9218d0348e6e3148518b218083dcd4a2a93158993746c9092e8aa75976923635454aae273d1034553a215158d84c95c876a956a30a39c9498a85195c919ecab818319ac1ae5f0326a92c4d2eb918622651a74b910396b54de44cc34b88a86aa8e72b94064624621d2181a267b9b9395653d0a9456866183dcde072144d5677)
(k 7 11 0xad28cd515a6acd62af90455219b9ec242776aaae8627490ab41ac7b30915157213bb55522acad0f6244a361956d562c0c28c3ca6428e6a4d98a859685699651cd44e9569b10a56b16421453ba64a2a36ad54c048089b972ad25e991224db54245aa5c92352c8592a8e720632f6368525e99156246772cca34cb565a0a392aac55a0292c6c2644caacee1475f2bb56430b))
(br 85
(k 7 12 0x3f45491d42c9f448fd5090b2a682c10896088948dfac51019ca068a860c066a26450e06d52468987980a06c1549030a960c058a05e98b39519ab2d079519aa4cc846aaa6160a9808892a4eb130ce1d4f70314381cb4405461727b9e90189c8dfa7712d4a9624b54190853254405fab19189922ad52824fb0454a2a91bf6261ec5c99c3d972d50f633b06069b)
(k 7 11 0x18680cd4c50b9354f661bf435552206d56291332c4d8bd2c4f665cdc9d196d51961e48a9aab13dae5fb232061ec9f4d8c316640d86d5548f9246485870d1626a8d561c0d8a21a8d9aac14848d9ab2d8587cb0c9740c8893a13ef96ac8c1edaa58cddfaa1)))))
(br 133
(br 83
(k 6 8 0x3a90d3550e3f6aac30d5608d5969fb1d03acfd260eb1b051568ad3f4eb3f6193746d32d314a4e52635422ebe933a862bf452b044994659b550e24d0328cb90de43acd3210e491e57af1)
(br 155
(br 59
(k 7 9 0xd546c354d3488d380897a64308f248b55932d18630d52264558c6619e592255a739132699394055620659cbc54c4d92fd1922cdaa2623565b1326a1ed932f4c88995c3d8c72f5e9432865e9ec56acd0ef1)
(k 7 12 0x7ea2c16343318634fd2610b2d0ae439629e993396192f06364a7f3d69861a84087b9ce6b2ab81a3c648671323cbc4a10bd2665e58b26069b07e97a4c95d9219218c997899e26122569943f63a3c4fd56a850eb3))
(br 171
(br 120
(k 6 13 0x1130bd35875255134da7c28c9f6989937acc648954f92344cd33a85192a89a5eaccb497cd48eab297ce5321133d93f23272d35e84fa3a951ab1328d56770ee358a32ac609ae26284809bd6687)
(k 7 10 0x324d32ad113544aa031b156c123a92a6a495352bf3d6489e9dda6fd132608c96a82552280c6c64b546a956c1ae88dc0447a362cc4c9ddaac942cb430d223a8c12c4ce4d92330ca33b9251363baac598489d4ab24a993bb541ab2d5192f7eae5922cc28c95558bd869dda739))
(k 5 7 0x1194b44e5463f4612a44994661ce51eab2865189328d1e40566f1))))
(br 151
(br 75
(br 126
(br 79
(k 6 8 0x3241d48b17d7afb1dc0c6b99985ebc4d52e646202b91325ebc45157ac9899ac0ca995c9aa324aaae4a2c0636b3)
(k 7 11 0xb9206f12bb31173190875e8b9195190d6f10be5cd5526ad0877d9e2232b330daa10eb340e6e0d6589ec59a4d73391264384ea4c8c952d55988f232d561c743d8915988718a7b5886923678a444d4f6b95e8c5206b9172b3498629624ea3d870108086b5cc8cb4ab31334c788bd5cc0cf640c4e9e26a88b40d726b102265aa5cacd262c4752cc6a9dd863c4d51224e68a6aacd0ec9))
(k 7 11 0x15227da7110ad5498a59cb31263da7da64842665a78d54969e31d4e632fb1363c4919262e567158c8f162be426464922d50f6ad54824de2ad12612b393252948b558b030b9968b97885e9ed360a29d592ad12659a65522e429596428634ccb45983aa3d87213c63224c272910f248c85868f12643ab58b01))
(br 67
(br 100
(k 7 9 0x26f0313a429e3011f648603191f62b430ceed58186b23ca2ab602a90f1898549e2ad80b1428cee5247d9523ee0701a28afd6ca4c4daa2870144c89889d9cee44cd68b7887740c932068992344d033ba2c3690a15caa5488ca726548ace6efd)
(k 7 10 0x1aab38a98af915303123a29aa2ce6efd23224428b0142ab58a549130cb01080a14a989a062069c99567377ebec0d64f95afd89877065b39ae024d45686535850eb3013bbf57a24cfb44c458a3b3c058a4d4569aa22b234fc6596f1))
(br 155
(br 97
(k 4 6 0x2b4c962c0c0ee79569822b59301)
(br 73
(k 7 10 0x22659a6c6095ac52a43a97a458bd19566fd18a1325e995fb031f64746322dfa2464f80862a93012b6261725ebf44897ac581bc47db4c239253e5364051e4046295313b385f2265691d160bec51132fbf4568b9274d5338992ba6e0626462885225397e99d66c9)
(k 7 10 0x3057a123034ca6c3057a1dd328b1421dd923c6024542c5321dd7afd91880bf4a11010f2ad5e95d4cbc48a9e2629292655213c54a2c5ea9a777eb26263ec1324f648fb5ebf5a63f41e53226d7af115aa11fa9497a1e4a9075278f2fd4cb26067b)))
(k 7 11 0x7e98a59d36699ec8c9fa629e22728ac647db14fd64a4c6318a3149e9f65cbf592b30f19a9018c88cacc5997ac917291a26f17e878bf5a69f0c53f64640c4fbf6aa4644cc8e3a1325e9ec599325ea7c4e5294a8489947ea048f80b0df605ec06463f6267b226464fd51a7de2166246fd51a7c465012025cbf646464a29e30151a260a93f53a26cfd5cc8c4ebeece7b101479aa94b0d9277))))
(br 145
(br 126
(br 137
(k 6 8 0x13127af90ae3c50e2849ebc5f2ad27ea2c74968b99ac042c2879f82a67f358093d7cb244c69a3c67e4b5454c6ae9f)
(k 7 13 0x8aae45c9570121c19c7b12a8f5ca5c8ea02a7156af93e3246493255c04cb13f4e592b92b8c353825cc947b0c4792e33aac25cab8e885316024dc6aa2ab96495c658975ca7d6247455b0c18d4d6583aa5d8655c3b8539bd545c9234d5595d2a324ab3c46b07b0f132a8e024abec7893964b2c65853559e28b43d9c355961d4d5538975c8b929b371373d94ed58c8f910ead15621cab9bce6073d))
(br 137
(k 6 9 0x2ac2ac6aa86baa911d60a22325eb4506ab25297a93534cc180cb434e820c96acd5f3151aa4749f494d55488708756993253558a27d256994147462c0686f1)
(br 158
(k 6 9 0x13928a1528c9a76729e73110a160a8a78c34659aa9c8538a743b04afb55520956aa5c488573dcdc78a9d8b03)
(br 165
(k 6 9 0x6327c2563a28cc1809014f9dc568d32a49b8886b26daa464d365a5c55986406323c478c058a21a78aa4d63c5968708ebc61a4b461b4c494de3150ef180a06a7)
(k 7 10 0x40cf10f1314d380cb4698cb9ac54559e24d9018c855c058a13e264af0169ce496892c0de232e2a156c30a33558a3555269a94808ab4d8fb8c847aad523558a579ca5440e5a8a850593036a8a913f158888aa6cc51565ca6efb22a5498b031565cc0672b1)))))
(br 97
(br 175
(k 7 13 0xb30b3ce51540d564559269a3c64b2c4051532d168191c435033f5424042cc8fa49454d48f80bf4819037eb2d9226ead32c55d39b0901a2bf5f6871fa6a90d16234e430112ad50c527475404f24051d4e52a10ac958bf51e404276324853d64bf5969708dc65fa32cd38087ea8566a7)
(br 187
(k 7 10 0x1432028f324559927daa4254a394a1a0f2ab3249ca8c909f6ad80b14156f948a0224258a5c80a5a87649352033b7dbf446df612ea6cb521157398093b14d556769707524676ab13e64b55fb190ad4aa6e86891274950919ca8c0f2779cab6024062212a8f2928093b4a9dc489393aa9dfad3)
(k 7 11 0xab808a97dcd448423d573980b141d425672ab4a5f64e603191564e458c7465b252efd26a2b445556a3356327e88dc648cb54cb1aa4a996fd4ba7c3048f12156996c9808c522294c65f632427596972ac9f956fb7ea1c454c99a8d58c9197d8d315aa9152c111934ecf391357d9a66491b8cc86023ec4292ad3232214a94e5f6870b10ea48a551e65a5c2c47569a9dfb3b)))
(br 157
(br 67
(k 7 10 0x8cab53926a629532516651b2c455e2272f162856923158cbe48ca221e31965bec519822a4c57d854c94cb649398c842accc518a92a86ad166c12322b58aa3232cb78c0455926598ab12e2ccead58c8cb24c56922a323ab37d87722c5e9966311e9320265a8c48a3a80acde24dd77474f911e65ac48ab54928b39b85894c78a8c7b808f165a2d92fd)
(k 6 9 0x324d33ecb305cc645caa4fd358506362b4c96ac8566972427e9a6a70b17e9aa404fd454ae202648952c4c669a3d2e4d51923264bf44064343095808c97eb4c34cae64a8ceeab))
(k 7 11 0x272f94749f33bf43e98a5cb544e4a940e6ec123623a4f99dfa272875183e51d89a073760bec9b92e888b94450d0f289be42e4cf036a83c99d829b06a9d52651864a0257475a64dc973183195cb128c97458a326e4e5730d44412a53999a6fd063282539989569c06ce18a7ea5c3e541608916acde068f))))))))))))
(br 83
(br 105
(br 135
(br 97
(br 121
(k 6 11 0x889424b53942890cee1a2849518a50a449d122a907ba7b4396837a44a59ca16324b5394ddeb53286304a910d4968a9ca16ce4f12a4849512a738f89521a8310d4293a485194a9ce869f)
(k 7 11 0x93a44cd284850f2438509e556f50797a89f5093b2847ca72f566886cec7aa1b5f2529542c6c4e8a16684ee568742c449c91f0df434ae764951f4ae524ad0ea309d2a4853a81cea7430a71f4ae761e44ec4556ad08f28c873491f508ad2942ac5b3c94af59c83d4ea8313a87548a11291948f34c044ed29349432b112274fe47c7c2a53a21d4221c8d9d512f5668cd57c514f595a1a8710d9d90d43d950ac1))
(br 96
(br 85
(k 6 9 0x28479bd43b942870ee11e9918a797a9432124b131ea5288f95a629e67a47c4c88f314f2f590ce40f54899e8e1e48f9427aa4636cd)
(k 7 10 0x3dc8fb351711e3d4ae8e8cd0a2c8e86857ca1c8e91d485eaf32928091b8f896a751b928298b6879bc2c9099a28223e72f722e85a3ecd378cd3d4a114323d0d7ca150e4848721432ce5e6a523e23d1b7a8f7529175688b22643a943ccf2ad2764e1071b11ead1ea9d5491721af311e2048f9ea1c94c4c8fa1a9292b4362ef7428672747a89496ea68f05b20cea1e5328bc6d9a9f))
(k 7 12 0x55c4445d0b1b19a5892546d3233443636b110aa310a8ca4a998b84ca152525247c450e4a51722f1b0cda9a3c9c92522f3946d0a4451b4ea653e33444d229955acc23f2109cc951f46636cd4c842d332537842d321ad0b47c950e11b4c91f569e41e41eb393cc6d32cd5583de324c87b9dcf59ca448ca5242cf59c962852327b83490b0d58aa5e6c5)))
(br 123
(br 97
(k 6 8 0x13e27e4f110f39bc2c79a523ce6f1927e4e4f39b8ad2226f2229f93c341470d488bbd353b57d5a3f51143460ca53e10a9493b11054d7c6d908859cc35e71f)
(br 79
(k 7 11 0x4442762e45d1f08f85a2f2d23f3911742a744ea5247b362210a812ae9d42dfab315528656275218f86706528653571493d51f284e72389898bd61624725039c8e8a94c4c52e8a196521493a933450cb2991832ca43c8cb4579c7e22154f51e68322644e2e938f38fd7e1ac1)
(k 7 11 0x42c4351f102cb8b93985a944358242d32c509cb2d0286ac485885a3c85bf58a12b7cc3488c8c44d2b7cc5c4de730b608cb0c57e9468358a1c8690d8b82b63e8682ccacad8bb2d6247c40c5c1b65615a693e62f0d26e4e4ad86c2d829321a085a293252c450b10a52c358242d0d629192231f242025a158b398fc3562f3)))
(br 139
(br 101
(k 6 10 0x2744863ec10b19cc3446440c7d5a1e51b1669d4f88928a790154ae798fa6f3910b1958bf4214cd3788d91b42b353e0853354f3799c4ad1b4350a9f5886f24c37a9444d0d4292b66a7d82f9)
(br 96
(br 79
(k 7 10 0x4944455b0d2221030d3e50a1fa7ccad1f3acf410d88bce568725a7e8f38fc8446c78a36fd9580559aa25e2fd8fb3450a22969490ca42cb5e226c3c50a5bab8fd085a2be50d2529883bd5d1fa2a4a96bc4cf13)
(k 7 10 0x2941e68a90c7c4e4f16290a4755621d4b0d0f13363e334f10813c63e93348668e74923e998ebf446d2633556146f14e61a294ab898912249ca943cd399b92d4d53978a643366e8689cb34a378a4e3f0b1374394628e1a19a55d4a8724e562ae26f9))
(br 98
(k 7 11 0x23ead23ea31213c636086a4d464646f42d3c16293568f151c7e730b10e7891b66be4040a16334f47e722731f78842ce4f10a32c6731f86bcc3ce6e8d81e6728ca05624647c9e28ccdd2b139465021a5e31f498509fc589323ccfe12ead27a17c9b9c99cf33cc7d56fd)
(k 6 9 0x22227e36f9085a291f55a36fd0673793e2c47c99a9f8d84fbe5322727c9bcb151843885234aa6f19a42ac42663a3391f48aac489154e840a36b14288566a7dfab3))))
(br 121
(br 88
(k 6 11 0x85a54a50328e6ad88a1a792724dd2d149628398bec59cd160288824b161a850c539845b161aa911a4a9454284c8f33113742c644090a3cce58afd)
(br 97
(k 7 9 0x8530486a442331b515fa7909113e85968549dc4fa167280898c6c566366913b8dc65397ea543591b4344a95a813b8969a49cc449cbf4a2a730d95a8c0f2489a4a14784a9eb014447aa32afc365623425d5639a54ee49cad9cd3f21)
(k 7 10 0xf10794fbf44c94a4fc8486a162227e9d556222750f55161a854f90b52899518f52167510b3aa4c85a643d53a0f2a0d14ea9f0e64fa1a49d3985a9642c11e29c8f14e61624dfa4b4f14748d0778ebf47e91d465529c87728e8b11649d9de30b4a8429243c5394ac8a91236788f1858f17ea1a6926546c5)))
(br 133
(br 96
(k 7 11 0x4dd1b3c44591f494e424448d34759fb0c8d83cd347e19a52c75012b4a23349cc6c66a7af13aa4c1d5121e29c91d509d49ca443c516ad122cd3caac46e424e59a22666cdc4b6031b272f12788ea6f4959a643a957898ad0eaf10789d67b1b3c84e5350893acf6aef11413c4ea4cc6d9a9f)
(k 7 11 0x8093f1b27247880a15623347e99a754f88923d561d49ca6f494cacc90847a6e990ab3c962ad091869e258932a39c85266e78a4c2b49c99c8f3caac3ba65fa19a990fd3c447ce44cb34f2ab1462a55a8084f2b73f9ca4e36c501e4919caadfa0959c9dc27e735756842ce4fd4851e2429cc35464e41e49d334a9b3c044e67e07ea33ba448c9529c8eead1394aa4266a7e36c3))
(br 97
(k 7 11 0xc128c48494956cd4fc449093b4944fc459a274912721dd233b09d244a90d2cd95ca5461dc9f2749ca443b8f2468953aaa55a1e44fa74909d41fd3a19475488754a512cd60c044f9224e88ca74a48798083cab673451678cc6e761e43c99b4546cea2549112e4e8cd48c644fd2211e4f1dd5a23d1b23aac99b434f9e556fd)
(br 85
(k 7 9 0xf2ad3048883aa3a24279132cd4fc4582f50914c9621627915af162879254916689f0ea8ec4c4f856d663a792524eb35830111224448c85329d8476269913e47696789e5820f31d628609e43a83bc758a996688c91d3cb142349f4c89f3cb3562fd)
(k 7 11 0x1fa9910133532c121ab109978851c04fd62894c34315464a59b01609624441d622c123666965475822c4b2a3ac133597010d21d5821a51d6289bb2d1b58bf6769318230622132b315a5899acb065898399e27508e32ca59a46c45bc4f2c180823675398797888d9e2752659ac17e83c932f12c48683aa528b21a9499c1d499339cc92bc6263c4f516994c044ca531166b06469f))))))))
(br 97
(br 135
(br 121
(br 129
(k 7 12 0x54c852525a10b274df2792d3c6288d2a64204ea3553218688d2a494a54545224e89d54a1ca99530a63dac741a898a859e64b3702850e4aca55228e47563394a58a11e953141ad466f0d6aa9428793c1c474565224e983299392d18339486171f)
(br 89
(k 6 10 0xf72c43c4d25092d21c9cbdd2142a442151252ca18c890a14977ba742f672788419c47f42b043a8d21ee8d1a4fe11f11fb2a76427ba34d6354f5214de2848d3c460b550ea9)
(br 79
(k 6 9 0x22250c944292260cf496a55071199ea429c9274e89cc2d276087911a6b54c7c868c10f2a92863a0f27baa49d9283c8857baa49d8c8f796919434285aa471222acf24ea564343)
(br 169
(k 7 12 0x15a4a9ea1fd0b350d27a8794283d8e72110b2949542a912d28522495294b50ac50913c4629e4d22449d18a795083794c6b1fd0b1904852a79348c51214aaa542152a11394b6325164a7942d0c1a4859285d890aed2a791e250a449d0f2858c8850f24dd4291628793c41a4f53caec338de911ee9d2529c84899c7b0917b9be32854684851a6b11a49537509ec1374e50b197b89521537909bd523b)
(k 6 9 0x2f52d1527890b190839dc34f5042a3c8cc36770725a5e890bc50d42d0c0f1a4a14bd9284d5e28da1632495ea23c3c982871ae3f67)))))
(br 94
(k 7 11 0x9d0fecd066a74e3070e293a161fc92c2e36434718387b879256369762a143cab41fd0d236c54289d20485788873154259cf52364e9e2a1caca116792a429c94556c7c92a3678b14f2a310e418f120c7928c3792b439072710a448793350613c78a8d0f4338814e6e78a1c9a9ea4de4a83858a1a1c50d3acd09d66a0c3364a7a88927e3e792529aa1a4a53595bc4fec1)
(br 85
(br 96
(k 6 10 0x49485a4e81c7c9a9398fbd48f911286874b1ea089888899ed0cb650a1c869427a9112850326af5b393549e6e49e3e52e87210712867a9fd3a217030f93887cd0cff1f48942cd)
(k 7 10 0x2c4f120e889e45092a788a1445072b4f2bb20e07f9ccfd035680e32d4aa431f285aa9109548686464718384fc7d03569433d4a11eb210e2956aa748d8f205d504f3255094323e220593d94323cf28d0f2c50f5a9966819c60ecd))
(br 67
(br 131
(k 7 10 0x334f115a66962790f19fa6e24e85446869dc64489e2214f2710793c546464f11432966b147a89d889e2143acd1442a74f13c8853c48c982d51826a90a2ea74cd2529dbdd42a9135788f1ac89d3c46aaa6821aaa92749290acd3de521e266cfd3721a9ad0c5493a66cee32335628d)
(br 106
(k 6 9 0xc12a4315224ecb4f513a4ad531113a1a52215f8fbdc4e61af554a3427632f1078a353a2528d31522465290f595a7416cea3d50d42b044fe3e9bbdd52a1)
(k 7 11 0x968f29109d4689d3ca14628911e59a42c8d4ea841a49d2a5762151f40c4ea1a78a52a1488468f2859ca8c7881e5231f2d878a1a8d26e7921af74284d52742cf31f1e223d1f3cc0e4a1e4514f31f21a514f2525e285a1ab4495765492d2d9ea11e2d90b373c9250a928f2792a1a857892510d4285b4eaa542c119a4289292d3060343a2854c66524fc9f23293cac95842aa6c2a2d0d3b11)))
(br 148
(br 81
(k 6 9 0x4646acec8ca1a852331121a8ca848888d3150a50c1c12a6aaa4c550cfc9c98a0f637aa48d0d246b160f03069548a92458a314857891a31446d7d432b)
(k 7 9 0x1111e2d530447e36889ab2121a446323566e4655f8f82450b1910a8d12e46848b55422848d42aa60ef708ca151e35485629038f8a94686aa449d214a950a548894241d254441bd8aa1479693c5271fc47e3692a0e8d2361a48d83b150a20c7f22250aa582cd))
(br 58
(br 96
(k 6 8 0x2033b25641cd6598cd47bd4f1206122690b94896e3e49492aa50a2248f7a9e48e941243595264a4746ac8552a1)
(k 7 12 0x911033d576489e4429422852a9d11f4891f668792749aa72cd7a89150862878cf4f5549e4f708d4f4c58cb350b1b13a4d53b7b9354741c67642c643150b3966c1c40cf22544e50781a3e8d549034e8549ee8d09d27d527942ab4235524889d4ec48c7c46d52f590850a44a92752a494a0c5442862aa5eb391ea57d3b8fc85eed5))
(br 157
(br 22
(k 7 12 0x11f50c409ac5489d8ca867b11112a7a91142cf4ae8f1aa47e22628889ed5219a8535632a119a7b8f94663623ca31ec8c98a859c927466223ddaa9710a19b079f888b35661aa60a233d222cd95a0c428808519c5f29ca32cd1f28ca16364e442c6438bde0e1e4852327ba7493a168cb343dd3a4a90aa9888f50f2551c442aa5826f)
(k 7 13 0x2328fa1a8513a518f527254c34ba98b1942c6c0ae8f5551f93a164042e4f24ecae8627485236cd8cc44254c53c871234c527319428712348ac653a2149522ab13dd524448dce41ec85a9c659b0711e11f15518793dc4791aa3428952355220d3aad13914719428f9243194e919107211ec8c8f73d6428d54b54428f52148f41842aa542c1))
(k 7 11 0xd50c523471839aa609a423cd5305663044d95c7c4b5214654683919242a96a982a120e08d9caa5aa1522a5428323d82f51aa8d890ace3e8393d4847ace61a4f48d8954f5ab2d0aa6694b398c9392929cbfc6092d4e4e262be4968d541eca7ad065685))))))))
(br 127
(br 120
(br 102
(k 6 10 0x4652907950aad1b0a12f6560ca42a8632fd08980850aad2992b048d9298ea0211b29928468f32512519485948ea9124a42a8632cb0c52ae4a14349122cb8c88511acb5265307)
(k 7 11 0x103338cb9fa44a9065a44ce32e7e232fd256f3153254ec843ce3a24ef30ea62bf4ad214cb8c8cb8d879c75151494adfa18a42a85e61559593e9d65c66961033a957250819d4bd95bf51b17acb09d9393d514b3c9656233754d5259bbce4279))
(br 140
(br 101
(k 6 8 0x1d493a96909eef3073215e61d4857e8f78aa84a594b3d9023ccf72523a92b79d2d1a9d27a9a8b32aa51af885948731e48524542cd)
(br 143
(k 7 10 0x1fa799fc2ad2b1b1e652dfa9ca2a7915a7e9214e5e6f7252214ad3a9e63cdaa3cd1b3dd42a91274a9ee4acf390a744e60e1d4ab7eb348d83abf4f37b8f310ab12367eb35660ea4ebf49c87990bcc4a96266c6e5697)
(k 7 12 0x42a44a912b909274fd9a49d3f4e82159b3f8392b24323474ab2563367f4d7e895a3a9d6a8fd07995a6f2179895c850712b4eb549584ec9d56fd18a6a93a4adfa0f21748d4ecac2545d488f24e837aa50b3790bcecaa119a548a919a62a5cee59c3f59a8f27ab319ac516662a5d0a2149d24ecd19b0711d4eb549392133656fd1fa174f754bcd4349)))
(br 145
(k 7 10 0xcd46c8d9eed523e1d4bd95bf46a9256082467a5ebe5fa46cd53f58a25690bf43368a92b0495b5552a123e6586a99721197392891b13a66b2e528d09133542206912755a3343c93b1f7e92111f48b3582ab)
(k 7 11 0x454cd41cd523ac11e624acd94a349099ac510a474ea484f76a8cd8383488e9ec732ec85e6a91821fa91274908839e64ec133542496061153ca443ce429d236cd1213c89166b063e1e7210f381856643035d9e43ce0691049e06f390a745260ecd23a1033cc9e422069166b066eab))))
(br 123
(br 140
(br 121
(k 6 11 0x42cdccb2a66f13a2f9422750610a4893746d527727296d4cdf4f20e8da4e9f10d46d3749d394893a2e5520e69127462a1494a6ea9508772cd2f1f)
(k 7 11 0x4b8fc3b90720ec5a99bc46c7e107a9a14cb379d4153489be0f2923632cde042a465a65c6c9e1229cc6d675f0854093a5c8914461a2ee5221aa9a530708588aed4221a94c4429485afc1d073f10d4b8a332cfd21a94c1d222a55b1f2524349d569fa23e215435f085afa0e3621d2912954d0aa113a4352942a0e0e9f))
(k 6 11 0x4898a4a48fbcd530d091429ab1522a92c2c3f50b3e529488fd4f8fd445075d87ec7de62bf071fa62a523f5e71f4bcb411b119f894c4454a853e13e7ec463f23))
(br 131
(br 102
(br 120
(k 6 9 0x42cb53508d31444c2e5a9ac6c7e98a11a8532c699ac9496a7e4e50a2366b1910a1424fd9681c951a206910dea12569ca158b29)
(k 7 11 0x3146f1ea8f22a8e9252a49fb1652a112946847d64244932962859a3e7112b0e2b3af8b394a3495a7294b152e24446ca431527819394467e4f9e5572d07196a768f87311a6718a799f8b3135afa173f9b88525a8f9dcb324ea1a7c122c524a2292848a350b3f9488547d2923f35196559064ee733f26a9f8d84a91a42ce53f24e9cabe23450996919f9bc34939429428f04296d1a55a7ea719))
(br 172
(br 120
(k 5 7 0x23c122c5256857997a6f0d254a5221a7521aa19393749c6a90a9a88585cfe3287)
(k 7 12 0x24e9124a8fa7e81a4ec12c44e93f40d2760846a74c127e4951d4aaa5433713a488691e6162447962824e8744a74c124a6a88f4aa4462a7227e4e27c9acfd7649cfd3160679558b34ac244df4f1769c8b34aebe8f127799231f4bcb49f99647c9f46c379061bc833d84e9aaa14acfd521373548f4bbcc62942bb0e29d1e65d93e792768da6e2867e919683caac54b549dc6dfb19))
(k 6 10 0x27f0d23294a84f12521dc79d4c435233f8c879d3c214c595d7de26f10d314de214f34795f4663e9723245423447672c53c88d3151942cb42e53996a32fd4b91b43552b1)))
(br 85
(br 96
(k 7 11 0x2969cc3449697014d43987396a96818ad246730b3f4405034489f4e9221cd422074156c9c5093a48896914751ea5d44c8493a0249d3952e1652dfa42cfd819e43a8754e83e6869d3f91e2370b3f522cd)
(k 7 12 0x1e72112a4b45558bf480a2240de648c757e9e450881a82254a58cc842861649e072d7984e6173f24293c0d5a1f29ca430b6a89e9e44e4f94a8b90ca36be5ab2d12a27e4fe76958dc65fa9115a0be9f7e8569aa7ecfc569aa9f40d0e45427d237c893cfe32fd4a84fb548cab427e4e2832781bce429d11a46522294910fd819e427cf2f50fd3ca851ecd))
(br 80
(k 7 11 0x1030f38192757e1aa91e62a61ac50f34e9aa8d99a4fc79a3b3760a421829f1828d8f96aa444f90351bce5b0b292355f21aa4ea7af991bf48a84fc6cd58589f13b1d0c5a6891af83adc6771b7e92d21b21048d353b8dbf5e719)
(br 75
(k 7 10 0x57cfd2be2e5fa790a90eafd4a91166a7446cd58a8cb15f4a98b1b8084ae9a9dc6dfa2363cce48d93a2761b2113b4f636fd79c6440cfd4884a99b5f494246525ea8c3c91949d9acb0b95ebf60226aafc8492c0c4e89ca452a2548558bf5e72d)
(k 7 13 0xfd10140e727ea442b5724fdaaa90cb252a33f6969d0cb948794790332d114eb343cd0a3ccf22e451c6c9ca37012730d3f52228cfd0f386c853a444a32b4fd3cc8dd7d1d1fa9d2e41e73b2375f7eb555212b27ebf1b15531637013f59b19))))))))
(br 101
(br 120
(br 127
(k 7 12 0x296f34fa7446ab44e976992f45091a48cf44f8f3119a9a648d5d9824853d5e9e423479568792f53a11ab33cd030aa3c93b235d9353f5270a13ac743f5278f8758ed2d828717a2f48cbcd03167928799893128633235da541d4854987f4c82364a48e32995d88712242a4d660e649c6d0141c404d27c9234fc7d7acd)
(k 7 11 0x599470d26aa1c05030458f6756097afd0ea28d0e1e4972329d4c84c89ea14ad4fa6c5693d24ceafd609434d44c5f2fd5ec8c1551a2352227d134e88b1329d13e7956880c9d350f2484d2fd09f3ca757a21b3d09f1e68b1360bcc30424a8cd4d9ab32620ce3faccc19492911a1bdfb31a3c4d3e47d274644d48d3c9512364a938b32ee334b1254c9314a51a10e7f14298a7e4e296b38cc4de707))
(br 80
(br 140
(k 6 9 0x1aafd41c66a7c7e99a4fc5c3dd0a3552ef304fa16423de2a4749f66bfc3dd1d27c5290aff66ac479915335fe214cd3f486c1c4a8f266bfd3ebb)
(k 7 11 0x10727c0cd5e96353398bd2c6062c566ff18225434af4b1356423551147c949ab0796bcc4e84f9e72d4290706f94bfd9a214cd58896a447fb35768d14748e62888ff41e823cc5e9624f9e43ce6e6926307b48d51821e741226799a57a6acde92123371ab2326ef727a2151b3565a24449b066f170bb91bfdf2fd))
(br 75
(k 7 10 0xf71165e9671f1fa4687ecac3e5fb1f5e85e9352275f4c9bd7628c8fab433526b38cc5c8b85e9670717a469aa47c5ebe13248a34938791edfabd8f88f41caf88ba651ef7099294d59092159c7e32f303d4f996a64bd3791e244793f49d26a2049d7eaf63f23)
(br 145
(k 6 8 0x8527e8f9391aa4cc85fe9128a8b91b47c8ba3c8ba568e95f1168780bfd9ab10653550d4c89099a99478cd1e494a329d1217a8797ca1a994f9393f47ea74465aa274794cc844cb35febb)
(k 7 12 0x8510d8b90d79826642a5bcdfe9122eb109f4e88b9ee7fa467241c9f20e7bbcc4f9e63de7317272ff42acc1468f8b8429168ba4dfe3f50727c9491e4ec5caf89ccad434dc214918da733b239fa274f74fe2eff59b3413f077990d2427eb543dd5179a3c988a5a75e62140ab4b35a74cd59a7e2e27c90937a8951a5c5c2149d909ee66acdfebb)))))
(br 93
(br 85
(br 131
(br 137
(k 7 10 0x96942a3c3c4d69653e5b171e24952da7a1f030d596a3a4b616222b2c2c3c4cd1ccb27f988929fd420f29519a8d18266a658b3f26a948b91648196860c44bd06a9644a9e6bf2d988c133479244329fc48a35429f)
(k 7 10 0x4661e2f460c467f4312750d3af311b03119879391424798b2d798c523d0f81a541114b450c76bf3f0f22852a9fa18c127478a5a950a14c45ecd50d4f8ff1fe2e7979d2c23ca19f82548d2aa8f0f2173f2321565a9fa18fd3144a6867b0c587c742ca3606cd))
(br 127
(k 6 9 0xf266a64c1232fd24a6288cbf52a4949590bcc7e98279af4608c57984c9e68d19ac514166c2c8591a17266a0cce484cd20cf63f4566e72179cde4b03)
(br 135
(br 121
(k 6 13 0xdb210a148cb4286329d12243b0412a56c0e8662943314ee5e942286320fe628aabd121a1c0e1a25460a5a5526a93a1662cdc62d6dea791ea5e8793054313)
(k 7 10 0x4dd5b07924acd41c8c868c560a2225c5098a2cc5c6f216a9cde4b0318a49d19314509ee4a6ac4c508a3a85034c896b34464aa7924a8ca76221194ec452d6a8550e29112a8897a819e4154ee81a755a19a5cc9451d067f17a819c4c510386903929558343))
(k 7 10 0xfd46443c34f554c9b9211ec7aa3d07230f1928ad304fd0c542e4a7ea3e6f030a147879484fe122c14b488d2c78a5a95a7919434fdadbcc446be3f92d4f866a649ba964b69e7f135609aa889fa9f3d8495326a8a17e9bc4688d3f4663da7eae0f29924486a7448a847a97a3154f969427f142434aa28b1198a7de713))))
(br 79
(br 120
(k 7 12 0x668cd4645e9432b7ea1b2310e30495bf59ab318224a19c7b3292b2d7e88ca932d6ac4c9694252e4a2f61a2bf2d89bcc609e65ebfc2f5826a8a12f5e70f08d07f42cca46b356612a5ea62254a19281a4d68d96d2de64b41032d328d52651ab30bd2a95f3f8f242cb62651b31079c94ea1fcca4a86746a862707)
(br 80
(k 6 10 0x123216428ff66a643991e4290b08d91a3d9a23d53111522cd1385b04919458b84cc8dfefd12d8584a50acd5992989c1c7e8ff908f73fe460917b8ff434f3213061e22e4661f5311942ca65af3)
(br 70
(br 145
(k 7 10 0x11747c447f88528a5c99c8f8bbf42272d44489bd6bed526286889b543f62e87c965a23d311ee89b55ea3352119b2b26286c4d0f3de22990f54890a2e4f20b9434f2549251553b1124253e8a1e49d87bd4d6214ff4744c626a1a6486f3)
(k 6 9 0x3f48bc447eb546ac1c7f88f1fa6a8cd42d5e2e274cd2160eb310745d278889d3dd293565af320e2869935442a3d07598485524ec4423cf24853af50991a47921a15e70f))
(k 6 10 0x434a9a1b431ea42a468f2861727b89b042651e27a95a3e4608f1ecea5e8669ef535153273a1c4489c1c2765a2a4b92549d8888125a5514392d150a5e88f11e4a8a94e9adea15444e6af52f61af3))))
(br 106
(br 120
(k 5 7 0x13f10f0704a9a63259ca4a7f13858957c91313f438994ac2c4c92e46bce0f2d)
(br 135
(br 70
(k 7 11 0x3d546911464a6ba1eab328d132aaa47ac84489073cd52244a97ad444e50a0ff3ce1a853d5214892925290ced112721ae42f554bdc3486b2ccf51ea34b150a24289a650b10b3d547171468712962bcd232d11925b252a92d488a93e5ea9d)
(k 6 9 0x264266461ea99859bc429194e8f728c7bc4491a2ef5549ec7a9fe444f585862877a1a448ca7444529aa877a089d8caa676870f55192312a7b1214cbce5a315ee4653a97))
(k 7 13 0x2a433a5a2abf44c62247a744fd0f0710eff11e4f52127e4ea5b133788f098d7e2650e226f7b90d7f888aa29faa5212429d276fd0f3358da2a97244cf93ce632d08ba7e873ce5b071527e88742bfe328d0598fd1ea7ecad1908d26485246563f69f2d519be2e25b1741de648c8ca5495bddfe97)))
(br 94
(br 135
(k 7 11 0x8328c92d0e1657092a475750d3255d436090d0559ccad2510aa08d2315437cc8d466f0990aa8142d82216994e8ad09a996ae26b23a1b050778891a174341c4e9e23c58a247413e61aa33ca1c7aa4a10d3c9e237c8e863c486a7aa99e48b9fe6a09992cdcf1859ec4e83fb0542485e21dc8692d629cc629ea3d4aa314d26f28645e6a859ecf2f3)
(k 7 10 0x888c5929137e9bcf309b3f47eb14df231e6ff09bc5cfe19a6098a3e4690f7377ec5cde1bc0d2799b9fde6246fd41c90bcdfea1086bcc1a5464b626fd3790d21ac125a28c7b95bf44b626f33f840d133d9fc4b4fef304acb4fe9fc2e0e22a85c1dfef1))
(br 127
(k 7 12 0xc52ce4a79c3c3f4f3629671911a3ce1e4849fb3459c1cfd3cc4858a7ea0e59890d4de6858ccec0f646a172111af710691b364a20c95c8cb37ea0e3f42364b2179a846688e91a3d92179c34468693341a51e57a9a162a721798952341551aa942cf725878a12342365721336463f448d53a890e9089b954fd66c95e303)
(br 135
(br 121
(k 7 11 0x4949693a10b197ba5c28662c950d8186b3144868b0d4289d3148f435ea50cc518b3728a96a428f3c4d27905161b21818f74b4909e2793486527448921a2c350a4e44ec85ea8d0f22167aa6e79969e21fd82a1)
(br 133
(k 5 8 0x12d4e5111829ca22968851e34390c044b623192065981e4cd37d4e8614273286832ccacc0e6f25)
(k 7 12 0x13a62a1aa3085a1a1b0315249d191671d2a94362a0ca190d51a0659a341a4f9a188f1f30d3c9e20d28f0f2668d24e9e286d0d1a24a8988d434a131656a31013c4d23c51a8e8f77cd0cde25a2a67988d0c1e4cd9291128485a1a3415e56898f586885a1aa4f72321a1f28c93b86a15039c85264e1e656f525b19888a319a51d4c51c8c4ad4691a1c3d6a6919ec47862d6d463159a4dd0e4dca93dc0e4b17)))
(br 139
(br 120
(k 6 8 0x494cd11e9512a41d254696c254f33f81bc7f799a51aa11fa4b4fd8388f0f61a455334df4f4fe4b03)
(k 7 12 0x3348598ac1242fd242f30c53784a9ccfe1ee669bc9bbcd1e12b51a263d5e75f26a7e9032cc7b9ea7ea8cdf4f4bcb41fb2b1ea868f566a434f0e27e98a3cc98a1b11468fd50c4cde334a11ee9092b66a351f230b923dfa11f250b354cf34799495252c5968fd1fab3102c5434869fd0a2144a90b2d3f49891ecd889213f447b354319))
(k 6 8 0x4fc4367e47a344fcb310f0d8c85989544e7f2d78c2c5092e234a140de2f30494df3710d4393f37c66160df197984f2568f1254694246616234a12322364b4388cfe46f7))))))))
(br 135
(br 85
(k 7 12 0x2644cc846aac48d87a8ab03799aa12c8c91a991ea4b4a13d6bea3b549092e78bce269d14746c8dc4d3244e0e11b0328428e9990a72f579a4423e7aa06754884493c48ce485c0caa1124898a3c4ff4b898858fe8928450a450ec10918e962468914783fa74388f53fa4582cd)
(br 79
(k 7 11 0x2151510a96a2af713288a366a82aa15e7210993dc354f32c82fbcd332142a34264f389bc442846e168ca15421178da144e4ba10d0af30f1b291fa5a651a9121654e0e17a8bc2e36274912141a50a8d47b34429e23fd1754c78bccfe274850858da848fbc616c1)
(br 67
(br 121
(k 6 10 0x4e51a853c47aa0613d039687ace58a0eea5215e25087ba6529434ff3c51a910f1284856ab04789623c48f4689da347ad448b10650b05aaa9)
(k 7 10 0x354c108d42a3c18af92228d10a509ead525a8c2f4a1608c16abfc4356210b0d46846a1447b34a9888910e2cd2a4a110a334ca2151e8d83854a858221450b0451982129466b307509072325522d1aa96acec24532479461fea13c582214f107aa0c7aa34aa45aa450b05ab0b))
(br 55
(br 121
(k 6 13 0x152086a3e5513d1a972a5321a57a52c847897a5051d3544292e8d4e89954c4c276321a43d4aaa9468c53548118a2aa147893a25a9cb549d2aa3532078a14d3353157aa3)
(k 7 11 0x152d53044c87ac6d1a3d5ab2123654ac48da322f48ca364acd0f1276324e4b924a693e57a1aa42b15194c8a94344b50a54cad195886aa723d2726a92d1aa30c13551b9091b58842c6cc166bfc2768bc6d9a1178da148ba8d624b53948429ea38c9eb171d5aa274b113a408554289d46a8d330b))
(k 7 13 0xf72c4cd50c8f30426642214a158b544c94a5e84b54a9118a5e9aac12745ebc43493252827954a56a962851aa34962a9418f1214295e242c64a95084cb5442ac46a962a94b8d525c4c946f1232948869fe435aa99909e24b44c94af79ca14544f74b5329108c85f4cc850a7892e9d1726a906478ee4ecf5a88429eb214e9167baa51af3)))))
(br 120
(br 127
(k 7 10 0x3f4d517a47d271b125294853565657e3ef30f32f50a6acf43f916264859f89fa148d2568e9e6d5548a123e8560a1c4697a11b1f2f60e2ac55c0c934788713f1713efd08d27e7e216bd9cc1c2f53e49c6d0a10a932ac4e91242a7d82cd)
(br 139
(br 102
(k 6 8 0x42a4c85a9449cac4694b1d21627efd4987123d56911123f51e27432a258208d9a9634e6330720e8da730b3f50a9f)
(k 7 12 0x46cd50918fbf41fc978fbcc23a95d5c4f99dfa24c9f6084fd5c7e982676a8959bc11a959965a92a7e0e274912144893e67156468afcb53e7f04fa44ce57c96d2cfe2151f4b9ade7130aa20e7e214468ff2d11e235fa27c8d2860f3f48873096799b44fa145e8654f94b799fd828710a52c978f832a3446a14de1068e90b349bc8710e2332d34bcdaa20c18a8510a7f34bcd7aa3))
(br 131
(k 7 10 0x55d1cf342c79aa42863e92b043cd5260832b0485a15424fc799571f45d648f97a47c8faf5e6a31015583165b0185844cb492aca4b6be7f054d264a2365b4f7992d2342da1496a4a9d25a94a4ac14fc4c11b354284a63285a98911c48d5584492242c7d354c444a724fcb4294e242c6616cd)
(k 7 12 0x3544c8c5609aa33466c75fa26a62b04d5a3aac4997a1ab311826acb448c84a34c813245a44cafd354c1438d521c51a64de3f4d506d43b0460b35570b11a3788d4b8ab2a44f46f42b050e1328d216a513e4ca74154dea917a26b471522ad151a6aa5e422653125b4324a6aaa494952c514996c2c96a7a8ebf6262048d2caa09aa85899236be6f1aa5ea5d46f3))))
(br 140
(br 127
(br 102
(k 5 7 0x5592e4e51b3b0d24f48d8f89327d0b1b0d25251f3891b4e50b071565893b4691b4994227d0afd)
(k 7 12 0x10b391e6fd10a9ca2a1aaa1235528705521d1e2645967295a349f7e85492f2b6a88513ed51314ba641233b4694255976360a54ea145085546869155aaa9132155aa9779c8446c557e8f34e51b42834a14970f342a3552b1042a4e3607546c7c8513ea1236937e89c94241a1446942a910a235534c88558a5de6f7))
(br 139
(br 102
(k 5 7 0x46a7def110a15891a11f395589c942854fc1c0ce939b8a124556fd)
(k 7 15 0x3f41576acb4f779a143cd07a59072a69b94241bcd0a3ce421cc46a15fa20e0ee42a7d1f1fde65190d2e5ee8d2ae729112d4855650850bcc8eaac3b8fd41cf30ee46b565a88a7e963f448452d2d1af31fa7ba429f42a7435458c1c51962f33de5a2c4244b949bde72908b94dc932acb112d5c8a32c4aad57ea5c42e7e7b92e1073f3dd265889d2e4428aa8f4695127441c5541cfdaaa9))
(br 123
(k 6 12 0x1324e60e9122283b3466a844dc93126839c84299a834fc2c214934793e12da5a449d04deca65205222953a8523ea94684fa14a95084c9415551a0ca8558c7d2ef3)
(br 131
(k 7 11 0x3f49b93f276554561a6ad2c6a8d55086ad2d1aa91524b6022a280a74915588525c48d3de62ac4965a8890a9d4fc4c4e5e623552b11394561a23e2751537a66160aa854b5e6a30859b8a52845ca368d859534f888a3c234ee889c556cd)
(k 7 9 0x9ba3625daafd0b93548f7e9018da4c66a022446ac4466c744e8cd3a89e9d446995233b7eaac8889f8d9aa35542335570b085a14979689ba44a92ac3554658a5e7209d2a5aa55c2ca0a9a2a49ba142aa5ecb0d90955354a12acb29396aa5dfaf3)))))
(br 85
(br 102
(k 7 10 0x13a42cfd27c7a9fd22c12067aa3c46922216a19fca10fe3e48dae61691608a11721d4657ca45fb1f1034886d1c51a8d8469423e523377e87f284911220e23fa463f4160bfc5ca529c85ca448d08d126725c9c65b07)
(br 96
(k 6 9 0x1aa3565a246831f0c5a0bfc96894a5a734f9031fc3d5032d8b969284a2aba818c5a5d04355fa244b93f98b2d8fc4c354fd42c8f9fe7317a7f448731fd422527ca852287)
(k 7 11 0x15532fd18a22e7f88d4b63e6d0992363a79955fab11e66a9ea3cdfe4047a8aaf38f92d25ad53f4f31324b53e3f5154b4bb07216469aa799fb1f89a748991e40c89cb5e621d137e92108d90a641328d5064242c8d96bcc9e9722651a11a5c9965afd8f83ce83217f94b115a088d96c4e0e91)))
(br 80
(k 7 11 0x445e6f713e355e70745c81848bcdee0a594bccd583d447b8668cd8dd7e2e839e66aa3427cf713f0747e363050713a60c7dab0b04fd14ca27d0a3cd070e64292f176abf47e8a91827f8392619a8d0876aaa46a962245f25263afd8b8993543386f8392d8fd1c21d52355831d8585499ac12428a952d5122958cd8ebf45496266c1dfe1ef211ab5123460c2c356628e922fd0696aaa5e737)
(k 6 12 0x1465899a489aaa8866c1e6a2658a474bd3544e4aab17e842a3483b148e9225cbf527171ee1fc9ca344c9626abf43f93946c1cf7af8852749113a48cd45891d2445667255272d54cbf63ef3))))))))))
(br 123
(br 105
(br 79
(br 89
(br 96
(br 66
(k 6 9 0x88a535d2627ca5288d1539252495324948b92989a1a92d5df28d2227f9458687f8cb455d652a110f42cff92953889393e61a44e5341)
(k 7 12 0x11f2f48d1135e89d252cd0f48d8fcd44bcfe39898a53132531f66894c3494a63112531faa8a4c7e6a6522254ca4c5e56242486234526b2989889ca4ff8f9d44693a444ff45d0b3980cb47898752346588ca50d2769647cbd9c87fa52a112934a342a92932a243b859888329fc895ea759b25088d4cea42d11668892653af5))
(br 126
(k 7 11 0x1498b9134c48bc94a4c5497c66de9d23e08527692fb8893f55ca5beca5c7cabcac7c88925a71a4a748fa5689851c7c97bec274857ddae92818bd148c9114ad193892f1024e90b170a18acac2a99a42c6693531255253350e3eff)
(br 136
(k 7 11 0x1291f240a5247897d1553287298a91f4a48cd4c47e2f0d9ca142c95a4a52d4c5254c91e4b47c863a5d1498c54fa18447d47318b6852ba8f5288528d0b233531f294cbcbe9d272525024653a2931f28f139491ecd)
(k 7 11 0x7fa149d25a4e87da3e8ccb50a3d51f8a8a52f48f97a435ea9111e1dd0242d1f2be41c5e1a859ca8ca99fe9791f2f67221a0c240963171d633394288ad2497c653aad09cbfd0b428cd48897dad0b4e891214428712262a9d519491599ca148ca755a3fca29397fa1445d0b28e526ff6b39a753325))))
(br 96
(br 137
(k 6 12 0x7b28e2e1de47110795e83a9e55a1d5427315a242a09f298a93230f651d1cee3ed113d5069d0ee989117d83bc8e3e1d4a50ee6550ca4429425e9ea3d50653452a6b4b17a52d448895f7cd162f0d)
(k 7 12 0x5e83dbfd1f250516472547c445e9e6143254a51e41c34030d2646a9a3e1e5352945c41bce1b2b0851ce8a878a4d2e2e039d6e23454a4516b70d7993948479d6c99a9749287257f8ff0e292c8d1e4847f9112829ac35e75b0ad2f4aa28b1142d2494a464a50d8b88bab5ff254dc7c9ca5220c286527ed262e11e2fd4ca48be45d07452662aa652869329888bd44442ca441c5e1afb))
(br 94
(k 7 12 0x21aad09d8895a7b0faa309d21622275fafb0f6aca661114953b45918ad9254ed1456e730d7984567290ab433a86fd3cdfe28f450c23cb34a1943949434ea644c9434ebf486ab48691f4353a7b13a86a8e2610a1ec2ac5c89a6696d1d3b1125a8f9474ebf5f67719a4285710b119491507a50c7dfe2b61a9b)
(k 6 8 0x11328b1507d899428fa64214a1899f628c5f8fc5c1f5457e9f645cf3223133ed0644536b10ff4347fa1aa979894aa4fd28c3aab5f6c3))))
(br 71
(k 7 13 0x3d4990f38cb24879464a49ca52979ff2542d0d4447ca727f93988b2d4ac109dc35114983fd0b4c95c266327b6287995c8f9ec8ca2a9364ab47aa221d428e328ab250a4559613264b2d1f0c9429968710a244993252f6589c932913263e637f8c92224e64a7aa64429113d49bc3d326498c24469272859ba1e16b3)
(br 75
(br 127
(k 6 8 0x314568c379a863210a5ebce1b3717a1f2999291945dfa4665eb30ee04b64cbd6612264acdfa1277f0ee649ec459672f568c30619de42bd2c5e71f)
(br 151
(k 6 11 0x2cc5895a59c5422b2b47c88bed7a1374ca2265a1d672911132c94a22fb5e92b47cfb5891544410afb47e7226656648c94ad971759a047d92b47cfb5891f32c88bed7a21499598c926465a4d5a9d)
(k 7 11 0x1971326e3f4ad899fc7d9968698643440a1aa307b5ec945887b5e8c9106b12562465ab34087b4ebf42527ca94decb8bd3c1faa10ae88a1aad6592517a58bf511918b115a2730d5899c5e95a7b192326524e61aa30691ed7a1e48aa730d0f69d56b2e2e3f464a8d862c44945f2757a0994eab5971103cc8448ce57a272bd65c35e71f)))
(br 67
(br 89
(k 7 11 0x28c7e982519fc494c195c3c3f492b066f0b1f6878cd216224ae2a19a428bd2928587a2b2b3ec8ca228ab2e52197191321959715182232a4c3d394cc2e6f2f08591a852464a26450c65fa0a15ec95822949945c9c9230d10a4c89152c6596ff)
(k 7 12 0x3e5110ff7cc34164f9238c925f2b50af48a8c97d9371e6ff8c9174e442bcc8386ac43fc409fe869138b90f43656a560895cbcff05960c3c1d53aa15e886c447fbf44ea1a22f397fb2c4653a294c57f8c586bcd629b03bb257a21f2b44d82077a194210b2f7daf65244c8322a64b2c48992bd21e4ad1393b053a25689996c127245d96b10854e52287af61aa31521eb0f435822c4a93f43ba8df6c3))
(br 89
(k 6 9 0x3f44293a4e48551ac49c946a513a7e82934792a85824e4c95184eaf456a94af0b0916080f53648af55a54c6498d96ff)
(br 81
(k 7 10 0x60ca44a5830d1457e88d29447caf0d1968160ce40c924a75299691343c4493243df23ccad2491764e068a2f45699265a042055a32d6232d7b0d9ca145159225ecb5885263e89a0464a74afc357a1dc3bbed8715)
(k 7 10 0x1151fe8892f3fe2a4ad3910af386ac413b1f4be220d248bfe3219250c7c9ca324c8d2ff4be2aad1f618279a0d4a0ef1f27697bed5ac322e435117987fa64444ff4bd96935684093b2f12f4990d44c56c7cf71716b2b926ff25613b2587850d41a2c7e224e61af35e84ecbc44e224ea1b170bd5691f7e84cc5596ff10d446ba1e67266bcd629b)))))))
(br 101
(br 100
(br 75
(k 7 11 0x11f042acc9d9488face5b0722e2431f79c4c255222848f2b44091eb34293b192762b4b397986097cc4fe8fab449986b39a83fa4cc39389d2b4b910eb3172c38cc543e48d8b986284de41c598b379c64fe28c2ccb98cbcd1e28c599726ac5c569665cbcc59b0e3efd)
(br 63
(k 6 9 0x47cfb1357db0c4ebfc27652969fb070874298610ab34882ac84ad2e53b19085598b90fb7ea3e97a4c3191f45b0d3a0de7d90f3b0b937cbc378777db0d4715)
(br 71
(k 7 9 0xda4ac5c18c7ea4e2a9d046c5d46b323210e858a83f5f68ca162e22efd22e7ec5425f1530c653ab11fa4e4a9c84fd7d9373d4fb26e7dbf62a123151393f706a9c5c3790659bfc255224e50a4e9377ebce32bb)
(k 7 9 0x12f9b842c65157facc3f55a58826e8b8fc544555b1961a74618854e9136a889a2e6aac4de3ed0746515978854a4273177ed15151fa56b563ea322e2267dc5d199f9171671525217d3b1997859c65febb))))
(br 125
(br 97
(k 6 9 0xa321a59a448fab4469fa9381d491a9c6e3214a5c93a2e67319978918fa5c318ea5196225ca3a5e28f15464ea9d12f8ca2a915983ca32871d55a7f)
(k 7 11 0x912c49fa3ead17a5c9622e4b19c886a228a9fd5a9305da1c5dd0e2210e9119a4e89748ae4b1087598cd24573390265227f4990ead0aa9c491a990ebb8ccbc568d52f4ad518ad3341cd0d46a45662332f5d85c9766f0569c48d4986f5188d465672f0fd56c7d2e126b92ccb117218248a64a52356658ce42c6d6598712352611a93a9aed1f17))
(br 140
(br 75
(k 7 11 0x9d43ab4b92cc4e99a204669326548846acca119a9d5d9150998ac6c9d568a523e276524cc55729313919b2b25286a45262742769e47a65762624ca755a13a4694f9294a935cc5c2755a2b48d1a48fa5e91274988d22149d2a95348a65663f572f30b34e94a083d4eaa86a3ea510a3aacd221d4b923e868eaa59c88fa74b925e8fa95e6c3)
(br 97
(k 5 6 0x1e6b32b4588693cd5a19a8b29e3ce6eb34ea0c8a90a6696213a48c355a87)
(br 88
(k 7 9 0x2aa66a0cad0cd4cbfc988aaf30f3509062cc97bce6e868f320c598f941aec599352952b1fa9cacd06cd7fa1c264cd7fa2e22ecd9c825532ff0df175d91519a33532ff065254a54e90b17418850a19b895214a541a75e68f)
(k 7 12 0x79a3d3a9313aa50f33351e8d0912e4cd3f93208547c5cf310eff528cd07f892a54890a4bcff66a1d4219a7f21c868cd47c5c958874887f05943a959aff0611fd3af346acc13a83285261d441a65fe086a0d26917992f1e70d25e9d1264ebfd0ead079cdc8ba0d3a4bd5345cf3508932cc41966ff2a71706d45d1af34c84c94358d3b2f034a455a3e532ff11e3ccb37fa350ebb))))
(br 80
(k 7 10 0x21c4d8f97ea5c494fe7ea4423e2e45d0741ac41fd26234fd43acc41d22c30975e9622527f59bcc1fb1747aec4bc60bfd3644c4e9830d182ff4693b166ff7e879bf52e1ff0d1e6b121abb478245265887ea2a9356cec286bd10eb31f2ad8acbc48982122b32b62aff0d58986ac84c186bccff37)
(k 7 11 0x83c9d1f23e47e5625e8fa8d2279af44dabe355fa12295a3e71234329aafd4990720efd47d86b902654649c5e9e45ebe3cd0797aec30c619e6bd2666a23e47de6bd23ec37e84885ca462e9330c4cbcd1ab3)))))
(br 97
(br 125
(br 79
(br 131
(k 7 14 0xbb0e28524450931455ea4d63e12a42aec5cb569a2445491248a9425a8fd05356a9728d1aa95b898c456924c5157a9358f9d42768a222bb222a96a92786a1c5266a939497eaf451831a54d51c52211a5f0be4a90646b54938611268a714e89509230943490c9a49065252a5514750e5a9c9c441a350a292524ca41943272358222b111731f0649c6a28abd4428d52154222a8564d255329)
(br 141
(k 6 11 0x3f62257e3e7125e23582b905295b4d4a47a9d4e24a9dc2e53a608415485ca74c12a44e552f5af97c6a90a2528544442bd53a2529ca1494c4552287292864e552f560a0c254608f2713f4eebd)
(k 7 10 0x54c445cbf42e6228694947e52c11118ca4e17e1e670ad3562a86854b54fd4644397b11919214b48387d0c4a4bd91a1e2f5291aa94d7c5ec8e3e4650d12b232b71f2522a5156ad24ee57c88a5b471fa9a939afc7c88a2a5e915afc8cbea31aa6092954896a93291fa9695d8fae632274d516d4e9825b553290b97eaf6232f)))
(br 63
(k 7 11 0x6330441a2220dfab1083889aa60a9488849274b97e88da0d8223f0f0833d6530d1724ed0715107116aaa44ecea43ab45c8638795a12a47d72631dd92a323e609fa88887d4c7aa234709d305eb5f8d8969eb0f15b194465eb3)
(br 75
(k 7 11 0x9d8a93ac1ca3c6c4ee0e51e365f17a8382ab3b41976fd88842d4c9493a5cd54446365cce6332f14a598a3173073f4b3b55231f2525e84ee729798d4626a94a32491eb3923e96831cb5ea7113958966629538ca160e28c7b2a694c66224d4c522247d11106a194aa5ab0f)
(k 7 12 0x122ad21e9790f49c88cbdaaa908510abb2f53a324cd245421923250a9d4349795d4a61e324910d64ace63ed55490f17d46630ad272a988a3208ab25396aaa46aa6ead8f9dc6a942232889fa9d5887709d315765f5187921a9ba1486a32912755a0954d4f5838953d623292324a60e7ea229d13b56820deb2983a230d10f94850ca61a47d2988b55533f0ad4892922283c3552b3))))
(br 89
(br 75
(k 7 11 0x92af519083a7e362e4c90f38d93a5cc665efd1526689196864cd5198f85265f1909cbfe331f7e9190fd64a331f1226693a62cb60e15325889c4326368393920f412344de0f2d1158d92d4560ec99a8434bd9c9f30f3244b67264c1d8a3e48d9fe83b25fa4e44e5fefd18a2bea9c3e5a88c6c86a369b89cc3ea7070ff41e5e8f9494e52d9bbce3285)
(br 100
(k 4 6 0x11a7ea148388fc6d0742a7c4de3e7a90ea9)
(br 80
(k 5 7 0x11915a2a5e643583370ad4890a4358220e79c35530f1294650a20f2548925235829f)
(k 7 11 0x1e6a588c9460bd48714341d3a3d48560a7c5493e13b2f3fdfa27488aa5e622a48952934455a2449d1114ea7d0b1915a13742a75e621aa94384e4b63f6967121452de6296418bef35c50a9d106cd4f888a744193a275528515f8fb04ad096a22714e99a1e68da0f191e6a5c950a4445cc7d829f15a32892aa4f586a1e1e8d))))
(br 131
(br 75
(br 135
(k 6 10 0x86ac45e8cd2149558cd4968a35090b1909daa7394299ac5236a9a763d4aec44e223e50ca5414d5aaa90bda993a509294dc889eb2f071354c73b14245623535494c58a32284f51299dc455283)
(k 7 11 0x495156aaa4172fd41976244f33787d1faa13165e8f9353f5270b946dfa5f20d3f2d1fa969ea3d53e0d55ccb4fd8f8d52148fcd45cbf45089d8f9aaa98ab249b8a92e4a12995f1393b9be9e2a6215072710a1727720de7334f89cac442a85292522c6a6812229688b54d429d262b9979351532922a1c6730d0ee38ae63f19))
(br 79
(k 7 11 0x214d51765499a2a4be0e3291530d35856a4a4a9ac5497d422745690aa941c642e6324bd354951f549422e4a9468d51ea9292a8d152a13588533492a52c10d55092f4d5ea4a622a941c3c3895210a9d3548f906b93184c62ad54389127435a86bb07da48e241aa652c9)
(k 7 10 0x4ea0c949164565e49454ca67f3708faa61a4e856cdd4219a2b53a435533f41c6454a5e2a67e10aa99486aaa4508a93bcbe2a11554b549fa763ec905eda442c6458a353a4651111948a355a4fca4ced4351929315195088ca4a2148b8aa744690610b5d45543290aaced1f2baa19495d88b543d51a1aa42ca52550c35530f)))
(br 143
(k 7 11 0x2b4799470f15a45546c90d510d43de6a11aac95484eb245491a64a2d5a871115c9aa2e5e657c2e5e65195b190d5304f35cc3d1a334c11e686a526aaa5422b42a62ad51155cbf5929f0f35484350f19568712e4a9335234f8464d5548c551a441fabd429aa56d469f0951d4a52e632f34b8c1354fd18254a7c526469bab4062d65530d9b84aaa632f3508a92b45cbf4276b95194956c559277)
(k 6 9 0xef2f4fd150a9305430d25a1aaa97a8a92b4d5305430f08698cc55888aa1e43e1aa96a90f09290aa17fc6450c35e6971ea529522947a88dcee1aa96a9822948ca1aa9799494ed5a7f)))))
(br 93
(br 79
(br 125
(br 131
(k 5 8 0x1114a4d52e49304a4ca63a1a8c7e8e25cacc399830ee63518712356747)
(br 151
(k 7 10 0x1fa9315b2b7493ba8c90a5a0fa324ab492e5fab302a54631d264250e5b0f10a4e9722743a92afd25285a488512a2cd335312ab996c649185fa0859a3c389212f92a1c68a9d0794a8c13aae43a8fa4292e304a9469393cb56da2757b11)
(br 136
(k 6 9 0x2875328610a7750c8fa9c3c2f48d166853b84da848d1dcce5195347c5cbf9434d9493b93f085508a33cd7cbe0ea3c8a950d248aa651f23)
(k 7 10 0x10d15242c5410b5f8ac8c28a85a4c5c247214a626293213d62e1eb4745e1ac10a9215131522be5f428a93bc56921325cc55172870f9694749c96c4c96c3c9695318254a8ea3177ab54a3a4e57e46173238c94351c284bdaf92d4cc8e262f451d534ccb45c849dfcce1dd4647d262efd))))
(br 131
(k 6 9 0x4a42ce5e2526ac9de69710d2e4b6436963ccafa150d5085ccbd2f191155c9aa50ca3a5ca1a275f94b2428652354a308d324e21dd72b39792d0f2469532521b194a5e70f)
(br 137
(k 7 11 0xef431192f8869c4a93b936f313228d198892d15f969c4949724ec65e62e4990f35c949a9c6407d79a74b9afcb5fa971fa6a9e6888d57a89199c466cef34d87e9e7191e70f598fd21ec121ed5246216324a494a332d87bccee8d11a26c8509b4cb34a98894543d822640bf234cd15fa1524aa4b29435e6a113510a7d4e8bd51d1748c59d7e8a5c8f50fd3e97ca3a468b9ddaac9)
(br 89
(k 7 11 0x27485133251fa4c91eb91193d6b63d5722ce9992c3c4d495bf62e4ad2f3ce1e092a5ab9b3c5d2b085a4911216b72f8ca5c30499ad84beb6858c83fd0b19a488511942d2417d0a9992a848a895a870f42c56e5f194292f10a8a83ed24b98bcadfac9)
(k 7 10 0x32485a5e285e642c50a5ef337c6426622509394544c943117a9115244aa8633232468599225421c951a0a1a49ccea444a13d47aa22929cd32444a15250d24aa48914a9731979c3c888b98c90d24725508284ea8f21a990c6c113586bce1e9b0998ca1e06acb4f54ca344ca86462a68bb244952628c9337c64a99470f192495194685ca6ca9152c90ea54a8692234fd3d44951aa14cc8d1f2b)))))
(br 71
(br 73
(br 125
(k 6 9 0x4a58395aa7194442a5aa7e89e96da4aa4fd8885ccfc7e8daa4933538cc8c18266a04e21e48d5c9393f557958712e45491b3f91854ae4409c6a717)
(k 7 12 0x1fb2b2563f60e15325454fd91854c34979527ec543a932495e70b9ba84668a91a4cd9287e99b2b4a9172cd0712392cad724a4a7aa2f39b825ea99d5fb2b0ff95a6e66c9479a554225659a2363272929fa494fd4bd662e72514db9bf656ff2c717092a72b3b9c2c7e91a2c57229b655266f2341c643f6563d47aaa49b972fd8a8d58589bbcc2e6563ce6efd8c895cbc4dde7191378c9378ac2e0ec9))
(br 100
(k 7 11 0x7da572310b1742c2a4c5878a98a9177d859cb4a122e9490e858ccbc9090a28d2396a2e8a9157d90b7ab549192d48e2e293177d88748c5caa71716650bfe32fd0a3878b30ee419ee5e0579bc551985c1c25552272b12a50a2553750897a1f4353c4a98a42cde5a234a92a29c93796c660ef3)
(br 88
(k 7 12 0x23283026622f5a1846a6656464959529937c8c37c2c0a987cae76ff1494283d61f0b48ce61eb0f41cfb14991cad463f441e766927f1120e88a8691a16f5418419a4f521566872562732b87850bf646444a1166858c8356936b48ca993f919bdf71721a1429522e25b0f59a1632f3)
(br 106
(k 6 10 0x20ef32229b8429ea8d4565723286859253d51a4455a256c5235461a5113d49b8d24e50a41e222768ba1dea7910a889217aa35530f2460d27aae4a921e2efb)
(k 7 13 0x91a2e85a4a7990b3ccb29d12546acc7da2a45e4a4a96612f496870f14392c648bbec2353f929f72311a85acc7f1110f3ece62327daa5064dc50cfd4951a96cac88bee4624b0f4b496c65e64652d599a443cfb8b859c952d858549a47b2228d42e46f525a87a6e19b4311b2b9189b94348e4a6d3786d2552d3f492b35e6a1)))))
(br 75
(br 127
(k 6 10 0xc54655a6a849943197ecac3564679a6c232999289cc65374adfa1254cc3c4c89cd250b199790f10b190a1058d954990a72858ccdde6b3)
(br 135
(k 6 10 0x256a99672f12b0c66abed461624bd251a4914c98d67172272303493246c942e49da58b9a9842d252d9bc65662f454e6f2d8985ec95294b42ce5a88a34a58b39bc660ef3)
(k 7 12 0x1dc9b8bd3d46799bc9b83f53279cb56619291c56564dc49cac2c69e438fd2521c4995cd3c495537ecdd262e45750a96a933779ace322525cacc9318a0ee6f7ed4c4e9724a4a12a72d4c89d1fab949c646a9398c94917b531329d2e45cb55fb117d84649e95a4c8897a4a47e11ab90b97e93d26b312d8cbce0f2f)))
(br 100
(k 6 9 0xfd4543fdfa6a9472b03bc5daa4fc5f0a9879dde7132322528ccbd464bdfa2927ac5daafb096ca496a7441c565e274a313a94a5af387c1c2530f7990f4542163246953290852f53337978993cdfeb3)
(br 125
(k 6 9 0x26efd444d545c2b4a33562e232469531191cfc355470f15a445329b828e1f21099a2c45194e8851669910a0e2bd32a8e5207717d46a1c45ab2f)
(k 7 11 0x4ac4ea5313227373fc51885cb44ec467e44456a9296cdc4453329979fe2524ecbc6f3fd1b190fa1aaa356896bce262a4869aaa3274ee21aa33cc7fa1a994d871444ad1eaa30f5a193b839462870788a6431513518278ee28e573ba1b550644c770436774341a26798f359cdc356221ac88a522a52986a0e762cc7779c1d1b0f))))))
(br 100
(br 84
(k 6 10 0x7d9abce3e7a879c7cf53fc6c4687acbd0e215261fc8f95de72910a15aa1058a5f4925e595e73743a163245462a2a978fbfc6288b9e6b110f58a1c4851534a4d0a1518bca5ea8f)
(br 72
(br 126
(k 6 11 0x1325ec6cb910a3a97a7f0858c9638aa1c9aa5e8f90e1f71b2e4fe2151f1742c8d897899398f88531632f326a2e62a46d0a9f04deca858c95f03a91f559ca7a974de3eff)
(k 7 11 0xc51eb0f10a3fd8b191eb0b0aa38c544b847c850a47c858a842a322f48587a7c4d5194298b1742e72a31ea4548f2428aa15fe8588ca14859fd261139697b3510b9cbd51527244e5a57e2a854fc6c456524b66e1c47f4992d17246d29388710e31b2320b75738d4d0b154f91913e47cb447c5617070c526e7fa14938c82663f3523e23c8cbfeca859087d04d4088747a1447b165af3))
(br 75
(k 7 12 0x1d4c51325e8551a55b1511949919798634653e4644fc6d073cc8c9eb3923683a3315409391632d464f3478c523620d494dde68aa73197fa1483842af62646c5eae43e9729321e5e4b52b11314b9cc7e8a8146c8f22ab98b91944c46cfa2aa8a5cc7de60a7cbd2b2ba9ccdd0b1913d62a8a48539514fa2429cd649cd14aa5cc7dfefd)
(k 7 10 0xc528a5c8e617b35314284bd8bd14b9308871dc4c902bd2abf44f90e0979b68a875ec543989cd25028584095469798525f641c5c1a61ef3478318befb0fe4e51b3188f4e51b2fc3c85a0d3e3ec979e70f0fb8ba264e52f3ce1f451199793e1c51346ca50e85))))
(br 75
(br 121
(br 140
(k 7 11 0xfd13a549d49683a91a93548931332d4ecd4a492f2769620f2f3fd26132552e4911729d4fc948fa5e7f93a434ff3f4a10aa3ea753e4dc7ebfc8693b4b1fe4f896a74bf534c890a733108f0ffa4a6e96a7265b29544deca969a56285)
(k 7 9 0xa928289bf48f89aaf51f90a2247c9aaf61a1a434aa48d296a8a7c4893a668693f936bd92c3c2651a41d130815e91a4cc96a208d4cc4e6a16445e3e2a6afa7e268928a2269f47d0a14552e4b1713f132aa65fb2d))
(br 79
(br 126
(k 7 10 0x5151b2e48d9732b28a1c4675cd2c83cbca49721337f89d4c0e233ae6962744cc6c8ba22b99789893189a641f5334904988ae6a6fb11b09d1f48daaae65e7f8a4943150ea3882a9c452ce2ad2869228c715cd54a4ae29ca16a719)
(k 7 11 0x2b45689d4c9210cb392272d42a3492a5e3d51f8d8a4d4e0e23f1b292a9c1c43e432f7d8a32b689c6ca4a270796cd44bcff5681d63e994884ad31a6a2e97ab48fa2254e5a994e99a28d254e44565256e372f099ada36ff15b2932b97857e5a5f8d899526723353983d4d0b19))
(br 127
(k 6 8 0x8aab4fd0bd97a36132bd92c3c42895a36852a64dc83b19258dab5260b9a6a731f2722a72b7ed253319)
(br 73
(k 7 11 0x172fd2b44963254c96a74b97e99c7e8fd96c6c2e632514194ceb97ec7c969224b5194291b4655a7f1524e8b94b522102cd274a98bd8da445e92b4eae45493a3ed394ad722e522717e92d2744553a48c64329193a83abed1995bf44eaa532272fb23419a48a0672fd03f66f65525259584ccde7319428fd2a446dfa88bec47e2a3f485245158d87d4ec655b2f)
(k 7 11 0x9c9231f0f548cbc3a91a8f05cbf656237353f48d91ec548cb41225cbf656154912e673190f93d636464adbecf5979198892f0ca48a364b0f11e8ca5a21495a3c4e50b19339111397da32853d4692e5064b44ae928ccbd394461eb1095a8c46c9511878fd4b5198f8429330f10a12d5a5252d1231f4c9153f57b3710a2448ac64a94cca65e87)))))
(br 80
(br 79
(k 6 10 0x3f426d077da322831924b078a91b969fa85094a95257994921f292371942b340cb0da587fc95296686514992bfd0a0ca2652939a349b3f5f6c1)
(k 7 12 0x20c42983372368ca4a9bc3c106853f563173fc494d2494853188558894a328508512652cd52bcc2f5173fe562a4cd7989d608f93ec8a93b192a55a930cd2a519153113047dbf62e30491132609224548556cdc66a065e4647e95b1521f250a93066f0d859134650f085334cb3710a54c35e61198a952ad0ad8a93720e32fd30443d0a66bcdfe87))
(br 125
(br 79
(k 7 11 0x1d4858bbf48392197a32215177ea747eb046083f8c6850e2911329492fa4a766a214264b996a44556221848597a76322754546c45caac468a556372f0734c9311569260923531114e97ab97e99418c5f2650a214216324ccbc94a330729642c44988aa5cbf53a1514cc6c51ce5071325cbf5221fb1f0731a4b93a89942c45828d)
(k 7 12 0x28c42a943a9824e9524654a20d62334266daadc3c7520d1a8f0b97e982465392a55a1525cbf488b047e8fd8ccac232a548952608fd30573392228cab65e4acad30456852aaa7aca506a90758cb345688d608835487ea726566c5d1e930a906951962651462a4cd889fa2a51e8d8b8913347aaa4272cd2a51e8d10a1264de3e7ace44ca1522232a5669965e87))
(br 70
(br 135
(k 7 11 0x48a94a33044ea3e29525888a5274a931bcc7a92d444f5257258b9fe1418ca728527494a22cd222a979a3c85851933292162448579cdcca2144e5225489c9950af386856a1452a2e79b34c122e859e6a94792527266c65fe870c21c49ca8c850f59ca5a994887a8a58898488d2c18cf9a282d9649990a153a0c31f09d4c9f28560888c941853a8f11b41d223e4aec64c28523e2532588b059a9f)
(br 79
(k 6 10 0x2664226672852de0e22e5254c96e7225a7ea725b429073cc9c9fa85266969123eb7888986ba5c42dd5d0a264f324a5cbf6969d1fa8892945e4a12983a371322e4a6972520d0acd)
(k 7 10 0x296730b3fc3a91b419229328c1531749ab47e892a050a14a854882a94a854e91147d52f31fe4962e334ea568a92150b3fc6692945d529341890a728525a4dc8342a745451f9b86944506a979a3c4895a4194b7993942cf386832a1442c2c8f952f39b82a5e737215fe87)))
(br 140
(k 7 11 0x29442a3c4e885529330b3fc034a44fe4ecb54a2a44e91e8558bcc12254a64ee33486aa6228719a25f15334f325e4bcee79cb466c453a2c458b3496a224b5e63cca3444668aa319e661b8a750a9f1fe3cc8d9fe79ab4fe3cc9f11e61222851fe29a4cd965f154e885256b19fe8f6692f1e6ff20e295e68d93d4295a7f13a334da2226d5293d42a3d5293)
(k 7 13 0x11b859821531742d1e23d624453263042a44cd1949d96a224789d2a5324452d58bcc85a2a66885bd58231431532f5488f554a1ca184b686857989ab049692d3d66a9d31917066a75826320ef33f8cd0b9a4a229d25a8513a608c1a1bd6169f)))))))))))
(br 127
(br 101
(br 67
(br 93
(br 100
(k 6 10 0x24a8d2144890a9517fa5879156ce6313610b2124e7dc552ab113248897bec8ca64aab3092a56fd4648ca4f734189b29a9292b7ea0c4ae963f525b398e4611a938594c5372581845d3725465e69d)
(br 120
(k 7 11 0x1e49d1fa2cd1b0725227cd2234952b5f24dc0c76795a6e4dc25ef3a8d9e4a8d13afb4cc744d94b839357dc542aea5bcd2a3cc46acd323cd4b19c2ccfc7d9aa52de679568fb4dd2b27c9a8b26a9f646cfc9bbcd3b19)
(k 7 11 0x7cc7415ac19c8f97ec5c7cc048ba6e272276a299b3c94515214cc3415d9f8aa91568cd589174fd274e8669224ea0c588cd2653e4ec8c8b9213f55152d3e23d3af32a2214913367eb346c649f8c6272951cc830fe3ca4d6224c8d244919e55a0994292266c648ba322352266a2a55598132651e66a6323448cc68b8cd9fc653afb)))
(br 89
(k 7 12 0x3ecc90fe8d10b19192fd1f67887f649547e91a284b18c88ca94aacd22a1659a7e8cd01acb2a566a36321644dc993291a917883fcdd9223f194d51522a8e83a8b2a524632cd7da2c469fa26a7e91b1f0de9bc75e2c11478a8572c6323ed1513966c665e29547115649fe6e10a66d1c264a53990a48cee2ed3)
(br 88
(k 7 12 0x4554948c90a2afb07311d50a4cf3bdc6412740ea2d58ea3210af3232d59092110b197e87f1562ac90f94e63e454fd5090120df619c5927c50a4c838cb348c8f27e88b4362a4553a10b0d4644766e456ce4f23a79a028b23a1e4859c9e71749927098c54f24e87d4295c7f22a80d1d3ed3)
(k 7 12 0x1ac19cae35be43086b3e51a93a840b2cd8e89f484504b339126f986b4c4bcf96983262b2f0f1455a64c5faf95088abec4ea0c9a9fa284c93c4d7231f68b87f0799395e1ad34faf48a9fa3f445c65e24188ac64fd508fb09f3c9274cbc44f8739089f8a9430652c89fa971d28a4c799069f78c6441a4640d232069199c7f4db253a15c0d327498f991a848ebc582ad))))
(br 79
(br 105
(br 88
(k 6 9 0x4c4214792bc9c4e63e47e8e274851494c62a869e64ebd0fd3363e13b1947e4ef326a2971f7e91f4c62a669394c49cc650a47c2fcc466c653b17)
(br 94
(k 7 10 0x11b27a4a99b1f0f2498951f6793343c99b578d9dc19b013ee361694f4c6cd0f14a9153c8f112a44942636699e3f471393364a80879485258a9294e4aca7279868cd1e24f4f25559b1b50c4a54d498c74b8fc9c4893a2752a15c2ba0c7ca4cf25554747d9b17)
(k 7 11 0x2528ba3ecd14745e4247c253572af0112242c64c67745d9ab3119495e213a998a8f313a9945e4223264a149d4a9230f18d8ae8fd5c4052124b393c63625f2547e2b470ae256e22744d8d34d3a8574c91f79c9c928566734b8f9212bc5cf2ad)))
(br 120
(br 131
(k 6 9 0x24f150b9569771917622abd2ee6a3ce4e1e69d0f2ad14b79aee332f1e63cd7a1e6b926294af53a46529232f35da5447cb39a8b39488fbccbb1fa54479cfcfeb392842ace32cd)
(br 147
(k 6 11 0x246cd2545563220e4a7508cd2d3a24652d3b19454ea66d3491a648cbcc115a598cf204761a4679a69234c8831e5e61e582ad13d7d8cd4f6024854b8aa3ebd)
(k 7 12 0x24c9d17acd0b92ee322ec5dc652a4051966c8c91891cd46698cf35c9355ec7c335018da460b6469ac9533452d26919e69d2b4b38c89d3ec60c8c254eaa68b34ca0217b357dc6ece771253ee362f45ea0c3ca2a5eb0c9099ab39a895a3e632f5fb47)))
(br 125
(k 7 13 0x90895339392aa144862e0b99cc5d074992127f3913327919e43392a1173ccd4d523283a557245d075d966262bd30c2ecc661a562a17a2f587271671790a449888ab0e4e464bd232bb0f241e324a53164c552a2b4bd2ec7902ac664e8396641d765ed465e20e93d44bd262466a317589271771790a749391d41c8ec9e5e0a161c9e42c1)
(br 100
(k 7 10 0x12545d1941cfd45491af47ea2a90acc4864649e96465274c92320e2e52cfd25e1331f4c697155c841d2731d2d235e8554c46b20d629d1198ba4e49e9611795bf442c6566464256332713d92891274858c87998c5e46bb)
(br 140
(k 7 11 0x1432741c1326b9cae49ca4250acc97a964a67e4fd210fd5cd2e2e0be2aab43ce5e1322ed4696b905f295e6b193890acca5ae51a9d1fa4a88acc50a1321e49d2972179c9c7ea43171170559cbce970746aec24e8398d1709d91a6572254266466b22e8f5d89aa7f070429bc6b9fc5d662ecb320ec3508266e6a1ae4b11625093f59c1d06cd)
(k 5 7 0x2ecc13f45d9832711d6689d242c13b8c12eccd1214cc364e334ad24266b044959a90aee2e8d))))))
(br 88
(k 7 12 0x464ce2abf4325199d9e62333f8ba143cd31206465e6354b3271aa7dc5e421f7178a9e44742edfb190c97e8c99d93214b1979c8464933159b822e32fd2025d919419933b2327da646485955d90aa32b0ae8b8cbce4e24323242fb1312bb24939517e8f390c662e9d22e22b3750880933271395dc5df615c13d2629507272644d4fd5d8799cc5e32cd)
(br 93
(k 6 11 0x2cc8c88cbec8cbc455d2724266c5e32794988bc647dc9d3224e4962f2122e49d178cb351a233372a679c9c46c5d929d2626484b08e939391919246a74c18b86f3cc4849598a4ccea1)
(k 7 12 0xfb175155154aa43191218ca745088d273277d86723f3727e4694241c9e32cd1277d9a60a193bec93b4e420c66728422e8d49e3afb12724f2547e3ad366b04649820c93ce332740c5563292bc5150f3145e261830e3f1564a553a494fb20c41a644666a404f392a359ab90d33262a34c264934e8a527cdd179088ca4c8d09cbed3745e3269a959ab3)))))
(br 89
(br 67
(br 96
(br 105
(k 5 8 0x1d53b3b88d1d54210ba4aae9f428650eaa15ec94868852f64a8e8772f64301)
(k 7 13 0x2164c5fb030756aaa4cd0ee1d5424749cc96164e4a1244cd7c81524f3ac7c3cceb030eaa146883c75210549d4c52363a4759a3ce431f1529ca0640e422459b25a0aac2a4ee5e86916d9ba0286a4a850992ac97a870b92c0d1a1ab211e70d0854d952293433f94985c95430f2524750f959294e44f95b498f91d11abb2b66e0d28d216022344690a9f13e8e88d92a859af1))
(br 105
(k 6 9 0x549dc3a99262a664e6168523a2163222a789b4910eea911597a164a991425e885a869f22ec9428a10f92c5924fa1632fd)
(br 69
(br 131
(k 6 8 0xa93f4cd45454962669152a682ab11a47515525524751538bec2728d428ab25c8d3886690b3980c642b4714063e4fe3242d9af1)
(br 121
(k 6 9 0x1624688d47552335210a98ebf5433726e24292bf63ec926e15c692028d8f88fcde3af107f9b854c0c28f4954d0e4b0f11fab90fb3858e429cc7cab8a9b1a4e6f19)
(br 106
(k 6 9 0x1d4ad2428ea4a8cb248c92587885c666e47487c9449a162b4c99dc66ae23a64cdd0f0ee4291a475424bc6424d498ebee5ea9)
(k 7 14 0x3c50f11ac90858c8a110a8d878852a5f664cbc7c9928c9190fb3287dc7d0346ce428633154891f464532332550de22848d0ae4951a8eb2450890a3b45043cee55a2c95150b235a15932f54ab447491048ac6acc7d1d455f2ad02c8cb15568998ea866e59c2c92214d5b377891d065454852f91d454e31f2b2a0897978ad8ec9592193372ac8aa4aa104b9c6ae9315a236562ae9764a1632fd))))
(br 42
(br 168
(k 7 11 0xb13cc20d52d50bb46a644885591a64c1cf30f346992d5549dc4b8ca21a99152d508f264f354c951a3f448952f3558d50d554c95e20a91528d92bcc0be97c951a99046c852e5481e737ac8974de5ea992b5593031fabd)
(br 159
(k 7 11 0x13746a644cbc4234c9428ab326063257a4e4bd192859088190ac97e903216bd08546c052578a4423cf31078ca154acd20e6aa4a23cf32b44852546676d53b8f1232928b2c05259da3490a3292b250a1e31d0f3469570d1415599278c9606a9)
(br 66
(k 7 11 0x1498cc1c1aa79aa4def10d641df62a61e4dc2bf41566429ccec495fa1ae73578ca348c9321bcb2ada4068a92a355226e87c9522c91aa839253552f3ce6a1aaf125f21628978f179a0f3b273571924e6ae4e60e79d263297)
(k 7 10 0x234839aafb122484a4c54929ab3954b244c9596a846a65222343791ad554bc415664a4686245fa192495e2d50c93c64af354891122fd15a325e6325aaa90912a55a50d0d495328d26c0c132f14b99a26522264ad24a8aa8b0711af3125789598c8f132692d5549a42455a3c60e245fabd))))
(br 159
(br 84
(k 7 11 0x4748d5048bbec6a8d53b841b5483d74ad4982eeae8d42c643f4f32b58a52856cf64a23b3d485aa2350af10c524a8ca3ad53ba0620e92c5c5891a6ac650ac91193c4c9838c924a5d79864b14a54c864b1525568f132492a34928ad1763aa16a91725f2921e51469649e32520e3f55d97a4a6ac650a31)
(k 7 13 0x11a9918a4e63227c879f69ba651a11a9964a14125469b532f110b465062f556264569330321e8c9328546892a3285648879f72f21662a3297ab48f11a509928526af3908ad294c512546a15e224af108592b2449a764dd0b197ea44244a58390324d1e43c4887f52bc4a1798f13eca111a50c650acd))
(k 6 10 0x46984235326d14a46b348c919558990a57993303468c564a443cd07a0907355f635426ed54191a770f3558f341c97d7506938c89eb55e2099629dd0313b3493781b5592a9))))))
(br 75
(br 102
(k 7 12 0x257198da4c3a92b8d9a71f1869d9198fc1c9d88dbc5264e446bc63ef32321d4c31a67f3b88ca449d18a3aaac809e6b18fa3c09d8bbc50f79827d4992a529cbc60e3c5fa12b41d1f9a98af126afb8d89289f80c6da641cfd0d627c9149c6e3285)
(br 88
(br 66
(k 7 11 0x4c9e68d3f498c644c6329d1f664a331b2367e83263f459cb4c8d97a465e6c311b90a2a4848dc061e46d15405a645437c859217635d5c379331522e9d9e64cc84b6933398c9548d8f33548b46d158c9a669)
(k 7 11 0xf33541c55a1928cb54db151322658a1548d9b5aaa9071569aa32436c663646428b1f648f39bc0cbd2a84c8e31f69bf43cce210d466a246cf3909944665f154c8d34655a34c8fa3a909558acdd197e8a9465aa9d))
(br 53
(br 144
(k 7 10 0x1a68d4cc945e9924c91afd13249592d50996992b878851268fa76ad2b6b1b549da3e998ccbc4293227c936a8d3202f15e88cc967617a64ab45e86364a144f99269a329923264b563f1b23614792a751b7884ec361e1de321036ad7cf110abbc66561ab5f147469634f88d46c9d6abc49a8992350a6ac663ef3)
(k 7 10 0x15b1520e8f9168dbf410a6f9d8fd79d0414956af48aa72b4a663ed329280a570f13e3f51a13afd4984ea7c7ea728aa4d5a11a50bf41a52646aa44991a9d6a9571221bd93154e50a545150554fbf43b92642ce533191e227c8d232937e849aa43263669bf44951fab9e617ac58dbc55a1fa79a2caba5ed31e25e8911a46f64c6d0a23246636a911b8cbf44ed1f8dbc5ab3d))
(br 141
(k 6 10 0x5724c4ca0292af49a8d33268a1e29ea837f3894580a4b1f2762be0d52b4eb4162b24d326a4298a6abc63f47)
(k 7 12 0x47c8f11f2511f8ccbc54864c7d32d51471fd03214bd9b854b245250b198fbcc35676266065ed443ee66958569e64d494569c63e4ac2a59206146952f378c7e8e24cab264bd4bc5e933250554c97a1f5928ebf45e9638f8a949bcc2b8a949b566e8b1fa2844f9571f0d2bd5686915c3493e1a47d97c7d32d3)))))
(br 79
(br 102
(k 7 11 0xfd9292b1254ec7d079abc43bc3c4d4fd78a1e2749309d2d9571f8c818c91abc95a68f06523e2e60f350a13f81a6a3170c2ab46c95e21de1e143494048b9171125521e15d1c4692244c6cef2569b041fd0b92a2e49426b5779c7c7e8f311b573f64b17252525573f64b077891b2031f28e504bd23729abc9492c5da606998cc234ceb571fb172022864a41c1e3285)
(k 7 11 0x1e6911f6698fb22ad35e841a1e7da7487b04ee214574834ec644293a60bee0f2f0266371f6987d9e23ce329d3044eb4c7891b8791f69d1cee244799acd3091274d32ebc51f3ec4e89d79c662f2122e7e9763f51941cd34287da4c8ba1469af53ab1))
(br 102
(k 7 13 0x10b071dc839e6206429e68d8bac48090624b170c6799de1e47c4e633077d93b47c30e529d8c32033b18cee8bc940df018fc1c4691f1fcd2f37893b69a940c28bcfc834e9018d91b23679a4a9d78917305f69303fa2f25818a930479a3660c5d2622c8d11ab92a4eeab)
(br 88
(k 6 9 0x552143cea2354a5215162a8c93ec7e90b191551b8b837a14649a60ea90a9499762ecf3428a53551520e8ba15061e7178786aa2e2ed1d4560e9320e8ba15f69d)
(k 7 12 0xfb13a8d324d306aaa49d469f6699925721e7d90f4e9dc2a51a2a5f664c1c4950116de264880a3b1b1e655305560bb254061e2648fa16ab6989faa423479aad52550ab54a2c8fb4c3cd2f4951d4998610f46aa456878d95e7196aa743052612c4688d54982ab182933b84c94af10a527655549828d14ad30d38fb24ae4f9b864a446491a6a95a2acaa8daa4475266a8fd3ccd521f2546a762f21))))))
(br 93
(br 131
(br 79
(k 7 11 0x11ec9135187278a8c38cbecb992e17352c8e95788792c417c471c5e23c8474ea55f6930991c50b255e21c41e62b277daf4938858c8f123ac13f4cd19a58c547ea3285a48970c38cb364a454f13f49fc652aa1)
(br 75
(k 6 10 0x1e6b1214bd14210aad438a14a8fd58894a32a16699c12f5eab486a84c6334f1959194cc58a4c78a32f38b9e417335434f2438a14a91966866c950d9588cac479b362e9d)
(br 67
(k 6 9 0xf32b4830d646906f112545552c91397989faa4478d623a75927da147d83cab4990b142d329d41af4355524ea4e163175592b20de215351054c66e73f17354915589e454a75f693)
(k 7 11 0x7979bc4c9192b111a2c4c37d89d22ab164a1424a8a975e27d82a5399f9398bc6454a2afb1199f8b9959658bbc52a45c9f9398ba0cab0f24ea2afb58a4c9b9f611a7e97506455624751511a6289fbcde32518719668f13348a9e49d1294659a78cfd2aa1))))
(br 125
(k 7 11 0x1e49d49c7421e4625d27190978c86724224e3297a9a66466474913ebd08d6192e43847cfd2604ea1e329312ea12f65ead24249e5e4745091742c842863acd47b048688725c7d15447d5e3227c47ac62a07943aa4c109d3065e09d31a1eaf1d1574bd3a0879fa167221de31904f4388758c5526d5)
(br 71
(br 149
(br 80
(k 6 12 0x97075254cd27c93b0c8e30d2e19b27324c322e66a353a27c9318a8cb0ccf252425892a3e491a6461c64cefd0c321f279089330d9ac1)
(k 7 11 0x3041e506a92c424e4bb0e3212ec3878495527924a7ea75921aa7eac4548fd4eb26768504a96266ce62e2b456aa47ea749cae4668aaabe9d7ea73270354f24ecee4e3f62e8d8c89ea1c66c5de2930a93e5393f525438b14b82a8993c983390a99c89d13a21cf2a990b544c846a7587258788d26ca9079276433725de303))
(br 155
(br 129
(k 7 10 0x1e466a343cd524e986174694cc3c21d524c9454c4cd2e5262a4d2f11725499a3c8608f24851b732daac4a8999099a19a8d2a53a186cd608ab2169930cf2a10d52ac6aa4a42a350e1595593325132d509d2a43ca86a2f3908f310f3cb55630d)
(br 80
(k 6 10 0xa9cbc215e7213c42c632fd186b2a32cd1259092a589863ce7e254cd2c62e9d13245c37936990ceab2e655b0e4a49d5143519061c64b9d464b21799e424cc39092930d9ac1)
(k 7 14 0xf3354b115a5890f799e4c11564698a2ae1a33479276322ac66a34f111aa902658acd3f5562b5e219b654699c43519799196a846aac90aceacaa64a790755592146b049e5243f6322743051aad1154a99a8192d962e93054c3517468c38787911aa918622ecd46a7443a764e4fd8b90f79ac6321fa79ac45164a21c9598a759285)))
(k 4 6 0x4f9632325c918a8a85e649a0717)))
(br 77
(k 7 13 0x10ad50f2f30f33f54248d9208d92a84bd7899caba1e7888d2428550b048c881d9de248c43ecf0397878992bd12f27b5778a4c4c64a4c50dab87891a648adaac947d1933197c0c3250a1513c99246d9d0d81bce6e870b133864c0c7c992bd4e8bd5681e4c990a4a86c0daa28458af4508b186c0de697)
(k 7 10 0x2072f0f6339521e3032f53afd1262a606d509d8787ea4e322f5e2ad062bc539569213c4b1275aa1625099c464c2254b15ca75fa972064ecbd11b03978b1264930cebd0b23d8cf037e8931e23caf44f48d3da5f03568978678ca4c90a4a86c0daa484cd246316072f099909039c9192c681b165ead1264c442c35624ea06d5058c0cce2332b45d034ebf52f37)))))
(br 97
(br 71
(br 80
(k 7 12 0x859e55af111f6992efd232a48f134d194569a116f1798d33054b2f08323287c9460bec92c7e4e47d2e274ab1e6799bc8421e6a8d379c9c97908917e8d32ae2a9524a182631a6f3a4860a344dccec534e520ce839ac9347e320c11de531f23ec555b347e90712afd4e87e9e5563f490b35e6b1)
(br 129
(k 6 8 0x529629724a4b90b9bc3c1e6cd4849086f3cd9b25528214f33ccdd5af10794899a6088b18a3b9e466b063eab)
(br 143
(k 7 11 0x2c4c111b8c962cd0ad328f21198da959a27c56a153a13966c9d82fb0b14eb244843490a959383cc944e6ce80a6f211fa1e6428aa54ee2424a91d4e4f366c9d4ad315a22a614a921454f213d820ea52a2c7f66aac1e41d4c990a5462b355634c0ea69909229524e62a323cda6cd52842bcd6297)
(k 7 12 0x5c87934d2a6099aab1823ecf108b37c659aa509b9e5a6ad0f14648d20c4e67ad33581074950de243da72502bc96af1966879232272799bb4c469373c8d34ad5d5a55c8cbcd6285093cac9f8c84fa56b978929484b17d8fb2c59a20e9b99af111afb609372ae9bab5a693))))
(br 75
(k 7 11 0x3cb54162fd0a93cb55260f2d5508fd21a62a157b2b0f6798559c4d53ccf28d855bf43c9212a52a2a59af369c7c419625e8509154769217e3e752e4465529ca55aafb07dc7d523ecf15e87ed54fb2f48a9faa11154e5f64e6331f2152a1c464bf4455923ce3285589553ec850fb939fabd1e294a32a12724e4858cc7d9b07)
(k 7 11 0x9328487af42b45493af393854bccab46c33556c112125442b3636214adc847e90a952821a9412e90acd79b4cef1f17a0a91de371f1213caf55a1493aaa5aa474143298ecbc4292f93c8582fb19217a6b788f14645ea750623e75183292f5f64643890afb0858ca752a1068510a495425ebc59b07)))
(br 71
(br 96
(k 7 11 0x4a49927c4e63e0ad27a4c2a4a4a3e3ace4eeab9b89ca4cfb13e808ab24e731f93c84b386b87a1a80850c750f40480a3a509013baae6e870aa8da02495018f89bc751b40493850c74ce11b010ab1d3bc7d56cd)
(k 7 10 0x770ee7b079c863e10228cf50a570792566e0359ecef210d2958fa5c8f9329f2424a8955083ac84958faac25dfa465e22644d8638fa8493908a526493127271924c9dc80842c9592871423263e975488592f2512efd0ee40519a189712e42cee798fbc446e0223f256488779aa443d1d9294924e0211b010ef1d8fb3556c5))
(br 79
(br 125
(k 5 8 0x1010c6958fab4568791e225e428aa643c67a858daf48ea2e4a51d9781e57a49d434529642c1)
(br 143
(k 7 12 0xcd0f6a192550cf24aab4799590f390d6ca194b50dfa79d242167290c94f212298ab2fd50c4c84cca55978c6c7ea42133394d434d65e2f34a94b50c8529a9a95b50c5d216b2f321679895494c69966af4436b6a4a0292879d054b908a192c1d6369329280bcca4a0292aad9ac11622ac2b92533c5d5a0c2fd12a9109564a143ccad266423252af15e8429e4234aa2364a52c85829b)
(k 6 10 0x10a2432550ab42150e90a024861ac10c94aa4246e02304f386819339429830f08742c550143686bd)))
(br 75
(br 125
(k 5 7 0x23f1b0c5404834cac410680c6d32bd1197883ac7d3b14a4c962a1909154857aad)
(br 143
(k 7 12 0x2541ecea235362aca5a42773c8694749b4a845cbd3d08d474694ad74319163bc842472546c5cd6ad11d7e9521ec9b090a34ee7956b145689099af312a236799ac31a365a5e67790ab4d2142991e69b0b4c84d6ad97af422dfa3f4ad5e88b4c8fd8b901254336924ac5de6156792745ea2efd3cd36b1)
(k 6 9 0x465172ad5ac92c4bd0991e4348699d942c9568f358858a64ad1f3171622c5e70d5e83a90a50ab41567956b14b10952c55a79af53737)))
(k 6 11 0x7e94224a1dd670ba4c90b3779aa58a3ccfd588fd5e850c74a1c3c1531d17b3917a673ce6f0d1565ec05829b))))))))
(br 131
(br 79
(br 93
(br 120
(br 101
(k 6 8 0xb319b3311a2925ccc5fb1326625e2657c2652f25469154ce6a28d3314699cd6332f13f09746cbc2367e234b997cd64a2528d899592971311a25d3a5c9314a88d50cbe32f3)
(br 94
(k 6 9 0x4acb444e66979132549998c544e4e24c62644c718a9394abf42c8f2489015988597d013e88728c2a9e4e23ec930b39c62e87a16a33cd2b35)
(br 80
(k 6 8 0x4bc8cb343f48ba5f1966c941fa65a292f42ca3a5e266167d8a9193f4a91facd14759a364b13099468a5a5af38c84ccbd177e896bce1695)
(br 73
(k 6 9 0x8b9dc95a8c3e95b3ecee1e4fb47cbc4b97208e25d4b469de6227492a35661aa4725cfb1311e4a55d1e7312394b45df695)
(br 150
(k 7 10 0x3cc3cd1a23492a059ab30f24951a1959ab910b99a264c5e69517212f17264fa0c1a899a65167254686351c3d946478a37dc5c44c8f0b2320b65f85bcd2a690599e71744d1a4bc4a8b966c5e6a166998bc9ecab89c5dfa49410e2695296cd2972f1aa929254abce32234898be9d3344794b3ce6227f3189a561677)
(k 6 9 0x668f3350ea226550ba793eaa4948fd92a2e97a1651d2f43d4b2cc4399b339aa7497a1642c3898e66898550f33542de695))))))
(br 85
(br 59
(br 121
(k 6 9 0x4c48f354bd284a2a5a0b32d94838a4a6acb6329d07d234aa4e925354f2a90a94390246b048ea6a948a1252591e65acd)
(k 7 11 0x4e8f2953346692d13a3ca5b474ad0c1e6961c443d3a7ea2b434a99a73075548794a91966b0c50e5a42c98a52216b996d0ec222f5b096c3e8f43172a1c2e6a25a7d2f4a90f240a74a1a5696a322a87860a36a2143254a552153417e90f13a609453c953419a87ec6440a632d8b8549311f53b41464abafe9fcb61713))
(k 7 12 0xa4a8cb925410b96cc59a2f48ca5a0c9398f32d89cc41e5ea5ebed2a42c66c648aaa44b62642e664cd133ce4ef50919687149d0b3caf4fa1fab1232cd0f38c9fa9522a6083c9023996891454cd8c92d305fa54c4d425f0cd798a9254a32c446a32cd88825aa09e5e727187331526099a21e96bccc33cd0dea334335e661a55428f))
(br 100
(br 106
(k 6 8 0x32c52d2f44ceea90792752652531428989672f65c548c92665824ebf1310b2fa4bf46186b2ce96173175895f8988f1866b11a42ace5e0e2911e52b2d)
(k 7 11 0x852a48bbf44890f45d0b2d21e7e91743e5a4d50f06a4acb63a152aaa627710b96a1e8f92a747a88b9e47d22e45d229596a2a1627d7e823e2e9322e770c61f62ecb4eae46591a5e9521963b9548d0772acd53a1c47da86913d50a2f45855596a54878f52565a8512d32ea29d0554293aa9ac92d19696a74a917a65c5432e2a1f65a85978499969d15297885afc544d4858bcb62729))
(br 125
(br 97
(k 6 10 0x11a3d53a17d0a4a57a19572a30429723ccb5aa4d48ca16529505ed268a1c4a4a144b50a959484e982548f3492323ccb5116a9732f)
(br 151
(k 6 11 0x3cd1471255290a4b04eed52e46a95d88ccc5e91999a4c5c8f232d1a514b910b2932a8c8886ac648ca74c13f6921ab1d4a5196588c99572b3)
(k 7 12 0x9d58acc948b943432d1b29c1a8c3c91d4450f4e89a97c889c4cb86832cca3cc543cc45722344b4a32550b599498c12d5cd2d264548527f3526b450fa4a87d5ca5c2753f4b44ed466a8c8b97e9944a90d15d968d5185e9948d05e90a3318cca46a8c274ca50ac56717)))
(br 135
(k 7 12 0x1494e48688d2862623567254b489ca43b9aa2345c91b43518770813ba86262221325cd0e5a8d59cbc354b93c9421cc4be4a80a22949ad1a1e49528450842a1d1a8fa1b0c26493a54813565a4bc35c9d3a4a49799a9292a466272d282f514366a97114690d19a4fd2b295095b23b132225464a772b692a3c505ea88ae47a91996b5492c34f2f3)
(br 140
(k 7 10 0x42c4b69ef32263f45ccb65e25b3526ab96696c3350a25a66cd57219642bf4989732d6ad7c19de6214cb868cb3f45ccb5ab4b08589879a44854a892994952159a86a842852a4289525e858a8f321c79a553a14999a1499cd59a1173cd96951f44e8771f59ab35c917869153f458a62358992c4b959cb5aa97)
(k 7 12 0x9507aa659a3c89942d1444c953f92f11d13a1861b341849179a55139389511b13afca41f4b34c8389e48987d7987d59a653a10acd13a25ef32268d6692b51227351e727948359e41ac7159a65aa44c9d3348bcc44c87ec4ca38b9f4519621a48ba353566acd7297)))))))
(br 101
(br 140
(br 92
(k 6 13 0x1173cd5a469e479a548b94a1263fbed1f4aa8c929133a8fb4aa445193524a3a8989d5253fa674b1923cac6a612eb33ed1f97a2e4349abc5e69d22a9aa3e244928ca8d20d66cd)
(br 88
(k 4 7 0x1152948da1a850a9a2f51648d549d1541a74cd)
(k 7 12 0xd527448a5431a8c97a3e99a7e8d93acd0ea4c8873c51a428429e28d2954609732a2b2946c51c3450bc5221ab51454356968a92e6b03ccff4b4692f1311a41a8d3a244a146c3f92242bc43f90a122772a6495227f4688d1d4854b9069d66acc86889947538a851c6dfa10a988a4bccab2f7885d1e26a93525f15989e4a32b23c65ec321a4bde28706122f5164893d4515418872552e789553aad)))
(br 120
(br 126
(k 6 9 0x28ccd0912b498af62622abd518b30c6b912a32636bd9ad4c469124951f439390553c9d43262a52e4a4953189a1d5a1318987d519256692a635c86726b1b106a593151c5412ab998c4d7b47)
(br 154
(k 7 13 0x86d2d0e8d2524ca747989d618649ac95192a3236cd304334b217ccd3ca74c60fb2f21ca31323c8c924a54cd3f92f21c95186a9a964a91b64a8ce2bd2a29692d4fd226091b54d4647c429224a53a252591a51b2566acc3f9254e8f330420e8e79a752f3c8f325c319e69d4a85d1c44bc8ad4cfebd0c94a8792be474e98d460554c9532ccc615c9d79c959ab9)
(k 7 12 0x4959a19b294eacc435154968e4944cc565e495e6ad24a24b1328ccd19295a393113298c951597ae425f1396a1a226b90b34c992274b35cd1c648974c5732f9283364ab39491b147599732d0a38fa570d0a2c4ccd59ca6be8d1010ad42a5e26126304c651ab42e293a5822c793aa4c632cae4a58631824ba4cb24a5154c50d42af6a628ccd4bd861328fcb42664aad0cd1e49d4c51f92ae5e727)))
(br 100
(br 78
(k 7 9 0x1625ccd52714bab8fb52cce236a34bcb3d4cfe4a4c307998d4e4f1511d494fe355539387f1562a24ea5c944a8f228cff155c87f49c3fc55635122e43851cd5175c9350aa5cd2448d057a24f3550562fd)
(k 7 10 0x46c46d7a45d732d1138d9aa1e4955cc542f6366a8899e572fd1720fb2aca51b0a39545f8dcb50a24e2166b1b0f2b98a845d5a5ec6c5eae5faa31519486344e3644d7a3d5251ea4a9ab2d17a4ac5451bf57291))
(br 125
(k 7 10 0x17260ca451962a989d142c197c74a3c549494b60859972910f22946551b0672172911729d272a5b06a28d08da8e2a2526ac5458ce50a21abd0959c8a38aae5221631d2528525e970b13287f3c8998ec553b3504ea548da1a94a8d2f61c9c4191b11531ae5465648d9475ca8d8616315476a630496ae4244a35cce62efd)
(k 7 9 0x2ccc1094acd9a60a3430c79b06528d9ab273f4949673344be532718656636fd5e844b346a89946d444884b4e82451b2966cd44e62efd598a312a4d4fd5193566d1c4c91a939019acbc3c8934691328c957ec5d7297)))))
(br 97
(br 102
(k 7 12 0x18242ca494a350b0b39aa4e9711e6092742c9242cc123cf2ab25a4b4c146e7247d2d948f220c6b938f51571124b291298fc051a0faa3106c154c3c536222cd0a508854d636284a310659a16520953ba8c50a3d571914a495350d72714b1914b0b9684191a8ca948c88da3a16b34283ccd725508830c121507273f49cc2d7af1)
(br 151
(br 120
(k 6 9 0x28456952304a0aa4ee1f48f3ecd54287eb0492aa543490ca42c3190bb0919799ad4a0c24e98d732d24e7ea16bd)
(br 125
(k 6 10 0xfd0b97ea5c4a4bd96a1406b4aca4d51aab996a444fc8e9418ca22796aaa447cea5e8a911a47ccaa394b047aa223d4ea0b6a94389725a87a142165b272a65243cfd49d7a9d)
(k 7 11 0x1293546ab0424485948b34e9aa2cc9a9fb1f5ca5c488712e45cc9d3a548a9508d50b996a750622a54ca49d2e47ea2a2ce5ad54bc642449d2a5aa06b54b550e1398fa4485274a994b24509ea9aa86548355429124ec11ea9d1ea4a4f56aaa4d70f)))
(br 81
(br 172
(k 7 13 0x51d0b4d5110a9649f660e1ef512e7d9dc2e5fa2e52224b1b434b95493b1f1927892e47c8f879f6850978c91f182549a447a161e234857d8691dc85788a9215932911e3c55a4e887ab50a8712e1dc8578bcc5692d4a8c1274a97a88f9e41ca1642d1f7ea54eeab12d55a1e214a2a36797d91b3f435c9de2bd)
(br 186
(k 7 11 0x9d08594972bd13a5290a1c43eae57af113a439e65e8b921c5caf5f615a7724c879f68507d2e62abd789e4429ea4663eb88894384ec64f1798499ea9291c9594a343ed2a254a9448bd49a5c8a92a1528a97e3e2a4f145447cf2ad0f2953b89ca54c1274a97a8911f4710be795eaac1222ad298aa54ee498a97a90ac9)
(k 7 11 0x23f5f0932f48ef12bec90794648d2a63e0d242c7d1e3ccd70f0fa5e87925a7d5c91b3ba5c3b8773d66a428b92763e3c49d438b9222795ebec2a4be3049d2a5ea4e4789f48f9e57a304f1095a3bf4a926a8f98ceeab)))
(br 74
(k 6 10 0x156b31f3b8ae7e9c4851927e8358ab7d9c48517255a3e5a0bd8d9aa5c9572d0ee4297b39b3a441f6475118c9925b939193250a2152e0e2ab25b0f15a4990b19326b29d)
(k 7 13 0xbd2142156643438aacf15ea444448556a744e5272720fd42e3e65309253548fa166593cb5562348549e1e78b047884bc34ab3c4e24945593b0f3c5821430d3c55a49d3f252256939d45d8ea4aa121ef52b6998fb2530fa3c4449d3f7da1e3ed5a514c150860c9d3f3bc7daa434a11dd0aa9)))))
(br 102
(br 140
(k 6 9 0x244a104696c832ae664045591ab98fa3c4e94a4892911a4bc5c8734a8cae84e4fef18b883202f185865267255244ba175711b92a86a685)
(k 7 11 0x1292e4ab07d54572428a8ca5422f4912525d12232b04b9559fc244b955c2c9c83cd35a7a8713406525ca3488a3a2e65a23a96aae7223f25252a4d54a3a26a49732d9a92d0c15cc442ae023cd73391e6a38c32946c3c94a5a0d3492864a10b294951a2f44293a21513490aba748d8f8abca5391834942c9411246c7e4ab99a91b47c2e66a47e4b177e9352725ccb616f1))
(br 96
(k 7 10 0x11b2267310a44ce6d50bd2365a186961ea439cc2e4c21728d39cb626ab12f88a3a9283faf66a1565c9fc439728d9c81a5293fc4c10c7f46a1d0b0f0b9468d57e86523546fb17a6a87f3291a9287f428a1216b21726524a692f54610b291ab2d0b94b51a7ec9626f1)
(br 78
(br 88
(k 5 7 0xb908aa665aab172a49faa8bec4c9730f22a4ba1e3551525ea319)
(k 7 11 0x354445ab0f22a6ac6442a2a1234b46842bf47ad44b97d88a9225c9fe1e5d12e8a9152e8d526492974979685e85d7a8ab3ce5a7f0f396a361e4b4d52151509946a2a1c4994b9aa6b0d53090f39a2a20d0f42976322f52d12d388934b62b5114994c3c49852652a395491126b92ec95e3131327991a4282650a8d87847ce25c98df622e79cb52928e8fcd52526b0f10faba1487af5e2a3))
(br 72
(k 7 11 0x103530a18a90196ca464a5ab90ab3c63e3c4ab968f125296a2aab5e88ca1f2943425a715eaac51d1af1928ab24af180a1c4b485788851fabd4b885c943b915494e2bd648429eb0111f3d4d72546a8c21592236858c894c3c46d0ac92a68dc662a234a129f0f29e9746c4b91ab90e28aaae5a131b2a14b19478dc5445e3285cb496a7e7ec95e313)
(br 81
(k 7 10 0x54432bec5e9732d0ef1932454e3264849616c94663623f19232155933f15318e1e8cc6e72193432528dcd4294c28dc64324838dc2e5a850b97d9922b4ee0aac9428c92e57afd0655c87d56830c650b5283fae447e4a8d23e42c92892f396a94d229430a167d5e94728eaf95f799fd0b2a64d68e85c6d0af1)
(k 6 10 0xd511989ab456ac48c89cc652d4391b1aa8dcb49ca5b1958a14466c6a8885968ad2345e9548589bc45c8789f4b91551b1324697a42cb6262f4855444c9425e8319fd0b2d4391b4b4552f48da1562fd)))))))))
(br 71
(br 97
(br 102
(br 140
(k 6 11 0x10130a72a501847980976955586f27288964309229cc7d4a7714621e80c7d4a29a9729562690b129495878a52c672275768523a2452a4cc6b418b121576a1)
(br 120
(k 6 7 0x9ca6b1b0859a8a52ee5e10242ce441977499dc9452455cd4c626ac12149da072546903146692149b8bb92a858b29)
(br 135
(k 6 10 0x12d4742c4ab3cc44aa8ab4e529968f3350ab6085d90b294e8a5225374a65a1113885580ac4f24a5432704b545559e6222ec5b50a6126a4493523b06523d4859ca349c86927e4a8bb9ba8652c5)
(k 7 10 0x8aa530311af525213f5dca58aa118a112c5599494e43d6bf012be93bcd620f5589e4695d9290832ee528d252c5508c50613198a30440923391cca48ea02445e62e85d9de727955cb47e9128888fcac4b8ca508f31d0f2bba4825556529dc88a1672fb))))
(br 151
(br 75
(k 6 9 0xc596a2aa5274285767911218b2d8f8851a48d5da8c7a98a2562a314957e88cc5479cb42987919d7739428214f51d9e47aae4c914242c653ab1)
(br 80
(k 6 9 0x8d3142ed8b3710f5690b3f48ec653a42cfd608fd315765f0d62148aac53a60846975768308ab253a3151948894cb5153f57695)
(k 7 11 0x2ec9390a5da745694a42842ac5762153a83079215761267a90b5f51845656472153ac90935c8835289340c855685c9bd46f113a889ea31549428691ea44a94304d242ab44eac4d61e4234ba9d0872e95a589a44e4f20f2b13898a2228cd953946a15770f0ce568f164895214789faad25a7eac5764fd391a48540d1f1725986b4654b2d488a50ca1c54a7aa8d8227f192071d11a7ecac4a51987a153afb)))
(br 88
(k 7 11 0xfab925c389563d54624cf5469010afbd602976290f156bb23285ab62a790c564862b24d250895156555d88d2552efd14160e1e798794657626ef5649190fb43e928c88cc6d92638a8fb2368ab25197e84dcf30f176fb21e969124b4c53ca5c98b26728501dcb4fb096a92f538c3cf23d4fb11a1eb2d4547f0f5c8bb0b318cca8510afd5442855a5da1f158c8fd2571511d4a89898e2aa122a7ea15929d)
(br 81
(br 172
(k 7 12 0xfb1430f07950aac5ca721e63a46452bc6020d6692861e314a528469489926f12d3252a0573caad5a305ea3c4468f2fb325260ad2b8c1af98c076bb4695a8734cd417292cb5224e8ad0d29111a4e922c97e846c3c7ebec528792e4c244aad831f04aa4b2d4893a29469285e2f30bb4b93b7d85524a8d12a649c61e85)
(br 186
(k 7 11 0x1295244a45dae6be97142378572ed2f191013cc79d3cde4ed2e26a429c43ccd2b9afbc443a521e49a9a485286be254b92b676fb0891ac5292a5710e79aecd24643ca6a8cd249542831652798c543c949550c3c42d822b43cb1479a249f8959aaecee494c525542ab0911e52a6291d13a1e52ab94984ea5491508f315b35348799e5ea3c4913d50ac9)
(k 6 11 0x1191e6f123ec92323f52d648b94d5e35f0d2428bb25b1fafa5c2151d18ebe49d394d5e623f414d492a84a0a6a8543c3c2ed8218a25abb3252a3055b353cc7e9831f3b862c943ca5542ab)))
(k 7 10 0x969e4c90fb4290f3c4f2ad08556942911e22345d9dd560ce41a3542c10a13264e788c943d0a27f193248c91a2350b0f5da745591925dfa2b50a1732d1569cb2442943194890f143193253a176ab214fd2320d32d4654a558c542c94c654291049aee325c99250a76b295)))))
(br 93
(br 85
(br 102
(k 6 9 0x23aa111d5188cccc474eea39fced1713b45eca45c96c4529468438e9154747acb56303206509ea444889494e63a316533f8793f1032867f2913181c5de2164990ba9c9e65af3)
(br 88
(k 4 6 0x7aa34d51432735f81c5445e06fd0f23d4aaa9)
(k 7 12 0xf2c10773cab481a4486881d4421cfcba0f2936288346aa43c849cd51740ea21112aaa494a32f19f8219e66d0ee550aa7914291969150f39ca6b0f0939a9e719046cfe768ca2e42e2af100ab353b94e864186d1e5264751781cb6ce9501e6821e65b037990342e8610b4766a779d90b25b5b4ee2e0c5a091a85d849d8a9282c149cd42828eaa52dadbce7ea3)))
(br 121
(br 120
(k 6 10 0xb31e53f13f2764a46525255aa2a4d5a49dc8ba524965e02daa65f256ac0c4a99aa12669b8959f84e6b65b97a4c2852a0aa5b25ca19799a325472d)
(k 7 12 0x22242ce44e94658cb426440d17afac65a972a21ed9a2065f09952529464ca4890b464f69596a8466892c0e5e1e4d2335422342a52fa8a5a796a91119a1aa7954c7421673192924e90a4fc3d4e3033ccb5630f2528c8d53d52523259526495429da88a924c2c66e8515223546f59c8951424e937495232f122a31aa42ac65ac9))
(br 133
(k 7 10 0x58d4539172274b19bcb44350e4b5aa4288727295499394544e90b2d58a0c20c97cdd2622a8325a7ea2b3758a841de328a83d90e9d968969a4a14c93528c12b318bd649b9072f49bc420cb32e94310c730f68313a934a88510a835188acc53b1069bc5d62c9)
(br 139
(k 7 11 0x25a4fe76830d21a5034688340daaf114681a5e2c4cd9fbec4ecf54196651b2458899895234fd81ac4a19684186928563338c88340de27b1fa6292f2c66e2be254b19ba349ca5a838c8b10b19ca04468b196a2a3148d2c673316489528c16c832ea732f78856d642328db28fd4b4ba9ccbc5089da8ac5f693)
(br 151
(k 7 10 0x7da8c388f25452d4684e952d57d8a31530378859cb454a15925d106215462156610ab181ce487a661632d444a14189ba1eb1819ec5092b2cd92455e2594b31e3039b8c923278ce45d418a4acd3f1528ec0c88cadf693)
(k 7 10 0xb3c644eb2421bc49f8f132479afa8c7e8b3139435073f8c81e47e4764ac44fce65193759827ac4d51ab3f4186924d034546a9192d9190b634a35073f788a32c458946790d549a745491d152d52353a4748d51854b55633f6488ca7483153030a96a8ad46acccd28c5488340cf220d034e8518e67934840952792028d42ac61e87))))))
(br 102
(k 6 9 0x3c42e4c6172637da32b11e2419620aaa546a1c526be2c492a5a9489bcb6728d8787f27294a35e2f31ea294a9244ae232910ba8caa63a25c30aa42c8c15493943d727f4691d0cb1121e96bd562ab)
(br 88
(k 6 8 0xc915a9715649bf44199215496bcd2e8510f4c90f5c88522a938ca74559e61570fa486943c8cbce6e25c3eaae0221442a2c318fa39a751b418851ea42c6d92a9)
(k 7 11 0x9924c2a53249bec878553ed0f54a3454b247d90664956324fb0ad9dd64356061b5267a87abee5f5111a40cf5418832365e555484c95a87bc4488614488d54aad828710a47e76273190d246bc62e11af17988520c3cd0120e5af1858f510b8da5a6910b8da1592a3)))))
(br 97
(br 151
(br 78
(k 7 12 0x2243eaec448896aaa41ec499157a94d521063f17d762f4711ed72790fd5c8531c48f9ed5210a3897d769514a10a4a8e25098d2b5d87aa227154b34508a12547ea32833d8c94650a1264738ac4465fa428e22147166acc9382fae51a1333aace32cb)
(br 120
(k 5 7 0xc51fa62aec62a944586aa4cf2a90719691522492b168e3247914a4698a674985ecd576a3)
(k 7 12 0x23e50a54a88629777b40e5aa30bb8c8c55265acd0cd52862a4ccd599392332d45563372323358a7e8fd2723baed46197290eb3909530c64c518acd528fd10ac521e3165acd59854e331521ecd232fd10644a92315199bcb5628105dc3c3ccfa8fc64489fafb26a8fcb5464548ca5a5e92afd58ae43f5662248b5492d4a81bd261d4c98faa4f2d5)))
(br 135
(br 102
(k 6 10 0x711633546488aa4c514912b354a65a8d84d4aa8cd250a2d7494444ecd42765646c9d59cece31f058cd4a910ac52f8a941896a1488a5a7159d1c9a8839da560e3191a4559e52b968634ad3abb)
(br 88
(k 6 9 0x629e4bea31192a5067b18a54462d15524b42e65af54e9c493831906fb2cc9cc366a0bf3962886aa7154e63285)
(k 7 12 0x2f50a21522b328450a74418e223f6310650d45aa20c50906d54eaa42a66a1573526a42d1e5a2a4559c4859c89d0aea914747d5247e5ad50ab27488a72a98f8ab2a4bb7d9c485aca542b8a93145ecd68e46c8f976a48b99a91f2ee832b18b531773b07946d5254e6a25a92a537562d1ca6215192347892d42b14268f5a891f3c831a571f8daa4bea3)))
(br 143
(br 102
(k 5 7 0x1310fd3ad243ca3739272949291133946929938f3237394a66b2d0753890132c9ccd63632e5319)
(br 88
(k 6 10 0x62aa49d0b946e72fb1fa9cc645c88ace6364eb245587b13a3ca7271808b3a6a5f2cc9d0e2ab2e5924e527465e72d)
(k 7 9 0x284275421f6c538aa48c9162465ab32229c939648fd237398c91d1568ed7c46a6a2acb97ed1e5a46464ce49ca364ee32fd1922ad2528522465e72daca548c93922a325fab91f7453c9192822cf3b8ca44958fd4e6cec98d9354642face2ac64922b97ed1c254b92f942224793cc50a46ea46c4f1925fb3d7e5aa3)))
(k 7 12 0x4d48524a8c8858dd9c22a8c9e52d9a92d3250a8da8c2ba665d9374b465965352168ecd1538a896d9d538d8712a664a72858cac446e8e54464a8f2d46c24cc99ddd546192b35887715c3c64a4de2a8d93596d1d9a0fa50a4c8cb141c552354cb50893598c52854623296a8496a32c54ad643f66262a1a508c5434a1ba91d0fd455922865b2b2f8969c48559ac42999659b36be6f))))
(br 101
(br 151
(k 7 12 0x126a13cc24d3a6a8b2274f179ab449932b9192b315a4b49d598c91272d5c87893abd0934eae43c93aad25a4eaccff350b5a16061dd53116714992d0264ab2556bc5e72725a3353a24a7999a9d5c807979d464af156891274cd10e4e99a48cb5668d22e508933cd174e8d512679a2a9d0aa22d0e22d264c44c9549179bc55a24c4ebcc9cbec79c7d722e43550f15137489726acb4cd2756719)
(k 7 10 0x56976a323a46a8e464235926acb4feb315a1ab1922d671f1664593a2ecb93c8b946c5e9e5469311956864a8c244c951ae42365a464469aac97e99ab3378b33252d19257cb996a349c8bd1aab996992fd0a3335722752d33567198fc5c335661e23353abd13a2631378ab49690e66accfe1e2ad172950bd78b363ef3))
(br 93
(br 151
(br 156
(k 6 10 0x315154c9e658c0c8a9e28cd8c2f5039ba520f649c54cd5c963465e2671039b8935c919789e42c4cd5988510ac508562ace520faf3788932cd732d)
(br 167
(k 6 9 0x23481966b1a648c85533459ae65ab107d286263c4d64b42e49d64963193f5067b0b97e85ca8c6a972b19685f4e86a9dcf293)
(k 7 11 0x1726acb4f10f181929274f14188cc5432cb481a9296b5566871154b57240d3a789ec9692d788988fa9d284a61ab2d59bcc2845f1dcc65183f53a852c6061dcb91723b9e49d4981dd3a3e9195094de619b5126e495aa5ccb466a75664b41ee5ab90f24c97218e4e2e44c962558c8b946a7440c932ce2a172b396b546289328e6a4d435a628d0d6508ef1979bc46365)))
(br 135
(k 6 10 0x2c486a8c58c0c4c9623c5aa264d596acca3a76968ee898a32552d2743c964b181aac2732746478d44f20b19b994810eeab13759b565a28f2d4d49283b8d6639391a1dcb38cd9458c353af3)
(k 7 12 0x21ab3ac5470c6819131223ca8e826a8319e562ab2323547aac6a2272c53251915a4c9aa3d563518b87740d56244cd3c5e60b35895c58d1c518a321499b29aa2acd51a4354715995459ae563170589c5662c52647442933653549b8956a8b324ccd5cac62e559030d7171e26aacde75f9682e4f1356be43cec26b473baac469aa8687b2c878a8e6a1a4cd0d596ae563170f18b88ec0c96a7317afbccf27f)))
(br 151
(br 78
(k 5 7 0xbd23287a64931f454a324b519798f31c572b11e6cd)
(br 150
(k 6 10 0x1325ed24798b10b121d02853f9152442148ca450e58995273707a899216be9146915216323345462e9162ca4334b19c91564926b911a264aa154b9588b1284992243690a46b250ed5)
(k 7 11 0x1374a4d543b1424e331527224e3226e8762a4446562cd2a616266d466e6a972fd16210ec9409723f5aa314505aaa912962a2a47cd554b243550a8fc66c6162455323cc876acec2c4c91fa3248d54b550e2a5e7031926abd6a2550b18c8d55499a2e5260ae49cdc8a99a54ca42b4465e67554b550e8b)))
(br 121
(k 7 10 0x11911b2d078a365b13334336a23353a1e2a307aa14aab111acd969fc548d578a5a19339514f14b5464b5624b59b1f23a928d594a32338a944cb14585c9565894b4ecb16aaa45192589bc6a2232b1252cd4e85899b3716266d1e5b0f)
(br 85
(k 7 10 0x22d5248845aa63a469c478922ad1925695132552d50d51722a9c6be0aa7113aad3f82ace48c953490a9629eb011fab98f8154e2a907f328e29d0896a8e32d87ac44e63e25a7f12d3fc3c549394684d58c7ce2cd)
(br 139
(k 7 11 0x162c913a7884cc748d3550e25b1d11ac95189cc642e5272d1aa42b25622f59b5f0134712e4dec9518ad214bd3543559248cb50e66810afd10b15649545ca329d1aa64841a14d512671afcb5627f2b2494712a8d5464f1ba838c748d292d59691919c2663b2d5199a066cb66a356334925a64ae5631f)
(k 7 11 0x1293c5926a9fc94a1a454fd6a941234d578c7c78a1a3c5aa8cc3c358f115ab111564b54fe2b48e9c4992c454b561f510e23c63e1e254d661e8b0574c90a389aa2449b9e2495aac93f866c0464962710713fcdcd587cb437a9e8f92d096c650a549a44eae56293))))))))))
(br 135
(br 79
(br 89
(br 139
(br 146
(k 6 10 0x3344794660d4460a43350fe5d92d2f5354653a485392332d488276aa46cd59af315a4e99a26a33632431fd0a33542f12722769210a4885ccbd3a5d21cea3043ba74a4a151f0b)
(k 7 13 0x51bc485096a74cd13a85adcbc55de2d5444488f14295b2465a4ebcc9aa725cab70d27a1e68d2e5491aa60d450b9682359ab9524a4d6e5e18279d266af511134c8dcd54646c4e8835250a525832f1723d70631a8cfe4e511222a3119ada925ccbd76fb1494288aa149d888b96084e983492e5761394b51b5f2362367f5ed45191493fb4df2524a4c45ea4d4d507f5ece49ac6de32b))
(br 75
(k 7 12 0x4bc7a9e21aa7ace4ada0289d150a2159b1b1e63d65e9d13227480c6d0a6a9e72d1e67a8bd4bcd51e2a33ccff510fb54d461638f99c9d92878d5c1e3638f99d2d275aa2644cae4d51aa4ca765e09d5dc951347de6226b39fc2c5f689d1c1e266ae6be3c44c9e2c9a3c7e3735111354c319a51925444d535d4eae0d7538d842ca4b946c2ed5b42b543350a4ca765e2152d25a9d282a489d5cc7de719)
(br 67
(br 96
(k 6 11 0x11f216751427f1a6224755587f3287746ce42f65a224ca1d4d5508694698488aec408833287f55b342bed52b68f7c9323554251d0b69a142932589a561575f3cc9ac2e3ef1)
(k 7 11 0x1a664a8c5e8bd51bc43f9e211e611a4994687f27e50e5b476492f2349686acb65ec95d8b7a048f0fb94d1d0b69a144690b6991e101a3a16d33c54649478a931f79b344690d47cca69a163d44665a5e933299788f19b1d1924351a993c64a43486a84ab27e8fbc5e691))
(br 59
(br 163
(k 7 11 0x129264d5242978d5216521866ac110a4d478c94a1a37210fe5dcbd3a0c6559e27f0c6bb609743248da35221328d4e85da34f1609ac5ea521a7291e2bd8d91b3c44051a699d49aca42868db4d3a329e2bd1433faad82cd2525ea86194c9264bd092bc4ca3c592639a880a4a9920292af616274992f42450a6693a32ca5a6a3)
(br 171
(k 7 10 0x8c894c052569a8c78891274c146a326b23228ccda192989aec80a362522753319ad88d085949331989cbc5d99a8692d4a626335358f8a321478a441771352d1a78a7632f30d621496a4a9d17ac92324d63ef151869a8c78a159b0b)
(k 7 12 0x19269a8c908bd2665a17a5599349264489824ec75eb4310a669e31b0852429d336220bd9abc48510acd8d82aa746b0b95e932a3146cd92c2c60846a449d216854c885a0cb92171b5ecbc4d64213a60c74274bb46c85ea1e3358f85da74a0a6af10914d89d468b985b364a184bb2144d5e29127632f3)))
(k 7 10 0xd312242bcc23291305426b0814e8c1488853348ca6af179c7c4b51dad89d306921a4a109d5899a858c8609e3498f86f32602132a33364b0b0f1518f52f53a66878a74a10cd7aa04669e289608bd19232a649c8ab2846566b0522216f1194265294d92585a84495138db24408bd2663694b4d0b47)))))
(br 105
(br 96
(k 7 10 0x92906f510f0120221dea57043a14a1b36022949090ebd0fecd7aa6c8b8834392fad8833fcac2f4f52868e1ea811eaab435364bcbe514570bd7c9422f4a12adeb473bc4c5248e0ee5262f390ee8ba14fe0773d68e5262f3925a50d7a51deb2708d9e67a852bbec4288f26d9a06755a6e8e17c19d5679a6c85a3e4e28c899ec66aac89c8c519296692128c94902cda4bccef1f)
(br 94
(k 7 11 0x2bcbc61a2e08f1b2524ecbe26830ab51a8610a66c063691866c6e160919ca8c952b72128a56636cd798a3c943090a2659b1b899dc23f214e4994883eace8fc6c43c350a2148fbcc3d4e69966a6c9084ca765e1e442ca451a5e8f851cb4a2cbe8e9d888910ee9d13d96a1636fb)
(k 6 8 0x11f519dc9b23c2ac85809f613a9913aab8fab4518fb5684c9e69b13279a0d9ab115a2865742ca1c7d1e28e12b479490ea32228fab5f6c3)))
(br 97
(br 125
(k 7 11 0x42a549e8bd96d0c559359490a5ea8c17b2f4e87917c949ad82444bd5199c5e88f42a7247d5a0854eaa622054d1cbf6d1224ea55aa870958d91f3d5112f49784297b352a68e5f518b908da5f3510b199693a9525e836aa5c4297a9c8a92755a106bd4e4a4cbd8202d91c8f96a5496ae5ab27)
(k 7 12 0x55c2c27442b06160c1469a44e8f2f521576870d25090a25a4eaec1e52d275771979c9c978858d888c9c2155a10a793247aa35768747cac4393a2a5aa49c50a1d8215d29518d50f2b90a950a1de60f2ad244cd27421616c10b93c8494b96acb47948879668792153a4050b60c9d1f1f))
(br 137
(br 121
(k 7 11 0x9714908e799392ef52842865a21cf208546a1d829b12e4b4a18c93626c8c82aa1471232a4a665a7d2864e5f1520f321465290fa4b6865725a2e5453c8a160d264e434306923d4d554c74509511529d3ea1b2910a6ac66ae0cd3c9522a69278c9430692504f154c743c953211e24ec66ce77)
(k 7 11 0x77038a74f13baf44b53613a789f4fb284be992ce4d8be1ea6b17a919e2869dd4725050cf3217a8fb1de5ad50f535942234a11e54317b2f4d88d0f29b0752acbd91a8f431ec3c8a920556a310e948f15ecbceec1))
(br 125
(k 7 12 0x3bc5c58a428f354485820d52152e5f0a4d4494db582779798c0ef476a82752da390e990ee4ab544bd473bb04c74324e09eca4d52e65b3908d94a5b111118ea5b43a38f518229eaaa925cdae5b394462e08543a3c18d0a5e97cc18715e8bd1453c9ab43319de5ea3)
(br 77
(k 7 12 0x15792a5e992228f09eace1e59b25478668f24790e88a5f2b4cc8c1e4874784091e5ccb4869e5334321a78842c043c99b2508d3c50f2b9183ca64bd18e86c1119494a1969254345c9e28ca1a771025c87a90a7786d0cf23d582f3)
(k 7 12 0x22e21d4626a286a28d2a4648795495146a1e460f52aaac9291d0551ae4a8e9e5ea1eaa29e692f3192524f24690110b49202154e2f5518808e23351b231ea2360292c2eae095468713cbd5e687146293019784e8d596982f521a558953d533019192d5249693a4b4914a972a4c644a972a48b9524f2f579c9e868f)))))))
(br 97
(br 89
(k 6 9 0x9d1351f2c54656218b1f66c6c2229d2be88a15621118c91b62abf1f66a3c92a6e2f49d232b1334fe15287232b126acd8fbcc548a9928f1284c523e45aa50ed5)
(br 125
(k 7 13 0x7f2ec78d9496a24314952e6a2338f21292ace2c5254624edea4b50b391357a94218b1f2848ea6af52f54618abd42c6c2a8a38d894d1d7b4e8a917652b349d252858cc4420d51275521752a92254ae54627462aac299422f8e241aa441956b93c88faa43d4859c9e42acf218b1f1fd222ad772d0a8c75525da752ad5)
(br 71
(k 7 11 0x42a54cd2c41e6b1429ea819fc214a1a98b11e67981aec164a325488b354a4456222228ccd42a94216722bef58da22b13f9391eb5127288ac44287a90b399d911589427911a3a8956aa229d5dcac4054a1ea50642c52e4f222a48a94ab4a87aa4a2e5aa79cb42466a62c6c31606959e5463ccab09d88cad9a1e4a0a322e4f59a9414ed8b1b2768cc44216324ed41afbcd631f)
(k 5 8 0x5710d319fcbb44409ea97ab542c4a92b8fef30b13f976464a9888a92edab2b))))
(br 93
(br 78
(k 7 12 0x11340c7da268cd952322681831a06fb44d19b284297b1391a64434832cd322651f25097c0d239592b46566465f71110348e5625f037d966d50b18ca1a48447c943b90a50c6458c366e4643db24bd2344cace26f3)
(br 150
(k 7 13 0xb33ec7dca48f2e43e92a488aa3caac899f610159cdc59865214c581919316a6fb247134ccbc4797a2cd3255c941328f0f6b9959f616658d4cab8cc4423cc5818c511eb1958a314781aa6ab7d8992e44c972a3232b11323152b4648ccdd0a8759b5492a320264f319b2a728f0b18cace6e156772ce26f3)
(br 60
(k 7 12 0x7daa64acfb81a272f11e355f641826c8f9c89b78cac789aafb51937272789aafb81c5c444a340df689aac819397aa1a4366a286324d84de32f111d0d89bcc5e855456061eb2b518714e4ad11e78a6e7d837bc626999788f2f481a641de1a47aae4a3d42acde58c0daa0ee819424edea8f1ea2ac8d3bc4de751)
(k 6 13 0x4c90356859962649570321abd3d54739086a4aa32c60628cb17ab544650d59a26f307da57032f455bd5462564a25689c0e5e163036ac5410f2f226ab25ebd56849606876a85ec4de6f1))))
(br 121
(br 143
(k 7 13 0xcd5e92d64d051d0894e59a4e90ab1354484f145a36324894e65a112cd4ea341d48d2c51612989a4266a34b125290b54929ab418d93aa90998e88733499468f16a8d51e2896482666ea4925525e3634b49db2cd4a08b19c90d16339389653543a92d6aa1caca3ab19b8ab2c6923557319)
(br 63
(k 5 8 0x5527496a1cb113acd17a439630d1aa4b50e35563190853d5625257b13)
(br 53
(k 7 11 0x354b95245491a236f59a8991aa871ea8da88c92648d13a8da2539546b72527a908a0a428daa5aa485630d1e26aaca46e722829d1ab2d1aa312770d23678972215ab39adc642c48e2c48d2a53544a1b13)
(k 7 11 0x17a46912a321ccd05ccbd364692554bd43d553131462a50e58c34429aa3a93a2156319172ad8b9a4846d45351566a93aa9152469aa8713544a8ccd928d52348704f46c84b1868cd17b213c47aaa62747))))
(br 85
(k 7 11 0x137a3ab68fa1cb133466887568a9b351f251524e90e454f55885891b754b49d66c4447d323c55a1eb1d14757e3e8d909454d4c5132f55891f66c6c469325488d25a89071abaa50e40c5493b1f3d562d5)
(br 67
(k 7 10 0x10d3c455c8b8688b78cec2f4f5a8a5a56d1f4b676a312d2f546235332508b9da531115a1ad321fc999b8bd0b13147f9692d9ca142458a9940cbc3c539ab8a355ea23392b18a8cd6e5a07fa895303242a888b54bd49bab72d97915484f10fe95ab61fe6f5125657c325eac5466b61fe6f2d2b69ba2e76d5)
(k 7 13 0x139a89114e65a8da8c0c52aa5a78c9496ce4429ea62c6d46c905c8a92353b2f35a64a8a5a5689d9784ea34a9466222149a90a62d4d3b8dac4ad8f590a7a1ac7f5185c9fca93151958b542b4d66689c9552d1113d51f4698b1b5197a1e24746915742954918d92f4e9ad321024793b2f0a94653b1126a4298a56deb1b588f52c446cd22a9217a9adaa63)))))))
(br 101
(br 125
(br 105
(k 7 9 0x2949723e91043ca68e850938da1a1e4a3a14aebd2727e91547c573c840ce50aad1fa86886c54f246c3e6730d42ac43c89395d1a13c4bcaf55329453a838906a35290d42b04524a2a5b554765e4c489ca68e192bd2b46494a2fac52625c25cbe31d2e3e9d)
(br 126
(k 7 12 0x24cbd2cc9687d234d624c833c92ab90aa46c2a87d3cb55624e51b5697a27f394b41967220489a4906550d5a493517b2d0cb392b9e572a306a92b395ca442145ca5e5a325499a844d734993a742e6965264ec1081354b927253e6a55a89354e9821ab19081a4ae65abb)
(br 140
(k 6 8 0x2e43565abb0bb9ca149c89521442895a9cb5764b5729129a9794b244b112eb911d32922bb96a429d)
(br 70
(k 6 10 0x242bb139569395da149084bca6a24b5210c9264ab515d897d45729d0a39c93a4348125ad50238ef29a8a429d5d8674b5395ca44a5a725d955489130c25da8ccac1)
(k 7 10 0x4545ca5c8aaec3262a908b12ee72851aa6490d5e9395c8c959a4496a2a44e522ee429d0b12b50a2e52252ca3a96a7c553a2449ca1a6a9e4a7a5e9d5d98c15c5d8af6b519214b62617660ca5394864612d5ca5c4893a651155c8b9589e48ab25262ec5dc4c5c93a60a0c1aa9c95cbbb591b4e646a32a8ad2ecc10bb429833d2c44ec8448865242c94e86560c4cc727)))))
(br 105
(k 7 12 0xc124a98a3e9d139569624e5660ae569834989856d2458ce63e8ca36297490b13e967131672507b1f64215a3e9e6931f23e5889721567194ebf46693142895b34855998215c50b0448892985821950a1944695d9ab3948c119ab32c4608792156263079244cdaa9821e48558a4d258dbe421c57df2795e8f95883caf5222f4b14e8bd266b18a8794e44e5454694b10f395293d4e54542be5830d)
(br 140
(k 7 12 0xbb2143ca4496a429d09521576255722edaa234b311ab966be45d891598b10aabb47842b24059acd5666972c442a964192eb329255666bb4e84ba744eac412e9d234aabb6a8a33345993b2511f4b91f4ea54155023c976254794bb5572fd)
(br 100
(k 7 11 0x11a975c8d55dcb4355762ed0a2e5221aa792145ca4536f91764e84ed24ad2f4f22149d588f909d5da3c2b83295576b3518a30d69d1222453abd08f1ad3abb04ed24f223d46b9089205465d90a47522b39283cae46a8499e5729728a2b5722c4b96aa8c9d8f842d15490971e66a5264ab924a2e46b093cd5725d9f6929d1724893a2932d5db5626fd)
(br 145
(k 7 10 0x172cd3042e51a9d05ca353a0bba8a35830d12a4b5322653a13a995e9154b4cd5c866ca46689d90a6428b1166ae51af501eb2daf86aa46a2bb10e7a9115cb3486866d5545afb051af904bcb5722ceb91728d20e722e42e576d520c5c95df210ef99284bae45c8c12e51a578984bae45cbe40aeb94bce63efd)
(k 6 9 0x12725c1f5322656623572f50bb2cc10a9759d7d1af910a48976274bb11faca36bd146194d559a4a4cc4a8fb49898a34cc4aa4b138fae52efd))))))
(br 105
(br 89
(br 81
(k 7 12 0x92be4fd1153c5394289d215fb490ca7e92b21b3178af425b1b10af10de3ba764a7dd1c8889ca2a789c43ec7cd1ed6835e8ee5713a4e5250a592a72f93f50a0928509d2a8fafd12f7da5692be65a3f495be57a4e545494a545424a4a7ca14cd889fc17b3910b194969e2f485434f189c2c3c4c6868cd274f17e90d3c6171f)
(br 126
(k 6 9 0x47c429194ea372f0aa48a5f250c219ce64289fc95e3130e66090a44d56256bd2b23fa15e28715a3e8bd2a92d4653a10339256f94650ab114589a4a1034512244902f18f844d25256090acd)
(k 7 11 0x39a1c9cac4cd09886799a5f13a293986be47da1a92898be4fb5899b1b085c952244c8dac50a494929631b4bd3a990fb5889cac50a525194e91378ab41f28da29e21f3291f30d2aef142897a0c94a5a9ea6b132e9250ca7881fd0b458992f92be45e90b0d4389cc9410b4589be59ac1)))
(br 125
(k 7 10 0x3f51b04aa744abc63ead0994e857264ad789294853d1324288596a0c21526958d8a3a1424d1f22747a2a744c5061e69315889454843c93b4929290949968832566af17eaf49ca5a90921049d157a4f50a7928d0628a789e44e94aa3a49294f52d0853f8a3af44468e852b8a31e2194f1389ee3f4525e3d8ce51a9626c1)
(br 137
(k 7 10 0xa2c44a2bf447d46568ab2925089d4841de4af18fab5fac924a868418a33bd1488b35f24a52d7883aa849d29264942ab0ca4aa42f17eaf45695625b25509060cd558733368b1f04cc9556a17e945073a2956a17c8509fb450a3a85f32578852885a2be447e4a55d1fa2bc61ac1)
(br 143
(k 7 10 0x5199a4abf4928a37eab4496165152121b3933485bc5e62aca48695dd594abc45193366d15fabd0a333692928a3868732934b149a2b3466bc5fac11825152566a1a2c4a49219292a19c9966aac49582334955ebc5fa9b)
(k 6 9 0x55c942f4f192bf50d0f33f5623e444636fd4344399a3f52af15e87c90278d2478a1b256081474956bf47c9fa3e50d518fd49850bf486bc5e6bd0933f65e519492aa52c445190f0d79b05072b)))))
(br 89
(br 120
(br 102
(k 5 7 0x42b0479a728ca270b26a4d5728c881214b995a261268d272910ca4fcbaa12164afd)
(br 81
(k 7 11 0x2172d30492a3446489c2e5aa5092a96a2608a5cd53a11555cdea5a74c18f935122abc6452d5332bf48fc2e5a771fa859193f50b308fe42c7f217578d9350ff2b07f3eb548c91a23a17574ea1486869256f93f847262838591312f1f07f5c90a48cadfabd)
(k 7 12 0x2463efd10a9fa56f30ca41a56c11fa6aa4a2f5764ad0d1fb256092b79d2c215e68f8d52931f05d273531e74b48c95fa0552ebf49ac6df72109d568569494ec94857e87ea75aa515251fa11ad521a85afd5d8246492b0427632d5095a764a275aa42bf4ce4c43f4aa5d983451227ea623f64b3f0a7a74918c823255246caac995254c898a928585cb5e713)))
(br 125
(br 126
(k 6 10 0x2aa37214bc6a972c108596a3e91226156925caec97a96488992f57687176428b94653ab117a444852e4fe44c64933492e576274274c7450268aa9930692d51924b935102d532ae63ea3)
(k 7 10 0x236b10d5968bd46d2d9aa8c8c8d5293392a9214e4ce4bcd51ab199683fa8e36851ea9682b8b95dcb5395187ac848526aa38da44569aa5a52d46c17b4996cbe6a545131332128d1a25e6acb5218ca745e90a5081fe72909748fa8d1a0969ea7f97974968ca46a8ea2c1))
(br 140
(k 7 11 0x21686ce4205e63ce526acb42acf992885cb5464852d79a44499253550b14b25e26f396a429d1f2cd19a1232521502048a4e972510a8325e79962974e89d244cd558a333433527255c89712e9d15152425e5e774ec744e8ee5b50a552e5aafd)
(br 100
(k 7 10 0x42cb448821ca396b551b42be4264a34893925a8f46d0b0b0aa4290e2f45ecb57610b2d488854b448af5460b95e954589471b10e588910fe8551cb6560aa5d8bd5193f42d242a9aa204d542cb6262e45515691156155726aa5e3efd)
(k 7 14 0x25689a4a8d545350853351a09779982692e6a2146428f34c9aa979abd4214609468da44aa994d52366abd46acad254686abd6a2f91258d8f31e69d334335eac155c2c2ecca429aa47c9d245561aaf910e51d246a96251ae4a29aa0aa990992aaf49d13a264aad5a48552c42f4aaa314658b55731f1225c932438992e5472509d44854ca3a495532195255cc4d2efd)))))
(br 125
(br 96
(k 6 8 0x7726c8f081969ea710793b8852f5361cd1f4925a88a5eb9292478bd3d4e25ca8c5192f28cee10a6acbd3713)
(br 81
(k 6 11 0x444f53889d2a69244493899115c9f424e963c4d59a8d542a547a97a2f446c46466b25a7aa22254b949a3c4e8fd5e9522f478a2a5e8633553a54d2511248949aa78a541565e8ca75f277)
(k 7 13 0x284bda283326e5b131153c9194e952284770f2968ae40a6d0a274a945495a2b5358c254f24e9528aa4d1f110859693a2749317a2e4992165a4ec4e5e09d318e649dfc399274913a149a29948550c4c132564d32d09234d25e29522249ae4ce29296d4d6324d1efd0f13f65e2547925d0a2c4952e65a254b9889ea23ce60fd4b52b3d2c6463f42e4672d03396cbe26d5)))
(br 137
(br 59
(k 6 10 0x28e92fd1920e29d2a4c13ce93232226a9e635450d449d7ec642e5fa6a99a1e6cd3e82e52e55bf6ce46479c2e62156f312afd50cb41533f4b5e6435256092f4943e9422864a2e52b2d7e9aaf1)
(k 7 12 0x1c4a93f43ccfd4c89d266228d033d15faa1143191fac91aa1f51925ca1798d52e45ca5cc9285fb2d1e607d33a8416c694a949255432d7ebc442e5a788f2888a17e8468f32d3c5aa1aaf16083f6ae99464494fd304e6a10d57eb240eaa17e9826abc4ce464c91aaf1978991293565b1925aa128a3549596bc5e69b))
(k 7 13 0x3f4f32ac971f3230d57c94911e51cb5fac90a12f4439464acb5faf1047c94f385878c9511355f224a6a92a4299ca4a22552741ae4a429aa4acb5fb1923278c34f5066c64c948df24b4f9444555726ac649725e51b2440a85fa354a317b0d126524955e8cd25542fd78828c93285fb1909d4b5fac9126f121a214cd4649ca35f24b51125ac9284f17ec8d1f2b))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [104, 118] [] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2)
      (fun q hq => by cases hq) h3 h15
